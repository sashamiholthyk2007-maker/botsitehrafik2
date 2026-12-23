"""Сайт «Світло в П’ятихатках» + Telegram-бот (адмін-панель і підписки) в одній програмі.

Запуск: python server.py
Змінні середовища:
  BOT_TOKEN  - токен від @BotFather
  ADMIN_IDS  - Telegram ID адміністраторів через кому (дізнатись: @userinfobot)
  PORT       - порт сайту (за замовчуванням 8080)
  DATA_FILE  - файл з даними (за замовчуванням data.json)
  SELF_URL   - публічна адреса сайту; якщо задано, програма сама пінгує себе, щоб хостинг не "засинав"
               (на Render підставляється автоматично як RENDER_EXTERNAL_URL)
  REMIND_MIN - за скільки хвилин нагадувати (за замовчуванням 15)
  DONATE_URL - посилання для оплати карткою/банкою (можна змінити командою /support_link)
  CHANNEL_ID - канал для автопублікації графіка (@назва_каналу); бот має бути адміном каналу
  CLOUDFLARED_CMD - шлях до cloudflared (якщо не знайдено автоматично)
  FONT_PATH  - шлях до шрифту .ttf для картинок (якщо кирилиця не відображається)
Файли поруч: index.html, cards.py (картинки), icon-192.png, icon-512.png
"""
import asyncio
import hmac
import html
import io
import json
import logging
import os
import re
import shutil
import time
from datetime import datetime, timedelta
from pathlib import Path
from zoneinfo import ZoneInfo

import aiohttp
from aiogram import Bot, Dispatcher, F, Router
from aiogram.exceptions import TelegramForbiddenError
from aiogram.filters import Command, CommandStart
from aiogram.types import (
    BotCommand,
    BotCommandScopeChat,
    BufferedInputFile,
    CallbackQuery,
    ErrorEvent,
    FSInputFile,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    InputMediaPhoto,
    LabeledPrice,
    PreCheckoutQuery,
    MenuButtonCommands,
    MenuButtonWebApp,
    Message,
    WebAppInfo,
)
from aiohttp import web

logging.basicConfig(level=logging.INFO)

TOKEN = os.environ["BOT_TOKEN"]
ADMIN_IDS = {int(x) for x in os.environ["ADMIN_IDS"].replace(" ", "").split(",") if x}
PORT = int(os.environ.get("PORT", "8080"))
DATA_FILE = Path(os.environ.get("DATA_FILE", "data.json"))
SELF_URL = (os.environ.get("SELF_URL") or os.environ.get("RENDER_EXTERNAL_URL") or ("https://botsitehrafik.onrender.com" if os.environ.get("RENDER") else "")).rstrip("/")
REMIND_MIN = int(os.environ.get("REMIND_MIN", "15"))
CHANNEL_ID = os.environ.get("CHANNEL_ID", "").strip()
API_KEY = os.environ.get("API_KEY", "").strip()  # пароль для приёма графика от другого бота (если пусто - приём выключен)
AUTO_IMPORT = os.environ.get("AUTO_IMPORT", "1") != "0"  # 1 = записывать график сразу, если день понятен; 0 = всегда спрашивать
KYIV = ZoneInfo("Europe/Kyiv")
GROUPS = ["2.1", "12.1"]
HERE = Path(__file__).parent
DAYS = {"today": "today", "сегодня": "today", "tomorrow": "tomorrow", "завтра": "tomorrow"}


# ---------- данные ----------
def now():
    return datetime.now(KYIV)


def stamp():
    return now().strftime("%d.%m %H:%M")


def empty():
    return {
        "date": now().date().isoformat(),
        "updated": "",
        "groups": {g: {"today": [], "tomorrow": []} for g in GROUPS},
        "alert": {"on": False, "at": ""},
        "subs": {},
        "history": {},
        "sent": {},
        "backup": "",
        "site_url": "",
        "donate": {},
    }


def merge(data):
    base = empty()
    base.update({k: v for k, v in data.items() if k in base})
    for g in GROUPS:
        base["groups"].setdefault(g, {"today": [], "tomorrow": []})
    return base


def load():
    try:
        return merge(json.loads(DATA_FILE.read_text(encoding="utf-8")))
    except (OSError, ValueError, AttributeError):
        return empty()


STATE = load()


def save():
    DATA_FILE.write_text(json.dumps(STATE, ensure_ascii=False), encoding="utf-8")


def tmin(s):
    h, m = s.split(":")
    return int(h) * 60 + int(m)


def total_min(arr):
    return sum(tmin(b) - tmin(a) for a, b in arr)


def rollover():
    """В новий день «завтра» стає «сьогодні»; вчорашній день іде в історію."""
    today = now().date()
    try:
        stored = datetime.fromisoformat(STATE["date"]).date()
    except ValueError:
        stored = today
    diff = (today - stored).days
    if diff <= 0:
        return
    rec = {g: total_min(d["today"]) for g, d in STATE["groups"].items()}
    if any(rec.values()):
        STATE["history"][stored.isoformat()] = rec
        for k in sorted(STATE["history"])[:-30]:
            del STATE["history"][k]
    for g in STATE["groups"].values():
        g["today"] = g["tomorrow"] if diff == 1 else []
        g["tomorrow"] = []
    STATE["date"] = today.isoformat()
    save()


def touch():
    STATE["updated"] = stamp()
    save()


IV = re.compile(r"(\d{1,2}):(\d{2})\s*(?:[-−–—‒―]|до)\s*(\d{1,2}):(\d{2})")


def parse_intervals(text):
    out = []
    for h1, m1, h2, m2 in IV.findall(text):
        a = int(h1) * 60 + int(m1)
        b = int(h2) * 60 + int(m2)
        if b == 0:
            b = 1440
        if not (int(m1) < 60 and int(m2) < 60 and 0 <= a < b <= 1440):
            raise ValueError(f"Некорректный промежуток {h1}:{m1}-{h2}:{m2}")
        out.append((a, b))
    if not out:
        raise ValueError("Не нашёл время. Пример: 10:00-14:00, 18:00-22:00")
    out.sort()
    for (_, b1), (a2, _) in zip(out, out[1:]):
        if a2 < b1:
            raise ValueError("Промежутки пересекаются")

    def f(m):
        return "24:00" if m == 1440 else f"{m // 60:02d}:{m % 60:02d}"

    return [[f(a), f(b)] for a, b in out]


GROUP_RE = re.compile(r"(?<![\d.])(12\.1|2\.1)(?!\d)")
NONE_RE = re.compile(r"немає|нет|без відключ|без отключ|не передбач|не предусмотр", re.I)


def parse_paste(text):
    """Из вставленного текста достаёт часы для групп 2.1 и 12.1."""
    ms = list(GROUP_RE.finditer(text))
    out = {}
    for i, m in enumerate(ms):
        seg = text[m.end(): ms[i + 1].start() if i + 1 < len(ms) else len(text)]
        try:
            ivs = parse_intervals(seg)
        except ValueError:
            if not NONE_RE.search(seg):
                continue
            ivs = []
        out[m.group(1)] = ivs
    return out


def fmt_list(arr):
    return ", ".join(f"{a}–{b}" for a, b in arr) or "—"


def show_text():
    rollover()
    blocks = []
    for g in GROUPS:
        d = STATE["groups"][g]
        blocks.append(
            f"Группа {g}\n  сегодня: {fmt_list(d['today'])}\n  завтра: {fmt_list(d['tomorrow'])}"
        )
    blocks.append("Тревога: " + ("ДА" if STATE["alert"]["on"] else "нет"))
    if STATE["updated"]:
        blocks.append("Обновлено: " + STATE["updated"])
    return "\n\n".join(blocks)


def user_text(g):
    rollover()
    d = STATE["groups"][g]
    today = fmt_list(d["today"]) if d["today"] else (
        "відключень не заплановано" if STATE["updated"] else "графіка поки немає")
    tomorrow = fmt_list(d["tomorrow"]) if d["tomorrow"] else "графіка поки немає"
    s = f"Група {g}\nСьогодні (без світла): {today}\nЗавтра: {tomorrow}"
    if STATE["updated"]:
        s += f"\nОновлено: {STATE['updated']}"
    return s


def merged(g):
    d = STATE["groups"][g]
    L = [[tmin(a), tmin(b)] for a, b in d["today"]] + [[tmin(a) + 1440, tmin(b) + 1440] for a, b in d["tomorrow"]]
    L.sort()
    M = []
    for i in L:
        if M and i[0] <= M[-1][1]:
            M[-1][1] = max(M[-1][1], i[1])
        else:
            M.append(i[:])
    return M


def due_reminders(n=None):
    """Нагадування, які пора відправити (кожне — один раз)."""
    n = n or now()
    nm = n.hour * 60 + n.minute
    base = n.date().toordinal() * 1440
    out = []
    for g in GROUPS:
        for a, b in merged(g):
            for t, kind in ((a, "off"), (b, "on")):
                left = t - nm
                key = f"{g}:{base + t}:{kind}"
                if 0 < left <= REMIND_MIN and key not in STATE["sent"]:
                    STATE["sent"][key] = 1
                    when = f"{(t % 1440) // 60:02d}:{t % 60:02d}"
                    if kind == "off":
                        txt = f"⏰ Група {g}: приблизно через {left} хв світло відключать о {when}."
                    else:
                        txt = f"💡 Група {g}: приблизно через {left} хв світло мають увімкнути о {when}."
                    out.append((g, txt))
    limit = base + nm - 2880
    STATE["sent"] = {k: 1 for k in STATE["sent"] if int(k.split(":")[1]) > limit}
    if out:
        save()
    return out


# --- чтение скриншота графика (OCR) ---
GROUP_ANY = re.compile(r"(?<![\d.,:])(12|2)\s*[.,]\s*1(?!\d)")
ROW_RE = re.compile(r"(\d{1,2})\s*[:.;]\s*(\d{2})\s*[-−–—‒―~]+\s*(\d{1,2})\s*[:.;]\s*(\d{2})")


STATUS_RE = re.compile(r"світло\s*є|відключ|світла\s*нема|немає\s*світла", re.I)


def detect_day(text):
    """По дате в тексте (13.12.26) или словам «сьогодні/завтра» понимает, на какой день график."""
    m = re.search(r"(?<!\d)(\d{1,2})\.(\d{1,2})\.(\d{2,4})(?!\d)", text)
    if m:
        d, mo, y = int(m[1]), int(m[2]), int(m[3])
        y += 2000 if y < 100 else 0
        try:
            dt = datetime(y, mo, d).date()
        except ValueError:
            dt = None
        if dt:
            t = now().date()
            if dt == t:
                return "today"
            if dt == t + timedelta(days=1):
                return "tomorrow"
    low = text.lower()
    if "завтра" in low:
        return "tomorrow"
    if "сьогодні" in low or "сегодня" in low:
        return "today"
    return None


def import_plan(text):
    """Текст от другого бота -> (группы с часами без света, день или None, предупреждения)."""
    day = detect_day(text)
    if STATUS_RE.search(text) and ROW_RE.search(text):
        res = parse_schedule([{"text": ln, "y": 0, "fill": None} for ln in text.splitlines()])
        return res["groups"], day, res["warnings"]
    return parse_paste(text), day, []


def fmt_min(m):
    return "24:00" if m == 1440 else f"{m // 60:02d}:{m % 60:02d}"


def row_filled(img, y):
    """True, если у строки закрашен фон (в приложении так выделены часы без света)."""
    W, H = img.size

    def avg(xc):
        x = int(xc * W)
        px = list(img.crop((max(0, x - 3), max(0, y - 6), min(W, x + 3), min(H, y + 6))).getdata())
        n = len(px) or 1
        return [sum(p[c] for p in px) / n for c in range(3)]

    return sum(abs(a - b) for a, b in zip(avg(0.06), avg(0.115))) > 20


def reconcile(rows):
    """Стык двух соседних строк должен совпадать; при расхождении берём время с минутами :00/:30."""
    rows = [list(r) for r in rows]
    unsure = False
    for i in range(len(rows) - 1):
        x, y = rows[i][1], rows[i + 1][0]
        if x is None and y is None:
            continue
        if x is None:
            rows[i][1] = y
            continue
        if y is None:
            rows[i + 1][0] = x
            continue
        if x == y:
            continue
        okx, oky = x % 30 == 0, y % 30 == 0
        if okx and not oky:
            c = x
        elif oky and not okx:
            c = y
        else:
            c = x
            unsure = True
        rows[i][1] = rows[i + 1][0] = c
    if rows and rows[0][0] is None:
        rows[0][0] = 0
        unsure = True
    if rows and rows[-1][1] is None:
        rows[-1][1] = 1440
        unsure = True
    return rows, unsure


def rows_to_off(items):
    """Из строк «время + свет есть/нет» делает список промежутков БЕЗ света."""
    rows = []
    for ln, m in items:
        h1, m1, h2, m2 = map(int, m.groups())
        a, b = h1 * 60 + m1, h2 * 60 + m2
        if b == 0:
            b = 1440
        if not (m1 < 60 and 0 <= a < 1440):
            a = None
        if not (m2 < 60 and 0 < b <= 1440):
            b = None
        if a is not None and b is not None and a >= b:
            a = b = None
        if a is None and b is None and not ("немає" in ln["text"].lower() or "світл" in ln["text"].lower() or ln.get("fill") is not None):
            continue
        low = ln["text"].lower()
        if "немає" in low or "нема" in low or "світла" in low or "відключ" in low:
            kw = "off"
        elif "світло" in low:
            kw = "on"
        elif ln.get("fill") is True:
            kw = "off"
        elif ln.get("fill") is False:
            kw = "on"
        else:
            kw = None
        rows.append((a, b, kw))
    warn = []
    if not rows:
        return [], ["не нашёл строк со временем"]
    rows, unsure = reconcile(rows)
    good = [(a, b, kw) for a, b, kw in rows if a is not None and b is not None and a < b]
    unsure = unsure or len(good) != len(rows)
    rows = good
    if not rows:
        return [], ["не смог прочитать время"]
    if unsure or any(a % 30 or b % 30 for a, b, _ in rows):
        warn.append("часть времени могла прочитаться неточно")
    contiguous = rows[0][0] == 0 and rows[-1][1] == 1440 and all(
        rows[i][1] == rows[i + 1][0] for i in range(len(rows) - 1))
    if contiguous:
        votes = {True: 0, False: 0}
        for i, (_, _, kw) in enumerate(rows):
            if kw == "off":
                votes[i % 2 == 0] += 1
            elif kw == "on":
                votes[i % 2 == 1] += 1
        if votes[True] != votes[False]:
            first_off = votes[True] > votes[False]
            off = [(a, b) for i, (a, b, _) in enumerate(rows) if (i % 2 == 0) == first_off]
            return [[fmt_min(a), fmt_min(b)] for a, b in off], warn
    warn.append("время прочитано не полностью, проверь результат")
    off = [(a, b) for a, b, kw in rows if kw == "off"]
    if any(kw is None for _, _, kw in rows):
        warn.append("у части строк не понял, есть свет или нет")
    return [[fmt_min(a), fmt_min(b)] for a, b in off], warn


def parse_schedule(lines):
    """lines: [{'text','y','fill'}] сверху вниз. Возвращает группы, «ничьи» строки и предупреждения."""
    seg = {}
    cur = None
    for ln in lines:
        r = ROW_RE.search(ln["text"])
        gm = GROUP_ANY.search(ln["text"])
        if gm and not r:
            g = f"{gm.group(1)}.1"
            cur = g if g in GROUPS else None
            continue
        if r:
            seg.setdefault(cur, []).append((ln, r))
    groups, unassigned, warnings = {}, None, []
    for g, items in seg.items():
        off, w = rows_to_off(items)
        warnings += [(f"группа {g}: " if g else "") + x for x in w]
        if g is None:
            unassigned = off
        else:
            groups[g] = off
    return {"groups": groups, "unassigned": unassigned, "warnings": warnings}


def ocr_lines(data):
    """Распознаёт картинку (нужны Tesseract, pytesseract, pillow). Строки сверху вниз."""
    try:
        import pytesseract
        from PIL import Image, ImageOps, ImageStat
    except ImportError:
        raise RuntimeError("no-ocr")
    cmd = os.environ.get("TESSERACT_CMD")
    if not cmd:
        for p in (r"C:\Program Files\Tesseract-OCR\tesseract.exe", r"C:\Program Files (x86)\Tesseract-OCR\tesseract.exe"):
            if os.path.exists(p):
                cmd = p
                break
    if cmd:
        pytesseract.pytesseract.tesseract_cmd = cmd
    rgb = Image.open(io.BytesIO(data)).convert("RGB")
    gray = rgb.convert("L")
    if ImageStat.Stat(gray).mean[0] < 128:
        gray = ImageOps.invert(gray)
    k = 2
    big = ImageOps.autocontrast(gray.resize((gray.width * k, gray.height * k), Image.LANCZOS)).point(lambda p: 255 if p > 140 else 0)
    try:
        langs = pytesseract.get_languages(config="")
        lang = "ukr+eng" if "ukr" in langs else "eng"
        d = pytesseract.image_to_data(big, lang=lang, config="--psm 6", output_type=pytesseract.Output.DICT)
    except Exception:
        raise RuntimeError("no-ocr")
    found = {}
    for i, w in enumerate(d["text"]):
        if not w.strip():
            continue
        key = (d["block_num"][i], d["par_num"][i], d["line_num"][i])
        top, bot = d["top"][i], d["top"][i] + d["height"][i]
        L = found.setdefault(key, {"words": [], "top": top, "bot": bot})
        L["words"].append(w)
        L["top"], L["bot"] = min(L["top"], top), max(L["bot"], bot)
    out = []
    for L in sorted(found.values(), key=lambda L: L["top"]):
        y = int((L["top"] + L["bot"]) / 2 / k)
        out.append({"text": " ".join(L["words"]), "y": y, "fill": row_filled(rgb, y)})
    return out


# --- картинки графика ---
MONTHS = ["січня", "лютого", "березня", "квітня", "травня", "червня", "липня", "серпня", "вересня", "жовтня", "листопада", "грудня"]


def day_label(day):
    d = datetime.fromisoformat(STATE["date"]).date() + timedelta(days=1 if day == "tomorrow" else 0)
    return f"{d.day} {MONTHS[d.month - 1]}"


def ivs_for(g, day):
    """Промежутки без света в минутах; None — графика на этот день ещё нет."""
    d = STATE["groups"][g][day]
    if d:
        return [[tmin(a), tmin(b)] for a, b in d]
    return [] if day == "today" and STATE["updated"] else None


def make_image(title, subtitle, panels):
    try:
        import cards
    except ImportError:
        raise RuntimeError("no-img")
    return cards.schedule_image(title, subtitle, panels)


def group_image(g):
    rollover()
    panels = [("Сьогодні, " + day_label("today"), ivs_for(g, "today")),
              ("Завтра, " + day_label("tomorrow"), ivs_for(g, "tomorrow"))]
    return make_image("Світло в П’ятихатках", f"Група {g}", panels)


def day_has_data(day):
    rollover()
    if day == "tomorrow":
        return any(STATE["groups"][g]["tomorrow"] for g in GROUPS)
    return bool(STATE["updated"]) or any(STATE["groups"][g]["today"] for g in GROUPS)


def channel_image(day):
    """ОДНА картинка для канала: обе группы на выбранный день."""
    rollover()
    panels = [(f"Група {g}", ivs_for(g, day)) for g in GROUPS]
    return make_image("Світло в П’ятихатках", "Графік на " + day_label(day), panels)


# --- поддержка проекта (Telegram Stars и ссылка на карту) ---
BOT_USERNAME = ""


def dn():
    d = STATE.setdefault("donate", {})
    d.setdefault("enabled", True)
    d.setdefault("url", os.environ.get("DONATE_URL", ""))
    d.setdefault("amounts", [25, 50, 100, 250])
    d.setdefault("log", [])
    return d


def log_donation(user_id, name, amount, charge, uname=""):
    d = dn()
    d["log"].append({"u": user_id, "n": name, "un": uname, "a": amount, "c": charge, "t": stamp()})
    d["log"] = d["log"][-200:]
    save()


def donation_stats():
    log = [x for x in dn()["log"] if not x.get("r")]
    return {"total": sum(x["a"] for x in log), "count": len(log), "donors": len({x["u"] for x in log})}


# ---------- бот ----------
HELP = (
    "Команды администратора:\n"
    "/show - показать всё\n"
    "/set 2.1 today 10:00-14:00, 18:00-22:00\n"
    "/set 12.1 завтра 06:00-09:30\n"
    "/clear 2.1 today\n"
    "/shift - завтра станет сегодня\n"
    "/alert on или /alert off\n"
    "/subs - сколько подписчиков\n"
    "/backup - прислать файл с данными\n"
    "/post - выбрать кнопкой, какой график выложить в канал: на сегодня или на завтра (одним фото)\n"
    "/site - ссылка на сайт\n\n"
    "Поддержка проекта (Telegram Stars и ссылка на карту/банку):\n"
    "/support - состояние; /support on или /support off - включить/выключить\n"
    "/support_link https://... - ссылка для оплаты картой (off - убрать)\n"
    "/support_amounts 25 50 100 250 - суммы в Stars на кнопках\n"
    "/donations - сколько получено и последние платежи (с @никами)\n"
    "/thanks @нік (сума) - в канал: благодарность тому, кто поддержал картой (Stars бот публикует сам)\n"
    "/support_post ТЕКСТ - выложить в канал твой текст с кнопкой «Підтримати» (без текста - прошлый или стандартный)\n"
    "/off и /on (можно: /off 2.1, /on all) - в канал: «світло відключено» / «світло увімкнули» с текущим временем; то же кнопками 🔴🟢\n"
    "/support_post - выложить в канал пост с кнопкой «Підтримати»\n"
    "/refund НОМЕР_ПЛАТЕЖА - вернуть Stars (номер виден в /donations)\n\n"
    "Быстрый ввод: просто пришли текст графика, где есть «2.1» или «12.1» и время "
    "(например «2.1: 10:00-14:00, 18:00-22:00»). Я покажу, что нашёл, и спрошу, на какой день записать.\n\n"
    "Фото: пришли (или перешли) скриншот графика из приложения, я прочитаю время и спрошу, на какой день записать.\n"
    "Восстановление: пришли боту файл data.json - данные вернутся.\n"
    "Подписчики получают уведомление при каждом изменении графика и напоминания за "
    f"{REMIND_MIN} мин до отключения и включения. Раз в сутки бот присылает тебе копию данных."
)


def menu():
    return InlineKeyboardMarkup(
        inline_keyboard=[
            [
                InlineKeyboardButton(text="🚨 Тревога", callback_data="alert_on"),
                InlineKeyboardButton(text="✅ Отбой", callback_data="alert_off"),
            ],
            [
                InlineKeyboardButton(text="🔴 Світло відключили", callback_data="ev:off"),
                InlineKeyboardButton(text="🟢 Світло увімкнули", callback_data="ev:on"),
            ],
            [InlineKeyboardButton(text="📣 График в канал", callback_data="post:ask")],
            [InlineKeyboardButton(text="📋 Показать", callback_data="show")],
        ]
    )


DAY_KB = InlineKeyboardMarkup(
    inline_keyboard=[
        [
            InlineKeyboardButton(text="✅ На сегодня", callback_data="apply:today"),
            InlineKeyboardButton(text="✅ На завтра", callback_data="apply:tomorrow"),
        ],
        [InlineKeyboardButton(text="❌ Отмена", callback_data="apply:cancel")],
    ]
)
OCR_HELP = (
    "Распознавание фото ещё не настроено на этом компьютере. Один раз сделай так:\n"
    "1) в командной строке: py -m pip install pytesseract pillow\n"
    "2) установи программу Tesseract (в установщике отметь язык Ukrainian) и перезапусти бота.\n"
    "Пока можешь прислать график текстом."
)


def sub_menu():
    rows = [[InlineKeyboardButton(text="Група " + g, callback_data="sub:" + g) for g in GROUPS]]
    if STATE.get("site_url"):
        rows.append([InlineKeyboardButton(text="🌐 Відкрити сайт", url=STATE["site_url"])])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def set_alert(on):
    STATE["alert"] = {"on": on, "at": stamp()}
    save()


async def build(fn, *a):
    """Картинка строится в отдельном потоке; без pillow вернётся None."""
    try:
        return await asyncio.to_thread(fn, *a)
    except RuntimeError:
        return None
    except Exception:
        logging.exception("image")
        return None


def link_kb():
    url = STATE.get("site_url")
    if not url:
        return None
    return InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="🌐 Відкрити сайт", url=url)]])


async def send_to_subs(bot, g, text, remind_only=False, photo=None):
    for cid, sub in list(STATE["subs"].items()):
        if sub["group"] != g or (remind_only and not sub.get("remind", True)):
            continue
        try:
            if photo:
                await bot.send_photo(int(cid), BufferedInputFile(photo, "schedule.png"), caption=text, reply_markup=link_kb())
            else:
                await bot.send_message(int(cid), text)
        except TelegramForbiddenError:
            STATE["subs"].pop(cid, None)
            save()
        except Exception:
            logging.exception("Не вдалося надіслати %s", cid)
        await asyncio.sleep(0.05)


async def notify_changed(bot, groups):
    for g in groups:
        img = await build(group_image, g)
        if img:
            await send_to_subs(bot, g, f"🔔 Графік оновлено · група {g}", photo=img)
        else:
            await send_to_subs(bot, g, "🔔 Графік оновлено\n\n" + user_text(g))
    schedule_channel_post(bot)


admin = Router()
admin.message.filter(F.from_user.id.in_(ADMIN_IDS))
admin.callback_query.filter(F.from_user.id.in_(ADMIN_IDS))
public = Router()
PENDING = {}
PENDING_IV = {}


@admin.message(Command("help"))
async def cmd_help(m: Message):
    await m.answer(HELP, reply_markup=menu())


@admin.message(Command("show"))
async def cmd_show(m: Message):
    await m.answer(show_text(), reply_markup=menu())


@admin.message(Command("set"))
async def cmd_set(m: Message, bot: Bot):
    parts = (m.text or "").split(maxsplit=3)
    if len(parts) < 4:
        await m.answer("Формат: /set 2.1 today 10:00-14:00, 18:00-22:00")
        return
    group = parts[1].replace(",", ".")
    day = DAYS.get(parts[2].lower())
    if group not in GROUPS or not day:
        await m.answer("Группа: 2.1 или 12.1. День: today/tomorrow (сегодня/завтра).")
        return
    try:
        ivs = parse_intervals(parts[3])
    except ValueError as e:
        await m.answer(str(e))
        return
    rollover()
    STATE["groups"][group][day] = ivs
    touch()
    await m.answer("Готово.\n\n" + show_text(), reply_markup=menu())
    await notify_changed(bot, [group])


@admin.message(Command("clear"))
async def cmd_clear(m: Message, bot: Bot):
    parts = (m.text or "").split()
    if len(parts) != 3:
        await m.answer("Формат: /clear 2.1 today")
        return
    group = parts[1].replace(",", ".")
    day = DAYS.get(parts[2].lower())
    if group not in GROUPS or not day:
        await m.answer("Группа: 2.1 или 12.1. День: today/tomorrow (сегодня/завтра).")
        return
    rollover()
    STATE["groups"][group][day] = []
    touch()
    await m.answer("Очистил.\n\n" + show_text(), reply_markup=menu())
    await notify_changed(bot, [group])


@admin.message(Command("shift"))
async def cmd_shift(m: Message):
    rollover()
    for g in STATE["groups"].values():
        g["today"], g["tomorrow"] = g["tomorrow"], []
    touch()
    await m.answer("Перенёс «завтра» в «сегодня».\n\n" + show_text(), reply_markup=menu())


@admin.message(Command("alert"))
async def cmd_alert(m: Message):
    arg = (m.text or "").split()[1:2]
    if not arg or arg[0].lower() not in ("on", "off"):
        await m.answer("Формат: /alert on или /alert off")
        return
    set_alert(arg[0].lower() == "on")
    await m.answer("Тревога: " + ("ДА" if STATE["alert"]["on"] else "нет"), reply_markup=menu())


@admin.message(Command("subs"))
async def cmd_subs(m: Message):
    counts = {g: sum(1 for s in STATE["subs"].values() if s["group"] == g) for g in GROUPS}
    await m.answer("Подписчики: " + ", ".join(f"группа {g}: {n}" for g, n in counts.items()))


@admin.message(Command("backup"))
async def cmd_backup(m: Message, bot: Bot):
    save()
    await bot.send_document(m.chat.id, FSInputFile(DATA_FILE), caption="Копия данных. Чтобы восстановить, пришли этот файл боту.")


@admin.message(Command("post"))
async def cmd_post(m: Message):
    if not CHANNEL_ID:
        await m.answer("Канал не задан. Добавь бота в канал администратором и впиши CHANNEL_ID (например @мій_канал) в start.bat.")
        return
    await m.answer("Какой график выложить в канал?", reply_markup=POST_KB)


@admin.callback_query(F.data.startswith("post:"))
async def on_post(c: CallbackQuery, bot: Bot):
    day = c.data.split(":")[1]
    await c.answer()
    if day == "cancel":
        await c.message.answer("Отменено.")
        return
    if not CHANNEL_ID:
        await c.message.answer("Канал не задан. Добавь бота в канал администратором и впиши CHANNEL_ID в start.bat.")
        return
    if day == "ask":
        await c.message.answer("Какой график выложить в канал?", reply_markup=POST_KB)
        return
    if day not in ("today", "tomorrow"):
        return
    if not day_has_data(day):
        await c.message.answer("Графика на завтра ещё нет. Сначала внеси его (/set или скриншот)." if day == "tomorrow"
                               else "График на сегодня ещё не внесён.")
        return
    ok = await post_channel(bot, day)
    await c.message.answer("✅ Выложил в канал одним фото." if ok else
                           "Не получилось выложить (смотри окно программы: бот должен быть админом канала).")


@admin.message(Command("site"))
async def cmd_site(m: Message):
    url = STATE.get("site_url")
    await m.answer(f"Ссылка на сайт: {url}" if url else
                   "Публичной ссылки сейчас нет. Нужна программа cloudflared (winget install Cloudflare.cloudflared), после установки перезапусти бота.")


# --- посты в канал «свет отключили / увімкнули» по кнопке ---
EV_GROUPS = {"2.1": ["2.1"], "12.1": ["12.1"], "all": ["2.1", "12.1"]}


def event_text(kind, groups):
    who = f"Група {groups[0]}" if len(groups) == 1 else "Групи " + " та ".join(groups)
    t = now().strftime("%H:%M")
    if kind == "off":
        return f"🔴 {who} — світло відключено\n🕒 {t}"
    return f"🟢 {who} — світло увімкнули\n🕒 {t}"


def ev_kb(kind):
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="Група 2.1", callback_data=f"ev2:{kind}:2.1"),
         InlineKeyboardButton(text="Група 12.1", callback_data=f"ev2:{kind}:12.1")],
        [InlineKeyboardButton(text="Обидві групи", callback_data=f"ev2:{kind}:all")],
        [InlineKeyboardButton(text="❌ Отмена", callback_data="ev2:cancel")],
    ])


async def do_event(msg, bot, kind, which):
    if not CHANNEL_ID:
        await msg.answer("Канал не задан. Добавь бота в канал администратором и впиши CHANNEL_ID в start.bat.")
        return
    text = event_text(kind, EV_GROUPS[which])
    try:
        await bot.send_message(CHANNEL_ID, text)
    except Exception as e:
        await msg.answer(f"Не получилось отправить в канал: {e!r}")
        return
    await msg.answer("✅ Опубликовал в канале:\n\n" + text)


async def ev_command(m, bot, kind):
    arg = (m.text or "").split()[1:2]
    if not arg:
        label = "свет отключили" if kind == "off" else "свет включили"
        await m.answer(f"Для какой группы опубликовать «{label}»?", reply_markup=ev_kb(kind))
        return
    key = arg[0].lower().replace(",", ".")
    key = "all" if key in ("all", "обе", "обидві", "обі") else key
    if key not in EV_GROUPS:
        await m.answer("Формат: /off 2.1, /off 12.1 или /off all (так же для /on)")
        return
    await do_event(m, bot, kind, key)


@admin.message(Command("off"))
async def cmd_off(m: Message, bot: Bot):
    await ev_command(m, bot, "off")


@admin.message(Command("on"))
async def cmd_on(m: Message, bot: Bot):
    await ev_command(m, bot, "on")


@admin.callback_query(F.data.startswith("ev:"))
async def on_ev(c: CallbackQuery):
    kind = c.data.split(":")[1]
    if kind in ("off", "on"):
        label = "свет отключили" if kind == "off" else "свет включили"
        await c.message.answer(f"Для какой группы опубликовать «{label}»?", reply_markup=ev_kb(kind))
    await c.answer()


@admin.callback_query(F.data.startswith("ev2:"))
async def on_ev2(c: CallbackQuery, bot: Bot):
    parts = c.data.split(":")
    if len(parts) != 3 or parts[1] not in ("off", "on") or parts[2] not in EV_GROUPS:
        await c.answer("Отменено")
        return
    await c.answer()
    await do_event(c.message, bot, parts[1], parts[2])


@admin.message(Command("support"))
async def cmd_support(m: Message):
    arg = (m.text or "").split()[1:2]
    if arg and arg[0].lower() in ("on", "off"):
        dn()["enabled"] = arg[0].lower() == "on"
        save()
    d, st = dn(), donation_stats()
    await m.answer(
        f"Поддержка: {'включена' if d['enabled'] else 'выключена'}\n"
        f"Ссылка (карта/банка): {d['url'] or 'не задана'}\n"
        f"Суммы в Stars: {', '.join(map(str, d['amounts']))}\n"
        f"Получено: {st['total']} ⭐ от {st['donors']} чел. ({st['count']} платежей)\n\n"
        "Команды: /support on|off, /support_link, /support_amounts, /donations, /support_post, /refund"
    )


@admin.message(Command("support_link"))
async def cmd_support_link(m: Message):
    arg = (m.text or "").split(maxsplit=1)[1:]
    if not arg:
        await m.answer("Формат: /support_link https://... (или /support_link off)")
        return
    v = arg[0].strip()
    if v.lower() == "off":
        dn()["url"] = ""
    elif v.lower().startswith(("http://", "https://")):
        dn()["url"] = v
    else:
        await m.answer("Ссылка должна начинаться с https://")
        return
    save()
    await m.answer("Ссылка для оплаты картой: " + (dn()["url"] or "убрана"))


@admin.message(Command("support_amounts"))
async def cmd_support_amounts(m: Message):
    nums = [int(x) for x in (m.text or "").split()[1:] if x.isdigit() and 1 <= int(x) <= 10000][:6]
    if not nums:
        await m.answer("Формат: /support_amounts 25 50 100 250 (от 1 до 10000, до 6 сумм)")
        return
    dn()["amounts"] = nums
    save()
    await m.answer("Суммы в Stars: " + ", ".join(map(str, nums)))


@admin.message(Command("donations"))
async def cmd_donations(m: Message):
    st = donation_stats()
    last = dn()["log"][-10:]
    lines = [f"{x['t']} · {x['a']} ⭐ · {x['n']}" + (f" (@{x['un']})" if x.get("un") else "") + (" · возвращено" if x.get("r") else "") + f"\n   {x['c']}" for x in last]
    await m.answer(f"Получено: {st['total']} ⭐ от {st['donors']} чел. ({st['count']} платежей)\n\n" + ("\n".join(lines) or "Платежей пока нет."))


@admin.message(Command("support_post"))
async def cmd_support_post(m: Message, bot: Bot):
    if not CHANNEL_ID or not BOT_USERNAME:
        await m.answer("Нужен CHANNEL_ID в start.bat (бот - админ канала).")
        return
    d = dn()
    arg = (m.text or "").split(maxsplit=1)[1:]
    if arg and arg[0].strip():
        text = arg[0].strip()
        if re.search(r"\[[^\]]*\]", text):
            await m.answer("В тексте остались места в квадратных скобках, например [N]. Замени их на реальные данные и отправь снова.")
            return
        d["post"] = text
        save()
    text = d.get("post") or (
        "💛 Графік світла для П’ятихаток працює безкоштовно. Якщо хочеш підтримати ідею — це добровільно: "
        "кнопка нижче відкриє бота.")
    kb = InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(
        text="💛 Підтримати проєкт", url=f"https://t.me/{BOT_USERNAME}?start=donate")]])
    try:
        await bot.send_message(CHANNEL_ID, text, reply_markup=kb)
        await m.answer("Пост с кнопкой отправлен в канал. Закрепить его можно вручную (нажми на пост и «Закрепить»).")
    except Exception as e:
        await m.answer(f"Не получилось отправить в канал: {e!r}")


@admin.message(Command("refund"))
async def cmd_refund(m: Message, bot: Bot):
    arg = (m.text or "").split()[1:2]
    entry = next((x for x in dn()["log"] if arg and x["c"] == arg[0]), None)
    if not entry:
        await m.answer("Формат: /refund НОМЕР_ПЛАТЕЖА (номера смотри в /donations)")
        return
    if entry.get("r"):
        await m.answer("Этот платёж уже возвращён.")
        return
    try:
        await bot.refund_star_payment(user_id=entry["u"], telegram_payment_charge_id=entry["c"])
    except Exception as e:
        await m.answer(f"Не удалось вернуть: {e!r}")
        return
    entry["r"] = True
    save()
    await m.answer(f"Вернул {entry['a']} ⭐ пользователю {entry['n']}.")


@admin.callback_query(F.data.in_({"alert_on", "alert_off", "show"}))
async def on_button(c: CallbackQuery):
    if c.data in ("alert_on", "alert_off"):
        set_alert(c.data == "alert_on")
    await c.message.answer(show_text(), reply_markup=menu())
    await c.answer()


@admin.message(F.document)
async def on_file(m: Message, bot: Bot):
    if (m.document.mime_type or "").startswith("image/"):
        await read_image(m, bot, m.document)
        return
    if not (m.document.file_name or "").lower().endswith(".json"):
        await m.answer("Для восстановления нужен файл data.json.")
        return
    buf = await bot.download(m.document)
    try:
        data = json.loads(buf.read().decode("utf-8"))
        if not isinstance(data.get("groups"), dict):
            raise ValueError
    except Exception:
        await m.answer("Это не похоже на файл с графиком.")
        return
    new = merge(data)
    STATE.clear()
    STATE.update(new)
    save()
    await m.answer("Восстановил данные из файла.\n\n" + show_text(), reply_markup=menu())


async def offer(m, found, hint="", note=""):
    PENDING[m.chat.id] = found
    lines = "\n".join(f"Группа {g}: {fmt_list(v)}" for g, v in found.items())
    await m.answer(f"Нашёл:\n{lines}\n{note}\nКуда записать?{hint}", reply_markup=DAY_KB)


@admin.message(F.text & ~F.text.startswith("/"))
async def on_paste(m: Message):
    text = m.text
    day = detect_day(text)
    hint = f"\n(По тексту похоже на «{'завтра' if day == 'tomorrow' else 'сегодня'}»)" if day else ""
    # текст из другого бота: строки вида «🟢 00:00−07:00 — Світло є» и «🔴 07:00−10:00 — Відключення»
    if STATUS_RE.search(text) and ROW_RE.search(text):
        res = parse_schedule([{"text": ln, "y": 0, "fill": None} for ln in text.splitlines()])
        note = "".join(f"\n⚠️ {w}" for w in res["warnings"]) + ("\nПроверь время перед записью." if res["warnings"] else "")
        if res["groups"]:
            await offer(m, res["groups"], hint=hint, note=note)
            return
        if res["unassigned"] is not None:
            PENDING_IV[m.chat.id] = res["unassigned"]
            kb = InlineKeyboardMarkup(
                inline_keyboard=[[InlineKeyboardButton(text="Группа " + g, callback_data="pgrp:" + g) for g in GROUPS]]
            )
            await m.answer(f"Часы без света: {fmt_list(res['unassigned'])}{note}\n\nДля какой группы это?", reply_markup=kb)
            return
    found = parse_paste(text)
    if not found:
        await m.answer(
            "Не нашёл группы 2.1 / 12.1 с временем. Пришли текст графика (например «2.1: 10:00-14:00, 18:00-22:00»), "
            "скриншот графика или используй /set. Все команды: /help"
        )
        return
    await offer(m, found, hint=hint)


async def read_image(m, bot, fobj):
    wait = await m.answer("Читаю картинку…")
    try:
        buf = await bot.download(fobj)
        lines = await asyncio.to_thread(ocr_lines, buf.read())
    except RuntimeError:
        await wait.edit_text(OCR_HELP)
        return
    except Exception:
        logging.exception("OCR")
        await wait.edit_text("Не получилось прочитать картинку. Пришли график текстом или через /set.")
        return
    res = parse_schedule(lines)
    note = "".join(f"\n⚠️ {w}" for w in res["warnings"]) + ("\nПроверь время перед записью." if res["warnings"] else "")
    if res["groups"]:
        await wait.delete()
        await offer(m, res["groups"], note=note)
    elif res["unassigned"] is not None:
        PENDING_IV[m.chat.id] = res["unassigned"]
        kb = InlineKeyboardMarkup(
            inline_keyboard=[[InlineKeyboardButton(text="Группа " + g, callback_data="pgrp:" + g) for g in GROUPS]]
        )
        await wait.edit_text(
            f"Часы без света: {fmt_list(res['unassigned'])}{note}\n\nДля какой группы это?", reply_markup=kb
        )
    else:
        seen = " | ".join(l["text"] for l in lines)[:300]
        await wait.edit_text(
            "Не нашёл на картинке время. Обрежь скриншот так, чтобы был виден только список с временем, "
            f"или пришли текстом.\n\nЯ прочитал: {seen}"
        )


@admin.message(F.photo)
async def on_photo(m: Message, bot: Bot):
    await read_image(m, bot, m.photo[-1])


@admin.callback_query(F.data.startswith("pgrp:"))
async def on_pgrp(c: CallbackQuery):
    g = c.data.split(":")[1]
    ivs = PENDING_IV.pop(c.message.chat.id, None)
    if g not in GROUPS or ivs is None:
        await c.message.answer("Пришли картинку ещё раз.")
        await c.answer()
        return
    await offer(c.message, {g: ivs})
    await c.answer()


@admin.callback_query(F.data.startswith("apply:"))
async def on_apply(c: CallbackQuery, bot: Bot):
    act = c.data.split(":")[1]
    found = PENDING.pop(c.message.chat.id, None)
    if act == "cancel" or not found:
        await c.message.answer("Отменено." if act == "cancel" else "Нечего записывать, пришли текст ещё раз.")
        await c.answer()
        return
    rollover()
    for g, ivs in found.items():
        STATE["groups"][g][act] = ivs
    touch()
    await c.message.answer("Записал.\n\n" + show_text(), reply_markup=menu())
    await c.answer()
    await notify_changed(bot, list(found))


# --- для всех пользователей (на украинском) ---
@public.message(CommandStart())
@public.message(Command("group"))
async def cmd_start(m: Message):
    if (m.text or "").split()[1:2] == ["donate"]:
        await show_donate(m)
        return
    extra = "\n\n(Админ: /help)" if m.from_user.id in ADMIN_IDS else ""
    await m.answer(
        f"Привіт! Обери свою групу, щоб отримувати графік відключень і нагадування за {REMIND_MIN} хв."
        + extra,
        reply_markup=sub_menu(),
    )


@public.callback_query(F.data.startswith("sub:"))
async def on_sub(c: CallbackQuery):
    g = c.data.split(":")[1]
    if g not in GROUPS:
        await c.answer()
        return
    cid = str(c.message.chat.id)
    prev = STATE["subs"].get(cid, {})
    STATE["subs"][cid] = {"group": g, "remind": prev.get("remind", True)}
    save()
    tail = "/today — графік, /remind — нагадування вкл/викл, /group — змінити групу, /stop — відписатись"
    img = await build(group_image, g)
    if img:
        await c.message.answer_photo(BufferedInputFile(img, "schedule.png"), caption=f"Готово! Група {g}.\n\n{tail}", reply_markup=link_kb())
    else:
        await c.message.answer(f"Готово! Група {g}.\n\n{user_text(g)}\n\n{tail}")
    await c.answer()


@public.message(Command("today"))
async def cmd_today(m: Message):
    sub = STATE["subs"].get(str(m.chat.id))
    if not sub:
        await m.answer("Спочатку обери групу:", reply_markup=sub_menu())
        return
    g = sub["group"]
    img = await build(group_image, g)
    if img:
        cap = f"Група {g}" + (f" · оновлено {STATE['updated']}" if STATE["updated"] else "")
        await m.answer_photo(BufferedInputFile(img, "schedule.png"), caption=cap, reply_markup=link_kb())
    else:
        await m.answer(user_text(g), reply_markup=link_kb())


@public.message(Command("remind"))
async def cmd_remind(m: Message):
    sub = STATE["subs"].get(str(m.chat.id))
    if not sub:
        await m.answer("Спочатку обери групу:", reply_markup=sub_menu())
        return
    sub["remind"] = not sub.get("remind", True)
    save()
    await m.answer("Нагадування " + ("увімкнено." if sub["remind"] else "вимкнено."))


@public.message(Command("stop"))
async def cmd_stop(m: Message):
    STATE["subs"].pop(str(m.chat.id), None)
    save()
    await m.answer("Ти відписався. Щоб підписатись знову — /start")


PAYSUP = set()


async def show_donate(m):
    d = dn()
    if not d["enabled"]:
        await m.answer("Підтримка зараз вимкнена. Дякую, що хотів допомогти!")
        return
    rows = []
    row = []
    for n in d["amounts"]:
        row.append(InlineKeyboardButton(text=f"⭐ {n}", callback_data=f"star:{n}"))
        if len(row) == 2:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    if d["url"]:
        rows.append([InlineKeyboardButton(text="💳 Карткою / через банку", url=d["url"])])
    await m.answer(
        "💛 Дякую, що хочеш підтримати проєкт! Графік і бот безкоштовні, а підтримка — це добровільно.\n\n"
        "Обери суму в зірках Telegram ⭐ або підтримай карткою. Питання щодо платежів — /paysupport\n\n"
        "📢 Усіх, хто підтримав, ми публікуємо в каналі: ім’я, @нік (якщо є) і суму. Підтримуючи, ти погоджуєшся на це.",
        reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


@public.message(Command("donate"))
async def cmd_donate(m: Message):
    await show_donate(m)


@public.callback_query(F.data.startswith("star:"))
async def on_star(c: CallbackQuery, bot: Bot):
    try:
        n = int(c.data.split(":")[1])
    except ValueError:
        n = 0
    if not dn()["enabled"] or not 1 <= n <= 10000:
        await c.answer("Підтримка зараз недоступна", show_alert=True)
        return
    await bot.send_invoice(
        chat_id=c.message.chat.id, title="Підтримка проєкту",
        description=f"Добровільна підтримка графіка світла для П’ятихаток — {n} ⭐. Ім’я та @нік підтримувача публікуємо в каналі.",
        payload=f"donate:{n}", currency="XTR", prices=[LabeledPrice(label="Підтримка", amount=n)], provider_token="")
    await c.answer()


@public.pre_checkout_query()
async def on_pre_checkout(q: PreCheckoutQuery):
    if dn()["enabled"]:
        await q.answer(ok=True)
    else:
        await q.answer(ok=False, error_message="Підтримка тимчасово вимкнена")


@public.message(F.successful_payment)
async def on_paid(m: Message, bot: Bot):
    sp = m.successful_payment
    u = m.from_user
    name, uname = u.full_name, (u.username or "")
    log_donation(u.id, name, sp.total_amount, sp.telegram_payment_charge_id, uname)
    await m.answer("💛 Дякую за підтримку! Тебе буде згадано в каналі.")
    who = f"@{uname}" if uname else name
    for aid in ADMIN_IDS:
        try:
            await bot.send_message(aid, f"💛 Новая поддержка: {sp.total_amount} ⭐ от {name}" + (f" (@{uname})" if uname else " (без @ника)") + f"\n{sp.telegram_payment_charge_id}")
        except Exception:
            pass
    if CHANNEL_ID:
        try:
            await bot.send_message(CHANNEL_ID, f"💛 Дякуємо, {who}, за підтримку проєкту: {sp.total_amount} ⭐!")
        except Exception:
            logging.exception("Не удалось отправить благодарность в канал")


@admin.message(Command("thanks"))
async def cmd_thanks(m: Message, bot: Bot):
    arg = (m.text or "").split(maxsplit=1)[1:]
    if not arg:
        await m.answer("Формат: /thanks @нік (сума) — благодарность в канале тому, кто поддержал картой.\nПример: /thanks @ivan (100 грн)")
        return
    if not CHANNEL_ID:
        await m.answer("Канал не задан. Добавь бота в канал администратором и впиши CHANNEL_ID в start.bat.")
        return
    try:
        await bot.send_message(CHANNEL_ID, f"💛 Дякуємо {arg[0].strip()} за підтримку проєкту!")
    except Exception as e:
        await m.answer(f"Не получилось отправить в канал: {e!r}")
        return
    await m.answer("Опубликовал в канале.")


@public.message(Command("paysupport"))
async def cmd_paysupport(m: Message):
    PAYSUP.add(m.chat.id)
    await m.answer("Опиши питання щодо платежу або повернення зірок одним повідомленням — я передам його адміністратору.")


@public.message()
async def other(m: Message, bot: Bot):
    if m.chat.id in PAYSUP:
        PAYSUP.discard(m.chat.id)
        for aid in ADMIN_IDS:
            try:
                await bot.send_message(aid, f"❓ Вопрос по платежу от {m.from_user.full_name} (id {m.from_user.id}):")
                await m.forward(aid)
            except Exception:
                pass
        await m.answer("Передав адміністратору. Дякую!")
        return
    await m.answer("Команди: /today — графік, /group — обрати групу, /remind — нагадування, /donate — підтримати проєкт, /stop — відписатись")


async def on_error(event: ErrorEvent):
    logging.error("Ошибка в обработчике", exc_info=event.exception)
    m = event.update.message
    if m:
        try:
            await m.answer(f"Ошибка: {event.exception!r}")
        except Exception:
            pass
    return True


# ---------- канал, профиль бота, публичная ссылка ----------
POST_TASK = None


POST_KB = InlineKeyboardMarkup(inline_keyboard=[
    [InlineKeyboardButton(text="📅 График на сегодня", callback_data="post:today")],
    [InlineKeyboardButton(text="📅 График на завтра", callback_data="post:tomorrow")],
    [InlineKeyboardButton(text="❌ Отмена", callback_data="post:cancel")],
])


def schedule_caption(day, username):
    """Подпись под постом с графиком; в конце — ссылка-надпись «Сайт» (если адрес сайта известен)."""
    cap = html.escape(f"🔔 Графік на {day_label(day)}\nНагадування за {REMIND_MIN} хв — у боті @{username}")
    site = (STATE.get("site_url") or "").strip()
    if site.startswith(("http://", "https://")) and "localhost" not in site and "127.0.0.1" not in site:
        cap += f'\n🌐 <a href="{html.escape(site, quote=True)}">Сайт</a>'
    return cap


async def post_channel(bot, day="today"):
    """Выкладывает в канал ОДНО фото с графиком на выбранный день (сегодня или завтра)."""
    if not CHANNEL_ID or not day_has_data(day):
        return False
    img = await build(channel_image, day)
    if not img:
        return False
    try:
        me = await bot.get_me()
        cap = schedule_caption(day, me.username)
        await bot.send_photo(CHANNEL_ID, BufferedInputFile(img, f"{day}.png"), caption=cap, parse_mode="HTML")
        return True
    except Exception:
        logging.exception("Не удалось выложить в канал")
        return False


async def _delayed_post(bot):
    await asyncio.sleep(45)  # несколько правок подряд — один вопрос
    for aid in ADMIN_IDS:
        try:
            await bot.send_message(aid, "График обновлён. Какой график выложить в канал?", reply_markup=POST_KB)
        except Exception:
            logging.exception("Не удалось спросить про публикацию")


def schedule_channel_post(bot):
    global POST_TASK
    if not CHANNEL_ID:
        return
    if POST_TASK and not POST_TASK.done():
        POST_TASK.cancel()
    POST_TASK = asyncio.create_task(_delayed_post(bot))


DESC = ("Графік відключень світла для П’ятихаток (групи 2.1 і 12.1): картинка з графіком, оновлення та нагадування за "
        f"{REMIND_MIN} хв до відключення й увімкнення. Натисни «Почати».")
SHORT = "Графік світла в П’ятихатках і нагадування"
PUBLIC_CMDS = [
    BotCommand(command="today", description="Графік на сьогодні й завтра"),
    BotCommand(command="group", description="Обрати групу"),
    BotCommand(command="remind", description="Нагадування увімк/вимк"),
    BotCommand(command="stop", description="Відписатись"),
    BotCommand(command="donate", description="Підтримати проєкт"),
    BotCommand(command="paysupport", description="Питання щодо платежів"),
]
ADMIN_CMDS = [
    BotCommand(command="help", description="Команди адміністратора"),
    BotCommand(command="show", description="Показати графік"),
    BotCommand(command="post", description="Виставити в канал"),
    BotCommand(command="site", description="Посилання на сайт"),
    BotCommand(command="backup", description="Копія даних"),
    BotCommand(command="support", description="Підтримка: керування"),
    BotCommand(command="donations", description="Отримані платежі"),
    BotCommand(command="off", description="В канал: світло відключили"),
    BotCommand(command="on", description="В канал: світло увімкнули"),
]


async def update_profile(bot):
    """Кнопка «Сайт» в меню бота и описание — с актуальной ссылкой."""
    url = STATE.get("site_url")
    try:
        if url:
            await bot.set_chat_menu_button(menu_button=MenuButtonWebApp(text="🌐 Сайт", web_app=WebAppInfo(url=url)))
        else:
            await bot.set_chat_menu_button(menu_button=MenuButtonCommands())
        await bot.set_my_description(description=DESC + (f"\n\nСайт: {url}" if url else ""))
        await bot.set_my_short_description(short_description=SHORT)
    except Exception:
        logging.exception("Не удалось обновить профиль бота")


async def setup_commands(bot):
    try:
        await bot.set_my_commands(PUBLIC_CMDS)
        for aid in ADMIN_IDS:
            await bot.set_my_commands(ADMIN_CMDS + PUBLIC_CMDS, scope=BotCommandScopeChat(chat_id=aid))
    except Exception:
        logging.exception("Не удалось задать команды бота")


URL_RE = re.compile(r"https://[a-z0-9-]+\.trycloudflare\.com")


async def tunnel(bot):
    """Запускает cloudflared; новая публичная ссылка сама попадает в бота."""
    cmd = os.environ.get("CLOUDFLARED_CMD") or shutil.which("cloudflared")
    if not cmd:
        logging.info("cloudflared не найден: публичная ссылка не создаётся (winget install Cloudflare.cloudflared)")
        return
    while True:
        had = False
        try:
            proc = await asyncio.create_subprocess_exec(
                cmd, "tunnel", "--url", f"http://localhost:{PORT}",
                stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.STDOUT)
            while True:
                line = await proc.stdout.readline()
                if not line:
                    break
                m = URL_RE.search(line.decode(errors="ignore")) if not had else None
                if m:
                    had = True
                    STATE["site_url"] = m.group(0)
                    save()
                    logging.info("Публичная ссылка: %s", m.group(0))
                    await update_profile(bot)
                    for aid in ADMIN_IDS:
                        try:
                            await bot.send_message(aid, "🌐 Новая ссылка на сайт: " + m.group(0))
                        except Exception:
                            pass
            await proc.wait()
        except Exception:
            logging.exception("tunnel")
        if had:
            STATE["site_url"] = ""
            save()
            await update_profile(bot)
        await asyncio.sleep(30)


# ---------- фоновые задачи ----------
async def daily_backup(bot):
    n = now()
    if n.hour < 3 or STATE.get("backup") == n.date().isoformat():
        return
    STATE["backup"] = n.date().isoformat()
    save()
    for aid in ADMIN_IDS:
        try:
            await bot.send_document(
                aid, FSInputFile(DATA_FILE),
                caption="Резервная копия графика. Если хостинг потеряет данные, пришли этот файл боту — он всё восстановит.",
            )
        except Exception:
            logging.exception("Не удалось отправить копию %s", aid)


async def ticker(bot):
    last_ping = 0.0
    while True:
        try:
            rollover()
            for g, text in due_reminders():
                await send_to_subs(bot, g, text, remind_only=True)
            await daily_backup(bot)
            if SELF_URL and time.time() - last_ping > 600:
                last_ping = time.time()
                async with aiohttp.ClientSession() as s:
                    async with s.get(SELF_URL + "/health", timeout=aiohttp.ClientTimeout(total=15)):
                        pass
        except Exception:
            logging.exception("ticker")
        await asyncio.sleep(30)


# ---------- сайт ----------
async def index(_):
    return web.FileResponse(HERE / "index.html")


async def health(_):
    return web.Response(text="ok")


async def handle_import(bot, text):
    """График, присланный другим ботом по HTTP: записываем сами или спрашиваем админа."""
    rollover()
    found, day, warns = import_plan(text)
    if not found:
        for aid in ADMIN_IDS:
            try:
                await bot.send_message(aid, "Другой бот прислал текст, но я не нашёл в нём график:\n\n" + text[:500])
            except Exception:
                pass
        return {"ok": False, "error": "schedule not found in text"}
    if AUTO_IMPORT and day and not warns:
        changed = [g for g, ivs in found.items() if STATE["groups"][g][day] != ivs]
        if not changed:
            return {"ok": True, "applied": day, "changed": []}
        for g in changed:
            STATE["groups"][g][day] = found[g]
        touch()
        lines = "\n".join(f"Группа {g}: {fmt_list(found[g])}" for g in changed)
        for aid in ADMIN_IDS:
            try:
                await bot.send_message(aid, f"✅ Записал график от другого бота ({'завтра' if day == 'tomorrow' else 'сегодня'}):\n{lines}", reply_markup=menu())
            except Exception:
                pass
        await notify_changed(bot, changed)
        return {"ok": True, "applied": day, "changed": changed}
    note = "".join(f"\n⚠️ {w}" for w in warns)
    hint = f"\n(По тексту похоже на «{'завтра' if day == 'tomorrow' else 'сегодня'}»)" if day else "\n(День в тексте не нашёл)"
    lines = "\n".join(f"Группа {g}: {fmt_list(v)}" for g, v in found.items())
    for aid in ADMIN_IDS:
        PENDING[aid] = found
        try:
            await bot.send_message(aid, f"Другой бот прислал график. Нашёл:\n{lines}\n{note}\nКуда записать?{hint}", reply_markup=DAY_KB)
        except Exception:
            logging.exception("Не удалось спросить админа")
    return {"ok": True, "applied": None, "asked": True}


async def api_import(request):
    if not API_KEY or API_KEY.startswith("PASTE"):
        return web.json_response({"ok": False, "error": "API_KEY is not set"}, status=403)
    if not hmac.compare_digest(request.headers.get("X-Api-Key", ""), API_KEY):
        return web.json_response({"ok": False, "error": "wrong key"}, status=401)
    if request.content_length and request.content_length > 50000:
        return web.json_response({"ok": False, "error": "too large"}, status=413)
    raw = await request.text()
    try:
        data = json.loads(raw)
        text = data.get("text") if isinstance(data, dict) else raw
    except ValueError:
        text = raw
    if not isinstance(text, str) or not text.strip():
        return web.json_response({"ok": False, "error": "empty text"}, status=400)
    return web.json_response(await handle_import(request.app["bot"], text))


async def api(_):
    rollover()
    hist = {k: STATE["history"][k] for k in sorted(STATE["history"])[-7:]}
    d = dn()
    support = {"on": bool(d["enabled"]), "bot": BOT_USERNAME, "url": d["url"]}
    data = {"updated": STATE["updated"], "groups": STATE["groups"], "alert": STATE["alert"], "history": hist, "support": support}
    return web.json_response(data, headers={"Cache-Control": "no-store"})


SW_JS = """const C = "svitlo-v1";
self.addEventListener("install", e => { e.waitUntil(caches.open(C).then(c => c.addAll(["/"])).then(() => self.skipWaiting())); });
self.addEventListener("activate", e => { e.waitUntil(self.clients.claim()); });
self.addEventListener("fetch", e => {
  const u = new URL(e.request.url);
  if (e.request.method !== "GET" || u.origin !== location.origin) return;
  e.respondWith(fetch(e.request).then(r => { const cp = r.clone(); caches.open(C).then(c => c.put(e.request, cp)); return r; })
    .catch(() => caches.match(e.request)));
});
"""


async def manifest(_):
    data = {
        "name": "Світло в П’ятихатках", "short_name": "Світло", "lang": "uk", "start_url": "/", "display": "standalone",
        "background_color": "#eaf3ff", "theme_color": "#ffc83d",
        "icons": [{"src": "/icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any maskable"},
                  {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any maskable"}],
    }
    return web.json_response(data, content_type="application/manifest+json")


async def qr(request):
    """QR-код с адресом сайта (нужен пакет segno; без него просто 404)."""
    try:
        import segno
    except ImportError:
        raise web.HTTPNotFound()
    url = STATE.get("site_url") or str(request.url.origin())
    buf = io.BytesIO()
    segno.make(url, error="m").save(buf, kind="svg", scale=8, border=2)
    return web.Response(body=buf.getvalue(), content_type="image/svg+xml", headers={"Cache-Control": "no-store"})


async def sw(_):
    return web.Response(text=SW_JS, content_type="application/javascript", headers={"Cache-Control": "no-cache"})


def file_route(name):
    async def handler(_):
        p = HERE / name
        if not p.exists():
            raise web.HTTPNotFound()
        return web.FileResponse(p)
    return handler


async def main():
    global BOT_USERNAME
    bot = Bot(TOKEN)
    try:
        BOT_USERNAME = (await bot.get_me()).username or ""
    except Exception:
        logging.exception("get_me")
    dp = Dispatcher()
    dp.errors.register(on_error)
    dp.include_router(admin)
    dp.include_router(public)

    app = web.Application()
    app["bot"] = bot
    app.router.add_post("/api/import", api_import)
    app.router.add_get("/", index)
    app.router.add_get("/health", health)
    app.router.add_get("/api/schedule", api)
    app.router.add_get("/manifest.webmanifest", manifest)
    app.router.add_get("/sw.js", sw)
    app.router.add_get("/qr.svg", qr)
    app.router.add_get("/icon-192.png", file_route("icon-192.png"))
    app.router.add_get("/icon-512.png", file_route("icon-512.png"))
    runner = web.AppRunner(app)
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", PORT).start()
    logging.info("Сайт: http://localhost:%s", PORT)

    # На Render берём публичный адрес автоматически, локально — оставим пустым (будет cloudflared)
    STATE["site_url"] = SELF_URL or ""
    save()
    if STATE["site_url"]:
        logging.info("Публичная ссылка: %s", STATE["site_url"])
    asyncio.create_task(ticker(bot))
    asyncio.create_task(tunnel(bot))
    await setup_commands(bot)
    await update_profile(bot)
    await dp.start_polling(bot)


if __name__ == "__main__":
    asyncio.run(main())
