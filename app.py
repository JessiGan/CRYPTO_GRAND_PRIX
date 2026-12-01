from __future__ import annotations

import json
import math
import sys
import threading
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

UA_ALPHABET = "АБВГҐДЕЄЖЗИІЇЙКЛМНОПРСТУФХЦЧШЩЬЮЯ"

POLYBIUS_SYMBOLS = UA_ALPHABET + ".,_"

# Завдання 1. Цезар

def caesar_transform(text: str, shift: int) -> str:
    result = []
    for ch in text:
        upper = ch.upper()
        if upper in UA_ALPHABET:
            new = UA_ALPHABET[(UA_ALPHABET.index(upper) + shift) % len(UA_ALPHABET)]
            result.append(new if ch.isupper() else new.lower())
        else:
            result.append(ch)
    return "".join(result)

# Завдання 2. Віженер

def build_vigenere_square(rot: int = 0) -> list[list[str]]:
    n = len(UA_ALPHABET)
    return [[UA_ALPHABET[((row + rot) % n + col) % n] for col in range(n)] for row in range(n)]

def vigenere_process(text: str, key: str, mode: str = "encrypt", rot: int = 0) -> str:
    key = key.upper()
    if not key or any(ch not in UA_ALPHABET for ch in key):
        raise ValueError("Ключ Віженера повинен містити лише українські літери.")
    if mode not in ("encrypt", "decrypt"):
        raise ValueError("Некоректний режим Віженера.")

    # ROT уже врахований під час побудови квадрата.
    # Повторно додавати ROT до номера рядка тут не можна.
    square = build_vigenere_square(rot)
    k = 0
    out = []
    for ch in text:
        upper = ch.upper()
        if upper not in UA_ALPHABET:
            out.append(ch)
            continue
        row = UA_ALPHABET.index(key[k % len(key)])
        if mode == "encrypt":
            new = square[row][UA_ALPHABET.index(upper)]
        else:
            new = UA_ALPHABET[square[row].index(upper)]
        out.append(new if ch.isupper() else new.lower())
        k += 1
    return "".join(out)

# Завдання 3. Полібій 6×6

POLYBIUS_SQUARE = [list(POLYBIUS_SYMBOLS[i:i + 6]) for i in range(0, len(POLYBIUS_SYMBOLS), 6)]


def polybius_encrypt(text: str) -> str:
    out = []
    for ch in text.upper():
        if ch not in POLYBIUS_SYMBOLS:
            raise ValueError(f"Недопустимий символ для квадрата Полібія: {ch}")
        i = POLYBIUS_SYMBOLS.index(ch)
        out.append(f"{i // 6 + 1}{i % 6 + 1}")
    return " ".join(out)


def polybius_decrypt(cipher: str) -> str:
    tokens = cipher.replace(",", " ").split()
    if len(tokens) == 1 and tokens[0].isdigit() and len(tokens[0]) % 2 == 0:
        raw = tokens[0]
        tokens = [raw[i:i + 2] for i in range(0, len(raw), 2)]
    out = []
    for t in tokens:
        if len(t) != 2 or not t.isdigit():
            raise ValueError(f"Некоректна пара Полібія: {t}")
        r, c = int(t[0]), int(t[1])
        if not (1 <= r <= 6 and 1 <= c <= 6):
            raise ValueError(f"Координати поза межами квадрата: {t}")
        out.append(POLYBIUS_SQUARE[r - 1][c - 1])
    return "".join(out)

# Завдання 4. RSA

def extended_gcd(a: int, b: int):
    if b == 0:
        return a, 1, 0
    g, x1, y1 = extended_gcd(b, a % b)
    return g, y1, x1 - (a // b) * y1


def mod_inverse(a: int, m: int) -> int:
    g, x, _ = extended_gcd(a, m)
    if g != 1:
        raise ValueError(f"Оберненого елемента не існує: НСД({a}, {m}) = {g}")
    return x % m


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True

class Api:
    def config(self, _):
        return {
            "alphabet": UA_ALPHABET, "polybius": POLYBIUS_SQUARE,
        }

    def caesar(self, a):
        key = int(a["key"])
        return caesar_transform(a["text"], key if a["mode"] == "encrypt" else -key)

    def vigenere(self, a):
        return vigenere_process(a["text"], a["key"], a["mode"], int(a["rot"]))

    def vigenere_square(self, a):
        return build_vigenere_square(int(a["rot"]))

    def polybius(self, a):
        return polybius_encrypt(a["text"]) if a["mode"] == "encrypt" else polybius_decrypt(a["text"])

    def rsa(self, a):
        try:
            p, q, d, m = (int(a[k]) for k in ("p", "q", "d", "m"))
        except (KeyError, TypeError, ValueError):
            raise ValueError("p, q, d та M повинні бути цілими числами.")

        c_raw = str(a.get("c", "")).strip()
        if not c_raw:
            raise ValueError("Поле C не може бути порожнім.")

        if p <= 1 or q <= 1:
            raise ValueError("p та q повинні бути більшими за 1.")
        if not is_prime(p):
            raise ValueError(f"p = {p} не є простим числом.")
        if not is_prime(q):
            raise ValueError(f"q = {q} не є простим числом.")
        if p == q:
            raise ValueError("p та q повинні бути різними простими числами.")
        if d <= 0:
            raise ValueError("d повинно бути додатним цілим числом.")
        if m < 0:
            raise ValueError("M не може бути від'ємним.")

        n, phi = p * q, (p - 1) * (q - 1)
        e = mod_inverse(d, phi)

        # За умовою варіанта M може бути більшим за N.
        # У такому випадку розбиваємо десятковий запис M на блоки по 5 цифр.
        # Для малих N розмір автоматично зменшується, щоб кожен блок був < N.
        block_size = min(5, max(1, len(str(n - 1))))
        m_text = str(m)
        if m < n:
            m_blocks = [m]
        else:
            m_blocks = [int(m_text[i:i + block_size]) for i in range(0, len(m_text), block_size)]
            if any(block >= n for block in m_blocks):
                raise ValueError("Не вдалося сформувати блоки M, менші за N.")

        enc_blocks = [pow(block, e, n) for block in m_blocks]
        enc = " ".join(str(block) for block in enc_blocks)

        c_tokens = c_raw.replace(",", " ").split()
        try:
            c_blocks = [int(token) for token in c_tokens]
        except ValueError:
            raise ValueError("C повинно містити одне або кілька цілих чисел, розділених пробілами.")
        if any(block < 0 for block in c_blocks):
            raise ValueError("Блоки C не можуть бути від'ємними.")
        if any(block >= n for block in c_blocks):
            raise ValueError(f"Кожен блок C повинен бути меншим за N = {n}.")

        dec_blocks = [pow(block, d, n) for block in c_blocks]
        if len(dec_blocks) == 1:
            dec = str(dec_blocks[0])
        else:
            # Для багатоблокового повідомлення всі проміжні блоки мають
            # фіксовану довжину, а останній блок може бути коротшим.
            # Тому нулі додаємо лише до блоків між першим і останнім,
            # а останній залишаємо без доповнення.
            middle = "".join(str(block).zfill(block_size) for block in dec_blocks[1:-1])
            last = str(dec_blocks[-1])
            dec = str(dec_blocks[0]) + middle + last

        return {
            "n": str(n), "phi": str(phi), "e": str(e),
            "Ek": f"({e}, {n})", "Dk": f"({d}, {n})",
            "enc": enc, "dec": dec,
            "steps": f"НСД(d, φ) = {math.gcd(d, phi)};  e·d mod φ = {(e * d) % phi}",
            "warnings": [],
        }

API = Api()
BASE = Path(__file__).resolve().parent
HTML = BASE / "index.html"
STATIC = BASE / "static"
MIME = {
    ".css": "text/css; charset=utf-8",
    ".js": "text/javascript; charset=utf-8",
    ".jpg": "image/jpeg",
    ".jpeg": "image/jpeg",
    ".png": "image/png",
    ".webp": "image/webp",
}


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def _send(self, code, body, ctype):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        if self.path in ("/", "/index.html"):
            self._send(200, HTML.read_bytes(), "text/html; charset=utf-8")
        elif self.path.startswith("/static/"):
            f = (STATIC / self.path.removeprefix("/static/").split("?")[0]).resolve()
            if f.is_relative_to(STATIC.resolve()) and f.is_file():
                self._send(200, f.read_bytes(), MIME[f.suffix])
            else:
                self._send(404, b"not found", "text/plain")
        else:
            self._send(404, b"not found", "text/plain")

    def do_POST(self):
        name = self.path.removeprefix("/api/")
        try:
            data = json.loads(self.rfile.read(int(self.headers.get("Content-Length", 0))) or b"{}")
            result = getattr(API, name)(data)
            payload = {"result": result}
        except Exception as exc:
            payload = {"error": str(exc)}
        self._send(200, json.dumps(payload, ensure_ascii=False).encode("utf-8"),
                    "application/json; charset=utf-8")


def self_test():
    sample = "ПЕРЕВІРКА"

    # Цезар
    c = caesar_transform(sample, 4)
    assert caesar_transform(c, -4) == sample
    assert caesar_transform("ДЖАФАРОВА АМІНА ВАГІФІВНА", 4) == "ЗЇҐШҐФТЕҐ ҐРЛСҐ ЕҐЄЛШЛЕСҐ"

    # Віженер
    v = vigenere_process(sample, "КЛЮЧ", "encrypt", 2)
    assert vigenere_process(v, "КЛЮЧ", "decrypt", 2) == sample
    assert vigenere_process(
        "ДЖАФАРОВААМІНАВАГІФІВНА", "КАКТУС", "encrypt", 2
    ) == "СИМЛХИБҐМФЖБАВОФШБЄЙОЖХ"

    # Полібій
    assert polybius_decrypt(polybius_encrypt(sample)) == sample
    assert polybius_encrypt("ДЖАФАРОВААМІНАВАГІФІВНА") == (
        "16 23 11 51 11 43 41 13 11 11 35 26 36 11 13 11 14 26 51 26 13 36 11"
    )

    # RSA: варіант 4 із методичних матеріалів — M > N, тому є кілька блоків.
    rsa4 = API.rsa({
        "p": "101377", "q": "11239", "d": "344991259",
        "m": "2897878135", "c": "20979746",
    })
    assert rsa4["n"] == "1139376103"
    assert rsa4["phi"] == "1139263488"
    assert rsa4["e"] == "774872083"
    assert rsa4["enc"] == "733252843 932716438"
    assert rsa4["dec"] == "299254022"

    # RSA: варіант 9 — M < N, тому шифрується одним блоком.
    rsa9 = API.rsa({
        "p": "138427", "q": "230081", "d": "5116414189",
        "m": "2897878135", "c": "20979746",
    })
    assert rsa9["n"] == "31849422587"
    assert rsa9["phi"] == "31849054080"
    assert rsa9["e"] == "13177189"
    assert rsa9["enc"] == "21044487986"
    assert rsa9["dec"] == "23376503383"

    # RSA: довільне багатоблокове число з коротким останнім блоком.
    # Перевіряємо, що останній блок НЕ доповнюється нулями при відновленні M.
    rsa_generic = API.rsa({
        "p": "101377", "q": "11239", "d": "344991259",
        "m": "12345678901", "c": "20979746",
    })
    rsa_roundtrip = API.rsa({
        "p": "101377", "q": "11239", "d": "344991259",
        "m": "12345678901", "c": rsa_generic["enc"],
    })
    assert rsa_roundtrip["dec"] == "12345678901"

    print("Цезар:", c, "\nВіженер:", v, "\nПолібій:", polybius_encrypt(sample))
    print("RSA: контрольні тести пройдено")
    print("Самоперевірка OK")

def main():
    if "--selftest" in sys.argv:
        return self_test()

    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    url = f"http://127.0.0.1:{server.server_address[1]}/"

    threading.Thread(
        target=server.serve_forever,
        daemon=True
    ).start()

    print(f"Сайт запущено: {url}")
    print("Для завершення роботи натисніть Ctrl+C.")

    webbrowser.open(url)

    try:
        threading.Event().wait()
    except KeyboardInterrupt:
        print("\nЗавершення роботи...")
        server.shutdown()

if __name__ == "__main__":
    main()