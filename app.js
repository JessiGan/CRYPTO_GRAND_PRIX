/* утиліти */
const $ = (s, r = document) => r.querySelector(s);
const $$ = (s, r = document) => [...r.querySelectorAll(s)];
let CFG = null, cleanup = null;


/* =========================================================
   ЛОКАЛЬНА КРИПТОГРАФІЯ
   Сайт працює без Python API-сервера.
   ========================================================= */

const UA_ALPHABET = "АБВГҐДЕЄЖЗИІЇЙКЛМНОПРСТУФХЦЧШЩЬЮЯ";
const POLYBIUS_SYMBOLS = UA_ALPHABET + ".,_";
const POLYBIUS_SQUARE = Array.from(
  {length: 6},
  (_, r) => POLYBIUS_SYMBOLS.slice(r * 6, r * 6 + 6).split('')
);

function caesarTransform(text, shift) {
  const result = [];
  for (const ch of text) {
    const upper = ch.toUpperCase();
    const index = UA_ALPHABET.indexOf(upper);
    if (index === -1) {
      result.push(ch);
      continue;
    }
    const newChar = UA_ALPHABET[
      ((index + shift) % UA_ALPHABET.length + UA_ALPHABET.length) %
      UA_ALPHABET.length
    ];
    result.push(ch === ch.toUpperCase() ? newChar : newChar.toLowerCase());
  }
  return result.join('');
}

function buildVigenereSquare(rot = 0) {
  const n = UA_ALPHABET.length;
  rot = Number(rot);
  return Array.from(
    {length: n},
    (_, row) => Array.from(
      {length: n},
      (_, col) => UA_ALPHABET[
        (((row + rot) % n + n) % n + col) % n
      ]
    )
  );
}

function vigenereProcess(text, key, mode = "encrypt", rot = 0) {
  key = String(key).toUpperCase();

  if (!key || [...key].some(ch => !UA_ALPHABET.includes(ch))) {
    throw new Error("Ключ Віженера повинен містити лише українські літери.");
  }
  if (!["encrypt", "decrypt"].includes(mode)) {
    throw new Error("Некоректний режим Віженера.");
  }

  const square = buildVigenereSquare(rot);
  let k = 0;
  const out = [];

  for (const ch of text) {
    const upper = ch.toUpperCase();
    if (!UA_ALPHABET.includes(upper)) {
      out.push(ch);
      continue;
    }

    const row = UA_ALPHABET.indexOf(key[k % key.length]);
    let next;

    if (mode === "encrypt") {
      next = square[row][UA_ALPHABET.indexOf(upper)];
    } else {
      const col = square[row].indexOf(upper);
      if (col === -1) {
        throw new Error(`Літера ${upper} не знайдена у рядку квадрата Віженера.`);
      }
      next = UA_ALPHABET[col];
    }

    out.push(ch === ch.toUpperCase() ? next : next.toLowerCase());
    k++;
  }

  return out.join('');
}

function polybiusEncrypt(text) {
  const out = [];
  for (const ch of text.toUpperCase()) {
    const i = POLYBIUS_SYMBOLS.indexOf(ch);
    if (i === -1) {
      throw new Error(`Недопустимий символ для квадрата Полібія: ${ch}`);
    }
    out.push(`${Math.floor(i / 6) + 1}${i % 6 + 1}`);
  }
  return out.join(" ");
}

function polybiusDecrypt(cipher) {
  let tokens = String(cipher).replace(/,/g, " ").split(/\s+/).filter(Boolean);

  if (
    tokens.length === 1 &&
    /^\d+$/.test(tokens[0]) &&
    tokens[0].length % 2 === 0
  ) {
    const raw = tokens[0];
    tokens = [];
    for (let i = 0; i < raw.length; i += 2) {
      tokens.push(raw.slice(i, i + 2));
    }
  }

  const out = [];
  for (const t of tokens) {
    if (t.length !== 2 || !/^\d+$/.test(t)) {
      throw new Error(`Некоректна пара Полібія: ${t}`);
    }

    const r = Number(t[0]);
    const c = Number(t[1]);

    if (!(r >= 1 && r <= 6 && c >= 1 && c <= 6)) {
      throw new Error(`Координати поза межами квадрата: ${t}`);
    }

    out.push(POLYBIUS_SQUARE[r - 1][c - 1]);
  }
  return out.join('');
}

/* RSA — BigInt, щоб великі числа не втрачали точність */
function gcdBigInt(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b !== 0n) {
    [a, b] = [b, a % b];
  }
  return a;
}

function extendedGcdBigInt(a, b) {
  if (b === 0n) return {g: a, x: 1n, y: 0n};
  const r = extendedGcdBigInt(b, a % b);
  return {g: r.g, x: r.y, y: r.x - (a / b) * r.y};
}

function modInverseBigInt(a, m) {
  const r = extendedGcdBigInt(a, m);
  if (r.g !== 1n) {
    throw new Error(`Оберненого елемента не існує: НСД(${a}, ${m}) = ${r.g}`);
  }
  return ((r.x % m) + m) % m;
}

function modPowBigInt(base, exponent, modulus) {
  let result = 1n;
  base = ((base % modulus) + modulus) % modulus;

  while (exponent > 0n) {
    if (exponent % 2n === 1n) result = (result * base) % modulus;
    base = (base * base) % modulus;
    exponent /= 2n;
  }
  return result;
}

function isPrimeBigInt(n) {
  if (n < 2n) return false;

  const bases = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n];

  for (const p of bases) {
    if (n % p === 0n) return n === p;
  }

  let d = n - 1n;
  let s = 0;
  while (d % 2n === 0n) {
    d /= 2n;
    s++;
  }

  for (const a of bases) {
    if (a >= n) continue;

    let x = modPowBigInt(a, d, n);
    if (x === 1n || x === n - 1n) continue;

    let passed = false;
    for (let r = 1; r < s; r++) {
      x = modPowBigInt(x, 2n, n);
      if (x === n - 1n) {
        passed = true;
        break;
      }
    }

    if (!passed) return false;
  }

  return true;
}

function rsaProcess(a) {
  let p, q, d, m;

  try {
    p = BigInt(a.p);
    q = BigInt(a.q);
    d = BigInt(a.d);
    m = BigInt(a.m);
  } catch {
    throw new Error("p, q, d та M повинні бути цілими числами.");
  }

  const cRaw = String(a.c ?? "").trim();
  if (!cRaw) throw new Error("Поле C не може бути порожнім.");

  if (p <= 1n || q <= 1n) throw new Error("p та q повинні бути більшими за 1.");
  if (!isPrimeBigInt(p)) throw new Error(`p = ${p} не є простим числом.`);
  if (!isPrimeBigInt(q)) throw new Error(`q = ${q} не є простим числом.`);
  if (p === q) throw new Error("p та q повинні бути різними простими числами.");
  if (d <= 0n) throw new Error("d повинно бути додатним цілим числом.");
  if (m < 0n) throw new Error("M не може бути від'ємним.");

  const n = p * q;
  const phi = (p - 1n) * (q - 1n);
  const e = modInverseBigInt(d, phi);

  const blockSize = Math.min(5, Math.max(1, String(n - 1n).length));
  const mText = String(m);
  let mBlocks;

  if (m < n) {
    mBlocks = [m];
  } else {
    mBlocks = [];
    for (let i = 0; i < mText.length; i += blockSize) {
      mBlocks.push(BigInt(mText.slice(i, i + blockSize)));
    }
    if (mBlocks.some(block => block >= n)) {
      throw new Error("Не вдалося сформувати блоки M, менші за N.");
    }
  }

  const encBlocks = mBlocks.map(block => modPowBigInt(block, e, n));
  const enc = encBlocks.map(block => block.toString()).join(" ");

  const cTokens = cRaw.replace(/,/g, " ").split(/\s+/).filter(Boolean);
  let cBlocks;
  try {
    cBlocks = cTokens.map(token => BigInt(token));
  } catch {
    throw new Error("C повинно містити одне або кілька цілих чисел, розділених пробілами.");
  }

  if (cBlocks.some(block => block < 0n)) {
    throw new Error("Блоки C не можуть бути від'ємними.");
  }
  if (cBlocks.some(block => block >= n)) {
    throw new Error(`Кожен блок C повинен бути меншим за N = ${n}.`);
  }

  const decBlocks = cBlocks.map(block => modPowBigInt(block, d, n));
  let dec;

  if (decBlocks.length === 1) {
    dec = String(decBlocks[0]);
  } else {
    const middle = decBlocks
      .slice(1, -1)
      .map(block => String(block).padStart(blockSize, "0"))
      .join("");
    dec = String(decBlocks[0]) + middle + String(decBlocks[decBlocks.length - 1]);
  }

  return {
    n: String(n),
    phi: String(phi),
    e: String(e),
    Ek: `(${e}, ${n})`,
    Dk: `(${d}, ${n})`,
    enc,
    dec,
    steps: `НСД(d, φ) = ${gcdBigInt(d, phi)};  e·d mod φ = ${(e * d) % phi}`,
    warnings: []
  };
}

async function api(name, data = {}) {
  switch (name) {
    case "config":
      return {alphabet: UA_ALPHABET, polybius: POLYBIUS_SQUARE};

    case "caesar": {
      const key = Number.parseInt(data.key, 10);
      if (Number.isNaN(key)) throw new Error("Ключ Цезаря повинен бути числом.");
      return caesarTransform(
        data.text,
        data.mode === "encrypt" ? key : -key
      );
    }

    case "vigenere":
      return vigenereProcess(data.text, data.key, data.mode, Number(data.rot));

    case "vigenere_square":
      return buildVigenereSquare(Number(data.rot || 0));

    case "polybius":
      return data.mode === "encrypt"
        ? polybiusEncrypt(data.text)
        : polybiusDecrypt(data.text);

    case "rsa":
      return rsaProcess(data);

    default:
      throw new Error(`Невідомий API-запит: ${name}`);
  }
}

function toast(msg) {
  const t = $('#toast'); t.textContent = msg; t.classList.add('show');
  clearTimeout(toast.h); toast.h = setTimeout(() => t.classList.remove('show'), 3500);
}
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;'}[c]));
async function guard(fn) { try { await fn(); } catch (e) { toast(e.message || String(e)); } }

/* теми */
const THEMES = {
  'Red Bull': ['#3671c6', '#5b91e8'],
  'Ferrari': ['#e8002d', '#ff3158'],
  'McLaren': ['#ff8000', '#ffa333'],
  'Mercedes': ['#00d2be', '#35f0df'],
};
const TEAM_META = {
  'Red Bull': {short:'RB', full:'Red Bull Racing', sub:'RACING BULLS'},
  'Ferrari': {short:'SF', full:'Scuderia Ferrari', sub:'MARANELLO'},
  'McLaren': {short:'MCL', full:'McLaren', sub:'PAPAYA RACING'},
  'Mercedes': {short:'AMG', full:'Mercedes-AMG', sub:'SILVER ARROWS'},
};
function setTheme(name) {
  const active = THEMES[name] ? name : 'Red Bull';
  const [a, b] = THEMES[active];
  document.documentElement.style.setProperty('--accent', a);
  document.documentElement.style.setProperty('--accent2', b);
  localStorage.setItem('cgp-theme', active);
  $$('.active-team-name').forEach(el => { el.textContent = active.toUpperCase(); el.title = active; });
  $$('.theme-card').forEach(el => {
    const on = el.dataset.theme === active;
    el.classList.toggle('on', on);
    el.setAttribute('aria-checked', on ? 'true' : 'false');
  });
}
const themePicker = $('#teamTheme');
(() => {
  const style = document.createElement('style');
  style.textContent = `
    .theme-picker{position:relative;display:block;min-width:280px;z-index:20}
    .theme-trigger{width:100%;display:flex;align-items:center;gap:12px;padding:10px 12px;border:1px solid rgba(255,255,255,.12);border-radius:14px;background:linear-gradient(135deg,rgba(255,255,255,.08),rgba(255,255,255,.035));color:#fff;cursor:pointer;text-align:left;box-shadow:0 8px 24px rgba(0,0,0,.16);transition:.2s}
    .theme-trigger:hover,.theme-picker.open .theme-trigger{border-color:var(--accent);box-shadow:0 0 0 1px color-mix(in srgb,var(--accent) 35%,transparent),0 10px 28px rgba(0,0,0,.22)}
    .theme-trigger .theme-mark,.theme-option .theme-mark{flex:0 0 auto;width:40px;height:40px}
    .theme-trigger .theme-copy,.theme-option .theme-copy{display:flex;flex-direction:column;min-width:0;flex:1}
    .theme-trigger .theme-copy b,.theme-option .theme-copy b{font-size:13px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
    .theme-trigger .theme-copy small,.theme-option .theme-copy small{margin-top:2px;opacity:.55;font-size:9px;letter-spacing:.12em}
    .theme-arrow{font-size:16px;opacity:.65;transition:.2s}.theme-picker.open .theme-arrow{transform:rotate(180deg)}
    .theme-menu{position:absolute;top:calc(100% + 8px);left:0;right:0;padding:7px;display:none;border:1px solid rgba(255,255,255,.12);border-radius:16px;background:rgba(28,10,42,.98);backdrop-filter:blur(18px);box-shadow:0 18px 45px rgba(0,0,0,.4)}
    .theme-picker.open .theme-menu{display:grid;gap:5px}
    .theme-option{width:100%;display:flex;align-items:center;gap:11px;padding:8px;border:1px solid transparent;border-radius:12px;background:transparent;color:#fff;cursor:pointer;text-align:left;transition:.16s}
    .theme-option:hover{background:rgba(255,255,255,.07);border-color:rgba(255,255,255,.1)}
    .theme-option.on{background:color-mix(in srgb,var(--team-accent) 15%,transparent);border-color:color-mix(in srgb,var(--team-accent) 45%,transparent)}
    .theme-option:nth-child(1){--team-accent:#3671c6}.theme-option:nth-child(2){--team-accent:#e8002d}.theme-option:nth-child(3){--team-accent:#ff8000}.theme-option:nth-child(4){--team-accent:#00d2be}
    .theme-option .theme-mark{border-radius:10px;display:grid;place-items:center;font-weight:900;font-size:10px;background:var(--team-accent);box-shadow:0 0 16px color-mix(in srgb,var(--team-accent) 38%,transparent)}
    .theme-option .theme-check{opacity:0;color:var(--team-accent);font-weight:900}.theme-option.on .theme-check{opacity:1}
    .race-help-toggle{display:flex;align-items:center;justify-content:center;width:100%;margin-top:10px}
    .race-help-toggle .btn{width:100%}
    .race-help{display:none!important}.race-help.open{display:block!important}
  `;
  document.head.appendChild(style);

  if (!themePicker) return;
  const current = localStorage.getItem('cgp-theme') || 'Red Bull';
  const card = n => {
    const m = TEAM_META[n];
    return `<span class="theme-mark"><span>${m.short}</span></span><span class="theme-copy"><b>${m.full}</b><small>${m.sub}</small></span><span class="theme-check">✓</span>`;
  };
  themePicker.classList.add('theme-picker');
  themePicker.innerHTML = `<button type="button" class="theme-trigger" aria-expanded="false">${card(current)}<span class="theme-arrow">⌄</span></button><div class="theme-menu" role="radiogroup" aria-label="Команди">${Object.keys(THEMES).map(n => `<button type="button" class="theme-option" data-theme="${n}" role="radio" aria-checked="${n===current}">${card(n)}</button>`).join('')}</div>`;
  const trigger = $('.theme-trigger', themePicker), menu = $('.theme-menu', themePicker);
  const refresh = name => {
    trigger.innerHTML = card(name) + '<span class="theme-arrow">⌄</span>';
    $$('.theme-option', menu).forEach(b => { const on=b.dataset.theme===name; b.classList.toggle('on',on); b.setAttribute('aria-checked',on); });
  };
  trigger.onclick = e => { e.stopPropagation(); const open=themePicker.classList.toggle('open'); trigger.setAttribute('aria-expanded',open); };
  $$('.theme-option', menu).forEach(btn => btn.onclick = e => { e.stopPropagation(); setTheme(btn.dataset.theme); refresh(btn.dataset.theme); themePicker.classList.remove('open'); trigger.setAttribute('aria-expanded','false'); });
  document.addEventListener('click', e => { if (!themePicker.contains(e.target)) { themePicker.classList.remove('open'); trigger.setAttribute('aria-expanded','false'); } });
  refresh(current);
})();
setTheme(localStorage.getItem('cgp-theme') || 'Red Bull');


/*ФОТО*/

const PHOTO = {
  home: 'photos/home.jpg',
  caesar: 'photos/caesar.jpg',
  vigenere: 'photos/vigenere.jpg',
  polybius: 'photos/polybius.jpg',
  rsa: 'photos/rsa.jpg',
  f1: 'photos/f1.jpg',
  race: 'photos/race.jpg',
  driver: 'photos/driver.jpg',
  garage: 'photos/garage.jpg',
};

function usePhoto(el, key) {
  if (!el || !PHOTO[key]) return;

  el.style.setProperty('--img', `url("${PHOTO[key]}")`);
  el.classList.add('loaded');
}

const hydratePhotos = () => {
  $$('.photo[data-ph]').forEach(el => {
    usePhoto(el, el.dataset.ph);
  });
};

/* спільні блоки*/
const head = (key, kicker, title, text) => `
  <section class="photo pagehead" data-ph="${key}"><div class="in">
    <div class="eyebrow">${kicker}</div><h1>${title}</h1><p>${text}</p></div>
    <div class="livebox"><small>ACTIVE TEAM</small><b class="active-team-name">${esc(localStorage.getItem('cgp-theme') || 'Red Bull').toUpperCase()}</b></div></section>`;

function bindTilt() {
  $$('.tilt').forEach(el => {
    el.onmousemove = e => {
      const r = el.getBoundingClientRect();
      el.style.setProperty('--ry', ((e.clientX - r.left) / r.width - .5) * 9 + 'deg');
      el.style.setProperty('--rx', (-((e.clientY - r.top) / r.height - .5)) * 9 + 'deg');
    };
    el.onmouseleave = () => { el.style.setProperty('--rx', '0deg'); el.style.setProperty('--ry', '0deg'); };
  });
}

/* календар F1 */
const CAL = [
  {r: 23, short: 'QATAR', name: 'QATAR GRAND PRIX', start: Date.UTC(2026, 10, 29, 16, 0)},
  {r: 24, short: 'ABU DHABI', name: 'ABU DHABI GRAND PRIX', start: Date.UTC(2026, 11, 6, 13, 0)},
];
const DUR = 2 * 3600e3;
const fmtDate = ms => new Date(ms).toLocaleDateString('uk-UA', {weekday: 'short', day: 'numeric', month: 'short'});
let timer = null;
function nextRaceCard() {
  const now = Date.now(), idx = CAL.findIndex(r => r.start + DUR > now);
  const left = CAL.filter(r => r.start + DUR > now).length;
  const race = CAL[idx];
  return `<div class="card">
    <div class="row" style="justify-content:space-between"><span class="eyebrow">${race ? 'NEXT RACE · ROUND ' + race.r : 'SEASON 2026'}</span>
    <span class="chip fill">${race ? (left === 1 ? 'FINAL RACE' : left + ' RACES LEFT') : 'CHEQUERED FLAG'}</span></div>
    <h2 style="margin-top:8px;font-size:26px">${race ? race.name : 'SEASON COMPLETE'}</h2>
    <div class="count" id="count">—</div><div class="muted" id="countsub"></div>
    <div class="races">${CAL.map((r, i) => `<div class="rtile ${i === idx ? 'next' : ''}">
      <small>R${r.r}${r.start + DUR <= now ? ' ✓' : ''}</small><b>${r.short}</b><span>${fmtDate(r.start)}</span></div>`).join('')}</div></div>`;
}
function tickCount() {
  const el = $('#count'); if (!el) return;
  const now = Date.now(), race = CAL.find(r => r.start + DUR > now);
  if (!race) { el.textContent = '🏁 FINISH'; $('#countsub').textContent = 'Усі етапи сезону 2026 проїхано.'; return; }
  const d = race.start - now;
  if (d <= 0) { el.textContent = 'LIGHTS OUT'; el.style.color = 'var(--green)'; $('#countsub').textContent = 'Гонка триває просто зараз'; return; }
  const p = n => String(n).padStart(2, '0');
  el.textContent = `${p(Math.floor(d / 864e5))} d  ${p(Math.floor(d % 864e5 / 36e5))} h  ${p(Math.floor(d % 36e5 / 6e4))} m  ${p(Math.floor(d % 6e4 / 1e3))} s`;
  $('#countsub').textContent = 'Старт: ' + new Date(race.start).toLocaleString('uk-UA', {weekday: 'short', day: 'numeric', month: 'short', hour: '2-digit', minute: '2-digit'}) + ' (≈, локальний час)';
}

/* сторінки */
const PAGES = {};
const NAV = [['home', '◆', 'HOME'], ['caesar', '01', 'CAESAR'], ['vigenere', '02', 'VIGENÈRE'], ['polybius', '03', 'POLYBIUS'],
            ['rsa', '04', 'RSA'], ['f1', 'F1', 'GARAGE'], ['race', 'GP', 'MINI RACE']];

/* ---- HOME ---- */
PAGES.home = () => {
  const mods = [
    ['caesar', '01', 'CAESAR', 'Шифр з циклічним зсувом'],
    ['vigenere', '02', 'VIGENÈRE', 'Поліалфавітний шифр'],
    ['polybius', '03', 'POLYBIUS', 'Координатна заміна'],
    ['rsa', '04', 'RSA', 'Асиметрична криптосистема'],
  ];
  $('#view').innerHTML = `<div class="page stack">
    <section class="photo hero" data-ph="home"><div class="in">
      <div class="eyebrow">CRYPTO ENGINEERING / TEAM OPERATIONS</div>
      <h1>CRYPTO <em>GRAND PRIX</em></h1>
      <p style="color:#cfcfd8;max-width:520px">Криптографічний гоночний центр</p>
      <div class="telemetry"><div><small>CRYPTO MODULES</small><b style="color:var(--accent2)">04</b></div>
        <div><small>ACTIVE TEAM</small><b class="active-team-name">${esc(localStorage.getItem('cgp-theme') || 'Red Bull').toUpperCase()}</b></div></div></section>
    ${nextRaceCard()}
    <div class="row" style="justify-content:space-between"><span class="eyebrow m">01 — CRYPTO MODULES</span><span class="eyebrow">SELECT A SESSION ▸</span></div>
    <div class="grid g4" style="margin-top:-6px">${mods.map(m => `
      <div class="card mod tilt" data-go="${m[0]}"><div class="photo" data-ph="${m[0]}"><div class="in"><div class="num">${m[1]}</div></div></div>
      <div class="body"><h3>${m[2]}</h3><p>${m[3]}</p></div></div>`).join('')}</div>
    <div class="grid g32">
      <section class="photo tilt" data-ph="race" data-go="race" style="min-height:200px"><div class="in">
        <div class="eyebrow">05 / BONUS SESSION</div><h2 style="font-size:28px">MINI GRAND PRIX</h2>
        <p style="color:#cfcfd8"> Гонка: обжени суперників і збирай очки.</p>
        <div><button class="btn" data-go="race">ENTER THE TRACK ▸</button></div></div></section>
      <section class="photo" data-ph="driver" style="min-height:200px"><div class="in">
        <div class="eyebrow">DRIVER PROFILE / STUDENT</div><h2>ДЖАФАРОВА АМІНА</h2>
        <p class="muted" style="font:12px var(--mono)">STUDENT / DRIVER PROFILE</p></div></section>
    </div></div>`;
  tickCount(); timer = setInterval(tickCount, 1000);
};

/* CAESAR */
PAGES.caesar = () => {
  $('#view').innerHTML = `<div class="page stack">
    ${head('caesar', 'ЗАВДАННЯ 01 / SUBSTITUTION CIPHER', 'ШИФР ЦЕЗАРЯ', `Простий шифр зсуву`)}
    <div class="grid g2">
      <div class="card"><div class="eyebrow">01 / INPUT DATA</div>
        <label class="f">ВІДКРИТИЙ АБО ЗАШИФРОВАНИЙ ТЕКСТ</label><textarea class="field" id="in"></textarea>
        <div class="row" style="margin-top:16px"><label class="f" style="margin:0">KEY K</label>
          <input class="field short" id="key"><div style="flex:1"></div>
          <button class="btn ghost" id="clear">ОЧИСТИТИ</button></div></div>
      <div class="card"><div class="eyebrow" style="color:var(--amber)">02 / OUTPUT DATA</div>
        <label class="f">РЕЗУЛЬТАТ ОБРОБКИ</label><div class="field out" id="out"></div>
        <div class="row" style="margin-top:16px"><button class="btn" id="enc">ЗАШИФРУВАТИ ▸</button>
          <button class="btn ghost" id="dec">РОЗШИФРУВАТИ</button><div style="flex:1"></div><button class="btn ghost" id="copy">COPY</button></div></div></div>
    <div class="card"><div class="row" style="justify-content:space-between"><span class="eyebrow">03 / SHIFT TELEMETRY</span>
      <span class="chip" id="shiftinfo"></span></div><div class="strip" id="strip"></div></div></div>`;
  const run = mode => guard(async () => { $('#out').textContent = await api('caesar', {text: $('#in').value, key: $('#key').value, mode}); });
  $('#enc').onclick = () => run('encrypt'); $('#dec').onclick = () => run('decrypt');
  $('#clear').onclick = () => { $('#in').value = ''; $('#out').textContent = ''; $('#in').focus(); };
  $('#copy').onclick = () => navigator.clipboard.writeText($('#out').textContent).then(() => toast('Скопійовано'), () => {});
  const draw = () => {
    const k = parseInt($('#key').value), A = CFG.alphabet, n = A.length;
    if (isNaN(k)) { $('#shiftinfo').textContent = 'INVALID KEY'; return; }
    const s = ((k % n) + n) % n; $('#shiftinfo').textContent = `K = ${k} / SHIFT ${s}`;
    $('#strip').innerHTML =
      `<div class="line"><span class="tag">IN</span>${[...A].map(c => `<div class="cell">${c}</div>`).join('')}</div>` +
      `<div class="line"><span class="tag">OUT</span>${[...A].map((c, i) => `<div class="cell o ${i === 0 ? 'hl' : ''}">${A[(i + s) % n]}</div>`).join('')}</div>`;
  };
  $('#key').oninput = draw; draw();
};

/* VIGENERE */
PAGES.vigenere = () => {
  $('#view').innerHTML = `<div class="page stack">
    ${head('vigenere', 'ЗАВДАННЯ 02 / POLYALPHABETIC CIPHER', 'КВАДРАТ ВІЖЕНЕРА', 'Шифр із ключовим словом')}
    <div class="grid g2">
      <div class="card"><div class="eyebrow">01 / INPUT </div>
        <label class="f">ВІДКРИТИЙ / ЗАШИФРОВАНИЙ ТЕКСТ</label><textarea class="field" id="in"></textarea>
        <div class="row" style="margin-top:16px"><label class="f" style="margin:0">KEY</label><input class="field short" id="key">
          <label class="f" style="margin:0">ROT</label><input class="field short" style="width:80px" id="rot">
          <div style="flex:1"></div><button class="btn ghost" id="clear">ОЧИСТИТИ</button></div></div>
      <div class="card"><div class="eyebrow" style="color:var(--amber)">02 / OUTPUT </div>
        <label class="f">РЕЗУЛЬТАТ ОБРОБКИ</label><div class="field out" id="out"></div>
        <div class="row" style="margin-top:16px"><button class="btn" id="enc">ЗАШИФРУВАТИ ▸</button>
          <button class="btn ghost" id="dec">РОЗШИФРУВАТИ</button><div style="flex:1"></div><button class="btn ghost" id="copy">COPY</button></div></div></div>
    <div class="card"><div class="row" style="justify-content:space-between"><div class="row"><span class="eyebrow">03 / VIGENÈRE MATRIX</span>
        <button class="btn ghost small-btn" id="matrixToggle" type="button">ПОКАЗАТИ МАТРИЦЮ</button></div>
      <span class="muted" style="font-size:12px">Наведи курсор - підсвітиться рядок і стовпець. Жовті рядки - літери ключа.</span></div>
      <div class="vwrap hidden" style="margin-top:14px" id="matrix"></div></div></div>`;
  const run = mode => guard(async () => { $('#out').textContent = await api('vigenere', {text: $('#in').value, key: $('#key').value, rot: $('#rot').value, mode}); });
  $('#enc').onclick = () => run('encrypt'); $('#dec').onclick = () => run('decrypt');
  $('#clear').onclick = () => { $('#in').value = ''; $('#out').textContent = ''; $('#key').value = ''; $('#rot').value = ''; $('#matrix').classList.add('hidden'); $('#matrixToggle').textContent = 'ПОКАЗАТИ МАТРИЦЮ'; $('#in').focus(); };
  $('#copy').onclick = () => navigator.clipboard.writeText($('#out').textContent).then(() => toast('Скопійовано'), () => {});
  const A = CFG.alphabet;
  const matrix = () => guard(async () => {
    const sq = await api('vigenere_square', {rot: $('#rot').value || 0});
    const keys = new Set([...$('#key').value.toUpperCase()]);
    $('#matrix').innerHTML = `<table class="vm"><tr><th></th>${[...A].map(c => `<th>${c}</th>`).join('')}</tr>` +
      sq.map((row, i) => `<tr class="${keys.has(A[i]) ? 'kr' : ''}"><th>${A[i]}</th>${row.map(c => `<td>${c}</td>`).join('')}</tr>`).join('') + '</table>';
    const t = $('table.vm', $('#matrix'));
    t.onmouseover = e => {
      $$('.cx', t).forEach(x => x.classList.remove('cx'));
      const td = e.target.closest('td'); if (!td) return;
      const ci = td.cellIndex, tr = td.parentElement;
      $$('td', tr).forEach(x => x.classList.add('cx'));
      $$('tr', t).forEach(r => r.cells[ci] && r.cells[ci].tagName === 'TD' && r.cells[ci].classList.add('cx'));
      td.classList.add('hit');
    };
    t.onmouseout = e => e.target.classList && e.target.classList.remove('hit');
  });
  $('#matrixToggle').onclick = () => {
    const hidden = $('#matrix').classList.toggle('hidden');
    $('#matrixToggle').textContent = hidden ? 'ПОКАЗАТИ МАТРИЦЮ' : 'СХОВАТИ МАТРИЦЮ';
    if (!hidden) matrix();
  };
  $('#rot').onchange = () => { if (!$('#matrix').classList.contains('hidden')) matrix(); };
  $('#key').oninput = () => { if (!$('#matrix').classList.contains('hidden')) matrix(); };
};

/* POLYBIUS */
PAGES.polybius = () => {
  $('#view').innerHTML = `<div class="page stack">
    ${head('polybius', 'ЗАВДАННЯ 03 / COORDINATE CIPHER', 'КВАДРАТ ПОЛІБІЯ 6×6', 'Шифр координатної заміни')}
    <div class="grid" style="grid-template-columns:auto 1fr">
      <div class="card"><div class="eyebrow m" style="margin-bottom:14px">POLYBIUS GRID</div><div class="pgrid" id="pg"></div></div>
      <div class="card"><label class="f" style="margin-top:0">ВХІДНІ ДАНІ</label><textarea class="field" id="in"></textarea>
        <label class="f">РЕЗУЛЬТАТ</label><div class="field out" id="out" style="min-height:90px"></div>
        <div class="row" style="margin-top:16px"><button class="btn" id="enc">ЗАШИФРУВАТИ</button><button class="btn" id="dec">РОЗШИФРУВАТИ</button>
          <button class="btn ghost" id="copy">КОПІЮВАТИ</button><button class="btn ghost" id="clear">ОЧИСТИТИ</button></div></div></div></div>`;
  let h = '<span></span>' + [1, 2, 3, 4, 5, 6].map(n => `<span class="ax">${n}</span>`).join('');
  CFG.polybius.forEach((row, r) => { h += `<span class="ax">${r + 1}</span>` + row.map(c => `<div class="cell" data-c="${c}">${c}</div>`).join(''); });
  $('#pg').innerHTML = h;
  const hl = s => { const u = new Set([...s.toUpperCase()]); $$('#pg .cell').forEach(c => c.classList.toggle('hl', u.has(c.dataset.c))); };
  const run = mode => guard(async () => { const r = await api('polybius', {text: $('#in').value.trim(), mode}); $('#out').textContent = r; hl(mode === 'encrypt' ? $('#in').value : r); });
  $('#enc').onclick = () => run('encrypt'); $('#dec').onclick = () => run('decrypt');
  $('#copy').onclick = () => navigator.clipboard.writeText($('#out').textContent).then(() => toast('Скопійовано'), () => {});
  $('#clear').onclick = () => { $('#in').value = ''; $('#out').textContent = ''; hl(''); $('#in').focus(); };
};

/* RSA */
PAGES.rsa = () => {
  $('#view').innerHTML = `<div class="page stack">
    ${head('rsa', 'ЗАВДАННЯ 04 / ASYMMETRIC CRYPTOGRAPHY', 'АЛГОРИТМ RSA', 'Асиметричний шифр з ключами')}
    <div class="card"><div class="inputs">${['p', 'q', 'd', 'm', 'c'].map(k => `<div><label class="f" style="margin-top:0">${k === 'm' ? 'M' : k === 'c' ? 'C' : k}</label><input class="field" id="${k}" inputmode="numeric" autocomplete="off"></div>`).join('')}</div>
      <div class="row" style="margin-top:18px"><button class="btn" id="go">ОБЧИСЛИТИ ▸</button><button class="btn ghost" id="clear">ОЧИСТИТИ</button></div></div>
    <div id="res" class="stack"></div></div>`;
  const run = () => guard(async () => {
    const r = await api('rsa', Object.fromEntries(['p', 'q', 'd', 'm', 'c'].map(k => [k, $('#' + k).value.trim()])));
    const tile = (l, v, key) => `<div class="tile ${key ? 'key' : ''}"><small>${l}</small><b>${esc(v)}</b></div>`;
    $('#res').innerHTML =
      (r.warnings.length ? `<div class="warn">${r.warnings.map(w => '⚠ ' + esc(w)).join('<br>')}</div>` : '') +
      `<div class="tiles">${tile('N = p × q', r.n)}${tile('φ(N) = (p − 1)(q − 1)', r.phi)}${tile('e = d⁻¹ mod φ(N)', r.e)}
        ${tile('Ek (відкритий ключ)', r.Ek, 1)}${tile('Dk (закритий ключ)', r.Dk, 1)}${tile('Перевірка', r.steps)}</div>
      <div class="grid g2"><div class="card"><div class="eyebrow m">ENCRYPT</div><h2 style="margin:6px 0 10px">M = ${esc($('#m').value)}</h2>
        <div class="field" style="color:var(--amber)">E(M) = ${esc(r.enc)}</div></div>
      <div class="card"><div class="eyebrow m">DECRYPT</div><h2 style="margin:6px 0 10px">C = ${esc($('#c').value)}</h2>
        <div class="field" style="color:var(--amber)">D(C) = ${esc(r.dec)}</div></div></div>`;
  });
  $('#go').onclick = run;
  $('#clear').onclick = () => { ['p','q','d','m','c'].forEach(k => $('#' + k).value = ''); $('#res').innerHTML = ''; $('#p').focus(); };
};

/* ---- F1 GARAGE ---- */
const DRIVERS = [
  ['Lando Norris', 'ЛАНДО НОРРІС', 'McLaren', '#1', '#ff8000', 'driver_lando.jpg'],
  ['Oscar Piastri', 'ОСКАР ПІАСТРІ', 'McLaren', '#81', '#ff8000', 'driver_piastri.jpg'],

  ['Charles Leclerc', 'ШАРЛЬ ЛЕКЛЕР', 'Ferrari', '#16', '#e8002d', 'driver_leclerc.jpg'],
  ['Lewis Hamilton', 'ЛЬЮЇС ГЕМІЛЬТОН', 'Ferrari', '#44', '#e8002d', 'driver_hamilton.jpg'],

  ['Max Verstappen', 'МАКС ФЕРСТАППЕН', 'Red Bull', '#3', '#3671c6', 'driver_verstappen.jpg'],
  ['Isack Hadjar', 'АЙЗЕК ХАДЖАР', 'Red Bull', '#6', '#3671c6', 'driver_hadjar.jpg'],

  ['George Russell', 'ДЖОРДЖ РАССЕЛЛ', 'Mercedes', '#63', '#00d2be', 'driver_russell.jpg'],
  ['Kimi Antonelli 🏆', 'КІМІ АНТОНЕЛЛІ', 'Mercedes', '#12', '#00d2be', 'driver_antonelli.jpg'],

  ['Fernando Alonso', 'ФЕРНАНДО АЛОНСО', 'Aston Martin', '#14', '#00a08f', 'driver_alonso.jpg'],
  ['Lance Stroll', 'ЛАНС СТРОЛЛ', 'Aston Martin', '#18', '#00a08f', 'driver_stroll.jpg'],

  ['Pierre Gasly', "П'ЄР ГАСКЛІ", 'Alpine', '#10', '#0093cc', 'driver_gasly.jpg'],
  ['Franco Colapinto', 'ФРАНКО КОЛАПІНТО', 'Alpine', '#43', '#0093cc', 'driver_colapinto.jpg'],

  ['Esteban Ocon', 'ЕСТЕБАН ОКОН', 'Haas', '#31', '#b6babd', 'driver_ocon.jpg'],
  ['Oliver Bearman', 'ОЛІВЕР БЕРМАН', 'Haas', '#87', '#b6babd', 'driver_bearman.jpg'],

  ['Arvid Lindblad', 'АРВІД ЛІНДБЛАД', 'Racing Bulls', '#41', '#6699ff', 'driver_lindblad.jpg'],
  ['Liam Lawson', 'ЛІАМ ЛОУСОН', 'Racing Bulls', '#30', '#6699ff', 'driver_lawson.jpg'],

  ['Alexander Albon', 'АЛЕКСАНДЕР АЛБОН', 'Williams', '#23', '#2f7bff', 'driver_albon.jpg'],
  ['Carlos Sainz', 'КАРЛОС САЙНС', 'Williams', '#55', '#2f7bff', 'driver_sainz.jpg'],

  ['Nico Hülkenberg', 'НІКО ХЮЛЬКЕНБЕРГ', 'Audi', '#27', '#d9d9d9', 'driver_hulkenberg.jpg'],
  ['Gabriel Bortoleto', 'ГАБРІЕЛЬ БОРТОЛЕТО', 'Audi', '#5', '#d9d9d9', 'driver_bortoleto.jpg'],

  ['Sergio Pérez', 'СЕРХІО ПЕРЕС', 'Cadillac', '#11', '#eeeeee', 'driver_perez.jpg'],
  ['Valtteri Bottas', 'ВАЛТТЕРІ БОТТАС', 'Cadillac', '#77', '#eeeeee', 'driver_bottas.jpg'],
];

PAGES.f1 = () => {
  $('#view').innerHTML = `<div class="page stack">
    ${head('f1', 'DRIVER SELECT / TEAM OPERATIONS', 'F1 GARAGE', 'Обери пілота стартової решітки 2026 та запусти демонстрацію криптографічних алгоритмів.')}
    <div class="grid g32">
      <div class="card"><div class="row" style="justify-content:space-between;margin-bottom:14px"><b>2026 DRIVER LINE-UP</b><span class="eyebrow m">22 DRIVERS</span></div>
        <div class="drivers">${DRIVERS.map((d, i) => `<div class="drv" data-i="${i}" style="--c:${d[4]}"><div class="row" style="justify-content:space-between">
          <span class="n">${d[3]}</span><small>${d[2].toUpperCase()}</small></div><b>${d[0]}</b></div>`).join('')}</div></div>
      <div class="card" style="padding:0;overflow:hidden;align-self:start;position:sticky;top:0">
        <div class="photo" data-ph="garage" id="dphoto" style="border-radius:0;border:0;height:200px;box-shadow:none"><div class="in"><div class="eyebrow">PIT WALL / DRIVER DATA</div></div></div>
        <div style="padding:20px 22px"><div class="dnum" id="dnum">--</div><h2 id="dname">DRIVER NOT SELECTED</h2>
          <div class="eyebrow m" id="dteam" style="margin:4px 0 14px">ОБЕРИ ПІЛОТА ЗІ СТАРТОВОЇ РЕШІТКИ</div>
          <div class="field out" id="dout" style="min-height:190px;font-size:12px">Очікування пілота…</div>

<div id="cryptoResults" style="display:none;margin-top:16px">
  <div class="eyebrow" style="margin-bottom:10px">CRYPTO DEMO / ENCRYPTION RESULTS</div>

  <div style="font:700 11px var(--mono);line-height:2">
    <div><span style="color:var(--accent2)">ЦЕЗАР:</span> <span id="caesarResult">—</span></div>
    <div><span style="color:var(--accent2)">ВІЖЕНЕР:</span> <span id="vigenereResult">—</span></div>
    <div><span style="color:var(--accent2)">ПОЛІБІЙ:</span> <span id="polybiusResult">—</span></div>
  </div>
</div>

<div class="row" style="margin-top:14px">
  <button class="btn ghost" id="reset">RESET</button>
<button class="btn" id="cryptoDemoBtn">CRYPTO DEMO ▸</button>
</div></div></div>`;
  let sel = null;

const pick = i => {
  sel = DRIVERS[i];

  $$('.drv').forEach(el =>
    el.classList.toggle('on', +el.dataset.i === i)
  );

const [n, uaName, team, num, col, photo] = sel;

  $('#dnum').textContent = num;
  $('#dnum').style.setProperty('--c', col);

  $('#dname').textContent = n.toUpperCase();
  $('#dteam').textContent = team.toUpperCase() + ' / SELECTED';
  $('#dteam').style.color = col;

$('#dout').textContent =
  `ПІЛОТА ЗАВАНТАЖЕНО\n\n${n}\n${team}\nCAR ${num}\n\nГотово до запуску демо`;

  $('#cryptoResults').style.display = 'none';
  $('#caesarResult').textContent = '—';
  $('#vigenereResult').textContent = '—';
  $('#polybiusResult').textContent = '—';

  const ph = $('#dphoto');

  ph.classList.remove('loaded');

  const src = `photos/${photo}`;
  ph.style.setProperty('--img', `url("${src}")`);
  ph.classList.add('loaded');

  $('#cryptoDemoBtn').onclick = () => guard(async () => {
    const text = uaName;


const caesar = await api('caesar', {
  text,
  key: 4,
  mode: 'encrypt'
});

const vigenere = await api('vigenere', {
  text,
  key: 'ПЕРЕГОНИ',
  rot: 2,
  mode: 'encrypt'
});

const polybius = await api('polybius', {
  text: text.replace(/'/g, '').replace(/ /g, '_'),
  mode: 'encrypt'
});

    $('#caesarResult').textContent = caesar;
    $('#vigenereResult').textContent = vigenere;
    $('#polybiusResult').textContent = polybius;

    $('#cryptoResults').style.display = 'block';
  });
};

  $$('.drv').forEach(el => el.onclick = () => pick(+el.dataset.i));
  $('#reset').onclick = () => PAGES.f1();
};

/* MINI RACE */
PAGES.race = () => {
  $('#view').innerHTML = `<div class="page stack">
    ${head('race', 'BONUS · ARCADE', 'MINI GRAND PRIX', 'Уникай болідів, збирай жетони KEY (+50) і побий свій рекорд. З кожною секундою траса стає швидшою.')}
    <div class="racewrap">
      <div class="card game-card" style="padding:10px"><canvas id="rc" width="420" height="600"></canvas></div>
      <div class="race-side">
        <section class="card race-control hero-control">
          <div class="control-head"><div><div class="eyebrow">RACE CONTROL</div><h2>PIT WALL</h2></div><div class="best-wrap"><small>BEST SCORE</small><div class="best" id="best">BEST 00000</div></div></div>
          <div class="race-actions"><button class="btn" id="start">🏁 START RACE</button><button class="btn ghost" id="pause">Ⅱ ПАУЗА</button></div>
        </section>
        <div class="race-help-toggle"><button class="btn ghost" id="raceHelpBtn" type="button">⌨ КЕРУВАННЯ ТА ПРАВИЛА <span>＋</span></button></div>
        <div class="race-help" id="raceHelp">
          <section class="card info-panel">
            <div class="panel-title"><span class="panel-icon">⌨</span><div><div class="eyebrow">01 / CONTROLS</div><h3>КЕРУВАННЯ</h3></div></div>
            <div class="control-grid">
              <div class="key-row"><span class="key-pair"><kbd>←</kbd><kbd>→</kbd></span><span>або</span><span class="key-pair"><kbd>A</kbd><kbd>D</kbd></span><b>КЕРМО</b></div>
              <div class="key-row"><kbd>P</kbd><b>ПАУЗА</b></div>
              <div class="key-row"><kbd>SPACE</kbd><b>СТАРТ / ЩЕ РАЗ</b></div>
            </div>
          </section>
          <section class="card info-panel">
            <div class="panel-title"><span class="panel-icon">⚑</span><div><div class="eyebrow">02 / RACE CODE</div><h3>ПРАВИЛА</h3></div></div>
            <div class="rules-list">
              <div class="rule"><i>01</i><span><b>Не врізайся</b><small>Зіткнення завершує заїзд.</small></span></div>
              <div class="rule"><i>02</i><span><b>Збирай KEY</b><small>Кожен жетон додає <strong>+50</strong> очок.</small></span></div>
              <div class="rule"><i>03</i><span><b>Тримай темп</b><small>Швидкість поступово зростає.</small></span></div>
            </div>
          </section>
        </div>
        <section class="card info-panel achievement-panel">
          <div class="panel-title"><span class="panel-icon">★</span><div><div class="eyebrow">03 / HALL OF FAME</div><h3>ДОСЯГНЕННЯ</h3></div><span class="ach-count" id="ach-count">0/4</span></div>
          <div class="achievements" id="achievements"></div>
        </section>
      </div>
    </div></div>`;
  const helpBtn = $('#raceHelpBtn'), help = $('#raceHelp');
  if (helpBtn && help) helpBtn.onclick = () => {
    const open = help.classList.toggle('open');
    helpBtn.querySelector('span').textContent = open ? '−' : '＋';
  };
  const cv = $('#rc'), ctx = cv.getContext('2d'), W = 420, H = 600, K = 26, HW = 20, HH = 36, PY = H - 110;
  const COL = ['#ff8000', '#3671c6', '#27f4d2', '#229971', '#6692ff', '#e8e8ee'];
  const css = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
  let best = +localStorage.getItem('cgp-best') || 0, s, raf, last, keys = {L: 0, R: 0};
  const achievements = JSON.parse(localStorage.getItem('cgp-achievements') || '{}');
  const ACH = [
    ['first', 'LIGHTS OUT', 'Запусти першу гонку'],
    ['keys10', 'KEY COLLECTOR', 'Збери 10 жетонів'],
    ['score1000', 'LAP RECORD', 'Набери 1000 очок за заїзд'],
    ['score5000', 'GRAND PRIX', 'Набери 5000 очок за заїзд']
  ];
  const saveAchievements = () => localStorage.setItem('cgp-achievements', JSON.stringify(achievements));
  const unlock = id => { if (achievements[id]) return; achievements[id] = true; saveAchievements(); renderAchievements(); toast('Досягнення відкрито: ' + ACH.find(a => a[0] === id)[1]); };
  const ACH_ICONS = {first:'🏁', keys10:'◆', score1000:'⚡', score5000:'★'};
  const renderAchievements = () => {
    const done = ACH.filter(a => achievements[a[0]]).length;
    const count = $('#ach-count'); if (count) count.textContent = `${done}/${ACH.length}`;
    $('#achievements').innerHTML = ACH.map(([id, title, desc]) => {
      const on = !!achievements[id];
      return `<div class="achievement ${on ? 'on' : ''}">
        <div class="ach-icon">${ACH_ICONS[id]}</div>
        <div class="ach-body"><b>${title}</b><span>${desc}</span></div>
        <div class="ach-state">${on ? 'UNLOCKED' : 'LOCKED'}</div>
      </div>`;
    }).join('');
  };
  let keysCollected = 0;
  const fresh = () => ({mode: 'idle', t: 0, px: W / 2, en: [], pk: [], scroll: 0, score: 0, speed: 260, spawn: .8, flash: 0, ft: '', keys: 0});
  s = fresh(); $('#best').textContent = 'BEST ' + String(best | 0).padStart(5, '0'); renderAchievements();
  const start = () => { s = fresh(); s.mode = 'lights'; last = performance.now(); cancelAnimationFrame(raf); unlock('first'); raf = requestAnimationFrame(loop); };
  const pause = () => { if (s.mode === 'running') s.mode = 'paused'; else if (s.mode === 'paused') { s.mode = 'running'; last = performance.now(); } };
  const down = e => {
    const k = e.key.toLowerCase();
    if (['arrowleft', 'a', 'ф'].includes(k)) keys.L = 1; else if (['arrowright', 'd', 'в'].includes(k)) keys.R = 1;
    else if (['p', 'з'].includes(k)) pause();
    else if ((k === ' ' || k === 'enter') && ['idle', 'over'].includes(s.mode)) { e.preventDefault(); start(); }
    if (k.startsWith('arrow') || k === ' ') e.preventDefault();
  };
  const up = e => { const k = e.key.toLowerCase(); if (['arrowleft', 'a', 'ф'].includes(k)) keys.L = 0; if (['arrowright', 'd', 'в'].includes(k)) keys.R = 0; };
  addEventListener('keydown', down); addEventListener('keyup', up);
  cleanup = () => { cancelAnimationFrame(raf); removeEventListener('keydown', down); removeEventListener('keyup', up); };
  $('#start').onclick = start; $('#pause').onclick = pause;

  function update(dt) {
    s.speed = Math.min(260 + s.score * .18, 640); s.score += s.speed * dt / 8; s.scroll += s.speed * dt;
    s.px = Math.max(K + HW, Math.min(W - K - HW, s.px + (keys.R - keys.L) * 340 * dt));
    s.spawn -= dt;
    if (s.spawn <= 0) {
      const x = K + HW + 4 + Math.random() * (W - 2 * K - 2 * HW - 8);
      if (Math.random() < .25) s.pk.push({x, y: -30});
      else s.en.push({x, y: -90, v: 110 + Math.random() * 90, c: COL[Math.random() * COL.length | 0]});
      s.spawn = Math.max(.42, 1.1 - s.speed / 900) * (.8 + Math.random() * .4);
    }
    s.en.forEach(e => e.y += (s.speed - e.v) * dt); s.pk.forEach(p => p.y += s.speed * dt);
    s.en = s.en.filter(e => e.y < H + 90); s.pk = s.pk.filter(p => p.y < H + 40);
    s.pk = s.pk.filter(p => { if (Math.abs(p.x - s.px) < HW + 12 && Math.abs(p.y - PY) < HH + 12) { s.score += 50; s.keys += 1; s.flash = .6; s.ft = '+50 KEY'; if (s.keys >= 10) unlock('keys10'); return false; } return true; });
    if (s.score >= 1000) unlock('score1000');
    if (s.score >= 5000) unlock('score5000');
    for (const e of s.en) if (Math.abs(e.x - s.px) < 2 * HW - 6 && Math.abs(e.y - PY) < 2 * HH - 10) {
      s.mode = 'over';
      if (s.score > best) { best = s.score; localStorage.setItem('cgp-best', best); $('#best').textContent = 'BEST ' + String(best | 0).padStart(5, '0'); }
      return;
    }
    s.flash = Math.max(0, s.flash - dt);
  }
  function car(x, y, body, player) {
    ctx.save(); ctx.shadowColor = 'rgba(0,0,0,.7)'; ctx.shadowBlur = 16; ctx.shadowOffsetY = 8;
    ctx.fillStyle = '#050505';
    [[-23, -28, 10, 20], [13, -28, 10, 20], [-24, 8, 11, 22], [13, 8, 11, 22]].forEach(([a, b, c, d]) => ctx.fillRect(x + a, y + b, c, d));
    ctx.fillStyle = '#1b1b20'; ctx.fillRect(x - 21, y - 38, 42, 7); ctx.fillRect(x - 19, y + 29, 38, 7);
    ctx.fillStyle = body; ctx.fillRect(x - 8, y - 34, 16, 64); ctx.fillRect(x - 15, y - 6, 30, 22);
    ctx.restore();
    ctx.fillStyle = 'rgba(255,255,255,.28)'; ctx.fillRect(x - 8, y - 34, 3, 64);
    ctx.fillStyle = 'rgba(0,0,0,.3)'; ctx.fillRect(x + 5, y - 34, 3, 64);
    ctx.fillStyle = '#0a0a0a'; ctx.beginPath(); ctx.ellipse(x, y - 2, 6, 8, 0, 0, 7); ctx.fill();
    if (player) { ctx.fillStyle = '#ffd54a'; ctx.beginPath(); ctx.ellipse(x, y - 3, 4, 4, 0, 0, 7); ctx.fill(); ctx.fillStyle = '#fff'; ctx.fillRect(x - 2, y - 34, 4, 64); }
  }
  function panel(lines) {
    ctx.fillStyle = 'rgba(12,12,16,.92)'; ctx.strokeStyle = css('--accent'); ctx.lineWidth = 2;
    ctx.beginPath(); ctx.roundRect(W / 2 - 150, H / 2 - 90, 300, 180, 16); ctx.fill(); ctx.stroke();
    let y = H / 2 - 55; ctx.textAlign = 'center';
    lines.forEach(([t, c, z]) => { ctx.fillStyle = c; ctx.font = `800 ${z}px Consolas,monospace`; ctx.fillText(t, W / 2, y + z / 3); y += z + 16; });
  }
  function draw() {
    const acc = css('--accent'), acc2 = css('--accent2');
    const g = ctx.createLinearGradient(0, 0, 0, H); g.addColorStop(0, '#1d1d24'); g.addColorStop(1, '#131318');
    ctx.fillStyle = g; ctx.fillRect(0, 0, W, H);
    const off = s.scroll % 80;
    for (let y = -80 + off; y < H; y += 80) {
      ctx.fillStyle = acc; ctx.fillRect(0, y, K, 40); ctx.fillRect(W - K, y, K, 40);
      ctx.fillStyle = '#e8e8ee'; ctx.fillRect(0, y + 40, K, 40); ctx.fillRect(W - K, y + 40, K, 40);
    }
    ctx.fillStyle = 'rgba(0,0,0,.35)'; ctx.fillRect(K, 0, 10, H); ctx.fillRect(W - K - 10, 0, 10, H);
    ctx.fillStyle = '#3a3a44'; const road = W - 2 * K;
    for (const l of [1, 2]) for (let y = -80 + off; y < H; y += 80) ctx.fillRect(K + road * l / 3 - 2, y, 4, 40);
    s.pk.forEach(p => { ctx.save(); ctx.shadowColor = '#ffb020'; ctx.shadowBlur = 18; ctx.fillStyle = '#ffb020'; ctx.beginPath(); ctx.arc(p.x, p.y, 13, 0, 7); ctx.fill(); ctx.restore();
      ctx.fillStyle = '#3a2600'; ctx.font = '800 13px Consolas,monospace'; ctx.textAlign = 'center'; ctx.fillText('K', p.x, p.y + 5); });
    s.en.forEach(e => car(e.x, e.y, e.c)); car(s.px, PY, acc, true);
    ctx.fillStyle = '#f2f2f4'; ctx.font = '800 15px Consolas,monospace'; ctx.textAlign = 'left'; ctx.fillText('SCORE ' + String(s.score | 0).padStart(5, '0'), 16, 26);
    ctx.textAlign = 'right'; ctx.fillText((s.speed * .55 | 0) + ' KM/H', W - 16, 26);
    if (s.flash > 0 && s.mode === 'running') { ctx.textAlign = 'center'; ctx.fillStyle = s.ft === 'GO!' ? '#2ee66b' : '#ffb020'; ctx.font = '800 30px Consolas,monospace'; ctx.fillText(s.ft, W / 2, 150); }
    if (s.mode === 'lights') {
      ctx.fillStyle = '#0a0a0c'; ctx.beginPath(); ctx.roundRect(W / 2 - 110, 40, 220, 70, 12); ctx.fill();
      const lit = s.t < 3.5 ? Math.min(5, (s.t / .7 | 0) + 1) : 5;
      for (let i = 0; i < 5; i++) { ctx.fillStyle = i < lit ? acc2 : '#2a0a0a'; ctx.beginPath(); ctx.arc(W / 2 - 80 + i * 40, 76, 14, 0, 7); ctx.fill(); }
      ctx.fillStyle = '#8b8b96'; ctx.font = '800 13px Consolas,monospace'; ctx.textAlign = 'center'; ctx.fillText('READY...', W / 2, 135);
    }
    if (s.mode === 'idle') panel([['CRYPTO GRAND PRIX', '#f2f2f4', 16], ['MINI RACE', acc, 26], ['SPACE — СТАРТ', '#8b8b96', 13]]);
    if (s.mode === 'paused') panel([['PAUSED', '#ffb020', 28], ['P — продовжити', '#8b8b96', 13]]);
    if (s.mode === 'over') panel([['CRASH!', acc2, 30], ['SCORE ' + String(s.score | 0).padStart(5, '0'), '#f2f2f4', 16], ['BEST  ' + String(best | 0).padStart(5, '0'), '#ffb020', 14], ['SPACE — ще раз', '#8b8b96', 12]]);
  }
  function loop(now) {
    const dt = Math.min((now - last) / 1000, .05); last = now;
    if (s.mode === 'lights') { s.t += dt; if (s.t >= 4.2) { s.mode = 'running'; s.flash = .9; s.ft = 'GO!'; } }
    else if (s.mode === 'running') update(dt);
    draw();
    if (['lights', 'running', 'paused'].includes(s.mode)) raf = requestAnimationFrame(loop);
  }
  draw();
};

/* маршрутизація */
function go(page) {
  if (cleanup) { cleanup(); cleanup = null; }
  clearInterval(timer);
  $$('.nav').forEach(n => n.classList.toggle('on', n.dataset.p === page));
  PAGES[page]();
  $('main').scrollTo(0, 0);
  hydratePhotos(); bindTilt();
  $$('[data-go]').forEach(el => el.addEventListener('click', e => { e.stopPropagation(); go(el.dataset.go); }));
  history.replaceState(null, '', '#' + page);
}
$('#nav').innerHTML = NAV.map(([p, i, t]) => `<button class="nav" data-p="${p}"><i>${i}</i>${t}</button>`).join('');
$$('.nav').forEach(n => n.onclick = () => go(n.dataset.p));

/* екран запуску */
function runSplash() {
  const el = $('#splash');
  if (!el) return Promise.resolve();
  const lights = $$('.lt', el), sub = $('.sp-sub', el);
  const reduce = window.matchMedia && matchMedia('(prefers-reduced-motion: reduce)').matches;
  return new Promise(resolve => {
    let done = false;
    const timers = [];
    const at = (ms, fn) => timers.push(setTimeout(fn, ms));
    const finish = () => {
      if (done) return;
      done = true; timers.forEach(clearTimeout);
      removeEventListener('keydown', finish);
      el.classList.add('out'); setTimeout(() => el.remove(), 650);
      resolve();
    };
    el.addEventListener('click', finish);
    addEventListener('keydown', finish);
    if (reduce) { at(200, finish); return; }
    const STEP = 380, T0 = 500;
    lights.forEach((l, i) => at(T0 + i * STEP, () => l.classList.add('on')));
    const out = T0 + lights.length * STEP + 600;
    at(out, () => { lights.forEach(l => l.classList.remove('on')); sub.textContent = 'LIGHTS OUT'; sub.style.color = 'var(--green)'; });
    at(out + 550, finish);
  });
}

(async () => {
  setTheme(localStorage.getItem('cgp-theme') || 'Red Bull');
  const splash = runSplash();          
  CFG = await api('config');
  await splash;                      
  go(PAGES[location.hash.slice(1)] ? location.hash.slice(1) : 'home');
})().catch(e => { const s = $('#splash'); if (s) s.remove(); toast('Не вдалося запустити: ' + e.message); });