const iconPaths = {
  desk: "M3 4h18v13H3zM9 21h6m-3-4v4M6 11h3l2-4 3 7 2-4h2",
  factory: "M2 9h6v6H2zM16 3h6v6h-6zM16 15h6v6h-6zM8 12h4m4-6h-4v12h4",
  trace:
    "M3 4h13v6M3 4v16h9M6 8h6M6 12h3m-3 4h2m14 5-3-3m1-3a4 4 0 1 1-8 0 4 4 0 1 1 8 0",
  search: "M17 10a7 7 0 1 1-14 0 7 7 0 1 1 14 0m-2 5 6 6",
  arrow: "M4 12h16m-6-6 6 6-6 6",
  next: "m9 6 6 6-6 6",
  prev: "m15 6-6 6 6 6",
  open: "M6 18 18 6M6 6h12v12",
  close: "M6 6l12 12M6 18 18 6",
  pause: "M8 5v14m8-14v14",
  play: "M6 3v18l14-9z",
  back: "M3 12a9 9 0 1 0 3-6L3 9m0-6v6h6m3-2v5l3 2",
  lock: "M5 10h14v11H5zM8 10V7a4 4 0 0 1 8 0v3m-4 4v3",
  chart: "M3 5v15h18M6 14l4-5 4 3 6-8",
  rows: "M3 5h18v14H3zM3 10h18M3 15h18M10 5v14",
  bars: "M4 12v7m5-14v14m5-9v9m5-16v16",
  pulse: "M2 12h5l3-8 4 16 3-8h5",
  warning: "M12 3 2 21h20L12 3Zm0 6v5m0 3v.2",
  stack: "m2 7 10-5 10 5-10 5zM2 12l10 5 10-5M2 17l10 5 10-5",
  clock: "M2 12a10 10 0 1 0 20 0 10 10 0 1 0-20 0m10-6v6l4 2",
  order: "M3 7h17l-4-4m4 4-4 4M21 17H4l4 4m-4-4 4-4",
  coin: "M3 12a9 9 0 1 0 18 0 9 9 0 1 0-18 0m12-4h-4a2 2 0 0 0 0 4h2a2 2 0 1 1 0 4H9m3-10v2m0 8v2",
  check: "m4 12 5 5L20 6",
  circuit:
    "M6 6h12v12H6zM9 3v3m6-3v3M9 18v3m6-3v3M3 9h3m-3 6h3m12-6h3m-3 6h3M10 10h4v4h-4z",
  doc: "M5 3h10l4 4v14H5zM14 3v5h5M9 12h6m-6 4h4",
  loop: "M20 11a8 8 0 0 0-14-5L3 9m0-5v5h5m-4 4a8 8 0 0 0 14 5l3-3m0 5v-5h-5",
  wave: "M4 9v6m4-9v12m4-16v20m4-15v10m4-8v6",
  pin: "m7 3 10 0-1 2v5l3 4H5l3-4V5zm5 11v7",
  db: "M4 6c0-5 16-5 16 0s-16 5-16 0v12c0 5 16 5 16 0V6M4 12c0 5 16 5 16 0",
  book: "M12 6C9 4 5 4 2 5v14c3-1 7-1 10 1 3-2 7-2 10-1V5c-3-1-7-1-10 1v14",
  mark: "M4 5h16v14H4zM8 9h8M8 13h4",
  server: "M3 4h18v6H3zM3 14h18v6H3zM7 7h.01M7 17h.01",
  cpu: "M7 7h10v10H7zM9 2v3m6-3v3M9 19v3m6-3v3M2 9h3m-3 6h3M19 9h3m-3 6h3",
  shield: "M12 3 4 6v6c0 5 3.4 8.4 8 9 4.6-.6 8-4 8-9V6z",
  download: "M12 3v12m-5-4 5 5 5-5M4 20h16",
  terminal: "M4 17l6-5-6-5m8 11h8",
  filter: "M3 5h18l-7 8v6l-4-2v-4z",
  globe:
    "M12 2a10 10 0 1 0 0 20 10 10 0 1 0 0-20ZM2 12h20M12 2a15.3 15.3 0 0 1 4 10 15.3 15.3 0 0 1-4 10 15.3 15.3 0 0 1-4-10 15.3 15.3 0 0 1 4-10Z",
  copy: "M8 8h11v12H8zM5 16H4a1 1 0 0 1-1-1V4a1 1 0 0 1 1-1h11a1 1 0 0 1 1 1v1",
  sidebar: "M3 4h18v16H3zM9 4v16",
  inspector: "M3 4h18v16H3zM15 4v16",
  zap: "M13 2 4 14h7l-1 8 9-12h-7l1-8z",
  grid: "M3 3h7v7H3zM14 3h7v7h-7zM3 14h7v7H3zM14 14h7v7h-7z",
};
const icon = (name, n = 17) =>
  `<svg class="ic" width="${n}" height="${n}" viewBox="0 0 24 24" aria-hidden="true"><path d="${iconPaths[name]}"/></svg>`;
const logo = `<svg class="logo" aria-hidden="true" viewBox="0 0 34 32"><path fill="currentColor" d="M11 1h22l-5 7H14l-3 4h18L15 31H0l5-7h7l3-4H-2z"/><path fill="currentColor" opacity=".5" d="M22 31h8l4-6V14z"/></svg>`;
const $ = (s) => document.querySelector(s),
  $$ = (s) => [...document.querySelectorAll(s)];
const fmt = new Intl.NumberFormat("en-US");
const route = (action, body, cls = "") =>
  `<button type="button" data-act="${action}" class="${cls}"${action === "search" ? ' aria-label="Search" aria-keyshortcuts="/ Meta+k Control+k"' : ""}>${body}</button>`;
const link = (key, text) => route(key, text + icon("next", 14), "link");
const tool = (key, text, ic) =>
  `<button class="tool" data-act="${key}" title="${text}" aria-label="${text}">${icon(ic, 16)}</button>`;
const lab = (s) => `<span class="label">${s}</span>`,
  badge = (s) => `<span class="badge">${s}</span>`;
const pair = (a, b) => `<div class="pair"><span>${a}</span><b>${b}</b></div>`;
const rows = (r) => r.map(([a, b]) => pair(a, b)).join("");
const tabs = (name, options, active, cls = "") =>
  `<div class="tabs ${cls}">${options.map(([key, str]) => `<button data-act="${name}:${key}" aria-pressed="${key === active}">${str}</button>`).join("")}</div>`;
const meter = (n, cls = "") =>
  `<span class="meter ${cls}"><i style="width:${n}%"></i></span>`;
const row = (action, values, cls = "") =>
  `<tr data-act="${action}" class="${cls}">${values.map((v, i) => `<td>${i === 0 ? route(action, v, "rowkey") : v}</td>`).join("")}</tr>`;
function grid(headers, body, cls = "") {
  return `<div class="scroll grid"><table class="${cls}"><thead><tr>${headers.map((x) => `<th>${x}</th>`).join("")}</tr></thead><tbody>${body}</tbody></table></div>`;
}
