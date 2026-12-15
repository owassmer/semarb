const cash = (n) => (n < 0 ? "−" : "") + "$" + fmt.format(Math.abs(n));
const signed = (n) => (n > 0 ? "+" : "") + cash(n);
const gain = (n) =>
  `<span class="${n > 0 ? "gain" : n < 0 ? "loss" : "dim"}">${signed(n)}</span>`;
const cols = [
  "Orders",
  "Positions",
  "Stress",
  "Allocation",
  "Capital",
  "Costs",
];
let book = -1,
  period = 0,
  metric = "net",
  tab = 0,
  orderView = "all",
  risk = 3,
  plan = 1,
  paused = false,
  historyKeys = [],
  inspector = "";
const scope = () => (book === -1 ? "All books" : books[book].name);
const selected = (i) => book === -1 || i === book;

const records = () =>
  orders
    .map((o, i) => [o, i])
    .filter(
      ([o, i]) =>
        selected(o.book) &&
        (orderView === "all" || (orderView === "open" ? i < 3 : i >= 3)),
    );
const bookIds = () => books.map((_, i) => i).filter(selected);
function commandBar() {
  return `<div class="brand">${logo}SemArb</div><div id="context"></div><div class="spacer"></div>${route("search", icon("search", 15) + "<span>Search</span><kbd>/</kbd>", "search")}<div class="utilities">${tool("monitor", "Open linked display", "desk")}${tool("color", "Color palette", "palette")}${tool("reset", "Reset panel layout", "layout")}${tool("simulation", "Keyboard shortcuts and session", "keys")}</div><span class="stamp">14 OCT 2026 <b>14:30 ET</b></span>${route("simulation", "Simulation", "sim")}<div id="entry"></div>`;
}
function limitsBar() {
  return [
    ["Firm capital", "$1,248,420", "USD · reconciled", "account"],
    ["Realized today", gain(8420), "+0.68% net", "costs"],
    [
      "Open P&L",
      '<span class="estimate">+$1,260</span>',
      "At exit prices",
      "closeout",
    ],
    ["Free cash", "$386,420", "30.95% of capital", "go:capital"],
    [
      "Loss budget",
      "$16,460 <em>/ 20,000</em>",
      meter(82.3, "limit") + "82.3%",
      "limits",
    ],
    ["Liquidation equity", "$1,249,680", "Est. after exit costs", "closeout"],
  ]
    .map(([n, v, c, key]) =>
      route(key, `${lab(n)}<strong>${v}</strong><small>${c}</small>`, "stat"),
    )
    .join("");
}
function portfolios() {
  return `<div class="head"><h2>Portfolio</h2><span class="quiet">${series[period].key} net</span></div><div class="scroll choices">${[
    -1,
    ...books.map((_, i) => i),
  ]
    .map((i) => {
      const name = i === -1 ? "All books" : books[i].name,
        value = i === -1 ? series[period].net : series[period].delta[i];
      return `<button class="book ${book === i ? "chosen" : ""}" aria-pressed="${book === i}" data-act="focus:${i}"><span>${i === -1 ? icon("stack", 14) : ""}${name}</span>${spark(i)}<b>${gain(value)}</b></button>`;
    })
    .join("")}</div>`;
}
function exceptions() {
  return `<div class="head"><h2>Exceptions ${badge(issues.length)}</h2>${lab("Firm")}${route("tray", "Close", "closeTray")}</div><div class="issueList scroll">${issues.map((e, i) => route("issue:" + i, `<span class="symbol ${i === 1 ? "fund" : "warn"}">${icon(e.symbol, 16)}</span><div><strong>${e.title}</strong><small>${e.headline}</small></div><div class="spacer"></div><div class="end"><b class="${i === 1 ? "estimate" : "warn"}">${e.impact}</b><small>${e.unit}</small></div>`, "issue " + (book === e.book ? "related" : ""))).join("")}</div>`;
}
function releaseSchedule() {
  return `<div class="head"><h2>Capital releases</h2>${link("go:capital", "Pools")}</div><div class="scroll schedule"><div class="grand"><b>$336,000</b>${lab("by 17:00 ET")}</div>${releases
    .map((i) => {
      const b = books[i];
      return route(
        "focus:" + i,
        `<time>${b.at === "Review" ? "HOLD" : b.at}</time><span>${b.name}</span>${b.at === "Review" ? '<i class="stripe"></i>' : meter(b.release / 1070)}<b>${cash(b.release)}</b>`,
        "release " + (i === 5 ? "onhold" : ""),
      );
    })
    .join("")}</div>`;
}
function ordersTable() {
  const matches = records();
  const entries = matches
    .map(([o, i]) =>
      row(
        "order:" + i,
        [
          o.id,
          books[o.book].name,
          `<span class="state ${i === 0 || i === 2 ? "warn" : o.state === "Filled" ? "settled" : ""}">${o.state}</span>`,
          o.qty,
          o.act,
          o.side,
          o.time,
          cash(o.cost),
        ],
        inspector === "order:" + i ? "picked" : "",
      ),
    )
    .join("");
  return {
    tools: tabs(
      "orders",
      [
        ["all", "All"],
        ["open", "Open"],
        ["closed", "Closed"],
      ],
      orderView,
    ),
    content: entries
      ? grid(
          [
            "Order",
            "Book",
            "Status",
            "Filled",
            "Action",
            "Side",
            "Time ET",
            "Shortfall",
          ],
          entries,
          "orders",
        )
      : `<div class="none">No ${orderView === "all" ? "" : orderView + " "}orders · ${scope()} ${link("orders:all", "All orders")}</div>`,
  };
}
function positionTable() {
  return {
    tools: link("closeout", "Liquidation equity"),
    content: grid(
      [
        "Book",
        "Exposure",
        "Deployed",
        "Realized today",
        "Open P&L",
        "Risk used",
        "Recovery",
      ],
      bookIds()
        .map((i) => {
          const b = books[i];
          return row("book:" + i, [
            b.name,
            b.instrument,
            cash(b.held),
            gain(b.net),
            gain(b.open),
            cash(b.bound),
            b.horizon,
          ]);
        })
        .join(""),
      "positions",
    ),
  };
}
function stressTable() {
  const headers = [
    "Book",
    ...scenarios.map(([s], i) =>
      route("stress:" + i, s, "scenario " + (risk === i ? "on" : "")),
    ),
    "Risk used",
  ];
  const data = bookIds()
    .sort((i, j) => books[i].stress[risk] - books[j].stress[risk])
    .map((i) =>
      row("book:" + i, [
        books[i].name,
        ...books[i].stress.map(gain),
        cash(books[i].bound),
      ]),
    )
    .join("");
  return {
    tools: link("limits", "Limits"),
    content: grid(
      headers,
      data +
        row(
          "limits",
          ["Firm total", ...scenarios.map((s) => gain(s[2])), "$16,460"],
          "total",
        ),
      "shocks c" + risk,
    ),
  };
}
function opportunities() {
  if (timing())
    return { ...timingTable(), tools: link("frontier", "Frontier") };
  const data = plans
    .map((p, i) =>
      row(
        "plan:" + i,
        [
          p.label,
          cash(p.transfer),
          cash(p.size),
          gain(p.floor),
          p.model ? gain(p.model) : "—",
          cash(p.loss),
          p.recover,
        ],
        plan === i ? "picked" : "",
      ),
    )
    .join("");
  return {
    tools: lab("USD · alternatives"),
    content:
      grid(
        [
          "Policy",
          "Transfer",
          "Deploy",
          "Net floor¹",
          "Model²",
          "Reserve",
          "Recovery",
        ],
        data,
        "options",
      ) +
      `<div class="disclosure">¹ CPI basket, completed fills only. &nbsp; ² Incremental modeled BTC basis P&L. &nbsp; Mutually exclusive policies · after costs.</div>`,
  };
}
function capitalTable() {
  const d = cashPools
    .map(([n, a, b, c, ids], i) =>
      row(
        "pool:" + i,
        [
          n,
          cash(a),
          cash(b),
          cash(c),
          meter([0, 83.2, 86.2, 71.9, 95.2, 81.8][i]),
          [0, 83.2, 86.2, 71.9, 95.2, 81.8][i] + "%",
        ],
        inspector === "pool:" + i
          ? "picked"
          : ids.includes(book)
            ? "contextRow"
            : "",
      ),
    )
    .join("");
  return {
    tools: link("releases", "Releases"),
    content: grid(
      ["Pool", "Capital", "Committed", "Free cash", "", "Utilization"],
      d +
        row(
          "account",
          [
            "Total",
            "$1,248,420",
            "$862,000",
            "$386,420",
            meter(69.05),
            "69.05%",
          ],
          "total",
        ),
    ),
  };
}
function costsTable() {
  const d = bookIds()
    .map((i) =>
      row("book:" + i, [
        books[i].name,
        ...books[i].charged.map(cash),
        gain(books[i].net),
      ]),
    )
    .join("");
  return {
    tools: link("costs", "Net bridge"),
    content: grid(
      [
        "Book",
        ...["Fees", "Funding", "Slippage", "Incomplete fills"].map((v, i) =>
          route("cost:" + i, v, "scenario"),
        ),
        "Net today",
      ],
      d +
        row(
          "costs",
          ["Firm total", ...drivers.map((v) => cash(v[2])), gain(8420)],
          "total",
        ),
    ),
  };
}
function blotter() {
  const { tools, content } = [
    ordersTable,
    positionTable,
    stressTable,
    opportunities,
    capitalTable,
    costsTable,
  ][tab]();
  return `<div class="head blothead">${tabs(
    "tab",
    cols.map((s, i) => [i, s + (i === 0 ? " " + badge(records().length) : "")]),
    tab,
    "modules",
  )}<div class="subtools">${tools}</div></div>${content}${lowerDetail()}`;
}
function statusBar() {
  return `<div class="statusinfo"><span class="led ${paused ? "warn" : ""}"></span>${paused ? "Entries paused" : "Automated"}<span class="split">/</span> US rates · entry blocked</div><div class="spacer"></div>${route("tray", "Exceptions · " + issues.length, "openTray")}<span class="source">USD · Simulated</span>${route("simulation", icon("keys", 14) + " Shortcuts", "footbtn")}`;
}
