// The projection is untrusted text. Only local indices and fixed command names enter attributes.
const esc = (x) =>
  String(x)
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;")
    .replaceAll('"', "&quot;")
    .replaceAll("'", "&#39;");
const time = (x) => new Date(x).toISOString().slice(11, 19);
const date = (x) => new Date(x).toISOString().slice(0, 10);
// Format exact terminating rationals without rounding a nonzero edge to zero.
function q(value) {
  if (value == null) return "—";
  if (typeof value !== "string" || !/^-?\d+\/[1-9]\d*$/.test(value))
    return esc(value);
  const [n, d] = value.split("/").map(BigInt),
    a = n < 0n ? -n : n;
  let remainder = a % d,
    digits = "";
  while (remainder && digits.length < 12) {
    remainder *= 10n;
    digits += String(remainder / d);
    remainder %= d;
  }
  if (remainder) return esc(value);
  return (n < 0n ? "-" : "") + String(a / d) + (digits ? "." + digits : "");
}
const asset = (d) => (d.asset ? esc(d.asset) : "Unspecified");
const count = (n) => fmt.format(n);
const table = (head, data, none) =>
  data.length ? grid(head, data.join("")) : `<div class="none">${none}</div>`;
const tabsList = [
  "Routes",
  "Allocation",
  "Capital",
  "Holdings",
  "Constraints",
  "History",
  "Baskets",
];
let shown = null,
  metadata = null,
  following = true,
  phase = "Connecting",
  selected = "",
  tab = 0,
  lens = 0,
  selection = null;
let origins = [],
  levels = [];
function commandBar() {
  return `<div class="brand">${logo}SemArb</div><span class="mode">${icon("lock", 13)} Observer</span><div class="sourceState" aria-label="Observation status"></div><div class="spacer"></div>${route("search", icon("search", 15) + "<span>Search</span><kbd>/</kbd>", "search")}<div class="utilities">${tool("export", "Export supervised desk JSON without private balances", "download")}${tool("monitor", "Open linked display", "desk")}${tool("color", "Palette", "palette")}${tool("reset", "Reset dividers", "layout")}${tool("help", "Session and shortcuts", "keys")}</div><a class="sim lablink" href="lab" target="_blank" rel="noopener">Lab ${icon("open", 13)}</a>`;
}
function stat(label, value, sub, key, style = "") {
  return route(
    key,
    `${lab(label)}<strong class="${style}">${value}</strong><small>${sub}</small>`,
    "stat",
  );
}
function grouped() {
  const s = shown;
  const byOrigin = new Map();
  const add = (o) => {
    if (!byOrigin.has(o)) byOrigin.set(o, []);
    return byOrigin.get(o);
  };
  for (const l of s.levels) add(l.origin).push(l);
  for (const p of s.pools) add(p.origin);
  for (const o of s.orders) add(o.origin);
  origins = [...byOrigin.keys()].sort();
  if (!byOrigin.has(selected)) selected = "";
  levels = selected ? byOrigin.get(selected) : s.levels;
  return (
    `<div class="head"><h2>Markets</h2>${lab("Routes")}</div><div class="scroll markets">` +
    ["", ...origins]
      .map((o, i) => {
        const list = o ? byOrigin.get(o) : s.levels;
        const n = new Set(list.map((l) => l.resource)).size;
        return route(
          "origin:" + i,
          `<div><strong>${o ? esc(o) : "All markets"}</strong><small>${count(n)} resources</small></div><b>${count(list.length)}</b>`,
          "market " + (selected === o ? "chosen" : ""),
        );
      })
      .join("") +
    `<div class="inset">${lab("Desk")}${link("policy", "Selector")}${link("journal", "Execution journal")}${
      shown.selector?.comparisons
        .filter((c) => c.refused)
        .map(
          (c) =>
            `<p class="policy-note">${lab("Last refusal · " + q(c.cut))}<br>${esc(c.refused)}</p>`,
        )
        .join("") || ""
    }${lab("Coverage")}${pair("Native routes", count(s.levels.length))}${pair("Payout inputs", count(s.holdings.length))}${pair("Cash pools", count(s.pools.length))}${pair("Declared acts", count(s.declarations))}</div></div>`
  );
}
function band(title, subtitle, value, action, ic = "warning", style = "warn") {
  return route(
    action,
    `<span class="symbol ${style}">${icon(ic, 16)}</span><div><strong>${title}</strong><small>${subtitle}</small></div><div class="spacer"></div><b class="${style}">${value}</b>${icon("next", 14)}`,
    "issue",
  );
}
function exceptions() {
  const s = shown;
  const items = [];
  const j = s.execution;
  if (!j)
    items.push(
      band("Execution journal", "Receipt unavailable", "Open", "journal"),
    );
  if (j?.accounts_with_conflicts)
    items.push(
      band(
        "Keeper conflicts",
        "Affected accounts",
        count(j.accounts_with_conflicts),
        "journal",
      ),
    );
  if (j?.order_ids_without_state)
    items.push(
      band(
        "Order state",
        "Unconfirmed",
        count(j.order_ids_without_state),
        "journal",
      ),
    );
  if (j)
    for (const [boundary, n] of Object.entries(j.pending))
      items.push(
        band("Open exposure", esc(boundary), count(n), "journal", "clock"),
      );
  if (j?.retractions)
    items.push(
      band("Capital releases", "Retracted", count(j.retractions), "journal"),
    );
  if (!s.dispatch)
    items.push(
      band("Live selector", "Dispatch disabled", "Review", "policy", "lock"),
    );
  if (s.failure)
    items.push(
      band(
        "Valuation failure",
        "No usable joint decision",
        "Failed",
        "decision",
      ),
    );
  if (s.pools.some((p) => p.environment !== "production") || !s.pools.length)
    items.push(
      band("Capital identity", "Production", "Unverified", "tab:2", "coin"),
    );
  if (s.pools.some((p) => !p.conserved))
    items.push(
      band(
        "Cash & positions",
        "Inception reconciliation",
        "Open",
        "tab:4",
        "stack",
      ),
    );
  if (!s.reservedComplete)
    items.push(band("Exposure", "Unmapped reservations", "Open", "authority"));
  if (!s.lossAuthority)
    items.push(
      band(
        "Loss budget",
        "Shadow valuation",
        "Absent",
        "authority",
        "lock",
        "dim",
      ),
    );
  if (!s.jointPolicy)
    items.push(
      band("Recovery", "No joint policy", "Unpriced", "decision", "clock"),
    );
  return `<div class="head"><h2>Exceptions ${badge(items.length)}</h2>${link("tab:4", "Evidence")}${route("tray", "Close", "closeTray")}</div><div class="scroll flags">${items.join("") || '<div class="none">No exceptions.</div>'}</div>`;
}
function curve() {
  const s = shown;
  const content =
    lens === 0 ? exposureLinks() : lens === 2 ? activityMap() : frontier();
  return (
    `<div class="head">${tabs(
      "lens",
      [
        [1, "Frontier"],
        [0, "Capacity"],
        [2, "Activity"],
      ],
      lens,
      "metrics",
    )}${lab(lens ? "Firm" : selected ? esc(selected) : "All markets")}</div>` +
    content
  );
}
function obligations() {
  return shown.obligations.map((r, i) =>
    row("need:" + i, [
      esc(r.kind ? r.kind.replaceAll("_", " ") : r.name),
      count(r.count),
    ]),
  );
}
function ledger() {
  const s = shown;
  let content;
  switch (tab) {
    case 0:
      content = table(
        [
          "Contract",
          "Market",
          "Action",
          "Price",
          "Qty",
          "Resource",
          "Candidate pools",
        ],
        levels.map((l, i) =>
          row("level:" + i, [
            esc(l.code),
            esc(l.origin),
            esc(l.side),
            q(l.price),
            q(l.capacity),
            "R" + esc(l.resource),
            l.pools.length ? esc(l.pools.join(", ")) : "—",
          ]),
        ),
        "No routes in scope.",
      );
      break;
    case 1:
      content =
        table(
          [
            "Currency",
            "Static lower",
            "Static upper",
            "Fill floor",
            "Selected",
            "Decision",
          ],
          s.domains.map((d, i) =>
            row("domain:" + i, [
              asset(d),
              q(d.lower),
              q(d.upper),
              q(d.partialFloor),
              count(d.selected),
              d.failed ? "Failed" : d.admitted ? "Admitted" : "Blocked",
            ]),
          ),
          "No valuation",
        ) +
        `<div class="barlabel">Shadow orders · not submissions</div>` +
        table(
          ["Claim", "Side", "Qty", "Limit", "Max debit", "Fees + slippage"],
          s.orders.map((o, i) =>
            row("order:" + i, [
              esc(o.code),
              esc(o.side),
              q(o.quantity),
              q(o.limit),
              q(o.debit),
              q(o.feeBound),
            ]),
          ),
          "No orders selected.",
        );
      break;
    case 2:
      content = table(
        [
          "Pool",
          "Origin",
          "Asset",
          "Environment",
          "Conserved",
          "Upfront reserve",
          "Shadow price",
        ],
        s.pools.map((p, i) =>
          row("pool:" + i, [
            "P" + p.id,
            esc(p.origin),
            asset(p),
            esc(p.environment || "Unverified"),
            p.conserved ? "Yes" : "No",
            q(p.upfront),
            q(p.shadow),
          ]),
        ),
        "No cash pools supplied.",
      );
      break;
    case 3:
      content = table(
        ["Payoff input", "Market", "Asset", "Quantity", "Entitlement"],
        s.holdings.map((h, i) =>
          row("holding:" + i, [
            esc(h.contract?.code || "Joint position"),
            q(h.contract?.origin),
            asset(h),
            s.balances ? q(h.quantity) : "Hidden",
            s.balances ? q(h.entitlement) : "Hidden",
          ]),
        ),
        "No native holdings supplied.",
      );
      break;
    case 4:
      content = table(
        ["Evidence requirement", "Count"],
        obligations(),
        "No additional requirements in this decision.",
      );
      break;
    case 6:
      content =
        '<div class="barlabel">Last basket screen · historical gross debits, not returns or fills</div>' +
        table(
          ["Cut", "Issue", "Basket", "Legs", "Gross debit", "Screen"],
          (s.selector?.baskets || []).map((b, i) =>
            row("basket:" + i, [
              q(b.cut),
              q(b.issue),
              "#" + q(b.index),
              count(b.legs.length),
              b.gross
                ? b.gross
                    .map((a) => q(a.amount) + " " + esc(a.code))
                    .join(" · ")
                : "—",
              b.refused ? "Refused" : "Quoted",
            ]),
          ),
          "No basket screen in the supervisor output.",
        );
      break;
    case 5:
      content = table(
        [
          "Observation",
          "Time UTC",
          "Resources",
          "Inputs",
          "Selected",
          "Decision",
        ],
        metadata
          .map((m, i) =>
            row(
              "sample:" + m.id,
              [
                "#" + m.id,
                time(m.at),
                count(m.resources),
                count(m.candidates),
                count(m.selected),
                m.admitted ? "Admitted" : "Blocked",
              ],
              m.id === s.id ? "picked" : "",
            ),
          )
          .reverse(),
        "No observations.",
      );
      break;
  }
  return `<div class="head blothead">${tabs(
    "tab",
    tabsList.map((name, i) => [i, name]),
    tab,
    "modules",
  )}${lab(tab === 0 && selected ? esc(selected) : tab === 5 ? "Session" : "Firm")}</div>${content}`;
}
