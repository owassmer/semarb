const listItem = (action, name, value) =>
  route(
    action,
    `<span>${name}</span><b>${value}</b>${icon("next", 15)}`,
    "listitem",
  );
const subhead = (s) => `<h3>${s}</h3>`;
const big = (name, value) =>
  `<div class="largevalue">${lab(name)}<strong>${value}</strong></div>`;
function tradeHistory(i) {
  const o = orders[i];
  return `<div class="history">${o.timeline.map(([when, a, b]) => `<div><time>${when}</time><span>${a}</span><b>${b}</b></div>`).join("")}</div>`;
}
function detail(key) {
  const [kind, n] = key.split(":"),
    i = Number(n);
  switch (kind) {
    case "account":
      return [
        "All books · USD",
        "Capital reconciliation",
        big("Net capital", "$1,248,420") +
          rows([
            ["Opening capital", "$1,240,000"],
            ["External flows", "$0"],
            ["Realized after costs", gain(8420)],
            ["Unexplained difference", "$0.00"],
            ["Open P&L at exit prices", gain(1260)],
            ["Estimated liquidation equity", "$1,249,680"],
          ]) +
          subhead("Balances") +
          cashPools
            .map(([name, b], j) => listItem("pool:" + j, name, cash(b)))
            .join("") +
          link("go:capital", "Treasury"),
      ];
    case "book": {
      const b = books[i];
      const related = orders
        .map((o, j) =>
          o.book === i
            ? listItem("order:" + j, o.id + " · " + o.act, o.state)
            : "",
        )
        .join("");
      return [
        b.venue,
        b.name,
        `<p class="description">${b.instrument} · ${b.strategy}</p><div class="twoval">${big("Net today", gain(b.net))}${big("Open P&L", gain(b.open))}</div>${rows(
          [
            ["Committed capital", cash(b.held)],
            ["Loss budget used", cash(b.bound)],
            [
              "Next release",
              b.at === "Review"
                ? "On hold"
                : cash(b.release) + " · " + b.at + " ET",
            ],
            ["Median recovery", b.horizon],
          ],
        )}<p>${b.note}</p>${subhead("Position legs") + pair("01", b.legs[0]) + pair("02", b.legs[1])}${subhead("Stress P&L") + scenarios.map(([s], k) => pair(s, gain(b.stress[k]))).join("")}${subhead("Costs today") + drivers.map(([name], j) => pair(name, cash(b.charged[j]))).join("")}${subhead("Parent orders") + related}${link("go:risk", "Risk scenarios")}`,
      ];
    }
    case "order": {
      const o = orders[i];
      return [
        o.id + " / " + o.time + " ET",
        books[o.book].name + " · " + o.act,
        `<div class="wordline">${badge(o.state)}${lab(o.route)}</div><p>${o.detail}</p>${rows(
          [
            ["Side", o.side],
            ["Filled / ordered", o.qty],
            ["Execution shortfall", cash(o.cost)],
            ["Reserve status", o.risk],
          ],
        )}${subhead("Order history")}${tradeHistory(i)}${
          i === 0
            ? subhead("Open risk") +
              rows([
                ["New rates entries", "Blocked"],
                ["Duplicate dispatch", "Blocked"],
                ["Release condition", "Venue reconciliation"],
              ])
            : ""
        }${subhead("Portfolio")}${listItem("book:" + o.book, books[o.book].name, cash(books[o.book].held))}${link("go:execution", "Execution")}`,
      ];
    }
    case "pool": {
      const [name, a, b, c, ids] = cashPools[i];
      return [
        "Cash & collateral",
        name,
        big("Available USD", cash(c)) +
          rows([
            ["Total capital", cash(a)],
            ["Committed", cash(b)],
            ["Transfer in transit", "$0"],
            ["Reconciliation", "Matched"],
          ]) +
          (ids.length
            ? subhead("Committed by book") +
              ids
                .map((j) =>
                  listItem("book:" + j, books[j].name, cash(books[j].held)),
                )
                .join("")
            : "") +
          subhead("Funding alternatives") +
          listItem("plan:1", "Event basket", "+$278 conditional") +
          link("go:capital", "All pools"),
      ];
    }
    case "limits":
      return [
        "Firm risk · USD",
        "Loss authorization",
        big("Remaining", "$3,540") +
          rows([
            ["Authorized loss", "$20,000"],
            ["Positions", "$13,600"],
            ["Working orders", "$2,860"],
            ["Utilization", "82.3%"],
          ]) +
          subhead("Exposure by book") +
          books
            .map((b, i) => listItem("book:" + i, b.name, cash(b.bound)))
            .join("") +
          "<p>Includes pending fills and unconfirmed orders. Scenario P&L is a separate stress estimate.</p>" +
          link("go:risk", "Stress tests"),
      ];
    case "plan": {
      const p = plans[i];
      return [
        "What-if · " + p.label,
        "Cash allocation",
        big("Treasury transfer", cash(p.transfer)) +
          rows([
            ["Venue cash", "$6,500"],
            ["Deployment", cash(p.size)],
            ["Incremental reserve", cash(p.loss)],
            ["Remaining risk capacity", cash(p.remain)],
            ["Est. recovery", p.recover],
          ]) +
          subhead("Payoff at completed size") +
          p.legs
            .map(
              ([name, size, value, rule]) =>
                pair(name + " · " + cash(size), gain(value)) +
                "<small>" +
                rule +
                "</small>",
            )
            .join("") +
          pair("Transfer fee included", cash(p.fee)) +
          (i ? pair("Additional floor vs. local", gain(278)) : "") +
          "<p>Conditional on full execution, cleared funding and unchanged depth. The loss reserve covers incomplete execution separately.</p>" +
          route(
            "select:" + i,
            "Compare alternatives " + icon("arrow", 16),
            "primary",
          ),
      ];
    }
    case "cost": {
      const [name, desc, val] = drivers[i];
      return [
        "P&L attribution · today",
        name,
        big(desc, cash(-val)) +
          books
            .map((b, j) => listItem("book:" + j, b.name, cash(b.charged[i])))
            .join("") +
          link("go:performance", "Performance"),
      ];
    }
    case "costs":
      return [
        "Performance · today",
        "P&L attribution",
        big("Before costs", "$11,389") +
          drivers
            .map(([s, d, v], i) => listItem("cost:" + i, s, cash(-v)))
            .join("") +
          pair("Net realized", gain(8420)) +
          pair("Open P&L", gain(1260)),
      ];
    case "closeout":
      return [
        "Portfolio · USD",
        "Liquidation estimate",
        big("Open P&L", gain(1260)) +
          books
            .map((b, i) => listItem("book:" + i, b.name, gain(b.open)))
            .join("") +
          rows([
            ["Net capital", "$1,248,420"],
            ["Estimated liquidation equity", "$1,249,680"],
          ]) +
          "<p>Indicative exit value after costs. Unrealized P&L is excluded from reconciled capital.</p>",
      ];
    case "releases":
      return [
        "Treasury · ET",
        "Release schedule",
        big("Expected by 17:00", "$336,000") +
          releases
            .map((i) =>
              listItem(
                "book:" + i,
                books[i].at + " · " + books[i].name,
                cash(books[i].release),
              ),
            )
            .join("") +
          "<p>Principal only. Pending releases are excluded from free cash. PJM balances remain on hold.</p>",
      ];
    case "periodInfo":
      return [
        "After costs · USD",
        "Performance",
        series
          .map((s, j) =>
            listItem("horizon:" + j, s.label, signed(s.net) + " · +" + s.pc),
          )
          .join("") +
          subhead("Attribution · " + series[period].label) +
          books
            .map((b, j) =>
              listItem("book:" + j, b.name, gain(series[period].delta[j])),
            )
            .join(""),
      ];
    case "control":
      return [
        "Simulation · session control",
        paused ? "Resume entries" : "Pause new entries",
        `<div class="wordline">${badge("Simulated only")}</div>${rows([
          ["Scope", "All books"],
          ["New risk", paused ? "Resume" : "Pause"],
          ["US rates hedge hold", "Unchanged"],
          ["Working orders", "Unchanged"],
          ["Exits & hedges", "Enabled"],
        ])}<p>Local preview only. No exchange connection. This control does not cancel working orders or release reserves.</p>${route("confirm", paused ? "Resume simulated entries" : "Pause simulated entries", "primary")}${route("close", "Cancel", "outline")}`,
      ];
    case "simulation":
      return [
        "SemArb · desk controls",
        "Shortcuts",
        rows([
          ["Focus a book", "↑ / ↓"],
          ["All books", "0"],
          ["Blotter tools", "1 – 6"],
          ["Search", "/  or  ⌘K"],
          ["Back / clear focus", "Esc"],
          ["Resize panes", "Drag divider"],
          ["Reset divider", "Double-click"],
        ]) +
          subhead("Session") +
          rows([
            ["Data", "Simulated · USD"],
            ["As of", "14 Oct 2026 · 14:30 ET"],
            ["Venue connections", "None"],
            ["Orders & transfers", "Disabled"],
          ]) +
          "<p>All holdings, P&L and events are fictional. Entry controls apply to this preview only.</p>" +
          `<details><summary>Font licenses</summary><pre>${$("#licenses").innerHTML}</pre></details>`,
      ];
    default:
      throw new Error("Unknown view " + key);
  }
}
