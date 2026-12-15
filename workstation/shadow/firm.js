// Each publication carries its own exclusive cut. A selector message is not a fill.
function summary() {
  const s = shown,
    j = s.execution,
    p = s.selector;
  const asOf = j ? "Journal · " + esc(j.cut) : "Journal unavailable";
  return (
    stat(
      "Last policy",
      p ? esc(p.label) : "—",
      p
        ? (p.previous ? "Prior selector · " : "Cut · ") + esc(p.cut)
        : "No receipt",
      "policy",
    ) +
    stat(
      "Valuation",
      s.failure ? "Failed" : s.admitted ? "Admitted" : "Blocked",
      "Shadow · " + esc(s.cut),
      "decision",
      s.admitted ? "" : "warn",
    ) +
    stat(
      "Capital",
      `${s.pools.filter((x) => x.conserved).length} <em>/ ${s.pools.length} pools</em>`,
      "Reconciled",
      "tab:2",
    ) +
    stat("Write attempts", j ? count(j.write_attempts) : "—", asOf, "journal") +
    stat("Trades", j ? count(j.trades) : "—", asOf, "journal") +
    stat(
      "Cash releases",
      j ? count(j.release_episodes) : "—",
      j ? count(j.retractions) + " retractions" : asOf,
      "journal",
    )
  );
}
function frontier() {
  const s = shown;
  const bounds = s.domains
    .map((d, i) =>
      route(
        "domain:" + i,
        `${lab(asset(d) + " · static log wealth")}<strong>[${q(d.lower)}, ${q(d.upper)}]</strong><small>${s.conditional ? "Conditional on earlier allocations" : "Completed fills"} · ${count(d.selected)} selected</small>`,
      ),
    )
    .join("");
  const pools = s.pools
    .map((p, i) =>
      route(
        "pool:" + i,
        `<span>P${p.id} · ${esc(p.origin)} · ${asset(p)}</span><b>${q(p.upfront)}</b><b class="estimate">${q(p.shadow)}</b>`,
        "funding",
      ),
    )
    .join("");
  return `<div class="scroll inset witness"><div class="bounds">${bounds}</div><div class="funding">${lab("Funding pool")}${lab("Reserve")}${lab("Shadow price")}</div>${pools}
 <p>One evaluated state per currency. Shadow price: marginal static log wealth per native cash unit.</p>
 ${rows([
   ["Joint recovery policy", s.jointPolicy ? "Supplied" : "Not priced"],
   ["Loss coverage input", s.lossAuthority ? "Present" : "Absent"],
 ])}</div>`;
}
function policyDetail() {
  const s = shown,
    p = s.selector;
  return (
    rows([
      ["Release", esc(s.run.split(":")[0])],
      ["Selector dispatch flag", s.dispatch ? "On" : "Off"],
      ["Last policy", p ? esc(p.label) : "No receipt"],
    ]) +
    (p
      ? rows([
          ["Selector", p.previous ? "Previous process" : "Current process"],
          ["Result cut", q(p.cut)],
        ]) +
        p.comparisons
          .map(
            (c) =>
              `<h3>Issue ${q(c.issue)}</h3>` +
              rows([
                ["Evidence cut", q(c.evidence)],
                ["Decision cut", q(c.cut)],
                ["Alternatives", q(c.alternatives)],
              ]) +
              (c.refused ? `<p>${esc(c.refused)}</p>` : ""),
          )
          .join("")
      : "") +
    "<p>Supervisor diagnostics. Dispatch configuration is not evidence of authorization, submission or a fill.</p>" +
    link("tab:6", "Historical baskets") +
    link("journal", "Execution journal")
  );
}
function journalDetail() {
  const j = shown.execution;
  if (!j)
    return "<p>No verified execution receipt at or before this observation.</p>";
  return (
    rows([
      ["Journal cut", q(j.cut)],
      ["Durable decisions", count(j.decisions)],
      ["Intents", count(j.intents)],
      ["Write attempts", count(j.write_attempts)],
      ["Native orders", count(j.native_orders)],
      ["Trades", count(j.trades)],
      ["Unconfirmed order states", count(j.order_ids_without_state)],
      ["Capital releases", count(j.release_episodes)],
      ["Retractions", count(j.retractions)],
      ["Accounts with conflicts", count(j.accounts_with_conflicts)],
    ]) +
    Object.entries(j.pending)
      .map(([boundary, n]) => pair("Pending · " + esc(boundary), count(n)))
      .join("") +
    j.accounts
      .map(
        (a, i) =>
          `<h3>Account ${i + 1}</h3>` +
          rows([
            ["Conservation", a.conserved ? "Established" : "Incomplete"],
            ["Postings", count(a.postings)],
            ["Orders", count(a.orders)],
            ["Settlements", count(a.settlements)],
          ]),
      )
      .join("") +
    j.releases
      .map(
        (r) =>
          "<h3>Release · " +
          q(r.at) +
          "</h3>" +
          rows([
            ["Instructions", count(r.clients)],
            ["Inventory cut", q(r.inventory)],
            ["Spendable cash cut", q(r.available)],
            [
              "Native net",
              r.retracted
                ? "Retracted · " + q(r.retracted)
                : shown.balances
                  ? q(r.net)
                  : "Hidden",
            ],
          ]),
      )
      .join("") +
    `<h3>Recovery paths</h3>` +
    (j.paths
      .map((p) =>
        rows([
          ["Decision", q(p.decision)],
          ["Elapsed · ns", q(p.elapsed)],
          [
            "Posted net",
            p.retracted ? "Retracted" : shown.balances ? q(p.net) : "Hidden",
          ],
        ]),
      )
      .join("") || "<p>No observed recovery paths.</p>") +
    `<p>Journal totals cover this recording only. No firm P&L inferred.</p><p class="digest">${esc(j.digest)}</p>`
  );
}
