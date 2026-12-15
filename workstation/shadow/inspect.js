function inspected() {
  const s = shown;
  let [kind, ix] = selection?.split(":") || ["decision"];
  const i = Number(ix);
  let title = "Shadow valuation",
    body = "";
  switch (kind) {
    case "basket": {
      const b = s.selector.baskets[i];
      title = "Historical basket · #" + esc(b.index);
      body =
        rows([
          ["Screen cut", q(b.cut)],
          ["Issue", q(b.issue)],
          ["Legs", count(b.legs.length)],
        ]) +
        [b.refused, b.reason, b.scope, b.publicationRefusal]
          .filter(Boolean)
          .map((t) => "<p>" + esc(t) + "</p>")
          .join("");
      for (const o of b.orders || [])
        body +=
          "<h3>" +
          esc(o.code) +
          "</h3>" +
          rows([
            ["Market", esc(o.origin)],
            ["Book cut", q(o.book)],
            ["Side", o.buy ? "Buy" : "Sell"],
            ["Quantity", q(o.quantity)],
            ["Limit", q(o.limit)],
            ["Undisplayed", q(o.undisplayed)],
            ["Gross debit", q(o.debit) + " " + esc(o.asset.code)],
          ]);
      break;
    }
    case "policy":
      title = "Live selector";
      body = policyDetail();
      break;
    case "journal":
      title = "Execution journal";
      body = journalDetail();
      break;
    case "level": {
      const l = levels[i];
      if (!l) return null;
      title = "Native route";
      body =
        `<h3>${esc(l.code)}</h3>` +
        rows([
          ["Origin", esc(l.origin)],
          ["Action", esc(l.side)],
          ["Price", q(l.price)],
          ["Route capacity", q(l.capacity)],
          ["Shared resource", "R" + esc(l.resource)],
          ["Resource capacity", q(l.resourceCapacity)],
          ["Units per route", q(l.units)],
          ["Reservation entries", esc(l.reserved.join(" · ") || "None")],
          ["Mirrored", l.mirror ? "Yes" : "No"],
          ["Source observation", esc(l.observation)],
        ]) +
        `<h3>Competing routes</h3>` +
        s.levels
          .filter((v) => v.resource === l.resource)
          .map((v) => pair(esc(v.code), `${esc(v.side)} · ${q(v.price)}`))
          .join("") +
        "<p>Displayed depth is not a fill. One resource can support multiple routes.</p>";
      break;
    }
    case "domain": {
      const d = s.domains[i];
      if (!d) return null;
      title = "Model scope";
      body =
        rows([
          ["Native asset", asset(d)],
          ["Lower log wealth", q(d.lower)],
          ["Upper log wealth", q(d.upper)],
          ["Conditional gap", q(d.gap)],
          ["Partial-fill floor", q(d.partialFloor)],
          ["Lower growth rate", q(d.lowerRate)],
          ["Upper growth rate", q(d.upperRate)],
        ]) +
        `<p>The static model assumes completed fills on declared support. It is not a continuing return.${s.conditional ? " Each currency is conditional on retaining earlier allocations." : ""}</p>` +
        d.reasons.map((r) => `<p>${esc(r)}</p>`).join("");
      break;
    }
    case "need": {
      const r = s.obligations[i];
      if (!r) return null;
      title = "Evidence";
      body =
        `<p>${esc(r.name)}</p>` +
        pair("Requirement", q(r.kind)) +
        pair("Occurrences", count(r.count)) +
        link("decision", "Decision");
      break;
    }
    case "order": {
      const o = s.orders[i];
      if (!o) return null;
      title = "Selected order";
      body =
        `<h3>${esc(o.code)}</h3>` +
        rows([
          ["Origin", esc(o.origin)],
          ["Side", q(o.side)],
          ["Quantity", q(o.quantity)],
          ["Limit", q(o.limit)],
          ["Max debit", q(o.debit)],
          ["Fee", q(o.fee)],
          ["Rebate", q(o.rebate)],
          ["Fee & slippage bound", q(o.feeBound)],
          ["Routes", esc(o.routes.join(", "))],
        ]) +
        "<p>Read-only proposal. No dispatch or fill is implied.</p>";
      break;
    }
    case "holding": {
      const h = s.holdings[i];
      if (!h) return null;
      title = "Payoff input";
      body =
        pair("Listing", q(h.contract?.code)) +
        pair("Asset", asset(h)) +
        "<p>Model input only. Position completeness depends on the keeper inventory.</p>" +
        link("tab:2", "Cash pools");
      break;
    }
    case "pool": {
      const p = s.pools[i];
      if (!p) return null;
      title = "Cash evidence";
      body =
        rows([
          ["Pool", `P${p.id} · ${esc(p.origin)}`],
          ["Asset", asset(p)],
          ["Environment", esc(p.environment || "Unverified")],
          ["Source conservation", p.conserved ? "Established" : "Incomplete"],
          ["Shadow price", q(p.shadow)],
          ["Upfront reserve", q(p.upfront)],
        ]) + "<p>Shadow price in log wealth per native cash unit.</p>";
      body += s.balances
        ? `<h3>Keeper observations</h3>${Object.entries(p.values)
            .map(([k, o]) =>
              pair(
                k.replaceAll("_", " "),
                q(o.value) + " · " + q(o.observation),
              ),
            )
            .join("")}`
        : "<p>Private amounts not included in this session.</p>";
      break;
    }
    case "authority":
      title = "Authorization";
      body =
        rows([
          ["Observer", "Read only"],
          ["Loss authority", s.lossAuthority ? "Recorded" : "None recorded"],
          [
            "Reservation coverage",
            s.reservedComplete ? "Complete" : "Incomplete",
          ],
        ]) +
        "<p>Only custody can dispatch an order. No order channel exists in this client.</p>";
      break;
    default: {
      const reasons = s.reasons.length
        ? s.reasons
        : s.domains.flatMap((d) => d.reasons);
      body =
        rows([
          ["Receipt", time(s.at) + " UTC"],
          ["Admission", s.admitted ? "Admitted" : "Blocked"],
          ["Currency domains", s.domains.length],
          ["Selected orders", s.orders.length],
          ["Selected declarations", s.selectedDeclarations],
        ]) +
        reasons.map((r) => `<p>${esc(r)}</p>`).join("") +
        link("tab:4", "Evidence requirements");
    }
  }
  return { title, body };
}
function inspectorPane() {
  const result = inspected();
  if (!result) {
    selection = null;
    return inspectorPane();
  }
  return `<div class="head detailtitle"><h2>${result.title}</h2><div class="spacer"></div>${tool("expand", "Expand inspector", "expand")}${tool("dismiss", "Return to joint decision", "close")}</div><div class="scroll details">${result.body}<details><summary>Shadow provenance</summary>${pair("Observation", date(shown.at) + " · " + time(shown.at) + " UTC")}${pair("Prefix", esc(shown.cut))}<p class="digest">${esc(shown.digest)}</p></details></div>`;
}
function search() {
  if (!shown) return;
  const items = [
    ["journal", "Execution journal", "Desk"],
    ["policy", "Live selector", "Desk"],
    ...tabsList.map((t, i) => ["tab:" + i, t, "Tool"]),
    ...origins.map((o, i) => ["origin:" + (i + 1), o, "Market"]),
    ...levels.map((l, i) => ["level:" + i, l.code + " · " + l.side, l.origin]),
    ...shown.pools.map((p, i) => [
      "pool:" + i,
      p.origin + " · " + p.asset,
      "Pool",
    ]),
    ...shown.orders.map((o, i) => ["order:" + i, o.code, "Order"]),
    ...shown.obligations.map((o, i) => [
      "need:" + i,
      o.kind || o.name,
      "Evidence",
    ]),
  ];
  showDialog(
    "Shadow",
    "Search",
    `<input autofocus type="search" aria-label="Search" placeholder="Contract, market or requirement"><div id="results"></div>`,
  );
  const input = $("#sheet input");
  input.oninput = () => {
    const term = input.value.toLowerCase();
    const matches = items.filter(([, name, kind]) =>
      (name + " " + kind).toLowerCase().includes(term),
    );
    $("#results").innerHTML =
      matches
        .map(([id, s, t]) =>
          route(id, `<span>${esc(s)}</span>${lab(esc(t))}`, "listitem"),
        )
        .join("") || "<p>No matches in scope</p>";
  };
  input.oninput();
  input.onkeydown = (e) => {
    if (e.key === "Enter") $("#results button")?.click();
  };
  input.focus();
}
