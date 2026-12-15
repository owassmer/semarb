// These markers are the three independent joint alternatives in the scenario.
// Nothing between them is priced. The estimate is never stacked onto a floor.
function frontier() {
  const point = plans[plan];
  const maxSize = Math.max(...plans.map((x) => x.size));
  const maxNet = Math.max(...plans.flatMap((x) => [x.floor, x.model]));
  function marker(p, i) {
    const x = (100 * p.size) / maxSize;
    return `<button data-act="plan:${i}" style="left:${x}%;--floor:${(90 * p.floor) / maxNet}%;--model:${(90 * p.model) / maxNet}%" class="marker" aria-pressed="${plan === i}" aria-label="${p.label}"><span class="stem"></span><span class="point floor"><b>${signed(p.floor)}</b></span>${p.model ? `<span class="point model"><b>${signed(p.model)}</b></span>` : ""}<span class="size">${cash(p.size)}</span></button>`;
  }
  return `<div class="head"><h2>Capital frontier</h2>${badge("Scenario")}${link("window", "Funding window")}</div>
 <div class="front"><div class="preview"><div>${lab("Deployed")}<strong>${cash(point.size)}</strong></div><div>${lab("Net floor¹")}<strong class="gain">${signed(point.floor)}</strong></div><div>${lab("Modeled²")}<strong class="estimate">${point.model ? signed(point.model) : "—"}</strong></div></div>
 <div class="plotframe">${plans.map(marker).join("")}</div>
 <div class="legend"><span class="gain">● &nbsp;Basket floor</span><span class="estimate">◆ &nbsp;BTC estimate</span><span class="dim">USD · discrete sizes</span></div></div>`;
}
function reviewPlan(n) {
  plan = n;
  tab = 3;
  if (book !== -1) focusBook(-1, "plan:" + plan);
  else {
    updateTiming();
    inspect("plan:" + plan);
  }
}
function links() {
  const ids = bookIds();
  return `<div class="head"><h2>Shared exposures</h2>${lab("Δ P&L · simulated")}</div><div class="riskmap scroll">
 <div class="maprow"><span></span>${scenarios.map(([name], i) => route("stress:" + i, name, risk === i ? "sel" : "")).join("")}</div>
 ${ids.map((i) => `<div class="maprow">${route("book:" + i, books[i].name)}${books[i].stress.map((amt, j) => `<button data-act="impact:${i}-${j}" class="cell ${amt < 0 ? "down" : "up"}" style="--intensity:${Math.min(70, Math.abs(amt) / 55)}%">${signed(amt)}</button>`).join("")}</div>`).join("")}
 <div class="maprow firm"><b>Firm</b>${scenarios.map(([, , v], i) => route("stress:" + i, signed(v), risk === i ? "sel" : "")).join("")}</div></div>`;
}
function impact(key) {
  const [i, j] = key.split(":")[1].split("-").map(Number);
  const b = books[i];
  const s = scenarios[j];
  return [
    b.name + " / stress",
    s[0],
    big("Book P&L impact", gain(b.stress[j])) +
      rows([
        ["Common shock", s[1]],
        ["Firm impact", gain(s[2])],
        ["Capital committed", cash(b.held)],
        ["Clearing pool", b.venue],
      ]) +
      subhead("Linked orders") +
      orders
        .map((o, k) =>
          o.book === i ? listItem("order:" + k, o.id, o.state) : "",
        )
        .join("") +
      link("book:" + i, "Positions & exposure"),
  ];
}
