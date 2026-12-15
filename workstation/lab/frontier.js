// These markers are the three independent joint alternatives in the scenario.
// Nothing between them is priced. The estimate is never stacked onto a floor.
function frontier() {
  const point = plans[plan];
  const maxNet = Math.max(...plans.flatMap((x) => [x.floor, x.model]));
  const step = Math.ceil(maxNet / 100) * 25;
  const scale = 4 * step;
  function marker(p, i) {
    const category = ["Local cash", "Full depth", "With BTC basis"][i];
    const label =
      p.label +
      ", " +
      cash(p.size) +
      " deployed, " +
      signed(p.floor) +
      " net floor" +
      (p.model ? ", " + signed(p.model) + " modeled" : "");
    return `<button data-act="plan:${i}" class="marker" aria-pressed="${plan === i}" aria-label="${label}">
      <span class="seriesBars">
        <span class="point floor" style="height:${(100 * p.floor) / scale}%"><b>${signed(p.floor)}</b></span>
        ${p.model ? `<span class="point model" style="height:${(100 * p.model) / scale}%"><b>${signed(p.model)}</b></span>` : ""}
      </span>
      <span class="size">${category}<small>${cash(p.size)}</small></span>
    </button>`;
  }
  return `<div class="head"><h2>Capital frontier</h2>${link("window", "Funding window")}</div>
 <div class="front"><div class="preview" aria-live="polite"><div>${lab("Deployed")}<strong>${cash(point.size)}</strong></div><div>${lab("Net floor¹")}<strong class="gain">${signed(point.floor)}</strong></div><div>${lab("Modeled²")}<strong class="estimate">${point.model ? signed(point.model) : "—"}</strong></div></div>
 <div class="plotframe"><div class="ticks" aria-hidden="true">${[4, 3, 2, 1, 0].map((i) => `<span>${cash(i * step)}</span>`).join("")}</div>${plans.map(marker).join("")}</div>
 <div class="legend"><span class="gain">Basket floor</span><span class="estimate">BTC estimate</span><span class="dim">USD · separate policies</span></div></div>`;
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
 ${ids.map((i) => `<div class="maprow">${route("book:" + i, books[i].name)}${books[i].stress.map((amt, j) => `<button data-act="impact:${i}-${j}" aria-label="${books[i].name}, ${scenarios[j][0]}, ${signed(amt)}" class="cell ${amt < 0 ? "down" : "up"}" style="--intensity:${Math.min(46, Math.abs(amt) / 80)}%">${signed(amt)}</button>`).join("")}</div>`).join("")}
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
