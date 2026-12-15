function lowerDetail() {
  if (timing()) return "";
  if (tab === 3) {
    const p = plans[plan];
    return `<div class="sleeve"><div class="flowhead"><h3>Selected policy</h3>${lab(p.label)}</div><div class="allocationdata">${[
      ["Transfer cost", cash(p.fee)],
      ["Additional floor", gain(plan === 0 ? 0 : 278)],
      ["Remaining loss capacity", cash(p.remain)],
      ["Recovery", p.recover],
    ]
      .map(([k, v]) => `<div>${lab(k)}<b>${v}</b></div>`)
      .join("")}</div></div>`;
  }
  if (tab === 0 && book >= 0 && records().length) {
    const matches = records();
    const [order, i] =
      matches.find(([o, n]) => inspector === "order:" + n) || matches[0];
    return `<div class="sleeve"><div class="flowhead"><h3>${order.id} &nbsp; / &nbsp; Order history</h3>${link("order:" + i, "Details")}</div><div class="path">${order.timeline.map(([time, name, val]) => `<div><time>${time}</time><i></i><span>${name}</span><b>${val}</b></div>`).join("")}</div></div>`;
  }
  if (book >= 0 && [1, 2, 5].includes(tab)) {
    const b = books[book];
    return `<div class="sleeve"><div class="flowhead"><h3>${b.name} &nbsp; / &nbsp; Stress P&L</h3>${lab("USD")}</div><div class="allocationdata">${scenarios.map(([s], i) => route("stress:" + i, lab(s) + "<b>" + gain(b.stress[i]) + "</b>")).join("")}</div></div>`;
  }
  return "";
}
