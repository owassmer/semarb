// Illustrative book-level paths. The six lines match the simulated firm series at every sample.
const paths = series.map(({ points, delta }) => {
  const lines = delta.map(() => []);
  points.forEach((total, i) => {
    const t = i / (points.length - 1);
    let prior = 0;
    delta.forEach((net, k) => {
      const offset =
        Math.sin(Math.PI * t) *
        (Math.cos(t * (9 + 3 * k) + k) * 0.13 +
          Math.sin(33 * t + k * 4) * 0.045 +
          Math.sin(96 * t + k) * 0.018) *
        Math.abs(net);
      const level = Math.round(net * t + offset);
      const correction = Math.round(
        (total - delta.reduce((a, x) => a + x, 0) * t) *
          [0.42, 0.24, 0.21, 0.17, 0.05, -0.09][k],
      );
      const v = k === delta.length - 1 ? total - prior : level + correction;
      lines[k].push(v);
      prior += v;
    });
  });
  return lines;
});
const lineAt = (i) => (i === -1 ? series[period].points : paths[period][i]);
function spark(i) {
  const v = lineAt(i),
    lo = Math.min(...v),
    span = Math.max(...v) - lo || 1;
  return `<svg viewBox="0 0 63 20" class="spark ${v.at(-1) < 0 ? "negative" : ""}" aria-hidden="true"><polyline points="${v.map((a, k) => ((k * 62) / (v.length - 1)).toFixed(1) + "," + (18 - ((a - lo) * 16) / span).toFixed(1)).join(" ")}" fill="none" stroke="currentColor" stroke-linejoin="round" stroke-width="1.35"/></svg>`;
}
// Prior session, prior five sessions and prior month. Same elapsed fraction and book as the primary series.
const priorEnds = [
  [1900, 1400, 1350, 850, -280, 400],
  [7500, 5300, 1100, 2400, 920, 1210],
  [10420, 19580, 4200, -1200, 8400, 3300],
];
const priorPaths = series.map((s, p) =>
  priorEnds[p].map((net, j) =>
    s.points.map((_, i) => {
      const t = i / (s.points.length - 1),
        weight = Math.abs(net) * Math.sin(t * Math.PI);
      return Math.round(
        net * t +
          weight *
            (0.32 * Math.sin(9 * t + p) +
              0.13 * Math.sin(29 * t + j / 3) +
              0.046 * Math.sin(97 * t + j) +
              0.14 * Math.cos(18 * t + j * 2)),
      );
    }),
  ),
);
function chartPanel() {
  return `<div class="head">${tabs(
    "metric",
    [
      ["net", "Realized P&L"],
      ["draw", "Drawdown"],
    ],
    metric,
    "metrics",
  )}${tabs(
    "period",
    series.map((s, i) => [i, s.key]),
    period,
  )}</div><div class="plotvalue" id="plotvalue"></div><div id="legend"></div><div id="chartbox" role="slider" tabindex="0" aria-valuemin="1" aria-label="${scope()} ${metric === "net" ? "realized P&L" : "drawdown"}, ${series[period].label}, USD" title="Use the arrow keys to inspect each sample"><svg id="plot" aria-hidden="true"></svg></div>`;
}
function draw() {
  const box = $("#chartbox");
  if (!box) return;
  const w = box.clientWidth,
    h = box.clientHeight;
  if (w < 140 || h < 60) return;
  const s = series[period],
    down = metric === "draw";
  let high = 0;
  const v = lineAt(book).map((n) => {
    high = Math.max(high, n);
    return down ? n - high : n;
  });
  let lastHigh = 0;
  const previous = v.map((_, i) => {
    const n =
      book === -1
        ? priorPaths[period].reduce((sum, line) => sum + line[i], 0)
        : priorPaths[period][book][i];
    lastHigh = Math.max(lastHigh, n);
    return down ? n - lastHigh : n;
  });
  const end = v.length - 1,
    lo = Math.min(0, ...v, ...(layout.compare ? previous : [])),
    hi = Math.max(0, ...v, ...(layout.compare ? previous : []));
  $("#legend").innerHTML =
    `<span class="nowKey ${v[end] < 0 || down ? "negative" : ""}">${s.label}</span><button data-act="compare" title="Toggle prior period" aria-pressed="${layout.compare}"><i></i>${["Prior session", "Prior 5 sessions", "Prior month"][period]}<b id="previous"></b></button>`;
  const unit = (hi - lo) / (h > 217 ? 5 : 4) || 1,
    decade = Math.pow(10, Math.floor(Math.log10(unit)));
  const step = [1, 2, 2.5, 4, 5, 10].find((x) => x * decade >= unit) * decade;
  const top = Math.max(0, Math.ceil(hi / step) * step),
    bottom = Math.min(0, Math.floor(lo / step) * step);
  const dx = (i) => 9 + (i * (w - 67)) / end,
    dy = (n) => 11 + ((h - 41) * (top - n)) / (top - bottom || 1);
  const grid = [];
  for (let a = top; a >= bottom; a -= step) {
    const y = dy(a);
    grid.push(
      `<path d="M8 ${y}H${w - 49}" stroke="var(--edge)" stroke-dasharray="${a === 0 ? "0" : "2 4"}"/><text x="${w - 1}" y="${y + 4}" text-anchor="end">${a < 0 ? "−" : ""}${fmt.format(Math.abs(a))}</text>`,
    );
  }
  function time(i) {
    if (period === 0) {
      let n = 480 + i * 5;
      return (
        String(Math.floor(n / 60)).padStart(2, "0") +
        ":" +
        String(n % 60).padStart(2, "0") +
        " ET"
      );
    }
    const x = (i * (s.time.length - 1)) / end;
    return Number.isInteger(x)
      ? s.time[x]
      : `${s.time[Math.floor(x)]} – ${s.time[Math.ceil(x)]}`;
  }
  s.time.forEach((t, i) => {
    if (w < 495 && i % 2 && i !== s.time.length - 1) return;
    const x = dx(period ? (end * i) / (s.time.length - 1) : i * 12);
    grid.push(
      `<text x="${x}" y="${h - 5}" text-anchor="${i === 0 ? "start" : period && i === s.time.length - 1 ? "end" : "middle"}">${t}</text>`,
    );
  });
  const stroke = down || v.at(-1) < 0 ? "var(--minus)" : "var(--gain)";
  const path = v
    .map((n, i) => (i ? "L" : "M") + dx(i).toFixed(1) + " " + dy(n).toFixed(1))
    .join(" ");
  const ref = previous
    .map((n, i) => (i ? "L" : "M") + dx(i).toFixed(1) + " " + dy(n).toFixed(1))
    .join(" ");
  const plot = $("#plot");
  plot.setAttribute("viewBox", `0 0 ${w} ${h}`);
  plot.innerHTML = `<defs><linearGradient id="field" x1="0" y1="${down ? 1 : 0}" x2="0" y2="${down ? 0 : 1}"><stop offset="0" stop-color="${stroke}" stop-opacity=".24"/><stop offset="1" stop-color="${stroke}" stop-opacity="0"/></linearGradient></defs>${grid.join("")}<path d="${path}L${dx(end)} ${dy(0)}H9Z" fill="url(#field)"/>${layout.compare ? `<path d="${ref}" stroke="var(--prior)" stroke-width="1.75" stroke-dasharray="5 3.5" stroke-linecap="round" opacity=".94" fill="none"/><circle id="refpoint" cx="${dx(end)}" cy="${dy(previous[end])}" r="3" fill="var(--prior)"/>` : ""}<path d="${path}" fill="none" stroke="${stroke}" stroke-width="2" stroke-linejoin="round"/><g id="cursor"></g>`;
  let index = end;
  box.setAttribute("aria-valuemax", String(end + 1));
  function mark(i, hover) {
    index = i;
    box.setAttribute("aria-valuenow", String(i + 1));
    box.setAttribute(
      "aria-valuetext",
      time(i) +
        ", " +
        signed(v[i]) +
        (layout.compare ? ", prior " + signed(previous[i]) : ""),
    );
    const x = dx(i),
      y = dy(v[i]);
    if (layout.compare) {
      $("#previous").textContent = signed(previous[i]);
      $("#refpoint").setAttribute("cx", x);
      $("#refpoint").setAttribute("cy", dy(previous[i]));
    }
    $("#cursor").innerHTML =
      `${hover ? `<path d="M${x} 6V${h - 27}" stroke="var(--muted)" stroke-dasharray="3 5"/>` : ""}<circle cx="${x}" cy="${y}" r="9" fill="${stroke}" opacity=".14"/><circle cx="${x}" cy="${y}" r="4.5" stroke="var(--base)" stroke-width="1.5" fill="${stroke}"/>`;
    $(".plotvalue").innerHTML =
      `<strong>${gain(v[i])}</strong>${!hover && !down && book === -1 ? `<span class="return">+${s.pc}</span>` : ""}<div class="spacer"></div>${lab(hover ? time(i) : down ? "Max " + cash(Math.min(...v)) : scope() + " · USD")}`;
  }
  function showAt(e) {
    const i = Math.max(
      0,
      Math.min(
        end,
        Math.round(
          ((e.clientX - box.getBoundingClientRect().left - 9) * end) / (w - 67),
        ),
      ),
    );
    mark(i, true);
  }
  mark(end, false);
  box.onpointermove = showAt;
  box.onpointerdown = showAt;
  box.onpointerleave = () => mark(end, false);
  box.onblur = () => mark(end, false);
  box.onkeydown = (event) => {
    const target = {
      ArrowLeft: index - 1,
      ArrowRight: index + 1,
      ArrowUp: index + 1,
      ArrowDown: index - 1,
      Home: 0,
      End: end,
    }[event.key];
    if (target === undefined) return;
    event.preventDefault();
    event.stopPropagation();
    mark(Math.min(end, Math.max(0, target)), true);
  };
}
