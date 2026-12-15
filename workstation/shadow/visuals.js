function disposeVisuals(canvas) {
  for (const stage of canvas.querySelectorAll(
    ".qd-chartStage,.qd-constellationStage",
  )) {
    stage._resize?.disconnect();
  }
}

// The observer belongs to the stage. Replacing a workspace must not retain the
// old DOM, its telemetry or its event handlers.
function observeViz(stage, draw) {
  stage._resize?.disconnect();
  let w, h;
  function resize() {
    if (!stage.isConnected || stage.clientWidth < 130) return;
    if (
      w === stage.clientWidth &&
      (stage.id === "qdConstellationStage" || h === stage.clientHeight)
    )
      return;
    w = stage.clientWidth;
    h = stage.clientHeight;
    draw(w, h);
  }
  resize();
  stage._resize = new ResizeObserver(resize);
  stage._resize.observe(stage);
}

const chartNumber = new Intl.NumberFormat("en-US", {
  maximumSignificantDigits: 3,
  notation: "compact",
});
const chartFmt = (v) => (Number.isFinite(v) ? chartNumber.format(v) : "—");
const chartTime = (v) =>
  Number.isFinite(v) && Math.abs(v) <= 8.64e15 ? time(v) : "—";
const chartDur = (v) =>
  v > 0 && v < 0.001 ? chartFmt(v * 1e6) + "µs" : dur(v);
const chartPct = (v) =>
  v > 0 && v < 0.1
    ? "<0.1%"
    : v < 100 && v > 99.95
      ? ">99.9%"
      : v.toFixed(1) + "%";

function chartLegend(stage, entries) {
  let legend = stage.parentElement.querySelector(".qd-chartKey");
  if (!legend) {
    legend = document.createElement("div");
    legend.className = "qd-chartKey";
    stage.before(legend);
  }
  legend.innerHTML = entries
    .map(
      ([label, color, mark = ""]) =>
        `<span><i class="${mark}" style="color:${color}"></i>${esc(label)}</span>`,
    )
    .join("");
}

function chartEmpty(svg, message) {
  svg.setAttribute("aria-label", message);
  svg.innerHTML = `<text x="50%" y="50%" text-anchor="middle">${esc(message)}</text>`;
}

function chartGrid(left, right, top, bottom, axes) {
  return [0, 0.25, 0.5, 0.75, 1]
    .map((frac) => {
      const y = bottom - frac * (bottom - top);
      const labels = axes
        .map(({ max, format, color }, i) => {
          if (
            max == null ||
            (max < 4 && frac !== 1 && frac !== 0 && frac !== 0.5)
          )
            return "";
          return `<text x="${i ? right + 8 : left - 8}" y="${y + 4}" text-anchor="${i ? "start" : "end"}" fill="${color}">${esc(frac ? format(max * frac) : "0")}</text>`;
        })
        .join("");
      return `<path d="M${left} ${y}H${right}" stroke="var(--line)" stroke-dasharray="${frac ? "3 4" : "none"}"/>${labels}`;
    })
    .join("");
}

function chartEndpoints(W, H, left, right, first, last) {
  // Long cut IDs still fit on small phones. The cursor carries both full values.
  if ((first.length + last.length) * 7 + 10 > right - left) {
    left = 2;
    right = W - 2;
  }
  if (first === last)
    return `<text x="${W / 2}" y="${H - 4}" text-anchor="middle">${esc(first)}</text>`;
  return `<text x="${left}" y="${H - 4}">${esc(first)}</text>
    <text x="${right}" y="${H - 4}" text-anchor="end">${esc(last)}</text>`;
}

// Place a measured tooltip on whichever side has room and keep it inside its card.
function showChartTip(tip, x, heading, rows) {
  tip.innerHTML =
    `<strong>${esc(heading)}</strong>` +
    rows
      .map(
        ([label, value]) =>
          `<div class="trow"><span>${esc(label)}</span><b>${esc(value)}</b></div>`,
      )
      .join("");
  tip.classList.add("show");
  const w = Math.ceil(tip.getBoundingClientRect().width);
  const max = Math.floor(tip.parentElement.getBoundingClientRect().width) - w;
  tip.style.left =
    Math.max(0, Math.min(max, x + 12 <= max ? x + 12 : x - 12 - w)) + "px";
}

// A chart is one tab stop regardless of sample count. The cursor is independent
// of the selected cut, so browsing does not silently change the decision pane.
function chartCursor(
  stage,
  svg,
  tip,
  { label, xs, initial, info, cross, pick, nearest },
) {
  const end = xs.length - 1;
  const keepOpen =
    tip.classList.contains("show") || document.activeElement === stage;
  let index =
    keepOpen && stage.hasAttribute("aria-valuenow")
      ? Math.min(end, Math.max(0, Number(stage.getAttribute("aria-valuenow")) - 1))
      : initial;
  let visible = false;
  const cursor = document.createElementNS(svg.namespaceURI, "g");
  cursor.setAttribute("pointer-events", "none");
  svg.append(cursor);
  stage.tabIndex = 0;
  stage.setAttribute("role", "slider");
  stage.setAttribute("aria-label", label);
  stage.setAttribute("aria-valuemin", "1");
  stage.setAttribute("aria-valuemax", String(end + 1));
  stage.setAttribute(
    "aria-description",
    "Arrow keys browse samples." + (pick ? " Enter selects a decision." : ""),
  );
  svg.setAttribute("aria-hidden", "true");

  function hide() {
    visible = false;
    tip.classList.remove("show");
    cursor.replaceChildren();
  }
  function reveal(i, show = true) {
    if (i === index && visible && show) return;
    index = i;
    const [heading, rows] = info(i);
    stage.setAttribute("aria-valuenow", String(i + 1));
    stage.setAttribute(
      "aria-valuetext",
      [heading, ...rows.map((row) => row.join(" "))].join(", "),
    );
    if (!show) return;
    visible = true;
    showChartTip(tip, xs[i], heading, rows);
    cursor.innerHTML = cross(i);
  }
  function point(e) {
    const rect = stage.getBoundingClientRect();
    const x = e.clientX - rect.left;
    if (nearest) return nearest(x, e.clientY - rect.top, e.target);
    return xs.reduce(
      (best, v, i) => (Math.abs(v - x) <= Math.abs(xs[best] - x) ? i : best),
      0,
    );
  }
  function inspect(e) {
    const i = point(e);
    if (i < 0) hide();
    else reveal(i);
  }
  stage.onpointermove = inspect;
  stage.onpointerdown = inspect;
  stage.onpointercancel = hide;
  stage.onpointerleave = (e) => {
    if (e.pointerType !== "touch") hide();
  };
  stage.onfocus = () => reveal(index);
  stage.onblur = hide;
  stage.onclick = pick
    ? (e) => {
        const i = point(e);
        if (i >= 0) pick(i);
      }
    : null;
  stage.onkeydown = (e) => {
    if (e.ctrlKey || e.metaKey || e.altKey) return;
    const delta = {
      ArrowLeft: -1,
      ArrowDown: -1,
      ArrowRight: 1,
      ArrowUp: 1,
      Home: -index,
      End: end - index,
    };
    if (Object.hasOwn(delta, e.key))
      reveal(Math.max(0, Math.min(end, index + delta[e.key])));
    else if (pick && [" ", "Enter"].includes(e.key)) pick(index);
    else if (visible && e.key === "Escape") hide();
    else return;
    e.preventDefault();
    e.stopPropagation();
  };
  hide();
  reveal(index, keepOpen);
}

function visualScale(values, minimum = 0) {
  const finite = values.filter(Number.isFinite);
  if (!finite.length) return null;
  const max = Math.max(minimum, ...finite);
  if (max <= 0) return 1;
  const unit = 10 ** Math.floor(Math.log10(max));
  return (Math.ceil((max / unit) * 2) * unit) / 2;
}

// Break paths at unavailable measurements. An unknown rate at the first
// observation isn't a measured zero. Keep isolated samples visible as dots.
function traceSeries(id, xs, ys, base, color, dashed) {
  let parts = "",
    dots = "",
    areas = "";
  for (let i = 0; i < xs.length; ) {
    if (ys[i] == null) {
      i++;
      continue;
    }
    const first = i;
    let path = "";
    while (i < xs.length && ys[i] != null) {
      path +=
        (i === first ? "M" : "L") + xs[i].toFixed(2) + " " + ys[i].toFixed(2);
      i++;
    }
    parts += path;
    if (first === i - 1 || i === xs.length)
      dots += `<circle cx="${xs[i - 1]}" cy="${ys[i - 1]}" r="3" fill="${color}" stroke="var(--surface)" stroke-width="1"/>`;
    if (!dashed) areas += `${path}V${base}H${xs[first]}Z`;
  }
  const fill = areas
    ? `<defs><linearGradient id="${id}" x1="0" y1="0" x2="0" y2="1">
    <stop stop-color="${color}" stop-opacity=".22"/><stop offset="1" stop-color="${color}" stop-opacity=".02"/></linearGradient></defs>
    <path d="${areas}" fill="url(#${id})"/>`
    : "";
  return `${fill}<path d="${parts}" fill="none" stroke="${color}" stroke-width="${dashed ? 1.7 : 2}" stroke-dasharray="${dashed ? "5 3" : "none"}" stroke-linejoin="round"/>${dots}`;
}

function drawSeries(
  stage,
  svg,
  tip,
  samples,
  series,
  { decision = false, bars = false } = {},
) {
  const W = stage.clientWidth,
    H = stage.clientHeight;
  svg.setAttribute("viewBox", `0 0 ${W} ${H}`);
  if (!samples.length) return chartEmpty(svg, "No samples in this observation");
  const axes = series.map(([name, key, color, format, unit, min]) => {
    const values = samples.map((row) => (row[key] >= 0 ? row[key] : null));
    const max = visualScale(values, min);
    const labels =
      max == null ? [] : [0.25, 0.5, 0.75, 1].map((v) => format(v * max));
    const pad =
      max == null ? 14 : 10 + 7 * Math.max(...labels.map((l) => l.length));
    return { name, values, max, color, format, unit, pad };
  });
  const [a, b] = axes;
  if (a.max == null && b.max == null)
    return chartEmpty(svg, "No measurements in this observation");
  const left = a.pad,
    right = W - b.pad,
    top = 11,
    bottom = H - 29;
  const last = samples.length - 1;
  const start = samples[0].at,
    stop = samples[last].at;
  const useTime =
    !decision &&
    start < stop &&
    samples.every(
      (p, i) => Number.isFinite(p.at) && (!i || p.at >= samples[i - 1].at),
    );
  const xs = samples.map(
    (p, i) =>
      left +
      (right - left) *
        (useTime ? (p.at - start) / (stop - start) : last ? i / last : 0.5),
  );
  const ys = axes.map(({ values, max }) =>
    values.map((v) =>
      Number.isFinite(v) ? bottom - ((bottom - top) * v) / max : null,
    ),
  );
  const selected = decision ? activeDecisionIndex() : last;
  chartLegend(
    stage,
    axes
      .map((axis, i) => [
        axis.name + (axis.max == null ? " · unavailable" : ""),
        axis.color,
        i ? "dashed" : bars ? "bar" : "line",
      ])
      .concat(decision ? [["Acts", "var(--gain)", "diamond"]] : []),
  );
  let primary;
  if (bars) {
    primary = xs
      .map((x, i) => {
        if (ys[0][i] == null) return "";
        const width = Math.max(
          0.5,
          Math.min(
            12,
            (x - (xs[i - 1] ?? left - 20)) * 0.72,
            ((xs[i + 1] ?? right + 20) - x) * 0.72,
          ),
        );
        return `<rect x="${x - width / 2}" y="${ys[0][i]}" width="${width}" height="${bottom - ys[0][i]}" rx="1.5" fill="${a.color}" opacity=".78"/>`;
      })
      .join("");
  } else {
    primary = traceSeries("qdSeriesFill", xs, ys[0], bottom, a.color, false);
  }
  const vertical = (i) =>
    `<path d="M${xs[i]} ${top}V${bottom}" stroke="var(--focus)" stroke-dasharray="3 3"/>`;
  const markers = decision
    ? samples
        .map((p, i) => {
          const x = xs[i],
            y = ys[0][i];
          if (y == null) return "";
          return p.acts?.length
            ? `<rect x="${x - 4}" y="${y - 4}" width="8" height="8" fill="var(--gain)" stroke="var(--base)" transform="rotate(45 ${x} ${y})"/>`
            : `<circle cx="${x}" cy="${y}" r="${i === selected ? 4 : 2}" fill="${i === selected ? "var(--focus)" : a.color}"/>`;
        })
        .join("") + vertical(selected)
    : "";
  const xlabel = (i) =>
    decision
      ? "Cut " + count(samples[i].cut)
      : useTime || !last
        ? chartTime(samples[i].at) + " UTC"
        : "Sample " + count(i + 1);
  svg.innerHTML =
    chartGrid(left, right, top, bottom, axes) +
    primary +
    traceSeries("", xs, ys[1], bottom, b.color, true) +
    markers +
    chartEndpoints(
      W,
      H,
      Math.min(left, W * 0.12),
      Math.max(right, W * 0.88),
      xlabel(0),
      xlabel(last),
    );
  const info = (i) => {
    const p = samples[i];
    const title = decision ? "Cut " + count(p.cut) : p.extra;
    const rows = axes.map(({ name, values, format, unit }) => [
      name,
      Number.isFinite(values[i]) ? (unit || format)(values[i]) : "—",
    ]);
    if (decision)
      rows.push(
        ["Acts / sent", p.acts.length + " / " + p.sent.length],
        ["Compute", chartDur(p.timing?.total)],
      );
    return [chartTime(p.at) + " UTC · " + title, rows];
  };
  const cross = (i) =>
    vertical(i) +
    axes
      .map(({ color }, j) =>
        ys[j][i] == null
          ? ""
          : `<circle cx="${xs[i]}" cy="${ys[j][i]}" r="4.5" fill="${color}" stroke="var(--surface)" stroke-width="1.5"/>`,
      )
      .join("");
  chartCursor(stage, svg, tip, {
    label: a.name + " and " + b.name,
    xs,
    initial: selected,
    info,
    cross,
    pick: decision ? (i) => act("pick-dec:" + i, stage) : null,
  });
}

function mountOverviewDynamicsChart() {
  const stage = $("#qdPulseStage"),
    svg = $("#qdPulseSvg"),
    tip = $("#qdPulseTip");
  if (!stage || !svg || !tip || !shown) return;
  const tel = shown.telemetry || {};
  const rate = (v) => chartFmt(v) + "/s";
  const mib = (v) =>
    v >= 1024 ? chartFmt(v / 1024) + " GiB" : chartFmt(v) + " MiB";
  const tape = qd.pulseMode === "tape";
  let samples, series;
  if (tape) {
    samples = (tel.tapeHistory || []).map((p) => ({
      ...p,
      extra: "Segment " + count(p.seg),
    }));
    series = [
      ["Write rate · MiB/min", "mbMin", "var(--gain)", chartFmt],
      ["Cumulative MiB", "cumMb", "var(--prior)", chartFmt, mib],
    ];
  } else if (qd.pulseMode === "ring") {
    samples = (tel.ringHistory || []).map((p) => ({
      ...p,
      extra: "Seq " + count(p.next),
    }));
    series = [
      ["Events/s", "evSec", "var(--gain)", chartFmt, rate],
      [
        "Host CPU",
        "cpuPct",
        "var(--prior)",
        (v) => chartFmt(v) + "%",
        null,
        100,
      ],
    ];
  } else {
    samples = (tel.catalogHistory || []).map((p) => ({
      ...p,
      extra: "Receipt " + count(p.receipt),
    }));
    series = [
      ["Fold lag", "lagSec", "var(--alert)", chartDur],
      ["Fold rate · events/s", "rate", "var(--estimate)", chartFmt, rate],
    ];
  }
  observeViz(stage, () =>
    drawSeries(stage, svg, tip, samples, series, { bars: tape }),
  );
}
// The unmasked denominator is the collector's exact, conserved USD total.
// Convert only the final dimensionless proportion for SVG coordinates.
function buildBankrollDonutHtml(idPrefix) {
  const s = shown;
  const pools = s.pools || [];
  const colors = [
    "var(--gain)",
    "var(--estimate)",
    "var(--prior)",
    "var(--alert)",
    "var(--focus)",
  ];
  const total = s.balances ? parseQ(s.bankroll?.usdFundable) : null;
  const groups = new Map();
  for (const p of pools) {
    if (
      s.balances &&
      (p.asset !== "USD" || !p.fundable || !p.conserved || !parseQ(p.funds))
    )
      continue;
    if (!groups.has(p.origin)) groups.set(p.origin, []);
    groups.get(p.origin).push(p);
  }
  const slices = [...groups]
    .map(([key, group], i) => {
      const color = colors[i % colors.length];
      if (s.balances) {
        const balance = sumVenueUsd(group);
        const [n, d] = parseQ(balance);
        const share =
          total && total[0] > 0n && n >= 0n
            ? Number((n * total[1] * 100000000n) / (d * total[0])) / 1000000
            : null;
        const pct =
          share === 0 && n > 0n
            ? "<0.1%"
            : share == null
              ? "—"
              : chartPct(share);
        return { key, color, share, pct, display: qUsd(balance, 4) };
      }
      const ok = group.filter((p) => p.fundable).length;
      const share = (100 * group.length) / pools.length;
      return {
        key,
        color: ok ? color : "var(--loss)",
        share,
        pct: chartPct(share),
        display: ok + "/" + group.length,
      };
    })
    .sort((a, b) => b.share - a.share);
  const showShares =
    slices.length &&
    slices.every((sl) => sl.share != null) &&
    Math.abs(slices.reduce((sum, sl) => sum + sl.share, 0) - 100) < 0.001;
  const centerBig = s.balances
    ? total
      ? qUsd(s.bankroll.usdFundable, 4)
      : "—"
    : pools.length
      ? pools.filter((p) => p.fundable).length + "/" + pools.length
      : "—";
  const centerSub = s.balances ? "Fundable USD" : "Fundable pools";
  const C = 2 * Math.PI * 64;
  let offset = 0,
    arcs = "",
    legend = "";
  for (const sl of slices) {
    const label = sl.key.toUpperCase();
    const pct = showShares ? sl.pct : "—";
    const active = qd.venue === sl.key;
    const attrs = `data-act="qd-venue:${active ? "" : esc(sl.key)}" data-donut="${idPrefix}" data-big="${esc(sl.display)}" data-sub="${esc(label)}"`;
    if (showShares && sl.share > 0) {
      const span = (C * sl.share) / 100;
      const length = span - (slices.length > 1 ? Math.min(3, span * 0.1) : 0);
      arcs += `<circle class="qd-donutArc" ${attrs} cx="84" cy="84" r="64" fill="none" stroke="${sl.color}" stroke-width="${active ? 17 : 13}" stroke-dasharray="${length} ${C - length}" stroke-dashoffset="${-offset}" transform="rotate(-90 84 84)"/>`;
      offset += span;
    }
    const desc = `${label} · ${sl.display} ${s.balances ? "fundable USD" : "fundable pools"} · ${pct} of ${s.balances ? "USD" : "pools"}`;
    legend += `<button type="button" class="qd-donutLeg ${active ? "active" : ""}" ${attrs} aria-pressed="${active}" aria-label="${esc(desc)}" title="${esc(desc)}">
      <i style="background:${sl.color}"></i><span class="name">${esc(label)}</span>
      <span class="pct">${esc(pct)}</span><b>${esc(sl.display)}</b></button>`;
  }
  return `<div class="qd-donutWrap" data-donut-box="${idPrefix}" data-default-big="${esc(centerBig)}" data-default-sub="${esc(centerSub)}">
    <svg class="qd-donutSvg" viewBox="0 0 168 168" role="img" aria-label="${esc(centerBig)} ${centerSub}">
      <circle cx="84" cy="84" r="64" fill="none" stroke="var(--line)" stroke-width="13"/>
      ${arcs}
      <text class="qd-donutBig" style="font-size:${donutFontSize(centerBig, 18)}px" x="84" y="81" text-anchor="middle">${esc(centerBig)}</text>
      <text class="qd-donutSub" x="84" y="99" text-anchor="middle">${centerSub}</text>
    </svg>
    <div class="qd-donutLegend">${legend || (s.balances ? "No fundable USD pools" : "No pools in this observation")}</div>
  </div>`;
}

function donutFontSize(s, max) {
  return Math.min(max, 168 / Math.max(1, s.length));
}

function highlightDonut(e) {
  const el = e.target.closest("[data-donut]");
  if (!el) return;
  const box = el.closest("[data-donut-box]");
  const reset = e.type === "pointerout" || e.type === "focusout";
  if (
    reset &&
    e.relatedTarget &&
    box.contains(e.relatedTarget) &&
    e.relatedTarget.closest("[data-donut]")
  )
    return;
  const label = reset ? box.dataset.defaultSub : el.dataset.sub;
  const value = reset ? box.dataset.defaultBig : el.dataset.big;
  const big = box.querySelector(".qd-donutBig"),
    sub = box.querySelector(".qd-donutSub");
  big.textContent = value;
  sub.textContent = label;
  big.style.fontSize = donutFontSize(value, 18) + "px";
  sub.style.fontSize = donutFontSize(label, 11) + "px";
  for (const item of box.querySelectorAll("[data-donut]")) {
    item.classList.toggle(
      "highlight",
      !reset && item.dataset.act === el.dataset.act,
    );
  }
}
for (const event of ["pointerover", "pointerout", "focusin", "focusout"])
  document.addEventListener(event, highlightDonut);
function mountDecisionVisuals() {
  const stage = $("#qdDecChartStage"),
    svg = $("#qdDecChartSvg"),
    tip = $("#qdDecTip");
  const decs = shown?.decisions || [];
  if (!stage || !svg || !tip || !decs.length) return;
  const selected = activeDecisionIndex();
  const pick = (i) => act("pick-dec:" + i, stage);
  observeViz(stage, (W, H) => {
    if (qd.decMetric === "cols") {
      drawSeries(
        stage,
        svg,
        tip,
        decs,
        [
          ["Columns", "columnsTotal", "var(--estimate)", chartFmt, count],
          ["Scopes", "scopes", "var(--prior)", chartFmt, count],
        ],
        { decision: true },
      );
      return;
    }
    const max = visualScale(decs.map((d) => d.timing?.total));
    svg.setAttribute("viewBox", `0 0 ${W} ${H}`);
    if (max == null) return chartEmpty(svg, "No decision timing");
    const left = 60,
      right = W - 16,
      top = 14,
      bottom = H - 30;
    const y = (v) => bottom - ((bottom - top) * v) / max;
    const grid = chartGrid(left, right, top, bottom, [
      { max, format: chartDur, color: "var(--muted)" },
    ]);
    const info = (i) => {
      const d = decs[i];
      return [
        "Cut " + count(d.cut) + " · " + chartTime(d.at) + " UTC",
        [
          ["Columns / scopes", count(d.columnsTotal) + " / " + count(d.scopes)],
          ["Acts / sent", d.acts.length + " / " + d.sent.length],
          ["Compute", chartDur(d.timing?.total)],
        ],
      ];
    };

    if (qd.decMetric === "scatter") {
      const minCols = Math.min(...decs.map((d) => d.columnsTotal));
      const maxCols = Math.max(...decs.map((d) => d.columnsTotal));
      const span = Math.log1p(maxCols) - Math.log1p(minCols);
      const maxScopes = Math.max(1, ...decs.map((d) => d.scopes));
      const xs = decs.map((d) =>
        span
          ? left +
            ((right - left) *
              (Math.log1p(d.columnsTotal) - Math.log1p(minCols))) /
              span
          : (left + right) / 2,
      );
      const ys = decs.map((d) => y(d.timing?.total));
      const radii = decs.map((d) => 3 + 8 * Math.sqrt(d.scopes / maxScopes));
      const bubbles = decs
        .map((d, i) => {
          if (!Number.isFinite(ys[i])) return "";
          const col = d.acts.length ? "var(--gain)" : "var(--estimate)";
          return `<circle class="qd-bubble" data-bidx="${i}" cx="${xs[i]}" cy="${ys[i]}" r="${radii[i]}" fill="${col}" fill-opacity=".26" stroke="${col}" stroke-width="1.25"/>`;
        })
        .join("");
      const ring = (i, color) =>
        Number.isFinite(ys[i])
          ? `<circle cx="${xs[i]}" cy="${ys[i]}" r="${radii[i] + 2}" fill="none" stroke="${color}" stroke-width="1.6" pointer-events="none"/>`
          : "";
      const nearest = (x, y, target) => {
        if (target.dataset.bidx) return Number(target.dataset.bidx);
        let best = -1,
          min = 18;
        xs.forEach((cx, i) => {
          const distance = Math.hypot(x - cx, y - ys[i]);
          if (distance < min) {
            min = distance;
            best = i;
          }
        });
        return best;
      };
      chartLegend(stage, [
        ["No acts", "var(--estimate)"],
        ["Acts", "var(--gain)"],
        ["Size by scopes", "var(--muted)", "ring"],
        ["Columns · log(1+x)", "var(--muted)", "line"],
      ]);
      svg.innerHTML =
        grid +
        bubbles +
        ring(selected, "var(--ink)") +
        chartEndpoints(W, H, left - 18, W - 2, count(minCols), count(maxCols));
      chartCursor(stage, svg, tip, {
        label: "Columns and compute duration by cut",
        xs,
        initial: selected,
        info,
        cross: (i) => ring(i, "var(--focus)"),
        nearest,
        pick,
      });
      return;
    }

    // probe.py defines total as these four terms. Books, scopes, inventory
    // and coupling are nested menu timings and do not sum to the total.
    const parts = [
      ["Menus", "menus", "var(--estimate)"],
      ["Credal K", "credal", "var(--prior)"],
      ["Search", "searches", "var(--alert)"],
      ["Decide", "decide", "var(--gain)"],
    ];
    chartLegend(stage, [
      ...parts.map(([label, , color]) => [label, color, "bar"]),
      ["Acts", "var(--ink)"],
    ]);
    const slot = (right - left) / decs.length;
    const width = Math.min(24, slot * 0.75);
    const xs = decs.map((_, i) => left + (i + 0.5) * slot);
    const highlight = (i, color) =>
      `<rect x="${xs[i] - width / 2 - 1.5}" y="${top - 2}" width="${width + 3}" height="${bottom - top + 4}" rx="1.5" stroke="${color}" fill="none"/>`;
    const bars = decs
      .map((d, i) => {
        let elapsed = 0;
        const stack = parts
          .map(([, key, color]) => {
            const val = d.timing?.[key];
            if (!(val > 0)) return "";
            elapsed += val;
            return `<rect x="${xs[i] - width / 2}" y="${y(elapsed)}" width="${width}" height="${bottom - y(val)}" fill="${color}"/>`;
          })
          .join("");
        const dot = d.acts.length
          ? `<circle cx="${xs[i]}" cy="${y(elapsed) - 6}" r="3" fill="var(--ink)"/>`
          : "";
        return `<g opacity="${i === selected ? 1 : 0.85}">${stack}${dot}</g>`;
      })
      .join("");
    svg.innerHTML =
      grid +
      bars +
      highlight(selected, "var(--ink)") +
      chartEndpoints(
        W,
        H,
        4,
        W - 4,
        "Cut " + count(decs[0].cut),
        "Cut " + count(decs.at(-1).cut),
      );
    chartCursor(stage, svg, tip, {
      label: "Compute duration by decision cut",
      xs,
      initial: selected,
      pick,
      cross: (i) => highlight(i, "var(--focus)"),
      info: (i) => {
        const [title, rows] = info(i);
        return [
          title,
          [
            ...parts.map(([label, key]) => [
              label,
              chartDur(decs[i].timing?.[key]),
            ]),
            ...rows,
          ],
        ];
      },
    });
  });
}
// Work in log space before converting to Number. Very small bounds and very
// large rational numerators both occur even when the displayed value is small.
function renderBracketGauge(d) {
  const bounds = [
    ["Same-law lower", d.sameLawLower, "gain"],
    ["Chosen lower", d.chosen?.lower, "focus"],
    ["Chosen upper", d.chosen?.upper, "prior"],
    ["Portfolio upper", d.portfolioUpper, "estimate"],
  ];
  const logInt = (n) => {
    const s = n.toString();
    return Math.log10(Number(s.slice(0, 15))) + Math.max(0, s.length - 15);
  };
  const logs = bounds.map(([, raw]) => {
    const pq = parseQ(raw);
    return pq && pq[0] > 0n ? logInt(pq[0]) - logInt(pq[1]) : null;
  });
  if (!bounds.some(([, raw]) => parseQ(raw))) return "";
  const measured = logs.filter(Number.isFinite);
  const min = Math.min(...measured),
    max = Math.max(...measured);
  const positions = logs.map((v) =>
    v == null ? null : min === max ? 50 : 4 + (92 * (v - min)) / (max - min),
  );
  const details = bounds.map(([label, raw]) => label + " " + qDec(raw, 6));
  const markers = bounds
    .map(([label, raw, color], i) =>
      positions[i] == null
        ? ""
        : `<i class="qd-bMark" style="left:${positions[i]}%;background:var(--${color})" title="${esc(label + " " + raw)}"></i>`,
    )
    .join("");
  const band =
    positions[1] != null && positions[2] > positions[1]
      ? `<span class="qd-bracketBand" style="left:${positions[1]}%;width:${positions[2] - positions[1]}%"></span>`
      : "";
  return `<div class="qd-bracketWrap">
    <div class="qd-bracketTop"><span>Credal bounds${measured.length ? " · positive values on log scale" : ""}</span><b>${d.precision ? "ε " + qDec(d.precision, 7) : ""}</b></div>
    ${markers ? `<div class="qd-bracketRail">${band}${markers}</div>` : ""}
    <div class="qd-bracketLeg">${bounds.map(([, raw, color], i) => `<span title="${esc(raw ?? "—")}"><i style="background:var(--${color})"></i>${details[i]}</span>`).join("")}</div>
  </div>`;
}

// Each row represents its share of the matching refusals. The other three
// totals are cut-wide and don't change with the refusal text filter.
function renderRefusalBreakdown(d, rowsAll) {
  const buckets = new Map([
    ["economic", { label: "Economic", color: "estimate", count: 0 }],
    ["input", { label: "Missing input", color: "alert", count: 0 }],
    ["block", { label: "Runtime", color: "loss", count: 0 }],
  ]);
  let total = 0;
  for (const r of rowsAll) {
    // Preserve classifications introduced by newer collectors verbatim.
    if (!buckets.has(r.bucket))
      buckets.set(r.bucket, { label: r.bucket, color: "muted", count: 0 });
    buckets.get(r.bucket).count += r.count;
    total += r.count;
  }
  const sentOk = d.sent.filter((x) => x.ok).length;
  const responses = d.sent.length;
  const ribbon = `<div class="qd-ribbon">
    <div class="qd-ribStep"><span>Refusals in view</span><b>${count(total)}</b><small>${count(rowsAll.length)} reasons</small></div>
    <div class="qd-ribStep"><span>Columns at cut</span><b class="estimate">${count(d.columnsTotal)}</b><small>${count(d.scopes)} scopes · ${si(d.credalRows)} credal</small></div>
    <div class="qd-ribStep"><span>Selected acts</span><b>${count(d.acts.length)}</b><small>${d.economics?.newReserveUsd ? qUsd(d.economics.newReserveUsd, 2) + " reserved" : "Reserve unavailable"}</small></div>
    <div class="qd-ribStep"><span>Dispatch replies</span><b class="${sentOk < responses ? "loss" : responses ? "gain" : ""}">${responses ? sentOk + " / " + responses : "—"}</b><small>${responses ? "Successful / total" : "No replies"}</small></div>
  </div>`;
  const breakdown = [...buckets.values()]
    .map(
      ({ label, color, count: n }) =>
        `<span><i style="color:var(--${color})"></i>${esc(label)} · ${count(n)}</span>`,
    )
    .join("");
  const ranked = [...rowsAll]
    .sort((a, b) => b.count - a.count)
    .map((r) => {
      const { label, color } = buckets.get(r.bucket);
      const share = total ? (100 * r.count) / total : 0;
      return `<button type="button" class="qd-reason" data-act="refusal:${r._idx}" style="--bucket:var(--${color})">
      <span class="qd-reasonGroup">${esc(label)}</span>
      <span class="qd-reasonText">${esc(r.reason)}</span>
      <span class="qd-track"><i style="width:${share}%"></i></span>
      <b>${count(r.count)}</b><span>${total ? esc(chartPct(share)) : "—"}</span>
    </button>`;
    })
    .join("");
  return (
    ribbon +
    `<div class="qd-treemap">${ranked ? `<div class="qd-chartKey">${breakdown}</div>${ranked}` : "<p>No matching refusals.</p>"}</div>`
  );
}

function renderPoolMatrixHtml(pools) {
  const cells = pools
    .map((p) => {
      const stCls =
        p.fundable && p.conserved ? "ok" : p.conserved ? "warn" : "crit";
      const val =
        shown.balances && p.funds != null
          ? p.asset === "USD"
            ? qUsd(p.funds, 2)
            : qDec(p.funds, 4)
          : p.account || "—";
      const status = !p.conserved
        ? "Not conserved"
        : p.fundable
          ? "Fundable"
          : "Blocked";
      return `<button type="button" class="qd-poolCell ${stCls}" data-act="ash-pool:${esc(p.id)}" title="${esc([p.origin, p.asset, p.conservation, status].join(" · "))}">
      <span class="top"><span>${esc(p.origin)}</span><b>${esc(p.asset)}</b></span>
      <strong>${esc(val)}</strong>
      <small>${status}</small>
    </button>`;
    })
    .join("");
  return `<div class="qd-poolMatrix">${cells || "<p>No pools in scope.</p>"}</div>`;
}

// Counts at different stages need not decrease. Show the actual denominators,
// scale to the largest count, and keep the text at a fixed readable size.
function renderSystemOneCensus(s1) {
  const c = s1.census || {};
  const steps = [
    ["Listings", c.listings],
    ["Readings", c.readings],
    ["Constructions", c.constructions],
    ["Determinations", c.determinations],
    ["Trials", c.trials],
    ["Explained", c.explained_constructions],
  ];
  const max = Math.max(
    1,
    ...steps.map(([, v]) => (Number.isFinite(v) ? v : 0)),
  );
  if (!steps.some(([, v]) => Number.isFinite(v)))
    return '<p class="qd-censusEmpty">No census for this cut.</p>';
  const rows = steps
    .map(([label, val]) => {
      const pct =
        c.listings > 0 && Number.isFinite(val)
          ? esc(chartPct((100 * val) / c.listings))
          : "—";
      const width = Number.isFinite(val) && val > 0 ? (100 * val) / max : 0;
      return `<div class="qd-censusRow"><span>${label}</span>
      <svg class="qd-funnelSvg" aria-hidden="true"><rect width="${width}%" height="100%" rx="2"/></svg>
      <b>${Number.isFinite(val) ? count(val) : "—"}</b><span>${pct}</span>
    </div>`;
    })
    .join("");
  return `<div class="qd-census"><div class="qd-censusHead">Count · % of listings</div>${rows}</div>`;
}
// A stable row for each feed prevents overlapping labels when the mix of
// sources changes. Narrow panels place the ring above the two banks of feeds.
function mountUniverseConstellation() {
  const stage = $("#qdConstellationStage"),
    svg = $("#qdConstellationSvg"),
    tip = $("#qdConstellationTip");
  if (!stage || !svg || !tip || !shown) return;
  const feeds = [...(shown.feeds || [])];
  if (!feeds.length) {
    return observeViz(stage, (width) => {
      svg.setAttribute("viewBox", `0 0 ${width} 90`);
      chartEmpty(svg, "No feeds in this observation");
    });
  }
  const rank = (f) =>
    f.acting ? 0 : f.authenticated ? 1 : f.role === "Observable" ? 3 : 2;
  feeds.sort((a, b) => rank(a) - rank(b) || a.origin.localeCompare(b.origin));
  const color = (f) =>
    f.pools && !f.fundablePools
      ? "var(--loss)"
      : f.lastWarning || f.fundablePools < f.pools
        ? "var(--alert)"
        : rank(f) <= 1
          ? "var(--gain)"
          : rank(f) === 2
            ? "var(--prior)"
            : "var(--estimate)";
  const total = shown.ring ? shown.pipeline?.ringNext : null;
  const rate = shown.ring?.eventsPerSec;
  const cols = Math.ceil(feeds.length / 2);
  const edges = [],
    nodes = [];
  svg.setAttribute("role", "group");
  svg.setAttribute(
    "aria-label",
    "Capture ring and " + count(feeds.length) + " feeds",
  );
  function draw(W) {
    const compact = W < 494;
    const gap = compact ? 42 : 32;
    const height = compact ? 90 + cols * gap : Math.max(246, cols * gap);
    const cx = W / 2,
      cy = compact ? 40 : height / 2;
    const w = Math.min(252, Math.floor(cx - (compact ? 12 : 88)));
    const offset = compact ? 3 : Math.max(4, cx - w - 240);
    const r = compact ? 32 : 53;
    const roleWidth = w > 208 ? 75 : 0;
    const cap = Math.max(2, Math.floor((w - 23 - roleWidth) / 6.7));
    const active = svg.contains(document.activeElement)
      ? document.activeElement.dataset.act
      : null;
    tip.classList.remove("show");
    edges.length = 0;
    nodes.length = 0;
    feeds.forEach((f, i) => {
      const left = i < cols;
      const idx = left ? i : i - cols;
      const x = left ? offset : W - offset - w;
      const y =
        (compact
          ? 90
          : (height - (left ? cols : feeds.length - cols) * gap) / 2) +
        (idx + 0.5) * gap;
      const h = gap - 5;
      const node = left ? x + w : x;
      const bend = compact ? cx + (left ? -5 : 5) : (node + cx) / 2;
      const selected = qd.venue === f.origin;
      const col = color(f);
      const label = f.origin.toUpperCase();
      const short = label.length <= cap ? label : label.slice(0, cap - 1) + "…";
      const fullLabel = [
        label,
        f.role,
        f.acting ? "Acting" : f.authenticated ? "Signed" : "Public",
        f.lastWarning,
        f.pools ? f.fundablePools + " of " + f.pools + " pools fundable" : "",
      ]
        .filter(Boolean)
        .join(" · ");
      edges.push(
        `<path class="qd-cEdge" data-i="${i}" d="M${cx} ${cy} C${bend} ${cy},${bend} ${y},${node} ${y}" fill="none" stroke="${col}" stroke-width="${selected ? 2 : 1.25}" stroke-dasharray="${f.authenticated ? "none" : "4 3"}" opacity="${selected ? 1 : 0.48}"/>`,
      );
      nodes.push(`<g class="qd-cNode" role="button" tabindex="0" data-act="feed:${esc(f.origin)}" data-i="${i}" aria-label="${esc(fullLabel)}">
        <rect x="${x}" y="${y - h / 2}" width="${w}" height="${h}" rx="5" fill="${selected ? "var(--soft-focus)" : "var(--base)"}" stroke="${selected ? col : "var(--line)"}"/>
        <text x="${x + 11}" y="${y + 4}" fill="var(--ink)">${esc(short)}</text>
        ${roleWidth ? `<text x="${x + w - 11}" y="${y + 4}" text-anchor="end" fill="var(--muted)" font-size="10.5">${esc(f.role)}</text>` : ""}
        <circle cx="${node}" cy="${y}" r="7" fill="${col}" opacity=".22"/>
        <circle cx="${node}" cy="${y}" r="4.5" fill="${col}" stroke="var(--base)" stroke-width="1.5"/>
      </g>`);
    });
    const rateLabel = rate == null ? "—" : chartFmt(rate) + "/s";
    svg.setAttribute("viewBox", `0 0 ${W} ${height}`);
    svg.innerHTML =
      edges.join("") +
      `
      <g class="qd-cHub" data-act="stage:capture" role="button" tabindex="0" aria-label="Capture ring · next ${total == null ? "—" : count(total)} · ${rateLabel}">
        <circle cx="${cx}" cy="${cy}" r="${r + 6}" fill="none" stroke="var(--focus)" stroke-dasharray="3 4" opacity=".55"/>
        <circle cx="${cx}" cy="${cy}" r="${r}" fill="var(--surface)" stroke="var(--focus)" stroke-width="1.5"/>
        <text x="${cx}" y="${cy - (compact ? 10 : 15)}" text-anchor="middle" font-size="10">${compact ? "RING" : "CAPTURE RING"}</text>
        <text x="${cx}" y="${cy + 5}" text-anchor="middle" fill="var(--ink)" font-size="${compact ? 12 : 16}" font-weight="600">${chartFmt(total)}</text>
        <text x="${cx}" y="${cy + (compact ? 18 : 22)}" text-anchor="middle" fill="var(--gain)" font-size="10">${rateLabel}</text>
      </g>` +
      nodes.join("");
    if (active)
      [...svg.querySelectorAll("[data-act]")]
        .find((el) => el.dataset.act === active)
        ?.focus({ preventScroll: true });
  }
  function reset() {
    tip.classList.remove("show");
    svg.querySelectorAll(".qd-cEdge").forEach((el) => (el.style.opacity = ""));
  }
  function highlight(e) {
    const node = e.target.closest(".qd-cNode");
    if (!node) return reset();
    const f = feeds[node.dataset.i];
    const rows = [
      ["Access", f.acting ? "Acting" : f.authenticated ? "Signed" : "Public"],
    ];
    if (f.pools)
      rows.push(["Fundable pools", f.fundablePools + " / " + f.pools]);
    if (f.refusals) rows.push(["Refusals", count(f.refusals)]);
    if (f.deferredPins) rows.push(["Deferred pins", count(f.deferredPins)]);
    if (f.lastWarning)
      rows.push(["Warning", String(f.lastWarning).slice(0, 66)]);
    svg
      .querySelectorAll(".qd-cEdge")
      .forEach(
        (el) =>
          (el.style.opacity = el.dataset.i === node.dataset.i ? "1" : ".14"),
      );
    const rect = node.getBoundingClientRect(),
      stageRect = stage.getBoundingClientRect();
    const x = rect.left - stageRect.left + rect.width / 2;
    showChartTip(tip, x, f.origin.toUpperCase() + " · " + f.role, rows);
    const y = rect.top - stageRect.top;
    tip.style.top =
      Math.max(
        0,
        y + rect.height + tip.offsetHeight + 6 <= stageRect.height
          ? y + rect.height + 6
          : y - tip.offsetHeight - 6,
      ) + "px";
  }
  svg.onpointerover = highlight;
  svg.onpointerleave = reset;
  svg.addEventListener("focusin", highlight);
  svg.addEventListener("focusout", reset);
  svg.onkeydown = (e) => {
    if ((e.key === "Enter" || e.key === " ") && e.target.dataset.act)
      act(e.target.dataset.act, e.target);
    else if (e.key === "Escape" && tip.classList.contains("show")) reset();
    else return;
    e.preventDefault();
    e.stopPropagation();
  };
  observeViz(stage, draw);
}

function renderProcessChartHtml(units) {
  const active = (units || [])
    .filter((u) => u.rssBytes != null || u.pcpu != null)
    .sort((a, b) => (b.rssBytes || 0) - (a.rssBytes || 0));
  if (!active.length) return "<p>No process metrics in this observation.</p>";
  const maxRss = Math.max(1, ...active.map((u) => u.rssBytes || 0));
  const maxCpu = Math.max(100, ...active.map((u) => u.pcpu || 0));
  return `<div class="qd-procChart">${active
    .map((u) => {
      const rssPct = (100 * (u.rssBytes || 0)) / maxRss;
      const cpuPct = (100 * (u.pcpu || 0)) / maxCpu;
      const cpu = u.pcpu != null ? chartPct(u.pcpu) : "—";
      return `<button type="button" class="qd-procRow" data-act="unit:${esc(u.id)}" aria-label="${esc(u.id)} · RSS ${bytesFmt(u.rssBytes)} · CPU ${esc(cpu)}">
      <span class="name">${esc(u.short)}</span>
      <span class="bars">
        <span class="pairBar"><span class="qd-track"><i class="qd-fill est" style="width:${rssPct}%"></i></span><span>${bytesFmt(u.rssBytes)}</span></span>
        <span class="pairBar"><span class="qd-track"><i class="qd-fill gain" style="width:${cpuPct}%"></i></span><span>${esc(cpu)}</span></span>
      </span>
    </button>`;
    })
    .join("")}</div>`;
}
