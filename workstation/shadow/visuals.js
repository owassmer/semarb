// SemArb Quant Desk Interactive Visualization Engine (Pure SVG, 1:1 pixel ResizeObserver).
// Zero external dependencies, zero fake data — every pixel derives from live probe-2 telemetry.

const _vizObservers = new Map();

function observeViz(id, el, drawFn) {
  if (_vizObservers.has(id)) {
    _vizObservers.get(id).disconnect();
    _vizObservers.delete(id);
  }
  if (!el) return;
  drawFn();
  const ro = new ResizeObserver(() => {
    if (el.isConnected && el.clientWidth > 40) drawFn();
  });
  ro.observe(el);
  _vizObservers.set(id, ro);
}

// 1. OVERVIEW: Multi-Series Live Pipeline Dynamics Chart (Fold Lag / Tape Velocity / Ring Pulse)
function mountOverviewDynamicsChart() {
  const stage = $("#qdPulseStage");
  const svg = $("#qdPulseSvg");
  const tip = $("#qdPulseTip");
  if (!stage || !svg || !tip || !shown) return;

  const tel = shown.telemetry || {};
  const mode = qd.pulseMode || "catalog";

  const draw = () => {
    const W = Math.max(260, Math.round(stage.clientWidth));
    const H = Math.max(175, Math.round(stage.clientHeight));
    const padL = mode === "tape" ? 68 : 56,
      padR = 16,
      padT = 18,
      padB = 26;

    let series = [];
    let y1Label = "",
      y2Label = "",
      c1 = "var(--alert)",
      c2 = "var(--estimate)",
      fmt1 = (v) => dur(v),
      fmt2 = (v) => (v != null ? si(v) + "/s" : "—");

    if (mode === "catalog") {
      series = (tel.catalogHistory || []).map((p) => ({
        at: p.at,
        v1: p.lagSec || 0,
        v2: p.rate || 0,
        extra: `Receipt ${si(p.receipt)}`,
      }));
      y1Label = "Fold lag";
      y2Label = "Fold rate";
      c1 = "var(--alert)";
      c2 = "var(--estimate)";
      fmt1 = (v) => dur(v);
      fmt2 = (v) => (v ? si(v) + " ev/s" : "—");
    } else if (mode === "tape") {
      series = (tel.tapeHistory || []).map((p) => ({
        at: p.at,
        v1: p.mbMin || 0,
        v2: p.cumMb || 0,
        extra: `Segment #${p.seg}`,
      }));
      y1Label = "Write rate";
      y2Label = "Tape size";
      c1 = "var(--gain)";
      c2 = "var(--prior)";
      fmt1 = (v) => v.toFixed(1) + " MiB/m";
      fmt2 = (v) => (v >= 1024 ? (v / 1024).toFixed(2) + " GiB" : v.toFixed(0) + " MiB");
    } else {
      series = (tel.ringHistory || []).map((p) => ({
        at: p.at,
        v1: p.evSec || 0,
        v2: p.cpuPct || 0,
        extra: `Seq ${si(p.next)}`,
      }));
      y1Label = "Events/sec";
      y2Label = "Host CPU";
      c1 = "var(--gain)";
      c2 = "var(--prior)";
      fmt1 = (v) => si(v) + "/s";
      fmt2 = (v) => (v != null ? v.toFixed(1) + "%" : "—");
    }

    svg.setAttribute("viewBox", `0 0 ${W} ${H}`);
    if (!series.length) {
      svg.innerHTML = `<text x="${W / 2}" y="${H / 2}" text-anchor="middle" fill="var(--dim)">Collecting live telemetry samples…</text>`;
      return;
    }

    const max1 = Math.max(1, ...series.map((x) => x.v1 || 0));
    const max2 = Math.max(1, ...series.map((x) => x.v2 || 0));
    const dx = (i) =>
      series.length === 1 ? W - padR - 14 : padL + (i * (W - padL - padR)) / (series.length - 1);
    const dy1 = (v) => padT + ((H - padT - padB) * (max1 - (v || 0))) / max1;
    const dy2 = (v) => padT + ((H - padT - padB) * (max2 - (v || 0))) / max2;

    const p1 = series.map((x, i) => `${i ? "L" : "M"}${dx(i).toFixed(1)} ${dy1(x.v1).toFixed(1)}`).join(" ");
    const area1 = `${p1} L${dx(series.length - 1).toFixed(1)} ${(H - padB).toFixed(1)} L${dx(0).toFixed(1)} ${(H - padB).toFixed(1)} Z`;
    const p2 = series.map((x, i) => `${i ? "L" : "M"}${dx(i).toFixed(1)} ${dy2(x.v2).toFixed(1)}`).join(" ");
    const last = series[series.length - 1];
    const lx = dx(series.length - 1).toFixed(1);
    const ly = dy1(last.v1).toFixed(1);

    // Tape velocity renders sleek vertical bars + cumulative area line
    const primaryMark =
      mode === "tape"
        ? series
            .map((x, i) => {
              const bw = Math.max(3, Math.min(12, (W - padL - padR) / series.length - 2));
              const bx = dx(i) - bw / 2;
              const by = dy1(x.v1);
              const bh = Math.max(1, H - padB - by);
              return `<rect x="${bx.toFixed(1)}" y="${by.toFixed(1)}" width="${bw.toFixed(1)}" height="${bh.toFixed(1)}" rx="1.5" fill="${c1}" opacity="0.72"/>`;
            })
            .join("") + `<path d="${p2}" fill="none" stroke="${c2}" stroke-width="2" stroke-linejoin="round"/>`
        : `<defs><linearGradient id="qdPulseGrad" x1="0" y1="0" x2="0" y2="1"><stop offset="0%" stop-color="${c1}" stop-opacity="0.26"/><stop offset="100%" stop-color="${c1}" stop-opacity="0.01"/></linearGradient></defs>
           <path d="${area1}" fill="url(#qdPulseGrad)"/>
           <path d="${p2}" fill="none" stroke="${c2}" stroke-width="1.5" stroke-dasharray="4 3.5" opacity="0.82"/>
           <path d="${p1}" fill="none" stroke="${c1}" stroke-width="2.2" stroke-linejoin="round"/>
           <circle cx="${lx}" cy="${ly}" r="7" fill="${c1}" opacity="0.22"/>
           <circle cx="${lx}" cy="${ly}" r="3.5" fill="${c1}" stroke="var(--base)" stroke-width="1.5"/>`;

    svg.innerHTML = `<path d="M${padL} ${padT}H${W - padR}M${padL} ${((padT + H - padB) / 2).toFixed(1)}H${W - padR}M${padL} ${H - padB}H${W - padR}" stroke="var(--line)" stroke-dasharray="3 4"/>
      <text x="${padL - 8}" y="${padT + 4}" text-anchor="end">${esc(fmt1(max1))}</text>
      <text x="${padL - 8}" y="${((padT + H - padB) / 2 + 4).toFixed(1)}" text-anchor="end">${esc(fmt1(max1 / 2))}</text>
      <text x="${padL - 8}" y="${H - padB + 4}" text-anchor="end">0</text>
      ${primaryMark}
      <g id="qdPulseCross"></g>
      <text x="${padL}" y="${H - 6}">${time(series[0].at)} UTC</text>
      <text x="${W - padR}" y="${H - 6}" text-anchor="end">${time(last.at)} UTC</text>`;

    let prevIdx = -1;
    stage.onpointermove = (e) => {
      const rect = stage.getBoundingClientRect();
      const relX = e.clientX - rect.left;
      const idx =
        series.length === 1
          ? 0
          : Math.max(0, Math.min(series.length - 1, Math.round(((relX - padL) * (series.length - 1)) / Math.max(1, W - padL - padR))));
      if (idx === prevIdx) return;
      prevIdx = idx;
      const pt = series[idx];
      const x = dx(idx);
      const y = dy1(pt.v1);
      const cross = $("#qdPulseCross");
      if (cross) {
        cross.innerHTML = `<line x1="${x.toFixed(1)}" y1="${padT}" x2="${x.toFixed(1)}" y2="${H - padB}" stroke="var(--focus)" stroke-dasharray="3 3" opacity="0.8"/><circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="4.5" fill="var(--focus)" stroke="var(--base)" stroke-width="1.5"/>`;
      }
      tip.innerHTML = `<strong>${time(pt.at)} UTC · ${esc(pt.extra)}</strong>
        <div class="trow"><span>${y1Label}</span><b>${esc(fmt1(pt.v1))}</b></div>
        <div class="trow"><span>${y2Label}</span><b>${esc(fmt2(pt.v2))}</b></div>`;
      const pct = (x / W) * 100;
      tip.style.left = pct > 58 ? "auto" : `calc(${pct.toFixed(1)}% + 14px)`;
      tip.style.right = pct > 58 ? `calc(${(100 - pct).toFixed(1)}% + 14px)` : "auto";
      tip.classList.add("show");
    };
    stage.onpointerleave = () => {
      prevIdx = -1;
      const cross = $("#qdPulseCross");
      if (cross) cross.innerHTML = "";
      tip.classList.remove("show");
    };
  };

  observeViz("overview-pulse", stage, draw);
}

// 2. INTERACTIVE BANKROLL & CONSERVATION DONUT RING (Overview & Capital)
function buildBankrollDonutHtml(idPrefix = "ov") {
  const s = shown;
  const pools = s.pools || [];
  const palette = ["var(--gain)", "var(--estimate)", "var(--prior)", "var(--alert)", "var(--focus)"];

  let slices = [];
  let centerBig = "";
  let centerSub = "";

  if (s.balances && s.bankroll?.usdFundable) {
    const byVenue = new Map();
    for (const p of pools) {
      if (p.asset !== "USD" || !p.fundable || p.funds == null) continue;
      byVenue.set(p.origin, (byVenue.get(p.origin) || 0) + qToNum(p.funds));
    }
    const entries = [...byVenue.entries()].sort((a, b) => b[1] - a[1]);
    const total = Math.max(0.0001, entries.reduce((a, b) => a + b[1], 0));
    slices = entries.map(([orig, val], i) => ({
      key: orig,
      label: orig.toUpperCase(),
      value: val,
      share: (100 * val) / total,
      display: "$" + val.toFixed(2),
      color: palette[i % palette.length],
    }));
    centerBig = qUsd(s.bankroll.usdFundable, 4);
    centerSub = `${slices.length} USD venues`;
  } else {
    const byVenue = new Map();
    for (const p of pools) {
      const cur = byVenue.get(p.origin) || { ok: 0, total: 0 };
      cur.total++;
      if (p.fundable) cur.ok++;
      byVenue.set(p.origin, cur);
    }
    const entries = [...byVenue.entries()].sort((a, b) => b[1].total - a[1].total);
    const total = Math.max(1, entries.reduce((a, b) => a + b[1].total, 0));
    slices = entries.map(([orig, st], i) => ({
      key: orig,
      label: orig.toUpperCase(),
      value: st.total,
      share: (100 * st.total) / total,
      display: `${st.ok}/${st.total} OK`,
      color: st.ok === 0 ? "var(--loss)" : st.ok < st.total ? "var(--alert)" : palette[i % palette.length],
    }));
    centerBig = `${s.bankroll?.poolsFundable ?? 0}/${s.bankroll?.poolsTotal ?? 0}`;
    centerSub = "Pools fundable";
  }

  const R = 64,
    C = 2 * Math.PI * R;
  let offset = 0;
  const gap = slices.length > 1 ? 4 : 0;
  const arcs = slices
    .map((sl, i) => {
      const len = Math.max(2, (C * sl.share) / 100 - gap);
      const dashOffset = -offset;
      offset += (C * sl.share) / 100;
      const active = qd.venue === sl.key;
      return `<circle class="qd-donutArc ${active ? "active" : ""}" data-act="qd-venue:${esc(sl.key)}" data-donut="${idPrefix}" data-idx="${i}" data-big="${esc(sl.display)}" data-sub="${esc(`${sl.label} · ${sl.share.toFixed(1)}%`)}" cx="84" cy="84" r="${R}" fill="none" stroke="${sl.color}" stroke-width="${active ? 17 : 13}" stroke-dasharray="${len.toFixed(2)} ${(C - len).toFixed(2)}" stroke-dashoffset="${dashOffset.toFixed(2)}" transform="rotate(-90 84 84)"/>`;
    })
    .join("");

  const legend = slices
    .map(
      (sl, i) => `<button type="button" class="qd-donutLeg ${qd.venue === sl.key ? "active" : ""}" data-act="qd-venue:${esc(sl.key)}" data-donut="${idPrefix}" data-idx="${i}" data-big="${esc(sl.display)}" data-sub="${esc(`${sl.label} · ${sl.share.toFixed(1)}%`)}">
        <i style="background:${sl.color}"></i>
        <span class="name">${esc(sl.label)}</span>
        <span class="pct">${sl.share.toFixed(1)}%</span>
        <b>${esc(sl.display)}</b>
      </button>`,
    )
    .join("");

  return `<div class="qd-donutWrap" data-donut-box="${idPrefix}" data-default-big="${esc(centerBig)}" data-default-sub="${esc(centerSub)}">
    <svg class="qd-donutSvg" viewBox="0 0 168 168" role="img" aria-label="Venue bankroll distribution">
      <circle cx="84" cy="84" r="${R}" fill="none" stroke="var(--line)" stroke-width="13"/>
      ${arcs}
      <text class="qd-donutBig" x="84" y="81" text-anchor="middle">${esc(centerBig)}</text>
      <text class="qd-donutSub" x="84" y="99" text-anchor="middle">${esc(centerSub)}</text>
    </svg>
    <div class="qd-donutLegend">${legend || '<span style="color:var(--dim)">No pools</span>'}</div>
  </div>`;
}

// 3. DECISIONS: 3-Mode Interactive Analytics (Compute River / Columns & Scopes / Scaling Scatter)
function mountDecisionVisuals() {
  const stage = $("#qdDecChartStage");
  const svg = $("#qdDecChartSvg");
  const tip = $("#qdDecTip");
  const decs = shown?.decisions || [];
  if (!stage || !svg || !tip || !decs.length) return;

  const draw = () => {
    const W = Math.max(260, Math.round(stage.clientWidth));
    const H = Math.max(185, Math.round(stage.clientHeight));
    const padL = 48,
      padR = 16,
      padT = 16,
      padB = 26;
    const dIdx = activeDecisionIndex();
    svg.setAttribute("viewBox", `0 0 ${W} ${H}`);

    if (qd.decMetric === "river") {
      // Stacked stage-latency bar chart per decision cut
      const maxT = Math.max(0.5, ...decs.map((x) => x.timing?.total || 0));
      const slot = (W - padL - padR) / Math.max(1, decs.length);
      const bw = Math.max(3, Math.min(14, slot * 0.72));
      const dx = (i) => padL + slot * (i + 0.5);
      const dy = (v) => padT + ((H - padT - padB) * (maxT - v)) / maxT;
      const hScale = (v) => ((H - padT - padB) * v) / maxT;

      const stageSpec = [
        ["books", "var(--estimate)"],
        ["scopes", "var(--focus)"],
        ["inventory", "var(--gain)"],
        ["credal", "var(--prior)"],
        ["searches", "var(--loss)"],
      ];

      const bars = decs
        .map((x, i) => {
          const t = x.timing || {};
          const cx = dx(i);
          let yCur = H - padB;
          const segs = stageSpec
            .map(([k, col]) => {
              const val = Number(t[k] || 0);
              const bh = hScale(val);
              if (bh < 0.5) return "";
              yCur -= bh;
              return `<rect x="${(cx - bw / 2).toFixed(1)}" y="${yCur.toFixed(1)}" width="${bw.toFixed(1)}" height="${bh.toFixed(1)}" fill="${col}" opacity="${i === dIdx ? 1 : 0.82}"/>`;
            })
            .join("");
          const selMark =
            i === dIdx
              ? `<rect x="${(cx - bw / 2 - 1.5).toFixed(1)}" y="${padT}" width="${(bw + 3).toFixed(1)}" height="${H - padT - padB}" fill="none" stroke="var(--focus)" stroke-width="1" opacity="0.65"/>`
              : "";
          const actDot =
            (x.acts || []).length > 0
              ? `<circle cx="${cx.toFixed(1)}" cy="${Math.max(padT + 3, dy(t.total || 0) - 5).toFixed(1)}" r="3" fill="var(--gain)"/>`
              : "";
          return `<g data-act="pick-dec:${i}" style="cursor:pointer">${selMark}${segs}${actDot}</g>`;
        })
        .join("");

      svg.innerHTML = `<path d="M${padL} ${padT}H${W - padR}M${padL} ${((padT + H - padB) / 2).toFixed(1)}H${W - padR}M${padL} ${H - padB}H${W - padR}" stroke="var(--line)" stroke-dasharray="3 4"/>
        <text x="${padL - 8}" y="${padT + 4}" text-anchor="end">${dur(maxT)}</text>
        <text x="${padL - 8}" y="${((padT + H - padB) / 2 + 4).toFixed(1)}" text-anchor="end">${dur(maxT / 2)}</text>
        <text x="${padL - 8}" y="${H - padB + 4}" text-anchor="end">0s</text>
        ${bars}
        <g id="qdCrosshair"></g>
        <text x="${padL}" y="${H - 6}">${time(decs[0].at)} UTC</text>
        <text x="${W - padR}" y="${H - 6}" text-anchor="end">${time(decs[decs.length - 1].at)} UTC</text>`;

      let lastIdx = -1;
      stage.onpointermove = (e) => {
        const rect = stage.getBoundingClientRect();
        const relX = e.clientX - rect.left;
        const idx = Math.max(0, Math.min(decs.length - 1, Math.floor((relX - padL) / Math.max(1, slot))));
        if (idx === lastIdx) return;
        lastIdx = idx;
        const item = decs[idx];
        const t = item.timing || {};
        const x = dx(idx);
        const cross = $("#qdCrosshair");
        if (cross)
          cross.innerHTML = `<line x1="${x.toFixed(1)}" y1="${padT}" x2="${x.toFixed(1)}" y2="${H - padB}" stroke="var(--focus)" stroke-dasharray="3 3" opacity="0.7"/>`;
        tip.innerHTML = `<strong>Cut ${count(item.cut)} · ${dur(t.total)}</strong>
          <div class="trow"><span style="color:var(--loss)">Searches</span><b>${dur(t.searches)}</b></div>
          <div class="trow"><span style="color:var(--prior)">Credal K</span><b>${dur(t.credal)}</b></div>
          <div class="trow"><span style="color:var(--focus)">Scopes</span><b>${dur(t.scopes)}</b></div>
          <div class="trow"><span style="color:var(--estimate)">Books / Inv</span><b>${dur((t.books || 0) + (t.inventory || 0))}</b></div>
          <div class="trow"><span>Cols / Acts</span><b>${si(item.columnsTotal)} / ${item.acts.length}</b></div>`;
        const pct = (x / W) * 100;
        tip.style.left = pct > 58 ? "auto" : `calc(${pct.toFixed(1)}% + 14px)`;
        tip.style.right = pct > 58 ? `calc(${(100 - pct).toFixed(1)}% + 14px)` : "auto";
        tip.classList.add("show");
      };
      stage.onpointerleave = () => {
        lastIdx = -1;
        const cross = $("#qdCrosshair");
        if (cross) cross.innerHTML = "";
        tip.classList.remove("show");
      };
      stage.onclick = (e) => {
        if (e.target.closest("[data-act]")) return;
        if (lastIdx >= 0) act("pick-dec:" + lastIdx);
      };
      return;
    }

    if (qd.decMetric === "scatter") {
      // Log-Columns vs Compute-Latency Bubble Scatter Plot (size = scopes, color = acts/tier)
      const logX = (c) => Math.log10(Math.max(1, (c || 0) + 1));
      const maxLX = Math.max(2, ...decs.map((x) => logX(x.columnsTotal)));
      const maxY = Math.max(0.5, ...decs.map((x) => x.timing?.total || 0));
      const maxS = Math.max(1, ...decs.map((x) => x.scopes || 0));
      const sx = (c) => padL + ((W - padL - padR) * logX(c)) / maxLX;
      const sy = (t) => padT + ((H - padT - padB) * (maxY - (t || 0))) / maxY;

      const bubbles = decs
        .map((x, i) => {
          const cx = sx(x.columnsTotal);
          const cy = sy(x.timing?.total || 0);
          const r = 3.5 + 8 * Math.sqrt((x.scopes || 0) / maxS);
          const hasActs = (x.acts || []).length > 0;
          const col = i === dIdx ? "var(--focus)" : hasActs ? "var(--gain)" : "var(--estimate)";
          return `<circle class="qd-bubble" data-act="pick-dec:${i}" data-bidx="${i}" cx="${cx.toFixed(1)}" cy="${cy.toFixed(1)}" r="${r.toFixed(1)}" fill="${col}" fill-opacity="${i === dIdx ? 0.55 : 0.28}" stroke="${col}" stroke-width="${i === dIdx ? 2 : 1.2}" style="cursor:pointer"/>`;
        })
        .join("");

      svg.innerHTML = `<path d="M${padL} ${padT}H${W - padR}M${padL} ${((padT + H - padB) / 2).toFixed(1)}H${W - padR}M${padL} ${H - padB}H${W - padR}" stroke="var(--line)" stroke-dasharray="3 4"/>
        <text x="${padL - 8}" y="${padT + 4}" text-anchor="end">${dur(maxY)}</text>
        <text x="${padL - 8}" y="${H - padB + 4}" text-anchor="end">0s</text>
        ${bubbles}
        <text x="${padL}" y="${H - 6}">1 col (log scale)</text>
        <text x="${W - padR}" y="${H - 6}" text-anchor="end">${si(Math.round(10 ** maxLX))} cols · size = scopes</text>`;

      stage.onpointermove = (e) => {
        const b = e.target.closest(".qd-bubble");
        if (!b) {
          tip.classList.remove("show");
          return;
        }
        const item = decs[Number(b.dataset.bidx)];
        const rect = stage.getBoundingClientRect();
        const relX = e.clientX - rect.left;
        tip.innerHTML = `<strong>Cut ${count(item.cut)} · ${esc(item.tier || "hold")}</strong>
          <div class="trow"><span>Columns</span><b>${count(item.columnsTotal)}</b></div>
          <div class="trow"><span>Scopes</span><b>${count(item.scopes)}</b></div>
          <div class="trow"><span>Compute</span><b>${dur(item.timing.total)}</b></div>
          <div class="trow"><span>Acts / Sent</span><b>${item.acts.length} / ${item.sent.length}</b></div>`;
        const pct = (relX / Math.max(1, rect.width)) * 100;
        tip.style.left = pct > 58 ? "auto" : `calc(${pct.toFixed(1)}% + 14px)`;
        tip.style.right = pct > 58 ? `calc(${(100 - pct).toFixed(1)}% + 14px)` : "auto";
        tip.classList.add("show");
      };
      stage.onpointerleave = () => tip.classList.remove("show");
      stage.onclick = null;
      return;
    }

    // Default: Columns & Scopes Dual-Axis Timeline with Acts diamonds
    const max1 = Math.max(1, ...decs.map((x) => x.columnsTotal || 0));
    const max2 = Math.max(1, ...decs.map((x) => x.scopes || 0));
    const dx = (i) =>
      decs.length === 1 ? W - padR - 12 : padL + (i * (W - padL - padR)) / (decs.length - 1);
    const dy1 = (v) => padT + ((H - padT - padB) * (max1 - v)) / max1;
    const dy2 = (v) => padT + ((H - padT - padB) * (max2 - v)) / max2;

    const path1 = decs.map((x, i) => `${i ? "L" : "M"}${dx(i).toFixed(1)} ${dy1(x.columnsTotal || 0).toFixed(1)}`).join(" ");
    const area1 = `${path1} L${dx(decs.length - 1).toFixed(1)} ${(H - padB).toFixed(1)} L${dx(0).toFixed(1)} ${(H - padB).toFixed(1)} Z`;
    const path2 = decs.map((x, i) => `${i ? "L" : "M"}${dx(i).toFixed(1)} ${dy2(x.scopes || 0).toFixed(1)}`).join(" ");
    const selX = dx(dIdx).toFixed(1);
    const markers = decs
      .map((x, i) => {
        const cx = dx(i);
        const cy = dy1(x.columnsTotal || 0);
        const hasActs = (x.acts || []).length > 0;
        if (hasActs) {
          return `<rect data-act="pick-dec:${i}" x="${(cx - 4).toFixed(1)}" y="${(cy - 4).toFixed(1)}" width="8" height="8" fill="var(--gain)" stroke="var(--base)" stroke-width="1.2" transform="rotate(45 ${cx.toFixed(1)} ${cy.toFixed(1)})" style="cursor:pointer"/>`;
        }
        return `<circle data-act="pick-dec:${i}" cx="${cx.toFixed(1)}" cy="${cy.toFixed(1)}" r="${i === dIdx ? 4.5 : 2}" fill="${i === dIdx ? "var(--focus)" : "var(--estimate)"}" style="cursor:pointer"/>`;
      })
      .join("");

    svg.innerHTML = `<defs><linearGradient id="qdArea" x1="0" y1="0" x2="0" y2="1"><stop offset="0%" stop-color="var(--estimate)" stop-opacity="0.22"/><stop offset="100%" stop-color="var(--estimate)" stop-opacity="0"/></linearGradient></defs>
      <path d="M${padL} ${padT}H${W - padR}M${padL} ${((padT + H - padB) / 2).toFixed(1)}H${W - padR}M${padL} ${H - padB}H${W - padR}" stroke="var(--line)" stroke-dasharray="3 4"/>
      <line x1="${selX}" y1="${padT}" x2="${selX}" y2="${H - padB}" stroke="var(--focus)" stroke-dasharray="2 3" opacity="0.35"/>
      <text x="${padL - 8}" y="${padT + 4}" text-anchor="end">${si(max1)}</text>
      <text x="${padL - 8}" y="${((padT + H - padB) / 2 + 4).toFixed(1)}" text-anchor="end">${si(max1 / 2)}</text>
      <text x="${padL - 8}" y="${H - padB + 4}" text-anchor="end">0</text>
      <path d="${area1}" fill="url(#qdArea)"/>
      <path d="${path2}" fill="none" stroke="var(--prior)" stroke-width="1.5" stroke-dasharray="4 3.5" opacity="0.85"/>
      <path d="${path1}" fill="none" stroke="var(--estimate)" stroke-width="2" stroke-linejoin="round"/>
      ${markers}
      <g id="qdCrosshair"></g>
      <text x="${padL}" y="${H - 6}">${time(decs[0].at)} UTC</text>
      <text x="${W - padR}" y="${H - 6}" text-anchor="end">${time(decs[decs.length - 1].at)} UTC · ◆ = acts</text>`;

    let lastIdx = -1;
    stage.onpointermove = (e) => {
      const rect = stage.getBoundingClientRect();
      const relX = e.clientX - rect.left;
      const idx =
        decs.length === 1
          ? 0
          : Math.max(0, Math.min(decs.length - 1, Math.round(((relX - padL) * (decs.length - 1)) / Math.max(1, W - padL - padR))));
      if (idx === lastIdx) return;
      lastIdx = idx;
      const item = decs[idx];
      const x = dx(idx);
      const y = dy1(item.columnsTotal || 0);
      const cross = $("#qdCrosshair");
      if (cross)
        cross.innerHTML = `<line x1="${x.toFixed(1)}" y1="${padT}" x2="${x.toFixed(1)}" y2="${H - padB}" stroke="var(--focus)" stroke-dasharray="3 3" opacity="0.8"/><circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="4.5" fill="var(--focus)" stroke="var(--base)" stroke-width="1.5"/>`;
      tip.innerHTML = `<strong>Cut ${count(item.cut)} · ${time(item.at)} UTC</strong>
        <div class="trow"><span>Columns</span><b>${count(item.columnsTotal)}</b></div>
        <div class="trow"><span>Scopes</span><b>${count(item.scopes)}</b></div>
        <div class="trow"><span>Acts / Sent</span><b>${item.acts.length} / ${item.sent.length}</b></div>
        <div class="trow"><span>Compute</span><b>${dur(item.timing.total)}</b></div>`;
      const pct = (x / W) * 100;
      tip.style.left = pct > 58 ? "auto" : `calc(${pct.toFixed(1)}% + 14px)`;
      tip.style.right = pct > 58 ? `calc(${(100 - pct).toFixed(1)}% + 14px)` : "auto";
      tip.classList.add("show");
    };
    stage.onpointerleave = () => {
      lastIdx = -1;
      const cross = $("#qdCrosshair");
      if (cross) cross.innerHTML = "";
      tip.classList.remove("show");
    };
    stage.onclick = (e) => {
      if (e.target.closest("[data-act]")) return;
      if (lastIdx >= 0) act("pick-dec:" + lastIdx);
    };
  };

  observeViz("decision-main", stage, draw);
}

// 4. EXACT-CORE CREDAL BRACKET RULER (Log-scale [Same-Law L, Chosen L, Chosen U, Portfolio U])
function renderBracketGauge(d) {
  const sL = qToNum(d.sameLawLower);
  const cL = qToNum(d.chosen?.lower);
  const cU = qToNum(d.chosen?.upper);
  const pU = qToNum(d.portfolioUpper);
  const vals = [sL, cL, cU, pU].filter((v) => v > 0);
  if (!vals.length) return "";
  const minLog = Math.log10(Math.min(...vals) * 0.5);
  const maxLog = Math.log10(Math.max(...vals) * 2);
  const span = Math.max(1, maxLog - minLog);
  const pos = (v) => (v > 0 ? Math.max(2, Math.min(98, (100 * (Math.log10(v) - minLog)) / span)) : 0);

  const pSL = pos(sL),
    pCL = pos(cL),
    pCU = pos(cU),
    pPU = pos(pU);

  return `<div class="qd-bracketWrap">
    <div class="qd-bracketTop"><span>Exact Core Credal Bracket (log scale)</span><b>${d.precision ? `ε ${qDec(d.precision, 7)}` : ""}</b></div>
    <div class="qd-bracketRail">
      ${cL > 0 && cU > cL ? `<span class="qd-bracketBand" style="left:${pCL.toFixed(1)}%;width:${Math.max(2, pCU - pCL).toFixed(1)}%"></span>` : ""}
      ${sL > 0 ? `<i class="qd-bMark gain" style="left:${pSL.toFixed(1)}%" title="Same-Law Lower: ${qDec(d.sameLawLower, 6)}"></i>` : ""}
      ${cL > 0 ? `<i class="qd-bMark focus" style="left:${pCL.toFixed(1)}%" title="Chosen Lower: ${qDec(d.chosen?.lower, 6)}"></i>` : ""}
      ${cU > 0 ? `<i class="qd-bMark prior" style="left:${pCU.toFixed(1)}%" title="Chosen Upper: ${qDec(d.chosen?.upper, 6)}"></i>` : ""}
      ${pU > 0 ? `<i class="qd-bMark est" style="left:${pPU.toFixed(1)}%" title="Portfolio Upper: ${qDec(d.portfolioUpper, 4)}"></i>` : ""}
    </div>
    <div class="qd-bracketLeg">
      <span><i style="background:var(--gain)"></i>Same-Law L ${qDec(d.sameLawLower, 5)}</span>
      <span><i style="background:var(--focus)"></i>Chosen [${qDec(d.chosen?.lower, 4)}, ${qDec(d.chosen?.upper, 4)}]</span>
      <span><i style="background:var(--estimate)"></i>Portfolio U ${qDec(d.portfolioUpper, 3)}</span>
    </div>
  </div>`;
}

// 5. INTERACTIVE REFUSAL TREEMAP + OPPORTUNITY CONVERSION RIBBON (Decisions -> Refusals)
function renderRefusalTreemapHtml(d, rowsAll) {
  const buckets = { economic: 0, input: 0, block: 0 };
  for (const r of rowsAll) buckets[r.bucket] = (buckets[r.bucket] || 0) + r.count;
  const totalRef = Math.max(1, buckets.economic + buckets.input + buckets.block);
  const top = rowsAll.slice(0, 14);
  const sumTop = Math.max(1, top.reduce((a, b) => a + b.count, 0));

  // Visual 5-step opportunity funnel ribbon
  const sentOk = (d.sent || []).filter((x) => x.ok).length;
  const ribbon = `<div class="qd-ribbon">
    <div class="qd-ribStep"><span>Refusals Priced</span><b>${si(totalRef)}</b><small>${((100 * buckets.input) / totalRef).toFixed(0)}% input · ${((100 * buckets.economic) / totalRef).toFixed(0)}% econ</small></div>
    <div class="qd-ribArrow">→</div>
    <div class="qd-ribStep"><span>Feasible Columns</span><b class="estimate">${si(d.columnsTotal)}</b><small>${count(d.scopes)} scopes · ${si(d.credalRows)} credal</small></div>
    <div class="qd-ribArrow">→</div>
    <div class="qd-ribStep"><span>Selected Acts</span><b class="gain">${count(d.acts.length)}</b><small>${d.economics?.newReserveUsd ? qUsd(d.economics.newReserveUsd, 2) + " reserve" : "hold"}</small></div>
    <div class="qd-ribArrow">→</div>
    <div class="qd-ribStep"><span>Custody Dispatch</span><b class="${d.sent.length && sentOk < d.sent.length ? "loss" : "gain"}">${sentOk} / ${d.sent.length}</b><small>${d.sent.length && sentOk < d.sent.length ? "deadline expired" : "confirmed"}</small></div>
  </div>`;

  // Proportional interactive treemap tiles (2 balanced rows by weight)
  const tiles = top
    .map((r) => {
      const share = (100 * r.count) / sumTop;
      const cls = r.bucket === "block" ? "t-block" : r.bucket === "input" ? "t-input" : "t-econ";
      const short = r.reason
        .replace(/^book:\s*/i, "")
        .replace(/^fill law:\s*/i, "")
        .replace(/^observation:\s*/i, "")
        .replace(/^reward:\s*/i, "")
        .replace(/^program:\s*/i, "");
      return `<button type="button" class="qd-tmTile ${cls}" style="flex:${Math.max(6, Math.round(share * 10))} 1 ${Math.max(92, Math.round(share * 8))}px" data-act="refusal:${r._idx}" title="${esc(r.reason)} · ${count(r.count)} (${((100 * r.count) / totalRef).toFixed(1)}%)">
        <span class="qd-tmTag">${r.bucket === "economic" ? "ECON" : r.bucket === "input" ? "INPUT" : "BLOCK"} · ${((100 * r.count) / totalRef).toFixed(1)}%</span>
        <strong>${si(r.count)}</strong>
        <small>${esc(short)}</small>
      </button>`;
    })
    .join("");

  return `${ribbon}<div class="qd-treemap">${tiles || '<p style="color:var(--dim)">No refusals matching filter.</p>'}</div>`;
}

// 6. CAPITAL: INTERACTIVE POOL CONSERVATION & FUNDABILITY MATRIX
function renderPoolMatrixHtml(pools) {
  const s = shown;
  const cells = pools
    .map((p) => {
      const stCls = p.fundable && p.conserved ? "ok" : p.conserved ? "warn" : "crit";
      const val =
        s.balances && p.funds != null
          ? p.asset === "USD"
            ? qUsd(p.funds, 2)
            : qDec(p.funds, 4)
          : p.account.slice(0, 6);
      return `<button type="button" class="qd-poolCell ${stCls}" data-act="ash-pool:${p.id}" title="${esc(`${p.origin} · ${p.asset} · ${p.conservation} · ${p.fundable ? "Fundable" : "Blocked"}`)}">
        <div class="top"><span>${esc(p.origin.replace("polymarket-us", "pmus"))}</span><b>${esc(p.asset)}</b></div>
        <strong>${esc(val)}</strong>
        <small>${p.fundable ? "Fundable" : "Blocked"}</small>
      </button>`;
    })
    .join("");
  return `<div class="qd-poolMatrix">${cells || '<p style="color:var(--dim)">No pools in scope.</p>'}</div>`;
}

// 7. INTELLIGENCE: TRUE TRAPEZOID SYSTEM ONE FUNNEL SVG
function renderSystemOneFunnelSvg(s1) {
  const cen = s1.census || {};
  const steps = [
    { label: "Listings", val: cen.listings || 0, col: "var(--estimate)" },
    { label: "Readings", val: cen.readings || 0, col: "var(--prior)" },
    { label: "Constructions", val: cen.constructions || 0, col: "var(--focus)" },
    { label: "Determinations", val: cen.determinations || 0, col: "var(--alert)" },
    { label: "Trials", val: cen.trials || 0, col: "var(--gain)" },
    { label: "Explained", val: cen.explained_constructions || 0, col: "var(--gain)" },
  ];
  const maxV = Math.max(1, steps[0].val);
  const W = 460,
    rowH = 30,
    gap = 6,
    H = steps.length * (rowH + gap) + 6;
  const barX = 116,
    maxBW = 232;

  const widthOf = (v) => Math.max(8, (maxBW * Math.sqrt(v / maxV)));
  const rows = steps
    .map((st, i) => {
      const y = i * (rowH + gap) + 3;
      const w = widthOf(st.val);
      const pct = ((100 * st.val) / maxV).toFixed(st.val && (100 * st.val) / maxV < 1 ? 1 : 0);
      const next = steps[i + 1];
      let trap = "";
      if (next) {
        const nw = widthOf(next.val);
        trap = `<polygon points="${barX},${y + rowH} ${barX + w},${y + rowH} ${barX + nw},${y + rowH + gap} ${barX},${y + rowH + gap}" fill="${st.col}" opacity="0.14"/>`;
      }
      return `${trap}
        <text x="${barX - 10}" y="${y + 19}" text-anchor="end" fill="var(--muted)" font-size="11.5">${st.label}</text>
        <rect x="${barX}" y="${y + 4}" width="${w.toFixed(1)}" height="${rowH - 8}" rx="4" fill="${st.col}" opacity="0.82"/>
        <text x="${barX + maxBW + 12}" y="${y + 19}" fill="var(--ink)" font-size="12" font-weight="550">${count(st.val)}</text>
        <text x="${W - 4}" y="${y + 19}" text-anchor="end" fill="var(--dim)" font-size="10.5">${pct}%</text>`;
    })
    .join("");

  return `<svg class="qd-funnelSvg" viewBox="0 0 ${W} ${H}" role="img" aria-label="System One compiler funnel">${rows}</svg>`;
}

// 8. UNIVERSE: INTERACTIVE 16-FEED LIVE CONSTELLATION TOPOLOGY SVG
function mountUniverseConstellation() {
  const stage = $("#qdConstellationStage");
  const svg = $("#qdConstellationSvg");
  const tip = $("#qdConstellationTip");
  const feeds = shown?.feeds || [];
  if (!stage || !svg || !tip || !feeds.length) return;

  const draw = () => {
    const W = Math.max(360, Math.round(stage.clientWidth));
    const H = Math.max(270, Math.round(stage.clientHeight));
    const cx = W / 2,
      cy = H / 2 - 4;
    const rx = Math.min(W * 0.37, 320),
      ry = Math.min(H * 0.37, 102);

    const execs = feeds.filter((f) => f.authenticated || f.acting);
    const obs = feeds.filter((f) => !f.authenticated && !f.acting && f.role === "Observable");
    const prims = feeds.filter((f) => !f.authenticated && !f.acting && f.role !== "Observable");

    const placed = [];
    const placeArc = (list, aStart, aEnd, group) => {
      list.forEach((f, i) => {
        const t = list.length === 1 ? 0.5 : i / (list.length - 1);
        const ang = aStart + t * (aEnd - aStart);
        placed.push({
          f,
          group,
          idx: i,
          x: cx + rx * Math.cos(ang),
          y: cy + ry * Math.sin(ang),
        });
      });
    };
    // Generous non-overlapping arcs: Left (Executable), Right (Discovery), Bottom (Primary)
    placeArc(execs, Math.PI * 0.78, Math.PI * 1.24, "exec");
    placeArc(obs, -Math.PI * 0.24, Math.PI * 0.22, "obs");
    placeArc(prims, Math.PI * 0.29, Math.PI * 0.71, "prim");

    const colorOf = (f) =>
      f.pools > 0 && f.fundablePools === 0
        ? "var(--loss)"
        : f.lastWarning || (f.pools > 0 && f.fundablePools < f.pools)
          ? "var(--alert)"
          : f.authenticated || f.acting
            ? "var(--gain)"
            : f.role === "Observable"
              ? "var(--estimate)"
              : "var(--prior)";

    const edges = placed
      .map(({ f, x, y }) => {
        const col = colorOf(f);
        const mx = (cx + x) / 2;
        const my = (cy + y) / 2 - (y < cy ? 8 : -8);
        const selected = qd.venue === f.origin;
        return `<path class="qd-cEdge ${selected ? "hi" : ""}" data-origin="${esc(f.origin)}" d="M${cx.toFixed(1)} ${cy.toFixed(1)} Q${mx.toFixed(1)} ${my.toFixed(1)} ${x.toFixed(1)} ${y.toFixed(1)}" fill="none" stroke="${col}" stroke-width="${selected ? 2.2 : 1.15}" stroke-dasharray="${f.authenticated ? "0" : "4 3"}" opacity="${selected ? 0.95 : 0.42}"/>`;
      })
      .join("");

    const nodes = placed
      .map(({ f, group, idx, x, y }) => {
        const col = colorOf(f);
        const selected = qd.venue === f.origin;
        const labelTxt = f.origin.replace("cloudflare_ntp", "CF-NTP").toUpperCase();
        let align = "middle",
          tx = x,
          ty = y + 18;
        if (group === "exec") {
          align = "end";
          tx = x - 12;
          ty = y + 4;
        } else if (group === "obs") {
          align = "start";
          tx = x + 12;
          ty = y + 4;
        } else {
          // Stagger bottom-arc labels vertically by alternating parity so zero labels touch
          ty = y + (idx % 2 === 0 ? 17 : 31);
        }
        const r = f.acting ? 6.5 : 5;
        return `<g class="qd-cNode" data-act="feed:${esc(f.origin)}" data-origin="${esc(f.origin)}" style="cursor:pointer">
          <circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="${(r + 5).toFixed(1)}" fill="${col}" opacity="${selected ? 0.25 : 0.1}"/>
          <circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="${r}" fill="${col}" stroke="var(--base)" stroke-width="1.5"/>
          ${group === "prim" && idx % 2 === 1 ? `<line x1="${x.toFixed(1)}" y1="${(y + r + 1).toFixed(1)}" x2="${x.toFixed(1)}" y2="${(ty - 10).toFixed(1)}" stroke="${col}" opacity="0.35"/>` : ""}
          <text x="${tx.toFixed(1)}" y="${ty.toFixed(1)}" text-anchor="${align}" fill="${selected ? "var(--ink)" : "var(--muted)"}" font-size="10.5" font-weight="${selected || f.acting ? "600" : "450"}">${esc(labelTxt)}</text>
        </g>`;
      })
      .join("");

    const ringNext = shown.pipeline?.ringNext || 0;
    const rate = shown.ring?.eventsPerSec != null ? si(shown.ring.eventsPerSec) + "/s" : "live";

    svg.setAttribute("viewBox", `0 0 ${W} ${H}`);
    svg.innerHTML = `<ellipse cx="${cx}" cy="${cy}" rx="${rx}" ry="${ry}" fill="none" stroke="var(--line)" stroke-dasharray="2 5"/>
      ${edges}
      <g data-act="stage:capture" style="cursor:pointer">
        <circle cx="${cx}" cy="${cy}" r="42" fill="var(--surface)" stroke="var(--focus)" stroke-width="1.5" opacity="0.96"/>
        <circle cx="${cx}" cy="${cy}" r="49" fill="none" stroke="var(--focus)" stroke-width="1" stroke-dasharray="3 4" opacity="0.38"/>
        <text x="${cx}" y="${cy - 8}" text-anchor="middle" fill="var(--dim)" font-size="9" letter-spacing="0.06em">CAPTURE RING</text>
        <text x="${cx}" y="${cy + 7}" text-anchor="middle" fill="var(--ink)" font-size="13" font-weight="600">${si(ringNext)}</text>
        <text x="${cx}" y="${cy + 21}" text-anchor="middle" fill="var(--gain)" font-size="10">${esc(rate)}</text>
      </g>
      ${nodes}`;

    stage.onpointermove = (e) => {
      const node = e.target.closest(".qd-cNode");
      if (!node) {
        tip.classList.remove("show");
        svg.querySelectorAll(".qd-cEdge").forEach((el) => {
          el.style.opacity = "";
        });
        return;
      }
      const orig = node.dataset.origin;
      const f = feeds.find((x) => x.origin === orig);
      if (!f) return;
      svg.querySelectorAll(".qd-cEdge").forEach((el) => {
        el.style.opacity = el.dataset.origin === orig ? "1" : "0.14";
      });
      const rect = stage.getBoundingClientRect();
      const relX = e.clientX - rect.left;
      tip.innerHTML = `<strong>${esc(f.origin.toUpperCase())} · ${esc(f.role)}</strong>
        <div class="trow"><span>Access</span><b>${f.acting ? "Mandate acting" : f.authenticated ? "Signed" : "Public"}</b></div>
        ${f.pools ? `<div class="trow"><span>Pools</span><b>${f.fundablePools} / ${f.pools} fundable</b></div>` : ""}
        ${f.refusals ? `<div class="trow"><span>Refusals</span><b>${count(f.refusals)}</b></div>` : ""}
        ${f.deferredPins ? `<div class="trow"><span>Deferred Pins</span><b>${count(f.deferredPins)}</b></div>` : ""}
        ${f.lastWarning ? `<div class="trow"><span style="color:var(--alert)">Warning</span><b>${esc(f.lastWarning.slice(0, 32))}</b></div>` : ""}`;
      const pct = (relX / Math.max(1, rect.width)) * 100;
      tip.style.left = pct > 58 ? "auto" : `calc(${pct.toFixed(1)}% + 14px)`;
      tip.style.right = pct > 58 ? `calc(${(100 - pct).toFixed(1)}% + 14px)` : "auto";
      tip.classList.add("show");
    };
    stage.onpointerleave = () => {
      tip.classList.remove("show");
      svg.querySelectorAll(".qd-cEdge").forEach((el) => {
        el.style.opacity = "";
      });
    };
  };

  observeViz("universe-constellation", stage, draw);
}

// 9. SYSTEMS: INTERACTIVE DAEMON CPU & MEMORY COMPARISON CHART
function renderProcessChartHtml(units) {
  const active = (units || [])
    .filter((u) => (u.rssBytes || 0) > 0 || (u.pcpu || 0) > 0)
    .sort((a, b) => (b.rssBytes || 0) - (a.rssBytes || 0))
    .slice(0, 7);
  if (!active.length) return '<p style="color:var(--dim)">No active process metrics.</p>';
  const maxRss = Math.max(1, ...active.map((u) => u.rssBytes || 0));
  const maxCpu = Math.max(100, ...active.map((u) => u.pcpu || 0));

  return `<div class="qd-procChart">${active
    .map((u) => {
      const rssPct = (100 * (u.rssBytes || 0)) / maxRss;
      const cpuPct = (100 * (u.pcpu || 0)) / maxCpu;
      return `<button type="button" class="qd-procRow" data-act="unit:${esc(u.id)}">
        <span class="name">${esc(u.short)}</span>
        <div class="bars">
          <div class="pairBar"><div class="qd-track"><div class="qd-fill est" style="width:${rssPct.toFixed(1)}%"></div></div><span>${bytesFmt(u.rssBytes)}</span></div>
          <div class="pairBar"><div class="qd-track"><div class="qd-fill ${u.pcpu > 300 ? "alert" : "gain"}" style="width:${cpuPct.toFixed(1)}%"></div></div><span>${u.pcpu != null ? Math.round(u.pcpu) + "%" : "—"}</span></div>
        </div>
      </button>`;
    })
    .join("")}</div>`;
}

// Wire interactive Donut hover updates cleanly via event delegation
document.addEventListener("pointerover", (e) => {
  const el = e.target.closest("[data-donut]");
  if (!el) return;
  const box = el.closest("[data-donut-box]");
  if (!box) return;
  const big = box.querySelector(".qd-donutBig");
  const sub = box.querySelector(".qd-donutSub");
  if (big) big.textContent = el.dataset.big;
  if (sub) sub.textContent = el.dataset.sub;
});

document.addEventListener("pointerout", (e) => {
  const el = e.target.closest("[data-donut]");
  if (!el) return;
  const box = el.closest("[data-donut-box]");
  if (!box) return;
  if (e.relatedTarget && box.contains(e.relatedTarget) && e.relatedTarget.closest("[data-donut]")) return;
  const big = box.querySelector(".qd-donutBig");
  const sub = box.querySelector(".qd-donutSub");
  if (big) big.textContent = box.dataset.defaultBig;
  if (sub) sub.textContent = box.dataset.defaultSub;
});
