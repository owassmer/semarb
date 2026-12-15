// SemArb Quant Desk OS — Interactive 6-workspace institutional command center.
// Strictly read-only. Zero floating-point truncation of exact rationals. Zero raw account IDs.

const QD_PREF_KEY = "semarb.quantdesk.v2";

function loadQdPrefs() {
  try {
    return JSON.parse(localStorage.getItem(QD_PREF_KEY)) || {};
  } catch {
    return {};
  }
}

function saveQdPrefs() {
  try {
    localStorage.setItem(
      QD_PREF_KEY,
      JSON.stringify({
        view: qd.view,
        railCompact: qd.railCompact,
      }),
    );
  } catch {}
}

const _savedQd = loadQdPrefs();

const qd = {
  view: [
    "overview",
    "decisions",
    "capital",
    "intelligence",
    "universe",
    "systems",
  ].includes(_savedQd.view)
    ? _savedQd.view
    : "overview",
  railCompact: Boolean(_savedQd.railCompact),
  inspectorOpen: false,
  inspectorWide: false,
  venue: "",
  decIdx: -1,
  decSub: "log", // log | selected | refusals
  decMetric: "river", // river | cols | scatter
  pulseMode: "catalog", // catalog | tape | ring
  capSub: "pools", // pools | audit | pending
  intelMode: "grid", // grid | table
  strataMetric: "fill", // fill | windows | retained
  uniGroup: "all", // all | trading | observe | primary
  uniMode: "cards", // cards | table
  logStream: "all",
  logErrorsOnly: false,
  filter: "",
  sort: {},
  hoverDecIdx: null,
};

const QD_VIEWS = [
  { id: "overview", label: "Overview", icon: "grid", key: "1" },
  { id: "decisions", label: "Decisions", icon: "chart", key: "2" },
  { id: "capital", label: "Capital", icon: "coin", key: "3" },
  { id: "intelligence", label: "Intelligence", icon: "zap", key: "4" },
  { id: "universe", label: "Universe", icon: "globe", key: "5" },
  { id: "systems", label: "Systems", icon: "server", key: "6" },
];

// Arbitrary-precision rational formatting via BigInt (safe for 100+ digit rationals).
function parseQ(val) {
  if (val == null || typeof val !== "string") return null;
  const s = val.trim();
  if (/^-?\d+$/.test(s)) return [BigInt(s), 1n];
  if (/^-?\d+\/[1-9]\d*$/.test(s)) {
    const [n, d] = s.split("/");
    return [BigInt(n), BigInt(d)];
  }
  return null;
}

function qToNum(val) {
  const pq = parseQ(val);
  if (!pq) return 0;
  const [n, d] = pq;
  const scaled = (n * 1000000n) / d;
  return Number(scaled) / 1e6;
}

function qDec(val, places = 4, prefix = "") {
  const pq = parseQ(val);
  if (!pq) return val == null ? "—" : esc(val);
  const [n, d] = pq;
  if (n === 0n) return prefix + "0";
  const neg = n < 0n;
  const absN = neg ? -n : n;
  const scale = 10n ** BigInt(places);
  const scaled = (absN * scale + d / 2n) / d;
  if (scaled === 0n) {
    const expScale = 10n ** 18n;
    const tiny = (absN * expScale) / d;
    if (tiny > 0n) {
      const s = tiny.toString();
      const exp = s.length - 1 - 18;
      const mant = s[0] + (s.length > 1 ? "." + s.slice(1, 3) : "");
      return (neg ? "−" : "") + prefix + mant + "e" + exp;
    }
    return (neg ? "−" : "") + "<" + prefix + "1e-18";
  }
  const intPart = scaled / scale;
  const fracRaw = (scaled % scale).toString().padStart(places, "0");
  const frac = fracRaw.replace(/0+$/, "");
  const intFmt = intPart.toString().replace(/\B(?=(\d{3})+(?!\d))/g, ",");
  return (neg ? "−" : "") + prefix + intFmt + (frac ? "." + frac : "");
}

function qUsd(val, places = 4) {
  const pq = parseQ(val);
  if (!pq) return val == null ? "—" : esc(val);
  const out = qDec(val, places, "$");
  if (out.includes("e") || out.includes("<")) return out;
  const dot = out.indexOf(".");
  if (dot === -1) return out + ".00";
  const fracLen = out.length - dot - 1;
  return fracLen < 2 ? out + "0".repeat(2 - fracLen) : out;
}

function si(n) {
  if (n == null || Number.isNaN(Number(n))) return "—";
  const v = Number(n);
  const a = Math.abs(v);
  if (a >= 1e9) return (v / 1e9).toFixed(2) + "B";
  if (a >= 1e6) return (v / 1e6).toFixed(2) + "M";
  if (a >= 1e4) return (v / 1e3).toFixed(1) + "k";
  return count(Math.round(v));
}

function dur(sec) {
  if (sec == null) return "—";
  let v = Number(sec);
  if (typeof sec === "string") {
    const pq = parseQ(sec);
    if (pq) v = Number((pq[0] * 1000n) / pq[1]) / 1000;
  }
  if (!Number.isFinite(v) || v < 0) return "—";
  if (v < 1) return Math.round(v * 1000) + "ms";
  if (v < 120) return v.toFixed(v < 10 ? 2 : 1) + "s";
  if (v < 7200) {
    const totalSec = Math.round(v);
    const m = Math.floor(totalSec / 60);
    const s = totalSec % 60;
    return s ? `${m}m ${s}s` : `${m}m`;
  }
  if (v < 172800) return (v / 3600).toFixed(1) + "h";
  return (v / 86400).toFixed(1) + "d";
}

function bytesFmt(b) {
  if (b == null) return "—";
  const v = Number(b);
  if (v >= 1024 ** 3) return (v / 1024 ** 3).toFixed(1) + " GiB";
  if (v >= 1024 ** 2) return (v / 1024 ** 2).toFixed(1) + " MiB";
  if (v >= 1024) return (v / 1024).toFixed(0) + " KiB";
  return v + " B";
}

function activeDecision() {
  const list = shown?.decisions || [];
  if (!list.length) return null;
  if (qd.decIdx >= 0 && qd.decIdx < list.length) return list[qd.decIdx];
  return list[list.length - 1];
}

function activeDecisionIndex() {
  const list = shown?.decisions || [];
  if (!list.length) return -1;
  return qd.decIdx >= 0 && qd.decIdx < list.length ? qd.decIdx : list.length - 1;
}

function unitById(id) {
  return (shown?.units || []).find((u) => u.id === id) || null;
}

function sumVenueUsd(pools) {
  let num = 0n,
    den = 1n,
    has = false;
  for (const p of pools) {
    if (p.asset !== "USD" || !p.fundable || p.funds == null) continue;
    const pq = parseQ(p.funds);
    if (pq) {
      num = num * pq[1] + pq[0] * den;
      den = den * pq[1];
      has = true;
    }
  }
  return has ? `${num}/${den}` : null;
}

let _toastTimer = null;
function showToast(msg) {
  const el = $("#qdToast");
  if (!el) return;
  el.textContent = msg;
  el.classList.add("show");
  clearTimeout(_toastTimer);
  _toastTimer = setTimeout(() => el.classList.remove("show"), 2200);
}

function copyText(text, label = "Copied") {
  if (navigator.clipboard?.writeText) {
    navigator.clipboard
      .writeText(text)
      .then(() => showToast(`${label} copied`))
      .catch(() => showToast("Copy unavailable"));
  } else {
    showToast("Copy unavailable");
  }
}

function ensureDeskShell() {
  if ($("#deskShell")) return;
  const shell = document.createElement("div");
  shell.id = "deskShell";
  shell.innerHTML = `<div id="qdRail" class="qd-rail" role="navigation" aria-label="Workspaces"></div>
    <div class="qd-mainCol">
      <div id="qdTopbar" class="qd-topbar" role="banner"></div>
      <div id="qdBody" class="qd-body">
        <div id="qdCanvas" class="qd-canvas" role="main" aria-label="Workspace"></div>
        <div id="qdInspector" class="qd-inspector" role="complementary" aria-label="Forensic inspector"></div>
      </div>
      <div id="qdFooter" class="qd-footer" role="contentinfo"></div>
    </div>
    <div id="qdToast" role="status" aria-live="polite"></div>`;
  $("#app").append(shell);
}

function patchNode(id, htmlStr) {
  const node = $("#" + id);
  if (!node) return;
  const active = document.activeElement;
  const keepInput = active && active.id === "qdFilterInput" && node.contains(active);
  const sStart = keepInput ? active.selectionStart : 0;
  const sEnd = keepInput ? active.selectionEnd : 0;
  const prevScroll = node.scrollTop;
  const subScroll = node.querySelector(".qd-logBox,.qd-inspBody,.qd-tableWrap");
  const subY = subScroll?.scrollTop || 0;
  const subX = subScroll?.scrollLeft || 0;
  const openDetails = [...node.querySelectorAll("details")].map((el) => el.open);
  if (node.innerHTML === htmlStr) return;
  node.innerHTML = htmlStr;
  node.scrollTop = prevScroll;
  const nextSub = node.querySelector(".qd-logBox,.qd-inspBody,.qd-tableWrap");
  if (nextSub) {
    nextSub.scrollTop = subY;
    nextSub.scrollLeft = subX;
  }
  if (openDetails.length) {
    node.querySelectorAll("details").forEach((el, idx) => {
      if (openDetails[idx]) el.open = true;
    });
  }
  if (keepInput) {
    const inp = $("#qdFilterInput");
    if (inp) {
      inp.focus();
      try {
        inp.setSelectionRange(sStart, sEnd);
      } catch {}
    }
  }
}

// ─────────────────────────── SHELL CHROME ───────────────────────────

function renderRail() {
  const s = shown;
  const rel = (s.release?.current || "").slice(0, 8) || "live";
  const alerts = s.alerts || [];
  const critN = alerts.filter((a) => a.severity === "critical").length;
  const dec = activeDecision();
  const units = s.units || [];
  const unitFaults = units.filter(
    (u) =>
      u.active === "failed" ||
      u.sub === "auto-restart" ||
      (u.id === "semarb-desk.service" && u.active !== "active") ||
      (u.id === "semarb-capture.service" && u.active !== "active"),
  ).length;
  const unfundable = (s.pools || []).filter((p) => !p.fundable).length;

  const badgeFor = (id) => {
    if (id === "overview" && alerts.length)
      return `<span class="qd-navCount ${critN ? "crit" : "warn"}">${alerts.length}</span>`;
    if (id === "decisions" && dec)
      return `<span class="qd-navCount ${dec.sent.some((x) => !x.ok) ? "crit" : dec.acts.length ? "ok" : ""}">${dec.acts.length || (s.decisions || []).length}</span>`;
    if (id === "capital")
      return `<span class="qd-navCount ${unfundable ? "warn" : "ok"}">${s.bankroll?.poolsFundable ?? 0}/${s.bankroll?.poolsTotal ?? 0}</span>`;
    if (id === "universe")
      return `<span class="qd-navCount">${(s.feeds || []).length}</span>`;
    if (id === "systems" && unitFaults)
      return `<span class="qd-navCount crit">${unitFaults}</span>`;
    return "";
  };

  const deskGroup = QD_VIEWS.slice(0, 4);
  const infraGroup = QD_VIEWS.slice(4);
  const renderNavBtn = (v) =>
    `<button type="button" class="qd-navBtn" data-act="qd-view:${v.id}" aria-current="${qd.view === v.id ? "page" : "false"}" title="${v.label} (${v.key})">${icon(v.icon, 16)}<span class="qd-navLabel">${v.label}</span>${badgeFor(v.id)}<kbd class="qd-navKey">${v.key}</kbd></button>`;

  const navBtns = `<div class="qd-navGroupLabel">Desk</div>${deskGroup.map(renderNavBtn).join("")}<div class="qd-navGroupLabel" style="margin-top:10px">Infrastructure</div>${infraGroup.map(renderNavBtn).join("")}`;

  const mandateCard = s.mandate
    ? `<div class="qd-mandateCard qd-railMeta"><div class="top">${icon("shield", 12)} Full Bankroll</div><small>${esc((s.mandate.acting || []).join(" · "))}</small></div>`
    : "";

  return `<div class="qd-brandRow">
      <div class="qd-brandMark">${logo}<div class="qd-brandTitle"><strong>SemArb</strong><span>${esc(s.host || "probe-2")} · ${esc(rel)}</span></div></div>
      <button type="button" class="qd-iconBtn qd-railToggle" data-act="qd-rail" title="Collapse sidebar (b)" aria-label="Toggle sidebar">${icon("sidebar", 15)}</button>
    </div>
    <nav class="qd-nav" aria-label="Primary workspaces">${navBtns}</nav>
    <div class="qd-railFoot">
      ${mandateCard}
      ${qd.railCompact ? `<button type="button" class="qd-railLink" data-act="qd-rail" title="Expand sidebar (b)">${icon("sidebar", 15)}</button>` : ""}
      <a class="qd-railLink" href="lab" target="_blank" rel="noopener" title="Open offline Scenario Lab">${icon("open", 14)}<span class="qd-railFootText">Scenario Lab</span></a>
    </div>`;
}

function renderTopbar() {
  const s = shown;
  const viewObj = QD_VIEWS.find((v) => v.id === qd.view) || QD_VIEWS[0];
  const originsList = (s.feeds || []).map((f) => f.origin);
  const age = serverAge(s.at);
  const snap = phase === "Snapshot";
  const disconnected = !snap && (phase !== "Following" || failedRead || age > 60);
  const critN = (s.alerts || []).filter((a) => a.severity === "critical").length;
  const pillCls = disconnected ? "pinned" : !following && !snap ? "pinned" : critN ? "crit" : "";
  const dotCls = disconnected ? "warn" : !following && !snap ? "warn" : critN ? "crit" : "";
  const rate = s.ring?.eventsPerSec != null ? ` · ${si(s.ring.eventsPerSec)}/s` : "";
  const liveTxt = snap
    ? `Snapshot · ${time(s.at)}`
    : disconnected
      ? `${phase === "Following" ? "Stale" : phase} · ${time(s.at)}`
      : !following
        ? `Paused · ${time(s.at)}`
        : critN
          ? `Live · ${critN} crit`
          : `Live · ${Math.max(0, age)}s`;

  const venueOpts =
    `<option value="">All Venues (${originsList.length})</option>` +
    originsList
      .map(
        (o) =>
          `<option value="${esc(o)}"${qd.venue === o ? " selected" : ""}>${esc(o.toUpperCase())}</option>`,
      )
      .join("");

  const clearVenue = qd.venue
    ? `<button type="button" class="qd-iconBtn qd-clearVenue" data-act="qd-venue:" title="Clear venue filter (0)" aria-label="Clear venue filter">${icon("close", 13)}</button>`
    : "";

  const balTag = s.balances
    ? `<span class="qd-tag ok qd-balPill" title="Private keeper balances active in this local browser session">${qUsd(s.bankroll?.usdFundable, 4)}</span>`
    : `<span class="qd-tag warn qd-balPill" title="Launch with --balances to reveal private balances">${icon("lock", 11)} Masked</span>`;

  return `<div class="qd-pageHead">
      <span class="qd-pageTitle">${viewObj.label}</span>
      <select id="qdVenueSelect" class="qd-venueSelect ${qd.venue ? "filtered" : ""}" aria-label="Filter by venue">${venueOpts}</select>${clearVenue}
    </div>
    <button type="button" class="qd-searchBtn" data-act="search">${icon("search", 14)}<span>Search venues, units, orders…</span><kbd>⌘K</kbd></button>
    <div class="qd-topRight">
      ${balTag}
      <button type="button" class="qd-livePill ${pillCls}" data-act="${snap ? "qd-view:systems" : following ? "qd-pause" : "latest"}" title="${snap ? "Offline snapshot" : following ? "Click or press Space to pause live updates" : "Click or press Space/End to resume live"}"><i class="qd-pulseDot ${dotCls}"></i><span>${esc(liveTxt)}</span><span class="liveExtra">${esc(rate)}</span></button>
      <button type="button" class="qd-iconBtn" data-act="qd-toggle-insp" aria-pressed="${qd.inspectorOpen}" title="Toggle forensic inspector (i)" aria-label="Toggle inspector">${icon("inspector", 15)}</button>
      <button type="button" class="qd-iconBtn" data-act="color" title="Color palette" aria-label="Palette"></button>
      <button type="button" class="qd-iconBtn" data-act="monitor" title="Open linked secondary display" aria-label="Linked display">${icon("desk", 15)}</button>
      <button type="button" class="qd-iconBtn" data-act="export" title="Export sanitized snapshot JSON" aria-label="Export snapshot">${icon("download", 15)}</button>
      <button type="button" class="qd-iconBtn" data-act="help" title="Shortcuts & boundaries (?)" aria-label="Shortcuts">${icon("keys", 15)}</button>
    </div>`;
}

function renderFooter() {
  const s = shown;
  const snap = phase === "Snapshot";
  return `<button type="button" class="qd-iconBtn" data-act="prev" title="Previous sample ([)" aria-label="Previous observation">${icon("prev", 14)}</button>
    <input type="range" id="timeline" aria-label="Session timeline" min="${earliest}" max="${head}" value="${cursor || head}" ${metadata.length < 2 ? "disabled" : ""}>
    <button type="button" class="qd-iconBtn" data-act="next" title="Next sample (])" aria-label="Next observation">${icon("next", 14)}</button>
    <span class="qd-footWin">${time(s.at)} UTC · ${s.id} / ${head}</span>
    ${!following && !snap ? `<button type="button" class="qd-footBtn warn" data-act="latest">Resume Live</button>` : `<span class="qd-footTape" style="color:var(--dim)">Read-only · ${esc((s.release?.tape || "").split("/").pop() || "tape")}</span>`}`;
}

// ─────────────────────────── 1. OVERVIEW ───────────────────────────

function renderThroughputSpark() {
  const pts = metadata
    .map((m) => m.eventsPerSec)
    .filter((v) => typeof v === "number" && Number.isFinite(v));
  if (pts.length < 2) return "";
  const hi = Math.max(1, ...pts);
  const lo = Math.min(...pts);
  const span = Math.max(1, hi - lo);
  const poly = pts
    .map(
      (v, i) =>
        `${((i * 66) / (pts.length - 1)).toFixed(1)},${(18 - ((v - lo) * 14) / span).toFixed(1)}`,
    )
    .join(" ");
  return `<svg class="qd-miniSpark" viewBox="0 0 68 20" aria-hidden="true"><polyline points="${poly}" fill="none" stroke="var(--gain)" stroke-width="1.6" stroke-linejoin="round" stroke-linecap="round"/></svg>`;
}

function renderOverview() {
  const s = shown;
  const br = s.bankroll || {};
  const pl = s.pipeline || {};
  const d = activeDecision();
  const deskU = unitById("semarb-desk.service");
  const capU = unitById("semarb-capture.service");
  const catU = unitById("semarb-catalog.service");
  const audU = unitById("semarb-order-audit.service");
  const recU = (s.units || []).find((u) => u.id.startsWith("semarb-recorder@"));
  const ring = s.ring || {};
  const dData = s.hostMetrics?.disks?.data || {};
  const diskFree = dData.avail_bytes != null ? bytesFmt(dData.avail_bytes) : "—";

  // 4 Generous Hero KPIs
  const byVenueUsd = ["polymarket-us", "coinbase", "ibkr", "kalshi"].map((orig) => ({
    orig,
    usd: qToNum(sumVenueUsd((s.pools || []).filter((p) => p.origin === orig))),
  }));
  const totUsd = Math.max(0.01, byVenueUsd.reduce((a, b) => a + b.usd, 0));
  const segColors = ["var(--gain)", "var(--estimate)", "var(--prior)", "var(--alert)"];
  const stackBar = s.balances
    ? `<div class="qd-stackBar">${byVenueUsd
        .filter((x) => x.usd > 0)
        .map(
          (x, i) =>
            `<i style="width:${((100 * x.usd) / totUsd).toFixed(1)}%;background:${segColors[i % segColors.length]}" title="${x.orig}: $${x.usd.toFixed(2)}"></i>`,
        )
        .join("")}</div>`
    : `<div class="qd-stackBar"><i style="width:${br.poolsTotal ? ((100 * br.poolsFundable) / br.poolsTotal).toFixed(0) : 0}%;background:var(--gain)"></i></div>`;

  const kpiBankroll = `<button type="button" class="qd-kpi ${br.poolsFundable < br.poolsTotal ? "tone-warn" : "tone-ok"}" data-act="qd-view:capital">
      <div class="qd-kpiTop"><span class="qd-kpiLabel">Reconciled Liquid Bankroll</span><span class="qd-tag ${br.poolsFundable < br.poolsTotal ? "warn" : "ok"}">${br.poolsFundable ?? 0}/${br.poolsTotal ?? 0} pools</span></div>
      <div class="qd-kpiVal">${s.balances && br.usdFundable != null ? qUsd(br.usdFundable, 4) : `${br.poolsFundable ?? 0}<em>/ ${br.poolsTotal ?? 0} fundable</em>`}</div>
      ${stackBar}
      <div class="qd-kpiFoot"><span>${s.balances ? `${br.usdFundablePools || 0} USD pools verified` : "Masked · pass --balances"}</span><span>${br.poolsConserved ?? 0} conserved</span></div>
    </button>`;

  const deskRunning = deskU?.active === "active" && deskU?.sub === "running";
  const sentFail = d ? d.sent.filter((x) => !x.ok).length : 0;
  const kpiDecision = `<button type="button" class="qd-kpi ${!deskRunning || sentFail ? "tone-crit" : "tone-ok"}" data-act="qd-view:decisions">
      <div class="qd-kpiTop"><span class="qd-kpiLabel">Decision Engine</span><span class="qd-tag ${deskRunning ? "ok" : "crit"}">${deskRunning ? "RUNNING" : `CRASH #${deskU?.restarts || 0}`}</span></div>
      <div class="qd-kpiVal ${!deskRunning ? "loss" : ""}">${d ? `${d.acts.length}<em>acts · ${si(d.columnsTotal)} cols</em>` : "Awaiting"}</div>
      <div class="qd-kpiFoot"><span>Cut ${d ? count(d.cut) : "—"} · ${esc(d?.tier || "hold")}</span><span>${d?.sent.length ? `${d.sent.length - sentFail}/${d.sent.length} sent` : "0 sent"}</span></div>
    </button>`;

  const kpiCapture = `<button type="button" class="qd-kpi ${capU?.active === "active" ? "tone-ok" : "tone-crit"}" data-act="qd-view:systems">
      <div class="qd-kpiTop"><span class="qd-kpiLabel">Capture & Throughput</span><span class="qd-tag est">${pl.feedsTotal || 0} feeds</span></div>
      <div class="qd-kpiVal">${si(pl.ringNext)}<em>${ring.eventsPerSec != null ? si(ring.eventsPerSec) + "/s" : "events"}</em></div>
      <div class="qd-kpiFoot"><span>${diskFree} free · ${capU?.pcpu != null ? Math.round(capU.pcpu) + "% CPU" : "—"}</span>${renderThroughputSpark()}</div>
    </button>`;

  const s1 = d?.systemOne || {};
  const cen = s1.census || {};
  const audOk = pl.auditSupported || 0;
  const audTot = pl.auditTotal || 0;
  const kpiIntel = `<button type="button" class="qd-kpi" data-act="qd-view:intelligence">
      <div class="qd-kpiTop"><span class="qd-kpiLabel">System One & Custody</span><span class="qd-tag ${audOk < audTot ? "warn" : "ok"}">${audOk}/${audTot} audit</span></div>
      <div class="qd-kpiVal">${si(s1.credal_laws || 0)}<em>credal laws</em></div>
      <div class="qd-kpiFoot"><span>${count(cen.readings || 0)}/${count(cen.listings || 0)} read · ${si(d?.rewards?.programs || 0)} LIP</span><span>${(s.state?.pendingOrders || []).length} pending</span></div>
    </button>`;

  // Sculpted 6-Stage Pipeline Flow Map
  const capSt = capU?.active === "active" ? "st-ok" : "st-crit";
  const catSt =
    catU?.active !== "active"
      ? "st-crit"
      : pl.catalogLagEvents != null && pl.catalogLagEvents > 500_000
        ? "st-warn"
        : "st-ok";
  const decSt = deskRunning
    ? pl.decisionLagEvents != null && pl.decisionLagEvents > 1_000_000
      ? "st-warn"
      : "st-ok"
    : "st-crit";
  const audSt = audU?.active !== "active" ? "st-crit" : audTot > audOk ? "st-warn" : "st-ok";
  const recSt = recU?.active === "active" ? "st-ok" : "st-warn";

  const stageBtn = (key, st, label, metric, sub, badgeTxt) =>
    `<button type="button" class="qd-stage ${st}" data-act="${key}">
      <div class="qd-stageTop"><span>${label}</span>${badgeTxt ? `<span class="qd-tag ${st === "st-crit" ? "crit" : st === "st-warn" ? "warn" : "ok"}">${badgeTxt}</span>` : ""}</div>
      <strong>${metric}</strong>
      <small>${sub}</small>
    </button>`;

  const flowLink = (st) =>
    `<div class="qd-pipeLink ${st}" aria-hidden="true"><svg viewBox="0 0 24 12" width="24" height="12"><path class="qd-flowDash" d="M1 6H19" stroke="currentColor" stroke-width="1.5" stroke-linecap="round"/><path d="M16 2.5 20.5 6 16 9.5" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"/></svg></div>`;

  const catSub =
    pl.catalogLagEvents != null
      ? `Lag −${si(Math.abs(pl.catalogLagEvents))}${pl.catalogFoldSec != null ? ` (${dur(pl.catalogFoldSec)})` : ""}`
      : pl.catalogReceipt != null && pl.ringNext && pl.catalogReceipt > pl.ringNext
        ? "Rollover syncing"
        : "Syncing";

  const pipelineCard = `<div class="qd-pipeCard" aria-label="Live pipeline flow">
    <div class="qd-pipeHeader"><h3>Live Data & Custody Pipeline</h3><span>Animated live telemetry · click any stage for forensic trace</span></div>
    <div class="qd-pipeFlow">
      ${stageBtn("stage:feeds", "st-ok", "1 · Feeds", `${pl.feedsTotal || 0} live`, `${pl.feedsActing || 0} acting · ${si(Object.values(s.deferredPins || {}).reduce((a, b) => a + b, 0))} deferred`, "LIVE")}
      ${flowLink("ok")}
      ${stageBtn("stage:capture", capSt, "2 · Capture Ring", si(pl.ringNext), ring.eventsPerSec != null ? `${si(ring.eventsPerSec)} ev/s · ${bytesFmt(ring.bytesPerSec)}/s` : `${capU?.pcpu != null ? Math.round(capU.pcpu) + "% CPU" : "active"}`, capSt === "st-ok" ? "OK" : "DOWN")}
      ${flowLink(catSt === "st-warn" ? "warn" : catSt === "st-crit" ? "crit" : "ok")}
      ${stageBtn("stage:catalog", catSt, "3 · Catalog S1", pl.catalogReceipt != null ? si(pl.catalogReceipt) : "—", catSub, catSt === "st-warn" ? "LAG" : "OK")}
      ${flowLink(decSt === "st-crit" ? "crit" : decSt === "st-warn" ? "warn" : "ok")}
      ${stageBtn("stage:decide", decSt, "4 · Decide", deskRunning ? `Cut ${si(pl.decisionCut)}` : `Crash #${deskU?.restarts || 0}`, pl.decisionLagEvents != null ? `Behind ring by ${si(Math.abs(pl.decisionLagEvents))}` : "No decision cut", !deskRunning ? "FAULT" : decSt === "st-warn" ? "LAG" : "OK")}
      ${flowLink(audSt === "st-warn" ? "warn" : "ok")}
      ${stageBtn("stage:audit", audSt, "5 · Order Audit", `${audOk} / ${audTot}`, audTot > audOk ? `${audTot - audOk} chain mismatch` : "All verified", audTot > audOk ? "WARN" : "OK")}
      ${flowLink("ok")}
      ${stageBtn("stage:recorder", recSt, "6 · GCS Archive", esc(pl.recorderLastSegment || pl.recorderLastLedger || "idle"), `${si(pl.recorderArchivedCount || 0)} files archived`, recSt === "st-ok" ? "SYNC" : "IDLE")}
    </div>
  </div>`;

  // Left Column: Active Blockers & Triage (respects active venue filter)
  const alertsAll = s.alerts || [];
  const alerts = qd.venue
    ? alertsAll.filter(
        (a) =>
          a.title.toLowerCase().includes(qd.venue.toLowerCase()) ||
          a.subtitle.toLowerCase().includes(qd.venue.toLowerCase()) ||
          a.code.toLowerCase().includes(qd.venue.toLowerCase()),
      )
    : alertsAll;
  const triageRows = alerts
    .map((a) => {
      const idx = alertsAll.indexOf(a);
      const ic = a.severity === "critical" ? "warning" : a.severity === "warn" ? "clock" : "pulse";
      const tCls = a.severity === "critical" ? "crit" : a.severity === "warn" ? "warn" : "est";
      return `<button type="button" class="qd-triageRow" data-act="alert:${idx}">
        <span class="qd-triageIcon ${esc(a.severity)}">${icon(ic, 15)}</span>
        <div class="qd-triageMain"><strong>${esc(a.title)}</strong><small>${esc(a.subtitle)}</small></div>
        <div class="qd-triageRight"><span class="qd-tag ${tCls}">${esc(a.metric)}</span>${icon("next", 14)}</div>
      </button>`;
    })
    .join("");

  const blockersCard = `<div class="qd-card">
    <div class="qd-cardHead"><h3>Active Blockers & Triage</h3><span class="sub">${alerts.length} items · ranked by severity</span></div>
    <div class="qd-triageList">${triageRows || '<div class="qd-empty">All systems nominal. Zero active blockers.</div>'}</div>
  </div>`;

  // Right Column: Latest Decision Summary + Trading Venues Strip
  let decSummary = '<div class="qd-cardBody"><p style="color:var(--muted)">No decisions recorded yet.</p></div>';
  if (d) {
    const t = d.timing || {};
    const tot = Math.max(0.001, t.total || 0);
    const stages = [
      ["Searches", t.searches || 0, t.searches > 3 ? "loss" : "alert"],
      ["Credal K", t.credal || 0, "prior"],
      ["Scopes", t.scopes || 0, ""],
      ["Books", t.books || 0, ""],
      ["Inventory", t.inventory || 0, ""],
    ];
    const bars = stages
      .map(([n, v, cls]) => {
        const pct = Math.min(100, (100 * v) / tot);
        return `<div class="qd-barRow"><span class="qd-barName">${n}</span><div class="qd-track"><div class="qd-fill ${cls}" style="width:${pct.toFixed(1)}%"></div></div><span style="text-align:right">${dur(v)}</span><span style="text-align:right;color:var(--dim)">${pct.toFixed(0)}%</span></div>`;
      })
      .join("");
    const engines = Object.entries(d.economics?.pricedByEngine || {})
      .map(([k, v]) => `<span class="qd-chip">${esc(k)}: ${count(v)}</span>`)
      .join("");
    decSummary = `<div class="qd-cardBody">
      <div style="display:flex;align-items:baseline;justify-content:space-between;margin-bottom:10px">
        <div><strong style="font:600 16px var(--mono);color:var(--ink)">Cut ${count(d.cut)}</strong> <span class="qd-tag ${d.tier ? "ok" : ""}" style="margin-left:6px">${esc(d.tier || "hold")}</span></div>
        <span style="font:11.5px var(--mono);color:var(--muted)">${dur(t.total)} total</span>
      </div>
      <div class="qd-barList">${bars}</div>
      <div class="qd-chips" style="margin-top:12px">${engines}<span class="qd-chip">LIP priced: ${count(d.economics?.pricedIncentiveOrders || 0)}</span><span class="qd-chip">Reserve: ${d.economics?.newReserveUsd ? qUsd(d.economics.newReserveUsd, 3) : "$0"}</span></div>
    </div>`;
  }

  const pulseCard = `<div class="qd-card">
    <div class="qd-cardHead">
      <h3>Live Pipeline Dynamics <span class="sub">${qd.pulseMode === "catalog" ? "Catalog fold lag & rate" : qd.pulseMode === "tape" ? "Segment write rate & cumulative size" : "Live SHM ring ev/s & host CPU"}</span></h3>
      <div class="qd-seg">
        <button type="button" data-act="qd-pulse-mode:catalog" aria-pressed="${qd.pulseMode === "catalog"}">Fold Lag</button>
        <button type="button" data-act="qd-pulse-mode:tape" aria-pressed="${qd.pulseMode === "tape"}">Tape Rate</button>
        <button type="button" data-act="qd-pulse-mode:ring" aria-pressed="${qd.pulseMode === "ring"}">Ring Pulse</button>
      </div>
    </div>
    <div class="qd-cardBody">
      <div id="qdPulseStage" class="qd-chartStage qd-chartSm">
        <svg id="qdPulseSvg" class="qd-chartSvg" role="img" aria-label="Live pipeline dynamics chart"></svg>
        <div id="qdPulseTip" class="qd-tooltip"></div>
      </div>
    </div>
  </div>`;

  const donutCard = `<div class="qd-card">
    <div class="qd-cardHead"><h3>${s.balances ? "Bankroll Allocation" : "Pool Fundability"}</h3><span class="sub">Hover slice · click to filter</span></div>
    <div class="qd-cardBody">${buildBankrollDonutHtml("ov")}</div>
  </div>`;

  const visualStage = `<div class="qd-split2">${pulseCard}${donutCard}</div>`;

  const rightCol = `<div class="qd-card">
    <div class="qd-cardHead"><h3>Latest Decision Breakdown</h3><button type="button" class="qd-footBtn" data-act="qd-view:decisions">Open Decisions →</button></div>
    ${decSummary}
  </div>`;

  return `<div class="qd-heroGrid">${kpiBankroll}${kpiDecision}${kpiCapture}${kpiIntel}</div>${pipelineCard}${visualStage}<div class="qd-split2">${blockersCard}${rightCol}</div>`;
}

// ─────────────────────────── 2. DECISIONS ───────────────────────────

function renderDecisions() {
  const s = shown;
  const decs = s.decisions || [];
  const d = activeDecision();
  const dIdx = activeDecisionIndex();
  if (!d) return '<div class="qd-empty"><h2>No decisions yet</h2><p>Waiting for decide live to emit decisions to desk-decisions.jsonl.</p></div>';

  const legend2 =
    qd.decMetric === "river"
      ? "Stage latency"
      : qd.decMetric === "scatter"
        ? "Cols × latency"
        : "Cols & scopes";

  const chartCard = `<div class="qd-card">
    <div class="qd-cardHead">
      <h3>Decision Analytics <span class="sub">${decs.length} cuts · ${legend2}</span></h3>
      <div class="qd-seg">
        <button type="button" data-act="qd-dec-metric:river" aria-pressed="${qd.decMetric === "river"}">River</button>
        <button type="button" data-act="qd-dec-metric:cols" aria-pressed="${qd.decMetric === "cols"}">Columns</button>
        <button type="button" data-act="qd-dec-metric:scatter" aria-pressed="${qd.decMetric === "scatter"}">Scaling</button>
      </div>
    </div>
    <div class="qd-cardBody">
      <div id="qdDecChartStage" class="qd-chartStage">
        <svg id="qdDecChartSvg" class="qd-chartSvg" role="img" aria-label="Decision analytics chart"></svg>
        <div id="qdDecTip" class="qd-tooltip"></div>
      </div>
    </div>
  </div>`;

  // Right: Stage Latency Waterfall & Exact Bounds
  const t = d.timing || {};
  const tot = Math.max(0.0001, t.total || 0);
  const stages = [
    ["Books", t.books || 0, ""],
    ["Scopes", t.scopes || 0, ""],
    ["Inventory", t.inventory || 0, ""],
    ["Coupling", t.coupling || 0, "gain"],
    ["Credal K", t.credal || 0, "prior"],
    ["Searches", t.searches || 0, t.searches > 3 ? "loss" : "alert"],
    ["Decide", t.decide || 0, "gain"],
  ];
  const water = stages
    .map(([name, val, cls]) => {
      const pct = Math.min(100, (100 * val) / tot);
      return `<div class="qd-barRow"><span class="qd-barName">${name}</span><div class="qd-track"><div class="qd-fill ${cls}" style="width:${pct.toFixed(1)}%"></div></div><span style="text-align:right">${dur(val)}</span><span style="text-align:right;color:var(--dim)">${pct.toFixed(0)}%</span></div>`;
    })
    .join("");

  const waterCard = `<div class="qd-card">
    <div class="qd-cardHead"><h3>Stage Waterfall · Cut ${count(d.cut)}</h3><div style="display:flex;align-items:center;gap:8px"><span class="sub">${dur(t.total)}</span><button type="button" class="qd-footBtn" data-act="inspect-dec">Inspect →</button></div></div>
    <div class="qd-cardBody">
      <div class="qd-barList">${water}</div>
      ${renderBracketGauge(d)}
    </div>
  </div>`;

  // Bottom Unified Sub-View Card (ZERO duplication!)
  let subBody = "";
  const refCount = (d.refusals || []).reduce((a, b) => a + b.count, 0);
  if (qd.decSub === "log") {
    const items = decs
      .map((x, idx) => ({ ...x, _idx: idx }))
      .filter((x) => matchesQdFilter(`${x.cut} ${x.tier || "hold"} ${x.recorded}`))
      .reverse();
    subBody = qdSortableTable(
      "dec-log",
      [
        { label: "Cut", val: (x) => x.cut, render: (x) => count(x.cut) },
        { label: "Time UTC", align: "left", val: (x) => x.at, render: (x) => time(x.at) },
        { label: "Scopes", val: (x) => x.scopes, render: (x) => count(x.scopes) },
        { label: "Columns", val: (x) => x.columnsTotal, render: (x) => count(x.columnsTotal) },
        { label: "Acts", val: (x) => x.acts.length, render: (x) => count(x.acts.length) },
        {
          label: "Sent",
          val: (x) => x.sent.length,
          render: (x) => {
            if (!x.sent.length) return "0";
            const ok = x.sent.filter((z) => z.ok).length;
            return `<span class="qd-tag ${ok === x.sent.length ? "ok" : "crit"}">${ok}/${x.sent.length}</span>`;
          },
        },
        {
          label: "Tier",
          align: "left",
          val: (x) => x.tier || "",
          render: (x) =>
            x.tier ? `<span class="qd-tag ok">${esc(x.tier)}</span>` : '<span class="dim">hold</span>',
        },
        { label: "Compute", val: (x) => x.timing.total, render: (x) => dur(x.timing.total) },
      ],
      items,
      (x) => "pick-dec:" + x._idx,
      "No matching decisions.",
      (x) => x._idx === dIdx,
    );
  } else if (qd.decSub === "selected") {
    const sel = d.economics?.selected || [];
    const authByAlt = new Map((d.authorizations || []).map((a) => [a.alternative, a]));
    const sentById = new Map((d.sent || []).map((x) => [x.id, x]));
    const legs = [];
    sel.forEach((b, bi) => {
      const auth = authByAlt.get(b.column);
      const sent = auth ? sentById.get(auth.client_order_id) : null;
      (b.legs || []).forEach((leg, li) => {
        legs.push({
          _key: `${bi}-${li}`,
          origin: leg.origin,
          listing: leg.listing,
          side: (leg.closing ? "CLOSE " : "OPEN ") + (leg.buys ? "BUY" : "SELL"),
          qty: leg.quantity,
          limit: leg.limit,
          tau: b.filledReleaseSeconds,
          cid: auth?.client_order_id || "",
          sent,
        });
      });
    });
    const filt = legs.filter(
      (x) =>
        (!qd.venue || x.origin === qd.venue) &&
        matchesQdFilter(`${x.origin} ${x.listing} ${x.cid} ${x.sent?.reply || ""}`),
    );
    subBody = qdSortableTable(
      "dec-sel",
      [
        { label: "Listing", align: "left", val: (x) => x.listing, render: (x) => esc(x.listing) },
        { label: "Venue", align: "left", val: (x) => x.origin, render: (x) => esc(x.origin) },
        { label: "Side", align: "left", val: (x) => x.side, render: (x) => esc(x.side) },
        { label: "Qty", val: (x) => qToNum(x.qty), render: (x) => qDec(x.qty, 2) },
        { label: "Limit", val: (x) => qToNum(x.limit), render: (x) => qDec(x.limit, 4) },
        { label: "Reuse τ", val: (x) => qToNum(x.tau), render: (x) => dur(x.tau) },
        {
          label: "Dispatch Reply",
          align: "left",
          val: (x) => x.sent?.reply || "",
          render: (x) =>
            x.sent
              ? `<span class="qd-tag ${x.sent.ok ? "ok" : "crit"}">${esc(x.sent.reply)}</span>`
              : '<span class="qd-tag">Unsent</span>',
        },
      ],
      filt,
      (x) => "sel-leg:" + x._key,
      "No selected orders at this decision cut.",
    );
  } else {
    const rowsAll = (d.refusals || [])
      .map((r, idx) => ({ ...r, _idx: idx }))
      .filter(
        (r) =>
          (!qd.venue || r.reason.toLowerCase().includes(qd.venue.toLowerCase())) &&
          matchesQdFilter(`${r.bucket} ${r.reason}`),
      );
    subBody = `<div class="qd-cardBody">${renderRefusalTreemapHtml(d, rowsAll)}</div>`;
  }

  const bottomCard = `<div class="qd-card">
    <div class="qd-tableTools">
      <div class="qd-seg">
        <button type="button" data-act="qd-dec-sub:log" aria-pressed="${qd.decSub === "log"}">Decision Log (${decs.length})</button>
        <button type="button" data-act="qd-dec-sub:selected" aria-pressed="${qd.decSub === "selected"}">Selected & Sent (${d.acts.length})</button>
        <button type="button" data-act="qd-dec-sub:refusals" aria-pressed="${qd.decSub === "refusals"}">Refusal Pareto (${si(refCount)})</button>
      </div>
      <input id="qdFilterInput" class="qd-input" type="search" placeholder="Filter rows…" value="${esc(qd.filter)}">
    </div>
    ${subBody}
  </div>`;

  return `<div class="qd-split2">${chartCard}${waterCard}</div>${bottomCard}`;
}

// ─────────────────────────── 3. CAPITAL ───────────────────────────

function renderCapital() {
  const s = shown;
  const pools = (s.pools || []).filter((p) => !qd.venue || p.origin === qd.venue);
  const byVenue = new Map();
  for (const p of pools) {
    if (!byVenue.has(p.origin)) byVenue.set(p.origin, []);
    byVenue.get(p.origin).push(p);
  }
  const grandUsd = qToNum(s.bankroll?.usdFundable) || 1;

  const cards = [...byVenue.entries()]
    .map(([origin, list]) => {
      const fundable = list.filter((p) => p.fundable);
      const usdFrac = sumVenueUsd(list);
      const usdVal = usdFrac ? qToNum(usdFrac) : 0;
      const sharePct = s.balances && usdFrac ? Math.min(100, (100 * usdVal) / grandUsd) : 0;
      const blocked = fundable.length === 0;
      const headline =
        s.balances && usdFrac != null
          ? qUsd(usdFrac, 4)
          : blocked
            ? "Unfundable"
            : s.balances
              ? "$0.00"
              : "Masked · USD";
      const chips = list
        .filter((p) => p.asset === "USD" || !p.fundable || (s.balances && p.funds && p.funds !== "0"))
        .slice(0, 6)
        .map((p) => {
          const val = s.balances && p.funds != null ? ` ${qDec(p.funds, 4)}` : "";
          return `<span class="qd-chip ${p.fundable ? "ok" : "bad"}">${esc(p.asset)}${val} · ${esc(p.account.slice(0, 6))}</span>`;
        })
        .join("");
      const firstIssue = list.find((p) => !p.fundable);
      return `<button type="button" class="qd-vCard ${blocked ? "blocked" : ""}" data-act="feed:${esc(origin)}">
        <div class="qd-vCardHead"><strong>${esc(origin)}</strong><span class="qd-tag ${blocked ? "crit" : fundable.length < list.length ? "warn" : "ok"}">${fundable.length}/${list.length} fundable</span></div>
        <div class="qd-vCardAmt ${blocked ? "loss" : ""}">${headline}</div>
        ${s.balances && usdFrac ? `<div class="qd-track"><div class="qd-fill gain" style="width:${sharePct.toFixed(1)}%"></div></div>` : ""}
        <div class="qd-chips">${chips}</div>
        <small style="font:11px var(--mono);color:${firstIssue ? "var(--alert)" : "var(--dim)"}">${esc(firstIssue ? firstIssue.causeSummary || firstIssue.cause || firstIssue.fundingStatus || firstIssue.conservation : `Conservation established · cut ${count(Math.max(...list.map((x) => x.cut)))}`)}</small>
      </button>`;
    })
    .join("");

  let subBody = "";
  const auditAll = (s.audit || []).filter(
    (a) =>
      (!qd.venue || a.origin === qd.venue) &&
      matchesQdFilter(`${a.origin} ${a.clientOrderId} ${a.verdict} ${a.reason || ""}`),
  );
  const pendingAll = (s.state?.pendingOrders || []).filter(
    (p) =>
      (!qd.venue || p.origin === qd.venue) &&
      matchesQdFilter(`${p.origin} ${p.listing} ${p.clientOrderId} ${p.sleeve}`),
  );

  if (qd.capSub === "pools") {
    const filt = pools.filter((p) =>
      matchesQdFilter(`${p.origin} ${p.asset} ${p.account} ${p.conservation} ${p.cause}`),
    );
    subBody = qdSortableTable(
      "cap-pools",
      [
        { label: "Venue", align: "left", val: (x) => x.origin, render: (x) => esc(x.origin) },
        { label: "Account", align: "left", val: (x) => x.account, render: (x) => esc(x.account) },
        { label: "Asset", align: "left", val: (x) => x.asset, render: (x) => esc(x.asset) },
        {
          label: "Balance",
          val: (x) => qToNum(x.funds),
          render: (x) =>
            s.balances
              ? x.funds != null
                ? x.asset === "USD"
                  ? qUsd(x.funds, 4)
                  : qDec(x.funds, 6)
                : "—"
              : '<span class="dim">Masked</span>',
        },
        {
          label: "Conservation",
          align: "left",
          val: (x) => x.conservation,
          render: (x) => `<span class="qd-tag ${x.conserved ? "ok" : "crit"}">${esc(x.conservation)}</span>`,
        },
        {
          label: "Fundable",
          val: (x) => (x.fundable ? 1 : 0),
          render: (x) => `<span class="qd-tag ${x.fundable ? "ok" : "crit"}">${x.fundable ? "Yes" : "No"}</span>`,
        },
        { label: "Cut", val: (x) => x.cut, render: (x) => count(x.cut) },
        { label: "Cause", align: "left", val: (x) => x.causeSummary || x.cause, render: (x) => esc(x.causeSummary || x.cause || "—") },
      ],
      filt,
      (x) => "ash-pool:" + x.id,
      "No pools matching filter.",
    );
  } else if (qd.capSub === "audit") {
    const rowsA = auditAll.map((a, i) => ({ ...a, _idx: i })).reverse();
    subBody = qdSortableTable(
      "cap-audit",
      [
        { label: "Client Order ID", align: "left", val: (x) => x.clientOrderId, render: (x) => esc(x.clientOrderId) },
        { label: "Venue", align: "left", val: (x) => x.origin, render: (x) => esc(x.origin) },
        { label: "Account", align: "left", val: (x) => x.account, render: (x) => esc(x.account) },
        { label: "Intent Cut", val: (x) => x.intent, render: (x) => count(x.intent) },
        {
          label: "Verdict",
          align: "left",
          val: (x) => x.verdict,
          render: (x) => `<span class="qd-tag ${x.verdict === "supported" && !x.reason ? "ok" : "crit"}">${esc(x.reason ? "Mismatch" : x.verdict)}</span>`,
        },
        { label: "Finding", align: "left", val: (x) => x.reason || "", render: (x) => esc(x.reason || "—") },
      ],
      rowsA,
      (x) => "audit:" + x._idx,
      "No order-audit records.",
    );
  } else {
    subBody = qdSortableTable(
      "cap-pending",
      [
        { label: "Listing", align: "left", val: (x) => x.listing, render: (x) => esc(x.listing) },
        { label: "Venue", align: "left", val: (x) => x.origin, render: (x) => esc(x.origin) },
        { label: "Sleeve", align: "left", val: (x) => x.sleeve, render: (x) => `<span class="qd-tag est">${esc(x.sleeve)}</span>` },
        { label: "Side", align: "left", val: (x) => (x.isBuy ? "BUY" : "SELL"), render: (x) => (x.isBuy ? "BUY" : "SELL") },
        { label: "Rem Qty", val: (x) => Number(x.remainingQty || 0), render: (x) => esc(x.remainingQty) },
        { label: "Limit", val: (x) => Number(x.limit || 0), render: (x) => esc(x.limit) },
        { label: "Pred Return", val: (x) => Number(x.predictedReturn || 0), render: (x) => x.predictedReturn != null ? (Number(x.predictedReturn) * 100).toFixed(3) + "%" : "—" },
      ],
      pendingAll,
      (x) => "pending:" + esc(x.clientOrderId),
      "No pending orders in state.json.",
    );
  }

  const capVisuals = `<div class="qd-splitEq">
    <div class="qd-card"><div class="qd-cardHead"><h3>${s.balances ? "Multi-Venue USD Allocation" : "Venue Pool Coverage"}</h3><span class="sub">Click arc to cross-filter</span></div><div class="qd-cardBody">${buildBankrollDonutHtml("cap")}</div></div>
    <div class="qd-card"><div class="qd-cardHead"><h3>Conservation & Fundability Matrix</h3><span class="sub">${pools.length} pools · click cell to inspect</span></div><div class="qd-cardBody">${renderPoolMatrixHtml(pools)}</div></div>
  </div>`;

  return `${capVisuals}<div class="qd-venueCards">${cards || '<div class="qd-empty">No venue pools observed yet.</div>'}</div>
  <div class="qd-card">
    <div class="qd-tableTools">
      <div class="qd-seg">
        <button type="button" data-act="qd-cap-sub:pools" aria-pressed="${qd.capSub === "pools"}">All Pools (${pools.length})</button>
        <button type="button" data-act="qd-cap-sub:audit" aria-pressed="${qd.capSub === "audit"}">Order Audit (${(s.audit || []).length})</button>
        <button type="button" data-act="qd-cap-sub:pending" aria-pressed="${qd.capSub === "pending"}">Pending Orders (${(s.state?.pendingOrders || []).length})</button>
      </div>
      <input id="qdFilterInput" class="qd-input" type="search" placeholder="Filter rows…" value="${esc(qd.filter)}">
    </div>
    ${subBody}
  </div>`;
}

// ─────────────────────────── 4. INTELLIGENCE ───────────────────────────

function renderIntelligence() {
  const s = shown;
  const d = activeDecision();
  const s1 = d?.systemOne || {};
  const cen = s1.census || {};

  const s1Tags = [
    ...Object.entries(s1.unlowered || {}).map(([k, v]) => `Unlowered ${k}: ${count(v)}`),
    ...Object.entries(cen.untried || {}).map(([k, v]) => `Untried ${k}: ${count(v)}`),
    ...Object.entries(cen.unread || {}).map(([k, v]) => `Unread ${k}: ${count(v)}`),
  ]
    .map((txt) => `<span class="qd-chip">${esc(txt)}</span>`)
    .join("");

  const s1Card = `<div class="qd-card">
    <div class="qd-cardHead"><h3>System One Compiler Funnel</h3><span class="sub">${count(s1.claims || 0)} claims · ${count(s1.competing_readings || 0)} competing</span></div>
    <div class="qd-cardBody">
      ${renderSystemOneFunnelSvg(s1)}
      ${s1Tags ? `<div class="qd-chips" style="margin-top:10px">${s1Tags}<span class="qd-chip">Without program: ${count(cen.without_program || 0)}</span></div>` : ""}
    </div>
  </div>`;

  const engines = [
    ...Object.entries(d?.economics?.pricedByEngine || {}).map(([k, v]) => [k, count(v), "est"]),
    ["LIP Priced", count(d?.economics?.pricedIncentiveOrders || 0), "ok"],
    ["Credal Laws", si(s1.credal_laws || 0), "est"],
    ["Fill Laws", si(d?.fillLaws?.laws || 0), ""],
    ["Obs Series", count(d?.observation?.series || 0), ""],
    ["Reward Progs", si(d?.rewards?.programs || 0), "ok"],
    ["Z* Laws", count(d?.zstar?.laws || 0), ""],
  ];

  const engineCard = `<div class="qd-card">
    <div class="qd-cardHead"><h3>Alpha Engines & Credal K</h3><span class="sub">Live scoreboard · Cut ${d ? count(d.cut) : "—"}</span></div>
    <div class="qd-cardBody">
      <div class="qd-engineGrid">${engines.map(([k, v, cls]) => `<div class="qd-engTile"><span>${esc(k)}</span><strong class="${cls === "ok" ? "gain" : cls === "est" ? "estimate" : ""}">${v}</strong></div>`).join("")}</div>
    </div>
  </div>`;

  const strata = (s.state?.rewards || [])
    .map((r, idx) => ({ ...r, _idx: idx }))
    .filter((r) => (!qd.venue || r.origin === qd.venue) && matchesQdFilter(`${r.origin} O${r.octave} T${r.spread_tier}`));

  let strataBody = "";
  if (qd.intelMode === "grid") {
    const metricVal = (r) =>
      qd.strataMetric === "windows"
        ? r.windows || 0
        : qd.strataMetric === "retained"
          ? r.retained || 0
          : r.windows
            ? (100 * (r.filled || 0)) / r.windows
            : 0;
    const maxM = Math.max(0.01, ...strata.map(metricVal));
    const cells = strata
      .map((r) => {
        const rate = r.windows ? ((100 * (r.filled || 0)) / r.windows).toFixed(1) + "%" : "0.0%";
        const tierLbl = r.spread_tier != null ? "T" + r.spread_tier : "T—";
        const heat = Math.min(1, metricVal(r) / maxM);
        const tintColor = qd.strataMetric === "retained" ? "var(--prior)" : qd.strataMetric === "windows" ? "var(--estimate)" : "var(--gain)";
        const alphaPct = Math.round(4 + heat * 24);
        return `<button type="button" class="qd-stratum" style="background:color-mix(in srgb, ${tintColor} ${alphaPct}%, var(--base));border-color:color-mix(in srgb, ${tintColor} ${Math.round(14 + heat * 44)}%, var(--line))" data-act="stratum:${r._idx}">
          <div class="hdr"><span>O${r.octave} · ${tierLbl} ${r.tail_price ? "· TAIL" : ""}</span><span>${r.buy ? "BUY" : "SELL"}</span></div>
          <b>${count(r.windows)}w · ${count(r.filled)}f (${rate})</b>
          <small>${esc(r.origin)} · ${si(r.retained)} retained</small>
        </button>`;
      })
      .join("");
    strataBody = `<div class="qd-cardBody"><div class="qd-strataGrid">${cells || '<p style="color:var(--muted)">No reward strata loaded.</p>'}</div></div>`;
  } else {
    strataBody = qdSortableTable(
      "intel-strata",
      [
        { label: "Origin", align: "left", val: (x) => x.origin, render: (x) => esc(x.origin) },
        { label: "Side", align: "left", val: (x) => (x.buy ? "BUY" : "SELL"), render: (x) => (x.buy ? "BUY" : "SELL") },
        { label: "Octave", val: (x) => x.octave, render: (x) => "O" + x.octave },
        { label: "Tier", val: (x) => x.spread_tier ?? -1, render: (x) => (x.spread_tier != null ? "T" + x.spread_tier : "T—") },
        { label: "Tail", val: (x) => (x.tail_price ? 1 : 0), render: (x) => (x.tail_price ? "Yes" : "No") },
        { label: "Windows", val: (x) => x.windows, render: (x) => count(x.windows) },
        { label: "Filled", val: (x) => x.filled, render: (x) => count(x.filled) },
        { label: "Retained", val: (x) => x.retained, render: (x) => count(x.retained) },
      ],
      strata,
      (x) => "stratum:" + x._idx,
      "No reward strata.",
    );
  }

  return `<div class="qd-splitEq">${s1Card}${engineCard}</div>
  <div class="qd-card">
    <div class="qd-tableTools">
      <div style="display:flex;align-items:center;gap:12px">
        <strong style="font-size:13px;color:var(--ink)">Empirical Reward Strata (${strata.length})</strong>
        <div class="qd-seg">
          <button type="button" data-act="qd-intel-mode:grid" aria-pressed="${qd.intelMode === "grid"}">Heatmap</button>
          <button type="button" data-act="qd-intel-mode:table" aria-pressed="${qd.intelMode === "table"}">Table</button>
        </div>
        ${
          qd.intelMode === "grid"
            ? `<div class="qd-seg">
                <button type="button" data-act="qd-strata-metric:fill" aria-pressed="${qd.strataMetric === "fill"}">Fill %</button>
                <button type="button" data-act="qd-strata-metric:windows" aria-pressed="${qd.strataMetric === "windows"}">Windows</button>
                <button type="button" data-act="qd-strata-metric:retained" aria-pressed="${qd.strataMetric === "retained"}">Retained</button>
              </div>`
            : ""
        }
      </div>
      <input id="qdFilterInput" class="qd-input" type="search" placeholder="Filter strata…" value="${esc(qd.filter)}">
    </div>
    ${strataBody}
  </div>`;
}

// ─────────────────────────── 5. UNIVERSE ───────────────────────────

function renderUniverse() {
  const feeds = (shown.feeds || []).filter((f) => {
    if (qd.venue && f.origin !== qd.venue) return false;
    if (qd.uniGroup === "trading" && !f.authenticated && !f.acting) return false;
    if (qd.uniGroup === "observe" && f.role !== "Observable") return false;
    if (qd.uniGroup === "primary" && f.role !== "Primary" && f.role !== "Clock") return false;
    return matchesQdFilter(`${f.origin} ${f.role} ${f.host} ${f.lastWarning || ""}`);
  });

  let body = "";
  if (qd.uniMode === "cards") {
    const cards = feeds
      .map((f) => {
        const dotCls = f.pools > 0 && f.fundablePools === 0 ? "crit" : f.lastWarning || (f.pools > 0 && f.fundablePools < f.pools) ? "warn" : "";
        const roleCls = f.role === "Executable" ? "ok" : f.role === "Broker" ? "est" : f.role === "Primary" ? "prior" : "";
        return `<button type="button" class="qd-feedCard" data-act="feed:${esc(f.origin)}">
          <div class="qd-feedTop"><i class="qd-pulseDot ${dotCls}" style="width:6px;height:6px;box-shadow:none"></i><strong>${esc(f.origin)}</strong><span class="qd-tag ${roleCls}">${esc(f.role)}</span></div>
          <div class="qd-feedMeta"><span>${f.acting ? "Mandate acting" : f.authenticated ? "Signed" : "Public feed"}</span><span>${f.pools ? `${f.fundablePools}/${f.pools} pools` : f.refusals ? `${si(f.refusals)} ref` : "live"}</span></div>
          <div class="qd-feedMeta"><span>${esc(f.host || "Manifest host")}</span>${f.deferredPins ? `<span>${si(f.deferredPins)} pins</span>` : ""}</div>
          ${f.lastWarning ? `<div class="qd-feedWarn">${esc(f.lastWarning)}</div>` : ""}
        </button>`;
      })
      .join("");
    body = `<div class="qd-feedGrid">${cards || '<div class="qd-empty">No feeds matching filter.</div>'}</div>`;
  } else {
    body = `<div class="qd-card">${qdSortableTable(
      "uni-feeds",
      [
        { label: "Origin", align: "left", val: (x) => x.origin, render: (x) => esc(x.origin) },
        { label: "Role", align: "left", val: (x) => x.role, render: (x) => `<span class="qd-tag est">${esc(x.role)}</span>` },
        { label: "Auth", align: "left", val: (x) => (x.authenticated ? 1 : 0), render: (x) => (x.authenticated ? "Signed" : "Public") },
        { label: "Mandate", align: "left", val: (x) => (x.acting ? 1 : 0), render: (x) => (x.acting ? '<span class="qd-tag ok">Acting</span>' : "—") },
        { label: "Pools", val: (x) => x.fundablePools, render: (x) => (x.pools ? `${x.fundablePools}/${x.pools}` : "—") },
        { label: "Deferred Pins", val: (x) => x.deferredPins, render: (x) => count(x.deferredPins) },
        { label: "Host / Status", align: "left", val: (x) => x.lastWarning || x.host, render: (x) => esc((x.lastWarning || x.host || "—").slice(0, 68)) },
      ],
      feeds,
      (x) => "feed:" + esc(x.origin),
      "No feeds matching filter.",
    )}</div>`;
  }

  const constellationCard = `<div class="qd-card">
    <div class="qd-cardHead"><h3>Live Global Universe Topology</h3><span class="sub">Left: Executable · Right: Discovery · Bottom: Primary · Hover or click any node</span></div>
    <div class="qd-cardBody">
      <div id="qdConstellationStage" class="qd-constellationStage">
        <svg id="qdConstellationSvg" class="qd-chartSvg" role="img" aria-label="16-feed live universe constellation"></svg>
        <div id="qdConstellationTip" class="qd-tooltip"></div>
      </div>
    </div>
  </div>`;

  return `${constellationCard}<div class="qd-tableTools" style="background:var(--surface);border:1px solid var(--line);border-radius:var(--radius-md)">
    <div style="display:flex;align-items:center;gap:10px;flex-wrap:wrap">
      <div class="qd-seg">
        <button type="button" data-act="qd-uni-grp:all" aria-pressed="${qd.uniGroup === "all"}">All (${(shown.feeds || []).length})</button>
        <button type="button" data-act="qd-uni-grp:trading" aria-pressed="${qd.uniGroup === "trading"}">Trading</button>
        <button type="button" data-act="qd-uni-grp:observe" aria-pressed="${qd.uniGroup === "observe"}">Observable</button>
        <button type="button" data-act="qd-uni-grp:primary" aria-pressed="${qd.uniGroup === "primary"}">Primary & Clock</button>
      </div>
      <div class="qd-seg">
        <button type="button" data-act="qd-uni-mode:cards" aria-pressed="${qd.uniMode === "cards"}">Cards</button>
        <button type="button" data-act="qd-uni-mode:table" aria-pressed="${qd.uniMode === "table"}">Table</button>
      </div>
    </div>
    <input id="qdFilterInput" class="qd-input" type="search" placeholder="Filter feeds…" value="${esc(qd.filter)}">
  </div>${body}`;
}

// ─────────────────────────── 6. SYSTEMS ───────────────────────────

function renderSystems() {
  const s = shown;
  const hm = s.hostMetrics || {};
  const ring = s.ring || {};
  const memTot = hm.mem_total_bytes || 1;
  const memUsed = hm.mem_avail_bytes != null ? memTot - hm.mem_avail_bytes : 0;
  const memPct = (100 * memUsed) / memTot;
  const dData = hm.disks?.data || {};
  const diskPct = dData.total_bytes ? (100 * dData.used_bytes) / dData.total_bytes : 0;
  const ringPct = ring.capacity ? Math.min(100, (100 * (ring.usedBytes || 0)) / ring.capacity) : 0;

  const gauges = `<div class="qd-heroGrid">
    <div class="qd-kpi"><div class="qd-kpiTop"><span class="qd-kpiLabel">Host CPU</span><span class="qd-tag">${hm.ncpu || 24} vCPU</span></div><div class="qd-kpiVal">${hm.cpu_pct != null ? hm.cpu_pct.toFixed(1) + "%" : "—"}</div><div class="qd-track"><div class="qd-fill ${hm.cpu_pct > 80 ? "alert" : "gain"}" style="width:${Math.min(100, hm.cpu_pct || 0)}%"></div></div><div class="qd-kpiFoot"><span>Load ${(hm.loadavg || []).join(" / ")}</span><span>${esc(s.host)}</span></div></div>
    <div class="qd-kpi"><div class="qd-kpiTop"><span class="qd-kpiLabel">Memory Used</span><span class="qd-tag est">${memPct.toFixed(1)}%</span></div><div class="qd-kpiVal">${bytesFmt(memUsed)}</div><div class="qd-track"><div class="qd-fill ${memPct > 85 ? "loss" : ""}" style="width:${memPct.toFixed(1)}%"></div></div><div class="qd-kpiFoot"><span>Total ${bytesFmt(memTot)}</span><span>Avail ${bytesFmt(hm.mem_avail_bytes)}</span></div></div>
    <div class="qd-kpi"><div class="qd-kpiTop"><span class="qd-kpiLabel">/data Storage</span><span class="qd-tag ${diskPct > 85 ? "crit" : "ok"}">${diskPct.toFixed(1)}%</span></div><div class="qd-kpiVal">${bytesFmt(dData.avail_bytes)}<em>free</em></div><div class="qd-track"><div class="qd-fill ${diskPct > 85 ? "loss" : "gain"}" style="width:${diskPct.toFixed(1)}%"></div></div><div class="qd-kpiFoot"><span>Floor ${bytesFmt(s.release?.diskFloorBytes)}</span><span>Tape ${bytesFmt(s.release?.tapeStats?.bytes)}</span></div></div>
    <div class="qd-kpi"><div class="qd-kpiTop"><span class="qd-kpiLabel">SHM Ring Bus</span><span class="qd-tag prior">${bytesFmt(ring.capacity)}</span></div><div class="qd-kpiVal">${ring.eventsPerSec != null ? si(ring.eventsPerSec) + "<em>/s</em>" : si(ring.next)}</div><div class="qd-track"><div class="qd-fill prior" style="width:${ringPct.toFixed(1)}%"></div></div><div class="qd-kpiFoot"><span>Seq ${si(ring.next)}</span><span>${ring.bytesPerSec != null ? bytesFmt(ring.bytesPerSec) + "/s" : ""}</span></div></div>
  </div>`;

  // 24-Core CPU Topology
  const ncpu = hm.ncpu || 24;
  const coreRoles = Array.from({ length: ncpu }, () => []);
  for (const bind of s.release?.threadCpus || []) {
    for (const c of bind.cpus || []) if (c >= 0 && c < ncpu) coreRoles[c].push(bind.role);
  }
  const roleClass = (roles) => {
    const str = roles.join(",");
    if (str.includes("applier") || str.includes("publish") || str.includes("session")) return "r-hot";
    if (str.includes("custody") || str.includes("order")) return "r-custody";
    if (str.includes("ops") || str.includes("compactor") || str.includes("archive")) return "r-ops";
    if (str.includes("*")) return "r-net";
    return "";
  };
  const coreTiles = coreRoles
    .map((roles, i) => {
      const short = roles.length ? roles[0].replace("*", "sockets").slice(0, 7) : "desk/OS";
      return `<button type="button" class="qd-core ${roleClass(roles)}" data-act="core:${i}" data-core="${i}"><b>C${i}</b><span>${esc(short)}</span></button>`;
    })
    .join("");

  const coresCard = `<div class="qd-card">
    <div class="qd-cardHead"><h3>${ncpu}-Core CPU Affinity Topology</h3><span class="sub">SMT siblings stacked vertically (+${Math.floor(ncpu / 2)})</span></div>
    <div class="qd-cardBody">
      <div class="qd-coreGrid">${coreTiles}</div>
      <div class="qd-coreLegend">
        <span><i style="background:var(--gain)"></i>Hot Path (applier/session)</span>
        <span><i style="background:var(--alert)"></i>Custody & Order Boundary</span>
        <span><i style="background:var(--prior)"></i>Ops & Archiver</span>
        <span><i style="background:var(--estimate)"></i>Venue Sockets</span>
        <span><i style="background:var(--edge)"></i>Decide / Catalog / OS</span>
      </div>
    </div>
  </div>`;

  // Systemd Fleet Table
  const unitsCard = `<div class="qd-card">
    <div class="qd-cardHead"><h3>Systemd Fleet</h3><span class="sub">${(s.units || []).length} loaded units</span></div>
    ${qdSortableTable(
      "sys-units",
      [
        { label: "Unit", align: "left", val: (x) => x.short, render: (x) => esc(x.short) },
        {
          label: "State",
          align: "left",
          val: (x) => `${x.active}/${x.sub}`,
          render: (x) => {
            const oneshotOk = x.unitType === "oneshot" && x.active === "inactive" && x.unitResult === "success";
            const timerOk = x.id.endsWith(".timer") && x.active === "active";
            const bad = x.active === "failed" || x.sub === "auto-restart" || (x.id === "semarb-desk.service" && x.active !== "active") || (x.id === "semarb-capture.service" && x.active !== "active");
            const ok = (x.active === "active" && (x.sub === "running" || x.sub === "waiting")) || timerOk;
            if (oneshotOk) return '<span class="qd-tag">idle</span>';
            return `<span class="qd-tag ${bad ? "crit" : ok ? "ok" : "warn"}">${esc(x.sub)}</span>`;
          },
        },
        { label: "Restarts", val: (x) => x.restarts, render: (x) => x.restarts ? `<span class="loss">${count(x.restarts)}</span>` : "0" },
        { label: "CPU", val: (x) => Number(x.pcpu || 0), render: (x) => (x.pcpu != null ? x.pcpu.toFixed(0) + "%" : "—") },
        { label: "RSS", val: (x) => Number(x.rssBytes || 0), render: (x) => bytesFmt(x.rssBytes) },
      ],
      s.units || [],
      (x) => "unit:" + esc(x.id),
      "No systemd units discovered.",
    )}
  </div>`;

  // Live Terminal Console
  const streams = ["all", "desk", "capture", "catalog", "checkpoint", "recorder", "audit"];
  const logLines = [];
  for (const name of streams.slice(1)) {
    if (qd.logStream !== "all" && qd.logStream !== name) continue;
    for (const line of s.logs?.[name] || []) {
      if (qd.venue && !line.toLowerCase().includes(qd.venue.toLowerCase())) continue;
      if (!matchesQdFilter(`${name} ${line}`)) continue;
      const low = line.toLowerCase();
      const cls =
        low.includes("error") || low.includes("no compatible store") || low.includes("failed") || low.includes("err:")
          ? "err"
          : low.includes("warn") || low.includes("403") || low.includes("behind") || low.includes("refused")
            ? "warn"
            : low.includes("archived") || low.includes("supported")
              ? "ok"
              : "";
      if (qd.logErrorsOnly && cls !== "err" && cls !== "warn") continue;
      logLines.push(`<div class="qd-logRow ${cls}"><span class="tag">[${esc(name)}]</span>${esc(line)}</div>`);
    }
  }

  const logCard = `<div class="qd-card">
    <div class="qd-tableTools">
      <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap">
        <div class="qd-seg">${streams.map((k) => `<button type="button" data-act="qd-log-stream:${k}" aria-pressed="${qd.logStream === k}">${k.toUpperCase()}</button>`).join("")}</div>
        <button type="button" class="qd-iconBtn" data-act="qd-log-err" aria-pressed="${qd.logErrorsOnly}" title="Show errors & warnings only">${icon("warning", 13)} Faults only</button>
      </div>
      <input id="qdFilterInput" class="qd-input" type="search" placeholder="Search logs…" value="${esc(qd.filter)}">
    </div>
    <div class="qd-logBox">${logLines.reverse().join("") || '<div style="padding:18px;color:var(--dim)">No log lines matching filter.</div>'}</div>
  </div>`;

  const procCard = `<div class="qd-card">
    <div class="qd-cardHead"><h3>Daemon Memory & CPU Comparison</h3><span class="sub">Top: RSS · Bottom: CPU % · click to inspect</span></div>
    <div class="qd-cardBody">${renderProcessChartHtml(s.units)}</div>
  </div>`;

  return `${gauges}<div class="qd-splitEq">${coresCard}${procCard}</div>${unitsCard}${logCard}`;
}

// ─────────────────────────── TABLE ENGINE ───────────────────────────

function matchesQdFilter(text) {
  if (!qd.filter) return true;
  return text.toLowerCase().includes(qd.filter.toLowerCase());
}

function qdSortableTable(tableId, colsSpec, rowsArr, rowActFn, emptyMsg, pickedFn = null) {
  const st = qd.sort[tableId];
  const ths = colsSpec
    .map((c, idx) => {
      const active = st && st.col === idx;
      const arrow = active ? (st.dir === "asc" ? " ▲" : " ▼") : "";
      return `<th class="${c.align === "left" ? "al" : ""}"><button type="button" class="sortBtn ${active ? "sorted" : ""}" data-act="qd-sort:${tableId}:${idx}">${esc(c.label)}${arrow}</button></th>`;
    })
    .join("");
  const sorted = st
    ? [...rowsArr].sort((a, b) => {
        const col = colsSpec[st.col];
        if (!col) return 0;
        const dir = st.dir === "asc" ? 1 : -1;
        const va = col.val(a),
          vb = col.val(b);
        if (typeof va === "number" && typeof vb === "number") return (va - vb) * dir;
        return String(va ?? "").localeCompare(String(vb ?? "")) * dir;
      })
    : rowsArr;

  if (!sorted.length)
    return `<div style="padding:26px 16px;color:var(--dim);font-size:12.5px">${emptyMsg}</div>`;

  const trs = sorted
    .map((item) => {
      const action = rowActFn(item);
      const cls = pickedFn && pickedFn(item) ? "picked" : "";
      const tds = colsSpec
        .map(
          (c, i) =>
            `<td class="${c.align === "left" ? "al" : ""}">${i === 0 ? `<button type="button" class="rowBtn" data-act="${action}">${c.render(item)}</button>` : c.render(item)}</td>`,
        )
        .join("");
      return `<tr data-act="${action}" class="${cls}">${tds}</tr>`;
    })
    .join("");
  return `<div class="qd-tableWrap"><table class="qd-table"><thead><tr>${ths}</tr></thead><tbody>${trs}</tbody></table></div>`;
}

// ─────────────────────────── FORENSIC INSPECTOR ───────────────────────────

function qdKv(label, val) {
  return `<div class="qd-kv"><span>${label}</span><b>${val}</b></div>`;
}

function qdCopyBox(label, text) {
  if (!text) return "";
  return `<div class="qd-secTitle">${label}</div><div class="qd-copyRow"><code>${esc(text)}</code><button type="button" class="qd-copyBtn" data-act="qd-copy:${esc(label)}" data-copy="${esc(text)}">${icon("copy", 12)} Copy</button></div>`;
}

function qdExactRow(label, rationalStr, places = 6) {
  if (rationalStr == null) return qdKv(label, "—");
  const dec = qDec(rationalStr, places);
  if (typeof rationalStr === "string" && rationalStr.includes("/") && rationalStr.length > 20) {
    return `<div class="qd-kv"><span>${label}</span><b>${dec}</b></div><details style="margin:2px 0 6px"><summary style="font:10px var(--mono);color:var(--dim);cursor:pointer">Exact rational (${rationalStr.length} chars)</summary><div class="qd-pre">${esc(rationalStr)}</div></details>`;
  }
  return qdKv(label, `${dec}${typeof rationalStr === "string" && rationalStr.includes("/") ? ` <span style="color:var(--dim)">(${esc(rationalStr)})</span>` : ""}`);
}

function buildInspectorContent() {
  const s = shown;
  const d = activeDecision();
  const key = selection || "overview";
  const sep = key.indexOf(":");
  const kind = sep === -1 ? key : key.slice(0, sep);
  const arg = sep === -1 ? "" : key.slice(sep + 1);

  if (kind === "unit") {
    const u = unitById(arg);
    if (!u) return null;
    const stream =
      u.short === "desk"
        ? "desk"
        : u.short === "capture"
          ? "capture"
          : u.short === "catalog"
            ? "catalog"
            : u.short === "checkpoint"
              ? "checkpoint"
              : u.short.startsWith("recorder")
                ? "recorder"
                : "audit";
    const recent = (s.logs?.[stream] || []).slice(-8);
    return {
      tag: "Systemd Service",
      title: u.short,
      hero: `${u.active} / ${u.sub}`,
      heroSub: u.description || u.id,
      body:
        qdKv("Unit ID", esc(u.id)) +
        qdKv("Restarts", count(u.restarts)) +
        qdKv("PID", u.pid ? count(u.pid) : "—") +
        qdKv("CPU %", u.pcpu != null ? u.pcpu.toFixed(1) + "%" : "—") +
        qdKv("RSS", bytesFmt(u.rssBytes)) +
        qdKv("MemoryMax", bytesFmt(u.memMaxBytes)) +
        qdKv("OOM Score", esc(u.oom || "—")) +
        qdKv("Allowed CPUs", esc(u.allowedCpus || "all")) +
        qdKv("Uptime", dur(u.uptimeSec)) +
        `<div class="qd-secTitle">Recent ${esc(stream)} log</div>` +
        (recent.length ? `<div class="qd-pre">${recent.map(esc).join("\n")}</div>` : "<p style='color:var(--dim)'>No log lines.</p>") +
        `<button type="button" class="qd-actionLink" data-act="qd-jump-log:${stream}">Open in Systems Console →</button>`,
    };
  }

  if (kind === "stage") {
    const pl = s.pipeline || {};
    if (arg === "capture") {
      const r = s.ring || {};
      return {
        tag: "Pipeline Stage 2",
        title: "Capture Ring",
        hero: `${si(r.next)} events`,
        heroSub: r.eventsPerSec != null ? `${si(r.eventsPerSec)} ev/s · ${bytesFmt(r.bytesPerSec)}/s` : "Live shared-memory bus",
        body:
          qdKv("Ring Next", count(r.next || 0)) +
          qdKv("Retained Events", count(r.retainedEvents || 0)) +
          qdKv("Capacity", bytesFmt(r.capacity)) +
          qdKv("Used Bytes", bytesFmt(r.usedBytes)) +
          qdKv("Ledgers / Segments", `${count(s.release?.tapeStats?.ledgers || 0)} / ${count(s.release?.tapeStats?.segments || 0)}`) +
          qdKv("Tape Size", bytesFmt(s.release?.tapeStats?.bytes)) +
          qdKv("Startup Fold", s.release?.captureMeta?.folded_ms != null ? `${s.release.captureMeta.folded_ms} ms` : "—") +
          `<button type="button" class="qd-actionLink" data-act="unit:semarb-capture.service">Inspect Capture Unit →</button>`,
      };
    }
    if (arg === "catalog") {
      return {
        tag: "Pipeline Stage 3",
        title: "Catalog S1",
        hero: pl.catalogReceipt != null ? `Receipt ${count(pl.catalogReceipt)}` : "Syncing",
        heroSub: pl.catalogLagEvents != null ? `Lag −${count(pl.catalogLagEvents)} (${dur(pl.catalogFoldSec)})` : "",
        body:
          qdKv("Ring Head", count(pl.ringNext || 0)) +
          qdKv("Carried Receipt", pl.catalogReceipt != null ? count(pl.catalogReceipt) : "—") +
          qdKv("Event Lag", pl.catalogLagEvents != null ? count(pl.catalogLagEvents) : "—") +
          qdKv("Fold Latency", dur(pl.catalogFoldSec)) +
          `<button type="button" class="qd-actionLink" data-act="unit:semarb-catalog.service">Inspect Catalog Unit →</button>` +
          `<button type="button" class="qd-actionLink" data-act="qd-view:intelligence">Open Intelligence →</button>`,
      };
    }
    if (arg === "decide") {
      return {
        tag: "Pipeline Stage 4",
        title: "Decision Engine",
        hero: pl.decisionCut != null ? `Cut ${count(pl.decisionCut)}` : "No Cut",
        heroSub: pl.decisionLagEvents != null ? `Behind ring by ${count(pl.decisionLagEvents)} events` : "",
        body:
          qdKv("Decide SHA", esc((s.release?.decide || "").slice(0, 12))) +
          qdKv("Buffered Decisions", count((s.decisions || []).length)) +
          `<button type="button" class="qd-actionLink" data-act="unit:semarb-desk.service">Inspect Desk Unit →</button>` +
          `<button type="button" class="qd-actionLink" data-act="qd-view:decisions">Open Decisions →</button>`,
      };
    }
    if (arg === "audit") {
      return {
        tag: "Pipeline Stage 5",
        title: "Custody Order Audit",
        hero: `${pl.auditSupported || 0} / ${pl.auditTotal || 0} supported`,
        heroSub: "Independent order-boundary verification",
        body:
          qdKv("Audited Orders", count(pl.auditTotal || 0)) +
          qdKv("Supported", count(pl.auditSupported || 0)) +
          qdKv("Mismatches", count((pl.auditTotal || 0) - (pl.auditSupported || 0))) +
          `<button type="button" class="qd-actionLink" data-act="qd-jump-audit">View Audit Trail →</button>`,
      };
    }
    if (arg === "recorder") {
      return {
        tag: "Pipeline Stage 6",
        title: "GCS Archiver",
        hero: esc(pl.recorderLastSegment || pl.recorderLastLedger || "Idle"),
        heroSub: `${count(pl.recorderArchivedCount || 0)} files archived`,
        body:
          qdKv("Last Ledger", esc(pl.recorderLastLedger || "—")) +
          qdKv("Last Segment", esc(pl.recorderLastSegment || "—")) +
          qdKv("Archived Files", count(pl.recorderArchivedCount || 0)) +
          `<button type="button" class="qd-actionLink" data-act="qd-jump-log:recorder">View Recorder Logs →</button>`,
      };
    }
    return {
      tag: "Pipeline Stage 1",
      title: "Feeds Universe",
      hero: `${pl.feedsTotal || 0} declared feeds`,
      heroSub: `Acting: ${(s.mandate?.acting || []).join(", ")}`,
      body:
        qdKv("Total Feeds", count(pl.feedsTotal || 0)) +
        qdKv("Deferred Reactive Pins", count(Object.values(s.deferredPins || {}).reduce((a, b) => a + b, 0))) +
        `<button type="button" class="qd-actionLink" data-act="qd-view:universe">Open Universe →</button>`,
    };
  }

  if (kind === "ash-pool") {
    const p = (s.pools || []).find((x) => String(x.id) === arg);
    if (!p) return null;
    return {
      tag: `Cash Pool · ${p.origin}`,
      title: `${p.origin.toUpperCase()} · ${p.asset}`,
      hero: s.balances ? (p.funds != null ? (p.asset === "USD" ? qUsd(p.funds, 4) : qDec(p.funds, 6)) : "—") : "Balances Masked",
      heroSub: `Account ${p.account} · ${p.fundable ? "Fundable" : "Blocked"}`,
      body:
        qdKv("Origin", esc(p.origin)) +
        qdKv("Account Hash", esc(p.account)) +
        qdKv("Asset", esc(p.asset)) +
        (s.balances ? qdExactRow("Exact Balance", p.funds, 6) : qdKv("Balance", "Masked (--balances)")) +
        qdKv("Conservation", esc(p.conservation)) +
        qdKv("Fundable", p.fundable ? "Yes" : "No") +
        qdKv("Funding State", esc(p.fundingStatus || "—")) +
        qdKv("Observation Cut", count(p.cut)) +
        (p.cause ? `<div class="qd-secTitle">Diagnostic Cause</div><div class="qd-pre">${esc(p.cause)}</div>` : ""),
    };
  }

  if (kind === "sel-leg" && d) {
    const [bi, li] = arg.split("-").map(Number);
    const b = d.economics?.selected?.[bi];
    const leg = b?.legs?.[li];
    if (!b || !leg) return null;
    const auth = (d.authorizations || []).find((a) => a.alternative === b.column);
    const sent = auth ? (d.sent || []).find((x) => x.id === auth.client_order_id) : null;
    return {
      tag: `Selected Leg · Column #${b.column}`,
      title: leg.listing,
      hero: `${(leg.closing ? "CLOSE " : "OPEN ") + (leg.buys ? "BUY" : "SELL")} ${qDec(leg.quantity, 2)} @ ${qDec(leg.limit, 4)}`,
      heroSub: sent ? sent.reply : "Not submitted",
      body:
        qdKv("Venue", esc(leg.origin)) +
        qdExactRow("Quantity", leg.quantity, 4) +
        qdExactRow("Limit Price", leg.limit, 6) +
        qdKv("Exposure Window", dur(b.exposureSeconds)) +
        qdKv("Credit Due", dur(b.creditDueSeconds)) +
        qdKv("Filled Release τ", dur(b.filledReleaseSeconds)) +
        qdKv("Expires Mono ns", auth ? count(auth.expires_monotonic_ns) : "—") +
        qdCopyBox("Client Order ID", auth?.client_order_id) +
        qdCopyBox("Request SHA-256", auth?.request_sha256),
    };
  }

  if (kind === "audit") {
    const a = (s.audit || [])[Number(arg)];
    if (!a) return null;
    return {
      tag: `Order Boundary Audit · ${a.origin}`,
      title: a.clientOrderId,
      hero: a.reason ? "Audit Mismatch" : a.verdict.toUpperCase(),
      heroSub: `Intent cut ${count(a.intent)} · account ${a.account}`,
      body:
        qdKv("Venue", esc(a.origin)) +
        qdKv("Account Hash", esc(a.account)) +
        qdKv("Intent Cut", count(a.intent)) +
        qdKv("Verdict", esc(a.verdict)) +
        qdCopyBox("Client Order ID", a.clientOrderId) +
        (a.reason ? `<div class="qd-secTitle">Audit Finding</div><div class="qd-pre">${esc(a.reason)}</div>` : "<p style='color:var(--muted)'>Custody boundary confirmed this order against its decision chain.</p>"),
    };
  }

  if (kind === "pending") {
    const p = (s.state?.pendingOrders || []).find((x) => x.clientOrderId === arg);
    if (!p) return null;
    return {
      tag: `Pending Order · ${p.sleeve}`,
      title: p.listing,
      hero: `${p.isBuy ? "BUY" : "SELL"} ${p.remainingQty} @ ${p.limit}`,
      heroSub: `${p.origin} · account ${p.account}`,
      body:
        qdKv("Venue", esc(p.origin)) +
        qdKv("Sleeve", esc(p.sleeve)) +
        qdKv("Short Leg", p.isShortLeg ? "Yes" : "No") +
        qdKv("Predicted Return", p.predictedReturn != null ? (Number(p.predictedReturn) * 100).toFixed(4) + "%" : "—") +
        qdCopyBox("Client Order ID", p.clientOrderId),
    };
  }

  if (kind === "refusal" && d) {
    const r = (d.refusals || [])[Number(arg)];
    if (!r) return null;
    return {
      tag: `Refusal · ${r.bucket.toUpperCase()}`,
      title: r.bucket === "economic" ? "Economic Rejection" : r.bucket === "input" ? "Missing Input / Terms" : "Runtime Block",
      hero: `${count(r.count)} occurrences`,
      heroSub: `Decision cut ${count(d.cut)}`,
      body:
        `<div class="qd-pre">${esc(r.reason)}</div>` +
        `<p style="color:var(--muted);line-height:1.55">${
          r.bucket === "economic"
            ? "Priced cleanly by the model and rejected because expected after-cost growth did not beat holding."
            : r.bucket === "input"
              ? "Fixable upstream acquisition, pool fundability, or venue-terms coverage gap."
              : "Operational / runtime fault preventing qualified execution."
        }</p>`,
    };
  }

  if (kind === "stratum") {
    const r = (s.state?.rewards || [])[Number(arg)];
    if (!r) return null;
    return {
      tag: `Empirical Reward Stratum · ${r.origin}`,
      title: `Octave ${r.octave} · Tier ${r.spread_tier ?? "—"}`,
      hero: `${count(r.windows)} windows · ${count(r.filled)} filled`,
      heroSub: `${r.buy ? "Buy" : "Sell"} · ${r.tail_price ? "Tail price" : "Interior"}`,
      body:
        qdKv("Origin", esc(r.origin)) +
        qdKv("First Period", count(r.first)) +
        qdKv("Observed Windows", count(r.windows)) +
        qdKv("Filled Windows", count(r.filled)) +
        qdKv("Retained Units", count(r.retained)),
    };
  }

  if (kind === "feed") {
    const f = (s.feeds || []).find((x) => x.origin === arg);
    if (!f) return null;
    return {
      tag: `${f.role} Feed`,
      title: f.origin.toUpperCase(),
      hero: f.pools ? `${f.fundablePools} / ${f.pools} pools fundable` : f.authenticated ? "Signed Feed" : "Public Stream",
      heroSub: f.host || "Declared manifest endpoints",
      body:
        qdKv("Role", esc(f.role)) +
        qdKv("Authenticated", f.authenticated ? "Yes" : "No") +
        qdKv("Standing Mandate", f.acting ? "Acting" : "No") +
        qdKv("Deferred Reactive Pins", count(f.deferredPins)) +
        qdKv("Decision Refusals", count(f.refusals)) +
        (f.lastWarning ? `<div class="qd-secTitle">Latest Warning</div><div class="qd-pre">${esc(f.lastWarning)}</div>` : "") +
        `<button type="button" class="qd-actionLink" data-act="qd-venue:${esc(f.origin)}">Filter Desk to ${esc(f.origin)} →</button>`,
    };
  }

  if (kind === "core") {
    const c = Number(arg);
    const ncpu = s.hostMetrics?.ncpu || 24;
    const sibling = c < ncpu / 2 ? c + ncpu / 2 : c - ncpu / 2;
    const roles = (s.release?.threadCpus || []).filter((b) => (b.cpus || []).includes(c)).map((b) => b.role);
    return {
      tag: "CPU Topology",
      title: `Core C${c}`,
      hero: roles.length ? roles.join(", ") : "Unpinned (Decide / Catalog / OS)",
      heroSub: `SMT sibling: C${sibling}`,
      body:
        qdKv("Logical CPU", `C${c}`) +
        qdKv("SMT Sibling", `C${sibling}`) +
        qdKv("Capture Threads", esc(roles.join(", ") || "None")),
    };
  }

  if (kind === "alert") {
    const a = (s.alerts || [])[Number(arg)];
    if (!a) return null;
    return {
      tag: `Active Blocker · ${a.severity.toUpperCase()}`,
      title: a.title,
      hero: a.metric,
      heroSub: a.code,
      body:
        `<div class="qd-pre">${esc(a.subtitle)}</div>` +
        (a.action ? `<button type="button" class="qd-actionLink" data-act="${esc(a.action)}">Inspect Root Source →</button>` : ""),
    };
  }

  // Default: Decision & Mandate Forensic Report
  return {
    tag: "Decision Forensics",
    title: d ? `Cut ${count(d.cut)}` : "Desk Overview",
    hero: d ? `${d.acts.length} acts · ${esc(d.tier || "hold")}` : "Synchronizing",
    heroSub: d ? `${time(d.at)} UTC · ${dur(d.timing?.total)} compute` : "",
    body:
      (d
        ? qdKv("Recorded", esc(d.recorded || "—")) +
          qdKv("Visible Cash", s.balances ? qUsd(d.cash, 4) : "Masked (--balances)") +
          qdKv("Scopes / Columns", `${count(d.scopes)} / ${count(d.columnsTotal)}`) +
          qdKv("Credal Rows", count(d.credalRows)) +
          qdKv("Orders Sent", `${d.sent.filter((x) => x.ok).length} / ${d.sent.length} ok`) +
          qdExactRow("Same-Law Lower", d.sameLawLower, 6) +
          qdExactRow("Chosen Lower", d.chosen?.lower, 6) +
          qdExactRow("Chosen Upper", d.chosen?.upper, 6) +
          qdExactRow("Portfolio Upper", d.portfolioUpper, 4) +
          qdCopyBox("Menu SHA-256", d.menu) +
          qdCopyBox("Chain SHA-256", d.chain)
        : "") +
      `<div class="qd-secTitle">Host & Tape Provenance</div>` +
      qdKv("Host", esc(s.host || "probe-2")) +
      qdKv("Release SHA", esc((s.release?.current || "").slice(0, 12))) +
      qdCopyBox("Snapshot Digest", s.digest),
  };
}

function renderInspector() {
  const res = buildInspectorContent();
  if (!res) {
    selection = null;
    return renderInspector();
  }
  return `<div class="qd-inspHead">
      <h2>${esc(res.title)}</h2>
      <button type="button" class="qd-iconBtn" data-act="qd-insp-wide" title="${qd.inspectorWide ? "Narrow inspector" : "Widen inspector"}" aria-label="Resize inspector">${icon(qd.inspectorWide ? "shrink" : "expand", 14)}</button>
      <button type="button" class="qd-iconBtn" data-act="dismiss" title="Close inspector (Esc)" aria-label="Close inspector">${icon("close", 15)}</button>
    </div>
    <div class="qd-inspBody">
      <span class="qd-inspTag">${esc(res.tag)}</span>
      <div class="qd-inspHero"><strong>${esc(res.hero)}</strong>${res.heroSub ? `<small>${esc(res.heroSub)}</small>` : ""}</div>
      ${res.body}
    </div>`;
}

// ─────────────────────────── INTERACTIVE PIXEL-EXACT CHART ENGINE ───────────────────────────

let _chartRO = null;
function bindChartInteractions() {
  const stage = $("#qdDecChartStage");
  const svg = $("#qdDecChartSvg");
  const tip = $("#qdDecTip");
  const decs = shown?.decisions || [];
  if (!stage || !svg || !tip || !decs.length) return;

  const drawSvg = () => {
    const W = Math.max(260, Math.round(stage.clientWidth));
    const H = Math.max(170, Math.round(stage.clientHeight));
    const padL = 46,
      padR = 14,
      padT = 16,
      padB = 24;
    const dIdx = activeDecisionIndex();
    const metricFn =
      qd.decMetric === "scopes"
        ? (x) => x.scopes || 0
        : qd.decMetric === "acts"
          ? (x) => x.acts?.length || 0
          : (x) => x.columnsTotal || 0;
    const secFn =
      qd.decMetric === "scopes"
        ? (x) => x.credalRows || 0
        : qd.decMetric === "acts"
          ? (x) => x.sent?.length || 0
          : (x) => x.timing?.total || 0;
    const max1 = Math.max(1, ...decs.map(metricFn));
    const max2 = Math.max(0.5, ...decs.map(secFn));
    const dx = (i) =>
      decs.length === 1 ? W - padR - 12 : padL + (i * (W - padL - padR)) / (decs.length - 1);
    const dy1 = (v) => padT + ((H - padT - padB) * (max1 - v)) / max1;
    const dy2 = (v) => padT + ((H - padT - padB) * (max2 - v)) / max2;

    const path1 = decs.map((x, i) => `${i ? "L" : "M"}${dx(i).toFixed(1)} ${dy1(metricFn(x)).toFixed(1)}`).join(" ");
    const area1 = `${path1} L${dx(decs.length - 1).toFixed(1)} ${(H - padB).toFixed(1)} L${dx(0).toFixed(1)} ${(H - padB).toFixed(1)} Z`;
    const path2 = decs.map((x, i) => `${i ? "L" : "M"}${dx(i).toFixed(1)} ${dy2(secFn(x)).toFixed(1)}`).join(" ");
    const selX = dx(dIdx).toFixed(1);
    const dots = decs
      .map((x, i) => {
        const cx = dx(i).toFixed(1);
        const cy = dy1(metricFn(x)).toFixed(1);
        const isSel = i === dIdx;
        const hasActs = (x.acts || []).length > 0;
        const r = isSel ? 5 : hasActs ? 3.5 : 2;
        const fill = isSel ? "var(--focus)" : hasActs ? "var(--gain)" : "var(--estimate)";
        return `<circle data-act="pick-dec:${i}" cx="${cx}" cy="${cy}" r="${r}" fill="${fill}" stroke="${isSel ? "var(--ink)" : "none"}" stroke-width="1.5" style="cursor:pointer"/>`;
      })
      .join("");

    svg.setAttribute("viewBox", `0 0 ${W} ${H}`);
    svg.innerHTML = `<defs><linearGradient id="qdArea" x1="0" y1="0" x2="0" y2="1"><stop offset="0%" stop-color="var(--estimate)" stop-opacity="0.22"/><stop offset="100%" stop-color="var(--estimate)" stop-opacity="0"/></linearGradient></defs>
      <path d="M${padL} ${padT}H${W - padR}M${padL} ${((padT + H - padB) / 2).toFixed(1)}H${W - padR}M${padL} ${H - padB}H${W - padR}" stroke="var(--line)" stroke-dasharray="3 4"/>
      <line x1="${selX}" y1="${padT}" x2="${selX}" y2="${H - padB}" stroke="var(--focus)" stroke-dasharray="2 3" opacity="0.32"/>
      <text x="${padL - 8}" y="${padT + 4}" text-anchor="end">${si(max1)}</text>
      <text x="${padL - 8}" y="${((padT + H - padB) / 2 + 4).toFixed(1)}" text-anchor="end">${si(max1 / 2)}</text>
      <text x="${padL - 8}" y="${H - padB + 4}" text-anchor="end">0</text>
      <path d="${area1}" fill="url(#qdArea)"/>
      <path d="${path2}" fill="none" stroke="var(--prior)" stroke-width="1.5" stroke-dasharray="4 3.5" opacity="0.85"/>
      <path d="${path1}" fill="none" stroke="var(--estimate)" stroke-width="2" stroke-linejoin="round"/>
      ${dots}
      <g id="qdCrosshair"></g>
      <text x="${padL}" y="${H - 6}">${time(decs[0].at)} UTC</text>
      <text x="${W - padR}" y="${H - 6}" text-anchor="end">${time(decs[decs.length - 1].at)} UTC</text>`;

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
      const y = dy1(metricFn(item));
      const cross = $("#qdCrosshair");
      if (cross) {
        cross.innerHTML = `<line x1="${x.toFixed(1)}" y1="${padT}" x2="${x.toFixed(1)}" y2="${H - padB}" stroke="var(--focus)" stroke-dasharray="3 3" opacity="0.8"/><circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="7" fill="var(--focus)" opacity="0.22"/><circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="4" fill="var(--focus)" stroke="var(--base)" stroke-width="1.5"/>`;
      }
      tip.innerHTML = `<strong>Cut ${count(item.cut)} · ${time(item.at)} UTC</strong>
        <div class="trow"><span>Columns</span><b>${count(item.columnsTotal)}</b></div>
        <div class="trow"><span>Scopes</span><b>${count(item.scopes)}</b></div>
        <div class="trow"><span>Acts / Sent</span><b>${item.acts.length} / ${item.sent.length}</b></div>
        <div class="trow"><span>Compute</span><b>${dur(item.timing.total)}</b></div>`;
      const leftPct = (x / W) * 100;
      tip.style.left = leftPct > 60 ? "auto" : `calc(${leftPct.toFixed(1)}% + 14px)`;
      tip.style.right = leftPct > 60 ? `calc(${(100 - leftPct).toFixed(1)}% + 14px)` : "auto";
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

  drawSvg();
  if (_chartRO) _chartRO.disconnect();
  _chartRO = new ResizeObserver(drawSvg);
  _chartRO.observe(stage);
}

// ─────────────────────────── RENDER ENTRYPOINT ───────────────────────────

function renderAshburnDesk() {
  ensureDeskShell();
  const shell = $("#deskShell");
  shell.classList.toggle("rail-compact", qd.railCompact);
  const bodyEl = $("#qdBody");
  bodyEl.classList.toggle("inspector-open", qd.inspectorOpen);
  bodyEl.classList.toggle("inspector-wide", qd.inspectorOpen && qd.inspectorWide);

  patchNode("qdRail", renderRail());
  patchNode("qdTopbar", renderTopbar());

  const workspaceHtml = {
    overview: renderOverview,
    decisions: renderDecisions,
    capital: renderCapital,
    intelligence: renderIntelligence,
    universe: renderUniverse,
    systems: renderSystems,
  }[qd.view]();

  patchNode("qdCanvas", workspaceHtml);
  if (qd.inspectorOpen) patchNode("qdInspector", renderInspector());
  patchNode("qdFooter", renderFooter());

  // Sync palette swatch button inside #qdTopbar and mount interactive SVG charts
  applyTheme(layout.theme);
  if (qd.view === "overview") mountOverviewDynamicsChart();
  if (qd.view === "decisions") mountDecisionVisuals();
  if (qd.view === "universe") mountUniverseConstellation();
}

// ─────────────────────────── SPOTLIGHT COMMAND PALETTE ───────────────────────────

function ashSearch() {
  const s = shown;
  const items = [
    ...QD_VIEWS.map((v) => ["qd-view:" + v.id, v.label, `Workspace · ${v.key}`]),
    ["qd-venue:", "All Venues (Clear filter)", "Filter · 0"],
    ...(s.units || []).map((u) => ["unit:" + u.id, `${u.short} · ${u.active}/${u.sub}`, "Systemd"]),
    ...(s.feeds || []).map((f) => ["feed:" + f.origin, `${f.origin} · ${f.role}`, "Feed"]),
    ...(s.pools || []).map((p) => ["ash-pool:" + p.id, `${p.origin} ${p.asset} (${p.account})`, "Pool"]),
    ...(s.alerts || []).map((a, i) => ["alert:" + i, `${a.title} · ${a.metric}`, "Blocker"]),
    ...(activeDecision()?.refusals || []).slice(0, 20).map((r, i) => ["refusal:" + i, r.reason, "Refusal"]),
  ];
  showDialog(
    "Quant Desk · Command Palette",
    "Jump anywhere",
    `<input autofocus type="search" aria-label="Command palette" placeholder="Workspace, venue, unit, pool, blocker or refusal…"><div id="results"></div>`,
  );
  const input = $("#sheet input");
  let activeIdx = 0;
  let currentMatches = [];

  function drawList() {
    $("#results").innerHTML =
      currentMatches
        .slice(0, 32)
        .map(([id, label, kind], idx) =>
          route(
            id,
            `<span>${esc(label)}</span>${lab(esc(kind))}`,
            "listitem" + (idx === activeIdx ? " picked" : ""),
          ),
        )
        .join("") || "<p>No matches in scope</p>";
  }

  input.oninput = () => {
    const term = input.value.toLowerCase().trim();
    currentMatches = items.filter(([, name, kind]) =>
      (name + " " + kind).toLowerCase().includes(term),
    );
    activeIdx = 0;
    drawList();
  };
  input.oninput();
  input.onkeydown = (e) => {
    if (e.key === "ArrowDown") {
      e.preventDefault();
      activeIdx = Math.min(Math.min(31, currentMatches.length - 1), activeIdx + 1);
      drawList();
    } else if (e.key === "ArrowUp") {
      e.preventDefault();
      activeIdx = Math.max(0, activeIdx - 1);
      drawList();
    } else if (e.key === "Enter") {
      e.preventDefault();
      const target = currentMatches[activeIdx];
      if (target) act(target[0]);
    }
  };
  input.focus();
}

function exportSnapshotJson() {
  if (!shown) return;
  const blob = new Blob([JSON.stringify(shown, null, 2)], { type: "application/json" });
  const href = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = href;
  a.download = `semarb-desk-cut-${shown.cut || "snapshot"}.json`;
  document.body.append(a);
  a.click();
  a.remove();
  setTimeout(() => URL.revokeObjectURL(href), 2000);
  showToast(`Exported cut ${shown.cut}`);
}

// Handle Ashburn-specific actions cleanly; returns true if handled.
function handleAshburnAction(key, targetEl) {
  const sep = key.indexOf(":");
  const name = sep === -1 ? key : key.slice(0, sep);
  const v = sep === -1 ? "" : key.slice(sep + 1);

  switch (name) {
    case "qd-view":
      qd.view = v;
      qd.filter = "";
      saveQdPrefs();
      renderAshburnDesk();
      if ($("#qdCanvas")) $("#qdCanvas").scrollTop = 0;
      return true;
    case "qd-rail":
      qd.railCompact = !qd.railCompact;
      saveQdPrefs();
      renderAshburnDesk();
      return true;
    case "qd-toggle-insp":
      qd.inspectorOpen = !qd.inspectorOpen;
      renderAshburnDesk();
      return true;
    case "qd-insp-wide":
      qd.inspectorWide = !qd.inspectorWide;
      renderAshburnDesk();
      return true;
    case "qd-venue":
      qd.venue = v;
      renderAshburnDesk();
      showToast(v ? `Filtered to ${v.toUpperCase()}` : "Showing all venues");
      return true;
    case "qd-pulse-mode":
      qd.pulseMode = v;
      renderAshburnDesk();
      return true;
    case "qd-strata-metric":
      qd.strataMetric = v;
      renderAshburnDesk();
      return true;
    case "qd-dec-metric":
      qd.decMetric = v;
      renderAshburnDesk();
      return true;
    case "qd-dec-sub":
      qd.decSub = v;
      qd.filter = "";
      renderAshburnDesk();
      return true;
    case "qd-cap-sub":
      qd.capSub = v;
      qd.filter = "";
      renderAshburnDesk();
      return true;
    case "qd-intel-mode":
      qd.intelMode = v;
      renderAshburnDesk();
      return true;
    case "qd-uni-grp":
      qd.uniGroup = v;
      renderAshburnDesk();
      return true;
    case "qd-uni-mode":
      qd.uniMode = v;
      renderAshburnDesk();
      return true;
    case "qd-log-stream":
      qd.logStream = v;
      renderAshburnDesk();
      return true;
    case "qd-log-err":
      qd.logErrorsOnly = !qd.logErrorsOnly;
      renderAshburnDesk();
      return true;
    case "qd-jump-log":
      qd.view = "systems";
      qd.logStream = v || "all";
      qd.inspectorOpen = false;
      saveQdPrefs();
      renderAshburnDesk();
      return true;
    case "qd-jump-audit":
      qd.view = "capital";
      qd.capSub = "audit";
      qd.inspectorOpen = false;
      saveQdPrefs();
      renderAshburnDesk();
      return true;
    case "qd-copy":
      copyText(targetEl?.dataset?.copy || "", v || "Value");
      return true;
    case "qd-sort": {
      const [tid, cidStr] = v.split(":");
      const cid = Number(cidStr);
      const cur = qd.sort[tid];
      qd.sort[tid] =
        cur && cur.col === cid
          ? { col: cid, dir: cur.dir === "asc" ? "desc" : "asc" }
          : { col: cid, dir: "desc" };
      renderAshburnDesk();
      return true;
    }
    case "qd-pause":
      freeze();
      renderAshburnDesk();
      showToast("Live updates paused · press End or Space to resume");
      return true;
    case "inspect-dec":
      selection = "overview";
      qd.inspectorOpen = true;
      renderAshburnDesk();
      return true;
    case "pick-dec": {
      const idx = Number(v);
      const already = activeDecisionIndex() === idx;
      qd.decIdx = idx;
      if (already) {
        selection = "overview";
        qd.inspectorOpen = true;
      }
      renderAshburnDesk();
      return true;
    }
    // Map legacy alert action codes seamlessly onto the 6 workspaces
    case "tab":
      if (v === "1") {
        qd.view = "decisions";
        qd.decSub = "selected";
      } else if (v === "2") {
        qd.view = "capital";
        qd.capSub = "pools";
      } else if (v === "3") {
        qd.view = "capital";
        qd.capSub = "audit";
      } else if (v === "5") {
        qd.view = "intelligence";
      } else {
        qd.view = "decisions";
      }
      qd.inspectorOpen = false;
      saveQdPrefs();
      renderAshburnDesk();
      return true;
    case "lens":
      qd.view = ["decisions", "decisions", "capital", "intelligence", "systems"][Number(v)] || "overview";
      qd.inspectorOpen = false;
      saveQdPrefs();
      renderAshburnDesk();
      return true;
    case "decision":
      qd.view = "decisions";
      qd.decIdx = Number(v);
      selection = "overview";
      qd.inspectorOpen = true;
      saveQdPrefs();
      renderAshburnDesk();
      return true;
    default:
      selection = key;
      qd.inspectorOpen = true;
      renderAshburnDesk();
      return true;
  }
}
