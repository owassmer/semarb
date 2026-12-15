// Read-only Ashburn desk. Display preferences never include telemetry.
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

// Sort financial columns by exact cross products, even if both amounts round
// to the same display precision. Pending-order values may also be decimals.
function orderValue(value) {
  const q = parseQ(value);
  if (q) return q;
  if (value == null || value === "") return null;
  const match = String(value).match(/^(-?\d+)(?:\.(\d+))?(?:e([+-]?\d+))?$/i);
  if (!match) return null;
  const digits = match[2] || "";
  const n = BigInt(match[1] + digits);
  const scale = digits.length - Number(match[3] || 0);
  if (Math.abs(scale) > 1000) return null;
  return scale < 0
    ? [n * 10n ** BigInt(-scale), 1n]
    : [n, 10n ** BigInt(scale)];
}

function predictedReturn(v) {
  const q = orderValue(v);
  return q ? qDec(`${q[0] * 100n}/${q[1]}`, 4) + "%" : "—";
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
    if (pq) v = Number(pq[0]) / Number(pq[1]);
  }
  if (!Number.isFinite(v) || v < 0) return "—";
  if (v > 0 && v < 0.001) return fmt.format(v * 1e6) + "µs";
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
  return qd.decIdx >= 0 && qd.decIdx < list.length
    ? qd.decIdx
    : list.length - 1;
}

function unitById(id) {
  return (shown?.units || []).find((u) => u.id === id) || null;
}

function sumVenueUsd(pools) {
  let num = 0n,
    den = 1n,
    has = false;
  for (const p of pools) {
    if (p.asset !== "USD" || !p.fundable || !p.conserved || p.funds == null)
      continue;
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

// Keep controls mounted during a poll. A replaced select closes its native
// picker and a replaced range loses pointer capture halfway through a drag.
function ensureDeskShell() {
  if ($("#deskShell")) return;
  const shell = document.createElement("div");
  shell.id = "deskShell";
  shell.innerHTML = `<div id="qdRail" class="qd-rail"></div>
    <div class="qd-mainCol">
      <div id="qdTopbar" class="qd-topbar" role="banner"></div>
      <div id="qdBody" class="qd-body">
        <div id="qdCanvas" class="qd-canvas" role="main" aria-labelledby="qdHeading" tabindex="-1"></div>
        <div id="qdInspector" class="qd-inspector" role="complementary" aria-label="Inspector"></div>
      </div>
      <div id="qdFooter" class="qd-footer" role="contentinfo"></div>
    </div>
    <div id="qdToast" role="status" aria-live="polite"></div>`;
  $("#app").append(shell);
}

// Markup is cached before SVG hydration. Comparing serialized DOM instead
// would invalidate every chart, search input and open disclosure each tick.
const lastMarkup = new WeakMap();
function patchNode(id, html, mount, reset = false) {
  const node = $("#" + id);
  if (!node || (!reset && lastMarkup.get(node) === html)) return;
  const active = node.contains(document.activeElement)
    ? document.activeElement
    : null;
  const editable = active?.id === "qdFilterInput";
  const range = editable && [active.selectionStart, active.selectionEnd];
  const scrollers =
    ".qd-tableWrap,.qd-inspBody,.qd-logBox,.qd-triageList,.qd-nav,.qd-seg";
  const offsets = reset
    ? []
    : [...node.querySelectorAll(scrollers)].map((el) => [
        el.scrollLeft,
        el.scrollTop,
      ]);
  const open = reset
    ? []
    : [...node.querySelectorAll("details")].map((el) => el.open);
  const scrollTop = reset ? 0 : node.scrollTop;
  if (id === "qdCanvas") disposeVisuals(node);
  node.innerHTML = html;
  mount?.();
  lastMarkup.set(node, html);
  node.querySelectorAll("details").forEach((el, i) => {
    if (open[i]) el.open = true;
  });
  node.querySelectorAll(scrollers).forEach((el, i) => {
    if (offsets[i]) el.scrollTo(...offsets[i]);
  });
  node.scrollTop = scrollTop;
  if (!active || reset) return;
  const replacement = active.id
    ? document.getElementById(active.id)
    : [...node.querySelectorAll("[data-act]")].find(
        (el) =>
          el.tagName === active.tagName &&
          el.dataset.act === active.dataset?.act,
      );
  replacement?.focus({ preventScroll: true });
  if (editable && replacement) replacement.setSelectionRange(...range);
}

function renderRail() {
  const alerts = shown.alerts || [];
  const nav = (v) => {
    const countBadge =
      v.id === "overview" && alerts.length
        ? `<span class="qd-navCount ${alerts.some((a) => a.severity === "critical") ? "crit" : ""}">${alerts.length}</span>`
        : `<kbd class="qd-navKey">${v.key}</kbd>`;
    return `<button class="qd-navBtn" data-act="qd-view:${v.id}" aria-current="${qd.view === v.id ? "page" : "false"}" title="${v.label} (${v.key})" aria-label="${v.label}" aria-keyshortcuts="${v.key}">${icon(v.icon, 17)}<span class="qd-navLabel">${v.label}</span>${countBadge}</button>`;
  };
  const acting = shown.mandate?.acting || [];
  return `<div class="qd-brandRow">
      <div class="qd-brandMark">${logo}<div class="qd-brandTitle"><strong>SemArb</strong></div></div>
      <button class="qd-iconBtn qd-railToggle" data-act="qd-rail" title="Collapse sidebar (b)" aria-label="Collapse sidebar">${icon("sidebar", 16)}</button>
    </div>
    <nav class="qd-nav" aria-label="Workspaces">
      <div class="qd-navGroupLabel">Trading desk</div>${QD_VIEWS.slice(0, 4).map(nav).join("")}
      <div class="qd-navGroupLabel">Infrastructure</div>${QD_VIEWS.slice(4).map(nav).join("")}
    </nav>
    <div class="qd-railFoot">
      ${acting.length ? `<div class="qd-mandateCard qd-railMeta"><div class="top">${icon("shield", 14)} Acting venues</div><small>${acting.map(esc).join(" · ")}</small></div>` : ""}
      <button class="qd-railLink qd-expand" data-act="qd-rail" title="Expand sidebar (b)" aria-label="Expand sidebar">${icon("sidebar", 16)}</button>
      <a class="qd-railLink" href="lab" target="_blank" rel="noopener" aria-label="Open Scenario Lab" title="Open Scenario Lab in a new tab">${icon("wave", 16)}<span class="qd-railFootText">Scenario Lab</span>${icon("open", 13)}</a>
      <button class="qd-railLink" data-act="help" title="Keyboard shortcuts (?)" aria-label="Keyboard shortcuts">${icon("keys", 16)}<span class="qd-railFootText">Shortcuts</span></button>
    </div>`;
}

function renderTopbar() {
  const view = QD_VIEWS.find((v) => v.id === qd.view);
  const origins = new Set(
    [
      ...(shown.feeds || []),
      ...(shown.pools || []),
      ...(shown.audit || []),
      ...(shown.state?.pendingOrders || []),
      ...(shown.state?.rewards || []),
      ...(activeDecision()?.economics?.selected || []).flatMap((b) => b.legs),
    ]
      .map((item) => item.origin)
      .filter(Boolean),
  );
  if (qd.venue) origins.add(qd.venue);
  const options = [...origins]
    .sort()
    .map(
      (o) =>
        `<option value="${esc(o)}"${qd.venue === o ? " selected" : ""}>${esc(o.toUpperCase())}</option>`,
    )
    .join("");
  return `<h1 class="qd-pageTitle" id="qdHeading">${view.label}</h1>
    <div class="qd-pageHead">
      <select id="qdVenueSelect" class="qd-venueSelect ${qd.venue ? "filtered" : ""}" aria-label="Filter venue records" title="Filter venue records. Desk totals and alerts always cover the full desk.">
        <option value="">All venues</option>${options}
      </select>
      ${qd.venue ? `<button class="qd-iconBtn qd-clearVenue" data-act="qd-venue:" title="All venues (0)" aria-label="Clear venue filter">${icon("close", 15)}</button>` : ""}
    </div>
    <button class="qd-searchBtn" data-act="search" aria-label="Search workstation" title="Search (/)">${icon("search", 16)}<span>Search desk</span><kbd>/</kbd></button>
    <div class="qd-topRight">
      <button class="qd-livePill" type="button" id="qdStatus"><i class="qd-pulseDot"></i><span></span></button>
      <button class="qd-iconBtn" data-act="qd-toggle-insp" aria-pressed="${qd.inspectorOpen}" title="Inspector (i)" aria-label="Toggle inspector">${icon("inspector", 17)}</button>
      <button class="qd-iconBtn" data-act="color" title="Color palette" aria-label="Palette"></button>
      <button class="qd-iconBtn" data-act="monitor" title="Open linked display" aria-label="Linked display">${icon("desk", 17)}</button>
      <button class="qd-iconBtn" data-act="export" title="Export snapshot" aria-label="Export snapshot">${icon("download", 17)}</button>
      <button class="qd-iconBtn qd-more" data-act="qd-tools" title="Desk tools" aria-label="Desk tools">${icon("grid", 17)}</button>
    </div>`;
}

function renderFooter() {
  const tape = (shown.release?.tape || "").split("/").pop();
  const source = [shown.host, shown.release?.current?.slice(0, 8), tape]
    .filter(Boolean)
    .join(" · ");
  return `<span class="qd-readOnly">${icon("lock", 12)} Read only</span>
    <span class="qd-footTape" title="${esc(source)}">${esc(source)}</span>
    ${
      phase === "Snapshot"
        ? ""
        : `<div class="qd-history">
      <button class="qd-iconBtn" data-act="prev" title="Previous sample ([)" aria-label="Previous observation">${icon("prev", 16)}</button>
      <input type="range" id="qdTimeline" aria-label="Session timeline">
      <button class="qd-iconBtn" data-act="next" title="Next sample (])" aria-label="Next observation">${icon("next", 16)}</button>
      <button class="qd-footBtn warn" data-act="latest" hidden>Resume</button>
    </div>`
    }
    <span class="qd-footWin"></span>
    <span class="qd-privacy ${shown.balances ? "alert" : ""}" title="${shown.balances ? "Private balances are visible" : "Balances withheld by the observer"}">${shown.balances ? "Private" : "Masked"}</span>`;
}

function updateAshburnStatus() {
  const el = $("#qdStatus");
  if (!el || !shown) return;
  const age = serverAge(shown.at);
  const snap = phase === "Snapshot";
  const problem = failedRead
    ? "Read failed"
    : snap
      ? ""
      : phase !== "Following"
        ? phase
        : !following
          ? ""
          : age < 0
            ? "Clock mismatch"
            : age > 60
              ? "Stale"
              : "";
  const state =
    problem ||
    (snap
      ? "Snapshot"
      : !following
        ? "Paused"
        : shown.id !== head
          ? "Updating"
          : "Live");
  const status = problem ? "issue" : state;
  const act = snap ? "" : following ? "qd-pause" : "latest";
  const title = snap
    ? "Offline snapshot"
    : (following ? "Pause" : "Resume") + " updates (Space)";
  if (el.dataset.state !== status) el.dataset.state = status;
  if (el.disabled !== snap) el.disabled = snap;
  if (el.dataset.act !== act) el.dataset.act = act;
  if (el.title !== title) el.title = title;
  const label =
    state === "Live" || state === "Stale" ? `${state} · ${age}s` : state;
  if (el.lastElementChild.textContent !== label)
    el.lastElementChild.textContent = label;
  // Keep the range input mounted while the operator drags through samples.
  const stamp = $(".qd-footWin");
  const when = `${date(shown.at)} ${time(shown.at)} UTC`;
  if (stamp.title !== when) {
    stamp.title = when;
    stamp.innerHTML = `<span>${date(shown.at)} </span>${time(shown.at)} UTC`;
  }
  const line = $("#qdTimeline");
  if (!line) return;
  if (line.min !== String(earliest)) line.min = earliest;
  if (line.max !== String(head)) line.max = head;
  if (line.value !== String(cursor || head)) line.value = cursor || head;
  const text = `Sample ${line.value} of ${head}`;
  if (line.getAttribute("aria-valuetext") !== text)
    line.setAttribute("aria-valuetext", text);
  line.toggleAttribute("disabled", metadata.length < 2);
  $("#qdFooter [data-act=prev]").toggleAttribute(
    "disabled",
    (cursor || head) <= earliest,
  );
  $("#qdFooter [data-act=next]").toggleAttribute(
    "disabled",
    (cursor || head) >= head,
  );
  $("#qdFooter [data-act=latest]").toggleAttribute("hidden", following);
}

function serviceState(unit) {
  if (!unit) return ["", "No status"];
  const fault = unit.active === "failed" || unit.sub === "auto-restart";
  const running = unit.active === "active" && unit.sub === "running";
  return [fault ? "crit" : running ? "ok" : "warn", unit.sub || unit.active];
}

function renderOverview() {
  const s = shown;
  const br = s.bankroll;
  const pl = s.pipeline;
  const d = s.decisions.at(-1);
  const ring = s.ring;
  const desk = unitById("semarb-desk.service");
  const cap = unitById("semarb-capture.service");
  const catalog = unitById("semarb-catalog.service");
  const archive = s.units.find((u) => u.id.startsWith("semarb-recorder@"));
  const alerts = s.alerts;
  const critical = alerts.filter((a) => a.severity === "critical").length;
  const s1 = d?.systemOne;
  const money = s.balances && br.usdFundablePools > 0;
  const lag = pl.catalogLagEvents;
  const rate = ring?.eventsPerSec;
  const lagWarning = alerts.some((a) => a.code === "catalog_lag");
  const metric = (view, symbol, label, value, unit, detail, tone = "") =>
    `<button class="qd-kpi" data-act="qd-view:${view}">
      <div class="qd-kpiTop"><span class="qd-kpiLabel">${icon(symbol, 16)}${label}</span>${icon("open", 14)}</div>
      <div class="qd-kpiVal ${tone}">${value}<em>${unit}</em></div>
      <div class="qd-kpiFoot">${detail}</div>
    </button>`;
  const metrics = `<div class="qd-heroGrid">
    ${metric(
      "capital",
      "coin",
      money ? "Fundable USD" : "Fundable pools",
      money
        ? qUsd(br.usdFundable, 4)
        : br.poolsTotal
          ? count(br.poolsFundable)
          : "—",
      money ? "" : br.poolsTotal ? "/ " + count(br.poolsTotal) : "",
      br.poolsTotal
        ? `${br.poolsConserved} conserved · ${s.balances ? br.usdFundablePools + " USD pools" : "Balances masked"}`
        : "No pools reported",
    )}
    ${metric("systems", "pulse", "Capture rate", si(rate), "events/s", ring ? `${si(ring.next)} ring head · ${bytesFmt(ring.bytesPerSec)}/s` : "No ring sample")}
    ${metric(
      "decisions",
      "chart",
      "Latest decision",
      d ? count(d.acts.length) : "—",
      d ? (d.acts.length === 1 ? "action" : "actions") : "",
      d
        ? `Cut ${count(d.cut)} · ${d.sent.length ? `${d.sent.filter((x) => x.ok).length}/${d.sent.length} replies OK` : "No replies"}`
        : "No decisions recorded",
    )}
    ${metric("intelligence", "zap", "Credal laws", si(s1?.credal_laws), "", s1?.census ? `${si(s1.census.readings)} readings · ${si(s1.census.listings)} listings` : "No census reported")}
  </div>`;
  const stage = (key, label, value, detail, state) => {
    const [tone, status] = state;
    return `<button class="qd-stage" data-act="stage:${key}" title="${label} · ${esc(status)}">
      <span class="qd-stageTop"><i class="${tone}"></i>${label}</span>
      <strong>${value}</strong><small>${detail}</small>
    </button>`;
  };
  const audit = unitById("semarb-order-audit.service");
  const mismatch = pl.auditTotal - pl.auditSupported;
  const stopped = (u) => u && (u.active !== "active" || u.sub !== "running");
  const pipeline = `<section class="qd-pipeCard" aria-label="Data and custody pipeline">
    ${stage("feeds", "Feeds", count(pl.feedsTotal), `${pl.feedsActing} acting`, ["est", "Declared feeds"])}
    ${stage("capture", "Capture", ring ? si(pl.ringNext) : "—", cap ? esc(cap.sub) : "No service data", serviceState(cap))}
    ${stage(
      "catalog",
      "Catalog",
      si(pl.catalogReceipt),
      stopped(catalog)
        ? esc(catalog.sub)
        : lag != null
          ? si(lag) + " behind"
          : pl.catalogReceipt > pl.ringNext && pl.ringNext
            ? "Tape rollover"
            : "Lag unavailable",
      !stopped(catalog) && lagWarning
        ? ["warn", "Catalog lag"]
        : serviceState(catalog),
    )}
    ${stage("decide", "Decision", si(pl.decisionCut), stopped(desk) ? esc(desk.sub) : pl.decisionLagEvents != null ? si(pl.decisionLagEvents) + " behind" : "Lag unavailable", serviceState(desk))}
    ${stage(
      "audit",
      "Order audit",
      pl.auditTotal ? pl.auditSupported + " / " + pl.auditTotal : "—",
      stopped(audit)
        ? esc(audit.sub)
        : mismatch
          ? mismatch + " unsupported"
          : pl.auditTotal
            ? "Supported"
            : "No records",
      !stopped(audit) && mismatch
        ? ["warn", "Unsupported orders"]
        : serviceState(audit),
    )}
    ${stage("recorder", "Archive", si(pl.recorderArchivedCount), stopped(archive) ? esc(archive.sub) : "Files archived", serviceState(archive))}
  </section>`;

  // Critical desk-wide alerts stay in sight under a venue filter.
  const triageRows = alerts
    .map((a, idx) => {
      const ic =
        a.severity === "critical"
          ? "warning"
          : a.severity === "warn"
            ? "clock"
            : "pulse";
      return `<button class="qd-triageRow" data-act="alert:${idx}">
      <span class="qd-triageIcon ${esc(a.severity)}" aria-label="${esc(a.severity)}">${icon(ic, 16)}</span>
      <span class="qd-triageMain"><strong>${esc(a.title)}</strong><small>${esc(a.subtitle)}</small></span>
      <span class="qd-triageRight">${esc(a.metric)}${icon("next", 14)}</span>
    </button>`;
    })
    .join("");
  const blockers = `<section class="qd-card qd-issues">
    <div class="qd-cardHead"><h3>Desk alerts <span class="sub">${alerts.length}</span></h3>
    ${critical ? `<span class="qd-tag crit">${critical} critical</span>` : ""}</div>
    <div class="qd-triageList">${triageRows || '<div class="qd-empty">No alerts reported in this sample.</div>'}</div>
  </section>`;

  const pulse = `<section class="qd-card">
    <div class="qd-cardHead"><h3>Pipeline history</h3>
      <div class="qd-seg">
        ${[
          ["catalog", "Fold lag"],
          ["tape", "Tape rate"],
          ["ring", "Ring rate"],
        ]
          .map(
            ([key, label]) =>
              `<button data-act="qd-pulse-mode:${key}" aria-pressed="${qd.pulseMode === key}">${label}</button>`,
          )
          .join("")}
      </div>
    </div>
    <div class="qd-cardBody">
      <div id="qdPulseStage" class="qd-chartStage qd-chartSm">
        <svg id="qdPulseSvg" class="qd-chartSvg" role="img" aria-label="Pipeline history"></svg>
        <div id="qdPulseTip" class="qd-tooltip"></div>
      </div>
    </div>
  </section>`;
  const capital = `<section class="qd-card">
    <div class="qd-cardHead"><h3>${money ? "Fundable USD" : "Pools by venue"}</h3><button class="qd-footBtn" data-act="qd-view:capital">Capital ${icon("next", 14)}</button></div>
    <div class="qd-cardBody">${buildBankrollDonutHtml("ov")}</div>
  </section>`;
  const latest = `<section class="qd-card">
    <div class="qd-cardHead"><h3>Decision time${d ? ` <span class="sub">Cut ${count(d.cut)}</span>` : ""}</h3>
    <button class="qd-footBtn" data-act="qd-view:decisions">Decisions ${icon("next", 14)}</button></div>
    ${
      d
        ? `<div class="qd-cardBody">
      <div class="qd-timeTotal"><strong>${dur(d.timing.total)}</strong><span>${si(d.columnsTotal)} columns · ${esc(d.tier || "hold")}</span></div>
      ${latencyBars(d.timing)}
    </div>`
        : '<div class="qd-empty">No decisions recorded.</div>'
    }
  </section>`;
  return `${metrics}<div class="qd-split2 qd-topGrid">${pulse}${blockers}</div>${pipeline}<div class="qd-split2">${latest}${capital}</div>`;
}

// Only the four top-level timers add to total. Books, scopes, inventory and
// coupling are children of menus and are shown separately for the chosen cut.
function latencyBars(t, details = false) {
  const bar = ([label, key, cls], total) => {
    const value = t[key];
    const share = total ? (value / total) * 100 : null;
    return `<div class="qd-barRow"><span class="qd-barName">${label}</span><div class="qd-track"><div class="qd-fill ${cls}" style="width:${Math.min(100, share ?? 0)}%"></div></div><span>${dur(value)}</span><span>${share == null ? "—" : share > 0 && share < 1 ? "&lt;1%" : Math.round(share) + "%"}</span></div>`;
  };
  const stages = [
    ["Menus", "menus", ""],
    ["Credal K", "credal", "prior"],
    ["Search", "searches", "alert"],
    ["Decide", "decide", "gain"],
  ];
  const menus = [
    ["Books", "books", ""],
    ["Scopes", "scopes", ""],
    ["Inventory", "inventory", ""],
    ["Coupling", "coupling", ""],
  ];
  return `<div class="qd-barList">${stages.map((row) => bar(row, t.total)).join("")}</div>
    ${details ? `<details class="qd-stages"><summary>Menu breakdown</summary><div class="qd-barList">${menus.map((row) => bar(row, t.menus)).join("")}</div></details>` : ""}`;
}

// Authorizations identify a column. A column can contain several legs and
// orders, so its replies cannot be ascribed to any individual leg.
function columnOrders(d, column) {
  return (d.authorizations || [])
    .filter((a) => a.alternative === column)
    .map((auth) => ({
      auth,
      replies: (d.sent || []).filter(
        (x) => x.id && x.id === auth.client_order_id,
      ),
    }));
}

function selectedLegs(d) {
  const sel = d?.economics?.selected || [];
  const legs = [];
  sel.forEach((b, bi) => {
    const orders = columnOrders(d, b.column);
    const replies = orders.flatMap((order) => order.replies);
    (b.legs || []).forEach((leg, li) => {
      legs.push({
        _key: `${bi}-${li}`,
        origin: leg.origin,
        listing: leg.listing,
        side: (leg.closing ? "CLOSE " : "OPEN ") + (leg.buys ? "BUY" : "SELL"),
        qty: leg.quantity,
        limit: leg.limit,
        tau: b.filledReleaseSeconds,
        cid: orders.map((order) => order.auth.client_order_id).join(" "),
        replies,
      });
    });
  });
  return legs;
}

function renderDecisions() {
  const s = shown;
  const decs = s.decisions || [];
  const d = activeDecision();
  const dIdx = activeDecisionIndex();
  const legs = selectedLegs(d).filter(
    (x) => !qd.venue || x.origin === qd.venue,
  );
  if (!d)
    return '<div class="qd-empty"><h2>No decisions yet</h2><p>This sample contains no decision cuts.</p></div>';

  const legend2 =
    qd.decMetric === "river"
      ? "Stage latency"
      : qd.decMetric === "scatter"
        ? "Cols × latency"
        : "Cols & scopes";

  const chartCard = `<div class="qd-card">
    <div class="qd-cardHead">
      <h3>Decision history <span class="sub">${decs.length} cuts · ${legend2}</span></h3>
      <div class="qd-seg">
        <button type="button" data-act="qd-dec-metric:river" aria-pressed="${qd.decMetric === "river"}">Latency</button>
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

  const t = d.timing;
  const waterCard = `<div class="qd-card">
    <div class="qd-cardHead"><h3>Timing · Cut ${count(d.cut)}</h3><div style="display:flex;align-items:center;gap:8px"><span class="sub">${dur(t.total)}</span><button type="button" class="qd-footBtn" data-act="inspect-dec">Inspect →</button></div></div>
    <div class="qd-cardBody">
      ${latencyBars(t, true)}
      ${renderBracketGauge(d)}
    </div>
  </div>`;

  let subBody = "";
  const refusals = d.refusals
    .map((r, _idx) => ({ ...r, _idx }))
    .filter((r) => mentionsVenue(r.reason));
  const refCount = refusals.reduce((a, b) => a + b.count, 0);
  if (qd.decSub === "log") {
    const items = decs
      .map((x, idx) => ({ ...x, _idx: idx }))
      .filter((x) =>
        matchesQdFilter(`${x.cut} ${x.tier || "hold"} ${x.recorded}`),
      )
      .reverse();
    subBody = qdSortableTable(
      "dec-log",
      [
        { label: "Cut", val: (x) => x.cut, render: (x) => count(x.cut) },
        {
          label: "Time UTC",
          align: "left",
          val: (x) => x.at,
          render: (x) => time(x.at),
        },
        {
          label: "Scopes",
          val: (x) => x.scopes,
          render: (x) => count(x.scopes),
        },
        {
          label: "Columns",
          val: (x) => x.columnsTotal,
          render: (x) => count(x.columnsTotal),
        },
        {
          label: "Acts",
          val: (x) => x.acts.length,
          render: (x) => count(x.acts.length),
        },
        {
          label: "Replies OK",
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
            x.tier
              ? `<span class="qd-tag ok">${esc(x.tier)}</span>`
              : '<span class="dim">hold</span>',
        },
        {
          label: "Compute",
          val: (x) => x.timing.total,
          render: (x) => dur(x.timing.total),
        },
      ],
      items,
      (x) => "pick-dec:" + x._idx,
      "No matching decisions.",
      (x) => x._idx === dIdx,
    );
  } else if (qd.decSub === "selected") {
    const filt = legs.filter((x) =>
      matchesQdFilter(
        `${x.origin} ${x.listing} ${x.cid} ${x.replies.map((r) => r.reply).join(" ")}`,
      ),
    );
    subBody = qdSortableTable(
      "dec-sel",
      [
        {
          label: "Listing",
          align: "left",
          val: (x) => x.listing,
          render: (x) => esc(x.listing),
        },
        {
          label: "Venue",
          align: "left",
          val: (x) => x.origin,
          render: (x) => esc(x.origin),
        },
        {
          label: "Side",
          align: "left",
          val: (x) => x.side,
          render: (x) => esc(x.side),
        },
        {
          label: "Qty",
          val: (x) => orderValue(x.qty),
          render: (x) => qDec(x.qty, 2),
        },
        {
          label: "Limit",
          val: (x) => orderValue(x.limit),
          render: (x) => qDec(x.limit, 4),
        },
        {
          label: "Reuse τ",
          val: (x) => orderValue(x.tau),
          render: (x) => dur(x.tau),
        },
        {
          label: "Column replies",
          align: "left",
          val: (x) => x.replies.map((r) => r.reply).join(" "),
          render: ({ replies }) => {
            if (!replies.length) return '<span class="qd-tag">No reply</span>';
            const ok = replies.filter((r) => r.ok).length;
            const label =
              replies.length === 1
                ? replies[0].reply
                : `${ok}/${replies.length} OK`;
            return `<span class="qd-tag ${ok === replies.length ? "ok" : "crit"}">${esc(label)}</span>`;
          },
        },
      ],
      filt,
      (x) => "sel-leg:" + x._key,
      "No selected legs match this cut and filter.",
    );
  } else {
    const rowsAll = refusals.filter((r) =>
      matchesQdFilter(`${r.bucket} ${r.reason}`),
    );
    subBody = `<div class="qd-cardBody">${renderRefusalBreakdown(d, rowsAll)}</div>`;
  }

  const bottomCard = `<div class="qd-card">
    <div class="qd-tableTools">
      <div class="qd-seg">
        <button type="button" data-act="qd-dec-sub:log" aria-pressed="${qd.decSub === "log"}">Cuts (${decs.length})</button>
        <button type="button" data-act="qd-dec-sub:selected" aria-pressed="${qd.decSub === "selected"}">Selected legs (${legs.length})</button>
        <button type="button" data-act="qd-dec-sub:refusals" aria-pressed="${qd.decSub === "refusals"}">Refusals (${si(refCount)})</button>
      </div>
      <input id="qdFilterInput" class="qd-input" type="search" aria-label="Filter rows" placeholder="Filter rows…" value="${esc(qd.filter)}">
    </div>
    ${subBody}
  </div>`;

  return `<div class="qd-split2">${chartCard}${waterCard}</div>${bottomCard}`;
}

// ─────────────────────────── 3. CAPITAL ───────────────────────────

function renderCapital() {
  const s = shown;
  const pools = (s.pools || []).filter(
    (p) => !qd.venue || p.origin === qd.venue,
  );
  const byVenue = new Map();
  for (const p of pools) {
    if (!byVenue.has(p.origin)) byVenue.set(p.origin, []);
    byVenue.get(p.origin).push(p);
  }

  const cards = [...byVenue.entries()]
    .map(([origin, list]) => {
      const fundable = list.filter((p) => p.fundable);
      const usdFrac = sumVenueUsd(list);
      const blocked = fundable.length === 0;
      const firstIssue = list.find((p) => !p.fundable || !p.conserved);
      const assets = [...new Set(list.map((p) => p.asset))].join(" · ");
      const headline = blocked
        ? "Unfundable"
        : s.balances && usdFrac != null
          ? qUsd(usdFrac, 4)
          : esc(assets);
      const summary = firstIssue
        ? firstIssue.causeSummary ||
          firstIssue.cause ||
          firstIssue.fundingStatus ||
          firstIssue.conservation
        : `Conserved · cut ${count(Math.max(...list.map((p) => p.cut)))}`;
      return `<button type="button" class="qd-vCard ${blocked ? "blocked" : ""}" data-act="feed:${esc(origin)}">
        <div class="qd-vCardHead"><strong>${esc(origin)}</strong><span class="qd-tag ${blocked ? "crit" : firstIssue ? "warn" : "ok"}">${fundable.length}/${list.length} fundable</span></div>
        <div class="qd-vCardAmt ${blocked ? "loss" : ""}">${headline}</div>
        <small class="${firstIssue ? "alert" : ""}">${esc(summary)}</small>
      </button>`;
    })
    .join("");

  let subBody = "";
  const audits = s.audit
    .map((a, _idx) => ({ ...a, _idx }))
    .filter((a) => !qd.venue || a.origin === qd.venue);
  const auditAll = audits.filter((a) =>
    matchesQdFilter(
      `${a.origin} ${a.clientOrderId} ${a.verdict} ${a.reason || ""}`,
    ),
  );
  const pending = (s.state?.pendingOrders || [])
    .map((p, _idx) => ({ ...p, _idx }))
    .filter((p) => !qd.venue || p.origin === qd.venue);
  const pendingAll = pending.filter((p) =>
    matchesQdFilter(`${p.origin} ${p.listing} ${p.clientOrderId} ${p.sleeve}`),
  );

  if (qd.capSub === "pools") {
    const filt = pools.filter((p) =>
      matchesQdFilter(
        `${p.origin} ${p.asset} ${p.account} ${p.conservation} ${p.cause}`,
      ),
    );
    subBody = qdSortableTable(
      "cap-pools",
      [
        {
          label: "Venue",
          align: "left",
          val: (x) => x.origin,
          render: (x) => esc(x.origin),
        },
        {
          label: "Account",
          align: "left",
          val: (x) => x.account,
          render: (x) => esc(x.account),
        },
        {
          label: "Asset",
          align: "left",
          val: (x) => x.asset,
          render: (x) => esc(x.asset),
        },
        {
          label: "Balance",
          val: (x) => orderValue(x.funds),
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
          render: (x) =>
            `<span class="qd-tag ${x.conserved ? "ok" : "crit"}">${esc(x.conservation)}</span>`,
        },
        {
          label: "Fundable",
          val: (x) => (x.fundable ? 1 : 0),
          render: (x) =>
            `<span class="qd-tag ${x.fundable ? "ok" : "crit"}">${x.fundable ? "Yes" : "No"}</span>`,
        },
        { label: "Cut", val: (x) => x.cut, render: (x) => count(x.cut) },
        {
          label: "Cause",
          align: "left",
          val: (x) => x.causeSummary || x.cause,
          render: (x) => esc(x.causeSummary || x.cause || "—"),
        },
      ],
      filt,
      (x) => "ash-pool:" + x.id,
      "No pools matching filter.",
    );
  } else if (qd.capSub === "audit") {
    const rowsA = auditAll.reverse();
    subBody = qdSortableTable(
      "cap-audit",
      [
        {
          label: "Client Order ID",
          align: "left",
          val: (x) => x.clientOrderId,
          render: (x) => esc(x.clientOrderId),
        },
        {
          label: "Venue",
          align: "left",
          val: (x) => x.origin,
          render: (x) => esc(x.origin),
        },
        {
          label: "Account",
          align: "left",
          val: (x) => x.account,
          render: (x) => esc(x.account),
        },
        {
          label: "Intent Cut",
          val: (x) => x.intent,
          render: (x) => count(x.intent),
        },
        {
          label: "Verdict",
          align: "left",
          val: (x) => x.verdict,
          render: (x) =>
            `<span class="qd-tag ${x.verdict === "supported" && !x.reason ? "ok" : "crit"}">${esc(x.reason ? "Mismatch" : x.verdict)}</span>`,
        },
        {
          label: "Finding",
          align: "left",
          val: (x) => x.reason || "",
          render: (x) => esc(x.reason || "—"),
        },
      ],
      rowsA,
      (x) => "audit:" + x._idx,
      "No order audits match this view.",
    );
  } else {
    subBody = qdSortableTable(
      "cap-pending",
      [
        {
          label: "Listing",
          align: "left",
          val: (x) => x.listing,
          render: (x) => esc(x.listing),
        },
        {
          label: "Venue",
          align: "left",
          val: (x) => x.origin,
          render: (x) => esc(x.origin),
        },
        {
          label: "Sleeve",
          align: "left",
          val: (x) => x.sleeve,
          render: (x) => `<span class="qd-tag est">${esc(x.sleeve)}</span>`,
        },
        {
          label: "Side",
          align: "left",
          val: (x) => (x.isBuy ? "BUY" : "SELL"),
          render: (x) => (x.isBuy ? "BUY" : "SELL"),
        },
        {
          label: "Rem Qty",
          val: (x) => orderValue(x.remainingQty),
          render: (x) => esc(x.remainingQty),
        },
        {
          label: "Limit",
          val: (x) => orderValue(x.limit),
          render: (x) => esc(x.limit),
        },
        {
          label: "Pred Return",
          val: (x) => orderValue(x.predictedReturn),
          render: (x) => predictedReturn(x.predictedReturn),
        },
      ],
      pendingAll,
      (x) => "pending:" + x._idx,
      "No pending orders match this view.",
    );
  }

  const capVisuals = `<div class="qd-splitEq">
    <div class="qd-card"><div class="qd-cardHead"><h3>${s.balances ? "Fundable USD by venue" : "Pools by venue"}</h3><span class="sub">All venues</span></div><div class="qd-cardBody">${buildBankrollDonutHtml("cap")}</div></div>
    <div class="qd-card"><div class="qd-cardHead"><h3>Pool conservation</h3><span class="sub">${pools.length} pools</span></div><div class="qd-cardBody">${renderPoolMatrixHtml(pools)}</div></div>
  </div>`;

  return `${capVisuals}<div class="qd-venueCards">${cards || '<div class="qd-empty">No venue pools observed yet.</div>'}</div>
  <div class="qd-card">
    <div class="qd-tableTools">
      <div class="qd-seg">
        <button type="button" data-act="qd-cap-sub:pools" aria-pressed="${qd.capSub === "pools"}">All Pools (${pools.length})</button>
        <button type="button" data-act="qd-cap-sub:audit" aria-pressed="${qd.capSub === "audit"}">Order Audit (${audits.length})</button>
        <button type="button" data-act="qd-cap-sub:pending" aria-pressed="${qd.capSub === "pending"}">Pending Orders (${pending.length})</button>
      </div>
      <input id="qdFilterInput" class="qd-input" type="search" aria-label="Filter rows" placeholder="Filter rows…" value="${esc(qd.filter)}">
    </div>
    ${subBody}
  </div>`;
}

// ─────────────────────────── 4. INTELLIGENCE ───────────────────────────

// One cell per observed stratum. Repeated observations in a bucket stay
// individually inspectable. Gaps are different from an observed zero.
function rewardMatrix(rows) {
  if (!rows.length)
    return '<div class="qd-empty">No reward strata match this view.</div>';
  const metric = qd.strataMetric;
  const [name, color] = {
    fill: ["Fill rate", "gain"],
    windows: ["Windows", "estimate"],
    retained: ["Retained units", "prior"],
  }[metric];
  const value = (r) =>
    metric === "fill"
      ? r.windows > 0 && r.filled != null
        ? (100 * r.filled) / r.windows
        : null
      : r[metric];
  const format = (v) =>
    v == null ? "—" : metric === "fill" ? chartPct(v) : si(v);
  const octaves = [...new Set(rows.map((r) => r.octave))].sort((a, b) => a - b);
  const groups = new Map();
  let peak = 0;
  for (const r of rows) {
    const key = JSON.stringify([r.origin, r.buy, r.spread_tier, r.tail_price]);
    if (!groups.has(key)) groups.set(key, new Map());
    const bins = groups.get(key);
    if (!bins.has(r.octave)) bins.set(r.octave, []);
    bins.get(r.octave).push(r);
    const v = value(r);
    if (Number.isFinite(v)) peak = Math.max(peak, v);
  }
  const body = [...groups]
    .map(([key, bins]) => {
      const [origin, buy, tier, tail] = JSON.parse(key);
      const label = `${buy ? "Buy" : "Sell"} · Tier ${tier ?? "—"}${tail ? " · Tail" : ""}`;
      const cells = octaves
        .map((o) => {
          const members = bins.get(o);
          if (!members)
            return '<td class="qd-gap" aria-label="No observation">—</td>';
          return `<td>${members
            .map((r) => {
              const v = value(r);
              const share = peak && v != null ? v / peak : 0;
              const desc = `${origin} · ${label} · Octave ${o} · ${name} ${format(v)} · ${r.filled ?? "—"} filled of ${r.windows ?? "—"} windows`;
              return `<button class="qd-stratum" data-act="stratum:${r._idx}" aria-label="${esc(desc)}" title="${esc(desc)}" style="--heat:${Math.round(4 + 32 * share)}%">${esc(format(v))}</button>`;
            })
            .join("")}</td>`;
        })
        .join("");
      return `<tr><th scope="row">${esc(origin)}<small>${esc(label)}</small></th>${cells}</tr>`;
    })
    .join("");
  return `<div class="qd-matrix" style="--tint:var(--${color})">
    <div class="qd-heatKey">${name} <span>0</span><i></i><span>${esc(format(peak))}</span></div>
    <div class="qd-tableWrap" role="region" aria-label="Reward strata by octave" tabindex="0">
    <table aria-label="${name} by venue, side, tier and octave">
    <thead><tr><th scope="col">Venue / octave</th>${octaves.map((o) => `<th scope="col">${esc(o ?? "—")}</th>`).join("")}</tr></thead>
    <tbody>${body}</tbody></table></div></div>`;
}

function renderIntelligence() {
  const s = shown;
  const d = activeDecision();
  const s1 = d?.systemOne || {};
  const cen = s1.census || {};

  const s1Tags = [
    ...Object.entries(s1.unlowered || {}).map(
      ([k, v]) => `Unlowered ${k}: ${count(v)}`,
    ),
    ...Object.entries(cen.untried || {}).map(
      ([k, v]) => `Untried ${k}: ${count(v)}`,
    ),
    ...Object.entries(cen.unread || {}).map(
      ([k, v]) => `Unread ${k}: ${count(v)}`,
    ),
  ]
    .map((txt) => `<span class="qd-chip">${esc(txt)}</span>`)
    .join("");

  const s1Card = `<div class="qd-card">
    <div class="qd-cardHead"><h3>System One census</h3><span class="sub">${si(s1.claims)} claims · ${si(s1.competing_readings)} competing</span></div>
    <div class="qd-cardBody">
      ${renderSystemOneCensus(s1)}
      ${s1Tags ? `<div class="qd-chips" style="margin-top:10px">${s1Tags}<span class="qd-chip">Without program: ${count(cen.without_program || 0)}</span></div>` : ""}
    </div>
  </div>`;

  const engines = [
    ...Object.entries(d?.economics?.pricedByEngine || {}).map(([k, v]) => [
      k,
      count(v),
      "est",
    ]),
    ["LIP priced", count(d?.economics?.pricedIncentiveOrders || 0), "ok"],
    ["Credal laws", si(s1.credal_laws), "est"],
    ["Fill laws", si(d?.fillLaws?.laws), ""],
    ["Observation series", si(d?.observation?.series), ""],
    ["Reward programs", si(d?.rewards?.programs), "ok"],
    ["Z* laws", si(d?.zstar?.laws), ""],
  ];

  const engineCard = `<div class="qd-card">
    <div class="qd-cardHead"><h3>Pricing and coverage</h3><span class="sub">Cut ${d ? count(d.cut) : "—"}</span></div>
    <div class="qd-cardBody">
      <div class="qd-engineGrid">${engines.map(([k, v, cls]) => `<div class="qd-engTile"><span>${esc(k)}</span><strong class="${cls === "ok" ? "gain" : cls === "est" ? "estimate" : ""}">${v}</strong></div>`).join("")}</div>
    </div>
  </div>`;

  const strata = (s.state?.rewards || [])
    .map((r, idx) => ({ ...r, _idx: idx }))
    .filter(
      (r) =>
        (!qd.venue || r.origin === qd.venue) &&
        matchesQdFilter(
          `${r.origin} ${r.buy ? "buy" : "sell"} O${r.octave} T${r.spread_tier} ${r.tail_price ? "tail" : ""}`,
        ),
    );

  let strataBody = "";
  if (qd.intelMode === "grid") {
    strataBody = rewardMatrix(strata);
  } else {
    strataBody = qdSortableTable(
      "intel-strata",
      [
        {
          label: "Origin",
          align: "left",
          val: (x) => x.origin,
          render: (x) => esc(x.origin),
        },
        {
          label: "Side",
          align: "left",
          val: (x) => (x.buy ? "BUY" : "SELL"),
          render: (x) => (x.buy ? "BUY" : "SELL"),
        },
        {
          label: "Octave",
          val: (x) => x.octave,
          render: (x) => "O" + esc(x.octave ?? "—"),
        },
        {
          label: "Tier",
          val: (x) => x.spread_tier ?? -1,
          render: (x) =>
            x.spread_tier != null ? "T" + esc(x.spread_tier) : "T—",
        },
        {
          label: "Tail",
          val: (x) => (x.tail_price ? 1 : 0),
          render: (x) => (x.tail_price ? "Yes" : "No"),
        },
        {
          label: "Windows",
          val: (x) => x.windows,
          render: (x) => count(x.windows),
        },
        {
          label: "Filled",
          val: (x) => x.filled,
          render: (x) => count(x.filled),
        },
        {
          label: "Retained",
          val: (x) => x.retained,
          render: (x) => count(x.retained),
        },
      ],
      strata,
      (x) => "stratum:" + x._idx,
      "No reward strata.",
    );
  }

  const halted = Array.isArray(d?.sleeves?.halted) ? d.sleeves.halted : [];
  return `${halted.length ? `<div class="qd-halted">Halted sleeves · ${halted.map(esc).join(" · ")}</div>` : ""}
  ${d ? `<div class="qd-splitEq">${s1Card}${engineCard}</div>` : '<div class="qd-card qd-cardBody">No decision census in this sample.</div>'}
  <div class="qd-card">
    <div class="qd-tableTools">
      <div style="display:flex;align-items:center;gap:12px">
        <strong style="font-size:13px;color:var(--ink)">Reward strata (${strata.length})</strong>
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
      <input id="qdFilterInput" class="qd-input" type="search" aria-label="Filter strata" placeholder="Filter strata…" value="${esc(qd.filter)}">
    </div>
    ${strataBody}
  </div>`;
}

// ─────────────────────────── 5. UNIVERSE ───────────────────────────

function renderUniverse() {
  const feeds = (shown.feeds || []).filter((f) => {
    if (qd.venue && f.origin !== qd.venue) return false;
    if (qd.uniGroup === "trading" && !f.authenticated && !f.acting)
      return false;
    if (qd.uniGroup === "observe" && f.role !== "Observable") return false;
    if (qd.uniGroup === "primary" && f.role !== "Primary" && f.role !== "Clock")
      return false;
    return matchesQdFilter(
      `${f.origin} ${f.role} ${f.host} ${f.lastWarning || ""}`,
    );
  });

  let body = "";
  if (qd.uniMode === "cards") {
    const cards = feeds
      .map((f) => {
        const dotCls =
          f.pools > 0 && f.fundablePools === 0
            ? "crit"
            : f.lastWarning || (f.pools > 0 && f.fundablePools < f.pools)
              ? "warn"
              : "";
        const roleCls =
          f.role === "Executable"
            ? "ok"
            : f.role === "Broker"
              ? "est"
              : f.role === "Primary"
                ? "prior"
                : "";
        return `<button type="button" class="qd-feedCard" data-act="feed:${esc(f.origin)}">
          <div class="qd-feedTop"><i class="qd-pulseDot ${dotCls}" style="width:6px;height:6px;box-shadow:none"></i><strong>${esc(f.origin)}</strong><span class="qd-tag ${roleCls}">${esc(f.role)}</span></div>
          <div class="qd-feedMeta"><span>${f.acting ? "Acting" : f.authenticated ? "Signed" : "Public feed"}</span><span>${f.pools ? `${f.fundablePools}/${f.pools} pools` : f.refusals ? `${si(f.refusals)} ref` : ""}</span></div>
          <div class="qd-feedMeta"><span>${esc(f.host || "—")}</span>${f.deferredPins ? `<span>${si(f.deferredPins)} pins</span>` : ""}</div>
          ${f.lastWarning ? `<div class="qd-feedWarn">${esc(f.lastWarning)}</div>` : ""}
        </button>`;
      })
      .join("");
    body = `<div class="qd-feedGrid">${cards || '<div class="qd-empty">No feeds matching filter.</div>'}</div>`;
  } else {
    body = `<div class="qd-card">${qdSortableTable(
      "uni-feeds",
      [
        {
          label: "Origin",
          align: "left",
          val: (x) => x.origin,
          render: (x) => esc(x.origin),
        },
        {
          label: "Role",
          align: "left",
          val: (x) => x.role,
          render: (x) => `<span class="qd-tag est">${esc(x.role)}</span>`,
        },
        {
          label: "Auth",
          align: "left",
          val: (x) => (x.authenticated ? 1 : 0),
          render: (x) => (x.authenticated ? "Signed" : "Public"),
        },
        {
          label: "Mandate",
          align: "left",
          val: (x) => (x.acting ? 1 : 0),
          render: (x) =>
            x.acting ? '<span class="qd-tag ok">Acting</span>' : "—",
        },
        {
          label: "Pools",
          val: (x) => x.fundablePools,
          render: (x) => (x.pools ? `${x.fundablePools}/${x.pools}` : "—"),
        },
        {
          label: "Deferred Pins",
          val: (x) => x.deferredPins,
          render: (x) => count(x.deferredPins),
        },
        {
          label: "Host / Status",
          align: "left",
          val: (x) => x.lastWarning || x.host,
          render: (x) => esc(x.lastWarning || x.host || "—"),
        },
      ],
      feeds,
      (x) => "feed:" + x.origin,
      "No feeds matching filter.",
    )}</div>`;
  }

  const constellationCard = `<div class="qd-card">
    <div class="qd-cardHead"><h3>Feed universe</h3><span class="sub">Select a feed to inspect</span></div>
    <div class="qd-cardBody">
      <div id="qdConstellationStage" class="qd-constellationStage">
        <svg id="qdConstellationSvg" class="qd-chartSvg" role="img" aria-label="Capture ring and feeds"></svg>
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
    <input id="qdFilterInput" class="qd-input" type="search" aria-label="Filter feeds" placeholder="Filter feeds…" value="${esc(qd.filter)}">
  </div>${body}`;
}

// ─────────────────────────── 6. SYSTEMS ───────────────────────────

function renderSystems() {
  const s = shown;
  const hm = s.hostMetrics || {};
  const ring = s.ring || {};
  const memTot = hm.mem_total_bytes;
  const memUsed =
    memTot != null && hm.mem_avail_bytes != null
      ? memTot - hm.mem_avail_bytes
      : null;
  const disk = hm.disks?.data || {};
  const percent = (used, total) =>
    used == null || !total ? null : (100 * used) / total;
  const pct = (v) => (v == null ? "—" : v.toFixed(1) + "%");
  const memPct = percent(memUsed, memTot);
  const diskPct = percent(disk.used_bytes, disk.total_bytes);
  const ringPct = percent(ring.usedBytes, ring.capacity);
  function gauge(label, value, tag, ratio, color, note) {
    return `<div class="qd-kpi">
      <div class="qd-kpiTop"><span class="qd-kpiLabel">${label}</span><span class="qd-tag">${tag}</span></div>
      <div class="qd-kpiVal">${value}</div>
      <div class="qd-track">${ratio != null ? `<div class="qd-fill ${color}" style="width:${Math.max(0, Math.min(100, ratio))}%"></div>` : ""}</div>
      <div class="qd-kpiFoot">${note}</div>
    </div>`;
  }
  const gauges = `<div class="qd-heroGrid">
    ${gauge("Host CPU", pct(hm.cpu_pct), hm.ncpu ? hm.ncpu + " vCPU" : "—", hm.cpu_pct, "gain", hm.loadavg?.length ? "Load " + esc(hm.loadavg.join(" / ")) : "Load unavailable")}
    ${gauge("Memory used", bytesFmt(memUsed), pct(memPct), memPct, "", "Total " + bytesFmt(memTot))}
    ${gauge("/data used", bytesFmt(disk.used_bytes), pct(diskPct), diskPct, "alert", bytesFmt(disk.avail_bytes) + " free · floor " + bytesFmt(s.release?.diskFloorBytes))}
    ${gauge("Ring used", bytesFmt(ring.usedBytes), pct(ringPct), ringPct, "prior", "Capacity " + bytesFmt(ring.capacity))}
  </div>`;

  const ncpu = hm.ncpu || 0;
  const coreRoles = Array.from({ length: ncpu }, () => []);
  for (const bind of s.release?.threadCpus || []) {
    for (const c of bind.cpus || [])
      if (c >= 0 && c < ncpu) coreRoles[c].push(bind.role);
  }
  const roleClass = (roles) => {
    const str = roles.join(",");
    if (
      str.includes("applier") ||
      str.includes("publish") ||
      str.includes("session")
    )
      return "r-hot";
    if (str.includes("custody") || str.includes("order")) return "r-custody";
    if (
      str.includes("ops") ||
      str.includes("compactor") ||
      str.includes("archive")
    )
      return "r-ops";
    if (str.includes("*")) return "r-net";
    return "";
  };
  const coreTiles = coreRoles
    .map((roles, i) => {
      const short = roles.length
        ? roles[0].replace("*", "sockets").slice(0, 7)
        : "—";
      return `<button type="button" class="qd-core ${roleClass(roles)}" data-act="core:${i}" data-core="${i}"><b>C${i}</b><span>${esc(short)}</span></button>`;
    })
    .join("");

  const coresCard = `<div class="qd-card">
    <div class="qd-cardHead"><h3>Capture thread affinity</h3><span class="sub">${ncpu ? ncpu + " logical CPUs" : "CPU count unavailable"}</span></div>
    <div class="qd-cardBody">
      <div class="qd-coreGrid">${coreTiles}</div>
      ${
        ncpu
          ? `<div class="qd-coreLegend">
        <span><i style="background:var(--gain)"></i>Hot Path (applier/session)</span>
        <span><i style="background:var(--alert)"></i>Custody & Order Boundary</span>
        <span><i style="background:var(--prior)"></i>Ops & Archiver</span>
        <span><i style="background:var(--estimate)"></i>Venue Sockets</span>
        <span><i style="background:var(--edge)"></i>No matching role</span>
      </div>`
          : ""
      }
    </div>
  </div>`;

  // System services Table
  const unitsCard = `<div class="qd-card">
    <div class="qd-cardHead"><h3>System services</h3><span class="sub">${(s.units || []).length} loaded units</span></div>
    ${qdSortableTable(
      "sys-units",
      [
        {
          label: "Unit",
          align: "left",
          val: (x) => x.short,
          render: (x) => esc(x.short),
        },
        {
          label: "State",
          align: "left",
          val: (x) => `${x.active}/${x.sub}`,
          render: (x) => {
            const oneshotOk =
              x.unitType === "oneshot" &&
              x.active === "inactive" &&
              x.unitResult === "success";
            const timerOk = x.id.endsWith(".timer") && x.active === "active";
            const bad =
              x.active === "failed" ||
              x.sub === "auto-restart" ||
              (x.id === "semarb-desk.service" && x.active !== "active") ||
              (x.id === "semarb-capture.service" && x.active !== "active");
            const ok =
              (x.active === "active" &&
                (x.sub === "running" || x.sub === "waiting")) ||
              timerOk;
            if (oneshotOk) return '<span class="qd-tag">idle</span>';
            return `<span class="qd-tag ${bad ? "crit" : ok ? "ok" : "warn"}">${esc(x.sub)}</span>`;
          },
        },
        {
          label: "Restarts",
          val: (x) => x.restarts,
          render: (x) =>
            x.restarts ? `<span class="loss">${count(x.restarts)}</span>` : "0",
        },
        {
          label: "CPU",
          val: (x) => Number(x.pcpu || 0),
          render: (x) => (x.pcpu != null ? x.pcpu.toFixed(0) + "%" : "—"),
        },
        {
          label: "RSS",
          val: (x) => Number(x.rssBytes || 0),
          render: (x) => bytesFmt(x.rssBytes),
        },
      ],
      s.units || [],
      (x) => "unit:" + x.id,
      "No systemd units discovered.",
    )}
  </div>`;

  // Live Terminal Console
  const streams = ["all", ...Object.keys(s.logs)];
  const logLines = [];
  for (const name of streams.slice(1)) {
    if (qd.logStream !== "all" && qd.logStream !== name) continue;
    for (const line of s.logs?.[name] || []) {
      if (!mentionsVenue(line)) continue;
      if (!matchesQdFilter(`${name} ${line}`)) continue;
      const low = line.toLowerCase();
      const cls =
        low.includes("error") ||
        low.includes("no compatible store") ||
        low.includes("failed") ||
        low.includes("err:")
          ? "err"
          : low.includes("warn") ||
              low.includes("403") ||
              low.includes("behind") ||
              low.includes("refused")
            ? "warn"
            : low.includes("archived") ||
                (/\bsupported\b/.test(low) && !low.includes("mismatch"))
              ? "ok"
              : "";
      if (qd.logErrorsOnly && cls !== "err" && cls !== "warn") continue;
      logLines.push(
        `<div class="qd-logRow ${cls}"><span class="tag">[${esc(name)}]</span>${esc(line)}</div>`,
      );
    }
  }

  const logCard = `<div class="qd-card">
    <div class="qd-tableTools">
      <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap">
        <div class="qd-seg">${streams.map((k) => `<button type="button" data-act="qd-log-stream:${esc(k)}" aria-pressed="${qd.logStream === k}">${esc(k.toUpperCase())}</button>`).join("")}</div>
        <button type="button" class="qd-iconBtn" data-act="qd-log-err" aria-pressed="${qd.logErrorsOnly}" title="Show errors & warnings only">${icon("warning", 13)} Faults only</button>
      </div>
      <input id="qdFilterInput" class="qd-input" type="search" aria-label="Search logs" placeholder="Search logs…" value="${esc(qd.filter)}">
    </div>
    <div class="qd-logBox">${logLines.reverse().join("") || '<div style="padding:18px;color:var(--dim)">No log lines matching filter.</div>'}</div>
  </div>`;

  const procCard = `<div class="qd-card">
    <div class="qd-cardHead"><h3>Process usage</h3><span class="sub">RSS and CPU</span></div>
    <div class="qd-cardBody">${renderProcessChartHtml(s.units)}</div>
  </div>`;

  return `${gauges}<div class="qd-splitEq">${coresCard}${procCard}</div>${unitsCard}${logCard}`;
}

// ─────────────────────────── TABLE ENGINE ───────────────────────────

// Unstructured logs and refusals may mention a venue with a longer name.
function mentionsVenue(text) {
  if (!qd.venue) return true;
  const src = text.toLowerCase();
  const name = qd.venue.toLowerCase();
  for (let i = src.indexOf(name); i >= 0; i = src.indexOf(name, i + 1)) {
    if (
      !/[a-z0-9_-]/.test(src.charAt(i - 1)) &&
      !/[a-z0-9_-]/.test(src.charAt(i + name.length))
    )
      return true;
  }
  return false;
}

function matchesQdFilter(text) {
  if (!qd.filter) return true;
  return text.toLowerCase().includes(qd.filter.toLowerCase());
}

function qdSortableTable(
  tableId,
  colsSpec,
  rowsArr,
  rowActFn,
  emptyMsg,
  pickedFn = null,
) {
  const st = qd.sort[tableId];
  const ths = colsSpec
    .map((c, idx) => {
      const active = st && st.col === idx;
      const arrow = active ? (st.dir === "asc" ? " ▲" : " ▼") : "";
      return `<th scope="col" aria-sort="${active ? (st.dir === "asc" ? "ascending" : "descending") : "none"}" class="${c.align === "left" ? "al" : ""}"><button type="button" class="sortBtn ${active ? "sorted" : ""}" data-act="qd-sort:${tableId}:${idx}">${esc(c.label)}${arrow}</button></th>`;
    })
    .join("");
  const sorted = st
    ? [...rowsArr].sort((a, b) => {
        const col = colsSpec[st.col];
        if (!col) return 0;
        const dir = st.dir === "asc" ? 1 : -1;
        const va = col.val(a),
          vb = col.val(b);
        if (va == null || vb == null)
          return Number(va == null) - Number(vb == null);
        if (Array.isArray(va) && Array.isArray(vb)) {
          const diff = va[0] * vb[1] - vb[0] * va[1];
          return (diff < 0n ? -1 : diff > 0n ? 1 : 0) * dir;
        }
        if (typeof va === "number" && typeof vb === "number")
          return (va - vb) * dir;
        return String(va ?? "").localeCompare(String(vb ?? "")) * dir;
      })
    : rowsArr;

  if (!sorted.length)
    return `<div style="padding:26px 16px;color:var(--dim);font-size:12.5px">${emptyMsg}</div>`;

  const trs = sorted
    .map((item) => {
      const action = esc(rowActFn(item));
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
  return `<div class="qd-tableWrap" tabindex="0" role="region" aria-label="Scrollable results"><table class="qd-table"><thead><tr>${ths}</tr></thead><tbody>${trs}</tbody></table></div>`;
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
  if (
    typeof rationalStr === "string" &&
    rationalStr.includes("/") &&
    rationalStr.length > 20
  ) {
    return `<div class="qd-kv"><span>${label}</span><b>${dec}</b></div><details style="margin:2px 0 6px"><summary style="font:10px var(--mono);color:var(--dim);cursor:pointer">Exact rational (${rationalStr.length} chars)</summary><div class="qd-pre">${esc(rationalStr)}</div></details>`;
  }
  return qdKv(
    label,
    `${dec}${typeof rationalStr === "string" && rationalStr.includes("/") ? ` <span style="color:var(--dim)">(${esc(rationalStr)})</span>` : ""}`,
  );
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
    const stream = u.short.startsWith("recorder")
      ? "recorder"
      : u.short === "order-audit"
        ? "audit"
        : u.short;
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
        (Object.hasOwn(s.logs, stream)
          ? `<div class="qd-secTitle">Recent ${esc(stream)} log</div>` +
            (recent.length
              ? `<div class="qd-pre">${recent.map(esc).join("\n")}</div>`
              : "<p style='color:var(--dim)'>No log lines.</p>") +
            `<button type="button" class="qd-actionLink" data-act="qd-jump-log:${esc(stream)}">Open logs →</button>`
          : ""),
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
        heroSub:
          r.eventsPerSec != null
            ? `${si(r.eventsPerSec)} ev/s · ${bytesFmt(r.bytesPerSec)}/s`
            : "Live shared-memory bus",
        body:
          qdKv("Ring Next", count(r.next || 0)) +
          qdKv("Retained Events", count(r.retainedEvents || 0)) +
          qdKv("Capacity", bytesFmt(r.capacity)) +
          qdKv("Used Bytes", bytesFmt(r.usedBytes)) +
          qdKv(
            "Ledgers / Segments",
            `${count(s.release?.tapeStats?.ledgers || 0)} / ${count(s.release?.tapeStats?.segments || 0)}`,
          ) +
          qdKv("Tape Size", bytesFmt(s.release?.tapeStats?.bytes)) +
          qdKv(
            "Startup Fold",
            s.release?.captureMeta?.folded_ms != null
              ? `${s.release.captureMeta.folded_ms} ms`
              : "—",
          ) +
          `<button type="button" class="qd-actionLink" data-act="unit:semarb-capture.service">Inspect Capture Unit →</button>`,
      };
    }
    if (arg === "catalog") {
      return {
        tag: "Pipeline Stage 3",
        title: "Catalog S1",
        hero:
          pl.catalogReceipt != null
            ? `Receipt ${count(pl.catalogReceipt)}`
            : "Syncing",
        heroSub:
          pl.catalogLagEvents != null
            ? `Lag −${count(pl.catalogLagEvents)} (${dur(pl.catalogFoldSec)})`
            : "",
        body:
          qdKv("Ring Head", count(pl.ringNext || 0)) +
          qdKv(
            "Carried Receipt",
            pl.catalogReceipt != null ? count(pl.catalogReceipt) : "—",
          ) +
          qdKv(
            "Event Lag",
            pl.catalogLagEvents != null ? count(pl.catalogLagEvents) : "—",
          ) +
          qdKv("Fold Latency", dur(pl.catalogFoldSec)) +
          `<button type="button" class="qd-actionLink" data-act="unit:semarb-catalog.service">Inspect Catalog Unit →</button>` +
          `<button type="button" class="qd-actionLink" data-act="qd-view:intelligence">Open Intelligence →</button>`,
      };
    }
    if (arg === "decide") {
      return {
        tag: "Pipeline Stage 4",
        title: "Decision Engine",
        hero:
          pl.decisionCut != null ? `Cut ${count(pl.decisionCut)}` : "No Cut",
        heroSub:
          pl.decisionLagEvents != null
            ? `Behind ring by ${count(pl.decisionLagEvents)} events`
            : "",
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
          qdKv(
            "Mismatches",
            count((pl.auditTotal || 0) - (pl.auditSupported || 0)),
          ) +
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
        qdKv(
          "Deferred Reactive Pins",
          count(Object.values(s.deferredPins || {}).reduce((a, b) => a + b, 0)),
        ) +
        `<button type="button" class="qd-actionLink" data-act="qd-view:universe">Open Universe →</button>`,
    };
  }

  if (kind === "ash-pool") {
    const p = (s.pools || []).find((x) => String(x.id) === arg);
    if (!p) return null;
    return {
      tag: `Cash Pool · ${p.origin}`,
      title: `${p.origin.toUpperCase()} · ${p.asset}`,
      hero: s.balances
        ? p.funds != null
          ? p.asset === "USD"
            ? qUsd(p.funds, 4)
            : qDec(p.funds, 6)
          : "—"
        : "Balances Masked",
      heroSub: `Account ${p.account} · ${p.fundable ? "Fundable" : "Blocked"}`,
      body:
        qdKv("Origin", esc(p.origin)) +
        qdKv("Account Hash", esc(p.account)) +
        qdKv("Asset", esc(p.asset)) +
        (s.balances
          ? qdExactRow("Exact Balance", p.funds, 6)
          : qdKv("Balance", "Masked (--balances)")) +
        qdKv("Conservation", esc(p.conservation)) +
        qdKv("Fundable", p.fundable ? "Yes" : "No") +
        qdKv("Funding State", esc(p.fundingStatus || "—")) +
        qdKv("Observation Cut", count(p.cut)) +
        (p.cause
          ? `<div class="qd-secTitle">Diagnostic Cause</div><div class="qd-pre">${esc(p.cause)}</div>`
          : ""),
    };
  }

  if (kind === "sel-leg" && d) {
    const [bi, li] = arg.split("-").map(Number);
    const b = d.economics?.selected?.[bi];
    const leg = b?.legs?.[li];
    if (!b || !leg) return null;
    const orders = columnOrders(d, b.column);
    return {
      tag: `Selected Leg · Column #${b.column}`,
      title: leg.listing,
      hero: `${(leg.closing ? "CLOSE " : "OPEN ") + (leg.buys ? "BUY" : "SELL")} ${qDec(leg.quantity, 2)} @ ${qDec(leg.limit, 4)}`,
      heroSub: orders.length
        ? `${orders.length} column authorization${orders.length === 1 ? "" : "s"}`
        : "No column authorization recorded",
      body:
        qdKv("Venue", esc(leg.origin)) +
        qdExactRow("Quantity", leg.quantity, 4) +
        qdExactRow("Limit Price", leg.limit, 6) +
        qdKv("Exposure Window", dur(b.exposureSeconds)) +
        qdKv("Credit Due", dur(b.creditDueSeconds)) +
        qdKv("Filled Release τ", dur(b.filledReleaseSeconds)) +
        orders
          .map(
            ({ auth, replies }) =>
              qdCopyBox("Client order ID", auth.client_order_id) +
              qdKv(
                "Column reply",
                replies.length
                  ? replies.map((r) => esc(r.reply)).join("<br>")
                  : "No reply",
              ) +
              qdKv("Expires Mono ns", count(auth.expires_monotonic_ns)) +
              qdCopyBox("Request SHA-256", auth.request_sha256),
          )
          .join(""),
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
        (a.reason
          ? `<div class="qd-secTitle">Audit finding</div><div class="qd-pre">${esc(a.reason)}</div>`
          : ""),
    };
  }

  if (kind === "pending") {
    const p = (s.state?.pendingOrders || [])[Number(arg)];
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
        qdKv("Predicted Return", predictedReturn(p.predictedReturn)) +
        qdCopyBox("Client Order ID", p.clientOrderId),
    };
  }

  if (kind === "refusal" && d) {
    const r = (d.refusals || [])[Number(arg)];
    if (!r) return null;
    return {
      tag: `Refusal · ${r.bucket.toUpperCase()}`,
      title:
        r.bucket === "economic"
          ? "Economic Rejection"
          : r.bucket === "input"
            ? "Missing Input / Terms"
            : "Runtime Block",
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
      hero: f.pools
        ? `${f.fundablePools} / ${f.pools} pools fundable`
        : f.authenticated
          ? "Signed Feed"
          : "Public Stream",
      heroSub: f.host || "Declared manifest endpoints",
      body:
        qdKv("Role", esc(f.role)) +
        qdKv("Authenticated", f.authenticated ? "Yes" : "No") +
        qdKv("Standing Mandate", f.acting ? "Acting" : "No") +
        qdKv("Deferred Reactive Pins", count(f.deferredPins)) +
        qdKv("Decision Refusals", count(f.refusals)) +
        (f.lastWarning
          ? `<div class="qd-secTitle">Latest Warning</div><div class="qd-pre">${esc(f.lastWarning)}</div>`
          : "") +
        `<button type="button" class="qd-actionLink" data-act="qd-venue:${esc(f.origin)}">Filter Desk to ${esc(f.origin)} →</button>`,
    };
  }

  if (kind === "core") {
    const c = Number(arg);
    const roles = (s.release?.threadCpus || [])
      .filter((b) => (b.cpus || []).includes(c))
      .map((b) => b.role);
    return {
      tag: "CPU Topology",
      title: `Core C${c}`,
      hero: roles.length ? roles.join(", ") : "No capture assignment",
      heroSub: "Capture thread affinity",
      body:
        qdKv("Logical CPU", `C${c}`) +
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
        (/^(?:(?:feed|stage|unit):.+|tab:[1235]|lens:4|decision:\d+)$/.test(
          a.action,
        )
          ? `<button type="button" class="qd-actionLink" data-act="${esc(a.action)}">Open details →</button>`
          : ""),
    };
  }

  // Default: Decision & Mandate Forensic Report
  return {
    tag: "Decision Forensics",
    title: d ? `Cut ${count(d.cut)}` : "Desk Overview",
    hero: d
      ? `${d.acts.length} acts · ${esc(d.tier || "hold")}`
      : "Synchronizing",
    heroSub: d ? `${time(d.at)} UTC · ${dur(d.timing?.total)} compute` : "",
    body:
      (d
        ? qdKv("Recorded", esc(d.recorded || "—")) +
          qdKv(
            "Visible Cash",
            s.balances ? qUsd(d.cash, 4) : "Masked (--balances)",
          ) +
          qdKv(
            "Scopes / Columns",
            `${count(d.scopes)} / ${count(d.columnsTotal)}`,
          ) +
          qdKv("Credal Rows", count(d.credalRows)) +
          qdKv(
            "Dispatch replies",
            `${d.sent.filter((x) => x.ok).length} / ${d.sent.length} ok`,
          ) +
          qdExactRow("Same-Law Lower", d.sameLawLower, 6) +
          qdExactRow("Chosen Lower", d.chosen?.lower, 6) +
          qdExactRow("Chosen Upper", d.chosen?.upper, 6) +
          qdExactRow("Portfolio Upper", d.portfolioUpper, 4) +
          qdCopyBox("Menu SHA-256", d.menu) +
          qdCopyBox("Chain SHA-256", d.chain)
        : "") +
      `<div class="qd-secTitle">Host & Tape Provenance</div>` +
      qdKv("Host", esc(s.host || "probe-2")) +
      qdKv("Release SHA", esc((s.release?.current || "").slice(0, 12) || "—")) +
      qdCopyBox("Snapshot Digest", s.digest),
  };
}

function renderInspector() {
  const res = buildInspectorContent();
  if (!res)
    return `<div class="qd-inspHead"><h2>Record unavailable</h2>${tool("dismiss", "Close inspector", "close")}</div>
    <div class="qd-empty">This record is absent from the current sample.</div>`;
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

// History entries and array offsets are meaningful within one sample.
// Pin them on selection. Unit IDs, stage names and feed names can follow.
function pinSample() {
  if (following && phase !== "Snapshot") freeze();
}

let returnControl = null;
function openInspector(key, target) {
  if (
    key === "overview" ||
    /^(ash-pool|audit|pending|sel-leg|alert|refusal|stratum):/.test(key)
  )
    pinSample();
  if (!qd.inspectorOpen || !target?.closest("#qdInspector")) {
    returnControl =
      target?.id === "qdDecChartStage"
        ? "chart"
        : target?.closest("[data-act]")?.dataset.act;
  }
  selection = key;
  qd.inspectorOpen = true;
  renderAshburnDesk();
  $("#qdInspector [data-act=dismiss]").focus({ preventScroll: true });
}

function dismissAshburnInspector() {
  selection = null;
  qd.inspectorOpen = false;
  renderAshburnDesk();
  const origin =
    returnControl === "chart"
      ? $("#qdDecChartStage")
      : returnControl &&
        $$("#deskShell [data-act]").find(
          (el) =>
            el.dataset.act === returnControl && el.matches("button,[tabindex]"),
        );
  (origin || $("#qdTopbar [data-act=qd-toggle-insp]")).focus({
    preventScroll: true,
  });
  returnControl = null;
}

function syncInspector() {
  const canvas = $("#qdCanvas");
  if (canvas) canvas.inert = qd.inspectorOpen && mobile.matches;
}
mobile.addEventListener("change", syncInspector);

function renderAshburnDesk() {
  ensureDeskShell();
  const shell = $("#deskShell");
  const bodyEl = $("#qdBody");
  shell.classList.toggle("rail-compact", qd.railCompact);
  bodyEl.classList.toggle("inspector-open", qd.inspectorOpen);
  bodyEl.classList.toggle(
    "inspector-wide",
    qd.inspectorOpen && qd.inspectorWide,
  );
  syncInspector();
  patchNode("qdRail", renderRail());
  patchNode("qdTopbar", renderTopbar(), () => applyTheme(layout.theme));

  const canvas = $("#qdCanvas");
  const changedView = canvas.dataset.view !== qd.view;
  const newSample = canvas.dataset.sample !== String(shown.id);
  const views = {
    overview: renderOverview,
    decisions: renderDecisions,
    capital: renderCapital,
    intelligence: renderIntelligence,
    universe: renderUniverse,
    systems: renderSystems,
  };
  const mount = {
    overview: mountOverviewDynamicsChart,
    decisions: mountDecisionVisuals,
    universe: mountUniverseConstellation,
  };
  // History and selection can change even when the SVG placeholder is identical.
  const graphKey = [
    shown.id,
    qd.view,
    qd.venue,
    qd.decMetric,
    qd.pulseMode,
    activeDecisionIndex(),
  ].join("/");
  if (newSample || canvas.dataset.graph !== graphKey) lastMarkup.delete(canvas);
  canvas.dataset.view = qd.view;
  canvas.dataset.sample = shown.id;
  canvas.dataset.graph = graphKey;
  patchNode("qdCanvas", views[qd.view](), mount[qd.view], changedView);
  const inspector = $("#qdInspector");
  const key = qd.inspectorOpen ? selection || "overview" : "";
  patchNode(
    "qdInspector",
    qd.inspectorOpen ? renderInspector() : "",
    null,
    inspector.dataset.key !== key,
  );
  inspector.dataset.key = key;
  patchNode("qdFooter", renderFooter());
  updateAshburnStatus();
}

function ashSearch() {
  const s = shown;
  const d = activeDecision();
  const items = [
    ...QD_VIEWS.map((v) => [
      "qd-view:" + v.id,
      v.label,
      "Workspace · " + v.key,
    ]),
    ["qd-venue:", "All venues", "Clear filter · 0"],
    ...s.alerts.map((a, i) => [
      "alert:" + i,
      a.title + " · " + a.metric,
      "Alert",
    ]),
    ...s.feeds.map((f) => [
      "feed:" + f.origin,
      f.origin + " · " + f.role,
      "Feed",
    ]),
    ...s.pools.map((p) => [
      "ash-pool:" + p.id,
      `${p.origin} ${p.asset} · ${p.account}`,
      "Pool",
    ]),
    ...s.units.map((u) => [
      "unit:" + u.id,
      `${u.id} · ${u.active}/${u.sub}`,
      "Service",
    ]),
    ...s.audit.map((a, i) => [
      "audit:" + i,
      a.origin + " · " + a.clientOrderId,
      "Order audit",
    ]),
    ...(s.state?.pendingOrders || []).map((p, i) => [
      "pending:" + i,
      `${p.origin} · ${p.listing} · ${p.clientOrderId}`,
      "Pending order",
    ]),
    ...selectedLegs(d).map((l) => [
      "sel-leg:" + l._key,
      `${l.origin} · ${l.listing} · ${l.cid}`,
      "Selected leg",
    ]),
    ...s.decisions
      .map((cut, i) => [
        "decision:" + i,
        `${cut.cut} · ${time(cut.at)} UTC`,
        "Decision cut",
      ])
      .reverse(),
    ...(d?.refusals || []).map((r, i) => ["refusal:" + i, r.reason, "Refusal"]),
  ];
  // Hold the lookup table stable until the chosen record has been opened.
  if (following && phase !== "Snapshot") {
    freeze();
    $("#sheet").addEventListener(
      "close",
      () => {
        if (
          !following &&
          (!qd.inspectorOpen || /^(unit|feed|stage|core):/.test(selection))
        ) {
          following = true;
          load(head);
        }
      },
      { once: true },
    );
  }
  searchDialog(
    "SemArb · Desk",
    "Find a workspace, venue, order, cut or refusal…",
    items,
  );
}

function deskTools() {
  showDialog(
    "SemArb",
    "Desk tools",
    `<div class="qd-tools">
    <a href="lab" target="_blank" rel="noopener">${icon("wave")}Scenario Lab ${icon("open", 14)}</a>
    <button data-act="export">${icon("download")}Export snapshot</button>
    <button data-act="monitor">${icon("desk")}Open linked display</button>
    <button data-act="help">${icon("keys")}Shortcuts</button>
  </div>`,
  );
}

function exportSnapshotJson() {
  const { id, balances, cut, at } = shown;
  if (!balances) return downloadSample(id, cut, false);
  showDialog(
    "Snapshot · " + time(at) + " UTC",
    "Export snapshot",
    `<p>The masked copy omits pool balances, decision cash and the fundable USD total. Both copies include desk activity and logs.</p>
      <div class="qd-tools">
        <button class="primary" data-act="close">${icon("download")}Download masked JSON</button>
        <button data-act="close">${icon("lock")}Include private balances</button>
      </div>`,
  );
  const buttons = $$("#sheet .qd-tools button");
  buttons[0].onclick = () => downloadSample(id, cut, false);
  buttons[1].onclick = () => downloadSample(id, cut, true);
  buttons[0].focus();
}

async function downloadSample(id, cut, privateCopy) {
  try {
    // The original payload preserves integer nanoseconds outside JS safe range.
    const response = await fetch((privateCopy ? "sample/" : "export/") + id, {
      headers: { "X-Workstation": "read" },
      cache: "no-store",
      signal: AbortSignal.timeout(12000),
    });
    if (!response.ok)
      return showToast(
        response.status === 410
          ? "That sample has left the history cache."
          : "Could not export this sample.",
      );
    const href = URL.createObjectURL(await response.blob());
    const a = document.createElement("a");
    a.href = href;
    a.download = `semarb-${privateCopy ? "private" : "masked"}-cut-${cut}.json`;
    document.body.append(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(href), 2000);
    showToast(
      privateCopy
        ? "Private snapshot downloaded"
        : "Masked snapshot downloaded",
    );
  } catch {
    showToast("Download failed. Check the observer connection.");
  }
}

function changeView(view, anchor) {
  if (!QD_VIEWS.some((v) => v.id === view)) return;
  qd.view = view;
  qd.filter = "";
  qd.inspectorOpen = false;
  selection = null;
  saveQdPrefs();
  renderAshburnDesk();
  const canvas = $("#qdCanvas");
  canvas.scrollTop = 0;
  if (anchor)
    canvas.querySelector(anchor)?.scrollIntoView({ block: "nearest" });
  canvas.focus({ preventScroll: true });
}

function handleAshburnAction(key, targetEl) {
  const sep = key.indexOf(":");
  const name = sep === -1 ? key : key.slice(0, sep);
  const v = sep === -1 ? "" : key.slice(sep + 1);

  switch (name) {
    case "qd-tools":
      return deskTools();
    case "qd-view":
      if (v === "decisions" && targetEl?.matches(".qd-kpi,.qd-footBtn")) {
        qd.decIdx = -1;
        qd.decSub = "log";
      }
      return changeView(v);
    case "qd-rail":
      qd.railCompact = !qd.railCompact;
      saveQdPrefs();
      renderAshburnDesk();
      $(qd.railCompact ? ".qd-expand" : ".qd-railToggle").focus();
      return;
    case "qd-toggle-insp":
      return qd.inspectorOpen
        ? dismissAshburnInspector()
        : openInspector("overview", targetEl);
    case "qd-insp-wide":
      qd.inspectorWide = !qd.inspectorWide;
      break;
    case "qd-venue":
      qd.venue = v;
      if (targetEl?.closest("#qdInspector")) dismissAshburnInspector();
      showToast(v ? `Venue records · ${v.toUpperCase()}` : "All venues");
      break;
    case "qd-pulse-mode":
      qd.pulseMode = v;
      break;
    case "qd-strata-metric":
      qd.strataMetric = v;
      break;
    case "qd-dec-metric":
      qd.decMetric = v;
      break;
    case "qd-dec-sub":
      qd.decSub = v;
      qd.filter = "";
      break;
    case "qd-cap-sub":
      qd.capSub = v;
      qd.filter = "";
      break;
    case "qd-intel-mode":
      qd.intelMode = v;
      break;
    case "qd-uni-grp":
      qd.uniGroup = v;
      break;
    case "qd-uni-mode":
      qd.uniMode = v;
      break;
    case "qd-log-stream":
      qd.logStream = v;
      break;
    case "qd-log-err":
      qd.logErrorsOnly = !qd.logErrorsOnly;
      break;
    case "qd-jump-log":
      qd.logStream = v;
      qd.logErrorsOnly = false;
      qd.venue = "";
      return changeView("systems", ".qd-logBox");
    case "qd-jump-audit":
      qd.capSub = "audit";
      qd.venue = "";
      return changeView("capital", ".qd-tableTools");
    case "qd-copy":
      return copyText(targetEl?.dataset?.copy || "", v || "Value");
    case "qd-sort": {
      const [tid, cidStr] = v.split(":");
      const col = Number(cidStr);
      const cur = qd.sort[tid];
      qd.sort[tid] = {
        col,
        dir: cur?.col === col && cur.dir === "desc" ? "asc" : "desc",
      };
      break;
    }
    case "qd-pause":
      freeze();
      showToast("Paused · End resumes live updates");
      return;
    case "inspect-dec":
      return openInspector("overview", targetEl);
    case "pick-dec":
    case "decision":
      if (!shown.decisions[Number(v)]) return;
      qd.decIdx = Number(v);
      if (name === "decision") changeView("decisions");
      return openInspector("overview", targetEl);
    // Alert destinations encoded by the probe.
    case "tab":
      qd.venue = "";
      qd.decIdx = -1;
      if (v === "5") return changeView("intelligence");
      if (v === "1") {
        qd.decSub = "selected";
        return changeView("decisions", ".qd-tableTools");
      }
      qd.capSub = v === "3" ? "audit" : "pools";
      return changeView("capital", ".qd-tableTools");
    case "lens":
      return changeView("systems");
    default:
      return openInspector(key, targetEl);
  }
  renderAshburnDesk();
}
