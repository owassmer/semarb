// Only complete responses replace a snapshot. Interaction with a specific object
// pins the observation in local mode; Ashburn mode preserves live telemetry smoothly.
const empty = () => "";
let session = "",
  head = 0,
  earliest = 0,
  clockOffset = 0,
  sampleRequest = 0,
  failedRead = false;
const serverAge = (at) => Math.floor((Date.now() + clockOffset - at) / 1000);
let cursor = 0;

function isAshburn() {
  return shown?.mode === "ashburn";
}

async function get(path) {
  const r = await fetch(path, {
    headers: { "X-Workstation": "read" },
    cache: "no-store",
    signal: AbortSignal.timeout(12000),
  });
  if (!r.ok) throw new Error("Projection unavailable");
  return r.json();
}

function fill(sel, markup) {
  const node = $(sel);
  if (!node) return;
  const previous = node.querySelector(".scroll");
  const y = previous?.scrollTop || 0,
    x = previous?.scrollLeft || 0;
  if (node.innerHTML === markup) return;
  node.innerHTML = markup;
  const next = node.querySelector(".scroll");
  if (next) {
    next.scrollTop = y;
    next.scrollLeft = x;
  }
}

function render() {
  if (!shown) return;
  const ashMode = isAshburn();
  document.body.classList.toggle("ashburn", ashMode);
  if (ashMode) {
    renderAshburnDesk();
  } else {
    $("#deskShell")?.remove();
    fill("#pipeline", "");
    fill("#firm", summary());
    fill("#books", grouped());
    fill("#chart", curve());
    fill("#alerts", exceptions());
    fill("#inspector", inspectorPane());
    fill("#blotter", ledger());
  }
}

function status() {
  if (isAshburn()) {
    if (shown) {
      patchNode("qdTopbar", renderTopbar());
      patchNode("qdFooter", renderFooter());
      applyTheme(layout.theme);
    }
    return;
  }
  const age = shown ? serverAge(shown.at) : null;
  const snapMode = phase === "Snapshot";
  const ok =
    snapMode ||
    (following &&
      phase === "Following" &&
      !failedRead &&
      age !== null &&
      age >= 0 &&
      age <= 60 &&
      shown?.id === head);
  const state = failedRead
    ? "Read failed"
    : snapMode
      ? "Snapshot"
      : phase !== "Following"
        ? phase
        : age === null
          ? "Synchronizing"
          : age < 0
            ? "Clock mismatch"
            : age > 60
              ? "Stale"
              : following && shown?.id !== head
                ? "Updating"
                : following
                  ? "Following"
                  : time(shown.at) + " UTC";
  const ageStr = age === null || snapMode ? "" : `<span> · ${age}s</span>`;
  $(".sourceState").innerHTML =
    `<i class="led ${ok ? "" : "warn"}"></i>${!following && !snapMode ? "Pinned · " : ""}${esc(state)}${ageStr}`;
  const foot = $("footer");
  if (!foot.querySelector("input"))
    foot.innerHTML = `${tool("prev", "Previous observation", "prev")}<input type="range" aria-label="Decision history" id="timeline">${tool("next", "Next observation", "next")}<span class="window"></span>${route("latest", "Latest", "footbtn")}${route("tray", "Exceptions", "openTray")}`;
  const line = $("#timeline");
  line.min = earliest;
  line.max = head;
  line.disabled = metadata.length < 2;
  line.value = cursor || head;
  $(".window").textContent = shown
    ? `${time(shown.at)} UTC · ${shown.id} / ${head}`
    : "No observation";
  $(".footbtn").classList.toggle("warn", !following && !snapMode);
  document.body.classList.toggle(
    "interrupted",
    !snapMode &&
      (phase !== "Following" ||
        failedRead ||
        age === null ||
        age < 0 ||
        age > 60),
  );
  if (!shown)
    $("#chart").innerHTML =
      `<div class="empty">${icon("wave", 24)}<h2>${esc(state)}</h2><p>Connecting to live SemArb desk telemetry…</p><a class="lablink sim" href="lab" target="_blank" rel="noopener">Scenario lab ${icon("open", 14)}</a></div>`;
}

function freeze() {
  if (!shown) return;
  following = false;
  cursor = shown.id;
  sampleRequest++;
  status();
}

async function load(id) {
  const meta = metadata.find((m) => m.id === id);
  if (!meta) return;
  const request = ++sampleRequest;
  cursor = id;
  status();
  try {
    const snapshot = await get("sample/" + id);
    if (request !== sampleRequest) return;
    if (
      snapshot.digest !== meta.digest ||
      snapshot.cut !== meta.cut ||
      snapshot.at !== meta.at
    )
      throw Error("Sample mismatch");
    if (shown?.run !== meta.run) {
      selected = "";
      lens = 1;
      qd.venue = "";
      qd.decIdx = -1;
      tab = snapshot.orders?.length
        ? 1
        : snapshot.selector?.baskets?.length
          ? 6
          : 4;
    }
    shown = { ...snapshot, id, run: meta.run };
    if (snapshot.mode !== "ashburn") selection = null;
    failedRead = false;
    render();
  } catch {
    if (request === sampleRequest) {
      failedRead = true;
      cursor = shown?.id || 0;
    }
  }
  status();
}

async function poll() {
  try {
    const updates = await get("index/" + head);
    if (session && session !== updates.session) {
      phase = "Session changed";
      status();
      return;
    }
    session = updates.session;
    phase = updates.phase;
    clockOffset = updates.now - Date.now();
    head = updates.newest;
    earliest = updates.oldest;
    const existingIds = new Set(metadata.filter((m) => m.id >= earliest).map((m) => m.id));
    metadata = metadata
      .filter((m) => m.id >= earliest)
      .concat(updates.items.filter((m) => !existingIds.has(m.id)));
    if (following && head && (shown?.id !== head || failedRead))
      await load(head);
    else if (!isAshburn() && tab === 5 && shown && updates.items.length)
      fill("#blotter", ledger());
  } catch {
    phase = "Disconnected";
  }
  status();
  setTimeout(poll, 1000);
}

function review(id) {
  if (!shown || !head) return;
  following = false;
  selection = null;
  load(Math.min(head, Math.max(earliest, id)));
}

function act(key, targetEl = null) {
  if (commonAction(key) !== false) return;
  const sep = key.indexOf(":");
  const name = sep === -1 ? key : key.slice(0, sep);
  const v = sep === -1 ? "" : key.slice(sep + 1);
  const n = Number(v);
  const d = $("#sheet");
  if (d.open) d.close();
  if (name === "close") return;
  if (name === "export") {
    exportSnapshotJson();
    return;
  }
  if (name === "help") {
    showDialog(
      "Read-only · Quant Desk OS",
      "SemArb Workstation",
      `<p>Read-only operational command center over live Ashburn production (probe-2) or local supervised desk. Zero order, transfer, or mutation channel. All rational numbers preserve arbitrary BigInt precision without rounding nonzero edges to zero.</p>${rows(
        [
          ["Mode", isAshburn() ? "Ashburn Live (probe-2)" : "Local Supervised Observer"],
          ["Workspaces", isAshburn() ? "1 – 6" : "1 – 7"],
          ["Spotlight search", "/  or  ⌘K"],
          ["Pause / resume live", "Space"],
          ["Toggle sidebar", "b"],
          ["Toggle inspector", "i"],
          ["Clear venue filter", "0"],
          ["Session time-travel", "[  and  ]"],
          ["Resume live", "End"],
          ["Shortcuts", "?"],
          ["Close drawer / modal", "Esc"],
        ],
      )}<p>Cached samples: ${metadata.length}${metadata.length ? ` (since ${time(metadata[0].at)} UTC)` : ""}.</p><details><summary>Font licenses</summary><pre>${$("#licenses").innerHTML}</pre></details>`,
    );
    return;
  }
  if (!shown) return;

  switch (name) {
    case "search":
      if (!isAshburn()) freeze();
      return isAshburn() ? ashSearch() : search();
    case "dismiss":
      selection = null;
      if (isAshburn()) {
        qd.inspectorOpen = false;
        renderAshburnDesk();
      } else {
        $("#app").classList.remove("showDetail");
        fill("#inspector", inspectorPane());
      }
      return;
    case "tray":
      $("#app").classList.toggle("showTray");
      return;
    case "latest":
      following = true;
      selection = null;
      qd.decIdx = -1;
      $("#app").classList.remove("showDetail", "showTray");
      return load(head);
    case "sample":
      return review(n);
    case "prev":
      return review(cursor - 1);
    case "next":
      return review(cursor + 1);
  }

  if (isAshburn()) {
    handleAshburnAction(key, targetEl);
    return;
  }

  // Local supervised observer actions (100% preserved)
  switch (name) {
    case "origin":
      selected = origins[n - 1] || "";
      selection = null;
      tab = 0;
      lens = 0;
      break;
    case "tab":
      tab = n;
      break;
    case "lens":
      lens = n;
      break;
    case "focus-all":
      selected = "";
      selection = null;
      tab = 0;
      break;
    default:
      freeze();
      selection = key;
      $("#app").classList.add("showDetail");
      $("#app").classList.remove("showTray");
      $("#inspector").innerHTML = inspectorPane();
      return;
  }
  $("#app").classList.remove("showDetail", "showTray");
  render();
  $(".modules [aria-pressed=true]")?.scrollIntoView({
    block: "nearest",
    inline: "nearest",
  });
}

document.addEventListener("click", (e) => {
  const t = e.target.closest("[data-act]");
  if (t) act(t.dataset.act, t);
  else if (e.target === $("#sheet")) $("#sheet").close();
});

document.addEventListener("change", (e) => {
  if (e.target.id === "qdVenueSelect") {
    act("qd-venue:" + e.target.value);
  }
});

document.addEventListener("input", (e) => {
  if (e.target.id === "timeline") review(Number(e.target.value));
  else if (e.target.id === "qdFilterInput") {
    qd.filter = e.target.value;
    renderAshburnDesk();
  }
});

// Highlight SMT sibling core on hover in Systems 24-core grid
document.addEventListener("pointerover", (e) => {
  const tile = e.target.closest(".qd-core[data-core]");
  if (!tile) return;
  const c = Number(tile.dataset.core);
  const ncpu = shown?.hostMetrics?.ncpu || 24;
  const sib = c < ncpu / 2 ? c + ncpu / 2 : c - ncpu / 2;
  const sibEl = $(`.qd-core[data-core="${sib}"]`);
  if (sibEl) sibEl.style.outline = "1px solid var(--focus)";
});

document.addEventListener("pointerout", (e) => {
  const tile = e.target.closest(".qd-core[data-core]");
  if (!tile) return;
  const c = Number(tile.dataset.core);
  const ncpu = shown?.hostMetrics?.ncpu || 24;
  const sib = c < ncpu / 2 ? c + ncpu / 2 : c - ncpu / 2;
  const sibEl = $(`.qd-core[data-core="${sib}"]`);
  if (sibEl) sibEl.style.outline = "";
});

document.addEventListener("keydown", (e) => {
  if ($("#sheet").open || e.altKey) return;
  if (document.activeElement?.id === "qdFilterInput") {
    if (e.key === "Escape") {
      qd.filter = "";
      document.activeElement.blur();
      renderAshburnDesk();
    }
    return;
  }
  if (e.key === "Escape" && $("#colors")) return hideColors();
  if (e.key === "/" || ((e.metaKey || e.ctrlKey) && e.key === "k")) {
    e.preventDefault();
    act("search");
    return;
  }
  if (e.metaKey || e.ctrlKey) return;
  if (isAshburn()) {
    const viewMap = {
      1: "overview",
      2: "decisions",
      3: "capital",
      4: "intelligence",
      5: "universe",
      6: "systems",
    };
    if (Object.hasOwn(viewMap, e.key)) return act("qd-view:" + viewMap[e.key]);
    if (e.key === "0") return act("qd-venue:");
    if (e.key === "b") return act("qd-rail");
    if (e.key === "i") return act("qd-toggle-insp");
    if (e.key === "?") return act("help");
    if (e.key === " ") {
      e.preventDefault();
      return act(following ? "qd-pause" : "latest");
    }
    if (e.key === "Escape") {
      if (qd.inspectorOpen) return act("dismiss");
      if (qd.venue) return act("qd-venue:");
      return;
    }
  } else {
    if (/^[1-7]$/.test(e.key)) return act("tab:" + (+e.key - 1));
  }
  const command = {
    "[": "prev",
    "]": "next",
    End: "latest",
    Escape: "dismiss",
  }[e.key];
  if (command) act(command);
});

metadata = [];
mount(
  commandBar,
  empty,
  () => {
    status();
    poll();
    setInterval(status, 1000);
  },
  empty,
);
