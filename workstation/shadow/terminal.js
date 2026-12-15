// Only complete responses replace a snapshot. Inspecting a specific record
// pins the observation so later samples cannot reuse its index.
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
  if (node.innerHTML === markup) return;
  const current = document.activeElement;
  const action = node.contains(current) && current.dataset.act;
  const panes = [...node.querySelectorAll(".scroll, .modules")].map((el) => [
    el.scrollLeft,
    el.scrollTop,
  ]);
  const provenance = node.querySelector("details[open]");
  node.innerHTML = markup;
  if (provenance && node.querySelector("details"))
    node.querySelector("details").open = true;
  node.querySelectorAll(".scroll, .modules").forEach((el, i) => {
    if (panes[i]) el.scrollTo(...panes[i]);
  });
  if (action)
    node
      .querySelector(`button[data-act="${CSS.escape(action)}"]`)
      ?.focus({ preventScroll: true });
}

function render() {
  if (!shown) return;
  const ashMode = isAshburn();
  document.body.classList.toggle("ashburn", ashMode);
  document.body.classList.remove("waiting");
  if (ashMode) {
    document.body.classList.remove("interrupted");
    renderAshburnDesk();
  } else {
    $("#deskShell")?.remove();
    fill("#firm", summary());
    fill("#books", grouped());
    fill("#chart", curve());
    fill("#alerts", exceptions());
    fill("#inspector", inspectorPane());
    fill("#blotter", ledger());
    document.title = "SemArb · Supervised desk";
  }
}

function status() {
  if (isAshburn()) {
    updateAshburnStatus();
    return;
  }
  const age = shown ? serverAge(shown.at) : null;
  let state = phase;
  if (failedRead) state = "Read failed";
  else if (phase === "Following") {
    if (!shown) state = "Synchronizing";
    else if (!following) state = time(shown.at) + " UTC";
    else if (age < 0) state = "Clock mismatch";
    else if (age > 60) state = "Stale";
    else if (shown.id !== head) state = "Updating";
  }
  const ageStr = age === null || !following ? "" : `<span> · ${age}s</span>`;
  fill(
    ".sourceState",
    `<i class="led ${state === "Following" ? "" : "warn"}"></i>${!following ? "Pinned · " : ""}${esc(state)}${ageStr}`,
  );
  if (!shown) return waiting(state);
  const foot = $("#app > footer");
  if (!foot.querySelector("input"))
    foot.innerHTML = `${tool("prev", "Previous observation", "prev")}<input type="range" aria-label="Decision history" id="timeline">${tool("next", "Next observation", "next")}<span class="window"></span>${route("latest", "Latest", "footbtn")}${route("tray", "Exceptions", "openTray")}`;
  const line = $("#timeline");
  line.min = earliest;
  line.max = head;
  line.disabled = metadata.length < 2;
  line.value = cursor || head;
  line.setAttribute("aria-valuetext", `Observation ${line.value} of ${head}`);
  foot.querySelector("[data-act=prev]").disabled = cursor <= earliest;
  foot.querySelector("[data-act=next]").disabled = cursor >= head;
  const label = `${time(shown.at)} UTC · ${shown.id} / ${head}`;
  if ($(".window").textContent !== label) $(".window").textContent = label;
  $(".footbtn").classList.toggle("warn", !following);
  document.body.classList.toggle(
    "interrupted",
    phase !== "Following" || failedRead || (following && (age < 0 || age > 60)),
  );
}

// A missing source cannot populate a desk. Keep the simulation behind a
// separate document, and explain how this particular source can recover.
function waiting(state) {
  document.body.classList.add("waiting");
  const description =
    {
      "Supervisor unavailable":
        "No local supervisor detected. The desk will open here when the recorder sends its first verified observation.",
      "Probe disconnected":
        "The connection to the Ashburn collector closed before the first observation arrived. The reader will reconnect automatically.",
      "Invalid snapshot":
        "The file could not be opened as a probe snapshot. Check the JSON file and restart the workstation with a valid snapshot.",
      Snapshot: "Opening the saved probe observation.",
      Synchronizing:
        "Waiting for the first complete observation from the local recorder.",
      "Connecting to probe-2":
        "Waiting for the Ashburn collector to send its first observation.",
      "Reader unavailable":
        "The workstation could not open its telemetry source. Check the recorder or SSH connection. The reader will retry automatically.",
      "Rejected projection":
        "The last observation failed validation. Waiting for a complete, verified sample.",
      "Read failed":
        "The observation could not be verified. The workstation will try again.",
      Disconnected:
        "The reader has stopped responding. Check that the workstation is still running. This page will reconnect automatically.",
      "Session changed":
        "The recording session has changed. Reload to inspect the new session.",
    }[state] || "Waiting for the first complete observation from the desk.";
  const pending = state.startsWith("Connecting") || state === "Synchronizing";
  const chart = $("#chart");
  if (chart.dataset.state === state) return;
  chart.dataset.state = state;
  chart.setAttribute("aria-label", "Connection status");
  chart.innerHTML = `<div class="empty">
    <div class="connection-icon ${pending ? "" : "warn"}">${icon(pending ? "wave" : "server", 24)}</div>
    <div role="status"><h1>${esc(state)}</h1><p>${description}</p></div>
    <div class="connection-actions"><a class="lablink" href="lab" target="_blank" rel="noopener">Open Scenario Lab ${icon("open", 15)}</a>
    ${state === "Invalid snapshot" ? route("help", "Session details", "outline") : route("reload", icon("loop", 15) + " Reload", "outline")}</div>
    <small>The lab uses a separate simulated portfolio.</small>
  </div>`;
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
    if (shown?.run !== meta.run || shown?.mode !== snapshot.mode) {
      selection = null;
      qd.inspectorOpen = false;
      qd.filter = "";
      $("#app").classList.remove("showDetail", "showTray");
      $("#inspector").classList.remove("tall");
      selected = "";
      lens = 1;
      $("#chart").setAttribute("aria-label", "Shadow valuation");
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
      sampleRequest++;
      phase = "Session changed";
      status();
      return;
    }
    session = updates.session;
    phase = updates.phase;
    clockOffset = updates.now - Date.now();
    head = updates.newest;
    earliest = updates.oldest;
    // Session.index returns strictly newer serials in order. Avoid copying
    // the review cache every second when the producer is idle.
    if (metadata.length && metadata[0].id < earliest) {
      metadata = metadata.filter((m) => m.id >= earliest);
    }
    for (const item of updates.items) metadata.push(item);
    if (following && head && (shown?.id !== head || failedRead))
      await load(head);
    else if (!isAshburn() && tab === 5 && shown && updates.items.length)
      fill("#blotter", ledger());
  } catch {
    phase = "Disconnected";
  }
  status();
  if (
    phase === "Invalid snapshot" ||
    (phase === "Snapshot" && shown && !failedRead)
  )
    return;
  setTimeout(poll, 1000);
}

function review(id) {
  if (!shown || !head || phase === "Snapshot") return;
  following = false;
  selection = null;
  qd.decIdx = -1;
  qd.inspectorOpen = false;
  load(Math.min(head, Math.max(earliest, id)));
}

function exportLocalProjection() {
  // Preserve the displayed (possibly pinned and evicted) cut. Do not include
  // browser history metadata or private amounts from a --balances session.
  const copy = structuredClone(shown);
  delete copy.run;
  delete copy.id;
  copy.balances = false;
  for (const pool of copy.pools) pool.values = {};
  for (const holding of copy.holdings)
    holding.quantity = holding.entitlement = null;
  for (const release of copy.execution?.releases || []) release.net = null;
  for (const path of copy.execution?.paths || []) path.net = null;
  const blob = new Blob([JSON.stringify(copy, null, 2)], {
    type: "application/json",
  });
  const a = document.createElement("a");
  a.href = URL.createObjectURL(blob);
  a.download = `semarb-supervised-${copy.cut}.json`;
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 2000);
}

function showHelp() {
  const ash = isAshburn();
  const offline = phase === "Snapshot" || phase === "Invalid snapshot";
  const mode = offline
    ? "Offline snapshot"
    : ash
      ? "Ashburn"
      : "Local supervisor";
  const shortcuts = shown
    ? [
        [ash ? "Workspaces" : "Blotter tabs", ash ? "1 – 6" : "1 – 7"],
        ["Search", "/, ⌘K or Ctrl+K"],
        ...(ash
          ? [
              ["Toggle sidebar", "B"],
              ["Toggle inspector", "I"],
              ["Clear venue", "0"],
            ]
          : [["All markets", "0"]]),
        ...(offline
          ? []
          : [
              ["Pause or resume updates", "Space"],
              ["Earlier or later sample", "[ or ]"],
              ["Follow latest", "End"],
            ]),
        ["Close panel or dialog", "Esc"],
        ["Shortcuts", "?"],
      ]
    : [];
  showDialog(
    "SemArb · Read only",
    shown ? "Session and shortcuts" : "Session details",
    rows([
      ...(shown || offline ? [["Source", mode]] : []),
      ["Status", esc(phase)],
      ...(shown
        ? [
            ["Balances", shown.balances ? "Included" : "Masked"],
            ["Cached samples", count(metadata.length)],
            ["Observed at", date(shown.at) + " · " + time(shown.at) + " UTC"],
          ]
        : []),
    ]) +
      (shortcuts.length ? "<h3>Keyboard</h3>" + rows(shortcuts) : "") +
      `<p>This workstation can inspect observations only. It cannot place orders, move money or change the recorder.</p>
      <details><summary>Font licenses</summary><pre>${$("#licenses").innerHTML}</pre></details>`,
  );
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
  if (name === "reload") return location.reload();
  if (name === "help") return showHelp();
  if (!shown) return;
  if (name === "export")
    return isAshburn() ? exportSnapshotJson() : exportLocalProjection();
  if (
    phase === "Snapshot" &&
    ["prev", "next", "latest", "sample", "qd-pause"].includes(name)
  )
    return;

  switch (name) {
    case "search":
      if (isAshburn()) return ashSearch();
      if (following) {
        freeze();
        d.addEventListener(
          "close",
          () => {
            if (!selection && !following) act("latest");
          },
          { once: true },
        );
      }
      return search();
    case "dismiss":
      selection = null;
      if (isAshburn()) {
        dismissAshburnInspector();
      } else {
        $("#app").classList.remove("showDetail", "showTray");
        $("#inspector").classList.remove("tall");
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
      qd.inspectorOpen = false;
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

  // Local supervised observer actions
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
      $("#inspector").classList.remove("tall");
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
  if (["timeline", "qdTimeline"].includes(e.target.id))
    review(Number(e.target.value));
  else if (e.target.id === "qdFilterInput") {
    qd.filter = e.target.value;
    renderAshburnDesk();
  }
});

document.addEventListener("keydown", (e) => {
  if ($("#sheet").open || e.altKey || e.defaultPrevented) return;
  if (document.activeElement?.id === "qdFilterInput") {
    if (e.key === "Escape") {
      qd.filter = "";
      document.activeElement.blur();
      renderAshburnDesk();
    }
    return;
  }
  if ($("#colors")) {
    if (e.key === "Escape") hideColors();
    return;
  }
  if (
    e.key === "0" &&
    e.target.id === "qdVenueSelect" &&
    !e.metaKey &&
    !e.ctrlKey
  ) {
    e.preventDefault();
    e.target.blur();
    return act("qd-venue:");
  }
  if (e.target.closest("input,textarea,select,[contenteditable]")) return;
  if (e.key === "/" || ((e.metaKey || e.ctrlKey) && e.key === "k")) {
    e.preventDefault();
    act("search");
    return;
  }
  if (e.metaKey || e.ctrlKey) return;
  if (e.key === "?") return act("help");
  if (!shown) return;
  if (e.key === " ") {
    if (
      e.target.closest("button,a,summary,[role=button]") ||
      phase === "Snapshot"
    )
      return;
    e.preventDefault();
    if (e.repeat) return;
    if (!following) return act("latest");
    return isAshburn() ? act("qd-pause") : freeze();
  }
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
    if (e.key === "Escape") {
      if (qd.inspectorOpen) return act("dismiss");
      if (qd.venue) return act("qd-venue:");
      return;
    }
  } else {
    if (e.key === "0") return act("focus-all");
    if (/^[1-7]$/.test(e.key)) return act("tab:" + (+e.key - 1));
  }
  const command = {
    "[": "prev",
    "]": "next",
    End: "latest",
    Escape: "dismiss",
  }[e.key];
  if (command) {
    e.preventDefault();
    act(command);
  }
});

metadata = [];
mount(
  commandBar,
  empty,
  () => {
    status();
    poll();
  },
  empty,
);
