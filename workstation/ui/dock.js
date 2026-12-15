Object.assign(iconPaths, {
  down: "m6 9 6 6 6-6",
  layout: "M3 4H21V20H3zM3 13H15M15 4V20M8 4v9",
  keys: "M2 5h20v14H2zM5 9h.2m3 0h.2m3 0h.2m3 0h.2m3 0h.2M8 15h8",
  palette:
    "M12 2a10 10 0 1 0 0 20c4 0-3-6 4-6h2c7 0 4-14-6-14Zm-5 8h.5m3-4h.5m4 1h.5M18 11h.5",
  expand: "M4 9V4h5m6 0h5v5m0 6v5h-5m-6 0H4v-5",
  shrink: "M9 4v5H4m16 0h-5V4M4 15h5v5m6 0v-5h5",
});
const mobile = matchMedia("(max-width: 820px)");
const layoutKey = "semarb." + document.body.className + ".v1";
const defaults = {
  left: 0.229,
  right: 0.274,
  top: 0.477,
  theme: "aether",
  compare: true,
};
function savedLayout() {
  try {
    const parsed = JSON.parse(localStorage.getItem(layoutKey));
    return Object.fromEntries(
      Object.entries(defaults).map(([key, initial]) => [
        key,
        typeof parsed?.[key] === typeof initial ? parsed[key] : initial,
      ]),
    );
  } catch {
    return { ...defaults };
  }
}
let layout = savedLayout();
if (!Object.hasOwn(themes, layout.theme)) layout.theme = defaults.theme;
function save() {
  try {
    localStorage.setItem(layoutKey, JSON.stringify(layout));
  } catch {}
}
function splitter(key, name) {
  return `<div role="separator" tabindex="0" aria-label="${name}" aria-orientation="${key === "top" ? "horizontal" : "vertical"}" title="Drag to resize · double-click to reset" data-grip="${key}" class="splitter ${key}"></div>`;
}
function mount(commandBar, limitsBar, init, draw) {
  $("#app").innerHTML =
    `<header>${commandBar()}</header><div id="firm" aria-label="Firm totals">${limitsBar()}</div><main><section id="books" aria-label="Portfolio"></section><section id="chart" aria-label="Performance"></section><section id="alerts" aria-label="Firm exceptions"></section><section id="blotter" aria-label="Blotter"></section><aside id="inspector" aria-label="Details"></aside>${splitter("left", "Portfolio width")}${splitter("right", "Inspector width")}${splitter("top", "Chart height")}</main><footer></footer>`;
  applyTheme(layout.theme);
  bindDockPanels();
  init();
  const board = $("main");
  const observer = new ResizeObserver(() => {
    resize();
    draw();
  });
  observer.observe(board);
  observer.observe($("#chart"));
  for (const grip of $$(".splitter")) {
    const key = grip.dataset.grip;
    grip.ondblclick = () => {
      layout[key] = defaults[key];
      resize();
      save();
    };
    grip.onpointerdown = (e) => {
      if (e.button !== 0) return;
      grip.setPointerCapture(e.pointerId);
      grip.classList.add("drag");
    };
    grip.onpointermove = (e) => {
      if (!grip.hasPointerCapture(e.pointerId)) return;
      const rect = board.getBoundingClientRect();
      layout[key] =
        key === "top"
          ? (e.clientY - rect.top) / rect.height
          : key === "left"
            ? (e.clientX - rect.left) / rect.width
            : (rect.right - e.clientX) / rect.width;
      resize(key);
    };
    grip.onlostpointercapture = () => {
      grip.classList.remove("drag");
      save();
    };
    grip.onkeydown = (e) => {
      const offset = {
        ArrowLeft: -0.02,
        ArrowRight: 0.02,
        ArrowUp: -0.02,
        ArrowDown: 0.02,
      }[e.key];
      if (!offset) return;
      e.preventDefault();
      e.stopPropagation();
      layout[key] += offset * (key === "right" ? -1 : 1);
      resize(key);
      save();
    };
  }
}
function resize(changed) {
  if (mobile.matches || document.body.classList.contains("ashburn")) return;
  const board = $("main"),
    w = board.clientWidth,
    h = board.clientHeight;
  if (!w || !h) return;
  const clamp = (x, min, max) => Math.min(max, Math.max(min, x));
  let left = clamp(layout.left * w, Math.min(228, w * 0.236), w * 0.32),
    right = clamp(layout.right * w, Math.min(325, w * 0.322), w * 0.415);
  const middle = Math.min(w * 0.42, 384);
  if (left + right > w - middle) {
    if (changed === "left") left = w - middle - right;
    else right = w - middle - left;
  }
  const top = clamp(
    layout.top * h,
    Math.min(245, h * 0.45),
    h - Math.min(188, h * 0.4),
  );
  for (const [key, val] of Object.entries({ left, right, top })) {
    const px = Math.round(val);
    board.style.setProperty("--" + key, px + "px");
    const portion = val / (key === "top" ? h : w);
    $(`[data-grip=${key}]`).setAttribute(
      "aria-valuenow",
      Math.round(portion * 100),
    );
    if (changed === key) layout[key] = portion;
  }
}
function showDialog(tag, title, body) {
  hideColors();
  const d = $("#sheet");
  d.innerHTML = `<div class="modalhead"><div>${lab(tag)}<h2 id="dialogTitle">${title}</h2></div>${tool("close", "Close dialog", "close")}</div><div class="modalbody">${body}</div>`;
  d.showModal();
  d.scrollTop = 0;
}

let _keyboardNav = false;
document.addEventListener("keydown", () => {
  _keyboardNav = true;
}, true);
document.addEventListener("pointerdown", () => {
  _keyboardNav = false;
}, true);

function commonAction(key) {
  const [action, arg] = key.split(":");
  switch (action) {
    case "monitor":
      if ($("#sheet").open) $("#sheet").close();
      return secondary();
    case "close-colors":
      return hideColors();
    case "color":
      if ($("#sheet").open) $("#sheet").close();
      return showColors();
    case "theme": {
      layout.theme = arg;
      hideColors();
      save();
      if (_keyboardNav) activeColorBtn()?.focus();
      return;
    }
    case "reset":
      layout = { ...defaults, theme: layout.theme, compare: layout.compare };
      resize();
      save();
      return;
    case "expand": {
      const big = $("#inspector").classList.toggle("tall");
      const t = $("[data-act=expand]");
      t.innerHTML = icon(big ? "shrink" : "expand", 16);
      t.title = t.ariaLabel = big ? "Restore inspector" : "Expand inspector";
      return;
    }
    default:
      return false;
  }
}

// Keep keyboard focus in the input. Render large result sets in batches as the
// operator scrolls or moves the active option. Every match stays reachable.
function searchDialog(tag, placeholder, items) {
  showDialog(
    tag,
    "Search",
    `<div class="query">${icon("search")}<input autofocus type="search" role="combobox" aria-expanded="true" aria-controls="results" aria-autocomplete="list" aria-label="Search" autocomplete="off" spellcheck="false"></div>
    <div id="results" role="listbox" aria-label="Matches"></div>
    <div class="queryHint"><span role="status"></span><span>↑ ↓ Select &nbsp; ↵ Open</span></div>`,
  );
  const input = $("#sheet input"),
    list = $("#results"),
    status = $(".queryHint [role=status]");
  input.placeholder = placeholder;
  let filtered = [],
    index = 0;
  function more() {
    const start = list.childElementCount;
    const fragment = document.createDocumentFragment();
    for (const [action, title, group] of filtered.slice(start, start + 80)) {
      const option = document.createElement("button");
      option.type = "button";
      option.tabIndex = -1;
      option.id = "match-" + (start + fragment.childElementCount);
      option.className = "listitem";
      option.setAttribute("role", "option");
      option.setAttribute("aria-selected", "false");
      option.dataset.act = action;
      const label = document.createElement("span"),
        category = document.createElement("small");
      label.textContent = title;
      category.textContent = group;
      option.append(label, category);
      fragment.append(option);
    }
    list.append(fragment);
  }
  function highlight(next) {
    if (!filtered.length) return;
    list.children[index]?.setAttribute("aria-selected", "false");
    index = Math.max(0, Math.min(filtered.length - 1, next));
    if (list.childElementCount <= index) more();
    const option = list.children[index];
    option.setAttribute("aria-selected", "true");
    option.scrollIntoView({ block: "nearest" });
    input.setAttribute("aria-activedescendant", option.id);
  }
  list.onscroll = () => {
    if (
      list.childElementCount < filtered.length &&
      list.scrollTop + list.clientHeight >= list.scrollHeight - 150
    )
      more();
  };
  input.oninput = () => {
    const terms = input.value.toLowerCase().trim().split(/\s+/);
    filtered = items.filter(([, title, kind]) => {
      const text = (title + " " + kind).toLowerCase();
      return terms.every((term) => text.includes(term));
    });
    input.removeAttribute("aria-activedescendant");
    list.replaceChildren();
    status.textContent = filtered.length
      ? `${fmt.format(filtered.length)} ${filtered.length === 1 ? "match" : "matches"}`
      : "No matches";
    if (!filtered.length) {
      const empty = document.createElement("p");
      empty.textContent = "Try a different name or a shorter search.";
      list.append(empty);
      return;
    }
    more();
    list.scrollTop = 0;
    highlight(0);
  };
  input.onkeydown = (e) => {
    if (e.isComposing) return;
    if (e.key === "ArrowDown" || e.key === "ArrowUp") {
      e.preventDefault();
      highlight(index + (e.key === "ArrowDown" ? 1 : -1));
    } else if (e.key === "Enter") {
      e.preventDefault();
      if (filtered.length) list.children[index].click();
    }
  };
  input.oninput();
  input.focus();
}

// On narrow screens these panels overlap the board. Only the visible sheet
// should participate in tab navigation. Preserve a return target by action,
// because a freshly rendered board may have replaced the original button.
function bindDockPanels() {
  const app = $("#app"),
    board = $("main");
  let last = null,
    origin = "";
  function sync() {
    const panel =
      mobile.matches && !document.body.classList.contains("ashburn")
        ? app.classList.contains("showTray")
          ? $("#alerts")
          : app.classList.contains("showDetail")
            ? $("#inspector")
            : null
        : null;
    if (panel === last) return;
    last = panel;
    for (const node of board.children) node.inert = !!panel && node !== panel;
    if (panel) {
      panel
        .querySelector(".closeTray, [data-act=dismiss], button")
        ?.focus({ preventScroll: true });
    } else if (origin && !document.body.classList.contains("ashburn")) {
      app
        .querySelector(`button[data-act="${CSS.escape(origin)}"]`)
        ?.focus({ preventScroll: true });
      origin = "";
    }
  }
  document.addEventListener(
    "click",
    (e) => {
      if (!mobile.matches || document.body.classList.contains("ashburn"))
        return;
      if (!last) origin = e.target.closest("[data-act]")?.dataset.act || "";
      else if (e.target === board)
        act(last.id === "alerts" ? "tray" : "dismiss");
    },
    true,
  );
  new MutationObserver(sync).observe(app, {
    attributes: true,
    attributeFilter: ["class"],
  });
  mobile.addEventListener("change", sync);
}
