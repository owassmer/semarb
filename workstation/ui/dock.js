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
    `<header>${commandBar()}</header><div id="firm" aria-label="Firm totals">${limitsBar()}</div><div id="pipeline" aria-label="Live pipeline"></div><main><section id="books" aria-label="Portfolio"></section><section id="chart" aria-label="Performance"></section><section id="alerts" aria-label="Firm exceptions"></section><section id="blotter" aria-label="Blotter"></section><aside id="inspector" aria-label="Details"></aside>${splitter("left", "Portfolio width")}${splitter("right", "Inspector width")}${splitter("top", "Chart height")}</main><footer></footer>`;
  applyTheme(layout.theme);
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
  if (mobile.matches) return;
  const board = $("main"),
    w = board.clientWidth,
    h = board.clientHeight;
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
  const d = $("#sheet");
  d.innerHTML = `<div class="modalhead"><div>${lab(tag)}<h2 id="dialogTitle">${title}</h2></div>${tool("close", "Close dialog", "close")}</div><div class="modalbody">${body}</div>`;
  d.showModal();
  d.scrollTop = 0;
}

function commonAction(key) {
  const [action, arg] = key.split(":");
  switch (action) {
    case "monitor":
      return secondary();
    case "color":
      return showColors();
    case "theme":
      layout.theme = arg;
      hideColors();
      save();
      $("[data-act=color]").focus();
      return;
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
