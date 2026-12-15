// Curated quant-desk color schemes. Semantic roles stay invariant across every theme;
// Aether is the signature dark studio default; Alabaster provides crisp Swiss daylight.
const themes = {
  aether: {
    name: "Aether",
    materials: "Carbon · emerald · sapphire · gold",
    base: "#07090d",
    surface: "#0d1118",
    chrome: "#131923",
    ink: "#f3f6fb",
    muted: "#9aa6b8",
    dim: "#798597",
    edge: "#202a38",
    gain: "#34d399",
    prior: "#a78bfa",
    estimate: "#60a5fa",
    alert: "#fbbf24",
    loss: "#f87171",
    focus: "#7dd3fc",
  },
  terminal: {
    name: "Terminal",
    materials: "OLED black · jade · amber · cyan",
    base: "#050607",
    surface: "#0b0d10",
    chrome: "#13161c",
    ink: "#f5f7fa",
    muted: "#9aa3b2",
    dim: "#7b8391",
    edge: "#222730",
    gain: "#2ee59d",
    prior: "#c084fc",
    estimate: "#38bdf8",
    alert: "#f59e0b",
    loss: "#ff5a67",
    focus: "#fbbf24",
  },
  midnight: {
    name: "Midnight",
    materials: "Kyoto indigo · mint · iris · sky",
    base: "#080b14",
    surface: "#0f1524",
    chrome: "#161f33",
    ink: "#f1f5ff",
    muted: "#9eb0cc",
    dim: "#788aa7",
    edge: "#24324d",
    gain: "#4ade80",
    prior: "#b794f4",
    estimate: "#38bdf8",
    alert: "#facc15",
    loss: "#fb7185",
    focus: "#93c5fd",
  },
  graphite: {
    name: "Graphite",
    materials: "Warm titanium · sage · champagne",
    base: "#0c0b0a",
    surface: "#141311",
    chrome: "#1d1b18",
    ink: "#f6f2ea",
    muted: "#b3ab9e",
    dim: "#8c857a",
    edge: "#302c26",
    gain: "#5eead4",
    prior: "#e5c07b",
    estimate: "#7dd3fc",
    alert: "#fb923c",
    loss: "#f87171",
    focus: "#e5d5b7",
  },
  pelagic: {
    name: "Pelagic",
    materials: "Celadon · iris · persimmon",
    base: "#0a0e12",
    surface: "#11161c",
    chrome: "#161e24",
    ink: "#f0f5f9",
    muted: "#a8b5be",
    dim: "#8f9fae",
    edge: "#2c3740",
    gain: "#9fe1c7",
    prior: "#b097ff",
    estimate: "#6dcaff",
    alert: "#e3ed77",
    loss: "#ff815b",
    focus: "#bddaf1",
  },
  alabaster: {
    name: "Alabaster",
    materials: "Swiss paper · cobalt · emerald · ochre",
    light: true,
    base: "#f3f5f8",
    surface: "#ffffff",
    chrome: "#eaeef4",
    ink: "#0f172a",
    muted: "#475569",
    dim: "#5c6b80",
    edge: "#d5dde8",
    gain: "#047854",
    prior: "#7c3aed",
    estimate: "#2460e4",
    alert: "#9e5704",
    loss: "#cd2323",
    focus: "#026fa7",
  },
};
const pigments = ["gain", "prior", "estimate", "alert", "loss"];
function activeColorBtn() {
  return (
    $$("[data-act=color]").find((el) => el.offsetParent !== null) ||
    $("[data-act=color]")
  );
}
function applyTheme(key) {
  const t = themes[key] || themes[defaults.theme] || themes.aether;
  const theme = Object.hasOwn(themes, key) ? key : defaults.theme;
  if (document.body.dataset.theme !== theme) {
    for (const [role, value] of Object.entries(t))
      if (typeof value === "string" && value.startsWith("#"))
        document.body.style.setProperty("--" + role, value);
    document.documentElement.style.colorScheme = t.light ? "light" : "dark";
    document.body.classList.toggle("light", Boolean(t.light));
    document.body.dataset.theme = theme;
  }
  for (const btn of $$("[data-act=color]")) {
    if (btn.dataset.swatch === theme) continue;
    btn.dataset.swatch = theme;
    btn.innerHTML = `<span class="sample">${pigments
      .slice(0, 3)
      .map((c) => `<i style="background:${t[c]}"></i>`)
      .join(
        "",
      )}</span><span class="themeName">${t.name}</span>${icon("down", 12)}`;
    btn.title = "Palette · " + t.name;
    btn.setAttribute("aria-label", "Theme · " + t.name);
    btn.setAttribute("aria-expanded", String(Boolean($("#colors"))));
  }
}
function hideColors() {
  const menu = $("#colors");
  if (!menu) return;
  const restore = menu.contains(document.activeElement);
  menu.remove();
  applyTheme(layout.theme);
  for (const btn of $$("[data-act=color]"))
    btn.setAttribute("aria-expanded", "false");
  if (restore && _keyboardNav)
    activeColorBtn()?.focus({ preventScroll: true });
}
function showColors() {
  if ($("#colors")) return hideColors();
  const btn = activeColorBtn();
  if (!btn) return;
  btn.setAttribute("aria-expanded", "true");
  const menu = document.createElement("div");
  menu.id = "colors";
  menu.setAttribute("role", "group");
  menu.setAttribute("aria-label", "Color palette");
  menu.innerHTML =
    `<div class="head"><h2>Theme</h2>${tool("close-colors", "Close palette", "close")}</div>` +
    Object.entries(themes)
      .map(
        ([key, t]) =>
          `<button data-act="theme:${key}" aria-pressed="${key === layout.theme}"><div><strong>${t.name}${t.light ? ' <span class="badge" style="margin-left:5px">DAY</span>' : ""}</strong><small>${t.materials}</small></div><span class="swatches">${pigments.map((c) => `<i style="background:${t[c]}"></i>`).join("")}</span>${key === layout.theme ? icon("check", 15) : "<i></i>"}</button>`,
      )
      .join("") +
    `<div class="legendlist">${["Verified gain", "Prior / credal", "Estimate / flow", "Warning / lag", "Fault / loss"].map((s, i) => `<span><i style="background:var(--${pigments[i]})"></i>${s}</span>`).join("")}</div>`;
  document.body.append(menu);
  menu.style.right =
    Math.max(
      8,
      Math.min(
        innerWidth - menu.offsetWidth - 8,
        innerWidth - btn.getBoundingClientRect().right,
      ),
    ) + "px";
  for (const item of menu.querySelectorAll('[data-act^="theme:"]')) {
    const preview = () => applyTheme(item.dataset.act.split(":")[1]);
    item.onpointerenter = preview;
    item.onfocus = preview;
    item.onkeydown = (e) => {
      if (e.key === "ArrowDown" || e.key === "ArrowUp") {
        e.stopPropagation();
        e.preventDefault();
        const items = [...menu.querySelectorAll('[data-act^="theme:"]')];
        items[
          (items.indexOf(item) +
            items.length +
            (e.key === "ArrowDown" ? 1 : -1)) %
            items.length
        ].focus();
      }
    };
  }
  menu.onpointerleave = () => applyTheme(layout.theme);
  menu.addEventListener("focusout", (e) => {
    if (
      e.relatedTarget &&
      e.relatedTarget !== btn &&
      !menu.contains(e.relatedTarget)
    )
      hideColors();
  });
  menu.querySelector("[aria-pressed=true]").focus({ preventScroll: true });
}
document.addEventListener("pointerdown", (e) => {
  if (!e.target.closest("#colors,[data-act=color]")) hideColors();
});
