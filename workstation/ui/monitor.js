// Secondary displays mirror a panel from this same document, never a second
// independent sampler. All decisions and input actions stay in the main window.
const displays = new Set();
function secondary() {
  const child = window.open("", "_blank", "popup,width=1050,height=640");
  if (!child) {
    showDialog(
      "Workspace",
      "Monitor blocked",
      "<p>Allow pop-ups for this workstation to open a second display.</p>",
    );
    return;
  }
  const d = child.document;
  d.documentElement.lang = "en";
  d.title = document.title + " / Monitor";
  d.head.append($("style").cloneNode(true));
  d.body.className = document.body.className + " monitor";
  const isAsh = document.body.classList.contains("ashburn");
  const options = isAsh
    ? [
        ["qdCanvas", "Active Workspace"],
        ["qdInspector", "Forensic Inspector"],
      ]
    : [
        ["blotter", "Blotter"],
        ["chart", "Analysis"],
        ["inspector", "Inspector"],
        ["alerts", "Exceptions"],
        ["books", "Portfolio"],
      ];
  d.body.innerHTML = `<header><div class="brand">${logo}SemArb</div><span class="mode">${document.body.classList.contains("shadow") ? "OBSERVER" : "SIMULATION"}</span><div class="spacer"></div><span class="sample"></span><select aria-label="Monitor panel">${options
    .map(([id, n]) => `<option value="${id}">${n}</option>`)
    .join("")}</select></header><div class="display"></div><footer></footer>`;
  const select = d.querySelector("select");
  const area = d.querySelector(".display");
  const footer = d.querySelector("footer");
  const swatch = d.querySelector(".sample");
  const observer = new MutationObserver(paint);
  function paint() {
    if (child.closed) return release();
    if (document.body.classList.contains("ashburn") !== isAsh) {
      // A different source mode has different panels. Never leave an old
      // observation on screen under the next session's status.
      child.close();
      return release();
    }
    d.body.className = document.body.className + " monitor";
    d.body.style.cssText = document.body.style.cssText;
    d.documentElement.style.colorScheme =
      document.documentElement.style.colorScheme;
    const theme = document.body.dataset.theme;
    if (d.body.dataset.theme !== theme) {
      d.body.dataset.theme = theme;
      swatch.title = "Theme · " + themes[theme].name;
      swatch.innerHTML = pigments
        .slice(0, 3)
        .map((role) => `<i style="background:var(--${role})"></i>`)
        .join("");
    }
    const src = $("#" + select.value);
    if (!src || (select.value === "qdInspector" && !qd.inspectorOpen)) {
      area.innerHTML =
        '<p class="none">Open an item in the primary window to see its details here.</p>';
    } else {
      const scrolls =
        ".scroll,.qd-canvas,.qd-inspBody,.qd-tableWrap,.qd-logBox";
      const positions = [...area.querySelectorAll(scrolls)].map((el) => [
        el.scrollLeft,
        el.scrollTop,
      ]);
      const copy = src.cloneNode(true);
      copy
        .querySelectorAll("button,a,input,select,[tabindex],[data-act]")
        .forEach((t) => {
          t.tabIndex = -1;
          t.removeAttribute("data-act");
          t.removeAttribute("href");
          t.setAttribute("aria-disabled", "true");
        });
      area.replaceChildren(copy);
      area.querySelectorAll(scrolls).forEach((el, i) => {
        if (positions[i]) el.scrollTo(...positions[i]);
      });
    }
    footer.textContent = [
      $(".qd-livePill")?.textContent ||
        $(".sourceState")?.textContent ||
        $(".statusinfo")?.textContent,
      $(".qd-footWin")?.textContent ||
        $(".window")?.textContent ||
        $("#context")?.textContent,
      "Linked display · read only",
    ].join("  /  ");
  }
  function bind() {
    observer.disconnect();
    const targets = [
      $("#" + select.value),
      $("#qdTopbar") || $("header"),
      $("#qdBody"),
      $("#qdFooter") || $("footer"),
      document.body,
    ].filter(Boolean);
    for (const el of targets)
      observer.observe(
        el,
        el === document.body || el.id === "qdBody"
          ? { attributes: true }
          : {
              childList: true,
              subtree: true,
              attributes: true,
              characterData: true,
            },
      );
    paint();
  }
  function release() {
    observer.disconnect();
    displays.delete(child);
  }
  select.onchange = bind;
  child.addEventListener("pagehide", release, { once: true });
  displays.add(child);
  bind();
}
window.addEventListener("pagehide", () => {
  for (const child of displays) child.close();
});
