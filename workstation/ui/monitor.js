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
  d.body.innerHTML = `<header><div class="brand">${logo}SemArb</div><span class="mode">${document.body.classList.contains("shadow") ? "OBSERVER" : "SIMULATION"}</span><div class="spacer"></div><select aria-label="Monitor panel">${options
    .map(([id, n]) => `<option value="${id}">${n}</option>`)
    .join("")}</select></header><div class="display"></div><footer></footer>`;
  const select = d.querySelector("select");
  const area = d.querySelector(".display");
  const footer = d.querySelector("footer");
  const observer = new MutationObserver(paint);
  function paint() {
    if (child.closed) return release();
    const src = $("#" + select.value);
    if (!src) return;
    const copy = src.cloneNode(true),
      old = area.querySelector(".scroll,.qd-canvas,.qd-inspBody");
    const x = old?.scrollLeft || 0,
      y = old?.scrollTop || 0;
    d.body.className = document.body.className + " monitor";
    d.body.style.cssText = document.body.style.cssText;
    copy.querySelectorAll("button,[data-act]").forEach((t) => {
      t.tabIndex = -1;
      t.removeAttribute("data-act");
    });
    area.replaceChildren(copy);
    const list = area.querySelector(".scroll,.qd-canvas,.qd-inspBody");
    if (list) {
      list.scrollTop = y;
      list.scrollLeft = x;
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
      $("#qdFooter") || $("footer"),
      document.body,
    ].filter(Boolean);
    for (const el of targets)
      observer.observe(
        el,
        el === document.body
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
