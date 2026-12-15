function entry() {
  $("#entry").innerHTML = route(
    "control",
    icon(paused ? "play" : "pause", 13) +
      `<span>${paused ? "Resume" : "Pause"} entries</span>`,
    "control",
  );
  $("footer").innerHTML = statusBar();
  document.body.classList.toggle("paused", paused);
  $("#entry button").setAttribute(
    "aria-label",
    paused ? "Resume simulated entries" : "Pause simulated entries",
  );
}
function context() {
  $("#context").innerHTML = route(
    "focus:-1",
    icon("stack", 14) + scope() + (book !== -1 ? icon("close", 13) : ""),
    "scope " + (book === -1 ? "" : "linked"),
  );
}
function focusBook(i, key) {
  $("#app").classList.remove("showTray");
  // Allocation is a comparison across books, except the CPI funding window.
  // When a book outside that scenario is chosen, show its positions.
  if (tab === 3 && i >= 0 && i !== 2) tab = 1;
  book = i;
  context();
  $("#books").innerHTML = portfolios();
  updateTiming();
  $("#alerts").innerHTML = exceptions();
  historyKeys = [];
  inspect(key || (book < 0 ? "" : "book:" + book), false);
  draw();
  $(".book.chosen").scrollIntoView({ inline: "nearest", block: "nearest" });
}
function lower() {
  const area = $("#blotter"),
    old = area.querySelector(".grid"),
    previous = old?.scrollTop || 0,
    prevX = old?.scrollLeft || 0;
  const kind = tab + "-" + book + "-" + orderView;
  area.innerHTML = blotter();
  if (area.dataset.kind === kind && area.querySelector(".grid")) {
    area.querySelector(".grid").scrollTop = previous;
    area.querySelector(".grid").scrollLeft = prevX;
  }
  area.dataset.kind = kind;
}
function setTool(n) {
  tab = n;
  if (tab === 3 && book !== 2 && book !== -1) focusBook(-1);
  updateTiming();
  historyKeys = [];
  inspect(
    timing()
      ? "window"
      : tab === 3
        ? "plan:" + plan
        : book >= 0
          ? "book:" + book
          : "",
    false,
  );
  $("#app").classList.remove("showTray", "showDetail");
  $(".modules [aria-pressed=true]").scrollIntoView({
    block: "nearest",
    inline: "nearest",
  });
}
function customDetail(key) {
  if (key.startsWith("impact:")) return impact(key);
  if (key === "window" || key === "assumptions" || key.startsWith("route:"))
    return timingDetail(key);
  if (key.startsWith("stress:")) {
    const n = +key.split(":")[1];
    const [title, sub, value] = scenarios[n];
    return [
      "Firm stress · USD",
      title,
      big("Change vs. current marks", cash(value)) +
        `<p>${sub}</p>` +
        books
          .map((b, i) => listItem("book:" + i, b.name, signed(b.stress[n])))
          .join("") +
        link("limits", "Loss limits"),
    ];
  }
  return detail(key);
}
function inspect(key, push = true) {
  if (key !== inspector && push) historyKeys.push(inspector);
  inspector = key;
  $("#app").classList.toggle("showDetail", !!key);
  const node = $("#inspector");
  node.classList.toggle("show", !!key);
  node.classList.remove("tall");
  if (!key) {
    historyKeys = [];
    node.innerHTML = releaseSchedule();
  } else {
    const [tag, title, content] = customDetail(key);
    node.innerHTML = `<div class="head detailtitle">${historyKeys.length ? tool("back", "Previous detail", "prev") : ""}<h2>${title}</h2><div class="spacer"></div>${tool("expand", "Expand inspector", "expand")}${tool("dismiss", "Close inspector", "close")}</div><div class="scroll details">${lab(tag)}${content}</div>`;
  }
  lower();
}
function popup(key) {
  const [tag, title, body] = detail(key);
  showDialog(tag, title, body);
}
function search() {
  const choices = [
    ...cols.map((s, i) => ["tab:" + i, s, "Tool " + (i + 1)]),
    ["focus:-1", "All books", "0"],
    ...books.map((b, i) => [
      "focus:" + i,
      b.name + " · " + b.instrument,
      b.strategy,
    ]),
    ...orders.map((o, i) => [
      "findorder:" + i,
      o.id + " · " + o.act + " · " + books[o.book].name,
      o.state,
    ]),
    ...cashPools.map(([n], i) => ["pool:" + i, n, "Cash"]),
    ...plans.map((p, i) => ["findplan:" + i, p.label, "Allocation"]),
    ["limits", "Loss budget", "Firm"],
    ["closeout", "Liquidation estimate", "Firm"],
    ["costs", "Fees & execution costs", "Firm"],
  ];
  searchDialog("Scenario lab", "Book, order ID, pool or tool", choices);
}
function selectOrder(i) {
  tab = 0;
  orderView = "all";
  focusBook(orders[i].book, "order:" + i);
}
function act(key) {
  if (commonAction(key) !== false) return;
  const [action, arg] = key.split(":");
  const n = Number(arg),
    sheet = $("#sheet");
  if (sheet.open) sheet.close();
  switch (action) {
    case "close":
      return;
    case "tray":
      $("#app").classList.toggle("showTray");
      return;
    case "simulation":
    case "control":
      return popup(action);
    case "search":
      return search();
    case "confirm":
      paused = !paused;
      return entry();
    case "compare":
      layout.compare = !layout.compare;
      save();
      draw();
      return;
    case "back":
      return inspect(historyKeys.pop() || "", false);
    case "dismiss":
      return inspect("", false);
    case "focus":
    case "book":
      focusBook(n);
      if (action === "focus")
        $("#app").classList.remove("showDetail", "showTray");
      return;
    case "tab":
      return setTool(n);
    case "go":
      return setTool(
        { capital: 4, execution: 0, risk: 2, performance: 5 }[arg],
      );
    case "horizon":
    case "period":
      period = n;
      $("#books").innerHTML = portfolios();
      $(".book.chosen").scrollIntoView({ block: "nearest", inline: "nearest" });
      updateTiming();
      if (action === "horizon") inspect("periodInfo", false);
      return;
    case "metric":
      metric = arg;
      updateTiming();
      return;
    case "orders":
      orderView = arg;
      lower();
      return;
    case "findorder":
      return selectOrder(n);
    case "findplan":
      return reviewPlan(n);
    case "select":
      reviewPlan(n);
      $("#app").classList.remove("showDetail");
      $("#chart .marker[aria-pressed=true]")?.focus();
      return;
    case "duration":
      return chooseDuration(n);
    case "window":
      return openFunding();
    case "issue": {
      const a = issues[n];
      if (a.action.startsWith("plan:")) return openFunding();
      if (a.action.startsWith("order:")) selectOrder(+a.action.split(":")[1]);
      else {
        tab = 1;
        focusBook(a.book, a.action);
      }
      break;
    }
    case "plan":
      return reviewPlan(n);
    case "frontier":
      reviewPlan(plan);
      $("#app").classList.remove("showDetail");
      return;
    case "impact":
      risk = Number(arg.split("-")[1]);
      updateTiming();
      inspect(key);
      break;
    case "stress":
      risk = n;
      updateTiming();
      inspect(key);
      break;
    default:
      inspect(key);
  }
  $("#app").classList.remove("showTray");
}
document.addEventListener("click", (e) => {
  const el = e.target.closest("[data-act]");
  if (el) act(el.dataset.act);
  else if (e.target === $("#sheet")) $("#sheet").close();
});
document.addEventListener("keydown", (e) => {
  if ($("#sheet").open || e.altKey) return;
  if ($("#colors")) {
    if (e.key === "Escape") hideColors();
    return;
  }
  if ((e.metaKey || e.ctrlKey) && e.key !== "k") return;
  if (e.key === "/" || ((e.metaKey || e.ctrlKey) && e.key === "k")) {
    e.preventDefault();
    search();
    return;
  }
  if (/^[1-6]$/.test(e.key)) return setTool(Number(e.key) - 1);
  if (e.key === "?") return popup("simulation");
  if (e.key === "0") return focusBook(-1);
  if (e.key === "Escape") {
    if ($("#app").classList.contains("showTray")) act("tray");
    else if (mobile.matches && $("#app").classList.contains("showDetail"))
      act("dismiss");
    else if (inspector) act("back");
    else focusBook(-1);
  }
  if (e.key === "ArrowUp" || e.key === "ArrowDown") {
    e.preventDefault();
    focusBook(
      Math.min(
        books.length - 1,
        Math.max(-1, book + (e.key === "ArrowUp" ? -1 : 1)),
      ),
    );
    $(".book.chosen").scrollIntoView({ block: "nearest" });
  }
});
mount(
  commandBar,
  limitsBar,
  () => {
    entry();
    tab = 3;
    focusBook(-1, "plan:1");
    $("#app").classList.remove("showDetail");
  },
  draw,
);
document.fonts.ready.then(draw);
