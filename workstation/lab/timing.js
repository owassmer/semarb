// Independent design study. Illustrative comparisons only, not trading or funding logic.
// The windows are scenario inputs, not measured delays or a forecast of future depth.
const cases = [
  {
    minutes: 5,
    stop: "14:35",
    headline: "Local cash only",
    subtitle: "Earliest credit arrives 3 min late.",
    xfer: "Late · 3–11m",
    wait: "Late · 25m",
    creditStyle: "loss",
    waitStyle: "loss",
    rows: [
      ["Available now", "$6,500"],
      ["Net floor · full fill", "+$58"],
      ["Transfer fee at risk", "$18"],
    ],
    note: "No full-size funding route fits. A late transfer could still incur a fee.",
  },
  {
    minutes: 12,
    stop: "14:42",
    headline: "Credit timing uncertain",
    subtitle: "The credit window spans the cutoff by ±4 min.",
    xfer: "−4 to +4m",
    wait: "Late · 18m",
    creditStyle: "warn",
    waitStyle: "loss",
    rows: [
      ["Earliest credit", "14:38"],
      ["Depth cutoff", "14:42"],
      ["Latest credit", "14:46"],
    ],
    note: "Full size depends on when cash arrives. No fill probability is assigned.",
  },
  {
    minutes: 20,
    stop: "14:50",
    headline: "4 min funding buffer",
    subtitle: "Latest assumed credit 14:46 ET · depth through 14:50 ET",
    xfer: "4–12m early",
    wait: "Late · 10m",
    creditStyle: "estimate",
    waitStyle: "loss",
    rows: [
      ["Local release", "10 min late"],
      ["Transfer credit", "4–12 min early"],
      ["Settlement estimate", "15:00 ET"],
    ],
    note: "Credit precedes the assumed cutoff. Matching, fees and fill risk still apply.",
  },
  {
    minutes: 40,
    stop: "15:10",
    headline: "Local release in window",
    subtitle: "10 min left if settlement credits at 15:00.",
    xfer: "24–32m early",
    wait: "10m early*",
    creditStyle: "estimate",
    waitStyle: "estimate",
    rows: [
      ["Expected release", "$48,000"],
      ["Time to cutoff", "10 min"],
      ["Transfer fee avoided", "$18*"],
    ],
    note: "If size and price persist, waiting avoids the $18 fee. The release is projected, not spendable.",
  },
];
let caseIndex = 2;
const timing = () => book === 2 && tab === 3;
const choiceLegs = [
  {
    title: "Existing balance",
    at: "14:30",
    fund: "$6,500",
    amount: "$6,500",
    fee: "$0",
    net: "+$58",
    loss: "$110",
    tau: "1h 42m",
    brief:
      "Local cash covers a partial basket allocation. No external credit required.",
  },
  {
    title: "Treasury transfer",
    at: "14:38–14:46",
    fund: "+$32,000",
    amount: "$38,500",
    fee: "$18",
    net: "+$336",
    loss: "$610",
    tau: "1h 58m",
    brief:
      "The $336 floor is net of the $18 fee and conditional on completed fills at the quoted size. A credit is not a fill.",
  },
  {
    title: "Wait for settlement",
    at: "15:00 est.",
    fund: "+$48,000",
    amount: "$38,500",
    fee: "$0",
    net: "Reprice",
    loss: "Recheck",
    tau: "Recheck",
    brief:
      "Only the event-clearing release is local. The $82,000 due at digital clearing at 14:45 is in another pool. Reprice and recheck size after credit.",
  },
];
function timingPanel() {
  const a = cases[caseIndex];
  return `<div class="head timehead"><h2>Depth horizon</h2>${badge("What-if")}<div class="spacer"></div>${lab("Assumed")}${tabs(
    "duration",
    cases.map((c, i) => [i, c.minutes + "m"]),
    caseIndex,
  )}</div>
 <div class="horizon" style="--stop:${(100 * a.minutes) / 45}%">
  <div class="keyresult" aria-live="polite"><div><strong>${a.headline}</strong><small>${a.subtitle}</small></div>${link("assumptions", "Inputs")}</div>
  <div class="races">
    <div class="legendaxis">TIME · ET</div><div class="times">${["14:30", "14:45", "15:00", "15:15"].map((t) => `<time>${t}</time>`).join("")}</div>
    <div class="rlabel">Price &amp; size<small>$38,500</small></div><div class="lane"><span class="life"></span><i class="stopLabel ${caseIndex === 3 ? "leftward" : ""}">${a.stop}</i></div>
    <div class="rlabel">Treasury<small>+$32,000</small></div><div class="lane"><span class="credit"></span><i class="creditLabel">14:38–14:46</i></div>
    <div class="rlabel">Settlement<small>+$48,000</small></div><div class="lane"><span class="when"></span><i class="atLabel">15:00</i></div>
    <div class="cutoff" aria-hidden="true"><i></i></div>
  </div>
  <div class="timekeys"><span>Depth assumption</span><span>Credit range</span><span>Expected release</span></div>
 </div>`;
}
function timingTable() {
  const a = cases[caseIndex],
    options = choiceLegs.map((o, i) =>
      row(
        "route:" + i,
        [
          o.title,
          o.at,
          o.amount,
          o.fee,
          `<span class="${i === 2 ? "dim" : "estimate"}">${i === 1 && caseIndex === 0 ? "—" : o.net}</span>`,
          o.loss,
          `<span class="${["", a.creditStyle, a.waitStyle][i]}">${["Available", a.xfer, a.wait][i]}</span>`,
        ],
        inspector === "route:" + i ? "picked" : "",
      ),
    );
  return {
    tools: link("assumptions", "Assumptions"),
    content:
      grid(
        [
          "Event clearing",
          "Credit ET",
          "Target size",
          "Rail fee",
          "Net floor¹",
          "Reserve",
          "Timing",
        ],
        options.join(""),
        "routegrid",
      ) +
      `<div class="casefoot">¹ Conditional on complete fills at current prices. Timing measures credit against assumed depth, not execution.</div><div class="caseband"><div class="flowhead"><h3>Binding constraint · local cash</h3>${link("go:capital", "Cash pools")}</div><div class="allocationdata">${[
        ["Firm free cash", "$386,420"],
        ["At event clearing", "$6,500"],
        ["Full size", "$38,500"],
        ["Local gap", "$32,000"],
      ]
        .map(([k, v]) => `<div>${lab(k)}<b>${v}</b></div>`)
        .join("")}</div></div>`,
  };
}
function timingDetail(key) {
  const c = cases[caseIndex];
  if (key === "assumptions")
    return [
      "Event spreads · simulation",
      "Scenario inputs",
      rows([
        ["As of", "14:30 ET"],
        ["Price & size unchanged", c.minutes + " min"],
        ["Treasury credit · assumed", "8–16 min"],
        ["Local release · projected", "15:00 ET"],
        ["Current depth", "$38,500"],
        ["Local free cash", "$6,500"],
      ]) +
        `<p>The time presets are stress assumptions, not live estimates. The credit interval is independent of capital recovery. No latency distribution, partial-fill probability or future depth is known.</p><p>The $48,000 release assumes separate existing positions settle at event clearing. Other pools require a transfer.</p>` +
        link("window", "Compare routes"),
    ];
  if (key.startsWith("route:")) {
    const n = +key.split(":")[1],
      l = choiceLegs[n];
    return [
      "CPI basket · conditional",
      l.title,
      rows([
        ["Credit", l.at],
        ["Cash", l.fund],
        ["Size cap", l.amount],
        ["Floor on complete fills", l.net],
        ["Loss reserve", l.loss],
        ["Est. recovery", l.tau],
      ]) +
        `<p>${l.brief}</p>` +
        link("window", "Compare routes"),
    ];
  }
  return [
    "CPI basket  /  event clearing",
    "Funding decision",
    `<div class="windowDetail">${rows(c.rows)}${subhead("Full vs. local · if filled")}${rows(
      [
        ["Net floor change*", caseIndex === 0 ? "Outside window" : "+$278"],
        ["Additional loss reserve", caseIndex === 0 ? "—" : "+$500"],
        ["Est. recovery change", caseIndex === 0 ? "—" : "+16 min"],
      ],
    )}<p>* Completed fills only. ${c.note}</p>${link("assumptions", "Scenario inputs")}</div>`,
  ];
}
function updateTiming() {
  const pane = $("#chart");
  pane.innerHTML = timing()
    ? timingPanel()
    : tab === 3
      ? frontier()
      : tab === 2
        ? links()
        : chartPanel();
  pane.setAttribute(
    "aria-label",
    timing()
      ? "CPI basket funding window"
      : tab === 3
        ? "Capital frontier"
        : tab === 2
          ? "Shared exposures"
          : "Performance",
  );
  draw();
}
function chooseDuration(n) {
  caseIndex = n;
  historyKeys = [];
  updateTiming();
  inspect("window", false);
  $("#app").classList.remove("showDetail");
}
function openFunding() {
  tab = 3;
  focusBook(2, "window");
  $("#app").classList.remove("showDetail");
}
