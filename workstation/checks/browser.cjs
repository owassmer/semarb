// Default: local supervised recorder + Lab. LAB_ONLY=1: an empty session
// and the standalone simulation, independent of any operator credentials.
const assert = require("node:assert/strict");
const { chromium } = require("playwright-core");
const { spawn } = require("node:child_process");
const { once } = require("node:events");
const { createInterface } = require("node:readline");
const path = require("node:path");
const root = path.resolve(__dirname, "../..");
const labOnly = process.env.LAB_ONLY === "1";
async function run() {
  const child = spawn(
    process.env.PYTHON || "python3",
    labOnly
      ? [
          "-c",
          [
            "from workstation.__main__ import server",
            "from workstation.observer import Session",
            "session = Session()",
            "session.status('Supervisor unavailable')",
            "http, url = server(session)",
            "print('SemArb')",
            "print(url, flush=True)",
            "http.serve_forever()",
          ].join("\n"),
        ]
      : ["-m", "workstation", "--no-open", "--source", "local"],
    { cwd: root, stdio: ["ignore", "pipe", "inherit"] },
  );
  const closed = once(child, "close");
  let browser;
  try {
    const lines = createInterface({ input: child.stdout })[
      Symbol.asyncIterator
    ]();
    await lines.next();
    const { value: url } = await lines.next();
    assert(url.startsWith("http://127.0.0.1:"));
    browser = await chromium.launch(
      process.env.CHROMIUM_PATH
        ? { executablePath: process.env.CHROMIUM_PATH }
        : { channel: "chrome" },
    );
    const context = await browser.newContext({
      viewport: { width: 1440, height: 900 },
    });
    const errors = [];
    context.on("page", (page) => {
      page.setDefaultTimeout(8000);
      page.on("pageerror", (e) => {
        console.error(e);
        errors.push(e.message);
      });
      page.on("console", (m) => {
        if (m.type() === "error") errors.push(m.text());
      });
      page.on("request", (req) => {
        if (!req.url().startsWith(url) && !req.url().startsWith("data:"))
          errors.push("Unexpected network access");
      });
    });
    const click = (page, key) =>
      page.locator(`[data-act="${key}"]:visible`).first().click();
    const see = (page, s, t) =>
      page.waitForFunction(
        ([s, t]) => document.querySelector(s)?.textContent.includes(t),
        [s, t],
      );
    const key = (p, k) => p.keyboard.press(k);
    async function shot(p, name) {
      if (!process.env.PREVIEW) return;
      await p.mouse.move(2, 2);
      await p.evaluate(() => document.fonts.ready);
      await p.waitForTimeout(120);
      await p.screenshot({
        path: path.join(process.env.PREVIEW, name + ".png"),
        fullPage: true,
      });
    }
    const p = await context.newPage();
    await p.goto(url);
    let pinned;
    if (labOnly) {
      await see(p, "#chart h1", "Supervisor unavailable");
      assert.equal(await p.locator("[data-act=export]:visible").count(), 0);
      assert.equal(await p.locator("#chart a").getAttribute("href"), "lab");
      await click(p, "help");
      await see(p, "#sheet", "Session details");
      await key(p, "Escape");
      await shot(p, "Waiting");
    } else {
      await p.waitForSelector(".markets", { timeout: 90000 });
      assert(
        !(await p
          .locator("body")
          .innerText()
          .then((s) => s.includes("1,248,420"))),
      );
      await shot(p, "Shadow");
      const first = await p.locator(".window").textContent();
      console.log("First:", first, await p.locator("#firm").innerText());
      await click(p, "journal");
      await see(p, ".sourceState", "Pinned");
      await see(p, "#inspector", "Write attempts");
      await shot(p, "Execution");
      pinned = Number(await p.locator("#timeline").inputValue());
      await click(p, "policy");
      await see(p, "#inspector", "Selector dispatch flag");
      await shot(p, "Policy");
      await click(p, "tab:6");
      if (await p.locator('[data-act="basket:0"]').count()) {
        await click(p, "basket:0");
        await see(p, "#inspector", "Historical basket");
        await shot(p, "Basket");
        console.log("Historical basket drill-down OK");
      }
      await click(p, "decision");
      await click(p, "lens:1");
      await see(p, ".witness", "One evaluated state");
      await shot(p, "Admission");
      await click(p, "tab:2");
      await p.waitForSelector("#blotter table");
      await click(p, "pool:0");
      await see(p, "#inspector", "Private amounts not included");
      await click(p, "tab:4");
      await click(p, "tab:5");
    }
    assert(!(await p.locator("body").innerText()).includes("1,248,420"));
    const lab = await context.newPage();
    await lab.goto(url + "lab");
    await lab.waitForSelector(".front");
    await see(lab, "#chart", "+$336");
    await shot(lab, "Frontier");
    await key(lab, "/");
    const search = lab.locator("#sheet input");
    await search.fill("no match anywhere");
    await key(lab, "Enter");
    await see(lab, "#sheet", "No matches");
    await search.fill("tool");
    await key(lab, "ArrowDown");
    await see(lab, "#results [aria-selected=true]", "Positions");
    await key(lab, "Enter");
    await lab.waitForSelector(".positions");
    await key(lab, "4");
    await click(lab, "color");
    await click(lab, "theme:alabaster");
    await lab.waitForSelector("body.light");
    await click(lab, "color");
    await click(lab, "theme:aether");
    await lab.waitForSelector("body:not(.light)");
    const splitter = lab.locator('[data-grip="left"]');
    const before = Number(await splitter.getAttribute("aria-valuenow"));
    await splitter.press("ArrowRight");
    assert(Number(await splitter.getAttribute("aria-valuenow")) > before);
    await click(lab, "reset");
    assert.equal(Number(await splitter.getAttribute("aria-valuenow")), before);

    const mirror = context.waitForEvent("page");
    await click(lab, "monitor");
    const display = await mirror;
    await display.waitForSelector(".display table");
    await display.waitForSelector("header .sample i");
    assert.equal(await display.locator(".display [data-act]").count(), 0);
    await click(lab, "color");
    await click(lab, "theme:alabaster");
    await display.waitForSelector("body.light");
    await click(lab, "color");
    await click(lab, "theme:aether");
    await display.waitForSelector("body:not(.light)");
    await display.selectOption("select", "chart");
    await see(display, "#chart", "+$336");
    await click(lab, "plan:2");
    await see(lab, "#chart", "+$184");
    await see(lab, "#inspector", "1,420");
    await click(lab, "window");
    await see(lab, "#chart", "4 min funding buffer");
    await see(display, "#chart", "4 min funding buffer");
    await display.close();
    await shot(lab, "Timing");
    for (const [i, phrase] of [
      "Local cash only",
      "Credit timing uncertain",
      "4 min funding buffer",
      "Local release in window",
    ].entries()) {
      await click(lab, "duration:" + i);
      await see(lab, "#chart", phrase);
    }
    await key(lab, "0");
    await key(lab, "1");
    await lab.waitForSelector("#plot");
    const plot = lab.locator("#chartbox");
    await plot.press("Home");
    assert.match(await plot.getAttribute("aria-valuetext"), /08:00 ET, \$0/);
    await plot.press("ArrowRight");
    assert.match(await plot.getAttribute("aria-valuetext"), /08:05 ET, \+\$40/);
    await plot.press("End");
    await see(lab, "#plotvalue", "+$8,420");
    await plot.blur();
    await shot(lab, "Portfolio");
    await click(lab, "issue:0");
    await see(lab, "#inspector", "4 contracts");
    await key(lab, "0");
    await key(lab, "3");
    await lab.waitForSelector(".riskmap");
    await shot(lab, "Stress");
    await click(lab, "impact:3-1");
    await see(lab, "#inspector", "3,710");
    await key(lab, "5");
    await click(lab, "pool:0");
    await see(lab, "#inspector", "207,000");
    await key(lab, "6");
    await click(lab, "cost:1");
    await key(lab, "/");
    await lab.locator("input").fill("P-0758");
    await key(lab, "Enter");
    await see(lab, "#inspector", "P-0758");
    await click(lab, "control");
    await click(lab, "confirm");
    await see(lab, "footer", "Entries paused");
    await key(lab, "0");
    await key(lab, "4");
    for (const [w, h] of [
      [1440, 900],
      [1280, 800],
      [1024, 768],
      [840, 610],
      [768, 960],
      [390, 844],
      [320, 680],
    ]) {
      for (const view of [lab, p]) {
        await view.setViewportSize({ width: w, height: h });
        await view.waitForTimeout(100);
        const over = await view.evaluate(() => [
          document.body.scrollWidth > innerWidth,
          document.body.scrollHeight > innerHeight,
          [
            ...document.querySelectorAll(
              "header,.stat,.head,.plotvalue,.issue,.market,.release,.scope,.preview,.legend,.choices button",
            ),
          ]
            .filter(
              (el) =>
                el.scrollWidth > el.clientWidth + 3 ||
                el.scrollHeight > el.clientHeight + 3,
            )
            .map((el) => el.className),
        ]);
        if (over[0] || over[1] || over[2].length)
          errors.push([w, view === lab ? "lab" : "shadow", over]);
        if (view === lab || labOnly) {
          const target = view === lab ? "#chart .front" : "#chart .empty h1";
          const bounds = await view.locator(target).boundingBox();
          assert(
            bounds &&
              bounds.height > 22 &&
              bounds.y >= 0 &&
              bounds.y + bounds.height <= h,
            `${target} is clipped at ${w}x${h}: ${JSON.stringify(bounds)}`,
          );
          const covered = await view.locator(target).evaluate((el) => {
            const r = el.getBoundingClientRect();
            return !el.contains(
              document.elementFromPoint(
                r.left + r.width / 2,
                r.top + r.height / 2,
              ),
            );
          });
          assert(!covered, `${target} obscured at ${w}x${h}`);
        }
        if (w === 390)
          await shot(view, view === lab ? "MobileLab" : "MobileShadow");
      }
    }
    await key(lab, "1");
    const row = lab.locator(".orders .rowkey").first();
    await row.press("Enter");
    await see(lab, "#inspector", "R-0814");
    assert(await lab.locator("#blotter").evaluate((node) => node.inert));
    await key(lab, "Escape");
    await lab.waitForSelector("#inspector", { state: "hidden" });
    assert(!(await lab.locator("#blotter").evaluate((node) => node.inert)));
    await click(lab, "tray");
    await click(lab, "issue:1");
    await see(lab, "#chart", "Local release in window");
    if (!labOnly) {
      await p.setViewportSize({ width: 1440, height: 900 });
      await p.waitForFunction(
        (n) => +document.querySelector("#timeline").max > n,
        pinned,
        { timeout: 75000 },
      );
      assert.equal(Number(await p.locator("#timeline").inputValue()), pinned);
      const latest = () =>
        p.waitForFunction(() => {
          const [a, b] = document
            .querySelector(".window")
            .textContent.split(" · ")[1]
            .split(" / ");
          return a === b && +a > 1;
        });
      await click(p, "latest");
      await latest();
      await click(p, "decision");
      const current = Number(await p.locator("#timeline").inputValue());
      await key(p, "[");
      await see(p, ".window", " · " + (current - 1) + " /");
      await see(p, ".sourceState", "Pinned");
      await key(p, "]");
      await see(p, ".window", " · " + current + " /");
      await key(p, "End");
      await latest();
      await click(p, "lens:2");
      await shot(p, "Activity");
      console.log("Updated:", await p.locator(".window").textContent());
    }
    assert.equal(p.url(), url);
    assert.deepEqual(errors, []);
    console.log(
      (labOnly ? "Empty observer" : "Live shadow and history") +
        ", scenario separation, frontier, clocks, stresses, local controls and 7 viewports OK",
    );
  } finally {
    await browser?.close();
    if (child.exitCode === null) {
      child.kill();
      await closed;
    }
  }
}
run().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
