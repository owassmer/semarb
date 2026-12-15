// Live Ashburn (probe-2) Quant Desk OS & Scenario Lab end-to-end Playwright check across 7 viewports.
const assert = require("node:assert/strict");
const { chromium } = require("playwright-core");
const { spawn } = require("node:child_process");
const { once } = require("node:events");
const { createInterface } = require("node:readline");
const fs = require("node:fs");
const path = require("node:path");

const root = path.resolve(__dirname, "../..");

async function run() {
  const args = ["-m", "workstation", "--no-open", "--source", "probe-2"];
  if (process.env.BALANCES === "1") args.push("--balances");
  if (process.env.SNAPSHOT) {
    args.length = 0;
    args.push("-m", "workstation", "--no-open", "--snapshot", process.env.SNAPSHOT);
    if (process.env.BALANCES === "1") args.push("--balances");
  }
  const child = spawn(process.env.PYTHON || "python3", args, {
    cwd: root,
    stdio: ["ignore", "pipe", "inherit"],
  });
  let browser;
  try {
    const lines = createInterface({ input: child.stdout })[Symbol.asyncIterator]();
    await lines.next();
    const { value: url } = await lines.next();
    assert(url && url.startsWith("http://127.0.0.1:"), `Unexpected URL: ${url}`);

    if (process.env.PREVIEW) fs.mkdirSync(process.env.PREVIEW, { recursive: true });

    browser = await chromium.launch({ channel: "chrome", headless: true });
    const context = await browser.newContext({ viewport: { width: 1440, height: 900 } });
    const errors = [];
    context.on("page", (page) => {
      page.setDefaultTimeout(12000);
      page.on("pageerror", (e) => {
        console.error("PAGEERROR:", e);
        errors.push("pageerror: " + e.message);
      });
      page.on("console", (m) => {
        if (m.type() === "error") errors.push("console: " + m.text());
      });
      page.on("request", (req) => {
        const u = req.url();
        if (!u.startsWith(url) && !u.startsWith("data:") && !u.startsWith("blob:"))
          errors.push("Unexpected network access: " + u);
      });
    });

    const click = (page, key) =>
      page.locator(`[data-act="${key}"]:visible`).first().click();

    async function shot(p, name) {
      if (!process.env.PREVIEW) return;
      await p.mouse.move(2, 2);
      await p.evaluate(() => document.fonts.ready);
      await p.waitForTimeout(180);
      await p.screenshot({
        path: path.join(process.env.PREVIEW, name + ".png"),
        fullPage: false,
      });
    }

    const p = await context.newPage();
    await p.goto(url);
    await p.waitForSelector("body.ashburn #deskShell .qd-heroGrid", { timeout: 60000 });

    const bodyText = await p.locator("#deskShell").innerText();
    assert(!bodyText.includes("1,248,420"), "Lab data leaked into live desk!");
    assert(!bodyText.includes("U30490765"), "Raw IBKR account leaked!");
    if (process.env.BALANCES !== "1") {
      assert(bodyText.includes("Masked"), "Expected redacted balance indicator!");
    }

    console.log("Overview KPIs:", (await p.locator(".qd-heroGrid").innerText()).replace(/\s+/g, " "));

    // 1. Overview (Aether signature default: Live Fold Lag + Bankroll Donut + Animated Pipeline)
    await p.waitForSelector("#qdPulseSvg");
    await p.waitForSelector(".qd-donutSvg");
    const pBox = await p.locator("#qdPulseStage").boundingBox();
    await p.mouse.move(pBox.x + pBox.width * 0.65, pBox.y + pBox.height * 0.45);
    await p.waitForTimeout(120);
    await shot(p, "01_Overview_Aether");

    // Toggle Tape Velocity mode on Overview
    await click(p, "qd-pulse-mode:tape");
    await p.waitForTimeout(120);
    await shot(p, "01b_Overview_TapeVelocity");
    await click(p, "qd-pulse-mode:catalog");

    // 2. Decisions workspace: Compute River + Scaling Scatter + Refusal Treemap
    await click(p, "qd-view:decisions");
    await p.waitForSelector("#qdDecChartStage");
    await click(p, "qd-dec-sub:selected");
    const box = await p.locator("#qdDecChartStage").boundingBox();
    await p.mouse.move(box.x + box.width * 0.72, box.y + box.height * 0.5);
    await p.waitForSelector("#qdDecTip.show");
    if (process.env.PREVIEW) {
      await p.evaluate(() => document.fonts.ready);
      await p.screenshot({ path: path.join(process.env.PREVIEW, "02_Decisions_River.png"), fullPage: false });
    }

    await click(p, "qd-dec-metric:scatter");
    await click(p, "qd-dec-sub:refusals");
    await p.waitForSelector(".qd-treemap");
    await shot(p, "03_Decisions_Scatter_Treemap");

    // 3. Capital workspace: Donut + Pool Conservation Matrix + Inspector
    await click(p, "qd-view:capital");
    await p.waitForSelector(".qd-poolMatrix");
    await p.locator(".qd-poolCell").first().click();
    await p.waitForSelector("#qdBody.inspector-open");
    await shot(p, "04_Capital_Matrix_Inspector");
    await click(p, "dismiss");

    // 4. Intelligence workspace: Trapezoid Funnel SVG + Continuous Heat Strata (Retained)
    await click(p, "qd-view:intelligence");
    await p.waitForSelector(".qd-funnelSvg");
    await click(p, "qd-strata-metric:retained");
    await shot(p, "05_Intelligence_Funnel_Heatmap");

    // 5. Universe workspace: Interactive 16-Feed Constellation SVG + hover
    await click(p, "qd-view:universe");
    await p.waitForSelector("#qdConstellationSvg");
    const cNode = await p.locator(".qd-cNode").first().boundingBox();
    if (cNode) await p.mouse.move(cNode.x + cNode.width / 2, cNode.y + cNode.height / 2);
    await p.waitForTimeout(120);
    if (process.env.PREVIEW) {
      await p.evaluate(() => document.fonts.ready);
      await p.screenshot({ path: path.join(process.env.PREVIEW, "06_Universe_Constellation.png"), fullPage: false });
    }

    // 6. Systems workspace on Terminal (OLED) theme + Inspector
    await click(p, "qd-view:systems");
    await p.waitForSelector(".qd-procChart");
    const logText = await p.locator(".qd-logBox").innerText();
    assert(!logText.includes("U30490765"), "Raw IBKR account leaked into logs!");
    assert(!logText.includes("88ec5d67-7b23-4980-a70b-9962d986ff31"), "Raw PMUS account leaked into logs!");
    await click(p, "color");
    await click(p, "theme:terminal");
    await click(p, "unit:semarb-desk.service");
    await p.waitForSelector("#qdInspector .qd-pre");
    await shot(p, "07_Systems_Terminal_OLED");
    await click(p, "dismiss");

    // 7. Overview on Alabaster (Swiss Daylight) theme
    await click(p, "qd-view:overview");
    await click(p, "color");
    await click(p, "theme:alabaster");
    await shot(p, "08_Overview_Alabaster_Light");

    // 8. Venue cross-filter + Space pause/resume + Spotlight Command Palette (/) + Linked Monitor
    await p.selectOption("#qdVenueSelect", "polymarket-us");
    await p.waitForSelector(".qd-clearVenue");
    await p.keyboard.press("0");
    await p.waitForSelector(".qd-clearVenue", { state: "detached" });

    await p.keyboard.press(" ");
    await p.waitForFunction(() => document.querySelector(".qd-livePill")?.textContent.includes("Paused"));
    await p.keyboard.press("End");
    await p.waitForFunction(() => !document.querySelector(".qd-livePill")?.textContent.includes("Paused"));

    await p.keyboard.press("/");
    await p.locator("#sheet input").fill("capital");
    await p.keyboard.press("Enter");
    await p.waitForSelector(".qd-venueCards");

    const mirrorWait = context.waitForEvent("page");
    await click(p, "monitor");
    const mirror = await mirrorWait;
    await mirror.waitForSelector(".display #qdCanvas");
    await mirror.close();

    await click(p, "color");
    await click(p, "theme:aether");
    await click(p, "qd-view:overview");

    // 9. Strict zero-overflow check across all 7 desktop/tablet/mobile viewports
    for (const [w, h] of [
      [1440, 900],
      [1280, 800],
      [1024, 768],
      [840, 610],
      [768, 960],
      [390, 844],
      [320, 680],
    ]) {
      await p.setViewportSize({ width: w, height: h });
      await p.waitForTimeout(140);
      const over = await p.evaluate(() => [
        document.documentElement.scrollWidth > innerWidth,
        document.body.scrollHeight > innerHeight,
        [
          ...document.querySelectorAll(
            ".qd-topbar,.qd-kpi,.qd-triageRow,.qd-navBtn,.qd-footer",
          ),
        ]
          .filter(
            (el) =>
              el.clientWidth > 0 &&
              el.clientHeight > 0 &&
              (el.scrollWidth > el.clientWidth + 3 ||
                el.scrollHeight > el.clientHeight + 3),
          )
          .map((el) => `${el.className}(${el.scrollWidth}>${el.clientWidth},${el.scrollHeight}>${el.clientHeight})`),
      ]);
      if (over[0] || over[1] || over[2].length) {
        errors.push(`overflow@${w}x${h}: ${JSON.stringify(over)}`);
      }
      if (w === 390) await shot(p, "09_Mobile_390");
    }

    // 10. Scenario Lab still clean & independent
    const lab = await context.newPage();
    await lab.setViewportSize({ width: 1440, height: 900 });
    await lab.goto(url + "lab");
    await lab.waitForSelector(".front");
    await lab.waitForSelector("#firm .stat");

    assert.deepEqual(errors, [], `Browser check errors:\n${errors.join("\n")}`);
    console.log("Quant Desk OS Live: all 6 workspaces, interactive chart, inspector, palette, monitor, privacy, Lab & 7 viewports OK!");
  } finally {
    await browser?.close();
    if (child.exitCode === null) {
      child.kill();
      await once(child, "exit");
    }
  }
}

run().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
