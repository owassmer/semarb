// Run against a generated fixture, a saved session or the read-only Ashburn observer.
// PREVIEW writes screenshots of the session to a local directory only on request.
const assert = require("node:assert/strict");
const { chromium } = require("playwright-core");
const { spawn, execFileSync } = require("node:child_process");
const { once } = require("node:events");
const { createInterface } = require("node:readline");
const fs = require("node:fs");
const path = require("node:path");

const os = require("node:os");
const root = path.resolve(__dirname, "../..");

const python = process.env.PYTHON || "python3";
const fixture = process.env.FIXTURE;
const views = [
  "overview",
  "decisions",
  "capital",
  "intelligence",
  "universe",
  "systems",
];
const viewports = [
  [1920, 1080],
  [1440, 900],
  [1280, 800],
  [1180, 720],
  [1024, 768],
  [840, 610],
  [820, 600],
  [768, 960],
  [600, 800],
  [390, 844],
  [320, 680],
];

async function measure(page, view) {
  const problems = await page.evaluate(() => {
    const errors = [];
    const shell = document.querySelector("#deskShell");
    const canvas = document.querySelector("#qdCanvas");
    if (
      shell.scrollWidth > innerWidth ||
      shell.scrollHeight > innerHeight ||
      canvas.clientWidth < 240 ||
      canvas.clientHeight < 150
    )
      errors.push("unusable workspace");
    for (const el of document.querySelectorAll(
      ".qd-topbar,.qd-kpi,.qd-triageRow,.qd-navBtn,.qd-footer,.qd-split2,.qd-pipeCard,.qd-stage,.qd-card,.qd-tableTools,.qd-seg,.qd-inspector,.qd-venueCards,.qd-chartStage,.qd-feedCard,.qd-canvas",
    )) {
      if (!el.clientWidth) continue;
      if (
        el.scrollWidth > el.clientWidth + 2 ||
        (el !== canvas && el.scrollHeight > el.clientHeight + 2)
      )
        errors.push(
          el.className +
            " clips " +
            el.scrollWidth +
            "×" +
            el.scrollHeight +
            " in " +
            el.clientWidth +
            "×" +
            el.clientHeight,
        );
    }
    // A clipped container can pass a body.scrollWidth check. Hit-test a point
    // inside every navigation button and measure all six stage hit areas.
    const buttons = [...document.querySelectorAll(".qd-navBtn")];
    if (buttons.length !== 6) errors.push("missing navigation");
    for (const b of buttons) {
      const r = b.getBoundingClientRect();
      if (
        !b.contains(
          document.elementFromPoint(r.x + r.width / 2, r.y + r.height / 2),
        )
      )
        errors.push(b.title);
    }
    const main = canvas.getBoundingClientRect();
    for (const el of document.querySelectorAll(
      ".qd-stage,.qd-seg button,.qd-input,.qd-cardHead h3",
    )) {
      const r = el.getBoundingClientRect();
      if (r.left < main.left || r.right > main.right + 1 || r.width < 10)
        errors.push(el.textContent.trim());
    }
    const text = canvas.innerText;
    if (/\b(?:undefined|NaN|Infinity)\b/.test(text))
      errors.push("invalid measurement");
    for (const el of document.querySelectorAll("#qdCanvas svg")) {
      if (/NaN|Infinity|undefined/.test(el.outerHTML))
        errors.push("invalid SVG");
    }
    return errors;
  });
  assert.deepEqual(
    problems,
    [],
    view + " " + JSON.stringify(page.viewportSize()) + " " + problems,
  );
}

async function checkDownload(p, privateCopy) {
  const wait = p.waitForEvent("download");
  await p.locator('#qdTopbar [data-act="export"]').click();
  if (process.env.BALANCES === "1")
    await p
      .getByRole("button", {
        name: privateCopy ? "Include private balances" : "Download masked JSON",
      })
      .click();
  const download = await wait;
  const text = fs.readFileSync(await download.path(), "utf8");
  const data = JSON.parse(text);
  assert.equal(data.balances, privateCopy);
  if (!privateCopy) {
    assert.equal(data.bankroll.usdFundable, null);
    assert(data.pools.every((p) => p.funds === null));
    assert(data.decisions.every((d) => d.cash === null));
  } else {
    assert(data.pools.some((p) => p.funds != null));
  }
  assert(text.includes("1797310896954070233"), "Rounded writer timestamp");
  await download.delete();
}

async function run() {
  let dir;
  if (fixture) {
    assert(["full", "single", "empty", "invalid"].includes(fixture));
    dir = fs.mkdtempSync(path.join(os.tmpdir(), "semarb-browser-"));
    process.env.SNAPSHOT = path.join(dir, "snapshot.json");
    fs.writeFileSync(
      process.env.SNAPSHOT,
      execFileSync(python, ["-m", "workstation.checks.snapshot", fixture], {
        cwd: root,
      }),
    );
  }
  const args = ["-m", "workstation", "--no-open", "--source", "probe-2"];
  if (process.env.BALANCES === "1") args.push("--balances");
  if (process.env.SNAPSHOT) {
    args.length = 0;
    args.push(
      "-m",
      "workstation",
      "--no-open",
      "--snapshot",
      process.env.SNAPSHOT,
    );
    if (process.env.BALANCES === "1") args.push("--balances");
  }
  const child = spawn(python, args, {
    cwd: root,
    stdio: ["ignore", "pipe", "inherit"],
  });
  const closed = once(child, "close");
  let browser;
  try {
    const lines = createInterface({ input: child.stdout })[
      Symbol.asyncIterator
    ]();
    await lines.next();
    const { value: url } = await lines.next();
    assert(
      url && url.startsWith("http://127.0.0.1:"),
      `Unexpected URL: ${url}`,
    );

    if (process.env.PREVIEW)
      fs.mkdirSync(process.env.PREVIEW, { recursive: true });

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
        if (
          !u.startsWith(url) &&
          !u.startsWith("data:") &&
          !u.startsWith("blob:")
        )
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
    if (fixture === "invalid") {
      await p.getByRole("heading", { name: "Invalid snapshot" }).waitFor();
      assert.equal(await p.locator("#deskShell").count(), 0);
      assert.deepEqual(errors, []);
      console.log("Invalid snapshot rejected before rendering.");
      return;
    }
    await p.waitForSelector("body.ashburn #deskShell .qd-heroGrid", {
      timeout: 60000,
    });

    const bodyText = await p.locator("#deskShell").innerText();
    assert(!bodyText.includes("1,248,420"), "Lab data leaked into live desk!");
    assert(!bodyText.includes("U30490765"), "Raw IBKR account leaked!");
    if (process.env.BALANCES !== "1") {
      assert(
        bodyText.includes("Masked"),
        "Expected redacted balance indicator!",
      );
    }

    if (fixture === "empty" || fixture === "single") {
      for (const [width, height] of [viewports[1], viewports.at(-1)]) {
        await p.setViewportSize({ width, height });
        for (const view of views) {
          await click(p, "qd-view:" + view);
          await measure(p, view);
          const text = await p.locator("#qdCanvas").innerText();
          if (fixture === "empty")
            assert.doesNotMatch(
              text,
              /CRASH|All verified|All systems nominal|24 vCPU|Total 1 B|Live /i,
            );
        }
      }
      assert.deepEqual(errors, []);
      console.log(fixture + " sample passed on all six workspaces.");
      return;
    }
    if (fixture === "full") {
      await checkDownload(p, false);
      if (process.env.BALANCES === "1") await checkDownload(p, true);
      assert.equal(await p.locator(".qd-stage").count(), 6);
    }

    // Overview, including non-default history metrics.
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
    await click(p, "qd-pulse-mode:ring");
    await click(p, "qd-pulse-mode:catalog");

    // Decisions, including keyboard inspection and returning to the selected chart.
    await click(p, "qd-view:decisions");
    await p.waitForSelector("#qdDecChartStage");
    await click(p, "qd-dec-sub:selected");
    if (fixture === "full") {
      const leg = p.locator('tbody button[data-act^="sel-leg:"]').first();
      assert.match(
        await leg.locator("xpath=ancestor::tr").innerText(),
        /1\/2 OK/,
      );
      await leg.click();
      const inspector = p.locator("#qdInspector");
      await inspector.getByText("second-order", { exact: true }).waitFor();
      assert.match(await inspector.innerText(), /deadline_expired/);
      assert.match(await inspector.innerText(), /submitted/);
      await click(p, "dismiss");
    }
    const box = await p.locator("#qdDecChartStage").boundingBox();
    await p.mouse.move(box.x + box.width * 0.72, box.y + box.height * 0.5);
    await p.waitForSelector("#qdDecTip.show");
    if (process.env.PREVIEW) {
      await p.evaluate(() => document.fonts.ready);
      await p.screenshot({
        path: path.join(process.env.PREVIEW, "02_Decisions_Latency.png"),
        fullPage: false,
      });
    }

    await p.locator("#qdDecChartStage").press("ArrowLeft");
    await p.keyboard.press("Enter");
    await p.locator("#qdBody.inspector-open").waitFor();
    await p.keyboard.press("Escape");
    assert(
      await p
        .locator("#qdDecChartStage")
        .evaluate((el) => el === document.activeElement),
    );
    await click(p, "qd-dec-metric:cols");
    await click(p, "qd-dec-metric:scatter");
    await click(p, "qd-dec-sub:refusals");
    await p.waitForSelector(".qd-treemap");
    await shot(p, "03_Decisions_Scatter_Refusals");

    // 3. Capital workspace: Donut + Pool Conservation Matrix + Inspector
    await click(p, "qd-view:capital");
    await p.waitForSelector(".qd-poolMatrix");
    await p.locator(".qd-poolCell").first().click();
    await p.waitForSelector("#qdBody.inspector-open");
    await shot(p, "04_Capital_Matrix_Inspector");
    await click(p, "dismiss");

    // System One census and reward strata.
    await click(p, "qd-view:intelligence");
    await p.waitForSelector(".qd-funnelSvg");
    await click(p, "qd-strata-metric:retained");
    await shot(p, "05_Intelligence_Census_Heatmap");
    if (fixture === "full") {
      assert.equal(await p.locator(".qd-stratum").count(), 32);
      await p.locator(".qd-stratum").last().click();
      assert.match(
        await p.locator("#qdInspector").innerText(),
        /POLYMARKET-US/i,
      );
      await click(p, "dismiss");
      await click(p, "qd-intel-mode:table");
      await click(p, "qd-sort:intel-strata:5");
      assert.equal(await p.locator('[aria-sort="descending"]').count(), 1);
      await click(p, "qd-intel-mode:grid");
    }

    // Current feed directory.
    await click(p, "qd-view:universe");
    await p.waitForSelector("#qdConstellationSvg");
    const cNode = await p.locator(".qd-cNode").first().boundingBox();
    if (cNode)
      await p.mouse.move(cNode.x + cNode.width / 2, cNode.y + cNode.height / 2);
    await p.waitForTimeout(120);
    if (process.env.PREVIEW) {
      await p.evaluate(() => document.fonts.ready);
      await p.screenshot({
        path: path.join(process.env.PREVIEW, "06_Universe_Constellation.png"),
        fullPage: false,
      });
    }

    // 6. Systems workspace on Terminal (OLED) theme + Inspector
    await click(p, "qd-view:systems");
    await p.waitForSelector(".qd-procChart");
    const logText = await p.locator(".qd-logBox").innerText();
    assert(
      !logText.includes("U30490765"),
      "Raw IBKR account leaked into logs!",
    );
    assert(
      !logText.includes("88ec5d67-7b23-4980-a70b-9962d986ff31"),
      "Raw PMUS account leaked into logs!",
    );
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
    const critical = p.locator(".qd-triageIcon.critical");
    const beforeFilter = await critical.count();
    await p.selectOption("#qdVenueSelect", "polymarket-us");
    await p.waitForSelector(".qd-clearVenue");
    if (fixture === "full") {
      assert(beforeFilter > 0);
      assert.equal(await critical.count(), beforeFilter);
    }
    await p.locator("#qdVenueSelect").blur();
    await p.keyboard.press("0");
    await p.waitForSelector(".qd-clearVenue", { state: "detached" });

    if (process.env.SNAPSHOT) {
      assert.equal(await p.locator("#qdStatus").innerText(), "Snapshot");
      assert.equal(await p.locator("#qdTimeline").count(), 0);
    } else {
      await p.keyboard.press("End");
      await p.locator('#qdStatus[data-act="qd-pause"]').waitFor();
      await p.keyboard.press(" ");
      await p.locator('#qdStatus[data-act="latest"]').waitFor();
      await p.keyboard.press("End");
      await p.locator('#qdStatus[data-act="qd-pause"]').waitFor();
    }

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

    for (const [width, height] of viewports) {
      await p.setViewportSize({ width, height });
      await p.evaluate(async () => {
        await document.fonts.ready;
        await Promise.all(
          document
            .getAnimations()
            .filter((a) => a instanceof CSSTransition)
            .map((a) => a.finished.catch(() => {})),
        );
      });
      assert(await p.locator(".qd-privacy").isVisible());
      for (const view of views) {
        await click(p, "qd-view:" + view);
        await measure(p, view);
        if (width === 390) await shot(p, "09_Mobile_" + view);
      }
    }
    await click(p, "qd-view:overview");
    await click(p, "stage:audit");
    await p.locator("#qdInspector .qd-actionLink").click();
    await p
      .locator('[data-act="qd-cap-sub:audit"][aria-pressed=true]')
      .waitFor();
    await click(p, "qd-tools");
    assert.equal(await p.locator("#sheet a").getAttribute("href"), "lab");
    await p.keyboard.press("Escape");

    // 10. Scenario Lab still clean & independent
    const lab = await context.newPage();
    await lab.setViewportSize({ width: 1440, height: 900 });
    await lab.goto(url + "lab");
    await lab.waitForSelector(".front");
    await lab.waitForSelector("#firm .stat");

    assert.deepEqual(errors, [], `Browser check errors:\n${errors.join("\n")}`);
    console.log(
      "Passed six workspaces at " +
        viewports.length +
        " viewport sizes, charts, inspector, search, monitor and Lab.",
    );
  } finally {
    await browser?.close();
    if (child.exitCode === null) child.kill();
    await closed;
    if (dir) fs.rmSync(dir, { recursive: true, force: true });
  }
}

run().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
