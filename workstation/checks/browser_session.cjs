// Drive the real read-only loopback server with a synthetic, changing probe window.
const assert = require("node:assert/strict");
const { spawn } = require("node:child_process");
const { once } = require("node:events");
const path = require("node:path");
const { createInterface } = require("node:readline");
const { chromium } = require("playwright-core");

async function run() {
  const source = spawn(
    process.env.PYTHON || "python3",
    ["-m", "workstation.checks.snapshot", "--serve"],
    {
      cwd: path.resolve(__dirname, "../.."),
      stdio: ["pipe", "pipe", "inherit"],
    },
  );
  const closed = once(source, "close");
  let browser;
  try {
    const { value: url } = await createInterface({ input: source.stdout })
      [Symbol.asyncIterator]()
      .next();
    assert(url?.startsWith("http://127.0.0.1:"));
    browser = await chromium.launch(
      process.env.CHROMIUM_PATH
        ? { executablePath: process.env.CHROMIUM_PATH }
        : { channel: "chrome" },
    );
    const p = await browser.newPage({ viewport: { width: 1440, height: 900 } });
    p.setDefaultTimeout(6000);
    const errors = [];
    p.on("pageerror", (err) => errors.push(err.message));
    p.on("console", (msg) => {
      if (msg.type() === "error") errors.push(msg.text());
    });
    p.on("request", (req) => {
      if (!req.url().startsWith(url) || req.method() !== "GET")
        errors.push(req.url());
    });
    const click = (key) =>
      p.locator(`[data-act="${key}"]:visible`).first().click();
    const advance = () => source.stdin.write("advance\n");
    const position = (value, head, paused) =>
      p.waitForFunction(
        ([value, head, paused]) => {
          const slider = document.querySelector("#qdTimeline");
          const resume = document.querySelector('#qdStatus[data-act="latest"]');
          return (
            slider?.valueAsNumber === value &&
            Number(slider.max) === head &&
            !!resume === paused
          );
        },
        [value, head, paused],
      );
    const cuts = p.locator('tbody button[data-act^="pick-dec:"]');
    const latestCut = () => cuts.first().innerText();
    // Check the rendered decision, not just the position of the input.
    async function checkCut(sample) {
      const response = await p.request.get(url + "sample/" + sample, {
        headers: { "X-Workstation": "read" },
      });
      assert(response.ok());
      const frame = await response.json();
      const expected = frame.decisions.at(-1).cut.toLocaleString("en-US");
      await cuts.first().filter({ hasText: expected }).waitFor();
      assert.equal(await latestCut(), expected);
    }

    await p.goto(url);
    await position(3, 3, false);
    await p.keyboard.press("2");
    await checkCut(3);
    await p.keyboard.press("Space");
    await position(3, 3, true);
    advance();
    await position(3, 4, true);
    await checkCut(3);
    await p.keyboard.press("[");
    await position(2, 4, true);
    await checkCut(2);
    await p.keyboard.press("]");
    await position(3, 4, true);
    await checkCut(3);
    const timeline = p.locator("#qdTimeline");
    const slider = await timeline.elementHandle();
    await timeline.press("ArrowLeft");
    await position(2, 4, true);
    await checkCut(2);
    assert(
      await slider.evaluate(
        (el) => el.isConnected && document.activeElement === el,
      ),
      "Moving to another sample replaced the active slider",
    );
    await p.keyboard.press("Home");
    await position(1, 4, true);
    await checkCut(1);
    assert.match(await p.locator("#qdStatus").innerText(), /paused/i);
    await click("latest");
    await position(4, 4, false);

    // A selected cut must survive eviction from the next decision window.
    await checkCut(4);
    const prior = await latestCut();
    const oldest = await cuts.last().innerText();
    assert.notEqual(oldest, prior);
    const chart = p.locator("#qdDecChartStage");
    await chart.press("Home");
    assert((await p.locator("#qdDecTip").innerText()).includes(oldest));
    await chart.press("End");
    assert((await p.locator("#qdDecTip").innerText()).includes(prior));
    await chart.press("Home");
    await chart.press("Enter");
    await position(4, 4, true);
    await p.locator("#qdBody.inspector-open").waitFor();
    const heading = p.locator("#qdInspector h2");
    assert((await heading.innerText()).includes(oldest));
    advance();
    await position(4, 5, true);
    assert((await heading.innerText()).includes(oldest));
    assert.equal(await latestCut(), prior);
    await click("dismiss");
    await p.locator("#qdCanvas").focus();
    await p.keyboard.press("End");
    await position(5, 5, false);
    await checkCut(5);
    assert.notEqual(await latestCut(), prior);
    assert(!(await cuts.allInnerTexts()).includes(oldest));

    // Filtering to the second source row must inspect that order, including
    // when another poll reuses its array slot for a different client order ID.
    await click("qd-view:capital");
    await click("qd-cap-sub:audit");
    const filter = p.locator("#qdFilterInput");
    await filter.fill("polymarket-us");
    const audit = p.locator('tbody button[data-act^="audit:"]');
    await audit.waitFor();
    const id = await audit.innerText();
    assert.equal(id, "test-5-polymarket-us");
    await audit.click();
    await position(5, 5, true);
    assert.equal(await heading.innerText(), id);
    advance();
    await position(5, 6, true);
    assert.equal(await heading.innerText(), id);
    await click("dismiss");
    assert(await audit.evaluate((el) => document.activeElement === el));
    await click("latest");
    await position(6, 6, false);
    await audit.filter({ hasText: "test-6-polymarket-us" }).waitFor();

    // Refresh while typing, then disconnect and recover. Neither event may
    // discard the filter or leave a permanent stale selection.
    await filter.focus();
    advance();
    await audit.filter({ hasText: "test-7-polymarket-us" }).waitFor();
    assert.equal(await filter.inputValue(), "polymarket-us");
    assert(await filter.evaluate((el) => document.activeElement === el));
    source.stdin.write("disconnect\n");
    await p
      .locator("#deskShell")
      .getByText(/disconnected/i)
      .first()
      .waitFor();
    await p.setViewportSize({ width: 320, height: 680 });
    for (const id of ["#qdTopbar", "#qdFooter"]) {
      assert(
        await p
          .locator(id)
          .evaluate((el) => el.scrollWidth <= el.clientWidth + 1),
        id + " clips while disconnected",
      );
    }
    await p.setViewportSize({ width: 1440, height: 900 });
    advance();
    await position(8, 8, false);
    await audit.filter({ hasText: "test-8-polymarket-us" }).waitFor();
    // A search result refers to the reason that was visible when searching.
    // The next poll reverses the order of the two most frequent reasons.
    await filter.blur();
    await p.keyboard.press("/");
    const search = p.locator("#sheet input");
    const reason = "measured whole-fill floor is zero";
    await search.fill(reason);
    await p
      .locator("#results")
      .getByText(reason, { exact: false })
      .first()
      .waitFor();
    advance();
    await position(8, 9, true);
    await search.press("Enter");
    await p
      .locator("#qdInspector")
      .getByText(reason, { exact: false })
      .first()
      .waitFor();
    await position(8, 9, true);
    await click("dismiss");
    await click("latest");
    await position(9, 9, false);
    await p.keyboard.press("/");
    await search.waitFor();
    await p.keyboard.press("Escape");
    await p.locator("#sheet").waitFor({ state: "hidden" });
    await position(9, 9, false);
    assert.deepEqual(errors, []);
    console.log(
      "Session replay passed: pause, timeline, selection, filters, search and reconnection.",
    );
  } finally {
    source.stdin.end();
    await browser?.close();
    const [code] = await closed;
    assert.equal(code, 0);
  }
}

run().catch((error) => {
  console.error(error);
  process.exitCode = 1;
});
