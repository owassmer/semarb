// Review the observed opportunity set, not raw traffic. Don't join before/after
// across recorder runs or identify a contract by a per-decision numeric id.
function activityMap() {
  const entries = metadata.filter(
    (m) => m.run === shown.run && m.id <= shown.id,
  );
  if (!entries.length)
    return '<div class="none">Pinned sample outside review cache</div>';
  const max = Math.max(
    1,
    entries.reduce(
      (n, m) => Math.max(n, m.resources, m.selected, m.candidates),
      0,
    ),
  );
  const left = 18 + count(max).length * 10;
  const samples = entries.map((m, i) => ({
    m,
    x:
      entries.length === 1
        ? 550
        : left + (i * (550 - left)) / (entries.length - 1),
  }));
  const label = (n, y) =>
    `<text x="${left - 10}" y="${y + 4}" text-anchor="end">${count(n)}</text>`;
  const y = (v) => 143 - (125 * v) / max;
  const lines = [
    ["resources", "var(--prior)"],
    ["candidates", "var(--estimate)"],
    ["selected", "var(--gain)"],
  ]
    .map(([k, c]) => {
      const points = samples
        .map(({ m, x }, i) => (i ? "H" + x + "V" : "M" + x + " ") + y(m[k]))
        .join(" ");
      return `<path d="${points}" stroke="${c}" fill="none" stroke-width="2.2"/><circle cx="550" cy="${y(samples.at(-1).m[k])}" r="4" fill="${c}"/>`;
    })
    .join("");
  return `<div class="flow"><div class="flowhead">${lab("Joint allocation")}<b>${count(entries.length)} ${entries.length === 1 ? "observation" : "observations"}</b></div>
 <svg viewBox="0 0 570 165" aria-label="Resources, native buy and sell candidates, and selected actions by observation" role="img">
 ${[0, max].map((n) => `${label(n, y(n))}<path d="M${left} ${y(n)}H555" stroke="var(--rule)"/>`).join("")}${lines}
 <text x="${left}" y="163">${time(entries[0].at)} UTC</text><text x="550" y="163" text-anchor="end">${time(entries.at(-1).at)} UTC</text></svg>
 <div class="flowkey"><span>Resources ${count(entries.at(-1).resources)}</span><span>Candidates ${count(entries.at(-1).candidates)}</span><span>Selected ${count(entries.at(-1).selected)}</span></div></div>`;
}
function exposureLinks() {
  const resourceGroups = new Map();
  for (const [i, l] of levels.entries()) {
    if (!resourceGroups.has(l.resource)) resourceGroups.set(l.resource, []);
    resourceGroups.get(l.resource).push([i, l]);
  }
  const links = [...resourceGroups.entries()]
    .map(([id, group]) => {
      const rr = group[0][1];
      return `<div class="group"><div class="resource">${lab("R" + esc(id))}<b>${q(rr.resourceCapacity)}</b></div><div>${group.map(([i, l]) => route("level:" + i, `<span class="wire"></span><span class="asset"><b>${esc(l.code)}</b><small>${esc(l.origin)} ${l.mirror ? "· mirror" : ""}</small></span><span class="direction">${esc(l.side)}</span><strong>${q(l.price)}</strong><span class="dest ${l.pools.length ? "estimate" : ""}">${l.pools.length ? l.pools.map((n) => "P" + esc(n)).join(" / ") : "—"}</span>${icon("next", 13)}`, "routeLine")).join("")}</div></div>`;
    })
    .join("");
  return `<div class="flowlabels">${lab("Capacity")}${lab("Claim")}${lab("Side")}${lab("Price")}${lab("Pool")}</div><div class="scroll linked">${links || '<div class="none">No priced funding paths at this observation.</div>'}</div><div class="disclaimer">Shared capacity · counted once per resource. Pool assignment indicates a candidate, not a fill.</div>`;
}
