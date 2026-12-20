import {
  TWO_LATE_WITNESS, evaluateTheorems, hasCertifiedFirstRank, hilbertBase, integerList, lateSeries, layerConclusion,
} from "./math.mjs";

const byId = (id) => document.getElementById(id);
const form = byId("parameters");
const PREMISES = ["prime", "regularDefining", "avoidance", "oneEquation", "earlyRegular", "points", "firstRank"];
const RANK_PREMISE_FIELDS = new Set([
  "base", "degrees", "variables", "socle", "dimensions", "offsets", "bound", "character", "infinite", "layer",
]);
const SERIES_LIMIT = 5000;
const PARAMETER_LIMIT = 10000;

function natural(id) {
  const text = byId(id).value.trim();
  if (!text) return null;
  if (!/^\d+$/.test(text) || Number(text) > PARAMETER_LIMIT) {
    throw new Error("Enter integers between zero and " + PARAMETER_LIMIT + " for the numeric parameters.");
  }
  return Number(text);
}

function input() {
  const base = byId("base").value;
  const fixed = base === "fixed";
  const degrees = fixed ? [] : integerList(byId("degrees").value);
  if (degrees.length > PARAMETER_LIMIT || degrees.some((d) => d < 2 || d > PARAMETER_LIMIT)) {
    throw new Error("Use at most " + PARAMETER_LIMIT + " defining degrees, each between 2 and " + PARAMETER_LIMIT + ".");
  }
  const offsets = integerList(byId("offsets").value, { empty: true });
  const n = fixed ? natural("variables") : degrees.length;
  const socle = fixed ? natural("socle") : degrees.reduce((sum, d) => sum + d - 1, 0);
  const bound = natural("bound") ?? offsets.reduce((a, b) => Math.max(a, b), 0);
  if (offsets.some((b) => b > bound)) throw new Error("Every offset must be at most B.");
  if (bound > PARAMETER_LIMIT || offsets.length > PARAMETER_LIMIT) {
    throw new Error("Use at most " + PARAMETER_LIMIT + " offsets and a bound at most " + PARAMETER_LIMIT + ".");
  }
  if (socle != null && bound > socle) {
    throw new Error("Enter a window bound B at most the socle degree N.");
  }
  if (n === 0) throw new Error("The number of variables must be positive.");
  const h = fixed
    ? integerList(byId("dimensions").value, { empty: true, big: true })
    : socle <= SERIES_LIMIT ? hilbertBase(degrees) : [];
  if (h.length && (h[0] !== 1n || (socle != null && h.length > socle + 1))) {
    throw new Error("Start the Hilbert dimensions with 1 and stop at or before degree N.");
  }
  if (fixed && socle != null && h.length === socle + 1 && h.some((value, i) => value !== h[socle - i])) {
    throw new Error("The full Hilbert function of the selected Gorenstein base must be symmetric.");
  }
  const characteristic = byId("character").value;
  const infinite = byId("infinite").value;
  if (characteristic === "0" && infinite === "false") {
    throw new Error("A field of characteristic zero is infinite.");
  }
  return {
    base, degrees, offsets, n, socle, bound, h,
    delta: natural("delta") ?? (!fixed ? degrees.reduce((a, b) => Math.min(a, b)) : null),
    depth: natural("depth"), sequenceLength: natural("generators"), layer: natural("layer"),
    character: characteristic === "" ? null : characteristic === "0" ? 0 : 1,
    infinite: infinite === "" ? null : infinite === "true",
    premises: Object.fromEntries(PREMISES.map((key) => [key, byId(key).checked ? true : null])),
  };
}

function element(tag, value) {
  const node = document.createElement(tag);
  if (value != null) node.textContent = value;
  return node;
}

function theoremRows(results) {
  const container = byId("theorem-results");
  container.replaceChildren();
  const statuses = ["applicable", "needs evidence", "outside"];
  const applicable = results.filter((result) => result.outcome === "applicable");
  const unknown = results.filter((result) => result.outcome === "needs evidence");
  byId("result-summary").textContent = applicable.length + " applicable · " + unknown.length + " need more hypotheses";
  for (const status of statuses) {
    for (const result of results.filter((entry) => entry.outcome === status)) {
      const row = element("details");
      row.className = "result";
      const heading = element("summary", result.name);
      const pill = element("span", status === "outside" ? "Outside the stated conditions" : status);
      pill.className = "status " + status.replace(" ", "-");
      heading.append(pill);
      row.append(heading);
      const list = element("ul");
      for (const { label, state } of result.checks) {
        list.append(element("li", (state === true ? "Met" : state === false ? "Fails" : "Unknown") + " · " + label));
      }
      const link = element("a", "Read the proof and find the Lean declarations");
      link.href = result.url;
      row.append(list, link);
      container.append(row);
    }
  }
  return applicable;
}

function logMagnitude(value) {
  if (value === 0n) return 0;
  const digits = (value < 0n ? -value : value).toString();
  const leading = Number(digits.slice(0, 12));
  const logarithm = digits.length < 12 ? Math.log10(leading + 1) : Math.log10(leading) + digits.length - 12;
  return value < 0n ? -logarithm : logarithm;
}

function chart(base, product, truncated, firstNonpositive) {
  const surface = byId("series-chart");
  const context = surface.getContext("2d");
  const width = surface.width;
  const height = surface.height;
  const baseline = 170;
  const count = Math.max(base.length, product.length, truncated.length);
  const grown = [base, product, truncated].map((series) => series.map(logMagnitude));
  const extent = Math.max(1, ...grown.flat().map(Math.abs));
  const spacing = (width - 72) / count;
  context.clearRect(0, 0, width, height);
  context.fillStyle = "#fcfdfe";
  context.fillRect(0, 0, width, height);
  if (firstNonpositive >= 0) {
    context.fillStyle = "#fcf3dd";
    context.fillRect(38 + firstNonpositive * spacing, 9, spacing, height - 33);
  }
  context.strokeStyle = "#aebfc8";
  context.beginPath();
  context.moveTo(38, baseline);
  context.lineTo(width - 30, baseline);
  context.stroke();
  const colors = ["#788f9d", "#a66829", "#14876c"];
  for (const [j, series] of grown.entries()) {
    context.fillStyle = colors[j];
    for (const [i, value] of series.entries()) {
      if (value === 0) continue;
      const size = value / extent * (value > 0 ? 144 : 64);
      context.fillRect(38 + spacing * (i + .08 + j * .28), baseline, Math.max(.5, spacing * .25), -size);
    }
  }
  context.fillStyle = "#516474";
  context.font = "13px system-ui";
  const tick = Math.max(1, Math.ceil(count / 12));
  for (let d = 0; d < count; d += tick) context.fillText(String(d), 38 + d * spacing, height - 10);
}

function displaySeries(values, applicable) {
  const { h, socle, offsets } = values;
  const note = byId("series-summary");
  const output = byId("series-output");
  const layer = byId("layer-summary");
  layer.hidden = true;
  if (applicable.some((result) => result.formula === "layer")) {
    const outcome = layerConclusion(values);
    const qualification = hasCertifiedFirstRank(values)
      ? "The first group has certified rank " + TWO_LATE_WITNESS.firstRank + ". "
      : "Under the supplied first-group rank premise, ";
    layer.hidden = false;
    layer.textContent = outcome
      ? qualification + "Theorem 9.11 gives combined rank " + outcome.rank
        + " and quotient dimension " + outcome.quotient + " in degree " + outcome.degree + "."
      : "Theorem 9.11 applies under the supplied premises. The entered Hilbert dimensions do not determine the numeric rank.";
  }
  if (socle == null || h.length !== socle + 1) {
    output.hidden = true;
    note.textContent = "The full series calculation requires the base Hilbert dimensions through degree N.";
    return;
  }
  const lateDegrees = offsets.map((b) => socle - b);
  const size = lateDegrees.reduce((sum, d) => sum + d, h.length);
  if (size > SERIES_LIMIT || offsets.length * size > 2000000) {
    output.hidden = true;
    note.textContent = "This formal product exceeds the browser display and calculation limit.";
    return;
  }
  const { coefficients, truncated, firstNonpositive } = lateSeries(h, lateDegrees);
  const seriesTheorems = applicable.filter((result) => result.formula === "series").map((result) => result.name);
  const computed = firstNonpositive < 0 ? "Every coefficient is positive." :
    "The first nonpositive coefficient is " + coefficients[firstNonpositive] + " in degree " + firstNonpositive + ".";
  const premise = seriesTheorems.length
    ? "Under the entered premises, the series formula follows from " + seriesTheorems.join(", ") + "."
    : "This is a formal coefficient calculation. The entered premises do not establish the quotient formula.";
  note.textContent = premise + " " + computed;
  const rows = document.createDocumentFragment();
  for (const [degree, value] of coefficients.entries()) {
    const row = element("tr");
    if (degree === firstNonpositive) row.className = "truncation-start";
    for (const valueAtDegree of [degree, h[degree] ?? 0n, value, truncated[degree] ?? 0n]) {
      row.append(element("td", String(valueAtDegree)));
    }
    rows.append(row);
  }
  byId("coefficients").replaceChildren(rows);
  output.hidden = false;
  chart(h, coefficients, truncated, firstNonpositive);
}

function invalidateResults(message) {
  byId("result-summary").textContent = message;
  byId("theorem-results").replaceChildren();
  byId("series-summary").textContent = "";
  byId("layer-summary").hidden = true;
  byId("series-output").hidden = true;
}

function evaluate() {
  try {
    const values = input();
    byId("input-error").textContent = "";
    displaySeries(values, theoremRows(evaluateTheorems(values)));
  } catch (error) {
    byId("input-error").textContent = error.message;
    invalidateResults("Correct the input to evaluate the theorems.");
  }
}

function showBase() {
  const fixed = byId("base").value === "fixed";
  byId("fixed-fields").hidden = !fixed;
  byId("defining-fields").hidden = fixed;
}

const presets = {
  cubics: { base: "monomial", degrees: "2, 2, 3", offsets: "1, 1", bound: "1" },
  bound: { base: "monomial", degrees: Array(20).fill("4").join(", "), offsets: "5, 4", bound: "5" },
  paired: {
    base: "monomial", degrees: TWO_LATE_WITNESS.degrees.join(", "), bound: "9",
    offsets: TWO_LATE_WITNESS.offsets.join(", "), layer: String(TWO_LATE_WITNESS.layer),
  },
};

document.querySelectorAll("[data-case]").forEach((button) => {
  button.addEventListener("click", () => {
    form.reset();
    for (const [key, value] of Object.entries(presets[button.dataset.case])) {
      if (typeof value === "boolean") byId(key).checked = value;
      else byId(key).value = value;
    }
    byId("more-premises").open = button.dataset.case === "paired";
    showBase();
    evaluate();
  });
});
form.addEventListener("submit", (event) => {
  event.preventDefault();
  showBase();
  evaluate();
});
form.addEventListener("input", (event) => {
  const id = event.target.id;
  if (RANK_PREMISE_FIELDS.has(id)) byId("firstRank").checked = false;
  invalidateResults("Inputs changed. Recalculate to evaluate the theorems.");
});
byId("base").addEventListener("change", showBase);
showBase();
evaluate();
