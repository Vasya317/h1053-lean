import { archiveIndexes, coordinates, filterIndex, replayCommand, witnessId } from "./certificate-data.mjs";

const byId = (id) => document.getElementById(id);
const form = byId("filters");
const count = byId("index-count");
const pageSize = 30;
let indexes;
let filtered = [];
let page = 0;

function node(tag, value) {
  const element = document.createElement(tag);
  if (value != null) element.textContent = value;
  return element;
}

function table(cells, tag) {
  return cells.map((value) => {
    const cell = node(tag);
    if (value instanceof HTMLElement) cell.append(value);
    else cell.textContent = value;
    if (tag === "th") cell.scope = "col";
    return cell;
  });
}

function showWitness(row) {
  const heading = node("h3", witnessId(row.path));
  const summary = node("p", "Recorded rank " + row.rank + " for a " + row.H + " × " + row.D +
    " matrix over F₂. Required maximal rank " + Math.min(row.H, row.D) +
    ". Coefficient seed " + row.seed + ".");
  const checksums = node("dl");
  for (const [label, value] of [
    ["Transcript path", row.path], ["Transcript SHA-256", row.sha256], ["Matrix SHA-256", row.matrix_sha256],
  ]) {
    const field = node("dd");
    field.append(node("code", value));
    checksums.append(node("dt", label), field);
  }
  const replay = node("pre");
  replay.append(node("code", "python -B verify_manifest.py\n" + replayCommand(row.path)));
  return [heading, summary, checksums, node("p", "Run from the root of the extracted certificate archive."), replay];
}

function showUses(row) {
  const uses = indexes.uses.get(row.path);
  const details = node("details");
  details.append(node("summary", uses.length + " linked endpoint obligations"));
  const list = node("ul");
  for (const { row: endpoint, pairs } of uses) {
    list.append(node("li", endpoint.rank_type + " · [" + endpoint.m.join(", ") + "] · " +
      pairs.map((pair) => "(" + pair.join(", ") + ")").join(", ")));
  }
  details.append(list);
  return details;
}

function showRecord(row) {
  const title = byId("record-title");
  const body = byId("record-body");
  title.textContent = row.path ? "Rank witness" : "Endpoint obligation";
  body.replaceChildren(node("p", coordinates.map((key) => key + " = " + row[key]).join(" · ") +
    " · multiplicities [" + row.m.join(", ") + "]"));
  if (row.path) body.append(...showWitness(row), showUses(row));
  else {
    body.append(node("p", "Rank direction: " + row.rank_type + ". Each pair lists the larger degree first."));
    for (const [path, pairs] of row.edges) {
      body.append(node("p", "Degree assignment: " + pairs.map((pair) => "(" + pair.join(", ") + ")").join(", ")));
      body.append(...showWitness(indexes.byPath.get(path)));
    }
  }
  byId("record").hidden = false;
  title.focus();
}

function render() {
  const witnessMode = byId("index").value === "witness";
  const columns = [...coordinates, "Multiplicities", witnessMode ? "Size" : "Direction", witnessMode ? "Rank" : "Witness"];
  if (witnessMode) columns.push("Witness");
  byId("archive-columns").replaceChildren(...table(columns, "th"));
  const first = page * pageSize;
  const rows = filtered.slice(first, first + pageSize).map((record) => {
    const row = node("tr");
    const labels = record.path ? [witnessId(record.path)] : record.edges.map(([path]) => witnessId(path));
    const button = node("button", labels.join(", "));
    button.type = "button";
    button.addEventListener("click", () => showRecord(record));
    const facts = [...coordinates.map((key) => record[key]), record.m.join(", ")];
    if (witnessMode) facts.push(record.H + " × " + record.D, record.rank);
    else facts.push(record.rank_type);
    row.append(...table([...facts, button], "td"));
    return row;
  });
  byId("archive-rows").replaceChildren(...rows);
  byId("previous").disabled = page === 0;
  byId("next").disabled = first + pageSize >= filtered.length;
  byId("archive-table").hidden = rows.length === 0;
  const total = witnessMode ? indexes.witness.length : indexes.endpoint.length;
  const counts = witnessMode ? "" : " across " + indexes.uniqueLists + " distinct endpoint lists";
  count.textContent = rows.length
    ? (first + 1) + " to " + (first + rows.length) + " of " + filtered.length + " matches. " + total + " archived records" + counts + "."
    : "No matching records. " + total + " archived records" + counts + ".";
}

function update() {
  if (!indexes) return;
  byId("direction").disabled = byId("index").value === "witness";
  const filters = Object.fromEntries(new FormData(form));
  filtered = filterIndex(indexes, filters);
  page = 0;
  byId("record").hidden = true;
  render();
}

async function load(path) {
  const response = await fetch(path);
  if (!response.ok) throw new Error("Unable to load " + path + ".");
  return response.json();
}

try {
  const [witness, endpoint] = await Promise.all([
    load("data/rank-protocol-index.json"), load("data/endpoint-witness-map.json"),
  ]);
  indexes = archiveIndexes(witness, endpoint);
  for (const key of coordinates) {
    const label = node("label", key === "B0" ? "B₀" : key);
    const select = node("select");
    select.name = key;
    const any = node("option", "All");
    any.value = "";
    const values = [...new Set([...indexes.witness, ...indexes.endpoint].map((row) => row[key]))].sort((a, b) => a - b);
    select.append(any, ...values.map((value) => node("option", value)));
    label.append(select);
    byId("coordinates").append(label);
  }
  form.addEventListener("submit", (event) => {
    event.preventDefault();
    update();
  });
  byId("clear-filters").addEventListener("click", () => {
    form.reset();
    update();
  });
  byId("index").addEventListener("change", update);
  byId("previous").addEventListener("click", () => { page -= 1; render(); });
  byId("next").addEventListener("click", () => { page += 1; render(); });
  byId("appendix").addEventListener("click", () => {
    form.reset();
    byId("index").value = "witness";
    form.elements.name.value = "b9u6_001";
    update();
    showRecord(indexes.byPath.get("rank_certificates/b9u6_001.json"));
  });
  update();
} catch (error) {
  count.textContent = error.message + " Open the explorer from the local HTTP server.";
  form.querySelectorAll("input, select, button").forEach((input) => { input.disabled = true; });
}
