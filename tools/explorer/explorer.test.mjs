import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import test from "node:test";
import { archiveIndexes, filterIndex, replayCommand } from "./certificate-data.mjs";
import {
  TWO_LATE_WITNESS, evaluateTheorems, hasCertifiedFirstRank, hilbertBase, lateSeries, layerConclusion,
} from "./math.mjs";

function monomial(degrees, offsets, extras = {}) {
  const h = hilbertBase(degrees);
  return {
    base: "monomial", degrees, offsets, h,
    n: degrees.length, socle: h.length - 1, bound: Math.max(0, ...offsets),
    delta: Math.min(...degrees), character: 0, infinite: true, premises: {}, ...extras,
  };
}

function outcome(data, name) {
  return evaluateTheorems(data).find((row) => row.name === name).outcome;
}

test("the two-cubics preset reproduces the exact series and first zero", () => {
  const input = monomial([2, 2, 3], [1, 1]);
  assert.deepEqual(input.h, [1n, 3n, 4n, 3n, 1n]);
  const product = lateSeries(input.h, [3, 3]);
  assert.deepEqual(product.truncated, [1n, 3n, 4n, 1n]);
  assert.equal(product.firstNonpositive, 4);
  assert.equal(product.coefficients[6], -5n);
  assert.deepEqual(lateSeries(input.h, []).truncated, input.h);
  assert.equal(outcome(input, "Theorem 1.2"), "applicable");
  assert.equal(outcome(input, "Theorem 1.1"), "outside");
  assert.equal(outcome({ ...input, character: 1 }, "Theorem 1.2"), "outside");
  assert.equal(outcome({ ...input, character: null }, "Theorem 1.2"), "needs evidence");
});

test("strict variable bound and an independently tabulated early window", () => {
  for (const [variables, expected] of [[19, "outside"], [20, "applicable"]]) {
    const input = monomial(Array(variables).fill(4), [5, 4]);
    assert.equal(outcome(input, "Corollary 6.7"), expected);
    assert.equal(outcome(input, "Theorem 6.3"), "outside");
  }
  const input = monomial([3, 6, 6, 6, 6], [5, 3]);
  assert.equal(outcome(input, "Theorem 9.6"), "applicable");
  assert.equal(outcome({ ...input, bound: 6 }, "Theorem 9.6"), "outside");
  assert.equal(outcome({ ...input, h: input.h.slice(0, 3) }, "Theorem 9.6"), "needs evidence");
});

test("Theorem 9.4 uses the supplied minimum degree for a fixed base", () => {
  const input = {
    base: "fixed", degrees: [], offsets: [2], n: 3, socle: 5, bound: 2,
    h: [1n, 3n, 5n, 5n, 3n, 1n], delta: 2, character: 0, infinite: true,
    premises: { regularDefining: true, avoidance: true },
  };
  assert.equal(outcome(input, "Theorem 9.4"), "applicable");
  assert.equal(outcome({ ...input, delta: null }, "Theorem 9.4"), "needs evidence");
  assert.equal(outcome({ ...input, delta: 1, offsets: [1], bound: 1 }, "Theorem 9.4"), "outside");
  assert.equal(outcome({ ...input, socle: 4, h: [1n, 3n, 5n, 3n, 1n] }, "Theorem 9.4"), "outside");
});

test("one-layer conclusion requires the independent first-group premise", () => {
  const input = {
    base: "fixed", degrees: [], offsets: [9, 9, 9, 9, 8, 8, 8, 8, 8],
    h: [1n, 21n, 231n, 1771n, 10626n, 53127n, 230167n, 887337n, 3102792n],
    n: 21, socle: 19, bound: 9, character: 0, infinite: true, layer: 5, premises: {},
  };
  assert.equal(outcome(input, "Theorem 9.11"), "needs evidence");
  assert.equal(outcome({ ...input, premises: { firstRank: true } }, "Theorem 9.11"), "applicable");
  assert.deepEqual(layerConclusion(input), { degree: 14, rank: 51359n, quotient: 1768n });
  assert.equal(outcome({ ...input, h: input.h.slice(0, 7), premises: { firstRank: true } }, "Theorem 9.11"), "needs evidence");
});

test("the degree-150 rank evidence applies only to its certified fixture", () => {
  const { degrees, offsets, layer, firstRank } = TWO_LATE_WITNESS;
  const input = monomial(degrees, offsets, { layer });
  const receipt = JSON.parse(readFileSync(
    new URL("../../docs/verification/theorem-9-11-specialization-v1.json", import.meta.url), "utf-8",
  )).result;
  assert.deepEqual(degrees, receipt.base_degrees);
  assert.equal(firstRank, BigInt(receipt.first_minor.size));
  assert.equal(hasCertifiedFirstRank(input), true);
  assert.equal(outcome(input, "Theorem 9.11"), "applicable");
  assert.deepEqual(layerConclusion(input), {
    degree: receipt.target_degree, rank: BigInt(receipt.combined_minor.size),
    quotient: BigInt(receipt.quotient_dimension),
  });
  for (const change of [{ layer: 5 }, { base: "fixed" }, { offsets: offsets.slice(1) }]) {
    assert.equal(hasCertifiedFirstRank({ ...input, ...change }), false);
    assert.equal(outcome({ ...input, ...change }, "Theorem 9.11"), "needs evidence");
  }
});

test("the exact published indexes preserve counts, transfers and the replay command", () => {
  const inputs = [
    ["rank-protocol-index.json", "828968894daf186276301dc2c20b1c7597fd19fabfab480d03ef99ff0bba6dd1"],
    ["endpoint-witness-map.json", "ab04cb680462bd52baa3a898555207c63011980cb60892c10de09b4e770d5565"],
  ].map(([file, sha]) => {
    const bytes = readFileSync(new URL("./data/" + file, import.meta.url));
    assert.equal(createHash("sha256").update(bytes).digest("hex"), sha);
    return JSON.parse(bytes);
  });
  const archives = archiveIndexes(...inputs);
  assert.equal(archives.witness.length, 274);
  assert.equal(archives.endpoint.length, 402);
  assert.equal(archives.uniqueLists, 387);
  const filters = { index: "witness", B0: "9", u: "6", p: "6", s: "7", height: "5531", width: "5538",
    rank: "5531", name: "b9u6_001", multiplicities: "0, 0, 2, 15" };
  const [record, ...remaining] = filterIndex(archives, filters);
  assert.deepEqual(remaining, []);
  assert.deepEqual([record.H, record.D, record.rank], [5531, 5538, 5531]);
  assert.equal(replayCommand(record.path), "python -B verify_f06_transcript.py b9u6 1");
  const endpoints = filterIndex(archives, { ...filters, index: "endpoint", direction: "cover", multiplicities: "" });
  assert.ok(endpoints.length > 0);
  assert.ok(endpoints.every((row) => row.rank_type === "cover" && row.edges.some(([path]) => path === record.path)));
  assert.ok(endpoints.every((row) => archives.uses.get(record.path).some((use) => use.row === row)));
});
