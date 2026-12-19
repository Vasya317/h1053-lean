export function integerList(text, { empty = false, big = false } = {}) {
  const tokens = text.trim().split(/[\s,]+/).filter(Boolean);
  if ((!empty && tokens.length === 0) || tokens.some((value) => !/^\d+$/.test(value))) {
    throw new Error("Enter nonnegative integers separated by commas or spaces.");
  }
  const result = tokens.map((value) => big ? BigInt(value) : Number(value));
  if (!big && result.some((value) => !Number.isSafeInteger(value))) {
    throw new Error("Each degree must be a safe integer.");
  }
  return result;
}

export function choose(n, k) {
  if (k < 0 || n < k) return 0n;
  const terms = Math.min(k, n - k);
  let value = 1n;
  for (let i = 1; i <= terms; i++) {
    value = value * BigInt(n - terms + i) / BigInt(i);
  }
  return value;
}

export function hilbertBase(degrees) {
  let result = [1n];
  for (const degree of degrees) {
    const expanded = [];
    let window = 0n;
    for (let i = 0; i < result.length + degree - 1; i++) {
      window += (result[i] ?? 0n) - (result[i - degree] ?? 0n);
      expanded.push(window);
    }
    result = expanded;
  }
  return result;
}

export function lateSeries(base, lateDegrees) {
  let coefficients = [...base];
  for (const shift of lateDegrees) {
    const expanded = [...coefficients, ...Array(shift).fill(0n)];
    for (let i = 0; i < coefficients.length; i++) expanded[i + shift] -= coefficients[i];
    coefficients = expanded;
  }
  const firstNonpositive = coefficients.findIndex((value) => value <= 0n);
  return {
    coefficients,
    truncated: firstNonpositive < 0 ? coefficients : coefficients.slice(0, firstNonpositive),
    firstNonpositive,
  };
}

const known = (value, predicate) => value == null ? null : predicate(value);
const condition = (label, state) => ({ label, state });
const guide = (path) => "https://github.com/Vasya317/h1053-lean/blob/main/docs/" + path;

export const TWO_LATE_WITNESS = Object.freeze({
  degrees: Object.freeze([5, 5, 5, ...Array(18).fill(9)]),
  offsets: Object.freeze([9, 9, 9, 9, 8, 8, 8, 8, 8]),
  layer: 6,
  firstRank: 7084n,
});

export function hasCertifiedFirstRank(input) {
  const { degrees, offsets, layer, h } = input;
  const fixture = TWO_LATE_WITNESS;
  return input.base === "monomial" && input.character === 0 && input.n === 21
    && input.socle === 156 && input.bound === 9 && layer === fixture.layer
    && degrees.length === fixture.degrees.length && degrees.every((d, i) => d === fixture.degrees[i])
    && offsets.length === fixture.offsets.length && offsets.every((offset, i) => offset === fixture.offsets[i])
    && h[2] === 231n && h[3] === 1771n && h[6] === 230167n;
}

export function evaluateTheorems(input) {
  const { base, degrees, offsets, n, socle: N, bound: B, character, infinite, h,
    delta, depth: r, sequenceLength: m, layer: u, premises } = input;
  const fixed = base !== "joint";
  const monomial = base === "monomial";
  const completeIntersection = base !== "fixed";
  const characteristicZero = known(character, (value) => value === 0);
  const common = condition("The field is infinite", character === 0 ? true : infinite);
  const strict = (width) => known(N, (value) => value > 2 * width);
  const widthCondition = (width) => condition("The socle degree satisfies N > 2B",
    width == null ? null : strict(width));
  const baseCondition = condition("The base is a fixed Artinian Gorenstein quotient", fixed);
  const charCondition = condition("The field has characteristic zero", characteristicZero);
  const inRange = (width) => condition("Every offset is within the stated window",
    width == null ? null : offsets.every((offset) => offset <= width));
  const dimension = (d) => {
    if (d == null) return null;
    if (d < 0 || (N != null && d > N)) return 0n;
    return h[d] ?? null;
  };
  const idealDimension = (d) => {
    const value = dimension(d);
    return value == null || n == null ? null : choose(n + d - 1, d) - value;
  };
  const lowProducts = (delta, dimensions) => {
    if (delta == null || n == null) return null;
    const flags = [];
    for (let i = 0; i < delta; i++) flags.push(known(idealDimension(i), (d) => d === 0n));
    for (let i = 0; i < dimensions.length; i++) {
      flags.push(known(idealDimension(delta + i), (d) => d === dimensions[i]));
    }
    return flags.includes(false) ? false : flags.includes(null) ? null : true;
  };
  const threeGeneratorProfile = (steps) => delta == null || n == null ? null :
    lowProducts(delta, Array.from({ length: steps + 1 }, (_, i) => 3n * choose(n + i - 1, i)));
  const dMin = degrees.length ? Math.min(...degrees) : null;
  const prime = premises.prime ?? (monomial && dMin != null && B < dMin ? true : null);
  const avoidanceWindow = monomial ? dMin : delta;
  const U0 = Math.floor(B / 2);
  const Rho = idealDimension(B);
  const h0 = dimension(U0);
  const early = [];
  if (Rho == null || !offsets.includes(B)) early.push(null);
  else {
    for (let u = U0 + 1; u <= B; u++) {
      const source = offsets.filter((b) => b >= u).map((b) => dimension(b - u));
      const target = dimension(u);
      early.push(source.includes(null) || target == null ? null :
        source.reduce((sum, d) => sum + d, 0n) <= target - Rho);
    }
  }
  const evaluations = [16n, 136n, 816n, 3873n, 15456n, 53856n];
  const profileCheck = evaluations.map((d, i) => known(dimension(i + 1), (v) => v === d));
  const pointProfile = profileCheck.includes(false) ? false : profileCheck.includes(null) ? null : true;
  const check19 = lowProducts(5, [3n, 63n, 693n, 5313n]);
  const firstCount = offsets.filter((b) => b === 9).length;
  const secondCount = offsets.filter((b) => b === 8).length;
  const proofOffset = (a) => delta == null ? null : delta + a;
  const assume = (name, state) => condition(name, state ?? null);
  const list = [];
  const add = (name, url, conditions, formula = "series") => {
    const checks = [common, ...conditions];
    list.push({
      name, url: guide(url), formula, checks,
      outcome: checks.some((x) => x.state === false) ? "outside" :
        checks.some((x) => x.state === null) ? "needs evidence" : "applicable",
    });
  };
  add("Theorem 1.1", "THEOREM-1.1.md", [charCondition, widthCondition(B),
    condition("Fixed squarefree base or jointly general quadrics", completeIntersection && degrees.every((d) => d === 2))]);
  add("Theorem 1.2", "THEOREM-1.2.md", [charCondition, widthCondition(B),
    condition("Fixed quadratic and cubic monomial base", monomial && degrees.every((d) => d === 2 || d === 3)),
    condition("B is at most 9", B <= 9)]);
  add("Theorem 6.3", "ARBITRARY-DEGREES.md#why-the-width-four-result-works", [charCondition, widthCondition(B),
    condition("Fixed pure powers or jointly general defining forms", completeIntersection),
    condition("B is at most 4", B <= 4)]);
  add("Corollary 6.7", "ARBITRARY-DEGREES.md#why-the-variable-bound-works", [charCondition,
    condition("Fixed pure powers or jointly general defining forms", completeIntersection),
    condition("B is at least 3", B >= 3), condition("B^2 + 3B < 2n + 1",
      known(n, (value) => BigInt(B) ** 2n + 3n * BigInt(B) < 2n * BigInt(value) + 1n))]);
  add("Theorem 9.2", "EARLY-WINDOW.md#theorem-92-a-geometrically-prime-comparison-ideal", [
    baseCondition, widthCondition(B), assume("A geometrically prime comparison ideal agrees through B", prime)]);
  add("Corollary 9.3", "RESULT-NOTES.md#corollary-93", [charCondition,
    condition("Jointly general defining and late forms", base === "joint"),
    condition("At least three variables", known(n, (value) => value >= 3)),
    condition("Every offset is below the smallest defining degree", known(dMin, (d) => offsets.every((b) => b < d)))]);
  add("Theorem 9.4", "EARLY-WINDOW.md#theorem-94-a-first-relation-space-avoiding-products", [baseCondition,
    condition("At least three variables", known(n, (value) => value >= 3)),
    condition("The minimum defining degree is at least two", known(avoidanceWindow, (value) => value >= 2)),
    inRange(avoidanceWindow),
    condition("N > 2δ for the minimum defining degree δ", avoidanceWindow == null ? null : strict(avoidanceWindow)),
    assume("The fixed defining forms are a regular sequence", monomial ? true : premises.regularDefining),
    assume("The degree-δ relation space contains no nonzero product of positive degrees",
      monomial ? false : premises.avoidance)]);
  const oneOrRegular = [baseCondition, inRange(delta == null || r == null ? null : delta + r),
    widthCondition(delta == null || r == null ? null : delta + r),
    condition("1 ≤ r ≤ δ − 2", r == null || delta == null ? null : r >= 1 && r <= delta - 2)];
  add("Theorem 9.5", "EARLY-RELATIONS.md#theorem-95-one-equation-in-the-early-window", [...oneOrRegular,
    condition("At least three variables", known(n, (value) => value >= 3)),
    assume("The early ideal through δ + r is generated by one nonzero form of degree δ", premises.oneEquation)]);
  add("Theorem 9.6", "EARLY-RELATIONS.md#theorem-96-a-bound-on-the-dimension-of-early-relations", [baseCondition,
    charCondition, widthCondition(B), condition("The nonempty list attains B", offsets.includes(B)),
    condition("The source dimension inequalities hold above the central layer",
      early.includes(false) ? false : early.includes(null) ? null : true),
    condition("The central dimension inequality holds", n == null || Rho == null || h0 == null ? null :
      choose(n + B - U0 - 1, B - U0) - Rho >= h0)]);
  add("Theorem 9.7", "PROFILES-AND-POINTS.md#theorem-97-two-steps-of-dimensions", [baseCondition,
    condition("At least 16 variables", known(n, (v) => v >= 16)),
    condition("δ is at least 4", known(delta, (v) => v >= 4)), inRange(proofOffset(2)), widthCondition(proofOffset(2)),
    condition("The ideal has the two-step Hilbert profile", threeGeneratorProfile(2))]);
  add("Theorem 9.8", "PROFILES-AND-POINTS.md#theorem-98-a-third-step", [baseCondition,
    condition("At least 21 variables", known(n, (v) => v >= 21)),
    condition("δ is at least 5", known(delta, (v) => v >= 5)), inRange(proofOffset(3)), widthCondition(proofOffset(3)),
    condition("The ideal has the three-step Hilbert profile", threeGeneratorProfile(3))]);
  add("Theorem 9.9", "PROFILES-AND-POINTS.md#theorem-99-a-regular-sequence-in-the-window", [...oneOrRegular,
    condition("At least two early generators", known(m, (v) => v >= 2)),
    condition("n ≥ (2m − 1)r + 2m", n == null || m == null || r == null ? null :
      BigInt(n) >= (2n * BigInt(m) - 1n) * BigInt(r) + 2n * BigInt(m)),
    assume("A degree-δ regular sequence of length m generates the ideal through δ + r", premises.earlyRegular)]);
  add("Theorem 9.10", "PROFILES-AND-POINTS.md#theorem-910-evaluation-at-a-fixed-point-set", [baseCondition,
    condition("Exactly 16 variables", known(n, (v) => v === 16)),
    condition("N > 14", strict(7)), inRange(7),
    condition("The initial Hilbert profile matches", pointProfile),
    assume("The base arises from a weighted set of distinct rational points with stable late evaluation",
      premises.points)]);
  add("Theorem 9.11", "TWO-LATE-DEGREES.md", [baseCondition, charCondition,
    condition("Exactly 21 variables", known(n, (v) => v === 21)),
    condition("N > 18", strict(9)),
    condition("The required early ideal dimensions hold", check19),
    condition("Both offsets 8 and 9 occur and the list has no other offsets",
      firstCount > 0 && secondCount > 0 && firstCount + secondCount === offsets.length),
    condition("A valid target layer N − u is selected", N == null || u == null ? null : u >= 0 && u <= N),
    assume("The offset-9 group already has maximal rank in this layer",
      hasCertifiedFirstRank(input) ? true : premises.firstRank)], "layer");
  return list;
}

export function layerConclusion(input) {
  const { h, socle: N, layer: u, offsets } = input;
  if (N == null || u == null) return null;
  const dimension = (i) => i < 0 || i > N ? 0n : h[i];
  const target = dimension(u);
  const sources = offsets.map((offset) => dimension(offset - u));
  if (target == null || sources.some((value) => value == null)) return null;
  const total = sources.reduce((sum, value) => sum + value, 0n);
  const rank = total < target ? total : target;
  return { degree: N - u, rank, quotient: target - rank };
}
