# H1053 · Late Forms in Complete Intersections and Fixed Gorenstein Quotients

What happens to the Hilbert series when we add several general forms near the
socle degree? The paper gives formulas under explicit hypotheses on the base,
the degrees of the new forms and, in some cases, the first relations of the base.

[Read the current paper (v0.1.2)](https://zenodo.org/records/25433184/files/H1053-v0.1.2.pdf)
· [Previous editorial edition (v0.1.1)](https://doi.org/10.5281/zenodo.25277287)
· [Original paper and Lean proof archive (v0.1.0)](https://doi.org/10.5281/zenodo.25042269)
· [Map of all 32 results](docs/RESULTS.md)

## Two cubics, one surviving cubic class

In $A=\mathbb{Q}[x,y,z]/(x^2,y^2,z^3)$, quotienting by $xz^2$ and $yz^2$
leaves the class of $xyz$ in degree 3. In degree 4, the only basis monomial
$xyz^2$ is a multiple of either generator, so it vanishes.

| Choice of cubic generators | Hilbert dimensions in degrees 0 to 4 |
| --- | --- |
| None | $1,3,4,3,1$ |
| $xz^2$ and $yz^2$ | $1,3,4,1,0$ |
| $xz^2$ twice (degenerate pair) | $1,3,4,2,0$ |

[Work through Example 1.3](docs/TWO-CUBICS.md) ·
[Follow Theorem 1.2 from the formula to a rank certificate](docs/THEOREM-1.2.md)

| Explore the mathematics | Use the Lean proofs | Verify the results |
| --- | --- | --- |
| [Notes on all 32 results](docs/RESULT-NOTES.md) and [exact paper locators](docs/RESULTS.md) | [Apply Theorem 1.1 over the rationals](examples/consumer/ImportH1053.lean), [set up a Git dependency](#use-in-another-lean-project) or [restore a result](docs/REPRODUCE.md) | [Replay the Theorem 1.2 matrix witness](docs/THEOREM-1.2.md#replay-the-arithmetic) or [run Comparator for Theorem 1.1](docs/ASSURANCE.md#replay-theorem-11-without-rebuilding) |

## Results by mathematical setting

| Result | Scope | Start here |
| --- | --- | --- |
| Theorem 1.1 | Squarefree quadratic base and jointly general defining quadrics, with $n>2B$ | [Paper to Lean](docs/THEOREM-1.1.md) |
| Theorem 1.2 | Fixed quadratic and cubic monomial bases, with $B\le9$ and $N>2B$ | [Proof and certificate](docs/THEOREM-1.2.md) |
| Theorem 6.3 | Arbitrary defining degrees $d_i\ge2$, with $B\le4$ and $N>2B$ | [Degree range and specialization](docs/ARBITRARY-DEGREES.md#why-the-width-four-result-works) |
| Corollary 6.7 | Arbitrary defining degrees with $B\ge3$ and $n>(B^2+3B-1)/2$ | [Variable-bound criterion](docs/ARBITRARY-DEGREES.md#why-the-variable-bound-works) |
| Theorem 9.2 and Corollary 9.3 | A geometrically prime relation window on a fixed base, and the jointly general case before the first relation | [Prime window](docs/RESULT-NOTES.md#theorem-92) · [Free window](docs/RESULT-NOTES.md#corollary-93) |
| Theorems 9.4 to 9.10 | Fixed quotients with product avoidance, early relation profiles, regular sequences or stable point evaluations | [Fixed-base criteria](docs/RESULT-NOTES.md#fixed-gorenstein-quotients) |
| Theorem 9.11 and Corollary 9.12 | Rank for two late degrees in one layer, conditional on the rank of the first group | [Mixed rank](docs/TWO-LATE-DEGREES.md) · [Two-base comparison](docs/TWO-LATE-DEGREES.md#corollary-912-compare-two-bases) |

The intermediate results give tools for controlling [shadows and obstruction
strata](docs/RESULT-NOTES.md#shadows-and-rank-strata) and for bounding
[products through the fixed cokernel](docs/RESULT-NOTES.md#fixed-cokernel).
Follow the [proof path and Lean dependency diagram](PROOF-PATH.md)
to see where these tools enter the arguments.
Use the [interactive tools](tools/explorer/README.md) to check theorem
hypotheses, calculate Hilbert coefficients and trace archived certificates.
The [verification matrix](docs/VERIFICATION.md) records the available
evidence for each numbered result. Replay the [twelve theorem witnesses](examples/witnesses/README.md)
and the [twenty other cases](docs/REPRODUCE.md#replay-the-remaining-numbered-results)
with their recorded inputs and outputs.
See [formalization metadata](formalization.yaml),
[published provenance](docs/published-provenance.md) and the
[offline rank and pairing reference](docs/downloads/) for supporting material.

## Read and check locally

Install [Elan](https://github.com/leanprover/elan) and Python 3.11 or later.
From a checkout of this repository:

```sh
python scripts/verify.py --bootstrap
```

Lake reads the Lean 4.36.0 pin and the exact Mathlib dependency graph.
The verification checks the bytes of all 209 Lean source files copied from
Zenodo, builds the compact package, and checks transitive axioms of its eight
named proof roots. The [first clean compact build](docs/verification/compact-clean-rebuild-v1.json)
covered 184 source modules and four named proof roots. The [expanded check](docs/verification/reader-applications-v2.json)
covered 209 source modules and eight named proof roots with retained dependency objects.
The [compact continuation](docs/verification/compact-retained-boundary-v1.json)
compiled 208 of those modules from source, used the hash-verified retained
boundary object, and checked all eight named proof roots again.
The [fresh compact source build](docs/verification/compact-fresh-source-build-v1.json)
compiled all 209 project sources with a newly compiled boundary and checked
the allowed axioms of all eight named proof roots on that resulting library.
The [verification matrix](docs/VERIFICATION.md) links a checked Lean application
for each of the **41 declarations across 32 numbered results**. The full archive
supplies the 33 declarations outside the compact package, including Theorem 1.2
and its rank certificates. The [complete proof export reconstruction](docs/REPRODUCE.md#reconstruct-the-complete-theorem-12-proof-export)
provides the pinned archive parts, exact replacement receipts and verification
commands for that theorem. The 15 strengthened comparison targets have
independent Challenge/Solution exports, exact definition comparisons,
negative controls and full independent kernel coverage through their
assigned verification routes. Fourteen use the sandboxed Comparator and
six modes; Theorem 1.2 uses the
[partitioned independent Leck replay](docs/verification/theorem-1-2-v55-leck-partitioned-replay-v1.json)
with all 2,787,559 groups accounted for. The
[proof-data release](https://github.com/Vasya317/h1053-lean/releases/tag/proof-exports-uniform-v1)
provides the exact export parts and replay traces.

Run the applications of Example 1.3, Theorem 6.3, Corollary 6.7, and
Theorem 9.2 from the separate Lake project after restoring the pinned
Mathlib cache:

```sh
lake -d examples/consumer build ImportTwoCubics ImportWidthFour ImportVariableBound ImportPrimeWindow
```

The [Lean reader applications receipt](docs/verification/reader-applications-v2.json)
records the targeted build and example checks with retained dependency objects.

## Use in another Lean project

Use the [same Lean toolchain](lean-toolchain). For Theorem 1.1, a consumer
of the original published tag can use the following dependency in its
`lakefile.toml`:

```toml
[[require]]
name = "publication_formalization"
git = "https://github.com/Vasya317/h1053-lean.git"
rev = "8404958d3b1aac56c92da4385758d9f1d236e009" # v0.1.0
```

For an existing project, check that its Lean toolchain and Mathlib revision
match this release (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` for Mathlib).
Review changes to `lean-toolchain` and `lake-manifest.json` before committing.
Run the targeted update `lake update publication_formalization` instead of
updating all packages. Keep the resolved lockfile with your project.

```lean
module

import PublicationFormalization.H1053.QuadLinearHilbertSeries

#check PublicationFormalization.H1053.h1053QuadraticFull
```

Run `lake build`. [The worked example](examples/consumer/ImportH1053.lean)
applies both conclusions for two late forms over `ℚ`, rather than merely
checking the name. To try it from this checkout in a fresh external project:

```sh
python scripts/check_git_consumer.py .restore/example-consumer --bootstrap
```

Before a new companion release, run the same command with `--revision`
set to the proposed public Git SHA and save the complete build log. Use a
fresh consumer directory and a machine with headroom: one proof module alone
used more than 24 GB of resident memory during a clean local build. The **consumer** scope of
[Lean proof checks](.github/workflows/lean.yml) also checks installation and
the light rank and pairing imports from that exact Git SHA. Keep both
results; the hosted smoke is not the worked example or a full proof build.
The expanded project uses the same
package and module names: use it **instead of** the compact package when you
need Theorem 1.2 or the complete development.

The [cached Git consumer route](docs/REPRODUCE.md#e-apply-the-compact-results-from-a-public-git-checkout)
checks five worked applications in a separate project at a fixed public
revision. Its receipt pins the Git checkout and the retained build objects.

## Cite and report issues

All public material in this repository must be in English, including
documentation, examples, source comments, interface text and verification
reports. The regular test suite rejects Cyrillic in tracked filenames and
text, including text inside ZIP files. Review rendered or image-only
material for language before publishing it.

See [CITATION.cff](CITATION.cff). Cite the paper by its version DOI and,
for reproducibility, give the companion tag or exact commit you used. If
you find an inconsistency, please [open an issue](https://github.com/Vasya317/h1053-lean/issues)
with the paper label, declaration, commit, and command. Do not include
credentials or private files. The released H1053 materials retain CC BY 4.0;
upstream dependencies retain their own licenses.
