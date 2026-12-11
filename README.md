# H1053: Lean 4 companion

This repository makes the proofs in *Late Forms in Complete Intersections and
Fixed Gorenstein Quotients* easier to find, import, and verify. The
[published article and complete archive](https://doi.org/10.5281/zenodo.25042269)
remain the authoritative record. [Read the PDF directly](https://zenodo.org/records/25042269/files/manuscript.pdf)
without downloading the archive.

Theorem 1.1 gives the Hilbert-series formula for fixed finite lists of late
forms on the squarefree quadratic base and for jointly general regular
quadrics, over an infinite field of characteristic zero and with `2 * B < n`.
Theorem 1.2 treats the fixed mixed quadratic/cubic monomial base for
`B ≤ 9` and `2 * B < N`. Neither is a proof of the unrestricted
Fröberg conjecture.

| What you want to do | Where to start |
| --- | --- |
| Find a proof from the paper | [All 32 numbered results](docs/RESULTS.md), also [JSON](docs/numbered-results.json) |
| Apply Theorem 1.1 in a Lean project | [Worked example over `ℚ`](examples/consumer/ImportH1053.lean) and [Git dependency setup](#use-in-another-lean-project) |
| Replay Theorem 1.1 with Comparator | [Verify the published proof exports on Linux](docs/ASSURANCE.md#replay-theorem-11-without-rebuilding) |
| Look up or import only Theorem 1.2 | [Statement and certificate guide](docs/THEOREM-1.2.md), then [the targeted archive route](docs/REPRODUCE.md#c-import-only-theorem-12) |
| Inspect certificates or check every archived proof root | [Restore the exact Zenodo release](docs/REPRODUCE.md) |
| Inspect scope, authorship, and review | [Formalization metadata](formalization.yaml) and [published provenance](docs/published-provenance.md) |
| Understand what the checks establish | [Assurance and Comparator](docs/ASSURANCE.md) |
| Read the API in a browser | [Theorem 1.1 and its two formulas](docs/THEOREM-1.1.md); [offline rank and pairing reference](docs/downloads/) |

## Read and check locally

Install [Elan](https://github.com/leanprover/elan) and Python 3.11 or later.
From a checkout of this repository:

```sh
python scripts/verify.py --bootstrap
```

Lake reads the Lean 4.36.0 pin and the exact Mathlib dependency graph.
The verification checks the bytes of all 184 Lean source files copied from
Zenodo, builds the compact package, and checks transitive axioms of its four
named proof roots. The original catalogue covers **32 numbered results and
41 distinct Lean declarations**; these are not the same units. The other
37 named declarations, including the exact Theorem 1.2 with its rank
certificates, are in the full archive.

## Use in another Lean project

Use the [same Lean toolchain](lean-toolchain). A fresh consumer of the
published tag can use the following dependency in its `lakefile.toml`:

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

## Cite and report issues

See [CITATION.cff](CITATION.cff). Cite the paper by its version DOI and,
for reproducibility, give the companion tag or exact commit you used. If
you find an inconsistency, please [open an issue](https://github.com/Vasya317/h1053-lean/issues)
with the paper label, declaration, commit, and command. Do not include
credentials or private files. The released H1053 materials retain CC BY 4.0;
upstream dependencies retain their own licenses.
