# H1053: Lean 4 companion

This repository makes the proofs in *Late Forms in Complete Intersections and
Fixed Gorenstein Quotients* easier to find, import, and verify. The
[published article and complete archive](https://doi.org/10.5281/zenodo.25042269)
remain the authoritative record.

Theorem 1.1 gives the Hilbert-series formula for fixed finite lists of late
forms on the squarefree quadratic base and for jointly general regular
quadrics, over an infinite field of characteristic zero and with `2 * B < n`.
Theorem 1.2 treats the fixed mixed quadratic/cubic monomial base for
`B ≤ 9` and `2 * B < N`. Neither is a proof of the unrestricted
Fröberg conjecture.

| What you want to do | Where to start |
| --- | --- |
| Find a proof from the paper | [All 32 numbered results](docs/RESULTS.md), also [JSON](docs/numbered-results.json) |
| Import Theorem 1.1 or the general rank and pairing modules | [Use the compact Lake package](#use-in-another-lean-project) |
| Import Theorem 1.2, inspect rank witnesses, or replay the full formalization | [Restore the exact Zenodo release](docs/REPRODUCE.md) |
| Inspect scope, authorship, and review | [Formalization metadata](formalization.yaml) and [published provenance](docs/published-provenance.md) |
| Understand what the checks establish | [Assurance and Comparator](docs/ASSURANCE.md) |
| Read the API reference offline | [Download the HTML snapshot](docs/downloads/) or [rebuild it with doc-gen4](docbuild/) |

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

Use the [same Lean toolchain](lean-toolchain). In your `lakefile.toml`:

```toml
[[require]]
name = "publication_formalization"
git = "https://github.com/Vasya317/h1053-lean.git"
rev = "v0.1.0"
```

For reproducible downstream work, retain your generated `lake-manifest.json`,
or set `rev` to the exact commit shown on the release.

```lean
module

import PublicationFormalization

#check PublicationFormalization.H1053.h1053QuadraticFull
#check PublicationFormalization.H1053.h1053HilbertSeries_from_gradedRanks
#check PublicationFormalization.H1053.h1053MonomialPerfectPairing
```

Run `lake update` and `lake build`. The expanded project uses the same
package and module names: use it **instead of** the compact package when you
need Theorem 1.2 or the complete development.

## Cite and report issues

See [CITATION.cff](CITATION.cff). Cite the paper by its version DOI and,
for reproducibility, give the companion tag or exact commit you used. If
you find an inconsistency, please [open an issue](https://github.com/Vasya317/h1053-lean/issues)
with the paper label, declaration, commit, and command. Do not include
credentials or private files. The released H1053 materials retain CC BY 4.0;
upstream dependencies retain their own licenses.
