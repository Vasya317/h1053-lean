# Comparator targets in the restored H1053 project

The [verification matrix](../../docs/VERIFICATION.md) gives the scope of
the recorded checks. These targets use the original Lean proof archive
from [Zenodo v0.1.0](https://doi.org/10.5281/zenodo.25042269) and the
repository's Lean 4.36.0 and Mathlib pins.

| Target | What it compares | Recorded local checks |
|---|---|---|
| [Theorem 9.11 and Corollary 9.12](two-late.json) | A common rank open on one base and the paired-base conclusion under full Hilbert agreement | Challenge and Solution source checks with retained archive objects. Allowed solution axioms. The negative controls change the joint rank and reduce Hilbert agreement to degree zero. |
| [Theorem 1.2](mixed-b9.json) | The exact mixed quadratic and cubic theorem with width at most nine | Statement-only Challenge source check. Type verification rejects width ten. The Solution route needs the restored finite proof dependencies. |

The two-late Challenge copies the profile and rank-open predicates from
the archived declaration sources. It imports the earlier common module
without either target theorem. The mixed-base Challenge imports the
archive's separate statement-only module. Every Solution calls the
corresponding original theorem. The intentional proof holes occur in the
Challenge fixtures.

## Set up the separate driver

Use the [archive restore instructions](../../docs/REPRODUCE.md) to create and
check `.restore/h1053/lean`. On Linux, create a sibling driver from the
repository root:

```sh
mkdir -p .restore/h1053/driver
cp comparator/archived/*.lean comparator/archived/*.json comparator/archived/lakefile.toml .restore/h1053/driver/
cp lean-toolchain .restore/h1053/driver/
cd .restore/h1053/driver
lake update
```

The driver uses the restored proof project as a path dependency. Its
configuration creates no default build target. After the required archive
modules have been built, run the inexpensive local type controls:

```sh
lake env lean CheckArchivedTargets.lean
```

## Run Comparator in its Linux sandbox

With the required archived modules available and `bubblewrap` installed,
select the configuration for the result of interest:

```sh
lake comparator --config two-late.json
lake comparator --config mixed-b9.json
```

Prepare extra time and memory for a cold build, especially for the mixed-base
finite ranks. The [archive comparison receipt](../../docs/verification/archived-comparator-local-v1.json)
pins the local inputs and logs. Proof exports and independent kernel
verdicts are pending for these targets.
