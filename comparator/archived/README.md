# Comparator targets in the restored H1053 project

The [verification matrix](../../docs/VERIFICATION.md) gives the scope of
the recorded checks. These targets use the original Lean proof archive
from [Zenodo v0.1.0](https://doi.org/10.5281/zenodo.25042269) and the
repository's Lean 4.36.0 and Mathlib pins.

| Target | What it compares | Recorded local checks |
|---|---|---|
| [Theorem 9.11 and Corollary 9.12](two-late.json) | A common rank open on one base and the paired-base conclusion under full Hilbert agreement | Challenge and Solution source checks with retained archive objects. Allowed solution axioms. The negative controls change the joint rank and reduce Hilbert agreement to degree zero. |
| [Theorem 1.2](mixed-b9.json) | The exact mixed quadratic and cubic theorem with width at most nine | Type verification rejects width ten. Both wrappers built with verified V55 objects. The [export attempt](../../docs/verification/theorem-1-2-export-attempt-v1.json) produced the Challenge export and stopped during the Solution export. |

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
the original driver has the mixed-base configuration:

```sh
lake comparator --config mixed-b9.json
```

Prepare extra time and memory for a cold build, especially for the mixed-base
finite ranks. The [archive comparison receipt](../../docs/verification/archived-comparator-local-v1.json)
pins the earlier local inputs and logs. The
[verification matrix](../../docs/VERIFICATION.md) also lists newer local
export comparisons and kernel outcomes.

## Set up the expanded driver

The expanded driver keeps the published proof project as the same path
dependency. After the archive modules are available, prepare a sibling
driver and choose a Comparator target.

```sh
mkdir -p .restore/h1053/driver-uniform
cp comparator/archived/*.lean comparator/archived/*.json .restore/h1053/driver-uniform/
cp comparator/series/*.lean comparator/series/*.json .restore/h1053/driver-uniform/
cp comparator/archived/lakefile-uniform.toml .restore/h1053/driver-uniform/lakefile.toml
cp lean-toolchain .restore/h1053/driver-uniform/
cd .restore/h1053/driver-uniform
lake update
lake comparator --config two-late-v2.json
```

The recorded two-late verdicts use the Lean-mode sandboxed Comparator and the separately pinned supplemental verified con checkers in [REPRODUCE.md](../../docs/REPRODUCE.md#supplemental-two-late-kernel-replays). The paranoid configuration is an additional experiment.

The v2 Challenge places the shared rank definition in a separate module
so that its generated proof dependencies match the published definition.
Use `two-late-mixed.json` for the separate mixed-rank declaration of Theorem
9.11. Use `theorem-9-4-v2.json` for the fixed-base Theorem 9.4, and the
corresponding numbered configuration for each of Theorems 9.5 through 9.10.
The initial 9.4 and two-late fixtures retain the original comparison inputs.
Their strict comparisons stopped on generated helper declarations in the
conclusion definitions. The Linux proof sandbox requires `bubblewrap`.
