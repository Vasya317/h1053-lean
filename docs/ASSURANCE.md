# What the verification says

Use the [verification matrix](VERIFICATION.md) to find the evidence for
each numbered result and each of its Lean declarations.

1. **Artifact identity.** The original Zenodo bytes are pinned. The compact
   package copies source modules without rewriting the proofs.
2. **Lean kernel.** The original [clean compact build](verification/compact-clean-rebuild-v1.json)
   compiled 184 H1053 modules, ran the external Lake consumer example, and checked four named roots.
   The [expanded compact verification](verification/reader-applications-v2.json)
   covered 209 H1053 source modules and eight named roots with retained dependency objects.
   A separate [Windows clean rebuild attempt](verification/compact-expanded-attempts-v1.json)
   ran out of memory. A targeted dependency build succeeded. The isolated
   `F05B5BoundaryCoverReplay` build reached the 24 GiB limit, including a
   [synchronous run restricted to Lean object output](verification/compact-boundary-synchronous-v1.json).
   A [separate allocator control](verification/compact-boundary-allocator-v1.json)
   also stopped on allocation failure, with a reported Windows job commit peak of 24579.8 MiB.
   An [earlier independent source replay](verification/historical-boundary-source-replay-v1.json)
   compiled that exact boundary module and its ten local imports from the
   published archive. Its observed Lean private memory peaked at 24.62 GiB.
   The [isolated compact build receipt](verification/compact-independent-build-v1.json)
   records fresh project objects for the 167 compact sources independent of
   the boundary module. The [compact continuation](verification/compact-retained-boundary-v1.json)
   compiled 41 additional modules from source using the hash-verified retained
   boundary object. The resulting 208 fresh objects and one retained object
   supported successful axiom reports for all eight compact proof roots.
   The [split boundary replay](verification/compact-boundary-split-v1.json)
   checked all 18 rows, the original boundary count definition and both theorem
   types with a split Lean proof. The later
   [fresh compact build](verification/compact-fresh-source-build-v1.json)
   combines 167 independently compiled project sources, a newly compiled
   boundary, and 41 modules recompiled against that boundary. The fresh
   umbrella import reports the permitted axioms of all eight named roots.
   The full archive route builds and checks all 41 named declarations.
   The clean-build export of Theorem 1.1 is byte-identical to the export accepted
   by both independent kernels in the retained-export replay.
3. **Statement comparison.** On Linux with `bubblewrap`, run
   `lake comparator --config comparator.json` against Theorem 1.1.
   The Challenge gives its formal type in terms of the published definitions;
   the Solution invokes the exact original theorem. The intentional
   `sorry` in the Challenge is not imported by the public library or
   Solution. On supported Linux installations, adding `--paranoid` requests
   the independently implemented checkers shipped with that Lean toolchain.
   The [retained-export receipt](verification/theorem-1-1-retained-v1.json)
   records the independent con-ron and con-leche replays of the exact
   theorem's proof export. This does not substitute for the Comparator's
   Challenge/Solution comparison or a clean source build.
   The separate [statement-match receipt](verification/theorem-1-1-statement-match-v1.json)
   records a local check of the clean-build Challenge and Solution exports
   using Lake's comparison functions. Both conclusion definitions matched
   in full. The exact Solution export passed Lean's default and paranoid
   checks and all four bundled independent checkers: lean4lean, NanoDa,
   con-ron, and con-leche. This local replay is distinct from the sandboxed
   GitHub Comparator run. The first hosted attempt
   ([job 149872324204](https://github.com/Vasya317/h1053-lean/actions/runs/48752738763/job/149872324204))
   lost contact with its runner, and a second attempt
   ([job 149906651227](https://github.com/Vasya317/h1053-lean/actions/runs/48762763885/job/149906651227))
   received a runner shutdown signal during source compilation. Neither
   returned a proof verdict. The dispatch-only workflow checks the size and
   SHA-256 of both [public clean-build exports](https://github.com/Vasya317/h1053-lean/releases/tag/proof-exports-theorem-1-1-v1)
   before giving them to Comparator for statement comparison and sandboxed
   kernel replay. That workflow does not claim a fresh GitHub source build.
   The [successful hosted run](https://github.com/Vasya317/h1053-lean/actions/runs/48763875151/job/149910500755)
   and its [machine-readable receipt](verification/theorem-1-1-hosted-comparator-v1.json)
   record acceptance by all six kernels and the separate exact-definition
   check. The sandboxed Comparator step completed in 5 minutes 12 seconds.
   Use `scripts/comparator_export.py` after building `+Challenge +Solution`
   to regenerate the inputs, or use the single-command route above to build
   and export untrusted solution source in the sandbox as well.
4. **Mathematical correspondence.** The comparator checks Lean statements and
   definitions. It does not interpret the text of the paper. Compare the
   paper's page 2 with [the clause-by-clause map](THEOREM-1.1.md) and
   the PDF-to-Lean index.
   In particular, keep the field assumptions, the bound `2 * B < n`,
   joint coefficient openness, and positive truncation in view.

The normal GitHub workflow checks the exact source inventory and three
declarations from the general rank and pairing modules. It does not rebuild
Theorem 1.1 on every push. Run `python scripts/verify.py` for the whole
compact library, including the theorem and its finite dependencies.
We do not claim
Palomar registration: this challenge currently imports H1053 definitions,
outside Palomar's permitted Challenge imports. A future submission needs
an independent statement file using only permitted imports and a verified
bridge to the exact published theorem.

Reservoir is a catalogue, not a proof verifier. This package works as a
pinned Git dependency without it. The published CC BY 4.0 material has not
been relicensed for Reservoir eligibility.

## Replay Theorem 1.1 without rebuilding

Download the [51 MB proof export bundle](https://github.com/Vasya317/h1053-lean/releases/download/proof-exports-theorem-1-1-v1/h1053-theorem-1-1-exports.tar.gz)
and run from this checkout, on Linux with the pinned Lean toolchain, Python
3.11 or later and `bubblewrap`:

```sh
python scripts/replay_comparator.py h1053-theorem-1-1-exports.tar.gz
```

This checks the exact bundle and individual hashes before invoking Comparator
and the additional conclusion-definition check. On Windows or macOS add
`--verify-only` for byte verification only. The recorded Linux Comparator
step took 5 minutes 12 seconds, not counting the initial download or toolchain
setup. This compares the published Lean statements for **Theorem 1.1**;
it does not rebuild Lean source or interpret the PDF. For the paper-to-Lean
mapping use [the mathematical walkthrough](THEOREM-1.1.md).

## Corollary 6.7 statement and comparison target

The [challenge](../VariableBoundChallenge.lean) uses the two published
conclusion definitions without importing the module that proves the
corollary. The [solution](../VariableBoundSolution.lean) applies that exact
archived declaration. Both modules built with Lean 4.36.0 using retained
dependencies. The historical [v1 type check](verification/corollary-6-7-local-check-v1.json)
rejected a syntax change that preserves the natural-number bound. The
[v2 type check](verification/corollary-6-7-local-check-v2.json) matches the
published type and rejects the genuinely weaker bound with right-hand side
`2*n + 3`. Its Lean boundary test proves that `B = 5, n = 19` separates the two bounds.

To repeat the local type check after building the pinned dependencies:

```sh
lake build +VariableBoundChallenge:olean +VariableBoundSolution:olean
lake env lean -j 1 --trust=0 -DwarningAsError=true scripts/check-variable-bound-type-v2.lean
```

For a separate Comparator run in the Linux proof sandbox, use the
[Corollary 6.7 configuration](../comparator/corollary-6-7.json):

```sh
lake comparator --config comparator/corollary-6-7.json
```

The [native replay receipt](verification/corollary-6-7-native-proof-replay-v1.json)
pins both proof exports and records the local comparison and six kernel
verdicts. The [Linux sandbox receipt](verification/sandboxed-comparator/h1053-corollary-6-7-proof-exports/attempt-001.json)
records successful Comparator replay on the same pair for Corollary 6.7.

## Theorem 6.3 statement and comparison target

The [width-four challenge](../WidthFourChallenge.lean) preserves both the
fixed-base formula and the jointly general conclusion with regularity.
The [solution](../WidthFourSolution.lean) applies the exact archived theorem.
The [local type-check receipt](verification/theorem-6-3-local-check-v1.json)
records the successful builds and the rejection of a test statement with
the bound widened from `B ≤ 4` to `B ≤ 5`.

```sh
lake build +WidthFourChallenge:olean +WidthFourSolution:olean
lake env lean scripts/check-width-four-type.lean
```

The [named Comparator configuration](../comparator/theorem-6-3.json) supplies
the separate Linux sandbox route:

```sh
lake comparator --config comparator/theorem-6-3.json
```

The [native replay receipt](verification/theorem-6-3-native-proof-replay-v1.json)
pins both proof exports and records the local comparison and six kernel
verdicts. The [Linux sandbox receipt](verification/sandboxed-comparator/h1053-theorem-6-3-proof-exports/attempt-001.json)
records successful Comparator replay on the same pair for Theorem 6.3.

## Theorem 9.2 statement and comparison target

The [challenge](../PrimeWindowChallenge.lean) keeps the actual base Hilbert
polynomial and all hypotheses, including geometric primality, degree-window
agreement, socle conditions, and the optional factors above the socle.
The [solution](../PrimeWindowSolution.lean) applies the archived theorem.
The [receipt](verification/theorem-9-2-local-check-v1.json) records the source
builds, the type match and the rejection of a test statement with
`2B ≤ N` in place of `2B < N`.

```sh
lake build +PrimeWindowChallenge:olean +PrimeWindowSolution:olean
lake env lean scripts/check-prime-window-type.lean
```

The [named Comparator configuration](../comparator/theorem-9-2.json) supplies
the separate Linux sandbox route:

```sh
lake comparator --config comparator/theorem-9-2.json
```

The [native replay receipt](verification/theorem-9-2-native-proof-replay-v1.json)
pins both proof exports and records the local comparison and six kernel
verdicts. The [Linux sandbox receipt](verification/sandboxed-comparator/h1053-theorem-9-2-proof-exports/attempt-001.json)
records successful Comparator replay on the same pair for Theorem 9.2.

## Targets from the restored archive

The [archive Comparator driver](../comparator/archived/README.md) provides
separate configurations for Theorems 1.2 and 9.11 and Corollary 9.12.
The [shared-rank and paired-base receipt](verification/two-late-v2-native-proof-replay-v1.json)
and the [separate mixed-rank receipt](verification/two-late-mixed-native-proof-replay-v1.json)
record exact export matches and four successful kernel modes for each export.
The Lean 4.36.0 con-leche and con-ron both exhausted their reduction fuel
while checking `h1053TwoLateManuscript_middle`. The original receipts preserve
those exits and the exact export hashes. The [supplemental checker receipt](verification/two-late-newer-kernels-v1.json)
records acceptance by the Lean 4.37.0-rc1 con-leche and con-ron in verified mode
on both unchanged Solution files. All six modes accepted across these two
versions. Windows readers can repeat the combined replay with the exact
export directory and both pinned distributions:

```text
python -B scripts/check_native_exports.py docs/verification/two-late-v2-native-proof-replay-v1.json <two-late-v2-export-directory> --windows-bin <Lean-4.36.0-bin> --supplemental-receipt docs/verification/two-late-newer-kernels-v1.json --supplemental-windows-bin <Lean-4.37.0-rc1-bin>
```

For the mixed-rank declaration, use `two-late-mixed-native-proof-replay-v1.json`
and its export directory. Each directory contains `challenge.ndjson` and
`solution.ndjson`. The command runs the original comparison and four
successful original modes, then runs the two newer checkers in verified mode.
Add `--verify-only` to check the exact inputs, executables and libraries
without running the checkers. This Windows replay has its own verdict.
Linux Comparator also accepted the [shared-rank and paired-base export](verification/sandboxed-comparator/h1053-two-late-v2-proof-exports/attempt-001.json)
and the [mixed-rank export](verification/sandboxed-comparator/h1053-two-late-mixed-proof-exports/attempt-001.json). The
[machine-readable receipt](verification/archived-comparator-local-v1.json)
records local negative controls for all three statements, and source checks
of both conditional-rank Solutions with retained objects. The mixed-base
Solution wrapper built against the verified V55 objects, and a
[reader application](verification/theorem-1-2-reader-application-v1.json)
applied the archived declaration. The [export attempt](verification/theorem-1-2-export-attempt-v1.json)
records a successful 1.2 Challenge export and an incomplete Solution export.
The exporter stopped while reading a private module object at a Windows
job commit peak of 24 GiB. Reading that same object separately returned the
digest pinned in the verified V55 member list. A
[second attempt without compiler IR](verification/theorem-1-2-no-ir-export-v1.json)
matched the Challenge bytes exactly. Its Solution import reached the same
24 GiB commit limit while reading a different, separately verified V55 object.
The [assembled export receipt](verification/theorem-1-2-v55-exports-v1.json)
records the full Challenge and Solution and their separately verified SHA-256
digests. The [Solution axiom inventory](verification/theorem-1-2-v55-solution-axioms-v1.json)
identifies exactly `propext`, `Quot.sound`, and `Classical.choice` in the
complete stream. Its scope is the exported axiom declarations.
The [first comparison of that pair](verification/theorem-1-2-v55-comparison-attempt-v1.json)
reported an allocation failure against the 24 GiB Windows job limit.
The [bounded follow-up](verification/theorem-1-2-v55-definition-closure-v1.json)
matched the exact exported wrapper type and level parameters. Lean's Lake
comparison checked both configured definitions and the full dependency closure
of those definitions and the theorem type against the unchanged Solution
prefix. The Windows job recorded a peak commitment of 1,398.5 MiB. That stage established the exact pair comparison and its resource usage.

Independent replay of the original sliced assembly detected stale transport
object terms. The [first restoration](verification/theorem-1-2-v55-repaired-exports-v1.json)
regenerated four definition values from unchanged pinned source. The
[complete restoration](verification/theorem-1-2-v55-repaired-exports-v2.json)
also regenerated two theorem proof bodies without changing their signatures.
Both changed proof closures passed Lean and Lean4Lean with the three permitted
axioms. The [portable reproduction](verification/theorem-1-2-v55-portable-repair-reproduction-v2.json)
reconstructed the complete corrected Solution byte for byte from the original
export, and the [new axiom inventory](verification/theorem-1-2-v55-repaired-solution-axioms-v2.json)
and [definition/type comparison](verification/theorem-1-2-v55-repaired-definition-closure-v2.json)
bind this corrected pair. The [partitioned independent Leck replay](verification/theorem-1-2-v55-leck-partitioned-replay-v1.json)
uses [v0.5.0](https://github.com/Goldbach-Proofs/leck/releases/tag/v0.5.0)
and [v0.5.6](https://github.com/Goldbach-Proofs/leck/releases/tag/v0.5.6)
on the same exact ordered Solution.

The initial Leck run parsed the complete repaired Solution and rejected a
forward reference caused by the six repaired declaration records being appended
after their users. The [ordering receipt](verification/theorem-1-2-v55-leck-ordering-v1.json)
records a byte-preserving permutation of the exact full repaired export:
all primitive records retain their relative order, and the six repaired
declarations occupy their original declaration positions. The
[portable ordering reproduction](verification/theorem-1-2-v55-leck-ordering-reproduction-v1.json)
returned the same ordered export SHA-256. The configured definition and
theorem-type comparisons and the permitted-axiom inventory remain bound to
that same set of proof records.

The partitioned replay covers all 2,787,559 declaration groups of this
ordered export. The pinned v0.5.0 scheduler processes every claimed range
sequentially and advances to the next group only after successful
verification. The complete prefix trace establishes 2,761,516 successful
groups by this rule. The complementary roster of 26,043 groups includes
the last traced group of every claimed range, so no start marker alone is
counted as acceptance. The v0.5.6 selected-group build checks those exact
IDs in the full decoded environment with explicit completion markers.
Its [scheduler-only patch](../scripts/leck-selected-scheduler-v1.patch)
leaves the kernel implementation and proof records unchanged.
The [control evidence](verification/theorem-1-2-leck-selected-controls-v1.json)
includes rejected invalid proofs and invalid group selections, plus two
disjoint replays of a previously accepted 22,889-group reference export.

The [complete proof data](https://github.com/Vasya317/h1053-lean/releases/tag/proof-exports-uniform-v1)
includes both raw traces in compressed form. The independent evidence
verifier checks their disjoint union against the exact roster, terminal
acceptance, input digests, pinned source and build receipts. The
[reproduction guide](REPRODUCE.md#verify-the-partitioned-independent-leck-replay)
provides the command and source build procedure.

The verification design assigns the sandboxed Comparator and the six
native kernel modes to fourteen comparison targets. Theorem 1.2 uses the
exact statement, definition and permitted-axiom comparisons together with
its independent full-export Leck replay. The
[verification matrix](VERIFICATION.md) links each route to its evidence.

The [stock-prefix provenance receipt](verification/theorem-1-2-leck-stock-prefix-provenance-v1.json) records the original command, checker and scheduler identities, ordered input, postcheck, exact prefix and unaccepted whole-export termination. The completed groups provide the retained first part of the partitioned acceptance.

These routes run separately from the ordinary smoke workflow. The
[hosted compact batch](https://github.com/Vasya317/h1053-lean/actions/runs/50168318254/job/154709354098)
and the [Theorem 9.10 pilot](https://github.com/Vasya317/h1053-lean/actions/runs/50158018252/job/154673060289)
supply the new sandboxed verdicts listed in the [evidence matrix](VERIFICATION.md).
