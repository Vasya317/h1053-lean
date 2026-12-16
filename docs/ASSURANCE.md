# What the verification says

Use the [verification matrix](VERIFICATION.md) to find the evidence for
each numbered result and each of its Lean declarations.

1. **Artifact identity.** The original Zenodo bytes are pinned. The compact
   package copies source modules without rewriting the proofs.
2. **Lean kernel.** The compact check builds the library and reports the
   transitive axioms of its four named paper roots. The full route is a
   separate build for all 41 archived roots. The
   [clean compact-build receipt](verification/compact-clean-rebuild-v1.json)
   records the build of 184 H1053 modules, the external Lake consumer example,
   and four axiom checks. The fresh export of Theorem 1.1 is byte-identical to
   the export accepted by both independent kernels.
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
dependencies. A separate local check matched the strict hypothesis to the
published Lean type and rejected the type obtained by replacing `<` with
`≤`. Both logs and the exact source digests are recorded in the
[local type-check receipt](verification/corollary-6-7-local-check-v1.json).

To repeat the local type check after building the pinned dependencies:

```sh
lake build +VariableBoundChallenge:olean +VariableBoundSolution:olean
lake env lean scripts/check-variable-bound-type.lean
```

For a separate Comparator run in the Linux proof sandbox, use the
[Corollary 6.7 configuration](../comparator/corollary-6-7.json):

```sh
lake comparator --config comparator/corollary-6-7.json
```

The recorded result for this target is the local type check and source
build. Proof exports, a sandboxed Comparator verdict, and independent
kernel results are pending for Corollary 6.7.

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

This target has a recorded local type check and source build. Export hashes,
the sandboxed Comparator verdict, and independent kernel results are pending.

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

The recorded checks establish a local source build and type match.
Proof exports, the sandboxed Comparator verdict, and independent
kernel results are pending for this target.

## Targets from the restored archive

The [archive Comparator driver](../comparator/archived/README.md) provides
separate configurations for Theorems 1.2 and 9.11 and Corollary 9.12. The
[machine-readable receipt](verification/archived-comparator-local-v1.json)
records local negative controls for all three statements, and source checks
of both conditional-rank Solutions with retained objects. The mixed-base
Solution still needs a source check in an archive with its full finite proof
dependencies. These routes run separately from the ordinary smoke workflow.
