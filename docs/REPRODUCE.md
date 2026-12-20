# Restore and verify the full H1053 release

The source of record is the [Zenodo version DOI](https://doi.org/10.5281/zenodo.25042269).
This repository pins the six part sizes and SHA-256 values, the complete
archive hash, and the exact Lean archive hash in [release.json](../release.json).
No part of the 1.21 GB archive is stored in Git. For the paper alone,
[open the PDF directly](https://zenodo.org/records/25042269/files/manuscript.pdf).

## A. Download and verify bytes

```sh
python scripts/restore.py .restore/h1053 --verify-only
```

This command was tested against the public Zenodo record with no existing
parts in the destination: all six downloads and the reassembled archive
matched the pinned hashes. The reconstructed archive was 1,214,309,540 bytes.
This tests the transport and byte identity, not the proof.

A fresh download keeps the six parts and the reconstructed ZIP together:
2,428,619,080 bytes (about 2.43 GB) on disk **before extraction**. The
extracted sources, Mathlib cache and build outputs need additional space.

Files already downloaded and verified are reused. The tool does not overwrite
an existing mismatched file. To reuse parts downloaded separately, add
`--from-parts /path/to/parts`. Two downloads run at a time by default;
`--jobs 1` is useful on an unstable connection.

## B. Inspect the PDF, certificates, and graph

```sh
python scripts/restore.py .restore/h1053
```

The `published` directory contains the exact archive contents, including
the paper, rank data, axiom records, and original reproduction instructions.
Follow the [original walkthrough](archive-guide.md) for a worked rank
certificate and graph lookups. A hash check or graph lookup does not invoke
the Lean kernel.

## C. Import only Theorem 1.2

Extract the exact Lake project once, then build only the module of the
requested result and its imports:

```sh
python scripts/restore.py .restore/h1053 --lean
python scripts/verify.py --full-project .restore/h1053/lean --bootstrap --result "Theorem 1.2"
```

The target is the exact mixed-base result, not a smaller substitute with
rank assumptions. It still imports the finite witness dependencies and can
take substantial time from a cold start. `--bootstrap` downloads pinned
third-party cache objects, not H1053 proof objects. If the **build** stops,
rerun the second command (without `--bootstrap` once the cache is ready).
Lake reuses completed outputs, and the restore command deliberately will
not overwrite the already extracted `lean` directory.

To consume the full package from another local project, replace the Git
dependency with a path to the restored Lean project:

```toml
[[require]]
name = "publication_formalization"
path = "../.restore/h1053/lean"
```

Adjust the path relative to the consuming `lakefile.toml`. In Lean:

```lean
module

import PublicationFormalization.H1053.F06MixedB9ManuscriptCheckedV55

#check PublicationFormalization.H1053.h1053MixedB9_manuscript
```

The [mixed-base example](../examples/consumer/ImportMixedB9Example.lean)
applies the exact theorem over the rationals. It fixes a base with seven
quadrics and six cubics and supplies seventeen offsets from Appendix A.1.
After building the target, run the following command.

```sh
cd .restore/h1053/lean
lake env lean -j 1 --trust=0 -DwarningAsError=true ../../../examples/consumer/ImportMixedB9Example.lean
```

The [application receipt](verification/theorem-1-2-reader-application-v1.json)
pins the source, the verified retained object closure and the axiom report.

## D. Replay every archived proof root

After the one-time extraction, run:

```sh
python scripts/verify.py --full-project .restore/h1053/lean --bootstrap --by-roots
```

This builds the modules for all 41 named declarations with their transitive
imports and checks their axioms. Omit `--by-roots` to run the default library
build. The archive has more than 174,000 Lean source files: use a short path
on Windows and leave room for the archive, extracted files and caches. A
fresh full cold build is not established by the compact check or by comparing
the archived hashes.

The [historical boundary source receipt](verification/historical-boundary-source-replay-v1.json)
records the exact single-module compiler invocation for `F05B5BoundaryCoverReplay`
after building its ten project imports. Its 24.62 GiB peak was measured as
private bytes for the Lean process. The [compact rebuild attempt](verification/compact-boundary-synchronous-v1.json)
records Windows job commit and the separate outcome under a 24 GiB ceiling.
The [allocator control](verification/compact-boundary-allocator-v1.json)
records the same source, an alternative allocator configuration, and its
allocation failure under the configured 24 GiB limit.
The [compact continuation receipt](verification/compact-retained-boundary-v1.json)
records the commands and source and object hashes for the 41 dependent builds.
It combines those results with the 167 independent source builds and one
hash-verified retained boundary object. After restoring that compact library,
repeat the eight axiom reports with the same pinned toolchain:

```sh
lake env lean -j 1 --trust=0 -DwarningAsError=true docs/verification/probes/CompactProofRoots.lean
```

The [recorded probe output](verification/logs/compact-retained-root-check-v1.log)
lists each root and the axioms it uses.

The [fresh compact build receipt](verification/compact-fresh-source-build-v1.json)
records the full 209-source replay. Build the 167 independent sources, compile
`F05B5BoundaryCoverReplay` from its pinned source with the same project
imports, and compile the 41 dependent sources in the order shown in the
[build transcript](verification/logs/compact-fresh-source-build-v1.log).
Then rebuild the umbrella and run the same eight axiom reports against the
resulting library. The [fresh probe output](verification/logs/compact-fresh-root-check-v1.log)
records that final check.

With the same prepared compact workspace and retained boundary object, run the
[split boundary replay](verification/compact-boundary-split-v1.json):

```sh
python scripts/replay_compact_boundary.py PATH_TO_COMPACT_WORKSPACE .restore/compact-boundary-split
```

The script generates a separate Lean source from the exact published input,
checks the 18 rows one at a time in the kernel, and compares the resulting
public types and boundary count definition with the retained object. The
published source and the compact library stay in place. The command records
the derived object hashes and axiom reports.

## E. Apply the compact results from a public Git checkout

The exact public [Git revision](https://github.com/Vasya317/h1053-lean/commit/142002c282cc26f460b5db5f8897c3dedb7d8bca)
contains the compact applications of Theorems 1.1, 6.3, and 9.2,
Example 1.3, and Corollary 6.7. To check them in an independent Lake
project with existing proof objects, run:

```sh
python -B scripts/check_cached_git_consumer.py .restore/h1053-git-applications \
  --revision 142002c282cc26f460b5db5f8897c3dedb7d8bca
```

By default the command uses the current checkout as the retained build
workspace. Set `--retained-workspace` to a matching checkout with a built
compact library and pinned third-party packages when needed. The script
gets the library through its public Git URL, verifies its revision and
source inventory, validates the third-party commits, and copies the
retained H1053 objects. Lake then checks the five applications using
these objects in the independent project.

The [Git consumer receipts](verification/git-reader-applications-v1.json)
and [repeat at `9ec9210`](verification/git-reader-applications-v2.json)
record the tested revisions, dependency pins, and five consumer examples.
Both use retained proof objects. The
[main README](../README.md#use-in-another-lean-project) also gives the
fresh-build route.

From the companion checkout with the compact library already built, check
the pairing shared by Example 1.3 and Lemma 3.2.

```sh
lake env lean -j 1 --trust=0 -DwarningAsError=true examples/consumer/ImportSquarefreePairing.lean
```

From the restored Lean project, check the reader examples for Lemma 6.1 and
Theorems 9.4 through 9.9. Use the absolute path to the companion checkout
in place of `<companion>`.

```sh
lake env lean -j 1 --trust=0 -DwarningAsError=true "<companion>/examples/consumer/ImportSquarefreeLefschetz.lean"
lake env lean -j 1 --trust=0 -DwarningAsError=true "<companion>/examples/consumer/ImportFixedAvoidance.lean"
lake env lean -j 1 --trust=0 -DwarningAsError=true "<companion>/examples/consumer/ImportOneRelationWitness.lean"
lake env lean -j 1 --trust=0 -DwarningAsError=true "<companion>/examples/consumer/ImportEarlyRelationWitness.lean"
lake env lean -j 1 --trust=0 -DwarningAsError=true "<companion>/examples/consumer/ImportTwoStepProfile.lean"
lake env lean -j 1 --trust=0 -DwarningAsError=true "<companion>/examples/consumer/ImportThreeStepProfile.lean"
lake env lean -j 1 --trust=0 -DwarningAsError=true "<companion>/examples/consumer/ImportRegularWindowProfile.lean"
```

Run the additional archive applications with the same command from the
restored project. Substitute the corresponding filename for `<example>`.

```sh
lake env lean -j 1 --trust=0 -DwarningAsError=true "<companion>/examples/consumer/<example>"
```

| Result | Example | Checked consequence |
| --- | --- | --- |
| Lemma 3.1 | `ImportGradedConsequences.lean` | [Homogeneous-layer saturation and vanishing above the cutoff](verification/graded-consequences-application-v1.json) |
| Proposition 4.1 | `ImportRankReduction.lean` | [Rank one in degree four from the chart bound over the algebraic closure](verification/rank-reduction-single-quartic-application-v1.json) |
| Lemma 5.1 | `ImportSubsetAverage.lean` | [A centered singleton average with squared-norm contraction by one fifth](verification/subset-average-application-v1.json) |
| Proposition 6.2 | `ImportLinearBlocks.lean` | [Rank five at equality in the socle bound](verification/linear-blocks-rank-five-application-v1.json) |
| Lemma 6.4 | `ImportCoordinateTorsion.lean` | [Positive degree-one torsion for a square-zero coordinate](verification/square-zero-coordinate-torsion-application-v1.json) |
| Lemma 6.5 | `ImportCoordinateShortening.lean` | [Normalized rank comparison for multiplication by a variable](verification/coordinate-shortening-application-v1.json) |
| Proposition 6.6 | `ImportCoordinateTail.lean` | [Rank twelve on the twelve-variable squarefree quotient](verification/coordinate-tail-rank-twelve-application-v1.json) |
| Proposition 7.1 | `ImportAllCubicShadow.lean` | [Source fraction at most three sevenths when the shadow fraction is three fifths](verification/all-cubic-shadow-application-v1.json) |
| Proposition 7.2 | `ImportCappedHybrid.lean` | [The exact rank-zero chart is empty under the full-fiber hypotheses](verification/capped-hybrid-rank-zero-application-v1.json) |
| Lemma 8.1 | `ImportCokernelBudget.lean` | [Coordinatewise relation-space membership and vanishing at zero budget](verification/cokernel-budget-application-v1.json) |
| Proposition 8.2 | `ImportJointCokernel.lean` | [Joint multiplication maps vanish at quotient product rank zero](verification/joint-cokernel-zero-application-v1.json) |
| Corollary 8.3 | `ImportMixedMinimum.lean` | [Attained minimum rank two for a mixed quadratic/cubic box](verification/mixed-minimum-rank-two-application-v1.json) |
| Corollary 8.3 | `ImportKernelProducts.lean` | [Two criteria for vanishing kernel products](verification/kernel-products-zero-budget-application-v1.json) |
| Corollary 8.4 | `ImportVectorIdeal.lean` | [Proper vector ideals when the invariant source equals the kernel](verification/vector-ideal-proper-application-v1.json) |
| Lemma 9.1 | `ImportLowProductWindow.lean` | [A cubic kills degree four on a base with surviving low products](verification/low-product-window-application-v1.json) |
| Lemma 9.1 | `ImportLowProductDescent.lean` | [Nonzero rational linear products descended from a scalar extension](verification/low-product-descent-application-v1.json) |
| Corollary 9.3 | `ImportEmptyFreeWindow.lean` | [A one-dimensional cubic layer and a zero quartic layer for an empty extra list](verification/empty-free-window-application-v1.json) |


## Check the statement text in both editions

Extract the original and editorial TeX files from the archives at
[v0.1.0](https://doi.org/10.5281/zenodo.25042269) and
[v0.1.1](https://doi.org/10.5281/zenodo.25277287). Run this command from the
companion repository, using the paths to those two TeX files.

```sh
python -B scripts/check_manuscript_statements.py v0.1.0/manuscript.tex v0.1.1/manuscript.tex
```

The [statement text receipt](verification/manuscript-statement-text-v1.json)
binds both SHA-256 values, compares all 32 numbered statement environments,
and verifies the exact source line and SHA-256 for each of the 41 mapped Lean
declarations. The [mathematical notes](RESULT-NOTES.md) describe their scope.

## Check the native proof exports

Use the target's Challenge and Solution build commands in
[the assurance guide](ASSURANCE.md), then export both from that workspace.
These commands use the built Theorem 9.2 targets.

```sh
mkdir -p exports/theorem-9-2
python -B scripts/comparator_export.py challenge exports/theorem-9-2/challenge.ndjson --config comparator/theorem-9-2.json
python -B scripts/comparator_export.py solution exports/theorem-9-2/solution.ndjson --config comparator/theorem-9-2.json
python -B scripts/check_native_exports.py docs/verification/theorem-9-2-native-proof-replay-v1.json exports/theorem-9-2
```

The last command checks the recorded sizes and hashes. Add `--windows-bin`
with the directory of the pinned executables to repeat the native comparison
and six checker calls on those exact bytes. The recorded Windows hashes also
identify the checker executables. Use the distinct Linux Comparator route
in the assurance guide for a sandboxed run.

After verifying the export hashes, repeat the native definition dependency
check on the same pair. On Windows, replace `<lean-bin>` with the pinned
Lean 4.36.0 `bin` directory. Run both commands from the companion checkout.

```sh
"<lean-bin>/lean.exe" -j 1 --trust=0 -DwarningAsError=true --load-dynlib "<lean-bin>/libLake_shared.dll" --run scripts/compare-export-definition-closure.lean --self-test
"<lean-bin>/lean.exe" -j 1 --trust=0 -DwarningAsError=true --load-dynlib "<lean-bin>/libLake_shared.dll" --run scripts/compare-export-definition-closure.lean exports/theorem-9-2/challenge.ndjson exports/theorem-9-2/solution.ndjson comparator/theorem-9-2.json
```

The [definition-dependency receipt](verification/definition-dependency-comparison-v1.json)
records the two binary hashes, the configurations and the exact pairs. Its
negative control keeps the exposed definition unchanged and alters a supporting
definition. The dependency check rejects that change.

On Linux with the pinned Lean toolchain and `bubblewrap`, run the sandboxed
Comparator on the already exported Theorem 9.2 pair:

```sh
python -B scripts/replay_comparator.py exports/theorem-9-2 \
  --native-receipt docs/verification/theorem-9-2-native-proof-replay-v1.json
```

The command verifies the recorded export sizes, hashes, configuration and
Lean commit before invoking Comparator with `--paranoid`. It then checks
the exact theorem types, the configured definition bodies and their
dependency closures in a separate Lean process. Use `--verify-only` to
check the file and repository pins on any platform. The export directory may be replaced by a `.tar.gz`
containing only `challenge.ndjson` and `solution.ndjson` at its root. The
replay checks both archive members against the same receipt. With
`--verify-only`, it hashes the archive members in one pass without writing
temporary export files. A Comparator run extracts them into an isolated
temporary directory. Use the same command with the corresponding receipt
and export pair for another recorded target.

The [exact twelve-bundle roster](verification/proof-export-bundle-roster-v1.json)
lists the archive names, SHA-256 digests, byte sizes and matching native
receipts for thirteen target declarations. Place the twelve archives
together with the identical roster, named `BUNDLES.json`. Run the pinned
Lean toolchain and `bubblewrap` on Linux:

```sh
python -B scripts/replay_comparator_batch.py BUNDLES.json comparator-runs \
  --roster-sha256 b7aaf0242d1ebb6e45e50f76e98ce3590b5965e698ecdc279a2fa8f48d4754c1 \
  --reuse-native-kernels
```

The runner verifies the roster, archives and receipts. Each attempt keeps
its own log and status. Sandbox acceptance requires both Comparator and the
exact definition-closure check. Rerunning with the same output directory
rechecks the inputs and reuses accepted attempts. Use `--verify-only` with a
separate output directory for archive and proof-byte checks. Theorem 1.2
uses the distinct corrected V55 reconstruction and independent replay commands
described below. Its original transfer archive is an input to that reconstruction.
The roster is the frozen transfer input; its pending marker does not describe
the current replay outcomes. The [verification matrix](VERIFICATION.md)
records the accepted verdicts.

The `--reuse-native-kernels` option uses Lean default in Linux for each pair
whose exact Challenge and Solution already have six accepted native
checks in the evidence matrix. This still performs the sandboxed Lean
proof check, theorem type comparison, and exact definition-closure
check. Use a fresh output directory when changing the kernel mode.

Keep the Linux run's `input.json` and each `attempt-*.json` with its matching
`attempt-*.log`. Place the intact run directories in
`docs/verification/sandboxed-comparator/` when recording those verdicts in
the evidence matrix. The matrix generator checks the recorded command and
runtime, target declarations, exact export pair, and transcript before
adding a sandboxed Comparator verdict. Archive-byte checks belong in the
separate byte-check output directory.

### Reconstruct the complete Theorem 1.2 proof export

The [original V55 export receipt](verification/theorem-1-2-v55-exports-v1.json)
identifies the assembled Theorem 1.2 archive. Subsequent isolated builds
from the pinned, unchanged source regenerated four transport definition
values and two theorem proof bodies. The
[first repair receipt](verification/theorem-1-2-v55-repaired-exports-v1.json)
and [complete repair receipt](verification/theorem-1-2-v55-repaired-exports-v2.json)
record the exact replacement rows, object hashes, and the independent checks
of the two changed proof closures. The
[portable reproduction receipt](verification/theorem-1-2-v55-portable-repair-reproduction-v2.json)
records independent reconstruction of the complete corrected Solution
directly from the original archive member.

Choose a disk-backed temporary directory with space for both the original and
restored members (about 36.7 GiB combined, plus filesystem overhead). The
ordering step requires space for a further 19,649,257,335-byte output,
temporary declaration data and filesystem overhead. Use a filesystem
supporting hard links. Budget separately for compressed transfer files;
the joined archive occupies another 4,596,169,621 bytes.

If using the nine numbered transfer parts, put all nine files in a directory
named `parts`. Copy the
[exact parts manifest](verification/parts/proof-export-parts-v1.json)
there and reconstruct the original archive with the pinned join script.

```sh
cp docs/verification/parts/proof-export-parts-v1.json parts/
python -B scripts/proof_bundle_parts.py join parts/proof-export-parts-v1.json \
  h1053-theorem-1-2-proof-exports.tar.gz \
  --manifest-sha256 da246e5acc7b482386eb23077ab1bdeb44934d86143cf67cc2032fd78b4be4e7
```

The join verifies each part and the original archive SHA-256. With the
original archive available, reconstruct the complete repaired pair as follows.

```sh
sha256sum --check <<'EOF'
fb6386d85aefee29391bad00be39e4fe8ac876b50a29c8fdc782c7ee4be1aa4a  h1053-theorem-1-2-proof-exports.tar.gz
EOF
mkdir ORIGINAL EXPORTS
tar -xzf h1053-theorem-1-2-proof-exports.tar.gz -C ORIGINAL
python -B scripts/repair_v55_solution_v2.py ORIGINAL/solution.ndjson \
  docs/verification/theorem-1-2-v55-repaired-exports-v1.json \
  docs/verification/theorem-1-2-v55-repaired-exports-v2.json EXPORTS/solution.ndjson
cp ORIGINAL/challenge.ndjson EXPORTS/challenge.ndjson
```

The reconstruction checks the complete original, intermediate, and corrected
Solution SHA-256 digests and applies exactly six replacement declaration rows.
The Challenge remains byte-identical.

For the independent Leck replay, restore the original declaration order using
the exact pinned ordering receipt:

```sh
mkdir ORDERED
python -B scripts/order_v55_solution_for_leck.py ORIGINAL/solution.ndjson \
  docs/verification/theorem-1-2-v55-repaired-exports-v1.json \
  docs/verification/theorem-1-2-v55-repaired-exports-v2.json \
  docs/verification/theorem-1-2-v55-leck-ordering-v1.json ORDERED/solution.ndjson
sha256sum ORDERED/solution.ndjson
```

The resulting SHA-256 is
`461a00c445d50684a9a8ba7e2a0057bb8e9497468a39ba84c56b5c87c1452287`.
The permutation preserves every proof record and primitive index from the
repaired Solution. For a single whole-export replay, download the official
executable for your platform from the
[Leck v0.5.6 release](https://github.com/Goldbach-Proofs/leck/releases/tag/v0.5.6)
and verify its release checksum. The complete kernel replay can use several
workers. For example, on Linux:

```sh
LECK_KERNEL_TRACE=1 leck-kernel --jobs 8 --stats ORDERED/solution.ndjson > leck.log 2>&1
```

On Windows PowerShell, use the matching `leck-kernel.exe` and set
`$env:LECK_KERNEL_TRACE = "1"` before running the equivalent command.
An accepted replay requires exit code zero and the terminal count of
2,787,559 groups. Trace lines record the start of each group. The resulting
log supplies the independent kernel verdict, alongside the separately
verified definition, type and axiom comparisons.

### Verify the partitioned independent Leck replay

The companion's [accepted proof-group partition](verification/theorem-1-2-v55-leck-partitioned-replay-v1.json)
records 2,761,516 successful groups in the exact original v0.5.0 trace prefix
and the 26,043 complementary groups checked with Leck v0.5.6. Both passes
use the SHA-256-pinned full ordered Solution. The
[selection roster](verification/theorem-1-2-leck-selection-v1.json) retains
all original group indices and the rule used to derive the exact complement.
A later start in a sequential v0.5.0 claimed range proves successful return
from its preceding group; the last traced group of each range is selected
for replay. The new checker emits a completion marker after every selected
kernel check, and its patch changes scheduling and reporting only.

Download the two compressed traces and the control archive from the
[proof-data release](https://github.com/Vasya317/h1053-lean/releases/tag/proof-exports-uniform-v1).
From the companion checkout, run:

```sh
python -B scripts/check_v55_leck_receipt.py \
  docs/verification/theorem-1-2-v55-leck-partitioned-replay-v1.json \
  docs/verification/theorem-1-2-v55-repaired-exports-v2.json \
  --original-trace h1053-theorem-1-2-leck-original-prefix-v1.log.gz \
  --selected-trace h1053-theorem-1-2-leck-selected-trace-v1.log.gz \
  --controls h1053-theorem-1-2-leck-selected-controls-v1.tar.gz
```

The verifier reconstructs the original successful group set from the raw
prefix, checks that the roster is its exact complement, and checks every
start and successful completion in the selected trace. The union must
contain all 2,787,559 accepted groups exactly once. The raw traces overlap
at the conservative boundary starts. The command also verifies the control
archive size and SHA-256. Receipt-only and prefix-only checks report their
limited scope explicitly; only the full union check emits PASS_UNION.

For a new selected-group replay, obtain the source archive contained in
the official [Leck v0.5.6 release](https://github.com/Goldbach-Proofs/leck/releases/tag/v0.5.6).
The [build receipt](verification/theorem-1-2-leck-selected-build-v1.json)
pins the archive, Rust 1.99.0, compiler configuration and reference executable.
From the unpacked source tree, with `COMPANION` set to the absolute path
of this repository, normalize the two patch input files to LF and apply
the exact scheduling patch:

```sh
python -c 'from pathlib import Path; files=[Path("kernel/src/check.rs"),Path("kernel/src/main.rs")]; [p.write_bytes(p.read_bytes().replace(b"\r\n",b"\n")) for p in files]'
git apply "$COMPANION/scripts/leck-selected-scheduler-v1.patch"
cargo build --offline --locked --release -p leck-kernel --features malachite --bin leck-kernel
```

Using the full ordered export and the resulting checker, run:

```sh
LECK_KERNEL_TRACE=1 LECK_KERNEL_STATS=1 LECK_KERNEL_BIGINT_MIB=12288 \
  target/release/leck-kernel --jobs 8 --stats \
  --groups-file "$COMPANION/docs/verification/theorem-1-2-leck-selected-groups-v1.txt" \
  /absolute/path/to/ORDERED/solution.ndjson > selected-replay.log 2>&1
```

Require exit code zero, then validate every selected start and completion,
the exact roster and the terminal count:

```sh
python -B "$COMPANION/scripts/check_leck_partitioned_trace.py" \
  "$COMPANION/docs/verification/theorem-1-2-leck-selection-v1.json" \
  /absolute/path/to/h1053-theorem-1-2-leck-original-prefix-v1.log.gz \
  "$COMPANION/docs/verification/theorem-1-2-leck-selected-groups-v1.txt" \
  --fresh-trace selected-replay.log
```

This checks the new trace structure against the original roster. A fresh
run must separately retain the checker and ordered-input hashes, exit code,
and control results.
On Windows, use the corresponding executable and environment variables
in PowerShell. The exact reference Windows build uses the GNU toolchain,
LLVM-MinGW and the release-profile flags recorded in the build receipt.
The [source audit](verification/theorem-1-2-leck-selected-source-audit-v1.json)
pins the two changed scheduling and CLI files and the unmodified source
members; the control archive supplies all six control receipts and logs.

For readers who want to run the stock Linux judge as an additional
reproduction route, the original reconstructed pair is suitable as input.
Use the pinned Lean 4.36.0 toolchain as a regular user with
`bubblewrap` on `PATH`.

```sh
(
  set -e
  sha256sum --check <<'EOF'
6cb88d9925dde70cc6c67dc133c97aa02bd4e1b50f16acb7ef31eea85dbe439c  EXPORTS/challenge.ndjson
220732792d556fa85b18a13de8bfc02eebb0a384c328244872119b76cd93d5b1  EXPORTS/solution.ndjson
9dc5003de4cfd6c79a23c491bebe2bf2b204adeb1aa42c036b976baf2a52c7b9  comparator/archived/mixed-b9.json
EOF
  lake comparator --config comparator/archived/mixed-b9.json \
    --challenge-from-export EXPORTS/challenge.ndjson \
    --solution-from-export EXPORTS/solution.ndjson
)
```

With both export arguments, Lake uses those files directly. The default
judge compares types, configured definitions and axioms, then runs the full
stock Lean Checker under `bubblewrap`. The dedicated definition-dependency
check and the other kernel replays are separate steps. Add `--paranoid` to
the judge to include all bundled checkers in the Linux run. The companion
records the independent Leck route for Theorem 1.2 and the sandboxed
Comparator and six-mode routes for the fourteen other targets. The
standalone modes below are also available for reader reproduction.

The [stock-kernel monitor preflight](verification/theorem-1-2-v55-stock-monitor-preflight-v1.json)
pins the original checker, shared library, and Linux tracefs probe offsets.
The [monitor control transcript](verification/logs/theorem-1-2-v55-stock-monitor-smoke-v1.log)
records exactly 2,400 completed additions on a valid synthetic export and
rejection of a deliberately invalid proof. The
[observer script](../scripts/monitor-stock-lean-linux.sh) is specific to the
disposable Linux guest layout used in that preflight. It counts calls and
returns from the original compiled Lean Replay and kernel functions, using
the expected 2,787,556 additions from the full export inventory. Individual
declaration costs can differ substantially. Comparator exit and acceptance
markers remain the proof verdict.

For the [repaired Solution axiom inventory](verification/theorem-1-2-v55-repaired-solution-axioms-v2.json),
run the following on the restored Solution. The script rehashes the complete
stream and prints each exported axiom declaration and its byte offset.

```sh
python -B scripts/check_v55_repaired_axioms.py EXPORTS/solution.ndjson docs/verification/theorem-1-2-v55-repaired-exports-v2.json
```

The [complete Challenge boundary receipt](verification/theorem-1-2-v55-challenge-boundary-v1.json)
records 8,165 declaration records and the exact location of its intentional
statement placeholder. The scan follows every exported expression that
references `sorryAx` or the target theorem and finds those references confined
to the Challenge target's proof value. The complete Solution has the three
permitted axioms listed above. Its proof evidence is recorded separately.

```sh
python -B scripts/check_v55_challenge_boundary.py EXPORTS/challenge.ndjson docs/verification/theorem-1-2-v55-repaired-exports-v2.json
```

The [repaired V55 comparison](verification/theorem-1-2-v55-repaired-definition-closure-v2.json)
uses the restored Challenge and Solution. First match the theorem wrapper
type and level parameters, then extract the exact Solution prefix and check
the transitive definition and theorem-type dependencies in Lean 4.36.0.
Set `CHECKER_BIN` to the pinned Windows toolchain's `bin` directory.

```powershell
python -B scripts/compare_v55_wrapper_type.py docs/verification/theorem-1-2-v55-repaired-exports-v2.json EXPORTS
python -B scripts/extract_v55_definition_prefix.py EXPORTS/solution.ndjson docs/verification/theorem-1-2-v55-repaired-definition-closure-v2.json EXPORTS/solution-prefix.ndjson
& "$env:CHECKER_BIN/lean.exe" -j 1 --trust=0 -DwarningAsError=true --load-dynlib "$env:CHECKER_BIN/libLake_shared.dll" --run scripts/compare-v55-definition-prefix.lean EXPORTS/challenge.ndjson EXPORTS/solution-prefix.ndjson comparator/archived/mixed-b9.json
```

The prefix command verifies the complete Solution SHA-256. The Lean command
compares the two configured definitions and the dependencies of the theorem
type without loading the complete Solution into memory. The
[complete declaration inventory](verification/theorem-1-2-v55-full-native-inventory-v1.json)
independently counts all 2,787,559 declaration records and the checker-specific
expected terminal counts.

```sh
python -B scripts/count_v55_repaired_export.py EXPORTS/solution.ndjson docs/verification/theorem-1-2-v55-repaired-exports-v2.json
```

This count and the axiom inventory check the exact stream. Run the full
sandboxed Comparator and kernel replays separately.

For standalone Windows kernel replays of the reconstructed Solution, use
the Lean 4.36.0 binaries identified by the
[native runtime receipt](verification/theorem-6-3-native-proof-replay-v1.json)
and the Lean 4.37.0-rc1 binaries identified by the
[independent checker receipt](verification/two-late-newer-kernels-v1.json)
and [NanoDa stack pin](verification/theorem-1-2-nanoda-stack-pin-v1.json).
Match executable and runtime library hashes before replay. Run these
commands after checking the two export digests above. Save each output
and exit status separately. The complete proof requires substantial RAM;
schedule the large environments according to the available memory.

The [Lean 4.36.0 build definition](https://github.com/leanprover/lean4/blob/v4.36.0/src/CMakeLists.txt)
pins the bundled Lean4Lean source. Its [single-file import entry point](https://github.com/Kha/lean4lean/blob/lean4-bundle-4.35/Main.lean)
constructs one environment and invokes the [dependency-ordered replay](https://github.com/Kha/lean4lean/blob/lean4-bundle-4.35/Lean4Lean/Replay.lean).
The independent con checkers expose worker counts, and NanoDa has its own
thread configuration. Multiple-module Lean4Lean tasks are available through
its module replay entry point; the complete NDJSON replay uses the
single-file import entry point throughout this evidence set.

```sh
"<lean-4.36-bin>/leanchecker.exe" --from-export EXPORTS/solution.ndjson
"<lean-4.36-bin>/leanchecker-paranoid.exe" --from-export EXPORTS/solution.ndjson
"<lean-4.36-bin>/lean4lean.exe" --verbose --import EXPORTS/solution.ndjson
"<lean-4.37-rc1-bin>/con-ron.exe" --verified --jobs=8 --progress=10s EXPORTS/solution.ndjson
"<lean-4.37-rc1-bin>/con-leche.exe" --verified --jobs=8 --progress=10s EXPORTS/solution.ndjson
```

Use the worker count and allocator environment recorded by the terminal
receipt for an exact resource-profile replay. A memory-pressure retry can
use six or four workers. Where the con checker receipt records immediate
allocator purging, set these three process-local environment variables
before running its recorded command:

```sh
export MIMALLOC_PURGE_DELAY=0
export MIMALLOC_PURGE_DECOMMITS=1
export MIMALLOC_ARENA_EAGER_COMMIT=0
```

The checker stays in its pinned `--verified` mode. Its receipt includes
the observed allocator options and the transcript hash.

For NanoDa, create its configuration from the same complete Solution:

```sh
python -B - <<'PY'
import json
from pathlib import Path

config = {
    "use_stdin": False,
    "export_file_path": str(Path("EXPORTS/solution.ndjson").resolve()),
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "unpermitted_axiom_hard_error": True,
    "num_threads": 8,
    "stack_size_bytes": 134217728,
    "nat_extension": True,
    "string_extension": True,
    "print_success_message": True,
    "pp_to_stdout": True,
}
Path("EXPORTS/nanoda.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PY
"<lean-4.37-rc1-bin>/nanoda_bin.exe" EXPORTS/nanoda.json
```

The recorded inventory expects 2,787,556 additions from Lean4Lean,
2,787,559 declaration checks from each con checker and 2,789,555
declarations from NanoDa. The stock Lean modes report their terminal
kernel verdict. Every accepted replay must also preserve the exact input
hashes. The [verification matrix](VERIFICATION.md#evidence-theorem-12)
reports the retained accepted verdicts and separates expected inventory
counts from independently completed replay evidence. Public transcripts
use portable paths and UTF-8; their receipts retain the SHA-256 of the
original local transcript as well as that of the reader-visible copy.

### Supplemental two-late kernel replays

For the [supplemental Theorem 9.11 and Corollary 9.12 replay](verification/two-late-newer-kernels-v1.json),
verify each pair with its original receipt and use the exact con-leche and
con-ron binaries identified in the supplemental receipt. The exports are from
Lean 4.36.0. The supplemental checkers are from Lean 4.37.0-rc1.

```sh
python -B scripts/check_native_exports.py docs/verification/two-late-v2-native-proof-replay-v1.json exports/two-late-v2
python -B scripts/check_native_exports.py docs/verification/two-late-mixed-native-proof-replay-v1.json exports/two-late-mixed
con-leche --verified --jobs=1 exports/two-late-v2/solution.ndjson
con-ron --verified --jobs=1 exports/two-late-v2/solution.ndjson
con-leche --verified --jobs=1 exports/two-late-mixed/solution.ndjson
con-ron --verified --jobs=1 exports/two-late-mixed/solution.ndjson
```

Run the Linux sandboxed Comparator separately for the two late pairs with
its Lean kernel. The independent replays above supply the two supplemental
checks with the newer kernels.

```sh
python -B scripts/replay_comparator.py exports/two-late-v2 \
  --native-receipt docs/verification/two-late-v2-native-proof-replay-v1.json --kernel-mode lean
python -B scripts/replay_comparator.py exports/two-late-mixed \
  --native-receipt docs/verification/two-late-mixed-native-proof-replay-v1.json --kernel-mode lean
```

Both commands verify the exact recorded exports and use `bubblewrap` and
the pinned Lean distribution. Save the Comparator output alongside the
separate kernel replay logs.


## Replay the remaining numbered results

Run the [twenty arithmetic cases](verification/other-reader-results-v2.json)
with their recorded output.

```sh
python -B examples/check_other_results.py --expected docs/verification/other-reader-results-v2.json
```

The cases include the square completion in Proposition 4.1, the sharp
centered norm ratio in Lemma 5.1, the strict-product bound in Corollary 8.3,
and the conditional ranks in Corollary 9.12. The squarefree and
monomial-base multiplication matrices have integer entries. A maximal
minor detected modulo 101 remains nonzero over the rationals. For
Corollary 9.12 the first-group rank is an input to the calculation.

The [paired-base Lean example](../examples/consumer/ImportPairedTwoLate.lean)
applies Corollary 9.12 over the rationals. It checks degree 150 on two
21-variable bases under the full Hilbert agreement and fixed first-group rank
hypotheses. Run from `.restore/h1053/lean` after building the archived module:

```sh
lake env lean -j 1 --trust=0 -DwarningAsError=true ../../../examples/consumer/ImportPairedTwoLate.lean
```

The [application receipt](verification/corollary-9-12-reader-application-v1.json)
records the verification of the Lean example.


## Check the archived axiom report and retained Lean imports

Read the exact axiom rows for the 41 declarations from the reconstructed
release archive with this command.

```sh
python -B scripts/check_archived_evidence.py .restore/h1053/H1053-0.1.0.zip
```

Add `--theorem-1-1-exports export-directory` to check the exact files
`challenge.ndjson` and `solution.ndjson` against both Theorem 1.1 receipts.
The [historical evidence audit](verification/historical-evidence-v1.json)
records the result of those byte checks.

After building the archived project, check its existing imports one module
at a time using Lean 4.36.0 with `--trust=0`.

```sh
python -B scripts/check_retained_roots.py .restore/h1053/lean
```

Use `--result "Theorem 9.11"` to select one statement and all its mapped
Lean declarations. This command checks the reported axioms using retained
objects. The source build command above reconstructs those objects.
