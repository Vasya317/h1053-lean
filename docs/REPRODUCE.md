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

To check the supplied [mixed-base example](../examples/consumer/ImportMixedH1053.lean)
after building the target, run from this repository's root:

```sh
cd .restore/h1053/lean
lake env lean ../../../examples/consumer/ImportMixedH1053.lean
```

The example imports and uses the exact theorem. It was checked with retained
Lean objects of the published proof; that check is not a new cold build.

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
