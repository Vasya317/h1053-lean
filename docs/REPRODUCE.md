# Restore and verify the full H1053 release

The source of record is the [Zenodo version DOI](https://doi.org/10.5281/zenodo.25042269).
This repository pins the six part sizes and SHA-256 values, the complete
archive hash, and the exact Lean archive hash in [release.json](../release.json).
No part of the 1.21 GB archive is stored in Git.

## A. Download and verify bytes

```sh
python scripts/restore.py .restore/h1053 --verify-only
```

This command was tested against the public Zenodo record with no existing
parts in the destination: all six downloads and the reassembled archive
matched the pinned hashes. The reconstructed archive was 1,214,309,540 bytes.
This tests the transport and byte identity, not the proof.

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

## C. Import Theorem 1.2 or replay the 41 numbered-result proof roots

```sh
python scripts/restore.py .restore/h1053 --lean
python scripts/verify.py --full-project .restore/h1053/lean --bootstrap --by-roots
```

The first command extracts all Lean source files and Lake configuration; the
large graph remains in the exact source ZIP. The second builds the modules for
all 41 named declarations, with their transitive imports, and checks their
axioms. `--bootstrap` downloads pinned dependency caches, not H1053 proof
objects. Omit `--by-roots` to run the default library build. Omit
`--bootstrap` when the dependency cache is already installed. An interrupted
Lake build can be rerun and will reuse its completed outputs; never move
cached objects between different release revisions.

There are more than 174,000 Lean source files in the exact archive. Use a short
path on Windows, leave disk space for the archive, extracted files and build
outputs, and allow several hours or more depending on hardware. The compact
check is not evidence that the full clean rebuild succeeded.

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

The import above names the theorem used in the paper. It does not expose a
substitute theorem with the finite ranks left as extra assumptions.
