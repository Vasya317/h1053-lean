# How to check the proofs and certificates

Keep this guide, `SHA256SUMS`, and the files listed there in one directory.
Run the commands below from that directory. The inspection commands use
Python 3.11 or later; the arithmetic example uses the environment specified
in the certificate archive.

## 1. Check the files

```text
python -B -c "from pathlib import Path; from hashlib import file_digest; rows=[line.split() for line in Path('SHA256SUMS').read_text(encoding='ascii').splitlines()]; actual=lambda name: file_digest(Path(name).open('rb'),'sha256').hexdigest(); bad=[n for h,n in rows if actual(n)!=h.lower()]; print('SHA-256 mismatches: '+', '.join(bad) if bad else f'SHA-256 verified: {len(rows)} files'); raise SystemExit(bool(bad))"
```

This verifies the files against the accompanying checksum list. It does not
check any mathematical claim. A missing file or a mismatched digest stops
this check.

## 2. Find the proof in Lean

Open Theorem 1.2 on PDF page 2. In `numbered-results.json`, find the entry
with that label. It gives the PDF page, the TeX lines, and the Lean names and
locations. In `H1053-Lean-source.zip`, open
`PublicationFormalization/H1053/F06MixedB9ManuscriptCheckedV55.lean` at line 28
for `h1053MixedB9_manuscript`. Lemma 3.2 is a second example: it points to
`h1053MonomialPerfectPairing`, which does not use a matrix witness.

To look up the proof and type dependencies for both declarations and for the
worked rank certificate, without extracting the full graph, run:

```text
python -B inspect_lean_graph.py H1053-Lean-source.zip --archive-sha256 44A081AB521C28DE7FCD1DBCF77F4F3113D5D6EC923F2C3DE1DE546D4F803B1D PublicationFormalization.H1053.h1053MixedB9_manuscript PublicationFormalization.H1053.h1053MonomialPerfectPairing PublicationFormalization.H1053.B9U6P6S7.archiveRanks_after_first_nine PublicationFormalization.H1053.B9U6P6S7.layer_of_all_archive_ranks
```

`H1053-proof-dependencies.zip` contains the same `proof-dependencies.json` as
the Lean source archive. The lookup reads recorded dependencies; it does not
recompile a proof. `mathematical-scope.json` indexes the checked rank requests.

## 3. Reproduce the worked rank in Appendix A.1

In a new directory, extract `B9_CERTIFICATES.zip` and follow its `README.md`.
From the directory containing `verify_manifest.py`, run:

```text
python -B verify_manifest.py
python -B verify_f06_transcript.py b9u6 1
```

The second command rebuilds the example matrix and checks the exact rank
5531 over F_2. It uses `rank_certificates/b9u6_001.json`. This checks one
arithmetic certificate, not the general theorem. The archive's README gives
the reference dependency versions and the command to reproduce all ranks.

## 4. Trace all finite dependencies

Use the keys `(B0, u, a, p, s)` in `rank-bound-profile-index.json` to locate
the exact affine envelopes, rational transport inputs, and joint tests in
`B9_CERTIFICATES.zip`. Paths in this index are relative to the extracted
certificate archive. For a residual endpoint, `endpoint-witness-map.json`
gives the relevant rank direction, a witness, and the degree assignment.
The paired degrees list the larger degree first. A square case can have
two rows. `rank-protocol-index.json` gives the coefficient seed, size, rank,
matrix digest, and exact pivot transcript location for each witness.

## Optional: rebuild the Lean project

For a full independent Lean build, extract `H1053-Lean-source.zip` into a
fresh directory and follow `README-Lean.md`. Use the version in
`lean-toolchain` and the dependency revisions in `lake-manifest.json`.
The final command in that guide prints the transitive axiom dependencies of
the named proof roots. A full rebuild is separate from the checks above.
