# H1053 interactive tools

From the repository root, start a local static server with Python:

```sh
python -B -m http.server 8000 --bind 127.0.0.1 --directory tools/explorer
```

Open [Theorem Explorer and Hilbert Series Playground](http://127.0.0.1:8000/)
or [Certificate Explorer](http://127.0.0.1:8000/certificates.html).
The tools use JavaScript in the browser. The server serves files and does
not run Lean or require package installation.

The [clickable proof graph](http://127.0.0.1:8000/proof-path.html) uses the
same server and links each node to its Lean source on GitHub.

- **Theorem Explorer** checks the inputs against all 12 theorem statements.
  Supply structural hypotheses only when they are established for the chosen
  base. Each result shows the exact conditions and links to its proof guide.
- **Hilbert Series Playground** uses exact integer arithmetic for the base
  coefficients, the formal product and its positive truncation. For the
  theorem windows with `N > 2B`, cross terms have degree greater than `N`.
  The positive truncation therefore agrees with that of the corresponding
  first-order expression in the paper. Quotient conclusions are labelled with
  the applicable theorems. The two-late-degree preset uses the
  [certified degree-150 example](../../docs/verification/theorem-9-11-specialization-v1.json)
  of Theorem 9.11 with offset `u = 6`. Other inputs require the
  first-group rank premise for their own base and layer.
- **Certificate Explorer** reads 274 physical witnesses and 402 endpoint
  obligations across 387 distinct endpoint lists. Choose an obligation to
  see its degree assignment and witness. The Appendix A.1 shortcut opens the
  rank-5531 example and displays the command that replays its exact transcript.

The two certificate data files are byte-identical members of
[H1053 v0.1.1 on Zenodo](https://zenodo.org/records/25277287/files/H1053-v0.1.1.zip)
(SHA-256 `443955b112c33cc67da1b0b54993c52564458a1f53c2a96e528b3b8fcf9209db`).
The same files are included in [the current v0.1.2 archive](https://zenodo.org/records/25433184/files/H1053-v0.1.2.zip)
(SHA-256 `5ed6bd5fd1558d935b88f0d9d41b453e2b8db22dac94dfd06a6e69f05ec28150`).
They point into
[`B9_CERTIFICATES.zip`](https://zenodo.org/records/25042269/files/B9_CERTIFICATES.zip)
from the original record
(SHA-256 `8564387c362fc8cfd70228c9fed6a14b09956f697fb481521b5cde43e15b4f69`).
Follow the extracted certificate archive's README for its reference replay
environment.

Verify the calculator and the published index digests with Node.js 20 or later:

```sh
node --test tools/explorer/explorer.test.mjs
```

See the [verification matrix](../../docs/VERIFICATION.md) for the corresponding
proof, build and replay evidence.
