# Generate browsable API documentation

The documentation generator is separate from the importable package. The
pinned version expects a C compiler named `cc`; the checked-in setup
targets Linux. After building the compact library, run from this directory:

```sh
lake build H1053Docs:docs
python -m http.server 8000 --bind 127.0.0.1 --directory .lake/build/doc
```

Open [localhost:8000](http://127.0.0.1:8000). If changing dependency or toolchain
pins, regenerate this project's lockfile as a separate step. The result
catalogue and plain source links do not depend on doc-gen4 or a running server.
The hosted job targets the general rank and monomial pairing APIs. To include
the entire compact library, use `lake build PublicationFormalization:docs`
on a machine with enough memory to rebuild its rank certificates.
