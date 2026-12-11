# Generate browsable API documentation

The documentation generator is separate from the importable package. The
pinned version expects a C compiler named `cc`; the checked-in setup
targets Linux. With Elan, Python and the pinned Mathlib cache available,
run from the repository root:

```sh
python docbuild/build_focused.py
python -m http.server 8000 --bind 127.0.0.1 --directory docbuild/.lake/focused-docs/doc
```

Open [localhost:8000](http://127.0.0.1:8000). The script asks doc-gen4 to
index the H1053 rank and pairing pages one at a time; it does not render
documentation for Mathlib. It checks the resulting declaration anchors and
the source links back to v0.1.0. For a second run use a new `--output` path.

The [result catalogue](../docs/RESULTS.md) and its source links do not require
doc-gen4 or a web server. To document the entire compact library, use
`lake -d docbuild build PublicationFormalization:docs` on a machine that
can build and document its full dependency graph. If dependency or
toolchain pins change, regenerate this project's lockfile separately.
