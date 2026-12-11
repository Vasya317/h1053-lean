"""Generate and validate doc-gen4 HTML for the H1053 public API modules."""
import argparse
from html.parser import HTMLParser
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
PACKAGE = "PublicationFormalization.H1053."
REPO = "https://github.com/Vasya317/h1053-lean"
MODULES = {
    PACKAGE + "GradedRankToHilbert": (
        PACKAGE + "h1053HilbertSeries_from_gradedRanks",
        PACKAGE + "h1053LateGradedLayerMap_range",
    ),
    PACKAGE + "MonomialPerfectPairingManuscript": (
        PACKAGE + "h1053MonomialPerfectPairing",
    ),
}


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__(convert_charrefs=True)
        self.anchors = set()
        self.links = set()
        self.feed(path.read_text(encoding="utf-8"))
        self.close()

    def handle_starttag(self, tag, attrs):
        for key, value in attrs:
            if value and key == "id":
                self.anchors.add(value)
            if value and key == "href":
                self.links.add(value)


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True)


def build(output):
    # Build these two APIs and the pinned generator, but do not ask Lake's
    # :docs facet to spawn a doc-info job for every transitive Mathlib import.
    output.mkdir(parents=True, exist_ok=False)
    run("lake", "-d", "docbuild", "build", "+H1053Docs:olean", "@«doc-gen4»/doc-gen4:exe")
    exe = ROOT / ".lake/packages/doc-gen4/.lake/build/bin/doc-gen4"

    def generate(*args):
        run("lake", "-d", "docbuild", "env", str(exe), *args)

    database = "api-docs.db"
    generate("bibPrepass", "--build", str(output), "--none")
    for module in MODULES:
        uri = f"{REPO}/blob/v0.1.0/{module.replace('.', '/')}.lean"
        generate("single", "--build", str(output), module, database, uri)
    generate("fromDb", "--build", str(output), str(output / database))

    site = output / "doc"
    if not (site / "index.html").is_file():
        raise RuntimeError("doc-gen4 did not generate a site index")
    for module, declarations in MODULES.items():
        stem = module.replace(".", "/")
        page = Page(site / f"{stem}.html")
        if not set(declarations).issubset(page.anchors):
            raise RuntimeError(f"Missing declaration anchors: {module}")
        source = f"{REPO}/blob/v0.1.0/{stem}.lean"
        if not any(re.fullmatch(re.escape(source) + r"#L[0-9]+(?:-L[0-9]+)?", link)
                   for link in page.links):
            raise RuntimeError(f"Missing versioned source link: {module}")
    print("PASS: site index, two API pages, three declaration anchors and immutable source links")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "docbuild/.lake/focused-docs",
                        help="New directory for the HTML and its build database")
    args = parser.parse_args()
    build(args.output.resolve())
