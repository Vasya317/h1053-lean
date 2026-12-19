"""Check the English-only publication rule without invoking Lean."""

import html
import io
import os
import re
import subprocess
import unittest
import zipfile
from pathlib import Path, PurePosixPath

from verify import ROOT


CYRILLIC = re.compile(
    r"[\u0400-\u052f\u1c80-\u1c8f\u2de0-\u2dff\ua640-\ua69f"
    r"\ufe2e\ufe2f\U0001e030-\U0001e08f]"
)
UNICODE_ESCAPE = re.compile(r"(?<!\\)((?:\\\\)*)\\u(?:\{([0-9a-fA-F]{1,6})\}|([0-9a-fA-F]{4}))")


def decode_unicode_escapes(line):
    def decode(match):
        slashes, braced, short = match.groups()
        code = int(braced or short, 16)
        return slashes + chr(code) if code <= 0x10ffff else match[0]

    expanded = UNICODE_ESCAPE.sub(decode, line)
    return expanded.encode("utf-16-le", errors="surrogatepass").decode("utf-16-le", errors="surrogatepass")


def violations(name, data):
    if CYRILLIC.search(name):
        yield f"{name} (filename)"
    suffix = PurePosixPath(name).suffix.lower()
    if suffix == ".zip":
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            for entry in archive.infolist():
                member = f"{name}:{entry.filename}"
                if entry.is_dir():
                    if CYRILLIC.search(entry.filename):
                        yield f"{member} (directory name)"
                else:
                    yield from violations(member, archive.read(entry))
        return
    try:
        encoding = "utf-16" if data.startswith((b"\xff\xfe", b"\xfe\xff")) else "utf-8-sig"
        text = data.decode(encoding)
    except UnicodeDecodeError:
        return
    if "\0" in text:
        return
    for number, line in enumerate(text.splitlines(), start=1):
        if suffix in {".html", ".md", ".svg", ".xml"}:
            line = html.unescape(line)
        if suffix in {".js", ".mjs", ".cjs", ".json", ".jsonl"}:
            line = decode_unicode_escapes(line)
        if CYRILLIC.search(line):
            yield f"{name}:{number}"
            return


class PublicLanguageTests(unittest.TestCase):
    def test_published_text_uses_no_cyrillic(self):
        if not (ROOT / ".git").exists():
            self.skipTest("The public file set is available in a Git checkout")
        paths = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
        found = []
        for name in paths.decode("utf-8").split("\0"):
            if name:
                path = Path(ROOT, name)
                data = os.fsencode(os.readlink(path)) if path.is_symlink() else path.read_bytes()
                found.extend(violations(name, data))
        self.assertEqual(found, [], "English-only publication rule: " + ", ".join(found))

    def test_detects_cyrillic_representations_and_preserves_math(self):
        cyrillic = chr(0x0416).encode("utf-8")
        payload = io.BytesIO()
        with zipfile.ZipFile(payload, mode="w") as archive:
            archive.writestr("index.html", "&#x0416;")
        self.assertEqual(list(violations("text.md", cyrillic)), ["text.md:1"])
        self.assertEqual(list(violations("index.json", br'"\u0416"')), ["index.json:1"])
        self.assertEqual(list(violations("index.mjs", br'"\u0416"')), ["index.mjs:1"])
        self.assertEqual(list(violations("index.mjs", br'"\u{416}"')), ["index.mjs:1"])
        self.assertEqual(list(violations("index.json", br'"\ud838\udc30"')), ["index.json:1"])
        self.assertEqual(list(violations("index.json", br'"\\\u0416"')), ["index.json:1"])
        self.assertEqual(list(violations("index.json", br'"\\u0416"')), [])
        self.assertEqual(list(violations("index.mjs", br'"\u{110000}"')), [])
        self.assertEqual(list(violations("docs.zip", payload.getvalue())), ["docs.zip:index.html:1"])
        self.assertEqual(list(violations("math.md", "ℚ, ℤ, ≤, Fröberg".encode("utf-8"))), [])
