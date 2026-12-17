"""Verify the public proof export bundle, then run the Linux Comparator replay."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

from verify import ROOT, sha


def load_receipts():
    docs = ROOT / "docs" / "verification"
    hosted = json.loads((docs / "theorem-1-1-hosted-comparator-v1.json").read_bytes())
    source = json.loads((docs / "theorem-1-1-statement-match-v1.json").read_bytes())
    if hosted["toolchain"] != (ROOT / "lean-toolchain").read_text().strip():
        raise ValueError("Proof exports belong to a different toolchain")
    for name in ("comparator.json", "Challenge.lean", "Solution.lean"):
        if sha(ROOT / name) != source["source_sha256"][name]:
            raise ValueError(f"Proof exports do not match {name}")
    exports = source["exports"]
    for kind in ("challenge", "solution"):
        if exports[kind]["sha256"] != hosted[f"{kind}_sha256"]:
            raise ValueError(f"Mismatched {kind} receipts")
    return hosted, exports


def unpack_exports(bundle, directory, expected):
    with tarfile.open(bundle, "r:gz") as archive:
        members = archive.getmembers()
        wanted = {f"{kind}.ndjson": spec for kind, spec in expected.items()}
        if len(members) != len(wanted) or {member.name for member in members} != set(wanted):
            raise ValueError("Unexpected proof export member set")
        for member in members:
            spec = wanted[member.name]
            if not member.isfile() or member.size != spec["size_bytes"]:
                raise ValueError(f"Unexpected proof export type or size: {member.name}")
            path = directory / member.name
            with archive.extractfile(member) as inp, path.open("xb") as out:
                shutil.copyfileobj(inp, out, length=1024 * 1024)
            if sha(path) != spec["sha256"]:
                raise ValueError(f"Proof export SHA-256 mismatch: {member.name}")
            print(f"PASS: {member.name} SHA-256, {member.size} bytes", flush=True)


def replay(bundle, verify_only):
    if not verify_only and (sys.platform != "linux" or not shutil.which("bwrap")):
        raise ValueError("Sandboxed replay needs Linux and bubblewrap; use --verify-only for hashes")
    hosted, exports = load_receipts()
    if sha(bundle) != hosted["export_bundle_sha256"]:
        raise ValueError("Proof export bundle SHA-256 mismatch")
    with tempfile.TemporaryDirectory(prefix="h1053-replay-") as temporary:
        directory = Path(temporary)
        unpack_exports(bundle, directory, exports)
        if verify_only:
            return
        challenge = str(directory / "challenge.ndjson")
        solution = str(directory / "solution.ndjson")
        subprocess.run(["lake", "comparator", "--config", "comparator.json", "--paranoid",
                        "--challenge-from-export", challenge, "--solution-from-export", solution],
                       cwd=ROOT, check=True)
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
        dynlib = str(Path(prefix) / "lib/lean/libLake_shared.so")
        subprocess.run(["lean", "--load-dynlib", dynlib, "--run", "scripts/compare-proof-exports.lean",
                        challenge, solution], cwd=ROOT, check=True)


def linux_comparator_pilot():
    import os

    subprocess.run(["df", "-h", "/", "/mnt"], check=True)
    subprocess.run(["free", "-h"], check=True)
    subprocess.run(["nproc"], check=True)
    subprocess.run(["swapon", "--show"], check=True)
    subprocess.run(["timeout", "20s", "du", "-sh", "/usr/share/dotnet",
                    "/usr/local/lib/android", "/opt/ghc", "/opt/hostedtoolcache"], check=False)
    pilot_parts = (
        ("h1053-linux-pilot-v1.part01.bin", 20971520,
         "cc2422c6f2c83c0b5cf88d5f0ee6acdb27e61555e39aece53003acc65cfd6d00"),
        ("h1053-linux-pilot-v1.part02.bin", 19848856,
         "3f608da722caab98738d7eefbfd0f523daf60af80ce864b79fbe05691856a692"),
    )
    batch_parts = (
        ("h1053-linux-small-v2.part01.bin", 19922944, "6e429f0bcf15bc6e1e4e420992c8e41e85eb6485a4f3f56d780fcf78bfa10aad"),
        ("h1053-linux-small-v2.part02.bin", 19922944, "161c084a0a2e4cbf9e38847a3309d4cd22146ec2d3807b68e4d6e85092faca0d"),
        ("h1053-linux-small-v2.part03.bin", 19922944, "9687237dfbbc24594f1e14a87057d5ba69529b82183d137c665d693c86acf52c"),
        ("h1053-linux-small-v2.part04.bin", 19922944, "7a7ee37f729e3c2136dcdc5be0b68d9a83954eae5f220446d0019b4238ce7a8c"),
        ("h1053-linux-small-v2.part05.bin", 19922944, "e523feefd46f213fb79fd25570de6b00ac6171ef5a3cd8cf27cd476d9dbc4f3c"),
        ("h1053-linux-small-v2.part06.bin", 19922944, "6dea3c78d29d8967e286b8c5853dc9fe33d41daf2f173b7632f5c1369df27088"),
        ("h1053-linux-small-v2.part07.bin", 19922944, "bbcfc2d63833204b608773517d106c293cb65dbad3247347c676c1aff257396a"),
        ("h1053-linux-small-v2.part08.bin", 19922944, "c49817583dce7d9efb0fe9e44cccb3c97a6fc6cc4676ba7ca1a64833f4e1d030"),
        ("h1053-linux-small-v2.part09.bin", 19922944, "055f6bd05d13cdc762e2d75a6c4dcb4d9c2b758ab2e15f453b98151558914ff0"),
        ("h1053-linux-small-v2.part10.bin", 19922944, "05fee0c034dbf40015ad2d8c45679b9aa1f0df6f56ced762f617a8d1a6cebdcb"),
        ("h1053-linux-small-v2.part11.bin", 19922944, "ada27a2020dfcf51743c2e9607ec284fd15c8c8b72662a50e96dc18f5be40c8d"),
        ("h1053-linux-small-v2.part12.bin", 19922944, "cc34e2208bd89396c15f0b8ea5a49a637366d758db5e7555b1d5620bb9f6a20b"),
        ("h1053-linux-small-v2.part13.bin", 19922944, "e0ea97e8b0f7400e9c57827810febb95a8f451e6a227ded1059da139af9afee2"),
        ("h1053-linux-small-v2.part14.bin", 19922944, "65c9d04e06cae6b49a98936afb2f7e69132789695ebb614dfd1b03db0fb8bcb9"),
        ("h1053-linux-small-v2.part15.bin", 19922944, "43091e96b59e2e67f6aa28ebcf8418a91b3f3bdc72361ff4a928c19ea32108fe"),
        ("h1053-linux-small-v2.part16.bin", 19922944, "f2d1ba9d216e33225a90b167f332cb303997f3c6ec1369078018171a411a66db"),
        ("h1053-linux-small-v2.part17.bin", 19922944, "0b9fdfd7d3f89deb3736b2e3ba27e4ac4ed3686275868309683c5a900a87167c"),
        ("h1053-linux-small-v2.part18.bin", 19922944, "de3e175a17e1bdb12a4ae8f5a37c03b0cecb79aaa0a08f622528e83dc0aee07a"),
        ("h1053-linux-small-v2.part19.bin", 19922944, "51826cc86929baa9d835d84e3c4f324cf588f2ab31e347812e4f7b2a485a6a38"),
        ("h1053-linux-small-v2.part20.bin", 19922944, "28847ec3499be4e02fccc0562bb59e1d7f6382076d4506f095c7aa326ac6ac98"),
        ("h1053-linux-small-v2.part21.bin", 19922944, "2135b077b13af25293e5706c1f609ce70684ea55d89624fea62186190c4ab65a"),
        ("h1053-linux-small-v2.part22.bin", 19922944, "7d1d7ac41a43909ffadf5decd58984973ac0f6f3ee946c773928b1929abe739d"),
        ("h1053-linux-small-v2.part23.bin", 19922944, "893a07c666862af0ac449d3518941797970c076b53f5e4eebbe5d1efb6e45b16"),
        ("h1053-linux-small-v2.part24.bin", 19922944, "4bb6101f68969002578b590984f33e652d4bd3601619ee02a193e5fd850bde62"),
        ("h1053-linux-small-v2.part25.bin", 19922944, "52affdc8f359ebeb764de8b645c976d182874a495c2c194fb97498e2bcfb88f8"),
        ("h1053-linux-small-v2.part26.bin", 19922944, "4d310b5ece0997f9fb1e154ff4a475ab5420dc34882a9eabcca86dad567249ff"),
        ("h1053-linux-small-v2.part27.bin", 19922944, "ec798dc6b0cc3c1ca188abe71103552f394ea01a5a42541357f501efa6d491a1"),
        ("h1053-linux-small-v2.part28.bin", 19922944, "1fb239d816b415b8d343545c444826bfe21f05b616a5b2456b0bf1686018fd7b"),
        ("h1053-linux-small-v2.part29.bin", 19922944, "4a4c9e60368c543aa0277533b1459c14c0e54b0f53b68e26ed28c60b9ce97948"),
        ("h1053-linux-small-v2.part30.bin", 19922944, "bb6a3cb309ca17ec8f5872839e5d069bb3868f0f8f16730f8b13e7d587151d33"),
        ("h1053-linux-small-v2.part31.bin", 19922944, "605938d0650a5bd13a49c2ff1a5ae1cdc9b6bf46cb451b084c6155707a6e7584"),
        ("h1053-linux-small-v2.part32.bin", 19922944, "f53e6a7601275dcba3322a0d92a4dd780e281e23683fe253462591d393d381fc"),
        ("h1053-linux-small-v2.part33.bin", 16523691, "2abea0aeabc535fd4e8acf1856da96a28b68c077429fe67148cd5372886aa20a"),
    )
    is_batch = any((ROOT / filename).is_file() for filename, _, _ in batch_parts)
    parts = batch_parts if is_batch else pilot_parts
    archive_digest = ("176956ff38a4d95a86385a10a5496b59da82262e0d98e15ae4628b8ac375ee64" if is_batch
                      else "5c9da8a6d2b125248ccef61b5e37d7a01806e652fd09641ea9ca81b10ef7b8da")
    roster_digest = ("24b7a37ebd26b5dcf75560b36d108015d47aa695e7c47054dbdde80aaa8d6586" if is_batch
                     else "8e114a34797a58c0cc1d8e5094ae87b7468dcaea72f3d86b221721022aa54093")
    present = [(ROOT / filename).is_file() for filename, _, _ in parts]
    if not any(present):
        print("H1053 runner preflight only. No Comparator verdict was produced.", flush=True)
        return
    if not all(present):
        raise ValueError("The exact selected transfer is incomplete")
    with tempfile.TemporaryDirectory(prefix="h1053-linux-pilot-", dir=os.environ["RUNNER_TEMP"]) as folder:
        scratch = Path(folder)
        archive = scratch / "pilot.tar.gz"
        with archive.open("xb") as target:
            for filename, size, digest in parts:
                source = ROOT / filename
                if source.stat().st_size != size or sha(source) != digest:
                    raise ValueError(f"The pilot transfer bytes differ: {filename}")
                with source.open("rb") as part:
                    shutil.copyfileobj(part, target)
        if sha(archive) != archive_digest:
            raise ValueError("The reconstructed transfer differs")
        with tarfile.open(archive, "r:gz") as payload:
            payload.extractall(path=scratch, filter="data")
        archive.unlink()
        checkout = scratch / "checkout"
        output = scratch / "linux-results"
        subprocess.run(["sha256sum", "--check", "--quiet", "SHA256SUMS"], cwd=scratch, check=True)
        roster = str(scratch / "bundles/BUNDLES.json")
        if is_batch:
            command = [sys.executable, "-B", str(ROOT / "scripts/linux_compact_parallel.py"), str(checkout),
                       roster, str(output), roster_digest]
        else:
            command = [sys.executable, "-B", "scripts/replay_comparator_batch.py", roster, str(output),
                       "--roster-sha256", roster_digest, "--reuse-native-kernels"]
        run = subprocess.run(command, cwd=checkout)
        for file in sorted(output.rglob("*")) if output.exists() else []:
            if file.is_file():
                print(f"H1053_RECEIPT_BEGIN {file.relative_to(output).as_posix()}", flush=True)
                print(file.read_text(encoding="utf-8").rstrip("\n"), flush=True)
                print("H1053_RECEIPT_END", flush=True)
        run.check_returncode()


if __name__ == "__main__":
    import os

    if os.environ.get("GITHUB_REF") == "refs/heads/ci/h1053-linux-comparator":
        linux_comparator_pilot()
        raise SystemExit(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="Downloaded h1053-theorem-1-1-exports.tar.gz")
    parser.add_argument("--verify-only", action="store_true", help="Check the export bytes, not the proof")
    args = parser.parse_args()
    replay(args.bundle.resolve(), args.verify_only)
