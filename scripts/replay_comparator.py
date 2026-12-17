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


def diagnostic_draft_assets():
    releases = subprocess.check_output(
        ["gh", "api", "repos/Vasya317/h1053-lean/releases?per_page=100"], text=True
    )
    drafts = [release for release in json.loads(releases)
              if release["draft"] and release["name"] == "H1053 diagnostic transfer probe"]
    if len(drafts) != 1:
        raise ValueError(f"Expected one diagnostic draft visible to the read-only workflow token, got {len(drafts)}")
    return {asset["name"]: asset for asset in drafts[0]["assets"]}


def download_diagnostic_asset(assets, name, path, digest):
    asset = assets.get(name)
    if not asset or asset["state"] != "uploaded":
        raise ValueError(f"The exact uploaded diagnostic draft asset is missing: {name}")
    endpoint = f"repos/Vasya317/h1053-lean/releases/assets/{int(asset['id'])}"
    with path.open("xb") as target:
        subprocess.run(["gh", "api", "-H", "Accept: application/octet-stream", endpoint],
                       stdout=target, check=True)
    if path.stat().st_size != asset["size"] or sha(path) != digest:
        raise ValueError(f"The diagnostic draft asset did not match its exact bytes: {name}")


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
            ("h1053-linux-small-v1.part01.bin", 20971520, "064d7ff324a9ecb1ef43510504fda297b7b82211dd30c0a4cb123390195adb5c"),
            ("h1053-linux-small-v1.part02.bin", 20971520, "7c1b421de14fc9496768898a13f36692c56c5cc71c2028c3ec578ebad69dc3a3"),
            ("h1053-linux-small-v1.part03.bin", 20971520, "7286b1fa8ef0868734254bdd11759ea9c34d629c94ac2f36828f784600ba6c5a"),
            ("h1053-linux-small-v1.part04.bin", 20971520, "eac81bb5afb2349f8b109657279f9c5c4ca79eea180833e976e4771a715139fd"),
            ("h1053-linux-small-v1.part05.bin", 20971520, "59e33107c0346bb25db4f3fad8453bcbb0267f67419f224d8292406c4976cd4d"),
            ("h1053-linux-small-v1.part06.bin", 20971520, "950c038f49d2c1935f5a893225278edc2056aef0adbfd6e02d5b41db3eb1e8ab"),
            ("h1053-linux-small-v1.part07.bin", 20971520, "4bc9f0fb379bbbc0831251e119a34693b4817a19a553a1caeeb0d65297a1db30"),
            ("h1053-linux-small-v1.part08.bin", 20971520, "bb9986b8bc09da83f0eb597af40a9901d5afc815e87ad54c7f1bcab4c88c3064"),
            ("h1053-linux-small-v1.part09.bin", 20971520, "539fc2aea40d656f7a8b51440010d26a71fa7f5b2a6f6d39bd7cdcafb7878057"),
            ("h1053-linux-small-v1.part10.bin", 20971520, "5149df12b4bba339d8e4cf3d57d276d481bb16836548b9be4577e7580bae9968"),
            ("h1053-linux-small-v1.part11.bin", 20971520, "f7833867e0304e723119038c4d627715515b427e545f513e25ca0a2ab3f6696e"),
            ("h1053-linux-small-v1.part12.bin", 20971520, "0e7f38f4276514172dd846691c0634fe679d6747d67c6f799d5dc09fd306ba14"),
            ("h1053-linux-small-v1.part13.bin", 20971520, "16b2583861541febce5e2f85ad29be078cbd81c1984d90b1e260bcfff5c18d15"),
            ("h1053-linux-small-v1.part14.bin", 20971520, "531edd8c7e1f09a2f9df185554d2f28aaa5572e4ac2ee2d28e9de54922534706"),
            ("h1053-linux-small-v1.part15.bin", 20971520, "9d5f233a61e252d50945e64f3443f4b13eee29768dc766beda7faf84c510fc9d"),
            ("h1053-linux-small-v1.part16.bin", 20971520, "dbb37980bcabe2d545d94195eb4a353f3ad4d0bd23321a1c78ba5a973143c036"),
            ("h1053-linux-small-v1.part17.bin", 20971520, "bc966883b0d2bd60e977869656d2dd871f411dd54934868b2e279e4cb509f8a8"),
            ("h1053-linux-small-v1.part18.bin", 20971520, "999b92fd4c27a0a3b01e90a7d389fe4a03876cb8c26baf8b7fcaf86c737b65e0"),
            ("h1053-linux-small-v1.part19.bin", 20971520, "be873c3ef423a643dc7f0fe65a409c0dfeb4aac3cc4ef1422d08521599843b9c"),
            ("h1053-linux-small-v1.part20.bin", 20971520, "eb15981f04b7046d54f72be4dd7f2743d0168b5955553cb173945dc0a00f268e"),
            ("h1053-linux-small-v1.part21.bin", 20971520, "6a2470df5ed0b479c47548c354758eda8ea7776e8b221e88ea28f9a5fed010c7"),
            ("h1053-linux-small-v1.part22.bin", 20971520, "d7551f39a10e27c59373635aed6f740a223689cdd11416e5ba79e6fb81ea1332"),
            ("h1053-linux-small-v1.part23.bin", 20971520, "d7ae4a7dd525306bc4e22fcf424bb715227ded9f0ff5fdc6462bf1d44a752f65"),
            ("h1053-linux-small-v1.part24.bin", 20971520, "8d77182cc54c13b69d4eb4925019c947e135638e358643f3953604c5b87dddc5"),
            ("h1053-linux-small-v1.part25.bin", 20971520, "863bc2666d668787d188cd30ee8efa41df45a901abedde7d86a915966c966c2e"),
            ("h1053-linux-small-v1.part26.bin", 20971520, "286e0a6c8be86c23aef325703f00f89e6d647088f43029d6d578f93462b60ece"),
            ("h1053-linux-small-v1.part27.bin", 20971520, "5a286903148a496c8a5b54dfdd525aba8478287bbf359c0a8ce9f7c1ccec1cdb"),
            ("h1053-linux-small-v1.part28.bin", 20971520, "42b0fd90f3c08dab97ffb140b0cbf602bd2db8d9af4c6b3dd7f16774ce3776c9"),
            ("h1053-linux-small-v1.part29.bin", 20971520, "d135de4e3aff153120dc94df184f5ef17809afd8d90a9b1f782d42938d275ee4"),
            ("h1053-linux-small-v1.part30.bin", 20971520, "eb084eb1b305768dae6779c47241c4751f3a307b3ed6039f2deb08b5b0390458"),
            ("h1053-linux-small-v1.part31.bin", 20971520, "02015dd771b305e4ba3131ca117f6f4f9b4e1d273698ca8928a84ed0fffe53b6"),
            ("h1053-linux-small-v1.part32.bin", 3940779, "efce0f3ed43172f261e67f1d1aea4fef7b193a21c852e706418c4c86fec2ae22"),
    )
    is_draft_transfer = bool(os.environ.get("GH_TOKEN"))
    is_batch = is_draft_transfer or any((ROOT / filename).is_file() for filename, _, _ in batch_parts)
    parts = batch_parts if is_batch else pilot_parts
    archive_digest = ("176956ff38a4d95a86385a10a5496b59da82262e0d98e15ae4628b8ac375ee64" if is_batch
                      else "5c9da8a6d2b125248ccef61b5e37d7a01806e652fd09641ea9ca81b10ef7b8da")
    roster_digest = ("24b7a37ebd26b5dcf75560b36d108015d47aa695e7c47054dbdde80aaa8d6586" if is_batch
                     else "8e114a34797a58c0cc1d8e5094ae87b7468dcaea72f3d86b221721022aa54093")
    present = [(ROOT / filename).is_file() for filename, _, _ in parts]
    if not is_draft_transfer and not any(present):
        print("H1053 runner preflight only. No Comparator verdict was produced.", flush=True)
        return
    if not is_draft_transfer and not all(present):
        raise ValueError("The exact selected transfer is incomplete")
    with tempfile.TemporaryDirectory(prefix="h1053-linux-pilot-", dir=os.environ["RUNNER_TEMP"]) as folder:
        scratch = Path(folder)
        archive = scratch / "pilot.tar.gz"
        if is_draft_transfer:
            assets = diagnostic_draft_assets()
            probe = scratch / "h1053-linux-small-v1-transfer.json"
            download_diagnostic_asset(assets, probe.name, probe, "82107b039f2ee281dc114fbc49fcf5c0edab6141b1a63ada34fd42fceefae846")
            print("PASS: read-only workflow token retrieved and verified the diagnostic draft marker.", flush=True)
            asset_name = "h1053-linux-comparator-remaining-small-v1.tar.gz"
            if asset_name not in assets:
                print("Diagnostic draft transport check only. No Comparator verdict was produced.", flush=True)
                return
            download_diagnostic_asset(assets, asset_name, archive, archive_digest)
        else:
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
        command = [sys.executable, "-B", "scripts/replay_comparator_batch.py", str(scratch / "bundles/BUNDLES.json"),
                   str(output), "--roster-sha256",
                   roster_digest, "--reuse-native-kernels"]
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
