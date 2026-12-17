"""Use two independent jobs with the sealed Comparator batch runner."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import sys


def main(checkout, roster, output, roster_digest):
    sys.path.insert(0, str(checkout / "scripts"))
    from replay_comparator_batch import require_sandbox, replay_runtime, roster_jobs, run_job, verify_roster

    require_sandbox(False)
    jobs = roster_jobs(roster, roster_digest)
    verify_roster(jobs, reuse_native_kernels=True)
    if len(jobs) != 11:
        raise ValueError(f"Expected eleven sealed compact bundles, got {len(jobs)}")
    output.mkdir()
    runtime = replay_runtime(False)
    failed = False
    with ThreadPoolExecutor(max_workers=2) as pool:
        running = {pool.submit(run_job, row, output, runtime): row for row in jobs}
        for completion in as_completed(running):
            row = running[completion]
            status = completion.result()
            failed |= status == "unaccepted"
            print(f"{row['config']}: {status} ({len(row['published'])} declarations)", flush=True)
    return int(failed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("roster_sha256")
    args = parser.parse_args()
    raise SystemExit(main(args.checkout, args.roster, args.output, args.roster_sha256))

