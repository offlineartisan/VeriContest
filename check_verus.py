#!/usr/bin/env python3
"""Cleanroom Verus + lynette verifier and per-problem trajectory logger for VeriContest Lite."""
import argparse
import datetime
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, "/home/offlineartisan/code/rattlecage-evals/4-verification/VeriContest/benchmarks/verus/evaluation")
from vceval.checks import lynette_compatible

ROOT = "/home/offlineartisan/code/rattlecage-evals/results/vericontest_lite"
VERUS = "/home/offlineartisan/code/rattlecage-evals/4-verification/VeriContest/benchmarks/verus/toolchain/verus"
LYNETTE = "/home/offlineartisan/code/rattlecage-evals/4-verification/VeriContest/benchmarks/verus/evaluation/tools/lynette"


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("problem_id", help="e.g. codeforces/cf1036D or leetcode/lc1004")
    parser.add_argument("candidate", help="path to candidate .rs file")
    parser.add_argument("--timeout", type=int, default=120, help="Verus timeout seconds")
    parser.add_argument("--note", default="", help="Optional repair step note")
    args = parser.parse_args()

    pid = args.problem_id.strip()
    inp = os.path.join(ROOT, "inputs", f"{pid}.rs")
    if not os.path.exists(inp):
        print(f"ERROR: unknown problem_id {pid} (missing {inp})", file=sys.stderr)
        return 2
    if not os.path.exists(args.candidate):
        print(f"ERROR: candidate file not found: {args.candidate}", file=sys.stderr)
        return 2

    code = open(args.candidate, encoding="utf-8").read()
    sha = hashlib.sha256(code.encode("utf-8")).hexdigest()
    trace_path = os.path.join(ROOT, "traces", f"{pid}.jsonl")
    attempt = 1
    if os.path.exists(trace_path):
        with open(trace_path, encoding="utf-8") as f:
            attempt = sum(1 for _ in f) + 1

    t0 = time.monotonic()
    # 1. lynette compare -t (using official vceval.checks.lynette_compatible preprocessing)
    try:
        inp_code = open(inp, encoding="utf-8").read()
        with tempfile.TemporaryDirectory() as td:
            inp_tmp = os.path.join(td, "inp.rs")
            cand_tmp = os.path.join(td, "cand.rs")
            with open(inp_tmp, "w", encoding="utf-8") as f:
                f.write(lynette_compatible(inp_code))
            with open(cand_tmp, "w", encoding="utf-8") as f:
                f.write(lynette_compatible(code))
            r_lyn = subprocess.run([LYNETTE, "compare", "-t", inp_tmp, cand_tmp], capture_output=True, text=True, timeout=30)
        lyn_rc = r_lyn.returncode
        lyn_out = (r_lyn.stdout + r_lyn.stderr).strip()
    except subprocess.TimeoutExpired:
        lyn_rc = 124
        lyn_out = "lynette timeout (30s)"

    # 2. verus --no-cheating --rlimit 100000 (only if lynette passed, or still run verus if requested? run only if lynette passed to save time)
    verus_rc = None
    verus_out = ""
    verus_err = ""
    if lyn_rc == 0:
        try:
            r_v = subprocess.run(
                [VERUS, "--no-cheating", "--rlimit", "100000", args.candidate],
                capture_output=True, text=True, timeout=args.timeout
            )
            verus_rc = r_v.returncode
            verus_out = r_v.stdout
            verus_err = r_v.stderr
        except subprocess.TimeoutExpired:
            verus_rc = 124
            verus_err = f"verus timeout ({args.timeout}s)"

    elapsed = round(time.monotonic() - t0, 3)
    passed = (lyn_rc == 0 and verus_rc == 0)

    rec = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "problem_id": pid,
        "attempt": attempt,
        "elapsed_sec": elapsed,
        "candidate_sha256": sha,
        "note": args.note,
        "lynette_rc": lyn_rc,
        "lynette_output": lyn_out,
        "verus_rc": verus_rc,
        "verus_stdout": verus_out,
        "verus_stderr": verus_err,
        "passed": passed,
        "candidate_code": code,
    }
    with open(trace_path, "a", encoding="utf-8") as f:
        f.write(json.dumps(rec) + "\n")

    if passed:
        out_path = os.path.join(ROOT, "programs", f"{pid}.rs")
        tmp_path = out_path + ".tmp"
        with open(tmp_path, "w", encoding="utf-8") as f:
            f.write(code)
        os.replace(tmp_path, out_path)
        print(f"PASS {pid} (attempt={attempt}, {elapsed:.2f}s) -> {out_path}")
        return 0

    print(f"FAIL {pid} (attempt={attempt}, {elapsed:.2f}s) lynette_rc={lyn_rc} verus_rc={verus_rc}")
    if lyn_rc != 0:
        print("--- LYNETTE ---")
        print("\n".join(lyn_out.splitlines()[:40]))
    else:
        combined = (verus_out + "\n" + verus_err).strip().splitlines()
        print("--- VERUS ---")
        print("\n".join(combined[:80]))
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
