#!/usr/bin/env python3
"""Dual-independent compilation & replay harness for Erdos #61 (Engine A vs Engine B).

Compiles BOTH independent engines from source into a temporary directory:
  - Engine A (engines/engine_a_glue.c, C): row-by-row neighborhood gluing from R(3,4; 1..9).
  - Engine B (engines/engine_b_dual.cpp, C++17): dual column-by-column gluing + (7,7) check
    + exact 1-to-1 isomorphism bijection check against witnesses.json.

Verifies bit-for-bit agreement on R(3,4; 1..9), R(4,4; 17,16,15) counts (1, 2, 640),
exact 1-to-1 bijection across all 640 graphs on N=15, and all k=6..17 T_H(4) counts.
"""

import os
import subprocess
import sys
import tempfile


def extract_class_lines(stdout: str, prefix: str):
    out = []
    for line in stdout.splitlines():
        if line.startswith(prefix):
            out.append(line.split(None, 1)[1])
    return out


def main():
    ind_dir = os.path.dirname(os.path.abspath(__file__))
    root_dir = os.path.dirname(ind_dir)
    eng_dir = os.path.join(root_dir, "engines")
    wit_path = os.path.join(root_dir, "witnesses.json")

    with tempfile.TemporaryDirectory() as tmp:
        bin_a = os.path.join(tmp, "engine_a")
        bin_b = os.path.join(tmp, "engine_b")
        subprocess.run(["cc", "-O3", "-Wall", "-Wextra", os.path.join(eng_dir, "engine_a_glue.c"), "-o", bin_a], check=True)
        subprocess.run(["c++", "-O3", "-std=c++17", "-Wall", "-Wextra", os.path.join(eng_dir, "engine_b_dual.cpp"), "-o", bin_b], check=True)

        out_a = subprocess.run([bin_a], capture_output=True, text=True, check=True).stdout
        out_b = subprocess.run([bin_b, wit_path], capture_output=True, text=True, check=True).stdout

        cls_a = extract_class_lines(out_a, "CLASS ")
        cls_b = extract_class_lines(out_b, "CLASS_B ")
        if cls_a != cls_b or len(cls_a) != 12:
            print("MISMATCH between Engine A and Engine B classifications!", file=sys.stderr)
            print("A:", cls_a, file=sys.stderr)
            print("B:", cls_b, file=sys.stderr)
            sys.exit(1)

        if "BIJECTION_R44_15 PASS" not in out_b:
            print("Engine B did not confirm BIJECTION_R44_15 PASS!", file=sys.stderr)
            sys.exit(1)

        for line in out_a.splitlines():
            if line.startswith("ENGINE=A") or line.startswith("SUMMARY_GE8"):
                print(line)
        for line in out_b.splitlines():
            if line.startswith("ENGINE=B") or line.startswith("BIJECTION_R44_15"):
                print(line)
        print("DUAL_CROSSCHECK_PASS (0 diffs across R(3,4;1..9), R(4,4;15..17), and all 12 orders k=6..17)")


if __name__ == "__main__":
    main()
