#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p out
{
  lean --version
  lake --version
  python3 --version
  python3 audit.py pins
  lake build
} 2>&1 | tee out/build.txt
lake env lean Probe.lean 2>&1 | tee out/api.txt
lake env lean -o .lake/build/lib/lean/Regression.olean Regression.lean 2>&1 | tee out/regression.txt
grep '^theorem test_' Regression.lean | awk '{print $2, "PASS"}' | tee -a out/regression.txt
echo "$(grep -c '^#guard ' Regression.lean) runtime guards PASS" | tee -a out/regression.txt
echo 'Regression.lean PASS' | tee -a out/regression.txt
python3 audit.py generate
lake env lean Dependencies.lean > out/deps.tsv
python3 audit.py graph | tee out/dependencies.txt
lake env lean out/Statements.lean 2>&1 | tee out/statements.txt
lake env python3 audit.py run 2>&1 | tee out/axioms.txt
python3 audit.py check | tee out/check.txt
