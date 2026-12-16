#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 audit.py pins
lake env lean --run Inspect.lean > out/replay.tsv
grep -E '^(BASE|SPECIAL|CLOSURE|REPLAY)' out/replay.tsv > out/replay-summary.tsv
LC_ALL=C sort out/replay-summary.tsv > out/actual.sorted
LC_ALL=C sort verification/replay.tsv > out/expected.sorted
diff -u out/expected.sorted out/actual.sorted
cat out/replay-summary.tsv
