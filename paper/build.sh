#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -R sections appendices main.tex references.bib "$work/"
(
  cd "$work"
  export SOURCE_DATE_EPOCH=1797379200
  tectonic -X compile main.tex --keep-logs --keep-intermediates
)
python3 check.py "$work"
cmp main.bbl "$work/main.bbl"
mkdir -p build
cp "$work"/main.{pdf,aux,log,bbl} build/
