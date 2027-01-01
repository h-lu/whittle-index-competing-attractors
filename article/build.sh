#!/bin/sh
# Run from anywhere. All intermediate files are placed under this directory.
set -eu
cd "$(dirname "$0")"
ROOT=$(pwd -P)
WORK="$ROOT/build/paper"
mkdir -p "$WORK" "$ROOT/output/pdf" "$ROOT/build/tmp" "$ROOT/build/texmf-var" \
         "$ROOT/build/texmf-config" "$ROOT/build/cache"
export TMPDIR="$ROOT/build/tmp" XDG_CACHE_HOME="$ROOT/build/cache"
export TEXMFVAR="$ROOT/build/texmf-var" TEXMFCONFIG="$ROOT/build/texmf-config"
export VARTEXFONTS="$TEXMFVAR/fonts" SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
cd "$ROOT/manuscript"
for pass in 1 2 3
do
    if ! pdflatex -no-shell-escape -halt-on-error -file-line-error \
        -interaction=nonstopmode -output-directory="$WORK" whittle.tex \
        >"$WORK/pass-$pass.txt" 2>&1
    then
        tail -n 35 "$WORK/pass-$pass.txt" >&2
        exit 1
    fi
done
if grep -nE '(^!|undefined references|Citation .*undefined|multiply defined|Rerun to get|Overfull|Missing character:)' "$WORK/whittle.log"
then
    echo "Check the TeX log in $WORK" >&2
    exit 1
fi
cp "$WORK/whittle.pdf" "$ROOT/output/pdf/whittle.pdf"
echo "Built $ROOT/output/pdf/whittle.pdf"
