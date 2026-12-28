#!/usr/bin/env bash
# Compares game/game-core.json with the output of `lake exe gamecore`, byte by byte, except for the
# line "commit". Run from anywhere: ./verification/game-core.sh
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
lake exe gamecore > "$TMP/new.json"
for f in "$TMP/new.json" game/game-core.json; do
  [ "$(grep -c '^"commit": ' "$f")" = 1 ] || { echo "ERROR: no commit line in $f"; exit 1; }
done
grep -v '^"commit": ' "$TMP/new.json" > "$TMP/a"
grep -v '^"commit": ' game/game-core.json > "$TMP/b"
if cmp "$TMP/a" "$TMP/b"; then echo "OK: game/game-core.json is what the definitions print"
else echo "ERROR: run 'lake exe gamecore > game/game-core.json'"; exit 1; fi
