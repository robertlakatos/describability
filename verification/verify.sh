#!/usr/bin/env bash
# Full machine verification of the formalization. Run from the project root:
#   ./verification/verify.sh
# Steps: (1) clean build, (2) counts of theorems / #print axioms / outputs and the allowed
# axioms, (3) forbidden keywords, (4) axiom audit of every declaration, (5) kernel replay
# with leanchecker, module by module, (6) independent kernel (nanoda) on the full dependency closure,
# (7) the independent specification: bridges, Comparator with nanoda, vacuity check, negative tests
# (`spec-check.sh`; `SPEC_CHECK=0` skips it, for the CI, where it is a step of its own).
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
TC="$(dirname "$(elan which lean)")"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
fail=0
ok()  { echo "  OK  $*"; }
bad() { echo "  ERROR $*"; fail=1; }
# Code lines only: drop the lines that start inside a block comment (/- ... -/, /-- ... -/,
# /-! ... -/, nested), so that a comment line beginning with "theorem" is not counted.
code() { awk '{ if (d == 0) print; n = split($0, c, ""); for (i = 1; i < n; i++) {
  if (c[i] == "/" && c[i+1] == "-") { d++; i++ } else if (c[i] == "-" && c[i+1] == "/" && d > 0) { d--; i++ } } }' "$@"; }
THM='^(@\[[^]]*\] )?(private )?theorem '

echo "[1] Clean build"
rm -rf .lake/build
if lake build > "$TMP/build.log" 2>&1; then ok "lake build"; else bad "lake build (see the log)"; tail -20 "$TMP/build.log"; fi

echo "[2] Theorems and #print axioms"
nthm=$(for f in Describability/*.lean; do code "$f"; done | grep -cE "$THM")
nprint=$(for f in Describability/*.lean; do code "$f"; done | grep -c '^#print axioms')
nout=$(grep -cE 'depends on axioms|does not depend on any axioms' "$TMP/build.log")
nfree=$(grep -c 'does not depend on any axioms' "$TMP/build.log")
echo "      theorems: $nthm, #print axioms: $nprint, outputs: $nout, axiom-free: $nfree"
[ "$nthm" = "$nprint" ] && [ "$nprint" = "$nout" ] && ok "every theorem is followed by #print axioms" || bad "counts differ"
for f in Describability/*.lean; do
  t=$(code "$f" | grep -cE "$THM"); p=$(code "$f" | grep -c '^#print axioms')
  [ "$t" = "$p" ] || bad "$f: $t theorems, $p #print"
done
others=$(grep -oE 'depends on axioms: \[[^]]*\]' "$TMP/build.log" | sed 's/.*\[//; s/\]//' | tr ',' '\n' \
  | sed 's/ //g' | grep -vxE 'propext|Classical.choice|Quot.sound' | sort -u)
[ -z "$others" ] && ok "only propext, Classical.choice, Quot.sound" || bad "other axiom: $others"

echo "[3] Forbidden keywords"
hits=$(grep -nE '\bsorry\b|\badmit\b|^axiom |native_decide|implemented_by|\bunsafe\b|^opaque|@\[extern|debug\.skipKernelTC|ofReduceBool' \
  Describability/*.lean Describability.lean GameCoreMain.lean verification/Bridge.lean verification/Solution.lean)
[ -z "$hits" ] && ok "no sorry/admit/axiom/native_decide/implemented_by/unsafe/opaque" || bad "$hits"

echo "[4] Axiom audit of every declaration"
lake env lean verification/AxiomAudit.lean > "$TMP/audit.log" 2>&1
grep -v 'module system' "$TMP/audit.log" | sed 's/^/      /'
grep -q 'FORBIDDEN AXIOMS: none' "$TMP/audit.log" && ! grep -q 'FORBIDDEN:' "$TMP/audit.log" \
  && ok "axiom audit" || bad "axiom audit"

echo "[5] Kernel replay (leanchecker)"
if [ -x "$TC/leanchecker" ]; then
  lcfail=0
  # The modules are independent of each other; a few of them are replayed at the same time.
  replay() { lake env "$TC/leanchecker" "Describability.$1" > "$TMP/lc.$1.log" 2>&1; echo $? > "$TMP/lc.$1.code"; }
  export TC TMP; export -f replay
  J=$(( $(nproc) / 4 )); J=$(( J < 1 ? 1 : J > 5 ? 5 : J ))
  ls Describability/*.lean | xargs -n1 basename -s .lean | xargs -P "$J" -I{} bash -c 'replay {}'
  for f in Describability/*.lean; do
    m="$(basename "$f" .lean)"
    [ "$(cat "$TMP/lc.$m.code" 2>/dev/null)" = 0 ] || { bad "leanchecker Describability.$m"; cat "$TMP/lc.$m.log"; lcfail=1; }
  done
  [ $lcfail = 0 ] && ok "all $(ls Describability/*.lean | wc -l) modules"
else
  echo "      (skipped: leanchecker not found in the toolchain)"
fi

echo "[6] Independent kernel (nanoda)"
if [ -x "$TC/leanexport" ] && [ -x "$TC/nanoda_bin" ]; then
  lake env lean verification/Names.lean 2>/dev/null | sed -n 's/^NAME //p' > "$TMP/names.txt"
  lake env "$TC/leanexport" Describability -- $(cat "$TMP/names.txt") > "$TMP/export.ndjson"
  cat > "$TMP/nanoda.json" <<JSON
{ "export_file_path": "$TMP/export.ndjson", "use_stdin": false, "num_threads": 8,
  "stack_size_bytes": 1073741824,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true, "string_extension": true, "print_success_message": true }
JSON
  out=$("$TC/nanoda_bin" "$TMP/nanoda.json" 2>&1)
  echo "$out" | head -3 | sed 's/^/      /'
  nnames=$(wc -l < "$TMP/names.txt")
  if [ "$nnames" -gt 0 ] && echo "$out" | grep -q 'with no typechecker errors'; then
    ok "nanoda ($nnames exported names + dependencies)"
  else bad "nanoda ($nnames exported names)"; fi
else
  echo "      (skipped: leanexport/nanoda_bin not found in the toolchain)"
fi

echo "[7] Independent specification (verification/spec-check.sh)"
if [ "${SPEC_CHECK:-1}" = 0 ]; then echo "      (skipped here: runs as a separate step)"
elif ./verification/spec-check.sh | sed 's/^/   /'; then ok "specification checks"; else bad "specification checks"; fi

echo
[ $fail = 0 ] && echo "ALL CHECKS PASSED" || echo "THERE WERE ERRORS"
exit $fail
