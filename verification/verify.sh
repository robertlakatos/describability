#!/usr/bin/env bash
# Full machine verification of the formalization. Run from the project root:
#   ./verification/verify.sh
# Steps: (1) clean build, (2) counts of theorems / #print axioms / outputs and the allowed
# axioms, (3) forbidden keywords, (4) axiom audit of every declaration, (5) kernel replay
# with leanchecker, module by module, (6) independent kernel (nanoda) on the full dependency closure.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
TC="$(dirname "$(elan which lean)")"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
fail=0
ok()  { echo "  OK  $*"; }
bad() { echo "  HIBA $*"; fail=1; }

echo "[1] Clean build"
rm -rf .lake/build
if lake build > "$TMP/build.log" 2>&1; then ok "lake build"; else bad "lake build (see the log)"; tail -20 "$TMP/build.log"; fi

echo "[2] Theorems and #print axioms"
nthm=$(cat Describability/*.lean | grep -cE '^(@\[[^]]*\] )?(private )?theorem ')
nprint=$(cat Describability/*.lean | grep -c '^#print axioms')
nout=$(grep -cE 'depends on axioms|does not depend on any axioms' "$TMP/build.log")
nfree=$(grep -c 'does not depend on any axioms' "$TMP/build.log")
echo "      theorems: $nthm, #print axioms: $nprint, outputs: $nout, axiom-free: $nfree"
[ "$nthm" = "$nprint" ] && [ "$nprint" = "$nout" ] && ok "every theorem is followed by #print axioms" || bad "counts differ"
for f in Describability/*.lean; do
  t=$(grep -cE '^(@\[[^]]*\] )?(private )?theorem ' "$f"); p=$(grep -c '^#print axioms' "$f")
  [ "$t" = "$p" ] || bad "$f: $t theorems, $p #print"
done
others=$(grep -oE 'depends on axioms: \[[^]]*\]' "$TMP/build.log" | sed 's/.*\[//; s/\]//' | tr ',' '\n' \
  | sed 's/ //g' | grep -vxE 'propext|Classical.choice|Quot.sound' | sort -u)
[ -z "$others" ] && ok "only propext, Classical.choice, Quot.sound" || bad "other axiom: $others"

echo "[3] Forbidden keywords"
hits=$(grep -nE '\bsorry\b|\badmit\b|^axiom |native_decide|implemented_by|\bunsafe\b|^opaque|@\[extern|debug\.skipKernelTC|ofReduceBool' \
  Describability/*.lean Describability.lean)
[ -z "$hits" ] && ok "no sorry/admit/axiom/native_decide/implemented_by/unsafe/opaque" || bad "$hits"

echo "[4] Axiom audit of every declaration"
lake env lean verification/AxiomAudit.lean 2>&1 | grep -v 'module system' | sed 's/^/      /'
lake env lean verification/AxiomAudit.lean 2>&1 | grep -q 'FORBIDDEN AXIOMS: none' && ok "axiom audit" || bad "axiom audit"

echo "[5] Kernel replay (leanchecker)"
for f in Describability/*.lean; do
  m="Describability.$(basename "$f" .lean)"
  lake env "$TC/leanchecker" "$m" > "$TMP/lc.log" 2>&1 || { bad "leanchecker $m"; cat "$TMP/lc.log"; }
done
[ $fail = 0 ] && ok "all $(ls Describability/*.lean | wc -l) modules"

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
  echo "$out" | grep -q 'with no typechecker errors' && ok "nanoda ($(wc -l < "$TMP/names.txt") exported names + dependencies)" || bad "nanoda"
else
  echo "      (skipped: leanexport/nanoda_bin not found in the toolchain)"
fi

echo
[ $fail = 0 ] && echo "ALL CHECKS PASSED" || echo "THERE WERE ERRORS"
exit $fail
