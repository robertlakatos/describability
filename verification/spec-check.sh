#!/usr/bin/env bash
# The check of the independent specification. Run from the project root:
#   ./verification/spec-check.sh
# Steps: (a) build: bridges, solution, examples, negative tests; no `sorry` where it is not wanted;
# (b) vacuity check of the specification, with a control file that must fail, (c) Lean Comparator
# with nanoda: `Solution` proves exactly the statements of `Challenge`, (d) Comparator rejects every
# deliberately wrong variant in `negative/`, and each variant is proved false.
# It does not show that the specification says the same as the paper: a person has to read that.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
TC="$(dirname "$(elan which lean)")"
export PATH="$TC:$PATH"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
V=verification
fail=0
ok()  { echo "  OK  $*"; }
bad() { echo "  ERROR $*"; fail=1; }

echo "[a] Build of the specification, the bridges, the solution and the tests"
if lake build Specification > "$TMP/build.log" 2>&1; then ok "lake build Specification"
else bad "lake build Specification"; grep -A12 '^error' "$TMP/build.log" | head -40; fi
hits=$(grep -nE '\bsorry\b|\badmit\b|^axiom |native_decide|implemented_by|\bunsafe\b|^opaque|@\[extern|debug\.skipKernelTC|ofReduceBool' \
  $V/Bridge.lean $V/Solution.lean $V/NonVacuity.lean $V/HypothesesSatisfiable.lean $V/NegativeLemmas.lean $V/Refuted2.lean $V/Refuted3.lean)
[ -z "$hits" ] && ok "no sorry/admit/axiom/native_decide in the bridges, the solution and the examples" || bad "$hits"
# Every theorem of these files, and the refutation in every negative test, has a clean axiom list.
python3 -I - "$TMP/build.log" <<'PY' && ok "axioms" || bad "axioms"
import glob, re, sys
log = open(sys.argv[1], encoding='utf-8').read()
out = {}
for m in re.finditer(r"'([\w.₀-₉]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log):
    out[m[1]] = set(re.split(r',\s*', m[2])) if m[2] else set()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
bad = 0
for f in ['Bridge', 'Solution', 'NonVacuity', 'HypothesesSatisfiable', 'NegativeLemmas', 'Refuted2', 'Refuted3'] + \
        sorted(p[len('verification/'):-len('.lean')] for p in glob.glob('verification/negative/*.lean')):
    text = open(f'verification/{f}.lean', encoding='utf-8').read()
    names = re.findall(r'^#print axioms (\S+)', text, re.M)
    thms = re.findall(r'^theorem (\S+)', text, re.M)
    want = 1 if f.startswith('negative/') else len(thms)
    wrong = [n for n in names if n not in out or not out[n] <= allowed]
    if len(names) != want or not names or wrong:
        print(f'      {f}: {len(thms)} theorems, {len(names)} #print axioms, not clean: {wrong}'); bad = 1
    elif not f.startswith('negative/'):
        print(f'      {f}: {len(names)} theorems')
sys.exit(bad)
PY

echo "[b] Vacuity check"
# A broken specification fails already at (a); here the summary line is checked, and the control.
grep -o 'VACUITY LINT: .*' "$TMP/build.log" | sed 's/^/      /'
grep -q 'VACUITY LINT: [1-9][0-9]* definitions, [1-9][0-9]* statements.* 0 findings' "$TMP/build.log" \
  && ok "no empty definition or statement in Challenge.lean" || bad "vacuity check"
if lake env lean $V/lint-control.lean > "$TMP/control.log" 2>&1; then bad "the control file passed"; else
  miss=""; for n in A B C D "E'" F t1 t2 t3 t4 t9; do grep -q "VACUOUS $n:" "$TMP/control.log" || miss="$miss $n"; done
  extra=$(grep -cE 'VACUOUS (ok|okS):' "$TMP/control.log")
  [ -z "$miss" ] && [ "$extra" = 0 ] && ok "the check finds every empty item of the control file" || bad "control file: missed$miss, wrongly reported $extra"
fi

echo "[c] Comparator with nanoda"
lake comparator --config $V/comparator.json > "$TMP/cmp.log" 2>&1; code=$?
n=$(python3 -I -c 'import json,sys; print(len(json.load(open(sys.argv[1]))["theorem_names"]))' $V/comparator.json)
specs=$(grep -cE '^theorem ' $V/Challenge.lean)
[ "$n" = "$specs" ] && ok "comparator.json lists all $n theorems of Challenge.lean" || bad "comparator.json: $n names, Challenge.lean: $specs theorems"
if [ $code = 0 ] && grep -q 'nanoda kernel accepts the solution' "$TMP/cmp.log" \
  && grep -q 'Lean default kernel accepts the solution' "$TMP/cmp.log"; then
  ok "Comparator accepts the solution (Lean kernel and nanoda)"
else bad "Comparator, exit code $code"; tail -5 "$TMP/cmp.log" | cut -c1-500; fi
python3 -I - <<'PY' && ok "review.json quotes Challenge.lean word for word" || bad "review.json"
import hashlib, json, re, sys
c = open('verification/Challenge.lean', encoding='utf-8').read()
r = json.load(open('verification/review.json', encoding='utf-8'))
ths = re.findall(r'^theorem (\w+)', c, re.M)
sys.exit(not (r['sha256'] == hashlib.sha256(c.encode()).hexdigest()
  and [t['spec_name'] for t in r['theorems']] == ths
  and all(t['statement'] + ' := by\n  sorry' in c and t['back_translation'] for t in r['theorems'])
  and all(d in c for d in r['definition_texts'].values())
  and all(d in r['definition_texts'] for t in r['theorems'] for d in t['definitions'])))
PY

echo "[d] Negative tests"
lake env leanexport Solution -- $(python3 -I -c 'import json,sys; print(*json.load(open(sys.argv[1]))["theorem_names"])' $V/comparator.json) > "$TMP/solution.export"
export TMP V
one() {
  m=$(basename "$1" .lean); t=$(grep -oE '^theorem [A-Za-z0-9_]+' "$1" | head -1 | cut -d' ' -f2)
  printf '{"challenge_module":"negative.%s","solution_module":"Solution","theorem_names":["%s"],"definition_names":[],"permitted_axioms":["propext","Classical.choice","Quot.sound"]}' \
    "$m" "$t" > "$TMP/$m.json"
  lake comparator --config "$TMP/$m.json" --solution-from-export "$TMP/solution.export" > "$TMP/$m.log" 2>&1; c=$?
  why=$(grep -E '^error: .*(do not match|does not match|mismatch)' "$TMP/$m.log" | head -1 | cut -c1-200)
  if [ $c = 1 ] && [ -n "$why" ]; then echo "REJECTED $m: ${why#error: }"
  else echo "PROBLEM $m: exit code $c: $(grep '^error' "$TMP/$m.log" | head -2 | cut -c1-300)"; fi
}
export -f one
ls $V/negative/*.lean | xargs -P "$(( $(nproc) < 6 ? $(nproc) : 6 ))" -I{} bash -c 'one {}' | sort > "$TMP/neg.log"
sed 's/^/      /' "$TMP/neg.log"
total=$(ls $V/negative/*.lean | wc -l); rej=$(grep -c '^REJECTED' "$TMP/neg.log")
[ "$total" = "$rej" ] && ok "Comparator rejects all $total wrong variants; all $total are proved false" || bad "$rej of $total rejected"
miss=$(for t in $(grep -oE '^theorem [A-Za-z0-9_]+' $V/Challenge.lean | cut -d' ' -f2); do grep -qE "^theorem $t\b" $V/negative/*.lean || echo "$t"; done)
[ -z "$miss" ] && ok "every specified theorem has a wrong variant" || bad "no wrong variant for: $miss"

echo
[ $fail = 0 ] && echo "SPECIFICATION CHECKS PASSED" || echo "THERE WERE ERRORS (specification)"
exit $fail
