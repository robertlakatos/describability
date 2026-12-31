#!/usr/bin/env bash
# The check of the independent specification. Run from the project root:
#   ./verification/spec-check.sh
# Steps: (a) build: bridges, solution, examples, negative tests; no `sorry` where it is not wanted;
# (b) vacuity check of the specification, with a control file that must fail, (c) Lean Comparator
# with nanoda: `Solution` proves exactly the statements of `Challenge`, (d) Comparator rejects every
# deliberately wrong variant in `negative/`, and each variant is proved false. Part two: the same for
# `ChallengeX`, `SolutionX`, `comparatorX.json` and `negativeX/` with the keys in KEYS. The statements in
# OMIT have no accepted solution: they are false or say something about an empty structure, which is
# proved in the file named there. `Challenge4c.lean` has only such statements. `Challenge5.lean` does not
# compile (`fordito-uzenetek-4.md`), so it is not built and Comparator is not run on it; `Refuted5.lean` proves of
# each of its theorems, on copies of the definitions, whether it is true, false or empty. `Challenge5a.lean` holds
# the three of them that need no definition of that file, taken out word for word (`extract-check.py`).
# `Challenge6.lean` does not compile and `Challenge6b.lean` imports it; the statements of both are proved in
# `Solution6*.lean` on copies of the definitions, and (d) is run on them, but not (c). `Challenge6a.lean` holds the
# three statements that do not need `Challenge6.lean`.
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
KEYS=("" 2 2b 2c 3 3b 4 4b 5a 6a)
# Files that cannot be built as received; solutions and negative tests are ready (see `extract-check.py`).
WAITING=(6 6b)
declare -A OMIT=([_2c]="spec_15_W spec_15_O" [_3b]="spec_18d_O" [_4b]="spec_21d" [_4c]="spec_22d spec_22d_halting")
declare -A WHY=([_2c]=NonVacuity2c [_3b]=NonVacuity3b [_4b]=Refuted4b [_4c]=Empty4c)
# Our own files: everything but the specification, its lint files and the control file.
OWN=$(ls $V/*.lean | grep -vE '/(Challenge[0-9a-z]*|SpecLint[0-9a-zA-Z]*|lint-control|AxiomAudit|Names)\.lean$')
export OWN
ok()  { echo "  OK  $*"; }
bad() { echo "  ERROR $*"; fail=1; }

echo "[a] Build of the specification, the bridges, the solution and the tests"
if lake build Specification > "$TMP/build.log" 2>&1; then ok "lake build Specification"
else bad "lake build Specification"; grep -A12 '^error' "$TMP/build.log" | head -40; fi
hits=$(grep -nE '\bsorry\b|\badmit\b|^axiom |native_decide|implemented_by|\bunsafe\b|^opaque|@\[extern|debug\.skipKernelTC|ofReduceBool' $OWN)
[ -z "$hits" ] && ok "no sorry/admit/axiom/native_decide in the bridges, the solution and the examples" || bad "$hits"
# Every theorem of these files, and the refutation in every negative test, has a clean axiom list.
python3 -I - "$TMP/build.log" <<'PY' && ok "axioms" || bad "axioms"
import glob, os, re, sys
log = open(sys.argv[1], encoding='utf-8').read()
out = {}
for m in re.finditer(r"'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log):
    out[m[1]] = set(re.split(r',\s*', m[2])) if m[2] else set()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
bad = 0
own = [p.split('/')[-1][:-len('.lean')] for p in os.environ['OWN'].split()]
for f in own + sorted(p[len('verification/'):-len('.lean')] for p in glob.glob('verification/negative*/*.lean')):
    text = open(f'verification/{f}.lean', encoding='utf-8').read()
    names = re.findall(r'^#print axioms (\S+)', text, re.M)
    thms = re.findall(r'^(?:@\[simp\] )?theorem (\S+)', text, re.M)
    want = 1 if f.startswith('negative') else len(thms)
    wrong = [n for n in names if n not in out or not out[n] <= allowed]
    if not thms:
        continue  # a copy of definitions
    if len(names) != want or not names or wrong:
        print(f'      {f}: {len(thms)} theorems, {len(names)} #print axioms, not clean: {wrong}'); bad = 1
    elif not f.startswith('negative'):
        print(f'      {f}: {len(names)} theorems')
sys.exit(bad)
PY

echo "[b] Vacuity check"
# A broken specification fails already at (a); here the summary line is checked, and the control.
grep -o 'VACUITY LINT: .*' "$TMP/build.log" | sed 's/^/      /'
[ "$(grep -c 'VACUITY LINT: [0-9][0-9]* definitions, [1-9][0-9]* statements.* 0 findings' "$TMP/build.log")" = ${#KEYS[@]} ] \
  && ok "no empty definition or statement found in ${#KEYS[@]} files of the specification" || bad "vacuity check"
if lake env lean $V/lint-control.lean > "$TMP/control.log" 2>&1; then bad "the control file passed"; else
  miss=""; for n in A B C D "E'" F t1 t2 t3 t4 t9; do grep -q "VACUOUS $n:" "$TMP/control.log" || miss="$miss $n"; done
  extra=$(grep -cE 'VACUOUS (ok|okS):' "$TMP/control.log")
  [ -z "$miss" ] && [ "$extra" = 0 ] && ok "the check finds every empty item of the control file" || bad "control file: missed$miss, wrongly reported $extra"
fi

echo "[c] Comparator with nanoda"
compare() { # key
  code=$(cat "$TMP/comparator$1.code")
  n=$(python3 -I - "$V/comparator$1.json" "$V/Challenge$1.lean" ${OMIT[_$1]:-} <<'PY'
import json, re, sys
names = json.load(open(sys.argv[1]))["theorem_names"]
text = open(sys.argv[2], encoding='utf-8').read()
space = re.search(r'^namespace (\S+)', text, re.M)
specs = [(space[1] + '.' if space else '') + t for t in re.findall(r'^theorem (\S+)', text, re.M)]
print(len(names) if sorted(names + sys.argv[3:]) == sorted(specs) else "wrong list")
PY
)
  [ "$n" -gt 0 ] 2>/dev/null && ok "comparator$1.json lists $n theorems of Challenge$1.lean${OMIT[_$1]:+; without a solution: ${OMIT[_$1]}}" \
    || bad "comparator$1.json does not list the theorems of Challenge$1.lean"
  if [ "$code" = 0 ] && grep -q 'nanoda kernel accepts the solution' "$TMP/comparator$1.log" \
    && grep -q 'Lean default kernel accepts the solution' "$TMP/comparator$1.log"; then
    ok "Comparator accepts the solution of Challenge$1.lean (Lean kernel and nanoda)"
  else bad "Comparator on Challenge$1.lean, exit code $code"; tail -5 "$TMP/comparator$1.log" | cut -c1-500; fi
}
export TMP V
runcomp() { lake comparator --config "$V/comparator$1.json" > "$TMP/comparator$1.log" 2>&1; echo $? > "$TMP/comparator$1.code"; }
export -f runcomp
J=$(( $(nproc) / 2 )); J=$(( J < 2 ? 2 : J > 8 ? 8 : J ))
printf '%s\0' "${KEYS[@]}" | xargs -0 -P "$J" -I{} bash -c 'runcomp "{}"'
for k in "${KEYS[@]}"; do compare "$k"; done
for k in "${!OMIT[@]}"; do for t in ${OMIT[$k]}; do
  grep -qE "^theorem $t\b" "$V/Challenge${k#_}.lean" && grep -q "$t" "$V/${WHY[$k]}.lean" \
    && ok "$t (Challenge${k#_}.lean) has no solution: see ${WHY[$k]}.lean" || bad "$t: no explanation in ${WHY[$k]}.lean"
done; done
for k in "${WAITING[@]}"; do
  ok "Challenge$k.lean is not built and not compared; its $(grep -c '^theorem ' "$V/Challenge$k.lean") statements are proved in Solution$k.lean"
done
miss=$(for t in $(grep -oE '^theorem [A-Za-z0-9_]+' "$V/Challenge5.lean" | cut -d' ' -f2); do grep -qE "\b$t(_true|_false)?\b" "$V/Refuted5.lean" || echo "$t"; done)
[ -z "$miss" ] && ok "Challenge5.lean does not compile and is not compared; Refuted5.lean deals with each of its $(grep -c '^theorem ' "$V/Challenge5.lean") theorems" || bad "not in Refuted5.lean: $miss"
python3 -I "$V/extract-check.py" && ok "the statements taken out of a received file, or proved on a copy, are word for word those of that file" || bad "extract-check.py"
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
one() { # file, solution
  d=$(basename "$(dirname "$1")"); m=$(basename "$1" .lean)
  t=$(grep -oE '^theorem [A-Za-z0-9_.]+' "$1" | head -1 | cut -d' ' -f2)
  printf '{"challenge_module":"%s.%s","solution_module":"%s","theorem_names":["%s"],"definition_names":[],"permitted_axioms":["propext","Classical.choice","Quot.sound"]}' \
    "$d" "$m" "$2" "$t" > "$TMP/$d.$m.json"
  lake comparator --config "$TMP/$d.$m.json" --solution-from-export "$TMP/$2.export" > "$TMP/$d.$m.log" 2>&1; c=$?
  why=$(grep -E '^error: .*(do not match|does not match|mismatch)' "$TMP/$d.$m.log" | head -1 | cut -c1-200)
  if [ $c = 1 ] && [ -n "$why" ]; then echo "REJECTED $m: ${why#error: }"
  else echo "PROBLEM $m: exit code $c: $(grep '^error' "$TMP/$d.$m.log" | head -2 | cut -c1-300)"; fi
}
export -f one
N=$(nproc); [ "$N" -gt 6 ] && N=$(( N / 2 < 6 ? 6 : N / 2 > 10 ? 10 : N / 2 ))
negatives() { # key
  lake env leanexport "Solution$1" -- $(python3 -I -c 'import json,sys; print(*json.load(open(sys.argv[1]))["theorem_names"])' "$V/comparator$1.json") > "$TMP/Solution$1.export"
  ls "$V/negative$1"/*.lean | xargs -P "$N" -I{} bash -c "one {} Solution$1" | sort > "$TMP/neg.log"
  rm -f "$TMP/Solution$1.export"
  sed 's/^/      /' "$TMP/neg.log"
  total=$(ls "$V/negative$1"/*.lean | wc -l); rej=$(grep -c '^REJECTED' "$TMP/neg.log")
  [ "$total" = "$rej" ] && ok "Comparator rejects all $total wrong variants of Challenge$1.lean; all $total are proved false" || bad "$rej of $total rejected"
  miss=$(for t in $(python3 -I -c 'import json,sys; print(*json.load(open(sys.argv[1]))["theorem_names"])' "$V/comparator$1.json"); do grep -qE "^theorem $t\b" "$V/negative$1"/*.lean $([ "$1" = 6b ] && ls "$V"/negative6a/*.lean) || echo "$t"; done)
  [ -z "$miss" ] && ok "every proved theorem of Challenge$1.lean has a wrong variant" || bad "no wrong variant for: $miss"
}
for k in "${KEYS[@]}" "${WAITING[@]}"; do negatives "$k"; done

echo
[ $fail = 0 ] && echo "SPECIFICATION CHECKS PASSED" || echo "THERE WERE ERRORS (specification)"
exit $fail
