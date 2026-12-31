#!/usr/bin/env python3
"""Is every declaration of an extracted specification file word for word that of the frozen file it is taken from?

Run from the project root: python3 -I verification/extract-check.py
For each pair below: the frozen file has the SHA-256 it was received with; the extracted file consists of a header
(imports, a comment, `open` lines, `namespace`), then of blocks of the frozen file (docstring and declaration,
unchanged and in the same order), then of `end`. Its theorems are exactly the ones listed.
For the files in COPIES: every definition occurs word for word in our copies, after the two technical changes made by
`technical`, and every statement, with its docstring, occurs word for word before a proof.
"""
import hashlib
import re
import sys

EXTRACTS = [
    ("Challenge5a.lean", "history/Challenge5.lean", "Part5",
     "d8940f33fac7747af0e85ee2cdccf2dc5a339e9a3cc8f39719aff31136e5d8b7",
     ["spec_21d_thm9", "spec_21d_cor10", "spec_21d_thm14"], []),
    ("Challenge6a.lean", "Challenge6b.lean", "Part6",
     "ca19d1595ebe09e43405ed788244c7c7d4f446abb41bde622b8a150392ac78d6",
     ["spec_18c_refutable", "spec_18c_limit", "spec_21e_computable"], ["ComputableRandomizedQuestioningJudge"]),
]

# Two received files are not built: Challenge6.lean does not compile, and Challenge6b.lean imports it. Their statements
# are proved on copies of their definitions: (frozen file, SHA-256, files with the definitions, files with the proofs).
COPIES = [
    ("Challenge6.lean", "7abc7f7837eb7532e0f76d705e9a4d9251fae02c47a6d291312f895e232e0a63",
     ["Bridge6.lean", "Bridge6KC.lean"], ["Bridge6KC.lean", "Solution6.lean"]),
    ("Challenge6b.lean", "ca19d1595ebe09e43405ed788244c7c7d4f446abb41bde622b8a150392ac78d6",
     ["Bridge6a.lean", "Bridge6b.lean"], ["Solution6a.lean", "Solution6b.lean"]),
]


def blocks(text, namespace):
    """The header of a file, and its blocks between `namespace` and `end`."""
    head, rest = text.split(f"\nnamespace {namespace}\n", 1)
    body, tail = rest.rsplit(f"\nend {namespace}", 1)
    assert not tail.strip()
    return head, [b.strip("\n") for b in re.split(r"\n\n+(?=/--)", body.strip("\n"))]


bad = 0
for name, source, namespace, sha, theorems, definitions in EXTRACTS:
    frozen = open("verification/" + source, encoding="utf-8").read()
    problems = []
    if hashlib.sha256(frozen.encode()).hexdigest() != sha:
        problems.append(f"{source} is not the received file")
    head, mine = blocks(open("verification/" + name, encoding="utf-8").read(), namespace)
    source_head, theirs = blocks(frozen, namespace)
    places = [theirs.index(b) if b in theirs else -1 for b in mine]
    if -1 in places or places != sorted(places):
        problems.append("a block is not in the frozen file, or the order differs")
    code = [re.sub(r"\A/--.*?-/\n", "", b, flags=re.S) for b in mine]
    names = [re.match(r"(?:noncomputable )?(theorem|def|structure) (\S+)", c) for c in code]
    if [m[2] for m in names if m[1] == "theorem"] != theorems:
        problems.append("the theorems are not the listed ones")
    if [m[2] for m in names if m[1] != "theorem"] != definitions:
        problems.append("the definitions are not the listed ones")
    opens = [re.findall(r"^open .*$", h, re.M) for h in (head, source_head)]
    if opens[0] != opens[1]:
        problems.append("the `open` lines differ")
    left = re.sub(r"/-!.*?-/", "", head, flags=re.S).split("\n")
    if any(line and not re.match(r"(import|open) ", line) for line in left):
        problems.append("something else in the header")
    print(f"      {name}: {len(mine)} blocks of {source}, " + ("word for word" if not problems else "; ".join(problems)))
    bad |= bool(problems)


def technical(text):
    """Each `{state with …}` on one line, and `l[i]?` for `l.get? i`, which no longer exists. Nothing else."""
    text = re.sub(r"\{state with [^}]*\}", lambda m: re.sub(r"\s*\n\s*", " ", m[0]), text)
    return text.replace("program.get? state.pc", "program[state.pc]?")


for name, sha, definitions, proofs in COPIES:
    frozen = open("verification/" + name, encoding="utf-8").read()
    problems = [] if hashlib.sha256(frozen.encode()).hexdigest() == sha else [f"{name} is not the received file"]
    defs, proved = ("\n".join(open("verification/" + f, encoding="utf-8").read() for f in fs)
                    for fs in (definitions, proofs))
    count = [0, 0, 0]
    for old in blocks(frozen, "Part6")[1]:
        b = technical(old)
        count[2] += b != old
        if re.search(r"^theorem ", re.sub(r"\A/--.*?-/\n", "", b, flags=re.S)):
            count[0] += 1
            statement = b.removesuffix(" := by\n  sorry")
            if statement == b or statement + " :=" not in proved:
                problems.append("not proved word for word: " + re.search(r"^theorem (\S+)", b, re.M)[1])
        else:
            count[1] += 1
            if b + "\n" not in defs:
                problems.append("a definition differs: " + b[:80])
    print(f"      {name}: {count[0]} statements and {count[1]} definitions, " + ("; ".join(problems) if problems else
          f"word for word in our files; definitions with a technical change: {count[2]}"))
    bad |= bool(problems)
sys.exit(bad)
