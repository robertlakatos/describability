#!/usr/bin/env python3
"""Is every declaration of an extracted specification file word for word that of the frozen file it is taken from?

Run from the project root: python3 -I verification/extract-check.py
For each pair below: the frozen file has the SHA-256 it was received with; the extracted file consists of a header
(imports, a comment, `open` lines, `namespace`), then of blocks of the frozen file (docstring and declaration,
unchanged and in the same order), then of `end`. Its theorems are exactly the ones listed.
Challenge6.lean is compared with the received file up to white space and one outdated notation (REPAIRED).
"""
import hashlib
import re
import sys

EXTRACTS = [
    ("Challenge5a.lean", "history/Challenge5.lean", "Part5",
     "d8940f33fac7747af0e85ee2cdccf2dc5a339e9a3cc8f39719aff31136e5d8b7",
     ["spec_21d_thm9", "spec_21d_cor10", "spec_21d_thm14"], []),
]

# Challenge6.lean differs from the received file (commit 9faade0, SHA-256 7abc7f78…) only in white space and in
# `program[state.pc]?` for `program.get? state.pc`, which no longer exists. This is the SHA-256 of the received text
# after that replacement, with every run of white space replaced by one space:
REPAIRED = "31cdc5f2230c622ab48f24a8d47a6fa9829c003f9e9dceb83cb4e2e103429036"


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

text = open("verification/Challenge6.lean", encoding="utf-8").read()
same = hashlib.sha256(" ".join(text.split()).encode()).hexdigest() == REPAIRED
print("      Challenge6.lean: " + ("the received file" if same else "NOT the received file")
      + " up to white space and one outdated notation")
bad |= not same
sys.exit(bad)
