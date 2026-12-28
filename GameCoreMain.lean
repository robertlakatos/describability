import Describability.GameDefs

/-!
# The program `gamecore`

`lake exe gamecore > game/game-core.json` prints the finite data of the game "Human or machine?".
Every value is computed by the definitions of `Describability/GameDefs.lean`, about which
`Describability/GameCore.lean` proves its theorems; this file only formats them. Words are printed
as strings of 0 and 1. One key is printed per line, so that the line `commit` can be left out of
comparisons (`verification/game-core.sh`).
-/

open Describability.Game

/-- A word as a string of 0 and 1. -/
def bits (w : List Bool) : String := String.ofList (w.map fun b => if b then '1' else '0')

/-- A JSON string (only used for strings without special characters). -/
def str (s : String) : String := "\"" ++ s ++ "\""

/-- A JSON array. -/
def arr (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"

/-- A JSON object. -/
def obj (l : List (String × String)) : String :=
  "{" ++ ", ".intercalate (l.map fun p => str p.1 ++ ": " ++ p.2) ++ "}"

/-- A value that may be missing. -/
def opt {α : Type} (f : α → String) : Option α → String
  | none => "null"
  | some a => f a

/-- The decimal form of n / 10¹⁵ for n < 10¹⁵. -/
def decimal (n : Nat) : String :=
  let s := toString n
  "0." ++ String.ofList (List.replicate (15 - s.length) '0') ++ s

/-- One case of night 4. -/
def coinCase (c : Nat × Nat) : String :=
  let d := coinDenominator c.1 coinScale c.2
  let a := d.bind (coinNumerator c.1 coinScale c.2)
  let v := d.bind fun d => a.map fun a => coinDeviation c.1 coinScale a d c.2
  obj [("p", str (decimal c.1)), ("n", toString c.2), ("denominator", opt toString d),
    ("numerator", opt toString a),
    ("deviation", opt (fun v => obj [("numerator", str (toString v.1)),
      ("denominator", str (toString v.2))]) v)]

/-- One program of night 7. -/
def smallCase (p : Nat × Nat) : String :=
  let r := small p.1 p.2
  obj [("start", toString p.1), ("multiplier", toString p.2), ("steps", opt (toString ·.2) r),
    ("largest", opt (toString ·.1) r), ("output", opt (fun r => str (bits (smallOutput r))) r)]

/-- The data: key and value. -/
def data : List (String × String) :=
  [("programs", arr (programs.map fun p => str (bits (word p 128)))),
    ("diagonal", obj [("start", str (bits diagStart)), ("signs", str (bits diagExample))]),
    ("judges", obj [("maxLength", "10"),
      ("order", str "by length, then as binary numbers; 1 = not a machine"),
      ("verdicts", arr (judges.map fun M => str (bits (((List.range 11).flatMap words).map M))))]),
    ("coin", arr (coinCases.map coinCase)),
    ("coinSeries", obj [("signs", str (bits (word coinTarget 20))),
      ("oneIn", arr ((List.range 21).map fun n => toString (coinOdds n)))]),
    ("tree", obj [("size", opt toString treeMin), ("count", opt (toString ∘ treeCount) treeMin)]),
    ("small", arr (smallPrograms.map smallCase)),
    ("tickets", arr (ticketCases.map fun N =>
      obj [("programs", toString N), ("smallestShare", toString (ticketShare N))])),
    ("witness", obj
      [("squareAndCube", opt (fun n => obj [("n", toString n),
          ("squareRoot", opt toString (rootOf 2 n)),
          ("cubeRoot", opt toString (rootOf 3 n))]) squareAndCube),
        ("factor", obj [("n", toString toFactor),
          ("divisor", opt toString (leastDivisor toFactor))]),
        ("squareResidues", arr (squareResidues.map toString)),
        ("prime", opt (fun n => obj [("n", toString n), ("value", toString (primeFormula n)),
          ("divisor", opt toString (leastDivisor (primeFormula n)))]) primeFailure)]),
    ("promises", obj ((List.range 4).map fun j =>
      (s!"H{j + 1}", arr (promises.map fun v => toString (v.getD j false))))),
    ("ask", obj [("order", arr (askOrder.map toString)),
      ("transcript", arr ((transcript askRespondent askOrder).map fun p =>
        arr [toString p.1, str (bits [p.2])]))]),
    ("book", obj [("rows", arr (bookExample.map (str ∘ bits))),
      ("diagonal", str (bits (bookDiagonal bookExample)))]),
    ("chsh", obj [("strategies", arr (strategies.map fun s =>
        str (bits [s.1.1, s.1.2, s.2.1, s.2.2]))),
      ("won", arr (strategies.map (toString ∘ chshCount)))]),
    ("chshLose", arr (questions.map fun q => obj [("question", str (bits [q.1, q.2])),
      ("strategy", opt (fun s => str (bits [s.1.1, s.1.2, s.2.1, s.2.2])) (chshLoser q))]))]

/-- The last commit that changed the definitions or this file; "+modified" if they differ from
it. -/
def sourceCommit : IO String := do
  let files := #["Describability/GameDefs.lean", "GameCoreMain.lean"]
  let log ← IO.Process.output { cmd := "git", args := #["log", "-1", "--format=%H", "--"] ++ files }
  let st ← IO.Process.output { cmd := "git", args := #["status", "--porcelain", "--"] ++ files }
  let c := log.stdout.trimAscii.toString
  return if st.stdout.trimAscii.toString.isEmpty then c else c ++ "+modified"

/-- The Mathlib version that `lake-manifest.json` fixes: tag and commit. -/
def mathlibVersion : IO String := do
  let m ← IO.FS.readFile "lake-manifest.json"
  let field (s key : String) : String :=
    (((s.splitOn (str key ++ ":")).getD 1 "").splitOn "\"").getD 1 ""
  let entry := ((m.splitOn "{").find? fun s =>
    (s.splitOn "\"name\": \"mathlib\"").length > 1).getD ""
  return field entry "inputRev" ++ " (" ++ field entry "rev" ++ ")"

/-- Print the data as JSON. -/
def main : IO Unit := do
  let head := [("commit", str (← sourceCommit)), ("lean", str Lean.versionString),
    ("mathlib", str (← mathlibVersion))]
  IO.println ("{\n" ++ ",\n".intercalate ((head ++ data).map fun p =>
    str p.1 ++ ": " ++ p.2) ++ "\n}")
