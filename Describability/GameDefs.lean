/-!
# The finite core of the game "Human or machine?": definitions

The game has 14 nights; every night shows a finite case of a statement of the paper. The finite
computations are defined here, and `GameCore.lean` proves what connects them to the paper. The
program `gamecore` (`GameCoreMain.lean`) writes `game/game-core.json` by evaluating these same
definitions; there is no second version for printing. The file imports nothing, so that building the
program does not require compiling Mathlib to machine code.
-/

namespace Describability.Game

/-- The first n signs of an infinite answer sequence. -/
def word (p : Nat → Bool) (n : Nat) : List Bool := (List.range n).map p

/-! ## Nights 1 and 2: programs, the diagonal, judges -/

/-- The 64 signs that program 6 repeats, as a number (64 binary digits). -/
def piece : Nat := 0b0010010000111111011010101000100010000101101000110000100011010011

/-- Program 1: always 0. -/
def progZero : Nat → Bool := fun _ => false
/-- Program 2: always 1. -/
def progOne : Nat → Bool := fun _ => true
/-- Program 3: 0, 1, 0, 1, … -/
def progAlt : Nat → Bool := fun i => decide (i % 2 = 1)
/-- Program 4: 1 at the multiples of 3. -/
def progThree : Nat → Bool := fun i => decide (i % 3 = 0)
/-- Program 5: 1 at the squares. -/
def progSquare : Nat → Bool := fun i => (List.range (i + 1)).any fun k => decide (k * k = i)
/-- Program 6: 64 given signs, repeated. -/
def progPiece : Nat → Bool := fun i => decide (piece / 2 ^ (63 - i % 64) % 2 = 1)

/-- The six programs of the game, in order. -/
def programs : List (Nat → Bool) := [progZero, progOne, progAlt, progThree, progSquare, progPiece]

/-- The signs that follow a beginning of length n: each is the opposite of what the next program on
the list says at that place. -/
def diagFrom (n : Nat) : List (Nat → Bool) → List Bool
  | [] => []
  | p :: ps => (!p n) :: diagFrom (n + 1) ps

/-- The beginning in the example of night 1. -/
def diagStart : List Bool := [true, false, true, true]

/-- The example of night 1: four signs against the first four programs. -/
def diagExample : List Bool := diagFrom diagStart.length (programs.take 4)

/-- The last k signs of a word (all of it, if it is shorter). -/
def lastSigns (k : Nat) (w : List Bool) : List Bool := w.drop (w.length - k)

/-- The patient judge; `true` is the verdict "not a machine". -/
def patient (w : List Bool) : Bool := decide (w.length < 5) || (lastSigns 5 w).any fun b => b

/-- The word v repeats with period p. -/
def repeats (v : List Bool) (p : Nat) : Bool :=
  (List.range v.length).all fun i => decide (i < p) || (v.getD i false == v.getD (i - p) false)

/-- The pattern-seeking judge; `true` is the verdict "not a machine". -/
def patternSeeker (w : List Bool) : Bool :=
  decide ((lastSigns 12 w).length < 4) ||
    !(List.range 6).any fun j => repeats (lastSigns 12 w) (j + 1)

/-- The whimsical judge; `true` is the verdict "not a machine". -/
def whimsical (w : List Bool) : Bool := !decide (w.length % 7 = 0)

/-- The three judges of night 2, in order. -/
def judges : List (List Bool → Bool) := [patient, patternSeeker, whimsical]

/-- All words of length n, in the order of the binary numbers. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [w ++ [false], w ++ [true]]

/-! ## Night 3: slow or stuck? -/

/-- The run of a stuck program: after every number of steps the output is still empty. -/
def stuckRun : Nat → List Bool := fun _ => []

/-- The run of a program that prints its first sign only after step t. -/
def slowRun (t : Nat) : Nat → List Bool := fun s => if s ≤ t then [] else [true]

/-! ## Night 4: telling two coins apart -/

/-- |x − y| for natural numbers. -/
def gap (x y : Nat) : Nat := (x - y) + (y - x)

/-- The weighted sum behind `coinNum`: `fuel` terms from k on, where c is the binomial coefficient
"n choose k". -/
def coinSum (P D a d n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, k, c =>
      c * gap (P ^ k * (D - P) ^ (n - k) * d ^ n) (a ^ k * (d - a) ^ (n - k) * D ^ n) +
        coinSum P D a d n fuel (k + 1) (c * (n - k) / (k + 1))

/-- Numerator of the deviation of the coins with bias P/D and a/d after n tosses. -/
def coinNum (P D a d n : Nat) : Nat := coinSum P D a d n (n + 1) 0 1

/-- Denominator of the same deviation. -/
def coinDen (D d n : Nat) : Nat := 2 * (D * d) ^ n

/-- The deviation is at most 1/20. -/
def coinClose (P D n d a : Nat) : Bool := decide (20 * coinNum P D a d n ≤ coinDen D d n)

/-- The smallest numerator a ≤ d for which the coin with bias a/d is close. -/
def coinNumerator (P D n d : Nat) : Option Nat :=
  (List.range (d + 1)).find? fun a => coinClose P D n d a

/-- The smallest denominator, among 1, …, 200, for which some numerator is close. -/
def coinDenominator (P D n : Nat) : Option Nat :=
  ((List.range 200).map (· + 1)).find? fun d => (coinNumerator P D n d).isSome

/-- The deviation in lowest terms. -/
def coinDeviation (P D a d n : Nat) : Nat × Nat :=
  let g := Nat.gcd (coinNum P D a d n) (coinDen D d n)
  (coinNum P D a d n / g, coinDen D d n / g)

/-- The common denominator of the three biases of the game. -/
def coinScale : Nat := 10 ^ 15

/-- The three cases of night 4: the bias is the first number divided by `coinScale`, the second
number is the number of tosses. -/
def coinCases : List (Nat × Nat) :=
  [(314159265358979, 20), (414213562373095, 100), (718281828459045, 400)]

/-! ## Night 5: hitting a given sequence by tossing a coin -/

/-- The sequence 0, 1, 1, 0, 1, 1, … -/
def coinTarget : Nat → Bool := fun i => decide (i % 3 ≠ 0)

/-- A fair coin agrees with the target at the first n places with probability 1 / `coinOdds n`. -/
def coinOdds (n : Nat) : Nat := 2 ^ n

/-! ## Night 6: the smallest tree in which every branch keeps branching -/

/-- The node v survives in the set S of words: some word of S goes through it. -/
def survives (S : List (List Bool)) (v : List Bool) : Bool := S.any fun w => v.isPrefixOf w

/-- Within two levels above v there is a branching: at least two nodes survive two levels higher. -/
def branchesSoon (S : List (List Bool)) (v : List Bool) : Bool :=
  decide (2 ≤ (words 2).countP fun e => survives S (v ++ e))

/-- S is not empty, and every surviving node of length at most 3 branches within two levels. -/
def treeOk (S : List (List Bool)) : Bool :=
  !S.isEmpty && (List.range 4).all fun n => (words n).all fun v =>
    !survives S v || branchesSoon S v

/-- The k-element subsets of a list. -/
def subsets : Nat → List (List Bool) → List (List (List Bool))
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => subsets (k + 1) xs ++ (subsets k xs).map (x :: ·)

/-- The number of good k-element sets of words of length 5. -/
def treeCount (k : Nat) : Nat := (subsets k (words 5)).countP treeOk

/-- The smallest size of a good set. -/
def treeMin : Option Nat := (List.range 33).find? fun k => decide (treeCount k ≠ 0)

/-! ## Night 7: small programs -/

/-- One step: halve an even number, send an odd x to m · x + 1. -/
def smallStep (m x : Nat) : Nat := if x % 2 = 0 then x / 2 else m * x + 1

/-- Run until 1 is reached, for at most `fuel` steps; `top` is the largest number so far and `s` the
number of steps so far. The result is (largest number, number of steps). -/
def smallRun (m : Nat) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, x, top, s => if x = 1 then some (top, s) else none
  | fuel + 1, x, top, s =>
      if x = 1 then some (top, s)
      else smallRun m fuel (smallStep m x) (max top (smallStep m x)) (s + 1)

/-- The number of steps the game waits. -/
def smallFuel : Nat := 2000

/-- The program with starting number x and multiplier m. -/
def small (x m : Nat) : Option (Nat × Nat) := smallRun m smallFuel x x 0

/-- The last eight binary digits of a number, highest first. -/
def byte (v : Nat) : List Bool := (List.range 8).map fun i => decide (v / 2 ^ (7 - i) % 2 = 1)

/-- The output of a program that has halted. -/
def smallOutput (r : Nat × Nat) : List Bool := byte ((7 * r.1 + 13 * r.2) % 256)

/-- The eight programs of night 7: (starting number, multiplier). -/
def smallPrograms : List (Nat × Nat) :=
  [(3, 3), (6, 3), (7, 3), (9, 3), (11, 3), (7, 5), (12, 3), (27, 3)]

/-! ## Night 8: tickets -/

/-- The number of tickets. -/
def ticketTotal : Nat := 16

/-- The largest possible value of the smallest share, if the tickets are divided among N programs.
-/
def ticketShare (N : Nat) : Nat := ticketTotal / N

/-- The numbers of programs in the game. -/
def ticketCases : List Nat := [2, 4, 8, 32]

/-! ## Night 9: four questions about numbers -/

/-- The least root r with r ^ e = n, if there is one. -/
def rootOf (e n : Nat) : Option Nat := (List.range (n + 1)).find? fun r => decide (r ^ e = n)

/-- The least number in 2, …, 1000 that is a square and a cube. -/
def squareAndCube : Option Nat :=
  ((List.range 999).map (· + 2)).find? fun n => (rootOf 2 n).isSome && (rootOf 3 n).isSome

/-- The least divisor of n that is at least 2. -/
def leastDivisor (n : Nat) : Option Nat :=
  ((List.range (n - 1)).map (· + 2)).find? fun d => decide (n % d = 0)

/-- The number whose factors are asked. -/
def toFactor : Nat := 91

/-- The remainders of the squares modulo 3, for n = 0, 1, 2. -/
def squareResidues : List Nat := (List.range 3).map fun n => n * n % 3

/-- The formula n² + n + 41. -/
def primeFormula (n : Nat) : Nat := n * n + n + 41

/-- The least n ≤ 100 for which n² + n + 41 has a divisor between 1 and itself. -/
def primeFailure : Option Nat :=
  (List.range 101).find? fun n => decide (leastDivisor (primeFormula n) ≠ some (primeFormula n))

/-! ## Night 10: two respondents and four promises -/

/-- The respondents of night 10: all 0 and all 1. -/
def promiseRespondents : List (Nat → Bool) := [progZero, progOne]

/-- Which of H1, H2, H3, H4 is kept by the all-0 and by the all-1 respondent. These are values, not
computations: H1–H4 are not decidable. `promises_correct` proves every one of the eight. -/
def promises : List (List Bool) := [[true, false, false, false], [false, true, false, false]]

/-! ## Night 11: a forgetful respondent -/

/-- The transcript of a respondent without memory: the pairs of question and answer. -/
def transcript (σ : Nat → Bool) (order : List Nat) : List (Nat × Bool) :=
  order.map fun i => (i, σ i)

/-- The order of the questions in the example. -/
def askOrder : List Nat := [3, 7, 1, 8, 2, 6, 4, 5]

/-- The respondent in the example: program 4. -/
def askRespondent : Nat → Bool := progThree

/-! ## Night 12: the book -/

/-- The diagonal row of a book: the i-th sign is the opposite of the i-th sign of row i. -/
def bookDiagonal (book : List (List Bool)) : List Bool :=
  (List.range book.length).map fun i => !(book.getD i []).getD i false

/-- The example of night 12. -/
def bookExample : List (List Bool) :=
  [[true, false, true, true, true], [false, false, false, false, true],
    [false, true, false, false, true], [false, true, true, false, true],
    [false, false, false, true, false]]

/-! ## Nights 13 and 14: two rooms -/

/-- A deterministic pair of answers: (answers of room A to 0 and 1, answers of room B to 0 and 1).
-/
abbrev Strategy := (Bool × Bool) × (Bool × Bool)

/-- The four pairs of questions (x, y), in the order 00, 01, 10, 11. -/
def questions : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- The 16 strategies, in the order of the binary numbers a(0) a(1) b(0) b(1). -/
def strategies : List Strategy := questions.flatMap fun a => questions.map fun b => (a, b)

/-- The rooms win on the questions (x, y) if a(x) xor b(y) = (x and y). -/
def chshWin (s : Strategy) (q : Bool × Bool) : Bool :=
  (xor (cond q.1 s.1.2 s.1.1) (cond q.2 s.2.2 s.2.1)) == (q.1 && q.2)

/-- The number of pairs of questions on which a strategy wins. -/
def chshCount (s : Strategy) : Nat := questions.countP (chshWin s)

/-- The first strategy that loses on q and on nothing else. -/
def chshLoser (q : Bool × Bool) : Option Strategy :=
  strategies.find? fun s => questions.all fun r => chshWin s r == !decide (r = q)

end Describability.Game
