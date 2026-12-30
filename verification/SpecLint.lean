import Challenge
import SpecLintCore

/-! The vacuity check of `SpecLintCore.lean`, run on `Challenge.lean`. An error here means that a
definition or a statement of the specification says nothing.

The two statements about the tables of CHSH and GHZ speak of finitely many tables and questions, so
`decide`, and with it `trivial`, proves them by going through all cases. They are not empty:
`negative/` contains false variants of them, and `NonVacuity.games_examples` shows a won and a lost
question. -/

#vacuity_lint Challenge deciding chsh_game_conditions ghz_game_conditions
