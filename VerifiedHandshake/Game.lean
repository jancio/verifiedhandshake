import Mathlib.Data.Rat.Defs

namespace VerifiedHandshake

/-- The two atomic actions in our 2×2 symmetric game. -/
inductive Action where
  | C  -- Cooperate
  | D  -- Defect
  deriving DecidableEq, Repr

/-- A 2×2 symmetric payoff matrix represented as four rationals. -/
structure SymGame where
  cc : ℚ
  cd : ℚ
  dc : ℚ
  dd : ℚ
  deriving Repr

/-- Row player's payoff in first-person indexing (`payoff g a b` =
    "I play `a`, opp plays `b`").  In a symmetric game the same matrix
    serves both players: column's payoff at outcome (a, b) is
    `payoff g b a` by symmetry.  In an asymmetric game (`AsymGame`)
    each player consumes its own first-person matrix; see
    `asymPayoffRow` / `asymPayoffCol` in `Asymmetric.lean`. -/
def payoff (g : SymGame) : Action → Action → ℚ
  | .C, .C => g.cc
  | .C, .D => g.cd
  | .D, .C => g.dc
  | .D, .D => g.dd

/-- Stag-Hunt payoff ordering: g.cd < g.dd < g.dc < g.cc.
    Three independent named fields so `linarith` can use them by name. -/
structure StagHuntOrdering (g : SymGame) : Prop where
  cd_lt_dd : g.cd < g.dd
  dd_lt_dc : g.dd < g.dc
  dc_lt_cc : g.dc < g.cc

end VerifiedHandshake
