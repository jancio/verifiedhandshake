import Mathlib.Tactic.Linarith
import VerifiedHandshake.Game
import VerifiedHandshake.Commitment
import VerifiedHandshake.Theorem

namespace VerifiedHandshake

/-- A 2×2 asymmetric game: two payoff records, one per player, each in
    first-person indexing.  `rowPayoffs.cc` is the row player's payoff at
    mutual cooperation; `colPayoffs.cc` is the column player's at the same
    outcome.  Both records are interpreted first-person, matching the
    `payoff g a b = "I play a, opp plays b"` semantics of `Game.lean`. -/
structure AsymGame where
  rowPayoffs : SymGame
  colPayoffs : SymGame
  deriving Repr

/-- Row player's payoff at outcome (rowAct, colAct).  Reads `rowPayoffs`
    first-person: row's own action is the first index.  `abbrev` (not
    `def`) so Lean's elaborator transparently reduces `asymPayoffRow
    g.toAsym = payoff g` for the specialization corollary below. -/
abbrev asymPayoffRow (g : AsymGame) (rowAct colAct : Action) : ℚ :=
  payoff g.rowPayoffs rowAct colAct

/-- Column player's payoff at outcome (rowAct, colAct).  Reads
    `colPayoffs` first-person: pass `(colAct, rowAct)` to flip indexing
    so col's own action is the first index of its payoff record.
    `abbrev` for the same reducibility reason as `asymPayoffRow`. -/
abbrev asymPayoffCol (g : AsymGame) (rowAct colAct : Action) : ℚ :=
  payoff g.colPayoffs colAct rowAct

/-- Asymmetric Stag-Hunt ordering: each player's first-person payoff
    record is independently Stag-Hunt-ordered.  Reuses the existing
    `StagHuntOrdering` predicate from `Game.lean` for both players. -/
structure AsymStagHuntOrdering (g : AsymGame) : Prop where
  row : StagHuntOrdering g.rowPayoffs
  col : StagHuntOrdering g.colPayoffs

/-! ### Indexing sanity tests

Verify that `asymPayoffRow` reads `rowPayoffs` directly and
`asymPayoffCol` flips to read `colPayoffs` first-person.  All eight
`example`s reduce to `rfl` by the abbrev unfolding plus the `payoff`
match. -/

section IndexingSanity

private def sanityTestGame : AsymGame :=
  { rowPayoffs := { cc := 10, cd := 0, dc := 8,  dd := 5 },
    colPayoffs := { cc := 12, cd := 2, dc := 10, dd := 7 } }

example : asymPayoffRow sanityTestGame .C .C = 10 := rfl
example : asymPayoffRow sanityTestGame .C .D = 0  := rfl
example : asymPayoffRow sanityTestGame .D .C = 8  := rfl
example : asymPayoffRow sanityTestGame .D .D = 5  := rfl

-- Col's payoffs flip the index: at outcome (rowAct=.D, colAct=.C),
-- col plays C while opponent plays D — col's first-person view is
-- (own=.C, opp=.D) = colPayoffs.cd = 2 (col's sucker payoff).
example : asymPayoffCol sanityTestGame .C .C = 12 := rfl
example : asymPayoffCol sanityTestGame .C .D = 10 := rfl  -- col D, opp C → temptation
example : asymPayoffCol sanityTestGame .D .C = 2  := rfl  -- col C, opp D → sucker
example : asymPayoffCol sanityTestGame .D .D = 7  := rfl

end IndexingSanity

/-! ### Weak dominance (asymmetric, both players) -/

/-- Asymmetric weak dominance, ROW player.  Mechanical mirror of
    `wrap_weakly_dominates`; uses only row's StagHunt chain.  By
    `wrap_comm`, both `wrap` invocations produce the same physical
    action — stating both makes the row-vs-col reading explicit. -/
theorem wrap_weakly_dominates_asym_row
    (g : AsymGame) (h : AsymStagHuntOrdering g) (oppAtt : Attestation) :
    asymPayoffRow g (wrap ⟨.C⟩ oppAtt) (wrap oppAtt ⟨.C⟩)
      ≥ asymPayoffRow g (wrap ⟨.D⟩ oppAtt) (wrap oppAtt ⟨.D⟩) := by
  obtain ⟨a⟩ := oppAtt
  cases a
  · -- a = .C: g.rowPayoffs.cc ≥ g.rowPayoffs.dd
    simp [wrap, asymPayoffRow, payoff]
    linarith [h.row.dd_lt_dc, h.row.dc_lt_cc]
  · -- a = .D: g.rowPayoffs.dd ≥ g.rowPayoffs.dd
    simp [wrap, asymPayoffRow, payoff]

/-- Asymmetric weak dominance, COL player.  Statement uses col's view:
    when col attests C and row attests `oppAtt`, col's wrapped action
    is `wrap ⟨.C⟩ oppAtt` and row's is `wrap oppAtt ⟨.C⟩`; col's payoff
    at outcome (rowAct, colAct) is `asymPayoffCol g rowAct colAct`. -/
theorem wrap_weakly_dominates_asym_col
    (g : AsymGame) (h : AsymStagHuntOrdering g) (oppAtt : Attestation) :
    asymPayoffCol g (wrap oppAtt ⟨.C⟩) (wrap ⟨.C⟩ oppAtt)
      ≥ asymPayoffCol g (wrap oppAtt ⟨.D⟩) (wrap ⟨.D⟩ oppAtt) := by
  obtain ⟨a⟩ := oppAtt
  cases a
  · simp [wrap, asymPayoffCol, payoff]
    linarith [h.col.dd_lt_dc, h.col.dc_lt_cc]
  · simp [wrap, asymPayoffCol, payoff]

/-! ### Strict dominance under opponent's commitment (asymmetric) -/

/-- When the opponent commits to C, attesting C **strictly** beats D for ROW. -/
theorem wrap_strict_when_opponent_commits_asym_row
    (g : AsymGame) (h : AsymStagHuntOrdering g) :
    asymPayoffRow g (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > asymPayoffRow g (wrap ⟨.D⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.D⟩) := by
  simp [wrap, asymPayoffRow, payoff]
  linarith [h.row.dd_lt_dc, h.row.dc_lt_cc]

/-- When the opponent commits to C, attesting C **strictly** beats D for COL. -/
theorem wrap_strict_when_opponent_commits_asym_col
    (g : AsymGame) (h : AsymStagHuntOrdering g) :
    asymPayoffCol g (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > asymPayoffCol g (wrap ⟨.C⟩ ⟨.D⟩) (wrap ⟨.D⟩ ⟨.C⟩) := by
  simp [wrap, asymPayoffCol, payoff]
  linarith [h.col.dd_lt_dc, h.col.dc_lt_cc]

/-! ### Pareto-uniqueness of (C, C) (asymmetric, both players) -/

/-- (C, C) is Pareto-undominated for the ROW player in the asymmetric
    wrapped meta-game.  Same case-analysis as `wrap_pareto_unique`,
    using only row's StagHunt chain. -/
theorem wrap_pareto_unique_asym_row
    (g : AsymGame) (h : AsymStagHuntOrdering g) (a b : Attestation)
    (hne : ¬ (a = ⟨.C⟩ ∧ b = ⟨.C⟩)) :
    asymPayoffRow g (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > asymPayoffRow g (wrap a b) (wrap b a) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  cases a
  · cases b
    · exact absurd ⟨rfl, rfl⟩ hne
    · simp [wrap, asymPayoffRow, payoff]
      linarith [h.row.dd_lt_dc, h.row.dc_lt_cc]
  · cases b
    · simp [wrap, asymPayoffRow, payoff]
      linarith [h.row.dd_lt_dc, h.row.dc_lt_cc]
    · simp [wrap, asymPayoffRow, payoff]
      linarith [h.row.dd_lt_dc, h.row.dc_lt_cc]

/-- (C, C) is Pareto-undominated for the COL player. -/
theorem wrap_pareto_unique_asym_col
    (g : AsymGame) (h : AsymStagHuntOrdering g) (a b : Attestation)
    (hne : ¬ (a = ⟨.C⟩ ∧ b = ⟨.C⟩)) :
    asymPayoffCol g (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > asymPayoffCol g (wrap a b) (wrap b a) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  cases a
  · cases b
    · exact absurd ⟨rfl, rfl⟩ hne
    · simp [wrap, asymPayoffCol, payoff]
      linarith [h.col.dd_lt_dc, h.col.dc_lt_cc]
  · cases b
    · simp [wrap, asymPayoffCol, payoff]
      linarith [h.col.dd_lt_dc, h.col.dc_lt_cc]
    · simp [wrap, asymPayoffCol, payoff]
      linarith [h.col.dd_lt_dc, h.col.dc_lt_cc]

/-! ### Coercion: symmetric games are the diagonal subcase -/

/-- Diagonal embedding: any symmetric game is the asymmetric game where
    both players use the same payoff matrix. -/
def SymGame.toAsym (g : SymGame) : AsymGame :=
  { rowPayoffs := g, colPayoffs := g }

/-- Stag-Hunt ordering is preserved under the diagonal embedding. -/
theorem stagHunt_toAsym (g : SymGame) (h : StagHuntOrdering g) :
    AsymStagHuntOrdering g.toAsym :=
  ⟨h, h⟩

/-- Sanity: the symmetric weak-dominance theorem agrees with its
    asymmetric counterpart specialized to the diagonal.  This is the
    statement that "the symmetric development is the diagonal subcase
    of the asymmetric one." -/
example (g : SymGame) (h : StagHuntOrdering g) (oppAtt : Attestation) :
    payoff g (wrap ⟨.C⟩ oppAtt) (wrap oppAtt ⟨.C⟩)
      ≥ payoff g (wrap ⟨.D⟩ oppAtt) (wrap oppAtt ⟨.D⟩) :=
  wrap_weakly_dominates_asym_row g.toAsym (stagHunt_toAsym g h) oppAtt

end VerifiedHandshake
