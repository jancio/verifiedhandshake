import Mathlib.Tactic.Linarith
import VerifiedHandshake.Game
import VerifiedHandshake.Commitment

namespace VerifiedHandshake

/-- Wrapper commutativity: `wrap a b = wrap b a`.  Proof unpacks both
    attestations and case-splits the four `Action × Action` combinations. -/
theorem wrap_comm (a b : Attestation) : wrap a b = wrap b a := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  cases a <;> cases b <;> rfl

/-- Wrapper returns `.C` iff both attestations carry `.C` in their `.action`
    field. -/
theorem wrap_eq_C_iff (a b : Attestation) :
    wrap a b = .C ↔ a.action = .C ∧ b.action = .C := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  cases a <;> cases b <;> simp [wrap]

/-- Attesting C weakly dominates attesting D under the wrapper, for any
    Stag-Hunt-ordered symmetric 2×2 game.  Statement is for the row player;
    by `wrap_comm` and the symmetric payoff structure, the column player's
    claim is the same statement (with their `oppAtt` ranging over the same
    set of attestations). -/
theorem wrap_weakly_dominates
    (g : SymGame) (h : StagHuntOrdering g) (oppAtt : Attestation) :
    payoff g (wrap ⟨.C⟩ oppAtt) (wrap oppAtt ⟨.C⟩)
      ≥ payoff g (wrap ⟨.D⟩ oppAtt) (wrap oppAtt ⟨.D⟩) := by
  obtain ⟨a⟩ := oppAtt
  cases a
  · -- a = .C: g.cc ≥ g.dd via g.dd < g.dc < g.cc
    simp [wrap, payoff]
    linarith [h.dd_lt_dc, h.dc_lt_cc]
  · -- a = .D: g.dd ≥ g.dd
    simp [wrap, payoff]

/-- When the opponent commits to C, attesting C **strictly** beats attesting D. -/
theorem wrap_strict_when_opponent_commits
    (g : SymGame) (h : StagHuntOrdering g) :
    payoff g (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > payoff g (wrap ⟨.D⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.D⟩) := by
  simp [wrap, payoff]
  linarith [h.dd_lt_dc, h.dc_lt_cc]

/-- (C, C) is the unique Pareto-undominated Nash equilibrium of the wrapped
    meta-game: for any attestation profile other than (⟨.C⟩, ⟨.C⟩), the row
    player's payoff is strictly less than the (C, C) payoff. -/
theorem wrap_pareto_unique
    (g : SymGame) (h : StagHuntOrdering g) (a b : Attestation)
    (hne : ¬ (a = ⟨.C⟩ ∧ b = ⟨.C⟩)) :
    payoff g (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩) > payoff g (wrap a b) (wrap b a) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  cases a
  · cases b
    · -- (.C, .C): contradicts hne
      exact absurd ⟨rfl, rfl⟩ hne
    · -- (.C, .D)
      simp [wrap, payoff]
      linarith [h.dd_lt_dc, h.dc_lt_cc]
  · cases b
    · -- (.D, .C)
      simp [wrap, payoff]
      linarith [h.dd_lt_dc, h.dc_lt_cc]
    · -- (.D, .D)
      simp [wrap, payoff]
      linarith [h.dd_lt_dc, h.dc_lt_cc]

end VerifiedHandshake
