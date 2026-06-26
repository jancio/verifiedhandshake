import VerifiedHandshake.Game
import VerifiedHandshake.Commitment
import VerifiedHandshake.Theorem
import VerifiedHandshake.Asymmetric
import VerifiedHandshake.TrustedOracle
import VerifiedHandshake.NPlayer
import VerifiedHandshake.NPlayerAsym
import VerifiedHandshake.Incentive

namespace VerifiedHandshake.Examples

open VerifiedHandshake

/-- A concrete Stag-Hunt instance used as the paper's running example:
    mutual cooperation = 10, sucker = 0, defector's bonus = 8, safe = 5. -/
def exampleGame : SymGame :=
  { cc := 10, cd := 0, dc := 8, dd := 5 }

/-- The example game satisfies Stag-Hunt ordering. -/
theorem exampleIsStagHunt : StagHuntOrdering exampleGame := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold exampleGame; linarith)

/-- Sanity-check examples (verifies definitions before the main theorem). -/
example : payoff exampleGame .C .C = 10 := by rfl
example : payoff exampleGame .C .D = 0  := by rfl
example : payoff exampleGame .D .C = 8  := by rfl
example : payoff exampleGame .D .D = 5  := by rfl
example : wrap ⟨.C⟩ ⟨.C⟩ = .C := by rfl
example : wrap ⟨.C⟩ ⟨.D⟩ = .D := by rfl
example : wrap ⟨.D⟩ ⟨.C⟩ = .D := by rfl
example : wrap ⟨.D⟩ ⟨.D⟩ = .D := by rfl

/-- End-to-end usability for `wrap_weakly_dominates` on the running example. -/
example (oppAtt : Attestation) :
    payoff exampleGame (wrap ⟨.C⟩ oppAtt) (wrap oppAtt ⟨.C⟩)
      ≥ payoff exampleGame (wrap ⟨.D⟩ oppAtt) (wrap oppAtt ⟨.D⟩) :=
  wrap_weakly_dominates exampleGame exampleIsStagHunt oppAtt

/-- End-to-end usability for `wrap_strict_when_opponent_commits`. -/
example :
    payoff exampleGame (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > payoff exampleGame (wrap ⟨.D⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.D⟩) :=
  wrap_strict_when_opponent_commits exampleGame exampleIsStagHunt

/-- End-to-end usability for `wrap_pareto_unique`: any non-(C,C) profile
    yields strictly less than the (C,C) payoff.  Demonstrated here for the
    (.D, .D) profile. -/
example :
    payoff exampleGame (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > payoff exampleGame (wrap ⟨.D⟩ ⟨.D⟩) (wrap ⟨.D⟩ ⟨.D⟩) :=
  wrap_pareto_unique exampleGame exampleIsStagHunt ⟨.D⟩ ⟨.D⟩ (by decide)

/-! ### Asymmetric example -/

/-- A concrete asymmetric Stag-Hunt instance: row's payoffs match
    `exampleGame`; col's payoffs are uniformly +2 from row's
    (cc=12, dc=10, dd=7, cd=2) — distinct from row's, both first-person
    Stag-Hunt-ordered. -/
def exampleAsymGame : AsymGame :=
  { rowPayoffs := exampleGame,
    colPayoffs := { cc := 12, cd := 2, dc := 10, dd := 7 } }

theorem exampleIsAsymStagHunt : AsymStagHuntOrdering exampleAsymGame := by
  refine ⟨?_, ?_⟩
  · exact exampleIsStagHunt
  · refine ⟨?_, ?_, ?_⟩ <;> (unfold exampleAsymGame; linarith)

/-- End-to-end usability for `wrap_weakly_dominates_asym_row` on the
    running asymmetric example. -/
example (oppAtt : Attestation) :
    asymPayoffRow exampleAsymGame (wrap ⟨.C⟩ oppAtt) (wrap oppAtt ⟨.C⟩)
      ≥ asymPayoffRow exampleAsymGame (wrap ⟨.D⟩ oppAtt) (wrap oppAtt ⟨.D⟩) :=
  wrap_weakly_dominates_asym_row exampleAsymGame exampleIsAsymStagHunt oppAtt

/-- Col-player counterpart on the same asymmetric example. -/
example (oppAtt : Attestation) :
    asymPayoffCol exampleAsymGame (wrap oppAtt ⟨.C⟩) (wrap ⟨.C⟩ oppAtt)
      ≥ asymPayoffCol exampleAsymGame (wrap oppAtt ⟨.D⟩) (wrap ⟨.D⟩ oppAtt) :=
  wrap_weakly_dominates_asym_col exampleAsymGame exampleIsAsymStagHunt oppAtt

/-- End-to-end usability for `wrap_strict_when_opponent_commits_asym_row`. -/
example :
    asymPayoffRow exampleAsymGame (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > asymPayoffRow exampleAsymGame (wrap ⟨.D⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.D⟩) :=
  wrap_strict_when_opponent_commits_asym_row exampleAsymGame exampleIsAsymStagHunt

/-- End-to-end usability for `wrap_strict_when_opponent_commits_asym_col`. -/
example :
    asymPayoffCol exampleAsymGame (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > asymPayoffCol exampleAsymGame (wrap ⟨.C⟩ ⟨.D⟩) (wrap ⟨.D⟩ ⟨.C⟩) :=
  wrap_strict_when_opponent_commits_asym_col exampleAsymGame exampleIsAsymStagHunt

/-- End-to-end usability for `wrap_pareto_unique_asym_row` on the (.D, .D) profile. -/
example :
    asymPayoffRow exampleAsymGame (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > asymPayoffRow exampleAsymGame (wrap ⟨.D⟩ ⟨.D⟩) (wrap ⟨.D⟩ ⟨.D⟩) :=
  wrap_pareto_unique_asym_row exampleAsymGame exampleIsAsymStagHunt ⟨.D⟩ ⟨.D⟩ (by decide)

/-- End-to-end usability for `wrap_pareto_unique_asym_col` on the (.D, .D) profile. -/
example :
    asymPayoffCol exampleAsymGame (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > asymPayoffCol exampleAsymGame (wrap ⟨.D⟩ ⟨.D⟩) (wrap ⟨.D⟩ ⟨.D⟩) :=
  wrap_pareto_unique_asym_col exampleAsymGame exampleIsAsymStagHunt ⟨.D⟩ ⟨.D⟩ (by decide)

/-! ### Demo: a degenerate `HonestAgent` instance of `TrustedOracle` -/

/-- A degenerate honest-agent universe: an agent IS its action.  `abbrev` (not
    `def`) so `id : HonestAgent → Action` is reducibly typeable during
    elaboration of `cooperate_realized_under_truthful_oracle`. -/
abbrev HonestAgent : Type := Action

instance honestOracle : TrustedOracle HonestAgent id where
  attest a := ⟨a⟩
  truthful _ := rfl

example : (honestOracle.attest .C).action = .C := rfl

/-- End-to-end: with the `honestOracle` instance, two C-intending agents
    realise C through the wrapper. -/
example :
    wrap (honestOracle.attest .C) (honestOracle.attest .C) = .C :=
  cooperate_realized_under_truthful_oracle (Agent := HonestAgent) (intent := id)
    .C .C rfl rfl

/-- End-to-end: the agent-level weak-dominance theorem, instantiated through
    the `honestOracle` instance. -/
example (oppAgent : HonestAgent) :
    payoff exampleGame
        (wrap ⟨.C⟩ (honestOracle.attest oppAgent))
        (wrap (honestOracle.attest oppAgent) ⟨.C⟩)
      ≥ payoff exampleGame
        (wrap ⟨.D⟩ (honestOracle.attest oppAgent))
        (wrap (honestOracle.attest oppAgent) ⟨.D⟩) :=
  wrap_weakly_dominates_agent exampleGame exampleIsStagHunt oppAgent

/-! ### n-player examples

Mirrors the existing 2-player `exampleGame` in count-indexed form
(`SymGameN 2`), plus a 3-player example, an asymmetric n-player example
via the symmetric→asymmetric coercion, and concrete sanity-check examples
that the n-player wrapper agrees with the 2-player wrapper at `n = 2`.
-/

/-- Count-indexed 2-player game isomorphic to `exampleGame (10, 0, 8, 5)`:
    `u .C 0 = 0` (cd, sucker), `u .C 1 = 10` (cc, mutual coop),
    `u .D 0 = 5` (dd, mutual defect), `u .D 1 = 8` (dc, temptation). -/
def exampleGameN2 : SymGameN 2 where
  u a k := match a, k.val with
    | .C, 0 => 0
    | .C, _ => 10
    | .D, 0 => 5
    | .D, _ => 8

theorem exampleGameN2_isStagHunt :
    StagHuntOrderingN (by norm_num : (2 : ℕ) ≤ 2) exampleGameN2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold exampleGameN2; norm_num)

/-- A concrete 3-player Stag-Hunt instance: payoffs at the chain endpoints
    are `(0, 5, 8, 10)` matching the 2-player canonical game; intermediate
    counts (k=1 in `Fin 3`) are unconstrained by `StagHuntOrderingN` so they
    can be set to any value.  We pick the temptation/sucker linear
    interpolation for concreteness. -/
def exampleGameN3 : SymGameN 3 where
  u a k := match a, k.val with
    | .C, 0 => 0
    | .C, 1 => 5    -- intermediate, unconstrained; midway between sucker and coop
    | .C, _ => 10
    | .D, 0 => 5
    | .D, 1 => 6    -- intermediate, unconstrained
    | .D, _ => 8

theorem exampleGameN3_isStagHunt :
    StagHuntOrderingN (by norm_num : (2 : ℕ) ≤ 3) exampleGameN3 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold exampleGameN3; norm_num)

/-- An asymmetric n-player example via the symmetric→asymmetric coercion.
    Genuinely asymmetric (player-specific) examples are out of scope here;
    this exhibits the existence of an inhabited `AsymGameN 3`. -/
def exampleAsymGameN3 : AsymGameN 3 := symGameN_toAsym exampleGameN3

theorem exampleAsymGameN3_isStagHunt :
    AsymStagHuntOrderingN (by norm_num : (2 : ℕ) ≤ 3) exampleAsymGameN3 :=
  stagHuntN_toAsym _ exampleGameN3 exampleGameN3_isStagHunt

/-! Sanity checks at `n = 2` (the n-player wrapper agrees with the 2-player
    wrapper for concrete attestation profiles). -/

example : wrapN (fun _ : Fin 2 => (⟨.C⟩ : Attestation)) = .C := by decide
example : wrapN (fun _ : Fin 2 => (⟨.D⟩ : Attestation)) = .D := by decide
example : wrapN (fun i : Fin 2 => if i = 0 then ⟨.C⟩ else ⟨.D⟩) = .D := by decide
example : wrapN (fun i : Fin 2 => if i = 0 then ⟨.D⟩ else ⟨.C⟩) = .D := by decide

example : wrapN (fun _ : Fin 3 => (⟨.C⟩ : Attestation)) = .C := by decide
example : wrapN (fun _ : Fin 3 => (⟨.D⟩ : Attestation)) = .D := by decide

/-! End-to-end usability for n-player theorems on the running example. -/

example (othersAtt : Fin 3 → Attestation) :
    payoffN_wrapped exampleGameN3 0
        (Function.update othersAtt 0 ⟨.C⟩)
      ≥ payoffN_wrapped exampleGameN3 0
        (Function.update othersAtt 0 ⟨.D⟩) :=
  wrapN_weakly_dominates (by norm_num) exampleGameN3 exampleGameN3_isStagHunt 0
    othersAtt

/-! ### 2-player ↪ n-player lift sanity checks -/

/-- The diagonal lift `SymGame.toSymGameN` reproduces `exampleGameN2`'s
    payoff cells exactly (the canonical 2-player game lifted is
    isomorphic to the count-indexed game). -/
example : exampleGame.toSymGameN.u .C 0 = exampleGameN2.u .C 0 := by decide
example : exampleGame.toSymGameN.u .C 1 = exampleGameN2.u .C 1 := by decide
example : exampleGame.toSymGameN.u .D 0 = exampleGameN2.u .D 0 := by decide
example : exampleGame.toSymGameN.u .D 1 = exampleGameN2.u .D 1 := by decide

/-- The asymmetric lift `AsymGame.toAsymGameN` produces a well-typed
    `AsymGameN 2` and correctly delegates row's payoff to `g.rowPayoffs`
    and col's payoff to `g.colPayoffs` (with col's argument flipping). -/
example : exampleAsymGame.toAsymGameN.payoff 0 (fun _ => .C) =
          exampleGame.cc := by decide
example : exampleAsymGame.toAsymGameN.payoff 1 (fun _ => .C) = 12 := by decide
  -- exampleAsymGame.colPayoffs.cc = 12 (per Examples.lean asymmetric example)

/-- Stag-Hunt ordering preserves under both lifts. -/
example : StagHuntOrderingN (by norm_num : (2 : ℕ) ≤ 2) exampleGame.toSymGameN :=
  stagHuntOrdering_toN exampleGame exampleIsStagHunt

example : AsymStagHuntOrderingN (by norm_num : (2 : ℕ) ≤ 2)
            exampleAsymGame.toAsymGameN :=
  asymStagHuntOrdering_toN exampleAsymGame exampleIsAsymStagHunt

example (atts : Fin 3 → Attestation)
    (hne : ¬ ∀ i, (atts i).action = .C) :
    payoffN_wrapped exampleGameN3 0 (fun _ => ⟨.C⟩)
      > payoffN_wrapped exampleGameN3 0 atts :=
  wrapN_pareto_unique (by norm_num) exampleGameN3 exampleGameN3_isStagHunt 0 atts hne

/-! ### ε-incentive: end-to-end usability sanity check.

Concrete instantiation of `wrapN_strictly_dominates_asym_eps` at n=3 with
ε=1 on the example asymmetric game: attesting `.C` strictly dominates `.D`
when the other two players both attest `.D` — closing the indifference
branch where weak dominance returned only `=`. -/

example :
    asymPayoffN_wrapped_eps exampleAsymGameN3 (1 : ℚ) 0
        (Function.update (fun _ => (⟨.D⟩ : Attestation)) 0 ⟨.C⟩)
      > asymPayoffN_wrapped_eps exampleAsymGameN3 (1 : ℚ) 0
        (Function.update (fun _ => (⟨.D⟩ : Attestation)) 0 ⟨.D⟩) :=
  wrapN_strictly_dominates_asym_eps (by norm_num) exampleAsymGameN3
    exampleAsymGameN3_isStagHunt 1 (by norm_num) 0 (fun _ => ⟨.D⟩)

end VerifiedHandshake.Examples
