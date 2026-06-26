import VerifiedHandshake.NPlayerAsym
import VerifiedHandshake.NPlayer
import VerifiedHandshake.Theorem
import VerifiedHandshake.Asymmetric

/-! # ε-incentive layer for strict dominance

This module strengthens the wrapped Stag-Hunt dominance results from *weak*
to *strict* by introducing an external bonus `ε > 0` payable to any agent
who attests `.C`.  Operational sources for `ε` (regulatory carrot, gas
refund, reputation token) live at the deployment surface and are not
formalized here; the layer's contribution is the strategic-incentive
theorem that combines the existing weak-dominance result with `ε > 0` to
yield strict dominance everywhere — including the indifference branch
where the opponent does not commit, which weak dominance leaves as `=`.

The ε-bonus is keyed on *attestation* (`(atts i).action = .C`), not on
realized cooperation (`wrapN atts = .C`).  An agent therefore receives ε
for publicly attesting C even if mutual cooperation is not realized;
operational mechanisms must couple the attestation reward with off-chain
verification of actual cooperation outcomes (deployment concern, not
formal-verification concern).

The agent-level theorems are oracle-agnostic: the dominance result does
not use the `oracle.truthful` predicate (`truthful` is
used only in Pareto/capstone results in `TrustedOracle.lean`).

This layer is parameterised over
the existing unification lattice — the master theorem lives at the
n-player asymmetric layer; symmetric n-player and 2-player variants
follow as direct consequences.
-/

namespace VerifiedHandshake

/-! ## ε-incentive payoff helpers -/

/-- ε-incentive payoff (asymmetric n-player).  Adds bonus `ε` to player
    `i`'s base wrapped payoff iff player `i` attests `.C`. -/
def asymPayoffN_wrapped_eps {n : ℕ} (g : AsymGameN n) (ε : ℚ)
    (i : Fin n) (atts : Fin n → Attestation) : ℚ :=
  asymPayoffN_wrapped g i atts + (if (atts i).action = .C then ε else 0)

/-- ε-incentive payoff (symmetric n-player).  Mirrors `payoffN_wrapped`
    plus the same `+ε`-on-attest-C bonus.  Distinct from
    `asymPayoffN_wrapped_eps` only in the underlying base payoff. -/
def payoffN_wrapped_eps {n : ℕ} (g : SymGameN n) (ε : ℚ)
    (me : Fin n) (atts : Fin n → Attestation) : ℚ :=
  payoffN_wrapped g me atts + (if (atts me).action = .C then ε else 0)

/-! ## Master strict-dominance theorem (n-player asymmetric) -/

/-- Strict dominance under an ε-incentive: for any opponent attestation
    profile and any `ε > 0`, attesting `.C` is *strictly* better than
    attesting `.D` for every player.  Removes the
    indifference gap that arose from the `oppAtt = .D` branch of weak
    dominance, where weak dominance returned only `=`.  Combines
    `wrapN_weakly_dominates_asym` (`base_C ≥ base_D`) with `ε > 0`. -/
theorem wrapN_strictly_dominates_asym_eps {n : ℕ} (hn : 2 ≤ n)
    (g : AsymGameN n) (h : AsymStagHuntOrderingN hn g)
    (ε : ℚ) (hε : 0 < ε)
    (i : Fin n) (othersAtt : Fin n → Attestation) :
    asymPayoffN_wrapped_eps g ε i (Function.update othersAtt i ⟨.C⟩)
      > asymPayoffN_wrapped_eps g ε i (Function.update othersAtt i ⟨.D⟩) := by
  unfold asymPayoffN_wrapped_eps
  have hweak := wrapN_weakly_dominates_asym hn g h i othersAtt
  simp [Function.update_self]
  linarith

/-! ## Agent-level strict-dominance lifts (TrustedOracle integration) -/

/-- Agent-level asymmetric n-player strict dominance under a trusted
    oracle.  Note: the proof does *not* use the `oracle.truthful`
    predicate — truthfulness is needed only for intent-to-action bridging
    in Pareto-uniqueness (per `TrustedOracle.lean`).  The typeclass
    instance is required only to construct attestations via
    `oracle.attest`. -/
theorem wrapN_strictly_dominates_asym_eps_agent {n : ℕ} (hn : 2 ≤ n)
    (g : AsymGameN n) (h : AsymStagHuntOrderingN hn g)
    (ε : ℚ) (hε : 0 < ε)
    {Agent : Type} {intent : Agent → Action}
    [oracle : TrustedOracle Agent intent]
    (i : Fin n) (otherAgents : Fin n → Agent) :
    asymPayoffN_wrapped_eps g ε i
        (Function.update (fun j => oracle.attest (otherAgents j)) i ⟨.C⟩)
      > asymPayoffN_wrapped_eps g ε i
        (Function.update (fun j => oracle.attest (otherAgents j)) i ⟨.D⟩) :=
  wrapN_strictly_dominates_asym_eps hn g h ε hε i _

/-! ## n-player symmetric corollary -/

/-- n-player symmetric strict dominance under ε-incentive.  Mirrors the
    asymmetric master theorem; uses `payoffN_wrapped_eps` (parallel
    helper at the symmetric layer) and the symmetric weak-dominance
    theorem. -/
theorem wrapN_strictly_dominates_eps {n : ℕ} (hn : 2 ≤ n)
    (g : SymGameN n) (h : StagHuntOrderingN hn g)
    (ε : ℚ) (hε : 0 < ε)
    (me : Fin n) (othersAtt : Fin n → Attestation) :
    payoffN_wrapped_eps g ε me (Function.update othersAtt me ⟨.C⟩)
      > payoffN_wrapped_eps g ε me (Function.update othersAtt me ⟨.D⟩) := by
  unfold payoffN_wrapped_eps
  have hweak := wrapN_weakly_dominates hn g h me othersAtt
  simp [Function.update_self]
  linarith

/-- Agent-level n-player symmetric strict dominance under ε-incentive. -/
theorem wrapN_strictly_dominates_eps_agent {n : ℕ} (hn : 2 ≤ n)
    (g : SymGameN n) (h : StagHuntOrderingN hn g)
    (ε : ℚ) (hε : 0 < ε)
    {Agent : Type} {intent : Agent → Action}
    [oracle : TrustedOracle Agent intent]
    (me : Fin n) (otherAgents : Fin n → Agent) :
    payoffN_wrapped_eps g ε me
        (Function.update (fun j => oracle.attest (otherAgents j)) me ⟨.C⟩)
      > payoffN_wrapped_eps g ε me
        (Function.update (fun j => oracle.attest (otherAgents j)) me ⟨.D⟩) :=
  wrapN_strictly_dominates_eps hn g h ε hε me _

/-! ## 2-player corollaries (direct from 2-player weak-dominance)

The 2-player layer keeps the existing aesthetic of `payoff` / `asymPayoffRow`
/ `asymPayoffCol` plus an explicit `+ ε`, rather than introducing a 2-player
ε-helper.  Each corollary follows from the corresponding 2-player weak
dominance theorem combined with `ε > 0`.  Naming note: these are *not*
named `_via_n` because the proof goes directly through the 2-player base
theorem (e.g., `wrap_weakly_dominates`), not through the n-player master
theorem at `n = 2`.  See the existing `wrap_*_via_n` theorems in
`NPlayerAsym.lean` for the actual n-player-derived 2-player corollaries. -/

/-- 2-player symmetric strict dominance under ε-incentive.  Distinct from
    `wrap_strict_when_opponent_commits` (which is strict only when the
    opponent attests `.C`): this result holds for *every* opponent
    attestation given `ε > 0`. -/
theorem wrap_strictly_dominates_eps
    (g : SymGame) (h : StagHuntOrdering g)
    (ε : ℚ) (hε : 0 < ε) (oppAtt : Attestation) :
    payoff g (wrap ⟨.C⟩ oppAtt) (wrap oppAtt ⟨.C⟩) + ε
      > payoff g (wrap ⟨.D⟩ oppAtt) (wrap oppAtt ⟨.D⟩) := by
  have hweak := wrap_weakly_dominates g h oppAtt
  linarith

/-- 2-player asymmetric strict dominance for the row player. -/
theorem wrap_strictly_dominates_asym_row_eps
    (g : AsymGame) (h : AsymStagHuntOrdering g)
    (ε : ℚ) (hε : 0 < ε) (oppAtt : Attestation) :
    asymPayoffRow g (wrap ⟨.C⟩ oppAtt) (wrap oppAtt ⟨.C⟩) + ε
      > asymPayoffRow g (wrap ⟨.D⟩ oppAtt) (wrap oppAtt ⟨.D⟩) := by
  have hweak := wrap_weakly_dominates_asym_row g h oppAtt
  linarith

/-- 2-player asymmetric strict dominance for the column player.  Argument
    order on `asymPayoffCol` (`(wrap oppAtt ⟨.C⟩) (wrap ⟨.C⟩ oppAtt)`)
    matches the existing `wrap_weakly_dominates_asym_col` signature in
    `Asymmetric.lean:89–97`. -/
theorem wrap_strictly_dominates_asym_col_eps
    (g : AsymGame) (h : AsymStagHuntOrdering g)
    (ε : ℚ) (hε : 0 < ε) (oppAtt : Attestation) :
    asymPayoffCol g (wrap oppAtt ⟨.C⟩) (wrap ⟨.C⟩ oppAtt) + ε
      > asymPayoffCol g (wrap oppAtt ⟨.D⟩) (wrap ⟨.D⟩ oppAtt) := by
  have hweak := wrap_weakly_dominates_asym_col g h oppAtt
  linarith

end VerifiedHandshake
