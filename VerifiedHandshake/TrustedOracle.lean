import VerifiedHandshake.Game
import VerifiedHandshake.Commitment
import VerifiedHandshake.Theorem

namespace VerifiedHandshake

/-- Trust-model formalization: an oracle that publishes an agent's intended
    action truthfully as a binding `Attestation`.  The `truthful` field is the
    discharge obligation that every concrete deployment (smart contract, TEE,
    DID/VC) must supply.  Parameterised over both the abstract `Agent` carrier
    and the `intent : Agent → Action` map, so a deployment instantiates both. -/
class TrustedOracle (Agent : Type) (intent : Agent → Action) where
  attest : Agent → Attestation
  truthful : ∀ a, (attest a).action = intent a

/-- Agent-conditioned weak dominance: a thin lift of `wrap_weakly_dominates`
    that lets callers reason at the `Agent` level via `oracle.attest`.  The
    statement holds for any opponent attestation, so it does not require the
    `truthful` predicate; kept for API uniformity with the other agent-level
    theorems below. -/
theorem wrap_weakly_dominates_agent
    (g : SymGame) (h : StagHuntOrdering g)
    {Agent : Type} {intent : Agent → Action} [oracle : TrustedOracle Agent intent]
    (oppAgent : Agent) :
    payoff g (wrap ⟨.C⟩ (oracle.attest oppAgent)) (wrap (oracle.attest oppAgent) ⟨.C⟩)
      ≥ payoff g (wrap ⟨.D⟩ (oracle.attest oppAgent)) (wrap (oracle.attest oppAgent) ⟨.D⟩) :=
  wrap_weakly_dominates g h (oracle.attest oppAgent)

/-- Agent-conditioned Pareto-uniqueness: under a truthful oracle, any non-(C,C)
    *intent* profile yields strictly less than the (C,C) payoff.
    Truthfulness is used to bridge the intent-level hypothesis `hne` to the
    attestation-level hypothesis required by `wrap_pareto_unique`. -/
theorem wrap_pareto_unique_agent
    (g : SymGame) (h : StagHuntOrdering g)
    {Agent : Type} {intent : Agent → Action} [oracle : TrustedOracle Agent intent]
    (a b : Agent) (hne : ¬ (intent a = .C ∧ intent b = .C)) :
    payoff g (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > payoff g (wrap (oracle.attest a) (oracle.attest b))
                 (wrap (oracle.attest b) (oracle.attest a)) := by
  apply wrap_pareto_unique g h
  intro ⟨ha, hb⟩  -- ha : oracle.attest a = ⟨.C⟩, hb : oracle.attest b = ⟨.C⟩
  apply hne
  refine ⟨?_, ?_⟩
  · -- goal: intent a = .C
    have h1 : (oracle.attest a).action = .C := by rw [ha]
    exact (oracle.truthful a).symm.trans h1
  · -- goal: intent b = .C
    have h2 : (oracle.attest b).action = .C := by rw [hb]
    exact (oracle.truthful b).symm.trans h2

/-- Capstone: under a truthful oracle, if both agents intend C, the wrapper
    realises C — i.e., truthfulness lifts intent-level cooperation to
    attestation-level cooperation.  This is the theorem that productively
    USES the `truthful` field. -/
theorem cooperate_realized_under_truthful_oracle
    {Agent : Type} {intent : Agent → Action} [oracle : TrustedOracle Agent intent]
    (a b : Agent) (ha : intent a = .C) (hb : intent b = .C) :
    wrap (oracle.attest a) (oracle.attest b) = .C := by
  have ha' : (oracle.attest a).action = .C := (oracle.truthful a).trans ha
  have hb' : (oracle.attest b).action = .C := (oracle.truthful b).trans hb
  unfold wrap
  rw [ha', hb']

end VerifiedHandshake
