import VerifiedHandshake.Game
import VerifiedHandshake.Commitment
import VerifiedHandshake.TrustedOracle

namespace VerifiedHandshake

/-! ### A non-degenerate `TrustedOracle` instance over a toy transaction model

The `HonestAgent` instance in `Examples.lean` collapses agents and actions
(`HonestAgent := Action`), so its `truthful` proof is a literal identity.
This file ships an alternative whose `Agent` type carries data beyond the
action — a `sender` identifier alongside the intended action — exemplifying
the smart-contract / deterministic-chain deployment surface in its simplest
possible form.  The truthfulness proof remains by structure projection
(reflecting the modelling assumption that the chain forwards intent
faithfully); this should be read as a worked example,
not as a proof that any particular chain implementation is trustworthy. -/

/-- A toy transaction model: a `sender` identifier (e.g., wallet address)
    and the `intended` action the sender is committing to. -/
structure Transaction where
  sender : Nat
  intended : Action
deriving DecidableEq, Repr

/-- The deterministic-chain trust model: a deterministic execution
    environment that simply forwards the sender's intended action as the
    attested action.  The truthfulness witness is `rfl` because
    `Attestation.action ⟨t.intended⟩` reduces definitionally to
    `Transaction.intended t` (chain determinism is the discharge
    obligation, assumed at the deployment surface). -/
instance deterministicChainOracle :
    TrustedOracle Transaction Transaction.intended where
  attest t := ⟨t.intended⟩
  truthful _ := rfl

example : (deterministicChainOracle.attest ⟨0, .C⟩).action = .C := rfl
example : (deterministicChainOracle.attest ⟨1, .D⟩).action = .D := rfl

/-- End-to-end: under the deterministic-chain instance, two C-intending
    transactions realise C through the wrapper.  Compare to the analogous
    `HonestAgent` example in `Examples.lean`: the proof obligations have
    the same shape, but `Transaction` carries a `sender` identifier that
    `HonestAgent` collapses with the action. -/
example :
    wrap (deterministicChainOracle.attest ⟨0, .C⟩)
         (deterministicChainOracle.attest ⟨1, .C⟩) = .C :=
  cooperate_realized_under_truthful_oracle
    (Agent := Transaction) (intent := Transaction.intended)
    ⟨0, .C⟩ ⟨1, .C⟩ rfl rfl

/-- End-to-end: the agent-level weak-dominance theorem on a Transaction
    agent, generic over the underlying Stag-Hunt game. -/
example (g : SymGame) (h : StagHuntOrdering g) (oppTx : Transaction) :
    payoff g (wrap ⟨.C⟩ (deterministicChainOracle.attest oppTx))
             (wrap (deterministicChainOracle.attest oppTx) ⟨.C⟩)
      ≥ payoff g (wrap ⟨.D⟩ (deterministicChainOracle.attest oppTx))
                 (wrap (deterministicChainOracle.attest oppTx) ⟨.D⟩) :=
  wrap_weakly_dominates_agent g h oppTx

/-! ### Counterexample: a non-truthful "lying" attestation function

Demonstrates that `TrustedOracle.truthful` is non-vacuous.  We define an
attestation function that LOOKS like it could power a `TrustedOracle`
instance but cannot: it always emits `⟨.D⟩` regardless of the sender's
intent.  Note: the lying function takes a full `Transaction` argument
on purpose — to show that a deployment can ignore rich agent data and
still fail the truthfulness obligation, not because the obligation
requires rich data. -/

/-- A "lying" attestation function: emits `⟨.D⟩` for every transaction,
    ignoring the sender's intended action.  *Not* declared as an instance. -/
def lyingAttest (_ : Transaction) : Attestation := ⟨.D⟩

/-- The lying attestation cannot be packaged as a `TrustedOracle` instance:
    there exists a transaction (intended `.C`) for which
    `(lyingAttest t).action ≠ Transaction.intended t`. -/
theorem lyingAttest_not_truthful :
    ¬ (∀ t : Transaction, (lyingAttest t).action = Transaction.intended t) := by
  intro h
  nomatch h ⟨0, .C⟩

/-! ### Counterexample: n-player lying attestation

Mirrors `lyingAttest_not_truthful` for the n-player setting: an attestation
function indexed by `Fin n` that ignores both transaction intent and index.
Demonstrates the n-player oracle obligation is non-vacuous. -/

/-- The n-player 'always-defect' attestation function (ignores intent and
    index). -/
def lyingAttestN (n : ℕ) : Transaction → Fin n → Attestation :=
  fun _ _ => ⟨.D⟩

/-- The n-player lying attestation cannot serve as a per-agent
    `TrustedOracle`-compatible attestation function: there exists a
    transaction (intended `.C`) and an index for which the attestation's
    action does not match `Transaction.intended`.  Mirrors
    `lyingAttest_not_truthful` (uses `nomatch`; axiom-free).  Note:
    `Transaction` has TWO fields (`sender : Nat`, `intended : Action`), so
    the anonymous constructor needs both: `⟨0, .C⟩`. -/
theorem lyingAttest_n_not_truthful (n : ℕ) (hn : 1 ≤ n) :
    ¬ (∀ (t : Transaction) (i : Fin n),
        (lyingAttestN n t i).action = Transaction.intended t) := by
  intro hall
  nomatch hall ⟨0, .C⟩ ⟨0, hn⟩

end VerifiedHandshake
