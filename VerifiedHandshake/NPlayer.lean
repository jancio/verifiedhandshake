/-
NPlayer.lean — n-player generalization of the Verified Handshake.

Extends the symmetric 2-player development in `Theorem.lean` to arbitrary
`n ≥ 2`.  The wrapper `wrapN` outputs `.C` iff every attestation carries `.C`,
generalizing the binary `wrap` from `Commitment.lean`.

The wrapper is permutation-invariant by construction: its output depends only
on the proposition `∀ i, (atts i).action = .C`, which is invariant under
reindexing of `Fin n`.  Downstream proofs use `wrapN_eq_C_iff` (axiom-free) for
the existential characterization, and `wrapN_comm` (axiom dep: `Quot.sound`)
for the explicit `wrapN (atts ∘ σ) = wrapN atts` permutation theorem under
`σ : Equiv.Perm (Fin n)`.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Function.Basic
import VerifiedHandshake.Game
import VerifiedHandshake.Commitment
import VerifiedHandshake.TrustedOracle

namespace VerifiedHandshake

/-- n-player symmetric game.  `u myAction k` is the payoff to a player who
    plays `myAction` when k of the other n-1 players cooperated.
    Index `k : Fin n` has *exactly n values* (0, 1, ..., n-1) — one for each
    possible cooperator-count among the n-1 others.  For n=2, this collapses
    isomorphically to the existing `SymGame`:
    `u .C 0 ↔ g.cd`; `u .C 1 ↔ g.cc`; `u .D 0 ↔ g.dd`; `u .D 1 ↔ g.dc`. -/
structure SymGameN (n : ℕ) where
  u : Action → Fin n → ℚ
-- Note: no `deriving Repr` because the field is a function (Repr cannot
-- auto-derive on `Action → Fin n → ℚ`).  If a Repr instance is needed
-- downstream, supply it manually for specific concrete `n`.

/-- Stag-Hunt ordering at the endpoints (count = 0 and count = n-1).  For
    `n = 2` this is the existing 2-player chain.  We do *not* impose
    monotonicity on intermediate counts — the wrapper collapses to
    `{all-C, all-D}` so intermediate values are irrelevant for the
    wrapper-induced dominance proof. -/
structure StagHuntOrderingN {n : ℕ} (hn : 2 ≤ n) (g : SymGameN n) : Prop where
  cd_lt_dd : g.u .C ⟨0, Nat.lt_of_lt_of_le (by norm_num) hn⟩
           < g.u .D ⟨0, Nat.lt_of_lt_of_le (by norm_num) hn⟩
  dd_lt_dc : g.u .D ⟨0, Nat.lt_of_lt_of_le (by norm_num) hn⟩
           < g.u .D ⟨n-1, by omega⟩
  dc_lt_cc : g.u .D ⟨n-1, by omega⟩ < g.u .C ⟨n-1, by omega⟩

/-- The n-player wrapper.  Outputs `.C` iff every attestation carries `.C`.
    Decidability of the universal quantifier follows automatically from
    `Fintype (Fin n)` + `DecidableEq Action` via
    `Fintype.decidableForallFintype`. -/
def wrapN {n : ℕ} (atts : Fin n → Attestation) : Action :=
  if ∀ i, (atts i).action = .C then .C else .D

/-- Player `me`'s realized payoff in the wrapped game.  The wrapper outputs
    a single action shared by all players, so the count reduces to either
    `n-1` (everyone cooperated) or `0` (someone defected, all play D).
    `me : Fin n` already implies `n ≥ 1`, so no explicit `hn` parameter is
    needed.  `me` is otherwise unused in the symmetric body (every player
    gets the same payoff under all-C / all-D); it is carried for API parity
    with `asymPayoffN_wrapped` (which DOES depend on `i`).
    Not `noncomputable` — `wrapN` is an `if`-expression with decidable
    predicate, so this `match` reduces concretely. -/
def payoffN_wrapped {n : ℕ} (g : SymGameN n)
    (me : Fin n) (atts : Fin n → Attestation) : ℚ :=
  match wrapN atts with
  | .C => g.u .C ⟨n-1, by have := me.isLt; omega⟩  -- all cooperated
  | .D => g.u .D ⟨0, by have := me.isLt; omega⟩    -- all defected

/-- Wrapper returns `.C` iff every attestation carries `.C` in `.action`. -/
@[simp] theorem wrapN_eq_C_iff {n : ℕ} (atts : Fin n → Attestation) :
    wrapN atts = .C ↔ ∀ i, (atts i).action = .C := by
  unfold wrapN
  refine ⟨fun heq => ?_, fun h => if_pos h⟩
  by_contra hne
  rw [if_neg hne] at heq
  exact Action.noConfusion heq

/-- Permutation invariance: `wrapN` depends only on the set of attestations,
    not their order.  Provable directly from `wrapN_eq_C_iff` because the
    universal quantifier `∀ i, P i` is permutation-invariant (parallel to
    the 2-player `wrap_comm`). -/
theorem wrapN_comm {n : ℕ} (atts : Fin n → Attestation) (σ : Equiv.Perm (Fin n)) :
    wrapN (atts ∘ σ) = wrapN atts := by
  -- The condition `∀ i, (atts i).action = .C` is permutation-invariant.
  have hEq : (∀ i, ((atts ∘ σ) i).action = .C) ↔ (∀ i, (atts i).action = .C) := by
    constructor
    · intro h i
      have := h (σ.symm i)
      simpa [Function.comp, Equiv.apply_symm_apply] using this
    · intro h i; exact h (σ i)
  by_cases hC : ∀ i, (atts i).action = .C
  · rw [(wrapN_eq_C_iff atts).mpr hC,
        (wrapN_eq_C_iff (atts ∘ σ)).mpr (hEq.mpr hC)]
  · have h1 : wrapN (atts ∘ σ) ≠ .C := fun heq =>
      hC (hEq.mp ((wrapN_eq_C_iff _).mp heq))
    have h2 : wrapN atts ≠ .C := fun heq =>
      hC ((wrapN_eq_C_iff _).mp heq)
    have action_ne_C : ∀ a : Action, a ≠ .C → a = .D
      | .C, h => absurd rfl h
      | .D, _ => rfl
    rw [action_ne_C _ h1, action_ne_C _ h2]

/-- Attesting C weakly dominates attesting D under the wrapper, for any
    Stag-Hunt-ordered n-player symmetric game.  Statement: holding all other
    attestations fixed, `me`'s payoff under attesting `.C` is at least as
    high as under attesting `.D`. -/
theorem wrapN_weakly_dominates {n : ℕ} (hn : 2 ≤ n)
    (g : SymGameN n) (h : StagHuntOrderingN hn g)
    (me : Fin n) (othersAtt : Fin n → Attestation) :
    payoffN_wrapped g me (Function.update othersAtt me ⟨.C⟩)
      ≥ payoffN_wrapped g me (Function.update othersAtt me ⟨.D⟩) := by
  -- Case on whether all OTHER players attest C.
  by_cases hC : ∀ j, j ≠ me → (othersAtt j).action = .C
  · -- C-branch: with me=.C, wrapN = .C ⇒ payoff = u .C (n-1).
    --           with me=.D, wrapN = .D ⇒ payoff = u .D 0.
    -- Need: u .C (n-1) ≥ u .D 0, follows from the chain.
    have hWrapC : wrapN (Function.update othersAtt me ⟨.C⟩) = .C := by
      rw [wrapN_eq_C_iff]
      intro j
      by_cases hj : j = me
      · rw [hj]; simp [Function.update_self]
      · rw [Function.update_of_ne hj]; exact hC j hj
    have hWrapD : wrapN (Function.update othersAtt me ⟨.D⟩) = .D := by
      unfold wrapN
      apply if_neg
      intro hAll
      have : (Function.update othersAtt me ⟨.D⟩ me).action = .C := hAll me
      rw [Function.update_self] at this
      exact Action.noConfusion this
    simp only [payoffN_wrapped, hWrapC, hWrapD]
    linarith [h.dd_lt_dc, h.dc_lt_cc]
  · -- D-branch: at least one other attests not-C, so wrapN = .D for both.
    push Not at hC
    obtain ⟨j, hjne, hjnC⟩ := hC
    have hWrapC : wrapN (Function.update othersAtt me ⟨.C⟩) = .D := by
      unfold wrapN
      apply if_neg
      intro hAll
      have hjC : (Function.update othersAtt me ⟨.C⟩ j).action = .C := hAll j
      rw [Function.update_of_ne hjne] at hjC
      exact hjnC hjC
    have hWrapD : wrapN (Function.update othersAtt me ⟨.D⟩) = .D := by
      unfold wrapN
      apply if_neg
      intro hAll
      have hjC : (Function.update othersAtt me ⟨.D⟩ j).action = .C := hAll j
      rw [Function.update_of_ne hjne] at hjC
      exact hjnC hjC
    simp only [payoffN_wrapped, hWrapC, hWrapD]
    -- Both sides reduce to `g.u .D ⟨0, _⟩`; reflexivity closes it.
    exact le_refl _

/-- When all opponents commit to C, attesting C strictly beats attesting D. -/
theorem wrapN_strict_when_others_commit {n : ℕ} (hn : 2 ≤ n)
    (g : SymGameN n) (h : StagHuntOrderingN hn g) (me : Fin n)
    (othersAtt : Fin n → Attestation)
    (hOthersC : ∀ j, j ≠ me → (othersAtt j).action = .C) :
    payoffN_wrapped g me (Function.update othersAtt me ⟨.C⟩)
      > payoffN_wrapped g me (Function.update othersAtt me ⟨.D⟩) := by
  have hWrapC : wrapN (Function.update othersAtt me ⟨.C⟩) = .C := by
    rw [wrapN_eq_C_iff]
    intro j
    by_cases hj : j = me
    · rw [hj]; simp [Function.update_self]
    · rw [Function.update_of_ne hj]; exact hOthersC j hj
  have hWrapD : wrapN (Function.update othersAtt me ⟨.D⟩) = .D := by
    unfold wrapN
    apply if_neg
    intro hAll
    have : (Function.update othersAtt me ⟨.D⟩ me).action = .C := hAll me
    rw [Function.update_self] at this
    exact Action.noConfusion this
  simp only [payoffN_wrapped, hWrapC, hWrapD]
  linarith [h.dd_lt_dc, h.dc_lt_cc]

/-- All-C is the unique Pareto-undominated outcome of the wrapped game.
    For any attestation profile that is not all-C, the all-C profile yields
    strictly more payoff. -/
theorem wrapN_pareto_unique {n : ℕ} (hn : 2 ≤ n)
    (g : SymGameN n) (h : StagHuntOrderingN hn g)
    (me : Fin n) (atts : Fin n → Attestation)
    (hne : ¬ ∀ i, (atts i).action = .C) :
    payoffN_wrapped g me (fun _ => ⟨.C⟩)
      > payoffN_wrapped g me atts := by
  have hWrapAllC : wrapN (fun _ : Fin n => (⟨.C⟩ : Attestation)) = .C := by
    rw [wrapN_eq_C_iff]
    intro _; rfl
  have hWrapAtts : wrapN atts = .D := by
    unfold wrapN
    exact if_neg hne
  simp only [payoffN_wrapped, hWrapAllC, hWrapAtts]
  linarith [h.cd_lt_dd, h.dd_lt_dc, h.dc_lt_cc]

/-- All-C is a (weak) Nash equilibrium of the wrapped meta-game: from the
    all-C profile no player can strictly increase its payoff by unilaterally
    switching its own attestation to `a'`.  Switching to another C-attestation
    leaves the wrapper output---and hence the payoff---unchanged; switching to
    a D-attestation collapses the wrapper to all-D, strictly lowering the payoff
    via the Stag-Hunt chain.  Together with `wrapN_pareto_unique` (all-C
    strictly payoff-dominates every other profile) this certifies all-C as the
    unique Pareto-undominated Nash equilibrium. -/
theorem wrapN_weak_nash {n : ℕ} (hn : 2 ≤ n)
    (g : SymGameN n) (h : StagHuntOrderingN hn g)
    (me : Fin n) (a' : Attestation) :
    payoffN_wrapped g me (fun _ => ⟨.C⟩)
      ≥ payoffN_wrapped g me (Function.update (fun _ => ⟨.C⟩) me a') := by
  have hWrapAllC : wrapN (fun _ : Fin n => (⟨.C⟩ : Attestation)) = .C := by
    rw [wrapN_eq_C_iff]; intro _; rfl
  cases hdev : wrapN (Function.update (fun _ : Fin n => (⟨.C⟩ : Attestation)) me a') with
  | C =>
    -- deviation keeps the wrapper at .C ⇒ equal payoff
    simp only [payoffN_wrapped, hWrapAllC, hdev]
    exact le_refl _
  | D =>
    -- deviation collapses the wrapper to .D ⇒ all-C strictly better
    simp only [payoffN_wrapped, hWrapAllC, hdev]
    linarith [h.dd_lt_dc, h.dc_lt_cc]

/-! ### Agent-level lifts (TrustedOracle integration) -/

/-- Agent-level n-player weak dominance under a trusted oracle.  Direct
    application of `wrapN_weakly_dominates`. -/
theorem wrapN_weakly_dominates_agent {n : ℕ} (hn : 2 ≤ n)
    (g : SymGameN n) (h : StagHuntOrderingN hn g)
    {Agent : Type} {intent : Agent → Action}
    [oracle : TrustedOracle Agent intent]
    (me : Fin n) (otherAgents : Fin n → Agent) :
    payoffN_wrapped g me
        (Function.update (fun j => oracle.attest (otherAgents j)) me ⟨.C⟩)
      ≥ payoffN_wrapped g me
        (Function.update (fun j => oracle.attest (otherAgents j)) me ⟨.D⟩) :=
  wrapN_weakly_dominates hn g h me _

/-- Agent-level n-player Pareto-uniqueness under a trusted oracle.
    Translates intent ≠ all-C into attestation ≠ all-C via `oracle.truthful`,
    then invokes the attestation-level Pareto-uniqueness theorem. -/
theorem wrapN_pareto_unique_agent {n : ℕ} (hn : 2 ≤ n)
    (g : SymGameN n) (h : StagHuntOrderingN hn g)
    {Agent : Type} {intent : Agent → Action}
    [oracle : TrustedOracle Agent intent]
    (me : Fin n) (agents : Fin n → Agent)
    (hne : ¬ ∀ i, intent (agents i) = .C) :
    payoffN_wrapped g me (fun _ => ⟨.C⟩)
      > payoffN_wrapped g me (fun j => oracle.attest (agents j)) := by
  apply wrapN_pareto_unique hn g h me
  intro hAll
  apply hne
  intro i
  rw [← oracle.truthful (agents i)]
  exact hAll i

/-- Capstone: under a truthful oracle, mutual cooperation intent realises
    mutual cooperation action.  Inline-expand `wrapN` (rather than rewriting
    via `wrapN_eq_C_iff`, which depends on `propext`) to keep this proof
    axiom-free. -/
theorem cooperate_realized_n_truthful {n : ℕ}
    {Agent : Type} {intent : Agent → Action}
    [oracle : TrustedOracle Agent intent]
    (agents : Fin n → Agent)
    (h : ∀ i, intent (agents i) = .C) :
    wrapN (fun i => oracle.attest (agents i)) = .C := by
  unfold wrapN
  have hAll : ∀ i, (oracle.attest (agents i)).action = .C := by
    intro i; rw [oracle.truthful (agents i)]; exact h i
  exact if_pos hAll

/-! ### Integration with the 2-player development -/

/-- Integration: at `n = 2`, the n-player wrapper `wrapN` agrees
    with the existing 2-player wrapper `wrap` on every attestation profile.
    Formalizes the consistency that the n-player development at n=2 collapses
    to the existing 2-player development.  Mathematical content: both wrappers
    output `.C` iff every attestation carries `.C`, otherwise `.D`. -/
theorem wrapN_two_eq_wrap (atts : Fin 2 → Attestation) :
    wrapN atts = wrap (atts 0) (atts 1) := by
  by_cases h : (atts 0).action = .C ∧ (atts 1).action = .C
  · -- Both attest C: both wrappers output `.C`.
    rw [(wrap_eq_C_iff _ _).mpr h]
    exact (wrapN_eq_C_iff _).mpr (Fin.forall_fin_two.mpr h)
  · -- Not both C: both wrappers output `.D` (Action has only two constructors).
    have hWN_neq : wrapN atts ≠ .C := fun heq =>
      h (Fin.forall_fin_two.mp ((wrapN_eq_C_iff atts).mp heq))
    have hW_neq : wrap (atts 0) (atts 1) ≠ .C := fun heq =>
      h ((wrap_eq_C_iff _ _).mp heq)
    have action_ne_C : ∀ a : Action, a ≠ .C → a = .D
      | .C, h => absurd rfl h
      | .D, _ => rfl
    rw [action_ne_C _ hWN_neq, action_ne_C _ hW_neq]

/-! ### Symmetric 2-player ↪ n-player lift -/

/-- Diagonal lift from the existing 2-player `SymGame` to the count-indexed
    `SymGameN 2`.  Maps the four cells `cd, cc, dd, dc` to the four `(action,
    count)` pairs in `Action × Fin 2`.  Used to derive 2-player theorems from
    the n-player development at n=2. -/
def SymGame.toSymGameN (g : SymGame) : SymGameN 2 where
  u a k := match a, k.val with
    | .C, 0 => g.cd
    | .C, _ => g.cc
    | .D, 0 => g.dd
    | .D, _ => g.dc

/-- Stag-Hunt ordering is preserved under the diagonal lift `SymGame.toSymGameN`.
    The 2-player chain `cd < dd < dc < cc` is exactly the n-player endpoint chain
    at counts 0 and n-1=1. -/
theorem stagHuntOrdering_toN (g : SymGame) (h : StagHuntOrdering g) :
    StagHuntOrderingN (by norm_num : (2 : ℕ) ≤ 2) g.toSymGameN := by
  refine ⟨?_, ?_, ?_⟩
  · change g.cd < g.dd; exact h.cd_lt_dd
  · change g.dd < g.dc; exact h.dd_lt_dc
  · change g.dc < g.cc; exact h.dc_lt_cc

/-! ### Helper: payoffN_wrapped at n=2 reduces to 2-player payoff -/

/-- Bridge lemma: `payoffN_wrapped` over the lifted game at `n = 2` agrees
    with the 2-player `payoff` formulation.  The 2-player payoff
    `payoff g (wrap a b) (wrap b a)` collapses by `wrap_comm` to a single
    value (both wrapped actions are equal); `payoffN_wrapped` at the lifted
    game evaluates to the same value via the lift's case-analysis. -/
lemma payoffN_two_eq_payoff (g : SymGame) (atts : Fin 2 → Attestation) :
    payoffN_wrapped g.toSymGameN 0 atts =
    payoff g (wrap (atts 0) (atts 1)) (wrap (atts 1) (atts 0)) := by
  rw [show wrap (atts 1) (atts 0) = wrap (atts 0) (atts 1) from wrap_comm (atts 1) (atts 0)]
  unfold payoffN_wrapped
  rw [wrapN_two_eq_wrap]
  cases h : wrap (atts 0) (atts 1) with
  | C => rfl
  | D => rfl

/-! ### 2-player corollaries derived via the n-player path

    These mirror the existing `Theorem.lean` results but obtain them as
    formal specializations of the n-player theorems via `SymGame.toSymGameN`.
    They demonstrate that the 2-player development is the n=2 case of the
    n-player development, not a parallel theory. -/

/-- 2-player weak dominance derived from n-player at n=2 via `SymGame.toSymGameN`. -/
theorem wrap_weakly_dominates_via_n
    (g : SymGame) (h : StagHuntOrdering g) (oppAtt : Attestation) :
    payoff g (wrap ⟨.C⟩ oppAtt) (wrap oppAtt ⟨.C⟩)
      ≥ payoff g (wrap ⟨.D⟩ oppAtt) (wrap oppAtt ⟨.D⟩) := by
  have hN := wrapN_weakly_dominates (n := 2) (by norm_num) g.toSymGameN
              (stagHuntOrdering_toN g h) 0 (fun _ : Fin 2 => oppAtt)
  rw [payoffN_two_eq_payoff, payoffN_two_eq_payoff] at hN
  simp only [Function.update_self,
             Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)] at hN
  exact hN

/-- 2-player strict dominance under opponent commitment, derived from n-player. -/
theorem wrap_strict_when_opponent_commits_via_n
    (g : SymGame) (h : StagHuntOrdering g) :
    payoff g (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > payoff g (wrap ⟨.D⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.D⟩) := by
  have hOthers : ∀ j : Fin 2, j ≠ 0 → ((fun _ : Fin 2 => (⟨.C⟩ : Attestation)) j).action = .C := by
    intro _ _; rfl
  have hN := wrapN_strict_when_others_commit (n := 2) (by norm_num) g.toSymGameN
              (stagHuntOrdering_toN g h) 0 (fun _ : Fin 2 => ⟨.C⟩) hOthers
  rw [payoffN_two_eq_payoff, payoffN_two_eq_payoff] at hN
  simp only [Function.update_self,
             Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)] at hN
  exact hN

/-- 2-player Pareto-uniqueness derived from n-player. -/
theorem wrap_pareto_unique_via_n
    (g : SymGame) (h : StagHuntOrdering g) (a b : Attestation)
    (hne : ¬ (a = ⟨.C⟩ ∧ b = ⟨.C⟩)) :
    payoff g (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > payoff g (wrap a b) (wrap b a) := by
  -- Translate `¬ (a = ⟨.C⟩ ∧ b = ⟨.C⟩)` to the n-player negated-universal form
  have hne' : ¬ ∀ i : Fin 2,
      ((fun i : Fin 2 => if i = 0 then a else b) i).action = .C := by
    intro hAll
    apply hne
    have h0 : a.action = .C := by simpa using hAll 0
    have h1 : b.action = .C := by simpa using hAll 1
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
    cases h0; cases h1
    exact ⟨rfl, rfl⟩
  have hN := wrapN_pareto_unique (n := 2) (by norm_num) g.toSymGameN
              (stagHuntOrdering_toN g h) 0 _ hne'
  rw [payoffN_two_eq_payoff, payoffN_two_eq_payoff] at hN
  -- (fun i => if i = 0 then a else b) 0 = a (already definitionally reduced by simp)
  -- (fun i => if i = 0 then a else b) 1 = b (also reduces)
  simp only [show ((fun i : Fin 2 => if i = 0 then a else b) 1) = b from rfl] at hN
  exact hN

end VerifiedHandshake
