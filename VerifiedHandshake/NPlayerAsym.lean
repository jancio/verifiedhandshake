/-
NPlayerAsym.lean — Asymmetric n-player generalization of the Verified
Handshake.

Mirrors `NPlayer.lean` for asymmetric games where each player has an
arbitrary payoff function over the full action profile (i.e., a player's
preferences need not respect symmetry-among-others).  The wrapper itself is
unchanged from `NPlayer.lean` (it does not look at payoffs); only the game
structure and Stag-Hunt-ordering predicate change.

The capstone `cooperate_realized_n_truthful` (defined in `NPlayer.lean`) is
not duplicated here: the wrapper is shared, so the symmetric capstone applies
to asymmetric games verbatim — wrap a `Fin n → Agent` profile through the
wrapper, regardless of whether downstream payoffs are symmetric or asymmetric.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import VerifiedHandshake.NPlayer
import VerifiedHandshake.Asymmetric

namespace VerifiedHandshake

/-- n-player asymmetric game: each player has an arbitrary payoff function
    over the full action profile.  Strictly more general than `SymGameN`. -/
structure AsymGameN (n : ℕ) where
  payoff : Fin n → (Fin n → Action) → ℚ

/-- Asymmetric Stag-Hunt-ordering, per player.  For each player `i`, the
    four "endpoint" profiles satisfy the chain:

      payoff_i(i_C, others_D) < payoff_i(all_D)
                              < payoff_i(i_D, others_C) < payoff_i(all_C)

    For `n = 2`, the i-deviates and all-D profiles coincide structurally
    with the 2-player Stag-Hunt cells; we treat the correspondence to the
    existing `AsymStagHuntOrdering` chain as an informal observation
    rather than a separate formal lemma. -/
structure AsymStagHuntOrderingN {n : ℕ} (hn : 2 ≤ n) (g : AsymGameN n) : Prop where
  per_player : ∀ (i : Fin n),
    g.payoff i (Function.update (fun _ => .D) i .C) <
      g.payoff i (fun _ => .D) ∧
    g.payoff i (fun _ => .D) <
      g.payoff i (Function.update (fun _ => .C) i .D) ∧
    g.payoff i (Function.update (fun _ => .C) i .D) <
      g.payoff i (fun _ => .C)

/-- Player `i`'s realized payoff in the wrapped asymmetric n-player game.
    The wrapper outputs a single shared action, so the realized profile is
    either all-C or all-D; player `i`'s payoff is `g.payoff i` at that
    constant profile. -/
def asymPayoffN_wrapped {n : ℕ} (g : AsymGameN n) (i : Fin n)
    (atts : Fin n → Attestation) : ℚ :=
  match wrapN atts with
  | .C => g.payoff i (fun _ => .C)
  | .D => g.payoff i (fun _ => .D)

/-- Attesting C weakly dominates attesting D for player `i` in the wrapped
    asymmetric n-player game. -/
theorem wrapN_weakly_dominates_asym {n : ℕ} (hn : 2 ≤ n)
    (g : AsymGameN n) (h : AsymStagHuntOrderingN hn g)
    (i : Fin n) (othersAtt : Fin n → Attestation) :
    asymPayoffN_wrapped g i (Function.update othersAtt i ⟨.C⟩)
      ≥ asymPayoffN_wrapped g i (Function.update othersAtt i ⟨.D⟩) := by
  by_cases hC : ∀ j, j ≠ i → (othersAtt j).action = .C
  · -- All others attest C: wrapN(C) = .C, wrapN(D) = .D
    have hWrapC : wrapN (Function.update othersAtt i ⟨.C⟩) = .C := by
      rw [wrapN_eq_C_iff]
      intro j
      by_cases hj : j = i
      · rw [hj]; simp [Function.update_self]
      · rw [Function.update_of_ne hj]; exact hC j hj
    have hWrapD : wrapN (Function.update othersAtt i ⟨.D⟩) = .D := by
      unfold wrapN
      apply if_neg
      intro hAll
      have : (Function.update othersAtt i ⟨.D⟩ i).action = .C := hAll i
      rw [Function.update_self] at this
      exact Action.noConfusion this
    simp only [asymPayoffN_wrapped, hWrapC, hWrapD]
    obtain ⟨_, h2, h3⟩ := h.per_player i
    linarith
  · -- Some other defects: both wrapN outputs are .D, payoffs are equal.
    push Not at hC
    obtain ⟨j, hjne, hjnC⟩ := hC
    have hWrapC : wrapN (Function.update othersAtt i ⟨.C⟩) = .D := by
      unfold wrapN
      apply if_neg
      intro hAll
      have hjC : (Function.update othersAtt i ⟨.C⟩ j).action = .C := hAll j
      rw [Function.update_of_ne hjne] at hjC
      exact hjnC hjC
    have hWrapD : wrapN (Function.update othersAtt i ⟨.D⟩) = .D := by
      unfold wrapN
      apply if_neg
      intro hAll
      have hjC : (Function.update othersAtt i ⟨.D⟩ j).action = .C := hAll j
      rw [Function.update_of_ne hjne] at hjC
      exact hjnC hjC
    simp only [asymPayoffN_wrapped, hWrapC, hWrapD]
    exact le_refl _

/-- When all others commit to C, attesting C strictly beats attesting D for
    player `i` in the asymmetric setting. -/
theorem wrapN_strict_when_others_commit_asym {n : ℕ} (hn : 2 ≤ n)
    (g : AsymGameN n) (h : AsymStagHuntOrderingN hn g) (i : Fin n)
    (othersAtt : Fin n → Attestation)
    (hOthersC : ∀ j, j ≠ i → (othersAtt j).action = .C) :
    asymPayoffN_wrapped g i (Function.update othersAtt i ⟨.C⟩)
      > asymPayoffN_wrapped g i (Function.update othersAtt i ⟨.D⟩) := by
  have hWrapC : wrapN (Function.update othersAtt i ⟨.C⟩) = .C := by
    rw [wrapN_eq_C_iff]
    intro j
    by_cases hj : j = i
    · rw [hj]; simp [Function.update_self]
    · rw [Function.update_of_ne hj]; exact hOthersC j hj
  have hWrapD : wrapN (Function.update othersAtt i ⟨.D⟩) = .D := by
    unfold wrapN
    apply if_neg
    intro hAll
    have : (Function.update othersAtt i ⟨.D⟩ i).action = .C := hAll i
    rw [Function.update_self] at this
    exact Action.noConfusion this
  simp only [asymPayoffN_wrapped, hWrapC, hWrapD]
  obtain ⟨_, h2, h3⟩ := h.per_player i
  linarith

/-- All-C is the unique Pareto-undominated outcome of the wrapped asymmetric
    game (per player). -/
theorem wrapN_pareto_unique_asym {n : ℕ} (hn : 2 ≤ n)
    (g : AsymGameN n) (h : AsymStagHuntOrderingN hn g)
    (i : Fin n) (atts : Fin n → Attestation)
    (hne : ¬ ∀ j, (atts j).action = .C) :
    asymPayoffN_wrapped g i (fun _ => ⟨.C⟩)
      > asymPayoffN_wrapped g i atts := by
  have hWrapAllC : wrapN (fun _ : Fin n => (⟨.C⟩ : Attestation)) = .C := by
    rw [wrapN_eq_C_iff]; intro _; rfl
  have hWrapAtts : wrapN atts = .D := by
    unfold wrapN; exact if_neg hne
  simp only [asymPayoffN_wrapped, hWrapAllC, hWrapAtts]
  obtain ⟨h1, h2, h3⟩ := h.per_player i
  linarith

/-! ### Agent-level asymmetric lifts (TrustedOracle integration) -/

/-- Agent-level asymmetric n-player weak dominance under a trusted oracle. -/
theorem wrapN_weakly_dominates_asym_agent {n : ℕ} (hn : 2 ≤ n)
    (g : AsymGameN n) (h : AsymStagHuntOrderingN hn g)
    {Agent : Type} {intent : Agent → Action}
    [oracle : TrustedOracle Agent intent]
    (i : Fin n) (otherAgents : Fin n → Agent) :
    asymPayoffN_wrapped g i
        (Function.update (fun j => oracle.attest (otherAgents j)) i ⟨.C⟩)
      ≥ asymPayoffN_wrapped g i
        (Function.update (fun j => oracle.attest (otherAgents j)) i ⟨.D⟩) :=
  wrapN_weakly_dominates_asym hn g h i _

/-- Agent-level asymmetric n-player Pareto-uniqueness under a trusted oracle. -/
theorem wrapN_pareto_unique_asym_agent {n : ℕ} (hn : 2 ≤ n)
    (g : AsymGameN n) (h : AsymStagHuntOrderingN hn g)
    {Agent : Type} {intent : Agent → Action}
    [oracle : TrustedOracle Agent intent]
    (i : Fin n) (agents : Fin n → Agent)
    (hne : ¬ ∀ j, intent (agents j) = .C) :
    asymPayoffN_wrapped g i (fun _ => ⟨.C⟩)
      > asymPayoffN_wrapped g i (fun j => oracle.attest (agents j)) := by
  apply wrapN_pareto_unique_asym hn g h i
  intro hAll
  apply hne
  intro j
  rw [← oracle.truthful (agents j)]
  exact hAll j

/-! ### Symmetric → asymmetric coercion -/

/-- Symmetric → asymmetric embedding.  Each player's payoff is the symmetric
    payoff applied to their own action and the count of cooperators among
    the others (extracted from the full profile).
    Cardinality bound: the filter explicitly excludes `i`, so the resulting
    set is a subset of `Finset.univ.erase i`, whose cardinality is exactly
    `n - 1`.  The bound `k ≤ n - 1 < n` discharges the `Fin n` constructor. -/
def symGameN_toAsym {n : ℕ} (g : SymGameN n) : AsymGameN n where
  payoff i profile :=
    let k := (Finset.univ.filter (fun j : Fin n => j ≠ i ∧ profile j = .C)).card
    g.u (profile i) ⟨k, by
      have hsub : (Finset.univ.filter (fun j : Fin n => j ≠ i ∧ profile j = .C))
                ⊆ Finset.univ.erase i := by
        intro x hx
        rw [Finset.mem_erase]
        rw [Finset.mem_filter] at hx
        exact ⟨hx.2.1, Finset.mem_univ x⟩
      have hk_le : k ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      have hsize : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
      have herase : (Finset.univ.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), hsize]
      have hpos : 0 < n := by have := i.isLt; omega
      omega⟩

/-! ### Helper lemmas for the coercion proof -/

/-- Count of cooperators among `j ≠ i` is 0 when no `j ≠ i` cooperates. -/
private lemma count_zero_of_noncooperating {n : ℕ} (i : Fin n)
    (profile : Fin n → Action)
    (h : ∀ j, j ≠ i → profile j ≠ .C) :
    (Finset.univ.filter (fun j : Fin n => j ≠ i ∧ profile j = .C)).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  rw [Finset.mem_filter] at hj
  exact h j hj.2.1 hj.2.2

/-- Count of cooperators among `j ≠ i` is `n - 1` when all `j ≠ i` cooperate. -/
private lemma count_n_minus_1_of_all_cooperate {n : ℕ} (i : Fin n)
    (profile : Fin n → Action)
    (h : ∀ j, j ≠ i → profile j = .C) :
    (Finset.univ.filter (fun j : Fin n => j ≠ i ∧ profile j = .C)).card = n - 1 := by
  have hset_eq : (Finset.univ.filter (fun j : Fin n => j ≠ i ∧ profile j = .C))
                = Finset.univ.erase i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
               and_true]
    refine ⟨fun ⟨hxne, _⟩ => hxne, fun hxne => ⟨hxne, h x hxne⟩⟩
  -- `Finset.card_univ` reduces `Finset.univ.card` to `Fintype.card (Fin n)` by
  -- rfl; `Fintype.card_fin n` then gives `Fintype.card (Fin n) = n`.
  have hsize : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  rw [hset_eq, Finset.card_erase_of_mem (Finset.mem_univ i), hsize]

/-- Lifting the symmetric Stag-Hunt-ordering to per-player asymmetric.
    Every symmetric Stag-Hunt game is, under the `symGameN_toAsym` embedding,
    asymmetric Stag-Hunt at every player.

    Proof outline: for each player `i`, evaluate `(symGameN_toAsym g).payoff i`
    at the four endpoint profiles.  Each evaluation reduces the count `k`
    using `count_zero_of_noncooperating` or `count_n_minus_1_of_all_cooperate`,
    then matches `profile i` against the symmetric chain entries:
    - `Function.update (fun _ => .D) i .C` → `g.u .C ⟨0, _⟩` (i-coop, others-D)
    - `(fun _ => .D)`                       → `g.u .D ⟨0, _⟩` (all-D)
    - `Function.update (fun _ => .C) i .D` → `g.u .D ⟨n-1, _⟩` (i-defect, others-C)
    - `(fun _ => .C)`                       → `g.u .C ⟨n-1, _⟩` (all-C)
    The chain `cd_lt_dd, dd_lt_dc, dc_lt_cc` then closes via `linarith`. -/
theorem stagHuntN_toAsym {n : ℕ} (hn : 2 ≤ n) (g : SymGameN n)
    (h : StagHuntOrderingN hn g) :
    AsymStagHuntOrderingN hn (symGameN_toAsym g) := by
  refine ⟨fun i => ?_⟩
  -- Helper: g.u a ⟨k, _⟩ = g.u a ⟨k', _⟩ when k = k' (Fin proof irrelevance).
  have feq : ∀ (a : Action) (k k' : ℕ) (hk : k < n) (hk' : k' < n),
      k = k' → g.u a ⟨k, hk⟩ = g.u a ⟨k', hk'⟩ := by
    intro a k k' _ _ heq; subst heq; rfl
  -- Profile 1: i cooperates, others defect — count = 0, profile i = .C
  have eval1 : (symGameN_toAsym g).payoff i
      (Function.update (fun _ : Fin n => Action.D) i Action.C) =
      g.u Action.C ⟨0, by have := i.isLt; omega⟩ := by
    change g.u (Function.update (fun _ : Fin n => Action.D) i Action.C i) ⟨_, _⟩ = _
    rw [Function.update_self]
    apply feq
    apply count_zero_of_noncooperating
    intro j hjne
    rw [Function.update_of_ne hjne]
    exact fun heq => Action.noConfusion heq
  -- Profile 2: all defect — count = 0, profile i = .D
  have eval2 : (symGameN_toAsym g).payoff i (fun _ : Fin n => Action.D) =
      g.u Action.D ⟨0, by have := i.isLt; omega⟩ := by
    change g.u Action.D ⟨_, _⟩ = _
    apply feq
    apply count_zero_of_noncooperating
    intro j _
    exact fun heq => Action.noConfusion heq
  -- Profile 3: i defects, others cooperate — count = n-1, profile i = .D
  have eval3 : (symGameN_toAsym g).payoff i
      (Function.update (fun _ : Fin n => Action.C) i Action.D) =
      g.u Action.D ⟨n-1, by omega⟩ := by
    change g.u (Function.update (fun _ : Fin n => Action.C) i Action.D i) ⟨_, _⟩ = _
    rw [Function.update_self]
    apply feq
    apply count_n_minus_1_of_all_cooperate
    intro j hjne
    rw [Function.update_of_ne hjne]
  -- Profile 4: all cooperate — count = n-1, profile i = .C
  have eval4 : (symGameN_toAsym g).payoff i (fun _ : Fin n => Action.C) =
      g.u Action.C ⟨n-1, by omega⟩ := by
    change g.u Action.C ⟨_, _⟩ = _
    apply feq
    apply count_n_minus_1_of_all_cooperate
    intro j _
    rfl
  -- Combine: chain via the four evals + the symmetric chain hypotheses.
  -- The Fin proof obligations on each side might differ — `feq` collapses them.
  have h1 : g.u Action.C ⟨0, by have := i.isLt; omega⟩
            < g.u Action.D ⟨0, by have := i.isLt; omega⟩ := by
    have := h.cd_lt_dd
    have e1 : g.u Action.C ⟨0, by have := i.isLt; omega⟩
            = g.u Action.C ⟨0, Nat.lt_of_lt_of_le (by norm_num) hn⟩ := feq _ _ _ _ _ rfl
    have e2 : g.u Action.D ⟨0, by have := i.isLt; omega⟩
            = g.u Action.D ⟨0, Nat.lt_of_lt_of_le (by norm_num) hn⟩ := feq _ _ _ _ _ rfl
    rw [e1, e2]; exact this
  have h2 : g.u Action.D ⟨0, by have := i.isLt; omega⟩
            < g.u Action.D ⟨n-1, by omega⟩ := by
    have := h.dd_lt_dc
    have e1 : g.u Action.D ⟨0, by have := i.isLt; omega⟩
            = g.u Action.D ⟨0, Nat.lt_of_lt_of_le (by norm_num) hn⟩ := feq _ _ _ _ _ rfl
    have e2 : g.u Action.D ⟨n-1, by omega⟩
            = g.u Action.D ⟨n-1, by omega⟩ := feq _ _ _ _ _ rfl
    rw [e1, e2]; exact this
  have h3 : g.u Action.D ⟨n-1, by omega⟩
            < g.u Action.C ⟨n-1, by omega⟩ := h.dc_lt_cc
  rw [eval1, eval2, eval3, eval4]
  exact ⟨h1, h2, h3⟩

/-! ### Asymmetric 2-player ↪ n-player lift -/

/-- Lift the existing 2-player `AsymGame` to `AsymGameN 2`.  The
    row player's payoff (player 0) reads the row matrix first-person; the
    column player's (player 1) reads the col matrix first-person (with
    arguments flipped, mirroring `asymPayoffCol`'s convention). -/
def AsymGame.toAsymGameN (g : AsymGame) : AsymGameN 2 where
  payoff i profile := match i.val with
    | 0 => payoff g.rowPayoffs (profile 0) (profile 1)
    | _ => payoff g.colPayoffs (profile 1) (profile 0)

/-- Asymmetric Stag-Hunt ordering is preserved under the lift
    `AsymGame.toAsymGameN`.  Each player's per-player chain at the four
    endpoint profiles reduces to that player's first-person `StagHuntOrdering`
    chain on its `SymGame` matrix. -/
theorem asymStagHuntOrdering_toN (g : AsymGame) (h : AsymStagHuntOrdering g) :
    AsymStagHuntOrderingN (by norm_num : (2 : ℕ) ≤ 2) g.toAsymGameN := by
  refine ⟨fun i => ?_⟩
  fin_cases i
  · -- i = 0 (row): chain reduces to h.row's chain on g.rowPayoffs
    refine ⟨?_, ?_, ?_⟩
    · change g.rowPayoffs.cd < g.rowPayoffs.dd; exact h.row.cd_lt_dd
    · change g.rowPayoffs.dd < g.rowPayoffs.dc; exact h.row.dd_lt_dc
    · change g.rowPayoffs.dc < g.rowPayoffs.cc; exact h.row.dc_lt_cc
  · -- i = 1 (col): chain reduces to h.col's chain on g.colPayoffs
    refine ⟨?_, ?_, ?_⟩
    · change g.colPayoffs.cd < g.colPayoffs.dd; exact h.col.cd_lt_dd
    · change g.colPayoffs.dd < g.colPayoffs.dc; exact h.col.dd_lt_dc
    · change g.colPayoffs.dc < g.colPayoffs.cc; exact h.col.dc_lt_cc

/-! ### Helper: asymPayoffN_wrapped at n=2 reduces to 2-player asym payoffs

    Mirrors `payoffN_two_eq_payoff` in `NPlayer.lean`.  The row branch (i=0)
    reads `g.rowPayoffs` first-person; the col branch (i=1) reads
    `g.colPayoffs` first-person with arguments flipped — but under a constant
    profile (which is the only post-`wrapN` outcome) the flip is a no-op. -/

/-- Bridge lemma (row): `asymPayoffN_wrapped` over the lifted asymmetric game
    at `n = 2` and `i = 0` agrees with the 2-player `asymPayoffRow`. -/
lemma asymPayoffN_two_eq_asymPayoffRow (g : AsymGame) (atts : Fin 2 → Attestation) :
    asymPayoffN_wrapped g.toAsymGameN 0 atts =
    asymPayoffRow g (wrap (atts 0) (atts 1)) (wrap (atts 1) (atts 0)) := by
  rw [show wrap (atts 1) (atts 0) = wrap (atts 0) (atts 1) from wrap_comm (atts 1) (atts 0)]
  unfold asymPayoffN_wrapped asymPayoffRow
  rw [wrapN_two_eq_wrap]
  cases h : wrap (atts 0) (atts 1) with
  | C => rfl
  | D => rfl

/-- Bridge lemma (col): `asymPayoffN_wrapped` over the lifted asymmetric game
    at `n = 2` and `i = 1` agrees with the 2-player `asymPayoffCol`. -/
lemma asymPayoffN_two_eq_asymPayoffCol (g : AsymGame) (atts : Fin 2 → Attestation) :
    asymPayoffN_wrapped g.toAsymGameN 1 atts =
    asymPayoffCol g (wrap (atts 0) (atts 1)) (wrap (atts 1) (atts 0)) := by
  rw [show wrap (atts 1) (atts 0) = wrap (atts 0) (atts 1) from wrap_comm (atts 1) (atts 0)]
  unfold asymPayoffN_wrapped asymPayoffCol
  rw [wrapN_two_eq_wrap]
  cases h : wrap (atts 0) (atts 1) with
  | C => rfl
  | D => rfl

/-! ### 2-player asymmetric corollaries derived via the n-player path

    These mirror the existing `Asymmetric.lean` results but obtain them as
    formal specializations of the n-player asymmetric theorems via
    `AsymGame.toAsymGameN`.  Together with the symmetric `wrap_*_via_n`
    trio in `NPlayer.lean`, they complete the unification surface: every
    2-player theorem (symmetric or asymmetric) is derivable from its
    n-player counterpart at `n = 2`. -/

/-- 2-player asymmetric weak dominance for ROW, derived from n-player at n=2. -/
theorem wrap_weakly_dominates_asym_row_via_n
    (g : AsymGame) (h : AsymStagHuntOrdering g) (oppAtt : Attestation) :
    asymPayoffRow g (wrap ⟨.C⟩ oppAtt) (wrap oppAtt ⟨.C⟩)
      ≥ asymPayoffRow g (wrap ⟨.D⟩ oppAtt) (wrap oppAtt ⟨.D⟩) := by
  have hN := wrapN_weakly_dominates_asym (n := 2) (by norm_num) g.toAsymGameN
              (asymStagHuntOrdering_toN g h) 0 (fun _ : Fin 2 => oppAtt)
  rw [asymPayoffN_two_eq_asymPayoffRow, asymPayoffN_two_eq_asymPayoffRow] at hN
  simp only [Function.update_self,
             Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)] at hN
  exact hN

/-- 2-player asymmetric weak dominance for COL, derived from n-player at n=2. -/
theorem wrap_weakly_dominates_asym_col_via_n
    (g : AsymGame) (h : AsymStagHuntOrdering g) (oppAtt : Attestation) :
    asymPayoffCol g (wrap oppAtt ⟨.C⟩) (wrap ⟨.C⟩ oppAtt)
      ≥ asymPayoffCol g (wrap oppAtt ⟨.D⟩) (wrap ⟨.D⟩ oppAtt) := by
  have hN := wrapN_weakly_dominates_asym (n := 2) (by norm_num) g.toAsymGameN
              (asymStagHuntOrdering_toN g h) 1 (fun _ : Fin 2 => oppAtt)
  rw [asymPayoffN_two_eq_asymPayoffCol, asymPayoffN_two_eq_asymPayoffCol] at hN
  simp only [Function.update_self,
             Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)] at hN
  exact hN

/-- 2-player asymmetric strict dominance under opponent commitment for ROW,
    derived from n-player at n=2. -/
theorem wrap_strict_when_opponent_commits_asym_row_via_n
    (g : AsymGame) (h : AsymStagHuntOrdering g) :
    asymPayoffRow g (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > asymPayoffRow g (wrap ⟨.D⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.D⟩) := by
  have hOthers : ∀ j : Fin 2, j ≠ 0 → ((fun _ : Fin 2 => (⟨.C⟩ : Attestation)) j).action = .C := by
    intro _ _; rfl
  have hN := wrapN_strict_when_others_commit_asym (n := 2) (by norm_num) g.toAsymGameN
              (asymStagHuntOrdering_toN g h) 0 (fun _ : Fin 2 => ⟨.C⟩) hOthers
  rw [asymPayoffN_two_eq_asymPayoffRow, asymPayoffN_two_eq_asymPayoffRow] at hN
  simp only [Function.update_self,
             Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)] at hN
  exact hN

/-- 2-player asymmetric strict dominance under opponent commitment for COL,
    derived from n-player at n=2. -/
theorem wrap_strict_when_opponent_commits_asym_col_via_n
    (g : AsymGame) (h : AsymStagHuntOrdering g) :
    asymPayoffCol g (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > asymPayoffCol g (wrap ⟨.C⟩ ⟨.D⟩) (wrap ⟨.D⟩ ⟨.C⟩) := by
  have hOthers : ∀ j : Fin 2, j ≠ 1 → ((fun _ : Fin 2 => (⟨.C⟩ : Attestation)) j).action = .C := by
    intro _ _; rfl
  have hN := wrapN_strict_when_others_commit_asym (n := 2) (by norm_num) g.toAsymGameN
              (asymStagHuntOrdering_toN g h) 1 (fun _ : Fin 2 => ⟨.C⟩) hOthers
  rw [asymPayoffN_two_eq_asymPayoffCol, asymPayoffN_two_eq_asymPayoffCol] at hN
  simp only [Function.update_self,
             Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)] at hN
  exact hN

/-- 2-player asymmetric Pareto-uniqueness for ROW, derived from n-player. -/
theorem wrap_pareto_unique_asym_row_via_n
    (g : AsymGame) (h : AsymStagHuntOrdering g) (a b : Attestation)
    (hne : ¬ (a = ⟨.C⟩ ∧ b = ⟨.C⟩)) :
    asymPayoffRow g (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > asymPayoffRow g (wrap a b) (wrap b a) := by
  have hne' : ¬ ∀ i : Fin 2,
      ((fun i : Fin 2 => if i = 0 then a else b) i).action = .C := by
    intro hAll
    apply hne
    have h0 : a.action = .C := by simpa using hAll 0
    have h1 : b.action = .C := by simpa using hAll 1
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
    cases h0; cases h1
    exact ⟨rfl, rfl⟩
  have hN := wrapN_pareto_unique_asym (n := 2) (by norm_num) g.toAsymGameN
              (asymStagHuntOrdering_toN g h) 0 _ hne'
  rw [asymPayoffN_two_eq_asymPayoffRow, asymPayoffN_two_eq_asymPayoffRow] at hN
  simp only [show ((fun i : Fin 2 => if i = 0 then a else b) 1) = b from rfl] at hN
  exact hN

/-- 2-player asymmetric Pareto-uniqueness for COL, derived from n-player. -/
theorem wrap_pareto_unique_asym_col_via_n
    (g : AsymGame) (h : AsymStagHuntOrdering g) (a b : Attestation)
    (hne : ¬ (a = ⟨.C⟩ ∧ b = ⟨.C⟩)) :
    asymPayoffCol g (wrap ⟨.C⟩ ⟨.C⟩) (wrap ⟨.C⟩ ⟨.C⟩)
      > asymPayoffCol g (wrap a b) (wrap b a) := by
  have hne' : ¬ ∀ i : Fin 2,
      ((fun i : Fin 2 => if i = 0 then a else b) i).action = .C := by
    intro hAll
    apply hne
    have h0 : a.action = .C := by simpa using hAll 0
    have h1 : b.action = .C := by simpa using hAll 1
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
    cases h0; cases h1
    exact ⟨rfl, rfl⟩
  have hN := wrapN_pareto_unique_asym (n := 2) (by norm_num) g.toAsymGameN
              (asymStagHuntOrdering_toN g h) 1 _ hne'
  rw [asymPayoffN_two_eq_asymPayoffCol, asymPayoffN_two_eq_asymPayoffCol] at hN
  simp only [show ((fun i : Fin 2 => if i = 0 then a else b) 1) = b from rfl] at hN
  exact hN

end VerifiedHandshake
