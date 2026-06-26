import VerifiedHandshake.Theorem
import VerifiedHandshake.TrustedOracle
import VerifiedHandshake.Deployments
import VerifiedHandshake.Asymmetric
import VerifiedHandshake.NPlayer
import VerifiedHandshake.NPlayerAsym
import VerifiedHandshake.Incentive

namespace VerifiedHandshake

/-! # Axiom audit

Each `#guard_msgs in #print axioms ...` asserts the named theorem depends on
exactly the listed axiom set.  Permitted set: `[propext, Classical.choice,
Quot.sound]` (kernel + Classical) OR no axioms at all.  Any axiom outside
this set triggers a build failure. -/

-- Existing theorems

/-- info: 'VerifiedHandshake.wrap_comm' does not depend on any axioms -/
#guard_msgs in
#print axioms wrap_comm

/-- info: 'VerifiedHandshake.wrap_eq_C_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms wrap_eq_C_iff

/-- info: 'VerifiedHandshake.wrap_weakly_dominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_weakly_dominates

/-- info: 'VerifiedHandshake.wrap_strict_when_opponent_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_strict_when_opponent_commits

/-- info: 'VerifiedHandshake.wrap_pareto_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_pareto_unique

-- New TrustedOracle theorems
-- (cooperate_realized_under_truthful_oracle is axiom-FREE; the other two pull
--  in [propext, Classical.choice, Quot.sound] via wrap_weakly_dominates /
--  wrap_pareto_unique respectively.)

/-- info: 'VerifiedHandshake.wrap_weakly_dominates_agent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_weakly_dominates_agent

/-- info: 'VerifiedHandshake.wrap_pareto_unique_agent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_pareto_unique_agent

/-- info: 'VerifiedHandshake.cooperate_realized_under_truthful_oracle' does not depend on any axioms -/
#guard_msgs in
#print axioms cooperate_realized_under_truthful_oracle

-- deployment-instance counterexample (axiom-free, like the capstone)

/-- info: 'VerifiedHandshake.lyingAttest_not_truthful' does not depend on any axioms -/
#guard_msgs in
#print axioms lyingAttest_not_truthful

-- asymmetric-Stag-Hunt extension
-- The six asymmetric theorems pull in [propext, Classical.choice, Quot.sound]
-- via their combined simp + linarith tactics, matching the symmetric counterparts.
-- (Even .D-only branches use simp, which transitively introduces the kernel-Classical
-- set; linarith reinforces it for the .C branches.)
-- stagHunt_toAsym is axiom-FREE (pure structure construction `⟨h, h⟩`).

/-- info: 'VerifiedHandshake.wrap_weakly_dominates_asym_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_weakly_dominates_asym_row

/-- info: 'VerifiedHandshake.wrap_weakly_dominates_asym_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_weakly_dominates_asym_col

/--
info: 'VerifiedHandshake.wrap_strict_when_opponent_commits_asym_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wrap_strict_when_opponent_commits_asym_row

/--
info: 'VerifiedHandshake.wrap_strict_when_opponent_commits_asym_col' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wrap_strict_when_opponent_commits_asym_col

/-- info: 'VerifiedHandshake.wrap_pareto_unique_asym_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_pareto_unique_asym_row

/-- info: 'VerifiedHandshake.wrap_pareto_unique_asym_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_pareto_unique_asym_col

/-- info: 'VerifiedHandshake.stagHunt_toAsym' does not depend on any axioms -/
#guard_msgs in
#print axioms stagHunt_toAsym

-- n-player generalization (NPlayer.lean — symmetric)
-- wrapN_eq_C_iff is axiom-free (cleaner than the 2-player wrap_eq_C_iff
-- which depends on propext); the four core/agent-level theorems pull in
-- kernel-Classical via simp+linarith; cooperate_realized_n_truthful is
-- axiom-FREE by inline expansion (avoids wrapN_eq_C_iff to keep propext out).

/-- info: 'VerifiedHandshake.wrapN_eq_C_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms wrapN_eq_C_iff

/-- info: 'VerifiedHandshake.wrapN_weakly_dominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_weakly_dominates

/-- info: 'VerifiedHandshake.wrapN_strict_when_others_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_strict_when_others_commit

/-- info: 'VerifiedHandshake.wrapN_pareto_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_pareto_unique

-- wrapN_weak_nash: all-C is a (weak) Nash equilibrium of the wrapped meta-game
-- (no profitable unilateral deviation); kernel-Classical via simp + linarith.
/-- info: 'VerifiedHandshake.wrapN_weak_nash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_weak_nash

/-- info: 'VerifiedHandshake.wrapN_weakly_dominates_agent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_weakly_dominates_agent

/-- info: 'VerifiedHandshake.wrapN_pareto_unique_agent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_pareto_unique_agent

/-- info: 'VerifiedHandshake.cooperate_realized_n_truthful' does not depend on any axioms -/
#guard_msgs in
#print axioms cooperate_realized_n_truthful

-- n-player generalization (NPlayerAsym.lean — asymmetric mirror)
-- All five main theorems + the coercion theorem pull in kernel-Classical
-- via simp+linarith; symGameN_toAsym is a `def` (no axiom guard needed).

/-- info: 'VerifiedHandshake.wrapN_weakly_dominates_asym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_weakly_dominates_asym

/-- info: 'VerifiedHandshake.wrapN_strict_when_others_commit_asym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_strict_when_others_commit_asym

/-- info: 'VerifiedHandshake.wrapN_pareto_unique_asym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_pareto_unique_asym

/-- info: 'VerifiedHandshake.wrapN_weakly_dominates_asym_agent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_weakly_dominates_asym_agent

/-- info: 'VerifiedHandshake.wrapN_pareto_unique_asym_agent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_pareto_unique_asym_agent

/-- info: 'VerifiedHandshake.stagHuntN_toAsym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stagHuntN_toAsym

-- deployment-side counterexample (mirrors lyingAttest_not_truthful for n).

/-- info: 'VerifiedHandshake.lyingAttest_n_not_truthful' does not depend on any axioms -/
#guard_msgs in
#print axioms lyingAttest_n_not_truthful

-- Integration: wrapN at n=2 collapses to the existing 2-player wrap.

/-- info: 'VerifiedHandshake.wrapN_two_eq_wrap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms wrapN_two_eq_wrap

-- Unification: wrapN_comm (permutation invariance, parallel to wrap_comm)

/-- info: 'VerifiedHandshake.wrapN_comm' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms wrapN_comm

-- Unification: 2-player ↪ n-player lifts (preservation lemmas + corollary derivations)

/-- info: 'VerifiedHandshake.SymGame.toSymGameN' does not depend on any axioms -/
#guard_msgs in
#print axioms SymGame.toSymGameN

/-- info: 'VerifiedHandshake.AsymGame.toAsymGameN' depends on axioms: [propext] -/
#guard_msgs in
#print axioms AsymGame.toAsymGameN

/-- info: 'VerifiedHandshake.stagHuntOrdering_toN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stagHuntOrdering_toN

/-- info: 'VerifiedHandshake.asymStagHuntOrdering_toN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms asymStagHuntOrdering_toN

/-- info: 'VerifiedHandshake.payoffN_two_eq_payoff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms payoffN_two_eq_payoff

/-- info: 'VerifiedHandshake.wrap_weakly_dominates_via_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_weakly_dominates_via_n

/-- info: 'VerifiedHandshake.wrap_strict_when_opponent_commits_via_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_strict_when_opponent_commits_via_n

/-- info: 'VerifiedHandshake.wrap_pareto_unique_via_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_pareto_unique_via_n

-- Unification (asymmetric mirror): 2-player asym ↪ n-player asym lifts + corollaries

/-- info: 'VerifiedHandshake.asymPayoffN_two_eq_asymPayoffRow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms asymPayoffN_two_eq_asymPayoffRow

/-- info: 'VerifiedHandshake.asymPayoffN_two_eq_asymPayoffCol' depends on axioms: [propext] -/
#guard_msgs in
#print axioms asymPayoffN_two_eq_asymPayoffCol

/-- info: 'VerifiedHandshake.wrap_weakly_dominates_asym_row_via_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_weakly_dominates_asym_row_via_n

/-- info: 'VerifiedHandshake.wrap_weakly_dominates_asym_col_via_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_weakly_dominates_asym_col_via_n

/--
info: 'VerifiedHandshake.wrap_strict_when_opponent_commits_asym_row_via_n' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wrap_strict_when_opponent_commits_asym_row_via_n

/--
info: 'VerifiedHandshake.wrap_strict_when_opponent_commits_asym_col_via_n' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wrap_strict_when_opponent_commits_asym_col_via_n

/-- info: 'VerifiedHandshake.wrap_pareto_unique_asym_row_via_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_pareto_unique_asym_row_via_n

/-- info: 'VerifiedHandshake.wrap_pareto_unique_asym_col_via_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_pareto_unique_asym_col_via_n

-- ε-incentive layer: master theorem + 6 corollaries.
-- All pull [propext, Classical.choice, Quot.sound] via the existing
-- weak-dominance theorems plus simp + linarith.

/-- info: 'VerifiedHandshake.wrapN_strictly_dominates_asym_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_strictly_dominates_asym_eps

/-- info: 'VerifiedHandshake.wrapN_strictly_dominates_asym_eps_agent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_strictly_dominates_asym_eps_agent

/-- info: 'VerifiedHandshake.wrapN_strictly_dominates_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_strictly_dominates_eps

/-- info: 'VerifiedHandshake.wrapN_strictly_dominates_eps_agent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapN_strictly_dominates_eps_agent

/-- info: 'VerifiedHandshake.wrap_strictly_dominates_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_strictly_dominates_eps

/-- info: 'VerifiedHandshake.wrap_strictly_dominates_asym_row_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_strictly_dominates_asym_row_eps

/-- info: 'VerifiedHandshake.wrap_strictly_dominates_asym_col_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_strictly_dominates_asym_col_eps

end VerifiedHandshake
