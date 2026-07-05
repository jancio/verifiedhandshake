# Verified Handshake — Lean 4 Artifact

This repository contains the Lean 4 mechanization accompanying two ICML 2026 workshop papers (both non-archival):

- **"Lean-Verified Handshake: A Mechanized Commitment Kernel Against Coordination Failure Among Opaque AI Agents"**
  (Jan Ondras), *Workshop on Failure Modes of Agentic AI (FAGEN)* @ ICML 2026.
  Paper: <https://openreview.net/forum?id=aBuH5q4WxK>.
- **"Axiom-Audited Trustworthy Formalization of Game-Theoretic Commitment in Lean"**
  (Jan Ondras), *3rd AI for Math Workshop (AI4Math): Toward Self-Evolving Scientific Agents* @ ICML 2026.
  Paper: <https://openreview.net/forum?id=adCv2IV5V3>.

The artifact mechanizes a verifiable-commitment wrapper that, when interposed between opaque AI agents, makes attesting Cooperate weakly dominant and renders mutual cooperation the unique Pareto-undominated Nash equilibrium of the wrapped meta-game, for any 2×2 symmetric game (and its asymmetric extension) satisfying the Stag-Hunt payoff ordering, and for any n-player Stag-Hunt-ordered game with all-cooperator and all-defector endpoints (symmetric and asymmetric).

Every result is checked by `lake build`, and its foundational-axiom footprint is asserted at build time (see *Axiom hygiene* below): there are no `sorry`s and no custom axioms.

## Contents

```
VerifiedHandshake/
├── Game.lean         -- Action {C, D}, SymGame (4 rationals), payoff,
│                        StagHuntOrdering predicate
├── Commitment.lean   -- Attestation (= Action), wrap (4 explicit cases)
├── Theorem.lean      -- 2-player symmetric: wrap_comm, wrap_eq_C_iff,
│                        wrap_weakly_dominates, wrap_strict_when_opponent_commits,
│                        wrap_pareto_unique
├── Asymmetric.lean   -- 2-player asymmetric: AsymGame, AsymStagHuntOrdering,
│                        wrap_weakly_dominates_asym_{row,col} and the matching
│                        strict / Pareto-unique theorems, stagHunt_toAsym
├── Incentive.lean    -- ε-incentive sharpening (strict dominance under commitment)
├── TrustedOracle.lean — TrustedOracle typeclass, truthful predicate,
│                        wrap_*_agent corollaries, cooperate_realized_under_truthful_oracle
├── Deployments.lean  -- deterministicChainOracle instance + lyingAttest counterexamples
│                        (lyingAttest_not_truthful, lyingAttest_n_not_truthful)
├── NPlayer.lean      -- n-player symmetric: SymGameN, StagHuntOrderingN,
│                        wrapN, payoffN_wrapped, wrapN_eq_C_iff, wrapN_comm,
│                        wrapN_weakly_dominates, wrapN_strict_when_others_commit,
│                        wrapN_pareto_unique, agent-level corollaries,
│                        cooperate_realized_n_truthful, wrapN_two_eq_wrap,
│                        SymGame.toSymGameN, stagHuntOrdering_toN,
│                        payoffN_two_eq_payoff, wrap_*_via_n corollaries
├── NPlayerAsym.lean  -- n-player asymmetric: AsymGameN, AsymStagHuntOrderingN,
│                        asymPayoffN_wrapped, wrapN_*_asym family,
│                        symGameN_toAsym, stagHuntN_toAsym,
│                        AsymGame.toAsymGameN, asymStagHuntOrdering_toN
├── Examples.lean     -- exampleGame (10/0/8/5), exampleAsymGame, exampleGameN3,
│                        and end-to-end usability examples showing how to apply
│                        each theorem to the running example + lift sanity checks
└── Audit.lean        -- 56 #guard_msgs assertions on #print axioms output
VerifiedHandshake.lean -- root module: imports all of the above
lakefile.toml          -- Lake config (mathlib v4.29.1)
lean-toolchain         -- leanprover/lean4:v4.29.1
```

Maps to paper sections (both papers share this layout): `Game.lean`/`Commitment.lean`/`Asymmetric.lean` ↔ §3 (definitions); `Theorem.lean`/`Asymmetric.lean`/`NPlayer.lean`/`NPlayerAsym.lean`/`TrustedOracle.lean` ↔ §4 (mechanized theorems); `Examples.lean` ↔ §3 running example (Table 1); `Deployments.lean` ↔ §4 deployment-side counterexample; `Audit.lean` ↔ §4.1 axiom-hygiene audit and the per-declaration audit appendix.

## Build

Requires [`elan`](https://github.com/leanprover/elan) (Lean version manager) and a network connection on first build to fetch the prebuilt mathlib cache.

```bash
lake exe cache get   # ~5–10 min on cold cache; pulls ~8 GB of .olean files
lake build           # ~30 s once cache is warm
```

## Axiom hygiene

`Audit.lean` uses `#guard_msgs in #print axioms ...` to **assert** axiom hygiene at build time: each `#print axioms` is annotated with the expected info message via a `/-- info: ... -/` doc-comment. If any theorem's axiom dependencies ever change, `lake build` fails at `Audit.lean` with a diff. The 56 guarded declarations cover every theorem and lift in the development; the permitted axiom set is `[propext, Classical.choice, Quot.sound]` (Lean 4 kernel + Classical), or no axioms.

Representative entries (full list in `Audit.lean`):

```
'VerifiedHandshake.wrap_comm'                      does not depend on any axioms
'VerifiedHandshake.wrap_eq_C_iff'                  depends on axioms: [propext]
'VerifiedHandshake.wrap_weakly_dominates'          depends on axioms: [propext, Classical.choice, Quot.sound]
'VerifiedHandshake.wrap_pareto_unique'             depends on axioms: [propext, Classical.choice, Quot.sound]
'VerifiedHandshake.cooperate_realized_under_truthful_oracle' does not depend on any axioms
'VerifiedHandshake.lyingAttest_not_truthful'       does not depend on any axioms
'VerifiedHandshake.wrapN_eq_C_iff'                 does not depend on any axioms
'VerifiedHandshake.wrapN_weakly_dominates'         depends on axioms: [propext, Classical.choice, Quot.sound]
'VerifiedHandshake.wrapN_pareto_unique'            depends on axioms: [propext, Classical.choice, Quot.sound]
'VerifiedHandshake.wrapN_weakly_dominates_asym'    depends on axioms: [propext, Classical.choice, Quot.sound]
'VerifiedHandshake.wrapN_two_eq_wrap'              depends on axioms: [propext]
'VerifiedHandshake.wrapN_comm'                     depends on axioms: [Quot.sound]
'VerifiedHandshake.SymGame.toSymGameN'             does not depend on any axioms
'VerifiedHandshake.AsymGame.toAsymGameN'           depends on axioms: [propext]
'VerifiedHandshake.wrap_weakly_dominates_via_n'    depends on axioms: [propext, Classical.choice, Quot.sound]
```

`wrap_comm`, `wrapN_eq_C_iff`, `cooperate_realized_under_truthful_oracle`, `cooperate_realized_n_truthful`, `lyingAttest_not_truthful`, `lyingAttest_n_not_truthful`, and the symmetric/asymmetric lifts are axiom-free or `[propext]`-only. Theorems whose proofs invoke `linarith` transitively pull in the kernel-Classical set `[propext, Classical.choice, Quot.sound]`. There are no `sorry`s, no custom axioms, and no unverified appeals to mathlib lemmas beyond decidable equality on the action type and `linarith`'s internal use of $\mathbb{Q}$-linear arithmetic. To verify by hand, copy each `#print axioms` outside the `#guard_msgs` block.

## Theorem statements (informal)

Let `g : SymGame` carry payoffs `g.cc, g.cd, g.dc, g.dd : ℚ`, ordered by `StagHuntOrdering` so that `g.cd < g.dd < g.dc < g.cc`. Let `wrap` be the handshake combinator: `wrap a b = .C` iff `a = .C ∧ b = .C`, else `.D`.

### 2-player symmetric (`Theorem.lean`)
- **`wrap_comm`** — `wrap a b = wrap b a`. Wrapper depends only on the multiset of attestations.
- **`wrap_eq_C_iff`** — `wrap a b = .C ↔ a = .C ∧ b = .C`.
- **`wrap_weakly_dominates`** — for any opponent attestation, attesting `.C` weakly dominates attesting `.D`.
- **`wrap_strict_when_opponent_commits`** — strictly when the opponent attests `.C`.
- **`wrap_pareto_unique`** — `(.C, .C)` is the unique Pareto-undominated profile.

### 2-player asymmetric (`Asymmetric.lean`)
- **`wrap_weakly_dominates_asym_{row,col}`**, **`wrap_strict_when_opponent_commits_asym_{row,col}`**, **`wrap_pareto_unique_asym_{row,col}`** — six theorems covering both player roles for an `AsymGame` (a pair of `SymGame` payoff matrices, one per player) under `AsymStagHuntOrdering`.
- **`stagHunt_toAsym`** — every symmetric Stag-Hunt is an asymmetric Stag-Hunt with both rows equal.

### Trust model and deployments (`TrustedOracle.lean`, `Deployments.lean`)
- **`wrap_weakly_dominates_agent`**, **`wrap_pareto_unique_agent`**, and the corresponding n-player versions — agent-side restatements over a `TrustedOracle` typeclass.
- **`cooperate_realized_under_truthful_oracle`**, **`cooperate_realized_n_truthful`** — under a truthful oracle, any rational agent attesting `.C` realises cooperation.
- **`lyingAttest_not_truthful`**, **`lyingAttest_n_not_truthful`** — a deterministic-chain instance with a deliberately-lying attester is **not** truthful (axiom-free counterexample).

### n-player symmetric (`NPlayer.lean`)
- **`wrapN`**, **`payoffN_wrapped`**, **`wrapN_eq_C_iff`** — wrapper for `Fin n → Attestation`; `wrapN atts = .C` iff every `atts i` is `.C`.
- **`wrapN_comm`** — permutation-invariance: `wrapN (atts ∘ σ) = wrapN atts` for any `σ : Equiv.Perm (Fin n)`.
- **`wrapN_weakly_dominates`**, **`wrapN_strict_when_others_commit`**, **`wrapN_pareto_unique`** — n-player generalizations of the 2-player core theorems.
- **`wrapN_two_eq_wrap`** — at `n = 2`, `wrapN` collapses to the 2-player `wrap` (parity theorem).
- **Lifts and corollaries**: `SymGame.toSymGameN` (diagonal lift), `stagHuntOrdering_toN` (preservation), `payoffN_two_eq_payoff` (payoff-collapse helper), and the unification corollaries `wrap_weakly_dominates_via_n`, `wrap_strict_when_opponent_commits_via_n`, `wrap_pareto_unique_via_n` proving the 2-player results from their n-player counterparts.

### n-player asymmetric (`NPlayerAsym.lean`)
- **`AsymGameN`**, **`AsymStagHuntOrderingN`**, **`asymPayoffN_wrapped`** — per-player payoff functions over `Fin n` with role-dependent payoffs.
- **`wrapN_weakly_dominates_asym`**, **`wrapN_strict_when_others_commit_asym`**, **`wrapN_pareto_unique_asym`** and their `_agent` corollaries — the asymmetric n-player core.
- **`symGameN_toAsym`**, **`stagHuntN_toAsym`** — every symmetric n-player Stag-Hunt is asymmetric.
- **`AsymGame.toAsymGameN`**, **`asymStagHuntOrdering_toN`** — asymmetric 2-player → asymmetric n-player lift and preservation.
- **`asymPayoffN_two_eq_asymPayoff{Row,Col}`** and the six `wrap_*_asym_{row,col}_via_n` corollaries — bridge lemmas and unification corollaries proving the 2-player asymmetric results from their n-player counterparts at `n = 2`, completing the symmetric+asymmetric unification surface.

A concrete instance (`exampleGame := { cc := 10, cd := 0, dc := 8, dd := 5 }`) is provided in `Examples.lean`, with sanity checks on the payoff and wrapper definitions plus end-to-end usability examples showing how to apply each theorem.

## Citation

Failure Modes of Agentic AI workshop version (coordination-failure framing):

```bibtex
@inproceedings{ondras2026leanverified,
    title={Lean-Verified Handshake: A Mechanized Commitment Kernel Against Coordination Failure Among Opaque {AI} Agents},
    author={Jan Ondras},
    booktitle={Workshop on Failure Modes of Agentic AI at ICML 2026},
    year={2026},
    url={https://openreview.net/forum?id=aBuH5q4WxK}
}
```

AI for Math workshop version (verification-methodology framing):

```bibtex
@inproceedings{ondras2026axiomaudited,
    title={Axiom-Audited Trustworthy Formalization of Game-Theoretic Commitment in Lean},
    author={Jan Ondras},
    booktitle={3rd AI for Math Workshop: Toward Self-Evolving Scientific Agents},
    year={2026},
    note={Workshop at ICML 2026},
    url={https://openreview.net/forum?id=adCv2IV5V3}
}
```

## License

The Lean source in this repository is released under the MIT License (see `LICENSE`).
