# Self-Bounding Regret Matching+ in Potential Games and Product-Simplex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Pahan Dewasurendra and Subhashini Jayawardhana,
*"Self-Bounding Regret Matching+ in Potential Games and Product-Simplex Optimization"*
(`arXiv:2608.17417`), covering all 10 numbered results (Lemma 1 through Proposition 10) together
with the phased lazy remark (`eq:phased`), proved `sorry`-free under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Self-Bounding Regret Matching+ in Potential Games and Product-Simplex Optimization*
- **Author(s)**: Pahan Dewasurendra, Subhashini Jayawardhana
- **Copyright**: Copyright © 2026 Pahan Dewasurendra, Subhashini Jayawardhana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17417 (`arXiv:2608.17417`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

This formalization builds directly on canonical upstream carriers rather than re-defining game
theory or analysis primitives:

- **Game theory (`Cslib` / `CslibFrontier`)**: `Cslib.GameTheory.IsMixedStrategy`,
  `Cslib.GameTheory.PayoffGame`, `Cslib.GameTheory.CostGame.IsExactPotential`,
  `Cslib.GameTheory.CostGame.expectedCost`, `Cslib.GameTheory.CostGame.deviationCost`,
  `Cslib.GameTheory.CostGame.IsMixedNash`, `Cslib.GameTheory.productWeight`, and their algebraic
  and sum-product lemmas (`sum_productWeight`, `sum_mul_sum_productWeight_update`,
  `sum_productWeight_mul_apply`).
- **Analysis (`Mathlib`)**: `EuclideanSpace ℝ ι`, `PiLp 2`, `gradient`, `HasGradientAt`,
  `LipschitzOnWith`, `Convex`, `IsCompact`, `summable_of_sum_range_le`, and
  `Real.tsum_le_of_sum_range_le`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2608_17417` and are exported by
`Papers/arxiv_2608_17417.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Finite-dimensional norms (`l1Norm`, `l2Norm`, `linfNorm`), simplex normalization Lipschitz bounds (`eq:normlip`), RM+ dynamics, consistent regret states, and smooth ascent/descent lemma on convex sets. |
| `ConservationLaw.lean` | **Lemma 1**, **Theorem 2** (including sharpness), **Corollary 3** (including sharpness), and **Proposition 10**. |
| `SmoothSimplex.lean` | Single-simplex KKT gap (`eq:kktgap`), high-state smooth cost inequality (`eq:smoothcost`), and **Theorem 4**. |
| `ProductSimplex.lean` | Cyclic block RM+ on `∏_{i=1}^n Δ_{m_i}`, trajectory-dependent positive-state bound `δ`, product KKT gap (`eq:productgap`), endpoint transfer (`eq:endpointtransfer`), and **Theorem 5**. |
| `PotentialGames.lean` | Exact potential games (`IsExactPotentialGame`), multilinear potential identity (`eq:potentialidentity`), `ε`-Nash equilibria (`IsEpsNash`), **Theorem 6**, and **Corollary 7**. |
| `PotentialNash.lean` | **Theorem 8** (`ε`-lazy certified Nash), phased lazy RM+ (`eq:phased`), total variation subadditivity for product distributions, and **Theorem 9** (ordinary cyclic RM+ Nash convergence). |
| `Witnesses.lean` | Concrete, non-degenerate joint-hypothesis non-vacuity witnesses for all headline theorems. |

## Paper-to-Lean Correspondence

| Paper Claim | Source Location | Lean Declaration (`Papers.arxiv_2608_17417.*`) | Status |
| :--- | :--- | :--- | :--- |
| Normalization Lipschitz (`eq:normlip`) | `main.tex:470` | `l1Norm_normalize_sub_le`, `l1Norm_normalize_sub_le_two_div` | Proved |
| **Lemma 1** (`lem:identity`, `eq:identity`, `eq:stepgain`) | `main.tex:125` | `rmPlus_exact_accounting`, `rmPlus_exact_accounting_eq`, `rmPlus_stepgain` | Proved |
| **Theorem 2** (`thm:charge`, `eq:sharpcharge`, `eq:pathgain`) | `main.tex:146` | `rmPlus_sharp_charge`, `rmPlus_path_regret_bound`, `rmPlus_sharp_charge_optimal`, `rmPlus_sharp_charge_no_smaller_const` | Proved |
| **Corollary 3** (`cor:variation`, `eq:variationbound`) | `main.tex:176` | `rmPlus_centered_variation_bound`, `rmPlus_adversarial_regret_bound`, `rmPlus_centered_variation_sharp` | Proved |
| **Theorem 4** (`thm:smooth`, `eq:smoothstate`–`eq:kktrate`) | `main.tex:231` | `smooth_simplex_uniform_regret_and_kkt_rate` | Proved |
| **Theorem 5** (`thm:product`, `eq:productrate`) | `main.tex:307` | `cyclic_product_simplex_optimization` | Proved |
| Endpoint transfer (`eq:endpointtransfer`) | `main.tex:322` | `cyclicBlock_endpoint_transfer` | Proved |
| Potential identity (`eq:potentialidentity`) | `main.tex:332` | `multilinearPotential_update_sub` | Proved |
| **Theorem 6** (`thm:potentialregret`, `eq:potentialregret`, `eq:potentiall1`) | `main.tex:339` | `potential_game_constant_regret`, `potential_game_zero_init_regret` | Proved |
| **Corollary 7** (`cor:activation`, `eq:activation`) | `main.tex:361` | `potential_game_summable_activation_gaps` | Proved |
| **Theorem 8** (`thm:lazy`, `eq:lazybound`, `eq:lazyzero`) | `main.tex:379` | `potential_game_lazy_nash` | Proved |
| Phased lazy RM+ (`eq:phased`) | `main.tex:403` | `potential_game_phased_lazy_nash` | Proved |
| **Theorem 9** (`thm:nonlazy`, `eq:nonlazy`) | `main.tex:412` | `potential_game_ordinary_cyclic_nash` | Proved |
| **Proposition 10** (`prop:robust`) | `main.tex:610` | `rmPlus_approx_gain_dominance` | Proved |
| Non-vacuity witnesses | — | `witness_conservation_and_sharp_charge`, `witness_smooth_simplex_theorem4`, `witness_product_simplex_theorem5`, `witness_potential_games_theorems6_to_9` | Proved |

## Formalization Notes

All 10 numbered statements and the phased lazy remark (`eq:phased`) in `arXiv:2608.17417` hold
faithfully as stated; no compiled claim required weakening or refutation. A few natural conventions
and minor strengthenings are noted for reference:

1. **Zero-based indexing**: Discrete steps and players are indexed by `0, 1, ..., T - 1` and
   `Fin n` rather than `1, ..., T` and `{1, ..., n}`, matching standard Lean conventions with
   identical finite sums and cycle boundaries (`k * n`).
2. **Action-set cardinalities**: Inequalities in Theorems 2, 4, 5, 6, 8, 9 and Corollaries 3, 7
   hold for all nonempty finite action sets (`m_i ≥ 1`), strictly generalizing `m_i ≥ 2`. Sharpness
   statements (`rmPlus_sharp_charge_optimal`, `rmPlus_sharp_charge_no_smaller_const`,
   `rmPlus_centered_variation_sharp`) retain the necessary hypothesis `2 ≤ Fintype.card ι`.
3. **Mild hypothesis weakenings**: Proposition 10 (`rmPlus_approx_gain_dominance`) does not require
   nonnegativity of the slack terms `e_t`, and Theorem 9 (`potential_game_ordinary_cyclic_nash`)
   holds for every `ε > 0` (generalizing `0 < ε ≤ 1`) because the `ℓ₁` strategy movement bound
   `rmPlus_strategy_l1Norm_diff_le_of_delta` covers origin-leaving steps directly without an
   auxiliary `η < δ` split.
4. **Proof-level edge cases**:
   - In Theorems 4 and 5, the degenerate case `G = 0` (constant gradient coordinates on the simplex)
     is handled separately so that all step increments and KKT gaps vanish identically even when
     `L = 0` gives `H = 0`.
   - In Appendix D (`main.tex:562`–`566`), the squared distance in the endpoint transfer bound is
     needed between the cycle-end profile `x^{k+1}` and the pre-update profile `z_{i,k}` (summing
     over blocks `j ≥ i` rather than `j > i`); since `∑_{j ≥ i} ‖q_{j,k}‖₂² ≤ S_k`, the stated
     bound (`eq:endpointtransfer`) and constant `C_Π` are unchanged.
