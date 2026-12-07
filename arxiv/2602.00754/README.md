# Hardness Condensation for Decision Tree Measures by Restrictions (`arXiv:2602.00754v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Hardness Condensation for Decision Tree Measures by Restrictions* by Chandrima Kayal, Rajat Mittal, Manaswi Paraashar, and Nitin Saurabh (`arXiv:2602.00754v1`). Every definition, lemma, fact, claim, proposition, and theorem in the compiled paper is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, and zero `native_decide`.

## Source & Attribution

- **Title**: *Hardness Condensation for Decision Tree Measures by Restrictions*
- **Author(s)**: Chandrima Kayal, Rajat Mittal, Manaswi Paraashar, Nitin Saurabh
- **Copyright**: Copyright © 2026 Chandrima Kayal, Rajat Mittal, Manaswi Paraashar, Nitin Saurabh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.00754v1 (`arXiv:2602.00754v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2602_00754` across the modules under `Papers/arxiv_2602_00754/`. Existing Boolean-function and query-complexity carriers are reused directly from `Mathlib`, `Cslib`, and `CslibFrontier` (`BitString`, `BooleanFunction`, `PartialAssignment`, `DecisionTree`, `RandomizedDecisionTree`, `sensitivity`, `blockSensitivity`, `certificateComplexity`, `degree`, `approxDegree`, `spectralSensitivity`, `randomizedComplexity`, `tribes`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2602_00754/Measures.lean` | Fractional block sensitivity (`fbs`), zero-error randomized query complexity (`R₀`), Boolean function composition, and restriction monotonicity across measures. |
| `Papers/arxiv_2602_00754/UnambiguousCert.lean` | Unambiguous certificate complexities (`UC_b`, `UC`, `UC_min`), relations with `deg` and `D` (Fact 2.1), Ben-David–Hatami–Tal bound `fbs(f) ≤ 2 UC_min(f) - 1` (Lemma 2.17), and restriction monotonicity. |
| `Papers/arxiv_2602_00754/SpectralBounds.lean` | Spectral sensitivity bounds: `s(f) ≤ λ(f)²` (Lemma 2.15), `(1 - 2ε) λ(f) ≤ (1 + 2ε) adeg_ε(f)` and `λ(f) ≤ 5 adeg(f)` (Lemma 2.14), and `deg(f) ≤ 25 adeg(f)²`. |
| `Papers/arxiv_2602_00754/QuantumQuery.lean` | Quantum query model (`Q_ε`, `Q`, `Q_E`), reversible simulation of randomized and deterministic trees (Fact 2.2), polynomial method `adeg(f) ≤ 2 Q(f)` and `deg(f) ≤ 2 Q_E(f)` (Lemma 2.20), and restriction monotonicity. |
| `Papers/arxiv_2602_00754/NegativeRubinstein.lean` | Rubinstein's function and modified Rubinstein function `f_m` (Definitions 2.22–2.23), exact complexity bounds `C₀(f_m) = bs₀(f_m) = m³`, `bs₁(f_m) = C₁(f_m) = m²` (Lemma 3.2), restricted upper bound `C(f_m\|_ρ) ≤ 3 m² + \|ρ.free\| / m` (Lemma 3.3), and negative condensation for `bs`, `fbs`, `C` (Theorems 1.1 and 3.1). |
| `Papers/arxiv_2602_00754/CheatSheet.lean` | General cheat-sheet construction (Definition 4.1), adversary lower bound `D(f_CS) ≥ 2^c` (Lemma 4.4), parameterized Tribes complexity (Proposition 4.3), cheat-sheet Tribes (Equation (4.1)), cell-discarding (Claim 4.5), and unrestricted upper bound (Lemma 4.6). |
| `Papers/arxiv_2602_00754/NegativeCheatSheet.lean` | Restricted deterministic query upper bound for cheat-sheet Tribes (Lemma 4.7) and negative condensation for `D` beyond exponent `2/3` (Theorems 1.2 and 4.8). |
| `Papers/arxiv_2602_00754/PositiveCondensation.lean` | Stronger lossless condensation for `s` and `deg` (Lemma 5.4), restriction padding, Propositions 5.1–5.3 and 5.5–5.7, unified `Θ(M(f))` positive condensation theorem across all 13 measures (Theorem 1.3), and concrete non-vacuity witnesses. |

## Paper-to-Lean Index

| Paper Item | Source Label | Lean Declaration (`Papers.arxiv_2602_00754.*` / upstream) |
| :--- | :--- | :--- |
| Theorem 1.1 | `thm:bs-cert-condensation-intro` | `bs_cert_condensation_intro` |
| Theorem 1.2 | `thm:query-condensation-intro` | `query_condensation_intro` |
| Theorem 1.3 | `thm:exponent-lb` | `exponent_lb` |
| Definitions 2.1–2.2, 2.5 | `defi:sens`, `defi:b-sens`, `defi:cert` | `Cslib.QueryComplexity.{sensitivity,blockSensitivity,certificateComplexity}` |
| Lemma 2.3 | `lem:minimal-sens-block` | `minimalSensitiveBlock_card_le_sensitivity` |
| Definition 2.4 | `defi:fbs` | `fractionalBlockSensitivityAt`, `fractionalBlockSensitivity` |
| Lemma 2.6 | `lem:s-bs-c-relation` | `s_bs_fbs_cert_relations` |
| Definition 2.7 | `defi:uc` | `unambiguousCertComplexityFor`, `unambiguousCertComplexity`, `unambiguousCertComplexityMin` |
| Definition 2.8 | `defi:ddt` | `Cslib.DecisionTree.complexity` |
| Fact 2.1 | `fact:uc-d-relation` | `uc_degree_decisionTree_relations` |
| Definition 2.9 | `defi:rdt` | `Cslib.QueryComplexity.randomizedComplexity`, `zeroErrorRandComplexity` |
| Definition 2.10 | `defi:qdt` | `quantumQueryComplexity`, `boundedErrorQuantumComplexity`, `exactQuantumComplexity` |
| Fact 2.2 | `fact:q-r-d-relations` | `q_r_d_relations` |
| Definition 2.11 | `defi:adeg` | `Cslib.QueryComplexity.{degree,approxDegree}` |
| Fact 2.3 | `fact:adeg-deg-d-relations` | `adeg_deg_d_relations` |
| Definition 2.12 | `defi:spectral-sens` | `Cslib.QueryComplexity.spectralSensitivity` |
| Fact 2.4 | `fact:lambda-s` | `spectralSensitivity_le_sensitivity_recall` |
| Lemma 2.13 | `lem:sens-thm` | `degree_le_spectralSensitivity_sq_recall` |
| Lemma 2.14 | `lem:lambda-adeg` | `one_sub_two_mul_mul_spectralSensitivity_le_approxDegree`, `spectralSensitivity_le_five_mul_approxDegree` |
| Lemma 2.15 | `lem:sens-lambda` | `sensitivity_le_spectralSensitivity_sq` |
| Lemma 2.16 | `lem:midrijanis` | `midrijanis_recall` (`Cslib.DecisionTree.complexity_le_degree_mul_blockSensitivity`, `complexity_le_two_mul_degree_pow_three`) |
| Lemma 2.17 | `lem:fbs-ucmin` | `fractionalBlockSensitivity_le_two_mul_ucMin_sub_one`, `fractionalBlockSensitivity_le_two_mul_ucMin` |
| Lemma 2.18 | `lem:nisan-bs-r` | `nisan_bs_r_recall` (`Cslib.QueryComplexity.blockSensitivity_le_three_mul_randomizedComplexity`) |
| Lemma 2.19 | `lem:bs-adeg` | `nisan_szegedy_bs_adeg_recall` (`Cslib.QueryComplexity.blockSensitivity_le_six_mul_approxDegree_sq`) |
| Lemma 2.20 | `lem:adeg-q` | `approxDegree_le_two_mul_quantumQueryComplexity`, `adeg_and_deg_le_two_mul_quantum` |
| Definition 2.21 | `defi:composition` | `compose` |
| Definition 2.22 | `defi:Rubinstein-function` | `rubinsteinInner`, `rubinstein` |
| Definition 2.23 | `defi:modified-rubinstein` | `modRubinsteinInner`, `modRubinstein` |
| Theorem 3.1 | `thm:bs-cert-condensation` | `bs_cert_condensation` |
| Lemma 3.2 | `lem:bounds-mod-rub` | `bounds_modRubinstein` |
| Lemma 3.3 | `lem:bounds-restricted` | `certificateComplexity_modRubinstein_comp_fill_le` |
| Definition 4.1 | `defi:cheat-sheet` | `cheatSheet` |
| Definition 4.2 | `defi:tribes` | `tribesParam` |
| Proposition 4.3 | `prop:tribes-complexity` | `tribesParam_complexity` |
| Equation (4.1) | `eq:cheat-sheet-tribes` | `cheatSheetTribes` |
| Lemma 4.4 | `lem:D-cs-lb` | `complexity_cheatSheet_ge`, `complexity_cheatSheetTribes_ge` |
| Claim 4.5 | `claim:discarding-cheatsheets` | `discardPairTree`, `discardPair_depth_le`, `discardPair_preserves` |
| Lemma 4.6 | `lem:D-cs-ub` | `complexity_cheatSheetTribes_le` |
| Lemma 4.7 | `lem:D-cs-restricted-ub` | `complexity_cheatSheetTribes_comp_fill_le` |
| Theorem 4.8 | `thm:query-condensation` | `query_condensation` |
| Proposition 5.1 | `prop:bs-cert-exponent-lb` | `bs_cert_exponent_lb` |
| Proposition 5.2 | `prop:query-exponent-lb` | `query_exponent_lb` |
| Proposition 5.3 | `prop:rquery-exponent-lb` | `rquery_exponent_lb` |
| Lemma 5.4 | `lem:s-deg-stronger` | `exists_restriction_sensitivity_eq`, `exists_restriction_degree_eq` |
| Proposition 5.5 | `prop:adeg-exponent-lb` | `adeg_exponent_lb` |
| Proposition 5.6 | `prop:exact-qq-exponent-lb` | `exact_qq_exponent_lb` |
| Proposition 5.7 | `prop:qq-exponent-lb` | `qq_exponent_lb` |

## Formalization Notes

- **Explicit non-asymptotic constants**: All asymptotic `O`/`Ω`/`Θ` statements in the paper are formalized with explicit, non-asymptotic universal constants (for example, `M(f) ≤ |ρ.free| ≤ 2 M(f)` for integer-valued measures and `M(f) / 2 ≤ |ρ.free| ≤ 2 M(f)` for real-valued `fbs` and `λ` in `exponent_lb`, and explicit polynomial/polylogarithmic bounds in `bs_cert_condensation` and `query_condensation`).
- **Non-constancy hypothesis in Lemma 2.17 (`fractionalBlockSensitivity_le_two_mul_ucMin_sub_one`)**: The paper states `fbs(f) ≤ 2 UC_min(f) - 1` without explicitly excluding constant functions; on a constant function, `fbs(f) = 0` and `UC_min(f) = 0`, so `0 ≤ -1` does not hold (witnessed formally by `fractionalBlockSensitivity_le_two_mul_ucMin_sub_one_counterexample`). The formalization therefore adds the non-constancy hypothesis `¬ Function.IsConst f` to `fractionalBlockSensitivity_le_two_mul_ucMin_sub_one`, and also provides the unconditional bound `fbs(f) ≤ 2 UC_min(f)` in `fractionalBlockSensitivity_le_two_mul_ucMin`.
- **Small parameter handling in Lemma 3.2 (`bounds_modRubinstein`)**: In Section 3, the proof of `C₀(f_m) = bs₀(f_m) = m³` treats `m = 2` alongside `m ≥ 3` (using a size-2 certificate in case T3(i) when `m = 2`) so that the exact equalities hold for all `m ≥ 1`.
- **Explicit verifier and parameter hypotheses in Lemma 4.4 (`complexity_cheatSheet_ge`) and `verifyTribes`**: In the general cheat-sheet adversary lower bound `complexity_cheatSheet_ge`, the formalization makes explicit the hypotheses implicitly used in the paper's adversary argument: `1 ≤ c` (so `t = 2^c ≥ 2`; when `c = 0`, `t = 1` and `cheatSheet` is vacuously constant `true`, as witnessed by `complexity_cheatSheet_ge_counterexample_c_zero`) and the existence of both a valid and an invalid certificate description for every input `x` to the base function `f` (ensuring that an unqueried cheat-sheet cell can be assigned to realize either output value `0` or `1`). For the concrete cheat-sheet Tribes instantiation (`cheatSheetTribes`, verified by `verifyTribes` within the exact slot width `r² ⌈log₂(r³)⌉` of Equation (4.1)), these conditions are discharged under the parameter assumption `2 ≤ r` (`k = r² ≥ 4`, `csB1 r < csSlotWidth r`, with one padding bit fixed to `false` in `1`-certificate descriptions so that invalid descriptions exist even when `r² = 2^(csB1 r)` on the all-ones input) in `complexity_cheatSheetTribes_ge`.
