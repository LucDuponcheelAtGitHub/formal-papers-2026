# Unrestricted Boolean Multiplicative Complexity of Four-Term Binary Polynomial Multiplication

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Gregory Morse, *"Unrestricted Boolean Multiplicative Complexity of Four-Term Binary Polynomial Multiplication: Rational Places, Hasse Jets, and the Failure of Nonlinear Feedback"* (`arXiv:2608.30238`).

## Source & Attribution

- **Title**: *Unrestricted Boolean Multiplicative Complexity of Four-Term Binary Polynomial Multiplication: Rational Places, Hasse Jets, and the Failure of Nonlinear Feedback*
- **Author(s)**: Gregory Morse
- **Copyright**: Copyright © 2026 Gregory Morse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.30238 (`arXiv:2608.30238v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that the unrestricted XOR--AND multiplicative complexity of four-term binary polynomial multiplication over `𝔽₂` is exactly `9`:

```lean
theorem mc_mul_four :
    Cslib.Circuits.Boolean.Zhegalkin.multiplicativeComplexity (mulBool 4) = 9
```

It also establishes the full exact frontier `(0, 1, 3, 6, 9)` for `n = 0, 1, 2, 3, 4` (`mc_mul_frontier`), proves the exact equivalence between the paper's unrestricted `XorAndFlag` model and upstream `Cslib.Circuits.Boolean.Zhegalkin.multiplicativeComplexity`, and formalizes the Section 10 three-defect five-term envelope conjecture (`ThreeDefectBooleanEnvelopeConjecture`) as a `Prop` hypothesis implying `13 ≤ multiplicativeComplexity (mulBool 5)`.

All declarations live strictly in `namespace Papers.arxiv_2608_30238` and are re-exported by `Papers/arxiv_2608_30238.lean`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2608_30238.ThreeDefectBooleanEnvelopeConjecture` (Section 10, Conjecture `conj:multidefect`), used strictly as an explicit `Prop` hypothesis in `mc_mul_five_ge_thirteen_of_conjecture` and `threeDefectQuadraticCapacity_le_seven_of_conjecture`, and not used in `mc_mul_four` or any result for `n ≤ 4`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_30238.lean` | Package umbrella re-exporting all 16 submodules. |
| `BoolANF.lean` | Squarefree Boolean ANF ring `BoolANF ι` over `ZMod 2`, idempotence, evaluation algebra equivalence `evalAlgEquiv`, degree filtration `degLe`, homogeneous projections `homogPart`, `quadPart`, `highPart`, linear automorphisms `linAut`, and affine space `affSpace`. |
| `ExteriorAlgebra.lean` | Characteristic-two exterior product `wedge`, alternating matrix `altMatrix`, alternating support `altSupp` and rank `altRank`, decomposability, `wedgeTwoSubspace`, `wedgeWithSubspace`, and **Lemma `lem:support`** (`rank_four_support`). |
| `DicksonNormalForm.lean` | Symplectic pivot involutions and Dickson normal form over `𝔽₂` for homogeneous `2`-forms (`exists_linAut_dickson_normal_form`, `even_altRank`). |
| `QuadraticEquiv.lean` | **Proposition `prop:quadequiv`** (`isQuadraticFlag_iff_exists_decomposable_span`): equivalence of purely quadratic XOR--AND flags with decomposable `2`-form spans. |
| `CircuitFlag.lean` | Unrestricted XOR--AND flag `XorAndFlag`, exact equivalence `multiplicativeComplexity_le_iff_exists_flag` with `Cslib.Circuits.Boolean.Zhegalkin.multiplicativeComplexity`, target dimension `targetDim`, usefulness `IsUsefulExt`, **Lemma `lem:one`** (`targetDim_sup_singleton_le`), **Lemma `lem:replace`** (`firstEntry_replacement`), and **Lemma `lem:commute`** (`commute_affine_gate_to_pos`). |
| `PolyMulBase.lean` | Binary polynomial multiplication `mulBool n`, target space `mulTargetSpace n`, universal lower bound `2n - 1 ≤ MC(Mul_n)`, **Proposition `prop:smallbase`** (`mc_mul_zero`, `mc_mul_one`, `mc_mul_two`), and **Proposition `prop:n3`** (`mc_mul_three`). |
| `HankelGeometry.lean` | Four-term target space `T4`, rational places `r0, r1, rInf`, `R4`, support spaces `P0, P1, PInf, K0, K1, KInf, Kdeg2, Dstar`, Hankel matrix `hankelMatrix`, block rank identity **`eq:rankdouble`** (`altRank_targetForm`), `PGL₂(𝔽₂)` automorphisms `swap0InfAut, swap01Aut, swap1InfAut`, **Lemma `lem:rankone`** (`rankOne_target_iff`), and **Proposition `prop:prefix`** (`rationalPlace_prefix`, `useful_prefix_state_counts`). |
| `RankTwoHankel.lean` | **Lemma `lem:ranktwo`** (`hankel_rank_le_two_iff`, `card_rankTwoWords`), support classification of all nine outside-`R4` rank-two targets (`rankTwo_outside_R4_support`), support disjointness (`no_ranktwo_supp_meets_P0_and_P1`, `rankTwo_outside_R4_meets_P0`), and the degree-two closed place identity `T4 ⊓ wedgeTwoSubspace Kdeg2 = Dstar` (`T4_inf_wedgeTwo_Kdeg2`). |
| `FlagNormalization.lean` | Unconditional quadratic 8-gate lower bound (`no_eight_decomposable_span_T4`), **Lemma `lem:normalized`** (`exists_normalized_eight_flag`), **Lemma `lem:highnonzero`** (`seed_highPart_ne_zero`), direct sum `I_0 ⊕ I_1 ⊕ I_∞` (`cubic_rationalPlace_direct_sum`), and `(a_0, b_0)` slice homomorphism `slice0`. |
| `TargetWedgeSlice.lean` | Exact target-wedge coefficient formulas (`wedge_targetForm_coeff_aabb`), `T4`-against-`R4` wedge classification (`wedge_T4_r0_eq_zero`, `wedge_T4_R4_eq_zero`), `wedge_r0_r1_rInf_ne_zero`, three-slice reduction (`three_slice_c_form`), rational-place absorption, plane disjointness (`P0_P1_PInf_disjoint`), and `GL₂(𝔽₂)` factor alignment (`align_factors_GL2`). |
| `QuarticExclusion.lean` | **Proposition `prop:quartic`** (`quartic_exclusion`): no useful gate five exists if the seed gate has nonzero quartic part (`homogPart 4 (u * v) ≠ 0`), covering both low--low and seed-using branches across both `S_3`-orbits `𝒫_A` and `𝒫_B`. |
| `CubicAnnihilators.lean` | Target annihilator `targetAnn`, first-jet space `S4`, **Lemma `lem:lownf`** (`low_product_normal_form`), bidegree-`(3, 2)`/`(2, 3)` exterior evaluator `wedge5All`, and **Lemma `lem:tail`** (`tail_place_classification`). |
| `CubicFeedback.lean` | **Lemma `lem:anndichotomy`** (`annihilator_dichotomy`), anchored seed representative **`eq:seedrep`** (`exists_anchored_seed_rep`), and **Proposition `prop:nogfirst`** (`no_seed_using_first_feedback`). |
| `FirstJetForcing.lean` | **Proposition `prop:firstjet`** (`first_low_low_feedback`): any useful gate five forces, after a `PGL₂(𝔽₂)` rational-place symmetry, `h = M ∧ r_0` with `M ∈ K_0 \ P_0` and state `V_5 = Aff + S_4 + ⟨g⟩`. |
| `JetSaturation.lean` | **Lemma `lem:JS`** (`jet_separation`), **Lemma `lem:Szero`** (`zero_wedge_structure_S`), **Proposition `prop:nolowsecond`** (`no_low_low_second_feedback`), **Proposition `prop:nogsecond`** (`no_seed_using_second_feedback`), **Theorem `thm:jetsaturation`** (`no_second_useful_gate`), and unconditional non-vacuity witness `jetsaturation_nonvacuous`. |
| `MainTheorem.lean` | **Theorem `thm:main`** (`mc_mul_four : multiplicativeComplexity (mulBool 4) = 9`), exact frontier `mc_mul_frontier`, Section 10 capacity `threeDefectQuadraticCapacity` (`ρ_3(5)`), **Conjecture `conj:multidefect`** (`ThreeDefectBooleanEnvelopeConjecture`), and conditional five-term lower bound `mc_mul_five_ge_thirteen_of_conjecture`. |

## Claim-by-Claim Correspondence

| Source Item (`n4_boolean_multiplicative_complexity.tex`) | Lean Declaration (`Papers.arxiv_2608_30238.*`) |
| :--- | :--- |
| Section 2.1–2.2 (`BoolANF`, `XorAndFlag`, `MC`) | `BoolANF`, `evalAlgEquiv`, `XorAndFlag`, `multiplicativeComplexity_le_iff_exists_flag` |
| Lemma `lem:one` | `targetDim_sup_singleton_le`, `isUsefulExt_iff`, `isUsefulExt_iff_exists_target` |
| Lemma `lem:replace` | `firstEntry_replacement` |
| Lemma `lem:commute` | `commute_affine_gate_to_pos` |
| Proposition `prop:quadequiv` | `isQuadraticFlag_iff_exists_decomposable_span` |
| Lemma `lem:support` | `rank_four_support` |
| Proposition `prop:smallbase` | `mc_mul_zero`, `mc_mul_one`, `mc_mul_two` |
| Proposition `prop:n3` | `mulTargetSpace_three_decomposable_iff`, `mc_mul_three` |
| Equation `eq:rankdouble` | `altRank_targetForm` |
| Lemma `lem:rankone` | `rankOne_target_iff`, `rankOne_target_nonzero` |
| Proposition `prop:prefix` | `rationalPlace_prefix`, `no_useful_ext_from_R4`, `useful_prefix_state_counts` |
| Lemma `lem:ranktwo` | `hankel_rank_le_two_iff`, `card_rankTwoWords`, `rankTwo_outside_R4_support`, `T4_inf_wedgeTwo_Kdeg2` |
| Lemma `lem:normalized` | `exists_normalized_eight_flag` |
| Lemma `lem:highnonzero` | `seed_highPart_ne_zero` |
| Proposition `prop:quartic` | `quartic_exclusion` |
| Lemma `lem:lownf` (`eq:nfquad`) | `low_product_normal_form` |
| Lemma `lem:tail` | `tail_place_classification` |
| Lemma `lem:anndichotomy` | `annihilator_dichotomy` |
| Equation `eq:seedrep` | `exists_anchored_seed_rep` |
| Proposition `prop:nogfirst` | `no_seed_using_first_feedback` |
| Proposition `prop:firstjet` | `first_low_low_feedback` |
| Lemma `lem:JS` | `jet_separation` |
| Lemma `lem:Szero` | `zero_wedge_structure_S` |
| Proposition `prop:nolowsecond` | `no_low_low_second_feedback` |
| Proposition `prop:nogsecond` | `no_seed_using_second_feedback` |
| Theorem `thm:jetsaturation` | `no_second_useful_gate`, `jetsaturation_nonvacuous` |
| Theorem `thm:main` | `mc_mul_four`, `mc_mul_frontier` |
| Section 10 (`ρ_3(5)`, Conjecture `conj:multidefect`) | `threeDefectQuadraticCapacity`, `ThreeDefectBooleanEnvelopeConjecture`, `mc_mul_five_ge_thirteen_of_conjecture` |

## Related formalizations

- [https://github.com/GregoryMorse/unrestricted-boolean-mul](https://github.com/GregoryMorse/unrestricted-boolean-mul) — Independent Lean 4 formalization (Unrestricted Boolean multiplicative complexity of four-term polynomial multiplication) of arXiv:2608.30238.
