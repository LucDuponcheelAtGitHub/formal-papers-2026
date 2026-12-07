# Formalization of `arXiv:2607.05928v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tiantian Zhou and Yutian Lei, *"Reversed inequality of the Herbst-type and the related Euler-Lagrange system"* (`arXiv:2607.05928v1`, `20246.tex`).

## Formalization Notes

The notes below record mathematical discrepancies found in `20246.tex` (`arXiv:2607.05928v1`, Tiantian Zhou and Yutian Lei, *"Reversed inequality of the Herbst-type and the related Euler-Lagrange system"*), together with the formal counterexamples and repairs proved under standard Lean axioms in `namespace Papers.arxiv_2607_05928`.

### 1. Unweighted Schwarz Rearrangement in Lemma 2.2, Theorem 1.1, and Theorem 1.2

- **Source location**: Lemma 2.2 (`20246.tex:562-577`), Case 2 of the proof of Theorem 1.1 (`20246.tex:681-754`), and Steps 1–2 of the proof of Theorem 1.2 (`20246.tex:779-785, 831`).
- **Note**: Lemma 2.2 states parts (i)–(iii) for the unweighted symmetric decreasing Schwarz rearrangement `g^*, h^*` (and line 564 prints `p, q ∈ (0, 1)` instead of `p, q' ∈ (0, 1)`). Under all standing reversed-Herbst hypotheses (`1 ≤ n`, `p ∈ (0, 1)`, `q' ∈ (0, 1)`, `α > n`, `1 / p + 1 / q' - 2 α / (q' n) = 1`, `1 / q + 1 / q' = 1`), all three unweighted statements fail because of the radial weight `|y|^{α/q'}` in `V_α(h)`:
  1. For `g = 1_{(1, 2)}` and `h = 1_{(-1, 2)}` on `ℝ¹` (`α = 3/2`, `p = 1/5`, `q' = 1/2`), unweighted rearrangement strictly increases the double integral rather than decreasing it.
  2. For `h = 1_{(-1, 1)}` on `ℝ¹` (`α = 6/5`, `p = 4/11`, `q' = 4/5`), `h` is radially decreasing yet `V_α(h)(0) > V_α(h)(1/2)`, so `V_α(h)` is not radially increasing.
  3. For `h = 1_{(-1, 2)}` on `ℝ¹` (`α = 3/2`, `p = 1/5`, `q' = 1/2`, `q = -1`), `‖V_α(h)‖_{L^q(ℝ¹)} < ‖V_α(h^*)‖_{L^q(ℝ¹)}`.
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2607_05928.counterexample_literal_weighted_riesz` (`WeightedRearrangement.lean`)
  - `Papers.arxiv_2607_05928.counterexample_literal_potential_radially_increasing` (`WeightedRearrangement.lean`)
  - `Papers.arxiv_2607_05928.counterexample_literal_potential_norm_le` (`WeightedRearrangement.lean`)
- **Formalization**: Defining the weighted Schwarz rearrangement
  $$h^*_w(y) := \|y\|^{-\alpha / q'} \bigl(h(\cdot)\,\|\cdot\|^{\alpha / q'}\bigr)^*(y)$$
  (`Papers.arxiv_2607_05928.weightedRearrangement`) preserves `‖h^*_w‖_{L^p} ≤ ‖h‖_{L^p}` (via Hardy–Littlewood / Riesz rearrangement monotonicity) and restores all three parts of Lemma 2.2:
  - `Papers.arxiv_2607_05928.repaired_weighted_riesz_rearrangement`
  - `Papers.arxiv_2607_05928.signedLpNorm_le_weightedRearrangement`
  - `Papers.arxiv_2607_05928.herbstPotential_radially_increasing_of_weighted_decreasing`
  - `Papers.arxiv_2607_05928.herbstPotential_weightedRearrangement_radially_increasing`
  - `Papers.arxiv_2607_05928.signedLpNorm_herbstPotential_weightedRearrangement_le`
  With `weightedRearrangement` replacing unweighted `h^*` in Case 2 of Theorem 1.1 and in `step1_normalized_weighted_rearrangement` of Theorem 1.2, both Theorem 1.1 (`reversed_herbst_inequality`) and Theorem 1.2 (`exists_radial_reversed_herbst_extremizer`, `exists_reversed_herbst_extremizer`) go through in full.

### 2. Sub-Dimensional Nonexistence Hypotheses in Theorem 1.3

- **Source location**: Theorem 1.3 (`20246.tex:404-407`) and Section 4 (`20246.tex:949-1003`).
- **Note**: Theorem 1.3 states that if `β < n` and `max {p₁, p₂} > 0`, then system (1.22) admits no positive solution in `L_{loc}^∞(ℝⁿ \ {0})`. In Section 4, Case 1 (`β ≤ 0`) proves nonexistence whenever `max {p₁, p₂} > 0`, whereas Case 2 (`0 < β < n`, `20246.tex:978-1000`) applies Hölder's inequality with exponent `p₁ + 1 > 1` and therefore requires `p₁ > 0`. When `0 < β < n`, `p₁ ≤ 0`, and `p₂ ≥ 2`, positive solutions in `L_{loc}^∞(ℝⁿ \ {0})` can exist: on `ℝ¹ \ {0}` with `β = 1/3 < 1`, `p₁ = -3`, and `p₂ = 5`, homogeneous profiles `u(x) = C₀^{-1/4} |x|^{-1/6}`, `v(x) = C₀^{1/4} |x|^{1/6}` satisfy (1.22) pointwise.
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2607_05928.exists_pos_sol_reversed_el_beta_lt_n_counterexample` (`ReversedELNonexistence.lean`)
- **Formalization**: Nonexistence holds under the sharp condition `(β ≤ 0 ∧ 0 < max p₁ p₂) ∨ (β < n ∧ (0 < p₁ ∨ (0 < p₂ ∧ p₂ < 2)))`, which covers all Euler–Lagrange exponents `p₁ = 1 / (1 - q') > 1`:
  - `Papers.arxiv_2607_05928.no_pos_sol_reversed_el_of_beta_lt_n`
  - `Papers.arxiv_2607_05928.no_pos_sol_reversed_el_of_beta_lt_n_of_gt_one`

### 3. Missing Factor of `2` in the Printed `p₂`-Interval of Theorem 1.4 and Proposition 5.1

- **Source location**: Theorem 1.4 (`20246.tex:415`) and the second sentence of Proposition 5.1 (`20246.tex:1012`).
- **Note**: Both lines print `2β/(β - n) < p₂ < (n + β)/β`, missing the factor `2` in the denominator `2β - n` that appears in the first sentence of Proposition 5.1 (`L1011`), its proof ((5.11), `L1136`), Proposition 5.2 (`L1206`), and Proposition 5.3 (`L1241`). For all `1 ≤ n < β`, one has `(n + β)/β < 2β/(β - n)`, so the literally printed `p₂`-interval is empty.
- **Formal verification & repair (standard Lean axioms)**:
  - `Papers.arxiv_2607_05928.two_mul_beta_div_two_mul_beta_sub_n_lt` (`ReversedELAsymptotics.lean`) proves `2β/(2β - n) < (n + β)/β < 2β/(β - n)` for all `1 ≤ n < β`.
  - Section 5 theorems (`reversed_el_exponent_iff`, `reversed_el_asymptotic_rates`, `reversed_el_inv_memLp`, `reversed_el_necessary_condition`, `reversed_el_necessary_condition_unconditional`, `reversed_el_entire_solution_properties`) use the intended nonempty interval `2β/(2β - n) < p₂ < (n + β)/β`.

### 4. Proof-Argument Clarifications (Theorems 1.5 and 1.7 Hold Verbatim)

The compiled statements of Theorem 1.5 (`20246.tex:484-493`) and Theorem 1.7 (`20246.tex:504-519`) hold verbatim as stated. Two notes apply only to the informal proofs:
- **Theorem 1.5(i) Case 3 (`20246.tex:1486`)**: The Case 3 heading prints `q₂ ≥ γ/(n - γ)` rather than `q₂ ≥ (n - γ)/γ` from the theorem statement (`L487`), while the integral calculation (`L1497`) uses `n - γ - q₂γ ≤ 0`, matching `q₂ ≥ (n - γ)/γ`.
- **Section 8 Pohozaev proof of Theorem 1.7 (`20246.tex:1816-2095`)**: The formal annular integration by parts and differentiation under the integral sign in Steps 1–2 assume integrability of `x ⋅ ∇v`, `z ⋅ ∇(u^{q₁})`, and `z ⋅ ∇(v^{q₂})`, which is not established from the stated hypotheses alone. Our formalization proves Theorem 1.7 (`herbst_system_critical_of_integrable`, `herbst_system_isHerbstCritical_of_integrable`) without additional hypotheses by using compactly supported $C^1$ radial cutoff dilations (`cutoffDiffeo`), local annulus Lipschitz regularity (`uv_lipschitzOn_closedAnnulus`), the Tonelli energy identity (`herbstSystem_energy_identity`), and kernel perturbation bounds (`cutoffKernel_perturbation_bound`).

## Source & Attribution

- **Title**: *Reversed inequality of the Herbst-type and the related Euler-Lagrange system*
- **Author(s)**: Tiantian Zhou, Yutian Lei
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.05928 (`arXiv:2607.05928`); arXiv math.AP (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, witnesses, and counterexamples live strictly inside `namespace Papers.arxiv_2607_05928` and are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three compiled source statements in `arXiv:2607.05928v1` require mathematical repairs documented in `## Formalization Notes` (paired with compiling real-carrier counterexamples on `EuclideanSpace ℝ (Fin 1)`):
1. Lemma 2.2 (`20246.tex:562-577`), Theorem 1.1 (`L681-754`), and Theorem 1.2 Step 1–2 (`L779-785, 831`) use unweighted Schwarz rearrangement `h^*`, which fails all three parts (i)–(iii); the formalization repairs them with weighted rearrangement `weightedRearrangement` (`h^*_w`) and proves the full downstream Theorems 1.1 and 1.2.
2. Theorem 1.3 (`20246.tex:404-407`) omits the `p₁ > 0 ∨ (0 < p₂ ∧ p₂ < 2)` restriction needed when `0 < β < n`; the formalization gives an explicit `ℝ¹` counterexample and proves the sharp repaired nonexistence theorem.
3. Theorem 1.4 (`20246.tex:415`) and Proposition 5.1 (`L1012`) print the empty interval `2β/(β - n) < p₂ < (n + β)/β` instead of `2β/(2β - n) < p₂ < (n + β)/β` (`L1011, 1136, 1206, 1241`); Section 5 uses the intended nonempty interval verified in `two_mul_beta_div_two_mul_beta_sub_n_lt`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2607.05928.lean`](Papers/arxiv_2607_05928/) | Root export re-exporting all 15 leaf modules |
| [`Defs.lean`](Papers/arxiv_2607_05928/Defs.lean) | Critical scaling conditions, `negConjugate`, `herbstPotential`, `reversedHerbstBestConstant`, `MemLocLpTop`, radial symmetry/monotonicity, integral-system predicates, introductory Remark |
| [`WeightedRearrangement.lean`](Papers/arxiv_2607_05928/WeightedRearrangement.lean) | Lemma 2.1 (reversed Young on groups), amended Lemma 2.2 (`weightedRearrangement`) + three literal unweighted `ℝ¹` counterexamples, Lemma 2.3 (Funk–Hecke slice) |
| [`ReversedHerbstInequality.lean`](Papers/arxiv_2607_05928/ReversedHerbstInequality.lean) | Theorem 1.1 (`herbstPotential_norm_bound`, `reversed_herbst_inequality_lintegral`, `reversed_herbst_inequality`, `reversedHerbstBestConstant_pos_and_lt_top`, and sharp best-constant theorems) |
| [`RadialConcentration.lean`](Papers/arxiv_2607_05928/RadialConcentration.lean) | Lemma 3.1 (Dou–Zhu radial concentration lower bound) |
| [`ExtremalMinimizingSeq.lean`](Papers/arxiv_2607_05928/ExtremalMinimizingSeq.lean) | Theorem 1.2 Step 1: two-point `L¹` bounds, normalized weighted rearrangement, radial dilation invariance |
| [`ExtremalDomination.lean`](Papers/arxiv_2607_05928/ExtremalDomination.lean) | Theorem 1.2 Steps 2–3: radial decay, uniform potential lower bound, integrable envelope, `L^p` norm preservation |
| [`ExtremalExistence.lean`](Papers/arxiv_2607_05928/ExtremalExistence.lean) | Theorem 1.2: Helly radial selection and existence of extremizers (`exists_radial_reversed_herbst_extremizer`, `exists_reversed_herbst_extremizer`, `reversed_herbst_extremizer_witness_dim2`) |
| [`ReversedELNonexistence.lean`](Papers/arxiv_2607_05928/ReversedELNonexistence.lean) | Ziemer ball-average kernel bound ((4.1)), amended Theorem 1.3 (`no_pos_sol_reversed_el_of_beta_lt_n`), `ℝ¹` counterexample (`exists_pos_sol_reversed_el_beta_lt_n_counterexample`) |
| [`ReversedELAsymptotics.lean`](Papers/arxiv_2607_05928/ReversedELAsymptotics.lean) | Interval comparison (`two_mul_beta_div_two_mul_beta_sub_n_lt`), Proposition 5.1 (exponent equivalence & asymptotics), Proposition 5.2 (inverse-power `L^s`/`L^t` integrability) |
| [`ReversedELPohozaev.lean`](Papers/arxiv_2607_05928/ReversedELPohozaev.lean) | Proposition 5.3, Theorem 1.4 (`reversed_el_entire_solution_properties`), and unconditional ray-differentiation remark (`reversed_el_necessary_condition_unconditional`) |
| [`HerbstSystem.lean`](Papers/arxiv_2607_05928/HerbstSystem.lean) | Theorem 1.5(i)–(ii) (`no_pos_supersol_herbst_subcritical`, `pos_herbstSystemSolution_exponent_bounds`, `exists_radial_supersol_and_subsol_herbst_critical`, 3D witness) |
| [`HerbstSupercritical.lean`](Papers/arxiv_2607_05928/HerbstSupercritical.lean) | Theorem 1.6 (`no_radial_decreasing_supersol_herbst_supercritical`) |
| [`HerbstAnnulusLipschitz.lean`](Papers/arxiv_2607_05928/HerbstAnnulusLipschitz.lean) | Compact annulus bounds, Tonelli energy identity (`herbstSystem_energy_identity`), Riesz-potential annulus Lipschitz regularity (`uv_lipschitzOn_closedAnnulus`) |
| [`HerbstCutoffDiffeo.lean`](Papers/arxiv_2607_05928/HerbstCutoffDiffeo.lean) | Smooth $C^1$ radial cutoff diffeomorphism `cutoffDiffeo`, Jacobian bounds, spherical change of variables, kernel perturbation estimate |
| [`HerbstPohozaev.lean`](Papers/arxiv_2607_05928/HerbstPohozaev.lean) | Theorem 1.7 (`herbst_system_critical_of_integrable`, `herbst_system_isHerbstCritical_of_integrable`) |

## Source Correspondence Summary (`20246.tex`, `arXiv:2607.05928v1`)

- **Section 1 Definitions & Remark (`L320-493`)**: `IsReversedHerbstCritical`, `negConjugate`, `IsReversedELCritical`, `IsHerbstCritical`, `herbstPotential`, `realHerbstPotential`, `reversedHerbstBestConstant`, `MemLocLpTop`, `IsRadiallySymmetric`, `IsRadiallyDecreasingOn`, `IsReversedHerbstELSolutionOn`, `IsPositiveEntireSolution`, `IsHerbstSystemSolution`, `IsHerbstSuperSolution`, `IsHerbstSubSolution`, `remark_steinWeiss_zero_weight_excluded`, `remark_holder_conjugate_neg_product`.
- **Theorem 1.1 (`L320-332`, Section 2 `L540-755`)**: `reversed_young_group_inequality` (Lemma 2.1), `weightedRearrangement` + `repaired_weighted_riesz_rearrangement` + `signedLpNorm_le_weightedRearrangement` + `herbstPotential_radially_increasing_of_weighted_decreasing` + `signedLpNorm_herbstPotential_weightedRearrangement_le` + `counterexample_literal_*` (Lemma 2.2), `funk_hecke_sphere_constant_and_integral` + `funk_hecke_sphere_lintegral` (Lemma 2.3), `herbstPotential_norm_bound`, `reversed_herbst_inequality_lintegral`, `reversed_herbst_inequality`, `reversedHerbstBestConstant_pos_and_lt_top`, `herbstPotential_norm_bound_bestConstant`, `reversed_herbst_inequality_lintegral_bestConstant`, `reversed_herbst_inequality_bestConstant`.
- **Theorem 1.2 (`L363-367`, Section 3 `L759-943`)**: `dou_zhu_radial_concentration` (Lemma 3.1), `step1_normalized_weighted_rearrangement`, `step1_radial_dilation_invariance`, `step2_potential_lower_bound`, `step2_integrable_envelope`, `step3_unit_lp_norm`, `exists_radial_reversed_herbst_extremizer`, `exists_reversed_herbst_extremizer`, `reversed_herbst_extremizer_witness_dim2`.
- **Theorem 1.3 (`L404-407`, Section 4 `L949-1003`)**: `ziemer_ball_average_rpow_bound`, `no_pos_sol_reversed_el_of_beta_lt_n`, `no_pos_sol_reversed_el_of_beta_lt_n_of_gt_one`, `exists_pos_sol_reversed_el_beta_lt_n_counterexample`.
- **Theorem 1.4 & Remark (`L413-434`, Section 5 `L1005-1401`)**: `two_mul_beta_div_two_mul_beta_sub_n_lt`, `reversed_el_exponent_iff`, `reversed_el_asymptotic_rates` (Proposition 5.1), `reversed_el_inv_memLp` (Proposition 5.2), `reversed_el_necessary_condition` (Proposition 5.3), `reversed_el_necessary_condition_unconditional` (Remark), `reversed_el_entire_solution_properties` (Theorem 1.4).
- **Theorem 1.5 (`L484-493`, Section 6 `L1405-1776`)**: `no_pos_supersol_herbst_subcritical`, `pos_herbstSystemSolution_exponent_bounds`, `exists_radial_supersol_and_subsol_herbst_critical`, `exists_radial_supersol_and_subsol_herbst_critical_witness_dim3`.
- **Theorem 1.6 (`L498-502`, Section 7 `L1778-1815`)**: `no_radial_decreasing_supersol_herbst_supercritical`.
- **Theorem 1.7 (`L504-519`, Section 8 `L1816-2095`)**: `herbstSystem_energy_identity`, `uv_lipschitzOn_closedAnnulus`, `cutoffDiffeo`, `cutoffKernel_perturbation_bound`, `herbst_system_critical_of_integrable`, `herbst_system_isHerbstCritical_of_integrable`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2607_05928
lake exe axioms --module Papers.arxiv_2607_05928
```
