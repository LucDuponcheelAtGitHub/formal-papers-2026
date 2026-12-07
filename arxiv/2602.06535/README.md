# Formalization of *Algebraic Reduction to Improve an Optimally Bounded Quantum State Preparation Algorithm*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Algebraic Reduction to Improve an Optimally Bounded Quantum State Preparation Algorithm*
- **Author(s)**: Giacomo Belli, Michele Amoretti
- **Copyright**: Copyright © 2026 Giacomo Belli, Michele Amoretti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.06535 (`arXiv:2602.06535v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package (`Papers.arxiv_2602_06535`) formalizes in Lean 4 (`v4.36.0`) the mathematical
definitions, algebraic decompositions, quantum state preparation (QSP) correctness theorems,
Walsh–Hadamard `Λ_n` factorization, explicit 2-qubit (4-ancilla) circuit construction, and
explicit-constant SUN/OSUN depth complexity bounds from Sections 2 and 3 (together with the exact
Bell-state circuit examples of Section 4, Table 1) of Belli and Amoretti (`arXiv:2602.06535`,
`main.tex`). All theorems are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Empirical PennyLane simulator benchmarks (runtime, floating-point fidelity/trace-distance tables in
Tables 1–5, and simulated resource curves in Figures 8–11 of Section 4) are experimental
measurements rather than mathematical theorems and are outside the formalization scope, except for
the exact gate/CNOT counts and circuit correctness of the 2-qubit construction in Figure 7 and the
nonnegative-real reduction noted in Section 4 (`main.tex:391`).

## Upstream Carriers Reused

- **`CslibFrontier`** (`Cslib.Quantum.*`): `Qubits`, `ket`, `Gate`, `PlacedGate`, `Circuit`,
  `place`, `unitaryEquiv`, `Circuit.eval`, `Circuit.run`, `embedState`, `Gate.hadamard`,
  `Gate.hadamardMatrix`, `Gate.cnot`, and `Cslib.Quantum.bell`.
- **`Mathlib`**: `Matrix.unitaryGroup`, `Matrix.specialUnitaryGroup`, `Matrix.kronecker`,
  `Matrix.diagonal`, `Asymptotics.IsBigO`, `Real.logb`, `Real.cos`, `Real.sin`, `Real.arccos`,
  and `Complex.exp`/`Complex.arg`.

## Module Structure

- `Papers/arxiv_2602_06535.lean`: top-level umbrella re-exporting all four submodules.
- `Papers/arxiv_2602_06535/Gates.lean`: single-qubit gates (`phaseS`, `phaseSDag`, `phaseGate`,
  `rotZ`, `rotY`, and `Cslib.Quantum.Gate 1` lifts), `SU(2)` membership (`rotY_mem_specialUnitaryGroup`),
  gate-set switching (`rotY_eq_phaseS_mul_hadamard_mul_rotZ`), and the Euler ZYZ decomposition of
  `U(2)` (`exists_zyz_decomp`).
- `Papers/arxiv_2602_06535/Decomposition.lean`: uniformly controlled gates (`ucg`, `ucgHom`,
  `ucgRotZ`, `ucgRotY`), normalized diagonal phase operators (`lambdaOp`), SUN diagonal and
  three-`Λ` UCG decompositions (`ucg_eq_diag_rotZ_decomp`, `ucg_eq_three_lambda`), and the OSUN
  single-`Λ` UCG reduction (`ucgRotY_eq_hadamard_rotZ`, `ucgRotY_eq_single_lambda`).
- `Papers/arxiv_2602_06535/StatePrep.lean`: Binary Search Tree (BST) angle recursion (`bstAngles`),
  `R_y`-UCG ladder (`uMod`), complete OSUN state-preparation correctness
  (`uMod_prepares_moduli`, `uMod_prepares_nonneg_real`, `osun_state_preparation`,
  `osun_single_lambda_correct`), Boolean Walsh–Hadamard expansion of `Λ_n`
  (`lambdaOp_walsh_hadamard`), and the literal 6-qubit (2 data + 4 ancilla)
  `Cslib.Quantum.Circuit 6` circuits of Figure 7 (`lambda2Circuit`, `uMod2Circuit`, `osun2Circuit`)
  with exact gate/CNOT counts and Bell-state witnesses (`uMod2Circuit_prepares_bellPlus`,
  `osun2Circuit_prepares_bellMinus`).
- `Papers/arxiv_2602_06535/Complexity.lean`: SUN and OSUN explicit-constant complexity models,
  smooth-regime bounds (`sunLevelSmoothBound_le`), exponential-harmonic sum `S_n` bounds
  (`expHarmonicSum_le`), `O(2^n / n)` asymptotics and edge consistency at `m = 2n`
  (`sunTotalUpperNoAnc_isBigO`, `sunTotalUpperAnc_two_mul_isBigO`), OSUN explicit bounds
  (`osunTotalDepthAnc_le`, `osunTotalDepthNoAnc_le`), strict dominance and prefactor reductions
  (`osun_strictly_improves_sun_anc`, `osun_noanc_prefactor_lt`), and non-degenerate parametric
  domain inhabitation (`ancilla_regime_nonempty`).

## Main Results Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2602_06535.*`) |
| :--- | :--- |
| §2 (`main.tex:105`): `V ∈ U(2)` ZYZ decomposition | `exists_zyz_decomp` |
| §2 (`main.tex:107`), Eq. (5) (`main.tex:227`): `R_y(γ) = S H R_z(γ) H S†` | `rotY_eq_phaseS_mul_hadamard_mul_rotZ`, `rotYGate_eq_phaseSGate_mul_hadamard_mul_rotZGate` |
| Eq. (1) (`eqn:U_decomp_1`, `main.tex:109`): SUN diagonal UCG decomposition | `ucg_eq_diag_rotZ_decomp` |
| Eq. (2) (`eqn:lambda`, `main.tex:133`): `Λ_n(θ)` operator | `lambdaOp`, `card_nonzero_bitstrings` |
| Eq. (3) (`eqn:U_decomp_2`, `main.tex:137`): SUN three-`Λ` decomposition | `ucg_eq_three_lambda`, `ucg_eq_three_lambda_halfAngle` |
| §2 (`main.tex:162`): Fourier / Walsh–Hadamard decomposition of `Λ_n` | `lambdaOp_walsh_hadamard` |
| §2.1 (`main.tex:186-205`): `D_Λ(n, 2n)`, `D(n, m)`, smooth bounds | `dLambda_two_mul`, `sunDepthOf_eq`, `logb_two_le_sub_logb`, `two_pow_div_le_two_mul_div_add`, `two_pow_div_add_gt_third`, `sum_dLambda_add_le` |
| §3, Fig. 4 (`main.tex:212, 267-269`): `|ψ⟩ = D_{ph} U_{mod} |0⟩^{⊗ n}` | `uMod_prepares_moduli`, `dPhase_eq_scalar_mul_lambdaOp`, `osun_state_preparation` |
| Eq. (4) (`main.tex:223`): `R_y(γ_j) ∈ SU(2)` | `rotY_mem_specialUnitaryGroup` |
| Figs. 5–6 (`main.tex:229-266`): OSUN single-`Λ` UCG reduction | `ucgRotY_eq_hadamard_rotZ`, `ucgRotY_eq_single_lambda`, `osun_single_lambda_correct` |
| Fig. 7 (`main.tex:272-303`) & Table 1 (`main.tex:402-408`): 2-qubit (4-ancilla) circuit | `lambda2Circuit_eval_ket`, `uMod2Circuit_eval_allZero`, `osun2Circuit_prepares_state`, `uMod2Circuit_length`, `osun2Circuit_length`, `uMod2Circuit_cnot_count`, `osun2Circuit_cnot_count` |
| §3.1 (`main.tex:319-331`): SUN smooth explicit-constant bound | `sunLevelBoundAnc_le`, `sunLevelBoundNoAnc_le`, `sunLevelSmoothBound_le` |
| Eq. (6) (`eqn:D_anc`, `main.tex:335`): SUN ancilla total depth | `sum_sunLevelBoundAnc_eq`, `sunTotalUpperAnc_le_quad_exp` |
| Eq. (7) (`eqn:D_noanc`, `main.tex:339-357`): `S_n`, no-ancilla depth, `m = 2n` consistency | `expHarmonicSum_le_split_bound`, `expHarmonicSum_le`, `sunTotalUpperNoAnc_le`, `sunTotalUpperNoAnc_isBigO`, `sunTotalUpperAnc_two_mul_eq`, `sunTotalUpperAnc_two_mul_isBigO` |
| Eq. (8) (`eqn:D_anc_opt`, `main.tex:370-376`): OSUN ancilla total depth & prefactor gains | `sum_two_pow_Icc_two`, `osunTotalDepthAnc_le`, `osunTotalUpperAnc_le_quad_exp`, `sun_sub_osun_anc_eq`, `osun_strictly_improves_sun_anc` |
| Eq. (9) (`eqn:D_noanc_opt`, `main.tex:380-386`): OSUN no-ancilla depth & prefactor gain | `osunTotalDepthNoAnc_le`, `osunTotalUpperNoAnc_isBigO`, `osun_noanc_prefactor_lt` |
| §4 (`main.tex:391, 402-404`): positive-real states & Bell states `|Φ_+⟩`, `|Φ_-⟩` | `uMod_prepares_nonneg_real`, `uMod2Circuit_prepares_bellPlus`, `osun2Circuit_prepares_bellMinus` |

## Formalization Notes

During formalization of `arXiv:2602.06535` (`main.tex`), four
minor local statement discrepancies were identified in intermediate formulas; in each case the
intended theorem and asymptotic complexity conclusions remain true and are proved in full with
sharp repaired constants:

1. **Global-phase factor of `1/2` in Equation (3) (`eqn:U_decomp_2`, `main.tex:137`):** Under the
   standard quantum-computing convention `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})` (as used in
   PennyLane and Nielsen–Chuang), the `(0, 0)` entry of `F_n[R_z(γ)]` is `e^{-i γ_1 / 2}` rather
   than `e^{-i γ_1}`. The counterexample `Papers.arxiv_2602_06535.not_ucgRotZ_eq_unhalved_phase_mul_lambda`
   shows that `F_1[R_z(π)]` cannot be written as `e^{-i π} Λ_1(θ)` for any `θ`. The exact identity
   with half-angle global phases `e^{i(α_0 - β_0/2)}`, `e^{-i γ_0/2}`, `e^{-i δ_0/2}` is proved in
   `Papers.arxiv_2602_06535.ucg_eq_three_lambda`, and `Papers.arxiv_2602_06535.ucg_eq_three_lambda_halfAngle`
   shows that absorbing the factor of `2` into the rotation parameters recovers Equation (3)
   verbatim.

2. **Lower bound on `2^n / (m + n)` for `0 ≤ m < 2n` (`main.tex:201`):** For `0 ≤ m < 2n`, we have
   `m + n < 3n` rather than `m + n ≤ 2n`, so the literal claim `2^n / (m + n) ≥ (1/2) · (2^n / n)`
   does not hold when `n < m < 2n`. The counterexample
   `Papers.arxiv_2602_06535.not_two_pow_div_add_ge_half_of_lt_two_mul` witnesses `n = 2, m = 3`
   (`4/5 < 1`). Replacing `1/2` with the sharp constant `1/3`
   (`Papers.arxiv_2602_06535.two_pow_div_add_gt_third` and `two_pow_div_le_three_mul_add`)
   preserves `O(2^n / n) ⊆ O(n + 2^n / (n + m))`.

3. **Additive constant `c` in `k₁` (`main.tex:323-324`):** In the ancilla smooth bound
   `3 a n + (9 b / 2)(2^j / (m + n)) + c ≤ k₁ (n + 2^n / (m + n))`, taking
   `k₁ = max {3a, 9b/2, c}` does not absorb the additive `+ c` term on top of `3 a n`
   (`Papers.arxiv_2602_06535.not_sunLevelAnc_intermediate_le_max_three` and
   `not_sunLevelBoundAnc_le_max_three`). Replacing the requirement by `k₁ ≥ max {3a + c, 9b/2}`
   yields the valid `n, j, m`-independent bound in `Papers.arxiv_2602_06535.sunLevelBoundAnc_le`.

4. **Uniformity and additive constant `c` in `k₂` (`main.tex:327-329`):** In the no-ancilla smooth
   bound, the formula `k₂ = max {3 d (2n/j + 1), c}` both fails to absorb `+ c` when
   `c = 3 d (2n/j + 1)` and grows linearly in `n` when `j = 1`
   (`Papers.arxiv_2602_06535.not_sunLevelNoAnc_k2_valid`). Using the monotonicity
   `2^j / j ≤ 2^n / n` (`Papers.arxiv_2602_06535.two_pow_div_mono`) together with
   `2^n / n < 3 · 2^n / (n + m)` yields a genuinely `n, j, m`-independent constant
   `k₂ ≥ max {9d, c}` in `Papers.arxiv_2602_06535.sunLevelBoundNoAnc_le` and the unified smooth
   bound `Papers.arxiv_2602_06535.sunLevelSmoothBound_le`.
