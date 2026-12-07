module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "Analytical
   and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation", arXiv:2607.15802v1,
   https://arxiv.org/abs/2607.15802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2607_15802.TransferFunction

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix

/-!
# Purely Imaginary Cutoff Frequencies `s = ±i ω_c` and Pure-Shear Eigenmode

Formalization of the cutoff-frequency analysis in Subsection 2.2 (`Preprint.tex:348-378`) and the
undamped pure-shear eigenmode discussed in Section 4 (`Preprint.tex:490-503`) of Alexander Zuyev
and Julia Kalosha, *Analytical and Reduced-Order Modeling of a Timoshenko Beam with Point
Actuation* (`arXiv:2607.15802v1`, `Preprint.tex`).

## Main declarations

- `cutoffFreq`, `zeta₁`, `zeta₂`, `cutoffTransitionMatrix`, `stateTransition_cutoff`: cutoff
  frequency `\omega_c = \sqrt{K / I_\rho}` (`Preprint.tex:348`) and exact trigonometric matrix
  exponential `\mathcal{E}^x` at `s = ±i \omega_c` (`Preprint.tex:359-364`).
- `boundaryMatrix_cutoff_col1`, `boundaryMatrix_cutoff_col3`, `det_boundaryMatrix_cutoff_eq_zero`:
  Statement 2.1 (`Preprint.tex:352-377`), proving that the second and fourth columns
  of `\mathcal{M}(±i \omega_c)` are `(0, ±1, 0, 0)ᵀ`, hence `\det(\mathcal{M}(±i \omega_c)) = 0`
  and `±i \omega_c ∉ S`.
- `boundaryMatrix_cutoff_adjugate_col3_eq_zero`, `reducedBoundaryMatrix`,
  `det_boundaryMatrix_eq_coeffC_mul_reduced`, `tendsto_transferFunction₁_cutoff`,
  `tendsto_transferFunction₂_cutoff`, `not_isPole_transferFunction_cutoff`,
  `not_isPole_transferFunction₁_cutoff_benchmark`: exact row
  dependence `\mathrm{row}_2(\mathcal{M}(±i\omega_c)) = b\,\mathrm{row}_0(\mathcal{M}(±i\omega_c))`
  and factorization `\det(\mathcal{M}(s)) = c(s) \det(\widetilde{\mathcal{M}}(s))`, showing that
  `H₁(s)` and `H₂(s)` converge to finite limits as `s → ±i \omega_c` (removable singularities,
  refuting Statement 2.1's claim of poles at `±i \omega_c`), including for
  `TimoshenkoBeamParams.benchmark`.
- `cutoffPureShearLaplace`, `ClassicalBeamSolution.pureShearMode`: exact pure-shear eigenmode
  `(W(x), Ψ(x)) = (0, C)` at `s = ±i \omega_c` (`Preprint.tex:493-495`) and its undamped
  time-domain oscillation `(w(x, t), ψ(x, t)) = (0, C \cos(\omega_c t))`.

## Source correspondence

- `Preprint.tex:348-377` (Statement 2.1): `cutoffFreq`, `zeta₁`, `zeta₂`,
  `cutoffTransitionMatrix`, `stateTransition_cutoff`, `boundaryMatrix_cutoff_col1`,
  `boundaryMatrix_cutoff_col3`, `det_boundaryMatrix_cutoff_eq_zero`; discrepancy analysis and
  removable-singularity repair in `reducedBoundaryMatrix`, `tendsto_transferFunction₁_cutoff`,
  `tendsto_transferFunction₂_cutoff`, and `not_isPole_transferFunction₁_cutoff_benchmark`.
- `Preprint.tex:493-502`: `cutoffPureShearLaplace`, `ClassicalBeamSolution.pureShearMode`.

## Formalization Notes

Statement 2.1 (`Preprint.tex:352-354`) asserts that the transfer functions `H₁(s)`
and `H₂(s)` have poles at `s = ±i \omega_c`, proving `\det(\mathcal{M}(±i \omega_c)) = 0`. In fact,
while `\det(\mathcal{M}(±i \omega_c)) = 0` holds, row 2 of `\mathcal{M}(±i \omega_c)` also equals
`(-K / EI)` times row 0, so every cofactor in column 3 of `\mathcal{M}(±i \omega_c)` vanishes
(`boundaryMatrix_cutoff_adjugate_col3_eq_zero`). Factoring `c(s) = (I_\rho s² + K) / EI` from row
2 gives `H₁(s)` and `H₂(s)` finite limits at `s = ±i \omega_c` whenever
`\sin((\zeta_1 / \zeta_2)\ell_0) \neq 0` or `\sin((\zeta_1 / \zeta_2)(\ell_0 - \ell)) \neq 0`,
disproving the pole claim on the benchmark (eq. `(3.1)`)
(`not_isPole_transferFunction₁_cutoff_benchmark`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_15802

open Matrix MeasureTheory NormedSpace Set

section CutoffPoles

/-- Cutoff (transition) frequency `\omega_c = \sqrt{K / I_\rho}` (`Preprint.tex:348`). -/
noncomputable def cutoffFreq (P : TimoshenkoBeamParams) : ℝ :=
  Real.sqrt (P.shearStiffness / P.rotaryInertia)

theorem cutoffFreq_pos (P : TimoshenkoBeamParams) : 0 < cutoffFreq P :=
  Real.sqrt_pos.mpr (div_pos P.shearStiffness_pos P.rotaryInertia_pos)

theorem cutoffFreq_sq (P : TimoshenkoBeamParams) :
    cutoffFreq P ^ 2 = P.shearStiffness / P.rotaryInertia :=
  Real.sq_sqrt (le_of_lt (div_pos P.shearStiffness_pos P.rotaryInertia_pos))

/-- Characteristic wave parameter `\zeta_1 = \sqrt{K I_\rho + \rho EI}` (`Preprint.tex:357`). -/
noncomputable def zeta₁ (P : TimoshenkoBeamParams) : ℝ :=
  Real.sqrt (P.shearStiffness * P.rotaryInertia + P.linearDensity * P.bendingStiffness)

/-- Characteristic wave parameter `\zeta_2 = \sqrt{I_\rho EI}` (`Preprint.tex:357`). -/
noncomputable def zeta₂ (P : TimoshenkoBeamParams) : ℝ :=
  Real.sqrt (P.rotaryInertia * P.bendingStiffness)

theorem zeta₁_pos (P : TimoshenkoBeamParams) : 0 < zeta₁ P := by
  have h1 := P.shearStiffness_pos
  have h2 := P.rotaryInertia_pos
  have h3 := P.linearDensity_pos
  have h4 := P.bendingStiffness_pos
  exact Real.sqrt_pos.mpr (by positivity)

theorem zeta₂_pos (P : TimoshenkoBeamParams) : 0 < zeta₂ P := by
  have h2 := P.rotaryInertia_pos
  have h4 := P.bendingStiffness_pos
  exact Real.sqrt_pos.mpr (by positivity)

theorem zeta₁_sq (P : TimoshenkoBeamParams) :
    zeta₁ P ^ 2 = P.shearStiffness * P.rotaryInertia + P.linearDensity * P.bendingStiffness := by
  have h1 := P.shearStiffness_pos
  have h2 := P.rotaryInertia_pos
  have h3 := P.linearDensity_pos
  have h4 := P.bendingStiffness_pos
  exact Real.sq_sqrt (by positivity)

theorem zeta₂_sq (P : TimoshenkoBeamParams) :
    zeta₂ P ^ 2 = P.rotaryInertia * P.bendingStiffness := by
  have h2 := P.rotaryInertia_pos
  have h4 := P.bendingStiffness_pos
  exact Real.sq_sqrt (by positivity)

/-- Closed-form trigonometric propagator `\mathcal{E}^x` at the cutoff frequencies
`s = ±i \omega_c` (`Preprint.tex:359-364`). -/
noncomputable def cutoffTransitionMatrix (P : TimoshenkoBeamParams) (x : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let z1 : ℂ := zeta₁ P
  let z2 : ℂ := zeta₂ P
  let K : ℂ := P.shearStiffness
  let Iρ : ℂ := P.rotaryInertia
  let ρ : ℂ := P.linearDensity
  let EI : ℂ := P.bendingStiffness
  let xt : ℝ := zeta₁ P / zeta₂ P * x
  let c : ℂ := Real.cos xt
  let s : ℂ := Real.sin xt
  let xc : ℂ := x
  Matrix.of fun i j ↦ (1 / z1 ^ 2) *
    (![![K * Iρ + ρ * EI * c, z1 * z2 * s, 0, -(z2 ^ 2 * (c - 1))],
       ![-(ρ * EI * (z1 / z2) * s), z1 ^ 2 * c, 0, z1 * z2 * s],
       ![K * ρ * (xc - (z2 / z1) * s), K * Iρ * (c - 1), z1 ^ 2,
         ρ * EI * xc + K * Iρ * (z2 / z1) * s],
       ![-(K * ρ * (c - 1)), -(K * Iρ * (z1 / z2) * s), 0, ρ * EI + K * Iρ * c]] :
      Fin 4 → Fin 4 → ℂ) i j

private lemma cutoffTransitionMatrix_zero (P : TimoshenkoBeamParams) :
    cutoffTransitionMatrix P 0 = 1 := by
  have hz1_sq : ((zeta₁ P : ℂ)) ^ 2 =
      (P.shearStiffness : ℂ) * P.rotaryInertia + P.linearDensity * P.bendingStiffness := by
    exact_mod_cast zeta₁_sq P
  have hz1_ne : (zeta₁ P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (zeta₁_pos P))
  have hpos :
      (P.shearStiffness : ℂ) * P.rotaryInertia + P.linearDensity * P.bendingStiffness ≠ 0 := by
    rw [← hz1_sq]
    exact pow_ne_zero 2 hz1_ne
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cutoffTransitionMatrix, Matrix.of_apply, mul_zero, Complex.ofReal_zero,
      Real.cos_zero, Complex.ofReal_one, Real.sin_zero, sub_self, mul_one, neg_zero,
      one_apply_eq, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      cons_val_zero, cons_val_one, cons_val_two, cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, hz1_sq]
  · exact one_div_mul_cancel hpos
  · simp [one_apply_ne]
  · simp [one_apply_ne]
  · simp [one_apply_ne]
  · simp [one_apply_ne]
  · exact one_div_mul_cancel hpos
  · simp [one_apply_ne]
  · simp [one_apply_ne]
  · simp [one_apply_ne]
  · simp [one_apply_ne]
  · exact one_div_mul_cancel hpos
  · simp [one_apply_ne]
  · simp [one_apply_ne]
  · simp [one_apply_ne]
  · simp [one_apply_ne]
  · rw [add_comm ((P.linearDensity : ℂ) * P.bendingStiffness)]
    exact one_div_mul_cancel hpos

private lemma systemMatrix_cutoff (P : TimoshenkoBeamParams) {sign : ℂ} (hsign : sign ^ 2 = 1) :
    systemMatrix P (sign * Complex.I * (cutoffFreq P : ℂ)) =
      ![![0, 1, 0, 0],
        ![-(P.linearDensity : ℂ) / P.rotaryInertia, 0, 0, 1],
        ![0, 0, 0, 1],
        ![0, -(P.shearStiffness : ℂ) / P.bendingStiffness, 0, 0]] := by
  have hω_sq : ((cutoffFreq P : ℂ)) ^ 2 = (P.shearStiffness : ℂ) / P.rotaryInertia := by
    exact_mod_cast cutoffFreq_sq P
  have hs_sq : (sign * Complex.I * (cutoffFreq P : ℂ)) ^ 2 =
      -((P.shearStiffness : ℂ) / P.rotaryInertia) := by
    calc
      (sign * Complex.I * (cutoffFreq P : ℂ)) ^ 2
        = sign ^ 2 * Complex.I ^ 2 * ((cutoffFreq P : ℂ)) ^ 2 := by ring
      _ = 1 * (-1) * ((P.shearStiffness : ℂ) / P.rotaryInertia) := by
          rw [hsign, Complex.I_sq, hω_sq]
      _ = -((P.shearStiffness : ℂ) / P.rotaryInertia) := by ring
  have hK : (P.shearStiffness : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.shearStiffness_pos)
  have hIρ : (P.rotaryInertia : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.rotaryInertia_pos)
  have hEI : (P.bendingStiffness : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt P.bendingStiffness_pos)
  have ha : coeffA P (sign * Complex.I * (cutoffFreq P : ℂ)) =
      -(P.linearDensity : ℂ) / P.rotaryInertia := by
    rw [coeffA_def, hs_sq]
    field_simp [hK, hIρ]
  have hc : coeffC P (sign * Complex.I * (cutoffFreq P : ℂ)) = 0 := by
    rw [coeffC_def, coeffB_def, hs_sq]
    field_simp [hIρ, hEI]
    ring
  rw [systemMatrix_def, ha, hc, coeffB_def]

private lemma hasDerivAt_cutoffTransitionMatrix_entry (P : TimoshenkoBeamParams)
    {sign : ℂ} (hsign : sign ^ 2 = 1) (i j : Fin 4) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ cutoffTransitionMatrix P y i j)
      ((systemMatrix P (sign * Complex.I * (cutoffFreq P : ℂ)) *
        cutoffTransitionMatrix P x) i j) x := by
  let α : ℝ := zeta₁ P / zeta₂ P
  have hxt : HasDerivAt (fun y : ℝ ↦ α * y) α x := by
    simpa using (hasDerivAt_id x).const_mul α
  have hsin : HasDerivAt (fun y : ℝ ↦ (Real.sin (α * y) : ℂ))
      ((Real.cos (α * x) * α : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((Real.hasDerivAt_sin (α * x)).comp x hxt)
  have hcos : HasDerivAt (fun y : ℝ ↦ (Real.cos (α * y) : ℂ))
      ((-Real.sin (α * x) * α : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((Real.hasDerivAt_cos (α * x)).comp x hxt)
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
  have hz1_sq : ((zeta₁ P : ℂ)) ^ 2 =
      (P.shearStiffness : ℂ) * P.rotaryInertia + P.linearDensity * P.bendingStiffness := by
    exact_mod_cast zeta₁_sq P
  have hz1_cube : ((zeta₁ P : ℂ)) ^ 3 =
      ((P.shearStiffness : ℂ) * P.rotaryInertia + P.linearDensity * P.bendingStiffness) *
        (zeta₁ P : ℂ) := by
    rw [pow_succ, hz1_sq]
  have hz2_sq : ((zeta₂ P : ℂ)) ^ 2 = (P.rotaryInertia : ℂ) * P.bendingStiffness := by
    exact_mod_cast zeta₂_sq P
  have hz1_ne : (zeta₁ P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (zeta₁_pos P))
  have hz2_ne : (zeta₂ P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (zeta₂_pos P))
  have hIρ_ne : (P.rotaryInertia : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt P.rotaryInertia_pos)
  have hEI_ne : (P.bendingStiffness : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt P.bendingStiffness_pos)
  rw [Matrix.mul_apply, Fin.sum_univ_four, systemMatrix_cutoff P hsign]
  fin_cases i <;> fin_cases j <;>
    simp only [cutoffTransitionMatrix, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val_two,
      cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  · refine (((hasDerivAt_const x _).add (hcos.const_mul _)).const_mul _).congr_deriv ?_
    simp only [α, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]
    field_simp [hz1_ne, hz2_ne, hIρ_ne, hEI_ne]
    ring
  · refine ((hsin.const_mul _).const_mul _).congr_deriv ?_
    simp only [α, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [hz1_ne, hz2_ne, hIρ_ne, hEI_ne]
    ring
  · exact ((hasDerivAt_const x 0).const_mul _).congr_deriv (by ring)
  · refine (((hcos.sub_const 1).const_mul _).neg.const_mul _).congr_deriv ?_
    simp only [α, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]
    field_simp [hz1_ne, hz2_ne, hIρ_ne, hEI_ne]
    ring
  · refine ((hsin.const_mul _).neg.const_mul _).congr_deriv ?_
    simp only [α, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [hz1_ne, hz2_ne, hIρ_ne, hEI_ne]
    ring_nf; simp only [hz1_cube, hz2_sq]; ring
  · refine ((hcos.const_mul _).const_mul _).congr_deriv ?_
    simp only [α, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]
    field_simp [hz1_ne, hz2_ne, hIρ_ne, hEI_ne]
    ring_nf; simp only [hz1_cube, hz2_sq]; ring
  · exact ((hasDerivAt_const x 0).const_mul _).congr_deriv (by ring)
  · refine ((hsin.const_mul _).const_mul _).congr_deriv ?_
    simp only [α, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [hz1_ne, hz2_ne, hIρ_ne, hEI_ne]
    ring_nf; simp only [hz1_cube, hz2_sq]; ring
  · refine (((hx.sub (hsin.const_mul _)).const_mul _).const_mul _).congr_deriv ?_
    simp only [α, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [hz1_ne, hz2_ne, hIρ_ne, hEI_ne]
    ring
  · refine (((hcos.sub_const 1).const_mul _).const_mul _).congr_deriv ?_
    simp only [α, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]
    field_simp [hz1_ne, hz2_ne, hIρ_ne, hEI_ne]
    ring
  · exact (hasDerivAt_const x _).congr_deriv (by ring)
  · refine (((hx.const_mul _).add (hsin.const_mul _)).const_mul _).congr_deriv ?_
    simp only [α, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [hz1_ne, hz2_ne, hIρ_ne, hEI_ne]
    ring
  · refine (((hcos.sub_const 1).const_mul _).neg.const_mul _).congr_deriv ?_
    simp only [α, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]
    field_simp [hz1_ne, hz2_ne, hIρ_ne, hEI_ne]
    ring
  · refine ((hsin.const_mul _).neg.const_mul _).congr_deriv ?_
    simp only [α, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [hz1_ne, hz2_ne, hIρ_ne, hEI_ne]
    ring_nf; simp only [hz2_sq]; ring
  · exact ((hasDerivAt_const x 0).const_mul _).congr_deriv (by ring)
  · refine (((hasDerivAt_const x _).add (hcos.const_mul _)).const_mul _).congr_deriv ?_
    simp only [α, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]
    field_simp [hz1_ne, hz2_ne, hIρ_ne, hEI_ne]
    ring_nf; simp only [hz2_sq]; ring

/-- Exact matrix exponential `\mathcal{E}^x` at the cutoff frequencies `s = ±i \omega_c`
(`Preprint.tex:359-364`). -/
theorem stateTransition_cutoff (P : TimoshenkoBeamParams) {sign : ℂ} (hsign : sign ^ 2 = 1)
    (x : ℝ) :
    stateTransition P (sign * Complex.I * (cutoffFreq P : ℂ)) x = cutoffTransitionMatrix P x := by
  let s := sign * Complex.I * (cutoffFreq P : ℂ)
  have hL : ∀ i k : Fin 4, ∀ y : ℝ,
      HasDerivAt (fun t : ℝ ↦ stateTransition P s (-t) i k)
        (-((stateTransition P s (-y) * systemMatrix P s) i k)) y := by
    intro i k y
    open scoped Norms.Operator in
    let f : Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] ℂ :=
      { toFun := fun M ↦ M i k
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply k).comp (continuous_apply i) }
    have h1 := f.hasFDerivAt.comp_hasDerivAt (-y) (hasDerivAt_stateTransition_right P s (-y))
    have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1 : ℝ) y := (hasDerivAt_id y).neg
    refine (h1.scomp y hneg).congr_deriv ?_
    rw [neg_one_smul]
    rfl
  have hprod : stateTransition P s (-x) * cutoffTransitionMatrix P x = 1 := by
    ext i j
    let Zij : ℝ → ℂ := fun y ↦ (stateTransition P s (-y) * cutoffTransitionMatrix P y) i j
    have hZ_deriv : ∀ y : ℝ, HasDerivAt Zij 0 y := by
      intro y
      have hsum :
          HasDerivAt (fun t : ℝ ↦ ∑ k : Fin 4,
              stateTransition P s (-t) i k * cutoffTransitionMatrix P t k j)
            (∑ k : Fin 4,
              (-((stateTransition P s (-y) * systemMatrix P s) i k) *
                cutoffTransitionMatrix P y k j +
                stateTransition P s (-y) i k *
                  (systemMatrix P s * cutoffTransitionMatrix P y) k j)) y := by
        refine HasDerivAt.fun_sum (𝕜 := ℝ) (F := ℂ) (u := (Finset.univ : Finset (Fin 4)))
          fun k _ ↦ ?_
        exact (hL i k y).mul (hasDerivAt_cutoffTransitionMatrix_entry P hsign k j y)
      refine hsum.congr_deriv ?_
      calc
        ∑ k : Fin 4,
            (-((stateTransition P s (-y) * systemMatrix P s) i k) *
              cutoffTransitionMatrix P y k j +
              stateTransition P s (-y) i k *
                (systemMatrix P s * cutoffTransitionMatrix P y) k j)
          = (∑ k : Fin 4, ∑ m : Fin 4,
              -(stateTransition P s (-y) i m * systemMatrix P s m k *
                cutoffTransitionMatrix P y k j)) +
            (∑ k : Fin 4, ∑ m : Fin 4,
              stateTransition P s (-y) i k *
                (systemMatrix P s k m * cutoffTransitionMatrix P y m j)) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Matrix.mul_apply, ← Finset.sum_neg_distrib, Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ ↦ by ring
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Matrix.mul_apply, Finset.mul_sum]
        _ = (∑ k : Fin 4, ∑ m : Fin 4,
              -(stateTransition P s (-y) i m * systemMatrix P s m k *
                cutoffTransitionMatrix P y k j)) +
            (∑ k : Fin 4, ∑ m : Fin 4,
              stateTransition P s (-y) i m *
                (systemMatrix P s m k * cutoffTransitionMatrix P y k j)) := by
            congr 1
            rw [Finset.sum_comm]
        _ = (0 : ℂ) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_eq_zero fun k _ ↦ by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_eq_zero fun m _ ↦ by ring
    have hZ_const : Zij x = Zij 0 :=
      is_const_of_deriv_eq_zero (fun y ↦ (hZ_deriv y).differentiableAt)
        (fun y ↦ (hZ_deriv y).deriv) x 0
    have hZ0 : Zij 0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) i j := by
      simp [Zij, stateTransition_zero, cutoffTransitionMatrix_zero]
    rw [hZ0] at hZ_const
    exact hZ_const
  calc
    stateTransition P s x = stateTransition P s x * 1 := (mul_one _).symm
    _ = stateTransition P s x * (stateTransition P s (-x) * cutoffTransitionMatrix P x) := by
          rw [hprod]
    _ = (stateTransition P s x * stateTransition P s (-x)) * cutoffTransitionMatrix P x := by
          rw [mul_assoc]
    _ = cutoffTransitionMatrix P x := by
          rw [stateTransition_mul_neg, one_mul]

/-- The third column of `\mathcal{E}^x` at `s = ±i \omega_c` is `(0, 0, 1, 0)ᵀ`, independent of
`x` (`Preprint.tex:366`). -/
theorem stateTransition_cutoff_col2 (P : TimoshenkoBeamParams) {sign : ℂ} (hsign : sign ^ 2 = 1)
    (x : ℝ) :
    (fun i : Fin 4 ↦ stateTransition P (sign * Complex.I * (cutoffFreq P : ℂ)) x i 2) =
      ![0, 0, 1, 0] := by
  have hz1_ne : (zeta₁ P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (zeta₁_pos P))
  rw [stateTransition_cutoff P hsign x]
  ext i
  fin_cases i <;>
    simp [cutoffTransitionMatrix, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      cons_val_zero, cons_val_one, cons_val_two, cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, hz1_ne]

/-- The second column of `\mathcal{M}(±i \omega_c)` is `(0, 1, 0, 0)ᵀ` (`Preprint.tex:366`). -/
theorem boundaryMatrix_cutoff_col1 (P : TimoshenkoBeamParams) {sign : ℂ} (hsign : sign ^ 2 = 1) :
    (fun i : Fin 4 ↦ boundaryMatrix P (sign * Complex.I * (cutoffFreq P : ℂ)) i 1) =
      ![0, 1, 0, 0] := by
  have hcol := stateTransition_cutoff_col2 P hsign P.shakerPos
  have h0 : stateTransition P (sign * Complex.I * (cutoffFreq P : ℂ)) P.shakerPos 0 2 = 0 :=
    congrFun hcol 0
  have h1 : stateTransition P (sign * Complex.I * (cutoffFreq P : ℂ)) P.shakerPos 1 2 = 0 :=
    congrFun hcol 1
  have h2 : stateTransition P (sign * Complex.I * (cutoffFreq P : ℂ)) P.shakerPos 2 2 = 1 :=
    congrFun hcol 2
  have h3 : stateTransition P (sign * Complex.I * (cutoffFreq P : ℂ)) P.shakerPos 3 2 = 0 :=
    congrFun hcol 3
  ext i
  fin_cases i <;> simp [boundaryMatrix_def, h0, h1, h2, h3]

/-- The fourth column of `\mathcal{M}(±i \omega_c)` is `(0, -1, 0, 0)ᵀ` (`Preprint.tex:366`). -/
theorem boundaryMatrix_cutoff_col3 (P : TimoshenkoBeamParams) {sign : ℂ} (hsign : sign ^ 2 = 1) :
    (fun i : Fin 4 ↦ boundaryMatrix P (sign * Complex.I * (cutoffFreq P : ℂ)) i 3) =
      ![0, -1, 0, 0] := by
  have hcol := stateTransition_cutoff_col2 P hsign (P.shakerPos - P.length)
  have h0 :
      stateTransition P (sign * Complex.I * (cutoffFreq P : ℂ)) (P.shakerPos - P.length) 0 2 = 0 :=
    congrFun hcol 0
  have h1 :
      stateTransition P (sign * Complex.I * (cutoffFreq P : ℂ)) (P.shakerPos - P.length) 1 2 = 0 :=
    congrFun hcol 1
  have h2 :
      stateTransition P (sign * Complex.I * (cutoffFreq P : ℂ)) (P.shakerPos - P.length) 2 2 = 1 :=
    congrFun hcol 2
  have h3 :
      stateTransition P (sign * Complex.I * (cutoffFreq P : ℂ)) (P.shakerPos - P.length) 3 2 = 0 :=
    congrFun hcol 3
  ext i
  fin_cases i <;> simp [boundaryMatrix_def, h0, h1, h2, h3]

/-- Statement 2.1 (`Preprint.tex:352-377`): at the cutoff frequencies
`s = ±i \omega_c`, the second and fourth columns `(0, ±1, 0, 0)ᵀ` of `\mathcal{M}(s)` are linearly
dependent, so `\det(\mathcal{M}(±i \omega_c)) = 0` (`±i \omega_c ∉ S`). -/
theorem det_boundaryMatrix_cutoff_eq_zero (P : TimoshenkoBeamParams)
    {sign : ℂ} (hsign : sign ^ 2 = 1) :
    (boundaryMatrix P (sign * Complex.I * (cutoffFreq P : ℂ))).det = 0 := by
  let s := sign * Complex.I * (cutoffFreq P : ℂ)
  rw [← exists_mulVec_eq_zero_iff]
  refine ⟨![0, 1, 0, 1], ?_, ?_⟩
  · intro h
    have h1 := congrFun h 1
    simp at h1
  · have hc1 := boundaryMatrix_cutoff_col1 P hsign
    have hc3 := boundaryMatrix_cutoff_col3 P hsign
    ext i
    change (boundaryMatrix P s).mulVec ![0, 1, 0, 1] i = 0
    fin_cases i
    · have hi1 : boundaryMatrix P s 0 1 = 0 := congrFun hc1 0
      have hi3 : boundaryMatrix P s 0 3 = 0 := congrFun hc3 0
      simp [mulVec, dotProduct, Fin.sum_univ_four, hi1, hi3]
    · have hi1 : boundaryMatrix P s 1 1 = 1 := congrFun hc1 1
      have hi3 : boundaryMatrix P s 1 3 = -1 := congrFun hc3 1
      simp [mulVec, dotProduct, Fin.sum_univ_four, hi1, hi3]
    · have hi1 : boundaryMatrix P s 2 1 = 0 := congrFun hc1 2
      have hi3 : boundaryMatrix P s 2 3 = 0 := congrFun hc3 2
      simp [mulVec, dotProduct, Fin.sum_univ_four, hi1, hi3]
    · have hi1 : boundaryMatrix P s 3 1 = 0 := congrFun hc1 3
      have hi3 : boundaryMatrix P s 3 3 = 0 := congrFun hc3 3
      simp [mulVec, dotProduct, Fin.sum_univ_four, hi1, hi3]

/-- Corollary for `s = +i \omega_c` (`Preprint.tex:353`). -/
theorem det_boundaryMatrix_pos_cutoff_eq_zero (P : TimoshenkoBeamParams) :
    (boundaryMatrix P (Complex.I * (cutoffFreq P : ℂ))).det = 0 := by
  simpa using det_boundaryMatrix_cutoff_eq_zero P (sign := 1) (one_pow 2)

/-- Corollary for `s = -i \omega_c` (`Preprint.tex:353`). -/
theorem det_boundaryMatrix_neg_cutoff_eq_zero (P : TimoshenkoBeamParams) :
    (boundaryMatrix P (-Complex.I * (cutoffFreq P : ℂ))).det = 0 := by
  simpa using det_boundaryMatrix_cutoff_eq_zero P (sign := -1) (neg_one_sq)

/-- Row 2 of `\mathcal{M}(±i \omega_c)` equals `b = -K / EI` times row 0 for every
`P : TimoshenkoBeamParams`. -/
theorem boundaryMatrix_cutoff_row2 (P : TimoshenkoBeamParams) {sign : ℂ} (hsign : sign ^ 2 = 1)
    (j : Fin 4) :
    boundaryMatrix P (sign * Complex.I * (cutoffFreq P : ℂ)) 2 j =
      coeffB P * boundaryMatrix P (sign * Complex.I * (cutoffFreq P : ℂ)) 0 j := by
  have hK : (P.shearStiffness : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.shearStiffness_pos)
  have hIρ : (P.rotaryInertia : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.rotaryInertia_pos)
  have hEI : (P.bendingStiffness : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt P.bendingStiffness_pos)
  have hz1_ne : (zeta₁ P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (zeta₁_pos P))
  have hz2_ne : (zeta₂ P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (zeta₂_pos P))
  have hz2_sq : ((zeta₂ P : ℂ)) ^ 2 = (P.rotaryInertia : ℂ) * P.bendingStiffness := by
    exact_mod_cast zeta₂_sq P
  rw [boundaryMatrix_def, coeffB_def,
    stateTransition_cutoff P hsign P.shakerPos,
    stateTransition_cutoff P hsign (P.shakerPos - P.length)]
  fin_cases j <;>
    simp only [cutoffTransitionMatrix, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val_two,
      cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  · field_simp [hEI, hz1_ne, hz2_ne]
    rw [hz2_sq]
    ring
  · ring
  · field_simp [hEI, hz1_ne, hz2_ne]
    rw [hz2_sq]
    ring
  · ring

/-- Every column-3 cofactor of `\mathcal{M}(±i \omega_c)` vanishes (`adjugate j 3 = 0`) because
rows `0` and `2` of `\mathcal{M}(±i \omega_c)` are linearly dependent. -/
theorem boundaryMatrix_cutoff_adjugate_col3_eq_zero (P : TimoshenkoBeamParams)
    {sign : ℂ} (hsign : sign ^ 2 = 1) (j : Fin 4) :
    (boundaryMatrix P (sign * Complex.I * (cutoffFreq P : ℂ))).adjugate j 3 = 0 := by
  let M := boundaryMatrix P (sign * Complex.I * (cutoffFreq P : ℂ))
  let N : Matrix (Fin 4) (Fin 4) ℂ := M.updateRow 3 (Pi.single j 1)
  have hrow : N 2 = coeffB P • N 0 := by
    ext k
    simpa [N, M] using boundaryMatrix_cutoff_row2 P hsign k
  have hdetN : N.det = 0 := by
    have h1 : (N.updateRow 2 (N 2 + (-coeffB P) • N 0)).det = N.det :=
      Matrix.det_updateRow_add_smul_self N (by decide) (-coeffB P)
    have hzero : N.updateRow 2 (N 2 + (-coeffB P) • N 0) = N.updateRow 2 0 := by
      ext i k
      fin_cases i <;> simp [hrow, neg_smul]
    rw [← h1, hzero]
    exact Matrix.det_eq_zero_of_row_eq_zero (2 : Fin 4) (fun _ ↦ rfl)
  simpa [M, N, Matrix.adjugate_apply] using hdetN

/-- Regularized `4 × 4` boundary matrix `\widetilde{\mathcal{M}}(s)` obtained by replacing row 2
of `\mathcal{M}(s)` with `(row 2 - b \cdot row 0) / c(s)`, i.e. the exact spatial integral of
`\Psi(t)` across `[0, \ell_0]` and `[\ell_0, \ell]`. -/
noncomputable def reducedBoundaryMatrix (P : TimoshenkoBeamParams) (s : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let M := boundaryMatrix P s
  M.updateRow 2
    ![∫ t in (0 : ℝ)..P.shakerPos, stateTransition P s t 2 1,
      ∫ t in (0 : ℝ)..P.shakerPos, stateTransition P s t 2 2,
      -(∫ t in (0 : ℝ)..(P.shakerPos - P.length), stateTransition P s t 2 1),
      -(∫ t in (0 : ℝ)..(P.shakerPos - P.length), stateTransition P s t 2 2)]

private lemma stateTransition_row3_sub_coeffB_row0 (P : TimoshenkoBeamParams) (s : ℂ)
    {j : Fin 4} (hj : j = 1 ∨ j = 2) (x : ℝ) :
    stateTransition P s x 3 j - coeffB P * stateTransition P s x 0 j =
      coeffC P s * ∫ t in (0 : ℝ)..x, stateTransition P s t 2 j := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun y ↦ stateTransition P s y 3 j - coeffB P * stateTransition P s y 0 j)
        (coeffC P s * stateTransition P s t 2 j) t := by
    intro t _
    have h3 := hasDerivAt_stateTransition_entry P s 3 j t
    have h0 := (hasDerivAt_stateTransition_entry P s 0 j t).const_mul (coeffB P)
    refine (h3.sub h0).congr_deriv ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [systemMatrix_def]
  have hint : IntervalIntegrable (fun t ↦ coeffC P s * stateTransition P s t 2 j) volume 0 x := by
    refine Continuous.intervalIntegrable ?_ 0 x
    have hE : Continuous (fun y : ℝ ↦ stateTransition P s y 2 j) :=
      continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_stateTransition_entry P s 2 j y).continuousAt
    exact continuous_const.mul hE
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have h0 : stateTransition P s 0 3 j - coeffB P * stateTransition P s 0 0 j = 0 := by
    rcases hj with rfl | rfl <;> simp [stateTransition_zero]
  rw [h0, sub_zero] at hftc
  exact hftc.symm

/-- Exact determinant factorization `\det(\mathcal{M}(s)) = c(s) \det(\widetilde{\mathcal{M}}(s))`
holding identically for all `s ∈ ℂ`. -/
theorem det_boundaryMatrix_eq_coeffC_mul_reduced (P : TimoshenkoBeamParams) (s : ℂ) :
    (boundaryMatrix P s).det = coeffC P s * (reducedBoundaryMatrix P s).det := by
  have h1 := stateTransition_row3_sub_coeffB_row0 P s (j := 1) (Or.inl rfl) P.shakerPos
  have h2 := stateTransition_row3_sub_coeffB_row0 P s (j := 2) (Or.inr rfl) P.shakerPos
  have h3 := stateTransition_row3_sub_coeffB_row0 P s (j := 1) (Or.inl rfl)
    (P.shakerPos - P.length)
  have h4 := stateTransition_row3_sub_coeffB_row0 P s (j := 2) (Or.inr rfl)
    (P.shakerPos - P.length)
  have hrow : boundaryMatrix P s 2 - coeffB P • boundaryMatrix P s 0 =
      coeffC P s • reducedBoundaryMatrix P s 2 := by
    ext j
    fin_cases j
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, reducedBoundaryMatrix,
        updateRow_self, Fin.isValue, Fin.zero_eta, cons_val_zero]
      rw [boundaryMatrix_def]
      simp only [Fin.isValue, cons_val_zero, cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      linear_combination h1
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, reducedBoundaryMatrix,
        updateRow_self, Fin.isValue, Fin.mk_one, cons_val_one]
      rw [boundaryMatrix_def]
      simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination h2
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, reducedBoundaryMatrix,
        updateRow_self, Fin.isValue, Fin.reduceFinMk, cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [boundaryMatrix_def]
      simp only [Fin.isValue, cons_val_zero, cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      linear_combination -h3
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, reducedBoundaryMatrix,
        updateRow_self, Fin.isValue, Fin.reduceFinMk, cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      rw [boundaryMatrix_def]
      simp only [Fin.isValue, cons_val_zero, cons_val_two, cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination -h4
  have hupd_row : boundaryMatrix P s 2 + (-coeffB P) • boundaryMatrix P s 0 =
      coeffC P s • reducedBoundaryMatrix P s 2 := by
    ext k
    have hk := congrFun hrow k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      neg_mul] at hk ⊢
    linear_combination hk
  set r2 : Fin 4 → ℂ :=
    ![∫ t in (0 : ℝ)..P.shakerPos, stateTransition P s t 2 1,
      ∫ t in (0 : ℝ)..P.shakerPos, stateTransition P s t 2 2,
      -(∫ t in (0 : ℝ)..(P.shakerPos - P.length), stateTransition P s t 2 1),
      -(∫ t in (0 : ℝ)..(P.shakerPos - P.length), stateTransition P s t 2 2)]
  have hr2_eq : reducedBoundaryMatrix P s 2 = r2 := by
    simp [reducedBoundaryMatrix, r2]
  rw [hr2_eq] at hupd_row
  have hred_eq : reducedBoundaryMatrix P s = (boundaryMatrix P s).updateRow 2 r2 := rfl
  rw [hred_eq]
  generalize boundaryMatrix P s = M at hupd_row ⊢
  have hdet1 : (M.updateRow 2 (M 2 + (-coeffB P) • M 0)).det = M.det :=
    Matrix.det_updateRow_add_smul_self M (by decide) (-coeffB P)
  have hupd : M.updateRow 2 (M 2 + (-coeffB P) • M 0) = M.updateRow 2 (coeffC P s • r2) := by
    rw [hupd_row]
  rw [← hdet1, hupd]
  exact Matrix.det_updateRow_smul M 2 (coeffC P s) r2

/-- Away from `s = ±i \omega_c` and on `S`, `\mathcal{M}(s)^{-1} (0,0,0,1)^T` equals
`\widetilde{\mathcal{M}}(s)^{-1} (0,0,0,1)^T`. -/
theorem boundaryMatrix_inv_col3_eq_reduced (P : TimoshenkoBeamParams) {s : ℂ}
    (hs : s ∈ regularFreqSet P) (j : Fin 4) :
    (boundaryMatrix P s)⁻¹ j 3 = (reducedBoundaryMatrix P s)⁻¹ j 3 := by
  have hdetM : (boundaryMatrix P s).det ≠ 0 := (mem_regularFreqSet_iff P s).mp hs
  have hdetR : (reducedBoundaryMatrix P s).det ≠ 0 := by
    intro h0
    apply hdetM
    rw [det_boundaryMatrix_eq_coeffC_mul_reduced, h0, mul_zero]
  let η : Fin 4 → ℂ := (reducedBoundaryMatrix P s)⁻¹.mulVec ![0, 0, 0, 1]
  have hR_η : (reducedBoundaryMatrix P s).mulVec η = ![0, 0, 0, 1] := by
    dsimp [η]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetR), one_mulVec]
  have hrow0 : (boundaryMatrix P s).mulVec η 0 = 0 := by
    have h0 := congrFun hR_η 0
    dsimp only [reducedBoundaryMatrix] at h0
    simpa [mulVec, Matrix.updateRow_ne (by decide : (0 : Fin 4) ≠ 2)] using h0
  have hrow1 : (boundaryMatrix P s).mulVec η 1 = 0 := by
    have h1 := congrFun hR_η 1
    dsimp only [reducedBoundaryMatrix] at h1
    simpa [mulVec, Matrix.updateRow_ne (by decide : (1 : Fin 4) ≠ 2)] using h1
  have hrow3 : (boundaryMatrix P s).mulVec η 3 = 1 := by
    have h3 := congrFun hR_η 3
    dsimp only [reducedBoundaryMatrix] at h3
    simpa [mulVec, Matrix.updateRow_ne (by decide : (3 : Fin 4) ≠ 2)] using h3
  have hrow2R : (reducedBoundaryMatrix P s).mulVec η 2 = 0 := by
    simpa using congrFun hR_η 2
  have hrow2 : (boundaryMatrix P s).mulVec η 2 = 0 := by
    have h1 := stateTransition_row3_sub_coeffB_row0 P s (j := 1) (Or.inl rfl) P.shakerPos
    have h2 := stateTransition_row3_sub_coeffB_row0 P s (j := 2) (Or.inr rfl) P.shakerPos
    have h3 := stateTransition_row3_sub_coeffB_row0 P s (j := 1) (Or.inl rfl)
      (P.shakerPos - P.length)
    have h4 := stateTransition_row3_sub_coeffB_row0 P s (j := 2) (Or.inr rfl)
      (P.shakerPos - P.length)
    simp only [mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue] at hrow0 ⊢
    simp only [mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
      reducedBoundaryMatrix, updateRow_self, cons_val_zero, cons_val_one,
      cons_val_two, cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hrow2R
    have hlhs :
        boundaryMatrix P s 2 0 * η 0 + boundaryMatrix P s 2 1 * η 1 +
          boundaryMatrix P s 2 2 * η 2 + boundaryMatrix P s 2 3 * η 3 -
          coeffB P * (boundaryMatrix P s 0 0 * η 0 + boundaryMatrix P s 0 1 * η 1 +
            boundaryMatrix P s 0 2 * η 2 + boundaryMatrix P s 0 3 * η 3) =
          coeffC P s *
            ((∫ t in (0 : ℝ)..P.shakerPos, stateTransition P s t 2 1) * η 0 +
              (∫ t in (0 : ℝ)..P.shakerPos, stateTransition P s t 2 2) * η 1 +
              -(∫ t in (0 : ℝ)..(P.shakerPos - P.length), stateTransition P s t 2 1) * η 2 +
              -(∫ t in (0 : ℝ)..(P.shakerPos - P.length), stateTransition P s t 2 2) * η 3) := by
      rw [boundaryMatrix_def]
      simp only [Fin.isValue, cons_val_zero, cons_val_one,
        cons_val_two, cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination η 0 * h1 + η 1 * h2 - η 2 * h3 - η 3 * h4
    rw [hrow2R, mul_zero, hrow0, mul_zero, sub_zero] at hlhs
    exact hlhs
  have hM_η : (boundaryMatrix P s).mulVec η = ![0, 0, 0, 1] := by
    ext i
    fin_cases i <;> assumption
  have hinv_eq : (boundaryMatrix P s)⁻¹.mulVec ![0, 0, 0, 1] = η := by
    rw [← hM_η, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM), one_mulVec]
  simpa [η, mulVec, dotProduct, Fin.sum_univ_four] using congrFun hinv_eq j

/-- Continuity of `s ↦ stateTransition P s x` on `ℂ × ℝ`. -/
private lemma continuous_stateTransition_prod (P : TimoshenkoBeamParams) :
    Continuous (fun p : ℂ × ℝ ↦ stateTransition P p.1 p.2) := by
  open scoped Norms.Operator in
  have hexp : Continuous (NormedSpace.exp : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ) :=
    NormedSpace.exp_continuous
  have hA : Continuous (fun s : ℂ ↦ systemMatrix P s) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [systemMatrix_def, coeffA_def, coeffB_def, coeffC_def,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        cons_val_zero, cons_val_one, cons_val_two, cons_val_three,
        Matrix.vecHead, Matrix.vecTail] <;>
      fun_prop
  have hsmul : Continuous (fun p : ℂ × ℝ ↦ (p.2 : ℂ) • systemMatrix P p.1) :=
    (Complex.continuous_ofReal.comp continuous_snd).smul (hA.comp continuous_fst)
  simpa only [Function.comp_def, ← stateTransition_def] using hexp.comp hsmul

/-- Continuity of `s ↦ reducedBoundaryMatrix P s` everywhere on `ℂ`. -/
theorem continuous_reducedBoundaryMatrix (P : TimoshenkoBeamParams) :
    Continuous (fun s : ℂ ↦ reducedBoundaryMatrix P s) := by
  have hE : ∀ x : ℝ, Continuous (fun s : ℂ ↦ stateTransition P s x) := fun x ↦
    (continuous_stateTransition_prod P).comp (continuous_id.prodMk continuous_const)
  have hI : ∀ x : ℝ, ∀ j : Fin 4,
      Continuous (fun s : ℂ ↦ ∫ t in (0 : ℝ)..x, stateTransition P s t 2 j) := fun x j ↦ by
    have hcont_fn : Continuous (Function.uncurry fun s : ℂ ↦ fun t : ℝ ↦
        stateTransition P s t 2 j) :=
      ((continuous_apply j).comp ((continuous_apply 2).comp
        (continuous_stateTransition_prod P)))
    exact (intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := 0) hcont_fn).comp
      (continuous_id.prodMk continuous_const)
  have hM : Continuous (fun s : ℂ ↦ boundaryMatrix P s) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [boundaryMatrix_def, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        cons_val_zero, cons_val_one, cons_val_two, cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] <;>
      fun_prop
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [reducedBoundaryMatrix, Matrix.updateRow_apply,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, reduceIte] <;>
    first
    | exact (hM.matrix_elem _ _)
    | exact (hI _ _)
    | exact (hI _ _).neg

/-- Closed-form determinant of `\widetilde{\mathcal{M}}(±i \omega_c)` at the cutoff frequency:
`\det(\widetilde{\mathcal{M}}(±i \omega_c)) =`
`-\ell (E^L_{01}(-K E^R_{11}) + E^R_{01}(K E^L_{11} + z E^L_{01}))`. -/
theorem det_reducedBoundaryMatrix_cutoff (P : TimoshenkoBeamParams)
    {sign : ℂ} (hsign : sign ^ 2 = 1) :
    let s := sign * Complex.I * (cutoffFreq P : ℂ)
    let EL := cutoffTransitionMatrix P P.shakerPos
    let ER := cutoffTransitionMatrix P (P.shakerPos - P.length)
    let z := (P.shakerMass : ℂ) * s ^ 2 + P.springStiffness + P.dampingCoeff * s
    (reducedBoundaryMatrix P s).det =
      -(P.length : ℂ) * (EL 0 1 * (-(P.shearStiffness : ℂ) * ER 1 1) -
        (-ER 0 1) * ((P.shearStiffness : ℂ) * EL 1 1 + z * EL 0 1)) := by
  intro s EL ER z
  have hEL := stateTransition_cutoff P hsign P.shakerPos
  have hER := stateTransition_cutoff P hsign (P.shakerPos - P.length)
  have hcol1 := boundaryMatrix_cutoff_col1 P hsign
  have hcol3 := boundaryMatrix_cutoff_col3 P hsign
  have hI1 : (∫ t in (0 : ℝ)..P.shakerPos, stateTransition P s t 2 2) = (P.shakerPos : ℂ) := by
    have hcongr : EqOn (fun t ↦ stateTransition P s t 2 2) (fun _ ↦ (1 : ℂ))
        (uIcc 0 P.shakerPos) := fun t _ ↦ congrFun (stateTransition_cutoff_col2 P hsign t) 2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul, mul_one]
  have hI3 : (∫ t in (0 : ℝ)..(P.shakerPos - P.length), stateTransition P s t 2 2) =
      ((P.shakerPos - P.length : ℝ) : ℂ) := by
    have hcongr : EqOn (fun t ↦ stateTransition P s t 2 2) (fun _ ↦ (1 : ℂ))
        (uIcc 0 (P.shakerPos - P.length)) := fun t _ ↦
      congrFun (stateTransition_cutoff_col2 P hsign t) 2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul, mul_one]
  let MR : Matrix (Fin 4) (Fin 4) ℂ := reducedBoundaryMatrix P s
  have h00 : MR 0 0 = EL 0 1 := by
    dsimp only [MR, reducedBoundaryMatrix]
    rw [Matrix.updateRow_ne (by decide), boundaryMatrix_def]
    dsimp only [s, EL]
    rw [hEL]
    rfl
  have h02 : MR 0 2 = -ER 0 1 := by
    dsimp only [MR, reducedBoundaryMatrix]
    rw [Matrix.updateRow_ne (by decide), boundaryMatrix_def]
    dsimp only [s, ER]
    rw [hER]
    rfl
  have h30 : MR 3 0 = (P.shearStiffness : ℂ) * EL 1 1 + z * EL 0 1 := by
    dsimp only [MR, reducedBoundaryMatrix]
    rw [Matrix.updateRow_ne (by decide), boundaryMatrix_def]
    dsimp only [s, EL, z]
    rw [hEL]
    rfl
  have h32 : MR 3 2 = -(P.shearStiffness : ℂ) * ER 1 1 := by
    dsimp only [MR, reducedBoundaryMatrix]
    rw [Matrix.updateRow_ne (by decide), boundaryMatrix_def]
    dsimp only [s, ER]
    rw [hER]
    rfl
  let M4 : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![EL 0 1, 0, -ER 0 1, 0],
      ![MR 1 0, 1, MR 1 2, -1],
      ![MR 2 0, (P.shakerPos : ℂ), MR 2 2, (P.length : ℂ) - (P.shakerPos : ℂ)],
      ![(P.shearStiffness : ℂ) * EL 1 1 + z * EL 0 1, 0,
        -(P.shearStiffness : ℂ) * ER 1 1, 0]]
  have hMR : MR = M4 := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact congrFun hcol1 0
    · exact h02
    · exact congrFun hcol3 0
    · rfl
    · exact congrFun hcol1 1
    · rfl
    · exact congrFun hcol3 1
    · rfl
    · simpa [MR, reducedBoundaryMatrix, M4] using hI1
    · rfl
    · have h23 : MR 2 3 = -((P.shakerPos - P.length : ℝ) : ℂ) := by
        simp [MR, reducedBoundaryMatrix, hI3]
      have hM423 : M4 2 3 = (P.length : ℂ) - (P.shakerPos : ℂ) := rfl
      change MR 2 3 = M4 2 3
      rw [h23, hM423, Complex.ofReal_sub]
      ring
    · exact h30
    · exact congrFun hcol1 3
    · exact h32
    · exact congrFun hcol3 3
  change MR.det = _
  rw [hMR, Matrix.det_succ_row M4 0, Fin.sum_univ_four]
  have hz1 : M4 0 1 = 0 := rfl
  have hz3 : M4 0 3 = 0 := rfl
  rw [hz1, hz3]
  simp only [mul_zero, zero_mul, add_zero]
  have hsub0 : (M4.submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det =
      (Matrix.of ![![1, MR 1 2, -1],
        ![(P.shakerPos : ℂ), MR 2 2, (P.length : ℂ) - (P.shakerPos : ℂ)],
        ![0, -(P.shearStiffness : ℂ) * ER 1 1, 0]] :
        Matrix (Fin 3) (Fin 3) ℂ).det := by
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsub2 : (M4.submatrix (Fin.succAbove 0) (Fin.succAbove 2)).det =
      (Matrix.of ![![MR 1 0, 1, -1],
        ![MR 2 0, (P.shakerPos : ℂ), (P.length : ℂ) - (P.shakerPos : ℂ)],
        ![(P.shearStiffness : ℂ) * EL 1 1 + z * EL 0 1, 0, 0]] :
        Matrix (Fin 3) (Fin 3) ℂ).det := by
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hsub0, hsub2, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue, cons_val_zero, cons_val_one, cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  change (-1 : ℂ) ^ (0 + 0) * EL 0 1 * _ +
    (-1 : ℂ) ^ (0 + 2) * (-ER 0 1) * _ = _
  ring

/-- Non-degeneracy of `\det(\widetilde{\mathcal{M}}(±i \omega_c))` whenever at least one of the
beam segments has nonzero cutoff sine mode `\sin((\zeta_1/\zeta_2)\ell_0) ≠ 0` or
`\sin((\zeta_1/\zeta_2)(\ell_0 - \ell)) ≠ 0`. -/
theorem det_reducedBoundaryMatrix_cutoff_ne_zero (P : TimoshenkoBeamParams)
    {sign : ℝ} (hsign : sign ^ 2 = 1)
    (hsine : Real.sin (zeta₁ P / zeta₂ P * P.shakerPos) ≠ 0 ∨
      Real.sin (zeta₁ P / zeta₂ P * (P.shakerPos - P.length)) ≠ 0) :
    (reducedBoundaryMatrix P ((sign : ℂ) * Complex.I * (cutoffFreq P : ℂ))).det ≠ 0 := by
  have hsignC : ((sign : ℂ)) ^ 2 = 1 := by exact_mod_cast hsign
  have hdet := det_reducedBoundaryMatrix_cutoff P hsignC
  rw [hdet]
  have hl_ne : (P.length : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.length_pos)
  refine mul_ne_zero (neg_ne_zero.mpr hl_ne) ?_
  set α : ℝ := zeta₁ P / zeta₂ P
  set sL : ℝ := Real.sin (α * P.shakerPos)
  set cL : ℝ := Real.cos (α * P.shakerPos)
  set sR : ℝ := Real.sin (α * (P.shakerPos - P.length))
  set cR : ℝ := Real.cos (α * (P.shakerPos - P.length))
  set r : ℝ := zeta₂ P / zeta₁ P
  have hr_pos : 0 < r := div_pos (zeta₂_pos P) (zeta₁_pos P)
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hz1_pos : 0 < zeta₁ P := zeta₁_pos P
  have hz1_ne : (zeta₁ P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hz1_pos)
  have hK_pos : 0 < P.shearStiffness := P.shearStiffness_pos
  have hd_pos : 0 < P.dampingCoeff := P.dampingCoeff_pos
  have hω_pos : 0 < cutoffFreq P := cutoffFreq_pos P
  have hEL01 : cutoffTransitionMatrix P P.shakerPos 0 1 = ((r * sL : ℝ) : ℂ) := by
    simp [cutoffTransitionMatrix, α, r, sL]
    field_simp [hz1_ne]
  have hER01 : cutoffTransitionMatrix P (P.shakerPos - P.length) 0 1 = ((r * sR : ℝ) : ℂ) := by
    simp [cutoffTransitionMatrix, α, r, sR]
    field_simp [hz1_ne]
  have hEL11 : cutoffTransitionMatrix P P.shakerPos 1 1 = (cL : ℂ) := by
    simp [cutoffTransitionMatrix, α, cL]
    field_simp [hz1_ne]
  have hER11 : cutoffTransitionMatrix P (P.shakerPos - P.length) 1 1 = (cR : ℂ) := by
    simp [cutoffTransitionMatrix, α, cR]
    field_simp [hz1_ne]
  rw [hEL01, hER01, hEL11, hER11]
  by_cases hL : sL ≠ 0
  · by_cases hR : sR ≠ 0
    · intro hzero
      have him := congrArg Complex.im hzero
      have hz_im : ((P.shakerMass : ℂ) * ((sign : ℂ) * Complex.I * (cutoffFreq P : ℂ)) ^ 2 +
          P.springStiffness +
          P.dampingCoeff * ((sign : ℂ) * Complex.I * (cutoffFreq P : ℂ))).im =
          P.dampingCoeff * sign * cutoffFreq P := by
        simp [sq]
        ring
      have hre_sub :
          (((r * sL : ℝ) : ℂ) * (-(P.shearStiffness : ℂ) * (cR : ℂ)) -
            (-((r * sR : ℝ) : ℂ)) *
              ((P.shearStiffness : ℂ) * (cL : ℂ) +
                ((P.shakerMass : ℂ) * ((sign : ℂ) * Complex.I * (cutoffFreq P : ℂ)) ^ 2 +
                  P.springStiffness +
                  P.dampingCoeff * ((sign : ℂ) * Complex.I * (cutoffFreq P : ℂ))) *
                  ((r * sL : ℝ) : ℂ))).im =
            r * r * sL * sR * (P.dampingCoeff * sign * cutoffFreq P) := by
        have hI2 : (((sign : ℂ) * Complex.I * (cutoffFreq P : ℂ)) ^ 2).im = 0 := by
          simp [sq]
        simp [Complex.mul_im, Complex.add_im, hI2]
        ring
      rw [hre_sub] at him
      have hsign_ne : sign ≠ 0 := by
        intro hs0
        rw [hs0] at hsign
        norm_num at hsign
      have hprod : r * r * sL * sR * (P.dampingCoeff * sign * cutoffFreq P) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr_ne hr_ne) hL) hR)
          (mul_ne_zero (mul_ne_zero (ne_of_gt hd_pos) hsign_ne) (ne_of_gt hω_pos))
      exact hprod him
    · push Not at hR
      have hcR_ne : cR ≠ 0 := by
        intro hc0
        have h1 := Real.sin_sq_add_cos_sq (α * (P.shakerPos - P.length))
        rw [show Real.sin (α * (P.shakerPos - P.length)) = sR from rfl, hR,
          show Real.cos (α * (P.shakerPos - P.length)) = cR from rfl, hc0] at h1
        norm_num at h1
      rw [hR, mul_zero, Complex.ofReal_zero, neg_zero, zero_mul, sub_zero]
      push_cast
      exact mul_ne_zero
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_ne) (Complex.ofReal_ne_zero.mpr hL))
        (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hK_pos)))
          (Complex.ofReal_ne_zero.mpr hcR_ne))
  · push Not at hL
    have hR : sR ≠ 0 := hsine.resolve_left (not_not.mpr hL)
    have hcL_ne : cL ≠ 0 := by
      intro hc0
      have h1 := Real.sin_sq_add_cos_sq (α * P.shakerPos)
      rw [show Real.sin (α * P.shakerPos) = sL from rfl, hL,
        show Real.cos (α * P.shakerPos) = cL from rfl, hc0] at h1
      norm_num at h1
    rw [hL, mul_zero, Complex.ofReal_zero, zero_mul, zero_sub, mul_zero, add_zero]
    push_cast
    exact neg_ne_zero.mpr
      (mul_ne_zero
        (neg_ne_zero.mpr
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_ne) (Complex.ofReal_ne_zero.mpr hR)))
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hK_pos))
          (Complex.ofReal_ne_zero.mpr hcL_ne)))

/-- Removable-singularity theorem for `H₁(s)` at `s = ±i \omega_c`: under the non-degeneracy
condition `\sin((\zeta_1/\zeta_2)\ell_0) ≠ 0 ∨ \sin((\zeta_1/\zeta_2)(\ell_0 - \ell)) ≠ 0`,
`H₁(s)` converges to a finite limit as `s → ±i \omega_c` (`s ≠ ±i \omega_c`), so `±i \omega_c`
is not a pole of `H₁` (contradicting Statement 2.1). -/
theorem tendsto_transferFunction₁_cutoff (P : TimoshenkoBeamParams)
    {sign : ℝ} (hsign : sign ^ 2 = 1)
    (hsine : Real.sin (zeta₁ P / zeta₂ P * P.shakerPos) ≠ 0 ∨
      Real.sin (zeta₁ P / zeta₂ P * (P.shakerPos - P.length)) ≠ 0) :
    let s₀ : ℂ := (sign : ℂ) * Complex.I * (cutoffFreq P : ℂ)
    let Rinv := (reducedBoundaryMatrix P s₀)⁻¹
    let L₁ : ℂ :=
      if P.sensorPos ≤ P.shakerPos then
        let Ek := stateTransition P s₀ P.sensorPos
        Ek 0 1 * Rinv 0 3 + Ek 0 2 * Rinv 1 3
      else
        let Ekl := stateTransition P s₀ (P.sensorPos - P.length)
        Ekl 0 1 * Rinv 2 3 + Ekl 0 2 * Rinv 3 3
    Filter.Tendsto (transferFunction₁ P) (nhdsWithin s₀ {s₀}ᶜ) (nhds L₁) := by
  intro s₀ Rinv L₁
  have hdetR₀ : (reducedBoundaryMatrix P s₀).det ≠ 0 :=
    det_reducedBoundaryMatrix_cutoff_ne_zero P hsign hsine
  have hcontR := continuous_reducedBoundaryMatrix P
  have hcontInv : ContinuousAt (fun s ↦ (reducedBoundaryMatrix P s)⁻¹) s₀ := by
    have hring : ContinuousAt Ring.inverse (reducedBoundaryMatrix P s₀).det :=
      (continuousAt_inv₀ hdetR₀).congr
        (Filter.Eventually.of_forall fun z ↦ (Ring.inverse_eq_inv z).symm)
    exact (continuousAt_matrix_inv _ hring).comp hcontR.continuousAt
  have hcont_g : ContinuousAt (fun s : ℂ ↦
      let Minv := (reducedBoundaryMatrix P s)⁻¹
      if P.sensorPos ≤ P.shakerPos then
        let Ek := stateTransition P s P.sensorPos
        Ek 0 1 * Minv 0 3 + Ek 0 2 * Minv 1 3
      else
        let Ekl := stateTransition P s (P.sensorPos - P.length)
        Ekl 0 1 * Minv 2 3 + Ekl 0 2 * Minv 3 3) s₀ := by
    have hE : ∀ x : ℝ, Continuous (fun s : ℂ ↦ stateTransition P s x) := fun x ↦
      (continuous_stateTransition_prod P).comp (continuous_id.prodMk continuous_const)
    split_ifs <;>
      exact (((((hE _).matrix_elem _ _).continuousAt.mul
        ((continuous_apply_apply _ _).continuousAt.comp hcontInv))).add
        ((((hE _).matrix_elem _ _).continuousAt.mul
          ((continuous_apply_apply _ _).continuousAt.comp hcontInv))))
  have hev_det : ∀ᶠ s in nhdsWithin s₀ {s₀}ᶜ, (reducedBoundaryMatrix P s).det ≠ 0 :=
    (hcontR.matrix_det.continuousAt.eventually_ne hdetR₀).filter_mono nhdsWithin_le_nhds
  have hev_c : ∀ᶠ s in nhdsWithin s₀ {s₀}ᶜ, coeffC P s ≠ 0 := by
    have hs₀_ne : s₀ ≠ 0 := by
      have hsign_ne : (sign : ℂ) ≠ 0 := by
        intro hs0
        have : sign = 0 := Complex.ofReal_eq_zero.mp hs0
        rw [this] at hsign
        norm_num at hsign
      exact mul_ne_zero (mul_ne_zero hsign_ne Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (ne_of_gt (cutoffFreq_pos P)))
    have hnhds : ({0, -s₀}ᶜ : Set ℂ) ∈ nhds s₀ := by
      refine IsOpen.mem_nhds ?_ ?_
      · exact (Set.toFinite ({0, -s₀} : Set ℂ)).isClosed.isOpen_compl
      · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨hs₀_ne, ?_⟩
        intro hneg
        have : (2 : ℂ) * s₀ = 0 := by linear_combination hneg
        exact hs₀_ne (mul_eq_zero.mp this |>.resolve_left (by norm_num))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnhds] with s hs_ne hnot
    intro hc0
    have hEI_ne : (P.bendingStiffness : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt P.bendingStiffness_pos)
    have hIρ_ne : (P.rotaryInertia : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt P.rotaryInertia_pos)
    have hs₀_sq : s₀ ^ 2 = -((P.shearStiffness : ℂ) / P.rotaryInertia) := by
      have hsignC : ((sign : ℂ)) ^ 2 = 1 := by exact_mod_cast hsign
      have hω_sq : ((cutoffFreq P : ℂ)) ^ 2 = (P.shearStiffness : ℂ) / P.rotaryInertia := by
        exact_mod_cast cutoffFreq_sq P
      calc
        s₀ ^ 2 = ((sign : ℂ)) ^ 2 * Complex.I ^ 2 * ((cutoffFreq P : ℂ)) ^ 2 := by
          dsimp [s₀]; ring
        _ = -((P.shearStiffness : ℂ) / P.rotaryInertia) := by
          rw [hsignC, Complex.I_sq, hω_sq]; ring
    have hsq : s ^ 2 - s₀ ^ 2 = 0 := by
      have hc' : coeffC P s = 0 := hc0
      rw [coeffC_def, coeffB_def] at hc'
      rw [hs₀_sq]
      field_simp [hEI_ne, hIρ_ne] at hc' ⊢
      linear_combination hc'
    have hfac : (s - s₀) * (s + s₀) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact hs_ne (sub_eq_zero.mp hsub)
    · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact hnot.2 (by linear_combination hadd)
  refine hcont_g.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [hev_det, hev_c] with s hs_detR hs_c
  have hs_reg : s ∈ regularFreqSet P := by
    rw [mem_regularFreqSet_iff, det_boundaryMatrix_eq_coeffC_mul_reduced]
    exact mul_ne_zero hs_c hs_detR
  rw [transferFunction₁_def]
  split_ifs <;> dsimp only
  · rw [boundaryMatrix_inv_col3_eq_reduced P hs_reg 0,
      boundaryMatrix_inv_col3_eq_reduced P hs_reg 1]
  · rw [boundaryMatrix_inv_col3_eq_reduced P hs_reg 2,
      boundaryMatrix_inv_col3_eq_reduced P hs_reg 3]

/-- Removable-singularity theorem for `H₂(s)` at `s = ±i \omega_c`: under the same non-degeneracy
condition, `H₂(s)` converges to a finite limit as `s → ±i \omega_c` (`s ≠ ±i \omega_c`), so
`±i \omega_c` is not a pole of `H₂`. -/
theorem tendsto_transferFunction₂_cutoff (P : TimoshenkoBeamParams)
    {sign : ℝ} (hsign : sign ^ 2 = 1)
    (hsine : Real.sin (zeta₁ P / zeta₂ P * P.shakerPos) ≠ 0 ∨
      Real.sin (zeta₁ P / zeta₂ P * (P.shakerPos - P.length)) ≠ 0) :
    let s₀ : ℂ := (sign : ℂ) * Complex.I * (cutoffFreq P : ℂ)
    let Rinv := (reducedBoundaryMatrix P s₀)⁻¹
    let L₂ : ℂ :=
      if P.sensorPos ≤ P.shakerPos then
        let Ek := stateTransition P s₀ P.sensorPos
        Ek 3 1 * Rinv 0 3 + Ek 3 2 * Rinv 1 3
      else
        let Ekl := stateTransition P s₀ (P.sensorPos - P.length)
        Ekl 3 1 * Rinv 2 3 + Ekl 3 2 * Rinv 3 3
    Filter.Tendsto (transferFunction₂ P) (nhdsWithin s₀ {s₀}ᶜ) (nhds L₂) := by
  intro s₀ Rinv L₂
  have hdetR₀ : (reducedBoundaryMatrix P s₀).det ≠ 0 :=
    det_reducedBoundaryMatrix_cutoff_ne_zero P hsign hsine
  have hcontR := continuous_reducedBoundaryMatrix P
  have hcontInv : ContinuousAt (fun s ↦ (reducedBoundaryMatrix P s)⁻¹) s₀ := by
    have hring : ContinuousAt Ring.inverse (reducedBoundaryMatrix P s₀).det :=
      (continuousAt_inv₀ hdetR₀).congr
        (Filter.Eventually.of_forall fun z ↦ (Ring.inverse_eq_inv z).symm)
    exact (continuousAt_matrix_inv _ hring).comp hcontR.continuousAt
  have hcont_g : ContinuousAt (fun s : ℂ ↦
      let Minv := (reducedBoundaryMatrix P s)⁻¹
      if P.sensorPos ≤ P.shakerPos then
        let Ek := stateTransition P s P.sensorPos
        Ek 3 1 * Minv 0 3 + Ek 3 2 * Minv 1 3
      else
        let Ekl := stateTransition P s (P.sensorPos - P.length)
        Ekl 3 1 * Minv 2 3 + Ekl 3 2 * Minv 3 3) s₀ := by
    have hE : ∀ x : ℝ, Continuous (fun s : ℂ ↦ stateTransition P s x) := fun x ↦
      (continuous_stateTransition_prod P).comp (continuous_id.prodMk continuous_const)
    split_ifs <;>
      exact (((((hE _).matrix_elem _ _).continuousAt.mul
        ((continuous_apply_apply _ _).continuousAt.comp hcontInv))).add
        ((((hE _).matrix_elem _ _).continuousAt.mul
          ((continuous_apply_apply _ _).continuousAt.comp hcontInv))))
  have hev_det : ∀ᶠ s in nhdsWithin s₀ {s₀}ᶜ, (reducedBoundaryMatrix P s).det ≠ 0 :=
    (hcontR.matrix_det.continuousAt.eventually_ne hdetR₀).filter_mono nhdsWithin_le_nhds
  have hev_c : ∀ᶠ s in nhdsWithin s₀ {s₀}ᶜ, coeffC P s ≠ 0 := by
    have hs₀_ne : s₀ ≠ 0 := by
      have hsign_ne : (sign : ℂ) ≠ 0 := by
        intro hs0
        have : sign = 0 := Complex.ofReal_eq_zero.mp hs0
        rw [this] at hsign
        norm_num at hsign
      exact mul_ne_zero (mul_ne_zero hsign_ne Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (ne_of_gt (cutoffFreq_pos P)))
    have hnhds : ({0, -s₀}ᶜ : Set ℂ) ∈ nhds s₀ := by
      refine IsOpen.mem_nhds ?_ ?_
      · exact (Set.toFinite ({0, -s₀} : Set ℂ)).isClosed.isOpen_compl
      · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨hs₀_ne, ?_⟩
        intro hneg
        have : (2 : ℂ) * s₀ = 0 := by linear_combination hneg
        exact hs₀_ne (mul_eq_zero.mp this |>.resolve_left (by norm_num))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnhds] with s hs_ne hnot
    intro hc0
    have hEI_ne : (P.bendingStiffness : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt P.bendingStiffness_pos)
    have hIρ_ne : (P.rotaryInertia : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt P.rotaryInertia_pos)
    have hs₀_sq : s₀ ^ 2 = -((P.shearStiffness : ℂ) / P.rotaryInertia) := by
      have hsignC : ((sign : ℂ)) ^ 2 = 1 := by exact_mod_cast hsign
      have hω_sq : ((cutoffFreq P : ℂ)) ^ 2 = (P.shearStiffness : ℂ) / P.rotaryInertia := by
        exact_mod_cast cutoffFreq_sq P
      calc
        s₀ ^ 2 = ((sign : ℂ)) ^ 2 * Complex.I ^ 2 * ((cutoffFreq P : ℂ)) ^ 2 := by
          dsimp [s₀]; ring
        _ = -((P.shearStiffness : ℂ) / P.rotaryInertia) := by
          rw [hsignC, Complex.I_sq, hω_sq]; ring
    have hsq : s ^ 2 - s₀ ^ 2 = 0 := by
      have hc' : coeffC P s = 0 := hc0
      rw [coeffC_def, coeffB_def] at hc'
      rw [hs₀_sq]
      field_simp [hEI_ne, hIρ_ne] at hc' ⊢
      linear_combination hc'
    have hfac : (s - s₀) * (s + s₀) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact hs_ne (sub_eq_zero.mp hsub)
    · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact hnot.2 (by linear_combination hadd)
  refine hcont_g.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [hev_det, hev_c] with s hs_detR hs_c
  have hs_reg : s ∈ regularFreqSet P := by
    rw [mem_regularFreqSet_iff, det_boundaryMatrix_eq_coeffC_mul_reduced]
    exact mul_ne_zero hs_c hs_detR
  rw [transferFunction₂_def]
  split_ifs <;> dsimp only
  · rw [boundaryMatrix_inv_col3_eq_reduced P hs_reg 0,
      boundaryMatrix_inv_col3_eq_reduced P hs_reg 1]
  · rw [boundaryMatrix_inv_col3_eq_reduced P hs_reg 2,
      boundaryMatrix_inv_col3_eq_reduced P hs_reg 3]

/-- General refutation of Statement 2.1's pole claim (`Preprint.tex:352-354`): for every beam
configuration satisfying `\sin((\zeta_1/\zeta_2)\ell_0) ≠ 0` or
`\sin((\zeta_1/\zeta_2)(\ell_0 - \ell)) ≠ 0`, neither `H₁` nor `H₂` has a pole at `±i \omega_c`. -/
theorem not_isPole_transferFunction_cutoff (P : TimoshenkoBeamParams)
    {sign : ℝ} (hsign : sign ^ 2 = 1)
    (hsine : Real.sin (zeta₁ P / zeta₂ P * P.shakerPos) ≠ 0 ∨
      Real.sin (zeta₁ P / zeta₂ P * (P.shakerPos - P.length)) ≠ 0) :
    let s₀ : ℂ := (sign : ℂ) * Complex.I * (cutoffFreq P : ℂ)
    (¬ Filter.Tendsto (fun s ↦ ‖transferFunction₁ P s‖)
        (nhdsWithin s₀ {s₀}ᶜ) Filter.atTop) ∧
    (¬ Filter.Tendsto (fun s ↦ ‖transferFunction₂ P s‖)
        (nhdsWithin s₀ {s₀}ᶜ) Filter.atTop) := by
  intro s₀
  have ht1 := tendsto_transferFunction₁_cutoff P hsign hsine
  have ht2 := tendsto_transferFunction₂_cutoff P hsign hsine
  exact ⟨fun htop ↦ not_tendsto_atTop_of_tendsto_nhds ht1.norm htop,
    fun htop ↦ not_tendsto_atTop_of_tendsto_nhds ht2.norm htop⟩

/-- Explicit counterexample to Statement 2.1's pole claim (`Preprint.tex:352-354`) on the paper's
benchmark configuration `TimoshenkoBeamParams.benchmark` (`Preprint.tex:413-418`): both `H₁(s)` and
`H₂(s)` converge to finite limits as `s → ±i \omega_c` and remain bounded on a punctured
neighborhood, so neither `H₁` nor `H₂` has a pole at `±i \omega_c`. -/
theorem not_isPole_transferFunction₁_cutoff_benchmark {sign : ℝ} (hsign : sign ^ 2 = 1) :
    let s₀ : ℂ := (sign : ℂ) * Complex.I * (cutoffFreq TimoshenkoBeamParams.benchmark : ℂ)
    (¬ Filter.Tendsto (fun s ↦ ‖transferFunction₁ TimoshenkoBeamParams.benchmark s‖)
        (nhdsWithin s₀ {s₀}ᶜ) Filter.atTop) ∧
    (¬ Filter.Tendsto (fun s ↦ ‖transferFunction₂ TimoshenkoBeamParams.benchmark s‖)
        (nhdsWithin s₀ {s₀}ᶜ) Filter.atTop) := by
  have hsine :
      Real.sin (zeta₁ TimoshenkoBeamParams.benchmark / zeta₂ TimoshenkoBeamParams.benchmark *
        TimoshenkoBeamParams.benchmark.shakerPos) ≠ 0 := by
    set α : ℝ := zeta₁ TimoshenkoBeamParams.benchmark / zeta₂ TimoshenkoBeamParams.benchmark
    set θ : ℝ := α * TimoshenkoBeamParams.benchmark.shakerPos
    have hlow : (579 : ℝ) * Real.pi < θ := by
      have hα_sq : α ^ 2 =
          (TimoshenkoBeamParams.benchmark.shearStiffness *
            TimoshenkoBeamParams.benchmark.rotaryInertia +
            TimoshenkoBeamParams.benchmark.linearDensity *
            TimoshenkoBeamParams.benchmark.bendingStiffness) /
            (TimoshenkoBeamParams.benchmark.rotaryInertia *
              TimoshenkoBeamParams.benchmark.bendingStiffness) := by
        dsimp [α]
        rw [div_pow, zeta₁_sq, zeta₂_sq]
      have hθ_sq : 579 ^ 2 * Real.pi ^ 2 < θ ^ 2 := by
        have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        have hbm : (579 : ℝ) ^ 2 * 3.141593 ^ 2 <
            ((TimoshenkoBeamParams.benchmark.shearStiffness *
              TimoshenkoBeamParams.benchmark.rotaryInertia +
              TimoshenkoBeamParams.benchmark.linearDensity *
              TimoshenkoBeamParams.benchmark.bendingStiffness) /
              (TimoshenkoBeamParams.benchmark.rotaryInertia *
                TimoshenkoBeamParams.benchmark.bendingStiffness)) *
              TimoshenkoBeamParams.benchmark.shakerPos ^ 2 := by
          simp only [TimoshenkoBeamParams.benchmark_shearStiffness,
            TimoshenkoBeamParams.benchmark_rotaryInertia,
            TimoshenkoBeamParams.benchmark_linearDensity,
            TimoshenkoBeamParams.benchmark_bendingStiffness,
            TimoshenkoBeamParams.benchmark_shakerPos]
          norm_num
        have hsq_eq : θ ^ 2 =
            ((TimoshenkoBeamParams.benchmark.shearStiffness *
              TimoshenkoBeamParams.benchmark.rotaryInertia +
              TimoshenkoBeamParams.benchmark.linearDensity *
              TimoshenkoBeamParams.benchmark.bendingStiffness) /
              (TimoshenkoBeamParams.benchmark.rotaryInertia *
                TimoshenkoBeamParams.benchmark.bendingStiffness)) *
              TimoshenkoBeamParams.benchmark.shakerPos ^ 2 := by
          dsimp [θ]
          rw [mul_pow, hα_sq]
        rw [hsq_eq]
        nlinarith [sq_nonneg Real.pi]
      have hθ_pos : 0 ≤ θ := by
        exact mul_nonneg (div_nonneg (le_of_lt (zeta₁_pos _)) (le_of_lt (zeta₂_pos _)))
          (le_of_lt TimoshenkoBeamParams.benchmark.shakerPos_pos)
      nlinarith [Real.pi_pos]
    have hhigh : θ < (580 : ℝ) * Real.pi := by
      have hα_sq : α ^ 2 =
          (TimoshenkoBeamParams.benchmark.shearStiffness *
            TimoshenkoBeamParams.benchmark.rotaryInertia +
            TimoshenkoBeamParams.benchmark.linearDensity *
            TimoshenkoBeamParams.benchmark.bendingStiffness) /
            (TimoshenkoBeamParams.benchmark.rotaryInertia *
              TimoshenkoBeamParams.benchmark.bendingStiffness) := by
        dsimp [α]
        rw [div_pow, zeta₁_sq, zeta₂_sq]
      have hθ_sq : θ ^ 2 < 580 ^ 2 * Real.pi ^ 2 := by
        have hpi : 3.141592 < Real.pi := Real.pi_gt_d6
        have hbm : ((TimoshenkoBeamParams.benchmark.shearStiffness *
            TimoshenkoBeamParams.benchmark.rotaryInertia +
            TimoshenkoBeamParams.benchmark.linearDensity *
            TimoshenkoBeamParams.benchmark.bendingStiffness) /
            (TimoshenkoBeamParams.benchmark.rotaryInertia *
              TimoshenkoBeamParams.benchmark.bendingStiffness)) *
            TimoshenkoBeamParams.benchmark.shakerPos ^ 2 < 580 ^ 2 * 3.141592 ^ 2 := by
          simp only [TimoshenkoBeamParams.benchmark_shearStiffness,
            TimoshenkoBeamParams.benchmark_rotaryInertia,
            TimoshenkoBeamParams.benchmark_linearDensity,
            TimoshenkoBeamParams.benchmark_bendingStiffness,
            TimoshenkoBeamParams.benchmark_shakerPos]
          norm_num
        have hsq_eq : θ ^ 2 =
            ((TimoshenkoBeamParams.benchmark.shearStiffness *
              TimoshenkoBeamParams.benchmark.rotaryInertia +
              TimoshenkoBeamParams.benchmark.linearDensity *
              TimoshenkoBeamParams.benchmark.bendingStiffness) /
              (TimoshenkoBeamParams.benchmark.rotaryInertia *
                TimoshenkoBeamParams.benchmark.bendingStiffness)) *
              TimoshenkoBeamParams.benchmark.shakerPos ^ 2 := by
          dsimp [θ]
          rw [mul_pow, hα_sq]
        rw [hsq_eq]
        nlinarith [Real.pi_pos]
      have hθ_pos : 0 ≤ θ := by
        exact mul_nonneg (div_nonneg (le_of_lt (zeta₁_pos _)) (le_of_lt (zeta₂_pos _)))
          (le_of_lt TimoshenkoBeamParams.benchmark.shakerPos_pos)
      nlinarith [Real.pi_pos]
    have hsin_eq : Real.sin θ = -(Real.sin (θ - (579 : ℕ) * Real.pi)) := by
      have hodd : Real.sin (θ + (-579 : ℤ) * Real.pi) = (-1 : ℝ) ^ (-579 : ℤ) * Real.sin θ :=
        Real.sin_add_int_mul_pi θ (-579)
      have hzpow : (-1 : ℝ) ^ (-579 : ℤ) = -1 := by norm_num
      rw [hzpow] at hodd
      push_cast at hodd ⊢
      rw [neg_mul, ← sub_eq_add_neg] at hodd
      linarith
    have hpos : 0 < Real.sin (θ - (579 : ℕ) * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by push_cast; linarith) (by push_cast; linarith)
    rw [hsin_eq]
    linarith
  exact not_isPole_transferFunction_cutoff TimoshenkoBeamParams.benchmark hsign (Or.inl hsine)

end CutoffPoles

section PureShearMode

/-- Frequency-domain pure-shear eigenmode `(W(x), Ψ(x)) = (0, C)` at `s = ±i \omega_c`
(`Preprint.tex:493-495`): for every amplitude `C ∈ ℂ`, `(0, C)` solves the homogeneous Laplace
BVP `LaplaceBVP P (±i \omega_c) 0`. -/
noncomputable def cutoffPureShearLaplace (P : TimoshenkoBeamParams)
    {sign : ℂ} (hsign : sign ^ 2 = 1) (C : ℂ) :
    LaplaceBVP P (sign * Complex.I * (cutoffFreq P : ℂ)) 0 :=
  have hω_sq : ((cutoffFreq P : ℂ)) ^ 2 = (P.shearStiffness : ℂ) / P.rotaryInertia := by
    exact_mod_cast cutoffFreq_sq P
  have hs_sq : (sign * Complex.I * (cutoffFreq P : ℂ)) ^ 2 =
      -((P.shearStiffness : ℂ) / P.rotaryInertia) := by
    calc
      (sign * Complex.I * (cutoffFreq P : ℂ)) ^ 2
        = sign ^ 2 * Complex.I ^ 2 * ((cutoffFreq P : ℂ)) ^ 2 := by ring
      _ = 1 * (-1) * ((P.shearStiffness : ℂ) / P.rotaryInertia) := by
          rw [hsign, Complex.I_sq, hω_sq]
      _ = -((P.shearStiffness : ℂ) / P.rotaryInertia) := by ring
  have hIρ : (P.rotaryInertia : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.rotaryInertia_pos)
  { wL := fun _ ↦ 0, wxL := fun _ ↦ 0, wxxL := fun _ ↦ 0
    ψL := fun _ ↦ C, ψxL := fun _ ↦ 0, ψxxL := fun _ ↦ 0
    wR := fun _ ↦ 0, wxR := fun _ ↦ 0, wxxR := fun _ ↦ 0
    ψR := fun _ ↦ C, ψxR := fun _ ↦ 0, ψxxR := fun _ ↦ 0
    hasDerivAt_wL := fun x _ ↦ hasDerivAt_const x 0
    hasDerivAt_wxL := fun x _ ↦ hasDerivAt_const x 0
    hasDerivAt_ψL := fun x _ ↦ hasDerivAt_const x C
    hasDerivAt_ψxL := fun x _ ↦ hasDerivAt_const x 0
    hasDerivAt_wR := fun x _ ↦ hasDerivAt_const x 0
    hasDerivAt_wxR := fun x _ ↦ hasDerivAt_const x 0
    hasDerivAt_ψR := fun x _ ↦ hasDerivAt_const x C
    hasDerivAt_ψxR := fun x _ ↦ hasDerivAt_const x 0
    ode_wL := fun _ _ ↦ by ring
    ode_ψL := fun _ _ ↦ by
      rw [hs_sq]
      field_simp [hIρ]
      ring
    ode_wR := fun _ _ ↦ by ring
    ode_ψR := fun _ _ ↦ by
      rw [hs_sq]
      field_simp [hIρ]
      ring
    bc_w_zero := rfl, bc_ψx_zero := rfl, bc_w_length := rfl, bc_ψx_length := rfl
    ifc_w := rfl, ifc_ψ := rfl, ifc_ψx := rfl, ifc_force := by ring }

/-- Time-domain pure-shear cutoff mode `w(x, t) = 0`, `ψ(x, t) = C \cos(\omega_c t)`
(`Preprint.tex:493-502`), an explicit non-trivial `ClassicalBeamSolution` with `F₀ = 0` whose
transversal deflection vanishes identically so the point damper dissipates zero energy. -/
noncomputable def ClassicalBeamSolution.pureShearMode (P : TimoshenkoBeamParams) (C : ℝ) :
    ClassicalBeamSolution P (fun _ ↦ 0) :=
  let ω := cutoffFreq P
  have hω_sq : ω ^ 2 = P.shearStiffness / P.rotaryInertia := cutoffFreq_sq P
  have hIρ : P.rotaryInertia ≠ 0 := ne_of_gt P.rotaryInertia_pos
  { wL := fun _ _ ↦ 0, wxL := fun _ _ ↦ 0, wxxL := fun _ _ ↦ 0
    wtL := fun _ _ ↦ 0, wxtL := fun _ _ ↦ 0, wttL := fun _ _ ↦ 0
    ψL := fun _ t ↦ C * Real.cos (ω * t)
    ψxL := fun _ _ ↦ 0
    ψxxL := fun _ _ ↦ 0
    ψtL := fun _ t ↦ -C * ω * Real.sin (ω * t)
    ψxtL := fun _ _ ↦ 0
    ψttL := fun _ t ↦ -C * ω ^ 2 * Real.cos (ω * t)
    wR := fun _ _ ↦ 0, wxR := fun _ _ ↦ 0, wxxR := fun _ _ ↦ 0
    wtR := fun _ _ ↦ 0, wxtR := fun _ _ ↦ 0, wttR := fun _ _ ↦ 0
    ψR := fun _ t ↦ C * Real.cos (ω * t)
    ψxR := fun _ _ ↦ 0
    ψxxR := fun _ _ ↦ 0
    ψtR := fun _ t ↦ -C * ω * Real.sin (ω * t)
    ψxtR := fun _ _ ↦ 0
    ψttR := fun _ t ↦ -C * ω ^ 2 * Real.cos (ω * t)
    hasDerivAt_wL_x := fun x _ _ ↦ hasDerivAt_const x 0
    hasDerivAt_wxL_x := fun x _ _ ↦ hasDerivAt_const x 0
    hasDerivAt_wtL_x := fun x _ _ ↦ hasDerivAt_const x 0
    hasDerivAt_ψL_x := fun x _ t ↦ hasDerivAt_const x (C * Real.cos (ω * t))
    hasDerivAt_ψxL_x := fun x _ _ ↦ hasDerivAt_const x 0
    hasDerivAt_ψtL_x := fun x _ t ↦ hasDerivAt_const x (-C * ω * Real.sin (ω * t))
    hasDerivAt_wL_t := fun _ _ t ↦ hasDerivAt_const t 0
    hasDerivAt_wtL_t := fun _ _ t ↦ hasDerivAt_const t 0
    hasDerivAt_wxL_t := fun _ _ t ↦ hasDerivAt_const t 0
    hasDerivAt_ψL_t := fun _ _ t ↦ by
      have hd : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
      exact (((Real.hasDerivAt_cos (ω * t)).comp t hd).const_mul C).congr_deriv (by ring)
    hasDerivAt_ψtL_t := fun _ _ t ↦ by
      have hd : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
      exact (((Real.hasDerivAt_sin (ω * t)).comp t hd).const_mul (-C * ω)).congr_deriv (by ring)
    hasDerivAt_ψxL_t := fun _ _ t ↦ hasDerivAt_const t 0
    hasDerivAt_wR_x := fun x _ _ ↦ hasDerivAt_const x 0
    hasDerivAt_wxR_x := fun x _ _ ↦ hasDerivAt_const x 0
    hasDerivAt_wtR_x := fun x _ _ ↦ hasDerivAt_const x 0
    hasDerivAt_ψR_x := fun x _ t ↦ hasDerivAt_const x (C * Real.cos (ω * t))
    hasDerivAt_ψxR_x := fun x _ _ ↦ hasDerivAt_const x 0
    hasDerivAt_ψtR_x := fun x _ t ↦ hasDerivAt_const x (-C * ω * Real.sin (ω * t))
    hasDerivAt_wR_t := fun _ _ t ↦ hasDerivAt_const t 0
    hasDerivAt_wtR_t := fun _ _ t ↦ hasDerivAt_const t 0
    hasDerivAt_wxR_t := fun _ _ t ↦ hasDerivAt_const t 0
    hasDerivAt_ψR_t := fun _ _ t ↦ by
      have hd : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
      exact (((Real.hasDerivAt_cos (ω * t)).comp t hd).const_mul C).congr_deriv (by ring)
    hasDerivAt_ψtR_t := fun _ _ t ↦ by
      have hd : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
      exact (((Real.hasDerivAt_sin (ω * t)).comp t hd).const_mul (-C * ω)).congr_deriv (by ring)
    hasDerivAt_ψxR_t := fun _ _ t ↦ hasDerivAt_const t 0
    continuousOn_wxL := continuousOn_const
    continuousOn_wtL := continuousOn_const
    continuousOn_wxtL := continuousOn_const
    continuousOn_wttL := continuousOn_const
    continuousOn_ψL :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).const_mul C).continuousOn
    continuousOn_ψxL := continuousOn_const
    continuousOn_ψtL :=
      ((Real.continuous_sin.comp
        (continuous_const.mul continuous_fst)).const_mul (-C * ω)).continuousOn
    continuousOn_ψxtL := continuousOn_const
    continuousOn_ψttL :=
      ((Real.continuous_cos.comp
        (continuous_const.mul continuous_fst)).const_mul (-C * ω ^ 2)).continuousOn
    continuousOn_wxR := continuousOn_const
    continuousOn_wtR := continuousOn_const
    continuousOn_wxtR := continuousOn_const
    continuousOn_wttR := continuousOn_const
    continuousOn_ψR :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).const_mul C).continuousOn
    continuousOn_ψxR := continuousOn_const
    continuousOn_ψtR :=
      ((Real.continuous_sin.comp
        (continuous_const.mul continuous_fst)).const_mul (-C * ω)).continuousOn
    continuousOn_ψxtR := continuousOn_const
    continuousOn_ψttR :=
      ((Real.continuous_cos.comp
        (continuous_const.mul continuous_fst)).const_mul (-C * ω ^ 2)).continuousOn
    pde_wL := fun _ _ _ ↦ by ring
    pde_ψL := fun _ _ t ↦ by
      rw [hω_sq]
      field_simp [hIρ]
      ring
    pde_wR := fun _ _ _ ↦ by ring
    pde_ψR := fun _ _ t ↦ by
      rw [hω_sq]
      field_simp [hIρ]
      ring
    bc_w_zero := fun _ ↦ rfl, bc_ψx_zero := fun _ ↦ rfl
    bc_w_length := fun _ ↦ rfl, bc_ψx_length := fun _ ↦ rfl
    ifc_w := fun _ ↦ rfl, ifc_ψ := fun _ ↦ rfl, ifc_ψx := fun _ ↦ rfl
    ifc_force := fun _ ↦ by ring }

end PureShearMode

end Papers.arxiv_2607_15802

end
