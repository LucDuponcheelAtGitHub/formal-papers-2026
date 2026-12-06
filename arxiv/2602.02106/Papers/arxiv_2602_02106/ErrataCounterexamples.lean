module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff Murugan, Hendrik J. R. van Zyl, "A
   Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics", arXiv:2602.02106 (v2),
   https://arxiv.org/abs/2602.02106. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_02106.KeldyshAction
public import Papers.arxiv_2602_02106.LoopFluctuations
public import Papers.arxiv_2602_02106.PhaseTransitions
public import Papers.arxiv_2602_02106.SchwingerKeldysh
public import Papers.arxiv_2602_02106.SemiclassicalFlow
public import Papers.arxiv_2602_02106.SquareRootHopping
public import Papers.arxiv_2602_02106.TightBinding

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Formal Counterexamples and Repairs for Discrepancies in `arXiv:2602.02106v2`

Genuine mathematical counterexamples under all standing and local conventions of Murugan and
van Zyl (`arXiv:2602.02106v2`) alongside sharp repairs for the seven statement discrepancies
logged in `README.md#formalization-notes`:

1. Tight-binding Heisenberg ODE sign (`main.tex:103, 106-112` vs `96, 101`):
   `hasDerivAt_conj_lanczosCoeff_heisenbergOp`, `tightBinding_hopping_sign_counterexample`.
2. Fourier / Weyl symbol midpoint shift (`main.tex:344-362, 367`):
   `fourier_midpoint_latticeWeylSymbol_counterexample`,
   `fourier_midpoint_symmetricCos_counterexample`,
   `fourier_midpoint_reversedSign_counterexample`.
3. Final-time delta-kick factor ordering (`main.tex:494-498, 515-535`):
   `reversedFinalKick_matrix_counterexample`, `reversedFinalKick_fock_counterexample`.
4. Phase portrait stability labels & radial sign typo (`main.tex:830-835, 857`):
   `linear_growingManifold_angular_attracting_and_repelling`,
   `linear_growingManifold_radial_sign_mismatch`.
5. Large-deviation real-`χ` tilt & Krylov susceptibility divergence
   (`main.tex:1070-1085, 1294-1299`):
   `realTilt_legendreFenchel_nonreal`, `krylovSusceptibility_linearFixedPoint_diverges`,
   `krylovSusceptibility_crossover_diverges`, `krylovSusceptibility_crossover_nonvacuity_witness`.
6. Appendix A generalized coherent-state product range (`main.tex:1159`):
   `lanczosZOverlap_inclusive_prod_vanishes`, `lanczosZOverlap_inclusive_prod_counterexample`,
   `lanczosZOverlap_zero_degree_mismatch`.
7. Appendix B.1 quadratic MSRJD response pairing (`main.tex:1236-1248`):
   `msrjdQuadratic_literal_pairing_pointwise_counterexample`,
   `msrjdQuadratic_literal_pairing_integral_counterexample`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_02106

open Filter MeasureTheory PaperLib
open scoped ComplexConjugate InnerProductSpace Matrix Topology

/-! ## 1. Tight-Binding Heisenberg Equation Sign (`main.tex:103, 106-112`) -/

/-- Exact tight-binding Schrödinger equation for the conjugate Krylov amplitudes
`φ_n*(t) = ⟨O(t) | O_n⟩ = hsInner (heisenbergOp H O₀ t) (lanczosOp H O₀ n)`:
`∂_t ⟨O(t) | O_n⟩ = -i (b_{n+1} ⟨O(t) | O_{n+1}⟩ + b_n ⟨O(t) | O_{n-1}⟩)`, equivalently
`i ∂_t φ_n*(t) = b_{n+1} φ_{n+1}*(t) + b_n φ_{n-1}*(t)`, repairing the
sign when `O(t) = e^{i H t} O₀ e^{-i H t}` and `φ_n(t) = ⟨O_n | O(t)⟩`. -/
theorem hasDerivAt_conj_lanczosCoeff_heisenbergOp {d : ℕ} [NeZero d]
    {H O₀ : Matrix (Fin d) (Fin d) ℂ} (hH : Hᴴ = H) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ hsInner (heisenbergOp H O₀ s) (lanczosOp H O₀ n))
      (-Complex.I * tightBindingAction (lanczosCoeff H O₀)
        (fun m ↦ hsInner (heisenbergOp H O₀ t) (lanczosOp H O₀ m)) n) t := by
  have hd := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_lanczosCoeff_heisenbergOp hH n t)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        exact (hsInner_conj_symm (lanczosOp H O₀ n) (heisenbergOp H O₀ s)).symm)
  refine hd.congr_deriv ?_
  change starRingEnd ℂ (Complex.I * tightBindingAction (lanczosCoeff H O₀)
    (fun m ↦ hsInner (lanczosOp H O₀ m) (heisenbergOp H O₀ t)) n) = _
  rw [map_mul, Complex.conj_I, tightBindingAction_apply, tightBindingAction_apply, map_add,
    map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    hsInner_conj_symm, hsInner_conj_symm]

/-- Concrete 2×2 Hermitian counterexample (`H = σ_x`, `O₀ = σ_z`) to the literal hopping ODE
(`main.tex:106-112`) for `φ_n(t) = ⟨O_n | O(t)⟩` with `O(t) = e^{i H t} O₀ e^{-i H t}`: at `n = 1`
and `t = 0`, `i ∂_t φ_1(0) = -2 ≠ 2 = b_2 φ_2(0) + b_1 φ_0(0)`. -/
theorem tightBinding_hopping_sign_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
    let O₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]
    Hᴴ = H ∧ O₀ᴴ = O₀ ∧ O₀ ≠ 0 ∧ lanczosCoeff H O₀ 1 = 2 ∧
      Complex.I * deriv (fun s ↦ hsInner (lanczosOp H O₀ 1) (heisenbergOp H O₀ s)) 0 = -2 ∧
      tightBindingAction (lanczosCoeff H O₀)
        (fun m ↦ hsInner (lanczosOp H O₀ m) (heisenbergOp H O₀ 0)) 1 = 2 ∧
      (-2 : ℂ) ≠ 2 := by
  intro H O₀
  have hH : Hᴴ = H := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hO₀ : O₀ᴴ = O₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [O₀]
  have hO₀_ne : O₀ ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp [O₀] at h00
  have hnorm0 : hsNorm O₀ = 1 := by
    have hin : hsInner O₀ O₀ = 1 := by
      simp only [hsInner_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.conjTranspose_apply, O₀, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_one, star_neg, mul_one, mul_zero, add_zero, zero_add]
      norm_num
    rw [hsNorm_def]; dsimp only; rw [hin]; norm_num
  have hop0 : lanczosOp H O₀ 0 = O₀ := by rw [lanczosOp_zero, hnorm0]; simp
  have hop0_ne : lanczosOp H O₀ 0 ≠ 0 := by rw [hop0]; exact hO₀_ne
  have hb1 : lanczosCoeff H O₀ 1 = 2 := by
    rw [lanczosCoeff_succ, lanczosCoeff_zero, Complex.ofReal_zero, zero_smul, sub_zero, hop0]
    have hin : hsInner (liouvillian H O₀) (liouvillian H O₀) = 4 := by
      simp only [hsInner_apply, liouvillian_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, H, O₀, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hsNorm_def]; dsimp only; rw [hin]
    rw [show (4 : ℂ).re = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hφ0 : hsInner (lanczosOp H O₀ 0) (heisenbergOp H O₀ 0) = 1 := by
    rw [heisenbergOp_zero]
    exact (congrArg (hsInner (lanczosOp H O₀ 0)) hop0.symm).trans
      (hsInner_lanczosOp_self hH hO₀ hop0_ne)
  have hφ2 : hsInner (lanczosOp H O₀ 2) (heisenbergOp H O₀ 0) = 0 := by
    rw [heisenbergOp_zero]
    exact (congrArg (hsInner (lanczosOp H O₀ 2)) hop0.symm).trans
      (hsInner_lanczosOp_of_ne hH hO₀ (by decide))
  have hact : tightBindingAction (lanczosCoeff H O₀)
      (fun m ↦ hsInner (lanczosOp H O₀ m) (heisenbergOp H O₀ 0)) 1 = 2 := by
    rw [tightBindingAction_apply, hφ2, hφ0, hb1]; norm_num
  have hderiv : Complex.I *
      deriv (fun s ↦ hsInner (lanczosOp H O₀ 1) (heisenbergOp H O₀ s)) 0 = -2 := by
    rw [(hasDerivAt_lanczosCoeff_heisenbergOp hH 1 0).deriv, hact]
    calc Complex.I * (Complex.I * 2) = Complex.I ^ 2 * 2 := by ring
      _ = -2 := by rw [Complex.I_sq]; ring
  exact ⟨hH, hO₀, hO₀_ne, hb1, hderiv, hact, by norm_num⟩

/-! ## 2. Fourier / Weyl Symbol Midpoint Shift (`main.tex:344-362, 367`) -/

/-- Counterexample to evaluating `latticeWeylSymbol` at the midpoint `(m + k) / 2` in the Fourier
recovery formula (`main.tex:344-362`): for `b n = n`, `B x = x`, and `(m, k) = (1, 0)`, the literal
midpoint integral equals `0`, whereas `tightBindingMatrix b 1 0 = 1`. -/
theorem fourier_midpoint_latticeWeylSymbol_counterexample :
    let b : ℕ → ℝ := Nat.cast
    let B : ℝ → ℝ := id
    let m : Fin 2 := 1
    let k : Fin 2 := 0
    b 0 = 0 ∧ (∀ n : ℕ, 0 ≤ b n) ∧ (∀ n : ℕ, B n = b n) ∧
      (∫ p in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ)) *
          latticeWeylSymbol B (((m : ℝ) + (k : ℝ)) / 2) p / (2 * Real.pi : ℂ)) = 0 ∧
      tightBindingMatrix b m k = 1 ∧ (0 : ℂ) ≠ 1 := by
  intro b B m k
  have hint :
      (∫ p in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ)) *
          latticeWeylSymbol B (((m : ℝ) + (k : ℝ)) / 2) p / (2 * Real.pi : ℂ)) = 0 := by
    have hcongr : ∀ p : ℝ,
        Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ)) *
            latticeWeylSymbol B (((m : ℝ) + (k : ℝ)) / 2) p / (2 * Real.pi : ℂ) =
          Complex.exp (Complex.I * (p : ℂ) * (((2 - 0 : ℤ) : ℂ))) /
            (2 * Real.pi : ℂ) := fun p ↦ by
      simp only [m, k, Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero,
        latticeWeylSymbol_apply, B, id_eq]
      norm_num
      rw [← Complex.exp_add]
      congr 2; ring
    simp_rw [hcongr]
    simpa using fourier_int_eq_ite 2 0
  refine ⟨Nat.cast_zero, fun n ↦ Nat.cast_nonneg n, fun _ ↦ rfl, hint, ?_, zero_ne_one⟩
  dsimp only [m, k, b]
  simp only [tightBindingMatrix_apply, Fin.val_one, Fin.val_zero]
  norm_num

/-- Counterexample to the leading cosine truncation `2 * B((m + k) / 2) * cos p` (`main.tex:367`
evaluated at the midpoint `(m + k) / 2`): at `(m, k) = (1, 0)` with `b n = n`, `B x = x`, the
Fourier integral equals `1 / 2 ≠ 1 = tightBindingMatrix b 1 0`. -/
theorem fourier_midpoint_symmetricCos_counterexample :
    let b : ℕ → ℝ := Nat.cast
    let B : ℝ → ℝ := id
    let m : Fin 2 := 1
    let k : Fin 2 := 0
    (∫ p in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ)) *
        (2 * (B (((m : ℝ) + (k : ℝ)) / 2) : ℂ) * (Real.cos p : ℂ)) / (2 * Real.pi : ℂ)) =
        1 / 2 ∧
      tightBindingMatrix b m k = 1 ∧ (1 / 2 : ℂ) ≠ 1 := by
  intro b B m k
  have hcos : ∀ p : ℝ, 2 * (Real.cos p : ℂ) =
      Complex.exp (Complex.I * (p : ℂ)) + Complex.exp (-Complex.I * (p : ℂ)) := fun p ↦ by
    rw [show Complex.I * (p : ℂ) = ((p : ℝ) : ℂ) * Complex.I by ring,
      show -Complex.I * (p : ℂ) = ((-p : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hcongr : ∀ p : ℝ,
      Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ)) *
          (2 * (B (((m : ℝ) + (k : ℝ)) / 2) : ℂ) * (Real.cos p : ℂ)) / (2 * Real.pi : ℂ) =
        (1 / 2 : ℂ) * (Complex.exp (Complex.I * (p : ℂ) * (((2 - 0 : ℤ) : ℂ))) /
            (2 * Real.pi : ℂ)) +
          (1 / 2 : ℂ) * (Complex.exp (Complex.I * (p : ℂ) * (((0 - 0 : ℤ) : ℂ))) /
            (2 * Real.pi : ℂ)) := fun p ↦ by
    have hm : (((m : ℤ) - (k : ℤ)) : ℂ) = 1 := by simp [m, k]
    have hBval : (B (((m : ℝ) + (k : ℝ)) / 2) : ℂ) = (1 / 2 : ℂ) := by
      simp only [m, k, Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, B, id_eq]
      norm_num
    rw [hm, hBval, mul_one]
    have h1 : Complex.exp (Complex.I * (p : ℂ)) * Complex.exp (Complex.I * (p : ℂ)) =
        Complex.exp (Complex.I * (p : ℂ) * (((2 - 0 : ℤ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (Complex.I * (p : ℂ)) * Complex.exp (-Complex.I * (p : ℂ)) =
        Complex.exp (Complex.I * (p : ℂ) * (((0 - 0 : ℤ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (Complex.I * (p : ℂ)) * (2 * (1 / 2 : ℂ) * (Real.cos p : ℂ)) /
          (2 * Real.pi : ℂ)
        = Complex.exp (Complex.I * (p : ℂ)) * ((1 / 2 : ℂ) * (2 * (Real.cos p : ℂ))) /
          (2 * Real.pi : ℂ) := by ring
      _ = Complex.exp (Complex.I * (p : ℂ)) *
            ((1 / 2 : ℂ) * (Complex.exp (Complex.I * (p : ℂ)) +
              Complex.exp (-Complex.I * (p : ℂ)))) / (2 * Real.pi : ℂ) := by rw [hcos p]
      _ = (1 / 2 : ℂ) * ((Complex.exp (Complex.I * (p : ℂ)) *
              Complex.exp (Complex.I * (p : ℂ))) / (2 * Real.pi : ℂ)) +
            (1 / 2 : ℂ) * ((Complex.exp (Complex.I * (p : ℂ)) *
              Complex.exp (-Complex.I * (p : ℂ))) / (2 * Real.pi : ℂ)) := by ring
      _ = _ := by rw [h1, h2]
  have hc1 : Continuous (fun p : ℝ ↦ (1 / 2 : ℂ) *
      (Complex.exp (Complex.I * (p : ℂ) * (((2 - 0 : ℤ) : ℂ))) / (2 * Real.pi : ℂ))) :=
    continuous_const.mul ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).div_const _)
  have hc2 : Continuous (fun p : ℝ ↦ (1 / 2 : ℂ) *
      (Complex.exp (Complex.I * (p : ℂ) * (((0 - 0 : ℤ) : ℂ))) / (2 * Real.pi : ℂ))) :=
    continuous_const.mul ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).div_const _)
  simp_rw [hcongr]
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    fourier_int_eq_ite 2 0, fourier_int_eq_ite 0 0]
  refine ⟨by norm_num, ?_, by norm_num⟩
  dsimp only [m, k, b]
  simp only [tightBindingMatrix_apply, Fin.val_one, Fin.val_zero]
  norm_num

/-- Even reversing the Fourier phase sign to `exp(-i p (m - k))` fails for the midpoint
`(m + k) / 2` at `(m, k) = (0, 1)`. -/
theorem fourier_midpoint_reversedSign_counterexample :
    let b : ℕ → ℝ := Nat.cast
    let B : ℝ → ℝ := id
    let m : Fin 2 := 0
    let k : Fin 2 := 1
    (∫ p in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ)) *
        latticeWeylSymbol B (((m : ℝ) + (k : ℝ)) / 2) p / (2 * Real.pi : ℂ)) = 0 ∧
      tightBindingMatrix b m k = 1 ∧ (0 : ℂ) ≠ 1 := by
  intro b B m k
  have hcongr : ∀ p : ℝ,
      Complex.exp (-Complex.I * (p : ℂ) * (((m : ℤ) - (k : ℤ)) : ℂ)) *
          latticeWeylSymbol B (((m : ℝ) + (k : ℝ)) / 2) p / (2 * Real.pi : ℂ) =
        Complex.exp (Complex.I * (p : ℂ) * (((2 - 0 : ℤ) : ℂ))) / (2 * Real.pi : ℂ) :=
    fun p ↦ by
      simp only [m, k, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        latticeWeylSymbol_apply, B, id_eq]
      norm_num
      rw [← Complex.exp_add]
      congr 2; ring
  simp_rw [hcongr, fourier_int_eq_ite 2 0]
  refine ⟨rfl, ?_, zero_ne_one⟩
  dsimp only [m, k, b]
  simp only [tightBindingMatrix_apply, Fin.val_zero, Fin.val_one]
  norm_num

/-! ## 3. Final-Time Delta-Kick Factor Ordering (`main.tex:494-498, 515-535`) -/

section FinalTimeKickOrder

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma hasDerivAt_exp_c_smul' {d : ℕ} (c : ℂ) (H : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((c * u) • H))
      ((c • H) * NormedSpace.exp ((c * t) • H)) t := by
  rw [show (fun u : ℝ ↦ NormedSpace.exp ((c * (u : ℂ)) • H)) =
    fun u : ℝ ↦ NormedSpace.exp (u • (c • H)) from funext fun u ↦ by
      rw [← Complex.coe_smul, smul_smul, mul_comm (u : ℂ) c]]
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (c • H) t
  rwa [← Complex.coe_smul, smul_smul, mul_comm (t : ℂ) c] at h

private lemma exp_c_smul_pauliX_linfty (r : ℝ) :
    NormedSpace.exp ((-Complex.I * (r : ℂ)) •
        (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((Real.cos r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin r : ℂ)) • Matrix.of ![![0, 1], ![1, 0]] := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
    ((Real.cos s : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * (Real.sin s : ℂ)) • X
  let E : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ NormedSpace.exp ((Complex.I * (s : ℂ)) • X)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F
      (((-Real.sin s : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.cos s : ℂ)) • X) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ ((Real.cos u : ℝ) : ℂ)) ((-Real.sin s : ℝ) : ℂ) s := by
      simpa using (Real.hasDerivAt_cos s).ofReal_comp
    have h2 : HasDerivAt (fun u : ℝ ↦ Complex.I * ((Real.sin u : ℝ) : ℂ))
        (Complex.I * ((Real.cos s : ℝ) : ℂ)) s := by
      simpa using ((Real.hasDerivAt_sin s).ofReal_comp).const_mul Complex.I
    exact (h1.smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).sub (h2.smul_const X)
  have hE_deriv : ∀ s : ℝ, HasDerivAt E ((Complex.I • X) * E s) s :=
    fun s ↦ hasDerivAt_exp_c_smul' Complex.I X s
  have hprod_const : ∀ s : ℝ, F s * E s = F 0 * E 0 := fun s ↦ by
    refine is_const_of_deriv_eq_zero (fun u ↦ ((hF_deriv u).mul (hE_deriv u)).differentiableAt)
      (fun u ↦ ?_) s 0
    rw [((hF_deriv u).mul (hE_deriv u)).deriv]
    have hl : (((-Real.sin u : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.cos u : ℂ)) • X) * E u + F u * ((Complex.I • X) * E u) =
      ((((-Real.sin u : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.cos u : ℂ)) • X) + F u * (Complex.I • X)) * E u := by
      rw [add_mul, Matrix.mul_assoc]
    have hcoeff : (((-Real.sin u : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.cos u : ℂ)) • X) + F u * (Complex.I • X) = 0 := by
      dsimp [F]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, Matrix.mul_apply, Complex.real_smul] <;>
        ring_nf <;>
        rw [Complex.I_sq] <;>
        ring
    rw [hl, hcoeff, Matrix.zero_mul]
  have hFE : F r * E r = 1 := by
    rw [hprod_const r]; simp [F, E]
  have heq : (-Complex.I * (r : ℂ)) • X = -((Complex.I * (r : ℂ)) • X) := by
    rw [← neg_smul, neg_mul]
  have hcomm : Commute ((Complex.I * (r : ℂ)) • X) (-((Complex.I * (r : ℂ)) • X)) :=
    (Commute.refl _).neg_right
  have hexp_inv : NormedSpace.exp ((Complex.I * (r : ℂ)) • X) *
      NormedSpace.exp (-((Complex.I * (r : ℂ)) • X)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute hcomm, add_neg_cancel, NormedSpace.exp_zero]
  calc NormedSpace.exp ((-Complex.I * (r : ℂ)) • X)
      = 1 * NormedSpace.exp (-((Complex.I * (r : ℂ)) • X)) := by rw [heq, Matrix.one_mul]
    _ = (F r * E r) * NormedSpace.exp (-((Complex.I * (r : ℂ)) • X)) := by rw [hFE]
    _ = F r * (E r * NormedSpace.exp (-((Complex.I * (r : ℂ)) • X))) := Matrix.mul_assoc _ _ _
    _ = F r := by
      change F r * (NormedSpace.exp ((Complex.I * (r : ℂ)) • X) *
        NormedSpace.exp (-((Complex.I * (r : ℂ)) • X))) = F r
      rw [hexp_inv, Matrix.mul_one]

end FinalTimeKickOrder

private lemma exp_c_smul_pauliX (r : ℝ) :
    NormedSpace.exp ((-Complex.I * (r : ℂ)) •
        (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((Real.cos r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin r : ℂ)) • Matrix.of ![![0, 1], ![1, 0]] := by
  convert exp_c_smul_pauliX_linfty r
  exact (Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℂ).symm

/-- Finite-dimensional counterexample (`d = 2`, `H = σ_x`, `N = diag(0, 1)`, `ρ₀ = diag(1, 0)`,
`t = π / 2`, `χ = π`) to the reversed factor ordering `e^{-i t H} e^{±i (χ / 2) N}`
(`main.tex:494-498, 515-535`): reversed ordering yields `1`, whereas time-ordered evolution
yields `-1`. -/
theorem reversedFinalKick_matrix_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
    let N : Matrix (Fin 2) (Fin 2) ℂ := krylovPosMatrix 2
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let t : ℝ := Real.pi / 2
    let χ : ℝ := Real.pi
    Hᴴ = H ∧ Nᴴ = N ∧ ρ₀ᴴ = ρ₀ ∧ Matrix.trace ρ₀ = 1 ∧
      skGenFun
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *
          NormedSpace.exp ((Complex.I * ((χ : ℂ) / 2)) • N))
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *
          NormedSpace.exp ((-Complex.I * ((χ : ℂ) / 2)) • N)) ρ₀ = 1 ∧
      skGenFun
        (NormedSpace.exp ((Complex.I * ((χ : ℂ) / 2)) • N) *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))
        (NormedSpace.exp ((-Complex.I * ((χ : ℂ) / 2)) • N) *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) ρ₀ = -1 ∧
      (1 : ℂ) ≠ -1 := by
  intro H N ρ₀ t χ
  have hH : Hᴴ = H := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hN : Nᴴ = N := krylovPosMatrix_isHermitian 2
  have hρ₀ : ρ₀ᴴ = ρ₀ := by
    rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; fin_cases i <;> simp
  have htr : Matrix.trace ρ₀ = 1 := by simp [ρ₀]
  have hexpN : NormedSpace.exp ((Complex.I * (χ : ℂ)) • N) = Matrix.diagonal ![1, -1] := by
    have hdiag : (Complex.I * (χ : ℂ)) • N =
        Matrix.diagonal (fun n : Fin 2 ↦ Complex.I * (χ : ℂ) * (n : ℂ)) := by
      dsimp only [N]; rw [krylovPosMatrix_def]
      ext i j; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hdiag, Matrix.exp_diagonal]
    congr 1; ext n; rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    fin_cases n
    · simp
    · simp [χ, mul_comm Complex.I, Complex.exp_pi_mul_I]
  have hexpH_neg : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) = -Complex.I • H := by
    rw [exp_c_smul_pauliX t]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [t, H, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hexpH_pos : NormedSpace.exp ((Complex.I * (t : ℂ)) • H) = Complex.I • H := by
    have h := congrArg Matrix.conjTranspose hexpH_neg
    rw [← Matrix.exp_conjTranspose,
      show ((-Complex.I * (t : ℂ)) • H)ᴴ = (Complex.I * (t : ℂ)) • H by
        simp [Matrix.conjTranspose_smul, hH],
      Matrix.conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg, hH] at h
    exact h
  have hrev : skGenFun
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *
        NormedSpace.exp ((Complex.I * ((χ : ℂ) / 2)) • N))
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *
        NormedSpace.exp ((-Complex.I * ((χ : ℂ) / 2)) • N)) ρ₀ = 1 := by
    rw [skGenFun_reversedFinalKick_eq_timeZero hH hN ρ₀ t χ, hexpN]
    simp [ρ₀, Matrix.diagonal_mul_diagonal]
  have hord : skGenFun
      (NormedSpace.exp ((Complex.I * ((χ : ℂ) / 2)) • N) *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))
      (NormedSpace.exp ((-Complex.I * ((χ : ℂ) / 2)) • N) *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) ρ₀ = -1 := by
    rw [skGenFun_finalTimeKick hH hN ρ₀ t χ, hexpH_pos, hexpN, hexpH_neg]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, H, ρ₀, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Complex.I_sq]
  exact ⟨hH, hN, hρ₀, htr, hrev, hord, by norm_num⟩

/-- Fock-space counterexample (`g = 1`, `t = 1`, `χ = π`) to the naive right-ordered phase factor
at `main.tex:546-568`: `naiveInitialPhaseOverlap_eq_one` yields `1`, whereas `sqrtSKGenFun 1 1 π`
equals `exp (-2) ≠ 1`. -/
theorem reversedFinalKick_fock_counterexample :
    ⟪SymmetricFock.weylOp (-Complex.I * ((1 * 1 : ℝ) : ℂ))
        (numberPhaseOp (-Real.pi / 2) SymmetricFock.vacuum),
      SymmetricFock.weylOp (-Complex.I * ((1 * 1 : ℝ) : ℂ))
        (numberPhaseOp (Real.pi / 2) SymmetricFock.vacuum)⟫_ℂ = 1 ∧
      sqrtSKGenFun 1 1 Real.pi = Complex.exp (-2) ∧
      (1 : ℂ) ≠ Complex.exp (-2) := by
  refine ⟨naiveInitialPhaseOverlap_eq_one 1 1 Real.pi, ?_, ?_⟩
  · rw [sqrtSKGenFun_eq_exp, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    congr 1; norm_num
  · intro heq
    have hre : (1 : ℝ) = Real.exp (-2) := by
      have h := congrArg Complex.re heq
      rwa [Complex.one_re, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, Complex.exp_ofReal_re] at h
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)).ne hre.symm

/-! ## 4. Phase Portrait Stability & Radial Sign (`main.tex:830-835, 857`) -/

/-- Stability direction on the linear fixed point `b(n) = α * n` (`α > 0`): `p = -π / 2` is
angularly attracting (`p' < 0` on `(-π / 2, π / 2)` and `p' > 0` on `(-3π / 2, -π / 2)`),
while `p = +π / 2` is angularly repelling (`p' > 0` on `(π / 2, 3π / 2)`), repairing the
swapped "unstable"/"stable" wording in the Fig. 2 caption (`main.tex:830-835`). -/
theorem linear_growingManifold_angular_attracting_and_repelling {α : ℝ} (hα : 0 < α) :
    (∀ p₀ : ℝ, Tendsto (linearAngularSol α p₀) atTop (𝓝 (-Real.pi / 2))) ∧
    (∀ p₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      linearAngularSol α p₀ 0 = p₀ ∧
      Tendsto (linearAngularSol α p₀) atTop (𝓝 (-Real.pi / 2))) ∧
    (∀ p ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), -2 * α * Real.cos p < 0) ∧
    (∀ p ∈ Set.Ioo (-(3 * Real.pi / 2)) (-(Real.pi / 2)), 0 < -2 * α * Real.cos p) ∧
    (∀ p ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2), 0 < -2 * α * Real.cos p) ∧
    -Real.pi / 2 ≠ Real.pi / 2 := by
  refine ⟨fun p₀ ↦ linearAngularSol_tendsto hα p₀, fun p₀ hp₀ ↦
      ⟨linearAngularSol_zero (by linarith [Real.pi_pos, hp₀.1]) hp₀.2,
       linearAngularSol_tendsto hα p₀⟩,
    fun p hp ↦ (linear_phase_portrait_angular_sign hα p).1 hp,
    fun p hp ↦ (linear_phase_portrait_angular_sign hα p).2.2 hp,
    fun p hp ↦ (linear_phase_portrait_angular_sign hα p).2.1 hp, ?_⟩
  linarith [Real.pi_pos]

/-- Refutation of the radial sign typo `2 * b(n) ≃ -2 * α * n` (`main.tex:857`) along
`p = -π / 2` when `b(n) = α * n` with `α ≠ 0` and `n ≠ 0` (witnessed at `α = 1`, `n = 1`). -/
theorem linear_growingManifold_radial_sign_mismatch :
    (∀ {α n : ℝ}, α ≠ 0 → n ≠ 0 → 2 * (α * n) ≠ -(2 * α * n)) ∧
      (∀ {α n₀ : ℝ}, 0 < α → 0 < n₀ →
        IsSemiclassicalTrajectory (fun x ↦ α * x) (fun _ ↦ α)
          (fun t ↦ n₀ * Real.exp (2 * α * t)) (fun _ ↦ -Real.pi / 2)) ∧
      (2 * ((1 : ℝ) * 1) = (2 : ℝ) ∧ -(2 * (1 : ℝ) * 1) = (-2 : ℝ) ∧ (2 : ℝ) ≠ -2) := by
  refine ⟨fun {α n} hα hn heq ↦ ?_, fun _ _ ↦ linear_growing_manifold_trajectory _ _,
    by norm_num⟩
  have hmul : 4 * α * n = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h | h
  · exact hα (by linarith)
  · exact hn h

/-! ## 5. Large-Deviation Real-`χ` Tilt & Susceptibility Blowup (`main.tex:1070-1085, 1294-1299`)
-/

/-- Counterexample to the literal real-`χ` tilt `i χ v - Ψ(χ)` in Footnote 4
(`main.tex:1070`) taking real values: for `Ψ(χ) = e^{i χ} - 1` at `χ = π / 2, v = 1`, the
imaginary part is `π / 2 - 1 ≠ 0`, and for any real-valued `Ψ₀ : ℝ → ℝ` with `χ ≠ 0, v ≠ 0`,
`Im(i χ v - Ψ₀(χ)) = χ v ≠ 0`, requiring the Wick-rotated tilt `θ = i χ ∈ ℝ`. -/
theorem realTilt_legendreFenchel_nonreal :
    ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 1 -
        (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) - 1)).im = Real.pi / 2 - 1 ∧
      Real.pi / 2 - 1 ≠ 0) ∧
    (∀ (Ψ₀ : ℝ → ℝ) {χ v : ℝ}, χ ≠ 0 → v ≠ 0 →
      (Complex.I * (χ : ℂ) * (v : ℂ) - (Ψ₀ χ : ℂ)).im = χ * v ∧ χ * v ≠ 0) := by
  refine ⟨⟨?_, ?_⟩, fun Ψ₀ {χ v} hχ hv ↦ ⟨?_, mul_ne_zero hχ hv⟩⟩
  · have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hexp, Complex.sub_im, Complex.sub_im, Complex.one_im, Complex.I_im, sub_zero,
      mul_one, mul_comm Complex.I, Complex.mul_im]
    simp
  · linarith [Real.pi_gt_three]
  · simp [Complex.mul_im]

private lemma tendsto_inv_mul_exp_sub_one_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp (a * t) - 1)) atTop atTop := by
  have hge : ∀ᶠ t : ℝ in atTop, a + a ^ 2 / 2 * t ≤ t⁻¹ * (Real.exp (a * t) - 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg ha.le ht.le) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have hlin : a * t + a ^ 2 * t ^ 2 / 2 ≤ Real.exp (a * t) - 1 := by
      linarith [show (a * t) ^ 2 / 2 = a ^ 2 * t ^ 2 / 2 by ring]
    calc a + a ^ 2 / 2 * t = t⁻¹ * (a * t + a ^ 2 * t ^ 2 / 2) := by
          have := ht.ne'; field_simp
      _ ≤ t⁻¹ * (Real.exp (a * t) - 1) := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr ht.le)
  exact tendsto_atTop_mono' atTop hge
    (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop (by positivity)))

private lemma not_hasKrylovSusceptibility_of_tendsto_atTop {f : ℝ → ℝ}
    (hf : Tendsto (fun t : ℝ ↦ t⁻¹ * f t) atTop atTop) :
    ¬ ∃ χ_K : ℝ, HasKrylovSusceptibility f χ_K := by
  rintro ⟨χ_K, hχ⟩
  rw [hasKrylovSusceptibility_iff] at hχ
  exact not_tendsto_atTop_of_tendsto_nhds hχ hf

/-- Exponential blowup of `t⁻¹ * Var[n(t)]` at the linear chaotic fixed point `b(n) = α * n`
(`α > 0`, `n₀ ≠ 0`, `d₀ > 0`), showing that the literal limit `χ_K = lim_{t → ∞} t⁻¹ Var[n(t)]`
(`main.tex:1076-1085`) does not exist in `ℝ` (contrast with fixed-time `t = tStar` and rescaled
bounds in `LoopFluctuations.lean`). -/
theorem krylovSusceptibility_linearFixedPoint_diverges {α n₀ d₀ d₁ : ℝ} (hα : 0 < α)
    (hn₀ : n₀ ≠ 0) (hd₀ : 0 < d₀) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * loopPositionVariance
      (growingManifoldPropagator (fun x ↦ α * x) (fun u ↦ n₀ * Real.exp (2 * α * u)))
      (fun _ ↦ Matrix.diagonal ![d₀, d₁]) t) atTop atTop ∧
      ¬ ∃ χ_K : ℝ, HasKrylovSusceptibility (loopPositionVariance
        (growingManifoldPropagator (fun x ↦ α * x) (fun u ↦ n₀ * Real.exp (2 * α * u)))
        (fun _ ↦ Matrix.diagonal ![d₀, d₁])) χ_K := by
  have heq : (fun t : ℝ ↦ t⁻¹ * loopPositionVariance
      (growingManifoldPropagator (fun x ↦ α * x) (fun u ↦ n₀ * Real.exp (2 * α * u)))
      (fun _ ↦ Matrix.diagonal ![d₀, d₁]) t) =
      fun t : ℝ ↦ (d₀ / (4 * α)) * (t⁻¹ * (Real.exp (4 * α * t) - 1)) := by
    ext t; rw [loopPositionVariance_linear_fixedPoint hα.ne' hn₀ t]; ring
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * loopPositionVariance
      (growingManifoldPropagator (fun x ↦ α * x) (fun u ↦ n₀ * Real.exp (2 * α * u)))
      (fun _ ↦ Matrix.diagonal ![d₀, d₁]) t) atTop atTop := by
    rw [heq]
    exact (tendsto_inv_mul_exp_sub_one_atTop (by positivity : 0 < 4 * α)).const_mul_atTop
      (by positivity)
  exact ⟨hlim, not_hasKrylovSusceptibility_of_tendsto_atTop hlim⟩

/-- Post-crossover exponential divergence of `t⁻¹ * Var[n(t)]` (`main.tex:1084, 1294-1299`): for
any crossover `(b, nStar, D)` satisfying the weak-then-chaotic hypotheses of
`loopPositionVariance_postCrossover_ge` with `0 < α`, `0 < tStar`, `0 < dMin`, the literal
unrescaled limit `lim_{t → ∞} t⁻¹ Var[n(t)]` diverges to `+∞`. -/
theorem krylovSusceptibility_crossover_diverges {b b' nStar : ℝ → ℝ}
    {D : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {tStar α dMin : ℝ}
    (hb : ∀ x : ℝ, HasDerivAt b (b' x) x) (hn : ∀ u : ℝ, HasDerivAt nStar (2 * b (nStar u)) u)
    (htStar : 0 < tStar) (hb0 : 0 < b (nStar 0))
    (hb'_weak : ∀ u ∈ Set.Icc 0 tStar, 0 ≤ b' (nStar u)) (hα : 0 < α)
    (hb'_chaotic : ∀ u : ℝ, tStar ≤ u → α ≤ b' (nStar u))
    (hD : Continuous D) (hdMin : 0 < dMin)
    (hD_weak : ∀ s ∈ Set.Icc 0 tStar, dMin ≤ D s 0 0)
    (hD_post : ∀ s : ℝ, tStar ≤ s → 0 ≤ D s 0 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * loopPositionVariance (growingManifoldPropagator b nStar) D t)
      atTop atTop ∧
      ¬ ∃ χ_K : ℝ, HasKrylovSusceptibility (loopPositionVariance
        (growingManifoldPropagator b nStar) D) χ_K := by
  have hge : ∀ᶠ t : ℝ in atTop,
      (dMin * tStar * Real.exp (-4 * α * tStar)) * (t⁻¹ * (Real.exp (4 * α * t) - 1)) ≤
        t⁻¹ * loopPositionVariance (growingManifoldPropagator b nStar) D t := by
    filter_upwards [eventually_ge_atTop (max tStar 1)] with t ht
    have ht1 : tStar ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht)
    have hpost := loopPositionVariance_postCrossover_ge hb hn htStar.le ht1 hb0 hb'_weak hα.le
      (fun u hu ↦ hb'_chaotic u hu.1) hD.continuousOn hdMin.le hD_weak
      (fun s hs ↦ hD_post s hs.1)
    have hexp_eq : Real.exp (4 * α * (t - tStar)) =
        Real.exp (-4 * α * tStar) * Real.exp (4 * α * t) := by
      rw [← Real.exp_add]; ring_nf
    have hsub : Real.exp (4 * α * t) - 1 ≤ Real.exp (4 * α * t) := by linarith
    have hlow : (dMin * tStar * Real.exp (-4 * α * tStar)) * (Real.exp (4 * α * t) - 1) ≤
        loopPositionVariance (growingManifoldPropagator b nStar) D t := by
      calc (dMin * tStar * Real.exp (-4 * α * tStar)) * (Real.exp (4 * α * t) - 1)
          ≤ (dMin * tStar * Real.exp (-4 * α * tStar)) * Real.exp (4 * α * t) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = dMin * tStar * Real.exp (4 * α * (t - tStar)) := by rw [hexp_eq]; ring
        _ ≤ loopPositionVariance (growingManifoldPropagator b nStar) D t := hpost
    calc (dMin * tStar * Real.exp (-4 * α * tStar)) * (t⁻¹ * (Real.exp (4 * α * t) - 1))
        = t⁻¹ * ((dMin * tStar * Real.exp (-4 * α * tStar)) * (Real.exp (4 * α * t) - 1)) := by
          ring
      _ ≤ t⁻¹ * loopPositionVariance (growingManifoldPropagator b nStar) D t :=
          mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr ht_pos.le)
  have hlim : Tendsto (fun t : ℝ ↦
      t⁻¹ * loopPositionVariance (growingManifoldPropagator b nStar) D t) atTop atTop :=
    tendsto_atTop_mono' atTop hge
      ((tendsto_inv_mul_exp_sub_one_atTop (by positivity : 0 < 4 * α)).const_mul_atTop
        (by positivity))
  exact ⟨hlim, not_hasKrylovSusceptibility_of_tendsto_atTop hlim⟩

/-- Unconditional joint non-vacuity witness (`b(x) = √(x² + 4)`, `n_*(u) = 2 sinh(2 u)`, `D = 1`,
`t_* = 1`, `α = tanh 2`, `M = 2`, `dMin = dMax = 1`) showing that all standing hypotheses of
`loopPositionVariance_crossover_bounds`, `loopPositionVariance_postCrossover_ge`,
`rescaled_loopPositionVariance_ge`, and `krylovSusceptibility_crossover_diverges` are jointly
inhabited (`main.tex:1076-1085, 1294-1299`). -/
theorem krylovSusceptibility_crossover_nonvacuity_witness :
    let b : ℝ → ℝ := fun x ↦ Real.sqrt (x ^ 2 + 4)
    let nStar : ℝ → ℝ := fun u ↦ 2 * Real.sinh (2 * u)
    let D : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let tStar : ℝ := 1
    let α : ℝ := Real.tanh 2
    (1 ≤ loopPositionVariance (growingManifoldPropagator b nStar) D tStar ∧
      loopPositionVariance (growingManifoldPropagator b nStar) D tStar ≤ Real.exp 4) ∧
    (∀ t : ℝ, tStar ≤ t →
      Real.exp (4 * α * (t - tStar)) ≤
        loopPositionVariance (growingManifoldPropagator b nStar) D t ∧
      1 ≤ Real.exp (-4 * α * (t - tStar)) *
        loopPositionVariance (growingManifoldPropagator b nStar) D t) ∧
    (Tendsto (fun t : ℝ ↦ t⁻¹ * loopPositionVariance (growingManifoldPropagator b nStar) D t)
      atTop atTop ∧
      ¬ ∃ χ_K : ℝ, HasKrylovSusceptibility (loopPositionVariance
        (growingManifoldPropagator b nStar) D) χ_K) := by
  intro b nStar D tStar α
  let b' : ℝ → ℝ := fun x ↦ x / Real.sqrt (x ^ 2 + 4)
  have hb_pos : ∀ x : ℝ, 0 < x ^ 2 + 4 := fun x ↦ by positivity
  have hb : ∀ x : ℝ, HasDerivAt b (b' x) x := fun x ↦ by
    have hq : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 4) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const 4)
    refine (hq.sqrt (hb_pos x).ne').congr_deriv ?_
    dsimp [b']
    have hsqrt_ne : Real.sqrt (x ^ 2 + 4) ≠ 0 := (Real.sqrt_pos.mpr (hb_pos x)).ne'
    field_simp
  have hbn_eq : ∀ u : ℝ, b (nStar u) = 2 * Real.cosh (2 * u) := fun u ↦ by
    dsimp [b, nStar]
    have hsq : (2 * Real.sinh (2 * u)) ^ 2 + 4 = (2 * Real.cosh (2 * u)) ^ 2 := by
      have hid := Real.cosh_sq_sub_sinh_sq (2 * u)
      linarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hn : ∀ u : ℝ, HasDerivAt nStar (2 * b (nStar u)) u := fun u ↦ by
    have hu : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    have hsinh : HasDerivAt (fun r : ℝ ↦ (Real.exp (2 * r) - Real.exp (-(2 * r))) / 2)
        ((Real.exp (2 * u) * 2 - Real.exp (-(2 * u)) * (-2)) / 2) u :=
      ((hu.exp).sub (hu.neg.exp)).div_const 2
    have hfun : (fun r : ℝ ↦ 2 * ((Real.exp (2 * r) - Real.exp (-(2 * r))) / 2)) = nStar := by
      ext r; simp only [nStar, Real.sinh_eq]
    have hs : HasDerivAt nStar
        (2 * ((Real.exp (2 * u) * 2 - Real.exp (-(2 * u)) * (-2)) / 2)) u := by
      rw [← hfun]; exact hsinh.const_mul 2
    refine hs.congr_deriv ?_
    rw [hbn_eq u, Real.cosh_eq]; ring
  have hb0 : 0 < b (nStar 0) := by
    rw [hbn_eq 0, mul_zero, Real.cosh_zero]; norm_num
  have hb'_weak : ∀ u ∈ Set.Icc (0 : ℝ) tStar, 0 ≤ b' (nStar u) := fun u hu ↦ by
    have h2u : -(2 * u) ≤ 2 * u := by linarith [hu.1]
    have hsinh : 0 ≤ Real.sinh (2 * u) := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr h2u]
    dsimp [b', nStar]
    exact div_nonneg (mul_nonneg zero_le_two hsinh) (Real.sqrt_nonneg _)
  have hb'_eq : ∀ u : ℝ, b' (nStar u) = Real.tanh (2 * u) := fun u ↦ by
    have hb_eq : Real.sqrt (nStar u ^ 2 + 4) = b (nStar u) := rfl
    dsimp [b']
    rw [hb_eq, hbn_eq u]
    dsimp [nStar]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hα : 0 < α := by
    dsimp [α]
    rw [Real.tanh_eq_sinh_div_cosh]
    have hsinh2 : 0 < Real.sinh 2 := by
      rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < 2)]
    exact div_pos hsinh2 (Real.cosh_pos 2)
  have hb'_chaotic : ∀ u : ℝ, tStar ≤ u → α ≤ b' (nStar u) := fun u hu ↦ by
    rw [hb'_eq u]
    dsimp [α]
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_le_div_iff₀ (Real.cosh_pos 2) (Real.cosh_pos (2 * u))]
    have hdiff : -(2 * u - 2) ≤ 2 * u - 2 := by dsimp [tStar] at hu; linarith
    have hsub : 0 ≤ Real.sinh (2 * u - 2) := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr hdiff]
    rw [Real.sinh_sub] at hsub
    linarith
  have hstretch : b (nStar tStar) / b (nStar 0) ≤ Real.exp 2 := by
    rw [hbn_eq tStar, hbn_eq 0]
    dsimp [tStar]
    simp only [mul_one, mul_zero, Real.cosh_zero]
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_eq]
    have hexp_le : Real.exp (-2 : ℝ) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hD_cont : Continuous D := continuous_const
  have hD_bounds : ∀ s ∈ Set.Icc (0 : ℝ) tStar, (1 : ℝ) ≤ D s 0 0 ∧ D s 0 0 ≤ 1 :=
    fun _ _ ↦ by simp [D]
  have hcross := loopPositionVariance_crossover_bounds hb hn zero_le_one hb0 hb'_weak hstretch
    hD_cont.continuousOn zero_le_one hD_bounds
  have hdiv := krylovSusceptibility_crossover_diverges hb hn one_pos hb0 hb'_weak hα hb'_chaotic
    hD_cont one_pos (fun s hs ↦ (hD_bounds s hs).1) (fun s _ ↦ by simp [D])
  refine ⟨?_, fun t ht ↦ ?_, hdiv⟩
  · simpa [one_mul, show (2 : ℝ) * 2 = 4 by norm_num] using hcross
  · have hpost := loopPositionVariance_postCrossover_ge hb hn zero_le_one ht hb0 hb'_weak hα.le
      (fun u hu ↦ hb'_chaotic u hu.1) hD_cont.continuousOn zero_le_one
      (fun s hs ↦ (hD_bounds s hs).1) (fun s _ ↦ by simp [D])
    have hres := rescaled_loopPositionVariance_ge hb hn zero_le_one ht hb0 hb'_weak hα.le
      (fun u hu ↦ hb'_chaotic u hu.1) hD_cont.continuousOn zero_le_one
      (fun s hs ↦ (hD_bounds s hs).1) (fun s _ ↦ by simp [D])
    exact ⟨by simpa [one_mul] using hpost, by simpa [one_mul] using hres⟩

/-! ## 6. Appendix A Generalized Coherent-State Product Range (`main.tex:1159`) -/

/-- Under the paper's standing convention `b 0 = 0`, including `m = 0` in `∏_{m=0}^n b_m^2`
(`main.tex:1159`) causes every term of the series to vanish identically. -/
theorem lanczosZOverlap_inclusive_prod_vanishes {b : ℕ → ℝ} (hb0 : b 0 = 0) (w z : ℂ) :
    (∑' n : ℕ, (w * z) ^ n / ((n.factorial : ℂ) ^ 2) *
      ((∏ m ∈ Finset.range (n + 1), (b m) ^ 2 : ℝ) : ℂ)) = 0 := by
  have hterm : ∀ n : ℕ,
      (w * z) ^ n / ((n.factorial : ℂ) ^ 2) *
        ((∏ m ∈ Finset.range (n + 1), (b m) ^ 2 : ℝ) : ℂ) = 0 := fun n ↦ by
    have hprod : ∏ m ∈ Finset.range (n + 1), (b m) ^ 2 = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos n)) (by simp [hb0])
    simp [hprod]
  simp_rw [hterm, tsum_zero]

/-- Concrete normalized counterexample (`b 0 = 0`, `b (n + 1) = 1`, `z = 0`) showing that the
inclusive-`n` product (`main.tex:1159`) gives `0` while `(0̄ | 0) = ⟪lanczosZState b 0,
lanczosZState b 0⟫_ℂ = 1` (repaired by `Finset.range n` in `lanczosZOverlap`). -/
theorem lanczosZOverlap_inclusive_prod_counterexample :
    let b : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 1
    b 0 = 0 ∧ (∀ n : ℕ, 0 ≤ b n) ∧
      (∑' n : ℕ, (starRingEnd ℂ (0 : ℂ) * 0) ^ n / ((n.factorial : ℂ) ^ 2) *
        ((∏ m ∈ Finset.range (n + 1), (b m) ^ 2 : ℝ) : ℂ)) = 0 ∧
      ⟪lanczosZState b 0, lanczosZState b 0⟫_ℂ = 1 ∧ (0 : ℂ) ≠ 1 := by
  intro b
  have hsum : Summable (fun n : ℕ ↦
      ‖(0 : ℂ)‖ ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * ∏ m ∈ Finset.range n, (b m) ^ 2) := by
    simpa using summable_lanczosZ_of_le_const (b := b) (C := 1) zero_le_one
      (fun m ↦ by dsimp [b]; split_ifs <;> simp) ‖(0 : ℂ)‖ (norm_nonneg _)
  have hself : ⟪lanczosZState b 0, lanczosZState b 0⟫_ℂ = 1 := by
    rw [inner_lanczosZState_eq_lanczosZOverlap hsum, lanczosZOverlap_apply]
    have hterm : ∀ n : ℕ,
        (starRingEnd ℂ (0 : ℂ) * 0) ^ n / ((n.factorial : ℂ) ^ 2) *
          ((∏ m ∈ Finset.range n, (b m) ^ 2 : ℝ) : ℂ) = if n = 0 then (1 : ℂ) else 0 := fun n ↦ by
      rcases n with _ | k
      · simp
      · simp [zero_pow (Nat.succ_ne_zero k)]
    simp_rw [hterm, tsum_ite_eq]
  exact ⟨rfl, fun n ↦ by dsimp [b]; split_ifs <;> norm_num,
    lanczosZOverlap_inclusive_prod_vanishes rfl _ _, hself, zero_ne_one⟩

/-- Even when `b 0 ≠ 0` (e.g. `b n = n + 2`), the `n = 0` diagonal expectation
`((L_-^0)(L_+^0 |K_0⟩))_0 = 1` disagrees with `∏_{m=0}^0 b_m^2 = b_0^2`. -/
theorem lanczosZOverlap_zero_degree_mismatch :
    let b : ℕ → ℝ := fun n ↦ (n + 2 : ℝ)
    ((lanczosLower b)^[0] ((lanczosRaise b)^[0] (krylovState 0))) 0 = 1 ∧
      ((∏ m ∈ Finset.range (0 + 1), (b m) ^ 2 : ℝ) : ℂ) = 4 ∧ (1 : ℂ) ≠ 4 := by
  intro b
  refine ⟨by simp, ?_, by norm_num⟩
  simp [b]; norm_num

/-! ## 7. Appendix B.1 Quadratic MSRJD Response Pairing (`main.tex:1236-1248`) -/

/-- Pointwise counterexample along the growing manifold `(n_*(t), p_*(t)) = (e^{2t}, -π / 2)`
for `b(n) = n` (`IsSemiclassicalTrajectory`): the literal pairing `η_qᵀ (∂_t - A(t)) η_c` with
`η_c(t) = (t, 0)` and `η_q(t) = (1, 0)` gives `1`, whereas the true second variation
`symplecticResponse(η_q)ᵀ (∂_t - A(t)) η_c` (`hasDerivAt_msrjdIntegrand_fluctuation`) gives `0`.
-/
theorem msrjdQuadratic_literal_pairing_pointwise_counterexample :
    let b : ℝ → ℝ := fun x ↦ x
    let b' : ℝ → ℝ := fun _ ↦ 1
    let b'' : ℝ → ℝ := fun _ ↦ 0
    let nStar : ℝ → ℝ := fun t ↦ Real.exp (2 * t)
    let pStar : ℝ → ℝ := fun _ ↦ -Real.pi / 2
    let η_c : ℝ → Fin 2 → ℝ := fun s ↦ ![s, 0]
    let η_q : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    IsSemiclassicalTrajectory b b' nStar pStar ∧
      dotProduct (η_q 0) (deriv η_c 0 - stabilityMatrix b b' b'' (nStar 0) (pStar 0) *ᵥ η_c 0) =
        1 ∧
      dotProduct (symplecticResponse (η_q 0))
        (deriv η_c 0 - stabilityMatrix b b' b'' (nStar 0) (pStar 0) *ᵥ η_c 0) = 0 ∧
      (1 : ℝ) ≠ 0 := by
  intro b b' b'' nStar pStar η_c η_q
  have htraj : IsSemiclassicalTrajectory b b' nStar pStar := by
    simpa [b, nStar, pStar] using linear_growing_manifold_trajectory 1 1
  have hd : deriv η_c 0 = ![1, 0] := by
    have h0 : HasDerivAt (fun s : ℝ ↦ ![s, (0 : ℝ)]) ![1, 0] 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).smul_const (![1, 0] : Fin 2 → ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ ?_)).congr_deriv (one_smul ℝ _)
      ext i; fin_cases i <;> simp
    exact h0.deriv
  have hηc0 : η_c 0 = 0 := by ext i; fin_cases i <;> simp [η_c]
  refine ⟨htraj, ?_, ?_, one_ne_zero⟩
  · simp [dotProduct, Fin.sum_univ_two, hd, hηc0, η_q]
  · simp [dotProduct, Fin.sum_univ_two, symplecticResponse_apply, hd, hηc0, η_q]

/-- Closed-contour integral counterexample (`T = 1`, `C¹` fluctuations with `η_q(0) = η_q(1) = 0`)
along `(n_*(t), p_*(t)) = (e^{2t}, -π / 2)` for `b(n) = n`: with `η_c(t) = (1, 0)` and
`η_q(t) = (t (1 - t), 0)`, the literal `η_qᵀ (∂_t - A(t)) η_c` integral equals `-1 / 3`, while
the true second-variation integral using `symplecticResponse η_q = (p_q, -n_q)` equals `0`. -/
theorem msrjdQuadratic_literal_pairing_integral_counterexample :
    let b : ℝ → ℝ := fun x ↦ x
    let b' : ℝ → ℝ := fun _ ↦ 1
    let b'' : ℝ → ℝ := fun _ ↦ 0
    let nStar : ℝ → ℝ := fun t ↦ Real.exp (2 * t)
    let pStar : ℝ → ℝ := fun _ ↦ -Real.pi / 2
    let η_c : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let η_q : ℝ → Fin 2 → ℝ := fun t ↦ ![t * (1 - t), 0]
    IsSemiclassicalTrajectory b b' nStar pStar ∧
      ContDiff ℝ 1 η_c ∧ ContDiff ℝ 1 η_q ∧ η_q 0 = 0 ∧ η_q 1 = 0 ∧
      (∫ t in (0 : ℝ)..1, dotProduct (η_q t)
        (deriv η_c t - stabilityMatrix b b' b'' (nStar t) (pStar t) *ᵥ η_c t)) = -(1 / 3 : ℝ) ∧
      (∫ t in (0 : ℝ)..1, dotProduct (symplecticResponse (η_q t))
        (deriv η_c t - stabilityMatrix b b' b'' (nStar t) (pStar t) *ᵥ η_c t)) = 0 ∧
      -(1 / 3 : ℝ) ≠ 0 := by
  intro b b' b'' nStar pStar η_c η_q
  have htraj : IsSemiclassicalTrajectory b b' nStar pStar := by
    simpa [b, nStar, pStar] using linear_growing_manifold_trajectory 1 1
  have hc : ContDiff ℝ 1 η_c := contDiff_const
  have hq : ContDiff ℝ 1 η_q := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_id.mul (contDiff_const.sub contDiff_id)
    · exact contDiff_const
  have hq0 : η_q 0 = 0 := by ext i; fin_cases i <;> simp [η_q]
  have hq1 : η_q 1 = 0 := by ext i; fin_cases i <;> simp [η_q]
  have hd : ∀ t : ℝ, deriv η_c t = 0 := fun t ↦ by
    change deriv (fun _ : ℝ ↦ (![1, 0] : Fin 2 → ℝ)) t = 0
    exact deriv_const t _
  have hlit : (∫ t in (0 : ℝ)..1, dotProduct (η_q t)
      (deriv η_c t - stabilityMatrix b b' b'' (nStar t) (pStar t) *ᵥ η_c t)) = -(1 / 3 : ℝ) := by
    have hcongr : ∀ t : ℝ, dotProduct (η_q t)
        (deriv η_c t - stabilityMatrix b b' b'' (nStar t) (pStar t) *ᵥ η_c t) =
        -2 * t + 2 * t ^ 2 := fun t ↦ by
      rw [hd t, show pStar t = -Real.pi / 2 by rfl, stabilityMatrix_growingManifold]
      simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec, η_q, η_c, b']
      ring
    simp_rw [hcongr]
    have hftc : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(s ^ 2) + (2 / 3 : ℝ) * s ^ 3) (-2 * t + 2 * t ^ 2) t :=
      fun t _ ↦ (((hasDerivAt_pow 2 t).neg).add (((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)))
        ).congr_deriv (by ring)
    have hcont : Continuous (fun t : ℝ ↦ -2 * t + 2 * t ^ 2) :=
      (continuous_const.mul continuous_id).add (continuous_const.mul (continuous_pow 2))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc (hcont.intervalIntegrable 0 1)]
    norm_num
  have hsymp : (∫ t in (0 : ℝ)..1, dotProduct (symplecticResponse (η_q t))
      (deriv η_c t - stabilityMatrix b b' b'' (nStar t) (pStar t) *ᵥ η_c t)) = 0 := by
    have hcongr : ∀ t : ℝ, dotProduct (symplecticResponse (η_q t))
        (deriv η_c t - stabilityMatrix b b' b'' (nStar t) (pStar t) *ᵥ η_c t) = 0 := fun t ↦ by
      rw [hd t, show pStar t = -Real.pi / 2 by rfl, stabilityMatrix_growingManifold]
      simp [dotProduct, Fin.sum_univ_two, symplecticResponse_apply, Matrix.mulVec, η_q, η_c, b']
    simp_rw [hcongr, intervalIntegral.integral_zero]
  exact ⟨htraj, hc, hq, hq0, hq1, hlit, hsymp, by norm_num⟩

end Papers.arxiv_2602_02106

end
end
