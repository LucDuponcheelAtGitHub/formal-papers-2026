module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osvaldo Angtuncio Hernández, Oscar
   Peralta, "Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes
   with Rational Jumps", arXiv:2604.08889v1, https://arxiv.org/abs/2604.08889. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.ScaleFunction
public import Papers.arxiv_2604_08889.Defs
public import Papers.arxiv_2604_08889.OrbitRAP

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Unbounded-Variation Parameters, Ivanovs System, and Sylvester Recursion

This module defines the limiting unbounded-variation parameters and scale function carrier for
Theorem 2.3 (`teoScaleFnUV`) and Section 5.3 of Angtuncio Hernández and Peralta, *Matrix
Representations for Scale Functions of Spectrally Negative Lévy Processes with Rational Jumps*
(arXiv:2604.08889v1), and establishes Ivanovs's coupled system, the nonsymmetric Riccati
equation, the Schur factorization, and convergence of the recursive Sylvester scheme under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_08889.uvBasisE1`, `uvALim`, `uvBLim`, `uvNu`, `uvVecV`, `uvSchur`,
  `uvScaleFunction`: canonical basis vector `e_1^-`, limiting Ivanovs parameters `(a, b)`,
  overshoot transform `ν`, lifted vector `V = (1, ν)^T`, Schur complement `S(θ)`, and
  closed-form unbounded-variation scale function `W^(q)(x)` (`eq:scale_ubv`).
* `Papers.arxiv_2604_08889.uv_phi_lt_whEta`, `uvLim_ivanovs_scalar`, `uvLim_ivanovs_vector`,
  `uvLim_isRiccatiSolution`, `uvLim_downwardRecordGenerator_eq`, `uvLim_schur_factorization`,
  `uvLim_schur_at_phi`: Wiener–Hopf root separation `Φ_q < η_{λ+q}`, Ivanovs's coupled system
  (`eq:ivanovs_scalar`–`eq:ivanovs_vector`), nonsymmetric Riccati satisfaction, block generator
  identification `G = C^- + D^{-+} Ψ` (`eq:G_ubv`), and exact Schur factorization
  `ψ(θ) - q = (σ² / 2) (θ - Φ_q) S(θ)`.
* `Papers.arxiv_2604_08889.tendsto_uvABIter_fst`, `tendsto_uvABIter_snd`: convergence of the
  linear Sylvester recursion `(a_n, b_n)` (`eq:b_recursion`–`eq:a_recursion`) to `(a, b)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2604_08889

/-! ### 1. Unbounded-Variation Parameters and Scale Function Carrier -/

section Carriers

/-- Explicit block decomposition of the unbounded-variation downward-record generator
`uvGenerator a b T = [[-a, b], [t, T]]`. -/
theorem uvGenerator_eq_fromBlocks {ι : Type*} [Fintype ι] (a : ℝ) (b : ι → ℝ)
    (T : Matrix ι ι ℝ) :
    uvGenerator a b T =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ -a) (Matrix.of fun _ j ↦ b j)
        (Matrix.of fun i _ ↦ (-(T *ᵥ (1 : ι → ℝ))) i) T := by rfl

/-- First canonical basis vector `e_1^- = (1, 0, …, 0)^T` on `Unit ⊕ ι` in Theorem 2.3
(`teoScaleFnUV`). -/
def uvBasisE1 (ι : Type*) : Unit ⊕ ι → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

theorem uvBasisE1_def (ι : Type*) :
    uvBasisE1 ι = Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem uvBasisE1_inl (ι : Type*) (u : Unit) : uvBasisE1 ι (Sum.inl u) = 1 := by rfl

@[simp, grind =]
theorem uvBasisE1_inr (ι : Type*) (i : ι) : uvBasisE1 ι (Sum.inr i) = 0 := by rfl

/-- Inner product with `uvBasisE1 ι` extracts the `Sum.inl ()` coordinate. -/
@[simp, grind =]
theorem uvBasisE1_dotProduct {ι : Type*} [Fintype ι] (v : Unit ⊕ ι → ℝ) :
    uvBasisE1 ι ⬝ᵥ v = v (Sum.inl ()) := by
  simp [dotProduct, uvBasisE1_def]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Limiting scalar parameter `a = Φ_q + 2 d / σ²` solving Ivanovs's system
(`eq:ivanovs_scalar`–`eq:ivanovs_vector`). -/
def uvALim (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) : ℝ :=
  laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q + 2 * d / σ ^ 2

theorem uvALim_def (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    uvALim d σ lam q α T =
      laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q +
        2 * d / σ ^ 2 := by rfl

/-- Limiting row vector `b = (2 λ / σ²) α (Φ_q I - T)⁻¹` solving Ivanovs's system
(`eq:ivanovs_scalar`–`eq:ivanovs_vector`). -/
def uvBLim (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) : ι → ℝ :=
  (2 * lam / σ ^ 2) •
    (α ᵥ* (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q •
      (1 : Matrix ι ι ℝ) - T)⁻¹)

theorem uvBLim_def (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    uvBLim d σ lam q α T =
      (2 * lam / σ ^ 2) •
        (α ᵥ* (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q •
          (1 : Matrix ι ι ℝ) - T)⁻¹) := by rfl

@[simp, grind =]
theorem uvBLim_apply (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (j : ι) :
    uvBLim d σ lam q α T j =
      (2 * lam / σ ^ 2) *
        (α ᵥ* (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q •
          (1 : Matrix ι ι ℝ) - T)⁻¹) j := by rfl

/-- Overshoot Laplace-transform column vector `ν = (Φ_q I - T)⁻¹ t` in Theorem 2.3
(`teoScaleFnUV`). -/
def uvNu (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) : ι → ℝ :=
  (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q •
    (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ (-(T *ᵥ (1 : ι → ℝ)))

theorem uvNu_def (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    uvNu d σ lam q α T =
      (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q •
        (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ (-(T *ᵥ (1 : ι → ℝ))) := by rfl

/-- Lifted column vector `V = (1, ν)^T` on `Unit ⊕ ι` in Theorem 2.3 (`teoScaleFnUV`). -/
def uvVecV (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) : Unit ⊕ ι → ℝ :=
  Sum.elim (fun _ ↦ 1) (uvNu d σ lam q α T)

theorem uvVecV_def (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    uvVecV d σ lam q α T = Sum.elim (fun _ ↦ 1) (uvNu d σ lam q α T) := by rfl

@[simp, grind =]
theorem uvVecV_inl (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (u : Unit) :
    uvVecV d σ lam q α T (Sum.inl u) = 1 := by rfl

@[simp, grind =]
theorem uvVecV_inr (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (i : ι) :
    uvVecV d σ lam q α T (Sum.inr i) = uvNu d σ lam q α T i := by rfl

/-- Schur complement `S(θ) = θ + a - b (θ I - T)⁻¹ t` of `θ I - G` with respect to `θ I - T`. -/
def uvSchur (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (θ : ℝ) : ℝ :=
  θ + uvALim d σ lam q α T -
    uvBLim d σ lam q α T ⬝ᵥ ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ (-(T *ᵥ (1 : ι → ℝ))))

theorem uvSchur_def (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    uvSchur d σ lam q α T = fun θ ↦
      θ + uvALim d σ lam q α T -
        uvBLim d σ lam q α T ⬝ᵥ
          ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ (-(T *ᵥ (1 : ι → ℝ)))) := by rfl

@[simp, grind =]
theorem uvSchur_apply (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (θ : ℝ) :
    uvSchur d σ lam q α T θ =
      θ + uvALim d σ lam q α T -
        uvBLim d σ lam q α T ⬝ᵥ
          ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ (-(T *ᵥ (1 : ι → ℝ)))) := by rfl

/-- Closed-form unbounded-variation `q`-scale function `W^(q)(x)` in `(2.13)` (`eq:scale_ubv`),
vanishing on `(-∞, 0)` and equal to
`(ψ'(Φ_q))⁻¹ (e^{Φ_q x} - (e_1^-)^T e^{G x} V)` for `x ≥ 0`. -/
def uvScaleFunction (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (x : ℝ) : ℝ :=
  let ψ := meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))
  let Φq := laplaceRightInverse ψ q
  if x < 0 then 0 else
    (deriv ψ Φq)⁻¹ *
      (Real.exp (Φq * x) -
        uvBasisE1 ι ⬝ᵥ
          (NormedSpace.exp (x • uvGenerator (uvALim d σ lam q α T) (uvBLim d σ lam q α T) T) *ᵥ
            uvVecV d σ lam q α T))

theorem uvScaleFunction_def (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    uvScaleFunction d σ lam q α T = fun x ↦
      let ψ := meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))
      let Φq := laplaceRightInverse ψ q
      if x < 0 then 0 else
        (deriv ψ Φq)⁻¹ *
          (Real.exp (Φq * x) -
            uvBasisE1 ι ⬝ᵥ
              (NormedSpace.exp
                  (x • uvGenerator (uvALim d σ lam q α T) (uvBLim d σ lam q α T) T) *ᵥ
                uvVecV d σ lam q α T)) := by rfl

@[simp, grind =]
theorem uvScaleFunction_apply (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (x : ℝ) :
    uvScaleFunction d σ lam q α T x =
      if x < 0 then 0 else
        (deriv (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ))))
          (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))⁻¹ *
          (Real.exp
              (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q * x) -
            uvBasisE1 ι ⬝ᵥ
              (NormedSpace.exp
                  (x • uvGenerator (uvALim d σ lam q α T) (uvBLim d σ lam q α T) T) *ᵥ
                uvVecV d σ lam q α T)) := by rfl

/-- `uvScaleFunction` vanishes on `(-∞, 0)`. -/
theorem uvScaleFunction_of_neg (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ)
    {x : ℝ} (hx : x < 0) : uvScaleFunction d σ lam q α T x = 0 := by
  rw [uvScaleFunction_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Explicit expression for `uvScaleFunction` on `[0, ∞)`. -/
theorem uvScaleFunction_of_nonneg (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    uvScaleFunction d σ lam q α T x =
      (deriv (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ))))
        (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))⁻¹ *
        (Real.exp
            (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q * x) -
          uvBasisE1 ι ⬝ᵥ
            (NormedSpace.exp
                (x • uvGenerator (uvALim d σ lam q α T) (uvBLim d σ lam q α T) T) *ᵥ
              uvVecV d σ lam q α T)) := by
  rw [uvScaleFunction_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

/-- Classical unbounded-variation boundary value `W^(q)(0) = 0`, following from `e_1^- ⬝ᵥ V = 1`. -/
@[grind =]
theorem uvScaleFunction_zero_eq_zero (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    uvScaleFunction d σ lam q α T 0 = 0 := by
  rw [uvScaleFunction_of_nonneg d σ lam q α T le_rfl]
  simp [uvVecV_inl]

end Carriers

/-! ### 2. Exact Ivanovs System, Riccati Equation, and Schur Factorization -/

section IvanovsAndSchur

private lemma neg_mulVec_one_eq {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) :
    -(T *ᵥ (1 : ι → ℝ)) = -T *ᵥ (fun _ ↦ (1 : ℝ)) := by
  rw [Matrix.neg_mulVec]; rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isMatrixExponentialRep_of_std {α : ι → ℝ} {T : Matrix ι ι ℝ}
    (hME : IsStandardizedMatrixExponentialRep α T) :
    IsMatrixExponentialRep α T (-(T *ᵥ (1 : ι → ℝ))) :=
  neg_mulVec_one_eq T ▸ hME.isMatrixExponentialRep

private lemma isHurwitzStable_of_std {α : ι → ℝ} {T : Matrix ι ι ℝ}
    (hME : IsStandardizedMatrixExponentialRep α T) : T.IsHurwitzStable :=
  (isStandardizedMatrixExponentialRep_iff.mp hME).1

private lemma matrixExpLST_pos_of_nonneg {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (h : IsMatrixExponentialRep α T t) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 < matrixExpLST α T t θ := by
  have hdef := isMatrixExponentialRep_iff.mp h
  rw [← integral_Ioi_exp_neg_mul_matrixExp α h.isHurwitzStable t hθ]
  have hint := integrableOn_exp_neg_mul_matrixExp_Ioi α h.isHurwitzStable t hθ
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun x : ℝ ↦ Real.exp (-θ * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (Real.exp_pos _).le (hdef.2.1 x hx)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun hzero ↦ ?_
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero.symm
  have hcont : ContinuousOn
      (fun x : ℝ ↦ Real.exp (-θ * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))) (Ioi 0) := by
    let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
    have hexp : Continuous (fun x : ℝ ↦ NormedSpace.exp (x • T)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.dotProduct (hexp.matrix_mulVec continuous_const))).continuousOn
  have hall : ∀ x ∈ Ioi (0 : ℝ), α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t) = 0 := fun x hx ↦
    (mul_eq_zero.mp (Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hcont continuousOn_const hx))
      |>.resolve_left (Real.exp_pos _).ne'
  have hint0 : ∫ x in Ioi (0 : ℝ), α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hall]; simp
  linarith [hdef.2.2]

private lemma meLaplaceExponent_sub_eq_wh (d : ℝ) {σ lam q : ℝ} (hσ : σ ≠ 0) (hlq : 0 ≤ lam + q)
    (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) (θ : ℝ) :
    meLaplaceExponent d σ lam α T t θ - q =
      (1 / 2) * σ ^ 2 * (θ - whEta σ d lam q) * (θ + whOmega σ d lam q) +
        lam * matrixExpLST α T t θ := by
  have hsub := whOmega_sub_whEta hσ d lam q
  have hmul := whOmega_mul_whEta (d := d) hσ hlq
  have hsub' : (whOmega σ d lam q - whEta σ d lam q) * σ ^ 2 = 2 * d := by
    field_simp [hσ] at hsub; linarith
  have hmul' : whOmega σ d lam q * whEta σ d lam q * σ ^ 2 = 2 * (lam + q) := by
    field_simp [hσ] at hmul; linarith
  rw [meLaplaceExponent_apply]
  linear_combination -(1 / 2) * θ * hsub' + (1 / 2) * hmul'

private lemma resolvent_sub_resolvent_left {T : Matrix ι ι ℝ} {θ₁ θ₂ : ℝ}
    (h1 : IsUnit (θ₁ • (1 : Matrix ι ι ℝ) - T)) (h2 : IsUnit (θ₂ • (1 : Matrix ι ι ℝ) - T)) :
    (θ₁ • (1 : Matrix ι ι ℝ) - T)⁻¹ - (θ₂ • (1 : Matrix ι ι ℝ) - T)⁻¹ =
      (θ₂ - θ₁) • ((θ₁ • (1 : Matrix ι ι ℝ) - T)⁻¹ * (θ₂ • (1 : Matrix ι ι ℝ) - T)⁻¹) := by
  have hu1 : IsUnit (θ₁ • (1 : Matrix ι ι ℝ) - T).det := (Matrix.isUnit_iff_isUnit_det _).mp h1
  have hu2 : IsUnit (θ₂ • (1 : Matrix ι ι ℝ) - T).det := (Matrix.isUnit_iff_isUnit_det _).mp h2
  have hdiff : (θ₂ • (1 : Matrix ι ι ℝ) - T) - (θ₁ • (1 : Matrix ι ι ℝ) - T) =
      (θ₂ - θ₁) • (1 : Matrix ι ι ℝ) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  calc (θ₁ • (1 : Matrix ι ι ℝ) - T)⁻¹ - (θ₂ • (1 : Matrix ι ι ℝ) - T)⁻¹
      = (θ₁ • (1 : Matrix ι ι ℝ) - T)⁻¹ * ((θ₂ • (1 : Matrix ι ι ℝ) - T) *
          (θ₂ • (1 : Matrix ι ι ℝ) - T)⁻¹) -
        ((θ₁ • (1 : Matrix ι ι ℝ) - T)⁻¹ * (θ₁ • (1 : Matrix ι ι ℝ) - T)) *
          (θ₂ • (1 : Matrix ι ι ℝ) - T)⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hu2, Matrix.nonsing_inv_mul _ hu1, Matrix.mul_one,
          Matrix.one_mul]
    _ = (θ₁ • (1 : Matrix ι ι ℝ) - T)⁻¹ *
          ((θ₂ • (1 : Matrix ι ι ℝ) - T) - (θ₁ • (1 : Matrix ι ι ℝ) - T)) *
          (θ₂ • (1 : Matrix ι ι ℝ) - T)⁻¹ := by noncomm_ring
    _ = (θ₂ - θ₁) • ((θ₁ • (1 : Matrix ι ι ℝ) - T)⁻¹ * (θ₂ • (1 : Matrix ι ι ℝ) - T)⁻¹) := by
        rw [hdiff, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Strict Wiener–Hopf separation `Φ_q < η_{λ+q}` whenever `σ > 0`, `λ > 0`, `q ≥ 0`, and
`(α, T)` is a standardized matrix-exponential representation. -/
theorem uv_phi_lt_whEta {d σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q <
      whEta σ d lam q := by
  have hrep := isMatrixExponentialRep_of_std hME
  have hlq : 0 < lam + q := by linarith
  obtain ⟨hωpos, hηpos⟩ := whOmega_pos_and_whEta_pos (d := d) hσ.ne' hlq
  set Φq := laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q
  have hψΦ : meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ))) Φq = q :=
    meLaplaceExponent_laplaceRightInverse_eq (Or.inr hσ.ne') lam hrep hq
  by_contra hge
  push Not at hge
  have hLpos : 0 < matrixExpLST α T (-(T *ᵥ (1 : ι → ℝ))) Φq :=
    matrixExpLST_pos_of_nonneg hrep (hηpos.le.trans hge)
  have hsplit := meLaplaceExponent_sub_eq_wh d hσ.ne' hlq.le α T (-(T *ᵥ (1 : ι → ℝ))) Φq
  have hquad : 0 ≤ (1 / 2) * σ ^ 2 * (Φq - whEta σ d lam q) * (Φq + whOmega σ d lam q) := by
    have h1 : 0 ≤ Φq - whEta σ d lam q := sub_nonneg.mpr hge
    have h2 : 0 ≤ Φq + whOmega σ d lam q := by linarith
    positivity
  have hlamL : 0 < lam * matrixExpLST α T (-(T *ᵥ (1 : ι → ℝ))) Φq := mul_pos hlam hLpos
  linarith

/-- Ivanovs's scalar equation `(2.14)` (`eq:ivanovs_scalar`):
`σ² a² - 2 d a - 2 (λ + q) + σ² (b ⬝ᵥ t) = 0`. -/
theorem uvLim_ivanovs_scalar {d σ lam q : ℝ} (hσ : 0 < σ) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    σ ^ 2 * (uvALim d σ lam q α T) ^ 2 - 2 * d * uvALim d σ lam q α T - 2 * (lam + q) +
      σ ^ 2 * (uvBLim d σ lam q α T ⬝ᵥ (-(T *ᵥ (1 : ι → ℝ)))) = 0 := by
  have hrep := isMatrixExponentialRep_of_std hME
  set Φq := laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q
  have hψΦ : meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ))) Φq = q :=
    meLaplaceExponent_laplaceRightInverse_eq (Or.inr hσ.ne') lam hrep hq
  have hbt : uvBLim d σ lam q α T ⬝ᵥ (-(T *ᵥ (1 : ι → ℝ))) =
      (2 * lam / σ ^ 2) * matrixExpLST α T (-(T *ᵥ (1 : ι → ℝ))) Φq := by
    rw [uvBLim_def, smul_dotProduct, smul_eq_mul, ← Matrix.dotProduct_mulVec, matrixExpLST_apply]
  rw [uvALim_def, hbt]
  rw [meLaplaceExponent_apply] at hψΦ
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  field_simp [hσ2]
  linear_combination 2 * σ ^ 2 * hψΦ

/-- Ivanovs's vector equation `(2.15)` (`eq:ivanovs_vector`):
`σ² • (b ᵥ* ((a - 2 d / σ²) I - T)) = (2 λ) • α`. -/
theorem uvLim_ivanovs_vector {d σ lam q : ℝ} (hσ : 0 < σ) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    σ ^ 2 • (uvBLim d σ lam q α T ᵥ*
      ((uvALim d σ lam q α T - 2 * d / σ ^ 2) • (1 : Matrix ι ι ℝ) - T)) = (2 * lam) • α := by
  have hrep := isMatrixExponentialRep_of_std hME
  have hT := isHurwitzStable_of_std hME
  set Φq := laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q
  have hΦnn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inr hσ.ne') lam hrep hq
  have hdet : IsUnit (Φq • (1 : Matrix ι ι ℝ) - T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hT.isUnit_smul_one_sub hΦnn)
  have hasub : uvALim d σ lam q α T - 2 * d / σ ^ 2 = Φq := by
    rw [uvALim_def]; ring
  rw [hasub, uvBLim_def, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one, smul_smul,
    mul_div_cancel₀ _ (pow_ne_zero 2 hσ.ne')]

/-- The limiting pair `(uvALim, uvBLim)` yields a solution `Ψ = uvPsiFromAB ω a b` to the
unbounded-variation nonsymmetric algebraic Riccati equation (`eq:riccati`). -/
theorem uvLim_isRiccatiSolution {d σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    IsRiccatiSolution (uvCPlus (whEta σ d lam q)) (uvCMinus (whOmega σ d lam q) T)
      (uvDPlusMinus (whEta σ d lam q) lam q α) (uvDMinusPlus (whOmega σ d lam q))
      (uvPsiFromAB (whOmega σ d lam q) (uvALim d σ lam q α T) (uvBLim d σ lam q α T)) := by
  rw [isRiccatiSolution_uv_iff hσ.ne' (by linarith)]
  exact ⟨uvLim_ivanovs_scalar hσ hq hME, uvLim_ivanovs_vector hσ hq hME⟩

/-- Block generator identification `downwardRecordGenerator C⁻ D⁻⁺ Ψ = G` (`eq:G_ubv`). -/
theorem uvLim_downwardRecordGenerator_eq {d σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hq : 0 ≤ q) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    downwardRecordGenerator (uvCMinus (whOmega σ d lam q) T) (uvDMinusPlus (whOmega σ d lam q))
        (uvPsiFromAB (whOmega σ d lam q) (uvALim d σ lam q α T) (uvBLim d σ lam q α T)) =
      uvGenerator (uvALim d σ lam q α T) (uvBLim d σ lam q α T) T := by
  obtain ⟨hωpos, _⟩ := whOmega_pos_and_whEta_pos (d := d) hσ.ne' (by linarith : 0 < lam + q)
  exact uvDownwardRecordGenerator_eq hωpos.ne' _ _ _

/-- Exact Schur factorization of the shifted Laplace exponent:
`ψ(θ) - q = (σ² / 2) (θ - Φ_q) S(θ)` wherever `θ I - T` is invertible. -/
theorem uvLim_schur_factorization {d σ lam q : ℝ} (hσ : 0 < σ) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    {θ : ℝ} (hunit : IsUnit (θ • (1 : Matrix ι ι ℝ) - T)) :
    meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ))) θ - q =
      (σ ^ 2 / 2) *
        (θ - laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q) *
        uvSchur d σ lam q α T θ := by
  have hrep := isMatrixExponentialRep_of_std hME
  have hT := isHurwitzStable_of_std hME
  set t := -(T *ᵥ (1 : ι → ℝ))
  set Φq := laplaceRightInverse (meLaplaceExponent d σ lam α T t) q
  have hΦnn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inr hσ.ne') lam hrep hq
  have hψΦ : meLaplaceExponent d σ lam α T t Φq = q :=
    meLaplaceExponent_laplaceRightInverse_eq (Or.inr hσ.ne') lam hrep hq
  have hres := resolvent_sub_resolvent_left (hT.isUnit_smul_one_sub hΦnn) hunit
  have hb_mul : (θ - Φq) * (uvBLim d σ lam q α T ⬝ᵥ ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ t)) =
      (2 * lam / σ ^ 2) * (matrixExpLST α T t Φq - matrixExpLST α T t θ) := by
    rw [uvBLim_def, smul_dotProduct, smul_eq_mul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hpull : (θ - Φq) * ((2 * lam / σ ^ 2) *
          (α ⬝ᵥ (((Φq • (1 : Matrix ι ι ℝ) - T)⁻¹ * (θ • (1 : Matrix ι ι ℝ) - T)⁻¹) *ᵥ t))) =
        (2 * lam / σ ^ 2) * (α ⬝ᵥ (((θ - Φq) •
          ((Φq • (1 : Matrix ι ι ℝ) - T)⁻¹ * (θ • (1 : Matrix ι ι ℝ) - T)⁻¹)) *ᵥ t)) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
    rw [hpull, ← hres, Matrix.sub_mulVec, dotProduct_sub, matrixExpLST_apply, matrixExpLST_apply]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hlhs : meLaplaceExponent d σ lam α T t θ - q =
      meLaplaceExponent d σ lam α T t θ - meLaplaceExponent d σ lam α T t Φq := by rw [hψΦ]
  have hexp : (σ ^ 2 / 2) * (θ - Φq) *
        (θ + (Φq + 2 * d / σ ^ 2) -
          uvBLim d σ lam q α T ⬝ᵥ ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ t)) =
      (σ ^ 2 / 2) * (θ - Φq) * (θ + (Φq + 2 * d / σ ^ 2)) -
        (σ ^ 2 / 2) * ((θ - Φq) *
          (uvBLim d σ lam q α T ⬝ᵥ ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ t))) := by ring
  rw [hlhs, uvSchur_apply, uvALim_def, hexp, hb_mul,
    meLaplaceExponent_apply, meLaplaceExponent_apply]
  field_simp [hσ2]
  ring

/-- Evaluation of the Schur complement at `Φ_q`: `S(Φ_q) = (2 / σ²) ψ'(Φ_q)`. -/
theorem uvLim_schur_at_phi {d σ lam q : ℝ} (hσ : 0 < σ) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    uvSchur d σ lam q α T
        (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q) =
      (2 / σ ^ 2) * deriv (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ))))
        (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q) := by
  have hrep := isMatrixExponentialRep_of_std hME
  have hT := isHurwitzStable_of_std hME
  set t := -(T *ᵥ (1 : ι → ℝ))
  set Φq := laplaceRightInverse (meLaplaceExponent d σ lam α T t) q
  have hΦnn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inr hσ.ne') lam hrep hq
  rw [uvSchur_apply, uvALim_def, uvBLim_def, smul_dotProduct, smul_eq_mul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← sq,
    deriv_meLaplaceExponent d σ lam α hT t hΦnn]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  field_simp [hσ2]
  ring

end IvanovsAndSchur

/-! ### 3. Convergence of the Recursive Scheme `uvABIter` -/

section RecursiveConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integral_finset_sum' {κ : Type*} {μ : Measure ℝ} (s : Finset κ)
    {f : κ → ℝ → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    ∫ x, (∑ k ∈ s, f k x) ∂μ = ∑ k ∈ s, ∫ x, f k x ∂μ := by
  classical
  have hmain : Integrable (fun x ↦ ∑ k ∈ s, f k x) μ ∧
      ∫ x, (∑ k ∈ s, f k x) ∂μ = ∑ k ∈ s, ∫ x, f k x ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        have hfa := hf a (Finset.mem_insert_self a s)
        have ⟨hfs_int, hfs_eq⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
        simp only [Finset.sum_insert ha]
        exact ⟨hfa.add hfs_int, by rw [integral_add hfa hfs_int, hfs_eq]⟩
  exact hmain.2

private lemma vecMul_resolvent_eq_integral {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable)
    (α : ι → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (j : ι) :
    (α ᵥ* (θ • (1 : Matrix ι ι ℝ) - T)⁻¹) j =
      ∫ z in Ioi (0 : ℝ), Real.exp (-θ * z) * (α ᵥ* NormedSpace.exp (z • T)) j := by
  have h1 := integral_Ioi_exp_neg_mul_matrixExp α hT (Pi.single j (1 : ℝ)) hθ
  have hrhs : matrixExpLST α T (Pi.single j (1 : ℝ)) θ =
      (α ᵥ* (θ • (1 : Matrix ι ι ℝ) - T)⁻¹) j := by
    rw [matrixExpLST_apply, Matrix.dotProduct_mulVec]; simp [dotProduct, Pi.single_apply]
  have hlhs : (fun z : ℝ ↦ Real.exp (-θ * z) *
        (α ⬝ᵥ (NormedSpace.exp (z • T) *ᵥ Pi.single j (1 : ℝ)))) =
      fun z : ℝ ↦ Real.exp (-θ * z) * (α ᵥ* NormedSpace.exp (z • T)) j := by
    ext z; rw [Matrix.dotProduct_mulVec]; simp [dotProduct, Pi.single_apply]
  rw [hlhs, hrhs] at h1
  exact h1.symm

private lemma exp_neg_mul_u_le {η Φq c₀ z u : ℝ} (hΦnn : 0 ≤ Φq) (hz : 0 ≤ z) (hc₀ : 0 ≤ c₀)
    (hu : u ≤ c₀ * Real.exp ((η - Φq) * z)) :
    Real.exp (-η * z) * u ≤ c₀ := by
  have h1 := mul_le_mul_of_nonneg_left hu (Real.exp_pos (-η * z)).le
  have h2 : Real.exp (-η * z) * (c₀ * Real.exp ((η - Φq) * z)) = c₀ * Real.exp (-Φq * z) := by
    rw [← mul_assoc, mul_comm (Real.exp (-η * z)), mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [h2] at h1
  have hexp1 : Real.exp (-Φq * z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact h1.trans (by nlinarith)

/-- Auxiliary coupled scalar-function recursion `(δ_n, u_n)` encoding `(a_n, b_n)` via
`a_n = ω - δ_n` and `b_n j = ∫_0^∞ e^{-η z} u_n(z) (α e^{z T})_j dz`. -/
private def uvIterPair (σ d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) : ℕ → ℝ × (ℝ → ℝ)
  | 0 => (0, fun _ ↦ 0)
  | n + 1 =>
    let p := uvIterPair σ d lam q α T n
    let ω := whOmega σ d lam q
    let η := whEta σ d lam q
    let uNext : ℝ → ℝ := fun z ↦ (2 * lam / σ ^ 2) + p.1 * ∫ x in (0 : ℝ)..z, p.2 x
    let δNext : ℝ := (ω + η)⁻¹ *
      (p.1 ^ 2 + ∫ x in Ioi (0 : ℝ),
        Real.exp (-η * x) * uNext x * matrixExpDensity α T (-(T *ᵥ (1 : ι → ℝ))) x)
    (δNext, uNext)

private lemma uvIterPair_succ_snd (σ d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (n : ℕ) (z : ℝ) :
    (uvIterPair σ d lam q α T (n + 1)).2 z =
      (2 * lam / σ ^ 2) + (uvIterPair σ d lam q α T n).1 *
        ∫ x in (0 : ℝ)..z, (uvIterPair σ d lam q α T n).2 x := rfl

private lemma uvIterPair_succ_fst (σ d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (n : ℕ) :
    (uvIterPair σ d lam q α T (n + 1)).1 =
      (whOmega σ d lam q + whEta σ d lam q)⁻¹ *
        ((uvIterPair σ d lam q α T n).1 ^ 2 + ∫ x in Ioi (0 : ℝ),
          Real.exp (-whEta σ d lam q * x) * (uvIterPair σ d lam q α T (n + 1)).2 x *
            matrixExpDensity α T (-(T *ᵥ (1 : ι → ℝ))) x) := rfl

private lemma continuous_uvIterPair_snd (σ d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    ∀ n : ℕ, Continuous (uvIterPair σ d lam q α T n).2
  | 0 => continuous_const
  | n + 1 => by
    have hcont : Continuous (uvIterPair σ d lam q α T n).2 :=
      continuous_uvIterPair_snd σ d lam q α T n
    have hprim : Continuous (fun z : ℝ ↦ ∫ x in (0 : ℝ)..z, (uvIterPair σ d lam q α T n).2 x) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0
    exact continuous_const.add (continuous_const.mul hprim)

private lemma integral_exp_pos_interval {c r z : ℝ} (hr : 0 < r) :
    ∫ x in (0 : ℝ)..z, c * Real.exp (r * x) = (c / r) * (Real.exp (r * z) - 1) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun s : ℝ ↦ (c / r) * Real.exp (r * s)) (c * Real.exp (r * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ r * s) r x := by simpa using (hasDerivAt_id x).const_mul r
    exact (h1.exp.const_mul (c / r)).congr_deriv (by field_simp [hr.ne'])
  have hint : IntervalIntegrable (fun x : ℝ ↦ c * Real.exp (r * x)) volume 0 z :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [mul_sub]

private lemma integrableOn_exp_neg_mul_u_mul_density (d : ℝ) {σ lam q : ℝ} (hσ : 0 < σ)
    (hq : 0 ≤ q) {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hu_nn : ∀ z ≥ 0, 0 ≤ u z)
    (hu_le : ∀ z ≥ 0, u z ≤ (2 * lam / σ ^ 2) *
      Real.exp ((whEta σ d lam q -
        laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q) * z)) :
    IntegrableOn (fun x : ℝ ↦
      Real.exp (-whEta σ d lam q * x) * u x * matrixExpDensity α T (-(T *ᵥ (1 : ι → ℝ))) x)
      (Ioi 0) := by
  have hrep := isMatrixExponentialRep_of_std hME
  have hT := isHurwitzStable_of_std hME
  have hrep_def := isMatrixExponentialRep_iff.mp hrep
  set t := -(T *ᵥ (1 : ι → ℝ))
  set Φq := laplaceRightInverse (meLaplaceExponent d σ lam α T t) q
  set η := whEta σ d lam q
  have hΦnn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inr hσ.ne') lam hrep hq
  have hdom : IntegrableOn (fun x : ℝ ↦ (2 * lam / σ ^ 2) *
      (Real.exp (-Φq * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_matrixExp_Ioi α hT t hΦnn).const_mul (2 * lam / σ ^ 2)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦
      Real.exp (-η * x) * u x * matrixExpDensity α T t x) (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hu_meas).mul (measurable_matrixExpDensity α T t).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hu_nn x hx.le))
    (hrep.density_nonneg x)), matrixExpDensity_of_pos α T t hx]
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hu_le x hx.le) (Real.exp_pos (-η * x)).le) (hrep_def.2.1 x hx)
  refine hstep.trans_eq ?_
  have hexp : Real.exp (-η * x) * Real.exp ((η - Φq) * x) = Real.exp (-Φq * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-η * x) * ((2 * lam / σ ^ 2) * Real.exp ((η - Φq) * x)) *
        (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))
      = (2 * lam / σ ^ 2) * ((Real.exp (-η * x) * Real.exp ((η - Φq) * x)) *
        (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))) := by ring
    _ = (2 * lam / σ ^ 2) * (Real.exp (-Φq * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))) := by
        rw [hexp]

private lemma uvIterPair_bounds (d : ℝ) {σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    ∀ n : ℕ,
      0 ≤ (uvIterPair σ d lam q α T n).1 ∧
      (uvIterPair σ d lam q α T n).1 ≤ whEta σ d lam q -
        laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q ∧
      ∀ z ≥ (0 : ℝ),
        0 ≤ (uvIterPair σ d lam q α T n).2 z ∧
        (uvIterPair σ d lam q α T n).2 z ≤
          (2 * lam / σ ^ 2) * Real.exp ((whEta σ d lam q -
            laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q) * z) := by
  have hrep := isMatrixExponentialRep_of_std hME
  have hT := isHurwitzStable_of_std hME
  have hrep_def := isMatrixExponentialRep_iff.mp hrep
  set t := -(T *ᵥ (1 : ι → ℝ))
  set Φq := laplaceRightInverse (meLaplaceExponent d σ lam α T t) q
  set ω := whOmega σ d lam q
  set η := whEta σ d lam q
  set δinf := η - Φq
  set c₀ := 2 * lam / σ ^ 2
  have hlq : 0 < lam + q := by linarith
  obtain ⟨hωpos, hηpos⟩ := whOmega_pos_and_whEta_pos (d := d) hσ.ne' hlq
  have hωη_pos : 0 < ω + η := add_pos hωpos hηpos
  have hδinf_pos : 0 < δinf := sub_pos.mpr (uv_phi_lt_whEta hσ hlam hq hME)
  have hΦnn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inr hσ.ne') lam hrep hq
  have hc₀_pos : 0 < c₀ := by positivity
  have hfixed_L : c₀ * matrixExpLST α T t Φq = δinf * (ω + Φq) := by
    have hψΦ : meLaplaceExponent d σ lam α T t Φq = q :=
      meLaplaceExponent_laplaceRightInverse_eq (Or.inr hσ.ne') lam hrep hq
    have hsplit := meLaplaceExponent_sub_eq_wh d hσ.ne' hlq.le α T t Φq
    rw [hψΦ, sub_self] at hsplit
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    dsimp only [c₀, δinf, η, ω]
    field_simp [hσ2]
    linear_combination -2 * hsplit
  intro n
  induction n with
  | zero => exact ⟨le_rfl, hδinf_pos.le, fun z _ ↦ ⟨le_rfl, by positivity⟩⟩
  | succ n ih =>
    rcases ih with ⟨hδnn, hδle, hun⟩
    have hcont_n := continuous_uvIterPair_snd σ d lam q α T n
    have huNext : ∀ z ≥ (0 : ℝ),
        0 ≤ (uvIterPair σ d lam q α T (n + 1)).2 z ∧
        (uvIterPair σ d lam q α T (n + 1)).2 z ≤ c₀ * Real.exp (δinf * z) := fun z hz ↦ by
      rw [uvIterPair_succ_snd]
      have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..z, (uvIterPair σ d lam q α T n).2 x :=
        intervalIntegral.integral_nonneg hz fun x hx ↦ (hun x hx.1).1
      have hint_le : ∫ x in (0 : ℝ)..z, (uvIterPair σ d lam q α T n).2 x ≤
          (c₀ / δinf) * (Real.exp (δinf * z) - 1) := by
        rw [← integral_exp_pos_interval (c := c₀) (z := z) hδinf_pos]
        exact intervalIntegral.integral_mono_on hz (hcont_n.intervalIntegrable 0 z)
          ((continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 z)
          fun x hx ↦ (hun x hx.1).2
      refine ⟨by positivity, ?_⟩
      have hmul := mul_le_mul hδle hint_le hint_nn hδinf_pos.le
      have hcancel : δinf * ((c₀ / δinf) * (Real.exp (δinf * z) - 1)) =
          c₀ * Real.exp (δinf * z) - c₀ := by field_simp [hδinf_pos.ne']
      linarith
    have hint_f : IntegrableOn (fun x : ℝ ↦
        Real.exp (-η * x) * (uvIterPair σ d lam q α T (n + 1)).2 x *
          matrixExpDensity α T t x) (Ioi 0) :=
      integrableOn_exp_neg_mul_u_mul_density d hσ hq hME
        (continuous_uvIterPair_snd σ d lam q α T (n + 1)).aestronglyMeasurable
        (fun z hz ↦ (huNext z hz).1) (fun z hz ↦ (huNext z hz).2)
    have hdom_f : IntegrableOn (fun x : ℝ ↦
        c₀ * (Real.exp (-Φq * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_matrixExp_Ioi α hT t hΦnn).const_mul c₀
    have hint_f_nn : 0 ≤ ∫ x in Ioi (0 : ℝ),
        Real.exp (-η * x) * (uvIterPair σ d lam q α T (n + 1)).2 x *
          matrixExpDensity α T t x :=
      setIntegral_nonneg measurableSet_Ioi fun x hx ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (huNext x hx.le).1) (hrep.density_nonneg x)
    have hint_f_le : ∫ x in Ioi (0 : ℝ),
        Real.exp (-η * x) * (uvIterPair σ d lam q α T (n + 1)).2 x *
          matrixExpDensity α T t x ≤ c₀ * matrixExpLST α T t Φq := by
      rw [← integral_Ioi_exp_neg_mul_matrixExp α hT t hΦnn, ← integral_const_mul]
      refine setIntegral_mono_on hint_f hdom_f measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [matrixExpDensity_of_pos α T t hx]
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (huNext x hx.le).2 (Real.exp_pos (-η * x)).le)
        (hrep_def.2.1 x hx)
      refine h2.trans_eq ?_
      have hexp : Real.exp (-η * x) * Real.exp (δinf * x) = Real.exp (-Φq * x) := by
        rw [← Real.exp_add]; congr 1; dsimp [δinf]; ring
      calc Real.exp (-η * x) * (c₀ * Real.exp (δinf * x)) *
            (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))
          = c₀ * ((Real.exp (-η * x) * Real.exp (δinf * x)) *
            (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))) := by ring
        _ = c₀ * (Real.exp (-Φq * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))) := by rw [hexp]
    refine ⟨?_, ?_, huNext⟩
    · rw [uvIterPair_succ_fst]
      exact mul_nonneg (inv_nonneg.mpr hωη_pos.le) (add_nonneg (sq_nonneg _) hint_f_nn)
    · rw [uvIterPair_succ_fst]
      have hsq : (uvIterPair σ d lam q α T n).1 ^ 2 ≤ δinf ^ 2 := pow_le_pow_left₀ hδnn hδle 2
      have hsum : (uvIterPair σ d lam q α T n).1 ^ 2 +
            ∫ x in Ioi (0 : ℝ), Real.exp (-η * x) * (uvIterPair σ d lam q α T (n + 1)).2 x *
              matrixExpDensity α T t x ≤ δinf * (ω + η) := by
        have hfac : δinf ^ 2 + δinf * (ω + Φq) = δinf * (ω + η) := by dsimp [δinf]; ring
        linarith
      calc (ω + η)⁻¹ * ((uvIterPair σ d lam q α T n).1 ^ 2 +
            ∫ x in Ioi (0 : ℝ), Real.exp (-η * x) * (uvIterPair σ d lam q α T (n + 1)).2 x *
              matrixExpDensity α T t x)
          ≤ (ω + η)⁻¹ * (δinf * (ω + η)) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hωη_pos.le)
        _ = δinf := by rw [mul_comm δinf, ← mul_assoc, inv_mul_cancel₀ hωη_pos.ne', one_mul]

private lemma uvIterPair_mono (d : ℝ) {σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    ∀ n : ℕ,
      (uvIterPair σ d lam q α T n).1 ≤ (uvIterPair σ d lam q α T (n + 1)).1 ∧
      ∀ z ≥ (0 : ℝ), (uvIterPair σ d lam q α T n).2 z ≤ (uvIterPair σ d lam q α T (n + 1)).2 z := by
  have hrep := isMatrixExponentialRep_of_std hME
  have hbd := uvIterPair_bounds d hσ hlam hq hME
  set t := -(T *ᵥ (1 : ι → ℝ))
  set η := whEta σ d lam q
  obtain ⟨hωpos, hηpos⟩ := whOmega_pos_and_whEta_pos (d := d) hσ.ne' (by linarith : 0 < lam + q)
  intro n
  induction n with
  | zero => exact ⟨(hbd 1).1, fun z hz ↦ ((hbd 1).2.2 z hz).1⟩
  | succ n ih =>
    rcases ih with ⟨hδm, hum⟩
    have hu_succ : ∀ z ≥ (0 : ℝ),
        (uvIterPair σ d lam q α T (n + 1)).2 z ≤ (uvIterPair σ d lam q α T (n + 2)).2 z := by
      intro z hz
      rw [uvIterPair_succ_snd, uvIterPair_succ_snd]
      have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..z, (uvIterPair σ d lam q α T n).2 x :=
        intervalIntegral.integral_nonneg hz fun x hx ↦ ((hbd n).2.2 x hx.1).1
      have hint_le : ∫ x in (0 : ℝ)..z, (uvIterPair σ d lam q α T n).2 x ≤
          ∫ x in (0 : ℝ)..z, (uvIterPair σ d lam q α T (n + 1)).2 x :=
        intervalIntegral.integral_mono_on hz
          ((continuous_uvIterPair_snd σ d lam q α T n).intervalIntegrable 0 z)
          ((continuous_uvIterPair_snd σ d lam q α T (n + 1)).intervalIntegrable 0 z)
          fun x hx ↦ hum x hx.1
      have hmul := mul_le_mul hδm hint_le hint_nn (hbd (n + 1)).1
      linarith
    refine ⟨?_, hu_succ⟩
    rw [uvIterPair_succ_fst, uvIterPair_succ_fst]
    have hsq : (uvIterPair σ d lam q α T n).1 ^ 2 ≤ (uvIterPair σ d lam q α T (n + 1)).1 ^ 2 :=
      pow_le_pow_left₀ (hbd n).1 hδm 2
    have hint1 := integrableOn_exp_neg_mul_u_mul_density d hσ hq hME
      (continuous_uvIterPair_snd σ d lam q α T (n + 1)).aestronglyMeasurable
      (fun z hz ↦ ((hbd (n + 1)).2.2 z hz).1) (fun z hz ↦ ((hbd (n + 1)).2.2 z hz).2)
    have hint2 := integrableOn_exp_neg_mul_u_mul_density d hσ hq hME
      (continuous_uvIterPair_snd σ d lam q α T (n + 2)).aestronglyMeasurable
      (fun z hz ↦ ((hbd (n + 2)).2.2 z hz).1) (fun z hz ↦ ((hbd (n + 2)).2.2 z hz).2)
    have hint_le : ∫ x in Ioi (0 : ℝ),
        Real.exp (-η * x) * (uvIterPair σ d lam q α T (n + 1)).2 x * matrixExpDensity α T t x ≤
        ∫ x in Ioi (0 : ℝ),
        Real.exp (-η * x) * (uvIterPair σ d lam q α T (n + 2)).2 x * matrixExpDensity α T t x :=
      setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun x hx ↦
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hu_succ x hx.le) (Real.exp_pos _).le)
          (hrep.density_nonneg x)
    exact mul_le_mul_of_nonneg_left (add_le_add hsq hint_le)
      (inv_nonneg.mpr (add_pos hωpos hηpos).le)

private lemma vecMul_exp_bound {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable) (α : ι → ℝ) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ z ≥ (0 : ℝ), ∀ j : ι,
      |(α ᵥ* NormedSpace.exp (z • T)) j| ≤ (∑ i : ι, |α i|) * K * Real.exp (-γ * z) := by
  obtain ⟨K, γ, hK, hγ, hdecay⟩ := hT.exists_l2_opNorm_exp_smul_le
  refine ⟨K, γ, hK, hγ, fun z hz j ↦ ?_⟩
  have hval : (α ᵥ* NormedSpace.exp (z • T)) j = ∑ i : ι, α i * NormedSpace.exp (z • T) i j := rfl
  rw [hval]
  calc |∑ i : ι, α i * NormedSpace.exp (z • T) i j|
      ≤ ∑ i : ι, |α i * NormedSpace.exp (z • T) i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, |α i| * (K * Real.exp (-γ * z)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp (z • T)) i j).trans
            (hdecay z hz)) (abs_nonneg _)
    _ = (∑ i : ι, |α i|) * K * Real.exp (-γ * z) := by rw [← Finset.sum_mul, mul_assoc]

private lemma integrableOn_exp_neg_mul_u_mul_vecMul_exp (d : ℝ) {σ lam q : ℝ} (hσ : 0 < σ)
    (hlam : 0 < lam) (hq : 0 ≤ q) {α : ι → ℝ} {T : Matrix ι ι ℝ}
    (hME : IsStandardizedMatrixExponentialRep α T)
    {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hu_nn : ∀ z ≥ 0, 0 ≤ u z)
    (hu_le : ∀ z ≥ 0, u z ≤ (2 * lam / σ ^ 2) *
      Real.exp ((whEta σ d lam q -
        laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q) * z))
    (j : ι) :
    IntegrableOn (fun z : ℝ ↦
      Real.exp (-whEta σ d lam q * z) * u z * (α ᵥ* NormedSpace.exp (z • T)) j) (Ioi 0) := by
  have hrep := isMatrixExponentialRep_of_std hME
  have hT := isHurwitzStable_of_std hME
  set Φq := laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q
  set η := whEta σ d lam q
  have hΦnn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inr hσ.ne') lam hrep hq
  obtain ⟨K, γ, _, hγ, hv_bound⟩ := vecMul_exp_bound hT α
  let C : ℝ := (2 * lam / σ ^ 2) * (∑ i : ι, |α i|) * K
  have hdom : IntegrableOn (fun z : ℝ ↦ C * Real.exp (-γ * z)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0).const_mul C
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦
      Real.exp (-η * z) * u z * (α ᵥ* NormedSpace.exp (z • T)) j) (volume.restrict (Ioi 0)) := by
    let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
    have hcont_v : Continuous (fun z : ℝ ↦ (α ᵥ* NormedSpace.exp (z • T)) j) :=
      (continuous_apply j).comp
        (continuous_const.matrix_vecMul
          (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)))
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hu_meas).mul hcont_v.aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  have hqu := exp_neg_mul_u_le hΦnn hz.le (show 0 ≤ 2 * lam / σ ^ 2 by positivity) (hu_le z hz.le)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hu_nn z hz.le))]
  calc Real.exp (-η * z) * u z * |(α ᵥ* NormedSpace.exp (z • T)) j|
      ≤ (2 * lam / σ ^ 2) * ((∑ i : ι, |α i|) * K * Real.exp (-γ * z)) :=
        mul_le_mul hqu (hv_bound z hz.le j) (abs_nonneg _) (by positivity)
    _ = C * Real.exp (-γ * z) := by dsimp [C]; ring

private lemma resolvent_entry_eq_integral {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable)
    {θ : ℝ} (hθ : 0 ≤ θ) (k j : ι) :
    (θ • (1 : Matrix ι ι ℝ) - T)⁻¹ k j =
      ∫ y in Ioi (0 : ℝ), Real.exp (-θ * y) * NormedSpace.exp (y • T) k j := by
  have h := integral_Ioi_exp_neg_mul_matrixExp (Pi.single k (1 : ℝ)) hT (Pi.single j (1 : ℝ)) hθ
  have hsingle : ∀ M : Matrix ι ι ℝ,
      Pi.single k (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j (1 : ℝ)) = M k j := fun M ↦ by
    simp [dotProduct, Pi.single_apply]
  have hlhs : (fun y : ℝ ↦ Real.exp (-θ * y) *
        (Pi.single k (1 : ℝ) ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ Pi.single j (1 : ℝ)))) =
      fun y : ℝ ↦ Real.exp (-θ * y) * NormedSpace.exp (y • T) k j := by
    ext y; rw [hsingle]
  have hrhs : matrixExpLST (Pi.single k (1 : ℝ)) T (Pi.single j (1 : ℝ)) θ =
      (θ • (1 : Matrix ι ι ℝ) - T)⁻¹ k j := by
    rw [matrixExpLST_apply, hsingle]
  rw [hlhs, hrhs] at h
  exact h.symm

private lemma integral_Ioi_shift_add_left (x : ℝ) (hx : 0 < x) (g : ℝ → ℝ) :
    ∫ y in Ioi (0 : ℝ), g (x + y) =
      ∫ z in Ioi (0 : ℝ), (Ioi x).indicator g z := by
  have hsub : Ioi x ⊆ Ioi (0 : ℝ) := fun z hz ↦ hx.trans hz
  have h1 : ∫ z in Ioi (0 : ℝ), (Ioi x).indicator g z = ∫ z in Ioi x, g z := by
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub]
  rw [h1, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi x).indicator g) x]
  congr 1; ext y
  by_cases hy : (0 : ℝ) < y
  · have hxy : x < x + y := by linarith
    rw [Set.indicator_of_mem (mem_Ioi.mpr hy), Set.indicator_of_mem (mem_Ioi.mpr hxy)]
  · have hxy : ¬ x < x + y := by linarith
    rw [Set.indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy),
      Set.indicator_of_notMem (show x + y ∉ Ioi x from hxy)]

private lemma uvABIter_zero_eq (σ d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    uvABIter σ d lam q α T 0 = (whOmega σ d lam q, 0) := rfl

private lemma uvABIter_eq_uvIterPair (d : ℝ) {σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hq : 0 ≤ q) {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    ∀ n : ℕ,
      (uvABIter σ d lam q α T n).1 = whOmega σ d lam q - (uvIterPair σ d lam q α T n).1 ∧
      ∀ j : ι, (uvABIter σ d lam q α T n).2 j =
        ∫ z in Ioi (0 : ℝ),
          Real.exp (-whEta σ d lam q * z) * (uvIterPair σ d lam q α T n).2 z *
            (α ᵥ* NormedSpace.exp (z • T)) j := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  have hrep := isMatrixExponentialRep_of_std hME
  have hT := isHurwitzStable_of_std hME
  have hbd := uvIterPair_bounds d hσ hlam hq hME
  set t := -(T *ᵥ (1 : ι → ℝ))
  set Φq := laplaceRightInverse (meLaplaceExponent d σ lam α T t) q
  set ω := whOmega σ d lam q
  set η := whEta σ d lam q
  set c₀ := 2 * lam / σ ^ 2
  have hlq : 0 < lam + q := by linarith
  obtain ⟨hωpos, hηpos⟩ := whOmega_pos_and_whEta_pos (d := d) hσ.ne' hlq
  have hΦnn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inr hσ.ne') lam hrep hq
  have hinv_coeff : (ω + η)⁻¹ = σ ^ 2 / (2 * Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q))) := by
    have hadd := whOmega_add_whEta hσ.ne' d lam q
    have hsqrt_pos : 0 < Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q)) :=
      Real.sqrt_pos.mpr (by positivity)
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hadd]; field_simp [hσ.ne', hsqrt_pos.ne']
  intro n
  induction n with
  | zero =>
    rw [uvABIter_zero_eq]
    exact ⟨by simp [uvIterPair, ω], fun j ↦ by simp [uvIterPair]⟩
  | succ n ih =>
    rcases ih with ⟨ha_ih, hb_ih⟩
    set δn := (uvIterPair σ d lam q α T n).1
    set un := (uvIterPair σ d lam q α T n).2
    have hω_sub_a : ω - (uvABIter σ d lam q α T n).1 = δn := by linarith
    have hb_succ : ∀ j : ι, (uvABIter σ d lam q α T (n + 1)).2 j =
        ∫ z in Ioi (0 : ℝ),
          Real.exp (-η * z) * (uvIterPair σ d lam q α T (n + 1)).2 z *
            (α ᵥ* NormedSpace.exp (z • T)) j := by
      intro j
      change (((c₀ • α + (ω - (uvABIter σ d lam q α T n).1) • (uvABIter σ d lam q α T n).2) ᵥ*
        (η • (1 : Matrix ι ι ℝ) - T)⁻¹) j) = _
      rw [hω_sub_a, Matrix.add_vecMul, Pi.add_apply, Matrix.smul_vecMul, Matrix.smul_vecMul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hterm1 : c₀ * (α ᵥ* (η • (1 : Matrix ι ι ℝ) - T)⁻¹) j =
          ∫ z in Ioi (0 : ℝ), Real.exp (-η * z) * c₀ * (α ᵥ* NormedSpace.exp (z • T)) j := by
        rw [vecMul_resolvent_eq_integral hT α hηpos.le j, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
      have hterm2 : ((uvABIter σ d lam q α T n).2 ᵥ* (η • (1 : Matrix ι ι ℝ) - T)⁻¹) j =
          ∫ z in Ioi (0 : ℝ),
            Real.exp (-η * z) * (∫ x in (0 : ℝ)..z, un x) *
              (α ᵥ* NormedSpace.exp (z • T)) j := by
        have hint_x : ∀ k : ι, IntegrableOn (fun x : ℝ ↦
            Real.exp (-η * x) * un x * (α ᵥ* NormedSpace.exp (x • T)) k *
              (η • (1 : Matrix ι ι ℝ) - T)⁻¹ k j) (Ioi 0) := fun k ↦
          (integrableOn_exp_neg_mul_u_mul_vecMul_exp d hσ hlam hq hME
            (continuous_uvIterPair_snd σ d lam q α T n).aestronglyMeasurable
            (fun z hz ↦ ((hbd n).2.2 z hz).1) (fun z hz ↦ ((hbd n).2.2 z hz).2) k).mul_const _
        have hint_y : ∀ k : ι, IntegrableOn (fun y : ℝ ↦
            Real.exp (-η * y) * NormedSpace.exp (y • T) k j) (Ioi 0) := fun k ↦ by
          have h1 := integrableOn_exp_neg_mul_matrixExp_Ioi (Pi.single k (1 : ℝ)) hT
            (Pi.single j (1 : ℝ)) hηpos.le
          refine h1.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
          dsimp only [η]; simp [dotProduct, Pi.single_apply]
        have hstep1 : ((uvABIter σ d lam q α T n).2 ᵥ* (η • (1 : Matrix ι ι ℝ) - T)⁻¹) j =
            ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
              un x * (Real.exp (-η * (x + y)) * (α ᵥ* NormedSpace.exp ((x + y) • T)) j) := by
          have hsum_x : ((uvABIter σ d lam q α T n).2 ᵥ* (η • (1 : Matrix ι ι ℝ) - T)⁻¹) j =
              ∑ k : ι, ∫ x in Ioi (0 : ℝ),
                Real.exp (-η * x) * un x * (α ᵥ* NormedSpace.exp (x • T)) k *
                  (η • (1 : Matrix ι ι ℝ) - T)⁻¹ k j := by
            change ∑ k : ι, (uvABIter σ d lam q α T n).2 k * (η • (1 : Matrix ι ι ℝ) - T)⁻¹ k j = _
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hb_ih k, ← integral_mul_const]
          rw [hsum_x, ← integral_finset_sum' _ fun k _ ↦ hint_x k]
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          have hinner : ∑ k : ι,
                Real.exp (-η * x) * un x * (α ᵥ* NormedSpace.exp (x • T)) k *
                  (η • (1 : Matrix ι ι ℝ) - T)⁻¹ k j =
              ∑ k : ι, ∫ y in Ioi (0 : ℝ),
                Real.exp (-η * x) * un x * (α ᵥ* NormedSpace.exp (x • T)) k *
                  (Real.exp (-η * y) * NormedSpace.exp (y • T) k j) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [resolvent_entry_eq_integral hT hηpos.le k j, ← integral_const_mul]
          rw [hinner, ← integral_finset_sum' _ fun k _ ↦ (hint_y k).const_mul _]
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
          have hsemigrp : (α ᵥ* NormedSpace.exp ((x + y) • T)) j =
              ∑ k : ι, (α ᵥ* NormedSpace.exp (x • T)) k * NormedSpace.exp (y • T) k j := by
            have hcomm : Commute (x • T) (y • T) :=
              (Commute.refl T).smul_left x |>.smul_right y
            rw [add_smul, NormedSpace.exp_add_of_commute hcomm, ← Matrix.vecMul_vecMul]; rfl
          have hexp : Real.exp (-η * (x + y)) = Real.exp (-η * x) * Real.exp (-η * y) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hsemigrp, hexp, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hstep1]
        let F : ℝ → ℝ → ℝ := fun x z ↦
          (Ioi x).indicator (fun z ↦
            un x * (Real.exp (-η * z) * (α ᵥ* NormedSpace.exp (z • T)) j)) z
        have hstep2 : (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
              un x * (Real.exp (-η * (x + y)) * (α ᵥ* NormedSpace.exp ((x + y) • T)) j)) =
            ∫ x in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), F x z :=
          setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
            integral_Ioi_shift_add_left x hx
              (fun z ↦ un x * (Real.exp (-η * z) * (α ᵥ* NormedSpace.exp (z • T)) j))
        rw [hstep2]
        have hF_int : Integrable (uncurry F)
            ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
          obtain ⟨K, γ, hK, hγ, hv_bound⟩ := vecMul_exp_bound hT α
          let C : ℝ := c₀ * (∑ i : ι, |α i|) * K
          have hdom1 : Integrable (fun x : ℝ ↦ C * Real.exp (-(γ / 2) * x))
              (volume.restrict (Ioi (0 : ℝ))) :=
            (integrableOn_exp_mul_Ioi (by linarith : -(γ / 2) < 0) 0).const_mul C
          have hdom2 : Integrable (fun z : ℝ ↦ Real.exp (-(γ / 2) * z))
              (volume.restrict (Ioi (0 : ℝ))) :=
            integrableOn_exp_mul_Ioi (by linarith : -(γ / 2) < 0) 0
          have hdom := hdom1.mul_prod hdom2
          have hmeas_F : Measurable (uncurry F) := by
            have heq : uncurry F = Set.indicator {p : ℝ × ℝ | p.1 < p.2}
                (fun p : ℝ × ℝ ↦ un p.1 * (Real.exp (-η * p.2) *
                  (α ᵥ* NormedSpace.exp (p.2 • T)) j)) := by
              ext ⟨x, z⟩; by_cases hxz : x < z <;> simp [uncurry, F, hxz]
            rw [heq]
            have hcont_v : Continuous (fun z : ℝ ↦ (α ᵥ* NormedSpace.exp (z • T)) j) :=
              (continuous_apply j).comp
                (continuous_const.matrix_vecMul
                  (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)))
            have hcont_base : Continuous (fun p : ℝ × ℝ ↦
                un p.1 * (Real.exp (-η * p.2) * (α ᵥ* NormedSpace.exp (p.2 • T)) j)) :=
              ((continuous_uvIterPair_snd σ d lam q α T n).comp continuous_fst).mul
                ((Real.continuous_exp.comp
                  (continuous_const.mul continuous_snd)).mul (hcont_v.comp continuous_snd))
            exact hcont_base.measurable.indicator
              (isOpen_lt continuous_fst continuous_snd).measurableSet
          refine hdom.mono' hmeas_F.aestronglyMeasurable ?_
          rw [Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
            with p ⟨(hx : 0 < p.1), (hz : 0 < p.2)⟩
          have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)) hK.le
          by_cases hxz : p.1 < p.2
          · have hF_val : uncurry F p =
                un p.1 * (Real.exp (-η * p.2) * (α ᵥ* NormedSpace.exp (p.2 • T)) j) := by
              simp [uncurry, F, hxz]
            rw [hF_val, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg ((hbd n).2.2 p.1 hx.le).1, abs_of_nonneg (Real.exp_pos _).le]
            have hδ_pos : 0 < η - Φq := sub_pos.mpr (uv_phi_lt_whEta hσ hlam hq hME)
            have hun_le : un p.1 * Real.exp (-η * p.2) ≤ c₀ := by
              have h1 := ((hbd n).2.2 p.1 hx.le).2.trans
                (mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (show (η - Φq) * p.1 ≤ (η - Φq) * p.2 by nlinarith))
                  (show 0 ≤ c₀ by positivity))
              rw [mul_comm]
              exact exp_neg_mul_u_le hΦnn hz.le (show 0 ≤ c₀ by positivity) h1
            have hexp_split : Real.exp (-γ * p.2) ≤
                Real.exp (-(γ / 2) * p.1) * Real.exp (-(γ / 2) * p.2) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
            calc un p.1 * (Real.exp (-η * p.2) * |(α ᵥ* NormedSpace.exp (p.2 • T)) j|)
                = (un p.1 * Real.exp (-η * p.2)) * |(α ᵥ* NormedSpace.exp (p.2 • T)) j| := by ring
              _ ≤ c₀ * ((∑ i : ι, |α i|) * K * Real.exp (-γ * p.2)) :=
                  mul_le_mul hun_le (hv_bound p.2 hz.le j) (abs_nonneg _) (by positivity)
              _ = C * Real.exp (-γ * p.2) := by dsimp only [C]; ring
              _ ≤ C * (Real.exp (-(γ / 2) * p.1) * Real.exp (-(γ / 2) * p.2)) :=
                  mul_le_mul_of_nonneg_left hexp_split hC_nn
              _ = C * Real.exp (-(γ / 2) * p.1) * Real.exp (-(γ / 2) * p.2) := by ring
          · have hF_zero : uncurry F p = 0 := by simp [uncurry, F, hxz]
            rw [hF_zero, norm_zero]
            exact mul_nonneg (mul_nonneg hC_nn (Real.exp_pos _).le) (Real.exp_pos _).le
        rw [integral_integral_swap hF_int]
        refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
        have hswap_z : (∫ x in Ioi (0 : ℝ), F x z) =
            ∫ x in Ioo (0 : ℝ) z,
              un x * (Real.exp (-η * z) * (α ᵥ* NormedSpace.exp (z • T)) j) := by
          have hcongr : ∀ x : ℝ, F x z =
              (Iio z).indicator (fun x ↦
                un x * (Real.exp (-η * z) * (α ᵥ* NormedSpace.exp (z • T)) j)) x := fun x ↦ by
            by_cases hxz : x < z <;> simp [F, hxz]
          simp_rw [hcongr]
          rw [setIntegral_indicator measurableSet_Iio,
            show Ioi (0 : ℝ) ∩ Iio z = Ioo 0 z by ext x; simp]
        rw [hswap_z, integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hz.le]
        ring
      have hint1 : IntegrableOn (fun z : ℝ ↦
          Real.exp (-η * z) * c₀ * (α ᵥ* NormedSpace.exp (z • T)) j) (Ioi 0) := by
        have h1 := integrableOn_exp_neg_mul_matrixExp_Ioi α hT (Pi.single j (1 : ℝ)) hηpos.le
        refine IntegrableOn.congr_fun (h1.const_mul c₀) (fun z _ ↦ ?_) measurableSet_Ioi
        dsimp only [η]; rw [Matrix.dotProduct_mulVec]; simp [dotProduct, Pi.single_apply]; ring
      have hint2 : IntegrableOn (fun z : ℝ ↦
          Real.exp (-η * z) * (δn * ∫ x in (0 : ℝ)..z, un x) *
            (α ᵥ* NormedSpace.exp (z • T)) j) (Ioi 0) := by
        have htot := integrableOn_exp_neg_mul_u_mul_vecMul_exp d hσ hlam hq hME
          (continuous_uvIterPair_snd σ d lam q α T (n + 1)).aestronglyMeasurable
          (fun z hz ↦ ((hbd (n + 1)).2.2 z hz).1) (fun z hz ↦ ((hbd (n + 1)).2.2 z hz).2) j
        refine IntegrableOn.congr_fun (htot.sub hint1) (fun z _ ↦ ?_) measurableSet_Ioi
        simp only [Pi.sub_apply, uvIterPair_succ_snd, δn, un, c₀, η]; ring
      rw [hterm1, show δn * ((uvABIter σ d lam q α T n).2 ᵥ*
            (η • (1 : Matrix ι ι ℝ) - T)⁻¹) j =
          ∫ z in Ioi (0 : ℝ), Real.exp (-η * z) * (δn * ∫ x in (0 : ℝ)..z, un x) *
            (α ᵥ* NormedSpace.exp (z • T)) j from by
        rw [hterm2, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring]
      rw [← integral_add hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      rw [uvIterPair_succ_snd]; ring
    refine ⟨?_, hb_succ⟩
    have hbt : (uvABIter σ d lam q α T (n + 1)).2 ⬝ᵥ t =
        ∫ z in Ioi (0 : ℝ),
          Real.exp (-η * z) * (uvIterPair σ d lam q α T (n + 1)).2 z *
            matrixExpDensity α T t z := by
      have hint_j : ∀ j : ι, IntegrableOn (fun z : ℝ ↦
          Real.exp (-η * z) * (uvIterPair σ d lam q α T (n + 1)).2 z *
            (α ᵥ* NormedSpace.exp (z • T)) j * t j) (Ioi 0) := fun j ↦
        (integrableOn_exp_neg_mul_u_mul_vecMul_exp d hσ hlam hq hME
          (continuous_uvIterPair_snd σ d lam q α T (n + 1)).aestronglyMeasurable
          (fun z hz ↦ ((hbd (n + 1)).2.2 z hz).1)
          (fun z hz ↦ ((hbd (n + 1)).2.2 z hz).2) j).mul_const (t j)
      have hdot : (uvABIter σ d lam q α T (n + 1)).2 ⬝ᵥ t =
          ∑ j : ι, ∫ z in Ioi (0 : ℝ),
            Real.exp (-η * z) * (uvIterPair σ d lam q α T (n + 1)).2 z *
              (α ᵥ* NormedSpace.exp (z • T)) j * t j := by
        simp only [dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hb_succ j, ← integral_mul_const]
      rw [hdot, ← integral_finset_sum' _ fun j _ ↦ hint_j j]
      refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      rw [matrixExpDensity_of_pos α T t hz, Matrix.dotProduct_mulVec]
      simp only [dotProduct, Finset.mul_sum, mul_assoc]
    change ω - (σ ^ 2 / (2 * Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q)))) *
        ((ω - (uvABIter σ d lam q α T n).1) ^ 2 + (uvABIter σ d lam q α T (n + 1)).2 ⬝ᵥ t) =
      ω - (ω + η)⁻¹ * (δn ^ 2 + ∫ x in Ioi (0 : ℝ),
        Real.exp (-η * x) * (uvIterPair σ d lam q α T (n + 1)).2 x *
          matrixExpDensity α T t x)
    rw [hω_sub_a, hbt, hinv_coeff]

private lemma uvIterPair_tendsto (d : ℝ) {σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hq : 0 ≤ q) {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    let Φq := laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q
    Tendsto (fun n : ℕ ↦ (uvIterPair σ d lam q α T n).1) atTop (𝓝 (whEta σ d lam q - Φq)) ∧
    ∀ z ≥ (0 : ℝ), Tendsto (fun n : ℕ ↦ (uvIterPair σ d lam q α T n).2 z) atTop
      (𝓝 ((2 * lam / σ ^ 2) * Real.exp ((whEta σ d lam q - Φq) * z))) := by
  have hrep := isMatrixExponentialRep_of_std hME
  have hT := isHurwitzStable_of_std hME
  have hbd := uvIterPair_bounds d hσ hlam hq hME
  have hmono := uvIterPair_mono d hσ hlam hq hME
  set t := -(T *ᵥ (1 : ι → ℝ))
  set Φq := laplaceRightInverse (meLaplaceExponent d σ lam α T t) q
  set ω := whOmega σ d lam q
  set η := whEta σ d lam q
  set δinf := η - Φq
  set c₀ := 2 * lam / σ ^ 2
  have hlq : 0 < lam + q := by linarith
  obtain ⟨hωpos, hηpos⟩ := whOmega_pos_and_whEta_pos (d := d) hσ.ne' hlq
  have hδinf_pos : 0 < δinf := sub_pos.mpr (uv_phi_lt_whEta hσ hlam hq hME)
  have hΦnn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inr hσ.ne') lam hrep hq
  let δlim : ℝ := ⨆ n : ℕ, (uvIterPair σ d lam q α T n).1
  let ulim : ℝ → ℝ := fun z ↦ ⨆ n : ℕ, (uvIterPair σ d lam q α T n).2 z
  have hδ_tend : Tendsto (fun n : ℕ ↦ (uvIterPair σ d lam q α T n).1) atTop (𝓝 δlim) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ (hmono n).1)
      ⟨δinf, by rintro _ ⟨n, rfl⟩; exact (hbd n).2.1⟩
  have hδlim_le : δlim ≤ δinf := le_of_tendsto hδ_tend (Eventually.of_forall fun n ↦ (hbd n).2.1)
  have hu_tend : ∀ z ≥ (0 : ℝ), Tendsto (fun n : ℕ ↦ (uvIterPair σ d lam q α T n).2 z) atTop
      (𝓝 (ulim z)) := fun z hz ↦
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ (hmono n).2 z hz)
      ⟨c₀ * Real.exp (δinf * z), by rintro _ ⟨n, rfl⟩; exact ((hbd n).2.2 z hz).2⟩
  have hulim_bounds : ∀ z ≥ (0 : ℝ), 0 ≤ ulim z ∧ ulim z ≤ c₀ * Real.exp (δinf * z) := fun z hz ↦
    ⟨ge_of_tendsto (hu_tend z hz) (Eventually.of_forall fun n ↦ ((hbd n).2.2 z hz).1),
     le_of_tendsto (hu_tend z hz) (Eventually.of_forall fun n ↦ ((hbd n).2.2 z hz).2)⟩
  have hvolterra : ∀ z ≥ (0 : ℝ), ulim z = c₀ + δlim * ∫ x in (0 : ℝ)..z, ulim x := by
    intro z hz
    have hlim_int : Tendsto (fun n : ℕ ↦ ∫ x in Ioc (0 : ℝ) z, (uvIterPair σ d lam q α T n).2 x)
        atTop (𝓝 (∫ x in Ioc (0 : ℝ) z, ulim x)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ c₀ * Real.exp (δinf * z))
        ?_ ?_ ?_ ?_
      · exact fun n ↦ (continuous_uvIterPair_snd σ d lam q α T n).aestronglyMeasurable
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_of_nonneg ((hbd n).2.2 x hx.1.le).1]
        exact ((hbd n).2.2 x hx.1.le).2.trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (by positivity))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hu_tend x hx.1.le
    have hstep_tend : Tendsto (fun n : ℕ ↦ (uvIterPair σ d lam q α T (n + 1)).2 z) atTop
        (𝓝 (c₀ + δlim * ∫ x in (0 : ℝ)..z, ulim x)) := by
      have heq : (fun n : ℕ ↦ (uvIterPair σ d lam q α T (n + 1)).2 z) =
          fun n : ℕ ↦ c₀ + (uvIterPair σ d lam q α T n).1 *
            ∫ x in Ioc (0 : ℝ) z, (uvIterPair σ d lam q α T n).2 x := by
        ext n; rw [uvIterPair_succ_snd, intervalIntegral.integral_of_le hz]
      rw [heq, intervalIntegral.integral_of_le hz]
      exact tendsto_const_nhds.add (hδ_tend.mul hlim_int)
    exact tendsto_nhds_unique ((hu_tend z hz).comp (tendsto_add_atTop_nat 1)) hstep_tend
  have hulim_int_Ioc : ∀ b ≥ (0 : ℝ), IntervalIntegrable ulim volume 0 b := by
    intro b hb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    have hmeas : AEStronglyMeasurable ulim (volume.restrict (Ioc 0 b)) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ (continuous_uvIterPair_snd σ d lam q α T n).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact hu_tend x hx.1.le)
    refine (integrableOn_const (C := c₀ * Real.exp (δinf * b))
      (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (hulim_bounds x hx.1.le).1]
    exact (hulim_bounds x hx.1.le).2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (by positivity))
  have hulim_cont : ContinuousOn ulim (Ici 0) := by
    intro z hz
    have hz1 : 0 ≤ z + 1 := by linarith [mem_Ici.mp hz]
    have hcont_Icc : ContinuousOn (fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, ulim x) (Icc 0 (z + 1)) := by
      have h := intervalIntegral.continuousOn_primitive_interval'
        (hulim_int_Ioc (z + 1) hz1) Set.left_mem_uIcc
      rwa [Set.uIcc_of_le hz1] at h
    have hcont_eq : ContinuousOn ulim (Icc 0 (z + 1)) :=
      (continuousOn_const.add (continuousOn_const.mul hcont_Icc)).congr
        fun y hy ↦ hvolterra y hy.1
    have hmem_nhds : Icc (0 : ℝ) (z + 1) ∈ 𝓝[Ici (0 : ℝ)] z := by
      rw [mem_nhdsWithin]
      exact ⟨Iio (z + 1), isOpen_Iio, lt_add_one z, fun y ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1.le⟩⟩
    exact (hcont_eq z ⟨hz, by linarith⟩).mono_of_mem_nhdsWithin hmem_nhds
  have hulim_eq : ∀ z ≥ (0 : ℝ), ulim z = c₀ * Real.exp (δlim * z) := by
    let g : ℝ → ℝ := fun y ↦ Real.exp (-δlim * y) * ulim y
    have hg_deriv : ∀ y ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) y := by
      intro y hy
      have hIcc_cont : ContinuousOn ulim (Icc 0 (y + 1)) := hulim_cont.mono fun x hx ↦ hx.1
      have _ : Fact (y ∈ Icc (0 : ℝ) (y + 1)) := ⟨⟨hy, by linarith⟩⟩
      have hd_prim_Icc : HasDerivWithinAt (fun s : ℝ ↦ ∫ x in (0 : ℝ)..s, ulim x)
          (ulim y) (Icc 0 (y + 1)) y :=
        intervalIntegral.integral_hasDerivWithinAt_right (hulim_int_Ioc y hy)
          (hIcc_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y)
          (hIcc_cont y ⟨hy, by linarith⟩)
      have hd_prim : HasDerivWithinAt (fun s : ℝ ↦ ∫ x in (0 : ℝ)..s, ulim x)
          (ulim y) (Ici 0) y := by
        refine hd_prim_Icc.mono_of_mem_nhdsWithin ?_
        rw [mem_nhdsWithin]
        exact ⟨Iio (y + 1), isOpen_Iio, lt_add_one y, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩
      have hd_u : HasDerivWithinAt ulim (δlim * ulim y) (Ici 0) y :=
        ((hd_prim.const_mul δlim).const_add c₀).congr (fun s hs ↦ hvolterra s hs) (hvolterra y hy)
      have hd_exp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-δlim * s))
          (-δlim * Real.exp (-δlim * y)) (Ici 0) y := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -δlim * s) (-δlim) y := by
          simpa using (hasDerivAt_id y).const_mul (-δlim)
        exact (h1.exp.congr_deriv (by ring)).hasDerivWithinAt
      exact (hd_exp.mul hd_u).congr_deriv (by ring)
    have hg_const : ∀ z ∈ Ici (0 : ℝ), g z = g 0 := fun z hz ↦
      (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun y hy ↦ (hg_deriv y hy).differentiableWithinAt)
        (fun y hy ↦ by
          rw [(hg_deriv y hy).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 y hy)]; ext; simp)
        hz self_mem_Ici
    intro z hz
    have hgz := hg_const z hz
    have hu0 : ulim 0 = c₀ := by simpa using hvolterra 0 le_rfl
    dsimp only [g] at hgz
    rw [mul_zero, Real.exp_zero, one_mul, hu0] at hgz
    calc ulim z = Real.exp (δlim * z) * (Real.exp (-δlim * z) * ulim z) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ = c₀ * Real.exp (δlim * z) := by rw [hgz, mul_comm]
  have hδlim_eq : δlim = (ω + η)⁻¹ *
      (δlim ^ 2 + ∫ x in Ioi (0 : ℝ), Real.exp (-η * x) * ulim x * matrixExpDensity α T t x) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ c₀ * (Real.exp (-Φq * x) *
        (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_matrixExp_Ioi α hT t hΦnn).const_mul c₀
    have hlim_int : Tendsto (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ),
        Real.exp (-η * x) * (uvIterPair σ d lam q α T (n + 1)).2 x * matrixExpDensity α T t x)
        atTop (𝓝 (∫ x in Ioi (0 : ℝ), Real.exp (-η * x) * ulim x * matrixExpDensity α T t x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ c₀ * (Real.exp (-Φq * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)))) ?_ hdom ?_ ?_
      · exact fun n ↦
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
            (continuous_uvIterPair_snd σ d lam q α T (n + 1)).aestronglyMeasurable).mul
            (measurable_matrixExpDensity α T t).aestronglyMeasurable
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          ((hbd (n + 1)).2.2 x hx.le).1) (hrep.density_nonneg x)),
          matrixExpDensity_of_pos α T t hx]
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((hbd (n + 1)).2.2 x hx.le).2 (Real.exp_pos (-η * x)).le)
          ((isMatrixExponentialRep_iff.mp hrep).2.1 x hx)
        refine h2.trans_eq ?_
        have hexp : Real.exp (-η * x) * Real.exp (δinf * x) = Real.exp (-Φq * x) := by
          rw [← Real.exp_add]; congr 1; dsimp [δinf]; ring
        calc Real.exp (-η * x) * (c₀ * Real.exp (δinf * x)) *
              (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))
            = c₀ * ((Real.exp (-η * x) * Real.exp (δinf * x)) *
              (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))) := by ring
          _ = c₀ * (Real.exp (-Φq * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))) := by rw [hexp]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
        exact ((tendsto_const_nhds.mul ((hu_tend x hx.le).comp (tendsto_add_atTop_nat 1))).mul
          tendsto_const_nhds)
    have hstep_tend : Tendsto (fun n : ℕ ↦ (uvIterPair σ d lam q α T (n + 1)).1) atTop
        (𝓝 ((ω + η)⁻¹ * (δlim ^ 2 +
          ∫ x in Ioi (0 : ℝ), Real.exp (-η * x) * ulim x * matrixExpDensity α T t x))) :=
      tendsto_const_nhds.mul ((hδ_tend.pow 2).add hlim_int)
    exact tendsto_nhds_unique (hδ_tend.comp (tendsto_add_atTop_nat 1)) hstep_tend
  set θstar := η - δlim
  have hΦ_le_θstar : Φq ≤ θstar := by dsimp [θstar, δinf] at *; linarith
  have hθstar_nn : 0 ≤ θstar := hΦnn.trans hΦ_le_θstar
  have hint_θstar : ∫ x in Ioi (0 : ℝ),
      Real.exp (-η * x) * ulim x * matrixExpDensity α T t x = c₀ * matrixExpLST α T t θstar := by
    rw [← integral_Ioi_exp_neg_mul_matrixExp α hT t hθstar_nn, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [hulim_eq x hx.le, matrixExpDensity_of_pos α T t hx]
    have hexp : Real.exp (-η * x) * Real.exp (δlim * x) = Real.exp (-θstar * x) := by
      rw [← Real.exp_add]; congr 1; dsimp [θstar]; ring
    calc Real.exp (-η * x) * (c₀ * Real.exp (δlim * x)) *
          (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))
        = c₀ * ((Real.exp (-η * x) * Real.exp (δlim * x)) *
          (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))) := by ring
      _ = c₀ * (Real.exp (-θstar * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))) := by rw [hexp]
  have hψ_θstar : meLaplaceExponent d σ lam α T t θstar = q := by
    rw [hint_θstar] at hδlim_eq
    have hωη_ne : ω + η ≠ 0 := (add_pos hωpos hηpos).ne'
    have hmul_eq : (ω + η) * δlim = δlim ^ 2 + c₀ * matrixExpLST α T t θstar := by
      have h1 := congr_arg ((ω + η) * ·) hδlim_eq
      rwa [← mul_assoc, mul_inv_cancel₀ hωη_ne, one_mul] at h1
    have hsplit := meLaplaceExponent_sub_eq_wh d hσ.ne' hlq.le α T t θstar
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    have hδ_eq : δlim = η - θstar := by dsimp [θstar]; ring
    rw [hδ_eq] at hmul_eq
    have hlam_eq : (2 * lam / σ ^ 2) * matrixExpLST α T t θstar = (η - θstar) * (ω + θstar) := by
      dsimp only [c₀] at hmul_eq; linarith
    have hlam_eq' : lam * matrixExpLST α T t θstar =
        (1 / 2) * σ ^ 2 * (η - θstar) * (ω + θstar) := by
      field_simp [hσ2] at hlam_eq; linarith
    linarith
  have hθstar_eq : θstar = Φq := by
    refine le_antisymm ?_ hΦ_le_θstar
    by_contra hlt
    push Not at hlt
    have hgt := psi_gt_of_gt_laplaceRightInverse
      (IsMatrixExponentialRep.meLaplaceExponent_zero hrep d σ lam)
      (tendsto_meLaplaceExponent_atTop (Or.inr hσ.ne') lam α T t) hq hlt
    linarith
  have hδlim_eq_inf : δlim = δinf := by dsimp [θstar, δinf] at *; linarith
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rwa [hδlim_eq_inf] at hδ_tend
  · have huz := hu_tend z hz
    rwa [hulim_eq z hz, hδlim_eq_inf] at huz

/-- Convergence of the scalar Sylvester iterate `a_n → uvALim` (`eq:a_recursion`). -/
theorem tendsto_uvABIter_fst {d σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    Tendsto (fun n : ℕ ↦ (uvABIter σ d lam q α T n).1) atTop (𝓝 (uvALim d σ lam q α T)) := by
  have hcorr := uvABIter_eq_uvIterPair d hσ hlam hq hME
  have htend := (uvIterPair_tendsto d hσ hlam hq hME).1
  have hlim_eq : whOmega σ d lam q -
      (whEta σ d lam q -
        laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q) =
      uvALim d σ lam q α T := by
    rw [uvALim_def]
    linarith [whOmega_sub_whEta hσ.ne' d lam q]
  rw [← hlim_eq]
  have heq : (fun n : ℕ ↦ (uvABIter σ d lam q α T n).1) =
      fun n : ℕ ↦ whOmega σ d lam q - (uvIterPair σ d lam q α T n).1 := by
    ext n; exact (hcorr n).1
  rw [heq]
  exact tendsto_const_nhds.sub htend

/-- Convergence of the vector Sylvester iterate `b_n → uvBLim` (`eq:b_recursion`). -/
theorem tendsto_uvABIter_snd {d σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    Tendsto (fun n : ℕ ↦ (uvABIter σ d lam q α T n).2) atTop (𝓝 (uvBLim d σ lam q α T)) := by
  have hrep := isMatrixExponentialRep_of_std hME
  have hT := isHurwitzStable_of_std hME
  have hbd := uvIterPair_bounds d hσ hlam hq hME
  have hcorr := uvABIter_eq_uvIterPair d hσ hlam hq hME
  have htend_u := (uvIterPair_tendsto d hσ hlam hq hME).2
  set t := -(T *ᵥ (1 : ι → ℝ))
  set Φq := laplaceRightInverse (meLaplaceExponent d σ lam α T t) q
  set η := whEta σ d lam q
  set c₀ := 2 * lam / σ ^ 2
  have hΦnn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inr hσ.ne') lam hrep hq
  rw [tendsto_pi_nhds]
  intro j
  obtain ⟨K, γ, _, hγ, hv_bound⟩ := vecMul_exp_bound hT α
  let C : ℝ := c₀ * (∑ i : ι, |α i|) * K
  have hdom : IntegrableOn (fun z : ℝ ↦ C * Real.exp (-γ * z)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0).const_mul C
  have hlim_j : Tendsto (fun n : ℕ ↦ ∫ z in Ioi (0 : ℝ),
        Real.exp (-η * z) * (uvIterPair σ d lam q α T n).2 z *
          (α ᵥ* NormedSpace.exp (z • T)) j)
      atTop (𝓝 (∫ z in Ioi (0 : ℝ),
        Real.exp (-η * z) * (c₀ * Real.exp ((η - Φq) * z)) *
          (α ᵥ* NormedSpace.exp (z • T)) j)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ C * Real.exp (-γ * z)) ?_ hdom ?_ ?_
    · intro n
      let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
      have hcont_v : Continuous (fun z : ℝ ↦ (α ᵥ* NormedSpace.exp (z • T)) j) :=
        (continuous_apply j).comp
          (continuous_const.matrix_vecMul
            (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)))
      exact ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        (continuous_uvIterPair_snd σ d lam q α T n).aestronglyMeasurable).mul
        hcont_v.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      have hqu := exp_neg_mul_u_le hΦnn hz.le (show 0 ≤ c₀ by positivity) ((hbd n).2.2 z hz.le).2
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le ((hbd n).2.2 z hz.le).1)]
      calc Real.exp (-η * z) * (uvIterPair σ d lam q α T n).2 z *
            |(α ᵥ* NormedSpace.exp (z • T)) j|
          ≤ c₀ * ((∑ i : ι, |α i|) * K * Real.exp (-γ * z)) :=
            mul_le_mul hqu (hv_bound z hz.le j) (abs_nonneg _) (by positivity)
        _ = C * Real.exp (-γ * z) := by dsimp [C]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      exact (tendsto_const_nhds.mul (htend_u z hz.le)).mul tendsto_const_nhds
  have hval_b : ∫ z in Ioi (0 : ℝ),
      Real.exp (-η * z) * (c₀ * Real.exp ((η - Φq) * z)) * (α ᵥ* NormedSpace.exp (z • T)) j =
      uvBLim d σ lam q α T j := by
    rw [uvBLim_apply, vecMul_resolvent_eq_integral hT α hΦnn j, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    have hexp : Real.exp (-η * z) * Real.exp ((η - Φq) * z) = Real.exp (-Φq * z) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-η * z) * (c₀ * Real.exp ((η - Φq) * z)) * (α ᵥ* NormedSpace.exp (z • T)) j
        = c₀ * ((Real.exp (-η * z) * Real.exp ((η - Φq) * z)) *
            (α ᵥ* NormedSpace.exp (z • T)) j) := by ring
      _ = c₀ * (Real.exp (-Φq * z) * (α ᵥ* NormedSpace.exp (z • T)) j) := by rw [hexp]
  have heq : (fun n : ℕ ↦ (uvABIter σ d lam q α T n).2 j) =
      fun n : ℕ ↦ ∫ z in Ioi (0 : ℝ),
        Real.exp (-η * z) * (uvIterPair σ d lam q α T n).2 z *
          (α ᵥ* NormedSpace.exp (z • T)) j := by
    ext n; exact (hcorr n).2 j
  rw [heq, ← hval_b]
  exact hlim_j

end RecursiveConvergence

end Papers.arxiv_2604_08889
