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

public import Papers.arxiv_2604_08889.Defs
public import Papers.arxiv_2604_08889.OrbitRAP

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.Metzler
import PaperLib.Probability.LevyProcess.ScaleFunction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Bounded Variation Riccati Limit and Recursive Convergence

This module establishes the algebraic Riccati equation `(2.11)` (`eq:Psi_bv`) and convergence of
the recursive scheme `(2.12)` (`eq:iteration_bv1`) in Section 5.2 of Angtuncio Hernández and
Peralta, *Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes with
Rational Jumps* (`arXiv:2604.08889v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_08889.bvPsiLim`: limiting Riccati vector `Ψ = (λ / d) α (Φ_q I - T)⁻¹`.
* `Papers.arxiv_2604_08889.bvGenerator_eq`: explicit outer-product identity
  `bvGenerator T ψ = T + (-T 1) ψᵀ`.
* `Papers.arxiv_2604_08889.matrixExpLST_pos`, `bvPsiLim_dotProduct_t`, `bvPsiLim_lt_mu`:
  positivity of the Laplace–Stieltjes transform, scalar identity `Ψ ⬝ᵥ t = (λ + q) / d - Φ_q`,
  and strict bound `Φ_q < (λ + q) / d`.
* `Papers.arxiv_2604_08889.bvPsiLim_riccati`, `bvPsiLim_isRiccatiSolution`: exact Riccati
  equation `(2.11)` in vector and RAP matrix forms.
* `Papers.arxiv_2604_08889.tendsto_bvPsiIter`: convergence `Ψ_n → Ψ` of the recursive scheme
  `(2.12)` via its nonnegative scalar Volterra kernel representation.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2604_08889

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 0. Helpers Recovering Non-Exposed `OrbitRAP` Bounded-Variation Formulas -/

section OrbitRAPHelpers

omit [Fintype ι] [DecidableEq ι] in
private lemma bvDPlusMinus_zero_alpha [Finite ι] {d : ℝ} (hd : d ≠ 0) (lam : ℝ) :
    bvDPlusMinus d lam (0 : ι → ℝ) = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  have hric : IsRiccatiSolution (bvCPlus d lam 0) (0 : Matrix ι ι ℝ)
      (bvDPlusMinus d lam (0 : ι → ℝ)) (bvDMinusPlus (0 : Matrix ι ι ℝ))
      (Matrix.of fun (_ : Unit) (_ : ι) ↦ (0 : ℝ)) :=
    (isRiccatiSolution_bv_iff hd (0 : ι → ℝ) (0 : Matrix ι ι ℝ) (0 : ι → ℝ)).mpr (by simp)
  rw [isRiccatiSolution_iff] at hric
  have h0 : (Matrix.of fun (_ : Unit) (_ : ι) ↦ (0 : ℝ)) = 0 := by ext _ _; simp
  rw [h0] at hric
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_zero] at hric
  exact neg_eq_zero.mp hric.symm

private lemma bvCPlus_eq {d : ℝ} (hd : d ≠ 0) (lam q : ℝ) :
    bvCPlus d lam q = (-((lam + q) / d)) • (1 : Matrix Unit Unit ℝ) := by
  let μ : ℝ := (lam + q) / d
  let T₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![μ, -μ], ![0, 0]]
  let ψ₁ : Fin 2 → ℝ := ![1, -1]
  have hT₀1 : T₀ *ᵥ (1 : Fin 2 → ℝ) = 0 := by
    ext i; fin_cases i <;> simp [T₀, Matrix.mulVec, dotProduct]
  have hric : ∀ s : ℝ,
      bvCPlus d lam q * (Matrix.of fun (_ : Unit) j ↦ (s • ψ₁) j) +
        (Matrix.of fun (_ : Unit) j ↦ (s • ψ₁) j) * T₀ =
      -((Matrix.of fun (_ : Unit) j ↦ (s • ψ₁) j) * bvDMinusPlus T₀ *
        (Matrix.of fun (_ : Unit) j ↦ (s • ψ₁) j)) := by
    intro s
    have hr : IsRiccatiSolution (bvCPlus d lam q) T₀ (bvDPlusMinus d lam (0 : Fin 2 → ℝ))
        (bvDMinusPlus T₀) (Matrix.of fun (_ : Unit) j ↦ (s • ψ₁) j) := by
      rw [isRiccatiSolution_bv_iff hd]
      ext j
      have hdT₀ : d • T₀ = Matrix.of ![![lam + q, -(lam + q)], ![0, 0]] := by
        ext i k; fin_cases i <;> fin_cases k <;> simp [T₀, μ, mul_div_cancel₀ _ hd]
      rw [hT₀1, neg_zero, hdT₀]
      fin_cases j <;> simp [ψ₁, Matrix.vecMul, dotProduct]
    rw [isRiccatiSolution_iff, bvDPlusMinus_zero_alpha hd lam, neg_zero, zero_sub] at hr
    exact hr
  let Ψ₁ : Matrix Unit (Fin 2) ℝ := Matrix.of fun (_ : Unit) j ↦ ψ₁ j
  have hpos : bvCPlus d lam q * Ψ₁ + Ψ₁ * T₀ = -(Ψ₁ * bvDMinusPlus T₀ * Ψ₁) := by
    simpa [Ψ₁] using hric 1
  have hneg_mat : (Matrix.of fun (_ : Unit) j ↦ ((-1 : ℝ) • ψ₁) j) = -Ψ₁ := by
    ext _ j; simp [Ψ₁]
  have hneg : -(bvCPlus d lam q * Ψ₁ + Ψ₁ * T₀) = -(Ψ₁ * bvDMinusPlus T₀ * Ψ₁) := by
    have h := hric (-1)
    rw [hneg_mat, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.neg_mul] at h
    rw [neg_add]
    exact h
  have hsum0 : bvCPlus d lam q * Ψ₁ + Ψ₁ * T₀ = 0 := by
    have heq : bvCPlus d lam q * Ψ₁ + Ψ₁ * T₀ = -(bvCPlus d lam q * Ψ₁ + Ψ₁ * T₀) :=
      hpos.trans hneg.symm
    ext i j
    have hij := congr_fun (congr_fun heq i) j
    simp only [Matrix.neg_apply] at hij
    simp only [Matrix.zero_apply]
    linarith
  have h00 := congr_fun (congr_fun hsum0 ()) 0
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Fintype.univ_punit,
    Finset.sum_singleton, Fin.sum_univ_two, Ψ₁, ψ₁, T₀, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h00
  ext i j
  cases i; cases j
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
  linarith

omit [DecidableEq ι] in
private lemma bvDMinusPlus_zero : bvDMinusPlus (0 : Matrix ι ι ℝ) = 0 := by
  classical
  ext i₀ u
  cases u
  let ψ : ι → ℝ := Pi.single i₀ 1
  have hric : IsRiccatiSolution (bvCPlus 1 0 0) (0 : Matrix ι ι ℝ)
      (bvDPlusMinus 1 0 (0 : ι → ℝ)) (bvDMinusPlus (0 : Matrix ι ι ℝ))
      (Matrix.of fun (_ : Unit) j ↦ ψ j) :=
    (isRiccatiSolution_bv_iff one_ne_zero (0 : ι → ℝ) (0 : Matrix ι ι ℝ) ψ).mpr (by simp)
  rw [isRiccatiSolution_iff, bvCPlus_eq one_ne_zero 0 0, bvDPlusMinus_zero_alpha one_ne_zero 0]
    at hric
  have h := congr_fun (congr_fun hric ()) i₀
  simpa [ψ, Matrix.mul_apply, Pi.single_apply] using h

omit [Fintype ι] [DecidableEq ι] in
private lemma bvDPlusMinus_eq [Finite ι] {d : ℝ} (hd : d ≠ 0) (lam : ℝ) (α : ι → ℝ) :
    bvDPlusMinus d lam α = Matrix.of fun (_ : Unit) j ↦ (lam / d) * α j := by
  classical
  let _ := Fintype.ofFinite ι
  have hric : IsRiccatiSolution (bvCPlus d lam (d - lam)) (0 : Matrix ι ι ℝ)
      (bvDPlusMinus d lam α) (bvDMinusPlus (0 : Matrix ι ι ℝ))
      (Matrix.of fun (_ : Unit) j ↦ ((lam / d) • α) j) := by
    rw [isRiccatiSolution_bv_iff hd]
    have hvmv : Matrix.vecMulVec (0 : ι → ℝ) ((lam / d) • α) = 0 := by
      ext _ _; simp [Matrix.vecMulVec_apply]
    ext j
    simp only [Matrix.zero_mulVec, neg_zero, hvmv, smul_zero, sub_zero, Matrix.vecMul_smul,
      Matrix.vecMul_one, Pi.smul_apply, smul_eq_mul]
    field_simp [hd]
    ring
  rw [isRiccatiSolution_iff, bvCPlus_eq hd lam (d - lam), bvDMinusPlus_zero] at hric
  have h1 : (lam + (d - lam)) / d = 1 := by field_simp [hd]; ring
  rw [h1] at hric
  ext u j
  cases u
  have h := congr_fun (congr_fun hric ()) j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
    Fintype.univ_punit, Finset.sum_singleton, Matrix.zero_apply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.sub_apply, Matrix.neg_apply, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, mul_one, add_zero, sub_zero] at h
  simp only [Matrix.of_apply]
  linarith

omit [DecidableEq ι] in
private lemma bvDMinusPlus_eq (T : Matrix ι ι ℝ) :
    bvDMinusPlus T = Matrix.of fun i (_ : Unit) ↦ (-(T *ᵥ (1 : ι → ℝ))) i := by
  classical
  ext i₀ u
  cases u
  let ψ : ι → ℝ := Pi.single i₀ 1
  let α : ι → ℝ :=
    ψ ᵥ* ((1 : ℝ) • (1 : Matrix ι ι ℝ) - (1 : ℝ) • T -
      (1 : ℝ) • Matrix.vecMulVec (-(T *ᵥ (1 : ι → ℝ))) ψ)
  have hric : IsRiccatiSolution (bvCPlus 1 1 0) T (bvDPlusMinus 1 1 α) (bvDMinusPlus T)
      (Matrix.of fun (_ : Unit) j ↦ ψ j) :=
    (isRiccatiSolution_bv_iff one_ne_zero α T ψ).mpr (by simp [α])
  rw [isRiccatiSolution_iff, bvCPlus_eq one_ne_zero 1 0, bvDPlusMinus_eq one_ne_zero 1 α] at hric
  have h := congr_fun (congr_fun hric ()) i₀
  have hα : α i₀ = 1 - T i₀ i₀ - (-(T *ᵥ (1 : ι → ℝ))) i₀ := by
    simp [α, ψ, Matrix.vecMulVec_apply]
  simp only [add_zero, div_one, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fintype.univ_punit,
    Finset.sum_singleton, ↓reduceIte, smul_eq_mul, mul_one, one_mul, ψ, Pi.single_apply,
    ite_mul, zero_mul, Finset.mem_univ, Finset.sum_ite_eq', hα] at h
  simp only [Matrix.of_apply]
  linarith

omit [DecidableEq ι] in
/-- Explicit outer-product formula `bvGenerator T ψ = T + (-T 1) ψᵀ`. -/
theorem bvGenerator_eq (T : Matrix ι ι ℝ) (ψ : ι → ℝ) :
    bvGenerator T ψ = T + Matrix.vecMulVec (-(T *ᵥ (1 : ι → ℝ))) ψ := by
  ext i j
  rw [← bvDownwardRecordGenerator_eq, downwardRecordGenerator_apply, bvDMinusPlus_eq]
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

private lemma bvPsiIter_eq {d lam q : ℝ} (hd : d ≠ 0) (α : ι → ℝ) (T : Matrix ι ι ℝ)
    (hU : IsUnit (((lam + q) / d) • (1 : Matrix ι ι ℝ) - T)) :
    bvPsiIter d lam q α T 0 = 0 ∧
      ∀ n : ℕ,
        bvPsiIter d lam q α T (n + 1) =
          (((lam / d) • α +
            (bvPsiIter d lam q α T n ⬝ᵥ (-(T *ᵥ (1 : ι → ℝ)))) • bvPsiIter d lam q α T n) ᵥ*
            (((lam + q) / d) • (1 : Matrix ι ι ℝ) - T)⁻¹) := by
  have hsyl : IsSylvesterSeq (bvCPlus d lam q) T (bvDPlusMinus d lam α) (bvDMinusPlus T)
      (fun n ↦ Matrix.of fun (_ : Unit) j ↦ bvPsiIter d lam q α T n j) :=
    (isSylvesterSeq_bv_iff hd α T hU _).mpr fun _ ↦ rfl
  rw [isSylvesterSeq_iff] at hsyl
  refine ⟨by ext j; exact congr_fun (congr_fun hsyl.1 ()) j, fun n ↦ ?_⟩
  have hn := hsyl.2 n
  rw [bvCPlus_eq hd lam q, bvDPlusMinus_eq hd lam α, bvDMinusPlus_eq T] at hn
  have hmul :
      bvPsiIter d lam q α T (n + 1) ᵥ* (((lam + q) / d) • (1 : Matrix ι ι ℝ) - T) =
        (lam / d) • α +
          (bvPsiIter d lam q α T n ⬝ᵥ (-(T *ᵥ (1 : ι → ℝ)))) • bvPsiIter d lam q α T n := by
    ext j
    have hj := congr_fun (congr_fun hn ()) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fintype.univ_punit,
      Finset.sum_singleton, ↓reduceIte, smul_eq_mul, mul_one] at hj
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct]
    have hsum : ∑ x : ι, (∑ x_1 : ι, bvPsiIter d lam q α T n x_1 * (-(T *ᵥ 1)) x_1) *
        bvPsiIter d lam q α T n j = _ := rfl
    have hrew : (∑ i : ι, bvPsiIter d lam q α T n i * (-(T *ᵥ (1 : ι → ℝ))) i) *
        bvPsiIter d lam q α T n j =
        ∑ i : ι, bvPsiIter d lam q α T n i * (-(T *ᵥ (1 : ι → ℝ))) i *
          bvPsiIter d lam q α T n j := by
      rw [Finset.sum_mul]
    simp only [Finset.sum_mul] at hj
    linarith
  have hdet : IsUnit (((lam + q) / d) • (1 : Matrix ι ι ℝ) - T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hU
  calc bvPsiIter d lam q α T (n + 1)
      = (bvPsiIter d lam q α T (n + 1) ᵥ* (((lam + q) / d) • (1 : Matrix ι ι ℝ) - T)) ᵥ*
          (((lam + q) / d) • (1 : Matrix ι ι ℝ) - T)⁻¹ := by
          rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
    _ = _ := by rw [hmul]

end OrbitRAPHelpers

/-! ### 1. Limiting Riccati Vector and Algebraic Identities -/

section RiccatiAlgebra

/-- Limiting Riccati vector `Ψ = (λ / d) α (Φ_q I - T)⁻¹` for the bounded-variation case
(`σ = 0`, `d > 0`). -/
def bvPsiLim (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) : ι → ℝ :=
  (lam / d) •
    (α ᵥ*
      (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q •
        (1 : Matrix ι ι ℝ) - T)⁻¹)

theorem bvPsiLim_def (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    bvPsiLim d lam q α T =
      (lam / d) •
        (α ᵥ*
          (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q •
            (1 : Matrix ι ι ℝ) - T)⁻¹) := by rfl

private lemma isMatrixExponentialRep_neg_mulVec_one {α : ι → ℝ} {T : Matrix ι ι ℝ}
    (hME : IsStandardizedMatrixExponentialRep α T) :
    IsMatrixExponentialRep α T (-(T *ᵥ (1 : ι → ℝ))) := by
  have ht : -(T *ᵥ (1 : ι → ℝ)) = -T *ᵥ (fun _ ↦ (1 : ℝ)) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  exact ht ▸ hME.isMatrixExponentialRep

private lemma bvPsiLim_dotProduct_vec (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (v : ι → ℝ) :
    bvPsiLim d lam q α T ⬝ᵥ v =
      (lam / d) *
        matrixExpLST α T v
          (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q) := by
  rw [bvPsiLim_def, smul_dotProduct, smul_eq_mul, ← Matrix.dotProduct_mulVec, matrixExpLST_apply]

/-- Strict positivity of the matrix-exponential Laplace–Stieltjes transform `L(θ) > 0` for
`θ ≥ 0`. -/
theorem matrixExpLST_pos {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (h : IsMatrixExponentialRep α T t) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 < matrixExpLST α T t θ := by
  have heq : matrixExpLST α T t θ =
      ∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * matrixExpDensity α T t x := by
    rw [← integral_Ioi_exp_neg_mul_matrixExp α h.isHurwitzStable t hθ]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [matrixExpDensity_of_pos α T t hx]
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-θ * x) * matrixExpDensity α T t x) (Ioi 0) :=
    (integrableOn_exp_neg_mul_matrixExp_Ioi α h.isHurwitzStable t hθ).congr_fun
      (fun x hx ↦ by rw [matrixExpDensity_of_pos α T t hx]) measurableSet_Ioi
  have hnn : ∀ x : ℝ, 0 ≤ Real.exp (-θ * x) * matrixExpDensity α T t x := fun x ↦
    mul_nonneg (Real.exp_nonneg _) (h.density_nonneg x)
  rw [heq]
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hnn x) fun hzero ↦ ?_
  have hae : (fun x : ℝ ↦ Real.exp (-θ * x) * matrixExpDensity α T t x) =ᵐ[volume.restrict (Ioi 0)]
      0 :=
    (integral_eq_zero_iff_of_nonneg hnn hint).mp hzero.symm
  have hae_dens : matrixExpDensity α T t =ᵐ[volume.restrict (Ioi 0)] 0 := by
    filter_upwards [hae] with x hx
    exact (mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne'
  have hint0 : ∫ x in Ioi (0 : ℝ), matrixExpDensity α T t x = 0 := by
    rw [integral_congr_ae hae_dens]; simp
  linarith [h.integral_density_Ioi]

/-- Exact scalar identity `Ψ ⬝ᵥ t = (λ + q) / d - Φ_q`. -/
theorem bvPsiLim_dotProduct_t {d lam q : ℝ} (hd : 0 < d) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    bvPsiLim d lam q α T ⬝ᵥ (-(T *ᵥ (1 : ι → ℝ))) =
      (lam + q) / d -
        laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q := by
  let t : ι → ℝ := -(T *ᵥ (1 : ι → ℝ))
  let Φq := laplaceRightInverse (meLaplaceExponent d 0 lam α T t) q
  have hME' := isMatrixExponentialRep_neg_mulVec_one hME
  have hroot : d * Φq + lam * (matrixExpLST α T t Φq - 1) = q := by
    simpa [meLaplaceExponent_apply] using
      meLaplaceExponent_laplaceRightInverse_eq (Or.inl ⟨rfl, hd⟩) lam hME' hq
  rw [bvPsiLim_dotProduct_vec]
  have hdne : d ≠ 0 := hd.ne'
  field_simp [hdne]
  linarith

/-- Strict inequality `Φ_q < (λ + q) / d` in the bounded-variation case (`d > 0`, `λ > 0`). -/
theorem bvPsiLim_lt_mu {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q <
      (lam + q) / d := by
  let t : ι → ℝ := -(T *ᵥ (1 : ι → ℝ))
  let Φq := laplaceRightInverse (meLaplaceExponent d 0 lam α T t) q
  have hME' := isMatrixExponentialRep_neg_mulVec_one hME
  have hΦ_nn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inl ⟨rfl, hd⟩) lam hME' hq
  have hpos : 0 < bvPsiLim d lam q α T ⬝ᵥ t := by
    rw [bvPsiLim_dotProduct_vec]
    exact mul_pos (div_pos hlam hd) (matrixExpLST_pos hME' hΦ_nn)
  have hdot := bvPsiLim_dotProduct_t (lam := lam) hd hq hME
  linarith

omit [DecidableEq ι] in
private lemma vecMul_vecMulVec (u v w : ι → ℝ) :
    u ᵥ* Matrix.vecMulVec v w = (u ⬝ᵥ v) • w := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, mul_assoc]

/-- Exact Riccati equation `(2.7)` (`eq:Psi_bv`):
`Ψ ᵥ* ((λ + q) I - d T - d t Ψ) = λ α`. -/
theorem bvPsiLim_riccati {d lam q : ℝ} (hd : 0 < d) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    bvPsiLim d lam q α T ᵥ*
        ((lam + q) • (1 : Matrix ι ι ℝ) - d • T -
          d • Matrix.vecMulVec (-(T *ᵥ (1 : ι → ℝ))) (bvPsiLim d lam q α T)) =
      lam • α := by
  let t : ι → ℝ := -(T *ᵥ (1 : ι → ℝ))
  let Φq := laplaceRightInverse (meLaplaceExponent d 0 lam α T t) q
  let Ψ := bvPsiLim d lam q α T
  have hME' := isMatrixExponentialRep_neg_mulVec_one hME
  have hΦ_nn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inl ⟨rfl, hd⟩) lam hME' hq
  have hdet : IsUnit (Φq • (1 : Matrix ι ι ℝ) - T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hME'.isHurwitzStable.isUnit_smul_one_sub hΦ_nn)
  have hΨ_mul : Ψ ᵥ* (Φq • (1 : Matrix ι ι ℝ) - T) = (lam / d) • α := by
    dsimp only [Ψ]
    rw [bvPsiLim_def, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
  have hdne : d ≠ 0 := hd.ne'
  rw [Matrix.vecMul_sub, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_smul,
    Matrix.vecMul_smul, Matrix.vecMul_one, vecMul_vecMulVec,
    bvPsiLim_dotProduct_t (lam := lam) hd hq hME]
  have hlin : (lam + q) • Ψ - d • (Ψ ᵥ* T) - d • (((lam + q) / d - Φq) • Ψ) =
      d • (Ψ ᵥ* (Φq • (1 : Matrix ι ι ℝ) - T)) := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one]
    ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hdne]; ring
  rw [hlin, hΨ_mul]
  ext j; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hdne]

/-- `IsRiccatiSolution` form of `(2.7)` (`eq:Psi_bv`) for the bounded-variation RAP embedding
`(5.1)`. -/
theorem bvPsiLim_isRiccatiSolution {d lam q : ℝ} (hd : 0 < d) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    IsRiccatiSolution (bvCPlus d lam q) T (bvDPlusMinus d lam α) (bvDMinusPlus T)
      (Matrix.of fun (_ : Unit) j ↦ bvPsiLim d lam q α T j) :=
  (isRiccatiSolution_bv_iff hd.ne' α T (bvPsiLim d lam q α T)).mpr
    (bvPsiLim_riccati hd hq hME)

end RiccatiAlgebra

/-! ### 2. Convergence of the Recursive Scheme `bvPsiIter n → bvPsiLim` -/

section RecursiveConvergence

private lemma integral_finset_sum' {κ : Type*} {μ : Measure ℝ} (s : Finset κ)
    {f : κ → ℝ → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    ∫ x, (∑ k ∈ s, f k x) ∂μ = ∑ k ∈ s, ∫ x, f k x ∂μ := by
  classical
  have hmain :
      Integrable (fun x ↦ ∑ k ∈ s, f k x) μ ∧
        ∫ x, (∑ k ∈ s, f k x) ∂μ = ∑ k ∈ s, ∫ x, f k x ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        have hfa := hf a (Finset.mem_insert_self a s)
        have ⟨hfs_int, hfs_eq⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
        simp only [Finset.sum_insert ha]
        exact ⟨hfa.add hfs_int, by rw [integral_add hfa hfs_int, hfs_eq]⟩
  exact hmain.2

private lemma integral_exp_mul_interval {a : ℝ} (ha : a ≠ 0) (z : ℝ) :
    ∫ x in (0 : ℝ)..z, Real.exp (a * x) = (Real.exp (a * z) - 1) / a := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ Real.exp (a * x) / a) (a := 0) (b := z)
    (fun x _ ↦ (((hasDerivAt_id x).const_mul a).exp.div_const a).congr_deriv
      (by dsimp; field_simp [ha]))
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (a * x)).intervalIntegrable 0 z)
  simpa [mul_zero, Real.exp_zero, sub_div] using hftc

private def bvKernel (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, z =>
      let μ := (lam + q) / d
      let t := -(T *ᵥ (1 : ι → ℝ))
      let s := ∫ x in Ioi (0 : ℝ), bvKernel d lam q α T n x * matrixExpDensity α T t x
      Real.exp (-μ * z) *
        (lam / d + s * ∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (μ * x))

private lemma continuous_bvKernel (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (n : ℕ) :
    Continuous (bvKernel d lam q α T n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      change Continuous fun z : ℝ ↦
        Real.exp (-((lam + q) / d) * z) *
          (lam / d +
            (∫ x in Ioi (0 : ℝ),
              bvKernel d lam q α T n x * matrixExpDensity α T (-(T *ᵥ (1 : ι → ℝ))) x) *
            ∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (((lam + q) / d) * x))
      have hprim : Continuous fun z : ℝ ↦
          ∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (((lam + q) / d) * x) :=
        intervalIntegral.continuous_primitive
          (fun a b ↦ (ih.mul (by fun_prop)).intervalIntegrable a b) 0
      fun_prop

private lemma bvKernel_succ_eq (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (n : ℕ) (z : ℝ) :
    bvKernel d lam q α T (n + 1) z =
      (lam / d) * Real.exp (-((lam + q) / d) * z) +
        (∫ x in Ioi (0 : ℝ),
          bvKernel d lam q α T n x * matrixExpDensity α T (-(T *ᵥ (1 : ι → ℝ))) x) *
        ∫ x in (0 : ℝ)..z,
          bvKernel d lam q α T n x * Real.exp (-((lam + q) / d) * (z - x)) := by
  let μ := (lam + q) / d
  have hint_eq :
      Real.exp (-μ * z) *
          (∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (μ * x)) =
        ∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (-μ * (z - x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hexp : Real.exp (-μ * z) * Real.exp (μ * x) = Real.exp (-μ * (z - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-μ * z) * (bvKernel d lam q α T n x * Real.exp (μ * x))
        = bvKernel d lam q α T n x * (Real.exp (-μ * z) * Real.exp (μ * x)) := by ring
      _ = bvKernel d lam q α T n x * Real.exp (-μ * (z - x)) := by rw [hexp]
  change Real.exp (-μ * z) * (lam / d + _ * _) = _
  rw [mul_add, mul_comm (Real.exp (-μ * z)) (lam / d), mul_left_comm (Real.exp (-μ * z)), hint_eq]

private lemma integrableOn_exp_neg_mul_density_Ioi {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (hT : T.IsHurwitzStable) {θ : ℝ} (hθ : 0 ≤ θ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-θ * x) * matrixExpDensity α T t x) (Ioi 0) :=
  (integrableOn_exp_neg_mul_matrixExp_Ioi α hT t hθ).congr_fun
    (fun x hx ↦ by rw [matrixExpDensity_of_pos α T t hx]) measurableSet_Ioi

private lemma bvKernel_bounds {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    ∀ n : ℕ,
      (∀ z ≥ 0, 0 ≤ bvKernel d lam q α T n z) ∧
      (∀ z ≥ 0, bvKernel d lam q α T n z ≤
        (lam / d) * Real.exp
          (-(laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q) * z)) ∧
      (∀ z ≥ 0, bvKernel d lam q α T n z ≤ bvKernel d lam q α T (n + 1) z) := by
  let t : ι → ℝ := -(T *ᵥ (1 : ι → ℝ))
  let Φq := laplaceRightInverse (meLaplaceExponent d 0 lam α T t) q
  let μ := (lam + q) / d
  have hME' := isMatrixExponentialRep_neg_mulVec_one hME
  have hΦ_nn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inl ⟨rfl, hd⟩) lam hME' hq
  have hμ_sub_pos : 0 < μ - Φq := sub_pos.mpr (bvPsiLim_lt_mu hd hlam hq hME)
  have hdom : IntegrableOn
      (fun x : ℝ ↦ ((lam / d) * Real.exp (-Φq * x)) * matrixExpDensity α T t x) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_neg_mul_density_Ioi (α := α) (t := t)
        hME'.isHurwitzStable hΦ_nn).const_mul (lam / d))
      (fun _ _ ↦ by ring) measurableSet_Ioi
  have hfp_s : ∫ x in Ioi (0 : ℝ),
      ((lam / d) * Real.exp (-Φq * x)) * matrixExpDensity α T t x = μ - Φq := by
    have hL : ∫ x in Ioi (0 : ℝ), Real.exp (-Φq * x) * matrixExpDensity α T t x =
        matrixExpLST α T t Φq := by
      rw [← integral_Ioi_exp_neg_mul_matrixExp α hME'.isHurwitzStable t hΦ_nn]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [matrixExpDensity_of_pos α T t hx]
    simp_rw [mul_assoc, integral_const_mul, hL]
    have hdot := bvPsiLim_dotProduct_t (lam := lam) hd hq hME
    rwa [bvPsiLim_dotProduct_vec] at hdot
  have hfp_int : ∀ z ≥ 0,
      (lam / d) * Real.exp (-μ * z) +
        (μ - Φq) * ∫ x in (0 : ℝ)..z,
          ((lam / d) * Real.exp (-Φq * x)) * Real.exp (-μ * (z - x)) =
      (lam / d) * Real.exp (-Φq * z) := by
    intro z _
    have hrewrite : ∀ x : ℝ,
        ((lam / d) * Real.exp (-Φq * x)) * Real.exp (-μ * (z - x)) =
        ((lam / d) * Real.exp (-μ * z)) * Real.exp ((μ - Φq) * x) := fun x ↦ by
      have hexp : Real.exp (-Φq * x) * Real.exp (-μ * (z - x)) =
          Real.exp (-μ * z) * Real.exp ((μ - Φq) * x) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc ((lam / d) * Real.exp (-Φq * x)) * Real.exp (-μ * (z - x))
          = (lam / d) * (Real.exp (-Φq * x) * Real.exp (-μ * (z - x))) := by ring
        _ = (lam / d) * (Real.exp (-μ * z) * Real.exp ((μ - Φq) * x)) := by rw [hexp]
        _ = ((lam / d) * Real.exp (-μ * z)) * Real.exp ((μ - Φq) * x) := by ring
    simp_rw [hrewrite, intervalIntegral.integral_const_mul,
      integral_exp_mul_interval hμ_sub_pos.ne']
    have hcancel : (μ - Φq) * (((lam / d) * Real.exp (-μ * z)) *
        ((Real.exp ((μ - Φq) * z) - 1) / (μ - Φq))) =
        (lam / d) * Real.exp (-μ * z) * (Real.exp ((μ - Φq) * z) - 1) := by
      field_simp [hμ_sub_pos.ne']
    rw [hcancel]
    have hexp : Real.exp (-μ * z) * Real.exp ((μ - Φq) * z) = Real.exp (-Φq * z) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (lam / d) * Real.exp (-μ * z) +
            (lam / d) * Real.exp (-μ * z) * (Real.exp ((μ - Φq) * z) - 1)
        = (lam / d) * (Real.exp (-μ * z) * Real.exp ((μ - Φq) * z)) := by ring
      _ = (lam / d) * Real.exp (-Φq * z) := by rw [hexp]
  have hint_p : ∀ n : ℕ,
      (∀ z ≥ 0, 0 ≤ bvKernel d lam q α T n z) →
      (∀ z ≥ 0, bvKernel d lam q α T n z ≤ (lam / d) * Real.exp (-Φq * z)) →
      IntegrableOn (fun x : ℝ ↦ bvKernel d lam q α T n x * matrixExpDensity α T t x) (Ioi 0) := by
    intro n hnn hub
    refine hdom.mono'
      ((continuous_bvKernel d lam q α T n).measurable.mul
        (measurable_matrixExpDensity α T t)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_of_nonneg (mul_nonneg (hnn x hx.le) (hME'.density_nonneg x))]
    exact mul_le_mul_of_nonneg_right (hub x hx.le) (hME'.density_nonneg x)
  intro n
  induction n with
  | zero =>
      refine ⟨fun _ _ ↦ le_rfl, fun z _ ↦ by positivity, fun z _ ↦ ?_⟩
      change 0 ≤ bvKernel d lam q α T 1 z
      rw [bvKernel_succ_eq]
      simp only [bvKernel, zero_mul, integral_zero, intervalIntegral.integral_zero, add_zero]
      positivity
  | succ n ih =>
      rcases ih with ⟨hnn, hub, hmono⟩
      have hnn1 : ∀ z ≥ 0, 0 ≤ bvKernel d lam q α T (n + 1) z :=
        fun z hz ↦ (hnn z hz).trans (hmono z hz)
      have hs_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), bvKernel d lam q α T n x * matrixExpDensity α T t x :=
        setIntegral_nonneg measurableSet_Ioi fun x hx ↦
          mul_nonneg (hnn x hx.le) (hME'.density_nonneg x)
      have hs_le : ∫ x in Ioi (0 : ℝ), bvKernel d lam q α T n x * matrixExpDensity α T t x ≤
          μ - Φq := by
        rw [← hfp_s]
        exact setIntegral_mono_on (hint_p n hnn hub) hdom measurableSet_Ioi fun x hx ↦
          mul_le_mul_of_nonneg_right (hub x hx.le) (hME'.density_nonneg x)
      have hub1 : ∀ z ≥ 0, bvKernel d lam q α T (n + 1) z ≤ (lam / d) * Real.exp (-Φq * z) := by
        intro z hz
        rw [bvKernel_succ_eq, ← hfp_int z hz]
        refine add_le_add le_rfl (mul_le_mul hs_le ?_ ?_ hμ_sub_pos.le)
        · refine intervalIntegral.integral_mono_on hz
            (((continuous_bvKernel d lam q α T n).mul (by fun_prop)).intervalIntegrable 0 z)
            ((by fun_prop : Continuous fun x : ℝ ↦
              ((lam / d) * Real.exp (-Φq * x)) * Real.exp (-μ * (z - x))).intervalIntegrable 0 z)
            fun x hx ↦ mul_le_mul_of_nonneg_right (hub x hx.1) (Real.exp_nonneg _)
        · exact intervalIntegral.integral_nonneg hz fun x hx ↦
            mul_nonneg (hnn x hx.1) (Real.exp_nonneg _)
      have hmono1 : ∀ z ≥ 0, bvKernel d lam q α T (n + 1) z ≤ bvKernel d lam q α T (n + 2) z := by
        intro z hz
        rw [bvKernel_succ_eq, bvKernel_succ_eq]
        have hs_mono :
            ∫ x in Ioi (0 : ℝ), bvKernel d lam q α T n x * matrixExpDensity α T t x ≤
              ∫ x in Ioi (0 : ℝ), bvKernel d lam q α T (n + 1) x * matrixExpDensity α T t x :=
          setIntegral_mono_on (hint_p n hnn hub) (hint_p (n + 1) hnn1 hub1) measurableSet_Ioi
            fun x hx ↦ mul_le_mul_of_nonneg_right (hmono x hx.le) (hME'.density_nonneg x)
        refine add_le_add le_rfl (mul_le_mul hs_mono ?_ ?_ (hs_nn.trans hs_mono))
        · refine intervalIntegral.integral_mono_on hz
            (((continuous_bvKernel d lam q α T n).mul (by fun_prop)).intervalIntegrable 0 z)
            (((continuous_bvKernel d lam q α T (n + 1)).mul (by fun_prop)).intervalIntegrable 0 z)
            fun x hx ↦ mul_le_mul_of_nonneg_right (hmono x hx.1) (Real.exp_nonneg _)
        · exact intervalIntegral.integral_nonneg hz fun x hx ↦
            mul_nonneg (hnn x hx.1) (Real.exp_nonneg _)
      exact ⟨hnn1, hub1, hmono1⟩

private lemma vecMul_exp_smul_bound {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable) (α : ι → ℝ) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ z : ℝ, 0 ≤ z → ∀ j : ι,
      |(α ᵥ* NormedSpace.exp (z • T)) j| ≤ C * Real.exp (-γ * z) := by
  obtain ⟨K, γ, hK, hγ, hdecay⟩ := hT.exists_l2_opNorm_exp_smul_le
  refine ⟨(∑ i : ι, |α i|) * K, γ, by positivity, hγ, fun z hz j ↦ ?_⟩
  let M := NormedSpace.exp (z • T)
  change |∑ i : ι, α i * M i j| ≤ _
  calc |∑ i : ι, α i * M i j|
      ≤ ∑ i : ι, |α i * M i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, |α i| * (K * Real.exp (-γ * z)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            ((Matrix.norm_apply_le_l2_opNorm M i j).trans (hdecay z hz)) (abs_nonneg _)
    _ = (∑ i : ι, |α i|) * K * Real.exp (-γ * z) := by
          rw [← Finset.sum_mul, mul_assoc]

private lemma vecMul_resolvent_eq_integral {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable)
    (v : ι → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (j : ι) :
    (v ᵥ* (μ • (1 : Matrix ι ι ℝ) - T)⁻¹) j =
      ∫ y in Ioi (0 : ℝ), Real.exp (-μ * y) * (v ᵥ* NormedSpace.exp (y • T)) j := by
  have h1 : (v ᵥ* (μ • (1 : Matrix ι ι ℝ) - T)⁻¹) j = matrixExpLST v T (Pi.single j 1) μ := by
    rw [matrixExpLST_apply, Matrix.dotProduct_mulVec, dotProduct_single, mul_one]
  rw [h1, ← integral_Ioi_exp_neg_mul_matrixExp v hT (Pi.single j 1) hμ]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one]

private lemma integral_Ioi_shift_sub {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    ∫ z in Ioi (0 : ℝ), (if x < z then g (z - x) else 0) = ∫ y in Ioi (0 : ℝ), g y := by
  have hind : ∀ z ∈ Ioi (0 : ℝ),
      (if x < z then g (z - x) else 0) = (Ioi x).indicator (fun z ↦ g (z - x)) z := fun z _ ↦ by
    by_cases hxz : x < z <;> simp [Set.indicator, hxz]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hx.le),
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_add_right_eq_self _ x]
  congr 1; ext y; by_cases hy : (0 : ℝ) < y <;> simp [Set.indicator, hy]

private lemma integral_Ioi_integral_Ioi_add {F : ℝ → ℝ → ℝ}
    (hcont : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2)
    (hint : Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) :
    ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), F x y =
      ∫ z in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..z, F x (z - x) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let H : ℝ × ℝ → ℝ := fun p ↦ if p.1 < p.2 then F p.1 (p.2 - p.1) else 0
  have hH_meas : Measurable H :=
    (hcont.measurable.comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_fst)).measurable).ite
      (isOpen_lt continuous_fst continuous_snd).measurableSet measurable_const
  have hH_int : Integrable H (μ₀.prod μ₀) := by
    rw [integrable_prod_iff hH_meas.aestronglyMeasurable]
    have hF_prod := (integrable_prod_iff hint.aestronglyMeasurable).mp hint
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, hF_prod.1] with x (hx : 0 < x) hx_int
      refine ⟨(hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
      have hfin : ∫⁻ z, ‖H (x, z)‖ₑ ∂μ₀ = ∫⁻ y, ‖F x y‖ₑ ∂μ₀ := by
        have h1 : ∀ z ∈ Ioi (0 : ℝ),
            ‖H (x, z)‖ₑ = (Ioi x).indicator (fun z ↦ ‖F x (z - x)‖ₑ) z := fun z _ ↦ by
          by_cases hxz : x < z <;> simp [H, Set.indicator, hxz]
        rw [setLIntegral_congr_fun measurableSet_Ioi h1, setLIntegral_indicator measurableSet_Ioi,
          Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hx.le),
          ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
          ← MeasureTheory.lintegral_add_right_eq_self _ x]
        congr 1; ext y; by_cases hy : (0 : ℝ) < y <;> simp [Set.indicator, hy]
      rw [hasFiniteIntegral_iff_eNorm, hfin]
      exact hx_int.2
    · refine hF_prod.2.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hnorm : ∀ z : ℝ, ‖H (x, z)‖ = if x < z then ‖F x (z - x)‖ else 0 := fun z ↦ by
        by_cases hxz : x < z <;> simp [H, hxz]
      simp_rw [hnorm]
      exact (integral_Ioi_shift_sub (g := fun y ↦ ‖F x y‖) hx).symm
  have hlhs : ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), F x y =
      ∫ x in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), H (x, z) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      (integral_Ioi_shift_sub (g := F x) hx).symm
  rw [hlhs, integral_integral_swap hH_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
  have hind : ∀ x ∈ Ioi (0 : ℝ), H (x, z) = (Iio z).indicator (fun x ↦ F x (z - x)) x :=
    fun x _ ↦ by by_cases hxz : x < z <;> simp [H, Set.indicator, hxz]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Iio,
    Set.Ioi_inter_Iio, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hz.le]

private lemma bvPsiIter_eq_integral {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    ∀ (n : ℕ) (j : ι),
      bvPsiIter d lam q α T n j =
        ∫ z in Ioi (0 : ℝ),
          bvKernel d lam q α T n z * (α ᵥ* NormedSpace.exp (z • T)) j := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let t : ι → ℝ := -(T *ᵥ (1 : ι → ℝ))
  let μ := (lam + q) / d
  have hME' := isMatrixExponentialRep_neg_mulVec_one hME
  have hT := hME'.isHurwitzStable
  have hμ_pos : 0 < μ := div_pos (by linarith) hd
  have hrec := bvPsiIter_eq hd.ne' α T (hT.isUnit_smul_one_sub hμ_pos.le)
  obtain ⟨C, γ, hC, hγ, hbound⟩ := vecMul_exp_smul_bound hT α
  have hΦ_nn : 0 ≤ laplaceRightInverse (meLaplaceExponent d 0 lam α T t) q :=
    meLaplaceRightInverse_nonneg (Or.inl ⟨rfl, hd⟩) lam hME' hq
  have hp_le : ∀ (n : ℕ) (z : ℝ), 0 ≤ z → bvKernel d lam q α T n z ≤ lam / d := by
    intro n z hz
    have hexp : Real.exp (-(laplaceRightInverse (meLaplaceExponent d 0 lam α T t) q) * z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    exact ((bvKernel_bounds hd hlam hq hME n).2.1 z hz).trans
      (by simpa [mul_one] using mul_le_mul_of_nonneg_left hexp (div_pos hlam hd).le)
  have hint_iter : ∀ (n : ℕ) (j : ι),
      IntegrableOn
        (fun z : ℝ ↦ bvKernel d lam q α T n z * (α ᵥ* NormedSpace.exp (z • T)) j) (Ioi 0) := by
    intro n j
    have hdom : IntegrableOn (fun z : ℝ ↦ ((lam / d) * C) * Real.exp (-γ * z)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0).const_mul ((lam / d) * C)
    have hcont : Continuous fun z : ℝ ↦
        bvKernel d lam q α T n z * (α ᵥ* NormedSpace.exp (z • T)) j :=
      (continuous_bvKernel d lam q α T n).mul
        ((continuous_apply j).comp
          (continuous_const.matrix_vecMul
            (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))))
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg ((bvKernel_bounds hd hlam hq hME n).1 z hz.le)]
    calc bvKernel d lam q α T n z * |(α ᵥ* NormedSpace.exp (z • T)) j|
        ≤ (lam / d) * (C * Real.exp (-γ * z)) :=
            mul_le_mul (hp_le n z hz.le) (hbound z hz.le j) (abs_nonneg _) (div_pos hlam hd).le
      _ = ((lam / d) * C) * Real.exp (-γ * z) := by ring
  intro n
  induction n with
  | zero => intro j; rw [hrec.1]; simp [bvKernel]
  | succ n ih =>
      intro j
      have hdot_eq : bvPsiIter d lam q α T n ⬝ᵥ t =
          ∫ x in Ioi (0 : ℝ), bvKernel d lam q α T n x * matrixExpDensity α T t x := by
        have hsum : bvPsiIter d lam q α T n ⬝ᵥ t =
            ∑ k : ι, ∫ x in Ioi (0 : ℝ),
              (bvKernel d lam q α T n x * (α ᵥ* NormedSpace.exp (x • T)) k) * t k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [ih k, integral_mul_const]
        rw [hsum, ← integral_finset_sum' _ fun k _ ↦ (hint_iter n k).mul_const (t k)]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        rw [matrixExpDensity_of_pos α T t hx, Matrix.dotProduct_mulVec]
        simp only [dotProduct, Finset.mul_sum, mul_assoc]
      have hterm1 :
          (((lam / d) • α) ᵥ* (μ • (1 : Matrix ι ι ℝ) - T)⁻¹) j =
            ∫ z in Ioi (0 : ℝ),
              ((lam / d) * Real.exp (-μ * z)) * (α ᵥ* NormedSpace.exp (z • T)) j := by
        rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul,
          vecMul_resolvent_eq_integral hT α hμ_pos.le j, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
      have hterm2 :
          (bvPsiIter d lam q α T n ᵥ* (μ • (1 : Matrix ι ι ℝ) - T)⁻¹) j =
            ∫ z in Ioi (0 : ℝ),
              (∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (-μ * (z - x))) *
                (α ᵥ* NormedSpace.exp (z • T)) j := by
        rw [vecMul_resolvent_eq_integral hT (bvPsiIter d lam q α T n) hμ_pos.le j]
        have hinner : ∀ y : ℝ,
            Real.exp (-μ * y) * (bvPsiIter d lam q α T n ᵥ* NormedSpace.exp (y • T)) j =
              ∫ x in Ioi (0 : ℝ),
                Real.exp (-μ * y) * bvKernel d lam q α T n x *
                  (α ᵥ* NormedSpace.exp ((x + y) • T)) j := by
          intro y
          have h1 : (bvPsiIter d lam q α T n ᵥ* NormedSpace.exp (y • T)) j =
              ∑ k : ι, ∫ x in Ioi (0 : ℝ),
                bvKernel d lam q α T n x * (α ᵥ* NormedSpace.exp (x • T)) k *
                  NormedSpace.exp (y • T) k j :=
            Finset.sum_congr rfl fun k _ ↦ by rw [ih k, integral_mul_const]
          rw [h1, ← integral_finset_sum' _ fun k _ ↦
              (hint_iter n k).mul_const (NormedSpace.exp (y • T) k j), ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          have hexp_add : NormedSpace.exp ((x + y) • T) =
              NormedSpace.exp (x • T) * NormedSpace.exp (y • T) := by
            rw [add_smul]
            exact NormedSpace.exp_add_of_commute (((Commute.refl T).smul_left x).smul_right y)
          have hvec : (α ᵥ* NormedSpace.exp ((x + y) • T)) j =
              ∑ k : ι, (α ᵥ* NormedSpace.exp (x • T)) k * NormedSpace.exp (y • T) k j := by
            rw [hexp_add, ← Matrix.vecMul_vecMul]; rfl
          rw [hvec, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        simp_rw [hinner]
        let F : ℝ → ℝ → ℝ := fun x y ↦
          Real.exp (-μ * y) * bvKernel d lam q α T n x * (α ᵥ* NormedSpace.exp ((x + y) • T)) j
        have hF_cont : Continuous fun q : ℝ × ℝ ↦ F q.1 q.2 :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
            ((continuous_bvKernel d lam q α T n).comp continuous_fst)).mul
            ((continuous_apply j).comp
              (continuous_const.matrix_vecMul
                (NormedSpace.exp_continuous.comp
                  ((continuous_fst.add continuous_snd).smul continuous_const))))
        have hF_int : Integrable (fun q : ℝ × ℝ ↦ F q.1 q.2)
            ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
          have hdom : Integrable
              (fun q : ℝ × ℝ ↦ (((lam / d) * C) * Real.exp (-γ * q.1)) *
                Real.exp (-(μ + γ) * q.2))
              ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
            ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0).const_mul ((lam / d) * C)).mul_prod
              (integrableOn_exp_mul_Ioi (by linarith) 0)
          refine hdom.mono' hF_cont.aestronglyMeasurable ?_
          have hae : ∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))),
              0 < q.1 ∧ 0 < q.2 := by
            rw [Measure.prod_restrict]
            exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
          filter_upwards [hae] with q ⟨hq1, hq2⟩
          rw [Real.norm_eq_abs]
          dsimp only [F]
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg ((bvKernel_bounds hd hlam hq hME n).1 q.1 hq1.le)]
          have hle := mul_le_mul
            (mul_le_mul_of_nonneg_left (hp_le n q.1 hq1.le) (Real.exp_nonneg (-μ * q.2)))
            (hbound (q.1 + q.2) (by linarith) j) (abs_nonneg _) (by positivity)
          refine hle.trans_eq ?_
          have hexp : Real.exp (-μ * q.2) * Real.exp (-γ * (q.1 + q.2)) =
              Real.exp (-γ * q.1) * Real.exp (-(μ + γ) * q.2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (-μ * q.2) * (lam / d) * (C * Real.exp (-γ * (q.1 + q.2)))
              = ((lam / d) * C) * (Real.exp (-μ * q.2) * Real.exp (-γ * (q.1 + q.2))) := by ring
            _ = (((lam / d) * C) * Real.exp (-γ * q.1)) * Real.exp (-(μ + γ) * q.2) := by
                rw [hexp]; ring
        rw [integral_integral_swap (show Integrable (Function.uncurry fun y x ↦ F x y) _ from
          hF_int.swap), integral_Ioi_integral_Ioi_add hF_cont hF_int]
        refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
        dsimp only [F]; simp_rw [add_sub_cancel]
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
      have hint1 : IntegrableOn
          (fun z : ℝ ↦ ((lam / d) * Real.exp (-μ * z)) * (α ᵥ* NormedSpace.exp (z • T)) j)
          (Ioi 0) :=
        IntegrableOn.congr_fun
          (((integrableOn_exp_neg_mul_matrixExp_Ioi α hT (Pi.single j 1) hμ_pos.le).congr_fun
            (fun z _ ↦ by rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one])
            measurableSet_Ioi).const_mul (lam / d))
          (fun _ _ ↦ by ring) measurableSet_Ioi
      have hint2 : IntegrableOn
          (fun z : ℝ ↦ (∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (-μ * (z - x))) *
            (α ᵥ* NormedSpace.exp (z • T)) j) (Ioi 0) := by
        have hdom : IntegrableOn
            (fun z : ℝ ↦ ((lam / d) * (1 / μ) * C) * Real.exp (-γ * z)) (Ioi 0) :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0).const_mul ((lam / d) * (1 / μ) * C)
        have hcont_int : Continuous fun z : ℝ ↦
            ∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (-μ * (z - x)) := by
          have heq : (fun z : ℝ ↦
              ∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (-μ * (z - x))) =
              fun z : ℝ ↦ Real.exp (-μ * z) *
                ∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (μ * x) := by
            ext z; rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun x _ ↦ ?_
            have hexp : Real.exp (-μ * z) * Real.exp (μ * x) = Real.exp (-μ * (z - x)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc bvKernel d lam q α T n x * Real.exp (-μ * (z - x))
                = bvKernel d lam q α T n x * (Real.exp (-μ * z) * Real.exp (μ * x)) := by rw [hexp]
              _ = Real.exp (-μ * z) * (bvKernel d lam q α T n x * Real.exp (μ * x)) := by ring
          rw [heq]
          exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (intervalIntegral.continuous_primitive
              (fun a b ↦ ((continuous_bvKernel d lam q α T n).mul (by fun_prop)).intervalIntegrable
                a b) 0)
        have hcont : Continuous fun z : ℝ ↦
            (∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (-μ * (z - x))) *
              (α ᵥ* NormedSpace.exp (z • T)) j :=
          hcont_int.mul ((continuous_apply j).comp
            (continuous_const.matrix_vecMul
              (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))))
        refine hdom.mono' hcont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
        rw [Real.norm_eq_abs, abs_mul]
        have hnn := (bvKernel_bounds hd hlam hq hME n).1
        have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (-μ * (z - x)) :=
          intervalIntegral.integral_nonneg hz.le fun x hx ↦
            mul_nonneg (hnn x hx.1) (Real.exp_nonneg _)
        have hint_le :
            ∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (-μ * (z - x)) ≤
              (lam / d) * (1 / μ) := by
          have h1 : ∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (-μ * (z - x)) ≤
              ∫ x in (0 : ℝ)..z, (lam / d) * Real.exp (-μ * (z - x)) :=
            intervalIntegral.integral_mono_on hz.le
              (((continuous_bvKernel d lam q α T n).mul (by fun_prop)).intervalIntegrable 0 z)
              ((by fun_prop :
                Continuous fun x : ℝ ↦ (lam / d) * Real.exp (-μ * (z - x))).intervalIntegrable 0 z)
              fun x hx ↦ mul_le_mul_of_nonneg_right (hp_le n x hx.1) (Real.exp_nonneg _)
          have h2 : ∫ x in (0 : ℝ)..z, (lam / d) * Real.exp (-μ * (z - x)) =
              (lam / d) * ((1 - Real.exp (-μ * z)) / μ) := by
            have hrew : ∀ x : ℝ, (lam / d) * Real.exp (-μ * (z - x)) =
                ((lam / d) * Real.exp (-μ * z)) * Real.exp (μ * x) := fun x ↦ by
              have hexp : Real.exp (-μ * (z - x)) = Real.exp (-μ * z) * Real.exp (μ * x) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [hexp]; ring
            simp_rw [hrew, intervalIntegral.integral_const_mul,
              integral_exp_mul_interval hμ_pos.ne']
            have hexp : Real.exp (-(μ * z)) * Real.exp (μ * z) = 1 := by
              rw [← Real.exp_add, show -(μ * z) + μ * z = 0 by ring, Real.exp_zero]
            field_simp [hμ_pos.ne']
            linarith [hexp]
          refine h1.trans ?_
          rw [h2]
          refine mul_le_mul_of_nonneg_left ?_ (div_pos hlam hd).le
          rw [one_div, div_eq_mul_inv]
          simpa [one_mul] using mul_le_mul_of_nonneg_right
            (by linarith [Real.exp_pos (-μ * z)] : 1 - Real.exp (-μ * z) ≤ 1)
            (inv_nonneg.mpr hμ_pos.le)
        rw [abs_of_nonneg hint_nn]
        calc (∫ x in (0 : ℝ)..z, bvKernel d lam q α T n x * Real.exp (-μ * (z - x))) *
                |(α ᵥ* NormedSpace.exp (z • T)) j|
            ≤ ((lam / d) * (1 / μ)) * (C * Real.exp (-γ * z)) :=
                mul_le_mul hint_le (hbound z hz.le j) (abs_nonneg _) (by positivity)
          _ = ((lam / d) * (1 / μ) * C) * Real.exp (-γ * z) := by ring
      rw [hrec.2 n, Matrix.add_vecMul, Pi.add_apply, hterm1, Matrix.smul_vecMul, Pi.smul_apply,
        smul_eq_mul, hterm2, hdot_eq, ← integral_const_mul,
        ← integral_add hint1 (hint2.const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      rw [bvKernel_succ_eq]; ring

private lemma tendsto_bvKernel {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ ↦ bvKernel d lam q α T n z) atTop
      (𝓝 ((lam / d) * Real.exp
        (-(laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q) * z))) := by
  let t : ι → ℝ := -(T *ᵥ (1 : ι → ℝ))
  let ψ := meLaplaceExponent d 0 lam α T t
  let Φq := laplaceRightInverse ψ q
  let μ := (lam + q) / d
  let p := bvKernel d lam q α T
  have hME' := isMatrixExponentialRep_neg_mulVec_one hME
  have hT := hME'.isHurwitzStable
  have hΦ_nn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inl ⟨rfl, hd⟩) lam hME' hq
  have hbd := bvKernel_bounds hd hlam hq hME
  let plim : ℝ → ℝ := fun x ↦ ⨆ n : ℕ, p n x
  have htend_x : ∀ x ≥ 0, Tendsto (fun n : ℕ ↦ p n x) atTop (𝓝 (plim x)) := fun x hx ↦
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ (hbd n).2.2 x hx)
      ⟨(lam / d) * Real.exp (-Φq * x), by rintro _ ⟨n, rfl⟩; exact (hbd n).2.1 x hx⟩
  have hplim_nn : ∀ x ≥ 0, 0 ≤ plim x := fun x hx ↦
    ge_of_tendsto (htend_x x hx) (Eventually.of_forall fun n ↦ (hbd n).1 x hx)
  have hplim_le : ∀ x ≥ 0, plim x ≤ (lam / d) * Real.exp (-Φq * x) := fun x hx ↦
    le_of_tendsto (htend_x x hx) (Eventually.of_forall fun n ↦ (hbd n).2.1 x hx)
  have hplim_meas : Measurable plim :=
    Measurable.iSup fun n ↦ (continuous_bvKernel d lam q α T n).measurable
  let slim : ℝ := ∫ x in Ioi (0 : ℝ), plim x * matrixExpDensity α T t x
  have hs_lim : Tendsto
      (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), p n x * matrixExpDensity α T t x) atTop (𝓝 slim) := by
    have hdom : IntegrableOn
        (fun x : ℝ ↦ ((lam / d) * Real.exp (-Φq * x)) * matrixExpDensity α T t x) (Ioi 0) :=
      IntegrableOn.congr_fun
        ((integrableOn_exp_neg_mul_density_Ioi (α := α) (t := t) hT hΦ_nn).const_mul (lam / d))
        (fun _ _ ↦ by ring) measurableSet_Ioi
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hdom (fun n ↦ ?_) ?_
    · exact ((continuous_bvKernel d lam q α T n).measurable.mul
        (measurable_matrixExpDensity α T t)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [Real.norm_of_nonneg (mul_nonneg ((hbd n).1 x hx.le) (hME'.density_nonneg x))]
      exact mul_le_mul_of_nonneg_right ((hbd n).2.1 x hx.le) (hME'.density_nonneg x)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      exact (htend_x x hx.le).mul_const _
  have hvolterra : ∀ w ≥ 0,
      plim w = (lam / d) * Real.exp (-μ * w) +
        slim * ∫ x in (0 : ℝ)..w, plim x * Real.exp (-μ * (w - x)) := by
    intro w hw
    have hint_lim : Tendsto
        (fun n : ℕ ↦ ∫ x in (0 : ℝ)..w, p n x * Real.exp (-μ * (w - x)))
        atTop (𝓝 (∫ x in (0 : ℝ)..w, plim x * Real.exp (-μ * (w - x)))) := by
      simp_rw [intervalIntegral.integral_of_le hw]
      have hdom : IntegrableOn
          (fun x : ℝ ↦ ((lam / d) * Real.exp (-Φq * x)) * Real.exp (-μ * (w - x))) (Ioc 0 w) := by
        have hc : Continuous fun x : ℝ ↦
            ((lam / d) * Real.exp (-Φq * x)) * Real.exp (-μ * (w - x)) := by fun_prop
        exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hdom (fun n ↦ ?_) ?_
      · exact ((continuous_bvKernel d lam q α T n).mul (by fun_prop)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg ((hbd n).1 x hx.1.le) (Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_right ((hbd n).2.1 x hx.1.le) (Real.exp_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact (htend_x x hx.1.le).mul_const _
    exact tendsto_nhds_unique ((htend_x w hw).comp (tendsto_add_atTop_nat 1))
      ((tendsto_const_nhds.add (hs_lim.mul hint_lim)).congr fun n ↦
        (bvKernel_succ_eq d lam q α T n w).symm)
  let u : ℝ → ℝ := fun w ↦ Real.exp (μ * w) * plim w
  have hu_eq : ∀ w ≥ 0, u w = lam / d + slim * ∫ x in (0 : ℝ)..w, u x := by
    intro w hw
    dsimp only [u]
    rw [hvolterra w hw, mul_add]
    have h1 : Real.exp (μ * w) * ((lam / d) * Real.exp (-μ * w)) = lam / d := by
      calc Real.exp (μ * w) * ((lam / d) * Real.exp (-μ * w))
          = (lam / d) * (Real.exp (μ * w) * Real.exp (-μ * w)) := by ring
        _ = lam / d := by
            rw [← Real.exp_add, show μ * w + -μ * w = 0 by ring, Real.exp_zero, mul_one]
    have h2 : Real.exp (μ * w) * (slim * ∫ x in (0 : ℝ)..w, plim x * Real.exp (-μ * (w - x))) =
        slim * ∫ x in (0 : ℝ)..w, Real.exp (μ * x) * plim x := by
      rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hexp : Real.exp (μ * w) * Real.exp (-μ * (w - x)) = Real.exp (μ * x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (μ * w) * (plim x * Real.exp (-μ * (w - x)))
          = (Real.exp (μ * w) * Real.exp (-μ * (w - x))) * plim x := by ring
        _ = Real.exp (μ * x) * plim x := by rw [hexp]
    rw [h1, h2]
  have hu_meas : Measurable u :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul hplim_meas
  have hu_int_Icc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b) := by
    intro b _
    have hdom : IntegrableOn (fun x : ℝ ↦ (lam / d) * Real.exp ((μ - Φq) * x)) (Icc 0 b) :=
      (by fun_prop : Continuous fun x : ℝ ↦
        (lam / d) * Real.exp ((μ - Φq) * x)).continuousOn.integrableOn_Icc
    refine hdom.mono' hu_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    dsimp only [u]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hplim_nn x hx.1))]
    refine (mul_le_mul_of_nonneg_left (hplim_le x hx.1) (Real.exp_nonneg _)).trans_eq ?_
    have hexp : Real.exp (μ * x) * Real.exp (-Φq * x) = Real.exp ((μ - Φq) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (μ * x) * ((lam / d) * Real.exp (-Φq * x))
        = (lam / d) * (Real.exp (μ * x) * Real.exp (-Φq * x)) := by ring
      _ = (lam / d) * Real.exp ((μ - Φq) * x) := by rw [hexp]
  have hu_cont : ContinuousOn u (Ici 0) := by
    intro w₀ (hw₀ : 0 ≤ w₀)
    have hb : 0 ≤ w₀ + 1 := by linarith
    have hprim : ContinuousOn (fun w : ℝ ↦ ∫ x in (0 : ℝ)..w, u x) (Icc 0 (w₀ + 1)) := by
      have h := intervalIntegral.continuousOn_primitive_interval
        ((uIcc_of_le hb).symm ▸ hu_int_Icc (w₀ + 1) hb)
      rwa [uIcc_of_le hb] at h
    have hca : ContinuousWithinAt (fun w : ℝ ↦ lam / d + slim * ∫ x in (0 : ℝ)..w, u x)
        (Icc 0 (w₀ + 1)) w₀ :=
      continuousWithinAt_const.add (continuousWithinAt_const.mul (hprim w₀ ⟨hw₀, by linarith⟩))
    have hmem : Icc (0 : ℝ) (w₀ + 1) ∈ 𝓝[Ici 0] w₀ :=
      mem_nhdsWithin.mpr ⟨Iio (w₀ + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
        fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, le_of_lt hx1⟩⟩
    exact (hca.mono_of_mem_nhdsWithin hmem).congr (fun w hw ↦ hu_eq w hw) (hu_eq w₀ hw₀)
  have hu_sol : ∀ w ≥ 0, u w = (lam / d) * Real.exp (slim * w) := by
    let g : ℝ → ℝ := fun w ↦ Real.exp (-slim * w) * u w
    have hg_cont : ContinuousOn g (Ici 0) :=
      (by fun_prop : Continuous fun w : ℝ ↦ Real.exp (-slim * w)).continuousOn.mul hu_cont
    have hg_deriv : ∀ w : ℝ, 0 < w → HasDerivAt g 0 w := by
      intro w hw
      have hu_at : ContinuousAt u w := hu_cont.continuousAt (Ici_mem_nhds hw)
      have hprim_deriv : HasDerivAt (fun s : ℝ ↦ ∫ x in (0 : ℝ)..s, u x) (u w) w :=
        intervalIntegral.integral_hasDerivAt_right
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hw.le).mpr
            ((hu_int_Icc w hw.le).mono_set Ioc_subset_Icc_self))
          hu_meas.stronglyMeasurable.stronglyMeasurableAtFilter hu_at
      have hu_deriv : HasDerivAt u (slim * u w) w := by
        have h1 : HasDerivAt (fun s : ℝ ↦ lam / d + slim * ∫ x in (0 : ℝ)..s, u x)
            (slim * u w) w := by
          simpa using (hprim_deriv.const_mul slim).const_add (lam / d)
        exact h1.congr_of_eventuallyEq (by
          filter_upwards [Ici_mem_nhds hw] with s hs; exact hu_eq s hs)
      have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (-slim * s))
          (Real.exp (-slim * w) * (-slim)) w := by
        simpa [mul_comm] using ((hasDerivAt_id w).const_mul (-slim)).exp
      exact (hexp_deriv.mul hu_deriv).congr_deriv (by ring)
    intro w hw
    have hg0 : g 0 = lam / d := by
      simp [g, hu_eq 0 le_rfl]
    have hgw : g w = g 0 := by
      rcases eq_or_lt_of_le hw with rfl | hw_pos
      · rfl
      · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hw_pos
          (hg_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hg_deriv s hs.1)
        have hsub0 : (g w - g 0) / (w - 0) = 0 := hslope.symm
        rw [sub_zero, div_eq_zero_iff] at hsub0
        exact sub_eq_zero.mp (hsub0.resolve_right hw_pos.ne')
    have hgw' : Real.exp (-slim * w) * u w = lam / d := hgw.trans hg0
    calc u w = Real.exp (slim * w) * (Real.exp (-slim * w) * u w) := by
            rw [← mul_assoc, ← Real.exp_add, show slim * w + -slim * w = 0 by ring,
              Real.exp_zero, one_mul]
      _ = (lam / d) * Real.exp (slim * w) := by rw [hgw']; ring
  have hplim_sol : ∀ w ≥ 0, plim w = (lam / d) * Real.exp (-(μ - slim) * w) := by
    intro w hw
    have huw : Real.exp (μ * w) * plim w = (lam / d) * Real.exp (slim * w) := hu_sol w hw
    calc plim w = Real.exp (-μ * w) * (Real.exp (μ * w) * plim w) := by
            rw [← mul_assoc, ← Real.exp_add, show -μ * w + μ * w = 0 by ring,
              Real.exp_zero, one_mul]
      _ = (lam / d) * (Real.exp (-μ * w) * Real.exp (slim * w)) := by rw [huw]; ring
      _ = (lam / d) * Real.exp (-(μ - slim) * w) := by rw [← Real.exp_add]; congr 2; ring
  have hθ_ge : Φq ≤ μ - slim := by
    have h1 := hplim_le 1 zero_le_one
    rw [hplim_sol 1 zero_le_one, mul_one, mul_one] at h1
    linarith [Real.exp_le_exp.mp (le_of_mul_le_mul_left h1 (div_pos hlam hd))]
  have hθ_nn : 0 ≤ μ - slim := hΦ_nn.trans hθ_ge
  have hψ_root : ψ (μ - slim) = q := by
    have hslim_eq : slim = (lam / d) * matrixExpLST α T t (μ - slim) := by
      change ∫ x in Ioi (0 : ℝ), plim x * matrixExpDensity α T t x =
        (lam / d) * matrixExpLST α T t (μ - slim)
      have hcongr : ∀ x ∈ Ioi (0 : ℝ),
          plim x * matrixExpDensity α T t x =
            (lam / d) * (Real.exp (-(μ - slim) * x) * matrixExpDensity α T t x) := fun x hx ↦ by
        rw [hplim_sol x hx.le]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        ← integral_Ioi_exp_neg_mul_matrixExp α hT t hθ_nn]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [matrixExpDensity_of_pos α T t hx]
    have hdne : d ≠ 0 := hd.ne'
    have hmul : d * slim = lam * matrixExpLST α T t (μ - slim) := by
      calc d * slim = d * ((lam / d) * matrixExpLST α T t (μ - slim)) := congr_arg (d * ·) hslim_eq
        _ = lam * matrixExpLST α T t (μ - slim) := by field_simp [hdne]
    have hμd : d * μ = lam + q := by dsimp only [μ]; field_simp [hdne]
    simp only [ψ, meLaplaceExponent_apply]
    nlinarith
  have hθ_eq : μ - slim = Φq := by
    refine le_antisymm ?_ hθ_ge
    by_contra hlt
    push Not at hlt
    have hgt : q < ψ (μ - slim) :=
      psi_gt_of_gt_laplaceRightInverse
        (IsMatrixExponentialRep.meLaplaceExponent_zero hME' d 0 lam)
        (tendsto_meLaplaceExponent_atTop (Or.inl ⟨rfl, hd⟩) lam α T t) hq hlt
    linarith
  have hplim_eq : plim z = (lam / d) * Real.exp (-Φq * z) := by rw [hplim_sol z hz, hθ_eq]
  simpa [hplim_eq] using htend_x z hz

/-- Convergence of the bounded-variation recursive sequence `(2.8)` (`eq:iteration_bv1`):
`bvPsiIter d lam q α T n → bvPsiLim d lam q α T` as `n → ∞`. -/
theorem tendsto_bvPsiIter {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    Tendsto (bvPsiIter d lam q α T) atTop (𝓝 (bvPsiLim d lam q α T)) := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let t : ι → ℝ := -(T *ᵥ (1 : ι → ℝ))
  let Φq := laplaceRightInverse (meLaplaceExponent d 0 lam α T t) q
  have hME' := isMatrixExponentialRep_neg_mulVec_one hME
  have hT := hME'.isHurwitzStable
  have hΦ_nn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inl ⟨rfl, hd⟩) lam hME' hq
  obtain ⟨C, γ, hC, hγ, hbound⟩ := vecMul_exp_smul_bound hT α
  rw [tendsto_pi_nhds]
  intro j
  have hlim_eq : bvPsiLim d lam q α T j =
      ∫ z in Ioi (0 : ℝ),
        ((lam / d) * Real.exp (-Φq * z)) * (α ᵥ* NormedSpace.exp (z • T)) j := by
    rw [bvPsiLim_def, Pi.smul_apply, smul_eq_mul,
      vecMul_resolvent_eq_integral hT α hΦ_nn j, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
  rw [hlim_eq]
  have hdom : IntegrableOn (fun z : ℝ ↦ ((lam / d) * C) * Real.exp (-γ * z)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0).const_mul ((lam / d) * C)
  have hconv : Tendsto
      (fun n : ℕ ↦ ∫ z in Ioi (0 : ℝ),
        bvKernel d lam q α T n z * (α ᵥ* NormedSpace.exp (z • T)) j)
      atTop
      (𝓝 (∫ z in Ioi (0 : ℝ),
        ((lam / d) * Real.exp (-Φq * z)) * (α ᵥ* NormedSpace.exp (z • T)) j)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hdom (fun n ↦ ?_) ?_
    · exact ((continuous_bvKernel d lam q α T n).mul
        ((continuous_apply j).comp
          (continuous_const.matrix_vecMul
            (NormedSpace.exp_continuous.comp
              (continuous_id.smul continuous_const))))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      have ⟨hnn, hub, _⟩ := bvKernel_bounds hd hlam hq hME n
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn z hz.le)]
      have hexp : Real.exp (-Φq * z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hp_le : bvKernel d lam q α T n z ≤ lam / d :=
        (hub z hz.le).trans (by simpa [mul_one] using
          mul_le_mul_of_nonneg_left hexp (div_pos hlam hd).le)
      calc bvKernel d lam q α T n z * |(α ᵥ* NormedSpace.exp (z • T)) j|
          ≤ (lam / d) * (C * Real.exp (-γ * z)) :=
              mul_le_mul hp_le (hbound z hz.le j) (abs_nonneg _) (div_pos hlam hd).le
        _ = ((lam / d) * C) * Real.exp (-γ * z) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      exact (tendsto_bvKernel hd hlam hq hME hz.le).mul_const _
  exact hconv.congr fun n ↦ (bvPsiIter_eq_integral hd hlam hq hME n j).symm

end RecursiveConvergence

end Papers.arxiv_2604_08889
