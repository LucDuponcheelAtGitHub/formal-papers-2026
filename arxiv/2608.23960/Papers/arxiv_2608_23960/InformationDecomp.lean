module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Gan Wang, Jinran Wu, Geoffrey J.
   McLachlan, "Learning from Uncertainty-dependent Missing Labels for Semi-supervised
   Classification", arXiv:2608.23960v1, https://arxiv.org/abs/2608.23960. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2608_23960.Setup
public import TauCeti.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Ahfock–McLachlan Fisher-Information Decomposition under Uncertainty-dependent Missingness

Formalizes Section 3.1 of Wang, Wu, and McLachlan, "Learning from
Uncertainty-dependent Missing Labels for Semi-supervised Classification" (`arXiv:2608.23960v1`),
under standard Lean axioms on a probability space `(Ω, mΩ, P)`.

1. **Score matrices and total covariance**: defines `scoreOuterMatrix`, `covMatrix` (with
   `covMatrix_eq_tauCeti_covMatrix` matching `TauCeti.covMatrix`), `condMeanScore`, and
   `condVarMatrix`; proves PSD and `scoreOuterMatrix_eq_add_condVarMatrix` plus Loewner bounds.
2. **Weighted missingness and mechanism curvature**: defines `weightedCondVarMatrix` and
   `mechCurvatureMatrix`, proves PSD, `weightedCondVarMatrix_const`, and
   `condVarMatrix_sub_weighted_eq`.
3. **Observed-data score and Ahfock–McLachlan decomposition**: defines `obsScore`, bridges to
   `hasFDerivAt_obsUnitLogLik` via `obsScore_eq_fderiv_obsUnitLogLik`, establishes MAR
   (`M ⟂ᵢ[Y, hY; P] Z`) factorization and component orthogonality, and proves both forms of the
   decomposition, logistic-link and constant-missingness cases, and mean-zero score covariance.

## Main declarations

- Matrices: `scoreOuterMatrix`, `covMatrix`, `covMatrix_eq_tauCeti_covMatrix`, `condMeanScore`,
  `condVarMatrix`, `isHermitian_scoreOuterMatrix`, `posSemidef_scoreOuterMatrix`,
  `posSemidef_condVarMatrix`, `scoreOuterMatrix_eq_add_condVarMatrix`,
  `posSemidef_scoreOuterMatrix_sub_condVarMatrix`, `condVarMatrix_le_scoreOuterMatrix`,
  `weightedCondVarMatrix`, `mechCurvatureMatrix`, `posSemidef_mechCurvatureMatrix`,
  `weightedCondVarMatrix_const`, `condVarMatrix_sub_weighted_eq`,
  `weightedCondVarMatrix_eq_integral_mul_condExp`.
- Decomposition: `obsScore`, `obsScore_eq_fderiv_obsUnitLogLik`,
  `condExp_one_sub_mInd_mul_sub_condMean_eq_zero`, `ahfockMcLachlan_decomp`,
  `ahfockMcLachlan_decomp_equiv`, `ahfockMcLachlan_decomp_ge_partial`,
  `ahfockMcLachlan_decomp_sigmoid`, `ahfockMcLachlan_decomp_const`,
  `ahfockMcLachlan_decomp_const_of_etaDot_zero`, `obsScore_integral_eq_zero`,
  `scoreOuterMatrix_obsScore_eq_covMatrix`.

## Source correspondence

In `AoS_2026-07_.tex`, Section 3.1:
- Law of total covariance (`I_CC = I_UC + I_CC^(miss)`): `scoreOuterMatrix_eq_add_condVarMatrix`.
- Equation (3): `weightedCondVarMatrix`, `weightedCondVarMatrix_eq_integral_mul_condExp`.
- Equation (4): `mechCurvatureMatrix`, `posSemidef_mechCurvatureMatrix`,
  `ahfockMcLachlan_decomp_sigmoid`.
- Equations (2) and (6) (Theorem 3.1): `ahfockMcLachlan_decomp`.
- Equations (5) and (7) (Theorem 3.1): `condVarMatrix_sub_weighted_eq`,
  `ahfockMcLachlan_decomp_equiv`.
- Constant missingness (Theorem 3.1): `weightedCondVarMatrix_const`,
  `ahfockMcLachlan_decomp_const`, `ahfockMcLachlan_decomp_const_of_etaDot_zero`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder BigOperators Matrix Topology ENNReal

namespace Papers.arxiv_2608_23960

/-! ### Score Matrices and Law of Total Covariance -/

section ScoreMatrices

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- Second-moment outer-product matrix `E[S Sᵀ]` with `(i, j)` entry `∫ ω, S ω i * S ω j ∂P`. -/
def scoreOuterMatrix (P : Measure[mΩ] Ω) (S : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ ω, S ω i * S ω j ∂P

/-- Definitional unfolding of `scoreOuterMatrix`. -/
lemma scoreOuterMatrix_def (P : Measure[mΩ] Ω) (S : Ω → ι → ℝ) :
    scoreOuterMatrix P S = Matrix.of fun i j ↦ ∫ ω, S ω i * S ω j ∂P := by rfl

/-- Entrywise formula for `scoreOuterMatrix`. -/
@[simp, grind =]
lemma scoreOuterMatrix_apply (P : Measure[mΩ] Ω) (S : Ω → ι → ℝ) (i j : ι) :
    scoreOuterMatrix P S i j = ∫ ω, S ω i * S ω j ∂P := by rfl

/-- The second-moment matrix `scoreOuterMatrix P S` is symmetric (Hermitian over `ℝ`). -/
lemma isHermitian_scoreOuterMatrix (P : Measure[mΩ] Ω) (S : Ω → ι → ℝ) :
    (scoreOuterMatrix P S).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
  intro i j; simp only [scoreOuterMatrix_apply]; congr 1 with ω; exact mul_comm (S ω j) (S ω i)

private lemma sum_quad_mul_eq_integral {P : Measure[mΩ] Ω} {M : Matrix ι ι ℝ}
    {w : Ω → ℝ} {S : Ω → ι → ℝ} (hM : ∀ i j, M i j = ∫ ω, w ω * S ω i * S ω j ∂P)
    (hint : ∀ i j, Integrable (fun ω ↦ w ω * S ω i * S ω j) P) (s : Finset ι) (v : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, star (v i) * M i j * v j =
      ∫ ω, w ω * (∑ i ∈ s, v i * S ω i) ^ 2 ∂P := by
  have hterm : ∀ i j, Integrable (fun ω ↦ v i * v j * (w ω * S ω i * S ω j)) P :=
    fun i j ↦ (hint i j).const_mul (v i * v j)
  have hpt : ∀ ω, w ω * (∑ i ∈ s, v i * S ω i) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, v i * v j * (w ω * S ω i * S ω j) := fun ω ↦ by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hpt]; rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hM i j, star_trivial, integral_const_mul]; ring

/-- Quadratic form identity for `scoreOuterMatrix`:
`star v ⬝ᵥ (scoreOuterMatrix P S *ᵥ v) = ∫ ω, (∑ i, v i * S ω i) ^ 2 ∂P`. -/
theorem dotProduct_mulVec_scoreOuterMatrix [Fintype ι] {P : Measure[mΩ] Ω}
    {S : Ω → ι → ℝ} (hS : ∀ i, MemLp (fun ω ↦ S ω i) 2 P) (v : ι → ℝ) :
    star v ⬝ᵥ (scoreOuterMatrix P S *ᵥ v) = ∫ ω, (∑ i, v i * S ω i) ^ 2 ∂P := by
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using sum_quad_mul_eq_integral
    (M := scoreOuterMatrix P S) (w := fun _ ↦ 1) (S := S)
    (fun i j ↦ by simp only [scoreOuterMatrix_apply, one_mul])
    (fun i j ↦ ((hS i).integrable_mul (hS j)).congr (ae_of_all P fun ω ↦ by simp)) Finset.univ v

/-- `scoreOuterMatrix P S` is positive semidefinite when every coordinate of `S` is in `L²(P)`. -/
theorem posSemidef_scoreOuterMatrix {P : Measure[mΩ] Ω} {S : Ω → ι → ℝ}
    (hS : ∀ i, MemLp (fun ω ↦ S ω i) 2 P) : (scoreOuterMatrix P S).PosSemidef := by
  refine ⟨isHermitian_scoreOuterMatrix P S, fun x ↦ ?_⟩
  have h := sum_quad_mul_eq_integral (M := scoreOuterMatrix P S) (w := fun _ ↦ 1) (S := S)
    (fun i j ↦ by simp only [scoreOuterMatrix_apply, one_mul])
    (fun i j ↦ ((hS i).integrable_mul (hS j)).congr (ae_of_all P fun ω ↦ by simp)) x.support x
  simp only [Finsupp.sum, one_mul] at h ⊢; rw [h]; exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Entrywise covariance matrix `Cov_P(S)` with `(i, j)` entry `cov[S · i, S · j; P]`. -/
def covMatrix (P : Measure[mΩ] Ω) (S : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ S ω i, fun ω ↦ S ω j; P]

/-- Definitional unfolding of `covMatrix`. -/
lemma covMatrix_def (P : Measure[mΩ] Ω) (S : Ω → ι → ℝ) :
    covMatrix P S = Matrix.of fun i j ↦ cov[fun ω ↦ S ω i, fun ω ↦ S ω j; P] := by rfl

/-- Entrywise formula for `covMatrix`. -/
@[simp, grind =] lemma covMatrix_apply (P : Measure[mΩ] Ω) (S : Ω → ι → ℝ) (i j : ι) :
    covMatrix P S i j = cov[fun ω ↦ S ω i, fun ω ↦ S ω j; P] := by rfl

/-- `covMatrix P S` coincides with `TauCeti.covMatrix` of the pushforward law of `S`. -/
theorem covMatrix_eq_tauCeti_covMatrix [Countable ι] {P : Measure[mΩ] Ω}
    {S : Ω → ι → ℝ} (hS : ∀ i, AEMeasurable (fun ω ↦ S ω i) P) :
    covMatrix P S = TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (S ω)) := by
  have hmeas : AEMeasurable (fun ω ↦ WithLp.toLp 2 (S ω)) P :=
    (WithLp.measurable_toLp 2 (ι → ℝ)).comp_aemeasurable (aemeasurable_pi_iff.mpr hS)
  ext i j; rw [covMatrix_apply, TauCeti.covMatrix_apply]
  have hmean : ∀ k : ι, ∫ z, z k ∂(P.map fun ω ↦ WithLp.toLp 2 (S ω)) = ∫ ω, S ω k ∂P :=
    fun k ↦ by
      rw [integral_map hmeas (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) k).aestronglyMeasurable]
  simp only [covariance, hmean i, hmean j]
  exact (integral_map hmeas (((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).sub continuous_const).mul
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).sub continuous_const)
    |>.aestronglyMeasurable)).symm

/-- When every coordinate of `S` has mean zero under `P`, `scoreOuterMatrix P S = covMatrix P S`. -/
theorem scoreOuterMatrix_eq_covMatrix_of_integral_eq_zero {P : Measure[mΩ] Ω} {S : Ω → ι → ℝ}
    (hmean : ∀ i, ∫ ω, S ω i ∂P = 0) : scoreOuterMatrix P S = covMatrix P S := by
  ext i j
  simp only [scoreOuterMatrix_apply, covMatrix_apply, covariance, hmean i, hmean j, sub_zero]

/-- Conditional mean (feature-only) score `S_y(ω)_i = P[S · i | mY] ω` given `mY`. -/
def condMeanScore (P : Measure[mΩ] Ω) (mY : MeasurableSpace Ω) (S : Ω → ι → ℝ)
    (ω : Ω) (i : ι) : ℝ := (P[fun ω' ↦ S ω' i | mY]) ω

/-- Definitional unfolding of `condMeanScore`. -/
lemma condMeanScore_def (P : Measure[mΩ] Ω) (mY : MeasurableSpace Ω) (S : Ω → ι → ℝ)
    (ω : Ω) (i : ι) : condMeanScore P mY S ω i = (P[fun ω' ↦ S ω' i | mY]) ω := by rfl

/-- Each coordinate of `condMeanScore` is strongly measurable with respect to `mY`. -/
lemma stronglyMeasurable_condMeanScore (P : Measure[mΩ] Ω) (mY : MeasurableSpace Ω)
    (S : Ω → ι → ℝ) (i : ι) : StronglyMeasurable[mY] (fun ω ↦ condMeanScore P mY S ω i) :=
  stronglyMeasurable_condExp

/-- Conditional expectation preserves square-integrability of `condMeanScore` coordinates. -/
lemma memLp_condMeanScore {P : Measure[mΩ] Ω} {mY : MeasurableSpace Ω} {S : Ω → ι → ℝ}
    {i : ι} (hS : MemLp (fun ω ↦ S ω i) 2 P) : MemLp (fun ω ↦ condMeanScore P mY S ω i) 2 P :=
  hS.condExp one_le_two

/-- Expected conditional variance (missing-information) matrix `E[(S - E[S | mY])⊗²]`. -/
def condVarMatrix (P : Measure[mΩ] Ω) (mY : MeasurableSpace Ω) (S : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  scoreOuterMatrix P (fun ω i ↦ S ω i - condMeanScore P mY S ω i)

/-- Definitional unfolding of `condVarMatrix`. -/
lemma condVarMatrix_def (P : Measure[mΩ] Ω) (mY : MeasurableSpace Ω) (S : Ω → ι → ℝ) :
    condVarMatrix P mY S = scoreOuterMatrix P (fun ω i ↦ S ω i - condMeanScore P mY S ω i) := by rfl

/-- Entrywise formula for `condVarMatrix`. -/
@[simp, grind =] lemma condVarMatrix_apply (P : Measure[mΩ] Ω) (mY : MeasurableSpace Ω)
    (S : Ω → ι → ℝ) (i j : ι) : condVarMatrix P mY S i j =
      ∫ ω, (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j) ∂P := by rfl

/-- `condVarMatrix` is Hermitian (symmetric over `ℝ`). -/
lemma isHermitian_condVarMatrix (P : Measure[mΩ] Ω) (mY : MeasurableSpace Ω) (S : Ω → ι → ℝ) :
    (condVarMatrix P mY S).IsHermitian := isHermitian_scoreOuterMatrix P _

/-- `condVarMatrix` is positive semidefinite whenever every coordinate of `S` is in `L²(P)`. -/
theorem posSemidef_condVarMatrix {P : Measure[mΩ] Ω} (mY : MeasurableSpace Ω) {S : Ω → ι → ℝ}
    (hS : ∀ i, MemLp (fun ω ↦ S ω i) 2 P) : (condVarMatrix P mY S).PosSemidef :=
  posSemidef_scoreOuterMatrix fun i ↦ (hS i).sub (memLp_condMeanScore (hS i))

private lemma condExp_sub_condMeanScore_eq_zero {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {mY : MeasurableSpace Ω} (hmY : mY ≤ mΩ) {S : Ω → ι → ℝ} {k : ι}
    (hS : Integrable (fun ω ↦ S ω k) P) :
    P[fun ω ↦ S ω k - condMeanScore P mY S ω k | mY] =ᵐ[P] 0 := by
  have hidem : P[P[fun ω ↦ S ω k | mY] | mY] = P[fun ω ↦ S ω k | mY] :=
    condExp_of_stronglyMeasurable hmY stronglyMeasurable_condExp integrable_condExp
  rw [show (fun ω ↦ S ω k - condMeanScore P mY S ω k) =
      (fun ω ↦ S ω k) - P[fun ω ↦ S ω k | mY] from rfl]
  filter_upwards [condExp_sub hS (integrable_condExp (m := mY) (f := fun ω ↦ S ω k)) mY] with ω hω
  rw [hω]; simp only [Pi.sub_apply, hidem, sub_self, Pi.zero_apply]

private lemma integral_condMeanScore_mul_residual_eq_zero {P : Measure[mΩ] Ω}
    [IsFiniteMeasure P] {mY : MeasurableSpace Ω} (hmY : mY ≤ mΩ) {S : Ω → ι → ℝ}
    (hS : ∀ k, MemLp (fun ω ↦ S ω k) 2 P) (i j : ι) :
    ∫ ω, condMeanScore P mY S ω i * (S ω j - condMeanScore P mY S ω j) ∂P = 0 := by
  have hSy_i := memLp_condMeanScore (mY := mY) (hS i)
  have hR_j := (hS j).sub (memLp_condMeanScore (mY := mY) (hS j))
  have hmul_cond :
      P[fun ω ↦ condMeanScore P mY S ω i * (S ω j - condMeanScore P mY S ω j) | mY] =ᵐ[P]
        fun ω ↦ condMeanScore P mY S ω i *
          P[fun ω' ↦ S ω' j - condMeanScore P mY S ω' j | mY] ω :=
    condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
      (hSy_i.integrable_mul hR_j) (hR_j.integrable one_le_two)
  have hmul_zero :
      P[fun ω ↦ condMeanScore P mY S ω i * (S ω j - condMeanScore P mY S ω j) | mY] =ᵐ[P] 0 := by
    filter_upwards [hmul_cond, condExp_sub_condMeanScore_eq_zero hmY
      ((hS j).integrable one_le_two)] with ω h1 h2
    rw [h1, h2]; simp only [Pi.zero_apply, mul_zero]
  rw [← integral_condExp hmY
      (f := fun ω ↦ condMeanScore P mY S ω i * (S ω j - condMeanScore P mY S ω j)),
    integral_congr_ae hmul_zero]; simp

/-- **Law of total covariance for score outer-product matrices**:
`scoreOuterMatrix P S = scoreOuterMatrix P (condMeanScore P mY S) + condVarMatrix P mY S`. -/
theorem scoreOuterMatrix_eq_add_condVarMatrix {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {mY : MeasurableSpace Ω} (hmY : mY ≤ mΩ) {S : Ω → ι → ℝ}
    (hS : ∀ i, MemLp (fun ω ↦ S ω i) 2 P) :
    scoreOuterMatrix P S = scoreOuterMatrix P (condMeanScore P mY S) + condVarMatrix P mY S := by
  ext i j; simp only [Matrix.add_apply, scoreOuterMatrix_apply, condVarMatrix_apply]
  have hSy_i := memLp_condMeanScore (mY := mY) (hS i)
  have hSy_j := memLp_condMeanScore (mY := mY) (hS j)
  have hR_i : MemLp (fun ω ↦ S ω i - condMeanScore P mY S ω i) 2 P := (hS i).sub hSy_i
  have hR_j : MemLp (fun ω ↦ S ω j - condMeanScore P mY S ω j) 2 P := (hS j).sub hSy_j
  let hI (a b : Ω → ℝ) (ha : MemLp a 2 P) (hb : MemLp b 2 P) : Integrable (fun ω ↦ a ω * b ω) P :=
    ha.integrable_mul hb
  have hc2 : ∫ ω, (S ω i - condMeanScore P mY S ω i) * condMeanScore P mY S ω j ∂P = 0 := by
    rw [show (fun ω ↦ (S ω i - condMeanScore P mY S ω i) * condMeanScore P mY S ω j) =
        fun ω ↦ condMeanScore P mY S ω j * (S ω i - condMeanScore P mY S ω i) from
      by ext ω; ring]
    exact integral_condMeanScore_mul_residual_eq_zero hmY hS j i
  rw [show (fun ω ↦ S ω i * S ω j) = fun ω ↦ (condMeanScore P mY S ω i * condMeanScore P mY S ω j +
          condMeanScore P mY S ω i * (S ω j - condMeanScore P mY S ω j)) +
        ((S ω i - condMeanScore P mY S ω i) * condMeanScore P mY S ω j +
          (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j)) from
      by ext ω; ring,
    integral_add ((hI _ _ hSy_i hSy_j).fun_add (hI _ _ hSy_i hR_j))
      ((hI _ _ hR_i hSy_j).fun_add (hI _ _ hR_i hR_j)),
    integral_add (hI _ _ hSy_i hSy_j) (hI _ _ hSy_i hR_j),
    integral_add (hI _ _ hR_i hSy_j) (hI _ _ hR_i hR_j),
    integral_condMeanScore_mul_residual_eq_zero hmY hS i j, hc2, add_zero, zero_add]

/-- The residual `scoreOuterMatrix P S - condVarMatrix P mY S` is positive semidefinite. -/
theorem posSemidef_scoreOuterMatrix_sub_condVarMatrix {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {mY : MeasurableSpace Ω} (hmY : mY ≤ mΩ) {S : Ω → ι → ℝ}
    (hS : ∀ i, MemLp (fun ω ↦ S ω i) 2 P) :
    (scoreOuterMatrix P S - condVarMatrix P mY S).PosSemidef := by
  rw [show scoreOuterMatrix P S - condVarMatrix P mY S = scoreOuterMatrix P (condMeanScore P mY S)
    from by rw [scoreOuterMatrix_eq_add_condVarMatrix hmY hS]; abel]
  exact posSemidef_scoreOuterMatrix fun i ↦ memLp_condMeanScore (hS i)

/-- `condVarMatrix P mY S ≤ scoreOuterMatrix P S` in the Loewner order. -/
theorem condVarMatrix_le_scoreOuterMatrix {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {mY : MeasurableSpace Ω} (hmY : mY ≤ mΩ) {S : Ω → ι → ℝ}
    (hS : ∀ i, MemLp (fun ω ↦ S ω i) 2 P) : condVarMatrix P mY S ≤ scoreOuterMatrix P S :=
  Matrix.le_iff.mpr (posSemidef_scoreOuterMatrix_sub_condVarMatrix hmY hS)

/-- `scoreOuterMatrix P (condMeanScore P mY S) ≤ scoreOuterMatrix P S` in the Loewner order. -/
theorem scoreOuterMatrix_condMeanScore_le {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {mY : MeasurableSpace Ω} (hmY : mY ≤ mΩ) {S : Ω → ι → ℝ}
    (hS : ∀ i, MemLp (fun ω ↦ S ω i) 2 P) :
    scoreOuterMatrix P (condMeanScore P mY S) ≤ scoreOuterMatrix P S := by
  rw [Matrix.le_iff, show scoreOuterMatrix P S - scoreOuterMatrix P (condMeanScore P mY S) =
      condVarMatrix P mY S from by rw [scoreOuterMatrix_eq_add_condVarMatrix hmY hS]; abel]
  exact posSemidef_condVarMatrix mY hS

end ScoreMatrices

/-! ### Weighted Missing-Information Loss and Mechanism Curvature -/

section WeightedAndMechanism

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- Weighted missing-information matrix `E[r * (S - E[S | mY]) (S - E[S | mY])ᵀ]`. -/
def weightedCondVarMatrix (P : Measure[mΩ] Ω) (mY : MeasurableSpace Ω)
    (r : Ω → ℝ) (S : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ∫ ω, r ω * (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j) ∂P

/-- Definitional unfolding of `weightedCondVarMatrix`. -/
lemma weightedCondVarMatrix_def (P : Measure[mΩ] Ω) (mY : MeasurableSpace Ω)
    (r : Ω → ℝ) (S : Ω → ι → ℝ) : weightedCondVarMatrix P mY r S = Matrix.of fun i j ↦
      ∫ ω, r ω * (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j) ∂P :=
  by rfl

/-- Entrywise formula for `weightedCondVarMatrix`. -/
@[simp, grind =] lemma weightedCondVarMatrix_apply (P : Measure[mΩ] Ω) (mY : MeasurableSpace Ω)
    (r : Ω → ℝ) (S : Ω → ι → ℝ) (i j : ι) : weightedCondVarMatrix P mY r S i j =
      ∫ ω, r ω * (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j) ∂P :=
  by rfl

/-- Mechanism curvature matrix `E[w * η_dot η_dotᵀ]`. -/
def mechCurvatureMatrix (P : Measure[mΩ] Ω) (w : Ω → ℝ) (η_dot : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ ω, w ω * η_dot ω i * η_dot ω j ∂P

/-- Definitional unfolding of `mechCurvatureMatrix`. -/
lemma mechCurvatureMatrix_def (P : Measure[mΩ] Ω) (w : Ω → ℝ) (η_dot : Ω → ι → ℝ) :
    mechCurvatureMatrix P w η_dot =
      Matrix.of fun i j ↦ ∫ ω, w ω * η_dot ω i * η_dot ω j ∂P := by rfl

/-- Entrywise formula for `mechCurvatureMatrix`. -/
@[simp, grind =] lemma mechCurvatureMatrix_apply (P : Measure[mΩ] Ω) (w : Ω → ℝ)
    (η_dot : Ω → ι → ℝ) (i j : ι) :
    mechCurvatureMatrix P w η_dot i j = ∫ ω, w ω * η_dot ω i * η_dot ω j ∂P := by rfl

/-- `mechCurvatureMatrix` is Hermitian (symmetric over `ℝ`). -/
lemma isHermitian_mechCurvatureMatrix (P : Measure[mΩ] Ω) (w : Ω → ℝ) (η_dot : Ω → ι → ℝ) :
    (mechCurvatureMatrix P w η_dot).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
  intro i j; simp only [mechCurvatureMatrix_apply]; congr 1 with ω; ring

/-- `weightedCondVarMatrix` is Hermitian (symmetric over `ℝ`). -/
lemma isHermitian_weightedCondVarMatrix (P : Measure[mΩ] Ω) (mY : MeasurableSpace Ω)
    (r : Ω → ℝ) (S : Ω → ι → ℝ) : (weightedCondVarMatrix P mY r S).IsHermitian :=
  isHermitian_mechCurvatureMatrix P r _

/-- Quadratic form identity for `mechCurvatureMatrix`. -/
theorem dotProduct_mulVec_mechCurvatureMatrix [Fintype ι] {P : Measure[mΩ] Ω}
    {w : Ω → ℝ} {η_dot : Ω → ι → ℝ}
    (hint : ∀ i j, Integrable (fun ω ↦ w ω * η_dot ω i * η_dot ω j) P) (v : ι → ℝ) :
    star v ⬝ᵥ (mechCurvatureMatrix P w η_dot *ᵥ v) = ∫ ω, w ω * (∑ i, v i * η_dot ω i) ^ 2 ∂P := by
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using sum_quad_mul_eq_integral
    (M := mechCurvatureMatrix P w η_dot) (w := w) (S := η_dot) (fun i j ↦ rfl) hint Finset.univ v

/-- `mechCurvatureMatrix` is positive semidefinite when `w ≥ 0` a.e. -/
theorem posSemidef_mechCurvatureMatrix {P : Measure[mΩ] Ω} {w : Ω → ℝ} {η_dot : Ω → ι → ℝ}
    (hw : ∀ᵐ ω ∂P, 0 ≤ w ω) (hint : ∀ i j, Integrable (fun ω ↦ w ω * η_dot ω i * η_dot ω j) P) :
    (mechCurvatureMatrix P w η_dot).PosSemidef := by
  refine ⟨isHermitian_mechCurvatureMatrix P w η_dot, fun x ↦ ?_⟩
  have h := sum_quad_mul_eq_integral (M := mechCurvatureMatrix P w η_dot) (w := w) (S := η_dot)
    (fun i j ↦ rfl) hint x.support x
  simp only [Finsupp.sum] at h ⊢
  rw [h]; exact integral_nonneg_of_ae (hw.mono fun ω hω ↦ mul_nonneg hω (sq_nonneg _))

/-- `weightedCondVarMatrix` is positive semidefinite when `r ≥ 0` a.e. -/
theorem posSemidef_weightedCondVarMatrix {P : Measure[mΩ] Ω} (mY : MeasurableSpace Ω)
    {r : Ω → ℝ} {S : Ω → ι → ℝ} (hr : ∀ᵐ ω ∂P, 0 ≤ r ω)
    (hint : ∀ i j, Integrable (fun ω ↦
      r ω * (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j)) P) :
    (weightedCondVarMatrix P mY r S).PosSemidef := posSemidef_mechCurvatureMatrix hr hint

/-- `mechCurvatureMatrix` vanishes identically when `η_dot = 0`. -/
@[simp, grind =] lemma mechCurvatureMatrix_zero_right (P : Measure[mΩ] Ω) (w : Ω → ℝ) :
    mechCurvatureMatrix P w (0 : Ω → ι → ℝ) = 0 := by ext i j; simp [mechCurvatureMatrix_apply]

/-- With unit weight `1`, `weightedCondVarMatrix` reduces to `condVarMatrix`. -/
@[simp, grind =] lemma weightedCondVarMatrix_one (P : Measure[mΩ] Ω) (mY : MeasurableSpace Ω)
    (S : Ω → ι → ℝ) : weightedCondVarMatrix P mY (fun _ ↦ 1) S = condVarMatrix P mY S := by
  ext i j; simp [weightedCondVarMatrix_apply, condVarMatrix_apply]

/-- For a constant probability `γ`,
`weightedCondVarMatrix P mY (fun _ ↦ γ) S = γ • condVarMatrix P mY S`. -/
theorem weightedCondVarMatrix_const (P : Measure[mΩ] Ω) (mY : MeasurableSpace Ω)
    (γ : ℝ) (S : Ω → ι → ℝ) :
    weightedCondVarMatrix P mY (fun _ ↦ γ) S = γ • condVarMatrix P mY S := by
  ext i j
  simp only [weightedCondVarMatrix_apply, Matrix.smul_apply, condVarMatrix_apply, smul_eq_mul]
  rw [show (fun ω ↦ γ * (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j)) =
      fun ω ↦ γ * ((S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j)) from
    by ext ω; ring, integral_const_mul]

/-- Complementary identity
`condVarMatrix P mY S - weightedCondVarMatrix P mY r S = weightedCondVarMatrix P mY (1 - r) S`. -/
theorem condVarMatrix_sub_weighted_eq {P : Measure[mΩ] Ω} (mY : MeasurableSpace Ω)
    {r : Ω → ℝ} {S : Ω → ι → ℝ}
    (hint₁ : ∀ i j, Integrable (fun ω ↦
      (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j)) P)
    (hint₂ : ∀ i j, Integrable (fun ω ↦
      r ω * (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j)) P) :
    condVarMatrix P mY S - weightedCondVarMatrix P mY r S =
      weightedCondVarMatrix P mY (fun ω ↦ 1 - r ω) S := by
  ext i j; simp only [Matrix.sub_apply, condVarMatrix_apply, weightedCondVarMatrix_apply]
  rw [← integral_sub (hint₁ i j) (hint₂ i j)]; congr 1 with ω; ring

/-- When `r ≤ 1` a.e., `weightedCondVarMatrix P mY r S ≤ condVarMatrix P mY S`. -/
theorem weightedCondVarMatrix_le_condVarMatrix {P : Measure[mΩ] Ω} (mY : MeasurableSpace Ω)
    {r : Ω → ℝ} {S : Ω → ι → ℝ} (hr : ∀ᵐ ω ∂P, r ω ≤ 1)
    (hint₁ : ∀ i j, Integrable (fun ω ↦
      (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j)) P)
    (hint₂ : ∀ i j, Integrable (fun ω ↦
      r ω * (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j)) P) :
    weightedCondVarMatrix P mY r S ≤ condVarMatrix P mY S := by
  rw [Matrix.le_iff, condVarMatrix_sub_weighted_eq mY hint₁ hint₂]
  refine posSemidef_weightedCondVarMatrix mY (hr.mono fun ω hω ↦ sub_nonneg.2 hω) fun i j ↦ ?_
  rw [show (fun ω ↦ (1 - r ω) * (S ω i - condMeanScore P mY S ω i) *
      (S ω j - condMeanScore P mY S ω j)) =
      fun ω ↦ (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j) -
        r ω * (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j) from
    by ext ω; ring]
  exact (hint₁ i j).sub (hint₂ i j)

/-- Pull-out form of `weightedCondVarMatrix` when `r` is `mY`-strongly measurable. -/
theorem weightedCondVarMatrix_eq_integral_mul_condExp {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {mY : MeasurableSpace Ω} (hmY : mY ≤ mΩ) {r : Ω → ℝ} (hr : StronglyMeasurable[mY] r)
    {S : Ω → ι → ℝ} (hS : ∀ i, MemLp (fun ω ↦ S ω i) 2 P)
    (hint : ∀ i j, Integrable (fun ω ↦
      r ω * (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j)) P)
    (i j : ι) :
    weightedCondVarMatrix P mY r S i j =
      ∫ ω, r ω * (P[fun ω' ↦ (S ω' i - condMeanScore P mY S ω' i) *
        (S ω' j - condMeanScore P mY S ω' j) | mY]) ω ∂P := by
  have hR_int : Integrable (fun ω ↦
      (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j)) P :=
    ((hS i).sub (memLp_condMeanScore (hS i))).integrable_mul
      ((hS j).sub (memLp_condMeanScore (hS j)))
  rw [weightedCondVarMatrix_apply,
    show (fun ω ↦ r ω * (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j)) =
      r * fun ω ↦ (S ω i - condMeanScore P mY S ω i) * (S ω j - condMeanScore P mY S ω j) from
      by ext ω; simp [Pi.mul_apply, mul_assoc],
    ← integral_condExp hmY]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hr
    ((hint i j).congr (ae_of_all P fun ω ↦ by simp [Pi.mul_apply, mul_assoc])) hR_int)

end WeightedAndMechanism

/-! ### Observed-Data Score and Ahfock–McLachlan Information Decomposition -/

section ObservedScoreAndDecomp

variable {Ω ι 𝒴 : Type*} {g : ℕ}

/-- Observed-data unit score:
`(1 - M) * S_c + M * S_y + q * η_dot`, matching the Fréchet derivative of `obsUnitLogLik`. -/
def obsScore (S_c S_y : Ω → ι → ℝ) (M : Ω → Bool) (q : Ω → ℝ) (η_dot : Ω → ι → ℝ)
    (ω : Ω) (i : ι) : ℝ :=
  (1 - mInd (M ω)) * S_c ω i + mInd (M ω) * S_y ω i + q ω * η_dot ω i

/-- Definitional unfolding of `obsScore`. -/
lemma obsScore_def (S_c S_y : Ω → ι → ℝ) (M : Ω → Bool) (q : Ω → ℝ) (η_dot : Ω → ι → ℝ)
    (ω : Ω) (i : ι) : obsScore S_c S_y M q η_dot ω i =
      (1 - mInd (M ω)) * S_c ω i + mInd (M ω) * S_y ω i + q ω * η_dot ω i := by rfl

/-- Evaluation of `obsScore` when the label is missing (`M ω = true`). -/
@[simp, grind =] lemma obsScore_true (S_c S_y : Ω → ι → ℝ) {M : Ω → Bool} (q : Ω → ℝ)
    (η_dot : Ω → ι → ℝ) {ω : Ω} (hM : M ω = true) (i : ι) :
    obsScore S_c S_y M q η_dot ω i = S_y ω i + q ω * η_dot ω i := by simp [obsScore_def, hM]

/-- Evaluation of `obsScore` when the label is observed (`M ω = false`). -/
@[simp, grind =] lemma obsScore_false (S_c S_y : Ω → ι → ℝ) {M : Ω → Bool} (q : Ω → ℝ)
    (η_dot : Ω → ι → ℝ) {ω : Ω} (hM : M ω = false) (i : ι) :
    obsScore S_c S_y M q η_dot ω i = S_c ω i + q ω * η_dot ω i := by simp [obsScore_def, hM]

/-- Orthogonal three-term decomposition of `obsScore`. -/
lemma obsScore_eq_components (S_c S_y : Ω → ι → ℝ) (M : Ω → Bool) (q : Ω → ℝ)
    (η_dot : Ω → ι → ℝ) (ω : Ω) (i : ι) : obsScore S_c S_y M q η_dot ω i =
      S_y ω i + (1 - mInd (M ω)) * (S_c ω i - S_y ω i) + q ω * η_dot ω i := by
  rw [obsScore_def]; ring

/-- Bridge between `obsScore` and the Fréchet derivative of `obsUnitLogLik` from `Setup.lean`. -/
theorem obsScore_eq_fderiv_obsUnitLogLik
    {Θ Ξ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {p : Θ → 𝒴 → Fin g → ℝ} {h h' : ℝ → ℝ} {η : Θ → Ξ → 𝒴 → ℝ}
    {θ : Θ} {ξ : Ξ} {Y : Ω → 𝒴} {Z : Ω → Fin g} {M : Ω → Bool} {ω : Ω} (e : ι → Θ)
    (hp_diff : ∀ w : Fin g, DifferentiableAt ℝ (fun t ↦ p t (Y ω) w) θ)
    (hp_pos : ∀ w : Fin g, 0 < p θ (Y ω) w) (hη_diff : DifferentiableAt ℝ (fun t ↦ η t ξ (Y ω)) θ)
    (hh_diff : HasDerivAt h (h' (η θ ξ (Y ω))) (η θ ξ (Y ω)))
    (hh_pos : 0 < h (η θ ξ (Y ω))) (hh_lt_one : h (η θ ξ (Y ω)) < 1) (i : ι) :
    obsScore (fun ω' j ↦ fderiv ℝ (fun t ↦ Real.log (p t (Y ω') (Z ω'))) θ (e j))
        (fun ω' j ↦ fderiv ℝ (fun t ↦ Real.log (marginalDensity p t (Y ω'))) θ (e j))
        M (fun ω' ↦ mechResidual h h' (η θ ξ (Y ω')) (M ω'))
        (fun ω' j ↦ fderiv ℝ (fun t ↦ η t ξ (Y ω')) θ (e j)) ω i =
      fderiv ℝ (fun t ↦ obsUnitLogLik p (missingProb h η) t ξ (Y ω) (Z ω) (M ω)) θ (e i) := by
  have hp_fd : ∀ w : Fin g,
      HasFDerivAt (fun t ↦ p t (Y ω) w) (fderiv ℝ (fun t ↦ p t (Y ω) w) θ) θ :=
    fun w ↦ (hp_diff w).hasFDerivAt
  have h_obs := hasFDerivAt_obsUnitLogLik (z := Z ω) (m := M ω)
    hp_fd hp_pos hη_diff.hasFDerivAt hh_diff hh_pos hh_lt_one
  have h_c : HasFDerivAt (fun t ↦ Real.log (p t (Y ω) (Z ω)))
      ((p θ (Y ω) (Z ω))⁻¹ • fderiv ℝ (fun t ↦ p t (Y ω) (Z ω)) θ) θ :=
    (hp_fd (Z ω)).log (hp_pos (Z ω)).ne'
  rw [h_obs.fderiv, obsScore_def, h_c.fderiv, (hasFDerivAt_log_marginalDensity hp_fd hp_pos).fderiv]
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]

section BoolBranches

variable {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒴] {P : Measure[mΩ] Ω}

private lemma measurable_mechResidual {h h' : ℝ → ℝ} (hh'_meas : Measurable h')
    {η r : 𝒴 → ℝ} (hr_meas : Measurable r) (hη_meas : Measurable η)
    (hr_eq : ∀ y, r y = h (η y)) (b : Bool) : Measurable (fun y ↦ mechResidual h h' (η y) b) := by
  have hh_meas : Measurable (fun y ↦ h (η y)) := (funext fun y ↦ (hr_eq y).symm) ▸ hr_meas
  cases b <;> simp only [mechResidual_def, mInd_false, mInd_true] <;>
    exact ((measurable_const.sub hh_meas).div (hh_meas.mul (measurable_const.sub hh_meas))).mul
      (hh'_meas.comp hη_meas)

private lemma measurable_mechWeight {h h' : ℝ → ℝ} (hh'_meas : Measurable h')
    {η r : 𝒴 → ℝ} (hr_meas : Measurable r) (hη_meas : Measurable η)
    (hr_eq : ∀ y, r y = h (η y)) : Measurable (fun y ↦ mechWeight h h' (η y)) := by
  have hh_meas : Measurable (fun y ↦ h (η y)) := (funext fun y ↦ (hr_eq y).symm) ▸ hr_meas
  simp only [mechWeight_def]
  exact ((hh'_meas.comp hη_meas).pow_const 2).div (hh_meas.mul (measurable_const.sub hh_meas))

private lemma tendsto_integral_indicator_pair {Y : Ω → 𝒴} (hY : Measurable Y)
    {u_true u_false : 𝒴 → ℝ} (hu_true : Measurable u_true) (hu_false : Measurable u_false)
    {f : Ω → ℝ} (hf : Integrable f P) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, ({ω' | |u_true (Y ω')| ≤ (n : ℝ) ∧ |u_false (Y ω')| ≤ (n : ℝ)}).indicator f ω ∂P)
      atTop (𝓝 (∫ ω, f ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f ω‖) (fun n ↦ hf.1.indicator
    ((measurableSet_le (continuous_abs.measurable.comp (hu_true.comp hY)) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp (hu_false.comp hY)) measurable_const)))
    hf.norm (fun n ↦ ae_of_all P fun ω ↦ ?_) (ae_of_all P fun ω ↦ ?_)
  · by_cases hω : ω ∈ {ω' | |u_true (Y ω')| ≤ (n : ℝ) ∧ |u_false (Y ω')| ≤ (n : ℝ)} <;>
      simp [hω]
  · obtain ⟨n1, hn1⟩ := exists_nat_ge |u_true (Y ω)|
    obtain ⟨n2, hn2⟩ := exists_nat_ge |u_false (Y ω)|
    refine tendsto_atTop_of_eventually_const (i₀ := max n1 n2) fun n hn ↦ ?_
    have hωB : ω ∈ {ω' | |u_true (Y ω')| ≤ (n : ℝ) ∧ |u_false (Y ω')| ≤ (n : ℝ)} :=
      ⟨hn1.trans (Nat.cast_le.2 ((le_max_left _ _).trans hn)),
       hn2.trans (Nat.cast_le.2 ((le_max_right _ _).trans hn))⟩
    simp [Set.indicator_of_mem hωB]

private lemma exists_measurable_comp_condMean {Y : Ω → 𝒴} {S_c : Ω → ι → ℝ} (i : ι) :
    ∃ s_y : 𝒴 → ℝ, Measurable s_y ∧
      (fun ω ↦ condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i) = s_y ∘ Y := by
  obtain ⟨s_y, hs_y, h_eq⟩ := StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c i)
  exact ⟨s_y, hs_y.measurable, h_eq⟩

private lemma condExp_mInd_ae_eq {Y : Ω → 𝒴} {M : Ω → Bool} {r : 𝒴 → ℝ}
    (hM_cond : P[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ r (Y ω)) :
    P[(M ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω ↦ r (Y ω) := by
  rw [show (M ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ mInd (M ω) from
    by ext ω; cases hω : M ω <;> simp [mInd_def, hω]]; exact hM_cond

private lemma memLp_obsResidual {Y : Ω → 𝒴} {M : Ω → Bool} (hM : Measurable M)
    {S_c : Ω → ι → ℝ} (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P) (i : ι) :
    MemLp (fun ω ↦ (1 - mInd (M ω)) *
      (S_c ω i - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i)) 2 P := by
  have hdiff := (hSc_L2 i).sub (memLp_condMeanScore (mY := MeasurableSpace.comap Y inferInstance)
    (hSc_L2 i))
  refine hdiff.of_le_mul (c := 1)
    (((measurable_const.sub ((measurable_of_countable mInd).comp hM)).aestronglyMeasurable).mul
      hdiff.aestronglyMeasurable) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, one_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (by cases M ω <;> simp [mInd_def])

private lemma integrable_one_sub_r_mul_condVar {Y : Ω → 𝒴} (hY : Measurable Y)
    {r : 𝒴 → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ y, 0 < r y) (hr_lt_one : ∀ y, r y < 1)
    {S_c : Ω → ι → ℝ} (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P) (a b : ι) :
    Integrable (fun ω ↦ (1 - r (Y ω)) *
      (S_c ω a - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω a) *
      (S_c ω b - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω b)) P := by
  have hr_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
      (fun ω ↦ 1 - r (Y ω)) :=
    ((measurable_const.sub hr_meas).comp (comap_measurable Y)).stronglyMeasurable
  have hV' : Integrable (fun ω ↦
      (S_c ω a - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω a) *
      (S_c ω b - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω b)) P :=
    ((hSc_L2 a).sub (memLp_condMeanScore (hSc_L2 a))).integrable_mul
      ((hSc_L2 b).sub (memLp_condMeanScore (hSc_L2 b)))
  refine hV'.norm.mono' (((hr_sm.mono (Measurable.comap_le hY)).aestronglyMeasurable).mul
    hV'.aestronglyMeasurable |>.congr (ae_of_all P fun ω ↦ by simp only [Pi.mul_apply]; ring))
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (by rw [abs_of_nonneg (sub_nonneg.2 (hr_lt_one _).le)]; exact sub_le_self 1 (hr_pos _).le)

variable [IsFiniteMeasure P] {Y : Ω → 𝒴} {M : Ω → Bool}

private lemma condExp_one_sub_mInd_ae_eq (hY : Measurable Y) (hM : Measurable M) {r : 𝒴 → ℝ}
    (hM_cond : P[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ r (Y ω)) :
    P[(M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω ↦ 1 - r (Y ω) := by
  have hmY : MeasurableSpace.comap Y inferInstance ≤ mΩ := Measurable.comap_le hY
  have hm_int : Integrable (fun ω ↦ mInd (M ω)) P := Integrable.of_bound
    ((measurable_of_countable mInd).comp hM).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mInd_nonneg _)]; exact mInd_le_one _)
  rw [show (M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) - fun ω ↦ mInd (M ω)
    from by ext ω; cases hω : M ω <;> simp [mInd_def, hω]]
  filter_upwards [condExp_sub (integrable_const (1 : ℝ)) hm_int
    (MeasurableSpace.comap Y inferInstance), hM_cond] with ω h1 h2
  have hconst : P[fun _ : Ω ↦ (1 : ℝ) | MeasurableSpace.comap Y inferInstance] =
      fun _ ↦ (1 : ℝ) := condExp_const hmY (1 : ℝ)
  simp only [Pi.sub_apply, hconst] at h1; rw [h1, h2]

private lemma condExp_bool_indicator_branch (hY : Measurable Y) (hM : Measurable M)
    {B : Set Ω} (hB : MeasurableSet[MeasurableSpace.comap Y inferInstance] B) (b : Bool)
    {u : 𝒴 → ℝ} (hu : Measurable u) (n : ℕ)
    (hbdd : ∀ᵐ ω ∂P, ‖B.indicator (fun ω ↦ u (Y ω)) ω‖ ≤ (n : ℝ)) :
    Integrable (fun ω ↦ B.indicator (fun ω ↦ u (Y ω)) ω *
      (M ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ)) ω) P ∧
    P[B.indicator (fun ω ↦ u (Y ω)) * (M ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      B.indicator (fun ω ↦ u (Y ω)) * P[(M ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Y inferInstance] := by
  have hmY : MeasurableSpace.comap Y inferInstance ≤ mΩ := Measurable.comap_le hY
  let ind : Ω → ℝ := (M ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
      (B.indicator (fun ω ↦ u (Y ω))) :=
    (hu.comp (comap_measurable Y)).stronglyMeasurable.indicator hB
  have hind_int : Integrable ind P := Integrable.of_bound
    (measurable_const.indicator (hM (measurableSet_singleton b))).aestronglyMeasurable 1
    (ae_of_all P fun ω ↦ by by_cases hMω : M ω = b <;> simp [ind, hMω])
  refine ⟨Integrable.of_bound (((hf_meas.mono hmY).aestronglyMeasurable).mul
    hind_int.aestronglyMeasurable) (n : ℝ) (hbdd.mono fun ω hω ↦ ?_),
    condExp_stronglyMeasurable_mul_of_bound hmY hf_meas hind_int n hbdd⟩
  have hi : ‖ind ω‖ ≤ 1 := by by_cases hMω : M ω = b <;> simp [ind, hMω]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hi).trans hω)

private lemma integral_condExp_bool_indicator_eq (hY : Measurable Y) (hM : Measurable M)
    {r : 𝒴 → ℝ} (hM_cond : P[fun ω ↦ mInd (M ω) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω ↦ r (Y ω))
    {u_true u_false : 𝒴 → ℝ} (hu_true : Measurable u_true) (hu_false : Measurable u_false)
    (n : ℕ) :
    ∫ ω, ({ω' | |u_true (Y ω')| ≤ (n : ℝ) ∧ |u_false (Y ω')| ≤ (n : ℝ)}).indicator
        (fun ω' ↦ if M ω' then u_true (Y ω') else u_false (Y ω')) ω ∂P =
      ∫ ω, ({ω' | |u_true (Y ω')| ≤ (n : ℝ) ∧ |u_false (Y ω')| ≤ (n : ℝ)}).indicator
        (fun ω' ↦ r (Y ω') * u_true (Y ω') + (1 - r (Y ω')) * u_false (Y ω')) ω ∂P := by
  have hmY : MeasurableSpace.comap Y inferInstance ≤ mΩ := Measurable.comap_le hY
  let B : Set Ω := {ω' | |u_true (Y ω')| ≤ (n : ℝ) ∧ |u_false (Y ω')| ≤ (n : ℝ)}
  have hB : MeasurableSet[MeasurableSpace.comap Y inferInstance] B :=
    ⟨{y | |u_true y| ≤ (n : ℝ) ∧ |u_false y| ≤ (n : ℝ)},
      (measurableSet_le (continuous_abs.measurable.comp hu_true) measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp hu_false) measurable_const), rfl⟩
  let bnd (u : 𝒴 → ℝ) (h : ∀ ω ∈ B, |u (Y ω)| ≤ (n : ℝ)) :
      ∀ᵐ ω ∂P, ‖B.indicator (fun ω ↦ u (Y ω)) ω‖ ≤ (n : ℝ) := ae_of_all P fun ω ↦ by
    by_cases hω : ω ∈ B <;> [simpa [Set.indicator_of_mem hω, Real.norm_eq_abs] using h ω hω;
      simp [Set.indicator_of_notMem hω, Nat.cast_nonneg n]]
  obtain ⟨hi1, hpull1⟩ := condExp_bool_indicator_branch hY hM hB true hu_true n
    (bnd _ fun _ h ↦ h.1)
  obtain ⟨hi0, hpull0⟩ := condExp_bool_indicator_branch hY hM hB false hu_false n
    (bnd _ fun _ h ↦ h.2)
  have hsplit : B.indicator (fun ω ↦ if M ω then u_true (Y ω) else u_false (Y ω)) =
      (fun ω ↦ B.indicator (fun ω ↦ u_true (Y ω)) ω *
          (M ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω) +
        (fun ω ↦ B.indicator (fun ω ↦ u_false (Y ω)) ω *
          (M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω; by_cases hω : ω ∈ B <;> [cases hMω : M ω <;> simp [hω, hMω]; simp [hω]]
  rw [← integral_condExp hmY, hsplit]
  refine integral_congr_ae ?_
  filter_upwards [condExp_add hi1 hi0 (MeasurableSpace.comap Y inferInstance), hpull1, hpull0,
    condExp_mInd_ae_eq hM_cond, condExp_one_sub_mInd_ae_eq hY hM hM_cond] with ω ha hp1 hp0 h1 h0
  change P[(fun ω' ↦ B.indicator (fun ω ↦ u_true (Y ω)) ω' *
        (M ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω') +
      (fun ω' ↦ B.indicator (fun ω ↦ u_false (Y ω)) ω' *
        (M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) ω') |
      MeasurableSpace.comap Y inferInstance] ω =
    B.indicator (fun ω' ↦ r (Y ω') * u_true (Y ω') + (1 - r (Y ω')) * u_false (Y ω')) ω
  rw [ha]
  change P[B.indicator (fun ω ↦ u_true (Y ω)) * (M ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap Y inferInstance] ω +
    P[B.indicator (fun ω ↦ u_false (Y ω)) * (M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap Y inferInstance] ω = _
  rw [hp1, hp0]; simp only [Pi.mul_apply]
  have h1' : P[(M ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap Y inferInstance] ω = r (Y ω) := h1
  have h0' : P[(M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap Y inferInstance] ω = 1 - r (Y ω) := h0
  rw [h1', h0']; by_cases hω : ω ∈ B
  · simp only [Set.indicator_of_mem hω]; ring
  · simp [Set.indicator_of_notMem hω]

private lemma integral_bool_branch_eq_zero_of_expectation_zero (hY : Measurable Y)
    (hM : Measurable M) {r : 𝒴 → ℝ} (hM_cond : P[fun ω ↦ mInd (M ω) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω ↦ r (Y ω))
    {u_true u_false : 𝒴 → ℝ} (hu_true : Measurable u_true) (hu_false : Measurable u_false)
    (hzero : ∀ y, r y * u_true y + (1 - r y) * u_false y = 0)
    (hint : Integrable (fun ω ↦ if M ω then u_true (Y ω) else u_false (Y ω)) P) :
    ∫ ω, (if M ω then u_true (Y ω) else u_false (Y ω)) ∂P = 0 := by
  have hF_int_zero : ∀ n : ℕ,
      ∫ ω, ({ω' | |u_true (Y ω')| ≤ (n : ℝ) ∧ |u_false (Y ω')| ≤ (n : ℝ)}).indicator
        (fun ω' ↦ if M ω' then u_true (Y ω') else u_false (Y ω')) ω ∂P = 0 := fun n ↦
    (integral_condExp_bool_indicator_eq hY hM hM_cond hu_true hu_false n).trans (by simp [hzero])
  have htend := tendsto_integral_indicator_pair hY hu_true hu_false hint
  simp_rw [hF_int_zero] at htend; exact (tendsto_const_nhds_iff.mp htend).symm

private lemma integrable_mechWeight_mul_sq (hY : Measurable Y) (hM : Measurable M)
    {r : 𝒴 → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ y, 0 < r y) (hr_lt_one : ∀ y, r y < 1)
    (hM_cond : P[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ r (Y ω)) {h h' : ℝ → ℝ} (hh'_meas : Measurable h') {η : 𝒴 → ℝ}
    (hη_meas : Measurable η) (hr_eq : ∀ y, r y = h (η y)) {η_d : 𝒴 → ι → ℝ}
    (hη_d : ∀ k, Measurable (fun y ↦ η_d y k)) {η_dot : Ω → ι → ℝ}
    (hη_dot_eq : ∀ ω k, η_dot ω k = η_d (Y ω) k)
    (hT3_L2 : ∀ k, MemLp (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω k) 2 P) (i : ι) :
    Integrable (fun ω ↦ mechWeight h h' (η (Y ω)) * η_dot ω i ^ 2) P := by
  let u_true : 𝒴 → ℝ := fun y ↦ (mechResidual h h' (η y) true * η_d y i) ^ 2
  let u_false : 𝒴 → ℝ := fun y ↦ (mechResidual h h' (η y) false * η_d y i) ^ 2
  have hu_true : Measurable u_true :=
    ((measurable_mechResidual hh'_meas hr_meas hη_meas hr_eq true).mul (hη_d i)).pow_const 2
  have hu_false : Measurable u_false :=
    ((measurable_mechResidual hh'_meas hr_meas hη_meas hr_eq false).mul (hη_d i)).pow_const 2
  let B : ℕ → Set Ω := fun n ↦ {ω | |u_true (Y ω)| ≤ (n : ℝ) ∧ |u_false (Y ω)| ≤ (n : ℝ)}
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    (measurableSet_le (continuous_abs.measurable.comp (hu_true.comp hY)) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp (hu_false.comp hY)) measurable_const)
  let f : Ω → ℝ := fun ω ↦ mechWeight h h' (η (Y ω)) * η_dot ω i ^ 2
  have hf_meas : Measurable f := by
    rw [show f = fun ω ↦ mechWeight h h' (η (Y ω)) * η_d (Y ω) i ^ 2 from
      by ext ω; simp [f, hη_dot_eq]]
    exact ((measurable_mechWeight hh'_meas hr_meas hη_meas hr_eq).comp hY).mul
      (((hη_d i).comp hY).pow_const 2)
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦
    mul_nonneg (mechWeight_nonneg (hr_eq _ ▸ hr_pos _) (hr_eq _ ▸ hr_lt_one _)) (sq_nonneg _)
  have hbranch : ∀ y, r y * u_true y + (1 - r y) * u_false y =
      mechWeight h h' (η y) * η_d y i ^ 2 := fun y ↦ by
    have hsq := mechResidual_sq_expectation_eq_mechWeight (h' := h')
      (hr_eq y ▸ hr_pos y).ne' (hr_eq y ▸ hr_lt_one y).ne
    rw [show r y * u_true y + (1 - r y) * u_false y =
        (h (η y) * mechResidual h h' (η y) true ^ 2 +
          (1 - h (η y)) * mechResidual h h' (η y) false ^ 2) * η_d y i ^ 2 from by
      simp only [u_true, u_false, hr_eq]; ring, hsq]
  let g : Ω → ℝ := fun ω ↦ (mechResidual h h' (η (Y ω)) (M ω) * η_dot ω i) ^ 2
  have hg_int : Integrable g P :=
    ((hT3_L2 i).integrable_mul (hT3_L2 i)).congr (ae_of_all P fun ω ↦ by simp [g, sq])
  have h_le_int : ∀ n : ℕ, ∫ ω, (B n).indicator f ω ∂P ≤ ∫ ω, g ω ∂P := fun n ↦ by
    have h_eq := integral_condExp_bool_indicator_eq hY hM hM_cond hu_true hu_false n
    rw [show (fun ω ↦ if M ω then u_true (Y ω) else u_false (Y ω)) = g from
        funext fun ω ↦ by cases hMω : M ω <;> simp [u_true, u_false, g, hMω, hη_dot_eq],
      show (fun ω ↦ r (Y ω) * u_true (Y ω) + (1 - r (Y ω)) * u_false (Y ω)) = f from
        funext fun ω ↦ by simp [hbranch (Y ω), f, hη_dot_eq]] at h_eq
    rw [← h_eq]
    refine integral_mono_of_nonneg
      (ae_of_all P fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) hg_int
      (ae_of_all P fun ω ↦ ?_)
    by_cases hω : ω ∈ B n <;> [rw [Set.indicator_of_mem hω];
      · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _]
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal ((B n).indicator f ω)
  have hF_mono : ∀ ω, Monotone (fun n ↦ F n ω) := fun ω m n hmn ↦ by
    apply ENNReal.ofReal_le_ofReal; by_cases hωm : ω ∈ B m
    · have hωn : ω ∈ B n := ⟨hωm.1.trans (Nat.cast_le.2 hmn), hωm.2.trans (Nat.cast_le.2 hmn)⟩
      simp [Set.indicator_of_mem hωm, Set.indicator_of_mem hωn]
    · simp only [Set.indicator_of_notMem hωm]; exact Set.indicator_nonneg (fun _ _ ↦ hf_nn _) _
  have hF_lim : ∀ ω, Tendsto (fun n ↦ F n ω) atTop (𝓝 (ENNReal.ofReal (f ω))) := fun ω ↦ by
    obtain ⟨n1, hn1⟩ := exists_nat_ge |u_true (Y ω)|
    obtain ⟨n2, hn2⟩ := exists_nat_ge |u_false (Y ω)|
    refine tendsto_atTop_of_eventually_const (i₀ := max n1 n2) fun n hn ↦ ?_
    have hωB : ω ∈ B n := ⟨hn1.trans (Nat.cast_le.2 ((le_max_left _ _).trans hn)),
      hn2.trans (Nat.cast_le.2 ((le_max_right _ _).trans hn))⟩
    simp [F, Set.indicator_of_mem hωB]
  have hF_lint_le : ∀ n, ∫⁻ ω, F n ω ∂P ≤ ENNReal.ofReal (∫ ω, g ω ∂P) := fun n ↦ by
    have hf_bn_int : Integrable ((B n).indicator f) P := by
      refine Integrable.of_bound (hf_meas.indicator (hB_meas n)).aestronglyMeasurable
        (2 * (n : ℝ)) (ae_of_all P fun ω ↦ ?_)
      by_cases hω : ω ∈ B n
      · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (hf_nn ω)]
        have h_eq : f ω = r (Y ω) * u_true (Y ω) + (1 - r (Y ω)) * u_false (Y ω) := by
          simp [f, hbranch (Y ω), hη_dot_eq]
        linarith [mul_le_mul (hr_lt_one (Y ω)).le (abs_le.1 hω.1).2 (sq_nonneg _) zero_le_one,
          mul_le_mul (sub_le_self 1 (hr_pos (Y ω)).le) (abs_le.1 hω.2).2 (sq_nonneg _) zero_le_one]
      · rw [Set.indicator_of_notMem hω, norm_zero]; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hf_bn_int
      (ae_of_all P fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) _)]
    exact ENNReal.ofReal_le_ofReal (h_le_int n)
  have htend := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (ENNReal.measurable_ofReal.comp (hf_meas.indicator (hB_meas n))).aemeasurable)
    (ae_of_all P hF_mono) (ae_of_all P hF_lim)
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr fun ω ↦ Real.eNorm_of_nonneg (hf_nn ω)]
  exact (le_of_tendsto htend (Eventually.of_forall hF_lint_le)).trans_lt ENNReal.ofReal_lt_top

private lemma integrable_mechWeight_mul (hY : Measurable Y) (hM : Measurable M)
    {r : 𝒴 → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ y, 0 < r y) (hr_lt_one : ∀ y, r y < 1)
    (hM_cond : P[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ r (Y ω)) {h h' : ℝ → ℝ} (hh'_meas : Measurable h') {η : 𝒴 → ℝ}
    (hη_meas : Measurable η) (hr_eq : ∀ y, r y = h (η y)) {η_d : 𝒴 → ι → ℝ}
    (hη_d : ∀ k, Measurable (fun y ↦ η_d y k)) {η_dot : Ω → ι → ℝ}
    (hη_dot_eq : ∀ ω k, η_dot ω k = η_d (Y ω) k)
    (hT3_L2 : ∀ k, MemLp (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω k) 2 P)
    (i j : ι) : Integrable (fun ω ↦ mechWeight h h' (η (Y ω)) * η_dot ω i * η_dot ω j) P := by
  have hf_meas : AEStronglyMeasurable
      (fun ω ↦ mechWeight h h' (η (Y ω)) * η_dot ω i * η_dot ω j) P := by
    rw [show (fun ω ↦ mechWeight h h' (η (Y ω)) * η_dot ω i * η_dot ω j) =
        fun ω ↦ mechWeight h h' (η (Y ω)) * η_d (Y ω) i * η_d (Y ω) j from
      by ext ω; simp [hη_dot_eq]]
    exact ((((measurable_mechWeight hh'_meas hr_meas hη_meas hr_eq).comp hY).mul
      ((hη_d i).comp hY)).mul ((hη_d j).comp hY)).aestronglyMeasurable
  refine (((integrable_mechWeight_mul_sq hY hM hr_meas hr_pos hr_lt_one hM_cond hh'_meas hη_meas
      hr_eq hη_d hη_dot_eq hT3_L2 i).add
    (integrable_mechWeight_mul_sq hY hM hr_meas hr_pos hr_lt_one hM_cond hh'_meas hη_meas hr_eq
      hη_d hη_dot_eq hT3_L2 j)).div_const 2).mono' hf_meas (ae_of_all P fun ω ↦ ?_)
  have hw_nn : 0 ≤ mechWeight h h' (η (Y ω)) :=
    mechWeight_nonneg (hr_eq _ ▸ hr_pos _) (hr_eq _ ▸ hr_lt_one _)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw_nn]; simp only [Pi.add_apply]
  have h_amgm : 2 * (|η_dot ω i| * |η_dot ω j|) ≤ η_dot ω i ^ 2 + η_dot ω j ^ 2 := by
    nlinarith [sq_nonneg (|η_dot ω i| - |η_dot ω j|), sq_abs (η_dot ω i), sq_abs (η_dot ω j)]
  linarith [mul_le_mul_of_nonneg_left h_amgm hw_nn]

private lemma integral_mechTerm_mul_mechTerm (hY : Measurable Y) (hM : Measurable M)
    {r : 𝒴 → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ y, 0 < r y) (hr_lt_one : ∀ y, r y < 1)
    (hM_cond : P[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ r (Y ω)) {h h' : ℝ → ℝ} (hh'_meas : Measurable h') {η : 𝒴 → ℝ}
    (hη_meas : Measurable η) (hr_eq : ∀ y, r y = h (η y)) {η_d : 𝒴 → ι → ℝ}
    (hη_d : ∀ k, Measurable (fun y ↦ η_d y k)) {η_dot : Ω → ι → ℝ}
    (hη_dot_eq : ∀ ω k, η_dot ω k = η_d (Y ω) k)
    (hT3_L2 : ∀ k, MemLp (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω k) 2 P) (i j : ι) :
    ∫ ω, (mechResidual h h' (η (Y ω)) (M ω) * η_dot ω i) *
        (mechResidual h h' (η (Y ω)) (M ω) * η_dot ω j) ∂P =
      mechCurvatureMatrix P (fun ω ↦ mechWeight h h' (η (Y ω))) η_dot i j := by
  have hq_true := measurable_mechResidual hh'_meas hr_meas hη_meas hr_eq true
  have hq_false := measurable_mechResidual hh'_meas hr_meas hη_meas hr_eq false
  let u_true : 𝒴 → ℝ :=
    fun y ↦ mechResidual h h' (η y) true * η_d y i * (mechResidual h h' (η y) true * η_d y j)
  let u_false : 𝒴 → ℝ :=
    fun y ↦ mechResidual h h' (η y) false * η_d y i * (mechResidual h h' (η y) false * η_d y j)
  have hu_true : Measurable u_true := (hq_true.mul (hη_d i)).mul (hq_true.mul (hη_d j))
  have hu_false : Measurable u_false := (hq_false.mul (hη_d i)).mul (hq_false.mul (hη_d j))
  let lhs_fn : Ω → ℝ := fun ω ↦ (mechResidual h h' (η (Y ω)) (M ω) * η_dot ω i) *
    (mechResidual h h' (η (Y ω)) (M ω) * η_dot ω j)
  let rhs_fn : Ω → ℝ := fun ω ↦ mechWeight h h' (η (Y ω)) * η_dot ω i * η_dot ω j
  have hlhs_int : Integrable lhs_fn P := (hT3_L2 i).integrable_mul (hT3_L2 j)
  have h_Bn_eq : ∀ n : ℕ,
      ∫ ω, ({ω' | |u_true (Y ω')| ≤ (n : ℝ) ∧ |u_false (Y ω')| ≤ (n : ℝ)}).indicator lhs_fn ω ∂P =
      ∫ ω, ({ω' | |u_true (Y ω')| ≤ (n : ℝ) ∧ |u_false (Y ω')| ≤ (n : ℝ)}).indicator
        rhs_fn ω ∂P := fun n ↦ by
    have h_eq := integral_condExp_bool_indicator_eq hY hM hM_cond hu_true hu_false n
    rwa [show (fun ω ↦ if M ω then u_true (Y ω) else u_false (Y ω)) = lhs_fn from
        funext fun ω ↦ by cases hMω : M ω <;> simp [u_true, u_false, lhs_fn, hMω, hη_dot_eq],
      show (fun ω ↦ r (Y ω) * u_true (Y ω) + (1 - r (Y ω)) * u_false (Y ω)) = rhs_fn from
        funext fun ω ↦ by
          have hsq := mechResidual_sq_expectation_eq_mechWeight (h' := h')
            (hr_eq (Y ω) ▸ hr_pos (Y ω)).ne' (hr_eq (Y ω) ▸ hr_lt_one (Y ω)).ne
          rw [show r (Y ω) * u_true (Y ω) + (1 - r (Y ω)) * u_false (Y ω) =
              (h (η (Y ω)) * mechResidual h h' (η (Y ω)) true ^ 2 +
                (1 - h (η (Y ω))) * mechResidual h h' (η (Y ω)) false ^ 2) *
                  η_dot ω i * η_dot ω j from by
            simp only [u_true, u_false, hr_eq, hη_dot_eq]; ring, hsq]] at h_eq
  have htend_lhs := tendsto_integral_indicator_pair hY hu_true hu_false hlhs_int
  simp_rw [h_Bn_eq] at htend_lhs; rw [mechCurvatureMatrix_apply]
  exact tendsto_nhds_unique htend_lhs (tendsto_integral_indicator_pair hY hu_true hu_false
    (integrable_mechWeight_mul hY hM hr_meas hr_pos hr_lt_one hM_cond hh'_meas hη_meas hr_eq
      hη_d hη_dot_eq hT3_L2 i j))

private lemma integral_comp_Y_mul_mechTerm_eq_zero (hY : Measurable Y) (hM : Measurable M)
    {r : 𝒴 → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ y, 0 < r y) (hr_lt_one : ∀ y, r y < 1)
    (hM_cond : P[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ r (Y ω)) {h h' : ℝ → ℝ} (hh'_meas : Measurable h') {η : 𝒴 → ℝ}
    (hη_meas : Measurable η) (hr_eq : ∀ y, r y = h (η y)) {η_d : 𝒴 → ι → ℝ}
    (hη_d : ∀ k, Measurable (fun y ↦ η_d y k)) {η_dot : Ω → ι → ℝ}
    (hη_dot_eq : ∀ ω k, η_dot ω k = η_d (Y ω) k) (j : ι) {f_y : 𝒴 → ℝ} (hf_y : Measurable f_y)
    (hint_prod : Integrable
      (fun ω ↦ f_y (Y ω) * (mechResidual h h' (η (Y ω)) (M ω) * η_dot ω j)) P) :
    ∫ ω, f_y (Y ω) * (mechResidual h h' (η (Y ω)) (M ω) * η_dot ω j) ∂P = 0 := by
  let u_true : 𝒴 → ℝ := fun y ↦ f_y y * (mechResidual h h' (η y) true * η_d y j)
  let u_false : 𝒴 → ℝ := fun y ↦ f_y y * (mechResidual h h' (η y) false * η_d y j)
  have hzero : ∀ y, r y * u_true y + (1 - r y) * u_false y = 0 := fun y ↦ by
    have hmean := mechResidual_mean_zero (h' := h')
      (hr_eq y ▸ hr_pos y).ne' (hr_eq y ▸ hr_lt_one y).ne
    rw [show r y * u_true y + (1 - r y) * u_false y =
        f_y y * η_d y j * (h (η y) * mechResidual h h' (η y) true +
          (1 - h (η y)) * mechResidual h h' (η y) false) from by
      simp only [u_true, u_false, hr_eq]; ring, hmean, mul_zero]
  have h_eq : (fun ω ↦ if M ω then u_true (Y ω) else u_false (Y ω)) =
      fun ω ↦ f_y (Y ω) * (mechResidual h h' (η (Y ω)) (M ω) * η_dot ω j) := by
    ext ω; cases M ω <;> simp [u_true, u_false, hη_dot_eq]
  rw [← h_eq]
  exact integral_bool_branch_eq_zero_of_expectation_zero hY hM hM_cond
    (hf_y.mul ((measurable_mechResidual hh'_meas hr_meas hη_meas hr_eq true).mul (hη_d j)))
    (hf_y.mul ((measurable_mechResidual hh'_meas hr_meas hη_meas hr_eq false).mul (hη_d j)))
    hzero (by rwa [h_eq])

end BoolBranches

section MAR

variable [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒴]
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
private lemma integrable_mul_indZ_comp {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {w : Ω → ℝ} (hw : Measurable w) (hwb : ∀ ω, |w ω| ≤ 1)
    {v : 𝒴 → Fin g → ℝ} (hv : ∀ z, Measurable (fun y ↦ v y z))
    (hV_int : Integrable (fun ω ↦ v (Y ω) (Z ω)) P) (z : Fin g) :
    Integrable (fun ω ↦ w ω * (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω * v (Y ω) (Z ω)) P := by
  let indZ : Ω → ℝ := (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ))
  have h_eq : (fun ω ↦ w ω * indZ ω * v (Y ω) (Z ω)) = fun ω ↦ w ω * indZ ω * v (Y ω) z := by
    ext ω; by_cases hZω : Z ω = z <;> [rw [hZω]; simp [indZ, Set.indicator_of_notMem, hZω]]
  rw [h_eq]
  refine hV_int.norm.mono' (((hw.mul (measurable_const.indicator
    (hZ (measurableSet_singleton z)))).mul ((hv z).comp hY)).aestronglyMeasurable)
    (ae_of_all P fun ω ↦ ?_)
  rw [← congr_fun h_eq ω, Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_right (abs_nonneg _) (by by_cases hZω : Z ω = z <;> simp [indZ, hZω])).trans
      (hwb ω))

omit [StandardBorelSpace Ω] in
private lemma condExp_mul_indZ_v_eq {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {w : Ω → ℝ} (hw : Measurable w) (hwb : ∀ ω, |w ω| ≤ 1)
    {v : 𝒴 → Fin g → ℝ} (hv : ∀ z, Measurable (fun y ↦ v y z))
    (hV_int : Integrable (fun ω ↦ v (Y ω) (Z ω)) P) (z : Fin g) :
    P[fun ω ↦ w ω * (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω * v (Y ω) (Z ω) |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ v (Y ω) z * P[fun ω' ↦ w ω' * (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω' |
        MeasurableSpace.comap Y inferInstance] ω := by
  have hmY : MeasurableSpace.comap Y inferInstance ≤ mΩ := Measurable.comap_le hY
  let indZ : Ω → ℝ := (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ))
  have hwz_int : Integrable (fun ω ↦ w ω * indZ ω) P :=
    Integrable.of_bound ((hw.mul (measurable_const.indicator
      (hZ (measurableSet_singleton z)))).aestronglyMeasurable) 1 (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hz1 : |indZ ω| ≤ 1 := by by_cases hZω : Z ω = z <;> simp [indZ, hZω]
        exact (mul_le_of_le_one_right (abs_nonneg _) hz1).trans (hwb ω))
  have h_int := integrable_mul_indZ_comp hY hZ hw hwb hv hV_int z
  let A : ℕ → Set Ω := fun n ↦ {ω | |v (Y ω) z| ≤ (n : ℝ)}
  have hA_meas : ∀ n, MeasurableSet[MeasurableSpace.comap Y inferInstance] (A n) := fun n ↦
    ⟨{y | |v y z| ≤ (n : ℝ)},
      measurableSet_le (continuous_abs.measurable.comp (hv z)) measurable_const, rfl⟩
  have h_ae_n : ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ A n →
      P[fun ω' ↦ w ω' * indZ ω' * v (Y ω') (Z ω') | MeasurableSpace.comap Y inferInstance] ω =
        v (Y ω) z * P[fun ω' ↦ w ω' * indZ ω' | MeasurableSpace.comap Y inferInstance] ω := by
    intro n
    let g_n : Ω → ℝ := (A n).indicator (fun ω ↦ v (Y ω) z)
    have hg_n_meas : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] g_n :=
      ((hv z).comp (comap_measurable Y)).stronglyMeasurable.indicator (hA_meas n)
    have hg_n_bdd : ∀ᵐ ω ∂P, ‖g_n ω‖ ≤ (n : ℝ) := ae_of_all P fun ω ↦ by
      by_cases hω : ω ∈ A n
      · dsimp only [g_n]; rw [Set.indicator_of_mem hω, Real.norm_eq_abs]; exact hω
      · simp [g_n, Set.indicator_of_notMem hω, Nat.cast_nonneg n]
    have h_eq : (fun ω ↦ g_n ω * (w ω * indZ ω)) =
        (A n).indicator (fun ω ↦ w ω * indZ ω * v (Y ω) (Z ω)) := by
      ext ω; by_cases hω : ω ∈ A n
      · by_cases hZω : Z ω = z <;> [simp [g_n, hω, indZ, hZω]; simp [g_n, hω, indZ, hZω]]; ring
      · simp [g_n, hω]
    have h_ce := condExp_indicator h_int (hA_meas n); rw [← h_eq] at h_ce
    filter_upwards [h_ce, condExp_stronglyMeasurable_mul_of_bound hmY hg_n_meas hwz_int n hg_n_bdd]
      with ω hc hp hω
    simpa only [g_n, Set.indicator_of_mem hω, Pi.mul_apply] using hc.symm.trans hp
  rw [← ae_all_iff] at h_ae_n; filter_upwards [h_ae_n] with ω hω
  obtain ⟨n, hn⟩ := exists_nat_ge |v (Y ω) z|; exact hω n hn

private lemma condExp_indicator_M_mul_comp {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {M : Ω → Bool} (hM : Measurable M)
    (hMAR : M ⟂ᵢ[Y, hY; P] Z) (b : Bool) {v : 𝒴 → Fin g → ℝ}
    (hv : ∀ z, Measurable (fun y ↦ v y z)) (hV_int : Integrable (fun ω ↦ v (Y ω) (Z ω)) P) :
    P[fun ω ↦ (M ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ)) ω * v (Y ω) (Z ω) |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ P[(M ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap Y inferInstance] ω *
        P[fun ω' ↦ v (Y ω') (Z ω') | MeasurableSpace.comap Y inferInstance] ω := by
  let indM : Ω → ℝ := (M ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ))
  let indZ : Fin g → Ω → ℝ := fun z ↦ (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ))
  have h_indM : Measurable indM := measurable_const.indicator (hM (measurableSet_singleton b))
  have hm1 : ∀ ω, |indM ω| ≤ 1 := fun ω ↦ by by_cases hMω : M ω = b <;> simp [indM, hMω]
  have h_int1 := integrable_mul_indZ_comp hY hZ h_indM hm1 hv hV_int
  have h_int2 := integrable_mul_indZ_comp hY hZ (w := fun _ ↦ (1 : ℝ)) measurable_const
    (fun _ ↦ by norm_num) hv hV_int
  have h_term : ∀ z : Fin g,
      P[fun ω ↦ indM ω * indZ z ω * v (Y ω) (Z ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        fun ω ↦ P[indM | MeasurableSpace.comap Y inferInstance] ω *
          P[fun ω' ↦ indZ z ω' * v (Y ω') (Z ω') | MeasurableSpace.comap Y inferInstance] ω := by
    intro z
    have h1 := condExp_mul_indZ_v_eq hY hZ h_indM hm1 hv hV_int z
    have h2 := condExp_mul_indZ_v_eq hY hZ (w := fun _ ↦ (1 : ℝ)) measurable_const
      (fun _ ↦ by norm_num) hv hV_int z
    have h_mar := (condIndepFun_iff_condExp_inter_preimage_eq_mul hM hZ).mp hMAR
      {b} {z} (measurableSet_singleton b) (measurableSet_singleton z)
    have h_ind_inter : (fun ω ↦ indM ω * indZ z ω) =
        (M ⁻¹' {b} ∩ Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hMω : M ω = b <;> by_cases hZω : Z ω = z <;> simp [indM, indZ, hMω, hZω]
    filter_upwards [h1, h2, h_mar] with ω ha hb hmar
    have hb' : P[fun ω' ↦ indZ z ω' * v (Y ω') (Z ω') |
          MeasurableSpace.comap Y inferInstance] ω =
        v (Y ω) z * P[indZ z | MeasurableSpace.comap Y inferInstance] ω := by
      simpa only [one_mul] using hb
    rw [ha, hb', h_ind_inter, hmar]; ring
  have h_sum_1 : ∀ ω, ∑ z : Fin g, indZ z ω = 1 := fun ω ↦ by
    rw [Finset.sum_eq_single (Z ω)]
    · simp [indZ]
    · intro z _ hne; simp [indZ, hne.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have h_sum_lhs : P[fun ω ↦ indM ω * v (Y ω) (Z ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      ∑ z : Fin g, P[fun ω ↦ indM ω * indZ z ω * v (Y ω) (Z ω) |
        MeasurableSpace.comap Y inferInstance] := by
    rw [show (fun ω ↦ indM ω * v (Y ω) (Z ω)) =
        ∑ z : Fin g, fun ω ↦ indM ω * indZ z ω * v (Y ω) (Z ω) from by
      ext ω; simp only [Finset.sum_apply, ← Finset.sum_mul, ← Finset.mul_sum, h_sum_1 ω, mul_one]]
    exact condExp_finsetSum (fun z _ ↦ h_int1 z) (MeasurableSpace.comap Y inferInstance)
  have h_sum_rhs : P[fun ω ↦ v (Y ω) (Z ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      ∑ z : Fin g, P[fun ω ↦ indZ z ω * v (Y ω) (Z ω) |
        MeasurableSpace.comap Y inferInstance] := by
    rw [show (fun ω ↦ v (Y ω) (Z ω)) = ∑ z : Fin g, fun ω ↦ indZ z ω * v (Y ω) (Z ω) from by
      ext ω; simp only [Finset.sum_apply, ← Finset.sum_mul, h_sum_1 ω, one_mul]]
    simpa only [one_mul] using condExp_finsetSum (fun z _ ↦ h_int2 z)
      (MeasurableSpace.comap Y inferInstance)
  filter_upwards [h_sum_lhs, h_sum_rhs, ae_all_iff.2 h_term] with ω h1 h2 h3
  rw [h1, h2]; simp only [Finset.sum_apply]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ h3 z

/-- Conditional expectation of the observed-data score residual `(1 - M) * (S_c - S_y)` given `Y`
vanishes a.e. under the MAR hypothesis `M ⟂ᵢ[Y, hY; P] Z`. -/
theorem condExp_one_sub_mInd_mul_sub_condMean_eq_zero {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {M : Ω → Bool} (hM : Measurable M)
    (hMAR : M ⟂ᵢ[Y, hY; P] Z) {s_c : 𝒴 → Fin g → ι → ℝ}
    (hs_c : ∀ z i, Measurable (fun y ↦ s_c y z i)) {S_c : Ω → ι → ℝ}
    (hSc_eq : ∀ ω i, S_c ω i = s_c (Y ω) (Z ω) i)
    (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P) (i : ι) :
    P[fun ω ↦ (1 - mInd (M ω)) *
        (S_c ω i - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 := by
  obtain ⟨s_y, hs_y, hSy_eq⟩ := exists_measurable_comp_condMean (Y := Y) (P := P) (S_c := S_c) i
  let v : 𝒴 → Fin g → ℝ := fun y z ↦ s_c y z i - s_y y
  have hv : ∀ z, Measurable (fun y ↦ v y z) := fun z ↦ (hs_c z i).sub hs_y
  have hv_eq : (fun ω ↦ v (Y ω) (Z ω)) =
      fun ω ↦ S_c ω i - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i := by
    ext ω; have hsy := congr_fun hSy_eq ω; simp [v, hSc_eq, hsy]
  have hV_int : Integrable (fun ω ↦ v (Y ω) (Z ω)) P := by
    rw [hv_eq]; exact ((hSc_L2 i).sub (memLp_condMeanScore (hSc_L2 i))).integrable one_le_two
  have hR_cond : P[fun ω ↦ v (Y ω) (Z ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 := by
    rw [hv_eq]; exact condExp_sub_condMeanScore_eq_zero (Measurable.comap_le hY)
      ((hSc_L2 i).integrable one_le_two)
  rw [show (fun ω ↦ (1 - mInd (M ω)) *
        (S_c ω i - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i)) =
      fun ω ↦ (M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) ω * v (Y ω) (Z ω) from by
    ext ω; rw [← congr_fun hv_eq ω]; cases hω : M ω <;> simp [mInd_def, hω]]
  filter_upwards [condExp_indicator_M_mul_comp hY hZ hM hMAR false hv hV_int, hR_cond]
    with ω h1 h2; simp [h1, h2]

private lemma integral_condMean_mul_obsResidual_eq_zero {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {M : Ω → Bool} (hM : Measurable M)
    (hMAR : M ⟂ᵢ[Y, hY; P] Z) {s_c : 𝒴 → Fin g → ι → ℝ}
    (hs_c : ∀ z i, Measurable (fun y ↦ s_c y z i)) {S_c : Ω → ι → ℝ}
    (hSc_eq : ∀ ω i, S_c ω i = s_c (Y ω) (Z ω) i)
    (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P) (i j : ι) :
    ∫ ω, condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i *
      ((1 - mInd (M ω)) *
        (S_c ω j - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω j)) ∂P = 0 := by
  have hmY : MeasurableSpace.comap Y inferInstance ≤ mΩ := Measurable.comap_le hY
  have hT1 := memLp_condMeanScore (mY := MeasurableSpace.comap Y inferInstance) (hSc_L2 i)
  have hT2 := memLp_obsResidual (Y := Y) hM hSc_L2 j
  rw [← integral_condExp hmY (f := fun ω ↦
    condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i *
      ((1 - mInd (M ω)) *
        (S_c ω j - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω j)))]
  have hzero : P[fun ω ↦ condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i *
      ((1 - mInd (M ω)) *
        (S_c ω j - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω j)) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left
        (stronglyMeasurable_condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c i)
        (hT1.integrable_mul hT2) (hT2.integrable one_le_two),
      condExp_one_sub_mInd_mul_sub_condMean_eq_zero hY hZ hM hMAR hs_c hSc_eq hSc_L2 j]
      with ω h1 h2
    change P[(fun ω' ↦ condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω' i) *
        fun ω' ↦ (1 - mInd (M ω')) *
          (S_c ω' j - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω' j) |
        MeasurableSpace.comap Y inferInstance] ω = 0
    rw [h1]; exact mul_eq_zero_of_right _ h2
  rw [integral_congr_ae hzero]; simp

private lemma integral_obsResidual_mul_obsResidual {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {M : Ω → Bool} (hM : Measurable M)
    (hMAR : M ⟂ᵢ[Y, hY; P] Z) {r : 𝒴 → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ y, 0 < r y)
    (hr_lt_one : ∀ y, r y < 1) (hM_cond : P[fun ω ↦ mInd (M ω) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω ↦ r (Y ω)) {s_c : 𝒴 → Fin g → ι → ℝ}
    (hs_c : ∀ z i, Measurable (fun y ↦ s_c y z i)) {S_c : Ω → ι → ℝ}
    (hSc_eq : ∀ ω i, S_c ω i = s_c (Y ω) (Z ω) i)
    (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P) (i j : ι) :
    ∫ ω, ((1 - mInd (M ω)) *
        (S_c ω i - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i)) *
      ((1 - mInd (M ω)) *
        (S_c ω j - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω j)) ∂P =
      weightedCondVarMatrix P (MeasurableSpace.comap Y inferInstance)
        (fun ω ↦ 1 - r (Y ω)) S_c i j := by
  have hmY : MeasurableSpace.comap Y inferInstance ≤ mΩ := Measurable.comap_le hY
  obtain ⟨s_yi, hs_yi, hSyi_eq⟩ := exists_measurable_comp_condMean (Y := Y) (P := P) (S_c := S_c) i
  obtain ⟨s_yj, hs_yj, hSyj_eq⟩ := exists_measurable_comp_condMean (Y := Y) (P := P) (S_c := S_c) j
  let v : 𝒴 → Fin g → ℝ := fun y z ↦ (s_c y z i - s_yi y) * (s_c y z j - s_yj y)
  have hv : ∀ z, Measurable (fun y ↦ v y z) :=
    fun z ↦ ((hs_c z i).sub hs_yi).mul ((hs_c z j).sub hs_yj)
  have hv_eq : (fun ω ↦ v (Y ω) (Z ω)) =
      fun ω ↦ (S_c ω i - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i) *
        (S_c ω j - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω j) := by
    ext ω; have hi := congr_fun hSyi_eq ω; have hj := congr_fun hSyj_eq ω; simp [v, hSc_eq, hi, hj]
  have hV_int : Integrable (fun ω ↦ v (Y ω) (Z ω)) P := by
    rw [hv_eq]; exact ((hSc_L2 i).sub (memLp_condMeanScore (hSc_L2 i))).integrable_mul
      ((hSc_L2 j).sub (memLp_condMeanScore (hSc_L2 j)))
  have hr_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] (fun ω ↦ 1 - r (Y ω)) :=
    ((measurable_const.sub hr_meas).comp (comap_measurable Y)).stronglyMeasurable
  rw [weightedCondVarMatrix_eq_integral_mul_condExp hmY hr_sm hSc_L2 (r := fun ω ↦ 1 - r (Y ω))
      (fun a b ↦ integrable_one_sub_r_mul_condVar hY hr_meas hr_pos hr_lt_one hSc_L2 a b) i j,
    show (fun ω ↦ ((1 - mInd (M ω)) *
          (S_c ω i - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i)) *
        ((1 - mInd (M ω)) *
          (S_c ω j - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω j))) =
      fun ω ↦ (M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) ω * v (Y ω) (Z ω) from by
      ext ω; rw [congr_fun hv_eq ω]; cases hω : M ω <;> simp [mInd_def, hω],
    ← integral_condExp hmY]
  refine integral_congr_ae ?_
  filter_upwards [condExp_indicator_M_mul_comp hY hZ hM hMAR false hv hV_int,
    condExp_one_sub_mInd_ae_eq hY hM hM_cond] with ω h1 h2
  rw [h1, h2, ← hv_eq]

private lemma integral_obsResidual_mul_mechTerm_eq_zero {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {M : Ω → Bool} (hM : Measurable M)
    (hMAR : M ⟂ᵢ[Y, hY; P] Z) {r : 𝒴 → ℝ} (hr_meas : Measurable r) {h h' : ℝ → ℝ}
    (hh'_meas : Measurable h') {η : 𝒴 → ℝ} (hη_meas : Measurable η) (hr_eq : ∀ y, r y = h (η y))
    {s_c : 𝒴 → Fin g → ι → ℝ} (hs_c : ∀ z k, Measurable (fun y ↦ s_c y z k)) {S_c : Ω → ι → ℝ}
    (hSc_eq : ∀ ω k, S_c ω k = s_c (Y ω) (Z ω) k) (hSc_L2 : ∀ k, MemLp (fun ω ↦ S_c ω k) 2 P)
    {η_d : 𝒴 → ι → ℝ} (hη_d : ∀ k, Measurable (fun y ↦ η_d y k)) {η_dot : Ω → ι → ℝ}
    (hη_dot_eq : ∀ ω k, η_dot ω k = η_d (Y ω) k)
    (hT3_L2 : ∀ k, MemLp (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω k) 2 P) (i j : ι) :
    ∫ ω, ((1 - mInd (M ω)) *
        (S_c ω i - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i)) *
      (mechResidual h h' (η (Y ω)) (M ω) * η_dot ω j) ∂P = 0 := by
  have hmY : MeasurableSpace.comap Y inferInstance ≤ mΩ := Measurable.comap_le hY
  let c : 𝒴 → ℝ := fun y ↦ mechResidual h h' (η y) false * η_d y j
  have hc_meas : Measurable c :=
    (measurable_mechResidual hh'_meas hr_meas hη_meas hr_eq false).mul (hη_d j)
  let T2 : Ω → ℝ := fun ω ↦ (1 - mInd (M ω)) *
    (S_c ω i - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i)
  have hT2_int : Integrable T2 P := (memLp_obsResidual hM hSc_L2 i).integrable one_le_two
  have h_prod_eq : (fun ω ↦ T2 ω * (mechResidual h h' (η (Y ω)) (M ω) * η_dot ω j)) =
      fun ω ↦ c (Y ω) * T2 ω := by
    ext ω; cases hMω : M ω <;> simp [T2, c, hMω, hη_dot_eq]; ring
  have h_prod_int : Integrable (fun ω ↦ c (Y ω) * T2 ω) P := by
    rw [← h_prod_eq]; exact (memLp_obsResidual hM hSc_L2 i).integrable_mul (hT3_L2 j)
  let B : ℕ → Set Ω := fun n ↦ {ω | |c (Y ω)| ≤ (n : ℝ)}
  have hF_int_zero : ∀ n : ℕ,
      ∫ ω, ({ω' | |c (Y ω')| ≤ (n : ℝ) ∧ |c (Y ω')| ≤ (n : ℝ)}).indicator
        (fun ω' ↦ c (Y ω') * T2 ω') ω ∂P = 0 := fun n ↦ by
    let g_n : Ω → ℝ := (B n).indicator (fun ω ↦ c (Y ω))
    have hg_n_meas : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] g_n :=
      (hc_meas.comp (comap_measurable Y)).stronglyMeasurable.indicator ⟨{y | |c y| ≤ (n : ℝ)},
        measurableSet_le (continuous_abs.measurable.comp hc_meas) measurable_const, rfl⟩
    have hg_n_bdd : ∀ᵐ ω ∂P, ‖g_n ω‖ ≤ (n : ℝ) := ae_of_all P fun ω ↦ by
      by_cases hω : ω ∈ B n
      · dsimp only [g_n]; rw [Set.indicator_of_mem hω, Real.norm_eq_abs]; exact hω
      · simp [g_n, Set.indicator_of_notMem hω, Nat.cast_nonneg n]
    rw [show ({ω' | |c (Y ω')| ≤ (n : ℝ) ∧ |c (Y ω')| ≤ (n : ℝ)}).indicator
          (fun ω' ↦ c (Y ω') * T2 ω') = fun ω ↦ g_n ω * T2 ω from by
      ext ω; by_cases hω : ω ∈ B n <;> simp [B, g_n, hω], ← integral_condExp hmY]
    have hzero : P[fun ω ↦ g_n ω * T2 ω | MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 := by
      filter_upwards [condExp_stronglyMeasurable_mul_of_bound hmY hg_n_meas hT2_int n hg_n_bdd,
        condExp_one_sub_mInd_mul_sub_condMean_eq_zero hY hZ hM hMAR hs_c hSc_eq hSc_L2 i]
        with ω h1 h2
      change P[g_n * T2 | MeasurableSpace.comap Y inferInstance] ω = 0
      rw [h1]; exact mul_eq_zero_of_right _ h2
    rw [integral_congr_ae hzero]; simp
  have htend := tendsto_integral_indicator_pair hY hc_meas hc_meas h_prod_int
  simp_rw [hF_int_zero] at htend
  rw [show (fun ω ↦ ((1 - mInd (M ω)) *
      (S_c ω i - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i)) *
      (mechResidual h h' (η (Y ω)) (M ω) * η_dot ω j)) = fun ω ↦ c (Y ω) * T2 ω from h_prod_eq]
  exact (tendsto_const_nhds_iff.mp htend).symm

/-- **Ahfock–McLachlan information decomposition (equivalent partial-labeling form)**:
`I_obs = I_UC + E[(1 - r(Y)) Var(S_c | Y)] + I_mech`. -/
theorem ahfockMcLachlan_decomp_equiv {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {M : Ω → Bool} (hM : Measurable M)
    (hMAR : M ⟂ᵢ[Y, hY; P] Z) {r : 𝒴 → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ y, 0 < r y)
    (hr_lt_one : ∀ y, r y < 1) (hM_cond : P[fun ω ↦ mInd (M ω) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω ↦ r (Y ω))
    {h h' : ℝ → ℝ} (hh'_meas : Measurable h') {η : 𝒴 → ℝ} (hη_meas : Measurable η)
    (hr_eq : ∀ y, r y = h (η y)) {s_c : 𝒴 → Fin g → ι → ℝ}
    (hs_c : ∀ z i, Measurable (fun y ↦ s_c y z i)) {S_c : Ω → ι → ℝ}
    (hSc_eq : ∀ ω i, S_c ω i = s_c (Y ω) (Z ω) i) (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P)
    {η_d : 𝒴 → ι → ℝ} (hη_d : ∀ i, Measurable (fun y ↦ η_d y i)) {η_dot : Ω → ι → ℝ}
    (hη_dot_eq : ∀ ω i, η_dot ω i = η_d (Y ω) i)
    (hT3_L2 : ∀ i, MemLp (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω i) 2 P) :
    scoreOuterMatrix P
        (obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) M
          (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω)) η_dot) =
      scoreOuterMatrix P (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) +
        weightedCondVarMatrix P (MeasurableSpace.comap Y inferInstance)
          (fun ω ↦ 1 - r (Y ω)) S_c +
        mechCurvatureMatrix P (fun ω ↦ mechWeight h h' (η (Y ω))) η_dot := by
  ext i j; simp only [Matrix.add_apply, scoreOuterMatrix_apply]
  let T1 : ι → Ω → ℝ := fun k ω ↦ condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω k
  let T2 : ι → Ω → ℝ := fun k ω ↦ (1 - mInd (M ω)) * (S_c ω k - T1 k ω)
  let T3 : ι → Ω → ℝ := fun k ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω k
  have hT1_L2 : ∀ k, MemLp (T1 k) 2 P := fun k ↦ memLp_condMeanScore (hSc_L2 k)
  have hT2_L2 : ∀ k, MemLp (T2 k) 2 P := fun k ↦ memLp_obsResidual hM hSc_L2 k
  let I : (ι → Ω → ℝ) → (ι → Ω → ℝ) → ℝ := fun a b ↦ ∫ ω, a i ω * b j ω ∂P
  let hI (a b : ι → Ω → ℝ) (ha : ∀ k, MemLp (a k) 2 P) (hb : ∀ k, MemLp (b k) 2 P) :
      Integrable (fun ω ↦ a i ω * b j ω) P := (ha i).integrable_mul (hb j)
  have hc12 : I T1 T2 = 0 :=
    integral_condMean_mul_obsResidual_eq_zero hY hZ hM hMAR hs_c hSc_eq hSc_L2 i j
  have hc21 : I T2 T1 = 0 := by
    rw [show I T2 T1 = ∫ ω, T1 j ω * T2 i ω ∂P from by simp [I, mul_comm]]
    exact integral_condMean_mul_obsResidual_eq_zero hY hZ hM hMAR hs_c hSc_eq hSc_L2 j i
  have hc13 : I T1 T3 = 0 := by
    obtain ⟨s_yi, hs_yi, hSyi⟩ := exists_measurable_comp_condMean (Y := Y) (P := P) (S_c := S_c) i
    have h_eq : (fun ω ↦ T1 i ω * T3 j ω) = fun ω ↦ s_yi (Y ω) * T3 j ω :=
      funext fun ω ↦ by simp [T1, congr_fun hSyi ω]
    rw [show I T1 T3 = ∫ ω, s_yi (Y ω) * T3 j ω ∂P from by simp [I, h_eq]]
    exact integral_comp_Y_mul_mechTerm_eq_zero hY hM hr_meas hr_pos hr_lt_one hM_cond
      hh'_meas hη_meas hr_eq hη_d hη_dot_eq j hs_yi (h_eq ▸ hI T1 T3 hT1_L2 hT3_L2)
  have hc31 : I T3 T1 = 0 := by
    obtain ⟨s_yj, hs_yj, hSyj⟩ := exists_measurable_comp_condMean (Y := Y) (P := P) (S_c := S_c) j
    have h_eq : (fun ω ↦ T3 i ω * T1 j ω) = fun ω ↦ s_yj (Y ω) * T3 i ω :=
      funext fun ω ↦ by simp [T1, congr_fun hSyj ω, mul_comm]
    rw [show I T3 T1 = ∫ ω, s_yj (Y ω) * T3 i ω ∂P from by simp [I, h_eq]]
    exact integral_comp_Y_mul_mechTerm_eq_zero hY hM hr_meas hr_pos hr_lt_one hM_cond
      hh'_meas hη_meas hr_eq hη_d hη_dot_eq i hs_yj (h_eq ▸ hI T3 T1 hT3_L2 hT1_L2)
  have hc23 : I T2 T3 = 0 := integral_obsResidual_mul_mechTerm_eq_zero hY hZ hM hMAR hr_meas
    hh'_meas hη_meas hr_eq hs_c hSc_eq hSc_L2 hη_d hη_dot_eq hT3_L2 i j
  have hc32 : I T3 T2 = 0 := by
    rw [show I T3 T2 = ∫ ω, T2 j ω * T3 i ω ∂P from by simp [I, mul_comm]]
    exact integral_obsResidual_mul_mechTerm_eq_zero hY hZ hM hMAR hr_meas hh'_meas hη_meas hr_eq
      hs_c hSc_eq hSc_L2 hη_d hη_dot_eq hT3_L2 j i
  have hd22 : I T2 T2 = weightedCondVarMatrix P (MeasurableSpace.comap Y inferInstance)
      (fun ω ↦ 1 - r (Y ω)) S_c i j := integral_obsResidual_mul_obsResidual hY hZ hM hMAR
    hr_meas hr_pos hr_lt_one hM_cond hs_c hSc_eq hSc_L2 i j
  have hd33 : I T3 T3 = mechCurvatureMatrix P (fun ω ↦ mechWeight h h' (η (Y ω))) η_dot i j :=
    integral_mechTerm_mul_mechTerm hY hM hr_meas hr_pos hr_lt_one hM_cond hh'_meas hη_meas hr_eq
      hη_d hη_dot_eq hT3_L2 i j
  have h_split : (fun ω ↦ obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c)
        M (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω)) η_dot ω i *
      obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) M
        (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω)) η_dot ω j) =
      fun ω ↦ ((T1 i ω * T1 j ω + T2 i ω * T2 j ω) + T3 i ω * T3 j ω) +
        (((T1 i ω * T2 j ω + T2 i ω * T1 j ω) + (T1 i ω * T3 j ω + T3 i ω * T1 j ω)) +
          (T2 i ω * T3 j ω + T3 i ω * T2 j ω)) := by
    ext ω; simp only [obsScore_eq_components, T1, T2, T3]; ring
  let h11 := hI T1 T1 hT1_L2 hT1_L2; let h22 := hI T2 T2 hT2_L2 hT2_L2
  let h33 := hI T3 T3 hT3_L2 hT3_L2; let h12 := hI T1 T2 hT1_L2 hT2_L2
  let h21 := hI T2 T1 hT2_L2 hT1_L2; let h13 := hI T1 T3 hT1_L2 hT3_L2
  let h31 := hI T3 T1 hT3_L2 hT1_L2; let h23 := hI T2 T3 hT2_L2 hT3_L2
  let h32 := hI T3 T2 hT3_L2 hT2_L2
  rw [h_split, integral_add ((h11.fun_add h22).fun_add h33)
      (((h12.fun_add h21).fun_add (h13.fun_add h31)).fun_add (h23.fun_add h32)),
    integral_add (h11.fun_add h22) h33, integral_add h11 h22,
    integral_add ((h12.fun_add h21).fun_add (h13.fun_add h31)) (h23.fun_add h32),
    integral_add (h12.fun_add h21) (h13.fun_add h31),
    integral_add h12 h21, integral_add h13 h31, integral_add h23 h32]
  change (I T1 T1 + I T2 T2 + I T3 T3) + ((I T1 T2 + I T2 T1 + (I T1 T3 + I T3 T1)) +
    (I T2 T3 + I T3 T2)) = _
  rw [hc12, hc21, hc13, hc31, hc23, hc32, hd22, hd33]; simp [I, T1]

/-- **Ahfock–McLachlan information decomposition**:
`I_obs = I_CC - I_CC^(miss, r) + I_mech` under `M ⟂ᵢ[Y, hY; P] Z` and `r(Y) = h(η(Y))`. -/
theorem ahfockMcLachlan_decomp {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {M : Ω → Bool} (hM : Measurable M)
    (hMAR : M ⟂ᵢ[Y, hY; P] Z) {r : 𝒴 → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ y, 0 < r y)
    (hr_lt_one : ∀ y, r y < 1) (hM_cond : P[fun ω ↦ mInd (M ω) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω ↦ r (Y ω))
    {h h' : ℝ → ℝ} (hh'_meas : Measurable h') {η : 𝒴 → ℝ} (hη_meas : Measurable η)
    (hr_eq : ∀ y, r y = h (η y)) {s_c : 𝒴 → Fin g → ι → ℝ}
    (hs_c : ∀ z i, Measurable (fun y ↦ s_c y z i)) {S_c : Ω → ι → ℝ}
    (hSc_eq : ∀ ω i, S_c ω i = s_c (Y ω) (Z ω) i) (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P)
    {η_d : 𝒴 → ι → ℝ} (hη_d : ∀ i, Measurable (fun y ↦ η_d y i)) {η_dot : Ω → ι → ℝ}
    (hη_dot_eq : ∀ ω i, η_dot ω i = η_d (Y ω) i)
    (hT3_L2 : ∀ i, MemLp (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω i) 2 P) :
    scoreOuterMatrix P
        (obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) M
          (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω)) η_dot) =
      scoreOuterMatrix P S_c -
        weightedCondVarMatrix P (MeasurableSpace.comap Y inferInstance) (r ∘ Y) S_c +
        mechCurvatureMatrix P (fun ω ↦ mechWeight h h' (η (Y ω))) η_dot := by
  have hint₁ : ∀ i j, Integrable (fun ω ↦
      (S_c ω i - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i) *
      (S_c ω j - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω j)) P :=
    fun i j ↦ ((hSc_L2 i).sub (memLp_condMeanScore (hSc_L2 i))).integrable_mul
      ((hSc_L2 j).sub (memLp_condMeanScore (hSc_L2 j)))
  have hint₂ : ∀ i j, Integrable (fun ω ↦ (r ∘ Y) ω *
      (S_c ω i - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i) *
      (S_c ω j - condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω j)) P :=
    fun i j ↦ (hint₁ i j).norm.mono' ((((hr_meas.comp hY).aestronglyMeasurable).mul
      (hint₁ i j).aestronglyMeasurable).congr (ae_of_all P fun ω ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, mul_assoc])) (ae_of_all P fun ω ↦ by
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (by rw [abs_of_pos (hr_pos _)]; exact (hr_lt_one _).le))
  have hsub : condVarMatrix P (MeasurableSpace.comap Y inferInstance) S_c -
        weightedCondVarMatrix P (MeasurableSpace.comap Y inferInstance) (r ∘ Y) S_c =
      weightedCondVarMatrix P (MeasurableSpace.comap Y inferInstance)
        (fun ω ↦ 1 - r (Y ω)) S_c :=
    condVarMatrix_sub_weighted_eq (MeasurableSpace.comap Y inferInstance) hint₁ hint₂
  rw [ahfockMcLachlan_decomp_equiv hY hZ hM hMAR hr_meas hr_pos hr_lt_one hM_cond
      hh'_meas hη_meas hr_eq hs_c hSc_eq hSc_L2 hη_d hη_dot_eq hT3_L2,
    ← hsub, scoreOuterMatrix_eq_add_condVarMatrix (Measurable.comap_le hY) hSc_L2]; abel

/-- Under the hypotheses of `ahfockMcLachlan_decomp`, `I_mech` is positive semidefinite and
`I_CC - I_CC^(miss, r) ≤ I_obs` in the Loewner order. -/
theorem ahfockMcLachlan_decomp_ge_partial {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {M : Ω → Bool} (hM : Measurable M)
    (hMAR : M ⟂ᵢ[Y, hY; P] Z) {r : 𝒴 → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ y, 0 < r y)
    (hr_lt_one : ∀ y, r y < 1) (hM_cond : P[fun ω ↦ mInd (M ω) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω ↦ r (Y ω))
    {h h' : ℝ → ℝ} (hh'_meas : Measurable h') {η : 𝒴 → ℝ} (hη_meas : Measurable η)
    (hr_eq : ∀ y, r y = h (η y)) {s_c : 𝒴 → Fin g → ι → ℝ}
    (hs_c : ∀ z i, Measurable (fun y ↦ s_c y z i)) {S_c : Ω → ι → ℝ}
    (hSc_eq : ∀ ω i, S_c ω i = s_c (Y ω) (Z ω) i) (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P)
    {η_d : 𝒴 → ι → ℝ} (hη_d : ∀ i, Measurable (fun y ↦ η_d y i)) {η_dot : Ω → ι → ℝ}
    (hη_dot_eq : ∀ ω i, η_dot ω i = η_d (Y ω) i)
    (hT3_L2 : ∀ i, MemLp (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω i) 2 P) :
    (mechCurvatureMatrix P (fun ω ↦ mechWeight h h' (η (Y ω))) η_dot).PosSemidef ∧
      scoreOuterMatrix P S_c -
          weightedCondVarMatrix P (MeasurableSpace.comap Y inferInstance) (r ∘ Y) S_c ≤
        scoreOuterMatrix P
          (obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) M
            (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω)) η_dot) := by
  have hpsd : (mechCurvatureMatrix P (fun ω ↦ mechWeight h h' (η (Y ω))) η_dot).PosSemidef :=
    posSemidef_mechCurvatureMatrix (ae_of_all P fun ω ↦
      mechWeight_nonneg (hr_eq _ ▸ hr_pos _) (hr_eq _ ▸ hr_lt_one _)) fun i j ↦
        integrable_mechWeight_mul hY hM hr_meas hr_pos hr_lt_one hM_cond hh'_meas hη_meas hr_eq
          hη_d hη_dot_eq hT3_L2 i j
  refine ⟨hpsd, ?_⟩
  rw [Matrix.le_iff, ahfockMcLachlan_decomp hY hZ hM hMAR hr_meas hr_pos hr_lt_one hM_cond
    hh'_meas hη_meas hr_eq hs_c hSc_eq hSc_L2 hη_d hη_dot_eq hT3_L2]
  simpa only [add_sub_cancel_left] using hpsd

/-- **Logistic-link specialization**: for `h = Real.sigmoid` and `r(y) = Real.sigmoid (η y)`, the
mechanism weight simplifies to `r(y) * (1 - r(y))` and `L²(P)` of `η_dot` suffices. -/
theorem ahfockMcLachlan_decomp_sigmoid {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {M : Ω → Bool} (hM : Measurable M)
    (hMAR : M ⟂ᵢ[Y, hY; P] Z) {η : 𝒴 → ℝ} (hη_meas : Measurable η)
    (hM_cond : P[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ Real.sigmoid (η (Y ω)))
    {s_c : 𝒴 → Fin g → ι → ℝ} (hs_c : ∀ z i, Measurable (fun y ↦ s_c y z i))
    {S_c : Ω → ι → ℝ} (hSc_eq : ∀ ω i, S_c ω i = s_c (Y ω) (Z ω) i)
    (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P) {η_d : 𝒴 → ι → ℝ}
    (hη_d : ∀ i, Measurable (fun y ↦ η_d y i)) {η_dot : Ω → ι → ℝ}
    (hη_dot_eq : ∀ ω i, η_dot ω i = η_d (Y ω) i) (hη_dot_L2 : ∀ i, MemLp (fun ω ↦ η_dot ω i) 2 P) :
    scoreOuterMatrix P
        (obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) M
          (fun ω ↦ mInd (M ω) - Real.sigmoid (η (Y ω))) η_dot) =
      scoreOuterMatrix P S_c -
        weightedCondVarMatrix P (MeasurableSpace.comap Y inferInstance)
          (fun ω ↦ Real.sigmoid (η (Y ω))) S_c +
        mechCurvatureMatrix P
          (fun ω ↦ Real.sigmoid (η (Y ω)) * (1 - Real.sigmoid (η (Y ω)))) η_dot := by
  let h' : ℝ → ℝ := fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t)
  have hr_meas : Measurable (fun y ↦ Real.sigmoid (η y)) :=
    continuous_sigmoid.measurable.comp hη_meas
  have hT3_L2 :
      ∀ i, MemLp (fun ω ↦ mechResidual Real.sigmoid h' (η (Y ω)) (M ω) * η_dot ω i) 2 P := by
    intro i; rw [show (fun ω ↦ mechResidual Real.sigmoid h' (η (Y ω)) (M ω) * η_dot ω i) =
        fun ω ↦ (mInd (M ω) - Real.sigmoid (η (Y ω))) * η_dot ω i from
      funext fun ω ↦ by rw [mechResidual_sigmoid]]
    refine (hη_dot_L2 i).of_le_mul (c := 1)
      ((((measurable_of_countable mInd).comp hM).sub (hr_meas.comp hY)).aestronglyMeasurable.mul
        (hη_dot_L2 i).aestronglyMeasurable) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, one_mul, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [(Real.sigmoid_pos (η (Y ω))).le, (Real.sigmoid_lt_one (η (Y ω))).le,
        mInd_nonneg (M ω), mInd_le_one (M ω)]
  have h_decomp := ahfockMcLachlan_decomp hY hZ hM hMAR hr_meas (fun _ ↦ Real.sigmoid_pos _)
    (fun _ ↦ Real.sigmoid_lt_one _) hM_cond (h' := h')
    (continuous_sigmoid.mul (continuous_const.sub continuous_sigmoid)).measurable hη_meas
    (fun _ ↦ rfl) hs_c hSc_eq hSc_L2 hη_d hη_dot_eq hT3_L2
  rwa [show (fun ω ↦ mechResidual Real.sigmoid h' (η (Y ω)) (M ω)) =
      fun ω ↦ mInd (M ω) - Real.sigmoid (η (Y ω)) from
      funext fun ω ↦ mechResidual_sigmoid (η (Y ω)) (M ω),
    show (fun ω ↦ mechWeight Real.sigmoid h' (η (Y ω))) = fun ω ↦ Real.sigmoid (η (Y ω)) *
      (1 - Real.sigmoid (η (Y ω))) from funext fun ω ↦ mechWeight_sigmoid (η (Y ω))] at h_decomp

/-- **Constant-missingness specialization**: when `r ≡ γ`,
`I_obs = I_CC - γ • I_CC^(miss) + I_mech`. -/
theorem ahfockMcLachlan_decomp_const {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {M : Ω → Bool} (hM : Measurable M)
    (hMAR : M ⟂ᵢ[Y, hY; P] Z) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hM_cond : P[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun _ ↦ γ)
    {h h' : ℝ → ℝ} (hh'_meas : Measurable h') {η : 𝒴 → ℝ} (hη_meas : Measurable η)
    (hγ_eq : ∀ y, γ = h (η y)) {s_c : 𝒴 → Fin g → ι → ℝ}
    (hs_c : ∀ z i, Measurable (fun y ↦ s_c y z i)) {S_c : Ω → ι → ℝ}
    (hSc_eq : ∀ ω i, S_c ω i = s_c (Y ω) (Z ω) i) (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P)
    {η_d : 𝒴 → ι → ℝ} (hη_d : ∀ i, Measurable (fun y ↦ η_d y i)) {η_dot : Ω → ι → ℝ}
    (hη_dot_eq : ∀ ω i, η_dot ω i = η_d (Y ω) i)
    (hT3_L2 : ∀ i, MemLp (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω i) 2 P) :
    scoreOuterMatrix P
        (obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) M
          (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω)) η_dot) =
      scoreOuterMatrix P S_c - γ • condVarMatrix P (MeasurableSpace.comap Y inferInstance) S_c +
        mechCurvatureMatrix P (fun ω ↦ mechWeight h h' (η (Y ω))) η_dot := by
  have h_decomp := ahfockMcLachlan_decomp hY hZ hM hMAR (r := fun _ ↦ γ) measurable_const
    (fun _ ↦ hγ0) (fun _ ↦ hγ1) hM_cond hh'_meas hη_meas hγ_eq hs_c hSc_eq hSc_L2
    hη_d hη_dot_eq hT3_L2
  rwa [show ((fun _ : 𝒴 ↦ γ) ∘ Y) = fun _ ↦ γ from rfl,
    weightedCondVarMatrix_const P (MeasurableSpace.comap Y inferInstance) γ S_c] at h_decomp

/-- **Non-informative (MCAR / parameter-free mechanism) specialization**: when `r ≡ γ` and
`η_dot = 0`, `I_obs = I_CC - γ • I_CC^(miss)` for any `q : Ω → ℝ`. -/
theorem ahfockMcLachlan_decomp_const_of_etaDot_zero {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {M : Ω → Bool} (hM : Measurable M)
    (hMAR : M ⟂ᵢ[Y, hY; P] Z) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hM_cond : P[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun _ ↦ γ)
    {s_c : 𝒴 → Fin g → ι → ℝ} (hs_c : ∀ z i, Measurable (fun y ↦ s_c y z i))
    {S_c : Ω → ι → ℝ} (hSc_eq : ∀ ω i, S_c ω i = s_c (Y ω) (Z ω) i)
    (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P) (q : Ω → ℝ) :
    scoreOuterMatrix P
        (obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) M q 0) =
      scoreOuterMatrix P S_c - γ • condVarMatrix P (MeasurableSpace.comap Y inferInstance) S_c := by
  rw [show obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) M q 0 =
      obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) M
        (fun ω ↦ mechResidual (fun _ ↦ γ) 0 (0 : ℝ) (M ω)) 0 from by ext ω i; simp [obsScore_def]]
  simpa using ahfockMcLachlan_decomp_const hY hZ hM hMAR hγ0 hγ1 hM_cond (h := fun _ ↦ γ) (h' := 0)
    measurable_const (η := 0) measurable_const (fun _ ↦ rfl) hs_c hSc_eq hSc_L2 (η_d := 0)
    (fun _ ↦ measurable_const) (η_dot := 0) (fun _ _ ↦ rfl) (fun _ ↦ by simp)

/-- Mean-zero property of `obsScore` when every coordinate of `S_c` has mean zero under `P`. -/
theorem obsScore_integral_eq_zero {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {M : Ω → Bool} (hM : Measurable M)
    (hMAR : M ⟂ᵢ[Y, hY; P] Z) {r : 𝒴 → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ y, 0 < r y)
    (hr_lt_one : ∀ y, r y < 1) (hM_cond : P[fun ω ↦ mInd (M ω) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω ↦ r (Y ω))
    {h h' : ℝ → ℝ} (hh'_meas : Measurable h') {η : 𝒴 → ℝ} (hη_meas : Measurable η)
    (hr_eq : ∀ y, r y = h (η y)) {s_c : 𝒴 → Fin g → ι → ℝ}
    (hs_c : ∀ z i, Measurable (fun y ↦ s_c y z i)) {S_c : Ω → ι → ℝ}
    (hSc_eq : ∀ ω i, S_c ω i = s_c (Y ω) (Z ω) i) (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P)
    (hSc_mean : ∀ i, ∫ ω, S_c ω i ∂P = 0) {η_d : 𝒴 → ι → ℝ}
    (hη_d : ∀ i, Measurable (fun y ↦ η_d y i)) {η_dot : Ω → ι → ℝ}
    (hη_dot_eq : ∀ ω i, η_dot ω i = η_d (Y ω) i)
    (hT3_L2 : ∀ i, MemLp (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω i) 2 P) (i : ι) :
    ∫ ω, obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) M
      (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω)) η_dot ω i ∂P = 0 := by
  have hmY : MeasurableSpace.comap Y inferInstance ≤ mΩ := Measurable.comap_le hY
  let T1 : Ω → ℝ := fun ω ↦ condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c ω i
  let T2 : Ω → ℝ := fun ω ↦ (1 - mInd (M ω)) * (S_c ω i - T1 ω)
  let T3 : Ω → ℝ := fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω i
  have h1 : ∫ ω, T1 ω ∂P = 0 := by
    change ∫ ω, P[fun ω' ↦ S_c ω' i | MeasurableSpace.comap Y inferInstance] ω ∂P = 0
    rw [integral_condExp hmY, hSc_mean i]
  have h2 : ∫ ω, T2 ω ∂P = 0 := by
    rw [← integral_condExp hmY (f := T2), integral_congr_ae
      (condExp_one_sub_mInd_mul_sub_condMean_eq_zero hY hZ hM hMAR hs_c hSc_eq hSc_L2 i)]; simp
  have h3 : ∫ ω, T3 ω ∂P = 0 := by
    simpa [T3] using integral_comp_Y_mul_mechTerm_eq_zero hY hM hr_meas hr_pos hr_lt_one hM_cond
      hh'_meas hη_meas hr_eq hη_d hη_dot_eq i (f_y := fun _ ↦ (1 : ℝ)) measurable_const
      (by simpa using (hT3_L2 i).integrable one_le_two)
  have hT1_int : Integrable T1 P := (memLp_condMeanScore (hSc_L2 i)).integrable one_le_two
  have hT2_int : Integrable T2 P := (memLp_obsResidual hM hSc_L2 i).integrable one_le_two
  rw [show (fun ω ↦ obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c)
        M (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω)) η_dot ω i) =
      fun ω ↦ (T1 ω + T2 ω) + T3 ω from by ext ω; simp [obsScore_eq_components, T1, T2, T3],
    integral_add (hT1_int.fun_add hT2_int) ((hT3_L2 i).integrable one_le_two),
    integral_add hT1_int hT2_int, h1, h2, h3, add_zero, add_zero]

/-- When `S_c` has mean zero, `scoreOuterMatrix P (obsScore ...) = covMatrix P (obsScore ...)`. -/
theorem scoreOuterMatrix_obsScore_eq_covMatrix {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {M : Ω → Bool} (hM : Measurable M)
    (hMAR : M ⟂ᵢ[Y, hY; P] Z) {r : 𝒴 → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ y, 0 < r y)
    (hr_lt_one : ∀ y, r y < 1) (hM_cond : P[fun ω ↦ mInd (M ω) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω ↦ r (Y ω))
    {h h' : ℝ → ℝ} (hh'_meas : Measurable h') {η : 𝒴 → ℝ} (hη_meas : Measurable η)
    (hr_eq : ∀ y, r y = h (η y)) {s_c : 𝒴 → Fin g → ι → ℝ}
    (hs_c : ∀ z i, Measurable (fun y ↦ s_c y z i)) {S_c : Ω → ι → ℝ}
    (hSc_eq : ∀ ω i, S_c ω i = s_c (Y ω) (Z ω) i) (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P)
    (hSc_mean : ∀ i, ∫ ω, S_c ω i ∂P = 0) {η_d : 𝒴 → ι → ℝ}
    (hη_d : ∀ i, Measurable (fun y ↦ η_d y i)) {η_dot : Ω → ι → ℝ}
    (hη_dot_eq : ∀ ω i, η_dot ω i = η_d (Y ω) i)
    (hT3_L2 : ∀ i, MemLp (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω i) 2 P) :
    scoreOuterMatrix P
        (obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) M
          (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω)) η_dot) =
      covMatrix P
        (obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) M
          (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω)) η_dot) :=
  scoreOuterMatrix_eq_covMatrix_of_integral_eq_zero fun i ↦
    obsScore_integral_eq_zero hY hZ hM hMAR hr_meas hr_pos hr_lt_one hM_cond hh'_meas hη_meas
      hr_eq hs_c hSc_eq hSc_L2 hSc_mean hη_d hη_dot_eq hT3_L2 i

end MAR

end ObservedScoreAndDecomp

end Papers.arxiv_2608_23960
