module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vydhourie Thiyageswaran, Alex Kokot,
   Jennifer Brennan, Marina Meilă, Christina Lee Yu, Maryam Fazel, "Optimal Design under
   Interference, Homophily, and Robustness Trade-offs", arXiv:2601.17145 (v3),
   https://arxiv.org/abs/2601.17145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17145.Defs
public import Papers.arxiv_2601_17145.SchattenRandomization

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Worst-Case MSE Bounds for Horvitz--Thompson and Difference-in-Means Estimators

Formalizes Lemmas 18--21 (Appendix J.2), Horvitz--Thompson MSE bounds (Theorems 2, 10, and
Appendix J.3), multi-kernel and disconnected-graph generalizations (Theorems 11--12), and
Difference-in-Means bounds (Theorem 13, Corollary 14) of `arXiv:2601.17145v3`.

## Formalization notes

* Theorem 10 (and Appendix J.2--J.3) omit `|·|` on `⟨s(z), 1/n⟩ ≤ √δ`; Appendix I writes `- s(z)`.
* Theorem 11 omits `ker(K_f^i)` orthogonality (`hhα_orth`/`hhφ_orth`) and inner-sum parentheses.
* Theorem 12 omits `Π s(z)` (formalized in `_orth` and 7-term forms) and writes `Cov(X)`. See
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2601_17145

section PrivateHelpers

variable {Ω ι : Type*}

local instance instNonUnitalCFCMSEBounds [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  infer_instance

private lemma trace_add_smul_mul [Fintype ι] (a b : ℝ) (A B X : Matrix ι ι ℝ) :
    ((a • A + b • B) * X).trace = a * (A * X).trace + b * (B * X).trace := by
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

private lemma dotProduct_sq_le_mul_self [Fintype ι] (a b : ι → ℝ) :
    (dotProduct a b) ^ 2 ≤ dotProduct a a * dotProduct b b := by
  let ua : EuclideanSpace ℝ ι := WithLp.toLp 2 a
  let ub : EuclideanSpace ℝ ι := WithLp.toLp 2 b
  have hinner : dotProduct a b = ⟪ua, ub⟫ := by
    simp [ua, ub, PiLp.inner_apply, dotProduct, mul_comm]
  have ha : dotProduct a a = ‖ua‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [ua, dotProduct, sq]
  have hb : dotProduct b b = ‖ub‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [ub, dotProduct, sq]
  rw [hinner, ha, hb, ← mul_pow]
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ua ub) 2

private lemma dotProduct_sqrt_self [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (u : ι → ℝ) :
    dotProduct (CFC.sqrt A *ᵥ u) (CFC.sqrt A *ᵥ u) = dotProduct u (A *ᵥ u) := by
  rw [dotProduct_mulVec_left, transpose_sqrt A, Matrix.mulVec_mulVec,
    sqrt_mul_sqrt_of_posSemidef hA]

private lemma dotProduct_sq_le_quadForm_mul [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {u v : ι → ℝ}
    (hv : (CFC.sqrt A * CFC.sqrt B) *ᵥ v = v) :
    (dotProduct u v) ^ 2 ≤ dotProduct u (A *ᵥ u) * dotProduct v (B *ᵥ v) := by
  have hinner : dotProduct u v = dotProduct (CFC.sqrt A *ᵥ u) (CFC.sqrt B *ᵥ v) := by
    conv_lhs => rw [← hv]
    rw [dotProduct_mulVec_left, transpose_sqrt A, Matrix.mulVec_mulVec]
  rw [hinner, ← dotProduct_sqrt_self hA u, ← dotProduct_sqrt_self hB v]
  exact dotProduct_sq_le_mul_self _ _

private lemma dotProduct_sq_le_quadForm_kernelProj [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (u v : ι → ℝ) :
    (dotProduct u (kernelProj L *ᵥ v)) ^ 2 ≤
      dotProduct (kernelProj L *ᵥ v) (kernelProj L *ᵥ v) * dotProduct u (kernelProj L *ᵥ u) := by
  have hsym : (kernelProj L)ᵀ = kernelProj L := by
    simpa [Matrix.IsHermitian] using isHermitian_kernelProj L
  have hproj : ∀ w : ι → ℝ, dotProduct u (kernelProj L *ᵥ w) =
      dotProduct (kernelProj L *ᵥ u) (kernelProj L *ᵥ w) := fun w ↦ by
    rw [dotProduct_mulVec_left, hsym, Matrix.mulVec_mulVec, kernelProj_mul_self hL]
  rw [hproj v, mul_comm, hproj u]
  exact dotProduct_sq_le_mul_self _ _

private lemma dotProduct_onesVec_sq [Fintype ι] (v : ι → ℝ) :
    (dotProduct v (onesVec ι)) ^ 2 = dotProduct v (onesMatrix ι *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, onesVec_apply, onesMatrix_apply, mul_one, one_mul, sq,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma orth_ker_of_connected_of_dotProduct_one [Fintype ι] {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) {v : ι → ℝ} (hv : dotProduct v (onesVec ι) = 0) :
    ∀ u : ι → ℝ, L *ᵥ u = 0 → dotProduct v u = 0 := by
  intro u hu; obtain ⟨c, rfl⟩ := (hL.2 u).mp hu
  rw [show (fun _ : ι ↦ c) = c • onesVec ι from by ext; simp, dotProduct_smul, hv, smul_zero]

private lemma orth_ker_one_sub_kernelProj [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) (v : ι → ℝ) :
    ∀ u : ι → ℝ, L *ᵥ u = 0 → dotProduct ((1 - kernelProj L) *ᵥ v) u = 0 := by
  intro u hu
  have h1 : (1 - kernelProj L) = L * L.covariancePseudoInverse := by rw [kernelProj_def]; abel
  have hsym : (L * L.covariancePseudoInverse)ᵀ = L * L.covariancePseudoInverse := by
    simpa [Matrix.IsHermitian] using Matrix.isHermitian_mul_covariancePseudoInverse L
  rw [h1, dotProduct_mulVec_left, hsym, ← Matrix.mulVec_mulVec,
    (covariancePseudoInverse_mulVec_eq_zero_iff hL u).mpr hu, Matrix.mulVec_zero, dotProduct_zero]

private lemma quadForm_pseudoInverse_one_sub_kernelProj [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (v : ι → ℝ) :
    dotProduct ((1 - kernelProj L) *ᵥ v)
      (L.covariancePseudoInverse *ᵥ ((1 - kernelProj L) *ᵥ v)) =
      dotProduct v (L.covariancePseudoInverse *ᵥ v) := by
  have hsym : L.covariancePseudoInverseᵀ = L.covariancePseudoInverse := by
    simpa [Matrix.IsHermitian] using (Matrix.posSemidef_covariancePseudoInverse L).isHermitian
  have h0 : L.covariancePseudoInverse *ᵥ (kernelProj L *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, pseudoInverse_mul_kernelProj_eq_zero L, Matrix.zero_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, h0, sub_zero, sub_dotProduct,
    dotProduct_comm (kernelProj L *ᵥ v), dotProduct_mulVec_left, hsym, h0, dotProduct_zero,
    sub_zero]

private lemma memLp_sub_const_coord [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsFiniteMeasure P] {x : Ω → ι → ℝ} (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P)
    (μ : ι → ℝ) (i : ι) : MemLp (fun ω ↦ (x ω - μ) i) 2 P := by
  have hc : MemLp (fun ω ↦ x ω i) 2 P := by
    simpa [EuclideanSpace.coe_proj] using
      hx.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  exact hc.sub (memLp_const (μ i))

private lemma memLp_mulVec_coord [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    (M : Matrix ι ι ℝ) {v : Ω → ι → ℝ} (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P) (i : ι) :
    MemLp (fun ω ↦ (M *ᵥ v ω) i) 2 P := by
  have hEq : (fun ω ↦ (M *ᵥ v ω) i) = fun ω ↦ ∑ j : ι, M i j • v ω j := by
    funext ω; simp [Matrix.mulVec, dotProduct]
  rw [hEq]; exact memLp_finsetSum Finset.univ fun j _ ↦ (hv j).const_smul (M i j)

private lemma secondMomentMatrix_apply_eq [MeasurableSpace Ω] {P : Measure Ω}
    (x : Ω → ι → ℝ) (i j : ι) : secondMomentMatrix P x i j = ∫ ω, x ω i * x ω j ∂P := rfl

private lemma secondMomentMatrix_sub_mean_eq_designCovMatrix [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {x : Ω → ι → ℝ} (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P) :
    secondMomentMatrix P (fun ω ↦ x ω - fun i ↦ ∫ ω', x ω' i ∂P) = designCovMatrix P x := by
  ext i j; rw [designCovMatrix_apply hx.aestronglyMeasurable.aemeasurable i j, covariance]; rfl

private lemma integrable_quadForm [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {x : Ω → ι → ℝ} (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (M : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ dotProduct (x ω) (M *ᵥ x ω)) P := by
  have hpt : (fun ω ↦ dotProduct (x ω) (M *ᵥ x ω)) =
      fun ω ↦ ∑ i, ∑ j, M i j * (x ω i * x ω j) := by
    funext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpt]; exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((hx i).integrable_mul (hx j)).const_mul _

private lemma integrable_dotProduct_sq_const [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {x : Ω → ι → ℝ} (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (v : ι → ℝ) :
    Integrable (fun ω ↦ (dotProduct (x ω) v) ^ 2) P := by
  have hpt : (fun ω ↦ (dotProduct (x ω) v) ^ 2) =
      fun ω ↦ ∑ i, ∑ j, (v i * v j) * (x ω i * x ω j) := by
    funext ω; simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpt]; exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((hx i).integrable_mul (hx j)).const_mul _

private lemma integral_dotProduct_sq_eq_quadForm_secondMomentMatrix [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {x : Ω → ι → ℝ} (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (v : ι → ℝ) :
    ∫ ω, (dotProduct (x ω) v) ^ 2 ∂P = dotProduct v (secondMomentMatrix P x *ᵥ v) := by
  have hint : ∀ i j, Integrable (fun ω ↦ (v i * v j) * (x ω i * x ω j)) P :=
    fun i j ↦ ((hx i).integrable_mul (hx j)).const_mul _
  have hpt : (fun ω ↦ (dotProduct (x ω) v) ^ 2) =
      fun ω ↦ ∑ i, ∑ j, (v i * v j) * (x ω i * x ω j) := by
    funext ω; simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, secondMomentMatrix_apply_eq]; ring

private lemma integrable_dotProduct_sq_of_bdd_memLp [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {u v : Ω → ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ u ω i) P)
    (hu_bdd : ∀ ω i, |u ω i| ≤ C) (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P) :
    Integrable (fun ω ↦ (dotProduct (u ω) (v ω)) ^ 2) P := by
  have hpt : (fun ω ↦ (dotProduct (u ω) (v ω)) ^ 2) =
      fun ω ↦ ∑ i, ∑ j, (u ω i * u ω j) * (v ω i * v ω j) := by
    funext ω; simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpt]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((hv i).integrable_mul (hv j)).bdd_mul (c := C * C) ((hu_meas i).mul (hu_meas j))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hu_bdd ω i) (hu_bdd ω j) (abs_nonneg _) hC

private lemma abs_binaryToRademacher_sub_le {z : ι → ℝ} (hz : IsBinaryVec z) (c : ℝ) (i : ι) :
    |binaryToRademacher z i - c| ≤ 1 + |c| := by
  have hrad : |binaryToRademacher z i| = 1 := by
    rcases isRademacherVec_binaryToRademacher hz i with h | h <;> simp [h]
  calc |binaryToRademacher z i - c| ≤ |binaryToRademacher z i| + |c| := abs_sub _ _
    _ = 1 + |c| := by rw [hrad]

private lemma indepFun_binaryToRademacher_sub [MeasurableSpace Ω] {P : Measure Ω}
    {z ε : Ω → ι → ℝ} (hze : IndepFun z ε P) (μ : ι → ℝ) :
    IndepFun (fun ω ↦ binaryToRademacher (z ω) - μ) ε P := by
  let f : (ι → ℝ) → (ι → ℝ) := fun v i ↦ 2 * v i - 1 - μ i
  have hf : Measurable f := Measurable.of_eval fun i ↦
    ((measurable_const.mul (measurable_pi_apply i)).sub measurable_const).sub measurable_const
  exact hze.comp hf measurable_id

private lemma aestronglyMeasurable_const_mul_dotProduct [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {u v : Ω → ι → ℝ} (hu : ∀ i, AEStronglyMeasurable (fun ω ↦ u ω i) P)
    (hv : ∀ i, AEStronglyMeasurable (fun ω ↦ v ω i) P) (c : ℝ) :
    AEStronglyMeasurable (fun ω ↦ c * dotProduct (u ω) (v ω)) P :=
  (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hu i).mul (hv i)).const_mul c

private lemma aestronglyMeasurable_const_mul_dotProduct_const [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {u : Ω → ι → ℝ} (hu : ∀ i, AEStronglyMeasurable (fun ω ↦ u ω i) P)
    (c : ℝ) (v : ι → ℝ) : AEStronglyMeasurable (fun ω ↦ c * dotProduct (u ω) v) P :=
  aestronglyMeasurable_const_mul_dotProduct hu (v := fun _ ↦ v)
    (fun _ ↦ aestronglyMeasurable_const) c

private lemma integral_const_mul_sq_le [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} {B : ℝ}
    (c : ℝ) (hf : ∫ ω, f ω ^ 2 ∂P ≤ B) : ∫ ω, (c * f ω) ^ 2 ∂P ≤ c ^ 2 * B := by
  simp_rw [mul_pow]; rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hf (sq_nonneg c)

private lemma integrable_const_mul_sq [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} (c : ℝ)
    (hf : Integrable (fun ω ↦ f ω ^ 2) P) : Integrable (fun ω ↦ (c * f ω) ^ 2) P := by
  simpa only [mul_pow] using hf.const_mul (c ^ 2)

private lemma integral_sq_finset_sum_le [MeasurableSpace Ω] {P : Measure Ω} {J : Type*}
    [Fintype J] {f : Ω → J → ℝ} (hf_meas : ∀ j, AEStronglyMeasurable (fun ω ↦ f ω j) P)
    (hf_int : ∀ j, Integrable (fun ω ↦ f ω j ^ 2) P) :
    ∫ ω, (∑ j : J, f ω j) ^ 2 ∂P ≤ (Fintype.card J : ℝ) * ∑ j : J, ∫ ω, f ω j ^ 2 ∂P := by
  have hpt : ∀ ω, (∑ j : J, f ω j) ^ 2 ≤ (Fintype.card J : ℝ) * ∑ j : J, f ω j ^ 2 := fun ω ↦ by
    simpa only [Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset J)) (f := f ω)
  have hrhs_int : Integrable (fun ω ↦ (Fintype.card J : ℝ) * ∑ j : J, f ω j ^ 2) P :=
    (integrable_finsetSum _ fun j _ ↦ hf_int j).const_mul _
  have hlhs_int : Integrable (fun ω ↦ (∑ j : J, f ω j) ^ 2) P :=
    hrhs_int.mono' ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hf_meas j).pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  have hle := integral_mono hlhs_int hrhs_int hpt
  rwa [integral_const_mul, integral_finsetSum _ fun j _ ↦ hf_int j] at hle

private lemma integral_sq_add5_le [MeasurableSpace Ω] {P : Measure Ω} (f₁ f₂ f₃ f₄ f₅ : Ω → ℝ)
    (hm₁ : AEStronglyMeasurable f₁ P) (hm₂ : AEStronglyMeasurable f₂ P)
    (hm₃ : AEStronglyMeasurable f₃ P) (hm₄ : AEStronglyMeasurable f₄ P)
    (hm₅ : AEStronglyMeasurable f₅ P) (hi₁ : Integrable (fun ω ↦ f₁ ω ^ 2) P)
    (hi₂ : Integrable (fun ω ↦ f₂ ω ^ 2) P) (hi₃ : Integrable (fun ω ↦ f₃ ω ^ 2) P)
    (hi₄ : Integrable (fun ω ↦ f₄ ω ^ 2) P) (hi₅ : Integrable (fun ω ↦ f₅ ω ^ 2) P) :
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω) ^ 2 ∂P ≤
      5 * (∫ ω, f₁ ω ^ 2 ∂P + ∫ ω, f₂ ω ^ 2 ∂P + ∫ ω, f₃ ω ^ 2 ∂P +
        ∫ ω, f₄ ω ^ 2 ∂P + ∫ ω, f₅ ω ^ 2 ∂P) := by
  have h := integral_sq_finset_sum_le (P := P) (J := Fin 5)
    (f := fun ω ↦ ![f₁ ω, f₂ ω, f₃ ω, f₄ ω, f₅ ω])
    (fun j ↦ by fin_cases j <;> assumption) (fun j ↦ by fin_cases j <;> assumption)
  simpa [Fin.sum_univ_five, add_assoc] using h

private lemma integral_sq_add6_le [MeasurableSpace Ω] {P : Measure Ω}
    (f₁ f₂ f₃ f₄ f₅ f₆ : Ω → ℝ) (hm₁ : AEStronglyMeasurable f₁ P)
    (hm₂ : AEStronglyMeasurable f₂ P) (hm₃ : AEStronglyMeasurable f₃ P)
    (hm₄ : AEStronglyMeasurable f₄ P) (hm₅ : AEStronglyMeasurable f₅ P)
    (hm₆ : AEStronglyMeasurable f₆ P) (hi₁ : Integrable (fun ω ↦ f₁ ω ^ 2) P)
    (hi₂ : Integrable (fun ω ↦ f₂ ω ^ 2) P) (hi₃ : Integrable (fun ω ↦ f₃ ω ^ 2) P)
    (hi₄ : Integrable (fun ω ↦ f₄ ω ^ 2) P) (hi₅ : Integrable (fun ω ↦ f₅ ω ^ 2) P)
    (hi₆ : Integrable (fun ω ↦ f₆ ω ^ 2) P) :
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω + f₆ ω) ^ 2 ∂P ≤
      6 * (∫ ω, f₁ ω ^ 2 ∂P + ∫ ω, f₂ ω ^ 2 ∂P + ∫ ω, f₃ ω ^ 2 ∂P +
        ∫ ω, f₄ ω ^ 2 ∂P + ∫ ω, f₅ ω ^ 2 ∂P + ∫ ω, f₆ ω ^ 2 ∂P) := by
  have h := integral_sq_finset_sum_le (P := P) (J := Fin 6)
    (f := fun ω ↦ ![f₁ ω, f₂ ω, f₃ ω, f₄ ω, f₅ ω, f₆ ω])
    (fun j ↦ by fin_cases j <;> assumption) (fun j ↦ by fin_cases j <;> assumption)
  simpa [Fin.sum_univ_six, add_assoc] using h

private lemma integral_sq_add7_le [MeasurableSpace Ω] {P : Measure Ω}
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : Ω → ℝ) (hm₁ : AEStronglyMeasurable f₁ P)
    (hm₂ : AEStronglyMeasurable f₂ P) (hm₃ : AEStronglyMeasurable f₃ P)
    (hm₄ : AEStronglyMeasurable f₄ P) (hm₅ : AEStronglyMeasurable f₅ P)
    (hm₆ : AEStronglyMeasurable f₆ P) (hm₇ : AEStronglyMeasurable f₇ P)
    (hi₁ : Integrable (fun ω ↦ f₁ ω ^ 2) P) (hi₂ : Integrable (fun ω ↦ f₂ ω ^ 2) P)
    (hi₃ : Integrable (fun ω ↦ f₃ ω ^ 2) P) (hi₄ : Integrable (fun ω ↦ f₄ ω ^ 2) P)
    (hi₅ : Integrable (fun ω ↦ f₅ ω ^ 2) P) (hi₆ : Integrable (fun ω ↦ f₆ ω ^ 2) P)
    (hi₇ : Integrable (fun ω ↦ f₇ ω ^ 2) P) :
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω + f₆ ω + f₇ ω) ^ 2 ∂P ≤
      7 * (∫ ω, f₁ ω ^ 2 ∂P + ∫ ω, f₂ ω ^ 2 ∂P + ∫ ω, f₃ ω ^ 2 ∂P + ∫ ω, f₄ ω ^ 2 ∂P +
        ∫ ω, f₅ ω ^ 2 ∂P + ∫ ω, f₆ ω ^ 2 ∂P + ∫ ω, f₇ ω ^ 2 ∂P) := by
  have h := integral_sq_finset_sum_le (P := P) (J := Fin 7)
    (f := fun ω ↦ ![f₁ ω, f₂ ω, f₃ ω, f₄ ω, f₅ ω, f₆ ω, f₇ ω])
    (fun j ↦ by fin_cases j <;> assumption) (fun j ↦ by fin_cases j <;> assumption)
  simpa [Fin.sum_univ_seven, add_assoc] using h

private lemma interference_mean_decomp_props [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {L : Matrix ι ι ℝ} (hL : IsConnectedLaplacian L) {γ : ℝ}
    (hn : (Fintype.card ι : ℝ) ≠ 0) {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    {s : (ι → ℝ) → ι → ℝ} (hs_int : IsInterferent L γ s)
    (hs_lp : ∀ i, MemLp (fun ω ↦ s (z ω) i) 2 P) :
    let sbar : Ω → ι → ℝ :=
      fun ω ↦ (dotProduct (s (z ω)) ((1 / (Fintype.card ι : ℝ)) • onesVec ι)) • onesVec ι
    let stilde : Ω → ι → ℝ := fun ω ↦ s (z ω) - sbar ω
    (∀ ω, dotProduct (stilde ω) (onesVec ι) = 0) ∧
      (∀ ω, dotProduct (stilde ω) (L.covariancePseudoInverse *ᵥ stilde ω) ≤ γ) ∧
      (∀ i, MemLp (fun ω ↦ sbar ω i) 2 P) ∧ (∀ i, MemLp (fun ω ↦ stilde ω i) 2 P) := by
  intro sbar stilde
  have h11 : dotProduct (onesVec ι) (onesVec ι) = (Fintype.card ι : ℝ) := by
    simp [dotProduct, Finset.sum_const]
  have hsbar_lp : ∀ i, MemLp (fun ω ↦ sbar ω i) 2 P := fun i ↦ by
    have hEq : (fun ω ↦ sbar ω i) =
        fun ω ↦ (((1 / (Fintype.card ι : ℝ)) • onesMatrix ι) *ᵥ s (z ω)) i := by
      funext ω
      simp only [sbar, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one, Matrix.mulVec,
        dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.smul_apply]; ring
    rw [hEq]; exact memLp_mulVec_coord _ hs_lp i
  refine ⟨fun ω ↦ ?_, fun ω ↦ ?_, hsbar_lp, fun i ↦ (hs_lp i).sub (hsbar_lp i)⟩
  · simp only [stilde, sbar, sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, h11]
    field_simp [hn]; ring
  · have hLd1 : L.covariancePseudoInverse *ᵥ onesVec ι = 0 :=
      (covariancePseudoInverse_mulVec_eq_zero_iff hL.1 _).mpr ((hL.2 (onesVec ι)).mpr ⟨1, rfl⟩)
    have hLdsbar : L.covariancePseudoInverse *ᵥ sbar ω = 0 := by
      rw [Matrix.mulVec_smul, hLd1, smul_zero]
    have hsym : L.covariancePseudoInverseᵀ = L.covariancePseudoInverse := by
      simpa [Matrix.IsHermitian] using (Matrix.posSemidef_covariancePseudoInverse L).isHermitian
    have hEq : dotProduct (stilde ω) (L.covariancePseudoInverse *ᵥ stilde ω) =
        dotProduct (s (z ω)) (L.covariancePseudoInverse *ᵥ s (z ω)) := by
      simp only [stilde, Matrix.mulVec_sub, hLdsbar, sub_zero, sub_dotProduct]
      rw [dotProduct_comm (sbar ω), dotProduct_mulVec_left, hsym, hLdsbar, dotProduct_zero,
        sub_zero]
    rw [hEq]; exact hs_int (z ω) (hz ω)

private lemma secondMomentMatrix_mulVec_symm [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {M : Matrix ι ι ℝ} (hM : Mᵀ = M) {x : Ω → ι → ℝ} (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) :
    secondMomentMatrix P (fun ω ↦ M *ᵥ x ω) = M * secondMomentMatrix P x * M := by
  ext i j; rw [secondMomentMatrix_apply_eq]
  have hint : ∀ k l, Integrable (fun ω ↦ (M i k * M j l) * (x ω k * x ω l)) P :=
    fun k l ↦ ((hx k).integrable_mul (hx l)).const_mul _
  have hpt : (fun ω ↦ (M *ᵥ x ω) i * (M *ᵥ x ω) j) =
      fun ω ↦ ∑ k, ∑ l, (M i k * M j l) * (x ω k * x ω l) := by
    funext ω; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l]
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hint k l]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, secondMomentMatrix_apply_eq]
  have hsym : M l j = M j l := by simpa [Matrix.transpose_apply] using congrFun (congrFun hM j) l
  rw [hsym]; ring

private lemma matrixSchattenNorm_centeringProj_mul_le [Fintype ι] [DecidableEq ι]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hn : (0 : ℝ) < Fintype.card ι) (X : Matrix ι ι ℝ) :
    let P_orth : Matrix ι ι ℝ := 1 - (1 / (Fintype.card ι : ℝ)) • onesMatrix ι
    matrixSchattenNorm q (P_orth * X * P_orth) ≤ matrixSchattenNorm q X := by
  intro P_orth
  have hP_symm : P_orthᵀ = P_orth := by ext i j; simp [P_orth, Matrix.one_apply, eq_comm]
  have hJ_sq : onesMatrix ι * onesMatrix ι = (Fintype.card ι : ℝ) • onesMatrix ι := by
    ext i j; simp [Matrix.mul_apply, Finset.sum_const]
  have hP_sq : P_orth * P_orth = P_orth := by
    have hmul : (1 / (Fintype.card ι : ℝ)) * ((1 / (Fintype.card ι : ℝ)) *
        (Fintype.card ι : ℝ)) = 1 / (Fintype.card ι : ℝ) := by field_simp [hn.ne']
    simp only [P_orth, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, hJ_sq, hmul]; abel
  have hP_op : ∀ y : EuclideanSpace ℝ ι, ‖P_orth.toEuclideanLin y‖ ≤ 1 * ‖y‖ := fun y ↦ by
    rw [one_mul]
    have hsq : ‖P_orth.toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have h1 : ‖P_orth.toEuclideanLin y‖ ^ 2 =
          dotProduct (P_orth *ᵥ y.ofLp) (P_orth *ᵥ y.ofLp) := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Matrix.toLpLin_apply, dotProduct, sq]
      have h2 : ‖y‖ ^ 2 = dotProduct y.ofLp y.ofLp := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      rw [h1, h2, dotProduct_mulVec_left, hP_symm, Matrix.mulVec_mulVec, hP_sq]
      simp only [P_orth, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, ← dotProduct_onesVec_sq]
      linarith [mul_nonneg (show 0 ≤ (1 / (Fintype.card ι : ℝ)) by positivity)
        (sq_nonneg (dotProduct y.ofLp (onesVec ι)))]
    nlinarith [norm_nonneg (P_orth.toEuclideanLin y), norm_nonneg y]
  have hcomp : (P_orth * X * P_orth).toEuclideanLin =
      P_orth.toEuclideanLin ∘ₗ X.toEuclideanLin ∘ₗ P_orth.toEuclideanLin := by
    ext y i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  change TauCeti.UnitarilyInvariantSeminorm.schatten ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι) q (P_orth * X * P_orth).toEuclideanLin ≤
    TauCeti.UnitarilyInvariantSeminorm.schatten ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι) q X.toEuclideanLin
  rw [hcomp]
  simpa only [one_mul] using TauCeti.UnitarilyInvariantSeminorm.schatten_comp_comp_le q
    P_orth.toEuclideanLin X.toEuclideanLin P_orth.toEuclideanLin hP_op zero_le_one hP_op

end PrivateHelpers

/-! ### 1. Core Component Bounds (Lemmas 18--21, Appendix J.2) -/

section ComponentBounds

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Kernel-general homophily bound: for PSD `K`, `(η, K)`-homophilous `h` orthogonal to `ker(K)`,
and square-integrable `x`, `𝔼[⟨x, h⟩²] ≤ η Tr(K† 𝔼[x xᵀ])`. -/
theorem kernel_homophily_bd [DecidableEq ι] {P : Measure Ω} {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    {η : ℝ} {h : ι → ℝ} (hh : IsKernelHomophilous K η h)
    (horth : ∀ v : ι → ℝ, K *ᵥ v = 0 → dotProduct h v = 0)
    {x : Ω → ι → ℝ} (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) :
    ∫ ω, (dotProduct (x ω) h) ^ 2 ∂P ≤
      η * (K.covariancePseudoInverse * secondMomentMatrix P x).trace := by
  have hfix : (CFC.sqrt K.covariancePseudoInverse * CFC.sqrt K) *ᵥ h = h := by
    rw [← (commute_sqrt_sqrt_pseudoInverse hK).eq, sqrt_mul_sqrt_pseudoInverse hK]
    exact mul_pseudoInverse_mulVec_of_orth_ker hK fun u hu ↦ by
      rw [dotProduct_comm]; exact horth u hu
  have hpt : ∀ ω, (dotProduct (x ω) h) ^ 2 ≤
      η * dotProduct (x ω) (K.covariancePseudoInverse *ᵥ x ω) := fun ω ↦ by
    have hcs := dotProduct_sq_le_quadForm_mul (Matrix.posSemidef_covariancePseudoInverse K) hK
      (u := x ω) hfix
    have hxK_nn : 0 ≤ dotProduct (x ω) (K.covariancePseudoInverse *ᵥ x ω) := by
      simpa [star_trivial] using
        (Matrix.posSemidef_covariancePseudoInverse K).dotProduct_mulVec_nonneg (x ω)
    calc (dotProduct (x ω) h) ^ 2
        ≤ dotProduct (x ω) (K.covariancePseudoInverse *ᵥ x ω) * dotProduct h (K *ᵥ h) := hcs
      _ ≤ dotProduct (x ω) (K.covariancePseudoInverse *ᵥ x ω) * η :=
            mul_le_mul_of_nonneg_left hh hxK_nn
      _ = η * dotProduct (x ω) (K.covariancePseudoInverse *ᵥ x ω) := mul_comm _ _
  calc ∫ ω, (dotProduct (x ω) h) ^ 2 ∂P
      ≤ ∫ ω, η * dotProduct (x ω) (K.covariancePseudoInverse *ᵥ x ω) ∂P :=
        integral_mono (integrable_dotProduct_sq_const hx h)
          ((integrable_quadForm hx K.covariancePseudoInverse).const_mul η) hpt
    _ = η * (K.covariancePseudoInverse * secondMomentMatrix P x).trace := by
        rw [integral_const_mul, integral_quadForm_eq_trace_secondMomentMatrix hx]

/-- Centered kernel-general homophily bound: `𝔼[⟨x - μ, h⟩²] ≤ η Tr(K† Cov(x))`. -/
theorem kernel_homophily_bd_centered [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {η : ℝ} {h : ι → ℝ} (hh : IsKernelHomophilous K η h)
    (horth : ∀ v : ι → ℝ, K *ᵥ v = 0 → dotProduct h v = 0)
    {x : Ω → ι → ℝ} (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P) :
    let μ : ι → ℝ := fun i ↦ ∫ ω, x ω i ∂P
    ∫ ω, (dotProduct (x ω - μ) h) ^ 2 ∂P ≤
      η * (K.covariancePseudoInverse * designCovMatrix P x).trace := by
  intro μ; rw [← secondMomentMatrix_sub_mean_eq_designCovMatrix hx]
  exact kernel_homophily_bd hK hh horth (memLp_sub_const_coord hx μ)

/-- Lemma 18 (Appendix J.2): `𝔼[⟨x, h⟩²] ≤ η Tr(L† 𝔼[x xᵀ])`. -/
theorem homophily_bd [DecidableEq ι] {P : Measure Ω} {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) {η : ℝ} {h : ι → ℝ} (hh : IsHomophilous L η h)
    (hmean0 : dotProduct h (onesVec ι) = 0)
    {x : Ω → ι → ℝ} (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) :
    ∫ ω, (dotProduct (x ω) h) ^ 2 ∂P ≤
      η * (L.covariancePseudoInverse * secondMomentMatrix P x).trace :=
  kernel_homophily_bd hL.1 hh (orth_ker_of_connected_of_dotProduct_one hL hmean0) hx

/-- Centered Lemma 18 (Appendix J.2):
`𝔼[⟨x - μ, h⟩²] ≤ η Tr(L† Cov(x))`. -/
theorem homophily_bd_centered [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Matrix ι ι ℝ} (hL : IsConnectedLaplacian L) {η : ℝ} {h : ι → ℝ}
    (hh : IsHomophilous L η h) (hmean0 : dotProduct h (onesVec ι) = 0)
    {x : Ω → ι → ℝ} (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P) :
    let μ : ι → ℝ := fun i ↦ ∫ ω, x ω i ∂P
    ∫ ω, (dotProduct (x ω - μ) h) ^ 2 ∂P ≤
      η * (L.covariancePseudoInverse * designCovMatrix P x).trace :=
  kernel_homophily_bd_centered hL.1 hh (orth_ker_of_connected_of_dotProduct_one hL hmean0) hx

/-- Lemma 19 (Appendix J.2), general PSD form:
`𝔼[⟨x, s⟩²] ≤ γ Tr(L 𝔼[x xᵀ])`. -/
theorem interference_bd [DecidableEq ι] {P : Measure Ω} {L : Matrix ι ι ℝ} (hL : L.PosSemidef)
    {γ : ℝ} {x s : Ω → ι → ℝ} (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P)
    (hs_bd : ∀ ω, dotProduct (s ω) (L.covariancePseudoInverse *ᵥ s ω) ≤ γ)
    (hs_orth : ∀ ω (v : ι → ℝ), L *ᵥ v = 0 → dotProduct (s ω) v = 0)
    (hs_int : Integrable (fun ω ↦ (dotProduct (x ω) (s ω)) ^ 2) P) :
    ∫ ω, (dotProduct (x ω) (s ω)) ^ 2 ∂P ≤ γ * (L * secondMomentMatrix P x).trace := by
  have hpt : ∀ ω, (dotProduct (x ω) (s ω)) ^ 2 ≤ γ * dotProduct (x ω) (L *ᵥ x ω) := fun ω ↦ by
    have hfix : (CFC.sqrt L * CFC.sqrt L.covariancePseudoInverse) *ᵥ s ω = s ω := by
      rw [sqrt_mul_sqrt_pseudoInverse hL]
      exact mul_pseudoInverse_mulVec_of_orth_ker hL fun u hu ↦ by
        rw [dotProduct_comm]; exact hs_orth ω u hu
    have hcs := dotProduct_sq_le_quadForm_mul hL (Matrix.posSemidef_covariancePseudoInverse L)
      (u := x ω) hfix
    have hxL_nn : 0 ≤ dotProduct (x ω) (L *ᵥ x ω) := by
      simpa [star_trivial] using hL.dotProduct_mulVec_nonneg (x ω)
    calc (dotProduct (x ω) (s ω)) ^ 2
        ≤ dotProduct (x ω) (L *ᵥ x ω) * dotProduct (s ω) (L.covariancePseudoInverse *ᵥ s ω) := hcs
      _ ≤ dotProduct (x ω) (L *ᵥ x ω) * γ := mul_le_mul_of_nonneg_left (hs_bd ω) hxL_nn
      _ = γ * dotProduct (x ω) (L *ᵥ x ω) := mul_comm _ _
  calc ∫ ω, (dotProduct (x ω) (s ω)) ^ 2 ∂P
      ≤ ∫ ω, γ * dotProduct (x ω) (L *ᵥ x ω) ∂P :=
        integral_mono hs_int ((integrable_quadForm hx L).const_mul γ) hpt
    _ = γ * (L * secondMomentMatrix P x).trace := by
        rw [integral_const_mul, integral_quadForm_eq_trace_secondMomentMatrix hx L]

/-- Centered general PSD Lemma 19 (Appendix J.2):
`𝔼[⟨x - μ, s⟩²] ≤ γ Tr(L Cov(x))`. -/
theorem interference_bd_centered [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {γ : ℝ} {x s : Ω → ι → ℝ}
    (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P)
    (hs_bd : ∀ ω, dotProduct (s ω) (L.covariancePseudoInverse *ᵥ s ω) ≤ γ)
    (hs_orth : ∀ ω (v : ι → ℝ), L *ᵥ v = 0 → dotProduct (s ω) v = 0)
    (hs_int : Integrable (fun ω ↦ (dotProduct (x ω - fun i ↦ ∫ ω', x ω' i ∂P) (s ω)) ^ 2) P) :
    let μ : ι → ℝ := fun i ↦ ∫ ω, x ω i ∂P
    ∫ ω, (dotProduct (x ω - μ) (s ω)) ^ 2 ∂P ≤ γ * (L * designCovMatrix P x).trace := by
  intro μ; rw [← secondMomentMatrix_sub_mean_eq_designCovMatrix hx]
  exact interference_bd hL (memLp_sub_const_coord hx μ) hs_bd hs_orth hs_int

/-- Connected-Laplacian Lemma 19 (Appendix J.2):
`𝔼[⟨x, s⟩²] ≤ γ Tr(L 𝔼[x xᵀ])`. -/
theorem interference_bd_connected [DecidableEq ι] {P : Measure Ω} {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) {γ : ℝ} {x s : Ω → ι → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P)
    (hs_bd : ∀ ω, dotProduct (s ω) (L.covariancePseudoInverse *ᵥ s ω) ≤ γ)
    (hs_mean0 : ∀ ω, dotProduct (s ω) (onesVec ι) = 0)
    (hs_int : Integrable (fun ω ↦ (dotProduct (x ω) (s ω)) ^ 2) P) :
    ∫ ω, (dotProduct (x ω) (s ω)) ^ 2 ∂P ≤ γ * (L * secondMomentMatrix P x).trace :=
  interference_bd hL.1 hx hs_bd
    (fun ω ↦ orth_ker_of_connected_of_dotProduct_one hL (hs_mean0 ω)) hs_int

/-- Centered connected-Laplacian Lemma 19 (Appendix J.2):
`𝔼[⟨x - μ, s⟩²] ≤ γ Tr(L Cov(x))`. -/
theorem interference_bd_connected_centered [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Matrix ι ι ℝ} (hL : IsConnectedLaplacian L) {γ : ℝ} {x s : Ω → ι → ℝ}
    (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P)
    (hs_bd : ∀ ω, dotProduct (s ω) (L.covariancePseudoInverse *ᵥ s ω) ≤ γ)
    (hs_mean0 : ∀ ω, dotProduct (s ω) (onesVec ι) = 0)
    (hs_int : Integrable (fun ω ↦ (dotProduct (x ω - fun i ↦ ∫ ω', x ω' i ∂P) (s ω)) ^ 2) P) :
    let μ : ι → ℝ := fun i ↦ ∫ ω, x ω i ∂P
    ∫ ω, (dotProduct (x ω - μ) (s ω)) ^ 2 ∂P ≤ γ * (L * designCovMatrix P x).trace :=
  interference_bd_centered hL.1 hx hs_bd
    (fun ω ↦ orth_ker_of_connected_of_dotProduct_one hL (hs_mean0 ω)) hs_int

/-- Independence of square-integrable `x` and `ε` implies coordinatewise second-moment
factorization and integrability of `⟨x, ε⟩²`. -/
theorem indepFun_mul_secondMoment_factor {P : Measure Ω} {x ε : Ω → ι → ℝ}
    (hxy : IndepFun x ε P) (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P) :
    (∀ i j, ∫ ω, (x ω i * x ω j) * (ε ω i * ε ω j) ∂P =
      (∫ ω, x ω i * x ω j ∂P) * (∫ ω, ε ω i * ε ω j ∂P)) ∧
      Integrable (fun ω ↦ (dotProduct (x ω) (ε ω)) ^ 2) P := by
  have hind_ij : ∀ i j, IndepFun (fun ω ↦ x ω i * x ω j) (fun ω ↦ ε ω i * ε ω j) P := fun i j ↦
    hxy.comp ((measurable_pi_apply i).mul (measurable_pi_apply j))
      ((measurable_pi_apply i).mul (measurable_pi_apply j))
  refine ⟨fun i j ↦ (hind_ij i j).integral_fun_mul_eq_mul_integral
      ((hx i).integrable_mul (hx j)).aestronglyMeasurable
      ((hε i).integrable_mul (hε j)).aestronglyMeasurable, ?_⟩
  have hpt : (fun ω ↦ (dotProduct (x ω) (ε ω)) ^ 2) =
      fun ω ↦ ∑ i, ∑ j, (x ω i * x ω j) * (ε ω i * ε ω j) := by
    funext ω; simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpt]; exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hind_ij i j).integrable_mul ((hx i).integrable_mul (hx j)) ((hε i).integrable_mul (hε j))

/-- Lemma 20 (Appendix J.2), with conjugate exponent `qStar` satisfying `q⁻¹ + qStar⁻¹ = 1`:
`𝔼[⟨x, ε⟩²] ≤ κ ‖𝔼[x xᵀ]‖_q`. -/
theorem robustness_bd [DecidableEq ι] {P : Measure Ω} {x ε : Ω → ι → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (hε : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P)
    (hind : ∀ i j, ∫ ω, (x ω i * x ω j) * (ε ω i * ε ω j) ∂P =
      (∫ ω, x ω i * x ω j ∂P) * (∫ ω, ε ω i * ε ω j ∂P))
    {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    {κ : ℝ} (hSigma : matrixSchattenNorm qStar (secondMomentMatrix P ε) ≤ κ) :
    ∫ ω, (dotProduct (x ω) (ε ω)) ^ 2 ∂P ≤ κ * matrixSchattenNorm q (secondMomentMatrix P x) := by
  have hint_diag : ∀ i, Integrable (fun ω ↦ (x ω i * x ω i) * (ε ω i * ε ω i)) P := fun i ↦ by
    by_cases hx0 : ∫ ω, x ω i * x ω i ∂P = 0
    · have hae : (fun ω ↦ x ω i * x ω i) =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun ω ↦ mul_self_nonneg (x ω i))
        ((hx i).integrable_mul (hx i))).mp hx0
      exact (integrable_zero Ω ℝ P).congr (by filter_upwards [hae] with ω hω; simp [hω])
    by_cases hε0 : ∫ ω, ε ω i * ε ω i ∂P = 0
    · have hae : (fun ω ↦ ε ω i * ε ω i) =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun ω ↦ mul_self_nonneg (ε ω i))
        ((hε i).integrable_mul (hε i))).mp hε0
      exact (integrable_zero Ω ℝ P).congr (by filter_upwards [hae] with ω hω; simp [hω])
    by_contra hni; have h0 := integral_undef hni; rw [hind i i] at h0; exact mul_ne_zero hx0 hε0 h0
  have hint_ij : ∀ i j, Integrable (fun ω ↦ (x ω i * x ω j) * (ε ω i * ε ω j)) P := fun i j ↦ by
    refine (((hint_diag i).add (hint_diag j)).const_mul (1 / 2 : ℝ)).mono'
      (((hx i).aestronglyMeasurable.mul (hx j).aestronglyMeasurable).mul
        ((hε i).aestronglyMeasurable.mul (hε j).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [show (x ω i * x ω j) * (ε ω i * ε ω j) = (x ω i * ε ω i) * (x ω j * ε ω j) by ring,
      abs_mul]
    have hsq1 : |x ω i * ε ω i| ^ 2 = (x ω i * x ω i) * (ε ω i * ε ω i) := by rw [sq_abs]; ring
    have hsq2 : |x ω j * ε ω j| ^ 2 = (x ω j * x ω j) * (ε ω j * ε ω j) := by rw [sq_abs]; ring
    nlinarith [sq_nonneg (|x ω i * ε ω i| - |x ω j * ε ω j|)]
  have hpt : (fun ω ↦ (dotProduct (x ω) (ε ω)) ^ 2) =
      fun ω ↦ ∑ i, ∑ j, (x ω i * x ω j) * (ε ω i * ε ω j) := by
    funext ω; simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have htr : ∫ ω, (dotProduct (x ω) (ε ω)) ^ 2 ∂P =
      (secondMomentMatrix P x * secondMomentMatrix P ε).trace := by
    rw [hpt, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hind i j, secondMomentMatrix_apply_eq, secondMomentMatrix_apply_eq]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  rw [htr]
  calc (secondMomentMatrix P x * secondMomentMatrix P ε).trace
      ≤ matrixSchattenNorm q (secondMomentMatrix P x) *
          matrixSchattenNorm qStar (secondMomentMatrix P ε) :=
        trace_mul_le_schattenNorm_mul hconj (posSemidef_secondMomentMatrix hx)
          (posSemidef_secondMomentMatrix hε)
    _ ≤ matrixSchattenNorm q (secondMomentMatrix P x) * κ :=
        mul_le_mul_of_nonneg_left hSigma (matrixSchattenNorm_nonneg q _)
    _ = κ * matrixSchattenNorm q (secondMomentMatrix P x) := mul_comm _ _

/-- Centered Lemma 20 (Appendix J.2, conjugate exponent `qStar`):
`𝔼[⟨x - μ, ε⟩²] ≤ κ ‖Cov(x)‖_q`. -/
theorem robustness_bd_centered [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {x ε : Ω → ι → ℝ} (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P)
    (hind : let μ : ι → ℝ := fun i ↦ ∫ ω, x ω i ∂P
      ∀ i j, ∫ ω, ((x ω - μ) i * (x ω - μ) j) * (ε ω i * ε ω j) ∂P =
        (∫ ω, (x ω - μ) i * (x ω - μ) j ∂P) * (∫ ω, ε ω i * ε ω j ∂P))
    {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    {κ : ℝ} (hSigma : matrixSchattenNorm qStar (secondMomentMatrix P ε) ≤ κ) :
    let μ : ι → ℝ := fun i ↦ ∫ ω, x ω i ∂P
    ∫ ω, (dotProduct (x ω - μ) (ε ω)) ^ 2 ∂P ≤ κ * matrixSchattenNorm q (designCovMatrix P x) := by
  intro μ; rw [← secondMomentMatrix_sub_mean_eq_designCovMatrix hx]
  exact robustness_bd (memLp_sub_const_coord hx μ) hε hind hconj hSigma

/-- Lemma 21 (Appendix J.2):
`𝔼[⟨x, h⟩²] ≤ η ‖L†^{1/2} 𝔼[x xᵀ] L†^{1/2}‖_∞`. -/
theorem tighter_homophily_bd [DecidableEq ι] {P : Measure Ω} {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) {η : ℝ} {h : ι → ℝ} (hh : IsHomophilous L η h)
    (hmean0 : dotProduct h (onesVec ι) = 0)
    {x : Ω → ι → ℝ} (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) :
    ∫ ω, (dotProduct (x ω) h) ^ 2 ∂P ≤
      η * matrixSchattenNorm ⊤
        (CFC.sqrt L.covariancePseudoInverse * secondMomentMatrix P x *
          CFC.sqrt L.covariancePseudoInverse) := by
  rw [integral_dotProduct_sq_eq_quadForm_secondMomentMatrix hx h]
  set A := CFC.sqrt L.covariancePseudoInverse; set X := secondMomentMatrix P x
  set w := CFC.sqrt L *ᵥ h
  have hquad : dotProduct h (X *ᵥ h) = dotProduct w ((A * X * A) *ᵥ w) := by
    conv_lhs => rw [← sqrt_pseudoInverse_mulVec_sqrt_of_dotProduct_one_eq_zero hL hmean0]
    rw [dotProduct_mulVec_left, transpose_sqrt L.covariancePseudoInverse,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hquad]
  calc dotProduct w ((A * X * A) *ᵥ w)
      ≤ matrixSchattenNorm ⊤ (A * X * A) * dotProduct w w := dotProduct_mulVec_le_opNorm _ _
    _ ≤ matrixSchattenNorm ⊤ (A * X * A) * η := by
        rw [dotProduct_sqrt_self hL.1 h]
        exact mul_le_mul_of_nonneg_left hh (matrixSchattenNorm_nonneg ⊤ _)
    _ = η * matrixSchattenNorm ⊤ (A * X * A) := mul_comm _ _

/-- Centered Lemma 21 (Appendix J.2):
`𝔼[⟨x - μ, h⟩²] ≤ η ‖L†^{1/2} Cov(x) L†^{1/2}‖_∞`. -/
theorem tighter_homophily_bd_centered [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Matrix ι ι ℝ} (hL : IsConnectedLaplacian L) {η : ℝ} {h : ι → ℝ}
    (hh : IsHomophilous L η h) (hmean0 : dotProduct h (onesVec ι) = 0)
    {x : Ω → ι → ℝ} (hx : MemLp (fun ω ↦ WithLp.toLp 2 (x ω)) 2 P) :
    let μ : ι → ℝ := fun i ↦ ∫ ω, x ω i ∂P
    ∫ ω, (dotProduct (x ω - μ) h) ^ 2 ∂P ≤
      η * matrixSchattenNorm ⊤
        (CFC.sqrt L.covariancePseudoInverse * designCovMatrix P x *
          CFC.sqrt L.covariancePseudoInverse) := by
  intro μ; rw [← secondMomentMatrix_sub_mean_eq_designCovMatrix hx]
  exact tighter_homophily_bd hL hh hmean0 (memLp_sub_const_coord hx μ)

/-- Comparison between the tighter spectral homophily bound and the trace homophily bound:
for any PSD matrix `X`, `‖L†^{1/2} X L†^{1/2}‖_∞ ≤ Tr(L† X)`. -/
theorem tighter_homophily_le_trace [DecidableEq ι] (L : Matrix ι ι ℝ) {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) :
    matrixSchattenNorm ⊤
      (CFC.sqrt L.covariancePseudoInverse * X * CFC.sqrt L.covariancePseudoInverse) ≤
      (L.covariancePseudoInverse * X).trace := by
  set A := CFC.sqrt L.covariancePseudoInverse; set S := A * X * A
  have hS_psd : S.PosSemidef := by
    have hAh : Aᴴ = A := isHermitian_sqrt L.covariancePseudoInverse
    have h := hX.conjTranspose_mul_mul_same A; rwa [hAh] at h
  have htr : S.trace = (L.covariancePseudoInverse * X).trace := by
    calc (A * X * A).trace = (A * (A * X)).trace := Matrix.trace_mul_comm (A * X) A
      _ = ((A * A) * X).trace := by rw [Matrix.mul_assoc]
      _ = (L.covariancePseudoInverse * X).trace := by
          rw [sqrt_mul_sqrt_of_posSemidef (Matrix.posSemidef_covariancePseudoInverse L)]
  rw [← htr]
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Subsingleton.elim S 0]
  · rw [matrixSchattenNorm_top_of_posSemidef hS_psd]
    have hsum : S.trace = ∑ k : Fin (Fintype.card ι), hS_psd.isHermitian.eigenvalues₀ k := by
      have h1 : S.trace = ∑ i : ι, hS_psd.isHermitian.eigenvalues i := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          hS_psd.isHermitian.trace_eq_sum_eigenvalues
      rw [h1]; exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))
        (fun k ↦ hS_psd.isHermitian.eigenvalues₀ k) (fun i ↦ hS_psd.isHermitian.eigenvalues i)
        fun k ↦ by rw [hS_psd.isHermitian.eigenvalues_apply_equivOfCardEq k]).symm
    rw [hsum]
    exact Finset.single_le_sum (fun k _ ↦ hS_psd.eigenvalues₀_nonneg k)
      (Finset.mem_univ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card ι)))

private lemma robustness_centered_of_indep_binary [DecidableEq ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {p κ : ℝ} {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)]
    (hconj : q⁻¹ + qStar⁻¹ = 1) {z ε : Ω → ι → ℝ}
    (hx_lp : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
    (hmean : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 2 * p - 1)
    (hε_lp : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P) (hε_ind : IndepFun z ε P)
    (hε_bd : matrixSchattenNorm qStar (secondMomentMatrix P ε) ≤ κ) :
    Integrable (fun ω ↦ (dotProduct (binaryToRademacher (z ω) - fun _ ↦ 2 * p - 1) (ε ω)) ^ 2) P ∧
      ∫ ω, (dotProduct (binaryToRademacher (z ω) - fun _ ↦ 2 * p - 1) (ε ω)) ^ 2 ∂P ≤
        κ * matrixSchattenNorm q (designCovMatrix P fun ω ↦ binaryToRademacher (z ω)) := by
  have hμ_eq : (fun i ↦ ∫ ω, binaryToRademacher (z ω) i ∂P) = fun _ ↦ 2 * p - 1 := funext hmean
  have hfac := indepFun_mul_secondMoment_factor
    (indepFun_binaryToRademacher_sub hε_ind (fun _ ↦ 2 * p - 1))
    (memLp_sub_const_coord hx_lp _) hε_lp
  refine ⟨hfac.2, ?_⟩
  have hrb := robustness_bd_centered hx_lp hε_lp
    (by dsimp only; rw [hμ_eq]; exact hfac.1) hconj hε_bd
  dsimp only at hrb; rwa [hμ_eq] at hrb

end ComponentBounds

/-! ### 2. Horvitz--Thompson MSE Bounds (Theorems 2, 10, and Appendix J.3) -/

section HorvitzThompsonMSE

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

private lemma mse_bound_general_HT_core [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Matrix ι ι ℝ} (hL : IsConnectedLaplacian L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    (a b : ℝ) {η γ κ δ H : ℝ} {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    (hx_lp : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
    (hmean : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 2 * p - 1) {hα hφ : ι → ℝ}
    (hHα : ∫ ω, (dotProduct (binaryToRademacher (z ω) - fun _ ↦ 2 * p - 1) hα) ^ 2 ∂P ≤ η * H)
    (hHφ : ∫ ω, (dotProduct (binaryToRademacher (z ω) - fun _ ↦ 2 * p - 1) hφ) ^ 2 ∂P ≤ η * H)
    {εα εφ : Ω → ι → ℝ} (hεα_lp : ∀ i, MemLp (fun ω ↦ εα ω i) 2 P)
    (hεφ_lp : ∀ i, MemLp (fun ω ↦ εφ ω i) 2 P) (hεα_ind : IndepFun z εα P)
    (hεφ_ind : IndepFun z εφ P) (hεα_bd : matrixSchattenNorm qStar (secondMomentMatrix P εα) ≤ κ)
    (hεφ_bd : matrixSchattenNorm qStar (secondMomentMatrix P εφ) ≤ κ) {s : (ι → ℝ) → ι → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (onesVec ι) = 0) (hs_int : IsInterferent L γ s)
    (hs_mean : ∀ z', IsBinaryVec z' →
      (dotProduct (s z') ((1 / (Fintype.card ι : ℝ)) • onesVec ι)) ^ 2 ≤ δ)
    (hs_lp : ∀ i, MemLp (fun ω ↦ s (z ω) i) 2 P) :
    let β₁ := 1 / (2 * (Fintype.card ι : ℝ) * p * (1 - p))
    let β₂ := 1 / (2 * (Fintype.card ι : ℝ) * p)
    let X := designCovMatrix P (fun ω ↦ binaryToRademacher (z ω))
    ∫ ω, (horvitzThompsonEst p (z ω)
        (potentialOutcome (a • onesVec ι + hα + εα ω) (b • onesVec ι + hφ + εφ ω) s (z ω)) -
        gate (a • onesVec ι + hα + εα ω) (b • onesVec ι + hφ + εφ ω) s) ^ 2 ∂P ≤
      7 * (γ * β₁ ^ 2 * (L * X).trace + η * (β₁ ^ 2 + β₂ ^ 2) * H +
        κ * (β₁ ^ 2 + β₂ ^ 2) * matrixSchattenNorm q X +
        ((a * β₁ + b * β₂) ^ 2 + β₁ ^ 2 * δ) * (onesMatrix ι * X).trace) := by
  intro β₁ β₂ X
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set μ : ι → ℝ := fun _ ↦ 2 * p - 1
  have hμ_eq : (fun i ↦ ∫ ω, binaryToRademacher (z ω) i ∂P) = μ := funext hmean
  set d : Ω → ι → ℝ := fun ω ↦ binaryToRademacher (z ω) - μ
  have hd_lp := memLp_sub_const_coord hx_lp μ
  have hd_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ d ω i) P :=
    fun i ↦ (hd_lp i).aestronglyMeasurable
  have hd_bdd : ∀ ω i, |d ω i| ≤ 1 + |2 * p - 1| :=
    fun ω i ↦ abs_binaryToRademacher_sub_le (hz ω) (2 * p - 1) i
  have hC_nn : 0 ≤ 1 + |2 * p - 1| := by positivity
  obtain ⟨hstilde_mean0, hstilde_int, hsbar_lp, hstilde_lp⟩ :=
    interference_mean_decomp_props hL hn_ne hz hs_int hs_lp
  set sbar_c : Ω → ℝ := fun ω ↦ dotProduct (s (z ω)) ((1 / (Fintype.card ι : ℝ)) • onesVec ι)
  set sbar : Ω → ι → ℝ := fun ω ↦ sbar_c ω • onesVec ι
  set stilde : Ω → ι → ℝ := fun ω ↦ s (z ω) - sbar ω
  have hrbα := robustness_centered_of_indep_binary hconj hx_lp hmean hεα_lp hεα_ind hεα_bd
  have hrbφ := robustness_centered_of_indep_binary hconj hx_lp hmean hεφ_lp hεφ_ind hεφ_bd
  have herr : ∀ ω, horvitzThompsonEst p (z ω)
        (potentialOutcome (a • onesVec ι + hα + εα ω) (b • onesVec ι + hφ + εφ ω) s (z ω)) -
        gate (a • onesVec ι + hα + εα ω) (b • onesVec ι + hφ + εφ ω) s =
      (a * β₁ + b * β₂) * dotProduct (d ω) (onesVec ι) + β₁ * dotProduct (d ω) (sbar ω) +
        β₁ * dotProduct (d ω) hα + β₁ * dotProduct (d ω) (stilde ω) +
        β₁ * dotProduct (d ω) (εα ω) + β₂ * dotProduct (d ω) hφ +
        β₂ * dotProduct (d ω) (εφ ω) := fun ω ↦ by
    rw [gate_eq_mean_phi _ _ s hs0 hs1, horvitzThompson_error_eq hp0.ne' hp1.ne hn_ne _ _ s (hz ω)]
    have hs_split : s (z ω) = sbar ω + stilde ω := by simp [stilde]
    simp only [d, μ, β₁, β₂]; rw [hs_split]
    simp only [add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (onesVec ι), dotProduct_comm hα, dotProduct_comm (εα ω),
      dotProduct_comm (sbar ω), dotProduct_comm (stilde ω), dotProduct_comm hφ,
      dotProduct_comm (εφ ω)]; ring
  have hi₂_raw := integrable_dotProduct_sq_of_bdd_memLp hC_nn hd_meas hd_bdd hsbar_lp
  have hi₄_raw := integrable_dotProduct_sq_of_bdd_memLp hC_nn hd_meas hd_bdd hstilde_lp
  have hones_tr : ∫ ω, (dotProduct (d ω) (onesVec ι)) ^ 2 ∂P = (onesMatrix ι * X).trace := by
    simp_rw [dotProduct_onesVec_sq]
    have htr := integral_quadForm_centered_eq_trace_designCovMatrix hx_lp (onesMatrix ι)
    dsimp only at htr; rwa [hμ_eq] at htr
  have hb₁ : ∫ ω, ((a * β₁ + b * β₂) * dotProduct (d ω) (onesVec ι)) ^ 2 ∂P =
      (a * β₁ + b * β₂) ^ 2 * (onesMatrix ι * X).trace := by
    simp_rw [mul_pow]; rw [integral_const_mul, hones_tr]
  have hb₂ : ∫ ω, (β₁ * dotProduct (d ω) (sbar ω)) ^ 2 ∂P ≤
      β₁ ^ 2 * δ * (onesMatrix ι * X).trace := by
    have hpt : ∀ ω, (β₁ * dotProduct (d ω) (sbar ω)) ^ 2 ≤
        (β₁ ^ 2 * δ) * (dotProduct (d ω) (onesVec ι)) ^ 2 := fun ω ↦ by
      rw [show (β₁ * dotProduct (d ω) (sbar ω)) ^ 2 =
          (β₁ ^ 2 * sbar_c ω ^ 2) * (dotProduct (d ω) (onesVec ι)) ^ 2 by
        simp only [sbar, dotProduct_smul, smul_eq_mul]; ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hs_mean (z ω) (hz ω)) (sq_nonneg β₁)) (sq_nonneg _)
    calc ∫ ω, (β₁ * dotProduct (d ω) (sbar ω)) ^ 2 ∂P
        ≤ ∫ ω, (β₁ ^ 2 * δ) * (dotProduct (d ω) (onesVec ι)) ^ 2 ∂P :=
          integral_mono (integrable_const_mul_sq β₁ hi₂_raw)
            ((integrable_dotProduct_sq_const hd_lp (onesVec ι)).const_mul _) hpt
      _ = β₁ ^ 2 * δ * (onesMatrix ι * X).trace := by rw [integral_const_mul, hones_tr]
  have hb₃ := integral_const_mul_sq_le β₁ hHα
  have h4 := interference_bd_connected_centered hL hx_lp hstilde_int hstilde_mean0
    (by rwa [hμ_eq])
  dsimp only at h4; rw [hμ_eq] at h4
  have hb₄ := integral_const_mul_sq_le β₁ h4
  have hb₅ := integral_const_mul_sq_le β₁ hrbα.2
  have hb₆ := integral_const_mul_sq_le β₂ hHφ
  have hb₇ := integral_const_mul_sq_le β₂ hrbφ.2
  simp_rw [herr]
  have hmain := integral_sq_add7_le
    (fun ω ↦ (a * β₁ + b * β₂) * dotProduct (d ω) (onesVec ι))
    (fun ω ↦ β₁ * dotProduct (d ω) (sbar ω)) (fun ω ↦ β₁ * dotProduct (d ω) hα)
    (fun ω ↦ β₁ * dotProduct (d ω) (stilde ω)) (fun ω ↦ β₁ * dotProduct (d ω) (εα ω))
    (fun ω ↦ β₂ * dotProduct (d ω) hφ) (fun ω ↦ β₂ * dotProduct (d ω) (εφ ω))
    (aestronglyMeasurable_const_mul_dotProduct_const hd_meas (a * β₁ + b * β₂) (onesVec ι))
    (aestronglyMeasurable_const_mul_dotProduct hd_meas
      (fun i ↦ (hsbar_lp i).aestronglyMeasurable) β₁)
    (aestronglyMeasurable_const_mul_dotProduct_const hd_meas β₁ hα)
    (aestronglyMeasurable_const_mul_dotProduct hd_meas
      (fun i ↦ (hstilde_lp i).aestronglyMeasurable) β₁)
    (aestronglyMeasurable_const_mul_dotProduct hd_meas (fun i ↦ (hεα_lp i).aestronglyMeasurable) β₁)
    (aestronglyMeasurable_const_mul_dotProduct_const hd_meas β₂ hφ)
    (aestronglyMeasurable_const_mul_dotProduct hd_meas (fun i ↦ (hεφ_lp i).aestronglyMeasurable) β₂)
    (integrable_const_mul_sq _ (integrable_dotProduct_sq_const hd_lp (onesVec ι)))
    (integrable_const_mul_sq β₁ hi₂_raw)
    (integrable_const_mul_sq β₁ (integrable_dotProduct_sq_const hd_lp hα))
    (integrable_const_mul_sq β₁ hi₄_raw) (integrable_const_mul_sq β₁ hrbα.1)
    (integrable_const_mul_sq β₂ (integrable_dotProduct_sq_const hd_lp hφ))
    (integrable_const_mul_sq β₂ hrbφ.1)
  linarith only [hmain, hb₁, hb₂, hb₃, hb₄, hb₅, hb₆, hb₇]

/-- Theorem 10 (Appendix B and Appendix J.2): non-symmetric
worst-case MSE bound for the vanilla Horvitz--Thompson GATE estimator with uniform marginal
treatment probability `p ∈ (0, 1)`. -/
theorem mse_bound_general_HT [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Matrix ι ι ℝ} (hL : IsConnectedLaplacian L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    (a b : ℝ) {η γ κ δ : ℝ} {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    (hx_lp : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
    (hmean : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 2 * p - 1)
    {hα hφ : ι → ℝ} (hhα : IsHomophilous L η hα) (hhφ : IsHomophilous L η hφ)
    (hhα0 : dotProduct hα (onesVec ι) = 0) (hhφ0 : dotProduct hφ (onesVec ι) = 0)
    {εα εφ : Ω → ι → ℝ} (hεα_lp : ∀ i, MemLp (fun ω ↦ εα ω i) 2 P)
    (hεφ_lp : ∀ i, MemLp (fun ω ↦ εφ ω i) 2 P) (hεα_ind : IndepFun z εα P)
    (hεφ_ind : IndepFun z εφ P) (hεα_bd : matrixSchattenNorm qStar (secondMomentMatrix P εα) ≤ κ)
    (hεφ_bd : matrixSchattenNorm qStar (secondMomentMatrix P εφ) ≤ κ) {s : (ι → ℝ) → ι → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (onesVec ι) = 0) (hs_int : IsInterferent L γ s)
    (hs_mean : ∀ z', IsBinaryVec z' →
      (dotProduct (s z') ((1 / (Fintype.card ι : ℝ)) • onesVec ι)) ^ 2 ≤ δ)
    (hs_lp : ∀ i, MemLp (fun ω ↦ s (z ω) i) 2 P) :
    let α := fun ω ↦ a • onesVec ι + hα + εα ω
    let φ := fun ω ↦ b • onesVec ι + hφ + εφ ω
    let β₁ := 1 / (2 * (Fintype.card ι : ℝ) * p * (1 - p))
    let β₂ := 1 / (2 * (Fintype.card ι : ℝ) * p)
    let X := designCovMatrix P (fun ω ↦ binaryToRademacher (z ω))
    ∫ ω, (horvitzThompsonEst p (z ω) (potentialOutcome (α ω) (φ ω) s (z ω)) -
        gate (α ω) (φ ω) s) ^ 2 ∂P ≤
      7 * ((((γ * β₁ ^ 2) • L + (η * (β₁ ^ 2 + β₂ ^ 2)) • L.covariancePseudoInverse) * X).trace +
        κ * (β₁ ^ 2 + β₂ ^ 2) * matrixSchattenNorm q X +
        ((a * β₁ + b * β₂) ^ 2 + β₁ ^ 2 * δ) * (onesMatrix ι * X).trace) := by
  intro α φ β₁ β₂ X
  have hμ_eq : (fun i ↦ ∫ ω, binaryToRademacher (z ω) i ∂P) = fun _ ↦ 2 * p - 1 := funext hmean
  have hHα := homophily_bd_centered hL hhα hhα0 hx_lp
  have hHφ := homophily_bd_centered hL hhφ hhφ0 hx_lp
  dsimp only at hHα hHφ; rw [hμ_eq] at hHα hHφ
  have h := mse_bound_general_HT_core hL hp0 hp1 hconj a b hz hx_lp hmean hHα hHφ
    hεα_lp hεφ_lp hεα_ind hεφ_ind hεα_bd hεφ_bd hs0 hs1 hs_int hs_mean hs_lp
  dsimp only at h; rw [trace_add_smul_mul]; exact h

/-- Theorem 2 (Section 4.1): symmetric (`p = 1/2`)
worst-case MSE bound for the vanilla Horvitz--Thompson GATE estimator. -/
theorem mse_bound_general_HT_symmetric [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Matrix ι ι ℝ} (hL : IsConnectedLaplacian L)
    {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    (a b : ℝ) {η γ κ δ : ℝ} {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    (hx_lp : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
    (hmean : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 0)
    {hα hφ : ι → ℝ} (hhα : IsHomophilous L η hα) (hhφ : IsHomophilous L η hφ)
    (hhα0 : dotProduct hα (onesVec ι) = 0) (hhφ0 : dotProduct hφ (onesVec ι) = 0)
    {εα εφ : Ω → ι → ℝ} (hεα_lp : ∀ i, MemLp (fun ω ↦ εα ω i) 2 P)
    (hεφ_lp : ∀ i, MemLp (fun ω ↦ εφ ω i) 2 P) (hεα_ind : IndepFun z εα P)
    (hεφ_ind : IndepFun z εφ P) (hεα_bd : matrixSchattenNorm qStar (secondMomentMatrix P εα) ≤ κ)
    (hεφ_bd : matrixSchattenNorm qStar (secondMomentMatrix P εφ) ≤ κ) {s : (ι → ℝ) → ι → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (onesVec ι) = 0) (hs_int : IsInterferent L γ s)
    (hs_mean : ∀ z', IsBinaryVec z' →
      (dotProduct (s z') ((1 / (Fintype.card ι : ℝ)) • onesVec ι)) ^ 2 ≤ δ)
    (hs_lp : ∀ i, MemLp (fun ω ↦ s (z ω) i) 2 P) :
    let α := fun ω ↦ a • onesVec ι + hα + εα ω
    let φ := fun ω ↦ b • onesVec ι + hφ + εφ ω
    let X := secondMomentMatrix P (fun ω ↦ binaryToRademacher (z ω))
    let Δ := (a + b / 2) ^ 2 + δ
    ∫ ω, (horvitzThompsonEst (1 / 2) (z ω) (potentialOutcome (α ω) (φ ω) s (z ω)) -
        gate (α ω) (φ ω) s) ^ 2 ∂P ≤
      (28 / (Fintype.card ι : ℝ) ^ 2) *
        ((((5 * η / 4) • L.covariancePseudoInverse + γ • L + Δ • onesMatrix ι) * X).trace +
          (5 * κ / 4) * matrixSchattenNorm q X) := by
  intro α φ X Δ
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean' : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 2 * (1 / 2 : ℝ) - 1 := fun i ↦ by
    rw [hmean i]; norm_num
  have hgen := mse_bound_general_HT (p := (1 / 2 : ℝ)) hL (by norm_num) (by norm_num) hconj a b hz
    hx_lp hmean' hhα hhφ hhα0 hhφ0 hεα_lp hεφ_lp hεα_ind hεφ_ind hεα_bd hεφ_bd
    hs0 hs1 hs_int hs_mean hs_lp
  dsimp only at hgen
  rw [designCovMatrix_eq_secondMomentMatrix_of_mean_zero hx_lp hmean, trace_add_smul_mul] at hgen
  rw [Matrix.add_mul, Matrix.trace_add, trace_add_smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  refine hgen.trans_eq ?_; simp only [Δ]; field_simp [hn_ne]; ring

/-- Tighter MSE bound (Appendix J.3): tighter
Horvitz--Thompson MSE bound replacing `Tr(L† X)` with `‖L†^{1/2} X L†^{1/2}‖_∞`. -/
theorem tight_mse_bound_general_HT [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Matrix ι ι ℝ} (hL : IsConnectedLaplacian L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    (a b : ℝ) {η γ κ δ : ℝ} {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    (hx_lp : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
    (hmean : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 2 * p - 1)
    {hα hφ : ι → ℝ} (hhα : IsHomophilous L η hα) (hhφ : IsHomophilous L η hφ)
    (hhα0 : dotProduct hα (onesVec ι) = 0) (hhφ0 : dotProduct hφ (onesVec ι) = 0)
    {εα εφ : Ω → ι → ℝ} (hεα_lp : ∀ i, MemLp (fun ω ↦ εα ω i) 2 P)
    (hεφ_lp : ∀ i, MemLp (fun ω ↦ εφ ω i) 2 P) (hεα_ind : IndepFun z εα P)
    (hεφ_ind : IndepFun z εφ P) (hεα_bd : matrixSchattenNorm qStar (secondMomentMatrix P εα) ≤ κ)
    (hεφ_bd : matrixSchattenNorm qStar (secondMomentMatrix P εφ) ≤ κ) {s : (ι → ℝ) → ι → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (onesVec ι) = 0) (hs_int : IsInterferent L γ s)
    (hs_mean : ∀ z', IsBinaryVec z' →
      (dotProduct (s z') ((1 / (Fintype.card ι : ℝ)) • onesVec ι)) ^ 2 ≤ δ)
    (hs_lp : ∀ i, MemLp (fun ω ↦ s (z ω) i) 2 P) :
    let α := fun ω ↦ a • onesVec ι + hα + εα ω
    let φ := fun ω ↦ b • onesVec ι + hφ + εφ ω
    let β₁ := 1 / (2 * (Fintype.card ι : ℝ) * p * (1 - p))
    let β₂ := 1 / (2 * (Fintype.card ι : ℝ) * p)
    let X := designCovMatrix P (fun ω ↦ binaryToRademacher (z ω))
    ∫ ω, (horvitzThompsonEst p (z ω) (potentialOutcome (α ω) (φ ω) s (z ω)) -
        gate (α ω) (φ ω) s) ^ 2 ∂P ≤
      7 * (γ * β₁ ^ 2 * (L * X).trace +
        η * (β₁ ^ 2 + β₂ ^ 2) * matrixSchattenNorm ⊤
          (CFC.sqrt L.covariancePseudoInverse * X * CFC.sqrt L.covariancePseudoInverse) +
        κ * (β₁ ^ 2 + β₂ ^ 2) * matrixSchattenNorm q X +
        ((a * β₁ + b * β₂) ^ 2 + β₁ ^ 2 * δ) * (onesMatrix ι * X).trace) := by
  intro α φ β₁ β₂ X
  have hμ_eq : (fun i ↦ ∫ ω, binaryToRademacher (z ω) i ∂P) = fun _ ↦ 2 * p - 1 := funext hmean
  have hHα := tighter_homophily_bd_centered hL hhα hhα0 hx_lp
  have hHφ := tighter_homophily_bd_centered hL hhφ hhφ0 hx_lp
  dsimp only at hHα hHφ; rw [hμ_eq] at hHα hHφ
  exact mse_bound_general_HT_core hL hp0 hp1 hconj a b hz hx_lp hmean hHα hHφ
    hεα_lp hεφ_lp hεα_ind hεφ_ind hεα_bd hεφ_bd hs0 hs1 hs_int hs_mean hs_lp

end HorvitzThompsonMSE

/-! ### 3. Generalizations: Multi-Kernel, Disconnected Components & Difference-in-Means -/

section Generalizations

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Theorem 11 (Appendix F.1), repaired for `arXiv:2601.17145v3`: adds `hhα_orth`/`hhφ_orth`
(`ker(K_f^i)` orthogonality), inner-sum parentheses, and `β₁, β₂` alignment; see
`README.md#formalization-notes`. -/
theorem mse_bound_general_HT_network_kernels [Nonempty ι] {ι_hα ι_hφ ι_εα ι_εφ : Type*}
    [Fintype ι_hα] [Fintype ι_hφ] [Fintype ι_εα] [Fintype ι_εφ]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a b : ℝ)
    {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    (hx_lp : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
    (hmean : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 2 * p - 1)
    {Kα : ι_hα → Matrix ι ι ℝ} (hKα : ∀ k, (Kα k).PosSemidef) {ηα : ι_hα → ℝ} {hα : ι_hα → ι → ℝ}
    (hhα : ∀ k, IsKernelHomophilous (Kα k) (ηα k) (hα k))
    (hhα_orth : ∀ k (v : ι → ℝ), Kα k *ᵥ v = 0 → dotProduct (hα k) v = 0)
    {Kφ : ι_hφ → Matrix ι ι ℝ} (hKφ : ∀ k, (Kφ k).PosSemidef) {ηφ : ι_hφ → ℝ} {hφ : ι_hφ → ι → ℝ}
    (hhφ : ∀ k, IsKernelHomophilous (Kφ k) (ηφ k) (hφ k))
    (hhφ_orth : ∀ k (v : ι → ℝ), Kφ k *ᵥ v = 0 → dotProduct (hφ k) v = 0)
    {qα qStarα : ι_εα → ℝ≥0∞} [∀ k, Fact (1 ≤ qα k)] [∀ k, Fact (1 ≤ qStarα k)]
    (hconjα : ∀ k, (qα k)⁻¹ + (qStarα k)⁻¹ = 1) {κα : ι_εα → ℝ} {εα : ι_εα → Ω → ι → ℝ}
    (hεα_lp : ∀ k i, MemLp (fun ω ↦ εα k ω i) 2 P) (hεα_ind : ∀ k, IndepFun z (εα k) P)
    (hεα_bd : ∀ k, matrixSchattenNorm (qStarα k) (secondMomentMatrix P (εα k)) ≤ κα k)
    {qφ qStarφ : ι_εφ → ℝ≥0∞} [∀ k, Fact (1 ≤ qφ k)] [∀ k, Fact (1 ≤ qStarφ k)]
    (hconjφ : ∀ k, (qφ k)⁻¹ + (qStarφ k)⁻¹ = 1) {κφ : ι_εφ → ℝ} {εφ : ι_εφ → Ω → ι → ℝ}
    (hεφ_lp : ∀ k i, MemLp (fun ω ↦ εφ k ω i) 2 P) (hεφ_ind : ∀ k, IndepFun z (εφ k) P)
    (hεφ_bd : ∀ k, matrixSchattenNorm (qStarφ k) (secondMomentMatrix P (εφ k)) ≤ κφ k) :
    let N := Fintype.card ι_hα + Fintype.card ι_hφ + Fintype.card ι_εα + Fintype.card ι_εφ
    let α := fun ω ↦ a • onesVec ι + ∑ k, hα k + ∑ k, εα k ω
    let φ := fun ω ↦ b • onesVec ι + ∑ k, hφ k + ∑ k, εφ k ω
    let β₁ := 1 / (2 * (Fintype.card ι : ℝ) * p * (1 - p))
    let β₂ := 1 / (2 * (Fintype.card ι : ℝ) * p)
    let X := designCovMatrix P (fun ω ↦ binaryToRademacher (z ω))
    ∫ ω, (horvitzThompsonEst p (z ω) (potentialOutcome (α ω) (φ ω) (fun _ ↦ 0) (z ω)) -
        gate (α ω) (φ ω) (fun _ ↦ 0)) ^ 2 ∂P ≤
      ((N + 1 : ℕ) : ℝ) *
        ((a * β₁ + b * β₂) ^ 2 * (onesMatrix ι * X).trace +
          β₁ ^ 2 * (∑ k, ηα k * ((Kα k).covariancePseudoInverse * X).trace +
            ∑ k, κα k * matrixSchattenNorm (qα k) X) +
          β₂ ^ 2 * (∑ k, ηφ k * ((Kφ k).covariancePseudoInverse * X).trace +
            ∑ k, κφ k * matrixSchattenNorm (qφ k) X)) := by
  intro N α φ β₁ β₂ X
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set μ : ι → ℝ := fun _ ↦ 2 * p - 1
  have hμ_eq : (fun i ↦ ∫ ω, binaryToRademacher (z ω) i ∂P) = μ := funext hmean
  set d : Ω → ι → ℝ := fun ω ↦ binaryToRademacher (z ω) - μ
  have hd_lp := memLp_sub_const_coord hx_lp μ
  have hd_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ d ω i) P :=
    fun i ↦ (hd_lp i).aestronglyMeasurable
  let J := Unit ⊕ (ι_hα ⊕ ι_hφ) ⊕ (ι_εα ⊕ ι_εφ)
  have hcardJ : Fintype.card J = N + 1 := by
    simp only [J, N, Fintype.card_sum, Fintype.card_unit]; omega
  let term : Ω → J → ℝ := fun ω j ↦ match j with
    | Sum.inl () => (a * β₁ + b * β₂) * dotProduct (d ω) (onesVec ι)
    | Sum.inr (Sum.inl (Sum.inl k)) => β₁ * dotProduct (d ω) (hα k)
    | Sum.inr (Sum.inl (Sum.inr k)) => β₂ * dotProduct (d ω) (hφ k)
    | Sum.inr (Sum.inr (Sum.inl k)) => β₁ * dotProduct (d ω) (εα k ω)
    | Sum.inr (Sum.inr (Sum.inr k)) => β₂ * dotProduct (d ω) (εφ k ω)
  have herr : ∀ ω, horvitzThompsonEst p (z ω)
      (potentialOutcome (α ω) (φ ω) (fun _ ↦ 0) (z ω)) -
      gate (α ω) (φ ω) (fun _ ↦ 0) = ∑ j : J, term ω j := fun ω ↦ by
    rw [gate_eq_mean_phi (α ω) (φ ω) (fun _ ↦ 0) rfl rfl,
      horvitzThompson_error_eq hp0.ne' hp1.ne hn_ne (α ω) (φ ω) (fun _ ↦ 0) (hz ω)]
    simp only [J, Fintype.sum_sum_type, Fintype.sum_unique, term, α, φ, d, μ, β₁, β₂, add_zero,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, sum_dotProduct]
    rw [dotProduct_comm (onesVec ι), ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp_rw [dotProduct_comm (hα _), dotProduct_comm (hφ _), dotProduct_comm (εα _ ω),
      dotProduct_comm (εφ _ ω)]; ring
  have hrbα := fun k ↦ robustness_centered_of_indep_binary (hconjα k) hx_lp hmean (hεα_lp k)
    (hεα_ind k) (hεα_bd k)
  have hrbφ := fun k ↦ robustness_centered_of_indep_binary (hconjφ k) hx_lp hmean (hεφ_lp k)
    (hεφ_ind k) (hεφ_bd k)
  have hmain := integral_sq_finset_sum_le (P := P) (f := term)
    (by rintro (⟨⟩ | ((k | k) | (k | k)))
        · exact aestronglyMeasurable_const_mul_dotProduct_const hd_meas
            (a * β₁ + b * β₂) (onesVec ι)
        · exact aestronglyMeasurable_const_mul_dotProduct_const hd_meas β₁ (hα k)
        · exact aestronglyMeasurable_const_mul_dotProduct_const hd_meas β₂ (hφ k)
        · exact aestronglyMeasurable_const_mul_dotProduct hd_meas
            (fun i ↦ (hεα_lp k i).aestronglyMeasurable) β₁
        · exact aestronglyMeasurable_const_mul_dotProduct hd_meas
            (fun i ↦ (hεφ_lp k i).aestronglyMeasurable) β₂)
    (by rintro (⟨⟩ | ((k | k) | (k | k)))
        · exact integrable_const_mul_sq _ (integrable_dotProduct_sq_const hd_lp (onesVec ι))
        · exact integrable_const_mul_sq β₁ (integrable_dotProduct_sq_const hd_lp (hα k))
        · exact integrable_const_mul_sq β₂ (integrable_dotProduct_sq_const hd_lp (hφ k))
        · exact integrable_const_mul_sq β₁ (hrbα k).1
        · exact integrable_const_mul_sq β₂ (hrbφ k).1)
  rw [hcardJ] at hmain; simp_rw [herr]
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simp only [J, Fintype.sum_sum_type, Fintype.sum_unique]
  have h0 : ∫ ω, term ω (Sum.inl ()) ^ 2 ∂P = (a * β₁ + b * β₂) ^ 2 * (onesMatrix ι * X).trace := by
    simp_rw [term, mul_pow, dotProduct_onesVec_sq]; rw [integral_const_mul]
    have htr := integral_quadForm_centered_eq_trace_designCovMatrix hx_lp (onesMatrix ι)
    dsimp only at htr; rw [hμ_eq] at htr; rw [htr]
  have h1 : ∑ k : ι_hα, ∫ ω, term ω (Sum.inr (Sum.inl (Sum.inl k))) ^ 2 ∂P ≤
      β₁ ^ 2 * ∑ k : ι_hα, ηα k * ((Kα k).covariancePseudoInverse * X).trace := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ integral_const_mul_sq_le β₁ ?_
    have hk := kernel_homophily_bd_centered (hKα k) (hhα k) (hhα_orth k) hx_lp
    dsimp only at hk; rwa [hμ_eq] at hk
  have h2 : ∑ k : ι_hφ, ∫ ω, term ω (Sum.inr (Sum.inl (Sum.inr k))) ^ 2 ∂P ≤
      β₂ ^ 2 * ∑ k : ι_hφ, ηφ k * ((Kφ k).covariancePseudoInverse * X).trace := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ integral_const_mul_sq_le β₂ ?_
    have hk := kernel_homophily_bd_centered (hKφ k) (hhφ k) (hhφ_orth k) hx_lp
    dsimp only at hk; rwa [hμ_eq] at hk
  have h3 : ∑ k : ι_εα, ∫ ω, term ω (Sum.inr (Sum.inr (Sum.inl k))) ^ 2 ∂P ≤
      β₁ ^ 2 * ∑ k : ι_εα, κα k * matrixSchattenNorm (qα k) X := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ integral_const_mul_sq_le β₁ (hrbα k).2
  have h4 : ∑ k : ι_εφ, ∫ ω, term ω (Sum.inr (Sum.inr (Sum.inr k))) ^ 2 ∂P ≤
      β₂ ^ 2 * ∑ k : ι_εφ, κφ k * matrixSchattenNorm (qφ k) X := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ integral_const_mul_sq_le β₂ (hrbφ k).2
  linarith only [h0, h1, h2, h3, h4]

private lemma mse_bound_general_projection_core [Nonempty ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : Matrix ι ι ℝ} (hL : L.PosSemidef)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    {η γ κ : ℝ} {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    (hx_lp : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
    (hmean : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 2 * p - 1) {α₀ φ₀ : ι → ℝ}
    (hhα : IsHomophilous L η ((1 - kernelProj L) *ᵥ α₀))
    (hhφ : IsHomophilous L η ((1 - kernelProj L) *ᵥ φ₀))
    {εα εφ : Ω → ι → ℝ} (hεα_lp : ∀ i, MemLp (fun ω ↦ εα ω i) 2 P)
    (hεφ_lp : ∀ i, MemLp (fun ω ↦ εφ ω i) 2 P) (hεα_ind : IndepFun z εα P)
    (hεφ_ind : IndepFun z εφ P) (hεα_bd : matrixSchattenNorm qStar (secondMomentMatrix P εα) ≤ κ)
    (hεφ_bd : matrixSchattenNorm qStar (secondMomentMatrix P εφ) ≤ κ) {s : (ι → ℝ) → ι → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (onesVec ι) = 0) (hs_int : IsInterferent L γ s)
    (hs_lp : ∀ i, MemLp (fun ω ↦ s (z ω) i) 2 P) :
    let P_ker := kernelProj L
    let d : Ω → ι → ℝ := fun ω ↦ binaryToRademacher (z ω) - fun _ ↦ 2 * p - 1
    let β₁ := 1 / (2 * (Fintype.card ι : ℝ) * p * (1 - p))
    let β₂ := 1 / (2 * (Fintype.card ι : ℝ) * p)
    let X := designCovMatrix P (fun ω ↦ binaryToRademacher (z ω))
    let s6 : Ω → ℝ := fun ω ↦
      dotProduct (d ω) (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) +
        β₁ * dotProduct (d ω) ((1 - P_ker) *ᵥ α₀) + β₁ * dotProduct (d ω) ((1 - P_ker) *ᵥ s (z ω)) +
        β₁ * dotProduct (d ω) (εα ω) + β₂ * dotProduct (d ω) ((1 - P_ker) *ᵥ φ₀) +
        β₂ * dotProduct (d ω) (εφ ω)
    let base := (((γ * β₁ ^ 2) • L + (η * (β₁ ^ 2 + β₂ ^ 2)) • L.covariancePseudoInverse) * X).trace
        + κ * (β₁ ^ 2 + β₂ ^ 2) * matrixSchattenNorm q X +
        dotProduct (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) *
          (P_ker * X).trace
    (∀ ω, horvitzThompsonEst p (z ω) (potentialOutcome (α₀ + εα ω) (φ₀ + εφ ω) s (z ω)) -
        gate (α₀ + εα ω) (φ₀ + εφ ω) s = s6 ω + β₁ * dotProduct (d ω) (P_ker *ᵥ s (z ω))) ∧
      (∫ ω, s6 ω ^ 2 ∂P ≤ 6 * base) ∧
      (∀ B : ℝ, ∫ ω, (β₁ * dotProduct (d ω) (P_ker *ᵥ s (z ω))) ^ 2 ∂P ≤ B →
        ∫ ω, (s6 ω + β₁ * dotProduct (d ω) (P_ker *ᵥ s (z ω))) ^ 2 ∂P ≤ 7 * (base + B)) := by
  intro P_ker d β₁ β₂ X s6 base
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hμ_eq : (fun i ↦ ∫ ω, binaryToRademacher (z ω) i ∂P) = fun _ ↦ 2 * p - 1 := funext hmean
  have hd_lp := memLp_sub_const_coord hx_lp (fun _ ↦ 2 * p - 1)
  have hd_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ d ω i) P :=
    fun i ↦ (hd_lp i).aestronglyMeasurable
  have hd_bdd : ∀ ω i, |d ω i| ≤ 1 + |2 * p - 1| :=
    fun ω i ↦ abs_binaryToRademacher_sub_le (hz ω) (2 * p - 1) i
  have hC_nn : 0 ≤ 1 + |2 * p - 1| := by positivity
  have hs_orth_lp := memLp_mulVec_coord (1 - P_ker) hs_lp
  have hs_ker_lp := memLp_mulVec_coord P_ker hs_lp
  have hrbα := robustness_centered_of_indep_binary hconj hx_lp hmean hεα_lp hεα_ind hεα_bd
  have hrbφ := robustness_centered_of_indep_binary hconj hx_lp hmean hεφ_lp hεφ_ind hεφ_bd
  have herr : ∀ ω, horvitzThompsonEst p (z ω) (potentialOutcome (α₀ + εα ω) (φ₀ + εφ ω) s (z ω)) -
        gate (α₀ + εα ω) (φ₀ + εφ ω) s =
      s6 ω + β₁ * dotProduct (d ω) (P_ker *ᵥ s (z ω)) := fun ω ↦ by
    rw [gate_eq_mean_phi _ _ s hs0 hs1, horvitzThompson_error_eq hp0.ne' hp1.ne hn_ne _ _ s (hz ω)]
    have hsplit : ∀ v : ι → ℝ, v = P_ker *ᵥ v + (1 - P_ker) *ᵥ v := fun v ↦ by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    simp only [s6, d, β₁, β₂]
    conv_lhs => rw [hsplit α₀, hsplit (s (z ω)), hsplit φ₀]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (P_ker *ᵥ α₀), dotProduct_comm ((1 - P_ker) *ᵥ α₀),
      dotProduct_comm (εα ω), dotProduct_comm (P_ker *ᵥ s (z ω)),
      dotProduct_comm ((1 - P_ker) *ᵥ s (z ω)), dotProduct_comm (P_ker *ᵥ φ₀),
      dotProduct_comm ((1 - P_ker) *ᵥ φ₀), dotProduct_comm (εφ ω)]; ring
  have hi₃_raw := integrable_dotProduct_sq_of_bdd_memLp hC_nn hd_meas hd_bdd hs_orth_lp
  have hi₇_raw := integrable_dotProduct_sq_of_bdd_memLp hC_nn hd_meas hd_bdd hs_ker_lp
  have hb₁ : ∫ ω, (dotProduct (d ω) (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀))) ^ 2 ∂P ≤
      dotProduct (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) *
        (P_ker * X).trace := by
    have htr := integral_quadForm_centered_eq_trace_designCovMatrix hx_lp P_ker
    dsimp only at htr; rw [hμ_eq] at htr
    calc ∫ ω, (dotProduct (d ω) (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀))) ^ 2 ∂P
        ≤ ∫ ω, dotProduct (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) *
            dotProduct (d ω) (P_ker *ᵥ d ω) ∂P :=
          integral_mono (integrable_dotProduct_sq_const hd_lp _)
            ((integrable_quadForm hd_lp P_ker).const_mul _)
            (fun ω ↦ dotProduct_sq_le_quadForm_kernelProj hL (d ω) (β₁ • α₀ + β₂ • φ₀))
      _ = dotProduct (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) *
            (P_ker * X).trace := by rw [integral_const_mul, htr]
  have h2 := kernel_homophily_bd_centered hL hhα (orth_ker_one_sub_kernelProj hL α₀) hx_lp
  dsimp only at h2; rw [hμ_eq] at h2
  have hb₂ := integral_const_mul_sq_le β₁ h2
  have h3 := interference_bd_centered hL hx_lp
    (fun ω ↦ by rw [quadForm_pseudoInverse_one_sub_kernelProj]; exact hs_int (z ω) (hz ω))
    (fun ω ↦ orth_ker_one_sub_kernelProj hL (s (z ω))) (by rwa [hμ_eq])
  dsimp only at h3; rw [hμ_eq] at h3
  have hb₃ := integral_const_mul_sq_le β₁ h3
  have hb₄ := integral_const_mul_sq_le β₁ hrbα.2
  have h5 := kernel_homophily_bd_centered hL hhφ (orth_ker_one_sub_kernelProj hL φ₀) hx_lp
  dsimp only at h5; rw [hμ_eq] at h5
  have hb₅ := integral_const_mul_sq_le β₂ h5
  have hb₆ := integral_const_mul_sq_le β₂ hrbφ.2
  have hm₁ : AEStronglyMeasurable (fun ω ↦ dotProduct (d ω) (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀))) P := by
    simpa only [one_mul] using
      aestronglyMeasurable_const_mul_dotProduct_const hd_meas 1 (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀))
  have hm₂ := aestronglyMeasurable_const_mul_dotProduct_const hd_meas β₁ ((1 - P_ker) *ᵥ α₀)
  have hm₃ := aestronglyMeasurable_const_mul_dotProduct hd_meas
    (fun i ↦ (hs_orth_lp i).aestronglyMeasurable) β₁
  have hm₄ := aestronglyMeasurable_const_mul_dotProduct hd_meas
    (fun i ↦ (hεα_lp i).aestronglyMeasurable) β₁
  have hm₅ := aestronglyMeasurable_const_mul_dotProduct_const hd_meas β₂ ((1 - P_ker) *ᵥ φ₀)
  have hm₆ := aestronglyMeasurable_const_mul_dotProduct hd_meas
    (fun i ↦ (hεφ_lp i).aestronglyMeasurable) β₂
  have hm₇ := aestronglyMeasurable_const_mul_dotProduct hd_meas
    (fun i ↦ (hs_ker_lp i).aestronglyMeasurable) β₁
  have hi₁ := integrable_dotProduct_sq_const hd_lp (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀))
  have hi₂ := integrable_const_mul_sq β₁ (integrable_dotProduct_sq_const hd_lp ((1 - P_ker) *ᵥ α₀))
  have hi₃ := integrable_const_mul_sq β₁ hi₃_raw
  have hi₄ := integrable_const_mul_sq β₁ hrbα.1
  have hi₅ := integrable_const_mul_sq β₂ (integrable_dotProduct_sq_const hd_lp ((1 - P_ker) *ᵥ φ₀))
  have hi₆ := integrable_const_mul_sq β₂ hrbφ.1
  have hi₇ := integrable_const_mul_sq β₁ hi₇_raw
  have hbase_eq : base = γ * β₁ ^ 2 * (L * X).trace +
      η * (β₁ ^ 2 + β₂ ^ 2) * (L.covariancePseudoInverse * X).trace +
      κ * (β₁ ^ 2 + β₂ ^ 2) * matrixSchattenNorm q X +
      dotProduct (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) *
        (P_ker * X).trace := by simp only [base]; rw [trace_add_smul_mul]
  refine ⟨herr, ?_, fun B hB ↦ ?_⟩
  · have h6 := integral_sq_add6_le _ _ _ _ _ _ hm₁ hm₂ hm₃ hm₄ hm₅ hm₆ hi₁ hi₂ hi₃ hi₄ hi₅ hi₆
    linarith only [h6, hb₁, hb₂, hb₃, hb₄, hb₅, hb₆, hbase_eq]
  · have h7 := integral_sq_add7_le _ _ _ _ _ _ _
      hm₁ hm₂ hm₃ hm₄ hm₅ hm₆ hm₇ hi₁ hi₂ hi₃ hi₄ hi₅ hi₆ hi₇
    linarith only [h7, hb₁, hb₂, hb₃, hb₄, hb₅, hb₆, hB, hbase_eq]

/-- Theorem 12 (Appendix F.2), 6-term bound when
interference is orthogonal to `ker(L)` (`kernelProj L *ᵥ s z = 0`). -/
theorem mse_bound_general_projection_orth [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    {η γ κ : ℝ} {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    (hx_lp : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
    (hmean : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 2 * p - 1) {α₀ φ₀ : ι → ℝ}
    (hhα : IsHomophilous L η ((1 - kernelProj L) *ᵥ α₀))
    (hhφ : IsHomophilous L η ((1 - kernelProj L) *ᵥ φ₀))
    {εα εφ : Ω → ι → ℝ} (hεα_lp : ∀ i, MemLp (fun ω ↦ εα ω i) 2 P)
    (hεφ_lp : ∀ i, MemLp (fun ω ↦ εφ ω i) 2 P) (hεα_ind : IndepFun z εα P)
    (hεφ_ind : IndepFun z εφ P) (hεα_bd : matrixSchattenNorm qStar (secondMomentMatrix P εα) ≤ κ)
    (hεφ_bd : matrixSchattenNorm qStar (secondMomentMatrix P εφ) ≤ κ) {s : (ι → ℝ) → ι → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (onesVec ι) = 0) (hs_int : IsInterferent L γ s)
    (hs_ker : ∀ z', IsBinaryVec z' → kernelProj L *ᵥ s z' = 0)
    (hs_lp : ∀ i, MemLp (fun ω ↦ s (z ω) i) 2 P) :
    let P_ker := kernelProj L
    let β₁ := 1 / (2 * (Fintype.card ι : ℝ) * p * (1 - p))
    let β₂ := 1 / (2 * (Fintype.card ι : ℝ) * p)
    let X := designCovMatrix P (fun ω ↦ binaryToRademacher (z ω))
    ∫ ω, (horvitzThompsonEst p (z ω) (potentialOutcome (α₀ + εα ω) (φ₀ + εφ ω) s (z ω)) -
        gate (α₀ + εα ω) (φ₀ + εφ ω) s) ^ 2 ∂P ≤
      6 * ((((γ * β₁ ^ 2) • L + (η * (β₁ ^ 2 + β₂ ^ 2)) • L.covariancePseudoInverse) * X).trace +
        κ * (β₁ ^ 2 + β₂ ^ 2) * matrixSchattenNorm q X +
        dotProduct (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) *
          (P_ker * X).trace) := by
  obtain ⟨herr, hbd6, _⟩ := mse_bound_general_projection_core hL hp0 hp1 hconj hz hx_lp hmean
    hhα hhφ hεα_lp hεφ_lp hεα_ind hεφ_ind hεα_bd hεφ_bd hs0 hs1 hs_int hs_lp
  have herr6 : ∀ ω, (horvitzThompsonEst p (z ω)
        (potentialOutcome (α₀ + εα ω) (φ₀ + εφ ω) s (z ω)) -
        gate (α₀ + εα ω) (φ₀ + εφ ω) s) ^ 2 = _ := fun ω ↦ by
    rw [herr ω, hs_ker (z ω) (hz ω), dotProduct_zero, mul_zero, add_zero]
  simpa only [herr6] using hbd6

/-- Theorem 12 (Appendix F.2), repaired 7-term
bound controlling the kernel-projected interference `‖kernelProj L *ᵥ s(z)‖₂² ≤ δ_ker`. -/
theorem mse_bound_general_projection [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    {η γ κ δ_ker : ℝ} {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    (hx_lp : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
    (hmean : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 2 * p - 1) {α₀ φ₀ : ι → ℝ}
    (hhα : IsHomophilous L η ((1 - kernelProj L) *ᵥ α₀))
    (hhφ : IsHomophilous L η ((1 - kernelProj L) *ᵥ φ₀))
    {εα εφ : Ω → ι → ℝ} (hεα_lp : ∀ i, MemLp (fun ω ↦ εα ω i) 2 P)
    (hεφ_lp : ∀ i, MemLp (fun ω ↦ εφ ω i) 2 P) (hεα_ind : IndepFun z εα P)
    (hεφ_ind : IndepFun z εφ P) (hεα_bd : matrixSchattenNorm qStar (secondMomentMatrix P εα) ≤ κ)
    (hεφ_bd : matrixSchattenNorm qStar (secondMomentMatrix P εφ) ≤ κ) {s : (ι → ℝ) → ι → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (onesVec ι) = 0) (hs_int : IsInterferent L γ s)
    (hs_ker : ∀ z', IsBinaryVec z' →
      dotProduct (kernelProj L *ᵥ s z') (kernelProj L *ᵥ s z') ≤ δ_ker)
    (hs_lp : ∀ i, MemLp (fun ω ↦ s (z ω) i) 2 P) :
    let P_ker := kernelProj L
    let β₁ := 1 / (2 * (Fintype.card ι : ℝ) * p * (1 - p))
    let β₂ := 1 / (2 * (Fintype.card ι : ℝ) * p)
    let X := designCovMatrix P (fun ω ↦ binaryToRademacher (z ω))
    ∫ ω, (horvitzThompsonEst p (z ω) (potentialOutcome (α₀ + εα ω) (φ₀ + εφ ω) s (z ω)) -
        gate (α₀ + εα ω) (φ₀ + εφ ω) s) ^ 2 ∂P ≤
      7 * ((((γ * β₁ ^ 2) • L + (η * (β₁ ^ 2 + β₂ ^ 2)) • L.covariancePseudoInverse) * X).trace +
        κ * (β₁ ^ 2 + β₂ ^ 2) * matrixSchattenNorm q X +
        (dotProduct (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) (P_ker *ᵥ (β₁ • α₀ + β₂ • φ₀)) +
          β₁ ^ 2 * δ_ker) * (P_ker * X).trace) := by
  intro P_ker β₁ β₂ X
  have hμ_eq : (fun i ↦ ∫ ω, binaryToRademacher (z ω) i ∂P) = fun _ ↦ 2 * p - 1 := funext hmean
  set d : Ω → ι → ℝ := fun ω ↦ binaryToRademacher (z ω) - fun _ ↦ 2 * p - 1
  have hd_lp := memLp_sub_const_coord hx_lp (fun _ ↦ 2 * p - 1)
  have hC_nn : 0 ≤ 1 + |2 * p - 1| := by positivity
  obtain ⟨herr, _, hbd7⟩ := mse_bound_general_projection_core hL hp0 hp1 hconj hz hx_lp hmean
    hhα hhφ hεα_lp hεφ_lp hεα_ind hεφ_ind hεα_bd hεφ_bd hs0 hs1 hs_int hs_lp
  have hb₇ : ∫ ω, (β₁ * dotProduct (d ω) (P_ker *ᵥ s (z ω))) ^ 2 ∂P ≤
      β₁ ^ 2 * δ_ker * (P_ker * X).trace := by
    have htr := integral_quadForm_centered_eq_trace_designCovMatrix hx_lp P_ker
    dsimp only at htr; rw [hμ_eq] at htr
    have hi₇ := integrable_const_mul_sq β₁ <| integrable_dotProduct_sq_of_bdd_memLp hC_nn
      (fun i ↦ (hd_lp i).aestronglyMeasurable)
      (fun ω i ↦ abs_binaryToRademacher_sub_le (hz ω) (2 * p - 1) i)
      (memLp_mulVec_coord P_ker hs_lp)
    have hpt : ∀ ω, (β₁ * dotProduct (d ω) (P_ker *ᵥ s (z ω))) ^ 2 ≤
        (β₁ ^ 2 * δ_ker) * dotProduct (d ω) (P_ker *ᵥ d ω) := fun ω ↦ by
      rw [mul_pow]
      have hdP_nn : 0 ≤ dotProduct (d ω) (P_ker *ᵥ d ω) := by
        simpa [star_trivial] using (posSemidef_kernelProj hL).dotProduct_mulVec_nonneg (d ω)
      have h1 := (dotProduct_sq_le_quadForm_kernelProj hL (d ω) (s (z ω))).trans
        (mul_le_mul_of_nonneg_right (hs_ker (z ω) (hz ω)) hdP_nn)
      calc β₁ ^ 2 * (dotProduct (d ω) (P_ker *ᵥ s (z ω))) ^ 2
          ≤ β₁ ^ 2 * (δ_ker * dotProduct (d ω) (P_ker *ᵥ d ω)) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (β₁ ^ 2 * δ_ker) * dotProduct (d ω) (P_ker *ᵥ d ω) := by ring
    calc ∫ ω, (β₁ * dotProduct (d ω) (P_ker *ᵥ s (z ω))) ^ 2 ∂P
        ≤ ∫ ω, (β₁ ^ 2 * δ_ker) * dotProduct (d ω) (P_ker *ᵥ d ω) ∂P :=
          integral_mono hi₇ ((integrable_quadForm hd_lp P_ker).const_mul _) hpt
      _ = β₁ ^ 2 * δ_ker * (P_ker * X).trace := by rw [integral_const_mul, htr]
  simp_rw [herr]; have h := hbd7 (β₁ ^ 2 * δ_ker * (P_ker * X).trace) hb₇; linarith only [h]

/-- Tight 5-term MSE bound for the fixed-group-size Difference-in-Means estimator
(Theorem 13, Corollary 14, Appendix I and Appendix J.4). -/
theorem mse_bound_general_DiM_tight {P : Measure Ω} {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) {n₁ n₀ : ℝ} (hn₁ : 0 < n₁) (hn₀ : 0 < n₀)
    (hn_sum : n₁ + n₀ = (Fintype.card ι : ℝ))
    {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    (a b : ℝ) {η γ κ : ℝ} {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    (hz_sum : ∀ ω, ∑ i, z ω i = n₁)
    (hx_lp : ∀ i, MemLp (fun ω ↦ binaryToRademacher (z ω) i) 2 P)
    {hα hφ : ι → ℝ} (hhα : IsHomophilous L η hα) (hhφ : IsHomophilous L η hφ)
    (hhα0 : dotProduct hα (onesVec ι) = 0) (hhφ0 : dotProduct hφ (onesVec ι) = 0)
    {εα εφ : Ω → ι → ℝ} (hεα_lp : ∀ i, MemLp (fun ω ↦ εα ω i) 2 P)
    (hεφ_lp : ∀ i, MemLp (fun ω ↦ εφ ω i) 2 P) (hεα_ind : IndepFun z εα P)
    (hεφ_ind : IndepFun z εφ P) (hεα_bd : matrixSchattenNorm qStar (secondMomentMatrix P εα) ≤ κ)
    (hεφ_bd : matrixSchattenNorm qStar (secondMomentMatrix P εφ) ≤ κ) {s : (ι → ℝ) → ι → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (onesVec ι) = 0) (hs_int : IsInterferent L γ s)
    (hs_lp : ∀ i, MemLp (fun ω ↦ s (z ω) i) 2 P) :
    let α := fun ω ↦ a • onesVec ι + hα + εα ω
    let φ := fun ω ↦ b • onesVec ι + hφ + εφ ω
    let β₁ := (Fintype.card ι : ℝ) / (2 * n₁ * n₀)
    let β₂ := 1 / (2 * n₁)
    let X := secondMomentMatrix P (fun ω ↦ binaryToRademacher (z ω))
    ∫ ω, (diffInMeansEst n₁ n₀ (z ω) (potentialOutcome (α ω) (φ ω) s (z ω)) -
        gate (α ω) (φ ω) s) ^ 2 ∂P ≤
      5 * ((((γ * β₁ ^ 2) • L + (η * (β₁ ^ 2 + β₂ ^ 2)) • L.covariancePseudoInverse) * X).trace +
        κ * (β₁ ^ 2 + β₂ ^ 2) * matrixSchattenNorm q X) := by
  intro α φ β₁ β₂ X
  set x : Ω → ι → ℝ := fun ω ↦ binaryToRademacher (z ω)
  have hn_pos : (0 : ℝ) < Fintype.card ι := by linarith
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
  set μ : ι → ℝ := fun _ ↦ (n₁ - n₀) / (Fintype.card ι : ℝ)
  set P_orth : Matrix ι ι ℝ := 1 - (1 / (Fintype.card ι : ℝ)) • onesMatrix ι
  set d : Ω → ι → ℝ := fun ω ↦ P_orth *ᵥ x ω
  have hP_symm : P_orthᵀ = P_orth := by ext i j; simp [P_orth, Matrix.one_apply, eq_comm]
  have hx_sum : ∀ ω, ∑ j, x ω j = n₁ - n₀ := fun ω ↦ by
    have h1 : ∀ j, x ω j = 2 * z ω j - 1 := fun _ ↦ rfl
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      mul_one, hz_sum ω, Finset.card_univ]; linarith
  have hd_eq : ∀ ω, d ω = x ω - μ := fun ω ↦ by
    ext i
    simp only [d, P_orth, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, onesMatrix_apply, one_mul, μ,
      hx_sum ω]; ring
  have hd_one : ∀ ω, dotProduct (d ω) (onesVec ι) = 0 := fun ω ↦ by
    rw [hd_eq ω]
    simp only [dotProduct, onesVec_apply, mul_one, Pi.sub_apply, Finset.sum_sub_distrib,
      hx_sum ω, μ, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    field_simp [hn_ne]; ring
  have hd_lp := memLp_mulVec_coord P_orth hx_lp
  obtain ⟨hstilde_mean0, hstilde_int, _, hstilde_lp⟩ :=
    interference_mean_decomp_props hL hn_ne hz hs_int hs_lp
  set sbar : Ω → ι → ℝ :=
    fun ω ↦ (dotProduct (s (z ω)) ((1 / (Fintype.card ι : ℝ)) • onesVec ι)) • onesVec ι
  set stilde : Ω → ι → ℝ := fun ω ↦ s (z ω) - sbar ω
  have hdot_x_eq : ∀ (ω : Ω) {v : ι → ℝ}, dotProduct v (onesVec ι) = 0 →
      dotProduct (d ω) v = dotProduct (x ω) v := fun ω {v} hv ↦ by
    rw [hd_eq ω, sub_dotProduct]
    have hμc : μ = ((n₁ - n₀) / (Fintype.card ι : ℝ)) • onesVec ι := by ext; simp [μ]
    rw [hμc, smul_dotProduct, dotProduct_comm (onesVec ι) v, hv, smul_zero, sub_zero]
  have herr : ∀ ω, diffInMeansEst n₁ n₀ (z ω) (potentialOutcome (α ω) (φ ω) s (z ω)) -
        gate (α ω) (φ ω) s =
      β₁ * dotProduct (x ω) hα + β₁ * dotProduct (x ω) (stilde ω) +
        β₁ * dotProduct (d ω) (εα ω) + β₂ * dotProduct (x ω) hφ +
        β₂ * dotProduct (d ω) (εφ ω) := fun ω ↦ by
    rw [gate_eq_mean_phi (α ω) (φ ω) s hs0 hs1,
      diffInMeans_error_eq hn₁.ne' hn₀.ne' hn_sum hn_ne (α ω) (φ ω) s (hz ω)]
    have hs_split : s (z ω) = sbar ω + stilde ω := by simp [stilde]
    simp only [α, φ, x, β₁, β₂]; rw [← hd_eq ω, hs_split]
    simp only [add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (onesVec ι), dotProduct_comm (sbar ω), dotProduct_comm hα,
      dotProduct_comm (stilde ω), dotProduct_comm (εα ω), dotProduct_comm hφ,
      dotProduct_comm (εφ ω)]
    have hsbar_dot : dotProduct (d ω) (sbar ω) = 0 := by
      simp only [sbar, dotProduct_smul, smul_eq_mul, hd_one ω, mul_zero]
    rw [hd_one ω, hsbar_dot, hdot_x_eq ω hhα0, hdot_x_eq ω (hstilde_mean0 ω), hdot_x_eq ω hhφ0]
    ring
  have hind_d : ∀ {ε : Ω → ι → ℝ}, IndepFun z ε P → IndepFun d ε P := fun hze ↦ by
    rw [show d = fun ω ↦ binaryToRademacher (z ω) - μ from funext hd_eq]
    exact indepFun_binaryToRademacher_sub hze μ
  have hfacα := indepFun_mul_secondMoment_factor (hind_d hεα_ind) hd_lp hεα_lp
  have hfacφ := indepFun_mul_secondMoment_factor (hind_d hεφ_ind) hd_lp hεφ_lp
  have hx_bdd : ∀ ω i, |x ω i| ≤ 1 := fun ω i ↦ by
    rcases isRademacherVec_binaryToRademacher (hz ω) i with h | h <;> simp [x, h]
  have hi₂_raw := integrable_dotProduct_sq_of_bdd_memLp zero_le_one
    (fun i ↦ (hx_lp i).aestronglyMeasurable) hx_bdd hstilde_lp
  have hκ_nn : 0 ≤ κ := (matrixSchattenNorm_nonneg qStar _).trans hεα_bd
  have hnorm_d : matrixSchattenNorm q (secondMomentMatrix P d) ≤ matrixSchattenNorm q X := by
    rw [secondMomentMatrix_mulVec_symm hP_symm hx_lp]
    exact matrixSchattenNorm_centeringProj_mul_le q hn_pos X
  have hb₁ := integral_const_mul_sq_le β₁ (homophily_bd hL hhα hhα0 hx_lp)
  have hb₂ := integral_const_mul_sq_le β₁
    (interference_bd_connected hL hx_lp hstilde_int hstilde_mean0 hi₂_raw)
  have hb₃ := integral_const_mul_sq_le β₁
    ((robustness_bd hd_lp hεα_lp hfacα.1 hconj hεα_bd).trans
      (mul_le_mul_of_nonneg_left hnorm_d hκ_nn))
  have hb₄ := integral_const_mul_sq_le β₂ (homophily_bd hL hhφ hhφ0 hx_lp)
  have hb₅ := integral_const_mul_sq_le β₂
    ((robustness_bd hd_lp hεφ_lp hfacφ.1 hconj hεφ_bd).trans
      (mul_le_mul_of_nonneg_left hnorm_d hκ_nn))
  have hx_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ x ω i) P :=
    fun i ↦ (hx_lp i).aestronglyMeasurable
  have hd_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ d ω i) P :=
    fun i ↦ (hd_lp i).aestronglyMeasurable
  simp_rw [herr]
  have hmain := integral_sq_add5_le
    (fun ω ↦ β₁ * dotProduct (x ω) hα) (fun ω ↦ β₁ * dotProduct (x ω) (stilde ω))
    (fun ω ↦ β₁ * dotProduct (d ω) (εα ω)) (fun ω ↦ β₂ * dotProduct (x ω) hφ)
    (fun ω ↦ β₂ * dotProduct (d ω) (εφ ω))
    (aestronglyMeasurable_const_mul_dotProduct_const hx_meas β₁ hα)
    (aestronglyMeasurable_const_mul_dotProduct hx_meas
      (fun i ↦ (hstilde_lp i).aestronglyMeasurable) β₁)
    (aestronglyMeasurable_const_mul_dotProduct hd_meas (fun i ↦ (hεα_lp i).aestronglyMeasurable) β₁)
    (aestronglyMeasurable_const_mul_dotProduct_const hx_meas β₂ hφ)
    (aestronglyMeasurable_const_mul_dotProduct hd_meas (fun i ↦ (hεφ_lp i).aestronglyMeasurable) β₂)
    (integrable_const_mul_sq β₁ (integrable_dotProduct_sq_const hx_lp hα))
    (integrable_const_mul_sq β₁ hi₂_raw) (integrable_const_mul_sq β₁ hfacα.2)
    (integrable_const_mul_sq β₂ (integrable_dotProduct_sq_const hx_lp hφ))
    (integrable_const_mul_sq β₂ hfacφ.2)
  rw [trace_add_smul_mul]; linarith only [hmain, hb₁, hb₂, hb₃, hb₄, hb₅]

/-- Theorem 13 (Appendix I and Appendix J.4): worst-case
MSE bound for the fixed-group-size Difference-in-Means estimator with factor `7`. -/
theorem mse_bound_general_DiM {P : Measure Ω} {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) {n₁ n₀ : ℝ} (hn₁ : 0 < n₁) (hn₀ : 0 < n₀)
    (hn_sum : n₁ + n₀ = (Fintype.card ι : ℝ))
    {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    (a b : ℝ) {η γ κ : ℝ} {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    (hz_sum : ∀ ω, ∑ i, z ω i = n₁)
    (hx_lp : ∀ i, MemLp (fun ω ↦ binaryToRademacher (z ω) i) 2 P)
    {hα hφ : ι → ℝ} (hhα : IsHomophilous L η hα) (hhφ : IsHomophilous L η hφ)
    (hhα0 : dotProduct hα (onesVec ι) = 0) (hhφ0 : dotProduct hφ (onesVec ι) = 0)
    {εα εφ : Ω → ι → ℝ} (hεα_lp : ∀ i, MemLp (fun ω ↦ εα ω i) 2 P)
    (hεφ_lp : ∀ i, MemLp (fun ω ↦ εφ ω i) 2 P) (hεα_ind : IndepFun z εα P)
    (hεφ_ind : IndepFun z εφ P) (hεα_bd : matrixSchattenNorm qStar (secondMomentMatrix P εα) ≤ κ)
    (hεφ_bd : matrixSchattenNorm qStar (secondMomentMatrix P εφ) ≤ κ) {s : (ι → ℝ) → ι → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (onesVec ι) = 0) (hs_int : IsInterferent L γ s)
    (hs_lp : ∀ i, MemLp (fun ω ↦ s (z ω) i) 2 P) :
    let α := fun ω ↦ a • onesVec ι + hα + εα ω
    let φ := fun ω ↦ b • onesVec ι + hφ + εφ ω
    let β₁ := (Fintype.card ι : ℝ) / (2 * n₁ * n₀)
    let β₂ := 1 / (2 * n₁)
    let X := secondMomentMatrix P (fun ω ↦ binaryToRademacher (z ω))
    ∫ ω, (diffInMeansEst n₁ n₀ (z ω) (potentialOutcome (α ω) (φ ω) s (z ω)) -
        gate (α ω) (φ ω) s) ^ 2 ∂P ≤
      7 * ((((γ * β₁ ^ 2) • L + (η * (β₁ ^ 2 + β₂ ^ 2)) • L.covariancePseudoInverse) * X).trace +
        κ * (β₁ ^ 2 + β₂ ^ 2) * matrixSchattenNorm q X) := by
  intro α φ β₁ β₂ X
  have htight := mse_bound_general_DiM_tight hL hn₁ hn₀ hn_sum hconj a b hz hz_sum hx_lp
    hhα hhφ hhα0 hhφ0 hεα_lp hεφ_lp hεα_ind hεφ_ind hεα_bd hεφ_bd hs0 hs1 hs_int hs_lp
  dsimp only at htight
  have hX_psd : X.PosSemidef := posSemidef_secondMomentMatrix hx_lp
  have hη_nn : 0 ≤ η :=
    (by simpa [star_trivial] using hL.1.dotProduct_mulVec_nonneg hα :
      0 ≤ dotProduct hα (L *ᵥ hα)).trans hhα
  have hγ_nn : 0 ≤ γ := by
    have h0 := hs_int 0 (fun _ ↦ Or.inl rfl)
    rwa [hs0, Matrix.mulVec_zero, dotProduct_zero] at h0
  have hκ_nn : 0 ≤ κ := (matrixSchattenNorm_nonneg qStar _).trans hεα_bd
  have htr_nn : 0 ≤ (((γ * β₁ ^ 2) • L +
      (η * (β₁ ^ 2 + β₂ ^ 2)) • L.covariancePseudoInverse) * X).trace := by
    have h0X : (0 : Matrix ι ι ℝ) ≤ X := Matrix.le_iff.mpr (by simpa using hX_psd)
    have h1 := trace_mul_le_trace_mul_of_le hL.1 h0X
    have h2 := trace_mul_le_trace_mul_of_le (Matrix.posSemidef_covariancePseudoInverse L) h0X
    rw [Matrix.mul_zero, Matrix.trace_zero] at h1 h2; rw [trace_add_smul_mul]; positivity
  have hnorm_nn : 0 ≤ κ * (β₁ ^ 2 + β₂ ^ 2) * matrixSchattenNorm q X :=
    mul_nonneg (mul_nonneg hκ_nn (by positivity)) (matrixSchattenNorm_nonneg q X)
  linarith only [htight, htr_nn, hnorm_nn]

/-- Corollary 14 (Appendix I): symmetric
(`n₁ = n₀ = n / 2`) worst-case MSE bound for the fixed-group-size Difference-in-Means estimator
with exact factor `5 / n²`. -/
theorem mse_bound_dim_symmetric [Nonempty ι] {P : Measure Ω} {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L)
    {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    (a b : ℝ) {η γ κ : ℝ} {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    (hz_sum : ∀ ω, ∑ i, z ω i = (Fintype.card ι : ℝ) / 2)
    (hx_lp : ∀ i, MemLp (fun ω ↦ binaryToRademacher (z ω) i) 2 P)
    {hα hφ : ι → ℝ} (hhα : IsHomophilous L η hα) (hhφ : IsHomophilous L η hφ)
    (hhα0 : dotProduct hα (onesVec ι) = 0) (hhφ0 : dotProduct hφ (onesVec ι) = 0)
    {εα εφ : Ω → ι → ℝ} (hεα_lp : ∀ i, MemLp (fun ω ↦ εα ω i) 2 P)
    (hεφ_lp : ∀ i, MemLp (fun ω ↦ εφ ω i) 2 P) (hεα_ind : IndepFun z εα P)
    (hεφ_ind : IndepFun z εφ P) (hεα_bd : matrixSchattenNorm qStar (secondMomentMatrix P εα) ≤ κ)
    (hεφ_bd : matrixSchattenNorm qStar (secondMomentMatrix P εφ) ≤ κ) {s : (ι → ℝ) → ι → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (onesVec ι) = 0) (hs_int : IsInterferent L γ s)
    (hs_lp : ∀ i, MemLp (fun ω ↦ s (z ω) i) 2 P) :
    let α := fun ω ↦ a • onesVec ι + hα + εα ω
    let φ := fun ω ↦ b • onesVec ι + hφ + εφ ω
    let n : ℝ := (Fintype.card ι : ℝ)
    let X := secondMomentMatrix P (fun ω ↦ binaryToRademacher (z ω))
    ∫ ω, (diffInMeansEst (n / 2) (n / 2) (z ω) (potentialOutcome (α ω) (φ ω) s (z ω)) -
        gate (α ω) (φ ω) s) ^ 2 ∂P ≤
      (5 / n ^ 2) * ((((4 * γ) • L + (5 * η) • L.covariancePseudoInverse) * X).trace +
        (5 * κ) * matrixSchattenNorm q X) := by
  intro α φ n X
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hhalf : 0 < n / 2 := half_pos hn_pos
  have htight := mse_bound_general_DiM_tight hL hhalf hhalf (add_halves n) hconj a b hz hz_sum
    hx_lp hhα hhφ hhα0 hhφ0 hεα_lp hεφ_lp hεα_ind hεφ_ind hεα_bd hεφ_bd hs0 hs1 hs_int hs_lp
  dsimp only at htight; rw [trace_add_smul_mul] at htight; rw [trace_add_smul_mul]
  refine htight.trans_eq ?_; field_simp [hn_pos.ne']; ring

end Generalizations

end Papers.arxiv_2601_17145
