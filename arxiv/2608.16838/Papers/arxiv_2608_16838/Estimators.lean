module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Aznag, Robin Bowers, Rachel
   Cummings, Jason Hartline, Matthew vonAllmen, Bo Waggoner, "Sample Complexity of Peer
   Prediction", arXiv:2608.16838 (v1), https://arxiv.org/abs/2608.16838. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16838.Defs
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Sample Estimators, Determinant Mutual Information, and Kong's Estimator

Section 2.2–2.3 fixed-sample expectation operator, unbiased estimators, Determinant Mutual
Information (DMI), Kong's split-sample DMI estimator, and sample-order-invariance for Aznag,
Bowers, Cummings, Hartline, vonAllmen, and Waggoner, "Sample Complexity of Peer Prediction"
(`arXiv:2608.16838v1`).

## Main declarations

* `sampleExpectation`, `sampleExpectation_eq_integral_pi`, `IsUnbiasedEstimator`:
  expected value over `k` i.i.d. draws from `F` (bridged to `Measure.pi`) and unbiased estimators.
* `dmi`, `dmiNormalized`, `isMutualInformation_dmi`, `not_isMutualInformation_dmi_one`,
  `isMutualInformation_dmiNormalized`, `isUnitNormalized_dmiNormalized`: Determinant Mutual
  Information $\det(F)^2$ (`2 ≤ n`, with `n = 1` counterexample), unit-normalized binary DMI
  $16\det(F)^2$, and verification of the mutual information axioms and unit normalization.
* `seqTally`, `kongEstimator`, `kongEstimatorBinary`, `isUnbiasedEstimator_kongEstimator`,
  `isUnbiasedEstimator_kongEstimatorBinary`: Kong's split-sample DMI estimator and unbiasedness
  for all `n ≤ r`.
* `IsSampleOrderInvariant`, `not_isSampleOrderInvariant_kongEstimatorBinary`:
  sample-order-invariance and proof
  that Kong's binary estimator is not sample-order-invariant for `2 ≤ r`.

## Source correspondence

* `arxiv-main.tex`: Section 2.2,
  Section 2.3 (sample-order-invariance).

## Formalization Notes

In `Definition 6` (`arxiv-main.tex:275-282`), $\det(F)^2$ satisfies vanishing on independent play
only for $n \ge 2$ (for $n = 1$, $\det([[1]]) = 1$), so `isMutualInformation_dmi` carries `2 ≤ n`.
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators ENNReal Matrix NNReal
open Convexity MeasureTheory ProbabilityTheory

public section

/-! ### Fixed-Sample Expectations and Unbiased Estimators -/

section FixedSample

variable {k n m : ℕ}

/-- Expectation of a `k`-sample function `g` under `k` i.i.d. draws from `F`. -/
def sampleExpectation (k : ℕ) (F : PMF (Fin n × Fin m))
    (g : (Fin k → Fin n × Fin m) → ℝ) : ℝ :=
  ∑ seq : Fin k → Fin n × Fin m, (∏ r : Fin k, jointMatrix F (seq r).1 (seq r).2) * g seq

lemma sampleExpectation_def (k : ℕ) (F : PMF (Fin n × Fin m))
    (g : (Fin k → Fin n × Fin m) → ℝ) :
    sampleExpectation k F g =
      ∑ seq : Fin k → Fin n × Fin m, (∏ r : Fin k, jointMatrix F (seq r).1 (seq r).2) * g seq :=
  (rfl)

lemma sampleExpectation_add (k : ℕ) (F : PMF (Fin n × Fin m))
    (g₁ g₂ : (Fin k → Fin n × Fin m) → ℝ) :
    sampleExpectation k F (fun s ↦ g₁ s + g₂ s) =
      sampleExpectation k F g₁ + sampleExpectation k F g₂ := by
  simp only [sampleExpectation_def, mul_add, Finset.sum_add_distrib]

lemma sampleExpectation_sub (k : ℕ) (F : PMF (Fin n × Fin m))
    (g₁ g₂ : (Fin k → Fin n × Fin m) → ℝ) :
    sampleExpectation k F (fun s ↦ g₁ s - g₂ s) =
      sampleExpectation k F g₁ - sampleExpectation k F g₂ := by
  simp only [sampleExpectation_def, mul_sub, Finset.sum_sub_distrib]

lemma sampleExpectation_smul (k : ℕ) (F : PMF (Fin n × Fin m)) (c : ℝ)
    (g : (Fin k → Fin n × Fin m) → ℝ) :
    sampleExpectation k F (fun s ↦ c * g s) = c * sampleExpectation k F g := by
  simp only [sampleExpectation_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun seq _ ↦ ?_
  ring

lemma sampleExpectation_const (k : ℕ) (F : PMF (Fin n × Fin m)) (c : ℝ) :
    sampleExpectation k F (fun _ ↦ c) = c := by
  simp only [sampleExpectation_def, ← Finset.sum_mul]
  have hsum :
      (∑ seq : Fin k → Fin n × Fin m, ∏ r : Fin k, jointMatrix F (seq r).1 (seq r).2) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (p : Fin n × Fin m) ↦ jointMatrix F p.1 p.2)]
    have h1 : (∑ p : Fin n × Fin m, jointMatrix F p.1 p.2) = 1 := by
      rw [Fintype.sum_prod_type]
      exact sum_jointMatrix F
    simp only [h1, Finset.prod_const_one]
  rw [hsum, one_mul]

lemma sampleExpectation_mono (k : ℕ) (F : PMF (Fin n × Fin m))
    {g₁ g₂ : (Fin k → Fin n × Fin m) → ℝ} (h : ∀ seq, g₁ seq ≤ g₂ seq) :
    sampleExpectation k F g₁ ≤ sampleExpectation k F g₂ := by
  refine Finset.sum_le_sum fun seq _ ↦ ?_
  refine mul_le_mul_of_nonneg_left (h seq) ?_
  exact Finset.prod_nonneg fun r _ ↦ jointMatrix_nonneg F (seq r).1 (seq r).2

lemma sampleExpectation_nonneg (k : ℕ) (F : PMF (Fin n × Fin m))
    {g : (Fin k → Fin n × Fin m) → ℝ} (h : ∀ seq, 0 ≤ g seq) :
    0 ≤ sampleExpectation k F g := by
  simpa [sampleExpectation_const] using sampleExpectation_mono k F (g₁ := fun _ ↦ 0) h

/-- `sampleExpectation` agrees with the Bochner integral against the i.i.d. product measure
`Measure.pi (fun _ : Fin k ↦ F.toMeasure)`. -/
theorem sampleExpectation_eq_integral_pi (k : ℕ) (F : PMF (Fin n × Fin m))
    (g : (Fin k → Fin n × Fin m) → ℝ) :
    sampleExpectation k F g =
      ∫ seq : Fin k → Fin n × Fin m, g seq ∂Measure.pi (fun _ : Fin k ↦ F.toMeasure) := by
  classical
  let μ : Measure (Fin k → Fin n × Fin m) := Measure.pi (fun _ : Fin k ↦ F.toMeasure)
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  rw [sampleExpectation_def]
  refine Finset.sum_congr rfl fun seq _ ↦ ?_
  have hmeas : μ {seq} = ∏ r : Fin k, F (seq r) := by
    dsimp [μ]
    rw [Measure.pi_singleton]
    simp
  have hreal : μ.real {seq} = ∏ r : Fin k, jointMatrix F (seq r).1 (seq r).2 := by
    rw [Measure.real_def, hmeas, ENNReal.toReal_prod]
    simp only [jointMatrix_apply]
  rw [hreal]

/-- A function `g : (Fin k → Fin n × Fin m) → ℝ` is a `k`-sample unbiased estimator of `G` if
its i.i.d. expectation equals `G F` for every `F`. -/
def IsUnbiasedEstimator {k n m : ℕ} (g : (Fin k → Fin n × Fin m) → ℝ)
    (G : PMF (Fin n × Fin m) → ℝ) : Prop :=
  ∀ F : PMF (Fin n × Fin m), G F = sampleExpectation k F g

lemma isUnbiasedEstimator_def {k n m : ℕ} (g : (Fin k → Fin n × Fin m) → ℝ)
    (G : PMF (Fin n × Fin m) → ℝ) :
    IsUnbiasedEstimator g G = (∀ F : PMF (Fin n × Fin m), G F = sampleExpectation k F g) :=
  (rfl)

lemma isUnbiasedEstimator_iff {k n m : ℕ} (g : (Fin k → Fin n × Fin m) → ℝ)
    (G : PMF (Fin n × Fin m) → ℝ) :
    IsUnbiasedEstimator g G ↔ ∀ F : PMF (Fin n × Fin m), G F = sampleExpectation k F g :=
  Iff.rfl

end FixedSample

/-! ### Determinant Mutual Information (DMI) -/

section DMI

/-- Determinant Mutual Information: $\det(F)^2$. -/
def dmi {n : ℕ} (F : PMF (Fin n × Fin n)) : ℝ :=
  (Matrix.det (jointMatrix F)) ^ 2

/-- Unit-normalized binary DMI: $16\det(F)^2$ on $2 \times 2$. -/
def dmiNormalized (F : PMF (Fin 2 × Fin 2)) : ℝ :=
  16 * dmi F

lemma dmi_def {n : ℕ} (F : PMF (Fin n × Fin n)) :
    dmi F = (Matrix.det (jointMatrix F)) ^ 2 :=
  (rfl)

lemma dmiNormalized_def (F : PMF (Fin 2 × Fin 2)) :
    dmiNormalized F = 16 * dmi F :=
  (rfl)

lemma dmi_nonneg {n : ℕ} (F : PMF (Fin n × Fin n)) : 0 ≤ dmi F :=
  sq_nonneg _

lemma dmiNormalized_nonneg (F : PMF (Fin 2 × Fin 2)) : 0 ≤ dmiNormalized F :=
  mul_nonneg (by norm_num) (dmi_nonneg F)

lemma dmi_transposePMF {n : ℕ} (F : PMF (Fin n × Fin n)) :
    dmi (transposePMF F) = dmi F := by
  simp [dmi_def, Matrix.det_transpose]

lemma dmiNormalized_transposePMF (F : PMF (Fin 2 × Fin 2)) :
    dmiNormalized (transposePMF F) = dmiNormalized F := by
  simp [dmiNormalized_def, dmi_transposePMF]

private lemma abs_det_le_one_of_colStochastic {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsColStochasticRect S) : |Matrix.det S| ≤ 1 := by
  rw [isColStochasticRect_iff] at hS
  rw [Matrix.det_apply']
  have h1 : |∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, S (σ i) i| ≤
      ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, S (σ i) i| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, S (σ i) i|) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, S (σ i) i := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [abs_mul, hsign, one_mul, abs_of_nonneg]
    exact Finset.prod_nonneg fun i _ ↦ hS.1 (σ i) i
  let toFun : Equiv.Perm (Fin n) → (Fin n → Fin n) := fun σ ↦ (σ : Fin n → Fin n)
  have himg : (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, S (σ i) i) =
      ∑ f ∈ Finset.univ.image toFun, ∏ i : Fin n, S (f i) i := by
    symm
    exact Finset.sum_image (f := fun f : Fin n → Fin n ↦ ∏ i : Fin n, S (f i) i)
      (fun σ₁ _ σ₂ _ h ↦ Equiv.coe_fn_injective h)
  have h3 : (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, S (σ i) i) ≤
      ∑ f : Fin n → Fin n, ∏ i : Fin n, S (f i) i := by
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun f _ _ ↦ Finset.prod_nonneg fun i _ ↦ hS.1 (f i) i)
  have h4 : (∑ f : Fin n → Fin n, ∏ i : Fin n, S (f i) i) = 1 := by
    rw [← Fintype.prod_sum (fun i j ↦ S j i)]
    simp [hS.2]
  simpa [zsmul_eq_mul] using h1.trans (h2.le.trans (h3.trans_eq h4))

private lemma det_eq_zero_of_independentPlay {n : ℕ} (hn : 2 ≤ n) {F : PMF (Fin n × Fin n)}
    (hF : IsIndependentPlay F) : Matrix.det (jointMatrix F) = 0 := by
  rcases (isIndependentPlay_iff_jointMatrix F).mp hF with ⟨v, w, h⟩
  rw [h]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases hv : (v i₀).toReal = 0
  · refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_
    simp [Matrix.vecMulVec_apply, hv]
  · have hcol :
        Matrix.det (Matrix.vecMulVec (fun i ↦ (v i).toReal) (fun j ↦ (w j).toReal)) =
          Matrix.det (Matrix.updateRow
            (Matrix.vecMulVec (fun i ↦ (v i).toReal) (fun j ↦ (w j).toReal)) i₁
            (Matrix.vecMulVec (fun i ↦ (v i).toReal) (fun j ↦ (w j).toReal) i₁ +
              (-(v i₁).toReal / (v i₀).toReal) •
                Matrix.vecMulVec (fun i ↦ (v i).toReal) (fun j ↦ (w j).toReal) i₀)) := by
      symm
      exact Matrix.det_updateRow_add_smul_self
        (Matrix.vecMulVec (fun i ↦ (v i).toReal) (fun j ↦ (w j).toReal)) hne _
    rw [hcol]
    refine Matrix.det_eq_zero_of_row_eq_zero i₁ fun j ↦ ?_
    simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
    field_simp [hv]
    ring

/-- For `2 ≤ n`, `dmi` satisfies the mutual information axioms.
-/
theorem isMutualInformation_dmi {n : ℕ} (hn : 2 ≤ n) :
    IsMutualInformation (dmi (n := n)) := by
  have hrow : IsRowMutualInformation (dmi (n := n)) := by
    rw [isRowMutualInformation_iff]
    refine ⟨fun F S hS ↦ ?_, fun F hF ↦ ?_⟩
    · simp only [dmi_def, jointMatrix_rowGarble, Matrix.det_mul, mul_pow]
      have hsq : (Matrix.det S) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (Matrix.det S), abs_det_le_one_of_colStochastic hS]
      exact mul_le_of_le_one_left (sq_nonneg _) hsq
    · simp [dmi_def, det_eq_zero_of_independentPlay hn hF]
  rw [isMutualInformation_iff]
  rw [isRowMutualInformation_iff] at hrow
  refine ⟨hrow.1, fun F T hT ↦ ?_, hrow.2⟩
  have h1 := hrow.1 (transposePMF F) Tᵀ ((transpose_isColStochasticRect_iff T).mpr hT)
  rw [← transposePMF_colGarble, dmi_transposePMF, dmi_transposePMF] at h1
  exact h1

/-- For `n = 1`, `dmi` equals `1` on the unique `1 × 1` independent-play distribution and thus
does not satisfy `IsMutualInformation`. -/
theorem not_isMutualInformation_dmi_one : ¬ IsMutualInformation (dmi (n := 1)) := by
  intro hMI
  let F : PMF (Fin 1 × Fin 1) := PMF.pure (0, 0)
  have hInd : IsIndependentPlay F := by
    rw [isIndependentPlay_iff]
    refine ⟨PMF.pure 0, PMF.pure 0, fun i j ↦ ?_⟩
    fin_cases i; fin_cases j
    simp [F]
  have hzero := (isMutualInformation_iff _).mp hMI |>.2.2 F hInd
  have hone : dmi F = 1 := by
    rw [dmi_def, Matrix.det_fin_one]
    simp [jointMatrix_apply, F]
  linarith

/-- Binary normalized DMI $16\det(F)^2$ is a mutual information. -/
theorem isMutualInformation_dmiNormalized :
    IsMutualInformation dmiNormalized :=
  (isMutualInformation_dmi (n := 2) (by decide)).smul_nonneg (by norm_num)

lemma dmiNormalized_le_one (F : PMF (Fin 2 × Fin 2)) : dmiNormalized F ≤ 1 := by
  rw [dmiNormalized_def, dmi_def, Matrix.det_fin_two]
  set a := jointMatrix F 0 0
  set b := jointMatrix F 0 1
  set c := jointMatrix F 1 0
  set d := jointMatrix F 1 1
  have ha : 0 ≤ a := jointMatrix_nonneg F 0 0
  have hb : 0 ≤ b := jointMatrix_nonneg F 0 1
  have hc : 0 ≤ c := jointMatrix_nonneg F 1 0
  have hd : 0 ≤ d := jointMatrix_nonneg F 1 1
  have hsum : a + b + c + d = 1 := by
    have hs := sum_jointMatrix F
    simpa [Fin.sum_univ_two, a, b, c, d, add_assoc] using hs
  have had : 4 * (a * d) ≤ (a + d) ^ 2 := by nlinarith [sq_nonneg (a - d)]
  have hbc : 4 * (b * c) ≤ (b + c) ^ 2 := by nlinarith [sq_nonneg (b - c)]
  have htot : (a + d) ^ 2 + (b + c) ^ 2 ≤ (a + b + c + d) ^ 2 := by
    nlinarith [mul_nonneg (add_nonneg ha hd) (add_nonneg hb hc)]
  have habs : |4 * (a * d - b * c)| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hsq : (4 * (a * d - b * c)) ^ 2 ≤ 1 := by nlinarith [abs_le.mp habs]
  linarith

/-- Binary normalized DMI $16\det(F)^2$ is unit-normalized. -/
theorem isUnitNormalized_dmiNormalized : IsUnitNormalized dmiNormalized := by
  rw [isUnitNormalized_iff]
  refine ⟨dmiNormalized_le_one, ?_⟩
  let Dmat : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 2]
  have hDmat : IsJointMatrix Dmat := by
    rw [isJointMatrix_iff]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [Dmat]
    · simp [Fin.sum_univ_two, Dmat]
      norm_num
  refine ⟨ofJointMatrix Dmat hDmat, ?_, ?_⟩
  · rw [isDiagonalDist_iff_jointMatrix]
    intro i j hij
    rw [jointMatrix_ofJointMatrix]
    fin_cases i <;> fin_cases j <;> simp_all [Dmat]
  · rw [dmiNormalized_def, dmi_def, jointMatrix_ofJointMatrix, Matrix.det_fin_two]
    simp [Dmat]
    norm_num

end DMI

/-! ### Kong's Split-Sample DMI Estimator -/

section KongEstimator

/-- Tally matrix counting occurrences of each `(i, j)` pair in a sample sequence. -/
def seqTally {k n m : ℕ} (seq : Fin k → Fin n × Fin m) : Matrix (Fin n) (Fin m) ℕ :=
  fun i j ↦ (Finset.univ.filter fun r : Fin k ↦ seq r = (i, j)).card

lemma seqTally_apply {k n m : ℕ} (seq : Fin k → Fin n × Fin m) (i : Fin n) (j : Fin m) :
    seqTally seq i j = (Finset.univ.filter fun r : Fin k ↦ seq r = (i, j)).card :=
  (rfl)

/-- Kong's split-sample `2r`-sample DMI estimator: splits `2r`
samples into two equal groups of size `r`, computes the determinant of each group's tally matrix,
and scales by `(r.descFactorial n)⁻²` so it unbiasedly estimates $\det(F)^2$ when `n ≤ r`. -/
def kongEstimator (n r : ℕ) (seq : Fin (2 * r) → Fin n × Fin n) : ℝ :=
  let seq₁ : Fin r → Fin n × Fin n := fun t ↦ seq ⟨t.1, by omega⟩
  let seq₂ : Fin r → Fin n × Fin n := fun t ↦ seq ⟨r + t.1, by omega⟩
  let d₁ : ℝ := Matrix.det ((seqTally seq₁).map (Nat.cast : ℕ → ℝ))
  let d₂ : ℝ := Matrix.det ((seqTally seq₂).map (Nat.cast : ℕ → ℝ))
  ((Nat.descFactorial r n : ℝ) ^ 2)⁻¹ * (d₁ * d₂)

/-- Unit-normalized binary (`n = 2`) version of Kong's estimator for $16\det(F)^2$. -/
def kongEstimatorBinary (r : ℕ) (seq : Fin (2 * r) → Fin 2 × Fin 2) : ℝ :=
  16 * kongEstimator 2 r seq

lemma kongEstimatorBinary_def (r : ℕ) (seq : Fin (2 * r) → Fin 2 × Fin 2) :
    kongEstimatorBinary r seq = 16 * kongEstimator 2 r seq :=
  (rfl)

private lemma sampleExpectation_single_perm_prod {r n : ℕ} (F : PMF (Fin n × Fin n))
    (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin r) :
    sampleExpectation r F
      (fun seq ↦ ∏ i : Fin n, if seq (f i) = (i, σ i) then (1 : ℝ) else 0) =
      if Function.Injective f then ∏ i : Fin n, jointMatrix F i (σ i) else 0 := by
  by_cases hf : Function.Injective f
  · simp only [hf, ↓reduceIte, sampleExpectation_def]
    have hpt :
        ∀ seq : Fin r → Fin n × Fin n,
          (∏ t : Fin r, jointMatrix F (seq t).1 (seq t).2) *
              (∏ i : Fin n, if seq (f i) = (i, σ i) then (1 : ℝ) else 0) =
            ∏ t : Fin r,
              if h : ∃ i : Fin n, f i = t then
                if seq t = (h.choose, σ h.choose) then jointMatrix F (seq t).1 (seq t).2 else 0
              else jointMatrix F (seq t).1 (seq t).2 := by
      intro seq
      have hmap :
          (∏ i : Fin n, if seq (f i) = (i, σ i) then (1 : ℝ) else 0) =
            ∏ t ∈ Finset.image f Finset.univ,
              if h : ∃ i : Fin n, f i = t then
                if seq t = (h.choose, σ h.choose) then (1 : ℝ) else 0
              else 1 := by
        rw [Finset.prod_image (fun a _ b _ hab ↦ hf hab)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hex : ∃ i', f i' = f i := ⟨i, rfl⟩
        simp [hex, hf hex.choose_spec]
      rw [hmap]
      have hsplit :
          (∏ t : Fin r, jointMatrix F (seq t).1 (seq t).2) =
            (∏ t ∈ Finset.image f Finset.univ, jointMatrix F (seq t).1 (seq t).2) *
              (∏ t ∈ (Finset.image f Finset.univ)ᶜ, jointMatrix F (seq t).1 (seq t).2) := by
        rw [← Finset.prod_compl_mul_prod (Finset.image f Finset.univ), mul_comm]
      have hrhs :
          (∏ t : Fin r,
            if h : ∃ i : Fin n, f i = t then
              if seq t = (h.choose, σ h.choose) then jointMatrix F (seq t).1 (seq t).2 else 0
            else jointMatrix F (seq t).1 (seq t).2) =
          (∏ t ∈ Finset.image f Finset.univ,
            if h : ∃ i : Fin n, f i = t then
              if seq t = (h.choose, σ h.choose) then jointMatrix F (seq t).1 (seq t).2 else 0
            else 0) *
          (∏ t ∈ (Finset.image f Finset.univ)ᶜ, jointMatrix F (seq t).1 (seq t).2) := by
        rw [← Finset.prod_compl_mul_prod (Finset.image f Finset.univ), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun t ht ↦ ?_
          rw [Finset.mem_image] at ht
          rcases ht with ⟨i, _, rfl⟩
          have hex : ∃ i', f i' = f i := ⟨i, rfl⟩
          simp [hex]
        · refine Finset.prod_congr rfl fun t ht ↦ ?_
          rw [Finset.mem_compl, Finset.mem_image] at ht
          have hno : ¬ ∃ i : Fin n, f i = t := fun ⟨i, hi⟩ ↦ ht ⟨i, Finset.mem_univ _, hi⟩
          simp [hno]
      rw [hsplit, hrhs, mul_assoc, mul_comm
        (∏ t ∈ (Finset.image f Finset.univ)ᶜ, jointMatrix F (seq t).1 (seq t).2), ← mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_image] at ht
      rcases ht with ⟨i, _, rfl⟩
      have hex : ∃ i', f i' = f i := ⟨i, rfl⟩
      simp only [hex]
      split_ifs <;> simp
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun (t : Fin r) (p : Fin n × Fin n) ↦
      if h : ∃ i : Fin n, f i = t then
        if p = (h.choose, σ h.choose) then jointMatrix F p.1 p.2 else 0
      else jointMatrix F p.1 p.2)]
    have hfactor :
        ∀ t : Fin r,
          (∑ p : Fin n × Fin n,
            if h : ∃ i : Fin n, f i = t then
              if p = (h.choose, σ h.choose) then jointMatrix F p.1 p.2 else 0
            else jointMatrix F p.1 p.2) =
          if h : ∃ i : Fin n, f i = t then jointMatrix F h.choose (σ h.choose) else 1 := by
      intro t
      by_cases ht : ∃ i : Fin n, f i = t
      · have hs : (∑ p : Fin n × Fin n,
            if h : ∃ i : Fin n, f i = t then
              if p = (h.choose, σ h.choose) then jointMatrix F p.1 p.2 else 0
            else jointMatrix F p.1 p.2) =
            ∑ p : Fin n × Fin n,
              if p = (ht.choose, σ ht.choose) then jointMatrix F p.1 p.2 else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp [ht]
        rw [hs, Finset.sum_ite_eq']
        simp [ht]
      · have hs : (∑ p : Fin n × Fin n,
            if h : ∃ i : Fin n, f i = t then
              if p = (h.choose, σ h.choose) then jointMatrix F p.1 p.2 else 0
            else jointMatrix F p.1 p.2) =
            ∑ p : Fin n × Fin n, jointMatrix F p.1 p.2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp [ht]
        rw [hs, Fintype.sum_prod_type, sum_jointMatrix F]
        simp [ht]
    simp_rw [hfactor]
    have hsplit :
        (∏ t : Fin r, if h : ∃ i : Fin n, f i = t then jointMatrix F h.choose (σ h.choose) else 1) =
          ∏ t ∈ Finset.image f Finset.univ,
            if h : ∃ i : Fin n, f i = t then jointMatrix F h.choose (σ h.choose) else 1 := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun t _ ht ↦ ?_
      rw [Finset.mem_image] at ht
      have hno : ¬ ∃ i : Fin n, f i = t := fun ⟨i, hi⟩ ↦ ht ⟨i, Finset.mem_univ _, hi⟩
      simp [hno]
    rw [hsplit, Finset.prod_image (fun a _ b _ hab ↦ hf hab)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hex : ∃ i', f i' = f i := ⟨i, rfl⟩
    simp [hex, hf hex.choose_spec]
  · simp only [hf, ↓reduceIte]
    have hzero : ∀ seq : Fin r → Fin n × Fin n,
        (∏ i : Fin n, if seq (f i) = (i, σ i) then (1 : ℝ) else 0) = 0 := by
      intro seq
      rw [Function.Injective] at hf
      push Not at hf
      rcases hf with ⟨i₁, i₂, hfeq, hne⟩
      by_cases h1 : seq (f i₁) = (i₁, σ i₁)
      · have h2 : seq (f i₂) ≠ (i₂, σ i₂) := by
          rw [← hfeq, h1]
          intro hpair
          exact hne (congrArg Prod.fst hpair)
        refine Finset.prod_eq_zero (Finset.mem_univ i₂) ?_
        simp [h2]
      · refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
        simp [h1]
    simp [sampleExpectation_def, hzero]

private lemma sampleExpectation_det_seqTally {r n : ℕ} (F : PMF (Fin n × Fin n)) :
    sampleExpectation r F (fun seq ↦ Matrix.det ((seqTally seq).map (Nat.cast : ℕ → ℝ))) =
      (Nat.descFactorial r n : ℝ) * Matrix.det (jointMatrix F) := by
  have hdet : ∀ seq : Fin r → Fin n × Fin n,
      Matrix.det ((seqTally seq).map (Nat.cast : ℕ → ℝ)) =
        ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) *
            ∑ f : Fin n → Fin r, ∏ i : Fin n, if seq (f i) = (i, σ i) then (1 : ℝ) else 0 := by
    intro seq
    rw [← Matrix.det_transpose ((seqTally seq).map (Nat.cast : ℕ → ℝ)), Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    have hprod :
        (∏ i : Fin n, (((seqTally seq).map (Nat.cast : ℕ → ℝ))ᵀ (σ i) i)) =
          ∏ i : Fin n, ∑ t : Fin r, if seq t = (i, σ i) then (1 : ℝ) else 0 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Matrix.transpose_apply, Matrix.map_apply, seqTally_apply]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp
    rw [hprod, Fintype.prod_sum]
  calc
    sampleExpectation r F (fun seq ↦ Matrix.det ((seqTally seq).map (Nat.cast : ℕ → ℝ)))
      = sampleExpectation r F (fun seq ↦ ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) *
            ∑ f : Fin n → Fin r, ∏ i : Fin n, if seq (f i) = (i, σ i) then (1 : ℝ) else 0) := by
          rw [sampleExpectation_def, sampleExpectation_def]
          refine Finset.sum_congr rfl fun seq _ ↦ ?_
          rw [hdet seq]
    _ = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∑ f : Fin n → Fin r,
            sampleExpectation r F
              (fun seq ↦ ∏ i : Fin n, if seq (f i) = (i, σ i) then (1 : ℝ) else 0) := by
          rw [sampleExpectation_def]
          trans ∑ σ : Equiv.Perm (Fin n), ∑ f : Fin n → Fin r,
              (Equiv.Perm.sign σ : ℝ) *
                sampleExpectation r F
                  (fun seq ↦ ∏ i : Fin n, if seq (f i) = (i, σ i) then (1 : ℝ) else 0)
          · trans ∑ seq : Fin r → Fin n × Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ f : Fin n → Fin r,
                (Equiv.Perm.sign σ : ℝ) *
                  ((∏ t : Fin r, jointMatrix F (seq t).1 (seq t).2) *
                    ∏ i : Fin n, if seq (f i) = (i, σ i) then (1 : ℝ) else 0)
            · refine Finset.sum_congr rfl fun seq _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ ↦ ?_
              ring
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [← Finset.mul_sum, sampleExpectation_def]
          · refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [← Finset.mul_sum]
    _ = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∑ f : Fin n → Fin r,
            if Function.Injective f then ∏ i : Fin n, jointMatrix F i (σ i) else 0 := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun f _ ↦ sampleExpectation_single_perm_prod F σ f
    _ = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ((Nat.descFactorial r n : ℝ) * ∏ i : Fin n, jointMatrix F i (σ i)) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          congr 1
          classical
          have hcard :
              (Finset.univ.filter (fun f : Fin n → Fin r ↦ Function.Injective f)).card =
                Nat.descFactorial r n := by
            let e₁ :
                ↥(Finset.univ.filter (fun f : Fin n → Fin r ↦ Function.Injective f)) ≃
                  (Fin n ↪ Fin r) :=
              { toFun := fun f ↦ ⟨f.1, (Finset.mem_filter.mp f.2).2⟩
                invFun := fun f ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            rw [← Fintype.card_coe
              (Finset.univ.filter (fun f : Fin n → Fin r ↦ Function.Injective f)),
              Fintype.card_congr e₁, Fintype.card_embedding_eq,
              Fintype.card_fin, Fintype.card_fin]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
    _ = (Nat.descFactorial r n : ℝ) * Matrix.det (jointMatrix F) := by
          rw [← Matrix.det_transpose (jointMatrix F), Matrix.det_apply', Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp only [Matrix.transpose_apply]
          ring

private def finSumHalfEquiv (r : ℕ) : Fin r ⊕ Fin r ≃ Fin (2 * r) where
  toFun
    | Sum.inl t => ⟨t.1, by omega⟩
    | Sum.inr t => ⟨r + t.1, by omega⟩
  invFun t := if h : t.1 < r then Sum.inl ⟨t.1, h⟩ else Sum.inr ⟨t.1 - r, by omega⟩
  left_inv x := by
    cases x with
    | inl t =>
      dsimp only
      simp [t.isLt]
    | inr t =>
      dsimp only
      have hnot : ¬ (r + t.1 < r) := by omega
      simp [hnot]
  right_inv t := by
    dsimp only
    have ht := t.isLt
    split_ifs with h
    · exact Fin.ext rfl
    · exact Fin.ext (by dsimp; omega)

private def splitHalfEquiv (r : ℕ) {α : Type*} :
    (Fin (2 * r) → α) ≃ (Fin r → α) × (Fin r → α) where
  toFun seq := (fun t ↦ seq ⟨t.1, by omega⟩, fun t ↦ seq ⟨r + t.1, by omega⟩)
  invFun p t := if h : t.1 < r then p.1 ⟨t.1, h⟩ else p.2 ⟨t.1 - r, by omega⟩
  left_inv seq := by
    ext t
    dsimp only
    have ht := t.isLt
    split_ifs with h
    · rfl
    · congr 1
      exact Fin.ext (by dsimp; omega)
  right_inv p := by
    ext t
    · dsimp only
      simp [t.isLt]
    · dsimp only
      have hnot : ¬ (r + t.1 < r) := by omega
      simp [hnot]

/-- For `n ≤ r`, Kong's `2r`-sample estimator is an unbiased estimator of `dmi`. -/
theorem isUnbiasedEstimator_kongEstimator {n r : ℕ} (hr : n ≤ r) :
    IsUnbiasedEstimator (kongEstimator n r) (dmi (n := n)) := by
  intro F
  let d : (Fin r → Fin n × Fin n) → ℝ :=
    fun seq ↦ Matrix.det ((seqTally seq).map (Nat.cast : ℕ → ℝ))
  have hsplit :
      sampleExpectation (2 * r) F (kongEstimator n r) =
        ((Nat.descFactorial r n : ℝ) ^ 2)⁻¹ *
          (sampleExpectation r F d * sampleExpectation r F d) := by
    rw [sampleExpectation_def]
    have hsum :
        (∑ seq : Fin (2 * r) → Fin n × Fin n,
            (∏ t : Fin (2 * r), jointMatrix F (seq t).1 (seq t).2) * kongEstimator n r seq) =
          ∑ p : (Fin r → Fin n × Fin n) × (Fin r → Fin n × Fin n),
            ((Nat.descFactorial r n : ℝ) ^ 2)⁻¹ *
              (((∏ t : Fin r, jointMatrix F (p.1 t).1 (p.1 t).2) * d p.1) *
               ((∏ t : Fin r, jointMatrix F (p.2 t).1 (p.2 t).2) * d p.2)) := by
      refine Fintype.sum_equiv (splitHalfEquiv r) _ _ fun seq ↦ ?_
      have hprod :
          (∏ t : Fin (2 * r), jointMatrix F (seq t).1 (seq t).2) =
            (∏ t : Fin r, jointMatrix F ((splitHalfEquiv r seq).1 t).1
                ((splitHalfEquiv r seq).1 t).2) *
              (∏ t : Fin r, jointMatrix F ((splitHalfEquiv r seq).2 t).1
                ((splitHalfEquiv r seq).2 t).2) := by
        rw [← Fintype.prod_equiv (finSumHalfEquiv r)
          (fun x ↦ jointMatrix F (seq (finSumHalfEquiv r x)).1 (seq (finSumHalfEquiv r x)).2)
          (fun t ↦ jointMatrix F (seq t).1 (seq t).2) (fun _ ↦ rfl)]
        rw [Fintype.prod_sum_type]
        rfl
      have hk : kongEstimator n r seq =
          ((Nat.descFactorial r n : ℝ) ^ 2)⁻¹ *
            (d (splitHalfEquiv r seq).1 * d (splitHalfEquiv r seq).2) := rfl
      rw [hprod, hk]
      ring
    rw [hsum, ← Finset.mul_sum, Fintype.sum_prod_type]
    congr 1
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    rfl
  rw [hsplit]
  have hd : sampleExpectation r F d = (Nat.descFactorial r n : ℝ) * Matrix.det (jointMatrix F) :=
    sampleExpectation_det_seqTally F
  have hpos : (Nat.descFactorial r n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.descFactorial_pos.mpr hr)
  rw [hd, dmi_def]
  field_simp [hpos]

/-- For `2 ≤ r`, the binary normalized Kong estimator unbiasedly estimates `dmiNormalized`. -/
theorem isUnbiasedEstimator_kongEstimatorBinary {r : ℕ} (hr : 2 ≤ r) :
    IsUnbiasedEstimator (kongEstimatorBinary r) dmiNormalized := by
  intro F
  have hk : kongEstimatorBinary r = fun seq ↦ 16 * kongEstimator 2 r seq := rfl
  rw [hk, dmiNormalized_def, sampleExpectation_smul, ← isUnbiasedEstimator_kongEstimator hr F]

end KongEstimator

/-! ### Sample-Order Invariance -/

section SampleOrderInvariance

/-- An estimator `g` is sample-order-invariant if permuting the `k` sample pairs leaves `g`
unchanged. -/
def IsSampleOrderInvariant {k n m : ℕ} (g : (Fin k → Fin n × Fin m) → ℝ) : Prop :=
  ∀ (seq : Fin k → Fin n × Fin m) (σ : Equiv.Perm (Fin k)), g (seq ∘ σ) = g seq

lemma isSampleOrderInvariant_iff {k n m : ℕ} (g : (Fin k → Fin n × Fin m) → ℝ) :
    IsSampleOrderInvariant g ↔
      ∀ (seq : Fin k → Fin n × Fin m) (σ : Equiv.Perm (Fin k)), g (seq ∘ σ) = g seq :=
  Iff.rfl

lemma isSampleOrderInvariant_const {k n m : ℕ} (c : ℝ) :
    IsSampleOrderInvariant (fun _ : Fin k → Fin n × Fin m ↦ c) :=
  fun _ _ ↦ rfl

lemma isSampleOrderInvariant_add {k n m : ℕ} {g₁ g₂ : (Fin k → Fin n × Fin m) → ℝ}
    (h₁ : IsSampleOrderInvariant g₁) (h₂ : IsSampleOrderInvariant g₂) :
    IsSampleOrderInvariant (fun seq ↦ g₁ seq + g₂ seq) :=
  fun seq σ ↦ by simp [h₁ seq σ, h₂ seq σ]

lemma isSampleOrderInvariant_sub {k n m : ℕ} {g₁ g₂ : (Fin k → Fin n × Fin m) → ℝ}
    (h₁ : IsSampleOrderInvariant g₁) (h₂ : IsSampleOrderInvariant g₂) :
    IsSampleOrderInvariant (fun seq ↦ g₁ seq - g₂ seq) :=
  fun seq σ ↦ by simp [h₁ seq σ, h₂ seq σ]

lemma isSampleOrderInvariant_smul {k n m : ℕ} (c : ℝ) {g : (Fin k → Fin n × Fin m) → ℝ}
    (h : IsSampleOrderInvariant g) :
    IsSampleOrderInvariant (fun seq ↦ c * g seq) :=
  fun seq σ ↦ by simp [h seq σ]

/-- For `2 ≤ r`, Kong's binary estimator is not sample-order-invariant. -/
theorem not_isSampleOrderInvariant_kongEstimatorBinary {r : ℕ} (hr : 2 ≤ r) :
    ¬ IsSampleOrderInvariant (kongEstimatorBinary r) := by
  intro hinv
  let seq : Fin (2 * r) → Fin 2 × Fin 2 := fun t ↦
    if t.1 < r then (if t.1 = 1 then (1, 1) else (0, 0))
    else (if t.1 = r then (0, 0) else (1, 1))
  let i₁ : Fin (2 * r) := ⟨1, by omega⟩
  let i₂ : Fin (2 * r) := ⟨r, by omega⟩
  let σ : Equiv.Perm (Fin (2 * r)) := Equiv.swap i₁ i₂
  have heq := hinv seq σ
  have hseq_pos : 0 < kongEstimatorBinary r seq := by
    let seq₁ : Fin r → Fin 2 × Fin 2 := fun t ↦ seq ⟨t.1, by omega⟩
    let seq₂ : Fin r → Fin 2 × Fin 2 := fun t ↦ seq ⟨r + t.1, by omega⟩
    have h100 : seqTally seq₁ 0 0 = r - 1 := by
      have hf : (Finset.univ.filter fun t : Fin r ↦ seq₁ t = (0, 0)) =
          Finset.univ \ {⟨1, by omega⟩} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_singleton, seq₁, seq, t.isLt, ↓reduceIte]
        constructor
        · intro h0 h1
          have : t.1 = 1 := congrArg Fin.val h1
          simp_all
        · intro hne
          have hne1 : t.1 ≠ 1 := fun h1 ↦ hne (Fin.ext h1)
          simp [hne1]
      rw [seqTally_apply, hf, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, Finset.card_singleton]
    have h101 : seqTally seq₁ 0 1 = 0 := by
      have hf : (Finset.univ.filter fun t : Fin r ↦ seq₁ t = (0, 1)) = ∅ := by
        ext t
        simp [seq₁, seq]
        split_ifs <;> simp
      rw [seqTally_apply, hf, Finset.card_empty]
    have h110 : seqTally seq₁ 1 0 = 0 := by
      have hf : (Finset.univ.filter fun t : Fin r ↦ seq₁ t = (1, 0)) = ∅ := by
        ext t
        simp [seq₁, seq]
        split_ifs <;> simp
      rw [seqTally_apply, hf, Finset.card_empty]
    have h111 : seqTally seq₁ 1 1 = 1 := by
      have hf : (Finset.univ.filter fun t : Fin r ↦ seq₁ t = (1, 1)) = {⟨1, by omega⟩} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          seq₁, seq, t.isLt, ↓reduceIte, Fin.ext_iff]
        split_ifs with h1 <;> simp [h1]
      rw [seqTally_apply, hf, Finset.card_singleton]
    have h200 : seqTally seq₂ 0 0 = 1 := by
      have hf : (Finset.univ.filter fun t : Fin r ↦ seq₂ t = (0, 0)) = {⟨0, by omega⟩} := by
        ext t
        have hnot : ¬ (r + t.1 < r) := by omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          seq₂, seq, hnot, ↓reduceIte, Fin.ext_iff]
        split_ifs with h0 <;> simp <;> omega
      rw [seqTally_apply, hf, Finset.card_singleton]
    have h201 : seqTally seq₂ 0 1 = 0 := by
      have hf : (Finset.univ.filter fun t : Fin r ↦ seq₂ t = (0, 1)) = ∅ := by
        ext t
        simp [seq₂, seq]
        split_ifs <;> simp
      rw [seqTally_apply, hf, Finset.card_empty]
    have h210 : seqTally seq₂ 1 0 = 0 := by
      have hf : (Finset.univ.filter fun t : Fin r ↦ seq₂ t = (1, 0)) = ∅ := by
        ext t
        simp [seq₂, seq]
        split_ifs <;> simp
      rw [seqTally_apply, hf, Finset.card_empty]
    have h211 : seqTally seq₂ 1 1 = r - 1 := by
      have hf : (Finset.univ.filter fun t : Fin r ↦ seq₂ t = (1, 1)) =
          Finset.univ \ {⟨0, by omega⟩} := by
        ext t
        have hnot : ¬ (r + t.1 < r) := by omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_singleton, seq₂, seq, hnot, ↓reduceIte, Fin.ext_iff]
        split_ifs with h0 <;> simp <;> omega
      rw [seqTally_apply, hf, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, Finset.card_singleton]
    have hd1 : Matrix.det ((seqTally seq₁).map (Nat.cast : ℕ → ℝ)) = (r - 1 : ℝ) := by
      rw [Matrix.det_fin_two]
      simp [h100, h101, h110, h111, Nat.cast_sub (by omega : 1 ≤ r)]
    have hd2 : Matrix.det ((seqTally seq₂).map (Nat.cast : ℕ → ℝ)) = (r - 1 : ℝ) := by
      rw [Matrix.det_fin_two]
      simp [h200, h201, h210, h211, Nat.cast_sub (by omega : 1 ≤ r)]
    have hdesc : (0 : ℝ) < (Nat.descFactorial r 2 : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hr
    have hr1 : (0 : ℝ) < (r - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hval : kongEstimatorBinary r seq =
        16 * ((Nat.descFactorial r 2 : ℝ) ^ 2)⁻¹ * ((r - 1 : ℝ) * (r - 1 : ℝ)) := by
      rw [kongEstimatorBinary_def, kongEstimator]
      change 16 * (((Nat.descFactorial r 2 : ℝ) ^ 2)⁻¹ *
          (Matrix.det ((seqTally seq₁).map (Nat.cast : ℕ → ℝ)) *
            Matrix.det ((seqTally seq₂).map (Nat.cast : ℕ → ℝ)))) = _
      rw [hd1, hd2]
      ring
    rw [hval]
    positivity
  have hperm_zero : kongEstimatorBinary r (seq ∘ σ) = 0 := by
    let seq₁' : Fin r → Fin 2 × Fin 2 := fun t ↦ (seq ∘ σ) ⟨t.1, by omega⟩
    have hconst : ∀ t : Fin r, seq₁' t = (0, 0) := by
      intro t
      dsimp only [seq₁', Function.comp_apply, σ]
      by_cases ht : (⟨t.1, by omega⟩ : Fin (2 * r)) = i₁
      · rw [ht, Equiv.swap_apply_left]
        have hnot : ¬ (i₂.1 < r) := by simp [i₂]
        simp [seq, i₂]
      · have ht2 : (⟨t.1, by omega⟩ : Fin (2 * r)) ≠ i₂ := by
          intro h
          have : t.1 = r := congrArg Fin.val h
          omega
        rw [Equiv.swap_apply_of_ne_of_ne ht ht2]
        have hne1 : t.1 ≠ 1 := fun h1 ↦ ht (Fin.ext h1)
        simp [seq, t.isLt, hne1]
    have hrow : Matrix.det ((seqTally seq₁').map (Nat.cast : ℕ → ℝ)) = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero 1 fun j ↦ ?_
      have hfilt : (Finset.univ.filter fun t : Fin r ↦ seq₁' t = (1, j)) = ∅ := by
        ext t
        simp [hconst t]
      simp [seqTally_apply, hfilt]
    rw [kongEstimatorBinary_def, kongEstimator]
    change 16 * (((Nat.descFactorial r 2 : ℝ) ^ 2)⁻¹ *
        (Matrix.det ((seqTally seq₁').map (Nat.cast : ℕ → ℝ)) * _)) = 0
    rw [hrow]
    simp
  linarith

end SampleOrderInvariance

end

end Papers.arxiv_2608_16838
