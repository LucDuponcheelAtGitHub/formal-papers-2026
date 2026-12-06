module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Kittler, Sara Atito, Muhammad Awais,
   "Information theoretic underpinning of self-supervised learning by clustering",
   arXiv:2605.11870 (v1), https://arxiv.org/abs/2605.11870. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11870.RegularisedEM
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Relationship to DINO Centering via Jensen's Inequality

Formalizes Section 5 (`sec/relationship.tex`) of Kittler, Atito, and Awais (`arXiv:2605.11870v1`),
deriving the DINO feature-centering normalization (`\label{it19}`) from the inverse-prior
softmax teacher update (`\label{it15}`) through two applications of Jensen's inequality for the
exponential function (`\label{it16}`, `\label{it17}`, `\label{it18}`, `\label{it18a}`), proving
feature-centering versus logit-centering equivalence, and exhibiting a non-degenerate
intended-domain instantiation in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.«arxiv-2605.11870».meanClusterWeight` and `Papers.«arxiv-2605.11870».meanEmbedding`:
  empirical averages $\bar{w} = \frac{1}{K}\sum_{i=1}^K w_i$ (`\label{it16a}`) and
  $\bar{z} = \frac{1}{N}\sum_{j=1}^N z_j$.
- `Papers.«arxiv-2605.11870».softmaxTeacherRaw`: expanded softmax inverse-prior assignment
  (`\label{it15}`).
- `Papers.«arxiv-2605.11870».partition_jensen_le` and
  `Papers.«arxiv-2605.11870».partition_jensen_le_of_centered`: Jensen lower bound
  $\sum_{i=1}^K \exp(\langle x, w_i \rangle / \tau) \ge K \exp(\langle x, \bar{w} \rangle / \tau)$
  (`\label{it16}`) and its specialization to $K$ when $\bar{w} = 0$ (`\label{it17}`), with
  strict equality characterization.
- `Papers.«arxiv-2605.11870».dataset_exp_jensen_le`: Jensen lower bound
  $\frac{1}{N}\sum_{j=1}^N \exp(\langle z_j, w_y \rangle / \tau) \ge
  \exp(\langle \bar{z}, w_y \rangle / \tau)$ (`\label{it18}`), with equality characterization.
- `Papers.«arxiv-2605.11870».centeredSoftmaxPosterior`: DINO-centered softmax posterior
  `\label{it19}`, obtained by normalizing the two-step Jensen approximation `\label{it18a}`.
- `Papers.«arxiv-2605.11870».exists_nondegenerate_ssl_instance`: joint non-vacuity witness on
  unit-norm centered cluster weights and distinct embeddings in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `sec/relationship.tex:33-34` (`\label{it15}`): `softmaxTeacherRaw`, `softmaxTeacherRaw_eq`
- `sec/relationship.tex:38-48` (`\label{it16}`, `\label{it16a}`): `meanClusterWeight`,
  `partition_jensen_le`, `partition_jensen_eq_iff`
- `sec/relationship.tex:50-54` (`\label{it17}`): `partition_jensen_le_of_centered`
- `sec/relationship.tex:60-64` (`\label{it18}`): `meanEmbedding`, `dataset_exp_jensen_le`,
  `dataset_exp_jensen_eq_iff`
- `sec/relationship.tex:67-75` (`\label{it18a}`, `\label{it19}`): `jensenApproxStepOne`,
  `jensenApproxStepTwo`, `jensenApproxStepTwo_eq_exp_sub`, `centeredSoftmaxPosterior`,
  `centeredSoftmaxPosterior_eq_normalized_jensenApproxStepTwo`
- `sec/relationship.tex:93-104`: `centered_logit_eq_sub_mean_logit`,
  `sum_logits_eq_zero_of_meanClusterWeight_eq_zero`

## Formalization notes

Equation (18) (`sec/relationship.tex:41`) writes
`\exp\{K \mathbf{z}^T\bar{\mathbf{w}}/\tau_T\}` with `K` inside the exponent rather than
multiplying `\exp`; Eq. (20) (`sec/relationship.tex:53`, `k \exp 0 = K`) uses the correct factor
`K \exp\{\mathbf{z}^T\bar{\mathbf{w}}/\tau_T\}`. See `README.md#formalization-notes` and
`Papers/arxiv_2605_11870/Errata.lean`.
-/

namespace Papers.arxiv_2605_11870

open Finset Real InnerProductSpace
open scoped RealInnerProductSpace

public section

section JensenBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Mean of the cluster weight vectors `\bar{w} = (1 / K) • ∑ i, w i` (`\label{it16a}`). -/
noncomputable def meanClusterWeight (w : κ → E) : E :=
  (Fintype.card κ : ℝ)⁻¹ • ∑ i : κ, w i

@[simp]
lemma meanClusterWeight_apply (w : κ → E) :
    meanClusterWeight w = (Fintype.card κ : ℝ)⁻¹ • ∑ i : κ, w i := by
  exact rfl

/-- Mean of the dataset embeddings `\bar{z} = (1 / N) • ∑ j, z j`. -/
noncomputable def meanEmbedding (z : ι → E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, z j

@[simp]
lemma meanEmbedding_apply (z : ι → E) :
    meanEmbedding z = (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, z j := by
  exact rfl

/-- Expanded softmax inverse-prior teacher assignment (`\label{it15}`):
`Q(y | z_i) = P_softmax(y | z_i) / ((1 / N) * ∑ j, P_softmax(y | z_j))`. -/
noncomputable def softmaxTeacherRaw (τ : ℝ) (w : κ → E) (z : ι → E) (i : ι) (y : κ) : ℝ :=
  teacherRawPosterior (fun j c ↦ softmaxPosterior τ w (z j) c) i y

theorem softmaxTeacherRaw_eq (τ : ℝ) (w : κ → E) (z : ι → E) (i : ι) (y : κ) :
    softmaxTeacherRaw τ w z i y =
      (Real.exp (⟪z i, w y⟫_ℝ / τ) / ∑ c : κ, Real.exp (⟪z i, w c⟫_ℝ / τ)) /
        ((Fintype.card ι : ℝ)⁻¹ *
          ∑ j : ι, Real.exp (⟪z j, w y⟫_ℝ / τ) / ∑ c : κ, Real.exp (⟪z j, w c⟫_ℝ / τ)) := by
  simp only [softmaxTeacherRaw, teacherRawPosterior_apply, clusterPrior_apply,
    softmaxPosterior_apply, Finset.softmax_apply]

/-- Jensen lower bound on the softmax partition function (`\label{it16}`):
`K * exp (⟪x, meanClusterWeight w⟫ / τ) ≤ ∑ i, exp (⟪x, w i⟫ / τ)`. -/
theorem partition_jensen_le [Nonempty κ] (τ : ℝ) (w : κ → E) (x : E) :
    (Fintype.card κ : ℝ) * Real.exp (⟪x, meanClusterWeight w⟫_ℝ / τ) ≤
      ∑ i : κ, Real.exp (⟪x, w i⟫_ℝ / τ) := by
  have hK : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hj := convexOn_exp.map_sum_le
    (t := (Finset.univ : Finset κ))
    (w := fun _ : κ ↦ (Fintype.card κ : ℝ)⁻¹)
    (p := fun i : κ ↦ ⟪x, w i⟫_ℝ / τ)
    (fun _ _ ↦ inv_nonneg.mpr hK.le)
    (by simp [Finset.card_univ])
    (fun _ _ ↦ Set.mem_univ _)
  have harg : ∑ i : κ, (Fintype.card κ : ℝ)⁻¹ • (⟪x, w i⟫_ℝ / τ) =
      ⟪x, meanClusterWeight w⟫_ℝ / τ := by
    simp only [smul_eq_mul, meanClusterWeight_apply, inner_smul_right, inner_sum, div_eq_mul_inv,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [harg] at hj
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hK.le
  rwa [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at hmul

/-- Equality in `partition_jensen_le` holds if and only if all cluster logits `⟪x, w i⟫ / τ` are
equal to `⟪x, meanClusterWeight w⟫ / τ`. -/
theorem partition_jensen_eq_iff [Nonempty κ] (τ : ℝ) (w : κ → E) (x : E) :
    ∑ i : κ, Real.exp (⟪x, w i⟫_ℝ / τ) =
        (Fintype.card κ : ℝ) * Real.exp (⟪x, meanClusterWeight w⟫_ℝ / τ) ↔
      ∀ i : κ, ⟪x, w i⟫_ℝ / τ = ⟪x, meanClusterWeight w⟫_ℝ / τ := by
  have hK : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hj_iff := strictConvexOn_exp.map_sum_eq_iff_of_pos
    (t := (Finset.univ : Finset κ))
    (w := fun _ : κ ↦ (Fintype.card κ : ℝ)⁻¹)
    (p := fun i : κ ↦ ⟪x, w i⟫_ℝ / τ)
    (fun _ _ ↦ inv_pos.mpr hK)
    (by simp [Finset.card_univ])
    (fun _ _ ↦ Set.mem_univ _)
  have harg : ∑ i : κ, (Fintype.card κ : ℝ)⁻¹ • (⟪x, w i⟫_ℝ / τ) =
      ⟪x, meanClusterWeight w⟫_ℝ / τ := by
    simp only [smul_eq_mul, meanClusterWeight_apply, inner_smul_right, inner_sum, div_eq_mul_inv,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [harg] at hj_iff
  simp only [smul_eq_mul, ← Finset.mul_sum, Finset.mem_univ, forall_true_left] at hj_iff
  have hpair : (∀ j k : κ, ⟪x, w j⟫_ℝ / τ = ⟪x, w k⟫_ℝ / τ) ↔
      (∀ i : κ, ⟪x, w i⟫_ℝ / τ = ⟪x, meanClusterWeight w⟫_ℝ / τ) := by
    refine ⟨fun h i ↦ ?_, fun h j k ↦ (h j).trans (h k).symm⟩
    rw [← harg]
    simp only [smul_eq_mul]
    have hsum : ∑ j : κ, (Fintype.card κ : ℝ)⁻¹ * (⟪x, w j⟫_ℝ / τ) =
        ∑ _ : κ, (Fintype.card κ : ℝ)⁻¹ * (⟪x, w i⟫_ℝ / τ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [h j i]
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hK.ne', one_mul]
  constructor
  · intro h
    refine hpair.mp (hj_iff.mp ?_)
    rw [h, ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]
  · intro h
    have heq := hj_iff.mpr (hpair.mpr h)
    have hmul := congrArg ((Fintype.card κ : ℝ) * ·) heq.symm
    change (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, Real.exp (⟪x, w i⟫_ℝ / τ)) =
      (Fintype.card κ : ℝ) * Real.exp (⟪x, meanClusterWeight w⟫_ℝ / τ) at hmul
    rwa [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at hmul

/-- Centered-weights specialization (`\label{it17}`): when `meanClusterWeight w = 0`, the softmax
partition function is bounded below by `K`. -/
theorem partition_jensen_le_of_centered [Nonempty κ] (τ : ℝ) {w : κ → E}
    (hw : meanClusterWeight w = 0) (x : E) :
    (Fintype.card κ : ℝ) ≤ ∑ i : κ, Real.exp (⟪x, w i⟫_ℝ / τ) := by
  have h := partition_jensen_le τ w x
  rw [hw, inner_zero_right, zero_div, Real.exp_zero, mul_one] at h
  exact h

/-- Jensen lower bound on the dataset exponential average (`\label{it18}`):
`exp (⟪meanEmbedding z, wy⟫ / τ) ≤ (1 / N) * ∑ j, exp (⟪z j, wy⟫ / τ)`. -/
theorem dataset_exp_jensen_le [Nonempty ι] (τ : ℝ) (z : ι → E) (wy : E) :
    Real.exp (⟪meanEmbedding z, wy⟫_ℝ / τ) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (⟪z j, wy⟫_ℝ / τ) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hj := convexOn_exp.map_sum_le
    (t := (Finset.univ : Finset ι))
    (w := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
    (p := fun j : ι ↦ ⟪z j, wy⟫_ℝ / τ)
    (fun _ _ ↦ inv_nonneg.mpr hN.le)
    (by simp [Finset.card_univ])
    (fun _ _ ↦ Set.mem_univ _)
  have harg : ∑ j : ι, (Fintype.card ι : ℝ)⁻¹ • (⟪z j, wy⟫_ℝ / τ) =
      ⟪meanEmbedding z, wy⟫_ℝ / τ := by
    simp only [smul_eq_mul, meanEmbedding_apply, inner_smul_left, RCLike.conj_to_real, sum_inner,
      div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [harg] at hj
  simpa only [smul_eq_mul, ← Finset.mul_sum] using hj

/-- Equality in `dataset_exp_jensen_le` holds if and only if `⟪z j, wy⟫ / τ` is constant across
all dataset embeddings `z j`. -/
theorem dataset_exp_jensen_eq_iff [Nonempty ι] (τ : ℝ) (z : ι → E) (wy : E) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (⟪z j, wy⟫_ℝ / τ) =
        Real.exp (⟪meanEmbedding z, wy⟫_ℝ / τ) ↔
      ∀ j : ι, ⟪z j, wy⟫_ℝ / τ = ⟪meanEmbedding z, wy⟫_ℝ / τ := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hj_iff := strictConvexOn_exp.map_sum_eq_iff_of_pos
    (t := (Finset.univ : Finset ι))
    (w := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
    (p := fun j : ι ↦ ⟪z j, wy⟫_ℝ / τ)
    (fun _ _ ↦ inv_pos.mpr hN)
    (by simp [Finset.card_univ])
    (fun _ _ ↦ Set.mem_univ _)
  have harg : ∑ j : ι, (Fintype.card ι : ℝ)⁻¹ • (⟪z j, wy⟫_ℝ / τ) =
      ⟪meanEmbedding z, wy⟫_ℝ / τ := by
    simp only [smul_eq_mul, meanEmbedding_apply, inner_smul_left, RCLike.conj_to_real, sum_inner,
      div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [harg] at hj_iff
  simp only [smul_eq_mul, ← Finset.mul_sum, Finset.mem_univ, forall_true_left] at hj_iff
  have hpair : (∀ j k : ι, ⟪z j, wy⟫_ℝ / τ = ⟪z k, wy⟫_ℝ / τ) ↔
      (∀ j : ι, ⟪z j, wy⟫_ℝ / τ = ⟪meanEmbedding z, wy⟫_ℝ / τ) := by
    refine ⟨fun h j ↦ ?_, fun h j k ↦ (h j).trans (h k).symm⟩
    rw [← harg]
    simp only [smul_eq_mul]
    have hsum : ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ * (⟪z i, wy⟫_ℝ / τ) =
        ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ * (⟪z j, wy⟫_ℝ / τ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [h i j]
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hN.ne', one_mul]
  exact ⟨fun h ↦ hpair.mp (hj_iff.mp h.symm), fun h ↦ (hj_iff.mpr (hpair.mpr h)).symm⟩

/-- First-step Jensen approximation replacing each softmax partition denominator in `\label{it15}`
by its centered-weight Jensen lower bound `K = Fintype.card κ`, so the `K` factors cancel out. -/
noncomputable def jensenApproxStepOne (τ : ℝ) (w : κ → E) (z : ι → E) (x : E) (y : κ) : ℝ :=
  (Real.exp (⟪x, w y⟫_ℝ / τ) / (Fintype.card κ : ℝ)) /
    ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (⟪z j, w y⟫_ℝ / τ) / (Fintype.card κ : ℝ))

theorem jensenApproxStepOne_eq [Nonempty κ] (τ : ℝ) (w : κ → E) (z : ι → E) (x : E) (y : κ) :
    jensenApproxStepOne τ w z x y =
      Real.exp (⟪x, w y⟫_ℝ / τ) /
        ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (⟪z j, w y⟫_ℝ / τ)) := by
  have hK : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [jensenApproxStepOne, ← Finset.sum_div]
  field_simp [hK]

/-- Second-step Jensen approximation (`\label{it18a}`), replacing the denominator
`(1 / N) * ∑ j, exp (⟪z j, w y⟫ / τ)` by its Jensen lower bound
`exp (⟪meanEmbedding z, w y⟫ / τ)`. -/
noncomputable def jensenApproxStepTwo (τ : ℝ) (w : κ → E) (z : ι → E) (x : E) (y : κ) : ℝ :=
  Real.exp (⟪x, w y⟫_ℝ / τ) / Real.exp (⟪meanEmbedding z, w y⟫_ℝ / τ)

omit [Fintype κ] in
/-- Exact exponential identity (`\label{it18a}`):
`exp (⟪x, w y⟫ / τ) / exp (⟪meanEmbedding z, w y⟫ / τ) = exp (⟪x - meanEmbedding z, w y⟫ / τ)`. -/
theorem jensenApproxStepTwo_eq_exp_sub (τ : ℝ) (w : κ → E) (z : ι → E) (x : E) (y : κ) :
    jensenApproxStepTwo τ w z x y = Real.exp (⟪x - meanEmbedding z, w y⟫_ℝ / τ) := by
  rw [jensenApproxStepTwo, ← Real.exp_sub, inner_sub_left, sub_div]

/-- DINO-centered softmax teacher distribution (`\label{it19}`):
`Q_{center}(y | x) = softmaxPosterior τ w (x - meanEmbedding z) y`. -/
noncomputable def centeredSoftmaxPosterior (τ : ℝ) (w : κ → E) (z : ι → E) (x : E) (y : κ) : ℝ :=
  softmaxPosterior τ w (x - meanEmbedding z) y

@[simp]
lemma centeredSoftmaxPosterior_apply (τ : ℝ) (w : κ → E) (z : ι → E) (x : E) (y : κ) :
    centeredSoftmaxPosterior τ w z x y =
      Real.exp (⟪x - meanEmbedding z, w y⟫_ℝ / τ) /
        ∑ c : κ, Real.exp (⟪x - meanEmbedding z, w c⟫_ℝ / τ) := by
  simp [centeredSoftmaxPosterior, softmaxPosterior_apply, Finset.softmax_apply]

/-- Normalizing the two-step Jensen approximation `jensenApproxStepTwo` across clusters `y : κ`
yields `centeredSoftmaxPosterior` (`\label{it19}`). -/
theorem centeredSoftmaxPosterior_eq_normalized_jensenApproxStepTwo
    (τ : ℝ) (w : κ → E) (z : ι → E) (x : E) (y : κ) :
    centeredSoftmaxPosterior τ w z x y =
      jensenApproxStepTwo τ w z x y / ∑ c : κ, jensenApproxStepTwo τ w z x c := by
  simp only [centeredSoftmaxPosterior_apply, jensenApproxStepTwo_eq_exp_sub]

omit [Fintype κ] in
/-- Feature centering `⟪x - meanEmbedding z, w y⟫ / τ` equals logit centering
`⟪x, w y⟫ / τ - (1 / N) * ∑ j, ⟪z j, w y⟫ / τ`. -/
theorem centered_logit_eq_sub_mean_logit (τ : ℝ) (w : κ → E) (z : ι → E) (x : E) (y : κ) :
    ⟪x - meanEmbedding z, w y⟫_ℝ / τ =
      ⟪x, w y⟫_ℝ / τ - (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ⟪z j, w y⟫_ℝ / τ := by
  simp only [inner_sub_left, meanEmbedding_apply, inner_smul_left, RCLike.conj_to_real, sum_inner,
    ← Finset.sum_div]
  ring

/-- When cluster weight vectors are centered (`meanClusterWeight w = 0`), the total sum of logits
across all samples and clusters vanishes (`∑ y, ∑ j, ⟪z j, w y⟫ = 0`). -/
theorem sum_logits_eq_zero_of_meanClusterWeight_eq_zero [Nonempty κ] (w : κ → E)
    (hw : meanClusterWeight w = 0) (z : ι → E) :
    ∑ y : κ, ∑ j : ι, ⟪z j, w y⟫_ℝ = 0 := by
  have hK : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_w : ∑ y : κ, w y = 0 := by
    have h0 := congrArg ((Fintype.card κ : ℝ) • ·) hw
    rw [meanClusterWeight_apply, smul_smul, mul_inv_cancel₀ hK, one_smul, smul_zero] at h0
    exact h0
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← inner_sum, hsum_w, inner_zero_right]

/-- Exactness regime: when all logits `⟪z j, w y⟫ / τ` are equal to `⟪x, w y⟫ / τ` across samples
and clusters, the normalized inverse-prior teacher posterior coincides with
`centeredSoftmaxPosterior` (both equal to the uniform distribution `1 / K`). -/
theorem teacherNormPosterior_eq_centeredSoftmaxPosterior_of_uniform_logits
    [Nonempty ι] [Nonempty κ] (τ : ℝ) (w : κ → E) (z : ι → E) (x : E) (i : ι) (y : κ)
    (hconst : ∀ (j : ι) (c : κ), ⟪z j, w c⟫_ℝ / τ = 0)
    (hx : ∀ c : κ, ⟪x, w c⟫_ℝ / τ = 0) :
    teacherNormPosterior (fun j c ↦ softmaxPosterior τ w (z j) c) i y =
      centeredSoftmaxPosterior τ w z x y := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hP : ∀ (j : ι) (c : κ), softmaxPosterior τ w (z j) c = (Fintype.card κ : ℝ)⁻¹ := by
    intro j c
    have hfun : (fun d : κ ↦ ⟪z j, w d⟫_ℝ / τ) = fun _ ↦ 0 := funext (hconst j)
    rw [softmaxPosterior_apply, hfun, Finset.softmax_const Finset.univ_nonempty]
    simp [Finset.card_univ]
  have hprior : ∀ c : κ, clusterPrior (fun j d ↦ softmaxPosterior τ w (z j) d) c =
      (Fintype.card κ : ℝ)⁻¹ := by
    intro c
    simp only [clusterPrior_apply, hP, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ hN]
  rw [teacherNormPosterior_eq_self_of_uniform_prior
    (fun j ↦ sum_softmaxPosterior τ w (z j)) hprior i y, hP i y]
  have hxc : ∀ c : κ, ⟪x - meanEmbedding z, w c⟫_ℝ / τ = 0 := by
    intro c
    rw [centered_logit_eq_sub_mean_logit, hx c]
    simp [hconst]
  have hfun2 : (fun c : κ ↦ ⟪x - meanEmbedding z, w c⟫_ℝ / τ) = fun _ ↦ 0 := funext hxc
  rw [centeredSoftmaxPosterior, softmaxPosterior_apply, hfun2,
    Finset.softmax_const Finset.univ_nonempty]
  simp [Finset.card_univ]

end JensenBridge

section NonVacuity

private noncomputable def witnessW : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[-1, 0]

private noncomputable def witnessZ : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[0, 1]
  | 2 => !₂[-(2 : ℝ)⁻¹, (2 : ℝ)⁻¹]

private lemma witnessW_norm (y : Fin 2) : ‖witnessW y‖ = 1 := by
  fin_cases y <;>
    simp [witnessW, EuclideanSpace.norm_eq, Fin.sum_univ_two]

private lemma witnessW_centered : meanClusterWeight witnessW = 0 := by
  ext i
  fin_cases i <;>
    simp [meanClusterWeight_apply, witnessW, Fin.sum_univ_two]

/-- Non-vacuity check on a concrete intended-domain configuration in `EuclideanSpace ℝ (Fin 2)`
with `K = 2` unit-norm centered cluster weight vectors (`w₀ = (1, 0)`, `w₁ = (-1, 0)`) and `N = 3`
distinct embeddings (`z₀ = (1, 0)`, `z₁ = (0, 1)`, `z₂ = (-1/2, 1/2)`): all hypotheses hold
jointly, `gaussianPosterior` at `τ = 2` matches `softmaxPosterior` at `τ = 1`,
`teacherNormPosterior` forms valid simplex distributions on every sample, and the partition
Jensen inequality is strict for `z₀ = (1, 0)`. -/
theorem exists_nondegenerate_ssl_instance :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (z : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ y : Fin 2, ‖w y‖ = 1) ∧
      meanClusterWeight w = 0 ∧
      z 0 ≠ z 1 ∧
      (∀ i : Fin 3, ∀ y : Fin 2,
        gaussianPosterior 2 w (fun _ ↦ (2 : ℝ)⁻¹) (z i) y = softmaxPosterior 1 w (z i) y) ∧
      (∀ i : Fin 3, (Finset.univ : Finset (Fin 2)).IsSimplexWeightOn
        (teacherNormPosterior (fun j c ↦ softmaxPosterior 1 w (z j) c) i)) ∧
      (2 : ℝ) < ∑ y : Fin 2, Real.exp (⟪z 0, w y⟫_ℝ / 1) := by
  refine ⟨witnessW, witnessZ, witnessW_norm, witnessW_centered, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [witnessZ] at h0
  · intro i y
    simpa [show (2 : ℝ) * 1 = 2 by norm_num] using
      gaussianPosterior_eq_softmaxPosterior (τ := 1) (r := 1) (p₀ := (2 : ℝ)⁻¹)
        one_ne_zero (by norm_num) witnessW_norm (witnessZ i) y
  · intro i
    exact isSimplexWeightOn_teacherNormPosterior
      (fun j c ↦ softmaxPosterior_pos 1 witnessW (witnessZ j) c) i
  · have hsum : ∑ y : Fin 2, Real.exp (⟪witnessZ 0, witnessW y⟫_ℝ / 1) =
        Real.exp 1 + Real.exp (-1) := by
      simp [Fin.sum_univ_two, witnessZ, witnessW, PiLp.inner_apply]
    rw [hsum]
    have h1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    have h2 := Real.add_one_lt_exp (by norm_num : (-1 : ℝ) ≠ 0)
    linarith

end NonVacuity

end

end Papers.arxiv_2605_11870
