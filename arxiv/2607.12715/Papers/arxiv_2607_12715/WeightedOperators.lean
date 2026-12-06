module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longjing Li, Guanghua Ji, and Zhen Xu,
   "Mass-Conserving Saddle Dynamics via Generalized Inner Product: Theory, Algorithms, and
   Applications", arXiv:2607.12715v1 (2026-07-14), https://arxiv.org/abs/2607.12715v1.
   Original paper copyright (c) 2026 Longjing Li, Guanghua Ji, and Zhen Xu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   theorems, and proofs formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot

/-!
# Weighted Inner Products, Zero-Mean Subspaces, and Admissible Operators

Formalization of the continuous mass-conservation projection and discrete generalized inner
product framework from Section 2 and Section 2.1 of Longjing Li, Guanghua Ji, and Zhen Xu,
*Mass-Conserving Saddle Dynamics via Generalized Inner Product: Theory, Algorithms, and
Applications* (`arXiv:2607.12715v1`, https://arxiv.org/abs/2607.12715v1).

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_12715`:

* Continuous projection: `squareDomain`, `contMassProj`, `integral_contMassProj`,
  `contMassProj_contMassProj`.
* Weighted inner product & zero-mean subspace: `onesVec`, `wInner`, `wNormSq`,
  `weightedL2Equiv`, `wMean`, `zeroMeanSubspace`, `finrank_zeroMeanSubspace`, `massProj`,
  `massProjRangeCLM`.
* Admissible operators & Lemma 1: `IsMassConservingOperator`,
  `IsMassConservingOperator.massProj`, `IsMassConservingOperator.range_eq_zeroMeanSubspace`,
  `restrictZeroMean`, `zeroMeanEquiv`, `zeroMeanInv`, `zeroMeanInvExt`,
  `zeroMeanInvExt_comp_left`, `comp_zeroMeanInvExt_right`, `zeroMeanInvExt_massProj`.
* Induced metric, gradient, Hessian & Lemma 2: `aInner`, `wGrad`, `wHessian`, `aGrad`,
  `aHessian`, `tendsto_wGrad_limit`, `tendsto_aGrad_limit`, `tendsto_aHessian_limit`,
  `aInner_aHessian_symm`, `aMetricIso`, `exists_aInner_orthonormal_eigenvectors_aHessian`,
  `aHessian_eq_smul_iff_massProj_wHessian`.
* Non-vacuity witness on `Fin 3`: `finThreeWeights`, `finThreeDiffOp`,
  `isMassConservingOperator_finThreeDiffOp`, `finThreeDiffOp_ne_massProj`,
  `exists_finThree_eigenvectors_witness`.

## Source correspondence

* Section 2, Eqs. (1)--(3): `squareDomain`, `contMassProj`,
  `integral_contMassProj`, `contMassProj_contMassProj`.
* Section 2, Eqs. (4)--(5): `aGrad_eq_zero_iff_wGrad_eq_const`,
  `aGrad_eq_zero_iff_massProj_wGrad_eq_zero`.
* Section 2.1, weighted inner product & zero-mean subspace: `onesVec`, `wInner`, `wNormSq`,
  `weightedL2Equiv`, `wMean`, `zeroMeanSubspace`, `finrank_zeroMeanSubspace`.
* Section 2.1, Lemma 1 (`cas-sc-template.tex:300-309`): `IsMassConservingOperator`,
  `restrictZeroMean`, `zeroMeanEquiv`, `zeroMeanInv`, `massProj`,
  `IsMassConservingOperator.massProj`, `zeroMeanInvExt`, `zeroMeanInvExt_comp_left`,
  `comp_zeroMeanInvExt_right`, `apply_zeroMeanInvExt_of_mem`, `zeroMeanInvExt_massProj`.
* Section 2.1, induced metric, gradient & Hessian (`cas-sc-template.tex:352-356`): `aInner`,
  `wGrad`, `wHessian`, `aGrad`, `aHessian`, `tendsto_aGrad_limit`, `tendsto_aHessian_limit`,
  `aInner_aHessian_symm`.
* Section 2.1, Lemma 2 (`cas-sc-template.tex:362-369`): `aMetricIso`,
  `exists_aInner_orthonormal_eigenvectors_aHessian`,
  `aHessian_eq_smul_iff_massProj_wHessian`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2607_12715

/-! ### 1. Continuous mass-conservation projection -/

section ContinuousProjection

/-- The closed square domain `[0, L] × [0, L]` in `EuclideanSpace ℝ (Fin 2)`. -/
def squareDomain (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 L ∧ x 1 ∈ Set.Icc 0 L}

theorem squareDomain_def (L : ℝ) :
    squareDomain L = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 L ∧ x 1 ∈ Set.Icc 0 L} := by
  rfl

@[grind =]
theorem mem_squareDomain_iff (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ squareDomain L ↔ x 0 ∈ Set.Icc 0 L ∧ x 1 ∈ Set.Icc 0 L := Iff.rfl

private theorem squareDomain_eq_preimage_pi (L : ℝ) :
    squareDomain L = WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) L) := by
  ext x; simp only [mem_squareDomain_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    forall_true_left, Fin.forall_fin_two]

/-- The volume of `squareDomain L` is `(ENNReal.ofReal L) ^ 2`. -/
theorem volume_squareDomain (L : ℝ) : volume (squareDomain L) = ENNReal.ofReal L ^ 2 := by
  rw [squareDomain_eq_preimage_pi]
  have hm : MeasurableSet (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) L) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm.nullMeasurableSet,
    volume_pi_pi, Finset.prod_const, Finset.card_fin, Real.volume_Icc, sub_zero]

/-- For `0 ≤ L`, the real volume of `squareDomain L` is `L ^ 2`. -/
theorem volume_real_squareDomain {L : ℝ} (hL : 0 ≤ L) : volume.real (squareDomain L) = L ^ 2 := by
  rw [Measure.real_def, volume_squareDomain, ← ENNReal.ofReal_pow hL,
    ENNReal.toReal_ofReal (sq_nonneg L)]

private theorem volume_squareDomain_ne_top (L : ℝ) : volume (squareDomain L) ≠ ⊤ := by
  rw [volume_squareDomain]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

private theorem volume_squareDomain_ne_zero {L : ℝ} (hL : 0 < L) :
    volume (squareDomain L) ≠ 0 := by
  rw [volume_squareDomain]; exact pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hL).ne'

/-- The continuous mass-conservation projection `P(φ)(x) = φ(x) - ⨍ y in [0, L]², φ(y)`. -/
def contMassProj (L : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x ↦ φ x - ⨍ y in squareDomain L, φ y

theorem contMassProj_def (L : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    contMassProj L φ = fun x ↦ φ x - ⨍ y in squareDomain L, φ y := by rfl

@[simp, grind =]
theorem contMassProj_apply (L : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : contMassProj L φ x = φ x - ⨍ y in squareDomain L, φ y := by rfl

/-- For `0 ≤ L`, `contMassProj L φ x` equals `φ x - (L ^ 2)⁻¹ * ∫ y in squareDomain L, φ y`. -/
theorem contMassProj_eq_sub_inv_area_mul_integral {L : ℝ} (hL : 0 ≤ L)
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    contMassProj L φ x = φ x - (L ^ 2)⁻¹ * ∫ y in squareDomain L, φ y := by
  rw [contMassProj_apply, setAverage_eq, smul_eq_mul, volume_real_squareDomain hL]

/-- The integral of `contMassProj L φ` over `squareDomain L` is zero. -/
theorem integral_contMassProj (L : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ y in squareDomain L, contMassProj L φ y = 0 :=
  setAverage_sub_setAverage (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (volume_squareDomain_ne_top L) φ

/-- For `0 < L` and `φ` integrable on `squareDomain L`, `contMassProj L` is idempotent. -/
theorem contMassProj_contMassProj {L : ℝ} (hL : 0 < L)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : IntegrableOn φ (squareDomain L)) :
    contMassProj L (contMassProj L φ) = contMassProj L φ := by
  ext x
  set c : ℝ := ⨍ y in squareDomain L, φ y
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) (squareDomain L) :=
    integrableOn_const (volume_squareDomain_ne_top L)
  have havg : ⨍ y in squareDomain L, (φ y - c) = 0 := by
    rw [show (fun y ↦ φ y - c) = φ - (fun _ ↦ c) from rfl, setAverage_sub hφ hconst,
      setAverage_const (volume_squareDomain_ne_zero hL) (volume_squareDomain_ne_top L) c, sub_self]
  change (φ x - c) - ⨍ y in squareDomain L, (φ y - c) = φ x - c; rw [havg, sub_zero]

end ContinuousProjection

/-! ### 2. Weighted Euclidean inner product, zero-mean subspace, and mass projection -/

section WeightedInnerBasic

/-- The all-ones vector `1` in `EuclideanSpace ℝ ι`. -/
def onesVec {ι : Type*} : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

theorem onesVec_def {ι : Type*} :
    (onesVec : EuclideanSpace ℝ ι) = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem onesVec_apply {ι : Type*} (i : ι) : (onesVec : EuclideanSpace ℝ ι) i = 1 := by rfl

/-- `onesVec` is nonzero when `ι` is nonempty. -/
theorem onesVec_ne_zero {ι : Type*} [Nonempty ι] : (onesVec : EuclideanSpace ℝ ι) ≠ 0 := by
  intro h; obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) h; simp at hi

/-- The diagonal change-of-coordinates equivalence `u ↦ (√w_i u_i)_i` turning `wInner w` into the
standard Euclidean inner product on `EuclideanSpace ℝ ι`. -/
def weightedL2Equiv {ι : Type*} (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι where
  toFun u := WithLp.toLp 2 fun i ↦ Real.sqrt (w i) * u i
  invFun v := WithLp.toLp 2 fun i ↦ (Real.sqrt (w i))⁻¹ * v i
  map_add' u₁ u₂ := by ext i; simp [mul_add]
  map_smul' c u := by ext i; simp [mul_left_comm]
  left_inv u := by
    ext i; have hs : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw_pos i)).ne'; simp [hs]
  right_inv v := by
    ext i; have hs : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw_pos i)).ne'; simp [hs]
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun i ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun i ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i)

@[simp, grind =]
theorem weightedL2Equiv_apply {ι : Type*} (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i)
    (u : EuclideanSpace ℝ ι) (i : ι) : weightedL2Equiv w hw_pos u i = Real.sqrt (w i) * u i := by
  rfl

@[simp, grind =]
theorem weightedL2Equiv_symm_apply {ι : Type*} (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i)
    (v : EuclideanSpace ℝ ι) (i : ι) :
    (weightedL2Equiv w hw_pos).symm v i = (Real.sqrt (w i))⁻¹ * v i := by rfl

end WeightedInnerBasic

section WeightedInnerFintype

variable {ι : Type*} [Fintype ι]

/-- The weighted inner product `⟨u, v⟩_w = ∑ i, w i * u i * v i` on `EuclideanSpace ℝ ι`. -/
def wInner (w : ι → ℝ) (u v : EuclideanSpace ℝ ι) : ℝ := ∑ i, w i * u i * v i

theorem wInner_def (w : ι → ℝ) (u v : EuclideanSpace ℝ ι) :
    wInner w u v = ∑ i, w i * u i * v i := by rfl

/-- The weighted squared norm `wInner w u u` on `EuclideanSpace ℝ ι`. -/
def wNormSq (w : ι → ℝ) (u : EuclideanSpace ℝ ι) : ℝ := wInner w u u

theorem wNormSq_def (w : ι → ℝ) (u : EuclideanSpace ℝ ι) : wNormSq w u = wInner w u u := by rfl

section WInnerAlg
variable (w : ι → ℝ)

/-- `wInner w` is symmetric in its two vector arguments. -/
theorem wInner_comm (u v : EuclideanSpace ℝ ι) : wInner w u v = wInner w v u := by
  simp only [wInner_def]; exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp, grind =]
theorem wInner_zero_left (v : EuclideanSpace ℝ ι) : wInner w 0 v = 0 := by simp [wInner_def]

@[simp, grind =]
theorem wInner_zero_right (u : EuclideanSpace ℝ ι) : wInner w u 0 = 0 := by simp [wInner_def]

theorem wInner_add_left (u₁ u₂ v : EuclideanSpace ℝ ι) :
    wInner w (u₁ + u₂) v = wInner w u₁ v + wInner w u₂ v := by
  simp only [wInner_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem wInner_add_right (u v₁ v₂ : EuclideanSpace ℝ ι) :
    wInner w u (v₁ + v₂) = wInner w u v₁ + wInner w u v₂ := by
  rw [wInner_comm, wInner_add_left, wInner_comm w v₁ u, wInner_comm w v₂ u]

theorem wInner_sub_left (u₁ u₂ v : EuclideanSpace ℝ ι) :
    wInner w (u₁ - u₂) v = wInner w u₁ v - wInner w u₂ v := by
  simp only [wInner_def, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem wInner_sub_right (u v₁ v₂ : EuclideanSpace ℝ ι) :
    wInner w u (v₁ - v₂) = wInner w u v₁ - wInner w u v₂ := by
  rw [wInner_comm, wInner_sub_left, wInner_comm w v₁ u, wInner_comm w v₂ u]

theorem wInner_smul_left (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    wInner w (c • u) v = c * wInner w u v := by
  simp only [wInner_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem wInner_smul_right (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    wInner w u (c • v) = c * wInner w u v := by
  rw [wInner_comm, wInner_smul_left, wInner_comm]

@[simp, grind =]
theorem wInner_neg_left (u v : EuclideanSpace ℝ ι) : wInner w (-u) v = -wInner w u v := by
  simpa using wInner_smul_left w (-1) u v

@[simp, grind =]
theorem wInner_neg_right (u v : EuclideanSpace ℝ ι) : wInner w u (-v) = -wInner w u v := by
  simpa using wInner_smul_right w (-1) u v

end WInnerAlg

/-- For nonnegative weights `w`, `wInner w u u` is nonnegative. -/
theorem wInner_self_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (u : EuclideanSpace ℝ ι) :
    0 ≤ wInner w u u := Finset.sum_nonneg fun i _ ↦ by nlinarith [hw i, sq_nonneg (u i)]

/-- For strictly positive weights `w`, `wInner w u u` is strictly positive for nonzero `u`. -/
theorem wInner_self_pos {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) {u : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) : 0 < wInner w u u := by
  have hne : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (PiLp.ext h)
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ ↦ by nlinarith [hw_pos i, sq_nonneg (u i)])
    ⟨i₀, Finset.mem_univ i₀, by rw [mul_assoc]; exact mul_pos (hw_pos i₀) (mul_self_pos.mpr hi₀)⟩

/-- For strictly positive weights `w`, `wInner w u u = 0` if and only if `u = 0`. -/
theorem wInner_self_eq_zero_iff {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) {u : EuclideanSpace ℝ ι} :
    wInner w u u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by_contra fun hu ↦ (wInner_self_pos hw_pos hu).ne' h, fun h ↦ by simp [h]⟩

/-- When `∑ i, w i = 1`, the all-ones vector has unit weighted squared norm. -/
theorem wInner_onesVec_self {w : ι → ℝ} (hw_sum : ∑ i, w i = 1) :
    wInner w onesVec onesVec = 1 := by simpa [wInner_def] using hw_sum

/-- `weightedL2Equiv` converts `wInner w` into the standard Euclidean inner product. -/
theorem inner_weightedL2Equiv (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i)
    (u v : EuclideanSpace ℝ ι) :
    ⟪weightedL2Equiv w hw_pos u, weightedL2Equiv w hw_pos v⟫_ℝ = wInner w u v := by
  simp only [PiLp.inner_apply, real_inner_eq_re_inner, RCLike.re_to_real,
    weightedL2Equiv_apply, wInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    Real.sqrt (w i) * v i * (Real.sqrt (w i) * u i)
      = (Real.sqrt (w i) * Real.sqrt (w i)) * u i * v i := by ring
    _ = w i * u i * v i := by rw [Real.mul_self_sqrt (hw_pos i).le]

/-- **Weighted Cauchy--Schwarz inequality**: `(wInner w u v) ^ 2 ≤ wInner w u u * wInner w v v`. -/
theorem sq_wInner_le (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i) (u v : EuclideanSpace ℝ ι) :
    wInner w u v ^ 2 ≤ wInner w u u * wInner w v v := by
  rw [← inner_weightedL2Equiv w hw_pos u v, ← inner_weightedL2Equiv w hw_pos u u,
    ← inner_weightedL2Equiv w hw_pos v v, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← mul_pow]
  have hcs := abs_real_inner_le_norm (weightedL2Equiv w hw_pos u) (weightedL2Equiv w hw_pos v)
  nlinarith [sq_abs ⟪weightedL2Equiv w hw_pos u, weightedL2Equiv w hw_pos v⟫_ℝ,
    abs_nonneg ⟪weightedL2Equiv w hw_pos u, weightedL2Equiv w hw_pos v⟫_ℝ,
    mul_nonneg (norm_nonneg (weightedL2Equiv w hw_pos u))
      (norm_nonneg (weightedL2Equiv w hw_pos v))]

/-- The weighted mean `wInner w u onesVec = ∑ i, w i * u i`. -/
def wMean (w : ι → ℝ) (u : EuclideanSpace ℝ ι) : ℝ := wInner w u onesVec

theorem wMean_def (w : ι → ℝ) (u : EuclideanSpace ℝ ι) : wMean w u = wInner w u onesVec := by rfl

@[simp, grind =]
theorem wMean_eq_sum (w : ι → ℝ) (u : EuclideanSpace ℝ ι) : wMean w u = ∑ i, w i * u i := by
  simp [wMean_def, wInner_def]

theorem wMean_eq_wInner_onesVec_left (w : ι → ℝ) (u : EuclideanSpace ℝ ι) :
    wMean w u = wInner w onesVec u := wInner_comm w u onesVec

/-- When `∑ i, w i = 1`, the weighted mean of `onesVec` equals `1`. -/
theorem wMean_onesVec {w : ι → ℝ} (hw_sum : ∑ i, w i = 1) : wMean w onesVec = 1 := by
  simpa using hw_sum

/-- The zero-mean subspace `{u | wInner w onesVec u = 0}` in `EuclideanSpace ℝ ι`. -/
def zeroMeanSubspace (w : ι → ℝ) : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {u | wInner w onesVec u = 0}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq] at hu hv ⊢; rw [wInner_add_right, hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' c {u} hu := by
    simp only [Set.mem_ofPred_eq] at hu ⊢; rw [wInner_smul_right, hu, mul_zero]

@[simp, grind =]
theorem mem_zeroMeanSubspace_iff (w : ι → ℝ) (u : EuclideanSpace ℝ ι) :
    u ∈ zeroMeanSubspace w ↔ wInner w onesVec u = 0 := Iff.rfl

theorem mem_zeroMeanSubspace_iff_wMean (w : ι → ℝ) (u : EuclideanSpace ℝ ι) :
    u ∈ zeroMeanSubspace w ↔ wMean w u = 0 := by
  rw [mem_zeroMeanSubspace_iff, wMean_eq_wInner_onesVec_left]

/-- Equivalence between `zeroMeanSubspace w` and the orthogonal complement of
`weightedL2Equiv w hw_pos onesVec`. -/
def zeroMeanEquivOrthogonal (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i) :
    zeroMeanSubspace w ≃L[ℝ] (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ :=
  let Φ := weightedL2Equiv w hw_pos
  have hmem : ∀ u, u ∈ zeroMeanSubspace w ↔ Φ u ∈ (Submodule.span ℝ {Φ onesVec})ᗮ := fun u ↦ by
    rw [mem_zeroMeanSubspace_iff, ← inner_weightedL2Equiv w hw_pos onesVec u,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
  (LinearEquiv.ofBijective
    ({ toFun := fun u ↦ ⟨Φ u, (hmem u).mp u.2⟩
       map_add' := fun u v ↦ Subtype.ext (Φ.map_add u.1 v.1)
       map_smul' := fun c u ↦ Subtype.ext (Φ.map_smul c u.1) } :
      zeroMeanSubspace w →ₗ[ℝ] (Submodule.span ℝ {Φ onesVec})ᗮ)
    ⟨fun u v huv ↦ Subtype.ext (Φ.injective (congrArg Subtype.val huv)),
     fun y ↦ ⟨⟨Φ.symm y.1, (hmem _).mpr (by simp)⟩, Subtype.ext (Φ.apply_symm_apply y.1)⟩⟩
  ).toContinuousLinearEquiv

@[simp, grind =]
theorem coe_zeroMeanEquivOrthogonal_apply (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i)
    (u : zeroMeanSubspace w) :
    ((zeroMeanEquivOrthogonal w hw_pos u :
      (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) : EuclideanSpace ℝ ι) =
      weightedL2Equiv w hw_pos u := by rfl

@[simp, grind =]
theorem coe_zeroMeanEquivOrthogonal_symm_apply (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i)
    (y : (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    (((zeroMeanEquivOrthogonal w hw_pos).symm y : zeroMeanSubspace w) : EuclideanSpace ℝ ι) =
      (weightedL2Equiv w hw_pos).symm y := by
  have h := congrArg Subtype.val ((zeroMeanEquivOrthogonal w hw_pos).apply_symm_apply y)
  rw [coe_zeroMeanEquivOrthogonal_apply] at h; exact (weightedL2Equiv w hw_pos).eq_symm_apply.mpr h

/-- For nonempty `ι` and strictly positive weights `w`, the zero-mean subspace has dimension
`Fintype.card ι - 1`. -/
theorem finrank_zeroMeanSubspace [Nonempty ι] {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) :
    Module.finrank ℝ (zeroMeanSubspace w) = Fintype.card ι - 1 := by
  set v := weightedL2Equiv w hw_pos onesVec
  have hv : v ≠ 0 := fun h ↦
    onesVec_ne_zero ((weightedL2Equiv w hw_pos).injective (h.trans (map_zero _).symm))
  have hsum := (Submodule.span ℝ {v}).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv, finrank_euclideanSpace] at hsum
  rw [(zeroMeanEquivOrthogonal w hw_pos).toLinearEquiv.finrank_eq]
  change Module.finrank ℝ ↥(Submodule.span ℝ {v})ᗮ = Fintype.card ι - 1; omega

/-- The discrete mass-conservation projection `P_h(u) = u - wMean w u • 1`. -/
def massProj (w : ι → ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ({ toFun := fun u ↦ u - wMean w u • onesVec
     map_add' := fun u v ↦ by
       simp only [wMean_eq_sum, mul_add, PiLp.add_apply, Finset.sum_add_distrib, add_smul]; abel
     map_smul' := fun c u ↦ by
       simp only [wMean_eq_sum, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub]
       have hsum : ∑ i, w i * (c * u i) = c * ∑ i, w i * u i := by
         rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
       rw [hsum, smul_smul] } : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap

theorem massProj_def (w : ι → ℝ) (u : EuclideanSpace ℝ ι) :
    massProj w u = u - wMean w u • onesVec := by rfl

@[simp, grind =]
theorem massProj_apply (w : ι → ℝ) (u : EuclideanSpace ℝ ι) :
    massProj w u = u - wMean w u • onesVec := by rfl

/-- When `∑ i, w i = 1`, `massProj w u` lies in `zeroMeanSubspace w`. -/
theorem massProj_mem_zeroMeanSubspace {w : ι → ℝ} (hw_sum : ∑ i, w i = 1)
    (u : EuclideanSpace ℝ ι) : massProj w u ∈ zeroMeanSubspace w := by
  rw [mem_zeroMeanSubspace_iff, massProj_apply, wInner_sub_right, wInner_smul_right,
    wInner_onesVec_self hw_sum, mul_one, wMean_eq_wInner_onesVec_left, sub_self]

/-- On `zeroMeanSubspace w`, `massProj w` acts as the identity. -/
theorem massProj_apply_of_mem_zeroMeanSubspace {w : ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hu : u ∈ zeroMeanSubspace w) : massProj w u = u := by
  rw [massProj_apply, (mem_zeroMeanSubspace_iff_wMean w u).mp hu, zero_smul, sub_zero]

/-- When `∑ i, w i = 1`, `massProj w` is idempotent: `massProj w (massProj w u) = massProj w u`. -/
theorem massProj_massProj {w : ι → ℝ} (hw_sum : ∑ i, w i = 1) (u : EuclideanSpace ℝ ι) :
    massProj w (massProj w u) = massProj w u :=
  massProj_apply_of_mem_zeroMeanSubspace (massProj_mem_zeroMeanSubspace hw_sum u)

/-- When `∑ i, w i = 1`, `massProj w ∘L massProj w = massProj w`. -/
theorem massProj_comp_massProj {w : ι → ℝ} (hw_sum : ∑ i, w i = 1) :
    (massProj w).comp (massProj w) = massProj w := by ext1 u; exact massProj_massProj hw_sum u

/-- When `∑ i, w i = 1`, `massProj w` annihilates `onesVec`. -/
theorem massProj_onesVec {w : ι → ℝ} (hw_sum : ∑ i, w i = 1) : massProj w onesVec = 0 := by
  rw [massProj_apply, wMean_onesVec hw_sum, one_smul, sub_self]

/-- `massProj w u = 0` iff `u = c • onesVec` for some scalar `c` (when `∑ i, w i = 1`). -/
theorem massProj_apply_eq_zero_iff {w : ι → ℝ} (hw_sum : ∑ i, w i = 1)
    (u : EuclideanSpace ℝ ι) : massProj w u = 0 ↔ ∃ c : ℝ, u = c • onesVec :=
  ⟨fun h ↦ ⟨wMean w u, sub_eq_zero.mp (by simpa [massProj_apply] using h)⟩,
   fun ⟨c, hc⟩ ↦ by rw [hc, map_smul, massProj_onesVec hw_sum, smul_zero]⟩

/-- When `∑ i, w i = 1`, the kernel of `massProj w` is `Submodule.span ℝ {onesVec}`. -/
theorem ker_massProj {w : ι → ℝ} (hw_sum : ∑ i, w i = 1) :
    LinearMap.ker (massProj w).toLinearMap = Submodule.span ℝ {onesVec} := by
  ext u
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, massProj_apply_eq_zero_iff hw_sum,
    Submodule.mem_span_singleton]
  simp [eq_comm]

/-- `massProj w` is self-adjoint with respect to `wInner w`. -/
theorem wInner_massProj_left (w : ι → ℝ) (u v : EuclideanSpace ℝ ι) :
    wInner w (massProj w u) v = wInner w u (massProj w v) := by
  simp only [massProj_apply, wInner_sub_left, wInner_sub_right, wInner_smul_left,
    wInner_smul_right, wMean_def, wInner_comm w v onesVec, mul_comm]

/-- For nonnegative weights `w` with `∑ i, w i = 1`, `massProj w` is positive semidefinite with
respect to `wInner w`. -/
theorem wInner_self_massProj_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (u : EuclideanSpace ℝ ι) : 0 ≤ wInner w u (massProj w u) := by
  calc
    0 ≤ wInner w (massProj w u) (massProj w u) := wInner_self_nonneg hw _
    _ = wInner w u (massProj w (massProj w u)) := wInner_massProj_left w u (massProj w u)
    _ = wInner w u (massProj w u) := by rw [massProj_massProj hw_sum]

/-- `massProj w` viewed as a continuous linear map into `zeroMeanSubspace w`. -/
def massProjRangeCLM (w : ι → ℝ) (hw_sum : ∑ i, w i = 1) :
    EuclideanSpace ℝ ι →L[ℝ] zeroMeanSubspace w :=
  (massProj w).codRestrict (zeroMeanSubspace w) (massProj_mem_zeroMeanSubspace hw_sum)

@[simp, grind =]
theorem coe_massProjRangeCLM_apply (w : ι → ℝ) (hw_sum : ∑ i, w i = 1)
    (u : EuclideanSpace ℝ ι) :
    ((massProjRangeCLM w hw_sum u : zeroMeanSubspace w) : EuclideanSpace ℝ ι) = massProj w u := by
  rfl

end WeightedInnerFintype

/-! ### 3. Admissible mass-conserving operators and Lemma 1 -/

section MassConservingOperator

variable {ι : Type*} [Fintype ι]

/-- An operator `A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι` is mass-conserving with
respect to weights `w` when it is `wInner w`-symmetric, `wInner w`-positive-semidefinite, and has
kernel equal to `Submodule.span ℝ {onesVec}`. -/
structure IsMassConservingOperator (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : Prop where
  /-- Symmetry with respect to `wInner w`. -/
  symm : ∀ u v, wInner w (A u) v = wInner w u (A v)
  /-- Positive semidefiniteness with respect to `wInner w`. -/
  posSemidef : ∀ u, 0 ≤ wInner w u (A u)
  /-- Kernel equal to `Submodule.span ℝ {onesVec}`. -/
  ker_eq_span_ones : LinearMap.ker A.toLinearMap = Submodule.span ℝ {onesVec}

@[grind =]
theorem isMassConservingOperator_iff (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    IsMassConservingOperator w A ↔
      (∀ u v, wInner w (A u) v = wInner w u (A v)) ∧
      (∀ u, 0 ≤ wInner w u (A u)) ∧
      LinearMap.ker A.toLinearMap = Submodule.span ℝ {onesVec} :=
  ⟨fun h ↦ ⟨h.symm, h.posSemidef, h.ker_eq_span_ones⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- The discrete mass-conservation projection `massProj w` is an admissible mass-conserving
operator when `w` is positive and sums to `1`. -/
theorem IsMassConservingOperator.massProj {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) :
    IsMassConservingOperator w (Papers.arxiv_2607_12715.massProj w) where
  symm := wInner_massProj_left w
  posSemidef := wInner_self_massProj_nonneg (fun i ↦ (hw_pos i).le) hw_sum
  ker_eq_span_ones := ker_massProj hw_sum

/-- An admissible mass-conserving operator annihilates `onesVec`. -/
theorem IsMassConservingOperator.apply_onesVec {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hA : IsMassConservingOperator w A) : A onesVec = 0 := by
  have hmem : (onesVec : EuclideanSpace ℝ ι) ∈ LinearMap.ker A.toLinearMap := by
    rw [hA.ker_eq_span_ones]; exact Submodule.mem_span_singleton_self _
  exact LinearMap.mem_ker.mp hmem

/-- For any `u`, `A u` lies in `zeroMeanSubspace w`. -/
theorem IsMassConservingOperator.apply_mem_zeroMeanSubspace {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hA : IsMassConservingOperator w A) (u : EuclideanSpace ℝ ι) :
    A u ∈ zeroMeanSubspace w := by
  rw [mem_zeroMeanSubspace_iff, ← hA.symm, hA.apply_onesVec, wInner_zero_left]

/-- For any `u`, `A (massProj w u) = A u`. -/
theorem IsMassConservingOperator.apply_massProj {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hA : IsMassConservingOperator w A) (u : EuclideanSpace ℝ ι) :
    A (Papers.arxiv_2607_12715.massProj w u) = A u := by
  rw [massProj_apply, map_sub, map_smul, hA.apply_onesVec, smul_zero, sub_zero]

/-- For strictly positive weights `w`, the range of `A` is `zeroMeanSubspace w`. -/
theorem IsMassConservingOperator.range_eq_zeroMeanSubspace {w : ι → ℝ}
    (hw_pos : ∀ i, 0 < w i) {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hA : IsMassConservingOperator w A) :
    LinearMap.range A.toLinearMap = zeroMeanSubspace w := by
  have hle : LinearMap.range A.toLinearMap ≤ zeroMeanSubspace w := by
    rintro _ ⟨u, rfl⟩; exact hA.apply_mem_zeroMeanSubspace u
  rcases isEmpty_or_nonempty ι with _ | _
  · ext u; rw [Subsingleton.elim u 0]; simp
  · refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have hdim := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
    rw [hA.ker_eq_span_ones, finrank_span_singleton (onesVec_ne_zero (ι := ι)),
      finrank_euclideanSpace] at hdim
    rw [finrank_zeroMeanSubspace hw_pos]
    have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos; omega

/-- The restriction `A₀` of an admissible operator `A` to `zeroMeanSubspace w`. -/
def restrictZeroMean (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hA : IsMassConservingOperator w A) : zeroMeanSubspace w →ₗ[ℝ] zeroMeanSubspace w :=
  A.toLinearMap.restrict fun u _ ↦ hA.apply_mem_zeroMeanSubspace u

@[simp, grind =]
theorem coe_restrictZeroMean_apply (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hA : IsMassConservingOperator w A) (u : zeroMeanSubspace w) :
    ((restrictZeroMean w A hA u : zeroMeanSubspace w) : EuclideanSpace ℝ ι) = A u := by rfl

/-- `restrictZeroMean` is symmetric with respect to `wInner w`. -/
theorem wInner_restrictZeroMean_left (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hA : IsMassConservingOperator w A) (u v : zeroMeanSubspace w) :
    wInner w (restrictZeroMean w A hA u : EuclideanSpace ℝ ι) v =
      wInner w (u : EuclideanSpace ℝ ι) (restrictZeroMean w A hA v) := hA.symm u v

/-- For strictly positive weights `w`, `restrictZeroMean` is injective. -/
theorem injective_restrictZeroMean {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hA : IsMassConservingOperator w A) :
    Function.Injective (restrictZeroMean w A hA) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have hker : (u : EuclideanSpace ℝ ι) ∈ LinearMap.ker A.toLinearMap := congrArg Subtype.val hu
  rw [hA.ker_eq_span_ones, Submodule.mem_span_singleton] at hker
  obtain ⟨c, hc⟩ := hker
  have hw0 : wInner w (u : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ ι) = 0 := by
    conv_lhs => rw [← hc]
    rw [wInner_smul_left, hc, (mem_zeroMeanSubspace_iff w u).mp u.2, mul_zero]
  exact Subtype.ext ((wInner_self_eq_zero_iff hw_pos).mp hw0)

/-- The restricted operator `A₀` bundled as a linear equivalence. -/
def zeroMeanEquiv (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hA : IsMassConservingOperator w A) :
    zeroMeanSubspace w ≃ₗ[ℝ] zeroMeanSubspace w :=
  have hinj := injective_restrictZeroMean hw_pos A hA
  LinearEquiv.ofBijective (restrictZeroMean w A hA)
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

@[simp, grind =]
theorem coe_zeroMeanEquiv_apply (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hA : IsMassConservingOperator w A) (u : zeroMeanSubspace w) :
    ((zeroMeanEquiv w A hw_pos hA u : zeroMeanSubspace w) : EuclideanSpace ℝ ι) = A u := by rfl

/-- The inverse operator `A₀⁻¹ : zeroMeanSubspace w ≃ₗ[ℝ] zeroMeanSubspace w`. -/
def zeroMeanInv (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hA : IsMassConservingOperator w A) :
    zeroMeanSubspace w ≃ₗ[ℝ] zeroMeanSubspace w :=
  (zeroMeanEquiv w A hw_pos hA).symm

@[simp, grind =]
theorem zeroMeanInv_zeroMeanEquiv (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hA : IsMassConservingOperator w A) (u : zeroMeanSubspace w) :
    zeroMeanInv w A hw_pos hA (zeroMeanEquiv w A hw_pos hA u) = u :=
  (zeroMeanEquiv w A hw_pos hA).symm_apply_apply u

@[simp, grind =]
theorem zeroMeanEquiv_zeroMeanInv (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hA : IsMassConservingOperator w A) (v : zeroMeanSubspace w) :
    zeroMeanEquiv w A hw_pos hA (zeroMeanInv w A hw_pos hA v) = v :=
  (zeroMeanEquiv w A hw_pos hA).apply_symm_apply v

theorem apply_zeroMeanInv_apply (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hA : IsMassConservingOperator w A) (v : zeroMeanSubspace w) :
    A (zeroMeanInv w A hw_pos hA v) = v :=
  congrArg Subtype.val (zeroMeanEquiv_zeroMeanInv w A hw_pos hA v)

/-- `restrictZeroMean` is strictly positive definite on `zeroMeanSubspace w` wrt `wInner w`. -/
theorem wInner_self_restrictZeroMean_pos {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hA : IsMassConservingOperator w A)
    {u : zeroMeanSubspace w} (hu : u ≠ 0) :
    0 < wInner w (u : EuclideanSpace ℝ ι) (restrictZeroMean w A hA u) := by
  refine (hA.posSemidef u).lt_of_ne ?_
  intro h0
  let Φ := weightedL2Equiv w hw_pos
  let T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    (Φ.toContinuousLinearMap.comp (A.comp Φ.symm.toContinuousLinearMap)).toLinearMap
  have hTsymm : T.IsSymmetric := fun x y ↦ by
    change ⟪Φ (A (Φ.symm x)), y⟫_ℝ = ⟪x, Φ (A (Φ.symm y))⟫_ℝ
    conv_lhs => rw [← Φ.apply_symm_apply y]
    conv_rhs => rw [← Φ.apply_symm_apply x]
    rw [inner_weightedL2Equiv, inner_weightedL2Equiv]; exact hA.symm (Φ.symm x) (Φ.symm y)
  have hTpos : T.IsPositive := ⟨hTsymm, fun x ↦ by
    change 0 ≤ RCLike.re ⟪Φ (A (Φ.symm x)), x⟫_ℝ; rw [RCLike.re_to_real]
    calc
      0 ≤ wInner w (Φ.symm x) (A (Φ.symm x)) := hA.posSemidef (Φ.symm x)
      _ = wInner w (A (Φ.symm x)) (Φ.symm x) := (hA.symm _ _).symm
      _ = ⟪Φ (A (Φ.symm x)), Φ (Φ.symm x)⟫_ℝ := (inner_weightedL2Equiv w hw_pos _ _).symm
      _ = ⟪Φ (A (Φ.symm x)), x⟫_ℝ := by rw [Φ.apply_symm_apply]⟩
  have hsqrt0 : ‖hTpos.sqrt (Φ u)‖ ^ 2 = 0 := by
    rw [hTpos.norm_sqrt_apply_sq, RCLike.re_to_real]
    change ⟪Φ (A (Φ.symm (Φ u))), Φ u⟫_ℝ = 0
    rw [Φ.symm_apply_apply, inner_weightedL2Equiv, wInner_comm]; exact h0.symm
  have hsqrt_eq : hTpos.sqrt (Φ u) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsqrt0)
  have hTu : T (Φ u) = 0 := by rw [← hTpos.sqrt_sq, LinearMap.comp_apply, hsqrt_eq, map_zero]
  have hPhiAu : Φ (A u) = 0 := by simpa [T] using hTu
  exact hu (injective_restrictZeroMean hw_pos A hA
    (Subtype.ext (by simpa using Φ.injective (hPhiAu.trans (map_zero Φ).symm))))

/-- `zeroMeanInv` is symmetric with respect to `wInner w`. -/
theorem wInner_zeroMeanInv_left {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hA : IsMassConservingOperator w A)
    (u v : zeroMeanSubspace w) :
    wInner w (zeroMeanInv w A hw_pos hA u : EuclideanSpace ℝ ι) v =
      wInner w (u : EuclideanSpace ℝ ι) (zeroMeanInv w A hw_pos hA v) := by
  let u' := zeroMeanInv w A hw_pos hA u; let v' := zeroMeanInv w A hw_pos hA v
  calc
    wInner w (u' : EuclideanSpace ℝ ι) v
      = wInner w (u' : EuclideanSpace ℝ ι) (restrictZeroMean w A hA v') := by
          rw [show (restrictZeroMean w A hA v' : EuclideanSpace ℝ ι) =
            (zeroMeanEquiv w A hw_pos hA v' : EuclideanSpace ℝ ι) from rfl,
            zeroMeanEquiv_zeroMeanInv]
    _ = wInner w (restrictZeroMean w A hA u' : EuclideanSpace ℝ ι) v' :=
          (wInner_restrictZeroMean_left w A hA u' v').symm
    _ = wInner w (u : EuclideanSpace ℝ ι) v' := by
          rw [show (restrictZeroMean w A hA u' : EuclideanSpace ℝ ι) =
            (zeroMeanEquiv w A hw_pos hA u' : EuclideanSpace ℝ ι) from rfl,
            zeroMeanEquiv_zeroMeanInv]

/-- `zeroMeanInv` is strictly positive definite on `zeroMeanSubspace w` wrt `wInner w`. -/
theorem wInner_self_zeroMeanInv_pos {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hA : IsMassConservingOperator w A)
    {v : zeroMeanSubspace w} (hv : v ≠ 0) :
    0 < wInner w (v : EuclideanSpace ℝ ι) (zeroMeanInv w A hw_pos hA v) := by
  let u := zeroMeanInv w A hw_pos hA v
  have hu : u ≠ 0 := fun h0 ↦ hv <| by
    rw [← zeroMeanEquiv_zeroMeanInv w A hw_pos hA v]; simp [u, h0]
  have hpos := wInner_self_restrictZeroMean_pos hw_pos A hA hu
  rw [show (restrictZeroMean w A hA u : EuclideanSpace ℝ ι) =
    (zeroMeanEquiv w A hw_pos hA u : EuclideanSpace ℝ ι) from rfl,
    zeroMeanEquiv_zeroMeanInv] at hpos
  rwa [wInner_comm] at hpos

/-- The ambient pseudoinverse extension `A₀⁻¹ ∘ P_h` on `EuclideanSpace ℝ ι`. -/
def zeroMeanInvExt (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (zeroMeanSubspace w).subtypeL.comp
    ((zeroMeanInv w A hw_pos hA).toLinearMap.toContinuousLinearMap.comp
      (massProjRangeCLM w hw_sum))

section ZeroMeanInvExtAPI
variable (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)

@[simp, grind =]
theorem zeroMeanInvExt_apply (u : EuclideanSpace ℝ ι) :
    zeroMeanInvExt w A hw_pos hw_sum hA u =
      (zeroMeanInv w A hw_pos hA (massProjRangeCLM w hw_sum u) : EuclideanSpace ℝ ι) := by rfl

theorem zeroMeanInvExt_mem_zeroMeanSubspace (u : EuclideanSpace ℝ ι) :
    zeroMeanInvExt w A hw_pos hw_sum hA u ∈ zeroMeanSubspace w :=
  (zeroMeanInv w A hw_pos hA (massProjRangeCLM w hw_sum u)).2

/-- On `zeroMeanSubspace w`, `zeroMeanInvExt` agrees with `zeroMeanInv`. -/
theorem zeroMeanInvExt_apply_of_mem_zeroMeanSubspace {v : EuclideanSpace ℝ ι}
    (hv : v ∈ zeroMeanSubspace w) :
    zeroMeanInvExt w A hw_pos hw_sum hA v =
      (zeroMeanInv w A hw_pos hA ⟨v, hv⟩ : EuclideanSpace ℝ ι) := by
  rw [zeroMeanInvExt_apply]
  exact congrArg (fun x ↦ (zeroMeanInv w A hw_pos hA x : EuclideanSpace ℝ ι))
    (Subtype.ext (massProj_apply_of_mem_zeroMeanSubspace hv))

/-- Left inverse identity on the ambient space: `zeroMeanInvExt ∘L A = massProj w`. -/
theorem zeroMeanInvExt_comp_left :
    (zeroMeanInvExt w A hw_pos hw_sum hA).comp A = massProj w := by
  ext1 u; rw [ContinuousLinearMap.comp_apply, zeroMeanInvExt_apply]
  have hproj : massProjRangeCLM w hw_sum (A u) =
      zeroMeanEquiv w A hw_pos hA (massProjRangeCLM w hw_sum u) := by
    ext1
    rw [coe_massProjRangeCLM_apply, massProj_apply_of_mem_zeroMeanSubspace
      (hA.apply_mem_zeroMeanSubspace u), coe_zeroMeanEquiv_apply, coe_massProjRangeCLM_apply,
      hA.apply_massProj]
  rw [hproj, zeroMeanInv_zeroMeanEquiv, coe_massProjRangeCLM_apply]

/-- Right inverse identity on the ambient space: `A ∘L zeroMeanInvExt = massProj w`. -/
theorem comp_zeroMeanInvExt_right :
    A.comp (zeroMeanInvExt w A hw_pos hw_sum hA) = massProj w := by
  ext1 u
  rw [ContinuousLinearMap.comp_apply, zeroMeanInvExt_apply,
    apply_zeroMeanInv_apply, coe_massProjRangeCLM_apply]

/-- Right inverse identity on `zeroMeanSubspace w`: `A (zeroMeanInvExt v) = v` for
`v ∈ zeroMeanSubspace w`. -/
theorem apply_zeroMeanInvExt_of_mem {v : EuclideanSpace ℝ ι} (hv : v ∈ zeroMeanSubspace w) :
    A (zeroMeanInvExt w A hw_pos hw_sum hA v) = v := by
  have h := congrArg (fun T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι ↦ T v)
    (comp_zeroMeanInvExt_right w A hw_pos hw_sum hA)
  simpa [massProj_apply_of_mem_zeroMeanSubspace hv] using h

/-- `zeroMeanInvExt` is self-adjoint with respect to `wInner w`. -/
theorem wInner_zeroMeanInvExt_left (u v : EuclideanSpace ℝ ι) :
    wInner w (zeroMeanInvExt w A hw_pos hw_sum hA u) v =
      wInner w u (zeroMeanInvExt w A hw_pos hw_sum hA v) := by
  have hPu : wInner w (zeroMeanInvExt w A hw_pos hw_sum hA u) v =
      wInner w (zeroMeanInvExt w A hw_pos hw_sum hA u) (massProj w v) := by
    rw [← wInner_massProj_left, massProj_apply_of_mem_zeroMeanSubspace
      (zeroMeanInvExt_mem_zeroMeanSubspace w A hw_pos hw_sum hA u)]
  have hPv : wInner w u (zeroMeanInvExt w A hw_pos hw_sum hA v) =
      wInner w (massProj w u) (zeroMeanInvExt w A hw_pos hw_sum hA v) := by
    rw [wInner_massProj_left, massProj_apply_of_mem_zeroMeanSubspace
      (zeroMeanInvExt_mem_zeroMeanSubspace w A hw_pos hw_sum hA v)]
  rw [hPu, hPv]
  exact wInner_zeroMeanInv_left hw_pos A hA (massProjRangeCLM w hw_sum u)
    (massProjRangeCLM w hw_sum v)

end ZeroMeanInvExtAPI

/-- For `A = massProj w`, its pseudoinverse extension `zeroMeanInvExt` is `massProj w` itself. -/
theorem zeroMeanInvExt_massProj {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) :
    zeroMeanInvExt w (massProj w) hw_pos hw_sum
      (IsMassConservingOperator.massProj hw_pos hw_sum) = massProj w := by
  ext1 u; rw [zeroMeanInvExt_apply]
  have hid : zeroMeanEquiv w (massProj w) hw_pos
      (IsMassConservingOperator.massProj hw_pos hw_sum)
      (massProjRangeCLM w hw_sum u) = massProjRangeCLM w hw_sum u := by
    ext1; rw [coe_zeroMeanEquiv_apply, coe_massProjRangeCLM_apply, massProj_massProj hw_sum]
  have hinv := congrArg (fun x ↦ (zeroMeanInv w (massProj w) hw_pos
    (IsMassConservingOperator.massProj hw_pos hw_sum) x : EuclideanSpace ℝ ι)) hid.symm
  simpa using hinv

end MassConservingOperator

/-! ### 4. Induced inner product, induced gradient and Hessian, and Lemma 2 -/

section InducedMetric

variable {ι : Type*} [Fintype ι]

/-- The induced `A`-inner product `⟨u, v⟩_A = ⟨u, A₀⁻¹ P_h v⟩_w` on `EuclideanSpace ℝ ι`. -/
def aInner (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (u v : EuclideanSpace ℝ ι) : ℝ :=
  wInner w u (zeroMeanInvExt w A hw_pos hw_sum hA v)

section AInnerAPI
variable (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)

theorem aInner_def (u v : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA u v = wInner w u (zeroMeanInvExt w A hw_pos hw_sum hA v) := by rfl

/-- On `zeroMeanSubspace w`, `aInner` agrees with `wInner w u (A₀⁻¹ v)`. -/
theorem aInner_eq_wInner_zeroMeanInv {u v : EuclideanSpace ℝ ι} (hv : v ∈ zeroMeanSubspace w) :
    aInner w A hw_pos hw_sum hA u v =
      wInner w u (zeroMeanInv w A hw_pos hA ⟨v, hv⟩ : zeroMeanSubspace w) := by
  rw [aInner_def, zeroMeanInvExt_apply_of_mem_zeroMeanSubspace w A hw_pos hw_sum hA hv]

/-- `aInner` is symmetric in its two vector arguments. -/
theorem aInner_comm (u v : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA u v = aInner w A hw_pos hw_sum hA v u := by
  rw [aInner_def, aInner_def, ← wInner_zeroMeanInvExt_left, wInner_comm]

@[simp, grind =]
theorem aInner_zero_left (v : EuclideanSpace ℝ ι) : aInner w A hw_pos hw_sum hA 0 v = 0 := by
  simp [aInner_def]

@[simp, grind =]
theorem aInner_zero_right (u : EuclideanSpace ℝ ι) : aInner w A hw_pos hw_sum hA u 0 = 0 := by
  simp [aInner_def]

theorem aInner_add_left (u₁ u₂ v : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA (u₁ + u₂) v =
      aInner w A hw_pos hw_sum hA u₁ v + aInner w A hw_pos hw_sum hA u₂ v := by
  simp only [aInner_def, wInner_add_left]

theorem aInner_add_right (u v₁ v₂ : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA u (v₁ + v₂) =
      aInner w A hw_pos hw_sum hA u v₁ + aInner w A hw_pos hw_sum hA u v₂ := by
  simp only [aInner_def, map_add, wInner_add_right]

theorem aInner_sub_left (u₁ u₂ v : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA (u₁ - u₂) v =
      aInner w A hw_pos hw_sum hA u₁ v - aInner w A hw_pos hw_sum hA u₂ v := by
  simp only [aInner_def, wInner_sub_left]

theorem aInner_sub_right (u v₁ v₂ : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA u (v₁ - v₂) =
      aInner w A hw_pos hw_sum hA u v₁ - aInner w A hw_pos hw_sum hA u v₂ := by
  simp only [aInner_def, map_sub, wInner_sub_right]

theorem aInner_smul_left (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA (c • u) v = c * aInner w A hw_pos hw_sum hA u v := by
  simp only [aInner_def, wInner_smul_left]

theorem aInner_smul_right (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA u (c • v) = c * aInner w A hw_pos hw_sum hA u v := by
  simp only [aInner_def, map_smul, wInner_smul_right]

end AInnerAPI

/-- `aInner` is positive definite on `zeroMeanSubspace w`. -/
theorem aInner_self_pos {w : ι → ℝ} {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {v : EuclideanSpace ℝ ι} (hv_mem : v ∈ zeroMeanSubspace w) (hv_ne : v ≠ 0) :
    0 < aInner w A hw_pos hw_sum hA v v := by
  rw [aInner_eq_wInner_zeroMeanInv w A hw_pos hw_sum hA hv_mem]
  exact wInner_self_zeroMeanInv_pos hw_pos A hA (v := ⟨v, hv_mem⟩)
    (fun h ↦ hv_ne (congrArg Subtype.val h))

/-- `aInner` is nonnegative everywhere on `EuclideanSpace ℝ ι`. -/
theorem aInner_self_nonneg {w : ι → ℝ} {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (u : EuclideanSpace ℝ ι) : 0 ≤ aInner w A hw_pos hw_sum hA u u := by
  have hm : massProjRangeCLM w hw_sum (massProj w u) = massProjRangeCLM w hw_sum u :=
    Subtype.ext (massProj_massProj hw_sum u)
  let z : EuclideanSpace ℝ ι := zeroMeanInv w A hw_pos hA (massProjRangeCLM w hw_sum u)
  have hz : massProj w z = z := massProj_apply_of_mem_zeroMeanSubspace (Subtype.coe_prop _)
  have hP : aInner w A hw_pos hw_sum hA u u =
      aInner w A hw_pos hw_sum hA (massProj w u) (massProj w u) := by
    calc
      aInner w A hw_pos hw_sum hA u u = wInner w u z := rfl
      _ = wInner w u (massProj w z) := by rw [hz]
      _ = wInner w (massProj w u) z := (wInner_massProj_left w u z).symm
      _ = aInner w A hw_pos hw_sum hA (massProj w u) (massProj w u) := by
            rw [aInner_def, zeroMeanInvExt_apply, hm]
  rw [hP]; by_cases h0 : massProj w u = 0
  · simp [h0]
  · exact (aInner_self_pos hw_pos hw_sum hA (massProj_mem_zeroMeanSubspace hw_sum u) h0).le

/-- On `zeroMeanSubspace w`, the inner product induced by `massProj w` coincides with `wInner w`. -/
theorem aInner_massProj_eq_wInner {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (u v : EuclideanSpace ℝ ι) :
    aInner w (massProj w) hw_pos hw_sum
      (IsMassConservingOperator.massProj hw_pos hw_sum) u v = wInner w u (massProj w v) := by
  rw [aInner_def, zeroMeanInvExt_massProj]

/-- For `v ∈ zeroMeanSubspace w`, `aInner` induced by `massProj w` coincides with `wInner w`. -/
theorem aInner_massProj_eq_wInner_of_mem {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (u : EuclideanSpace ℝ ι) {v : EuclideanSpace ℝ ι}
    (hv : v ∈ zeroMeanSubspace w) :
    aInner w (massProj w) hw_pos hw_sum
      (IsMassConservingOperator.massProj hw_pos hw_sum) u v = wInner w u v := by
  rw [aInner_massProj_eq_wInner, massProj_apply_of_mem_zeroMeanSubspace hv]

private def aMetricGramLM (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hA : IsMassConservingOperator w A) :
    (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ →ₗ[ℝ]
      (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ :=
  (zeroMeanEquivOrthogonal w hw_pos).toLinearMap.comp
    ((zeroMeanInv w A hw_pos hA).toLinearMap.comp
      (zeroMeanEquivOrthogonal w hw_pos).symm.toLinearMap)

private theorem aMetricGramLM_inner (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (x y : (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ) :
    ⟪aMetricGramLM w A hw_pos hA x, y⟫_ℝ =
      aInner w A hw_pos hw_sum hA ((zeroMeanEquivOrthogonal w hw_pos).symm x : EuclideanSpace ℝ ι)
        ((zeroMeanEquivOrthogonal w hw_pos).symm y : EuclideanSpace ℝ ι) := by
  let Φ₀ := zeroMeanEquivOrthogonal w hw_pos
  have hy : (y : EuclideanSpace ℝ ι) =
      weightedL2Equiv w hw_pos ((Φ₀.symm y : zeroMeanSubspace w) : EuclideanSpace ℝ ι) := by
    rw [← coe_zeroMeanEquivOrthogonal_apply w hw_pos (Φ₀.symm y), Φ₀.apply_symm_apply]
  calc
    ⟪aMetricGramLM w A hw_pos hA x, y⟫_ℝ
      = ⟪weightedL2Equiv w hw_pos (zeroMeanInv w A hw_pos hA (Φ₀.symm x)),
          weightedL2Equiv w hw_pos (Φ₀.symm y)⟫_ℝ := by
          change ⟪(Φ₀ (zeroMeanInv w A hw_pos hA (Φ₀.symm x)) : EuclideanSpace ℝ ι),
            (y : EuclideanSpace ℝ ι)⟫_ℝ = _
          rw [coe_zeroMeanEquivOrthogonal_apply, ← hy]
    _ = wInner w (zeroMeanInv w A hw_pos hA (Φ₀.symm x) : EuclideanSpace ℝ ι) (Φ₀.symm y) :=
          inner_weightedL2Equiv w hw_pos _ _
    _ = wInner w (Φ₀.symm x : EuclideanSpace ℝ ι) (zeroMeanInv w A hw_pos hA (Φ₀.symm y)) :=
          wInner_zeroMeanInv_left hw_pos A hA (Φ₀.symm x) (Φ₀.symm y)
    _ = aInner w A hw_pos hw_sum hA (Φ₀.symm x : EuclideanSpace ℝ ι)
          (Φ₀.symm y : EuclideanSpace ℝ ι) := by
          rw [aInner_def, zeroMeanInvExt_apply_of_mem_zeroMeanSubspace w A hw_pos hw_sum hA
            (Φ₀.symm y).2]

private theorem aMetricGramLM_isPositive (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) :
    (aMetricGramLM w A hw_pos hA).IsPositive :=
  ⟨fun x y ↦ by
    rw [aMetricGramLM_inner w A hw_pos hw_sum hA, real_inner_comm,
      aMetricGramLM_inner w A hw_pos hw_sum hA, aInner_comm],
   fun x ↦ by
    rw [RCLike.re_to_real, aMetricGramLM_inner w A hw_pos hw_sum hA]
    exact aInner_self_nonneg hw_pos hw_sum hA _⟩

/-- The metric-change linear equivalence from `(zeroMeanSubspace w, aInner)` onto the orthogonal
complement `(span {weightedL2Equiv w hw_pos onesVec})ᗮ` with its standard Euclidean inner product,
built via the positive square root of the transported SPD operator `A₀⁻¹`. -/
def aMetricIso (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A) :
    zeroMeanSubspace w ≃L[ℝ] (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ :=
  let Φ₀ := zeroMeanEquivOrthogonal w hw_pos
  let hB := aMetricGramLM_isPositive w A hw_pos hw_sum hA
  have hS_inj : Function.Injective hB.sqrt := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : ‖hB.sqrt x‖ ^ 2 = 0 := by rw [hx, norm_zero]; norm_num
    rw [hB.norm_sqrt_apply_sq, RCLike.re_to_real, aMetricGramLM_inner w A hw_pos hw_sum hA] at h0
    by_contra hx0
    have hy0 : (Φ₀.symm x : EuclideanSpace ℝ ι) ≠ 0 := fun hy ↦
      hx0 (Φ₀.symm.injective (Subtype.ext (by simpa using hy)))
    exact (aInner_self_pos hw_pos hw_sum hA (Φ₀.symm x).2 hy0).ne' h0
  let S_equiv : (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ ≃L[ℝ]
      (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ :=
    (LinearEquiv.ofBijective hB.sqrt
      ⟨hS_inj, LinearMap.injective_iff_surjective.mp hS_inj⟩).toContinuousLinearEquiv
  Φ₀.trans S_equiv

/-- `aMetricIso` is an isometry from `(zeroMeanSubspace w, aInner)` to
`(span {weightedL2Equiv w hw_pos onesVec})ᗮ`. -/
theorem inner_aMetricIso_apply (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (u v : zeroMeanSubspace w) :
    ⟪aMetricIso w A hw_pos hw_sum hA u, aMetricIso w A hw_pos hw_sum hA v⟫_ℝ =
      aInner w A hw_pos hw_sum hA u v := by
  let Φ₀ := zeroMeanEquivOrthogonal w hw_pos
  let hB := aMetricGramLM_isPositive w A hw_pos hw_sum hA
  change ⟪hB.sqrt (Φ₀ u), hB.sqrt (Φ₀ v)⟫_ℝ = _
  rw [← hB.sqrt_isSymmetric, ← LinearMap.comp_apply, hB.sqrt_sq,
    aMetricGramLM_inner w A hw_pos hw_sum hA, Φ₀.symm_apply_apply, Φ₀.symm_apply_apply]

end InducedMetric

section InducedCalculus

/-- The `w`-weighted gradient `∇ F(u)` characterized by `wInner w (wGrad w F u) ψ = fderiv ℝ F u ψ`
for strictly positive weights `w`. -/
def wGrad {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ fderiv ℝ F u (EuclideanSpace.single i 1) / w i

theorem wGrad_def {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) :
    wGrad w F u = WithLp.toLp 2 fun i ↦ fderiv ℝ F u (EuclideanSpace.single i 1) / w i := by rfl

@[simp, grind =]
theorem wGrad_apply {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) (i : ι) :
    wGrad w F u i = fderiv ℝ F u (EuclideanSpace.single i 1) / w i := by rfl

/-- The `w`-weighted Hessian `∇² F(u)` as a continuous linear endomorphism characterized by
`wInner w (wHessian w F u ψ₁) ψ₂ = fderiv ℝ (fderiv ℝ F) u ψ₁ ψ₂`. -/
def wHessian {ι : Type*} [Finite ι] [DecidableEq ι] (w : ι → ℝ) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  let : Fintype ι := Fintype.ofFinite ι
  ({ toFun := fun ψ ↦
       WithLp.toLp 2 fun i ↦ fderiv ℝ (fderiv ℝ F) u ψ (EuclideanSpace.single i 1) / w i
     map_add' := fun ψ₁ ψ₂ ↦ by ext i; simp [add_div]
     map_smul' := fun c ψ ↦ by ext i; simp [mul_div_assoc] } :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap

theorem wHessian_def {ι : Type*} [Finite ι] [DecidableEq ι] (w : ι → ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (u ψ : EuclideanSpace ℝ ι) :
    wHessian w F u ψ =
      WithLp.toLp 2 fun i ↦ fderiv ℝ (fderiv ℝ F) u ψ (EuclideanSpace.single i 1) / w i := by
  simp [wHessian]

@[simp, grind =]
theorem wHessian_apply_apply {ι : Type*} [Finite ι] [DecidableEq ι] (w : ι → ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (u ψ₁ : EuclideanSpace ℝ ι) (i : ι) :
    wHessian w F u ψ₁ i = fderiv ℝ (fderiv ℝ F) u ψ₁ (EuclideanSpace.single i 1) / w i := by
  simp [wHessian]

/-- The `A`-induced gradient `∇_A F(u) = A (wGrad w F u)`. -/
def aGrad {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := A (wGrad w F u)

theorem aGrad_def {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) : aGrad w A F u = A (wGrad w F u) := by rfl

@[simp, grind =]
theorem aGrad_apply {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) : aGrad w A F u = A (wGrad w F u) := by rfl

/-- The `A`-induced Hessian `∇²_A F(u) = A ∘L wHessian w F u`. -/
def aHessian {ι : Type*} [Finite ι] [DecidableEq ι] (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  A.comp (wHessian w F u)

theorem aHessian_def {ι : Type*} [Finite ι] [DecidableEq ι] (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) : aHessian w A F u = A.comp (wHessian w F u) := by rfl

@[simp, grind =]
theorem aHessian_apply {ι : Type*} [Finite ι] [DecidableEq ι] (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (F : EuclideanSpace ℝ ι → ℝ)
    (u ψ : EuclideanSpace ℝ ι) : aHessian w A F u ψ = A (wHessian w F u ψ) := by rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For strictly positive weights `w`, `wInner w (wGrad w F u) ψ = fderiv ℝ F u ψ`. -/
theorem wInner_wGrad_eq_fderiv {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (F : EuclideanSpace ℝ ι → ℝ) (u ψ : EuclideanSpace ℝ ι) :
    wInner w (wGrad w F u) ψ = fderiv ℝ F u ψ := by
  have hrepr : ψ = ∑ i, ψ i • (EuclideanSpace.single i (1 : ℝ)) := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using
      ((EuclideanSpace.basisFun ι ℝ).sum_repr' ψ).symm
  rw [wInner_def]; conv_rhs => rw [hrepr, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wGrad_apply, map_smul, smul_eq_mul, mul_div_cancel₀ _ (hw_pos i).ne']; ring

/-- Along `ψ`, `t ↦ F (u + t • ψ)` has derivative `wInner w (wGrad w F u) ψ` at `t = 0`. -/
theorem hasDerivAt_add_smul_wGrad {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    {F : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hF : DifferentiableAt ℝ F u) (ψ : EuclideanSpace ℝ ι) :
    HasDerivAt (fun t : ℝ ↦ F (u + t • ψ)) (wInner w (wGrad w F u) ψ) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • ψ) ψ 0 :=
    (hasDerivAt_const_add_iff u).mpr (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const ψ)
  have hF0 : HasFDerivAt F (fderiv ℝ F u) (u + (0 : ℝ) • ψ) := by simpa using hF.hasFDerivAt
  simpa only [Function.comp_def, wInner_wGrad_eq_fderiv hw_pos] using
    hF0.comp_hasDerivAt (0 : ℝ) hline

/-- Directional difference-quotient limit formula for `wGrad`. -/
theorem tendsto_wGrad_limit {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    {F : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hF : DifferentiableAt ℝ F u) (ψ : EuclideanSpace ℝ ι) :
    Tendsto (fun ε : ℝ ↦ (F (u + ε • ψ) - F u) / ε) (𝓝[≠] 0)
      (𝓝 (wInner w (wGrad w F u) ψ)) := by
  have hd := (hasDerivAt_add_smul_wGrad hw_pos hF ψ).tendsto_slope_zero
  simpa [slope_def_field, div_eq_inv_mul] using hd

/-- For strictly positive weights `w`, `wInner w (wHessian w F u ψ₁) ψ₂` equals
`fderiv ℝ (fderiv ℝ F) u ψ₁ ψ₂`. -/
theorem wInner_wHessian_eq_sndFDeriv {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (F : EuclideanSpace ℝ ι → ℝ) (u ψ₁ ψ₂ : EuclideanSpace ℝ ι) :
    wInner w (wHessian w F u ψ₁) ψ₂ = fderiv ℝ (fderiv ℝ F) u ψ₁ ψ₂ := by
  have hrepr : ψ₂ = ∑ i, ψ₂ i • (EuclideanSpace.single i (1 : ℝ)) := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using
      ((EuclideanSpace.basisFun ι ℝ).sum_repr' ψ₂).symm
  rw [wInner_def]; conv_rhs => rw [hrepr, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wHessian_apply_apply, map_smul, smul_eq_mul, mul_div_cancel₀ _ (hw_pos i).ne']; ring

/-- When `F` is `C²` at `u`, `wHessian w F u` is symmetric with respect to `wInner w`. -/
theorem wInner_wHessian_symm {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    {F : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ 2 F u)
    (ψ₁ ψ₂ : EuclideanSpace ℝ ι) :
    wInner w (wHessian w F u ψ₁) ψ₂ = wInner w ψ₁ (wHessian w F u ψ₂) := by
  rw [wInner_wHessian_eq_sndFDeriv hw_pos, wInner_comm,
    wInner_wHessian_eq_sndFDeriv hw_pos, hF.isSymmSndFDerivAt (by simp) ψ₁ ψ₂]

/-- When `F` is `C²` at `u`, the Fréchet derivative of `wGrad w F` at `u` is `wHessian w F u`. -/
theorem hasFDerivAt_wGrad (w : ι → ℝ) {F : EuclideanSpace ℝ ι → ℝ}
    {u : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ 2 F u) :
    HasFDerivAt (wGrad w F) (wHessian w F u) u := by
  let L : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    ({ toFun := fun α ↦ WithLp.toLp 2 fun i ↦ α (EuclideanSpace.single i 1) / w i
       map_add' := fun α β ↦ by ext i; simp [add_div]
       map_smul' := fun c α ↦ by ext i; simp [mul_div_assoc] } :
      (EuclideanSpace ℝ ι →L[ℝ] ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap
  have heq : L.comp (fderiv ℝ (fderiv ℝ F) u) = wHessian w F u := by ext1 ψ; simp [L, wHessian]
  rw [← heq]
  exact L.hasFDerivAt.comp u (hF.hasFDerivAt_fderiv le_rfl)

/-- For any admissible operator `A`, `aGrad w A F u` lies in `zeroMeanSubspace w`. -/
theorem aGrad_mem_zeroMeanSubspace {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    aGrad w A F u ∈ zeroMeanSubspace w := hA.apply_mem_zeroMeanSubspace _

/-- For any admissible operator `A`, `aHessian w A F u ψ` lies in `zeroMeanSubspace w`. -/
theorem aHessian_mem_zeroMeanSubspace {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (u ψ : EuclideanSpace ℝ ι) :
    aHessian w A F u ψ ∈ zeroMeanSubspace w := hA.apply_mem_zeroMeanSubspace _

/-- Steady-state characterization: `aGrad w A F u = 0` iff `wGrad w F u` is a constant vector. -/
theorem aGrad_eq_zero_iff_wGrad_eq_const {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    aGrad w A F u = 0 ↔ ∃ c : ℝ, wGrad w F u = c • onesVec := by
  have hmem : wGrad w F u ∈ LinearMap.ker A.toLinearMap ↔ aGrad w A F u = 0 := Iff.rfl
  rw [← hmem, hA.ker_eq_span_ones, Submodule.mem_span_singleton]; simp [eq_comm]

/-- Steady-state characterization: `aGrad w A F u = 0` iff `massProj w (wGrad w F u) = 0`. -/
theorem aGrad_eq_zero_iff_massProj_wGrad_eq_zero {w : ι → ℝ} (hw_sum : ∑ i, w i = 1)
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    aGrad w A F u = 0 ↔ massProj w (wGrad w F u) = 0 := by
  rw [aGrad_eq_zero_iff_wGrad_eq_const hA, massProj_apply_eq_zero_iff hw_sum]

/-- When `F` is `C²` at `u`, the Fréchet derivative of `aGrad w A F` at `u` is
`aHessian w A F u`. -/
theorem hasFDerivAt_aGrad (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    {F : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ 2 F u) :
    HasFDerivAt (aGrad w A F) (aHessian w A F u) u :=
  A.hasFDerivAt.comp u (hasFDerivAt_wGrad w hF)

section InducedOperatorTheory
variable {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
  {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : IsMassConservingOperator w A)

/-- For `ψ ∈ zeroMeanSubspace w`, `aInner ... (aGrad w A F u) ψ = fderiv ℝ F u ψ`. -/
theorem aInner_aGrad_eq_fderiv (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ∈ zeroMeanSubspace w) :
    aInner w A hw_pos hw_sum hA (aGrad w A F u) ψ = fderiv ℝ F u ψ := by
  rw [aInner_def, aGrad_apply, hA.symm, apply_zeroMeanInvExt_of_mem w A hw_pos hw_sum hA hψ,
    wInner_wGrad_eq_fderiv hw_pos]

/-- Along `ψ ∈ zeroMeanSubspace w`, `t ↦ F (u + t • ψ)` has derivative `⟨∇_A F(u), ψ⟩_A` at
`t = 0`. -/
theorem hasDerivAt_add_smul_aGrad {F : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hF : DifferentiableAt ℝ F u) {ψ : EuclideanSpace ℝ ι} (hψ : ψ ∈ zeroMeanSubspace w) :
    HasDerivAt (fun t : ℝ ↦ F (u + t • ψ))
      (aInner w A hw_pos hw_sum hA (aGrad w A F u) ψ) 0 := by
  rw [aInner_aGrad_eq_fderiv hw_pos hw_sum hA F u hψ, ← wInner_wGrad_eq_fderiv hw_pos]
  exact hasDerivAt_add_smul_wGrad hw_pos hF ψ

/-- Directional limit characterization of `aGrad`:
`lim_{ε → 0} (F (u + ε • ψ) - F u) / ε = ⟨∇_A F(u), ψ⟩_A` for `ψ ∈ zeroMeanSubspace w`. -/
theorem tendsto_aGrad_limit {F : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hF : DifferentiableAt ℝ F u) {ψ : EuclideanSpace ℝ ι} (hψ : ψ ∈ zeroMeanSubspace w) :
    Tendsto (fun ε : ℝ ↦ (F (u + ε • ψ) - F u) / ε) (𝓝[≠] 0)
      (𝓝 (aInner w A hw_pos hw_sum hA (aGrad w A F u) ψ)) := by
  have hd := (hasDerivAt_add_smul_aGrad hw_pos hw_sum hA hF hψ).tendsto_slope_zero
  simpa [slope_def_field, div_eq_inv_mul] using hd

/-- For `ψ₁, ψ₂ ∈ zeroMeanSubspace w`,
`⟨aHessian w A F u ψ₁, ψ₂⟩_A = fderiv ℝ (fderiv ℝ F) u ψ₁ ψ₂`. -/
theorem aInner_aHessian_eq_sndFDeriv (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι)
    (ψ₁ : EuclideanSpace ℝ ι) {ψ₂ : EuclideanSpace ℝ ι} (hψ₂ : ψ₂ ∈ zeroMeanSubspace w) :
    aInner w A hw_pos hw_sum hA (aHessian w A F u ψ₁) ψ₂ = fderiv ℝ (fderiv ℝ F) u ψ₁ ψ₂ := by
  rw [aInner_def, aHessian_apply, hA.symm, apply_zeroMeanInvExt_of_mem w A hw_pos hw_sum hA hψ₂,
    wInner_wHessian_eq_sndFDeriv hw_pos]

/-- When `F` is `C²` at `u`, `aHessian w A F u` is self-adjoint on `zeroMeanSubspace w` with
respect to `aInner`. -/
theorem aInner_aHessian_symm {F : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hF : ContDiffAt ℝ 2 F u) {ψ₁ ψ₂ : EuclideanSpace ℝ ι}
    (hψ₁ : ψ₁ ∈ zeroMeanSubspace w) (hψ₂ : ψ₂ ∈ zeroMeanSubspace w) :
    aInner w A hw_pos hw_sum hA (aHessian w A F u ψ₁) ψ₂ =
      aInner w A hw_pos hw_sum hA ψ₁ (aHessian w A F u ψ₂) := by
  rw [aInner_aHessian_eq_sndFDeriv hw_pos hw_sum hA F u ψ₁ hψ₂,
    aInner_comm w A hw_pos hw_sum hA ψ₁,
    aInner_aHessian_eq_sndFDeriv hw_pos hw_sum hA F u ψ₂ hψ₁,
    hF.isSymmSndFDerivAt (by simp) ψ₁ ψ₂]

/-- Directional limit characterization of `aHessian` on `zeroMeanSubspace w`. -/
theorem tendsto_aHessian_limit {F : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hF : ContDiffAt ℝ 2 F u) {ψ₁ ψ₂ : EuclideanSpace ℝ ι}
    (hψ₁ : ψ₁ ∈ zeroMeanSubspace w) (hψ₂ : ψ₂ ∈ zeroMeanSubspace w) :
    Tendsto (fun ε : ℝ ↦
      aInner w A hw_pos hw_sum hA (aGrad w A F (u + ε • ψ₂) - aGrad w A F u) ψ₁ / ε)
      (𝓝[≠] 0) (𝓝 (aInner w A hw_pos hw_sum hA (aHessian w A F u ψ₁) ψ₂)) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    ({ toFun := fun v ↦ aInner w A hw_pos hw_sum hA v ψ₁
       map_add' := fun v₁ v₂ ↦ aInner_add_left w A hw_pos hw_sum hA v₁ v₂ ψ₁
       map_smul' := fun c v ↦ aInner_smul_left w A hw_pos hw_sum hA c v ψ₁ } :
      EuclideanSpace ℝ ι →ₗ[ℝ] ℝ).toContinuousLinearMap
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ L (aGrad w A F x)
  have hg0 : HasFDerivAt g (L.comp (aHessian w A F u)) (u + (0 : ℝ) • ψ₂) := by
    simpa only [Function.comp_def, g, zero_smul, add_zero] using
      L.hasFDerivAt.comp u (hasFDerivAt_aGrad w A hF)
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • ψ₂) ψ₂ 0 :=
    (hasDerivAt_const_add_iff u).mpr (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const ψ₂)
  have hd : HasDerivAt (fun t : ℝ ↦ g (u + t • ψ₂))
      (aInner w A hw_pos hw_sum hA (aHessian w A F u ψ₁) ψ₂) 0 := by
    have hcomp := hg0.comp_hasDerivAt (0 : ℝ) hline
    have hsymm : (L.comp (aHessian w A F u)) ψ₂ =
        aInner w A hw_pos hw_sum hA (aHessian w A F u ψ₁) ψ₂ := by
      change aInner w A hw_pos hw_sum hA (aHessian w A F u ψ₂) ψ₁ = _
      rw [aInner_aHessian_symm hw_pos hw_sum hA hF hψ₂ hψ₁, aInner_comm]
    simpa only [Function.comp_def, hsymm] using hcomp
  refine (hd.tendsto_slope_zero).congr' (Eventually.of_forall fun ε ↦ ?_)
  simp [g, L, aInner_sub_left, div_eq_inv_mul]

/-- For `[Nonempty ι]` and `F` twice continuously differentiable at `u`, the induced Hessian
`aHessian w A F u` admits `Fintype.card ι - 1` eigenvectors in `zeroMeanSubspace w` that are
orthonormal with respect to `aInner`. -/
theorem exists_aInner_orthonormal_eigenvectors_aHessian [Nonempty ι]
    {F : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ 2 F u) :
    ∃ (v : Fin (Fintype.card ι - 1) → EuclideanSpace ℝ ι)
      (lam : Fin (Fintype.card ι - 1) → ℝ),
      (∀ i, v i ∈ zeroMeanSubspace w) ∧
      (∀ i j, aInner w A hw_pos hw_sum hA (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i, aHessian w A F u (v i) = lam i • v i) := by
  let e := aMetricIso w A hw_pos hw_sum hA
  let H₀ : zeroMeanSubspace w →ₗ[ℝ] zeroMeanSubspace w :=
    (aHessian w A F u).toLinearMap.restrict fun x _ ↦ aHessian_mem_zeroMeanSubspace hA F u x
  let HW := e.toLinearMap.comp (H₀.comp e.symm.toLinearMap)
  have hHW : HW.IsSymmetric := fun x y ↦ by
    change ⟪e (H₀ (e.symm x)), y⟫_ℝ = ⟪x, e (H₀ (e.symm y))⟫_ℝ
    conv_lhs => rhs; rw [← e.apply_symm_apply y]
    conv_rhs => lhs; rw [← e.apply_symm_apply x]
    rw [inner_aMetricIso_apply, inner_aMetricIso_apply]
    exact aInner_aHessian_symm hw_pos hw_sum hA hF (e.symm x).2 (e.symm y).2
  have hdim : Module.finrank ℝ (Submodule.span ℝ {weightedL2Equiv w hw_pos onesVec})ᗮ =
      Fintype.card ι - 1 := by
    rw [← (zeroMeanEquivOrthogonal w hw_pos).toLinearEquiv.finrank_eq]
    exact finrank_zeroMeanSubspace hw_pos
  let b := hHW.eigenvectorBasis hdim; let lam := hHW.eigenvalues hdim
  refine ⟨fun i ↦ (e.symm (b i) : EuclideanSpace ℝ ι), lam, fun i ↦ (e.symm (b i)).2,
    fun i j ↦ ?_, fun i ↦ ?_⟩
  · have hbij : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [← inner_aMetricIso_apply w A hw_pos hw_sum hA (e.symm (b i)) (e.symm (b j)),
      e.apply_symm_apply, e.apply_symm_apply, hbij]
  · have heig : e (H₀ (e.symm (b i))) = lam i • b i := hHW.apply_eigenvectorBasis hdim i
    have h1 := congrArg (fun x ↦ (e.symm x : EuclideanSpace ℝ ι)) heig
    change (e.symm (e (H₀ (e.symm (b i)))) : EuclideanSpace ℝ ι) =
      (e.symm (lam i • b i) : EuclideanSpace ℝ ι) at h1
    rw [e.symm_apply_apply, map_smul] at h1; exact h1

/-- Generalized eigenvalue equivalence on `zeroMeanSubspace w`:
`aHessian w A F u v = lam • v ↔`
`massProj w (wHessian w F u (massProj w v)) = lam • zeroMeanInvExt ... v`. -/
theorem aHessian_eq_smul_iff_massProj_wHessian (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) {v : EuclideanSpace ℝ ι} (hv : v ∈ zeroMeanSubspace w) (lam : ℝ) :
    aHessian w A F u v = lam • v ↔
      massProj w (wHessian w F u (massProj w v)) =
        lam • zeroMeanInvExt w A hw_pos hw_sum hA v := by
  rw [massProj_apply_of_mem_zeroMeanSubspace hv]
  constructor
  · intro h
    have h1 := congrArg (zeroMeanInvExt w A hw_pos hw_sum hA) h
    have h2 : zeroMeanInvExt w A hw_pos hw_sum hA (aHessian w A F u v) =
        massProj w (wHessian w F u v) := by
      have hcomp := congrArg (fun T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι ↦
        T (wHessian w F u v)) (zeroMeanInvExt_comp_left w A hw_pos hw_sum hA)
      simpa [aHessian_apply] using hcomp
    rw [h2, map_smul] at h1; exact h1
  · intro h
    have h1 := congrArg A h
    rw [hA.apply_massProj, map_smul, apply_zeroMeanInvExt_of_mem w A hw_pos hw_sum hA hv] at h1
    exact h1

end InducedOperatorTheory

end InducedCalculus

/-! ### 5. Non-vacuity witness on `Fin 3` -/

section Witnesses

/-- Non-uniform positive weights `![1 / 2, 1 / 3, 1 / 6]` summing to `1` on `Fin 3`. -/
def finThreeWeights : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]

/-- Definitional equation for `finThreeWeights`. -/
theorem finThreeWeights_def : finThreeWeights = ![1 / 2, 1 / 3, 1 / 6] := by rfl

/-- Each entry of `finThreeWeights` is strictly positive. -/
theorem finThreeWeights_pos (i : Fin 3) : 0 < finThreeWeights i := by
  fin_cases i <;> norm_num [finThreeWeights]

/-- The entries of `finThreeWeights` sum to `1`. -/
theorem finThreeWeights_sum : ∑ i, finThreeWeights i = 1 := by
  rw [Fin.sum_univ_three]; norm_num [finThreeWeights]

/-- A concrete discrete diffusion operator `(A u)_i = (w_i)⁻¹ (L u)_i` on `Fin 3` induced by the
3-point path Laplacian `L`, which is `IsMassConservingOperator finThreeWeights` and distinct from
`massProj finThreeWeights`. -/
def finThreeDiffOp : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ({ toFun := fun u ↦ WithLp.toLp 2 ![2 * (u 0 - u 1), 3 * (2 * u 1 - u 0 - u 2),
      6 * (u 2 - u 1)]
     map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring } :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).toContinuousLinearMap

private theorem finThreeDiffOp_wInner (u v : EuclideanSpace ℝ (Fin 3)) :
    wInner finThreeWeights (finThreeDiffOp u) v =
      (u 0 - u 1) * v 0 + (2 * u 1 - u 0 - u 2) * v 1 + (u 2 - u 1) * v 2 := by
  rw [wInner_def, Fin.sum_univ_three]; dsimp [finThreeWeights, finThreeDiffOp]; ring

/-- `finThreeDiffOp` satisfies `IsMassConservingOperator finThreeWeights`. -/
theorem isMassConservingOperator_finThreeDiffOp :
    IsMassConservingOperator finThreeWeights finThreeDiffOp where
  symm u v := by rw [finThreeDiffOp_wInner, wInner_comm, finThreeDiffOp_wInner]; ring
  posSemidef u := by
    rw [wInner_comm, finThreeDiffOp_wInner]
    have hid : (u 0 - u 1) * u 0 + (2 * u 1 - u 0 - u 2) * u 1 + (u 2 - u 1) * u 2 =
        (u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 := by ring
    rw [hid]; positivity
  ker_eq_span_ones := by
    ext u; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h0 : (finThreeDiffOp u) 0 = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h
      have h2 : (finThreeDiffOp u) 2 = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) h
      dsimp [finThreeDiffOp] at h0 h2
      refine ⟨u 1, ?_⟩; ext i; fin_cases i <;> simp [onesVec] <;> linarith
    · rintro ⟨c, rfl⟩; ext i; fin_cases i <;> (dsimp [finThreeDiffOp, onesVec]; ring)

/-- `finThreeDiffOp` is genuinely different from `massProj finThreeWeights`. -/
theorem finThreeDiffOp_ne_massProj : finThreeDiffOp ≠ massProj finThreeWeights := by
  intro h
  have h0 := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
    T (EuclideanSpace.single 0 1) 0) h
  have hL : finThreeDiffOp (EuclideanSpace.single 0 1) 0 = 2 := by dsimp [finThreeDiffOp]; simp
  have hR : massProj finThreeWeights (EuclideanSpace.single 0 1) 0 = 1 / 2 := by
    rw [massProj_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
      wMean_eq_sum, Fin.sum_univ_three]
    norm_num [finThreeWeights, PiLp.single_apply]
  linarith

/-- Non-vacuity witness on `Fin 3`: `finThreeWeights` and `finThreeDiffOp` admit `2`
`aInner`-orthonormal eigenvectors of the induced Hessian of `F(u) = (1 / 2) * ‖u‖ ^ 2` at `0`. -/
theorem exists_finThree_eigenvectors_witness :
    let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (lam : Fin 2 → ℝ),
      (∀ i, v i ∈ zeroMeanSubspace finThreeWeights) ∧
      (∀ i j, aInner finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
        isMassConservingOperator_finThreeDiffOp (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i, aHessian finThreeWeights finThreeDiffOp F 0 (v i) = lam i • v i) := by
  have hF : ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) 0 :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt
  exact exists_aInner_orthonormal_eigenvectors_aHessian finThreeWeights_pos finThreeWeights_sum
    isMassConservingOperator_finThreeDiffOp hF

end Witnesses

end Papers.arxiv_2607_12715
