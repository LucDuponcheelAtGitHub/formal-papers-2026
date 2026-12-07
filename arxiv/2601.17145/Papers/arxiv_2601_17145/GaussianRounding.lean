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

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2601_17145.Defs

import PaperLib.Order.Partition.Pairing
import PaperLib.Probability.Distributions.GaussianSign
import PaperLib.Probability.Moments.Isserlis
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Rounding, Approximation Guarantees, and Isserlis Quadratic Penalization

Formalizes Algorithm 1 (Section 5.1), Theorem 8 (Section 6.1), the rounding covariance lemma and
Loewner approximation bound (Appendix K), and the Isserlis quadratic penalization identity
(Appendix F.3, Example 11) of `arXiv:2601.17145v3`.

## Main declarations

* `bernoulliCoinMeasure`, `gaussianRoundingMeasure`, `sdpGramVec`, `gaussianRoundedVec`,
  `isRademacherVec_gaussianRoundedVec`, `memLp_gaussianRoundedVec`, `gaussianRoundedVec_mean`,
  `gaussianRoundedVec_prob_one`, `gaussianRoundedVec_var`: Algorithm 1 (`GaussianRounding`).
* `non_symmetric_rounding_cov`, `non_symmetric_rounding_cov_entry`, `symmetric_rounding_cov`:
  off-diagonal rounding covariance `(8p²/π) arcsin ⟪v_i, v_j⟫` and `p = 1/2` specialization.
* `abs_arcsin_sub_le_cube`: elementary bound `|arcsin t - t| ≤ |t|³` on `[-1, 1]`.
* `roundingApproxConst`, `approximation_error`: Loewner bound `Cov(ζ) ≤ c X`.
* `approximation_bound_weighted`, `approximation_bound`: zero-callback weighted and unit-weight
  SDP-optimality objective bounds (Theorem 8).
* `laplacian_quad_interference`, `isserlis_quadForm_sq`, `isserlis_quadForm_sq_frobenius`:
  quadratic interference and Gaussian fourth-moment Frobenius reformulation.

## Formalization notes

* Algorithm 1 (Section 5.1 of `arXiv:2601.17145v3`) omits the `p ≤ 1 / 2` precondition required
  for the `Rademacher(2p)` draw (`2p ∈ [0, 1]`).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2601_17145

/-! ### 1. Algorithm 1 (`GaussianRounding`): Measures, Gram Vectors, and Marginals -/

section GaussianRoundingDef

/-- Bernoulli(`2p`) probability measure on `Bool` for `0 ≤ p ≤ 1 / 2`, assigning mass `2p` to
`true` and `1 - 2p` to `false`. -/
@[expose] def bernoulliCoinMeasure (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1 / 2) : Measure Bool :=
  bernoulliMeasure true false ⟨2 * p, ⟨by linarith, by linarith⟩⟩

/-- `bernoulliCoinMeasure p hp` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliCoinMeasure (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1 / 2) :
    IsProbabilityMeasure (bernoulliCoinMeasure p hp) := by
  rw [bernoulliCoinMeasure]; infer_instance

private lemma integral_bernoulliCoinMeasure (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1 / 2) (f : Bool → ℝ) :
    ∫ b, f b ∂(bernoulliCoinMeasure p hp) = (2 * p) * f true + (1 - 2 * p) * f false := by
  rw [bernoulliCoinMeasure, integral_bernoulliMeasure]; simp [smul_eq_mul]

/-- Joint probability measure on `EuclideanSpace ℝ ι × (ι → Bool)` for Algorithm
Algorithm 1: independent standard Gaussian vector `g ~ N(0, I)` and i.i.d.
Bernoulli(`2p`) coins `b`. -/
@[expose] def gaussianRoundingMeasure (ι : Type*) [Fintype ι] (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1 / 2) :
    Measure (EuclideanSpace ℝ ι × (ι → Bool)) :=
  (stdGaussian (EuclideanSpace ℝ ι)).prod (Measure.pi fun _ : ι ↦ bernoulliCoinMeasure p hp)

/-- `gaussianRoundingMeasure ι p hp` is a probability measure. -/
instance instIsProbabilityMeasureGaussianRoundingMeasure (ι : Type*) [Fintype ι] (p : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1 / 2) : IsProbabilityMeasure (gaussianRoundingMeasure ι p hp) := by
  rw [gaussianRoundingMeasure]; infer_instance

private def posHalfspaceInd (r : ℝ) : ℝ :=
  @ite ℝ (0 < r) (Classical.propDecidable _) 1 0

private def coinTrueInd (b : Bool) : ℝ :=
  if b = true then 1 else 0

private lemma two_mul_posHalfspaceInd_sub_one_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    2 * posHalfspaceInd r - 1 = Real.sign r := by
  classical
  simp only [posHalfspaceInd]
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · simp [not_lt.mpr hlt.le, Real.sign_of_neg hlt]
  · simp [hgt, Real.sign_of_pos hgt]; norm_num

private lemma integral_posHalfspaceInd_stdGaussian {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    ∫ g : EuclideanSpace ℝ ι, posHalfspaceInd ⟪v, g⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      1 / 2 := by
  have hae : (fun g : EuclideanSpace ℝ ι ↦ posHalfspaceInd ⟪v, g⟫) =ᵐ[
      stdGaussian (EuclideanSpace ℝ ι)] fun g ↦ (1 / 2 : ℝ) * (Real.sign ⟪v, g⟫ + 1) := by
    filter_upwards [ae_inner_ne_zero_stdGaussian hv] with g hg
    linarith [two_mul_posHalfspaceInd_sub_one_of_ne_zero hg]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_add (integrable_sign_inner_stdGaussian v) (integrable_const 1),
    integral_sign_inner_stdGaussian v, integral_const, probReal_univ, smul_eq_mul]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `i`-th SDP Gram vector `v_i`, defined as the `i`-th column of `X^{1/2}` (`CFC.sqrt X`). -/
@[expose] def sdpGramVec (X : Matrix ι ι ℝ) (i : ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun k ↦ CFC.sqrt X k i)

/-- For PSD `X`, the inner product of the SDP Gram vectors recovers `X i j`. -/
theorem inner_sdpGramVec {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (i j : ι) :
    ⟪sdpGramVec X i, sdpGramVec X j⟫ = X i j := by
  rw [sdpGramVec, sdpGramVec, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Pi.star_apply, star_trivial, dotProduct]
  calc ∑ k, CFC.sqrt X k j * CFC.sqrt X k i
      = ∑ k, CFC.sqrt X i k * CFC.sqrt X k j := Finset.sum_congr rfl fun k _ ↦ by
        rw [show CFC.sqrt X k i = CFC.sqrt X i k by
          simpa [Matrix.transpose_apply] using congrFun (congrFun (transpose_sqrt X) i) k, mul_comm]
    _ = (CFC.sqrt X * CFC.sqrt X) i j := Matrix.mul_apply.symm
    _ = X i j := by rw [sqrt_mul_sqrt_of_posSemidef hX]

/-- For PSD `X` with unit diagonal at `i`, the SDP Gram vector `sdpGramVec X i` has unit norm. -/
theorem norm_sdpGramVec {X : Matrix ι ι ℝ} (hX : X.PosSemidef) {i : ι} (hdiag : X i i = 1) :
    ‖sdpGramVec X i‖ = 1 := by
  have hsq : ‖sdpGramVec X i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_sdpGramVec hX, hdiag]
  nlinarith [norm_nonneg (sdpGramVec X i), hsq]

/-- For PSD `X` with unit diagonal at `i`, the SDP Gram vector `sdpGramVec X i` is nonzero. -/
theorem sdpGramVec_ne_zero {X : Matrix ι ι ℝ} (hX : X.PosSemidef) {i : ι} (hdiag : X i i = 1) :
    sdpGramVec X i ≠ 0 := fun h0 ↦ by
  have h1 := norm_sdpGramVec hX hdiag; rw [h0, norm_zero] at h1; exact zero_ne_one h1

/-- Rounded Rademacher assignment vector `ζ ∈ {-1, 1}ⁿ` returned by Algorithm
Algorithm 1: `ζ_i = 1` if `0 < ⟪v_i, g⟫` and coin `b_i = true`, and `-1` otherwise. -/
@[expose]
def gaussianRoundedVec (X : Matrix ι ι ℝ) (ω : EuclideanSpace ℝ ι × (ι → Bool)) (i : ι) : ℝ :=
  @ite ℝ (0 < ⟪sdpGramVec X i, ω.1⟫ ∧ ω.2 i = true) (Classical.propDecidable _) 1 (-1)

/-- Every realization of `gaussianRoundedVec X` is a Rademacher vector in `{-1, 1}ⁿ`. -/
theorem isRademacherVec_gaussianRoundedVec (X : Matrix ι ι ℝ)
    (ω : EuclideanSpace ℝ ι × (ι → Bool)) : IsRademacherVec (gaussianRoundedVec X ω) := by
  classical
  intro i; simp only [gaussianRoundedVec]; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma gaussianRoundedVec_eq_decomp (X : Matrix ι ι ℝ)
    (ω : EuclideanSpace ℝ ι × (ι → Bool)) (i : ι) :
    gaussianRoundedVec X ω i = 2 * posHalfspaceInd ⟪sdpGramVec X i, ω.1⟫ * coinTrueInd (ω.2 i) - 1
    := by
  classical
  simp only [gaussianRoundedVec, posHalfspaceInd, coinTrueInd]
  by_cases h1 : 0 < ⟪sdpGramVec X i, ω.1⟫ <;> by_cases h2 : ω.2 i = true
  · simp [h1, h2]; norm_num
  all_goals simp [h1, h2]

private lemma measurable_gaussianRoundedVec_coord (X : Matrix ι ι ℝ) (i : ι) :
    Measurable (fun ω : EuclideanSpace ℝ ι × (ι → Bool) ↦ gaussianRoundedVec X ω i) := by
  classical
  have hs1 : MeasurableSet {ω : EuclideanSpace ℝ ι × (ι → Bool) | 0 < ⟪sdpGramVec X i, ω.1⟫} :=
    measurableSet_lt measurable_const (continuous_const.inner continuous_fst).measurable
  have hs2 : MeasurableSet {ω : EuclideanSpace ℝ ι × (ι → Bool) | ω.2 i = true} :=
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const
  exact Measurable.ite (hs1.inter hs2) measurable_const measurable_const

/-- The rounded assignment vector `gaussianRoundedVec X` lies in `L²` under
`gaussianRoundingMeasure ι p hp`. -/
theorem memLp_gaussianRoundedVec (X : Matrix ι ι ℝ) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1 / 2) :
    MemLp (fun ω ↦ WithLp.toLp 2 (gaussianRoundedVec X ω)) 2 (gaussianRoundingMeasure ι p hp) := by
  refine MemLp.of_bound ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_gaussianRoundedVec_coord X i)).aestronglyMeasurable
    (Real.sqrt (Fintype.card ι : ℝ)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have habs : ∀ i, |gaussianRoundedVec X ω i| = 1 := fun i ↦ by
    rcases isRademacherVec_gaussianRoundedVec X ω i with h | h <;> simp [h]
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, habs]

private lemma memLp_gaussianRoundedVec_coord (X : Matrix ι ι ℝ) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1 / 2)
    (i : ι) : MemLp (fun ω ↦ gaussianRoundedVec X ω i) 2 (gaussianRoundingMeasure ι p hp) := by
  simpa [EuclideanSpace.coe_proj] using
    (memLp_gaussianRoundedVec X p hp).continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

private lemma integral_pos_mul_coin {X : Matrix ι ι ℝ} (hX : X.PosSemidef) {i : ι}
    (hdiag : X i i = 1) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 2) :
    ∫ ω : EuclideanSpace ℝ ι × (ι → Bool),
      posHalfspaceInd ⟪sdpGramVec X i, ω.1⟫ * coinTrueInd (ω.2 i)
      ∂(gaussianRoundingMeasure ι p hp) = p := by
  rw [gaussianRoundingMeasure,
    integral_prod_mul (f := fun g ↦ posHalfspaceInd ⟪sdpGramVec X i, g⟫)
      (g := fun b : ι → Bool ↦ coinTrueInd (b i)),
    integral_posHalfspaceInd_stdGaussian (sdpGramVec_ne_zero hX hdiag),
    integral_comp_eval (measurable_of_countable coinTrueInd).aestronglyMeasurable,
    integral_bernoulliCoinMeasure]
  simp only [coinTrueInd, ↓reduceIte, Bool.false_eq_true]; ring

/-- Marginal expectation of the rounded Rademacher coordinate `ζ_i`: `𝔼[ζ_i] = 2p - 1`. -/
theorem gaussianRoundedVec_mean {X : Matrix ι ι ℝ} (hX : X.PosSemidef) {i : ι}
    (hdiag : X i i = 1) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 2) :
    ∫ ω, gaussianRoundedVec X ω i ∂(gaussianRoundingMeasure ι p hp) = 2 * p - 1 := by
  have hint := (memLp_gaussianRoundedVec_coord X p hp i).integrable one_le_two
  have hadd : (fun ω ↦ gaussianRoundedVec X ω i + 1) =
      fun ω ↦ 2 * (posHalfspaceInd ⟪sdpGramVec X i, ω.1⟫ * coinTrueInd (ω.2 i)) :=
    funext fun ω ↦ by rw [gaussianRoundedVec_eq_decomp]; ring
  have h := congrArg (fun f ↦ ∫ ω, f ω ∂(gaussianRoundingMeasure ι p hp)) hadd
  rw [integral_add hint (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
    integral_const_mul, integral_pos_mul_coin hX hdiag hp] at h
  linarith

/-- Marginal treatment probability of Algorithm 1 (`GaussianRounding`): `ℙ(ζ_i = 1) = p`. -/
theorem gaussianRoundedVec_prob_one {X : Matrix ι ι ℝ} (hX : X.PosSemidef) {i : ι}
    (hdiag : X i i = 1) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 2) :
    (gaussianRoundingMeasure ι p hp).real {ω | gaussianRoundedVec X ω i = 1} = p := by
  have hset : MeasurableSet {ω : EuclideanSpace ℝ ι × (ι → Bool) | gaussianRoundedVec X ω i = 1} :=
    measurableSet_eq_fun (measurable_gaussianRoundedVec_coord X i) measurable_const
  rw [← integral_indicator_one hset]
  have hind : (fun ω ↦ Set.indicator {ω | gaussianRoundedVec X ω i = 1}
      (1 : (EuclideanSpace ℝ ι × (ι → Bool)) → ℝ) ω) =
      fun ω ↦ posHalfspaceInd ⟪sdpGramVec X i, ω.1⟫ * coinTrueInd (ω.2 i) := by
    classical
    funext ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, gaussianRoundedVec,
      posHalfspaceInd, coinTrueInd]
    by_cases h1 : 0 < ⟪sdpGramVec X i, ω.1⟫ <;> by_cases h2 : ω.2 i = true <;>
      simp [h1, h2, (by norm_num : (-1 : ℝ) ≠ 1)]
  rw [hind, integral_pos_mul_coin hX hdiag hp]

/-- Diagonal variance of the rounded Rademacher vector: `Cov(ζ)_ii = 4p(1 - p)`. -/
theorem gaussianRoundedVec_var {X : Matrix ι ι ℝ} (hX : X.PosSemidef) {i : ι}
    (hdiag : X i i = 1) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 2) :
    designCovMatrix (gaussianRoundingMeasure ι p hp) (gaussianRoundedVec X) i i =
      4 * p * (1 - p) := by
  have hmem := memLp_gaussianRoundedVec X p hp
  have hcoord := memLp_gaussianRoundedVec_coord X p hp i
  rw [designCovMatrix_apply hmem.aestronglyMeasurable.aemeasurable,
    covariance_eq_sub hcoord hcoord, gaussianRoundedVec_mean hX hdiag hp]
  have hsq : ((fun ω ↦ gaussianRoundedVec X ω i) * fun ω ↦ gaussianRoundedVec X ω i) =
      fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
    simp only [Pi.mul_apply]
    rcases isRademacherVec_gaussianRoundedVec X ω i with h | h <;> simp [h]
  rw [hsq, integral_const, probReal_univ, smul_eq_mul]; ring

end GaussianRoundingDef

/-! ### 2. Lemma `non_symmetric_rounding_cov` and Grothendieck Specialization -/

section NonSymmetricCov

private lemma integral_pi_two_coords {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 2)
    {i j : ι} (hij : i ≠ j) (f g : Bool → ℝ) :
    ∫ b : ι → Bool, f (b i) * g (b j) ∂(Measure.pi fun _ : ι ↦ bernoulliCoinMeasure p hp) =
      (∫ c, f c ∂(bernoulliCoinMeasure p hp)) * ∫ c, g c ∂(bernoulliCoinMeasure p hp) := by
  classical
  let h : ι → Bool → ℝ := fun k c ↦ if k = i then f c else if k = j then g c else 1
  have hprod_two : ∀ (F : ι → ℝ), (∀ k, k ≠ i → k ≠ j → F k = 1) →
      ∏ k : ι, F k = F i * F j := fun F hF ↦ by
    rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset ι)) fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; exact hF k hk.1 hk.2,
      Finset.prod_pair hij]
  have hprod : ∀ b : ι → Bool, ∏ k : ι, h k (b k) = f (b i) * g (b j) := fun b ↦ by
    rw [hprod_two _ fun k hki hkj ↦ by simp [h, hki, hkj]]; simp [h, hij.symm]
  have hprod_int : ∏ k : ι, ∫ c, h k c ∂(bernoulliCoinMeasure p hp) =
      (∫ c, f c ∂(bernoulliCoinMeasure p hp)) * ∫ c, g c ∂(bernoulliCoinMeasure p hp) := by
    rw [hprod_two _ fun k hki hkj ↦ by
      simp only [h, hki, hkj, ↓reduceIte, integral_const, probReal_univ, smul_eq_mul, mul_one]]
    simp [h, hij.symm]
  simpa only [hprod, hprod_int] using
    integral_fintype_prod_eq_prod h (μ := fun _ : ι ↦ bernoulliCoinMeasure p hp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Non-symmetric rounding covariance lemma** (Appendix K): for any PSD
`X` with unit diagonal, `0 ≤ p ≤ 1 / 2`, and `i ≠ j`, the off-diagonal covariance of the rounded
Rademacher vector equals `(8p²/π) arcsin ⟪v_i, v_j⟫`. -/
theorem non_symmetric_rounding_cov {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (hdiag : ∀ i, X i i = 1) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 2) {i j : ι} (hij : i ≠ j) :
    designCovMatrix (gaussianRoundingMeasure ι p hp) (gaussianRoundedVec X) i j =
      (8 * p ^ 2 / Real.pi) * Real.arcsin ⟪sdpGramVec X i, sdpGramVec X j⟫ := by
  have hmem := memLp_gaussianRoundedVec X p hp
  rw [designCovMatrix_apply hmem.aestronglyMeasurable.aemeasurable, covariance,
    gaussianRoundedVec_mean hX (hdiag i) hp, gaussianRoundedVec_mean hX (hdiag j) hp]
  have hint : Integrable (fun ω ↦ (gaussianRoundedVec X ω i - (2 * p - 1)) *
      (gaussianRoundedVec X ω j - (2 * p - 1))) (gaussianRoundingMeasure ι p hp) :=
    ((memLp_gaussianRoundedVec_coord X p hp i).sub (memLp_const _)).integrable_mul
      ((memLp_gaussianRoundedVec_coord X p hp j).sub (memLp_const _))
  rw [gaussianRoundingMeasure, integral_prod _ hint]
  have hinner : ∀ g : EuclideanSpace ℝ ι,
      ∫ b : ι → Bool, (gaussianRoundedVec X (g, b) i - (2 * p - 1)) *
        (gaussianRoundedVec X (g, b) j - (2 * p - 1))
        ∂(Measure.pi fun _ : ι ↦ bernoulliCoinMeasure p hp) =
      (4 * p ^ 2) * ((2 * posHalfspaceInd ⟪sdpGramVec X i, g⟫ - 1) *
        (2 * posHalfspaceInd ⟪sdpGramVec X j, g⟫ - 1)) := fun g ↦ by
    let fi : Bool → ℝ := fun c ↦ 2 * (posHalfspaceInd ⟪sdpGramVec X i, g⟫ * coinTrueInd c - p)
    let fj : Bool → ℝ := fun c ↦ 2 * (posHalfspaceInd ⟪sdpGramVec X j, g⟫ * coinTrueInd c - p)
    simp_rw [show ∀ b : ι → Bool, (gaussianRoundedVec X (g, b) i - (2 * p - 1)) *
        (gaussianRoundedVec X (g, b) j - (2 * p - 1)) = fi (b i) * fj (b j) from fun b ↦ by
      simp only [fi, fj, gaussianRoundedVec_eq_decomp]; ring]
    rw [integral_pi_two_coords hp hij fi fj, integral_bernoulliCoinMeasure,
      integral_bernoulliCoinMeasure]
    simp only [fi, fj, coinTrueInd, ↓reduceIte, Bool.false_eq_true]; ring
  simp_rw [hinner]
  rw [integral_const_mul]
  have hae : (fun g : EuclideanSpace ℝ ι ↦
      (2 * posHalfspaceInd ⟪sdpGramVec X i, g⟫ - 1) *
        (2 * posHalfspaceInd ⟪sdpGramVec X j, g⟫ - 1)) =ᵐ[stdGaussian (EuclideanSpace ℝ ι)]
      fun g ↦ Real.sign ⟪sdpGramVec X i, g⟫ * Real.sign ⟪sdpGramVec X j, g⟫ := by
    filter_upwards [ae_inner_ne_zero_stdGaussian (sdpGramVec_ne_zero hX (hdiag i)),
      ae_inner_ne_zero_stdGaussian (sdpGramVec_ne_zero hX (hdiag j))] with g hgi hgj
    rw [two_mul_posHalfspaceInd_sub_one_of_ne_zero hgi,
      two_mul_posHalfspaceInd_sub_one_of_ne_zero hgj]
  rw [integral_congr_ae hae, integral_sign_inner_mul_sign_inner_stdGaussian_of_norm_eq_one
    (norm_sdpGramVec hX (hdiag i)) (norm_sdpGramVec hX (hdiag j))]; ring

/-- Matrix-entry form of Lemma `non_symmetric_rounding_cov`: for `i ≠ j`,
`Cov(ζ)_ij = (8p²/π) arcsin (X i j)`. -/
theorem non_symmetric_rounding_cov_entry {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (hdiag : ∀ i, X i i = 1) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 2) {i j : ι} (hij : i ≠ j) :
    designCovMatrix (gaussianRoundingMeasure ι p hp) (gaussianRoundedVec X) i j =
      (8 * p ^ 2 / Real.pi) * Real.arcsin (X i j) := by
  rw [non_symmetric_rounding_cov hX hdiag hp hij, inner_sdpGramVec hX]

/-- Symmetric `p = 1 / 2` Grothendieck specialization (Appendix K): for all `i, j`,
`Cov(ζ)_ij = (2/π) arcsin (X i j)`. -/
theorem symmetric_rounding_cov {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (hdiag : ∀ i, X i i = 1) (hp : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2) (i j : ι) :
    designCovMatrix (gaussianRoundingMeasure ι (1 / 2) hp) (gaussianRoundedVec X) i j =
      (2 / Real.pi) * Real.arcsin (X i j) := by
  by_cases hij : i = j
  · subst hij
    rw [gaussianRoundedVec_var hX (hdiag i) hp, hdiag i, Real.arcsin_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  · rw [non_symmetric_rounding_cov_entry hX hdiag hp hij]; ring

end NonSymmetricCov

/-! ### 3. Analytic Cubic Remainder Bound for `Real.arcsin` -/

section ArcsinBound

private lemma arcsin_ge_self_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ Real.arcsin t := by
  let f : ℝ → ℝ := fun x ↦ Real.arcsin x - x
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (1 / Real.sqrt (1 - x ^ 2) - 1) x :=
    fun x hx ↦ (Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).fun_sub
      (hasDerivAt_id x)
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (Real.continuous_arcsin.sub continuous_id).continuousOn
      (by rw [interior_Icc]; exact fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hderiv x hx).deriv]
    have hs_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
    linarith [(one_le_div hs_pos).mpr
      ((Real.sqrt_le_sqrt (by nlinarith [hx.1])).trans Real.sqrt_one.le)]
  have h0 : f 0 ≤ f t := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  simp only [f, Real.arcsin_zero, sub_zero] at h0; linarith

private lemma arcsin_le_add_cube_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.arcsin t ≤ t + t ^ 3 := by
  let g : ℝ → ℝ := fun x ↦ x + x ^ 3 - Real.arcsin x
  let u₀ : ℝ := (3 + Real.sqrt 189) / 18
  have h189_gt : 3 < Real.sqrt 189 := by
    simpa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using
      Real.sqrt_lt_sqrt (by norm_num) (show (9 : ℝ) < 189 by norm_num)
  have h189_lt : Real.sqrt 189 < 14 := by
    simpa [show (196 : ℝ) = 14 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)] using
      Real.sqrt_lt_sqrt (by norm_num) (show (189 : ℝ) < 196 by norm_num)
  have hu₀_pos : 0 < u₀ := by dsimp only [u₀]; linarith
  have hu₀_lt : u₀ < 1 := by dsimp only [u₀]; linarith
  have hu₀_root : 9 * u₀ ^ 2 - 3 * u₀ - 5 = 0 := by
    dsimp only [u₀]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 189)]
  let t₀ : ℝ := Real.sqrt u₀
  have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr hu₀_pos
  have ht₀_lt : t₀ < 1 := (Real.sqrt_lt_sqrt hu₀_pos.le hu₀_lt).trans_eq Real.sqrt_one
  have ht₀_sq : t₀ ^ 2 = u₀ := Real.sq_sqrt hu₀_pos.le
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (1 + 3 * x ^ 2 - 1 / Real.sqrt (1 - x ^ 2)) x := fun x hx ↦
    ((hasDerivAt_id x).fun_add (by simpa using hasDerivAt_pow 3 x)).fun_sub
      (Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2]))
  have hcont_g : Continuous g :=
    (continuous_id.add (continuous_pow 3)).sub Real.continuous_arcsin
  have hdiff_on : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → DifferentiableOn ℝ g (interior (Set.Icc a b)) :=
    fun ha hb ↦ by
      rw [interior_Icc]
      exact fun x hx ↦
        (hderiv x ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩).differentiableAt.differentiableWithinAt
  have hquad_fac : ∀ x : ℝ, (1 + 3 * x ^ 2) ^ 2 * (1 - x ^ 2) - 1 =
      x ^ 2 * (u₀ - x ^ 2) * (9 * x ^ 2 + 9 * u₀ - 3) := fun x ↦ by
    calc (1 + 3 * x ^ 2) ^ 2 * (1 - x ^ 2) - 1
        = x ^ 2 * (u₀ - x ^ 2) * (9 * x ^ 2 + 9 * u₀ - 3) -
            x ^ 2 * (9 * u₀ ^ 2 - 3 * u₀ - 5) := by ring
      _ = x ^ 2 * (u₀ - x ^ 2) * (9 * x ^ 2 + 9 * u₀ - 3) := by rw [hu₀_root, mul_zero, sub_zero]
  have hlin_pos : ∀ x : ℝ, 0 < 9 * x ^ 2 + 9 * u₀ - 3 := fun x ↦ by
    dsimp only [u₀]; nlinarith [sq_nonneg x]
  have hg_nonneg : 0 ≤ g t := by
    rcases le_total t t₀ with hle | hge
    · have hmono : MonotoneOn g (Set.Icc 0 t₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀) hcont_g.continuousOn
          (hdiff_on le_rfl ht₀_lt.le) fun x hx ↦ ?_
        rw [interior_Icc] at hx; rw [(hderiv x ⟨hx.1, hx.2.trans ht₀_lt⟩).deriv]
        have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, ht₀_lt]
        have hs_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1mx
        have hdiff_nn : 0 ≤ ((1 + 3 * x ^ 2) * Real.sqrt (1 - x ^ 2)) ^ 2 - 1 := by
          rw [mul_pow, Real.sq_sqrt h1mx.le, hquad_fac]
          exact mul_nonneg (mul_nonneg (sq_nonneg x) (by nlinarith [hx.1, hx.2, ht₀_sq]))
            (hlin_pos x).le
        have hprod : 1 ≤ (1 + 3 * x ^ 2) * Real.sqrt (1 - x ^ 2) := by
          nlinarith [hdiff_nn, mul_pos (by positivity : (0 : ℝ) < 1 + 3 * x ^ 2) hs_pos]
        linarith [(div_le_iff₀ hs_pos).mpr hprod]
      simpa [g] using hmono ⟨le_rfl, ht₀_pos.le⟩ ⟨ht0, hle⟩ ht0
    · have hanti : AntitoneOn g (Set.Icc t₀ 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ 1) hcont_g.continuousOn
          (hdiff_on ht₀_pos.le le_rfl) fun x hx ↦ ?_
        rw [interior_Icc] at hx; rw [(hderiv x ⟨ht₀_pos.trans hx.1, hx.2⟩).deriv]
        have h1mx : 0 < 1 - x ^ 2 := by nlinarith [ht₀_pos, hx.1, hx.2]
        have hs_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1mx
        have hdiff_np : ((1 + 3 * x ^ 2) * Real.sqrt (1 - x ^ 2)) ^ 2 - 1 ≤ 0 := by
          rw [mul_pow, Real.sq_sqrt h1mx.le, hquad_fac]
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (by nlinarith [ht₀_pos, hx.1, ht₀_sq]))
            (hlin_pos x).le
        have hprod : (1 + 3 * x ^ 2) * Real.sqrt (1 - x ^ 2) ≤ 1 := by
          nlinarith [hdiff_np, mul_pos (by positivity : (0 : ℝ) < 1 + 3 * x ^ 2) hs_pos]
        linarith [(le_div_iff₀ hs_pos).mpr hprod]
      have hg1 : 0 ≤ g 1 := by simp only [g, one_pow, Real.arcsin_one]; linarith [Real.pi_lt_four]
      exact hg1.trans (hanti ⟨hge, ht1⟩ ⟨ht₀_lt.le, le_rfl⟩ ht1)
  simp only [g] at hg_nonneg; linarith

/-- Cubic remainder bound for `Real.arcsin` (Appendix K): for all `t ∈ [-1, 1]`,
`|arcsin t - t| ≤ |t|³`. -/
theorem abs_arcsin_sub_le_cube {t : ℝ} (ht : |t| ≤ 1) : |Real.arcsin t - t| ≤ |t| ^ 3 := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → |Real.arcsin u - u| ≤ u ^ 3 := fun u hu0 hu1 ↦ by
    have hlow := arcsin_ge_self_of_mem_Icc hu0 hu1
    have hhi := arcsin_le_add_cube_of_mem_Icc hu0 hu1
    rw [abs_of_nonneg (by linarith)]; linarith
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht ⊢; exact hnonneg t ht0 ht
  · have h := hnonneg (-t) (by linarith) (by rwa [abs_of_neg ht0] at ht)
    rw [Real.arcsin_neg, show -Real.arcsin t - -t = -(Real.arcsin t - t) by ring, abs_neg] at h
    simpa [abs_of_neg ht0] using h

end ArcsinBound

/-! ### 4. Loewner Approximation Bound (Appendix K) and Theorem 8 (Section 6.1) -/

section ApproximationBounds

/-- Approximation constant `c_κ = 8p²/π + 8p²(n α³)/(π δ) + (4p(1-p) - 8p²/π)/δ` from the
Loewner approximation bound (Appendix K). -/
@[expose] def roundingApproxConst (n : ℕ) (p δ α : ℝ) : ℝ :=
  (8 * p ^ 2 / Real.pi) + (8 * p ^ 2 * ((n : ℝ) * α ^ 3)) / (Real.pi * δ) +
    (4 * p * (1 - p) - 8 * p ^ 2 / Real.pi) / δ

private lemma matrix_le_add_of_le {ι : Type*} {A B C D : Matrix ι ι ℝ}
    (hAB : A ≤ B) (hCD : C ≤ D) : A + C ≤ B + D := by
  rw [Matrix.le_iff] at hAB hCD ⊢
  simpa only [show B + D - (A + C) = (B - A) + (D - C) by abel] using hAB.add hCD

private lemma matrix_smul_le_smul_of_nonneg {ι : Type*} {c : ℝ} (hc : 0 ≤ c)
    {A B : Matrix ι ι ℝ} (hAB : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff] at hAB ⊢; rw [← smul_sub]; exact hAB.smul hc

private lemma diag_excess_nonneg {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 2) :
    0 ≤ 4 * p * (1 - p) - 8 * p ^ 2 / Real.pi := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [sub_nonneg, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ 4 * p by linarith [hp.1]) (show 0 ≤ (1 - p) * Real.pi - 2 * p by
    nlinarith [hp.2, hpi])]

private lemma roundingApproxConst_nonneg (n : ℕ) {p δ α : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 2)
    (hδ : 0 < δ) (hα : 0 ≤ α) : 0 ≤ roundingApproxConst n p δ α := by
  rw [roundingApproxConst]
  exact add_nonneg (add_nonneg (by positivity) (by positivity))
    (div_nonneg (diag_excess_nonneg hp) hδ.le)

private lemma memLp_toLp_of_ae_rademacher_gr {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P] {r : Ω → ι → ℝ}
    (hm : Measurable fun ω ↦ WithLp.toLp 2 (r ω)) (hr : ∀ᵐ ω ∂P, IsRademacherVec (r ω)) :
    MemLp (fun ω ↦ WithLp.toLp 2 (r ω)) 2 P :=
  MemLp.of_bound hm.aestronglyMeasurable (Real.sqrt (Fintype.card ι : ℝ)) (hr.mono fun ω hω ↦ by
    have habs : ∀ i, |r ω i| = 1 := fun i ↦ by rcases hω i with h | h <;> simp [h]
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, habs])

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Loewner approximation bound** (Appendix K): if the SDP
solution `X` is PSD with unit diagonal, satisfies `δ • I ≤ X` (`δ > 0`), and has off-diagonal
entries bounded by `α ≥ 0`, then the rounded covariance satisfies `Cov(ζ) ≤ c • X`. -/
theorem approximation_error {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (hdiag : ∀ i, X i i = 1)
    {p δ α : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 2) (hδ : 0 < δ) (hX_nd : δ • (1 : Matrix ι ι ℝ) ≤ X)
    (hα : 0 ≤ α) (hoff : ∀ i j, i ≠ j → |X i j| ≤ α) :
    designCovMatrix (gaussianRoundingMeasure ι p hp) (gaussianRoundedVec X) ≤
      roundingApproxConst (Fintype.card ι) p δ α • X := by
  let Ξ := designCovMatrix (gaussianRoundingMeasure ι p hp) (gaussianRoundedVec X)
  let E : Matrix ι ι ℝ := Matrix.of fun i j ↦ if i = j then 0 else Real.arcsin (X i j) - X i j
  let a : ℝ := 8 * p ^ 2 / Real.pi
  let b : ℝ := 4 * p * (1 - p) - 8 * p ^ 2 / Real.pi
  have ha_nn : 0 ≤ a := by positivity
  have hb_nn : 0 ≤ b := diag_excess_nonneg hp
  have hdecomp : Ξ = a • X + a • E + b • (1 : Matrix ι ι ℝ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Ξ, gaussianRoundedVec_var hX (hdiag i) hp, hdiag i, ↓reduceIte, mul_one, mul_zero,
        add_zero, a, b]; ring
    · simp only [Ξ, non_symmetric_rounding_cov_entry hX hdiag hp hij, hij, ↓reduceIte, mul_zero,
        add_zero, a]; ring
  have hE_herm : E.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    have hXs : X j i = X i j := by simpa using hX.isHermitian.apply i j
    simp only [E, Matrix.of_apply]
    by_cases hij : i = j <;> simp [hij, Ne.symm, hXs]
  have hE_entry : ∀ i j, |E i j| ≤ α ^ 3 := fun i j ↦ by
    simp only [E, Matrix.of_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, abs_zero]; positivity
    · simp only [hij, ↓reduceIte]
      have hle1 : |X i j| ≤ 1 := by
        rw [← inner_sdpGramVec hX]
        simpa [norm_sdpGramVec hX (hdiag i), norm_sdpGramVec hX (hdiag j)] using
          abs_real_inner_le_norm (sdpGramVec X i) (sdpGramVec X j)
      exact (abs_arcsin_sub_le_cube hle1).trans
        (pow_le_pow_left₀ (abs_nonneg _) (hoff i j hij) 3)
  have hE_le : E ≤ ((Fintype.card ι : ℝ) * α ^ 3) • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(by simp [Matrix.IsHermitian] :
      (((Fintype.card ι : ℝ) * α ^ 3) • (1 : Matrix ι ι ℝ)).IsHermitian).sub hE_herm, fun v ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    have hterm : ∀ i j, v i * (E i j * v j) ≤ α ^ 3 * ((v i ^ 2 + v j ^ 2) / 2) := fun i j ↦ by
      have h2 : |v i * (E i j * v j)| = |E i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul]; ring
      have h3 : |E i j| * (|v i| * |v j|) ≤ α ^ 3 * (|v i| * |v j|) :=
        mul_le_mul_of_nonneg_right (hE_entry i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have h4 : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
        have hsq := sq_nonneg (|v i| - |v j|); rw [sub_sq, sq_abs, sq_abs] at hsq; linarith
      exact (le_abs_self _).trans
        (h2.le.trans (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))))
    calc dotProduct v (E *ᵥ v)
        = ∑ i, ∑ j, v i * (E i j * v j) := by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, α ^ 3 * ((v i ^ 2 + v j ^ 2) / 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = α ^ 3 * ((∑ i : ι, ∑ _j : ι, v i ^ 2 / 2) + (∑ _i : ι, ∑ j : ι, v j ^ 2 / 2)) := by
          simp_rw [add_div, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ((Fintype.card ι : ℝ) * α ^ 3) * dotProduct v v := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
            ← Finset.sum_div, dotProduct, sq]; ring
  have hone_le : (1 : Matrix ι ι ℝ) ≤ δ⁻¹ • X := by
    simpa [smul_smul, inv_mul_cancel₀ hδ.ne'] using
      matrix_smul_le_smul_of_nonneg (inv_nonneg.mpr hδ.le) hX_nd
  have htermE : a • E ≤ (a * ((Fintype.card ι : ℝ) * α ^ 3) * δ⁻¹) • X := by
    have hc : 0 ≤ a * ((Fintype.card ι : ℝ) * α ^ 3) :=
      mul_nonneg ha_nn (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) (pow_nonneg hα 3))
    simpa [smul_smul] using (matrix_smul_le_smul_of_nonneg ha_nn hE_le).trans
      (by simpa [smul_smul] using matrix_smul_le_smul_of_nonneg hc hone_le)
  have htermB : b • (1 : Matrix ι ι ℝ) ≤ (b * δ⁻¹) • X := by
    simpa [smul_smul] using matrix_smul_le_smul_of_nonneg hb_nn hone_le
  have hcomb : a • X + (a * ((Fintype.card ι : ℝ) * α ^ 3) * δ⁻¹) • X + (b * δ⁻¹) • X =
      roundingApproxConst (Fintype.card ι) p δ α • X := by
    rw [← add_smul, ← add_smul]; congr 1; rw [roundingApproxConst]; dsimp only [a, b]; ring
  change Ξ ≤ _; rw [hdecomp, ← hcomb]
  exact matrix_le_add_of_le (matrix_le_add_of_le le_rfl htermE) htermB

private lemma approximation_bound_weighted_of_le {L X_SDP X_star : Matrix ι ι ℝ} (hL : L.PosSemidef)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {w₁ w₂ w₃ w₄ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄) {p δ α : ℝ} (hp : 0 < p ∧ p ≤ 1 / 2)
    (hX_SDP : X_SDP.PosSemidef) (hdiag : ∀ i, X_SDP i i = 1) (hδ : 0 < δ)
    (hX_nd : δ • (1 : Matrix ι ι ℝ) ≤ X_SDP) (hα : 0 ≤ α)
    (hoff : ∀ i j, i ≠ j → |X_SDP i j| ≤ α)
    (hopt :
      w₁ * (L * ((4 * p * (1 - p)) • X_SDP)).trace +
        w₂ * (L.covariancePseudoInverse * ((4 * p * (1 - p)) • X_SDP)).trace +
        w₃ * matrixSchattenNorm q ((4 * p * (1 - p)) • X_SDP) +
        w₄ * (onesMatrix ι * ((4 * p * (1 - p)) • X_SDP)).trace ≤
      w₁ * (L * X_star).trace + w₂ * (L.covariancePseudoInverse * X_star).trace +
        w₃ * matrixSchattenNorm q X_star + w₄ * (onesMatrix ι * X_star).trace) :
    let hp' : 0 ≤ p ∧ p ≤ 1 / 2 := ⟨hp.1.le, hp.2⟩
    let Ξ := designCovMatrix (gaussianRoundingMeasure ι p hp') (gaussianRoundedVec X_SDP)
    w₁ * (L * Ξ).trace + w₂ * (L.covariancePseudoInverse * Ξ).trace +
        w₃ * matrixSchattenNorm q Ξ + w₄ * (onesMatrix ι * Ξ).trace ≤
      (roundingApproxConst (Fintype.card ι) p δ α / (4 * p * (1 - p))) *
        (w₁ * (L * X_star).trace + w₂ * (L.covariancePseudoInverse * X_star).trace +
          w₃ * matrixSchattenNorm q X_star + w₄ * (onesMatrix ι * X_star).trace) := by
  intro hp' Ξ
  let c : ℝ := roundingApproxConst (Fintype.card ι) p δ α
  let s : ℝ := 4 * p * (1 - p)
  let obj : Matrix ι ι ℝ → ℝ := fun M ↦
    w₁ * (L * M).trace + w₂ * (L.covariancePseudoInverse * M).trace +
      w₃ * matrixSchattenNorm q M + w₄ * (onesMatrix ι * M).trace
  have hs_pos : 0 < s := by dsimp only [s]; nlinarith [hp.1, hp.2]
  have hc_nn : 0 ≤ c := roundingApproxConst_nonneg (Fintype.card ι) hp' hδ hα
  have hle : Ξ ≤ c • X_SDP := approximation_error hX_SDP hdiag hp' hδ hX_nd hα hoff
  have hΞ_psd : Ξ.PosSemidef := posSemidef_designCovMatrix (memLp_gaussianRoundedVec X_SDP p hp')
  have htr : ∀ {A : Matrix ι ι ℝ}, A.PosSemidef → (A * Ξ).trace ≤ c * (A * X_SDP).trace :=
    fun hA ↦ by simpa [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] using
      trace_mul_le_trace_mul_of_le hA hle
  have ht3 : matrixSchattenNorm q Ξ ≤ c * matrixSchattenNorm q X_SDP := by
    have h := matrixSchattenNorm_le_of_le q hΞ_psd (hX_SDP.smul hc_nn) hle
    rwa [matrixSchattenNorm_smul, abs_of_nonneg hc_nn] at h
  have hstep1 : obj Ξ ≤ c * obj X_SDP := by
    dsimp only [obj]
    linarith [mul_le_mul_of_nonneg_left (htr hL) hw₁,
      mul_le_mul_of_nonneg_left (htr (Matrix.posSemidef_covariancePseudoInverse L)) hw₂,
      mul_le_mul_of_nonneg_left ht3 hw₃, mul_le_mul_of_nonneg_left (htr posSemidef_onesMatrix) hw₄]
  have hstep2 : c * obj X_SDP = (c / s) * obj (s • X_SDP) := by
    dsimp only [obj]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, matrixSchattenNorm_smul,
      abs_of_pos hs_pos]
    field_simp [hs_pos.ne']
  exact hstep1.trans (hstep2.le.trans (mul_le_mul_of_nonneg_left hopt (div_nonneg hc_nn hs_pos.le)))

/-- Weighted form of **Theorem 8** (Section 6.1 and Appendix K): derived from SDP optimality
of `X_SDP` over unit-diagonal PSD matrices and
achievability of `X_star = Cov(r)` for a marginal-`p` Rademacher design `r`. -/
theorem approximation_bound_weighted {Ω' : Type*} [MeasurableSpace Ω']
    {L X_SDP : Matrix ι ι ℝ} (hL : L.PosSemidef) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {w₁ w₂ w₃ w₄ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    {p δ α : ℝ} (hp : 0 < p ∧ p ≤ 1 / 2) (hX_SDP : X_SDP.PosSemidef)
    (hdiag : ∀ i, X_SDP i i = 1) (hδ : 0 < δ) (hX_nd : δ • (1 : Matrix ι ι ℝ) ≤ X_SDP)
    (hα : 0 ≤ α) (hoff : ∀ i j, i ≠ j → |X_SDP i j| ≤ α)
    (hSDP_min : ∀ X' : Matrix ι ι ℝ, X'.PosSemidef → (∀ i, X' i i = 1) →
      w₁ * (L * X_SDP).trace + w₂ * (L.covariancePseudoInverse * X_SDP).trace +
        w₃ * matrixSchattenNorm q X_SDP + w₄ * (onesMatrix ι * X_SDP).trace ≤
      w₁ * (L * X').trace + w₂ * (L.covariancePseudoInverse * X').trace +
        w₃ * matrixSchattenNorm q X' + w₄ * (onesMatrix ι * X').trace)
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {r : Ω' → ι → ℝ}
    (hr : ∀ ω, IsRademacherVec (r ω)) (hmeas : ∀ i, Measurable (fun ω ↦ r ω i))
    (hmean : ∀ i, ∫ ω, r ω i ∂P' = 2 * p - 1) :
    let hp' : 0 ≤ p ∧ p ≤ 1 / 2 := ⟨hp.1.le, hp.2⟩
    let Ξ := designCovMatrix (gaussianRoundingMeasure ι p hp') (gaussianRoundedVec X_SDP)
    let X_star := designCovMatrix P' r
    w₁ * (L * Ξ).trace + w₂ * (L.covariancePseudoInverse * Ξ).trace +
        w₃ * matrixSchattenNorm q Ξ + w₄ * (onesMatrix ι * Ξ).trace ≤
      (roundingApproxConst (Fintype.card ι) p δ α / (4 * p * (1 - p))) *
        (w₁ * (L * X_star).trace + w₂ * (L.covariancePseudoInverse * X_star).trace +
          w₃ * matrixSchattenNorm q X_star + w₄ * (onesMatrix ι * X_star).trace) := by
  intro hp' Ξ X_star
  let s : ℝ := 4 * p * (1 - p)
  have hs : 0 < s := by dsimp only [s]; nlinarith [hp.1, hp.2]
  have hr_lp := memLp_toLp_of_ae_rademacher_gr (P := P')
    ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hmeas))
    (Filter.Eventually.of_forall hr)
  have hXstar_diag (i : ι) : X_star i i = s := by
    have hri : MemLp (fun ω ↦ r ω i) 2 P' := MemLp.of_bound (hmeas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by rcases hr ω i with h | h <;> simp [h])
    rw [show X_star i i = cov[fun ω ↦ r ω i, fun ω ↦ r ω i; P'] from designCovMatrix_apply
        hr_lp.aestronglyMeasurable.aemeasurable i i, covariance_eq_sub hri hri,
      show (fun ω ↦ r ω i) * (fun ω ↦ r ω i) = fun _ ↦ (1 : ℝ) from funext fun ω ↦ by
        rcases hr ω i with h | h <;> simp [h], integral_const, probReal_univ, smul_eq_mul,
      mul_one, hmean i]
    dsimp only [s]; ring
  refine approximation_bound_weighted_of_le hL q hw₁ hw₂ hw₃ hw₄ hp hX_SDP hdiag hδ hX_nd hα
    hoff ?_
  have hsc := mul_le_mul_of_nonneg_left (hSDP_min (s⁻¹ • X_star)
    ((posSemidef_designCovMatrix hr_lp).smul (inv_nonneg.mpr hs.le))
    fun i ↦ by simp [hXstar_diag i, inv_mul_cancel₀ hs.ne']) hs.le
  simp only [mul_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, matrixSchattenNorm_smul,
    abs_of_pos (show 0 < 4 * p * (1 - p) from hs), abs_of_pos (inv_pos.mpr hs)] at hsc ⊢
  have hc (x y : ℝ) : s * (x * (s⁻¹ * y)) = x * y := by field_simp [hs.ne']
  simp_rw [hc] at hsc; linarith

/-- **Theorem 8** (Section 6.1 and Appendix K): unit-weight
objective approximation guarantee for Gaussian rounding of the optimal SDP solution `X_SDP`. -/
theorem approximation_bound {Ω' : Type*} [MeasurableSpace Ω']
    {L X_SDP : Matrix ι ι ℝ} (hL : L.PosSemidef) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {p δ α : ℝ} (hp : 0 < p ∧ p ≤ 1 / 2) (hX_SDP : X_SDP.PosSemidef)
    (hdiag : ∀ i, X_SDP i i = 1) (hδ : 0 < δ) (hX_nd : δ • (1 : Matrix ι ι ℝ) ≤ X_SDP)
    (hα : 0 ≤ α) (hoff : ∀ i j, i ≠ j → |X_SDP i j| ≤ α)
    (hSDP_min : ∀ X' : Matrix ι ι ℝ, X'.PosSemidef → (∀ i, X' i i = 1) →
      (L * X_SDP).trace + (L.covariancePseudoInverse * X_SDP).trace +
        matrixSchattenNorm q X_SDP + (onesMatrix ι * X_SDP).trace ≤
      (L * X').trace + (L.covariancePseudoInverse * X').trace +
        matrixSchattenNorm q X' + (onesMatrix ι * X').trace)
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {r : Ω' → ι → ℝ}
    (hr : ∀ ω, IsRademacherVec (r ω)) (hmeas : ∀ i, Measurable (fun ω ↦ r ω i))
    (hmean : ∀ i, ∫ ω, r ω i ∂P' = 2 * p - 1) :
    let hp' : 0 ≤ p ∧ p ≤ 1 / 2 := ⟨hp.1.le, hp.2⟩
    let Ξ := designCovMatrix (gaussianRoundingMeasure ι p hp') (gaussianRoundedVec X_SDP)
    let X_star := designCovMatrix P' r
    (L * Ξ).trace + (L.covariancePseudoInverse * Ξ).trace + matrixSchattenNorm q Ξ +
        (onesMatrix ι * Ξ).trace ≤
      (roundingApproxConst (Fintype.card ι) p δ α / (4 * p * (1 - p))) *
        ((L * X_star).trace + (L.covariancePseudoInverse * X_star).trace +
          matrixSchattenNorm q X_star + (onesMatrix ι * X_star).trace) := by
  simpa only [one_mul] using approximation_bound_weighted hL q
    zero_le_one zero_le_one zero_le_one zero_le_one hp hX_SDP hdiag hδ hX_nd hα hoff
    (fun X' hX' hdiag' ↦ by simpa only [one_mul] using hSDP_min X' hX' hdiag') hr hmeas hmean

end ApproximationBounds

/-! ### 5. Quadratic Penalization and Isserlis Identity -/

section IsserlisQuadratic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic interference identity (Appendix F.3, Example 11): for PSD `L` and any vector `z`,
`(L z)ᵀ L† (L z) = zᵀ L z`. -/
theorem laplacian_quad_interference {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (z : ι → ℝ) :
    dotProduct (L *ᵥ z) (L.covariancePseudoInverse *ᵥ (L *ᵥ z)) = dotProduct z (L *ᵥ z) := by
  have hLT : Lᵀ = L := by simpa [Matrix.IsHermitian] using hL.isHermitian
  calc dotProduct (L *ᵥ z) (L.covariancePseudoInverse *ᵥ (L *ᵥ z))
      = dotProduct z (Lᵀ *ᵥ (L.covariancePseudoInverse *ᵥ (L *ᵥ z))) :=
          dotProduct_mulVec_left _ _ _
    _ = dotProduct z ((L * L.covariancePseudoInverse * L) *ᵥ z) := by
          rw [hLT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct z (L *ᵥ z) := by rw [Matrix.mul_covariancePseudoInverse_mul hL]

private lemma sum_isPairing_pair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (g : Finset α → ℝ) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition ({a, b} : Finset α) ↦ P.IsPairing),
      ∏ B ∈ P.parts, g B) = g {a, b} := by
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase (x := a) (by simp) g]
  have he1 : ({a, b} : Finset α).erase a = {b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, h⟩ ↦ h.resolve_left hx, fun hx ↦ ⟨hx ▸ hab.symm, Or.inr hx⟩⟩
  have hfilt : (Finset.univ.filter fun P : Finpartition (∅ : Finset α) ↦ P.IsPairing) =
      {Finpartition.empty (Finset α)} := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ by ext B; simp [Finpartition.parts_eq_empty_iff.mpr rfl],
      fun h ↦ h ▸ by simp [Finpartition.isPairing_iff]⟩
  rw [he1, Finset.sum_singleton, Finset.erase_singleton, hfilt, Finset.sum_singleton]
  simp

private lemma integral_four_eval_multivariateGaussian_zero {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (i j k l : ι) :
    ∫ ξ : EuclideanSpace ℝ ι, ξ i * ξ j * ξ k * ξ l ∂(multivariateGaussian 0 X) =
      X i j * X k l + X i k * X j l + X i l * X j k := by
  let idx : Fin 4 → ι := ![i, j, k, l]
  have hprod : (fun ξ : EuclideanSpace ℝ ι ↦ ξ i * ξ j * ξ k * ξ l) =
      fun ξ ↦ ∏ u ∈ (Finset.univ : Finset (Fin 4)), ξ (idx u) := funext fun ξ ↦ by
    rw [Fin.prod_univ_four]; simp [idx, mul_assoc]
  rw [hprod, integral_prod_eval_multivariateGaussian_zero hX Finset.univ idx]
  let K : Fin 4 → Fin 4 → ℝ := fun u v ↦ X (idx u) (idx v)
  have hKsymm : ∀ u v, K u v = K v u := fun u v ↦ by
    simpa [K] using (hX.isHermitian.apply (idx u) (idx v)).symm
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase (x := (0 : Fin 4)) (Finset.mem_univ 0)
    (pairBlockWeight K),
    show (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} by decide,
    show ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3} by decide,
    show ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} by decide,
    sum_isPairing_pair (by decide), sum_isPairing_pair (by decide),
    sum_isPairing_pair (by decide), pairBlockWeight_pair (by decide) (hKsymm 0 1),
    pairBlockWeight_pair (by decide) (hKsymm 2 3), pairBlockWeight_pair (by decide) (hKsymm 0 2),
    pairBlockWeight_pair (by decide) (hKsymm 1 3), pairBlockWeight_pair (by decide) (hKsymm 0 3),
    pairBlockWeight_pair (by decide) (hKsymm 1 2)]
  simp [K, idx, add_assoc]

/-- **Isserlis identity for Gaussian quadratic forms** (Appendix F.3, Example 11): for
`ξ ~ N(0, X)` (`X` PSD) and symmetric `L`,
`𝔼[(ξᵀ L ξ)²] = Tr(L X)² + 2 Tr((L X)²)`. -/
theorem isserlis_quadForm_sq {X L : Matrix ι ι ℝ} (hX : X.PosSemidef) (hL : L.IsHermitian) :
    ∫ ξ : EuclideanSpace ℝ ι, (dotProduct ξ.ofLp (L *ᵥ ξ.ofLp)) ^ 2
        ∂(multivariateGaussian 0 X) =
      ((L * X).trace) ^ 2 + 2 * ((L * X) * (L * X)).trace := by
  have hsq_sum : ∀ A : ι → ι → ℝ,
      (∑ i, ∑ j, A i j) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l := fun A ↦ by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  have hexp : ∀ ξ : EuclideanSpace ℝ ι,
      (dotProduct ξ.ofLp (L *ᵥ ξ.ofLp)) ^ 2 =
        ∑ i, ∑ j, ∑ k, ∑ l, L i j * L k l * (ξ i * ξ j * ξ k * ξ l) := fun ξ ↦ by
    have hq : dotProduct ξ.ofLp (L *ᵥ ξ.ofLp) = ∑ i, ∑ j, L i j * (ξ i * ξ j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hq, hsq_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint4 : ∀ i j k l : ι,
      Integrable (fun ξ : EuclideanSpace ℝ ι ↦ L i j * L k l * (ξ i * ξ j * ξ k * ξ l))
        (multivariateGaussian 0 X) := fun i j k l ↦ by
    have h := integrable_prod_eval_multivariateGaussian_zero X Finset.univ ![i, j, k, l]
    have hfun : (fun ξ : EuclideanSpace ℝ ι ↦ ξ i * ξ j * ξ k * ξ l) =
        fun ξ ↦ ∏ u ∈ (Finset.univ : Finset (Fin 4)), ξ (![i, j, k, l] u) := funext fun ξ ↦ by
      rw [Fin.prod_univ_four]; simp [mul_assoc]
    exact (hfun ▸ h).const_mul (L i j * L k l)
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint4 i j k l]
  have hterm : ∀ i : ι,
      ∫ ξ, ∑ j, ∑ k, ∑ l, L i j * L k l * (ξ i * ξ j * ξ k * ξ l) ∂(multivariateGaussian 0 X) =
      ∑ j, ∑ k, ∑ l, L i j * L k l * (X i j * X k l + X i k * X j l + X i l * X j k) := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ hint4 i j k l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint4 i j k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint4 i j k l]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [integral_const_mul, integral_four_eval_multivariateGaussian_zero hX i j k l]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have hXsymm : ∀ a b, X b a = X a b := fun a b ↦ by simpa using hX.isHermitian.apply a b
  have hLsymm : ∀ a b, L b a = L a b := fun a b ↦ by simpa using hL.apply a b
  have hS1 : (∑ i, ∑ j, ∑ k, ∑ l, L i j * L k l * (X i j * X k l)) = ((L * X).trace) ^ 2 := by
    have htr : (L * X).trace = ∑ i, ∑ j, L i j * X i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hXsymm]
    rw [htr, hsq_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS3 : (∑ i, ∑ j, ∑ k, ∑ l, L i j * L k l * (X i l * X j k)) =
      ((L * X) * (L * X)).trace := by
    calc ∑ i, ∑ j, ∑ k, ∑ l, L i j * L k l * (X i l * X j k)
        = ∑ i, ∑ k, ∑ j, ∑ l, (L i j * X j k) * (L k l * X l i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun l _ ↦ by rw [hXsymm i l]; ring
      _ = ∑ i, ∑ k, (∑ j, L i j * X j k) * (∑ l, L k l * X l i) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ((L * X) * (L * X)).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hS2 : (∑ i, ∑ j, ∑ k, ∑ l, L i j * L k l * (X i k * X j l)) =
      ((L * X) * (L * X)).trace := by
    rw [← hS3]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hLsymm l k]
  rw [hS1, hS2, hS3]; ring

/-- Frobenius-norm reformulation of the Isserlis quadratic objective (Appendix F.3, Example 11):
when `L` is PSD and `X` is symmetric,
`Tr(L X)² + 2 Tr((L X)²) = Tr(L X)² + 2 ‖L^{1/2} X L^{1/2}‖_F²`. -/
theorem isserlis_quadForm_sq_frobenius {L X : Matrix ι ι ℝ} (hL : L.PosSemidef)
    (hX : X.IsHermitian) :
    ((L * X).trace) ^ 2 + 2 * ((L * X) * (L * X)).trace =
      ((L * X).trace) ^ 2 + 2 * (matrixSchattenNorm 2 (CFC.sqrt L * X * CFC.sqrt L)) ^ 2 := by
  congr 2
  rw [matrixSchattenNorm_two_sq_of_isHermitian (Matrix.isHermitian_sqrt_mul_mul_sqrt L hX),
    hL.trace_sqrt_mul_mul_sqrt_mul_self X]
  calc ((L * X) * (L * X)).trace
      = (L * (X * L * X)).trace := by simp only [Matrix.mul_assoc]
    _ = (X * L * X * L).trace := Matrix.trace_mul_comm _ _

end IsserlisQuadratic

end Papers.arxiv_2601_17145
