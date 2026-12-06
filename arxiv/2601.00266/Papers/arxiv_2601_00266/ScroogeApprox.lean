module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266 (v3), https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.HaarSphereMoment
public import Papers.arxiv_2601_00266.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.QuadraticDiscriminant
import Papers.arxiv_2601_00266.MomentApprox
import Papers.arxiv_2601_00266.NegativeMoments
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Additive and Relative Scrooge Approximation Lemma

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, Sec. II.C `lemma:scrooge_approx` and
App. B `lemma:app_scrooge_approx`, lines 404–407 and 1308–1408): additive trace-norm bounds
and relative operator-order bounds comparing the normalized Scrooge `k`-th moment operator
`scroogeMoment σ k` against its unnormalized proxy `unnormalizedScroogeMoment σ k`, together
with the reusable weighted Haar `k`-th moment operator `weightedHaarMoment σ k p` and a concrete
non-maximally-mixed density-matrix non-vacuity witness.

## Main declarations
* `traceNorm_scroogeMoment_sub_unnormalized_le_integral`,
  `traceNorm_scroogeMoment_sub_unnormalized_sharp`,
  `traceNorm_scroogeMoment_sub_unnormalized_le`,
  `isAdditiveScroogeDesign_unnormalizedScroogeMoment`:
  additive `O(k ‖σ‖₂)` Scrooge approximation bounds.
* `weightedHaarMoment`, `ae_scroogeWeight_pos`, `scroogeMoment_eq_conj_weightedHaarMoment`,
  `symSubspaceDim_pow_four_le`, `integral_one_sub_scroogeWeight_pow_sq_le`,
  `isRelativeOperatorApprox_weightedHaarMoment`:
  weighted Haar moment operator and `O(4^k p ‖σ‖₂)` relative approximation to `haarStateMoment`.
* `isRelativeOperatorApprox_scroogeMoment_unnormalized`,
  `isRelativeOperatorApprox_symm_of_le_half`,
  `isRelativeScroogeDesign_unnormalizedScroogeMoment`, `scroogeApprox_witness`:
  relative `O(4^k k ‖σ‖₂)` Scrooge design bounds and intended-domain non-vacuity witness.

## Formalization Notes
None.
-/

public section
noncomputable section

open MeasureTheory Metric TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

/-! ### Elementary analytic and combinatorial helpers -/

private lemma integral_sub_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c : Ω → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    ∫ ω, (a ω - b ω + c ω) ∂μ = (∫ ω, a ω ∂μ) - (∫ ω, b ω ∂μ) + ∫ ω, c ω ∂μ := by
  have hab : Integrable (fun ω ↦ a ω - b ω) μ := ha.sub hb
  rw [integral_add hab hc, integral_sub ha hb]

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have hA : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hdisc := discrim_le_zero (a := ∫ ω, f ω ^ 2 ∂μ) (b := -(2 * ∫ ω, f ω * g ω ∂μ))
    (c := ∫ ω, g ω ^ 2 ∂μ) fun t ↦ by
      have h := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (t * f ω - g ω)
      rw [show (fun ω ↦ (t * f ω - g ω) ^ 2) = fun ω ↦
          t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω) + g ω ^ 2 from funext fun _ ↦ by ring,
        integral_sub_add (hf2.const_mul _) (hfg.const_mul _) hg2,
        integral_const_mul, integral_const_mul] at h; linarith
  have hB2 : (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ := by
    unfold discrim at hdisc; linarith
  rw [← Real.sqrt_mul hA]
  exact (le_abs_self _).trans <| by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hB2

private lemma two_mul_choose_two_le_sq (n : ℕ) : 2 * Nat.choose n 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.mul_div_le (n * (n - 1)) 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))

private lemma continuous_scroogeOverlap {d : Type*} [Fintype d] (σ : Matrix d d ℂ) :
    Continuous (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeOverlap σ φ.val.ofLp) := by
  rw [show (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeOverlap σ φ.val.ofLp) =
      fun φ ↦ (∑ i : d, star (φ.val i) * ∑ j : d, σ i j * φ.val j).re from
    funext fun φ ↦ by simp [scroogeOverlap_def, dotProduct, Matrix.mulVec]]
  exact Complex.continuous_re.comp <| continuous_finsetSum _ fun i _ ↦
    (continuous_star.comp ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)).mul
      (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val))

private lemma continuous_scroogeWeight {d : Type*} [Fintype d] (σ : Matrix d d ℂ) :
    Continuous (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeWeight σ φ.val.ofLp) := by
  rw [show (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeWeight σ φ.val.ofLp) =
      fun φ ↦ (Fintype.card d : ℝ) * scroogeOverlap σ φ.val.ofLp from
    funext fun _ ↦ scroogeWeight_def _ _]
  exact continuous_const.mul (continuous_scroogeOverlap σ)

private lemma continuous_tensorPower_pureState {d : Type*} [Fintype d] (k : ℕ) (I J : Fin k → d) :
    Continuous (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      (tensorPower k (pureStateProjector φ.val.ofLp)) I J) := by
  simp_rw [tensorPower_apply, pureStateProjector_apply]
  exact continuous_finsetProd _ fun r _ ↦
    ((EuclideanSpace.proj (I r)).continuous.comp continuous_subtype_val).mul
      (continuous_star.comp ((EuclideanSpace.proj (J r)).continuous.comp continuous_subtype_val))

private lemma integrable_of_continuous_sphere {d E : Type*} [Fintype d] [NormedAddCommGroup E]
    {f : sphere (0 : EuclideanSpace ℂ d) 1 → E} (hf : Continuous f) :
    Integrable f (uniformSphereMeasure (EuclideanSpace ℂ d)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma norm_tensorPower_pureState_le_one {d : Type*} (k : ℕ)
    {ψ : d → ℂ} (hψ : ∀ i : d, ‖ψ i‖ ≤ 1) (I J : Fin k → d) :
    ‖(tensorPower k (pureStateProjector ψ)) I J‖ ≤ 1 := by
  rw [tensorPower_apply, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_).trans_eq
    Finset.prod_const_one
  rw [pureStateProjector_apply, norm_mul, norm_star]
  nlinarith [hψ (I r), hψ (J r), norm_nonneg (ψ (J r))]

private lemma hsNorm_le_one_of_isDensityMatrix {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) : hsNorm σ ≤ 1 :=
  (hsNorm_le_traceNorm σ).trans_eq <| by
    rw [traceNorm_of_posSemidef hσ.posSemidef, hσ.trace, Complex.one_re]

private lemma norm_pos_of_isDensityMatrix {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) : 0 < ‖σ‖ :=
  norm_pos_iff.mpr fun h0 ↦ by
    have ht := hσ.trace; rw [h0, Matrix.trace_zero] at ht; exact zero_ne_one ht

private lemma floor_inv_norm_ge_of_hsNorm_bound {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) {c : ℕ}
    (hc : (c : ℝ) * hsNorm σ ≤ 1) : c ≤ Nat.floor ‖σ‖⁻¹ := by
  have hpos := norm_pos_of_isDensityMatrix hσ
  have hop : ‖σ‖ ≤ hsNorm σ := by rw [← opNorm_def]; exact opNorm_le_hsNorm σ
  have hle : (c : ℝ) * ‖σ‖ ≤ 1 := (mul_le_mul_of_nonneg_left hop (Nat.cast_nonneg c)).trans hc
  exact Nat.le_floor (by rw [← one_div, le_div_iff₀ hpos]; linarith)

/-! ### 1. Additive-error Scrooge approximation (`lemma:scrooge_approx`, App. B) -/

section AdditiveScroogeApprox
variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma sum_norm_sq_scroogeState_eq_one {σ : Matrix d d ℂ} (hσ : σ.PosSemidef)
    {φ : d → ℂ} (hφ : scroogeOverlap σ φ ≠ 0) : ∑ i : d, ‖scroogeState σ φ i‖ ^ 2 = 1 := by
  have hpos : 0 < scroogeOverlap σ φ := lt_of_le_of_ne (scroogeOverlap_nonneg hσ φ) hφ.symm
  simp only [scroogeState_apply, norm_mul, mul_pow, ← Finset.mul_sum,
    ← scroogeOverlap_eq_norm_sq_scroogeDistortVec hσ φ, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt hpos.le, inv_mul_cancel₀ hφ]

private lemma integrable_scroogeMoment_entry {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (k : ℕ)
    (I J : Fin k → d) :
    Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      (scroogeWeight σ φ.val.ofLp : ℂ) *
        (tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))) I J)
      (uniformSphereMeasure (EuclideanSpace ℂ d)) := by
  have hmeas_dist (i : d) : Measurable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      scroogeDistortVec σ φ.val.ofLp i) := by
    have hcont : Continuous (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
        ∑ j : d, sqrtDensity σ i j * φ.val j) :=
      continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)
    simpa only [scroogeDistortVec_apply, Matrix.mulVec, dotProduct] using hcont.measurable
  have hmeas_sc (i : d) : Measurable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      scroogeState σ φ.val.ofLp i) := by
    simp only [scroogeState_apply]
    exact ((Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (continuous_scroogeOverlap σ).measurable)).inv).mul
      (hmeas_dist i)
  have hmeas : Measurable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      (scroogeWeight σ φ.val.ofLp : ℂ) *
        (tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))) I J) := by
    simp_rw [tensorPower_apply, pureStateProjector_apply]
    exact (Complex.continuous_ofReal.measurable.comp (continuous_scroogeWeight σ).measurable).mul
      (Finset.measurable_prod _ fun r _ ↦
        (hmeas_sc (I r)).mul (continuous_star.measurable.comp (hmeas_sc (J r))))
  refine (integrable_of_continuous_sphere (continuous_scroogeWeight σ)).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun φ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (scroogeWeight_nonneg hσ _)]
  by_cases hφ : scroogeOverlap σ φ.val.ofLp = 0
  · simp [scroogeWeight_def, hφ]
  · have hunit := sum_norm_sq_scroogeState_eq_one hσ hφ
    have hle1 (i : d) : ‖scroogeState σ φ.val.ofLp i‖ ≤ 1 := by
      have hsq : ‖scroogeState σ φ.val.ofLp i‖ ^ 2 ≤ ∑ j : d, ‖scroogeState σ φ.val.ofLp j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ ‖scroogeState σ φ.val.ofLp j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [hunit] at hsq; nlinarith [norm_nonneg (scroogeState σ φ.val.ofLp i)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (norm_tensorPower_pureState_le_one k hle1 I J) (scroogeWeight_nonneg hσ _)

private lemma unnormalizedIntegrand_eq_scroogeWeight_pow {σ : Matrix d d ℂ} (hσ : σ.PosSemidef)
    (k : ℕ) (φ : d → ℂ) :
    tensorPower k (pureStateProjector
      ((Real.sqrt (Fintype.card d) : ℂ) • scroogeDistortVec σ φ)) =
    ((scroogeWeight σ φ ^ k : ℝ) : ℂ) •
      tensorPower k (pureStateProjector (scroogeState σ φ)) := by
  by_cases hφ : scroogeOverlap σ φ = 0
  · cases k with
    | zero => ext I J; simp [tensorPower_apply]
    | succ k =>
      have hv : scroogeDistortVec σ φ = 0 := by
        have hsum := scroogeOverlap_eq_norm_sq_scroogeDistortVec hσ φ; rw [hφ] at hsum; ext i
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          sq_nonneg _).mp hsum.symm i (Finset.mem_univ i)))
      rw [scroogeWeight_def, hφ, mul_zero, zero_pow (Nat.succ_ne_zero k), Complex.ofReal_zero,
        zero_smul, hv, smul_zero, pureStateProjector_zero]
      ext I J; simp [tensorPower_apply, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1)))]
  · have hproj : pureStateProjector
        ((Real.sqrt (Fintype.card d) : ℂ) • scroogeDistortVec σ φ) =
        (scroogeWeight σ φ : ℂ) • pureStateProjector (scroogeState σ φ) := by
      rw [pureStateProjector_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _), pureStateProjector_scroogeState hσ φ,
        pureStateProjector_scroogeDistortVec, smul_smul]
      congr 1; rw [scroogeWeight_def, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hφ), mul_one]
    rw [hproj, tensorPower_smul, Complex.ofReal_pow]

private lemma integrable_unnormalized_entry (σ : Matrix d d ℂ) (k : ℕ) (I J : Fin k → d) :
    Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      (tensorPower k (pureStateProjector
        ((Real.sqrt (Fintype.card d) : ℂ) • scroogeDistortVec σ φ.val.ofLp))) I J)
      (uniformSphereMeasure (EuclideanSpace ℂ d)) := by
  have hcont_v (i : d) : Continuous (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      ((Real.sqrt (Fintype.card d) : ℂ) • scroogeDistortVec σ φ.val.ofLp) i) := by
    simp only [Pi.smul_apply, smul_eq_mul, scroogeDistortVec_apply, Matrix.mulVec, dotProduct]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val))
  refine integrable_of_continuous_sphere ?_
  simp_rw [tensorPower_apply, pureStateProjector_apply]
  exact continuous_finsetProd _ fun r _ ↦ (hcont_v (I r)).mul (continuous_star.comp (hcont_v (J r)))

/-- Integral trace-norm bound `‖ρ_Scrooge^{(k)}(σ) - ρ̃_Scrooge^{(k)}(σ)‖₁ ≤ E[|X - X^k|]`
for any density matrix `σ` and moment `k` (`arXiv:2601.00266v3`, App. B, Eq. (1343)). -/
theorem traceNorm_scroogeMoment_sub_unnormalized_le_integral {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) (k : ℕ) :
    traceNorm (scroogeMoment σ k - unnormalizedScroogeMoment σ k) ≤
      ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
        |scroogeWeight σ φ.val.ofLp - scroogeWeight σ φ.val.ofLp ^ k|
        ∂uniformSphereMeasure (EuclideanSpace ℂ d) := by
  have : Nonempty d := hσ.nonempty
  set μS := uniformSphereMeasure (EuclideanSpace ℂ d)
  let f : sphere (0 : EuclideanSpace ℂ d) 1 → Matrix (Fin k → d) (Fin k → d) ℂ := fun φ ↦
    ((scroogeWeight σ φ.val.ofLp - scroogeWeight σ φ.val.ofLp ^ k : ℝ) : ℂ) •
      tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))
  have hf_eq (φ : sphere (0 : EuclideanSpace ℂ d) 1) (I J : Fin k → d) :
      f φ I J = (scroogeWeight σ φ.val.ofLp : ℂ) *
          (tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))) I J -
        (tensorPower k (pureStateProjector
          ((Real.sqrt (Fintype.card d) : ℂ) • scroogeDistortVec σ φ.val.ofLp))) I J := by
    rw [unnormalizedIntegrand_eq_scroogeWeight_pow hσ.posSemidef k φ.val.ofLp]
    simp only [f, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub]; ring
  have hf_int (I J : Fin k → d) : Integrable (fun φ ↦ f φ I J) μS := by
    simp_rw [hf_eq]
    exact (integrable_scroogeMoment_entry hσ.posSemidef k I J).sub
      (integrable_unnormalized_entry σ k I J)
  have hdiff : scroogeMoment σ k - unnormalizedScroogeMoment σ k =
      Matrix.of fun I J ↦ ∫ φ, f φ I J ∂μS := by
    ext I J
    rw [Matrix.sub_apply, scroogeMoment_apply, unnormalizedScroogeMoment_eq_integral,
      Matrix.of_apply, Matrix.of_apply, ← integral_sub
        (integrable_scroogeMoment_entry hσ.posSemidef k I J)
        (integrable_unnormalized_entry σ k I J)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ (hf_eq φ I J).symm)
  have htn (φ : sphere (0 : EuclideanSpace ℂ d) 1) :
      traceNorm (f φ) = |scroogeWeight σ φ.val.ofLp - scroogeWeight σ φ.val.ofLp ^ k| := by
    simp only [f, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      traceNorm_tensorPower_pureStateProjector]
    by_cases hφ : scroogeOverlap σ φ.val.ofLp = 0
    · cases k <;> simp [scroogeWeight_def, hφ]
    · rw [sum_norm_sq_scroogeState_eq_one hσ.posSemidef hφ, one_pow, mul_one]
  rw [hdiff]
  exact (traceNorm_integral_le f hf_int).trans_eq <|
    integral_congr_ae (Filter.Eventually.of_forall htn)

private lemma one_sub_mul_sum_Ico (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (1 - x) * ∑ j ∈ Finset.Ico 1 k, x ^ j = x - x ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, mul_add, ih]; ring

/-- Sharp additive Scrooge approximation bound (`arXiv:2601.00266v3`, App. B, Eq. (1369)):
vanishes identically at `k = 1` and for the maximally mixed state `σ = I / D`. -/
theorem traceNorm_scroogeMoment_sub_unnormalized_sharp {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {k : ℕ} (hk : 1 ≤ k)
    (hsmall : 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ≤ 1) :
    traceNorm (scroogeMoment σ k - unnormalizedScroogeMoment σ k) ≤
      ((k - 1 : ℕ) : ℝ) *
        Real.sqrt (((Fintype.card d : ℝ) * hsNorm σ ^ 2 - 1) / ((Fintype.card d : ℝ) + 1)) *
        Real.sqrt (1 + 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ^ 2) := by
  have : Nonempty d := hσ.nonempty
  set μS := uniformSphereMeasure (EuclideanSpace ℂ d)
  let X : sphere (0 : EuclideanSpace ℂ d) 1 → ℝ := fun φ ↦ scroogeWeight σ φ.val.ofLp
  let S : sphere (0 : EuclideanSpace ℂ d) 1 → ℝ := fun φ ↦ ∑ j ∈ Finset.Ico 1 k, X φ ^ j
  have hX_cont : Continuous X := continuous_scroogeWeight σ
  have hS_cont : Continuous S := continuous_finsetSum _ fun j _ ↦ (continuous_pow j).comp hX_cont
  have hS_nn (φ) : 0 ≤ S φ :=
    Finset.sum_nonneg fun j _ ↦ pow_nonneg (scroogeWeight_nonneg hσ.posSemidef _) j
  have hfactor (φ) : |X φ - X φ ^ k| = |1 - X φ| * S φ := by
    rw [← one_sub_mul_sum_Ico (X φ) hk, abs_mul, abs_of_nonneg (hS_nn φ)]
  have hcs := integral_mul_le_sqrt_mul_sqrt (μ := μS) (f := fun φ ↦ |1 - X φ|) (g := S)
    (integrable_of_continuous_sphere ((continuous_pow 2).comp
      (continuous_abs.comp (continuous_const.sub hX_cont))))
    (integrable_of_continuous_sphere ((continuous_pow 2).comp hS_cont))
    (integrable_of_continuous_sphere
      ((continuous_abs.comp (continuous_const.sub hX_cont)).mul hS_cont))
  simp_rw [sq_abs] at hcs
  have hS2 : ∫ φ, S φ ^ 2 ∂μS ≤
      ((k - 1 : ℕ) : ℝ) ^ 2 * (1 + 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ^ 2) := by
    have hpt (φ) : S φ ^ 2 ≤ ((k - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Ico 1 k, X φ ^ (2 * j) := by
      simpa only [Nat.card_Ico, ← pow_mul, mul_comm _ 2] using
        sq_sum_le_card_mul_sum_sq (s := Finset.Ico 1 k) (f := fun j ↦ X φ ^ j)
    have hterm (j : ℕ) (hj : j ∈ Finset.Ico 1 k) :
        ∫ φ, X φ ^ (2 * j) ∂μS ≤ 1 + 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ^ 2 := by
      have hjle : 2 * j ≤ 2 * (k - 1) := by have := (Finset.mem_Ico.mp hj).2; omega
      have hch : (Nat.choose (2 * j) 2 : ℝ) ≤ (Nat.choose (2 * (k - 1)) 2 : ℝ) :=
        Nat.cast_le.mpr (Nat.choose_le_choose 2 hjle)
      have hr : (Nat.choose (2 * j) 2 : ℝ) * hsNorm σ ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_right hch (hsNorm_nonneg σ); linarith
      have hmom := integral_scroogeWeight_pow_le hσ (2 * j) (by linarith)
      have hdiv : (Nat.choose (2 * j) 2 : ℝ) * hsNorm σ ^ 2 /
          (1 - (Nat.choose (2 * j) 2 : ℝ) * hsNorm σ) ≤
          2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ^ 2 := by
        rw [div_le_iff₀ (by linarith)]
        have h1 : (Nat.choose (2 * j) 2 : ℝ) * hsNorm σ ^ 2 ≤
            (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ^ 2 :=
          mul_le_mul_of_nonneg_right hch (sq_nonneg _)
        have h2 : (1 : ℝ) / 2 ≤ 1 - (Nat.choose (2 * j) 2 : ℝ) * hsNorm σ := by linarith
        have hnn : 0 ≤ (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ^ 2 := by positivity
        nlinarith
      linarith
    have hint_j (j : ℕ) : Integrable (fun φ ↦ X φ ^ (2 * j)) μS :=
      integrable_of_continuous_sphere ((continuous_pow (2 * j)).comp hX_cont)
    have hint_rhs : Integrable (fun φ ↦ ((k - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Ico 1 k, X φ ^ (2 * j))
        μS := (integrable_finsetSum _ fun j _ ↦ hint_j j).const_mul _
    calc ∫ φ, S φ ^ 2 ∂μS
        ≤ ∫ φ, ((k - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Ico 1 k, X φ ^ (2 * j) ∂μS :=
          integral_mono (integrable_of_continuous_sphere ((continuous_pow 2).comp hS_cont))
            hint_rhs hpt
      _ = ((k - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Ico 1 k, ∫ φ, X φ ^ (2 * j) ∂μS := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_j j]
      _ ≤ ((k - 1 : ℕ) : ℝ) * ∑ _j ∈ Finset.Ico 1 k,
            (1 + 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg _)
      _ = ((k - 1 : ℕ) : ℝ) ^ 2 *
            (1 + 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ^ 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
  calc traceNorm (scroogeMoment σ k - unnormalizedScroogeMoment σ k)
      ≤ ∫ φ, |X φ - X φ ^ k| ∂μS := traceNorm_scroogeMoment_sub_unnormalized_le_integral hσ k
    _ = ∫ φ, |1 - X φ| * S φ ∂μS := integral_congr_ae (Filter.Eventually.of_forall hfactor)
    _ ≤ Real.sqrt (∫ φ, (1 - X φ) ^ 2 ∂μS) * Real.sqrt (∫ φ, S φ ^ 2 ∂μS) := hcs
    _ = Real.sqrt (((Fintype.card d : ℝ) * hsNorm σ ^ 2 - 1) / ((Fintype.card d : ℝ) + 1)) *
          Real.sqrt (∫ φ, S φ ^ 2 ∂μS) := by rw [integral_one_sub_scroogeWeight_sq hσ]
    _ ≤ Real.sqrt (((Fintype.card d : ℝ) * hsNorm σ ^ 2 - 1) / ((Fintype.card d : ℝ) + 1)) *
          Real.sqrt (((k - 1 : ℕ) : ℝ) ^ 2 *
            (1 + 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS2) (Real.sqrt_nonneg _)
    _ = ((k - 1 : ℕ) : ℝ) *
          Real.sqrt (((Fintype.card d : ℝ) * hsNorm σ ^ 2 - 1) / ((Fintype.card d : ℝ) + 1)) *
          Real.sqrt (1 + 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]; ring

/-- Additive `O(k ‖σ‖₂)` Scrooge approximation (`arXiv:2601.00266v3`, App. B, Eq. (1317)):
under `4 k² ‖σ‖₂ ≤ 1`, `‖ρ_Scrooge^{(k)}(σ) - ρ̃_Scrooge^{(k)}(σ)‖₁ ≤ 2 k ‖σ‖₂`. -/
theorem traceNorm_scroogeMoment_sub_unnormalized_le {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix)
    {k : ℕ} (hsmall : 4 * (k : ℝ) ^ 2 * hsNorm σ ≤ 1) :
    traceNorm (scroogeMoment σ k - unnormalizedScroogeMoment σ k) ≤ 2 * (k : ℝ) * hsNorm σ := by
  have : Nonempty d := hσ.nonempty
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : scroogeMoment σ 0 = unnormalizedScroogeMoment σ 0 := by
      ext I J
      rw [scroogeMoment_apply, unnormalizedScroogeMoment_def, pow_zero, one_smul]
      have h1 (M : Matrix d d ℂ) : tensorPower 0 M = 1 := by
        ext a b; simp [tensorPower_apply, Subsingleton.elim a b, Matrix.one_apply]
      have hH : Matrix.haarStateMoment d 0 = 1 := by
        ext a b
        simp [Matrix.haarStateMoment_apply, Subsingleton.elim a b, Matrix.one_apply,
          show ∀ x : Equiv.Perm (Fin 0), (fun r ↦ b (x r)) = b from fun _ ↦ Subsingleton.elim _ _]
      rw [h1, hH, Matrix.one_mul, Matrix.one_mul, Subsingleton.elim I J, Matrix.one_apply_eq]
      simp only [tensorPower_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rw [integral_scroogeWeight_eq_trace hσ.posSemidef, hσ.trace]
    rw [hzero, sub_self, traceNorm_zero]; simp
  · have hch : 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
      have hnat : 2 * Nat.choose (2 * (k - 1)) 2 ≤ 4 * k ^ 2 :=
        (two_mul_choose_two_le_sq (2 * (k - 1))).trans (by
          rw [mul_pow]; exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.sub_le k 1) 2))
      exact_mod_cast hnat
    have hsm : 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hch (hsNorm_nonneg σ)).trans hsmall
    have hvar : Real.sqrt (((Fintype.card d : ℝ) * hsNorm σ ^ 2 - 1) /
        ((Fintype.card d : ℝ) + 1)) ≤ hsNorm σ := by
      conv_rhs => rw [← Real.sqrt_sq (hsNorm_nonneg σ)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Fintype.card d : ℝ) + 1)]
      nlinarith [sq_nonneg (hsNorm σ)]
    have hsec : Real.sqrt (1 + 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ^ 2) ≤ 2 := by
      have h1 : 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ^ 2 ≤ 1 := by
        have hnn : 0 ≤ 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ :=
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _)) (hsNorm_nonneg σ)
        have hle := mul_le_mul_of_nonneg_left (hsNorm_le_one_of_isDensityMatrix hσ) hnn
        nlinarith
      exact (Real.sqrt_le_sqrt (by linarith : _ ≤ (2 : ℝ) ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    calc traceNorm (scroogeMoment σ k - unnormalizedScroogeMoment σ k)
        ≤ ((k - 1 : ℕ) : ℝ) *
            Real.sqrt (((Fintype.card d : ℝ) * hsNorm σ ^ 2 - 1) / ((Fintype.card d : ℝ) + 1)) *
            Real.sqrt (1 + 2 * (Nat.choose (2 * (k - 1)) 2 : ℝ) * hsNorm σ ^ 2) :=
          traceNorm_scroogeMoment_sub_unnormalized_sharp hσ hk hsm
      _ ≤ (k : ℝ) * hsNorm σ * 2 :=
          mul_le_mul (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le k 1)) hvar (Real.sqrt_nonneg _)
            (Nat.cast_nonneg _)) hsec (Real.sqrt_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (hsNorm_nonneg σ))
      _ = 2 * (k : ℝ) * hsNorm σ := by ring

/-- Additive Scrooge `k`-design guarantee for the unnormalized Scrooge moment
(`arXiv:2601.00266v3`, Sec. II.C `lemma:scrooge_approx` and App. B `lemma:app_scrooge_approx`). -/
theorem isAdditiveScroogeDesign_unnormalizedScroogeMoment {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {k : ℕ} (hsmall : 4 * (k : ℝ) ^ 2 * hsNorm σ ≤ 1) :
    IsAdditiveScroogeDesign (unnormalizedScroogeMoment σ k) (scroogeMoment σ k)
      ((k : ℝ) * hsNorm σ) := by
  rw [isAdditiveScroogeDesign_def, traceDist_def, traceNorm_sub_comm]
  linarith [traceNorm_scroogeMoment_sub_unnormalized_le hσ hsmall]

end AdditiveScroogeApprox

/-! ### 2. Weighted Haar moments and relative-error Scrooge approximation -/

section WeightedHaarMoment
variable {d : Type*} [Fintype d]

/-- Weighted Haar `k`-th moment
`E_{φ ~ Haar}[(D ⟨φ|σ|φ⟩)^{-p} (|φ⟩⟨φ|)^{⊗ k}]`. -/
def weightedHaarMoment (σ : Matrix d d ℂ) (k p : ℕ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  Matrix.of fun I J ↦
    ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
      ((scroogeWeight σ φ.val.ofLp) ^ (-(p : ℤ)) : ℝ) •
        (tensorPower k (pureStateProjector φ.val.ofLp)) I J
      ∂uniformSphereMeasure (EuclideanSpace ℂ d)

/-- Definitional expansion of `weightedHaarMoment`. -/
theorem weightedHaarMoment_def (σ : Matrix d d ℂ) (k p : ℕ) :
    weightedHaarMoment σ k p = Matrix.of fun I J ↦
      ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
        ((scroogeWeight σ φ.val.ofLp) ^ (-(p : ℤ)) : ℝ) •
          (tensorPower k (pureStateProjector φ.val.ofLp)) I J
        ∂uniformSphereMeasure (EuclideanSpace ℂ d) := by rfl

/-- Entrywise evaluation of `weightedHaarMoment`. -/
@[simp, grind =] theorem weightedHaarMoment_apply (σ : Matrix d d ℂ) (k p : ℕ)
    (I J : Fin k → d) :
    weightedHaarMoment σ k p I J =
      ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
        ((scroogeWeight σ φ.val.ofLp) ^ (-(p : ℤ)) : ℝ) •
          (tensorPower k (pureStateProjector φ.val.ofLp)) I J
        ∂uniformSphereMeasure (EuclideanSpace ℂ d) := by rfl

/-- At `p = 0`, `weightedHaarMoment σ k 0` equals `Matrix.haarStateMoment d k`. -/
theorem weightedHaarMoment_zero_right [DecidableEq d] [Nonempty d] (σ : Matrix d d ℂ) (k : ℕ) :
    weightedHaarMoment σ k 0 = Matrix.haarStateMoment d k := by
  ext I J
  simpa only [weightedHaarMoment_apply, Nat.cast_zero, neg_zero, zpow_zero, one_smul,
    tensorPower_apply, pureStateProjector_apply, Matrix.of_apply] using
    congrFun (congrFun (Matrix.integral_uniformSphereMeasure_tensorPower_pureState (d := d) k) I) J

/-- Every weighted Haar moment operator `weightedHaarMoment σ k p` is Hermitian. -/
theorem isHermitian_weightedHaarMoment (σ : Matrix d d ℂ) (k p : ℕ) :
    (weightedHaarMoment σ k p).IsHermitian := by
  ext I J
  change (starRingEnd ℂ) (∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
    ((scroogeWeight σ φ.val.ofLp) ^ (-(p : ℤ)) : ℝ) •
      (tensorPower k (pureStateProjector φ.val.ofLp)) J I
    ∂uniformSphereMeasure (EuclideanSpace ℂ d)) = _
  rw [← integral_conj]; congr 1; funext φ
  rw [Complex.real_smul, map_mul, Complex.conj_ofReal, ← Complex.real_smul]; congr 1
  exact congrFun (congrFun (isHermitian_tensorPower k (isHermitian_pureStateProjector _)).eq I) J

/-- Left multiplication by `Matrix.symSubspaceProj d k` fixes `weightedHaarMoment σ k p`. -/
theorem symSubspaceProj_mul_weightedHaarMoment [DecidableEq d] (σ : Matrix d d ℂ) (k p : ℕ) :
    Matrix.symSubspaceProj d k * weightedHaarMoment σ k p = weightedHaarMoment σ k p := by
  rw [Matrix.symSubspaceProj_def, Matrix.smul_mul, Finset.sum_mul]
  have hperm (π : Equiv.Perm (Fin k)) :
      Matrix.replicaPerm (d := d) π * weightedHaarMoment σ k p = weightedHaarMoment σ k p := by
    ext I J
    simp only [Matrix.mul_apply, Matrix.replicaPerm_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, weightedHaarMoment_apply]
    congr 1; funext φ; congr 1
    simp only [tensorPower_apply, pureStateProjector_apply, Finset.prod_mul_distrib]
    exact congrArg (· * _) (Equiv.prod_comp π (fun r ↦ φ.val (I r)))
  simp_rw [hperm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]

/-- Right multiplication by `Matrix.symSubspaceProj d k` fixes `weightedHaarMoment σ k p`. -/
theorem weightedHaarMoment_mul_symSubspaceProj [DecidableEq d] (σ : Matrix d d ℂ) (k p : ℕ) :
    weightedHaarMoment σ k p * Matrix.symSubspaceProj d k = weightedHaarMoment σ k p := by
  have h := congrArg Matrix.conjTranspose (symSubspaceProj_mul_weightedHaarMoment σ k p)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_symSubspaceProj,
    (isHermitian_weightedHaarMoment σ k p).eq] using h

/-- For any density matrix `σ`, `scroogeWeight σ φ > 0` almost surely under the complex Haar
sphere measure. -/
theorem ae_scroogeWeight_pos {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) :
    ∀ᵐ φ ∂uniformSphereMeasure (EuclideanSpace ℂ d), 0 < scroogeWeight σ φ.val.ofLp := by
  classical
  have : Nonempty d := hσ.nonempty
  set μS := uniformSphereMeasure (EuclideanSpace ℂ d)
  set ev := hσ.isHermitian.eigenvalues
  have hev0 : ∀ i : d, 0 ≤ ev i := hσ.posSemidef.eigenvalues_nonneg
  have hevsum : ∑ i : d, ev i = 1 := by
    have hre := congrArg Complex.re hσ.isHermitian.trace_eq_sum_eigenvalues
    rw [hσ.trace, Complex.one_re] at hre; simpa [Complex.re_sum] using hre.symm
  have hex : ∃ i₀ : d, 0 < ev i₀ := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ le_antisymm (hall i) (hev0 i)]
  obtain ⟨i₀, hi₀⟩ := hex
  have hae_coord : ∀ᵐ φ ∂μS, 0 < ‖φ.val i₀‖ ^ 2 := by
    let s : Finset d := {i₀}
    by_cases hsc : sᶜ.Nonempty
    · have hsum_pos : ∀ᵐ φ ∂μS, 0 < ∑ i ∈ s, ‖φ.val i‖ ^ 2 := by
        refine ae_of_ae_map (by fun_prop : Measurable fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
          ∑ i ∈ s, ‖φ.val i‖ ^ 2).aemeasurable ?_
        rw [map_sum_norm_sq_uniformSphereMeasure (Finset.singleton_nonempty i₀) hsc]
        filter_upwards [ae_mem_Ioo_betaMeasure (s.card : ℝ) (sᶜ.card : ℝ)] with x hx using hx.1
      filter_upwards [hsum_pos] with φ hφ; simpa [s] using hφ
    · refine Filter.Eventually.of_forall fun φ ↦ ?_
      have huniv : s = Finset.univ := by
        ext i; simp only [Finset.mem_univ, iff_true]; by_contra hi
        exact hsc ⟨i, Finset.mem_compl.mpr hi⟩
      have h1 : ∑ i : d, ‖φ.val i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp φ.2, one_pow]
      rw [← Finset.sum_singleton (f := fun i ↦ ‖φ.val i‖ ^ 2) i₀,
        show ({i₀} : Finset d) = s from rfl, huniv, h1]
      exact zero_lt_one
  let ind : ℝ → ℝ := fun t ↦ if t ≤ 0 then 1 else 0
  have hind_m : Measurable ind := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hg_int : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      ind (scroogeOverlap σ φ.val.ofLp)) μS :=
    (integrable_const (1 : ℝ)).mono'
      (hind_m.comp (continuous_scroogeOverlap σ).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun φ ↦ by dsimp only [ind]; split_ifs <;> norm_num)
  have hzero : ∫ φ, ind (scroogeOverlap σ φ.val.ofLp) ∂μS = 0 := by
    simp_rw [scroogeOverlap_def]
    rw [integral_comp_re_quadForm_uniformSphereMeasure hσ.isHermitian ind]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_coord] with φ hφ
    have hpos : 0 < ∑ i : d, ev i * ‖φ.val i‖ ^ 2 :=
      lt_of_lt_of_le (mul_pos hi₀ hφ)
        (Finset.single_le_sum (f := fun i ↦ ev i * ‖φ.val i‖ ^ 2)
          (fun i _ ↦ mul_nonneg (hev0 i) (sq_nonneg _)) (Finset.mem_univ i₀))
    change ind (∑ i : d, ev i * ‖φ.val i‖ ^ 2) = 0
    simp [ind, not_le.mpr hpos]
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun φ ↦ by dsimp only [ind]; split_ifs <;> norm_num)
    hg_int).mp hzero
  filter_upwards [hae0] with φ hφ
  have hov : 0 < scroogeOverlap σ φ.val.ofLp := by
    by_contra hle; simp [ind, not_lt.mp hle] at hφ
  rw [scroogeWeight_def]; exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hov

/-- Entrywise integrability of the `weightedHaarMoment σ k p` integrand for `p < ⌊‖σ‖⁻¹⌋`. -/
theorem integrable_weightedHaarMoment_entry [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {k p : ℕ} (hp : p < Nat.floor ‖σ‖⁻¹) (I J : Fin k → d) :
    Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      ((scroogeWeight σ φ.val.ofLp) ^ (-(p : ℤ)) : ℝ) •
        (tensorPower k (pureStateProjector φ.val.ofLp)) I J)
      (uniformSphereMeasure (EuclideanSpace ℂ d)) := by
  have hdom : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      (scroogeWeight σ φ.val.ofLp) ^ (-(p : ℤ)))
      (uniformSphereMeasure (EuclideanSpace ℂ d)) := by
    simpa only [scroogeWeight_def, scroogeOverlap_def] using
      integrable_scroogeOverlap_zpow_neg hσ hp
  have hmeas : AEStronglyMeasurable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      ((scroogeWeight σ φ.val.ofLp) ^ (-(p : ℤ)) : ℝ) •
        (tensorPower k (pureStateProjector φ.val.ofLp)) I J)
      (uniformSphereMeasure (EuclideanSpace ℂ d)) :=
    (((continuous_scroogeWeight σ).measurable.pow_const (-(p : ℤ))).aestronglyMeasurable).smul
      (continuous_tensorPower_pureState k I J).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun φ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (scroogeWeight_nonneg hσ.posSemidef _) _)]
  have hcoord (i : d) : ‖φ.val.ofLp i‖ ≤ 1 := by
    have h1 := PiLp.norm_apply_le φ.val i; rwa [mem_sphere_zero_iff_norm.mp φ.2] at h1
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (norm_tensorPower_pureState_le_one k hcoord I J)
    (zpow_nonneg (scroogeWeight_nonneg hσ.posSemidef _) _)

/-- Exact conjugation identity expressing `scroogeMoment σ k` from `weightedHaarMoment σ k (k - 1)`
(`arXiv:2601.00266v3`, App. B, lines 1375–1379). -/
theorem scroogeMoment_eq_conj_weightedHaarMoment [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {k : ℕ} (hk : 1 ≤ k) (hkm : k - 1 < Nat.floor ‖σ‖⁻¹) :
    scroogeMoment σ k =
      ((Fintype.card d : ℂ) ^ k) •
        (tensorPower k (sqrtDensity σ) * weightedHaarMoment σ k (k - 1) *
          tensorPower k (sqrtDensity σ)) := by
  have : Nonempty d := hσ.nonempty
  set μS := uniformSphereMeasure (EuclideanSpace ℂ d)
  set S := tensorPower k (sqrtDensity σ)
  rw [scroogeMoment_eq_integral_scroogeIntegrand hσ.posSemidef k]
  ext I J
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hint (K L : Fin k → d) : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      S I K * ((((scroogeWeight σ φ.val.ofLp) ^ (-((k - 1 : ℕ) : ℤ)) : ℝ) •
        (tensorPower k (pureStateProjector φ.val.ofLp)) K L) * S L J)) μS :=
    ((integrable_weightedHaarMoment_entry hσ hkm K L).mul_const (S L J)).const_mul (S I K)
  have hsum_eq : ∑ K : Fin k → d, ∑ L : Fin k → d,
      S I K * weightedHaarMoment σ k (k - 1) K L * S L J =
      ∫ φ, ∑ K : Fin k → d, ∑ L : Fin k → d,
        S I K * ((((scroogeWeight σ φ.val.ofLp) ^ (-((k - 1 : ℕ) : ℤ)) : ℝ) •
          (tensorPower k (pureStateProjector φ.val.ofLp)) K L) * S L J) ∂μS := by
    rw [integral_finsetSum _ fun K _ ↦ integrable_finsetSum _ fun L _ ↦ hint K L]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [integral_finsetSum _ fun L _ ↦ hint K L]
    exact Finset.sum_congr rfl fun L _ ↦ by
      rw [weightedHaarMoment_apply, integral_const_mul, integral_mul_const, mul_assoc]
  rw [hsum_eq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_scroogeWeight_pos hσ] with φ hXpos
  have hDne : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hscalar : (Fintype.card d : ℂ) ^ k *
      ((scroogeWeight σ φ.val.ofLp ^ (-((k - 1 : ℕ) : ℤ)) : ℝ) : ℂ) =
      (Fintype.card d : ℂ) * (scroogeOverlap σ φ.val.ofLp : ℂ) ^ (1 - (k : ℤ)) := by
    rw [Complex.ofReal_zpow, scroogeWeight_def, Complex.ofReal_mul, Complex.ofReal_natCast,
      mul_zpow, ← mul_assoc, ← zpow_natCast (Fintype.card d : ℂ) k, ← zpow_add₀ hDne,
      show (k : ℤ) + -((k - 1 : ℕ) : ℤ) = 1 by omega, zpow_one,
      show -((k - 1 : ℕ) : ℤ) = 1 - (k : ℤ) by omega]
  have hmat : (∑ K : Fin k → d, ∑ L : Fin k → d,
      S I K * ((((scroogeWeight σ φ.val.ofLp) ^ (-((k - 1 : ℕ) : ℤ)) : ℝ) •
        (tensorPower k (pureStateProjector φ.val.ofLp)) K L) * S L J)) =
      ((scroogeWeight σ φ.val.ofLp ^ (-((k - 1 : ℕ) : ℤ)) : ℝ) : ℂ) *
        (tensorPower k (sqrtDensity σ * pureStateProjector φ.val.ofLp * sqrtDensity σ)) I J := by
    rw [← tensorPower_mul, ← tensorPower_mul]
    simp only [S, Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmat, ← mul_assoc, hscalar, scroogeIntegrand_apply]

/-- Symmetric-subspace dimension fourth-power inequality `D_k^4 ≤ 4^{4 k} D_{4 k}`. -/
theorem symSubspaceDim_pow_four_le (D k : ℕ) :
    (Matrix.symSubspaceDim D k : ℝ) ^ 4 ≤
      (4 : ℝ) ^ (4 * k) * (Matrix.symSubspaceDim D (4 * k) : ℝ) := by
  have hfac : ∀ n : ℕ, (4 * n).factorial ≤ 4 ^ (4 * n) * n.factorial ^ 4 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : (4 * (n + 1)).factorial =
          (4 * n + 4) * (4 * n + 3) * (4 * n + 2) * (4 * n + 1) * (4 * n).factorial := by
        rw [show 4 * (n + 1) = 4 * n + 4 by ring]; simp only [Nat.factorial_succ]; ring
      have h4 : (4 * n + 4) * (4 * n + 3) * (4 * n + 2) * (4 * n + 1) ≤ (4 * (n + 1)) ^ 4 := by
        calc (4 * n + 4) * (4 * n + 3) * (4 * n + 2) * (4 * n + 1)
            ≤ (4 * (n + 1)) * (4 * (n + 1)) * (4 * (n + 1)) * (4 * (n + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
                (by omega)
          _ = (4 * (n + 1)) ^ 4 := by ring
      calc (4 * (n + 1)).factorial
          = (4 * n + 4) * (4 * n + 3) * (4 * n + 2) * (4 * n + 1) * (4 * n).factorial := hstep
        _ ≤ (4 * (n + 1)) ^ 4 * (4 ^ (4 * n) * n.factorial ^ 4) := Nat.mul_le_mul h4 ih
        _ = 4 ^ (4 * (n + 1)) * (n + 1).factorial ^ 4 := by
            rw [Nat.factorial_succ, mul_pow, mul_pow, show 4 * (n + 1) = 4 * n + 4 by ring,
              pow_add]; ring
  have hblk (m : ℕ) : ∏ j ∈ Finset.range k, (D + j) ≤ ∏ j ∈ Finset.range k, (D + (m + j)) :=
    Finset.prod_le_prod fun j _ ↦ by omega
  have hrise : (∏ j ∈ Finset.range k, (D + j)) ^ 4 ≤ ∏ j ∈ Finset.range (4 * k), (D + j) := by
    rw [show 4 * k = k + k + k + k by ring, Finset.prod_range_add, Finset.prod_range_add,
      Finset.prod_range_add]
    calc (∏ j ∈ Finset.range k, (D + j)) ^ 4
        = (∏ j ∈ Finset.range k, (D + j)) * (∏ j ∈ Finset.range k, (D + j)) *
            (∏ j ∈ Finset.range k, (D + j)) * (∏ j ∈ Finset.range k, (D + j)) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (hblk k)) (hblk (k + k)))
          (hblk (k + k + k))
  have hnat : Matrix.symSubspaceDim D k ^ 4 ≤ 4 ^ (4 * k) * Matrix.symSubspaceDim D (4 * k) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (Nat.factorial_pos k) (n := 4))
    calc k.factorial ^ 4 * Matrix.symSubspaceDim D k ^ 4
        = (k.factorial * Matrix.symSubspaceDim D k) ^ 4 := by rw [mul_pow]
      _ = (∏ j ∈ Finset.range k, (D + j)) ^ 4 := by rw [Matrix.factorial_mul_symSubspaceDim]
      _ ≤ ∏ j ∈ Finset.range (4 * k), (D + j) := hrise
      _ = (4 * k).factorial * Matrix.symSubspaceDim D (4 * k) :=
          (Matrix.factorial_mul_symSubspaceDim D (4 * k)).symm
      _ ≤ (4 ^ (4 * k) * k.factorial ^ 4) * Matrix.symSubspaceDim D (4 * k) :=
          Nat.mul_le_mul_right _ (hfac k)
      _ = k.factorial ^ 4 * (4 ^ (4 * k) * Matrix.symSubspaceDim D (4 * k)) := by ring
  exact_mod_cast hnat

/-- Quadratic deviation bound `E[(1 - X^p)^2] ≤ 5 p² ‖σ‖₂²` for `2 C(2p, 2) ‖σ‖₂ ≤ 1`
(`arXiv:2601.00266v3`, App. B, Eq. (1406)). -/
theorem integral_one_sub_scroogeWeight_pow_sq_le [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) (p : ℕ)
    (hsmall : 2 * (Nat.choose (2 * p) 2 : ℝ) * hsNorm σ ≤ 1) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, (1 - scroogeWeight σ φ.val.ofLp ^ p) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ d) ≤
      5 * (p : ℝ) ^ 2 * hsNorm σ ^ 2 := by
  have : Nonempty d := hσ.nonempty
  set μS := uniformSphereMeasure (EuclideanSpace ℂ d)
  let X : sphere (0 : EuclideanSpace ℂ d) 1 → ℝ := fun φ ↦ scroogeWeight σ φ.val.ofLp
  have hX_cont : Continuous X := continuous_scroogeWeight σ
  have hX2p : ∫ φ, X φ ^ (2 * p) ∂μS ≤ 1 + 4 * (p : ℝ) ^ 2 * hsNorm σ ^ 2 := by
    have hlt : (Nat.choose (2 * p) 2 : ℝ) * hsNorm σ < 1 := by
      have := mul_nonneg (Nat.cast_nonneg (Nat.choose (2 * p) 2)) (hsNorm_nonneg σ); linarith
    have hmom := integral_scroogeWeight_pow_le hσ (2 * p) hlt
    have hch : 2 * (Nat.choose (2 * p) 2 : ℝ) ≤ 4 * (p : ℝ) ^ 2 := by
      exact_mod_cast (two_mul_choose_two_le_sq (2 * p)).trans_eq (by ring)
    have hdiv : (Nat.choose (2 * p) 2 : ℝ) * hsNorm σ ^ 2 /
        (1 - (Nat.choose (2 * p) 2 : ℝ) * hsNorm σ) ≤ 4 * (p : ℝ) ^ 2 * hsNorm σ ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : 2 * (Nat.choose (2 * p) 2 : ℝ) * hsNorm σ ^ 2 ≤ 4 * (p : ℝ) ^ 2 * hsNorm σ ^ 2 :=
        mul_le_mul_of_nonneg_right hch (sq_nonneg _)
      have h2 : (1 : ℝ) / 2 ≤ 1 - (Nat.choose (2 * p) 2 : ℝ) * hsNorm σ := by linarith
      have hnn : 0 ≤ (p : ℝ) ^ 2 * hsNorm σ ^ 2 := by positivity
      nlinarith
    linarith
  have hXp : 1 - (Nat.choose p 2 : ℝ) * hsNorm σ ^ 2 ≤ ∫ φ, X φ ^ p ∂μS := by
    have hDpos : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hden_pos : (0 : ℝ) < (p.factorial * Matrix.symSubspaceDim (Fintype.card d) p : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos p))
        (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos p))
    have hlb : 1 ≤ (p.factorial * Matrix.symSubspaceDim (Fintype.card d) p : ℝ) *
        ∫ φ, scroogeOverlap σ φ.val.ofLp ^ p ∂μS := by
      have h := scroogeOverlap_moment_lower_bound hσ p
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose p 2), sq_nonneg (hsNorm σ)]
    have hXp_eq : ∫ φ, X φ ^ p ∂μS =
        (Fintype.card d : ℝ) ^ p * ∫ φ, scroogeOverlap σ φ.val.ofLp ^ p ∂μS := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ by
        simp only [X, scroogeWeight_def, mul_pow])
    have hratio : (Fintype.card d : ℝ) ^ p /
        (p.factorial * Matrix.symSubspaceDim (Fintype.card d) p : ℝ) ≤ ∫ φ, X φ ^ p ∂μS := by
      rw [hXp_eq, div_le_iff₀ hden_pos]
      calc (Fintype.card d : ℝ) ^ p = (Fintype.card d : ℝ) ^ p * 1 := (mul_one _).symm
        _ ≤ (Fintype.card d : ℝ) ^ p *
              ((p.factorial * Matrix.symSubspaceDim (Fintype.card d) p : ℝ) *
                ∫ φ, scroogeOverlap σ φ.val.ofLp ^ p ∂μS) :=
            mul_le_mul_of_nonneg_left hlb (pow_nonneg hDpos.le p)
        _ = _ := by ring
    have hDinv : (Nat.choose p 2 : ℝ) / (Fintype.card d : ℝ) ≤
        (Nat.choose p 2 : ℝ) * hsNorm σ ^ 2 := by
      rw [div_le_iff₀ hDpos]
      have := mul_le_mul_of_nonneg_left (one_le_card_mul_hsNorm_sq hσ)
        (Nat.cast_nonneg (α := ℝ) (Nat.choose p 2))
      linarith
    linarith [pow_div_factorial_mul_symSubspaceDim_ge (Fintype.card_pos (α := d)) p]
  have hexp : ∫ φ, (1 - X φ ^ p) ^ 2 ∂μS =
      1 - 2 * (∫ φ, X φ ^ p ∂μS) + ∫ φ, X φ ^ (2 * p) ∂μS := by
    have h1 : Integrable (fun φ ↦ 2 * X φ ^ p) μS :=
      (integrable_of_continuous_sphere ((continuous_pow p).comp hX_cont)).const_mul 2
    have h2 : Integrable (fun φ ↦ X φ ^ (2 * p)) μS :=
      integrable_of_continuous_sphere ((continuous_pow (2 * p)).comp hX_cont)
    rw [show (fun φ ↦ (1 - X φ ^ p) ^ 2) = fun φ ↦ 1 - 2 * X φ ^ p + X φ ^ (2 * p) from
        funext fun φ ↦ by rw [pow_mul']; ring,
      integral_sub_add (integrable_const _) h1 h2, integral_const, probReal_univ, smul_eq_mul,
      mul_one, integral_const_mul]
  have hch_sq : 2 * (Nat.choose p 2 : ℝ) * hsNorm σ ^ 2 ≤ (p : ℝ) ^ 2 * hsNorm σ ^ 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast two_mul_choose_two_le_sq p) (sq_nonneg _)
  linarith

private lemma quadForm_fourth_moment_le [Nonempty d] (k : ℕ)
    {u : (Fin k → d) → ℂ} (hu : ∑ I : Fin k → d, ‖u I‖ ^ 2 = 1) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
        ((dotProduct (star u)
          ((tensorPower k (pureStateProjector φ.val.ofLp)).mulVec u)).re) ^ 4
        ∂uniformSphereMeasure (EuclideanSpace ℂ d) ≤
      (Matrix.symSubspaceDim (Fintype.card d) (4 * k) : ℝ)⁻¹ := by
  classical
  set μS := uniformSphereMeasure (EuclideanSpace ℂ d)
  let u4 : (Fin (4 * k) → d) → ℂ := fun J ↦
    ∏ a : Fin 4, u (fun r : Fin k ↦ J (finProdFinEquiv (a, r)))
  let eFun : (Fin 4 → Fin k → d) ≃ (Fin (4 * k) → d) :=
    (Equiv.curry (Fin 4) (Fin k) d).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl d))
  have hu4_apply (F : Fin 4 → Fin k → d) : u4 (eFun F) = ∏ a : Fin 4, u (F a) :=
    Finset.prod_congr rfl fun a _ ↦ congrArg u (funext fun r ↦ by
      simp [eFun, Equiv.curry_symm_apply])
  have hu4_norm : ∑ J : Fin (4 * k) → d, ‖u4 J‖ ^ 2 = 1 := by
    rw [← Equiv.sum_comp eFun]
    simp_rw [hu4_apply, norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun (_ : Fin 4) (I : Fin k → d) ↦ ‖u I‖ ^ 2)]; simp [hu]
  have hquad_eq (n : ℕ) (v : (Fin n → d) → ℂ) (φ : sphere (0 : EuclideanSpace ℂ d) 1) :
      dotProduct (star v) ((tensorPower n (pureStateProjector φ.val.ofLp)).mulVec v) =
        ((‖∑ I : Fin n → d, star (v I) * ∏ r : Fin n, φ.val (I r)‖ ^ 2 : ℝ) : ℂ) := by
    set z : ℂ := ∑ I : Fin n → d, star (v I) * ∏ r : Fin n, φ.val (I r)
    have hmul : dotProduct (star v)
        ((tensorPower n (pureStateProjector φ.val.ofLp)).mulVec v) = z * star z := by
      rw [show z * star z = ∑ I : Fin n → d, ∑ J : Fin n → d,
          (star (v I) * ∏ r : Fin n, φ.val (I r)) *
            star (star (v J) * ∏ r : Fin n, φ.val (J r)) by
        simp only [z, star_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, tensorPower_apply,
        pureStateProjector_apply, Finset.prod_mul_distrib, star_mul, star_star, star_prod,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hpt (φ : sphere (0 : EuclideanSpace ℂ d) 1) :
      ((((dotProduct (star u)
          ((tensorPower k (pureStateProjector φ.val.ofLp)).mulVec u)).re) ^ 4 : ℝ) : ℂ) =
        dotProduct (star u4)
          ((tensorPower (4 * k) (pureStateProjector φ.val.ofLp)).mulVec u4) := by
    rw [hquad_eq k u φ, hquad_eq (4 * k) u4 φ, Complex.ofReal_re]
    have hz4 : ∑ J : Fin (4 * k) → d, star (u4 J) * ∏ t : Fin (4 * k), φ.val (J t) =
        (∑ I : Fin k → d, star (u I) * ∏ r : Fin k, φ.val (I r)) ^ 4 := by
      rw [← Equiv.sum_comp eFun]
      have hterm (F : Fin 4 → Fin k → d) :
          star (u4 (eFun F)) * ∏ t : Fin (4 * k), φ.val (eFun F t) =
            ∏ a : Fin 4, (star (u (F a)) * ∏ r : Fin k, φ.val (F a r)) := by
        rw [hu4_apply, star_prod, ← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ ↦ congrArg (star (u (F a)) * ·)
          (Finset.prod_congr rfl fun r _ ↦ by simp [eFun, Equiv.curry_symm_apply])
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin 4) (I : Fin k → d) ↦
        star (u I) * ∏ r : Fin k, φ.val (I r)), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hz4, norm_pow, ← pow_mul, mul_comm 2 4, pow_mul]
  have hint_tp (I J : Fin (4 * k) → d) :
      Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
        star (u4 I) * ((tensorPower (4 * k) (pureStateProjector φ.val.ofLp)) I J * u4 J)) μS :=
    ((integrable_of_continuous_sphere (continuous_tensorPower_pureState (4 * k) I J)).mul_const
      (u4 J)).const_mul (star (u4 I))
  have hhaar (I J : Fin (4 * k) → d) :
      ∫ φ, (tensorPower (4 * k) (pureStateProjector φ.val.ofLp)) I J ∂μS =
        Matrix.haarStateMoment d (4 * k) I J := by
    simpa only [Matrix.of_apply, tensorPower_apply, pureStateProjector_apply] using
      congrFun (congrFun (Matrix.integral_uniformSphereMeasure_tensorPower_pureState (d := d)
        (4 * k)) I) J
  have hC : ∫ φ, ((((dotProduct (star u)
        ((tensorPower k (pureStateProjector φ.val.ofLp)).mulVec u)).re) ^ 4 : ℝ) : ℂ) ∂μS =
      dotProduct (star u4) ((Matrix.haarStateMoment d (4 * k)).mulVec u4) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    have hsum : (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
        dotProduct (star u4) ((tensorPower (4 * k) (pureStateProjector φ.val.ofLp)).mulVec u4)) =
        fun φ ↦ ∑ I : Fin (4 * k) → d, ∑ J : Fin (4 * k) → d,
          star (u4 I) * ((tensorPower (4 * k) (pureStateProjector φ.val.ofLp)) I J * u4 J) :=
      funext fun _ ↦ by simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [hsum, integral_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦ hint_tp I J]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_finsetSum _ fun J _ ↦ hint_tp I J]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [integral_const_mul, integral_mul_const, hhaar I J]
  have hR : ∫ φ, ((dotProduct (star u)
        ((tensorPower k (pureStateProjector φ.val.ofLp)).mulVec u)).re) ^ 4 ∂μS =
      (dotProduct (star u4) ((Matrix.haarStateMoment d (4 * k)).mulVec u4)).re := by
    have hre := congrArg Complex.re hC; rwa [integral_complex_ofReal, Complex.ofReal_re] at hre
  let v4 : EuclideanSpace ℂ (Fin (4 * k) → d) := WithLp.toLp 2 u4
  have hv4_norm : ‖v4‖ = 1 := by
    have hsq : ‖v4‖ ^ 2 = 1 := by simpa [v4, EuclideanSpace.norm_sq_eq] using hu4_norm
    nlinarith [norm_nonneg v4]
  have hinner : dotProduct (star u4) ((Matrix.haarStateMoment d (4 * k)).mulVec u4) =
      inner ℂ v4 ((Matrix.haarStateMoment d (4 * k)).toEuclideanLin v4) := by
    simp [v4, PiLp.inner_apply, dotProduct, Matrix.toLpLin_apply, mul_comm]
  calc ∫ φ, ((dotProduct (star u)
          ((tensorPower k (pureStateProjector φ.val.ofLp)).mulVec u)).re) ^ 4 ∂μS
      = (inner ℂ v4 ((Matrix.haarStateMoment d (4 * k)).toEuclideanLin v4)).re := by rw [hR, hinner]
    _ ≤ ‖inner ℂ v4 ((Matrix.haarStateMoment d (4 * k)).toEuclideanLin v4)‖ := Complex.re_le_norm _
    _ ≤ ‖v4‖ * ‖(Matrix.haarStateMoment d (4 * k)).toEuclideanLin v4‖ := norm_inner_le_norm _ _
    _ ≤ ‖v4‖ * (‖Matrix.haarStateMoment d (4 * k)‖ * ‖v4‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.haarStateMoment d (4 * k)).l2_opNorm_mulVec v4)
          (norm_nonneg _)
    _ = (Matrix.symSubspaceDim (Fintype.card d) (4 * k) : ℝ)⁻¹ := by
        rw [hv4_norm, Matrix.l2_opNorm_haarStateMoment (4 * k)]; ring

private lemma weightedHaarMoment_unit_quadForm_bound [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {k p : ℕ} (hp_pos : 0 < p)
    (hsmall : 20 * (p : ℝ) ^ 2 * hsNorm σ ≤ 1)
    {u : (Fin k → d) → ℂ} (hu : ∑ I : Fin k → d, ‖u I‖ ^ 2 = 1) :
    |(dotProduct (star u)
        ((weightedHaarMoment σ k p - Matrix.haarStateMoment d k).mulVec u)).re| ≤
      (3 * (4 : ℝ) ^ k * (p : ℝ) * hsNorm σ) *
        (Matrix.symSubspaceDim (Fintype.card d) k : ℝ)⁻¹ := by
  have : Nonempty d := hσ.nonempty
  set μS := uniformSphereMeasure (EuclideanSpace ℂ d)
  set m := Nat.floor ‖σ‖⁻¹
  have hm_ge : 20 * p ^ 2 ≤ m := floor_inv_norm_ge_of_hsNorm_bound hσ (by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsmall)
  have h4pm : 4 * p < m := by nlinarith
  have h2pm : 2 * p < m := by omega
  have hpm : p < m := by omega
  have h4pqm : (4 * p) * (4 * p + 1) ≤ 2 * (m - 4 * p) := by
    have hmul : (4 * p) * (4 * p + 1) = 16 * p ^ 2 + 4 * p := by ring
    have hsq : 16 * p ^ 2 + 12 * p ≤ 40 * p ^ 2 := by nlinarith
    omega
  have hneg_le : ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
      scroogeWeight σ φ.val.ofLp ^ (-((4 * p : ℕ) : ℤ)) ∂μS ≤ 3 := by
    have h1 := integral_scroogeOverlap_zpow_neg_le_one_add hσ h4pm h4pqm
    have hmq_pos : (0 : ℝ) < (m : ℝ) - (4 * p : ℕ) := by
      have : ((4 * p : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr h4pm; linarith
    have hfrac : ((4 * p : ℕ) : ℝ) * (((4 * p : ℕ) : ℝ) + 1) / ((m : ℝ) - (4 * p : ℕ)) ≤ 2 := by
      rw [div_le_iff₀ hmq_pos]
      have hcast : (((4 * p) * (4 * p + 1) : ℕ) : ℝ) ≤ ((2 * (m - 4 * p) : ℕ) : ℝ) :=
        Nat.cast_le.mpr h4pqm
      push_cast at hcast; rw [Nat.cast_sub h4pm.le] at hcast; push_cast at hcast ⊢; linarith
    have h1' : ∫ φ, scroogeWeight σ φ.val.ofLp ^ (-((4 * p : ℕ) : ℤ)) ∂μS ≤
        1 + ((4 * p : ℕ) : ℝ) * (((4 * p : ℕ) : ℝ) + 1) / ((m : ℝ) - (4 * p : ℕ)) := by
      simpa only [scroogeWeight_def, scroogeOverlap_def] using h1
    linarith
  have hch20 : 2 * (Nat.choose (2 * p) 2 : ℝ) ≤ 20 * (p : ℝ) ^ 2 := by
    have hnat : 2 * Nat.choose (2 * p) 2 ≤ 20 * p ^ 2 :=
      (two_mul_choose_two_le_sq (2 * p)).trans (by nlinarith)
    exact_mod_cast hnat
  have hdev_le := integral_one_sub_scroogeWeight_pow_sq_le hσ p <|
    (mul_le_mul_of_nonneg_right hch20 (hsNorm_nonneg σ)).trans hsmall
  let X : sphere (0 : EuclideanSpace ℂ d) 1 → ℝ := fun φ ↦ scroogeWeight σ φ.val.ofLp
  let g : sphere (0 : EuclideanSpace ℂ d) 1 → ℝ := fun φ ↦
    (dotProduct (star u) ((tensorPower k (pureStateProjector φ.val.ofLp)).mulVec u)).re
  have hg_nn (φ) : 0 ≤ g φ :=
    (Complex.nonneg_iff.mp ((posSemidef_tensorPower k
      (posSemidef_pureStateProjector φ.val.ofLp)).dotProduct_mulVec_nonneg u)).1
  have hg_eq (φ) : (g φ : ℂ) =
      dotProduct (star u) ((tensorPower k (pureStateProjector φ.val.ofLp)).mulVec u) :=
    Complex.ext rfl (by
      simpa using (Complex.nonneg_iff.mp ((posSemidef_tensorPower k
        (posSemidef_pureStateProjector φ.val.ofLp)).dotProduct_mulVec_nonneg u)).2)
  have hg_cont : Continuous g := by
    simp only [g, dotProduct, Matrix.mulVec, Pi.star_apply]
    exact Complex.continuous_re.comp <| continuous_finsetSum _ fun I _ ↦
      continuous_const.mul (continuous_finsetSum _ fun J _ ↦
        (continuous_tensorPower_pureState k I J).mul continuous_const)
  have hX_cont : Continuous X := continuous_scroogeWeight σ
  have hXp_int (r : ℕ) (hr : r < m) : Integrable (fun φ ↦ X φ ^ (-(r : ℤ))) μS := by
    simpa only [X, scroogeWeight_def, scroogeOverlap_def] using
      integrable_scroogeOverlap_zpow_neg hσ hr
  have hcont_mul_X {f : sphere (0 : EuclideanSpace ℂ d) 1 → ℝ} (hf : Continuous f) {r : ℕ}
      (hr : r < m) : Integrable (fun φ ↦ f φ * X φ ^ (-(r : ℤ))) μS := by
    obtain ⟨Cf, hCf⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hf.continuousOn
    refine ((hXp_int r hr).const_mul (max Cf 0)).mono'
      (hf.measurable.aestronglyMeasurable.mul (hXp_int r hr).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun φ ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (zpow_nonneg (scroogeWeight_nonneg hσ.posSemidef _) _)]
    exact mul_le_mul_of_nonneg_right ((hCf φ (Set.mem_univ φ)).trans (le_max_left Cf 0))
      (zpow_nonneg (scroogeWeight_nonneg hσ.posSemidef _) _)
  have hquad_diff : (dotProduct (star u)
      ((weightedHaarMoment σ k p - Matrix.haarStateMoment d k).mulVec u)).re =
      ∫ φ, (X φ ^ (-(p : ℤ)) - 1) * g φ ∂μS := by
    have hsub_int (I J : Fin k → d) : Integrable (fun φ ↦ ((X φ ^ (-(p : ℤ)) - 1 : ℝ) •
        (tensorPower k (pureStateProjector φ.val.ofLp)) I J)) μS := by
      have hsub := (integrable_weightedHaarMoment_entry hσ hpm I J).sub
        (integrable_of_continuous_sphere (continuous_tensorPower_pureState k I J))
      exact hsub.congr (Filter.Eventually.of_forall fun φ ↦ by simp [X, sub_smul])
    have hAH_entry (I J : Fin k → d) :
        (weightedHaarMoment σ k p - Matrix.haarStateMoment d k) I J =
        ∫ φ, ((X φ ^ (-(p : ℤ)) - 1 : ℝ) •
          (tensorPower k (pureStateProjector φ.val.ofLp)) I J) ∂μS := by
      rw [Matrix.sub_apply, weightedHaarMoment_apply]
      have hH_eq : Matrix.haarStateMoment d k I J =
          ∫ φ, (tensorPower k (pureStateProjector φ.val.ofLp)) I J ∂μS := by
        simpa only [Matrix.of_apply, tensorPower_apply, pureStateProjector_apply] using
          (congrFun (congrFun (Matrix.integral_uniformSphereMeasure_tensorPower_pureState
            (d := d) k) I) J).symm
      rw [hH_eq, ← integral_sub (integrable_weightedHaarMoment_entry hσ hpm I J)
        (integrable_of_continuous_sphere (continuous_tensorPower_pureState k I J))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ by
        simp only [X, sub_smul, one_smul])
    have hC : dotProduct (star u)
        ((weightedHaarMoment σ k p - Matrix.haarStateMoment d k).mulVec u) =
        ∫ φ, (((X φ ^ (-(p : ℤ)) - 1) * g φ : ℝ) : ℂ) ∂μS := by
      have hpt (φ) : ∑ I, ∑ J, star (u I) * (((X φ ^ (-(p : ℤ)) - 1 : ℝ) •
          (tensorPower k (pureStateProjector φ.val.ofLp)) I J) * u J) =
          (((X φ ^ (-(p : ℤ)) - 1) * g φ : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, hg_eq φ]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.real_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hint_d (I J : Fin k → d) := ((hsub_int I J).mul_const (u J)).const_mul (star (u I))
      rw [show (∫ φ, (((X φ ^ (-(p : ℤ)) - 1) * g φ : ℝ) : ℂ) ∂μS) =
          ∫ φ, ∑ I, ∑ J, star (u I) * (((X φ ^ (-(p : ℤ)) - 1 : ℝ) •
            (tensorPower k (pureStateProjector φ.val.ofLp)) I J) * u J) ∂μS from
        integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ (hpt φ).symm),
        integral_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦ hint_d I J]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [integral_finsetSum _ fun J _ ↦ hint_d I J]
      exact Finset.sum_congr rfl fun J _ ↦ by
        rw [integral_const_mul, integral_mul_const, hAH_entry I J]
    rw [hC, integral_complex_ofReal, Complex.ofReal_re]
  have hae_rw : ∀ᵐ φ ∂μS,
      |(X φ ^ (-(p : ℤ)) - 1) * g φ| = (g φ * X φ ^ (-(p : ℤ))) * |1 - X φ ^ p| := by
    filter_upwards [ae_scroogeWeight_pos hσ] with φ hXpos
    have hfac : X φ ^ (-(p : ℤ)) - 1 = X φ ^ (-(p : ℤ)) * (1 - X φ ^ p) := by
      rw [mul_sub, mul_one, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero p hXpos.ne')]
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg (zpow_nonneg hXpos.le _),
      abs_of_nonneg (hg_nn φ)]; ring
  have hsq_zpow (r : ℕ) (a : ℝ) : (a ^ (-(r : ℤ))) ^ 2 = a ^ (-((2 * r : ℕ) : ℤ)) := by
    rw [← zpow_natCast (a ^ (-(r : ℤ))) 2, ← zpow_mul]; congr 1; push_cast; ring
  have hint_g2X2 : Integrable (fun φ ↦ g φ ^ 2 * X φ ^ (-((2 * p : ℕ) : ℤ))) μS :=
    hcont_mul_X ((continuous_pow 2).comp hg_cont) h2pm
  have hcs1 : ∫ φ, (g φ * X φ ^ (-(p : ℤ))) * |1 - X φ ^ p| ∂μS ≤
      Real.sqrt (∫ φ, g φ ^ 2 * X φ ^ (-((2 * p : ℕ) : ℤ)) ∂μS) *
        Real.sqrt (∫ φ, (1 - X φ ^ p) ^ 2 ∂μS) := by
    have hfg : Integrable (fun φ ↦ (g φ * X φ ^ (-(p : ℤ))) * |1 - X φ ^ p|) μS := by
      rw [show (fun φ ↦ (g φ * X φ ^ (-(p : ℤ))) * |1 - X φ ^ p|) =
          fun φ ↦ (g φ * |1 - X φ ^ p|) * X φ ^ (-(p : ℤ)) from funext fun _ ↦ by ring]
      exact hcont_mul_X (hg_cont.mul (continuous_abs.comp
        (continuous_const.sub ((continuous_pow p).comp hX_cont)))) hpm
    have h := integral_mul_le_sqrt_mul_sqrt (μ := μS)
      (f := fun φ ↦ g φ * X φ ^ (-(p : ℤ))) (g := fun φ ↦ |1 - X φ ^ p|)
      (by simpa only [mul_pow, hsq_zpow] using hint_g2X2)
      ((integrable_of_continuous_sphere
        ((continuous_const.sub (hX_cont.pow p)).abs.pow 2)).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)) hfg
    simpa only [mul_pow, hsq_zpow, sq_abs] using h
  have hcs2 : ∫ φ, g φ ^ 2 * X φ ^ (-((2 * p : ℕ) : ℤ)) ∂μS ≤
      Real.sqrt (∫ φ, g φ ^ 4 ∂μS) * Real.sqrt (∫ φ, X φ ^ (-((4 * p : ℕ) : ℤ)) ∂μS) := by
    have h := integral_mul_le_sqrt_mul_sqrt (μ := μS)
      (f := fun φ ↦ g φ ^ 2) (g := fun φ ↦ X φ ^ (-((2 * p : ℕ) : ℤ)))
      ((integrable_of_continuous_sphere (hg_cont.pow 4)).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring))
      (by simpa only [hsq_zpow, show 2 * (2 * p) = 4 * p by ring] using hXp_int (4 * p) h4pm)
      hint_g2X2
    simpa only [← pow_mul, hsq_zpow, show 2 * (2 * p) = 4 * p by ring] using h
  have hstep : |(dotProduct (star u)
      ((weightedHaarMoment σ k p - Matrix.haarStateMoment d k).mulVec u)).re| ≤
      Real.sqrt (Real.sqrt (Matrix.symSubspaceDim (Fintype.card d) (4 * k) : ℝ)⁻¹ * Real.sqrt 3) *
        Real.sqrt (5 * (p : ℝ) ^ 2 * hsNorm σ ^ 2) :=
    calc _ = |∫ φ, (X φ ^ (-(p : ℤ)) - 1) * g φ ∂μS| := by rw [hquad_diff]
      _ ≤ ∫ φ, |(X φ ^ (-(p : ℤ)) - 1) * g φ| ∂μS := abs_integral_le_integral_abs
      _ = ∫ φ, (g φ * X φ ^ (-(p : ℤ))) * |1 - X φ ^ p| ∂μS := integral_congr_ae hae_rw
      _ ≤ Real.sqrt (∫ φ, g φ ^ 2 * X φ ^ (-((2 * p : ℕ) : ℤ)) ∂μS) *
            Real.sqrt (∫ φ, (1 - X φ ^ p) ^ 2 ∂μS) := hcs1
      _ ≤ Real.sqrt (Real.sqrt (∫ φ, g φ ^ 4 ∂μS) *
            Real.sqrt (∫ φ, X φ ^ (-((4 * p : ℕ) : ℤ)) ∂μS)) *
            Real.sqrt (5 * (p : ℝ) ^ 2 * hsNorm σ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hcs2) (Real.sqrt_le_sqrt hdev_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (Real.sqrt (Matrix.symSubspaceDim (Fintype.card d) (4 * k) : ℝ)⁻¹ *
            Real.sqrt 3) * Real.sqrt (5 * (p : ℝ) ^ 2 * hsNorm σ ^ 2) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul
            (Real.sqrt_le_sqrt (quadForm_fourth_moment_le k hu)) (Real.sqrt_le_sqrt hneg_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
  refine hstep.trans ?_
  have hB_nn : 0 ≤ 3 * (4 : ℝ) ^ k * (p : ℝ) * hsNorm σ *
      (Matrix.symSubspaceDim (Fintype.card d) k : ℝ)⁻¹ :=
    mul_nonneg (mul_nonneg (by positivity) (hsNorm_nonneg σ)) (by positivity)
  refine (pow_le_pow_iff_left₀ (by positivity) hB_nn (by norm_num : 4 ≠ 0)).mp ?_
  have hpow4 {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ 4 = x ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hx]
  have hR4 : (Real.sqrt (Real.sqrt (Matrix.symSubspaceDim (Fintype.card d) (4 * k) : ℝ)⁻¹ *
      Real.sqrt 3) * Real.sqrt (5 * (p : ℝ) ^ 2 * hsNorm σ ^ 2)) ^ 4 =
      75 * (Matrix.symSubspaceDim (Fintype.card d) (4 * k) : ℝ)⁻¹ *
        ((p : ℝ) ^ 4 * hsNorm σ ^ 4) := by
    rw [mul_pow, hpow4 (by positivity), hpow4 (by positivity), mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  have hD4_inv : (Matrix.symSubspaceDim (Fintype.card d) (4 * k) : ℝ)⁻¹ ≤
      (4 : ℝ) ^ (4 * k) * ((Matrix.symSubspaceDim (Fintype.card d) k : ℝ) ^ 4)⁻¹ := by
    have hDk4 : (0 : ℝ) < (Matrix.symSubspaceDim (Fintype.card d) k : ℝ) ^ 4 :=
      pow_pos (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k)) 4
    have hD4k : (0 : ℝ) < (Matrix.symSubspaceDim (Fintype.card d) (4 * k) : ℝ) :=
      Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos (4 * k))
    rw [inv_le_iff_one_le_mul₀ hD4k,
      show (4 : ℝ) ^ (4 * k) * ((Matrix.symSubspaceDim (Fintype.card d) k : ℝ) ^ 4)⁻¹ *
          (Matrix.symSubspaceDim (Fintype.card d) (4 * k) : ℝ) =
          ((4 : ℝ) ^ (4 * k) * (Matrix.symSubspaceDim (Fintype.card d) (4 * k) : ℝ)) /
            (Matrix.symSubspaceDim (Fintype.card d) k : ℝ) ^ 4 by ring,
      one_le_div hDk4]
    exact symSubspaceDim_pow_four_le (Fintype.card d) k
  have hB4 : (3 * (4 : ℝ) ^ k * (p : ℝ) * hsNorm σ *
      (Matrix.symSubspaceDim (Fintype.card d) k : ℝ)⁻¹) ^ 4 =
      81 * ((4 : ℝ) ^ (4 * k) * ((Matrix.symSubspaceDim (Fintype.card d) k : ℝ) ^ 4)⁻¹) *
        ((p : ℝ) ^ 4 * hsNorm σ ^ 4) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm k 4, inv_pow]; ring
  rw [hR4, hB4]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hD4_inv (by positivity)
    (by norm_num)) (by positivity)

private lemma posSemidef_of_re_dotProduct_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (hre : ∀ x : n → ℂ, 0 ≤ (dotProduct (star x) (M.mulVec x)).re) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM, fun x ↦ Complex.nonneg_iff.mpr ⟨hre x, ?_⟩⟩
  have hst : star (dotProduct (star x) (M.mulVec x)) = dotProduct (star x) (M.mulVec x) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
    have hij : star (M J I) = M I J := by
      simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq I) J
    rw [hij]; ring
  have him := congrArg Complex.im hst
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

/-- **Relative-error weighted Haar moment approximation** (`arXiv:2601.00266v3`, App. B,
lines 1379–1412): for any density matrix `σ` and `k, p : ℕ` with `20 p² ‖σ‖₂ ≤ 1`,
`weightedHaarMoment σ k p` approximates `Matrix.haarStateMoment d k` to relative error
`3 · 4^k · p · ‖σ‖₂`. -/
theorem isRelativeOperatorApprox_weightedHaarMoment [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) (k p : ℕ) (hsmall : 20 * (p : ℝ) ^ 2 * hsNorm σ ≤ 1) :
    IsRelativeOperatorApprox (weightedHaarMoment σ k p) (Matrix.haarStateMoment d k)
      (3 * (4 : ℝ) ^ k * (p : ℝ) * hsNorm σ) := by
  have : Nonempty d := hσ.nonempty
  set A := weightedHaarMoment σ k p
  set H := Matrix.haarStateMoment d k
  set P := Matrix.symSubspaceProj d k
  set ε : ℝ := 3 * (4 : ℝ) ^ k * (p : ℝ) * hsNorm σ
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · simp only [A, ε, weightedHaarMoment_zero_right, Nat.cast_zero, mul_zero, zero_mul]
    exact isRelativeOperatorApprox_self (Matrix.posSemidef_haarStateMoment k) le_rfl
  · have hall : ∀ x : (Fin k → d) → ℂ,
        |(dotProduct (star x) ((A - H).mulVec x)).re| ≤
          ε * (dotProduct (star x) (H.mulVec x)).re := by
      intro x; set y := P.mulVec x
      have hquad_P (M : Matrix (Fin k → d) (Fin k → d) ℂ) (hPM : P * M * P = M) :
          dotProduct (star y) (M.mulVec y) = dotProduct (star x) (M.mulVec x) := by
        have hsy : star y = star x ᵥ* Pᴴ := by
          ext I; simp only [y, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
            Matrix.conjTranspose_apply, star_sum, star_mul]
        dsimp only [y]
        rw [hsy, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.vecMul_vecMul, Matrix.conjTranspose_symSubspaceProj, ← Matrix.mul_assoc, hPM,
          ← Matrix.dotProduct_mulVec]
      have hPH : P * H * P = H := by
        dsimp only [H, P]
        rw [Matrix.haarStateMoment_def, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.symSubspaceProj_mul_self, Matrix.symSubspaceProj_mul_self]
      have hPAH : P * (A - H) * P = A - H := by
        rw [Matrix.mul_sub, Matrix.sub_mul, symSubspaceProj_mul_weightedHaarMoment,
          weightedHaarMoment_mul_symSubspaceProj, hPH]
      rw [← hquad_P (A - H) hPAH, ← hquad_P H hPH]
      set N : ℝ := ∑ I : Fin k → d, ‖y I‖ ^ 2 with hN_def
      have hH_re : (dotProduct (star y) (H.mulVec y)).re =
          (Matrix.symSubspaceDim (Fintype.card d) k : ℝ)⁻¹ * N := by
        have hHy : H.mulVec y = ((Matrix.symSubspaceDim (Fintype.card d) k : ℂ)⁻¹) • y := by
          dsimp only [H]
          rw [Matrix.haarStateMoment_def, Matrix.smul_mulVec]
          congr 1; simp only [y, P, Matrix.mulVec_mulVec, Matrix.symSubspaceProj_mul_self]
        have hy_norm : dotProduct (star y) y = (N : ℂ) := by
          simp only [N, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
          exact Finset.sum_congr rfl fun I _ ↦ by rw [Complex.star_def, Complex.conj_mul']
        rw [hHy, dotProduct_smul, hy_norm, smul_eq_mul, ← Complex.ofReal_natCast,
          ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hH_re]
      have hN_nonneg : 0 ≤ N := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rcases hN_nonneg.eq_or_lt with hN0 | hNpos
      · have hy0 : y = 0 := by
          ext I; exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
            fun _ _ ↦ sq_nonneg _).mp (hN_def.symm.trans hN0.symm) I (Finset.mem_univ I)))
        simp [hy0, ← hN0]
      · set u : (Fin k → d) → ℂ := ((Real.sqrt N)⁻¹ : ℂ) • y
        have hu : ∑ I : Fin k → d, ‖u I‖ ^ 2 = 1 := by
          simp only [u, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
            ← Complex.ofReal_inv, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, ← hN_def]
          rw [Real.sq_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne']
        have hscale : (dotProduct (star y) ((A - H).mulVec y)).re =
            N * (dotProduct (star u) ((A - H).mulVec u)).re := by
          have hyu : y = (Real.sqrt N : ℂ) • u := by
            ext I
            simp only [u, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_inv,
              ← Complex.ofReal_mul]
            rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hNpos).ne', Complex.ofReal_one, one_mul]
          conv_lhs => rw [hyu]
          rw [Matrix.mulVec_smul, dotProduct_smul,
            show star ((Real.sqrt N : ℂ) • u) = (Real.sqrt N : ℂ) • star u from by
              ext I; simp [Complex.conj_ofReal],
            smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
            Real.mul_self_sqrt hNpos.le, Complex.re_ofReal_mul]
        rw [hscale, abs_mul, abs_of_pos hNpos]
        calc N * |(dotProduct (star u) ((A - H).mulVec u)).re|
            ≤ N * (ε * (Matrix.symSubspaceDim (Fintype.card d) k : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left
                (weightedHaarMoment_unit_quadForm_bound hσ hp_pos hsmall hu) hNpos.le
          _ = ε * ((Matrix.symSubspaceDim (Fintype.card d) k : ℝ)⁻¹ * N) := by ring
    have hHerm_smul (c : ℝ) : (((c : ℝ) : ℂ) • H).IsHermitian := by
      dsimp only [H]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
        (Matrix.isHermitian_haarStateMoment k).eq]; simp
    rw [isRelativeOperatorApprox_iff_posSemidef]
    refine ⟨posSemidef_of_re_dotProduct_nonneg ((isHermitian_weightedHaarMoment σ k p).sub
      (hHerm_smul _)) fun x ↦ ?_,
      posSemidef_of_re_dotProduct_nonneg ((hHerm_smul _).sub
        (isHermitian_weightedHaarMoment σ k p)) fun x ↦ ?_⟩
    · have h := (abs_le.mp (hall x)).1
      simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at h ⊢; linarith
    · have h := (abs_le.mp (hall x)).2
      simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at h ⊢; linarith

end WeightedHaarMoment

/-! ### 3. Relative-error Scrooge approximation (`lemma:scrooge_approx`, Eq. (1321)) -/

section RelativeScroogeApprox

/-- Relative-error Scrooge approximation comparing `scroogeMoment σ k` to
`unnormalizedScroogeMoment σ k` (`arXiv:2601.00266v3`, App. B, Eq. (1321)). -/
theorem isRelativeOperatorApprox_scroogeMoment_unnormalized {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) {k : ℕ} (hk : 1 ≤ k)
    (hsmall : 20 * ((k - 1 : ℕ) : ℝ) ^ 2 * hsNorm σ ≤ 1) :
    IsRelativeOperatorApprox (scroogeMoment σ k) (unnormalizedScroogeMoment σ k)
      (3 * (4 : ℝ) ^ k * ((k - 1 : ℕ) : ℝ) * hsNorm σ) := by
  have hkm : k - 1 < Nat.floor ‖σ‖⁻¹ := by
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
    · rw [h0]; exact floor_inv_norm_ge_of_hsNorm_bound hσ (c := 1)
        (by simpa using hsNorm_le_one_of_isDensityMatrix hσ)
    · have hm := floor_inv_norm_ge_of_hsNorm_bound hσ (c := 20 * (k - 1) ^ 2) (by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsmall)
      nlinarith
  have hrel := isRelativeOperatorApprox_weightedHaarMoment hσ k (k - 1) hsmall
  let C : Matrix (Fin k → d) (Fin k → d) ℂ :=
    ((Real.sqrt (Fintype.card d) : ℂ) ^ k) • tensorPower k (sqrtDensity σ)
  have hC_conj (X : Matrix (Fin k → d) (Fin k → d) ℂ) :
      C * X * Cᴴ = ((Fintype.card d : ℂ) ^ k) •
        (tensorPower k (sqrtDensity σ) * X * tensorPower k (sqrtDensity σ)) := by
    have hCh : Cᴴ = C := by
      simp only [C, Matrix.conjTranspose_smul,
        (isHermitian_tensorPower k (isHermitian_sqrtDensity σ)).eq, star_pow, Complex.star_def,
        Complex.conj_ofReal]
    rw [hCh]
    simp only [C, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  simpa only [hC_conj, ← scroogeMoment_eq_conj_weightedHaarMoment hσ hk hkm,
    ← unnormalizedScroogeMoment_def] using hrel.conj C

/-- Symmetry of relative operator approximation for `0 ≤ ε ≤ 1 / 2`:
`IsRelativeOperatorApprox A B ε` with `B.PosSemidef` implies `IsRelativeOperatorApprox B A (2 * ε)`.
-/
theorem isRelativeOperatorApprox_symm_of_le_half {m : Type*} {A B : Matrix m m ℂ} {ε : ℝ}
    (h : IsRelativeOperatorApprox A B ε) (hB : B.PosSemidef) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    IsRelativeOperatorApprox B A (2 * ε) := by
  rw [isRelativeOperatorApprox_iff_posSemidef] at h ⊢
  refine ⟨?_, ?_⟩
  · rw [show B - ((1 - 2 * ε : ℝ) : ℂ) • A =
        ((1 - 2 * ε : ℝ) : ℂ) • (((1 + ε : ℝ) : ℂ) • B - A) +
          ((ε + 2 * ε ^ 2 : ℝ) : ℂ) • B by ext; simp; ring]
    exact (h.2.smul (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; linarith, rfl⟩)).add
      (hB.smul (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; nlinarith, rfl⟩))
  · rw [show ((1 + 2 * ε : ℝ) : ℂ) • A - B =
        ((1 + 2 * ε : ℝ) : ℂ) • (A - ((1 - ε : ℝ) : ℂ) • B) +
          ((ε - 2 * ε ^ 2 : ℝ) : ℂ) • B by ext; simp; ring]
    exact (h.1.smul (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; linarith, rfl⟩)).add
      (hB.smul (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; nlinarith, rfl⟩))

/-- Relative Scrooge `k`-design guarantee for the unnormalized Scrooge moment
(`arXiv:2601.00266v3`, Sec. II.C `lemma:scrooge_approx` and App. B `lemma:app_scrooge_approx`). -/
theorem isRelativeScroogeDesign_unnormalizedScroogeMoment {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) {k : ℕ} (hk : 1 ≤ k)
    (hsmall : 6 * (4 : ℝ) ^ k * ((k - 1 : ℕ) : ℝ) * hsNorm σ ≤ 1) :
    IsRelativeScroogeDesign (unnormalizedScroogeMoment σ k) (scroogeMoment σ k)
      (6 * (4 : ℝ) ^ k * ((k - 1 : ℕ) : ℝ) * hsNorm σ) := by
  have h20 : 20 * ((k - 1 : ℕ) : ℝ) ^ 2 * hsNorm σ ≤ 1 := by
    have hpow : ∀ n : ℕ, n ≤ 4 ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => have : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega); rw [pow_succ]; omega
    have hnat : 20 * (k - 1) ^ 2 ≤ 6 * 4 ^ k * (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      rw [hk_eq, pow_succ]
      have hlin : 20 * (k - 1) ≤ 24 * 4 ^ (k - 1) := by have := hpow (k - 1); omega
      calc 20 * (k - 1) ^ 2 = (20 * (k - 1)) * (k - 1) := by ring
        _ ≤ (24 * 4 ^ (k - 1)) * (k - 1) := Nat.mul_le_mul_right _ hlin
        _ = 6 * (4 ^ (k - 1) * 4) * (k - 1) := by ring
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) (hsNorm_nonneg σ)).trans hsmall
  have hrel := isRelativeOperatorApprox_scroogeMoment_unnormalized hσ hk h20
  have hsym := isRelativeOperatorApprox_symm_of_le_half hrel
    (posSemidef_unnormalizedScroogeMoment σ k) (mul_nonneg (by positivity) (hsNorm_nonneg σ))
    (by linarith)
  simpa only [isRelativeScroogeDesign_def, show 2 * (3 * (4 : ℝ) ^ k * ((k - 1 : ℕ) : ℝ) *
    hsNorm σ) = 6 * (4 : ℝ) ^ k * ((k - 1 : ℕ) : ℝ) * hsNorm σ by ring] using hsym

/-- Concrete non-maximally-mixed density-matrix witness on `Fin 2 × Fin 10000` at `k = 2`
establishing joint strict satisfiability of both additive and relative Scrooge approximation
hypotheses (`traceNorm_scroogeMoment_sub_unnormalized_le` and
`isRelativeScroogeDesign_unnormalizedScroogeMoment`). -/
theorem scroogeApprox_witness :
    let d := Fin 2 × Fin 10000
    let σ : Matrix d d ℂ :=
      Matrix.diagonal fun p : d ↦ if p.1 = 0 then (3 / 70000 : ℂ) else (4 / 70000 : ℂ)
    σ.IsDensityMatrix ∧
    σ ≠ ((Fintype.card d : ℂ)⁻¹) • (1 : Matrix d d ℂ) ∧
    hsNorm σ = 1 / 140 ∧
    4 * (2 : ℝ) ^ 2 * hsNorm σ < 1 ∧
    6 * (4 : ℝ) ^ 2 * ((2 - 1 : ℕ) : ℝ) * hsNorm σ < 1 ∧
    IsAdditiveScroogeDesign (unnormalizedScroogeMoment σ 2) (scroogeMoment σ 2)
      ((2 : ℝ) * hsNorm σ) ∧
    IsRelativeScroogeDesign (unnormalizedScroogeMoment σ 2) (scroogeMoment σ 2)
      (6 * (4 : ℝ) ^ 2 * ((2 - 1 : ℕ) : ℝ) * hsNorm σ) := by
  let d := Fin 2 × Fin 10000
  let v : d → ℂ := fun p ↦ if p.1 = 0 then (3 / 70000 : ℂ) else (4 / 70000 : ℂ)
  let σ : Matrix d d ℂ := Matrix.diagonal v
  have hσ_dens : σ.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun p ↦ by
      dsimp only [v]; split_ifs <;> exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [v, ↓reduceIte, Fin.one_eq_zero_iff, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hσ_ne : σ ≠ ((Fintype.card d : ℂ)⁻¹) • (1 : Matrix d d ℂ) := by
    intro heq
    have h0 := congrFun (congrFun heq (0, 0)) (0, 0)
    simp only [σ, v, Matrix.diagonal_apply_eq, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, d, Fintype.card_prod, Fintype.card_fin] at h0
    norm_num at h0
  have hhs : hsNorm σ = 1 / 140 := by
    have hsq : hsNorm σ ^ 2 = (1 / 140 : ℝ) ^ 2 := by
      rw [hsNorm_sq_of_isHermitian hσ_dens.isHermitian,
        show σ * σ = Matrix.diagonal (fun p ↦ v p * v p) from Matrix.diagonal_mul_diagonal v v,
        Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [v, ↓reduceIte, Fin.one_eq_zero_iff, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    nlinarith [hsNorm_nonneg σ]
  have hadd : 4 * (2 : ℝ) ^ 2 * hsNorm σ < 1 := by rw [hhs]; norm_num
  have hrel : 6 * (4 : ℝ) ^ 2 * ((2 - 1 : ℕ) : ℝ) * hsNorm σ < 1 := by rw [hhs]; norm_num
  exact ⟨hσ_dens, hσ_ne, hhs, hadd, hrel,
    isAdditiveScroogeDesign_unnormalizedScroogeMoment hσ_dens hadd.le,
    isRelativeScroogeDesign_unnormalizedScroogeMoment hσ_dens (by omega) hrel.le⟩

end RelativeScroogeApprox

end Papers.arxiv_2601_00266
