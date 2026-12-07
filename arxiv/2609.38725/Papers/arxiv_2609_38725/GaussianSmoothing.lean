module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Joint Source-Channel Coding
   of Gaussian Sources over Block Erasure Channels: Nonasymptotic Bounds and Channel-Uniform
   Normal Approximations", arXiv:2609.38725 (v2), https://arxiv.org/abs/2609.38725v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2609_38725.Codes

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Channel Information Densities, Test-Channel Duality, and Smoothed Berry–Esseen

Foundational channel/source measure identities and the source-induced Gaussian-smoothed
Berry–Esseen normal approximation for `arXiv:2609.38725v2` under standard Lean axioms:

1. **BLEC information densities and Gaussian backward test channel**: almost-sure joint
   information density formula for the nonstationary block erasure channel under uniform block
   inputs, pointwise auxiliary-output log-likelihood ratio formula, and equivalence between the
   forward Gaussian rate-distortion optimal test channel and its additive backward Gaussian
   representation.
2. **Bernoulli third-moment and variance-remainder inequalities**: dispersion-to-mean inequality
   `blecVariance_le_log_mul_blecMean`, exact and upper bounds for the third absolute central
   moment of scaled Bernoulli summands, and the exact supremum of `v / (k / 2 + v) ^ (3 / 2)`
   over `v ≥ 0`.
3. **Source-induced Gaussian-smoothed Berry–Esseen**: `r`-summand Gaussian splitting on an
   infinite product space `ℕ → ℝ`, exact normal-tail mixture representation of the smoothed
   Poisson–binomial channel sum, `r → ∞` elimination of the Gaussian third-moment contribution,
   and channel-uniform `O(k^{-1/2})` normal approximation bounds.

## Main declarations

- `Papers.arxiv_2609_38725.ae_jointInfoDensity_blec`,
  `Papers.arxiv_2609_38725.auxInfoDensity_blecBlockKernel`
- `Papers.arxiv_2609_38725.gaussianOptimalTestKernel`,
  `Papers.arxiv_2609_38725.gaussianOptimalTestChannel_backward_eq`,
  `Papers.arxiv_2609_38725.snd_compProd_gaussianOptimalTestKernel`
- `Papers.arxiv_2609_38725.blecVariance_le_log_mul_blecMean`,
  `Papers.arxiv_2609_38725.centered_bernoulli_abs_cube_eq`,
  `Papers.arxiv_2609_38725.centered_bernoulli_abs_cube_le`,
  `Papers.arxiv_2609_38725.div_rpow_three_halves_le`,
  `Papers.arxiv_2609_38725.iSup_div_rpow_three_halves`
- `Papers.arxiv_2609_38725.exists_gaussian_smoothed_berry_esseen`,
  `Papers.arxiv_2609_38725.exists_gaussian_smoothed_uniform_error`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Section II-A & II-B,
- Appendix D, and
- Appendix F.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. BLEC information densities and Gaussian backward test channel -/

private lemma absolutelyContinuous_of_singleton {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    {μ ν : Measure Ω} (h : ∀ ω, ν {ω} = 0 → μ {ω} = 0) : μ ≪ ν :=
  Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [show s = ⋃ ω ∈ s, ({ω} : Set Ω) by ext; simp]
    exact (measure_biUnion_null_iff (Set.to_countable s)).mpr fun ω hω ↦
      h ω (measure_mono_null (Set.singleton_subset_iff.mpr hω) hs)

private lemma ae_of_singleton_ne_zero {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    {μ : Measure Ω} {P : Ω → Prop} (h : ∀ ω, μ {ω} ≠ 0 → P ω) : ∀ᵐ ω ∂μ, P ω := by
  rw [ae_iff, show {ω | ¬ P ω} = ⋃ ω ∈ {z | ¬ P z}, ({ω} : Set Ω) by ext; simp]
  exact (measure_biUnion_null_iff (Set.to_countable _)).mpr fun ω hω ↦
    by_contra fun hne ↦ hω (h ω hne)

private lemma rnDeriv_eq_div_singleton {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] {μ ν : Measure Ω} [IsFiniteMeasure ν]
    (habs : μ ≪ ν) {ω : Ω} (hω : ν {ω} ≠ 0) :
    μ.rnDeriv ν ω = μ {ω} / ν {ω} := by
  have h1 : ∫⁻ z in ({ω} : Set Ω), μ.rnDeriv ν z ∂ν = μ {ω} := by
    rw [← withDensity_apply _ (MeasurableSet.singleton ω), Measure.withDensity_rnDeriv_eq μ ν habs]
  have h2 : ∫⁻ z in ({ω} : Set Ω), μ.rnDeriv ν z ∂ν = ν {ω} * μ.rnDeriv ν ω := by
    rw [setLIntegral_congr_fun (MeasurableSet.singleton ω) (g := fun _ ↦ μ.rnDeriv ν ω)
      (fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz])]
    simp [mul_comm]
  exact (ENNReal.eq_div_iff hω (measure_ne_top ν {ω})).mpr (h2.symm.trans h1)

/-- Multiplicative relation between `blecBlockChannel m n p x y` and `blecMarginalOutput m n p y`
across consistent and inconsistent input–output pairs. -/
theorem blecBlockChannel_mul_eq (m n : ℕ) {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (x : Fin n → BlockSymbol m) (y : Fin n → ErasureSymbol m) :
    blecBlockChannel m n p x y =
      (if IsDecoderConsistent x y then ((2 : ℝ≥0∞) ^ m) ^ unerasedCount y else 0) *
        blecMarginalOutput m n p y := by
  split_ifs with hcons
  · rw [blecBlockChannel_apply, blecMarginalOutput_eq_pi, PMF.pi_apply]
    have hcoord : ∀ i : Fin n, blecChannel m (p i) (x i) (y i) =
        (if y i ≠ .erasure then (2 : ℝ≥0∞) ^ m else 1) * blecSingleMarginal m (p i) (y i) := by
      intro i
      cases hy : y i with
      | erasure => simp [blecChannel_apply_erasure (hp i), blecSingleMarginal_apply_erasure (hp i)]
      | block z =>
        have hxz : x i = z := hcons i z hy
        subst hxz
        have h0 : ((2 : ℝ≥0∞) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
        have ht : ((2 : ℝ≥0∞) ^ m) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h, blecChannel_apply_block_self (hp i),
          blecSingleMarginal_apply_block (hp i), ENNReal.ofReal_div_of_pos (by positivity),
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, div_eq_mul_inv,
          mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
    simp_rw [hcoord, Finset.prod_mul_distrib]
    congr 1
    rw [unerasedCount_def, ← Finset.prod_const, Finset.prod_ite, Finset.prod_const_one, mul_one,
      unerasedPositions_def]
  · rw [zero_mul, blecBlockChannel_apply]
    simp only [isDecoderConsistent_iff, not_forall] at hcons
    rcases hcons with ⟨i, z, hyi, hne⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [hyi, blecChannel_apply_block_of_ne _ (Ne.symm hne)])

private lemma ennRealLog_two_pow_mul_nat (m k : ℕ) :
    ENNReal.log (((2 : ℝ≥0∞) ^ m) ^ k) = ((Real.log ((2 : ℝ) ^ m) * (k : ℝ) : ℝ) : EReal) := by
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ m) ^ k := by positivity
  have heq : (((2 : ℝ≥0∞) ^ m) ^ k) = ENNReal.ofReal (((2 : ℝ) ^ m) ^ k) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [heq, ENNReal.log_ofReal_of_pos hpos, Real.log_pow, mul_comm]

/-- Pointwise auxiliary-output log-likelihood ratio formula for `blecBlockKernel` against the
uniform-input marginal output measure `(blecMarginalOutput m n p).toMeasure`. -/
theorem auxInfoDensity_blecBlockKernel (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (x : Fin n → BlockSymbol m)
    {y : Fin n → ErasureSymbol m} (hy : blecMarginalOutput m n p y ≠ 0) :
    auxInfoDensity (blecBlockKernel m n p) (blecMarginalOutput m n p).toMeasure x y =
      if IsDecoderConsistent x y then
        ((Real.log ((2 : ℝ) ^ m) * (unerasedCount y : ℝ) : ℝ) : EReal)
      else ⊥ := by
  have habs : blecBlockKernel m n p x ≪ (blecMarginalOutput m n p).toMeasure :=
    absolutelyContinuous_of_singleton fun y' hy0 ↦ by
      rw [PMF.toMeasure_apply_singleton _ y' (MeasurableSet.singleton y')] at hy0
      rw [blecBlockKernel_def, discreteChannelToKernel_apply,
        PMF.toMeasure_apply_singleton _ y' (MeasurableSet.singleton y'),
        blecBlockChannel_mul_eq m n hp x y', hy0, mul_zero]
  have hy_meas : (blecMarginalOutput m n p).toMeasure {y} ≠ 0 := by
    rwa [PMF.toMeasure_apply_singleton _ y (MeasurableSet.singleton y)]
  rw [auxInfoDensity_def, rnDeriv_eq_div_singleton habs hy_meas, blecBlockKernel_def,
    discreteChannelToKernel_apply, PMF.toMeasure_apply_singleton _ y (MeasurableSet.singleton y),
    PMF.toMeasure_apply_singleton _ y (MeasurableSet.singleton y),
    blecBlockChannel_mul_eq m n hp x y, ENNReal.mul_div_cancel_right hy (PMF.apply_ne_top _ y)]
  split_ifs <;> simp [ennRealLog_two_pow_mul_nat]

private lemma compProd_blecBlockKernel_singleton (m n : ℕ) (p : Fin n → ℝ)
    (xy : (Fin n → BlockSymbol m) × (Fin n → ErasureSymbol m)) :
    ((blecUniformInput m n).toMeasure.compProd (blecBlockKernel m n p)) {xy} =
      blecUniformInput m n xy.1 * blecBlockChannel m n p xy.1 xy.2 := by
  rw [show ({xy} : Set _) = ({xy.1} : Set _) ×ˢ ({xy.2} : Set _) by ext z; simp [Prod.ext_iff],
    Measure.compProd_apply_prod (MeasurableSet.singleton xy.1) (MeasurableSet.singleton xy.2),
    setLIntegral_congr_fun (MeasurableSet.singleton xy.1)
      (g := fun _ ↦ blecBlockKernel m n p xy.1 {xy.2})
      (fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz])]
  simp [blecBlockKernel_def, discreteChannelToKernel_apply,
    PMF.toMeasure_apply_singleton _ xy.1 (MeasurableSet.singleton xy.1),
    PMF.toMeasure_apply_singleton _ xy.2 (MeasurableSet.singleton xy.2), mul_comm]

/-- Almost-sure formula for the joint channel information density of `blecBlockKernel` driven by
`blecUniformInput`: almost surely, `jointInfoDensity` equals `log(2^m) * unerasedCount(Y^n)`. -/
theorem ae_jointInfoDensity_blec (m n : ℕ) {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ xy ∂((blecUniformInput m n).toMeasure.compProd (blecBlockKernel m n p)),
      jointInfoDensity ((blecUniformInput m n).toMeasure.compProd (blecBlockKernel m n p)) xy =
        ((Real.log ((2 : ℝ) ^ m) * (unerasedCount xy.2 : ℝ) : ℝ) : EReal) := by
  let PXY := (blecUniformInput m n).toMeasure.compProd (blecBlockKernel m n p)
  have hsnd : PXY.map Prod.snd = (blecMarginalOutput m n p).toMeasure := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.map_apply measurable_snd (MeasurableSet.singleton y),
      PMF.toMeasure_apply_singleton _ y (MeasurableSet.singleton y),
      blecMarginalOutput_def, channelOutputPMF_apply_fintype,
      show (Prod.snd ⁻¹' ({y} : Set _) : Set _) = ⋃ x, ({(x, y)} : Set _) by
        ext z; simp [Prod.ext_iff, eq_comm],
      measure_iUnion (fun x₁ x₂ hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (Prod.mk.inj h).1)
        (fun x ↦ MeasurableSet.singleton (x, y)), tsum_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ compProd_blecBlockKernel_singleton m n p (x, y)
  have hprod : ∀ xy : (Fin n → BlockSymbol m) × (Fin n → ErasureSymbol m),
      ((PXY.map Prod.fst).prod (PXY.map Prod.snd)) {xy} =
        blecUniformInput m n xy.1 * blecMarginalOutput m n p xy.2 := fun xy ↦ by
    rw [← Measure.fst, Measure.fst_compProd, hsnd,
      show ({xy} : Set _) = ({xy.1} : Set _) ×ˢ ({xy.2} : Set _) by ext z; simp [Prod.ext_iff],
      Measure.prod_prod, PMF.toMeasure_apply_singleton _ xy.1 (MeasurableSet.singleton xy.1),
      PMF.toMeasure_apply_singleton _ xy.2 (MeasurableSet.singleton xy.2)]
  have hunif_ne : ∀ x, blecUniformInput m n x ≠ 0 := fun x ↦ by
    rw [blecUniformInput_apply]; exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))
  have habs : PXY ≪ (PXY.map Prod.fst).prod (PXY.map Prod.snd) :=
    absolutelyContinuous_of_singleton fun xy h0 ↦ by
      rw [hprod xy] at h0
      rw [compProd_blecBlockKernel_singleton, blecBlockChannel_mul_eq m n hp,
        (mul_eq_zero.mp h0).resolve_left (hunif_ne xy.1), mul_zero, mul_zero]
  refine ae_of_singleton_ne_zero fun xy hne ↦ ?_
  have hxy := compProd_blecBlockKernel_singleton m n p xy
  rw [hxy, blecBlockChannel_mul_eq m n hp] at hne
  have hcons : IsDecoderConsistent xy.1 xy.2 :=
    by_contra fun hc ↦ hne (by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, zero_mul, mul_zero])
  have hmarg_ne : blecMarginalOutput m n p xy.2 ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero, mul_zero])
  have hprod_ne : ((PXY.map Prod.fst).prod (PXY.map Prod.snd)) {xy} ≠ 0 := by
    rw [hprod xy]; exact mul_ne_zero (hunif_ne xy.1) hmarg_ne
  have hprod_lt : blecUniformInput m n xy.1 * blecMarginalOutput m n p xy.2 ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ xy.1) (PMF.apply_ne_top _ xy.2)
  rw [jointInfoDensity_def, rnDeriv_eq_div_singleton habs hprod_ne, hxy, hprod xy,
    blecBlockChannel_mul_eq m n hp, ite_eq_left_iff.mpr fun hc ↦ absurd hcons hc,
    show blecUniformInput m n xy.1 *
        (((2 : ℝ≥0∞) ^ m) ^ unerasedCount xy.2 * blecMarginalOutput m n p xy.2) =
      ((2 : ℝ≥0∞) ^ m) ^ unerasedCount xy.2 *
        (blecUniformInput m n xy.1 * blecMarginalOutput m n p xy.2) by ring,
    ENNReal.mul_div_cancel_right (mul_ne_zero (hunif_ne xy.1) hmarg_ne) hprod_lt,
    ennRealLog_two_pow_mul_nat]

/-- Measurability of the optimal forward Gaussian test-channel map `gaussianOptimalTestChannel`. -/
theorem measurable_gaussianOptimalTestChannel (σ d : ℝ) :
    Measurable (gaussianOptimalTestChannel σ d) := by
  change Measurable (gaussianReal.uncurry ∘ fun s : ℝ ↦
    ((1 - d / σ ^ 2) * s, (d * (1 - d / σ ^ 2)).toNNReal))
  exact measurable_gaussianReal.comp ((measurable_const.mul measurable_id).prodMk measurable_const)

/-- Markov kernel form of the optimal forward Gaussian rate-distortion test channel
$P_{Z \mid S}^*(\cdot \mid s) = \mathcal{N}((1 - d / \sigma^2) s, d (1 - d / \sigma^2))$. -/
def gaussianOptimalTestKernel (σ d : ℝ) : Kernel ℝ ℝ :=
  ⟨gaussianOptimalTestChannel σ d, measurable_gaussianOptimalTestChannel σ d⟩

lemma gaussianOptimalTestKernel_def (σ d : ℝ) :
    gaussianOptimalTestKernel σ d =
      ⟨gaussianOptimalTestChannel σ d, measurable_gaussianOptimalTestChannel σ d⟩ := rfl

@[simp]
theorem gaussianOptimalTestKernel_apply (σ d s : ℝ) :
    gaussianOptimalTestKernel σ d s = gaussianOptimalTestChannel σ d s := rfl

/-- `gaussianOptimalTestKernel σ d` is a Markov kernel for all `σ, d : ℝ`. -/
instance instIsMarkovKernelGaussianOptimalTestKernel (σ d : ℝ) :
    IsMarkovKernel (gaussianOptimalTestKernel σ d) :=
  ⟨fun s ↦ by rw [gaussianOptimalTestKernel_apply, gaussianOptimalTestChannel_def]; infer_instance⟩

private lemma charFunDual_gaussianReal_zero (v : ℝ≥0) (f : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 v) f = Complex.exp (-(v : ℝ) * (f 1 : ℝ) ^ 2 / 2) := by
  have hf : ∀ x : ℝ, f x = f 1 * x := fun x ↦ by simpa [mul_comm] using f.map_smul x (1 : ℝ)
  rw [charFunDual_eq_charFun_map_one,
    show (gaussianReal 0 v).map f = (gaussianReal 0 v).map (fun x ↦ 0 + f 1 * x) by
      congr 1; ext x; rw [hf x, zero_add],
    TauCeti.Probability.gaussianReal_map_const_add_const_mul, charFun_gaussianReal]
  congr 1; simp only [NNReal.coe_mul, NNReal.coe_mk]; push_cast; ring

/-- Backward additive-noise representation of the optimal Gaussian rate-distortion joint law:
for `0 < σ` and `d ∈ (0, σ^2)`, pushing forward `N(0, σ^2 - d) ⊗ N(0, d)` under
`(z, η) ↦ (z + η, z)` produces `(gaussianReal 0 (σ^2)).compProd (gaussianOptimalTestKernel σ d)`. -/
theorem gaussianOptimalTestChannel_backward_eq {σ d : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) :
    ((gaussianReal 0 ⟨σ ^ 2 - d, sub_nonneg.mpr hd.2.le⟩).prod
        (gaussianReal 0 ⟨d, hd.1.le⟩)).map (fun zn : ℝ × ℝ ↦ (zn.1 + zn.2, zn.1)) =
      (gaussianReal 0 ⟨σ ^ 2, (sq_pos_of_pos hσ).le⟩).compProd
        (gaussianOptimalTestKernel σ d) := by
  let α : ℝ := 1 - d / σ ^ 2
  let w : ℝ≥0 := (d * α).toNNReal
  have hσ2 : (0 : ℝ) < σ ^ 2 := sq_pos_of_pos hσ
  have ⟨hd1, hd2⟩ : 0 < d ∧ d < σ ^ 2 := mem_Ioo.mp hd
  have hw_coe : (w : ℝ) = d * α :=
    Real.coe_toNNReal _ (mul_pos hd1 (sub_pos.mpr ((div_lt_one hσ2).mpr hd2))).le
  let vs : ℝ≥0 := ⟨σ ^ 2, hσ2.le⟩
  let vz : ℝ≥0 := ⟨σ ^ 2 - d, sub_nonneg.mpr hd2.le⟩
  let vn : ℝ≥0 := ⟨d, hd1.le⟩
  let _ : IsProbabilityMeasure (gaussianReal 0 vs) := instIsProbabilityMeasureGaussianReal 0 vs
  let _ : IsProbabilityMeasure (gaussianReal 0 vz) := instIsProbabilityMeasureGaussianReal 0 vz
  let _ : IsProbabilityMeasure (gaussianReal 0 vn) := instIsProbabilityMeasureGaussianReal 0 vn
  change ((gaussianReal 0 vz).prod (gaussianReal 0 vn)).map (fun zn : ℝ × ℝ ↦ (zn.1 + zn.2, zn.1)) =
    (gaussianReal 0 vs).compProd (gaussianOptimalTestKernel σ d)
  have hfwd_eq : (gaussianReal 0 vs).compProd (gaussianOptimalTestKernel σ d) =
      ((gaussianReal 0 vs).prod (gaussianReal 0 w)).map
        (fun sξ : ℝ × ℝ ↦ (sξ.1, α * sξ.1 + sξ.2)) := by
    ext A hA
    rw [Measure.compProd_apply hA, Measure.map_apply (by fun_prop) hA,
      Measure.prod_apply (hA.preimage (by fun_prop))]
    refine lintegral_congr fun s ↦ ?_
    have hkern : gaussianOptimalTestKernel σ d s = (gaussianReal 0 w).map (fun ξ ↦ α * s + ξ) := by
      simpa [gaussianOptimalTestKernel_apply, gaussianOptimalTestChannel_def, α, w] using
        (TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 w (α * s) 1).symm
    rw [hkern, Measure.map_apply (by fun_prop) (hA.preimage measurable_prodMk_left)]; rfl
  rw [hfwd_eq]
  let Tbwd : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let Tfwd : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (α • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  let _ : IsProbabilityMeasure (((gaussianReal 0 vz).prod (gaussianReal 0 vn)).map Tbwd) :=
    (Measure.isProbabilityMeasure_map_iff Tbwd.measurable.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (((gaussianReal 0 vs).prod (gaussianReal 0 w)).map Tfwd) :=
    (Measure.isProbabilityMeasure_map_iff Tfwd.measurable.aemeasurable).mpr inferInstance
  change ((gaussianReal 0 vz).prod (gaussianReal 0 vn)).map Tbwd =
    ((gaussianReal 0 vs).prod (gaussianReal 0 w)).map Tfwd
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [charFunDual_map Tbwd L, charFunDual_map Tfwd L, charFunDual_prod, charFunDual_prod,
    charFunDual_gaussianReal_zero, charFunDual_gaussianReal_zero,
    charFunDual_gaussianReal_zero, charFunDual_gaussianReal_zero,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hL1 : L (Tbwd (1, 0)) = L (1, 0) + L (0, 1) := by
    rw [show Tbwd (1, 0) = (1, 0) + (0, 1) by ext <;> simp [Tbwd], L.map_add]
  have hL3 : L (Tfwd (1, 0)) = L (1, 0) + α * L (0, 1) := by
    rw [show Tfwd (1, 0) = (1, 0) + α • ((0 : ℝ), (1 : ℝ)) by ext <;> simp [Tfwd],
      L.map_add, L.map_smul, smul_eq_mul]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  rw [hL1, show L (Tbwd (0, 1)) = L (1, 0) by simp [Tbwd], hL3,
    show L (Tfwd (0, 1)) = L (0, 1) by simp [Tfwd]]
  norm_cast
  have hvs : (vs : ℝ) = σ ^ 2 := rfl
  have hvz : (vz : ℝ) = σ ^ 2 - d := rfl
  have hvn : (vn : ℝ) = d := rfl
  rw [hw_coe, hvs, hvz, hvn]; dsimp only [α]; field_simp [hσ.ne']; ring

/-- Second marginal of the optimal forward Gaussian rate-distortion joint law: for `0 < σ` and
`d ∈ (0, σ^2)`, the reproduction marginal of `(gaussianReal 0 (σ^2)).compProd
(gaussianOptimalTestKernel σ d)` is `gaussianReal 0 (σ^2 - d)`. -/
theorem snd_compProd_gaussianOptimalTestKernel {σ d : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) :
    ((gaussianReal 0 ⟨σ ^ 2, (sq_pos_of_pos hσ).le⟩).compProd
        (gaussianOptimalTestKernel σ d)).snd =
      gaussianReal 0 ⟨σ ^ 2 - d, sub_nonneg.mpr hd.2.le⟩ := by
  let _ : IsProbabilityMeasure (gaussianReal 0 ⟨d, hd.1.le⟩) :=
    instIsProbabilityMeasureGaussianReal 0 ⟨d, hd.1.le⟩
  rw [Measure.snd, ← gaussianOptimalTestChannel_backward_eq hσ hd,
    Measure.map_map measurable_snd (by fun_prop)]
  exact Measure.fst_prod

/-! ### 2. Bernoulli third-moment and variance-remainder inequalities -/

/-- Dispersion-to-mean inequality $V_n \le \log(2^m) \mu_n$ for nonstationary BLECs. -/
theorem blecVariance_le_log_mul_blecMean (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    blecVariance m n p ≤ Real.log ((2 : ℝ) ^ m) * blecMean m n p := by
  rw [blecVariance_def, blecMean_def, ← mul_assoc, ← sq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg _)
  nlinarith [(hp i).1, (hp i).2]

/-- Exact third absolute central moment identity for a `h`-scaled `Bernoulli(1 - p)` variable. -/
theorem centered_bernoulli_abs_cube_eq {p h : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hh : 0 ≤ h) :
    (1 - p) * |h * (1 - (1 - p))| ^ 3 + p * |h * (0 - (1 - p))| ^ 3 =
      h ^ 3 * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2) := by
  rw [show h * (1 - (1 - p)) = h * p by ring, show h * (0 - (1 - p)) = -(h * (1 - p)) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg hh hp.1),
    abs_of_nonneg (mul_nonneg hh (sub_nonneg.mpr hp.2))]
  ring

/-- Upper bound `(1 - p) |h p|^3 + p |h (1 - p)|^3 ≤ h^3 p (1 - p)` for `p ∈ [0, 1]` and `h ≥ 0`. -/
theorem centered_bernoulli_abs_cube_le {p h : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hh : 0 ≤ h) :
    (1 - p) * |h * (1 - (1 - p))| ^ 3 + p * |h * (0 - (1 - p))| ^ 3 ≤
      h ^ 3 * p * (1 - p) := by
  rw [centered_bernoulli_abs_cube_eq hp hh]
  have hfac : p ^ 2 + (1 - p) ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
  have hnn : 0 ≤ h ^ 3 * p * (1 - p) :=
    mul_nonneg (mul_nonneg (pow_nonneg hh 3) hp.1) (sub_nonneg.mpr hp.2)
  nlinarith

private lemma rpow_three_halves_sq {u : ℝ} (hu : 0 ≤ u) :
    (u ^ (3 / 2 : ℝ)) ^ 2 = u ^ 3 := by
  rw [← Real.rpow_natCast (u ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hu]; norm_num

/-- Algebraic variance-remainder inequality: for `k ≥ 1` and `v ≥ 0`,
`v / (k / 2 + v) ^ (3 / 2) ≤ (2 * √2 / (3 * √3)) / √k`. -/
theorem div_rpow_three_halves_le {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : 0 ≤ v) :
    v / ((k : ℝ) / 2 + v) ^ (3 / 2 : ℝ) ≤ (2 * √2 / (3 * √3)) / √(k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let u : ℝ := (k : ℝ) / 2 + v
  have hu_pos : 0 < u := by positivity
  rw [← sq_le_sq₀ (div_nonneg hv (Real.rpow_nonneg hu_pos.le _)) (by positivity),
    div_pow, rpow_three_halves_sq hu_pos.le, div_pow, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt hk_pos.le, div_div, div_le_div_iff₀ (pow_pos hu_pos 3) (by positivity)]
  have hdiff : (2 ^ 2 * 2) * u ^ 3 - v ^ 2 * (3 ^ 2 * 3 * (k : ℝ)) =
      (v - (k : ℝ)) ^ 2 * (8 * v + (k : ℝ)) := by dsimp [u]; ring
  linarith [mul_nonneg (sq_nonneg (v - (k : ℝ))) (by positivity : 0 ≤ 8 * v + (k : ℝ))]

/-- Attainment of the variance-remainder bound at `v = k`. -/
theorem div_rpow_three_halves_eq_self {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) / ((k : ℝ) / 2 + (k : ℝ)) ^ (3 / 2 : ℝ) = (2 * √2 / (3 * √3)) / √(k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let u : ℝ := (k : ℝ) / 2 + (k : ℝ)
  have hu_pos : 0 < u := by positivity
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, rpow_three_halves_sq hu_pos.le, div_pow, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt hk_pos.le, div_div, div_eq_div_iff (pow_pos hu_pos 3).ne' (by positivity)]
  dsimp [u]; ring

/-- Exact supremum `⨆_{v ≥ 0} v / (k / 2 + v) ^ (3 / 2) = (2 * √2 / (3 * √3)) / √k` for `k ≥ 1`. -/
theorem iSup_div_rpow_three_halves {k : ℕ} (hk : 1 ≤ k) :
    (⨆ v : {v : ℝ // 0 ≤ v}, v.1 / ((k : ℝ) / 2 + v.1) ^ (3 / 2 : ℝ)) =
      (2 * √2 / (3 * √3)) / √(k : ℝ) := by
  have hne : Nonempty {v : ℝ // 0 ≤ v} := ⟨⟨0, le_rfl⟩⟩
  have hbdd : BddAbove (Set.range fun v : {v : ℝ // 0 ≤ v} ↦
      v.1 / ((k : ℝ) / 2 + v.1) ^ (3 / 2 : ℝ)) :=
    ⟨(2 * √2 / (3 * √3)) / √(k : ℝ), by rintro _ ⟨v, rfl⟩; exact div_rpow_three_halves_le hk v.2⟩
  refine le_antisymm (ciSup_le fun v ↦ div_rpow_three_halves_le hk v.2) ?_
  rw [← div_rpow_three_halves_eq_self hk]
  exact le_ciSup hbdd ⟨(k : ℝ), Nat.cast_nonneg k⟩

/-! ### 3. Source-induced Gaussian-smoothed Berry–Esseen -/

/-- Coordinate law on `ℕ → ℝ` for the `r`-summand Gaussian splitting: coordinates `j < n` are
centered scaled Bernoulli channel summands `-log(2^m) * (B_j - (1 - p_j))`, and coordinates
`j ≥ n` are `gaussianReal 0 (k / (2 * r))`. -/
def smoothedCoordLaw (m n k r : ℕ) (p : Fin n → ℝ) (j : ℕ) : Measure ℝ :=
  if hj : j < n then
    (ProbabilityTheory.bernoulliMeasure (true : Bool) (false : Bool)
      ⟨1 - max 0 (min 1 (p ⟨j, hj⟩)),
        ⟨sub_nonneg.mpr (max_le zero_le_one (min_le_left 1 _)),
          sub_le_self 1 (le_max_left 0 _)⟩⟩).map
      (fun b : Bool ↦
        -Real.log ((2 : ℝ) ^ m) * ((if b then (1 : ℝ) else 0) - (1 - p ⟨j, hj⟩)))
  else
    gaussianReal 0 ((k : ℝ) / (2 * (r : ℝ))).toNNReal

/-- Every coordinate law `smoothedCoordLaw m n k r p j` is a probability measure. -/
instance instIsProbabilityMeasureSmoothedCoordLaw (m n k r : ℕ) (p : Fin n → ℝ) (j : ℕ) :
    IsProbabilityMeasure (smoothedCoordLaw m n k r p j) := by
  rw [smoothedCoordLaw]
  split_ifs with hj
  · exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
      inferInstance
  · infer_instance

/-- Infinite product probability measure on `ℕ → ℝ` realizing `n` independent centered scaled
Bernoulli channel summands together with independent Gaussian summands of variance `k / (2 * r)`. -/
def smoothedSplitMeasure (m n k r : ℕ) (p : Fin n → ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (smoothedCoordLaw m n k r p)

lemma smoothedSplitMeasure_def (m n k r : ℕ) (p : Fin n → ℝ) :
    smoothedSplitMeasure m n k r p = Measure.infinitePi (smoothedCoordLaw m n k r p) := rfl

/-- `smoothedSplitMeasure` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureSmoothedSplitMeasure (m n k r : ℕ) (p : Fin n → ℝ) :
    IsProbabilityMeasure (smoothedSplitMeasure m n k r p) := by
  rw [smoothedSplitMeasure_def]; infer_instance

/-- Total sum of the `n` centered Bernoulli summands and `r` Gaussian summands on `ℕ → ℝ`. -/
def smoothedSplitSum (n r : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + r), ω j

lemma smoothedSplitSum_def (n r : ℕ) (ω : ℕ → ℝ) :
    smoothedSplitSum n r ω = ∑ j ∈ Finset.range (n + r), ω j := rfl

private lemma integral_smoothedCoord (m n k r : ℕ) (p : Fin n → ℝ) (j : ℕ) (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f (smoothedCoordLaw m n k r p j)) :
    (∫ ω, f (ω j) ∂smoothedSplitMeasure m n k r p) =
      ∫ x, f x ∂smoothedCoordLaw m n k r p j := by
  have hmp : (smoothedSplitMeasure m n k r p).map (fun ω : ℕ → ℝ ↦ ω j) =
      smoothedCoordLaw m n k r p j :=
    (measurePreserving_eval_infinitePi (smoothedCoordLaw m n k r p) j).map_eq
  have hint := integral_map (μ := smoothedSplitMeasure m n k r p)
    (φ := fun ω : ℕ → ℝ ↦ ω j) (measurable_pi_apply j).aemeasurable (hmp.symm ▸ hf)
  rw [hmp] at hint
  exact hint.symm

private lemma bernoulli_coord_moments (h : ℝ) (hh : 0 ≤ h) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    let step : Bool → ℝ := fun b ↦ -h * ((if b then (1 : ℝ) else 0) - (1 - p))
    let q : unitInterval :=
      ⟨1 - max 0 (min 1 p),
        ⟨sub_nonneg.mpr (max_le zero_le_one (min_le_left 1 _)),
          sub_le_self 1 (le_max_left 0 _)⟩⟩
    let ν := (ProbabilityTheory.bernoulliMeasure (true : Bool) (false : Bool) q).map step
    Integrable (fun x : ℝ ↦ |x| ^ 3) ν ∧ (∫ x : ℝ, x ∂ν) = 0 ∧
      (∫ x : ℝ, x ^ 2 ∂ν) = h ^ 2 * (p * (1 - p)) ∧
      (∫ x : ℝ, |x| ^ 3 ∂ν) ≤ h ^ 3 * (p * (1 - p)) := by
  intro step q ν
  have hmeas : Measurable step := Measurable.of_discrete
  have hq : (q : ℝ) = 1 - p := by
    simp [q, min_eq_right hp.2, max_eq_right hp.1]
  have htrue :
      (ProbabilityTheory.bernoulliMeasure (true : Bool) (false : Bool) q).real {true} =
        1 - p := by
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem q (MeasurableSet.singleton true)
        (Set.mem_singleton true) (by simp), hq]
  have hfalse :
      (ProbabilityTheory.bernoulliMeasure (true : Bool) (false : Bool) q).real {false} = p := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem q (MeasurableSet.singleton false)
        (by simp) (Set.mem_singleton false), hq]
    ring
  refine ⟨(integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      hmeas.aemeasurable).mpr Integrable.of_finite, ?_, ?_, ?_⟩
  · rw [integral_map (f := fun x : ℝ ↦ x) hmeas.aemeasurable measurable_id.aestronglyMeasurable,
      integral_fintype Integrable.of_finite, Fintype.sum_bool, htrue, hfalse]
    simp [step]; ring
  · rw [integral_map (f := fun x : ℝ ↦ x ^ 2) hmeas.aemeasurable
        (continuous_pow 2).measurable.aestronglyMeasurable,
      integral_fintype Integrable.of_finite, Fintype.sum_bool, htrue, hfalse]
    simp [step]; ring
  · rw [integral_map (f := fun x : ℝ ↦ |x| ^ 3) hmeas.aemeasurable
        (continuous_abs.pow 3).measurable.aestronglyMeasurable,
      integral_fintype Integrable.of_finite, Fintype.sum_bool, htrue, hfalse]
    simp only [smul_eq_mul, step, ↓reduceIte, neg_mul, abs_neg]
    exact (centered_bernoulli_abs_cube_le hp hh).trans_eq (by ring)

private lemma hasLaw_gaussian_finset_sum (m n k r : ℕ) (p : Fin n → ℝ) (s : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ∑ l ∈ Finset.range s, ω (n + l))
      (gaussianReal 0 (s • ((k : ℝ) / (2 * (r : ℝ))).toNNReal))
      (smoothedSplitMeasure m n k r p) := by
  let v : ℝ≥0 := ((k : ℝ) / (2 * (r : ℝ))).toNNReal
  have hind_all : iIndepFun (fun j (ω : ℕ → ℝ) ↦ ω j) (smoothedSplitMeasure m n k r p) := by
    rw [smoothedSplitMeasure_def]
    exact iIndepFun_infinitePi (P := smoothedCoordLaw m n k r p) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ measurable_id
  induction s with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_smul, gaussianReal_zero_var]
    exact ⟨measurable_const.aemeasurable, Measure.map_const _ 0 |>.trans (by simp)⟩
  | succ s ih =>
    have hcoord : HasLaw (fun ω : ℕ → ℝ ↦ ω (n + s)) (gaussianReal 0 v)
        (smoothedSplitMeasure m n k r p) := by
      refine ⟨(measurable_pi_apply (n + s)).aemeasurable, ?_⟩
      have hmp := (measurePreserving_eval_infinitePi (smoothedCoordLaw m n k r p) (n + s)).map_eq
      simpa [smoothedSplitMeasure_def, smoothedCoordLaw, show ¬ n + s < n by omega, v] using hmp
    let S : Finset ℕ := (Finset.range s).image (n + ·)
    let T : Finset ℕ := {n + s}
    have hdisj : Disjoint S T := by rw [Finset.disjoint_singleton_right]; simp [S]
    have hind_sum : IndepFun (fun ω : ℕ → ℝ ↦ ∑ l ∈ Finset.range s, ω (n + l))
        (fun ω : ℕ → ℝ ↦ ω (n + s)) (smoothedSplitMeasure m n k r p) := by
      have hcomp := (hind_all.indepFun_finset S T hdisj (fun j ↦ measurable_pi_apply j)).comp
        (φ := fun f : S → ℝ ↦ ∑ u : S, f u)
        (ψ := fun g : T → ℝ ↦ g ⟨n + s, Finset.mem_singleton_self _⟩)
        (by fun_prop) (@measurable_pi_apply T (fun _ ↦ ℝ) _ ⟨n + s, Finset.mem_singleton_self _⟩)
      refine hcomp.congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
      dsimp [Function.comp]
      rw [Finset.sum_attach S (fun j ↦ ω j),
        Finset.sum_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab)]
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind_sum ih hcoord
    refine ⟨(Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply (n + l)).aemeasurable, ?_⟩
    simpa [Finset.sum_range_succ, add_smul, one_smul, Pi.add_def, v] using hadd

private lemma measurable_smoothedPair (n r : ℕ) :
    Measurable (fun ω : ℕ → ℝ ↦ (∑ j ∈ Finset.range n, ω j, ∑ l ∈ Finset.range r, ω (n + l))) :=
  (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).prodMk
    (Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply (n + l))

private lemma smoothed_split_pair_map_eq (m n k : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    (smoothedSplitMeasure m n k r p).map
        (fun ω : ℕ → ℝ ↦ (∑ j ∈ Finset.range n, ω j, ∑ l ∈ Finset.range r, ω (n + l))) =
      (((blecErasureSetPMF p).map Finset.card).map
          (fun j : ℕ ↦ blecMean m n p - (j : ℝ) * Real.log ((2 : ℝ) ^ m))).toMeasure.prod
        (gaussianReal 0 ((k : ℝ) / 2).toNNReal) := by
  let h : ℝ := Real.log ((2 : ℝ) ^ m)
  let q : Fin n → unitInterval := fun i ↦
    ⟨1 - max 0 (min 1 (p i)),
      ⟨sub_nonneg.mpr (max_le zero_le_one (min_le_left 1 _)),
        sub_le_self 1 (le_max_left 0 _)⟩⟩
  let μB : Measure (Fin n → Bool) :=
    Measure.pi fun i : Fin n ↦
      ProbabilityTheory.bernoulliMeasure (true : Bool) (false : Bool) (q i)
  have hmask : μB.map (fun b : Fin n → Bool ↦ Finset.univ.filter fun i ↦ b i = true) =
      (blecErasureSetPMF p).toMeasure := by
    refine Measure.ext_of_singleton fun A ↦ ?_
    let bA : Fin n → Bool := fun i ↦ decide (i ∈ A)
    have hpre : (fun b : Fin n → Bool ↦ Finset.univ.filter fun i ↦ b i = true) ⁻¹' {A} =
        Set.univ.pi (fun i ↦ ({bA i} : Set Bool)) := by
      ext b
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
        forall_true_left, bA]
      refine ⟨fun hA i ↦ ?_, fun hb ↦ ?_⟩
      · have hi : i ∈ A ↔ b i = true := by rw [← hA]; simp
        cases hbi : b i <;> simp [hbi] at hi ⊢ <;> simp [hi]
      · ext i; simp [hb i]
    have hq_coe : ∀ i : Fin n, (q i : ℝ) = 1 - p i := fun i ↦ by
      simp [q, min_eq_right (hp i).2, max_eq_right (hp i).1]
    rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton A), hpre,
      Measure.pi_pi, PMF.toMeasure_apply_singleton _ A (MeasurableSet.singleton A),
      blecErasureSetPMF_apply hp,
      ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hp i).2),
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hp i).2),
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (hp i).1),
      ← Finset.prod_compl_mul_prod A, mul_comm]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
      (Finset.prod_congr rfl fun i hi ↦ ?_)
    · have hbi : bA i = true := by simp [bA, hi]
      rw [hbi, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        bernoulliMeasure_real_apply_of_mem_of_notMem (q i) (MeasurableSet.singleton true)
          (Set.mem_singleton true) (by simp), hq_coe i]
    · have hbi : bA i = false := by simp [bA, Finset.mem_compl.mp hi]
      rw [hbi, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        bernoulliMeasure_real_apply_of_notMem_of_mem (q i) (MeasurableSet.singleton false)
          (by simp) (Set.mem_singleton false), hq_coe i, sub_sub_cancel]
  let Φ : (Fin n → Bool) → (Fin n → ℝ) :=
    fun b i ↦ -h * ((if b i then (1 : ℝ) else 0) - (1 - p i))
  have hpi_Φ : μB.map Φ = Measure.pi (fun i : Fin n ↦ smoothedCoordLaw m n k r p i.1) :=
    (measurePreserving_pi
      (fun i : Fin n ↦ ProbabilityTheory.bernoulliMeasure (true : Bool) (false : Bool) (q i))
      (fun i : Fin n ↦ smoothedCoordLaw m n k r p i.1)
      (f := fun i b ↦ -h * ((if b then (1 : ℝ) else 0) - (1 - p i))) fun i ↦
        ⟨Measurable.of_discrete, by simp [smoothedCoordLaw, i.2, q, h]⟩).map_eq
  have hrest : (smoothedSplitMeasure m n k r p).map (fun ω : ℕ → ℝ ↦ fun i : Fin n ↦ ω i.1) =
      Measure.pi (fun i : Fin n ↦ smoothedCoordLaw m n k r p i.1) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.1)
      (MeasurableSet.univ_pi hs)]
    let t : ℕ → Set ℝ := fun j ↦ if hj : j < n then s ⟨j, hj⟩ else Set.univ
    have hpre : (fun ω : ℕ → ℝ ↦ fun i : Fin n ↦ ω i.1) ⁻¹' Set.univ.pi s =
        Set.pi (Finset.range n) t := by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Finset.mem_coe, Finset.mem_range, t]
      exact ⟨fun h j hj ↦ by simp [hj, h ⟨j, hj⟩], fun h i ↦ by simpa [i.2] using h i.1 i.2⟩
    have hmt : ∀ j ∈ Finset.range n, MeasurableSet (t j) := fun j hj ↦ by
      simpa [t, Finset.mem_range.mp hj] using hs ⟨j, Finset.mem_range.mp hj⟩
    rw [hpre, smoothedSplitMeasure_def, Measure.infinitePi_pi (smoothedCoordLaw m n k r p) hmt,
      ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [t, i.2]
  have hlaw_B : (smoothedSplitMeasure m n k r p).map (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, ω j) =
      (((blecErasureSetPMF p).map Finset.card).map
        (fun j : ℕ ↦ blecMean m n p - (j : ℝ) * h)).toMeasure := by
    rw [show (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, ω j) =
        (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i) ∘ (fun ω : ℕ → ℝ ↦ fun i : Fin n ↦ ω i.1) by
          ext ω; simp [Fin.sum_univ_eq_sum_range],
      ← Measure.map_map (by fun_prop) (by fun_prop), hrest, ← hpi_Φ,
      Measure.map_map (by fun_prop) Measurable.of_discrete,
      show (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i) ∘ Φ =
          (fun j : ℕ ↦ blecMean m n p - (j : ℝ) * h) ∘ Finset.card ∘
            (fun b : Fin n → Bool ↦ Finset.univ.filter fun i ↦ b i = true) by
        ext b; simp only [Function.comp_apply, Φ, blecMean_def, h]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_boole]; ring,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      hmask, PMF.toMeasure_map _ (blecErasureSetPMF p) Measurable.of_discrete,
      PMF.toMeasure_map _ ((blecErasureSetPMF p).map Finset.card) Measurable.of_discrete]
  have hlaw_G : (smoothedSplitMeasure m n k r p).map
      (fun ω : ℕ → ℝ ↦ ∑ l ∈ Finset.range r, ω (n + l)) =
        gaussianReal 0 ((k : ℝ) / 2).toNNReal := by
    have h1 := (hasLaw_gaussian_finset_sum m n k r p r).map_eq
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hv_eq : r • ((k : ℝ) / (2 * (r : ℝ))).toNNReal = ((k : ℝ) / 2).toNNReal := by
      ext; rw [NNReal.coe_nsmul, nsmul_eq_mul, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ (by positivity)]; field_simp [hr_ne]
    rwa [hv_eq] at h1
  have hind_all : iIndepFun (fun j (ω : ℕ → ℝ) ↦ ω j) (smoothedSplitMeasure m n k r p) := by
    rw [smoothedSplitMeasure_def]
    exact iIndepFun_infinitePi (P := smoothedCoordLaw m n k r p) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ measurable_id
  let A : Finset ℕ := Finset.range n
  let B : Finset ℕ := (Finset.range r).image (n + ·)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hx hB ↦ by
    rcases Finset.mem_image.mp hB with ⟨l, _, rfl⟩
    exact absurd (Finset.mem_range.mp hx) (by omega)
  have hind_BG : IndepFun (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, ω j)
      (fun ω : ℕ → ℝ ↦ ∑ l ∈ Finset.range r, ω (n + l)) (smoothedSplitMeasure m n k r p) := by
    have hcomp := (hind_all.indepFun_finset A B hdisj (fun j ↦ measurable_pi_apply j)).comp
      (φ := fun f : A → ℝ ↦ ∑ u : A, f u) (ψ := fun g : B → ℝ ↦ ∑ u : B, g u)
      (by fun_prop) (by fun_prop)
    refine hcomp.congr (ae_of_all _ fun ω ↦ Finset.sum_attach A (fun j ↦ ω j))
      (ae_of_all _ fun ω ↦ ?_)
    dsimp [Function.comp]
    rw [Finset.sum_attach B (fun j ↦ ω j),
      Finset.sum_image (fun a _ c _ hac ↦ Nat.add_left_cancel hac)]
  have hm1 : Measurable fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, ω j :=
    Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hm2 : Measurable fun ω : ℕ → ℝ ↦ ∑ l ∈ Finset.range r, ω (n + l) :=
    Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply (n + l)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mp hind_BG,
    hlaw_B, hlaw_G]

/-- Under `smoothedSplitMeasure m n k r p` (`k ≥ 1`, `r ≥ 1`), the cumulative probability
`P[S ≤ blecMean m n p - b]` equals `1` minus the Poisson–binomial Gaussian-tail mixture. -/
theorem smoothedSplitMeasure_sum_le_eq (m n : ℕ) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (b : ℝ) :
    (smoothedSplitMeasure m n k r p).real
        {ω | smoothedSplitSum n r ω ≤ blecMean m n p - b} =
      1 - ∑ j ∈ Finset.range (n + 1),
        erasureCountPMF p j *
          ProbabilityTheory.gaussianQ
            (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - b) / √((k : ℝ) / 2)) := by
  let h : ℝ := Real.log ((2 : ℝ) ^ m)
  let vk : ℝ≥0 := ((k : ℝ) / 2).toNNReal
  have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  have hvk_ne : vk ≠ 0 := fun h0 ↦ by
    have := congrArg NNReal.toReal h0
    rw [Real.coe_toNNReal _ hk_pos.le, NNReal.coe_zero] at this; linarith
  let E : Set (ℝ × ℝ) := {uz | uz.1 + uz.2 ≤ blecMean m n p - b}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hprob : (smoothedSplitMeasure m n k r p).real
      {ω | smoothedSplitSum n r ω ≤ blecMean m n p - b} =
      ((((blecErasureSetPMF p).map Finset.card).map
        (fun j : ℕ ↦ blecMean m n p - (j : ℝ) * h)).toMeasure.prod
          (gaussianReal 0 vk)).real E := by
    simp only [measureReal_def]
    rw [← smoothed_split_pair_map_eq m n k hr hp,
      Measure.map_apply (measurable_smoothedPair n r) hE_meas]
    congr 2; ext ω; simp [E, smoothedSplitSum_def, Finset.sum_range_add]
  rw [hprob, measureReal_def, Measure.prod_apply hE_meas]
  let qcount : PMF ℕ := (blecErasureSetPMF p).map Finset.card
  let x0_blk : Fin n → BlockSymbol m := fun _ _ ↦ false
  have hq_apply : ∀ j : ℕ, qcount j = ENNReal.ofReal (erasureCountPMF p j) := fun j ↦ by
    have hm := map_unerasedCount_blecBlockChannel hp x0_blk j
    rwa [blecBlockChannel_eq_map_blecMaskOutput m n hp x0_blk, PMF.map_comp,
      show unerasedCount ∘ (fun A ↦ blecMaskOutput A x0_blk) = Finset.card by ext A; simp] at hm
  let fE : ℕ → ℝ≥0∞ := fun j ↦
    gaussianReal 0 vk (Prod.mk (blecMean m n p - (j : ℝ) * h) ⁻¹' E)
  have hlint : (∫⁻ u, gaussianReal 0 vk (Prod.mk u ⁻¹' E)
      ∂(qcount.map (fun j : ℕ ↦ blecMean m n p - (j : ℝ) * h)).toMeasure) =
      ∑ j ∈ Finset.range (n + 1), qcount j * fE j := by
    have hmeas_g : Measurable fun u : ℝ ↦ gaussianReal 0 vk (Prod.mk u ⁻¹' E) :=
      Kernel.measurable_kernel_prodMk_left (κ := Kernel.const ℝ (gaussianReal 0 vk)) hE_meas
    rw [← PMF.toMeasure_map (fun j : ℕ ↦ blecMean m n p - (j : ℝ) * h) qcount
        Measurable.of_discrete,
      lintegral_map (f := fun u : ℝ ↦ gaussianReal 0 vk (Prod.mk u ⁻¹' E)) hmeas_g
        Measurable.of_discrete, lintegral_countable']
    refine (tsum_eq_sum fun j hj ↦ ?_).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    · simp only [Finset.mem_range, not_lt] at hj
      have hgt : Fintype.card (Fin n) < j := by simpa using (by omega : n < j)
      rw [PMF.toMeasure_apply_singleton _ j (MeasurableSet.singleton j), hq_apply,
        erasureCountPMF_def, ProbabilityTheory.poissonBinomialElemPoly_eq_zero_of_card_lt hgt,
        ENNReal.ofReal_zero, mul_zero]
    · rw [PMF.toMeasure_apply_singleton _ j (MeasurableSet.singleton j), mul_comm]
  rw [hlint, ENNReal.toReal_sum (fun j _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ j)
    (measure_ne_top _ _))]
  have hterm : ∀ j ∈ Finset.range (n + 1), (qcount j * fE j).toReal =
      erasureCountPMF p j *
        (1 - ProbabilityTheory.gaussianQ (((j : ℝ) * h - b) / √((k : ℝ) / 2))) := by
    intro j _
    rw [ENNReal.toReal_mul, hq_apply, ENNReal.toReal_ofReal (erasureCountPMF_nonneg hp j)]
    congr 1
    have hslice : Prod.mk (blecMean m n p - (j : ℝ) * h) ⁻¹' E = Iic ((j : ℝ) * h - b) := by
      ext z; change blecMean m n p - (j : ℝ) * h + z ≤ blecMean m n p - b ↔ z ≤ (j : ℝ) * h - b
      exact ⟨fun hz ↦ by linarith, fun hz ↦ by linarith⟩
    rw [show (fE j).toReal =
          (gaussianReal 0 vk).real (Prod.mk (blecMean m n p - (j : ℝ) * h) ⁻¹' E) from rfl,
      hslice, ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hvk_ne,
      Real.coe_toNNReal _ hk_pos.le, sub_zero, ProbabilityTheory.gaussianQ_eq_one_sub_cdf]; ring
  rw [Finset.sum_congr rfl hterm,
    show (∑ j ∈ Finset.range (n + 1),
        erasureCountPMF p j *
          (1 - ProbabilityTheory.gaussianQ (((j : ℝ) * h - b) / √((k : ℝ) / 2)))) =
      (∑ j ∈ Finset.range (n + 1), erasureCountPMF p j) -
        ∑ j ∈ Finset.range (n + 1),
          erasureCountPMF p j *
            ProbabilityTheory.gaussianQ (((j : ℝ) * h - b) / √((k : ℝ) / 2)) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
    sum_erasureCountPMF]

/-- Strict upper-tail identity `P[S > blecMean m n p - b]` for the `r`-split smoothed sum. -/
theorem smoothedSplitMeasure_sum_gt_eq (m n : ℕ) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (b : ℝ) :
    (smoothedSplitMeasure m n k r p).real
        {ω | blecMean m n p - b < smoothedSplitSum n r ω} =
      ∑ j ∈ Finset.range (n + 1),
        erasureCountPMF p j *
          ProbabilityTheory.gaussianQ
            (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - b) / √((k : ℝ) / 2)) := by
  have hmeas : MeasurableSet {ω : ℕ → ℝ | smoothedSplitSum n r ω ≤ blecMean m n p - b} :=
    measurableSet_le (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j) measurable_const
  rw [show {ω : ℕ → ℝ | blecMean m n p - b < smoothedSplitSum n r ω} =
        {ω : ℕ → ℝ | smoothedSplitSum n r ω ≤ blecMean m n p - b}ᶜ by ext; simp [not_le],
    measureReal_compl hmeas, probReal_univ, smoothedSplitMeasure_sum_le_eq m n hk hr hp b]; ring

/-- Non-strict upper-tail identity `P[S ≥ blecMean m n p - b] = P[S > blecMean m n p - b]` for the
`r`-split smoothed sum (by atomlessness of the positive-variance Gaussian summand). -/
theorem smoothedSplitMeasure_sum_ge_eq (m n : ℕ) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (b : ℝ) :
    (smoothedSplitMeasure m n k r p).real
        {ω | blecMean m n p - b ≤ smoothedSplitSum n r ω} =
      ∑ j ∈ Finset.range (n + 1),
        erasureCountPMF p j *
          ProbabilityTheory.gaussianQ
            (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - b) / √((k : ℝ) / 2)) := by
  rw [← smoothedSplitMeasure_sum_gt_eq m n hk hr hp b]
  let c : ℝ := blecMean m n p - b
  have heq_zero : smoothedSplitMeasure m n k r p {ω | smoothedSplitSum n r ω = c} = 0 := by
    let vk : ℝ≥0 := ((k : ℝ) / 2).toNNReal
    have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by positivity
    have hvk_ne : vk ≠ 0 := fun h0 ↦ by
      have := congrArg NNReal.toReal h0
      rw [Real.coe_toNNReal _ hk_pos.le, NNReal.coe_zero] at this; linarith
    let _ : NullSingletonClass (gaussianReal 0 vk) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal hvk_ne
    let S0 : Set (ℝ × ℝ) := {uz | uz.1 + uz.2 = c}
    have hS0 : MeasurableSet S0 :=
      measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
    have hpre : {ω : ℕ → ℝ | smoothedSplitSum n r ω = c} =
        (fun ω : ℕ → ℝ ↦ (∑ j ∈ Finset.range n, ω j, ∑ l ∈ Finset.range r, ω (n + l))) ⁻¹' S0 := by
      ext ω; simp [S0, smoothedSplitSum_def, Finset.sum_range_add]
    rw [hpre, ← Measure.map_apply (measurable_smoothedPair n r) hS0,
      smoothed_split_pair_map_eq m n k hr hp, Measure.prod_apply hS0]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left
      (κ := Kernel.const ℝ (gaussianReal 0 vk)) hS0)).mpr (ae_of_all _ fun u ↦ ?_)
    have hsingle : Prod.mk u ⁻¹' S0 = {c - u} := by
      ext z; change u + z = c ↔ z = c - u; exact ⟨fun hz ↦ by linarith, fun hz ↦ by linarith⟩
    change gaussianReal 0 vk (Prod.mk u ⁻¹' S0) = 0; rw [hsingle, measure_singleton]
  have hunion : {ω : ℕ → ℝ | c ≤ smoothedSplitSum n r ω} =
      {ω : ℕ → ℝ | smoothedSplitSum n r ω = c} ∪ {ω : ℕ → ℝ | c < smoothedSplitSum n r ω} := by
    ext ω; simp [le_iff_eq_or_lt, eq_comm]
  have hmeas_eq : smoothedSplitMeasure m n k r p {ω | c ≤ smoothedSplitSum n r ω} =
      smoothedSplitMeasure m n k r p {ω | c < smoothedSplitSum n r ω} := by
    rw [hunion]
    refine le_antisymm ((measure_union_le _ _).trans ?_) (measure_mono Set.subset_union_right)
    rw [heq_zero, zero_add]
  rw [measureReal_def, measureReal_def, hmeas_eq]

/-- Explicit-constant source-induced Gaussian-smoothed Berry–Esseen inequality (`C_BE = 27`),
derived by applying Berry–Esseen to the `n + r` summands of `smoothedSplitMeasure` and taking
`r → ∞`. -/
theorem gaussian_smoothed_berry_esseen_le (m n : ℕ) {k : ℕ} (hk : 1 ≤ k) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (b : ℝ) :
    |(∑ j ∈ Finset.range (n + 1),
        erasureCountPMF p j *
          ProbabilityTheory.gaussianQ
            (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - b) / √((k : ℝ) / 2))) -
      ProbabilityTheory.gaussianQ ((blecMean m n p - b) / combinedStdDev m n k p)| ≤
      27 * (Real.log ((2 : ℝ) ^ m) * blecVariance m n p) / (combinedStdDev m n k p) ^ 3 := by
  let h : ℝ := Real.log ((2 : ℝ) ^ m)
  have hh : 0 ≤ h := Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  let Snk : ℝ := combinedStdDev m n k p
  have hSnk_pos : 0 < Snk := combinedStdDev_pos m n hk hp
  let M3 : ℝ := (k : ℝ) ^ ((3 : ℝ) / 2) / √Real.pi
  let lhs : ℝ :=
    |(∑ j ∈ Finset.range (n + 1),
        erasureCountPMF p j *
          ProbabilityTheory.gaussianQ (((j : ℝ) * h - b) / √((k : ℝ) / 2))) -
      ProbabilityTheory.gaussianQ ((blecMean m n p - b) / Snk)|
  have hr_bound : ∀ r : ℕ, 1 ≤ r →
      lhs ≤ 27 * (h * blecVariance m n p + M3 * (√(r : ℝ))⁻¹) / Snk ^ 3 := by
    intro r hr
    let P := smoothedSplitMeasure m n k r p
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    let vr : ℝ≥0 := ((k : ℝ) / (2 * (r : ℝ))).toNNReal
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hvr_coe : (vr : ℝ) = (k : ℝ) / (2 * (r : ℝ)) := Real.coe_toNNReal _ (by positivity)
    have hind : iIndepFun ((Finset.range (n + r)).restrict X) P := by
      dsimp [P]; rw [smoothedSplitMeasure_def]
      exact (iIndepFun_infinitePi (P := smoothedCoordLaw m n k r p) (X := fun _ (x : ℝ) ↦ x)
        fun _ ↦ measurable_id).restrict (Finset.range (n + r))
    have hint3 : ∀ j < n + r, Integrable (fun ω ↦ |X j ω| ^ 3) P := fun j _ ↦ by
      have hmp := (measurePreserving_eval_infinitePi (smoothedCoordLaw m n k r p) j).map_eq
      refine (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
        (measurable_pi_apply j).aemeasurable).mp ?_
      dsimp [P, X]; rw [smoothedSplitMeasure_def, hmp, smoothedCoordLaw]
      split_ifs with hj
      · exact (bernoulli_coord_moments h hh (hp ⟨j, hj⟩)).1
      · change Integrable (fun x : ℝ ↦ |x| ^ 3) (gaussianReal 0 vr)
        simpa using (memLp_id_gaussianReal (μ := 0) (v := vr) 3).integrable_norm_pow (by norm_num)
    have hmean : ∀ j < n + r, ∫ ω, X j ω ∂P = 0 := fun j _ ↦ by
      dsimp [P, X]
      rw [integral_smoothedCoord m n k r p j (fun x ↦ x) measurable_id.aestronglyMeasurable,
        smoothedCoordLaw]
      split_ifs with hj
      · exact (bernoulli_coord_moments h hh (hp ⟨j, hj⟩)).2.1
      · simp
    have hvar_sum : ∑ j ∈ Finset.range (n + r), ∫ ω, X j ω ^ 2 ∂P = Snk ^ 2 := by
      rw [Finset.sum_range_add]
      have h1 : ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P = blecVariance m n p := by
        rw [← Fin.sum_univ_eq_sum_range, blecVariance_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [P, X]
        rw [integral_smoothedCoord m n k r p i.1 (fun x ↦ x ^ 2)
          (continuous_pow 2).measurable.aestronglyMeasurable]
        simpa [smoothedCoordLaw, i.2, h] using (bernoulli_coord_moments h hh (hp i)).2.2.1
      have h2 : ∑ l ∈ Finset.range r, ∫ ω, X (n + l) ω ^ 2 ∂P = (k : ℝ) / 2 := by
        have hterm : ∀ l ∈ Finset.range r, ∫ ω, X (n + l) ω ^ 2 ∂P = (k : ℝ) / (2 * (r : ℝ)) := by
          intro l _; dsimp [P, X]
          rw [integral_smoothedCoord m n k r p (n + l) (fun x ↦ x ^ 2)
            (continuous_pow 2).measurable.aestronglyMeasurable,
            smoothedCoordLaw, dite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by omega)]
          simpa [vr, hvr_coe] using TauCeti.Probability.integral_sq_gaussianReal 0 vr
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hr_pos.ne']
      rw [h1, h2, add_comm, show Snk ^ 2 = (k : ℝ) / 2 + blecVariance m n p by
        dsimp [Snk]; rw [combinedStdDev_def,
          Real.sq_sqrt (add_pos_of_pos_of_nonneg (by positivity) (blecVariance_nonneg m n hp)).le]]
    have hB_pos : 0 < ∑ j ∈ Finset.range (n + r), ∫ ω, X j ω ^ 2 ∂P :=
      hvar_sum ▸ sq_pos_of_pos hSnk_pos
    have hcube_sum : ∑ j ∈ Finset.range (n + r), ∫ ω, |X j ω| ^ 3 ∂P ≤
        h * blecVariance m n p + M3 * (√(r : ℝ))⁻¹ := by
      rw [Finset.sum_range_add]
      have hc1 : ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P ≤ h * blecVariance m n p := by
        rw [← Fin.sum_univ_eq_sum_range, blecVariance_def,
          show h * (h ^ 2 * ∑ i : Fin n, p i * (1 - p i)) =
            ∑ i : Fin n, h ^ 3 * (p i * (1 - p i)) by rw [← mul_assoc, ← pow_succ', Finset.mul_sum]]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        dsimp [P, X]
        rw [integral_smoothedCoord m n k r p i.1 (fun x ↦ |x| ^ 3)
          (continuous_abs.pow 3).measurable.aestronglyMeasurable]
        simpa [smoothedCoordLaw, i.2, h] using (bernoulli_coord_moments h hh (hp i)).2.2.2
      have hc2 : ∑ l ∈ Finset.range r, ∫ ω, |X (n + l) ω| ^ 3 ∂P = M3 * (√(r : ℝ))⁻¹ := by
        have hterm : ∀ l ∈ Finset.range r, ∫ ω, |X (n + l) ω| ^ 3 ∂P =
            ((k : ℝ) / (r : ℝ)) ^ ((3 : ℝ) / 2) / √Real.pi := fun l _ ↦ by
          dsimp [P, X]
          rw [integral_smoothedCoord m n k r p (n + l) (fun x ↦ |x| ^ 3)
            (continuous_abs.pow 3).measurable.aestronglyMeasurable,
            smoothedCoordLaw, dite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by omega)]
          have hgm := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 vr 3
          simp only [sub_zero, hvr_coe] at hgm
          rwa [show 2 * ((k : ℝ) / (2 * (r : ℝ))) = (k : ℝ) / (r : ℝ) by field_simp [hr_pos.ne'],
            show (((3 : ℕ) : ℝ) + 1) / 2 = 2 by norm_num, Real.Gamma_two, mul_one] at hgm
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Real.div_rpow (Nat.cast_nonneg k) hr_pos.le,
          show (r : ℝ) ^ ((3 : ℝ) / 2) = (r : ℝ) * √(r : ℝ) by
            rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hr_pos, Real.rpow_one,
              Real.sqrt_eq_rpow]]
        dsimp [M3]
        field_simp [hr_pos.ne', (Real.sqrt_pos.mpr hr_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
      linarith
    let x0 : ℝ := (blecMean m n p - b) / Snk
    have hbe := ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le
      (fun j _ ↦ (measurable_pi_apply j).aemeasurable) hind hint3 hmean hB_pos x0
    have hsqrtB : √(∑ j ∈ Finset.range (n + r), ∫ ω', X j ω' ^ 2 ∂P) = Snk := by
      rw [hvar_sum, Real.sqrt_sq hSnk_pos.le]
    have hset : {ω : ℕ → ℝ | Snk⁻¹ * ∑ j ∈ Finset.range (n + r), X j ω ≤ x0} =
        {ω : ℕ → ℝ | smoothedSplitSum n r ω ≤ blecMean m n p - b} := by
      ext ω; simp only [Set.mem_ofPred_eq, smoothedSplitSum_def, X, x0]
      rw [inv_mul_le_iff₀ hSnk_pos, mul_comm Snk, div_mul_cancel₀ _ hSnk_pos.ne']
    rw [hsqrtB, hset, smoothedSplitMeasure_sum_le_eq m n hk hr hp b,
      show cdf (gaussianReal 0 1) x0 = 1 - ProbabilityTheory.gaussianQ x0 by
        rw [ProbabilityTheory.gaussianQ_eq_one_sub_cdf]; ring,
      show |(1 - ∑ j ∈ Finset.range (n + 1),
          erasureCountPMF p j *
            ProbabilityTheory.gaussianQ (((j : ℝ) * h - b) / √((k : ℝ) / 2))) -
        (1 - ProbabilityTheory.gaussianQ x0)| = lhs by
          dsimp [lhs, x0]; rw [← abs_neg]; congr 1; ring,
      hvar_sum, show (Snk ^ 2) ^ (-(3 / 2 : ℝ)) = (Snk ^ 3)⁻¹ by
        rw [← Real.rpow_natCast Snk 2, ← Real.rpow_mul hSnk_pos.le,
          show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by push_cast; norm_num,
          Real.rpow_neg hSnk_pos.le, Real.rpow_natCast]] at hbe
    exact (hbe.trans (mul_le_mul_of_nonneg_left hcube_sum (by positivity))).trans_eq (by ring)
  have htend_inv_sqrt : Tendsto (fun r : ℕ ↦ (√(r : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_inv, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htend :
      Tendsto (fun r : ℕ ↦ 27 * (h * blecVariance m n p + M3 * (√(r : ℝ))⁻¹) / Snk ^ 3)
        atTop (𝓝 (27 * (h * blecVariance m n p) / Snk ^ 3)) := by
    simpa using (((tendsto_const_nhds.mul htend_inv_sqrt).const_add
      (h * blecVariance m n p)).const_mul 27).div_const (Snk ^ 3)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend ((eventually_ge_atTop 1).mono hr_bound)

/-- Existence of an absolute Berry–Esseen constant `C_BE > 0` bounding the Kolmogorov error of
the source-induced Gaussian-smoothed Poisson–binomial channel distribution uniformly over all
block sizes `m`, blocklengths `n`, source blocklengths `k ≥ 1`, erasure profiles `p`, and
thresholds `b`. -/
theorem exists_gaussian_smoothed_berry_esseen :
    ∃ C_BE > 0, ∀ (m n k : ℕ), 1 ≤ k →
      ∀ (p : Fin n → ℝ), (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) → ∀ b : ℝ,
        |(∑ j ∈ Finset.range (n + 1),
            erasureCountPMF p j *
              ProbabilityTheory.gaussianQ
                (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - b) / √((k : ℝ) / 2))) -
          ProbabilityTheory.gaussianQ ((blecMean m n p - b) / combinedStdDev m n k p)| ≤
        C_BE * (Real.log ((2 : ℝ) ^ m) * blecVariance m n p) /
          (combinedStdDev m n k p) ^ 3 :=
  ⟨27, by positivity, fun m n k hk p hp b ↦ gaussian_smoothed_berry_esseen_le m n hk hp b⟩

/-- Explicit-constant channel-uniform normal approximation error bound (`C_SM = 18 * √2 / √3`),
combining `gaussian_smoothed_berry_esseen_le` with `div_rpow_three_halves_le`. -/
theorem gaussian_smoothed_uniform_error_le (m n : ℕ) {k : ℕ} (hk : 1 ≤ k) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (b : ℝ) :
    |(∑ j ∈ Finset.range (n + 1),
        erasureCountPMF p j *
          ProbabilityTheory.gaussianQ
            (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - b) / √((k : ℝ) / 2))) -
      ProbabilityTheory.gaussianQ ((blecMean m n p - b) / combinedStdDev m n k p)| ≤
      (27 * (2 * √2 / (3 * √3))) * Real.log ((2 : ℝ) ^ m) / √(k : ℝ) := by
  have hh : 0 ≤ Real.log ((2 : ℝ) ^ m) :=
    Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hv : 0 ≤ blecVariance m n p := blecVariance_nonneg m n hp
  let u : ℝ := (k : ℝ) / 2 + blecVariance m n p
  have hu_pos : 0 < u := add_pos_of_pos_of_nonneg (by positivity) hv
  have hSnk3 : (combinedStdDev m n k p) ^ 3 = u ^ (3 / 2 : ℝ) := by
    rw [combinedStdDev_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hu_pos.le]
    norm_num
  refine (gaussian_smoothed_berry_esseen_le m n hk hp b).trans ?_
  rw [hSnk3,
    show 27 * (Real.log ((2 : ℝ) ^ m) * blecVariance m n p) / u ^ (3 / 2 : ℝ) =
      27 * Real.log ((2 : ℝ) ^ m) * (blecVariance m n p / u ^ (3 / 2 : ℝ)) by ring,
    show (27 * (2 * √2 / (3 * √3))) * Real.log ((2 : ℝ) ^ m) / √(k : ℝ) =
      27 * Real.log ((2 : ℝ) ^ m) * ((2 * √2 / (3 * √3)) / √(k : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left (div_rpow_three_halves_le hk hv) (by positivity)

/-- Existence of a channel-uniform constant `C_SM > 0` such that the Gaussian-smoothed
Poisson–binomial normal approximation error is bounded by `C_SM * log(2^m) / √k` uniformly over
all `n`, `k ≥ 1`, `p : Fin n → [0, 1]`, and `b : ℝ`. -/
theorem exists_gaussian_smoothed_uniform_error :
    ∃ C_SM > 0, ∀ (m n k : ℕ), 1 ≤ k →
      ∀ (p : Fin n → ℝ), (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) → ∀ b : ℝ,
        |(∑ j ∈ Finset.range (n + 1),
            erasureCountPMF p j *
              ProbabilityTheory.gaussianQ
                (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - b) / √((k : ℝ) / 2))) -
          ProbabilityTheory.gaussianQ ((blecMean m n p - b) / combinedStdDev m n k p)| ≤
        C_SM * Real.log ((2 : ℝ) ^ m) / √(k : ℝ) :=
  ⟨27 * (2 * √2 / (3 * √3)), by positivity,
    fun m n k hk p hp b ↦ gaussian_smoothed_uniform_error_le m n hk hp b⟩

end Papers.arxiv_2609_38725
