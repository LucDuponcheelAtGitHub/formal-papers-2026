module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Liu, Alexander Schied, Zhenyu Shen,
   "Dynamic Lagrange Multipliers in a Non-concave Utility Framework", arXiv:2604.14924,
   https://arxiv.org/abs/2604.14924. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
public import Papers.arxiv_2604_14924.EnvelopeDuality
public import Papers.arxiv_2604_14924.PricingKernel

import Papers.arxiv_2604_14924.TimeSpaceIto
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.Martingale.Local.Centering
import TauCeti.Probability.Martingale.Local.Nonnegative
import TauCeti.Probability.Process.Patching

/-!
# Black–Scholes Wealth Dynamics, Pricing Kernel SDE, and Budget Supermartingale Inequality

Formalizes Sections 2–3 of `arXiv:2604.14924v1` (lines 335–412, 613–615):
1. Projected Brownian motion `projectedBrownian`, 1D/`d`-D pricing kernel SDEs, and the martingale
   property of `t ↦ e^{r t} ξ_t`.
2. Admissible portfolios, the Black–Scholes wealth SDE (Eq. (2.1))
   (`IsWealthProcess`, linearity, pure-bond and constant-portfolio solutions), and discounted vs.
   pointwise utility-domain admissibility.
3. Driftless discounted-wealth SDE (`pricingKernel_mul_wealth_sde_indist`) and the conditional,
   unconditional, and risk-neutral budget supermartingale inequalities.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory Metric ProbabilityTheory Set
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}

/-! ### Private Measure, Predictability, and Time-Integral Helpers -/

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma continuous_exp_shift (r b : ℝ) :
    Continuous (fun s : ℝ≥0 ↦ Real.exp (r * ((s : ℝ) - b))) :=
  Real.continuous_exp.comp (continuous_const.mul (NNReal.continuous_coe.sub continuous_const))

private lemma isStronglyPredictable_coe_time (ℱ : Filtration ℝ≥0 mΩ) :
    IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) :=
  (show StronglyAdapted ℱ fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ) from
    fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous fun _ ↦
      NNReal.continuous_coe

private lemma isStronglyPredictable_exp_mul (ℱ : Filtration ℝ≥0 mΩ) (a b : ℝ) :
    IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ Real.exp (a * ((s : ℝ) - b))) :=
  (Real.continuous_exp.comp (continuous_const.mul
    (continuous_id.sub continuous_const))).comp_stronglyMeasurable
    (isStronglyPredictable_coe_time ℱ)

private lemma integral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ≥0} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc (a : ℝ) (b : ℝ))) :
    ∫ s in Ioc a b, f (s : ℝ) ∂nnvolume = ∫ u in (a : ℝ)..(b : ℝ), f u := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
  have hsub : Ioc (a : ℝ) (b : ℝ) ⊆ Ici 0 := fun _ hx ↦ a.coe_nonneg.trans hx.1.le
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by ext s; simp [Set.mem_Ioc]
  have hres : volume.restrict (Ioc (a : ℝ) (b : ℝ)) =
      (nnvolume.restrict (Ioc a b)).map ((↑) : ℝ≥0 → ℝ) := by
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
  rw [hres, integral_map NNReal.continuous_coe.measurable.aemeasurable
    (hres ▸ (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)]

private lemma hasDerivAt_exp_linear (a b x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (a * u + b)) (a * Real.exp (a * x + b)) x := by
  simpa only [mul_comm, mul_one] using (((hasDerivAt_id' x).const_mul a).add_const b).exp

private lemma integral_Ioc_exp_rate {r c : ℝ} {a b t₀ : ℝ≥0} (hab : a ≤ b) :
    ∫ u in Ioc a b, r * (c * Real.exp (r * ((u : ℝ) - (t₀ : ℝ)))) ∂nnvolume =
      c * Real.exp (r * ((b : ℝ) - (t₀ : ℝ))) - c * Real.exp (r * ((a : ℝ) - (t₀ : ℝ))) := by
  have hcont : Continuous (fun u : ℝ ↦ r * (c * Real.exp (r * (u - (t₀ : ℝ))))) :=
    continuous_const.mul (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  rw [integral_Ioc_nnvolume_eq_intervalIntegral hab hcont.continuousOn]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ c * Real.exp (r * (u - (t₀ : ℝ)))) (fun u _ ↦ ?_)
    (hcont.intervalIntegrable ..)
  convert ((hasDerivAt_exp_linear r (-(r * (t₀ : ℝ))) u).const_mul c).congr_deriv
    (show c * (r * Real.exp (r * u + -(r * (t₀ : ℝ)))) =
      r * (c * Real.exp (r * u + -(r * (t₀ : ℝ)))) by ring) using 1
  · ext v; congr 2; ring
  · congr 3; ring

private lemma locallyBrownianIntegrable_finsetSum {κ : Type*} (s : Finset κ)
    {H : κ → ℝ≥0 → Ω → ℝ} (hH : ∀ k ∈ s, LocallyBrownianIntegrable ℱ P (H k)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ k ∈ s, H k t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)
      (ξ := fun _ ↦ (0 : ℝ))).mpr stronglyMeasurable_const
  | insert a s ha ih =>
    rw [show (fun t ω ↦ ∑ k ∈ insert a s, H k t ω) = fun t ω ↦ H a t ω + ∑ k ∈ s, H k t ω from
      by ext t ω; exact Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hH k (Finset.mem_insert_of_mem hk))

private lemma locallyBrownianIntegrable_mul_predictableLeftSample {H X : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) (hX_ad : Adapted ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) :
    LocallyBrownianIntegrable ℱ P (fun u ω ↦ predictableLeftSample X u ω * H u ω) :=
  hH.mul_continuous_predictable
    (isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable)
    (hX_cont.mono fun _ hcX ↦ hcX.congr fun u ↦ (predictableLeftSample_eq_of_continuous hcX u).symm)

private lemma locallyBrownianIntegrable_of_adapted_ae_continuous {X : ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) :
    LocallyBrownianIntegrable ℱ P (predictableLeftSample X) := by
  simpa only [mul_one] using locallyBrownianIntegrable_mul_predictableLeftSample
    ((locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ (1 : ℝ))).mpr
      stronglyMeasurable_const) hX_ad hX_cont

private lemma isStronglyPredictable_ite_gt_const {t₀ : ℝ≥0} {ξ : Ω → ℝ}
    (hξ : StronglyMeasurable[ℱ t₀] ξ) :
    IsStronglyPredictable ℱ (fun s ω ↦ if t₀ < s then ξ ω else 0) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine Measurable.stronglyMeasurable fun S hS ↦ ?_
  have hIoi : MeasurableSet[ℱ.predictable] (Ioi t₀ ×ˢ (ξ ⁻¹' S)) :=
    measurableSet_predictable_Ioi_prod (hξ.measurable hS)
  by_cases h0 : (0 : ℝ) ∈ S
  · convert hIoi.union (measurableSet_predictable_Ioi_prod
      (MeasurableSet.univ : MeasurableSet[ℱ t₀] Set.univ)).compl using 1
    ext ⟨s, ω⟩; simp only [mem_preimage, Function.uncurry_apply_pair, mem_union, mem_prod,
      mem_Ioi, mem_compl_iff, mem_univ, and_true]; by_cases hs : t₀ < s <;> simp [hs, h0]
  · convert hIoi using 1
    ext ⟨s, ω⟩; simp only [mem_preimage, Function.uncurry_apply_pair, mem_prod, mem_Ioi]
    by_cases hs : t₀ < s <;> simp [hs, h0]

private lemma multiLocalItoIntegral_zero_indist (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      multiLocalItoIntegral hW (fun (_ : Fin d) (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) t ω = 0 := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hW.coord_isFilteredPreBrownianReal i).localItoIntegral_zero_indist (hc i)] with ω hω t
  rw [multiLocalItoIntegral_apply]; exact Finset.sum_eq_zero fun i _ ↦ hω i t

/-! ### Section 1: Projected Market Brownian Motion and Pricing Kernel SDE -/

/-- The 1D projected Brownian motion `B_t := ‖θ‖₂⁻¹ ∑ i, θ_i W_{i,t}` aligned with `θ`. -/
def projectedBrownian (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ℝ := ‖M.marketPriceOfRisk‖⁻¹ * ∑ i : Fin d, M.marketPriceOfRisk i * W i t ω

/-- Definitional unfolding of `projectedBrownian`. -/
theorem projectedBrownian_def (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ) :
    projectedBrownian M W =
      fun t ω ↦ ‖M.marketPriceOfRisk‖⁻¹ * ∑ i : Fin d, M.marketPriceOfRisk i * W i t ω := by rfl

/-- Pointwise evaluation formula for `projectedBrownian`. -/
@[simp, grind =] theorem projectedBrownian_apply (M : BlackScholesMarket d)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : projectedBrownian M W t ω =
      ‖M.marketPriceOfRisk‖⁻¹ * ∑ i : Fin d, M.marketPriceOfRisk i * W i t ω := by rfl

/-- Under `θ ≠ 0`, `projectedBrownian M W` is a 1D filtered pre-Brownian motion relative to `ℱ`. -/
theorem isFilteredPreBrownianReal_projectedBrownian (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0) :
    IsFilteredPreBrownianReal ℱ (projectedBrownian M W) P := by
  have hnorm_ne : ‖M.marketPriceOfRisk‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  have had : Adapted ℱ (projectedBrownian M W) := fun t ↦ measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (hW.2.2.1 i t))
  have h0 : ∀ᵐ ω ∂P, projectedBrownian M W 0 ω = 0 :=
    (ae_all_iff.mpr fun i ↦ (hW.coord_isFilteredPreBrownianReal i).eval_zero_ae_eq_zero).mono
      fun _ hω ↦ by simp [projectedBrownian_apply, hω]
  have hsub_eq (s t : ℝ≥0) : projectedBrownian M W t - projectedBrownian M W s = fun ω ↦
      ‖M.marketPriceOfRisk‖⁻¹ * ∑ i : Fin d, M.marketPriceOfRisk i * (W i t ω - W i s ω) := by
    ext ω; simp only [Pi.sub_apply, projectedBrownian_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  refine had.isFilteredPreBrownianReal h0 (fun s t hst ↦ ?_) (fun s t hst ↦ ?_)
  · rw [hsub_eq s t]
    convert gaussianReal_const_mul (hasLaw_sum_marketPriceOfRisk_mul_sub M hW hst)
      ‖M.marketPriceOfRisk‖⁻¹ using 2
    · simp
    · ext; rw [NNReal.coe_mul, NNReal.coe_mk,
        Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hst))),
        NNReal.coe_sub hst]; field_simp [hnorm_ne]
  · let g : (Fin d → ℝ) → ℝ := fun v ↦
      ‖M.marketPriceOfRisk‖⁻¹ * ∑ i : Fin d, M.marketPriceOfRisk i * v i
    have hg : Measurable g := measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
    refine indep_of_indep_of_le_left (hW.2.2.2 hst).2 ?_
    rw [show projectedBrownian M W t - projectedBrownian M W s =
        g ∘ (fun ω i ↦ W i t ω - W i s ω) by rw [hsub_eq s t]; rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le

/-- Almost-sure sample-path continuity of `projectedBrownian M W`. -/
theorem ae_continuous_projectedBrownian (M : BlackScholesMarket d)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ projectedBrownian M W t ω) :=
  (ae_all_iff.mpr hc).mono fun _ hω ↦ by
    simp_rw [projectedBrownian_apply M]
    exact continuous_const.mul
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (hω i))

/-- Almost-sure sample-path continuity of `pricingKernel M W`. -/
theorem ae_continuous_pricingKernel (M : BlackScholesMarket d)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ pricingKernel M W t ω) :=
  (ae_all_iff.mpr hc).mono fun _ hω ↦ by
    simp_rw [pricingKernel_apply M]
    exact Real.continuous_exp.comp
      ((continuous_const.mul NNReal.continuous_coe).sub
        (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (hω i)))

/-- If every coordinate Brownian motion has continuous paths everywhere, then `pricingKernel M W`
is literally strongly predictable on `ℱ`. -/
theorem isStronglyPredictable_pricingKernel_of_continuous (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i ω, Continuous (fun t ↦ W i t ω)) :
    IsStronglyPredictable ℱ (pricingKernel M W) :=
  StronglyAdapted.isStronglyPredictable_of_continuous
    (fun t ↦ (pricingKernel_measurable M hW t).stronglyMeasurable) fun ω ↦ by
      simp_rw [pricingKernel_apply]
      exact Real.continuous_exp.comp
        ((continuous_const.mul NNReal.continuous_coe).sub
          (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (hc i ω)))

/-- `predictableLeftSample (pricingKernel M W)` is locally Brownian-integrable. -/
theorem locallyBrownianIntegrable_predictableLeftSample_pricingKernel (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) :
    LocallyBrownianIntegrable ℱ P (predictableLeftSample (pricingKernel M W)) :=
  locallyBrownianIntegrable_of_adapted_ae_continuous (pricingKernel_measurable M hW)
    (ae_continuous_pricingKernel M hc)

private lemma itoIntegral_projectedBrownian_indist (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    (isFilteredPreBrownianReal_projectedBrownian M hW hθ).itoIntegral H ≡ᵐ[P]
      indepMultiIto hW (fun i s ω ↦ (M.marketPriceOfRisk i / ‖M.marketPriceOfRisk‖) * H s ω) := by
  have := hW.isProbabilityMeasure
  let hB := isFilteredPreBrownianReal_projectedBrownian M hW hθ
  let u (i : Fin d) : ℝ := M.marketPriceOfRisk i / ‖M.marketPriceOfRisk‖
  have hB_eq (t : ℝ≥0) (ω : Ω) : projectedBrownian M W t ω = ∑ i : Fin d, u i * W i t ω := by
    rw [projectedBrownian_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [u]; rw [div_eq_inv_mul]; ring
  have hHu (i : Fin d) : BrownianIntegrable ℱ P (fun s ω ↦ u i * H s ω) := hH.const_mul (u i)
  refine (hB.isBrownianItoIntegral_itoIntegral (ae_continuous_projectedBrownian M hc) hH).indist
    hB hH (isBrownianItoIntegral_iff.mpr
      ⟨hW.martingale_indepMultiIto hc hHu, hW.isStronglyPredictable_indepMultiIto hc hHu,
        hW.ae_continuous_indepMultiIto hc hHu, hW.memLp_indepMultiIto hc hHu,
        fun t n τ a hτ ha ha₂ ht ↦ ?_⟩)
  have hcoord_lim (i : Fin d) :
      Tendsto (fun m ↦ eLpNorm
        (simpleGains (τ m) (n m) (fun j ω ↦ u i * a m j ω) (W i) t -
          (hW.coord_isFilteredPreBrownianReal i).itoIntegral (fun s ω ↦ u i * H s ω) t) 2 P)
        atTop (𝓝 0) := by
    refine ((hW.coord_isFilteredPreBrownianReal i).isBrownianItoIntegral_itoIntegral (hc i)
      (hHu i)).tendsto_simpleGains t n τ (fun m j ω ↦ u i * a m j ω) hτ
      (fun m j hj ↦ (ha m j hj).const_mul (u i)) (fun m j hj ↦ (ha₂ m j hj).const_mul (u i)) ?_
    simp_rw [show ∀ m : ℕ,
        (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (fun j ω ↦ u i * a m j ω) p.1 p.2 -
            u i * H p.1 p.2) =
          (u i) • (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) from
      fun m ↦ by
        ext ⟨s, ω⟩; simp only [Pi.smul_apply, smul_eq_mul, simpleHolding_def, mul_sub,
          Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
          by_cases hs : s ∈ Ioc (τ m j) (τ m (j + 1)) <;> simp [hs], eLpNorm_const_smul]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht (Or.inr eNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ ↦
      hcoord_lim i) (fun _ ↦ zero_le) fun m ↦ by
      rw [show simpleGains (τ m) (n m) (a m) (projectedBrownian M W) t -
            indepMultiIto hW (fun i s ω ↦ u i * H s ω) t =
          ∑ i : Fin d, (simpleGains (τ m) (n m) (fun j ω ↦ u i * a m j ω) (W i) t -
            (hW.coord_isFilteredPreBrownianReal i).itoIntegral (fun s ω ↦ u i * H s ω) t) from by
        ext ω; simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib,
          indepMultiIto_apply]; congr 1; simp only [simpleGains_def, hB_eq]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact eLpNorm_sum_le one_le_two

/-- Reduction of a 1D localized Itô integral against `projectedBrownian M W` to the corresponding
`d`-dimensional localized Itô integral against `W`. -/
theorem localItoIntegral_projectedBrownian_indist (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H) :
    (isFilteredPreBrownianReal_projectedBrownian M hW hθ).localItoIntegral H ≡ᵐ[P]
      multiLocalItoIntegral hW
        (fun i s ω ↦ (M.marketPriceOfRisk i / ‖M.marketPriceOfRisk‖) * H s ω) := by
  classical
  have := hW.isProbabilityMeasure; let hB := isFilteredPreBrownianReal_projectedBrownian M hW hθ
  let u (i : Fin d) : ℝ := M.marketPriceOfRisk i / ‖M.marketPriceOfRisk‖
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  refine indist_of_ae_eq_before_lifetimes hτ_loc.tendsto_top fun n ↦ ?_
  have h4 := hW.stoppedProcess_multiLocalItoIntegral_indist hc (fun i ↦ hH.const_mul (u i))
    (hτ_loc.isStoppingTime n)
  rw [show (fun i (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then u i * H s ω else 0) =
      fun i (s : ℝ≥0) ω ↦ u i * (if (s : WithTop ℝ≥0) ≤ τ n ω then H s ω else 0) from by
    ext i s ω; split_ifs <;> ring] at h4
  filter_upwards [hB.stoppedProcess_localItoIntegral_eq_itoIntegral_indist
      (ae_continuous_projectedBrownian M hc) hH (hτ_loc.isStoppingTime n) (hτ_bi n),
    itoIntegral_projectedBrownian_indist M hW hc hθ (hτ_bi n),
    hW.multiLocalItoIntegral_eq_indepMultiIto_indist hc fun i ↦ (hτ_bi n).const_mul (u i), h4]
    with ω he1 he2 he3 he4 t ht
  have hs1 := he1 t; have hs4 := he4 t; rw [stoppedProcess_eq_of_le ht] at hs1 hs4
  exact hs1.trans ((he2 t).trans ((he3 t).symm.trans hs4.symm))

/-- **1D Pricing kernel SDE** (raw-filtration form using `predictableLeftSample`): under `θ ≠ 0`,
`ξ_t = 1 + ∫₀^t (-‖θ‖ ξ_s⁻) dB_s + ∫₀^t (-r ξ_s) ds` simultaneously for all `t ≤ T`. -/
theorem pricingKernel_sde_1d_indist (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, pricingKernel M W t ω = 1 +
      (isFilteredPreBrownianReal_projectedBrownian M hW hθ).localItoIntegral
        (fun s ω' ↦ -‖M.marketPriceOfRisk‖ * predictableLeftSample (pricingKernel M W) s ω') t ω +
      ∫ s in Iic t, (-M.rate * pricingKernel M W s ω) ∂nnvolume := by
  have := hW.isProbabilityMeasure; let hB := isFilteredPreBrownianReal_projectedBrownian M hW hθ
  have hcB := ae_continuous_projectedBrownian M hc
  have hnorm_ne : ‖M.marketPriceOfRisk‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  set α : ℝ := -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2); set β : ℝ := -‖M.marketPriceOfRisk‖
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (α * p.1 + β * p.2)
  have hF : ContDiff ℝ 2 F := Real.contDiff_exp.comp
    ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))
  have hF_eval (t : ℝ≥0) (ω : Ω) :
      F ((t : ℝ), projectedBrownian M W t ω) = pricingKernel M W t ω := by
    simp only [F, α, β, projectedBrownian_apply, pricingKernel_apply]; congr 1
    field_simp [hnorm_ne]; ring
  have hFt (u x : ℝ) : deriv (fun s ↦ F (s, x)) u = α * F (u, x) :=
    (hasDerivAt_exp_linear α (β * x) u).deriv
  have hFx (u x : ℝ) : deriv (fun y ↦ F (u, y)) x = β * F (u, x) := by
    rw [show (fun y ↦ F (u, y)) = fun y ↦ Real.exp (β * y + α * u) by ext y; simp [F, add_comm],
      (hasDerivAt_exp_linear β (α * u) x).deriv]; simp [F, add_comm]
  have hFxx (u x : ℝ) : deriv (fun y ↦ deriv (fun y' ↦ F (u, y')) y) x = β ^ 2 * F (u, x) := by
    rw [show (fun y ↦ deriv (fun y' ↦ F (u, y')) y) = fun y ↦ β * Real.exp (β * y + α * u) by
        ext y; rw [hFx]; simp [F, add_comm],
      ((hasDerivAt_exp_linear β (α * u) x).const_mul β).deriv]; simp only [F, add_comm]; ring
  have h1_loc : LocallyBrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have hito := ito_formula_spacetime_contDiff (T := T) hB hcB hF hB.adapted hcB h1_loc
    (.of_forall fun _ ↦ integrableOn_zero) (by
      filter_upwards [hB.localItoIntegral_one_indist hcB, hB.eval_zero_ae_eq_zero] with ω hI h0 t _
      change projectedBrownian M W t ω = _ + hB.localItoIntegral 1 t ω + _
      rw [show projectedBrownian M W 0 ω = 0 from h0, hI t, integral_zero, zero_add, add_zero])
  have hG_pred : IsStronglyPredictable ℱ (fun (s : ℝ≥0) ω' ↦
      deriv (fun x ↦ F ((s : ℝ), x)) (predictableLeftSample (projectedBrownian M W) s ω')) := by
    rw [show (fun (s : ℝ≥0) ω' ↦ deriv (fun x ↦ F ((s : ℝ), x))
          (predictableLeftSample (projectedBrownian M W) s ω')) =
        fun (s : ℝ≥0) ω' ↦ β * F ((s : ℝ),
          predictableLeftSample (projectedBrownian M W) s ω') from by ext s ω'; exact hFx (s : ℝ) _]
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hF.continuous.stronglyMeasurable.comp_measurable
      ((isStronglyPredictable_coe_time ℱ).measurable.prodMk
        (isStronglyPredictable_predictableLeftSample fun t ↦
          (hB.adapted t).stronglyMeasurable).measurable)).const_mul β
  have hcongr := hB.localItoIntegral_congr_indist hcB
    (h1_loc.mul_continuous_predictable hG_pred (hcB.mono fun ω hcBω ↦ by
      rw [show (fun (s : ℝ≥0) ↦ deriv (fun x ↦ F ((s : ℝ), x))
            (predictableLeftSample (projectedBrownian M W) s ω)) =
          fun (s : ℝ≥0) ↦ β * pricingKernel M W s ω from by
        ext s; rw [hFx, predictableLeftSample_eq_of_continuous hcBω s, hF_eval]]
      exact continuous_const.mul
        ((hF.continuous.comp (NNReal.continuous_coe.prodMk hcBω)).congr fun s ↦ hF_eval s ω)))
    ((locallyBrownianIntegrable_predictableLeftSample_pricingKernel M hW
      hc).isStronglyPredictable.const_mul β) fun _ ↦ by
      filter_upwards [hcB, ae_continuous_pricingKernel M hc] with ω hcBω hcξω
      exact .of_forall fun s ↦ by
        rw [mul_one, hFx, predictableLeftSample_eq_of_continuous hcBω s, hF_eval,
          predictableLeftSample_eq_of_continuous hcξω s]
  filter_upwards [hito, hcongr, hB.eval_zero_ae_eq_zero] with ω hitoω hcongrω hB0 t ht
  have h1 := hitoω t ht
  rw [hF_eval, show projectedBrownian M W 0 ω = 0 from hB0, show F (0, 0) = 1 by simp [F],
    hcongrω t, setIntegral_congr_fun measurableSet_Iic
      (g := fun s ↦ -M.rate * pricingKernel M W s ω)
      fun s _ ↦ by rw [hFt, hFxx, hF_eval]; simp only [α, β]; ring] at h1; linarith

/-- **Multi-dimensional pricing kernel SDE** (raw-filtration form using `predictableLeftSample`,
valid for every `M : BlackScholesMarket d`, including `θ = 0`). -/
theorem pricingKernel_sde_indist (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ t ≤ T, pricingKernel M W t ω = 1 +
      multiLocalItoIntegral hW
        (fun i s ω' ↦ -M.marketPriceOfRisk i * predictableLeftSample (pricingKernel M W) s ω') t ω +
      ∫ s in Iic t, (-M.rate * pricingKernel M W s ω) ∂nnvolume := by
  by_cases hθ : M.marketPriceOfRisk = 0
  · have hξ_eq (t : ℝ≥0) (ω : Ω) : pricingKernel M W t ω = Real.exp (-M.rate * (t : ℝ)) := by
      simp [pricingKernel_apply, hθ]
    rw [show (fun i s ω' ↦ -M.marketPriceOfRisk i *
          predictableLeftSample (pricingKernel M W) s ω') =
        fun _ _ _ ↦ (0 : ℝ) from by ext i s ω'; simp [hθ]]
    filter_upwards [multiLocalItoIntegral_zero_indist hW hc] with ω hω t _
    rw [hω t, add_zero, hξ_eq t ω, nnvolume_restrict_Iic_eq_Ioc]
    have h1 := integral_Ioc_exp_rate (r := -M.rate) (c := 1) (a := 0) (b := t) (t₀ := 0) zero_le
    simp only [NNReal.coe_zero, sub_zero, one_mul, mul_zero, Real.exp_zero] at h1
    simp_rw [hξ_eq]; rw [h1]; ring
  · have hproj := localItoIntegral_projectedBrownian_indist M hW hc hθ
      ((locallyBrownianIntegrable_predictableLeftSample_pricingKernel M hW hc).const_mul
        (-‖M.marketPriceOfRisk‖))
    have hnorm_ne : ‖M.marketPriceOfRisk‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
    rw [show (fun i s ω' ↦ (M.marketPriceOfRisk i / ‖M.marketPriceOfRisk‖) *
          (-‖M.marketPriceOfRisk‖ * predictableLeftSample (pricingKernel M W) s ω')) =
        fun i s ω' ↦ -M.marketPriceOfRisk i * predictableLeftSample (pricingKernel M W) s ω' from by
      ext i s ω'; field_simp [hnorm_ne]] at hproj
    filter_upwards [pricingKernel_sde_1d_indist M hW hc hθ T, hproj] with ω hsde hp t ht
    rw [← hp t]; exact hsde t ht

/-- Strongly predictable specialization of `pricingKernel_sde_indist`. -/
theorem pricingKernel_sde_predictable_indist (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hξ_pred : IsStronglyPredictable ℱ (pricingKernel M W)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, pricingKernel M W t ω = 1 +
      multiLocalItoIntegral hW (fun i s ω' ↦ -M.marketPriceOfRisk i * pricingKernel M W s ω') t ω +
      ∫ s in Iic t, (-M.rate * pricingKernel M W s ω) ∂nnvolume := by
  have hcongr (i : Fin d) := (hW.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist
    (hc i) ((locallyBrownianIntegrable_predictableLeftSample_pricingKernel M hW hc).const_mul
      (-M.marketPriceOfRisk i)) (hξ_pred.const_mul (-M.marketPriceOfRisk i))
    fun _ ↦ (ae_continuous_pricingKernel M hc).mono fun _ hcξω ↦ .of_forall fun s ↦ by
      rw [predictableLeftSample_eq_of_continuous hcξω s]
  filter_upwards [pricingKernel_sde_indist M hW hc T, ae_all_iff.mpr hcongr] with ω hsde hcg t ht
  rw [hsde t ht]; congr 2; simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hcg i t

/-- Strongly predictable specialization of `pricingKernel_sde_1d_indist`. -/
theorem pricingKernel_sde_1d_predictable_indist (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) (hξ_pred : IsStronglyPredictable ℱ (pricingKernel M W))
    (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ t ≤ T, pricingKernel M W t ω = 1 +
      (isFilteredPreBrownianReal_projectedBrownian M hW hθ).localItoIntegral
        (fun s ω' ↦ -‖M.marketPriceOfRisk‖ * pricingKernel M W s ω') t ω +
      ∫ s in Iic t, (-M.rate * pricingKernel M W s ω) ∂nnvolume := by
  have hcongr := (isFilteredPreBrownianReal_projectedBrownian M hW hθ).localItoIntegral_congr_indist
    (ae_continuous_projectedBrownian M hc)
    ((locallyBrownianIntegrable_predictableLeftSample_pricingKernel M hW hc).const_mul
      (-‖M.marketPriceOfRisk‖)) (hξ_pred.const_mul (-‖M.marketPriceOfRisk‖)) fun _ ↦
      (ae_continuous_pricingKernel M hc).mono fun _ hcξω ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous hcξω s]
  filter_upwards [pricingKernel_sde_1d_indist M hW hc hθ T, hcongr] with ω hsde hcg t ht
  rw [← hcg t]; exact hsde t ht

/-- The discounted pricing kernel `t ↦ e^{r t} ξ_t` is an `(ℱ, P)`-martingale. -/
theorem martingale_exp_mul_pricingKernel (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) :
    Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (M.rate * (t : ℝ)) * pricingKernel M W t ω) ℱ P := by
  have := hW.isProbabilityMeasure
  by_cases hθ : M.marketPriceOfRisk = 0
  · rw [show (fun (t : ℝ≥0) ω ↦ Real.exp (M.rate * (t : ℝ)) * pricingKernel M W t ω) =
        fun _ _ ↦ (1 : ℝ) from by ext t ω; simp [pricingKernel_apply, hθ, ← Real.exp_add]]
    exact martingale_const ℱ P 1
  · have hnorm_ne : ‖M.marketPriceOfRisk‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
    have hmart := (isFilteredPreBrownianReal_projectedBrownian M hW
      hθ).martingale_exponentialMartingale (-‖M.marketPriceOfRisk‖)
    rwa [show exponentialMartingale (-‖M.marketPriceOfRisk‖) (projectedBrownian M W) =
        fun (t : ℝ≥0) ω ↦ Real.exp (M.rate * (t : ℝ)) * pricingKernel M W t ω from by
      ext t ω; simp only [exponentialMartingale_def, projectedBrownian_apply, pricingKernel_apply,
        ← Real.exp_add]; congr 1; field_simp [hnorm_ne]; ring] at hmart

/-! ### Section 2: Admissible Portfolios and Wealth SDE -/

/-- Wealth drift `r (x - ∑ i, π_i) + ∑ i, μ_i π_i` in Eq. (2.1). -/
def wealthDrift (M : BlackScholesMarket d) (x : ℝ) (π : EuclideanSpace ℝ (Fin d)) : ℝ :=
  M.rate * (x - ∑ i : Fin d, π i) + ∑ i : Fin d, M.drift i * π i

/-- Definitional unfolding of `wealthDrift`. -/
theorem wealthDrift_def (M : BlackScholesMarket d) (x : ℝ) (π : EuclideanSpace ℝ (Fin d)) :
    wealthDrift M x π = M.rate * (x - ∑ i : Fin d, π i) + ∑ i : Fin d, M.drift i * π i := by rfl

/-- Risk-premium decomposition `wealthDrift M x π = r x + ∑ j, θ_j (σᵀ π)_j`. -/
theorem wealthDrift_eq_rate_add_marketPriceOfRisk (M : BlackScholesMarket d) (x : ℝ)
    (π : EuclideanSpace ℝ (Fin d)) : wealthDrift M x π =
      M.rate * x + ∑ j : Fin d, M.marketPriceOfRisk j * M.vol.transpose.mulVec π.ofLp j := by
  have hθ (i : Fin d) : M.drift i - M.rate = ∑ j : Fin d, M.vol i j * M.marketPriceOfRisk j := by
    simpa [Matrix.mulVec, dotProduct, onesVec_apply] using
      (congrFun M.vol_mulVec_marketPriceOfRisk i).symm
  rw [wealthDrift_def]
  have hsub : ∑ i : Fin d, (M.drift i - M.rate) * π i =
      (∑ i : Fin d, M.drift i * π i) - M.rate * ∑ i : Fin d, π i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : ∑ i : Fin d, (M.drift i - M.rate) * π i =
      ∑ j : Fin d, M.marketPriceOfRisk j * M.vol.transpose.mulVec π.ofLp j := by
    calc ∑ i : Fin d, (M.drift i - M.rate) * π i
        = ∑ i : Fin d, ∑ j : Fin d, M.vol i j * M.marketPriceOfRisk j * π i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hθ i, Finset.sum_mul]
      _ = ∑ j : Fin d, ∑ i : Fin d, M.marketPriceOfRisk j * (M.vol i j * π i) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]; rfl
  linarith

/-- Zero portfolio gives pure risk-free interest drift `r x`. -/
@[simp] theorem wealthDrift_zero (M : BlackScholesMarket d) (x : ℝ) :
    wealthDrift M x 0 = M.rate * x := by simp [wealthDrift_def M]

/-- Additivity of `wealthDrift` in `(x, π)`. -/
theorem wealthDrift_add (M : BlackScholesMarket d) (x₁ x₂ : ℝ) (π₁ π₂ : EuclideanSpace ℝ (Fin d)) :
    wealthDrift M (x₁ + x₂) (π₁ + π₂) = wealthDrift M x₁ π₁ + wealthDrift M x₂ π₂ := by
  simp only [wealthDrift_def M, PiLp.add_apply, mul_add, Finset.sum_add_distrib]; ring

/-- Scalar homogeneity of `wealthDrift` in `(x, π)`. -/
theorem wealthDrift_smul (M : BlackScholesMarket d) (c x : ℝ) (π : EuclideanSpace ℝ (Fin d)) :
    wealthDrift M (c * x) (c • π) = c * wealthDrift M x π := by
  simp only [wealthDrift_def, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [show ∑ i : Fin d, M.drift i * (c * π i) = c * ∑ i : Fin d, M.drift i * π i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Wealth diffusion coordinate `(σᵀ π_s)_j` driven by the `j`-th Brownian motion `W_j`. -/
def wealthDiffusion (M : BlackScholesMarket d) (π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (j : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ := M.vol.transpose.mulVec (π s ω).ofLp j

/-- Definitional unfolding of `wealthDiffusion`. -/
theorem wealthDiffusion_def (M : BlackScholesMarket d) (π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    wealthDiffusion M π = fun j s ω ↦ M.vol.transpose.mulVec (π s ω).ofLp j := by rfl

/-- Pointwise evaluation formula for `wealthDiffusion`. -/
@[simp, grind =] theorem wealthDiffusion_apply (M : BlackScholesMarket d)
    (π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ≥0) (ω : Ω) :
    wealthDiffusion M π j s ω = M.vol.transpose.mulVec (π s ω).ofLp j := by rfl

/-- Zero portfolio has vanishing wealth diffusion. -/
theorem wealthDiffusion_zero (M : BlackScholesMarket d) (j : Fin d) (s : ℝ≥0) (ω : Ω) :
    wealthDiffusion M (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) j s ω = 0 := by
  rw [wealthDiffusion_apply M]; simp

/-- Additivity of `wealthDiffusion` in the portfolio. -/
theorem wealthDiffusion_add (M : BlackScholesMarket d)
    (π₁ π₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ≥0) (ω : Ω) :
    wealthDiffusion M (fun u ω' ↦ π₁ u ω' + π₂ u ω') j s ω =
      wealthDiffusion M π₁ j s ω + wealthDiffusion M π₂ j s ω := by
  rw [wealthDiffusion_apply M, wealthDiffusion_apply M, wealthDiffusion_apply M]
  simp [Matrix.mulVec_add]

/-- Scalar homogeneity of `wealthDiffusion` in the portfolio. -/
theorem wealthDiffusion_smul (M : BlackScholesMarket d) (c : ℝ)
    (π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ≥0) (ω : Ω) :
    wealthDiffusion M (fun u ω' ↦ c • π u ω') j s ω = c * wealthDiffusion M π j s ω := by
  rw [wealthDiffusion_apply M, wealthDiffusion_apply M]
  simp [Matrix.mulVec_smul]

/-- An admissible portfolio process `π` has locally square-integrable risky-asset allocations in
each coordinate `i : Fin d`. Under `TauCeti`'s raw-filtration stochastic integral
(`multiLocalItoIntegral`), `LocallyBrownianIntegrable ℱ P` uses strong predictability (without
requiring completeness/right-continuity usual conditions on `ℱ`), which implies strong
progressiveness and progressiveness (`IsAdmissiblePortfolio.isStronglyProgressive`). -/
def IsAdmissiblePortfolio (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d, LocallyBrownianIntegrable ℱ P (fun s ω ↦ π s ω i)

/-- Definitional unfolding of `IsAdmissiblePortfolio`. -/
theorem isAdmissiblePortfolio_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : IsAdmissiblePortfolio ℱ P π ↔
      ∀ i : Fin d, LocallyBrownianIntegrable ℱ P (fun s ω ↦ π s ω i) := Iff.rfl

namespace IsAdmissiblePortfolio

/-- Every coordinate of an admissible portfolio is strongly `ℱ`-predictable. -/
theorem isStronglyPredictable {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hπ : IsAdmissiblePortfolio ℱ P π) (i : Fin d) :
    IsStronglyPredictable ℱ (fun s ω ↦ π s ω i) :=
  (hπ i).isStronglyPredictable

/-- Every coordinate of an admissible portfolio is strongly `ℱ`-progressive. -/
theorem isStronglyProgressive {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hπ : IsAdmissiblePortfolio ℱ P π) (i : Fin d) :
    IsStronglyProgressive ℱ (fun s ω ↦ π s ω i) :=
  (hπ i).isStronglyPredictable.isStronglyProgressive

/-- Every coordinate of an admissible portfolio is `ℱ`-progressive. -/
theorem isProgressive {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hπ : IsAdmissiblePortfolio ℱ P π) (i : Fin d) :
    IsProgressive ℱ (fun s ω ↦ π s ω i) :=
  (hπ.isStronglyProgressive i).isProgressive

/-- Every diffusion coordinate `wealthDiffusion M π j` of an admissible portfolio is locally
Brownian-integrable. -/
theorem locallyBrownianIntegrable_wealthDiffusion {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (M : BlackScholesMarket d) (hπ : IsAdmissiblePortfolio ℱ P π) (j : Fin d) :
    LocallyBrownianIntegrable ℱ P (wealthDiffusion M π j) := by
  rw [show wealthDiffusion M π j = fun s ω ↦ ∑ i : Fin d, M.vol i j * π s ω i from by
    ext s ω; simp [wealthDiffusion_apply, Matrix.mulVec, dotProduct]]
  exact locallyBrownianIntegrable_finsetSum Finset.univ fun i _ ↦ (hπ i).const_mul (M.vol i j)

/-- Sum of two admissible portfolios is admissible. -/
theorem add {π₁ π₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsAdmissiblePortfolio ℱ P π₁) (h₂ : IsAdmissiblePortfolio ℱ P π₂) :
    IsAdmissiblePortfolio ℱ P (fun s ω ↦ π₁ s ω + π₂ s ω) := fun i ↦ (h₁ i).add (h₂ i)

/-- Scalar multiple of an admissible portfolio is admissible. -/
theorem smul {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hπ : IsAdmissiblePortfolio ℱ P π) (c : ℝ) :
    IsAdmissiblePortfolio ℱ P (fun s ω ↦ c • π s ω) := fun i ↦ (hπ i).const_mul c

/-- A deterministic constant portfolio `π₀` is admissible. -/
theorem const (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (π₀ : EuclideanSpace ℝ (Fin d)) :
    IsAdmissiblePortfolio ℱ P (fun _ _ ↦ π₀) := fun i ↦
  (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ π₀ i)).mpr
    stronglyMeasurable_const

/-- The zero portfolio (100% in the risk-free bond) is admissible. -/
theorem zero (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    IsAdmissiblePortfolio ℱ P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) := const ℱ P 0

end IsAdmissiblePortfolio

/-- A continuous adapted wealth process `X` starting at `x` at time `t₀` and driven on `[t₀, T]` by
an admissible portfolio `π` via Eq. (2.1). -/
structure IsWealthProcess (M : BlackScholesMarket d)
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ)
    (π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The driving portfolio `π` is admissible. -/
  admissible_portfolio : IsAdmissiblePortfolio ℱ P π
  /-- The wealth process `X` is `ℱ`-adapted. -/
  adapted : Adapted ℱ X
  /-- Sample paths of `X` are `P`-almost surely continuous. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω)
  /-- Integral form of Eq. (2.1) on `[t₀, T]`. -/
  sde : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t₀ T, X s ω = x +
    (multiLocalItoIntegral hW (wealthDiffusion M π) s ω -
      multiLocalItoIntegral hW (wealthDiffusion M π) t₀ ω) +
    ∫ u in Set.Ioc t₀ s, wealthDrift M (X u ω) (π u ω) ∂nnvolume

private lemma ae_integrableOn_wealthDrift (M : BlackScholesMarket d)
    {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → ℝ}
    (hπ : IsAdmissiblePortfolio ℱ P π) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ wealthDrift M (X u ω) (π u ω)) (Iic T) nnvolume := by
  have hdiff_int (j : Fin d) :
      ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ wealthDiffusion M π j u ω) (Iic T) nnvolume :=
    ((hπ.locallyBrownianIntegrable_wealthDiffusion M j).ae_integrableOn).mono fun _ hω ↦ by
      rw [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]; exact hω T
  filter_upwards [hX_cont, ae_all_iff.mpr hdiff_int] with ω hcX hdω
  rw [show (fun u ↦ wealthDrift M (X u ω) (π u ω)) = fun u ↦ M.rate * X u ω +
      ∑ j : Fin d, M.marketPriceOfRisk j * wealthDiffusion M π j u ω from by
    ext u; exact wealthDrift_eq_rate_add_marketPriceOfRisk M (X u ω) (π u ω)]
  have h1 : IntegrableOn (fun u ↦ M.rate * X u ω) (Iic T) nnvolume := by
    rw [← Set.Icc_bot]
    exact (continuous_const.mul hcX).continuousOn.integrableOn_compact isCompact_Icc
  exact h1.add
    (integrable_finsetSum Finset.univ fun j _ ↦ (hdω j).const_mul (M.marketPriceOfRisk j))

namespace IsWealthProcess

/-- Evaluating a wealth process at its starting time `t₀ ≤ T` yields `x` almost surely. -/
theorem eval_start_ae_eq {M : BlackScholesMarket d} {hW : IsFilteredIndepPreBrownian ℱ W P}
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {x : ℝ} {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsWealthProcess M hW t₀ T x π X) : X t₀ =ᵐ[P] fun _ ↦ x :=
  hX.sde.mono fun _ hω ↦ by
    simpa only [sub_self, add_zero, Ioc_self, setIntegral_empty] using hω t₀ ⟨le_rfl, ht₀T⟩

/-- Linearity of the Black–Scholes wealth SDE: any real linear combination `a X₁ + b X₂` is a
wealth process starting at `a x₁ + b x₂` driven by `a • π₁ + b • π₂`. -/
theorem convexComb {M : BlackScholesMarket d} {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    {t₀ T : ℝ≥0} {x₁ x₂ : ℝ} {π₁ π₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {X₁ X₂ : ℝ≥0 → Ω → ℝ} (h₁ : IsWealthProcess M hW t₀ T x₁ π₁ X₁)
    (h₂ : IsWealthProcess M hW t₀ T x₂ π₂ X₂) (a b : ℝ) :
    IsWealthProcess M hW t₀ T (a * x₁ + b * x₂)
      (fun s ω ↦ a • π₁ s ω + b • π₂ s ω) (fun s ω ↦ a * X₁ s ω + b * X₂ s ω) where
  admissible_portfolio := (h₁.admissible_portfolio.smul a).add (h₂.admissible_portfolio.smul b)
  adapted s := (measurable_const.mul (h₁.adapted s)).add (measurable_const.mul (h₂.adapted s))
  ae_continuous := by
    filter_upwards [h₁.ae_continuous, h₂.ae_continuous] with _ hc₁ hc₂
    exact (continuous_const.mul hc₁).add (continuous_const.mul hc₂)
  sde := by
    have hσ₁ := h₁.admissible_portfolio.locallyBrownianIntegrable_wealthDiffusion M
    have hσ₂ := h₂.admissible_portfolio.locallyBrownianIntegrable_wealthDiffusion M
    filter_upwards [h₁.sde, h₂.sde,
      multiLocalItoIntegral_add_indist hW hc (fun j ↦ (hσ₁ j).const_mul a)
        (fun j ↦ (hσ₂ j).const_mul b),
      hW.multiLocalItoIntegral_const_mul_indist hc a hσ₁,
      hW.multiLocalItoIntegral_const_mul_indist hc b hσ₂,
      ae_integrableOn_wealthDrift M h₁.admissible_portfolio h₁.ae_continuous T,
      ae_integrableOn_wealthDrift M h₂.admissible_portfolio h₂.ae_continuous T]
      with ω hsde₁ hsde₂ haddω hcm₁ω hcm₂ω hint₁ hint₂ s hs
    have hsub : Ioc t₀ s ⊆ Iic T := fun u hu ↦ hu.2.trans hs.2
    rw [show wealthDiffusion M (fun s ω ↦ a • π₁ s ω + b • π₂ s ω) =
          fun j s ω ↦ a * wealthDiffusion M π₁ j s ω + b * wealthDiffusion M π₂ j s ω from by
        ext j s ω; rw [wealthDiffusion_add, wealthDiffusion_smul, wealthDiffusion_smul],
      haddω s, haddω t₀, hcm₁ω s, hcm₁ω t₀, hcm₂ω s, hcm₂ω t₀,
      show ∫ u in Ioc t₀ s,
          wealthDrift M (a * X₁ u ω + b * X₂ u ω) (a • π₁ u ω + b • π₂ u ω) ∂nnvolume =
          a * (∫ u in Ioc t₀ s, wealthDrift M (X₁ u ω) (π₁ u ω) ∂nnvolume) +
          b * (∫ u in Ioc t₀ s, wealthDrift M (X₂ u ω) (π₂ u ω) ∂nnvolume) from by
        rw [show (fun u ↦ wealthDrift M (a * X₁ u ω + b * X₂ u ω) (a • π₁ u ω + b • π₂ u ω)) =
            fun u ↦ a * wealthDrift M (X₁ u ω) (π₁ u ω) + b * wealthDrift M (X₂ u ω) (π₂ u ω) from
          by ext u; rw [wealthDrift_add, wealthDrift_smul, wealthDrift_smul],
          integral_add ((hint₁.mono_set hsub).const_mul a) ((hint₂.mono_set hsub).const_mul b),
          integral_const_mul, integral_const_mul],
      hsde₁ s hs, hsde₂ s hs]; ring

/-- The pure-bond trajectory `s ↦ x e^{r (s - t₀)}` solves the wealth SDE with portfolio `π = 0`. -/
theorem pureBond (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) (t₀ T : ℝ≥0) (x : ℝ) :
    IsWealthProcess M hW t₀ T x 0 (fun s _ ↦ x * Real.exp (M.rate * ((s : ℝ) - (t₀ : ℝ)))) where
  admissible_portfolio := IsAdmissiblePortfolio.zero ℱ P
  adapted _ := measurable_const
  ae_continuous := .of_forall fun _ ↦ continuous_const.mul (continuous_exp_shift M.rate (t₀ : ℝ))
  sde := by
    filter_upwards [multiLocalItoIntegral_zero_indist hW hc] with ω hω s hs
    rw [show wealthDiffusion M (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) = fun _ _ _ ↦ (0 : ℝ) from
      by ext j s ω; exact wealthDiffusion_zero M j s ω, hω s, hω t₀, sub_self, add_zero]
    simp_rw [Pi.zero_apply, wealthDrift_zero]
    have h1 := integral_Ioc_exp_rate (r := M.rate) (c := x) (a := t₀) (b := s) (t₀ := t₀) hs.1
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h1; rw [h1]; ring

end IsWealthProcess

/-- Closed-form variation-of-constants solution of the Black–Scholes wealth SDE for a constant
portfolio `π₀` starting at `(t₀, x)`. Uses `predictableLeftSample` inside the time integral so
adaptedness holds on every raw filtration `ℱ`. -/
def constPortfolioWealth (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t₀ : ℝ≥0) (x : ℝ) (π₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) (ω : Ω) : ℝ :=
  let c : ℝ := ∑ j : Fin d, M.marketPriceOfRisk j * M.vol.transpose.mulVec π₀.ofLp j
  let v : Fin d → ℝ := fun j ↦ M.vol.transpose.mulVec π₀.ofLp j
  let Bpred : ℝ≥0 → Ω → ℝ := fun u ω' ↦
    ∑ j : Fin d, v j * (predictableLeftSample (W j) u ω' - W j t₀ ω')
  let H : ℝ≥0 → Ω → ℝ := fun u ω' ↦
    if t₀ < u then Real.exp (-M.rate * ((u : ℝ) - (t₀ : ℝ))) * (c + M.rate * Bpred u ω') else 0
  Real.exp (M.rate * ((s : ℝ) - (t₀ : ℝ))) * (x + ∫ u in Ioc 0 s, H u ω ∂nnvolume) +
    if t₀ < s then ∑ j : Fin d, v j * (W j s ω - W j t₀ ω) else 0

private lemma variation_of_constants_ode {r c x : ℝ} {t₀ s : ℝ≥0} (hs : t₀ ≤ s)
    {B : ℝ → ℝ} (hB : Continuous B) :
    let g : ℝ → ℝ := fun u ↦ Real.exp (-r * (u - (t₀ : ℝ))) * (c + r * B u)
    let Y : ℝ → ℝ := fun u ↦ Real.exp (r * (u - (t₀ : ℝ))) * (x + ∫ z in (t₀ : ℝ)..u, g z)
    ∫ u in Ioc t₀ s, (r * Y (u : ℝ) + (c + r * B (u : ℝ))) ∂nnvolume = Y (s : ℝ) - x := by
  intro g Y
  have hexp_c (a : ℝ) : Continuous (fun u : ℝ ↦ Real.exp (a * (u - (t₀ : ℝ)))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hg : Continuous g := (hexp_c (-r)).mul (continuous_const.add (continuous_const.mul hB))
  have hY_cont : Continuous Y := (hexp_c r).mul (continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) (t₀ : ℝ)))
  have hY_deriv (u : ℝ) : HasDerivAt Y (r * Y u + (c + r * B u)) u := by
    have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp (r * (z - (t₀ : ℝ))))
        (r * Real.exp (r * (u - (t₀ : ℝ)))) u := by
      convert hasDerivAt_exp_linear r (-(r * (t₀ : ℝ))) u using 1
      · ext z; congr 1; ring
      · congr 2; ring
    refine (h1.mul ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter volume (𝓝 u)) hg.continuousAt).const_add x)).congr_deriv ?_
    have hexp : Real.exp (r * (u - (t₀ : ℝ))) * Real.exp (-r * (u - (t₀ : ℝ))) = 1 := by
      rw [← Real.exp_add]; simp
    dsimp only [Y, g]; linear_combination (c + r * B u) * hexp
  have hrhs : Continuous (fun u : ℝ ↦ r * Y u + (c + r * B u)) :=
    (continuous_const.mul hY_cont).add (continuous_const.add (continuous_const.mul hB))
  rw [integral_Ioc_nnvolume_eq_intervalIntegral hs hrhs.continuousOn]
  simpa only [Y, sub_self, mul_zero, Real.exp_zero, intervalIntegral.integral_same, add_zero,
    one_mul] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hY_deriv u)
      (hrhs.intervalIntegrable (t₀ : ℝ) (s : ℝ))

/-- `constPortfolioWealth` solves the Black–Scholes wealth SDE for any constant portfolio `π₀`. -/
theorem IsWealthProcess.constPortfolio (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (t₀ T : ℝ≥0) (x : ℝ) (π₀ : EuclideanSpace ℝ (Fin d)) :
    IsWealthProcess M hW t₀ T x (fun _ _ ↦ π₀) (constPortfolioWealth M W t₀ x π₀) := by
  let c : ℝ := ∑ j : Fin d, M.marketPriceOfRisk j * M.vol.transpose.mulVec π₀.ofLp j
  let v : Fin d → ℝ := fun j ↦ M.vol.transpose.mulVec π₀.ofLp j
  let Bpred (u : ℝ≥0) (ω : Ω) : ℝ := ∑ j, v j * (predictableLeftSample (W j) u ω - W j t₀ ω)
  let H (u : ℝ≥0) (ω : Ω) : ℝ :=
    if t₀ < u then Real.exp (-M.rate * ((u : ℝ) - (t₀ : ℝ))) * (c + M.rate * Bpred u ω) else 0
  have hH_pred : IsStronglyPredictable ℱ H := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have h_Bcut : IsStronglyPredictable ℱ (fun u ω ↦ if t₀ < u then Bpred u ω else 0) := by
      rw [show (fun u ω ↦ if t₀ < u then Bpred u ω else 0) = fun u ω ↦ ∑ j : Fin d, v j *
          ((predictableLeftSample (W j) u ω * if t₀ < u then (1 : ℝ) else 0) -
            (if t₀ < u then W j t₀ ω else 0)) from by
        ext u ω; by_cases hu : t₀ < u <;> simp [Bpred, hu]]
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (StronglyMeasurable.sub
          (StronglyMeasurable.mul
            (isStronglyPredictable_predictableLeftSample fun t ↦ (hW.2.2.1 j t).stronglyMeasurable)
            (isStronglyPredictable_ite_gt_const stronglyMeasurable_const))
          (isStronglyPredictable_ite_gt_const (hW.2.2.1 j t₀).stronglyMeasurable)).const_mul (v j)
    rw [show H = fun (u : ℝ≥0) ω ↦ Real.exp (-M.rate * ((u : ℝ) - (t₀ : ℝ))) *
        ((if t₀ < u then c else 0) + M.rate * (if t₀ < u then Bpred u ω else 0)) from by
      ext u ω; by_cases hu : t₀ < u <;> simp [H, hu]]
    exact StronglyMeasurable.mul (isStronglyPredictable_exp_mul ℱ (-M.rate) (t₀ : ℝ))
      ((isStronglyPredictable_ite_gt_const stronglyMeasurable_const).add (h_Bcut.const_mul M.rate))
  let Bfn (ω : Ω) (u : ℝ) : ℝ := ∑ j : Fin d, v j * (W j u.toNNReal ω - W j t₀ ω)
  let gfn (ω : Ω) (u : ℝ) : ℝ := Real.exp (-M.rate * (u - (t₀ : ℝ))) * (c + M.rate * Bfn ω u)
  have hB_c {ω : Ω} (hcω : ∀ i, Continuous (fun t ↦ W i t ω)) : Continuous (Bfn ω) :=
    continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (((hcω j).comp continuous_real_toNNReal).sub continuous_const)
  have hg_c {ω : Ω} (hcω : ∀ i, Continuous (fun t ↦ W i t ω)) : Continuous (gfn ω) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      (continuous_const.add (continuous_const.mul (hB_c hcω)))
  have hH_ind {ω : Ω} (hcω : ∀ i, Continuous (fun t ↦ W i t ω)) :
      (fun u ↦ H u ω) = (Ioi t₀).indicator (fun u : ℝ≥0 ↦ gfn ω (u : ℝ)) := by
    ext u; by_cases hu : t₀ < u
    · simp only [H, Bpred, gfn, Bfn, hu, ↓reduceIte, mem_Ioi, indicator_of_mem, Real.toNNReal_coe]
      congr 3; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [predictableLeftSample_eq_of_continuous (hcω j) u]
    · simp [H, hu]
  refine ⟨IsAdmissiblePortfolio.const ℱ P π₀, fun s ↦ ?_, ?_, ?_⟩
  · refine (measurable_const.mul (measurable_const.add
      ((isStronglyPredictable_integral_Ioc hH_pred).stronglyAdapted s).measurable)).add ?_
    by_cases hs : t₀ < s <;> simp only [hs, ↓reduceIte]
    · exact Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((hW.2.2.1 j s).sub ((hW.2.2.1 j t₀).mono (ℱ.mono hs.le) le_rfl))
    · exact measurable_const
  · filter_upwards [ae_all_iff.mpr hc] with ω hcω
    refine ((continuous_exp_shift M.rate (t₀ : ℝ)).mul (continuous_const.add
      (continuous_integral_Ioc_of_forall_integrable fun S ↦ by
        rw [hH_ind hcω]
        exact ((((hg_c hcω).comp NNReal.continuous_coe).continuousOn.integrableOn_compact
          (isCompact_Icc (a := 0) (b := S))).mono_set Ioc_subset_Icc_self).indicator
            measurableSet_Ioi))).add ?_
    rw [show (fun s : ℝ≥0 ↦ if t₀ < s then ∑ j : Fin d, v j * (W j s ω - W j t₀ ω) else 0) =
        fun s : ℝ≥0 ↦ if s ≤ t₀ then 0 else Bfn ω (s : ℝ) from by
      ext s; by_cases hs : s ≤ t₀ <;> simp [Bfn, hs, not_lt_of_ge, lt_of_not_ge]]
    exact continuous_if_le continuous_id continuous_const continuousOn_const
      ((hB_c hcω).comp NNReal.continuous_coe).continuousOn fun s hs ↦ by simp [Bfn, hs]
  · filter_upwards [ae_all_iff.mpr hc, ae_all_iff.mpr fun j ↦
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_const_indist (hc j)
        (ξ := fun _ ↦ v j) stronglyMeasurable_const] with ω hcω hIω s hs
    have hJ_eval (r : ℝ≥0) (hr : t₀ ≤ r) :
        ∫ u in Ioc 0 r, H u ω ∂nnvolume = ∫ u in (t₀ : ℝ)..(r : ℝ), gfn ω u := by
      rw [hH_ind hcω, ← integral_indicator measurableSet_Ioc, indicator_indicator,
        show Ioc 0 r ∩ Ioi t₀ = Ioc t₀ r by ext u; simp [and_comm],
        integral_indicator measurableSet_Ioc]
      exact integral_Ioc_nnvolume_eq_intervalIntegral hr (hg_c hcω).continuousOn
    let Y : ℝ → ℝ := fun u ↦ Real.exp (M.rate * (u - (t₀ : ℝ))) * (x + ∫ z in (t₀ : ℝ)..u, gfn ω z)
    rw [show multiLocalItoIntegral hW (wealthDiffusion M fun _ _ ↦ π₀) s ω -
          multiLocalItoIntegral hW (wealthDiffusion M fun _ _ ↦ π₀) t₀ ω =
        ∑ j : Fin d, v j * (W j s ω - W j t₀ ω) from by
      simp only [multiLocalItoIntegral_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (hW.coord_isFilteredPreBrownianReal j).localItoIntegral (fun _ _ ↦ v j) s ω -
        (hW.coord_isFilteredPreBrownianReal j).localItoIntegral (fun _ _ ↦ v j) t₀ ω = _
      rw [hIω j s, hIω j t₀]; ring,
      show ∫ u in Ioc t₀ s, wealthDrift M (constPortfolioWealth M W t₀ x π₀ u ω) π₀ ∂nnvolume =
          Y (s : ℝ) - x from by
        rw [setIntegral_congr_fun measurableSet_Ioc
          (g := fun u : ℝ≥0 ↦ M.rate * Y (u : ℝ) + (c + M.rate * Bfn ω (u : ℝ))) fun u hu ↦ by
            dsimp only; rw [wealthDrift_eq_rate_add_marketPriceOfRisk]
            dsimp only [constPortfolioWealth, Y, Bfn]
            rw [hJ_eval u hu.1.le, ite_eq_left hu.1, Real.toNNReal_coe]; dsimp only [c, v]; ring]
        exact variation_of_constants_ode hs.1 (hB_c hcω)]
    dsimp only [constPortfolioWealth]; rw [hJ_eval s hs.1]
    by_cases hlt : t₀ < s
    · simp only [hlt, ↓reduceIte, Y]; ring
    · have heq : s = t₀ := le_antisymm (le_of_not_gt hlt) hs.1; subst heq; simp [Y]

/-- Discounted-floor admissible wealth: `e^{r (T - s)} X_s ∈ effDom U` on `[t₀, T]`. -/
def IsDiscountedAdmissibleWealth (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ)
    (π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  IsWealthProcess M hW t₀ T x π X ∧
    ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t₀ T, Real.exp (M.rate * ((T : ℝ) - (s : ℝ))) * X s ω ∈ effDom U

/-- Definitional unfolding of `IsDiscountedAdmissibleWealth`. -/
theorem isDiscountedAdmissibleWealth_def (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ)
    (π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X : ℝ≥0 → Ω → ℝ) :
    IsDiscountedAdmissibleWealth M U hW t₀ T x π X ↔ IsWealthProcess M hW t₀ T x π X ∧
      ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t₀ T,
        Real.exp (M.rate * ((T : ℝ) - (s : ℝ))) * X s ω ∈ effDom U := by rfl

/-- Pointwise-floor admissible wealth (source condition `X_s ∈ dom U` on `[t₀, T]`). -/
def IsPointwiseAdmissibleWealth (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ)
    (π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  IsWealthProcess M hW t₀ T x π X ∧ ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t₀ T, X s ω ∈ effDom U

/-- Definitional unfolding of `IsPointwiseAdmissibleWealth`. -/
theorem isPointwiseAdmissibleWealth_def (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ)
    (π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X : ℝ≥0 → Ω → ℝ) :
    IsPointwiseAdmissibleWealth M U hW t₀ T x π X ↔
      IsWealthProcess M hW t₀ T x π X ∧ ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t₀ T, X s ω ∈ effDom U := by rfl

/-- When `L = 0`, discounted and pointwise wealth admissibility coincide. -/
theorem isDiscountedAdmissibleWealth_iff_pointwise_of_L_zero (M : BlackScholesMarket d)
    {U : ℝ → EReal} (hU : IsAdmissibleUtility U 0) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (t₀ T : ℝ≥0) (x : ℝ) (π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X : ℝ≥0 → Ω → ℝ) :
    IsDiscountedAdmissibleWealth M U hW t₀ T x π X ↔
      IsPointwiseAdmissibleWealth M U hW t₀ T x π X := by
  have hmem (e y : ℝ) (he : 0 < e) : e * y ∈ effDom U ↔ y ∈ effDom U := by
    rcases hU.dom_cases with h | h <;> rw [h]
    · exact ⟨fun hm ↦ nonneg_of_mul_nonneg_right hm he, fun hm ↦ mul_nonneg he.le hm⟩
    · exact ⟨fun hm ↦ pos_of_mul_pos_right hm he.le, fun hm ↦ mul_pos he hm⟩
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ h.mono fun _ hω s hs ↦ (hmem _ _ (Real.exp_pos _)).mp (hω s hs),
     fun h ↦ h.mono fun _ hω s hs ↦ (hmem _ _ (Real.exp_pos _)).mpr (hω s hs)⟩

/-- When `M.rate = 0`, discounted and pointwise wealth admissibility coincide. -/
theorem isDiscountedAdmissibleWealth_iff_pointwise_of_rate_zero (M : BlackScholesMarket d)
    (hr : M.rate = 0) (U : ℝ → EReal) (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ T : ℝ≥0) (x : ℝ)
    (π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X : ℝ≥0 → Ω → ℝ) :
    IsDiscountedAdmissibleWealth M U hW t₀ T x π X ↔
      IsPointwiseAdmissibleWealth M U hW t₀ T x π X := by
  rw [isDiscountedAdmissibleWealth_def M, isPointwiseAdmissibleWealth_def M]; simp [hr]

/-! ### Section 3: Discounted Wealth Local Martingale and Budget Supermartingale Inequality -/

private lemma locallyBrownianIntegrable_pricingKernel_mul_wealthIntegrand
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    {t₀ T : ℝ≥0} {x : ℝ} {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsWealthProcess M hW t₀ T x π X) (j : Fin d) :
    LocallyBrownianIntegrable ℱ P (fun u ω ↦
      predictableLeftSample (pricingKernel M W) u ω *
        (wealthDiffusion M π j u ω - M.marketPriceOfRisk j * predictableLeftSample X u ω)) :=
  locallyBrownianIntegrable_mul_predictableLeftSample
    ((hX.admissible_portfolio.locallyBrownianIntegrable_wealthDiffusion M j).sub
      ((locallyBrownianIntegrable_of_adapted_ae_continuous hX.adapted
        hX.ae_continuous).const_mul (M.marketPriceOfRisk j)))
    (pricingKernel_measurable M hW) (ae_continuous_pricingKernel M hc)

private lemma pureBond_preExtension_isWealthProcess {M : BlackScholesMarket d}
    {hW : IsFilteredIndepPreBrownian ℱ W P} (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {x : ℝ} {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsWealthProcess M hW t₀ T x π X) :
    let Xhat : ℝ≥0 → Ω → ℝ := fun s ω ↦
      if s ≤ t₀ then x * Real.exp (M.rate * ((s : ℝ) - (t₀ : ℝ))) else X s ω
    let πhat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦ if t₀ < s then π s ω else 0
    IsWealthProcess M hW 0 T (x * Real.exp (-M.rate * (t₀ : ℝ))) πhat Xhat := by
  intro Xhat πhat
  have hπhat : IsAdmissiblePortfolio ℱ P πhat := fun i ↦ by
    rw [show (fun s ω ↦ πhat s ω i) =
        (fun s ω ↦ π s ω i) - (fun s ω ↦ if s ≤ t₀ then π s ω i else 0) from by
      ext s ω; simp only [πhat, Pi.sub_apply]
      by_cases hs : s ≤ t₀ <;> simp [hs, not_lt_of_ge, lt_of_not_ge]]
    exact (hX.admissible_portfolio i).sub ((hX.admissible_portfolio i).ite_le_const t₀)
  refine ⟨hπhat, fun s ↦ by
    by_cases hs : s ≤ t₀ <;> simp only [Xhat, hs, ↓reduceIte]
    exacts [measurable_const, hX.adapted s], by
    filter_upwards [hX.ae_continuous, hX.eval_start_ae_eq ht₀T] with ω hcX h0
    exact continuous_if_le continuous_id continuous_const
      (continuous_const.mul (continuous_exp_shift M.rate (t₀ : ℝ))).continuousOn hcX.continuousOn
      fun s hs ↦ by simp only [hs, sub_self, mul_zero, Real.exp_zero, mul_one]; exact h0.symm, ?_⟩
  have hσ := hX.admissible_portfolio.locallyBrownianIntegrable_wealthDiffusion M
  have hdiff_eq : wealthDiffusion M πhat = fun j s ω ↦ wealthDiffusion M π j s ω -
      (if (s : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then wealthDiffusion M π j s ω else 0) := by
    ext j s ω; simp only [wealthDiffusion_apply, πhat, WithTop.coe_le_coe]
    by_cases hs : s ≤ t₀ <;> simp [hs, not_lt_of_ge, lt_of_not_ge]
  filter_upwards [hX.sde,
    multiLocalItoIntegral_sub_indist hW hc hσ (fun j ↦ (hσ j).ite_le (isStoppingTime_const ℱ t₀)),
    hW.stoppedProcess_multiLocalItoIntegral_indist hc hσ (isStoppingTime_const ℱ t₀),
    hW.multiLocalItoIntegral_zero_time_ae_eq hc (hπhat.locallyBrownianIntegrable_wealthDiffusion M),
    ae_integrableOn_wealthDrift M hX.admissible_portfolio hX.ae_continuous T]
    with ω hsde hsubω hstopω hI0ω hintω s hs
  have hIhat (r : ℝ≥0) : multiLocalItoIntegral hW (wealthDiffusion M πhat) r ω =
      multiLocalItoIntegral hW (wealthDiffusion M π) r ω -
        multiLocalItoIntegral hW (wealthDiffusion M π) (min r t₀) ω := by
    rw [hdiff_eq, hsubω r, ← hstopω r]; rfl
  have hbond_int (r : ℝ≥0) (hr : r ≤ t₀) :
      ∫ u in Ioc 0 r, wealthDrift M (Xhat u ω) (πhat u ω) ∂nnvolume =
        x * Real.exp (M.rate * ((r : ℝ) - (t₀ : ℝ))) - x * Real.exp (-M.rate * (t₀ : ℝ)) := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun u : ℝ≥0 ↦ M.rate * (x * Real.exp (M.rate * ((u : ℝ) - (t₀ : ℝ))))) fun u hu ↦ by
        have hut₀ : u ≤ t₀ := hu.2.trans hr
        dsimp only; simp only [Xhat, πhat, hut₀, hut₀.not_gt, ↓reduceIte, wealthDrift_zero]]
    simpa only [NNReal.coe_zero, zero_sub, mul_neg, neg_mul] using
      integral_Ioc_exp_rate (r := M.rate) (c := x) (a := 0) (b := r) (t₀ := t₀) zero_le
  rw [show multiLocalItoIntegral hW (wealthDiffusion M πhat) 0 ω = 0 from hI0ω, sub_zero]
  by_cases hst₀ : s ≤ t₀
  · rw [hIhat s, min_eq_left hst₀, sub_self, add_zero, hbond_int s hst₀]
    simp only [Xhat, hst₀, ↓reduceIte]; ring
  · have hlt : t₀ < s := lt_of_not_ge hst₀
    have hcont : Continuous
        (fun u : ℝ≥0 ↦ M.rate * (x * Real.exp (M.rate * ((u : ℝ) - (t₀ : ℝ))))) :=
      continuous_const.mul (continuous_const.mul (continuous_exp_shift M.rate (t₀ : ℝ)))
    rw [hIhat s, min_eq_right hlt.le, ← Ioc_union_Ioc_eq_Ioc zero_le hlt.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (((hcont.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := t₀))).mono_set
          Ioc_subset_Icc_self).congr_fun (fun u hu ↦ by
            dsimp only; simp only [Xhat, πhat, hu.2, hu.2.not_gt, ↓reduceIte, wealthDrift_zero])
          measurableSet_Ioc)
        ((hintω.mono_set (fun (u : ℝ≥0) (hu : u ∈ Ioc t₀ s) ↦ hu.2.trans hs.2)).congr_fun
          (fun u hu ↦ by dsimp only; simp only [Xhat, πhat, hu.1, hu.1.not_ge, ↓reduceIte])
          measurableSet_Ioc),
      hbond_int t₀ le_rfl,
      setIntegral_congr_fun measurableSet_Ioc (g := fun u ↦ wealthDrift M (X u ω) (π u ω))
        fun u hu ↦ by dsimp only; simp only [Xhat, πhat, hu.1, hu.1.not_ge, ↓reduceIte]]
    simp only [Xhat, hst₀, ↓reduceIte, sub_self, mul_zero, Real.exp_zero, mul_one]
    rw [hsde s ⟨hlt.le, hs.2⟩]; ring

private lemma pricingKernel_mul_wealth_zero_to_T_sde (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    {T : ℝ≥0} {x₀ : ℝ} {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsWealthProcess M hW 0 T x₀ π X) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, pricingKernel M W t ω * X t ω = x₀ +
      multiLocalItoIntegral hW (fun j s ω' ↦ predictableLeftSample (pricingKernel M W) s ω' *
        (wealthDiffusion M π j s ω' - M.marketPriceOfRisk j * predictableLeftSample X s ω'))
        t ω := by
  have hcξ := ae_continuous_pricingKernel M hc
  have hσX := hX.admissible_portfolio.locallyBrownianIntegrable_wealthDiffusion M
  have hσξ (j : Fin d) := (locallyBrownianIntegrable_predictableLeftSample_pricingKernel M hW
    hc).const_mul (-M.marketPriceOfRisk j)
  have hbξ : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ -M.rate * pricingKernel M W s ω) (Iic T) nnvolume :=
    hcξ.mono fun _ hcξω ↦ by
      rw [← Set.Icc_bot]
      exact (continuous_const.mul hcξω).continuousOn.integrableOn_compact isCompact_Icc
  have hprod := multi_ito_product_rule hW hc hX.adapted hX.ae_continuous
    (pricingKernel_measurable M hW) hcξ hσX hσξ
    (ae_integrableOn_wealthDrift M hX.admissible_portfolio hX.ae_continuous T) hbξ
    (by filter_upwards [hX.sde, hX.eval_start_ae_eq (zero_le : 0 ≤ T),
          hW.multiLocalItoIntegral_zero_time_ae_eq hc hσX] with ω hsde hX0 hI0 t ht
        have h := hsde t ⟨zero_le, ht⟩
        rw [show multiLocalItoIntegral hW (wealthDiffusion M π) 0 ω = 0 from hI0, sub_zero,
          ← nnvolume_restrict_Iic_eq_Ioc] at h
        rw [show X 0 ω = x₀ from hX0]; exact h)
    (by filter_upwards [pricingKernel_sde_indist M hW hc T, pricingKernel_zero_ae_eq_one M hW]
          with ω hsde hξ0 t ht
        rw [show pricingKernel M W 0 ω = 1 from hξ0]; exact hsde t ht)
  have hcongr (j : Fin d) :=
    (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_congr_indist (hc j)
      ((locallyBrownianIntegrable_mul_predictableLeftSample (hσξ j) hX.adapted hX.ae_continuous).add
        (locallyBrownianIntegrable_mul_predictableLeftSample (hσX j)
          (pricingKernel_measurable M hW) hcξ))
      (locallyBrownianIntegrable_pricingKernel_mul_wealthIntegrand M hW hc hX
        j).isStronglyPredictable
      fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by ring
  filter_upwards [hprod, hcξ, hX.eval_start_ae_eq (zero_le : 0 ≤ T),
    pricingKernel_zero_ae_eq_one M hW, ae_all_iff.mpr hcongr] with ω hp hcξω hX0 hξ0 hcg t ht
  have hpt := hp t ht
  rw [show ∫ s in Iic t, (X s ω * (-M.rate * pricingKernel M W s ω) +
        pricingKernel M W s ω * wealthDrift M (X s ω) (π s ω) +
        ∑ j : Fin d, wealthDiffusion M π j s ω *
          (-M.marketPriceOfRisk j * predictableLeftSample (pricingKernel M W) s ω)) ∂nnvolume = 0 by
      rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ (0 : ℝ)) fun s _ ↦ ?_,
        integral_zero]
      rw [wealthDrift_eq_rate_add_marketPriceOfRisk, predictableLeftSample_eq_of_continuous hcξω s,
        show ∑ j : Fin d, wealthDiffusion M π j s ω *
            (-M.marketPriceOfRisk j * pricingKernel M W s ω) =
          -(pricingKernel M W s ω *
            ∑ j : Fin d, M.marketPriceOfRisk j * wealthDiffusion M π j s ω) from by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      simp only [wealthDiffusion_apply]; ring,
    add_zero, show X 0 ω = x₀ from hX0, show pricingKernel M W 0 ω = 1 from hξ0, mul_one,
    show multiLocalItoIntegral hW (fun j s ω' ↦ predictableLeftSample X s ω' *
          (-M.marketPriceOfRisk j * predictableLeftSample (pricingKernel M W) s ω') +
        predictableLeftSample (pricingKernel M W) s ω' * wealthDiffusion M π j s ω') t ω =
      multiLocalItoIntegral hW (fun j s ω' ↦ predictableLeftSample (pricingKernel M W) s ω' *
          (wealthDiffusion M π j s ω' -
            M.marketPriceOfRisk j * predictableLeftSample X s ω')) t ω from by
    simp only [multiLocalItoIntegral_apply]; exact Finset.sum_congr rfl fun j _ ↦ hcg j t] at hpt
  linarith

/-- **Driftless SDE for the discounted wealth product `ξ_s X_s`** on `[t₀, T]`:
`ξ_s X_s - ξ_{t₀} x = ∑_j ∫_{t₀}^s ξ_u^- ((σᵀ π_u)_j - θ_j X_u^-) dW_{j,u}`. -/
theorem pricingKernel_mul_wealth_sde_indist (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {x : ℝ} {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsWealthProcess M hW t₀ T x π X) :
    ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t₀ T, pricingKernel M W s ω * X s ω - pricingKernel M W t₀ ω * x =
      multiLocalItoIntegral hW (fun j u ω' ↦ predictableLeftSample (pricingKernel M W) u ω' *
        (wealthDiffusion M π j u ω' - M.marketPriceOfRisk j * predictableLeftSample X u ω')) s ω -
      multiLocalItoIntegral hW (fun j u ω' ↦ predictableLeftSample (pricingKernel M W) u ω' *
        (wealthDiffusion M π j u ω' - M.marketPriceOfRisk j * predictableLeftSample X u ω'))
        t₀ ω := by
  let Xhat (s : ℝ≥0) (ω : Ω) : ℝ :=
    if s ≤ t₀ then x * Real.exp (M.rate * ((s : ℝ) - (t₀ : ℝ))) else X s ω
  let πhat (s : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) := if t₀ < s then π s ω else 0
  have hXhat := pureBond_preExtension_isWealthProcess hc ht₀T hX
  let Hhat (j : Fin d) (u : ℝ≥0) (ω : Ω) : ℝ := predictableLeftSample (pricingKernel M W) u ω *
    (wealthDiffusion M πhat j u ω - M.marketPriceOfRisk j * predictableLeftSample Xhat u ω)
  let Horig (j : Fin d) (u : ℝ≥0) (ω : Ω) : ℝ := predictableLeftSample (pricingKernel M W) u ω *
    (wealthDiffusion M π j u ω - M.marketPriceOfRisk j * predictableLeftSample X u ω)
  have hHhat_loc := locallyBrownianIntegrable_pricingKernel_mul_wealthIntegrand M hW hc hXhat
  have hHorig_loc := locallyBrownianIntegrable_pricingKernel_mul_wealthIntegrand M hW hc hX
  have hcut_diff (K : Fin d → ℝ≥0 → Ω → ℝ) (hK : ∀ j, LocallyBrownianIntegrable ℱ P (K j)) :
      ∀ᵐ ω ∂P, ∀ s ≥ t₀, multiLocalItoIntegral hW (fun j u ω' ↦ K j u ω' -
          if (u : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then K j u ω' else 0) s ω =
        multiLocalItoIntegral hW K s ω - multiLocalItoIntegral hW K t₀ ω := by
    filter_upwards [multiLocalItoIntegral_sub_indist hW hc hK
        (fun j ↦ (hK j).ite_le (isStoppingTime_const ℱ t₀)),
      hW.stoppedProcess_multiLocalItoIntegral_indist hc hK (isStoppingTime_const ℱ t₀)]
      with ω hsub hstop s hs
    have hs2 := hstop s
    rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (t₀ : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr hs)] at hs2
    exact (hsub s).trans (by rw [← hs2]; rfl)
  have hcongr (j : Fin d) := (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_congr_indist
    (hc j) ((hHhat_loc j).sub ((hHhat_loc j).ite_le (isStoppingTime_const ℱ t₀)))
    ((hHorig_loc j).sub ((hHorig_loc j).ite_le (isStoppingTime_const ℱ t₀))).isStronglyPredictable
    fun _ ↦ by
      filter_upwards [hX.ae_continuous, hXhat.ae_continuous] with ω hcX hcXhat
      refine .of_forall fun u ↦ ?_; simp only [Pi.sub_apply, WithTop.coe_le_coe]
      by_cases hu : u ≤ t₀
      · simp [hu]
      · have hlt : t₀ < u := lt_of_not_ge hu
        simp only [hu, ↓reduceIte, sub_zero, wealthDiffusion_apply, hlt]; congr 2; congr 1
        rw [predictableLeftSample_eq_of_continuous hcXhat u,
          predictableLeftSample_eq_of_continuous hcX u]; simp [hu]
  filter_upwards [pricingKernel_mul_wealth_zero_to_T_sde M hW hc hXhat, hX.eval_start_ae_eq ht₀T,
    hcut_diff Hhat hHhat_loc, hcut_diff Horig hHorig_loc, ae_all_iff.mpr hcongr]
    with ω hsdeω hX0 hdh hdo hcg s hs
  have hXhat_t0 : Xhat t₀ ω = x := by simp [Xhat]
  have hXhat_s : Xhat s ω = X s ω := by
    by_cases heq : s ≤ t₀
    · rw [le_antisymm heq hs.1, hXhat_t0, show X t₀ ω = x from hX0]
    · simp [Xhat, heq]
  have hs1 : pricingKernel M W s ω * Xhat s ω = _ := hsdeω s hs.2
  have ht1 : pricingKernel M W t₀ ω * Xhat t₀ ω = _ := hsdeω t₀ ht₀T
  rw [hXhat_s] at hs1; rw [hXhat_t0] at ht1; rw [hs1, ht1, add_sub_add_left_eq_sub]
  change multiLocalItoIntegral hW Hhat s ω - multiLocalItoIntegral hW Hhat t₀ ω = _
  rw [← hdh s hs.1, ← hdo s hs.1]; simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hcg j s

private lemma exp_mul_pricingKernel_sde_indist (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ t ≤ T, Real.exp (M.rate * (t : ℝ)) * pricingKernel M W t ω = 1 +
      multiLocalItoIntegral hW (fun j s ω' ↦ -M.marketPriceOfRisk j * Real.exp (M.rate * (s : ℝ)) *
        predictableLeftSample (pricingKernel M W) s ω') t ω := by
  have hpb := IsWealthProcess.pureBond M hW hc 0 T 1
  have htarget (j : Fin d) : IsStronglyPredictable ℱ (fun (s : ℝ≥0) ω' ↦
      -M.marketPriceOfRisk j * Real.exp (M.rate * (s : ℝ)) *
        predictableLeftSample (pricingKernel M W) s ω') :=
    StronglyMeasurable.mul
      ((by simpa only [sub_zero] using isStronglyPredictable_exp_mul ℱ M.rate 0 :
        IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ Real.exp (M.rate * (s : ℝ)))).const_mul
          (-M.marketPriceOfRisk j))
      (isStronglyPredictable_predictableLeftSample fun t ↦
        (pricingKernel_measurable M hW t).stronglyMeasurable)
  have hcongr (j : Fin d) := (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_congr_indist
    (hc j) (locallyBrownianIntegrable_pricingKernel_mul_wealthIntegrand M hW hc hpb j) (htarget j)
    fun _ ↦ .of_forall fun _ ↦ .of_forall fun u ↦ by
      rw [wealthDiffusion_zero, zero_sub,
        predictableLeftSample_eq_of_continuous (X := fun s (_ : Ω) ↦
          1 * Real.exp (M.rate * ((s : ℝ) - ((0 : ℝ≥0) : ℝ))))
          (continuous_const.mul (continuous_exp_shift M.rate 0)) u]
      simp only [NNReal.coe_zero, sub_zero, one_mul]; ring
  filter_upwards [pricingKernel_mul_wealth_zero_to_T_sde M hW hc hpb, ae_all_iff.mpr hcongr]
    with ω hsdeω hcg t ht
  have h := hsdeω t ht
  have hsum : multiLocalItoIntegral hW (fun j s ω' ↦
        predictableLeftSample (pricingKernel M W) s ω' * (wealthDiffusion M 0 j s ω' -
          M.marketPriceOfRisk j * predictableLeftSample
            (fun s _ ↦ 1 * Real.exp (M.rate * ((s : ℝ) - ((0 : ℝ≥0) : ℝ)))) s ω')) t ω =
      multiLocalItoIntegral hW (fun j s ω' ↦ -M.marketPriceOfRisk j * Real.exp (M.rate * (s : ℝ)) *
        predictableLeftSample (pricingKernel M W) s ω') t ω := by
    simp only [multiLocalItoIntegral_apply]; exact Finset.sum_congr rfl fun j _ ↦ hcg j t
  rw [hsum] at h; simp only [NNReal.coe_zero, sub_zero, one_mul] at h; rw [mul_comm, h]

private lemma integrable_and_condExp_le_of_pos_mul_supermartingale [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℝ} {ξ G : Ω → ℝ} {t₀ T : ℝ≥0} {c₀ : ℝ}
    (ht₀T : t₀ ≤ T) (hc₀ : 0 ≤ c₀) (hN_sup : Supermartingale N ℱ P)
    (hξ_m : Measurable[ℱ t₀] ξ) (hξ_pos : ∀ ω, 0 < ξ ω)
    (hG_aesm : AEStronglyMeasurable G P) (hG_nn : 0 ≤ᵐ[P] G)
    (hNT_eq : N T =ᵐ[P] fun ω ↦ ξ ω * G ω) (hNt₀_eq : N t₀ =ᵐ[P] fun ω ↦ ξ ω * c₀) :
    Integrable G P ∧ P[G | ℱ t₀] ≤ᵐ[P] fun _ ↦ c₀ := by
  have hG_setLIntegral (A : Set Ω) (hA : MeasurableSet[ℱ t₀] A) :
      ∫⁻ ω in A, ENNReal.ofReal (G ω) ∂P ≤ ENNReal.ofReal (c₀ * P.real A) := by
    let An : ℕ → Set Ω := fun n ↦ A ∩ {ω | (1 : ℝ) / ((n : ℝ) + 1) ≤ ξ ω}
    have hAn_m (n : ℕ) : MeasurableSet[ℱ t₀] (An n) :=
      hA.inter (measurableSet_le measurable_const hξ_m)
    have hAn_mono : Monotone An := fun n m hnm ω ⟨hωA, hωle⟩ ↦
      ⟨hωA, (div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hnm 1)).trans hωle⟩
    have hAn_bound (n : ℕ) :
        ∫⁻ ω in An n, ENNReal.ofReal (G ω) ∂P ≤ ENNReal.ofReal (c₀ * P.real A) := by
      let fn (ω : Ω) : ℝ := (An n).indicator (fun ω' ↦ (ξ ω')⁻¹) ω
      have hfn_sm : StronglyMeasurable[ℱ t₀] fn := hξ_m.inv.stronglyMeasurable.indicator (hAn_m n)
      have hfn_bdd (ω : Ω) : ‖fn ω‖ ≤ (n : ℝ) + 1 := by
        rw [Real.norm_eq_abs]; dsimp only [fn]; by_cases hω : ω ∈ An n
        · rw [indicator_of_mem hω, abs_of_nonneg (inv_nonneg.mpr (hξ_pos ω).le)]
          simpa only [one_div, inv_inv] using
            inv_anti₀ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hω.2
        · rw [indicator_of_notMem hω, abs_zero]; positivity
      have hfn_mul_eq {Y Z : Ω → ℝ} (h : Y =ᵐ[P] fun ω ↦ ξ ω * Z ω) :
          (fun ω ↦ fn ω * Y ω) =ᵐ[P] (An n).indicator Z := h.mono fun ω hω ↦ by
        dsimp only [fn]; rw [hω]; by_cases hmem : ω ∈ An n
        · rw [indicator_of_mem hmem, indicator_of_mem hmem, ← mul_assoc,
            inv_mul_cancel₀ (hξ_pos ω).ne', one_mul]
        · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, zero_mul]
      have hfn_NT_eq := hfn_mul_eq hNT_eq; have hfn_Nt0_eq := hfn_mul_eq hNt₀_eq
      have hfn_NT_int : Integrable (fun ω ↦ fn ω * N T ω) P := (hN_sup.integrable T).bdd_mul
        ((hfn_sm.mono (ℱ.le t₀)).aestronglyMeasurable) (.of_forall hfn_bdd)
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrable_indicator_iff (ℱ.le t₀ _ (hAn_m n))).mp (hfn_NT_int.congr hfn_NT_eq))
        (ae_restrict_of_ae hG_nn)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∫ ω in An n, G ω ∂P
          = ∫ ω, fn ω * N T ω ∂P :=
            (integral_indicator (ℱ.le t₀ _ (hAn_m n))).symm.trans (integral_congr_ae hfn_NT_eq.symm)
        _ = ∫ ω, P[fun ω' ↦ fn ω' * N T ω' | ℱ t₀] ω ∂P := (integral_condExp (ℱ.le t₀)).symm
        _ = ∫ ω, fn ω * P[N T | ℱ t₀] ω ∂P := integral_congr_ae
              (condExp_mul_of_stronglyMeasurable_left hfn_sm hfn_NT_int (hN_sup.integrable T))
        _ ≤ ∫ ω, fn ω * N t₀ ω ∂P := integral_mono_ae
              (integrable_condExp.bdd_mul ((hfn_sm.mono (ℱ.le t₀)).aestronglyMeasurable)
                (.of_forall hfn_bdd))
              (((integrable_const c₀).indicator (ℱ.le t₀ _ (hAn_m n))).congr hfn_Nt0_eq.symm)
              ((hN_sup.condExp_ae_le ht₀T).mono fun ω hle ↦ mul_le_mul_of_nonneg_left hle
                (indicator_nonneg (fun ω' _ ↦ inv_nonneg.mpr (hξ_pos ω').le) ω))
        _ = c₀ * P.real (An n) := by
              rw [integral_congr_ae hfn_Nt0_eq, integral_indicator (ℱ.le t₀ _ (hAn_m n)),
                setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ c₀ * P.real A := mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left) hc₀
    have hpt : A.indicator (fun ω ↦ ENNReal.ofReal (G ω)) =
        fun ω ↦ ⨆ n : ℕ, (An n).indicator (fun ω' ↦ ENNReal.ofReal (G ω')) ω := by
      ext ω; by_cases hωA : ω ∈ A
      · rw [indicator_of_mem hωA]; obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (hξ_pos ω)
        exact le_antisymm
          (le_iSup_of_le n₀ (by rw [indicator_of_mem (show ω ∈ An n₀ from ⟨hωA, hn₀.le⟩)]))
          (iSup_le fun n ↦ by by_cases hn : ω ∈ An n <;> simp [hn])
      · rw [indicator_of_notMem hωA]; symm; exact le_antisymm
          (iSup_le fun n ↦ by rw [indicator_of_notMem fun (h : ω ∈ An n) ↦ hωA h.1]) zero_le
    rw [← lintegral_indicator (ℱ.le t₀ _ hA), hpt,
      lintegral_iSup' (fun n ↦ hG_aesm.aemeasurable.ennreal_ofReal.indicator (ℱ.le t₀ _ (hAn_m n)))
        (.of_forall fun ω n m hnm ↦ by
          dsimp only; by_cases hn : ω ∈ An n
          · rw [indicator_of_mem hn, indicator_of_mem (hAn_mono hnm hn)]
          · rw [indicator_of_notMem hn]; exact zero_le)]
    exact iSup_le fun n ↦ by rw [lintegral_indicator (ℱ.le t₀ _ (hAn_m n))]; exact hAn_bound n
  have hG_int : Integrable G P := ⟨hG_aesm, hasFiniteIntegral_iff_eNorm.mpr <| by
    rw [show ∫⁻ ω, ‖G ω‖ₑ ∂P = ∫⁻ ω in Set.univ, ENNReal.ofReal (G ω) ∂P by
      rw [Measure.restrict_univ]
      exact lintegral_congr_ae (hG_nn.mono fun _ h ↦ Real.eNorm_eq_ofReal h)]
    exact (hG_setLIntegral Set.univ MeasurableSet.univ).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hG_int, ?_⟩
  let B : Set Ω := {ω | c₀ < P[G | ℱ t₀] ω}
  have hB_m : MeasurableSet[ℱ t₀] B :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hB_le : ∫ ω in B, P[G | ℱ t₀] ω ∂P ≤ ∫ ω in B, c₀ ∂P := by
    rw [setIntegral_condExp (ℱ.le t₀) hG_int hB_m, setIntegral_const, smul_eq_mul, mul_comm]
    have h1 := hG_setLIntegral B hB_m
    rw [← ofReal_integral_eq_lintegral_ofReal hG_int.integrableOn (ae_restrict_of_ae hG_nn)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc₀ measureReal_nonneg)).mp h1
  have hB_nn : 0 ≤ᵐ[P.restrict B] fun ω ↦ P[G | ℱ t₀] ω - c₀ :=
    (ae_restrict_mem (ℱ.le t₀ _ hB_m)).mono fun _ (hω : c₀ < P[G | ℱ t₀] _) ↦ sub_nonneg.mpr hω.le
  have hB_ae : ∀ᵐ ω ∂P.restrict B, P[G | ℱ t₀] ω - c₀ = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hB_nn
      (integrable_condExp.integrableOn.sub (integrable_const c₀).integrableOn)).mp <|
      le_antisymm (by rw [integral_sub integrable_condExp.integrableOn
        (integrable_const c₀).integrableOn]; linarith) (integral_nonneg_of_ae hB_nn)
  rw [ae_restrict_iff' (ℱ.le t₀ _ hB_m)] at hB_ae
  filter_upwards [hB_ae] with ω hω; by_contra hlt; push Not at hlt; linarith [hω hlt]

/-- **Budget supermartingale inequality**: for any wealth process `X` on `[t₀, T]` (`t₀ ≤ T`)
whose discounted trajectory `e^{-r (s - t₀)} X_s` is uniformly bounded below on `[t₀, T]`,
`Z_{t₀, T} X_T` is `P`-integrable, `𝔼[Z_{t₀, T} X_T | ℱ_{t₀}] ≤ x` a.s., `𝔼[Z_{t₀, T} X_T] ≤ x`,
and `𝔼_{ℚ_{t₀}}[e^{-r (T - t₀)} X_T] ≤ x`. -/
theorem budget_condExp_le_of_lower_bound (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {x : ℝ} {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsWealthProcess M hW t₀ T x π X)
    (hbd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t₀ T,
      C ≤ Real.exp (-M.rate * ((s : ℝ) - (t₀ : ℝ))) * X s ω) :
    Integrable (fun ω ↦ pricingRatio M W t₀ T ω * X T ω) P ∧
      P[fun ω ↦ pricingRatio M W t₀ T ω * X T ω | ℱ t₀] ≤ᵐ[P] (fun _ ↦ x) ∧
      (∫ ω, pricingRatio M W t₀ T ω * X T ω ∂P ≤ x) ∧
      (∫ ω, Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ))) * X T ω ∂(riskNeutralMeasure M W t₀ T P) ≤
        x) := by
  classical
  have := hW.isProbabilityMeasure; obtain ⟨C, hC⟩ := hbd
  let Xhat (s : ℝ≥0) (ω : Ω) : ℝ :=
    if s ≤ t₀ then x * Real.exp (M.rate * ((s : ℝ) - (t₀ : ℝ))) else X s ω
  let πhat (s : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) := if t₀ < s then π s ω else 0
  have hXhat := pureBond_preExtension_isWealthProcess hc ht₀T hX
  set C' : ℝ := min (x * Real.exp (-M.rate * (t₀ : ℝ))) (C * Real.exp (-M.rate * (t₀ : ℝ)))
  let Hprod (j : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ := predictableLeftSample (pricingKernel M W) s ω *
    (wealthDiffusion M πhat j s ω - M.marketPriceOfRisk j * predictableLeftSample Xhat s ω)
  let HE (j : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ := -M.marketPriceOfRisk j * Real.exp (M.rate * (s : ℝ)) *
    predictableLeftSample (pricingKernel M W) s ω
  let HN (j : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then Hprod j s ω - C' * HE j s ω else 0
  have hHprod_loc := locallyBrownianIntegrable_pricingKernel_mul_wealthIntegrand M hW hc hXhat
  have hHE_loc (j : Fin d) : LocallyBrownianIntegrable ℱ P (HE j) :=
    (locallyBrownianIntegrable_predictableLeftSample_pricingKernel M hW
      hc).mul_continuous_predictable
      ((by simpa only [sub_zero] using isStronglyPredictable_exp_mul ℱ M.rate 0 :
        IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ Real.exp (M.rate * (s : ℝ)))).const_mul
          (-M.marketPriceOfRisk j))
      (.of_forall fun _ ↦ continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)))
  have hHN_loc (j : Fin d) : LocallyBrownianIntegrable ℱ P (HN j) :=
    ((hHprod_loc j).sub ((hHE_loc j).const_mul C')).ite_le (isStoppingTime_const ℱ T)
  let c_init : ℝ := x * Real.exp (-M.rate * (t₀ : ℝ)) - C'
  let N (s : ℝ≥0) (ω : Ω) : ℝ := c_init + multiLocalItoIntegral hW HN s ω
  have hN_eq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      N s ω = pricingKernel M W (min s T) ω * Xhat (min s T) ω -
        C' * (Real.exp (M.rate * ((min s T : ℝ≥0) : ℝ)) * pricingKernel M W (min s T) ω) := by
    filter_upwards [hW.stoppedProcess_multiLocalItoIntegral_indist hc
        (fun j ↦ (hHprod_loc j).sub ((hHE_loc j).const_mul C')) (isStoppingTime_const ℱ T),
      multiLocalItoIntegral_sub_indist hW hc hHprod_loc (fun j ↦ (hHE_loc j).const_mul C'),
      hW.multiLocalItoIntegral_const_mul_indist hc C' hHE_loc,
      pricingKernel_mul_wealth_zero_to_T_sde M hW hc hXhat,
      exp_mul_pricingKernel_sde_indist M hW hc T] with ω hst hsu hcmω hprodω hexpω s
    dsimp only [N, c_init]
    rw [show multiLocalItoIntegral hW HN s ω = multiLocalItoIntegral hW
        (fun j u ω' ↦ Hprod j u ω' - C' * HE j u ω') (min s T) ω from (hst s).symm,
      hsu (min s T), hcmω (min s T), hprodω (min s T) (min_le_right s T),
      hexpω (min s T) (min_le_right s T)]; ring
  have hN_nonneg : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 ≤ N s ω := by
    filter_upwards [hN_eq, hC] with ω hNω hCω s
    rw [hNω s]; set u : ℝ≥0 := min s T
    have hlow : C' ≤ Real.exp (-M.rate * (u : ℝ)) * Xhat u ω := by
      by_cases hut₀ : u ≤ t₀ <;> simp only [Xhat, hut₀, ↓reduceIte]
      · rw [show Real.exp (-M.rate * (u : ℝ)) * (x * Real.exp (M.rate * ((u : ℝ) - (t₀ : ℝ)))) =
          x * Real.exp (-M.rate * (t₀ : ℝ)) by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring]
        exact min_le_left _ _
      · have hmul := mul_le_mul_of_nonneg_right
          (hCω u ⟨(lt_of_not_ge hut₀).le, min_le_right s T⟩) (Real.exp_pos (-M.rate * (t₀ : ℝ))).le
        rw [show Real.exp (-M.rate * ((u : ℝ) - (t₀ : ℝ))) * X u ω *
              Real.exp (-M.rate * (t₀ : ℝ)) = Real.exp (-M.rate * (u : ℝ)) * X u ω by
            rw [mul_right_comm, ← Real.exp_add]; congr 2; ring] at hmul
        exact (min_le_right _ _).trans hmul
    have hmul := mul_le_mul_of_nonneg_right hlow
      (mul_pos (Real.exp_pos (M.rate * (u : ℝ))) (pricingKernel_pos M W u ω)).le
    have hexp : Real.exp (-M.rate * (u : ℝ)) * Real.exp (M.rate * (u : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [show Real.exp (-M.rate * (u : ℝ)) * Xhat u ω *
        (Real.exp (M.rate * (u : ℝ)) * pricingKernel M W u ω) =
        pricingKernel M W u ω * Xhat u ω by
      linear_combination (pricingKernel M W u ω * Xhat u ω) * hexp] at hmul; linarith
  have hN_sup : Supermartingale N ℱ P :=
    StronglyAdapted.supermartingale_of_locally_martingale_of_nonneg
      (fun s ↦ stronglyMeasurable_const.add
        ((hW.isStronglyPredictable_multiLocalItoIntegral HN).stronglyAdapted s))
      (by convert (hW.locally_martingale_multiLocalItoIntegral hc hHN_loc).martingale_add_initial
            (ξ := fun _ ↦ c_init) stronglyMeasurable_const using 1; ext s ω; dsimp only [N]; ring)
      hN_nonneg ((integrable_const c_init).congr <|
        (hW.multiLocalItoIntegral_zero_time_ae_eq hc hHN_loc).mono fun ω h0 ↦ by
          change c_init = c_init + multiLocalItoIntegral hW HN 0 ω
          rw [show multiLocalItoIntegral hW HN 0 ω = 0 from h0, add_zero])
  let G (ω : Ω) : ℝ := pricingRatio M W t₀ T ω * (X T ω - C' * Real.exp (M.rate * (T : ℝ)))
  let c₀ : ℝ := x - C' * Real.exp (M.rate * (t₀ : ℝ))
  have hc₀_nn : 0 ≤ c₀ := by
    have h := mul_le_mul_of_nonneg_right (min_le_left _ _ : C' ≤ _)
      (Real.exp_pos (M.rate * (t₀ : ℝ))).le
    rw [show x * Real.exp (-M.rate * (t₀ : ℝ)) * Real.exp (M.rate * (t₀ : ℝ)) = x by
      rw [mul_assoc, ← Real.exp_add]; simp] at h; linarith
  have hNT_eq : N T =ᵐ[P] fun ω ↦ pricingKernel M W t₀ ω * G ω := by
    filter_upwards [hN_eq, hX.eval_start_ae_eq ht₀T] with ω hNω hX0
    have hT := hNω T; rw [min_self] at hT
    have hXT : Xhat T ω = X T ω := by
      by_cases heq : T ≤ t₀
      · have h1 : T = t₀ := le_antisymm heq ht₀T; subst h1; simp [Xhat, show X T ω = x from hX0]
      · simp [Xhat, heq]
    rw [hT, hXT]; dsimp only [G]
    rw [← mul_assoc (pricingKernel M W t₀ ω), pricingKernel_mul_pricingRatio]; ring
  have hNt₀_eq : N t₀ =ᵐ[P] fun ω ↦ pricingKernel M W t₀ ω * c₀ := hN_eq.mono fun ω hNω ↦ by
    have ht0 := hNω t₀; rw [min_eq_left ht₀T] at ht0
    simp only [Xhat, le_refl, ↓reduceIte, sub_self, mul_zero, Real.exp_zero, mul_one] at ht0
    rw [ht0]; dsimp only [c₀]; ring
  have hG_aesm : AEStronglyMeasurable G P :=
    (integrable_pricingRatio M hW ht₀T).aestronglyMeasurable.mul
      (((hX.adapted T).mono (ℱ.le T) le_rfl).aestronglyMeasurable.sub aestronglyMeasurable_const)
  have hG_nn : 0 ≤ᵐ[P] G := by
    filter_upwards [hN_nonneg, hNT_eq] with ω hnn hNT
    exact nonneg_of_mul_nonneg_right (hNT ▸ hnn T) (pricingKernel_pos M W t₀ ω)
  obtain ⟨hG_int, hG_cond⟩ := integrable_and_condExp_le_of_pos_mul_supermartingale ht₀T hc₀_nn
    hN_sup (pricingKernel_measurable M hW t₀) (pricingKernel_pos M W t₀) hG_aesm hG_nn
    hNT_eq hNt₀_eq
  set k : ℝ := C' * Real.exp (M.rate * (T : ℝ))
  have hZX_eq : (fun ω ↦ pricingRatio M W t₀ T ω * X T ω) = G + k • pricingRatio M W t₀ T := by
    ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, G, k]; ring
  have hZ_m : Measurable (pricingRatio M W t₀ T) := by
    simp only [pricingRatio_def]
    exact ((pricingKernel_measurable M hW T).mono (ℱ.le T) le_rfl).div
      ((pricingKernel_measurable M hW t₀).mono (ℱ.le t₀) le_rfl)
  have hZ_cond : P[pricingRatio M W t₀ T | ℱ t₀] =ᵐ[P]
      fun _ ↦ Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ))) := by
    simpa only [integral_pricingRatio M hW ht₀T] using condExp_indep_eq hZ_m.comap_le (ℱ.le t₀)
      (comap_measurable (pricingRatio M W t₀ T)).stronglyMeasurable (indep_pricingRatio M hW ht₀T)
  have hZX_cond : P[fun ω ↦ pricingRatio M W t₀ T ω * X T ω | ℱ t₀] ≤ᵐ[P] fun _ ↦ x := by
    rw [hZX_eq]
    filter_upwards [condExp_add hG_int ((integrable_pricingRatio M hW ht₀T).smul k) (ℱ t₀),
      condExp_smul k (pricingRatio M W t₀ T) (ℱ t₀), hG_cond, hZ_cond] with ω hadd hcm hGc hZc
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hcm
    rw [hadd, hcm, hZc, show k * Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ))) =
      C' * Real.exp (M.rate * (t₀ : ℝ)) by
        dsimp only [k]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
    dsimp only [c₀] at hGc; linarith
  have hZX_int_le : ∫ ω, pricingRatio M W t₀ T ω * X T ω ∂P ≤ x := by
    rw [← integral_condExp (ℱ.le t₀)]
    exact (integral_mono_ae integrable_condExp (integrable_const x) hZX_cond).trans (by simp)
  have hdens_m : Measurable (fun ω ↦ ENNReal.ofReal
      (Real.exp (M.rate * ((T : ℝ) - (t₀ : ℝ))) * pricingRatio M W t₀ T ω)) :=
    (measurable_const.mul hZ_m).ennreal_ofReal
  refine ⟨by rw [hZX_eq]; exact hG_int.add ((integrable_pricingRatio M hW ht₀T).smul k),
    hZX_cond, hZX_int_le, ?_⟩
  rw [riskNeutralMeasure_def, integral_withDensity_eq_integral_toReal_smul hdens_m
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun ω ↦ (ENNReal.ofReal (Real.exp (M.rate * ((T : ℝ) - (t₀ : ℝ))) *
          pricingRatio M W t₀ T ω)).toReal • (Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ))) * X T ω)) =
        fun ω ↦ pricingRatio M W t₀ T ω * X T ω from by
      ext ω; rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (pricingRatio_pos ..).le),
        smul_eq_mul]
      have hexp : Real.exp (M.rate * ((T : ℝ) - (t₀ : ℝ))) *
          Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ))) = 1 := by rw [← Real.exp_add]; simp
      linear_combination (pricingRatio M W t₀ T ω * X T ω) * hexp]
  exact hZX_int_le

/-- Conditional budget supermartingale inequality for any discounted-admissible wealth process. -/
theorem budget_condExp_le_of_discountedAdmissible (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {x : ℝ}
    {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsDiscountedAdmissibleWealth M U hW t₀ T x π X) :
    Integrable (fun ω ↦ pricingRatio M W t₀ T ω * X T ω) P ∧
      P[fun ω ↦ pricingRatio M W t₀ T ω * X T ω | ℱ t₀] ≤ᵐ[P] (fun _ ↦ x) ∧
      (∫ ω, pricingRatio M W t₀ T ω * X T ω ∂P ≤ x) ∧
      (∫ ω, Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ))) * X T ω ∂(riskNeutralMeasure M W t₀ T P) ≤
        x) := by
  refine budget_condExp_le_of_lower_bound M hW hc ht₀T hX.1
    ⟨L * Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ))), hX.2.mono fun ω hω s hs ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_right (hU.effDom_subset_Ici (hω s hs))
    (Real.exp_pos (-M.rate * ((T : ℝ) - (t₀ : ℝ)))).le
  rwa [show Real.exp (M.rate * ((T : ℝ) - (s : ℝ))) * X s ω *
      Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ))) =
      Real.exp (-M.rate * ((s : ℝ) - (t₀ : ℝ))) * X s ω by
        rw [mul_right_comm, ← Real.exp_add]; congr 2; ring] at hmul

/-- Unconditional budget inequality `𝔼[Z_{t₀, T} X_T] ≤ x` for discounted-admissible wealth. -/
theorem budget_integral_le_of_discountedAdmissible (M : BlackScholesMarket d) {U : ℝ → EReal}
    {L : ℝ} (hU : IsAdmissibleUtility U L) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {x : ℝ}
    {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsDiscountedAdmissibleWealth M U hW t₀ T x π X) :
    ∫ ω, pricingRatio M W t₀ T ω * X T ω ∂P ≤ x :=
  (budget_condExp_le_of_discountedAdmissible M hU hW hc ht₀T hX).2.2.1

/-- Conditional budget supermartingale inequality for any pointwise-admissible wealth process. -/
theorem budget_condExp_le_of_pointwiseAdmissible (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {x : ℝ}
    {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsPointwiseAdmissibleWealth M U hW t₀ T x π X) :
    Integrable (fun ω ↦ pricingRatio M W t₀ T ω * X T ω) P ∧
      P[fun ω ↦ pricingRatio M W t₀ T ω * X T ω | ℱ t₀] ≤ᵐ[P] (fun _ ↦ x) ∧
      (∫ ω, pricingRatio M W t₀ T ω * X T ω ∂P ≤ x) ∧
      (∫ ω, Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ))) * X T ω ∂(riskNeutralMeasure M W t₀ T P) ≤
        x) := by
  refine budget_condExp_le_of_lower_bound M hW hc ht₀T hX.1
    ⟨min L (L * Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ)))), hX.2.mono fun ω hω s hs ↦ ?_⟩
  have h1 : L * Real.exp (-M.rate * ((s : ℝ) - (t₀ : ℝ))) ≤
      Real.exp (-M.rate * ((s : ℝ) - (t₀ : ℝ))) * X s ω := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hU.effDom_subset_Ici (hω s hs)) (Real.exp_pos _).le
  have hs1 : (0 : ℝ) ≤ (s : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1)
  have hs2 : (s : ℝ) - (t₀ : ℝ) ≤ (T : ℝ) - (t₀ : ℝ) :=
    sub_le_sub_right (NNReal.coe_le_coe.mpr hs.2) _
  refine (?_ : min L (L * Real.exp (-M.rate * ((T : ℝ) - (t₀ : ℝ)))) ≤
      L * Real.exp (-M.rate * ((s : ℝ) - (t₀ : ℝ)))).trans h1
  rcases le_total 0 M.rate with hr | hr <;> rcases le_total 0 L with hL0 | hL0
  · exact (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hL0)
  · exact (min_le_left _ _).trans (by
      have := Real.exp_le_one_iff.mpr (show -M.rate * ((s : ℝ) - (t₀ : ℝ)) ≤ 0 by nlinarith)
      nlinarith)
  · exact (min_le_left _ _).trans (by
      have := Real.one_le_exp (show 0 ≤ -M.rate * ((s : ℝ) - (t₀ : ℝ)) by nlinarith)
      nlinarith)
  · exact (min_le_right _ _).trans
      (mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (by nlinarith)) hL0)

/-- Unconditional budget inequality `𝔼[Z_{t₀, T} X_T] ≤ x` for pointwise-admissible wealth. -/
theorem budget_integral_le_of_pointwiseAdmissible (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {x : ℝ}
    {π : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsPointwiseAdmissibleWealth M U hW t₀ T x π X) :
    ∫ ω, pricingRatio M W t₀ T ω * X T ω ∂P ≤ x :=
  (budget_condExp_le_of_pointwiseAdmissible M hU hW hc ht₀T hX).2.2.1

attribute [nolint defsWithUnderscore]
  projectedBrownian wealthDrift wealthDiffusion IsAdmissiblePortfolio constPortfolioWealth
  IsDiscountedAdmissibleWealth IsPointwiseAdmissibleWealth

end Papers.arxiv_2604_14924
