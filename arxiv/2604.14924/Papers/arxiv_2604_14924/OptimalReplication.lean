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

public import Papers.arxiv_2604_14924.OptimalMartingale

import Papers.arxiv_2604_14924.TimeSpaceIto
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Optimal Wealth Replication and Admissible Feedback Portfolio

Constructs the continuous optimal wealth process `X^*_s` and admissible optimal feedback portfolio
`π^*_s` on `[t₀, T]` and proves exact martingale-duality replication under standard Lean axioms,
corresponding to Eq. (5.16), Eq. (3.9), and Theorem 4.4 in `main.tex` (`arXiv:2604.14924v1`):

1. Construction of the continuous `L²`-martingale `optimalDiscountedWealth`, the continuous optimal
   wealth process `optimalWealthProcess`, and the admissible feedback portfolio `optimalPortfolio`.
2. Pathwise representation `X^*_s = g(s, Y(t₀, x) Z_{t₀, s})` on `[t₀, T)`, terminal replication
   `X^*_T = I(Y(t₀, x) Z_{t₀, T})`, and feedback identity `π^*_s = Π(s, X^*_s)` on `[t₀, T)`.
3. Admissibility of `optimalPortfolio`, Black–Scholes wealth SDE verification
   (`isWealthProcess_optimalWealthProcess`), discounted and pointwise (`L = 0`) domain
   admissibility, and exact attainment of `dualValueFun`.

## Main declarations

* `optimalDiscountedWealth`, `optimalWealthProcess`, `optimalPortfolio`.
* `optimalDiscountedWealth_eq_ae`, `optimalWealthProcess_eq_dualExpectation_ae`,
  `optimalDiscountedWealth_terminal_ae`, `optimalWealthProcess_terminal_ae`,
  `optimalPortfolio_eq_feedback_ae`.
* `isAdmissiblePortfolio_optimalPortfolio`, `isWealthProcess_optimalWealthProcess`,
  `isDiscountedAdmissibleWealth_optimal`, `isPointwiseAdmissibleWealth_optimal_of_L_zero`,
  `integral_realVal_optimalWealthProcess_terminal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory Metric ProbabilityTheory Set
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}

/-! ### Private Predictability and Regularity Helpers -/

private lemma isStronglyPredictable_coe_time_rep (ℱ : Filtration ℝ≥0 mΩ) :
    IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) :=
  (show StronglyAdapted ℱ fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ) from
    fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous fun _ ↦
      NNReal.continuous_coe

private lemma measurable_indicator_open_cont_rep {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {V : Set E} (hV : IsOpen V) {g : E → ℝ}
    (hg : ContinuousOn g V) : Measurable (V.indicator g) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : V.indicator g ⁻¹' U = (V ∩ g ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then Vᶜ else ∅) := by
    ext x; by_cases hx : x ∈ V <;> by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0]
  rw [hpre]
  refine (hg.isOpen_inter_preimage hV hU).measurableSet.union ?_
  split_ifs
  · exact hV.isClosed_compl.measurableSet
  · exact MeasurableSet.empty

private lemma contDiffOn_partial_snd_open_rep {F : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} {n : ℕ}
    (hV : IsOpen V) (hF : ContDiffOn ℝ (n + 1) F V) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv (fun x ↦ F (p.1, x)) p.2) V := by
  refine ((hF.fderivWithin hV.uniqueDiffOn (m := n) (by norm_cast)).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have hd := (hF.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp)
  rw [fderivWithin_of_isOpen hV hp]
  exact (HasFDerivAt.comp_hasDerivAt p.2 hd.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv

private lemma nnvolume_singleton_zero_rep (s : ℝ≥0) : nnvolume ({s} : Set ℝ≥0) = 0 := by
  rw [← Set.Icc_self, TauCeti.nnvolume_Icc, tsub_self]; rfl

private lemma locallyBrownianIntegrable_ite_gt_one_rep (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (t₀ : ℝ≥0) : LocallyBrownianIntegrable ℱ P (fun u (_ : Ω) ↦ if t₀ < u then (1 : ℝ) else 0) := by
  have h1 : LocallyBrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
    (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr stronglyMeasurable_const
  rw [show (fun (u : ℝ≥0) (_ : Ω) ↦ if t₀ < u then (1 : ℝ) else 0) =
      (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) -
        fun (u : ℝ≥0) (_ : Ω) ↦
          if (u : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then (1 : ℝ) else 0 from by
    ext u ω; simp only [Pi.sub_apply, WithTop.coe_le_coe]
    by_cases h : t₀ < u <;> simp [h, not_le_of_gt, not_lt.mp]]
  exact h1.sub (h1.ite_le (isStoppingTime_const ℱ t₀))

private lemma tendsto_ramp_nnreal {t₀ T : ℝ≥0} (ht₀ : t₀ < T) :
    let sn : ℕ → ℝ≥0 := fun n ↦ t₀ + ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) * (T - t₀)
    (∀ n, sn n ∈ Set.Ico t₀ T) ∧ Tendsto sn atTop (𝓝 T) := by
  refine ⟨fun n ↦ ⟨le_self_add, ?_⟩, ?_⟩
  · have hlt1 : (n : ℝ≥0) / ((n : ℝ≥0) + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
    calc t₀ + ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) * (T - t₀)
        < t₀ + 1 * (T - t₀) :=
          add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right hlt1 (tsub_pos_of_lt ht₀))
      _ = T := by rw [one_mul, add_tsub_cancel_of_le ht₀.le]
  · have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [sub_zero] at h1
      refine h1.congr fun n ↦ ?_
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      calc (1 : ℝ) - 1 / ((n : ℝ) + 1) = ((n : ℝ) + 1 - 1) / ((n : ℝ) + 1) := by field_simp
        _ = (n : ℝ) / ((n : ℝ) + 1) := by ring
    rw [← NNReal.tendsto_coe]
    have hcoe : (fun n : ℕ ↦ ((t₀ + ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) * (T - t₀) : ℝ≥0) : ℝ)) =
        fun n : ℕ ↦ (t₀ : ℝ) + ((n : ℝ) / ((n : ℝ) + 1)) * ((T : ℝ) - (t₀ : ℝ)) := by
      ext n; simp [NNReal.coe_sub ht₀.le]
    rw [hcoe]
    have hlim : Tendsto (fun n : ℕ ↦ (t₀ : ℝ) + ((n : ℝ) / ((n : ℝ) + 1)) * ((T : ℝ) - (t₀ : ℝ)))
        atTop (𝓝 ((t₀ : ℝ) + 1 * ((T : ℝ) - (t₀ : ℝ)))) :=
      tendsto_const_nhds.add (hrat.mul tendsto_const_nhds)
    simpa only [one_mul, add_sub_cancel] using hlim

/-! ### Optimal Wealth Process, Admissible Feedback Portfolio & Exact Replication -/

/-- The continuous `L²`-martingale discounted optimal wealth process
`Ñ_s = x + ∫₀^s ψ_u dB^θ_u` starting at `x` at time `t₀`. -/
def optimalDiscountedWealth (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0)
    (t₀ T : ℝ≥0) (x : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  x + (isFilteredPreBrownianReal_projectedBrownian M hW hθ).itoIntegral
    (optimalDiscountedDiff M U W t₀ T x) s ω

/-- Definitional unfolding of `optimalDiscountedWealth`. -/
theorem optimalDiscountedWealth_def (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0)
    (t₀ T : ℝ≥0) (x : ℝ) (s : ℝ≥0) (ω : Ω) :
    optimalDiscountedWealth M U hW hθ t₀ T x s ω =
      x + (isFilteredPreBrownianReal_projectedBrownian M hW hθ).itoIntegral
        (optimalDiscountedDiff M U W t₀ T x) s ω := by rfl

/-- The continuous adapted optimal wealth process `X^*_s`, constant equal to `x` on `[0, t₀]` and
given by `optimalDiscountedWealth / Z_{t₀, s}` for `s > t₀`. -/
def optimalWealthProcess (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0)
    (t₀ T : ℝ≥0) (x : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if s ≤ t₀ then x
  else optimalDiscountedWealth M U hW hθ t₀ T x s ω / pricingRatio M W t₀ s ω

/-- Definitional unfolding of `optimalWealthProcess`. -/
theorem optimalWealthProcess_def (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0)
    (t₀ T : ℝ≥0) (x : ℝ) (s : ℝ≥0) (ω : Ω) :
    optimalWealthProcess M U hW hθ t₀ T x s ω =
      if s ≤ t₀ then x
      else optimalDiscountedWealth M U hW hθ t₀ T x s ω / pricingRatio M W t₀ s ω := by rfl

/-- The optimal portfolio process `π^*_s = Π(s, g(s, Y(t₀, x) Z_{t₀, s}))` on `[t₀, T)` (with
raw-filtration predictable left-sample regularization of `Z_{t₀, s}`). -/
def optimalPortfolio (M : BlackScholesMarket d) (U : ℝ → EReal)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t₀ T : ℝ≥0) (x : ℝ) (s : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  let z := predictablePricingRatio M W t₀ s ω
  if t₀ ≤ s ∧ s < T ∧ 0 < z then
    dualOptimalPortfolio M U (s : ℝ)
      (dualExpectation M U (s : ℝ) (dualMultiplier M U (t₀ : ℝ) x * z))
  else 0

/-- Definitional unfolding of `optimalPortfolio`. -/
theorem optimalPortfolio_def (M : BlackScholesMarket d) (U : ℝ → EReal)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t₀ T : ℝ≥0) (x : ℝ) (s : ℝ≥0) (ω : Ω) :
    optimalPortfolio M U W t₀ T x s ω =
      let z := predictablePricingRatio M W t₀ s ω
      if t₀ ≤ s ∧ s < T ∧ 0 < z then
        dualOptimalPortfolio M U (s : ℝ)
          (dualExpectation M U (s : ℝ) (dualMultiplier M U (t₀ : ℝ) x * z))
      else 0 := by
  rfl

private theorem optimalDiscountedWealth_eq_start_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    ∀ᵐ ω ∂P, ∀ s ≤ t₀, optimalDiscountedWealth M U hW hθ t₀ T x s ω = x := by
  let hB := isFilteredPreBrownianReal_projectedBrownian M hW hθ
  have hcB := ae_continuous_projectedBrownian M hc
  have hbi := brownianIntegrable_optimalDiscountedDiff M hW hc hθ hU hInada hPoly hT ht₀ hx
  have hcut : (fun (s : ℝ≥0) (ω : Ω) ↦ if (s : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then
      optimalDiscountedDiff M U W t₀ T x s ω else 0) = 0 := by
    ext s ω; simp only [Pi.zero_apply, WithTop.coe_le_coe]
    by_cases hs : s ≤ t₀
    · simp only [hs, ↓reduceIte, optimalDiscountedDiff_def, not_lt.mpr hs, false_and]
    · simp only [hs, ↓reduceIte]
  filter_upwards [hB.stoppedProcess_itoIntegral_indist hcB hbi (isStoppingTime_const ℱ t₀),
    hB.itoIntegral_zero_indist hcB] with ω hst h0 s hs
  have h1 := hst s
  rw [hcut, stoppedProcess_eq_of_le (τ := fun _ ↦ (t₀ : WithTop ℝ≥0))
    (WithTop.coe_le_coe.mpr hs)] at h1
  rw [optimalDiscountedWealth_def, h1.trans (h0 s)]; simp

/-- On `[t₀, T)`, `optimalDiscountedWealth` coincides almost surely with
`Z_{t₀, s} g(s, Y(t₀, x) Z_{t₀, s})`. -/
theorem optimalDiscountedWealth_eq_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    ∀ᵐ ω ∂P, ∀ s ∈ Set.Ico t₀ T, optimalDiscountedWealth M U hW hθ t₀ T x s ω =
      pricingRatio M W t₀ s ω *
        dualExpectation M U (s : ℝ) (dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ s ω) := by
  let hB := isFilteredPreBrownianReal_projectedBrownian M hW hθ
  have hcB := ae_continuous_projectedBrownian M hc
  have hbi := brownianIntegrable_optimalDiscountedDiff M hW hc hθ hU hInada hPoly hT ht₀ hx
  let Tk (k : ℕ) : ℝ≥0 := t₀ + ((k : ℝ≥0) / ((k : ℝ≥0) + 1)) * (T - t₀)
  obtain ⟨hTk_mem, hTk_lim⟩ := tendsto_ramp_nnreal ht₀
  have hon_k (k : ℕ) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t₀ (Tk k),
      optimalDiscountedWealth M U hW hθ t₀ T x s ω = pricingRatio M W t₀ s ω *
        dualExpectation M U (s : ℝ) (dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ s ω) := by
    obtain ⟨-, hito, -⟩ := optimalDiscounted_ito_on_Icc M hW hc hθ hU hInada hPoly hT
      (hTk_mem k).1 (hTk_mem k).2 hx
    have hbi_k := hbi.ite_le (isStoppingTime_const ℱ (Tk k))
    filter_upwards [hito, hB.localItoIntegral_eq_itoIntegral_indist hcB hbi_k,
      hB.itoIntegral_ite_le_indist hcB hbi (isStoppingTime_const ℱ (Tk k))]
      with ω hitoω hloc hstop s hs
    have h1 := hitoω s hs
    have h2 := (hloc s).trans (hstop s)
    rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (Tk k : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr hs.2)] at h2
    rw [optimalDiscountedWealth_def, ← h2, ← h1]; ring
  have hcover (s : ℝ≥0) (hs : s ∈ Set.Ico t₀ T) : ∃ k : ℕ, s ≤ Tk k := by
    obtain ⟨k, hk⟩ := (hTk_lim.eventually (Ioi_mem_nhds hs.2)).exists
    exact ⟨k, hk.le⟩
  filter_upwards [ae_all_iff.mpr hon_k] with ω hω s hs
  obtain ⟨k, hk⟩ := hcover s hs
  exact hω k s ⟨hs.1, hk⟩

/-- On `[t₀, T)`, the optimal wealth process satisfies
`X^*_s = g(s, Y(t₀, x) Z_{t₀, s})` (Eq. (5.16)) almost surely simultaneously. -/
theorem optimalWealthProcess_eq_dualExpectation_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    ∀ᵐ ω ∂P, ∀ s ∈ Set.Ico t₀ T, optimalWealthProcess M U hW hθ t₀ T x s ω =
      dualExpectation M U (s : ℝ) (dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ s ω) := by
  have ht₀' : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀)
  filter_upwards [optimalDiscountedWealth_eq_ae M hW hc hθ hU hInada hPoly hT ht₀ hx]
    with ω hω s hs
  rw [optimalWealthProcess_def]
  by_cases hle : s ≤ t₀
  · simp only [hle, ↓reduceIte]
    rw [le_antisymm hle hs.1, pricingRatio_self, mul_one,
      dualExpectation_dualMultiplier M hU hInada hPoly hθ ht₀' hx]
  · simp only [hle, ↓reduceIte]
    rw [hω s hs, mul_div_cancel_left₀ _ (pricingRatio_pos M W t₀ s ω).ne']

/-- Terminal replication of the optimal discounted wealth:
`optimalDiscountedWealth T = Z_{t₀, T} I(Y(t₀, x) Z_{t₀, T})` almost surely. -/
theorem optimalDiscountedWealth_terminal_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    optimalDiscountedWealth M U hW hθ t₀ T x T =ᵐ[P] fun ω ↦
      pricingRatio M W t₀ T ω *
        conjPoint U (dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ T ω) := by
  let hB := isFilteredPreBrownianReal_projectedBrownian M hW hθ
  have hcB := ae_continuous_projectedBrownian M hc
  have hbi := brownianIntegrable_optimalDiscountedDiff M hW hc hθ hU hInada hPoly hT ht₀ hx
  have ht₀' : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀)
  have hy₀ : 0 < dualMultiplier M U (t₀ : ℝ) x := dualMultiplier_pos M hU hInada hPoly hθ ht₀' hx
  let sn (n : ℕ) : ℝ≥0 := t₀ + ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) * (T - t₀)
  obtain ⟨hsn_mem, hsn_lim⟩ := tendsto_ramp_nnreal ht₀
  have hl2 := tendsto_eLpNorm_optimalDiscounted_terminal M hW hc hθ hU hInada hPoly hT ht₀ hy₀
    hsn_mem hsn_lim
  let f (n : ℕ) (ω : Ω) : ℝ := pricingRatio M W t₀ (sn n) ω *
    dualExpectation M U (sn n : ℝ) (dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ (sn n) ω)
  let g (ω : Ω) : ℝ := pricingRatio M W t₀ T ω *
    conjPoint U (dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ T ω)
  have hl2' : Tendsto (fun n ↦ eLpNorm (f n - g) 2 P) atTop (𝓝 0) := by
    refine hl2.congr fun n ↦ ?_
    rw [show (fun ω ↦ pricingRatio M W t₀ T ω *
          conjPoint U (dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ T ω) -
        pricingRatio M W t₀ (sn n) ω * dualExpectation M U (sn n : ℝ)
          (dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ (sn n) ω)) = -(f n - g) by
      ext ω; simp [f, g]]
    exact eLpNorm_neg _ _ _
  obtain ⟨φ, hφ, hae_sub⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (f := f) (g := g) (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
      hl2').exists_seq_tendsto_ae
  filter_upwards [hB.ae_continuous_itoIntegral hcB hbi,
    optimalDiscountedWealth_eq_ae M hW hc hθ hU hInada hPoly hT ht₀ hx, hae_sub]
    with ω hcI hEq hsub
  have hcont_lim : Tendsto (fun k ↦ optimalDiscountedWealth M U hW hθ t₀ T x (sn (φ k)) ω) atTop
      (𝓝 (optimalDiscountedWealth M U hW hθ t₀ T x T ω)) :=
    ((continuous_const.add hcI).tendsto T).comp (hsn_lim.comp hφ.tendsto_atTop)
  have hNT_lim : Tendsto (fun k ↦ optimalDiscountedWealth M U hW hθ t₀ T x (sn (φ k)) ω) atTop
      (𝓝 (g ω)) := hsub.congr fun k ↦ (hEq (sn (φ k)) (hsn_mem (φ k))).symm
  exact tendsto_nhds_unique hcont_lim hNT_lim

/-- Terminal optimal wealth identity `X^*_T = I(Y(t₀, x) Z_{t₀, T})` almost surely. -/
theorem optimalWealthProcess_terminal_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    optimalWealthProcess M U hW hθ t₀ T x T =ᵐ[P] fun ω ↦
      conjPoint U (dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ T ω) := by
  filter_upwards [optimalDiscountedWealth_terminal_ae M hW hc hθ hU hInada hPoly hT ht₀ hx]
    with ω hω
  simp only [optimalWealthProcess_def, ht₀.not_ge, ↓reduceIte]
  rw [hω, mul_div_cancel_left₀ _ (pricingRatio_pos M W t₀ T ω).ne']

/-- Feedback representation `π^*_s = Π(s, X^*_s)` simultaneously for all `s ∈ [t₀, T)` a.s.
(Eq. (3.9)). -/
theorem optimalPortfolio_eq_feedback_ae (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    ∀ᵐ ω ∂P, ∀ s ∈ Set.Ico t₀ T, optimalPortfolio M U W t₀ T x s ω =
      dualOptimalPortfolio M U (s : ℝ) (optimalWealthProcess M U hW hθ t₀ T x s ω) := by
  filter_upwards [predictablePricingRatio_ae_eq_of_ge M hc t₀,
    optimalWealthProcess_eq_dualExpectation_ae M hW hc hθ hU hInada hPoly hT ht₀ hx]
    with ω hZpred hXeq s hs
  simp only [optimalPortfolio_def, hZpred s hs.1, hs.1, hs.2, pricingRatio_pos, and_self,
    ↓reduceIte]
  rw [hXeq s hs]

/-- The optimal feedback portfolio `optimalPortfolio M U W t₀ T x` is admissible
(`IsAdmissiblePortfolio ℱ P`). -/
theorem isAdmissiblePortfolio_optimalPortfolio (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    IsAdmissiblePortfolio ℱ P (optimalPortfolio M U W t₀ T x) := by
  have := hW.isProbabilityMeasure
  let hB := isFilteredPreBrownianReal_projectedBrownian M hW hθ
  have hcB := ae_continuous_projectedBrownian M hc
  have hbi := brownianIntegrable_optimalDiscountedDiff M hW hc hθ hU hInada hPoly hT ht₀ hx
  have ht₀' : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀)
  set y₀ : ℝ := dualMultiplier M U (t₀ : ℝ) x
  have hy₀ : 0 < y₀ := dualMultiplier_pos M hU hInada hPoly hθ ht₀' hx
  have hnorm_ne : ‖M.marketPriceOfRisk‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  rw [isAdmissiblePortfolio_def]
  intro i
  set c_i : ℝ := M.vol.transpose⁻¹.mulVec M.marketPriceOfRisk.ofLp i
  have hcoord_eq (s : ℝ≥0) (z : ℝ) (hs : (s : ℝ) < M.horizon) (hz : 0 < z) :
      dualOptimalPortfolio M U (s : ℝ) (dualExpectation M U (s : ℝ) (y₀ * z)) i =
        -(y₀ * z * deriv (dualExpectation M U (s : ℝ)) (y₀ * z)) * c_i := by
    rw [dualOptimalPortfolio_def,
      dualMultiplier_dualExpectation M hU hInada hPoly hθ hs (mul_pos hy₀ hz)]
    change (M.vol.transpose⁻¹.mulVec
      (-(y₀ * z * deriv (dualExpectation M U (s : ℝ)) (y₀ * z)) • M.marketPriceOfRisk.ofLp)) i = _
    rw [Matrix.mulVec_smul]; simp [c_i]
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ optimalPortfolio M U W t₀ T x s ω i) := by
    let V : Set (ℝ × ℝ) := Set.Iio (T : ℝ) ×ˢ Set.Ioi 0
    have hV : IsOpen V := isOpen_Iio.prod isOpen_Ioi
    let G : ℝ × ℝ → ℝ := fun p ↦ -(y₀ * p.2 * deriv (dualExpectation M U p.1) (y₀ * p.2)) * c_i
    have hg'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (dualExpectation M U p.1) p.2)
        (Set.Iio M.horizon ×ˢ Set.Ioi 0) :=
      (contDiffOn_partial_snd_open_rep (isOpen_Iio.prod isOpen_Ioi)
        (contDiffOn_joint_dualExpectation M hU hInada hPoly hθ)).continuousOn
    have hG_cont : ContinuousOn G V :=
      ((continuousOn_const.mul continuousOn_snd).mul
        (hg'_cont.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn
          (fun p (hp : p ∈ V) ↦ ⟨hT ▸ hp.1, mul_pos hy₀ hp.2⟩))).neg.mul continuousOn_const
    have hVm : Measurable (V.indicator G) := measurable_indicator_open_cont_rep hV hG_cont
    have hAm : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | t₀ ≤ p.1} := by
      have hsub : {p : ℝ≥0 × Ω | t₀ ≤ p.1} =
          (fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)) ⁻¹' Set.Ici (t₀ : ℝ) := by
        ext p; simp
      rw [hsub]
      exact measurableSet_Ici.preimage (isStronglyPredictable_coe_time_rep ℱ).measurable
    have heq : Function.uncurry (fun s ω ↦ optimalPortfolio M U W t₀ T x s ω i) =
        {p : ℝ≥0 × Ω | t₀ ≤ p.1}.indicator
          (fun p : ℝ≥0 × Ω ↦
            V.indicator G ((p.1 : ℝ), predictablePricingRatio M W t₀ p.1 p.2)) := by
      ext ⟨s, ω⟩
      simp only [Function.uncurry, optimalPortfolio_def]
      by_cases hcnd : t₀ ≤ s ∧ s < T ∧ 0 < predictablePricingRatio M W t₀ s ω
      · have hmemA : (s, ω) ∈ {p : ℝ≥0 × Ω | t₀ ≤ p.1} := hcnd.1
        have hmemV : ((s : ℝ), predictablePricingRatio M W t₀ s ω) ∈ V :=
          ⟨NNReal.coe_lt_coe.mpr hcnd.2.1, hcnd.2.2⟩
        simp only [hcnd, indicator_of_mem hmemA, indicator_of_mem hmemV, G]
        exact hcoord_eq s _ (hT ▸ (by exact_mod_cast hcnd.2.1)) hcnd.2.2
      · by_cases hs0 : t₀ ≤ s
        · have hmemA : (s, ω) ∈ {p : ℝ≥0 × Ω | t₀ ≤ p.1} := hs0
          have hnotV : ((s : ℝ), predictablePricingRatio M W t₀ s ω) ∉ V := fun h ↦
            hcnd ⟨hs0, NNReal.coe_lt_coe.mp h.1, h.2⟩
          simp only [hcnd, ↓reduceIte, PiLp.zero_apply, indicator_of_mem hmemA,
            indicator_of_notMem hnotV]
        · have hnotA : (s, ω) ∉ {p : ℝ≥0 × Ω | t₀ ≤ p.1} := hs0
          simp only [hcnd, ↓reduceIte, PiLp.zero_apply, indicator_of_notMem hnotA]
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    change StronglyMeasurable[ℱ.predictable]
      (Function.uncurry fun s ω ↦ optimalPortfolio M U W t₀ T x s ω i)
    rw [heq]
    exact ((hVm.comp ((isStronglyPredictable_coe_time_rep ℱ).measurable.prodMk
      (isStronglyPredictable_predictablePricingRatio M hW t₀).measurable)).indicator
        hAm).stronglyMeasurable
  refine ⟨hpred, ?_⟩
  filter_upwards [hbi.locallyBrownianIntegrable.ae_memLp,
    hB.ae_continuous_itoIntegral hcB hbi, ae_continuous_pricingRatio M hc t₀,
    predictablePricingRatio_ae_eq_of_ge M hc t₀,
    optimalDiscountedWealth_eq_ae M hW hc hθ hU hInada hPoly hT ht₀ hx,
    optimalDiscountedDiff_ae_eq M U hc t₀ T x]
    with ω hψ_lp hcI hcZ hZpred hNeq hψeq S
  have : IsFiniteMeasure ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) := by
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    exact ⟨by simp [TauCeti.nnvolume_Ioc]⟩
  have hcont_Zinv : Continuous (fun s : ℝ≥0 ↦ (pricingRatio M W t₀ s ω)⁻¹) :=
    hcZ.inv₀ fun s ↦ (pricingRatio_pos M W t₀ s ω).ne'
  obtain ⟨CZ, hCZ⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).exists_bound_of_continuousOn
    hcont_Zinv.continuousOn
  have hCZ0 : 0 ≤ CZ := (norm_nonneg _).trans (hCZ 0 ⟨le_rfl, zero_le⟩)
  have hcont_N : Continuous (fun s : ℝ≥0 ↦ optimalDiscountedWealth M U hW hθ t₀ T x s ω) :=
    continuous_const.add hcI
  obtain ⟨CN, hCN⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).exists_bound_of_continuousOn
    hcont_N.continuousOn
  have hCN0 : 0 ≤ CN := (norm_nonneg _).trans (hCN 0 ⟨le_rfl, zero_le⟩)
  have hdom : MemLp (fun s : ℝ≥0 ↦ (|c_i| * CZ) *
      (‖M.marketPriceOfRisk‖⁻¹ * |optimalDiscountedDiff M U W t₀ T x s ω| + CN)) 2
      ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
    (((hψ_lp S).norm.const_mul ‖M.marketPriceOfRisk‖⁻¹).add (memLp_const CN)).const_mul
      (|c_i| * CZ)
  have hsm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ optimalPortfolio M U W t₀ T x s ω i)
      ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
    ((hpred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  refine hdom.mono hsm ?_
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hne_t0 : ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 S)), s ≠ t₀ := by
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
    exact measure_mono_null (fun s hs ↦ by
      simp only [Set.mem_ofPred_eq, not_imp, not_not] at hs; exact hs.2)
      (nnvolume_singleton_zero_rep t₀)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_t0] with s hs hst0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  by_cases hIoo : s ∈ Set.Ioo t₀ T
  · have hZpos : 0 < pricingRatio M W t₀ s ω := pricingRatio_pos M W t₀ s ω
    simp only [optimalPortfolio_def, hZpred s hIoo.1.le, hIoo.1.le, hIoo.2, hZpos, and_self,
      ↓reduceIte]
    rw [hcoord_eq s _ (hT ▸ (by exact_mod_cast hIoo.2)) hZpos]
    have hψs := hψeq s hIoo
    have hNs := hNeq s ⟨hIoo.1.le, hIoo.2⟩
    have halg : -(y₀ * pricingRatio M W t₀ s ω *
          deriv (dualExpectation M U (s : ℝ)) (y₀ * pricingRatio M W t₀ s ω)) =
        (pricingRatio M W t₀ s ω)⁻¹ * (‖M.marketPriceOfRisk‖⁻¹ *
          optimalDiscountedDiff M U W t₀ T x s ω +
          optimalDiscountedWealth M U hW hθ t₀ T x s ω) := by
      rw [hψs, hNs]; dsimp only [y₀]; field_simp [hnorm_ne, hZpos.ne']; ring
    rw [halg, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hZpos)]
    have hZle : (pricingRatio M W t₀ s ω)⁻¹ ≤ CZ := by
      have h1 := hCZ s ⟨zero_le, hs.2⟩
      rwa [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZpos)] at h1
    have hNle : |optimalDiscountedWealth M U hW hθ t₀ T x s ω| ≤ CN := hCN s ⟨zero_le, hs.2⟩
    have htri : |‖M.marketPriceOfRisk‖⁻¹ * optimalDiscountedDiff M U W t₀ T x s ω +
          optimalDiscountedWealth M U hW hθ t₀ T x s ω| ≤
        ‖M.marketPriceOfRisk‖⁻¹ * |optimalDiscountedDiff M U W t₀ T x s ω| + CN :=
      (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]) hNle)
    calc (pricingRatio M W t₀ s ω)⁻¹ *
          |‖M.marketPriceOfRisk‖⁻¹ * optimalDiscountedDiff M U W t₀ T x s ω +
            optimalDiscountedWealth M U hW hθ t₀ T x s ω| * |c_i|
        = |c_i| * (pricingRatio M W t₀ s ω)⁻¹ *
          |‖M.marketPriceOfRisk‖⁻¹ * optimalDiscountedDiff M U W t₀ T x s ω +
            optimalDiscountedWealth M U hW hθ t₀ T x s ω| := by ring
      _ ≤ |c_i| * CZ * (‖M.marketPriceOfRisk‖⁻¹ * |optimalDiscountedDiff M U W t₀ T x s ω| + CN) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hZle (abs_nonneg _)) htri (abs_nonneg _)
            (by positivity)
  · have hnot : ¬ (t₀ ≤ s ∧ s < T ∧ 0 < predictablePricingRatio M W t₀ s ω) := fun h ↦
      hIoo ⟨lt_of_le_of_ne h.1 hst0.symm, h.2.1⟩
    simp only [optimalPortfolio_def, hnot, ↓reduceIte, PiLp.zero_apply, abs_zero]
    positivity

private lemma inv_pricingRatio_sde_indist (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) :
    let Q : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ t₀ then 1 else (pricingRatio M W t₀ s ω)⁻¹
    Adapted ℱ Q ∧ (∀ᵐ ω ∂P, Continuous (fun s ↦ Q s ω)) ∧
      (∀ j : Fin d, LocallyBrownianIntegrable ℱ P
        (fun s ω ↦ if t₀ < s then M.marketPriceOfRisk j * predictableLeftSample Q s ω else 0)) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ if t₀ < s then
        (M.rate + ‖M.marketPriceOfRisk‖ ^ 2) * Q s ω else 0) (Iic T) nnvolume) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, Q t ω = 1 +
        multiLocalItoIntegral hW
          (fun j s ω' ↦ if t₀ < s then M.marketPriceOfRisk j * predictableLeftSample Q s ω' else 0)
          t ω +
        ∫ s in Iic t, (if t₀ < s then (M.rate + ‖M.marketPriceOfRisk‖ ^ 2) * Q s ω else 0)
          ∂nnvolume) := by
  let hB := isFilteredPreBrownianReal_projectedBrownian M hW hθ
  have hcB := ae_continuous_projectedBrownian M hc
  have hnorm_ne : ‖M.marketPriceOfRisk‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  let Q (s : ℝ≥0) (ω : Ω) : ℝ := if s ≤ t₀ then 1 else (pricingRatio M W t₀ s ω)⁻¹
  have hQ_ad : Adapted ℱ Q := fun s ↦ by
    by_cases hs : s ≤ t₀
    · simp only [Q, hs, ↓reduceIte]; exact measurable_const
    · simp only [Q, hs, ↓reduceIte]
      exact (measurable_pricingRatio_filtration M hW (le_of_not_ge hs)).inv
  have hQ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Q s ω) :=
    (ae_continuous_pricingRatio M hc t₀).mono fun ω hcZ ↦
      continuous_if_le continuous_id continuous_const continuousOn_const
        (hcZ.inv₀ fun s ↦ (pricingRatio_pos M W t₀ s ω).ne').continuousOn
        fun s hs ↦ by simp [hs]
  have hQ_loc : LocallyBrownianIntegrable ℱ P (predictableLeftSample Q) :=
    ((locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ (1 : ℝ))).mpr
      stronglyMeasurable_const).mul_continuous_predictable
      (isStronglyPredictable_predictableLeftSample fun t ↦ (hQ_ad t).stronglyMeasurable)
      (hQ_cont.mono fun _ hcQ ↦
        hcQ.congr fun u ↦ (predictableLeftSample_eq_of_continuous hcQ u).symm)
    |> fun h ↦ by simpa only [mul_one] using h
  have hQ_cut_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ if t₀ < s then predictableLeftSample Q s ω else 0) := by
    rw [show (fun (s : ℝ≥0) ω ↦ if t₀ < s then predictableLeftSample Q s ω else 0) =
        predictableLeftSample Q -
          fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then
            predictableLeftSample Q s ω else 0 from by
      ext s ω; simp only [Pi.sub_apply, WithTop.coe_le_coe]
      by_cases h : t₀ < s <;> simp [h, not_le_of_gt, not_lt.mp]]
    exact hQ_loc.sub (hQ_loc.ite_le (isStoppingTime_const ℱ t₀))
  have hσQ_loc (j : Fin d) : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ if t₀ < s then M.marketPriceOfRisk j * predictableLeftSample Q s ω else 0) := by
    rw [show (fun s ω ↦ if t₀ < s then M.marketPriceOfRisk j * predictableLeftSample Q s ω else 0) =
        fun s ω ↦ M.marketPriceOfRisk j *
          (if t₀ < s then predictableLeftSample Q s ω else 0) from by
      ext s ω; split_ifs <;> ring]
    exact hQ_cut_loc.const_mul (M.marketPriceOfRisk j)
  have hbQ_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ if t₀ < s then
      (M.rate + ‖M.marketPriceOfRisk‖ ^ 2) * Q s ω else 0) (Iic T) nnvolume :=
    hQ_cont.mono fun ω hcQ ↦ by
      have h1 : IntegrableOn (fun s ↦ (M.rate + ‖M.marketPriceOfRisk‖ ^ 2) * Q s ω)
          (Iic T) nnvolume := by
        rw [← Set.Icc_bot]; exact (continuous_const.mul hcQ).continuousOn.integrableOn_compact
          isCompact_Icc
      have heq : (fun s : ℝ≥0 ↦
            if t₀ < s then (M.rate + ‖M.marketPriceOfRisk‖ ^ 2) * Q s ω else 0) =
          (Ioi t₀).indicator (fun s ↦ (M.rate + ‖M.marketPriceOfRisk‖ ^ 2) * Q s ω) := by
        ext s; by_cases h : t₀ < s <;> simp [h]
      rw [heq]; exact h1.indicator measurableSet_Ioi
  set α : ℝ := M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2
  set β : ℝ := ‖M.marketPriceOfRisk‖
  let E : ℝ × ℝ → ℝ := fun p ↦ Real.exp (α * (p.1 - (t₀ : ℝ)) + β * p.2)
  have hE_cd : ContDiff ℝ (2 : ℕ) E := Real.contDiff_exp.comp
    ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).add (contDiff_const.mul contDiff_snd))
  have hEt (u v : ℝ) : deriv (fun s ↦ E (s, v)) u = α * E (u, v) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ α * (s - (t₀ : ℝ)) + β * v) α u :=
      ((((hasDerivAt_id u).sub_const (t₀ : ℝ)).const_mul α).add_const (β * v)).congr_deriv (by ring)
    exact (h1.exp.congr_deriv (by dsimp only [E]; ring)).deriv
  have hEv (u v : ℝ) : deriv (fun w ↦ E (u, w)) v = β * E (u, v) := by
    have h1 : HasDerivAt (fun w : ℝ ↦ α * (u - (t₀ : ℝ)) + β * w) β v :=
      (((hasDerivAt_id v).const_mul β).const_add (α * (u - (t₀ : ℝ)))).congr_deriv (by ring)
    exact (h1.exp.congr_deriv (by dsimp only [E]; ring)).deriv
  have hEvv (u v : ℝ) : deriv (fun w ↦ deriv (fun w' ↦ E (u, w')) w) v = β ^ 2 * E (u, v) := by
    rw [show (fun w ↦ deriv (fun w' ↦ E (u, w')) w) = fun w ↦ β * E (u, w) from
      funext fun w ↦ hEv u w]
    have h1 : HasDerivAt (fun w : ℝ ↦ α * (u - (t₀ : ℝ)) + β * w) β v :=
      (((hasDerivAt_id v).const_mul β).const_add (α * (u - (t₀ : ℝ)))).congr_deriv (by ring)
    exact ((h1.exp.const_mul β).congr_deriv (by dsimp only [E]; ring)).deriv
  let XB (s : ℝ≥0) (ω : Ω) : ℝ := projectedBrownian M W s ω - projectedBrownian M W (min s t₀) ω
  have hXB_ad : Adapted ℱ XB := fun s ↦ (hB.adapted s).sub
    ((hB.adapted (min s t₀)).mono (ℱ.mono (min_le_left s t₀)) le_rfl)
  have hXB_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ XB s ω) :=
    hcB.mono fun _ hcω ↦ hcω.sub (hcω.comp (continuous_id.min continuous_const))
  have hσ_loc := locallyBrownianIntegrable_ite_gt_one_rep ℱ P t₀
  have hito := ito_formula_spacetime_contDiff_Icc hB hcB hE_cd ht₀T hXB_ad hXB_cont hσ_loc
    (.of_forall fun _ ↦ integrableOn_zero) (by
      filter_upwards [projectedBrownian_sub_min_sde M hW hc hθ t₀] with ω hω t _
      have h0 : XB 0 ω = 0 := by simp [XB]
      rw [h0, zero_add, integral_zero, add_zero]; exact hω t)
  have hG_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ deriv (fun w ↦ E ((s : ℝ), w)) (predictableLeftSample XB s ω') *
        (if t₀ < s then (1 : ℝ) else 0)) := by
    have hpredE : IsStronglyPredictable ℱ
        (fun s ω' ↦ deriv (fun w ↦ E ((s : ℝ), w)) (predictableLeftSample XB s ω')) := by
      rw [show (fun (s : ℝ≥0) (ω' : Ω) ↦
            deriv (fun w ↦ E ((s : ℝ), w)) (predictableLeftSample XB s ω')) =
          fun (s : ℝ≥0) (ω' : Ω) ↦ β * E ((s : ℝ), predictableLeftSample XB s ω') from by
        ext s ω'; exact hEv (s : ℝ) _]
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (hE_cd.continuous.stronglyMeasurable.comp_measurable
        ((isStronglyPredictable_coe_time_rep ℱ).measurable.prodMk
          (isStronglyPredictable_predictableLeftSample fun t ↦
            (hXB_ad t).stronglyMeasurable).measurable)).const_mul β
    exact hσ_loc.mul_continuous_predictable hpredE (hXB_cont.mono fun ω hcXB ↦ by
      rw [show (fun s : ℝ≥0 ↦ deriv (fun w ↦ E ((s : ℝ), w)) (predictableLeftSample XB s ω)) =
          fun s : ℝ≥0 ↦ β * E ((s : ℝ), XB s ω) from by
        ext s; rw [hEv, predictableLeftSample_eq_of_continuous hcXB s]]
      exact continuous_const.mul (hE_cd.continuous.comp (NNReal.continuous_coe.prodMk hcXB)))
  have hH1d_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ β * (if t₀ < s then predictableLeftSample Q s ω' else 0)) :=
    hQ_cut_loc.const_mul β
  have hcongr := hB.localItoIntegral_congr_indist hcB hG_loc
    hH1d_loc.isStronglyPredictable fun _ ↦ by
    filter_upwards [hXB_cont, hQ_cont] with ω hcXB hcQ
    refine .of_forall fun s ↦ ?_
    rw [hEv, predictableLeftSample_eq_of_continuous hcXB s,
      predictableLeftSample_eq_of_continuous hcQ s]
    by_cases hs : t₀ < s
    · simp only [hs, ↓reduceIte, mul_one]; congr 1
      dsimp only [Q, E, XB, α, β]
      simp only [hs.not_ge, ↓reduceIte, min_eq_right hs.le]
      rw [pricingRatio_eq_exp_projectedBrownian M W hθ t₀ s ω, ← Real.exp_neg]
      congr 1; ring
    · simp [hs]
  have hproj := localItoIntegral_projectedBrownian_indist M hW hc hθ hH1d_loc
  have hproj_eq : (fun i s ω' ↦ (M.marketPriceOfRisk i / ‖M.marketPriceOfRisk‖) *
        (β * (if t₀ < s then predictableLeftSample Q s ω' else 0))) =
      fun j s ω' ↦ if t₀ < s then M.marketPriceOfRisk j * predictableLeftSample Q s ω' else 0 := by
    ext j s ω'; dsimp only [β]
    by_cases hs : t₀ < s
    · simp only [hs, ↓reduceIte]; field_simp [hnorm_ne]
    · simp [hs]
  rw [hproj_eq] at hproj
  have hzero_le : ∀ᵐ ω ∂P, ∀ t ≤ t₀,
      hB.localItoIntegral (fun s ω' ↦ β * (if t₀ < s then predictableLeftSample Q s ω' else 0)) t ω
        = 0 := by
    have hcut : (fun (s : ℝ≥0) (ω' : Ω) ↦ if (s : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then
        β * (if t₀ < s then predictableLeftSample Q s ω' else 0) else 0) = 0 := by
      ext s ω'; simp only [Pi.zero_apply, WithTop.coe_le_coe]
      by_cases hs : s ≤ t₀ <;> simp [hs, not_lt_of_ge]
    filter_upwards [hB.stoppedProcess_localItoIntegral_indist hcB hH1d_loc
        (isStoppingTime_const ℱ t₀), hB.localItoIntegral_zero_indist hcB] with ω hst h0 t ht
    have h1 := hst t
    rw [hcut, stoppedProcess_eq_of_le (τ := fun _ ↦ (t₀ : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr ht)] at h1
    exact h1.trans (h0 t)
  refine ⟨hQ_ad, hQ_cont, hσQ_loc, hbQ_int, ?_⟩
  filter_upwards [hito, hcongr, hproj, hzero_le, hbQ_int] with ω hitoω hcgω hprω hzω hbω t ht
  by_cases htt₀ : t ≤ t₀
  · have hint0 : ∫ s in Iic t, (if t₀ < s then (M.rate + ‖M.marketPriceOfRisk‖ ^ 2) * Q s ω else 0)
        ∂nnvolume = 0 := by
      rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        simp [not_lt.mpr ((mem_Iic.mp hs).trans htt₀)], integral_zero]
    rw [← hprω t, hzω t htt₀, hint0, add_zero, add_zero]; simp [htt₀]
  · have hlt : t₀ < t := lt_of_not_ge htt₀
    have hpt := hitoω t hlt.le ht
    have hEt_eq : E ((t : ℝ), XB t ω) = Q t ω := by
      dsimp only [Q, E, XB, α, β]
      simp only [htt₀, ↓reduceIte, min_eq_right hlt.le]
      rw [pricingRatio_eq_exp_projectedBrownian M W hθ t₀ t ω, ← Real.exp_neg]
      congr 1; ring
    have hEt0 : E ((t₀ : ℝ), XB t₀ ω) = 1 := by simp [E, XB]
    have hIic_eq : ∫ s in Iic t,
          (if t₀ < s then (M.rate + ‖M.marketPriceOfRisk‖ ^ 2) * Q s ω else 0) ∂nnvolume =
        ∫ s in Ioc t₀ t, (deriv (fun u ↦ E (u, XB s ω)) (s : ℝ) +
          deriv (fun w ↦ E ((s : ℝ), w)) (XB s ω) * (0 : ℝ) +
          (1 / 2) * deriv (fun w ↦ deriv (fun w' ↦ E ((s : ℝ), w')) w) (XB s ω) *
            (if t₀ < s then (1 : ℝ) else 0) ^ 2) ∂nnvolume := by
      rw [← Iic_union_Ioc_eq_Iic hlt.le,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (hbω.mono_set (Iic_subset_Iic.mpr ht₀T))
          (hbω.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr ht))),
        show ∫ s in Iic t₀, (if t₀ < s then (M.rate + ‖M.marketPriceOfRisk‖ ^ 2) * Q s ω else 0)
            ∂nnvolume = 0 by
          rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
            simp [not_lt.mpr (mem_Iic.mp hs)], integral_zero],
        zero_add]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hEs : E ((s : ℝ), XB s ω) = Q s ω := by
        dsimp only [Q, E, XB, α, β]
        simp only [hs.1.not_ge, ↓reduceIte, min_eq_right hs.1.le]
        rw [pricingRatio_eq_exp_projectedBrownian M W hθ t₀ s ω, ← Real.exp_neg]
        congr 1; ring
      simp only [hs.1, ↓reduceIte]
      rw [hEt, hEvv, hEs]; dsimp only [α, β]; ring
    rw [hEt_eq, hEt0, hcgω t, hcgω t₀, hzω t₀ le_rfl, sub_zero, hprω t, ← hIic_eq] at hpt
    linarith

/-- The optimal wealth process `optimalWealthProcess` satisfies the Black–Scholes wealth SDE
(Eq. (2.1)) on `[t₀, T]` driven by the admissible feedback portfolio
`optimalPortfolio`. -/
theorem isWealthProcess_optimalWealthProcess (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    IsWealthProcess M hW t₀ T x (optimalPortfolio M U W t₀ T x)
      (optimalWealthProcess M U hW hθ t₀ T x) := by
  have := hW.isProbabilityMeasure
  let hB := isFilteredPreBrownianReal_projectedBrownian M hW hθ
  have hcB := ae_continuous_projectedBrownian M hc
  have hnorm_ne : ‖M.marketPriceOfRisk‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  have ht₀' : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀)
  set y₀ : ℝ := dualMultiplier M U (t₀ : ℝ) x
  have hy₀ : 0 < y₀ := dualMultiplier_pos M hU hInada hPoly hθ ht₀' hx
  have hbi := brownianIntegrable_optimalDiscountedDiff M hW hc hθ hU hInada hPoly hT ht₀ hx
  have hπ_adm := isAdmissiblePortfolio_optimalPortfolio M hW hc hθ hU hInada hPoly hT ht₀ hx
  let Ntilde := optimalDiscountedWealth M U hW hθ t₀ T x
  let Xstar := optimalWealthProcess M U hW hθ t₀ T x
  let πstar := optimalPortfolio M U W t₀ T x
  let Q (s : ℝ≥0) (ω : Ω) : ℝ := if s ≤ t₀ then 1 else (pricingRatio M W t₀ s ω)⁻¹
  have hN_ad : Adapted ℱ Ntilde := fun s ↦ measurable_const.add
    (((hB.isStronglyPredictable_itoIntegral hcB hbi).stronglyAdapted s).measurable)
  have hN_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Ntilde s ω) :=
    (hB.ae_continuous_itoIntegral hcB hbi).mono fun _ h ↦ continuous_const.add h
  have hX_ad : Adapted ℱ Xstar := fun s ↦ by
    by_cases hs : s ≤ t₀
    · rw [show Xstar s = fun _ ↦ x from funext fun ω ↦ by
        simp only [Xstar, optimalWealthProcess_def, hs, ↓reduceIte]]
      exact measurable_const
    · rw [show Xstar s = fun ω ↦ Ntilde s ω / pricingRatio M W t₀ s ω from funext fun ω ↦ by
        simp only [Xstar, optimalWealthProcess_def, hs, ↓reduceIte]; rfl]
      exact (hN_ad s).div (measurable_pricingRatio_filtration M hW (le_of_not_ge hs))
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Xstar s ω) := by
    filter_upwards [hN_cont, ae_continuous_pricingRatio M hc t₀,
      optimalDiscountedWealth_eq_start_ae M hW hc hθ hU hInada hPoly hT ht₀ hx]
      with ω hcN hcZ h0
    exact continuous_if_le continuous_id continuous_const continuousOn_const
      (hcN.div hcZ fun s ↦ (pricingRatio_pos M W t₀ s ω).ne').continuousOn
      fun s hs ↦ by simp [hs, h0 t₀ le_rfl]
  refine ⟨hπ_adm, hX_ad, hX_cont, ?_⟩
  obtain ⟨hQ_ad, hQ_cont, hσQ_loc, hbQ_int, hQ_sde⟩ :=
    inv_pricingRatio_sde_indist M hW hc hθ ht₀.le
  let σN (j : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ :=
    (M.marketPriceOfRisk j / ‖M.marketPriceOfRisk‖) * optimalDiscountedDiff M U W t₀ T x s ω
  have hσN_loc (j : Fin d) : LocallyBrownianIntegrable ℱ P (σN j) :=
    (hbi.const_mul (M.marketPriceOfRisk j / ‖M.marketPriceOfRisk‖)).locallyBrownianIntegrable
  have hN_sde : ∀ᵐ ω ∂P, ∀ t ≤ T, Ntilde t ω = Ntilde 0 ω +
      multiLocalItoIntegral hW σN t ω + ∫ s in Iic t, (0 : ℝ) ∂nnvolume := by
    filter_upwards [hB.localItoIntegral_eq_itoIntegral_indist hcB hbi,
      localItoIntegral_projectedBrownian_indist M hW hc hθ hbi.locallyBrownianIntegrable,
      optimalDiscountedWealth_eq_start_ae M hW hc hθ hU hInada hPoly hT ht₀ hx]
      with ω hloc hpr h0 t _
    dsimp only [Ntilde]
    rw [integral_zero, add_zero, h0 0 zero_le, ← hpr t, hloc t]; rfl
  let σQ (j : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if t₀ < s then M.marketPriceOfRisk j * predictableLeftSample Q s ω else 0
  let bQ (s : ℝ≥0) (ω : Ω) : ℝ := if t₀ < s then (M.rate + ‖M.marketPriceOfRisk‖ ^ 2) * Q s ω else 0
  have hprod := multi_ito_product_rule hW hc hN_ad hN_cont hQ_ad hQ_cont hσN_loc hσQ_loc
    (.of_forall fun _ ↦ integrableOn_zero) hbQ_int hN_sde (by
      filter_upwards [hQ_sde] with ω hω t ht
      simp only [zero_le, ↓reduceIte]; exact hω t ht)
  let σprod (j : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ :=
    predictableLeftSample Ntilde s ω * σQ j s ω + predictableLeftSample Q s ω * σN j s ω
  have hσprod_loc (j : Fin d) : LocallyBrownianIntegrable ℱ P (σprod j) :=
    ((hσQ_loc j).mul_continuous_predictable
      (isStronglyPredictable_predictableLeftSample fun t ↦ (hN_ad t).stronglyMeasurable)
      (hN_cont.mono fun _ hcN ↦
        hcN.congr fun u ↦ (predictableLeftSample_eq_of_continuous hcN u).symm)).add
      ((hσN_loc j).mul_continuous_predictable
        (isStronglyPredictable_predictableLeftSample fun t ↦ (hQ_ad t).stronglyMeasurable)
        (hQ_cont.mono fun _ hcQ ↦
          hcQ.congr fun u ↦ (predictableLeftSample_eq_of_continuous (X := Q) hcQ u).symm))
  have hσ_wealth_eq (s : ℝ≥0) (ω : Ω) (hs : s ∈ Set.Ioo t₀ T)
      (hZp : predictablePricingRatio M W t₀ s ω = pricingRatio M W t₀ s ω) :
      ∀ j : Fin d, wealthDiffusion M πstar j s ω =
        -M.marketPriceOfRisk j * (y₀ * pricingRatio M W t₀ s ω *
          deriv (dualExpectation M U (s : ℝ)) (y₀ * pricingRatio M W t₀ s ω)) := by
    intro j
    have hsH : (s : ℝ) < M.horizon := hT ▸ (by exact_mod_cast hs.2)
    have hZpos : 0 < pricingRatio M W t₀ s ω := pricingRatio_pos M W t₀ s ω
    simp only [wealthDiffusion_apply, πstar, optimalPortfolio_def, hZp, hs.1.le, hs.2, hZpos,
      and_self, ↓reduceIte]
    rw [dualOptimalPortfolio_def,
      dualMultiplier_dualExpectation M hU hInada hPoly hθ hsH (mul_pos hy₀ hZpos)]
    change (M.vol.transpose.mulVec (M.vol.transpose⁻¹.mulVec
      (-(y₀ * pricingRatio M W t₀ s ω *
        deriv (dualExpectation M U (s : ℝ)) (y₀ * pricingRatio M W t₀ s ω)) •
          M.marketPriceOfRisk.ofLp))) j = _
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact M.isUnit_det_vol),
      Matrix.one_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hcongr (j : Fin d) := (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_congr_indist
    (hc j) ((hσprod_loc j).ite_le (isStoppingTime_const ℱ T))
    (hπ_adm.locallyBrownianIntegrable_wealthDiffusion M j).isStronglyPredictable fun S ↦ by
      filter_upwards [hN_cont, hQ_cont, predictablePricingRatio_ae_eq_of_ge M hc t₀,
        optimalDiscountedWealth_eq_ae M hW hc hθ hU hInada hPoly hT ht₀ hx,
        optimalDiscountedDiff_ae_eq M U hc t₀ T x]
        with ω hcN hcQ hZpred hNeq hψeq
      have hneT : ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 S)), s ≠ T := by
        rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
        exact measure_mono_null (fun s hs ↦ by
          simp only [Set.mem_ofPred_eq, not_imp, not_not] at hs; exact hs.2)
          (nnvolume_singleton_zero_rep T)
      have hne_t0 : ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 S)), s ≠ t₀ := by
        rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
        exact measure_mono_null (fun s hs ↦ by
          simp only [Set.mem_ofPred_eq, not_imp, not_not] at hs; exact hs.2)
          (nnvolume_singleton_zero_rep t₀)
      filter_upwards [hneT, hne_t0] with s hsT hst0
      simp only [WithTop.coe_le_coe]
      by_cases h1 : s ≤ T
      · simp only [h1, ↓reduceIte]
        have hsLT : s < T := lt_of_le_of_ne h1 hsT
        by_cases h2 : t₀ < s
        · have hsIoo : s ∈ Set.Ioo t₀ T := ⟨h2, hsLT⟩
          have hZpos : 0 < pricingRatio M W t₀ s ω := pricingRatio_pos M W t₀ s ω
          dsimp only [σprod, σQ, σN]
          rw [predictableLeftSample_eq_of_continuous hcN s,
            predictableLeftSample_eq_of_continuous hcQ s]
          simp only [h2, ↓reduceIte]
          dsimp only [Ntilde]
          rw [show Q s ω = (pricingRatio M W t₀ s ω)⁻¹ by simp [Q, h2.not_ge],
            hNeq s ⟨h2.le, hsLT⟩, hψeq s hsIoo, hσ_wealth_eq s ω hsIoo (hZpred s h2.le) j]
          dsimp only [y₀]; field_simp [hnorm_ne, hZpos.ne']; ring
        · have hnot_le : ¬ t₀ ≤ s := fun h ↦ h2 (lt_of_le_of_ne h hst0.symm)
          dsimp only [σprod, σQ, σN, πstar]
          simp only [h2, ↓reduceIte, mul_zero, zero_add, optimalDiscountedDiff_def, false_and,
            wealthDiffusion_apply, optimalPortfolio_def, hnot_le]
          simp
      · simp only [h1, ↓reduceIte, wealthDiffusion_apply, optimalPortfolio_def]
        have hnot : ¬ (t₀ ≤ s ∧ s < T ∧ 0 < predictablePricingRatio M W t₀ s ω) := fun h ↦
          h1 h.2.1.le
        simp [hnot]
  have hπ_zero_t0 : ∀ᵐ ω ∂P, multiLocalItoIntegral hW (wealthDiffusion M πstar) t₀ ω = 0 := by
    have hcoord (j : Fin d) :
        (hW.coord_isFilteredPreBrownianReal j).localItoIntegral (wealthDiffusion M πstar j) t₀
          =ᵐ[P] 0 := by
      let f_strict : ℝ≥0 → Ω → ℝ := fun s ω ↦ if t₀ < s then wealthDiffusion M πstar j s ω else 0
      have hAm : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | t₀ < p.1} := by
        have hsub : {p : ℝ≥0 × Ω | t₀ < p.1} =
            (fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)) ⁻¹' Set.Ioi (t₀ : ℝ) := by
          ext p; simp
        rw [hsub]
        exact measurableSet_Ioi.preimage (isStronglyPredictable_coe_time_rep ℱ).measurable
      have hf_loc : LocallyBrownianIntegrable ℱ P f_strict := by
        have heq : f_strict = fun s ω ↦
            {p : ℝ≥0 × Ω | t₀ < p.1}.indicator
              (Function.uncurry (wealthDiffusion M πstar j)) (s, ω) := by
          ext s ω; simp [f_strict, Set.indicator]
        rw [heq]
        exact (hπ_adm.locallyBrownianIntegrable_wealthDiffusion M j).indicator hAm
      have hf_zero :
          (hW.coord_isFilteredPreBrownianReal j).localItoIntegral f_strict t₀ =ᵐ[P] 0 := by
        filter_upwards [(hW.coord_isFilteredPreBrownianReal j).localItoIntegral_eq_zero_on_event_ae
          (hc j) hf_loc t₀] with ω hω
        exact hω fun s hs ↦ by simp [f_strict, not_lt.mpr hs.2]
      have hf_congr := (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_congr_indist
        (hc j) (hπ_adm.locallyBrownianIntegrable_wealthDiffusion M j) hf_loc.isStronglyPredictable
        fun S ↦ by
          refine .of_forall fun ω ↦ ?_
          have hne_t0 : ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 S)), s ≠ t₀ := by
            rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
            exact measure_mono_null (fun s hs ↦ by
              simp only [Set.mem_ofPred_eq, not_imp, not_not] at hs; exact hs.2)
              (nnvolume_singleton_zero_rep t₀)
          filter_upwards [hne_t0] with s hst0
          by_cases hlt : t₀ < s
          · simp [f_strict, hlt, πstar]
          · have hnot_le : ¬ t₀ ≤ s := fun h ↦ hlt (lt_of_le_of_ne h hst0.symm)
            simp [f_strict, hlt, wealthDiffusion_apply, πstar, optimalPortfolio_def, hnot_le]
      filter_upwards [hf_congr, hf_zero] with ω h1 h2
      exact (h1 t₀).trans h2
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    rw [multiLocalItoIntegral_apply]; exact Finset.sum_eq_zero fun j _ ↦ hω j
  filter_upwards [hprod, hW.stoppedProcess_multiLocalItoIntegral_indist hc hσprod_loc
      (isStoppingTime_const ℱ T), ae_all_iff.mpr hcongr, hπ_zero_t0,
    optimalDiscountedWealth_eq_start_ae M hW hc hθ hU hInada hPoly hT ht₀ hx,
    optimalDiscountedWealth_eq_ae M hW hc hθ hU hInada hPoly hT ht₀ hx,
    optimalDiscountedDiff_ae_eq M U hc t₀ T x,
    predictablePricingRatio_ae_eq_of_ge M hc t₀, hQ_cont]
    with ω hprodω hstopω hcgω hπ0 hN0 hNeq hψeq hZpred hcQ s hs
  have hpt := hprodω s hs.2
  have hXs : Xstar s ω = Ntilde s ω * Q s ω := by
    dsimp only [Xstar, Ntilde, Q]; rw [optimalWealthProcess_def]
    by_cases hle : s ≤ t₀
    · simp only [hle, ↓reduceIte, mul_one]; exact (hN0 s hle).symm
    · simp only [hle, ↓reduceIte, div_eq_mul_inv]
  have hX0 : Ntilde 0 ω * Q 0 ω = x := by dsimp only [Ntilde, Q]; rw [hN0 0 zero_le]; simp
  have hstoch : multiLocalItoIntegral hW σprod s ω =
      multiLocalItoIntegral hW (wealthDiffusion M πstar) s ω -
        multiLocalItoIntegral hW (wealthDiffusion M πstar) t₀ ω := by
    rw [hπ0, sub_zero]
    have hs1 := hstopω s
    rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr hs.2)] at hs1
    rw [hs1]; simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hcgω j s
  have hdrift : ∫ u in Iic s, (Ntilde u ω * bQ u ω + Q u ω * (0 : ℝ) +
        ∑ j : Fin d, σN j u ω * σQ j u ω) ∂nnvolume =
      ∫ u in Ioc t₀ s, wealthDrift M (Xstar u ω) (πstar u ω) ∂nnvolume := by
    have hsplit_zero : ∀ u ∈ Iic t₀,
        Ntilde u ω * bQ u ω + Q u ω * (0 : ℝ) + ∑ j : Fin d, σN j u ω * σQ j u ω = 0 :=
      fun u hu ↦ by simp [bQ, σQ, not_lt.mpr (mem_Iic.mp hu)]
    have hIic_Ioc : ∫ u in Iic s, (Ntilde u ω * bQ u ω + Q u ω * (0 : ℝ) +
          ∑ j : Fin d, σN j u ω * σQ j u ω) ∂nnvolume =
        ∫ u in Ioc t₀ s, (Ntilde u ω * bQ u ω + Q u ω * (0 : ℝ) +
          ∑ j : Fin d, σN j u ω * σQ j u ω) ∂nnvolume := by
      have hcut_eq : (Iic s).indicator (fun u ↦ Ntilde u ω * bQ u ω + Q u ω * (0 : ℝ) +
            ∑ j : Fin d, σN j u ω * σQ j u ω) =
          (Ioc t₀ s).indicator (fun u ↦ Ntilde u ω * bQ u ω + Q u ω * (0 : ℝ) +
            ∑ j : Fin d, σN j u ω * σQ j u ω) := by
        ext u; by_cases hu1 : u ≤ s
        · by_cases hu2 : t₀ < u
          · rw [indicator_of_mem (mem_Iic.mpr hu1), indicator_of_mem (mem_Ioc.mpr ⟨hu2, hu1⟩)]
          · rw [indicator_of_mem (mem_Iic.mpr hu1),
              indicator_of_notMem (fun h ↦ hu2 (mem_Ioc.mp h).1),
              hsplit_zero u (le_of_not_gt hu2)]
        · rw [indicator_of_notMem (fun h ↦ hu1 (mem_Iic.mp h)),
            indicator_of_notMem (fun h ↦ hu1 (mem_Ioc.mp h).2)]
      rw [← integral_indicator measurableSet_Iic, hcut_eq, integral_indicator measurableSet_Ioc]
    rw [hIic_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hneT : ∀ᵐ u ∂nnvolume, u ≠ T := by
      rw [ae_iff]
      exact measure_mono_null (fun u hu ↦ by simpa using hu) (nnvolume_singleton_zero_rep T)
    filter_upwards [hneT] with u huT hu
    have huIoo : u ∈ Set.Ioo t₀ T := ⟨hu.1, lt_of_le_of_ne (hu.2.trans hs.2) huT⟩
    have hZpos : 0 < pricingRatio M W t₀ u ω := pricingRatio_pos M W t₀ u ω
    have hXu : Xstar u ω = dualExpectation M U (u : ℝ) (y₀ * pricingRatio M W t₀ u ω) := by
      dsimp only [Xstar]; simp only [optimalWealthProcess_def, hu.1.not_ge, ↓reduceIte]
      rw [hNeq u ⟨hu.1.le, huIoo.2⟩, mul_div_cancel_left₀ _ hZpos.ne']
    have hnormθ : ∑ j : Fin d, M.marketPriceOfRisk j ^ 2 = ‖M.marketPriceOfRisk‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [wealthDrift_eq_rate_add_marketPriceOfRisk, hXu]
    have hrhs_sum : ∑ j : Fin d, M.marketPriceOfRisk j * M.vol.transpose.mulVec (πstar u ω).ofLp j =
        -‖M.marketPriceOfRisk‖ ^ 2 * (y₀ * pricingRatio M W t₀ u ω *
          deriv (dualExpectation M U (u : ℝ)) (y₀ * pricingRatio M W t₀ u ω)) := by
      have hterm (j : Fin d) : M.marketPriceOfRisk j * M.vol.transpose.mulVec (πstar u ω).ofLp j =
          -(M.marketPriceOfRisk j ^ 2) * (y₀ * pricingRatio M W t₀ u ω *
            deriv (dualExpectation M U (u : ℝ)) (y₀ * pricingRatio M W t₀ u ω)) := by
        rw [← wealthDiffusion_apply M πstar j u ω, hσ_wealth_eq u ω huIoo (hZpred u hu.1.le) j]
        ring
      simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib, hnormθ]
    have hlhs_sum : ∑ j : Fin d, σN j u ω * σQ j u ω =
        -‖M.marketPriceOfRisk‖ ^ 2 *
          (dualExpectation M U (u : ℝ) (y₀ * pricingRatio M W t₀ u ω) +
            y₀ * pricingRatio M W t₀ u ω *
              deriv (dualExpectation M U (u : ℝ)) (y₀ * pricingRatio M W t₀ u ω)) := by
      have hterm (j : Fin d) : σN j u ω * σQ j u ω =
          -(M.marketPriceOfRisk j ^ 2) *
            (dualExpectation M U (u : ℝ) (y₀ * pricingRatio M W t₀ u ω) +
              y₀ * pricingRatio M W t₀ u ω *
                deriv (dualExpectation M U (u : ℝ)) (y₀ * pricingRatio M W t₀ u ω)) := by
        dsimp only [σN, σQ]
        simp only [hu.1, ↓reduceIte]
        rw [predictableLeftSample_eq_of_continuous hcQ u,
          show Q u ω = (pricingRatio M W t₀ u ω)⁻¹ by simp [Q, hu.1.not_ge], hψeq u huIoo]
        dsimp only [y₀]; field_simp [hnorm_ne, hZpos.ne']
      simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib, hnormθ]
    rw [hrhs_sum, hlhs_sum, mul_zero, add_zero]
    dsimp only [bQ, Ntilde]
    simp only [hu.1, ↓reduceIte]
    rw [hNeq u ⟨hu.1.le, huIoo.2⟩,
      show Q u ω = (pricingRatio M W t₀ u ω)⁻¹ by simp [Q, hu.1.not_ge]]
    dsimp only [y₀]; field_simp [hZpos.ne']; ring
  rw [← hXs, hX0, hstoch, hdrift] at hpt
  linarith

/-- The optimal pair `(optimalPortfolio, optimalWealthProcess)` is discounted-admissible
(`IsDiscountedAdmissibleWealth`) for every admissible utility `U` and every `x ∈ discountedDom`. -/
theorem isDiscountedAdmissibleWealth_optimal (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    IsDiscountedAdmissibleWealth M U hW t₀ T x (optimalPortfolio M U W t₀ T x)
      (optimalWealthProcess M U hW hθ t₀ T x) := by
  have ht₀' : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀)
  have hy₀ : 0 < dualMultiplier M U (t₀ : ℝ) x := dualMultiplier_pos M hU hInada hPoly hθ ht₀' hx
  rw [isDiscountedAdmissibleWealth_def]
  refine ⟨isWealthProcess_optimalWealthProcess M hW hc hθ hU hInada hPoly hT ht₀ hx, ?_⟩
  filter_upwards [optimalWealthProcess_eq_dualExpectation_ae M hW hc hθ hU hInada hPoly hT ht₀ hx,
    optimalWealthProcess_terminal_ae M hW hc hθ hU hInada hPoly hT ht₀ hx] with ω hIco hTerm s hs
  rcases lt_or_eq_of_le hs.2 with hlt | hsT
  · rw [hIco s ⟨hs.1, hlt⟩]
    have hsH : (s : ℝ) < M.horizon := hT ▸ (by exact_mod_cast hlt)
    have hmem : dualExpectation M U (s : ℝ)
          (dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ s ω) ∈
        discountedDom L M (s : ℝ) := by
      rw [← image_dualExpectation_Ioi M hU hInada hPoly hθ hsH]
      exact ⟨_, mul_pos hy₀ (pricingRatio_pos M W t₀ s ω), rfl⟩
    rw [mem_discountedDom_iff] at hmem
    refine hU.Ioi_subset_effDom ?_
    have hmul := mul_lt_mul_of_pos_left hmem (Real.exp_pos (M.rate * ((T : ℝ) - (s : ℝ))))
    have hexp : Real.exp (M.rate * ((T : ℝ) - (s : ℝ))) *
        (L * Real.exp (-M.rate * (M.horizon - (s : ℝ)))) = L := by
      rw [hT, mul_left_comm, ← Real.exp_add]; simp
    simpa only [Set.mem_Ioi, hexp] using hmul
  · rw [hsT, hTerm, sub_self, mul_zero, Real.exp_zero, one_mul]
    exact conjPoint_mem_effDom hU hInada (mul_pos hy₀ (pricingRatio_pos M W t₀ T ω))

/-- When `L = 0`, the optimal pair `(optimalPortfolio, optimalWealthProcess)` is pointwise
admissible (`IsPointwiseAdmissibleWealth`). -/
theorem isPointwiseAdmissibleWealth_optimal_of_L_zero (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom 0 M (t₀ : ℝ)) :
    IsPointwiseAdmissibleWealth M U hW t₀ T x (optimalPortfolio M U W t₀ T x)
      (optimalWealthProcess M U hW hθ t₀ T x) :=
  (isDiscountedAdmissibleWealth_iff_pointwise_of_L_zero M hU hW t₀ T x _ _).mp
    (isDiscountedAdmissibleWealth_optimal M hW hc hθ hU hInada hPoly hT ht₀ hx)

/-- Exact attainment of the dual value function by the optimal wealth process:
`U(X^*_T)` is `P`-integrable and `𝔼[U(X^*_T)] = dualValueFun M U t₀ x`. -/
theorem integral_realVal_optimalWealthProcess_terminal (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    Integrable (fun ω ↦ realVal U (optimalWealthProcess M U hW hθ t₀ T x T ω)) P ∧
      ∫ ω, realVal U (optimalWealthProcess M U hW hθ t₀ T x T ω) ∂P =
        dualValueFun M U (t₀ : ℝ) x := by
  have ht₀' : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀)
  have hy₀ : 0 < dualMultiplier M U (t₀ : ℝ) x := dualMultiplier_pos M hU hInada hPoly hθ ht₀' hx
  have hhae : (fun ω ↦ realVal U (optimalWealthProcess M U hW hθ t₀ T x T ω)) =ᵐ[P] fun ω ↦
      realVal U (conjPoint U (dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ T ω)) :=
    (optimalWealthProcess_terminal_ae M hW hc hθ hU hInada hPoly hT ht₀ hx).fun_comp (realVal U)
  refine ⟨(integrable_realVal_conjPoint_pricingRatio M hW hU hInada hPoly ht₀.le hy₀).congr
      hhae.symm, ?_⟩
  rw [integral_congr_ae hhae,
    integral_realVal_conjPoint_eq_expectedRealVal M hW hθ hU hInada hT ht₀ hy₀,
    expectedRealVal_eq_expectedConcaveEnv M hU hInada (t₀ : ℝ) hy₀, dualValueFun_def]

attribute [nolint defsWithUnderscore]
  optimalDiscountedWealth optimalWealthProcess optimalPortfolio

end Papers.arxiv_2604_14924
