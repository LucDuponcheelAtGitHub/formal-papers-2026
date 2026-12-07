module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Verreault, "Almost sure upper bound
   for sums of random multiplicative functions and critical chaos", arXiv:2608.21354 (v2),
   https://arxiv.org/abs/2608.21354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21354.ClockSmoothing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.PSeries

/-!
# Stopped Critical-Chaos Energy, Optional Sampling, and Concave Doob Maximal Bound

This module develops the stopped prime-filtration infrastructure for Section 4
(`main.tex:1070-1225`) of William Verreault, *"Almost sure upper bound for sums of random
multiplicative functions and critical chaos"* (`arXiv:2608.21354v2`), under standard Lean axioms:

* Elementary factorial, subadditive `rpow`, and sub-`σ`-algebra `lintegral` pull-out helpers;
* Uniform Euler-product mean-square bound `eulerMeanSq_le_univ_mul_log` (`C_f(y) ≤ C₀ log y` for all
  `y ≥ 2` with an absolute constant `C₀ > 0` independent of `(Ω, μ, f)`);
* Integer-cutoff stopping time `stoppedCutoffNat` (`σ_a`), general optional sampling
  `optional_sampling_nat` across `(primeSigma f (M : ℝ))`, stopped terminal energy bound
  `stopped_terminal_partial_sum_le` (`eq:stopped-terminal-energy`), and the concave Doob maximal
  tail bound `stopped_criticalEnergy_tail_le` (`main.tex:1216-1221`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_21354

/-! ### Elementary analytic inequalities and sub-`σ`-algebra `lintegral` pull-out -/

/-- Elementary Stirling-type lower bound `m^m ≤ e^m m!` for all `m : ℕ`. -/
theorem pow_self_le_exp_pow_mul_factorial (m : ℕ) :
    (m : ℝ) ^ m ≤ (Real.exp 1) ^ m * (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [Real.one_le_exp zero_le_one]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have h1 : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (m : ℝ))]
      have hpow_e : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
        calc (1 + 1 / (m : ℝ)) ^ m
            ≤ (Real.exp (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
          _ = Real.exp 1 := by
              rw [← Real.exp_nat_mul, mul_one_div_cancel hm_pos.ne']
      have hsplit : ((m + 1 : ℕ) : ℝ) ^ (m + 1) =
          ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ m * (1 + 1 / (m : ℝ)) ^ m := by
        have hmul : ((m + 1 : ℕ) : ℝ) = (m : ℝ) * (1 + 1 / (m : ℝ)) := by
          field_simp [hm_pos.ne']; push_cast; ring
        calc ((m + 1 : ℕ) : ℝ) ^ (m + 1)
            = ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ m := pow_succ' _ _
          _ = ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * (1 + 1 / (m : ℝ))) ^ m := by rw [← hmul]
          _ = ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ m * (1 + 1 / (m : ℝ)) ^ m := by
              rw [mul_pow, mul_assoc]
      rw [hsplit, Nat.factorial_succ, Nat.cast_mul]
      calc ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ m * (1 + 1 / (m : ℝ)) ^ m
          ≤ ((m + 1 : ℕ) : ℝ) * ((Real.exp 1) ^ m * (m.factorial : ℝ)) * Real.exp 1 := by
            have hstep1 := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (m + 1))
            exact mul_le_mul hstep1 hpow_e (by positivity) (by positivity)
        _ = (Real.exp 1) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by
            rw [pow_succ]; ring

private lemma rpow_add_le_add_rpow {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (u + v) ^ q ≤ u ^ q + v ^ q := by
  set S := u + v
  have hS_pos : 0 < S := by dsimp [S]; linarith
  have huS : u / S ≤ (u / S) ^ q := by
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [zero_div, Real.zero_rpow hq0.ne']
    · have hle1 : u / S ≤ 1 := (div_le_one hS_pos).mpr (by dsimp [S]; linarith)
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hu_pos hS_pos) hle1 hq1
  have hvS : v / S ≤ (v / S) ^ q := by
    have hle1 : v / S ≤ 1 := (div_le_one hS_pos).mpr (by dsimp [S]; linarith)
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hv hS_pos) hle1 hq1
  have hsum1 : 1 ≤ (u / S) ^ q + (v / S) ^ q := by
    have h1 : u / S + v / S = 1 := by dsimp [S]; field_simp [hS_pos.ne']
    linarith
  have hSq_pos : 0 < S ^ q := Real.rpow_pos_of_pos hS_pos q
  have hmul := mul_le_mul_of_nonneg_right hsum1 hSq_pos.le
  rw [one_mul, add_mul, Real.div_rpow hu hS_pos.le, Real.div_rpow hv.le hS_pos.le,
    div_mul_cancel₀ _ hSq_pos.ne', div_mul_cancel₀ _ hSq_pos.ne'] at hmul
  exact hmul

private lemma weighted_concave_rpow_le {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (hq0 : 0 < q) (hq1 : q < 1) :
    u ^ q ≤ q * v ^ (q - 1) * u + (1 - q) * v ^ q := by
  have hdiv_nn : 0 ≤ u / v := div_nonneg hu hv.le
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hq0.le (sub_nonneg.mpr hq1.le)
    hdiv_nn zero_le_one (by ring)
  have h1 : (u / v) ^ q ≤ q * (u / v) + (1 - q) := by simpa using hamgm
  have hvq_pos : 0 < v ^ q := Real.rpow_pos_of_pos hv q
  have h2 := mul_le_mul_of_nonneg_right h1 hvq_pos.le
  rw [Real.div_rpow hu hv.le, div_mul_cancel₀ _ hvq_pos.ne', add_mul] at h2
  refine h2.trans_eq ?_
  congr 1
  have hv_pow : v⁻¹ * v ^ q = v ^ (q - 1) := by
    rw [← Real.rpow_neg_one v, ← Real.rpow_add hv]
    congr 1; ring
  calc q * (u / v) * v ^ q = q * (v⁻¹ * v ^ q) * u := by ring
    _ = q * v ^ (q - 1) * u := by rw [hv_pow]

/-- Exponential power-series identity in `ℝ≥0∞` for nonnegative real arguments `x ≥ 0`. -/
theorem exp_ennreal_eq_tsum {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (Real.exp x) = ∑' m : ℕ, ENNReal.ofReal (x ^ m / (m.factorial : ℝ)) := by
  have hexp_eq : Real.exp x = ∑' m : ℕ, x ^ m / (m.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsumm : Summable (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) := by
    by_contra hns
    have h0 := tsum_eq_zero_of_not_summable hns
    linarith [Real.exp_pos x, hexp_eq]
  rw [hexp_eq, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsumm]

/-- Commuting `Finset.sup'` with squaring for nonnegative families. -/
theorem sup'_sq_eq_sq_sup'_of_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {g : ι → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i) :
    (s.sup' hs g) ^ 2 = s.sup' hs (fun i ↦ g i ^ 2) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat hst ih =>
    simp only [Finset.sup'_cons hst]
    have ha0 : 0 ≤ g a := hg a (Finset.mem_cons_self a t)
    have ht0 : 0 ≤ t.sup' hst g :=
      (hg hst.choose (Finset.mem_cons_of_mem hst.choose_spec)).trans
        (Finset.le_sup' g hst.choose_spec)
    rw [← ih (fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))]
    rcases le_total (g a) (t.sup' hst g) with hle | hge
    · rw [max_eq_right hle, max_eq_right (pow_le_pow_left₀ ha0 hle 2)]
    · rw [max_eq_left hge, max_eq_left (pow_le_pow_left₀ ht0 hge 2)]

/-- Sub-`σ`-algebra measurability of a finite `sup'`. -/
theorem measurable_sup'_sub {Ω ι : Type*} {m : MeasurableSpace Ω}
    (s : Finset ι) (hs : s.Nonempty) {F : ι → Ω → ℝ}
    (hF : ∀ i ∈ s, @Measurable Ω ℝ m _ (F i)) :
    @Measurable Ω ℝ m _ (fun ω ↦ s.sup' hs (fun i ↦ F i ω)) := by
  let _ : MeasurableSpace Ω := m
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sup'_singleton]
    exact hF a (Finset.mem_singleton_self a)
  | cons a t hat hst ih =>
    simp only [Finset.sup'_cons hst]
    exact (hF a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi))

/-- Sub-`σ`-algebra measurability of a pointwise convergent `tsum`. -/
theorem measurable_tsum_sub {Ω : Type*} {m : MeasurableSpace Ω}
    (c : ℝ) {g : ℕ → Ω → ℝ} (hg : ∀ k, @Measurable Ω ℝ m _ (g k))
    (hsum : ∀ ω, Summable (fun k ↦ g k ω)) :
    @Measurable Ω ℝ m _ (fun ω ↦ c * ∑' k : ℕ, g k ω) := by
  let _ : MeasurableSpace Ω := m
  refine Measurable.const_mul ?_ c
  exact measurable_of_tendsto_metrizable
    (fun N ↦ Finset.measurable_sum _ fun k _ ↦ hg k)
    (tendsto_pi_nhds.mpr fun ω ↦ (hsum ω).hasSum.tendsto_sum_nat)

/-- Sub-`σ`-algebra measurability of `ω ↦ ‖g ω‖ ^ 2`. -/
theorem measurable_norm_sq_sub {Ω : Type*} {m : MeasurableSpace Ω} {g : Ω → ℂ}
    (hg : @Measurable Ω ℂ m _ g) :
    @Measurable Ω ℝ m _ (fun ω ↦ ‖g ω‖ ^ 2) := by
  let _ : MeasurableSpace Ω := m
  exact hg.norm.pow_const 2

/-- Sub-`σ`-algebra measurability of `ω ↦ g ω / c`. -/
theorem measurable_div_const_sub {Ω : Type*} {m : MeasurableSpace Ω} {g : Ω → ℝ}
    (hg : @Measurable Ω ℝ m _ g) (c : ℝ) :
    @Measurable Ω ℝ m _ (fun ω ↦ g ω / c) := by
  let _ : MeasurableSpace Ω := m
  exact hg.div_const c

/-- Sub-`σ`-algebra measurability of `s.indicator g`. -/
theorem measurable_indicator_sub {Ω E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace E] [Zero E] {s : Set Ω} {g : Ω → E}
    (hs : MeasurableSet[m] s) (hg : @Measurable Ω E m _ g) :
    @Measurable Ω E m _ (s.indicator g) := by
  let _ : MeasurableSpace Ω := m
  exact hg.indicator hs

/-- Sub-`σ`-algebra measurability of `{ω | g ω ≤ a}`. -/
theorem measurableSet_le_const_sub {Ω : Type*} {m : MeasurableSpace Ω}
    {g : Ω → ℝ} (hg : @Measurable Ω ℝ m _ g) (a : ℝ) :
    MeasurableSet[m] {ω | g ω ≤ a} := by
  let _ : MeasurableSpace Ω := m
  exact measurableSet_le hg measurable_const

private lemma measurableSet_biInter_sub {Ω ι : Type*} {m : MeasurableSpace Ω}
    (s : Finset ι) {t : ι → Set Ω} (ht : ∀ i ∈ s, MeasurableSet[m] (t i)) :
    MeasurableSet[m] (⋂ i ∈ s, t i) := by
  let _ : MeasurableSpace Ω := m
  exact Finset.measurableSet_biInter s ht

private lemma measurable_ennreal_add_rpow_sub {Ω : Type*} {m : MeasurableSpace Ω}
    {g : Ω → ℝ} (hg : @Measurable Ω ℝ m _ g) (ε p : ℝ) :
    @Measurable Ω ℝ≥0∞ m _ (fun ω ↦ ENNReal.ofReal ((g ω + ε) ^ p)) := by
  let _ : MeasurableSpace Ω := m
  exact ENNReal.measurable_ofReal.comp ((hg.add_const ε).pow_const p)

private lemma measurable_add_ind_sub {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {a b c : Ω → E} {s : Set Ω}
    (ha : @Measurable Ω E m _ a) (hb : @Measurable Ω E m _ b) (hc : @Measurable Ω E m _ c)
    (hs : MeasurableSet[m] s) :
    @Measurable Ω E m _ (a + s.indicator (b - c)) := by
  let _ : MeasurableSpace Ω := m
  exact ha.add ((hb.sub hc).indicator hs)

private lemma measurable_simpleFunc_sub {Ω β : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace β] (φ : @MeasureTheory.SimpleFunc Ω m β) :
    @Measurable Ω β m _ (fun ω ↦ φ ω) := by
  let _ : MeasurableSpace Ω := m
  exact φ.measurable

private lemma lintegral_simpleFunc_mul_le {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) {μ : @Measure Ω mΩ}
    {F H : Ω → ℝ≥0∞} (hF : @Measurable Ω ℝ≥0∞ mΩ _ F) (hH : @Measurable Ω ℝ≥0∞ mΩ _ H)
    (hset : ∀ A : Set Ω, MeasurableSet[m] A →
      (∫⁻ ω in A, F ω ∂μ) ≤ ∫⁻ ω in A, H ω ∂μ)
    (φ : @MeasureTheory.SimpleFunc Ω m ℝ≥0∞) :
    (∫⁻ ω, φ ω * F ω ∂μ) ≤ ∫⁻ ω, φ ω * H ω ∂μ := by
  refine @MeasureTheory.SimpleFunc.induction Ω ℝ≥0∞ m _
    (fun ψ ↦ (∫⁻ ω, ψ ω * F ω ∂μ) ≤ ∫⁻ ω, ψ ω * H ω ∂μ) ?_ ?_ φ
  · intro c s hs
    have hs_mΩ : @MeasurableSet Ω mΩ s := hm s hs
    have hpw_eq : ∀ (K : Ω → ℝ≥0∞) (ω : Ω),
        (@MeasureTheory.SimpleFunc.piecewise Ω ℝ≥0∞ m s hs
          (@MeasureTheory.SimpleFunc.const Ω ℝ≥0∞ m c)
          (@MeasureTheory.SimpleFunc.const Ω ℝ≥0∞ m 0)) ω * K ω =
        s.indicator (fun ω' ↦ c * K ω') ω := fun K ω ↦ by
      classical
      by_cases hω : ω ∈ s
      · simp [MeasureTheory.SimpleFunc.piecewise_apply, hω]
      · simp [MeasureTheory.SimpleFunc.piecewise_apply, hω]
    simp_rw [hpw_eq]
    rw [lintegral_indicator hs_mΩ, lintegral_indicator hs_mΩ,
      lintegral_const_mul c hF, lintegral_const_mul c hH]
    exact mul_le_mul_right (hset s hs) c
  · intro φ₁ φ₂ _ ih₁ ih₂
    have hm₁ : @Measurable Ω ℝ≥0∞ mΩ _ (fun ω ↦ φ₁ ω) :=
      (measurable_simpleFunc_sub φ₁).mono hm le_rfl
    have hm₁F : @Measurable Ω ℝ≥0∞ mΩ _ (fun ω ↦ φ₁ ω * F ω) := hm₁.mul hF
    have hm₁H : @Measurable Ω ℝ≥0∞ mΩ _ (fun ω ↦ φ₁ ω * H ω) := hm₁.mul hH
    have hadd_F : (fun ω ↦ (φ₁ + φ₂) ω * F ω) = fun ω ↦ φ₁ ω * F ω + φ₂ ω * F ω :=
      funext fun ω ↦ add_mul (φ₁ ω) (φ₂ ω) (F ω)
    have hadd_H : (fun ω ↦ (φ₁ + φ₂) ω * H ω) = fun ω ↦ φ₁ ω * H ω + φ₂ ω * H ω :=
      funext fun ω ↦ add_mul (φ₁ ω) (φ₂ ω) (H ω)
    rw [hadd_F, hadd_H, lintegral_add_left hm₁F, lintegral_add_left hm₁H]
    exact add_le_add ih₁ ih₂

/-- Sub-`σ`-algebra `lintegral` comparison: if `∫⁻_A F ≤ ∫⁻_A H` for every `m`-measurable set `A`,
then `∫⁻ G * F ≤ ∫⁻ G * H` for every `m`-measurable `G : Ω → ℝ≥0∞`. -/
theorem lintegral_mul_le_of_setLIntegral_le {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) {μ : @Measure Ω mΩ}
    {F G H : Ω → ℝ≥0∞} (hF : @Measurable Ω ℝ≥0∞ mΩ _ F) (hH : @Measurable Ω ℝ≥0∞ mΩ _ H)
    (hG : @Measurable Ω ℝ≥0∞ m _ G)
    (hset : ∀ A : Set Ω, MeasurableSet[m] A → ∫⁻ ω in A, F ω ∂μ ≤ ∫⁻ ω in A, H ω ∂μ) :
    ∫⁻ ω, G ω * F ω ∂μ ≤ ∫⁻ ω, G ω * H ω ∂μ := by
  let approx : ℕ → @MeasureTheory.SimpleFunc Ω m ℝ≥0∞ := @MeasureTheory.SimpleFunc.eapprox Ω m G
  have hmono_approx : Monotone approx := @MeasureTheory.SimpleFunc.monotone_eapprox Ω m G
  have hiSup_G : ∀ ω, (⨆ n : ℕ, approx n ω) = G ω :=
    @MeasureTheory.SimpleFunc.iSup_eapprox_apply Ω m G hG
  have hmeas_n : ∀ n : ℕ, @Measurable Ω ℝ≥0∞ mΩ _ (fun ω ↦ approx n ω) := fun n ↦
    (measurable_simpleFunc_sub (approx n)).mono hm le_rfl
  have hlhs : (∫⁻ ω, G ω * F ω ∂μ) = ⨆ n : ℕ, ∫⁻ ω, approx n ω * F ω ∂μ := by
    have hfun : (fun ω ↦ G ω * F ω) = fun ω ↦ ⨆ n : ℕ, approx n ω * F ω :=
      funext fun ω ↦ by rw [← ENNReal.iSup_mul, hiSup_G ω]
    rw [hfun]
    exact lintegral_iSup (fun n ↦ (hmeas_n n).mul hF)
      (fun _ _ hij ω ↦ mul_le_mul_left (hmono_approx hij ω) _)
  have hrhs : (∫⁻ ω, G ω * H ω ∂μ) = ⨆ n : ℕ, ∫⁻ ω, approx n ω * H ω ∂μ := by
    have hfun : (fun ω ↦ G ω * H ω) = fun ω ↦ ⨆ n : ℕ, approx n ω * H ω :=
      funext fun ω ↦ by rw [← ENNReal.iSup_mul, hiSup_G ω]
    rw [hfun]
    exact lintegral_iSup (fun n ↦ (hmeas_n n).mul hH)
      (fun _ _ hij ω ↦ mul_le_mul_left (hmono_approx hij ω) _)
  rw [hlhs, hrhs]
  exact iSup_mono fun n ↦ lintegral_simpleFunc_mul_le hm hF hH hset (approx n)

/-! ### Uniform Euler-product bound and integer-step reductions -/

/-- Universal upper bound `C_f(y) ≤ C₀ log y` for all `y ≥ 2` and any Steinhaus or Rademacher RMF
`f`, with `C₀ > 0` independent of `(Ω, μ, f, y)`. -/
theorem eulerMeanSq_le_univ_mul_log :
    ∃ C_cf : ℝ, 0 < C_cf ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ},
        RandomMultiplicative.IsRandomMultiplicative μ f →
        ∀ ⦃y : ℝ⦄, 2 ≤ y → RandomMultiplicative.eulerMeanSq μ f y ≤ C_cf * Real.log y := by
  obtain ⟨_, _, C₁, _, hprod1⟩ := lemma_arithmetic_prod_one_add_inv
  obtain ⟨_, _, C₂, _, hprod2⟩ := lemma_arithmetic_prod_inv_one_sub_inv
  refine ⟨max (max C₁ C₂) 4, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    fun {Ω} _ {μ f} hf y hy2 ↦ ?_⟩
  have hy1 : 1 ≤ y := by linarith
  by_cases hy3 : 3 ≤ y
  · have hlog_nn : 0 ≤ Real.log y := (Real.log_pos (by linarith)).le
    rcases RandomMultiplicative.isRandomMultiplicative_iff.mp hf with hS | hR
    · rw [hS.eulerMeanSq_eq_prod hy1]
      exact (hprod2 y hy3).2.trans
        (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_left _ _)) hlog_nn)
    · rw [hR.eulerMeanSq_eq_prod hy1]
      exact (hprod1 y hy3).2.trans
        (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_left _ _)) hlog_nn)
  · push Not at hy3
    have hfl2 : ⌊y⌋₊ = 2 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; exact hy2, by norm_num; exact hy3⟩
    have hp2 : Nat.primesLE 2 = {2} := by decide
    have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log y :=
      hlog2_gt.trans (Real.log_le_log (by norm_num) hy2)
    have hCf_le2 : RandomMultiplicative.eulerMeanSq μ f y ≤ 2 := by
      rcases RandomMultiplicative.isRandomMultiplicative_iff.mp hf with hS | hR
      · rw [hS.eulerMeanSq_eq_prod hy1, hfl2, hp2, Finset.prod_singleton]; norm_num
      · rw [hR.eulerMeanSq_eq_prod hy1, hfl2, hp2, Finset.prod_singleton]; norm_num
    have h4_le : (4 : ℝ) ≤ max (max C₁ C₂) 4 := le_max_right _ _
    have hlog_nn : 0 ≤ Real.log y := by linarith
    calc RandomMultiplicative.eulerMeanSq μ f y
        ≤ 2 := hCf_le2
      _ ≤ 4 * Real.log y := by linarith
      _ ≤ max (max C₁ C₂) 4 * Real.log y := mul_le_mul_of_nonneg_right h4_le hlog_nn

/-- Floor invariance of `primeSigma f y` for `y ≥ 0`. -/
theorem primeSigma_eq_floor {Ω : Type*} (f : ℕ → Ω → ℂ) {y : ℝ} (hy : 0 ≤ y) :
    RandomMultiplicative.primeSigma f y = RandomMultiplicative.primeSigma f (⌊y⌋₊ : ℝ) := by
  symm
  refine RandomMultiplicative.primeSigma_eq_of_no_prime f (Nat.floor_le hy) fun p _ hlt ↦ ?_
  have hp_gt : ⌊y⌋₊ < p := Nat.cast_lt.mp hlt
  exact (Nat.lt_floor_add_one y).trans_le (by exact_mod_cast (show ⌊y⌋₊ + 1 ≤ p by omega))

/-- Integer-interval `sup'` formula for `layerSupNormSq` when `1 ≤ y_prev ≤ y_curr`. -/
theorem layerSupNormSq_eq_sup'_Icc_floor {Ω : Type*} (f : ℕ → Ω → ℂ)
    {y_prev y_curr : ℝ} (hy1 : 1 ≤ y_prev) (hle : y_prev ≤ y_curr) (z : ℝ) (ω : Ω) :
    layerSupNormSq f y_prev y_curr z ω =
      (Finset.Icc ⌊y_prev⌋₊ ⌊y_curr⌋₊).sup' (Finset.nonempty_Icc.mpr (Nat.floor_mono hle))
        (fun M : ℕ ↦ ‖RandomMultiplicative.smoothSum f z (M : ℝ) ω‖ ^ 2) := by
  rw [layerSupNormSq_eq_sup'_jumpCutoffs f hy1 hle z ω]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun v hv ↦ ?_
    have hv_mem := mem_Icc_of_mem_layerJumpCutoffs (by linarith) hle hv
    have hv_nn : 0 ≤ v := by linarith [hv_mem.1]
    have hfl_mem : ⌊v⌋₊ ∈ Finset.Icc ⌊y_prev⌋₊ ⌊y_curr⌋₊ :=
      Finset.mem_Icc.mpr ⟨Nat.floor_mono hv_mem.1, Nat.floor_mono hv_mem.2⟩
    rw [RandomMultiplicative.smoothSum_eq_floor_right f z hv_nn ω]
    exact Finset.le_sup' (fun M : ℕ ↦ ‖RandomMultiplicative.smoothSum f z (M : ℝ) ω‖ ^ 2) hfl_mem
  · refine Finset.sup'_le _ _ fun M hM ↦ ?_
    rw [← layerSupNormSq_eq_sup'_jumpCutoffs f hy1 hle z ω]
    rcases Finset.mem_Icc.mp hM with ⟨hM_lo, hM_hi⟩
    rcases eq_or_lt_of_le hM_lo with h_eq | h_gt
    · rw [← h_eq, ← RandomMultiplicative.smoothSum_eq_floor_right f z (by linarith) ω]
      exact norm_smoothSum_sq_le_layerSupNormSq f hy1 ⟨le_rfl, hle⟩ z ω
    · have hM_mem : (M : ℝ) ∈ Set.Icc y_prev y_curr := by
        refine ⟨?_, (Nat.le_floor_iff (by linarith)).mp hM_hi⟩
        have hlt1 : y_prev < (⌊y_prev⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y_prev
        have hle_M : (⌊y_prev⌋₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h_gt
        exact (hlt1.trans_le hle_M).le
      exact norm_smoothSum_sq_le_layerSupNormSq f hy1 hM_mem z ω

/-! ### Stopping time `stoppedCutoffNat`, optional sampling, and terminal energy bound -/

/-- Base event `𝓑_a = {Z_{N₀} ≤ a}`. -/
@[expose] def baseGoodEvent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : ℕ → Ω → ℂ)
    (N₀ : ℕ) (a : ℝ) : Set Ω :=
  {ω | RandomMultiplicative.criticalEnergy μ f (N₀ : ℝ) ω ≤ a}

/-- Finite set of integer cutoffs in `(N₀, N_J]` where `Z_M > a`. -/
@[expose] def hitCutoffsNat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : ℕ → Ω → ℂ)
    (N₀ N_J : ℕ) (a : ℝ) (ω : Ω) : Finset ℕ :=
  by
    classical
    exact (Finset.Ioc N₀ N_J).filter fun M ↦
      a < RandomMultiplicative.criticalEnergy μ f (M : ℝ) ω

/-- Stopping time `σ_a` in `[N₀, N_J]` (`main.tex:1071-1074`). -/
@[expose] def stoppedCutoffNat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : ℕ → Ω → ℂ)
    (N₀ N_J : ℕ) (a : ℝ) (ω : Ω) : ℕ :=
  by
    classical
    exact if RandomMultiplicative.criticalEnergy μ f (N₀ : ℝ) ω ≤ a then
      if hne : (hitCutoffsNat μ f N₀ N_J a ω).Nonempty then
        (hitCutoffsNat μ f N₀ N_J a ω).min' hne
      else N_J
    else N₀

/-- Range bounds `N₀ ≤ σ_a(ω) ≤ N_J`. -/
theorem stoppedCutoffNat_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : ℕ → Ω → ℂ)
    {N₀ N_J : ℕ} (hN : N₀ ≤ N_J) (a : ℝ) (ω : Ω) :
    N₀ ≤ stoppedCutoffNat μ f N₀ N_J a ω ∧ stoppedCutoffNat μ f N₀ N_J a ω ≤ N_J := by
  classical
  dsimp only [stoppedCutoffNat]
  split_ifs with h0 hne
  · have hmem := Finset.min'_mem (hitCutoffsNat μ f N₀ N_J a ω) hne
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1 with ⟨hgt, hle⟩
    exact ⟨hgt.le, hle⟩
  · exact ⟨hN, le_rfl⟩
  · exact ⟨le_rfl, hN⟩

private lemma le_stoppedCutoffNat_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℂ) {N₀ N_J M : ℕ} (hN₀ : N₀ ≤ M) (hMJ : M < N_J) (a : ℝ) (ω : Ω) :
    M + 1 ≤ stoppedCutoffNat μ f N₀ N_J a ω ↔
      ∀ r ∈ Finset.Icc N₀ M, RandomMultiplicative.criticalEnergy μ f (r : ℝ) ω ≤ a := by
  classical
  constructor
  · intro hle r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr0, hrM⟩
    dsimp only [stoppedCutoffNat] at hle
    by_cases hbase : RandomMultiplicative.criticalEnergy μ f (N₀ : ℝ) ω ≤ a
    · simp only [hbase, ↓reduceIte] at hle
      rcases eq_or_lt_of_le hr0 with rfl | hgt
      · exact hbase
      · by_contra hgt_a
        push Not at hgt_a
        have hr_hit : r ∈ hitCutoffsNat μ f N₀ N_J a ω :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, by omega⟩, hgt_a⟩
        have hne : (hitCutoffsNat μ f N₀ N_J a ω).Nonempty := ⟨r, hr_hit⟩
        simp only [hne, ↓reduceDIte] at hle
        have hmin_le : (hitCutoffsNat μ f N₀ N_J a ω).min' hne ≤ r := Finset.min'_le _ r hr_hit
        omega
    · simp only [hbase, ↓reduceIte] at hle
      omega
  · intro hall
    have hbase : RandomMultiplicative.criticalEnergy μ f (N₀ : ℝ) ω ≤ a :=
      hall N₀ (Finset.mem_Icc.mpr ⟨le_rfl, hN₀⟩)
    dsimp only [stoppedCutoffNat]
    simp only [hbase, ↓reduceIte]
    split_ifs with hne
    · have hmem := Finset.min'_mem (hitCutoffsNat μ f N₀ N_J a ω) hne
      rcases Finset.mem_filter.mp hmem with ⟨hIoc, hgt_a⟩
      have hgt0 : N₀ < (hitCutoffsNat μ f N₀ N_J a ω).min' hne := (Finset.mem_Ioc.mp hIoc).1
      by_contra hlt
      have h_in : (hitCutoffsNat μ f N₀ N_J a ω).min' hne ∈ Finset.Icc N₀ M :=
        Finset.mem_Icc.mpr ⟨hgt0.le, by omega⟩
      linarith [hall _ h_in]
    · omega

/-- Stopping-time measurability `{M + 1 ≤ σ_a} ∈ primeSigma f M` for `M ≥ N₀ ≥ 2`. -/
theorem measurableSet_succ_le_stoppedCutoffNat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {N₀ N_J M : ℕ} (hN₀2 : 2 ≤ N₀) (hN : N₀ ≤ N_J) (hN₀M : N₀ ≤ M) (a : ℝ) :
    MeasurableSet[RandomMultiplicative.primeSigma f (M : ℝ)]
      {ω | M + 1 ≤ stoppedCutoffNat μ f N₀ N_J a ω} := by
  by_cases hMJ : M < N_J
  · have heq : {ω | M + 1 ≤ stoppedCutoffNat μ f N₀ N_J a ω} =
        ⋂ r ∈ Finset.Icc N₀ M, {ω | RandomMultiplicative.criticalEnergy μ f (r : ℝ) ω ≤ a} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, le_stoppedCutoffNat_iff μ f hN₀M hMJ a ω]
    rw [heq]
    refine measurableSet_biInter_sub (Finset.Icc N₀ M) fun r hr ↦ ?_
    rcases Finset.mem_Icc.mp hr with ⟨_, hrM⟩
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have hm_r : Measurable[RandomMultiplicative.primeSigma f (M : ℝ)]
        (RandomMultiplicative.criticalEnergy μ f (r : ℝ)) :=
      (hf.measurable_criticalEnergy_primeSigma hr1).mono
        (RandomMultiplicative.primeSigma_mono f (Nat.cast_le.mpr hrM)) le_rfl
    exact measurableSet_le_const_sub hm_r a
  · have hemp : {ω | M + 1 ≤ stoppedCutoffNat μ f N₀ N_J a ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hb := (stoppedCutoffNat_bounds μ f hN a ω).2
      omega
    rw [hemp]
    exact @MeasurableSet.empty Ω (RandomMultiplicative.primeSigma f (M : ℝ))

private lemma stopped_criticalEnergy_le_six_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {N₀ N_J M : ℕ} (hN₀2 : 2 ≤ N₀) (hN : N₀ ≤ N_J) (hM0 : N₀ ≤ M)
    {a : ℝ} {ω : Ω} (hω : ω ∈ baseGoodEvent μ f N₀ a) :
    RandomMultiplicative.criticalEnergy μ f ((min M (stoppedCutoffNat μ f N₀ N_J a ω) : ℕ) : ℝ) ω ≤
      6 * a := by
  classical
  have hbase : RandomMultiplicative.criticalEnergy μ f (N₀ : ℝ) ω ≤ a := hω
  have ha0 : 0 ≤ a := (RandomMultiplicative.criticalEnergy_nonneg μ f (N₀ : ℝ) ω).trans hbase
  by_cases hlt : M < stoppedCutoffNat μ f N₀ N_J a ω
  · rw [Nat.min_eq_left hlt.le]
    rcases eq_or_lt_of_le hM0 with rfl | _
    · linarith
    · have hb := (stoppedCutoffNat_bounds μ f hN a ω).2
      have hMJ : M < N_J := lt_of_lt_of_le hlt hb
      have hall := (le_stoppedCutoffNat_iff μ f hM0 hMJ a ω).mp hlt
      have hle_a := hall M (Finset.mem_Icc.mpr ⟨hM0, le_rfl⟩)
      linarith
  · push Not at hlt
    rw [Nat.min_eq_right hlt]
    dsimp only [stoppedCutoffNat]
    simp only [hbase, ↓reduceIte]
    split_ifs with hne
    · set p := (hitCutoffsNat μ f N₀ N_J a ω).min' hne
      have hp_mem : p ∈ hitCutoffsNat μ f N₀ N_J a ω := Finset.min'_mem _ hne
      rcases Finset.mem_filter.mp hp_mem with ⟨hp_Ioc, hp_gt_a⟩
      rcases Finset.mem_Ioc.mp hp_Ioc with ⟨hp_gt0, hp_leJ⟩
      have hpred_le_a : RandomMultiplicative.criticalEnergy μ f ((p - 1 : ℕ) : ℝ) ω ≤ a := by
        by_cases hpred_eq : p - 1 = N₀
        · rwa [hpred_eq]
        · have hpred_Ioc : p - 1 ∈ Finset.Ioc N₀ N_J := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          by_contra hgt
          push Not at hgt
          have hmem' : p - 1 ∈ hitCutoffsNat μ f N₀ N_J a ω :=
            Finset.mem_filter.mpr ⟨hpred_Ioc, hgt⟩
          have hmin_le : p ≤ p - 1 := Finset.min'_le _ (p - 1) hmem'
          omega
      have hp_prime : p.Prime := by
        by_contra hnp
        have hno : ∀ q : ℕ, q.Prime → ((p - 1 : ℕ) : ℝ) < (q : ℝ) → (p : ℝ) < (q : ℝ) := by
          intro q hq hq_gt
          have hq_nat : p - 1 < q := Nat.cast_lt.mp hq_gt
          have hne_pq : q ≠ p := fun hc ↦ hnp (hc ▸ hq)
          exact_mod_cast (show p < q by omega)
        have heq_Z := hf.criticalEnergy_eq_of_no_prime
          (by exact_mod_cast (show 1 ≤ p - 1 by omega))
          (by exact_mod_cast (show p - 1 ≤ p by omega)) hno ω
        linarith
      calc RandomMultiplicative.criticalEnergy μ f (p : ℝ) ω
          ≤ 6 * RandomMultiplicative.criticalEnergy μ f ((p - 1 : ℕ) : ℝ) ω :=
            hf.criticalEnergy_prime_le_mul_pred hp_prime ω
        _ ≤ 6 * a := mul_le_mul_of_nonneg_left hpred_le_a (by norm_num)
    · by_cases hNJ0 : N_J = N₀
      · rw [hNJ0]; linarith
      · have hNJ_Ioc : N_J ∈ Finset.Ioc N₀ N_J := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
        have hle_a : RandomMultiplicative.criticalEnergy μ f (N_J : ℝ) ω ≤ a := by
          by_contra hgt
          push Not at hgt
          exact hne ⟨N_J, Finset.mem_filter.mpr ⟨hNJ_Ioc, hgt⟩⟩
        linarith

private lemma goodEvent_stoppedCutoffNat_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℂ)
    {N₀ N_J : ℕ} (hN : N₀ ≤ N_J) (a : ℝ) {ω : Ω}
    (hgood : ∀ M ∈ Finset.Icc N₀ N_J, RandomMultiplicative.criticalEnergy μ f (M : ℝ) ω ≤ a) :
    ω ∈ baseGoodEvent μ f N₀ a ∧ stoppedCutoffNat μ f N₀ N_J a ω = N_J := by
  classical
  have hbase : RandomMultiplicative.criticalEnergy μ f (N₀ : ℝ) ω ≤ a :=
    hgood N₀ (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
  refine ⟨hbase, ?_⟩
  dsimp only [stoppedCutoffNat]
  simp only [hbase, ↓reduceIte]
  split_ifs with hne
  · exfalso
    obtain ⟨M, hM⟩ := hne
    rcases Finset.mem_filter.mp hM with ⟨hIoc, hgt⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨h1, h2⟩
    linarith [hgood M (Finset.mem_Icc.mpr ⟨h1.le, h2⟩)]
  · rfl

/-- On the complement of `{∀ M ∈ [N₀, N_J], Z_M ≤ a}`, the stopped critical energy exceeds `a`. -/
theorem gt_stopped_criticalEnergy_of_not_good {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℂ)
    {N₀ N_J : ℕ} (a : ℝ) {ω : Ω}
    (hbad : ¬ ∀ M ∈ Finset.Icc N₀ N_J, RandomMultiplicative.criticalEnergy μ f (M : ℝ) ω ≤ a) :
    a < RandomMultiplicative.criticalEnergy μ f ((stoppedCutoffNat μ f N₀ N_J a ω : ℕ) : ℝ) ω := by
  classical
  push Not at hbad
  obtain ⟨M, hM_Icc, hM_gt⟩ := hbad
  rcases Finset.mem_Icc.mp hM_Icc with ⟨_, hMJ⟩
  dsimp only [stoppedCutoffNat]
  by_cases hbase : RandomMultiplicative.criticalEnergy μ f (N₀ : ℝ) ω ≤ a
  · simp only [hbase, ↓reduceIte]
    have hM_ne : M ≠ N₀ := fun hc ↦ by subst hc; linarith
    have hne : (hitCutoffsNat μ f N₀ N_J a ω).Nonempty :=
      ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hMJ⟩, hM_gt⟩⟩
    simp only [hne, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  · simp only [hbase, ↓reduceIte]
    exact not_le.mp hbase

/-- **Optional sampling along `(primeSigma f (M : ℝ))`** for any Banach-space martingale `Y` stopped
at an integer stopping time `τ ≥ N₀`. -/
theorem optional_sampling_nat {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Ω → ℂ} (hf_m : ∀ n, Measurable (f n))
    {N₀ : ℕ} {Y : ℕ → Ω → E} {τ : Ω → ℕ} (hτ_ge : ∀ ω, N₀ ≤ τ ω)
    (hτ_meas : ∀ M ≥ N₀,
      MeasurableSet[RandomMultiplicative.primeSigma f (M : ℝ)] {ω | M + 1 ≤ τ ω})
    (hY_meas : ∀ M ≥ N₀, Measurable[RandomMultiplicative.primeSigma f (M : ℝ)] (Y M))
    (hY_int : ∀ M ≥ N₀, Integrable (Y M) μ)
    (hY_mg : ∀ M ≥ N₀, μ[Y (M + 1) | RandomMultiplicative.primeSigma f (M : ℝ)] =ᵐ[μ] Y M) :
    (∀ M ≥ N₀, Measurable[RandomMultiplicative.primeSigma f (M : ℝ)]
      (fun ω ↦ Y (min M (τ ω)) ω)) ∧
    (∀ M ≥ N₀, Integrable (fun ω ↦ Y (min M (τ ω)) ω) μ) ∧
    (∀ U₀ U₁ : ℕ, N₀ ≤ U₀ → U₀ ≤ U₁ →
      μ[fun ω ↦ Y (min U₁ (τ ω)) ω | RandomMultiplicative.primeSigma f (U₀ : ℝ)] =ᵐ[μ]
        fun ω ↦ Y (min U₀ (τ ω)) ω) := by
  let Ys : ℕ → Ω → E := fun M ω ↦ Y (min M (τ ω)) ω
  have hstep_eq : ∀ M ≥ N₀, Ys (M + 1) =
      Ys M + {ω | M + 1 ≤ τ ω}.indicator (Y (M + 1) - Y M) := fun M _ ↦ by
    funext ω
    by_cases hle : M + 1 ≤ τ ω
    · have hm1 : min (M + 1) (τ ω) = M + 1 := Nat.min_eq_left hle
      have hm0 : min M (τ ω) = M := Nat.min_eq_left (by omega)
      have hmem : ω ∈ {ω' | M + 1 ≤ τ ω'} := hle
      rw [Pi.add_apply, Set.indicator_of_mem hmem, Pi.sub_apply]
      dsimp only [Ys]
      rw [hm1, hm0]; abel
    · have hlt : τ ω ≤ M := by omega
      have hm1 : min (M + 1) (τ ω) = τ ω := Nat.min_eq_right (by omega)
      have hm0 : min M (τ ω) = τ ω := Nat.min_eq_right hlt
      have hnmem : ω ∉ {ω' | M + 1 ≤ τ ω'} := hle
      rw [Pi.add_apply, Set.indicator_of_notMem hnmem, add_zero]
      dsimp only [Ys]
      rw [hm1, hm0]
  have hmg_step : ∀ (K : ℕ) (hK : N₀ ≤ K),
      Measurable[RandomMultiplicative.primeSigma f (K : ℝ)] (Ys K) →
      Integrable (Ys K) μ →
      μ[Ys (K + 1) | RandomMultiplicative.primeSigma f (K : ℝ)] =ᵐ[μ] Ys K := by
    intro K hK hmK hiK
    rw [hstep_eq K hK]
    have hSK_m := hτ_meas K hK
    have hSK_mΩ : MeasurableSet {ω | K + 1 ≤ τ ω} :=
      RandomMultiplicative.primeSigma_le hf_m (K : ℝ) _ hSK_m
    have hdiff_int : Integrable (Y (K + 1) - Y K) μ :=
      (hY_int (K + 1) (by omega)).sub (hY_int K hK)
    refine (condExp_add hiK (hdiff_int.indicator hSK_mΩ) _).trans ?_
    have hc1 : μ[Ys K | RandomMultiplicative.primeSigma f (K : ℝ)] = Ys K :=
      condExp_of_stronglyMeasurable (RandomMultiplicative.primeSigma_le hf_m _)
        hmK.stronglyMeasurable hiK
    have hc2 : μ[{ω | K + 1 ≤ τ ω}.indicator (Y (K + 1) - Y K) |
        RandomMultiplicative.primeSigma f (K : ℝ)] =ᵐ[μ] 0 := by
      refine (condExp_indicator hdiff_int hSK_m).trans ?_
      have hsub := condExp_sub (hY_int (K + 1) (by omega)) (hY_int K hK)
        (RandomMultiplicative.primeSigma f (K : ℝ))
      have hfix : μ[Y K | RandomMultiplicative.primeSigma f (K : ℝ)] = Y K :=
        condExp_of_stronglyMeasurable (RandomMultiplicative.primeSigma_le hf_m _)
          (hY_meas K hK).stronglyMeasurable (hY_int K hK)
      filter_upwards [hsub, hY_mg K hK] with ω h1 h2
      have hz : μ[Y (K + 1) - Y K | RandomMultiplicative.primeSigma f (K : ℝ)] ω = 0 := by
        rw [h1, Pi.sub_apply, h2, hfix, sub_self]
      exact Set.indicator_apply_eq_zero.mpr fun _ ↦ hz
    rw [hc1]
    filter_upwards [hc2] with ω hω
    rw [Pi.add_apply, hω, Pi.zero_apply, add_zero]
  have hYs_mi : ∀ d : ℕ,
      Measurable[RandomMultiplicative.primeSigma f ((N₀ + d : ℕ) : ℝ)] (Ys (N₀ + d)) ∧
        Integrable (Ys (N₀ + d)) μ := by
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero]
      have hbase_eq : Ys N₀ = Y N₀ := funext fun ω ↦ by
        dsimp only [Ys]; rw [Nat.min_eq_left (hτ_ge ω)]
      exact ⟨by rw [hbase_eq]; exact hY_meas N₀ le_rfl,
        by rw [hbase_eq]; exact hY_int N₀ le_rfl⟩
    | succ d ih =>
      set M := N₀ + d
      have hM_ge : N₀ ≤ M := by omega
      have h_eq : N₀ + (d + 1) = M + 1 := by omega
      rw [h_eq]
      have hS_m := hτ_meas M hM_ge
      have hS_m1 : MeasurableSet[RandomMultiplicative.primeSigma f ((M + 1 : ℕ) : ℝ)]
          {ω | M + 1 ≤ τ ω} :=
        RandomMultiplicative.primeSigma_mono f
          (Nat.cast_le.mpr (show M ≤ M + 1 by omega)) _ hS_m
      have hm_step : Measurable[RandomMultiplicative.primeSigma f ((M + 1 : ℕ) : ℝ)]
          (Ys (M + 1)) := by
        rw [hstep_eq M hM_ge]
        have hm_YsM := ih.1.mono
          (RandomMultiplicative.primeSigma_mono f
            (Nat.cast_le.mpr (show N₀ + d ≤ M + 1 by omega))) le_rfl
        have hm_YM := (hY_meas M hM_ge).mono
          (RandomMultiplicative.primeSigma_mono f
            (Nat.cast_le.mpr (show M ≤ M + 1 by omega))) le_rfl
        have hm_YM1 := hY_meas (M + 1) (by omega)
        exact measurable_add_ind_sub hm_YsM hm_YM1 hm_YM hS_m1
      have hi_step : Integrable (Ys (M + 1)) μ := by
        rw [hstep_eq M hM_ge]
        have hS_mΩ : MeasurableSet {ω | M + 1 ≤ τ ω} :=
          RandomMultiplicative.primeSigma_le hf_m (M : ℝ) _ hS_m
        exact ih.2.add (((hY_int (M + 1) (by omega)).sub (hY_int M hM_ge)).indicator hS_mΩ)
      exact ⟨hm_step, hi_step⟩
  have hmeas_all : ∀ M ≥ N₀, Measurable[RandomMultiplicative.primeSigma f (M : ℝ)] (Ys M) := by
    intro M hM; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM; exact (hYs_mi d).1
  have hint_all : ∀ M ≥ N₀, Integrable (Ys M) μ := by
    intro M hM; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM; exact (hYs_mi d).2
  have hmg1_all : ∀ M ≥ N₀, μ[Ys (M + 1) | RandomMultiplicative.primeSigma f (M : ℝ)] =ᵐ[μ] Ys M :=
    fun M hM ↦ hmg_step M hM (hmeas_all M hM) (hint_all M hM)
  refine ⟨hmeas_all, hint_all, fun U₀ U₁ hU₀ hU₀₁ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hU₀₁
  clear hU₀₁
  induction k with
  | zero =>
    rw [Nat.add_zero]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable
      (RandomMultiplicative.primeSigma_le hf_m _)
      (hmeas_all U₀ hU₀).stronglyMeasurable (hint_all U₀ hU₀))
  | succ k ih =>
    set M := U₀ + k
    have hM_ge : N₀ ≤ M := by omega
    have hle_sig : RandomMultiplicative.primeSigma f (U₀ : ℝ) ≤
        RandomMultiplicative.primeSigma f (M : ℝ) :=
      RandomMultiplicative.primeSigma_mono f (Nat.cast_le.mpr (by omega))
    have htower := condExp_condExp_of_le hle_sig
      (RandomMultiplicative.primeSigma_le hf_m (M : ℝ)) (f := Ys (M + 1)) (μ := μ)
    rw [show U₀ + (k + 1) = M + 1 by omega]
    exact htower.symm.trans ((condExp_congr_ae (hmg1_all M hM_ge)).trans ih)

/-! ### Stopped smooth sums, stopped layer energies, and concave Doob tail bound -/

/-- Stopped smooth partial sum `Ψ̃_a(n, M) = 1_{𝓑_a} Ψ_f(n, min(M, σ_a))`. -/
@[expose] def stoppedSmoothSumNat {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℂ)
    (N₀ N_J : ℕ) (a : ℝ) (n M : ℕ) (ω : Ω) : ℂ :=
  (baseGoodEvent μ f N₀ a).indicator
    (fun ω' ↦ RandomMultiplicative.smoothSum f (n : ℝ)
      ((min M (stoppedCutoffNat μ f N₀ N_J a ω') : ℕ) : ℝ) ω') ω

/-- Unfolding equation for `stoppedSmoothSumNat`. -/
theorem stoppedSmoothSumNat_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℂ)
    (N₀ N_J : ℕ) (a : ℝ) (n M : ℕ) (ω : Ω) :
    stoppedSmoothSumNat μ f N₀ N_J a n M ω =
      (baseGoodEvent μ f N₀ a).indicator
        (fun ω' ↦ RandomMultiplicative.smoothSum f (n : ℝ)
          ((min M (stoppedCutoffNat μ f N₀ N_J a ω') : ℕ) : ℝ) ω') ω := rfl

/-- Supremum `sup_{U₀ ≤ M ≤ U₁} ‖Ψ̃_a(n, M)‖²`. -/
@[expose] def stoppedLayerSupSqNat {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℂ)
    (N₀ N_J U₀ U₁ : ℕ) (hU : U₀ ≤ U₁) (a : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.Icc U₀ U₁).sup' (Finset.nonempty_Icc.mpr hU)
    (fun M ↦ ‖stoppedSmoothSumNat μ f N₀ N_J a n M ω‖ ^ 2)

/-- Stopped maximal layer energy `𝓤_j^{(a)}` (`main.tex:1081-1085` and `1132-1135`). -/
@[expose] def stoppedLayerEnergy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℂ)
    (N₀ N_J U₀ U₁ : ℕ) (hU : U₀ ≤ U₁) (y_curr a : ℝ) (ω : Ω) : ℝ :=
  (1 / Real.log y_curr) * ∑' k : ℕ,
    stoppedLayerSupSqNat μ f N₀ N_J U₀ U₁ hU a (k + 1) ω /
      (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))

/-- Trivial pointwise bound `‖Ψ̃_a(n, M)(ω)‖ ≤ n`. -/
theorem norm_stoppedSmoothSumNat_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    (N₀ N_J : ℕ) (a : ℝ) (n M : ℕ) (ω : Ω) :
    ‖stoppedSmoothSumNat μ f N₀ N_J a n M ω‖ ≤ (n : ℝ) := by
  dsimp only [stoppedSmoothSumNat]
  by_cases hω : ω ∈ baseGoodEvent μ f N₀ a
  · rw [Set.indicator_of_mem hω, RandomMultiplicative.smoothSum_def, Nat.floor_natCast]
    calc ‖∑ k ∈ (Finset.Icc 1 n).filter _, f k ω‖
        ≤ ∑ k ∈ (Finset.Icc 1 n).filter _, ‖f k ω‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) :=
          (Finset.sum_le_sum fun k _ ↦ hf.norm_le_one k ω).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ zero_le_one)
      _ = (n : ℝ) := by simp [Nat.card_Icc]
  · rw [Set.indicator_of_notMem hω, norm_zero]
    exact Nat.cast_nonneg n

/-- Domination of `stoppedLayerSupSqNat` by `layerSupNormSq` over `[N₀, N_J]`. -/
theorem stoppedLayerSupSqNat_le_layerSupNormSq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℂ) {N₀ N_J U₀ U₁ : ℕ} (hN₀1_nat : 1 ≤ N₀) (hN : N₀ ≤ N_J)
    (hU₀ : N₀ ≤ U₀) (hU : U₀ ≤ U₁) (hU₁ : U₁ ≤ N_J)
    (a : ℝ) (n : ℕ) (ω : Ω) :
    stoppedLayerSupSqNat μ f N₀ N_J U₀ U₁ hU a n ω ≤
      layerSupNormSq f (N₀ : ℝ) (N_J : ℝ) (n : ℝ) ω := by
  have hN₀1 : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr hN₀1_nat
  have hNJ_le : (N₀ : ℝ) ≤ (N_J : ℝ) := Nat.cast_le.mpr hN
  have hsup_nat : layerSupNormSq f (N₀ : ℝ) (N_J : ℝ) (n : ℝ) ω =
      (Finset.Icc N₀ N_J).sup' (Finset.nonempty_Icc.mpr hN)
        (fun M : ℕ ↦ ‖RandomMultiplicative.smoothSum f (n : ℝ) (M : ℝ) ω‖ ^ 2) := by
    rw [layerSupNormSq_eq_sup'_Icc_floor f hN₀1 hNJ_le (n : ℝ) ω]
    simp only [Nat.floor_natCast]
  rw [hsup_nat]
  dsimp only [stoppedLayerSupSqNat, stoppedSmoothSumNat]
  refine Finset.sup'_le _ _ fun M hM ↦ ?_
  by_cases hω : ω ∈ baseGoodEvent μ f N₀ a
  · rw [Set.indicator_of_mem hω]
    have hb := stoppedCutoffNat_bounds μ f hN a ω
    rcases Finset.mem_Icc.mp hM with ⟨h1, h2⟩
    have hmin_mem : min M (stoppedCutoffNat μ f N₀ N_J a ω) ∈ Finset.Icc N₀ N_J :=
      Finset.mem_Icc.mpr ⟨le_min (hU₀.trans h1) hb.1, (min_le_left _ _).trans (h2.trans hU₁)⟩
    exact Finset.le_sup'
      (fun K : ℕ ↦ ‖RandomMultiplicative.smoothSum f (n : ℝ) (K : ℝ) ω‖ ^ 2) hmin_mem
  · rw [Set.indicator_of_notMem hω, norm_zero, sq, mul_zero]
    exact (sq_nonneg _).trans (Finset.le_sup'
      (fun K : ℕ ↦ ‖RandomMultiplicative.smoothSum f (n : ℝ) (K : ℝ) ω‖ ^ 2)
      (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))

/-- Pointwise agreement `𝓤_j^{(a)}(ω) = 𝓤_j(ω)` on `{∀ M ∈ [N₀, N_J], Z_M(ω) ≤ a}`. -/
theorem stoppedLayerEnergy_eq_on_good {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {N₀ N_J U₀ U₁ : ℕ} (hN : N₀ ≤ N_J) (hU : U₀ ≤ U₁) (hU₁ : U₁ ≤ N_J)
    {y_prev y_curr : ℝ} (hy1 : 1 ≤ y_prev) (hy_le : y_prev ≤ y_curr)
    (hfl0 : ⌊y_prev⌋₊ = U₀) (hfl1 : ⌊y_curr⌋₊ = U₁)
    (a : ℝ) {ω : Ω}
    (hgood : ∀ M ∈ Finset.Icc N₀ N_J, RandomMultiplicative.criticalEnergy μ f (M : ℝ) ω ≤ a) :
    stoppedLayerEnergy μ f N₀ N_J U₀ U₁ hU y_curr a ω =
      layerMaxEnergy f y_prev y_curr ω := by
  obtain ⟨hbase, hσ_eq⟩ := goodEvent_stoppedCutoffNat_eq μ f hN a hgood
  rw [layerMaxEnergy_eq_tsum hf hy1 hy_le ω]
  dsimp only [stoppedLayerEnergy]
  congr 1
  refine tsum_congr fun k ↦ ?_
  congr 1
  have hsup_eq : layerSupNormSq f y_prev y_curr ((k + 1 : ℕ) : ℝ) ω =
      (Finset.Icc U₀ U₁).sup' (Finset.nonempty_Icc.mpr hU)
        (fun M : ℕ ↦ ‖RandomMultiplicative.smoothSum f ((k + 1 : ℕ) : ℝ) (M : ℝ) ω‖ ^ 2) := by
    rw [layerSupNormSq_eq_sup'_Icc_floor f hy1 hy_le ((k + 1 : ℕ) : ℝ) ω]
    simp only [hfl0, hfl1]
  rw [hsup_eq]
  dsimp only [stoppedLayerSupSqNat]
  refine Finset.sup'_congr (Finset.nonempty_Icc.mpr hU) rfl fun M hM ↦ ?_
  have hM_le : M ≤ N_J := (Finset.mem_Icc.mp hM).2.trans hU₁
  dsimp only [stoppedSmoothSumNat]
  rw [Set.indicator_of_mem hbase, hσ_eq, Nat.min_eq_left hM_le]

/-- Pathwise stopped terminal energy bound (`eq:stopped-terminal-energy`, `main.tex:1089-1097`). -/
theorem stopped_terminal_partial_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {C_cf : ℝ} (hC_cf : 0 < C_cf)
    (hCf_ub : ∀ ⦃y : ℝ⦄, 2 ≤ y → RandomMultiplicative.eulerMeanSq μ f y ≤ C_cf * Real.log y)
    {N₀ N_J U₁ : ℕ} (hN₀2 : 2 ≤ N₀) (hN : N₀ ≤ N_J) (hU₁0 : N₀ ≤ U₁)
    {y_curr : ℝ} (hy_curr2 : 2 ≤ y_curr) (hfl1 : ⌊y_curr⌋₊ = U₁)
    {a : ℝ} (ha : 0 < a) (R : ℕ) (ω : Ω) :
    (1 / Real.log y_curr) * (∑ k ∈ Finset.range R,
      ‖stoppedSmoothSumNat μ f N₀ N_J a (k + 1) U₁ ω‖ ^ 2 /
        (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) ≤
      6 * C_cf * a := by
  have hlog_pos : 0 < Real.log y_curr := Real.log_pos (by linarith)
  by_cases hω : ω ∈ baseGoodEvent μ f N₀ a
  · set M' := min U₁ (stoppedCutoffNat μ f N₀ N_J a ω)
    have hM'0 : N₀ ≤ M' :=
      le_min hU₁0 (stoppedCutoffNat_bounds μ f hN a ω).1
    have hM'1 : (1 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast (show 1 ≤ M' by omega)
    have hM'_yc : (M' : ℝ) ≤ y_curr := by
      have hle_U1 : M' ≤ U₁ := min_le_left _ _
      rw [← hfl1] at hle_U1
      exact (Nat.cast_le.mpr hle_U1).trans (Nat.floor_le (by linarith))
    have hterm_eq : ∀ k : ℕ, ‖stoppedSmoothSumNat μ f N₀ N_J a (k + 1) U₁ ω‖ ^ 2 =
        ‖RandomMultiplicative.smoothSum f ((k + 1 : ℕ) : ℝ) (M' : ℝ) ω‖ ^ 2 := fun k ↦ by
      dsimp only [stoppedSmoothSumNat, M']
      rw [Set.indicator_of_mem hω]
    simp_rw [hterm_eq]
    have htsum_eq := RandomMultiplicative.smoothEnergy_eq_tsum_inv_mul_succ hM'1
      (fun n ↦ hf.norm_le_one n ω)
    have hsumm : Summable (fun k : ℕ ↦
        ‖RandomMultiplicative.smoothSum f ((k + 1 : ℕ) : ℝ) (M' : ℝ) ω‖ ^ 2 /
          (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) := by
      have hdom := summable_layerSupNormSq_div hf hM'1 le_rfl ω
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hdom
      exact div_le_div_of_nonneg_right
        (norm_smoothSum_sq_le_layerSupNormSq f hM'1 ⟨le_rfl, le_rfl⟩ _ ω) (by positivity)
    have hsum_le : (∑ k ∈ Finset.range R,
          ‖RandomMultiplicative.smoothSum f ((k + 1 : ℕ) : ℝ) (M' : ℝ) ω‖ ^ 2 /
            (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) ≤
        RandomMultiplicative.smoothEnergy f (M' : ℝ) ω := by
      rw [htsum_eq]
      exact hsumm.sum_le_tsum (Finset.range R) fun _ _ ↦ by positivity
    have hCf_pos := hf.eulerMeanSq_pos hM'1
    have hse_eq : RandomMultiplicative.smoothEnergy f (M' : ℝ) ω =
        RandomMultiplicative.eulerMeanSq μ f (M' : ℝ) *
          RandomMultiplicative.criticalEnergy μ f (M' : ℝ) ω := by
      rw [RandomMultiplicative.criticalEnergy_def, mul_div_cancel₀ _ hCf_pos.ne']
    have hCf_le : RandomMultiplicative.eulerMeanSq μ f (M' : ℝ) ≤ C_cf * Real.log y_curr :=
      (hf.eulerMeanSq_mono hM'1 hM'_yc).trans (hCf_ub hy_curr2)
    have hZ_le : RandomMultiplicative.criticalEnergy μ f (M' : ℝ) ω ≤ 6 * a :=
      stopped_criticalEnergy_le_six_mul hf hN₀2 hN hU₁0 hω
    calc (1 / Real.log y_curr) * (∑ k ∈ Finset.range R,
            ‖RandomMultiplicative.smoothSum f ((k + 1 : ℕ) : ℝ) (M' : ℝ) ω‖ ^ 2 /
              (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)))
        ≤ (1 / Real.log y_curr) * RandomMultiplicative.smoothEnergy f (M' : ℝ) ω :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / Real.log y_curr) * (RandomMultiplicative.eulerMeanSq μ f (M' : ℝ) *
            RandomMultiplicative.criticalEnergy μ f (M' : ℝ) ω) := by rw [hse_eq]
      _ ≤ (1 / Real.log y_curr) * ((C_cf * Real.log y_curr) * (6 * a)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hCf_le hZ_le (RandomMultiplicative.criticalEnergy_nonneg _ _ _ _)
            (mul_nonneg hC_cf.le hlog_pos.le)
      _ = 6 * C_cf * a := by field_simp [hlog_pos.ne']
  · have hzero : ∀ k : ℕ, ‖stoppedSmoothSumNat μ f N₀ N_J a (k + 1) U₁ ω‖ ^ 2 /
        (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) = 0 := fun k ↦ by
      dsimp only [stoppedSmoothSumNat]
      rw [Set.indicator_of_notMem hω, norm_zero, sq, mul_zero, zero_div]
    simp_rw [hzero]
    rw [Finset.sum_const_zero, mul_zero]
    positivity

/-- **Concave Doob maximal tail bound for `(Z_u^q)`** (`main.tex:1216-1221`):
`μ.real {ω | a < Z_{σ_a(ω)}(ω)} ≤ a^{-q} 𝔼[Z_{y_0}^q]` for `0 < q < 1` and `a > 0`. -/
theorem stopped_criticalEnergy_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {N₀ N_J : ℕ} (hN₀2 : 2 ≤ N₀) (hN : N₀ ≤ N_J)
    {y₀ q a : ℝ} (hy₀2 : 2 ≤ y₀) (hfl0 : ⌊y₀⌋₊ = N₀)
    (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    μ.real {ω | a < RandomMultiplicative.criticalEnergy μ f
        ((stoppedCutoffNat μ f N₀ N_J a ω : ℕ) : ℝ) ω} ≤
      a ^ (-q) * ∫ ω, (RandomMultiplicative.criticalEnergy μ f y₀ ω) ^ q ∂μ := by
  have := hf.isProbabilityMeasure
  let Z_stop : Ω → ℝ := fun ω ↦
    RandomMultiplicative.criticalEnergy μ f ((stoppedCutoffNat μ f N₀ N_J a ω : ℕ) : ℝ) ω
  let Z₀ : Ω → ℝ := RandomMultiplicative.criticalEnergy μ f (N₀ : ℝ)
  have hZ₀_eq_y0 : Z₀ = RandomMultiplicative.criticalEnergy μ f y₀ :=
    funext fun ω ↦ by
      have h := hf.criticalEnergy_eq_floor (by linarith : 1 ≤ y₀) ω
      rw [hfl0] at h
      exact h.symm
  have hZ_stop_min : Z_stop = fun ω ↦ RandomMultiplicative.criticalEnergy μ f
      ((min N_J (stoppedCutoffNat μ f N₀ N_J a ω) : ℕ) : ℝ) ω :=
    funext fun ω ↦ by rw [Nat.min_eq_right (stoppedCutoffNat_bounds μ f hN a ω).2]
  have hopt_Z := optional_sampling_nat (μ := μ) hf.measurable
    (Y := fun M ↦ RandomMultiplicative.criticalEnergy μ f (M : ℝ))
    (τ := stoppedCutoffNat μ f N₀ N_J a)
    (fun ω ↦ (stoppedCutoffNat_bounds μ f hN a ω).1)
    (fun M hM ↦ measurableSet_succ_le_stoppedCutoffNat hf hN₀2 hN hM a)
    (fun M hM ↦ hf.measurable_criticalEnergy_primeSigma
      (by exact_mod_cast (show 1 ≤ M by omega)))
    (fun M hM ↦ hf.integrable_criticalEnergy (by exact_mod_cast (show 1 ≤ M by omega)))
    (fun M hM ↦ hf.condExp_criticalEnergy_primeSigma
      (by exact_mod_cast (show 1 ≤ M by omega)) (Nat.cast_le.mpr (by omega)))
  have hZ_stop_mΩ : Measurable Z_stop := by
    rw [hZ_stop_min]
    exact (hopt_Z.1 N_J hN).mono (RandomMultiplicative.primeSigma_le hf.measurable _) le_rfl
  have hZ_stop_int : Integrable Z_stop μ := by rw [hZ_stop_min]; exact hopt_Z.2.1 N_J hN
  have hZ₀_meas : Measurable[RandomMultiplicative.primeSigma f (N₀ : ℝ)] Z₀ :=
    hf.measurable_criticalEnergy_primeSigma (by exact_mod_cast (show 1 ≤ N₀ by omega))
  have hZ₀_mΩ : Measurable Z₀ :=
    hZ₀_meas.mono (RandomMultiplicative.primeSigma_le hf.measurable _) le_rfl
  have hZ₀_int : Integrable Z₀ μ :=
    hf.integrable_criticalEnergy (by exact_mod_cast (show 1 ≤ N₀ by omega))
  have hZ_ce : μ[Z_stop | RandomMultiplicative.primeSigma f (N₀ : ℝ)] =ᵐ[μ] Z₀ := by
    rw [hZ_stop_min]
    refine (hopt_Z.2.2 N₀ N_J le_rfl hN).trans (EventuallyEq.of_eq (funext fun ω ↦ ?_))
    rw [Nat.min_eq_left (stoppedCutoffNat_bounds μ f hN a ω).1]
  have hZ₀q_int : Integrable (fun ω ↦ (Z₀ ω) ^ q) μ := by
    have hmaj := (hZ₀_int.const_mul q).add (integrable_const (1 - q))
    refine hmaj.mono' (hZ₀_mΩ.pow_const q).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg
      (RandomMultiplicative.criticalEnergy_nonneg μ f (N₀ : ℝ) ω) q)]
    have hw := weighted_concave_rpow_le
      (RandomMultiplicative.criticalEnergy_nonneg μ f (N₀ : ℝ) ω) zero_lt_one hq0 hq1
    rw [Real.one_rpow, Real.one_rpow] at hw
    simp only [Pi.add_apply, Z₀]
    linarith
  have hmul_le : a ^ q * μ.real {ω | a < Z_stop ω} ≤ ∫ ω, (Z₀ ω) ^ q ∂μ := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε : ℝ := δ ^ (1 / q)
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hδ _
    have hε_q : ε ^ q = δ := by
      dsimp [ε]; rw [← Real.rpow_mul hδ.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
    let F : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Z_stop ω)
    let H : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Z₀ ω)
    let G : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ((Z₀ ω + ε) ^ (q - 1))
    have hG_m0 : @Measurable Ω ℝ≥0∞ (RandomMultiplicative.primeSigma f (N₀ : ℝ)) _ G :=
      measurable_ennreal_add_rpow_sub hZ₀_meas ε (q - 1)
    have hset_FH : ∀ A : Set Ω,
        MeasurableSet[RandomMultiplicative.primeSigma f (N₀ : ℝ)] A →
        ∫⁻ ω in A, F ω ∂μ ≤ ∫⁻ ω in A, H ω ∂μ := fun A hA ↦ by
      have h1 : ∫ ω in A, Z_stop ω ∂μ = ∫ ω in A, Z₀ ω ∂μ := by
        rw [← setIntegral_condExp (RandomMultiplicative.primeSigma_le hf.measurable _)
          hZ_stop_int hA]
        exact setIntegral_congr_ae (RandomMultiplicative.primeSigma_le hf.measurable _ A hA)
          (by filter_upwards [hZ_ce] with ω hω _; exact hω)
      rw [← ofReal_integral_eq_lintegral_ofReal hZ_stop_int.restrict
          (Eventually.of_forall fun _ ↦ RandomMultiplicative.criticalEnergy_nonneg _ _ _ _),
        ← ofReal_integral_eq_lintegral_ofReal hZ₀_int.restrict
          (Eventually.of_forall fun _ ↦ RandomMultiplicative.criticalEnergy_nonneg _ _ _ _),
        h1]
    have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp hZ_stop_mΩ
    have hH_meas : Measurable H := ENNReal.measurable_ofReal.comp hZ₀_mΩ
    have hpull_le := lintegral_mul_le_of_setLIntegral_le (F := F) (G := G) (H := H)
      (RandomMultiplicative.primeSigma_le hf.measurable (N₀ : ℝ))
      hF_meas hH_meas hG_m0 hset_FH
    have hGH_le : ∀ ω, G ω * H ω ≤ ENNReal.ofReal ((Z₀ ω + ε) ^ q) := fun ω ↦ by
      have hv_pos : 0 < Z₀ ω + ε := by
        linarith [RandomMultiplicative.criticalEnergy_nonneg μ f (N₀ : ℝ) ω]
      dsimp [G, H]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hv_pos.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (Z₀ ω + ε) ^ (q - 1) * Z₀ ω
          ≤ (Z₀ ω + ε) ^ (q - 1) * (Z₀ ω + ε) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hv_pos.le _)
        _ = (Z₀ ω + ε) ^ (q - 1) * (Z₀ ω + ε) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (Z₀ ω + ε) ^ q := by
            rw [← Real.rpow_add hv_pos]
            congr 1; ring
    have hZ_stop_q_lint : ∫⁻ ω, ENNReal.ofReal ((Z_stop ω) ^ q) ∂μ ≤
        ENNReal.ofReal ((∫ ω, (Z₀ ω) ^ q ∂μ) + δ) := by
      have hpt1 : ∀ ω, ENNReal.ofReal ((Z_stop ω) ^ q) ≤
          ENNReal.ofReal q * (G ω * F ω) +
            ENNReal.ofReal (1 - q) * ENNReal.ofReal ((Z₀ ω + ε) ^ q) := fun ω ↦ by
        have hv_pos : 0 < Z₀ ω + ε := by
          linarith [RandomMultiplicative.criticalEnergy_nonneg μ f (N₀ : ℝ) ω]
        have hZ_stop_nn : 0 ≤ Z_stop ω :=
          RandomMultiplicative.criticalEnergy_nonneg μ f
            ((stoppedCutoffNat μ f N₀ N_J a ω : ℕ) : ℝ) ω
        have hw := weighted_concave_rpow_le hZ_stop_nn hv_pos hq0 hq1
        calc ENNReal.ofReal ((Z_stop ω) ^ q)
            ≤ ENNReal.ofReal
                (q * (Z₀ ω + ε) ^ (q - 1) * Z_stop ω + (1 - q) * (Z₀ ω + ε) ^ q) :=
              ENNReal.ofReal_le_ofReal hw
          _ = ENNReal.ofReal q * (G ω * F ω) +
                ENNReal.ofReal (1 - q) * ENNReal.ofReal ((Z₀ ω + ε) ^ q) := by
              rw [ENNReal.ofReal_add
                  (mul_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg hv_pos.le _)) hZ_stop_nn)
                  (mul_nonneg (sub_nonneg.mpr hq1.le) (Real.rpow_nonneg hv_pos.le _)),
                mul_assoc, ENNReal.ofReal_mul hq0.le,
                ENNReal.ofReal_mul (Real.rpow_nonneg hv_pos.le _),
                ENNReal.ofReal_mul (sub_nonneg.mpr hq1.le)]
      have hm_GF : Measurable (fun ω ↦ G ω * F ω) :=
        (hG_m0.mono (RandomMultiplicative.primeSigma_le hf.measurable _) le_rfl).mul
          (ENNReal.measurable_ofReal.comp hZ_stop_mΩ)
      have hm_Zqε : Measurable (fun ω ↦ ENNReal.ofReal ((Z₀ ω + ε) ^ q)) :=
        ENNReal.measurable_ofReal.comp ((hZ₀_mΩ.add_const ε).pow_const q)
      have hsum_q1 : ENNReal.ofReal q + ENNReal.ofReal (1 - q) = 1 := by
        rw [← ENNReal.ofReal_add hq0.le (sub_nonneg.mpr hq1.le)]
        ring_nf; exact ENNReal.ofReal_one
      have hpt2 : ∀ ω, ENNReal.ofReal ((Z₀ ω + ε) ^ q) ≤
          ENNReal.ofReal ((Z₀ ω) ^ q) + ENNReal.ofReal δ := fun ω ↦ by
        have hr := rpow_add_le_add_rpow
          (RandomMultiplicative.criticalEnergy_nonneg μ f (N₀ : ℝ) ω) hε_pos hq0 hq1.le
        rw [hε_q] at hr
        exact (ENNReal.ofReal_le_ofReal hr).trans_eq
          (ENNReal.ofReal_add
            (Real.rpow_nonneg (RandomMultiplicative.criticalEnergy_nonneg _ _ _ _) _) hδ.le)
      calc ∫⁻ ω, ENNReal.ofReal ((Z_stop ω) ^ q) ∂μ
          ≤ ∫⁻ ω, (ENNReal.ofReal q * (G ω * F ω) +
              ENNReal.ofReal (1 - q) * ENNReal.ofReal ((Z₀ ω + ε) ^ q)) ∂μ :=
            lintegral_mono hpt1
        _ = ENNReal.ofReal q * (∫⁻ ω, G ω * F ω ∂μ) +
              ENNReal.ofReal (1 - q) * ∫⁻ ω, ENNReal.ofReal ((Z₀ ω + ε) ^ q) ∂μ := by
            rw [lintegral_add_left (hm_GF.const_mul _),
              lintegral_const_mul _ hm_GF, lintegral_const_mul _ hm_Zqε]
        _ ≤ ENNReal.ofReal q * (∫⁻ ω, ENNReal.ofReal ((Z₀ ω + ε) ^ q) ∂μ) +
              ENNReal.ofReal (1 - q) * ∫⁻ ω, ENNReal.ofReal ((Z₀ ω + ε) ^ q) ∂μ :=
            add_le_add
              (mul_le_mul_of_nonneg_left (hpull_le.trans (lintegral_mono hGH_le)) zero_le)
              le_rfl
        _ = ∫⁻ ω, ENNReal.ofReal ((Z₀ ω + ε) ^ q) ∂μ := by rw [← add_mul, hsum_q1, one_mul]
        _ ≤ ∫⁻ ω, (ENNReal.ofReal ((Z₀ ω) ^ q) + ENNReal.ofReal δ) ∂μ := lintegral_mono hpt2
        _ = ENNReal.ofReal ((∫ ω, (Z₀ ω) ^ q ∂μ) + δ) := by
            rw [lintegral_add_right _ measurable_const,
              ← ofReal_integral_eq_lintegral_ofReal hZ₀q_int
                (Eventually.of_forall fun _ ↦ Real.rpow_nonneg
                  (RandomMultiplicative.criticalEnergy_nonneg _ _ _ _) _),
              lintegral_const, measure_univ, mul_one,
              ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ Real.rpow_nonneg
                (RandomMultiplicative.criticalEnergy_nonneg _ _ _ _) _) hδ.le]
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
      (f := fun ω ↦ ENNReal.ofReal ((Z_stop ω) ^ q))
      (ENNReal.measurable_ofReal.comp (hZ_stop_mΩ.pow_const q)).aemeasurable
      (ENNReal.ofReal (a ^ q))
    have hsub_ev : {ω | a < Z_stop ω} ⊆
        {ω | ENNReal.ofReal (a ^ q) ≤ ENNReal.ofReal ((Z_stop ω) ^ q)} :=
      fun ω hω ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ha.le (le_of_lt hω) hq0.le)
    have henn : ENNReal.ofReal (a ^ q * μ.real {ω | a < Z_stop ω}) ≤
        ENNReal.ofReal ((∫ ω, (Z₀ ω) ^ q ∂μ) + δ) := by
      rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos ha q).le, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact (mul_le_mul_of_nonneg_left (measure_mono hsub_ev) zero_le).trans
        (hmarkov.trans hZ_stop_q_lint)
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    have hrhs_nn : 0 ≤ (∫ ω, (Z₀ ω) ^ q ∂μ) + δ :=
      add_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg
        (RandomMultiplicative.criticalEnergy_nonneg _ _ _ _) _) hδ.le
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_pos_of_pos ha q).le measureReal_nonneg),
      ENNReal.toReal_ofReal hrhs_nn] at hto
  rw [hZ₀_eq_y0] at hmul_le
  calc μ.real {ω | a < Z_stop ω}
      = a ^ (-q) * (a ^ q * μ.real {ω | a < Z_stop ω}) := by
        rw [← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ a ^ (-q) * ∫ ω, (RandomMultiplicative.criticalEnergy μ f y₀ ω) ^ q ∂μ :=
        mul_le_mul_of_nonneg_left hmul_le (Real.rpow_nonneg ha.le _)

end Papers.arxiv_2608_21354

end
