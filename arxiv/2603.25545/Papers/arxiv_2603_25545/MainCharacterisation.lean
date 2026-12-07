module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Subham Pal,
   "Characterisation of Convergence, Boundedness and Unboundedness in Solutions of Second Order
   Linear Differential Equations", arXiv:2603.25545v1, https://arxiv.org/abs/2603.25545v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25545.Defs
public import Papers.arxiv_2603_25545.FirstOrderEquiv
public import Papers.arxiv_2603_25545.SecondOrderReps
public import Papers.arxiv_2603_25545.UniformConvergence

import Mathlib.Data.List.TFAE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Main Convergence, Boundedness, and Unboundedness Characterisations (`arXiv:2603.25545`)

This module formalizes the main asymptotic characterisation theorems of Appleby and Pal
(`arXiv:2603.25545`) for the forced second-order linear differential equation
$x''(t) + a x'(t) + b x(t) = f(t)$ on $[0, \infty)$ with $a > 0$, $b > 0$, and
$f \in L^1_{\mathrm{loc}}([0, \infty); \mathbb{R})$ under standard Lean axioms:

1. **Four-way convergence equivalence (`thm.xxprxprprfintint`)**: equivalence of
   $x(t; \xi_0, \xi_1) \to 0$ for all $(\xi_0, \xi_1) \in \mathbb{R}^2$, $y_2(t) \to 0$,
   uniform convergence $\sup_{[0, 1]^2} |F_{(\theta_1, \theta_2)}(t)| \to 0$, and pointwise
   convergence $F_{(\theta_1, \theta_2)}(t) \to 0$ for every $(\theta_1, \theta_2) \in [0, 1]^2$.
2. **Upper-limit characterisation via $\bar{Y}_2 = \limsup_{t \to \infty} |y_2(t)|$**:
   complete trichotomy classifying $\bar{X} = 0$, $\bar{X} \in (0, \infty)$, and $\bar{X} = +\infty$
   in terms of $\bar{Y}_2$.
3. **Upper-limit characterisation via $\bar{F} = \limsup_{t \to \infty} \sup_{[0, 1]^2} |F|$**:
   complete trichotomy classifying $\bar{X} = 0$, $\bar{X} \in (0, \infty)$, and $\bar{X} = +\infty$
   in terms of $\bar{F}$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2603_25545

/-! ### 1. Continuity and Upper-Limit Characterisation Lemmas -/

private lemma abs_sub_sub_add_le (x1 x2 x3 x4 : ℝ) :
    |x1 - x2 - x3 + x4| ≤ |x1| + |x2| + |x3| + |x4| :=
  (abs_add_le _ _).trans (by gcongr; exact (abs_sub _ _).trans (by gcongr; exact abs_sub _ _))

private lemma abs_add3_le (x1 x2 x3 : ℝ) : |x1 + x2 + x3| ≤ |x1| + |x2| + |x3| :=
  (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)

private lemma continuousOn_of_isSecondOrderCaratheodorySol {a b : ℝ} {f : ℝ → ℝ} {ξ₀ ξ₁ : ℝ}
    {x : ℝ → ℝ} (hx : IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x) :
    ContinuousOn x (Set.Ici 0) :=
  (isSecondOrderCaratheodorySol_iff.mp hx).2.1

private lemma continuousOn_y2 {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    ContinuousOn (y2 f) (Set.Ici 0) :=
  continuousOn_of_isSecondOrderCaratheodorySol (y2_isSecondOrderCaratheodorySol hf)

private lemma continuousOn_zeroInitSol (a b : ℝ) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    ContinuousOn (zeroInitSol a b f) (Set.Ici 0) :=
  continuousOn_of_isSecondOrderCaratheodorySol (zeroInitSol_isSecondOrderCaratheodorySol a b hf)

private lemma continuousOn_canonicalSol (a b : ℝ) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) (ξ₀ ξ₁ : ℝ) :
    ContinuousOn (canonicalSol a b f ξ₀ ξ₁) (Set.Ici 0) :=
  continuousOn_of_isSecondOrderCaratheodorySol
    (canonicalSol_isSecondOrderCaratheodorySol a b hf ξ₀ ξ₁)

private lemma limsupAbs_eq_canonicalSol {a b : ℝ} {f : ℝ → ℝ} {ξ₀ ξ₁ : ℝ} {x : ℝ → ℝ}
    (hx : IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x) :
    limsupAbs x = limsupAbs (canonicalSol a b f ξ₀ ξ₁) := by
  rw [limsupAbs_def, limsupAbs_def]
  exact Filter.limsup_congr (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
    rw [eqOn_canonicalSol_of_isSecondOrderCaratheodorySol hx ht])

private lemma limsup_ofReal_lt_top_iff {g : ℝ → ℝ}
    (hg_init : ∀ T ≥ 0, ∃ M, ∀ t ∈ Set.Icc (0 : ℝ) T, g t ≤ M) :
    Filter.limsup (fun t ↦ ENNReal.ofReal (g t)) atTop < ⊤ ↔ ∃ B > 0, ∀ t ≥ 0, g t ≤ B := by
  constructor
  · intro hlt
    obtain ⟨z, hz_ev, hz_lt⟩ := sInf_lt_iff.mp hlt
    obtain ⟨T, hT⟩ := eventually_atTop.mp hz_ev
    obtain ⟨M, hM⟩ := hg_init (max T 0) (le_max_right T 0)
    refine ⟨max M z.toReal + 1, by positivity, fun t ht ↦ ?_⟩
    rcases le_total t (max T 0) with hle | hge
    · exact (hM t ⟨ht, hle⟩).trans ((le_max_left M z.toReal).trans (by linarith))
    · have h3 : g t ≤ z.toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hz_lt.ne).mp (hT t ((le_max_left T 0).trans hge))
      exact h3.trans ((le_max_right M z.toReal).trans (by linarith))
  · rintro ⟨B, _, hB⟩
    have hev : ∀ᶠ t in (atTop : Filter ℝ), ENNReal.ofReal (g t) ≤ ENNReal.ofReal B :=
      Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ENNReal.ofReal_le_ofReal (hB t ht)
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt ENNReal.ofReal_lt_top

/-- For `g` continuous on `[0, ∞)`, `limsupAbs g < ⊤` if and only if `g` is bounded on
`[0, ∞)`. -/
theorem limsupAbs_lt_top_iff_bdd {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) :
    limsupAbs g < ⊤ ↔ ∃ B > 0, ∀ t ≥ 0, |g t| ≤ B := by
  rw [limsupAbs_def]
  exact limsup_ofReal_lt_top_iff fun T _ ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.mono Set.Icc_subset_Ici_self)
    exact ⟨C, fun t ht ↦ by simpa only [Real.norm_eq_abs] using hC t ht⟩

private lemma bdd_of_continuousOn_Ici_of_tendsto_zero {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_lim : Tendsto g atTop (𝓝 0)) :
    ∃ B > 0, ∀ t ≥ 0, |g t| ≤ B :=
  (limsupAbs_lt_top_iff_bdd hg_cont).mp
    ((limsupAbs_eq_zero_iff.mpr hg_lim).trans_lt ENNReal.zero_lt_top)

private noncomputable def supIteratedAvg (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |iteratedAvg f p.1 p.2 t|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1))

private lemma supIteratedAvg_nonneg (f : ℝ → ℝ) (t : ℝ) : 0 ≤ supIteratedAvg f t :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _

private lemma abs_iteratedAvg_le_supIteratedAvg {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {t : ℝ} (ht : 0 ≤ t)
    {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    |iteratedAvg f p.1 p.2 t| ≤ supIteratedAvg f t :=
  le_csSup
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (continuousOn_iteratedAvg hf ht).abs).bddAbove
    ⟨p, hp, rfl⟩

private lemma supIteratedAvg_le_of_forall {f : ℝ → ℝ} (t : ℝ) {B : ℝ}
    (h : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, |iteratedAvg f p.1 p.2 t| ≤ B) :
    supIteratedAvg f t ≤ B :=
  csSup_le
    ⟨|iteratedAvg f 0 0 t|, ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩⟩
    fun _ ⟨p, hp, hx⟩ ↦ hx ▸ h p hp

private lemma limsupSupIteratedAvg_eq_limsupAbs (f : ℝ → ℝ) :
    limsupSupIteratedAvg f = limsupAbs (supIteratedAvg f) := by
  rw [limsupSupIteratedAvg_def, limsupAbs_def]
  exact Filter.limsup_congr (Filter.Eventually.of_forall fun t ↦ by
    rw [abs_of_nonneg (supIteratedAvg_nonneg f t)]; rfl)

private lemma iteratedAvg_bound_on_compact {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M > 0, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, |iteratedAvg f p.1 p.2 t| ≤ M := by
  have hf_int : IntegrableOn f (Set.Ioc 0 T) volume :=
    ((hf.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  set I : ℝ := ∫ u in Set.Ioc 0 T, |f u|
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  refine ⟨T * I + 1, by positivity, fun t ht p hp ↦ ?_⟩
  have hmov : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖movingAvg f p.2 s‖ ≤ I := fun s hs ↦ by
    have has : max (s - p.2) 0 ≤ s := max_le (sub_le_self s hp.2.1) hs.1
    rw [movingAvg_def, intervalIntegral.integral_of_le has]
    exact (norm_integral_le_integral_norm f).trans
      (setIntegral_mono_set hf_int.abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Set.Ioc_subset_Ioc (le_max_right _ _) hs.2).eventuallySubset)
  have hb0 : 0 ≤ max (t - p.1) 0 := le_max_right _ _
  have hbt : max (t - p.1) 0 ≤ t := max_le (sub_le_self t hp.1.1) ht.1
  rw [iteratedAvg_def, ← Real.norm_eq_abs]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := I) fun s hs ↦ by
    rw [Set.uIoc_of_le hbt] at hs; exact hmov s ⟨hb0.trans hs.1.le, hs.2.trans ht.2⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hbt)] at hnorm
  calc ‖∫ s in max (t - p.1) 0..t, movingAvg f p.2 s‖
    _ ≤ I * (t - max (t - p.1) 0) := hnorm
    _ ≤ I * T := mul_le_mul_of_nonneg_left ((sub_le_self t hb0).trans ht.2) hI_nn
    _ ≤ T * I + 1 := by linarith [mul_comm I T]

/-- `limsupSupIteratedAvg f = 0` if and only if
`sup_{(θ₁, θ₂) ∈ [0, 1]²} |F_{(θ₁, θ₂)}(t)| → 0` as `t → ∞`. -/
theorem limsupSupIteratedAvg_eq_zero_iff {f : ℝ → ℝ} :
    limsupSupIteratedAvg f = 0 ↔
      Tendsto (fun t ↦ sSup ((fun p : ℝ × ℝ ↦ |iteratedAvg f p.1 p.2 t|) ''
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1))) atTop (𝓝 0) := by
  rw [limsupSupIteratedAvg_eq_limsupAbs, limsupAbs_eq_zero_iff]; rfl

/-- For `f ∈ L¹_loc([0, ∞); ℝ)`, `limsupSupIteratedAvg f < ⊤` if and only if
`iteratedAvg f θ₁ θ₂ t` is uniformly bounded on `[0, ∞) × [0, 1]²`. -/
theorem limsupSupIteratedAvg_lt_top_iff_bdd {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    limsupSupIteratedAvg f < ⊤ ↔
      ∃ B > 0, ∀ t ≥ 0, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        |iteratedAvg f p.1 p.2 t| ≤ B := by
  rw [limsupSupIteratedAvg_def]
  refine (limsup_ofReal_lt_top_iff fun T hT ↦ ?_).trans ⟨?_, ?_⟩
  · obtain ⟨M, _, hM⟩ := iteratedAvg_bound_on_compact hf hT
    exact ⟨M, fun t ht ↦ supIteratedAvg_le_of_forall t (hM t ht)⟩
  · rintro ⟨B, hB_pos, hB⟩
    exact ⟨B, hB_pos, fun t ht p hp ↦ (abs_iteratedAvg_le_supIteratedAvg hf ht hp).trans (hB t ht)⟩
  · rintro ⟨B, hB_pos, hB⟩
    exact ⟨B, hB_pos, fun t ht ↦ supIteratedAvg_le_of_forall t (hB t ht)⟩

/-! ### 2. Convolution Representations and Bounds for `zeroInitSol` and `y₂` -/

private lemma abs_integral_sub_unit_le {g : ℝ → ℝ} {a θ C : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hg : ∀ u ∈ Set.Ioc (a - θ) a, |g u| ≤ C) :
    |∫ u in (a - θ)..a, g u| ≤ C := by
  rw [← Real.norm_eq_abs]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun u hu ↦ by
    rw [Set.uIoc_of_le (sub_le_self a hθ.1)] at hu; rw [Real.norm_eq_abs]; exact hg u hu
  exact hnorm.trans ((mul_le_mul_of_nonneg_left
    ((abs_of_nonneg (sub_nonneg.mpr (sub_le_self a hθ.1))).trans_le
      (by linarith [hθ.2])) hC).trans_eq (mul_one C))

private lemma abs_unit_integral_le_of_bound {g : ℝ → ℝ} {B : ℝ}
    (hg : ∀ x ∈ Set.Ioc (0 : ℝ) 1, |g x| ≤ B) :
    |∫ x in (0 : ℝ)..1, g x| ≤ B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun x hx ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hx; rw [Real.norm_eq_abs]; exact hg x hx
  rwa [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h

private lemma abs_four_term_combo_le {g : ℝ → ℝ} {t C c₁ c₂ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hg : ∀ r ≥ t - 2, |g r| ≤ C) :
    |(g t - g (t - p.1) - g (t - p.2) + g (t - p.1 - p.2)) +
      (c₁ * ∫ s in (t - p.1)..t, (g s - g (s - p.2))) +
      (c₂ * ∫ s in (t - p.1)..t, ∫ u in (s - p.2)..s, g u)| ≤
      (4 + 2 * |c₁| + |c₂|) * C := by
  have hb1 : |g t - g (t - p.1) - g (t - p.2) + g (t - p.1 - p.2)| ≤ 4 * C :=
    (abs_sub_sub_add_le _ _ _ _).trans (by
      linarith [hg t (by linarith), hg (t - p.1) (by linarith [hp.1.2]),
        hg (t - p.2) (by linarith [hp.2.2]), hg (t - p.1 - p.2) (by linarith [hp.1.2, hp.2.2])])
  have hb2 : |c₁ * ∫ s in (t - p.1)..t, (g s - g (s - p.2))| ≤ |c₁| * (2 * C) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_sub_unit_le (C := 2 * C) (a := t) hp.1 (by positivity) fun s hs ↦
        (abs_sub _ _).trans ((add_le_add (hg s (by linarith [hs.1, hp.1.2]))
          (hg (s - p.2) (by linarith [hs.1, hp.1.2, hp.2.2]))).trans_eq (by ring)))
      (abs_nonneg c₁)
  have hb3 : |c₂ * ∫ s in (t - p.1)..t, ∫ u in (s - p.2)..s, g u| ≤ |c₂| * C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_sub_unit_le (a := t) hp.1 hC fun s hs ↦
        abs_integral_sub_unit_le (a := s) hp.2 hC fun u hu ↦
          hg u (by linarith [hs.1, hu.1, hp.1.2, hp.2.2]))
      (abs_nonneg c₂)
  calc |(g t - g (t - p.1) - g (t - p.2) + g (t - p.1 - p.2)) +
        (c₁ * ∫ s in (t - p.1)..t, (g s - g (s - p.2))) +
        (c₂ * ∫ s in (t - p.1)..t, ∫ u in (s - p.2)..s, g u)|
    _ ≤ |g t - g (t - p.1) - g (t - p.2) + g (t - p.1 - p.2)| +
        |c₁ * ∫ s in (t - p.1)..t, (g s - g (s - p.2))| +
        |c₂ * ∫ s in (t - p.1)..t, ∫ u in (s - p.2)..s, g u| := abs_add3_le _ _ _
    _ ≤ 4 * C + |c₁| * (2 * C) + |c₂| * C := by linarith
    _ = (4 + 2 * |c₁| + |c₂|) * C := by ring

private lemma integrableOn_kernelK_comb {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦
      deriv (deriv (kernelK a b)) u + 2 * deriv (kernelK a b) u + kernelK a b u)
      (Set.Ioi 0) volume :=
  ((integrableOn_second_deriv_kernelK ha hb).add
    ((integrableOn_deriv_kernelK ha hb).const_mul 2)).add (integrableOn_kernelK ha hb)

private lemma tendsto_self_add_halfLineConv_zero {K g h : ℝ → ℝ}
    (hK : IntegrableOn K (Set.Ioi 0) volume)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_lim : Tendsto g atTop (𝓝 0))
    (heq : ∀ t ≥ (0 : ℝ), h t = g t + ∫ s in (0 : ℝ)..t, K (t - s) * g s) :
    Tendsto h atTop (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := bdd_of_continuousOn_Ici_of_tendsto_zero hg_cont hg_lim
  have hconv := tendsto_halfLineConv_zero_of_bdd hK
    (hg_cont.locallyIntegrableOn measurableSet_Ici) ⟨B, hB⟩ hg_lim
  exact (by simpa only [add_zero] using hg_lim.add hconv :
      Tendsto (fun t ↦ g t + ∫ s in (0 : ℝ)..t, K (t - s) * g s) atTop (𝓝 0)).congr'
    (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (heq t ht).symm)

private lemma bdd_self_add_halfLineConv {K g h : ℝ → ℝ}
    (hK : IntegrableOn K (Set.Ioi 0) volume)
    (hg_loc : LocallyIntegrableOn g (Set.Ici 0) volume)
    (hg_bdd : ∃ B > 0, ∀ t ≥ 0, |g t| ≤ B)
    (heq : ∀ t ≥ (0 : ℝ), h t = g t + ∫ s in (0 : ℝ)..t, K (t - s) * g s) :
    ∃ B > 0, ∀ t ≥ 0, |h t| ≤ B := by
  obtain ⟨B, _, hB⟩ := hg_bdd
  obtain ⟨Mc, hMc⟩ := bdd_halfLineConv_of_bdd hK hg_loc ⟨B, hB⟩
  refine ⟨B + max Mc 0 + 1, by positivity, fun t ht ↦ ?_⟩
  rw [heq t ht]
  exact (abs_add_le _ _).trans (by linarith [hB t ht, (hMc t ht).trans (le_max_left Mc 0)])

private lemma tendsto_zeroInitSol_zero_of_tendsto_y2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hy2 : Tendsto (y2 f) atTop (𝓝 0)) :
    Tendsto (zeroInitSol a b f) atTop (𝓝 0) :=
  tendsto_self_add_halfLineConv_zero (integrableOn_kernelK_comb ha hb) (continuousOn_y2 hf) hy2
    fun _ ht ↦ zeroInitSol_eq_y2_add_conv a b hf ht

private lemma bdd_zeroInitSol_of_bdd_y2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hy2_bdd : ∃ B > 0, ∀ t ≥ 0, |y2 f t| ≤ B) :
    ∃ B > 0, ∀ t ≥ 0, |zeroInitSol a b f t| ≤ B :=
  bdd_self_add_halfLineConv (integrableOn_kernelK_comb ha hb)
    ((continuousOn_y2 hf).locallyIntegrableOn measurableSet_Ici) hy2_bdd
    fun _ ht ↦ zeroInitSol_eq_y2_add_conv a b hf ht

private lemma tendsto_y2_zero_of_tendsto_zeroInitSol {a b : ℝ}
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hx0 : Tendsto (zeroInitSol a b f) atTop (𝓝 0)) :
    Tendsto (y2 f) atTop (𝓝 0) :=
  tendsto_self_add_halfLineConv_zero (integrableOn_phiKernel a b) (continuousOn_zeroInitSol a b hf)
    hx0 fun _ ht ↦ y2_eq_zeroInitSol_add_conv a b hf ht

private lemma bdd_y2_of_bdd_zeroInitSol {a b : ℝ}
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hx0_bdd : ∃ B > 0, ∀ t ≥ 0, |zeroInitSol a b f t| ≤ B) :
    ∃ B > 0, ∀ t ≥ 0, |y2 f t| ≤ B :=
  bdd_self_add_halfLineConv (integrableOn_phiKernel a b)
    ((continuousOn_zeroInitSol a b hf).locallyIntegrableOn measurableSet_Ici) hx0_bdd
    fun _ ht ↦ y2_eq_zeroInitSol_add_conv a b hf ht

private lemma tendsto_sSup_iteratedAvg_zero_of_tendsto_y2 {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hy2 : Tendsto (y2 f) atTop (𝓝 0)) :
    Tendsto (supIteratedAvg f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hy2 (ε / 10) (by positivity)
  refine ⟨max T₀ 0 + 2, fun t ht ↦ ?_⟩
  have hT₀_le : T₀ ≤ max T₀ 0 := le_max_left T₀ 0
  have hpt : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      |iteratedAvg f p.1 p.2 t| ≤ 9 * (ε / 10) := fun p hp ↦ by
    rw [iteratedAvg_eq_y2 hf hp.1 hp.2 (by linarith [le_max_right T₀ 0])]
    have hcombo := abs_four_term_combo_le (g := y2 f) (t := t) (C := ε / 10) (c₁ := 2) (c₂ := 1)
      hp (by positivity) fun r hr ↦ by
        simpa only [Real.dist_eq, sub_zero] using (hT₀ r (by linarith)).le
    rw [one_mul] at hcombo
    have hsimp : (4 + 2 * |(2 : ℝ)| + |(1 : ℝ)|) * (ε / 10) = 9 * (ε / 10) := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_one]; ring
    linarith [hcombo]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (supIteratedAvg_nonneg f t)]
  linarith [supIteratedAvg_le_of_forall t hpt]

private lemma kernelK_derivWithin_Ici (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    derivWithin (kernelK a b) (Set.Ici 0) r = deriv (kernelK a b) r := by
  rw [(hasDerivAt_kernelK a b r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr),
    deriv_kernelK]

private lemma zeroInitSol_eq_iteratedAvg_terms (a b : ℝ) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    zeroInitSol a b f t =
      (∫ s in (0 : ℝ)..t, kernelK a b (t - s) * iteratedAvg f 1 1 s) +
        (∫ s in (0 : ℝ)..t, deriv (kernelK a b) (t - s) *
          ∫ φ in (0 : ℝ)..1, iteratedAvg f φ 1 s) +
        (∫ s in (0 : ℝ)..t, deriv (kernelK a b) (t - s) *
          ∫ θ in (0 : ℝ)..1, iteratedAvg f 1 θ s) +
        (∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ t) +
        ∫ s in (0 : ℝ)..t, deriv (deriv (kernelK a b)) (t - s) *
          ∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s := by
  have hk'0 : derivWithin (kernelK a b) (Set.Ici 0) 0 = 1 := by
    rw [kernelK_derivWithin_Ici a b le_rfl, deriv_kernelK_zero]
  have hrep := conv_eq_iteratedAvg_of_contDiffOn (contDiff_kernelK a b 2).contDiffOn
    (kernelK_zero a b) hk'0 hf ht
  have hk''_eq : ∀ r ≥ (0 : ℝ),
      derivWithin (derivWithin (kernelK a b) (Set.Ici 0)) (Set.Ici 0) r =
        deriv (deriv (kernelK a b)) r := fun r hr ↦ by
    have hc : Set.EqOn (derivWithin (kernelK a b) (Set.Ici 0)) (deriv (kernelK a b)) (Set.Ici 0) :=
      fun s hs ↦ kernelK_derivWithin_Ici a b hs
    rw [derivWithin_congr hc (hc hr),
      (hasDerivAt_deriv_kernelK a b r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr),
      (hasDerivAt_deriv_kernelK a b r).deriv]
  rw [zeroInitSol_def, hrep]
  have hcongr : ∀ {K₁ K₂ : ℝ → ℝ} (hK : ∀ r ≥ (0 : ℝ), K₁ r = K₂ r) (g : ℝ → ℝ),
      (∫ s in (0 : ℝ)..t, K₁ (t - s) * g s) = ∫ s in (0 : ℝ)..t, K₂ (t - s) * g s :=
    fun hK _ ↦ intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht] at hs; rw [hK (t - s) (sub_nonneg.mpr hs.2)]
  rw [hcongr (fun r hr ↦ kernelK_derivWithin_Ici a b hr) _,
    hcongr (fun r hr ↦ kernelK_derivWithin_Ici a b hr) _, hcongr hk''_eq _]

private lemma intervalIntegrable_Ici_zero {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable g volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    ((hg.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)

private lemma continuousOn_prim_Ici {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) :
    ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, g u) (Set.Ici 0) := by
  intro s hs
  have hT : 0 ≤ s + 1 := by linarith [show (0 : ℝ) ≤ s from hs]
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_Ici_zero hg hT) left_mem_uIcc
  rw [Set.uIcc_of_le hT] at hprim
  exact (hprim.continuousWithinAt ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Set.Iio (s + 1), isOpen_Iio, lt_add_one s,
      fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩)

private lemma continuousOn_movingAvg_Ici {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) :
    ContinuousOn (fun p : ℝ × ℝ ↦ movingAvg g p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  have hp := continuousOn_prim_Ici hg
  have hshift : Continuous fun p : ℝ × ℝ ↦ max (p.2 - p.1) 0 :=
    (continuous_snd.sub continuous_fst).max continuous_const
  refine ((hp.comp continuous_snd.continuousOn
      (fun _ (hq : _ ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ↦ hq.2)).sub
    (hp.comp hshift.continuousOn fun _ _ ↦ le_max_right _ _)).congr fun p hq ↦ ?_
  have hm0 : 0 ≤ max (p.2 - p.1) 0 := le_max_right _ _
  have hmp : max (p.2 - p.1) 0 ≤ p.2 := max_le (sub_le_self p.2 hq.1) hq.2
  have g_ii := intervalIntegrable_Ici_zero hg hq.2
  dsimp only [Function.comp_apply, Pi.sub_apply]; rw [movingAvg_def]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (g_ii.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hm0 hmp)))
    (g_ii.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hm0 hmp) Set.right_mem_uIcc))]

private lemma continuousOn_mov1_Ici {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) :
    ContinuousOn (movingAvg g 1) (Set.Ici 0) :=
  (continuousOn_movingAvg_Ici hg).comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hs ↦ ⟨zero_le_one, hs⟩

private lemma locallyIntegrableOn_deltaAvg_Ici {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) :
    LocallyIntegrableOn (deltaAvg g) (Set.Ici 0) volume := by
  have heq : (fun s ↦ g s - movingAvg g 1 s) = deltaAvg g := funext (deltaAvg_def g)
  rw [← heq]
  exact hg.sub ((continuousOn_mov1_Ici hg).locallyIntegrableOn measurableSet_Ici)

private lemma locallyIntegrableOn_iteratedAvg_slices {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    LocallyIntegrableOn (fun s ↦ iteratedAvg f 1 1 s) (Set.Ici 0) volume ∧
    LocallyIntegrableOn (fun s ↦ ∫ φ in (0 : ℝ)..1, iteratedAvg f φ 1 s) (Set.Ici 0) volume ∧
    LocallyIntegrableOn (fun s ↦ ∫ θ in (0 : ℝ)..1, iteratedAvg f 1 θ s) (Set.Ici 0) volume ∧
    LocallyIntegrableOn (fun s ↦ ∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s)
      (Set.Ici 0) volume := by
  have hf1_loc : LocallyIntegrableOn (movingAvg f 1) (Set.Ici 0) volume :=
    (continuousOn_mov1_Ici hf).locallyIntegrableOn measurableSet_Ici
  let b : ℝ → ℝ := fun s ↦ ∫ θ in (0 : ℝ)..1, movingAvg f θ s
  have hb_loc : LocallyIntegrableOn b (Set.Ici 0) volume :=
    ((continuousOn_prim_Ici (locallyIntegrableOn_deltaAvg_Ici hf)).congr
      fun s hs ↦ (integral_deltaAvg_eq_integral_movingAvg hf hs).symm).locallyIntegrableOn
      measurableSet_Ici
  have hm_b : ∀ φ ≥ (0 : ℝ), ∀ s ≥ (0 : ℝ),
      movingAvg b φ s = ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s := fun φ hφ s hs ↦ by
    have ha0 : 0 ≤ max (s - φ) 0 := le_max_right _ _
    have has : max (s - φ) 0 ≤ s := max_le (sub_le_self s hφ) hs
    have hrect : ContinuousOn (fun p : ℝ × ℝ ↦ movingAvg f p.2 p.1)
        (Set.Icc (max (s - φ) 0) s ×ˢ Set.Icc 0 1) :=
      (continuousOn_movingAvg_Ici hf).comp continuous_swap.continuousOn
        fun _ (hp : _ ∈ Set.Icc (max (s - φ) 0) s ×ˢ Set.Icc (0 : ℝ) 1) ↦
          ⟨hp.2.1, ha0.trans hp.1.1⟩
    have hcomp := (hrect.locallyIntegrableOn (μ := volume)
      (measurableSet_Icc.prod measurableSet_Icc)).integrableOn_isCompact
      (isCompact_Icc.prod isCompact_Icc)
    rw [IntegrableOn, Measure.volume_eq_prod,
      ← Measure.prod_restrict (Set.Icc (max (s - φ) 0) s) (Set.Icc 0 1)] at hcomp
    have hprod : Integrable (Function.uncurry fun u θ ↦ movingAvg f θ u)
        ((volume.restrict (Set.uIoc (max (s - φ) 0) s)).prod
          (volume.restrict (Set.Ioc 0 1))) := by
      rw [Set.uIoc_of_le has]
      exact hcomp.mono_measure (Measure.prod_mono
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
    rw [movingAvg_def]; dsimp only [b]
    have hswap := MeasureTheory.intervalIntegral_integral_swap (a := max (s - φ) 0) (b := s)
      (μ := volume.restrict (Set.Ioc 0 1)) (f := fun u θ ↦ movingAvg f θ u) hprod
    simpa only [← intervalIntegral.integral_of_le zero_le_one, iteratedAvg_def, movingAvg_def]
      using hswap
  refine ⟨(continuousOn_mov1_Ici hf1_loc).locallyIntegrableOn measurableSet_Ici,
    ((continuousOn_prim_Ici (locallyIntegrableOn_deltaAvg_Ici hf1_loc)).congr
      fun s hs ↦ (integral_deltaAvg_eq_integral_movingAvg hf1_loc hs).symm).locallyIntegrableOn
      measurableSet_Ici,
    ((continuousOn_mov1_Ici hb_loc).congr
      fun s hs ↦ (hm_b 1 zero_le_one s hs).symm).locallyIntegrableOn measurableSet_Ici,
    ((continuousOn_prim_Ici (locallyIntegrableOn_deltaAvg_Ici hb_loc)).congr fun s hs ↦ by
      rw [integral_deltaAvg_eq_integral_movingAvg hb_loc hs]
      exact intervalIntegral.integral_congr fun φ hφ ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hφ; exact (hm_b φ hφ.1 s hs).symm).locallyIntegrableOn
      measurableSet_Ici⟩

private lemma iteratedAvg_slice_bounds {f : ℝ → ℝ} {s B : ℝ}
    (hB : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, |iteratedAvg f p.1 p.2 s| ≤ B) :
    |iteratedAvg f 1 1 s| ≤ B ∧
    |∫ φ in (0 : ℝ)..1, iteratedAvg f φ 1 s| ≤ B ∧
    |∫ θ in (0 : ℝ)..1, iteratedAvg f 1 θ s| ≤ B ∧
    |∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s| ≤ B := by
  have hmem : ∀ {x : ℝ}, x ∈ Set.Ioc (0 : ℝ) 1 → x ∈ Set.Icc (0 : ℝ) 1 := fun hx ↦ ⟨hx.1.le, hx.2⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact ⟨hB (1, 1) ⟨h1, h1⟩,
    abs_unit_integral_le_of_bound fun φ hφ ↦ hB (φ, 1) ⟨hmem hφ, h1⟩,
    abs_unit_integral_le_of_bound fun θ hθ ↦ hB (1, θ) ⟨h1, hmem hθ⟩,
    abs_unit_integral_le_of_bound fun φ hφ ↦
      abs_unit_integral_le_of_bound fun θ hθ ↦ hB (φ, θ) ⟨hmem hφ, hmem hθ⟩⟩

private lemma bdd_zeroInitSol_of_bdd_iteratedAvg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hF_bdd : ∃ B > 0, ∀ t ≥ 0, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      |iteratedAvg f p.1 p.2 t| ≤ B) :
    ∃ B > 0, ∀ t ≥ 0, |zeroInitSol a b f t| ≤ B := by
  obtain ⟨B, _, hB⟩ := hF_bdd
  obtain ⟨hl1, hl2, hl3, hl4⟩ := locallyIntegrableOn_iteratedAvg_slices hf
  obtain ⟨M1, hM1⟩ := bdd_halfLineConv_of_bdd (integrableOn_kernelK ha hb) hl1
    ⟨B, fun s hs ↦ (iteratedAvg_slice_bounds (hB s hs)).1⟩
  obtain ⟨M2, hM2⟩ := bdd_halfLineConv_of_bdd (integrableOn_deriv_kernelK ha hb) hl2
    ⟨B, fun s hs ↦ (iteratedAvg_slice_bounds (hB s hs)).2.1⟩
  obtain ⟨M3, hM3⟩ := bdd_halfLineConv_of_bdd (integrableOn_deriv_kernelK ha hb) hl3
    ⟨B, fun s hs ↦ (iteratedAvg_slice_bounds (hB s hs)).2.2.1⟩
  obtain ⟨M4, hM4⟩ := bdd_halfLineConv_of_bdd (integrableOn_second_deriv_kernelK ha hb) hl4
    ⟨B, fun s hs ↦ (iteratedAvg_slice_bounds (hB s hs)).2.2.2⟩
  refine ⟨max M1 0 + max M2 0 + max M3 0 + B + max M4 0 + 1, by positivity, fun t ht ↦ ?_⟩
  rw [zeroInitSol_eq_iteratedAvg_terms a b hf ht]
  have h1 := (hM1 t ht).trans (le_max_left M1 0)
  have h2 := (hM2 t ht).trans (le_max_left M2 0)
  have h3 := (hM3 t ht).trans (le_max_left M3 0)
  have h4 := (iteratedAvg_slice_bounds (hB t ht)).2.2.2
  have h5 := (hM4 t ht).trans (le_max_left M4 0)
  have h123 := (abs_add3_le _ _ _).trans (add_le_add (add_le_add h1 h2) h3)
  have h1234 := (abs_add_le _ _).trans (add_le_add h123 h4)
  exact ((abs_add_le _ _).trans (add_le_add h1234 h5)).trans (by linarith)

private lemma tendsto_zero_of_abs_le_sup (g : ℝ → ℝ) {f : ℝ → ℝ}
    (hsup : Tendsto (supIteratedAvg f) atTop (𝓝 0))
    (hle : ∀ s ≥ (0 : ℝ), |g s| ≤ supIteratedAvg f s) :
    Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hsup ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := hsup ε hε
  refine ⟨max T 0, fun s hs ↦ ?_⟩
  have hhs : supIteratedAvg f s < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (supIteratedAvg_nonneg f s)] using
      hT s ((le_max_left T 0).trans hs)
  rw [Real.dist_eq, sub_zero]
  exact (hle s ((le_max_right T 0).trans hs)).trans_lt hhs

private lemma tendsto_unit_integral_zero_of_dominated {H : ℝ → ℝ → ℝ} {M : ℝ}
    (hH_meas : ∀ᶠ s in (atTop : Filter ℝ),
      AEStronglyMeasurable (H s) (volume.restrict (Set.Ioc 0 1)))
    (hH_bdd : ∀ᶠ s in (atTop : Filter ℝ), ∀ θ ∈ Set.Ioc (0 : ℝ) 1, |H s θ| ≤ M)
    (hH_lim : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun s ↦ H s θ) atTop (𝓝 0)) :
    Tendsto (fun s ↦ ∫ θ in (0 : ℝ)..1, H s θ) atTop (𝓝 0) := by
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (F := H) (f := fun _ ↦ (0 : ℝ))
    (l := (atTop : Filter ℝ)) (μ := volume.restrict (Set.Ioc 0 1)) (fun _ ↦ M)
    hH_meas
    (hH_bdd.mono fun s hs ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      rw [Real.norm_eq_abs]; exact hs θ hθ)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hH_lim))
  exact (by simpa using hdct : Tendsto (fun s ↦ ∫ θ in Set.Ioc (0 : ℝ) 1, H s θ) atTop (𝓝 0)).congr'
    (Filter.Eventually.of_forall fun _ ↦ (intervalIntegral.integral_of_le zero_le_one).symm)

private lemma tendsto_y2_zero_of_pointwise_iteratedAvg {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hpt : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      Tendsto (iteratedAvg f p.1 p.2) atTop (𝓝 0)) :
    Tendsto (y2 f) atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := uniform_bound_iteratedAvg_of_tendsto hf hpt
  obtain ⟨hl1, hl2, hl3, hl4⟩ := locallyIntegrableOn_iteratedAvg_slices hf
  have hmem : ∀ {x : ℝ}, x ∈ Set.Ioc (0 : ℝ) 1 → x ∈ Set.Icc (0 : ℝ) 1 := fun hx ↦ ⟨hx.1.le, hx.2⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let gφ1 : ℝ → ℝ := fun s ↦ ∫ φ in (0 : ℝ)..1, iteratedAvg f φ 1 s
  let g1θ : ℝ → ℝ := fun s ↦ ∫ θ in (0 : ℝ)..1, iteratedAvg f 1 θ s
  let gφθ : ℝ → ℝ := fun s ↦ ∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s
  have hφ1_lim : Tendsto gφ1 atTop (𝓝 0) :=
    tendsto_unit_integral_zero_of_dominated
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦
        ((continuousOn_iteratedAvg hf hs).comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hφ ↦ ⟨hmem hφ, h1⟩).aestronglyMeasurable measurableSet_Ioc)
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs φ hφ ↦ hM s hs (φ, 1) ⟨hmem hφ, h1⟩)
      fun φ hφ ↦ hpt (φ, 1) ⟨hmem hφ, h1⟩
  have h1θ_lim : Tendsto g1θ atTop (𝓝 0) :=
    tendsto_unit_integral_zero_of_dominated
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦
        ((continuousOn_iteratedAvg hf hs).comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ hθ ↦ ⟨h1, hmem hθ⟩).aestronglyMeasurable measurableSet_Ioc)
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs θ hθ ↦ hM s hs (1, θ) ⟨h1, hmem hθ⟩)
      fun θ hθ ↦ hpt (1, θ) ⟨h1, hmem hθ⟩
  have hφθ_lim : Tendsto gφθ atTop (𝓝 0) :=
    tendsto_unit_integral_zero_of_dominated
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ by
        have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ iteratedAvg f p.1 p.2 s)
            (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) volume :=
          ((continuousOn_iteratedAvg hf hs).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        have hprod' : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ iteratedAvg f p.1 p.2 s)
            ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) := by
          have h1' := hprod.aestronglyMeasurable
          rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at h1'
        rw [show (fun φ ↦ ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s) =
          fun φ ↦ ∫ θ in Set.Ioc (0 : ℝ) 1, iteratedAvg f φ θ s from
          funext fun _ ↦ intervalIntegral.integral_of_le zero_le_one]
        exact hprod'.integral_prod_right')
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs φ hφ ↦
        abs_unit_integral_le_of_bound fun θ hθ ↦ hM s hs (φ, θ) ⟨hmem hφ, hmem hθ⟩)
      fun φ hφ ↦ tendsto_unit_integral_zero_of_dominated
        (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦
          ((continuousOn_iteratedAvg hf hs).comp
            (continuous_const.prodMk continuous_id).continuousOn
            fun _ hθ ↦ ⟨hmem hφ, hmem hθ⟩).aestronglyMeasurable measurableSet_Ioc)
        (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs θ hθ ↦
          hM s hs (φ, θ) ⟨hmem hφ, hmem hθ⟩)
        fun θ hθ ↦ hpt (φ, θ) ⟨hmem hφ, hmem hθ⟩
  have ha2 : (0 : ℝ) < 2 := by norm_num
  have hb1 : (0 : ℝ) < 1 := zero_lt_one
  have hc1 := tendsto_halfLineConv_zero_of_bdd (integrableOn_kernelK ha2 hb1) hl1
    ⟨M, fun s hs ↦ (iteratedAvg_slice_bounds (hM s hs)).1⟩ (hpt (1, 1) ⟨h1, h1⟩)
  have hc2 := tendsto_halfLineConv_zero_of_bdd (integrableOn_deriv_kernelK ha2 hb1) hl2
    ⟨M, fun s hs ↦ (iteratedAvg_slice_bounds (hM s hs)).2.1⟩ hφ1_lim
  have hc3 := tendsto_halfLineConv_zero_of_bdd (integrableOn_deriv_kernelK ha2 hb1) hl3
    ⟨M, fun s hs ↦ (iteratedAvg_slice_bounds (hM s hs)).2.2.1⟩ h1θ_lim
  have hc4 := tendsto_halfLineConv_zero_of_bdd (integrableOn_second_deriv_kernelK ha2 hb1) hl4
    ⟨M, fun s hs ↦ (iteratedAvg_slice_bounds (hM s hs)).2.2.2⟩ hφθ_lim
  have hsum : Tendsto (fun t ↦
      (∫ s in (0 : ℝ)..t, kernelK 2 1 (t - s) * iteratedAvg f 1 1 s) +
        (∫ s in (0 : ℝ)..t, deriv (kernelK 2 1) (t - s) * gφ1 s) +
        (∫ s in (0 : ℝ)..t, deriv (kernelK 2 1) (t - s) * g1θ s) +
        gφθ t +
        ∫ s in (0 : ℝ)..t, deriv (deriv (kernelK 2 1)) (t - s) * gφθ s) atTop (𝓝 0) := by
    simpa only [add_zero] using (((hc1.add hc2).add hc3).add hφθ_lim).add hc4
  refine hsum.congr' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
  rw [y2_eq_zeroInitSol f ht, zeroInitSol_eq_iteratedAvg_terms 2 1 hf ht]

/-! ### 3. Main Convergence Equivalence (`thm.xxprxprprfintint`) -/

/-- **Main Convergence Equivalence (`thm.xxprxprprfintint`, canonical solution form)**: for
`f ∈ L¹_loc([0, ∞); ℝ)` and `a > 0, b > 0`, the following are equivalent:
(i) for every `(ξ₀, ξ₁) ∈ ℝ²`, `canonicalSol a b f ξ₀ ξ₁ t → 0` as `t → ∞`;
(ii) `y₂(t) → 0` as `t → ∞`;
(iii) `sup_{(θ₁, θ₂) ∈ [0, 1]²} |F_{(θ₁, θ₂)}(t)| → 0` as `t → ∞`;
(iv) `F_{(θ₁, θ₂)}(t) → 0` as `t → ∞` for each `(θ₁, θ₂) ∈ [0, 1]²`. -/
theorem tfae_tendsto_canonicalSol_y2_iteratedAvg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    List.TFAE [
      ∀ ξ₀ ξ₁ : ℝ, Tendsto (canonicalSol a b f ξ₀ ξ₁) atTop (𝓝 0),
      Tendsto (y2 f) atTop (𝓝 0),
      Tendsto (fun t ↦ sSup ((fun p : ℝ × ℝ ↦ |iteratedAvg f p.1 p.2 t|) ''
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1))) atTop (𝓝 0),
      ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        Tendsto (iteratedAvg f p.1 p.2) atTop (𝓝 0)
    ] := by
  tfae_have 1 → 2 := fun h ↦
    tendsto_y2_zero_of_tendsto_zeroInitSol hf ((h 0 0).congr (canonicalSol_zero_init a b f))
  tfae_have 2 → 1 := fun hy2 ξ₀ ξ₁ ↦ by
    have hsum : Tendsto (fun t ↦ homSol a b ξ₀ ξ₁ t + zeroInitSol a b f t) atTop (𝓝 0) := by
      simpa only [add_zero] using
        (tendsto_homSol_zero ha hb ξ₀ ξ₁).add (tendsto_zeroInitSol_zero_of_tendsto_y2 ha hb hf hy2)
    exact hsum.congr fun t ↦ (canonicalSol_def a b f ξ₀ ξ₁ t).symm
  tfae_have 2 → 3 := tendsto_sSup_iteratedAvg_zero_of_tendsto_y2 hf
  tfae_have 3 → 4 := fun hsup p hp ↦
    tendsto_zero_of_abs_le_sup _ hsup fun t ht ↦ abs_iteratedAvg_le_supIteratedAvg hf ht hp
  tfae_have 4 → 3 := tendsto_sSup_iteratedAvg_zero hf
  tfae_have 4 → 2 := tendsto_y2_zero_of_pointwise_iteratedAvg hf
  tfae_finish

/-- **Main Convergence Equivalence (`thm.xxprxprprfintint`, Carathéodory solution form)**:
four-way equivalence stated across all second-order Carathéodory solutions `x` with initial data
`(ξ₀, ξ₁) ∈ ℝ²`. -/
theorem tfae_tendsto_isSecondOrderCaratheodorySol_y2_iteratedAvg {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    List.TFAE [
      ∀ ξ₀ ξ₁ : ℝ, ∀ x : ℝ → ℝ, IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x →
        Tendsto x atTop (𝓝 0),
      Tendsto (y2 f) atTop (𝓝 0),
      Tendsto (fun t ↦ sSup ((fun p : ℝ × ℝ ↦ |iteratedAvg f p.1 p.2 t|) ''
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1))) atTop (𝓝 0),
      ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        Tendsto (iteratedAvg f p.1 p.2) atTop (𝓝 0)
    ] := by
  have hcan := tfae_tendsto_canonicalSol_y2_iteratedAvg ha hb hf
  have h1iff : (∀ ξ₀ ξ₁ : ℝ, ∀ x : ℝ → ℝ, IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x →
      Tendsto x atTop (𝓝 0)) ↔
      ∀ ξ₀ ξ₁ : ℝ, Tendsto (canonicalSol a b f ξ₀ ξ₁) atTop (𝓝 0) :=
    ⟨fun h ξ₀ ξ₁ ↦ h ξ₀ ξ₁ _ (canonicalSol_isSecondOrderCaratheodorySol a b hf ξ₀ ξ₁),
      fun h ξ₀ ξ₁ x hx ↦ (h ξ₀ ξ₁).congr' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
        (eqOn_canonicalSol_of_isSecondOrderCaratheodorySol hx ht).symm)⟩
  tfae_have 1 ↔ 2 := h1iff.trans (hcan.out 1 2)
  tfae_have 2 ↔ 3 := hcan.out 2 3
  tfae_have 3 ↔ 4 := hcan.out 3 4
  tfae_finish

/-- Equivalence `(i) ↔ (ii)` of `thm.xxprxprprfintint` for `canonicalSol`. -/
theorem tendsto_canonicalSol_iff_tendsto_y2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    (∀ ξ₀ ξ₁ : ℝ, Tendsto (canonicalSol a b f ξ₀ ξ₁) atTop (𝓝 0)) ↔ Tendsto (y2 f) atTop (𝓝 0) :=
  (tfae_tendsto_canonicalSol_y2_iteratedAvg ha hb hf).out 1 2

/-- Equivalence `(i) ↔ (iii)` of `thm.xxprxprprfintint` for `canonicalSol`. -/
theorem tendsto_canonicalSol_iff_tendsto_sSup_iteratedAvg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    (∀ ξ₀ ξ₁ : ℝ, Tendsto (canonicalSol a b f ξ₀ ξ₁) atTop (𝓝 0)) ↔
      Tendsto (fun t ↦ sSup ((fun p : ℝ × ℝ ↦ |iteratedAvg f p.1 p.2 t|) ''
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1))) atTop (𝓝 0) :=
  (tfae_tendsto_canonicalSol_y2_iteratedAvg ha hb hf).out 1 3

/-- Equivalence `(i) ↔ (iv)` of `thm.xxprxprprfintint` for `canonicalSol`. -/
theorem tendsto_canonicalSol_iff_tendsto_iteratedAvg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    (∀ ξ₀ ξ₁ : ℝ, Tendsto (canonicalSol a b f ξ₀ ξ₁) atTop (𝓝 0)) ↔
      ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, Tendsto (iteratedAvg f p.1 p.2) atTop (𝓝 0) :=
  (tfae_tendsto_canonicalSol_y2_iteratedAvg ha hb hf).out 1 4

/-- Equivalence `(i) ↔ (ii)` of `thm.xxprxprprfintint` for Carathéodory solutions. -/
theorem tendsto_isSecondOrderCaratheodorySol_iff_tendsto_y2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    (∀ ξ₀ ξ₁ : ℝ, ∀ x : ℝ → ℝ, IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x →
      Tendsto x atTop (𝓝 0)) ↔ Tendsto (y2 f) atTop (𝓝 0) :=
  (tfae_tendsto_isSecondOrderCaratheodorySol_y2_iteratedAvg ha hb hf).out 1 2

/-- Equivalence `(i) ↔ (iii)` of `thm.xxprxprprfintint` for Carathéodory solutions. -/
theorem tendsto_isSecondOrderCaratheodorySol_iff_tendsto_sSup_iteratedAvg {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    (∀ ξ₀ ξ₁ : ℝ, ∀ x : ℝ → ℝ, IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x →
      Tendsto x atTop (𝓝 0)) ↔
      Tendsto (fun t ↦ sSup ((fun p : ℝ × ℝ ↦ |iteratedAvg f p.1 p.2 t|) ''
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1))) atTop (𝓝 0) :=
  (tfae_tendsto_isSecondOrderCaratheodorySol_y2_iteratedAvg ha hb hf).out 1 3

/-- Equivalence `(i) ↔ (iv)` of `thm.xxprxprprfintint` for Carathéodory solutions. -/
theorem tendsto_isSecondOrderCaratheodorySol_iff_tendsto_iteratedAvg {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    (∀ ξ₀ ξ₁ : ℝ, ∀ x : ℝ → ℝ, IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x →
      Tendsto x atTop (𝓝 0)) ↔
      ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, Tendsto (iteratedAvg f p.1 p.2) atTop (𝓝 0) :=
  (tfae_tendsto_isSecondOrderCaratheodorySol_y2_iteratedAvg ha hb hf).out 1 4

/-- Equivalence `(ii) ↔ (iii)` of `thm.xxprxprprfintint`. -/
theorem tendsto_y2_iff_tendsto_sSup_iteratedAvg {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    Tendsto (y2 f) atTop (𝓝 0) ↔ Tendsto (fun t ↦ sSup ((fun p : ℝ × ℝ ↦
      |iteratedAvg f p.1 p.2 t|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1))) atTop (𝓝 0) :=
  (tfae_tendsto_canonicalSol_y2_iteratedAvg zero_lt_one zero_lt_one hf).out 2 3

/-- Equivalence `(ii) ↔ (iv)` of `thm.xxprxprprfintint`. -/
theorem tendsto_y2_iff_tendsto_iteratedAvg {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    Tendsto (y2 f) atTop (𝓝 0) ↔
      ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, Tendsto (iteratedAvg f p.1 p.2) atTop (𝓝 0) :=
  (tfae_tendsto_canonicalSol_y2_iteratedAvg zero_lt_one zero_lt_one hf).out 2 4

/-! ### 4. Upper-Limit Trichotomy in Terms of `limsupAbs (y2 f)` -/

private lemma bdd_canonicalSol_iff_bdd_zeroInitSol {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) (ξ₀ ξ₁ : ℝ) :
    (∃ B > 0, ∀ t ≥ 0, |canonicalSol a b f ξ₀ ξ₁ t| ≤ B) ↔
      ∃ B > 0, ∀ t ≥ 0, |zeroInitSol a b f t| ≤ B := by
  have hhom_cont : ContinuousOn (homSol a b ξ₀ ξ₁) (Set.Ici 0) := by
    rw [show homSol a b ξ₀ ξ₁ = fun t ↦ canonicalSol a b f ξ₀ ξ₁ t - zeroInitSol a b f t from
      funext fun t ↦ by rw [canonicalSol_def]; ring]
    exact (continuousOn_canonicalSol a b hf ξ₀ ξ₁).sub (continuousOn_zeroInitSol a b hf)
  obtain ⟨Bh, _, hBh⟩ :=
    bdd_of_continuousOn_Ici_of_tendsto_zero hhom_cont (tendsto_homSol_zero ha hb ξ₀ ξ₁)
  refine ⟨fun ⟨Bx, _, hBx⟩ ↦ ⟨Bx + Bh + 1, by positivity, fun t ht ↦ ?_⟩,
    fun ⟨Bx0, _, hBx0⟩ ↦ ⟨Bh + Bx0 + 1, by positivity, fun t ht ↦ ?_⟩⟩
  · rw [show zeroInitSol a b f t = canonicalSol a b f ξ₀ ξ₁ t - homSol a b ξ₀ ξ₁ t by
      rw [canonicalSol_def]; ring]
    exact (abs_sub _ _).trans (by linarith [hBx t ht, hBh t ht])
  · rw [canonicalSol_def]
    exact (abs_add_le _ _).trans (by linarith [hBh t ht, hBx0 t ht])

private lemma tendsto_zeroInitSol_of_tendsto_canonicalSol {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} {ξ₀ ξ₁ : ℝ} (hlim : Tendsto (canonicalSol a b f ξ₀ ξ₁) atTop (𝓝 0)) :
    Tendsto (zeroInitSol a b f) atTop (𝓝 0) :=
  (by simpa only [sub_zero] using hlim.sub (tendsto_homSol_zero ha hb ξ₀ ξ₁) :
    Tendsto (fun t ↦ canonicalSol a b f ξ₀ ξ₁ t - homSol a b ξ₀ ξ₁ t) atTop (𝓝 0)).congr
    fun t ↦ by rw [canonicalSol_def]; ring

/-- Convergence case `(i)` of the `y₂` upper-limit trichotomy for Carathéodory solutions:
if `limsupAbs (y2 f) = 0`, then `limsupAbs x = 0`. -/
theorem limsupAbs_eq_zero_of_limsupAbs_y2_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {ξ₀ ξ₁ : ℝ} {x : ℝ → ℝ}
    (hx : IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x) (hy2 : limsupAbs (y2 f) = 0) :
    limsupAbs x = 0 := by
  rw [limsupAbs_eq_zero_iff] at hy2 ⊢
  exact (tendsto_isSecondOrderCaratheodorySol_iff_tendsto_y2 ha hb hf).mpr hy2 ξ₀ ξ₁ x hx

/-- Bounded non-convergent case `(ii)` of the `y₂` upper-limit trichotomy for Carathéodory
solutions: if `0 < limsupAbs (y2 f)` and `limsupAbs (y2 f) < ⊤`, then `0 < limsupAbs x < ⊤`. -/
theorem limsupAbs_pos_and_lt_top_of_limsupAbs_y2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {ξ₀ ξ₁ : ℝ} {x : ℝ → ℝ}
    (hx : IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x)
    (hy2_pos : 0 < limsupAbs (y2 f)) (hy2_lt : limsupAbs (y2 f) < ⊤) :
    0 < limsupAbs x ∧ limsupAbs x < ⊤ := by
  rw [limsupAbs_eq_canonicalSol hx]
  refine ⟨?_, ?_⟩
  · rw [pos_iff_ne_zero]; intro h0
    have hlim_y2 := tendsto_y2_zero_of_tendsto_zeroInitSol hf
      (tendsto_zeroInitSol_of_tendsto_canonicalSol ha hb (limsupAbs_eq_zero_iff.mp h0))
    exact hy2_pos.ne' (limsupAbs_eq_zero_iff.mpr hlim_y2)
  · rw [limsupAbs_lt_top_iff_bdd (continuousOn_canonicalSol a b hf ξ₀ ξ₁)]
    exact (bdd_canonicalSol_iff_bdd_zeroInitSol ha hb hf ξ₀ ξ₁).mpr
      (bdd_zeroInitSol_of_bdd_y2 ha hb hf
        ((limsupAbs_lt_top_iff_bdd (continuousOn_y2 hf)).mp hy2_lt))

/-- Unbounded case `(iii)` of the `y₂` upper-limit trichotomy for Carathéodory solutions:
if `limsupAbs (y2 f) = ⊤`, then `limsupAbs x = ⊤`. -/
theorem limsupAbs_eq_top_of_limsupAbs_y2_eq_top {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {ξ₀ ξ₁ : ℝ} {x : ℝ → ℝ}
    (hx : IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x) (hy2 : limsupAbs (y2 f) = ⊤) :
    limsupAbs x = ⊤ := by
  rw [limsupAbs_eq_canonicalSol hx, ← not_lt_top_iff]; intro hlt
  have hcan_bdd := (limsupAbs_lt_top_iff_bdd (continuousOn_canonicalSol a b hf ξ₀ ξ₁)).mp hlt
  have hy2_bdd := bdd_y2_of_bdd_zeroInitSol hf
    ((bdd_canonicalSol_iff_bdd_zeroInitSol ha hb hf ξ₀ ξ₁).mp hcan_bdd)
  exact (not_lt_top_iff.mpr hy2) ((limsupAbs_lt_top_iff_bdd (continuousOn_y2 hf)).mpr hy2_bdd)

/-- Complete asymptotic trichotomy in terms of `limsupAbs (y2 f)` for any Carathéodory solution
`x` of `x'' + a x' + b x = f` with `a > 0, b > 0`. -/
theorem limsupAbs_isSecondOrderCaratheodorySol_trichotomy {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {ξ₀ ξ₁ : ℝ} {x : ℝ → ℝ}
    (hx : IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x) :
    (limsupAbs (y2 f) = 0 → limsupAbs x = 0) ∧
    (0 < limsupAbs (y2 f) → limsupAbs (y2 f) < ⊤ → 0 < limsupAbs x ∧ limsupAbs x < ⊤) ∧
    (limsupAbs (y2 f) = ⊤ → limsupAbs x = ⊤) :=
  ⟨limsupAbs_eq_zero_of_limsupAbs_y2_eq_zero ha hb hf hx,
   limsupAbs_pos_and_lt_top_of_limsupAbs_y2 ha hb hf hx,
   limsupAbs_eq_top_of_limsupAbs_y2_eq_top ha hb hf hx⟩

/-- Complete asymptotic trichotomy in terms of `limsupAbs (y2 f)` for `canonicalSol a b f ξ₀ ξ₁`. -/
theorem limsupAbs_canonicalSol_trichotomy {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) (ξ₀ ξ₁ : ℝ) :
    (limsupAbs (y2 f) = 0 → limsupAbs (canonicalSol a b f ξ₀ ξ₁) = 0) ∧
    (0 < limsupAbs (y2 f) → limsupAbs (y2 f) < ⊤ →
      0 < limsupAbs (canonicalSol a b f ξ₀ ξ₁) ∧ limsupAbs (canonicalSol a b f ξ₀ ξ₁) < ⊤) ∧
    (limsupAbs (y2 f) = ⊤ → limsupAbs (canonicalSol a b f ξ₀ ξ₁) = ⊤) :=
  limsupAbs_isSecondOrderCaratheodorySol_trichotomy ha hb hf
    (canonicalSol_isSecondOrderCaratheodorySol a b hf ξ₀ ξ₁)

/-! ### 5. Upper-Limit Trichotomy in Terms of `limsupSupIteratedAvg f` -/

/-- Convergence case `(i)` of the `F` upper-limit trichotomy for Carathéodory solutions:
if `limsupSupIteratedAvg f = 0`, then `limsupAbs x = 0`. -/
theorem limsupAbs_eq_zero_of_limsupSupIteratedAvg_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {ξ₀ ξ₁ : ℝ} {x : ℝ → ℝ}
    (hx : IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x) (hF : limsupSupIteratedAvg f = 0) :
    limsupAbs x = 0 := by
  rw [limsupSupIteratedAvg_eq_zero_iff] at hF
  rw [limsupAbs_eq_zero_iff]
  exact (tendsto_isSecondOrderCaratheodorySol_iff_tendsto_sSup_iteratedAvg ha hb hf).mpr
    hF ξ₀ ξ₁ x hx

/-- Bounded non-convergent case `(ii)` of the `F` upper-limit trichotomy for Carathéodory
solutions: if `0 < limsupSupIteratedAvg f < ⊤`, then `0 < limsupAbs x < ⊤`. -/
theorem limsupAbs_pos_and_lt_top_of_limsupSupIteratedAvg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {ξ₀ ξ₁ : ℝ} {x : ℝ → ℝ}
    (hx : IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x)
    (hF_pos : 0 < limsupSupIteratedAvg f) (hF_lt : limsupSupIteratedAvg f < ⊤) :
    0 < limsupAbs x ∧ limsupAbs x < ⊤ := by
  rw [limsupAbs_eq_canonicalSol hx]
  refine ⟨?_, ?_⟩
  · rw [pos_iff_ne_zero]; intro h0
    have hlim_y2 := tendsto_y2_zero_of_tendsto_zeroInitSol hf
      (tendsto_zeroInitSol_of_tendsto_canonicalSol ha hb (limsupAbs_eq_zero_iff.mp h0))
    exact hF_pos.ne' (limsupSupIteratedAvg_eq_zero_iff.mpr
      (tendsto_sSup_iteratedAvg_zero_of_tendsto_y2 hf hlim_y2))
  · rw [limsupAbs_lt_top_iff_bdd (continuousOn_canonicalSol a b hf ξ₀ ξ₁)]
    exact (bdd_canonicalSol_iff_bdd_zeroInitSol ha hb hf ξ₀ ξ₁).mpr
      (bdd_zeroInitSol_of_bdd_iteratedAvg ha hb hf
        ((limsupSupIteratedAvg_lt_top_iff_bdd hf).mp hF_lt))

/-- Unbounded case `(iii)` of the `F` upper-limit trichotomy for Carathéodory solutions:
if `limsupSupIteratedAvg f = ⊤`, then `limsupAbs x = ⊤`. -/
theorem limsupAbs_eq_top_of_limsupSupIteratedAvg_eq_top {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {ξ₀ ξ₁ : ℝ} {x : ℝ → ℝ}
    (hx : IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x) (hF : limsupSupIteratedAvg f = ⊤) :
    limsupAbs x = ⊤ := by
  rw [← not_lt_top_iff]; intro hlt
  obtain ⟨B, hB_pos, hB⟩ :=
    (limsupAbs_lt_top_iff_bdd (continuousOn_of_isSecondOrderCaratheodorySol hx)).mp hlt
  obtain ⟨M₀, _, hM₀⟩ := iteratedAvg_bound_on_compact hf (by norm_num : (0 : ℝ) ≤ 2)
  have hF_bdd : ∃ M > 0, ∀ t ≥ 0, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      |iteratedAvg f p.1 p.2 t| ≤ M := by
    refine ⟨max M₀ ((4 + 2 * |a| + |b|) * B) + 1, by positivity, fun t ht p hp ↦ ?_⟩
    rcases le_total t 2 with ht2 | ht2
    · exact (hM₀ t ⟨ht, ht2⟩ p hp).trans ((le_max_left _ _).trans (by linarith))
    · rw [iteratedAvg_eq_of_isSecondOrderCaratheodorySol hx hp.1 hp.2 ht2]
      exact (abs_four_term_combo_le (g := x) (t := t) (c₁ := a) (c₂ := b) hp hB_pos.le
        fun r hr ↦ hB r (by linarith)).trans
        ((le_max_right M₀ ((4 + 2 * |a| + |b|) * B)).trans (le_add_of_nonneg_right zero_le_one))
  exact (not_lt_top_iff.mpr hF) ((limsupSupIteratedAvg_lt_top_iff_bdd hf).mpr hF_bdd)

/-- Complete asymptotic trichotomy in terms of `limsupSupIteratedAvg f` for any Carathéodory
solution `x` of `x'' + a x' + b x = f` with `a > 0, b > 0`. -/
theorem limsupAbs_isSecondOrderCaratheodorySol_trichotomy_iteratedAvg {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    {ξ₀ ξ₁ : ℝ} {x : ℝ → ℝ} (hx : IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x) :
    (limsupSupIteratedAvg f = 0 → limsupAbs x = 0) ∧
    (0 < limsupSupIteratedAvg f → limsupSupIteratedAvg f < ⊤ → 0 < limsupAbs x ∧ limsupAbs x < ⊤) ∧
    (limsupSupIteratedAvg f = ⊤ → limsupAbs x = ⊤) :=
  ⟨limsupAbs_eq_zero_of_limsupSupIteratedAvg_eq_zero ha hb hf hx,
   limsupAbs_pos_and_lt_top_of_limsupSupIteratedAvg ha hb hf hx,
   limsupAbs_eq_top_of_limsupSupIteratedAvg_eq_top ha hb hf hx⟩

/-- Complete asymptotic trichotomy in terms of `limsupSupIteratedAvg f` for `canonicalSol`. -/
theorem limsupAbs_canonicalSol_trichotomy_iteratedAvg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) (ξ₀ ξ₁ : ℝ) :
    (limsupSupIteratedAvg f = 0 → limsupAbs (canonicalSol a b f ξ₀ ξ₁) = 0) ∧
    (0 < limsupSupIteratedAvg f → limsupSupIteratedAvg f < ⊤ →
      0 < limsupAbs (canonicalSol a b f ξ₀ ξ₁) ∧ limsupAbs (canonicalSol a b f ξ₀ ξ₁) < ⊤) ∧
    (limsupSupIteratedAvg f = ⊤ → limsupAbs (canonicalSol a b f ξ₀ ξ₁) = ⊤) :=
  limsupAbs_isSecondOrderCaratheodorySol_trichotomy_iteratedAvg ha hb hf
    (canonicalSol_isSecondOrderCaratheodorySol a b hf ξ₀ ξ₁)

end Papers.arxiv_2603_25545

end
