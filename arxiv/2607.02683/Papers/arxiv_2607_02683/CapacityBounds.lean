module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonino Favano, Mohammadamin Baniasadi,
   Ian Zieder, Luca Barletta, Alex Dytso, "The Binomial Channel: On Capacity, Optimal Inputs,
   and Beta-Binomial Approximation", arXiv:2607.02683 (v2), https://arxiv.org/abs/2607.02683v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2607_02683.BetaBinomialMixtures
public import Papers.arxiv_2607_02683.Defs
public import Papers.arxiv_2607_02683.EntropyBounds
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import PaperLib.Probability.Distributions.EquilibriumArcsine
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Papers.arxiv_2607_02683.XieBarron

/-!
# The Binomial Channel: Asymptotic Capacity Bounds, Gap Bounds, and Scaling

Reference digamma and asymptotic capacity lower bounds (Theorem 2, Section V-A and Appendix E),
counterexample to the literal interior-atom typo in Equation (231), asymptotic Xie–Barron
capacity upper bound (Theorem 3, Section V-A and Appendix F), upper-bound difference $\Delta(n)$,
capacity gap bounds (Proposition 6, Section V-C), and exact $C(n) = \frac{1}{2}
\log\frac{n\pi}{2e} + o(1)$ and $\exp(C(n)) = \Theta(\sqrt{n})$ scaling for Favano,
Baniasadi, Zieder, Barletta, and Dytso, *The Binomial Channel: On Capacity, Optimal Inputs, and
Beta-Binomial Approximation* (`arXiv:2607.02683v2`), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_02683

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology unitInterval

/-! ### 3. Reference mutual-information and capacity lower bounds (Section V-A & Appendix E) -/

/-- Residual term $r_{\mathrm{LB}}(n)$ in the asymptotic capacity lower bound (Eq. (78)). -/
noncomputable def capacityLBResidual (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * log (1 + 1 / (3 * (n : ℝ))) - log (1 + 1 / √(3 * (n : ℝ) + 1)) - 1 / ((n : ℝ) + 1)

theorem capacityLBResidual_def (n : ℕ) : capacityLBResidual n =
    (1 / 2 : ℝ) * log (1 + 1 / (3 * (n : ℝ))) - log (1 + 1 / √(3 * (n : ℝ) + 1)) -
      1 / ((n : ℝ) + 1) := by rfl

/-- Asymptotic capacity lower bound $\underline{C}(n)$. -/
noncomputable def capacityAsympLB (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1)) + capacityLBResidual n

theorem capacityAsympLB_def (n : ℕ) : capacityAsympLB n =
    (1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1)) + capacityLBResidual n := by rfl

private lemma poisson_log_integral {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ θ in (0 : ℝ)..π, log (1 - 2 * r * cos (2 * θ) + r ^ 2) = 0 := by
  let F (θ s : ℝ) : ℝ := log (1 - 2 * s * cos (2 * θ) + s ^ 2)
  let Ft (θ s : ℝ) : ℝ := (-2 * cos (2 * θ) + 2 * s) / (1 - 2 * s * cos (2 * θ) + s ^ 2)
  let H (s : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, F θ s
  have hden_pos {θ s : ℝ} (hs : |s| < 1) : 0 < 1 - 2 * s * cos (2 * θ) + s ^ 2 := by
    have := neg_one_le_cos (2 * θ); have := cos_le_one (2 * θ)
    have hsq : 0 < (1 - |s|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hs)
    rcases le_total 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0] at hsq; nlinarith
    · rw [abs_of_nonpos hs0] at hsq; nlinarith
  have hH_deriv (s₀ : ℝ) (hs₀ : s₀ ∈ Ioo (-1 : ℝ) 1) : HasDerivAt H 0 s₀ := by
    have habs₀ : |s₀| < 1 := abs_lt.mpr hs₀
    set δ : ℝ := (1 - |s₀|) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hmem_abs {s : ℝ} (hs : s ∈ Icc (s₀ - δ) (s₀ + δ)) : |s| < 1 := by
      have := le_abs_self s₀; have := neg_le_abs s₀; have hδ' : δ = (1 - |s₀|) / 2 := rfl
      rw [abs_lt] at habs₀ ⊢; constructor <;> linarith [hs.1, hs.2]
    have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 π ×ˢ Icc (s₀ - δ) (s₀ + δ)) := by
      refine ContinuousOn.log (by fun_prop) ?_
      rintro ⟨θ, s⟩ ⟨_, hs⟩; exact (hden_pos (hmem_abs hs)).ne'
    have hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc 0 π ×ˢ Icc (s₀ - δ) (s₀ + δ)) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      rintro ⟨θ, s⟩ ⟨_, hs⟩; exact (hden_pos (hmem_abs hs)).ne'
    have hpderiv (θ : ℝ) (_ : θ ∈ Icc 0 π) (s : ℝ) (hs : s ∈ Icc (s₀ - δ) (s₀ + δ)) :
        HasDerivAt (fun τ ↦ F θ τ) (Ft θ s) s :=
      ((((hasDerivAt_const s (1 : ℝ)).sub
        (((hasDerivAt_id' s).const_mul 2).mul_const (cos (2 * θ)))).add
        ((hasDerivAt_id' s).pow 2)).congr_deriv (by ring)).log (hden_pos (hmem_abs hs)).ne'
    have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn hδ hF_cont hFt_cont
      hpderiv ⟨le_rfl, pi_pos.le⟩ (Eventually.of_forall fun _ ↦ ⟨pi_pos.le, le_rfl⟩)
      (hasDerivAt_const s₀ π)
    have hint0 : ∫ θ in (0 : ℝ)..π, Ft θ s₀ = 0 := by
      rcases eq_or_ne s₀ 0 with rfl | hsne
      · have hft0 : (fun θ ↦ Ft θ 0) = fun θ ↦ -2 * cos (2 * θ) := by ext θ; simp [Ft]
        rw [hft0]
        have hd : ∀ θ ∈ uIcc (0 : ℝ) π, HasDerivAt (fun u ↦ -sin (2 * u)) (-2 * cos (2 * θ)) θ :=
          fun θ _ ↦ ((((hasDerivAt_id' θ).const_mul 2).sin).neg).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun θ ↦ -2 * cos (2 * θ)).intervalIntegrable _ _)]
        simp [sin_two_mul]
      · let A (θ : ℝ) : ℝ := -(1 / s₀) * arctan (s₀ * sin (2 * θ) / (1 - s₀ * cos (2 * θ)))
        have hd : ∀ θ ∈ uIcc (0 : ℝ) π, HasDerivAt A (Ft θ s₀) θ := fun θ _ ↦ by
          have hv_pos : 0 < 1 - s₀ * cos (2 * θ) := by
            have := cos_le_one (2 * θ); have := neg_one_le_cos (2 * θ); rw [abs_lt] at habs₀
            rcases le_total 0 s₀ with hs0 | hs0 <;> nlinarith
          have hu : HasDerivAt (fun t ↦ s₀ * sin (2 * t)) (2 * s₀ * cos (2 * θ)) θ :=
            ((((hasDerivAt_id' θ).const_mul 2).sin).const_mul s₀).congr_deriv (by ring)
          have hv : HasDerivAt (fun t ↦ 1 - s₀ * cos (2 * t)) (2 * s₀ * sin (2 * θ)) θ :=
            ((hasDerivAt_const θ (1 : ℝ)).sub
              ((((hasDerivAt_id' θ).const_mul 2).cos).const_mul s₀)).congr_deriv (by ring)
          refine (((hasDerivAt_arctan _).comp θ (hu.div hv hv_pos.ne')).const_mul
            (-(1 / s₀))).congr_deriv ?_
          dsimp [Ft]
          have hden := (hden_pos habs₀ (θ := θ)).ne'
          have h1sq : 1 + (s₀ * sin (2 * θ) / (1 - s₀ * cos (2 * θ))) ^ 2 =
              (1 - 2 * s₀ * cos (2 * θ) + s₀ ^ 2) / (1 - s₀ * cos (2 * θ)) ^ 2 := by
            rw [div_pow, one_add_div (pow_ne_zero 2 hv_pos.ne'), mul_pow, sin_sq (2 * θ)]
            congr 1; ring
          rw [h1sq]
          field_simp [hv_pos.ne', hsne, hden]
          rw [sin_sq (2 * θ)]; ring
        have hcont_ft : Continuous fun θ : ℝ ↦ Ft θ s₀ :=
          Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ (hden_pos habs₀ (θ := θ)).ne'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_ft.intervalIntegrable _ _)]
        dsimp [A]
        rw [mul_zero, sin_zero, mul_zero, zero_div, arctan_zero, mul_zero, sub_zero,
          show 2 * π = π + π by ring, sin_add, sin_pi, mul_zero, zero_mul, add_zero,
          mul_zero, zero_div, arctan_zero, mul_zero]
    rw [hint0, mul_zero, add_zero] at hleib
    exact hleib
  have hH0 : H 0 = 0 := by simp [H, F]
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact hH0
  · change H r = 0
    set Hval : ℝ → ℝ := H
    have hHval_deriv : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt Hval 0 s := hH_deriv
    have hHval0 : Hval 0 = 0 := hH0
    clear_value Hval
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope Hval (fun _ ↦ (0 : ℝ)) hr_pos
      (fun s hs ↦ (hHval_deriv s
        ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hr1⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ hHval_deriv s ⟨by linarith [hs.1], lt_trans hs.2 hr1⟩)
    rw [hHval0, sub_zero, sub_zero, eq_div_iff hr_pos.ne', zero_mul] at hslope
    exact hslope.symm

/-- Exact reference variance-log integral (Appendix E, Eqs. (225)–(226)):
$\mathbb{E}[\log(n X_r (1 - X_r) + 1 / 12)] = 2 \log((1 + \sqrt{3 n + 1}) / (4 \sqrt{3}))$. -/
theorem integral_log_variance_refInputMeasure (n : ℕ) :
    ∫ x : unitInterval, log ((n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) + 1 / 12) ∂refInputMeasure =
      2 * log ((1 + √(3 * (n : ℝ) + 1)) / (4 * √3)) := by
  let g (t : ℝ) : ℝ := log ((n : ℝ) * t * (1 - t) + 1 / 12)
  let h (u : ℝ) : ℝ := log ((n : ℝ) * (1 - u ^ 2) / 4 + 1 / 12)
  have hmap1 : ∫ x : unitInterval, g (x : ℝ) ∂refInputMeasure = ∫ t : ℝ, g t ∂arcsineMeasure := by
    rw [← (MeasurableEmbedding.subtype_coe measurableSet_Icc).integral_map,
      map_subtype_val_refInputMeasure]
  have hgh (t : ℝ) : g t = h (2 * t - 1) := by dsimp [g, h]; congr 1; ring
  have h_cont : ContinuousOn h (Icc (-1 : ℝ) 1) :=
    ContinuousOn.log (by fun_prop) fun u hu ↦ by
      have : 0 ≤ (n : ℝ) * (1 - u ^ 2) / 4 :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg n) (by nlinarith [hu.1, hu.2])) (by norm_num)
      linarith
  have h_int : Integrable h equilibriumArcsineMeasure :=
    integrable_equilibriumArcsineMeasure_of_continuousOn h_cont
  have hmap2 : ∫ t : ℝ, g t ∂arcsineMeasure = ∫ u : ℝ, h u ∂equilibriumArcsineMeasure := by
    simp_rw [hgh]; rw [equilibriumArcsineMeasure_eq_map_arcsineMeasure] at h_int ⊢
    exact (integral_map (by fun_prop : Measurable fun t : ℝ ↦ 2 * t - 1).aemeasurable
      h_int.aestronglyMeasurable).symm
  rw [hmap1, hmap2, integral_equilibriumArcsineMeasure_eq_integral_cos]
  set s : ℝ := √(3 * (n : ℝ) + 1)
  have hs1 : 1 ≤ s := Real.le_sqrt_of_sq_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hs_sq : s ^ 2 = 3 * (n : ℝ) + 1 := sq_sqrt (by positivity)
  set r : ℝ := (s - 1) / (1 + s)
  have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hc_pos : 0 < (1 + s) ^ 2 / 48 := by positivity
  have hfactor (θ : ℝ) : h (cos θ) = log ((1 + s) ^ 2 / 48) +
      log (1 - 2 * r * cos (2 * θ) + r ^ 2) := by
    dsimp [h]
    have := neg_one_le_cos (2 * θ); have := cos_le_one (2 * θ)
    have hpos2 : 0 < 1 - 2 * r * cos (2 * θ) + r ^ 2 := by
      nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
    rw [← log_mul hc_pos.ne' hpos2.ne']; congr 1
    have hcos : 1 - cos θ ^ 2 = (1 - cos (2 * θ)) / 2 := by have := cos_two_mul θ; linarith
    have hprod : (1 + s) ^ 2 * (1 - 2 * r * cos (2 * θ) + r ^ 2) =
        2 * (s ^ 2 + 1) - 2 * (s ^ 2 - 1) * cos (2 * θ) := by
      dsimp [r]; field_simp [(by linarith : 1 + s ≠ 0)]; ring
    rw [hcos, div_mul_eq_mul_div, hprod, hs_sq]; ring
  simp_rw [hfactor]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((Continuous.intervalIntegrable (by
        refine Continuous.log (by fun_prop) fun θ ↦ ?_
        have := neg_one_le_cos (2 * θ); have := cos_le_one (2 * θ)
        exact (by nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)] :
          0 < 1 - 2 * r * cos (2 * θ) + r ^ 2).ne') _ _)),
    poisson_log_integral hr0 hr1, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ pi_ne_zero]
  have h48 : (4 * √3) ^ 2 = 48 := by rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
  rw [← h48, ← div_pow, log_pow, Nat.cast_ofNat]

private lemma digamma_add_one_of_pos {x : ℝ} (hx : 0 < x) :
    Real.digamma (x + 1) = Real.digamma x + 1 / x :=
  Real.digamma_apply_add_one fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma digamma_add_half_le_log (y : ℕ) :
    Real.digamma ((y : ℝ) + 1 / 2) ≤ log ((y : ℝ) + 1 / 4) := by
  let φ (u : ℝ) : ℝ := 4 * u / (2 - u) - log ((1 + u) / (1 - u))
  have hφ_nn {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 2 / 3) : 0 ≤ φ u := by
    have hd : ∀ t ∈ Icc (0 : ℝ) (2 / 3), HasDerivAt φ
        (2 * t * (4 - 5 * t) / ((2 - t) ^ 2 * (1 - t ^ 2))) t := fun t ht ↦ by
      have ht2 : 0 < 2 - t := by linarith [ht.2]
      have ht1p : 0 < 1 + t := by linarith [ht.1]
      have ht1m : 0 < 1 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun s ↦ 4 * s / (2 - s)) (8 / (2 - t) ^ 2) t :=
        ((((hasDerivAt_id' t).const_mul 4).div
          ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id' t)) ht2.ne')).congr_deriv
          (by dsimp only [Pi.sub_apply]; field_simp [ht2.ne']; ring)
      have h2 : HasDerivAt (fun s ↦ log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
        have hq := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).div
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)) ht1m.ne'
        refine (hq.log (div_pos ht1p ht1m).ne').congr_deriv ?_
        dsimp only [Pi.div_apply, Pi.add_apply, Pi.sub_apply]
        field_simp [ht1p.ne', ht1m.ne', (by nlinarith [ht.1, ht.2] : 1 - t ^ 2 ≠ 0)]; ring
      exact (h1.sub h2).congr_deriv
        (by field_simp [ht2.ne', (by nlinarith [ht.1, ht.2] : 1 - t ^ 2 ≠ 0)]; ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 / 3))
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have hmem := interior_subset ht; rw [(hd t hmem).deriv]
        exact div_nonneg (mul_nonneg (by linarith [hmem.1]) (by linarith [hmem.2]))
          (mul_nonneg (sq_nonneg _) (by nlinarith [hmem.1, hmem.2]))
    simpa [φ] using hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  let d (k : ℕ) : ℝ := log ((k : ℝ) + 1 / 4) - Real.digamma ((k : ℝ) + 1 / 2)
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun k ↦ by
    dsimp [d]; push_cast
    rw [show (k : ℝ) + 1 + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring,
      digamma_add_one_of_pos (by positivity)]
    set u : ℝ := 1 / (2 * (k : ℝ) + 3 / 2)
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hu1 : u ≤ 2 / 3 := by
      dsimp [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hφ := hφ_nn hu0 hu1
    have eq1 : 4 * u / (2 - u) = 1 / ((k : ℝ) + 1 / 2) := by
      dsimp [u]; rw [div_eq_div_iff (by linarith) (by positivity)]
      field_simp [(by positivity : 2 * (k : ℝ) + 3 / 2 ≠ 0)]; ring
    have eq2 : (1 + u) / (1 - u) = ((k : ℝ) + 1 + 1 / 4) / ((k : ℝ) + 1 / 4) := by
      dsimp [u]; rw [div_eq_div_iff (by linarith) (by positivity)]
      field_simp [(by positivity : 2 * (k : ℝ) + 3 / 2 ≠ 0)]; ring
    dsimp [φ] at hφ; rw [eq1, eq2, log_div (by positivity) (by positivity)] at hφ; linarith
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ ↦ |log (1 - (1 / 4 : ℝ) / ((k : ℝ) + 1 / 2))| +
      1 / ((k : ℝ) + 1 / 2)) (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs]; dsimp [d]
      have h1 : log ((k : ℝ) + 1 / 4) - log ((k : ℝ) + 1 / 2) =
          log (1 - (1 / 4 : ℝ) / ((k : ℝ) + 1 / 2)) := by
        rw [← log_div (by positivity) (by positivity)]
        congr 1; field_simp [(by positivity : (k : ℝ) + 1 / 2 ≠ 0)]; ring
      have h2 := Real.abs_digamma_sub_log_le (show 0 < (k : ℝ) + 1 / 2 by positivity)
      calc |log ((k : ℝ) + 1 / 4) - Real.digamma ((k : ℝ) + 1 / 2)|
          ≤ |log ((k : ℝ) + 1 / 4) - log ((k : ℝ) + 1 / 2)| +
              |log ((k : ℝ) + 1 / 2) - Real.digamma ((k : ℝ) + 1 / 2)| := abs_sub_le _ _ _
        _ ≤ |log (1 - (1 / 4 : ℝ) / ((k : ℝ) + 1 / 2))| + 1 / ((k : ℝ) + 1 / 2) := by
            rw [h1, abs_sub_comm (log _)]; linarith
    · have hat : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1 / 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h0 := tendsto_const_nhds.div_atTop (a := (1 / 4 : ℝ)) hat
      have hlog0 : Tendsto (fun k : ℕ ↦ |log (1 - (1 / 4 : ℝ) / ((k : ℝ) + 1 / 2))|) atTop
          (𝓝 |log (1 - 0)|) :=
        continuous_abs.continuousAt.tendsto.comp
          ((continuousAt_log (by norm_num)).tendsto.comp (tendsto_const_nhds.sub h0))
      simpa using hlog0.add (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) hat)
  linarith [hd_anti.le_of_tendsto hd_lim y]

private lemma sum_refOutputMeasure_digamma : ∀ n : ℕ,
    ∑ y ∈ Finset.Iic n, (refOutputMeasure n).real {y} * Real.digamma ((y : ℝ) + 1 / 2) =
      Real.digamma ((n : ℝ) + 1) - 2 * log 2
  | 0 => by
    have hiic0 : Finset.Iic (0 : ℕ) = {0} := by ext; simp
    have hq0 : (refOutputMeasure 0).real {0} = 1 := by
      have h := sum_Iic_binomialOutput_real_singleton 0 refInputMeasure
      rw [binomialOutput_refInputMeasure, hiic0, Finset.sum_singleton] at h; exact h
    have hpsi : Real.digamma (1 / 2) = Real.digamma 1 - 2 * log 2 := by
      have hc := Complex.digamma_one_half
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.digamma_ofReal,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log zero_le_two] at hc
      have hr : Real.digamma (1 / 2) = -2 * log 2 - eulerMascheroniConstant :=
        Complex.ofReal_injective (by push_cast; simpa using hc)
      rw [hr, Real.digamma_one]; ring
    simpa [hiic0, hq0] using hpsi
  | n + 1 => by
    let q (m y : ℕ) : ℝ := (refOutputMeasure m).real {y}
    let f (z : ℕ) : ℝ := Real.digamma ((z : ℝ) + 1 / 2)
    have hrec1 {y : ℕ} (hy : y ≤ n) :
        ((y : ℝ) + 1 / 2) * q n y = ((y : ℝ) + 1) * q (n + 1) (y + 1) := by
      dsimp [q]
      rw [refOutputMeasure_real_singleton hy,
        refOutputMeasure_real_singleton (by omega : y + 1 ≤ n + 1), Nat.add_sub_add_right,
        show ((y + 1 : ℕ) : ℝ) + 1 / 2 = ((y : ℝ) + 1 / 2) + 1 by push_cast; ring,
        show ((y + 1 : ℕ) : ℝ) + 1 = ((y : ℝ) + 1) + 1 by push_cast; ring,
        Gamma_add_one (by positivity : (y : ℝ) + 1 / 2 ≠ 0),
        Gamma_add_one (by positivity : (y : ℝ) + 1 ≠ 0)]
      field_simp [pi_ne_zero, (Gamma_pos_of_pos (by positivity : 0 < (y : ℝ) + 1)).ne',
        (Gamma_pos_of_pos (by positivity : 0 < ((n - y : ℕ) : ℝ) + 1)).ne',
        (by positivity : (y : ℝ) + 1 ≠ 0)]
    have hrec2 {y : ℕ} (hy : y ≤ n) :
        (((n - y : ℕ) : ℝ) + 1 / 2) * q n y = (((n + 1 - y : ℕ) : ℝ)) * q (n + 1) y := by
      dsimp [q]
      rw [refOutputMeasure_real_singleton hy,
        refOutputMeasure_real_singleton (by omega : y ≤ n + 1),
        show n + 1 - y = (n - y) + 1 by omega,
        show (((n - y + 1 : ℕ) : ℝ)) + 1 / 2 = (((n - y : ℕ) : ℝ) + 1 / 2) + 1 by push_cast; ring,
        show (((n - y + 1 : ℕ) : ℝ)) + 1 = (((n - y : ℕ) : ℝ) + 1) + 1 by push_cast; ring,
        Gamma_add_one (by positivity : ((n - y : ℕ) : ℝ) + 1 / 2 ≠ 0),
        Gamma_add_one (by positivity : ((n - y : ℕ) : ℝ) + 1 ≠ 0)]
      have hcast : (((n - y + 1 : ℕ) : ℝ)) = ((n - y : ℕ) : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      field_simp [pi_ne_zero, (Gamma_pos_of_pos (by positivity : 0 < (y : ℝ) + 1)).ne',
        (Gamma_pos_of_pos (by positivity : 0 < ((n - y : ℕ) : ℝ) + 1)).ne',
        (by positivity : ((n - y : ℕ) : ℝ) + 1 ≠ 0)]
    have hs1 : ∑ y ∈ Finset.Iic n, (((n - y : ℕ) : ℝ) + 1 / 2) * q n y * f y =
        ∑ z ∈ Finset.Iic (n + 1), (((n + 1 - z : ℕ) : ℝ)) * q (n + 1) z * f z := by
      rw [show Finset.Iic (n + 1) = insert (n + 1) (Finset.Iic n) by ext; simp; omega,
        Finset.sum_insert (by simp), Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun y hy ↦ by rw [hrec2 (Finset.mem_Iic.mp hy)]
    have hs2 : ∑ y ∈ Finset.Iic n, ((y : ℝ) + 1 / 2) * q n y * f (y + 1) =
        ∑ z ∈ Finset.Iic (n + 1), (z : ℝ) * q (n + 1) z * f z := by
      rw [show Finset.Iic (n + 1) = insert 0 ((Finset.Iic n).image (· + 1)) by
        ext z; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_image]
        exact ⟨fun hz ↦ (eq_or_ne z 0).elim Or.inl fun hz0 ↦ Or.inr ⟨z - 1, by omega, by omega⟩,
          by rintro (rfl | ⟨y, hy, rfl⟩) <;> omega⟩,
        Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_mul, zero_add,
        Finset.sum_image fun _ _ _ _ h ↦ Nat.succ.inj h]
      exact Finset.sum_congr rfl fun y hy ↦ by
        rw [hrec1 (Finset.mem_Iic.mp hy)]; push_cast; rfl
    have hlhs : ((n : ℝ) + 1) * ∑ z ∈ Finset.Iic (n + 1), q (n + 1) z * f z =
        (∑ y ∈ Finset.Iic n, (((n - y : ℕ) : ℝ) + 1 / 2) * q n y * f y) +
          ∑ y ∈ Finset.Iic n, ((y : ℝ) + 1 / 2) * q n y * f (y + 1) := by
      rw [hs1, hs2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [Nat.cast_sub (Finset.mem_Iic.mp hz)]; push_cast; ring
    have hrhs : (∑ y ∈ Finset.Iic n, (((n - y : ℕ) : ℝ) + 1 / 2) * q n y * f y) +
        (∑ y ∈ Finset.Iic n, ((y : ℝ) + 1 / 2) * q n y * f (y + 1)) =
        ((n : ℝ) + 1) * (∑ y ∈ Finset.Iic n, q n y * f y) + 1 := by
      have hq_sum : ∑ y ∈ Finset.Iic n, q n y = 1 := by
        simpa [q, binomialOutput_refInputMeasure] using
          sum_Iic_binomialOutput_real_singleton n refInputMeasure
      have h1 : ∑ y ∈ Finset.Iic n, (((n : ℝ) + 1) * (q n y * f y) + q n y) =
          ((n : ℝ) + 1) * (∑ y ∈ Finset.Iic n, q n y * f y) + 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum]
      rw [← h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hf_step : f (y + 1) = f y + 1 / ((y : ℝ) + 1 / 2) := by
        dsimp [f]; rw [Nat.cast_add, Nat.cast_one, show (y : ℝ) + 1 + 1 / 2 = ((y : ℝ) + 1 / 2) + 1
          by ring, digamma_add_one_of_pos (by positivity)]
      rw [hf_step, Nat.cast_sub (Finset.mem_Iic.mp hy)]
      field_simp [(by positivity : (y : ℝ) + 1 / 2 ≠ 0)]; ring
    have heq := hlhs.trans hrhs
    rw [sum_refOutputMeasure_digamma n] at heq
    have hstep_psi : Real.digamma (((n + 1 : ℕ) : ℝ) + 1) =
        Real.digamma ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
      push_cast; exact digamma_add_one_of_pos (by positivity)
    change ∑ z ∈ Finset.Iic (n + 1), q (n + 1) z * f z = _
    rw [hstep_psi]
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    apply mul_left_cancel₀ hn1_ne
    calc ((n : ℝ) + 1) * ∑ z ∈ Finset.Iic (n + 1), q (n + 1) z * f z
        = ((n : ℝ) + 1) * (Real.digamma ((n : ℝ) + 1) - 2 * log 2) + 1 := heq
      _ = ((n : ℝ) + 1) * (Real.digamma ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) - 2 * log 2) := by
          field_simp [hn1_ne]; ring

private lemma log_add_one_third_sub_le_digamma (n : ℕ) :
    log ((n : ℝ) + 1 / 3) - 1 / ((n : ℝ) + 1) ≤ Real.digamma ((n : ℝ) + 1) := by
  let e (k : ℕ) : ℝ := Real.digamma ((k : ℝ) + 1) - log ((k : ℝ) + 1 / 3) + 1 / ((k : ℝ) + 1)
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    dsimp [e]; push_cast
    rw [show (k : ℝ) + 1 + 1 = ((k : ℝ) + 1) + 1 by ring, digamma_add_one_of_pos (by positivity)]
    have hlog : -(log ((k : ℝ) + 1 + 1 / 3) - log ((k : ℝ) + 1 / 3)) ≤
        -(1 / ((k : ℝ) + 4 / 3)) := by
      rw [← log_div (by positivity) (by positivity), ← log_inv, inv_div]
      refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
      field_simp [(by positivity : (k : ℝ) + 1 + 1 / 3 ≠ 0),
        (by positivity : (k : ℝ) + 4 / 3 ≠ 0)]; ring
    have hinv : 1 / ((k : ℝ) + 1 + 1) ≤ 1 / ((k : ℝ) + 4 / 3) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have he_lim : Tendsto e atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ ↦ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) +
      |log (1 - (2 / 3 : ℝ) / ((k : ℝ) + 1))|) (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs]; dsimp [e]
      have h1 : log ((k : ℝ) + 1) - log ((k : ℝ) + 1 / 3) =
          -log (1 - (2 / 3 : ℝ) / ((k : ℝ) + 1)) := by
        have hq : 1 - (2 / 3 : ℝ) / ((k : ℝ) + 1) = ((k : ℝ) + 1 / 3) / ((k : ℝ) + 1) := by
          field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
        rw [hq, log_div (by positivity) (by positivity)]; ring
      have h2 := Real.abs_digamma_sub_log_le (show 0 < (k : ℝ) + 1 by positivity)
      have h3 : |1 / ((k : ℝ) + 1)| = 1 / ((k : ℝ) + 1) := abs_of_pos (by positivity)
      calc |Real.digamma ((k : ℝ) + 1) - log ((k : ℝ) + 1 / 3) + 1 / ((k : ℝ) + 1)|
          = |(Real.digamma ((k : ℝ) + 1) - log ((k : ℝ) + 1)) +
              (log ((k : ℝ) + 1) - log ((k : ℝ) + 1 / 3)) + 1 / ((k : ℝ) + 1)| := by ring_nf
        _ ≤ |Real.digamma ((k : ℝ) + 1) - log ((k : ℝ) + 1)| +
              |log ((k : ℝ) + 1) - log ((k : ℝ) + 1 / 3)| + |1 / ((k : ℝ) + 1)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) +
              |log (1 - (2 / 3 : ℝ) / ((k : ℝ) + 1))| := by rw [h1, abs_neg, h3]; linarith
    · have hat : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h0 := tendsto_const_nhds.div_atTop (a := (2 / 3 : ℝ)) hat
      have hlog0 : Tendsto (fun k : ℕ ↦ |log (1 - (2 / 3 : ℝ) / ((k : ℝ) + 1))|) atTop
          (𝓝 |log (1 - 0)|) :=
        continuous_abs.continuousAt.tendsto.comp
          ((continuousAt_log (by norm_num)).tendsto.comp (tendsto_const_nhds.sub h0))
      have ht := tendsto_const_nhds.div_atTop (a := (1 : ℝ)) hat
      simpa using (ht.add ht).add hlog0
  linarith [he_anti.le_of_tendsto he_lim n]

/-- **Theorem 2 (Reference Digamma Bound)** (`\label{thm:capacity-lb}`, Eq. (76)): lower bound on
the Jeffreys/arcsine mutual information $I(X_r; Y_r)$ for all `n : ℕ`. -/
theorem refMutualInfo_ge_digamma (n : ℕ) :
    Real.digamma ((n : ℝ) + 1) - log (1 + √(3 * (n : ℝ) + 1)) +
      (1 / 2 : ℝ) * log (3 * π / (2 * exp 1)) ≤ binomialMutualInfo n refInputMeasure := by
  rw [binomialMutualInfo_eq_entropy_sub, binomialOutput_refInputMeasure]
  simp_rw [← binomialEntropy_def]
  let q (y : ℕ) : ℝ := (refOutputMeasure n).real {y}
  have hq_sum : ∑ y ∈ Finset.Iic n, q y = 1 := by
    simpa [q, binomialOutput_refInputMeasure] using
      sum_Iic_binomialOutput_real_singleton n refInputMeasure
  have hcond : ∫ x : unitInterval, binomialEntropy n x ∂refInputMeasure ≤
      (1 / 2 : ℝ) * log (2 * π * exp 1) + log ((1 + √(3 * (n : ℝ) + 1)) / (4 * √3)) := by
    let ub (x : unitInterval) : ℝ :=
      (1 / 2 : ℝ) * log (2 * π * exp 1) + (1 / 2 : ℝ) *
        log ((n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) + 1 / 12)
    have hub_eq (x : unitInterval) :
        (1 / 2 : ℝ) * log (2 * π * exp 1 * ((n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) + 1 / 12)) =
          ub x := by
      have hv : 0 < (n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) + 1 / 12 := by
        nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg x))
          (unitInterval.one_sub_nonneg x)]
      dsimp [ub]; rw [log_mul (by positivity) hv.ne']; ring
    have hint1 : Integrable (binomialEntropy n) refInputMeasure := by
      have hc : Continuous (fun x : unitInterval ↦ binomialEntropy n x) := by
        simp_rw [binomialEntropy_def, binomialKernel_real_singleton]; fun_prop
      exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint2 : Integrable (fun x : unitInterval ↦
        log ((n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) + 1 / 12)) refInputMeasure := by
      have hc : Continuous fun x : unitInterval ↦
          log ((n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) + 1 / 12) :=
        Continuous.log (by fun_prop) fun x ↦ (by
          nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg x))
            (unitInterval.one_sub_nonneg x)] : 0 < (n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) + 1 / 12).ne'
      exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    refine (integral_mono hint1 (integrable_const _ |>.add (hint2.const_mul _)) fun x ↦
      (binomialEntropy_le n x).trans_eq (hub_eq x)).trans_eq ?_
    dsimp [ub]
    rw [integral_add (integrable_const _) (hint2.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_log_variance_refInputMeasure]; ring
  have hout : log π + Real.digamma ((n : ℝ) + 1) - 2 * log 2 ≤
      ∑ y ∈ Finset.Iic n, negMulLog (q y) := by
    have hpt (y : ℕ) (hy : y ∈ Finset.Iic n) :
        q y * (log π + (1 / 2 : ℝ) * log ((y : ℝ) + 1 / 4) +
          (1 / 2 : ℝ) * log (((n - y : ℕ) : ℝ) + 1 / 4)) ≤ negMulLog (q y) := by
      have hy' := Finset.mem_Iic.mp hy
      have hq_pos : 0 < q y := ENNReal.toReal_pos
        ((refOutputMeasure_singleton_ne_zero_iff n y).mpr hy') (measure_ne_top _ _)
      have htail := refOutputMeasure_le_inv_pi_sqrt_quarter hy'
      rw [negMulLog, show -q y * log (q y) = q y * (-log (q y)) by ring, ← log_inv]
      refine mul_le_mul_of_nonneg_left ?_ hq_pos.le
      have hinv : π * √(((y : ℝ) + 1 / 4) * (((n - y : ℕ) : ℝ) + 1 / 4)) ≤ (q y)⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hq_pos]; simpa only [one_div] using htail
      have hlog_eq : log π + (1 / 2 : ℝ) * log ((y : ℝ) + 1 / 4) +
          (1 / 2 : ℝ) * log (((n - y : ℕ) : ℝ) + 1 / 4) =
          log (π * √(((y : ℝ) + 1 / 4) * (((n - y : ℕ) : ℝ) + 1 / 4))) := by
        rw [log_mul pi_pos.ne' (by positivity), log_sqrt (by positivity),
          log_mul (by positivity) (by positivity)]; ring
      exact hlog_eq.trans_le (log_le_log (by positivity) hinv)
    have hsymm : ∑ y ∈ Finset.Iic n, q y * log (((n - y : ℕ) : ℝ) + 1 / 4) =
        ∑ y ∈ Finset.Iic n, q y * log ((y : ℝ) + 1 / 4) :=
      Finset.sum_nbij (fun y ↦ n - y)
        (fun _ _ ↦ Finset.mem_Iic.mpr (Nat.sub_le n _))
        (fun y₁ hy₁ y₂ hy₂ h ↦ by
          dsimp at h; have := Finset.mem_Iic.mp hy₁; have := Finset.mem_Iic.mp hy₂; omega)
        (fun k hk ↦ ⟨n - k, Finset.mem_Iic.mpr (Nat.sub_le n k),
          Nat.sub_sub_self (Finset.mem_Iic.mp hk)⟩)
        fun y hy ↦ by
          have hy' := Finset.mem_Iic.mp hy; dsimp [q]
          rw [refOutputMeasure_real_singleton hy', refOutputMeasure_real_singleton (Nat.sub_le n y),
            Nat.sub_sub_self hy']; ring
    have hsum_lb : log π + ∑ y ∈ Finset.Iic n, q y * log ((y : ℝ) + 1 / 4) ≤
        ∑ y ∈ Finset.Iic n, negMulLog (q y) := by
      refine le_trans ?_ (Finset.sum_le_sum hpt)
      have hexp : ∑ y ∈ Finset.Iic n, q y * (log π + (1 / 2 : ℝ) * log ((y : ℝ) + 1 / 4) +
          (1 / 2 : ℝ) * log (((n - y : ℕ) : ℝ) + 1 / 4)) =
          (∑ y ∈ Finset.Iic n, q y) * log π +
            (1 / 2 : ℝ) * (∑ y ∈ Finset.Iic n, q y * log ((y : ℝ) + 1 / 4)) +
            (1 / 2 : ℝ) * ∑ y ∈ Finset.Iic n, q y * log (((n - y : ℕ) : ℝ) + 1 / 4) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, hq_sum, hsymm]; linarith
    have hdig : ∑ y ∈ Finset.Iic n, q y * Real.digamma ((y : ℝ) + 1 / 2) ≤
        ∑ y ∈ Finset.Iic n, q y * log ((y : ℝ) + 1 / 4) :=
      Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (digamma_add_half_le_log y)
        measureReal_nonneg
    linarith [sum_refOutputMeasure_digamma n]
  have halg : (log π + Real.digamma ((n : ℝ) + 1) - 2 * log 2) -
      ((1 / 2 : ℝ) * log (2 * π * exp 1) + log ((1 + √(3 * (n : ℝ) + 1)) / (4 * √3))) =
      Real.digamma ((n : ℝ) + 1) - log (1 + √(3 * (n : ℝ) + 1)) +
        (1 / 2 : ℝ) * log (3 * π / (2 * exp 1)) := by
    rw [log_div (by positivity) (by positivity),
      log_mul (by norm_num) (sqrt_pos.mpr (by norm_num)).ne',
      show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat, log_sqrt (by norm_num),
      log_mul (mul_pos two_pos pi_pos).ne' (exp_pos 1).ne', log_mul two_pos.ne' pi_pos.ne', log_exp,
      log_div (by positivity) (by positivity), log_mul (by norm_num) pi_pos.ne',
      log_mul two_pos.ne' (exp_pos 1).ne', log_exp]; ring
  linarith

/-- **Theorem 2** (`\label{thm:capacity-lb}`, Eq. (76)): digamma lower bound on `binomialCapacity n`
for all `n : ℕ`. -/
theorem binomialCapacity_ge_digamma (n : ℕ) :
    Real.digamma ((n : ℝ) + 1) - log (1 + √(3 * (n : ℝ) + 1)) +
      (1 / 2 : ℝ) * log (3 * π / (2 * exp 1)) ≤ binomialCapacity n :=
  (refMutualInfo_ge_digamma n).trans (le_binomialCapacity n refInputMeasure)

/-- **Theorem 2 (Asymptotic Reference Bound)** (`\label{thm:capacity-lb}`, Eq. (77)):
$\underline{C}(n) \le I(X_r; Y_r)$ for `1 ≤ n`. -/
theorem capacityAsympLB_le_refMutualInfo {n : ℕ} (hn : 1 ≤ n) :
    capacityAsympLB n ≤ binomialMutualInfo n refInputMeasure := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine le_trans ?_ (refMutualInfo_ge_digamma n)
  have hdig := log_add_one_third_sub_le_digamma n
  have hs_pos : 0 < √(3 * (n : ℝ) + 1) := sqrt_pos.mpr (by positivity)
  have h1 : log ((n : ℝ) + 1 / 3) = log (n : ℝ) + log (1 + 1 / (3 * (n : ℝ))) := by
    rw [← log_mul hn0.ne' (by positivity),
      show (n : ℝ) + 1 / 3 = (n : ℝ) * (1 + 1 / (3 * (n : ℝ))) by field_simp [hn0.ne']]
  have h2 : log (1 + √(3 * (n : ℝ) + 1)) = (1 / 2 : ℝ) * log 3 + (1 / 2 : ℝ) * log (n : ℝ) +
      (1 / 2 : ℝ) * log (1 + 1 / (3 * (n : ℝ))) + log (1 + 1 / √(3 * (n : ℝ) + 1)) := by
    have ha : 1 + √(3 * (n : ℝ) + 1) = √(3 * (n : ℝ) + 1) * (1 + 1 / √(3 * (n : ℝ) + 1)) := by
      field_simp [hs_pos.ne']; ring
    have hb : 3 * (n : ℝ) + 1 = 3 * (n : ℝ) * (1 + 1 / (3 * (n : ℝ))) := by field_simp [hn0.ne']
    rw [ha, log_mul hs_pos.ne' (by positivity), log_sqrt (by positivity), hb,
      log_mul (by positivity) (by positivity), log_mul (by norm_num) hn0.ne']; ring
  have h3 : (1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1)) =
      (1 / 2 : ℝ) * log (n : ℝ) + (1 / 2 : ℝ) * log (3 * π / (2 * exp 1)) -
        (1 / 2 : ℝ) * log 3 := by
    rw [log_div (by positivity) (by positivity), log_mul hn0.ne' pi_pos.ne',
      log_div (by positivity) (by positivity), log_mul (by norm_num) pi_pos.ne']; ring
  rw [capacityAsympLB_def, capacityLBResidual_def, h3]; linarith

/-- **Theorem 2** (`\label{thm:capacity-lb}`, Eq. (77)): $\underline{C}(n) \le C(n)$ for `1 ≤ n`. -/
theorem capacityAsympLB_le_binomialCapacity {n : ℕ} (hn : 1 ≤ n) :
    capacityAsympLB n ≤ binomialCapacity n :=
  (capacityAsympLB_le_refMutualInfo hn).trans (le_binomialCapacity n refInputMeasure)

/-! ### 4. Xie–Barron redundancy, Equation (231) counterexample, and capacity upper bound -/

/-- Residual term $r_{\mathrm{UB}}(n)$ in the asymptotic capacity upper bound (Eq. (80)). -/
noncomputable def capacityUBResidual (n : ℕ) : ℝ :=
  -log (1 - 2 * (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ)) + 10 / log ((n : ℝ) * π / (2 * exp 1))

theorem capacityUBResidual_def (n : ℕ) : capacityUBResidual n =
    -log (1 - 2 * (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ)) +
      10 / log ((n : ℝ) * π / (2 * exp 1)) := by rfl

/-- Asymptotic capacity upper bound $\overline{C}(n)$ (Theorem 3, Eq. (79)). -/
noncomputable def capacityAsympUB (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1)) + capacityUBResidual n

theorem capacityAsympUB_def (n : ℕ) : capacityAsympUB n =
    (1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1)) + capacityUBResidual n := by rfl

/-- Literal transcription of Equation (231) with interior binomial kernels at `c / n` and
`1 - c / n` (clamped into `unitInterval` via `Set.projIcc`). -/
noncomputable def literalXieBarronOutput (n : ℕ) (η c : ℝ) : Measure ℕ :=
  ENNReal.ofReal η • binomialKernel n (projIcc 0 1 zero_le_one (c / (n : ℝ))) +
    ENNReal.ofReal η • binomialKernel n (projIcc 0 1 zero_le_one (1 - c / (n : ℝ))) +
    ENNReal.ofReal (1 - 2 * η) • refOutputMeasure n

theorem literalXieBarronOutput_def (n : ℕ) (η c : ℝ) : literalXieBarronOutput n η c =
    ENNReal.ofReal η • binomialKernel n (projIcc 0 1 zero_le_one (c / (n : ℝ))) +
      ENNReal.ofReal η • binomialKernel n (projIcc 0 1 zero_le_one (1 - c / (n : ℝ))) +
      ENNReal.ofReal (1 - 2 * η) • refOutputMeasure n := by rfl

/-- **Erratum 3 Counterexample**: at `n = 10 ^ 8`, `η = (2 * e / (n * π)) ^ (1 / 4)`,
`c = (1 / 2) * log (n * π / (2 * e))`, and boundary input `x = 0`, the literal interior-atom
formula `literalXieBarronOutput n η c` of Equation (231) strictly violates Equation (232). -/
theorem literal_xieBarron_eq231_counterexample :
    let n : ℕ := 10 ^ 8
    let η : ℝ := (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ)
    let c : ℝ := (1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1))
    (1 / 2 : ℝ) * log ((n : ℝ) / (2 * π * exp 1)) + log (π / (1 - 2 * η)) + 5 / c <
      infoDensity n 0 (literalXieBarronOutput n η c) := by
  intro n0 η0 c0
  dsimp only [η0, c0]
  clear η0 c0
  set n : ℕ := n0
  have hn_val : (n : ℝ) = 10 ^ 8 := by norm_num [n, n0]
  have hn8 : 8 ≤ n := by norm_num [n, n0]
  change (1 / 2 : ℝ) * log ((n : ℝ) / (2 * π * exp 1)) +
      log (π / (1 - 2 * (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ))) +
      5 / ((1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1))) <
      infoDensity n 0 (literalXieBarronOutput n ((2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ))
        ((1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1))))
  clear_value n
  clear n0
  set η : ℝ := (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ)
  set c : ℝ := (1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1))
  have he_gt := exp_one_gt_d9
  have he_lt := exp_one_lt_d9
  have hpi_gt : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_lt : π < 3.1416 := pi_lt_d4
  set K : ℝ := (n : ℝ) * π / (2 * exp 1)
  have hK_gt : (57784000 : ℝ) < K := by
    dsimp [K]; rw [hn_val, lt_div_iff₀ (by positivity)]; linarith
  have hK_lt : K < 57787000 := by
    dsimp [K]; rw [hn_val, div_lt_iff₀ (by positivity)]; linarith
  have hK_pos : 0 < K := by linarith
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_eq : η = (1 / K) ^ (1 / 4 : ℝ) := by
    dsimp [η, K]; congr 1; field_simp [(exp_pos 1).ne', pi_ne_zero, (by linarith : (n : ℝ) ≠ 0)]
  have hη_lt : η < 1 / 70 := by
    rw [hη_eq, rpow_lt_iff_lt_log (by positivity) (by norm_num)]
    have hpow : (70 : ℝ) ^ 4 < K := by linarith [show (70 : ℝ) ^ 4 = 24010000 by norm_num]
    have hlog := log_lt_log (by norm_num) hpow
    rw [log_pow, Nat.cast_ofNat] at hlog
    rw [log_div one_ne_zero hK_pos.ne', log_one, zero_sub, log_div one_ne_zero (by norm_num),
      log_one, zero_sub]; linarith
  have h12η : 0 < 1 - 2 * η := by linarith
  have hc_gt : (17 / 2 : ℝ) < c := by
    dsimp [c]
    have hexp17 : exp (17 : ℝ) < K := by
      have h1 : exp (1 : ℝ) < 272 / 100 := by linarith
      have hpow : exp (17 : ℝ) = (exp 1) ^ 17 := by simp [← exp_nat_mul]
      have hlt : (exp 1) ^ 17 < (272 / 100 : ℝ) ^ 17 :=
        pow_lt_pow_left₀ h1 (exp_pos 1).le (by norm_num)
      have hnum : (272 / 100 : ℝ) ^ 17 < 57784000 := by norm_num
      linarith
    linarith [log_lt_log (exp_pos _) hexp17, log_exp (17 : ℝ)]
  have hc_lt : c < 20 := by
    dsimp [c]
    have hK_exp40 : K < exp 40 := by
      have h2 : (2 : ℝ) < exp 1 := by linarith
      have hpow : (2 : ℝ) ^ 40 < (exp 1) ^ 40 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
      have hpow' : (exp 1) ^ 40 = exp 40 := by simp [← exp_nat_mul]
      have hnum : (57787000 : ℝ) < (2 : ℝ) ^ 40 := by norm_num
      linarith
    linarith [log_lt_log hK_pos hK_exp40, log_exp (40 : ℝ)]
  have hc_pos : 0 < c := by linarith
  have hcn_mem : c / (n : ℝ) ∈ Icc (0 : ℝ) 1 := by
    rw [hn_val]; constructor <;> [positivity; (rw [div_le_one (by norm_num)]; linarith)]
  have h1cn_mem : 1 - c / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hcn_mem.2, by linarith [hcn_mem.1]⟩
  set Q : Measure ℕ := literalXieBarronOutput n η c
  let _ : IsProbabilityMeasure Q := ⟨by
    dsimp [Q]; rw [literalXieBarronOutput_def]
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hη_pos.le hη_pos.le, ← ENNReal.ofReal_add (by positivity) h12η.le,
      show η + η + (1 - 2 * η) = 1 by ring, ENNReal.ofReal_one]⟩
  have hnn_t1 : 0 ≤ η * (1 - c / (n : ℝ)) ^ n := mul_nonneg hη_pos.le (pow_nonneg h1cn_mem.1 n)
  have hnn_t2 : 0 ≤ η * (c / (n : ℝ)) ^ n := mul_nonneg hη_pos.le (pow_nonneg hcn_mem.1 n)
  have hQ0_eq : Q.real {0} = η * (1 - c / (n : ℝ)) ^ n + η * (c / (n : ℝ)) ^ n +
      (1 - 2 * η) * (refOutputMeasure n).real {0} := by
    have hsing : Q {0} = ENNReal.ofReal (η * (1 - c / (n : ℝ)) ^ n + η * (c / (n : ℝ)) ^ n +
        (1 - 2 * η) * (refOutputMeasure n).real {0}) := by
      dsimp [Q]; rw [literalXieBarronOutput_def]
      simp only [add_apply, smul_apply, smul_eq_mul, binomialKernel_singleton,
        projIcc_of_mem zero_le_one hcn_mem, projIcc_of_mem zero_le_one h1cn_mem,
        Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, tsub_zero, sub_sub_cancel]
      rw [← ENNReal.ofReal_mul hη_pos.le, ← ENNReal.ofReal_mul hη_pos.le,
        ← ofReal_measureReal (μ := refOutputMeasure n), ← ENNReal.ofReal_mul h12η.le,
        ← ENNReal.ofReal_add hnn_t1 hnn_t2,
        ← ENNReal.ofReal_add (add_nonneg hnn_t1 hnn_t2) (mul_nonneg h12η.le measureReal_nonneg)]
    rw [Measure.real, hsing, ENNReal.toReal_ofReal
      (add_nonneg (add_nonneg hnn_t1 hnn_t2) (mul_nonneg h12η.le measureReal_nonneg))]
  have ht1 : (1 - c / (n : ℝ)) ^ n ≤ 1 / 7600 := by
    have hle : (1 - c / (n : ℝ)) ^ n ≤ exp (-c) := by
      have h1exp : 1 - c / (n : ℝ) ≤ exp (-(c / (n : ℝ))) := by
        linarith [add_one_le_exp (-(c / (n : ℝ)))]
      have hstep := pow_le_pow_left₀ h1cn_mem.1 h1exp n
      rwa [← exp_nat_mul, show (n : ℝ) * -(c / (n : ℝ)) = -c by
        rw [hn_val]; field_simp] at hstep
    have hexp_c : exp (-c) = 1 / √K := by
      dsimp [c]; rw [show -(1 / 2 * log K) = log (1 / √K) by
        rw [log_div one_ne_zero (sqrt_pos.mpr hK_pos).ne', log_one, zero_sub, log_sqrt hK_pos.le]
        ring, exp_log (by positivity)]
    have h7600 : (7600 : ℝ) ^ 2 = 57760000 := by norm_num
    have hsq : (7600 : ℝ) ≤ √K := Real.le_sqrt_of_sq_le (by linarith)
    exact hle.trans (hexp_c.trans_le (one_div_le_one_div_of_le (by norm_num) hsq))
  have ht2 : (c / (n : ℝ)) ^ n ≤ 1 / 10 ^ 8 := by
    have hcn_lt : c / (n : ℝ) ≤ 1 / 10 := by rw [hn_val]; linarith
    have hp8 : (1 / 10 : ℝ) ^ n ≤ (1 / 10 : ℝ) ^ 8 := by
      rw [show n = 8 + (n - 8) by omega, pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    exact (pow_le_pow_left₀ hcn_mem.1 hcn_lt n).trans (hp8.trans_eq (by norm_num))
  have ht3 : (refOutputMeasure n).real {0} ≤ 1 / 15707 := by
    refine (refOutputMeasure_le_inv_pi_sqrt_quarter (Nat.zero_le n)).trans ?_
    rw [Nat.cast_zero, zero_add, Nat.sub_zero, hn_val]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have hsq : (5000 : ℝ) ≤ √((1 / 4 : ℝ) * (10 ^ 8 + 1 / 4)) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith [hpi_gt, hsq]
  have hQ0_pos : 0 < Q.real {0} := by
    rw [hQ0_eq]
    have href_pos : 0 < (refOutputMeasure n).real {0} := ENNReal.toReal_pos
      ((refOutputMeasure_singleton_ne_zero_iff n 0).mpr (Nat.zero_le n)) (measure_ne_top _ _)
    nlinarith
  have hQ0_lt : Q.real {0} < 1 / 14900 := by
    rw [hQ0_eq]
    have h1 : η * (1 - c / (n : ℝ)) ^ n < (1 / 70) * (1 / 7600) := by
      nlinarith [pow_nonneg h1cn_mem.1 n]
    have h2 : η * (c / (n : ℝ)) ^ n < (1 / 70) * (1 / 10 ^ 8) := by
      nlinarith [pow_nonneg hcn_mem.1 n]
    have h3 : (1 - 2 * η) * (refOutputMeasure n).real {0} ≤ 1 / 15707 := by
      nlinarith [(measureReal_nonneg : 0 ≤ (refOutputMeasure n).real {0})]
    linarith
  have hid0 : infoDensity n 0 Q = -log (Q.real {0}) := by
    have hQ_ne (y : ℕ) (hy : y ≤ n) : Q {y} ≠ 0 := by
      dsimp [Q]; rw [literalXieBarronOutput_def]; simp only [add_apply, smul_apply, smul_eq_mul]
      exact fun hsum ↦ ((mul_ne_zero (ENNReal.ofReal_pos.mpr h12η).ne'
        ((refOutputMeasure_singleton_ne_zero_iff n y).mpr hy))) (add_eq_zero.mp hsum).2
    rw [infoDensity_eq_sum 0 hQ_ne, Finset.sum_eq_single 0
      (fun y _ hy0 ↦ by rw [binomialKernel_real_singleton]; simp [zero_pow hy0])
      (by simp)]
    rw [binomialKernel_real_singleton]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, tsub_zero,
      Set.Icc.coe_zero, one_pow, one_div, log_inv]
  have hrhs_eq : (1 / 2 : ℝ) * log ((n : ℝ) / (2 * π * exp 1)) + log (π / (1 - 2 * η)) + 5 / c =
      log (√K / (1 - 2 * η) * exp (5 / c)) := by
    have hn_pos : (0 : ℝ) < n := by rw [hn_val]; norm_num
    rw [log_mul (div_pos (sqrt_pos.mpr hK_pos) h12η).ne' (exp_pos _).ne', log_exp,
      log_div (sqrt_pos.mpr hK_pos).ne' h12η.ne', log_sqrt hK_pos.le]
    dsimp [K]
    rw [log_div (mul_pos hn_pos pi_pos).ne' (by positivity), log_mul hn_pos.ne' pi_pos.ne',
      log_div hn_pos.ne' (by positivity), log_mul (mul_pos two_pos pi_pos).ne' (exp_pos 1).ne',
      log_mul two_pos.ne' pi_pos.ne', log_mul two_pos.ne' (exp_pos 1).ne',
      log_div pi_pos.ne' h12η.ne']; ring
  rw [hid0, hrhs_eq, ← log_inv]
  refine log_lt_log (by positivity) ?_
  have hsqrtK : √K < 7602 := (sqrt_lt' (by norm_num)).mpr (by linarith)
  have hinv12η : 1 / (1 - 2 * η) < 35 / 34 := by
    rw [div_lt_div_iff₀ h12η (by norm_num)]; linarith
  have hexp5c' : exp (5 / c) < 19 / 10 := by
    have h5c : 5 / c < 10 / 17 := by rw [div_lt_div_iff₀ hc_pos (by norm_num)]; linarith
    have hh : exp (10 / 17 : ℝ) = (exp (5 / 34)) ^ 4 := by rw [← exp_nat_mul]; norm_num
    have hb : exp (5 / 34 : ℝ) ≤ 34 / 29 := by
      have := add_one_le_exp (-(5 / 34 : ℝ))
      have hmul := mul_le_mul_of_nonneg_left this (exp_pos (5 / 34 : ℝ)).le
      rw [mul_add, mul_one, ← exp_add, add_neg_cancel, exp_zero] at hmul; linarith
    have hp4 : exp (10 / 17 : ℝ) ≤ (34 / 29 : ℝ) ^ 4 := by
      rw [hh]; exact pow_le_pow_left₀ (exp_pos _).le hb 4
    exact (exp_lt_exp.mpr h5c).trans_le (hp4.trans (by norm_num))
  have hprod1 : √K / (1 - 2 * η) < 7602 * (35 / 34) := by
    rw [div_eq_mul_one_div]
    exact mul_lt_mul'' hsqrtK hinv12η (sqrt_nonneg _) (by positivity)
  have hprod2 : √K / (1 - 2 * η) * exp (5 / c) < 7602 * (35 / 34) * (19 / 10) :=
    mul_lt_mul'' hprod1 hexp5c' (by positivity) (exp_pos _).le
  have hinvQ : (14900 : ℝ) < (Q.real {0})⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hQ0_pos]; simpa only [one_div] using hQ0_lt
  have hfin_num : (7602 : ℝ) * (35 / 34) * (19 / 10) < 14900 := by norm_num
  linarith


/-- **Theorem 3** (`\label{thm:capacity-ub}`, Eq. (79)): for all `28 ≤ n`,
$C(n) \le \overline{C}(n) = \frac{1}{2} \log\frac{n \pi}{2 e} + r_{\mathrm{UB}}(n)$. -/
theorem binomialCapacity_le_capacityAsympUB {n : ℕ} (hn : 28 ≤ n) :
    binomialCapacity n ≤ capacityAsympUB n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn28 : (28 : ℝ) ≤ n := mod_cast hn
  set K : ℝ := (n : ℝ) * π / (2 * exp 1)
  have hK16 : (16 : ℝ) < K := by
    dsimp [K]; rw [lt_div_iff₀ (by positivity)]
    nlinarith [pi_gt_d4, exp_one_lt_d9]
  set η : ℝ := (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ)
  set c : ℝ := (1 / 2 : ℝ) * log K
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_lt : η < 1 / 2 := by
    have hinv : 2 * exp 1 / ((n : ℝ) * π) = K⁻¹ := by
      dsimp [K]; field_simp [(exp_pos 1).ne', pi_ne_zero, hn_pos.ne']
    have hlt16 : K⁻¹ < (1 / 2 : ℝ) ^ 4 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith [show ((1 / 2 : ℝ) ^ 4)⁻¹ = 16 by norm_num]
    dsimp [η]; rw [hinv, rpow_lt_iff_lt_log (inv_pos.mpr (by linarith)) (by norm_num)]
    have hlog := log_lt_log (inv_pos.mpr (by linarith)) hlt16
    rw [log_pow, Nat.cast_ofNat] at hlog; linarith
  have hc_pos : 0 < c := by
    dsimp [c]; exact mul_pos (by norm_num) (log_pos (by linarith))
  let _ : IsProbabilityMeasure (xieBarronOutput n η) :=
    isProbabilityMeasure_xieBarronOutput n hη_pos.le hη_lt.le
  have hQ_ne (y : ℕ) (hy : y ≤ n) : xieBarronOutput n η {y} ≠ 0 := by
    rw [xieBarronOutput_def]; simp only [add_apply, smul_apply, smul_eq_mul]
    exact fun hsum ↦ (mul_ne_zero (ENNReal.ofReal_pos.mpr (by linarith : 0 < 1 - 2 * η)).ne'
      ((refOutputMeasure_singleton_ne_zero_iff n y).mpr hy)) (add_eq_zero.mp hsum).2
  refine binomialCapacity_le_of_infoDensity_le hQ_ne fun x ↦
    (infoDensity_xieBarronOutput_le hn ⟨le_rfl, hη_lt⟩ ⟨hc_pos, le_rfl⟩ x).trans_eq ?_
  rw [capacityAsympUB_def, capacityUBResidual_def]
  have h12 : 0 < 1 - 2 * η := by linarith
  have h5c : 5 / c = 10 / log K := by dsimp [c]; ring
  rw [h5c]
  dsimp [η, K]
  rw [log_div hn_pos.ne' (by positivity), log_mul (mul_pos two_pos pi_pos).ne' (exp_pos 1).ne',
    log_mul two_pos.ne' pi_pos.ne', log_div pi_pos.ne' h12.ne',
    log_div (mul_pos hn_pos pi_pos).ne' (by positivity), log_mul hn_pos.ne' pi_pos.ne',
    log_mul two_pos.ne' (exp_pos 1).ne', log_exp]; ring

/-- Difference $\Delta(n) = \overline{C}(n) - \overline{C}_2(n)$ between the asymptotic and
closed-form finite-`n` capacity upper bounds (Section V-B, Eqs. (84)–(85)). -/
noncomputable def capacityUBDiff (n : ℕ) : ℝ := capacityAsympUB n - capacityFiniteUB2 n

theorem capacityUBDiff_def (n : ℕ) :
    capacityUBDiff n = capacityAsympUB n - capacityFiniteUB2 n := by
  rfl

/-- **Equation (84)**: first lower bound on $\Delta(n)$ for `28 ≤ n`. -/
theorem capacityUBDiff_ge_one {n : ℕ} (hn : 28 ≤ n) :
    2 * (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ) - 2 * (2 / ((n : ℝ) * π)) ^ (1 / 2 : ℝ) +
      10 / log ((n : ℝ) * π / (2 * exp 1)) - 1 / 2 ≤ capacityUBDiff n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn28 : (28 : ℝ) ≤ n := mod_cast hn
  set K : ℝ := (n : ℝ) * π / (2 * exp 1)
  have hK16 : (16 : ℝ) < K := by
    dsimp [K]; rw [lt_div_iff₀ (by positivity)]; nlinarith [pi_gt_d4, exp_one_lt_d9]
  set η : ℝ := (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ)
  have hη_lt : η < 1 / 2 := by
    have hinv : 2 * exp 1 / ((n : ℝ) * π) = K⁻¹ := by
      dsimp [K]; field_simp [(exp_pos 1).ne', pi_ne_zero, hn_pos.ne']
    have hlt16 : K⁻¹ < (1 / 2 : ℝ) ^ 4 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith [show ((1 / 2 : ℝ) ^ 4)⁻¹ = 16 by norm_num]
    dsimp [η]; rw [hinv, rpow_lt_iff_lt_log (inv_pos.mpr (by linarith)) (by norm_num)]
    have hlog := log_lt_log (inv_pos.mpr (by linarith)) hlt16
    rw [log_pow, Nat.cast_ofNat] at hlog; linarith
  have h12 : 0 < 1 - 2 * η := by linarith
  have hlog1 : log (1 - 2 * η) ≤ -2 * η := by linarith [log_le_sub_one_of_pos h12]
  have hsq : √((n : ℝ) * π / 2) = 1 / (2 / ((n : ℝ) * π)) ^ (1 / 2 : ℝ) := by
    rw [← sqrt_eq_rpow, one_div, ← sqrt_inv, inv_div]
  have hC2 : capacityFiniteUB2 n = (1 / 2 : ℝ) * log ((n : ℝ) * π / 2) +
      log (1 + 2 * (2 / ((n : ℝ) * π)) ^ (1 / 2 : ℝ)) := by
    rw [capacityFiniteUB2_def, show 2 + √((n : ℝ) * π / 2) =
        √((n : ℝ) * π / 2) * (1 + 2 * (2 / ((n : ℝ) * π)) ^ (1 / 2 : ℝ)) by
      rw [hsq]; field_simp [(rpow_pos_of_pos (by positivity) _).ne']; ring,
      log_mul (sqrt_pos.mpr (by positivity)).ne' (by positivity), log_sqrt (by positivity)]; ring
  have hlog2 : log (1 + 2 * (2 / ((n : ℝ) * π)) ^ (1 / 2 : ℝ)) ≤
      2 * (2 / ((n : ℝ) * π)) ^ (1 / 2 : ℝ) := by
    linarith [log_le_sub_one_of_pos
      (show 0 < 1 + 2 * (2 / ((n : ℝ) * π)) ^ (1 / 2 : ℝ) by positivity)]
  have hlogK : (1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1)) =
      (1 / 2 : ℝ) * log ((n : ℝ) * π / 2) - 1 / 2 := by
    rw [log_div (mul_pos hn_pos pi_pos).ne' (by positivity),
      log_mul two_pos.ne' (exp_pos 1).ne', log_exp,
      log_div (mul_pos hn_pos pi_pos).ne' two_pos.ne']; ring
  rw [capacityUBDiff_def, capacityAsympUB_def, capacityUBResidual_def, hC2, hlogK]; linarith

/-- **Equation (85)**: simplified lower bound
$10 / \log(n \pi / (2 e)) - 1 / 2 \le \Delta(n)$ for `28 ≤ n`. -/
theorem capacityUBDiff_ge_two {n : ℕ} (hn : 28 ≤ n) :
    10 / log ((n : ℝ) * π / (2 * exp 1)) - 1 / 2 ≤ capacityUBDiff n := by
  refine le_trans ?_ (capacityUBDiff_ge_one hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : (2 / ((n : ℝ) * π)) ^ (1 / 2 : ℝ) ≤ (2 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ) := by
    refine rpow_le_rpow_of_exponent_ge (by positivity) ?_ (by norm_num)
    rw [div_le_one (by positivity)]
    have hn1 : (1 : ℝ) ≤ n := mod_cast (show 1 ≤ n by omega)
    nlinarith [pi_gt_d4]
  have h2 : (2 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ) ≤ (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ) :=
    rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
      (by linarith [exp_one_gt_d9]) (by positivity)) (by norm_num)
  linarith

/-! ### 5. Capacity gap bounds (Proposition 6) and asymptotic capacity scaling -/

/-- **Proposition 6 (Part 1)**: for `28 ≤ n`,
$\mathrm{Gap}(n) \le r_{\mathrm{UB}}(n) - r_{\mathrm{LB}}(n)$. -/
theorem capacityGap_le_sub {n : ℕ} (hn : 28 ≤ n) :
    capacityGap n ≤ capacityUBResidual n - capacityLBResidual n := by
  have hub := binomialCapacity_le_capacityAsympUB hn
  have hlb := capacityAsympLB_le_refMutualInfo (show 1 ≤ n by omega)
  rw [capacityGap_def]; rw [capacityAsympUB_def] at hub; rw [capacityAsympLB_def] at hlb; linarith

private lemma neg_log_one_sub_le_quad {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    -log (1 - u) ≤ u + u ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ t + t ^ 2 + log (1 - t)
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 u) : HasDerivAt f (t * (1 - 2 * t) / (1 - t)) t := by
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2) (1 + 2 * t) t := by
      simpa [Pi.add_def] using (hasDerivAt_id t).add (hasDerivAt_pow 2 t)
    have hd2 : HasDerivAt (fun s : ℝ ↦ log (1 - s)) (-1 / (1 - t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1t
      simpa [div_eq_mul_inv] using this
    convert hd1.add hd2 using 1; field_simp [h1t]; ring
  have hmono : MonotoneOn f (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have htb := interior_subset ht
    rw [(hderiv t htb).deriv]
    exact div_nonneg (mul_nonneg htb.1 (by linarith [htb.2])) (by linarith [htb.2])
  have h0 := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  dsimp [f] at h0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, log_one, add_zero] at h0
  linarith

/-- **Proposition 6 (Part 2)** (`\label{prop:capacity_gap}`, Eq. (87)): for `444 ≤ n`,
$\mathrm{Gap}(n) \le 17 / \log(n \pi / (2 e))$. -/
theorem capacityGap_le_seventeen_div_log {n : ℕ} (hn : 444 ≤ n) :
    capacityGap n ≤ 17 / log ((n : ℝ) * π / (2 * exp 1)) := by
  refine (capacityGap_le_sub (by omega)).trans ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn444 : (444 : ℝ) ≤ n := mod_cast hn
  have hpi_gt : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_lt : π < 3.1416 := pi_lt_d4
  have he_gt := exp_one_gt_d9
  have he_lt := exp_one_lt_d9
  set K : ℝ := (n : ℝ) * π / (2 * exp 1)
  have hK256 : (256 : ℝ) < K := by dsimp [K]; rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hlogK_pos : 0 < log K := log_pos (by linarith)
  set u : ℝ := 2 * (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ)
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu_half : u < 1 / 2 := by
    have hinv : 2 * exp 1 / ((n : ℝ) * π) = K⁻¹ := by
      dsimp [K]; field_simp [(exp_pos 1).ne', pi_ne_zero, hn_pos.ne']
    have hlt256 : K⁻¹ < (1 / 4 : ℝ) ^ 4 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith [show ((1 / 4 : ℝ) ^ 4)⁻¹ = 256 by norm_num]
    have hrp : K⁻¹ ^ (1 / 4 : ℝ) < 1 / 4 := by
      rw [rpow_lt_iff_lt_log (inv_pos.mpr (by linarith)) (by norm_num)]
      have hlog := log_lt_log (inv_pos.mpr (by linarith)) hlt256
      rw [log_pow, Nat.cast_ofNat] at hlog; linarith
    dsimp [u]; rw [hinv]; linarith
  have hneg_log_u : -log (1 - u) ≤ u + u ^ 2 := neg_log_one_sub_le_quad hu0.le hu_half.le
  have hu_sq : u ^ 2 = 4 * (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 2 : ℝ) := by
    dsimp [u]; rw [mul_pow, ← rpow_natCast ((2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ)),
      ← rpow_mul (by positivity)]; norm_num
  have hlog3n : 0 ≤ (1 / 2 : ℝ) * log (1 + 1 / (3 * (n : ℝ))) :=
    mul_nonneg (by norm_num) (log_nonneg (by linarith [show 0 < 1 / (3 * (n : ℝ)) by positivity]))
  have hsqrt_le : log (1 + 1 / √(3 * (n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) ≤
      1 / √(n : ℝ) + 1 / (n : ℝ) := by
    have h1 := log_le_sub_one_of_pos (show 0 < 1 + 1 / √(3 * (n : ℝ) + 1) by positivity)
    have h2 : 1 / √(3 * (n : ℝ) + 1) ≤ 1 / √(n : ℝ) :=
      one_div_le_one_div_of_le (sqrt_pos.mpr hn_pos) (sqrt_le_sqrt (by linarith))
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos (by linarith)
    linarith only [h1, h2, h3]
  set s : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_ge : (9 / 2 : ℝ) ≤ s := by
    have hpow : (9 / 2 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by
      linarith [show (9 / 2 : ℝ) ^ (4 : ℕ) < 444 by norm_num]
    have hle := rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h92 : ((9 / 2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 9 / 2 := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    rw [h92] at hle; exact hle
  have hs4 : s ^ 4 = (n : ℝ) := by
    dsimp [s]; rw [← rpow_natCast, ← rpow_mul hn_pos.le]; norm_num
  have hs2 : s ^ 2 = √(n : ℝ) := by
    dsimp [s]; rw [← rpow_natCast, ← rpow_mul hn_pos.le, sqrt_eq_rpow]; norm_num
  have h2ep : 2 * exp 1 / π < 2 := by rw [div_lt_iff₀ pi_pos]; nlinarith
  have h2ep_q : (2 * exp 1 / π) ^ (1 / 4 : ℝ) ≤ 5 / 4 := by
    rw [rpow_le_iff_le_log (by positivity) (by norm_num)]
    have hlog := log_le_log (by positivity) (h2ep.le.trans (by norm_num : (2 : ℝ) ≤ (5 / 4) ^ 4))
    rw [log_pow, Nat.cast_ofNat] at hlog; linarith
  have h2ep_h : (2 * exp 1 / π) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
    rw [rpow_le_iff_le_log (by positivity) (by norm_num)]
    have hlog := log_le_log (by positivity) (h2ep.le.trans (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2))
    rw [log_pow, Nat.cast_ofNat] at hlog; linarith
  have hpoly : u + u ^ 2 + 1 / √(n : ℝ) + 1 / (n : ℝ) ≤ 5 / s := by
    have hsplit1 : (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ) =
        (2 * exp 1 / π) ^ (1 / 4 : ℝ) / s := by
      rw [show 2 * exp 1 / ((n : ℝ) * π) = (2 * exp 1 / π) / (n : ℝ) by ring,
        div_rpow (by positivity) hn_pos.le]
    have hsplit2 : (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 2 : ℝ) =
        (2 * exp 1 / π) ^ (1 / 2 : ℝ) / s ^ 2 := by
      rw [show 2 * exp 1 / ((n : ℝ) * π) = (2 * exp 1 / π) / (n : ℝ) by ring,
        div_rpow (by positivity) hn_pos.le,
        show (n : ℝ) ^ (1 / 2 : ℝ) = s ^ 2 by rw [hs2, sqrt_eq_rpow]]
    rw [hu_sq, hsplit2, ← hs2, ← hs4]
    have hu_eq : u = 2 * ((2 * exp 1 / π) ^ (1 / 4 : ℝ) / s) := by dsimp [u]; rw [hsplit1]
    rw [hu_eq]
    have ht1 : 2 * ((2 * exp 1 / π) ^ (1 / 4 : ℝ) / s) ≤ (5 / 2 : ℝ) / s := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
    have ht2 : 4 * ((2 * exp 1 / π) ^ (1 / 2 : ℝ) / s ^ 2) + 1 / s ^ 2 ≤ (7 / (9 / 2) : ℝ) / s := by
      rw [← mul_div_assoc, ← add_div, div_le_div_iff₀ (by positivity) hs_pos]
      nlinarith [sq_pos_of_pos hs_pos]
    have ht3 : 1 / s ^ 4 ≤ (1 / (9 / 2) ^ 3 : ℝ) / s := by
      rw [div_le_div_iff₀ (by positivity) hs_pos]
      have h3 : (9 / 2 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs_ge 3
      nlinarith
    have hsum_c : (5 / 2 : ℝ) / s + (7 / (9 / 2) : ℝ) / s + (1 / (9 / 2) ^ 3 : ℝ) / s ≤ 5 / s := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hs_pos.le
    linarith only [ht1, ht2, ht3, hsum_c]
  have h5s_le : 5 / s ≤ 7 / log K := by
    rw [div_le_div_iff₀ hs_pos hlogK_pos]
    have hK_eq : log K = log (π / (2 * exp 1)) + 4 * log s := by
      dsimp [K]; rw [show (n : ℝ) * π / (2 * exp 1) = (π / (2 * exp 1)) * s ^ 4 by rw [hs4]; ring,
        log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat]
    have hconst : log (π / (2 * exp 1)) ≤ -(1 / 2 : ℝ) := by
      have hsq : (π / (2 * exp 1)) ^ 2 < exp (-1) := by
        rw [div_pow, exp_neg, ← one_div, div_lt_div_iff₀ (by positivity) (exp_pos 1)]
        have : π ^ 2 < 4 * exp 1 := by nlinarith
        nlinarith [exp_pos 1]
      have hlog := log_lt_log (by positivity) hsq
      rw [log_pow, Nat.cast_ofNat, log_exp] at hlog; linarith
    have hlog92 : 4 * log (9 / 2 : ℝ) ≤ 13 / 2 := by
      have hpow : (9 / 2 : ℝ) ^ 8 < exp 13 := by
        have h1 : (2.718 : ℝ) ^ 13 < (exp 1) ^ 13 :=
          pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
        have h13 : (exp 1) ^ 13 = exp 13 := by simp [← exp_nat_mul]
        linarith [show (9 / 2 : ℝ) ^ 8 < (2.718 : ℝ) ^ 13 by norm_num]
      have hlog := log_lt_log (by norm_num) hpow
      rw [log_pow, Nat.cast_ofNat, log_exp] at hlog; linarith
    have hlog_s : log s ≤ log (9 / 2 : ℝ) + (s / (9 / 2 : ℝ) - 1) := by
      have := log_le_sub_one_of_pos (show 0 < s / (9 / 2 : ℝ) by positivity)
      rw [log_div hs_pos.ne' (by norm_num)] at this; linarith
    linarith only [hK_eq, hconst, hlog92, hlog_s, hs_ge]
  rw [capacityUBResidual_def, capacityLBResidual_def]
  change -log (1 - u) + 10 / log K - _ ≤ 17 / log K
  have h17 : (10 : ℝ) / log K + 7 / log K = 17 / log K := by ring
  linarith only [hneg_log_u, hlog3n, hsqrt_le, hpoly, h5s_le, h17]

/-- **Asymptotic Capacity Expansion**:
$C(n) - \frac{1}{2} \log\frac{n \pi}{2 e} = o(1)$ as $n \to \infty$. -/
theorem isLittleO_binomialCapacity_sub_log :
    (fun n : ℕ ↦ binomialCapacity n - (1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1))) =o[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [isLittleO_one_iff]
  have hK_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * π / (2 * exp 1)) atTop atTop := by
    simp_rw [mul_div_assoc]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hLB : Tendsto capacityLBResidual atTop (𝓝 0) := by
    unfold capacityLBResidual
    have h1 : Tendsto (fun n : ℕ ↦ 1 / (3 * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have h2 : Tendsto (fun n : ℕ ↦ 1 / √(3 * (n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)
        |>.congr fun _ ↦ (sqrt_eq_rpow _).symm)
    have h3 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1' : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (3 * (n : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h1
    have h2' : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / √(3 * (n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h2
    have ht1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * log (1 + 1 / (3 * (n : ℝ)))) atTop
        (𝓝 ((1 / 2 : ℝ) * log 1)) :=
      tendsto_const_nhds.mul ((continuousAt_log one_ne_zero).tendsto.comp h1')
    have ht2 : Tendsto (fun n : ℕ ↦ log (1 + 1 / √(3 * (n : ℝ) + 1))) atTop (𝓝 (log 1)) :=
      (continuousAt_log one_ne_zero).tendsto.comp h2'
    simpa [log_one] using (ht1.sub ht2).sub h3
  have hUB : Tendsto capacityUBResidual atTop (𝓝 0) := by
    unfold capacityUBResidual
    have hinv : Tendsto (fun n : ℕ ↦ 2 * exp 1 / ((n : ℝ) * π)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
    have hrp : Tendsto (fun n : ℕ ↦ (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ)) atTop
        (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
      (continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))).tendsto.comp hinv
    rw [zero_rpow (by norm_num)] at hrp
    have h1u : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 2 * (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hrp)
    have ht1 : Tendsto (fun n : ℕ ↦ -log (1 - 2 * (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ)))
        atTop (𝓝 (-log 1)) := ((continuousAt_log one_ne_zero).tendsto.comp h1u).neg
    have ht2 : Tendsto (fun n : ℕ ↦ 10 / log ((n : ℝ) * π / (2 * exp 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hK_atTop)
    simpa [log_one] using ht1.add ht2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLB hUB ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    linarith [capacityAsympLB_le_binomialCapacity hn, capacityAsympLB_def n]
  · filter_upwards [eventually_ge_atTop 28] with n hn
    linarith [binomialCapacity_le_capacityAsympUB hn, capacityAsympUB_def n]

/-- **Asymptotic Exponential-Capacity Scaling**:
$\exp(C(n)) = \Theta(\sqrt{n})$ as $n \to \infty$. -/
theorem isTheta_exp_binomialCapacity_sqrt :
    (fun n : ℕ ↦ exp (binomialCapacity n)) =Θ[atTop] (fun n : ℕ ↦ √(n : ℝ)) := by
  have hsub : Tendsto (fun n : ℕ ↦ binomialCapacity n -
      (1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1))) atTop (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp isLittleO_binomialCapacity_sub_log
  set c : ℝ := √(π / (2 * exp 1))
  have hc_pos : 0 < c := sqrt_pos.mpr (by positivity)
  have hc : c ≠ 0 := hc_pos.ne'
  have hdiv : Tendsto (fun n : ℕ ↦ exp (binomialCapacity n) / √(n : ℝ)) atTop (𝓝 c) := by
    have hexp : Tendsto (fun n : ℕ ↦ c * exp (binomialCapacity n -
        (1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1)))) atTop (𝓝 (c * exp 0)) :=
      tendsto_const_nhds.mul (continuous_exp.continuousAt.tendsto.comp hsub)
    rw [exp_zero, mul_one] at hexp
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog_eq : (1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1)) = log (c * √(n : ℝ)) := by
      have hc_eq : c = √(π / (2 * exp 1)) := rfl
      rw [hc_eq, log_mul (sqrt_pos.mpr (by positivity)).ne' (sqrt_pos.mpr hn_pos).ne',
        log_sqrt (by positivity), log_sqrt hn_pos.le,
        show (n : ℝ) * π / (2 * exp 1) = (π / (2 * exp 1)) * (n : ℝ) by ring,
        log_mul (by positivity) hn_pos.ne']; ring
    rw [exp_sub, hlog_eq, exp_log (mul_pos hc_pos (sqrt_pos.mpr hn_pos))]
    field_simp [hc, (sqrt_pos.mpr hn_pos).ne']
  exact (isTheta_of_div_tendsto_nhds_ne_zero hdiv hc).symm

end Papers.arxiv_2607_02683
