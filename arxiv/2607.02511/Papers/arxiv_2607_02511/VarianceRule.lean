module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "A Probabilistic Sign Rule
   for Quotients of Positive Series and Integral Transforms", arXiv:2607.02511,
   https://arxiv.org/abs/2607.02511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Papers.arxiv_2607_02511.OrdersAndRegularity

/-!
# The Variance Rule and Log-Convexity

This module formalizes the one-parameter curvature (variance plus kernel-derivative expectation)
identity, log-convexity criteria, positive Laplace transform log-convexity, and the
Bohr–Mollerup characterization of $\log \Gamma$ in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2607_02511.deriv_deriv_log_oneParamIntegral_eq_variance_add_integral`,
  `Papers.arxiv_2607_02511.convexOn_log_oneParamIntegral_of_deriv_kernel_nonneg`,
  `Papers.arxiv_2607_02511.mul_le_mul_of_convexOn_log`,
  `Papers.arxiv_2607_02511.monotoneOn_div_shift_of_convexOn_log`,
  `Papers.arxiv_2607_02511.deriv_deriv_log_laplaceTransform_eq_variance`,
  `Papers.arxiv_2607_02511.convexOn_log_laplaceTransform`,
  `Papers.arxiv_2607_02511.gamma_log_second_deriv_eq_variance_and_trigamma`,
  `Papers.arxiv_2607_02511.convexOn_log_gamma_Ioi`.

## Source correspondence

* Subsection 2.4: Lemma 2.22,
  Lemma 2.23, Example 2.24.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

/-! ### 1. The Variance Rule and Log-Convexity -/

private theorem second_order_upper_bound_right {f f₁ f₂ : ℝ → ℝ} {K d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ u ∈ Set.Icc 0 d, HasDerivAt f (f₁ u) u)
    (hf₁ : ∀ u ∈ Set.Icc 0 d, HasDerivAt f₁ (f₂ u) u)
    (hK : ∀ u ∈ Set.Icc 0 d, f₂ u ≤ K) : f d ≤ f 0 + d * f₁ 0 + d ^ 2 / 2 * K := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos; · simp
  let ψ : ℝ → ℝ := fun u ↦ f₁ u - f₁ 0 - K * u
  have hψ_deriv : ∀ x ∈ Set.Icc 0 d, HasDerivAt ψ (f₂ x - K) x := fun x hx ↦ by
    convert! ((hf₁ x hx).sub_const (f₁ 0)).fun_sub ((hasDerivAt_id' x).const_mul K) using 1; ring
  have hψ_nonpos : ∀ u ∈ Set.Icc 0 d, ψ u ≤ 0 := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos; · simp [ψ]
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ (fun x ↦ f₂ x - K) hu_pos
      (fun x hx ↦ (hψ_deriv x ⟨hx.1, hx.2.trans hu.2⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ hψ_deriv x ⟨hx.1.le, hx.2.le.trans hu.2⟩)
    have hc_le : f₂ c - K ≤ 0 := sub_nonpos.mpr (hK c ⟨hc.1.le, hc.2.le.trans hu.2⟩)
    rw [show ψ 0 = 0 by simp [ψ], sub_zero, sub_zero, eq_div_iff hu_pos.ne'] at hc_eq; nlinarith
  let φ : ℝ → ℝ := fun u ↦ f u - f 0 - u * f₁ 0 - u ^ 2 / 2 * K
  have hφ_deriv : ∀ x ∈ Set.Icc 0 d, HasDerivAt φ (ψ x) x := fun x hx ↦ by
    convert! (((hf x hx).sub_const (f 0)).fun_sub ((hasDerivAt_id' x).mul_const (f₁ 0))).fun_sub
      (((hasDerivAt_pow 2 x).div_const 2).mul_const K) using 1; simp [ψ]; ring
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope φ ψ hd_pos
    (fun x hx ↦ (hφ_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hφ_deriv x ⟨hx.1.le, hx.2.le⟩)
  have hc_le : ψ c ≤ 0 := hψ_nonpos c ⟨hc.1.le, hc.2.le⟩
  rw [show φ 0 = 0 by simp [φ], sub_zero, sub_zero, eq_div_iff hd_pos.ne'] at hc_eq
  have : φ d ≤ 0 := by nlinarith
  dsimp [φ] at this; linarith

private theorem second_order_upper_bound_symm {g g₁ g₂ : ℝ → ℝ} {l δ : ℝ} (K : ℝ) {h : ℝ}
    (hδ : 0 ≤ δ) (hh : h ∈ Set.Icc (-δ) δ)
    (hg : ∀ r ∈ Set.Icc (l - δ) (l + δ), HasDerivAt g (g₁ r) r)
    (hg₁ : ∀ r ∈ Set.Icc (l - δ) (l + δ), HasDerivAt g₁ (g₂ r) r)
    (hbound : ∀ r ∈ Set.Icc (l - δ) (l + δ), |g₂ r| ≤ K) :
    g (l + h) ≤ g l + h * g₁ l + h ^ 2 / 2 * K := by
  rcases le_or_gt 0 h with hh_nn | hh_neg
  · have hsub : ∀ u ∈ Set.Icc 0 h, l + u ∈ Set.Icc (l - δ) (l + δ) :=
      fun u hu ↦ ⟨by linarith [hh.1, hu.1], by linarith [hh.2, hu.2]⟩
    simpa [add_zero] using second_order_upper_bound_right (K := K) hh_nn
      (f := fun u ↦ g (l + u)) (f₁ := fun u ↦ g₁ (l + u)) (f₂ := fun u ↦ g₂ (l + u))
      (fun u hu ↦ by
        convert! (hg _ (hsub u hu)).scomp u ((hasDerivAt_id' u).const_add l) using 1; simp)
      (fun u hu ↦ by
        convert! (hg₁ _ (hsub u hu)).scomp u ((hasDerivAt_id' u).const_add l) using 1; simp)
      (fun u hu ↦ (le_abs_self _).trans (hbound _ (hsub u hu)))
  · let d := -h
    have hd_nn : 0 ≤ d := by dsimp [d]; linarith
    have hsub : ∀ u ∈ Set.Icc 0 d, l - u ∈ Set.Icc (l - δ) (l + δ) :=
      fun u hu ↦ ⟨by dsimp [d] at hu; linarith [hh.1, hu.2], by linarith [hδ, hu.1]⟩
    have hle := second_order_upper_bound_right (K := K) hd_nn
      (f := fun u ↦ g (l - u)) (f₁ := fun u ↦ -g₁ (l - u)) (f₂ := fun u ↦ g₂ (l - u))
      (fun u hu ↦ by
        convert! (hg _ (hsub u hu)).scomp u ((hasDerivAt_const u l).fun_sub (hasDerivAt_id' u))
          using 1; simp)
      (fun u hu ↦ by
        convert! ((hg₁ _ (hsub u hu)).fun_neg).scomp u
          ((hasDerivAt_const u l).fun_sub (hasDerivAt_id' u)) using 1; simp)
      (fun u hu ↦ (le_abs_self _).trans (hbound _ (hsub u hu)))
    simp only [sub_zero] at hle
    rw [show l - d = l + h by dsimp [d]; ring,
      show g l + d * -g₁ l + d ^ 2 / 2 * K = g l + h * g₁ l + h ^ 2 / 2 * K by dsimp [d]; ring]
      at hle
    exact hle

section OneParamVariance

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {J : Set α} {Λ : Set ℝ} {w : ℝ → α → ℝ}

private theorem deriv_oneParamKernel_mul_weight (hΛ : IsOpen Λ) (hw : HasParamRegularity μ J Λ w)
    (hKw : HasDerivDomination μ J Λ (fun l t ↦ oneParamKernel w l t * w l t))
    {l : ℝ} (hl : l ∈ Λ) {t : α} (ht : t ∈ J) :
    deriv (fun r ↦ oneParamKernel w r t * w r t) l =
      deriv (fun r ↦ oneParamKernel w r t) l * w l t + (oneParamKernel w l t) ^ 2 * w l t := by
  have hy : 0 < w l t := hw.pos l hl t ht
  have hd_w : DifferentiableAt ℝ (fun r ↦ w r t) l :=
    ((hw.hasDerivDomination.contDiffOn t ht).differentiableOn one_ne_zero l hl).differentiableAt
      (hΛ.mem_nhds hl)
  have hd_Kw : DifferentiableAt ℝ (fun r ↦ oneParamKernel w r t * w r t) l :=
    ((hKw.contDiffOn t ht).differentiableOn one_ne_zero l hl).differentiableAt (hΛ.mem_nhds hl)
  have hd_K : DifferentiableAt ℝ (fun r ↦ oneParamKernel w r t) l :=
    (hd_Kw.div hd_w hy.ne').congr_of_eventuallyEq (by
      filter_upwards [hΛ.mem_nhds hl] with r hr
      exact (mul_div_cancel_right₀ _ (hw.pos r hr t ht).ne').symm)
  rw [(hd_K.hasDerivAt.fun_mul hd_w.hasDerivAt).deriv,
    deriv_oneParamWeight_eq_oneParamKernel_mul hy hd_w]; ring

private theorem integrableOn_sq_kernel_and_deriv_kernel (hJ : MeasurableSet J) (hΛ : IsOpen Λ)
    (hw : HasParamRegularity μ J Λ w)
    (hKw : HasDerivDomination μ J Λ (fun l t ↦ oneParamKernel w l t * w l t))
    {l : ℝ} (hl : l ∈ Λ) :
    IntegrableOn (fun t ↦ (oneParamKernel w l t) ^ 2 * w l t) J μ ∧
      IntegrableOn (fun t ↦ deriv (fun r ↦ oneParamKernel w r t) l * w l t) J μ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΛ l hl
  let δ := ε / 2
  have hδ_def : δ = ε / 2 := rfl
  have hδ : 0 < δ := half_pos hε
  have hIcc_sub : Set.Icc (l - δ) (l + δ) ⊆ Λ := fun r hr ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, hδ_def, hε])
  obtain ⟨m₁, hm₁_int, hm₁_bound⟩ := hw.exists_majorant (l - δ) (l + δ) (by linarith) hIcc_sub
  obtain ⟨M, hM_int, hM_bound⟩ := hKw.exists_majorant (l - δ) (l + δ) (by linarith) hIcc_sub
  have hw_dom := hw.hasDerivDomination
  have hw_deriv_int := (hw.hasDerivAt_weightIntegral hJ hΛ hl).1
  have hKw_deriv_int := (hKw.hasDerivAt_setIntegral hJ hΛ hl).1
  have hsq_meas : AEStronglyMeasurable (fun t ↦ (oneParamKernel w l t) ^ 2 * w l t)
      (μ.restrict J) := by
    refine (((hw_deriv_int.aemeasurable.pow_const 2).div
      (hw.integrableOn l hl).aemeasurable).aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem hJ] with t ht
    have hdiff : DifferentiableAt ℝ (fun r ↦ w r t) l :=
      ((hw_dom.contDiffOn t ht).differentiableOn one_ne_zero l hl).differentiableAt
        (hΛ.mem_nhds hl)
    have hpos : 0 < w l t := hw.pos l hl t ht
    dsimp only [Pi.div_apply]; rw [oneParamKernel_eq_deriv_div hpos hdiff]; field_simp [hpos.ne']
  have hsq_int : IntegrableOn (fun t ↦ (oneParamKernel w l t) ^ 2 * w l t) J μ := by
    refine Integrable.mono' ((hm₁_int.norm.const_mul (2 / δ)).add (hM_int.norm.const_mul 2))
      hsq_meas ?_
    filter_upwards [ae_restrict_mem hJ, hm₁_bound, hM_bound] with t ht ht_m₁ ht_M
    have hy : 0 < w l t := hw.pos l hl t ht
    let v := deriv (fun s ↦ w s t) l
    let Mt := max (M t) 0
    have hMt_nn : 0 ≤ Mt := le_max_right _ _
    have hMt_le : Mt ≤ |M t| := max_le (le_abs_self _) (abs_nonneg _)
    have hl_mem : l ∈ Set.Icc (l - δ) (l + δ) := ⟨by linarith, by linarith⟩
    have hv_le : |v| ≤ |m₁ t| := (ht_m₁ l hl_mem).trans (le_abs_self _)
    have hg_deriv : ∀ r ∈ Set.Icc (l - δ) (l + δ),
        HasDerivAt (fun s ↦ w s t) (oneParamKernel w r t * w r t) r := fun r hr ↦ by
      have hd : DifferentiableAt ℝ (fun s ↦ w s t) r :=
        ((hw_dom.contDiffOn t ht).differentiableOn one_ne_zero r (hIcc_sub hr)).differentiableAt
          (hΛ.mem_nhds (hIcc_sub hr))
      exact deriv_oneParamWeight_eq_oneParamKernel_mul (hw.pos r (hIcc_sub hr) t ht) hd ▸
        hd.hasDerivAt
    have hg₁_deriv : ∀ r ∈ Set.Icc (l - δ) (l + δ),
        HasDerivAt (fun s ↦ oneParamKernel w s t * w s t)
          (deriv (fun s ↦ oneParamKernel w s t * w s t) r) r := fun r hr ↦
      (((hKw.contDiffOn t ht).differentiableOn one_ne_zero r (hIcc_sub hr)).differentiableAt
        (hΛ.mem_nhds (hIcc_sub hr))).hasDerivAt
    have hquad : ∀ h ∈ Set.Icc (-δ) δ, 0 < w l t + h * v + h ^ 2 / 2 * Mt := fun h hh ↦ by
      have hpos := hw.pos (l + h) (hIcc_sub ⟨by linarith [hh.1], by linarith [hh.2]⟩) t ht
      have hup := second_order_upper_bound_symm Mt hδ.le hh hg_deriv hg₁_deriv
        (fun r hr ↦ (ht_M r hr).trans (le_max_left (M t) 0))
      rw [(deriv_oneParamWeight_eq_oneParamKernel_mul hy
        (hg_deriv l hl_mem).differentiableAt).symm] at hup
      exact hpos.trans_le hup
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hy.le),
      show (oneParamKernel w l t) ^ 2 * w l t = v ^ 2 / w l t by
        rw [oneParamKernel_eq_deriv_div hy (hg_deriv l hl_mem).differentiableAt]; dsimp [v]
        field_simp [hy.ne']]
    by_cases hcase : |v| ≤ δ * Mt
    · rcases eq_or_lt_of_le hMt_nn with hMt0 | hMt_pos
      · rw [← hMt0, mul_zero] at hcase
        rw [abs_nonpos_iff.mp hcase, zero_pow two_ne_zero, zero_div]
        dsimp only [Pi.add_apply]; positivity
      · have hq := hquad (-v / Mt) (abs_le.mp (by
          rw [abs_div, abs_neg, abs_of_pos hMt_pos, div_le_iff₀ hMt_pos]; linarith))
        rw [show w l t + -v / Mt * v + (-v / Mt) ^ 2 / 2 * Mt = w l t - v ^ 2 / (2 * Mt) by
          field_simp [hMt_pos.ne']; ring] at hq
        have hv2_lt : v ^ 2 / w l t ≤ 2 * Mt := by
          rw [div_le_iff₀ hy]
          have h1 : v ^ 2 / (2 * Mt) < w l t := by linarith
          rw [div_lt_iff₀ (by positivity)] at h1; linarith
        have : 0 ≤ (2 / δ) * |m₁ t| := by positivity
        simp only [Pi.add_apply, Real.norm_eq_abs]; linarith
    · push Not at hcase
      let h : ℝ := if 0 ≤ v then -δ else δ
      have hq := hquad h (by dsimp [h]; split_ifs <;> constructor <;> linarith)
      have hhv : h * v = -δ * |v| := by
        dsimp [h]; split_ifs with hv_nn
        · rw [abs_of_nonneg hv_nn]
        · rw [abs_of_neg (not_le.mp hv_nn)]; ring
      rw [hhv, show h ^ 2 = δ ^ 2 by dsimp [h]; split_ifs <;> ring] at hq
      have hvy : |v| / w l t ≤ 2 / δ := by rw [div_le_div_iff₀ hy hδ]; nlinarith
      have hv2_le : v ^ 2 / w l t ≤ (2 / δ) * |v| := by
        rw [show v ^ 2 / w l t = |v| * (|v| / w l t) by rw [← sq_abs]; ring]
        linarith [mul_le_mul_of_nonneg_left hvy (abs_nonneg v)]
      have h1 := mul_le_mul_of_nonneg_left hv_le (by positivity : 0 ≤ 2 / δ)
      have h2 : 0 ≤ 2 * |M t| := by positivity
      simp only [Pi.add_apply, Real.norm_eq_abs]; linarith
  refine ⟨hsq_int, (hKw_deriv_int.sub hsq_int).congr ?_⟩
  filter_upwards [ae_restrict_mem hJ] with t ht
  dsimp only [Pi.sub_apply]; rw [deriv_oneParamKernel_mul_weight hΛ hw hKw hl ht]; ring

private theorem hasDerivAt_log_and_deriv_log_oneParamIntegral (hJ : MeasurableSet J)
    (hμJ : 0 < μ J) (hΛ : IsOpen Λ) (hw : HasParamRegularity μ J Λ w)
    (hKw : HasDerivDomination μ J Λ (fun l t ↦ oneParamKernel w l t * w l t))
    {l : ℝ} (hl : l ∈ Λ) :
    HasDerivAt (fun r ↦ Real.log (oneParamIntegral μ J w r))
        (∫ t, oneParamKernel w l t ∂(oneParamLaw μ J w l)) l ∧
      HasDerivAt (deriv (fun r ↦ Real.log (oneParamIntegral μ J w r)))
        (Var[oneParamKernel w l; oneParamLaw μ J w l] +
          ∫ t, deriv (fun r ↦ oneParamKernel w r t) l ∂(oneParamLaw μ J w l)) l := by
  let N : ℝ → ℝ := fun r ↦ ∫ t in J, oneParamKernel w r t * w r t ∂μ
  let Φ : ℝ → ℝ := oneParamIntegral μ J w
  have hw_dom := hw.hasDerivDomination
  have hΦ_pos : ∀ r ∈ Λ, 0 < Φ r := fun r hr ↦
    oneParamIntegral_pos hJ hμJ (hw.integrableOn r hr) (hw.pos r hr)
  have hΦ_deriv : ∀ r ∈ Λ, HasDerivAt Φ (N r) r := fun r hr ↦ by
    have hd := (hw.hasDerivAt_weightIntegral hJ hΛ hr).2
    have heq : (∫ t in J, deriv (fun s ↦ w s t) r ∂μ) = N r :=
      setIntegral_congr_fun hJ fun t ht ↦
        deriv_oneParamWeight_eq_oneParamKernel_mul (hw.pos r hr t ht)
          (((hw_dom.contDiffOn t ht).differentiableOn one_ne_zero r hr).differentiableAt
            (hΛ.mem_nhds hr))
    rwa [heq] at hd
  have hlog_deriv : ∀ r ∈ Λ, HasDerivAt (fun s ↦ Real.log (Φ s)) (N r / Φ r) r :=
    fun r hr ↦ (hΦ_deriv r hr).log (hΦ_pos r hr).ne'
  have hexp_eq : ∀ r ∈ Λ, ∫ t, oneParamKernel w r t ∂(oneParamLaw μ J w r) = N r / Φ r :=
    fun r hr ↦ by
      rw [integral_oneParamLaw hJ (hw.integrableOn r hr).aestronglyMeasurable
        (fun t ht ↦ (hw.pos r hr t ht).le) (hΦ_pos r hr).le]; dsimp [N, Φ]; ring
  refine ⟨hexp_eq l hl ▸ hlog_deriv l hl, ?_⟩
  have hquot_deriv := ((hKw.hasDerivAt_setIntegral hJ hΛ hl).2).fun_div (hΦ_deriv l hl)
    (hΦ_pos l hl).ne'
  obtain ⟨hsq_int, hdK_int⟩ := integrableOn_sq_kernel_and_deriv_kernel hJ hΛ hw hKw hl
  have : IsProbabilityMeasure (oneParamLaw μ J w l) :=
    isProbabilityMeasure_oneParamLaw hJ (hw.integrableOn l hl) (hΦ_pos l hl)
      fun t ht ↦ (hw.pos l hl t ht).le
  have hK_int_P := (integrable_oneParamLaw_iff hJ (hΦ_pos l hl)
    (fun t ht ↦ (hw.pos l hl t ht).le) (hw.integrableOn l hl).aestronglyMeasurable).mpr
    (hKw.integrableOn l hl)
  have hK_sq_P := (integrable_oneParamLaw_iff hJ (hΦ_pos l hl)
    (fun t ht ↦ (hw.pos l hl t ht).le) (hw.integrableOn l hl).aestronglyMeasurable).mpr hsq_int
  have hvar : Var[oneParamKernel w l; oneParamLaw μ J w l] =
      (∫ t in J, (oneParamKernel w l t) ^ 2 * w l t ∂μ) / Φ l - (N l / Φ l) ^ 2 := by
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq hK_int_P.aestronglyMeasurable).mpr hK_sq_P)]
    change (∫ t, (oneParamKernel w l t) ^ 2 ∂(oneParamLaw μ J w l)) -
      (∫ t, oneParamKernel w l t ∂(oneParamLaw μ J w l)) ^ 2 = _
    rw [hexp_eq l hl, integral_oneParamLaw hJ (hw.integrableOn l hl).aestronglyMeasurable
      (fun t ht ↦ (hw.pos l hl t ht).le) (hΦ_pos l hl).le]; dsimp [Φ]; ring
  have hdK_exp : ∫ t, deriv (fun r ↦ oneParamKernel w r t) l ∂(oneParamLaw μ J w l) =
      (∫ t in J, deriv (fun r ↦ oneParamKernel w r t) l * w l t ∂μ) / Φ l := by
    rw [integral_oneParamLaw hJ (hw.integrableOn l hl).aestronglyMeasurable
      (fun t ht ↦ (hw.pos l hl t ht).le) (hΦ_pos l hl).le]; dsimp [Φ]; ring
  have hsplit : ∫ t in J, deriv (fun s ↦ oneParamKernel w s t * w s t) l ∂μ =
      (∫ t in J, deriv (fun r ↦ oneParamKernel w r t) l * w l t ∂μ) +
        (∫ t in J, (oneParamKernel w l t) ^ 2 * w l t ∂μ) := by
    rw [← integral_add hdK_int hsq_int]
    exact setIntegral_congr_fun hJ fun t ht ↦ deriv_oneParamKernel_mul_weight hΛ hw hKw hl ht
  have htarget : ((∫ t in J, deriv (fun s ↦ oneParamKernel w s t * w s t) l ∂μ) * Φ l -
      N l * N l) / (Φ l) ^ 2 =
      Var[oneParamKernel w l; oneParamLaw μ J w l] +
        ∫ t, deriv (fun r ↦ oneParamKernel w r t) l ∂(oneParamLaw μ J w l) := by
    rw [hsplit, hvar, hdK_exp]; field_simp [(hΦ_pos l hl).ne']; ring
  exact (htarget ▸ hquot_deriv).congr_of_eventuallyEq (by
    filter_upwards [hΛ.mem_nhds hl] with r hr using (hlog_deriv r hr).deriv)

/-- Variance plus kernel-derivative expectation identity for the second parameter log-derivative of
$\Phi(\lambda) = \int_J w_\lambda(t)\,\mathrm{d}\mu(t)$. -/
theorem deriv_deriv_log_oneParamIntegral_eq_variance_add_integral (hJ : MeasurableSet J)
    (hμJ : 0 < μ J) (hΛ : IsOpen Λ) (hw : HasParamRegularity μ J Λ w)
    (hKw : HasDerivDomination μ J Λ (fun l t ↦ oneParamKernel w l t * w l t))
    {l : ℝ} (hl : l ∈ Λ) :
    deriv (deriv (fun r ↦ Real.log (oneParamIntegral μ J w r))) l =
      Var[oneParamKernel w l; oneParamLaw μ J w l] +
        ∫ t, deriv (fun r ↦ oneParamKernel w r t) l ∂(oneParamLaw μ J w l) :=
  (hasDerivAt_log_and_deriv_log_oneParamIntegral hJ hμJ hΛ hw hKw hl).2.deriv

/-- `iteratedDeriv 2` form of `deriv_deriv_log_oneParamIntegral_eq_variance_add_integral`. -/
theorem iteratedDeriv_two_log_oneParamIntegral_eq_variance_add_integral (hJ : MeasurableSet J)
    (hμJ : 0 < μ J) (hΛ : IsOpen Λ) (hw : HasParamRegularity μ J Λ w)
    (hKw : HasDerivDomination μ J Λ (fun l t ↦ oneParamKernel w l t * w l t))
    {l : ℝ} (hl : l ∈ Λ) :
    iteratedDeriv 2 (fun r ↦ Real.log (oneParamIntegral μ J w r)) l =
      Var[oneParamKernel w l; oneParamLaw μ J w l] +
        ∫ t, deriv (fun r ↦ oneParamKernel w r t) l ∂(oneParamLaw μ J w l) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_deriv_log_oneParamIntegral_eq_variance_add_integral hJ hμJ hΛ hw hKw hl

/-- Random-variable (`HasLaw`) form of the variance-plus-expectation curvature identity: for
$X \sim P_\lambda$, $\partial_\lambda^2 \log \Phi(\lambda) = \mathrm{Var}(K_\lambda(X)) +
\mathbb{E}[\partial_\lambda K_\lambda(X)]$. -/
theorem hasLaw_deriv_deriv_log_oneParamIntegral_eq_variance_add_integral {Ω : Type*}
    [MeasurableSpace Ω] {P_amb : Measure Ω} {X : Ω → α} (hJ : MeasurableSet J) (hμJ : 0 < μ J)
    (hΛ : IsOpen Λ) (hw : HasParamRegularity μ J Λ w)
    (hKw : HasDerivDomination μ J Λ (fun l t ↦ oneParamKernel w l t * w l t))
    {l : ℝ} (hl : l ∈ Λ) (hX : HasLaw X (oneParamLaw μ J w l) P_amb) :
    deriv (deriv (fun r ↦ Real.log (oneParamIntegral μ J w r))) l =
      Var[fun z ↦ oneParamKernel w l (X z); P_amb] +
        ∫ z, deriv (fun r ↦ oneParamKernel w r (X z)) l ∂P_amb := by
  have hΦ := oneParamIntegral_pos hJ hμJ (hw.integrableOn l hl) (hw.pos l hl)
  have hK_int := (integrable_oneParamLaw_iff hJ hΦ (fun t ht ↦ (hw.pos l hl t ht).le)
    (hw.integrableOn l hl).aestronglyMeasurable).mpr (hKw.integrableOn l hl)
  have hdK_int := (integrable_oneParamLaw_iff hJ hΦ (fun t ht ↦ (hw.pos l hl t ht).le)
    (hw.integrableOn l hl).aestronglyMeasurable).mpr
      (integrableOn_sq_kernel_and_deriv_kernel hJ hΛ hw hKw hl).2
  have hvar_eq : Var[fun z ↦ oneParamKernel w l (X z); P_amb] =
      Var[oneParamKernel w l; oneParamLaw μ J w l] := by
    change Var[(oneParamKernel w l) ∘ X; P_amb] = _
    rw [← variance_map (hX.map_eq.symm ▸ hK_int.aemeasurable) hX.aemeasurable, hX.map_eq]
  let dK : α → ℝ := fun t ↦ deriv (fun r ↦ oneParamKernel w r t) l
  have hint_eq : (∫ z, dK (X z) ∂P_amb) = ∫ t, dK t ∂(oneParamLaw μ J w l) := by
    rw [← integral_map (f := dK) hX.aemeasurable (hX.map_eq.symm ▸ hdK_int.aestronglyMeasurable),
      hX.map_eq]
  rw [hvar_eq]; dsimp only [dK] at hint_eq; rw [hint_eq]
  exact deriv_deriv_log_oneParamIntegral_eq_variance_add_integral hJ hμJ hΛ hw hKw hl

/-- Log-convexity criterion from the variance rule: if $\Lambda$ is open and convex and
$\partial_\lambda K_\lambda(t) \ge 0$ for all $\lambda \in \Lambda$ and $t \in J$, then
$\lambda \mapsto \log \Phi(\lambda)$ is convex on $\Lambda$. -/
theorem convexOn_log_oneParamIntegral_of_deriv_kernel_nonneg (hJ : MeasurableSet J)
    (hμJ : 0 < μ J) (hΛ : IsOpen Λ) (hΛconv : Convex ℝ Λ) (hw : HasParamRegularity μ J Λ w)
    (hKw : HasDerivDomination μ J Λ (fun l t ↦ oneParamKernel w l t * w l t))
    (hK_nn : ∀ l ∈ Λ, ∀ t ∈ J, 0 ≤ deriv (fun r ↦ oneParamKernel w r t) l) :
    ConvexOn ℝ Λ (fun l ↦ Real.log (oneParamIntegral μ J w l)) := by
  let g : ℝ → ℝ := fun l ↦ Real.log (oneParamIntegral μ J w l)
  have hboth := fun l (hl : l ∈ Λ) ↦
    hasDerivAt_log_and_deriv_log_oneParamIntegral hJ hμJ hΛ hw hKw hl
  refine convexOn_of_deriv2_nonneg' hΛconv
    (fun l hl ↦ (hboth l hl).1.differentiableAt.differentiableWithinAt)
    (fun l hl ↦ (hboth l hl).2.differentiableAt.differentiableWithinAt) fun l hl ↦ ?_
  change 0 ≤ deriv (deriv g) l; rw [(hboth l hl).2.deriv]
  have hmem : ∀ᵐ t ∂(oneParamLaw μ J w l), t ∈ J := by
    rw [ae_iff]; exact oneParamLaw_compl_eq_zero hJ w l
  exact add_nonneg (variance_nonneg _ _)
    (integral_nonneg_of_ae (hmem.mono fun t ht ↦ hK_nn l hl t ht))

/-- Variance identity when the kernel $K_\lambda(t) = K_0(t)$ on $J$ does not depend on $\lambda$:
$\partial_\lambda^2 \log \Phi(\lambda) = \mathrm{Var}_{P_\lambda}(K_\lambda)$. -/
theorem deriv_deriv_log_oneParamIntegral_eq_variance_of_indep (hJ : MeasurableSet J)
    (hμJ : 0 < μ J) (hΛ : IsOpen Λ) (hw : HasParamRegularity μ J Λ w)
    (hKw : HasDerivDomination μ J Λ (fun l t ↦ oneParamKernel w l t * w l t))
    (hindep : ∃ K₀ : α → ℝ, ∀ l ∈ Λ, ∀ t ∈ J, oneParamKernel w l t = K₀ t)
    {l : ℝ} (hl : l ∈ Λ) :
    deriv (deriv (fun r ↦ Real.log (oneParamIntegral μ J w r))) l =
      Var[oneParamKernel w l; oneParamLaw μ J w l] := by
  obtain ⟨K₀, hK₀⟩ := hindep
  rw [deriv_deriv_log_oneParamIntegral_eq_variance_add_integral hJ hμJ hΛ hw hKw hl]
  have hmem : ∀ᵐ t ∂(oneParamLaw μ J w l), t ∈ J := by
    rw [ae_iff]; exact oneParamLaw_compl_eq_zero hJ w l
  have hae_zero : (fun t ↦ deriv (fun r ↦ oneParamKernel w r t) l) =ᵐ[oneParamLaw μ J w l] 0 := by
    filter_upwards [hmem] with t ht
    have hev : (fun r ↦ oneParamKernel w r t) =ᶠ[𝓝 l] fun _ ↦ K₀ t := by
      filter_upwards [hΛ.mem_nhds hl] with r hr using hK₀ r hr t ht
    rw [hev.deriv_eq, deriv_const]; rfl
  rw [integral_congr_ae hae_zero, Pi.zero_def, integral_zero, add_zero]

/-- Log-convexity of $\Phi(\lambda)$ when $K_\lambda(t)$ on $J$ does not depend on $\lambda$. -/
theorem convexOn_log_oneParamIntegral_of_indep (hJ : MeasurableSet J) (hμJ : 0 < μ J)
    (hΛ : IsOpen Λ) (hΛconv : Convex ℝ Λ) (hw : HasParamRegularity μ J Λ w)
    (hKw : HasDerivDomination μ J Λ (fun l t ↦ oneParamKernel w l t * w l t))
    (hindep : ∃ K₀ : α → ℝ, ∀ l ∈ Λ, ∀ t ∈ J, oneParamKernel w l t = K₀ t) :
    ConvexOn ℝ Λ (fun l ↦ Real.log (oneParamIntegral μ J w l)) := by
  obtain ⟨K₀, hK₀⟩ := hindep
  refine convexOn_log_oneParamIntegral_of_deriv_kernel_nonneg hJ hμJ hΛ hΛconv hw hKw
    fun l hl t ht ↦ ?_
  have hev : (fun r ↦ oneParamKernel w r t) =ᶠ[𝓝 l] fun _ ↦ K₀ t := by
    filter_upwards [hΛ.mem_nhds hl] with r hr using hK₀ r hr t ht
  rw [hev.deriv_eq, deriv_const]

end OneParamVariance

/-- Turán determinant inequality for positive log-convex functions: if $\log F$ is convex on
$\Lambda$, $F > 0$ on $\Lambda$, $u \in \Lambda$, $\alpha, \beta \ge 0$, and
$u + \alpha + \beta \in \Lambda$, then
$F(u + \alpha)\, F(u + \beta) \le F(u)\, F(u + \alpha + \beta)$. -/
theorem mul_le_mul_of_convexOn_log {Λ : Set ℝ} {F : ℝ → ℝ}
    (hconv : ConvexOn ℝ Λ (fun l ↦ Real.log (F l))) (hF : ∀ l ∈ Λ, 0 < F l)
    {u α β : ℝ} (hu : u ∈ Λ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (huαβ : u + α + β ∈ Λ) :
    F (u + α) * F (u + β) ≤ F u * F (u + α + β) := by
  rcases eq_or_lt_of_le (add_nonneg hα hβ) with hsum0 | hsum_pos
  · obtain ⟨rfl, rfl⟩ : α = 0 ∧ β = 0 := ⟨by linarith, by linarith⟩; simp
  · let t := α / (α + β); let s := β / (α + β)
    have ht_nn : 0 ≤ t := div_nonneg hα hsum_pos.le
    have hs_nn : 0 ≤ s := div_nonneg hβ hsum_pos.le
    have hst : s + t = 1 := by dsimp [s, t]; field_simp [hsum_pos.ne']; ring
    have hts : t + s = 1 := by linarith
    have comb_α : s • u + t • (u + α + β) = u + α := by
      simp only [smul_eq_mul, s, t]; field_simp [hsum_pos.ne']; ring
    have comb_β : t • u + s • (u + α + β) = u + β := by
      simp only [smul_eq_mul, s, t]; field_simp [hsum_pos.ne']; ring
    have huα : u + α ∈ Λ := comb_α ▸ hconv.1 hu huαβ hs_nn ht_nn hst
    have huβ : u + β ∈ Λ := comb_β ▸ hconv.1 hu huαβ ht_nn hs_nn hts
    have h1 := hconv.2 hu huαβ hs_nn ht_nn hst
    have h2 := hconv.2 hu huαβ ht_nn hs_nn hts
    rw [comb_α] at h1; rw [comb_β] at h2; simp only [smul_eq_mul] at h1 h2
    have hlog : Real.log (F (u + α)) + Real.log (F (u + β)) ≤
        Real.log (F u) + Real.log (F (u + α + β)) := by
      have : (s + t) * Real.log (F u) + (t + s) * Real.log (F (u + α + β)) =
          Real.log (F u) + Real.log (F (u + α + β)) := by rw [hst, hts, one_mul, one_mul]
      linarith
    rw [← Real.log_mul (hF _ huα).ne' (hF _ huβ).ne',
      ← Real.log_mul (hF _ hu).ne' (hF _ huαβ).ne'] at hlog
    exact (Real.log_le_log_iff (mul_pos (hF _ huα) (hF _ huβ))
      (mul_pos (hF _ hu) (hF _ huαβ))).mp hlog

/-- Shifted-quotient monotonicity for positive log-convex functions: if $\log F$ is convex on
$\Lambda$, $F > 0$ on $\Lambda$, and $\delta \ge 0$, then $\lambda \mapsto F(\lambda + \delta) /
F(\lambda)$ is nondecreasing on $\{\lambda \in \Lambda \mid \lambda + \delta \in \Lambda\}$. -/
theorem monotoneOn_div_shift_of_convexOn_log {Λ : Set ℝ} {F : ℝ → ℝ}
    (hconv : ConvexOn ℝ Λ (fun l ↦ Real.log (F l))) (hF : ∀ l ∈ Λ, 0 < F l)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    MonotoneOn (fun l ↦ F (l + δ) / F l) {l ∈ Λ | l + δ ∈ Λ} := by
  intro l₁ hl₁ l₂ hl₂ hle
  have hcomb : l₁ + (l₂ - l₁) + δ = l₂ + δ := by ring
  have hmul := mul_le_mul_of_convexOn_log hconv hF hl₁.1 (sub_nonneg.mpr hle) hδ (hcomb ▸ hl₂.2)
  rw [show l₁ + (l₂ - l₁) = l₂ by ring] at hmul
  rw [div_le_div_iff₀ (hF l₁ hl₁.1) (hF l₂ hl₂.1)]; linarith

/-! ### 2. Positive Laplace Transform and Bohr–Mollerup Gamma Example -/

private theorem oneParamKernel_laplace (l u : ℝ) :
    oneParamKernel (fun r v ↦ Real.exp (-r * v)) l u = -u := by
  rw [oneParamKernel_def, show (fun r : ℝ ↦ Real.log (Real.exp (-r * u))) = fun r ↦ -r * u from
    funext fun r ↦ Real.log_exp (-r * u), (((hasDerivAt_id' l).fun_neg).mul_const u).deriv]; ring

private theorem laplace_hasParamRegularity_and_domination {I : Set ℝ} (hI : IsOpen I)
    {ν : Measure ℝ} (hν : ∀ l ∈ I, Integrable (fun u ↦ Real.exp (-l * u)) ν) :
    HasParamRegularity ν Set.univ I (fun l u ↦ Real.exp (-l * u)) ∧
      HasDerivDomination ν Set.univ I
        (fun l u ↦ oneParamKernel (fun r v ↦ Real.exp (-r * v)) l u * Real.exp (-l * u)) := by
  have hexp_bound : ∀ {a b : ℝ}, a ≤ b → Set.Icc a b ⊆ I →
      ∃ δ > 0, (a - δ) ∈ I ∧ (b + δ) ∈ I ∧ ∀ u : ℝ, ∀ r ∈ Set.Icc a b,
        Real.exp (δ * |u| - r * u) ≤ Real.exp (-(a - δ) * u) + Real.exp (-(b + δ) * u) := by
    intro a b hab hsub
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.mp hI a (hsub ⟨le_rfl, hab⟩)
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.mp hI b (hsub ⟨hab, le_rfl⟩)
    let δ := min (ε₁ / 2) (ε₂ / 2)
    have hδ : 0 < δ := lt_min (half_pos hε₁) (half_pos hε₂)
    refine ⟨δ, hδ,
      hb₁ (by rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
              exact (min_le_left _ _).trans_lt (half_lt_self hε₁)),
      hb₂ (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
              exact (min_le_right _ _).trans_lt (half_lt_self hε₂)),
      fun u r hr ↦ ?_⟩
    rcases le_or_gt 0 u with hu | hu
    · exact (Real.exp_le_exp.mpr (by rw [abs_of_nonneg hu]; nlinarith [hr.1])).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.mpr (by rw [abs_of_neg hu]; nlinarith [hr.2])).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hw : HasParamRegularity ν Set.univ I (fun l u ↦ Real.exp (-l * u)) := by
    refine ⟨fun _ _ _ _ ↦ Real.exp_pos _, fun u _ ↦ ?_, fun r hr ↦ ?_, fun a b hab hsub ↦ ?_⟩
    · rw [show (fun r : ℝ ↦ Real.log (Real.exp (-r * u))) = fun r ↦ -r * u from
        funext fun r ↦ Real.log_exp (-r * u)]
      exact (contDiff_id.neg.mul contDiff_const).contDiffOn
    · rw [IntegrableOn, Measure.restrict_univ]; exact hν r hr
    · obtain ⟨δ, hδ, haδ, hbδ, hbound⟩ := hexp_bound hab hsub
      refine ⟨fun u ↦ δ⁻¹ * (Real.exp (-(a - δ) * u) + Real.exp (-(b + δ) * u)),
        by rw [IntegrableOn, Measure.restrict_univ]; exact ((hν _ haδ).add (hν _ hbδ)).const_mul _,
        ae_of_all _ fun u r hr ↦ ?_⟩
      rw [((((hasDerivAt_id' r).fun_neg).mul_const u).exp).deriv, abs_mul,
        abs_of_pos (Real.exp_pos _), show |-1 * u| = |u| by simp, mul_comm]
      have hu_le : |u| ≤ δ⁻¹ * Real.exp (δ * |u|) := by
        rw [← div_eq_inv_mul, le_div_iff₀' hδ]; linarith [Real.add_one_le_exp (δ * |u|)]
      exact (mul_le_mul_of_nonneg_right hu_le (Real.exp_pos _).le).trans
        (by rw [mul_assoc, ← Real.exp_add, show δ * |u| + -r * u = δ * |u| - r * u by ring]
            exact mul_le_mul_of_nonneg_left (hbound u r hr) (inv_nonneg.mpr hδ.le))
  refine ⟨hw, fun u _ ↦ ?_, fun r hr ↦ ?_, fun a b hab hsub ↦ ?_⟩
  · rw [show (fun r : ℝ ↦ oneParamKernel (fun s v ↦ Real.exp (-s * v)) r u * Real.exp (-r * u)) =
      fun r ↦ (-u) * Real.exp (-r * u) from funext fun r ↦ by rw [oneParamKernel_laplace]]
    exact (contDiff_const.mul (contDiff_id.neg.mul contDiff_const).exp).contDiffOn
  · exact (hw.hasDerivAt_weightIntegral MeasurableSet.univ hI hr).1.congr_fun (fun u _ ↦
      deriv_oneParamWeight_eq_oneParamKernel_mul (w := fun l v ↦ Real.exp (-l * v))
        (Real.exp_pos _) ((((hasDerivAt_id' r).fun_neg).mul_const u).exp).differentiableAt)
      MeasurableSet.univ
  · obtain ⟨δ, hδ, haδ, hbδ, hbound⟩ := hexp_bound hab hsub
    refine ⟨fun u ↦ (4 / δ ^ 2) * (Real.exp (-(a - δ) * u) + Real.exp (-(b + δ) * u)),
      by rw [IntegrableOn, Measure.restrict_univ]; exact ((hν _ haδ).add (hν _ hbδ)).const_mul _,
      ae_of_all _ fun u r hr ↦ ?_⟩
    rw [show (fun s : ℝ ↦ oneParamKernel (fun q v ↦ Real.exp (-q * v)) s u *
      Real.exp (-s * u)) = fun s ↦ (-u) * Real.exp (-s * u) from
        funext fun s ↦ by rw [oneParamKernel_laplace]]
    rw [(((((hasDerivAt_id' r).fun_neg).mul_const u).exp).const_mul (-u)).deriv,
      show |(-u) * (Real.exp (-r * u) * (-1 * u))| = |u| ^ 2 * Real.exp (-r * u) by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), show |-1 * u| = |u| by simp]
        ring]
    have hsq_le : (δ * |u|) ^ 2 ≤ 4 * Real.exp (δ * |u|) := by
      have h1 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (δ * |u| / 2)) 2
      have hnn : 0 ≤ δ * |u| := by positivity
      rw [sq (Real.exp _), ← Real.exp_add, show δ * |u| / 2 + δ * |u| / 2 = δ * |u| by ring] at h1
      nlinarith
    have hu2_le : |u| ^ 2 ≤ (4 / δ ^ 2) * Real.exp (δ * |u|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ 2)]
      linarith [show |u| ^ 2 * δ ^ 2 = (δ * |u|) ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_right hu2_le (Real.exp_pos _).le).trans
      (by rw [mul_assoc, ← Real.exp_add, show δ * |u| + -r * u = δ * |u| - r * u by ring]
          exact mul_le_mul_of_nonneg_left (hbound u r hr) (by positivity))

private theorem measure_univ_pos_of_laplace_pos {ν : Measure ℝ} {l : ℝ}
    (hpos : 0 < ∫ u, Real.exp (-l * u) ∂ν) : 0 < ν Set.univ := by
  by_contra h0
  rw [Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp (not_lt.mp h0)),
    integral_zero_measure] at hpos
  exact hpos.false

/-- Second parameter log-derivative of a positive Laplace transform $F(\lambda) =
\int_{\mathbb{R}} e^{-\lambda u}\,\mathrm{d}\nu(u)$ equals the variance of the identity under the
exponentially tilted probability law $P_\lambda$. -/
theorem deriv_deriv_log_laplaceTransform_eq_variance {I : Set ℝ} (hI : IsOpen I) {ν : Measure ℝ}
    (hν : ∀ l ∈ I, Integrable (fun u ↦ Real.exp (-l * u)) ν ∧ 0 < ∫ u, Real.exp (-l * u) ∂ν)
    {l : ℝ} (hl : l ∈ I) :
    deriv (deriv (fun r ↦ Real.log (∫ u, Real.exp (-r * u) ∂ν))) l =
      Var[id; oneParamLaw ν Set.univ (fun r u ↦ Real.exp (-r * u)) l] := by
  obtain ⟨hw, hKw⟩ := laplace_hasParamRegularity_and_domination hI fun r hr ↦ (hν r hr).1
  have hid := deriv_deriv_log_oneParamIntegral_eq_variance_of_indep MeasurableSet.univ
    (measure_univ_pos_of_laplace_pos (hν l hl).2) hI hw hKw
    ⟨fun u ↦ -u, fun r _ u _ ↦ oneParamKernel_laplace r u⟩ hl
  rw [show (fun r ↦ Real.log (∫ u, Real.exp (-r * u) ∂ν)) =
      fun r ↦ Real.log (oneParamIntegral ν Set.univ (fun s u ↦ Real.exp (-s * u)) r) from
        funext fun r ↦ by rw [oneParamIntegral_def, Measure.restrict_univ],
    hid, show oneParamKernel (fun s v ↦ Real.exp (-s * v)) l = fun u ↦ -u from
      funext (oneParamKernel_laplace l), variance_fun_neg]; rfl

/-- Every positive Laplace transform $F(\lambda) = \int_{\mathbb{R}} e^{-\lambda u}\,
\mathrm{d}\nu(u)$ on an open convex set $I \subseteq \mathbb{R}$ is log-convex on $I$. -/
theorem convexOn_log_laplaceTransform {I : Set ℝ} (hI : IsOpen I) (hIconv : Convex ℝ I)
    {ν : Measure ℝ}
    (hν : ∀ l ∈ I, Integrable (fun u ↦ Real.exp (-l * u)) ν ∧ 0 < ∫ u, Real.exp (-l * u) ∂ν) :
    ConvexOn ℝ I (fun l ↦ Real.log (∫ u, Real.exp (-l * u) ∂ν)) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨convex_empty, fun _ hx ↦ hx.elim⟩
  obtain ⟨hw, hKw⟩ := laplace_hasParamRegularity_and_domination hI fun r hr ↦ (hν r hr).1
  refine (convexOn_log_oneParamIntegral_of_indep MeasurableSet.univ
    (measure_univ_pos_of_laplace_pos (hν l₀ hl₀).2) hI hIconv hw hKw
    ⟨fun u ↦ -u, fun r _ u _ ↦ oneParamKernel_laplace r u⟩).congr fun l _ ↦ ?_
  dsimp only; rw [oneParamIntegral_def, Measure.restrict_univ]

/-- Euler integral bridge identifying `oneParamIntegral` of $t^{\lambda - 1} e^{-t}$ on
$(0, \infty)$ with `Real.Gamma` for $\lambda > 0$. -/
theorem oneParamIntegral_gammaWeight_eq_gamma {l : ℝ} (hl : 0 < l) :
    oneParamIntegral volume (Set.Ioi 0) (fun r t ↦ t ^ (r - 1) * Real.exp (-t)) l =
      Real.Gamma l := by
  rw [oneParamIntegral_def, Real.Gamma_eq_integral hl]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _

/-- For $t > 0$, the Euler gamma weight kernel equals $\log t$ independently of $\lambda$. -/
theorem oneParamKernel_gammaWeight_eq_log (l : ℝ) {t : ℝ} (ht : 0 < t) :
    oneParamKernel (fun r s ↦ s ^ (r - 1) * Real.exp (-s)) l t = Real.log t := by
  rw [oneParamKernel_def, show (fun r : ℝ ↦ Real.log (t ^ (r - 1) * Real.exp (-t))) =
    fun r ↦ (r - 1) * Real.log t - t from funext fun r ↦ by
      rw [Real.log_mul (Real.rpow_pos_of_pos ht _).ne' (Real.exp_pos _).ne',
        Real.log_rpow ht, Real.log_exp]; ring,
    ((((hasDerivAt_id' l).sub_const 1).mul_const (Real.log t)).sub_const t).deriv]; ring

private theorem abs_log_le_rpow_of_ge_one {u δ : ℝ} (hu : 1 ≤ u) (hδ : 0 < δ) :
    |Real.log u| ≤ (2 / δ) * u ^ δ ∧ |Real.log u| ^ 2 ≤ (4 / δ ^ 2) * u ^ δ := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hlog_pow : Real.log (u ^ (δ / 2)) = (δ / 2) * |Real.log u| := by
    rw [Real.log_rpow hu_pos, abs_of_nonneg (Real.log_nonneg hu)]
  have habs : |Real.log u| ≤ (2 / δ) * u ^ (δ / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (δ / 2)), hlog_pow]
  refine ⟨habs.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hu (by linarith)) (by positivity)), ?_⟩
  have hsq2 : ((2 / δ) * u ^ (δ / 2)) ^ 2 = (4 / δ ^ 2) * u ^ δ := by
    rw [mul_pow, ← Real.rpow_natCast (u ^ (δ / 2)) 2, ← Real.rpow_mul hu_pos.le]; ring_nf
  exact hsq2 ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Parameter regularity and dominated kernel regularity for the Euler gamma weight
$t^{\lambda - 1} e^{-t}$ on $(0, \infty) \times (0, \infty)$. -/
theorem hasParamRegularity_and_domination_gammaWeight :
    HasParamRegularity volume (Set.Ioi 0) (Set.Ioi 0)
      (fun r t ↦ t ^ (r - 1) * Real.exp (-t)) ∧
      HasDerivDomination volume (Set.Ioi 0) (Set.Ioi 0)
        (fun r t ↦ oneParamKernel (fun s u ↦ u ^ (s - 1) * Real.exp (-u)) r t *
          (t ^ (r - 1) * Real.exp (-t))) := by
  have hlog_bound : ∀ {a b : ℝ}, a ≤ b → Set.Icc a b ⊆ Set.Ioi (0 : ℝ) →
      ∃ δ > 0, 0 < a - δ ∧ 0 < b + δ ∧ ∀ t > (0 : ℝ), ∀ r ∈ Set.Icc a b,
        |Real.log t| * t ^ (r - 1) ≤ (2 / δ) * (t ^ ((a - δ) - 1) + t ^ ((b + δ) - 1)) ∧
        |Real.log t| ^ 2 * t ^ (r - 1) ≤ (4 / δ ^ 2) * (t ^ ((a - δ) - 1) + t ^ ((b + δ) - 1)) := by
    intro a b hab hsub
    have ha : 0 < a := hsub ⟨le_rfl, hab⟩
    let δ := a / 2
    have hδ : 0 < δ := half_pos ha
    refine ⟨δ, hδ, by dsimp [δ]; linarith, by dsimp [δ]; linarith, fun t ht r hr ↦ ?_⟩
    rcases le_or_gt t 1 with ht1 | ht1
    · obtain ⟨hb1, hb2⟩ := abs_log_le_rpow_of_ge_one ((one_le_inv₀ ht).mpr ht1) hδ
      rw [Real.log_inv, abs_neg, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at hb1 hb2
      have hr_le := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [hr.1] : a - 1 ≤ r - 1)
      have hcomb : t ^ (-δ) * t ^ (a - 1) = t ^ ((a - δ) - 1) := by rw [← Real.rpow_add ht]; ring_nf
      have hadd : t ^ ((a - δ) - 1) ≤ t ^ ((a - δ) - 1) + t ^ ((b + δ) - 1) :=
        le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)
      exact ⟨(mul_le_mul hb1 hr_le (Real.rpow_nonneg ht.le _) (by positivity)).trans
          (by rw [mul_assoc, hcomb]; exact mul_le_mul_of_nonneg_left hadd (by positivity)),
        (mul_le_mul hb2 hr_le (Real.rpow_nonneg ht.le _) (by positivity)).trans
          (by rw [mul_assoc, hcomb]; exact mul_le_mul_of_nonneg_left hadd (by positivity))⟩
    · obtain ⟨hb1, hb2⟩ := abs_log_le_rpow_of_ge_one ht1.le hδ
      have hr_le := Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith [hr.2] : r - 1 ≤ b - 1)
      have hcomb : t ^ δ * t ^ (b - 1) = t ^ ((b + δ) - 1) := by rw [← Real.rpow_add ht]; ring_nf
      have hadd : t ^ ((b + δ) - 1) ≤ t ^ ((a - δ) - 1) + t ^ ((b + δ) - 1) :=
        le_add_of_nonneg_left (Real.rpow_nonneg ht.le _)
      exact ⟨(mul_le_mul hb1 hr_le (Real.rpow_nonneg ht.le _) (by positivity)).trans
          (by rw [mul_assoc, hcomb]; exact mul_le_mul_of_nonneg_left hadd (by positivity)),
        (mul_le_mul hb2 hr_le (Real.rpow_nonneg ht.le _) (by positivity)).trans
          (by rw [mul_assoc, hcomb]; exact mul_le_mul_of_nonneg_left hadd (by positivity))⟩
  have hGamma_int : ∀ {s : ℝ}, 0 < s →
      IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Set.Ioi 0) volume := fun hs ↦
    (Real.GammaIntegral_convergent hs).congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioi
  have hw : HasParamRegularity volume (Set.Ioi 0) (Set.Ioi 0)
      (fun r t ↦ t ^ (r - 1) * Real.exp (-t)) := by
    refine ⟨fun _ _ t ht ↦ mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _), fun t ht ↦ ?_,
      fun _ hr ↦ hGamma_int hr, fun a b hab hsub ↦ ?_⟩
    · rw [show (fun r : ℝ ↦ Real.log (t ^ (r - 1) * Real.exp (-t))) =
        fun r ↦ (r - 1) * Real.log t - t from funext fun r ↦ by
          rw [Real.log_mul (Real.rpow_pos_of_pos ht _).ne' (Real.exp_pos _).ne',
            Real.log_rpow ht, Real.log_exp]; ring]
      exact (((contDiff_id.sub contDiff_const).mul contDiff_const).sub contDiff_const).contDiffOn
    · obtain ⟨δ, _, haδ, hbδ, hbound⟩ := hlog_bound hab hsub
      refine ⟨fun t ↦ (2 / δ) * (t ^ ((a - δ) - 1) * Real.exp (-t) +
        t ^ ((b + δ) - 1) * Real.exp (-t)),
        ((hGamma_int haδ).add (hGamma_int hbδ)).const_mul _,
        (ae_restrict_mem measurableSet_Ioi).mono fun t ht r hr ↦ ?_⟩
      rw [((((hasDerivAt_id' r).sub_const 1).const_rpow ht).mul_const (Real.exp (-t))).deriv,
        mul_one, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _),
        abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right (hbound t ht r hr).1 (Real.exp_pos _).le).trans_eq (by ring)
  refine ⟨hw, fun t ht ↦ ?_, fun r hr ↦ ?_, fun a b hab hsub ↦ ?_⟩
  · rw [show (fun r : ℝ ↦ oneParamKernel (fun s u ↦ u ^ (s - 1) * Real.exp (-u)) r t *
      (t ^ (r - 1) * Real.exp (-t))) =
      fun r ↦ Real.log t * (Real.exp (Real.log t * (r - 1)) * Real.exp (-t)) from
        funext fun r ↦ by rw [oneParamKernel_gammaWeight_eq_log r ht, Real.rpow_def_of_pos ht]]
    exact (contDiff_const.mul
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp.mul contDiff_const)).contDiffOn
  · exact (hw.hasDerivAt_weightIntegral measurableSet_Ioi isOpen_Ioi hr).1.congr_fun
      (fun t ht ↦ deriv_oneParamWeight_eq_oneParamKernel_mul
        (w := fun s u ↦ u ^ (s - 1) * Real.exp (-u))
        (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _))
        ((((hasDerivAt_id' r).sub_const 1).const_rpow ht).mul_const
          (Real.exp (-t))).differentiableAt) measurableSet_Ioi
  · obtain ⟨δ, _, haδ, hbδ, hbound⟩ := hlog_bound hab hsub
    refine ⟨fun t ↦ (4 / δ ^ 2) * (t ^ ((a - δ) - 1) * Real.exp (-t) +
      t ^ ((b + δ) - 1) * Real.exp (-t)),
      ((hGamma_int haδ).add (hGamma_int hbδ)).const_mul _,
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht r hr ↦ ?_⟩
    rw [show (fun s : ℝ ↦ oneParamKernel (fun q u ↦ u ^ (q - 1) * Real.exp (-u)) s t *
        (t ^ (s - 1) * Real.exp (-t))) = fun s ↦ Real.log t * (t ^ (s - 1) * Real.exp (-t)) from
        funext fun s ↦ by rw [oneParamKernel_gammaWeight_eq_log s ht],
      (((((hasDerivAt_id' r).sub_const 1).const_rpow ht).mul_const
        (Real.exp (-t))).const_mul (Real.log t)).deriv, mul_one,
      show |Real.log t * (Real.log t * t ^ (r - 1) * Real.exp (-t))| =
        (|Real.log t| ^ 2 * t ^ (r - 1)) * Real.exp (-t) by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _),
          abs_of_pos (Real.exp_pos _)]; ring]
    exact (mul_le_mul_of_nonneg_right (hbound t ht r hr).2 (Real.exp_pos _).le).trans_eq (by ring)

/-- Bohr–Mollerup variance and trigamma identity: for $\lambda > 0$,
$(\log \Gamma)''(\lambda) = \mathrm{Var}_{P_\lambda}(\log) = \psi^{(1)}(\lambda)$, where $P_\lambda$
is the gamma law on $(0, \infty)$ with weight $t^{\lambda - 1} e^{-t}$. -/
theorem gamma_log_second_deriv_eq_variance_and_trigamma {l : ℝ} (hl : 0 < l) :
    deriv (deriv (fun r ↦ Real.log (Real.Gamma r))) l =
      Var[Real.log; oneParamLaw volume (Set.Ioi 0) (fun r t ↦ t ^ (r - 1) * Real.exp (-t)) l] ∧
      deriv (deriv (fun r ↦ Real.log (Real.Gamma r))) l = Real.polygamma 1 l := by
  obtain ⟨hw, hKw⟩ := hasParamRegularity_and_domination_gammaWeight
  have hid := deriv_deriv_log_oneParamIntegral_eq_variance_of_indep measurableSet_Ioi (by simp)
    isOpen_Ioi hw hKw ⟨Real.log, fun r _ t ht ↦ oneParamKernel_gammaWeight_eq_log r ht⟩ hl
  have hderiv1 : deriv (fun r ↦ Real.log (Real.Gamma r)) =ᶠ[𝓝 l]
      deriv (fun r ↦ Real.log (oneParamIntegral volume (Set.Ioi 0)
        (fun s t ↦ t ^ (s - 1) * Real.exp (-t)) r)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hl] with r hr
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs using
      congrArg Real.log (oneParamIntegral_gammaWeight_eq_gamma hs).symm
  have hmem : ∀ᵐ t ∂(oneParamLaw volume (Set.Ioi 0)
      (fun r s ↦ s ^ (r - 1) * Real.exp (-s)) l), t ∈ Set.Ioi (0 : ℝ) := by
    rw [ae_iff]; exact oneParamLaw_compl_eq_zero measurableSet_Ioi _ l
  have hvar_congr := variance_congr (hmem.mono fun t ht ↦ oneParamKernel_gammaWeight_eq_log l ht)
  refine ⟨by rw [hderiv1.deriv_eq, hid, hvar_congr], ?_⟩
  have hdigamma_ev : deriv (fun r ↦ Real.log (Real.Gamma r)) =ᶠ[𝓝 l] Real.digamma := by
    filter_upwards [isOpen_Ioi.mem_nhds hl] with r (hr : 0 < r)
    exact (Real.digamma_eq_deriv_log_Gamma
      (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).symm
  rw [hdigamma_ev.deriv_eq, ← Real.polygamma_one]

/-- Bohr–Mollerup log-convexity of `Real.Gamma` on $(0, \infty)$ derived via the variance rule. -/
theorem convexOn_log_gamma_Ioi :
    ConvexOn ℝ (Set.Ioi 0) (fun r ↦ Real.log (Real.Gamma r)) := by
  obtain ⟨hw, hKw⟩ := hasParamRegularity_and_domination_gammaWeight
  refine (convexOn_log_oneParamIntegral_of_indep measurableSet_Ioi (by simp) isOpen_Ioi
    (convex_Ioi 0) hw hKw
    ⟨Real.log, fun r _ t ht ↦ oneParamKernel_gammaWeight_eq_log r ht⟩).congr fun l hl ↦ ?_
  dsimp only; rw [oneParamIntegral_gammaWeight_eq_gamma hl]

end Papers.arxiv_2607_02511
