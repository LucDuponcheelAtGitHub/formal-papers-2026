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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.SlitContinuation
public import Papers.arxiv_2607_02511.MeijerGStieltjes

/-!
# Analytic Continuation of Subsection 3.2 Generalized Stieltjes Transforms to $x > -1$

This module bridges the real generalized Stieltjes transforms `karpSitnikStieltjes` and
`meijerGStieltjes` (defined on $(-1, \infty)$) with `Hypergeometric.generalizedSlit` on the cut
complex plane $\{z \in \mathbb{C} \mid -z \in \mathrm{cutPlane}\} = \mathbb{C} \setminus
(-\infty, -1]$ in Lean with standard axioms.

In particular, this extends the hypergeometric forms of the Subsection 3.2 results (Karp–Sitnik
quotient monotonicity and log-convexity, repaired Corollary 3.1, and both branches of Proposition
3.3) from the power-series convergence disk $x \in (-1, 1)$ to the entire analytic continuation
domain $x > -1$.

## Main declarations

All declarations live in `Papers.arxiv_2607_02511`:

* `karpSitnikStieltjesC`, `analyticOnNhd_karpSitnikStieltjesC`, `karpSitnikStieltjesC_ofReal`,
  `karpSitnikStieltjesC_eq_generalizedSlit`, `karpSitnikStieltjes_eq_generalizedSlit`,
  `eq_karpSitnikStieltjes_of_analyticOnNhd`:
  holomorphic extension of `karpSitnikStieltjes` to $\mathbb{C} \setminus (-\infty, -1]$,
  identification with `Hypergeometric.generalizedSlit`, and uniqueness of analytic continuation.
* `generalizedSlit_karpSitnik_quotient_sign_rule`, `convexOn_log_generalized_karpSitnik`,
  `convexOn_log_generalizedSlit_karpSitnik`, `karpSitnik_generalizedSlit_stieltjes_bounds`:
  Karp–Sitnik quotient monotonicity, log-convexity, and two-sided Proposition 3.3 bounds across
  $x > -1$ (plus $(-1, 1)$ series log-convexity).
* `meijerGStieltjesC`, `analyticOnNhd_meijerGStieltjesC`, `meijerGStieltjesC_ofReal`,
  `meijerGStieltjesC_eq_generalizedSlit`, `meijerGStieltjes_eq_generalizedSlit`,
  `eq_meijerGStieltjes_of_analyticOnNhd`, `meijerG_generalizedSlit_quotient_sign_rule`,
  `meijerG_generalizedSlit_stieltjes_bounds`:
  holomorphic extension of `meijerGStieltjes` under $0 < \sum_{i=1}^q (b_i - a_i)$, uniqueness
  of analytic continuation, and repaired Corollary 3.1 and Proposition 3.3 across $x > -1$.

## Source correspondence

* Subsection 3.2, The generalised Stieltjes transform, Corollary 3.1, and Proposition 3.3:
  analytic continuation of ${}_{q+1}F_q(\sigma, \mathbf{a}; \mathbf{b}; -x)$ to $x > -1$.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

/-! ### 1. General Holomorphic Continuation of Unit-Interval Stieltjes Integrals -/

section GeneralStieltjesContinuation

private theorem one_sub_ofReal_mul_mem_slitPlane {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {w : ℂ} (hw : w ∈ Hypergeometric.cutPlane) :
    1 - (s : ℂ) * w ∈ Complex.slitPlane := by
  have hw' : 1 - w ∈ Complex.slitPlane := by simpa [Hypergeometric.cutPlane_def] using hw
  have hconv := Complex.starConvex_one_slitPlane hw' (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
  have heq : (1 - s) • (1 : ℂ) + s • (1 - w) = 1 - (s : ℂ) * w := by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rwa [heq] at hconv

private theorem one_add_ofReal_mul_mem_slitPlane {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {z : ℂ} (hz : -z ∈ Hypergeometric.cutPlane) :
    1 + (s : ℂ) * z ∈ Complex.slitPlane := by
  simpa only [mul_neg, sub_neg_eq_add] using one_sub_ofReal_mul_mem_slitPlane hs0 hs1 hz

private theorem neg_ofReal_mem_cutPlane_iff {x : ℝ} :
    -(x : ℂ) ∈ Hypergeometric.cutPlane ↔ -1 < x := by
  rw [Hypergeometric.mem_cutPlane_iff]
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
    ne_eq, not_true_eq_false, or_false]
  constructor <;> intro h <;> linarith

private theorem integrableOn_karpSitnikDensity_Ioo {q : ℕ} {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) :
    IntegrableOn (karpSitnikDensity q a b) (Set.Ioo (0 : ℝ) 1) volume := by
  by_contra hnot
  have h0 : ∫ s in Set.Ioo (0 : ℝ) 1, karpSitnikDensity q a b s = 0 := integral_undef hnot
  linarith [integral_karpSitnikDensity hab]

private theorem integrableOn_meijerGDensity_div_Ioo {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i)) :
    IntegrableOn (fun s : ℝ ↦ meijerGDensity q a b s / s) (Set.Ioo (0 : ℝ) 1) volume := by
  by_contra hnot
  have h0 : ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (0 : ℝ) * (meijerGDensity q a b s / s) = 0 := by
    refine integral_undef fun hint ↦ hnot ?_
    exact IntegrableOn.congr_fun hint (fun s _ ↦ by simp [Real.rpow_zero]) measurableSet_Ioo
  have hval := integral_rpow_mul_meijerGDensity_div ha hb hsum (r := 0) le_rfl
  rw [h0] at hval
  have hpos : 0 < (∏ i : Fin q, Real.Gamma (a i + 0)) / (∏ i : Fin q, Real.Gamma (b i + 0)) :=
    div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (by linarith [ha i]))
      (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (by linarith [hb i]))
  linarith

private theorem analyticOnNhd_stieltjesC_of_integrableOn {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Set.Ioo (0 : ℝ) 1) volume) (σ : ℝ) :
    AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ∫ s in Set.Ioo (0 : ℝ) 1, (1 - (s : ℂ) * w) ^ (-(σ : ℂ)) * (ρ s : ℂ))
      Hypergeometric.cutPlane := by
  refine DifferentiableOn.analyticOnNhd (fun w₀ hw₀ ↦ ?_) Hypergeometric.isOpen_cutPlane
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Hypergeometric.isOpen_cutPlane w₀ hw₀
  let r₀ : ℝ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr
  have hcball : Metric.closedBall w₀ r₀ ⊆ Hypergeometric.cutPlane := fun w hw ↦
    hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (half_lt_self hr)))
  let K : Set (ℝ × ℂ) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall w₀ r₀
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall w₀ r₀)
  have hK_ne : K.Nonempty :=
    ⟨(0, w₀), ⟨left_mem_Icc.mpr zero_le_one, Metric.mem_closedBall_self hr₀.le⟩⟩
  let g : ℝ × ℂ → ℂ := fun p ↦ 1 - (p.1 : ℂ) * p.2
  have hg_cont : ContinuousOn (fun p : ℝ × ℂ ↦ ‖g p‖) K :=
    (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).mul
      continuous_snd)).norm.continuousOn
  obtain ⟨p_min, hp_min, hp_min_le⟩ := hK_compact.exists_isMinOn hK_ne hg_cont
  obtain ⟨p_max, hp_max, hp_max_le⟩ := hK_compact.exists_isMaxOn hK_ne hg_cont
  let m : ℝ := ‖g p_min‖
  let M : ℝ := ‖g p_max‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (Complex.slitPlane_ne_zero
    (one_sub_ofReal_mul_mem_slitPlane hp_min.1.1 hp_min.1.2 (hcball hp_min.2)))
  have hnorm_bounds : ∀ p ∈ K, m ≤ ‖g p‖ ∧ ‖g p‖ ≤ M := fun p hp ↦
    ⟨hp_min_le hp, hp_max_le hp⟩
  have hcpow_bound : ∀ (γ : ℝ) {s : ℝ} {w : ℂ}, s ∈ Set.Icc (0 : ℝ) 1 →
      w ∈ Metric.closedBall w₀ r₀ →
      ‖(1 - (s : ℂ) * w) ^ (γ : ℂ)‖ ≤ max (m ^ γ) (M ^ γ) := by
    intro γ s w hs hw
    have hslit : 1 - (s : ℂ) * w ∈ Complex.slitPlane :=
      one_sub_ofReal_mul_mem_slitPlane hs.1 hs.2 (hcball hw)
    have hne : 1 - (s : ℂ) * w ≠ 0 := Complex.slitPlane_ne_zero hslit
    rw [Complex.norm_cpow_of_ne_zero hne, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, Real.exp_zero, div_one]
    obtain ⟨hlo, hhi⟩ := hnorm_bounds (s, w) ⟨hs, hw⟩
    by_cases hγ : 0 ≤ γ
    · exact (Real.rpow_le_rpow (norm_nonneg _) hhi hγ).trans (le_max_right _ _)
    · have hγ' : γ ≤ 0 := le_of_not_ge hγ
      exact (Real.rpow_le_rpow_of_nonpos hm_pos hlo hγ').trans (le_max_left _ _)
  let C₀ : ℝ := max (m ^ (-σ)) (M ^ (-σ))
  let C₁ : ℝ := |σ| * max (m ^ (-(σ + 1))) (M ^ (-(σ + 1)))
  let F : ℂ → ℝ → ℂ := fun w s ↦ (1 - (s : ℂ) * w) ^ (-(σ : ℂ)) * (ρ s : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w s ↦
    (-(σ : ℂ)) * (-(s : ℂ)) * (1 - (s : ℂ) * w) ^ (-(σ : ℂ) - 1) * (ρ s : ℂ)
  have hρ_c : AEStronglyMeasurable (fun s : ℝ ↦ (ρ s : ℂ))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hρ.aestronglyMeasurable
  have hcpow_cont : ∀ (γ : ℝ) {w : ℂ}, w ∈ Metric.closedBall w₀ r₀ →
      ContinuousOn (fun s : ℝ ↦ (1 - (s : ℂ) * w) ^ (γ : ℂ)) (Set.Ioo (0 : ℝ) 1) := by
    intro γ w hw s hs
    exact (((continuousAt_const.sub ((Complex.continuous_ofReal.continuousAt).mul
      continuousAt_const)).cpow continuousAt_const
        (one_sub_ofReal_mul_mem_slitPlane hs.1.le hs.2.le (hcball hw))).continuousWithinAt)
  have hF_meas : ∀ᶠ w in 𝓝 w₀,
      AEStronglyMeasurable (F w) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    filter_upwards [Metric.ball_mem_nhds w₀ hr₀] with w hw
    have h1 : AEStronglyMeasurable
        (fun s : ℝ ↦ (1 - (s : ℂ) * w) ^ ((-σ : ℝ) : ℂ) * (ρ s : ℂ))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ((hcpow_cont (-σ) (Metric.ball_subset_closedBall hw)).aestronglyMeasurable
        measurableSet_Ioo).mul hρ_c
    exact h1.congr (ae_of_all _ fun s ↦ by simp [F, Complex.ofReal_neg])
  have hF_int : Integrable (F w₀) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have h0_meas : AEStronglyMeasurable (F w₀) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (((hcpow_cont (-σ) (Metric.mem_closedBall_self hr₀.le)).aestronglyMeasurable
        measurableSet_Ioo).mul hρ_c).congr (ae_of_all _ fun s ↦ by simp [F, Complex.ofReal_neg])
    refine (hρ.norm.const_mul C₀).mono' h0_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hbd := hcpow_bound (-σ) (Ioo_subset_Icc_self hs) (Metric.mem_closedBall_self hr₀.le)
    rw [norm_mul, Complex.norm_real]
    simpa [F, Complex.ofReal_neg] using mul_le_mul_of_nonneg_right hbd (norm_nonneg (ρ s))
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hpre_cont : ContinuousOn
        (fun s : ℝ ↦
          (-(σ : ℂ)) * (-(s : ℂ)) * (1 - (s : ℂ) * w₀) ^ ((-(σ + 1 : ℝ) : ℝ) : ℂ))
        (Set.Ioo (0 : ℝ) 1) :=
      ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn.neg).mul
        (hcpow_cont (-(σ + 1)) (Metric.mem_closedBall_self hr₀.le)))
    refine ((hpre_cont.aestronglyMeasurable measurableSet_Ioo).mul hρ_c).congr
      (ae_of_all _ fun s ↦ ?_)
    dsimp only [F']
    rw [Pi.mul_apply, show (-(σ : ℂ) - 1 : ℂ) = ((-(σ + 1 : ℝ) : ℝ) : ℂ) by push_cast; ring]
  have hbound_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ w ∈ Metric.ball w₀ r₀, ‖F' w s‖ ≤ C₁ * ‖ρ s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs w hw
    have hbd := hcpow_bound (-(σ + 1)) (Ioo_subset_Icc_self hs) (Metric.ball_subset_closedBall hw)
    have h_eq : (-(σ : ℂ) - 1 : ℂ) = ((-(σ + 1 : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    have hs1 : ‖-(s : ℂ)‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.1.le]; exact hs.2.le
    calc ‖F' w s‖
        = ‖-(σ : ℂ)‖ * ‖-(s : ℂ)‖ * ‖(1 - (s : ℂ) * w) ^ ((-(σ + 1 : ℝ) : ℝ) : ℂ)‖ *
            ‖(ρ s : ℂ)‖ := by
          dsimp only [F']; rw [h_eq, norm_mul, norm_mul, norm_mul]
      _ ≤ |σ| * 1 * max (m ^ (-(σ + 1))) (M ^ (-(σ + 1))) * ‖ρ s‖ := by
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real]
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs1 (abs_nonneg σ)) hbd
            (norm_nonneg _) (mul_nonneg (abs_nonneg σ) zero_le_one)) le_rfl
            (norm_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg σ) zero_le_one)
              (by positivity))
      _ = C₁ * ‖ρ s‖ := by simp only [C₁, mul_one]
  have hm_int : Integrable (fun s : ℝ ↦ C₁ * ‖ρ s‖) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hρ.norm.const_mul C₁
  have hdiff_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ w ∈ Metric.ball w₀ r₀, HasDerivAt (fun z ↦ F z s) (F' w s) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs w hw
    have hslit : 1 - (s : ℂ) * w ∈ Complex.slitPlane :=
      one_sub_ofReal_mul_mem_slitPlane hs.1.le hs.2.le (hcball (Metric.ball_subset_closedBall hw))
    have hlin : HasDerivAt (fun z : ℂ ↦ 1 - (s : ℂ) * z) (-(s : ℂ)) w := by
      convert (hasDerivAt_const w (1 : ℂ)).fun_sub ((hasDerivAt_id' w).const_mul (s : ℂ)) using 1
      ring
    have hpow := (hlin.cpow_const (Complex.mem_slitPlane_iff.mp hslit)
      (c := -(σ : ℂ))).mul_const (ρ s : ℂ)
    convert hpow using 1; dsimp only [F']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hr₀)
    hF_meas hF_int hF'_meas hbound_ae hm_int hdiff_ae).2.differentiableAt.differentiableWithinAt

private theorem stieltjesC_neg_eq_generalizedSlit {q : ℕ} (σ : ℝ) {a b : Fin q → ℝ}
    (hb : ∀ j : Fin q, 0 < b j) {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ (Set.Ioo (0 : ℝ) 1) volume)
    (h_real : ∀ x : ℝ, |x| < 1 →
      ∫ s in Set.Ioo (0 : ℝ) 1, (1 + s * x) ^ (-σ) * ρ s =
        Hypergeometric.generalized (Fin.cons σ a) b (-x)) :
    ∀ w ∈ Hypergeometric.cutPlane,
      (∫ s in Set.Ioo (0 : ℝ) 1, (1 - (s : ℂ) * w) ^ (-(σ : ℂ)) * (ρ s : ℂ)) =
        Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun i ↦ (a i : ℂ)))
          (fun i ↦ (b i : ℂ)) w := by
  let aℂ : Fin (q + 1) → ℂ := Fin.cons (σ : ℂ) (fun i ↦ (a i : ℂ))
  let bℂ : Fin q → ℂ := fun i ↦ (b i : ℂ)
  let F : ℂ → ℂ := fun w ↦
    ∫ s in Set.Ioo (0 : ℝ) 1, (1 - (s : ℂ) * w) ^ (-(σ : ℂ)) * (ρ s : ℂ)
  have hF_ana : AnalyticOnNhd ℂ F Hypergeometric.cutPlane :=
    analyticOnNhd_stieltjesC_of_integrableOn hρ σ
  have hbℂ : ∀ j : Fin q, ∀ n : ℕ, bℂ j + (n : ℂ) ≠ 0 := fun j n h ↦ by
    have hre := congrArg Complex.re h
    simp only [bℂ, Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [hb j, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h_real_eq : ∀ t : ℝ, |t| < 1 → F (t : ℂ) = Hypergeometric.generalized aℂ bℂ (t : ℂ) := by
    intro t ht
    have ht_neg : |-t| < 1 := by rwa [abs_neg]
    have h1t : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 + s * (-t) := fun s hs ↦ by
      by_cases ht0 : 0 ≤ t <;> nlinarith [hs.1, hs.2, (abs_lt.mp ht).1, (abs_lt.mp ht).2]
    have hF_real : F (t : ℂ) =
        ((∫ s in Set.Ioo (0 : ℝ) 1, (1 + s * (-t)) ^ (-σ) * ρ s : ℝ) : ℂ) := by
      dsimp only [F]
      trans (∫ s in Set.Ioo (0 : ℝ) 1, (((1 + s * (-t)) ^ (-σ) * ρ s : ℝ) : ℂ))
      · refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have h_eq : (1 : ℂ) - (s : ℂ) * (t : ℂ) = ((1 + s * (-t) : ℝ) : ℂ) := by
          push_cast; ring
        rw [h_eq, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (h1t s hs).le,
          ← Complex.ofReal_mul]
      · exact integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    rw [hF_real, h_real (-t) ht_neg, neg_neg]
    have htC : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using ht
    have hsumℂ := Hypergeometric.summable_generalizedCoeff_of_norm_lt_one (le_refl (q + 1))
      aℂ hbℂ htC
    have hmap_coe : ∀ m : ℕ,
        ((Hypergeometric.generalizedCoeff (Fin.cons σ a) b t m : ℝ) : ℂ) =
          Hypergeometric.generalizedCoeff aℂ bℂ (t : ℂ) m := by
      intro m
      have hmap := Hypergeometric.map_generalizedCoeff Complex.ofRealHom (Fin.cons σ a) b t m
      have hcomp_a : (Complex.ofRealHom ∘ Fin.cons σ a) = aℂ := by
        ext i; refine Fin.cases rfl (fun j ↦ rfl) i
      have hcomp_b : (Complex.ofRealHom ∘ b) = bℂ := rfl
      rw [hcomp_a, hcomp_b] at hmap
      simpa [Complex.ofRealHom_eq_coe] using hmap
    have hsumℝ : Summable (fun m : ℕ ↦ Hypergeometric.generalizedCoeff (Fin.cons σ a) b t m) := by
      rw [← summable_norm_iff]
      refine hsumℂ.norm.congr fun m ↦ ?_
      rw [← Complex.norm_real, hmap_coe m]
    rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def,
      ← Complex.ofRealCLM_apply, Complex.ofRealCLM.map_tsum hsumℝ]
    refine tsum_congr fun m ↦ ?_
    rw [Complex.ofRealCLM_apply, hmap_coe m]
  have hF_ball : AnalyticOnNhd ℂ F (Metric.ball 0 1) :=
    hF_ana.mono Hypergeometric.ball_subset_cutPlane
  have hG_ball : AnalyticOnNhd ℂ (Hypergeometric.generalized aℂ bℂ) (Metric.ball 0 1) :=
    Hypergeometric.analyticOnNhd_generalized_ball aℂ hbℂ
  have hmap : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ mt Complex.ofReal_inj.mp ht)⟩
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), F (t : ℂ) = Hypergeometric.generalized aℂ bℂ (t : ℂ) :=
    Filter.Eventually.mono (Ioo_mem_nhds (by norm_num) zero_lt_one)
      fun t ht ↦ h_real_eq t (abs_lt.mpr ht)
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), F z = Hypergeometric.generalized aℂ bℂ z :=
    hmap.frequently (hev.filter_mono nhdsWithin_le_nhds).frequently
  have hEq_ball : Set.EqOn F (Hypergeometric.generalized aℂ bℂ) (Metric.ball 0 1) :=
    hF_ball.eqOn_of_preconnected_of_frequently_eq hG_ball (convex_ball (0 : ℂ) 1).isPreconnected
      (Metric.mem_ball_self zero_lt_one) hfreq
  exact Hypergeometric.eqOn_generalizedSlit_of_analyticOnNhd hbℂ hF_ana zero_lt_one le_rfl hEq_ball

end GeneralStieltjesContinuation

/-! ### 2. Karp–Sitnik Slit Continuation and Full $(-1, \infty)$ Theorems -/

section KarpSitnikContinuation

/-- Complex Karp–Sitnik generalized Stieltjes transform on $\mathbb{C} \setminus (-\infty, -1]$:
$\int_0^1 (1 + s z)^{-\sigma}\,\rho_q(\mathbf{a}; \mathbf{b}; s)\,\mathrm{d}s$. -/
@[nolint defsWithUnderscore]
noncomputable def karpSitnikStieltjesC (q : ℕ) (σ : ℝ) (a b : Fin (q + 1) → ℝ) (z : ℂ) : ℂ :=
  ∫ s in Set.Ioo (0 : ℝ) 1, (1 + (s : ℂ) * z) ^ (-(σ : ℂ)) * (karpSitnikDensity q a b s : ℂ)

/-- Unfolding identity for `karpSitnikStieltjesC`. -/
theorem karpSitnikStieltjesC_def (q : ℕ) (σ : ℝ) (a b : Fin (q + 1) → ℝ) (z : ℂ) :
    karpSitnikStieltjesC q σ a b z =
      ∫ s in Set.Ioo (0 : ℝ) 1,
        (1 + (s : ℂ) * z) ^ (-(σ : ℂ)) * (karpSitnikDensity q a b s : ℂ) := by
  unfold karpSitnikStieltjesC; rfl

/-- Application-level simp lemma for `karpSitnikStieltjesC`. -/
@[simp, grind =]
theorem karpSitnikStieltjesC_apply (q : ℕ) (σ : ℝ) (a b : Fin (q + 1) → ℝ) (z : ℂ) :
    karpSitnikStieltjesC q σ a b z =
      ∫ s in Set.Ioo (0 : ℝ) 1,
        (1 + (s : ℂ) * z) ^ (-(σ : ℂ)) * (karpSitnikDensity q a b s : ℂ) :=
  karpSitnikStieltjesC_def q σ a b z

/-- Agreement of `karpSitnikStieltjesC` with `karpSitnikStieltjes` on $(-1, \infty)$. -/
theorem karpSitnikStieltjesC_ofReal {q : ℕ} (σ : ℝ) {a b : Fin (q + 1) → ℝ}
    {x : ℝ} (hx : -1 < x) :
    karpSitnikStieltjesC q σ a b (x : ℂ) = (karpSitnikStieltjes q σ a b x : ℂ) := by
  rw [karpSitnikStieltjesC_apply, karpSitnikStieltjes_apply]
  trans (∫ s in Set.Ioo (0 : ℝ) 1, (((1 + s * x) ^ (-σ) * karpSitnikDensity q a b s : ℝ) : ℂ))
  · refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have h1sx : 0 < 1 + s * x := by by_cases hx0 : 0 ≤ x <;> nlinarith [hs.1, hs.2]
    have heq : (1 : ℂ) + (s : ℂ) * (x : ℂ) = ((1 + s * x : ℝ) : ℂ) := by push_cast; ring
    rw [heq, ← Complex.ofReal_neg, ← Complex.ofReal_cpow h1sx.le, ← Complex.ofReal_mul]
  · exact integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Holomorphicity of `karpSitnikStieltjesC` on $\mathbb{C} \setminus (-\infty, -1]$. -/
theorem analyticOnNhd_karpSitnikStieltjesC {q : ℕ} (σ : ℝ) {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) :
    AnalyticOnNhd ℂ (karpSitnikStieltjesC q σ a b) {z : ℂ | -z ∈ Hypergeometric.cutPlane} := by
  have hana := analyticOnNhd_stieltjesC_of_integrableOn (integrableOn_karpSitnikDensity_Ioo hab) σ
  have hopen : IsOpen {z : ℂ | -z ∈ Hypergeometric.cutPlane} :=
    Hypergeometric.isOpen_cutPlane.preimage continuous_neg
  have hcomp : AnalyticOnNhd ℂ
      ((fun w : ℂ ↦ ∫ s in Set.Ioo (0 : ℝ) 1,
        (1 - (s : ℂ) * w) ^ (-(σ : ℂ)) * (karpSitnikDensity q a b s : ℂ)) ∘ Neg.neg)
      {z : ℂ | -z ∈ Hypergeometric.cutPlane} :=
    hana.comp (fun _ _ ↦ analyticAt_id.neg) fun _ hz ↦ hz
  intro z hz
  refine (hcomp z hz).congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun w _ ↦ ?_)
  dsimp only [Function.comp_apply]; rw [karpSitnikStieltjesC_apply]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp only [mul_neg, sub_neg_eq_add]

/-- Identification of `karpSitnikStieltjesC q σ a b z` with `Hypergeometric.generalizedSlit` on
$\mathbb{C} \setminus (-\infty, -1]$. -/
theorem karpSitnikStieltjesC_eq_generalizedSlit {q : ℕ} (σ : ℝ) {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) {z : ℂ}
    (hz : -z ∈ Hypergeometric.cutPlane) :
    karpSitnikStieltjesC q σ a b z =
      Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun k ↦ (a k : ℂ)))
        (fun k ↦ (b k : ℂ)) (-z) := by
  have h_id := stieltjesC_neg_eq_generalizedSlit σ (fun k ↦ (hab k).1.trans (hab k).2)
    (integrableOn_karpSitnikDensity_Ioo hab)
    (fun x hx ↦ by
      rw [← karpSitnikStieltjes_apply]
      exact karpSitnikStieltjes_eq_generalized σ hab hx)
    (-z) hz
  rw [karpSitnikStieltjesC_apply]
  convert h_id using 2 with s
  simp only [mul_neg, sub_neg_eq_add]

/-- Exact analytic continuation identity on all of $(-1, \infty)$:
`karpSitnikStieltjes q σ a b x` coincides with `Hypergeometric.generalizedSlit` for all $x > -1$. -/
theorem karpSitnikStieltjes_eq_generalizedSlit {q : ℕ} (σ : ℝ) {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) {x : ℝ} (hx : -1 < x) :
    (karpSitnikStieltjes q σ a b x : ℂ) =
      Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun k ↦ (a k : ℂ)))
        (fun k ↦ (b k : ℂ)) (-(x : ℂ)) := by
  rw [← karpSitnikStieltjesC_ofReal σ hx]
  exact karpSitnikStieltjesC_eq_generalizedSlit σ hab (neg_ofReal_mem_cutPlane_iff.mpr hx)

/-- Uniqueness of analytic continuation on $(-1, \infty)$: any function holomorphic on
$\mathbb{C} \setminus (-\infty, -1]$ agreeing with ${}_{q+2}F_{q+1}(\sigma, \mathbf{a};
\mathbf{b}; -x)$ on $(-1, 1)$ agrees with `karpSitnikStieltjes q σ a b x` for every $x > -1$. -/
theorem eq_karpSitnikStieltjes_of_analyticOnNhd {q : ℕ} (σ : ℝ) {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | -z ∈ Hypergeometric.cutPlane})
    (h_agree : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      F (x : ℂ) = ((Hypergeometric.generalized (Fin.cons σ a) b (-x) : ℝ) : ℂ))
    {x : ℝ} (hx : -1 < x) :
    F (x : ℂ) = (karpSitnikStieltjes q σ a b x : ℂ) := by
  have h1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ F (-z)) Hypergeometric.cutPlane :=
    hF.comp (fun _ _ ↦ analyticAt_id.neg) (fun _ hz ↦ by simpa using hz)
  have hpre : IsPreconnected Hypergeometric.cutPlane := Hypergeometric.isPreconnected_cutPlane
  have h2 : Set.EqOn (fun z : ℂ ↦ F (-z)) (karpSitnikStieltjesC q σ a b ∘ Neg.neg)
      Hypergeometric.cutPlane := by
    have hks_ana : AnalyticOnNhd ℂ (karpSitnikStieltjesC q σ a b ∘ Neg.neg)
        Hypergeometric.cutPlane :=
      (analyticOnNhd_karpSitnikStieltjesC σ hab).comp (fun _ _ ↦ analyticAt_id.neg)
        (fun _ hz ↦ by simpa using hz)
    have hmap : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt,
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ mt Complex.ofReal_inj.mp ht)⟩
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        F (-(t : ℂ)) = karpSitnikStieltjesC q σ a b (-(t : ℂ)) := by
      refine Filter.Eventually.mono (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)
        fun t ht ↦ ?_
      have hnt : -t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl, h_agree (-t) hnt,
        karpSitnikStieltjesC_ofReal σ hnt.1,
        karpSitnikStieltjes_eq_generalized σ hab (abs_lt.mpr hnt)]
    have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ),
        F (-z) = (karpSitnikStieltjesC q σ a b ∘ Neg.neg) z :=
      hmap.frequently (hev.filter_mono nhdsWithin_le_nhds).frequently
    exact h1.eqOn_of_preconnected_of_frequently_eq hks_ana hpre
      Hypergeometric.zero_mem_cutPlane hfreq
  have hmem := h2 (neg_ofReal_mem_cutPlane_iff.mpr hx)
  simpa only [Function.comp_apply, neg_neg, karpSitnikStieltjesC_ofReal σ hx] using hmem

/-- Full $(-1, \infty)$ hypergeometric form of Karp–Sitnik Theorem 1 via
`Hypergeometric.generalizedSlit`: for all $0 < a_k < b_k$, $\delta > 0$, $\sigma \in \mathbb{R}$,
and $x > -1$,
$$-\mathrm{sgn}(\sigma)\,\partial_x
  \frac{\mathrm{Re}\,{}_{q+2}F_{q+1}^{\mathrm{slit}}
          (\sigma, \mathbf{a} + \delta; \mathbf{b} + \delta; -x)}
       {\mathrm{Re}\,{}_{q+2}F_{q+1}^{\mathrm{slit}}(\sigma, \mathbf{a}; \mathbf{b}; -x)}
  \ge 0.$$ -/
theorem generalizedSlit_karpSitnik_quotient_sign_rule {q : ℕ} (σ : ℝ)
    {a b : Fin (q + 1) → ℝ} (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k)
    {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : -1 < x) :
    0 ≤ -sgn σ * deriv (fun t : ℝ ↦
      (Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun k ↦ ((a k + δ : ℝ) : ℂ)))
        (fun k ↦ ((b k + δ : ℝ) : ℂ)) (-(t : ℂ))).re /
        (Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun k ↦ (a k : ℂ)))
          (fun k ↦ (b k : ℂ)) (-(t : ℂ))).re) x := by
  have hab_δ : ∀ k : Fin (q + 1), 0 < a k + δ ∧ a k + δ < b k + δ := fun k ↦
    ⟨by linarith [(hab k).1], by linarith [(hab k).2]⟩
  have hev : (fun t : ℝ ↦
      (Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun k ↦ ((a k + δ : ℝ) : ℂ)))
        (fun k ↦ ((b k + δ : ℝ) : ℂ)) (-(t : ℂ))).re /
        (Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun k ↦ (a k : ℂ)))
          (fun k ↦ (b k : ℂ)) (-(t : ℂ))).re) =ᶠ[𝓝 x]
      fun t ↦
        karpSitnikStieltjes q σ (fun k ↦ a k + δ) (fun k ↦ b k + δ) t /
          karpSitnikStieltjes q σ a b t := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    rw [← karpSitnikStieltjes_eq_generalizedSlit σ hab_δ ht,
      ← karpSitnikStieltjes_eq_generalizedSlit σ hab ht, Complex.ofReal_re, Complex.ofReal_re]
  have hrule := karpSitnikStieltjes_quotient_sign_rule σ hab hδ hx
  rwa [hev.deriv_eq]

/-- Log-convexity of the convergent hypergeometric series
$x \mapsto {}_{q+2}F_{q+1}(\sigma, \mathbf{a}; \mathbf{b}; -x)$ on $(-1, 1)$ for $\sigma > 0$
and $0 < a_k < b_k$ (Subsection 3.2). -/
theorem convexOn_log_generalized_karpSitnik {q : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {a b : Fin (q + 1) → ℝ} (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) :
    ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1)
      (fun t ↦ Real.log (Hypergeometric.generalized (Fin.cons σ a) b (-t))) := by
  refine (convexOn_log_karpSitnikStieltjes hσ hab).subset
    (fun t (ht : t ∈ Set.Ioo (-1 : ℝ) 1) ↦ ht.1) (convex_Ioo _ _)
    |>.congr fun t (ht : t ∈ Set.Ioo (-1 : ℝ) 1) ↦ ?_
  dsimp only
  rw [karpSitnikStieltjes_eq_generalized σ hab (abs_lt.mpr ht)]

/-- Log-convexity of the analytic continuation
$x \mapsto \mathrm{Re}\,{}_{q+2}F_{q+1}^{\mathrm{slit}}(\sigma, \mathbf{a}; \mathbf{b}; -x)$
across all of $(-1, \infty)$ for $\sigma > 0$ and $0 < a_k < b_k$ (Subsection 3.2). -/
theorem convexOn_log_generalizedSlit_karpSitnik {q : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {a b : Fin (q + 1) → ℝ} (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) :
    ConvexOn ℝ (Set.Ioi (-1 : ℝ)) (fun t : ℝ ↦
      Real.log (Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun k ↦ (a k : ℂ)))
        (fun k ↦ (b k : ℂ)) (-(t : ℂ))).re) := by
  refine (convexOn_log_karpSitnikStieltjes hσ hab).congr fun t ht ↦ ?_
  dsimp only
  rw [← karpSitnikStieltjes_eq_generalizedSlit σ hab ht, Complex.ofReal_re]

/-- **Two-sided Karp–Sitnik Stieltjes bounds (Proposition 3.3, full analytic continuation on
$(-1, \infty)$)**: for $0 < a_k < b_k$ ($k = 0, \dots, q$), $\mu_0 = \prod_{k=0}^q a_k / b_k$,
$\sigma > 0$, and nonzero $x > -1$,
$$(1 + x \mu_0)^{-\sigma} < \mathrm{Re}\,{}_{q+2}F_{q+1}^{\mathrm{slit}}(\sigma, \mathbf{a};
  \mathbf{b}; -x) < (1 - \mu_0) + \mu_0 (1 + x)^{-\sigma}.$$ -/
theorem karpSitnik_generalizedSlit_stieltjes_bounds {q : ℕ} {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k)
    {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : -1 < x) (hx0 : x ≠ 0) :
    let μ₀ : ℝ := ∏ k : Fin (q + 1), a k / b k
    let val : ℝ := (Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun k ↦ (a k : ℂ)))
      (fun k ↦ (b k : ℂ)) (-(x : ℂ))).re
    (1 + x * μ₀) ^ (-σ) < val ∧ val < (1 - μ₀) + μ₀ * (1 + x) ^ (-σ) := by
  have hbnds := karpSitnikStieltjes_bounds hab hσ hx hx0
  have hval : (Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun k ↦ (a k : ℂ)))
      (fun k ↦ (b k : ℂ)) (-(x : ℂ))).re = karpSitnikStieltjes q σ a b x := by
    rw [← karpSitnikStieltjes_eq_generalizedSlit σ hab hx, Complex.ofReal_re]
  simpa only [hval] using hbnds

end KarpSitnikContinuation

/-! ### 3. Meijer-$G$ Slit Continuation and Full $(-1, \infty)$ Theorems -/

section MeijerGContinuation

/-- Complex Meijer-$G$ generalized Stieltjes transform on $\mathbb{C} \setminus (-\infty, -1]$:
$$\frac{\prod_{i=1}^q \Gamma(b_i)}{\prod_{i=1}^q \Gamma(a_i)}
  \int_0^1 (1 + s z)^{-\sigma}\,\rho_{\mathbf{a},\mathbf{b}}(s)\,\frac{\mathrm{d}s}{s}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def meijerGStieltjesC (q : ℕ) (σ : ℝ) (a b : Fin q → ℝ) (z : ℂ) : ℂ :=
  (((∏ i : Fin q, Real.Gamma (b i)) / (∏ i : Fin q, Real.Gamma (a i)) : ℝ) : ℂ) *
    ∫ s in Set.Ioo (0 : ℝ) 1,
      (1 + (s : ℂ) * z) ^ (-(σ : ℂ)) * ((meijerGDensity q a b s / s : ℝ) : ℂ)

/-- Unfolding identity for `meijerGStieltjesC`. -/
theorem meijerGStieltjesC_def (q : ℕ) (σ : ℝ) (a b : Fin q → ℝ) (z : ℂ) :
    meijerGStieltjesC q σ a b z =
      (((∏ i : Fin q, Real.Gamma (b i)) / (∏ i : Fin q, Real.Gamma (a i)) : ℝ) : ℂ) *
        ∫ s in Set.Ioo (0 : ℝ) 1,
          (1 + (s : ℂ) * z) ^ (-(σ : ℂ)) * ((meijerGDensity q a b s / s : ℝ) : ℂ) := by
  unfold meijerGStieltjesC; rfl

/-- Application-level simp lemma for `meijerGStieltjesC`. -/
@[simp, grind =]
theorem meijerGStieltjesC_apply (q : ℕ) (σ : ℝ) (a b : Fin q → ℝ) (z : ℂ) :
    meijerGStieltjesC q σ a b z =
      (((∏ i : Fin q, Real.Gamma (b i)) / (∏ i : Fin q, Real.Gamma (a i)) : ℝ) : ℂ) *
        ∫ s in Set.Ioo (0 : ℝ) 1,
          (1 + (s : ℂ) * z) ^ (-(σ : ℂ)) * ((meijerGDensity q a b s / s : ℝ) : ℂ) :=
  meijerGStieltjesC_def q σ a b z

/-- Agreement of `meijerGStieltjesC` with `meijerGStieltjes` on $(-1, \infty)$. -/
theorem meijerGStieltjesC_ofReal {q : ℕ} (σ : ℝ) {a b : Fin q → ℝ}
    {x : ℝ} (hx : -1 < x) :
    meijerGStieltjesC q σ a b (x : ℂ) = (meijerGStieltjes q σ a b x : ℂ) := by
  rw [meijerGStieltjesC_apply, meijerGStieltjes_apply, Complex.ofReal_mul]
  congr 1
  trans (∫ s in Set.Ioo (0 : ℝ) 1,
      (((1 + x * s) ^ (-σ) * (meijerGDensity q a b s / s) : ℝ) : ℂ))
  · refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have h1xs : 0 < 1 + x * s := by by_cases hx0 : 0 ≤ x <;> nlinarith [hs.1, hs.2]
    have heq : (1 : ℂ) + (s : ℂ) * (x : ℂ) = ((1 + x * s : ℝ) : ℂ) := by push_cast; ring
    rw [heq, ← Complex.ofReal_neg, ← Complex.ofReal_cpow h1xs.le, ← Complex.ofReal_mul]
  · exact integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Holomorphicity of `meijerGStieltjesC` on $\mathbb{C} \setminus (-\infty, -1]$ under
$a_i, b_i > 0$ and $0 < \sum_{i=1}^q (b_i - a_i)$. -/
theorem analyticOnNhd_meijerGStieltjesC {q : ℕ} (σ : ℝ) {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i)) :
    AnalyticOnNhd ℂ (meijerGStieltjesC q σ a b) {z : ℂ | -z ∈ Hypergeometric.cutPlane} := by
  let c : ℂ := (((∏ i : Fin q, Real.Gamma (b i)) / (∏ i : Fin q, Real.Gamma (a i)) : ℝ) : ℂ)
  have hana := analyticOnNhd_stieltjesC_of_integrableOn
    (integrableOn_meijerGDensity_div_Ioo ha hb hsum) σ
  have hopen : IsOpen {z : ℂ | -z ∈ Hypergeometric.cutPlane} :=
    Hypergeometric.isOpen_cutPlane.preimage continuous_neg
  have hcomp : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ c * (fun w : ℂ ↦ ∫ s in Set.Ioo (0 : ℝ) 1,
        (1 - (s : ℂ) * w) ^ (-(σ : ℂ)) * ((meijerGDensity q a b s / s : ℝ) : ℂ)) (-z))
      {z : ℂ | -z ∈ Hypergeometric.cutPlane} :=
    analyticOnNhd_const.mul (hana.comp (fun _ _ ↦ analyticAt_id.neg) fun _ hz ↦ hz)
  intro z hz
  refine (hcomp z hz).congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun w _ ↦ ?_)
  rw [meijerGStieltjesC_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp only [mul_neg, sub_neg_eq_add]

/-- Identification of `meijerGStieltjesC q σ a b z` with `Hypergeometric.generalizedSlit` on
$\mathbb{C} \setminus (-\infty, -1]$ under $a_i, b_i > 0$, $0 < \sum_{i=1}^q (b_i - a_i)$, and
$\rho_{\mathbf{a}, \mathbf{b}} \ge 0$ on $(0, 1)$. -/
theorem meijerGStieltjesC_eq_generalizedSlit {q : ℕ} (σ : ℝ) {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s)
    {z : ℂ} (hz : -z ∈ Hypergeometric.cutPlane) :
    meijerGStieltjesC q σ a b z =
      Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun i ↦ (a i : ℂ)))
        (fun i ↦ (b i : ℂ)) (-z) := by
  let c : ℝ := (∏ i : Fin q, Real.Gamma (b i)) / (∏ i : Fin q, Real.Gamma (a i))
  let ρ : ℝ → ℝ := fun s ↦ c * (meijerGDensity q a b s / s)
  have hρ_int : IntegrableOn ρ (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_meijerGDensity_div_Ioo ha hb hsum).const_mul c
  have h_real : ∀ x : ℝ, |x| < 1 →
      ∫ s in Set.Ioo (0 : ℝ) 1, (1 + s * x) ^ (-σ) * ρ s =
        Hypergeometric.generalized (Fin.cons σ a) b (-x) := by
    intro x hx
    rw [← meijerGStieltjes_eq_generalized σ ha hb hsum hnn hx, meijerGStieltjes_apply,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp only [ρ, c]; rw [mul_comm s x]; ring
  have h_id := stieltjesC_neg_eq_generalizedSlit σ hb hρ_int h_real (-z) hz
  rw [← h_id, meijerGStieltjesC_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp only [ρ, c, Complex.ofReal_mul, mul_neg, sub_neg_eq_add]
  ring

/-- Exact analytic continuation identity on all of $(-1, \infty)$:
`meijerGStieltjes q σ a b x` coincides with `Hypergeometric.generalizedSlit` for all $x > -1$
under $a_i, b_i > 0$, $0 < \sum_{i=1}^q (b_i - a_i)$, and $\rho_{\mathbf{a}, \mathbf{b}} \ge 0$ on
$(0, 1)$. -/
theorem meijerGStieltjes_eq_generalizedSlit {q : ℕ} (σ : ℝ) {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s)
    {x : ℝ} (hx : -1 < x) :
    (meijerGStieltjes q σ a b x : ℂ) =
      Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun i ↦ (a i : ℂ)))
        (fun i ↦ (b i : ℂ)) (-(x : ℂ)) := by
  rw [← meijerGStieltjesC_ofReal σ hx]
  exact meijerGStieltjesC_eq_generalizedSlit σ ha hb hsum hnn (neg_ofReal_mem_cutPlane_iff.mpr hx)

/-- Uniqueness of analytic continuation on $(-1, \infty)$ for the Meijer-$G$ Stieltjes
representation under $0 < \sum_{i=1}^q (b_i - a_i)$ and $\rho_{\mathbf{a}, \mathbf{b}} \ge 0$. -/
theorem eq_meijerGStieltjes_of_analyticOnNhd {q : ℕ} (σ : ℝ) {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F {z : ℂ | -z ∈ Hypergeometric.cutPlane})
    (h_agree : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      F (x : ℂ) = ((Hypergeometric.generalized (Fin.cons σ a) b (-x) : ℝ) : ℂ))
    {x : ℝ} (hx : -1 < x) :
    F (x : ℂ) = (meijerGStieltjes q σ a b x : ℂ) := by
  have h1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ F (-z)) Hypergeometric.cutPlane :=
    hF.comp (fun _ _ ↦ analyticAt_id.neg) (fun _ hz ↦ by simpa using hz)
  have h2 : Set.EqOn (fun z : ℂ ↦ F (-z)) (meijerGStieltjesC q σ a b ∘ Neg.neg)
      Hypergeometric.cutPlane := by
    have hmg_ana : AnalyticOnNhd ℂ (meijerGStieltjesC q σ a b ∘ Neg.neg) Hypergeometric.cutPlane :=
      (analyticOnNhd_meijerGStieltjesC σ ha hb hsum).comp (fun _ _ ↦ analyticAt_id.neg)
        (fun _ hz ↦ by simpa using hz)
    have hmap : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt,
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ mt Complex.ofReal_inj.mp ht)⟩
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        F (-(t : ℂ)) = meijerGStieltjesC q σ a b (-(t : ℂ)) := by
      refine Filter.Eventually.mono (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)
        fun t ht ↦ ?_
      have hnt : -t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl, h_agree (-t) hnt,
        meijerGStieltjesC_ofReal σ hnt.1,
        meijerGStieltjes_eq_generalized σ ha hb hsum hnn (abs_lt.mpr hnt)]
    have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ),
        F (-z) = (meijerGStieltjesC q σ a b ∘ Neg.neg) z :=
      hmap.frequently (hev.filter_mono nhdsWithin_le_nhds).frequently
    exact h1.eqOn_of_preconnected_of_frequently_eq hmg_ana Hypergeometric.isPreconnected_cutPlane
      Hypergeometric.zero_mem_cutPlane hfreq
  have hmem := h2 (neg_ofReal_mem_cutPlane_iff.mpr hx)
  simpa only [Function.comp_apply, neg_neg, meijerGStieltjesC_ofReal σ hx] using hmem

/-- **Repaired Corollary 3.1 (full $(-1, \infty)$ analytic continuation via
`Hypergeometric.generalizedSlit`)**: under $a_i, b_i > 0$, $0 < \sum_{i=1}^q (b_i - a_i)$, and
$\rho_{\mathbf{a},\mathbf{b}}(s) \ge 0$ on $(0, 1)$, for every real $\sigma \in \mathbb{R}$,
$\delta > 0$, and $x > -1$,
$$-\mathrm{sgn}(\sigma)\,\partial_x
  \frac{\mathrm{Re}\,{}_{q+1}F_q^{\mathrm{slit}}
          (\sigma, \mathbf{a} + \delta; \mathbf{b} + \delta; -x)}
       {\mathrm{Re}\,{}_{q+1}F_q^{\mathrm{slit}}(\sigma, \mathbf{a}; \mathbf{b}; -x)} \ge 0.$$ -/
theorem meijerG_generalizedSlit_quotient_sign_rule {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s)
    (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : -1 < x) :
    0 ≤ -sgn σ * deriv (fun t : ℝ ↦
      (Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun i ↦ ((a i + δ : ℝ) : ℂ)))
        (fun i ↦ ((b i + δ : ℝ) : ℂ)) (-(t : ℂ))).re /
        (Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun i ↦ (a i : ℂ)))
          (fun i ↦ (b i : ℂ)) (-(t : ℂ))).re) x := by
  have haδ : ∀ i : Fin q, 0 < a i + δ := fun i ↦ by linarith [ha i]
  have hbδ : ∀ i : Fin q, 0 < b i + δ := fun i ↦ by linarith [hb i]
  have hsumδ : 0 < ∑ i : Fin q, ((b i + δ) - (a i + δ)) := by simpa using hsum
  have hnnδ : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ meijerGDensity q (fun i ↦ a i + δ) (fun i ↦ b i + δ) s := fun s hs ↦ by
    rw [meijerGDensity_shift ha hb hsum hδ.le hs]
    exact mul_nonneg (Real.rpow_nonneg hs.1.le δ) (hnn s hs)
  have hev : (fun t : ℝ ↦
      (Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun i ↦ ((a i + δ : ℝ) : ℂ)))
        (fun i ↦ ((b i + δ : ℝ) : ℂ)) (-(t : ℂ))).re /
        (Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun i ↦ (a i : ℂ)))
          (fun i ↦ (b i : ℂ)) (-(t : ℂ))).re) =ᶠ[𝓝 x]
      fun t : ℝ ↦
        meijerGStieltjes q σ (fun i ↦ a i + δ) (fun i ↦ b i + δ) t /
          meijerGStieltjes q σ a b t := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    rw [← meijerGStieltjes_eq_generalizedSlit σ haδ hbδ hsumδ hnnδ ht,
      ← meijerGStieltjes_eq_generalizedSlit σ ha hb hsum hnn ht,
      Complex.ofReal_re, Complex.ofReal_re]
  have hrule := meijerG_quotient_sign_rule ha hb hsum hnn hδ hx σ
  rwa [hev.deriv_eq]

/-- **Two-sided Meijer-$G$ Stieltjes bounds (repaired Proposition 3.3, full analytic continuation
on $(-1, \infty)$ via `Hypergeometric.generalizedSlit`)**: for $a_i, b_i > 0$ with
$0 < \sum_{i=1}^q (b_i - a_i)$, $\rho_{\mathbf{a},\mathbf{b}}(s) \ge 0$ on $(0, 1)$,
$\mu_0 = \prod_{i=1}^q a_i / b_i$, $\sigma > 0$, and nonzero $x > -1$,
$$(1 + x \mu_0)^{-\sigma} < \mathrm{Re}\,{}_{q+1}F_q^{\mathrm{slit}}(\sigma, \mathbf{a};
  \mathbf{b}; -x) < (1 - \mu_0) + \mu_0 (1 + x)^{-\sigma}.$$ -/
theorem meijerG_generalizedSlit_stieltjes_bounds {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s)
    {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : -1 < x) (hx0 : x ≠ 0) :
    let μ₀ : ℝ := ∏ i : Fin q, a i / b i
    let val : ℝ := (Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun i ↦ (a i : ℂ)))
      (fun i ↦ (b i : ℂ)) (-(x : ℂ))).re
    (1 + x * μ₀) ^ (-σ) < val ∧ val < (1 - μ₀) + μ₀ * (1 + x) ^ (-σ) := by
  have hbnds := meijerGStieltjes_bounds ha hb hsum hnn hσ hx hx0
  have hval : (Hypergeometric.generalizedSlit (Fin.cons (σ : ℂ) (fun i ↦ (a i : ℂ)))
      (fun i ↦ (b i : ℂ)) (-(x : ℂ))).re = meijerGStieltjes q σ a b x := by
    rw [← meijerGStieltjes_eq_generalizedSlit σ ha hb hsum hnn hx, Complex.ofReal_re]
  simpa only [hval] using hbnds

end MeijerGContinuation

end Papers.arxiv_2607_02511
