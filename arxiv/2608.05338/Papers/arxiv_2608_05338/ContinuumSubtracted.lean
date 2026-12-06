module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab E. Akramov, Jambul R. Yusupov,
   Matthias Ehrhardt, Davron U. Matrasulov, "Transparent boundary conditions for the spatially
   discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices",
   arXiv:2608.05338 (v1), https://arxiv.org/abs/2608.05338v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05338.Defs

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2608_05338.ContinuumTail

/-!
# Subtracted Convolution Continuum Limit

Formalizes the subtracted convolution asymptotic limit in Section 2.3 (`paper.tex:412-429`) of
`arXiv:2608.05338v1` (*"Transparent boundary conditions for the spatially discrete Schrödinger
equation: Reflectionless quantum transport in 1D lattices"*):

1. **Analytic regularity and improper-integral limits** (`tendsto_setIntegral_Ioo_left`,
   `contDiffOn_lipschitz_bound`, `integrableOn_sub_div_rpow_three_halves`): dominated convergence
   for left-truncated integrals on `(0, t)` and the $O(v)$ Lipschitz bound ensuring integrability of
   $(\psi(t - v) - \psi(t)) / v^{3/2}$ for $\psi \in C^1([0, t + 1])$.
2. **Subtracted convolution continuum limit** (`tendsto_subtracted_tbcConv_nhdsGT_zero`): splitting
   $(0, t)$ at $v = h^2$, applying the first-order Hankel expansion
   (`exists_abs_besselJ_one_sub_hankel_le`), and eliminating the oscillatory remainder via
   integration by parts shows that
   $(\mathrm{i}/h) \int_0^t K_h(v)(\psi(t - v) - \psi(t))\,\mathrm{d}v \to
   \frac{1}{2}\sqrt{\frac{2}{\pi}}\,\mathrm{e}^{-\mathrm{i}\pi/4}
   \int_0^t \frac{\psi(t - v) - \psi(t)}{v^{3/2}}\,\mathrm{d}v$ as $h \to 0^+$.

## Main declarations

- `Papers.arxiv_2608_05338.tendsto_setIntegral_Ioo_left`
- `Papers.arxiv_2608_05338.contDiffOn_lipschitz_bound`
- `Papers.arxiv_2608_05338.integrableOn_sub_div_rpow_three_halves`
- `Papers.arxiv_2608_05338.tendsto_subtracted_tbcConv_nhdsGT_zero`

## Source correspondence

- Subtracted convolution asymptotics (`paper.tex:412-429`): `tendsto_subtracted_tbcConv_nhdsGT_zero`
- Supporting regularity and integrability (`paper.tex:418-429`): `contDiffOn_lipschitz_bound`,
  `integrableOn_sub_div_rpow_three_halves`, `tendsto_setIntegral_Ioo_left`
-/

public section

namespace Papers.arxiv_2608_05338

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Private algebraic and improper-integral helpers -/

private lemma cexp_neg_I_three_pi_div_four :
    Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) =
      -Complex.I * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) := by
  have hexp_half : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
        ring,
      Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
      Complex.inv_I]
  rw [show -Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ) =
      (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) + (-Complex.I * (Real.pi / 4 : ℂ)) by
        push_cast; ring,
    Complex.exp_add, hexp_half]

private lemma I_mul_cexp_neg_I_three_pi_div_four :
    Complex.I * Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) := by
  rw [cexp_neg_I_three_pi_div_four]
  linear_combination -Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * Complex.I_sq

private lemma cexp_neg_I_mul_cos_sub_three_pi_div_four (a : ℝ) :
    Complex.exp (-Complex.I * (a : ℂ)) * (Real.cos (a - 3 * Real.pi / 4) : ℂ) =
      (Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (-2 * Complex.I * (a : ℂ))) / 2 := by
  have hcos : (Real.cos (a - 3 * Real.pi / 4) : ℂ) =
      (Complex.exp (Complex.I * ((a - 3 * Real.pi / 4 : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((a - 3 * Real.pi / 4 : ℝ) : ℂ))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos,
      show ((a - 3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I =
        Complex.I * ((a - 3 * Real.pi / 4 : ℝ) : ℂ) by ring,
      show -((a - 3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I =
        -Complex.I * ((a - 3 * Real.pi / 4 : ℝ) : ℂ) by ring]
  rw [hcos, mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    show -Complex.I * (a : ℂ) + Complex.I * ((a - 3 * Real.pi / 4 : ℝ) : ℂ) =
      -Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
    show -Complex.I * (a : ℂ) + -Complex.I * ((a - 3 * Real.pi / 4 : ℝ) : ℂ) =
      Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ) + -2 * Complex.I * (a : ℂ) by push_cast; ring]

private lemma norm_cexp_neg_I (x : ℝ) : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (-Complex.I * (x : ℂ)).re = 0 by simp, Real.exp_zero]

private lemma norm_cexp_neg_two_I (x : ℝ) : ‖Complex.exp (-2 * Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (-2 * Complex.I * (x : ℂ)).re = 0 by simp, Real.exp_zero]

private lemma integral_Ioi_rpow_neg_three_halves {R : ℝ} (hR : 0 < R) :
    ∫ u in Ioi R, u ^ (-(3 / 2 : ℝ)) = 2 * R ^ (-(1 / 2 : ℝ)) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hR, show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
  ring

private lemma div_rpow_three_halves {v : ℝ} (hv : 0 < v) :
    v / v ^ (3 / 2 : ℝ) = v ^ (-(1 / 2 : ℝ)) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg hv.le]
  conv_lhs => arg 1; rw [← Real.rpow_one v]
  rw [← Real.rpow_add hv]; congr 1; norm_num

private lemma setIntegral_Ioo_split {f : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b < c)
    (hf : IntegrableOn f (Ioo a c)) :
    ∫ v in Ioo a c, f v = (∫ v in Ioc a b, f v) + ∫ v in Ioo b c, f v := by
  have hdisj : Disjoint (Ioc a b) (Ioo b c) := by
    rw [Set.disjoint_left]; intro v hv1 hv2; linarith [hv1.2, hv2.1]
  have hu := setIntegral_union hdisj measurableSet_Ioo
    (hf.mono_set fun v hv ↦ ⟨hv.1, hv.2.trans_lt hbc⟩)
    (hf.mono_set (Ioo_subset_Ioo_left hab))
  rwa [Set.Ioc_union_Ioo_eq_Ioo hab hbc] at hu

/-! ### Left-truncated integral continuity and C^1 Lipschitz integrability -/

/-- Convergence of the left-truncated integral `∫ v in Ioo a t, f v` to `∫ v in Ioo 0 t, f v`
as `a → 0⁺` for any function integrable on `(0, t)`. -/
theorem tendsto_setIntegral_Ioo_left {f : ℝ → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : IntegrableOn f (Ioo 0 t)) :
    Tendsto (fun a : ℝ ↦ ∫ v in Ioo a t, f v) (𝓝[>] 0) (𝓝 (∫ v in Ioo (0 : ℝ) t, f v)) := by
  have hpt : ∀ᵐ v ∂(volume.restrict (Ioo 0 t)),
      Tendsto (fun a : ℝ ↦ (Ioo a t).indicator f v) (𝓝[>] 0) (𝓝 (f v)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hv.1] with a ha
    rw [indicator_of_mem (s := Ioo a t) ⟨ha.2, hv.2⟩]
  have hdom := tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖f v‖)
    (Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioo)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
    hf.norm hpt
  refine hdom.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with a ha
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_left ha.1.le)]

/-- Mean-value Lipschitz bound on `[0, t]` for `ψ ∈ C^1([0, t + 1])`. -/
theorem contDiffOn_lipschitz_bound {ψ : ℝ → ℂ} {t : ℝ} (ht : 0 < t)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 (t + 1))) :
    ∃ M ≥ 0, ∀ v ∈ Icc 0 t, ‖ψ (t - v) - ψ t‖ ≤ M * v := by
  have hcont : ContinuousOn (derivWithin ψ (Icc 0 (t + 1))) (Icc 0 (t + 1)) :=
    hψ.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith)) le_rfl
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun v hv ↦ ?_⟩
  have hsub := Convex.norm_image_sub_le_of_norm_derivWithin_le
    (hψ.differentiableOn one_ne_zero)
    (fun x hx ↦ (hM₀ x hx).trans (le_max_left M₀ 0))
    (convex_Icc 0 (t + 1))
    (⟨ht.le, by linarith⟩ : t ∈ Icc 0 (t + 1))
    (⟨by linarith [hv.2], by linarith [hv.1]⟩ : t - v ∈ Icc 0 (t + 1))
  simpa [Real.norm_eq_abs, abs_of_nonneg hv.1] using hsub

/-- Integrability of `v ↦ (ψ (t - v) - ψ t) / v ^ (3 / 2)` on `(0, t)` for
`ψ ∈ C^1([0, t + 1])`. -/
theorem integrableOn_sub_div_rpow_three_halves {ψ : ℝ → ℂ} {t : ℝ} (ht : 0 < t)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 (t + 1))) :
    IntegrableOn (fun v : ℝ ↦ (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)) (Ioo 0 t) := by
  obtain ⟨M, _, hM⟩ := contDiffOn_lipschitz_bound ht hψ
  have hpow : IntegrableOn (fun v : ℝ ↦ M * v ^ (-(1 / 2 : ℝ))) (Ioo 0 t) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))
      ).const_mul M
  have hcont : ContinuousOn (fun v : ℝ ↦ (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ))
      (Ioo 0 t) := by
    have hmaps : MapsTo (fun v : ℝ ↦ t - v) (Ioo 0 t) (Icc 0 (t + 1)) := fun v hv ↦
      ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hnum : ContinuousOn (fun v : ℝ ↦ ψ (t - v) - ψ t) (Ioo 0 t) :=
      (hψ.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hmaps).sub
        continuousOn_const
    have hden : ContinuousOn (fun v : ℝ ↦ ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)) (Ioo 0 t) :=
      Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun v (hv : v ∈ Ioo 0 t) ↦ Or.inl hv.1.ne')
    exact hnum.div hden fun v hv ↦
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hv.1 _).ne'
  refine hpow.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hv.1 _)]
  exact (div_le_div_of_nonneg_right (hM v (Ioo_subset_Icc_self hv))
    (Real.rpow_nonneg hv.1.le _)).trans_eq (by rw [mul_div_assoc, div_rpow_three_halves hv.1])

/-! ### Oscillatory integral bounds and integration by parts -/

private lemma exists_bound_oscillatory_Ioc {ψ : ℝ → ℂ} {t δ : ℝ} (hδ0 : 0 < δ) (hδt : δ < t)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 (t + 1))) :
    ∃ K ≥ 0, ∀ h : ℝ, 0 < h →
      ‖∫ v in Ioo δ t,
          Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) *
            ((ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ))‖ ≤
        K * h ^ 2 := by
  let ψ' : ℝ → ℂ := derivWithin ψ (Icc 0 (t + 1))
  let g : ℝ → ℂ := fun v ↦ (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)
  let g' : ℝ → ℂ := fun v ↦
    (-ψ' (t - v) * ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ) -
        (ψ (t - v) - ψ t) * (((3 / 2 : ℝ) * v ^ (1 / 2 : ℝ) : ℝ) : ℂ)) /
      ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ) ^ 2
  have hψ'_cont : ContinuousOn ψ' (Icc 0 (t + 1)) :=
    hψ.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith)) le_rfl
  have hmaps : MapsTo (fun v : ℝ ↦ t - v) (Icc δ t) (Icc 0 (t + 1)) := fun v hv ↦
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hrpow32 : ContinuousOn (fun v : ℝ ↦ ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)) (Icc δ t) :=
    Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.rpow_const continuousOn_id fun v (hv : v ∈ Icc δ t) ↦
        Or.inl (hδ0.trans_le hv.1).ne')
  have hrpow12 : ContinuousOn (fun v : ℝ ↦ (((3 / 2 : ℝ) * v ^ (1 / 2 : ℝ) : ℝ) : ℂ))
      (Icc δ t) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun v (hv : v ∈ Icc δ t) ↦
        Or.inl (hδ0.trans_le hv.1).ne'))
  have hg_cont : ContinuousOn g (Icc δ t) :=
    ((hψ.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hmaps).sub
      continuousOn_const).div hrpow32 fun v hv ↦
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hδ0.trans_le hv.1) _).ne'
  have hg'_cont : ContinuousOn g' (Icc δ t) := by
    have hnum1 : ContinuousOn (fun v : ℝ ↦ -ψ' (t - v) * ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ))
        (Icc δ t) :=
      (hψ'_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps).neg.mul hrpow32
    have hnum2 : ContinuousOn (fun v : ℝ ↦
        (ψ (t - v) - ψ t) * (((3 / 2 : ℝ) * v ^ (1 / 2 : ℝ) : ℝ) : ℂ)) (Icc δ t) :=
      ((hψ.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hmaps).sub
        continuousOn_const).mul hrpow12
    exact (hnum1.sub hnum2).div (hrpow32.pow 2) fun v hv ↦
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (hδ0.trans_le hv.1) _).ne')
  have hg'_int : IntervalIntegrable g' volume δ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδt.le).mpr hg'_cont.integrableOn_Icc
  let K : ℝ := (‖g t‖ + ‖g δ‖ + ∫ v in δ..t, ‖g' v‖) / 2
  have hK : 0 ≤ K :=
    div_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (intervalIntegral.integral_nonneg hδt.le fun _ _ ↦ norm_nonneg _)) zero_le_two
  refine ⟨K, hK, fun h hh ↦ ?_⟩
  let F : ℝ → ℂ := fun v ↦
    ((h ^ 2 : ℝ) : ℂ) / (-2 * Complex.I) * Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ))
  let F' : ℝ → ℂ := fun v ↦ Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ))
  have hg_deriv : ∀ v ∈ Ioo (min δ t) (max δ t), HasDerivAt g (g' v) v := by
    intro v hv
    rw [min_eq_left hδt.le, max_eq_right hδt.le] at hv
    have hv0 : 0 < v := hδ0.trans hv.1
    have hnhds : Icc 0 (t + 1) ∈ 𝓝 (t - v) := Icc_mem_nhds (by linarith [hv.2]) (by linarith [hv.1])
    have hdiff : DifferentiableAt ℝ ψ (t - v) :=
      (hψ.differentiableOn one_ne_zero (t - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
        ).differentiableAt hnhds
    have hψ_at : HasDerivAt ψ (ψ' (t - v)) (t - v) := by
      dsimp only [ψ']; rw [derivWithin_of_mem_nhds hnhds]; exact hdiff.hasDerivAt
    have hsub : HasDerivAt (fun x : ℝ ↦ ψ (t - x) - ψ t) (-ψ' (t - v)) v := by
      have hlin : HasDerivAt (fun x : ℝ ↦ t - x) (-1 : ℝ) v := by
        simpa using (hasDerivAt_id' v).const_sub t
      simpa using ((hψ_at.scomp v hlin).sub_const (ψ t)).congr_deriv (by simp)
    have hden : HasDerivAt (fun x : ℝ ↦ ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ))
        (((3 / 2 : ℝ) * v ^ (1 / 2 : ℝ) : ℝ) : ℂ) v := by
      have hr := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hv0.ne')).ofReal_comp
      refine hr.congr_deriv ?_
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    exact hsub.div hden (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hv0 _).ne')
  have hF_deriv : ∀ v ∈ Ioo (min δ t) (max δ t), HasDerivAt F (F' v) v := by
    intro v _
    have hlin : HasDerivAt (fun x : ℝ ↦ -2 * Complex.I * ((x / h ^ 2 : ℝ) : ℂ))
        (-2 * Complex.I / ((h ^ 2 : ℝ) : ℂ)) v := by
      have hdiv : HasDerivAt (fun x : ℝ ↦ x / h ^ 2) (1 / h ^ 2) v :=
        (hasDerivAt_id' v).div_const (h ^ 2)
      refine (hdiv.ofReal_comp.const_mul (-2 * Complex.I)).congr_deriv ?_
      push_cast; ring
    refine (hlin.cexp.const_mul (((h ^ 2 : ℝ) : ℂ) / (-2 * Complex.I))).congr_deriv ?_
    have hc1 : (-2 * Complex.I : ℂ) ≠ 0 := by norm_num
    have hc2 : ((h ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hh).ne'
    dsimp only [F']; field_simp [hc1, hc2]
  have hF'_int : IntervalIntegrable F' volume δ t :=
    (by fun_prop : Continuous fun v : ℝ ↦
      Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ))).intervalIntegrable δ t
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by simpa [uIcc_of_le hδt.le] using hg_cont) (by dsimp only [F]; fun_prop)
    hg_deriv hF_deriv hg'_int hF'_int
  have hF_norm : ∀ v : ℝ, ‖F v‖ = h ^ 2 / 2 := fun v ↦ by
    have hden : ‖(-2 * Complex.I : ℂ)‖ = 2 := by
      rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
    dsimp only [F]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hh),
      hden, norm_cexp_neg_two_I, mul_one]
  have hint_eq : ∫ v in Ioo δ t, Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) * g v =
      ∫ v in δ..t, g v * F' v := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδt.le]
    exact intervalIntegral.integral_congr fun v _ ↦ by dsimp [F']; ring
  have hrem_norm : ‖∫ v in δ..t, g' v * F v‖ ≤ (∫ v in δ..t, ‖g' v‖) * (h ^ 2 / 2) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (μ := volume) hδt.le
      (f := fun v ↦ g' v * F v)).trans_eq ?_
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun v _ ↦ by rw [norm_mul, hF_norm]
  rw [hint_eq, hibp]
  calc ‖g t * F t - g δ * F δ - ∫ v in δ..t, g' v * F v‖
      ≤ ‖g t * F t - g δ * F δ‖ + ‖∫ v in δ..t, g' v * F v‖ := norm_sub_le _ _
    _ ≤ (‖g t * F t‖ + ‖g δ * F δ‖) + ‖∫ v in δ..t, g' v * F v‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (‖g t‖ * (h ^ 2 / 2) + ‖g δ‖ * (h ^ 2 / 2)) + (∫ v in δ..t, ‖g' v‖) * (h ^ 2 / 2) := by
        rw [norm_mul (g t), norm_mul (g δ), hF_norm, hF_norm]
        exact add_le_add le_rfl hrem_norm
    _ = K * h ^ 2 := by dsimp only [K]; ring

private lemma norm_integral_Ioc_tbcKernel_sub_le {ψ : ℝ → ℂ} {h t M : ℝ}
    (hh : 0 < h) (hh2t : h ^ 2 < t)
    (hM : ∀ v ∈ Icc 0 t, ‖ψ (t - v) - ψ t‖ ≤ M * v) :
    ‖(Complex.I / (h : ℂ)) *
        ∫ v in Ioc (0 : ℝ) (h ^ 2), tbcKernel h v * (ψ (t - v) - ψ t)‖ ≤
      M * h := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  have hle : ‖∫ v in Ioc (0 : ℝ) (h ^ 2), tbcKernel h v * (ψ (t - v) - ψ t)‖ ≤ M * h ^ 2 := by
    have hpt : ∀ v ∈ Ioc (0 : ℝ) (h ^ 2), ‖tbcKernel h v * (ψ (t - v) - ψ t)‖ ≤ M := by
      intro v hv
      have hv0 : 0 < v := hv.1
      rw [norm_mul, tbcKernel_of_ne_zero h hv0.ne', norm_mul,
        show -Complex.I * (v : ℂ) / (h : ℂ) ^ 2 = -Complex.I * ((v / h ^ 2 : ℝ) : ℂ) by
          push_cast; ring,
        norm_cexp_neg_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hv0]
      have hJ : |Real.besselJ 1 (v / h ^ 2)| ≤ 1 := by
        simpa using Real.abs_besselJ_int_le_one 1 (v / h ^ 2)
      calc (|Real.besselJ 1 (v / h ^ 2)| / v) * ‖ψ (t - v) - ψ t‖
          ≤ (1 / v) * (M * v) := mul_le_mul (div_le_div_of_nonneg_right hJ hv0.le)
              (hM v ⟨hv0.le, hv.2.trans hh2t.le⟩) (norm_nonneg _) (by positivity)
        _ = M := by field_simp [hv0.ne']
    have hdom := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := M)
      (s := Ioc (0 : ℝ) (h ^ 2)) (by simp) hpt
    rwa [Real.volume_real_Ioc_of_le hh2.le, sub_zero] at hdom
  rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
    one_div]
  calc h⁻¹ * ‖∫ v in Ioc (0 : ℝ) (h ^ 2), tbcKernel h v * (ψ (t - v) - ψ t)‖
      ≤ h⁻¹ * (M * h ^ 2) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh.le)
    _ = M * h := by field_simp [hh.ne']

private lemma tendsto_oscillatory_subtracted_nhdsGT_zero {ψ : ℝ → ℂ} {t : ℝ} (ht : 0 < t)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 (t + 1))) :
    Tendsto (fun h : ℝ ↦ ∫ v in Ioo (h ^ 2) t,
        Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) *
          ((ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := contDiffOn_lipschitz_bound ht hψ
  let g : ℝ → ℂ := fun v ↦ (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)
  have hg_int : IntegrableOn g (Ioo 0 t) := integrableOn_sub_div_rpow_three_halves ht hψ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (t / 2) ((ε / (4 * (M + 1))) ^ 2)
  have hδ0 : 0 < δ := lt_min (half_pos ht) (sq_pos_of_pos (by positivity))
  have hδt : δ < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  have hM_bound : 2 * M * Real.sqrt δ < ε / 2 := by
    have hsq : Real.sqrt δ ≤ ε / (4 * (M + 1)) :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
    have hMp : 0 < M + 1 := by linarith
    calc 2 * M * Real.sqrt δ ≤ 2 * M * (ε / (4 * (M + 1))) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (M / (M + 1)) * (ε / 2) := by field_simp [hMp.ne']; ring
      _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right ((div_lt_one hMp).mpr (by linarith)) (half_pos hε)
      _ = ε / 2 := one_mul _
  obtain ⟨K, hK0, hK⟩ := exists_bound_oscillatory_Ioc hδ0 hδt hψ
  let h₀ : ℝ := min (Real.sqrt δ) (Real.sqrt (ε / (2 * (K + 1))))
  have hh₀ : 0 < h₀ := lt_min (Real.sqrt_pos.mpr hδ0) (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
  have hh0 : 0 < h := hh.1
  have hh2_lt_δ : h ^ 2 < δ := by
    have h2 := pow_lt_pow_left₀ (hh.2.trans_le (min_le_left _ _)) hh0.le two_ne_zero
    rwa [Real.sq_sqrt hδ0.le] at h2
  have hK_bound : K * h ^ 2 < ε / 2 := by
    have h2 := pow_lt_pow_left₀ (hh.2.trans_le (min_le_right _ _)) hh0.le two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at h2
    calc K * h ^ 2 ≤ K * (ε / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h2.le hK0
      _ < (K + 1) * (ε / (2 * (K + 1))) :=
          mul_lt_mul_of_pos_right (lt_add_one K) (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : K + 1 ≠ 0)]
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_pos hh0
  let F : ℝ → ℂ := fun v ↦ Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) * g v
  have hF_int : IntegrableOn F (Ioo (h ^ 2) t) := by
    have hsub := hg_int.mono_set (Ioo_subset_Ioo_left hh2_pos.le)
    refine hsub.norm.mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun v : ℝ ↦
        Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ))).aestronglyMeasurable).mul
        hsub.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v _
      dsimp only [F]; rw [norm_mul, norm_cexp_neg_two_I, one_mul]
  have hsplit := setIntegral_Ioo_split hh2_lt_δ.le hδt hF_int
  have hsmall : ‖∫ v in Ioc (h ^ 2) δ, F v‖ ≤ 2 * M * Real.sqrt δ := by
    have hpt : ∀ᵐ v ∂(volume.restrict (Ioc (h ^ 2) δ)), ‖F v‖ ≤ M * v ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hv0 : 0 < v := hh2_pos.trans hv.1
      dsimp only [F, g]
      rw [norm_mul, norm_cexp_neg_two_I, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hv0 _)]
      calc ‖ψ (t - v) - ψ t‖ / v ^ (3 / 2 : ℝ)
          ≤ M * v / v ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_right (hM v ⟨hv0.le, hv.2.trans hδt.le⟩)
              (Real.rpow_nonneg hv0.le _)
        _ = M * v ^ (-(1 / 2 : ℝ)) := by rw [mul_div_assoc, div_rpow_three_halves hv0]
    have hdom_Ioc0 : IntegrableOn (fun v : ℝ ↦ M * v ^ (-(1 / 2 : ℝ))) (Ioc 0 δ) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ0.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))
        ).const_mul M
    have hle1 := norm_integral_le_of_norm_le
      (hdom_Ioc0.mono_set (Ioc_subset_Ioc_left hh2_pos.le)) hpt
    have hle2 : ∫ v in Ioc (h ^ 2) δ, M * v ^ (-(1 / 2 : ℝ)) ≤
        ∫ v in Ioc (0 : ℝ) δ, M * v ^ (-(1 / 2 : ℝ)) := by
      refine setIntegral_mono_set hdom_Ioc0 ?_
        (Eventually.of_forall (Ioc_subset_Ioc_left hh2_pos.le))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact mul_nonneg hM0 (Real.rpow_nonneg hv.1.le _)
    have heval : ∫ v in Ioc (0 : ℝ) δ, M * v ^ (-(1 / 2 : ℝ)) = 2 * M * Real.sqrt δ := by
      rw [← intervalIntegral.integral_of_le hδ0.le, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      ring
    exact (hle1.trans hle2).trans_eq heval
  rw [dist_zero_right, hsplit]
  calc ‖(∫ v in Ioc (h ^ 2) δ, F v) + ∫ v in Ioo δ t, F v‖
      ≤ ‖∫ v in Ioc (h ^ 2) δ, F v‖ + ‖∫ v in Ioo δ t, F v‖ := norm_add_le _ _
    _ ≤ 2 * M * Real.sqrt δ + K * h ^ 2 := add_le_add hsmall (hK h hh0)
    _ < ε / 2 + ε / 2 := add_lt_add hM_bound hK_bound
    _ = ε := add_halves ε

/-! ### Subtracted convolution continuum limit -/

/-- **Subtracted convolution continuum limit** (`paper.tex:412-429`): for $t > 0$ and
$\psi \in C^1([0, t + 1])$,
$(\mathrm{i}/h) \int_0^t K_h(v)(\psi(t-v) - \psi(t))\,\mathrm{d}v \to
\frac{1}{2}\sqrt{\frac{2}{\pi}}\mathrm{e}^{-\mathrm{i}\pi/4}
\int_0^t \frac{\psi(t-v) - \psi(t)}{v^{3/2}}\,\mathrm{d}v$ as $h \to 0^+$. -/
theorem tendsto_subtracted_tbcConv_nhdsGT_zero {ψ : ℝ → ℂ} {t : ℝ} (ht : 0 < t)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 (t + 1))) :
    Tendsto (fun h : ℝ ↦ (Complex.I / (h : ℂ)) *
        ∫ v in Ioo (0 : ℝ) t, tbcKernel h v * (ψ (t - v) - ψ t))
      (𝓝[>] 0)
      (𝓝 (((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) / 2 *
        ∫ v in Ioo (0 : ℝ) t, (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ))) := by
  obtain ⟨M, hM0, hM⟩ := contDiffOn_lipschitz_bound ht hψ
  obtain ⟨C₀, hC₀, hhankel⟩ := exists_abs_besselJ_one_sub_hankel_le
  let g : ℝ → ℂ := fun v ↦ (ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)
  have hg_int : IntegrableOn g (Ioo 0 t) := integrableOn_sub_div_rpow_three_halves ht hψ
  let c₀ : ℂ := ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ)
  let c₁ : ℂ := c₀ * Complex.exp (-Complex.I * (Real.pi / 4)) / 2
  let c₂ : ℂ := c₀ * Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) * Complex.I / 2
  have hmaps : MapsTo (fun v : ℝ ↦ t - v) (Icc 0 t) (Icc 0 (t + 1)) := fun v hv ↦
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hsub_cont : ContinuousOn (fun v : ℝ ↦ ψ (t - v) - ψ t) (Icc 0 t) :=
    (hψ.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hmaps).sub
      continuousOn_const
  have hnonosc : Tendsto (fun h : ℝ ↦ c₁ * ∫ v in Ioo (h ^ 2) t, g v) (𝓝[>] 0)
      (𝓝 (c₁ * ∫ v in Ioo (0 : ℝ) t, g v)) := by
    have hsq : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ h ↦ sq_pos_of_pos h⟩
    exact ((tendsto_setIntegral_Ioo_left ht hg_int).comp hsq).const_mul c₁
  have hosc : Tendsto (fun h : ℝ ↦ c₂ * ∫ v in Ioo (h ^ 2) t,
      Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) * g v) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_oscillatory_subtracted_nhdsGT_zero ht hψ).const_mul c₂
  have hrem : Tendsto (fun h : ℝ ↦ (Complex.I / (h : ℂ)) *
      (∫ v in Ioo (0 : ℝ) t, tbcKernel h v * (ψ (t - v) - ψ t)) -
        (c₁ * (∫ v in Ioo (h ^ 2) t, g v) +
          c₂ * ∫ v in Ioo (h ^ 2) t,
            Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) * g v)) (𝓝[>] 0) (𝓝 0) := by
    have hbound : ∀ᶠ (h : ℝ) in 𝓝[>] 0,
        ‖(Complex.I / (h : ℂ)) * (∫ v in Ioo (0 : ℝ) t, tbcKernel h v * (ψ (t - v) - ψ t)) -
          (c₁ * (∫ v in Ioo (h ^ 2) t, g v) +
            c₂ * ∫ v in Ioo (h ^ 2) t,
              Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) * g v)‖ ≤
          (M + 2 * C₀ * M) * h := by
      filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.mpr ht)] with h hh
      have hh0 : 0 < h := hh.1
      have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh0
      have hh2t : h ^ 2 < t := by
        have h1 := pow_lt_pow_left₀ hh.2 hh0.le two_ne_zero
        rwa [Real.sq_sqrt ht.le] at h1
      have hfull_int : IntegrableOn (fun v : ℝ ↦ tbcKernel h v * (ψ (t - v) - ψ t)) (Ioo 0 t) :=
        ((continuous_tbcKernel h).continuousOn.mul hsub_cont).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hsplit0 := setIntegral_Ioo_split hh2.le hh2t hfull_int
      let main_v : ℝ → ℂ := fun v ↦ ((h : ℝ) : ℂ) * c₀ *
        (Complex.exp (-Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) *
          (Real.cos (v / h ^ 2 - 3 * Real.pi / 4) : ℂ)) * g v
      have hmain_split : ∀ v : ℝ, (Complex.I / (h : ℂ)) * main_v v =
          c₁ * g v + c₂ * (Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) * g v) :=
        fun v ↦ by
          dsimp only [main_v, c₁, c₂]
          rw [cexp_neg_I_mul_cos_sub_three_pi_div_four (v / h ^ 2)]
          have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
          rw [show (Complex.I / (h : ℂ)) * (((h : ℝ) : ℂ) * c₀ *
                ((Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) +
                  Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) *
                    Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ))) / 2) * g v) =
              c₀ * (Complex.I * Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ))) / 2 *
                  g v +
                c₀ * Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) * Complex.I / 2 *
                  (Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) * g v) by field_simp [hc],
            I_mul_cexp_neg_I_three_pi_div_four]
      have hg_sub : IntegrableOn g (Ioo (h ^ 2) t) := hg_int.mono_set (Ioo_subset_Ioo_left hh2.le)
      have hosc_sub : IntegrableOn (fun v : ℝ ↦
          Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) * g v) (Ioo (h ^ 2) t) := by
        refine hg_sub.norm.mono' (((by fun_prop : Continuous fun v : ℝ ↦
          Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ))).aestronglyMeasurable).mul
          hg_sub.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v _
        rw [norm_mul, norm_cexp_neg_two_I, one_mul]
      have hmain_int : IntegrableOn (fun v ↦ (Complex.I / (h : ℂ)) * main_v v) (Ioo (h ^ 2) t) :=
        IntegrableOn.congr_fun ((hg_sub.const_mul c₁).add (hosc_sub.const_mul c₂))
          (fun v _ ↦ (hmain_split v).symm) measurableSet_Ioo
      have hmain_eval : (Complex.I / (h : ℂ)) * (∫ v in Ioo (h ^ 2) t, main_v v) =
          c₁ * (∫ v in Ioo (h ^ 2) t, g v) + c₂ * ∫ v in Ioo (h ^ 2) t,
            Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) * g v := by
        rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioo (fun v _ ↦ hmain_split v),
          integral_add (hg_sub.const_mul c₁) (hosc_sub.const_mul c₂), integral_const_mul,
          integral_const_mul]
      have hsub_err : ‖(Complex.I / (h : ℂ)) * ∫ v in Ioo (h ^ 2) t,
          (tbcKernel h v * (ψ (t - v) - ψ t) - main_v v)‖ ≤ 2 * C₀ * M * h := by
        have hdom_Ioi : IntegrableOn (fun v : ℝ ↦ C₀ * M * h ^ 3 * v ^ (-(3 / 2 : ℝ)))
            (Ioi (h ^ 2)) := (integrableOn_Ioi_rpow_of_lt (by norm_num) hh2).const_mul _
        have hpt : ∀ᵐ v ∂(volume.restrict (Ioo (h ^ 2) t)),
            ‖tbcKernel h v * (ψ (t - v) - ψ t) - main_v v‖ ≤
              C₀ * M * h ^ 3 * v ^ (-(3 / 2 : ℝ)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          have hv0 : 0 < v := hh2.trans hv.1
          have hv1 : 1 ≤ v / h ^ 2 := (one_le_div hh2).mpr hv.1.le
          have hsqrt : Real.sqrt (2 / (Real.pi * (v / h ^ 2))) / v =
              h * Real.sqrt (2 / Real.pi) / v ^ (3 / 2 : ℝ) := by
            rw [show 2 / (Real.pi * (v / h ^ 2)) = (2 / Real.pi) * (h ^ 2 / v) by
                field_simp [hh2.ne', hv0.ne'],
              Real.sqrt_mul (by positivity), Real.sqrt_div (sq_pos_of_pos hh0).le,
              Real.sqrt_sq hh0.le, Real.sqrt_eq_rpow v]
            have hpow3 : v ^ (1 / 2 : ℝ) * v = v ^ (3 / 2 : ℝ) := by
              conv_lhs => arg 2; rw [← Real.rpow_one v]
              rw [← Real.rpow_add hv0]; congr 1; norm_num
            rw [mul_div_assoc', div_div, hpow3]; ring
          have hsqrt_c : ((h : ℝ) : ℂ) * c₀ / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ) =
              ((Real.sqrt (2 / (Real.pi * (v / h ^ 2))) / v : ℝ) : ℂ) := by
            rw [hsqrt]; dsimp only [c₀]; push_cast; ring
          have hfac : tbcKernel h v * (ψ (t - v) - ψ t) - main_v v =
              Complex.exp (-Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) * (ψ (t - v) - ψ t) *
                (((Real.besselJ 1 (v / h ^ 2) - Real.sqrt (2 / (Real.pi * (v / h ^ 2))) *
                  Real.cos (v / h ^ 2 - 3 * Real.pi / 4)) / v : ℝ) : ℂ) := by
            dsimp only [main_v, g]
            rw [tbcKernel_of_ne_zero h hv0.ne',
              show -Complex.I * (v : ℂ) / (h : ℂ) ^ 2 = -Complex.I * ((v / h ^ 2 : ℝ) : ℂ) by
                push_cast; ring,
              show ((h : ℝ) : ℂ) * c₀ * (Complex.exp (-Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) *
                    (Real.cos (v / h ^ 2 - 3 * Real.pi / 4) : ℂ)) *
                  ((ψ (t - v) - ψ t) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)) =
                Complex.exp (-Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) * (ψ (t - v) - ψ t) *
                  ((((h : ℝ) : ℂ) * c₀ / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
                    (Real.cos (v / h ^ 2 - 3 * Real.pi / 4) : ℂ)) by ring, hsqrt_c]
            push_cast; ring
          have hhr : (v / h ^ 2) ^ (-(3 / 2 : ℝ)) = h ^ 3 * v ^ (-(3 / 2 : ℝ)) := by
            rw [Real.div_rpow hv0.le hh2.le, Real.rpow_neg hv0.le, Real.rpow_neg hh2.le,
              ← Real.rpow_natCast h 2, ← Real.rpow_mul hh0.le,
              show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              div_eq_mul_inv, inv_inv]; ring
          rw [hfac, norm_mul, norm_mul, norm_cexp_neg_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_div, abs_of_pos hv0]
          calc ‖ψ (t - v) - ψ t‖ * (|Real.besselJ 1 (v / h ^ 2) -
                  Real.sqrt (2 / (Real.pi * (v / h ^ 2))) *
                  Real.cos (v / h ^ 2 - 3 * Real.pi / 4)| / v)
              ≤ (M * v) * ((C₀ * (h ^ 3 * v ^ (-(3 / 2 : ℝ)))) / v) := by
                gcongr
                · exact hM v ⟨hv0.le, hv.2.le⟩
                · rw [← hhr]; exact hhankel (v / h ^ 2) hv1
            _ = C₀ * M * h ^ 3 * v ^ (-(3 / 2 : ℝ)) := by field_simp [hv0.ne']
        have hint_le := (norm_integral_le_of_norm_le
            (hdom_Ioi.mono_set Ioo_subset_Ioi_self) hpt).trans
          (setIntegral_mono_set hdom_Ioi
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
                exact mul_nonneg (by positivity) (Real.rpow_nonneg (hh2.trans hv).le _))
            (Eventually.of_forall Ioo_subset_Ioi_self))
        have heval_Ioi : ∫ v in Ioi (h ^ 2), C₀ * M * h ^ 3 * v ^ (-(3 / 2 : ℝ)) =
            2 * C₀ * M * h ^ 2 := by
          rw [integral_const_mul, integral_Ioi_rpow_neg_three_halves hh2,
            Real.rpow_neg hh2.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq hh0.le]
          field_simp [hh0.ne']
        rw [heval_Ioi] at hint_le
        rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hh0, one_div]
        calc h⁻¹ * ‖∫ v in Ioo (h ^ 2) t, (tbcKernel h v * (ψ (t - v) - ψ t) - main_v v)‖
            ≤ h⁻¹ * (2 * C₀ * M * h ^ 2) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hh0.le)
          _ = 2 * C₀ * M * h := by field_simp [hh0.ne']
      have hmain_int' : IntegrableOn main_v (Ioo (h ^ 2) t) :=
        IntegrableOn.congr_fun (hmain_int.const_mul (Complex.I / (h : ℂ))⁻¹)
          (fun v _ ↦ by
            rw [← mul_assoc, inv_mul_cancel₀
              (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh0.ne')), one_mul])
          measurableSet_Ioo
      rw [show (Complex.I / (h : ℂ)) *
            (∫ v in Ioo (0 : ℝ) t, tbcKernel h v * (ψ (t - v) - ψ t)) -
          (c₁ * (∫ v in Ioo (h ^ 2) t, g v) + c₂ * ∫ v in Ioo (h ^ 2) t,
            Complex.exp (-2 * Complex.I * ((v / h ^ 2 : ℝ) : ℂ)) * g v) =
          (Complex.I / (h : ℂ)) * (∫ v in Ioc (0 : ℝ) (h ^ 2), tbcKernel h v * (ψ (t - v) - ψ t)) +
          (Complex.I / (h : ℂ)) *
            ∫ v in Ioo (h ^ 2) t, (tbcKernel h v * (ψ (t - v) - ψ t) - main_v v) by
        rw [hsplit0, mul_add, ← hmain_eval,
          integral_sub (hfull_int.mono_set (Ioo_subset_Ioo_left hh2.le)) hmain_int']; ring]
      exact (norm_add_le _ _).trans ((add_le_add
        (norm_integral_Ioc_tbcKernel_sub_le hh0 hh2t hM) hsub_err).trans_eq (by ring))
    exact squeeze_zero_norm' hbound (by
      have hc : Continuous fun h : ℝ ↦ (M + 2 * C₀ * M) * h := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hsum := (hnonosc.add hosc).add hrem
  rw [add_zero, add_zero] at hsum
  exact hsum.congr fun h ↦ by ring

end Papers.arxiv_2608_05338

end
