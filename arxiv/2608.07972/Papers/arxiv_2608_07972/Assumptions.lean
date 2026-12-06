module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Kamimoto, Hiromichi Mizuno, Toshihiro
   Nose, "Analytic continuation of local zeta functions to a slit complex plane: the
   one-dimensional case", arXiv:2608.07972, https://arxiv.org/abs/2608.07972. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07972.LocalZeta

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analysis of the Regularity and Convexity Conditions on $f$

This module formalizes Section 4 of Joe Kamimoto, Hiromichi Mizuno, and Toshihiro Nose,
*Analytic continuation of local zeta functions to a slit complex plane: the one-dimensional
case* (`arXiv:2608.07972`, `KMN260808.tex`).

We verify the non-flat monomial-times-unit case $f(x) = x^m u(x)$ ($u(0) \neq 0$) and the flat
model $f(x) = e^{-1/|x|^\alpha}$ ($\alpha > 0$, showing $c_0(f) = 0$), formalize the four
one-sided origin conditions `(A)`, `(B)`, `(C)`, `(D)` on $(0, \delta)$, prove the valid
implications `(C) ⇒ (B) ⇒ (A)` together with both a counterexample to the literal `(D) ⇒ (C)`
implication and its sharp positive-branch repair, and construct explicit $C^1$/$C^2$ separation
witnesses proving `(A) ⇏ (B)`, `(B) ⇏ (C)`, and `(C) ⇏ (D)`.

## Main declarations

* `Papers.arxiv_2608_07972.nonflat_logDerivQuotientRegular`: if $f(x) = x^m u(x)$ ($m \ge 1$)
  with $u \in C^1((-\delta_0, \delta_0))$ and $u(0) \neq 0$, then $f$ satisfies
  `LogDerivQuotientRegular f δ` on a neighborhood
  $(-\delta, \delta) \subseteq (-\delta_0, \delta_0)$.
* `Papers.arxiv_2608_07972.flatModel`, `logDerivQuotientRegular_flatModel`, and
  `logCanonicalThreshold_flatModel`: the flat model $f(x) = e^{-1/|x|^\alpha}$ ($\alpha > 0$)
  satisfies `LogDerivQuotientRegular` on $(-1, 1)$ and has $c_0(f) = 0$.
* `Papers.arxiv_2608_07972.OriginCondA`, `OriginCondB`, `OriginCondC`, `OriginCondD`: the four
  conditions on $(0, \delta)$ from Section 4.
* `Papers.arxiv_2608_07972.originCondB_imp_originCondA`, `originCondC_imp_originCondB`,
  `not_originCondD_imp_originCondC`, and `originCondD_imp_originCondC_of_pos`: implication chain
  and boundary sign analysis for `(D) ⇒ (C)`.
* `Papers.arxiv_2608_07972.originCondD_flatModel`: the flat model satisfies `(D)` and `(C)` on
  $(0, \delta)$ for $0 < \delta \le (\alpha / (\alpha + 1))^{1/\alpha}$.
* `Papers.arxiv_2608_07972.exists_originCondA_not_originCondB`,
  `exists_originCondB_not_originCondC`, and `exists_originCondC_not_originCondD`: reverse
  implications all fail under the Section 4 standing assumptions.

## Source correspondence

* Non-flat $C^\infty$/$C^1$ case (`KMN260808.tex:890-905`): `nonflat_logDerivQuotientRegular`.
* Equation `eqn:4.1` (`KMN260808.tex:924-936`, `971`): `flatModel`,
  `logDerivQuotientRegular_flatModel`, `logCanonicalThreshold_flatModel`,
  `originCondD_flatModel`.
* Conditions (A)–(D) and implication chain (`KMN260808.tex:945-966`):
  `OriginCondA`, `OriginCondB`, `OriginCondC`, `OriginCondD`,
  `originCondB_imp_originCondA`, `originCondC_imp_originCondB`,
  `not_originCondD_imp_originCondC`, `originCondD_imp_originCondC_of_pos`.
* Separation examples `[(A) ⇏ (B)]` (`KMN260808.tex:980-1024`), `[(B) ⇏ (C)]`
  (`KMN260808.tex:1038-1062`), and `[(C) ⇏ (D)]` (`KMN260808.tex:1067-1096`):
  `exists_originCondA_not_originCondB`, `exists_originCondB_not_originCondC`,
  `exists_originCondC_not_originCondD`.

## Formalization Notes

In Section 4 (`KMN260808.tex:956-966`), condition (D) is stated solely as $f \in C^2((0, \delta))$
and $f''(x) > 0$ on $(0, \delta)$ without repeating $f'(x) > 0$ (or $f(x) > 0$ on $(0, \delta)$).
Under the Section 4 standing assumptions ($f \in C^1((-\delta, \delta) \setminus \{0\})$ with
$f(0) = 0$), $f(x) = x^2 - x$ on $(-1/2, 1/2)$ satisfies literal (D) ($f''(x) = 2 > 0$) while
$f'(x) = 2x - 1 < 0$ violates (C); see `not_originCondD_imp_originCondC`, the sharp positive
repair `originCondD_imp_originCondC_of_pos`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_07972

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal Interval

/-! ### Non-flat functions at the origin -/

/-- If $f(x) = x^m u(x)$ on $(-\delta_0, \delta_0)$ with $m \ge 1$, $u \in C^1((-\delta_0,
\delta_0))$, and $u(0) \neq 0$, then there exists $\delta \in (0, \delta_0]$ such that
`LogDerivQuotientRegular f δ` holds. -/
theorem nonflat_logDerivQuotientRegular {u : ℝ → ℝ} {δ₀ : ℝ} {m : ℕ} (hδ₀ : 0 < δ₀)
    (hm : 1 ≤ m) (hu : ContDiffOn ℝ 1 u (Set.Ioo (-δ₀) δ₀)) (hu0 : u 0 ≠ 0) :
    ∃ δ ∈ Set.Ioc 0 δ₀, LogDerivQuotientRegular (fun x : ℝ ↦ x ^ m * u x) δ := by
  have hopen₀ : IsOpen (Set.Ioo (-δ₀) δ₀) := isOpen_Ioo
  have hdu_cont : ContinuousOn (deriv u) (Set.Ioo (-δ₀) δ₀) :=
    hu.continuousOn_deriv_of_isOpen hopen₀ le_rfl
  let g : ℝ → ℝ := fun x ↦ (m : ℝ) * u x + x * deriv u x
  have hg_cont : ContinuousOn g (Set.Ioo (-δ₀) δ₀) :=
    (continuousOn_const.mul hu.continuousOn).add (continuousOn_id.mul hdu_cont)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg0 : g 0 ≠ 0 := by
    dsimp [g]
    simp [hm_ne, hu0]
  have hg_at0 : ContinuousAt g 0 := hg_cont.continuousAt (Ioo_mem_nhds (by linarith) hδ₀)
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), |g 0| / 2 < |g x| :=
    hg_at0.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hg0)))
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min δ₀ (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ (half_pos hδ₁)
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  have hg_ne : ∀ x ∈ Set.Ioo (-δ) δ, g x ≠ 0 := by
    intro x hx
    have hdx : dist x 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have hlt : δ < δ₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hgt := hball hdx
    have hpos : 0 < |g 0| / 2 := half_pos (abs_pos.mpr hg0)
    exact abs_ne_zero.mp (ne_of_gt (lt_trans hpos hgt))
  have hderiv_eq : ∀ x ∈ Set.Ioo (-δ) δ,
      deriv (fun y : ℝ ↦ y ^ m * u y) x = x ^ (m - 1) * g x := by
    intro x hx
    have hx₀ : x ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hdu : HasDerivAt u (deriv u x) x :=
      (hu.differentiableOn_one.differentiableAt (hopen₀.mem_nhds hx₀)).hasDerivAt
    have hdp : HasDerivAt (fun y : ℝ ↦ y ^ m) ((m : ℝ) * x ^ (m - 1)) x :=
      hasDerivAt_pow m x
    have hd : deriv (fun y : ℝ ↦ y ^ m * u y) x =
        (m : ℝ) * x ^ (m - 1) * u x + x ^ m * deriv u x := (hdp.mul hdu).deriv
    rw [hd]
    dsimp [g]
    have hpow : x ^ m = x ^ (m - 1) * x := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    rw [hpow]
    ring
  refine ⟨δ, ⟨hδ_pos, hδ_le⟩, ?_⟩
  rw [logDerivQuotientRegular_iff]
  refine ⟨hδ_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_id.pow m).mul (hu.continuousOn.mono fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · have hm_pos : m ≠ 0 := by omega
    simp [zero_pow hm_pos]
  · refine (contDiffOn_id.pow m).mul (hu.mono fun x hx ↦
      ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩)
  · intro x hx hx0
    rw [hderiv_eq x hx]
    exact mul_ne_zero (pow_ne_zero _ hx0) (hg_ne x hx)
  · refine ⟨0, ?_⟩
    have hlim : Tendsto (fun x : ℝ ↦ x * u x / g x) (𝓝 0) (𝓝 0) := by
      have hu_at0 : ContinuousAt u 0 :=
        hu.continuousOn.continuousAt (Ioo_mem_nhds (by linarith) hδ₀)
      have hc0 : ContinuousAt (fun x : ℝ ↦ x * u x / g x) 0 :=
        (continuous_id'.continuousAt.mul hu_at0).div hg_at0 hg0
      simpa using hc0.tendsto
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with x hx
    have hx_in : x ∈ Set.Ioo (-δ) δ := ⟨by linarith [hx.1], hx.2⟩
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    rw [hderiv_eq x hx_in]
    have hpow : x ^ m = x ^ (m - 1) * x := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    rw [hpow]
    have hp_ne : x ^ (m - 1) ≠ 0 := pow_ne_zero _ hx0
    field_simp [hp_ne, hg_ne x hx_in]
  · refine ⟨0, ?_⟩
    have hlim : Tendsto (fun x : ℝ ↦ x * u x / g x) (𝓝 0) (𝓝 0) := by
      have hu_at0 : ContinuousAt u 0 :=
        hu.continuousOn.continuousAt (Ioo_mem_nhds (by linarith) hδ₀)
      have hc0 : ContinuousAt (fun x : ℝ ↦ x * u x / g x) 0 :=
        (continuous_id'.continuousAt.mul hu_at0).div hg_at0 hg0
      simpa using hc0.tendsto
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ_pos)] with x hx
    have hx_in : x ∈ Set.Ioo (-δ) δ := ⟨hx.1, by linarith [hx.2]⟩
    have hx0 : x ≠ 0 := ne_of_lt hx.2
    rw [hderiv_eq x hx_in]
    have hpow : x ^ m = x ^ (m - 1) * x := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    rw [hpow]
    have hp_ne : x ^ (m - 1) ≠ 0 := pow_ne_zero _ hx0
    field_simp [hp_ne, hg_ne x hx_in]

/-! ### Flat model $f(x) = e^{-1/|x|^\alpha}$ -/

/-- The flat model function $f_\alpha(x) = e^{-|x|^{-\alpha}}$ for $x \neq 0$ and
$f_\alpha(0) = 0$. -/
noncomputable def flatModel (α : ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else Real.exp (-(|x| ^ (-α)))

theorem flatModel_def (α x : ℝ) :
    flatModel α x = if x = 0 then 0 else Real.exp (-(|x| ^ (-α))) := by rfl

@[simp]
theorem flatModel_zero (α : ℝ) : flatModel α 0 = 0 := by simp [flatModel]

private lemma continuous_flatModel {α : ℝ} (hα : 0 < α) :
    Continuous (flatModel α) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx0 : x₀ = 0
  · subst hx0
    rw [Metric.continuousAt_iff]
    intro ε hε
    let C : ℝ := -Real.log (min (ε / 2) (1 / 2)) + 1
    have hC_pos : 0 < C := by
      have hmin_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
      have hmin_lt1 : min (ε / 2) (1 / 2) < 1 :=
        lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hlog_neg : Real.log (min (ε / 2) (1 / 2)) < 0 := Real.log_neg hmin_pos hmin_lt1
      dsimp [C]; linarith
    let δ : ℝ := C ^ (-(1 / α))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hC_pos _
    refine ⟨δ, hδ_pos, fun x hxd ↦ ?_⟩
    by_cases hx : x = 0
    · simp [flatModel, hx, hε]
    · have habs_pos : 0 < |x| := abs_pos.mpr hx
      rw [Real.dist_eq, sub_zero] at hxd
      have hrpow_gt : C < |x| ^ (-α) := by
        have h1 : δ ^ (-α) < |x| ^ (-α) :=
          Real.rpow_lt_rpow_of_neg habs_pos hxd (neg_lt_zero.mpr hα)
        have hδ_eq : δ ^ (-α) = C := by
          dsimp [δ]
          rw [← Real.rpow_mul hC_pos.le]
          have : -(1 / α) * (-α) = 1 := by field_simp [ne_of_gt hα]
          rw [this, Real.rpow_one]
        rwa [hδ_eq] at h1
      have hexp_lt : Real.exp (-(|x| ^ (-α))) < ε := by
        have hmin_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
        have hlt_log : -(|x| ^ (-α)) < Real.log (min (ε / 2) (1 / 2)) := by
          dsimp [C] at hrpow_gt
          linarith
        calc
          Real.exp (-(|x| ^ (-α))) < Real.exp (Real.log (min (ε / 2) (1 / 2))) :=
            Real.exp_lt_exp.mpr hlt_log
          _ = min (ε / 2) (1 / 2) := Real.exp_log hmin_pos
          _ ≤ ε / 2 := min_le_left _ _
          _ < ε := half_lt_self hε
      simp only [flatModel, hx, ↓reduceIte, Real.dist_eq, sub_zero,
        abs_of_pos (Real.exp_pos _)]
      exact hexp_lt
  · have hcont_off : ContinuousAt (fun x : ℝ ↦ Real.exp (-(|x| ^ (-α)))) x₀ :=
      Real.continuous_exp.continuousAt.comp
        ((continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hx0))).neg)
    refine hcont_off.congr ?_
    filter_upwards [compl_singleton_mem_nhds hx0] with x hx
    rw [mem_compl_singleton_iff] at hx
    simp [flatModel, hx]

private lemma hasDerivAt_flatModel_pos {α x : ℝ} (hx : 0 < x) :
    HasDerivAt (flatModel α) (α * x ^ (-α - 1) * Real.exp (-(x ^ (-α)))) x := by
  have hd_rpow : HasDerivAt (fun y : ℝ ↦ -(y ^ (-α))) (α * x ^ (-α - 1)) x := by
    have h1 := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl (ne_of_gt hx))).neg
    convert h1 using 1
    ring
  have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ (-α))))
      (Real.exp (-(x ^ (-α))) * (α * x ^ (-α - 1))) x := hd_rpow.exp
  rw [mul_comm] at hd_exp
  refine hd_exp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp [flatModel, ne_of_gt hy, abs_of_pos hy]

private lemma hasDerivAt_flatModel_neg {α x : ℝ} (hx : x < 0) :
    HasDerivAt (flatModel α) (-(α * (-x) ^ (-α - 1) * Real.exp (-((-x) ^ (-α))))) x := by
  have hnx : 0 < -x := neg_pos.mpr hx
  have hd_pos := hasDerivAt_flatModel_pos (α := α) hnx
  have hd_comp := hd_pos.comp x (hasDerivAt_neg x)
  have heven : flatModel α ∘ Neg.neg = flatModel α := by
    ext y
    by_cases hy : y = 0 <;> simp [flatModel, hy]
  rw [heven] at hd_comp
  convert hd_comp using 1
  ring

/-- For every $\alpha > 0$, `flatModel α` satisfies `LogDerivQuotientRegular` on $(-1, 1)$. -/
theorem logDerivQuotientRegular_flatModel {α : ℝ} (hα : 0 < α) :
    LogDerivQuotientRegular (flatModel α) 1 := by
  rw [logDerivQuotientRegular_iff]
  have hcont := continuous_flatModel hα
  have hc2_off : ContDiffOn ℝ 2 (flatModel α) ({0}ᶜ) := by
    have hc2_expr : ContDiffOn ℝ 2 (fun x : ℝ ↦ Real.exp (-(|x| ^ (-α)))) ({0}ᶜ) := by
      intro x hx
      rw [mem_compl_singleton_iff] at hx
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have hc2_neg : ContDiffOn ℝ 2 (fun y : ℝ ↦ Real.exp (-((-y) ^ (-α)))) (Set.Iio 0) :=
          ((contDiffOn_id.neg.rpow_const_of_ne fun y hy ↦ ne_of_gt (neg_pos.mpr hy)).neg).exp
        exact (hc2_neg.congr (fun y hy ↦ by simp [abs_of_neg hy]) |>.contDiffAt
          (Iio_mem_nhds hlt)).contDiffWithinAt
      · have hc2_pos : ContDiffOn ℝ 2 (fun y : ℝ ↦ Real.exp (-(y ^ (-α)))) (Set.Ioi 0) :=
          ((contDiffOn_id.rpow_const_of_ne fun y hy ↦ ne_of_gt hy).neg).exp
        exact (hc2_pos.congr (fun y hy ↦ by simp [abs_of_pos hy]) |>.contDiffAt
          (Ioi_mem_nhds hgt)).contDiffWithinAt
    exact hc2_expr.congr fun x (hx : x ≠ 0) ↦ by simp [flatModel, hx]
  refine ⟨zero_lt_one, hcont.continuousOn, flatModel_zero α,
    (hc2_off.of_le one_le_two).mono (fun x hx ↦ hx.2), ?_, ?_, ?_⟩
  · intro x _ hx0
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · rw [(hasDerivAt_flatModel_neg hlt).deriv]
      exact neg_ne_zero.mpr (mul_ne_zero
        (mul_ne_zero (ne_of_gt hα) (ne_of_gt (Real.rpow_pos_of_pos (neg_pos.mpr hlt) _)))
        (ne_of_gt (Real.exp_pos _)))
    · rw [(hasDerivAt_flatModel_pos hgt).deriv]
      exact mul_ne_zero
        (mul_ne_zero (ne_of_gt hα) (ne_of_gt (Real.rpow_pos_of_pos hgt _)))
        (ne_of_gt (Real.exp_pos _))
  · refine ⟨0, ?_⟩
    have hlim : Tendsto (fun x : ℝ ↦ (1 / α) * x ^ (α + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousAt (fun x : ℝ ↦ (1 / α) * x ^ (α + 1)) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 (α + 1) (Or.inr (by linarith)))
      simpa [Real.zero_rpow (by linarith : α + 1 ≠ 0)] using
        hc0.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hfm : flatModel α x = Real.exp (-(x ^ (-α))) := by
      simp [flatModel_def, ne_of_gt hx, abs_of_pos hx]
    rw [hfm, (hasDerivAt_flatModel_pos hx).deriv]
    have hexp_ne : Real.exp (-(x ^ (-α))) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hrpow_eq : (x ^ (-α - 1))⁻¹ = x ^ (α + 1) := by
      rw [← Real.rpow_neg hx.le]
      congr 1; ring
    calc
      (1 / α) * x ^ (α + 1) = (1 / α) * (x ^ (-α - 1))⁻¹ := by rw [hrpow_eq]
      _ = Real.exp (-(x ^ (-α))) / (α * x ^ (-α - 1) * Real.exp (-(x ^ (-α)))) := by
          field_simp [ne_of_gt hα, ne_of_gt (Real.rpow_pos_of_pos hx _), hexp_ne]
  · refine ⟨0, ?_⟩
    have hlim : Tendsto (fun x : ℝ ↦ -(1 / α) * (-x) ^ (α + 1)) (𝓝[<] 0) (𝓝 0) := by
      have hr0 : ContinuousAt (fun y : ℝ ↦ y ^ (α + 1)) (-(0 : ℝ)) := by
        simpa using Real.continuousAt_rpow_const (0 : ℝ) (α + 1) (Or.inr (by linarith))
      have hneg0 : ContinuousAt (fun x : ℝ ↦ -x) (0 : ℝ) := continuousAt_neg
      have hc0 : ContinuousAt (fun x : ℝ ↦ -(1 / α) * (-x) ^ (α + 1)) 0 :=
        continuousAt_const.mul (hr0.comp hneg0)
      simpa [Real.zero_rpow (by linarith : α + 1 ≠ 0)] using
        hc0.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    have hnx : 0 < -x := neg_pos.mpr hx
    have hfm : flatModel α x = Real.exp (-((-x) ^ (-α))) := by
      simp [flatModel_def, ne_of_lt hx, abs_of_neg hx]
    rw [hfm, (hasDerivAt_flatModel_neg hx).deriv]
    have hexp_ne : Real.exp (-((-x) ^ (-α))) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hrpow_eq : ((-x) ^ (-α - 1))⁻¹ = (-x) ^ (α + 1) := by
      rw [← Real.rpow_neg hnx.le]
      congr 1; ring
    calc
      -(1 / α) * (-x) ^ (α + 1) = -(1 / α) * ((-x) ^ (-α - 1))⁻¹ := by rw [hrpow_eq]
      _ = Real.exp (-((-x) ^ (-α))) / (-(α * (-x) ^ (-α - 1) * Real.exp (-((-x) ^ (-α))))) := by
          field_simp [ne_of_gt hα, ne_of_gt (Real.rpow_pos_of_pos hnx _), hexp_ne]

/-- For every $\alpha > 0$, the flat model $f_\alpha(x) = e^{-1/|x|^\alpha}$ has log canonical
threshold $c_0(f_\alpha) = 0$. -/
theorem logCanonicalThreshold_flatModel {α : ℝ} (hα : 0 < α) :
    logCanonicalThreshold (flatModel α) = 0 := by
  rw [logCanonicalThreshold_def]
  apply nonpos_iff_eq_zero.mp
  refine sSup_le ?_
  rintro _ ⟨c₀, rfl, U, hU, hint⟩
  by_contra! hc₀_pos
  have hc_real : 0 < (c₀ : ℝ) := by exact_mod_cast hc₀_pos
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hr_le_one : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hIoo_sub : Set.Ioo 0 r ⊆ U := fun x hx ↦ by
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact lt_of_lt_of_le hx.2 ((min_le_left _ _).trans (half_lt_self hδ).le)
  let N : ℕ := Nat.ceil (1 / α) + 1
  have hNα : 1 ≤ (N : ℝ) * α := by
    have h1 : 1 / α ≤ (Nat.ceil (1 / α) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / α) : ℝ) < (N : ℝ) := by dsimp [N]; push_cast; linarith
    have h3 : 1 / α < (N : ℝ) := lt_of_le_of_lt h1 h2
    exact le_of_lt ((div_lt_iff₀ hα).mp h3)
  let K : ℝ := (c₀ : ℝ) ^ N / (N.factorial : ℝ)
  have hK_pos : 0 < K := div_pos (pow_pos hc_real N) (Nat.cast_pos.mpr N.factorial_pos)
  have hpoint : ∀ x ∈ Set.Ioo 0 r,
      ENNReal.ofReal (K * x ^ (-1 : ℝ)) ≤ (ENNReal.ofReal |flatModel α x|) ^ (-(c₀ : ℝ)) := by
    intro x hx
    have hfm : |flatModel α x| = Real.exp (-(x ^ (-α))) := by
      simp [flatModel_def, ne_of_gt hx.1, abs_of_pos hx.1, abs_of_pos (Real.exp_pos _)]
    rw [hfm, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    apply ENNReal.ofReal_le_ofReal
    have hy_nonneg : 0 ≤ (c₀ : ℝ) * x ^ (-α) :=
      mul_nonneg hc_real.le (Real.rpow_nonneg hx.1.le _)
    have hterm_le : ((c₀ : ℝ) * x ^ (-α)) ^ N / (N.factorial : ℝ) ≤
        Real.exp ((c₀ : ℝ) * x ^ (-α)) := by
      have hsum := Real.sum_le_exp_of_nonneg hy_nonneg (N + 1)
      have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
      exact (Finset.single_le_sum (fun i _ ↦ by positivity) hmem).trans hsum
    have hx_le1 : x ≤ 1 := hx.2.le.trans hr_le_one
    have hrpow_ge : x ^ (-1 : ℝ) ≤ (x ^ (-α)) ^ N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
      have hexp_le : -α * (N : ℝ) ≤ -1 := by linarith
      exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx_le1 hexp_le
    calc
      K * x ^ (-1 : ℝ) ≤ K * (x ^ (-α)) ^ N := mul_le_mul_of_nonneg_left hrpow_ge hK_pos.le
      _ = ((c₀ : ℝ) * x ^ (-α)) ^ N / (N.factorial : ℝ) := by
          dsimp [K]; rw [mul_pow]; ring
      _ ≤ Real.exp (-(x ^ (-α)) * -(c₀ : ℝ)) := by
          simpa [show -(x ^ (-α)) * -(c₀ : ℝ) = (c₀ : ℝ) * x ^ (-α) from by ring] using hterm_le
  have hfin_inv : ∫⁻ x in Set.Ioo 0 r, ENNReal.ofReal (K * x ^ (-1 : ℝ)) ∂volume < ⊤ :=
    lt_of_le_of_lt
      ((setLIntegral_mono' measurableSet_Ioo hpoint).trans (lintegral_mono_set hIoo_sub)) hint
  have hcont_inv : ContinuousOn (fun x : ℝ ↦ K * x ^ (-1 : ℝ)) (Set.Ioo 0 r) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx.1))
  have hint_K : IntegrableOn (fun x : ℝ ↦ K * x ^ (-1 : ℝ)) (Set.Ioo 0 r) volume := by
    refine ⟨hcont_inv.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin_inv
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.eNorm_eq_ofReal (mul_nonneg hK_pos.le (Real.rpow_nonneg hx.1.le _))]
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioo 0 r) volume := by
    have hmul : IntegrableOn (fun x : ℝ ↦ K⁻¹ * (K * x ^ (-1 : ℝ))) (Set.Ioo 0 r) volume :=
      hint_K.const_mul K⁻¹
    refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    dsimp only
    field_simp [ne_of_gt hK_pos]
  have hbad := (intervalIntegral.integrableOn_Ioo_rpow_iff hr_pos).mp hint_rpow
  linarith

/-! ### Section 4 Conditions (A), (B), (C), (D) -/

/-- Condition (A) on $(0, \delta)$: $f'(x) > 0$ for all $x \in (0, \delta)$. -/
def OriginCondA (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ x ∈ Set.Ioo 0 δ, 0 < deriv f x

@[simp]
theorem originCondA_iff {f : ℝ → ℝ} {δ : ℝ} :
    OriginCondA f δ ↔ ∀ x ∈ Set.Ioo 0 δ, 0 < deriv f x := by rfl

/-- Condition (B) on $(0, \delta)$: $f'(x) > 0$ for all $x \in (0, \delta)$ and the finite limit
$\lim_{x \to 0^+} f(x)/f'(x)$ exists in $\mathbb{R}$. -/
def OriginCondB (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  (∀ x ∈ Set.Ioo 0 δ, 0 < deriv f x) ∧
    ∃ L : ℝ, Tendsto (fun x : ℝ ↦ f x / deriv f x) (𝓝[>] 0) (𝓝 L)

@[simp]
theorem originCondB_iff {f : ℝ → ℝ} {δ : ℝ} :
    OriginCondB f δ ↔
      (∀ x ∈ Set.Ioo 0 δ, 0 < deriv f x) ∧
        ∃ L : ℝ, Tendsto (fun x : ℝ ↦ f x / deriv f x) (𝓝[>] 0) (𝓝 L) := by rfl

/-- Condition (C) on $(0, \delta)$: $f \in C^2((0, \delta))$ with $f'(x) > 0$ and $f''(x) \ge 0$
for all $x \in (0, \delta)$. -/
def OriginCondC (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Set.Ioo 0 δ) ∧
    ∀ x ∈ Set.Ioo 0 δ, 0 < deriv f x ∧ 0 ≤ iteratedDeriv 2 f x

@[simp]
theorem originCondC_iff {f : ℝ → ℝ} {δ : ℝ} :
    OriginCondC f δ ↔
      ContDiffOn ℝ 2 f (Set.Ioo 0 δ) ∧
        ∀ x ∈ Set.Ioo 0 δ, 0 < deriv f x ∧ 0 ≤ iteratedDeriv 2 f x := by rfl

/-- Condition (D) on $(0, \delta)$ as printed: $f \in C^2((0, \delta))$ and $f''(x) > 0$ for all
$x \in (0, \delta)$. -/
def OriginCondD (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Set.Ioo 0 δ) ∧
    ∀ x ∈ Set.Ioo 0 δ, 0 < iteratedDeriv 2 f x

@[simp]
theorem originCondD_iff {f : ℝ → ℝ} {δ : ℝ} :
    OriginCondD f δ ↔
      ContDiffOn ℝ 2 f (Set.Ioo 0 δ) ∧
        ∀ x ∈ Set.Ioo 0 δ, 0 < iteratedDeriv 2 f x := by rfl

/-- Condition (B) implies Condition (A). -/
theorem originCondB_imp_originCondA {f : ℝ → ℝ} {δ : ℝ} (hB : OriginCondB f δ) :
    OriginCondA f δ :=
  hB.1

private lemma differentiableOn_deriv_of_contDiffOn_two {f : ℝ → ℝ} {δ : ℝ}
    (hc2 : ContDiffOn ℝ 2 f (Set.Ioo 0 δ)) :
    DifferentiableOn ℝ (deriv f) (Set.Ioo 0 δ) := by
  have hd_within : DifferentiableOn ℝ (iteratedDerivWithin 1 f (Set.Ioo 0 δ)) (Set.Ioo 0 δ) :=
    hc2.differentiableOn_iteratedDerivWithin (by norm_num) isOpen_Ioo.uniqueDiffOn
  refine hd_within.congr fun x hx ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
    ((hc2.of_le one_le_two).contDiffAt (isOpen_Ioo.mem_nhds hx)) hx, iteratedDeriv_one]

/-- Under the standing assumptions $\delta > 0$, $f$ continuous on $[0, \delta)$, and $f(0) = 0$,
Condition (C) implies Condition (B) (with limit $\lim_{x \to 0^+} f(x)/f'(x) = 0$). -/
theorem originCondC_imp_originCondB {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf_cont : ContinuousOn f (Set.Ico 0 δ)) (hf0 : f 0 = 0) (hC : OriginCondC f δ) :
    OriginCondB f δ := by
  obtain ⟨hc2, hpos⟩ := hC
  refine ⟨fun x hx ↦ (hpos x hx).1, 0, ?_⟩
  have hdf_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo 0 δ) :=
    differentiableOn_deriv_of_contDiffOn_two hc2
  have hdf_mono : MonotoneOn (deriv f) (Set.Ioo 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 δ) hdf_diff.continuousOn
      (hdf_diff.mono interior_subset) fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    have h2 := (hpos x hx).2
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 δ) :=
    (hc2.of_le one_le_two).differentiableOn_one
  have hid0 : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    continuous_id'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hid0 ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
    have hf_Icc : ContinuousOn f (Set.Icc 0 x) :=
      hf_cont.mono fun y hy ↦ ⟨hy.1, lt_of_le_of_lt hy.2 hx.2⟩
    obtain ⟨c, hc, hmvt⟩ := exists_deriv_eq_slope f hx.1 hf_Icc
      (hf_diff.mono fun y hy ↦ ⟨hy.1, lt_trans hy.2 hx.2⟩)
    rw [hf0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hx.1)] at hmvt
    have hc_in : c ∈ Set.Ioo 0 δ := ⟨hc.1, lt_trans hc.2 hx.2⟩
    exact div_nonneg (by rw [← hmvt]; exact mul_nonneg (hpos c hc_in).1.le hx.1.le)
      (hpos x hx).1.le
  · filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
    have hf_Icc : ContinuousOn f (Set.Icc 0 x) :=
      hf_cont.mono fun y hy ↦ ⟨hy.1, lt_of_le_of_lt hy.2 hx.2⟩
    obtain ⟨c, hc, hmvt⟩ := exists_deriv_eq_slope f hx.1 hf_Icc
      (hf_diff.mono fun y hy ↦ ⟨hy.1, lt_trans hy.2 hx.2⟩)
    rw [hf0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hx.1)] at hmvt
    have hc_in : c ∈ Set.Ioo 0 δ := ⟨hc.1, lt_trans hc.2 hx.2⟩
    have hle_d : deriv f c ≤ deriv f x := hdf_mono hc_in hx hc.2.le
    rw [← hmvt, div_le_iff₀ (hpos x hx).1, mul_comm x]
    exact mul_le_mul_of_nonneg_right hle_d hx.1.le

/-- Machine-checked counterexample to the literal printed implication `(D) ⇒ (C)` without a
positivity assumption on $f$ or $f'$: $f(x) = x^2 - x$ on $\delta = 1/2$ satisfies all Section 4
standing assumptions ($f \in C^\infty$, $f(0) = 0$, $f'(x) \neq 0$ on $(-1/2, 1/2)$) and
`OriginCondD f (1/2)` ($f''(x) = 2 > 0$), yet $f'(x) = 2x - 1 < 0$ violates `OriginCondC`. -/
theorem not_originCondD_imp_originCondC :
    ∃ (δ : ℝ) (f : ℝ → ℝ),
      0 < δ ∧
      ContinuousOn f (Set.Ioo (-δ) δ) ∧
      f 0 = 0 ∧
      ContDiffOn ℝ 1 f (Set.Ioo (-δ) δ \ {0}) ∧
      (∀ x ∈ Set.Ioo (-δ) δ, deriv f x ≠ 0) ∧
      OriginCondD f δ ∧
      ¬ OriginCondC f δ := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 - x
  have hdf : deriv f = fun x ↦ 2 * x - 1 := by
    ext x
    have hd : deriv (fun y : ℝ ↦ y ^ 2 - y) x = (2 : ℝ) * x ^ (2 - 1) - 1 :=
      ((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).deriv
    change deriv (fun y : ℝ ↦ y ^ 2 - y) x = 2 * x - 1
    rw [hd]
    ring
  have hd2f : iteratedDeriv 2 f = fun _ ↦ 2 := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdf]
    have hd : deriv (fun y : ℝ ↦ 2 * y - 1) x = 2 * 1 - 0 :=
      (((hasDerivAt_id x).const_mul 2).sub (hasDerivAt_const x (1 : ℝ))).deriv
    rw [hd]
    ring
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := (contDiff_id.pow 2).sub contDiff_id
  refine ⟨1 / 2, f, by norm_num, hf_smooth.continuous.continuousOn,
    by simp [f], (hf_smooth.of_le (by simp)).contDiffOn, ?_, ?_, ?_⟩
  · intro x hx
    rw [hdf]
    linarith [hx.2]
  · refine ⟨(hf_smooth.of_le (by simp)).contDiffOn, fun x _ ↦ ?_⟩
    rw [hd2f]
    norm_num
  · intro hC
    have hpos := (hC.2 (1 / 4) ⟨by norm_num, by norm_num⟩).1
    rw [hdf] at hpos
    linarith

/-- Sharp repaired implication `(D) ⇒ (C)`: when $f$ is continuous on $[0, \delta)$ with
$f(0) = 0$ and $f(x) > 0$ on $(0, \delta)$, `OriginCondD f δ` implies `OriginCondC f δ`. -/
theorem originCondD_imp_originCondC_of_pos {f : ℝ → ℝ} {δ : ℝ}
    (hf_cont : ContinuousOn f (Set.Ico 0 δ)) (hf0 : f 0 = 0)
    (hf_pos : ∀ x ∈ Set.Ioo 0 δ, 0 < f x) (hD : OriginCondD f δ) :
    OriginCondC f δ := by
  obtain ⟨hc2, hd2_pos⟩ := hD
  refine ⟨hc2, fun x hx ↦ ⟨?_, (hd2_pos x hx).le⟩⟩
  have hdf_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo 0 δ) :=
    differentiableOn_deriv_of_contDiffOn_two hc2
  have hdf_strict : StrictMonoOn (deriv f) (Set.Ioo 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 δ) hdf_diff.continuousOn fun y hy ↦ ?_
    rw [interior_Ioo] at hy
    have h2 := hd2_pos y hy
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 δ) :=
    (hc2.of_le one_le_two).differentiableOn_one
  have hf_Icc : ContinuousOn f (Set.Icc 0 x) :=
    hf_cont.mono fun y hy ↦ ⟨hy.1, lt_of_le_of_lt hy.2 hx.2⟩
  obtain ⟨c, hc, hmvt⟩ := exists_deriv_eq_slope f hx.1 hf_Icc
    (hf_diff.mono fun y hy ↦ ⟨hy.1, lt_trans hy.2 hx.2⟩)
  rw [hf0, sub_zero, sub_zero] at hmvt
  have hdc_pos : 0 < deriv f c := by
    rw [hmvt]
    exact div_pos (hf_pos x hx) hx.1
  exact lt_trans hdc_pos (hdf_strict ⟨hc.1, lt_trans hc.2 hx.2⟩ hx hc.2)

/-- For $\alpha > 0$ and $0 < \delta \le (\alpha / (\alpha + 1))^{1/\alpha}$, the flat model
`flatModel α` satisfies both `OriginCondD` and `OriginCondC` on $(0, \delta)$. -/
theorem originCondD_flatModel {α δ : ℝ} (hα : 0 < α) (_hδ_pos : 0 < δ)
    (hδ_le : δ ≤ (α / (α + 1)) ^ (1 / α)) :
    OriginCondD (flatModel α) δ ∧ OriginCondC (flatModel α) δ := by
  have hc2 : ContDiffOn ℝ 2 (flatModel α) (Set.Ioo 0 δ) := by
    have hc2_expr : ContDiffOn ℝ 2 (fun y : ℝ ↦ Real.exp (-(y ^ (-α)))) (Set.Ioo 0 δ) :=
      ((contDiffOn_id.rpow_const_of_ne fun y (hy : y ∈ Set.Ioo 0 δ) ↦ ne_of_gt hy.1).neg).exp
    exact hc2_expr.congr fun y hy ↦ by simp [flatModel, ne_of_gt hy.1, abs_of_pos hy.1]
  have hD : OriginCondD (flatModel α) δ := by
    refine ⟨hc2, fun x hx ↦ ?_⟩
    have hderiv_eq : deriv (flatModel α) =ᶠ[𝓝 x]
        fun y ↦ α * y ^ (-α - 1) * Real.exp (-(y ^ (-α))) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (hasDerivAt_flatModel_pos hy.1).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv_eq]
    have hd1 : HasDerivAt (fun y : ℝ ↦ α * y ^ (-α - 1))
        (α * ((-α - 1) * x ^ (-α - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (p := -α - 1) (Or.inl (ne_of_gt hx.1))).const_mul α
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ (-α))))
        (Real.exp (-(x ^ (-α))) * (α * x ^ (-α - 1))) x := by
      have hr := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl (ne_of_gt hx.1))).neg
      exact (hr.congr_deriv (by ring)).exp
    have hd_prod : deriv (fun y : ℝ ↦ α * y ^ (-α - 1) * Real.exp (-(y ^ (-α)))) x =
        α * ((-α - 1) * x ^ (-α - 1 - 1)) * Real.exp (-(x ^ (-α))) +
          α * x ^ (-α - 1) * (Real.exp (-(x ^ (-α))) * (α * x ^ (-α - 1))) :=
      (hd1.mul hd2).deriv
    rw [hd_prod]
    have hpow1 : x ^ (-α - 1 - 1) = x ^ (-2 * α - 2) * x ^ α := by
      rw [← Real.rpow_add hx.1]
      congr 1; ring
    have hpow2 : x ^ (-α - 1) * x ^ (-α - 1) = x ^ (-2 * α - 2) := by
      rw [← Real.rpow_add hx.1]
      congr 1; ring
    have hfac : α * ((-α - 1) * x ^ (-α - 1 - 1)) * Real.exp (-(x ^ (-α))) +
        α * x ^ (-α - 1) * (Real.exp (-(x ^ (-α))) * (α * x ^ (-α - 1))) =
        α * Real.exp (-(x ^ (-α))) * x ^ (-2 * α - 2) * (α - (α + 1) * x ^ α) := by
      calc
        α * ((-α - 1) * x ^ (-α - 1 - 1)) * Real.exp (-(x ^ (-α))) +
            α * x ^ (-α - 1) * (Real.exp (-(x ^ (-α))) * (α * x ^ (-α - 1)))
          = α * ((-α - 1) * (x ^ (-2 * α - 2) * x ^ α)) * Real.exp (-(x ^ (-α))) +
              α * α * (x ^ (-α - 1) * x ^ (-α - 1)) * Real.exp (-(x ^ (-α))) := by
              rw [hpow1]; ring
        _ = α * Real.exp (-(x ^ (-α))) * x ^ (-2 * α - 2) * (α - (α + 1) * x ^ α) := by
              rw [hpow2]; ring
    rw [hfac]
    have hxα_lt : x ^ α < α / (α + 1) := by
      have hlt_δ : x < (α / (α + 1)) ^ (1 / α) := lt_of_lt_of_le hx.2 hδ_le
      have h1 := Real.rpow_lt_rpow hx.1.le hlt_δ hα
      have hdiv_pos : 0 < α / (α + 1) := by positivity
      rw [← Real.rpow_mul hdiv_pos.le, one_div_mul_cancel (ne_of_gt hα), Real.rpow_one] at h1
      exact h1
    have hsub_pos : 0 < α - (α + 1) * x ^ α := by
      have hlt_mul : (α + 1) * x ^ α < α := by
        rwa [mul_comm, ← lt_div_iff₀ (by positivity : 0 < α + 1)]
      linarith
    have hp1 : 0 < α * Real.exp (-(x ^ (-α))) * x ^ (-2 * α - 2) :=
      mul_pos (mul_pos hα (Real.exp_pos _)) (Real.rpow_pos_of_pos hx.1 _)
    exact mul_pos hp1 hsub_pos
  refine ⟨hD, originCondD_imp_originCondC_of_pos (continuous_flatModel hα).continuousOn
    (flatModel_zero α) ?_ hD⟩
  intro x hx
  have hfm : flatModel α x = Real.exp (-(x ^ (-α))) := by
    simp [flatModel_def, ne_of_gt hx.1, abs_of_pos hx.1]
  rw [hfm]
  exact Real.exp_pos _

/-! ### Reverse-implication separation examples -/

/-- Separation `(A) ⇏ (B)`: there exists $f : \mathbb{R} \to \mathbb{R}$ continuous on
$(-1, 1)$ with $f(0) = 0$ and $C^1$ on $(-1, 1) \setminus \{0\}$ such that `OriginCondA f 1`
holds ($f'(x) > 0$ on $(0, 1)$), yet `OriginCondB f 1` fails ($\lim_{x \to 0^+} f(x)/f'(x)$
does not exist). -/
theorem exists_originCondA_not_originCondB :
    ∃ f : ℝ → ℝ,
      ContinuousOn f (Set.Ioo (-1) 1) ∧
      f 0 = 0 ∧
      ContDiffOn ℝ 1 f (Set.Ioo (-1) 1 \ {0}) ∧
      OriginCondA f 1 ∧
      ¬ OriginCondB f 1 := by
  let N : ℝ → ℝ := fun t ↦ 2 + Real.cos (Real.log t) - Real.sin (Real.log t)
  let g : ℝ → ℝ := fun t ↦ -t + N t / (2 * t)
  let f : ℝ → ℝ := fun x ↦
    if x = 0 then 0 else (if 0 < x then 1 else -1) * Real.exp (-g (|x|))
  have hN_ge : ∀ t : ℝ, 1 / 2 ≤ N t := by
    intro t
    dsimp [N]
    have hsq : (Real.cos (Real.log t) - Real.sin (Real.log t)) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.log t),
        sq_nonneg (Real.cos (Real.log t) + Real.sin (Real.log t))]
    have habs : |Real.cos (Real.log t) - Real.sin (Real.log t)| ≤ 3 / 2 := by
      rw [← Real.sqrt_sq_eq_abs]
      calc
        Real.sqrt ((Real.cos (Real.log t) - Real.sin (Real.log t)) ^ 2)
          ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    linarith [(abs_le.mp habs).1]
  have hg_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt g (-1 - (1 + Real.cos (Real.log x)) / (x ^ 2)) x := by
    intro x hx
    have hN_deriv : HasDerivAt N
        ((-Real.sin (Real.log x) - Real.cos (Real.log x)) / x) x := by
      have hlog := Real.hasDerivAt_log (ne_of_gt hx)
      have hc := (Real.hasDerivAt_cos (Real.log x)).comp x hlog
      have hs := (Real.hasDerivAt_sin (Real.log x)).comp x hlog
      have hadd : HasDerivAt N
          (0 + -Real.sin (Real.log x) * x⁻¹ - Real.cos (Real.log x) * x⁻¹) x :=
        ((hasDerivAt_const x (2 : ℝ)).add hc).sub hs
      refine hadd.congr_deriv ?_
      field_simp [ne_of_gt hx]
      ring
    have h2x : HasDerivAt (fun y : ℝ ↦ 2 * y) (2 * 1) x := (hasDerivAt_id x).const_mul 2
    have hdiv := hN_deriv.div h2x (ne_of_gt (mul_pos two_pos hx))
    have htot : HasDerivAt g
        (-1 + (((-Real.sin (Real.log x) - Real.cos (Real.log x)) / x * (2 * x) -
          N x * (2 * 1)) / (2 * x) ^ 2)) x :=
      (hasDerivAt_id x).neg.add hdiv
    refine htot.congr_deriv ?_
    dsimp [N]
    field_simp [ne_of_gt hx]
    ring
  have hf_deriv_pos : ∀ x : ℝ, 0 < x →
      HasDerivAt f ((1 + (1 + Real.cos (Real.log x)) / (x ^ 2)) * Real.exp (-g x)) x := by
    intro x hx
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-g y))
        (Real.exp (-g x) * -(-1 - (1 + Real.cos (Real.log x)) / (x ^ 2))) x :=
      (hg_deriv x hx).neg.exp
    have heq_ev : f =ᶠ[𝓝 x] fun y ↦ Real.exp (-g y) := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      simp [f, ne_of_gt hy, hy, abs_of_pos hy]
    refine (hexp.congr_of_eventuallyEq heq_ev).congr_deriv ?_
    ring
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx0 : x₀ = 0
    · subst hx0
      rw [Metric.continuousAt_iff]
      intro ε hε
      let M : ℝ := -Real.log (min (ε / 2) (1 / 2)) + 2
      have hM_pos : 0 < M := by
        have hp : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
        have hlt1 : min (ε / 2) (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        have := Real.log_neg hp hlt1
        dsimp [M]; linarith
      let δ : ℝ := min 1 (1 / (4 * M))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
      refine ⟨δ, hδ_pos, fun x hxd ↦ ?_⟩
      by_cases hx : x = 0
      · simp [f, hx, hε]
      · have habs_pos : 0 < |x| := abs_pos.mpr hx
        rw [Real.dist_eq, sub_zero] at hxd
        have habs_lt1 : |x| < 1 := lt_of_lt_of_le hxd (min_le_left _ _)
        have habs_ltM : |x| < 1 / (4 * M) := lt_of_lt_of_le hxd (min_le_right _ _)
        have hg_gt : M - 1 < g (|x|) := by
          have h1 : M < 1 / (4 * |x|) := by
            rw [lt_div_iff₀ (by positivity)]
            have := (lt_div_iff₀ (by positivity : 0 < 4 * M)).mp habs_ltM
            linarith
          have h2 : 1 / (4 * |x|) ≤ N (|x|) / (2 * |x|) := by
            have := hN_ge (|x|)
            calc
              1 / (4 * |x|) = (1 / 2) / (2 * |x|) := by ring
              _ ≤ N (|x|) / (2 * |x|) :=
                  div_le_div_of_nonneg_right this (by positivity)
          dsimp [g]
          linarith
        have hexp_lt : Real.exp (-g (|x|)) < ε := by
          have hp : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
          have hneg_lt : -g (|x|) < Real.log (min (ε / 2) (1 / 2)) := by
            dsimp [M] at hg_gt
            linarith
          calc
            Real.exp (-g (|x|)) < Real.exp (Real.log (min (ε / 2) (1 / 2))) :=
              Real.exp_lt_exp.mpr hneg_lt
            _ = min (ε / 2) (1 / 2) := Real.exp_log hp
            _ ≤ ε / 2 := min_le_left _ _
            _ < ε := half_lt_self hε
        have hsgn_abs : |if 0 < x then (1 : ℝ) else -1| = 1 := by
          split_ifs <;> norm_num
        simp only [f, hx, ↓reduceIte, Real.dist_eq, sub_zero, abs_mul, hsgn_abs, one_mul,
          abs_of_pos (Real.exp_pos _)]
        exact hexp_lt
    · rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · have hc_neg : ContinuousAt (fun x : ℝ ↦ -Real.exp (-g (-x))) x₀ := by
          have hnx : 0 < -x₀ := neg_pos.mpr hlt
          have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (-x)) x₀ :=
            (Real.continuousAt_log (ne_of_gt hnx)).comp continuousAt_neg
          have hN_c : ContinuousAt (fun x : ℝ ↦ N (-x)) x₀ :=
            (continuousAt_const.add (Real.continuous_cos.continuousAt.comp hlog)).sub
              (Real.continuous_sin.continuousAt.comp hlog)
          have hg_c : ContinuousAt (fun x : ℝ ↦ g (-x)) x₀ :=
            continuousAt_neg.neg.add (hN_c.div (continuousAt_const.mul continuousAt_neg)
              (by positivity))
          exact (Real.continuous_exp.continuousAt.comp hg_c.neg).neg
        refine hc_neg.congr ?_
        filter_upwards [Iio_mem_nhds hlt] with x hx
        have hnot_pos : ¬ 0 < x := not_lt.mpr hx.le
        simp [f, ne_of_lt hx, hnot_pos, abs_of_neg hx]
      · exact (hf_deriv_pos x₀ hgt).continuousAt
  have hc1_off : ContDiffOn ℝ 1 f (Set.Ioo (-1) 1 \ {0}) := by
    intro x hx
    rcases lt_or_gt_of_ne hx.2 with hlt | hgt
    · have hc_neg : ContDiffOn ℝ 1 (fun y : ℝ ↦ -Real.exp (-g (-y))) (Set.Iio 0) := by
        have hlog : ContDiffOn ℝ 1 (fun y : ℝ ↦ Real.log (-y)) (Set.Iio 0) :=
          contDiffOn_id.neg.log fun y hy ↦ ne_of_gt (neg_pos.mpr hy)
        have hN_cd : ContDiffOn ℝ 1 (fun y : ℝ ↦ N (-y)) (Set.Iio 0) :=
          (contDiffOn_const.add hlog.cos).sub hlog.sin
        have hg_cd : ContDiffOn ℝ 1 (fun y : ℝ ↦ g (-y)) (Set.Iio 0) :=
          contDiffOn_id.neg.neg.add (hN_cd.div (contDiffOn_const.mul contDiffOn_id.neg)
            fun y hy ↦ ne_of_gt (mul_pos two_pos (neg_pos.mpr hy)))
        exact hg_cd.neg.exp.neg
      have heq_neg : Set.EqOn (fun y : ℝ ↦ -Real.exp (-g (-y))) f (Set.Iio 0) := by
        intro y hy
        have hnp : ¬ 0 < y := not_lt.mpr hy.le
        simp [f, ne_of_lt hy, hnp, abs_of_neg hy]
      exact ((hc_neg.congr heq_neg.symm).contDiffAt (Iio_mem_nhds hlt)).contDiffWithinAt
    · have hc_pos : ContDiffOn ℝ 1 (fun y : ℝ ↦ Real.exp (-g y)) (Set.Ioi 0) := by
        have hlog : ContDiffOn ℝ 1 Real.log (Set.Ioi 0) :=
          contDiffOn_id.log fun y hy ↦ ne_of_gt hy
        have hN_cd : ContDiffOn ℝ 1 N (Set.Ioi 0) :=
          (contDiffOn_const.add hlog.cos).sub hlog.sin
        have hg_cd : ContDiffOn ℝ 1 g (Set.Ioi 0) :=
          contDiffOn_id.neg.add (hN_cd.div (contDiffOn_const.mul contDiffOn_id)
            fun y hy ↦ ne_of_gt (mul_pos two_pos hy))
        exact hg_cd.neg.exp
      have heq_pos : Set.EqOn (fun y : ℝ ↦ Real.exp (-g y)) f (Set.Ioi 0) := by
        intro y (hy : 0 < y)
        simp [f, ne_of_gt hy, hy, abs_of_pos hy]
      exact ((hc_pos.congr heq_pos.symm).contDiffAt (Ioi_mem_nhds hgt)).contDiffWithinAt
  have hcondA : OriginCondA f 1 := by
    intro x hx
    rw [(hf_deriv_pos x hx.1).deriv]
    have hcos_ge : 0 ≤ 1 + Real.cos (Real.log x) := by
      linarith [Real.neg_one_le_cos (Real.log x)]
    have hfactor_pos : 0 < 1 + (1 + Real.cos (Real.log x)) / (x ^ 2) := by
      have : 0 ≤ (1 + Real.cos (Real.log x)) / (x ^ 2) :=
        div_nonneg hcos_ge (sq_nonneg x)
      linarith
    exact mul_pos hfactor_pos (Real.exp_pos _)
  refine ⟨f, hf_cont.continuousOn, by simp [f], hc1_off, hcondA, ?_⟩
  rintro ⟨-, L, hL⟩
  let xseq : ℕ → ℝ := fun k ↦ Real.exp (-((2 * (k : ℝ) + 1) * Real.pi))
  let yseq : ℕ → ℝ := fun k ↦ Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * Real.pi))
  have hx_tend : Tendsto xseq atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Real.tendsto_exp_atBot.comp ?_, Eventually.of_forall fun _ ↦ Real.exp_pos _⟩
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi) + Real.pi) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).atTop_add tendsto_const_nhds
    exact Filter.tendsto_neg_atTop_atBot.comp (h1.congr fun _ ↦ by ring)
  have hy_tend : Tendsto yseq atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Real.tendsto_exp_atBot.comp ?_, Eventually.of_forall fun _ ↦ Real.exp_pos _⟩
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi) + 2 * Real.pi) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).atTop_add tendsto_const_nhds
    exact Filter.tendsto_neg_atTop_atBot.comp (h1.congr fun _ ↦ by push_cast; ring)
  have hx_val : ∀ k : ℕ, f (xseq k) / deriv f (xseq k) = 1 := by
    intro k
    have hpos : 0 < xseq k := Real.exp_pos _
    rw [(hf_deriv_pos (xseq k) hpos).deriv]
    simp only [f, ne_of_gt hpos, ↓reduceIte, hpos, one_mul, abs_of_pos hpos]
    have hcos : Real.cos (Real.log (xseq k)) = -1 := by
      dsimp [xseq]
      rw [Real.log_exp, Real.cos_neg]
      have : (2 * (k : ℝ) + 1) * Real.pi = Real.pi + (k : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    rw [hcos]
    have hexp_ne : Real.exp (-g (xseq k)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp [hexp_ne]
    ring
  have hy_lim0 : Tendsto (fun k : ℕ ↦ f (yseq k) / deriv f (yseq k)) atTop (𝓝 0) := by
    have hcongr : ∀ k : ℕ, f (yseq k) / deriv f (yseq k) = 1 / (1 + 2 / (yseq k) ^ 2) := by
      intro k
      have hpos : 0 < yseq k := Real.exp_pos _
      rw [(hf_deriv_pos (yseq k) hpos).deriv]
      simp only [f, ne_of_gt hpos, ↓reduceIte, hpos, one_mul, abs_of_pos hpos]
      have hcos : Real.cos (Real.log (yseq k)) = 1 := by
        dsimp [yseq]
        rw [Real.log_exp, Real.cos_neg]
        have : 2 * ((k + 1 : ℕ) : ℝ) * Real.pi = 0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
          ring
        rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
      rw [hcos]
      have hexp_ne : Real.exp (-g (yseq k)) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hden_pos : 0 < 1 + (1 + 1) / (yseq k) ^ 2 := by positivity
      field_simp [hexp_ne, ne_of_gt hden_pos]
      ring
    simp_rw [hcongr]
    have hy0 : Tendsto yseq atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hy_tend
    have hrat : Tendsto (fun k : ℕ ↦ (yseq k) ^ 2 / ((yseq k) ^ 2 + 2)) atTop (𝓝 0) := by
      have hfn : Tendsto (fun k : ℕ ↦ (yseq k) ^ 2 / ((yseq k) ^ 2 + 2)) atTop
          (𝓝 ((0 : ℝ) ^ 2 / ((0 : ℝ) ^ 2 + 2))) :=
        (hy0.pow 2).div ((hy0.pow 2).add tendsto_const_nhds) (by norm_num)
      simpa using hfn
    refine hrat.congr fun k ↦ ?_
    have hy_ne : yseq k ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hden_ne : (yseq k) ^ 2 + 2 ≠ 0 := by positivity
    field_simp [hy_ne, hden_ne]
  have hx_lim1 : Tendsto ((fun x : ℝ ↦ f x / deriv f x) ∘ xseq) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun k ↦ (hx_val k).symm
  have hL1 : L = 1 := tendsto_nhds_unique (hL.comp hx_tend) hx_lim1
  have hL0 : L = 0 := tendsto_nhds_unique (hL.comp hy_tend) hy_lim0
  linarith

/-- Separation `(B) ⇏ (C)`: the function $f(x) = e^{-1/|x|}(1 + \sin^2(1/|x|))$ ($f(0) = 0$)
satisfies all Section 4 standing assumptions and `OriginCondB f 1`, yet fails `OriginCondC f δ`
on every interval $(0, \delta)$ ($\delta > 0$) because $f''$ takes strictly negative values
arbitrarily close to $0^+$. -/
theorem exists_originCondB_not_originCondC :
    ∃ f : ℝ → ℝ,
      Continuous f ∧
      f 0 = 0 ∧
      ContDiffOn ℝ 2 f ({0}ᶜ) ∧
      OriginCondB f 1 ∧
      ∀ δ > 0, ¬ OriginCondC f δ := by
  let F : ℝ → ℝ := fun u ↦ Real.exp (-u) * (1 + (Real.sin u) ^ 2)
  let F1 : ℝ → ℝ := fun u ↦ Real.exp (-u) * (-1 - (Real.sin u) ^ 2 + 2 * Real.sin u * Real.cos u)
  let F2 : ℝ → ℝ := fun u ↦ Real.exp (-u) *
    (1 + (Real.sin u) ^ 2 - 4 * Real.sin u * Real.cos u +
      2 * ((Real.cos u) ^ 2 - (Real.sin u) ^ 2))
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else F (|x|⁻¹)
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (F1 u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + (Real.sin t) ^ 2) (2 * Real.sin u * Real.cos u) u := by
      have hs := (Real.hasDerivAt_sin u).pow 2
      have hc := (hasDerivAt_const u (1 : ℝ)).add hs
      convert hc using 1
      ring
    convert h1.mul h2 using 1
    dsimp [F, F1]
    ring
  have hF1_deriv : ∀ u : ℝ, HasDerivAt F1 (F2 u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    have h2 : HasDerivAt (fun t : ℝ ↦ -1 - (Real.sin t) ^ 2 + 2 * Real.sin t * Real.cos t)
        (-(2 * Real.sin u * Real.cos u) +
          2 * ((Real.cos u) ^ 2 - (Real.sin u) ^ 2)) u := by
      have hs2 := (Real.hasDerivAt_sin u).pow 2
      have hsc := ((Real.hasDerivAt_sin u).const_mul 2).mul (Real.hasDerivAt_cos u)
      have htot := ((hasDerivAt_const u (-1 : ℝ)).sub hs2).add hsc
      convert htot using 1
      ring
    convert h1.mul h2 using 1
    dsimp [F1, F2]
    ring
  have htrig_pos : ∀ u : ℝ, 1 / 5 ≤ 1 + (Real.sin u) ^ 2 - 2 * Real.sin u * Real.cos u := by
    intro u
    nlinarith [Real.sin_sq_add_cos_sq u,
      sq_nonneg (2 * Real.cos u - (5 / 2) * Real.sin u), sq_nonneg (Real.sin u)]
  have hf_deriv_pos : ∀ x : ℝ, 0 < x →
      HasDerivAt f (-(x ^ 2)⁻¹ * F1 (x⁻¹)) x := by
    intro x hx
    have hd_comp := (hF_deriv x⁻¹).comp x (hasDerivAt_inv (ne_of_gt hx))
    have heq_ev : f =ᶠ[𝓝 x] fun y ↦ F y⁻¹ := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [f, ne_of_gt hy, abs_of_pos hy]
    refine (hd_comp.congr_of_eventuallyEq heq_ev).congr_deriv ?_
    ring
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx0 : x₀ = 0
    · subst hx0
      have h0 : Tendsto (fun x : ℝ ↦ 2 * flatModel 1 x) (𝓝 0) (𝓝 0) := by
        have hc0 : ContinuousAt (fun x : ℝ ↦ 2 * flatModel 1 x) 0 :=
          continuousAt_const.mul (continuous_flatModel zero_lt_one).continuousAt
        simpa using hc0.tendsto
      have hsqz : Tendsto f (𝓝 0) (𝓝 0) := by
        refine squeeze_zero_norm (fun x ↦ ?_) h0
        by_cases hx : x = 0
        · simp [f, hx]
        · simp only [f, F, flatModel_def, hx, ↓reduceIte, Real.rpow_neg_one, Real.norm_eq_abs,
            abs_mul, abs_of_pos (Real.exp_pos _)]
          have h12 : |1 + (Real.sin |x|⁻¹) ^ 2| ≤ 2 := by
            rw [abs_of_pos (by positivity)]
            nlinarith [Real.sin_sq_le_one |x|⁻¹]
          linarith [mul_le_mul_of_nonneg_left h12 (Real.exp_pos (-|x|⁻¹)).le]
      simpa [ContinuousAt, f] using hsqz
    · have hc_off : ContinuousAt (fun x : ℝ ↦ F |x|⁻¹) x₀ := by
        have hF_c : Continuous F :=
          (Real.continuous_exp.comp continuous_neg).mul
            (continuous_const.add (Real.continuous_sin.pow 2))
        exact hF_c.continuousAt.comp (continuous_abs.continuousAt.inv₀ (abs_ne_zero.mpr hx0))
      refine hc_off.congr ?_
      filter_upwards [compl_singleton_mem_nhds hx0] with x hx
      rw [mem_compl_singleton_iff] at hx
      simp [f, hx]
  have hc2_off : ContDiffOn ℝ 2 f ({0}ᶜ) := by
    have hF_c2 : ContDiff ℝ 2 F :=
      contDiff_id.neg.exp.mul (contDiff_const.add (contDiff_id.sin.pow 2))
    intro x hx
    rw [mem_compl_singleton_iff] at hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hc_neg : ContDiffOn ℝ 2 (fun y : ℝ ↦ F ((-y)⁻¹)) (Set.Iio 0) :=
        hF_c2.comp_contDiffOn (contDiffOn_id.neg.inv fun y hy ↦ ne_of_gt (neg_pos.mpr hy))
      exact ((hc_neg.congr fun y hy ↦ by simp [f, ne_of_lt hy, abs_of_neg hy]).contDiffAt
        (Iio_mem_nhds hlt)).contDiffWithinAt
    · have hc_pos : ContDiffOn ℝ 2 (fun y : ℝ ↦ F y⁻¹) (Set.Ioi 0) :=
        hF_c2.comp_contDiffOn (contDiffOn_id.inv fun y hy ↦ ne_of_gt hy)
      exact ((hc_pos.congr fun y hy ↦ by simp [f, ne_of_gt hy, abs_of_pos hy]).contDiffAt
        (Ioi_mem_nhds hgt)).contDiffWithinAt
  have hcondB : OriginCondB f 1 := by
    refine ⟨?_, 0, ?_⟩
    · intro x hx
      rw [(hf_deriv_pos x hx.1).deriv]
      dsimp [F1]
      have hrew : -(x ^ 2)⁻¹ *
          (Real.exp (-x⁻¹) * (-1 - (Real.sin x⁻¹) ^ 2 + 2 * Real.sin x⁻¹ * Real.cos x⁻¹)) =
          (x ^ 2)⁻¹ * Real.exp (-x⁻¹) *
            (1 + (Real.sin x⁻¹) ^ 2 - 2 * Real.sin x⁻¹ * Real.cos x⁻¹) := by ring
      rw [hrew]
      have hx_pos : 0 < x := hx.1
      have hp1 : 0 < (x ^ 2)⁻¹ * Real.exp (-x⁻¹) :=
        mul_pos (inv_pos.mpr (pow_pos hx_pos 2)) (Real.exp_pos _)
      have hp2 : 0 < 1 + (Real.sin x⁻¹) ^ 2 - 2 * Real.sin x⁻¹ * Real.cos x⁻¹ :=
        lt_of_lt_of_le (by norm_num) (htrig_pos x⁻¹)
      exact mul_pos hp1 hp2
    · have hup : Tendsto (fun x : ℝ ↦ 10 * x ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hc0 : ContinuousAt (fun x : ℝ ↦ 10 * x ^ 2) 0 :=
          continuousAt_const.mul ((continuous_id'.pow 2).continuousAt)
        simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        rw [(hf_deriv_pos x hx).deriv]
        simp only [f, F, F1, ne_of_gt hx, ↓reduceIte, abs_of_pos hx]
        have hpos_d : 0 < -(x ^ 2)⁻¹ *
            (Real.exp (-x⁻¹) * (-1 - (Real.sin x⁻¹) ^ 2 + 2 * Real.sin x⁻¹ * Real.cos x⁻¹)) := by
          have : -(x ^ 2)⁻¹ *
              (Real.exp (-x⁻¹) * (-1 - (Real.sin x⁻¹) ^ 2 + 2 * Real.sin x⁻¹ * Real.cos x⁻¹)) =
              (x ^ 2)⁻¹ * Real.exp (-x⁻¹) *
                (1 + (Real.sin x⁻¹) ^ 2 - 2 * Real.sin x⁻¹ * Real.cos x⁻¹) := by ring
          rw [this]
          exact mul_pos (by positivity) (lt_of_lt_of_le (by norm_num) (htrig_pos x⁻¹))
        exact div_nonneg (by positivity) hpos_d.le
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        rw [(hf_deriv_pos x hx).deriv]
        simp only [f, F, F1, ne_of_gt hx, ↓reduceIte, abs_of_pos hx]
        set D := 1 + (Real.sin x⁻¹) ^ 2 - 2 * Real.sin x⁻¹ * Real.cos x⁻¹
        have hD_ge : 1 / 5 ≤ D := htrig_pos x⁻¹
        have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) hD_ge
        have hexp_ne : Real.exp (-x⁻¹) ≠ 0 := ne_of_gt (Real.exp_pos _)
        have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hx)
        have hquot_eq : Real.exp (-x⁻¹) * (1 + (Real.sin x⁻¹) ^ 2) /
            (-(x ^ 2)⁻¹ *
              (Real.exp (-x⁻¹) * (-1 - (Real.sin x⁻¹) ^ 2 + 2 * Real.sin x⁻¹ * Real.cos x⁻¹))) =
            x ^ 2 * ((1 + (Real.sin x⁻¹) ^ 2) / D) := by
          have hrew : -1 - (Real.sin x⁻¹) ^ 2 + 2 * Real.sin x⁻¹ * Real.cos x⁻¹ = -D := by
            dsimp [D]; ring
          rw [hrew]
          field_simp [hexp_ne, hx2_ne, ne_of_gt hD_pos]
        rw [hquot_eq]
        have hnum_le : 1 + (Real.sin x⁻¹) ^ 2 ≤ 2 := by nlinarith [Real.sin_sq_le_one x⁻¹]
        have hfrac_le : (1 + (Real.sin x⁻¹) ^ 2) / D ≤ 10 := by
          rw [div_le_iff₀ hD_pos]
          linarith
        nlinarith [sq_nonneg x]
  refine ⟨f, hf_cont, by simp [f], hc2_off, hcondB, ?_⟩
  intro δ hδ hC
  let k : ℕ := Nat.ceil (1 / (δ * Real.pi)) + 1
  let u₀ : ℝ := (k : ℝ) * (2 * Real.pi) + Real.pi / 4
  have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
  let x₀ : ℝ := u₀⁻¹
  have hx₀_pos : 0 < x₀ := inv_pos.mpr hu₀_pos
  have hx₀_lt_δ : x₀ < δ := by
    dsimp [x₀]
    rw [inv_lt_comm₀ hu₀_pos hδ, ← one_div]
    have h1 : 1 / (δ * Real.pi) ≤ (Nat.ceil (1 / (δ * Real.pi)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / (δ * Real.pi)) : ℝ) + 1 = (k : ℝ) := by dsimp [k]; push_cast; rfl
    have h3 : 1 / δ < (k : ℝ) * Real.pi := by
      have : 1 / (δ * Real.pi) < (k : ℝ) := by linarith
      have hp := (div_lt_iff₀ (mul_pos hδ Real.pi_pos)).mp this
      rw [div_lt_iff₀ hδ]
      linarith
    have hpi_pos := Real.pi_pos
    have hk_pi : 0 < (k : ℝ) * Real.pi := mul_pos (by dsimp [k]; positivity) hpi_pos
    dsimp [u₀]
    have h2k : (k : ℝ) * (2 * Real.pi) = 2 * ((k : ℝ) * Real.pi) := by ring
    rw [h2k]
    linarith
  have hd2_x₀ : iteratedDeriv 2 f x₀ =
      2 * (x₀ ^ 3)⁻¹ * F1 u₀ + (x₀ ^ 4)⁻¹ * F2 u₀ := by
    have hev_d1 : deriv f =ᶠ[𝓝 x₀] fun y ↦ -(y ^ 2)⁻¹ * F1 y⁻¹ := by
      filter_upwards [Ioi_mem_nhds hx₀_pos] with y hy
      exact (hf_deriv_pos y hy).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_d1.deriv_eq]
    have hd_inv2 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)⁻¹) (2 * (x₀ ^ 3)⁻¹) x₀ := by
      have hp := (hasDerivAt_pow 2 x₀).inv (pow_ne_zero 2 (ne_of_gt hx₀_pos))
      convert hp.neg using 1
      field_simp [ne_of_gt hx₀_pos]
      ring
    have hd_F1 : HasDerivAt (fun y : ℝ ↦ F1 y⁻¹) (F2 x₀⁻¹ * -(x₀ ^ 2)⁻¹) x₀ :=
      (hF1_deriv x₀⁻¹).comp x₀ (hasDerivAt_inv (ne_of_gt hx₀_pos))
    have hd_prod : deriv (fun y : ℝ ↦ -(y ^ 2)⁻¹ * F1 y⁻¹) x₀ =
        2 * (x₀ ^ 3)⁻¹ * F1 x₀⁻¹ + -(x₀ ^ 2)⁻¹ * (F2 x₀⁻¹ * -(x₀ ^ 2)⁻¹) :=
      (hd_inv2.mul hd_F1).deriv
    rw [hd_prod]
    have hx₀_inv : x₀⁻¹ = u₀ := inv_inv u₀
    rw [hx₀_inv]
    field_simp [ne_of_gt hx₀_pos]
  have hsin_u₀ : Real.sin u₀ = Real.sqrt 2 / 2 := by
    dsimp [u₀]
    rw [add_comm, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_four]
  have hcos_u₀ : Real.cos u₀ = Real.sqrt 2 / 2 := by
    dsimp [u₀]
    rw [add_comm, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_four]
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hF1_neg : F1 u₀ < 0 := by
    dsimp [F1]
    rw [hsin_u₀, hcos_u₀]
    have hval : -1 - (Real.sqrt 2 / 2) ^ 2 + 2 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) =
        (-1 / 2 : ℝ) := by
      nlinarith [hsq2]
    rw [hval]
    nlinarith [Real.exp_pos (-u₀)]
  have hF2_neg : F2 u₀ < 0 := by
    dsimp [F2]
    rw [hsin_u₀, hcos_u₀]
    have hval : 1 + (Real.sqrt 2 / 2) ^ 2 - 4 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) +
        2 * ((Real.sqrt 2 / 2) ^ 2 - (Real.sqrt 2 / 2) ^ 2) = (-1 / 2 : ℝ) := by
      nlinarith [hsq2]
    rw [hval]
    nlinarith [Real.exp_pos (-u₀)]
  have hd2_neg : iteratedDeriv 2 f x₀ < 0 := by
    rw [hd2_x₀]
    have h1 : 2 * (x₀ ^ 3)⁻¹ * F1 u₀ < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hF1_neg
    have h2 : (x₀ ^ 4)⁻¹ * F2 u₀ < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hF2_neg
    linarith
  have hge := (hC.2 x₀ ⟨hx₀_pos, hx₀_lt_δ⟩).2
  linarith

/-- Separation `(C) ⇏ (D)`: the twice-integrated function
$f(x) = \int_0^x \int_0^t e^{-1/|s|} \sin^2(1/|s|)\,ds\,dt$ belongs to $C^2(\mathbb{R})$ with
$f(0) = 0$ and satisfies `OriginCondC f 1`, yet fails `OriginCondD f δ` on every $(0, \delta)$
($\delta > 0$) because $f''(x_k) = 0$ at $x_k = (\pi k)^{-1} \to 0^+$. -/
theorem exists_originCondC_not_originCondD :
    ∃ f : ℝ → ℝ,
      ContDiff ℝ 2 f ∧
      f 0 = 0 ∧
      OriginCondC f 1 ∧
      ∀ δ > 0, ¬ OriginCondD f δ := by
  let h : ℝ → ℝ := fun x ↦ if x = 0 then 0 else Real.exp (-|x|⁻¹) * (Real.sin |x|⁻¹) ^ 2
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx0 : x₀ = 0
    · subst hx0
      have h0 : Tendsto (flatModel 1) (𝓝 0) (𝓝 0) := by
        have hc0 : ContinuousAt (flatModel 1) 0 := (continuous_flatModel zero_lt_one).continuousAt
        simpa using hc0.tendsto
      have hsqz : Tendsto h (𝓝 0) (𝓝 0) := by
        refine squeeze_zero_norm (fun x ↦ ?_) h0
        by_cases hx : x = 0
        · simp [h, hx]
        · simp only [h, flatModel_def, hx, ↓reduceIte, Real.rpow_neg_one, Real.norm_eq_abs,
            abs_mul, abs_of_pos (Real.exp_pos _)]
          rw [abs_of_nonneg (sq_nonneg (Real.sin |x|⁻¹))]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.sin_sq_le_one |x|⁻¹)
      simpa [ContinuousAt, h] using hsqz
    · have hc_off : ContinuousAt (fun x : ℝ ↦ Real.exp (-|x|⁻¹) * (Real.sin |x|⁻¹) ^ 2) x₀ := by
        have hinv : ContinuousAt (fun x : ℝ ↦ |x|⁻¹) x₀ :=
          continuous_abs.continuousAt.inv₀ (abs_ne_zero.mpr hx0)
        exact (Real.continuous_exp.continuousAt.comp hinv.neg).mul
          ((Real.continuous_sin.continuousAt.comp hinv).pow 2)
      refine hc_off.congr ?_
      filter_upwards [compl_singleton_mem_nhds hx0] with x hx
      rw [mem_compl_singleton_iff] at hx
      simp [h, hx]
  let g : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, h t
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (h x) x := fun x ↦
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hh_cont.intervalIntegrable 0 x) (hh_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hh_cont.continuousAt).hasDerivAt
  have hg_c1 : ContDiff ℝ 1 g :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hg_deriv x).differentiableAt,
      by simpa [funext fun x ↦ (hg_deriv x).deriv] using hh_cont⟩
  let f : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (g x) x := fun x ↦
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hg_c1.continuous.intervalIntegrable 0 x)
      (hg_c1.continuous.stronglyMeasurableAtFilter volume (𝓝 x))
      hg_c1.continuous.continuousAt).hasDerivAt
  have hdf_eq : deriv f = g := funext fun x ↦ (hf_deriv x).deriv
  have hd2f_eq : iteratedDeriv 2 f = h := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdf_eq, (hg_deriv x).deriv]
  have hf_c2 : ContDiff ℝ 2 f := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hf_deriv x).differentiableAt, by simp, hdf_eq ▸ hg_c1⟩
  have hh_nonneg : ∀ t : ℝ, 0 ≤ h t := by
    intro t
    by_cases ht : t = 0
    · simp [h, ht]
    · simp only [h, ht, ↓reduceIte]
      positivity
  have hg_pos : ∀ x : ℝ, 0 < x → 0 < g x := by
    intro x hx
    let k : ℕ := Nat.ceil (1 / (x * Real.pi)) + 1
    let u₀ : ℝ := (k : ℝ) * (2 * Real.pi) + Real.pi / 2
    have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
    let t₀ : ℝ := u₀⁻¹
    have ht₀_pos : 0 < t₀ := inv_pos.mpr hu₀_pos
    have ht₀_lt_x : t₀ < x := by
      dsimp [t₀]
      rw [inv_lt_comm₀ hu₀_pos hx, ← one_div]
      have h1 : 1 / (x * Real.pi) ≤ (Nat.ceil (1 / (x * Real.pi)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / (x * Real.pi)) : ℝ) + 1 = (k : ℝ) := by dsimp [k]; push_cast; rfl
      have h3 : 1 / x < (k : ℝ) * Real.pi := by
        have : 1 / (x * Real.pi) < (k : ℝ) := by linarith
        have hp := (div_lt_iff₀ (mul_pos hx Real.pi_pos)).mp this
        rw [div_lt_iff₀ hx]
        linarith
      have hpi_pos := Real.pi_pos
      have hk_pi : 0 < (k : ℝ) * Real.pi := mul_pos (by dsimp [k]; positivity) hpi_pos
      dsimp [u₀]
      have h2k : (k : ℝ) * (2 * Real.pi) = 2 * ((k : ℝ) * Real.pi) := by ring
      rw [h2k]
      linarith
    have hht₀_pos : 0 < h t₀ := by
      simp only [h, ne_of_gt ht₀_pos, ↓reduceIte, abs_of_pos ht₀_pos]
      dsimp [t₀]
      rw [inv_inv]
      have hsin1 : Real.sin u₀ = 1 := by
        dsimp [u₀]
        rw [add_comm, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
      rw [hsin1, one_pow, mul_one]
      exact Real.exp_pos _
    have hev := hh_cont.continuousAt.eventually (lt_mem_nhds (half_lt_self hht₀_pos))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let r : ℝ := min (ε / 2) (min (t₀ / 2) ((x - t₀) / 2))
    have hr_pos : 0 < r :=
      lt_min (half_pos hε) (lt_min (half_pos ht₀_pos) (half_pos (sub_pos.mpr ht₀_lt_x)))
    have ha_nonneg : 0 ≤ t₀ - r := by
      have : r ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hb_le_x : t₀ + r ≤ x := by
      have : r ≤ (x - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hab_lt : t₀ - r < t₀ + r := by linarith
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := volume) 0 (t₀ - r))
      (hh_cont.intervalIntegrable (μ := volume) (t₀ - r) (t₀ + r))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := volume) 0 (t₀ + r))
      (hh_cont.intervalIntegrable (μ := volume) (t₀ + r) x)
    dsimp [g]
    rw [← hsplit2, ← hsplit1]
    have hi1 : 0 ≤ ∫ t in (0 : ℝ)..(t₀ - r), h t :=
      intervalIntegral.integral_nonneg ha_nonneg fun t _ ↦ hh_nonneg t
    have hi3 : 0 ≤ ∫ t in (t₀ + r)..x, h t :=
      intervalIntegral.integral_nonneg hb_le_x fun t _ ↦ hh_nonneg t
    have hi2 : r * h t₀ ≤ ∫ t in (t₀ - r)..(t₀ + r), h t := by
      have hle_on : ∀ t ∈ Set.Icc (t₀ - r) (t₀ + r), h t₀ / 2 ≤ h t := by
        intro t ht
        have hd : dist t t₀ < ε := by
          rw [Real.dist_eq, abs_lt]
          have hr_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact (hball hd).le
      have hm := intervalIntegral.integral_mono_on (μ := volume) hab_lt.le
        intervalIntegrable_const (hh_cont.intervalIntegrable (μ := volume) _ _) hle_on
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      calc
        r * h t₀ = (t₀ + r - (t₀ - r)) * (h t₀ / 2) := by ring
        _ ≤ ∫ t in (t₀ - r)..(t₀ + r), h t := hm
    have hrht₀ : 0 < r * h t₀ := mul_pos hr_pos hht₀_pos
    linarith
  refine ⟨f, hf_c2, by simp [f], ⟨hf_c2.contDiffOn, fun x hx ↦ ?_⟩, ?_⟩
  · rw [hdf_eq, hd2f_eq]
    exact ⟨hg_pos x hx.1, hh_nonneg x⟩
  · intro δ hδ hD
    let k : ℕ := Nat.ceil (1 / (δ * Real.pi)) + 1
    let u₁ : ℝ := (k : ℝ) * Real.pi
    have hk_pos : 0 < (k : ℝ) := by dsimp [k]; positivity
    have hu₁_pos : 0 < u₁ := mul_pos hk_pos Real.pi_pos
    let x₁ : ℝ := u₁⁻¹
    have hx₁_pos : 0 < x₁ := inv_pos.mpr hu₁_pos
    have hx₁_lt_δ : x₁ < δ := by
      dsimp [x₁]
      rw [inv_lt_comm₀ hu₁_pos hδ, ← one_div]
      have h1 : 1 / (δ * Real.pi) ≤ (Nat.ceil (1 / (δ * Real.pi)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / (δ * Real.pi)) : ℝ) < (k : ℝ) := by dsimp [k]; push_cast; linarith
      have hp := (div_lt_iff₀ (mul_pos hδ Real.pi_pos)).mp (lt_of_le_of_lt h1 h2)
      rw [div_lt_iff₀ hδ]
      dsimp [u₁]
      linarith
    have hd2_zero : iteratedDeriv 2 f x₁ = 0 := by
      rw [hd2f_eq]
      simp only [h, ne_of_gt hx₁_pos, ↓reduceIte, abs_of_pos hx₁_pos]
      dsimp [x₁]
      rw [inv_inv]
      have hsin0 : Real.sin u₁ = 0 := by
        dsimp [u₁]
        exact Real.sin_nat_mul_pi k
      rw [hsin0]
      simp
    have hd2_pos := hD.2 x₁ ⟨hx₁_pos, hx₁_lt_δ⟩
    linarith

end Papers.arxiv_2608_07972
