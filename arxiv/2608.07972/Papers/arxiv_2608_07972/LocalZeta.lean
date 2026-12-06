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

public import Papers.arxiv_2608_07972.Mellin

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.RealIdentity

/-!
# One-Dimensional Local Zeta Continuation and Counterexamples

This module formalizes Section 3 and the main one-dimensional local zeta claims of Section 1 in
Joe Kamimoto, Hiromichi Mizuno, and Toshihiro Nose, *Analytic continuation of local zeta
functions to a slit complex plane: the one-dimensional case* (`arXiv:2608.07972`,
`KMN260808.tex`).

We formalize the complete set of standing and local hypotheses on $f$, prove that those
hypotheses are jointly non-vacuous and force $\lim_{x \to 0^\pm} f(x)/f'(x) = 0$, prove the
sound change-of-variables reduction $\mathcal{Z}(s) = \mathcal{M}[\tilde{\phi}](s)$ together
with the right-hand limit $\lim_{u \to 0^+} \tilde{\phi}(u) = 0$, establish the positive
holomorphic continuation to $\mathbb{C} \setminus (-\infty, -c_0(f)]$ for smooth $\phi$ on the
model $f(x) = x$, and prove machine-checked counterexamples refuting the literal continuous-$\phi$
claims of Theorem 3.1 (`\label{thm:3.1}`, `KMN260808.tex:828-834`) and Theorem 1.2
(`\label{thm:1.2}`, `KMN260808.tex:278-307`) for arbitrarily small compact support of $\phi$.

## Main declarations

* `Papers.arxiv_2608_07972.LogDerivQuotientRegular`: the standing Section 1 and local
  conditions (i)–(ii) on $f$ over $(-\delta, \delta)$, witnessed by `logDerivQuotientRegular_id`.
* `Papers.arxiv_2608_07972.logDerivQuotientRegular_limit_pos_eq_zero`: whenever $f$ satisfies
  `LogDerivQuotientRegular f δ`, the right-hand limit $\lim_{x \to 0^+} f(x)/f'(x)$ necessarily
  equals $0$.
* `Papers.arxiv_2608_07972.pullbackMellinKernel` and
  `oneSidedLocalZeta_eq_realMellin_pullback`: the change-of-variables kernel
  $\tilde{\phi}(u) = u (f^{-1})'(u) \phi(f^{-1}(u))$ and proof that
  $\mathcal{Z}(s) = \mathcal{M}[\tilde{\phi}](s)$ with $\lim_{u \to 0^+} \tilde{\phi}(u) = 0$.
* `Papers.arxiv_2608_07972.slitContinuableENN_localZeta_id_of_smooth`: positive slit-plane
  holomorphic continuation to $\mathbb{C} \setminus (-\infty, -c_0(f)]$ when $f(x) = x$ and
  $\phi \in C^\infty_c((-R, R))$.
* `Papers.arxiv_2608_07972.localZetaBumpCounterexample`, `not_theorem_3_1`, and
  `not_theorem_1_2`: explicit nonnegative continuous test functions $\phi$ of arbitrarily small
  support around $0$ with $\phi(0) = 1 > 0$ for which neither $\mathcal{Z}(s)$ nor
  $Z_\phi(s; f)$ (with $f(x) = x$, $c_0(f) = 1$) possesses a holomorphic continuation to
  $\mathbb{C} \setminus (-\infty, -c_0(f)]$.

## Source correspondence

* Standing hypotheses and conditions (i)–(ii) (`KMN260808.tex:165-170`, `206`, `278-298`):
  `LogDerivQuotientRegular`, `logDerivQuotientRegular_id`.
* Equations `eqn:3.2`–`eqn:3.3` and continuity of $\tilde{\phi}$ at $0^+$
  (`KMN260808.tex:838-860`): `pullbackMellinKernel`, `oneSidedLocalZeta_eq_realMellin_pullback`.
* Smooth non-flat continuation (`KMN260808.tex:906-916`):
  `slitContinuableENN_localZeta_id_of_smooth`.
* Refutation of Theorem 3.1 (`\label{thm:3.1}`, `KMN260808.tex:828-834`) and Theorem 1.2
  (`\label{thm:1.2}`, `KMN260808.tex:278-307`): `not_theorem_3_1`, `not_theorem_1_2`.

## Formalization Notes

Theorem 3.1 (`\label{thm:3.1}`, `KMN260808.tex:828-834`) and Theorem 1.2 (`\label{thm:1.2}`,
`KMN260808.tex:278-307`) rely in their final step (`KMN260808.tex:861-863`) on Theorem 2.2
applied to the merely continuous pullback $\tilde{\phi}(u)$. Even for the real-analytic phase
$f(x) = x$ ($c_0(f) = 1$), for every $r_0 > 0$ there exists a nonnegative continuous function
$\phi$ with $\mathrm{supp}(\phi) \subset (-r_0, r_0)$ and $\phi(0) = 1$ such that both
$\mathcal{Z}(s)$ and $Z_\phi(s; f)$ have poles at $s = -\frac{3}{2} \pm i \in
\mathbb{C} \setminus (-\infty, -1]$; see `not_theorem_3_1`, `not_theorem_1_2`, and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_07972

open MeasureTheory Complex Filter Set
open scoped Topology ENNReal NNReal Interval

/-! ### Standing and local regularity hypotheses on $f$ -/

/-- Complete bundle of the Section 1 standing assumptions and local conditions (i)–(ii) on
$f : \mathbb{R} \to \mathbb{R}$ over $(-\delta, \delta)$: $\delta > 0$, $f$ is continuous on
$(-\delta, \delta)$ with $f(0) = 0$, $f$ is $C^1$ on $(-\delta, \delta) \setminus \{0\}$ with
$f'(x) \neq 0$ for all $x \in (-\delta, \delta) \setminus \{0\}$, and both one-sided limits
$\lim_{x \to 0^+} f(x)/f'(x)$ and $\lim_{x \to 0^-} f(x)/f'(x)$ exist in $\mathbb{R}$. -/
def LogDerivQuotientRegular (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧
  ContinuousOn f (Set.Ioo (-δ) δ) ∧
  f 0 = 0 ∧
  ContDiffOn ℝ 1 f (Set.Ioo (-δ) δ \ {0}) ∧
  (∀ x ∈ Set.Ioo (-δ) δ, x ≠ 0 → deriv f x ≠ 0) ∧
  (∃ L_pos : ℝ, Tendsto (fun x : ℝ ↦ f x / deriv f x) (𝓝[>] 0) (𝓝 L_pos)) ∧
  (∃ L_neg : ℝ, Tendsto (fun x : ℝ ↦ f x / deriv f x) (𝓝[<] 0) (𝓝 L_neg))

@[simp]
theorem logDerivQuotientRegular_iff {f : ℝ → ℝ} {δ : ℝ} :
    LogDerivQuotientRegular f δ ↔
      0 < δ ∧
      ContinuousOn f (Set.Ioo (-δ) δ) ∧
      f 0 = 0 ∧
      ContDiffOn ℝ 1 f (Set.Ioo (-δ) δ \ {0}) ∧
      (∀ x ∈ Set.Ioo (-δ) δ, x ≠ 0 → deriv f x ≠ 0) ∧
      (∃ L_pos : ℝ, Tendsto (fun x : ℝ ↦ f x / deriv f x) (𝓝[>] 0) (𝓝 L_pos)) ∧
      (∃ L_neg : ℝ, Tendsto (fun x : ℝ ↦ f x / deriv f x) (𝓝[<] 0) (𝓝 L_neg)) := by rfl

/-- Public non-vacuity witness: the identity map $f(x) = x$ on $(-1, 1)$ satisfies all standing
and local hypotheses in `LogDerivQuotientRegular`. -/
theorem logDerivQuotientRegular_id :
    LogDerivQuotientRegular (fun x : ℝ ↦ x) 1 := by
  refine ⟨zero_lt_one, continuousOn_id, rfl, contDiffOn_id, ?_, ?_, ?_⟩
  · intro x _ _
    simp
  · exact ⟨0, (continuous_id'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr
      fun x ↦ by simp [deriv_id'']⟩
  · exact ⟨0, (continuous_id'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr
      fun x ↦ by simp [deriv_id'']⟩

/-- Under `LogDerivQuotientRegular f δ`, the right-hand limit $\lim_{x \to 0^+} f(x)/f'(x)$
is necessarily $0$. -/
theorem logDerivQuotientRegular_limit_pos_eq_zero {f : ℝ → ℝ} {δ L : ℝ}
    (hreg : LogDerivQuotientRegular f δ)
    (hL : Tendsto (fun x : ℝ ↦ f x / deriv f x) (𝓝[>] 0) (𝓝 L)) :
    L = 0 := by
  rcases hreg with ⟨hδ, hf_cont, hf0, hf_c1, hf_ne, -, -⟩
  have hsub_pos : Set.Ioo 0 δ ⊆ Set.Ioo (-δ) δ \ {0} :=
    fun x hx ↦ ⟨⟨by linarith [hx.1], hx.2⟩, ne_of_gt hx.1⟩
  have hopen : IsOpen (Set.Ioo (-δ) δ \ {0}) := isOpen_Ioo.sdiff isClosed_singleton
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 δ) :=
    fun x hx ↦ (hf_c1.differentiableOn_one.differentiableAt
      (hopen.mem_nhds (hsub_pos hx))).differentiableWithinAt
  have hd_cont : ContinuousOn (deriv f) (Set.Ioo 0 δ) :=
    (hf_c1.continuousOn_deriv_of_isOpen hopen le_rfl).mono hsub_pos
  have hquot_pos : ∀ x ∈ Set.Ioo 0 δ, 0 < f x / deriv f x := by
    intro x hx
    have hf_cont_Icc : ContinuousOn f (Set.Icc 0 x) :=
      hf_cont.mono fun y hy ↦ ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 hx.2⟩
    have hf_diff_Ioo : DifferentiableOn ℝ f (Set.Ioo 0 x) :=
      hf_diff.mono fun y hy ↦ ⟨hy.1, lt_trans hy.2 hx.2⟩
    obtain ⟨c, hc, hmvt⟩ := exists_deriv_eq_slope f hx.1 hf_cont_Icc hf_diff_Ioo
    rw [hf0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hx.1)] at hmvt
    have hc_in : c ∈ Set.Ioo 0 δ := ⟨hc.1, lt_trans hc.2 hx.2⟩
    have hsame : 0 < deriv f c * deriv f x := by
      by_contra! hle
      have hne_c : deriv f c ≠ 0 := hf_ne c ⟨by linarith [hc_in.1], hc_in.2⟩ (ne_of_gt hc_in.1)
      have hne_x : deriv f x ≠ 0 := hf_ne x ⟨by linarith [hx.1], hx.2⟩ (ne_of_gt hx.1)
      have hlt_prod : deriv f c * deriv f x < 0 :=
        lt_of_le_of_ne hle (mul_ne_zero hne_c hne_x)
      have h_iv : (0 : ℝ) ∈ deriv f '' Set.Icc c x := by
        have hcont_cx : ContinuousOn (deriv f) (Set.Icc c x) :=
          hd_cont.mono fun y hy ↦ ⟨lt_of_lt_of_le hc.1 hy.1, lt_of_le_of_lt hy.2 hx.2⟩
        rcases mul_neg_iff.mp hlt_prod with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact intermediate_value_Icc' hc.2.le hcont_cx ⟨h2.le, h1.le⟩
        · exact intermediate_value_Icc hc.2.le hcont_cx ⟨h1.le, h2.le⟩
      obtain ⟨z, hz, hz0⟩ := h_iv
      have hz_in : z ∈ Set.Ioo 0 δ :=
        ⟨lt_of_lt_of_le hc.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩
      exact hf_ne z ⟨by linarith [hz_in.1], hz_in.2⟩ (ne_of_gt hz_in.1) hz0
    have hfx_eq : f x = deriv f c * x := hmvt.symm
    rw [hfx_eq, mul_div_right_comm]
    have hdiv_pos : 0 < deriv f c / deriv f x := div_pos_iff.mpr (by
      rcases mul_pos_iff.mp hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩)
    exact mul_pos hdiv_pos hx.1
  have hL_nonneg : 0 ≤ L :=
    ge_of_tendsto hL
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun x hx ↦ (hquot_pos x hx).le)
  by_contra hL_ne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
  rw [Metric.tendsto_nhdsWithin_nhds] at hL
  obtain ⟨ε₀, hε₀, hball⟩ := hL (L / 2) (half_pos hL_pos)
  let b : ℝ := min (ε₀ / 2) (δ / 2)
  have hb_pos : 0 < b := lt_min (half_pos hε₀) (half_pos hδ)
  have hb_lt_δ : b < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hb_lt_ε₀ : b < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
  have hlog_bound : ∀ x ∈ Set.Ioo 0 b,
      Real.log (|f b|) - Real.log (|f x|) ≤ (2 / L) * b := by
    intro x hx
    let G : ℝ → ℝ := fun t ↦ Real.log (f t)
    let G' : ℝ → ℝ := fun t ↦ deriv f t / f t
    have hfx_ne : ∀ t ∈ Set.Icc x b, f t ≠ 0 := by
      intro t ht hft0
      have ht_in : t ∈ Set.Ioo 0 δ := ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hb_lt_δ⟩
      have hqp := hquot_pos t ht_in
      simp [hft0] at hqp
    have hG_deriv : ∀ t ∈ Set.uIcc x b, HasDerivAt G (G' t) t := by
      rw [Set.uIcc_of_le hx.2.le]
      intro t ht
      have ht_mem : t ∈ Set.Ioo (-δ) δ \ {0} := by
        have ht0 : 0 < t := lt_of_lt_of_le hx.1 ht.1
        exact ⟨⟨by linarith, lt_of_le_of_lt ht.2 hb_lt_δ⟩, ne_of_gt ht0⟩
      have hdf : HasDerivAt f (deriv f t) t :=
        (hf_c1.differentiableOn_one.differentiableAt (hopen.mem_nhds ht_mem)).hasDerivAt
      exact hdf.log (hfx_ne t ht)
    have hG'_cont : ContinuousOn G' (Set.Icc x b) :=
      (hd_cont.mono fun t (ht : t ∈ Set.Icc x b) ↦
        ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hb_lt_δ⟩).div
        (hf_cont.mono fun t (ht : t ∈ Set.Icc x b) ↦
          ⟨by linarith [hx.1, ht.1], lt_of_le_of_lt ht.2 hb_lt_δ⟩) hfx_ne
    have hG'_int : IntervalIntegrable G' volume x b :=
      hG'_cont.intervalIntegrable_of_Icc hx.2.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG'_int
    have hG'_le : ∀ t ∈ Set.Icc x b, G' t ≤ 2 / L := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx.1 ht.1
      have ht_dist : dist t 0 < ε₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact lt_of_le_of_lt ht.2 hb_lt_ε₀
      have hd_close := hball ht_pos ht_dist
      rw [Real.dist_eq, abs_lt] at hd_close
      have hgt : L / 2 < f t / deriv f t := by linarith
      have hdiv_eq : G' t = (f t / deriv f t)⁻¹ := by
        dsimp [G']
        rw [inv_div]
      rw [hdiv_eq, ← inv_div L 2]
      exact (inv_le_inv₀ (lt_trans (half_pos hL_pos) hgt) (half_pos hL_pos)).mpr hgt.le
    have hint_le : ∫ t in x..b, G' t ≤ ∫ _ in x..b, (2 / L : ℝ) :=
      intervalIntegral.integral_mono_on hx.2.le hG'_int intervalIntegrable_const hG'_le
    rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hint_le
    calc
      Real.log (|f b|) - Real.log (|f x|)
        = G b - G x := by simp [G, Real.log_abs]
      _ ≤ (b - x) * (2 / L) := hint_le
      _ ≤ b * (2 / L) := mul_le_mul_of_nonneg_right (by linarith [hx.1]) (by positivity)
      _ = (2 / L) * b := mul_comm _ _
  let target : ℝ := Real.exp (Real.log (|f b|) - ((2 / L) * b + 1))
  have htarget_pos : 0 < target := Real.exp_pos _
  have hf_at0 : ContinuousAt f 0 := hf_cont.continuousAt (Ioo_mem_nhds (by linarith) hδ)
  rw [Metric.continuousAt_iff] at hf_at0
  obtain ⟨δ₁, hδ₁, hball_f⟩ := hf_at0 target htarget_pos
  let x₀ : ℝ := min (b / 2) (δ₁ / 2)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hb_pos) (half_pos hδ₁)
  have hx₀_lt_b : x₀ < b := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hb_pos)
  have hx₀_dist : dist x₀ 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁)
  have hfx₀_lt : |f x₀| < target := by
    have := hball_f hx₀_dist
    rwa [Real.dist_eq, hf0, sub_zero] at this
  have hfx₀_pos : 0 < |f x₀| := by
    have hqp := hquot_pos x₀ ⟨hx₀_pos, lt_trans hx₀_lt_b hb_lt_δ⟩
    by_contra! hle
    have h0 : f x₀ = 0 := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    simp [h0] at hqp
  have hlog_lt : Real.log (|f x₀|) < Real.log (|f b|) - ((2 / L) * b + 1) := by
    calc
      Real.log (|f x₀|) < Real.log target := Real.log_lt_log hfx₀_pos hfx₀_lt
      _ = Real.log (|f b|) - ((2 / L) * b + 1) := Real.log_exp _
  have hbd := hlog_bound x₀ ⟨hx₀_pos, hx₀_lt_b⟩
  linarith

/-! ### Change-of-variables pullback to the Mellin transform -/

/-- Pullback kernel $\tilde{\phi}(u) = u \cdot (f'(f^{-1}(u)))^{-1} \cdot \phi(f^{-1}(u))$ on
$(0, f(r))$ associated with a strictly increasing function $f$ on $[0, r]$. -/
noncomputable def pullbackMellinKernel (φ f : ℝ → ℝ) (r : ℝ) (u : ℝ) : ℝ :=
  if u ∈ Set.Ioo 0 (f r) then
    u * (deriv f (Function.invFunOn f (Set.Icc 0 r) u))⁻¹ *
      φ (Function.invFunOn f (Set.Icc 0 r) u)
  else 0

theorem pullbackMellinKernel_def (φ f : ℝ → ℝ) (r u : ℝ) :
    pullbackMellinKernel φ f r u =
      if u ∈ Set.Ioo 0 (f r) then
        u * (deriv f (Function.invFunOn f (Set.Icc 0 r) u))⁻¹ *
          φ (Function.invFunOn f (Set.Icc 0 r) u)
      else 0 := by rfl

/-- Sound Section 3 change-of-variables reduction: when $f$ satisfies `LogDerivQuotientRegular f δ`
with $f'(x) > 0$ on $(0, \delta)$ and $\mathrm{supp}(\phi) \subseteq [-r, r]$ ($0 < r < \delta$),
$\mathcal{Z}(s) = \mathcal{M}[\tilde{\phi}](s)$ for all $s \in \mathbb{C}$, and
$\lim_{u \to 0^+} \tilde{\phi}(u) = 0$ exists. -/
theorem oneSidedLocalZeta_eq_realMellin_pullback {φ f : ℝ → ℝ} {δ r : ℝ}
    (hreg : LogDerivQuotientRegular f δ) (hf_pos_deriv : ∀ x ∈ Set.Ioo 0 δ, 0 < deriv f x)
    (hr_pos : 0 < r) (hr_lt : r < δ) (hφ_cont : Continuous φ)
    (hφ_supp : tsupport φ ⊆ Set.Icc (-r) r) :
    (∀ s : ℂ, oneSidedLocalZeta φ f s = realMellin (pullbackMellinKernel φ f r) s) ∧
      MellinCondA (pullbackMellinKernel φ f r) 0 := by
  have hreg' : LogDerivQuotientRegular f δ := hreg
  obtain ⟨hδ, hf_cont, hf0, hf_c1, -, ⟨L_pos, hL_pos⟩, -⟩ := hreg
  have hL0 : L_pos = 0 := logDerivQuotientRegular_limit_pos_eq_zero hreg' hL_pos
  rw [hL0] at hL_pos
  have hf_cont_Icc : ContinuousOn f (Set.Icc 0 r) :=
    hf_cont.mono fun x hx ↦ ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hr_lt⟩
  have hopen : IsOpen (Set.Ioo (-δ) δ \ {0}) := isOpen_Ioo.sdiff isClosed_singleton
  have hf_strict : StrictMonoOn f (Set.Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r) hf_cont_Icc fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact hf_pos_deriv x ⟨hx.1, lt_trans hx.2 hr_lt⟩
  have hf_r_pos : 0 < f r := by
    have := hf_strict ⟨le_rfl, hr_pos.le⟩ ⟨hr_pos.le, le_rfl⟩ hr_pos
    rwa [hf0] at this
  have himg_Icc : f '' Set.Icc 0 r = Set.Icc 0 (f r) := by
    have hconn := isPreconnected_Icc.image f hf_cont_Icc
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le hx.1 with rfl | hpos
        · simp [hf0]
        · have := hf_strict ⟨le_rfl, hr_pos.le⟩ hx hpos
          rw [hf0] at this
          exact this.le
      · rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hf_strict hx ⟨hr_pos.le, le_rfl⟩ hlt)
    · have h0_mem : (0 : ℝ) ∈ f '' Set.Icc 0 r := ⟨0, ⟨le_rfl, hr_pos.le⟩, hf0⟩
      have hfr_mem : f r ∈ f '' Set.Icc 0 r := ⟨r, ⟨hr_pos.le, le_rfl⟩, rfl⟩
      exact hconn.Icc_subset h0_mem hfr_mem
  have himg_Ioo : f '' Set.Ioo 0 r = Set.Ioo 0 (f r) := by
    ext u
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, hf_strict ⟨hx.1.le, hx.2.le⟩ ⟨hr_pos.le, le_rfl⟩ hx.2⟩
      have := hf_strict ⟨le_rfl, hr_pos.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
      rwa [hf0] at this
    · intro hu
      have hu_Icc : u ∈ f '' Set.Icc 0 r := by
        rw [himg_Icc]
        exact ⟨hu.1.le, hu.2.le⟩
      obtain ⟨x, hx, rfl⟩ := hu_Icc
      refine ⟨x, ⟨?_, ?_⟩, rfl⟩
      · rcases eq_or_lt_of_le hx.1 with rfl | hpos
        · exfalso; exact (ne_of_gt hu.1) hf0
        · exact hpos
      · rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · exfalso; exact (ne_of_lt hu.2) rfl
        · exact hlt
  have hbij : Set.BijOn f (Set.Icc 0 r) (Set.Icc 0 (f r)) :=
    ⟨himg_Icc ▸ mapsTo_image f (Set.Icc 0 r), hf_strict.injOn, himg_Icc.ge⟩
  have hinv : Set.InvOn (Function.invFunOn f (Set.Icc 0 r)) f (Set.Icc 0 r) (Set.Icc 0 (f r)) :=
    hbij.invOn_invFunOn
  constructor
  · intro s
    rw [oneSidedLocalZeta_def, realMellin_eq_integral]
    have hL_eq : ∫ x in Set.Ioi 0, Complex.ofReal (|f x|) ^ s * Complex.ofReal (φ x) =
        ∫ x in Set.Ioo 0 r, Complex.ofReal (|f x|) ^ s * Complex.ofReal (φ x) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      have hr_null : ∀ᵐ x : ℝ ∂volume, x ≠ r := by rw [ae_iff]; simp
      filter_upwards [hr_null] with x hxr
      by_cases hx_in : x ∈ Set.Ioo 0 r
      · have hx_pos : x ∈ Set.Ioi 0 := hx_in.1
        simp [hx_in, hx_pos]
      · by_cases hx_pos : 0 < x
        · have hx_gt : r < x := lt_of_le_of_ne (not_lt.mp fun hlt ↦ hx_in ⟨hx_pos, hlt⟩) hxr.symm
          have hnot_supp : x ∉ tsupport φ := fun hs_mem ↦ not_lt_of_ge (hφ_supp hs_mem).2 hx_gt
          have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot_supp
          have hx_i : x ∈ Set.Ioi 0 := hx_pos
          simp [hx_in, hx_i, hφ0]
        · have hx_ni : x ∉ Set.Ioi 0 := hx_pos
          simp [hx_in, hx_ni]
    have hR_eq : ∫ u : ℝ in Set.Ioi 0,
          (u : ℂ) ^ (s - 1) * Complex.ofReal (pullbackMellinKernel φ f r u) =
        ∫ u : ℝ in Set.Ioo 0 (f r),
          (u : ℂ) ^ (s - 1) * Complex.ofReal (pullbackMellinKernel φ f r u) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Set.Ioo 0 (f r)
      · have hu_pos : u ∈ Set.Ioi 0 := hu.1
        simp [hu, hu_pos]
      · have h0 : pullbackMellinKernel φ f r u = 0 := by
          rw [pullbackMellinKernel_def]; split_ifs; rfl
        by_cases hu_pos : u ∈ Set.Ioi 0
        · rw [indicator_of_mem hu_pos, indicator_of_notMem hu, h0, Complex.ofReal_zero, mul_zero]
        · rw [indicator_of_notMem hu_pos, indicator_of_notMem hu]
    rw [hL_eq, hR_eq, ← himg_Ioo]
    have hderiv_within : ∀ x ∈ Set.Ioo 0 r, HasDerivWithinAt f (deriv f x) (Set.Ioo 0 r) x := by
      intro x hx
      have hx_mem : x ∈ Set.Ioo (-δ) δ \ {0} :=
        ⟨⟨by linarith [hx.1], lt_trans hx.2 hr_lt⟩, ne_of_gt hx.1⟩
      exact ((hf_c1.differentiableOn_one.differentiableAt
        (hopen.mem_nhds hx_mem)).hasDerivAt).hasDerivWithinAt
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hderiv_within (hf_strict.injOn.mono Ioo_subset_Icc_self)]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hdf_pos : 0 < deriv f x := hf_pos_deriv x ⟨hx.1, lt_trans hx.2 hr_lt⟩
    have hfx_mem : f x ∈ Set.Ioo 0 (f r) := by
      rw [← himg_Ioo]
      exact ⟨x, hx, rfl⟩
    have hfx_pos : 0 < f x := hfx_mem.1
    have hinv_fx : Function.invFunOn f (Set.Icc 0 r) (f x) = x :=
      hinv.1 ⟨hx.1.le, hx.2.le⟩
    have hpb_fx : pullbackMellinKernel φ f r (f x) =
        f x * (deriv f x)⁻¹ * φ x := by
      simp [pullbackMellinKernel_def, hfx_mem, hinv_fx]
    rw [abs_of_pos hdf_pos, Complex.real_smul, hpb_fx]
    have hfx_ne : Complex.ofReal (f x) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hfx_pos)
    have hdf_ne : Complex.ofReal (deriv f x) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hdf_pos)
    push_cast
    have hpow :
        Complex.ofReal (f x) ^ (s - 1) * Complex.ofReal (f x) = Complex.ofReal (f x) ^ s := by
      calc
        Complex.ofReal (f x) ^ (s - 1) * Complex.ofReal (f x)
          = Complex.ofReal (f x) ^ (s - 1) * Complex.ofReal (f x) ^ (1 : ℂ) := by
            rw [Complex.cpow_one]
        _ = Complex.ofReal (f x) ^ (s - 1 + 1) := (Complex.cpow_add _ _ hfx_ne).symm
        _ = Complex.ofReal (f x) ^ s := by rw [sub_add_cancel]
    calc
      Complex.ofReal (|f x|) ^ s * Complex.ofReal (φ x)
        = Complex.ofReal (f x) ^ s * Complex.ofReal (φ x) := by rw [abs_of_pos hfx_pos]
      _ = (Complex.ofReal (f x) ^ (s - 1) * Complex.ofReal (f x)) * Complex.ofReal (φ x) := by
          rw [← hpow]
      _ = Complex.ofReal (deriv f x) *
            (Complex.ofReal (f x) ^ (s - 1) *
              (Complex.ofReal (f x) * (Complex.ofReal (deriv f x))⁻¹ * Complex.ofReal (φ x))) := by
          field_simp [hdf_ne]
  · rw [mellinCondA_iff]
    refine ⟨0, ?_⟩
    have hinv_tendsto : Tendsto (Function.invFunOn f (Set.Icc 0 r)) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        let ε₁ : ℝ := min (ε / 2) r
        have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε) hr_pos
        have hε₁_le : ε₁ ≤ r := min_le_right _ _
        have hfε₁_pos : 0 < f ε₁ := by
          have := hf_strict ⟨le_rfl, hr_pos.le⟩ ⟨hε₁_pos.le, hε₁_le⟩ hε₁_pos
          rwa [hf0] at this
        refine ⟨min (f ε₁) (f r), lt_min hfε₁_pos hf_r_pos, fun u hu_pos hud ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos] at hud
        have hu_lt_fε₁ : u < f ε₁ := lt_of_lt_of_le hud (min_le_left _ _)
        have hu_lt_fr : u < f r := lt_of_lt_of_le hud (min_le_right _ _)
        have hx_in : Function.invFunOn f (Set.Icc 0 r) u ∈ Set.Icc 0 r :=
          hbij.surjOn.mapsTo_invFunOn ⟨hu_pos.le, hu_lt_fr.le⟩
        have hfx_eq : f (Function.invFunOn f (Set.Icc 0 r) u) = u :=
          hinv.2 ⟨hu_pos.le, hu_lt_fr.le⟩
        have hx_lt_ε₁ : Function.invFunOn f (Set.Icc 0 r) u < ε₁ := by
          by_contra! hge
          have hfle := hf_strict.monotoneOn ⟨hε₁_pos.le, hε₁_le⟩ hx_in hge
          rw [hfx_eq] at hfle
          linarith
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hx_in.1]
        exact lt_of_lt_of_le hx_lt_ε₁ ((min_le_left _ _).trans (half_lt_self hε).le)
      · filter_upwards [Ioo_mem_nhdsGT hf_r_pos] with u hu
        have hx_in : Function.invFunOn f (Set.Icc 0 r) u ∈ Set.Icc 0 r :=
          hbij.surjOn.mapsTo_invFunOn ⟨hu.1.le, hu.2.le⟩
        have hfx_eq : f (Function.invFunOn f (Set.Icc 0 r) u) = u :=
          hinv.2 ⟨hu.1.le, hu.2.le⟩
        rcases eq_or_lt_of_le hx_in.1 with h0_eq | hpos
        · exfalso
          rw [← h0_eq, hf0] at hfx_eq
          exact (ne_of_gt hu.1) hfx_eq.symm
        · exact hpos
    have hquot_comp : Tendsto (fun u : ℝ ↦
        f (Function.invFunOn f (Set.Icc 0 r) u) /
          deriv f (Function.invFunOn f (Set.Icc 0 r) u)) (𝓝[>] 0) (𝓝 0) :=
      hL_pos.comp hinv_tendsto
    have hphi_comp : Tendsto (fun u : ℝ ↦ φ (Function.invFunOn f (Set.Icc 0 r) u))
        (𝓝[>] 0) (𝓝 (φ 0)) :=
      hφ_cont.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hinv_tendsto)
    have hprod_tend := hquot_comp.mul hphi_comp
    rw [zero_mul] at hprod_tend
    have hcongr_ev : (fun u : ℝ ↦ pullbackMellinKernel φ f r u / u ^ (0 : ℝ)) =ᶠ[𝓝[>] 0]
        fun u : ℝ ↦
          (f (Function.invFunOn f (Set.Icc 0 r) u) /
            deriv f (Function.invFunOn f (Set.Icc 0 r) u)) *
          φ (Function.invFunOn f (Set.Icc 0 r) u) := by
      filter_upwards [Ioo_mem_nhdsGT hf_r_pos] with u hu
      have hfx_eq : f (Function.invFunOn f (Set.Icc 0 r) u) = u :=
        hinv.2 ⟨hu.1.le, hu.2.le⟩
      simp [pullbackMellinKernel_def, hu, hfx_eq, div_eq_mul_inv]
    exact hprod_tend.congr' hcongr_ev.symm

/-! ### Positive slit-plane continuation for smooth test functions -/

/-- When $f(x) = x$ and $\phi \in C^\infty(\mathbb{R})$ has support contained in $(-R, R)$
($R > 0$), both $\mathcal{Z}(s)$ and $Z_\phi(s; f)$ possess holomorphic continuations to
$\mathbb{C} \setminus (-\infty, -c_0(f)] = \mathbb{C} \setminus (-\infty, -1]$. -/
theorem slitContinuableENN_localZeta_id_of_smooth {φ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : tsupport φ ⊆ Set.Ioo (-R) R) :
    SlitContinuableENN (oneSidedLocalZeta φ (fun x ↦ x))
        (logCanonicalThreshold (fun x ↦ x)) ∧
      SlitContinuableENN (localZeta φ (fun x ↦ x))
        (logCanonicalThreshold (fun x ↦ x)) := by
  rw [logCanonicalThreshold_id, ← ENNReal.ofReal_one, slitContinuableENN_ofReal zero_le_one,
    slitContinuableENN_ofReal zero_le_one, slitContinuable_iff, slitContinuable_iff]
  have hsupp_pos : ∀ x ≥ R, φ x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Set.Ioo (-R) R := hφ_supp (subset_tsupport φ hne)
    linarith [hmem.2]
  have hsupp_neg : ∀ x ≥ R, φ (-x) = 0 := by
    intro x hx
    by_contra hne
    have hmem : -x ∈ Set.Ioo (-R) R := hφ_supp (subset_tsupport φ hne)
    linarith [hmem.1]
  have hone_eq : Set.EqOn (oneSidedLocalZeta φ (fun x ↦ x))
      (realMellin (fun x ↦ x ^ (1 : ℝ) * φ x)) (rightHalfPlane 1) := by
    intro s _
    rw [oneSidedLocalZeta_def, realMellin_eq_integral]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    have hxp : (x : ℂ) ^ (s - 1) * (x : ℂ) = (x : ℂ) ^ s := by
      calc
        (x : ℂ) ^ (s - 1) * (x : ℂ) = (x : ℂ) ^ (s - 1) * (x : ℂ) ^ (1 : ℂ) := by
          rw [Complex.cpow_one]
        _ = (x : ℂ) ^ (s - 1 + 1) := (Complex.cpow_add _ _ hx_ne).symm
        _ = (x : ℂ) ^ s := by rw [sub_add_cancel]
    rw [abs_of_pos hx, Real.rpow_one, Complex.ofReal_mul, ← mul_assoc, hxp]
  have hneg_eq : Set.EqOn (oneSidedLocalZeta (fun x ↦ φ (-x)) (fun x ↦ -x))
      (realMellin (fun x ↦ x ^ (1 : ℝ) * φ (-x))) (rightHalfPlane 1) := by
    intro s _
    rw [oneSidedLocalZeta_def, realMellin_eq_integral]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    have hxp : (x : ℂ) ^ (s - 1) * (x : ℂ) = (x : ℂ) ^ s := by
      calc
        (x : ℂ) ^ (s - 1) * (x : ℂ) = (x : ℂ) ^ (s - 1) * (x : ℂ) ^ (1 : ℂ) := by
          rw [Complex.cpow_one]
        _ = (x : ℂ) ^ (s - 1 + 1) := (Complex.cpow_add _ _ hx_ne).symm
        _ = (x : ℂ) ^ s := by rw [sub_add_cancel]
    rw [abs_neg, abs_of_pos hx, Real.rpow_one, Complex.ofReal_mul, ← mul_assoc, hxp]
  have hslit1 := slitContinuable_realMellin_of_smooth (a := 1) hR hφ_smooth hsupp_pos
  have hφ_neg_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ φ (-x)) := hφ_smooth.comp contDiff_neg
  have hslit2 := slitContinuable_realMellin_of_smooth (a := 1) hR hφ_neg_smooth hsupp_neg
  rw [slitContinuable_iff] at hslit1 hslit2
  obtain ⟨G₁, hG₁_diff, hG₁_eq⟩ := hslit1
  obtain ⟨G₂, hG₂_diff, hG₂_eq⟩ := hslit2
  refine ⟨⟨G₁, hG₁_diff, fun s hs ↦ (hG₁_eq hs).trans (hone_eq hs).symm⟩, ?_⟩
  refine ⟨fun s ↦ G₁ s + G₂ s, hG₁_diff.add hG₂_diff, fun s hs ↦ ?_⟩
  have hφ_comp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      ((subset_tsupport φ).trans (hφ_supp.trans Ioo_subset_Icc_self))
  have hint : Integrable (fun x : ℝ ↦ Complex.ofReal (|x|) ^ s * Complex.ofReal (φ x)) volume := by
    have hs_re : -1 < s.re := mem_rightHalfPlane_iff.mp hs
    let c : ℝ := (-s.re + 1) / 2
    have hc_lt : c < 1 := by dsimp [c]; linarith
    have hs_gt : -c < s.re := by dsimp [c]; linarith
    have hpos_int : IntegrableOn (fun x : ℝ ↦ x ^ (-c)) (Set.Ioo 0 R) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith)
    have hneg_int : IntegrableOn (fun x : ℝ ↦ (-x) ^ (-c)) (Set.Ioo (-R) 0) volume := by
      have := MeasureTheory.IntegrableOn.comp_neg hpos_int
      simpa [neg_Ioo] using this
    have hc_int_Ioo : IntegrableOn (fun x : ℝ ↦ |x| ^ (-c)) (Set.Ioo (-R) R) volume := by
      have hunion : Set.Ioo (-R) R = (Set.Ioo (-R) 0 ∪ {0}) ∪ Set.Ioo 0 R := by
        ext x
        simp only [mem_Ioo, mem_union, mem_singleton_iff]
        constructor
        · intro ⟨h1, h2⟩
          rcases lt_trichotomy x 0 with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨h1, hlt⟩)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hgt, h2⟩
        · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩) <;> constructor <;> linarith
      rw [hunion]
      refine IntegrableOn.union (IntegrableOn.union ?_ (by simp)) ?_
      · exact hneg_int.congr_fun (fun x hx ↦ by rw [abs_of_neg hx.2]) measurableSet_Ioo
      · exact hpos_int.congr_fun (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioo
    obtain ⟨Bφ, hBφ⟩ := hφ_comp.exists_bound_of_continuous hφ_smooth.continuous
    let M : ℝ := max 1 R
    have hdom : Integrable (Set.indicator (Set.Ioo (-R) R)
        (fun x : ℝ ↦ (M ^ (s.re + c) * max 0 Bφ) * |x| ^ (-c))) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr (hc_int_Ioo.const_mul _)
    have hae_meas : AEStronglyMeasurable
        (fun x : ℝ ↦ Complex.ofReal (|x|) ^ s * Complex.ofReal (φ x)) volume := by
      have hcont_off : ContinuousOn
          (fun x : ℝ ↦ Complex.ofReal (|x|) ^ s * Complex.ofReal (φ x)) ({0}ᶜ) :=
        (ContinuousOn.cpow_const (Complex.continuous_ofReal.comp continuous_abs).continuousOn
          fun x (hx : x ≠ 0) ↦ Or.inl (by simp [abs_pos.mpr hx])).mul
          (Complex.continuous_ofReal.comp hφ_smooth.continuous).continuousOn
      have hind : AEStronglyMeasurable
          (Set.indicator ({0}ᶜ) (fun x : ℝ ↦ Complex.ofReal (|x|) ^ s * Complex.ofReal (φ x)))
          volume :=
        (aestronglyMeasurable_indicator_iff isClosed_singleton.measurableSet.compl).mpr
          (hcont_off.aestronglyMeasurable isClosed_singleton.measurableSet.compl)
      refine hind.congr ?_
      have h0_null : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [h0_null] with x hx
      have hx_mem : x ∈ ({0} : Set ℝ)ᶜ := hx
      simp [hx_mem]
    refine hdom.mono' hae_meas ?_
    have h0_null : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h0_null] with x hx0
    by_cases hxR : x ∈ Set.Ioo (-R) R
    · have hx_pos : 0 < |x| := abs_pos.mpr hx0
      have hx_le_M : |x| ≤ M := (abs_lt.mpr hxR).le.trans (le_max_right 1 R)
      simp only [hxR, indicator_of_mem, Complex.norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.norm_real, Real.norm_eq_abs]
      have hsp : |x| ^ s.re = |x| ^ (s.re + c) * |x| ^ (-c) := by
        rw [← Real.rpow_add hx_pos]
        congr 1; ring
      rw [hsp]
      have hr1 : |x| ^ (s.re + c) ≤ M ^ (s.re + c) :=
        Real.rpow_le_rpow hx_pos.le hx_le_M (by linarith)
      have hb1 : |φ x| ≤ max 0 Bφ := (hBφ x).trans (le_max_right 0 Bφ)
      have hprod_le : |x| ^ (s.re + c) * |φ x| ≤ M ^ (s.re + c) * max 0 Bφ :=
        mul_le_mul hr1 hb1 (abs_nonneg _) (Real.rpow_nonneg (by dsimp [M]; linarith) _)
      calc
        |x| ^ (s.re + c) * |x| ^ (-c) * |φ x|
          = (|x| ^ (s.re + c) * |φ x|) * |x| ^ (-c) := by ring
        _ ≤ (M ^ (s.re + c) * max 0 Bφ) * |x| ^ (-c) :=
            mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg hx_pos.le _)
    · have hnot : x ∉ tsupport φ := fun hm ↦ hxR (hφ_supp hm)
      have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [hxR, hφ0]
  dsimp only
  rw [hG₁_eq hs, hG₂_eq hs, ← hone_eq hs, ← hneg_eq hs,
    (localZeta_eq_oneSided_add_neg hint).symm]

/-! ### Continuous counterexample refuting Theorem 3.1 and Theorem 1.2 -/

/-- Nonnegative continuous compactly-supported test function around $0$:
$\phi_r(x) = \max(0, 1 - |x|/r) + \psi_r(|x|)$, satisfying $\phi_r(0) = 1$ and
$\mathrm{supp}(\phi_r) \subseteq [-r, r]$. -/
noncomputable def localZetaBumpCounterexample (r : ℝ) (x : ℝ) : ℝ :=
  max 0 (1 - |x| / r) + oscillatingMellinKernel r (|x|)

theorem localZetaBumpCounterexample_def (r x : ℝ) :
    localZetaBumpCounterexample r x =
      max 0 (1 - |x| / r) + oscillatingMellinKernel r (|x|) := by rfl

private lemma localZetaBumpCounterexample_props {r r₀ : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hr_le : r ≤ 1 / 4) :
    Continuous (localZetaBumpCounterexample r) ∧
      HasCompactSupport (localZetaBumpCounterexample r) ∧
      tsupport (localZetaBumpCounterexample r) ⊆ Set.Ioo (-r₀) r₀ ∧
      0 < localZetaBumpCounterexample r 0 ∧
      (∀ x : ℝ, 0 ≤ localZetaBumpCounterexample r x) := by
  have hcont : Continuous (localZetaBumpCounterexample r) :=
    (continuous_const.max (continuous_const.sub (continuous_abs.div_const r))).add
      ((continuous_oscillatingMellinKernel hr).comp continuous_abs)
  have hsupp_sub : Function.support (localZetaBumpCounterexample r) ⊆ Set.Icc (-r) r := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    have habs_gt : r < |x| := by
      rcases hnot with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hmax0 : max 0 (1 - |x| / r) = 0 := by
      apply max_eq_left
      have : 1 < |x| / r := (one_lt_div hr).mpr habs_gt
      linarith
    have hosc0 : oscillatingMellinKernel r (|x|) = 0 :=
      (tsupport_oscillatingMellinKernel_subset hr (lt_add_one r)).1 (|x|) habs_gt.le
    apply hx
    rw [localZetaBumpCounterexample_def, hmax0, hosc0, add_zero]
  have htsupp_Icc : tsupport (localZetaBumpCounterexample r) ⊆ Set.Icc (-r) r :=
    closure_minimal hsupp_sub isClosed_Icc
  have hcomp : HasCompactSupport (localZetaBumpCounterexample r) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_sub
  have htsupp_Ioo : tsupport (localZetaBumpCounterexample r) ⊆ Set.Ioo (-r₀) r₀ :=
    htsupp_Icc.trans fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0_pos : 0 < localZetaBumpCounterexample r 0 := by
    rw [localZetaBumpCounterexample_def]
    have hosc0 : oscillatingMellinKernel r (|0|) = 0 := by simp [oscillatingMellinKernel_def]
    rw [hosc0]
    simp
  have hnonneg : ∀ x : ℝ, 0 ≤ localZetaBumpCounterexample r x := by
    intro x
    rw [localZetaBumpCounterexample_def]
    by_cases hx : |x| ∈ Set.Ioo 0 r
    · have hdiv_lt : |x| / r < 1 := (div_lt_one hr).mpr hx.2
      have hmax_eq : max 0 (1 - |x| / r) = 1 - |x| / r := max_eq_right (by linarith)
      have hosc_eq : oscillatingMellinKernel r (|x|) =
          |x| ^ (1 / 2 : ℝ) * Real.cos (Real.log (|x|)) * (1 - |x| / r) := by
        simp [oscillatingMellinKernel_def, hx]
      rw [hmax_eq, hosc_eq]
      have hfac : 1 - |x| / r + |x| ^ (1 / 2 : ℝ) * Real.cos (Real.log (|x|)) * (1 - |x| / r) =
          (1 + |x| ^ (1 / 2 : ℝ) * Real.cos (Real.log (|x|))) * (1 - |x| / r) := by ring
      rw [hfac]
      refine mul_nonneg ?_ (by linarith)
      have hx_le : |x| ≤ 1 / 4 := le_trans hx.2.le hr_le
      have hrpow_le : |x| ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
        rw [← Real.sqrt_eq_rpow]
        have h14 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        calc
          Real.sqrt (|x|) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hx_le
          _ = 1 / 2 := by rw [h14, Real.sqrt_sq (by norm_num)]
      have hprod_abs : |(|x| ^ (1 / 2 : ℝ) * Real.cos (Real.log (|x|)))| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx.1 _)]
        calc
          |x| ^ (1 / 2 : ℝ) * |Real.cos (Real.log (|x|))| ≤ (1 / 2) * 1 :=
            mul_le_mul hrpow_le (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
          _ = 1 / 2 := mul_one _
      linarith [(abs_le.mp hprod_abs).1]
    · have hosc0 : oscillatingMellinKernel r (|x|) = 0 := by
        simp [oscillatingMellinKernel_def, hx]
      rw [hosc0, add_zero]
      exact le_max_left 0 _
  exact ⟨hcont, hcomp, htsupp_Ioo, h0_pos, hnonneg⟩

private lemma oneSidedLocalZeta_bump_of_pos {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    oneSidedLocalZeta (localZetaBumpCounterexample r) (fun x ↦ x) (t : ℂ) =
      (r : ℂ) ^ ((t : ℂ) + 1) / (((t : ℂ) + 1) * ((t : ℂ) + 2)) +
        realMellin (oscillatingMellinKernel r) ((t : ℂ) + 1) := by
  rw [oneSidedLocalZeta_def]
  have hL_eq : ∫ x in Set.Ioi 0,
        Complex.ofReal (|x|) ^ (t : ℂ) * Complex.ofReal (localZetaBumpCounterexample r x) =
      ∫ x in Set.Ioo 0 r,
        (x : ℂ) ^ (t : ℂ) * Complex.ofReal (1 - x / r) +
          (x : ℂ) ^ (t : ℂ) * Complex.ofReal (oscillatingMellinKernel r x) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    have hr_null : ∀ᵐ x : ℝ ∂volume, x ≠ r := by rw [ae_iff]; simp
    filter_upwards [hr_null] with x hxr
    by_cases hx_in : x ∈ Set.Ioo 0 r
    · have hx_i : x ∈ Set.Ioi 0 := hx_in.1
      have hdiv_lt : x / r < 1 := (div_lt_one hr).mpr hx_in.2
      have hmax_eq : max 0 (1 - x / r) = 1 - x / r := max_eq_right (by linarith)
      simp only [hx_in, hx_i, indicator_of_mem, localZetaBumpCounterexample_def,
        abs_of_pos hx_in.1, hmax_eq, Complex.ofReal_add, mul_add]
    · by_cases hx_pos : 0 < x
      · have hx_gt : r < x := lt_of_le_of_ne (not_lt.mp fun hlt ↦ hx_in ⟨hx_pos, hlt⟩) hxr.symm
        have hmax0 : max 0 (1 - x / r) = 0 :=
          max_eq_left (by linarith [(one_lt_div hr).mpr hx_gt])
        have hosc0 : oscillatingMellinKernel r x = 0 :=
          (tsupport_oscillatingMellinKernel_subset hr (lt_add_one r)).1 x hx_gt.le
        have hx_i : x ∈ Set.Ioi 0 := hx_pos
        simp [hx_in, hx_i, localZetaBumpCounterexample_def, abs_of_pos hx_pos, hmax0, hosc0]
      · have hx_ni : x ∉ Set.Ioi 0 := hx_pos
        simp [hx_in, hx_ni]
  rw [hL_eq]
  have hint1 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (t : ℂ) * Complex.ofReal (1 - x / r))
      (Set.Ioo 0 r) volume := by
    have hcont : ContinuousOn (fun x : ℝ ↦ Complex.ofReal (x ^ t) * Complex.ofReal (1 - x / r))
        (Set.Icc 0 r) :=
      ((Complex.continuous_ofReal.comp
        (continuous_id'.rpow_const fun _ ↦ Or.inr ht.le)).mul
        (Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_id.div_const r)))).continuousOn
    refine (hcont.congr fun x hx ↦ ?_).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [Complex.ofReal_cpow hx.1]
  have hint2 : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (t : ℂ) * Complex.ofReal (oscillatingMellinKernel r x))
      (Set.Ioo 0 r) volume := by
    have hcont : ContinuousOn
        (fun x : ℝ ↦ Complex.ofReal (x ^ t) * Complex.ofReal (oscillatingMellinKernel r x))
        (Set.Icc 0 r) :=
      ((Complex.continuous_ofReal.comp
        (continuous_id'.rpow_const fun _ ↦ Or.inr ht.le)).mul
        (Complex.continuous_ofReal.comp (continuous_oscillatingMellinKernel hr))).continuousOn
    refine (hcont.congr fun x hx ↦ ?_).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [Complex.ofReal_cpow hx.1]
  rw [integral_add hint1 hint2]
  congr 1
  · have hcongr : Set.EqOn (fun x : ℝ ↦ (x : ℂ) ^ (t : ℂ) * Complex.ofReal (1 - x / r))
        (fun x : ℝ ↦ (x : ℂ) ^ (t : ℂ) - (x : ℂ) ^ ((t : ℂ) + 1) / (r : ℂ))
        (Set.Ioo 0 r) := by
      intro x hx
      dsimp only
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx.1)
      push_cast
      rw [Complex.cpow_add _ _ hx_ne, Complex.cpow_one]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr.le]
    have hm1 : -1 < (t : ℂ).re := by simp; linarith
    have hm2 : -1 < ((t : ℂ) + 1).re := by simp; linarith
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (t : ℂ)) volume 0 r :=
      intervalIntegral.intervalIntegrable_cpow' hm1
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ ((t : ℂ) + 1) / (r : ℂ)) volume 0 r :=
      (intervalIntegral.intervalIntegrable_cpow' hm2).div_const (r : ℂ)
    have ht1_ne : (t : ℂ) + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have ht2_ne : (t : ℂ) + 2 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_div,
      integral_cpow (Or.inl hm1), integral_cpow (Or.inl hm2)]
    have hadd2 : (t : ℂ) + 1 + 1 = (t : ℂ) + 2 := by ring
    rw [hadd2]
    simp only [ofReal_zero, Complex.zero_cpow ht1_ne, Complex.zero_cpow ht2_ne, sub_zero]
    have hr_pow : (r : ℂ) ^ ((t : ℂ) + 2) = (r : ℂ) ^ ((t : ℂ) + 1) * (r : ℂ) := by
      rw [show (t : ℂ) + 2 = ((t : ℂ) + 1) + 1 from by ring,
        Complex.cpow_add _ _ hr_ne, Complex.cpow_one]
    rw [hr_pow]
    set rt1 := (r : ℂ) ^ ((t : ℂ) + 1)
    set t1 := (t : ℂ) + 1
    set t2 := (t : ℂ) + 2
    have hsub : t2 - t1 = 1 := by dsimp [t1, t2]; ring
    rw [div_mul_eq_div_div]
    field_simp [ht1_ne, ht2_ne, hr_ne]
    linear_combination rt1 * hsub
  · have ht1_mem : (t : ℂ) + 1 ∈ rightHalfPlane 0 := by simp; linarith
    have hsupp := (tsupport_oscillatingMellinKernel_subset hr (lt_add_one r)).1
    have hC := mellinCondA_imp_mellinCondC (mellinCondA_oscillatingMellinKernel hr)
    have hm := iteratedDeriv_realMellin_eq_log_integral hr
      (continuous_oscillatingMellinKernel hr).continuousOn hsupp hC 0 ht1_mem
    simp only [iteratedDeriv_zero, add_sub_cancel_right, pow_zero, mul_one] at hm
    exact hm.symm

private noncomputable def zetaClearPoly (s : ℂ) : ℂ :=
  (s + 1) * (s + 2) *
    ((s + 3 / 2 + Complex.I) * (s + 5 / 2 + Complex.I) *
      (s + 3 / 2 - Complex.I) * (s + 5 / 2 - Complex.I))

private noncomputable def zetaClearNumer (r : ℝ) (s : ℂ) : ℂ :=
  (r : ℂ) ^ (s + 1) *
      ((s + 3 / 2 + Complex.I) * (s + 5 / 2 + Complex.I) *
        (s + 3 / 2 - Complex.I) * (s + 5 / 2 - Complex.I)) +
    (s + 1) * (s + 2) *
      ((1 / 2 : ℂ) * (r : ℂ) ^ (s + 3 / 2 + Complex.I) *
          (s + 3 / 2 - Complex.I) * (s + 5 / 2 - Complex.I) +
        (1 / 2 : ℂ) * (r : ℂ) ^ (s + 3 / 2 - Complex.I) *
          (s + 3 / 2 + Complex.I) * (s + 5 / 2 + Complex.I))

private lemma differentiable_zetaClearPoly : Differentiable ℂ zetaClearPoly := by
  intro s
  change DifferentiableAt ℂ (fun z : ℂ ↦ (z + 1) * (z + 2) *
    ((z + 3 / 2 + Complex.I) * (z + 5 / 2 + Complex.I) *
      (z + 3 / 2 - Complex.I) * (z + 5 / 2 - Complex.I))) s
  fun_prop

private lemma differentiable_zetaClearNumer {r : ℝ} (hr : 0 < r) :
    Differentiable ℂ (zetaClearNumer r) := by
  intro s
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  change DifferentiableAt ℂ (fun z : ℂ ↦
    (r : ℂ) ^ (z + 1) *
        ((z + 3 / 2 + Complex.I) * (z + 5 / 2 + Complex.I) *
          (z + 3 / 2 - Complex.I) * (z + 5 / 2 - Complex.I)) +
      (z + 1) * (z + 2) *
        ((1 / 2 : ℂ) * (r : ℂ) ^ (z + 3 / 2 + Complex.I) *
            (z + 3 / 2 - Complex.I) * (z + 5 / 2 - Complex.I) +
          (1 / 2 : ℂ) * (r : ℂ) ^ (z + 3 / 2 - Complex.I) *
            (z + 3 / 2 + Complex.I) * (z + 5 / 2 + Complex.I))) s
  refine DifferentiableAt.add ?_ ?_
  · refine DifferentiableAt.mul ?_ (by fun_prop)
    exact (differentiableAt_id.add (differentiableAt_const _)).const_cpow (Or.inl hr_ne)
  · refine DifferentiableAt.mul (by fun_prop) (DifferentiableAt.add ?_ ?_)
    · refine ((DifferentiableAt.mul (differentiableAt_const _) ?_).mul (by fun_prop)).mul
        (by fun_prop)
      exact ((differentiableAt_id.add (differentiableAt_const _)).add
        (differentiableAt_const _)).const_cpow (Or.inl hr_ne)
    · refine ((DifferentiableAt.mul (differentiableAt_const _) ?_).mul (by fun_prop)).mul
        (by fun_prop)
      exact ((differentiableAt_id.add (differentiableAt_const _)).sub
        (differentiableAt_const _)).const_cpow (Or.inl hr_ne)

private lemma zetaClear_relation_of_pos {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    zetaClearPoly (t : ℂ) *
        oneSidedLocalZeta (localZetaBumpCounterexample r) (fun x ↦ x) (t : ℂ) =
      zetaClearNumer r (t : ℂ) := by
  rw [oneSidedLocalZeta_bump_of_pos hr ht]
  have ht1_mem : (t : ℂ) + 1 ∈ rightHalfPlane 0 := by simp; linarith
  have hm := realMellin_oscillatingMellinKernel_of_re_pos hr ht1_mem
  have heq_t1 : (t : ℂ) + 1 + 1 / 2 + Complex.I = (t : ℂ) + 3 / 2 + Complex.I := by ring
  have heq_t2 : (t : ℂ) + 1 + 3 / 2 + Complex.I = (t : ℂ) + 5 / 2 + Complex.I := by ring
  have heq_t3 : (t : ℂ) + 1 + 1 / 2 - Complex.I = (t : ℂ) + 3 / 2 - Complex.I := by ring
  have heq_t4 : (t : ℂ) + 1 + 3 / 2 - Complex.I = (t : ℂ) + 5 / 2 - Complex.I := by ring
  rw [heq_t1, heq_t2, heq_t3, heq_t4] at hm
  rw [hm]
  dsimp [zetaClearPoly, zetaClearNumer]
  set q₁ := (t : ℂ) + 1
  set q₂ := (t : ℂ) + 2
  set a₁ := (t : ℂ) + 3 / 2 + Complex.I
  set b₁ := (t : ℂ) + 5 / 2 + Complex.I
  set a₂ := (t : ℂ) + 3 / 2 - Complex.I
  set b₂ := (t : ℂ) + 5 / 2 - Complex.I
  have hq₁ : q₁ ≠ 0 := by intro h; have := congrArg Complex.re h; simp [q₁] at this; linarith
  have hq₂ : q₂ ≠ 0 := by intro h; have := congrArg Complex.re h; simp [q₂] at this; linarith
  have ha₁ : a₁ ≠ 0 := by intro h; have := congrArg Complex.im h; simp [a₁] at this
  have hb₁ : b₁ ≠ 0 := by intro h; have := congrArg Complex.im h; simp [b₁] at this
  have ha₂ : a₂ ≠ 0 := by intro h; have := congrArg Complex.im h; simp [a₂] at this
  have hb₂ : b₂ ≠ 0 := by intro h; have := congrArg Complex.im h; simp [b₂] at this
  rw [div_mul_eq_div_div, div_mul_eq_div_div, div_mul_eq_div_div]
  field_simp [hq₁, hq₂, ha₁, hb₁, ha₂, hb₂]

private lemma zetaClear_at_singular_point {r : ℝ} :
    zetaClearPoly ((-3 / 2 : ℂ) + Complex.I) = 0 ∧
      zetaClearNumer r ((-3 / 2 : ℂ) + Complex.I) ≠ 0 := by
  constructor
  · dsimp [zetaClearPoly]
    have hz : (-3 / 2 : ℂ) + Complex.I + 3 / 2 - Complex.I = 0 := by ring
    rw [hz]
    ring
  · dsimp [zetaClearNumer]
    have hz : (-3 / 2 : ℂ) + Complex.I + 3 / 2 - Complex.I = 0 := by ring
    rw [hz, Complex.cpow_zero]
    intro h
    have him := congrArg Complex.im h
    simp only [mul_zero, zero_mul, zero_add] at him
    norm_num [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.div_ofNat_im,
      Complex.div_ofNat_re, Complex.I_re, Complex.I_im] at him

/-- Machine-checked refutation of the one-sided slit-continuation claim under continuous $\phi$:
there exist $\delta > 0$ and $f : \mathbb{R} \to \mathbb{R}$ satisfying all standing and local
hypotheses `LogDerivQuotientRegular f δ`, such that for every $r_0 > 0$, there is a nonnegative
continuous function $\phi$ with compact support inside $(-r_0, r_0)$ and $\phi(0) > 0$ for which
$\mathcal{Z}(s) = \int_0^\infty |f(x)|^s \phi(x)\,dx$ possesses no holomorphic continuation from
`rightHalfPlaneENN (logCanonicalThreshold f)` to `slitPlaneENN (logCanonicalThreshold f)`. -/
theorem not_theorem_3_1 :
    ∃ (δ : ℝ) (f : ℝ → ℝ),
      LogDerivQuotientRegular f δ ∧
      ∀ r₀ > 0, ∃ φ : ℝ → ℝ,
        Continuous φ ∧
        HasCompactSupport φ ∧
        tsupport φ ⊆ Set.Ioo (-r₀) r₀ ∧
        0 < φ 0 ∧
        (∀ x : ℝ, 0 ≤ φ x) ∧
        ¬ SlitContinuableENN (oneSidedLocalZeta φ f) (logCanonicalThreshold f) := by
  refine ⟨1, fun x ↦ x, logDerivQuotientRegular_id, ?_⟩
  intro r₀ hr₀
  let r : ℝ := min (r₀ / 2) (1 / 4)
  have hr : 0 < r := lt_min (half_pos hr₀) (by norm_num)
  have hrr₀ : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
  have hr_le : r ≤ 1 / 4 := min_le_right _ _
  obtain ⟨hcont, hcomp, hsupp, h0_pos, hnonneg⟩ :=
    localZetaBumpCounterexample_props hr hrr₀ hr_le
  refine ⟨localZetaBumpCounterexample r, hcont, hcomp, hsupp, h0_pos, hnonneg, ?_⟩
  rw [slitContinuableENN_iff]
  rintro ⟨G, hG_diff, hG_eq⟩
  have hG_slit : DifferentiableOn ℂ G Complex.slitPlane :=
    hG_diff.mono (slitPlane_subset_slitPlaneENN _)
  have hLHS : AnalyticOnNhd ℂ (fun s ↦ zetaClearPoly s * G s) Complex.slitPlane :=
    (differentiable_zetaClearPoly.differentiableOn.mul hG_slit).analyticOnNhd
      Complex.isOpen_slitPlane
  have hRHS : AnalyticOnNhd ℂ (zetaClearNumer r) Complex.slitPlane :=
    (differentiable_zetaClearNumer hr).differentiableOn.analyticOnNhd Complex.isOpen_slitPlane
  have heq_real : ∀ t : ℝ, 0 < t →
      zetaClearPoly (t : ℂ) * G (t : ℂ) = zetaClearNumer r (t : ℂ) := by
    intro t ht
    have ht_rhp : (t : ℂ) ∈ rightHalfPlaneENN (logCanonicalThreshold (fun x : ℝ ↦ x)) := by
      rw [logCanonicalThreshold_id, ← ENNReal.ofReal_one, rightHalfPlaneENN_ofReal zero_le_one,
        mem_rightHalfPlane_iff]
      simp; linarith
    rw [hG_eq ht_rhp]
    exact zetaClear_relation_of_pos hr ht
  have heq_slit := hLHS.eqOn_slitPlane_of_ofReal_pos_eq hRHS heq_real
  let s_pole : ℂ := (-3 / 2 : ℂ) + Complex.I
  have hpole_mem : s_pole ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simp [s_pole]
  have hval := heq_slit hpole_mem
  obtain ⟨hP0, hQne⟩ := zetaClear_at_singular_point (r := r)
  dsimp [s_pole] at hval
  rw [hP0, zero_mul] at hval
  exact hQne hval.symm

/-- Machine-checked refutation of the main one-dimensional local zeta slit-continuation claim
under continuous $\phi$: there exist $\delta > 0$ and $f : \mathbb{R} \to \mathbb{R}$ satisfying
`LogDerivQuotientRegular f δ`, such that for every $r_0 > 0$, there is a nonnegative continuous
function $\phi$ with compact support inside $(-r_0, r_0)$ and $\phi(0) > 0$ for which
$Z_\phi(s; f) = \int_{\mathbb{R}} |f(x)|^s \phi(x)\,dx$ possesses no holomorphic continuation from
`rightHalfPlaneENN (logCanonicalThreshold f)` to `slitPlaneENN (logCanonicalThreshold f)`. -/
theorem not_theorem_1_2 :
    ∃ (δ : ℝ) (f : ℝ → ℝ),
      LogDerivQuotientRegular f δ ∧
      ∀ r₀ > 0, ∃ φ : ℝ → ℝ,
        Continuous φ ∧
        HasCompactSupport φ ∧
        tsupport φ ⊆ Set.Ioo (-r₀) r₀ ∧
        0 < φ 0 ∧
        (∀ x : ℝ, 0 ≤ φ x) ∧
        ¬ SlitContinuableENN (localZeta φ f) (logCanonicalThreshold f) := by
  refine ⟨1, fun x ↦ x, logDerivQuotientRegular_id, ?_⟩
  intro r₀ hr₀
  let r : ℝ := min (r₀ / 2) (1 / 4)
  have hr : 0 < r := lt_min (half_pos hr₀) (by norm_num)
  have hrr₀ : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
  have hr_le : r ≤ 1 / 4 := min_le_right _ _
  obtain ⟨hcont, hcomp, hsupp, h0_pos, hnonneg⟩ :=
    localZetaBumpCounterexample_props hr hrr₀ hr_le
  refine ⟨localZetaBumpCounterexample r, hcont, hcomp, hsupp, h0_pos, hnonneg, ?_⟩
  rw [slitContinuableENN_iff]
  rintro ⟨G, hG_diff, hG_eq⟩
  have hG_slit : DifferentiableOn ℂ G Complex.slitPlane :=
    hG_diff.mono (slitPlane_subset_slitPlaneENN _)
  have hLHS : AnalyticOnNhd ℂ (fun s ↦ zetaClearPoly s * G s) Complex.slitPlane :=
    (differentiable_zetaClearPoly.differentiableOn.mul hG_slit).analyticOnNhd
      Complex.isOpen_slitPlane
  have hRHS : AnalyticOnNhd ℂ (fun s ↦ (2 : ℂ) * zetaClearNumer r s) Complex.slitPlane :=
    ((differentiable_const (2 : ℂ)).mul
      (differentiable_zetaClearNumer hr)).differentiableOn.analyticOnNhd
      Complex.isOpen_slitPlane
  have heq_real : ∀ t : ℝ, 0 < t →
      zetaClearPoly (t : ℂ) * G (t : ℂ) = (2 : ℂ) * zetaClearNumer r (t : ℂ) := by
    intro t ht
    have ht_rhp : (t : ℂ) ∈ rightHalfPlaneENN (logCanonicalThreshold (fun x : ℝ ↦ x)) := by
      rw [logCanonicalThreshold_id, ← ENNReal.ofReal_one, rightHalfPlaneENN_ofReal zero_le_one,
        mem_rightHalfPlane_iff]
      simp; linarith
    rw [hG_eq ht_rhp]
    have hint_real : Integrable
        (fun x : ℝ ↦ Complex.ofReal (|x|) ^ (t : ℂ) *
          Complex.ofReal (localZetaBumpCounterexample r x)) volume := by
      have hcont_int : Continuous
          (fun x : ℝ ↦ Complex.ofReal (|x|) ^ (t : ℂ) *
            Complex.ofReal (localZetaBumpCounterexample r x)) := by
        have hc : Continuous
            (fun x : ℝ ↦ Complex.ofReal (|x| ^ t) *
              Complex.ofReal (localZetaBumpCounterexample r x)) :=
          (Complex.continuous_ofReal.comp
            (continuous_abs.rpow_const fun _ ↦ Or.inr ht.le)).mul
            (Complex.continuous_ofReal.comp hcont)
        have heq : (fun x : ℝ ↦ Complex.ofReal (|x| ^ t) *
            Complex.ofReal (localZetaBumpCounterexample r x)) =
            (fun x : ℝ ↦ Complex.ofReal (|x|) ^ (t : ℂ) *
              Complex.ofReal (localZetaBumpCounterexample r x)) :=
          funext fun x ↦ by rw [Complex.ofReal_cpow (abs_nonneg x)]
        rwa [heq] at hc
      refine hcont_int.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hcomp ?_
      intro x hx
      rw [Function.mem_support] at hx
      refine subset_tsupport _ fun h0 ↦ hx ?_
      simp [h0]
    have heven : (fun x : ℝ ↦ localZetaBumpCounterexample r (-x)) =
        localZetaBumpCounterexample r := by
      ext x
      simp [localZetaBumpCounterexample_def]
    have hneg_id : oneSidedLocalZeta (fun x : ℝ ↦ localZetaBumpCounterexample r (-x))
        (fun x : ℝ ↦ -x) (t : ℂ) =
        oneSidedLocalZeta (localZetaBumpCounterexample r) (fun x : ℝ ↦ x) (t : ℂ) := by
      rw [heven, oneSidedLocalZeta_def, oneSidedLocalZeta_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [abs_neg]
    rw [localZeta_eq_oneSided_add_neg hint_real, hneg_id, ← two_mul,
      show zetaClearPoly (t : ℂ) *
          (2 * oneSidedLocalZeta (localZetaBumpCounterexample r) (fun x ↦ x) (t : ℂ)) =
        (2 : ℂ) * (zetaClearPoly (t : ℂ) *
          oneSidedLocalZeta (localZetaBumpCounterexample r) (fun x ↦ x) (t : ℂ)) from by ring,
      zetaClear_relation_of_pos hr ht]
  have heq_slit := hLHS.eqOn_slitPlane_of_ofReal_pos_eq hRHS heq_real
  let s_pole : ℂ := (-3 / 2 : ℂ) + Complex.I
  have hpole_mem : s_pole ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simp [s_pole]
  have hval := heq_slit hpole_mem
  obtain ⟨hP0, hQne⟩ := zetaClear_at_singular_point (r := r)
  dsimp [s_pole] at hval
  rw [hP0, zero_mul] at hval
  exact mul_ne_zero two_ne_zero hQne hval.symm

end Papers.arxiv_2608_07972
