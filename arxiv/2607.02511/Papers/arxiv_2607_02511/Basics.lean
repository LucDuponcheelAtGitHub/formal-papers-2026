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

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Sign Indicators, Positive Weight Integrals, Kernels, and Induced Laws

This module provides the basic definitions and properties of the sign function, monotonicity
direction indicators $\varepsilon_f \in \{-1, 0, 1\}$, positive weight integrals/series
$\Phi(\lambda, \theta) = \int_J w_{\lambda, \theta}(t)\,\mathrm{d}\mu(t)$, logarithmic
derivative kernels $K_\lambda(t)$ and $L_\theta(t)$, normalized induced probability laws
$P_\theta$, topological supports, and Radon–Nikodym weight ratios in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2607_02511.sgn`, `Papers.arxiv_2607_02511.monotonicitySignOn`,
  `Papers.arxiv_2607_02511.monotonicitySign`,
  `Papers.arxiv_2607_02511.familyMonotonicitySignOn`:
  real sign function and monotonicity direction indicators.
* `Papers.arxiv_2607_02511.weightIntegral`, `Papers.arxiv_2607_02511.oneParamIntegral`,
  `Papers.arxiv_2607_02511.lambdaKernel`, `Papers.arxiv_2607_02511.thetaKernel`,
  `Papers.arxiv_2607_02511.oneParamKernel`: positive weight integrals/series and parameter
  logarithmic derivative kernels.
* `Papers.arxiv_2607_02511.inducedDensity`, `Papers.arxiv_2607_02511.inducedLaw`,
  `Papers.arxiv_2607_02511.oneParamLaw`, `Papers.arxiv_2607_02511.weightRatio`:
  normalized probability densities, induced probability laws, expectations, topological supports,
  and Radon–Nikodym likelihood ratios.

## Source correspondence

* Section 2, Preliminaries:
  * Equations (2)–(6): `lambdaKernel`, `thetaKernel`, `weightIntegral`, `inducedLaw`,
    `weightRatio`, `rnDeriv_inducedLaw_ae_eq`.
  * Lemma 2.6: `sgn_deriv_eq_sgn_deriv_log`.
  * Lemma 2.7: `sgn_mul_sub_mul_eq_sgn_div_sub_div`,
    `mul_sub_mul_nonneg_of_monotoneOn_div`, `mul_sub_mul_nonpos_of_antitoneOn_div`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

/-! ### 1. Sign Function and Monotonicity Direction -/

/-- The real sign function taking value $1$ on $(0, \infty)$, $-1$ on $(-\infty, 0)$, and $0$ at
$0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sgn (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Unfolding identity for `sgn`. -/
theorem sgn_def (x : ℝ) : sgn x = if 0 < x then 1 else if x < 0 then -1 else 0 :=
  rfl

/-- The sign of a positive real number is $1$. -/
@[simp, grind =]
theorem sgn_of_pos {x : ℝ} (hx : 0 < x) : sgn x = 1 := by
  simp [sgn, hx]

/-- The sign of a negative real number is $-1$. -/
@[simp, grind =]
theorem sgn_of_neg {x : ℝ} (hx : x < 0) : sgn x = -1 := by
  have hnp : ¬ 0 < x := not_lt.mpr hx.le
  simp [sgn, hnp, hx]

/-- The sign of $0$ is $0$. -/
@[simp, grind =]
theorem sgn_zero : sgn 0 = 0 := by
  simp [sgn]

/-- Characterization of when `sgn x = 1`. -/
theorem sgn_eq_one_iff {x : ℝ} : sgn x = 1 ↔ 0 < x := by
  unfold sgn
  split_ifs with h1 h2
  · simp [h1]
  · exact ⟨fun h ↦ by norm_num at h, fun hx ↦ (h1 hx).elim⟩
  · exact ⟨fun h ↦ by norm_num at h, fun hx ↦ (h1 hx).elim⟩

/-- Characterization of when `sgn x = -1`. -/
theorem sgn_eq_neg_one_iff {x : ℝ} : sgn x = -1 ↔ x < 0 := by
  unfold sgn
  split_ifs with h1 h2
  · exact ⟨fun h ↦ by norm_num at h, fun hx ↦ (lt_asymm h1 hx).elim⟩
  · simp [h2]
  · simp [h2]

/-- Characterization of when `sgn x = 0`. -/
theorem sgn_eq_zero_iff {x : ℝ} : sgn x = 0 ↔ x = 0 := by
  unfold sgn
  split_ifs with h1 h2
  · exact ⟨fun h ↦ by norm_num at h, fun hx ↦ by linarith⟩
  · exact ⟨fun h ↦ by norm_num at h, fun hx ↦ by linarith⟩
  · exact ⟨fun _ ↦ le_antisymm (not_lt.mp h1) (not_lt.mp h2), fun _ ↦ rfl⟩

/-- `sgn` is odd. -/
@[simp]
theorem sgn_neg (x : ℝ) : sgn (-x) = -sgn x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    simp [sgn_of_neg hx, sgn_of_pos hpos]
  · simp
  · have hneg : -x < 0 := neg_lt_zero.mpr hx
    simp [sgn_of_pos hx, sgn_of_neg hneg]

/-- `sgn` is completely multiplicative on `ℝ`. -/
theorem sgn_mul (x y : ℝ) : sgn (x * y) = sgn x * sgn y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp [hx, hy, mul_pos_of_neg_of_neg hx hy]
  · simp
  · simp [hx, hy, mul_neg_of_neg_of_pos hx hy]
  · simp
  · simp
  · simp
  · simp [hx, hy, mul_neg_of_pos_of_neg hx hy]
  · simp
  · simp [hx, hy, mul_pos hx hy]

/-- Dividing by a positive real preserves `sgn`. -/
theorem sgn_div_of_pos {x y : ℝ} (hy : 0 < y) : sgn (x / y) = sgn x := by
  rw [div_eq_mul_inv, sgn_mul, sgn_of_pos (inv_pos.mpr hy), mul_one]

/-- Every real number times its own sign is nonnegative (`x * sgn x = |x| ≥ 0`). -/
theorem sgn_mul_self_nonneg (x : ℝ) : 0 ≤ sgn x * x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sgn_of_neg hx]
    linarith
  · simp
  · rw [sgn_of_pos hx]
    linarith

/-- Logarithmic-derivative sign rule: for a positive differentiable function $f$,
$\mathrm{sgn}(f'(t)) = \mathrm{sgn}((\log f)'(t))$. -/
theorem sgn_deriv_eq_sgn_deriv_log {f : ℝ → ℝ} {t : ℝ} (hf : 0 < f t)
    (hd : DifferentiableAt ℝ f t) :
    sgn (deriv f t) = sgn (deriv (fun s ↦ Real.log (f s)) t) := by
  rw [deriv.log hd hf.ne', sgn_div_of_pos hf]

/-- Set-differentiable specialization of `sgn_deriv_eq_sgn_deriv_log` on an open set $I$. -/
theorem sgn_deriv_eq_sgn_deriv_log_on {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : ∀ s ∈ I, 0 < f s) (hd : DifferentiableOn ℝ f I) {t : ℝ} (ht : t ∈ I) :
    sgn (deriv f t) = sgn (deriv (fun s ↦ Real.log (f s)) t) :=
  sgn_deriv_eq_sgn_deriv_log (hf t ht) ((hd t ht).differentiableAt (hI.mem_nhds ht))

/-- Quotient-difference sign identity: for $f : \alpha \to \mathbb{R}$ and $g : \alpha \to
(0, \infty)$ on $I$, $\mathrm{sgn}(f(t_2) g(t_1) - f(t_1) g(t_2)) = \mathrm{sgn}(f(t_2)/g(t_2) -
f(t_1)/g(t_1))$. -/
theorem sgn_mul_sub_mul_eq_sgn_div_sub_div {α : Type*} {I : Set α} {f g : α → ℝ}
    (hg : ∀ t ∈ I, 0 < g t) {t₁ t₂ : α} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    sgn (f t₂ * g t₁ - f t₁ * g t₂) = sgn (f t₂ / g t₂ - f t₁ / g t₁) := by
  have hpos : 0 < g t₁ * g t₂ := mul_pos (hg t₁ ht₁) (hg t₂ ht₂)
  have hid : f t₂ * g t₁ - f t₁ * g t₂ = (g t₁ * g t₂) * (f t₂ / g t₂ - f t₁ / g t₁) := by
    field_simp [(hg t₁ ht₁).ne', (hg t₂ ht₂).ne']
  rw [hid, sgn_mul, sgn_of_pos hpos, one_mul]

/-- Monotonicity determinant corollary: if $f/g$ is nondecreasing on $I$ and $g > 0$ on $I$, then
$f(t_2) g(t_1) - f(t_1) g(t_2) \ge 0$ for all $t_1 \le t_2$ in $I$. -/
theorem mul_sub_mul_nonneg_of_monotoneOn_div {α : Type*} [Preorder α] {I : Set α} {f g : α → ℝ}
    (hg : ∀ t ∈ I, 0 < g t) (hmono : MonotoneOn (fun t ↦ f t / g t) I) {t₁ t₂ : α}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hle : t₁ ≤ t₂) :
    0 ≤ f t₂ * g t₁ - f t₁ * g t₂ := by
  have hid : f t₂ * g t₁ - f t₁ * g t₂ = (g t₁ * g t₂) * (f t₂ / g t₂ - f t₁ / g t₁) := by
    field_simp [(hg t₁ ht₁).ne', (hg t₂ ht₂).ne']
  rw [hid]
  exact mul_nonneg (mul_pos (hg t₁ ht₁) (hg t₂ ht₂)).le (sub_nonneg.mpr (hmono ht₁ ht₂ hle))

/-- Antitonicity determinant corollary: if $f/g$ is nonincreasing on $I$ and $g > 0$ on $I$, then
$f(t_2) g(t_1) - f(t_1) g(t_2) \le 0$ for all $t_1 \le t_2$ in $I$. -/
theorem mul_sub_mul_nonpos_of_antitoneOn_div {α : Type*} [Preorder α] {I : Set α} {f g : α → ℝ}
    (hg : ∀ t ∈ I, 0 < g t) (hanti : AntitoneOn (fun t ↦ f t / g t) I) {t₁ t₂ : α}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hle : t₁ ≤ t₂) :
    f t₂ * g t₁ - f t₁ * g t₂ ≤ 0 := by
  have hid : f t₂ * g t₁ - f t₁ * g t₂ = (g t₁ * g t₂) * (f t₂ / g t₂ - f t₁ / g t₁) := by
    field_simp [(hg t₁ ht₁).ne', (hg t₂ ht₂).ne']
  rw [hid]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (hg t₁ ht₁) (hg t₂ ht₂)).le
    (sub_nonpos.mpr (hanti ht₁ ht₂ hle))

/-- Signed direction indicator for two propositions `P` and `Q` (`1` when `P ∧ ¬Q`, `-1` when
`Q ∧ ¬P`, `0` otherwise). -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoPropSign (P Q : Prop) : ℝ := by
  classical
  exact if P ∧ ¬ Q then 1 else if Q ∧ ¬ P then -1 else 0

private theorem twoPropSign_congr {P₁ Q₁ P₂ Q₂ : Prop} (hP : P₁ ↔ P₂) (hQ : Q₁ ↔ Q₂) :
    twoPropSign P₁ Q₁ = twoPropSign P₂ Q₂ := by
  classical
  unfold twoPropSign
  simp only [hP, hQ]

private theorem twoPropSign_swap (P Q : Prop) :
    twoPropSign Q P = -twoPropSign P Q := by
  classical
  unfold twoPropSign
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- The monotonicity direction $\varepsilon_f \in \{-1, 0, 1\}$ of $f : \alpha \to \mathbb{R}$ on
$J \subseteq \alpha$: equal to $1$ when $f$ is nondecreasing on $J$ and not nonincreasing on $J$,
$-1$ when $f$ is nonincreasing on $J$ and not nondecreasing on $J$, and $0$ otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def monotonicitySignOn {α : Type*} [Preorder α] (J : Set α) (f : α → ℝ) : ℝ :=
  twoPropSign (MonotoneOn f J) (AntitoneOn f J)

/-- Unfolding identity for `monotonicitySignOn`. -/
theorem monotonicitySignOn_def {α : Type*} [Preorder α] (J : Set α) (f : α → ℝ) :
    monotonicitySignOn J f =
      by
        classical
        exact if MonotoneOn f J ∧ ¬ AntitoneOn f J then 1
          else if AntitoneOn f J ∧ ¬ MonotoneOn f J then -1 else 0 := by
  classical
  rfl

/-- Characterization of when `monotonicitySignOn J f = 1`. -/
theorem monotonicitySignOn_eq_one_iff {α : Type*} [Preorder α] {J : Set α} {f : α → ℝ} :
    monotonicitySignOn J f = 1 ↔ MonotoneOn f J ∧ ¬ AntitoneOn f J := by
  classical
  rw [monotonicitySignOn_def]
  split_ifs with h1 h2
  · simp [h1]
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ (h1 h).elim⟩
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ (h1 h).elim⟩

/-- Characterization of when `monotonicitySignOn J f = -1`. -/
theorem monotonicitySignOn_eq_neg_one_iff {α : Type*} [Preorder α] {J : Set α} {f : α → ℝ} :
    monotonicitySignOn J f = -1 ↔ AntitoneOn f J ∧ ¬ MonotoneOn f J := by
  classical
  rw [monotonicitySignOn_def]
  split_ifs with h1 h2
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ (h.2 h1.1).elim⟩
  · simp [h2]
  · simp [h2]

/-- Characterization of when `monotonicitySignOn J f = 0`. -/
theorem monotonicitySignOn_eq_zero_iff {α : Type*} [Preorder α] {J : Set α} {f : α → ℝ} :
    monotonicitySignOn J f = 0 ↔ (MonotoneOn f J ↔ AntitoneOn f J) := by
  classical
  rw [monotonicitySignOn_def]
  split_ifs with h1 h2
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ (h1.2 (h.mp h1.1)).elim⟩
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ (h2.2 (h.mpr h2.1)).elim⟩
  · refine ⟨fun _ ↦ ⟨fun hm ↦ by_contra fun ha ↦ h1 ⟨hm, ha⟩,
      fun ha ↦ by_contra fun hm ↦ h2 ⟨ha, hm⟩⟩, fun _ ↦ rfl⟩

/-- Case-analysis eliminator for `MonotoneOn f J`. -/
theorem monotonicitySignOn_eq_one_or_zero_of_monotoneOn {α : Type*} [Preorder α] {J : Set α}
    {f : α → ℝ} (hf : MonotoneOn f J) :
    monotonicitySignOn J f = 1 ∨ (monotonicitySignOn J f = 0 ∧ AntitoneOn f J) := by
  by_cases ha : AntitoneOn f J
  · right
    exact ⟨monotonicitySignOn_eq_zero_iff.mpr ⟨fun _ ↦ ha, fun _ ↦ hf⟩, ha⟩
  · left
    exact monotonicitySignOn_eq_one_iff.mpr ⟨hf, ha⟩

/-- Case-analysis eliminator for `AntitoneOn f J`. -/
theorem monotonicitySignOn_eq_neg_one_or_zero_of_antitoneOn {α : Type*} [Preorder α] {J : Set α}
    {f : α → ℝ} (hf : AntitoneOn f J) :
    monotonicitySignOn J f = -1 ∨ (monotonicitySignOn J f = 0 ∧ MonotoneOn f J) := by
  by_cases hm : MonotoneOn f J
  · right
    exact ⟨monotonicitySignOn_eq_zero_iff.mpr ⟨fun _ ↦ hf, fun _ ↦ hm⟩, hm⟩
  · left
    exact monotonicitySignOn_eq_neg_one_iff.mpr ⟨hf, hm⟩

/-- A strictly increasing function on a nontrivial linearly ordered set has monotonicity sign
$1$. -/
theorem monotonicitySignOn_of_strictMonoOn {α : Type*} [LinearOrder α] {J : Set α}
    (hJ : J.Nontrivial) {f : α → ℝ} (hf : StrictMonoOn f J) :
    monotonicitySignOn J f = 1 := by
  rw [monotonicitySignOn_eq_one_iff]
  refine ⟨hf.monotoneOn, fun ha ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hJ
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact not_le_of_gt (hf hx hy hlt) (ha hx hy hlt.le)
  · exact not_le_of_gt (hf hy hx hlt) (ha hy hx hlt.le)

/-- A strictly decreasing function on a nontrivial linearly ordered set has monotonicity sign
$-1$. -/
theorem monotonicitySignOn_of_strictAntiOn {α : Type*} [LinearOrder α] {J : Set α}
    (hJ : J.Nontrivial) {f : α → ℝ} (hf : StrictAntiOn f J) :
    monotonicitySignOn J f = -1 := by
  rw [monotonicitySignOn_eq_neg_one_iff]
  refine ⟨hf.antitoneOn, fun hm ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hJ
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact not_le_of_gt (hf hx hy hlt) (hm hx hy hlt.le)
  · exact not_le_of_gt (hf hy hx hlt) (hm hy hx hlt.le)

/-- A constant function has monotonicity sign $0$. -/
@[simp]
theorem monotonicitySignOn_const {α : Type*} [Preorder α] (J : Set α) (c : ℝ) :
    monotonicitySignOn J (fun _ ↦ c) = 0 := by
  rw [monotonicitySignOn_eq_zero_iff]
  exact ⟨fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ ↦ le_rfl⟩

/-- Negating a function negates its monotonicity sign. -/
@[simp]
theorem monotonicitySignOn_neg {α : Type*} [Preorder α] (J : Set α) (f : α → ℝ) :
    monotonicitySignOn J (fun t ↦ -f t) = -monotonicitySignOn J f := by
  have hm : MonotoneOn (fun t ↦ -f t) J ↔ AntitoneOn f J :=
    ⟨fun h x hx y hy hxy ↦ neg_le_neg_iff.mp (h hx hy hxy),
      fun h x hx y hy hxy ↦ neg_le_neg (h hx hy hxy)⟩
  have ha : AntitoneOn (fun t ↦ -f t) J ↔ MonotoneOn f J :=
    ⟨fun h x hx y hy hxy ↦ neg_le_neg_iff.mp (h hx hy hxy),
      fun h x hx y hy hxy ↦ neg_le_neg (h hx hy hxy)⟩
  exact (twoPropSign_congr hm ha).trans (twoPropSign_swap _ _)

/-- Scaling a function by a real constant multiplies its monotonicity sign by `sgn c`. -/
theorem monotonicitySignOn_const_mul {α : Type*} [Preorder α] (J : Set α) (c : ℝ) (f : α → ℝ) :
    monotonicitySignOn J (fun t ↦ c * f t) = sgn c * monotonicitySignOn J f := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hpos : 0 < -c := neg_pos.mpr hc
    have hm : MonotoneOn (fun t ↦ c * f t) J ↔ AntitoneOn f J := by
      refine ⟨fun h x hx y hy hxy ↦ ?_, fun h x hx y hy hxy ↦
        mul_le_mul_of_nonpos_left (h hx hy hxy) hc.le⟩
      exact le_of_mul_le_mul_left (by simpa [neg_mul] using neg_le_neg (h hx hy hxy)) hpos
    have ha : AntitoneOn (fun t ↦ c * f t) J ↔ MonotoneOn f J := by
      refine ⟨fun h x hx y hy hxy ↦ ?_, fun h x hx y hy hxy ↦
        mul_le_mul_of_nonpos_left (h hx hy hxy) hc.le⟩
      exact le_of_mul_le_mul_left (by simpa [neg_mul] using neg_le_neg (h hx hy hxy)) hpos
    rw [sgn_of_neg hc, neg_one_mul]
    exact (twoPropSign_congr hm ha).trans (twoPropSign_swap _ _)
  · simp
  · have hm : MonotoneOn (fun t ↦ c * f t) J ↔ MonotoneOn f J :=
      ⟨fun h x hx y hy hxy ↦ le_of_mul_le_mul_left (h hx hy hxy) hc,
        fun h x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (h hx hy hxy) hc.le⟩
    have ha : AntitoneOn (fun t ↦ c * f t) J ↔ AntitoneOn f J :=
      ⟨fun h x hx y hy hxy ↦ le_of_mul_le_mul_left (h hx hy hxy) hc,
        fun h x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (h hx hy hxy) hc.le⟩
    rw [sgn_of_pos hc, one_mul]
    exact twoPropSign_congr hm ha

/-- Global monotonicity direction of $f : \alpha \to \mathbb{R}$ on all of $\alpha$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def monotonicitySign {α : Type*} [Preorder α] (f : α → ℝ) : ℝ :=
  monotonicitySignOn Set.univ f

/-- Unfolding identity for `monotonicitySign`. -/
theorem monotonicitySign_def {α : Type*} [Preorder α] (f : α → ℝ) :
    monotonicitySign f = monotonicitySignOn Set.univ f :=
  rfl

/-- Bridge rewriting `monotonicitySignOn Set.univ` to `monotonicitySign`. -/
theorem monotonicitySignOn_univ {α : Type*} [Preorder α] (f : α → ℝ) :
    monotonicitySignOn Set.univ f = monotonicitySign f :=
  rfl

/-- Characterization of when `monotonicitySign f = 1`. -/
theorem monotonicitySign_eq_one_iff {α : Type*} [Preorder α] {f : α → ℝ} :
    monotonicitySign f = 1 ↔ Monotone f ∧ ¬ Antitone f := by
  rw [monotonicitySign_def, monotonicitySignOn_eq_one_iff, monotoneOn_univ, antitoneOn_univ]

/-- Characterization of when `monotonicitySign f = -1`. -/
theorem monotonicitySign_eq_neg_one_iff {α : Type*} [Preorder α] {f : α → ℝ} :
    monotonicitySign f = -1 ↔ Antitone f ∧ ¬ Monotone f := by
  rw [monotonicitySign_def, monotonicitySignOn_eq_neg_one_iff, monotoneOn_univ, antitoneOn_univ]

/-- Characterization of when `monotonicitySign f = 0`. -/
theorem monotonicitySign_eq_zero_iff {α : Type*} [Preorder α] {f : α → ℝ} :
    monotonicitySign f = 0 ↔ (Monotone f ↔ Antitone f) := by
  rw [monotonicitySign_def, monotonicitySignOn_eq_zero_iff, monotoneOn_univ, antitoneOn_univ]

/-- Constant functions have global monotonicity sign $0$. -/
@[simp]
theorem monotonicitySign_const {α : Type*} [Preorder α] (c : ℝ) :
    monotonicitySign (fun _ : α ↦ c) = 0 :=
  monotonicitySignOn_const Set.univ c

/-- Negating a function negates its global monotonicity sign. -/
@[simp]
theorem monotonicitySign_neg {α : Type*} [Preorder α] (f : α → ℝ) :
    monotonicitySign (fun t ↦ -f t) = -monotonicitySign f :=
  monotonicitySignOn_neg Set.univ f

/-- Uniform monotonicity direction of a parameter-indexed kernel family $K : \beta \to \alpha \to
\mathbb{R}$ over $\lambda \in \Lambda$ on support $J \subseteq \alpha$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def familyMonotonicitySignOn {β α : Type*} [Preorder α] (Λ : Set β) (J : Set α)
    (K : β → α → ℝ) : ℝ :=
  twoPropSign (∀ l ∈ Λ, MonotoneOn (K l) J) (∀ l ∈ Λ, AntitoneOn (K l) J)

/-- Unfolding identity for `familyMonotonicitySignOn`. -/
theorem familyMonotonicitySignOn_def {β α : Type*} [Preorder α] (Λ : Set β) (J : Set α)
    (K : β → α → ℝ) :
    familyMonotonicitySignOn Λ J K =
      by
        classical
        exact if (∀ l ∈ Λ, MonotoneOn (K l) J) ∧ ¬ (∀ l ∈ Λ, AntitoneOn (K l) J) then 1
          else if (∀ l ∈ Λ, AntitoneOn (K l) J) ∧ ¬ (∀ l ∈ Λ, MonotoneOn (K l) J) then -1
          else 0 := by
  classical
  rfl

/-- Over a singleton parameter set, `familyMonotonicitySignOn` reduces to `monotonicitySignOn`. -/
@[simp]
theorem familyMonotonicitySignOn_singleton {β α : Type*} [Preorder α] (l : β) (J : Set α)
    (K : β → α → ℝ) :
    familyMonotonicitySignOn {l} J K = monotonicitySignOn J (K l) := by
  classical
  simp [familyMonotonicitySignOn_def, monotonicitySignOn_def]

/-- For a nonempty parameter set $\Lambda$, a parameter-independent family has the same
monotonicity sign as its common profile. -/
theorem familyMonotonicitySignOn_const {β α : Type*} [Preorder α] {Λ : Set β} (hΛ : Λ.Nonempty)
    (J : Set α) (f : α → ℝ) :
    familyMonotonicitySignOn Λ J (fun _ ↦ f) = monotonicitySignOn J f := by
  obtain ⟨l₀, hl₀⟩ := hΛ
  have hm : (∀ l ∈ Λ, MonotoneOn f J) ↔ MonotoneOn f J :=
    ⟨fun h ↦ h l₀ hl₀, fun h _ _ ↦ h⟩
  have ha : (∀ l ∈ Λ, AntitoneOn f J) ↔ AntitoneOn f J :=
    ⟨fun h ↦ h l₀ hl₀, fun h _ _ ↦ h⟩
  exact twoPropSign_congr hm ha

/-- A family of strictly increasing functions on a nontrivial linearly ordered set over a nonempty
parameter domain has family monotonicity sign $1$. -/
theorem familyMonotonicitySignOn_of_strictMonoOn {β α : Type*} [LinearOrder α] {Λ : Set β}
    (hΛ : Λ.Nonempty) {J : Set α} (hJ : J.Nontrivial) {K : β → α → ℝ}
    (hK : ∀ l ∈ Λ, StrictMonoOn (K l) J) :
    familyMonotonicitySignOn Λ J K = 1 := by
  classical
  obtain ⟨l₀, hl₀⟩ := hΛ
  have hm : ∀ l ∈ Λ, MonotoneOn (K l) J := fun l hl ↦ (hK l hl).monotoneOn
  have hna : ¬ ∀ l ∈ Λ, AntitoneOn (K l) J := by
    intro ha
    have h1 := monotonicitySignOn_of_strictMonoOn hJ (hK l₀ hl₀)
    rw [monotonicitySignOn_eq_one_iff] at h1
    exact h1.2 (ha l₀ hl₀)
  rw [familyMonotonicitySignOn_def]
  exact ite_eq_left ⟨hm, hna⟩

/-- A family of strictly decreasing functions on a nontrivial linearly ordered set over a nonempty
parameter domain has family monotonicity sign $-1$. -/
theorem familyMonotonicitySignOn_of_strictAntiOn {β α : Type*} [LinearOrder α] {Λ : Set β}
    (hΛ : Λ.Nonempty) {J : Set α} (hJ : J.Nontrivial) {K : β → α → ℝ}
    (hK : ∀ l ∈ Λ, StrictAntiOn (K l) J) :
    familyMonotonicitySignOn Λ J K = -1 := by
  classical
  obtain ⟨l₀, hl₀⟩ := hΛ
  have ha : ∀ l ∈ Λ, AntitoneOn (K l) J := fun l hl ↦ (hK l hl).antitoneOn
  have hnm : ¬ ∀ l ∈ Λ, MonotoneOn (K l) J := by
    intro hm
    have h1 := monotonicitySignOn_of_strictAntiOn hJ (hK l₀ hl₀)
    rw [monotonicitySignOn_eq_neg_one_iff] at h1
    exact h1.2 (hm l₀ hl₀)
  rw [familyMonotonicitySignOn_def, ite_eq_right (fun h ↦ hnm h.1), ite_eq_left ⟨ha, hnm⟩]

/-- Negating a kernel family negates its family monotonicity sign. -/
@[simp]
theorem familyMonotonicitySignOn_neg {β α : Type*} [Preorder α] (Λ : Set β) (J : Set α)
    (K : β → α → ℝ) :
    familyMonotonicitySignOn Λ J (fun l t ↦ -K l t) = -familyMonotonicitySignOn Λ J K := by
  have hm : (∀ l ∈ Λ, MonotoneOn (fun t ↦ -K l t) J) ↔ ∀ l ∈ Λ, AntitoneOn (K l) J :=
    forall₂_congr fun l _ ↦
      ⟨fun h x hx y hy hxy ↦ neg_le_neg_iff.mp (h hx hy hxy),
        fun h x hx y hy hxy ↦ neg_le_neg (h hx hy hxy)⟩
  have ha : (∀ l ∈ Λ, AntitoneOn (fun t ↦ -K l t) J) ↔ ∀ l ∈ Λ, MonotoneOn (K l) J :=
    forall₂_congr fun l _ ↦
      ⟨fun h x hx y hy hxy ↦ neg_le_neg_iff.mp (h hx hy hxy),
        fun h x hx y hy hxy ↦ neg_le_neg (h hx hy hxy)⟩
  exact (twoPropSign_congr hm ha).trans (twoPropSign_swap _ _)

/-! ### 2. Weight Integrals, Kernels, Induced Laws, and Likelihood Ratios -/

section WeightsAndLaws

variable {α : Type*}

/-- Two-parameter weight integral $\Phi(\lambda, \theta) = \int_J w_{\lambda, \theta}(t)\,
\mathrm{d}\mu(t)$, specializing to series $\sum_{n \in J} w_{\lambda, \theta}(n)$ when $\mu$ is
counting measure. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightIntegral [MeasurableSpace α] (μ : Measure α) (J : Set α)
    (w : ℝ → ℝ → α → ℝ) (l θ : ℝ) : ℝ :=
  ∫ t in J, w l θ t ∂μ

/-- Unfolding identity for `weightIntegral`. -/
theorem weightIntegral_def [MeasurableSpace α] (μ : Measure α) (J : Set α) (w : ℝ → ℝ → α → ℝ)
    (l θ : ℝ) :
    weightIntegral μ J w l θ = ∫ t in J, w l θ t ∂μ :=
  rfl

/-- For counting measure on `ℕ` over `Set.univ`, `weightIntegral` equals the infinite series
`∑' n : ℕ, w l θ n`. -/
theorem weightIntegral_count_univ (w : ℝ → ℝ → ℕ → ℝ) (l θ : ℝ) :
    weightIntegral Measure.count Set.univ w l θ = ∑' n : ℕ, w l θ n := by
  rw [weightIntegral_def, Measure.restrict_univ]
  simpa [Measure.count] using
    integral_sum_dirac (E := ℝ) (f := w l θ) (x := id) (c := fun _ : ℕ ↦ (1 : ℝ≥0∞))
      (fun _ ↦ ENNReal.one_ne_top)

/-- Strict positivity of `weightIntegral` when $J$ has positive $\mu$-measure and $w_{\lambda,
\theta}$ is integrable and strictly positive on $J$. -/
theorem weightIntegral_pos [MeasurableSpace α] {μ : Measure α} {J : Set α} (hJ : MeasurableSet J)
    (hμJ : 0 < μ J) {w : ℝ → ℝ → α → ℝ} {l θ : ℝ} (hint : IntegrableOn (w l θ) J μ)
    (hw : ∀ t ∈ J, 0 < w l θ t) :
    0 < weightIntegral μ J w l θ := by
  rw [weightIntegral_def]
  have hnn : 0 ≤ᵐ[μ.restrict J] w l θ :=
    (ae_restrict_mem hJ).mono fun t ht ↦ (hw t ht).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : J ⊆ Function.support (w l θ) ∩ J := fun t ht ↦ ⟨(hw t ht).ne', ht⟩
  exact hμJ.trans_le (measure_mono hsub)

/-- One-parameter weight integral $\Phi(\lambda) = \int_J w_\lambda(t)\,\mathrm{d}\mu(t)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def oneParamIntegral [MeasurableSpace α] (μ : Measure α) (J : Set α)
    (w : ℝ → α → ℝ) (l : ℝ) : ℝ :=
  ∫ t in J, w l t ∂μ

/-- Unfolding identity for `oneParamIntegral`. -/
theorem oneParamIntegral_def [MeasurableSpace α] (μ : Measure α) (J : Set α) (w : ℝ → α → ℝ)
    (l : ℝ) :
    oneParamIntegral μ J w l = ∫ t in J, w l t ∂μ :=
  rfl

/-- Bridge expressing `oneParamIntegral` as `weightIntegral` with dummy second parameter. -/
theorem oneParamIntegral_eq_weightIntegral [MeasurableSpace α] (μ : Measure α) (J : Set α)
    (w : ℝ → α → ℝ) (l : ℝ) :
    oneParamIntegral μ J w l = weightIntegral μ J (fun r _ t ↦ w r t) l 0 :=
  rfl

/-- For counting measure on `ℕ` over `Set.univ`, `oneParamIntegral` equals `∑' n : ℕ, w l n`. -/
theorem oneParamIntegral_count_univ (w : ℝ → ℕ → ℝ) (l : ℝ) :
    oneParamIntegral Measure.count Set.univ w l = ∑' n : ℕ, w l n :=
  weightIntegral_count_univ (fun r _ n ↦ w r n) l 0

/-- Strict positivity of `oneParamIntegral` on a set of positive measure. -/
theorem oneParamIntegral_pos [MeasurableSpace α] {μ : Measure α} {J : Set α}
    (hJ : MeasurableSet J) (hμJ : 0 < μ J) {w : ℝ → α → ℝ} {l : ℝ}
    (hint : IntegrableOn (w l) J μ) (hw : ∀ t ∈ J, 0 < w l t) :
    0 < oneParamIntegral μ J w l := by
  rw [oneParamIntegral_eq_weightIntegral]
  exact weightIntegral_pos hJ hμJ hint hw

/-- The $\lambda$-kernel $K_\lambda(t) = \partial_\lambda \log w_{\lambda, \theta}(t)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lambdaKernel (w : ℝ → ℝ → α → ℝ) (l θ : ℝ) (t : α) : ℝ :=
  deriv (fun r ↦ Real.log (w r θ t)) l

/-- Unfolding identity for `lambdaKernel`. -/
theorem lambdaKernel_def (w : ℝ → ℝ → α → ℝ) (l θ : ℝ) (t : α) :
    lambdaKernel w l θ t = deriv (fun r ↦ Real.log (w r θ t)) l :=
  rfl

/-- Evaluation simp lemma for `lambdaKernel`. -/
@[simp, grind =]
theorem lambdaKernel_apply (w : ℝ → ℝ → α → ℝ) (l θ : ℝ) (t : α) :
    lambdaKernel w l θ t = deriv (fun r ↦ Real.log (w r θ t)) l :=
  rfl

/-- The $\theta$-kernel $L_\theta(t) = \partial_\theta \log w_{\lambda, \theta}(t)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def thetaKernel (w : ℝ → ℝ → α → ℝ) (l θ : ℝ) (t : α) : ℝ :=
  deriv (fun r ↦ Real.log (w l r t)) θ

/-- Unfolding identity for `thetaKernel`. -/
theorem thetaKernel_def (w : ℝ → ℝ → α → ℝ) (l θ : ℝ) (t : α) :
    thetaKernel w l θ t = deriv (fun r ↦ Real.log (w l r t)) θ :=
  rfl

/-- Evaluation simp lemma for `thetaKernel`. -/
@[simp, grind =]
theorem thetaKernel_apply (w : ℝ → ℝ → α → ℝ) (l θ : ℝ) (t : α) :
    thetaKernel w l θ t = deriv (fun r ↦ Real.log (w l r t)) θ :=
  rfl

/-- The one-parameter kernel $K_\lambda(t) = \partial_\lambda \log w_\lambda(t)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def oneParamKernel (w : ℝ → α → ℝ) (l : ℝ) (t : α) : ℝ :=
  deriv (fun r ↦ Real.log (w r t)) l

/-- Unfolding identity for `oneParamKernel`. -/
theorem oneParamKernel_def (w : ℝ → α → ℝ) (l : ℝ) (t : α) :
    oneParamKernel w l t = deriv (fun r ↦ Real.log (w r t)) l :=
  rfl

/-- Evaluation simp lemma for `oneParamKernel`. -/
@[simp, grind =]
theorem oneParamKernel_apply (w : ℝ → α → ℝ) (l : ℝ) (t : α) :
    oneParamKernel w l t = deriv (fun r ↦ Real.log (w r t)) l :=
  rfl

/-- `lambdaKernel` equals $(\partial_\lambda w_{\lambda, \theta}(t)) / w_{\lambda, \theta}(t)$ for
positive differentiable weights. -/
theorem lambdaKernel_eq_deriv_div {w : ℝ → ℝ → α → ℝ} {l θ : ℝ} {t : α} (hw : 0 < w l θ t)
    (hd : DifferentiableAt ℝ (fun r ↦ w r θ t) l) :
    lambdaKernel w l θ t = deriv (fun r ↦ w r θ t) l / w l θ t := by
  rw [lambdaKernel_def, deriv.log hd hw.ne']

/-- Score identity rewriting $\partial_\lambda w_{\lambda, \theta}(t)$ as
$K_\lambda(t)\, w_{\lambda, \theta}(t)$. -/
theorem deriv_weight_eq_lambdaKernel_mul {w : ℝ → ℝ → α → ℝ} {l θ : ℝ} {t : α} (hw : 0 < w l θ t)
    (hd : DifferentiableAt ℝ (fun r ↦ w r θ t) l) :
    deriv (fun r ↦ w r θ t) l = lambdaKernel w l θ t * w l θ t := by
  rw [lambdaKernel_eq_deriv_div hw hd, div_mul_cancel₀ _ hw.ne']

/-- `thetaKernel` equals $(\partial_\theta w_{\lambda, \theta}(t)) / w_{\lambda, \theta}(t)$ for
positive differentiable weights. -/
theorem thetaKernel_eq_deriv_div {w : ℝ → ℝ → α → ℝ} {l θ : ℝ} {t : α} (hw : 0 < w l θ t)
    (hd : DifferentiableAt ℝ (fun r ↦ w l r t) θ) :
    thetaKernel w l θ t = deriv (fun r ↦ w l r t) θ / w l θ t := by
  rw [thetaKernel_def, deriv.log hd hw.ne']

/-- Score identity rewriting $\partial_\theta w_{\lambda, \theta}(t)$ as
$L_\theta(t)\, w_{\lambda, \theta}(t)$. -/
theorem deriv_weight_theta_eq_thetaKernel_mul {w : ℝ → ℝ → α → ℝ} {l θ : ℝ} {t : α}
    (hw : 0 < w l θ t) (hd : DifferentiableAt ℝ (fun r ↦ w l r t) θ) :
    deriv (fun r ↦ w l r t) θ = thetaKernel w l θ t * w l θ t := by
  rw [thetaKernel_eq_deriv_div hw hd, div_mul_cancel₀ _ hw.ne']

/-- `oneParamKernel` equals $(\partial_\lambda w_\lambda(t)) / w_\lambda(t)$ for positive
differentiable weights. -/
theorem oneParamKernel_eq_deriv_div {w : ℝ → α → ℝ} {l : ℝ} {t : α} (hw : 0 < w l t)
    (hd : DifferentiableAt ℝ (fun r ↦ w r t) l) :
    oneParamKernel w l t = deriv (fun r ↦ w r t) l / w l t := by
  rw [oneParamKernel_def, deriv.log hd hw.ne']

/-- Score identity rewriting $\partial_\lambda w_\lambda(t)$ as
$K_\lambda(t)\, w_\lambda(t)$. -/
theorem deriv_oneParamWeight_eq_oneParamKernel_mul {w : ℝ → α → ℝ} {l : ℝ} {t : α}
    (hw : 0 < w l t) (hd : DifferentiableAt ℝ (fun r ↦ w r t) l) :
    deriv (fun r ↦ w r t) l = oneParamKernel w l t * w l t := by
  rw [oneParamKernel_eq_deriv_div hw hd, div_mul_cancel₀ _ hw.ne']

/-- Bridge expressing `oneParamKernel` as `lambdaKernel` with dummy second parameter. -/
theorem oneParamKernel_eq_lambdaKernel (w : ℝ → α → ℝ) (l : ℝ) (t : α) :
    oneParamKernel w l t = lambdaKernel (fun r _ s ↦ w r s) l 0 t :=
  rfl

/-- Normalized probability density $p_\theta(t) = \mathbf{1}_J(t)\, w_{\lambda, \theta}(t) /
\Phi(\lambda, \theta)$ with respect to $\mu$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def inducedDensity [MeasurableSpace α] (μ : Measure α) (J : Set α)
    (w : ℝ → ℝ → α → ℝ) (l θ : ℝ) (t : α) : ℝ := by
  classical
  exact if t ∈ J then w l θ t / weightIntegral μ J w l θ else 0

/-- Unfolding identity for `inducedDensity`. -/
theorem inducedDensity_def [MeasurableSpace α] (μ : Measure α) (J : Set α) (w : ℝ → ℝ → α → ℝ)
    (l θ : ℝ) (t : α) :
    inducedDensity μ J w l θ t =
      by
        classical
        exact if t ∈ J then w l θ t / weightIntegral μ J w l θ else 0 :=
  rfl

/-- Evaluation of `inducedDensity` at a point of $J$. -/
@[simp]
theorem inducedDensity_of_mem [MeasurableSpace α] {μ : Measure α} {J : Set α}
    {w : ℝ → ℝ → α → ℝ} {l θ : ℝ} {t : α} (ht : t ∈ J) :
    inducedDensity μ J w l θ t = w l θ t / weightIntegral μ J w l θ := by
  classical
  simp [inducedDensity, ht]

/-- Evaluation of `inducedDensity` outside $J$. -/
@[simp]
theorem inducedDensity_of_notMem [MeasurableSpace α] {μ : Measure α} {J : Set α}
    {w : ℝ → ℝ → α → ℝ} {l θ : ℝ} {t : α} (ht : t ∉ J) :
    inducedDensity μ J w l θ t = 0 := by
  classical
  simp [inducedDensity, ht]

/-- Induced probability measure $P_\theta(\mathrm{d}t) = \frac{w_{\lambda, \theta}(t)}{\Phi(\lambda,
\theta)}\,\mathrm{d}\mu|_J(t)$ on $J$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def inducedLaw [MeasurableSpace α] (μ : Measure α) (J : Set α)
    (w : ℝ → ℝ → α → ℝ) (l θ : ℝ) : Measure α :=
  (μ.restrict J).withDensity (fun t ↦ ENNReal.ofReal (w l θ t / weightIntegral μ J w l θ))

/-- Unfolding identity for `inducedLaw`. -/
theorem inducedLaw_def [MeasurableSpace α] (μ : Measure α) (J : Set α) (w : ℝ → ℝ → α → ℝ)
    (l θ : ℝ) :
    inducedLaw μ J w l θ =
      (μ.restrict J).withDensity (fun t ↦ ENNReal.ofReal (w l θ t / weightIntegral μ J w l θ)) :=
  rfl

/-- Induced probability measure $P_\lambda$ for a one-parameter weight $w_\lambda$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def oneParamLaw [MeasurableSpace α] (μ : Measure α) (J : Set α) (w : ℝ → α → ℝ)
    (l : ℝ) : Measure α :=
  inducedLaw μ J (fun r _ t ↦ w r t) l 0

/-- Unfolding identity for `oneParamLaw`. -/
theorem oneParamLaw_def [MeasurableSpace α] (μ : Measure α) (J : Set α) (w : ℝ → α → ℝ) (l : ℝ) :
    oneParamLaw μ J w l = inducedLaw μ J (fun r _ t ↦ w r t) l 0 :=
  rfl

/-- The induced law assigns mass $0$ to the complement of $J$. -/
theorem inducedLaw_compl_eq_zero [MeasurableSpace α] {μ : Measure α} {J : Set α}
    (hJ : MeasurableSet J) (w : ℝ → ℝ → α → ℝ) (l θ : ℝ) :
    inducedLaw μ J w l θ Jᶜ = 0 := by
  rw [inducedLaw_def, withDensity_apply _ hJ.compl, Measure.restrict_restrict hJ.compl,
    compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

/-- The one-parameter induced law assigns mass $0$ to the complement of $J$. -/
theorem oneParamLaw_compl_eq_zero [MeasurableSpace α] {μ : Measure α} {J : Set α}
    (hJ : MeasurableSet J) (w : ℝ → α → ℝ) (l : ℝ) :
    oneParamLaw μ J w l Jᶜ = 0 :=
  inducedLaw_compl_eq_zero hJ (fun r _ t ↦ w r t) l 0

/-- When $w_{\lambda, \theta}$ is nonnegative and integrable on $J$ with positive normalizing
integral $\Phi(\lambda, \theta) > 0$, `inducedLaw μ J w l θ` is a probability measure. -/
theorem isProbabilityMeasure_inducedLaw [MeasurableSpace α] {μ : Measure α} {J : Set α}
    (hJ : MeasurableSet J) {w : ℝ → ℝ → α → ℝ} {l θ : ℝ} (hint : IntegrableOn (w l θ) J μ)
    (hΦ : 0 < weightIntegral μ J w l θ) (hw : ∀ t ∈ J, 0 ≤ w l θ t) :
    IsProbabilityMeasure (inducedLaw μ J w l θ) := by
  refine ⟨?_⟩
  rw [inducedLaw_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hdiv_int : IntegrableOn (fun t ↦ w l θ t / weightIntegral μ J w l θ) J μ :=
    hint.div_const _
  have hnn : 0 ≤ᵐ[μ.restrict J] fun t ↦ w l θ t / weightIntegral μ J w l θ :=
    (ae_restrict_mem hJ).mono fun t ht ↦ div_nonneg (hw t ht) hΦ.le
  rw [← ofReal_integral_eq_lintegral_ofReal hdiv_int hnn, integral_div, ← weightIntegral_def,
    div_self hΦ.ne', ENNReal.ofReal_one]

/-- When $w_\lambda$ is nonnegative and integrable on $J$ with positive normalizing integral,
`oneParamLaw μ J w l` is a probability measure. -/
theorem isProbabilityMeasure_oneParamLaw [MeasurableSpace α] {μ : Measure α} {J : Set α}
    (hJ : MeasurableSet J) {w : ℝ → α → ℝ} {l : ℝ} (hint : IntegrableOn (w l) J μ)
    (hΦ : 0 < oneParamIntegral μ J w l) (hw : ∀ t ∈ J, 0 ≤ w l t) :
    IsProbabilityMeasure (oneParamLaw μ J w l) :=
  isProbabilityMeasure_inducedLaw hJ hint hΦ hw

/-- Expectation under `inducedLaw` written as an integral over $(J, \mu)$ against normalized
weights. -/
theorem integral_inducedLaw [MeasurableSpace α] {μ : Measure α} {J : Set α} (hJ : MeasurableSet J)
    {w : ℝ → ℝ → α → ℝ} {l θ : ℝ} (hwm : AEStronglyMeasurable (w l θ) (μ.restrict J))
    (hw : ∀ t ∈ J, 0 ≤ w l θ t) (hΦ : 0 ≤ weightIntegral μ J w l θ) (h : α → ℝ) :
    ∫ t, h t ∂(inducedLaw μ J w l θ) =
      (weightIntegral μ J w l θ)⁻¹ * ∫ t in J, h t * w l θ t ∂μ := by
  rw [inducedLaw_def]
  have hf_meas : AEMeasurable (fun t ↦ ENNReal.ofReal (w l θ t / weightIntegral μ J w l θ))
      (μ.restrict J) :=
    (hwm.aemeasurable.div_const _).ennreal_ofReal
  have hf_top : ∀ᵐ t ∂(μ.restrict J),
      ENNReal.ofReal (w l θ t / weightIntegral μ J w l θ) < (∞ : ℝ≥0∞) :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf_meas hf_top, ← integral_const_mul]
  refine integral_congr_ae ((ae_restrict_mem hJ).mono fun t ht ↦ ?_)
  have hnn : 0 ≤ w l θ t / weightIntegral μ J w l θ := div_nonneg (hw t ht) hΦ
  change (ENNReal.ofReal (w l θ t / weightIntegral μ J w l θ)).toReal • h t =
    (weightIntegral μ J w l θ)⁻¹ * (h t * w l θ t)
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
  ring

/-- Expectation under `inducedLaw` written directly with $h(t)\, (w_{\lambda, \theta}(t) /
\Phi(\lambda, \theta))$ inside the set integral. -/
theorem integral_inducedLaw_eq_setIntegral_div [MeasurableSpace α] {μ : Measure α} {J : Set α}
    (hJ : MeasurableSet J) {w : ℝ → ℝ → α → ℝ} {l θ : ℝ}
    (hwm : AEStronglyMeasurable (w l θ) (μ.restrict J)) (hw : ∀ t ∈ J, 0 ≤ w l θ t)
    (hΦ : 0 ≤ weightIntegral μ J w l θ) (h : α → ℝ) :
    ∫ t, h t ∂(inducedLaw μ J w l θ) =
      ∫ t in J, h t * (w l θ t / weightIntegral μ J w l θ) ∂μ := by
  rw [integral_inducedLaw hJ hwm hw hΦ, ← integral_const_mul]
  refine integral_congr_ae ((ae_restrict_mem hJ).mono fun t _ ↦ ?_)
  ring

/-- Expectation under `oneParamLaw` written as an integral over $(J, \mu)$. -/
theorem integral_oneParamLaw [MeasurableSpace α] {μ : Measure α} {J : Set α}
    (hJ : MeasurableSet J) {w : ℝ → α → ℝ} {l : ℝ}
    (hwm : AEStronglyMeasurable (w l) (μ.restrict J)) (hw : ∀ t ∈ J, 0 ≤ w l t)
    (hΦ : 0 ≤ oneParamIntegral μ J w l) (h : α → ℝ) :
    ∫ t, h t ∂(oneParamLaw μ J w l) =
      (oneParamIntegral μ J w l)⁻¹ * ∫ t in J, h t * w l t ∂μ :=
  integral_inducedLaw (w := fun r _ t ↦ w r t) hJ hwm hw hΦ h

/-- Integrability with respect to `inducedLaw` is equivalent to integrability of $h(t)\,
w_{\lambda, \theta}(t)$ on $(J, \mu)$. -/
theorem integrable_inducedLaw_iff [MeasurableSpace α] {μ : Measure α} {J : Set α}
    (hJ : MeasurableSet J) {w : ℝ → ℝ → α → ℝ} {l θ : ℝ} (hΦ : 0 < weightIntegral μ J w l θ)
    (hw : ∀ t ∈ J, 0 ≤ w l θ t) (hwm : AEStronglyMeasurable (w l θ) (μ.restrict J))
    {h : α → ℝ} :
    Integrable h (inducedLaw μ J w l θ) ↔ IntegrableOn (fun t ↦ h t * w l θ t) J μ := by
  rw [inducedLaw_def]
  have hf_meas : AEMeasurable (fun t ↦ ENNReal.ofReal (w l θ t / weightIntegral μ J w l θ))
      (μ.restrict J) :=
    (hwm.aemeasurable.div_const _).ennreal_ofReal
  have hf_top : ∀ᵐ t ∂(μ.restrict J),
      ENNReal.ofReal (w l θ t / weightIntegral μ J w l θ) < (∞ : ℝ≥0∞) :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul₀' hf_meas hf_top]
  have hcongr : (fun t ↦ (ENNReal.ofReal (w l θ t / weightIntegral μ J w l θ)).toReal • h t)
      =ᵐ[μ.restrict J] fun t ↦ (weightIntegral μ J w l θ)⁻¹ * (h t * w l θ t) := by
    filter_upwards [ae_restrict_mem hJ] with t ht
    rw [ENNReal.toReal_ofReal (div_nonneg (hw t ht) hΦ.le), smul_eq_mul]
    ring
  rw [integrable_congr hcongr, IntegrableOn]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hΦ.ne'))
    (fun t ↦ h t * w l θ t)

/-- Integrability with respect to `oneParamLaw` is equivalent to integrability of $h(t)\,
w_\lambda(t)$ on $(J, \mu)$. -/
theorem integrable_oneParamLaw_iff [MeasurableSpace α] {μ : Measure α} {J : Set α}
    (hJ : MeasurableSet J) {w : ℝ → α → ℝ} {l : ℝ} (hΦ : 0 < oneParamIntegral μ J w l)
    (hw : ∀ t ∈ J, 0 ≤ w l t) (hwm : AEStronglyMeasurable (w l) (μ.restrict J)) {h : α → ℝ} :
    Integrable h (oneParamLaw μ J w l) ↔ IntegrableOn (fun t ↦ h t * w l t) J μ :=
  integrable_inducedLaw_iff (w := fun r _ t ↦ w r t) hJ hΦ hw hwm

/-- Every index $n \in J$ with positive weight belongs to the topological support of the discrete
induced law on `ℕ`. -/
theorem mem_support_inducedLaw_count {J : Set ℕ} {w : ℝ → ℝ → ℕ → ℝ} {l θ : ℝ} {n : ℕ}
    (hn : n ∈ J) (hΦ : 0 < weightIntegral Measure.count J w l θ) (hwn : 0 < w l θ n) :
    n ∈ (inducedLaw Measure.count J w l θ).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have hnU : n ∈ U := mem_of_mem_nhds hU
  have hmeas : MeasurableSet ({n} : Set ℕ) := measurableSet_singleton n
  have hsub : ({n} : Set ℕ) ⊆ U := singleton_subset_iff.mpr hnU
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [inducedLaw_def, withDensity_apply _ hmeas, Measure.restrict_restrict hmeas,
    inter_eq_left.mpr (singleton_subset_iff.mpr hn), lintegral_singleton]
  simp only [Measure.count_singleton, mul_one, ENNReal.ofReal_pos]
  exact div_pos hwn hΦ

/-- Every point $t$ in an open support $J$ where $\mu$ gives positive mass to nonempty open sets and
$w_{\lambda, \theta}$ is continuous and positive belongs to the topological support of
`inducedLaw`. -/
theorem mem_support_inducedLaw_of_isOpen [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure] {J : Set α} (hJ : IsOpen J)
    {w : ℝ → ℝ → α → ℝ} {l θ : ℝ} {t : α} (ht : t ∈ J) (hΦ : 0 < weightIntegral μ J w l θ)
    (hc : ContinuousOn (w l θ) J) (hw : ∀ s ∈ J, 0 < w l θ s) :
    t ∈ (inducedLaw μ J w l θ).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hVU, hVopen, htV⟩ := mem_nhds_iff.mp hU
  have hnhds : {s | w l θ t / 2 < w l θ s} ∈ 𝓝[J] t :=
    (hc t ht).preimage_mem_nhdsWithin (Ioi_mem_nhds (half_lt_self (hw t ht)))
  obtain ⟨W, hWopen, htW, hWJ⟩ := mem_nhdsWithin.mp hnhds
  let O := V ∩ W ∩ J
  have hOopen : IsOpen O := (hVopen.inter hWopen).inter hJ
  have htO : t ∈ O := ⟨⟨htV, htW⟩, ht⟩
  have hOsubU : O ⊆ U := fun s hs ↦ hVU hs.1.1
  have hOsubJ : O ⊆ J := fun s hs ↦ hs.2
  refine lt_of_lt_of_le ?_ (measure_mono hOsubU)
  rw [inducedLaw_def, withDensity_apply _ hOopen.measurableSet,
    Measure.restrict_restrict hOopen.measurableSet, inter_eq_left.mpr hOsubJ]
  set c : ℝ≥0∞ := ENNReal.ofReal ((w l θ t / 2) / weightIntegral μ J w l θ)
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (div_pos (half_pos (hw t ht)) hΦ)
  have hμO_pos : 0 < μ O := hOopen.measure_pos μ ⟨t, htO⟩
  have hle : ∫⁻ _ in O, c ∂μ ≤
      ∫⁻ s in O, ENNReal.ofReal (w l θ s / weightIntegral μ J w l θ) ∂μ := by
    refine setLIntegral_mono' hOopen.measurableSet fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
    exact div_le_div_of_nonneg_right (hWJ ⟨hs.1.2, hs.2⟩).le hΦ.le
  rw [setLIntegral_const] at hle
  exact (ENNReal.mul_pos hc_pos.ne' hμO_pos.ne').trans_le hle

/-- Weight ratio $\ell_{\theta_1, \theta_2}(t) = w_{\lambda, \theta_1}(t) / w_{\lambda,
\theta_2}(t)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightRatio (w : ℝ → ℝ → α → ℝ) (l θ₁ θ₂ : ℝ) (t : α) : ℝ :=
  w l θ₁ t / w l θ₂ t

/-- Unfolding identity for `weightRatio`. -/
theorem weightRatio_def (w : ℝ → ℝ → α → ℝ) (l θ₁ θ₂ : ℝ) (t : α) :
    weightRatio w l θ₁ θ₂ t = w l θ₁ t / w l θ₂ t :=
  rfl

/-- Evaluation simp lemma for `weightRatio`. -/
@[simp, grind =]
theorem weightRatio_apply (w : ℝ → ℝ → α → ℝ) (l θ₁ θ₂ : ℝ) (t : α) :
    weightRatio w l θ₁ θ₂ t = w l θ₁ t / w l θ₂ t :=
  rfl

/-- Swapping $\theta_1$ and $\theta_2$ inverts `weightRatio`. -/
theorem weightRatio_inv (w : ℝ → ℝ → α → ℝ) (l θ₁ θ₂ : ℝ) (t : α) :
    weightRatio w l θ₂ θ₁ t = (weightRatio w l θ₁ θ₂ t)⁻¹ := by
  simp [weightRatio, inv_div]

/-- Proportionality identity between the ratio of normalized densities and `weightRatio`. -/
theorem inducedDensity_div_eq_mul_weightRatio [MeasurableSpace α] {μ : Measure α} {J : Set α}
    {w : ℝ → ℝ → α → ℝ} {l θ₁ θ₂ : ℝ} {t : α} (ht : t ∈ J)
    (hΦ₁ : weightIntegral μ J w l θ₁ ≠ 0) (hΦ₂ : weightIntegral μ J w l θ₂ ≠ 0) :
    inducedDensity μ J w l θ₁ t / inducedDensity μ J w l θ₂ t =
      (weightIntegral μ J w l θ₂ / weightIntegral μ J w l θ₁) * weightRatio w l θ₁ θ₂ t := by
  rw [inducedDensity_of_mem ht, inducedDensity_of_mem ht, weightRatio_def]
  field_simp [hΦ₁, hΦ₂]

/-- Radon–Nikodym likelihood-ratio identity: $\frac{\mathrm{d}P_{\theta_1}}{\mathrm{d}P_{\theta_2}}
(t) = \frac{\Phi(\lambda, \theta_2)}{\Phi(\lambda, \theta_1)}\,\ell_{\theta_1, \theta_2}(t)$ almost
everywhere with respect to $P_{\theta_2}$. -/
theorem rnDeriv_inducedLaw_ae_eq [MeasurableSpace α] {μ : Measure α} {J : Set α}
    (hJ : MeasurableSet J) [SigmaFinite (μ.restrict J)] {w : ℝ → ℝ → α → ℝ} {l θ₁ θ₂ : ℝ}
    (hw₁_meas : AEMeasurable (w l θ₁) (μ.restrict J))
    (hw₂_meas : AEMeasurable (w l θ₂) (μ.restrict J))
    (hΦ₁ : 0 < weightIntegral μ J w l θ₁) (hΦ₂ : 0 < weightIntegral μ J w l θ₂)
    (hw₂_pos : ∀ t ∈ J, 0 < w l θ₂ t) :
    (inducedLaw μ J w l θ₁).rnDeriv (inducedLaw μ J w l θ₂) =ᵐ[inducedLaw μ J w l θ₂]
      fun t ↦ ENNReal.ofReal
        ((weightIntegral μ J w l θ₂ / weightIntegral μ J w l θ₁) * weightRatio w l θ₁ θ₂ t) := by
  set ν := μ.restrict J
  set f₁ : α → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (w l θ₁ t / weightIntegral μ J w l θ₁)
  set f₂ : α → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (w l θ₂ t / weightIntegral μ J w l θ₂)
  have hf₁ : AEMeasurable f₁ ν := (hw₁_meas.div_const _).ennreal_ofReal
  have hf₂ : AEMeasurable f₂ ν := (hw₂_meas.div_const _).ennreal_ofReal
  have hf₁_top : ∀ᵐ t ∂ν, f₁ t ≠ (∞ : ℝ≥0∞) := ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top
  have hf₂_top : ∀ᵐ t ∂ν, f₂ t ≠ (∞ : ℝ≥0∞) := ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top
  have hf₂_ne_zero : ∀ᵐ t ∂ν, f₂ t ≠ 0 := by
    filter_upwards [ae_restrict_mem hJ] with t ht
    exact (ENNReal.ofReal_pos.mpr (div_pos (hw₂_pos t ht) hΦ₂)).ne'
  have : SigmaFinite (ν.withDensity f₁) := SigmaFinite.withDensity_of_ne_top hf₁_top
  have : SigmaFinite (ν.withDensity f₂) := SigmaFinite.withDensity_of_ne_top hf₂_top
  have hrn_right := Measure.rnDeriv_withDensity_right (ν.withDensity f₁) ν hf₂ hf₂_ne_zero hf₂_top
  have hrn_left := Measure.rnDeriv_withDensity_left (μ := ν) (ν := ν) hf₁ hf₁_top
  have hrn_self := Measure.rnDeriv_self ν
  have hae_ν : (ν.withDensity f₁).rnDeriv (ν.withDensity f₂) =ᵐ[ν]
      fun t ↦ ENNReal.ofReal
        ((weightIntegral μ J w l θ₂ / weightIntegral μ J w l θ₁) * weightRatio w l θ₁ θ₂ t) := by
    filter_upwards [hrn_right, hrn_left, hrn_self, ae_restrict_mem hJ] with t h1 h2 h3 ht
    rw [h1, h2, h3, mul_one]
    have hd₂_pos : 0 < w l θ₂ t / weightIntegral μ J w l θ₂ := div_pos (hw₂_pos t ht) hΦ₂
    by_cases hw₁_nn : 0 ≤ w l θ₁ t
    · rw [← ENNReal.ofReal_inv_of_pos hd₂_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hd₂_pos.le)]
      congr 1
      rw [weightRatio_def]
      field_simp [hΦ₁.ne', hΦ₂.ne', (hw₂_pos t ht).ne']
    · push Not at hw₁_nn
      have hd₁_neg : w l θ₁ t / weightIntegral μ J w l θ₁ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hw₁_nn.le hΦ₁.le
      have hrhs_neg : (weightIntegral μ J w l θ₂ / weightIntegral μ J w l θ₁) *
          weightRatio w l θ₁ θ₂ t ≤ 0 := by
        rw [weightRatio_def]
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hΦ₂.le hΦ₁.le)
          (div_nonpos_of_nonpos_of_nonneg hw₁_nn.le (hw₂_pos t ht).le)
      have hf₁_z : f₁ t = 0 := ENNReal.ofReal_eq_zero.mpr hd₁_neg
      have hrhs_z : ENNReal.ofReal ((weightIntegral μ J w l θ₂ / weightIntegral μ J w l θ₁) *
          weightRatio w l θ₁ θ₂ t) = 0 := ENNReal.ofReal_eq_zero.mpr hrhs_neg
      rw [hf₁_z, mul_zero, hrhs_z]
  exact (withDensity_absolutelyContinuous ν f₂).ae_eq hae_ν

end WeightsAndLaws

end Papers.arxiv_2607_02511
