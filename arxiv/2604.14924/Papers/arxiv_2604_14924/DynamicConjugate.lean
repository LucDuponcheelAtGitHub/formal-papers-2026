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

public import Papers.arxiv_2604_14924.BenchmarkUtility
public import Papers.arxiv_2604_14924.DualMultiplierRegularity

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Dynamic Conjugate Functions, Analytical Duality, and Section 6 Benchmark Verification

This module formalizes results from `main.tex`
(`arXiv:2604.14924v1`):

1. The dynamic conjugate function `dynConjFun` (`v(t, y)`), dynamic conjugate point
   `dynConjPoint` (`i(t, y)`), and dynamic conjugate dual point `dynConjDual` (`λ(t, x)`)
   together with their terminal-time identities at `t = T` (Definition 4.1,
   Eq. (4.1), Eq. (4.2)).
2. The analytical consistency and duality theorems (Theorem 4.2,
   Theorem 4.3(i),
   Eq. (5.9), Eq. (5.10), Eq. (5.13),
   Eq. (5.14), Eq. (5.15), Eq. (4.3)) in
   general value-function form for any `u : ℝ → ℝ → ℝ` and domain family `D : ℝ → Set ℝ` agreeing
   with `dualValueFun M U` on `D t`, together with specializations to `discountedDom L M` and the
   `L = 0` domain `dualDom 0 M`.
3. The complete Section 6 explicit `x`-variable formulas
   (Eq. (6.2), Eq. (6.5), Eq. (6.6),
   Eq. (6.7)) and direct verification of Theorems 4.2 and
   Theorem 4.3(i) on `benchmarkUtility` and the
   1-dimensional benchmark market `benchmarkMarket` (`T = 10, r = 0.05, μ = 0.086, σ = 0.3`).

## Main declarations

* `dynConjFun`, `IsDynConjMaximizer`, `dynConjPoint`, `IsDynConjDualMinimizer`, `dynConjDual`,
  and terminal identities `dynConjFun_terminal`, `dynConjPoint_terminal`, `dynConjDual_terminal`.
* `strictConvexOn_expectedUtilityConj`, `hasDerivAt_dualValueFun_comp_dualExpectation`,
  `deriv_dualValueFun_eq_chain_rule`.
* `isDynConjMaximizer_dualExpectation`, `existsUnique_isDynConjMaximizer`,
  `dynConjPoint_eq_dualExpectation`, `dynConjFun_eq_expectedUtilityConj`,
  `dynConjFun_eq_expectedRealVal_sub`, `hasDerivAt_dynConjFun`, `strictConvexOn_dynConjFun`,
  `isDynConjDualMinimizer_dualMultiplier`, `existsUnique_isDynConjDualMinimizer`,
  `dynConjDual_eq_dualMultiplier`, `hasDerivAt_valueFun_eq_dynConjDual`, and their
  `discountedDom L M` and `L = 0` (`dualDom 0 M`) specializations.
* `dualValueFun_benchmarkUtility`, `hasDerivAt_dualMultiplier_benchmarkUtility`,
  `deriv_dualMultiplier_benchmarkUtility`, `deriv_dualValueFun_benchmarkUtility_eq_ex_expanded`,
  `deriv_dualValueFun_benchmarkUtility_eq_ex`, `deriv_dualValueFun_benchmarkUtility`,
  `dynConjFun_benchmarkUtility`, `hasDerivAt_dynConjFun_benchmarkUtility`,
  `strictConvexOn_dynConjFun_benchmarkUtility`, `dynConjPoint_benchmarkUtility`,
  `dynConjDual_benchmarkUtility_eq_dualMultiplier`,
  `hasDerivAt_dualValueFun_benchmarkUtility_eq_dynConjDual`, and concrete `benchmarkMarket`
  verifications (`benchmarkMarket_dynConj_consistency`,
  `benchmarkMarket_lagrangeMultiplier_identity`, `benchmarkMarket_nonvacuity_witness`).

## Source correspondence

* Definition 4.1, Eq. (4.1), Eq. (4.2):
  `dynConjFun`, `IsDynConjMaximizer`, `dynConjPoint`, `IsDynConjDualMinimizer`, `dynConjDual`.
* Theorem 4.2, Eq. (5.9), Eq. (5.10):
  `dynConjFun_eq_expectedUtilityConj`, `dynConjFun_eq_expectedRealVal_sub`,
  `dynConjPoint_eq_dualExpectation`, `deriv_dualValueFun_eq_chain_rule`.
* Theorem 4.3(i), Eq. (5.13),
  Eq. (5.14), Eq. (5.15), Eq. (4.3):
  `hasDerivAt_dynConjFun`, `strictConvexOn_dynConjFun`, `dynConjDual_eq_dualMultiplier`,
  `hasDerivAt_valueFun_eq_dynConjDual`, `hasDerivAt_dualValueFun_comp_dualExpectation`.
* Section 6, Eq. (6.2), Eq. (6.5), Eq. (6.6),
  Eq. (6.7): Section 3 below.

## Formalization notes

See `Papers/arxiv_2604_14924/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory Set Topology

/-! ### 1. Dynamic Conjugate Functions -/

section DynamicConjugateDefs

/-- The dynamic conjugate function `v(t, y) = sup_{x ∈ D t} (u(t, x) - x y)` for `t < T`,
extended by `V(y)` at terminal time `t = T` (Eq. (4.1)). -/
def dynConjFun (U : ℝ → EReal) (T : ℝ) (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  if t < T then sSup ((fun x ↦ u t x - x * y) '' D t) else utilityConjReal U y

theorem dynConjFun_def (U : ℝ → EReal) (T : ℝ) (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) (t y : ℝ) :
    dynConjFun U T D u t y =
      if t < T then sSup ((fun x ↦ u t x - x * y) '' D t) else utilityConjReal U y := by rfl

theorem dynConjFun_of_lt (U : ℝ → EReal) {T : ℝ} (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) {t : ℝ}
    (ht : t < T) (y : ℝ) :
    dynConjFun U T D u t y = sSup ((fun x ↦ u t x - x * y) '' D t) := by
  simp [dynConjFun_def, ht]

/-- Terminal-time identity `v(T, y) = V(y)`. -/
theorem dynConjFun_terminal (U : ℝ → EReal) (T : ℝ) (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) (y : ℝ) :
    dynConjFun U T D u T y = utilityConjReal U y := by
  simp [dynConjFun_def]

/-- Maximizer predicate `x ∈ argmax_{z ∈ D} (u z - z y)` (Eq. (4.1)). -/
def IsDynConjMaximizer (D : Set ℝ) (u : ℝ → ℝ) (y x : ℝ) : Prop :=
  x ∈ D ∧ ∀ z ∈ D, u z - z * y ≤ u x - x * y

theorem isDynConjMaximizer_def (D : Set ℝ) (u : ℝ → ℝ) (y x : ℝ) :
    IsDynConjMaximizer D u y x ↔ x ∈ D ∧ ∀ z ∈ D, u z - z * y ≤ u x - x * y := Iff.rfl

/-- The dynamic conjugate point `i(t, y) = argmax_{x ∈ D t} (u(t, x) - x y)` for `t < T`,
extended by `I(y)` at terminal time `t = T` (Eq. (4.1)). -/
def dynConjPoint (U : ℝ → EReal) (T : ℝ) (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  if t < T then sInf {x : ℝ | IsDynConjMaximizer (D t) (u t) y x} else conjPoint U y

theorem dynConjPoint_def (U : ℝ → EReal) (T : ℝ) (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) (t y : ℝ) :
    dynConjPoint U T D u t y =
      if t < T then sInf {x : ℝ | IsDynConjMaximizer (D t) (u t) y x} else conjPoint U y := by rfl

theorem dynConjPoint_of_lt (U : ℝ → EReal) {T : ℝ} (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) {t : ℝ}
    (ht : t < T) (y : ℝ) :
    dynConjPoint U T D u t y = sInf {x : ℝ | IsDynConjMaximizer (D t) (u t) y x} := by
  simp [dynConjPoint_def, ht]

/-- Terminal-time identity `i(T, y) = I(y)`. -/
theorem dynConjPoint_terminal (U : ℝ → EReal) (T : ℝ) (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) (y : ℝ) :
    dynConjPoint U T D u T y = conjPoint U y := by
  simp [dynConjPoint_def]

/-- Dual minimizer predicate `y ∈ argmin_{w > 0} (v w + x w)` (Eq. (4.2)). -/
def IsDynConjDualMinimizer (v : ℝ → ℝ) (x y : ℝ) : Prop :=
  0 < y ∧ ∀ w : ℝ, 0 < w → v y + x * y ≤ v w + x * w

theorem isDynConjDualMinimizer_def (v : ℝ → ℝ) (x y : ℝ) :
    IsDynConjDualMinimizer v x y ↔ 0 < y ∧ ∀ w : ℝ, 0 < w → v y + x * y ≤ v w + x * w := Iff.rfl

/-- The dynamic conjugate dual point `λ(t, x) = argmin_{y > 0} (v(t, y) + x y)` for `t < T`,
extended by `Λ(x)` at terminal time `t = T` (Eq. (4.2)). -/
def dynConjDual (U : ℝ → EReal) (T : ℝ) (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  if t < T then sInf {y : ℝ | IsDynConjDualMinimizer (dynConjFun U T D u t) x y}
  else conjDualPoint U x

theorem dynConjDual_def (U : ℝ → EReal) (T : ℝ) (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    dynConjDual U T D u t x =
      if t < T then sInf {y : ℝ | IsDynConjDualMinimizer (dynConjFun U T D u t) x y}
      else conjDualPoint U x := by rfl

theorem dynConjDual_of_lt (U : ℝ → EReal) {T : ℝ} (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) {t : ℝ}
    (ht : t < T) (x : ℝ) :
    dynConjDual U T D u t x =
      sInf {y : ℝ | IsDynConjDualMinimizer (dynConjFun U T D u t) x y} := by
  simp [dynConjDual_def, ht]

/-- Terminal-time identity `λ(T, x) = Λ(x)`. -/
theorem dynConjDual_terminal (U : ℝ → EReal) (T : ℝ) (D : ℝ → Set ℝ) (u : ℝ → ℝ → ℝ) (x : ℝ) :
    dynConjDual U T D u T x = conjDualPoint U x := by
  simp [dynConjDual_def]

end DynamicConjugateDefs

/-! ### 2. Analytical Consistency, Strict Convexity, and Derivative Duality -/

section AnalyticalDuality

variable {d : ℕ}

/-- For `t < M.horizon` and `y > 0`, `g(t, y)` lies in `discountedDom L M t`. -/
theorem dualExpectation_mem_discountedDom (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ}
    (ht : t < M.horizon) (hy : 0 < y) :
    dualExpectation M U t y ∈ discountedDom L M t := by
  rw [← image_dualExpectation_Ioi M hU hInada hPoly hθ ht]
  exact ⟨y, hy, rfl⟩

/-- When `L = 0`, `discountedDom 0 M t = (0, ∞)`. -/
theorem discountedDom_zero_eq_Ioi (M : BlackScholesMarket d) (t : ℝ) :
    discountedDom 0 M t = Set.Ioi 0 := by
  simp [discountedDom_def 0 M]

/-- When `L = 0`, `dualDom 0 M = (0, ∞)`. -/
theorem dualDom_zero_eq_Ioi (M : BlackScholesMarket d) :
    dualDom 0 M = Set.Ioi 0 := by
  simp [dualDom_def 0 M]

/-- When `L = 0`, `dualExpectation M U t y > 0` for all `t < M.horizon` and `y > 0`. -/
theorem dualExpectation_pos_of_zero (M : BlackScholesMarket d) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ}
    (ht : t < M.horizon) (hy : 0 < y) :
    0 < dualExpectation M U t y := by
  have hmem := dualExpectation_mem_discountedDom M hU hInada hPoly hθ ht hy
  rwa [discountedDom_zero_eq_Ioi] at hmem

/-- If `D t ⊆ discountedDom L M t` contains `g(t, y)` for all `y > 0`, then
`D t = discountedDom L M t`. -/
theorem eq_discountedDom_of_subset_of_range (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {D : ℝ → Set ℝ} {t : ℝ}
    (ht : t < M.horizon) (hD_sub : D t ⊆ discountedDom L M t)
    (hD_range : ∀ y : ℝ, 0 < y → dualExpectation M U t y ∈ D t) :
    D t = discountedDom L M t := by
  refine Set.Subset.antisymm hD_sub ?_
  rw [← image_dualExpectation_Ioi M hU hInada hPoly hθ ht]
  rintro _ ⟨y, hy, rfl⟩
  exact hD_range y hy

private lemma dualValueFun_sub_mul_lt_of_ne (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t y z : ℝ}
    (ht : t < M.horizon) (hy : 0 < y) (hz : z ∈ discountedDom L M t)
    (hne : z ≠ dualExpectation M U t y) :
    dualValueFun M U t z - z * y <
      dualValueFun M U t (dualExpectation M U t y) - dualExpectation M U t y * y := by
  set x₀ : ℝ := dualExpectation M U t y
  have hx₀ : x₀ ∈ discountedDom L M t :=
    dualExpectation_mem_discountedDom M hU hInada hPoly hθ ht hy
  have hYx₀ : dualMultiplier M U t x₀ = y :=
    dualMultiplier_dualExpectation M hU hInada hPoly hθ ht hy
  have hanti := strictAntiOn_dualMultiplier M hU hInada hPoly hθ ht
  let f : ℝ → ℝ := fun w ↦ dualValueFun M U t w - w * y
  have hf : ∀ w ∈ discountedDom L M t, HasDerivAt f (dualMultiplier M U t w - y) w := fun w hw ↦ by
    simpa [f, one_mul] using (hasDerivAt_dualValueFun_x M hU hInada hPoly hθ ht hw).fun_sub
      ((hasDerivAt_id w).mul_const y)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Set.Icc z x₀ ⊆ discountedDom L M t := fun w hw ↦ by
      rw [mem_discountedDom_iff] at hz ⊢; exact lt_of_lt_of_le hz hw.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun w ↦ dualMultiplier M U t w - y) hlt
      (fun w hw ↦ (hf w (hsub hw)).continuousAt.continuousWithinAt)
      (fun w hw ↦ hf w (hsub (Set.Ioo_subset_Icc_self hw)))
    have hYc : y < dualMultiplier M U t c := by
      rw [← hYx₀]
      exact hanti (hsub (Set.Ioo_subset_Icc_self hc)) hx₀ hc.2
    have hpos : 0 < (f x₀ - f z) / (x₀ - z) := by linarith
    have hsub_pos : 0 < x₀ - z := sub_pos.mpr hlt
    have : 0 < f x₀ - f z := (div_pos_iff_of_pos_right hsub_pos).mp hpos
    dsimp only [f] at this
    linarith
  · have hsub : Set.Icc x₀ z ⊆ discountedDom L M t := fun w hw ↦ by
      rw [mem_discountedDom_iff] at hx₀ ⊢; exact lt_of_lt_of_le hx₀ hw.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun w ↦ dualMultiplier M U t w - y) hgt
      (fun w hw ↦ (hf w (hsub hw)).continuousAt.continuousWithinAt)
      (fun w hw ↦ hf w (hsub (Set.Ioo_subset_Icc_self hw)))
    have hYc : dualMultiplier M U t c < y := by
      rw [← hYx₀]
      exact hanti hx₀ (hsub (Set.Ioo_subset_Icc_self hc)) hc.1
    have hneg : (f z - f x₀) / (z - x₀) < 0 := by linarith
    have hsub_pos : 0 < z - x₀ := sub_pos.mpr hgt
    have hmul : (f z - f x₀) / (z - x₀) * (z - x₀) < 0 := mul_neg_of_neg_of_pos hneg hsub_pos
    rw [div_mul_cancel₀ _ hsub_pos.ne'] at hmul
    dsimp only [f] at hmul
    linarith

private lemma dualValueFun_sub_mul_le_expectedUtilityConj (M : BlackScholesMarket d)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t y z : ℝ}
    (ht : t < M.horizon) (hy : 0 < y) (hz : z ∈ discountedDom L M t) :
    dualValueFun M U t z - z * y ≤ expectedUtilityConj M U t y := by
  have hx₀ : dualExpectation M U t y ∈ discountedDom L M t :=
    dualExpectation_mem_discountedDom M hU hInada hPoly hθ ht hy
  have hval : dualValueFun M U t (dualExpectation M U t y) - dualExpectation M U t y * y =
      expectedUtilityConj M U t y := by
    rw [dualValueFun_eq_expectedUtilityConj_add M hU hInada hPoly hθ ht hx₀,
      dualMultiplier_dualExpectation M hU hInada hPoly hθ ht hy]
    ring
  rw [← hval]
  by_cases hne : z = dualExpectation M U t y
  · rw [hne]
  · exact (dualValueFun_sub_mul_lt_of_ne M hU hInada hPoly hθ ht hy hz hne).le

/-- Second `y`-derivative `\partial_{yy} v(t, y) = -\partial_y g(t, y)` of
`expectedUtilityConj M U t`. -/
theorem hasDerivAt_deriv_expectedUtilityConj (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ}
    (ht : t < M.horizon) (hy : 0 < y) :
    HasDerivAt (deriv (expectedUtilityConj M U t)) (-deriv (dualExpectation M U t) y) y := by
  have hdg : HasDerivAt (dualExpectation M U t) (deriv (dualExpectation M U t) y) y :=
    (((contDiffOn_dualExpectation M hU hInada hPoly hθ ht).contDiffAt
      (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
  refine hdg.neg.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with w hw
  exact (hasDerivAt_expectedUtilityConj M hU hInada hPoly hθ ht hw).deriv

/-- Strict positivity `\partial_{yy} v(t, y) > 0` for `t < M.horizon` and `y > 0`. -/
theorem deriv_deriv_expectedUtilityConj_pos (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ}
    (ht : t < M.horizon) (hy : 0 < y) :
    0 < deriv (deriv (expectedUtilityConj M U t)) y := by
  rw [(hasDerivAt_deriv_expectedUtilityConj M hU hInada hPoly hθ ht hy).deriv]
  exact neg_pos.mpr (deriv_dualExpectation_neg M hU hInada hPoly hθ ht hy)

/-- Strict convexity of `y ↦ expectedUtilityConj M U t y` on `(0, ∞)`. -/
theorem strictConvexOn_expectedUtilityConj (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ}
    (ht : t < M.horizon) :
    StrictConvexOn ℝ (Set.Ioi 0) (expectedUtilityConj M U t) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (fun y hy ↦ (hasDerivAt_expectedUtilityConj M hU hInada hPoly hθ ht hy).continuousAt
      |>.continuousWithinAt)
    fun y hy ↦ deriv_deriv_expectedUtilityConj_pos M hU hInada hPoly hθ ht hy

/-- Derivative duality `\partial_y [u(t, g(t, y))] = y \partial_y g(t, y)`
(Eq. (5.14)). -/
theorem hasDerivAt_dualValueFun_comp_dualExpectation (M : BlackScholesMarket d) {U : ℝ → EReal}
    {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ}
    (ht : t < M.horizon) (hy : 0 < y) :
    HasDerivAt (fun w ↦ dualValueFun M U t (dualExpectation M U t w))
      (y * deriv (dualExpectation M U t) y) y := by
  refine (hasDerivAt_expectedConcaveEnv_eq_mul_deriv_dualExpectation M hU hInada hPoly hθ ht hy)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with w hw
  rw [dualValueFun_def, dualMultiplier_dualExpectation M hU hInada hPoly hθ ht hw]

/-- Chain-rule formula `\partial_x u(t, x) = Y(t, x) \partial_x Y(t, x) \partial_y g(t, Y(t, x))`
(Eq. (5.9), Eq. (5.10),
Eq. (5.15)). -/
theorem deriv_dualValueFun_eq_chain_rule (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ}
    (ht : t < M.horizon) (hx : x ∈ discountedDom L M t) :
    deriv (dualValueFun M U t) x =
      dualMultiplier M U t x * deriv (dualMultiplier M U t) x *
        deriv (dualExpectation M U t) (dualMultiplier M U t x) := by
  have hy : 0 < dualMultiplier M U t x := dualMultiplier_pos M hU hInada hPoly hθ ht hx
  have hG := hasDerivAt_dualValueFun_comp_dualExpectation M hU hInada hPoly hθ ht hy
  have hY := hasDerivAt_dualMultiplier M hU hInada hPoly hθ ht hx
  have hcomp : HasDerivAt (dualValueFun M U t)
      (dualMultiplier M U t x * deriv (dualExpectation M U t) (dualMultiplier M U t x) *
        deriv (dualMultiplier M U t) x) x := by
    refine ((hG.comp x hY).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [(isOpen_discountedDom L M t).mem_nhds hx] with w hw
      simp only [Function.comp_apply]
      rw [dualExpectation_dualMultiplier M hU hInada hPoly hθ ht hw]
    · rw [hY.deriv]
  rw [hcomp.deriv]
  ring

/-- `dualExpectation M U t y` maximizes `z ↦ u t z - z * y` on `D t` whenever `u t` agrees with
`dualValueFun M U t` on `D t ⊆ discountedDom L M t` and `g(t, y) ∈ D t`. -/
theorem isDynConjMaximizer_dualExpectation (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {D : ℝ → Set ℝ}
    {u : ℝ → ℝ → ℝ} {t y : ℝ} (ht : t < M.horizon) (hD_sub : D t ⊆ discountedDom L M t)
    (hu : Set.EqOn (u t) (dualValueFun M U t) (D t)) (hy : 0 < y)
    (hgy : dualExpectation M U t y ∈ D t) :
    IsDynConjMaximizer (D t) (u t) y (dualExpectation M U t y) := by
  refine ⟨hgy, fun z hz ↦ ?_⟩
  rw [hu hz, hu hgy]
  by_cases hne : z = dualExpectation M U t y
  · rw [hne]
  · exact (dualValueFun_sub_mul_lt_of_ne M hU hInada hPoly hθ ht hy (hD_sub hz) hne).le

/-- Strict concavity of `dualValueFun M U t` yields uniqueness of the dynamic conjugate
maximizer `i(t, y) = g(t, y)`. -/
theorem existsUnique_isDynConjMaximizer (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {D : ℝ → Set ℝ}
    {u : ℝ → ℝ → ℝ} {t y : ℝ} (ht : t < M.horizon) (hD_sub : D t ⊆ discountedDom L M t)
    (hu : Set.EqOn (u t) (dualValueFun M U t) (D t)) (hy : 0 < y)
    (hgy : dualExpectation M U t y ∈ D t) :
    ∃! x : ℝ, IsDynConjMaximizer (D t) (u t) y x := by
  refine ⟨dualExpectation M U t y,
    isDynConjMaximizer_dualExpectation M hU hInada hPoly hθ ht hD_sub hu hy hgy,
    fun x hx ↦ ?_⟩
  by_contra hne
  have hlt := dualValueFun_sub_mul_lt_of_ne M hU hInada hPoly hθ ht hy (hD_sub hx.1) hne
  have hge := hx.2 (dualExpectation M U t y) hgy
  rw [hu hgy, hu hx.1] at hge
  linarith

/-- Consistency of the dynamic conjugate point `i(t, y) = g(t, y)` (Theorem 4.2). -/
theorem dynConjPoint_eq_dualExpectation (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {D : ℝ → Set ℝ}
    {u : ℝ → ℝ → ℝ} {t y : ℝ} (ht : t < M.horizon) (hD_sub : D t ⊆ discountedDom L M t)
    (hu : Set.EqOn (u t) (dualValueFun M U t) (D t)) (hy : 0 < y)
    (hgy : dualExpectation M U t y ∈ D t) :
    dynConjPoint U M.horizon D u t y = dualExpectation M U t y := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_isDynConjMaximizer M hU hInada hPoly hθ ht hD_sub hu hy hgy
  have hx_eq : x = dualExpectation M U t y :=
    (huniq (dualExpectation M U t y)
      (isDynConjMaximizer_dualExpectation M hU hInada hPoly hθ ht hD_sub hu hy hgy)).symm
  have hset : {z : ℝ | IsDynConjMaximizer (D t) (u t) y z} = {dualExpectation M U t y} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hz ↦ (huniq z hz).trans hx_eq, fun hz ↦ hz ▸ hx_eq ▸ hx⟩
  rw [dynConjPoint_of_lt U D u ht, hset, csInf_singleton]

/-- Consistency of the dynamic conjugate function `v(t, y) = 𝔼[V(y Z_{t,T})]`
(Theorem 4.2). -/
theorem dynConjFun_eq_expectedUtilityConj (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {D : ℝ → Set ℝ}
    {u : ℝ → ℝ → ℝ} {t y : ℝ} (ht : t < M.horizon) (hD_sub : D t ⊆ discountedDom L M t)
    (hu : Set.EqOn (u t) (dualValueFun M U t) (D t)) (hy : 0 < y)
    (hgy : dualExpectation M U t y ∈ D t) :
    dynConjFun U M.horizon D u t y = expectedUtilityConj M U t y := by
  have hmax := isDynConjMaximizer_dualExpectation M hU hInada hPoly hθ ht hD_sub hu hy hgy
  have hsup : sSup ((fun x ↦ u t x - x * y) '' D t) =
      u t (dualExpectation M U t y) - dualExpectation M U t y * y := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, dualExpectation M U t y, hgy, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hmax.2 z hz
    · refine le_csSup ?_ ⟨dualExpectation M U t y, hgy, rfl⟩
      exact ⟨u t (dualExpectation M U t y) - dualExpectation M U t y * y,
        by rintro _ ⟨z, hz, rfl⟩; exact hmax.2 z hz⟩
  rw [dynConjFun_of_lt U D u ht, hsup, hu hgy,
    dualValueFun_eq_expectedUtilityConj_add M hU hInada hPoly hθ ht (hD_sub hgy),
    dualMultiplier_dualExpectation M hU hInada hPoly hθ ht hy]
  ring

/-- Primal-expectation representation `v(t, y) = 𝔼[U(I(y Z_{t,T}))] - y g(t, y)`
(Theorem 4.2). -/
theorem dynConjFun_eq_expectedRealVal_sub (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {D : ℝ → Set ℝ}
    {u : ℝ → ℝ → ℝ} {t y : ℝ} (ht : t < M.horizon) (hD_sub : D t ⊆ discountedDom L M t)
    (hu : Set.EqOn (u t) (dualValueFun M U t) (D t)) (hy : 0 < y)
    (hgy : dualExpectation M U t y ∈ D t) :
    dynConjFun U M.horizon D u t y = expectedRealVal M U t y - y * dualExpectation M U t y := by
  rw [dynConjFun_eq_expectedUtilityConj M hU hInada hPoly hθ ht hD_sub hu hy hgy,
    expectedUtilityConj_eq_expectedConcaveEnv_sub M hU hInada hPoly hθ ht hy,
    expectedRealVal_eq_expectedConcaveEnv M hU hInada t hy]

/-- Derivative identity `\partial_y v(t, y) = -g(t, y)` (Eq. (5.13)). -/
theorem hasDerivAt_dynConjFun (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {D : ℝ → Set ℝ}
    {u : ℝ → ℝ → ℝ} {t y : ℝ} (ht : t < M.horizon) (hD_sub : D t ⊆ discountedDom L M t)
    (hD_open : IsOpen (D t)) (hu : Set.EqOn (u t) (dualValueFun M U t) (D t)) (hy : 0 < y)
    (hgy : dualExpectation M U t y ∈ D t) :
    HasDerivAt (dynConjFun U M.horizon D u t) (-dualExpectation M U t y) y := by
  have hg_cont : ContinuousAt (dualExpectation M U t) y :=
    (contDiffOn_dualExpectation M hU hInada hPoly hθ ht).continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds hy)
  have hmem_nhds : {w : ℝ | 0 < w ∧ dualExpectation M U t w ∈ D t} ∈ 𝓝 y :=
    Filter.inter_mem (isOpen_Ioi.mem_nhds hy) (hg_cont.preimage_mem_nhds (hD_open.mem_nhds hgy))
  refine (hasDerivAt_expectedUtilityConj M hU hInada hPoly hθ ht hy).congr_of_eventuallyEq ?_
  filter_upwards [hmem_nhds] with w ⟨hw, hgw⟩
  exact dynConjFun_eq_expectedUtilityConj M hU hInada hPoly hθ ht hD_sub hu hw hgw

/-- Derivative duality `\partial_y [u(t, g(t, y))] = y \partial_y g(t, y)` for any value function
`u` agreeing with `dualValueFun M U` on an open `D t` (Eq. (5.14)). -/
theorem hasDerivAt_valueFun_comp_dualExpectation (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {D : ℝ → Set ℝ}
    {u : ℝ → ℝ → ℝ} {t y : ℝ} (ht : t < M.horizon) (hD_open : IsOpen (D t))
    (hu : Set.EqOn (u t) (dualValueFun M U t) (D t)) (hy : 0 < y)
    (hgy : dualExpectation M U t y ∈ D t) :
    HasDerivAt (fun w ↦ u t (dualExpectation M U t w))
      (y * deriv (dualExpectation M U t) y) y := by
  have hg_cont : ContinuousAt (dualExpectation M U t) y :=
    (contDiffOn_dualExpectation M hU hInada hPoly hθ ht).continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds hy)
  refine (hasDerivAt_dualValueFun_comp_dualExpectation M hU hInada hPoly hθ ht hy)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hg_cont.preimage_mem_nhds (hD_open.mem_nhds hgy)] with w hw
  exact hu hw

/-- Strict convexity of `y ↦ dynConjFun U M.horizon D u t y` on `(0, ∞)` whenever `D t` covers
the full range of `g(t, ·)`. -/
theorem strictConvexOn_dynConjFun (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {D : ℝ → Set ℝ}
    {u : ℝ → ℝ → ℝ} {t : ℝ} (ht : t < M.horizon) (hD_sub : D t ⊆ discountedDom L M t)
    (hD_range : ∀ y : ℝ, 0 < y → dualExpectation M U t y ∈ D t)
    (hu : Set.EqOn (u t) (dualValueFun M U t) (D t)) :
    StrictConvexOn ℝ (Set.Ioi 0) (dynConjFun U M.horizon D u t) := by
  refine (strictConvexOn_expectedUtilityConj M hU hInada hPoly hθ ht).congr fun y hy ↦ ?_
  exact (dynConjFun_eq_expectedUtilityConj M hU hInada hPoly hθ ht hD_sub hu hy
    (hD_range y hy)).symm

private lemma bddAbove_dynConj_image (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {D : ℝ → Set ℝ}
    {u : ℝ → ℝ → ℝ} {t w : ℝ} (ht : t < M.horizon) (hD_sub : D t ⊆ discountedDom L M t)
    (hu : Set.EqOn (u t) (dualValueFun M U t) (D t)) (hw : 0 < w) :
    BddAbove ((fun z ↦ u t z - z * w) '' D t) := by
  refine ⟨expectedUtilityConj M U t w, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  rw [hu hz]
  exact dualValueFun_sub_mul_le_expectedUtilityConj M hU hInada hPoly hθ ht hw (hD_sub hz)

/-- `dualMultiplier M U t x` minimizes `w ↦ v(t, w) + x w` over `w > 0`. -/
theorem isDynConjDualMinimizer_dualMultiplier (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {D : ℝ → Set ℝ}
    {u : ℝ → ℝ → ℝ} {t x : ℝ} (ht : t < M.horizon) (hD_sub : D t ⊆ discountedDom L M t)
    (hu : Set.EqOn (u t) (dualValueFun M U t) (D t)) (hx : x ∈ D t) :
    IsDynConjDualMinimizer (dynConjFun U M.horizon D u t) x (dualMultiplier M U t x) := by
  have hx_dom : x ∈ discountedDom L M t := hD_sub hx
  have hy₀ : 0 < dualMultiplier M U t x := dualMultiplier_pos M hU hInada hPoly hθ ht hx_dom
  have hgy₀ : dualExpectation M U t (dualMultiplier M U t x) = x :=
    dualExpectation_dualMultiplier M hU hInada hPoly hθ ht hx_dom
  refine ⟨hy₀, fun w hw ↦ ?_⟩
  have hv₀ : dynConjFun U M.horizon D u t (dualMultiplier M U t x) + x * dualMultiplier M U t x =
      u t x := by
    rw [dynConjFun_eq_expectedUtilityConj M hU hInada hPoly hθ ht hD_sub hu hy₀ (hgy₀.symm ▸ hx),
      hu hx, dualValueFun_eq_expectedUtilityConj_add M hU hInada hPoly hθ ht hx_dom]
  have hvw : u t x - x * w ≤ dynConjFun U M.horizon D u t w := by
    rw [dynConjFun_of_lt U D u ht]
    exact le_csSup (bddAbove_dynConj_image M hU hInada hPoly hθ ht hD_sub hu hw) ⟨x, hx, rfl⟩
  linarith

/-- Uniqueness of the dual minimizer `λ(t, x) = Y(t, x)` on any open `D t ⊆ discountedDom L M t`. -/
theorem existsUnique_isDynConjDualMinimizer (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {D : ℝ → Set ℝ}
    {u : ℝ → ℝ → ℝ} {t x : ℝ} (ht : t < M.horizon) (hD_sub : D t ⊆ discountedDom L M t)
    (hD_open : IsOpen (D t)) (hu : Set.EqOn (u t) (dualValueFun M U t) (D t)) (hx : x ∈ D t) :
    ∃! y : ℝ, IsDynConjDualMinimizer (dynConjFun U M.horizon D u t) x y := by
  have hx_dom : x ∈ discountedDom L M t := hD_sub hx
  set y₀ : ℝ := dualMultiplier M U t x
  have hy₀ : 0 < y₀ := dualMultiplier_pos M hU hInada hPoly hθ ht hx_dom
  have hgy₀ : dualExpectation M U t y₀ = x :=
    dualExpectation_dualMultiplier M hU hInada hPoly hθ ht hx_dom
  refine ⟨y₀, isDynConjDualMinimizer_dualMultiplier M hU hInada hPoly hθ ht hD_sub hu hx,
    fun w hw ↦ ?_⟩
  by_contra hne
  have hu_deriv : HasDerivAt (u t) y₀ x :=
    (hasDerivAt_dualValueFun_x M hU hInada hPoly hθ ht hx_dom).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hD_open.mem_nhds hx) hu)
  have hf_deriv : HasDerivAt (fun z ↦ u t z - z * w) (y₀ - w) x := by
    simpa [one_mul] using hu_deriv.fun_sub ((hasDerivAt_id x).mul_const w)
  have hex : ∃ z ∈ D t, u t x - x * w < u t z - z * w := by
    by_contra! hle
    have hloc : IsLocalMax (fun z ↦ u t z - z * w) x :=
      Filter.eventually_of_mem (hD_open.mem_nhds hx) hle
    exact hne (sub_eq_zero.mp (hloc.hasDerivAt_eq_zero hf_deriv)).symm
  obtain ⟨z, hz, hlt⟩ := hex
  have hv₀ : dynConjFun U M.horizon D u t y₀ + x * y₀ = u t x := by
    rw [dynConjFun_eq_expectedUtilityConj M hU hInada hPoly hθ ht hD_sub hu hy₀ (hgy₀.symm ▸ hx),
      hu hx, dualValueFun_eq_expectedUtilityConj_add M hU hInada hPoly hθ ht hx_dom]
  have hvw : u t z - z * w ≤ dynConjFun U M.horizon D u t w := by
    rw [dynConjFun_of_lt U D u ht]
    exact le_csSup (bddAbove_dynConj_image M hU hInada hPoly hθ ht hD_sub hu hw.1) ⟨z, hz, rfl⟩
  have hmin := hw.2 y₀ hy₀
  linarith

/-- Equivalence of dynamic Lagrange multiplier and conjugate dual point `λ(t, x) = Y(t, x)`
(Theorem 4.3(i), Eq. (4.3)). -/
theorem dynConjDual_eq_dualMultiplier (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {D : ℝ → Set ℝ}
    {u : ℝ → ℝ → ℝ} {t x : ℝ} (ht : t < M.horizon) (hD_sub : D t ⊆ discountedDom L M t)
    (hD_open : IsOpen (D t)) (hu : Set.EqOn (u t) (dualValueFun M U t) (D t)) (hx : x ∈ D t) :
    dynConjDual U M.horizon D u t x = dualMultiplier M U t x := by
  obtain ⟨y, hy, huniq⟩ :=
    existsUnique_isDynConjDualMinimizer M hU hInada hPoly hθ ht hD_sub hD_open hu hx
  have hy_eq : y = dualMultiplier M U t x :=
    (huniq (dualMultiplier M U t x)
      (isDynConjDualMinimizer_dualMultiplier M hU hInada hPoly hθ ht hD_sub hu hx)).symm
  have hset : {w : ℝ | IsDynConjDualMinimizer (dynConjFun U M.horizon D u t) x w} =
      {dualMultiplier M U t x} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hw ↦ (huniq w hw).trans hy_eq, fun hw ↦ hw ▸ hy_eq ▸ hy⟩
  rw [dynConjDual_of_lt U D u ht, hset, csInf_singleton]

/-- Marginal value identity `\partial_x u(t, x) = λ(t, x)`
(Theorem 4.3(i), Eq. (4.3)). -/
theorem hasDerivAt_valueFun_eq_dynConjDual (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {D : ℝ → Set ℝ}
    {u : ℝ → ℝ → ℝ} {t x : ℝ} (ht : t < M.horizon) (hD_sub : D t ⊆ discountedDom L M t)
    (hD_open : IsOpen (D t)) (hu : Set.EqOn (u t) (dualValueFun M U t) (D t)) (hx : x ∈ D t) :
    HasDerivAt (u t) (dynConjDual U M.horizon D u t x) x := by
  rw [dynConjDual_eq_dualMultiplier M hU hInada hPoly hθ ht hD_sub hD_open hu hx]
  exact (hasDerivAt_dualValueFun_x M hU hInada hPoly hθ ht (hD_sub hx)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hD_open.mem_nhds hx) hu)

/-! #### Specializations to `discountedDom L M` and the `L = 0` Domain `dualDom 0 M` -/

theorem dynConjFun_discountedDom (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {u : ℝ → ℝ → ℝ} {t y : ℝ}
    (ht : t < M.horizon) (hu : Set.EqOn (u t) (dualValueFun M U t) (discountedDom L M t))
    (hy : 0 < y) :
    dynConjFun U M.horizon (discountedDom L M) u t y = expectedUtilityConj M U t y :=
  dynConjFun_eq_expectedUtilityConj M hU hInada hPoly hθ ht Subset.rfl hu hy
    (dualExpectation_mem_discountedDom M hU hInada hPoly hθ ht hy)

theorem dynConjPoint_discountedDom (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {u : ℝ → ℝ → ℝ} {t y : ℝ}
    (ht : t < M.horizon) (hu : Set.EqOn (u t) (dualValueFun M U t) (discountedDom L M t))
    (hy : 0 < y) :
    dynConjPoint U M.horizon (discountedDom L M) u t y = dualExpectation M U t y :=
  dynConjPoint_eq_dualExpectation M hU hInada hPoly hθ ht Subset.rfl hu hy
    (dualExpectation_mem_discountedDom M hU hInada hPoly hθ ht hy)

theorem hasDerivAt_dynConjFun_discountedDom (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {u : ℝ → ℝ → ℝ} {t y : ℝ}
    (ht : t < M.horizon) (hu : Set.EqOn (u t) (dualValueFun M U t) (discountedDom L M t))
    (hy : 0 < y) :
    HasDerivAt (dynConjFun U M.horizon (discountedDom L M) u t) (-dualExpectation M U t y) y :=
  hasDerivAt_dynConjFun M hU hInada hPoly hθ ht Subset.rfl (isOpen_discountedDom L M t) hu hy
    (dualExpectation_mem_discountedDom M hU hInada hPoly hθ ht hy)

theorem strictConvexOn_dynConjFun_discountedDom (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {u : ℝ → ℝ → ℝ} {t : ℝ}
    (ht : t < M.horizon) (hu : Set.EqOn (u t) (dualValueFun M U t) (discountedDom L M t)) :
    StrictConvexOn ℝ (Set.Ioi 0) (dynConjFun U M.horizon (discountedDom L M) u t) :=
  strictConvexOn_dynConjFun M hU hInada hPoly hθ ht Subset.rfl
    (fun _ hy ↦ dualExpectation_mem_discountedDom M hU hInada hPoly hθ ht hy) hu

theorem dynConjDual_discountedDom (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : t < M.horizon) (hu : Set.EqOn (u t) (dualValueFun M U t) (discountedDom L M t))
    (hx : x ∈ discountedDom L M t) :
    dynConjDual U M.horizon (discountedDom L M) u t x = dualMultiplier M U t x :=
  dynConjDual_eq_dualMultiplier M hU hInada hPoly hθ ht Subset.rfl
    (isOpen_discountedDom L M t) hu hx

theorem hasDerivAt_valueFun_discountedDom (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : t < M.horizon) (hu : Set.EqOn (u t) (dualValueFun M U t) (discountedDom L M t))
    (hx : x ∈ discountedDom L M t) :
    HasDerivAt (u t) (dynConjDual U M.horizon (discountedDom L M) u t x) x :=
  hasDerivAt_valueFun_eq_dynConjDual M hU hInada hPoly hθ ht Subset.rfl
    (isOpen_discountedDom L M t) hu hx

/-- Theorem 4.2 specialized to the exact `L = 0` paper domain
`D_U = (0, ∞)` and `D_I = (0, ∞)`. -/
theorem dynConj_consistency_dualDom_zero (M : BlackScholesMarket d) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) (hθ : M.marketPriceOfRisk ≠ 0) {u : ℝ → ℝ → ℝ} {t y : ℝ}
    (ht : t < M.horizon) (hu : Set.EqOn (u t) (dualValueFun M U t) (dualDom 0 M))
    (hy : y ∈ dualMultiplierRange M U 0) :
    dynConjFun U M.horizon (fun _ ↦ dualDom 0 M) u t y = expectedUtilityConj M U t y ∧
      dynConjFun U M.horizon (fun _ ↦ dualDom 0 M) u t y =
        expectedRealVal M U t y - y * dualExpectation M U t y ∧
      dynConjPoint U M.horizon (fun _ ↦ dualDom 0 M) u t y = dualExpectation M U t y := by
  have hy0 : 0 < y := by rwa [dualMultiplierRange_eq_Ioi_of_zero M hU hInada hPoly hθ] at hy
  have hsub : dualDom 0 M ⊆ discountedDom 0 M t := by
    rw [dualDom_zero_eq_Ioi, discountedDom_zero_eq_Ioi]
  have hgy : dualExpectation M U t y ∈ dualDom 0 M := by
    rw [dualDom_zero_eq_Ioi]; exact dualExpectation_pos_of_zero M hU hInada hPoly hθ ht hy0
  exact ⟨dynConjFun_eq_expectedUtilityConj M hU hInada hPoly hθ ht hsub hu hy0 hgy,
    dynConjFun_eq_expectedRealVal_sub M hU hInada hPoly hθ ht hsub hu hy0 hgy,
    dynConjPoint_eq_dualExpectation M hU hInada hPoly hθ ht hsub hu hy0 hgy⟩

/-- Eq. (5.13) and strict convexity of `v(t, ·)` specialized to `L = 0`
(`D_U = (0, ∞)`). -/
theorem hasDerivAt_and_strictConvexOn_dynConjFun_dualDom_zero (M : BlackScholesMarket d)
    {U : ℝ → EReal} (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) (hθ : M.marketPriceOfRisk ≠ 0) {u : ℝ → ℝ → ℝ} {t : ℝ}
    (ht : t < M.horizon) (hu : Set.EqOn (u t) (dualValueFun M U t) (dualDom 0 M)) :
    (∀ y ∈ dualMultiplierRange M U 0,
      HasDerivAt (dynConjFun U M.horizon (fun _ ↦ dualDom 0 M) u t)
        (-dualExpectation M U t y) y) ∧
    StrictConvexOn ℝ (Set.Ioi 0) (dynConjFun U M.horizon (fun _ ↦ dualDom 0 M) u t) := by
  have hsub : dualDom 0 M ⊆ discountedDom 0 M t := by
    rw [dualDom_zero_eq_Ioi, discountedDom_zero_eq_Ioi]
  have hrange : ∀ y : ℝ, 0 < y → dualExpectation M U t y ∈ dualDom 0 M := fun y hy ↦ by
    rw [dualDom_zero_eq_Ioi]; exact dualExpectation_pos_of_zero M hU hInada hPoly hθ ht hy
  refine ⟨fun y hy ↦ ?_, strictConvexOn_dynConjFun M hU hInada hPoly hθ ht hsub hrange hu⟩
  have hy0 : 0 < y := by rwa [dualMultiplierRange_eq_Ioi_of_zero M hU hInada hPoly hθ] at hy
  exact hasDerivAt_dynConjFun M hU hInada hPoly hθ ht hsub (isOpen_dualDom 0 M) hu hy0
    (hrange y hy0)

/-- Theorem 4.3(i) specialized to the exact
`L = 0` paper domain `D_U = (0, ∞)`. -/
theorem dynConj_duality_dualDom_zero (M : BlackScholesMarket d) {U : ℝ → EReal}
    (hU : IsAdmissibleUtility U 0) (hInada : HasEnvelopeInada U 0)
    (hPoly : HasPolynomialDualGrowth U 0) (hθ : M.marketPriceOfRisk ≠ 0) {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : t < M.horizon) (hu : Set.EqOn (u t) (dualValueFun M U t) (dualDom 0 M))
    (hx : x ∈ dualDom 0 M) :
    dynConjDual U M.horizon (fun _ ↦ dualDom 0 M) u t x = dualMultiplier M U t x ∧
      HasDerivAt (u t) (dynConjDual U M.horizon (fun _ ↦ dualDom 0 M) u t x) x := by
  have hsub : dualDom 0 M ⊆ discountedDom 0 M t := by
    rw [dualDom_zero_eq_Ioi, discountedDom_zero_eq_Ioi]
  exact ⟨dynConjDual_eq_dualMultiplier M hU hInada hPoly hθ ht hsub (isOpen_dualDom 0 M) hu hx,
    hasDerivAt_valueFun_eq_dynConjDual M hU hInada hPoly hθ ht hsub (isOpen_dualDom 0 M) hu hx⟩

end AnalyticalDuality

/-! ### 3. Complete Section 6 Explicit Verification -/

section BenchmarkExample

variable {d : ℕ}

private lemma dualMultiplier_benchmarkUtility_pos (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ} (ht : t < M.horizon) (hx : 0 < x) :
    0 < dualMultiplier M benchmarkUtility t x :=
  dualMultiplier_pos M isAdmissibleUtility_benchmarkUtility hasEnvelopeInada_benchmarkUtility
    hasPolynomialDualGrowth_benchmarkUtility hθ ht (by rw [discountedDom_zero_eq_Ioi]; exact hx)

private lemma mem_dualMultiplierRange_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {y : ℝ} (hy : 0 < y) :
    y ∈ dualMultiplierRange M benchmarkUtility 0 := by
  rw [dualMultiplierRange_eq_Ioi_of_zero M isAdmissibleUtility_benchmarkUtility
    hasEnvelopeInada_benchmarkUtility hasPolynomialDualGrowth_benchmarkUtility hθ]
  exact hy

/-- Explicit `x`-variable value function formula for `benchmarkUtility` (Eq. (6.2)). -/
theorem dualValueFun_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ} (ht : t < M.horizon) (hx : 0 < x) :
    dualValueFun M benchmarkUtility t x =
      (1 - stdNormalCDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x))) *
        (1 - Real.log (dualMultiplier M benchmarkUtility t x) +
          (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) +
        ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t) *
          stdNormalPDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) := by
  rw [dualValueFun_def,
    expectedConcaveEnv_benchmarkUtility M hθ ht (dualMultiplier_benchmarkUtility_pos M hθ ht hx)]

/-- Derivative formula `\partial_x Y(t, x) = (\partial_y g(t, Y(t, x)))⁻¹` for `benchmarkUtility`
(Eq. (6.6)). -/
theorem hasDerivAt_dualMultiplier_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ} (ht : t < M.horizon) (hx : 0 < x) :
    HasDerivAt (dualMultiplier M benchmarkUtility t)
      ((deriv (dualExpectation M benchmarkUtility t)
        (dualMultiplier M benchmarkUtility t x))⁻¹) x :=
  hasDerivAt_dualMultiplier M isAdmissibleUtility_benchmarkUtility hasEnvelopeInada_benchmarkUtility
    hasPolynomialDualGrowth_benchmarkUtility hθ ht (by rw [discountedDom_zero_eq_Ioi]; exact hx)

private lemma benchmark_denom_pos (M : BlackScholesMarket d) (hθ : M.marketPriceOfRisk ≠ 0)
    {t y : ℝ} (ht : t < M.horizon) :
    0 < 1 - stdNormalCDF (benchmarkD M t y) +
      stdNormalPDF (benchmarkD M t y) /
        (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)) := by
  rw [stdNormalCDF_def]
  exact add_pos
    (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (benchmarkD M t y)))
    (div_pos (stdNormalPDF_pos _)
      (mul_pos (norm_pos_iff.mpr hθ) (Real.sqrt_pos.mpr (sub_pos.mpr ht))))

private lemma benchmark_ex_cancel (M : BlackScholesMarket d) (hθ : M.marketPriceOfRisk ≠ 0)
    {t y : ℝ} (ht : t < M.horizon) :
    stdNormalPDF (benchmarkD M t y) / (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)) *
        (1 - Real.log y + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) +
      benchmarkD M t y * stdNormalPDF (benchmarkD M t y) =
      stdNormalPDF (benchmarkD M t y) / (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)) := by
  set σ : ℝ := ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)
  have hσ : 0 < σ := mul_pos (norm_pos_iff.mpr hθ) (Real.sqrt_pos.mpr (sub_pos.mpr ht))
  have hmul_d : -Real.log y + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t) =
      -σ * benchmarkD M t y := by
    rw [benchmarkD_eq, Real.log_inv]
    simp only [σ]
    field_simp [hσ.ne']
  have hrew : 1 - Real.log y + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t) =
      1 + (-Real.log y + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) := by ring
  change stdNormalPDF (benchmarkD M t y) / σ * _ + _ = stdNormalPDF (benchmarkD M t y) / σ
  rw [hrew, hmul_d]
  field_simp [hσ.ne']
  ring

/-- Closed-form derivative `\partial_x Y(t, x)` for `benchmarkUtility` obtained by substituting
Eq. (6.4) into Eq. (6.6). -/
theorem deriv_dualMultiplier_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ} (ht : t < M.horizon) (hx : 0 < x) :
    deriv (dualMultiplier M benchmarkUtility t) x =
      -(dualMultiplier M benchmarkUtility t x) ^ 2 /
        (1 - stdNormalCDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) +
          stdNormalPDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) /
            (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))) := by
  have hy := dualMultiplier_benchmarkUtility_pos M hθ ht hx
  have hden := (benchmark_denom_pos M hθ ht (y := dualMultiplier M benchmarkUtility t x)).ne'
  rw [(hasDerivAt_dualMultiplier_benchmarkUtility M hθ ht hx).deriv,
    (hasDerivAt_dualExpectation_benchmarkUtility M hθ ht hy).deriv]
  field_simp [hy.ne', hden]

/-- Simplified Eq. (6.5) (second equality, line 1902 of the source) for
`benchmarkUtility`, obtained by differentiating Eq. (6.2) via the chain rule. -/
theorem deriv_dualValueFun_benchmarkUtility_eq_ex (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ} (ht : t < M.horizon) (hx : 0 < x) :
    deriv (dualValueFun M benchmarkUtility t) x =
      -deriv (dualMultiplier M benchmarkUtility t) x *
        (dualMultiplier M benchmarkUtility t x)⁻¹ *
        (1 - stdNormalCDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) +
          stdNormalPDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) /
            (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))) := by
  have hy := dualMultiplier_benchmarkUtility_pos M hθ ht hx
  have hY : HasDerivAt (dualMultiplier M benchmarkUtility t)
      (deriv (dualMultiplier M benchmarkUtility t) x) x := by
    have h := hasDerivAt_dualMultiplier_benchmarkUtility M hθ ht hx
    exact h.congr_deriv h.deriv.symm
  have hcomp : HasDerivAt (dualValueFun M benchmarkUtility t)
      (-(dualMultiplier M benchmarkUtility t x)⁻¹ *
        (1 - stdNormalCDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) +
          stdNormalPDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) /
            (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))) *
        deriv (dualMultiplier M benchmarkUtility t) x) x := by
    simpa only [show dualValueFun M benchmarkUtility t =
        expectedConcaveEnv M benchmarkUtility t ∘ dualMultiplier M benchmarkUtility t from
      funext fun w ↦ dualValueFun_def M benchmarkUtility t w] using
      (hasDerivAt_expectedConcaveEnv_benchmarkUtility M hθ ht hy).comp x hY
  rw [hcomp.deriv]
  ring

/-- Expanded Eq. (6.5) (first equality, lines 1900–1901 of the source) for
`benchmarkUtility`. -/
theorem deriv_dualValueFun_benchmarkUtility_eq_ex_expanded (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ} (ht : t < M.horizon) (hx : 0 < x) :
    deriv (dualValueFun M benchmarkUtility t) x =
      -deriv (dualMultiplier M benchmarkUtility t) x *
        (dualMultiplier M benchmarkUtility t x)⁻¹ *
        (1 - stdNormalCDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) +
          stdNormalPDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x)) /
            (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)) *
            (1 - Real.log (dualMultiplier M benchmarkUtility t x) +
              (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) +
          benchmarkD M t (dualMultiplier M benchmarkUtility t x) *
            stdNormalPDF (benchmarkD M t (dualMultiplier M benchmarkUtility t x))) := by
  rw [deriv_dualValueFun_benchmarkUtility_eq_ex M hθ ht hx, add_assoc,
    benchmark_ex_cancel M hθ ht]

/-- Direct Section 6 verification of `\partial_x u(t, x) = Y(t, x)` by substituting
Eq. (6.6) and Eq. (6.4) into Eq. (6.5). -/
theorem deriv_dualValueFun_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ} (ht : t < M.horizon) (hx : 0 < x) :
    deriv (dualValueFun M benchmarkUtility t) x = dualMultiplier M benchmarkUtility t x := by
  have hy := dualMultiplier_benchmarkUtility_pos M hθ ht hx
  set y : ℝ := dualMultiplier M benchmarkUtility t x
  set A : ℝ := 1 - stdNormalCDF (benchmarkD M t y) +
    stdNormalPDF (benchmarkD M t y) / (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))
  have hA : A ≠ 0 := (benchmark_denom_pos M hθ ht).ne'
  rw [deriv_dualValueFun_benchmarkUtility_eq_ex M hθ ht hx,
    deriv_dualMultiplier_benchmarkUtility M hθ ht hx]
  change -(-(y ^ 2) / A) * y⁻¹ * A = y
  field_simp [hy.ne', hA]

/-- Closed-form Section 6 dynamic conjugate function `v(t, y)` for `benchmarkUtility`. -/
theorem dynConjFun_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    dynConjFun benchmarkUtility M.horizon (fun _ ↦ dualDom 0 M)
        (dualValueFun M benchmarkUtility) t y =
      (1 - stdNormalCDF (benchmarkD M t y)) *
        (Real.log y⁻¹ + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) +
        ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t) * stdNormalPDF (benchmarkD M t y) := by
  have hcons := (dynConj_consistency_dualDom_zero M isAdmissibleUtility_benchmarkUtility
    hasEnvelopeInada_benchmarkUtility hasPolynomialDualGrowth_benchmarkUtility hθ ht
    (Set.eqOn_refl _ _) (mem_dualMultiplierRange_benchmarkUtility M hθ hy)).1
  rw [hcons, expectedUtilityConj_benchmarkUtility M hθ ht hy]

/-- Explicit `y`-derivative of `v(t, y)` for `benchmarkUtility` (Eq. (6.7)). -/
theorem hasDerivAt_dynConjFun_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    HasDerivAt
      (dynConjFun benchmarkUtility M.horizon (fun _ ↦ dualDom 0 M)
        (dualValueFun M benchmarkUtility) t)
      (-y⁻¹ * (1 - stdNormalCDF (benchmarkD M t y))) y := by
  have hd := (hasDerivAt_and_strictConvexOn_dynConjFun_dualDom_zero M
    isAdmissibleUtility_benchmarkUtility hasEnvelopeInada_benchmarkUtility
    hasPolynomialDualGrowth_benchmarkUtility hθ ht (Set.eqOn_refl _ _)).1 y
    (mem_dualMultiplierRange_benchmarkUtility M hθ hy)
  refine hd.congr_deriv ?_
  rw [dualExpectation_benchmarkUtility M hθ ht hy]
  ring

/-- Strict convexity of `y ↦ v(t, y)` on `(0, ∞)` for `benchmarkUtility`. -/
theorem strictConvexOn_dynConjFun_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t : ℝ} (ht : t < M.horizon) :
    StrictConvexOn ℝ (Set.Ioi 0)
      (dynConjFun benchmarkUtility M.horizon (fun _ ↦ dualDom 0 M)
        (dualValueFun M benchmarkUtility) t) :=
  (hasDerivAt_and_strictConvexOn_dynConjFun_dualDom_zero M isAdmissibleUtility_benchmarkUtility
    hasEnvelopeInada_benchmarkUtility hasPolynomialDualGrowth_benchmarkUtility hθ ht
    (Set.eqOn_refl _ _)).2

/-- Closed-form Section 6 dynamic conjugate point `i(t, y)` for `benchmarkUtility`. -/
theorem dynConjPoint_benchmarkUtility (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t y : ℝ} (ht : t < M.horizon) (hy : 0 < y) :
    dynConjPoint benchmarkUtility M.horizon (fun _ ↦ dualDom 0 M)
        (dualValueFun M benchmarkUtility) t y =
      y⁻¹ * (1 - stdNormalCDF (benchmarkD M t y)) := by
  have hcons := (dynConj_consistency_dualDom_zero M isAdmissibleUtility_benchmarkUtility
    hasEnvelopeInada_benchmarkUtility hasPolynomialDualGrowth_benchmarkUtility hθ ht
    (Set.eqOn_refl _ _) (mem_dualMultiplierRange_benchmarkUtility M hθ hy)).2.2
  rw [hcons, dualExpectation_benchmarkUtility M hθ ht hy]

/-- Verification of `λ(t, x) = Y(t, x)` for `benchmarkUtility` (Section 6). -/
theorem dynConjDual_benchmarkUtility_eq_dualMultiplier (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ} (ht : t < M.horizon) (hx : 0 < x) :
    dynConjDual benchmarkUtility M.horizon (fun _ ↦ dualDom 0 M)
        (dualValueFun M benchmarkUtility) t x =
      dualMultiplier M benchmarkUtility t x :=
  (dynConj_duality_dualDom_zero M isAdmissibleUtility_benchmarkUtility
    hasEnvelopeInada_benchmarkUtility hasPolynomialDualGrowth_benchmarkUtility hθ ht
    (Set.eqOn_refl _ _) (by rw [dualDom_zero_eq_Ioi]; exact hx)).1

/-- Verification of `\partial_x u(t, x) = λ(t, x)` for `benchmarkUtility`
(Theorem 4.3(i), Section 6). -/
theorem hasDerivAt_dualValueFun_benchmarkUtility_eq_dynConjDual (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ} (ht : t < M.horizon) (hx : 0 < x) :
    HasDerivAt (dualValueFun M benchmarkUtility t)
      (dynConjDual benchmarkUtility M.horizon (fun _ ↦ dualDom 0 M)
        (dualValueFun M benchmarkUtility) t x) x :=
  (dynConj_duality_dualDom_zero M isAdmissibleUtility_benchmarkUtility
    hasEnvelopeInada_benchmarkUtility hasPolynomialDualGrowth_benchmarkUtility hθ ht
    (Set.eqOn_refl _ _) (by rw [dualDom_zero_eq_Ioi]; exact hx)).2

/-! #### Concrete `benchmarkMarket` (`T = 10, r = 0.05, μ = 0.086, σ = 0.3`) Specialization -/

theorem benchmarkMarket_rate : benchmarkMarket.rate = 0.05 := by rfl

private lemma benchmarkMarket_vol_apply : benchmarkMarket.vol 0 0 = 0.3 := by rfl

private lemma benchmarkMarket_drift_apply : benchmarkMarket.drift 0 = 0.086 := by rfl

theorem benchmarkMarket_marketPriceOfRisk_apply :
    benchmarkMarket.marketPriceOfRisk 0 = 0.12 := by
  have h := congrFun benchmarkMarket.vol_mulVec_marketPriceOfRisk 0
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
    onesVec_apply, smul_eq_mul, mul_one] at h
  change benchmarkMarket.vol 0 0 * benchmarkMarket.marketPriceOfRisk 0 =
    benchmarkMarket.drift 0 - benchmarkMarket.rate at h
  rw [benchmarkMarket_vol_apply, benchmarkMarket_drift_apply, benchmarkMarket_rate] at h
  linarith

theorem norm_benchmarkMarket_marketPriceOfRisk :
    ‖benchmarkMarket.marketPriceOfRisk‖ = 0.12 := by
  have hsq : ‖benchmarkMarket.marketPriceOfRisk‖ ^ 2 = (0.12 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [benchmarkMarket_marketPriceOfRisk_apply]
  have hnn : 0 ≤ ‖benchmarkMarket.marketPriceOfRisk‖ := norm_nonneg _
  nlinarith

/-- Theorem 4.2 and Eq. (6.7) specialized to the Section 6 concrete
market `benchmarkMarket` (`T = 10, r = 0.05, μ = 0.086, σ = 0.3`, `‖θ‖ = 0.12`). -/
theorem benchmarkMarket_dynConj_consistency {t y : ℝ} (ht : t < 10) (hy : 0 < y) :
    dynConjFun benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
        (dualValueFun benchmarkMarket benchmarkUtility) t y =
      (1 - stdNormalCDF (benchmarkD benchmarkMarket t y)) *
        (Real.log y⁻¹ + 0.0572 * (10 - t)) +
        0.12 * Real.sqrt (10 - t) * stdNormalPDF (benchmarkD benchmarkMarket t y) ∧
      dynConjPoint benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
        (dualValueFun benchmarkMarket benchmarkUtility) t y =
      y⁻¹ * (1 - stdNormalCDF (benchmarkD benchmarkMarket t y)) ∧
      HasDerivAt
        (dynConjFun benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
          (dualValueFun benchmarkMarket benchmarkUtility) t)
        (-y⁻¹ * (1 - stdNormalCDF (benchmarkD benchmarkMarket t y))) y := by
  have hθ := benchmarkMarket_marketPriceOfRisk_ne_zero
  have ht' : t < benchmarkMarket.horizon := ht
  have hv := dynConjFun_benchmarkUtility benchmarkMarket hθ ht' hy
  rw [benchmarkMarket_horizon, benchmarkMarket_rate, norm_benchmarkMarket_marketPriceOfRisk] at hv
  have hcoeff : (0.05 : ℝ) + (0.12 : ℝ) ^ 2 / 2 = 0.0572 := by norm_num
  rw [hcoeff] at hv
  exact ⟨hv,
    by simpa [benchmarkMarket_horizon] using
      dynConjPoint_benchmarkUtility benchmarkMarket hθ ht' hy,
    by simpa [benchmarkMarket_horizon] using
      hasDerivAt_dynConjFun_benchmarkUtility benchmarkMarket hθ ht' hy⟩

/-- Theorem 4.3(i) and Eq. (6.2)
specialized to `benchmarkMarket` (`T = 10, r = 0.05, μ = 0.086, σ = 0.3`, `‖θ‖ = 0.12`). -/
theorem benchmarkMarket_lagrangeMultiplier_identity {t x : ℝ} (ht : t < 10) (hx : 0 < x) :
    dualValueFun benchmarkMarket benchmarkUtility t x =
      (1 - stdNormalCDF (benchmarkD benchmarkMarket t
          (dualMultiplier benchmarkMarket benchmarkUtility t x))) *
        (1 - Real.log (dualMultiplier benchmarkMarket benchmarkUtility t x) + 0.0572 * (10 - t)) +
        0.12 * Real.sqrt (10 - t) *
          stdNormalPDF (benchmarkD benchmarkMarket t
            (dualMultiplier benchmarkMarket benchmarkUtility t x)) ∧
      dynConjDual benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
        (dualValueFun benchmarkMarket benchmarkUtility) t x =
      dualMultiplier benchmarkMarket benchmarkUtility t x ∧
      HasDerivAt (dualValueFun benchmarkMarket benchmarkUtility t)
        (dynConjDual benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
          (dualValueFun benchmarkMarket benchmarkUtility) t x) x := by
  have hθ := benchmarkMarket_marketPriceOfRisk_ne_zero
  have ht' : t < benchmarkMarket.horizon := ht
  have hu := dualValueFun_benchmarkUtility benchmarkMarket hθ ht' hx
  rw [benchmarkMarket_horizon, benchmarkMarket_rate, norm_benchmarkMarket_marketPriceOfRisk] at hu
  have hcoeff : (0.05 : ℝ) + (0.12 : ℝ) ^ 2 / 2 = 0.0572 := by norm_num
  rw [hcoeff] at hu
  exact ⟨hu,
    by simpa [benchmarkMarket_horizon] using
      dynConjDual_benchmarkUtility_eq_dualMultiplier benchmarkMarket hθ ht' hx,
    by simpa [benchmarkMarket_horizon] using
      hasDerivAt_dualValueFun_benchmarkUtility_eq_dynConjDual benchmarkMarket hθ ht' hx⟩

/-- Joint intended-domain non-vacuity witness on `benchmarkMarket` and `benchmarkUtility`
(a genuinely non-concave, discontinuous admissible utility) at `(t, x, y) = (0, 1, 1)`. -/
theorem benchmarkMarket_nonvacuity_witness :
    IsAdmissibleUtility benchmarkUtility 0 ∧
      HasEnvelopeInada benchmarkUtility 0 ∧
      HasPolynomialDualGrowth benchmarkUtility 0 ∧
      ¬ ConcaveOn ℝ (Set.Ici (0 : ℝ)) (realVal benchmarkUtility) ∧
      ¬ ContinuousAt (realVal benchmarkUtility) 1 ∧
      benchmarkMarket.marketPriceOfRisk ≠ 0 ∧
      (1 : ℝ) ∈ dualDom 0 benchmarkMarket ∧
      (1 : ℝ) ∈ dualMultiplierRange benchmarkMarket benchmarkUtility 0 ∧
      0 < dualMultiplier benchmarkMarket benchmarkUtility 0 1 ∧
      dynConjPoint benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
        (dualValueFun benchmarkMarket benchmarkUtility) 0 1 =
      dualExpectation benchmarkMarket benchmarkUtility 0 1 ∧
      dynConjDual benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
        (dualValueFun benchmarkMarket benchmarkUtility) 0 1 =
      dualMultiplier benchmarkMarket benchmarkUtility 0 1 ∧
      HasDerivAt (dualValueFun benchmarkMarket benchmarkUtility 0)
        (dynConjDual benchmarkUtility 10 (fun _ ↦ dualDom 0 benchmarkMarket)
          (dualValueFun benchmarkMarket benchmarkUtility) 0 1) 1 := by
  have hθ := benchmarkMarket_marketPriceOfRisk_ne_zero
  have h1dom : (1 : ℝ) ∈ dualDom 0 benchmarkMarket := by
    rw [dualDom_zero_eq_Ioi]; exact zero_lt_one
  have h1range : (1 : ℝ) ∈ dualMultiplierRange benchmarkMarket benchmarkUtility 0 := by
    rw [dualMultiplierRange_eq_Ioi_of_zero benchmarkMarket isAdmissibleUtility_benchmarkUtility
      hasEnvelopeInada_benchmarkUtility hasPolynomialDualGrowth_benchmarkUtility hθ]
    exact zero_lt_one
  have hYpos : 0 < dualMultiplier benchmarkMarket benchmarkUtility 0 1 :=
    dualMultiplier_pos benchmarkMarket isAdmissibleUtility_benchmarkUtility
      hasEnvelopeInada_benchmarkUtility hasPolynomialDualGrowth_benchmarkUtility hθ
      benchmarkMarket.horizon_pos (by rw [discountedDom_zero_eq_Ioi]; exact zero_lt_one)
  have hcons := dynConj_consistency_dualDom_zero benchmarkMarket
    isAdmissibleUtility_benchmarkUtility hasEnvelopeInada_benchmarkUtility
    hasPolynomialDualGrowth_benchmarkUtility hθ benchmarkMarket.horizon_pos (Set.eqOn_refl _ _)
    h1range
  have hdual := benchmarkMarket_lagrangeMultiplier_identity (t := 0) (x := 1) (by norm_num)
    zero_lt_one
  exact ⟨isAdmissibleUtility_benchmarkUtility, hasEnvelopeInada_benchmarkUtility,
    hasPolynomialDualGrowth_benchmarkUtility, not_concaveOn_benchmarkUtility,
    not_continuousAt_benchmarkUtility_one, hθ, h1dom, h1range, hYpos,
    by simpa [benchmarkMarket_horizon] using hcons.2.2, hdual.2.1, hdual.2.2⟩

end BenchmarkExample

attribute [nolint defsWithUnderscore]
  dynConjFun IsDynConjMaximizer dynConjPoint IsDynConjDualMinimizer dynConjDual

end Papers.arxiv_2604_14924
