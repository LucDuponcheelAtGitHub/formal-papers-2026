module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawon Pratiher, "A Simple Trigonometric
   Classification of Quintic Roots", arXiv:2603.28352v1, https://arxiv.org/abs/2603.28352v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28352.Classification

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Order.IntermediateValue
import all Papers.arxiv_2603_28352.Classification
import all Papers.arxiv_2603_28352.ExteriorAndCritical

/-!
# Worked Quintic Examples, Quartic Comparison, and General Degree-$d$ Reduction

Formalizes Sections 5, 8, and 9 of Sawon Pratiher, *"A Simple Trigonometric Classification of
Quintic Roots"* (`arXiv:2603.28352`):

* **Section 5.1 (Perfect quintic example)**: Complete trigonometric and radical analysis of
  $P(t) = t^5 - 5t^3 + 5t$ (`m = -5, n = 0, p = 5, q = 0`), where $u = 2$,
  $(\alpha, \beta, \gamma) = (0, 0, 0)$, $f(\theta) = \cos(5\theta)$, the five zeros in $[0, \pi]$
  are $\theta_k = (2k + 1)\pi / 10$ ($k = 0, \dots, 4$), the five real roots $t_k = 2 \cos \theta_k$
  coincide with $0$ and $\pm\sqrt{(5 \pm \sqrt{5})/2}$ in $[-2, 2]$, and
  $(N_{\mathrm{real}}, N_{\mathrm{int}}, N_{\mathrm{ext}}) = (5, 5, 0)$.
* **Section 5.2 (Three real roots, Example `ex:three`)**: Rigorous root count and interval
  localization for $P(t) = t^5 - 5t^3 + t - 5$ (`m = -5, n = 0, p = 1, q = -5`), proving
  $N_{\mathrm{ext}}^+ = 1$ (unique root in $(2, 3)$), $N_{\mathrm{ext}}^- = 1$ (unique root in
  $(-3, -2)$), $N_{\mathrm{int}} = 1$ (unique root in $(-2, -1)$), $N_{\mathrm{real}} = 3$, and
  two non-real complex roots.
* **Section 5.3 (One real root, Example `ex:one`)**: Rigorous positivity proof on $[-2, \infty)$
  and root classification for $P(t) = t^5 - 5t^3 + t^2 + 2t + 5$ (`m = -5, n = 1, p = 2, q = 5`),
  proving $f(\theta) > 0$ for all $\theta \in \mathbb{R}$, $N_{\mathrm{int}} = 0$,
  $N_{\mathrm{ext}}^+ = 0$, $N_{\mathrm{ext}}^- = 1$ (unique root in $(-3, -2)$),
  $N_{\mathrm{real}} = 1$, and four non-real complex roots.
* **Section 8 (Comparison with the quartic)**: Depressed quartic $t^4 + m t^2 + n t + p$, the
  quadruple-angle Chebyshev identity $8\cos^4\theta - 8\cos^2\theta + 1 = \cos(4\theta)$, and the
  trigonometric reduction via $t = \sqrt{-m}\cos\theta$ for $m < 0$.
* **Section 9.1 (General degree-$d$ pattern)**: Inductive formula for the top three terms of the
  Chebyshev polynomial $T_d(X) = 2^{d-1} X^d - d \cdot 2^{d-3} X^{d-2} + O(X^{d-3})$ for $d \ge 3$
  and cancellation of the $t^d$ and $t^{d-2}$ terms under $t = 2\sqrt{-m/d}\cos\theta$ for $m < 0$.

## Main declarations

* `Papers.«arxiv-2603.28352».example_perfect_params`,
  `Papers.«arxiv-2603.28352».example_perfect_boundary`,
  `Papers.«arxiv-2603.28352».perfectAngle`,
  `Papers.«arxiv-2603.28352».example_perfect_zero_angles`,
  `Papers.«arxiv-2603.28352».example_perfect_roots`,
  `Papers.«arxiv-2603.28352».example_perfect_classification`: full classification and explicit
  trigonometric and radical roots of $t^5 - 5t^3 + 5t$.
* `Papers.«arxiv-2603.28352».example_three_params`,
  `Papers.«arxiv-2603.28352».example_three_classification`: parameters, boundary values,
  interval localization, and root counts
  $(N_{\mathrm{real}}, N_{\mathrm{int}}, N_{\mathrm{ext}}) = (3, 1, 2)$ for $t^5 - 5t^3 + t - 5$.
* `Papers.«arxiv-2603.28352».example_one_params`,
  `Papers.«arxiv-2603.28352».example_one_pos_on_Icc`,
  `Papers.«arxiv-2603.28352».example_one_classification`: positivity on $[-2, \infty)$ and root
  counts $(N_{\mathrm{real}}, N_{\mathrm{int}}, N_{\mathrm{ext}}) = (1, 0, 1)$ for
  $t^5 - 5t^3 + t^2 + 2t + 5$.
* `Papers.«arxiv-2603.28352».depressedQuartic`,
  `Papers.«arxiv-2603.28352».chebyshev_four_cos`,
  `Papers.«arxiv-2603.28352».quartic_trig_reduction`: depressed quartic and its trigonometric
  reduction for $m < 0$.
* `Papers.«arxiv-2603.28352».chebyshev_T_top_three_terms`,
  `Papers.«arxiv-2603.28352».general_degree_chebyshev_cancellation`: top-term asymptotics of
  $T_d(X)$ and general degree-$d$ trigonometric cancellation for $d \ge 3$ and $m < 0$.

## Source correspondence

`arXiv:2603.28352`:

* Section 5.1 (`\label{eq:cos5}`): `example_perfect_params`, `example_perfect_boundary`,
  `perfectAngle`, `example_perfect_zero_angles`, `example_perfect_roots`,
  `example_perfect_classification`.
* Section 5.2 (`\label{ex:three}`): `example_three_params`, `example_three_classification`.
* Section 5.3 (`\label{ex:one}`): `example_one_params`, `example_one_pos_on_Icc`,
  `example_one_classification`.
* Section 8: `depressedQuartic`, `chebyshev_T_four_eq`, `chebyshev_four_cos`,
  `quartic_trig_reduction`.
* Section 9.1: `chebyshev_T_top_three_terms`, `general_degree_chebyshev_cancellation`,
  `quintic_cancellation_from_general`.
-/

public section

namespace Papers.arxiv_2603_28352

open Polynomial

/-! ### Auxiliary Helpers for Concrete Polynomial Root Isolation -/

private lemma scaleU_neg_five_eq : scaleU (-5) = 2 := by
  rw [scaleU_def]
  norm_num

private lemma exteriorRootCount_eq_add (m n p q : ℝ) :
    exteriorRootCount m n p q = exteriorPosRootCount m n p q + exteriorNegRootCount m n p q := rfl

private lemma exists_root_Ioo_of_eval_mul_neg {P : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (hneg : P.eval a * P.eval b < 0) : ∃ t ∈ Set.Ioo a b, P.eval t = 0 := by
  have hcont : ContinuousOn (fun t ↦ P.eval t) (Set.Icc a b) :=
    P.differentiable.continuous.continuousOn
  obtain ⟨t, ht, hPt⟩ := (by
    rcases lt_or_ge (P.eval a) 0 with ha | ha
    · exact intermediate_value_Icc hab hcont ⟨ha.le, by nlinarith⟩
    · exact intermediate_value_Icc' hab hcont ⟨by nlinarith, ha⟩ :
    ∃ t ∈ Set.Icc a b, P.eval t = 0)
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h ↦ ?_, lt_of_le_of_ne ht.2 fun h ↦ ?_⟩, hPt⟩
  · have : P.eval a = 0 := h ▸ hPt; rw [this] at hneg; simp at hneg
  · have : P.eval b = 0 := h ▸ hPt; rw [this] at hneg; simp at hneg

private lemma unique_simple_root_on_Icc_of_deriv_ne_zero {P : ℝ[X]} (hP : P ≠ 0)
    {I : Set ℝ} [DecidablePred (· ∈ I)] (hconv : Set.OrdConnected I)
    (hderiv : ∀ x ∈ I, (derivative P).eval x ≠ 0)
    {t₀ : ℝ} (ht₀I : t₀ ∈ I) (hPt₀ : P.eval t₀ = 0) :
    P.roots.filter (· ∈ I) = {t₀} := by
  have hmem : t₀ ∈ P.roots.filter (· ∈ I) := by
    rw [Multiset.mem_filter, mem_roots hP, IsRoot.def]
    exact ⟨hPt₀, ht₀I⟩
  have huniq : ∀ t ∈ P.roots.filter (· ∈ I), t = t₀ := by
    intro t ht
    rw [Multiset.mem_filter, mem_roots hP, IsRoot.def] at ht
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hPc⟩ := exists_deriv_eq_zero hlt
        P.differentiable.continuous.continuousOn (ht.1.trans hPt₀.symm)
      have hcI : c ∈ I := hconv.out ht.2 ht₀I (Set.Ioo_subset_Icc_self hc)
      rw [Polynomial.deriv] at hPc
      exact hderiv c hcI hPc
    · obtain ⟨c, hc, hPc⟩ := exists_deriv_eq_zero hgt
        P.differentiable.continuous.continuousOn (hPt₀.trans ht.1.symm)
      have hcI : c ∈ I := hconv.out ht₀I ht.2 (Set.Ioo_subset_Icc_self hc)
      rw [Polynomial.deriv] at hPc
      exact hderiv c hcI hPc
  have hmult : Multiset.count t₀ (P.roots.filter (· ∈ I)) = 1 := by
    rw [Multiset.count_filter, ite_eq_left ht₀I, count_roots]
    have hpos : 1 ≤ rootMultiplicity t₀ P := (rootMultiplicity_pos hP).2 hPt₀
    have hle1 : rootMultiplicity t₀ P ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hP' : derivative P ≠ 0 := by
        intro h0
        have h1 : (derivative P).eval t₀ = 0 := by simp [h0]
        exact hderiv t₀ ht₀I h1
      have hdvd : (X - C t₀) ^ 1 ∣ derivative P := by
        have := pow_sub_one_dvd_derivative_of_pow_dvd (pow_rootMultiplicity_dvd P t₀)
        exact (pow_dvd_pow (X - C t₀) (by omega : 1 ≤ rootMultiplicity t₀ P - 1)).trans this
      rw [pow_one] at hdvd
      exact hderiv t₀ ht₀I (dvd_iff_isRoot.1 hdvd)
    omega
  refine Multiset.ext.2 fun x ↦ ?_
  by_cases hx : x = t₀
  · subst hx
    simp [hmult]
  · have hx_not : x ∉ P.roots.filter (· ∈ I) := fun h ↦ hx (huniq x h)
    simp [Multiset.count_eq_zero.2 hx_not, hx]

/-! ### Section 5.1: Perfect Quintic Example `P(t) = t^5 - 5t^3 + 5t` -/

/-- Trigonometric scaling and parameters for the perfect quintic $P(t) = t^5 - 5t^3 + 5t$
($m = -5$, $n = 0$, $p = 5$, $q = 0$): $u = 2$, $\alpha = \beta = \gamma = 0$, and
$f(\theta) = \cos(5\theta)$. -/
theorem example_perfect_params :
    scaleU (-5) = 2 ∧
      trigAlpha (-5) 0 = 0 ∧
      trigBeta (-5) 5 = 0 ∧
      trigGamma (-5) 0 = 0 ∧
      ∀ θ : ℝ, quinticTrigF (-5) 0 5 0 θ = Real.cos (5 * θ) := by
  have hu : scaleU (-5) = 2 := scaleU_neg_five_eq
  have ha : trigAlpha (-5) 0 = 0 := trigAlpha_zero_right (-5)
  have hb : trigBeta (-5) 5 = 0 := by rw [trigBeta_def, hu]; norm_num
  have hg : trigGamma (-5) 0 = 0 := trigGamma_zero_right (-5)
  refine ⟨hu, ha, hb, hg, fun θ ↦ ?_⟩
  rw [quinticTrigF_def, trigF_def, ha, hb, hg]
  ring

/-- Endpoint values $f(0) = 1$ and $f(\pi) = -1$ for $P(t) = t^5 - 5t^3 + 5t$. -/
theorem example_perfect_boundary :
    quinticTrigF (-5) 0 5 0 0 = 1 ∧ quinticTrigF (-5) 0 5 0 Real.pi = -1 := by
  have hf := example_perfect_params.2.2.2.2
  refine ⟨?_, ?_⟩
  · rw [hf 0]; simp
  · rw [hf Real.pi, ← chebyshev_five_cos Real.pi, Real.cos_pi]; ring

/-- The five equally spaced zero angles $\theta_k = (2k + 1)\pi / 10$ ($k = 0, \dots, 4$) of
$f(\theta) = \cos(5\theta)$ in $[0, \pi]$. -/
noncomputable def perfectAngle (k : Fin 5) : ℝ :=
  (2 * (k : ℝ) + 1) * Real.pi / 10

theorem perfectAngle_def (k : Fin 5) :
    perfectAngle k = (2 * (k : ℝ) + 1) * Real.pi / 10 := by
  simp [perfectAngle]

/-- The angles `perfectAngle k` ($k = 0, \dots, 4$) are strictly increasing in $[0, \pi]$ and
annihilate $f(\theta) = \cos(5\theta)$. -/
theorem example_perfect_zero_angles :
    StrictMono perfectAngle ∧
      (∀ k : Fin 5, perfectAngle k ∈ Set.Icc 0 Real.pi) ∧
      (∀ k : Fin 5, quinticTrigF (-5) 0 5 0 (perfectAngle k) = 0) := by
  have hf := example_perfect_params.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.2 hij
    simp only [perfectAngle]
    nlinarith [Real.pi_pos]
  · intro k
    have hklt : k.1 ≤ 4 := Nat.lt_succ_iff.1 k.2
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast hklt
    simp only [perfectAngle, Set.mem_Icc]
    constructor <;> nlinarith [Real.pi_pos]
  · intro k
    rw [hf]
    have harg : 5 * perfectAngle k = (k : ℝ) * Real.pi + Real.pi / 2 := by
      simp only [perfectAngle]
      ring
    rw [harg, Real.cos_add, Real.cos_pi_div_two, mul_zero, zero_sub,
      Real.sin_nat_mul_pi, zero_mul, neg_zero]

/-- Explicit trigonometric roots $t_k = 2 \cos \theta_k$, algebraic factorization
$t^5 - 5t^3 + 5t = t(t^4 - 5t^2 + 5)$, and nested-radical roots
$0, \pm\sqrt{(5 \pm \sqrt{5})/2} \in [-2, 2]$ for $P(t) = t^5 - 5t^3 + 5t$. -/
theorem example_perfect_roots :
    (∀ k : Fin 5,
      (depressedQuintic (-5) 0 5 0).eval (2 * Real.cos (perfectAngle k)) = 0) ∧
      depressedQuintic (-5) 0 5 0 = X * (X ^ 4 - C 5 * X ^ 2 + C 5) ∧
      (∀ t ∈ ({0, Real.sqrt ((5 + Real.sqrt 5) / 2), -Real.sqrt ((5 + Real.sqrt 5) / 2),
          Real.sqrt ((5 - Real.sqrt 5) / 2), -Real.sqrt ((5 - Real.sqrt 5) / 2)} : Set ℝ),
        t ∈ Set.Icc (-2 : ℝ) 2 ∧ (depressedQuintic (-5) 0 5 0).eval t = 0) := by
  have hm : (-5 : ℝ) < 0 := by norm_num
  have hzero := example_perfect_zero_angles.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [← scaleU_neg_five_eq]
    exact (quinticTrigF_eq_zero_iff hm 0 5 0 (perfectAngle k)).1 (hzero k)
  · simp only [depressedQuintic_def, map_zero, map_neg]
    ring
  · have h5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
    have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5_lt : Real.sqrt 5 < 3 := by nlinarith
    have hp_nonneg : 0 ≤ (5 + Real.sqrt 5) / 2 := by linarith
    have hm_nonneg : 0 ≤ (5 - Real.sqrt 5) / 2 := by linarith
    have hrp_sq : Real.sqrt ((5 + Real.sqrt 5) / 2) ^ 2 = (5 + Real.sqrt 5) / 2 :=
      Real.sq_sqrt hp_nonneg
    have hrm_sq : Real.sqrt ((5 - Real.sqrt 5) / 2) ^ 2 = (5 - Real.sqrt 5) / 2 :=
      Real.sq_sqrt hm_nonneg
    have hrp_nonneg : 0 ≤ Real.sqrt ((5 + Real.sqrt 5) / 2) := Real.sqrt_nonneg _
    have hrm_nonneg : 0 ≤ Real.sqrt ((5 - Real.sqrt 5) / 2) := Real.sqrt_nonneg _
    have hrp_le2 : Real.sqrt ((5 + Real.sqrt 5) / 2) ≤ 2 := by nlinarith
    have hrm_le2 : Real.sqrt ((5 - Real.sqrt 5) / 2) ≤ 2 := by nlinarith
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp [Set.mem_Icc], ?_⟩
      simp [eval_depressedQuintic]
    · refine ⟨⟨by linarith, hrp_le2⟩, ?_⟩
      simp only [eval_depressedQuintic]
      linear_combination
        (Real.sqrt ((5 + Real.sqrt 5) / 2) ^ 3 - 5 * Real.sqrt ((5 + Real.sqrt 5) / 2) +
          Real.sqrt ((5 + Real.sqrt 5) / 2) * ((5 + Real.sqrt 5) / 2)) * hrp_sq +
        (Real.sqrt ((5 + Real.sqrt 5) / 2) / 4) * h5_sq
    · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      simp only [eval_depressedQuintic]
      linear_combination
        (-Real.sqrt ((5 + Real.sqrt 5) / 2) ^ 3 + 5 * Real.sqrt ((5 + Real.sqrt 5) / 2) -
          Real.sqrt ((5 + Real.sqrt 5) / 2) * ((5 + Real.sqrt 5) / 2)) * hrp_sq -
        (Real.sqrt ((5 + Real.sqrt 5) / 2) / 4) * h5_sq
    · refine ⟨⟨by linarith, hrm_le2⟩, ?_⟩
      simp only [eval_depressedQuintic]
      linear_combination
        (Real.sqrt ((5 - Real.sqrt 5) / 2) ^ 3 - 5 * Real.sqrt ((5 - Real.sqrt 5) / 2) +
          Real.sqrt ((5 - Real.sqrt 5) / 2) * ((5 - Real.sqrt 5) / 2)) * hrm_sq +
        (Real.sqrt ((5 - Real.sqrt 5) / 2) / 4) * h5_sq
    · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      simp only [eval_depressedQuintic]
      linear_combination
        (-Real.sqrt ((5 - Real.sqrt 5) / 2) ^ 3 + 5 * Real.sqrt ((5 - Real.sqrt 5) / 2) -
          Real.sqrt ((5 - Real.sqrt 5) / 2) * ((5 - Real.sqrt 5) / 2)) * hrm_sq -
        (Real.sqrt ((5 - Real.sqrt 5) / 2) / 4) * h5_sq

/-- Root classification for $P(t) = t^5 - 5t^3 + 5t$: all five roots are real and interior
($N_{\mathrm{real}} = 5$, $N_{\mathrm{int}} = 5$, $N_{\mathrm{ext}} = 0$, and zero non-real
complex roots). -/
theorem example_perfect_classification :
    realRootCount (depressedQuintic (-5) 0 5 0) = 5 ∧
      interiorRootCount (-5) 0 5 0 = 5 ∧
      exteriorRootCount (-5) 0 5 0 = 0 ∧
      nonRealComplexRootCount (depressedQuintic (-5) 0 5 0) = 0 := by
  obtain ⟨hmono, hmem, hzero⟩ := example_perfect_zero_angles
  obtain ⟨hf0, hfpi⟩ := example_perfect_boundary
  obtain ⟨hreal, hint, hext, -, -⟩ := five_real_roots_in_Icc_of_five_zeros
    (by norm_num : (-5 : ℝ) < 0) (by linarith) (by linarith) hmem hmono hzero
  have hsum := five_eq_realRootCount_add_nonRealComplexRootCount
    (natDegree_depressedQuintic (-5) 0 5 0)
  exact ⟨hreal, hint, hext, by omega⟩

/-! ### Section 5.2: Three Real Roots (`P(t) = t^5 - 5t^3 + t - 5`) -/

/-- Trigonometric scaling, parameters, and endpoint values for $P(t) = t^5 - 5t^3 + t - 5$
($m = -5$, $n = 0$, $p = 1$, $q = -5$): $u = 2$, $\alpha = 0$, $\beta = -4$, $\gamma = -5/2$,
$f(0) = -11/2 < 0$, and $f(\pi) = 1/2 > 0$. -/
theorem example_three_params :
    scaleU (-5) = 2 ∧
      trigAlpha (-5) 0 = 0 ∧
      trigBeta (-5) 1 = -4 ∧
      trigGamma (-5) (-5) = -5 / 2 ∧
      quinticTrigF (-5) 0 1 (-5) 0 = -11 / 2 ∧
      quinticTrigF (-5) 0 1 (-5) Real.pi = 1 / 2 := by
  have hu : scaleU (-5) = 2 := scaleU_neg_five_eq
  have ha : trigAlpha (-5) 0 = 0 := trigAlpha_zero_right (-5)
  have hb : trigBeta (-5) 1 = -4 := by rw [trigBeta_def, hu]; norm_num
  have hg : trigGamma (-5) (-5) = -5 / 2 := by rw [trigGamma_def, hu]; norm_num
  refine ⟨hu, ha, hb, hg, ?_, ?_⟩
  · rw [quinticTrigF_def, trigF_zero, ha, hb, hg]; norm_num
  · rw [quinticTrigF_def, trigF_pi, ha, hb, hg]; norm_num

private lemma deriv_depressedQuintic_three (t : ℝ) :
    (derivative (depressedQuintic (-5) 0 1 (-5))).eval t = 5 * t ^ 4 - 15 * t ^ 2 + 1 := by
  simp only [depressedQuintic_def, derivative_add, derivative_X_pow, derivative_C_mul,
    derivative_X, derivative_C, eval_add, eval_mul, eval_one, eval_zero, eval_pow, eval_X,
    eval_C]
  ring

/-- Complete root classification and interval localization for $P(t) = t^5 - 5t^3 + t - 5$:
$N_{\mathrm{ext}}^+ = 1$ (unique root in $(2, 3)$), $N_{\mathrm{ext}}^- = 1$ (unique root in
$(-3, -2)$), $N_{\mathrm{ext}} = 2$, $N_{\mathrm{int}} = 1$ (unique root in $(-2, -1)$),
$N_{\mathrm{real}} = 3$, and two non-real complex roots. -/
theorem example_three_classification :
    exteriorPosRootCount (-5) 0 1 (-5) = 1 ∧
      exteriorNegRootCount (-5) 0 1 (-5) = 1 ∧
      exteriorRootCount (-5) 0 1 (-5) = 2 ∧
      interiorRootCount (-5) 0 1 (-5) = 1 ∧
      realRootCount (depressedQuintic (-5) 0 1 (-5)) = 3 ∧
      nonRealComplexRootCount (depressedQuintic (-5) 0 1 (-5)) = 2 ∧
      (∃ t_pos ∈ Set.Ioo (2 : ℝ) 3, (depressedQuintic (-5) 0 1 (-5)).eval t_pos = 0) ∧
      (∃ t_neg ∈ Set.Ioo (-3 : ℝ) (-2), (depressedQuintic (-5) 0 1 (-5)).eval t_neg = 0) ∧
      (∃ t₀ ∈ Set.Ioo (-2 : ℝ) (-1), (depressedQuintic (-5) 0 1 (-5)).eval t₀ = 0) := by
  classical
  let P := depressedQuintic (-5) 0 1 (-5)
  have hP : P ≠ 0 := (monic_depressedQuintic (-5) 0 1 (-5)).ne_zero
  have hu : scaleU (-5) = 2 := scaleU_neg_five_eq
  have hP_m3 : P.eval (-3) = -116 := by simp [P, eval_depressedQuintic]; norm_num
  have hP_m2 : P.eval (-2) = 1 := by simp [P, eval_depressedQuintic]; norm_num
  have hP_m32 : P.eval (-3 / 2) = 89 / 32 := by simp [P, eval_depressedQuintic]; norm_num
  have hP_m1 : P.eval (-1) = -2 := by simp [P, eval_depressedQuintic]; norm_num
  have hP_2 : P.eval 2 = -11 := by simp [P, eval_depressedQuintic]; norm_num
  have hP_3 : P.eval 3 = 106 := by simp [P, eval_depressedQuintic]; norm_num
  have hderiv_outer : ∀ x : ℝ, 4 < x ^ 2 → (derivative P).eval x ≠ 0 := by
    intro x hx
    rw [deriv_depressedQuintic_three]
    have : 5 * x ^ 4 - 15 * x ^ 2 + 1 = 5 * x ^ 2 * (x ^ 2 - 3) + 1 := by ring
    nlinarith
  obtain ⟨t_pos, ht_pos, hPt_pos⟩ := exists_root_Ioo_of_eval_mul_neg (by norm_num : (2 : ℝ) ≤ 3)
    (by rw [hP_2, hP_3]; norm_num)
  obtain ⟨t_neg, ht_neg, hPt_neg⟩ := exists_root_Ioo_of_eval_mul_neg (by norm_num : (-3 : ℝ) ≤ -2)
    (by rw [hP_m3, hP_m2]; norm_num)
  obtain ⟨t₀, ht₀, hPt₀⟩ := exists_root_Ioo_of_eval_mul_neg (by norm_num : (-3 / 2 : ℝ) ≤ -1)
    (by rw [hP_m32, hP_m1]; norm_num)
  have hpos_filt : P.roots.filter (fun t ↦ scaleU (-5) < t) = {t_pos} := by
    rw [hu]
    exact unique_simple_root_on_Icc_of_deriv_ne_zero hP Set.ordConnected_Ioi
      (fun x hx ↦ hderiv_outer x (by nlinarith [show (2 : ℝ) < x from hx])) ht_pos.1 hPt_pos
  have hneg_filt : P.roots.filter (fun t ↦ t < -scaleU (-5)) = {t_neg} := by
    rw [hu]
    exact unique_simple_root_on_Icc_of_deriv_ne_zero hP Set.ordConnected_Iio
      (fun x hx ↦ hderiv_outer x (by nlinarith [show x < (-2 : ℝ) from hx])) ht_neg.2 hPt_neg
  have hpos1 : exteriorPosRootCount (-5) 0 1 (-5) = 1 := by
    change (P.roots.filter (fun t ↦ scaleU (-5) < t)).card = 1
    rw [hpos_filt, Multiset.card_singleton]
  have hneg1 : exteriorNegRootCount (-5) 0 1 (-5) = 1 := by
    change (P.roots.filter (fun t ↦ t < -scaleU (-5))).card = 1
    rw [hneg_filt, Multiset.card_singleton]
  have hext2 : exteriorRootCount (-5) 0 1 (-5) = 2 := by
    rw [exteriorRootCount_eq_add, hpos1, hneg1]
  have hno_root_left : ∀ x ∈ Set.Icc (-2 : ℝ) (-3 / 2), P.eval x ≠ 0 := by
    intro x hx
    simp only [P, eval_depressedQuintic, Set.mem_Icc] at hx ⊢
    let h := x + 2
    have hh0 : 0 ≤ h := by dsimp [h]; linarith [hx.1]
    have hh1 : h ≤ 1 / 2 := by dsimp [h]; linarith [hx.2]
    have hid : x ^ 5 + (-5) * x ^ 3 + 0 * x ^ 2 + 1 * x + (-5) =
        1 + 21 * h - 50 * h ^ 2 + 35 * h ^ 3 - 10 * h ^ 4 + h ^ 5 := by
      dsimp [h]; ring
    rw [hid]
    have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
    have hh3 : 0 ≤ h ^ 3 := by positivity
    have hh5 : 0 ≤ h ^ 5 := by positivity
    rcases le_or_gt h (21 / 50) with hle | hgt
    · nlinarith
    · have h3_lb : (21 / 50 : ℝ) ^ 3 ≤ h ^ 3 := by nlinarith
      nlinarith
  have hno_root_right : ∀ x ∈ Set.Icc (-1 : ℝ) 2, P.eval x ≠ 0 := by
    intro x hx
    simp only [P, eval_depressedQuintic, Set.mem_Icc] at hx ⊢
    rcases le_or_gt x 0 with hx0 | hx0
    · let s := -x
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hs1 : s ≤ 1 := by dsimp [s]; linarith [hx.1]
      have hid : x ^ 5 + (-5) * x ^ 3 + 0 * x ^ 2 + 1 * x + (-5) =
          -s ^ 5 - s * (1 - s ^ 2) + 4 * s ^ 3 - 5 := by
        dsimp [s]; ring
      rw [hid]
      have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
      have hs3 : s ^ 3 ≤ 1 := by nlinarith
      have hs5 : 0 ≤ s ^ 5 := by positivity
      nlinarith
    · have hx2 : x ^ 2 ≤ 4 := by nlinarith [hx.2]
      have hx3 : 0 ≤ x ^ 3 := by positivity
      have hid : x ^ 5 + (-5) * x ^ 3 + 0 * x ^ 2 + 1 * x + (-5) =
          x ^ 3 * (x ^ 2 - 5) + (x - 5) := by ring
      rw [hid]
      nlinarith [hx.2]
  have hint_eq_mid : P.roots.filter (fun t ↦ -scaleU (-5) ≤ t ∧ t ≤ scaleU (-5)) =
      P.roots.filter (fun t ↦ -3 / 2 ≤ t ∧ t ≤ -1) := by
    ext x
    rw [hu, Multiset.count_filter, Multiset.count_filter]
    by_cases hx : x ∈ P.roots
    · have hPx : P.eval x = 0 := (mem_roots hP).1 hx
      have hiff : (-2 ≤ x ∧ x ≤ 2) ↔ (-3 / 2 ≤ x ∧ x ≤ -1) := by
        refine ⟨fun h ↦ ?_, fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
        by_contra hnot
        by_cases hlt : x < -3 / 2
        · exact hno_root_left x ⟨h.1, hlt.le⟩ hPx
        · push Not at hlt
          by_cases hgt : -1 < x
          · exact hno_root_right x ⟨hgt.le, h.2⟩ hPx
          · push Not at hgt
            exact hnot ⟨hlt, hgt⟩
      by_cases h1 : -2 ≤ x ∧ x ≤ 2
      · have h2 := hiff.1 h1
        simp [h1, h2]
      · have h2 : ¬(-3 / 2 ≤ x ∧ x ≤ -1) := fun h2 ↦ h1 (hiff.2 h2)
        simp [h1, h2]
    · simp [Multiset.count_eq_zero.2 hx]
  have hmid_filt : P.roots.filter (fun t ↦ -3 / 2 ≤ t ∧ t ≤ -1) = {t₀} := by
    refine unique_simple_root_on_Icc_of_deriv_ne_zero (I := Set.Icc (-3 / 2) (-1)) hP
      Set.ordConnected_Icc (fun x hx ↦ ?_) ⟨ht₀.1.le, ht₀.2.le⟩ hPt₀
    rw [deriv_depressedQuintic_three]
    have hx2_lo : 1 ≤ x ^ 2 := by nlinarith [hx.1, hx.2]
    have hx2_hi : x ^ 2 ≤ 9 / 4 := by nlinarith [hx.1, hx.2]
    have hid : 5 * x ^ 4 - 15 * x ^ 2 + 1 = 5 * (x ^ 2 - 1) * (x ^ 2 - 2) - 9 := by ring
    rw [hid]
    nlinarith
  have hint1 : interiorRootCount (-5) 0 1 (-5) = 1 := by
    change (P.roots.filter (fun t ↦ -scaleU (-5) ≤ t ∧ t ≤ scaleU (-5))).card = 1
    rw [hint_eq_mid, hmid_filt, Multiset.card_singleton]
  have hreal3 : realRootCount P = 3 := by
    rw [realRootCount_depressedQuintic_eq_interior_add_exterior (by norm_num : (-5 : ℝ) < 0),
      hint1, hext2]
  have hcomp2 : nonRealComplexRootCount P = 2 :=
    nonRealComplexRootCount_eq_two_of_realRootCount_eq_three 0 1 (-5) hreal3
  exact ⟨hpos1, hneg1, hext2, hint1, hreal3, hcomp2, ⟨t_pos, ht_pos, hPt_pos⟩,
    ⟨t_neg, ht_neg, hPt_neg⟩, ⟨t₀, ⟨by linarith [ht₀.1], ht₀.2⟩, hPt₀⟩⟩

/-! ### Section 5.3: One Real Root (`P(t) = t^5 - 5t^3 + t^2 + 2t + 5`) -/

/-- Trigonometric scaling, parameters, and endpoint values for
$P(t) = t^5 - 5t^3 + t^2 + 2t + 5$ ($m = -5$, $n = 1$, $p = 2$, $q = 5$): $u = 2$, $\alpha = 2$,
$\beta = -3$, $\gamma = 5/2$, $f(0) = 5/2 > 0$, and $f(\pi) = 13/2 > 0$. -/
theorem example_one_params :
    scaleU (-5) = 2 ∧
      trigAlpha (-5) 1 = 2 ∧
      trigBeta (-5) 2 = -3 ∧
      trigGamma (-5) 5 = 5 / 2 ∧
      quinticTrigF (-5) 1 2 5 0 = 5 / 2 ∧
      quinticTrigF (-5) 1 2 5 Real.pi = 13 / 2 := by
  have hu : scaleU (-5) = 2 := scaleU_neg_five_eq
  have ha : trigAlpha (-5) 1 = 2 := by rw [trigAlpha_def, hu]; norm_num
  have hb : trigBeta (-5) 2 = -3 := by rw [trigBeta_def, hu]; norm_num
  have hg : trigGamma (-5) 5 = 5 / 2 := by rw [trigGamma_def, hu]; norm_num
  refine ⟨hu, ha, hb, hg, ?_, ?_⟩
  · rw [quinticTrigF_def, trigF_zero, ha, hb, hg]; norm_num
  · rw [quinticTrigF_def, trigF_pi, ha, hb, hg]; norm_num

/-- Positivity of $P(t) = t^5 - 5t^3 + t^2 + 2t + 5$ for all $t \ge -2$ and of the reduced
trigonometric function $f(\theta) = 2\cos^2\theta - 3\cos\theta + \cos(5\theta) + 5/2$ for all
$\theta \in \mathbb{R}$. -/
theorem example_one_pos_on_Icc :
    (∀ t : ℝ, -2 ≤ t → 0 < (depressedQuintic (-5) 1 2 5).eval t) ∧
      (∀ θ : ℝ, 0 < quinticTrigF (-5) 1 2 5 θ) := by
  have hP_pos : ∀ t : ℝ, -2 ≤ t → 0 < (depressedQuintic (-5) 1 2 5).eval t := by
    intro t ht
    simp only [eval_depressedQuintic]
    rcases le_or_gt 0 t with ht0 | ht0
    · have hid : t ^ 5 + (-5) * t ^ 3 + 1 * t ^ 2 + 2 * t + 5 =
          t * (t ^ 2 - 5 / 2) ^ 2 + (t - 17 / 8) ^ 2 + 31 / 64 := by ring
      rw [hid]
      have hsq1 : 0 ≤ (t ^ 2 - 5 / 2) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (t - 17 / 8) ^ 2 := sq_nonneg _
      nlinarith
    · have hid : t ^ 5 + (-5) * t ^ 3 + 1 * t ^ 2 + 2 * t + 5 =
          (-t) ^ 3 * (5 - t ^ 2) + (t + 1) ^ 2 + 4 := by ring
      rw [hid]
      have hnt : 0 ≤ (-t) ^ 3 := by nlinarith
      have h5t2 : 1 ≤ 5 - t ^ 2 := by nlinarith
      have hsq : 0 ≤ (t + 1) ^ 2 := sq_nonneg _
      nlinarith
  refine ⟨hP_pos, fun θ ↦ ?_⟩
  rw [quinticTrigF_eq_eval (by norm_num : (-5 : ℝ) < 0), scaleU_neg_five_eq]
  have hge : -2 ≤ 2 * Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  have hpos := hP_pos (2 * Real.cos θ) hge
  positivity

private lemma deriv_depressedQuintic_one (t : ℝ) :
    (derivative (depressedQuintic (-5) 1 2 5)).eval t =
      5 * t ^ 4 - 15 * t ^ 2 + 2 * t + 2 := by
  simp only [depressedQuintic_def, derivative_add, derivative_X_pow, derivative_C_mul,
    derivative_X, derivative_C, eval_add, eval_mul, eval_one, eval_zero, eval_pow, eval_X,
    eval_C]
  ring

/-- Complete root classification and localization for $P(t) = t^5 - 5t^3 + t^2 + 2t + 5$:
$N_{\mathrm{int}} = 0$, $N_{\mathrm{ext}}^+ = 0$, $N_{\mathrm{ext}}^- = 1$ (unique root in
$(-3, -2)$), $N_{\mathrm{ext}} = 1$, $N_{\mathrm{real}} = 1$, and four non-real complex roots. -/
theorem example_one_classification :
    interiorRootCount (-5) 1 2 5 = 0 ∧
      exteriorPosRootCount (-5) 1 2 5 = 0 ∧
      exteriorNegRootCount (-5) 1 2 5 = 1 ∧
      exteriorRootCount (-5) 1 2 5 = 1 ∧
      realRootCount (depressedQuintic (-5) 1 2 5) = 1 ∧
      nonRealComplexRootCount (depressedQuintic (-5) 1 2 5) = 4 ∧
      (∃ t_neg ∈ Set.Ioo (-3 : ℝ) (-2), (depressedQuintic (-5) 1 2 5).eval t_neg = 0) := by
  classical
  let P := depressedQuintic (-5) 1 2 5
  have hP : P ≠ 0 := (monic_depressedQuintic (-5) 1 2 5).ne_zero
  have hu : scaleU (-5) = 2 := scaleU_neg_five_eq
  have hP_pos := example_one_pos_on_Icc.1
  have hint0 : interiorRootCount (-5) 1 2 5 = 0 := by
    change (P.roots.filter (fun t ↦ -scaleU (-5) ≤ t ∧ t ≤ scaleU (-5))).card = 0
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro t ht hI
    rw [hu] at hI
    have heval : P.eval t = 0 := (mem_roots hP).1 ht
    have hpos := hP_pos t hI.1
    linarith
  have hpos0 : exteriorPosRootCount (-5) 1 2 5 = 0 := by
    change (P.roots.filter (fun t ↦ scaleU (-5) < t)).card = 0
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro t ht hgt
    rw [hu] at hgt
    have heval : P.eval t = 0 := (mem_roots hP).1 ht
    have hpos := hP_pos t (by linarith)
    linarith
  have hP_m3 : P.eval (-3) = -100 := by simp [P, eval_depressedQuintic]; norm_num
  have hP_m2 : P.eval (-2) = 13 := by simp [P, eval_depressedQuintic]; norm_num
  obtain ⟨t_neg, ht_neg, hPt_neg⟩ := exists_root_Ioo_of_eval_mul_neg (by norm_num : (-3 : ℝ) ≤ -2)
    (by rw [hP_m3, hP_m2]; norm_num)
  have hneg_filt : P.roots.filter (fun t ↦ t < -scaleU (-5)) = {t_neg} := by
    rw [hu]
    refine unique_simple_root_on_Icc_of_deriv_ne_zero hP Set.ordConnected_Iio
      (fun x hx ↦ ?_) ht_neg.2 hPt_neg
    rw [deriv_depressedQuintic_one]
    have hx2 : 4 < x ^ 2 := by nlinarith [show x < (-2 : ℝ) from hx]
    have hid : 5 * x ^ 4 - 15 * x ^ 2 + 2 * x + 2 =
        x ^ 2 * (5 * x ^ 2 - 16) + (x + 1) ^ 2 + 1 := by ring
    rw [hid]
    have hsq : 0 ≤ (x + 1) ^ 2 := sq_nonneg _
    nlinarith
  have hneg1 : exteriorNegRootCount (-5) 1 2 5 = 1 := by
    change (P.roots.filter (fun t ↦ t < -scaleU (-5))).card = 1
    rw [hneg_filt, Multiset.card_singleton]
  have hext1 : exteriorRootCount (-5) 1 2 5 = 1 := by
    rw [exteriorRootCount_eq_add, hpos0, hneg1]
  have hreal1 : realRootCount P = 1 := by
    rw [realRootCount_depressedQuintic_eq_interior_add_exterior (by norm_num : (-5 : ℝ) < 0),
      hint0, hext1]
  have hcomp4 : nonRealComplexRootCount P = 4 :=
    nonRealComplexRootCount_eq_four_of_realRootCount_eq_one 1 2 5 hreal1
  exact ⟨hint0, hpos0, hneg1, hext1, hreal1, hcomp4, ⟨t_neg, ht_neg, hPt_neg⟩⟩

/-! ### Section 8: Comparison with the Quartic Trigonometric Reduction -/

/-- The depressed monic real quartic polynomial $Q(t) = t^4 + m t^2 + n t + p$, with vanishing
$t^3$ term. -/
noncomputable def depressedQuartic (m n p : ℝ) : ℝ[X] :=
  X ^ 4 + C m * X ^ 2 + C n * X + C p

theorem depressedQuartic_def (m n p : ℝ) :
    depressedQuartic m n p = X ^ 4 + C m * X ^ 2 + C n * X + C p := by
  simp [depressedQuartic]

@[simp, grind =]
theorem eval_depressedQuartic (m n p t : ℝ) :
    (depressedQuartic m n p).eval t = t ^ 4 + m * t ^ 2 + n * t + p := by
  simp [depressedQuartic]

/-- Explicit polynomial formula for the degree-four Chebyshev polynomial of the first kind:
$T_4(X) = 8 X^4 - 8 X^2 + 1$. -/
theorem chebyshev_T_four_eq :
    Polynomial.Chebyshev.T ℝ 4 = 8 * X ^ 4 - 8 * X ^ 2 + 1 := by
  have h2 : Polynomial.Chebyshev.T ℝ 2 = 2 * X ^ 2 - 1 := by
    rw [show (2 : ℤ) = 0 + 2 by rfl, Polynomial.Chebyshev.T_add_two]
    simp only [zero_add, Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one]
    ring
  have h3 : Polynomial.Chebyshev.T ℝ 3 = 4 * X ^ 3 - 3 * X := by
    rw [show (3 : ℤ) = 1 + 2 by rfl, Polynomial.Chebyshev.T_add_two]
    rw [show (1 + 1 : ℤ) = 2 by rfl, h2]
    simp only [Polynomial.Chebyshev.T_one]
    ring
  rw [show (4 : ℤ) = 2 + 2 by rfl, Polynomial.Chebyshev.T_add_two]
  rw [show (2 + 1 : ℤ) = 3 by rfl, h3, h2]
  ring

/-- Quadruple-angle cosine identity $8 \cos^4 \theta - 8 \cos^2 \theta + 1 = \cos(4\theta)$ for all
$\theta \in \mathbb{R}$. -/
theorem chebyshev_four_cos (θ : ℝ) :
    8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 = Real.cos (4 * θ) := by
  have h := congrArg (Polynomial.eval (Real.cos θ)) chebyshev_T_four_eq
  rw [Polynomial.Chebyshev.T_real_cos θ 4] at h
  simpa [Int.cast_ofNat] using h.symm

/-- Trigonometric reduction of the depressed quartic $t^4 + m t^2 + n t + p$ for $m < 0$ under the
substitution $t = \sqrt{-m} \cos \theta$:
$\frac{8}{u^4} Q(u \cos \theta) = \frac{8 n}{u^3} \cos\theta + \cos(4\theta) +
\left(\frac{8 p}{u^4} - 1\right)$. -/
theorem quartic_trig_reduction {m : ℝ} (hm : m < 0) (n p θ : ℝ) :
    let u := Real.sqrt (-m)
    (8 / u ^ 4) * (depressedQuartic m n p).eval (u * Real.cos θ) =
      (8 * n / u ^ 3) * Real.cos θ + Real.cos (4 * θ) + (8 * p / u ^ 4 - 1) := by
  dsimp only
  set u := Real.sqrt (-m)
  have hu_pos : 0 < u := Real.sqrt_pos.2 (neg_pos.2 hm)
  have hu : u ≠ 0 := hu_pos.ne'
  have hu_sq : u ^ 2 = -m := Real.sq_sqrt (neg_nonneg.2 hm.le)
  have hquad : 8 * m / u ^ 2 = -8 := by
    rw [hu_sq]
    have hm0 : m ≠ 0 := hm.ne
    field_simp
  rw [eval_depressedQuartic, ← chebyshev_four_cos θ]
  calc
    (8 / u ^ 4) * ((u * Real.cos θ) ^ 4 + m * (u * Real.cos θ) ^ 2 + n * (u * Real.cos θ) + p)
      = 8 * Real.cos θ ^ 4 + (8 * m / u ^ 2) * Real.cos θ ^ 2 +
          (8 * n / u ^ 3) * Real.cos θ + 8 * p / u ^ 4 := by
        field_simp [hu]
    _ = (8 * n / u ^ 3) * Real.cos θ +
          (8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1) + (8 * p / u ^ 4 - 1) := by
        rw [hquad]
        ring

/-! ### Section 9.1: General Degree-$d$ Chebyshev Cancellation -/

private noncomputable def chebyshevResidual (d : ℕ) : ℝ[X] :=
  Polynomial.Chebyshev.T ℝ (d : ℤ) -
    (C ((2 : ℝ) ^ (d - 1)) * X ^ d - C ((d : ℝ) * (2 : ℝ) ^ (d - 3)) * X ^ (d - 2))

private lemma chebyshev_T_three_eq :
    Polynomial.Chebyshev.T ℝ 3 = 4 * X ^ 3 - 3 * X := by
  have h2 : Polynomial.Chebyshev.T ℝ 2 = 2 * X ^ 2 - 1 := by
    rw [show (2 : ℤ) = 0 + 2 by rfl, Polynomial.Chebyshev.T_add_two]
    simp only [zero_add, Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one]
    ring
  rw [show (3 : ℤ) = 1 + 2 by rfl, Polynomial.Chebyshev.T_add_two]
  rw [show (1 + 1 : ℤ) = 2 by rfl, h2]
  simp only [Polynomial.Chebyshev.T_one]
  ring

private lemma natDegree_chebyshevResidual_three : (chebyshevResidual 3).natDegree ≤ 0 := by
  have h0 : chebyshevResidual 3 = 0 := by
    simp only [chebyshevResidual, Nat.cast_ofNat]
    rw [chebyshev_T_three_eq]
    norm_num
    simp only [C_ofNat]
    ring
  simp [h0]

private lemma natDegree_chebyshevResidual_four : (chebyshevResidual 4).natDegree ≤ 1 := by
  have h1 : chebyshevResidual 4 = 1 := by
    simp only [chebyshevResidual, Nat.cast_ofNat]
    rw [chebyshev_T_four_eq]
    norm_num
    simp only [C_ofNat]
    ring
  simp [h1]

private lemma chebyshevResidual_step {k : ℕ} (hk : 3 ≤ k) :
    chebyshevResidual (k + 2) =
      2 * X * chebyshevResidual (k + 1) +
        C ((k : ℝ) * (2 : ℝ) ^ (k - 3)) * X ^ (k - 2) -
        chebyshevResidual k := by
  have hT : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
      2 * X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
        Polynomial.Chebyshev.T ℝ (k : ℤ) := by
    have heq : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    have heq1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [heq, heq1, Polynomial.Chebyshev.T_add_two]
  have hk1 : k + 1 - 1 = k := by omega
  have hk1_3 : k + 1 - 3 = k - 2 := by omega
  have hk1_2 : k + 1 - 2 = k - 1 := by omega
  have hk2_1 : k + 2 - 1 = k + 1 := by omega
  have hk2_3 : k + 2 - 3 = k - 1 := by omega
  have hk2_2 : k + 2 - 2 = k := by omega
  have hp1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' (2 : ℝ) k
  have hp2 : (2 : ℝ) ^ (k - 1) = 2 * (2 : ℝ) ^ (k - 2) := by
    rw [← pow_succ' (2 : ℝ) (k - 2), show (k - 2 : ℕ) + 1 = k - 1 by omega]
  have hx1 : (X : ℝ[X]) * X ^ (k + 1) = X ^ (k + 2) := by ring
  have hx2 : (X : ℝ[X]) * X ^ (k - 1) = X ^ k := by
    rw [show (k : ℕ) = (k - 1) + 1 by omega, pow_succ']
    simp
  rw [chebyshevResidual, hT]
  simp only [chebyshevResidual, hk1, hk1_3, hk1_2, hk2_1, hk2_3, hk2_2, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]
  calc
    2 * X * Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1) - Polynomial.Chebyshev.T ℝ (k : ℤ) -
        (C ((2 : ℝ) ^ (k + 1)) * X ^ (k + 2) -
          C (((k : ℝ) + 2) * (2 : ℝ) ^ (k - 1)) * X ^ k)
      = 2 * X * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1) -
          (C ((2 : ℝ) ^ k) * X ^ (k + 1) -
            C (((k : ℝ) + 1) * (2 : ℝ) ^ (k - 2)) * X ^ (k - 1))) +
          C ((k : ℝ) * (2 : ℝ) ^ (k - 3)) * X ^ (k - 2) -
          (Polynomial.Chebyshev.T ℝ (k : ℤ) -
            (C ((2 : ℝ) ^ (k - 1)) * X ^ k -
              C ((k : ℝ) * (2 : ℝ) ^ (k - 3)) * X ^ (k - 2))) +
          (C ((2 : ℝ) ^ k) * (2 * (X * X ^ (k + 1))) - C ((2 : ℝ) ^ (k + 1)) * X ^ (k + 2)) +
          (C (((k : ℝ) + 2) * (2 : ℝ) ^ (k - 1)) * X ^ k -
            C (((k : ℝ) + 1) * (2 : ℝ) ^ (k - 2)) * (2 * (X * X ^ (k - 1))) -
            C ((2 : ℝ) ^ (k - 1)) * X ^ k) := by ring
    _ = 2 * X * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1) -
          (C ((2 : ℝ) ^ k) * X ^ (k + 1) -
            C (((k : ℝ) + 1) * (2 : ℝ) ^ (k - 2)) * X ^ (k - 1))) +
          C ((k : ℝ) * (2 : ℝ) ^ (k - 3)) * X ^ (k - 2) -
          (Polynomial.Chebyshev.T ℝ (k : ℤ) -
            (C ((2 : ℝ) ^ (k - 1)) * X ^ k -
              C ((k : ℝ) * (2 : ℝ) ^ (k - 3)) * X ^ (k - 2))) := by
        rw [hx1, hx2, hp1, hp2]
        simp only [map_mul, map_add, map_one, map_ofNat]
        ring

/-- For every degree $d \ge 3$, the degree-$d$ Chebyshev polynomial of the first kind satisfies
$T_d(X) = 2^{d-1} X^d - d \cdot 2^{d-3} X^{d-2} + R_d(X)$ where $\deg R_d \le d - 3$. -/
theorem chebyshev_T_top_three_terms {d : ℕ} (hd : 3 ≤ d) :
    (Polynomial.Chebyshev.T ℝ (d : ℤ) -
      (C ((2 : ℝ) ^ (d - 1)) * X ^ d -
        C ((d : ℝ) * (2 : ℝ) ^ (d - 3)) * X ^ (d - 2))).natDegree ≤ d - 3 := by
  change (chebyshevResidual d).natDegree ≤ d - 3
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases eq_or_lt_of_le hd with rfl | hd4
    · exact natDegree_chebyshevResidual_three
    · rcases eq_or_lt_of_le (show 4 ≤ d by omega) with rfl | hd5
      · exact natDegree_chebyshevResidual_four
      · obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
        have hk3 : 3 ≤ k := by omega
        rw [chebyshevResidual_step hk3]
        have h1 : (2 * X * chebyshevResidual (k + 1)).natDegree ≤ k - 1 := by
          have h2X : (2 * X : ℝ[X]).natDegree ≤ 1 := by
            simp
          have hih := ih (k + 1) (by omega) (by omega)
          exact (natDegree_mul_le).trans (by omega)
        have h2 : (C ((k : ℝ) * (2 : ℝ) ^ (k - 3)) * X ^ (k - 2)).natDegree ≤ k - 1 :=
          (natDegree_C_mul_X_pow_le _ _).trans (by omega)
        have h3 : (chebyshevResidual k).natDegree ≤ k - 1 :=
          (ih k (by omega) hk3).trans (by omega)
        exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)

/-- General degree-$d$ Chebyshev cancellation: for every $d \ge 3$ and $m < 0$, setting
$u = 2\sqrt{-m / d}$ and substituting $t = u \cos \theta$ cancels the $t^d$ and $t^{d-2}$ terms
against the top two nonzero terms of $T_d(\cos\theta) = \cos(d\theta)$, leaving a residual of
degree at most $d - 3$ in $\cos\theta$. -/
theorem general_degree_chebyshev_cancellation {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm : m < 0)
    (θ : ℝ) :
    let u := 2 * Real.sqrt (-m / (d : ℝ))
    (2 ^ (d - 1) / u ^ d) * ((u * Real.cos θ) ^ d + m * (u * Real.cos θ) ^ (d - 2)) =
      Real.cos ((d : ℝ) * θ) -
        (Polynomial.Chebyshev.T ℝ (d : ℤ) -
          (C ((2 : ℝ) ^ (d - 1)) * X ^ d -
            C ((d : ℝ) * (2 : ℝ) ^ (d - 3)) * X ^ (d - 2))).eval (Real.cos θ) := by
  dsimp only
  set u := 2 * Real.sqrt (-m / (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hm_ne : m ≠ 0 := hm.ne
  have harg_pos : 0 < -m / (d : ℝ) := div_pos (neg_pos.2 hm) hd_pos
  have hu_pos : 0 < u := mul_pos zero_lt_two (Real.sqrt_pos.2 harg_pos)
  have hu : u ≠ 0 := hu_pos.ne'
  have hu_sq : u ^ 2 = 4 * (-m / (d : ℝ)) := by
    dsimp [u]
    rw [mul_pow, Real.sq_sqrt harg_pos.le]
    ring
  have hud : u ^ d = u ^ (d - 2) * u ^ 2 := by
    rw [← pow_add, show d - 2 + 2 = d by omega]
  have h2d : (2 : ℝ) ^ (d - 1) = 4 * (2 : ℝ) ^ (d - 3) := by
    rw [show d - 1 = (d - 3) + 2 by omega, pow_add]
    ring
  have hcoeff : (2 : ℝ) ^ (d - 1) * m / u ^ 2 = -((d : ℝ) * (2 : ℝ) ^ (d - 3)) := by
    rw [h2d, hu_sq]
    field_simp [hm_ne, hd_ne]
  have hT : (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (Real.cos θ) = Real.cos ((d : ℝ) * θ) := by
    simp [Polynomial.Chebyshev.T_real_cos]
  rw [eval_sub, eval_sub, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_pow, eval_X, hT]
  calc
    (2 ^ (d - 1) / u ^ d) * ((u * Real.cos θ) ^ d + m * (u * Real.cos θ) ^ (d - 2))
      = (2 ^ (d - 1) / u ^ d) *
          (u ^ d * Real.cos θ ^ d + m * u ^ (d - 2) * Real.cos θ ^ (d - 2)) := by
        rw [mul_pow, mul_pow]
        ring
    _ = 2 ^ (d - 1) * Real.cos θ ^ d + (2 ^ (d - 1) * m / u ^ 2) * Real.cos θ ^ (d - 2) := by
        rw [hud]
        have hud2 : u ^ (d - 2) ≠ 0 := pow_ne_zero _ hu
        have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero _ hu
        field_simp [hud2, hu2_ne]
    _ = Real.cos ((d : ℝ) * θ) -
          (Real.cos ((d : ℝ) * θ) -
            ((2 : ℝ) ^ (d - 1) * Real.cos θ ^ d -
              (d : ℝ) * (2 : ℝ) ^ (d - 3) * Real.cos θ ^ (d - 2))) := by
        rw [hcoeff]
        ring

/-- Specialization of `general_degree_chebyshev_cancellation` to $d = 5$, recovering the quintic
leading-and-cubic cancellation $16 \cos^5 \theta - 20 \cos^3 \theta = \cos(5\theta) - 5 \cos\theta$.
-/
theorem quintic_cancellation_from_general {m : ℝ} (hm : m < 0) (θ : ℝ) :
    (16 / scaleU m ^ 5) * ((scaleU m * Real.cos θ) ^ 5 + m * (scaleU m * Real.cos θ) ^ 3) =
      Real.cos (5 * θ) - 5 * Real.cos θ := by
  have h := general_degree_chebyshev_cancellation (d := 5) (by omega) hm θ
  dsimp only at h
  have hu : 2 * Real.sqrt (-m / (5 : ℕ)) = scaleU m := by
    rw [scaleU_eq_two_mul_sqrt_div m]
    norm_num
  rw [hu] at h
  norm_num [chebyshev_T_five_eq] at h
  linarith

end Papers.arxiv_2603_28352
