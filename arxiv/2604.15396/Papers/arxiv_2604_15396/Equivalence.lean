/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benito J. González, Emilio R. Negrín, "A
   new equivalence to the Riemann Hypothesis by means of the Salem integral equation",
   arXiv:2604.15396 (v1), https://arxiv.org/abs/2604.15396. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15396.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# The New Equivalence to the Riemann Hypothesis via Pure-Imaginary Power Modes

This module formalizes the main proof of Benito J. González and Emilio R. Negrín,
*"A new equivalence to the Riemann Hypothesis by means of the Salem integral equation"*
(`arXiv:2604.15396v1`, 2026):

* `Papers.arxiv_2604_15396.riemannZeta_eq_zero_iff_forall_salemIntegral_eq_zero`: for
  $0 < \delta < 1$ and $\gamma \in \mathbb{R}$, $\zeta(\delta + i\gamma) = 0$ if and only if
  $\int_0^\infty \frac{t^{\delta - 1}}{e^{xt} + 1} t^{i\gamma}\,\mathrm{d}t = 0$ for all $x > 0$.
* `Papers.arxiv_2604_15396.riemannHypothesis_iff_forall_ne_half_salemModeCondition`: the Riemann
  Hypothesis holds if and only if for every $\delta \in (0, 1) \setminus \{1/2\}$ the Salem
  integral equation has no solution of the form $f(t) = t^{i\gamma}$ ($\gamma \in \mathbb{R}$).
* `Papers.arxiv_2604_15396.riemannZeta_one_sub_eq_zero_iff`: functional-equation zero symmetry
  $\zeta(1 - s) = 0 \iff \zeta(s) = 0$ on the critical strip $0 < \mathrm{Re} s < 1$.
* `Papers.arxiv_2604_15396.riemannHypothesis_iff_forall_gt_half_salemModeCondition`: main theorem
  of the paper — the Riemann Hypothesis holds if and only if for every $\delta \in (1/2, 1)$ the
  Salem integral equation has no solution of the form $f(t) = t^{i\gamma}$
  ($\gamma \in \mathbb{R}$).
-/

public section

namespace Papers.arxiv_2604_15396

/-- On the open critical strip ($0 < \delta < 1$, $\gamma \in \mathbb{R}$), $s = \delta + i\gamma$
is a zero of $\zeta(s)$ if and only if $f(t) = t^{i\gamma}$ solves the Salem integral equation
$\int_0^\infty \frac{t^{\delta - 1}}{e^{xt} + 1} t^{i\gamma}\,\mathrm{d}t = 0$ for every $x > 0$. -/
theorem riemannZeta_eq_zero_iff_forall_salemIntegral_eq_zero
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (γ : ℝ) :
    riemannZeta ((δ : ℂ) + (γ : ℂ) * Complex.I) = 0 ↔
      ∀ x : ℝ, 0 < x → salemIntegral δ (salemPureMode γ) x = 0 := by
  set s : ℂ := (δ : ℂ) + (γ : ℂ) * Complex.I
  have hs0 : 0 < s.re := by simp [s, hδ0]
  have hs1 : s.re < 1 := by simp [s, hδ1]
  have hΓ_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  rw [← dirichletEta_eq_zero_iff_riemannZeta_eq_zero hs1]
  constructor
  · intro hη x hx
    rw [salemIntegral_salemPureMode_eq hδ0 γ hx, hη, mul_zero]
  · intro hall
    have h1 := hall 1 zero_lt_one
    rw [salemIntegral_salemPureMode_eq hδ0 γ zero_lt_one] at h1
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul, mul_eq_zero] at h1
    exact h1.resolve_left hΓ_ne

/-- Intermediate equivalence (lines 114–118 of the paper): the Riemann Hypothesis holds if and
only if for every $0 < \delta < 1$ with $\delta \ne 1/2$, the Salem integral equation has no
solutions of type $f(t) = t^{i\gamma}$ ($\gamma \in \mathbb{R}$). -/
theorem riemannHypothesis_iff_forall_ne_half_salemModeCondition :
    RiemannHypothesis ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 → δ ≠ 1 / 2 → SalemModeCondition δ := by
  rw [riemannHypothesis_iff_criticalStripRiemannHypothesis]
  constructor
  · intro hCS δ hδ0 hδ1 hne γ hsol
    have hζ : riemannZeta ((δ : ℂ) + (γ : ℂ) * Complex.I) = 0 :=
      (riemannZeta_eq_zero_iff_forall_salemIntegral_eq_zero hδ0 hδ1 γ).mpr hsol
    have hre : ((δ : ℂ) + (γ : ℂ) * Complex.I).re = 1 / 2 :=
      hCS _ (by simp [hδ0]) (by simp [hδ1]) hζ
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
    exact hne hre
  · intro hmode s hs0 hs1 hζ
    by_contra hne
    have hsplit : s = ((s.re : ℝ) : ℂ) + ((s.im : ℝ) : ℂ) * Complex.I :=
      (Complex.re_add_im s).symm
    rw [hsplit] at hζ
    have hsol : ∀ x : ℝ, 0 < x → salemIntegral s.re (salemPureMode s.im) x = 0 :=
      (riemannZeta_eq_zero_iff_forall_salemIntegral_eq_zero hs0 hs1 s.im).mp hζ
    exact hmode s.re hs0 hs1 hne s.im hsol

/-- Functional-equation symmetry of zeros of $\zeta(s)$ on the open critical strip
$0 < \mathrm{Re} s < 1$: $\zeta(1 - s) = 0$ if and only if $\zeta(s) = 0$. -/
theorem riemannZeta_one_sub_eq_zero_iff {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    riemannZeta (1 - s) = 0 ↔ riemannZeta s = 0 := by
  have one_sub_imp :
      ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → riemannZeta (1 - z) = 0 := by
    intro z hz0 hz1 hz
    have hz_ne0 : ∀ n : ℕ, z ≠ -(n : ℂ) := by
      intro n h
      have hre : z.re = -(n : ℝ) := by simpa using congr_arg Complex.re h
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hz_ne1 : z ≠ 1 := by
      intro h
      rw [h, Complex.one_re] at hz1
      exact lt_irrefl 1 hz1
    rw [riemannZeta_one_sub hz_ne0 hz_ne1, hz, mul_zero]
  refine ⟨fun h ↦ ?_, one_sub_imp s hs0 hs1⟩
  have h1 := one_sub_imp (1 - s) (by simp [hs1]) (by simp [hs0]) h
  simpa using h1

/-- **Main Theorem** (González–Negrín, `arXiv:2604.15396v1`, 2026): the Riemann Hypothesis holds
if and only if for every $1/2 < \delta < 1$ the Salem integral equation
$\int_0^\infty \frac{t^{\delta - 1}}{e^{xt} + 1} f(t)\,\mathrm{d}t = 0$ ($x > 0$) has no
solutions of type $f(t) = t^{i\gamma}$ ($t \in (0, \infty)$, $\gamma \in \mathbb{R}$). -/
theorem riemannHypothesis_iff_forall_gt_half_salemModeCondition :
    RiemannHypothesis ↔
      ∀ δ : ℝ, 1 / 2 < δ → δ < 1 → SalemModeCondition δ := by
  rw [riemannHypothesis_iff_forall_ne_half_salemModeCondition]
  constructor
  · intro hall δ hgt hlt
    exact hall δ (by linarith) hlt (by linarith)
  · intro hgt δ hδ0 hδ1 hne
    rcases lt_trichotomy δ (1 / 2) with hlt | heq | hgt'
    · intro γ hsol
      have hζ : riemannZeta ((δ : ℂ) + (γ : ℂ) * Complex.I) = 0 :=
        (riemannZeta_eq_zero_iff_forall_salemIntegral_eq_zero hδ0 hδ1 γ).mpr hsol
      have hζ_symm : riemannZeta (1 - ((δ : ℂ) + (γ : ℂ) * Complex.I)) = 0 :=
        (riemannZeta_one_sub_eq_zero_iff (by simp [hδ0]) (by simp [hδ1])).mpr hζ
      have h1sub_eq : 1 - ((δ : ℂ) + (γ : ℂ) * Complex.I) =
          (((1 - δ : ℝ) : ℂ) + ((-γ : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [h1sub_eq] at hζ_symm
      have hsol_symm : ∀ x : ℝ, 0 < x → salemIntegral (1 - δ) (salemPureMode (-γ)) x = 0 :=
        (riemannZeta_eq_zero_iff_forall_salemIntegral_eq_zero (by linarith) (by linarith) (-γ)).mp
          hζ_symm
      exact hgt (1 - δ) (by linarith) (by linarith) (-γ) hsol_symm
    · exact absurd heq hne
    · exact hgt δ hgt' hδ1

end Papers.arxiv_2604_15396
