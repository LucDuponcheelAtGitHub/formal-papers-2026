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

public import Papers.arxiv_2604_15396.DirichletEta
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Definitions and Preliminaries for the Salem Integral Equation

This module formalizes the foundational definitions (Section 1) and preliminary identities
("Proof of the new equivalence") from Benito J. González and Emilio R. Negrín, *"A new equivalence
to the Riemann Hypothesis by means of the Salem integral equation"* (`arXiv:2604.15396v1`, 2026):

* `Papers.arxiv_2604_15396.CriticalStripRiemannHypothesis` and
  `Papers.arxiv_2604_15396.riemannHypothesis_iff_criticalStripRiemannHypothesis`: equivalence
  between Mathlib's `RiemannHypothesis` and the paper's critical-strip statement that every zero
  of $\zeta(s)$ in $0 < \mathrm{Re} s < 1$ satisfies $\mathrm{Re} s = 1/2$.
* `Papers.arxiv_2604_15396.salemIntegral`, `Papers.arxiv_2604_15396.SalemBoundedCondition`,
  `Papers.arxiv_2604_15396.salemPureMode`, and `Papers.arxiv_2604_15396.SalemModeCondition`:
  the Salem integral operator $\int_0^\infty \frac{t^{\delta-1}}{e^{xt}+1} f(t)\,\mathrm{d}t$,
  Salem's bounded-measurable uniqueness condition, and the pure-imaginary power test family
  $f_\gamma(t) = t^{i\gamma}$.
* `Papers.arxiv_2604_15396.salemPureMode_eq_exp`,
  `Papers.arxiv_2604_15396.norm_salemPureMode`,
  `Papers.arxiv_2604_15396.aestronglyMeasurable_salemPureMode`, and
  `Papers.arxiv_2604_15396.salemBoundedCondition_imp_salemModeCondition`: verification that
  $f_\gamma(t) = t^{i\gamma} = e^{i\gamma \ln t}$ is measurable of modulus $1$ on $(0, \infty)$ and
  therefore non-null almost everywhere.
* `Papers.arxiv_2604_15396.riemannZeta_eq_tsum_of_one_lt_re`,
  `Papers.arxiv_2604_15396.tendsto_dirichletEta_partialSum`,
  `Papers.arxiv_2604_15396.dirichletEta_eq_one_sub_two_cpow_mul_riemannZeta`, and
  `Papers.arxiv_2604_15396.salemIntegral_salemPureMode_eq`: the series and analytic continuation
  identities for $\zeta(s)$ and $\eta(s)$ together with Eq. (1) of the paper.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2604_15396

/-! ### Critical-Strip Formulation of the Riemann Hypothesis -/

/-- Explicit critical-strip formulation of the Riemann Hypothesis from Section 1 of the paper:
all zeros of the Riemann zeta function $\zeta(s)$ in the open strip $0 < \mathrm{Re} s < 1$
lie on the critical line $\mathrm{Re} s = 1/2$. -/
@[expose] def CriticalStripRiemannHypothesis : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2

/-- Mathlib's `RiemannHypothesis` is equivalent to `CriticalStripRiemannHypothesis`. -/
theorem riemannHypothesis_iff_criticalStripRiemannHypothesis :
    RiemannHypothesis ↔ CriticalStripRiemannHypothesis := by
  constructor
  · intro hRH s hre0 hre1 hζ
    refine hRH s hζ ?_ ?_
    · rintro ⟨n, rfl⟩
      have hneg : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by norm_num
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · intro h1
      rw [h1, Complex.one_re] at hre1
      exact lt_irrefl 1 hre1
  · intro hCS s hζ htriv hone
    have hre1 : s.re < 1 := by
      by_contra hge
      push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hζ
    have hre0 : 0 < s.re := by
      by_contra hle
      push Not at hle
      exact htriv ((riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hζ)
    exact hCS s hre0 hre1 hζ

/-! ### The Salem Integral Operator and Pure-Imaginary Power Modes -/

/-- The Salem integral operator at parameter $\delta \in \mathbb{R}$, sending
$f : \mathbb{R} \to \mathbb{C}$ and $x > 0$ to
$\int_{(0, \infty)} \frac{t^{\delta - 1}}{e^{xt} + 1} f(t)\,\mathrm{d}t$. -/
@[expose] noncomputable def salemIntegral (δ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((δ : ℂ) - 1) / (Complex.exp ((x : ℂ) * t) + 1) * f t

/-- Function-level unfolding of `salemIntegral`. -/
theorem salemIntegral_def (δ : ℝ) (f : ℝ → ℂ) :
    salemIntegral δ f = fun x : ℝ ↦
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((δ : ℂ) - 1) / (Complex.exp ((x : ℂ) * t) + 1) * f t :=
  rfl

/-- Salem's bounded-measurable uniqueness condition at $\delta \in \mathbb{R}$: every bounded,
Lebesgue-measurable (a.e. strongly measurable) function $f : \mathbb{R} \to \mathbb{C}$ satisfying
$\int_0^\infty \frac{t^{\delta - 1}}{e^{xt} + 1} f(t)\,\mathrm{d}t = 0$ for all $x > 0$ vanishes
almost everywhere on $(0, \infty)$. -/
@[expose] def SalemBoundedCondition (δ : ℝ) : Prop :=
  ∀ f : ℝ → ℂ, AEStronglyMeasurable f (volume.restrict (Ioi 0)) →
    (∃ M : ℝ, ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M) →
    (∀ x : ℝ, 0 < x → salemIntegral δ f x = 0) →
    f =ᵐ[volume.restrict (Ioi 0)] 0

/-- The pure-imaginary power test function $f_\gamma(t) = t^{i\gamma}$ ($\gamma \in \mathbb{R}$). -/
@[expose] noncomputable def salemPureMode (γ : ℝ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ ((γ : ℂ) * Complex.I)

/-- Function-level unfolding of `salemPureMode`. -/
theorem salemPureMode_def (γ : ℝ) :
    salemPureMode γ = fun t : ℝ ↦ (t : ℂ) ^ ((γ : ℂ) * Complex.I) := rfl

/-- Non-existence of solutions of type $f(t) = t^{i\gamma}$ ($t \in (0, \infty)$,
$\gamma \in \mathbb{R}$) to the Salem integral equation at parameter $\delta \in \mathbb{R}$. -/
@[expose] def SalemModeCondition (δ : ℝ) : Prop :=
  ∀ γ : ℝ, ¬ ∀ x : ℝ, 0 < x → salemIntegral δ (salemPureMode γ) x = 0

/-- For $t > 0$ and $\gamma \in \mathbb{R}$, $t^{i\gamma} = e^{i\gamma \ln t}$. -/
theorem salemPureMode_eq_exp {γ t : ℝ} (ht : 0 < t) :
    salemPureMode γ t = Complex.exp (Complex.I * (γ : ℂ) * Real.log t) := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [salemPureMode, Complex.cpow_def_of_ne_zero ht_ne, ← Complex.ofReal_log ht.le]
  congr 1
  ring

/-- For every $t > 0$ and $\gamma \in \mathbb{R}$, $|t^{i\gamma}| = 1$. -/
theorem norm_salemPureMode {γ t : ℝ} (ht : 0 < t) :
    ‖salemPureMode γ t‖ = 1 := by
  rw [salemPureMode, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp

/-- For every $\gamma \in \mathbb{R}$, $t \mapsto t^{i\gamma}$ is Lebesgue-measurable (a.e.
strongly measurable) on $(0, \infty)$. -/
theorem aestronglyMeasurable_salemPureMode (γ : ℝ) :
    AEStronglyMeasurable (salemPureMode γ) (volume.restrict (Ioi 0)) := by
  refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
  refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
  exact Complex.continuousAt_ofReal_cpow_const t ((γ : ℂ) * Complex.I) (Or.inr ht.ne')

/-- For every $\delta \in \mathbb{R}$, Salem's bounded-measurable uniqueness condition implies the
non-existence of pure-imaginary power solutions $f(t) = t^{i\gamma}$. -/
theorem salemBoundedCondition_imp_salemModeCondition {δ : ℝ} (h : SalemBoundedCondition δ) :
    SalemModeCondition δ := by
  intro γ hsol
  have hae : salemPureMode γ =ᵐ[volume.restrict (Ioi 0)] 0 :=
    h (salemPureMode γ) (aestronglyMeasurable_salemPureMode γ)
      ⟨1, fun t ht ↦ (norm_salemPureMode ht).le⟩ hsol
  have h1 : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), False := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with t ht hzero
    have hnorm := congr_arg norm hzero
    rw [norm_salemPureMode ht, Pi.zero_apply, norm_zero] at hnorm
    norm_num at hnorm
  have hvol : (volume.restrict (Ioi (0 : ℝ))) univ = 0 := by
    simpa using ae_iff.mp h1
  rw [Measure.restrict_apply_univ] at hvol
  simp at hvol

/-! ### Series Representations and Eq. (1) -/

/-- For $\mathrm{Re} s > 1$, $\zeta(s) = \sum_{n=0}^\infty (n + 1)^{-s}$. -/
theorem riemannZeta_eq_tsum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s :=
  zeta_eq_tsum_one_div_nat_add_one_cpow hs

/-- For $\mathrm{Re} s > 0$, the partial sums $\sum_{n=0}^{N-1} (-1)^n (n + 1)^{-s}$
converge to `dirichletEta s` as $N \to \infty$. -/
theorem tendsto_dirichletEta_partialSum {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s)
      atTop (𝓝 (dirichletEta s)) :=
  tendsto_dirichletEta_sum_range_of_re_pos hs

/-- Away from $s = 1$, $\eta(s) = (1 - 2^{1 - s})\,\zeta(s)$. -/
theorem dirichletEta_eq_one_sub_two_cpow_mul_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s :=
  dirichletEta_of_ne_one hs

/-- Equation (1) of the paper evaluated on $f(t) = t^{i\gamma}$: for $\delta > 0$,
$\gamma \in \mathbb{R}$, and $x > 0$,
$$\int_0^\infty \frac{t^{\delta - 1}}{e^{xt} + 1} t^{i\gamma}\,\mathrm{d}t
  = x^{-(\delta + i\gamma)}\,\Gamma(\delta + i\gamma)\,\eta(\delta + i\gamma).$$ -/
theorem salemIntegral_salemPureMode_eq {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) {x : ℝ} (hx : 0 < x) :
    salemIntegral δ (salemPureMode γ) x =
      (x : ℂ) ^ (-((δ : ℂ) + (γ : ℂ) * Complex.I)) *
        Complex.Gamma ((δ : ℂ) + (γ : ℂ) * Complex.I) *
        dirichletEta ((δ : ℂ) + (γ : ℂ) * Complex.I) := by
  set s : ℂ := (δ : ℂ) + (γ : ℂ) * Complex.I
  have hs : 0 < s.re := by simp [s, hδ]
  have hcongr : EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ ((δ : ℂ) - 1) / (Complex.exp ((x : ℂ) * t) + 1) * salemPureMode γ t)
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) / (Complex.exp ((x : ℂ) * t) + 1)) (Ioi 0) := by
    intro t ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    dsimp only [salemPureMode]
    rw [div_mul_eq_mul_div, ← Complex.cpow_add _ _ ht_ne]
    congr 2
    simp only [s]
    ring
  rw [salemIntegral, setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact integral_Ioi_cpow_sub_one_div_exp_add_one hs hx

end Papers.arxiv_2604_15396
