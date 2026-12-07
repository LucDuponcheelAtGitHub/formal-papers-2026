module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taebong Kim, Youngsik Hong, Minsik Kim,
   Sunyoung Choi, Jaewon Jang, Minseo Kim, "A Numerical Realization of Suzuki's
   Weil-Quadratic-Form Operator: The Archimedean Spectral Law, its Universality, and an Operator
   Form of Weil's Positivity Criterion", arXiv:2607.24830 (v3),
   https://arxiv.org/abs/2607.24830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import Papers.arxiv_2607_24830.WeilForm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Truncated Prime Symbols and Physical-Space Shift Identities

Formalizes the critical-line and off-critical truncated von Mangoldt prime symbols, the entire
truncated Dirichlet logarithmic derivative, the windowed Fourier transform and zero-extension
operators, and the physical-space shift identities for delayed prime channels from Kim, Hong,
Kim, Choi, Jang, and Kim (`arXiv:2607.24830v3`, Sections 3.5–3.6, Results R4–R5).

## Main declarations

* `truncPrimeSymbol`, `offCriticalPrimeSymbol`, `truncDirichletLogDeriv`: truncated von Mangoldt
  Dirichlet polynomials on and off the critical line.
* `re_offCriticalPrimeSymbol_half`, `differentiable_truncDirichletLogDeriv`,
  `continuous_offCriticalPrimeSymbol`, `continuous_truncPrimeSymbol`,
  `truncPrimeSymbol_zero_sub_nonneg`: analyticity on `ℂ`, continuity, and zero-frequency
  maximality of the truncated prime symbol.
* `intervalFourier`, `zeroExtend`: windowed Fourier transform and zero extension on `[-a, a]`.
* `integral_max_zero_sub_abs_deriv_eq`, `integral_max_zero_sub_deriv_eq`: physical-space
  shift identities expressing delayed ramp and tent pairings via `zeroExtend`.

## Source correspondence (`arXiv:2607.24830v3`)

* Sections 3.5–3.6 (Results R4–R5): `truncPrimeSymbol` through `integral_max_zero_sub_deriv_eq`.
-/

public section

namespace Papers.arxiv_2607_24830

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators Interval Topology

/-! ### Truncated prime symbols and Fourier–Weil representation (Results R4–R5) -/

section FourierPrimeSymbol

/-- Truncated von Mangoldt prime symbol on the critical line
`D_X(ξ) = ∑_{1 ≤ n ≤ X} (Λ(n) / √n) * cos(ξ * log n)`. -/
noncomputable def truncPrimeSymbol (X ξ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
    (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * Real.cos (ξ * Real.log n)

/-- Definitional unfolding of `truncPrimeSymbol`. -/
theorem truncPrimeSymbol_def (X ξ : ℝ) : truncPrimeSymbol X ξ =
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * Real.cos (ξ * Real.log n) := by rfl

/-- Pointwise evaluation of `truncPrimeSymbol`. -/
@[simp, grind =]
theorem truncPrimeSymbol_apply (X ξ : ℝ) : truncPrimeSymbol X ξ =
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * Real.cos (ξ * Real.log n) := by rfl

/-- Off-critical truncated prime Dirichlet polynomial
`∑_{1 ≤ n ≤ X} Λ(n) * n^{-(σ + iξ)}`. -/
noncomputable def offCriticalPrimeSymbol (X σ ξ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (ξ : ℂ) * Complex.I))

/-- Definitional unfolding of `offCriticalPrimeSymbol`. -/
theorem offCriticalPrimeSymbol_def (X σ ξ : ℝ) : offCriticalPrimeSymbol X σ ξ =
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (ξ : ℂ) * Complex.I)) := by
  rfl

/-- Pointwise evaluation of `offCriticalPrimeSymbol`. -/
@[simp, grind =]
theorem offCriticalPrimeSymbol_apply (X σ ξ : ℝ) : offCriticalPrimeSymbol X σ ξ =
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (ξ : ℂ) * Complex.I)) := by
  rfl

/-- Truncated Dirichlet logarithmic derivative `∑_{1 ≤ n ≤ X} Λ(n) * n^{-s}` on `ℂ`. -/
noncomputable def truncDirichletLogDeriv (X : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)

/-- Definitional unfolding of `truncDirichletLogDeriv`. -/
theorem truncDirichletLogDeriv_def (X : ℝ) (s : ℂ) : truncDirichletLogDeriv X s =
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) := by rfl

/-- Pointwise evaluation of `truncDirichletLogDeriv`. -/
@[simp, grind =]
theorem truncDirichletLogDeriv_apply (X : ℝ) (s : ℂ) : truncDirichletLogDeriv X s =
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) := by rfl

/-- On the critical line `σ = 1 / 2`, the real part of `offCriticalPrimeSymbol X (1 / 2) ξ`
equals `truncPrimeSymbol X ξ`. -/
theorem re_offCriticalPrimeSymbol_half (X ξ : ℝ) :
    (offCriticalPrimeSymbol X (1 / 2) ξ).re = truncPrimeSymbol X ξ := by
  rw [offCriticalPrimeSymbol_apply, truncPrimeSymbol_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogn : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) :=
    (Complex.ofReal_log hn_pos.le).symm
  have hexp_arg : ((Real.log n : ℝ) : ℂ) * (-(((1 / 2 : ℝ) : ℂ) + (ξ : ℂ) * Complex.I)) =
      ((-(1 / 2 : ℝ) * Real.log n : ℝ) : ℂ) +
        ((-(ξ * Real.log n) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [Complex.cpow_def_of_ne_zero hcn_ne, hlogn, hexp_arg, Complex.exp_add, ← Complex.ofReal_exp,
    Complex.exp_ofReal_mul_I]
  have hre_prod : (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      (((Real.exp (-(1 / 2 : ℝ) * Real.log n) : ℝ) : ℂ) *
        (((Real.cos (-(ξ * Real.log n)) : ℝ) : ℂ) +
          ((Real.sin (-(ξ * Real.log n)) : ℝ) : ℂ) * Complex.I))).re =
      ArithmeticFunction.vonMangoldt n * Real.exp (-(1 / 2 : ℝ) * Real.log n) *
        Real.cos (-(ξ * Real.log n)) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hre_prod, Real.cos_neg,
    show -(1 / 2 : ℝ) * Real.log n = -(Real.log n * (1 / 2)) by ring,
    Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]
  ring

/-- Evaluation of `truncDirichletLogDeriv X` at `σ + ξ * I` equals `offCriticalPrimeSymbol`. -/
theorem truncDirichletLogDeriv_add_mul_I (X σ ξ : ℝ) :
    truncDirichletLogDeriv X ((σ : ℂ) + (ξ : ℂ) * Complex.I) =
      offCriticalPrimeSymbol X σ ξ := by rfl

/-- For every cutoff `X : ℝ`, `truncDirichletLogDeriv X` is entire on `ℂ` (having no poles, in
contrast to `-ζ'(s) / ζ(s)`). -/
theorem differentiable_truncDirichletLogDeriv (X : ℝ) :
    Differentiable ℂ (truncDirichletLogDeriv X) := by
  rw [show truncDirichletLogDeriv X = fun s : ℂ ↦ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) from rfl]
  refine Differentiable.fun_sum fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hcn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Differentiable.const_mul ?_ _
  have heq : (fun s : ℂ ↦ (n : ℂ) ^ (-s)) =
      fun s : ℂ ↦ Complex.exp (Complex.log (n : ℂ) * (-s)) :=
    funext fun s ↦ Complex.cpow_def_of_ne_zero hcn_ne (-s)
  rw [heq]; fun_prop

/-- Joint continuity of `(σ, ξ) ↦ offCriticalPrimeSymbol X σ ξ` on `ℝ × ℝ`. -/
theorem continuous_offCriticalPrimeSymbol (X : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ offCriticalPrimeSymbol X p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ offCriticalPrimeSymbol X p.1 p.2) =
      fun p : ℝ × ℝ ↦ truncDirichletLogDeriv X ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
    funext fun p ↦ (truncDirichletLogDeriv_add_mul_I X p.1 p.2).symm
  rw [heq]
  exact (differentiable_truncDirichletLogDeriv X).continuous.comp (by fun_prop)

/-- Continuity of `ξ ↦ offCriticalPrimeSymbol X σ ξ` for fixed `X, σ : ℝ`. -/
theorem continuous_offCriticalPrimeSymbol_right (X σ : ℝ) :
    Continuous (offCriticalPrimeSymbol X σ) :=
  (continuous_offCriticalPrimeSymbol X).comp (Continuous.prodMk_right σ)

/-- Continuity of `ξ ↦ truncPrimeSymbol X ξ` for fixed `X : ℝ`. -/
theorem continuous_truncPrimeSymbol (X : ℝ) : Continuous (truncPrimeSymbol X) := by
  have heq : truncPrimeSymbol X = fun ξ : ℝ ↦ (offCriticalPrimeSymbol X (1 / 2) ξ).re :=
    funext fun ξ ↦ (re_offCriticalPrimeSymbol_half X ξ).symm
  rw [heq]
  exact Complex.continuous_re.comp (continuous_offCriticalPrimeSymbol_right X (1 / 2))

/-- Nonnegativity of `truncPrimeSymbol X 0 - truncPrimeSymbol X ξ` for all `X, ξ : ℝ`. -/
theorem truncPrimeSymbol_zero_sub_nonneg (X ξ : ℝ) :
    0 ≤ truncPrimeSymbol X 0 - truncPrimeSymbol X ξ := by
  rw [truncPrimeSymbol_apply, truncPrimeSymbol_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  rw [zero_mul, Real.cos_zero, mul_one, ← mul_one_sub]
  exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    (sub_nonneg.mpr (Real.cos_le_one _))

/-- Windowed Fourier transform `∫ x in (-a)..a, v x * exp(-I * ξ * x)` on `(-a, a)`. -/
noncomputable def intervalFourier (a : ℝ) (v : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x in (-a)..a, v x * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))

/-- Definitional unfolding of `intervalFourier`. -/
theorem intervalFourier_def (a : ℝ) (v : ℝ → ℂ) (ξ : ℝ) : intervalFourier a v ξ =
    ∫ x in (-a)..a, v x * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) := by rfl

/-- Pointwise evaluation of `intervalFourier`. -/
@[simp, grind =]
theorem intervalFourier_apply (a : ℝ) (v : ℝ → ℂ) (ξ : ℝ) : intervalFourier a v ξ =
    ∫ x in (-a)..a, v x * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) := by rfl

/-- Extension by zero of `v : ℝ → ℂ` outside `[-a, a]`. -/
noncomputable def zeroExtend (a : ℝ) (v : ℝ → ℂ) : ℝ → ℂ :=
  Set.indicator (Set.Icc (-a) a) v

/-- Definitional unfolding of `zeroExtend`. -/
theorem zeroExtend_def (a : ℝ) (v : ℝ → ℂ) :
    zeroExtend a v = Set.indicator (Set.Icc (-a) a) v := by rfl

/-- Pointwise evaluation of `zeroExtend`. -/
@[simp, grind =]
theorem zeroExtend_apply (a : ℝ) (v : ℝ → ℂ) (x : ℝ) :
    zeroExtend a v x = Set.indicator (Set.Icc (-a) a) v x := by rfl

/-- Continuity of the zero extension `zeroExtend a v` for `v ∈ H₀¹(-a, a; ℂ)`. -/
theorem continuous_zeroExtend {a : ℝ} (ha : 0 < a) {v : ℝ → ℂ}
    (hv : TauCeti.IsInH1ZeroInterval (-a) a v) : Continuous (zeroExtend a v) := by
  have h1 : ContinuousOn (zeroExtend a v) (Set.Iic (-a)) :=
    (continuousOn_const (c := (0 : ℂ))).congr fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp [zeroExtend, hv.left_eq_zero]
      · simp [zeroExtend, not_le.mpr hlt]
  have h2 : ContinuousOn (zeroExtend a v) (Set.Icc (-a) a) :=
    hv.isInH1Interval.continuousOn.congr fun x hx ↦ by simp [zeroExtend, hx]
  have h3 : ContinuousOn (zeroExtend a v) (Set.Ici a) :=
    (continuousOn_const (c := (0 : ℂ))).congr fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp [zeroExtend, hv.right_eq_zero]
      · simp [zeroExtend, not_le.mpr hlt]
  have h12 : ContinuousOn (zeroExtend a v) (Set.Iic a) := by
    rw [show Set.Iic a = Set.Iic (-a) ∪ Set.Icc (-a) a from by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      exact ⟨fun h ↦ (le_total x (-a)).imp_right fun h' ↦ ⟨h', h⟩,
        fun h ↦ h.elim (fun h' ↦ h'.trans (by linarith)) And.right⟩]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  have huniv : ContinuousOn (zeroExtend a v) Set.univ := by
    rw [show (Set.univ : Set ℝ) = Set.Iic a ∪ Set.Ici a from by
      ext x; exact ⟨fun _ ↦ le_total x a, fun _ ↦ trivial⟩]
    exact h12.union_of_isClosed h3 isClosed_Iic isClosed_Ici
  exact continuousOn_univ.mp huniv

private lemma isInH1Interval_mono {a b c d : ℝ} {v : ℝ → ℂ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hv : TauCeti.IsInH1Interval a b v) :
    TauCeti.IsInH1Interval c d v := by
  rw [TauCeti.isInH1Interval_iff_absolutelyContinuousOnInterval hcd]
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  refine ⟨(hv.absolutelyContinuousOnInterval hab).mono ?_,
    hv.memLp_deriv.mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo hac hdb) le_rfl)⟩
  rw [Set.uIcc_of_le hcd, Set.uIcc_of_le hab]
  exact Set.Icc_subset_Icc hac hdb

private lemma isInH1Interval_of_globally_hasDerivAt {a b : ℝ} {w g : ℝ → ℂ}
    (hd : ∀ x : ℝ, HasDerivAt w (g x) x) (hg : Continuous g) :
    TauCeti.IsInH1Interval a b w :=
  TauCeti.isInH1Interval_of_hasDerivAt_off_countable
    (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt).continuousOn
    countable_empty (fun x _ ↦ hd x)
    (TauCeti.isInL2Interval_iff.mp (TauCeti.isInL2Interval_of_continuousOn hg.continuousOn))

private lemma intervalIntegrable_mul_star_continuous {a b : ℝ} (hab : a ≤ b)
    {u v : ℝ → ℂ} (hu : Continuous u) (hv : TauCeti.IsInH1Interval a b v) :
    IntervalIntegrable (fun y : ℝ ↦ u y * star (deriv v y)) volume a b :=
  TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hab
    (TauCeti.isInL2Interval_of_continuousOn hu.continuousOn)
    (TauCeti.isInL2Interval_iff.mpr hv.memLp_deriv)

private lemma intervalIntegrable_deriv_mul_continuous {a b : ℝ} (hab : a ≤ b)
    {v F : ℝ → ℂ} (hv : TauCeti.IsInH1Interval a b v) (hF : Continuous F) :
    IntervalIntegrable (fun x : ℝ ↦ deriv v x * F x) volume a b :=
  (TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hab
    (TauCeti.isInL2Interval_iff.mpr hv.memLp_deriv)
    (TauCeti.isInL2Interval_of_continuousOn hF.star.continuousOn)).congr fun x _ ↦ by simp

/-- Outer interval integrability of the Weil kernel pairing for continuous `g` and
`v ∈ H₀¹(-a, a; ℂ)`. -/
theorem intervalIntegrable_weil_outer_of_continuous {g : ℝ → ℝ} {a : ℝ} {v : ℝ → ℂ}
    (ha : 0 < a) (hg : Continuous g) (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    IntervalIntegrable
      (fun x : ℝ ↦ ∫ y in (-a)..a, (g (x - y) : ℂ) * deriv v x * star (deriv v y))
      volume (-a) a := by
  have ha_le : -a ≤ a := by linarith
  have hi := integrableOn_weilBilinearForm_integrand ha hg hv hv
  rw [IntegrableOn, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    ← Measure.prod_restrict, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hi
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le]
  exact hi.integral_prod_left.congr
    (Eventually.of_forall fun x ↦ by dsimp only; rw [intervalIntegral.integral_of_le ha_le])

private lemma integrable_of_continuous_support_Icc {a : ℝ} {f : ℝ → ℂ}
    (hf : Continuous f) (hsupp : ∀ x ∉ Set.Icc (-a) a, f x = 0) : Integrable f volume := by
  have hind : f = (Set.Icc (-a) a).indicator f := by
    ext x; by_cases hx : x ∈ Set.Icc (-a) a
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hsupp x hx]
  rw [hind]
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator
    measurableSet_Icc

private lemma integral_sub_deriv_mul_star_eq {a b : ℝ} (hab : a ≤ b) {v : ℝ → ℂ}
    (hv : TauCeti.IsInH1Interval a b v) (hva : v a = 0) :
    ∫ y in a..b, ((b - y : ℝ) : ℂ) * star (deriv v y) = ∫ y in a..b, star (v y) := by
  let u : ℝ → ℂ := fun y ↦ ((b - y : ℝ) : ℂ)
  have hu : TauCeti.IsInH1Interval a b u := TauCeti.isInH1Interval_of_contDiff
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id))
  have hdu : ∀ y : ℝ, HasDerivAt u (-1) y := fun y ↦ by
    simpa [u] using ((hasDerivAt_const y b).sub (hasDerivAt_id' y)).ofReal_comp
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hab hu hv
  have h1 : (∫ y in a..b, deriv u y * star (v y)) = -∫ y in a..b, star (v y) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [(hdu y).deriv]; ring
  rw [h1, show u b = 0 by simp [u], hva, star_zero, zero_mul, mul_zero, sub_self] at hibp
  exact (neg_add_eq_zero.mp hibp).symm

private lemma integral_add_deriv_mul_star_eq {a b : ℝ} (hab : a ≤ b) {v : ℝ → ℂ}
    (hv : TauCeti.IsInH1Interval a b v) (hvb : v b = 0) :
    ∫ y in a..b, ((y - a : ℝ) : ℂ) * star (deriv v y) = -∫ y in a..b, star (v y) := by
  let u : ℝ → ℂ := fun y ↦ ((y - a : ℝ) : ℂ)
  have hu : TauCeti.IsInH1Interval a b u := TauCeti.isInH1Interval_of_contDiff
    (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const))
  have hdu : ∀ y : ℝ, HasDerivAt u 1 y := fun y ↦ by
    simpa [u] using ((hasDerivAt_id' y).sub (hasDerivAt_const y a)).ofReal_comp
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hab hu hv
  have h1 : (∫ y in a..b, deriv u y * star (v y)) = ∫ y in a..b, star (v y) :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [(hdu y).deriv, one_mul]
  rw [h1, show u a = 0 by simp [u], hvb, star_zero, zero_mul, mul_zero, sub_self] at hibp
  exact add_eq_zero_iff_eq_neg'.mp hibp

private lemma integral_max_zero_sub_abs_inner_eq {a L x : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hx : x ∈ Set.Icc (-a) a) {v : ℝ → ℂ} (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    ∫ y in (-a)..a, ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y) =
      (∫ y in (-a)..(max (-a) (x - L)), star (zeroExtend a v y)) -
        ∫ y in (min a (x + L))..a, star (zeroExtend a v y) := by
  have haa : -a ≤ a := by linarith
  set c : ℝ := max (-a) (x - L)
  set d : ℝ := min a (x + L)
  have hac : -a ≤ c := le_max_left _ _
  have hda : d ≤ a := min_le_left _ _
  have hcd : c ≤ d := max_le (le_min haa (by linarith [hx.1]))
    (le_min (by linarith [hx.2]) (by linarith))
  have hint : IntervalIntegrable
      (fun y : ℝ ↦ ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y)) volume (-a) a :=
    intervalIntegrable_mul_star_continuous haa (by fun_prop) hv.isInH1Interval
  have hint1 : IntervalIntegrable
      (fun y : ℝ ↦ ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y)) volume (-a) c :=
    hint.mono_set (by
      rw [Set.uIcc_of_le haa, Set.uIcc_of_le hac]
      exact Set.Icc_subset_Icc_right (hcd.trans hda))
  have hint2 : IntervalIntegrable
      (fun y : ℝ ↦ ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y)) volume c d :=
    hint.mono_set (by
      rw [Set.uIcc_of_le haa, Set.uIcc_of_le hcd]
      exact Set.Icc_subset_Icc hac hda)
  have hint3 : IntervalIntegrable
      (fun y : ℝ ↦ ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y)) volume d a :=
    hint.mono_set (by
      rw [Set.uIcc_of_le haa, Set.uIcc_of_le hda]
      exact Set.Icc_subset_Icc_left (hac.trans hcd))
  have hsplit : (∫ y in (-a)..a, ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y)) =
      (∫ y in (-a)..c, ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y)) +
        (∫ y in c..d, ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y)) +
        ∫ y in d..a, ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpiece1 : (∫ y in (-a)..c, ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y)) =
      ∫ y in (-a)..c, star (zeroExtend a v y) := by
    dsimp only [c]
    rcases le_or_gt (x - L) (-a) with hle | hlt
    · rw [max_eq_left hle, intervalIntegral.integral_same, intervalIntegral.integral_same]
    · rw [max_eq_right hlt.le]
      have h1 : (∫ y in (-a)..(x - L), ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y)) =
          ∫ y in (-a)..(x - L), (((x - L) - y : ℝ) : ℂ) * star (deriv v y) := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hlt.le] at hy
        rw [abs_of_nonneg (by linarith [hy.2]), max_eq_right (by linarith [hy.2])]
        congr 2; ring
      have h2 : (∫ y in (-a)..(x - L), star (v y)) =
          ∫ y in (-a)..(x - L), star (zeroExtend a v y) :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le hlt.le] at hy
          simp [zeroExtend, show y ∈ Set.Icc (-a) a from ⟨hy.1, by linarith [hy.2, hx.2]⟩]
      rw [h1, ← h2]
      exact integral_sub_deriv_mul_star_eq hlt.le
        (isInH1Interval_mono le_rfl hlt.le (by linarith [hx.2]) hv.isInH1Interval) hv.left_eq_zero
  have hpiece2 : (∫ y in c..d, ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y)) = 0 := by
    have hzero : ∀ y ∈ Set.uIcc c d,
        ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y) = 0 := by
      intro y hy
      rw [Set.uIcc_of_le hcd] at hy
      have h1 : x - L ≤ y := (le_max_right (-a) (x - L)).trans hy.1
      have h2 : y ≤ x + L := hy.2.trans (min_le_right a (x + L))
      rw [max_eq_left (sub_nonpos.mpr (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)),
        Complex.ofReal_zero, zero_mul]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hpiece3 : (∫ y in d..a, ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y)) =
      -∫ y in d..a, star (zeroExtend a v y) := by
    dsimp only [d]
    rcases le_or_gt a (x + L) with hle | hlt
    · rw [min_eq_left hle, intervalIntegral.integral_same, intervalIntegral.integral_same, neg_zero]
    · rw [min_eq_right hlt.le]
      have h1 : (∫ y in (x + L)..a, ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y)) =
          ∫ y in (x + L)..a, ((y - (x + L) : ℝ) : ℂ) * star (deriv v y) := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hlt.le] at hy
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.1]), max_eq_right (by linarith [hy.1])]
        congr 2; ring
      have h2 : (∫ y in (x + L)..a, star (v y)) =
          ∫ y in (x + L)..a, star (zeroExtend a v y) :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le hlt.le] at hy
          simp [zeroExtend, show y ∈ Set.Icc (-a) a from ⟨by linarith [hy.1, hx.1], hy.2⟩]
      rw [h1, ← h2]
      exact integral_add_deriv_mul_star_eq hlt.le
        (isInH1Interval_mono (by linarith [hx.1]) hlt.le le_rfl hv.isInH1Interval) hv.right_eq_zero
  rw [hsplit, hpiece1, hpiece2, hpiece3, add_zero, sub_eq_add_neg]

/-- Shift pairing formula for `zeroExtend a v`. -/
theorem integral_zeroExtend_shift_eq {a L : ℝ}
    {v : ℝ → ℂ} (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    (∫ x : ℝ, zeroExtend a v (x + L) * star (zeroExtend a v x)) =
      if _ : L < 2 * a then
        ∫ x in (-a)..(a - L), zeroExtend a v (x + L) * star (zeroExtend a v x)
      else 0 := by
  split_ifs with h
  · have heq : (fun x : ℝ ↦ zeroExtend a v (x + L) * star (zeroExtend a v x)) =
        (Set.Ioc (-a) (a - L)).indicator
          (fun x : ℝ ↦ zeroExtend a v (x + L) * star (zeroExtend a v x)) := by
      ext x
      by_cases hx : x ∈ Set.Ioc (-a) (a - L)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_Ioc, not_and, not_le] at hx
        rcases le_or_gt x (-a) with hx_le | hx_gt
        · rcases eq_or_lt_of_le hx_le with rfl | hx_lt
          · simp [zeroExtend, hv.left_eq_zero]
          · simp [zeroExtend, not_le.mpr hx_lt]
        · have hxL : a < x + L := by linarith [hx hx_gt]
          simp [zeroExtend, not_le.mpr hxL]
    have hind_eq : (∫ x : ℝ, (Set.Ioc (-a) (a - L)).indicator
          (fun x ↦ zeroExtend a v (x + L) * star (zeroExtend a v x)) x) =
        ∫ x : ℝ, zeroExtend a v (x + L) * star (zeroExtend a v x) :=
      MeasureTheory.integral_congr_ae (.of_forall fun x ↦ (congrFun heq x).symm)
    rw [← hind_eq, MeasureTheory.integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (by linarith)]
  · have h2aL : 2 * a ≤ L := not_lt.mp h
    have hzero : (fun x : ℝ ↦ zeroExtend a v (x + L) * star (zeroExtend a v x)) = 0 := by
      ext x
      simp only [Pi.zero_apply, mul_eq_zero, star_eq_zero]
      by_cases hx : x ∈ Set.Icc (-a) a
      · left
        rcases eq_or_lt_of_le (by linarith [hx.1] : a ≤ x + L) with hx_eq | hx_gt
        · simp [zeroExtend, ← hx_eq, hv.right_eq_zero]
        · simp [zeroExtend, not_le.mpr hx_gt]
      · exact Or.inr (by simp [zeroExtend, hx])
    rw [hzero]; simp

private lemma integral_zeroExtend_shift_star_eq {a L : ℝ}
    {v : ℝ → ℂ} (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    (∫ x : ℝ, star (zeroExtend a v (x + L)) * zeroExtend a v x) =
      if _ : L < 2 * a then
        ∫ x in (-a)..(a - L), star (zeroExtend a v (x + L)) * zeroExtend a v x
      else 0 := by
  have h1 := congrArg (starRingEnd ℂ) (integral_zeroExtend_shift_eq (L := L) hv)
  have hL_conj : (starRingEnd ℂ) (∫ x : ℝ, zeroExtend a v (x + L) * star (zeroExtend a v x)) =
      ∫ x : ℝ, star (zeroExtend a v (x + L)) * zeroExtend a v x := by
    rw [← integral_conj]
    refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
    change (starRingEnd ℂ) (zeroExtend a v (x + L) * (starRingEnd ℂ) (zeroExtend a v x)) = _
    rw [map_mul, Complex.conj_conj]; rfl
  rw [hL_conj] at h1
  rw [h1]
  split_ifs with h
  · rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith), ← integral_conj]
    refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
    change (starRingEnd ℂ) (zeroExtend a v (x + L) * (starRingEnd ℂ) (zeroExtend a v x)) = _
    rw [map_mul, Complex.conj_conj]; rfl
  · simp

/-- Physical-space shift identity for `max 0 (|x - y| - L)` with `0 ≤ L`. -/
theorem integral_max_zero_sub_abs_deriv_eq_nonneg {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    {v : ℝ → ℂ} (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    ∫ x in (-a)..a, ∫ y in (-a)..a,
        ((max 0 (|x - y| - L) : ℝ) : ℂ) * deriv v x * star (deriv v y) =
      -∫ x : ℝ, (zeroExtend a v (x + L) * star (zeroExtend a v x) +
        star (zeroExtend a v (x + L)) * zeroExtend a v x) := by
  have haa : -a ≤ a := by linarith
  set V : ℝ → ℂ := zeroExtend a v
  have hV_cont : Continuous V := continuous_zeroExtend ha hv
  let F₁ : ℝ → ℂ := fun z ↦ ∫ y in (-a)..z, star (V y)
  let F₂ : ℝ → ℂ := fun z ↦ ∫ y in z..a, star (V y)
  have hF₁_deriv : ∀ z : ℝ, HasDerivAt F₁ (star (V z)) z := fun z ↦
    intervalIntegral.integral_hasDerivAt_right (hV_cont.star.intervalIntegrable (-a) z)
      (hV_cont.star.stronglyMeasurableAtFilter volume (𝓝 z)) hV_cont.star.continuousAt
  have hF₂_deriv : ∀ z : ℝ, HasDerivAt F₂ (-star (V z)) z := fun z ↦
    intervalIntegral.integral_hasDerivAt_left (hV_cont.star.intervalIntegrable z a)
      (hV_cont.star.stronglyMeasurableAtFilter volume (𝓝 z)) hV_cont.star.continuousAt
  have hF₁_cont : Continuous F₁ :=
    continuous_iff_continuousAt.mpr fun z ↦ (hF₁_deriv z).continuousAt
  have hF₂_cont : Continuous F₂ :=
    continuous_iff_continuousAt.mpr fun z ↦ (hF₂_deriv z).continuousAt
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ deriv v x * F₁ (max (-a) (x - L))) volume (-a) a :=
    intervalIntegrable_deriv_mul_continuous haa hv.isInH1Interval (by fun_prop)
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ deriv v x * F₂ (min a (x + L))) volume (-a) a :=
    intervalIntegrable_deriv_mul_continuous haa hv.isInH1Interval (by fun_prop)
  have houter_congr : (∫ x in (-a)..a, ∫ y in (-a)..a,
        ((max 0 (|x - y| - L) : ℝ) : ℂ) * deriv v x * star (deriv v y)) =
      (∫ x in (-a)..a, deriv v x * F₁ (max (-a) (x - L))) -
        ∫ x in (-a)..a, deriv v x * F₂ (min a (x + L)) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le haa] at hx
    have hpull : (∫ y in (-a)..a,
          ((max 0 (|x - y| - L) : ℝ) : ℂ) * deriv v x * star (deriv v y)) =
        deriv v x * ∫ y in (-a)..a, ((max 0 (|x - y| - L) : ℝ) : ℂ) * star (deriv v y) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [hpull, integral_max_zero_sub_abs_inner_eq ha hL hx hv]
    dsimp only [F₁, F₂]; ring
  have hpart1 : (∫ x in (-a)..a, deriv v x * F₁ (max (-a) (x - L))) =
      -∫ x : ℝ, V (x + L) * star (V x) := by
    rw [integral_zeroExtend_shift_eq hv]
    split_ifs with h
    · have haL1 : -a ≤ -a + L := by linarith
      have haL2 : -a + L ≤ a := by linarith
      have hi_l : IntervalIntegrable (fun x : ℝ ↦ deriv v x * F₁ (max (-a) (x - L)))
          volume (-a) (-a + L) :=
        hi1.mono_set (by
          rw [Set.uIcc_of_le haa, Set.uIcc_of_le haL1]
          exact Set.Icc_subset_Icc_right haL2)
      have hi_r : IntervalIntegrable (fun x : ℝ ↦ deriv v x * F₁ (max (-a) (x - L)))
          volume (-a + L) a :=
        hi1.mono_set (by
          rw [Set.uIcc_of_le haa, Set.uIcc_of_le haL2]
          exact Set.Icc_subset_Icc_left haL1)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_l hi_r]
      have hl_zero : (∫ x in (-a)..(-a + L), deriv v x * F₁ (max (-a) (x - L))) = 0 := by
        rw [← intervalIntegral.integral_zero (a := -a) (b := -a + L)]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le haL1] at hx
        rw [max_eq_left (by linarith [hx.2])]; simp [F₁]
      let W₁ : ℝ → ℂ := fun x ↦ star (F₁ (x - L))
      have hW₁_deriv : ∀ x : ℝ, HasDerivAt W₁ (V (x - L)) x := fun x ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ t - L) 1 x := (hasDerivAt_id' x).sub_const L
        have h2' : HasDerivAt (F₁ ∘ fun t : ℝ ↦ t - L) ((1 : ℝ) • star (V (x - L))) x :=
          HasDerivAt.scomp x (hF₁_deriv (x - L)) h1
        have h2 : HasDerivAt (fun t : ℝ ↦ F₁ (t - L)) (star (V (x - L))) x :=
          h2'.congr_deriv (one_smul ℝ _)
        simpa [W₁, Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x h2
      have hW₁_h1 := isInH1Interval_of_globally_hasDerivAt (a := -a + L) (b := a) hW₁_deriv
        (hV_cont.comp (continuous_id.sub continuous_const))
      have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star haL2
        (isInH1Interval_mono haL1 haL2 le_rfl hv.isInH1Interval) hW₁_h1
      rw [hv.right_eq_zero, show W₁ (-a + L) = 0 by simp [W₁, F₁], star_zero, zero_mul,
        mul_zero, sub_self] at hibp
      have hr_neg : (∫ x in (-a + L)..a, deriv v x * star (W₁ x)) =
          -∫ x in (-a + L)..a, v x * star (deriv W₁ x) := add_eq_zero_iff_eq_neg.mp hibp
      have hr_eq1 : (∫ x in (-a + L)..a, deriv v x * F₁ (max (-a) (x - L))) =
          ∫ x in (-a + L)..a, deriv v x * star (W₁ x) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le haL2] at hx
          rw [max_eq_right (by linarith [hx.1])]; simp [W₁]
      have hr_eq2 : (∫ x in (-a + L)..a, v x * star (deriv W₁ x)) =
          ∫ x in (-a)..(a - L), V (x + L) * star (V x) := by
        have hcongr1 : (∫ x in (-a + L)..a, v x * star (deriv W₁ x)) =
            ∫ x in (-a + L)..a, V x * star (V (x - L)) :=
          intervalIntegral.integral_congr fun x hx ↦ by
            rw [Set.uIcc_of_le haL2] at hx
            rw [(hW₁_deriv x).deriv]
            simp [V, zeroExtend, show x ∈ Set.Icc (-a) a from ⟨by linarith [hx.1], hx.2⟩]
        rw [hcongr1]
        simpa [sub_add_cancel] using intervalIntegral.integral_comp_sub_right
          (fun u : ℝ ↦ V (u + L) * star (V u)) L (a := -a + L) (b := a)
      rw [hl_zero, zero_add, hr_eq1, hr_neg, hr_eq2]
    · rw [neg_zero, ← intervalIntegral.integral_zero (a := -a) (b := a)]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le haa] at hx
      rw [max_eq_left (by linarith [hx.2, not_lt.mp h])]; simp [F₁]
  have hpart2 : (∫ x in (-a)..a, deriv v x * F₂ (min a (x + L))) =
      ∫ x : ℝ, star (V (x + L)) * V x := by
    rw [integral_zeroExtend_shift_star_eq hv]
    split_ifs with h
    · have haL1 : -a ≤ a - L := by linarith
      have haL2 : a - L ≤ a := by linarith
      have hi_l : IntervalIntegrable (fun x : ℝ ↦ deriv v x * F₂ (min a (x + L)))
          volume (-a) (a - L) :=
        hi2.mono_set (by
          rw [Set.uIcc_of_le haa, Set.uIcc_of_le haL1]
          exact Set.Icc_subset_Icc_right haL2)
      have hi_r : IntervalIntegrable (fun x : ℝ ↦ deriv v x * F₂ (min a (x + L)))
          volume (a - L) a :=
        hi2.mono_set (by
          rw [Set.uIcc_of_le haa, Set.uIcc_of_le haL2]
          exact Set.Icc_subset_Icc_left haL1)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_l hi_r]
      have hr_zero : (∫ x in (a - L)..a, deriv v x * F₂ (min a (x + L))) = 0 := by
        rw [← intervalIntegral.integral_zero (a := a - L) (b := a)]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le haL2] at hx
        rw [min_eq_left (by linarith [hx.1])]; simp [F₂]
      let W₂ : ℝ → ℂ := fun x ↦ star (F₂ (x + L))
      have hW₂_deriv : ∀ x : ℝ, HasDerivAt W₂ (-V (x + L)) x := fun x ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ t + L) 1 x := (hasDerivAt_id' x).add_const L
        have h2' : HasDerivAt (F₂ ∘ fun t : ℝ ↦ t + L) ((1 : ℝ) • -star (V (x + L))) x :=
          HasDerivAt.scomp x (hF₂_deriv (x + L)) h1
        have h2 : HasDerivAt (fun t : ℝ ↦ F₂ (t + L)) (-star (V (x + L))) x :=
          h2'.congr_deriv (one_smul ℝ _)
        simpa [W₂, Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x h2
      have hW₂_h1 := isInH1Interval_of_globally_hasDerivAt (a := -a) (b := a - L) hW₂_deriv
        (hV_cont.comp (continuous_id.add continuous_const)).neg
      have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star haL1
        (isInH1Interval_mono le_rfl haL1 haL2 hv.isInH1Interval) hW₂_h1
      rw [hv.left_eq_zero, show W₂ (a - L) = 0 by simp [W₂, F₂], star_zero, zero_mul,
        mul_zero, sub_self] at hibp
      have hl_neg : (∫ x in (-a)..(a - L), deriv v x * star (W₂ x)) =
          -∫ x in (-a)..(a - L), v x * star (deriv W₂ x) := add_eq_zero_iff_eq_neg.mp hibp
      have hl_eq1 : (∫ x in (-a)..(a - L), deriv v x * F₂ (min a (x + L))) =
          ∫ x in (-a)..(a - L), deriv v x * star (W₂ x) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le haL1] at hx
          rw [min_eq_right (by linarith [hx.2])]; simp [W₂]
      have hl_eq2 : (∫ x in (-a)..(a - L), v x * star (deriv W₂ x)) =
          -∫ x in (-a)..(a - L), star (V (x + L)) * V x := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le haL1] at hx
        rw [(hW₂_deriv x).deriv, star_neg, mul_neg]
        simp only [V, zeroExtend, Set.indicator_of_mem
          (show x ∈ Set.Icc (-a) a from ⟨hx.1, by linarith [hx.2]⟩), neg_inj]
        exact mul_comm _ _
      rw [hr_zero, add_zero, hl_eq1, hl_neg, hl_eq2, neg_neg]
    · rw [← intervalIntegral.integral_zero (a := -a) (b := a)]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le haa] at hx
      rw [min_eq_left (by linarith [hx.1, not_lt.mp h])]; simp [F₂]
  have hsupp_out : ∀ x ∉ Set.Icc (-(a + |L|)) (a + |L|),
      V (x + L) = 0 ∨ V x = 0 := by
    intro x hx
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · have hnot : x ∉ Set.Icc (-a) a := fun h ↦ by linarith [h.1, le_abs_self L]
      exact Or.inr (Set.indicator_of_notMem hnot v)
    · have hnot : x ∉ Set.Icc (-a) a := fun h ↦ by linarith [h.2, abs_nonneg L]
      exact Or.inr (Set.indicator_of_notMem hnot v)
  have hint_z1 : Integrable (fun x : ℝ ↦ V (x + L) * star (V x)) volume :=
    @integrable_of_continuous_support_Icc (a + |L|) _
      ((hV_cont.comp (continuous_id.add continuous_const)).mul hV_cont.star)
      fun x hx ↦ by
        rcases hsupp_out x hx with h1 | h2
        · simp [h1]
        · simp [h2]
  have hint_z2 : Integrable (fun x : ℝ ↦ star (V (x + L)) * V x) volume :=
    @integrable_of_continuous_support_Icc (a + |L|) _
      ((hV_cont.comp (continuous_id.add continuous_const)).star.mul hV_cont)
      fun x hx ↦ by
        rcases hsupp_out x hx with h1 | h2
        · simp [h1]
        · simp [h2]
  rw [houter_congr, hpart1, hpart2, MeasureTheory.integral_add hint_z1 hint_z2, sub_eq_add_neg,
    neg_add]

/-- Physical-space shift identity: for `0 < a`, `L > 0`, and
`v ∈ H₀¹(-a, a; ℂ)`,
`∫_{-a}^a ∫_{-a}^a max(0, |x - y| - L) v'(x) star(v'(y)) dy dx =
  - ∫_ℝ (zeroExtend a v (x + L) * star(zeroExtend a v x) +
      star(zeroExtend a v (x + L)) * zeroExtend a v x) dx`. -/
theorem integral_max_zero_sub_abs_deriv_eq {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    {v : ℝ → ℂ} (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    ∫ x in (-a)..a, ∫ y in (-a)..a,
        ((max 0 (|x - y| - L) : ℝ) : ℂ) * deriv v x * star (deriv v y) =
      -∫ x : ℝ, (zeroExtend a v (x + L) * star (zeroExtend a v x) +
        star (zeroExtend a v (x + L)) * zeroExtend a v x) :=
  integral_max_zero_sub_abs_deriv_eq_nonneg ha hL.le hv

/-- **Complementary tent shift identity**: for `0 < a`, `L > 0`, and `v ∈ H₀¹(-a, a; ℂ)`,
`∫_{-a}^a ∫_{-a}^a max(0, L - |x - y|) v'(x) star(v'(y)) dy dx =
  2 * ∫_{-a}^a ‖v(x)‖² dx - ∫_ℝ (zeroExtend a v (x + L) * star(zeroExtend a v x) +
    star(zeroExtend a v (x + L)) * zeroExtend a v x) dx`. -/
theorem integral_max_zero_sub_deriv_eq {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    {v : ℝ → ℂ} (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    ∫ x in (-a)..a, ∫ y in (-a)..a,
        ((max 0 (L - |x - y|) : ℝ) : ℂ) * deriv v x * star (deriv v y) =
      2 * (∫ x in (-a)..a, (‖v x‖ ^ 2 : ℂ)) -
        ∫ x : ℝ, (zeroExtend a v (x + L) * star (zeroExtend a v x) +
          star (zeroExtend a v (x + L)) * zeroExtend a v x) := by
  have haa : -a ≤ a := by linarith
  have hinner_split : ∀ x ∈ Set.uIcc (-a) a,
      (∫ y in (-a)..a, ((max 0 (L - |x - y|) : ℝ) : ℂ) * deriv v x * star (deriv v y)) =
      (∫ y in (-a)..a, ((max 0 (|x - y| - L) : ℝ) : ℂ) * deriv v x * star (deriv v y)) -
        (∫ y in (-a)..a, ((|x - y| : ℝ) : ℂ) * deriv v x * star (deriv v y)) +
        ∫ y in (-a)..a, (L : ℂ) * deriv v x * star (deriv v y) := by
    intro x _
    have h1 : IntervalIntegrable (fun y : ℝ ↦
          ((max 0 (|x - y| - L) : ℝ) : ℂ) * deriv v x * star (deriv v y)) volume (-a) a := by
      simpa only [mul_assoc] using intervalIntegrable_mul_star_continuous haa
        (by fun_prop : Continuous fun y : ℝ ↦ ((max 0 (|x - y| - L) : ℝ) : ℂ) * deriv v x)
        hv.isInH1Interval
    have h2 : IntervalIntegrable (fun y : ℝ ↦
          ((|x - y| : ℝ) : ℂ) * deriv v x * star (deriv v y)) volume (-a) a := by
      simpa only [mul_assoc] using intervalIntegrable_mul_star_continuous haa
        (by fun_prop : Continuous fun y : ℝ ↦ ((|x - y| : ℝ) : ℂ) * deriv v x)
        hv.isInH1Interval
    have h3 : IntervalIntegrable
        (fun y : ℝ ↦ (L : ℂ) * deriv v x * star (deriv v y)) volume (-a) a := by
      simpa only [mul_assoc] using intervalIntegrable_mul_star_continuous haa
        (by fun_prop : Continuous fun _ : ℝ ↦ (L : ℂ) * deriv v x) hv.isInH1Interval
    rw [← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_add (h1.sub h2) h3]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hmax : max 0 (L - |x - y|) = max 0 (|x - y| - L) - |x - y| + L := by
      rcases le_total |x - y| L with hle | hge
      · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle)]; ring
      · rw [max_eq_left (sub_nonpos.mpr hge), max_eq_right (sub_nonneg.mpr hge)]; ring
    rw [hmax]; push_cast; ring
  have hconst_zero :
      (∫ x in (-a)..a, ∫ y in (-a)..a, (L : ℂ) * deriv v x * star (deriv v y)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := -a) (b := a)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hpull : (∫ y in (-a)..a, (L : ℂ) * deriv v x * star (deriv v y)) =
        ((L : ℂ) * deriv v x) * ∫ y in (-a)..a, star (deriv v y) :=
      intervalIntegral.integral_const_mul ((L : ℂ) * deriv v x) (fun y ↦ star (deriv v y))
    have hstar_int : (∫ y in (-a)..a, star (deriv v y)) = 0 := by
      let u : ℝ → ℂ := fun _ ↦ 1
      have hu : TauCeti.IsInH1Interval (-a) a u := TauCeti.isInH1Interval_of_contDiff contDiff_const
      have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star haa hu hv.isInH1Interval
      have hdu : (∫ y in (-a)..a, deriv u y * star (v y)) = 0 := by simp [u]
      have hudv : (∫ y in (-a)..a, u y * star (deriv v y)) = ∫ y in (-a)..a, star (deriv v y) := by
        simp [u]
      rw [hdu, hudv, zero_add, hv.right_eq_zero, hv.left_eq_zero, star_zero, mul_zero, sub_self]
        at hibp
      exact hibp
    rw [hpull, hstar_int, mul_zero]
  have habs_eq : (∫ x in (-a)..a, ∫ y in (-a)..a,
        ((|x - y| : ℝ) : ℂ) * deriv v x * star (deriv v y)) =
      -2 * ∫ x in (-a)..a, (‖v x‖ ^ 2 : ℂ) := by
    have h0 := integral_max_zero_sub_abs_deriv_eq_nonneg ha le_rfl hv
    have hlhs : (∫ x in (-a)..a, ∫ y in (-a)..a,
          ((max 0 (|x - y| - 0) : ℝ) : ℂ) * deriv v x * star (deriv v y)) =
        ∫ x in (-a)..a, ∫ y in (-a)..a, ((|x - y| : ℝ) : ℂ) * deriv v x * star (deriv v y) :=
      intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ by
        rw [sub_zero, max_eq_right (abs_nonneg _)]
    have hrhs : (∫ x : ℝ, (zeroExtend a v (x + 0) * star (zeroExtend a v x) +
          star (zeroExtend a v (x + 0)) * zeroExtend a v x)) =
        2 * ∫ x in (-a)..a, (‖v x‖ ^ 2 : ℂ) := by
      have heq : (fun x : ℝ ↦ zeroExtend a v (x + 0) * star (zeroExtend a v x) +
            star (zeroExtend a v (x + 0)) * zeroExtend a v x) =
          (Set.Icc (-a) a).indicator (fun x : ℝ ↦ 2 * (‖v x‖ ^ 2 : ℂ)) := by
        ext x; by_cases hx : x ∈ Set.Icc (-a) a
        · simp only [zeroExtend, Set.indicator_of_mem hx, add_zero]
          change v x * (starRingEnd ℂ) (v x) + (starRingEnd ℂ) (v x) * v x = _
          rw [mul_comm ((starRingEnd ℂ) (v x)) (v x), Complex.mul_conj, Complex.normSq_eq_norm_sq,
            ← Complex.ofReal_add, two_mul]
          push_cast; rfl
        · simp [zeroExtend, hx]
      rw [heq, MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le haa,
        intervalIntegral.integral_const_mul]
    rw [hlhs, hrhs] at h0; linear_combination h0
  have ho1 := intervalIntegrable_weil_outer_of_continuous ha
    (by fun_prop : Continuous fun t : ℝ ↦ max 0 (|t| - L)) hv
  have ho2 := intervalIntegrable_weil_outer_of_continuous ha
    (by fun_prop : Continuous fun t : ℝ ↦ |t|) hv
  have ho3 := intervalIntegrable_weil_outer_of_continuous ha (continuous_const (y := L)) hv
  rw [intervalIntegral.integral_congr hinner_split,
    intervalIntegral.integral_add (ho1.sub ho2) ho3, intervalIntegral.integral_sub ho1 ho2,
    hconst_zero, add_zero, integral_max_zero_sub_abs_deriv_eq ha hL hv, habs_eq]
  ring

end FourierPrimeSymbol

end Papers.arxiv_2607_24830
