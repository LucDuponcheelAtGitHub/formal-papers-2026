module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Paicu, Dorian Popa, Mircea Dan
   Rus, "An integral formula for the inhomogeneous Jordan--von Neumann equation",
   arXiv:2606.24565, https://arxiv.org/abs/2606.24565. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24565.Cocycle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Integral Representation Formula and Main Theorem (`arXiv:2606.24565`, Section 3)

Proof that for $g \in C^2(\mathbb{R}^2)$ satisfying the cocycle identity, the closed-form
integral formula
$$f(x) = -\tfrac{1}{2} g(0, 0) - \tfrac{1}{2} (\partial_2 g)(0, 0) x
  + \tfrac{1}{2} \int_0^x (x - t) (\partial_2^2 g)(t, 0) \, \mathrm{d}t$$
defines a $C^2(\mathbb{R})$ solution to $\mathsf{Q}[f] = g$, unique modulo $\ker \mathsf{Q}$.

## Main declarations

* `Papers.«arxiv-2606.24565».eq_add_mul_of_secondPartialTwo_eq_zero`: vanishing of $\partial_2^2 E$
  implies $E(x, y) = E(x, 0) + y (\partial_2 E)(x, 0)$.
* `Papers.«arxiv-2606.24565».contDiff_secondPartialTwo_axis`: $g \in C^{n+2}(\mathbb{R}^2)$
  implies $t \mapsto (\partial_2^2 g)(t, 0)$ lies in $C^n(\mathbb{R})$.
* `Papers.«arxiv-2606.24565».jvnIntegralSolution_zero`,
  `Papers.«arxiv-2606.24565».deriv_jvnIntegralSolution_zero`,
  `Papers.«arxiv-2606.24565».secondDeriv_jvnIntegralSolution`: initial values and second
  derivative $f(0) = -\tfrac{1}{2} g(0, 0)$, $f'(0) = -\tfrac{1}{2} (\partial_2 g)(0, 0)$, and
  $f''(x) = \tfrac{1}{2} (\partial_2^2 g)(x, 0)$ (`Equation (3.2)`).
* `Papers.«arxiv-2606.24565».contDiff_jvnIntegralSolution`: $C^{n+2}$ regularity of the integral
  solution when $g \in C^{n+2}(\mathbb{R}^2)$.
* `Papers.«arxiv-2606.24565».jvnOperator_jvnIntegralSolution`: sufficiency (`Theorem 1.1(ii)`),
  showing $\mathsf{Q}[f] = g$.
* `Papers.«arxiv-2606.24565».main_theorem`: full equivalence (`Theorem 1.1`) between the cocycle
  identity and solvability of $\mathsf{Q}[f] = g$ in $C^2(\mathbb{R})$, plus uniqueness modulo
  $\ker \mathsf{Q}$.

## Source correspondence

* `thm:main` `(ii)` (`integral-formula-quadratic-arxiv.tex:164`):
  `jvnOperator_jvnIntegralSolution`, `main_theorem`.
* `eq:fderivs` (`integral-formula-quadratic-arxiv.tex:301`): `jvnIntegralSolution_zero`,
  `deriv_jvnIntegralSolution_zero`, `secondDeriv_jvnIntegralSolution`.
-/

public section

namespace Papers.arxiv_2606_24565

open MeasureTheory intervalIntegral

/-! ### Second-order vanishing implies affine linearity -/

/-- A differentiable function $F : \mathbb{R} \to \mathbb{R}$ whose derivative vanishes everywhere
is constant. -/
theorem eq_const_of_hasDerivAt_zero {F : ℝ → ℝ}
    (hF : ∀ x : ℝ, HasDerivAt F 0 x) (x : ℝ) : F x = F 0 := by
  have hint : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 x :=
    intervalIntegrable_const
  have h := integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) hint
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at h
  linarith

/-- A function $F : \mathbb{R} \to \mathbb{R}$ whose first and second derivatives vanish
everywhere is affine: $F(x) = F(0) + x F'(0)$. -/
theorem eq_add_mul_of_secondDeriv_eq_zero {F : ℝ → ℝ}
    (hF1 : Differentiable ℝ F) (hF2 : ∀ x : ℝ, HasDerivAt (deriv F) 0 x) (x : ℝ) :
    F x = F 0 + x * deriv F 0 := by
  have hderiv_const : ∀ t : ℝ, deriv F t = deriv F 0 :=
    eq_const_of_hasDerivAt_zero hF2
  let G : ℝ → ℝ := fun t ↦ F t - (F 0 + t * deriv F 0)
  have hG : ∀ t : ℝ, HasDerivAt G 0 t := by
    intro t
    have h1 : HasDerivAt F (deriv F 0) t := by
      rw [← hderiv_const t]
      exact (hF1 t).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ F 0 + s * deriv F 0) (deriv F 0) t := by
      simpa using ((hasDerivAt_id t).mul_const (deriv F 0)).const_add (F 0)
    exact (h1.sub h2).congr_deriv (by ring)
  have hG0 := eq_const_of_hasDerivAt_zero hG x
  simp only [G, zero_mul, add_zero, sub_self, sub_eq_zero] at hG0
  exact hG0

/-- If $E \in C^2(\mathbb{R}^2)$ satisfies $(\partial_2^2 E)(x, y) = 0$ for all $y \in \mathbb{R}$,
then $E(x, y) = E(x, 0) + y (\partial_2 E)(x, 0)$. -/
theorem eq_add_mul_of_secondPartialTwo_eq_zero {E : ℝ × ℝ → ℝ} (hE2 : ContDiff ℝ 2 E)
    {x : ℝ} (hzero : ∀ y : ℝ, secondPartialTwo E x y = 0) (y : ℝ) :
    E (x, y) = E (x, 0) + y * partialTwo E x 0 := by
  have hE1 : ContDiff ℝ 1 E := hE2.of_le one_le_two
  refine eq_add_mul_of_secondDeriv_eq_zero (differentiable_slice_right hE1 x) ?_ y
  intro t
  have hd := hasDerivAt_partialTwo_right hE2 x t
  rw [hzero t] at hd
  exact hd

/-! ### Regularity of the axial second partial derivative -/

/-- For $g \in C^1(\mathbb{R}^2)$, $(\partial_2 g)(x, y)$ equals the Fréchet derivative of $g$
at $(x, y)$ evaluated on $(0, 1)$. -/
private lemma partialTwo_eq_fderiv {g : ℝ × ℝ → ℝ} (hg1 : ContDiff ℝ 1 g) (x y : ℝ) :
    partialTwo g x y = fderiv ℝ g (x, y) (0, 1) := by
  have hg_diff : HasFDerivAt g (fderiv ℝ g (x, y)) (x, y) :=
    (hg1.differentiable one_ne_zero (x, y)).hasFDerivAt
  have hcurve : HasFDerivAt (fun t : ℝ ↦ (x, t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) y := by
    refine ((hasFDerivAt_const (c := x) (x := y)).prodMk (hasFDerivAt_id y)).congr_fderiv ?_
    ext <;> simp
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (x, t)) (fderiv ℝ g (x, y) (0, 1)) y := by
    simpa [Function.comp_def] using (hg_diff.comp y hcurve).hasDerivAt
  exact hcomp.deriv

/-- For $g \in C^2(\mathbb{R}^2)$, $(\partial_2^2 g)(x, y)$ equals the second Fréchet derivative
of $g$ at $(x, y)$ evaluated twice on $(0, 1)$. -/
private lemma secondPartialTwo_eq_fderiv {g : ℝ × ℝ → ℝ} (hg2 : ContDiff ℝ 2 g) (x y : ℝ) :
    secondPartialTwo g x y = fderiv ℝ (fderiv ℝ g) (x, y) (0, 1) (0, 1) := by
  have hg1 : ContDiff ℝ 1 g := hg2.of_le one_le_two
  have hf1 : ContDiff ℝ 1 (fderiv ℝ g) := hg2.fderiv_right (by norm_num)
  have hdiff : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ g p (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).comp
        (fderiv ℝ (fderiv ℝ g) (x, y))) (x, y) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt).comp (x, y)
      ((hf1.differentiable one_ne_zero (x, y)).hasFDerivAt)
  have hcurve : HasFDerivAt (fun t : ℝ ↦ (x, t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) y := by
    refine ((hasFDerivAt_const (c := x) (x := y)).prodMk (hasFDerivAt_id y)).congr_fderiv ?_
    ext <;> simp
  have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (x, t) (0, 1))
      (fderiv ℝ (fderiv ℝ g) (x, y) (0, 1) (0, 1)) y := by
    simpa [Function.comp_def] using (hdiff.comp y hcurve).hasDerivAt
  have heq : (fun t : ℝ ↦ partialTwo g x t) = (fun t : ℝ ↦ fderiv ℝ g (x, t) (0, 1)) :=
    funext fun t ↦ partialTwo_eq_fderiv hg1 x t
  rw [← deriv_partialTwo_eq_secondPartialTwo, heq]
  exact hcomp.deriv

/-- If $g \in C^{n + 2}(\mathbb{R}^2)$ with $n \in \mathbb{N}_\infty$, then the axial profile
$t \mapsto (\partial_2^2 g)(t, 0)$ belongs to $C^n(\mathbb{R})$. -/
theorem contDiff_secondPartialTwo_axis {n : ℕ∞} {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (n + 2) g) :
    ContDiff ℝ n (fun t : ℝ ↦ secondPartialTwo g t 0) := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le le_add_self
  have hg' : ContDiff ℝ ((n + 1 + 1 : ℕ∞) : WithTop ℕ∞) g := by
    have heq : ((n + 1 + 1 : ℕ∞) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 2 := by
      have h1 : n + 1 + 1 = n + 2 := add_assoc n 1 1
      rw [h1]
      norm_cast
    rwa [heq]
  have hf1 : ContDiff ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) (fderiv ℝ g) :=
    hg'.fderiv_right (by norm_cast)
  have hf2 : ContDiff ℝ n (fderiv ℝ (fderiv ℝ g)) :=
    hf1.fderiv_right (by norm_cast)
  have hmap1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ g) p (0, 1)) := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) ((0, 1) : ℝ × ℝ)).contDiff (n := n)).comp
        hf2
  have hmap : ContDiff ℝ n (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ g) p (0, 1) (0, 1)) := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff (n := n)).comp hmap1
  have haxis : ContDiff ℝ n (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ g) (t, 0) (0, 1) (0, 1)) :=
    hmap.comp (contDiff_id.prodMk contDiff_const)
  have heq : (fun t : ℝ ↦ secondPartialTwo g t 0) =
      (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ g) (t, 0) (0, 1) (0, 1)) :=
    funext fun t ↦ secondPartialTwo_eq_fderiv hg2 t 0
  rwa [heq]

/-! ### Derivatives and regularity of the integral kernel -/

/-- Decomposition $\int_0^x (x - t) h(t) \, \mathrm{d}t = x \int_0^x h(t) \, \mathrm{d}t
- \int_0^x t h(t) \, \mathrm{d}t$ for continuous $h$. -/
private lemma integral_sub_mul_eq {h : ℝ → ℝ} (hh : Continuous h) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, (x - t) * h t) =
      x * (∫ t in (0 : ℝ)..x, h t) - ∫ t in (0 : ℝ)..x, t * h t := by
  have h1 : IntervalIntegrable (fun t ↦ x * h t) volume 0 x :=
    (continuous_const.mul hh).intervalIntegrable 0 x
  have h2 : IntervalIntegrable (fun t ↦ t * h t) volume 0 x :=
    (continuous_id.mul hh).intervalIntegrable 0 x
  have hsub : (fun t ↦ (x - t) * h t) = (fun t ↦ x * h t - t * h t) := by
    ext t
    ring
  rw [hsub, integral_sub h1 h2, intervalIntegral.integral_const_mul]

/-- The integral kernel $J(x) = \int_0^x (x - t) h(t) \, \mathrm{d}t$ has derivative
$\int_0^x h(t) \, \mathrm{d}t$ at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_integral_kernel {h : ℝ → ℝ} (hh : Continuous h) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, (u - t) * h t)
      (∫ t in (0 : ℝ)..x, h t) x := by
  have hI1 : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, h t) (h u) u := fun u ↦
    integral_hasDerivAt_right (hh.intervalIntegrable 0 u)
      (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt
  have hI2 : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, t * h t) (u * h u) u := fun u ↦
    integral_hasDerivAt_right ((continuous_id.mul hh).intervalIntegrable 0 u)
      ((continuous_id.mul hh).stronglyMeasurableAtFilter _ _) (continuous_id.mul hh).continuousAt
  have hprod : HasDerivAt
      (fun u : ℝ ↦ u * (∫ t in (0 : ℝ)..u, h t) - ∫ t in (0 : ℝ)..u, t * h t)
      (1 * (∫ t in (0 : ℝ)..x, h t) + x * h x - x * h x) x :=
    ((hasDerivAt_id x).mul (hI1 x)).sub (hI2 x)
  have heq : (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, (u - t) * h t) =
      (fun u : ℝ ↦ u * (∫ t in (0 : ℝ)..u, h t) - ∫ t in (0 : ℝ)..u, t * h t) :=
    funext fun u ↦ integral_sub_mul_eq hh u
  rw [heq]
  exact hprod.congr_deriv (by ring)

/-- The integral kernel $J(x) = \int_0^x (x - t) h(t) \, \mathrm{d}t$ has second derivative
$h(x)$ at every $x \in \mathbb{R}$. -/
private lemma iteratedDeriv_two_integral_kernel {h : ℝ → ℝ} (hh : Continuous h) (x : ℝ) :
    iteratedDeriv 2 (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, (u - t) * h t) x = h x := by
  have hderiv : deriv (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, (u - t) * h t) =
      fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, h t :=
    funext fun u ↦ (hasDerivAt_integral_kernel hh u).deriv
  have hI1 : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, h t) (h x) x :=
    integral_hasDerivAt_right (hh.intervalIntegrable 0 x)
      (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
  exact hI1.deriv

private lemma iteratedDeriv_add_two (f : ℝ → ℝ) (m : ℕ) :
    iteratedDeriv (m + 2) f = iteratedDeriv m (iteratedDeriv 2 f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, iteratedDeriv_succ, ih]
    symm
    exact iteratedDeriv_succ

/-- If $h \in C^n(\mathbb{R})$ with $n \in \mathbb{N}_\infty$, then
$J(x) = \int_0^x (x - t) h(t) \, \mathrm{d}t$ belongs to $C^{n + 2}(\mathbb{R})$. -/
private lemma contDiff_integral_kernel {n : ℕ∞} {h : ℝ → ℝ} (hh : ContDiff ℝ n h) :
    ContDiff ℝ (n + 2) (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, (u - t) * h t) := by
  have hh_cont : Continuous h := hh.continuous
  let J : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, (u - t) * h t
  have hJ_diff : Differentiable ℝ J :=
    fun u ↦ (hasDerivAt_integral_kernel hh_cont u).differentiableAt
  have hdJ : deriv J = fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, h t :=
    funext fun u ↦ (hasDerivAt_integral_kernel hh_cont u).deriv
  have hdJ_diff : Differentiable ℝ (deriv J) := by
    rw [hdJ]
    intro u
    exact (integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 u)
      (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt).differentiableAt
  have hJ2 : iteratedDeriv 2 J = h := funext fun u ↦ iteratedDeriv_two_integral_kernel hh_cont u
  have hcast : ((n : ℕ∞) : WithTop ℕ∞) + 2 = ((n + 2 : ℕ∞) : WithTop ℕ∞) := by norm_cast
  rw [hcast, contDiff_iff_iteratedDeriv]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · cases m with
    | zero =>
      rw [iteratedDeriv_zero]
      exact hJ_diff.continuous
    | succ m =>
      cases m with
      | zero =>
        rw [iteratedDeriv_one]
        exact hdJ_diff.continuous
      | succ m =>
        rw [show m + 1 + 1 = m + 2 from rfl, iteratedDeriv_add_two, hJ2]
        have hle : (m : ℕ∞) + 2 ≤ n + 2 := by exact_mod_cast hm
        have hm' : (m : ℕ∞) ≤ n := (ENat.add_le_add_iff_right (by decide)).1 hle
        exact hh.continuous_iteratedDeriv m (by exact_mod_cast hm')
  · cases m with
    | zero =>
      rw [iteratedDeriv_zero]
      exact hJ_diff
    | succ m =>
      cases m with
      | zero =>
        rw [iteratedDeriv_one]
        exact hdJ_diff
      | succ m =>
        rw [show m + 1 + 1 = m + 2 from rfl, iteratedDeriv_add_two, hJ2]
        have hlt : (m : ℕ∞) + 2 < n + 2 := by exact_mod_cast hm
        have hm' : (m : ℕ∞) < n := (ENat.add_lt_add_iff_right (by decide)).1 hlt
        exact hh.differentiable_iteratedDeriv m (by exact_mod_cast hm')

/-! ### Properties of `jvnIntegralSolution` (`Equations (3.1)`–`(3.3)`) -/

/-- Value at the origin: $f(0) = -\tfrac{1}{2} g(0, 0)$. -/
@[simp]
theorem jvnIntegralSolution_zero (g : ℝ × ℝ → ℝ) :
    jvnIntegralSolution g 0 = -(1 / 2) * g (0, 0) := by
  simp [jvnIntegralSolution_def]

/-- First derivative of the integral solution formula when $g \in C^2(\mathbb{R}^2)$:
$f'(x) = -\tfrac{1}{2} (\partial_2 g)(0, 0) +
  \tfrac{1}{2} \int_0^x (\partial_2^2 g)(t, 0) \, \mathrm{d}t$. -/
theorem hasDerivAt_jvnIntegralSolution {g : ℝ × ℝ → ℝ} (hg2 : ContDiff ℝ 2 g) (x : ℝ) :
    HasDerivAt (jvnIntegralSolution g)
      (-(1 / 2) * partialTwo g 0 0 +
        (1 / 2) * ∫ t in (0 : ℝ)..x, secondPartialTwo g t 0) x := by
  have hh_cont : Continuous (fun t : ℝ ↦ secondPartialTwo g t 0) :=
    (contDiff_secondPartialTwo_axis (n := 0) (by simpa using hg2)).continuous
  have hlin : HasDerivAt (fun u : ℝ ↦ -(1 / 2) * g (0, 0) - (1 / 2) * partialTwo g 0 0 * u)
      (-(1 / 2) * partialTwo g 0 0) x := by
    have h := ((hasDerivAt_id x).const_mul ((1 / 2) * partialTwo g 0 0)).const_sub
      (-(1 / 2) * g (0, 0))
    exact h.congr_deriv (by ring)
  have hint := (hasDerivAt_integral_kernel hh_cont x).const_mul (1 / 2 : ℝ)
  exact hlin.add hint

/-- First derivative at the origin: $f'(0) = -\tfrac{1}{2} (\partial_2 g)(0, 0)$. -/
theorem deriv_jvnIntegralSolution_zero {g : ℝ × ℝ → ℝ} (hg2 : ContDiff ℝ 2 g) :
    deriv (jvnIntegralSolution g) 0 = -(1 / 2) * partialTwo g 0 0 := by
  rw [(hasDerivAt_jvnIntegralSolution hg2 0).deriv]
  simp

/-- Second derivative of the integral solution formula:
$f''(x) = \tfrac{1}{2} (\partial_2^2 g)(x, 0)$. -/
theorem secondDeriv_jvnIntegralSolution {g : ℝ × ℝ → ℝ} (hg2 : ContDiff ℝ 2 g) (x : ℝ) :
    iteratedDeriv 2 (jvnIntegralSolution g) x = (1 / 2) * secondPartialTwo g x 0 := by
  have hh_cont : Continuous (fun t : ℝ ↦ secondPartialTwo g t 0) :=
    (contDiff_secondPartialTwo_axis (n := 0) (by simpa using hg2)).continuous
  have hd : deriv (jvnIntegralSolution g) =
      fun u : ℝ ↦ -(1 / 2) * partialTwo g 0 0 +
        (1 / 2) * ∫ t in (0 : ℝ)..u, secondPartialTwo g t 0 :=
    funext fun u ↦ (hasDerivAt_jvnIntegralSolution hg2 u).deriv
  have hI1 : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, secondPartialTwo g t 0)
      (secondPartialTwo g x 0) x :=
    integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 x)
      (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
  exact ((hI1.const_mul (1 / 2 : ℝ)).const_add (-(1 / 2) * partialTwo g 0 0)).deriv

/-- Regularity preservation: if $g \in C^{n + 2}(\mathbb{R}^2)$ with $n \in \mathbb{N}_\infty$,
then the integral solution $f$ belongs to $C^{n + 2}(\mathbb{R})$. -/
theorem contDiff_jvnIntegralSolution {n : ℕ∞} {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (n + 2) g) :
    ContDiff ℝ (n + 2) (jvnIntegralSolution g) := by
  have hh : ContDiff ℝ n (fun t : ℝ ↦ secondPartialTwo g t 0) :=
    contDiff_secondPartialTwo_axis hg
  have hlin : ContDiff ℝ (n + 2)
      (fun u : ℝ ↦ -(1 / 2) * g (0, 0) - (1 / 2) * partialTwo g 0 0 * u) :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  have hint : ContDiff ℝ (n + 2)
      (fun u : ℝ ↦ (1 / 2) * ∫ t in (0 : ℝ)..u, (u - t) * secondPartialTwo g t 0) :=
    contDiff_const.mul (contDiff_integral_kernel hh)
  exact hlin.add hint

/-! ### Main Theorem (`Theorem 1.1`) -/

/-- Second partial derivative of $\mathsf{Q}[f]$ with respect to the second coordinate:
$(\partial_2^2 \mathsf{Q}[f])(x, y) = f''(x + y) + f''(x - y) - 2 f''(y)$
for $f \in C^2(\mathbb{R})$. -/
theorem secondPartialTwo_jvnOperator {f : ℝ → ℝ} (hf2 : ContDiff ℝ 2 f) (x y : ℝ) :
    secondPartialTwo (jvnOperator f) x y =
      iteratedDeriv 2 f (x + y) + iteratedDeriv 2 f (x - y) - 2 * iteratedDeriv 2 f y := by
  have hf1 : ContDiff ℝ 1 f := hf2.of_le one_le_two
  have hf_diff : Differentiable ℝ f := hf1.differentiable one_ne_zero
  have hdf1 : ContDiff ℝ 1 (deriv f) := by
    rw [show (1 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) from rfl,
      contDiff_iff_iteratedDeriv]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · rw [← iteratedDeriv_succ']
      have hm1 : m ≤ 1 := by exact_mod_cast hm
      have hm2 : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast (Nat.add_le_add_right hm1 1)
      exact hf2.continuous_iteratedDeriv (m + 1) hm2
    · rw [← iteratedDeriv_succ']
      have hm1 : m < 1 := by exact_mod_cast hm
      have hm2 : ((m + 1 : ℕ) : WithTop ℕ∞) < 2 := by exact_mod_cast (Nat.add_lt_add_right hm1 1)
      exact hf2.differentiable_iteratedDeriv (m + 1) hm2
  have hdf_diff : Differentiable ℝ (deriv f) := hdf1.differentiable one_ne_zero
  have hp1 : ∀ t : ℝ, partialTwo (jvnOperator f) x t =
      deriv f (x + t) - deriv f (x - t) - 2 * deriv f t := by
    intro t
    have ha : HasDerivAt (fun s : ℝ ↦ f (x + s)) (deriv f (x + t)) t := by
      simpa [Function.comp_def] using (hf_diff (x + t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_add x)
    have hb : HasDerivAt (fun s : ℝ ↦ f (x - s)) (-deriv f (x - t)) t := by
      simpa [Function.comp_def] using (hf_diff (x - t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_sub x)
    have hc : HasDerivAt (fun s : ℝ ↦ 2 * f s) (2 * deriv f t) t :=
      (hf_diff t).hasDerivAt.const_mul 2
    have hsum : HasDerivAt (fun s : ℝ ↦ jvnOperator f (x, s))
        (deriv f (x + t) - deriv f (x - t) - 2 * deriv f t) t :=
      (((ha.add hb).sub_const (2 * f x)).sub hc).congr_deriv (by ring)
    exact hsum.deriv
  have ha2 : HasDerivAt (fun s : ℝ ↦ deriv f (x + s)) (iteratedDeriv 2 f (x + y)) y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa [Function.comp_def] using (hdf_diff (x + y)).hasDerivAt.comp y
      ((hasDerivAt_id y).const_add x)
  have hb2 : HasDerivAt (fun s : ℝ ↦ deriv f (x - s)) (-iteratedDeriv 2 f (x - y)) y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa [Function.comp_def] using (hdf_diff (x - y)).hasDerivAt.comp y
      ((hasDerivAt_id y).const_sub x)
  have hc2 : HasDerivAt (fun s : ℝ ↦ 2 * deriv f s) (2 * iteratedDeriv 2 f y) y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdf_diff y).hasDerivAt.const_mul 2
  have hsum2 : HasDerivAt (fun s : ℝ ↦ partialTwo (jvnOperator f) x s)
      (iteratedDeriv 2 f (x + y) + iteratedDeriv 2 f (x - y) - 2 * iteratedDeriv 2 f y) y := by
    have heq : (fun s : ℝ ↦ partialTwo (jvnOperator f) x s) =
        (fun s : ℝ ↦ deriv f (x + s) - deriv f (x - s) - 2 * deriv f s) :=
      funext hp1
    rw [heq]
    exact ((ha2.sub hb2).sub hc2).congr_deriv (by ring)
  rw [← deriv_partialTwo_eq_secondPartialTwo]
  exact hsum2.deriv

/-- Sufficiency (`Theorem 1.1(ii)`): if $g \in C^2(\mathbb{R}^2)$ satisfies the cocycle identity,
then $f = \text{jvnIntegralSolution } g$ belongs to $C^2(\mathbb{R})$ and satisfies
$\mathsf{Q}[f] = g$. -/
theorem jvnOperator_jvnIntegralSolution {g : ℝ × ℝ → ℝ} (hg : SatisfiesJvNCocycle g)
    (hg2 : ContDiff ℝ 2 g) :
    jvnOperator (jvnIntegralSolution g) = g := by
  have hg1 : ContDiff ℝ 1 g := hg2.of_le one_le_two
  let f : ℝ → ℝ := jvnIntegralSolution g
  have hf2 : ContDiff ℝ 2 f := contDiff_jvnIntegralSolution (n := 0) (by simpa using hg2)
  have hf1 : ContDiff ℝ 1 f := hf2.of_le one_le_two
  have hf_diff : Differentiable ℝ f := hf1.differentiable one_ne_zero
  let E : ℝ × ℝ → ℝ := fun p ↦ jvnOperator f p - g p
  have hQf2 : ContDiff ℝ 2 (jvnOperator f) := by
    have ha : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) :=
      hf2.comp (contDiff_fst.add contDiff_snd)
    have hb : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ f (p.1 - p.2)) :=
      hf2.comp (contDiff_fst.sub contDiff_snd)
    have hc : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ 2 * f p.1) :=
      contDiff_const.mul (hf2.comp contDiff_fst)
    have hd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ 2 * f p.2) :=
      contDiff_const.mul (hf2.comp contDiff_snd)
    exact ((ha.add hb).sub hc).sub hd
  have hE2 : ContDiff ℝ 2 E := hQf2.sub hg2
  ext ⟨x, y⟩
  have hE_second : ∀ t : ℝ, secondPartialTwo E x t = 0 := by
    intro t
    have hQf_sec : secondPartialTwo (jvnOperator f) x t = secondPartialTwo g x t := by
      rw [secondPartialTwo_jvnOperator hf2 x t, secondDeriv_jvnIntegralSolution hg2,
        secondDeriv_jvnIntegralSolution hg2, secondDeriv_jvnIntegralSolution hg2]
      linarith [hg.secondPartialTwo_eq hg2 x t]
    have hdiff_eq : (fun s : ℝ ↦ E (x, s)) =
        (fun s : ℝ ↦ jvnOperator f (x, s) - g (x, s)) := rfl
    have hp1 : (fun s : ℝ ↦ partialTwo E x s) =
        (fun s : ℝ ↦ partialTwo (jvnOperator f) x s - partialTwo g x s) := by
      ext s
      simp only [partialTwo_def, hdiff_eq]
      exact deriv_sub ((differentiable_slice_right (hQf2.of_le one_le_two) x s))
        ((differentiable_slice_right hg1 x s))
    have hp2 : secondPartialTwo E x t =
        secondPartialTwo (jvnOperator f) x t - secondPartialTwo g x t := by
      rw [← deriv_partialTwo_eq_secondPartialTwo, ← deriv_partialTwo_eq_secondPartialTwo,
        ← deriv_partialTwo_eq_secondPartialTwo, hp1]
      exact deriv_sub ((contDiff_partialTwo_right hQf2 x).differentiable one_ne_zero t)
        ((contDiff_partialTwo_right hg2 x).differentiable one_ne_zero t)
    linarith
  have hE_zero_y : E (x, 0) = 0 := by
    have hf0 : f 0 = -(1 / 2) * g (0, 0) := jvnIntegralSolution_zero g
    simp only [E, jvnOperator_apply, add_zero, sub_zero, hf0, hg.eval_zero_right x]
    ring
  have hE_p2_zero : partialTwo E x 0 = 0 := by
    have hQf_p2 : partialTwo (jvnOperator f) x 0 = partialTwo g 0 0 := by
      have ha : HasDerivAt (fun s : ℝ ↦ f (x + s)) (deriv f x) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ x + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add x
        simpa [Function.comp_def] using (hf_diff (x + 0)).hasDerivAt.comp 0 h1
      have hb : HasDerivAt (fun s : ℝ ↦ f (x - s)) (-deriv f x) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub x
        simpa [Function.comp_def] using (hf_diff (x - 0)).hasDerivAt.comp 0 h1
      have hc : HasDerivAt (fun s : ℝ ↦ 2 * f s) (2 * deriv f 0) 0 :=
        (hf_diff 0).hasDerivAt.const_mul 2
      have hsum : HasDerivAt (fun s : ℝ ↦ jvnOperator f (x, s))
          (deriv f x - deriv f x - 2 * deriv f 0) 0 :=
        (((ha.add hb).sub_const (2 * f x)).sub hc).congr_deriv (by ring)
      have hdf0 : deriv f 0 = -(1 / 2) * partialTwo g 0 0 := deriv_jvnIntegralSolution_zero hg2
      rw [partialTwo_def, hsum.deriv, hdf0]
      ring
    have hdiff_eq : (fun s : ℝ ↦ E (x, s)) =
        (fun s : ℝ ↦ jvnOperator f (x, s) - g (x, s)) := rfl
    have hp : partialTwo E x 0 = partialTwo (jvnOperator f) x 0 - partialTwo g x 0 := by
      simp only [partialTwo_def, hdiff_eq]
      exact deriv_sub ((differentiable_slice_right (hQf2.of_le one_le_two) x 0))
        ((differentiable_slice_right hg1 x 0))
    rw [hp, hQf_p2, hg.partialTwo_zero_right hg1 x, sub_self]
  have hE_xy := eq_add_mul_of_secondPartialTwo_eq_zero hE2 hE_second y
  rw [hE_zero_y, hE_p2_zero, mul_zero, add_zero] at hE_xy
  exact sub_eq_zero.1 hE_xy

/-- Uniqueness modulo $\ker \mathsf{Q}$: two functions $f_1, f_2 : \mathbb{R} \to \mathbb{R}$ have
the same image under $\mathsf{Q}$ if and only if $f_1 - f_2 \in \ker \mathsf{Q}$. -/
theorem jvnOperator_eq_iff_sub_mem_ker (f₁ f₂ : ℝ → ℝ) :
    jvnOperator f₁ = jvnOperator f₂ ↔ f₁ - f₂ ∈ LinearMap.ker jvnOperator := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- **Main Theorem (`Theorem 1.1`)**: for $g \in C^2(\mathbb{R}^2)$, there exists
$f \in C^2(\mathbb{R})$ with $\mathsf{Q}[f] = g$ if and only if $g$ satisfies the three-variable
cocycle identity, in which case $f = \text{jvnIntegralSolution } g$ is a $C^2(\mathbb{R})$
solution and any other solution $f' : \mathbb{R} \to \mathbb{R}$ differs from $f$ by an element
of $\ker \mathsf{Q}$. -/
theorem main_theorem {g : ℝ × ℝ → ℝ} (hg2 : ContDiff ℝ 2 g) :
    (SatisfiesJvNCocycle g ↔ ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ jvnOperator f = g) ∧
      (SatisfiesJvNCocycle g →
        ContDiff ℝ 2 (jvnIntegralSolution g) ∧ jvnOperator (jvnIntegralSolution g) = g ∧
          ∀ f' : ℝ → ℝ,
            jvnOperator f' = g ↔ f' - jvnIntegralSolution g ∈ LinearMap.ker jvnOperator) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro hg
      refine ⟨jvnIntegralSolution g, ?_, jvnOperator_jvnIntegralSolution hg hg2⟩
      exact contDiff_jvnIntegralSolution (n := 0) (by simpa using hg2)
    · rintro ⟨f, _, hf⟩
      exact satisfiesJvNCocycle_of_eq_jvnOperator hf
  · intro hg
    have hsol : jvnOperator (jvnIntegralSolution g) = g :=
      jvnOperator_jvnIntegralSolution hg hg2
    refine ⟨contDiff_jvnIntegralSolution (n := 0) (by simpa using hg2), hsol, fun f' ↦ ?_⟩
    calc
      jvnOperator f' = g ↔ jvnOperator f' = jvnOperator (jvnIntegralSolution g) := by
        rw [hsol]
      _ ↔ f' - jvnIntegralSolution g ∈ LinearMap.ker jvnOperator :=
        jvnOperator_eq_iff_sub_mem_ker f' (jvnIntegralSolution g)

end Papers.arxiv_2606_24565
