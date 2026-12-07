module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Božić, Anubhav Dwivedi, Mihailo R.
   Jovanović, "From oblique-wave forcing to streak reinforcement: A perturbation-based
   frequency-response framework", arXiv:2602.09137 (v3), https://arxiv.org/abs/2602.09137, DOI:
   https://doi.org/10.1103/sgrw-g148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ChannelStokes.FourierMode
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Spectral Analysis of Streamwise-Constant Squire and Orr--Sommerfeld Operators

This module formalizes Appendix H (`\label{app.OS-Sq-modes}`) of Božić, Dwivedi, and
Jovanović (`arXiv:2602.09137v3`), establishing the spectral properties of the streamwise-constant
Squire operator $\mathcal{S}_{k_z} = \partial_{yy} - k_z^2$ (homogeneous Dirichlet BCs on
$[-1, 1]$) and Orr--Sommerfeld operator $\mathcal{L}_{k_z} = \Delta^{-1}\Delta^2$ (clamped
Dirichlet and Neumann BCs on $[-1, 1]$):

1. **Squire eigenmodes** (`squireMode`, `squireEigenvalue`): Dirichlet boundary conditions at
   $y = \pm 1$, $C^\infty$ smoothness, second-derivative eigenvalue equation, $L^2(-1, 1)$
   orthonormality and completeness, and alternating parity (`Odd m` even, `Even m` odd).
2. **Orr--Sommerfeld wavenumbers and interleaving** (`osEvenRoot`, `osOddRoot`, `osRoot`,
   `osEigenvalue`): existence and uniqueness of the roots of $p \tan p = -k_z \tanh k_z$ on
   $(n\pi + \pi/2, (n+1)\pi)$ and $p \cot p = k_z \coth k_z$ on $((n+1)\pi, (n+1)\pi + \pi/2)$
   for $k_z > 0$, nonexistence in complementary intervals (including $(0, \pi)$ for odd modes),
   interleaved ordering $p_m(k_z) \in (m\pi/2, (m+1)\pi/2)$ for $m \ge 1$, and strict
   monotonicity.
3. **Orr--Sommerfeld eigenmodes** (`osEvenNormConst`, `osOddNormConst`, `osMode`):
   positivity of normalization constants, clamped boundary conditions ($H^3 \cap H_0^2$), strong
   fourth-order eigenvalue PDE $\Delta^2 \phi_m = \lambda_m \Delta \phi_m$, parity alternation,
   and $H_0^1$-energy orthonormality $\int_{-1}^1 (\phi_m' \phi_n' + k_z^2 \phi_m \phi_n)\,dy =
   \delta_{mn}$.

## Main declarations

* Squire modes: `squireMode`, `squireEigenvalue`, `squireMode_neg_one`, `squireMode_one`,
  `contDiff_squireMode`, `deriv2_squireMode`, `squireMode_eigen_eq`,
  `integral_squireMode_mul_squireMode`, `ae_eq_zero_of_forall_integral_mul_squireMode_eq_zero`,
  `squireMode_even_of_odd`, `squireMode_odd_of_even`.
* OS roots & eigenvalues: `osEvenRoot`, `existsUnique_osEvenRoot`, `osEvenRoot_mem_Ioo`,
  `osEvenRoot_tan`, `no_osEvenRoot_Ico`, `osOddRoot`, `existsUnique_osOddRoot`,
  `osOddRoot_mem_Ioo`, `osOddRoot_cot`, `no_osOddRoot_first`, `no_osOddRoot_Icc`, `osRoot`,
  `strictMonoOn_osRoot`, `osEigenvalue`, `strictAntiOn_osEigenvalue`.
* OS modes: `osEvenNormConst`, `osOddNormConst`, `osEvenCoeff`, `osOddCoeff`, `osMode`,
  `osMode_neg_one`, `osMode_one`, `deriv_osMode_neg_one`, `deriv_osMode_one`,
  `isInH3ZeroInterval_ofReal_osMode`, `osMode_eigen_eq`, `osMode_even_of_odd`,
  `osMode_odd_of_even`, `integral_osMode_energy_eq_ite`.

## Source correspondence

From `PRF2026_channel_wnl_arxiv_final.tex` (`arXiv:2602.09137v3`):
* `\label{app.OS-Sq-modes}`: Appendix H overview.
* `\label{eq.eigSquire}`: `squireMode`, `squireEigenvalue`, `squireMode_eigen_eq`,
  `integral_squireMode_mul_squireMode`, `ae_eq_zero_of_forall_integral_mul_squireMode_eq_zero`.
* `\label{eq.pn1}`, `\label{eq.pn2}`: `existsUnique_osEvenRoot`, `osEvenRoot`,
  `existsUnique_osOddRoot`, `osOddRoot`, `no_osEvenRoot_Ico`, `no_osOddRoot_first`,
  `no_osOddRoot_Icc`.
* `\label{eq.os-modes}`, `\label{eq.Am}`, `\label{eq.Bm}`, `\label{eq.os-lam}`:
  `osEvenNormConst`, `osOddNormConst`, `osEvenCoeff`, `osOddCoeff`, `osMode`, `osEigenvalue`,
  `strictMonoOn_osRoot`, `osMode_eigen_eq`, `isInH3ZeroInterval_ofReal_osMode`,
  `integral_osMode_energy_eq_ite`, `squireMode_even_of_odd`, `squireMode_odd_of_even`,
  `osMode_even_of_odd`, `osMode_odd_of_even`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open MeasureTheory Set intervalIntegral
open scoped ContDiff Real

/-! ### Private calculus & trigonometry helpers -/

private lemma hasDerivAt_cos_mul (p y : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (p * t)) (-p * Real.sin (p * y)) y :=
  (((hasDerivAt_id' y).const_mul p).cos).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (p y : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (p * t)) (p * Real.cos (p * y)) y :=
  (((hasDerivAt_id' y).const_mul p).sin).congr_deriv (by ring)

private lemma hasDerivAt_cosh_mul (k y : ℝ) :
    HasDerivAt (fun t ↦ Real.cosh (k * t)) (k * Real.sinh (k * y)) y :=
  (((hasDerivAt_id' y).const_mul k).cosh).congr_deriv (by ring)

private lemma hasDerivAt_sinh_mul (k y : ℝ) :
    HasDerivAt (fun t ↦ Real.sinh (k * t)) (k * Real.cosh (k * y)) y :=
  (((hasDerivAt_id' y).const_mul k).sinh).congr_deriv (by ring)

private lemma sin_shift_nat_mul_pi (n : ℕ) (p : ℝ) :
    Real.sin p = (-1 : ℝ) ^ n * Real.sin (p - (n : ℝ) * Real.pi) := by
  conv_lhs => rw [show p = p - (n : ℝ) * Real.pi + (n : ℝ) * Real.pi by ring]
  exact Real.sin_add_nat_mul_pi _ n

private lemma cos_shift_nat_mul_pi (n : ℕ) (p : ℝ) :
    Real.cos p = (-1 : ℝ) ^ n * Real.cos (p - (n : ℝ) * Real.pi) := by
  conv_lhs => rw [show p = p - (n : ℝ) * Real.pi + (n : ℝ) * Real.pi by ring]
  exact Real.cos_add_nat_mul_pi _ n

/-! ### Section 1: Streamwise-Constant Squire Modes -/

/-- The 1-based Squire eigenfunction $\varphi_m(y) = \sin(\frac{m\pi}{2}(y + 1))$ on $[-1, 1]$. -/
def squireMode (m : ℕ) (y : ℝ) : ℝ :=
  Real.sin ((m : ℝ) * Real.pi / 2 * (y + 1))

/-- Definitional unfolding of `squireMode`. -/
lemma squireMode_def (m : ℕ) (y : ℝ) :
    squireMode m y = Real.sin ((m : ℝ) * Real.pi / 2 * (y + 1)) := rfl

/-- At `m = 0`, `squireMode 0` vanishes identically. -/
@[simp] theorem squireMode_zero (y : ℝ) : squireMode 0 y = 0 := by
  simp [squireMode]

/-- The streamwise-constant Squire eigenvalue $\gamma_m(k_z) = -(\frac{m^2\pi^2}{4} + k_z^2)$. -/
def squireEigenvalue (m : ℕ) (kz : ℝ) : ℝ :=
  -((m : ℝ) ^ 2 * Real.pi ^ 2 / 4 + kz ^ 2)

/-- Definitional unfolding of `squireEigenvalue`. -/
lemma squireEigenvalue_def (m : ℕ) (kz : ℝ) :
    squireEigenvalue m kz = -((m : ℝ) ^ 2 * Real.pi ^ 2 / 4 + kz ^ 2) := rfl

/-- Homogeneous Dirichlet boundary condition $\varphi_m(-1) = 0$. -/
@[simp] theorem squireMode_neg_one (m : ℕ) : squireMode m (-1) = 0 := by
  simp [squireMode]

/-- Homogeneous Dirichlet boundary condition $\varphi_m(1) = 0$. -/
@[simp] theorem squireMode_one (m : ℕ) : squireMode m 1 = 0 := by
  rw [squireMode_def, show (m : ℝ) * Real.pi / 2 * (1 + 1) = (m : ℝ) * Real.pi by ring]
  exact Real.sin_nat_mul_pi m

/-- Every Squire eigenfunction `squireMode m` is $C^\infty$ smooth on $\mathbb{R}$. -/
theorem contDiff_squireMode (m : ℕ) {n : ℕ∞ω} : ContDiff ℝ n (squireMode m) := by
  rw [show squireMode m = fun y ↦ Real.sin ((m : ℝ) * Real.pi / 2 * (y + 1)) from
    funext (squireMode_def m)]
  exact (contDiff_const.mul (contDiff_id.add contDiff_const)).sin

/-- Pointwise `HasDerivAt` formula for `squireMode m`. -/
theorem hasDerivAt_squireMode (m : ℕ) (y : ℝ) :
    HasDerivAt (squireMode m)
      ((m : ℝ) * Real.pi / 2 * Real.cos ((m : ℝ) * Real.pi / 2 * (y + 1))) y := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * Real.pi / 2 * (t + 1))
      ((m : ℝ) * Real.pi / 2) y :=
    (((hasDerivAt_id' y).add_const (1 : ℝ)).const_mul ((m : ℝ) * Real.pi / 2)).congr_deriv
      (by ring)
  rw [show squireMode m = fun t ↦ Real.sin ((m : ℝ) * Real.pi / 2 * (t + 1)) from
    funext (squireMode_def m)]
  exact hlin.sin.congr_deriv (by ring)

/-- First derivative of `squireMode m`. -/
theorem deriv_squireMode (m : ℕ) (y : ℝ) :
    deriv (squireMode m) y =
      (m : ℝ) * Real.pi / 2 * Real.cos ((m : ℝ) * Real.pi / 2 * (y + 1)) :=
  (hasDerivAt_squireMode m y).deriv

/-- Second derivative of `squireMode m`: $\varphi_m''(y) = -\frac{m^2\pi^2}{4}\varphi_m(y)$. -/
theorem deriv2_squireMode (m : ℕ) (y : ℝ) :
    deriv (deriv (squireMode m)) y = -((m : ℝ) ^ 2 * Real.pi ^ 2 / 4) * squireMode m y := by
  rw [show deriv (squireMode m) =
      fun t ↦ (m : ℝ) * Real.pi / 2 * Real.cos ((m : ℝ) * Real.pi / 2 * (t + 1)) from
    funext (deriv_squireMode m)]
  have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * Real.pi / 2 * (t + 1))
      ((m : ℝ) * Real.pi / 2) y :=
    (((hasDerivAt_id' y).add_const (1 : ℝ)).const_mul ((m : ℝ) * Real.pi / 2)).congr_deriv
      (by ring)
  rw [(hlin.cos.const_mul ((m : ℝ) * Real.pi / 2)).deriv, squireMode_def]
  ring

/-- Strong Squire eigenvalue equation
$(\partial_{yy} - k_z^2)\varphi_m = \gamma_m(k_z)\varphi_m$. -/
theorem squireMode_eigen_eq (m : ℕ) (kz y : ℝ) :
    deriv (deriv (squireMode m)) y - kz ^ 2 * squireMode m y =
      squireEigenvalue m kz * squireMode m y := by
  rw [deriv2_squireMode, squireEigenvalue_def]; ring

/-- Squire eigenvalues $\gamma_m(k_z)$ strictly decrease with $m$ (increasing magnitude). -/
theorem strictAnti_squireEigenvalue (kz : ℝ) :
    StrictAnti (fun m : ℕ ↦ squireEigenvalue m kz) := by
  intro m n hmn
  simp only [squireEigenvalue_def]
  have hmn' : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  have hsq : (m : ℝ) ^ 2 < (n : ℝ) ^ 2 := by nlinarith
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  nlinarith

/-- $L^2(-1, 1)$ orthonormality of the 1-based Squire modes `squireMode (m + 1)`. -/
theorem integral_squireMode_mul_squireMode (m n : ℕ) :
    ∫ y in (-1 : ℝ)..1, squireMode (m + 1) y * squireMode (n + 1) y =
      if m = n then 1 else 0 := by
  have hsub : ∀ y : ℝ, squireMode (m + 1) y * squireMode (n + 1) y =
      (fun θ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ))
        (Real.pi / 2 * y + Real.pi / 2) := fun y ↦ by
    simp only [squireMode_def, Nat.cast_add, Nat.cast_one]; congr 2 <;> ring
  have hcongr : ∫ y in (-1 : ℝ)..1, squireMode (m + 1) y * squireMode (n + 1) y =
      ∫ y in (-1 : ℝ)..1,
        (fun θ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ))
          (Real.pi / 2 * y + Real.pi / 2) :=
    intervalIntegral.integral_congr fun y _ ↦ hsub y
  rw [hcongr, intervalIntegral.integral_comp_mul_add
    (f := fun θ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ))
    (c := Real.pi / 2) (d := Real.pi / 2) (by positivity)]
  rw [show Real.pi / 2 * (-1 : ℝ) + Real.pi / 2 = 0 by ring,
    show Real.pi / 2 * (1 : ℝ) + Real.pi / 2 = Real.pi by ring, smul_eq_mul, inv_div]
  exact TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ m n

/-- Completeness of the 1-based Squire modes in $L^2(-1, 1)$. -/
theorem ae_eq_zero_of_forall_integral_mul_squireMode_eq_zero {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    (h : ∀ k : ℕ, 0 < k → ∫ y in (-1 : ℝ)..1, g y * squireMode k y = 0) :
    g =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] 0 := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
    (hg.integrable (by norm_num)) fun k hk ↦ ?_
  have heq : ∀ x : ℝ, (k : ℝ) * Real.pi * (x - (-1 : ℝ)) / (1 - (-1 : ℝ)) =
      (k : ℝ) * Real.pi / 2 * (x + 1) := fun x ↦ by ring
  simpa only [squireMode_def, heq] using h k hk

private lemma squireMode_neg (m : ℕ) (y : ℝ) :
    squireMode m (-y) = -((-1 : ℝ) ^ m) * squireMode m y := by
  simp only [squireMode_def]
  rw [show (m : ℝ) * Real.pi / 2 * (-y + 1) =
      (m : ℝ) * Real.pi - (m : ℝ) * Real.pi / 2 * (y + 1) by ring,
    Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  ring

/-- Odd-indexed Squire modes $\varphi_m$ (`Odd m`) are even functions of $y$. -/
theorem squireMode_even_of_odd {m : ℕ} (hm : Odd m) : (squireMode m).Even := fun y ↦ by
  rw [squireMode_neg, hm.neg_one_pow]; ring

/-- Even-indexed Squire modes $\varphi_m$ (`Even m`) are odd functions of $y$. -/
theorem squireMode_odd_of_even {m : ℕ} (hm : Even m) : (squireMode m).Odd := fun y ↦ by
  rw [squireMode_neg, hm.neg_one_pow]; ring

/-! ### Section 2: Orr--Sommerfeld Transcendental Roots and Interleaving -/

private lemma abs_sin_lt_of_pos {x : ℝ} (hx : 0 < x) : |Real.sin x| < x := by
  refine abs_lt.2 ⟨?_, Real.sin_lt hx⟩
  by_cases hx1 : x ≤ 1
  · linarith [Real.sin_pos_of_pos_of_le_one hx hx1]
  · linarith [Real.neg_one_le_sin x]

private lemma mul_cos_lt_sin {p : ℝ} (hp : p ∈ Set.Ioo 0 Real.pi) :
    p * Real.cos p < Real.sin p := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hmono : StrictMonoOn g (Set.Icc 0 p) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 p) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt g (t * Real.sin t) t :=
      ((Real.hasDerivAt_sin t).fun_sub
        ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t))).congr_deriv (by ring)
    rw [hd.deriv]
    exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_trans ht.2 hp.2))
  have h0 : g 0 < g p :=
    hmono (Set.left_mem_Icc.mpr hp.1.le) (Set.right_mem_Icc.mpr hp.1.le) hp.1
  simpa [g] using sub_pos.mp (by simpa [g] using h0)

private lemma sinh_lt_mul_cosh_of_pos {x : ℝ} (hx : 0 < x) :
    Real.sinh x < x * Real.cosh x := by
  let g : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hmono : StrictMonoOn g (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt g (t * Real.sinh t) t :=
      (((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
        (Real.hasDerivAt_sinh t)).congr_deriv (by ring)
    rw [hd.deriv]
    exact mul_pos ht.1 (Real.sinh_pos_iff.mpr ht.1)
  have h0 : g 0 < g x := hmono (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx
  simpa [g] using h0

private lemma cos_nonpos_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 2) Real.pi) :
    Real.cos θ ≤ 0 := by
  have hc := Real.cos_nonneg_of_mem_Icc (x := Real.pi - θ)
    ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
  rw [Real.cos_pi_sub] at hc; linarith

private lemma cos_ne_zero_of_evenInterval (n : ℕ) {p : ℝ}
    (hp : p ∈ Set.Ioo ((n : ℝ) * Real.pi + Real.pi / 2) (((n : ℝ) + 1) * Real.pi)) :
    Real.cos p ≠ 0 := by
  have hc : Real.cos (p - (n : ℝ) * Real.pi) < 0 := by
    have h := Real.cos_pos_of_mem_Ioo (x := Real.pi - (p - (n : ℝ) * Real.pi))
      ⟨by linarith [hp.2, Real.pi_pos], by linarith [hp.1]⟩
    rw [Real.cos_pi_sub] at h; linarith
  rw [cos_shift_nat_mul_pi n p]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) hc.ne

private lemma sin_cos_ne_zero_of_oddInterval (n : ℕ) {p : ℝ}
    (hp : p ∈ Set.Ioo (((n : ℝ) + 1) * Real.pi) (((n : ℝ) + 1) * Real.pi + Real.pi / 2)) :
    Real.sin p ≠ 0 ∧ Real.cos p ≠ 0 := by
  have hθ : p - ((n + 1 : ℕ) : ℝ) * Real.pi ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by push_cast; linarith [hp.1], by push_cast; linarith [hp.2]⟩
  have hs0 : 0 < Real.sin (p - ((n + 1 : ℕ) : ℝ) * Real.pi) :=
    Real.sin_pos_of_mem_Ioo ⟨hθ.1, lt_trans hθ.2 (half_lt_self Real.pi_pos)⟩
  have hc0 : 0 < Real.cos (p - ((n + 1 : ℕ) : ℝ) * Real.pi) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  rw [sin_shift_nat_mul_pi (n + 1) p, cos_shift_nat_mul_pi (n + 1) p]
  exact ⟨mul_ne_zero (pow_ne_zero _ (by norm_num)) hs0.ne',
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hc0.ne'⟩

/-- Existence and uniqueness of the $n$-th even Orr--Sommerfeld wavenumber root
$p \tan p = -k_z \tanh k_z$ in $(n\pi + \pi/2, (n+1)\pi)$ for $k_z > 0$. -/
theorem existsUnique_osEvenRoot (n : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    ∃! p ∈ Set.Ioo ((n : ℝ) * Real.pi + Real.pi / 2) (((n : ℝ) + 1) * Real.pi),
      p * Real.tan p = -kz * Real.tanh kz := by
  let a : ℝ := (n : ℝ) * Real.pi + Real.pi / 2
  let b : ℝ := ((n : ℝ) + 1) * Real.pi
  let c : ℝ := kz * Real.tanh kz
  have hab : a ≤ b := by dsimp [a, b]; linarith [Real.pi_pos]
  have hth : 0 < Real.tanh kz := Real.tanh_strictMono.lt_iff_lt.2 hkz |>.trans_le' (by simp)
  have hc_pos : 0 < c := mul_pos hkz hth
  let F : ℝ → ℝ := fun p ↦ (-1 : ℝ) ^ n * (p * Real.sin p + c * Real.cos p)
  have hpow : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hFa : 0 < F a := by
    have hsa : Real.sin a = (-1 : ℝ) ^ n := by
      rw [show a = Real.pi / 2 + (n : ℝ) * Real.pi by dsimp [a]; ring,
        Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
    have hca : Real.cos a = 0 := by
      rw [show a = Real.pi / 2 + (n : ℝ) * Real.pi by dsimp [a]; ring,
        Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
    simp only [F, hsa, hca, mul_zero, add_zero]
    rw [show (-1 : ℝ) ^ n * (a * (-1 : ℝ) ^ n) = a * ((-1 : ℝ) ^ n) ^ 2 by ring, hpow, mul_one]
    dsimp [a]; positivity
  have hFb : F b < 0 := by
    have hbn : b = ((n + 1 : ℕ) : ℝ) * Real.pi := by dsimp [b]; push_cast; ring
    simp only [F, hbn, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero, zero_add, pow_succ]
    rw [show (-1 : ℝ) ^ n * (c * ((-1 : ℝ) ^ n * -1)) = -c * ((-1 : ℝ) ^ n) ^ 2 by ring,
      hpow, mul_one]
    linarith
  obtain ⟨p, hpIcc, hpF⟩ :=
    intermediate_value_Icc' hab (by fun_prop : ContinuousOn F (Set.Icc a b)) ⟨hFb.le, hFa.le⟩
  have hpIoo : p ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hpIcc.1 (fun h ↦ by subst h; linarith),
      lt_of_le_of_ne hpIcc.2 (fun h ↦ by subst h; linarith)⟩
  have hpeq : p * Real.tan p = -kz * Real.tanh kz := by
    have hF0 : p * Real.sin p + c * Real.cos p = 0 :=
      mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)) (by simpa [F] using hpF)
    have hcos : Real.cos p ≠ 0 := cos_ne_zero_of_evenInterval n hpIoo
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]; dsimp [c] at hF0; linarith
  have hmono : StrictMonoOn (fun x ↦ x * Real.tan x) (Set.Ioo a b) := by
    have hcont : ContinuousOn (fun x ↦ x * Real.tan x) (Set.Ioo a b) := by
      rw [show (fun x ↦ x * Real.tan x) = fun x ↦ x * Real.sin x / Real.cos x from
        funext fun x ↦ by rw [Real.tan_eq_sin_div_cos, mul_div_assoc']]
      exact (continuousOn_id.mul Real.continuous_sin.continuousOn).div
        Real.continuous_cos.continuousOn fun x hx ↦ cos_ne_zero_of_evenInterval n hx
    refine strictMonoOn_of_deriv_pos (convex_Ioo a b) hcont fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    have hcos : Real.cos x ≠ 0 := cos_ne_zero_of_evenInterval n hx
    have hd : HasDerivAt (fun t ↦ t * Real.tan t)
        (Real.tan x + x * (1 / Real.cos x ^ 2)) x := by
      exact ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_tan hcos)).congr_deriv
        (by simp [one_div])
    rw [hd.deriv, Real.tan_eq_sin_div_cos]
    have hnum : 0 < Real.sin x * Real.cos x + x := by
      have hsc : -1 ≤ Real.sin x * Real.cos x := by
        linarith [Real.neg_one_le_sin (2 * x), Real.sin_two_mul x]
      have hxpi : Real.pi / 2 < x := by
        dsimp [a] at hx
        have h0 : 0 ≤ (n : ℝ) * Real.pi := by positivity
        linarith [hx.1]
      linarith [Real.two_le_pi]
    have hrew : Real.sin x / Real.cos x + x * (1 / Real.cos x ^ 2) =
        (Real.sin x * Real.cos x + x) / Real.cos x ^ 2 := by
      field_simp [hcos]
    rw [hrew]; exact div_pos hnum (sq_pos_of_ne_zero hcos)
  refine ⟨p, ⟨hpIoo, hpeq⟩, fun q ⟨hqIoo, hqeq⟩ ↦ ?_⟩
  rcases lt_trichotomy q p with hlt | rfl | hgt
  · exact absurd (hqeq.trans hpeq.symm) (hmono hqIoo hpIoo hlt).ne
  · rfl
  · exact absurd (hpeq.trans hqeq.symm) (hmono hpIoo hqIoo hgt).ne

/-- Unique $n$-th even Orr--Sommerfeld wavenumber root $p_{2n+1}(k_z) \in (n\pi + \pi/2, (n+1)\pi)$
for $k_z > 0$ (and `0` when $k_z \le 0$). -/
def osEvenRoot (n : ℕ) (kz : ℝ) : ℝ := by
  classical
  exact if h : 0 < kz then (existsUnique_osEvenRoot n h).choose else 0

/-- Membership of `osEvenRoot n kz` in $(n\pi + \pi/2, (n+1)\pi)$ for $k_z > 0$. -/
theorem osEvenRoot_mem_Ioo (n : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    osEvenRoot n kz ∈ Set.Ioo ((n : ℝ) * Real.pi + Real.pi / 2) (((n : ℝ) + 1) * Real.pi) := by
  classical
  simpa only [osEvenRoot, hkz, ↓reduceDIte] using (existsUnique_osEvenRoot n hkz).choose_spec.1.1

/-- Transcendental relation $p \tan p = -k_z \tanh k_z$ at `p = osEvenRoot n kz`. -/
theorem osEvenRoot_tan (n : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    osEvenRoot n kz * Real.tan (osEvenRoot n kz) = -kz * Real.tanh kz := by
  classical
  simpa only [osEvenRoot, hkz, ↓reduceDIte] using (existsUnique_osEvenRoot n hkz).choose_spec.1.2

/-- Uniqueness characterization of `osEvenRoot n kz`. -/
theorem osEvenRoot_eq_of_mem_Ioo {n : ℕ} {kz p : ℝ} (hkz : 0 < kz)
    (hp : p ∈ Set.Ioo ((n : ℝ) * Real.pi + Real.pi / 2) (((n : ℝ) + 1) * Real.pi))
    (heq : p * Real.tan p = -kz * Real.tanh kz) : osEvenRoot n kz = p :=
  (existsUnique_osEvenRoot n hkz).unique
    ⟨osEvenRoot_mem_Ioo n hkz, osEvenRoot_tan n hkz⟩ ⟨hp, heq⟩

/-- Nonvanishing of $\cos(p_{2n+1}(k_z))$ for $k_z > 0$. -/
theorem osEvenRoot_cos_ne_zero (n : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    Real.cos (osEvenRoot n kz) ≠ 0 :=
  cos_ne_zero_of_evenInterval n (osEvenRoot_mem_Ioo n hkz)

/-- Positivity of `osEvenRoot n kz` for $k_z > 0$. -/
theorem osEvenRoot_pos (n : ℕ) {kz : ℝ} (hkz : 0 < kz) : 0 < osEvenRoot n kz :=
  lt_trans (by positivity : 0 < (n : ℝ) * Real.pi + Real.pi / 2) (osEvenRoot_mem_Ioo n hkz).1

/-- Denominator-free transcendental relation for `osEvenRoot n kz`. -/
theorem osEvenRoot_eq_mul_cosh (n : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    osEvenRoot n kz * Real.sin (osEvenRoot n kz) * Real.cosh kz +
      kz * Real.cos (osEvenRoot n kz) * Real.sinh kz = 0 := by
  have htan := osEvenRoot_tan n hkz
  have hcos := osEvenRoot_cos_ne_zero n hkz
  have hcosh := (Real.cosh_pos kz).ne'
  rw [Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh] at htan
  field_simp [hcos, hcosh] at htan
  linarith

/-- Nonexistence of even Orr--Sommerfeld roots in $[n\pi, n\pi + \pi/2)$ for $k_z > 0$. -/
theorem no_osEvenRoot_Ico (n : ℕ) {kz p : ℝ} (hkz : 0 < kz)
    (hp : p ∈ Set.Ico ((n : ℝ) * Real.pi) ((n : ℝ) * Real.pi + Real.pi / 2)) :
    p * Real.tan p ≠ -kz * Real.tanh kz := by
  have hθ : p - (n : ℝ) * Real.pi ∈ Set.Ico 0 (Real.pi / 2) :=
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have htan : Real.tan p = Real.tan (p - (n : ℝ) * Real.pi) := by
    conv_lhs => rw [show p = p - (n : ℝ) * Real.pi + (n : ℝ) * Real.pi by ring]
    exact Real.tan_add_nat_mul_pi _ n
  have htan_nn : 0 ≤ Real.tan (p - (n : ℝ) * Real.pi) := by
    rcases eq_or_lt_of_le hθ.1 with h0 | hpos
    · simp [← h0]
    · exact (Real.tan_pos_of_pos_of_lt_pi_div_two hpos hθ.2).le
  have hp_nn : 0 ≤ p := le_trans (by positivity) hp.1
  have hth : 0 < Real.tanh kz := Real.tanh_strictMono.lt_iff_lt.2 hkz |>.trans_le' (by simp)
  have h_lhs : 0 ≤ p * Real.tan p := by rw [htan]; exact mul_nonneg hp_nn htan_nn
  have h_rhs : -kz * Real.tanh kz < 0 := by nlinarith
  exact (lt_of_lt_of_le h_rhs h_lhs).ne'

/-- Existence and uniqueness of the $n$-th odd Orr--Sommerfeld wavenumber root
$p \cos p \sinh k_z - k_z \sin p \cosh k_z = 0$ in $((n+1)\pi, (n+1)\pi + \pi/2)$ for
$k_z > 0$. -/
theorem existsUnique_osOddRoot (n : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    ∃! p ∈ Set.Ioo (((n : ℝ) + 1) * Real.pi) (((n : ℝ) + 1) * Real.pi + Real.pi / 2),
      p * Real.cos p * Real.sinh kz - kz * Real.sin p * Real.cosh kz = 0 := by
  let a : ℝ := ((n : ℝ) + 1) * Real.pi
  let b : ℝ := ((n : ℝ) + 1) * Real.pi + Real.pi / 2
  have hab : a ≤ b := by dsimp [a, b]; linarith [Real.pi_pos]
  have hsh_pos : 0 < Real.sinh kz := Real.sinh_pos_iff.mpr hkz
  let F : ℝ → ℝ :=
    fun p ↦ (-1 : ℝ) ^ (n + 1) * (p * Real.cos p * Real.sinh kz - kz * Real.sin p * Real.cosh kz)
  have hpow : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hFa : 0 < F a := by
    have han : a = ((n + 1 : ℕ) : ℝ) * Real.pi := by dsimp [a]; push_cast; ring
    simp only [F, han, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero, zero_mul, sub_zero]
    have hrew : (-1 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * Real.pi * (-1 : ℝ) ^ (n + 1) *
          Real.sinh kz) =
        ((n + 1 : ℕ) : ℝ) * Real.pi * Real.sinh kz * ((-1 : ℝ) ^ (n + 1)) ^ 2 := by ring
    rw [hrew, hpow, mul_one]
    exact mul_pos (by positivity) hsh_pos
  have hFb : F b < 0 := by
    have hbn : b = Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * Real.pi := by dsimp [b]; push_cast; ring
    have hsb : Real.sin b = (-1 : ℝ) ^ (n + 1) := by
      rw [hbn, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
    have hcb : Real.cos b = 0 := by
      rw [hbn, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
    simp only [F, hsb, hcb, mul_zero, zero_mul, zero_sub]
    rw [show (-1 : ℝ) ^ (n + 1) * -(kz * (-1 : ℝ) ^ (n + 1) * Real.cosh kz) =
        -(kz * Real.cosh kz) * ((-1 : ℝ) ^ (n + 1)) ^ 2 by ring, hpow, mul_one]
    linarith [mul_pos hkz (Real.cosh_pos kz)]
  obtain ⟨p, hpIcc, hpF⟩ :=
    intermediate_value_Icc' hab (by fun_prop : ContinuousOn F (Set.Icc a b)) ⟨hFb.le, hFa.le⟩
  have hpIoo : p ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hpIcc.1 (fun h ↦ by subst h; linarith),
      lt_of_le_of_ne hpIcc.2 (fun h ↦ by subst h; linarith)⟩
  have hpeq : p * Real.cos p * Real.sinh kz - kz * Real.sin p * Real.cosh kz = 0 :=
    mul_left_cancel₀ (pow_ne_zero (n + 1) (by norm_num : (-1 : ℝ) ≠ 0)) (by simpa [F] using hpF)
  have hanti : StrictAntiOn (fun x ↦ x / Real.tan x) (Set.Ioo a b) := by
    rw [show (fun x ↦ x / Real.tan x) = fun x ↦ x * Real.cos x / Real.sin x from
      funext fun x ↦ by rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div]]
    have hcont : ContinuousOn (fun x ↦ x * Real.cos x / Real.sin x) (Set.Ioo a b) :=
      (continuousOn_id.mul Real.continuous_cos.continuousOn).div Real.continuous_sin.continuousOn
        fun x hx ↦ (sin_cos_ne_zero_of_oddInterval n hx).1
    refine strictAntiOn_of_deriv_neg (convex_Ioo a b) hcont fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    have hsin : Real.sin x ≠ 0 := (sin_cos_ne_zero_of_oddInterval n hx).1
    have hd := ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cos x)).fun_div
      (Real.hasDerivAt_sin x) hsin
    rw [hd.deriv]
    have hnum : (1 * Real.cos x + x * -Real.sin x) * Real.sin x -
        x * Real.cos x * Real.cos x = Real.sin x * Real.cos x - x := by
      linear_combination -x * Real.sin_sq_add_cos_sq x
    have hneg : Real.sin x * Real.cos x - x < 0 := by
      have hsc : Real.sin x * Real.cos x ≤ 1 := by
        linarith [Real.sin_le_one (2 * x), Real.sin_two_mul x]
      have hxpi : Real.pi < x := by
        dsimp [a] at hx
        have h0 : 0 ≤ (n : ℝ) * Real.pi := by positivity
        linarith [hx.1]
      linarith [Real.two_le_pi]
    rw [hnum]; exact div_neg_of_neg_of_pos hneg (sq_pos_of_ne_zero hsin)
  have hcot_iff : ∀ x ∈ Set.Ioo a b,
      x * Real.cos x * Real.sinh kz - kz * Real.sin x * Real.cosh kz = 0 ↔
        x / Real.tan x = kz / Real.tanh kz := fun x hx ↦ by
    obtain ⟨hsx, _⟩ := sin_cos_ne_zero_of_oddInterval n hx
    rw [Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div,
      div_div_eq_mul_div, div_eq_div_iff hsx hsh_pos.ne']
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨p, ⟨hpIoo, hpeq⟩, fun q ⟨hqIoo, hqeq⟩ ↦ ?_⟩
  rcases lt_trichotomy q p with hlt | rfl | hgt
  · exact absurd (((hcot_iff q hqIoo).1 hqeq).trans ((hcot_iff p hpIoo).1 hpeq).symm)
      (hanti hqIoo hpIoo hlt).ne'
  · rfl
  · exact absurd (((hcot_iff p hpIoo).1 hpeq).trans ((hcot_iff q hqIoo).1 hqeq).symm)
      (hanti hpIoo hqIoo hgt).ne'

/-- Unique $n$-th odd Orr--Sommerfeld wavenumber root $p_{2n+2}(k_z) \in ((n+1)\pi,
(n+1)\pi + \pi/2)$ for $k_z > 0$ (and `0` when $k_z \le 0$). -/
def osOddRoot (n : ℕ) (kz : ℝ) : ℝ := by
  classical
  exact if h : 0 < kz then (existsUnique_osOddRoot n h).choose else 0

/-- Membership of `osOddRoot n kz` in $((n+1)\pi, (n+1)\pi + \pi/2)$ for $k_z > 0$. -/
theorem osOddRoot_mem_Ioo (n : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    osOddRoot n kz ∈
      Set.Ioo (((n : ℝ) + 1) * Real.pi) (((n : ℝ) + 1) * Real.pi + Real.pi / 2) := by
  classical
  simpa only [osOddRoot, hkz, ↓reduceDIte] using (existsUnique_osOddRoot n hkz).choose_spec.1.1

/-- Denominator-free transcendental relation for `osOddRoot n kz` when $k_z > 0$. -/
theorem osOddRoot_eq (n : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    osOddRoot n kz * Real.cos (osOddRoot n kz) * Real.sinh kz -
      kz * Real.sin (osOddRoot n kz) * Real.cosh kz = 0 := by
  classical
  simpa only [osOddRoot, hkz, ↓reduceDIte] using (existsUnique_osOddRoot n hkz).choose_spec.1.2

/-- Cotangent transcendental relation $p / \tan p = k_z / \tanh k_z$ at `p = osOddRoot n kz`. -/
theorem osOddRoot_cot (n : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    osOddRoot n kz / Real.tan (osOddRoot n kz) = kz / Real.tanh kz := by
  have hs := (sin_cos_ne_zero_of_oddInterval n (osOddRoot_mem_Ioo n hkz)).1
  have hsh := (Real.sinh_pos_iff.mpr hkz).ne'
  rw [Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div,
    div_div_eq_mul_div, div_eq_div_iff hs hsh]
  linarith [osOddRoot_eq n hkz]

/-- Uniqueness characterization of `osOddRoot n kz`. -/
theorem osOddRoot_eq_of_mem_Ioo {n : ℕ} {kz p : ℝ} (hkz : 0 < kz)
    (hp : p ∈ Set.Ioo (((n : ℝ) + 1) * Real.pi) (((n : ℝ) + 1) * Real.pi + Real.pi / 2))
    (heq : p * Real.cos p * Real.sinh kz - kz * Real.sin p * Real.cosh kz = 0) :
    osOddRoot n kz = p :=
  (existsUnique_osOddRoot n hkz).unique ⟨osOddRoot_mem_Ioo n hkz, osOddRoot_eq n hkz⟩ ⟨hp, heq⟩

/-- Nonvanishing of $\sin(p_{2n+2}(k_z))$ for $k_z > 0$. -/
theorem osOddRoot_sin_ne_zero (n : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    Real.sin (osOddRoot n kz) ≠ 0 :=
  (sin_cos_ne_zero_of_oddInterval n (osOddRoot_mem_Ioo n hkz)).1

/-- Positivity of `osOddRoot n kz` for $k_z > 0$. -/
theorem osOddRoot_pos (n : ℕ) {kz : ℝ} (hkz : 0 < kz) : 0 < osOddRoot n kz :=
  lt_trans (by positivity : 0 < ((n : ℝ) + 1) * Real.pi) (osOddRoot_mem_Ioo n hkz).1

/-- Nonexistence of odd Orr--Sommerfeld roots on $(0, \pi)$ for $k_z > 0$
(because $p \cot p < 1 < k_z \coth k_z$). -/
theorem no_osOddRoot_first {kz p : ℝ} (hkz : 0 < kz) (hp : p ∈ Set.Ioo 0 Real.pi) :
    p * Real.cos p * Real.sinh kz - kz * Real.sin p * Real.cosh kz ≠ 0 := by
  have h1 : p * Real.cos p < Real.sin p := mul_cos_lt_sin hp
  have h2 : Real.sinh kz < kz * Real.cosh kz := sinh_lt_mul_cosh_of_pos hkz
  have hlt1 : p * Real.cos p * Real.sinh kz < Real.sin p * Real.sinh kz :=
    mul_lt_mul_of_pos_right h1 (Real.sinh_pos_iff.mpr hkz)
  have hlt2 : Real.sin p * Real.sinh kz < Real.sin p * (kz * Real.cosh kz) :=
    mul_lt_mul_of_pos_left h2 (Real.sin_pos_of_mem_Ioo hp)
  linarith

/-- Strict separation $p / \tan p < 1 < k_z / \tanh k_z$ on $(0, \pi)$ for $k_z > 0$. -/
theorem osOdd_cot_lt_one_lt_coth {kz p : ℝ} (hkz : 0 < kz) (hp : p ∈ Set.Ioo 0 Real.pi) :
    p / Real.tan p < 1 ∧ 1 < kz / Real.tanh kz := by
  refine ⟨?_, ?_⟩
  · rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, div_lt_one (Real.sin_pos_of_mem_Ioo hp)]
    exact mul_cos_lt_sin hp
  · rw [Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div, one_lt_div (Real.sinh_pos_iff.mpr hkz)]
    exact sinh_lt_mul_cosh_of_pos hkz

private lemma sin_nn_cos_np_of_Icc (n : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc ((n : ℝ) * Real.pi + Real.pi / 2) (((n : ℝ) + 1) * Real.pi)) :
    0 ≤ Real.sin (p - (n : ℝ) * Real.pi) ∧ Real.cos (p - (n : ℝ) * Real.pi) ≤ 0 := by
  have hθ : p - (n : ℝ) * Real.pi ∈ Set.Icc (Real.pi / 2) Real.pi :=
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1, Real.pi_pos]) hθ.2,
    cos_nonpos_of_mem_Icc hθ⟩

/-- Nonexistence of odd Orr--Sommerfeld roots in $[n\pi + \pi/2, (n+1)\pi]$ for $k_z > 0$. -/
theorem no_osOddRoot_Icc (n : ℕ) {kz p : ℝ} (hkz : 0 < kz)
    (hp : p ∈ Set.Icc ((n : ℝ) * Real.pi + Real.pi / 2) (((n : ℝ) + 1) * Real.pi)) :
    p * Real.cos p * Real.sinh kz - kz * Real.sin p * Real.cosh kz ≠ 0 := by
  obtain ⟨hsin_nn, hcos_np⟩ := sin_nn_cos_np_of_Icc n hp
  have hne : Real.sin (p - (n : ℝ) * Real.pi) ≠ 0 ∨
      Real.cos (p - (n : ℝ) * Real.pi) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := Real.sin_sq_add_cos_sq (p - (n : ℝ) * Real.pi)
    rw [h.1, h.2] at h1; norm_num at h1
  have hsh_pos : 0 < Real.sinh kz := Real.sinh_pos_iff.mpr hkz
  have hch_pos : 0 < Real.cosh kz := Real.cosh_pos kz
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp.1
  have hlt : p * Real.cos (p - (n : ℝ) * Real.pi) * Real.sinh kz -
      kz * Real.sin (p - (n : ℝ) * Real.pi) * Real.cosh kz < 0 := by
    rcases hne with hs | hc
    · have ht1 : p * Real.cos (p - (n : ℝ) * Real.pi) * Real.sinh kz ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp_pos.le hcos_np)
          hsh_pos.le
      have ht2 : 0 < kz * Real.sin (p - (n : ℝ) * Real.pi) * Real.cosh kz :=
        mul_pos (mul_pos hkz (lt_of_le_of_ne hsin_nn hs.symm)) hch_pos
      linarith
    · have ht1 : p * Real.cos (p - (n : ℝ) * Real.pi) * Real.sinh kz < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp_pos (lt_of_le_of_ne hcos_np hc)) hsh_pos
      have ht2 : 0 ≤ kz * Real.sin (p - (n : ℝ) * Real.pi) * Real.cosh kz :=
        mul_nonneg (mul_nonneg hkz.le hsin_nn) hch_pos.le
      linarith
  have hfac : p * Real.cos p * Real.sinh kz - kz * Real.sin p * Real.cosh kz =
      (-1 : ℝ) ^ n * (p * Real.cos (p - (n : ℝ) * Real.pi) * Real.sinh kz -
        kz * Real.sin (p - (n : ℝ) * Real.pi) * Real.cosh kz) := by
    rw [sin_shift_nat_mul_pi n p, cos_shift_nat_mul_pi n p]; ring
  rw [hfac]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) hlt.ne

/-- Nonexistence of odd Orr--Sommerfeld roots in $[n\pi + \pi/2, (n+1)\pi]$ in cotangent form. -/
theorem no_osOddRoot_Icc_cot (n : ℕ) {kz p : ℝ} (hkz : 0 < kz)
    (hp : p ∈ Set.Icc ((n : ℝ) * Real.pi + Real.pi / 2) (((n : ℝ) + 1) * Real.pi)) :
    p / Real.tan p ≠ kz / Real.tanh kz := by
  obtain ⟨hsin_nn, hcos_np⟩ := sin_nn_cos_np_of_Icc n hp
  have h_lhs : p / Real.tan p ≤ 0 := by
    rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div,
      sin_shift_nat_mul_pi n p, cos_shift_nat_mul_pi n p]
    have hrew : p * ((-1 : ℝ) ^ n * Real.cos (p - (n : ℝ) * Real.pi)) /
        ((-1 : ℝ) ^ n * Real.sin (p - (n : ℝ) * Real.pi)) =
        p * Real.cos (p - (n : ℝ) * Real.pi) / Real.sin (p - (n : ℝ) * Real.pi) := by
      have hp0 : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [hp0]
    rw [hrew]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (le_trans (by positivity) hp.1) hcos_np) hsin_nn
  have h_rhs : 0 < kz / Real.tanh kz :=
    div_pos hkz (Real.tanh_strictMono.lt_iff_lt.2 hkz |>.trans_le' (by simp))
  exact (lt_of_le_of_lt h_lhs h_rhs).ne

/-- Interleaved 1-based Orr--Sommerfeld wavenumber sequence $p_m(k_z)$: `0` at `m = 0`,
`osEvenRoot k kz` at `m = 2*k + 1`, and `osOddRoot k kz` at `m = 2*k + 2`. -/
def osRoot (m : ℕ) (kz : ℝ) : ℝ :=
  match m with
  | 0 => 0
  | m' + 1 => if Even m' then osEvenRoot (m' / 2) kz else osOddRoot (m' / 2) kz

@[simp] theorem osRoot_zero (kz : ℝ) : osRoot 0 kz = 0 := rfl

@[simp] theorem osRoot_two_mul_add_one (k : ℕ) (kz : ℝ) :
    osRoot (2 * k + 1) kz = osEvenRoot k kz := by simp [osRoot]

@[simp] theorem osRoot_two_mul_add_two (k : ℕ) (kz : ℝ) :
    osRoot (2 * k + 2) kz = osOddRoot k kz := by
  have hodd : ¬Even (2 * k + 1) := by simp
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [osRoot, hodd, hdiv]

theorem osRoot_of_odd {m : ℕ} (hm : Odd m) (kz : ℝ) :
    osRoot m kz = osEvenRoot (m / 2) kz := by
  obtain ⟨k, rfl⟩ := hm
  rw [osRoot_two_mul_add_one]; congr 1; omega

theorem osRoot_of_even {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m) (kz : ℝ) :
    osRoot m kz = osOddRoot (m / 2 - 1) kz := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  rw [show j + 1 + (j + 1) = 2 * j + 2 by omega, osRoot_two_mul_add_two]; congr 1; omega

/-- Every 1-based Orr--Sommerfeld wavenumber satisfies $p_m(k_z) \in (\frac{m\pi}{2},
\frac{(m+1)\pi}{2})$ for $k_z > 0$. -/
theorem osRoot_mem_Ioo {m : ℕ} (hm : 1 ≤ m) {kz : ℝ} (hkz : 0 < kz) :
    osRoot m kz ∈ Set.Ioo ((m : ℝ) * Real.pi / 2) (((m : ℝ) + 1) * Real.pi / 2) := by
  rcases Nat.even_or_odd m with hev | hod
  · obtain ⟨k, rfl⟩ := hev
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    rw [show j + 1 + (j + 1) = 2 * j + 2 by omega, osRoot_two_mul_add_two]
    have hmem := osOddRoot_mem_Ioo j hkz
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith [hmem.1, hmem.2]
  · obtain ⟨k, rfl⟩ := hod
    rw [osRoot_two_mul_add_one]
    have hmem := osEvenRoot_mem_Ioo k hkz
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith [hmem.1, hmem.2]

/-- Positivity of `osRoot m kz` for $m \ge 1$ and $k_z > 0$. -/
theorem osRoot_pos {m : ℕ} (hm : 1 ≤ m) {kz : ℝ} (hkz : 0 < kz) : 0 < osRoot m kz :=
  lt_trans (by positivity : 0 < (m : ℝ) * Real.pi / 2) (osRoot_mem_Ioo hm hkz).1

/-- Strict monotonicity of the interleaved 1-based wavenumber sequence $m \mapsto p_m(k_z)$
on $\{m \in \mathbb{N} \mid 1 \le m\}$ for $k_z > 0$. -/
theorem strictMonoOn_osRoot {kz : ℝ} (hkz : 0 < kz) :
    StrictMonoOn (fun m : ℕ ↦ osRoot m kz) (Set.Ici (1 : ℕ)) := by
  intro m hm n hn hmn
  have hle : ((m : ℝ) + 1) * Real.pi / 2 ≤ (n : ℝ) * Real.pi / 2 := by
    have hnat : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
    nlinarith [Real.pi_pos]
  exact lt_of_lt_of_le (osRoot_mem_Ioo hm hkz).2 (le_trans hle (osRoot_mem_Ioo hn hkz).1.le)

/-- Streamwise-constant Orr--Sommerfeld eigenvalue $\lambda_m(k_z) = -(p_m^2(k_z) + k_z^2)$. -/
def osEigenvalue (m : ℕ) (kz : ℝ) : ℝ :=
  -(osRoot m kz ^ 2 + kz ^ 2)

/-- Definitional unfolding of `osEigenvalue`. -/
lemma osEigenvalue_def (m : ℕ) (kz : ℝ) :
    osEigenvalue m kz = -(osRoot m kz ^ 2 + kz ^ 2) := rfl

/-- Orr--Sommerfeld eigenvalues strictly decrease with $m \ge 1$ (increasing magnitude). -/
theorem strictAntiOn_osEigenvalue {kz : ℝ} (hkz : 0 < kz) :
    StrictAntiOn (fun m : ℕ ↦ osEigenvalue m kz) (Set.Ici (1 : ℕ)) := by
  intro m hm n hn hmn
  simp only [osEigenvalue_def]
  have hpmn := strictMonoOn_osRoot hkz hm hn hmn
  have hpm := osRoot_pos hm hkz
  have hpn := osRoot_pos hn hkz
  nlinarith

/-- Distinct 1-based Orr--Sommerfeld indices have distinct eigenvalues when $k_z > 0$. -/
theorem osEigenvalue_ne_of_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    {kz : ℝ} (hkz : 0 < kz) : osEigenvalue m kz ≠ osEigenvalue n kz := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact (strictAntiOn_osEigenvalue hkz hm hn h).ne'
  · exact (strictAntiOn_osEigenvalue hkz hn hm h).ne

/-! ### Section 3: Orr--Sommerfeld Modes, Boundary Conditions, PDE, and Orthonormality -/

/-- Normalization constant $A_m(k_z) = ((p^2 + k_z^2)(1 + \frac{\sin(2p)}{2p}))^{-1/2}$
for even Orr--Sommerfeld modes. -/
def osEvenNormConst (p kz : ℝ) : ℝ :=
  ((p ^ 2 + kz ^ 2) * (1 + Real.sin (2 * p) / (2 * p))) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `osEvenNormConst`. -/
lemma osEvenNormConst_def (p kz : ℝ) :
    osEvenNormConst p kz =
      ((p ^ 2 + kz ^ 2) * (1 + Real.sin (2 * p) / (2 * p))) ^ (-(1 / 2 : ℝ)) := rfl

/-- Normalization constant $B_m(k_z) = ((p^2 + k_z^2)(1 - \frac{\sin(2p)}{2p}))^{-1/2}$
for odd Orr--Sommerfeld modes. -/
def osOddNormConst (p kz : ℝ) : ℝ :=
  ((p ^ 2 + kz ^ 2) * (1 - Real.sin (2 * p) / (2 * p))) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `osOddNormConst`. -/
lemma osOddNormConst_def (p kz : ℝ) :
    osOddNormConst p kz =
      ((p ^ 2 + kz ^ 2) * (1 - Real.sin (2 * p) / (2 * p))) ^ (-(1 / 2 : ℝ)) := rfl

private lemma one_add_sin_div_pos {p : ℝ} (hp : 0 < p) :
    0 < 1 + Real.sin (2 * p) / (2 * p) := by
  have habs := abs_lt.1 (abs_sin_lt_of_pos (by positivity : 0 < 2 * p))
  have hlt : -1 < Real.sin (2 * p) / (2 * p) :=
    (lt_div_iff₀ (by positivity : 0 < 2 * p)).2 (by linarith [habs.1])
  linarith

private lemma one_sub_sin_div_pos {p : ℝ} (hp : 0 < p) :
    0 < 1 - Real.sin (2 * p) / (2 * p) := by
  have habs := abs_lt.1 (abs_sin_lt_of_pos (by positivity : 0 < 2 * p))
  rw [sub_pos, div_lt_iff₀ (by positivity : 0 < 2 * p)]
  linarith [habs.2]

/-- Strict positivity of `osEvenNormConst p kz` for $p > 0$. -/
theorem osEvenNormConst_pos {p : ℝ} (hp : 0 < p) (kz : ℝ) : 0 < osEvenNormConst p kz :=
  Real.rpow_pos_of_pos (mul_pos (by positivity) (one_add_sin_div_pos hp)) _

/-- Strict positivity of `osOddNormConst p kz` for $p > 0$. -/
theorem osOddNormConst_pos {p : ℝ} (hp : 0 < p) (kz : ℝ) : 0 < osOddNormConst p kz :=
  Real.rpow_pos_of_pos (mul_pos (by positivity) (one_sub_sin_div_pos hp)) _

/-- Square of `osEvenNormConst p kz` for $p > 0$. -/
theorem osEvenNormConst_sq {p : ℝ} (hp : 0 < p) (kz : ℝ) :
    osEvenNormConst p kz ^ 2 = ((p ^ 2 + kz ^ 2) * (1 + Real.sin (2 * p) / (2 * p)))⁻¹ := by
  have hD : 0 < (p ^ 2 + kz ^ 2) * (1 + Real.sin (2 * p) / (2 * p)) :=
    mul_pos (by positivity) (one_add_sin_div_pos hp)
  rw [osEvenNormConst_def, ← Real.rpow_natCast, ← Real.rpow_mul hD.le,
    show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

/-- Square of `osOddNormConst p kz` for $p > 0$. -/
theorem osOddNormConst_sq {p : ℝ} (hp : 0 < p) (kz : ℝ) :
    osOddNormConst p kz ^ 2 = ((p ^ 2 + kz ^ 2) * (1 - Real.sin (2 * p) / (2 * p)))⁻¹ := by
  have hD : 0 < (p ^ 2 + kz ^ 2) * (1 - Real.sin (2 * p) / (2 * p)) :=
    mul_pos (by positivity) (one_sub_sin_div_pos hp)
  rw [osOddNormConst_def, ← Real.rpow_natCast, ← Real.rpow_mul hD.le,
    show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

/-- Normalization coefficient $A_m(k_z)$ of the $m$-th Orr--Sommerfeld mode (`0` when `Even m`). -/
def osEvenCoeff (m : ℕ) (kz : ℝ) : ℝ :=
  if Odd m then osEvenNormConst (osRoot m kz) kz else 0

/-- Normalization coefficient $B_m(k_z)$ of the $m$-th Orr--Sommerfeld mode (`0` when `Odd m` or
`m = 0`). -/
def osOddCoeff (m : ℕ) (kz : ℝ) : ℝ :=
  if 2 ≤ m ∧ Even m then osOddNormConst (osRoot m kz) kz else 0

@[simp] theorem osEvenCoeff_of_even {m : ℕ} (hm : Even m) (kz : ℝ) :
    osEvenCoeff m kz = 0 := by simp [osEvenCoeff, Nat.not_odd_iff_even.mpr hm]

theorem osEvenCoeff_of_odd {m : ℕ} (hm : Odd m) (kz : ℝ) :
    osEvenCoeff m kz = osEvenNormConst (osRoot m kz) kz := by simp [osEvenCoeff, hm]

theorem osEvenCoeff_pos {m : ℕ} (hm : Odd m) {kz : ℝ} (hkz : 0 < kz) :
    0 < osEvenCoeff m kz := by
  rw [osEvenCoeff_of_odd hm]; exact osEvenNormConst_pos (osRoot_pos hm.pos hkz) kz

@[simp] theorem osOddCoeff_zero (kz : ℝ) : osOddCoeff 0 kz = 0 := by simp [osOddCoeff]

@[simp] theorem osOddCoeff_of_odd {m : ℕ} (hm : Odd m) (kz : ℝ) :
    osOddCoeff m kz = 0 := by simp [osOddCoeff, Nat.not_even_iff_odd.mpr hm]

theorem osOddCoeff_of_even {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m) (kz : ℝ) :
    osOddCoeff m kz = osOddNormConst (osRoot m kz) kz := by simp [osOddCoeff, hm2, hm]

theorem osOddCoeff_pos {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m) {kz : ℝ} (hkz : 0 < kz) :
    0 < osOddCoeff m kz := by
  rw [osOddCoeff_of_even hm2 hm]; exact osOddNormConst_pos (osRoot_pos (by omega) hkz) kz

/-- The 1-based Orr--Sommerfeld eigenfunction $\phi_m(y, k_z)$ on $[-1, 1]$. -/
def osMode (m : ℕ) (kz y : ℝ) : ℝ :=
  osEvenCoeff m kz *
      (Real.cos (osRoot m kz * y) - Real.cos (osRoot m kz) / Real.cosh kz * Real.cosh (kz * y)) +
    osOddCoeff m kz *
      (Real.sin (osRoot m kz * y) - Real.sin (osRoot m kz) / Real.sinh kz * Real.sinh (kz * y))

/-- Definitional unfolding of `osMode`. -/
lemma osMode_def (m : ℕ) (kz y : ℝ) :
    osMode m kz y =
      osEvenCoeff m kz * (Real.cos (osRoot m kz * y) -
        Real.cos (osRoot m kz) / Real.cosh kz * Real.cosh (kz * y)) +
      osOddCoeff m kz * (Real.sin (osRoot m kz * y) -
        Real.sin (osRoot m kz) / Real.sinh kz * Real.sinh (kz * y)) := rfl

@[simp] theorem osMode_zero (kz y : ℝ) : osMode 0 kz y = 0 := by simp [osMode]

theorem osMode_of_odd {m : ℕ} (hm : Odd m) (kz y : ℝ) :
    osMode m kz y =
      osEvenCoeff m kz * (Real.cos (osRoot m kz * y) -
        Real.cos (osRoot m kz) / Real.cosh kz * Real.cosh (kz * y)) := by simp [osMode, hm]

theorem osMode_of_even {m : ℕ} (hm : Even m) (kz y : ℝ) :
    osMode m kz y =
      osOddCoeff m kz * (Real.sin (osRoot m kz * y) -
        Real.sin (osRoot m kz) / Real.sinh kz * Real.sinh (kz * y)) := by simp [osMode, hm]

/-- Odd-indexed Orr--Sommerfeld eigenfunctions (`Odd m`) are even functions of $y$. -/
theorem osMode_even_of_odd {m : ℕ} (hm : Odd m) (kz : ℝ) : (osMode m kz).Even := fun y ↦ by
  simp only [osMode_of_odd hm, mul_neg, Real.cos_neg, Real.cosh_neg]

/-- Even-indexed Orr--Sommerfeld eigenfunctions (`Even m`) are odd functions of $y$. -/
theorem osMode_odd_of_even {m : ℕ} (hm : Even m) (kz : ℝ) : (osMode m kz).Odd := fun y ↦ by
  simp only [osMode_of_even hm, mul_neg, Real.sin_neg, Real.sinh_neg]; ring

/-- Every Orr--Sommerfeld eigenfunction `osMode m kz` is $C^\infty$ smooth on $\mathbb{R}$. -/
theorem contDiff_osMode (m : ℕ) (kz : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (osMode m kz) := by
  rw [show osMode m kz = fun y ↦
      osEvenCoeff m kz * (Real.cos (osRoot m kz * y) -
        Real.cos (osRoot m kz) / Real.cosh kz * Real.cosh (kz * y)) +
      osOddCoeff m kz * (Real.sin (osRoot m kz * y) -
        Real.sin (osRoot m kz) / Real.sinh kz * Real.sinh (kz * y)) from
    funext (osMode_def m kz)]
  exact (contDiff_const.mul
      (((contDiff_const.mul contDiff_id).cos).sub
        (contDiff_const.mul (contDiff_const.mul contDiff_id).cosh))).add
    (contDiff_const.mul
      (((contDiff_const.mul contDiff_id).sin).sub
        (contDiff_const.mul (contDiff_const.mul contDiff_id).sinh)))

/-- Homogeneous Dirichlet boundary condition $\phi_m(1, k_z) = 0$ for $k_z > 0$. -/
theorem osMode_one (m : ℕ) {kz : ℝ} (hkz : 0 < kz) : osMode m kz 1 = 0 := by
  have hch : Real.cosh kz ≠ 0 := (Real.cosh_pos kz).ne'
  have hsh : Real.sinh kz ≠ 0 := (Real.sinh_pos_iff.mpr hkz).ne'
  rw [osMode_def]; simp only [mul_one]
  rw [div_mul_cancel₀ _ hch, div_mul_cancel₀ _ hsh]; ring

/-- Homogeneous Dirichlet boundary condition $\phi_m(-1, k_z) = 0$ for $k_z > 0$. -/
theorem osMode_neg_one (m : ℕ) {kz : ℝ} (hkz : 0 < kz) : osMode m kz (-1) = 0 := by
  rcases Nat.even_or_odd m with hev | hod
  · rw [osMode_odd_of_even hev kz 1, osMode_one m hkz, neg_zero]
  · rw [osMode_even_of_odd hod kz 1, osMode_one m hkz]

private noncomputable def osModeDeriv (m : ℕ) (kz y : ℝ) : ℝ :=
  osEvenCoeff m kz *
      (-osRoot m kz * Real.sin (osRoot m kz * y) -
        kz * (Real.cos (osRoot m kz) / Real.cosh kz) * Real.sinh (kz * y)) +
    osOddCoeff m kz *
      (osRoot m kz * Real.cos (osRoot m kz * y) -
        kz * (Real.sin (osRoot m kz) / Real.sinh kz) * Real.cosh (kz * y))

/-- Pointwise `HasDerivAt` formula for `osMode m kz`. -/
theorem hasDerivAt_osMode (m : ℕ) (kz y : ℝ) :
    HasDerivAt (osMode m kz)
      (osEvenCoeff m kz *
          (-osRoot m kz * Real.sin (osRoot m kz * y) -
            kz * (Real.cos (osRoot m kz) / Real.cosh kz) * Real.sinh (kz * y)) +
        osOddCoeff m kz *
          (osRoot m kz * Real.cos (osRoot m kz * y) -
            kz * (Real.sin (osRoot m kz) / Real.sinh kz) * Real.cosh (kz * y))) y := by
  let p := osRoot m kz
  have h1 := ((hasDerivAt_cos_mul p y).fun_sub
    ((hasDerivAt_cosh_mul kz y).const_mul (Real.cos p / Real.cosh kz))).const_mul
    (osEvenCoeff m kz)
  have h2 := ((hasDerivAt_sin_mul p y).fun_sub
    ((hasDerivAt_sinh_mul kz y).const_mul (Real.sin p / Real.sinh kz))).const_mul
    (osOddCoeff m kz)
  rw [show osMode m kz = fun t ↦
      osEvenCoeff m kz *
          (Real.cos (p * t) - Real.cos p / Real.cosh kz * Real.cosh (kz * t)) +
        osOddCoeff m kz *
          (Real.sin (p * t) - Real.sin p / Real.sinh kz * Real.sinh (kz * t)) from
    funext (osMode_def m kz)]
  exact (h1.fun_add h2).congr_deriv (by dsimp only [p]; ring)

private lemma deriv_osMode_eq (m : ℕ) (kz y : ℝ) :
    deriv (osMode m kz) y = osModeDeriv m kz y :=
  (hasDerivAt_osMode m kz y).deriv

/-- Homogeneous Neumann boundary condition $\phi_m'(1, k_z) = 0$ for $k_z > 0$. -/
theorem deriv_osMode_one (m : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    deriv (osMode m kz) 1 = 0 := by
  rw [deriv_osMode_eq, osModeDeriv]
  rcases Nat.even_or_odd m with hev | hod
  · rw [osEvenCoeff_of_even hev, zero_mul, zero_add]
    rcases m with _ | m'
    · simp
    · have hm2 : 2 ≤ m' + 1 := by obtain ⟨k, hk⟩ := hev; omega
      rw [osRoot_of_even hm2 hev]
      have hsh : Real.sinh kz ≠ 0 := (Real.sinh_pos_iff.mpr hkz).ne'
      have heq := osOddRoot_eq ((m' + 1) / 2 - 1) hkz
      simp only [mul_one]
      have hsub : osOddRoot ((m' + 1) / 2 - 1) kz * Real.cos (osOddRoot ((m' + 1) / 2 - 1) kz) -
          kz * (Real.sin (osOddRoot ((m' + 1) / 2 - 1) kz) / Real.sinh kz) * Real.cosh kz = 0 := by
        field_simp [hsh]; rw [mul_zero]; exact heq
      rw [hsub, mul_zero]
  · rw [osOddCoeff_of_odd hod, zero_mul, add_zero, osRoot_of_odd hod]
    have hch : Real.cosh kz ≠ 0 := (Real.cosh_pos kz).ne'
    have heq := osEvenRoot_eq_mul_cosh (m / 2) hkz
    simp only [mul_one]
    have hsub : -osEvenRoot (m / 2) kz * Real.sin (osEvenRoot (m / 2) kz) -
        kz * (Real.cos (osEvenRoot (m / 2) kz) / Real.cosh kz) * Real.sinh kz = 0 := by
      field_simp [hch]; linarith
    rw [hsub, mul_zero]

/-- Homogeneous Neumann boundary condition $\phi_m'(-1, k_z) = 0$ for $k_z > 0$. -/
theorem deriv_osMode_neg_one (m : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    deriv (osMode m kz) (-1) = 0 := by
  have h1 : osModeDeriv m kz 1 = 0 := by rw [← deriv_osMode_eq, deriv_osMode_one m hkz]
  rw [deriv_osMode_eq]
  rcases Nat.even_or_odd m with hev | hod
  · have hsame : osModeDeriv m kz (-1) = osModeDeriv m kz 1 := by
      simp [osModeDeriv, osEvenCoeff_of_even hev, Real.cos_neg, Real.cosh_neg]
    linarith
  · have hopp : osModeDeriv m kz (-1) = -osModeDeriv m kz 1 := by
      simp [osModeDeriv, osOddCoeff_of_odd hod, Real.sin_neg, Real.sinh_neg]; ring
    linarith

/-- Every Orr--Sommerfeld mode belongs to the clamped Sobolev space $H^3(-1, 1; \mathbb{C}) \cap
H_0^2(-1, 1; \mathbb{C})$ for $k_z > 0$. -/
theorem isInH3ZeroInterval_ofReal_osMode (m : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    TauCeti.PDE.ChannelStokes.IsInH3ZeroInterval (fun y ↦ (osMode m kz y : ℂ)) := by
  let u : ℝ → ℂ := fun y ↦ (osMode m kz y : ℂ)
  have hu_h3 : TauCeti.PDE.ChannelStokes.IsInH3Interval u :=
    TauCeti.PDE.ChannelStokes.isInH3Interval_of_contDiff
      (Complex.ofRealCLM.contDiff.comp (contDiff_osMode m kz))
  have hdw (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hdy : deriv (osMode m kz) y = 0) :
      derivWithin u (Set.Icc (-1 : ℝ) 1) y = 0 := by
    have hd : HasDerivAt u ((deriv (osMode m kz) y : ℝ) : ℂ) y := by
      simpa only [u, Function.comp_def, Complex.ofRealCLM_apply,
          (hasDerivAt_osMode m kz y).deriv] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_osMode m kz y)
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) y hy),
      hdy, Complex.ofReal_zero]
  refine ⟨hu_h3, hu_h3.isInH2Interval, by simp [osMode_neg_one m hkz],
    by simp [osMode_one m hkz],
    hdw (-1) ⟨le_rfl, by norm_num⟩ (deriv_osMode_neg_one m hkz),
    hdw 1 ⟨by norm_num, le_rfl⟩ (deriv_osMode_one m hkz)⟩

private lemma deriv2_osMode_eq (m : ℕ) (kz y : ℝ) :
    deriv (deriv (osMode m kz)) y =
      osEvenCoeff m kz * (-(osRoot m kz ^ 2) * Real.cos (osRoot m kz * y) -
        kz ^ 2 * (Real.cos (osRoot m kz) / Real.cosh kz) * Real.cosh (kz * y)) +
      osOddCoeff m kz * (-(osRoot m kz ^ 2) * Real.sin (osRoot m kz * y) -
        kz ^ 2 * (Real.sin (osRoot m kz) / Real.sinh kz) * Real.sinh (kz * y)) := by
  rw [show deriv (osMode m kz) = osModeDeriv m kz from funext (deriv_osMode_eq m kz)]
  let p := osRoot m kz
  have h1 := (((hasDerivAt_sin_mul p y).const_mul (-p)).fun_sub
    ((hasDerivAt_sinh_mul kz y).const_mul (kz * (Real.cos p / Real.cosh kz)))).const_mul
    (osEvenCoeff m kz)
  have h2 := (((hasDerivAt_cos_mul p y).const_mul p).fun_sub
    ((hasDerivAt_cosh_mul kz y).const_mul (kz * (Real.sin p / Real.sinh kz)))).const_mul
    (osOddCoeff m kz)
  rw [show osModeDeriv m kz = fun t ↦
      osEvenCoeff m kz * (-p * Real.sin (p * t) -
          kz * (Real.cos p / Real.cosh kz) * Real.sinh (kz * t)) +
        osOddCoeff m kz * (p * Real.cos (p * t) -
          kz * (Real.sin p / Real.sinh kz) * Real.cosh (kz * t)) from
    funext fun t ↦ by simp only [osModeDeriv, p]]
  exact (h1.fun_add h2).congr_deriv (by ring) |>.deriv

/-- Action of the streamwise-constant Laplacian $\Delta = \partial_{yy} - k_z^2$ on `osMode m kz`:
the hyperbolic terms annihilate and $(\partial_{yy} - k_z^2)\phi_m = \lambda_m(A_m\cos(p_m y) +
B_m\sin(p_m y))$. -/
theorem osMode_laplacian_eq (m : ℕ) (kz y : ℝ) :
    deriv (deriv (osMode m kz)) y - kz ^ 2 * osMode m kz y =
      osEigenvalue m kz *
        (osEvenCoeff m kz * Real.cos (osRoot m kz * y) +
          osOddCoeff m kz * Real.sin (osRoot m kz * y)) := by
  rw [deriv2_osMode_eq, osMode_def, osEigenvalue_def]; ring

private lemma deriv2_trig_combo (c A B p y : ℝ) :
    deriv (deriv (fun t ↦ c * (A * Real.cos (p * t) + B * Real.sin (p * t)))) y =
      c * (-p ^ 2 * (A * Real.cos (p * y) + B * Real.sin (p * y))) := by
  have hd1 : ∀ t, HasDerivAt (fun s ↦ c * (A * Real.cos (p * s) + B * Real.sin (p * s)))
      (c * (A * (-p * Real.sin (p * t)) + B * (p * Real.cos (p * t)))) t := fun t ↦
    (((hasDerivAt_cos_mul p t).const_mul A).fun_add
      ((hasDerivAt_sin_mul p t).const_mul B)).const_mul c |>.congr_deriv (by ring)
  rw [show deriv (fun t ↦ c * (A * Real.cos (p * t) + B * Real.sin (p * t))) =
      fun t ↦ c * (A * (-p * Real.sin (p * t)) + B * (p * Real.cos (p * t))) from
    funext fun t ↦ (hd1 t).deriv]
  have hd2 := ((((hasDerivAt_sin_mul p y).const_mul (-p)).const_mul A).fun_add
    (((hasDerivAt_cos_mul p y).const_mul p).const_mul B)).const_mul c
  exact (hd2.congr_deriv (by ring)).deriv

/-- Strong Orr--Sommerfeld eigenvalue PDE:
$(\partial_{yy} - k_z^2)^2 \phi_m(y, k_z) = \lambda_m(k_z) (\partial_{yy} - k_z^2) \phi_m$. -/
theorem osMode_eigen_eq (m : ℕ) (kz y : ℝ) :
    deriv (deriv (fun t ↦ deriv (deriv (osMode m kz)) t - kz ^ 2 * osMode m kz t)) y -
        kz ^ 2 * (deriv (deriv (osMode m kz)) y - kz ^ 2 * osMode m kz y) =
      osEigenvalue m kz * (deriv (deriv (osMode m kz)) y - kz ^ 2 * osMode m kz y) := by
  rw [show (fun t ↦ deriv (deriv (osMode m kz)) t - kz ^ 2 * osMode m kz t) =
      fun t ↦ osEigenvalue m kz * (osEvenCoeff m kz * Real.cos (osRoot m kz * t) +
        osOddCoeff m kz * Real.sin (osRoot m kz * t)) from funext (osMode_laplacian_eq m kz)]
  rw [deriv2_trig_combo, osMode_laplacian_eq, osEigenvalue_def]; ring

private lemma integral_mul_deriv2_eq_neg {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hu_neg : u (-1) = 0) (hu_pos : u 1 = 0) :
    ∫ y in (-1 : ℝ)..1, u y * deriv (deriv v) y =
      -∫ y in (-1 : ℝ)..1, deriv u y * deriv v y := by
  have hu_d : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt u (deriv u y) y :=
    fun y _ ↦ ((hu.differentiable (by simp)) y).hasDerivAt
  have hv_d : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (deriv v) (deriv (deriv v) y) y :=
    fun y _ ↦ (hv.differentiable_deriv_two y).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d
    ((hu.continuous_deriv (by simp)).intervalIntegrable _ _)
    (((hv.deriv' (n := 1)).continuous_deriv (by simp)).intervalIntegrable _ _)
  rw [hu_pos, hu_neg, zero_mul, zero_mul, sub_zero] at hibp
  linarith

/-- Integration-by-parts identity equating the $H_0^1$-energy pairing
$\int_{-1}^1 (\phi_m'\phi_n' + k_z^2\phi_m\phi_n)\,dy$ with
$-\int_{-1}^1 \phi_m (\partial_{yy} - k_z^2)\phi_n\,dy$ for $k_z > 0$. -/
theorem integral_osMode_energy_eq_neg_integral_mul_laplacian (m n : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    ∫ y in (-1 : ℝ)..1,
        (deriv (osMode m kz) y * deriv (osMode n kz) y +
          kz ^ 2 * (osMode m kz y * osMode n kz y)) =
      -∫ y in (-1 : ℝ)..1,
        osMode m kz y * (deriv (deriv (osMode n kz)) y - kz ^ 2 * osMode n kz y) := by
  have hm_cd1 : ContDiff ℝ 1 (osMode m kz) := contDiff_osMode m kz
  have hm_cd2 : ContDiff ℝ 2 (osMode m kz) := contDiff_osMode m kz
  have hn_cd2 : ContDiff ℝ 2 (osMode n kz) := contDiff_osMode n kz
  have hn_cd3 : ContDiff ℝ 3 (osMode n kz) := contDiff_osMode n kz
  have hibp := integral_mul_deriv2_eq_neg hm_cd1 hn_cd2
    (osMode_neg_one m hkz) (osMode_one m hkz)
  have hint1 : IntervalIntegrable (fun y ↦ deriv (osMode m kz) y * deriv (osMode n kz) y)
      volume (-1) 1 :=
    ((hm_cd2.continuous_deriv (by norm_num)).mul
      (hn_cd3.continuous_deriv (by norm_num))).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable (fun y ↦ kz ^ 2 * (osMode m kz y * osMode n kz y))
      volume (-1) 1 :=
    (continuous_const.mul (hm_cd2.continuous.mul hn_cd3.continuous)).intervalIntegrable (-1) 1
  have hint3 : IntervalIntegrable (fun y ↦ osMode m kz y * deriv (deriv (osMode n kz)) y)
      volume (-1) 1 :=
    (hm_cd2.continuous.mul
      (((hn_cd3.deriv' (n := 2))).continuous_deriv (by norm_num))).intervalIntegrable (-1) 1
  have hint4 : IntervalIntegrable (fun y ↦ osMode m kz y * (kz ^ 2 * osMode n kz y))
      volume (-1) 1 :=
    (hm_cd2.continuous.mul (continuous_const.mul hn_cd3.continuous)).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_add hint1 hint2]
  rw [show (fun y ↦ osMode m kz y * (deriv (deriv (osMode n kz)) y - kz ^ 2 * osMode n kz y)) =
      fun y ↦ osMode m kz y * deriv (deriv (osMode n kz)) y -
        osMode m kz y * (kz ^ 2 * osMode n kz y) from funext fun y ↦ by ring,
    intervalIntegral.integral_sub hint3 hint4, neg_sub, hibp]
  have heq2 : ∫ y in (-1 : ℝ)..1, kz ^ 2 * (osMode m kz y * osMode n kz y) =
      ∫ y in (-1 : ℝ)..1, osMode m kz y * (kz ^ 2 * osMode n kz y) :=
    intervalIntegral.integral_congr fun y _ ↦ by ring
  linarith

private lemma integral_cos_sq_on_unit {p : ℝ} (hp : p ≠ 0) :
    ∫ y in (-1 : ℝ)..1, Real.cos (p * y) ^ 2 = 1 + Real.sin (2 * p) / (2 * p) := by
  let F : ℝ → ℝ := fun y ↦ y / 2 + Real.sin (2 * p * y) / (4 * p)
  have hF : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (Real.cos (p * y) ^ 2) y := fun y _ ↦ by
    have h := ((hasDerivAt_id' y).div_const 2).fun_add
      ((hasDerivAt_sin_mul (2 * p) y).div_const (4 * p))
    refine h.congr_deriv ?_
    rw [show 2 * p * y = 2 * (p * y) by ring, Real.cos_two_mul]
    field_simp [hp]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun y ↦ Real.cos (p * y) ^ 2).intervalIntegrable (-1) 1)]
  simp only [F, mul_one, mul_neg, Real.sin_neg]; ring

private lemma integral_sin_sq_on_unit {p : ℝ} (hp : p ≠ 0) :
    ∫ y in (-1 : ℝ)..1, Real.sin (p * y) ^ 2 = 1 - Real.sin (2 * p) / (2 * p) := by
  let F : ℝ → ℝ := fun y ↦ y / 2 - Real.sin (2 * p * y) / (4 * p)
  have hF : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (Real.sin (p * y) ^ 2) y := fun y _ ↦ by
    have h := ((hasDerivAt_id' y).div_const 2).fun_sub
      ((hasDerivAt_sin_mul (2 * p) y).div_const (4 * p))
    refine h.congr_deriv ?_
    rw [show 2 * p * y = 2 * (p * y) by ring, Real.cos_two_mul', Real.cos_sq']
    field_simp [hp]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun y ↦ Real.sin (p * y) ^ 2).intervalIntegrable (-1) 1)]
  simp only [F, mul_one, mul_neg, Real.sin_neg]; ring

private lemma integral_cos_mul_cosh_on_unit {p kz : ℝ} (hp : p ≠ 0) :
    ∫ y in (-1 : ℝ)..1, Real.cos (p * y) * Real.cosh (kz * y) =
      2 * (p * Real.sin p * Real.cosh kz + kz * Real.cos p * Real.sinh kz) / (p ^ 2 + kz ^ 2) := by
  have hden : p ^ 2 + kz ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun y ↦
    (p * Real.sin (p * y) * Real.cosh (kz * y) +
      kz * Real.cos (p * y) * Real.sinh (kz * y)) / (p ^ 2 + kz ^ 2)
  have hF : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (Real.cos (p * y) * Real.cosh (kz * y)) y := fun y _ ↦ by
    have h1 := (((hasDerivAt_sin_mul p y).const_mul p).fun_mul (hasDerivAt_cosh_mul kz y)).fun_add
      (((hasDerivAt_cos_mul p y).const_mul kz).fun_mul (hasDerivAt_sinh_mul kz y))
    refine (h1.div_const (p ^ 2 + kz ^ 2)).congr_deriv ?_
    field_simp [hden]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun y ↦ Real.cos (p * y) * Real.cosh (kz * y)).intervalIntegrable
      (-1) 1)]
  simp only [F, mul_one, mul_neg, Real.sin_neg, Real.cosh_neg, Real.cos_neg, Real.sinh_neg]; ring

private lemma integral_sin_mul_sinh_on_unit {p kz : ℝ} (hp : p ≠ 0) :
    ∫ y in (-1 : ℝ)..1, Real.sin (p * y) * Real.sinh (kz * y) =
      2 * (-p * Real.cos p * Real.sinh kz + kz * Real.sin p * Real.cosh kz) /
        (p ^ 2 + kz ^ 2) := by
  have hden : p ^ 2 + kz ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun y ↦
    (-p * Real.cos (p * y) * Real.sinh (kz * y) +
      kz * Real.sin (p * y) * Real.cosh (kz * y)) / (p ^ 2 + kz ^ 2)
  have hF : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (Real.sin (p * y) * Real.sinh (kz * y)) y := fun y _ ↦ by
    have h1 :=
      (((hasDerivAt_cos_mul p y).const_mul (-p)).fun_mul (hasDerivAt_sinh_mul kz y)).fun_add
        (((hasDerivAt_sin_mul p y).const_mul kz).fun_mul (hasDerivAt_cosh_mul kz y))
    refine (h1.div_const (p ^ 2 + kz ^ 2)).congr_deriv ?_
    field_simp [hden]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun y ↦ Real.sin (p * y) * Real.sinh (kz * y)).intervalIntegrable
      (-1) 1)]
  simp only [F, mul_one, mul_neg, Real.cos_neg, Real.sinh_neg, Real.sin_neg, Real.cosh_neg]; ring

private lemma osMode_energy_self {m : ℕ} (hm : 1 ≤ m) {kz : ℝ} (hkz : 0 < kz) :
    -∫ y in (-1 : ℝ)..1,
        osMode m kz y * (deriv (deriv (osMode m kz)) y - kz ^ 2 * osMode m kz y) = 1 := by
  have hp_pos : 0 < osRoot m kz := osRoot_pos hm hkz
  set p := osRoot m kz
  rcases Nat.even_or_odd m with hev | hod
  · have hm2 : 2 ≤ m := by obtain ⟨k, rfl⟩ := hev; omega
    have hinter : ∀ y, osMode m kz y * (deriv (deriv (osMode m kz)) y - kz ^ 2 * osMode m kz y) =
        -(osOddNormConst p kz ^ 2 * (p ^ 2 + kz ^ 2)) *
          (Real.sin (p * y) ^ 2 -
            Real.sin p / Real.sinh kz * (Real.sin (p * y) * Real.sinh (kz * y))) := fun y ↦ by
      rw [osMode_laplacian_eq, osMode_of_even hev, osEvenCoeff_of_even hev,
        osOddCoeff_of_even hm2 hev, osEigenvalue_def]
      simp only [zero_mul, zero_add]
      ring
    have hint1 : IntervalIntegrable (fun y ↦ Real.sin (p * y) ^ 2) volume (-1) 1 :=
      (by fun_prop : Continuous fun y ↦ Real.sin (p * y) ^ 2).intervalIntegrable (-1) 1
    have hint2 : IntervalIntegrable
        (fun y ↦ Real.sin p / Real.sinh kz * (Real.sin (p * y) * Real.sinh (kz * y)))
        volume (-1) 1 :=
      (by fun_prop : Continuous fun y ↦
        Real.sin p / Real.sinh kz * (Real.sin (p * y) * Real.sinh (kz * y))).intervalIntegrable
        (-1) 1
    simp_rw [hinter]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul (Real.sin p / Real.sinh kz),
      integral_sin_sq_on_unit hp_pos.ne', integral_sin_mul_sinh_on_unit hp_pos.ne']
    have heq0 : -p * Real.cos p * Real.sinh kz + kz * Real.sin p * Real.cosh kz = 0 := by
      have h := osOddRoot_eq (m / 2 - 1) hkz
      rw [← osRoot_of_even hm2 hev kz] at h; linarith
    rw [heq0, mul_zero, zero_div, mul_zero, sub_zero]
    have hD1 : p ^ 2 + kz ^ 2 ≠ 0 := by positivity
    have hD2 : 1 - Real.sin (2 * p) / (2 * p) ≠ 0 := (one_sub_sin_div_pos hp_pos).ne'
    rw [show -(-(osOddNormConst p kz ^ 2 * (p ^ 2 + kz ^ 2)) *
          (1 - Real.sin (2 * p) / (2 * p))) =
        osOddNormConst p kz ^ 2 * ((p ^ 2 + kz ^ 2) * (1 - Real.sin (2 * p) / (2 * p))) by ring,
      osOddNormConst_sq hp_pos]
    exact inv_mul_cancel₀ (mul_ne_zero hD1 hD2)
  · have hinter : ∀ y, osMode m kz y * (deriv (deriv (osMode m kz)) y - kz ^ 2 * osMode m kz y) =
        -(osEvenNormConst p kz ^ 2 * (p ^ 2 + kz ^ 2)) *
          (Real.cos (p * y) ^ 2 -
            Real.cos p / Real.cosh kz * (Real.cos (p * y) * Real.cosh (kz * y))) := fun y ↦ by
      rw [osMode_laplacian_eq, osMode_of_odd hod, osOddCoeff_of_odd hod,
        osEvenCoeff_of_odd hod, osEigenvalue_def]
      simp only [zero_mul, add_zero]
      ring
    have hint1 : IntervalIntegrable (fun y ↦ Real.cos (p * y) ^ 2) volume (-1) 1 :=
      (by fun_prop : Continuous fun y ↦ Real.cos (p * y) ^ 2).intervalIntegrable (-1) 1
    have hint2 : IntervalIntegrable
        (fun y ↦ Real.cos p / Real.cosh kz * (Real.cos (p * y) * Real.cosh (kz * y)))
        volume (-1) 1 :=
      (by fun_prop : Continuous fun y ↦
        Real.cos p / Real.cosh kz * (Real.cos (p * y) * Real.cosh (kz * y))).intervalIntegrable
        (-1) 1
    simp_rw [hinter]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul (Real.cos p / Real.cosh kz),
      integral_cos_sq_on_unit hp_pos.ne', integral_cos_mul_cosh_on_unit hp_pos.ne']
    have heq0 : p * Real.sin p * Real.cosh kz + kz * Real.cos p * Real.sinh kz = 0 := by
      have h := osEvenRoot_eq_mul_cosh (m / 2) hkz
      rwa [← osRoot_of_odd hod kz] at h
    rw [heq0, mul_zero, zero_div, mul_zero, sub_zero]
    have hD1 : p ^ 2 + kz ^ 2 ≠ 0 := by positivity
    have hD2 : 1 + Real.sin (2 * p) / (2 * p) ≠ 0 := (one_add_sin_div_pos hp_pos).ne'
    rw [show -(-(osEvenNormConst p kz ^ 2 * (p ^ 2 + kz ^ 2)) *
          (1 + Real.sin (2 * p) / (2 * p))) =
        osEvenNormConst p kz ^ 2 * ((p ^ 2 + kz ^ 2) * (1 + Real.sin (2 * p) / (2 * p))) by ring,
      osEvenNormConst_sq hp_pos]
    exact inv_mul_cancel₀ (mul_ne_zero hD1 hD2)

private lemma integral_osMode_mul_biharmonic_symm (m n : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    ∫ y in (-1 : ℝ)..1,
        osMode m kz y *
          (deriv (deriv (fun t ↦ deriv (deriv (osMode n kz)) t - kz ^ 2 * osMode n kz t)) y -
            kz ^ 2 * (deriv (deriv (osMode n kz)) y - kz ^ 2 * osMode n kz y)) =
      ∫ y in (-1 : ℝ)..1,
        (deriv (deriv (osMode m kz)) y - kz ^ 2 * osMode m kz y) *
          (deriv (deriv (osMode n kz)) y - kz ^ 2 * osMode n kz y) := by
  let Lm : ℝ → ℝ := fun y ↦ deriv (deriv (osMode m kz)) y - kz ^ 2 * osMode m kz y
  let Ln : ℝ → ℝ := fun y ↦ deriv (deriv (osMode n kz)) y - kz ^ 2 * osMode n kz y
  have hLn_cd : ContDiff ℝ 2 Ln := by
    rw [show Ln = fun t ↦ osEigenvalue n kz *
        (osEvenCoeff n kz * Real.cos (osRoot n kz * t) +
          osOddCoeff n kz * Real.sin (osRoot n kz * t)) from funext (osMode_laplacian_eq n kz)]
    exact contDiff_const.mul
      ((contDiff_const.mul (contDiff_const.mul contDiff_id).cos).add
        (contDiff_const.mul (contDiff_const.mul contDiff_id).sin))
  have hm_cd1 : ContDiff ℝ 1 (osMode m kz) := contDiff_osMode m kz
  have hm_cd2 : ContDiff ℝ 2 (osMode m kz) := contDiff_osMode m kz
  have hm_cd3 : ContDiff ℝ 3 (osMode m kz) := contDiff_osMode m kz
  have hibp1 := integral_mul_deriv2_eq_neg hm_cd1 hLn_cd
    (osMode_neg_one m hkz) (osMode_one m hkz)
  have hibp2 : ∫ y in (-1 : ℝ)..1, deriv (osMode m kz) y * deriv Ln y =
      -∫ y in (-1 : ℝ)..1, deriv (deriv (osMode m kz)) y * Ln y := by
    have hu_d : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (deriv (osMode m kz)) (deriv (deriv (osMode m kz)) y) y :=
      fun y _ ↦ (hm_cd2.differentiable_deriv_two y).hasDerivAt
    have hv_d : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt Ln (deriv Ln y) y :=
      fun y _ ↦ ((hLn_cd.differentiable (by norm_num)) y).hasDerivAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d
      (((hm_cd3.deriv' (n := 2)).continuous_deriv (by norm_num)).intervalIntegrable _ _)
      ((hLn_cd.continuous_deriv (by norm_num)).intervalIntegrable _ _)
    rw [deriv_osMode_one m hkz, deriv_osMode_neg_one m hkz, zero_mul, zero_mul, sub_zero] at hibp
    linarith
  have hint_a : IntervalIntegrable (fun y ↦ osMode m kz y * deriv (deriv Ln) y) volume (-1) 1 :=
    (hm_cd3.continuous.mul
      ((hLn_cd.deriv' (n := 1)).continuous_deriv (by norm_num))).intervalIntegrable (-1) 1
  have hint_b : IntervalIntegrable (fun y ↦ osMode m kz y * (kz ^ 2 * Ln y)) volume (-1) 1 :=
    (hm_cd3.continuous.mul (continuous_const.mul hLn_cd.continuous)).intervalIntegrable (-1) 1
  have hint_c : IntervalIntegrable (fun y ↦ deriv (deriv (osMode m kz)) y * Ln y) volume (-1) 1 :=
    (((hm_cd3.deriv' (n := 2)).continuous_deriv (by norm_num)).mul
      hLn_cd.continuous).intervalIntegrable (-1) 1
  have hint_d : IntervalIntegrable (fun y ↦ kz ^ 2 * osMode m kz y * Ln y) volume (-1) 1 :=
    ((continuous_const.mul hm_cd3.continuous).mul hLn_cd.continuous).intervalIntegrable (-1) 1
  change ∫ y in (-1 : ℝ)..1, osMode m kz y * (deriv (deriv Ln) y - kz ^ 2 * Ln y) =
    ∫ y in (-1 : ℝ)..1, Lm y * Ln y
  rw [show (fun y ↦ osMode m kz y * (deriv (deriv Ln) y - kz ^ 2 * Ln y)) =
      fun y ↦ osMode m kz y * deriv (deriv Ln) y - osMode m kz y * (kz ^ 2 * Ln y) from
    funext fun y ↦ by ring,
    show (fun y ↦ Lm y * Ln y) =
      fun y ↦ deriv (deriv (osMode m kz)) y * Ln y - kz ^ 2 * osMode m kz y * Ln y from
    funext fun y ↦ by dsimp [Lm]; ring,
    intervalIntegral.integral_sub hint_a hint_b, intervalIntegral.integral_sub hint_c hint_d]
  have h1 : ∫ y in (-1 : ℝ)..1, osMode m kz y * deriv (deriv Ln) y =
      ∫ y in (-1 : ℝ)..1, deriv (deriv (osMode m kz)) y * Ln y := by linarith
  have h2 : ∫ y in (-1 : ℝ)..1, osMode m kz y * (kz ^ 2 * Ln y) =
      ∫ y in (-1 : ℝ)..1, kz ^ 2 * osMode m kz y * Ln y :=
    intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [h1, h2]

/-- $H_0^1$-energy orthonormality of the 1-based Orr--Sommerfeld eigenfunctions:
$\int_{-1}^1 (\phi_m'\phi_n' + k_z^2\phi_m\phi_n)\,dy = \delta_{mn}$ for $m, n \ge 1$ and
$k_z > 0$. -/
theorem integral_osMode_energy_eq_ite {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {kz : ℝ} (hkz : 0 < kz) :
    ∫ y in (-1 : ℝ)..1,
        (deriv (osMode m kz) y * deriv (osMode n kz) y +
          kz ^ 2 * (osMode m kz y * osMode n kz y)) =
      if m = n then 1 else 0 := by
  rw [integral_osMode_energy_eq_neg_integral_mul_laplacian m n hkz]
  split_ifs with hmn
  · subst hmn; exact osMode_energy_self hm hkz
  · have hsym := integral_osMode_mul_biharmonic_symm m n hkz
    have hsym' := integral_osMode_mul_biharmonic_symm n m hkz
    have hcomm : ∫ y in (-1 : ℝ)..1,
          (deriv (deriv (osMode m kz)) y - kz ^ 2 * osMode m kz y) *
            (deriv (deriv (osMode n kz)) y - kz ^ 2 * osMode n kz y) =
        ∫ y in (-1 : ℝ)..1,
          (deriv (deriv (osMode n kz)) y - kz ^ 2 * osMode n kz y) *
            (deriv (deriv (osMode m kz)) y - kz ^ 2 * osMode m kz y) :=
      intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    have hpde (a b : ℕ) : ∀ y, osMode a kz y *
        (deriv (deriv (fun t ↦ deriv (deriv (osMode b kz)) t - kz ^ 2 * osMode b kz t)) y -
          kz ^ 2 * (deriv (deriv (osMode b kz)) y - kz ^ 2 * osMode b kz y)) =
        osEigenvalue b kz * (osMode a kz y *
          (deriv (deriv (osMode b kz)) y - kz ^ 2 * osMode b kz y)) := fun y ↦ by
      rw [osMode_eigen_eq]; ring
    simp_rw [hpde m n] at hsym
    simp_rw [hpde n m] at hsym'
    rw [intervalIntegral.integral_const_mul] at hsym hsym'
    have hinner : ∫ y in (-1 : ℝ)..1,
          osMode m kz y * (deriv (deriv (osMode n kz)) y - kz ^ 2 * osMode n kz y) =
        ∫ y in (-1 : ℝ)..1,
          osMode n kz y * (deriv (deriv (osMode m kz)) y - kz ^ 2 * osMode m kz y) := by
      have hE1 := integral_osMode_energy_eq_neg_integral_mul_laplacian m n hkz
      have hE2 := integral_osMode_energy_eq_neg_integral_mul_laplacian n m hkz
      have hEc : ∫ y in (-1 : ℝ)..1,
            (deriv (osMode m kz) y * deriv (osMode n kz) y +
              kz ^ 2 * (osMode m kz y * osMode n kz y)) =
          ∫ y in (-1 : ℝ)..1,
            (deriv (osMode n kz) y * deriv (osMode m kz) y +
              kz ^ 2 * (osMode n kz y * osMode m kz y)) :=
        intervalIntegral.integral_congr fun y _ ↦ by ring
      linarith
    have hmul0 : (osEigenvalue n kz - osEigenvalue m kz) *
        (∫ y in (-1 : ℝ)..1,
          osMode m kz y * (deriv (deriv (osMode n kz)) y - kz ^ 2 * osMode n kz y)) = 0 := by
      calc (osEigenvalue n kz - osEigenvalue m kz) *
            (∫ y in (-1 : ℝ)..1,
              osMode m kz y * (deriv (deriv (osMode n kz)) y - kz ^ 2 * osMode n kz y))
          = osEigenvalue n kz * (∫ y in (-1 : ℝ)..1,
              osMode m kz y * (deriv (deriv (osMode n kz)) y - kz ^ 2 * osMode n kz y)) -
            osEigenvalue m kz * (∫ y in (-1 : ℝ)..1,
              osMode n kz y * (deriv (deriv (osMode m kz)) y - kz ^ 2 * osMode m kz y)) := by
            rw [hinner]; ring
        _ = 0 := by rw [hsym, hsym', hcomm, sub_self]
    have h0 := (mul_eq_zero.mp hmul0).resolve_left
      (sub_ne_zero.mpr (osEigenvalue_ne_of_ne hn hm (Ne.symm hmn) hkz))
    linarith

/-- Laplacian-pairing formulation of Orr--Sommerfeld orthonormality:
$-\int_{-1}^1 \phi_m(y, k_z) (\partial_{yy} - k_z^2)\phi_n(y, k_z)\,dy = \delta_{mn}$. -/
theorem neg_integral_osMode_mul_laplacian_eq_ite {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {kz : ℝ} (hkz : 0 < kz) :
    -∫ y in (-1 : ℝ)..1,
        osMode m kz y * (deriv (deriv (osMode n kz)) y - kz ^ 2 * osMode n kz y) =
      if m = n then 1 else 0 := by
  rw [← integral_osMode_energy_eq_neg_integral_mul_laplacian m n hkz]
  exact integral_osMode_energy_eq_ite hm hn hkz

end Papers.arxiv_2602_09137
