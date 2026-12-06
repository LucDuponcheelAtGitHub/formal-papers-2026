module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Kumar Jha, R. Thangadurai, "On
   Lehmer's Problem", arXiv:2610.33631, https://arxiv.org/abs/2610.33631. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.FieldTheory.Separable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2610_33631.Defs

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Blaschke Arguments, Root Distribution, Cyclotomic Divisibility, and Annular Cutoffs

This module formalizes the Blaschke-factor argument and winding-number lemma, the complete complex
root distribution of the single-residue polynomial family $P_{N, A}$, the cyclotomic divisibility
obstruction $1 - \xi \notin c \mathcal{O}_K$ for nontrivial roots of unity when $c \ge 3$, and the
piecewise radial annular cutoff function from Section 2 of Piyush Kumar Jha and R. Thangadurai,
"On Lehmer's Problem" (`arXiv:2610.33631v1`), proved entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_33631.blaschkeFactor_ofReal`,
  `Papers.arxiv_2610_33631.norm_blaschkeFactor_ofReal_eq_one`,
  `Papers.arxiv_2610_33631.blaschkeArg`, `Papers.arxiv_2610_33631.hasDerivAt_blaschkeArg`,
  `Papers.arxiv_2610_33631.exp_I_mul_blaschkeArg`, `Papers.arxiv_2610_33631.blaschkeArg_two_pi`,
  `Papers.arxiv_2610_33631.blaschke_continuous_arg_deriv_and_winding`:
  specialization of `Complex.blaschkeFactor` to real centers $u \in (-1, 1)$, its canonical
  continuous argument $\beta_u(t) = \int_0^t \frac{1 - u^2}{1 - 2 u \cos s + u^2} \, ds$, and the
  derivative and $2 \pi$ winding identity for any continuous lift $b_u(e^{i t}) = e^{i \theta(t)}$.
* `Papers.arxiv_2610_33631.natDegree_singleClassFamilyPoly`,
  `Papers.arxiv_2610_33631.monic_singleClassFamilyPoly`,
  `Papers.arxiv_2610_33631.isReciprocal_singleClassFamilyPoly`,
  `Papers.arxiv_2610_33631.strictMonoOn_blaschkePhaseDiff`,
  `Papers.arxiv_2610_33631.singleClassFamilyPoly_root_distribution`:
  degree, monicity, reciprocal symmetry, and exact root distribution of $P_{N, A}$ ($N \ge 2$ even,
  $A \ge 4$): separability over $\mathbb{C}$, $N - 2$ roots on the unit circle, and $2$ real
  negative reciprocal roots $\rho < -(A - 1) < -1$ and $\rho^{-1} \in (-(A - 1)^{-1}, 0)$ with
  $M(P_{N, A}) = -\rho$.
* `Papers.arxiv_2610_33631.eq_one_of_rootOfUnity_sub_one_mem_ideal`,
  `Papers.arxiv_2610_33631.eq_one_of_rootOfUnity_sub_one_dvd_ringOfIntegers`:
  if $\xi \in \mathcal{O}_K$ is a root of unity in a number field $K$ and
  $1 - \xi \in c \mathcal{O}_K$ for an integer $c \ge 3$, then $\xi = 1$.
* `Papers.arxiv_2610_33631.annularCutoff`,
  `Papers.arxiv_2610_33631.proposition_annularCutoff`:
  the piecewise radial continuous compactly supported cutoff function adapted to an annulus
  $\{\rho_1 \le |z| \le \rho_2\} \subset \{\rho_0 < |z| < \rho_3\}$.

## Source correspondence

* `Piyush-Thanga-corrected.tex`, Lemma 2.3 (lines 303–317):
  `blaschkeFactor_ofReal`, `norm_blaschkeFactor_ofReal_eq_one`, `blaschkeArg`,
  `hasDerivAt_blaschkeArg`, `exp_I_mul_blaschkeArg`, `blaschkeArg_two_pi`,
  `blaschke_continuous_arg_deriv_and_winding`.
* `Piyush-Thanga-corrected.tex`, Proposition 2.1 (lines 344–390):
  `singleClassFamilyPoly_root_distribution`.
* `Piyush-Thanga-corrected.tex`, Lemma 2.4 (lines 394–436):
  `eq_one_of_rootOfUnity_sub_one_mem_ideal`,
  `eq_one_of_rootOfUnity_sub_one_dvd_ringOfIntegers`.
* `Piyush-Thanga-corrected.tex`, Proposition 2.2 (lines 511–522):
  `annularCutoff`, `proposition_annularCutoff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_33631

open MeasureTheory NumberField Polynomial

/-! ### Part 1: Blaschke continuous argument, derivative, and winding number -/

/-- For a real center $u \in \mathbb{R}$, the Blaschke factor $b_u(z)$ simplifies to
$(z - u) / (1 - u z)$. -/
@[simp]
theorem blaschkeFactor_ofReal (u : ℝ) (z : ℂ) :
    Complex.blaschkeFactor (u : ℂ) z = (z - u) / (1 - u * z) := by
  rw [Complex.blaschkeFactor_def, Complex.conj_ofReal]

/-- For a real parameter $u$ with $|u| < 1$ and any $z \in \mathbb{C}$ with $|z| = 1$, we have
$|b_u(z)| = 1$. -/
theorem norm_blaschkeFactor_ofReal_eq_one {u : ℝ} (hu : |u| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖Complex.blaschkeFactor (u : ℂ) z‖ = 1 := by
  refine Complex.norm_blaschkeFactor_eq_one ?_ (mem_sphere_zero_iff_norm.mpr hz)
  rwa [Complex.norm_real, Real.norm_eq_abs]

/-- The canonical continuous argument $\theta_u(t)$ of $b_u(e^{i t})$ normalized by
$\theta_u(0) = 0$:
$$\theta_u(t) = \int_0^t \frac{1 - u^2}{1 - 2 u \cos s + u^2} \, ds.$$ -/
noncomputable def blaschkeArg (u : ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0)..t, (1 - u ^ 2) / (1 - 2 * u * Real.cos s + u ^ 2)

/-- Unfolding equation for `blaschkeArg`. -/
theorem blaschkeArg_def (u : ℝ) (t : ℝ) :
    blaschkeArg u t = ∫ s in (0)..t, (1 - u ^ 2) / (1 - 2 * u * Real.cos s + u ^ 2) := by
  rfl

/-- At $t = 0$, the normalized Blaschke argument vanishes: $\theta_u(0) = 0$. -/
@[simp]
theorem blaschkeArg_zero (u : ℝ) : blaschkeArg u 0 = 0 := by
  simp [blaschkeArg]

private lemma sq_sub_le_blaschkeDenom (u s : ℝ) :
    (1 - |u|) ^ 2 ≤ 1 - 2 * u * Real.cos s + u ^ 2 := by
  have hcos : u * Real.cos s ≤ |u| := by
    calc
      u * Real.cos s ≤ |u * Real.cos s| := le_abs_self _
      _ = |u| * |Real.cos s| := abs_mul u (Real.cos s)
      _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one s) (abs_nonneg u)
      _ = |u| := mul_one _
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  nlinarith

private lemma blaschkeDenom_pos {u : ℝ} (hu : |u| < 1) (s : ℝ) :
    0 < 1 - 2 * u * Real.cos s + u ^ 2 :=
  lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hu)) (sq_sub_le_blaschkeDenom u s)

private lemma continuous_blaschkeIntegrand {u : ℝ} (hu : |u| < 1) :
    Continuous fun s : ℝ ↦ (1 - u ^ 2) / (1 - 2 * u * Real.cos s + u ^ 2) := by
  refine continuous_const.div ?_ fun s ↦ (blaschkeDenom_pos hu s).ne'
  fun_prop

/-- Whenever $|u| < 1$, the continuous argument $\theta_u$ is differentiable everywhere on
$\mathbb{R}$ with derivative $(1 - u^2) / (1 - 2 u \cos t + u^2)$. -/
theorem hasDerivAt_blaschkeArg {u : ℝ} (hu : |u| < 1) (t : ℝ) :
    HasDerivAt (blaschkeArg u) ((1 - u ^ 2) / (1 - 2 * u * Real.cos t + u ^ 2)) t :=
  ((continuous_blaschkeIntegrand hu).integral_hasStrictDerivAt 0 t).hasDerivAt

private lemma continuous_blaschkeArg {u : ℝ} (hu : |u| < 1) : Continuous (blaschkeArg u) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_blaschkeArg hu t).continuousAt

/-- Exponential identity $\exp(i \, \theta_u(t)) = b_u(e^{i t})$ for all $|u| < 1$ and
$t \in \mathbb{R}$. -/
theorem exp_I_mul_blaschkeArg {u : ℝ} (hu : |u| < 1) (t : ℝ) :
    Complex.exp (Complex.I * (blaschkeArg u t : ℂ)) =
      Complex.blaschkeFactor (u : ℂ) (Complex.exp (Complex.I * (t : ℂ))) := by
  let w : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (s : ℂ))
  let ψ : ℝ → ℂ := fun s ↦ (w s - (u : ℂ)) / (1 - (u : ℂ) * w s)
  let φ : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (blaschkeArg u s : ℂ))
  have hw_norm (s : ℝ) : ‖w s‖ = 1 := by
    dsimp [w]
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I s
  have hden_ne (s : ℝ) : 1 - (u : ℂ) * w s ≠ 0 := by
    intro h0
    have h1 : ‖(u : ℂ) * w s‖ = 1 := by
      have heq : (u : ℂ) * w s = 1 := (sub_eq_zero.mp h0).symm
      rw [heq, norm_one]
    rw [norm_mul, hw_norm, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
    exact hu.ne h1
  have hderiv_zero (s : ℝ) : HasDerivAt (fun x ↦ φ x * ψ x) 0 s := by
    set D : ℝ := 1 - 2 * u * Real.cos s + u ^ 2
    have hD_pos : 0 < D := blaschkeDenom_pos hu s
    have hD_ne : (D : ℂ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hid_C : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 s :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).congr_deriv (by simp)
    have hw_deriv : HasDerivAt w (Complex.I * w s) s :=
      ((hid_C.const_mul Complex.I).cexp).congr_deriv (by dsimp [w]; ring)
    have hnum_deriv : HasDerivAt (fun x ↦ w x - (u : ℂ)) (Complex.I * w s) s :=
      hw_deriv.sub_const (u : ℂ)
    have hden_deriv : HasDerivAt (fun x ↦ 1 - (u : ℂ) * w x) (-(u : ℂ) * (Complex.I * w s)) s :=
      ((hw_deriv.const_mul (u : ℂ)).const_sub (1 : ℂ)).congr_deriv (by ring)
    have hψ_deriv : HasDerivAt ψ
        (((Complex.I * w s) * (1 - (u : ℂ) * w s) -
          (w s - (u : ℂ)) * (-(u : ℂ) * (Complex.I * w s))) / (1 - (u : ℂ) * w s) ^ 2) s :=
      hnum_deriv.div hden_deriv (hden_ne s)
    have hβ_deriv : HasDerivAt (fun x ↦ (blaschkeArg u x : ℂ))
        (((1 - u ^ 2) / D : ℝ) : ℂ) s :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_blaschkeArg hu s)).congr_deriv (by simp [D])
    have hφ_deriv : HasDerivAt φ
        (φ s * (-Complex.I * (((1 - u ^ 2) / D : ℝ) : ℂ))) s :=
      ((hβ_deriv.const_mul (-Complex.I)).cexp).congr_deriv rfl
    have hprod := hφ_deriv.mul hψ_deriv
    refine hprod.congr_deriv ?_
    have hw_inv : w s + Complex.exp (-(Complex.I * (s : ℂ))) = 2 * (Real.cos s : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      dsimp [w]
      have h1 : (s : ℂ) * Complex.I = Complex.I * (s : ℂ) := mul_comm _ _
      have h2 : -(s : ℂ) * Complex.I = -(Complex.I * (s : ℂ)) := by ring
      rw [h1, h2]
      ring
    have hw_mul_inv : w s * Complex.exp (-(Complex.I * (s : ℂ))) = 1 := by
      dsimp [w]
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hkey : (w s - (u : ℂ)) * (1 - (u : ℂ) * w s) = w s * (D : ℂ) := by
      have hD_cast : (D : ℂ) = 1 - (u : ℂ) * (2 * (Real.cos s : ℂ)) + (u : ℂ) ^ 2 := by
        dsimp [D]
        push_cast
        ring
      rw [hD_cast, ← hw_inv]
      calc
        (w s - (u : ℂ)) * (1 - (u : ℂ) * w s) =
            w s - (u : ℂ) * (w s ^ 2 + 1) + (u : ℂ) ^ 2 * w s := by ring
        _ = w s - (u : ℂ) * (w s ^ 2 + w s * Complex.exp (-(Complex.I * (s : ℂ)))) +
              (u : ℂ) ^ 2 * w s := by rw [hw_mul_inv]
        _ = w s * (1 - (u : ℂ) * (w s + Complex.exp (-(Complex.I * (s : ℂ)))) + (u : ℂ) ^ 2) := by
            ring
    have hψ_simp :
        ((Complex.I * w s) * (1 - (u : ℂ) * w s) -
          (w s - (u : ℂ)) * (-(u : ℂ) * (Complex.I * w s))) / (1 - (u : ℂ) * w s) ^ 2 =
          Complex.I * (((1 - u ^ 2) / D : ℝ) : ℂ) * ψ s := by
      dsimp [ψ]
      have hcast : (((1 - u ^ 2) / D : ℝ) : ℂ) = (1 - (u : ℂ) ^ 2) / (D : ℂ) := by
        push_cast
        rfl
      rw [hcast]
      have hrhs : Complex.I * ((1 - (u : ℂ) ^ 2) / (D : ℂ)) *
          ((w s - (u : ℂ)) / (1 - (u : ℂ) * w s)) =
          (Complex.I * (1 - (u : ℂ) ^ 2) * (w s - (u : ℂ))) /
            ((D : ℂ) * (1 - (u : ℂ) * w s)) := by
        rw [mul_assoc, div_mul_div_comm, ← mul_div_assoc, mul_assoc]
      rw [hrhs, div_eq_div_iff (pow_ne_zero 2 (hden_ne s)) (mul_ne_zero hD_ne (hden_ne s))]
      linear_combination Complex.I * (1 - (u : ℂ) ^ 2) * (1 - (u : ℂ) * w s) * hkey.symm
    rw [hψ_simp]
    ring
  have hconst : ∀ s : ℝ, φ s * ψ s = φ 0 * ψ 0 := by
    intro s
    exact is_const_of_deriv_eq_zero (fun x ↦ (hderiv_zero x).differentiableAt)
      (fun x ↦ (hderiv_zero x).deriv) s 0
  have h0 : φ 0 * ψ 0 = 1 := by
    have hu1 : 1 - (u : ℂ) ≠ 0 := by
      intro h
      have : (u : ℝ) = 1 := by exact_mod_cast (sub_eq_zero.mp h).symm
      linarith [(abs_lt.mp hu).2]
    dsimp [φ, ψ, w]
    rw [blaschkeArg_zero, Complex.ofReal_zero, mul_zero, mul_zero, Complex.exp_zero, one_mul,
      mul_one, div_self hu1]
  have ht := (hconst t).trans h0
  rw [blaschkeFactor_ofReal]
  change Complex.exp (Complex.I * (blaschkeArg u t : ℂ)) = ψ t
  calc
    Complex.exp (Complex.I * (blaschkeArg u t : ℂ)) =
        Complex.exp (Complex.I * (blaschkeArg u t : ℂ)) * (φ t * ψ t) := by rw [ht, mul_one]
    _ = (Complex.exp (Complex.I * (blaschkeArg u t : ℂ)) * φ t) * ψ t := by ring
    _ = ψ t := by
        dsimp [φ]
        rw [← Complex.exp_add]
        have hsum : Complex.I * (blaschkeArg u t : ℂ) + -Complex.I * (blaschkeArg u t : ℂ) = 0 := by
          ring
        rw [hsum, Complex.exp_zero, one_mul]

private lemma isConst_of_continuousOn_range_intCast {S : Set ℝ} (hS : IsPreconnected S)
    {f : ℝ → ℝ} (hf : ContinuousOn f S)
    (hZ : ∀ x ∈ S, f x ∈ Set.range (Int.cast : ℤ → ℝ)) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    f x = f y := by
  by_contra hne
  have step {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (h : f a < f b) : False := by
    obtain ⟨m, hm⟩ := hZ a ha
    obtain ⟨n, hn⟩ := hZ b hb
    have hmn_real : (m : ℝ) < (n : ℝ) := by linarith
    have hmn : m + 1 ≤ n := by
      have : m < n := by exact_mod_cast hmn_real
      omega
    have hmn_cast : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
    have hmem : (m : ℝ) + 1 / 2 ∈ Set.Icc (f a) (f b) := ⟨by linarith, by linarith⟩
    obtain ⟨z, hzS, hfz⟩ := hS.intermediate_value ha hb hf hmem
    obtain ⟨k, hk⟩ := hZ z hzS
    have h2 : (2 * k : ℤ) = (2 * m + 1 : ℤ) := by
      exact_mod_cast (by linarith [hk, hfz] : (2 * (k : ℝ)) = 2 * (m : ℝ) + 1)
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact step hx hy hlt
  · exact step hy hx hgt

private lemma mem_range_intCast_div_two_pi_of_exp_I_mul_eq_one {x : ℝ}
    (hx : Complex.exp (Complex.I * (x : ℂ)) = 1) :
    x / (2 * Real.pi) ∈ Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hx
  refine ⟨n, ?_⟩
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hx_eq : (x : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ)) := by
    apply mul_left_cancel₀ hI
    linear_combination hn
  have hx_real : x = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast hx_eq
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]
  linarith

private lemma continuousOn_blaschkeArg_two_pi :
    ContinuousOn (fun u : ℝ ↦ blaschkeArg u (2 * Real.pi)) (Set.Ioo (-1) 1) := by
  intro u₀ hu₀
  refine ContinuousAt.continuousWithinAt ?_
  have hu₀_abs : |u₀| < 1 := abs_lt.mpr ⟨hu₀.1, hu₀.2⟩
  set r : ℝ := (1 + |u₀|) / 2
  have hr_gt : |u₀| < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  set L : ℝ := 8 / (1 - r) ^ 4 * (2 * Real.pi)
  have hL_pos : 0 < L := by positivity
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (r - |u₀|) (ε / L), lt_min (sub_pos.mpr hr_gt) (div_pos hε hL_pos), ?_⟩
  intro u hu_dist
  rw [Real.dist_eq] at hu_dist ⊢
  have hu_r : |u| ≤ r := by
    have h1 := abs_sub_abs_le_abs_sub u u₀
    have h2 : |u - u₀| < r - |u₀| := lt_of_lt_of_le hu_dist (min_le_left _ _)
    linarith
  have hu_abs : |u| < 1 := lt_of_le_of_lt hu_r hr_lt
  have hint_u : IntervalIntegrable
      (fun s ↦ (1 - u ^ 2) / (1 - 2 * u * Real.cos s + u ^ 2)) volume 0 (2 * Real.pi) :=
    (continuous_blaschkeIntegrand hu_abs).intervalIntegrable 0 (2 * Real.pi)
  have hint_u₀ : IntervalIntegrable
      (fun s ↦ (1 - u₀ ^ 2) / (1 - 2 * u₀ * Real.cos s + u₀ ^ 2)) volume 0 (2 * Real.pi) :=
    (continuous_blaschkeIntegrand hu₀_abs).intervalIntegrable 0 (2 * Real.pi)
  have hsub_int : blaschkeArg u (2 * Real.pi) - blaschkeArg u₀ (2 * Real.pi) =
      ∫ s in (0)..(2 * Real.pi),
        ((1 - u ^ 2) / (1 - 2 * u * Real.cos s + u ^ 2) -
          (1 - u₀ ^ 2) / (1 - 2 * u₀ * Real.cos s + u₀ ^ 2)) :=
    (intervalIntegral.integral_sub hint_u hint_u₀).symm
  rw [hsub_int, ← Real.norm_eq_abs]
  have hbound : ∀ s ∈ Set.uIoc 0 (2 * Real.pi),
      ‖(1 - u ^ 2) / (1 - 2 * u * Real.cos s + u ^ 2) -
        (1 - u₀ ^ 2) / (1 - 2 * u₀ * Real.cos s + u₀ ^ 2)‖ ≤
          8 / (1 - r) ^ 4 * |u - u₀| := by
    intro s _
    rw [Real.norm_eq_abs]
    set D₁ : ℝ := 1 - 2 * u * Real.cos s + u ^ 2
    set D₂ : ℝ := 1 - 2 * u₀ * Real.cos s + u₀ ^ 2
    have hD₁ : (1 - r) ^ 2 ≤ D₁ :=
      (pow_le_pow_left₀ h1r.le (by linarith) 2).trans (sq_sub_le_blaschkeDenom u s)
    have hD₂ : (1 - r) ^ 2 ≤ D₂ :=
      (pow_le_pow_left₀ h1r.le (by linarith) 2).trans (sq_sub_le_blaschkeDenom u₀ s)
    have hD₁_pos : 0 < D₁ := lt_of_lt_of_le (sq_pos_of_pos h1r) hD₁
    have hD₂_pos : 0 < D₂ := lt_of_lt_of_le (sq_pos_of_pos h1r) hD₂
    have hdiff : (1 - u ^ 2) / D₁ - (1 - u₀ ^ 2) / D₂ =
        (u - u₀) * (2 * (1 + u * u₀) * Real.cos s - 2 * (u + u₀)) / (D₁ * D₂) := by
      rw [div_sub_div _ _ hD₁_pos.ne' hD₂_pos.ne']
      congr 1
      dsimp [D₁, D₂]
      ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hD₁_pos hD₂_pos)]
    have hnum_le : |2 * (1 + u * u₀) * Real.cos s - 2 * (u + u₀)| ≤ 8 := by
      have hu1 : -1 < u ∧ u < 1 := abs_lt.mp hu_abs
      have hu₀1 : -1 < u₀ ∧ u₀ < 1 := abs_lt.mp hu₀_abs
      have hc1 : -1 ≤ Real.cos s ∧ Real.cos s ≤ 1 := abs_le.mp (Real.abs_cos_le_one s)
      have hprod_nonneg : 0 ≤ 1 + u * u₀ := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith
    have hden_ge : (1 - r) ^ 4 ≤ D₁ * D₂ := by
      have h4 : (1 - r) ^ 4 = (1 - r) ^ 2 * (1 - r) ^ 2 := by ring
      rw [h4]
      exact mul_le_mul hD₁ hD₂ (sq_nonneg _) hD₁_pos.le
    calc
      |u - u₀| * |2 * (1 + u * u₀) * Real.cos s - 2 * (u + u₀)| / (D₁ * D₂) ≤
          |u - u₀| * 8 / (1 - r) ^ 4 := by
        have h1 : |u - u₀| * |2 * (1 + u * u₀) * Real.cos s - 2 * (u + u₀)| ≤ |u - u₀| * 8 :=
          mul_le_mul_of_nonneg_left hnum_le (abs_nonneg _)
        exact div_le_div₀ (by positivity) h1 (pow_pos h1r 4) hden_ge
      _ = 8 / (1 - r) ^ 4 * |u - u₀| := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hpi_abs : |2 * Real.pi - 0| = 2 * Real.pi := by
    rw [sub_zero, abs_of_pos (by positivity)]
  rw [hpi_abs] at hint_le
  have hmul_lt : 8 / (1 - r) ^ 4 * |u - u₀| * (2 * Real.pi) < ε := by
    have hlt : |u - u₀| < ε / L := lt_of_lt_of_le hu_dist (min_le_right _ _)
    have hmul := mul_lt_mul_of_pos_left hlt hL_pos
    have hcancel : L * (ε / L) = ε := mul_div_cancel₀ ε hL_pos.ne'
    have hcomm : 8 / (1 - r) ^ 4 * |u - u₀| * (2 * Real.pi) = L * |u - u₀| := by
      dsimp [L]; ring
    rwa [hcancel, ← hcomm] at hmul
  exact lt_of_le_of_lt hint_le hmul_lt

/-- Over $[0, 2 \pi]$, the normalized continuous argument of $b_u$ increases by $2 \pi$ for every
$|u| < 1$. -/
theorem blaschkeArg_two_pi {u : ℝ} (hu : |u| < 1) :
    blaschkeArg u (2 * Real.pi) = 2 * Real.pi := by
  let f : ℝ → ℝ := fun v ↦ blaschkeArg v (2 * Real.pi) / (2 * Real.pi)
  have hf_cont : ContinuousOn f (Set.Ioo (-1) 1) :=
    continuousOn_blaschkeArg_two_pi.div_const (2 * Real.pi)
  have hf_Z : ∀ v ∈ Set.Ioo (-1 : ℝ) 1, f v ∈ Set.range (Int.cast : ℤ → ℝ) := by
    intro v hv
    have hv_abs : |v| < 1 := abs_lt.mpr ⟨hv.1, hv.2⟩
    have hexp := exp_I_mul_blaschkeArg hv_abs (2 * Real.pi)
    have hw1 : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have h : Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [h, Complex.exp_two_pi_mul_I]
    have hv1 : 1 - (v : ℂ) ≠ 0 := by
      intro h0
      have : v = 1 := by exact_mod_cast (sub_eq_zero.mp h0).symm
      linarith [hv.2]
    rw [hw1, blaschkeFactor_ofReal, mul_one, div_self hv1] at hexp
    exact mem_range_intCast_div_two_pi_of_exp_I_mul_eq_one hexp
  have hu_mem : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨(abs_lt.mp hu).1, (abs_lt.mp hu).2⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have heq := isConst_of_continuousOn_range_intCast isPreconnected_Ioo hf_cont hf_Z hu_mem h0_mem
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have harg0 : blaschkeArg 0 (2 * Real.pi) = 2 * Real.pi := by
    rw [blaschkeArg_def]
    have hfun : (fun s : ℝ ↦ (1 - (0 : ℝ) ^ 2) / (1 - 2 * 0 * Real.cos s + 0 ^ 2)) =
        fun _ ↦ (1 : ℝ) := by
      funext s
      norm_num
    rw [hfun, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  dsimp [f] at heq
  rw [harg0, div_self hpi] at heq
  exact (div_eq_one_iff_eq hpi).mp heq

/-- Any continuous real argument lift $\theta : \mathbb{R} \to \mathbb{R}$ satisfying
$b_u(e^{i t}) = e^{i \theta(t)}$ ($|u| < 1$) is everywhere differentiable with
$\theta'(t) = (1 - u^2) / (1 - 2 u \cos t + u^2)$ and satisfies
$\theta(2 \pi) - \theta(0) = 2 \pi$. -/
theorem blaschke_continuous_arg_deriv_and_winding {u : ℝ} (hu : |u| < 1) {θ : ℝ → ℝ}
    (hcont : Continuous θ)
    (hθ : ∀ t : ℝ, Complex.blaschkeFactor (u : ℂ) (Complex.exp (Complex.I * (t : ℂ))) =
      Complex.exp (Complex.I * (θ t : ℂ))) :
    (∀ t : ℝ, HasDerivAt θ ((1 - u ^ 2) / (1 - 2 * u * Real.cos t + u ^ 2)) t) ∧
      θ (2 * Real.pi) - θ 0 = 2 * Real.pi := by
  let g : ℝ → ℝ := fun t ↦ (θ t - blaschkeArg u t) / (2 * Real.pi)
  have hg_cont : ContinuousOn g Set.univ :=
    ((hcont.sub (continuous_blaschkeArg hu)).div_const (2 * Real.pi)).continuousOn
  have hg_Z : ∀ t ∈ (Set.univ : Set ℝ), g t ∈ Set.range (Int.cast : ℤ → ℝ) := by
    intro t _
    have h1 := (hθ t).symm.trans (exp_I_mul_blaschkeArg hu t).symm
    have h2 : Complex.exp (Complex.I * ((θ t - blaschkeArg u t : ℝ) : ℂ)) = 1 := by
      push_cast
      rw [mul_sub, Complex.exp_sub]
      exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr h1
    exact mem_range_intCast_div_two_pi_of_exp_I_mul_eq_one h2
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hshift : θ = fun t ↦ blaschkeArg u t + θ 0 := by
    funext t
    have heq := isConst_of_continuousOn_range_intCast isPreconnected_univ hg_cont hg_Z
      (Set.mem_univ t) (Set.mem_univ 0)
    dsimp [g] at heq
    rw [blaschkeArg_zero, sub_zero] at heq
    have hsub : θ t - blaschkeArg u t = θ 0 :=
      mul_right_cancel₀ hpi ((div_eq_div_iff hpi hpi).mp heq)
    linarith
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [hshift]
    exact (hasDerivAt_blaschkeArg hu t).add_const (θ 0)
  · have ht := congrFun hshift (2 * Real.pi)
    rw [ht, blaschkeArg_two_pi hu]
    ring

/-! ### Part 2: Root distribution of the single-residue family `P_{N, A}` -/

/-- Constant coefficient $(P_{d, A})_0 = 1$ for every $d \ge 1$. -/
theorem coeff_singleClassFamilyPoly_zero {d : ℕ} (hd : 1 ≤ d) (A : ℤ) :
    (singleClassFamilyPoly d A).coeff 0 = 1 := by
  rw [singleClassFamilyPoly_def]
  have hd0 : 0 ≠ d := by omega
  simp only [coeff_add, coeff_X_pow, hd0, ↓reduceIte, coeff_C_mul, finsetSum_coeff, coeff_one,
    zero_add]
  have hsum : ∑ x ∈ Finset.Icc 1 (d - 1), (if 0 = x then (1 : ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    simp [show 0 ≠ x by omega]
  rw [hsum, mul_zero, zero_add]

/-- Leading coefficient $(P_{d, A})_d = 1$ for every $d \ge 1$. -/
theorem coeff_singleClassFamilyPoly_self {d : ℕ} (hd : 1 ≤ d) (A : ℤ) :
    (singleClassFamilyPoly d A).coeff d = 1 := by
  rw [singleClassFamilyPoly_def]
  have hd0 : d ≠ 0 := by omega
  simp only [coeff_add, coeff_X_pow, ↓reduceIte, coeff_C_mul, finsetSum_coeff]
  have h1 : (1 : ℤ[X]).coeff d = 0 := by simp [coeff_one, hd0]
  have hsum : ∑ x ∈ Finset.Icc 1 (d - 1), (if d = x then (1 : ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxd : x ≤ d - 1 := (Finset.mem_Icc.mp hx).2
    simp [show d ≠ x by omega]
  rw [hsum, h1, mul_zero, add_zero, add_zero]

/-- Interior coefficients $(P_{d, A})_j = A$ for $1 \le j \le d - 1$. -/
theorem coeff_singleClassFamilyPoly_interior {d j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ d - 1) (A : ℤ) :
    (singleClassFamilyPoly d A).coeff j = A := by
  rw [singleClassFamilyPoly_def]
  have hjd : j ≠ d := by omega
  have hj0 : j ≠ 0 := by omega
  simp only [coeff_add, coeff_X_pow, hjd, ↓reduceIte, coeff_C_mul, finsetSum_coeff, zero_add]
  have h1 : (1 : ℤ[X]).coeff j = 0 := by simp [coeff_one, hj0]
  have hmem : j ∈ Finset.Icc 1 (d - 1) := Finset.mem_Icc.mpr ⟨hj1, hj2⟩
  rw [h1, add_zero, Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    simp [hbj.symm]
  · intro hnot
    exact False.elim (hnot hmem)

/-- Coefficients of $P_{d, A}$ vanish above degree $d$. -/
theorem coeff_singleClassFamilyPoly_of_gt {d j : ℕ} (hj : d < j) (A : ℤ) :
    (singleClassFamilyPoly d A).coeff j = 0 := by
  rw [singleClassFamilyPoly_def]
  have hjd : j ≠ d := by omega
  have hj0 : j ≠ 0 := by omega
  simp only [coeff_add, coeff_X_pow, hjd, ↓reduceIte, coeff_C_mul, finsetSum_coeff, zero_add]
  have h1 : (1 : ℤ[X]).coeff j = 0 := by simp [coeff_one, hj0]
  have hsum : ∑ x ∈ Finset.Icc 1 (d - 1), (if j = x then (1 : ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxd : x ≤ d - 1 := (Finset.mem_Icc.mp hx).2
    simp [show j ≠ x by omega]
  rw [hsum, h1, mul_zero, add_zero]

/-- Exact degree $\deg P_{d, A} = d$ for every $d \ge 1$. -/
theorem natDegree_singleClassFamilyPoly {d : ℕ} (hd : 1 ≤ d) (A : ℤ) :
    (singleClassFamilyPoly d A).natDegree = d := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    exact fun j hj ↦ coeff_singleClassFamilyPoly_of_gt hj A
  · rw [coeff_singleClassFamilyPoly_self hd A]
    exact one_ne_zero

/-- $P_{d, A}$ is monic for every $d \ge 1$. -/
theorem monic_singleClassFamilyPoly {d : ℕ} (hd : 1 ≤ d) (A : ℤ) :
    (singleClassFamilyPoly d A).Monic := by
  rw [Monic, leadingCoeff, natDegree_singleClassFamilyPoly hd A]
  exact coeff_singleClassFamilyPoly_self hd A

/-- $P_{d, A}$ is reciprocal for every $d \ge 1$. -/
theorem isReciprocal_singleClassFamilyPoly {d : ℕ} (hd : 1 ≤ d) (A : ℤ) :
    IsReciprocal (singleClassFamilyPoly d A) := by
  rw [isReciprocal_iff_coeff_symm_interior (monic_singleClassFamilyPoly hd A)
    (coeff_singleClassFamilyPoly_zero hd A)]
  intro j hj1 hj2
  rw [natDegree_singleClassFamilyPoly hd A] at hj2 ⊢
  rw [coeff_singleClassFamilyPoly_interior hj1 hj2 A,
    coeff_singleClassFamilyPoly_interior (by omega) (by omega) A]

/-- Evaluation $P_{d, A}(1) = 2 + A (d - 1)$ for $d \ge 1$. -/
theorem eval_one_singleClassFamilyPoly {d : ℕ} (hd : 1 ≤ d) (A : ℤ) :
    (singleClassFamilyPoly d A).eval 1 = 2 + A * ((d - 1 : ℕ) : ℤ) := by
  rw [singleClassFamilyPoly_def, ← coe_evalRingHom]
  simp only [map_add, map_pow, map_mul, map_sum, map_one, coe_evalRingHom, eval_X, eval_C,
    one_pow, Finset.sum_const, Nat.card_Icc, nsmul_one]
  have hcard : d - 1 + 1 - 1 = d - 1 := by omega
  rw [hcard]
  ring

private lemma neg_one_lt_cos_of_mem_Ioo_zero_pi {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    -1 < Real.cos t := by
  rw [← Real.cos_pi]
  exact Real.strictAntiOn_cos ⟨ht.1.le, ht.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ht.2

private lemma neg_one_lt_cos_of_mem_Ioo_pi_two_pi {t : ℝ}
    (ht : t ∈ Set.Ioo Real.pi (2 * Real.pi)) : -1 < Real.cos t := by
  have hmem : 2 * Real.pi - t ∈ Set.Ioo 0 Real.pi := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcos : Real.cos (2 * Real.pi - t) = Real.cos t := by
    rw [sub_eq_add_neg, add_comm (2 * Real.pi) (-t), Real.cos_add_two_pi, Real.cos_neg]
  rw [← hcos]
  exact neg_one_lt_cos_of_mem_Ioo_zero_pi hmem

/-- The phase difference $H(t) = N t - \theta_{-1 / c}(t)$ is strictly increasing on $[0, 2 \pi]$
whenever $N \ge 2$ and $c \ge 3$. -/
theorem strictMonoOn_blaschkePhaseDiff {N : ℕ} (hN : 2 ≤ N) {c : ℤ} (hc : 3 ≤ c) :
    StrictMonoOn (fun t : ℝ ↦ (N : ℝ) * t - blaschkeArg (-1 / (c : ℝ)) t)
      (Set.Icc 0 (2 * Real.pi)) := by
  set u : ℝ := -1 / (c : ℝ)
  let H : ℝ → ℝ := fun t ↦ (N : ℝ) * t - blaschkeArg u t
  have hc_real : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hu_abs : |u| < 1 := by
    dsimp [u]
    rw [abs_div, abs_neg, abs_one, abs_of_pos hc_pos, div_lt_one hc_pos]
    linarith
  have hH_deriv (t : ℝ) :
      HasDerivAt H ((N : ℝ) - (1 - u ^ 2) / (1 - 2 * u * Real.cos t + u ^ 2)) t :=
    (((hasDerivAt_id t).const_mul (N : ℝ)).sub (hasDerivAt_blaschkeArg hu_abs t)).congr_deriv
      (by ring)
  have hH_cont : Continuous H :=
    continuous_iff_continuousAt.mpr fun t ↦ (hH_deriv t).continuousAt
  have hderiv_pos {t : ℝ} (hcos : -1 < Real.cos t) : 0 < deriv H t := by
    rw [(hH_deriv t).deriv]
    have hD_pos : 0 < 1 - 2 * u * Real.cos t + u ^ 2 := blaschkeDenom_pos hu_abs t
    have hden_gt : ((c : ℝ) - 1) ^ 2 < (c : ℝ) ^ 2 + 2 * (c : ℝ) * Real.cos t + 1 := by nlinarith
    have hden_c : 0 < (c : ℝ) ^ 2 + 2 * (c : ℝ) * Real.cos t + 1 :=
      lt_of_le_of_lt (sq_nonneg _) hden_gt
    have hquot_eq : (1 - u ^ 2) / (1 - 2 * u * Real.cos t + u ^ 2) =
        ((c : ℝ) ^ 2 - 1) / ((c : ℝ) ^ 2 + 2 * (c : ℝ) * Real.cos t + 1) := by
      rw [div_eq_div_iff hD_pos.ne' hden_c.ne']
      dsimp [u]
      field_simp [hc_pos.ne']
      ring
    rw [hquot_eq, sub_pos]
    have hcm1_pos : 0 < (c : ℝ) - 1 := by linarith
    have hlt1 : ((c : ℝ) ^ 2 - 1) / ((c : ℝ) ^ 2 + 2 * (c : ℝ) * Real.cos t + 1) <
        ((c : ℝ) ^ 2 - 1) / ((c : ℝ) - 1) ^ 2 :=
      div_lt_div_of_pos_left (by nlinarith) (sq_pos_of_pos hcm1_pos) hden_gt
    have hle2 : ((c : ℝ) ^ 2 - 1) / ((c : ℝ) - 1) ^ 2 ≤ (N : ℝ) := by
      have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [div_le_iff₀ (sq_pos_of_pos hcm1_pos)]
      nlinarith
    exact lt_of_lt_of_le hlt1 hle2
  have hmono1 : StrictMonoOn H (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) hH_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact hderiv_pos (neg_one_lt_cos_of_mem_Ioo_zero_pi ht)
  have hmono2 : StrictMonoOn H (Set.Icc Real.pi (2 * Real.pi)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc Real.pi (2 * Real.pi)) hH_cont.continuousOn
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact hderiv_pos (neg_one_lt_cos_of_mem_Ioo_pi_two_pi ht)
  intro x hx y hy hxy
  rcases le_or_gt y Real.pi with hy_pi | hy_gt
  · exact hmono1 ⟨hx.1, hxy.le.trans hy_pi⟩ ⟨hy.1, hy_pi⟩ hxy
  · rcases le_or_gt Real.pi x with hx_pi | hx_lt
    · exact hmono2 ⟨hx_pi, hx.2⟩ ⟨hx_pi.trans hxy.le, hy.2⟩ hxy
    · have hpi1 : Real.pi ∈ Set.Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
      have hpi2 : Real.pi ∈ Set.Icc Real.pi (2 * Real.pi) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
      exact (hmono1 ⟨hx.1, hx_lt.le⟩ hpi1 hx_lt).trans (hmono2 hpi2 ⟨hy_gt.le, hy.2⟩ hy_gt)

private lemma exists_unitCircle_roots_singleClassFamilyPoly {N : ℕ} (hN : 2 ≤ N)
    {A : ℤ} (hA : 4 ≤ A) :
    ∃ U : Finset ℂ, U.card = N - 2 ∧
      (∀ z ∈ U, ‖z‖ = 1 ∧ aeval z (singleClassFamilyPoly N A) = 0) := by
  set c : ℤ := A - 1
  have hc : 3 ≤ c := by omega
  have hc_real : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  set u : ℝ := -1 / (c : ℝ)
  have hu_abs : |u| < 1 := by
    dsimp [u]
    rw [abs_div, abs_neg, abs_one, abs_of_pos hc_pos, div_lt_one hc_pos]
    linarith
  let H : ℝ → ℝ := fun t ↦ (N : ℝ) * t - blaschkeArg u t
  have hH_cont : Continuous H := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    exact (((hasDerivAt_id t).const_mul (N : ℝ)).sub (hasDerivAt_blaschkeArg hu_abs t)).continuousAt
  have hH0 : H 0 = 0 := by simp [H]
  have hH2pi : H (2 * Real.pi) = 2 * Real.pi * ((N : ℝ) - 1) := by
    dsimp [H]
    rw [blaschkeArg_two_pi hu_abs]
    ring
  have hexists_t (k : ℕ) (hk : k ∈ Finset.Icc 1 (N - 2)) :
      ∃ t : ℝ, t ∈ Set.Ioo 0 (2 * Real.pi) ∧ H t = 2 * Real.pi * (k : ℝ) := by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hk_pos : (0 : ℝ) < 2 * Real.pi * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      positivity
    have hk_lt : 2 * Real.pi * (k : ℝ) < 2 * Real.pi * ((N : ℝ) - 1) := by
      have hk_le : (k : ℝ) ≤ (N : ℝ) - 2 := by
        have : (k : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hk2
        rwa [Nat.cast_sub hN] at this
      nlinarith [Real.pi_pos]
    have hmem : 2 * Real.pi * (k : ℝ) ∈ Set.Icc (H 0) (H (2 * Real.pi)) := by
      rw [hH0, hH2pi]
      exact ⟨hk_pos.le, hk_lt.le⟩
    obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      hH_cont.continuousOn hmem
    refine ⟨t, ⟨?_, ?_⟩, ht_eq⟩
    · refine lt_of_le_of_ne ht_Icc.1 ?_
      rintro rfl
      linarith [hH0, ht_eq]
    · refine lt_of_le_of_ne ht_Icc.2 ?_
      rintro rfl
      linarith [hH2pi, ht_eq]
  classical
  let tFun : ℕ → ℝ := fun k ↦
    if hk : k ∈ Finset.Icc 1 (N - 2) then (hexists_t k hk).choose else 0
  let zFun : ℕ → ℂ := fun k ↦ Complex.exp (Complex.I * (tFun k : ℂ))
  have htFun_spec {k : ℕ} (hk : k ∈ Finset.Icc 1 (N - 2)) :
      tFun k ∈ Set.Ioo 0 (2 * Real.pi) ∧ H (tFun k) = 2 * Real.pi * (k : ℝ) := by
    simp only [tFun, hk, ↓reduceDIte]
    exact (hexists_t k hk).choose_spec
  have hz_inj : Set.InjOn zFun (Finset.Icc 1 (N - 2) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hzeq
    rw [Finset.mem_coe] at hk₁ hk₂
    obtain ⟨ht₁, hH₁⟩ := htFun_spec hk₁
    obtain ⟨ht₂, hH₂⟩ := htFun_spec hk₂
    have hexp_one : Complex.exp (Complex.I * ((tFun k₁ - tFun k₂ : ℝ) : ℂ)) = 1 := by
      push_cast
      rw [mul_sub, Complex.exp_sub]
      exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr hzeq
    obtain ⟨m, hm⟩ := mem_range_intCast_div_two_pi_of_exp_I_mul_eq_one hexp_one
    have hdiff_eq : tFun k₁ - tFun k₂ = (m : ℝ) * (2 * Real.pi) := by
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have := (eq_div_iff hpi).mp hm
      linarith
    have hm0 : m = 0 := by
      have hlt1 : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [ht₁.2, ht₂.1]
      have hgt1 : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith [ht₁.1, ht₂.2]
      have hm_lt : (m : ℝ) < 1 := lt_of_mul_lt_mul_right hlt1 (by positivity)
      have hm_gt : (-1 : ℝ) < (m : ℝ) := lt_of_mul_lt_mul_right hgt1 (by positivity)
      have hm_int_lt : m < 1 := by exact_mod_cast hm_lt
      have hm_int_gt : -1 < m := by exact_mod_cast hm_gt
      omega
    have hteq : tFun k₁ = tFun k₂ := by
      rw [hm0, Int.cast_zero, zero_mul] at hdiff_eq
      linarith
    have hkeq_real : 2 * Real.pi * (k₁ : ℝ) = 2 * Real.pi * (k₂ : ℝ) := by
      rw [← hH₁, hteq, hH₂]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    exact_mod_cast mul_left_cancel₀ hpi hkeq_real
  refine ⟨(Finset.Icc 1 (N - 2)).image zFun, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hz_inj, Nat.card_Icc]
    omega
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ht, hHt⟩ := htFun_spec hk
    have hnorm : ‖zFun k‖ = 1 := by
      dsimp [zFun]
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I (tFun k)
    refine ⟨hnorm, ?_⟩
    have hz_ne_one : zFun k ≠ 1 := by
      intro hz1
      obtain ⟨m, hm⟩ := mem_range_intCast_div_two_pi_of_exp_I_mul_eq_one hz1
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have ht_eq : tFun k = (m : ℝ) * (2 * Real.pi) := by
        have := (eq_div_iff hpi).mp hm
        linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [ht.1, Real.pi_pos]
      have hm_lt1 : (m : ℝ) < 1 := by nlinarith [ht.2, Real.pi_pos]
      have hm_int_pos : 0 < m := by exact_mod_cast hm_pos
      have hm_int_lt1 : m < 1 := by exact_mod_cast hm_lt1
      omega
    have hz_pow : zFun k ^ N = Complex.blaschkeFactor (u : ℂ) (zFun k) := by
      have hexp_k : Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) = 1 := by
        have h : Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
            (k : ℕ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [h, Complex.exp_nat_mul_two_pi_mul_I]
      have hNt : (N : ℝ) * tFun k = blaschkeArg u (tFun k) + 2 * Real.pi * (k : ℝ) := by
        dsimp [H] at hHt
        linarith
      calc
        zFun k ^ N = Complex.exp ((N : ℂ) * (Complex.I * (tFun k : ℂ))) := by
          dsimp [zFun]
          rw [← Complex.exp_nat_mul]
        _ = Complex.exp (Complex.I * (((N : ℝ) * tFun k : ℝ) : ℂ)) := by
          congr 1; push_cast; ring
        _ = Complex.exp (Complex.I * (blaschkeArg u (tFun k) : ℂ)) *
              Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) := by
          rw [hNt]
          push_cast
          rw [mul_add, Complex.exp_add]
        _ = Complex.blaschkeFactor (u : ℂ) (zFun k) := by
          rw [hexp_k, mul_one, exp_I_mul_blaschkeArg hu_abs]
    have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
    have hz_add_c_ne : zFun k + (c : ℂ) ≠ 0 := by
      intro h0
      have heq : zFun k = -(c : ℂ) := eq_neg_of_add_eq_zero_left h0
      have h1 := congrArg (‖·‖) heq
      rw [hnorm, norm_neg, Complex.norm_intCast, abs_of_pos (by omega)] at h1
      linarith
    have hden_ne : 1 - (u : ℂ) * zFun k ≠ 0 := by
      have hid : 1 - (u : ℂ) * zFun k = (zFun k + (c : ℂ)) / (c : ℂ) := by
        dsimp [u]
        push_cast
        field_simp [hc_ne]
        ring
      rw [hid]
      exact div_ne_zero hz_add_c_ne hc_ne
    have hblaschke_eq : Complex.blaschkeFactor (u : ℂ) (zFun k) =
        ((c : ℂ) * zFun k + 1) / (zFun k + (c : ℂ)) := by
      rw [blaschkeFactor_ofReal, div_eq_div_iff hden_ne hz_add_c_ne]
      dsimp [u]
      push_cast
      field_simp [hc_ne]
      ring
    rw [hblaschke_eq] at hz_pow
    have hsparse : zFun k ^ (N + 1) + (c : ℂ) * zFun k ^ N - (c : ℂ) * zFun k - 1 = 0 := by
      have hmul := (eq_div_iff hz_add_c_ne).mp hz_pow
      linear_combination hmul
    have hprod_eval :=
      congrArg (aeval (zFun k)) (mul_X_sub_one_singleClassFamilyPoly (by omega : 1 ≤ N) A)
    have hA_sub : A - 1 = c := rfl
    rw [hA_sub] at hprod_eval
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, aeval_C,
      algebraMap_int_eq, Int.coe_castRingHom] at hprod_eval
    rw [hsparse] at hprod_eval
    exact (mul_eq_zero.mp hprod_eval).resolve_left (sub_ne_zero.mpr hz_ne_one)

private lemma exists_real_neg_root_singleClassFamilyPoly {N : ℕ} (hN : 2 ≤ N) (heven : Even N)
    {A : ℤ} (hA : 4 ≤ A) :
    ∃ ρ : ℝ, -(A : ℝ) < ρ ∧ ρ < -((A : ℝ) - 1) ∧ aeval ρ (singleClassFamilyPoly N A) = 0 := by
  set c : ℤ := A - 1
  have hc : 3 ≤ c := by omega
  have hc_real : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  let F : ℝ → ℝ := fun x ↦ x ^ (N + 1) + (c : ℝ) * x ^ N - (c : ℝ) * x - 1
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  have hF_neg_c : 0 < F (-(c : ℝ)) := by
    dsimp [F]
    have hodd : Odd (N + 1) := heven.add_one
    rw [heven.neg_pow, hodd.neg_pow, pow_succ]
    nlinarith
  have hF_neg_A : F (-(A : ℝ)) < 0 := by
    have hA_eq : (A : ℝ) = (c : ℝ) + 1 := by dsimp [c]; push_cast; ring
    dsimp [F]
    have hodd : Odd (N + 1) := heven.add_one
    rw [heven.neg_pow, hodd.neg_pow, hA_eq, pow_succ]
    have hpow_ge : ((c : ℝ) + 1) ^ 2 ≤ ((c : ℝ) + 1) ^ N :=
      pow_le_pow_right₀ (by linarith) hN
    have hsimp : -(((c : ℝ) + 1) ^ N * ((c : ℝ) + 1)) + (c : ℝ) * ((c : ℝ) + 1) ^ N -
        (c : ℝ) * -((c : ℝ) + 1) - 1 = -((c : ℝ) + 1) ^ N + (c : ℝ) ^ 2 + (c : ℝ) - 1 := by ring
    rw [hsimp]
    nlinarith
  have hle : -(A : ℝ) ≤ -((A : ℝ) - 1) := by linarith
  have hc_sub : -((A : ℝ) - 1) = -(c : ℝ) := by dsimp [c]; push_cast; ring
  have hmem : (0 : ℝ) ∈ Set.Icc (F (-(A : ℝ))) (F (-((A : ℝ) - 1))) := by
    rw [hc_sub]
    exact ⟨hF_neg_A.le, hF_neg_c.le⟩
  obtain ⟨ρ, hρ_Icc, hFρ⟩ := intermediate_value_Icc hle hF_cont.continuousOn hmem
  have hρ_gt : -(A : ℝ) < ρ := by
    refine lt_of_le_of_ne hρ_Icc.1 ?_
    rintro rfl
    exact hF_neg_A.ne hFρ
  have hρ_lt : ρ < -((A : ℝ) - 1) := by
    refine lt_of_le_of_ne hρ_Icc.2 ?_
    rintro rfl
    rw [hc_sub] at hFρ
    exact hF_neg_c.ne' hFρ
  have hprod_eval :=
    congrArg (aeval ρ) (mul_X_sub_one_singleClassFamilyPoly (by omega : 1 ≤ N) A)
  have hA_sub : A - 1 = c := rfl
  rw [hA_sub] at hprod_eval
  simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, aeval_C,
    algebraMap_int_eq, Int.coe_castRingHom] at hprod_eval
  change (ρ - 1) * aeval ρ (singleClassFamilyPoly N A) = F ρ at hprod_eval
  rw [hFρ] at hprod_eval
  have hρ_ne_one : ρ - 1 ≠ 0 := by linarith
  exact ⟨ρ, hρ_gt, hρ_lt, (mul_eq_zero.mp hprod_eval).resolve_left hρ_ne_one⟩

/-- Complete complex root distribution of $P_{N, A}$ for even $N \ge 2$ and integer $A \ge 4$:
$P_{N, A}$ is separable over $\mathbb{C}$, has $N - 2$ roots on the unit circle and $2$ roots off
the unit circle, and possesses a unique real root $\rho < -1$ (satisfying
$-A < \rho < -(A - 1)$) such that the off-unit-circle roots are precisely $\rho$ and $\rho^{-1}$
and $M(P_{N, A}) = -\rho$. -/
theorem singleClassFamilyPoly_root_distribution {N : ℕ} (hN : 2 ≤ N) (heven : Even N)
    {A : ℤ} (hA : 4 ≤ A) :
    ((singleClassFamilyPoly N A).map (Int.castRingHom ℂ)).Separable ∧
      ((singleClassFamilyPoly N A).aroots ℂ).Nodup ∧
      ((singleClassFamilyPoly N A).aroots ℂ).countP (fun z : ℂ ↦ ‖z‖ = 1) = N - 2 ∧
      ((singleClassFamilyPoly N A).aroots ℂ).countP (fun z : ℂ ↦ ‖z‖ ≠ 1) = 2 ∧
      ∃! ρ : ℝ, ρ < -1 ∧ aeval ρ (singleClassFamilyPoly N A) = 0 ∧
        -(A : ℝ) < ρ ∧ ρ < -((A : ℝ) - 1) ∧
        ((singleClassFamilyPoly N A).aroots ℂ).filter (fun z : ℂ ↦ ‖z‖ ≠ 1) =
          {(ρ : ℂ), (ρ⁻¹ : ℂ)} ∧
        intMahlerMeasure (singleClassFamilyPoly N A) = -ρ := by
  classical
  have hd1 : 1 ≤ N := by omega
  have hmon : (singleClassFamilyPoly N A).Monic := monic_singleClassFamilyPoly hd1 A
  have hdeg : (singleClassFamilyPoly N A).natDegree = N := natDegree_singleClassFamilyPoly hd1 A
  have hrec : IsReciprocal (singleClassFamilyPoly N A) := isReciprocal_singleClassFamilyPoly hd1 A
  obtain ⟨U, hU_card, hU_spec⟩ := exists_unitCircle_roots_singleClassFamilyPoly hN hA
  obtain ⟨ρ, hρ_gt, hρ_lt, hρ_root⟩ := exists_real_neg_root_singleClassFamilyPoly hN heven hA
  have hA_real : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hρ_lt_neg1 : ρ < -1 := by linarith
  have hρ_ne_zero : ρ ≠ 0 := by linarith
  have hρ_norm : ‖(ρ : ℂ)‖ = -ρ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  have hρ_norm_gt1 : 1 < ‖(ρ : ℂ)‖ := by rw [hρ_norm]; linarith
  have hρ_inv_norm : ‖(ρ : ℂ)⁻¹‖ = (-ρ)⁻¹ := by
    rw [norm_inv, hρ_norm]
  have hρ_inv_norm_lt1 : ‖(ρ : ℂ)⁻¹‖ < 1 := by
    rw [hρ_inv_norm]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hρ_root_C : aeval (ρ : ℂ) (singleClassFamilyPoly N A) = 0 := by
    have h := congrArg Complex.ofRealHom hρ_root
    simpa [aeval_def, Polynomial.eval₂_hom] using h
  have hρ_inv_root_C : aeval (ρ : ℂ)⁻¹ (singleClassFamilyPoly N A) = 0 := by
    have hroot_ρ : ((singleClassFamilyPoly N A).map (Int.castRingHom ℂ)).IsRoot (ρ : ℂ) := by
      rwa [IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def]
    have hroot_inv := (hrec.isRoot_inv_iff (by exact_mod_cast hρ_ne_zero)).mpr hroot_ρ
    rwa [IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def] at hroot_inv
  have hρ_notMem_U : (ρ : ℂ) ∉ U := by
    intro hm
    linarith [(hU_spec _ hm).1, hρ_norm_gt1]
  have hρ_inv_notMem_U : (ρ : ℂ)⁻¹ ∉ U := by
    intro hm
    linarith [(hU_spec _ hm).1, hρ_inv_norm_lt1]
  have hρ_ne_inv : (ρ : ℂ) ≠ (ρ : ℂ)⁻¹ := by
    intro heq
    have := congrArg (‖·‖) heq
    linarith [hρ_norm_gt1, hρ_inv_norm_lt1]
  let R : Finset ℂ := insert (ρ : ℂ) (insert (ρ : ℂ)⁻¹ U)
  have hR_def : R = insert (ρ : ℂ) (insert (ρ : ℂ)⁻¹ U) := rfl
  have hρ_notMem_ins : (ρ : ℂ) ∉ insert (ρ : ℂ)⁻¹ U := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hρ_ne_inv, hρ_notMem_U⟩
  have hR_card : R.card = N := by
    rw [hR_def, Finset.card_insert_of_notMem hρ_notMem_ins,
      Finset.card_insert_of_notMem hρ_inv_notMem_U, hU_card]
    omega
  have hR_sub : ∀ z ∈ R, z ∈ (singleClassFamilyPoly N A).aroots ℂ := by
    intro z hz
    rw [mem_aroots]
    refine ⟨hmon.ne_zero, ?_⟩
    rw [hR_def] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hρ_root_C
    · rcases Finset.mem_insert.mp hz' with rfl | hzU
      · exact hρ_inv_root_C
      · exact (hU_spec z hzU).2
  have hR_le : R.val ≤ (singleClassFamilyPoly N A).aroots ℂ :=
    (Multiset.le_iff_subset R.nodup).mpr fun z hz ↦ hR_sub z hz
  have haroots_card : ((singleClassFamilyPoly N A).aroots ℂ).card = N := by
    rw [aroots_def, IsAlgClosed.card_roots_map_eq_natDegree_of_injective _ Int.cast_injective, hdeg]
  have hcard_le : ((singleClassFamilyPoly N A).aroots ℂ).card ≤ R.val.card := by
    rw [haroots_card]
    exact hR_card.symm.le
  have haroots_eq : (singleClassFamilyPoly N A).aroots ℂ = R.val :=
    (Multiset.eq_of_le_of_card_le hR_le hcard_le).symm
  have hnodup : ((singleClassFamilyPoly N A).aroots ℂ).Nodup := by
    rw [haroots_eq]
    exact R.nodup
  have hsep : ((singleClassFamilyPoly N A).map (Int.castRingHom ℂ)).Separable := by
    let pC : ℂ[X] := (singleClassFamilyPoly N A).map (Int.castRingHom ℂ)
    have hpC_mon : pC.Monic := hmon.map (Int.castRingHom ℂ)
    have hpC_roots : pC.roots = R.val := haroots_eq
    have hpC_prod : pC = ∏ z ∈ R, (X - C z) := by
      have hsp := (IsAlgClosed.splits pC).eq_prod_roots
      rw [hpC_mon.leadingCoeff, map_one, one_mul, hpC_roots] at hsp
      exact hsp
    change pC.Separable
    rw [hpC_prod]
    exact separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h ↦ h
  have hR_val : R.val = (ρ : ℂ) ::ₘ (ρ : ℂ)⁻¹ ::ₘ U.val := by
    rw [hR_def, Finset.insert_val_of_notMem hρ_notMem_ins,
      Finset.insert_val_of_notMem hρ_inv_notMem_U]
  have hfilter_unit :
      ((singleClassFamilyPoly N A).aroots ℂ).filter (fun z : ℂ ↦ ‖z‖ = 1) = U.val := by
    rw [haroots_eq, hR_val]
    simp only [Multiset.filter_cons, hρ_norm_gt1.ne', hρ_inv_norm_lt1.ne, ↓reduceIte, zero_add]
    exact Multiset.filter_eq_self.mpr fun z hz ↦ (hU_spec z hz).1
  have hfilter_off :
      ((singleClassFamilyPoly N A).aroots ℂ).filter (fun z : ℂ ↦ ‖z‖ ≠ 1) =
        {(ρ : ℂ), (ρ : ℂ)⁻¹} := by
    rw [haroots_eq, hR_val]
    simp only [Multiset.filter_cons, ne_eq, hρ_norm_gt1.ne', hρ_inv_norm_lt1.ne,
      not_false_eq_true, ↓reduceIte]
    have hU_empty : Multiset.filter (fun z : ℂ ↦ ‖z‖ ≠ 1) U.val = 0 :=
      Multiset.filter_eq_nil.mpr fun z hz ↦ not_not.mpr (hU_spec z hz).1
    rw [hU_empty]
    rfl
  have hcount_unit :
      ((singleClassFamilyPoly N A).aroots ℂ).countP (fun z : ℂ ↦ ‖z‖ = 1) = N - 2 := by
    rw [Multiset.countP_eq_card_filter, hfilter_unit]
    exact hU_card
  have hcount_off :
      ((singleClassFamilyPoly N A).aroots ℂ).countP (fun z : ℂ ↦ ‖z‖ ≠ 1) = 2 := by
    rw [Multiset.countP_eq_card_filter, hfilter_off]
    rfl
  have hmahler : intMahlerMeasure (singleClassFamilyPoly N A) = -ρ := by
    rw [intMahlerMeasure_eq, mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    have hpC_mon : ((singleClassFamilyPoly N A).map (Int.castRingHom ℂ)).Monic :=
      hmon.map (Int.castRingHom ℂ)
    rw [hpC_mon.leadingCoeff, norm_one, one_mul]
    change (((singleClassFamilyPoly N A).aroots ℂ).map (fun a : ℂ ↦ max 1 ‖a‖)).prod = -ρ
    rw [haroots_eq, hR_val, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.prod_cons]
    have hmax_ρ : max 1 ‖(ρ : ℂ)‖ = -ρ := by
      rw [hρ_norm, max_eq_right (by linarith)]
    have hmax_inv : max 1 ‖(ρ : ℂ)⁻¹‖ = 1 := max_eq_left hρ_inv_norm_lt1.le
    have hprod_U : (Multiset.map (fun a : ℂ ↦ max 1 ‖a‖) U.val).prod = 1 := by
      refine Multiset.prod_eq_one fun x hx ↦ ?_
      obtain ⟨z, hzU, rfl⟩ := Multiset.mem_map.mp hx
      rw [(hU_spec z hzU).1, max_self]
    rw [hmax_ρ, hmax_inv, hprod_U, one_mul, mul_one]
  refine ⟨hsep, hnodup, hcount_unit, hcount_off, ρ, ?_, ?_⟩
  · refine ⟨hρ_lt_neg1, hρ_root, hρ_gt, hρ_lt, ?_, hmahler⟩
    simpa [Complex.ofReal_inv] using hfilter_off
  · rintro r ⟨hr_lt_neg1, hr_root, -⟩
    have hr_root_C : aeval (r : ℂ) (singleClassFamilyPoly N A) = 0 := by
      have h := congrArg Complex.ofRealHom hr_root
      simpa [aeval_def, Polynomial.eval₂_hom] using h
    have hr_mem : (r : ℂ) ∈ R := by
      change (r : ℂ) ∈ R.val
      rw [← haroots_eq, mem_aroots]
      exact ⟨hmon.ne_zero, hr_root_C⟩
    have hr_norm : 1 < ‖(r : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    rw [hR_def] at hr_mem
    rcases Finset.mem_insert.mp hr_mem with heq | hr_mem'
    · exact Complex.ofReal_injective heq
    · rcases Finset.mem_insert.mp hr_mem' with heq | hr_U
      · rw [heq] at hr_norm
        linarith [hρ_inv_norm_lt1]
      · linarith [(hU_spec _ hr_U).1, hr_norm]

/-! ### Part 3: Roots of unity congruent to `1 (mod c)` in number fields -/

private lemma int_dvd_of_ringOfIntegers_dvd {K : Type*} [Field K] [NumberField K] {c m : ℤ}
    (hdvd : (c : 𝓞 K) ∣ (m : 𝓞 K)) : c ∣ m := by
  rcases eq_or_ne c 0 with rfl | hc0
  · obtain ⟨α, hα⟩ := hdvd
    rw [Int.cast_zero, zero_mul] at hα
    have hm0 : m = 0 := Int.cast_eq_zero.mp hα
    simp [hm0]
  · obtain ⟨α, hα⟩ := hdvd
    have hα_K : (m : K) = (c : K) * (α : K) := by
      simpa using congrArg (algebraMap (𝓞 K) K) hα
    have hc_K : (c : K) ≠ 0 := Int.cast_ne_zero.mpr hc0
    have hq_eq : algebraMap ℚ K ((m : ℚ) / (c : ℚ)) = (α : K) := by
      rw [map_div₀, map_intCast, map_intCast, div_eq_iff hc_K, mul_comm, ← hα_K]
    have hint_K : IsIntegral ℤ (α : K) := RingOfIntegers.isIntegral_coe α
    obtain ⟨P, hP_mon, hP_eval⟩ := hint_K
    have hint_Q : IsIntegral ℤ ((m : ℚ) / (c : ℚ)) := by
      refine ⟨P, hP_mon, ?_⟩
      apply (algebraMap ℚ K).injective
      rw [map_zero, ← hP_eval, ← hq_eq, Polynomial.hom_eval₂]
      congr 1
      ext
      simp
    obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hint_Q
    rw [algebraMap_int_eq, Int.coe_castRingHom] at hz
    refine ⟨z, ?_⟩
    have hc_Q : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc0
    have hmul_Q : (m : ℚ) = (c : ℚ) * (z : ℚ) := by
      have := (eq_div_iff hc_Q).mp hz
      linarith
    exact_mod_cast hmul_Q

private lemma one_sub_dvd_one_sub_pow {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    1 - x ∣ 1 - x ^ k := by
  have h := sub_dvd_pow_sub_pow (1 : R) x k
  simpa using h

/-- If $\xi \in \mathcal{O}_K$ is a root of unity in the ring of integers of a number field $K$ and
$1 - \xi \in c \mathcal{O}_K$ for some integer $c \ge 3$, then $\xi = 1$. -/
theorem eq_one_of_rootOfUnity_sub_one_mem_ideal {K : Type*} [Field K] [NumberField K]
    {ξ : 𝓞 K} {c : ℤ} (hc : 3 ≤ c) (hξ : ∃ n : ℕ, 0 < n ∧ ξ ^ n = 1)
    (hdvd : (c : 𝓞 K) ∣ 1 - ξ) : ξ = 1 := by
  by_contra hne1
  have hfin : IsOfFinOrder ξ := isOfFinOrder_iff_pow_eq_one.mpr hξ
  set n : ℕ := orderOf ξ
  have hn_pos : 0 < n := hfin.orderOf_pos
  have hn_ne1 : n ≠ 1 := fun h1 ↦ hne1 (orderOf_eq_one_iff.mp h1)
  set p : ℕ := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn_ne1
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  let ζ : 𝓞 K := ξ ^ (n / p)
  have hζ_pow_p : ζ ^ p = 1 := by
    dsimp [ζ]
    rw [← pow_mul, Nat.div_mul_cancel hp_dvd]
    exact pow_orderOf_eq_one ξ
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    have hdvd_div : n ∣ n / p := orderOf_dvd_iff_pow_eq_one.mpr h1
    have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hp_dvd) hp.pos
    have hdiv_lt : n / p < n := Nat.div_lt_self hn_pos hp.one_lt
    exact Nat.not_dvd_of_pos_of_lt hdiv_pos hdiv_lt hdvd_div
  have hprim : IsPrimitiveRoot ζ p := by
    refine (IsPrimitiveRoot.iff_def ζ p).mpr ⟨hζ_pow_p, fun l hl ↦ ?_⟩
    by_contra hnot_dvd
    have hord_dvd_p : orderOf ζ ∣ p := orderOf_dvd_of_pow_eq_one hζ_pow_p
    have hord_dvd_l : orderOf ζ ∣ l := orderOf_dvd_of_pow_eq_one hl
    rcases hp.eq_one_or_self_of_dvd (orderOf ζ) hord_dvd_p with hord1 | hord_p
    · exact hζ_ne1 (orderOf_eq_one_iff.mp hord1)
    · rw [hord_p] at hord_dvd_l
      exact hnot_dvd hord_dvd_l
  have hc_dvd_ζ : (c : 𝓞 K) ∣ 1 - ζ := hdvd.trans (one_sub_dvd_one_sub_pow ξ (n / p))
  have hFact : Fact p.Prime := ⟨hp⟩
  let Φ : (𝓞 K)[X] := Polynomial.cyclotomic p (𝓞 K)
  have hΦ_root_ζ : Φ.IsRoot ζ := hprim.isRoot_cyclotomic hp.pos
  have hΦ_eval_one : Φ.eval 1 = (p : 𝓞 K) := by
    simp [Φ]
  have h1ζ_dvd_p : 1 - ζ ∣ ((p : ℤ) : 𝓞 K) := by
    have hsub := Polynomial.sub_dvd_eval_sub (1 : 𝓞 K) ζ Φ
    rw [hΦ_eval_one, hΦ_root_ζ.eq_zero, sub_zero] at hsub
    simpa using hsub
  have hc_dvd_p : c ∣ (p : ℤ) :=
    int_dvd_of_ringOfIntegers_dvd (hc_dvd_ζ.trans h1ζ_dvd_p)
  have hc_eq_p : c = (p : ℤ) := by
    have hnat_dvd : c.natAbs ∣ p := Int.natAbs_dvd_natAbs.mpr hc_dvd_p
    rcases hp.eq_one_or_self_of_dvd c.natAbs hnat_dvd with h1 | heq
    · omega
    · omega
  have hp_ge3 : 3 ≤ p := by omega
  have hprim_sq : IsPrimitiveRoot (ζ ^ 2) p := by
    refine (IsPrimitiveRoot.iff_def (ζ ^ 2) p).mpr
      ⟨by rw [← pow_mul, mul_comm, pow_mul, hζ_pow_p, one_pow], fun l hl ↦ ?_⟩
    rw [← pow_mul] at hl
    have hdvd_2l : p ∣ 2 * l := hprim.dvd_of_pow_eq_one (2 * l) hl
    have hcop2 : Nat.Coprime p 2 :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp_ge3)
    exact hcop2.dvd_of_dvd_mul_left hdvd_2l
  have hΦ_root_sq : Φ.IsRoot (ζ ^ 2) := hprim_sq.isRoot_cyclotomic hp.pos
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hΦ_root_ζ
  have hζ_ne0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hζ_pow_p
    exact zero_ne_one hζ_pow_p
  have hdiff_ne0 : ζ ^ 2 - ζ ≠ 0 := by
    have hfac : ζ ^ 2 - ζ = ζ * (ζ - 1) := by ring
    rw [hfac]
    exact mul_ne_zero hζ_ne0 (sub_ne_zero.mpr hζ_ne1)
  have hQ_root_sq : Q.IsRoot (ζ ^ 2) := by
    have heval := congrArg (eval (ζ ^ 2)) hQ
    rw [hΦ_root_sq.eq_zero, eval_mul, eval_sub, eval_X, eval_C] at heval
    exact (mul_eq_zero.mp heval.symm).resolve_left hdiff_ne0
  obtain ⟨R_poly, hR⟩ := dvd_iff_isRoot.mpr hQ_root_sq
  have hp_eval_prod : (p : 𝓞 K) = (1 - ζ) * (1 - ζ ^ 2) * R_poly.eval 1 := by
    have heval := congrArg (eval 1) (hQ.trans (congrArg ((X - C ζ) * ·) hR))
    rw [hΦ_eval_one] at heval
    simpa [mul_assoc] using heval
  have hp_dvd_1ζ : (p : 𝓞 K) ∣ 1 - ζ := by
    rwa [hc_eq_p, Int.cast_natCast] at hc_dvd_ζ
  have hp_dvd_1ζ2 : (p : 𝓞 K) ∣ 1 - ζ ^ 2 :=
    hp_dvd_1ζ.trans (one_sub_dvd_one_sub_pow ζ 2)
  obtain ⟨α₁, hα₁⟩ := hp_dvd_1ζ
  obtain ⟨α₂, hα₂⟩ := hp_dvd_1ζ2
  have hp_ne0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_dvd_one : (p : 𝓞 K) ∣ 1 := by
    refine ⟨α₁ * α₂ * R_poly.eval 1, ?_⟩
    apply mul_left_cancel₀ hp_ne0
    calc
      (p : 𝓞 K) * 1 = (p : 𝓞 K) := mul_one _
      _ = ((p : 𝓞 K) * α₁) * ((p : 𝓞 K) * α₂) * R_poly.eval 1 := by
          rw [← hα₁, ← hα₂, ← hp_eval_prod]
      _ = (p : 𝓞 K) * ((p : 𝓞 K) * (α₁ * α₂ * R_poly.eval 1)) := by ring
  have hp_dvd_one_Z : (p : ℤ) ∣ 1 := by
    refine int_dvd_of_ringOfIntegers_dvd (K := K) ?_
    simpa using hp_dvd_one
  have hp_le1 : p ≤ 1 := Nat.le_of_dvd one_pos (Int.ofNat_dvd.mp hp_dvd_one_Z)
  omega

/-- Field-element form of `eq_one_of_rootOfUnity_sub_one_mem_ideal`: if $\xi \in K$ is a root of
unity in a number field $K$ and $1 - \xi = c \alpha$ for some $\alpha \in \mathcal{O}_K$ and
integer $c \ge 3$, then $\xi = 1$. -/
theorem eq_one_of_rootOfUnity_sub_one_dvd_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    {ξ : K} {c : ℤ} (hc : 3 ≤ c) (hξ : ∃ n : ℕ, 0 < n ∧ ξ ^ n = 1)
    (hdvd : ∃ α : 𝓞 K, 1 - ξ = (c : K) * (α : K)) : ξ = 1 := by
  obtain ⟨n, hn, hpow⟩ := hξ
  obtain ⟨α, hα⟩ := hdvd
  have hint : IsIntegral ℤ ξ := by
    refine ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn.ne', ?_⟩
    simp [hpow]
  let ξ_int : 𝓞 K := ⟨ξ, hint⟩
  have hpow_int : ξ_int ^ n = 1 := Subtype.ext hpow
  have hdvd_int : (c : 𝓞 K) ∣ 1 - ξ_int := ⟨α, Subtype.ext hα⟩
  have heq := eq_one_of_rootOfUnity_sub_one_mem_ideal hc ⟨n, hn, hpow_int⟩ hdvd_int
  exact (congrArg (algebraMap (𝓞 K) K) heq).trans (map_one _)

/-! ### Part 4: Piecewise radial annular cutoff -/

/-- Piecewise radial cutoff function $f : \mathbb{C} \to \mathbb{R}$ adapted to the annulus
$\{\rho_1 \le |z| \le \rho_2\}$ inside $\{\rho_0 < |z| < \rho_3\}$:
$$f(z) = \begin{cases}
  0, & |z| \le \rho_0,\\
  (|z| - \rho_0) / (\rho_1 - \rho_0), & \rho_0 < |z| < \rho_1,\\
  1, & \rho_1 \le |z| \le \rho_2,\\
  (\rho_3 - |z|) / (\rho_3 - \rho_2), & \rho_2 < |z| < \rho_3,\\
  0, & |z| \ge \rho_3.
\end{cases}$$ -/
noncomputable def annularCutoff (ρ₀ ρ₁ ρ₂ ρ₃ : ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ ≤ ρ₀ then
    0
  else if ‖z‖ < ρ₁ then
    (‖z‖ - ρ₀) / (ρ₁ - ρ₀)
  else if ‖z‖ ≤ ρ₂ then
    1
  else if ‖z‖ < ρ₃ then
    (ρ₃ - ‖z‖) / (ρ₃ - ρ₂)
  else
    0

/-- Unfolding equation for `annularCutoff`. -/
theorem annularCutoff_def (ρ₀ ρ₁ ρ₂ ρ₃ : ℝ) (z : ℂ) :
    annularCutoff ρ₀ ρ₁ ρ₂ ρ₃ z =
      if ‖z‖ ≤ ρ₀ then
        0
      else if ‖z‖ < ρ₁ then
        (‖z‖ - ρ₀) / (ρ₁ - ρ₀)
      else if ‖z‖ ≤ ρ₂ then
        1
      else if ‖z‖ < ρ₃ then
        (ρ₃ - ‖z‖) / (ρ₃ - ρ₂)
      else
        0 := by
  rfl

private lemma annularCutoff_eq_max_min {ρ₀ ρ₁ ρ₂ ρ₃ : ℝ} (h₁ : ρ₀ < ρ₁) (h₂ : ρ₁ < ρ₂)
    (h₃ : ρ₂ < ρ₃) (z : ℂ) :
    annularCutoff ρ₀ ρ₁ ρ₂ ρ₃ z =
      max 0 (min 1 (min ((‖z‖ - ρ₀) / (ρ₁ - ρ₀)) ((ρ₃ - ‖z‖) / (ρ₃ - ρ₂)))) := by
  have hd1 : 0 < ρ₁ - ρ₀ := sub_pos.mpr h₁
  have hd2 : 0 < ρ₃ - ρ₂ := sub_pos.mpr h₃
  rw [annularCutoff_def]
  split_ifs with hc1 hc2 hc3 hc4
  · have hle0 : (‖z‖ - ρ₀) / (ρ₁ - ρ₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd1.le
    have hmin_le : min 1 (min ((‖z‖ - ρ₀) / (ρ₁ - ρ₀)) ((ρ₃ - ‖z‖) / (ρ₃ - ρ₂))) ≤ 0 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans hle0)
    exact (max_eq_left hmin_le).symm
  · push Not at hc1
    have hpos : 0 < (‖z‖ - ρ₀) / (ρ₁ - ρ₀) := div_pos (by linarith) hd1
    have hlt1 : (‖z‖ - ρ₀) / (ρ₁ - ρ₀) < 1 := (div_lt_one hd1).mpr (by linarith)
    have hgt1 : 1 < (ρ₃ - ‖z‖) / (ρ₃ - ρ₂) := (one_lt_div hd2).mpr (by linarith)
    rw [min_eq_left (hlt1.trans hgt1).le, min_eq_right hlt1.le, max_eq_right hpos.le]
  · push Not at hc1 hc2
    have hge1_l : 1 ≤ (‖z‖ - ρ₀) / (ρ₁ - ρ₀) := (one_le_div hd1).mpr (by linarith)
    have hge1_r : 1 ≤ (ρ₃ - ‖z‖) / (ρ₃ - ρ₂) := (one_le_div hd2).mpr (by linarith)
    rw [min_eq_left (le_min hge1_l hge1_r), max_eq_right zero_le_one]
  · push Not at hc1 hc2 hc3
    have hgt1 : 1 < (‖z‖ - ρ₀) / (ρ₁ - ρ₀) := (one_lt_div hd1).mpr (by linarith)
    have hpos : 0 < (ρ₃ - ‖z‖) / (ρ₃ - ρ₂) := div_pos (by linarith) hd2
    have hlt1 : (ρ₃ - ‖z‖) / (ρ₃ - ρ₂) < 1 := (div_lt_one hd2).mpr (by linarith)
    rw [min_eq_right (hlt1.trans hgt1).le, min_eq_right hlt1.le, max_eq_right hpos.le]
  · push Not at hc4
    have hle0 : (ρ₃ - ‖z‖) / (ρ₃ - ρ₂) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd2.le
    have hmin_le : min 1 (min ((‖z‖ - ρ₀) / (ρ₁ - ρ₀)) ((ρ₃ - ‖z‖) / (ρ₃ - ρ₂))) ≤ 0 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans hle0)
    exact (max_eq_left hmin_le).symm

/-- Continuity of `annularCutoff ρ₀ ρ₁ ρ₂ ρ₃` on $\mathbb{C}$ whenever
$\rho_0 < \rho_1 < \rho_2 < \rho_3$. -/
theorem continuous_annularCutoff {ρ₀ ρ₁ ρ₂ ρ₃ : ℝ} (h₁ : ρ₀ < ρ₁) (h₂ : ρ₁ < ρ₂)
    (h₃ : ρ₂ < ρ₃) : Continuous (annularCutoff ρ₀ ρ₁ ρ₂ ρ₃) := by
  have heq : annularCutoff ρ₀ ρ₁ ρ₂ ρ₃ = fun z : ℂ ↦
      max 0 (min 1 (min ((‖z‖ - ρ₀) / (ρ₁ - ρ₀)) ((ρ₃ - ‖z‖) / (ρ₃ - ρ₂)))) :=
    funext (annularCutoff_eq_max_min h₁ h₂ h₃)
  rw [heq]
  fun_prop

/-- Compact support of `annularCutoff ρ₀ ρ₁ ρ₂ ρ₃` on $\mathbb{C}$. -/
theorem hasCompactSupport_annularCutoff (ρ₀ ρ₁ ρ₂ ρ₃ : ℝ) :
    HasCompactSupport (annularCutoff ρ₀ ρ₁ ρ₂ ρ₃) := by
  let M : ℝ := max ρ₀ (max ρ₁ (max ρ₂ ρ₃))
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) M) fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  have hM0 : ρ₀ ≤ M := le_max_left _ _
  have hM1 : ρ₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM2 : ρ₂ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM3 : ρ₃ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  rw [annularCutoff_def]
  split_ifs with hc1 hc2 hc3 hc4
  · rfl
  · linarith
  · linarith
  · linarith
  · rfl

/-- For $\rho_0 < \rho_1 < \rho_2 < \rho_3$, `annularCutoff ρ₀ ρ₁ ρ₂ ρ₃` takes values in
$[0, 1]$. -/
theorem annularCutoff_mem_Icc {ρ₀ ρ₁ ρ₂ ρ₃ : ℝ} (h₁ : ρ₀ < ρ₁) (h₂ : ρ₁ < ρ₂) (h₃ : ρ₂ < ρ₃)
    (z : ℂ) : 0 ≤ annularCutoff ρ₀ ρ₁ ρ₂ ρ₃ z ∧ annularCutoff ρ₀ ρ₁ ρ₂ ρ₃ z ≤ 1 := by
  rw [annularCutoff_eq_max_min h₁ h₂ h₃]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- On the annulus $\{\rho_1 \le |z| \le \rho_2\}$ ($\rho_0 < \rho_1$), `annularCutoff` equals
$1$. -/
theorem annularCutoff_eq_one_of_mem_annulus {ρ₀ ρ₁ ρ₂ ρ₃ : ℝ} (h₁ : ρ₀ < ρ₁) {z : ℂ}
    (hz1 : ρ₁ ≤ ‖z‖) (hz2 : ‖z‖ ≤ ρ₂) : annularCutoff ρ₀ ρ₁ ρ₂ ρ₃ z = 1 := by
  rw [annularCutoff_def]
  split_ifs with hc1 hc2
  · linarith
  · linarith
  · rfl

/-- Inside $\{|z| \le \rho_0\}$, `annularCutoff` vanishes. -/
theorem annularCutoff_eq_zero_of_norm_le {ρ₀ ρ₁ ρ₂ ρ₃ : ℝ} {z : ℂ} (hz : ‖z‖ ≤ ρ₀) :
    annularCutoff ρ₀ ρ₁ ρ₂ ρ₃ z = 0 := by
  rw [annularCutoff_def]
  split_ifs
  rfl

/-- Outside $\{|z| < \rho_3\}$ ($\rho_1 < \rho_2 < \rho_3$), `annularCutoff` vanishes. -/
theorem annularCutoff_eq_zero_of_le_norm {ρ₀ ρ₁ ρ₂ ρ₃ : ℝ} (h₂ : ρ₁ < ρ₂) (h₃ : ρ₂ < ρ₃)
    {z : ℂ} (hz : ρ₃ ≤ ‖z‖) : annularCutoff ρ₀ ρ₁ ρ₂ ρ₃ z = 0 := by
  rw [annularCutoff_def]
  split_ifs with hc1 hc2 hc3 hc4
  · rfl
  · linarith
  · linarith
  · linarith
  · rfl

/-- Complete properties of the piecewise radial cutoff function `annularCutoff ρ₀ ρ₁ ρ₂ ρ₃` for
$0 < \rho_0 < \rho_1 < \rho_2 < \rho_3$: continuity on $\mathbb{C}$, compact support, avoidance of
$0$ in the topological support, range in $[0, 1]$, value $1$ on the annulus
$\{\rho_1 \le |z| \le \rho_2\}$, and value $0$ for $|z| \le \rho_0$ or $|z| \ge \rho_3$. -/
theorem proposition_annularCutoff {ρ₀ ρ₁ ρ₂ ρ₃ : ℝ} (h₀ : 0 < ρ₀) (h₁ : ρ₀ < ρ₁) (h₂ : ρ₁ < ρ₂)
    (h₃ : ρ₂ < ρ₃) :
    Continuous (annularCutoff ρ₀ ρ₁ ρ₂ ρ₃) ∧
      HasCompactSupport (annularCutoff ρ₀ ρ₁ ρ₂ ρ₃) ∧
      (0 : ℂ) ∉ tsupport (annularCutoff ρ₀ ρ₁ ρ₂ ρ₃) ∧
      (∀ z : ℂ, 0 ≤ annularCutoff ρ₀ ρ₁ ρ₂ ρ₃ z ∧ annularCutoff ρ₀ ρ₁ ρ₂ ρ₃ z ≤ 1) ∧
      (∀ z : ℂ, ρ₁ ≤ ‖z‖ → ‖z‖ ≤ ρ₂ → annularCutoff ρ₀ ρ₁ ρ₂ ρ₃ z = 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ ρ₀ → annularCutoff ρ₀ ρ₁ ρ₂ ρ₃ z = 0) ∧
      (∀ z : ℂ, ρ₃ ≤ ‖z‖ → annularCutoff ρ₀ ρ₁ ρ₂ ρ₃ z = 0) := by
  have hzero_notMem : (0 : ℂ) ∉ tsupport (annularCutoff ρ₀ ρ₁ ρ₂ ρ₃) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 h₀) fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact annularCutoff_eq_zero_of_norm_le hz.le
  exact ⟨continuous_annularCutoff h₁ h₂ h₃, hasCompactSupport_annularCutoff ρ₀ ρ₁ ρ₂ ρ₃,
    hzero_notMem, annularCutoff_mem_Icc h₁ h₂ h₃,
    fun _ hz1 hz2 ↦ annularCutoff_eq_one_of_mem_annulus h₁ hz1 hz2,
    fun _ hz ↦ annularCutoff_eq_zero_of_norm_le hz,
    fun _ hz ↦ annularCutoff_eq_zero_of_le_norm h₂ h₃ hz⟩

end Papers.arxiv_2610_33631
