module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Dai and Andriy Prymak,
   "Sampling discretization of the uniform norm for hyperbolic-cross trigonometric polynomials",
   arXiv:2610.07679v1 (Uniform_discretization_version2.tex), https://arxiv.org/abs/2610.07679v1.
   Original paper copyright (c) 2026 Feng Dai and Andriy Prymak, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2610_07679.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Dimension Obstruction for Hyperbolic-Cross Uniform-Norm Discretization

This module proves the dimension-dependence lower bound for sampling discretization of the uniform
norm on the degree-$1$ hyperbolic-cross trigonometric polynomial space
$\mathcal{T}(1, d) \subset C(\mathbb{T}^d, \mathbb{C})$:

1. **Positive test polynomial**: `cosSqTestPoly d` formalizes
   $F(x) = \prod_{j=1}^d \cos^2(x_j / 2) = 4^{-d} \prod_{j=1}^d (e^{ix_j} + e^{-ix_j} + 2)$,
   proving $F \in \mathcal{T}(1, d)$, $0 \le F \le 1$, and $\|F\|_\infty = F(0) = 1$.
2. **Gaussian decay and superlevel measure bound**: elementary derivative bound
   $\cos(t/2) \le e^{-t^2/8}$ for $|t| \le \pi$, Stirling-type lower bound
   $(d / (2e))^{d/2} \le \Gamma(d/2 + 1)$, and the Haar measure bound on the superlevel set
   $E_B = \{x \in \mathbb{T}^d : \|F(x)\| \ge B^{-1}\}$.
3. **Dimension obstruction and exponential norming-constant growth**: lower bound on $|W|$ in terms
   of $d$, $B$, and $(\dim_{\mathbb{C}} \mathcal{T}(1, d))^2$, the resulting lower bound on
   $\log B$ when $|W| \le C (\dim_{\mathbb{C}} \mathcal{T}(1, d))^2$, and exponential growth
   $B \ge e^{c d}$ whenever the multiplicative factor $C(d)$ grows at most polynomially in $d$.

## Main declarations

- `cosSqTestPoly`, `cosSqTestPoly_mem_hcTrigPolySpace`, `cosSqTestPoly_coe_apply`,
  `norm_cosSqTestPoly`.
- `cos_half_le_exp_neg_sq_div_eight`, `cosSqTestPoly_le_exp_neg_norm_sq`,
  `gamma_half_add_one_ge`.
- `cosSqSuperlevel`, `haarTorus_cosSqSuperlevel_le`.
- `card_normingSet_hcOne_ge`, `log_normingConst_ge_of_card_le`,
  `exists_exp_growth_of_poly_card_bound`.

## Source correspondence

Corresponds to `Uniform_discretization_version2.tex` (`arXiv:2610.07679`):
- Section 1 (lines 671–702, `\label{eq:HC-lower-intro}`, `\label{eq:B-growth-intro}`):
  `card_normingSet_hcOne_ge`, `log_normingConst_ge_of_card_le`,
  `exists_exp_growth_of_poly_card_bound`.
- Section 4 (lines 1032–1124, `\label{thm:HC-obstruction}`, `\label{eq:HC-lower}`,
  `\label{eq:EB-measure}`, `\label{eq:B-growth}`):
  `cosSqTestPoly`, `cos_half_le_exp_neg_sq_div_eight`, `cosSqTestPoly_le_exp_neg_norm_sq`,
  `gamma_half_add_one_ge`, `cosSqSuperlevel`, `haarTorus_cosSqSuperlevel_le`,
  `card_normingSet_hcOne_ge`, `log_normingConst_ge_of_card_le`,
  `exists_exp_growth_of_poly_card_bound`.
-/

namespace Papers.arxiv_2610_07679

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Papers.arxiv_2610_07679

/-! ### 1. The Positive Test Polynomial $F(x) = \prod_{j=1}^d \cos^2(x_j / 2)$ -/

section TestPolynomial

/-- The positive test polynomial
$F(x) = \prod_{j=1}^d \cos^2(x_j / 2) = 4^{-d} \prod_{j=1}^d (e^{ix_j} + e^{-ix_j} + 2)$
on $\mathbb{T}^d$. -/
def cosSqTestPoly (d : ℕ) : C(Torus d, ℂ) :=
  ((4 : ℂ)⁻¹ ^ d) •
    ∏ j : Fin d,
      (trigMonomial (Pi.single j (1 : ℤ)) + trigMonomial (Pi.single j (-1 : ℤ)) +
        (2 : ℂ) • trigMonomial (0 : Fin d → ℤ))

theorem cosSqTestPoly_def (d : ℕ) :
    cosSqTestPoly d =
      ((4 : ℂ)⁻¹ ^ d) •
        ∏ j : Fin d,
          (trigMonomial (Pi.single j (1 : ℤ)) + trigMonomial (Pi.single j (-1 : ℤ)) +
            (2 : ℂ) • trigMonomial (0 : Fin d → ℤ)) :=
  rfl

private lemma trigMonomial_prod_mem_hcOne {d : ℕ} (s : Finset (Fin d)) :
    ∏ j ∈ s,
      (trigMonomial (Pi.single j (1 : ℤ)) + trigMonomial (Pi.single j (-1 : ℤ)) +
        (2 : ℂ) • trigMonomial (0 : Fin d → ℤ)) ∈
      trigPolySpace ((hyperbolicCross 1 d).filter fun k ↦ ∀ j, j ∉ s → k j = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← trigMonomial_zero (d := d)]
    exact trigMonomial_mem_trigPolySpace
      (Finset.mem_filter.mpr ⟨zero_mem_hyperbolicCross le_rfl, fun _ _ ↦ rfl⟩)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨c, hc⟩ := mem_trigPolySpace_iff_exists_sum.mp ih
    rw [hc, Finset.mul_sum]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    have hstep (r : ℤ) (hr : r ∈ ({-1, 0, 1} : Finset ℤ)) :
        trigMonomial (Pi.single a r) * trigMonomial k ∈
          trigPolySpace
            ((hyperbolicCross 1 d).filter fun m ↦ ∀ j, j ∉ insert a s → m j = 0) := by
      rw [← trigMonomial_add]
      refine trigMonomial_mem_trigPolySpace (Finset.mem_filter.mpr ⟨?_, fun j hj ↦ ?_⟩)
      · refine mem_hyperbolicCross_one.mpr fun j ↦ ?_
        by_cases hja : j = a
        · subst hja; simp [hk.2 j ha, hr]
        · simp [Pi.single_eq_of_ne hja, mem_hyperbolicCross_one.mp hk.1 j]
      · have hja : j ≠ a := fun h ↦ hj (h ▸ Finset.mem_insert_self a s)
        have hjs : j ∉ s := fun h ↦ hj (Finset.mem_insert_of_mem h)
        simp [Pi.single_eq_of_ne hja, hk.2 j hjs]
    have h0 := hstep 0 (by simp)
    rw [show Pi.single a (0 : ℤ) = (0 : Fin d → ℤ) by simp] at h0
    have hexp :
        (trigMonomial (Pi.single a (1 : ℤ)) + trigMonomial (Pi.single a (-1 : ℤ)) +
          (2 : ℂ) • trigMonomial (0 : Fin d → ℤ)) * (c k • trigMonomial k) =
        c k • (trigMonomial (Pi.single a (1 : ℤ)) * trigMonomial k) +
          c k • (trigMonomial (Pi.single a (-1 : ℤ)) * trigMonomial k) +
          (2 * c k) • (trigMonomial (0 : Fin d → ℤ) * trigMonomial k) := by
      ext x; simp [smul_eq_mul]; ring
    rw [hexp]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (hstep 1 (by simp)))
        (Submodule.smul_mem _ _ (hstep (-1) (by simp))))
      (Submodule.smul_mem _ _ h0)

/-- The test polynomial $F(x) = \prod_{j=1}^d \cos^2(x_j / 2)$ belongs to $\mathcal{T}(1, d)$. -/
theorem cosSqTestPoly_mem_hcTrigPolySpace (d : ℕ) : cosSqTestPoly d ∈ hcTrigPolySpace 1 d := by
  rw [cosSqTestPoly_def, hcTrigPolySpace_def]
  exact Submodule.smul_mem _ _ <|
    trigPolySpace_mono (Finset.filter_subset _ _) (trigMonomial_prod_mem_hcOne Finset.univ)

private lemma cos_sq_half_complex (t : ℝ) :
    (4 : ℂ)⁻¹ * (Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (Complex.I * -(t : ℂ)) + 2) =
      (((Real.cos (t / 2)) ^ 2 : ℝ) : ℂ) := by
  have hcos :
      Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (Complex.I * -(t : ℂ)) =
        2 * (Real.cos t : ℂ) := by
    rw [show (Real.cos t : ℂ) = Complex.cos (t : ℂ) from Complex.ofReal_cos t, Complex.cos,
      show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
      show Complex.I * -(t : ℂ) = -(t : ℂ) * Complex.I by ring]
    ring
  have hhalf : (Real.cos (t / 2)) ^ 2 = (Real.cos t + 1) / 2 := by
    have h2 := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    linarith
  rw [hcos, hhalf]; push_cast; ring

/-- Evaluation of `cosSqTestPoly d` on real coordinates equals $\prod_{j=1}^d \cos^2(x_j / 2)$. -/
theorem cosSqTestPoly_coe_apply {d : ℕ} (x : Fin d → ℝ) :
    cosSqTestPoly d (fun j ↦ (x j : Torus1)) =
      ((∏ j : Fin d, (Real.cos (x j / 2)) ^ 2 : ℝ) : ℂ) := by
  rw [cosSqTestPoly_def]
  simp only [ContinuousMap.smul_apply, ContinuousMap.coe_prod, Finset.prod_apply,
    ContinuousMap.add_apply, smul_eq_mul, trigMonomial_coe_apply]
  rw [show (4 : ℂ)⁻¹ ^ d = ∏ _j : Fin d, (4 : ℂ)⁻¹ by simp,
    ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsum (r : ℤ) :
      ∑ i : Fin d, ((Pi.single (M := fun _ : Fin d ↦ ℤ) j r i : ℤ) : ℂ) * (x i : ℂ) =
        (r : ℂ) * (x j : ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsum 1, hsum (-1)]
  simpa using cos_sq_half_complex (x j)

private lemma exists_real_lift_torus {d : ℕ} (x : Torus d) :
    ∃ y : Fin d → ℝ, (fun j ↦ (y j : Torus1)) = x := by
  have hlift : ∀ j : Fin d, ∃ r : ℝ, (r : Torus1) = x j :=
    fun j ↦ QuotientAddGroup.mk_surjective (x j)
  choose y hy using hlift
  exact ⟨y, funext hy⟩

/-- The real part of `cosSqTestPoly d x` is nonnegative for every $x \in \mathbb{T}^d$. -/
theorem cosSqTestPoly_re_nonneg {d : ℕ} (x : Torus d) : 0 ≤ (cosSqTestPoly d x).re := by
  obtain ⟨y, rfl⟩ := exists_real_lift_torus x
  rw [cosSqTestPoly_coe_apply, Complex.ofReal_re]
  exact Finset.prod_nonneg fun j _ ↦ sq_nonneg _

/-- `cosSqTestPoly d x` is real-valued for every $x \in \mathbb{T}^d$. -/
theorem cosSqTestPoly_im {d : ℕ} (x : Torus d) : (cosSqTestPoly d x).im = 0 := by
  obtain ⟨y, rfl⟩ := exists_real_lift_torus x
  rw [cosSqTestPoly_coe_apply, Complex.ofReal_im]

/-- Evaluation at the origin gives $F(0) = 1$. -/
theorem cosSqTestPoly_eval_zero (d : ℕ) : cosSqTestPoly d 0 = 1 := by
  rw [show (0 : Torus d) = fun j ↦ ((0 : ℝ) : Torus1) from rfl, cosSqTestPoly_coe_apply]
  simp

/-- Pointwise bound $\|F(x)\| \le 1$ on $\mathbb{T}^d$. -/
theorem norm_cosSqTestPoly_le_one {d : ℕ} (x : Torus d) : ‖cosSqTestPoly d x‖ ≤ 1 := by
  obtain ⟨y, rfl⟩ := exists_real_lift_torus x
  rw [cosSqTestPoly_coe_apply, Complex.norm_real,
    Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ sq_nonneg _)]
  exact Finset.prod_le_one₀ (fun j _ ↦ sq_nonneg _) fun j _ ↦ Real.cos_sq_le_one (y j / 2)

/-- The uniform norm of `cosSqTestPoly d` on $\mathbb{T}^d$ equals $1$. -/
theorem norm_cosSqTestPoly (d : ℕ) : ‖cosSqTestPoly d‖ = 1 := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ norm_cosSqTestPoly_le_one x
  · simpa [cosSqTestPoly_eval_zero] using (cosSqTestPoly d).norm_coe_le_norm 0

end TestPolynomial

/-! ### 2. Gaussian Cosine Bound, Gamma Estimate, and Superlevel Measure -/

section MeasureEstimate

/-- Elementary Gaussian upper bound $\cos(t / 2) \le e^{-t^2 / 8}$ for $|t| \le \pi$. -/
theorem cos_half_le_exp_neg_sq_div_eight {t : ℝ} (ht : |t| ≤ Real.pi) :
    Real.cos (t / 2) ≤ Real.exp (-(t ^ 2) / 8) := by
  set u : ℝ := |t| / 2
  have hu0 : 0 ≤ u := div_nonneg (abs_nonneg t) two_pos.le
  have hu_pi : u ≤ Real.pi / 2 := div_le_div_of_nonneg_right ht two_pos.le
  have hcos_eq : Real.cos (t / 2) = Real.cos u := by
    rcases le_total 0 t with h | h
    · simp [u, abs_of_nonneg h]
    · rw [← Real.cos_neg]; simp [u, abs_of_nonpos h, neg_div]
  rw [hcos_eq, show -(t ^ 2) / 8 = -(u ^ 2 / 2) by simp only [u, div_pow, sq_abs]; ring]
  have hsin_ge : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), x * Real.cos x - Real.sin x ≤ 0 := by
    let h : ℝ → ℝ := fun x ↦ x * Real.cos x - Real.sin x
    have hh_deriv : ∀ x, HasDerivAt h (-x * Real.sin x) x := fun x ↦ by
      have h1 : HasDerivAt h (1 * Real.cos x + x * (-Real.sin x) - Real.cos x) x :=
        ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)).sub (Real.hasDerivAt_sin x)
      exact (by ring : 1 * Real.cos x + x * (-Real.sin x) - Real.cos x = -x * Real.sin x) ▸ h1
    have hanti : AntitoneOn h (Set.Icc 0 (Real.pi / 2)) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (Real.pi / 2))
        (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hh_deriv x).hasDerivWithinAt) fun x hx ↦ by
          rw [interior_Icc] at hx
          have hsin_nn : 0 ≤ Real.sin x :=
            Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (hx.2.le.trans (by linarith [Real.pi_pos]))
          nlinarith [hx.1]
    intro x hx
    simpa [h] using hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ hx hx.1
  let g : ℝ → ℝ := fun x ↦ Real.exp (x ^ 2 / 2) * Real.cos x
  have hg_deriv : ∀ x, HasDerivAt g (Real.exp (x ^ 2 / 2) * (x * Real.cos x - Real.sin x)) x :=
    fun x ↦ by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        simpa [show ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x by ring] using
          (hasDerivAt_pow 2 x).div_const 2
      have hmul : HasDerivAt g
          (Real.exp (x ^ 2 / 2) * x * Real.cos x + Real.exp (x ^ 2 / 2) * (-Real.sin x)) x :=
        (hsq.exp).mul (Real.hasDerivAt_cos x)
      exact hmul.congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Set.Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (Real.pi / 2))
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).hasDerivWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hsin_ge x ⟨hx.1.le, hx.2.le⟩)
  have hgu : Real.exp (u ^ 2 / 2) * Real.cos u ≤ 1 := by
    simpa [g] using hg_anti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hu0, hu_pi⟩ hu0
  rw [Real.exp_neg, ← one_div, le_div_iff₀' (Real.exp_pos _)]
  exact hgu

/-- Gaussian upper bound on `cosSqTestPoly d` in the fundamental cube $[-\pi, \pi)^d$. -/
theorem cosSqTestPoly_le_exp_neg_norm_sq {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ j, x j ∈ Set.Ico (-Real.pi) Real.pi) :
    ‖cosSqTestPoly d (fun j ↦ (x j : Torus1))‖ ≤ Real.exp (-(∑ j : Fin d, (x j) ^ 2) / 4) := by
  rw [cosSqTestPoly_coe_apply, Complex.norm_real,
    Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ sq_nonneg _),
    show Real.exp (-(∑ j : Fin d, (x j) ^ 2) / 4) = ∏ j : Fin d, Real.exp (-((x j) ^ 2) / 4) by
      rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]]
  refine Finset.prod_le_prod₀ (fun j _ ↦ sq_nonneg _) fun j _ ↦ ?_
  have hxj := hx j
  have hcos_nn : 0 ≤ Real.cos (x j / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
  calc
    (Real.cos (x j / 2)) ^ 2 ≤ (Real.exp (-((x j) ^ 2) / 8)) ^ 2 :=
      pow_le_pow_left₀ hcos_nn (cos_half_le_exp_neg_sq_div_eight (abs_le.mpr ⟨hxj.1, hxj.2.le⟩)) 2
    _ = Real.exp (-((x j) ^ 2) / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma one_add_inv_rpow_le_exp {x : ℝ} (hx : 0 < x) :
    (1 + x⁻¹) ^ x ≤ Real.exp 1 := by
  have h1 : 0 < 1 + x⁻¹ := by positivity
  rw [← Real.exp_log h1, ← Real.exp_mul]
  refine Real.exp_le_exp.mpr ?_
  have hlog : Real.log (1 + x⁻¹) ≤ x⁻¹ := by linarith [Real.log_le_sub_one_of_pos h1]
  calc
    Real.log (1 + x⁻¹) * x ≤ x⁻¹ * x := mul_le_mul_of_nonneg_right hlog hx.le
    _ = 1 := inv_mul_cancel₀ hx.ne'

/-- Stirling-type lower bound $(d / (2e))^{d/2} \le \Gamma(d/2 + 1)$ for all $d \ge 1$. -/
theorem gamma_half_add_one_ge {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) / (2 * Real.exp 1)) ^ ((d : ℝ) / 2) ≤ Real.Gamma ((d : ℝ) / 2 + 1) := by
  induction d using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => omega
    | 1 =>
      have hgamma : Real.Gamma ((1 : ℝ) / 2 + 1) = √Real.pi / 2 := by
        rw [Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]; ring
      rw [Nat.cast_one, hgamma, ← Real.sqrt_eq_rpow]
      have hsq : (1 : ℝ) / (2 * Real.exp 1) ≤ Real.pi / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_gt_three, Real.exp_one_gt_two]
      calc
        √(1 / (2 * Real.exp 1)) ≤ √(Real.pi / 4) := Real.sqrt_le_sqrt hsq
        _ = √Real.pi / 2 := by
          rw [Real.sqrt_div Real.pi_pos.le,
            show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
    | 2 =>
      have hg2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
        rw [show (2 : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp
      rw [Nat.cast_two, hg2, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
        show (2 : ℝ) / (2 * Real.exp 1) = (Real.exp 1)⁻¹ by field_simp [(Real.exp_pos 1).ne']]
      exact inv_le_one_of_one_le₀ (by linarith [Real.exp_one_gt_two])
    | k + 3 =>
      set m : ℕ := k + 1
      have hih := ih m (by omega) (Nat.succ_le_succ (Nat.zero_le k))
      set x : ℝ := (m : ℝ) / 2
      have hx : 0 < x := by positivity
      rw [show ((k + 3 : ℕ) : ℝ) / 2 = x + 1 by simp only [x, m]; push_cast; ring,
        Real.Gamma_add_one (by positivity),
        show ((k + 3 : ℕ) : ℝ) / (2 * Real.exp 1) = (x + 1) / Real.exp 1 by
          simp only [x, m]; push_cast; ring,
        Real.rpow_add (by positivity), Real.rpow_one]
      rw [show (m : ℝ) / (2 * Real.exp 1) = x / Real.exp 1 by simp only [x]; ring] at hih
      have hratio : ((x + 1) / Real.exp 1) ^ x = (1 + x⁻¹) ^ x * (x / Real.exp 1) ^ x := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp [hx.ne', (Real.exp_pos 1).ne']
      rw [hratio]
      have hexp := one_add_inv_rpow_le_exp hx
      calc
        (1 + x⁻¹) ^ x * (x / Real.exp 1) ^ x * ((x + 1) / Real.exp 1)
            ≤ Real.exp 1 * (x / Real.exp 1) ^ x * ((x + 1) / Real.exp 1) := by gcongr
        _ = (x + 1) * (x / Real.exp 1) ^ x := by field_simp [(Real.exp_pos 1).ne']
        _ ≤ (x + 1) * Real.Gamma (x + 1) := by gcongr

/-- The superlevel set $E_B = \{x \in \mathbb{T}^d : \|F(x)\| \ge B^{-1}\}$. -/
def cosSqSuperlevel (d : ℕ) (B : ℝ) : Set (Torus d) :=
  {x : Torus d | B⁻¹ ≤ ‖cosSqTestPoly d x‖}

theorem cosSqSuperlevel_def (d : ℕ) (B : ℝ) :
    cosSqSuperlevel d B = {x : Torus d | B⁻¹ ≤ ‖cosSqTestPoly d x‖} :=
  rfl

@[simp, grind =]
theorem mem_cosSqSuperlevel {d : ℕ} {B : ℝ} {x : Torus d} :
    x ∈ cosSqSuperlevel d B ↔ B⁻¹ ≤ ‖cosSqTestPoly d x‖ :=
  Iff.rfl

private lemma measurableSet_cosSqSuperlevel (d : ℕ) (B : ℝ) :
    MeasurableSet (cosSqSuperlevel d B) :=
  (isClosed_le continuous_const (cosSqTestPoly d).continuous.norm).measurableSet

private lemma measurePreserving_mk_torus (d : ℕ) :
    MeasurePreserving (fun x : Fin d → ℝ ↦ (fun j ↦ (x j : Torus1)))
      ((ENNReal.ofReal (2 * Real.pi)⁻¹ ^ d) •
        (volume.restrict (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (-Real.pi) Real.pi)))
      (haarTorus d) := by
  let μ₁ : Measure ℝ :=
    ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  have h1 : MeasurePreserving ((↑) : ℝ → Torus1) μ₁ haarTorus1 := by
    have hmk := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hmk
    have hsmul := hmk.smul_measure (ENNReal.ofReal (2 * Real.pi)⁻¹)
    have hvol : ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume : Measure Torus1) = haarTorus1 := by
      rw [haarTorus1_def, AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
        ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
        ENNReal.ofReal_one, one_smul]
    rwa [hvol] at hsmul
  have hfin1 : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    have hIoc : volume (Set.Ioc (-Real.pi) Real.pi) < ⊤ := by simp
    simp only [μ₁, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIoc
  have hpi := MeasureTheory.measurePreserving_pi
    (fun _ : Fin d ↦ μ₁) (fun _ : Fin d ↦ haarTorus1) (fun _ ↦ h1)
  have hmeas_eq :
      Measure.pi (fun _ : Fin d ↦ μ₁) =
        (ENNReal.ofReal (2 * Real.pi)⁻¹ ^ d) •
          (volume.restrict (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (-Real.pi) Real.pi)) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, volume_pi_pi]
    simp only [μ₁, smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (hs i)).symm
  rw [haarTorus_def]
  rwa [hmeas_eq] at hpi

/-- Upper bound on the Haar measure of the superlevel set $E_B$:
$\mu_d(E_B) \le \bigl(\frac{2 e \log B}{\pi d}\bigr)^{d/2}$ for $d \ge 1$ and $B > 1$. -/
theorem haarTorus_cosSqSuperlevel_le {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 1 < B) :
    (haarTorus d).real (cosSqSuperlevel d B) ≤
      (2 * Real.exp 1 * Real.log B / (Real.pi * (d : ℝ))) ^ ((d : ℝ) / 2) := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hBpos : 0 < B := lt_trans zero_lt_one hB
  have hlogB : 0 < Real.log B := Real.log_pos hB
  set r : ℝ := 2 * √(Real.log B)
  have hr_nn : 0 ≤ r := by positivity
  set cube : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ioc (-Real.pi) Real.pi
  set pre : Set (Fin d → ℝ) :=
    (fun x : Fin d → ℝ ↦ (fun j ↦ (x j : Torus1))) ⁻¹' cosSqSuperlevel d B
  have hmp := measurePreserving_mk_torus d
  have hpre_eq :
      haarTorus d (cosSqSuperlevel d B) =
        (ENNReal.ofReal (2 * Real.pi)⁻¹ ^ d) * volume (pre ∩ cube) := by
    rw [← hmp.measure_preimage (measurableSet_cosSqSuperlevel d B).nullMeasurableSet,
      smul_apply, smul_eq_mul,
      Measure.restrict_apply (hmp.measurable (measurableSet_cosSqSuperlevel d B))]
  have hsub_ball :
      pre ∩ cube ⊆
        (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
    intro x ⟨hxpre, hxcube⟩
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ j : Fin d, (x j) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun j _ ↦ Real.norm_eq_abs _ ▸ sq_abs (x j)
    have hF_bound : ‖cosSqTestPoly d (fun j ↦ (x j : Torus1))‖ ≤
        Real.exp (-(∑ j : Fin d, (x j) ^ 2) / 4) := by
      have hneg_mem : ∀ j, (-x j) ∈ Set.Ico (-Real.pi) Real.pi := fun j ↦ by
        have hj := hxcube j (Set.mem_univ j)
        exact ⟨by linarith [hj.2], by linarith [hj.1]⟩
      have hF_neg :
          cosSqTestPoly d (fun j ↦ ((-x j : ℝ) : Torus1)) =
            cosSqTestPoly d (fun j ↦ (x j : Torus1)) := by
        rw [cosSqTestPoly_coe_apply, cosSqTestPoly_coe_apply]
        simp [neg_div]
      have hbound := cosSqTestPoly_le_exp_neg_norm_sq hneg_mem
      rw [hF_neg] at hbound
      simpa [neg_sq] using hbound
    have hBinv : B⁻¹ ≤ Real.exp (-(∑ j : Fin d, (x j) ^ 2) / 4) := le_trans hxpre hF_bound
    rw [show B⁻¹ = Real.exp (-Real.log B) by rw [Real.exp_neg, Real.exp_log hBpos],
      Real.exp_le_exp] at hBinv
    have hsum_le : ∑ j : Fin d, (x j) ^ 2 ≤ r ^ 2 := by
      have hr2 : r ^ 2 = 4 * Real.log B := by simp only [r, mul_pow, Real.sq_sqrt hlogB.le]; ring
      linarith
    rw [← hnorm_sq] at hsum_le
    exact le_of_sq_le_sq hsum_le hr_nn
  have hvol_le :
      volume (pre ∩ cube) ≤
        ENNReal.ofReal r ^ d * ENNReal.ofReal (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    calc
      volume (pre ∩ cube)
          ≤ volume ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := measure_mono hsub_ball
      _ = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) :=
        (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
          Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
      _ = ENNReal.ofReal r ^ d * ENNReal.ofReal (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
        simpa [Fintype.card_fin] using
          EuclideanSpace.volume_closedBall (Fin d) (0 : EuclideanSpace ℝ (Fin d)) r
  have hgamma_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hhaar_enn :
      haarTorus d (cosSqSuperlevel d B) ≤
        ENNReal.ofReal
          ((2 * Real.pi)⁻¹ ^ d * r ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) := by
    rw [hpre_eq]
    calc
      ENNReal.ofReal (2 * Real.pi)⁻¹ ^ d * volume (pre ∩ cube)
          ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ ^ d *
              (ENNReal.ofReal r ^ d *
                ENNReal.ofReal (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) := by gcongr
      _ = ENNReal.ofReal
            ((2 * Real.pi)⁻¹ ^ d * r ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hr_nn,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hreal_le :
      (haarTorus d).real (cosSqSuperlevel d B) ≤
        (2 * Real.pi)⁻¹ ^ d * r ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hhaar_enn).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hgamma_ge := gamma_half_add_one_ge hd
  have hstep1 :
      (2 * Real.pi)⁻¹ ^ d * r ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) ≤
        (2 * Real.pi)⁻¹ ^ d * r ^ d *
          (√Real.pi ^ d / ((d : ℝ) / (2 * Real.exp 1)) ^ ((d : ℝ) / 2)) := by
    gcongr
  have hnum_eq :
      (2 * Real.pi)⁻¹ ^ d * r ^ d * √Real.pi ^ d = (Real.log B / Real.pi) ^ ((d : ℝ) / 2) := by
    have hcomb : (2 * Real.pi)⁻¹ ^ d * r ^ d * √Real.pi ^ d =
        ((2 * Real.pi)⁻¹ * r * √Real.pi) ^ d := by
      rw [← mul_pow, ← mul_pow]
    have hbase : (2 * Real.pi)⁻¹ * r * √Real.pi = √(Real.log B / Real.pi) := by
      rw [Real.sqrt_div hlogB.le, show r = 2 * √(Real.log B) from rfl]
      have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hsqrt_ne, Real.pi_pos.ne']
      linarith [hsq]
    rw [hcomb, hbase, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hfinal_eq :
      (2 * Real.pi)⁻¹ ^ d * r ^ d *
        (√Real.pi ^ d / ((d : ℝ) / (2 * Real.exp 1)) ^ ((d : ℝ) / 2)) =
      (2 * Real.exp 1 * Real.log B / (Real.pi * (d : ℝ))) ^ ((d : ℝ) / 2) := by
    rw [mul_div_assoc', hnum_eq, ← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', (by positivity : (d : ℝ) ≠ 0)]
  exact hreal_le.trans (hstep1.trans_eq hfinal_eq)

end MeasureEstimate

/-! ### 3. Dimension Obstruction Theorem and Exponential Norming-Constant Growth -/

section DimensionObstruction

/-- Lower bound on the cardinality of any uniform-norm norming set for $\mathcal{T}(1, d)$:
for $d \ge 1$ and $B > 1$, every finite norming set $W \subset \mathbb{T}^d$ with constant $B$
satisfies
$$|W| \ge \left(\frac{\pi d}{2 e \log B}\right)^{d/2}
  = \left(\frac{\pi d}{162 e \log B}\right)^{d/2} (\dim_{\mathbb{C}} \mathcal{T}(1, d))^2.$$ -/
theorem card_normingSet_hcOne_ge {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 1 < B)
    {W : Finset (Torus d)}
    (hW : IsNormingSet (hcTrigPolySpace 1 d : Set C(Torus d, ℂ)) W B) :
    (Real.pi * (d : ℝ) / (2 * Real.exp 1 * Real.log B)) ^ ((d : ℝ) / 2) ≤ (W.card : ℝ) ∧
      (Real.pi * (d : ℝ) / (2 * Real.exp 1 * Real.log B)) ^ ((d : ℝ) / 2) =
        (Real.pi * (d : ℝ) / (162 * Real.exp 1 * Real.log B)) ^ ((d : ℝ) / 2) *
          ((Module.finrank ℂ (hcTrigPolySpace 1 d) : ℝ) ^ 2) := by
  have hBpos : 0 < B := lt_trans zero_lt_one hB
  have hlogB : 0 < Real.log B := Real.log_pos hB
  have hW_ne : W.Nonempty := isNormingSet_hcTrigPolySpace_nonempty le_rfl hW
  have hcover :
      (Set.univ : Set (Torus d)) ⊆
        ⋃ w ∈ W, (fun x : Torus d ↦ w - x) ⁻¹' cosSqSuperlevel d B := by
    intro a _
    have htrans : translateFun a (cosSqTestPoly d) ∈ hcTrigPolySpace 1 d :=
      isTranslationInvariant_hcTrigPolySpace 1 d (cosSqTestPoly d)
        (cosSqTestPoly_mem_hcTrigPolySpace d) a
    have hnorm := hW (translateFun a (cosSqTestPoly d)) htrans
    rw [norm_translateFun, norm_cosSqTestPoly] at hnorm
    obtain ⟨w, hwW, hw_max⟩ := exists_norm_eq_supNormOn hW_ne (translateFun a (cosSqTestPoly d))
    rw [← hw_max, translateFun_apply] at hnorm
    exact Set.mem_biUnion hwW <|
      mem_cosSqSuperlevel.mpr ((inv_le_iff_one_le_mul₀' hBpos).mpr hnorm)
  have hvol_cover : (1 : ℝ) ≤ (W.card : ℝ) * (haarTorus d).real (cosSqSuperlevel d B) := by
    calc
      (1 : ℝ) = (haarTorus d).real Set.univ := by simp [Measure.real_def]
      _ ≤ (haarTorus d).real
            (⋃ w ∈ W, (fun x : Torus d ↦ w - x) ⁻¹' cosSqSuperlevel d B) :=
        measureReal_mono hcover (measure_ne_top _ _)
      _ ≤ ∑ w ∈ W,
            (haarTorus d).real ((fun x : Torus d ↦ w - x) ⁻¹' cosSqSuperlevel d B) :=
        measureReal_biUnion_finset_le W _
      _ = ∑ _w ∈ W, (haarTorus d).real (cosSqSuperlevel d B) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Measure.real_def, Measure.real_def,
          (measurePreserving_sub_left_haarTorus w).measure_preimage
            (measurableSet_cosSqSuperlevel d B).nullMeasurableSet]
      _ = (W.card : ℝ) * (haarTorus d).real (cosSqSuperlevel d B) := by simp
  have hprod_ge :
      (1 : ℝ) ≤
        (W.card : ℝ) * (2 * Real.exp 1 * Real.log B / (Real.pi * (d : ℝ))) ^ ((d : ℝ) / 2) :=
    hvol_cover.trans (mul_le_mul_of_nonneg_left (haarTorus_cosSqSuperlevel_le hd hB)
      (Nat.cast_nonneg _))
  have hpos_rhs : 0 < (2 * Real.exp 1 * Real.log B / (Real.pi * (d : ℝ))) ^ ((d : ℝ) / 2) := by
    positivity
  have hcard_lb :
      (Real.pi * (d : ℝ) / (2 * Real.exp 1 * Real.log B)) ^ ((d : ℝ) / 2) ≤ (W.card : ℝ) := by
    have hinv :
        (Real.pi * (d : ℝ) / (2 * Real.exp 1 * Real.log B)) ^ ((d : ℝ) / 2) =
          ((2 * Real.exp 1 * Real.log B / (Real.pi * (d : ℝ))) ^ ((d : ℝ) / 2))⁻¹ := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    rw [hinv, inv_le_iff_one_le_mul₀' hpos_rhs]
    simpa [mul_comm] using hprod_ge
  have hid :
      (Real.pi * (d : ℝ) / (2 * Real.exp 1 * Real.log B)) ^ ((d : ℝ) / 2) =
        (Real.pi * (d : ℝ) / (162 * Real.exp 1 * Real.log B)) ^ ((d : ℝ) / 2) *
          ((Module.finrank ℂ (hcTrigPolySpace 1 d) : ℝ) ^ 2) := by
    rw [finrank_complex_hcTrigPolySpace_one]
    have h3 : (((3 ^ d : ℕ) : ℝ) ^ 2) = (81 : ℝ) ^ ((d : ℝ) / 2) := by
      push_cast
      rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        show (4 : ℝ) * ((d : ℝ) / 2) = ((2 * d : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul']
    rw [h3, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp [(Real.exp_pos 1).ne', hlogB.ne']
    ring
  exact ⟨hcard_lb, hid⟩

/-- Lower bound on $\log B$ when the norming-set cardinality is at most
$C (\dim_{\mathbb{C}} \mathcal{T}(1, d))^2$:
$$\log B \ge \frac{\pi d}{162 e \, C^{2/d}}.$$ -/
theorem log_normingConst_ge_of_card_le {d : ℕ} (hd : 1 ≤ d) {B C : ℝ} (hB : 1 < B) (hC : 0 < C)
    {W : Finset (Torus d)}
    (hW : IsNormingSet (hcTrigPolySpace 1 d : Set C(Torus d, ℂ)) W B)
    (hcard : (W.card : ℝ) ≤ C * (Module.finrank ℂ (hcTrigPolySpace 1 d) : ℝ) ^ 2) :
    Real.pi * (d : ℝ) / (162 * Real.exp 1 * C ^ ((2 : ℝ) / (d : ℝ))) ≤ Real.log B := by
  have hlogB : 0 < Real.log B := Real.log_pos hB
  obtain ⟨hlb, hid⟩ := card_normingSet_hcOne_ge hd hB hW
  rw [hid] at hlb
  have hdim_pos : (0 : ℝ) < (Module.finrank ℂ (hcTrigPolySpace 1 d) : ℝ) ^ 2 := by
    rw [finrank_complex_hcTrigPolySpace_one]; positivity
  have hpow_le :
      (Real.pi * (d : ℝ) / (162 * Real.exp 1 * Real.log B)) ^ ((d : ℝ) / 2) ≤ C :=
    le_of_mul_le_mul_right (hlb.trans hcard) hdim_pos
  have hraised := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ))
  rw [← Real.rpow_mul (by positivity),
    show ((d : ℝ) / 2) * (2 / (d : ℝ)) = 1 by field_simp [(by positivity : (d : ℝ) ≠ 0)],
    Real.rpow_one, div_le_iff₀ (by positivity)] at hraised
  have hCpow_pos : 0 < C ^ ((2 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hC _
  rw [div_le_iff₀ (by positivity)]
  calc
    Real.pi * (d : ℝ) ≤ C ^ ((2 : ℝ) / (d : ℝ)) * (162 * Real.exp 1 * Real.log B) := hraised
    _ = Real.log B * (162 * Real.exp 1 * C ^ ((2 : ℝ) / (d : ℝ))) := by ring

/-- If the multiplicative overhead $C(d)$ over $(\dim_{\mathbb{C}} \mathcal{T}(1, d))^2$ is bounded
by a polynomial $A d^k$, then the norming constant grows exponentially with the dimension:
there exists an absolute constant $c > 0$ (independent of $A, k$) and a threshold $D_0$ such that
$B \ge e^{c d}$ for all $d \ge D_0$. -/
theorem exists_exp_growth_of_poly_card_bound :
    ∃ c > 0, ∀ {A : ℝ}, 0 < A → ∀ k : ℕ, ∃ D₀ : ℕ, ∀ {d : ℕ}, D₀ ≤ d →
      ∀ {B : ℝ}, 1 < B → ∀ {W : Finset (Torus d)},
        IsNormingSet (hcTrigPolySpace 1 d : Set C(Torus d, ℂ)) W B →
        (W.card : ℝ) ≤ A * (d : ℝ) ^ k * (Module.finrank ℂ (hcTrigPolySpace 1 d) : ℝ) ^ 2 →
        Real.exp (c * (d : ℝ)) ≤ B := by
  refine ⟨Real.pi / (324 * Real.exp 1), by positivity, fun {A} hA k ↦ ?_⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set M : ℝ := max (Real.log A) 0
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (max 1 (4 * (M + 4 * (k : ℝ) ^ 2 / Real.log 2) / Real.log 2))
  have hD₀_ge1 : 1 ≤ D₀ := by
    have : (1 : ℝ) < (D₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hD₀
    exact_mod_cast this.le
  refine ⟨D₀, fun {d} hd {B} hB {W} hW hcard ↦ ?_⟩
  have hd1 : 1 ≤ d := le_trans hD₀_ge1 hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set C : ℝ := A * (d : ℝ) ^ k
  have hC_pos : 0 < C := by positivity
  have hlogB_lb := log_normingConst_ge_of_card_le hd1 hB hC_pos hW hcard
  have hCpow_le_two : C ^ ((2 : ℝ) / (d : ℝ)) ≤ 2 := by
    have hlog_bound : (2 : ℝ) / (d : ℝ) * Real.log C ≤ Real.log 2 := by
      have hlogC : Real.log C = Real.log A + (k : ℝ) * Real.log (d : ℝ) := by
        rw [show C = A * (d : ℝ) ^ k from rfl, Real.log_mul hA.ne' (by positivity), Real.log_pow]
      have hlogd : Real.log (d : ℝ) ≤ 2 * √(d : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hd_pos)
        have h2 : Real.log (d : ℝ) = 2 * Real.log (√(d : ℝ)) := by
          rw [Real.log_sqrt hd_pos.le]; ring
        linarith
      have hkd : (k : ℝ) * Real.log (d : ℝ) ≤ 2 * (k : ℝ) * √(d : ℝ) := by
        nlinarith [hlogd, Nat.cast_nonneg (α := ℝ) k]
      have hquad : 2 * (k : ℝ) * √(d : ℝ) ≤ 4 * (k : ℝ) ^ 2 / Real.log 2 +
          (Real.log 2 / 4) * (d : ℝ) := by
        set a : ℝ := 2 * (k : ℝ) / √(Real.log 2)
        set b : ℝ := (√(Real.log 2) / 2) * √(d : ℝ)
        have hs1 : √(Real.log 2) ≠ 0 := (Real.sqrt_pos.mpr hlog2).ne'
        have ha2 : a ^ 2 = 4 * (k : ℝ) ^ 2 / Real.log 2 := by
          simp only [a, div_pow, mul_pow, Real.sq_sqrt hlog2.le]; ring
        have hb2 : b ^ 2 = (Real.log 2 / 4) * (d : ℝ) := by
          simp only [b, mul_pow, div_pow, Real.sq_sqrt hlog2.le, Real.sq_sqrt hd_pos.le]; ring
        have hab : 2 * a * b = 2 * (k : ℝ) * √(d : ℝ) := by
          simp only [a, b]; field_simp [hs1]
        nlinarith [sq_nonneg (a - b), ha2, hb2, hab]
      have hd_gt : 4 * (M + 4 * (k : ℝ) ^ 2 / Real.log 2) / Real.log 2 < (d : ℝ) := by
        have h1 : (D₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have h2 : 4 * (M + 4 * (k : ℝ) ^ 2 / Real.log 2) / Real.log 2 < (D₀ : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) hD₀
        linarith
      have hM_term : 2 * (M + 4 * (k : ℝ) ^ 2 / Real.log 2) ≤ (Real.log 2 / 2) * (d : ℝ) := by
        have hmul : 4 * (M + 4 * (k : ℝ) ^ 2 / Real.log 2) < (d : ℝ) * Real.log 2 :=
          (div_lt_iff₀ hlog2).mp hd_gt
        linarith
      have hlogA_le : Real.log A ≤ M := le_max_left _ _
      rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]
      linarith [hlogC, hlogA_le, hkd, hquad, hM_term]
    rw [← Real.exp_log (Real.rpow_pos_of_pos hC_pos _)]
    calc
      Real.exp (Real.log (C ^ ((2 : ℝ) / (d : ℝ))))
          = Real.exp ((2 : ℝ) / (d : ℝ) * Real.log C) := by rw [Real.log_rpow hC_pos]
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlog_bound
      _ = 2 := Real.exp_log two_pos
  rw [← Real.exp_log (lt_trans zero_lt_one hB)]
  refine Real.exp_le_exp.mpr ?_
  calc
    Real.pi / (324 * Real.exp 1) * (d : ℝ)
        = Real.pi * (d : ℝ) / (162 * Real.exp 1 * 2) := by ring
    _ ≤ Real.pi * (d : ℝ) / (162 * Real.exp 1 * C ^ ((2 : ℝ) / (d : ℝ))) := by gcongr
    _ ≤ Real.log B := hlogB_lb

end DimensionObstruction

end

end

end Papers.arxiv_2610_07679
