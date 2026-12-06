module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.Modular.LevelTwoDomain
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.NumberTheory.ModularForms.Degeneracy

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Unary Theta Shadow and Weight-3/2 Modularity

This module formalizes the odd periodic character $\psi$ modulo $8$, the partial theta series
$\vartheta_\psi(z)$, the unary weight-$3/2$ theta shadow $\Theta_\psi(z)$, and the half-integral
weight modularity and cusp behavior of $\Theta_\psi(z)$ on the theta group
`ModularGroup.GammaTheta` ($\Gamma_\theta$) and its conjugate
`CongruenceSubgroup.conjGL (CongruenceSubgroup.Gamma1 16) (TauCeti.scaleGL 2)`
($\Gamma_\Theta = D^{-1} \Gamma_1(16) D \cap \mathrm{SL}_2(\mathbb{Z})$).

## Main declarations

- `Papers.«arxiv-2606.11011».psi`, `Papers.«arxiv-2606.11011».gaussSum_psi`:
  the odd periodic character $\psi$ modulo $8$ and its exact Gauss sum evaluation.
- `Papers.«arxiv-2606.11011».varthetaPsi`, `Papers.«arxiv-2606.11011».thetaShadowPsi`:
  the partial theta series $\vartheta_\psi$ and unary shadow $\Theta_\psi$, with summability,
  holomorphy on $\mathbb{H}$, exponential decay at $i\infty$, and nonvanishing at $i$.
- `Papers.«arxiv-2606.11011».thetaShadowPsi_add_two`,
  `Papers.«arxiv-2606.11011».thetaShadowPsi_S`,
  `Papers.«arxiv-2606.11011».thetaShadowPsi_S_smul`:
  the $T^2$ and $S$ transformation laws via the two-variable Jacobi theta functional equation.
- `Papers.«arxiv-2606.11011».mem_GammaTheta_iff_even`,
  `Papers.«arxiv-2606.11011».gammaTheta_eq_closure`,
  `Papers.«arxiv-2606.11011».gammaThetaConj`,
  `Papers.«arxiv-2606.11011».mem_gammaThetaConj_iff`,
  `Papers.«arxiv-2606.11011».conjByD`:
  the parity/generator characterizations of `ModularGroup.GammaTheta` and the conjugation
  homomorphism from `CongruenceSubgroup.conjGL (CongruenceSubgroup.Gamma1 16) (TauCeti.scaleGL 2)`
  into `SL(2, ℤ)` built via `TauCeti.conjScale 2`.
- `Papers.«arxiv-2606.11011».exists_unique_multiplier_gammaTheta`,
  `Papers.«arxiv-2606.11011».muPsi`, `Papers.«arxiv-2606.11011».thetaShadowPsi_smul`,
  `Papers.«arxiv-2606.11011».thetaShadowPsi_two_mul_smul`,
  `Papers.«arxiv-2606.11011».thetaShadowPsi_cusp_vertical_bound`,
  `Papers.«arxiv-2606.11011».thetaShadowPsi_cusp_approach_bound`:
  weight-$3/2$ modularity of $\Theta_\psi$ on `ModularGroup.GammaTheta` and exponential cusp
  decay bounds.
- `Papers.«arxiv-2606.11011».modular_T_mem_gamma1_sixteen`,
  `Papers.«arxiv-2606.11011».not_exists_const_mul_thetaShadowPsi_add_one`:
  witness showing $T \in \Gamma_1(16)$ fails to act on $\Theta_\psi$ by a scalar multiplier.

## Source correspondence

Corresponds to Section 6 (lines 979--1110) of `ABDGL_joint_final.tex`:
- Character $\psi$ (lines 990--998): `Papers.«arxiv-2606.11011».psi`.
- Partial theta $\vartheta_\psi$ and shadow $\Theta_\psi$ (Eq. (6.3), lines 1019--1040):
  `Papers.«arxiv-2606.11011».varthetaPsi`, `Papers.«arxiv-2606.11011».thetaShadowPsi`.
- Conjugated group $\Gamma_\Theta$ (Theorem 3, lines 1080--1097):
  `CongruenceSubgroup.conjGL (CongruenceSubgroup.Gamma1 16) (TauCeti.scaleGL 2)`,
  `Papers.«arxiv-2606.11011».conjByD`.

## Formalization notes

In `arXiv:2606.11011v1`, Section 6 claims that $\vartheta_\psi$ transforms under
$\Gamma_8 = \Gamma_1(16)$; however, $T \in \Gamma_1(16)$ admits no scalar multiplier for
$\Theta_\psi$ (`Papers.arxiv_2606_11011.modular_T_mem_gamma1_sixteen`,
`Papers.arxiv_2606_11011.not_exists_const_mul_thetaShadowPsi_add_one`), whereas conjugation by
$D = \mathrm{diag}(2, 1)$ maps $\Gamma_\Theta$ into $\Gamma_1(16) \cap \Gamma^0(2) \le
\Gamma_\theta$ (`Papers.arxiv_2606_11011.conjByD_mem_gammaTheta`).
-/

public section

open Complex Filter Matrix Matrix.SpecialLinearGroup Real Topology UpperHalfPlane
open scoped MatrixGroups ModularGroup Real

namespace Papers.arxiv_2606_11011

/-! ### 1. The odd periodic character $\psi$ modulo $8$ -/

/-- The odd periodic character $\psi$ modulo $8$, taking values $1$ at $1, 3 \pmod 8$,
$-1$ at $5, 7 \pmod 8$, and $0$ on even integers. -/
@[expose, nolint defsWithUnderscore] def psi (r : ℤ) : ℤ :=
  if r % 8 = 1 ∨ r % 8 = 3 then 1 else if r % 8 = 5 ∨ r % 8 = 7 then -1 else 0

/-- Definitional equation for `psi`. -/
lemma psi_def (r : ℤ) :
    psi r = if r % 8 = 1 ∨ r % 8 = 3 then 1 else if r % 8 = 5 ∨ r % 8 = 7 then -1 else 0 := rfl

@[simp] lemma psi_zero : psi 0 = 0 := by simp [psi_def]
@[simp] lemma psi_add_eight (r : ℤ) : psi (r + 8) = psi r := by simp [psi_def]
@[simp] lemma psi_emod (r : ℤ) : psi (r % 8) = psi r := by simp [psi_def]

@[simp] lemma psi_neg (r : ℤ) : psi (-r) = -psi r := by
  have h0 : 0 ≤ r % 8 := Int.emod_nonneg r (by norm_num)
  have h1 : r % 8 < 8 := Int.emod_lt_of_pos r (by norm_num)
  have hdiv : 8 * (r / 8) + r % 8 = r := Int.mul_ediv_add_emod r 8
  have hneg : (-r) % 8 = if r % 8 = 0 then 0 else 8 - r % 8 := by
    split_ifs with hr <;> [rw [show -r = 8 * (-(r / 8)) by omega];
      rw [show -r = 8 * (-(r / 8) - 1) + (8 - r % 8) by omega]] <;> omega
  rw [psi_def, psi_def, hneg]; split_ifs <;> omega

/-- The character $\psi$ vanishes on every even integer. -/
lemma psi_eq_zero_of_even {r : ℤ} (hr : Even r) : psi r = 0 := by
  obtain ⟨k, rfl⟩ := hr; rw [psi_def]; split_ifs <;> omega

/-- Every integer in the support of $\psi$ satisfies $r^2 \equiv 1 \pmod 8$. -/
lemma sq_mod_eight_of_psi_ne_zero {r : ℤ} (hr : psi r ≠ 0) : r ^ 2 % 8 = 1 := by
  have h0 : 0 ≤ r % 8 := Int.emod_nonneg r (by norm_num)
  have h1 : r % 8 < 8 := Int.emod_lt_of_pos r (by norm_num)
  rw [psi_def] at hr
  have hm : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by split_ifs at hr <;> omega
  rw [show r ^ 2 % 8 = (r % 8) ^ 2 % 8 by rw [sq, sq, Int.mul_emod]]
  rcases hm with h | h | h | h <;> simp [h]

private lemma psi_eight_mul_sub (m a : ℤ) : psi (8 * m - a) = -psi a := by
  have hm : (8 * m - a) % 8 = (-a) % 8 := by
    rw [sub_eq_add_neg, Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod]
  rw [← psi_emod, hm, psi_emod, psi_neg]

private lemma norm_psi_le_one (r : ℤ) : ‖(psi r : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast (by rw [psi_def]; split_ifs <;> norm_num : |psi r| ≤ 1)

/-- Exact Gauss sum evaluation for the character $\psi$ modulo $8$:
$\sum_{a=0}^7 \psi(a) e^{2\pi i n a / 8} = i \sqrt{8}\, \psi(n)$. -/
theorem gaussSum_psi (n : ℤ) : ∑ a ∈ Finset.range 8,
      (psi a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) / 8) =
    (psi n : ℂ) * Complex.I * Real.sqrt 8 := by
  let ω : ℂ := Complex.exp (Real.pi * Complex.I / 4)
  have hω_val : ω = ((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I) := by
    dsimp [ω]; rw [show (Real.pi : ℂ) * Complex.I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
  have hω2 : ω ^ 2 = Complex.I := by
    dsimp [ω]; rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Real.pi * Complex.I / 4) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]; simp
  have hω4 : ω ^ 4 = -1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hω2, Complex.I_sq]
  have hsqrt8 : (Real.sqrt 8 : ℂ) = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]; push_cast; ring
  have hbase : 2 * (1 + Complex.I) * ω = (2 * Real.sqrt 2 : ℂ) * Complex.I := by
    rw [hω_val, show 2 * (1 + Complex.I) * ((Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I)) =
      (Real.sqrt 2 : ℂ) * (1 + Complex.I) ^ 2 by ring,
      show (1 + Complex.I) ^ 2 = 2 * Complex.I by linear_combination Complex.I_sq]; ring
  have hterm (a : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) / 8) = ω ^ ((n % 8).toNat * a) := by
    have hdiv := Int.mul_ediv_add_emod n 8
    have hm_cast : ((n % 8).toNat : ℂ) = (n % 8 : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg n (by norm_num))
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (a : ℂ) / 8 =
        ((n / 8 * (a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (((((n % 8).toNat * a : ℕ) : ℂ)) * (Real.pi * Complex.I / 4)) := by
      conv_lhs => rw [← hdiv]
      push_cast; rw [hm_cast]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, ← Complex.exp_nat_mul]
  simp_rw [hterm, Finset.sum_range_succ, Finset.sum_range_zero]
  have hpsi_vals : psi 0 = 0 ∧ psi 1 = 1 ∧ psi 2 = 0 ∧ psi 3 = 1 ∧
      psi 4 = 0 ∧ psi 5 = -1 ∧ psi 6 = 0 ∧ psi 7 = -1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hpsi_vals, Int.cast_zero, Int.cast_one,
    Int.cast_neg, zero_mul, add_zero, zero_add, one_mul, neg_one_mul]
  set m : ℕ := (n % 8).toNat
  have hfact : ω ^ (m * 1) + ω ^ (m * 3) + -(ω ^ (m * 5)) + -(ω ^ (m * 7)) =
      (1 - (-1 : ℂ) ^ m) * (1 + Complex.I ^ m) * ω ^ m := by
    have h2m : ω ^ (m * 2) = Complex.I ^ m := by rw [mul_comm, pow_mul, hω2]
    have h4m : ω ^ (m * 4) = (-1 : ℂ) ^ m := by rw [mul_comm, pow_mul, hω4]
    rw [mul_one, show m * 3 = m * 2 + m by ring, show m * 5 = m * 4 + m by ring,
      show m * 7 = m * 4 + (m * 2 + m) by ring, pow_add, pow_add, pow_add, pow_add, h2m, h4m]; ring
  have hm_lt : m < 8 := by
    have := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 8)
    have := Int.emod_nonneg n (by norm_num : (8 : ℤ) ≠ 0); omega
  have hω3 : ω ^ 3 = Complex.I * ω := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hω2]
  have hω5 : ω ^ 5 = -ω := by rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, hω4, neg_one_mul]
  have hω7 : ω ^ 7 = -Complex.I * ω := by rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, hω4, hω3]; ring
  have hq : (1 - Complex.I) * Complex.I = 1 + Complex.I := by linear_combination -Complex.I_sq
  rw [hfact, ← psi_emod n, hsqrt8,
    show n % 8 = (m : ℤ) from (Int.toNat_of_nonneg (Int.emod_nonneg n (by norm_num))).symm]
  interval_cases m <;> simp only [psi_def] <;> norm_num <;>
    (first
    | (rw [hbase]; ring)
    | (rw [hω3, show 2 * (1 + -Complex.I) * (Complex.I * ω) =
        2 * ((1 - Complex.I) * Complex.I) * ω by ring, hq, hbase]; ring)
    | (rw [hω5, show 2 * (1 + Complex.I) * -ω = -(2 * (1 + Complex.I) * ω) by ring, hbase]; ring)
    | (rw [hω7, show 2 * (1 + -Complex.I) * (-Complex.I * ω) =
        -(2 * ((1 - Complex.I) * Complex.I) * ω) by ring, hq, hbase]; ring))

/-! ### 2. The partial theta series $\vartheta_\psi$ and unary shadow $\Theta_\psi$ -/

/-- The partial theta series $\vartheta_\psi(z) = \sum_{r \ge 0} \psi(r) e^{2\pi i z r^2 / 16}$. -/
@[nolint defsWithUnderscore]
noncomputable def varthetaPsi (z : ℂ) : ℂ :=
  ∑' r : ℕ, (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)

/-- Definitional equation for `varthetaPsi`. -/
lemma varthetaPsi_def (z : ℂ) : varthetaPsi z =
    ∑' r : ℕ, (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16) := by
  unfold varthetaPsi; rfl

/-- The unary weight-$3/2$ theta shadow
$\Theta_\psi(z) = \sum_{r \in \mathbb{Z}} r\, \psi(r)\, e^{2\pi i z r^2 / 16}$. -/
@[nolint defsWithUnderscore]
noncomputable def thetaShadowPsi (z : ℂ) : ℂ :=
  ∑' r : ℤ, (r : ℂ) * (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)

/-- Definitional equation for `thetaShadowPsi`. -/
lemma thetaShadowPsi_def (z : ℂ) : thetaShadowPsi z =
    ∑' r : ℤ, (r : ℂ) * (psi r : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16) := by
  unfold thetaShadowPsi; rfl

private lemma norm_cexp_theta_term (z : ℂ) (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)‖ =
      Real.exp (-Real.pi * z.im * r ^ 2 / 8) := by
  rw [Complex.norm_exp]; congr 1
  rw [show 2 * (Real.pi : ℂ) * Complex.I * z * (r : ℂ) ^ 2 / 16 =
    ((Real.pi * r ^ 2 / 8 : ℝ) : ℂ) * (z * Complex.I) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.mul_I_re]; ring

/-- Absolute summability of the series defining `varthetaPsi z` for `0 < z.im`. -/
lemma summable_norm_varthetaPsi_term {z : ℂ} (hz : 0 < z.im) :
    Summable (fun r : ℕ ↦
      ‖(psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)‖) := by
  have hz8 : 0 < (z / 8).im := by simpa using (by positivity : 0 < z.im / 8)
  have hsum : Summable (fun r : ℤ ↦
      Real.exp (-Real.pi * ((z / 8).im * (r : ℝ) ^ 2 - 2 * 0 * |r|))) := by
    simpa using summable_pow_mul_jacobiTheta₂_term_bound 0 hz8 0
  refine (hsum.comp_injective Nat.cast_injective).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ ?_
  rw [norm_mul, show ((r : ℕ) : ℂ) = (((r : ℕ) : ℝ) : ℂ) by push_cast; rfl, norm_cexp_theta_term]
  refine (mul_le_mul_of_nonneg_right (norm_psi_le_one r)
    (Real.exp_pos (-Real.pi * z.im * (r : ℝ) ^ 2 / 8)).le).trans_eq ?_
  have him : (z / 8).im = z.im / 8 := by simp
  rw [one_mul, Function.comp_apply, him]; congr 1; push_cast; ring

/-- Summability of the series defining `varthetaPsi z` for `0 < z.im`. -/
lemma summable_varthetaPsi_term {z : ℂ} (hz : 0 < z.im) : Summable (fun r : ℕ ↦
    (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)) :=
  (summable_norm_varthetaPsi_term hz).of_norm

/-- Absolute summability of the series defining `thetaShadowPsi z` for `0 < z.im`. -/
lemma summable_norm_thetaShadowPsi_term {z : ℂ} (hz : 0 < z.im) : Summable (fun r : ℤ ↦
    ‖(r : ℂ) * (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)‖) := by
  have hz8 : 0 < (z / 8).im := by simpa using (by positivity : 0 < z.im / 8)
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hz8 1).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun r ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_intCast, Int.cast_abs,
    show (r : ℂ) = ((r : ℝ) : ℂ) by push_cast; rfl, norm_cexp_theta_term]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_psi_le_one r) (abs_nonneg _))
    (Real.exp_pos _).le).trans_eq ?_
  have him : (z / 8).im = z.im / 8 := by simp
  rw [mul_one, pow_one, him]; congr 2; ring

/-- Summability of the series defining `thetaShadowPsi z` for `0 < z.im`. -/
lemma summable_thetaShadowPsi_term {z : ℂ} (hz : 0 < z.im) : Summable (fun r : ℤ ↦
    (r : ℂ) * (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)) :=
  (summable_norm_thetaShadowPsi_term hz).of_norm

private lemma summable_thetaShadowPsi_nat {z : ℂ} (hz : 0 < z.im) : Summable (fun r : ℕ ↦
    (r : ℂ) * (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)) :=
  ((summable_norm_thetaShadowPsi_term hz).comp_injective Nat.cast_injective).of_norm_bounded
    fun r ↦ by simp [Function.comp_apply]

/-- Folding the bilateral series for `thetaShadowPsi z` into twice the unilateral sum over `ℕ`. -/
lemma thetaShadowPsi_eq_two_mul_tsum_nat {z : ℂ} (hz : 0 < z.im) : thetaShadowPsi z =
    2 * ∑' r : ℕ, (r : ℂ) * (psi r : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16) := by
  let f : ℤ → ℂ := fun r ↦
    (r : ℂ) * (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)
  have hf : HasSum f (thetaShadowPsi z) := by
    rw [thetaShadowPsi_def]; exact (summable_thetaShadowPsi_term hz).hasSum
  have hf_nat := hf.nat_add_neg; rw [show f 0 = 0 by simp [f], add_zero] at hf_nat
  have hpair (n : ℕ) : f n + f (-(n : ℤ)) = 2 * f n := by
    simp only [f, Int.cast_neg, Int.cast_natCast, psi_neg, neg_sq]; ring
  simp_rw [hpair] at hf_nat
  have hnat : HasSum (fun n : ℕ ↦ 2 * f n) (2 * ∑' r : ℕ, (r : ℂ) * (psi r : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)) := by
    simpa [f] using (summable_thetaShadowPsi_nat hz).hasSum.mul_left 2
  exact hf_nat.unique hnat

/-- `thetaShadowPsi` is holomorphic on the upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_thetaShadowPsi : DifferentiableOn ℂ thetaShadowPsi {z : ℂ | 0 < z.im} := by
  intro z hz; have hz' : 0 < z.im := hz; let y₀ : ℝ := z.im / 2; have hy₀ : 0 < y₀ := by positivity
  let U : Set ℂ := {w : ℂ | y₀ < w.im}
  have hzU : z ∈ U := by change y₀ < z.im; dsimp [y₀]; linarith
  let g : ℤ → ℂ → ℂ := fun r w ↦
    (r : ℂ) * (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * w * (r : ℂ) ^ 2 / 16)
  let g' : ℤ → ℂ → ℂ := fun r w ↦ (r : ℂ) * (psi r : ℂ) *
    ((2 * Real.pi * Complex.I * (r : ℂ) ^ 2 / 16) *
      Complex.exp (2 * Real.pi * Complex.I * w * (r : ℂ) ^ 2 / 16))
  have hg (r : ℤ) : ∀ w ∈ U, HasDerivAt (g r) (g' r w) w := fun w _ ↦ by
    have hfun : (fun x : ℂ ↦ 2 * Real.pi * Complex.I * x * (r : ℂ) ^ 2 / 16) =
        fun x ↦ (2 * Real.pi * Complex.I * (r : ℂ) ^ 2 / 16) * x := by ext x; ring
    have hlin : HasDerivAt (fun x : ℂ ↦ 2 * Real.pi * Complex.I * x * (r : ℂ) ^ 2 / 16)
        (2 * Real.pi * Complex.I * (r : ℂ) ^ 2 / 16) w := by
      rw [hfun]
      simpa using (hasDerivAt_id w).const_mul (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 / 16)
    simpa [g, g', mul_comm] using (hlin.cexp.const_mul ((r : ℂ) * (psi r : ℂ)))
  let u : ℤ → ℝ := fun r ↦
    (Real.pi / 8) * (|r| ^ 3 : ℝ) * Real.exp (-Real.pi * ((y₀ / 8) * (r : ℝ) ^ 2 - 2 * 0 * |r|))
  have hu_sum : Summable u := by
    simpa [u, mul_assoc] using
      (summable_pow_mul_jacobiTheta₂_term_bound 0 (by positivity : 0 < y₀ / 8) 3).mul_left
        (Real.pi / 8)
  have hbound : ∀ (r : ℤ), ∀ w ∈ U, ‖g' r w‖ ≤ u r := fun r w hw ↦ by
    have hwim : y₀ < w.im := hw; dsimp [g', u]
    have hnorm_fac : ‖2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 / 16‖ =
        (Real.pi / 8) * |(r : ℝ)| ^ 2 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 / 16 =
          (((Real.pi / 8 : ℝ) * (r : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < Real.pi / 8), abs_of_nonneg (sq_nonneg _), sq_abs]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, hnorm_fac,
      show (r : ℂ) = ((r : ℝ) : ℂ) by push_cast; rfl, norm_cexp_theta_term]
    have hexp_le : Real.exp (-Real.pi * w.im * (r : ℝ) ^ 2 / 8) ≤
        Real.exp (-Real.pi * ((y₀ / 8) * (r : ℝ) ^ 2 - 2 * 0 * |r|)) := by
      refine Real.exp_le_exp.mpr ?_
      have hrhs : -Real.pi * ((y₀ / 8) * (r : ℝ) ^ 2 - 2 * 0 * |r|) =
          -Real.pi * ((y₀ / 8) * (r : ℝ) ^ 2) := by ring
      have hmul := mul_le_mul_of_nonneg_right hwim.le (sq_nonneg (r : ℝ)); rw [hrhs]
      nlinarith [Real.pi_pos]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (norm_psi_le_one r) (abs_nonneg (r : ℝ)))
      (mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ Real.pi / 8 * |(r : ℝ)| ^ 2))
      (by positivity) (by positivity)).trans_eq (by rw [mul_one, ← Int.cast_abs]; ring)
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu_sum
    (continuous_im.isOpen_preimage _ isOpen_Ioi) (convex_halfSpace_im_gt y₀).isPreconnected
    hg hbound hzU (by simpa [g] using summable_thetaShadowPsi_term hz') hzU
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma summable_nat_succ_mul_exp {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * Real.exp (-a * (k : ℝ))) := by
  have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 ha
  have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 ha
  simp only [pow_zero, one_mul, pow_one] at h0 h1; simpa [add_mul] using h1.add h0

/-- Uniform exponential decay of `thetaShadowPsi z` on `{z : ℂ | y₀ ≤ z.im}` for any `y₀ > 0`. -/
theorem norm_thetaShadowPsi_le_of_le_im {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ C > 0, ∀ z : ℂ, y₀ ≤ z.im → ‖thetaShadowPsi z‖ ≤ C * Real.exp (-Real.pi * z.im / 8) := by
  let a : ℝ := Real.pi * y₀ / 8; have ha : 0 < a := by positivity
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * Real.exp (-a * (((k : ℝ) + 1) ^ 2 - 1))
  have hu_sum : Summable u := (summable_nat_succ_mul_exp ha).of_nonneg_of_le (fun _ ↦ by positivity)
    fun k ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (k : ℝ), ha])) (by positivity)
  let C : ℝ := 2 * ∑' k : ℕ, u k
  have hC_pos : 0 < C := by
    have hle := hu_sum.le_tsum 0 (fun _ _ ↦ by positivity); have hu0 : u 0 = 1 := by simp [u]
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun z hz ↦ ?_⟩; have hzim : 0 < z.im := lt_of_lt_of_le hy₀ hz
  rw [thetaShadowPsi_eq_two_mul_tsum_nat hzim, norm_mul, Complex.norm_two]
  let term : ℕ → ℂ := fun r ↦
    (r : ℂ) * (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)
  have hshift : ∑' r : ℕ, term r = ∑' k : ℕ, term (k + 1) := by
    rw [((hasSum_nat_add_iff' 1).mpr (summable_thetaShadowPsi_nat hzim).hasSum).tsum_eq,
      Finset.sum_range_one]; simp [term]
  rw [hshift]
  have hbound (k : ℕ) : ‖term (k + 1)‖ ≤ u k * Real.exp (-Real.pi * z.im / 8) := by
    dsimp [term, u]; rw [norm_mul, norm_mul, Complex.norm_natCast,
      show ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl, norm_cexp_theta_term]
    have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hnorm1 : ((k + 1 : ℕ) : ℝ) * ‖(psi (k + 1 : ℕ) : ℂ)‖ ≤ (k : ℝ) + 1 := by
      rw [hk_cast]; simpa using mul_le_mul_of_nonneg_left (norm_psi_le_one _)
        (by positivity : (0 : ℝ) ≤ k + 1)
    have hexp_le : Real.exp (-Real.pi * z.im * ((k + 1 : ℕ) : ℝ) ^ 2 / 8) ≤
        Real.exp (-a * (((k : ℝ) + 1) ^ 2 - 1)) * Real.exp (-Real.pi * z.im / 8) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; rw [hk_cast]
      have h1 := mul_le_mul_of_nonneg_right (by gcongr : Real.pi * y₀ / 8 ≤ Real.pi * z.im / 8)
        (by nlinarith : 0 ≤ ((k : ℝ) + 1) ^ 2 - 1)
      dsimp [a]; linarith
    exact (mul_le_mul hnorm1 hexp_le (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hterm_norm_sum : Summable (fun k : ℕ ↦ ‖term (k + 1)‖) :=
    (hu_sum.mul_right _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  have htsum_le : ‖∑' k : ℕ, term (k + 1)‖ ≤ (∑' k : ℕ, u k) * Real.exp (-Real.pi * z.im / 8) :=
    (norm_tsum_le_tsum_norm hterm_norm_sum).trans
      ((hterm_norm_sum.tsum_mono (hu_sum.mul_right _) hbound).trans_eq tsum_mul_right)
  exact (mul_le_mul_of_nonneg_left htsum_le (by norm_num)).trans_eq (by dsimp [C]; ring)

private lemma summable_five_add_mul_exp :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 5) * Real.exp (-Real.pi * (k : ℝ))) := by
  have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 Real.pi_pos
  have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 Real.pi_pos
  simp only [pow_zero, one_mul, pow_one] at h0 h1; simpa [add_mul] using h1.add (h0.mul_left 5)

private lemma tail_five_bound {y : ℝ} (hy : 1 ≤ y) (z : ℂ) (hz : z.im = y) :
    ‖∑' k : ℕ, ((k + 5 : ℕ) : ℂ) * (psi (k + 5 : ℕ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * z * ((k + 5 : ℕ) : ℂ) ^ 2 / 16)‖ ≤
      (∑' k : ℕ, ((k : ℝ) + 5) * Real.exp (-Real.pi * (k : ℝ))) *
        Real.exp (-25 * Real.pi * y / 8) := by
  let g : ℕ → ℂ := fun k ↦ ((k + 5 : ℕ) : ℂ) * (psi (k + 5 : ℕ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * z * ((k + 5 : ℕ) : ℂ) ^ 2 / 16)
  let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 5) * Real.exp (-Real.pi * (k : ℝ))
  have hle (k : ℕ) : ‖g k‖ ≤ b k * Real.exp (-25 * Real.pi * y / 8) := by
    dsimp [g, b]; rw [norm_mul, norm_mul, Complex.norm_natCast,
      show ((k + 5 : ℕ) : ℂ) = (((k + 5 : ℕ) : ℝ) : ℂ) by push_cast; rfl, norm_cexp_theta_term, hz]
    have hk5 : ((k + 5 : ℕ) : ℝ) = (k : ℝ) + 5 := by push_cast; ring
    have hn1 : ((k + 5 : ℕ) : ℝ) * ‖(psi (k + 5 : ℕ) : ℂ)‖ ≤ (k : ℝ) + 5 := by
      rw [hk5]; simpa using mul_le_mul_of_nonneg_left (norm_psi_le_one _)
        (by positivity : (0 : ℝ) ≤ k + 5)
    have hexp : Real.exp (-Real.pi * y * ((k + 5 : ℕ) : ℝ) ^ 2 / 8) ≤
        Real.exp (-Real.pi * (k : ℝ)) * Real.exp (-25 * Real.pi * y / 8) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; rw [hk5]
      have hquad : 25 + 8 * (k : ℝ) ≤ ((k : ℝ) + 5) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
      have hpi_mul := mul_le_mul_of_nonneg_left (by nlinarith : 8 * (k : ℝ) ≤ 8 * (k : ℝ) * y)
        Real.pi_pos.le
      have hpi_quad := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ Real.pi * y); linarith
    exact (mul_le_mul hn1 hexp (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hg_sum : Summable (fun k ↦ ‖g k‖) :=
    (summable_five_add_mul_exp.mul_right _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hg_sum).trans
    ((hg_sum.tsum_mono (summable_five_add_mul_exp.mul_right _) hle).trans_eq tsum_mul_right)

private lemma exp_three_gt_four : (4 : ℝ) < Real.exp 3 := by
  have := Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0); linarith

private lemma tsum_five_add_mul_exp_le :
    ∑' k : ℕ, ((k : ℝ) + 5) * Real.exp (-Real.pi * (k : ℝ)) ≤ 10 := by
  have hexp_pi : Real.exp (-Real.pi) < 1 / 4 := by
    have h3 := Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three] : -Real.pi < -3)
    have hinv : (Real.exp 3)⁻¹ < 1 / 4 := by
      simpa [one_div] using inv_strictAnti₀ (by norm_num) exp_three_gt_four
    rw [Real.exp_neg, Real.exp_neg] at h3; rw [Real.exp_neg]; exact lt_trans h3 hinv
  have hpow2 (k : ℕ) : (k : ℝ) + 5 ≤ 5 * (2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); push_cast; rw [pow_succ]; linarith
  have hterm_le (k : ℕ) : ((k : ℝ) + 5) * Real.exp (-Real.pi * (k : ℝ)) ≤ 5 * (1 / 2 : ℝ) ^ k := by
    have hexp_k : Real.exp (-Real.pi * (k : ℝ)) = (Real.exp (-Real.pi)) ^ k := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le hexp_pi.le k
    exact (mul_le_mul (hpow2 k) (hexp_k ▸ hp) (Real.exp_pos _).le (by positivity)).trans_eq
      (by rw [mul_assoc, ← mul_pow]; norm_num)
  have hgeom : HasSum (fun k : ℕ ↦ 5 * (1 / 2 : ℝ) ^ k) 10 := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left 5
      using 1; norm_num
  exact (summable_five_add_mul_exp.tsum_mono hgeom.summable hterm_le).trans_eq hgeom.tsum_eq

private lemma thetaShadowPsi_at_add_I_decomp (x : ℝ) :
    ∃ R : ℂ, ‖R‖ ≤ 20 * Real.exp (-25 * Real.pi / 8) ∧
      thetaShadowPsi ((x : ℂ) + Complex.I) =
      2 * Complex.exp (Real.pi * Complex.I * x / 8) * ((Real.exp (-Real.pi / 8) : ℝ) : ℂ) +
        6 * Complex.exp (9 * Real.pi * Complex.I * x / 8) *
          ((Real.exp (-9 * Real.pi / 8) : ℝ) : ℂ) + R := by
  let z : ℂ := (x : ℂ) + Complex.I; have hzim : z.im = 1 := by simp [z]
  have hz_pos : 0 < z.im := by simp [hzim]
  let term : ℕ → ℂ := fun r ↦
    (r : ℂ) * (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)
  have hsplit := ((hasSum_nat_add_iff' 5).mpr (summable_thetaShadowPsi_nat hz_pos).hasSum).tsum_eq
  have hsum_eq : ∑' r : ℕ, term r = (∑ i ∈ Finset.range 5, term i) + ∑' k : ℕ, term (k + 5) := by
    linear_combination -hsplit
  have hhead : 2 * ∑ i ∈ Finset.range 5, term i =
      2 * Complex.exp (Real.pi * Complex.I * x / 8) * ((Real.exp (-Real.pi / 8) : ℝ) : ℂ) +
        6 * Complex.exp (9 * Real.pi * Complex.I * x / 8) *
          ((Real.exp (-9 * Real.pi / 8) : ℝ) : ℂ) := by
    have hpsi : psi 0 = 0 ∧ psi 1 = 1 ∧ psi 2 = 0 ∧ psi 3 = 1 ∧ psi 4 = 0 :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [term, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hpsi, Int.cast_zero, Int.cast_one, zero_mul, add_zero, zero_add, one_mul]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * z * 1 ^ 2 / 16 =
        Real.pi * Complex.I * x / 8 + ((-Real.pi / 8 : ℝ) : ℂ) by
          dsimp [z]; push_cast; linear_combination (Real.pi / 8 : ℂ) * Complex.I_sq,
      show 2 * (Real.pi : ℂ) * Complex.I * z * 3 ^ 2 / 16 =
        9 * Real.pi * Complex.I * x / 8 + ((-9 * Real.pi / 8 : ℝ) : ℂ) by
          dsimp [z]; push_cast; linear_combination (9 * Real.pi / 8 : ℂ) * Complex.I_sq,
      Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp]; ring
  refine ⟨2 * ∑' k : ℕ, term (k + 5), ?_, ?_⟩
  · rw [norm_mul, Complex.norm_two]
    have htail : ‖∑' k : ℕ, term (k + 5)‖ ≤
        (∑' k : ℕ, ((k : ℝ) + 5) * Real.exp (-Real.pi * (k : ℝ))) *
          Real.exp (-25 * Real.pi / 8) := by
      simpa [term] using tail_five_bound (y := 1) le_rfl z hzim
    have hmul := mul_le_mul_of_nonneg_right tsum_five_add_mul_exp_le
      (Real.exp_pos (-25 * Real.pi / 8)).le; linarith
  · rw [thetaShadowPsi_eq_two_mul_tsum_nat hz_pos, hsum_eq, mul_add, hhead]

private lemma twenty_exp_twentyfive_lt_two_exp_one :
    20 * Real.exp (-25 * Real.pi / 8) < 2 * Real.exp (-Real.pi / 8) := by
  have hpi := Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three] : -3 * Real.pi < -9)
  have hinv : (Real.exp 3)⁻¹ < 1 / 4 := by
    simpa [one_div] using inv_strictAnti₀ (by norm_num) exp_three_gt_four
  have h9 : Real.exp (-9) = (Real.exp 3)⁻¹ ^ 3 := by
    rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; norm_num
  have hcube := pow_lt_pow_left₀ hinv (inv_nonneg.mpr (Real.exp_pos _).le) (by norm_num : 3 ≠ 0)
  have h3pi : 10 * Real.exp (-3 * Real.pi) < 1 := by linarith
  rw [show -25 * Real.pi / 8 = -3 * Real.pi + (-Real.pi / 8) by ring, Real.exp_add]
  nlinarith [Real.exp_pos (-Real.pi / 8)]

/-- The unary theta shadow $\Theta_\psi$ does not vanish at $z = i$. -/
theorem thetaShadowPsi_I_ne_zero : thetaShadowPsi Complex.I ≠ 0 := by
  obtain ⟨R, hR_bd, hR_eq⟩ := thetaShadowPsi_at_add_I_decomp 0
  simp only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, zero_add] at hR_eq
  intro h0; rw [h0] at hR_eq
  have hnorm : ‖R‖ = 2 * Real.exp (-Real.pi / 8) + 6 * Real.exp (-9 * Real.pi / 8) := by
    have hneg : R = -(2 * ((Real.exp (-Real.pi / 8) : ℝ) : ℂ) +
        6 * ((Real.exp (-9 * Real.pi / 8) : ℝ) : ℂ)) := by linear_combination -hR_eq
    rw [hneg, norm_neg, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl,
      show (6 : ℂ) = ((6 : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [twenty_exp_twentyfive_lt_two_exp_one, Real.exp_pos (-9 * Real.pi / 8)]

/-! ### 3. Modularity of $\Theta_\psi$ on $\Gamma_\theta = \langle T^2, S \rangle$ -/

/-- $T^2$-transformation of $\Theta_\psi$: $\Theta_\psi(z + 2) = e^{\pi i / 4} \Theta_\psi(z)$. -/
theorem thetaShadowPsi_add_two (z : ℂ) :
    thetaShadowPsi (z + 2) = Complex.exp (Real.pi * Complex.I / 4) * thetaShadowPsi z := by
  rw [thetaShadowPsi_def, thetaShadowPsi_def, ← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
  by_cases hr : psi r = 0
  · simp [hr]
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, r ^ 2 = 8 * k + 1 := by
      have := sq_mod_eight_of_psi_ne_zero hr; have := Int.mul_ediv_add_emod (r ^ 2) 8
      exact ⟨r ^ 2 / 8, by omega⟩
    have hkc : (r : ℂ) ^ 2 = 8 * (k : ℂ) + 1 := by exact_mod_cast hk
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (z + 2) * (r : ℂ) ^ 2 / 16 =
        (Real.pi * Complex.I / 4 + 2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
      calc 2 * (Real.pi : ℂ) * Complex.I * (z + 2) * (r : ℂ) ^ 2 / 16
          = 2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16 +
              Real.pi * Complex.I * (8 * (k : ℂ) + 1) / 4 := by rw [← hkc]; ring
        _ = _ := by ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]; ring

private def finEightIntEquiv : Fin 8 × ℤ ≃ ℤ where
  toFun p := 8 * p.2 - (p.1 : ℤ)
  invFun r := (⟨((-r) % 8).toNat, by
    have := Int.emod_nonneg (-r) (by norm_num : (8 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (-r) (by norm_num : (0 : ℤ) < 8); omega⟩, -((-r) / 8))
  left_inv p := by
    have := p.1.isLt; ext
    · dsimp; rw [show -(8 * p.2 - (p.1 : ℤ)) % 8 = (p.1 : ℤ) by omega]; exact Int.toNat_natCast p.1
    · dsimp; omega
  right_inv r := by
    dsimp; have hcast : ((((-r) % 8).toNat : ℕ) : ℤ) = (-r) % 8 :=
      Int.toNat_of_nonneg (Int.emod_nonneg (-r) (by norm_num))
    rw [hcast]; have := Int.mul_ediv_add_emod (-r) 8; omega

private lemma tsum_int_mod_eight {f : ℤ → ℂ} (hf : Summable f) :
    ∑' r : ℤ, f r = ∑ a ∈ Finset.range 8, ∑' m : ℤ, f (8 * m - (a : ℤ)) := by
  rw [← finEightIntEquiv.tsum_eq]; have hf' := finEightIntEquiv.summable_iff.mpr hf
  change ∑' p : Fin 8 × ℤ, (f ∘ finEightIntEquiv) p = _; rw [hf'.tsum_prod, tsum_fintype]
  exact Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ ∑' m : ℤ, f (8 * m - (a : ℤ))) 8

private lemma cpow_half_ofReal_mul {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) :
    ((c : ℂ) * w) ^ (1 / 2 : ℂ) = (Real.sqrt c : ℂ) * w ^ (1 / 2 : ℂ) := by
  have hcw0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hw
  have hlog : Complex.log ((c : ℂ) * w) = (Real.log c : ℂ) + Complex.log w := by
    have hexp : Complex.exp ((Real.log c : ℂ) + Complex.log w) = (c : ℂ) * w := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc, Complex.exp_log hw]
    rw [← hexp, Complex.log_exp] <;>
    · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.log_im]
      first | exact Complex.neg_pi_lt_arg w | exact Complex.arg_le_pi w
  rw [Complex.cpow_def_of_ne_zero hcw0, Complex.cpow_def_of_ne_zero hw, hlog, add_mul,
    Complex.exp_add, show ((Real.log c : ℝ) : ℂ) * (1 / 2 : ℂ) =
      ((Real.log c * (1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hc, ← Real.sqrt_eq_rpow]

/-- $S$-transformation of $\Theta_\psi$ on $\{z \in \mathbb{C} \mid \mathrm{im}\, z > 0\}$:
$\Theta_\psi(-1/z) = (-iz)^{3/2} \Theta_\psi(z)$. -/
theorem thetaShadowPsi_S {z : ℂ} (hz : 0 < z.im) :
    thetaShadowPsi (-1 / z) = (-Complex.I * z) ^ (3 / 2 : ℂ) * thetaShadowPsi z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hz8_im : 0 < (z / 8).im := by simpa using (by positivity : 0 < z.im / 8)
  have hS_im : 0 < (-1 / z).im := by
    simpa [neg_div] using _root_.div_pos hz (Complex.normSq_pos.mpr hz0)
  have h8S_im : 0 < (-8 / z).im := by
    rw [show -8 / z = ((8 : ℝ) : ℂ) * (-1 / z) by push_cast; ring, Complex.im_ofReal_mul]
    exact mul_pos (by norm_num) hS_im
  let lhs : ℂ := ∑ a ∈ Finset.range 8, (psi a : ℂ) * jacobiTheta₂' ((a : ℂ) / 8) (z / 8)
  have hlhs_eq : lhs = -2 * Real.pi * Real.sqrt 8 * thetaShadowPsi z := by
    have hswap : lhs = ∑' r : ℤ, ∑ a ∈ Finset.range 8,
        (psi a : ℂ) * jacobiTheta₂'_term r ((a : ℂ) / 8) (z / 8) := by
      dsimp [lhs]; simp_rw [jacobiTheta₂', ← tsum_mul_left]
      exact (Summable.tsum_finsetSum (s := Finset.range 8) fun a _ ↦
        ((hasSum_jacobiTheta₂'_term ((a : ℂ) / 8) hz8_im).summable).mul_left _).symm
    rw [hswap, thetaShadowPsi_def, ← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
    have hterm_r (a : ℕ) : (psi a : ℂ) * jacobiTheta₂'_term r ((a : ℂ) / 8) (z / 8) =
        (2 * Real.pi * Complex.I * (r : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16)) *
          ((psi a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (a : ℂ) / 8)) := by
      rw [jacobiTheta₂'_term, jacobiTheta₂_term,
        show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * ((a : ℂ) / 8) +
            Real.pi * Complex.I * (r : ℂ) ^ 2 * (z / 8) =
          (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16) +
            (2 * Real.pi * Complex.I * (r : ℂ) * (a : ℂ) / 8) by ring, Complex.exp_add]; ring
    simp_rw [hterm_r, ← Finset.mul_sum, gaussSum_psi r]
    linear_combination ((r : ℂ) * (psi r : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16) * (2 * Real.pi * Real.sqrt 8)) *
      Complex.I_sq
  have hrhs_term (a : ℕ) : (psi a : ℂ) * jacobiTheta₂' ((a : ℂ) / 8) (z / 8) =
      -(1 / (-Complex.I * (z / 8)) ^ (1 / 2 : ℂ) / (z / 8) * (2 * Real.pi * Complex.I / 8)) *
        ∑' m : ℤ, ((8 * m - (a : ℤ) : ℤ) : ℂ) * (psi (8 * m - (a : ℤ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (-1 / z) *
            ((8 * m - (a : ℤ) : ℤ) : ℂ) ^ 2 / 16) := by
    rw [jacobiTheta₂'_functional_equation ((a : ℂ) / 8) (z / 8)]
    have h8eq : -1 / (z / 8) = -8 / z := by ring
    have hdiff : jacobiTheta₂' (((a : ℂ) / 8) / (z / 8)) (-1 / (z / 8)) - 2 * Real.pi * Complex.I *
        ((a : ℂ) / 8) * jacobiTheta₂ (((a : ℂ) / 8) / (z / 8)) (-1 / (z / 8)) =
        ∑' m : ℤ, (jacobiTheta₂'_term m (((a : ℂ) / 8) / (z / 8)) (-1 / (z / 8)) -
          (2 * Real.pi * Complex.I * ((a : ℂ) / 8)) *
            jacobiTheta₂_term m (((a : ℂ) / 8) / (z / 8)) (-1 / (z / 8))) := by
      rw [jacobiTheta₂', jacobiTheta₂, ← tsum_mul_left]
      exact ((hasSum_jacobiTheta₂'_term _ (h8eq ▸ h8S_im)).summable.tsum_sub
        ((hasSum_jacobiTheta₂_term _ (h8eq ▸ h8S_im)).summable.mul_left _)).symm
    rw [hdiff, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    rw [psi_eight_mul_sub m (a : ℤ), jacobiTheta₂'_term, jacobiTheta₂_term]
    have hexp : (-Real.pi * Complex.I * ((a : ℂ) / 8) ^ 2 / (z / 8)) +
          (2 * Real.pi * Complex.I * (m : ℂ) * (((a : ℂ) / 8) / (z / 8)) +
            Real.pi * Complex.I * (m : ℂ) ^ 2 * (-1 / (z / 8))) =
        2 * Real.pi * Complex.I * (-1 / z) * ((8 * m - (a : ℤ) : ℤ) : ℂ) ^ 2 / 16 := by
      push_cast; field_simp; ring
    rw [← hexp]; simp only [Complex.exp_add]; push_cast; ring
  have hrhs_eq : lhs = -(1 / (-Complex.I * (z / 8)) ^ (1 / 2 : ℂ) / (z / 8) *
      (2 * Real.pi * Complex.I / 8)) * thetaShadowPsi (-1 / z) := by
    dsimp [lhs]; simp_rw [hrhs_term, ← Finset.mul_sum]
    congr 1; exact (tsum_int_mod_eight (summable_thetaShadowPsi_term hS_im)).symm
  have hIz0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz0
  have hsqrt8_cpow : (-Complex.I * (z / 8)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt 8 : ℝ) : ℂ)⁻¹ * (-Complex.I * z) ^ (1 / 2 : ℂ) := by
    rw [show -Complex.I * (z / 8) = ((8⁻¹ : ℝ) : ℂ) * (-Complex.I * z) by push_cast; ring,
      cpow_half_ofReal_mul (by norm_num) hIz0, Real.sqrt_inv]; push_cast; rfl
  have hsqrt8_ne : (Real.sqrt 8 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne'
  have hcpow_ne : (-Complex.I * z) ^ (1 / 2 : ℂ) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hIz0
  have hpref : -(1 / (-Complex.I * (z / 8)) ^ (1 / 2 : ℂ) / (z / 8) *
      (2 * Real.pi * Complex.I / 8)) =
      (-2 * Real.pi * Real.sqrt 8) / (-Complex.I * z) ^ (3 / 2 : ℂ) := by
    rw [hsqrt8_cpow, show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Complex.cpow_add _ _ hIz0,
      Complex.cpow_one]; field_simp [hsqrt8_ne, hcpow_ne, hz0, hIz0]; simp only [Complex.I_sq]; ring
  have heq : -2 * (Real.pi : ℂ) * Real.sqrt 8 * thetaShadowPsi z = ((-2 * Real.pi * Real.sqrt 8) /
      (-Complex.I * z) ^ (3 / 2 : ℂ)) * thetaShadowPsi (-1 / z) := by rw [← hlhs_eq, hrhs_eq, hpref]
  have hnz : (-2 * (Real.pi : ℂ) * Real.sqrt 8) ≠ 0 := mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (by exact_mod_cast Real.pi_ne_zero)) hsqrt8_ne
  rw [mul_comm]; exact ((eq_div_iff ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero
    (by norm_num)).mpr hIz0)).mp (mul_left_cancel₀ hnz (by linear_combination heq))).symm

private lemma cpow_three_halves_neg_I_mul {w : ℂ} (hw : 0 < w.im) :
    (-Complex.I * w) ^ (3 / 2 : ℂ) =
      Complex.exp (-3 * Real.pi * Complex.I / 4) * w ^ (3 / 2 : ℂ) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hIw0 : -Complex.I * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw0
  have harg_pos : 0 < w.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw.le) fun h ↦ by
    have := Complex.arg_eq_zero_iff.mp h.symm; linarith
  have harg_lt : w.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')
  have hlog : Complex.log (-Complex.I * w) = Complex.log w - (Real.pi / 2 : ℝ) * Complex.I := by
    have hexp_eq :
        Complex.exp (Complex.log w - (Real.pi / 2 : ℝ) * Complex.I) = -Complex.I * w := by
      rw [Complex.exp_sub, Complex.exp_log hw0, Complex.exp_mul_I]; simp [div_I]; ring
    rw [← hexp_eq, Complex.log_exp] <;>
    · simp only [Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
      linarith [Real.pi_pos]
  rw [Complex.cpow_def_of_ne_zero hIw0, Complex.cpow_def_of_ne_zero hw0, hlog, sub_mul,
    Complex.exp_sub, div_eq_inv_mul]; congr 1; rw [← Complex.exp_neg]; congr 1; push_cast; ring

/-- $S$-transformation of $\Theta_\psi$ on the upper half-plane $\mathbb{H}$:
$\Theta_\psi(S \cdot \tau) = e^{-3\pi i / 4} j(S, \tau)^{3/2} \Theta_\psi(\tau)$. -/
theorem thetaShadowPsi_S_smul (τ : ℍ) : thetaShadowPsi (ModularGroup.S • τ : ℍ) =
    Complex.exp (-3 * Real.pi * Complex.I / 4) *
      (UpperHalfPlane.denom ModularGroup.S τ) ^ (3 / 2 : ℂ) * thetaShadowPsi τ := by
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]; ring
  rw [hS, thetaShadowPsi_S τ.im_pos, ModularGroup.denom_S, cpow_three_halves_neg_I_mul τ.im_pos]

/-- The theta subgroup $\Gamma_\theta \le \mathrm{SL}_2(\mathbb{Z})$ consisting of matrices
$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $a \equiv d \pmod 2$ and
$b \equiv c \pmod 2$. -/
private lemma sl_det_eq_one (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.det_coe; rwa [Matrix.det_fin_two] at h

/-- Parity characterization of the theta group `ModularGroup.GammaTheta`:
$\gamma \in \Gamma_\theta$ iff $\gamma_{0,0} \equiv \gamma_{1,1} \pmod 2$ and
$\gamma_{0,1} \equiv \gamma_{1,0} \pmod 2$. -/
lemma mem_GammaTheta_iff_even (γ : SL(2, ℤ)) :
    γ ∈ ModularGroup.GammaTheta ↔ Even (γ 0 0 - γ 1 1) ∧ Even (γ 0 1 - γ 1 0) := by
  rw [ModularGroup.mem_GammaTheta_iff, Int.even_sub, Int.even_sub,
    ← even_iff_two_dvd, ← even_iff_two_dvd, ← even_iff_two_dvd, ← even_iff_two_dvd]
  have hev : ¬ Even (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) := by
    rw [sl_det_eq_one]; exact Int.not_even_one
  rw [Int.even_sub, Int.even_mul, Int.even_mul] at hev
  tauto

private lemma exists_even_shift_lt {a c : ℤ} (hc : c ≠ 0) (hpar : (a + c) % 2 = 1) :
    ∃ m : ℤ, (a + 2 * m * c).natAbs < c.natAbs := by
  let C : ℤ := |c|; have hC : 0 < C := abs_pos.mpr hc
  let r : ℤ := (a + C) % (2 * C); let q : ℤ := (a + C) / (2 * C)
  have hdiv := Int.mul_ediv_add_emod (a + C) (2 * C)
  have hr0 := Int.emod_nonneg (a + C) (by positivity : (2 * C) ≠ 0)
  have hr1 := Int.emod_lt_of_pos (a + C) (by positivity : 0 < 2 * C)
  let m : ℤ := if 0 < c then -q else q; refine ⟨m, ?_⟩
  have hmc : 2 * m * c = -(2 * C * q) := by
    dsimp [m, C]; split_ifs with hpos
    · rw [abs_of_pos hpos]; ring
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hc)]; ring
  have hval : a + 2 * m * c = r - C := by linarith
  have hne_neg : r ≠ 0 := by
    intro hr0'; have heven : a + 2 * (m * c) = -|c| := by
      have : r - C = -C := by rw [hr0', zero_sub]
      dsimp [C] at this; linarith
    rcases le_or_gt 0 c with hc0 | hc0
    · rw [abs_of_nonneg hc0] at heven; omega
    · rw [abs_of_neg hc0, neg_neg] at heven; omega
  rw [hval]; zify; cases abs_cases (r - C) <;> cases abs_cases c <;> omega

/-- The theta group `ModularGroup.GammaTheta` equals the subgroup generated by $T^2$ and $S$. -/
theorem gammaTheta_eq_closure :
    ModularGroup.GammaTheta = Subgroup.closure {ModularGroup.T ^ 2, ModularGroup.S} := by
  let H := Subgroup.closure ({ModularGroup.T ^ 2, ModularGroup.S} : Set SL(2, ℤ))
  have hT2_mem : ModularGroup.T ^ 2 ∈ ModularGroup.GammaTheta :=
    ModularGroup.T_sq_mem_GammaTheta
  have hS_mem : ModularGroup.S ∈ ModularGroup.GammaTheta :=
    ModularGroup.S_mem_GammaTheta
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · intro γ hγ; have hT2 : ModularGroup.T ^ 2 ∈ H := Subgroup.subset_closure (by simp)
    have hS : ModularGroup.S ∈ H := Subgroup.subset_closure (by simp)
    have hneg1 : (-1 : SL(2, ℤ)) ∈ H := (show ModularGroup.S ^ 2 = -1 by
      ext i j; have := ModularGroup.S_mul_S_eq; fin_cases i <;> fin_cases j <;> simp [sq]) ▸
      H.pow_mem hS 2
    suffices ∀ n : ℕ, ∀ A : SL(2, ℤ), A ∈ ModularGroup.GammaTheta →
        (A 1 0).natAbs = n → A ∈ H from this (γ 1 0).natAbs γ hγ rfl
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hA hn; by_cases hc : A 1 0 = 0
      · have hdet := sl_det_eq_one A; rw [hc, mul_zero, sub_zero] at hdet
        obtain ⟨k, hk⟩ : Even (A 0 1) := by
          simpa [hc] using ((mem_GammaTheta_iff_even A).mp hA).2
        have hk2 : A 0 1 = 2 * k := by omega
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
        · exact (show A = (ModularGroup.T ^ 2) ^ k by
            ext i j; rw [← zpow_natCast, ← _root_.zpow_mul, ModularGroup.coe_T_zpow]
            fin_cases i <;> fin_cases j <;> simp [ha, hc, hd, hk2]) ▸ H.zpow_mem hT2 k
        · exact (show A = (-1 : SL(2, ℤ)) * (ModularGroup.T ^ 2) ^ (-k) by
            ext i j; rw [← zpow_natCast, ← _root_.zpow_mul, coe_mul, ModularGroup.coe_T_zpow]
            fin_cases i <;> fin_cases j <;> simp [ha, hc, hd, hk2]) ▸
            H.mul_mem hneg1 (H.zpow_mem hT2 (-k))
      · have hpar : (A 0 0 + A 1 0) % 2 = 1 := by
          obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := (mem_GammaTheta_iff_even A).mp hA
          have hsq : A 0 0 * (A 0 0 - 2 * u) - (A 1 0 + 2 * v) * A 1 0 = 1 := by
            linear_combination sl_det_eq_one A + (A 0 0) * hu + (A 1 0) * hv
          have ha_eq := Int.mul_ediv_add_emod (A 0 0) 2
          have hc_eq := Int.mul_ediv_add_emod (A 1 0) 2
          rcases Int.emod_two_eq_zero_or_one (A 0 0) with h0 | h0 <;>
            rcases Int.emod_two_eq_zero_or_one (A 1 0) with h1 | h1
          · rw [h0, add_zero] at ha_eq; rw [h1, add_zero] at hc_eq; rw [← ha_eq, ← hc_eq] at hsq
            have : 2 * ((A 0 0 / 2) * (2 * (A 0 0 / 2) - 2 * u) -
                (2 * (A 1 0 / 2) + 2 * v) * (A 1 0 / 2)) = 1 := by linear_combination hsq
            omega
          · omega
          · omega
          · rw [h0] at ha_eq; rw [h1] at hc_eq; rw [← ha_eq, ← hc_eq] at hsq
            have : 2 * (2 * (A 0 0 / 2) ^ 2 + 2 * (A 0 0 / 2) - 2 * (A 0 0 / 2) * u - u -
                2 * (A 1 0 / 2) ^ 2 - 2 * (A 1 0 / 2) - 2 * (A 1 0 / 2) * v - v) = 1 := by
              linear_combination hsq
            omega
        obtain ⟨m, hm⟩ := exists_even_shift_lt hc hpar
        let B : SL(2, ℤ) := ModularGroup.S * ((ModularGroup.T ^ 2) ^ m * A)
        have hB10 : B 1 0 = A 0 0 + 2 * m * A 1 0 := by
          dsimp [B]; rw [← zpow_natCast, ← _root_.zpow_mul]
          simp only [ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
            cons_val_zero, cons_val_one, cons_val_fin_one]
          change ModularGroup.S 1 0 * _ + ModularGroup.S 1 1 * _ = _; simp [ModularGroup.coe_S]
        have hB_in := ih _ (by rw [hB10, ← hn]; exact hm) B
          (ModularGroup.GammaTheta.mul_mem hS_mem
            (ModularGroup.GammaTheta.mul_mem (ModularGroup.GammaTheta.zpow_mem hT2_mem m) hA)) rfl
        exact (show A = (ModularGroup.T ^ 2) ^ (-m) * (ModularGroup.S⁻¹ * B) by
          simp [B, ← mul_assoc]) ▸ H.mul_mem (H.zpow_mem hT2 (-m)) (H.mul_mem (H.inv_mem hS) hB_in)
  · rintro _ (rfl | rfl) <;> assumption

/-- The conjugated congruence subgroup $\Gamma_\Theta = D^{-1} \Gamma_1(16) D \cap
\mathrm{SL}_2(\mathbb{Z})$, where $D = \mathrm{diag}(2, 1)$, realized canonically as
`CongruenceSubgroup.conjGL (CongruenceSubgroup.Gamma1 16) (TauCeti.scaleGL 2)`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev gammaThetaConj : Subgroup SL(2, ℤ) :=
  CongruenceSubgroup.conjGL (CongruenceSubgroup.Gamma1 16) (TauCeti.scaleGL 2)

/-- Explicit congruence characterization of $\Gamma_\Theta$: $\delta \in \Gamma_\Theta$ iff
$\delta_{0,0} \equiv 1 \pmod{16}$, $\delta_{1,1} \equiv 1 \pmod{16}$, and $32 \mid \delta_{1,0}$. -/
lemma mem_gammaThetaConj_iff (δ : SL(2, ℤ)) :
    δ ∈ gammaThetaConj ↔ δ 0 0 % 16 = 1 ∧ δ 1 1 % 16 = 1 ∧ (32 : ℤ) ∣ δ 1 0 := by
  constructor
  · intro h
    rw [gammaThetaConj, CongruenceSubgroup.mem_conjGL] at h
    obtain ⟨γ, hγ, hmat⟩ := h
    have hmul : mapGL ℝ γ * TauCeti.scaleGL 2 = TauCeti.scaleGL 2 * mapGL ℝ δ :=
      (mul_inv_eq_iff_eq_mul.mp hmat.symm).symm
    have hmat' := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) hmul
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hmat'
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hmat'
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hmat'
    simp only [Units.val_mul, TauCeti.coe_scaleGL, mapGL_coe_matrix, algebraMap_int_eq,
      map_apply_coe, Matrix.map_apply, Int.coe_castRingHom, Matrix.mul_apply, Fin.sum_univ_two,
      of_apply, cons_val_zero, cons_val_one, cons_val_fin_one, Nat.cast_ofNat, zero_mul, one_mul,
      add_zero, zero_add] at h00 h10 h11
    have hγ00 : γ 0 0 = δ 0 0 := by
      have h00' : (γ 0 0 : ℝ) * 2 = 2 * (δ 0 0 : ℝ) := by simpa using h00
      have : (γ 0 0 : ℝ) = (δ 0 0 : ℝ) := by linarith
      exact_mod_cast this
    have hγ11 : γ 1 1 = δ 1 1 := by
      have h11' : (γ 1 1 : ℝ) = (δ 1 1 : ℝ) := by simpa using h11
      exact_mod_cast h11'
    have hγ10 : δ 1 0 = 2 * γ 1 0 := by
      have h10' : (γ 1 0 : ℝ) * 2 = (δ 1 0 : ℝ) := by simpa using h10
      have : (δ 1 0 : ℝ) = (2 * γ 1 0 : ℝ) := by linarith
      exact_mod_cast this
    rw [CongruenceSubgroup.Gamma1_mem] at hγ
    have hd00 := (ZMod.intCast_zmod_eq_zero_iff_dvd (δ 0 0 - 1) 16).mp
      (by push_cast; simp [← hγ00, hγ.1])
    have hd11 := (ZMod.intCast_zmod_eq_zero_iff_dvd (δ 1 1 - 1) 16).mp
      (by push_cast; simp [← hγ11, hγ.2.1])
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 16).mp (by simpa using hγ.2.2)
    have hk' : γ 1 0 = 16 * k := by simpa using hk
    exact ⟨by omega, by omega, ⟨k, by linarith⟩⟩
  · rintro ⟨h00, h11, ⟨k, hk⟩⟩
    have hc : δ 1 0 = ((2 : ℕ) : ℤ) * (16 * k) := by simp [hk]; ring
    let γ : SL(2, ℤ) := TauCeti.conjScale 2 δ (16 * k) hc
    have hγ_mem : γ ∈ CongruenceSubgroup.Gamma1 16 := by
      rw [CongruenceSubgroup.Gamma1_mem]; refine ⟨?_, ?_, ?_⟩
      · rw [← sub_eq_zero]
        have hd : (16 : ℤ) ∣ (γ 0 0 - 1) := by
          refine ⟨δ 0 0 / 16, ?_⟩
          have h0 : γ 0 0 = δ 0 0 := by simp [γ]
          rw [h0]; omega
        simpa [Int.cast_sub, Int.cast_one] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr hd
      · rw [← sub_eq_zero]
        have hd : (16 : ℤ) ∣ (γ 1 1 - 1) := by
          refine ⟨δ 1 1 / 16, ?_⟩
          have h1 : γ 1 1 = δ 1 1 := by simp [γ, TauCeti.conjScale_apply_one_one]
          rw [h1]; omega
        simpa [Int.cast_sub, Int.cast_one] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr hd
      · have h10 : γ 1 0 = 16 * k := by simp [γ]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 16).mpr ⟨k, h10⟩
    rw [gammaThetaConj, CongruenceSubgroup.mem_conjGL]
    exact ⟨γ, hγ_mem, (TauCeti.mapGL_conjScale δ (16 * k) hc).symm⟩

/-- Conjugation isomorphism $\delta \mapsto D \delta D^{-1}$ from $\Gamma_\Theta$ into
$\mathrm{SL}_2(\mathbb{Z})$, sending $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ to
$\begin{pmatrix} a & 2b \\ c/2 & d \end{pmatrix}$, built via `TauCeti.conjScale 2`. -/
@[nolint defsWithUnderscore]
def conjByD : gammaThetaConj →* SL(2, ℤ) where
  toFun δ := TauCeti.conjScale 2 δ.1 (δ.1 1 0 / 2) (by
    have hdvd : (32 : ℤ) ∣ δ.1 1 0 := ((mem_gammaThetaConj_iff δ.1).mp δ.2).2.2
    have hdiv : 2 * (δ.1 1 0 / 2) = δ.1 1 0 := Int.mul_ediv_cancel' (by omega)
    simpa using hdiv.symm)
  map_one' := by
    apply (Matrix.SpecialLinearGroup.mapGL_inj (S := ℝ) _ _).mp
    rw [← TauCeti.mapGL_conjScale]; simp
  map_mul' δ₁ δ₂ := by
    apply (Matrix.SpecialLinearGroup.mapGL_inj (S := ℝ) _ _).mp
    rw [map_mul, ← TauCeti.mapGL_conjScale, ← TauCeti.mapGL_conjScale,
      ← TauCeti.mapGL_conjScale, Subgroup.coe_mul, map_mul]
    group

@[simp] lemma conjByD_apply_zero_zero (δ : gammaThetaConj) : (conjByD δ) 0 0 = δ.1 0 0 := by
  simp [conjByD]

@[simp] lemma conjByD_apply_zero_one (δ : gammaThetaConj) : (conjByD δ) 0 1 = 2 * δ.1 0 1 := by
  simp [conjByD]

@[simp] lemma conjByD_apply_one_zero (δ : gammaThetaConj) : (conjByD δ) 1 0 = δ.1 1 0 / 2 := by
  simp [conjByD]

@[simp] lemma conjByD_apply_one_one (δ : gammaThetaConj) : (conjByD δ) 1 1 = δ.1 1 1 := by
  simp [conjByD]

/-- The conjugated matrix `conjByD δ` lies in $\Gamma_1(16)$. -/
lemma conjByD_mem_gamma1 (δ : gammaThetaConj) : conjByD δ ∈ CongruenceSubgroup.Gamma1 16 := by
  obtain ⟨h00, h11, ⟨k, hk⟩⟩ := (mem_gammaThetaConj_iff δ.1).mp δ.2
  rw [CongruenceSubgroup.Gamma1_mem]; refine ⟨?_, ?_, ?_⟩
  · rw [← sub_eq_zero]; have hd : (16 : ℤ) ∣ ((conjByD δ) 0 0 - 1) := ⟨δ.1 0 0 / 16, by simp; omega⟩
    simpa [Int.cast_sub, Int.cast_one] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr hd
  · rw [← sub_eq_zero]; have hd : (16 : ℤ) ∣ ((conjByD δ) 1 1 - 1) := ⟨δ.1 1 1 / 16, by simp; omega⟩
    simpa [Int.cast_sub, Int.cast_one] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr hd
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((conjByD δ) 1 0) 16).mpr ⟨k, by simp; omega⟩

/-- The conjugated matrix `conjByD δ` lies in `ModularGroup.GammaTheta`. -/
lemma conjByD_mem_gammaTheta (δ : gammaThetaConj) :
    conjByD δ ∈ ModularGroup.GammaTheta := by
  obtain ⟨h00, h11, ⟨k, hk⟩⟩ := (mem_gammaThetaConj_iff δ.1).mp δ.2; rw [mem_GammaTheta_iff_even]
  refine ⟨⟨(δ.1 0 0 - δ.1 1 1) / 2, by simp; omega⟩, ⟨δ.1 0 1 - 8 * k, by simp; omega⟩⟩

/-- Matrix conjugation identity $D \delta = (\mathrm{conjByD}\, \delta) D$. -/
lemma conjByD_mul_D (δ : gammaThetaConj) :
    !![(2 : ℤ), 0; 0, 1] * δ.1.1 = (conjByD δ).1 * !![(2 : ℤ), 0; 0, 1] := by
  have hdvd : (32 : ℤ) ∣ δ.1 1 0 := ((mem_gammaThetaConj_iff δ.1).mp δ.2).2.2
  have hdiv : δ.1 1 0 / 2 * 2 = δ.1 1 0 := Int.ediv_mul_cancel (by omega)
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    change _ = (conjByD δ) _ _ * _ + (conjByD δ) _ _ * _; simp [hdiv, mul_comm]

/-- Compatibility of the Möbius action with doubling: `(conjByD δ) • (2 • τ) = 2 • (δ • τ)`. -/
lemma conjByD_smul_two (δ : gammaThetaConj) (τ : ℍ) : conjByD δ •
    ((⟨2, two_pos⟩ : {x : ℝ // 0 < x}) • τ) = (⟨2, two_pos⟩ : {x : ℝ // 0 < x}) • (δ.1 • τ) := by
  have hdvd : (32 : ℤ) ∣ δ.1 1 0 := ((mem_gammaThetaConj_iff δ.1).mp δ.2).2.2
  have hdiv : (2 : ℂ) * ((δ.1 1 0 / 2 : ℤ) : ℂ) = (δ.1 1 0 : ℂ) := by
    exact_mod_cast Int.mul_ediv_cancel' (by omega)
  ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_pos_real_smul,
    UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Complex.real_smul, Complex.ofReal_ofNat, eq_intCast, conjByD_apply_zero_zero,
    conjByD_apply_zero_one, conjByD_apply_one_zero, conjByD_apply_one_one]; push_cast
  rw [show ((δ.1 1 0 / 2 : ℤ) : ℂ) * (2 * (τ : ℂ)) + (δ.1 1 1 : ℂ) =
      (δ.1 1 0 : ℂ) * (τ : ℂ) + (δ.1 1 1 : ℂ) by linear_combination (τ : ℂ) * hdiv]; ring

/-- Compatibility of the automorphy denominator with doubling:
`UpperHalfPlane.denom (conjByD δ) (2 * τ) = UpperHalfPlane.denom δ τ`. -/
lemma conjByD_denom_two (δ : gammaThetaConj) (τ : ℍ) :
    UpperHalfPlane.denom (conjByD δ) (2 * (τ : ℂ)) = UpperHalfPlane.denom δ.1 τ := by
  have hdvd : (32 : ℤ) ∣ δ.1 1 0 := ((mem_gammaThetaConj_iff δ.1).mp δ.2).2.2
  have hdiv : (2 : ℂ) * ((δ.1 1 0 / 2 : ℤ) : ℂ) = (δ.1 1 0 : ℂ) := by
    exact_mod_cast Int.mul_ediv_cancel' (by omega)
  change ((conjByD δ) 1 0 : ℂ) * (2 * (τ : ℂ)) + ((conjByD δ) 1 1 : ℂ) =
    (δ.1 1 0 : ℂ) * (τ : ℂ) + (δ.1 1 1 : ℂ)
  simp only [conjByD_apply_one_zero, conjByD_apply_one_one]; linear_combination (τ : ℂ) * hdiv

private lemma sl_denom_mul (γ₁ γ₂ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom (γ₁ * γ₂ : SL(2, ℤ)) τ =
      UpperHalfPlane.denom γ₁ ((γ₂ • τ : ℍ) : ℂ) * UpperHalfPlane.denom γ₂ τ := by
  have h := UpperHalfPlane.denom_cocycle_σ (Matrix.SpecialLinearGroup.mapGL ℝ γ₁)
    (Matrix.SpecialLinearGroup.mapGL ℝ γ₂) τ
  have hσ : UpperHalfPlane.σ (Matrix.SpecialLinearGroup.mapGL ℝ γ₂) =
      ContinuousAlgEquiv.refl ℝ ℂ := by simp [UpperHalfPlane.σ]
  have hmap (γ : SL(2, ℤ)) (w : ℂ) : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) w =
      UpperHalfPlane.denom γ w := by
    simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  have hsmul : (Matrix.SpecialLinearGroup.mapGL ℝ γ₂) • τ = γ₂ • τ := rfl
  rwa [hσ, ContinuousAlgEquiv.refl_apply, ← map_mul, hmap, hmap, hmap, hsmul] at h

private lemma continuous_denom_cpow_three_halves (γ : SL(2, ℤ)) :
    Continuous (fun τ : ℍ ↦ (UpperHalfPlane.denom γ τ) ^ (3 / 2 : ℂ)) := by
  by_cases hc : γ 1 0 = 0
  · exact (show (fun τ : ℍ ↦ (UpperHalfPlane.denom γ τ) ^ (3 / 2 : ℂ)) =
      fun _ ↦ ((γ 1 1 : ℂ) ^ (3 / 2 : ℂ)) by ext τ; simp [ModularGroup.denom_apply, hc]) ▸
      continuous_const
  · refine continuous_iff_continuousAt.mpr fun τ ↦ ?_
    have hcont_den : Continuous (fun w : ℍ ↦ UpperHalfPlane.denom γ w) := by
      simp_rw [ModularGroup.denom_apply]
      exact (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
    have hslit : UpperHalfPlane.denom γ τ ∈ Complex.slitPlane := Or.inr <| by
      rw [ModularGroup.denom_apply]
      have him : ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)).im = (γ 1 0 : ℝ) * τ.im := by
        simp [Complex.add_im, Complex.mul_im]
      rw [him]; exact mul_ne_zero (Int.cast_ne_zero.mpr hc) τ.im_ne_zero
    exact (_root_.continuousAt_cpow_const hslit).comp (f := fun w : ℍ ↦ UpperHalfPlane.denom γ w)
      (hcont_den.continuousAt (x := τ))

private lemma exists_sign_denom_cpow_mul (γ₁ γ₂ : SL(2, ℤ)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∀ τ : ℍ,
      (UpperHalfPlane.denom (γ₁ * γ₂ : SL(2, ℤ)) τ) ^ (3 / 2 : ℂ) =
        s * (UpperHalfPlane.denom γ₁ ((γ₂ • τ : ℍ) : ℂ)) ^ (3 / 2 : ℂ) *
          (UpperHalfPlane.denom γ₂ τ) ^ (3 / 2 : ℂ) := by
  let f : ℍ → ℂ := fun τ ↦ (UpperHalfPlane.denom (γ₁ * γ₂ : SL(2, ℤ)) τ) ^ (3 / 2 : ℂ) /
    ((UpperHalfPlane.denom γ₁ ((γ₂ • τ : ℍ) : ℂ)) ^ (3 / 2 : ℂ) *
      (UpperHalfPlane.denom γ₂ τ) ^ (3 / 2 : ℂ))
  have hne (τ : ℍ) : (UpperHalfPlane.denom γ₁ ((γ₂ • τ : ℍ) : ℂ)) ^ (3 / 2 : ℂ) *
        (UpperHalfPlane.denom γ₂ τ) ^ (3 / 2 : ℂ) ≠ 0 := mul_ne_zero
    ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr
      (UpperHalfPlane.denom_ne_zero _ _))
    ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr
      (UpperHalfPlane.denom_ne_zero _ _))
  have hf_sq (τ : ℍ) : f τ ^ 2 = 1 := by
    have hpow2 {w : ℂ} (hw : w ≠ 0) : (w ^ (3 / 2 : ℂ)) ^ 2 = w ^ 3 := by
      rw [sq, ← Complex.cpow_add _ _ hw]; norm_num
    dsimp [f]; rw [div_pow, mul_pow, hpow2 (UpperHalfPlane.denom_ne_zero _ _),
      hpow2 (UpperHalfPlane.denom_ne_zero _ _), hpow2 (UpperHalfPlane.denom_ne_zero _ _),
      sl_denom_mul, mul_pow]
    exact div_self (mul_ne_zero (pow_ne_zero 3 (UpperHalfPlane.denom_ne_zero _ _))
      (pow_ne_zero 3 (UpperHalfPlane.denom_ne_zero _ _)))
  have hf_or (τ : ℍ) : f τ = 1 ∨ f τ = -1 := sq_eq_one_iff.mp (hf_sq τ)
  have hf_cont : Continuous f := Continuous.div (continuous_denom_cpow_three_halves (γ₁ * γ₂))
    (((continuous_denom_cpow_three_halves γ₁).comp
      (continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ γ₂))).mul
      (continuous_denom_cpow_three_halves γ₂)) hne
  have hclopen : IsClopen {τ : ℍ | f τ = f UpperHalfPlane.I} := by
    refine ⟨isClosed_singleton.preimage hf_cont, ?_⟩
    have hcomp : ({τ : ℍ | f τ = f UpperHalfPlane.I}ᶜ : Set ℍ) =
        {τ : ℍ | f τ = -(f UpperHalfPlane.I)} := by
      ext τ; rcases hf_or τ with h | h <;> rcases hf_or UpperHalfPlane.I with hI | hI <;>
        simp [h, hI] <;> norm_num
    rw [← isClosed_compl_iff, hcomp]; exact isClosed_singleton.preimage hf_cont
  have huniv : {τ : ℍ | f τ = f UpperHalfPlane.I} = Set.univ :=
    (isClopen_iff.mp hclopen).resolve_left fun h0 ↦ (h0 ▸ rfl : UpperHalfPlane.I ∈ (∅ : Set ℍ))
  refine ⟨f UpperHalfPlane.I, hf_or UpperHalfPlane.I, fun τ ↦ ?_⟩
  have hτ : f τ = f UpperHalfPlane.I := by
    have hm : τ ∈ {τ : ℍ | f τ = f UpperHalfPlane.I} := by rw [huniv]; trivial
    exact hm
  have hmul : f τ * ((UpperHalfPlane.denom γ₁ ((γ₂ • τ : ℍ) : ℂ)) ^ (3 / 2 : ℂ) *
        (UpperHalfPlane.denom γ₂ τ) ^ (3 / 2 : ℂ)) =
      (UpperHalfPlane.denom (γ₁ * γ₂ : SL(2, ℤ)) τ) ^ (3 / 2 : ℂ) := div_mul_cancel₀ _ (hne τ)
  rw [hτ] at hmul; linear_combination -hmul

private lemma denom_mapGL_inv (x : SL(2, ℤ)) (τ : ℍ) : UpperHalfPlane.denom
    (Matrix.SpecialLinearGroup.mapGL ℝ x⁻¹) τ = UpperHalfPlane.denom x⁻¹ τ := by rw [map_inv]; rfl

private lemma exists_sign_denom_cpow_inv (x : SL(2, ℤ)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∀ τ : ℍ, 1 = s * (UpperHalfPlane.denom x ((x⁻¹ • τ : ℍ) : ℂ)) ^
      (3 / 2 : ℂ) * (UpperHalfPlane.denom x⁻¹ τ) ^ (3 / 2 : ℂ) := by
  obtain ⟨s, hs_or, hs_eq⟩ := exists_sign_denom_cpow_mul x x⁻¹; refine ⟨s, hs_or, fun τ ↦ ?_⟩
  have h := hs_eq τ; have h1 : (UpperHalfPlane.denom (1 : SL(2, ℤ)) τ) ^ (3 / 2 : ℂ) = 1 := by
    simp [UpperHalfPlane.denom]
  rw [mul_inv_cancel, h1] at h
  change 1 = s * (UpperHalfPlane.denom x ((x⁻¹ • τ : ℍ) : ℂ)) ^ (3 / 2 : ℂ) *
    (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ x⁻¹) τ) ^ (3 / 2 : ℂ) at h
  rwa [denom_mapGL_inv] at h

private lemma denom_T_sq (τ : ℍ) : UpperHalfPlane.denom (ModularGroup.T ^ 2) τ = 1 := by
  have hT2 : (ModularGroup.T ^ 2 : SL(2, ℤ)) = ModularGroup.T ^ (2 : ℤ) := rfl
  have h : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ (2 : ℤ))) τ =
      1 := by
    change ((ModularGroup.T ^ (2 : ℤ) : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) +
      ((ModularGroup.T ^ (2 : ℤ) : SL(2, ℤ)) 1 1 : ℂ) = 1
    rw [ModularGroup.coe_T_zpow]; simp
  rw [← hT2, map_pow] at h; exact h

private lemma denom_mapGL_T_sq (τ : ℍ) :
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ 2)) τ = 1 := by
  rw [map_pow]; exact denom_T_sq τ

private lemma thetaShadowPsi_T_sq_smul (τ : ℍ) :
    thetaShadowPsi ((ModularGroup.T ^ 2 • τ : ℍ) : ℂ) =
      Complex.exp (Real.pi * Complex.I / 4) *
        (UpperHalfPlane.denom (ModularGroup.T ^ 2) τ) ^ (3 / 2 : ℂ) * thetaShadowPsi τ := by
  have hsmul : ((ModularGroup.T ^ 2 • τ : ℍ) : ℂ) = (τ : ℂ) + 2 := by
    rw [show (ModularGroup.T ^ 2 : SL(2, ℤ)) = ModularGroup.T ^ (2 : ℤ) from rfl,
      UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
  rw [hsmul, denom_T_sq, Complex.one_cpow, mul_one, thetaShadowPsi_add_two]

/-- Existence and uniqueness of the unit-modulus weight-$3/2$ automorphy multiplier of
$\Theta_\psi$ on $\Gamma_\theta$. -/
theorem exists_unique_multiplier_gammaTheta (γ : SL(2, ℤ)) (hγ : γ ∈ ModularGroup.GammaTheta) :
    ∃! μ : ℂ, ‖μ‖ = 1 ∧ ∀ τ : ℍ,
      thetaShadowPsi (γ • τ : ℍ) =
        μ * (UpperHalfPlane.denom γ τ) ^ (3 / 2 : ℂ) * thetaShadowPsi τ := by
  have hex : ∃ μ : ℂ, ‖μ‖ = 1 ∧ ∀ τ : ℍ, thetaShadowPsi (γ • τ : ℍ) =
      μ * (UpperHalfPlane.denom γ τ) ^ (3 / 2 : ℂ) * thetaShadowPsi τ := by
    rw [gammaTheta_eq_closure] at hγ
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · refine ⟨Complex.exp (Real.pi * Complex.I / 4), ?_, fun τ ↦ ?_⟩
        · rw [show (Real.pi : ℂ) * Complex.I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        · simpa [denom_mapGL_T_sq, denom_T_sq] using thetaShadowPsi_T_sq_smul τ
      · refine ⟨Complex.exp (-3 * Real.pi * Complex.I / 4), ?_, thetaShadowPsi_S_smul⟩
        rw [show -3 * (Real.pi : ℂ) * Complex.I / 4 = ((-3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    | one => exact ⟨1, norm_one, fun τ ↦ by simp [UpperHalfPlane.denom]⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨μ₁, hμ₁n, hμ₁⟩; rcases ihy with ⟨μ₂, hμ₂n, hμ₂⟩
      obtain ⟨s, hs_or, hs_eq⟩ := exists_sign_denom_cpow_mul x y
      have hs_norm : ‖s‖ = 1 := by rcases hs_or with rfl | rfl <;> simp
      have hs_sq : s * s = 1 := by rcases hs_or with rfl | rfl <;> norm_num
      refine ⟨μ₁ * μ₂ * s, by rw [norm_mul, norm_mul, hμ₁n, hμ₂n, hs_norm]; norm_num, fun τ ↦ ?_⟩
      rw [mul_smul, hμ₁ (y • τ), hμ₂ τ, hs_eq τ]
      calc μ₁ * (UpperHalfPlane.denom x ((y • τ : ℍ) : ℂ)) ^ (3 / 2 : ℂ) *
            (μ₂ * (UpperHalfPlane.denom y τ) ^ (3 / 2 : ℂ) * thetaShadowPsi τ)
          = (μ₁ * μ₂ * (s * s)) * (UpperHalfPlane.denom x ((y • τ : ℍ) : ℂ)) ^ (3 / 2 : ℂ) *
              (UpperHalfPlane.denom y τ) ^ (3 / 2 : ℂ) * thetaShadowPsi τ := by rw [hs_sq]; ring
        _ = _ := by ring
    | inv x _ ihx =>
      rcases ihx with ⟨μ, hμn, hμ⟩; obtain ⟨s, hs_or, hs_id⟩ := exists_sign_denom_cpow_inv x
      have hs_norm : ‖s‖ = 1 := by rcases hs_or with rfl | rfl <;> simp
      have hμ0 : μ ≠ 0 := by rw [← norm_ne_zero_iff, hμn]; exact one_ne_zero
      refine ⟨μ⁻¹ * s, by rw [norm_mul, norm_inv, hμn, inv_one, one_mul, hs_norm], fun τ ↦ ?_⟩
      have hτ := hμ (x⁻¹ • τ); rw [← mul_smul, mul_inv_cancel, one_smul] at hτ
      have hs_id' := hs_id τ
      change thetaShadowPsi (x⁻¹ • τ : ℍ) = (μ⁻¹ * s) * (UpperHalfPlane.denom
        (Matrix.SpecialLinearGroup.mapGL ℝ x⁻¹) τ) ^ (3 / 2 : ℂ) * thetaShadowPsi τ
      rw [denom_mapGL_inv]
      calc thetaShadowPsi (x⁻¹ • τ : ℍ)
          = (μ⁻¹ * μ) * (s * (UpperHalfPlane.denom x ((x⁻¹ • τ : ℍ) : ℂ)) ^ (3 / 2 : ℂ) *
              (UpperHalfPlane.denom x⁻¹ τ) ^ (3 / 2 : ℂ)) * thetaShadowPsi (x⁻¹ • τ : ℍ) := by
            rw [inv_mul_cancel₀ hμ0, ← hs_id', one_mul, one_mul]
        _ = (μ⁻¹ * s) * (UpperHalfPlane.denom x⁻¹ τ) ^ (3 / 2 : ℂ) * (μ * (UpperHalfPlane.denom x
              ((x⁻¹ • τ : ℍ) : ℂ)) ^ (3 / 2 : ℂ) * thetaShadowPsi (x⁻¹ • τ : ℍ)) := by ring
        _ = _ := by rw [← hτ]
  rcases hex with ⟨μ, hμn, hμ⟩; refine ⟨μ, ⟨hμn, hμ⟩, fun μ' ⟨_, hμ'⟩ ↦ ?_⟩
  have hI := (hμ' UpperHalfPlane.I).symm.trans (hμ UpperHalfPlane.I)
  have hden0 : (UpperHalfPlane.denom γ UpperHalfPlane.I) ^ (3 / 2 : ℂ) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr
      (UpperHalfPlane.denom_ne_zero γ UpperHalfPlane.I)
  have hθI : thetaShadowPsi (UpperHalfPlane.I : ℍ) ≠ 0 := by
    simpa [UpperHalfPlane.coe_I] using thetaShadowPsi_I_ne_zero
  exact mul_right_cancel₀ (mul_ne_zero hden0 hθI) (by simpa only [mul_assoc] using hI)

/-- The canonical weight-$3/2$ multiplier system $\mu_\psi(\gamma)$ of $\Theta_\psi$ on
`ModularGroup.GammaTheta` (extended by $1$ outside `ModularGroup.GammaTheta`). -/
@[nolint defsWithUnderscore]
noncomputable def muPsi (γ : SL(2, ℤ)) : ℂ := by
  classical
  exact if h : γ ∈ ModularGroup.GammaTheta then
    (exists_unique_multiplier_gammaTheta γ h).choose else 1

/-- Every value of `muPsi` has unit modulus. -/
@[simp] lemma norm_muPsi (γ : SL(2, ℤ)) : ‖muPsi γ‖ = 1 := by
  classical
  dsimp [muPsi]; split_ifs with h
  · exact (exists_unique_multiplier_gammaTheta γ h).choose_spec.1.1
  · exact norm_one

/-- `muPsi γ` is nonzero for every $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
lemma muPsi_ne_zero (γ : SL(2, ℤ)) : muPsi γ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_muPsi]; exact one_ne_zero

/-- Weight-$3/2$ modular transformation law of $\Theta_\psi$ on all of `ModularGroup.GammaTheta`:
$\Theta_\psi(\gamma \cdot \tau) = \mu_\psi(\gamma) (c\tau + d)^{3/2} \Theta_\psi(\tau)$. -/
theorem thetaShadowPsi_smul {γ : SL(2, ℤ)} (hγ : γ ∈ ModularGroup.GammaTheta) (τ : ℍ) :
    thetaShadowPsi (γ • τ : ℍ) =
      muPsi γ * (UpperHalfPlane.denom γ τ) ^ (3 / 2 : ℂ) * thetaShadowPsi τ := by
  classical
  have hspec : muPsi γ = (exists_unique_multiplier_gammaTheta γ hγ).choose := by simp [muPsi, hγ]
  rw [hspec]; exact (exists_unique_multiplier_gammaTheta γ hγ).choose_spec.1.2 τ

private lemma muPsi_eq_of_eq {γ : SL(2, ℤ)} (hγ : γ ∈ ModularGroup.GammaTheta) {μ : ℂ}
    (hnorm : ‖μ‖ = 1) (heq : ∀ τ : ℍ, thetaShadowPsi (γ • τ : ℍ) =
        μ * (UpperHalfPlane.denom γ τ) ^ (3 / 2 : ℂ) * thetaShadowPsi τ) : muPsi γ = μ := by
  classical
  have huniq := (exists_unique_multiplier_gammaTheta γ hγ).choose_spec.2
  have hspec : muPsi γ = (exists_unique_multiplier_gammaTheta γ hγ).choose := by simp [muPsi, hγ]
  rw [hspec]; exact (huniq μ ⟨hnorm, heq⟩).symm

@[simp] lemma muPsi_one : muPsi 1 = 1 :=
  muPsi_eq_of_eq ModularGroup.GammaTheta.one_mem norm_one fun τ ↦ by simp [UpperHalfPlane.denom]

@[simp] lemma muPsi_T_sq : muPsi (ModularGroup.T ^ 2) = Complex.exp (Real.pi * Complex.I / 4) := by
  refine muPsi_eq_of_eq ModularGroup.T_sq_mem_GammaTheta ?_ fun τ ↦ ?_
  · rw [show (Real.pi : ℂ) * Complex.I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  · simpa [denom_mapGL_T_sq, denom_T_sq] using thetaShadowPsi_T_sq_smul τ

@[simp] lemma muPsi_S : muPsi ModularGroup.S = Complex.exp (-3 * Real.pi * Complex.I / 4) := by
  refine muPsi_eq_of_eq ModularGroup.S_mem_GammaTheta ?_ thetaShadowPsi_S_smul
  rw [show -3 * (Real.pi : ℂ) * Complex.I / 4 = ((-3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Weight-$3/2$ transformation law of $\tau \mapsto \Theta_\psi(2\tau)$ under $\Gamma_\Theta$. -/
theorem thetaShadowPsi_two_mul_smul (δ : gammaThetaConj) (τ : ℍ) :
    thetaShadowPsi (2 * ((δ.1 • τ : ℍ) : ℂ)) =
      muPsi (conjByD δ) * (UpperHalfPlane.denom δ.1 τ) ^ (3 / 2 : ℂ) *
        thetaShadowPsi (2 * (τ : ℂ)) := by
  let twoτ : ℍ := (⟨2, two_pos⟩ : {x : ℝ // 0 < x}) • τ
  have hsmul := thetaShadowPsi_smul (conjByD_mem_gammaTheta δ) twoτ
  have h2τ : (twoτ : ℂ) = 2 * (τ : ℂ) := by
    simp only [twoτ, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]; norm_cast
  have h2δτ : ((conjByD δ • twoτ : ℍ) : ℂ) = 2 * ((δ.1 • τ : ℍ) : ℂ) := by
    rw [conjByD_smul_two]; simp only [UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
    norm_cast
  rwa [h2δτ, h2τ, conjByD_denom_two] at hsmul

private lemma norm_cpow_of_im_zero {w s : ℂ} (hw : w ≠ 0) (hs : s.im = 0) :
    ‖w ^ s‖ = ‖w‖ ^ s.re := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp]
  simp [Complex.mul_re, Complex.log_re, hs, Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

private lemma thetaShadowPsi_cusp_bound_aux {γ : SL(2, ℤ)} (hγ : γ ∈ ModularGroup.GammaTheta)
    (hc : γ 1 0 ≠ 0) (K : ℝ) : ∃ C > 0, ∃ c₀ > 0, ∀ w : ℂ, 0 < w.im → w.im ≤ 1 →
      |w.re - (-(γ 1 1 : ℝ) / (γ 1 0 : ℝ))| ≤ K * w.im →
      ‖thetaShadowPsi w‖ ≤ C * w.im ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / w.im) := by
  have hc_real : (γ 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  let y₀ : ℝ := Real.pi / (8 * (γ 1 0 : ℝ) ^ 2 * (K ^ 2 + 1)); have hy₀ : 0 < y₀ := by positivity
  obtain ⟨C₁, hC₁, hdecay⟩ := norm_thetaShadowPsi_le_of_le_im
    (y₀ := 1 / ((γ 1 0 : ℝ) ^ 2 * (K ^ 2 + 1))) (by positivity)
  let C : ℝ := |(γ 1 0 : ℝ)| ^ (-(3 / 2 : ℝ)) * C₁
  refine ⟨C, mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hc_real) _) hC₁, y₀, hy₀,
    fun w hw_pos hw_le hcone ↦ ?_⟩
  let τ : ℍ := ⟨w, hw_pos⟩; have hden0 := UpperHalfPlane.denom_ne_zero γ τ
  have hden_cpow0 : (UpperHalfPlane.denom γ τ) ^ (3 / 2 : ℂ) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hden0
  have hθw : thetaShadowPsi w = (muPsi γ)⁻¹ * ((UpperHalfPlane.denom γ τ) ^ (3 / 2 : ℂ))⁻¹ *
      thetaShadowPsi (γ • τ : ℍ) := by
    have hsmul := thetaShadowPsi_smul hγ τ; change thetaShadowPsi (τ : ℂ) = _
    rw [hsmul]; field_simp [muPsi_ne_zero γ, hden_cpow0]
  have hnorm_θw : ‖thetaShadowPsi w‖ =
      ‖UpperHalfPlane.denom γ τ‖ ^ (-(3 / 2 : ℝ)) * ‖thetaShadowPsi (γ • τ : ℍ)‖ := by
    rw [hθw, norm_mul, norm_mul, norm_inv, norm_muPsi, inv_one, one_mul, norm_inv,
      norm_cpow_of_im_zero hden0 (by simp), ← Real.rpow_neg (norm_nonneg _)]; norm_num
  have him_den : (UpperHalfPlane.denom γ τ).im = (γ 1 0 : ℝ) * w.im := by
    rw [ModularGroup.denom_apply]; simp [τ]
  have hden_ge : |(γ 1 0 : ℝ)| * w.im ≤ ‖UpperHalfPlane.denom γ τ‖ :=
    (show |(γ 1 0 : ℝ)| * w.im = |(UpperHalfPlane.denom γ τ).im| by
      rw [him_den, abs_mul, abs_of_pos hw_pos]) ▸ Complex.abs_im_le_norm (UpperHalfPlane.denom γ τ)
  have hden_rpow : ‖UpperHalfPlane.denom γ τ‖ ^ (-(3 / 2 : ℝ)) ≤
      |(γ 1 0 : ℝ)| ^ (-(3 / 2 : ℝ)) * w.im ^ (-(3 / 2 : ℝ)) :=
    (Real.rpow_le_rpow_of_nonpos (mul_pos (abs_pos.mpr hc_real) hw_pos) hden_ge
      (by norm_num : -(3 / 2 : ℝ) ≤ 0)).trans_eq (Real.mul_rpow (abs_nonneg _) hw_pos.le)
  have hnormSq_den : Complex.normSq (UpperHalfPlane.denom γ τ) ≤
      (γ 1 0 : ℝ) ^ 2 * (K ^ 2 + 1) * w.im ^ 2 := by
    have hre : (UpperHalfPlane.denom γ τ).re =
        (γ 1 0 : ℝ) * (w.re - -(γ 1 1 : ℝ) / (γ 1 0 : ℝ)) := by
      rw [ModularGroup.denom_apply]; simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, zero_mul, sub_zero, τ]; field_simp [hc_real]; ring
    have hdiff_sq : (w.re - -(γ 1 1 : ℝ) / (γ 1 0 : ℝ)) ^ 2 ≤ K ^ 2 * w.im ^ 2 := by
      rw [← sq_abs (w.re - _), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hcone 2
    rw [Complex.normSq_apply, hre, him_den, ← sq, ← sq]; nlinarith [sq_nonneg (γ 1 0 : ℝ)]
  have him_smul : 1 / ((γ 1 0 : ℝ) ^ 2 * (K ^ 2 + 1) * w.im) ≤ (γ • τ).im := by
    rw [ModularGroup.im_smul_eq_div_normSq]
    exact (show 1 / ((γ 1 0 : ℝ) ^ 2 * (K ^ 2 + 1) * w.im) =
      w.im / ((γ 1 0 : ℝ) ^ 2 * (K ^ 2 + 1) * w.im ^ 2) by field_simp [hw_pos.ne']).trans_le
      (div_le_div_of_nonneg_left hw_pos.le (Complex.normSq_pos.mpr hden0) hnormSq_den)
  have him_y0 : 1 / ((γ 1 0 : ℝ) ^ 2 * (K ^ 2 + 1)) ≤ (γ • τ).im := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) him_smul
    have hpos_coeff : 0 ≤ (γ 1 0 : ℝ) ^ 2 * (K ^ 2 + 1) := by positivity
    nlinarith
  have hθ_smul_le : ‖thetaShadowPsi (γ • τ : ℍ)‖ ≤ C₁ * Real.exp (-y₀ / w.im) := by
    refine (hdecay (γ • τ : ℍ) him_y0).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      hC₁.le)
    have hmul := mul_le_mul_of_nonneg_left him_smul (by positivity : 0 ≤ Real.pi / 8)
    have hy0_eq : y₀ / w.im = (Real.pi / 8) * (1 / ((γ 1 0 : ℝ) ^ 2 * (K ^ 2 + 1) * w.im)) := by
      dsimp [y₀]; field_simp [hc_real, hw_pos.ne']
    have him_eq : (γ • τ : ℍ).im = ((γ • τ : ℍ) : ℂ).im := rfl
    rw [neg_div, hy0_eq]; nlinarith [Real.pi_pos]
  exact (hnorm_θw ▸ mul_le_mul hden_rpow hθ_smul_le (norm_nonneg _) (by positivity)).trans_eq
    (by dsimp [C]; ring)

/-- Exponential cusp decay bound in an angular approach sector $\{w : | \mathrm{re}\, w - x_0| \le
K\, \mathrm{im}\, w,\, 0 < \mathrm{im}\, w \le \delta\}$ at a cusp $x_0 = -d/c$ for
$\gamma \in \Gamma_\theta$ with $c \neq 0$. -/
theorem thetaShadowPsi_cusp_approach_bound {γ : SL(2, ℤ)} (hγ : γ ∈ ModularGroup.GammaTheta)
    (hc : γ 1 0 ≠ 0) {K : ℝ} (hK : 0 < K) :
    ∃ C > 0, ∃ c₀ > 0, ∃ δ > 0, ∀ w : ℂ, 0 < w.im → w.im ≤ δ →
      |w.re - (-(γ 1 1 : ℝ) / (γ 1 0 : ℝ))| ≤ K * w.im →
      ‖thetaShadowPsi w‖ ≤ C * w.im ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / w.im) := by
  obtain ⟨C, hC, c₀, hc₀, hbd⟩ := thetaShadowPsi_cusp_bound_aux hγ hc K
  exact ⟨C, hC, c₀, hc₀, min 1 K, lt_min one_pos hK,
    fun w hw_pos hw_le hcone ↦ hbd w hw_pos (hw_le.trans (min_le_left 1 K)) hcone⟩

/-- Exponential vertical cusp decay bound along the ray $x_0 + i t$, $t \in (0, 1)$,
at a cusp $x_0 = -d/c$ for $\gamma \in \Gamma_\theta$ with $c \neq 0$. -/
theorem thetaShadowPsi_cusp_vertical_bound {γ : SL(2, ℤ)} (hγ : γ ∈ ModularGroup.GammaTheta)
    (hc : γ 1 0 ≠ 0) :
    ∃ C > 0, ∃ c₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ‖thetaShadowPsi (((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * t ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / t) := by
  obtain ⟨C, hC, c₀, hc₀, hbd⟩ := thetaShadowPsi_cusp_bound_aux hγ hc 0
  refine ⟨C, hC, c₀, hc₀, fun t ht ↦ ?_⟩
  let w : ℂ := (((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  have hre : w.re = -(γ 1 1 : ℝ) / (γ 1 0 : ℝ) := by simp [w]
  have him : w.im = t := by simp [w]
  simpa [w, him] using hbd w (him ▸ ht.1) (him ▸ ht.2.le) (by simp [hre])

/-! ### 4. Non-modularity counterexample for $T \in \Gamma_1(16)$ -/

/-- The translation matrix $T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ belongs to
$\Gamma_1(16)$. -/
theorem modular_T_mem_gamma1_sixteen : ModularGroup.T ∈ CongruenceSubgroup.Gamma1 16 := by
  rw [CongruenceSubgroup.Gamma1_mem]; simp [ModularGroup.T]

/-- The shadow $\Theta_\psi$ does not satisfy $\Theta_\psi(\tau + 1) = c\, \Theta_\psi(\tau)$
for any constant $c \in \mathbb{C}$, showing that $T \in \Gamma_1(16)$ is not a symmetry of
$\Theta_\psi$. -/
theorem not_exists_const_mul_thetaShadowPsi_add_one :
    ¬ ∃ c : ℂ, ∀ τ : ℍ, thetaShadowPsi ((τ : ℂ) + 1) = c * thetaShadowPsi τ := by
  rintro ⟨c, hc⟩; let ω : ℂ := Complex.exp (Real.pi * Complex.I / 8)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp [ω]; rw [show (Real.pi : ℂ) * Complex.I / 8 = ((Real.pi / 8 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hω2 : ω ^ 2 = Complex.exp (Real.pi * Complex.I / 4) := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hω9 : Complex.exp (9 * Real.pi * Complex.I / 8) = -ω := by
    rw [show 9 * (Real.pi : ℂ) * Complex.I / 8 = (Real.pi * Complex.I) + (Real.pi * Complex.I / 8)
      by ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  let τ₁ : ℍ := ⟨Complex.I, by simp⟩; let τ₂ : ℍ := ⟨Complex.I + 1, by simp⟩
  have hI2 : thetaShadowPsi (Complex.I + 2) = c ^ 2 * thetaShadowPsi Complex.I := by
    have h1 := hc τ₁; have h2 := hc τ₂
    change thetaShadowPsi (Complex.I + 1) = c * thetaShadowPsi Complex.I at h1
    change thetaShadowPsi (Complex.I + 1 + 1) = c * thetaShadowPsi (Complex.I + 1) at h2
    rw [show Complex.I + 2 = Complex.I + 1 + 1 by ring, h2, h1]; ring
  have hcsq : c ^ 2 = ω ^ 2 := by
    have hadd2 := thetaShadowPsi_add_two Complex.I; rw [hI2, ← hω2] at hadd2
    exact mul_right_cancel₀ thetaShadowPsi_I_ne_zero hadd2
  obtain ⟨R₀, hR₀_bd, hR₀_eq⟩ := thetaShadowPsi_at_add_I_decomp 0
  obtain ⟨R₁, hR₁_bd, hR₁_eq⟩ := thetaShadowPsi_at_add_I_decomp 1
  simp only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, zero_add]
    at hR₀_eq
  simp only [Complex.ofReal_one, mul_one, hω9] at hR₁_eq
  have h1I : thetaShadowPsi (1 + Complex.I) = c * thetaShadowPsi Complex.I := by
    simpa [τ₁, add_comm] using hc τ₁
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcsq with rfl | rfl
  · have hdiff : 12 * ω * ((Real.exp (-9 * Real.pi / 8) : ℝ) : ℂ) = R₁ - ω * R₀ := by
      rw [hR₁_eq, hR₀_eq] at h1I; linear_combination -h1I
    have hnorm : 12 * Real.exp (-9 * Real.pi / 8) = ‖R₁ - ω * R₀‖ := by
      have h := congrArg norm hdiff; rw [norm_mul, norm_mul, Complex.norm_ofNat, hω_norm, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h; exact h
    have hle : 12 * Real.exp (-9 * Real.pi / 8) ≤ 40 * Real.exp (-25 * Real.pi / 8) :=
      (hnorm ▸ norm_sub_le R₁ (ω * R₀)).trans (by rw [norm_mul, hω_norm, one_mul]; linarith)
    have hinv : (Real.exp 3)⁻¹ < 1 / 4 := by
      simpa [one_div] using inv_strictAnti₀ (by norm_num) exp_three_gt_four
    have hpi2 := Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three] : -2 * Real.pi < -6)
    have h6 : Real.exp (-6) = (Real.exp 3)⁻¹ ^ 2 := by
      rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; norm_num
    have hsq := pow_lt_pow_left₀ hinv (inv_nonneg.mpr (Real.exp_pos _).le) (by norm_num : 2 ≠ 0)
    have h2pi : 40 * Real.exp (-2 * Real.pi) < 12 := by linarith
    have hlt : 40 * Real.exp (-25 * Real.pi / 8) < 12 * Real.exp (-9 * Real.pi / 8) := by
      rw [show -25 * Real.pi / 8 = -2 * Real.pi + (-9 * Real.pi / 8) by ring, Real.exp_add]
      nlinarith [Real.exp_pos (-9 * Real.pi / 8)]
    linarith
  · have hsum : 4 * ω * ((Real.exp (-Real.pi / 8) : ℝ) : ℂ) = -(R₁ + ω * R₀) := by
      rw [hR₁_eq, hR₀_eq] at h1I; linear_combination h1I
    have hnorm : 4 * Real.exp (-Real.pi / 8) = ‖R₁ + ω * R₀‖ := by
      have h := congrArg norm hsum; rw [norm_mul, norm_mul, Complex.norm_ofNat, hω_norm, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_neg] at h; exact h
    have hle : 4 * Real.exp (-Real.pi / 8) ≤ 40 * Real.exp (-25 * Real.pi / 8) :=
      (hnorm ▸ norm_add_le R₁ (ω * R₀)).trans (by rw [norm_mul, hω_norm, one_mul]; linarith)
    linarith [twenty_exp_twentyfive_lt_two_exp_one]

end Papers.arxiv_2606_11011
