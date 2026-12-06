module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2606_11011.QuantumThetaShadow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Rational Radial Limits and Eichler Integrals of $\Theta_\psi$

This module formalizes the rational radial limits of the partial theta series $\vartheta_\psi(z)$
and its dilated counterpart $\Theta(\tau) = \vartheta_\psi(2\tau)$, the vertical Eichler ray
integral, the lower-half-plane non-holomorphic Eichler integral of the unary weight-$3/2$ shadow
$\Theta_\psi$, the obstruction cocycles $r_{\gamma,\psi}$ and $R_{\delta,\psi}$, and the exact
weight-$1/2$ modular transformation law of the Eichler integral on the lower half-plane
$\mathbb{H}^-$ under $\Gamma_\theta$.

## Main declarations

- `Papers.«arxiv-2606.11011».thetaUpper`, `Papers.«arxiv-2606.11011».varthetaPsiRat`,
  `Papers.«arxiv-2606.11011».thetaRat`:
  the dilated upper-half-plane series $\Theta(\tau) = \vartheta_\psi(2\tau)$ and exact finite-sum
  radial values of $\vartheta_\psi$ and $\Theta$ on $\mathbb{Q}$.
- `Papers.«arxiv-2606.11011».exists_abel_bound_varthetaPsiRat`,
  `Papers.«arxiv-2606.11011».tendsto_varthetaPsi_rat`,
  `Papers.«arxiv-2606.11011».tendsto_theta_rat`:
  Abel summation error bound at rational cusps and vertical radial convergence
  $\vartheta_\psi(\alpha + it) \to \vartheta_\psi(\alpha)$ and
  $\Theta(\alpha + it) \to \Theta(\alpha)$ as $t \to 0^+$ for all $\alpha \in \mathbb{Q}$.
- `Papers.«arxiv-2606.11011».eichlerRayIntegral`,
  `Papers.«arxiv-2606.11011».eichlerLower`,
  `Papers.«arxiv-2606.11011».widehatThetaPsi`,
  `Papers.«arxiv-2606.11011».rGammaPsi`,
  `Papers.«arxiv-2606.11011».RDeltaPsi`:
  the vertical Eichler ray integral, lower-half-plane Eichler integral, non-holomorphic Eichler
  integral $\widehat{\Theta}_\psi$, and obstruction cocycles $r_{\gamma,\psi}$ and
  $R_{\delta,\psi}$.
- `Papers.«arxiv-2606.11011».eichlerLower_sub_slash_eq_rGammaPsi`:
  exact weight-$1/2$ transformation law of the Eichler integral on $\mathbb{H}^-$ under
  $\Gamma_\theta$.

## Source correspondence

Corresponds to Section 6 (lines 1016--1090) of `ABDGL_joint_final.tex`:
- Partial theta radial values and $\Theta(\tau) = \vartheta_\psi(2\tau)$ (lines 1016--1029):
  `Papers.«arxiv-2606.11011».thetaUpper`, `Papers.«arxiv-2606.11011».varthetaPsiRat`,
  `Papers.«arxiv-2606.11011».thetaRat`, `Papers.«arxiv-2606.11011».tendsto_varthetaPsi_rat`,
  `Papers.«arxiv-2606.11011».tendsto_theta_rat`.
- Non-holomorphic Eichler integral $\widehat{\Theta}_\psi$ and obstruction cocycles
  $r_{\gamma,\psi}$ and $R_{\delta,\psi}$ (Eq. (6.5), lines 1051--1089):
  `Papers.«arxiv-2606.11011».eichlerRayIntegral`, `Papers.«arxiv-2606.11011».eichlerLower`,
  `Papers.«arxiv-2606.11011».widehatThetaPsi`, `Papers.«arxiv-2606.11011».rGammaPsi`,
  `Papers.«arxiv-2606.11011».RDeltaPsi`,
  `Papers.«arxiv-2606.11011».eichlerLower_sub_slash_eq_rGammaPsi`.

## Formalization notes

In `arXiv:2606.11011`, Eq. (6.3) defines $\Theta_\psi$ as the bilateral sum over
$r \in \mathbb{Z}$, which equals twice the unilateral sum over $r \ge 1$. Accordingly, the Eichler
integrals `eichlerRayIntegral`, `widehatThetaPsi`, `rGammaPsi`, and `RDeltaPsi` use the adjusted
prefactor $(32i)^{-1/2} = (2\sqrt{8i})^{-1}$; the factor-$2$ discrepancy with $(8i)^{-1/2}$ is
proved in `Papers.«arxiv-2606.11011».QuantumModularity`.
-/

public section

open Complex Filter Matrix Matrix.SpecialLinearGroup MeasureTheory Real Set Topology UpperHalfPlane
open scoped MatrixGroups ModularGroup Real

namespace Papers.arxiv_2606_11011

/-! ### 1. Rational radial values and Abel summation radial limits -/

/-- The dilated partial theta series $\Theta(\tau) = \vartheta_\psi(2\tau)$ on $\mathbb{C}$. -/
@[nolint defsWithUnderscore]
noncomputable def thetaUpper (τ : ℂ) : ℂ := varthetaPsi (2 * τ)

/-- Definitional equation for `thetaUpper`. -/
lemma thetaUpper_def (τ : ℂ) : thetaUpper τ = varthetaPsi (2 * τ) := by rfl

/-- Series expansion $\Theta(\tau) = \sum_{r \ge 0} \psi(r) e^{2\pi i \tau r^2 / 8}$. -/
theorem thetaUpper_eq_tsum (τ : ℂ) : thetaUpper τ =
    ∑' r : ℕ, (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * τ * (r : ℂ) ^ 2 / 8) := by
  rw [thetaUpper_def, varthetaPsi_def]; exact tsum_congr fun r ↦ by congr 2; ring

/-- Exact radial limit value of $\vartheta_\psi$ at a rational point $\alpha \in \mathbb{Q}$,
given by the finite period sum over $1 \le r \le 16\,\mathrm{den}(\alpha)$. -/
@[nolint defsWithUnderscore]
noncomputable def varthetaPsiRat (α : ℚ) : ℂ :=
  -(∑ r ∈ Finset.Icc 1 (16 * α.den), (psi r : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) *
    ((r : ℂ) / ((16 * α.den : ℕ) : ℂ) - 1 / 2))

/-- Definitional equation for `varthetaPsiRat`. -/
lemma varthetaPsiRat_def (α : ℚ) : varthetaPsiRat α =
    -(∑ r ∈ Finset.Icc 1 (16 * α.den), (psi r : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) *
      ((r : ℂ) / ((16 * α.den : ℕ) : ℂ) - 1 / 2)) := by rfl

/-- Exact radial limit value $\Theta(\alpha) = \vartheta_\psi(2\alpha)$ at
$\alpha \in \mathbb{Q}$. -/
@[nolint defsWithUnderscore]
noncomputable def thetaRat (α : ℚ) : ℂ := varthetaPsiRat (2 * α)

/-- Definitional equation for `thetaRat`. -/
lemma thetaRat_def (α : ℚ) : thetaRat α = varthetaPsiRat (2 * α) := by rfl

@[simp] lemma varthetaPsiRat_zero : varthetaPsiRat 0 = 1 := by
  rw [varthetaPsiRat_def, show (0 : ℚ).den = 1 from rfl, show 16 * 1 = 16 from rfl,
    show Finset.Icc 1 16 = (Finset.range 17).erase 0 by ext x; simp [Nat.lt_succ_iff]; omega]
  simp only [Rat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one,
    Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by norm_num : 0 < 17)),
    Finset.sum_range_succ, Finset.sum_range_zero, psi_def]
  norm_num

@[simp] lemma thetaRat_zero : thetaRat 0 = 1 := by simp [thetaRat_def]

private noncomputable def psiOsc (α : ℚ) (r : ℤ) : ℂ :=
  (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16)

private lemma psiOsc_zero (α : ℚ) : psiOsc α 0 = 0 := by simp [psiOsc]
private lemma psiOsc_neg (α : ℚ) (r : ℤ) : psiOsc α (-r) = -psiOsc α r := by simp [psiOsc]

private lemma psiOsc_periodic (α : ℚ) (r : ℤ) :
    psiOsc α (r + (16 * α.den : ℕ)) = psiOsc α r := by
  have hpsi : psi (r + (16 * α.den : ℕ)) = psi r := by
    rw [← psi_emod, show (r + ((16 * α.den : ℕ) : ℤ)) % 8 = r % 8 by
      rw [Nat.cast_mul, Nat.cast_ofNat,
        show (16 : ℤ) * (α.den : ℤ) = 8 * (2 * (α.den : ℤ)) by ring,
        Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod], psi_emod]
  unfold psiOsc; rw [hpsi]; congr 1
  have hden0 : (α.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr α.pos.ne'
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) *
        ((r + (16 * α.den : ℕ) : ℤ) : ℂ) ^ 2 / 16 =
      2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16 +
        ((α.num * (2 * r + 16 * (α.den : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [Rat.cast_def]; push_cast; field_simp [hden0]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sum_Icc_psiOsc_eq_zero (α : ℚ) :
    ∑ r ∈ Finset.Icc 1 (16 * α.den), psiOsc α r = 0 := by
  set P : ℕ := 16 * α.den
  have hP : 1 ≤ P := by have := α.pos; dsimp [P]; omega
  have hP0 : psiOsc α P = 0 := by simpa [P] using (psiOsc_periodic α 0).trans (psiOsc_zero α)
  rw [show Finset.Icc 1 P = insert P (Finset.Icc 1 (P - 1)) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp; omega), hP0, zero_add]
  set S : ℂ := ∑ r ∈ Finset.Icc 1 (P - 1), psiOsc α r
  have hrefl : S = -S := by
    dsimp [S]; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun r _ ↦ P - r) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
      (fun b hb ↦ ⟨P - b, by simp only [Finset.mem_Icc] at hb ⊢; omega,
        by simp only [Finset.mem_Icc] at hb; omega⟩) (fun r hr ↦ ?_)
    · simp only [Finset.mem_Icc] at hr ⊢; omega
    · simp only [Finset.mem_Icc] at hr₁ hr₂; omega
    · simp only [Finset.mem_Icc] at hr
      rw [show ((P - r : ℕ) : ℤ) = -(r : ℤ) + (P : ℤ) by omega, psiOsc_periodic, psiOsc_neg,
        neg_neg]
  linear_combination hrefl / 2

private lemma varthetaPsiRat_eq_mean_partialSum (α : ℚ) :
    let P : ℕ := 16 * α.den
    varthetaPsiRat α =
      (1 / (P : ℂ)) * ∑ n ∈ Finset.Icc 1 P, ∑ k ∈ Finset.Icc 1 n, psiOsc α k := by
  intro P
  have hP_pos : 0 < P := by have := α.pos; dsimp [P]; omega
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
  have hswap : (∑ n ∈ Finset.Icc 1 P, ∑ k ∈ Finset.Icc 1 n, psiOsc α k) =
      ∑ k ∈ Finset.Icc 1 P, ((P + 1 - k : ℕ) : ℂ) * psiOsc α k := by
    trans ∑ n ∈ Finset.Icc 1 P, ∑ k ∈ Finset.Icc 1 P, if k ≤ n then psiOsc α k else 0
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [Finset.mem_Icc] at hn; rw [← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk; rw [← Finset.sum_filter,
        show (Finset.Icc 1 P).filter (fun n ↦ k ≤ n) = Finset.Icc k P by
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
        Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum, varthetaPsiRat_def]
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 P) :
      (1 / (P : ℂ)) * (((P + 1 - k : ℕ) : ℂ) * psiOsc α k) =
        (1 / 2 + 1 / (P : ℂ)) * psiOsc α k - psiOsc α k * ((k : ℂ) / (P : ℂ) - 1 / 2) := by
    simp only [Finset.mem_Icc] at hk
    rw [show ((P + 1 - k : ℕ) : ℂ) = (P : ℂ) + 1 - (k : ℂ) by
      exact_mod_cast Nat.cast_sub (by omega : k ≤ P + 1)]; field_simp [hP0]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    show P = 16 * α.den from rfl, sum_Icc_psiOsc_eq_zero α, mul_zero, zero_sub]; rfl

private lemma norm_periodic_le {s : ℕ → ℂ} {P : ℕ} (hP : 0 < P) (hper : ∀ n, s (n + P) = s n)
    (n : ℕ) : ‖s n‖ ≤ ∑ r ∈ Finset.range P, ‖s r‖ := by
  have hmul : ∀ q r : ℕ, s (r + P * q) = s r := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => intro r; rw [Nat.mul_succ, ← add_assoc, hper, ih]
  rw [show s n = s (n % P) by conv_lhs => rw [← Nat.mod_add_div n P]; exact hmul _ _]
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.mod_lt n hP))

private lemma partialSum_periodic {a : ℕ → ℂ} {P : ℕ} (ha_per : ∀ n, a (n + P) = a n)
    (ha_sum : ∑ k ∈ Finset.Icc 1 P, a k = 0) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 (n + P), a j) = ∑ j ∈ Finset.Icc 1 n, a j := by
  have hsucc (m : ℕ) : (∑ j ∈ Finset.Icc 1 (m + 1), a j) =
      (∑ j ∈ Finset.Icc 1 m, a j) + a (m + 1) := by
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), add_comm]
  induction n with
  | zero => simpa using ha_sum
  | succ n ih =>
    rw [Nat.succ_add, hsucc (n + P), ih, show n + P + 1 = (n + 1) + P by omega, ha_per (n + 1),
      ← hsucc n]

private lemma tsum_abel_of_periodic {a : ℕ → ℂ} {P : ℕ} (hP : 0 < P) (ha_per : ∀ n, a (n + P) = a n)
    (ha_sum : ∑ k ∈ Finset.Icc 1 P, a k = 0) {d : ℕ → ℝ}
    (hd0 : Tendsto d atTop (nhds 0)) (hd_diff : Summable (fun k : ℕ ↦ |d k - d (k + 1)|))
    (had_sum : Summable (fun k : ℕ ↦ a (k + 1) * (d k : ℂ))) :
    ∑' k : ℕ, a (k + 1) * (d k : ℂ) =
      ∑' k : ℕ, (∑ j ∈ Finset.Icc 1 (k + 1), a j) * ((d k - d (k + 1) : ℝ) : ℂ) := by
  let A : ℕ → ℂ := fun n ↦ ∑ j ∈ Finset.Icc 1 n, a j
  have hA0 : A 0 = 0 := by simp [A]
  have hA_succ (k : ℕ) : A (k + 1) - A k = a (k + 1) := by
    dsimp [A]; rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]; ring
  have hA_per : ∀ n, A (n + P) = A n := partialSum_periodic ha_per ha_sum
  let B : ℝ := ∑ r ∈ Finset.range P, ‖A r‖
  have habel (N : ℕ) : ∑ k ∈ Finset.range N, (A (k + 1) - A k) * (d k : ℂ) =
      A N * (d N : ℂ) + ∑ k ∈ Finset.range N, A (k + 1) * ((d k - d (k + 1) : ℝ) : ℂ) := by
    induction N with
    | zero => simp [hA0]
    | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; push_cast; ring
  have hAd0 : Tendsto (fun N : ℕ ↦ A N * (d N : ℂ)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by simpa using hd0.abs.const_mul B)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_periodic_le hP hA_per N) (abs_nonneg _)
  have hrhs_sum : Summable (fun k : ℕ ↦ A (k + 1) * ((d k - d (k + 1) : ℝ) : ℂ)) :=
    (hd_diff.mul_left B).of_norm_bounded fun k ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (norm_periodic_le hP hA_per (k + 1)) (abs_nonneg _)
  have hlhs_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (A (k + 1) - A k) * (d k : ℂ))
      atTop (nhds (∑' k : ℕ, a (k + 1) * (d k : ℂ))) := by
    simp_rw [hA_succ]; exact had_sum.hasSum.tendsto_sum_nat
  simp_rw [habel] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim
    (by simpa [zero_add] using hAd0.add hrhs_sum.hasSum.tendsto_sum_nat)

private lemma sum_range_sub_tele (d : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (d k - d (k + 1)) = d 0 - d N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

private lemma norm_tsum_periodic_sub_mean_le {g : ℕ → ℂ} {P : ℕ} (hP : 0 < P) (hg0 : g 0 = 0)
    (hg_per : ∀ n, g (n + P) = g n) (hg_sum : ∑ k ∈ Finset.Icc 1 P, g k = 0) :
    let G : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, g k
    let M : ℂ := (1 / (P : ℂ)) * ∑ n ∈ Finset.Icc 1 P, G n
    ∃ B ≥ 0, ∀ f : ℕ → ℝ, Summable (fun r : ℕ ↦ g r * (f r : ℂ)) → Tendsto f atTop (nhds 0) →
      Summable (fun k : ℕ ↦ |f (k + 1) - f (k + 2)|) →
      Summable (fun k : ℕ ↦ |f (k + 1) - 2 * f (k + 2) + f (k + 3)|) →
      ‖(∑' r : ℕ, g r * (f r : ℂ)) - M‖ ≤
        ‖M‖ * |f 1 - 1| + B * ∑' k : ℕ, |f (k + 1) - 2 * f (k + 2) + f (k + 3)| := by
  intro G M
  have hG_per : ∀ n, G (n + P) = G n := partialSum_periodic hg_per hg_sum
  let H : ℕ → ℂ := fun n ↦ G n - M
  have hH_per : ∀ n, H (n + P) = H n := fun n ↦ by dsimp [H]; rw [hG_per]
  have hH_sum : ∑ n ∈ Finset.Icc 1 P, H n = 0 := by
    have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    dsimp [H, M]; rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show P + 1 - 1 = P by omega, nsmul_eq_mul]; field_simp [hP0]; ring
  let H₂ : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, H k
  have hH₂_per : ∀ n, H₂ (n + P) = H₂ n := partialSum_periodic hH_per hH_sum
  let B : ℝ := ∑ r ∈ Finset.range P, ‖H₂ r‖
  refine ⟨B, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun f hgf hf0 hdf1 hdf2 ↦ ?_⟩
  have hshift : (∑' r : ℕ, g r * (f r : ℂ)) = ∑' k : ℕ, g (k + 1) * (f (k + 1) : ℂ) := by
    rw [((hasSum_nat_add_iff' 1).mpr hgf.hasSum).tsum_eq, Finset.sum_range_one]; simp [hg0]
  have hf1_0 : Tendsto (fun k : ℕ ↦ f (k + 1)) atTop (nhds 0) :=
    hf0.comp (tendsto_add_atTop_nat 1)
  have habel1 := tsum_abel_of_periodic hP hg_per hg_sum hf1_0 hdf1
    ((hasSum_nat_add_iff' 1).mpr hgf.hasSum).summable
  let d : ℕ → ℝ := fun k ↦ f (k + 1) - f (k + 2)
  have hd_real_sum : Summable d := hdf1.of_abs
  have hGd_sum : Summable (fun k : ℕ ↦ G (k + 1) * (d k : ℂ)) :=
    (hdf1.mul_left (∑ r ∈ Finset.range P, ‖G r‖)).of_norm_bounded fun k ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (norm_periodic_le hP hG_per (k + 1)) (abs_nonneg _)
  have hMd_sum : Summable (fun k : ℕ ↦ M * (d k : ℂ)) :=
    (Complex.summable_ofReal.mpr hd_real_sum).mul_left M
  have hHd_sum : Summable (fun k : ℕ ↦ H (k + 1) * (d k : ℂ)) := by
    simpa [H, sub_mul] using hGd_sum.sub hMd_sum
  have hd_tsum : ∑' k : ℕ, d k = f 1 := tendsto_nhds_unique hd_real_sum.hasSum.tendsto_sum_nat <| by
    simp_rw [d, sum_range_sub_tele (fun k ↦ f (k + 1))]; simpa using tendsto_const_nhds.sub hf1_0
  have hsplit_MH : (∑' k : ℕ, G (k + 1) * (d k : ℂ)) =
      M * (f 1 : ℂ) + ∑' k : ℕ, H (k + 1) * (d k : ℂ) := by
    simp_rw [show ∀ k, G (k + 1) * (d k : ℂ) = M * (d k : ℂ) + H (k + 1) * (d k : ℂ) from
      fun k ↦ by dsimp [H]; ring]
    rw [hMd_sum.tsum_add hHd_sum, tsum_mul_left, ← Complex.ofReal_tsum, hd_tsum]
  have hd0 : Tendsto d atTop (nhds 0) := by
    simpa using hf1_0.sub (hf0.comp (tendsto_add_atTop_nat 2))
  have hd_diff_eq : ∀ k, d k - d (k + 1) = f (k + 1) - 2 * f (k + 2) + f (k + 3) := fun k ↦ by
    dsimp [d]; ring
  have habel2 := tsum_abel_of_periodic hP hH_per hH_sum hd0 (by simpa [hd_diff_eq] using hdf2)
    hHd_sum
  have hH₂_bd : ∀ k, ‖H₂ (k + 1) * ((d k - d (k + 1) : ℝ) : ℂ)‖ ≤
      B * |f (k + 1) - 2 * f (k + 2) + f (k + 3)| := fun k ↦ by
    rw [hd_diff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_periodic_le hP hH₂_per (k + 1)) (abs_nonneg _)
  have hH₂_sum : Summable (fun k : ℕ ↦ ‖H₂ (k + 1) * ((d k - d (k + 1) : ℝ) : ℂ)‖) :=
    (hdf2.mul_left B).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hH₂_bd
  have htail_norm : ‖∑' k : ℕ, H (k + 1) * (d k : ℂ)‖ ≤
      B * ∑' k : ℕ, |f (k + 1) - 2 * f (k + 2) + f (k + 3)| := by
    rw [habel2]; exact (norm_tsum_le_tsum_norm hH₂_sum).trans
      ((hH₂_sum.tsum_mono (hdf2.mul_left B) hH₂_bd).trans_eq tsum_mul_left)
  rw [hshift, habel1, show (∑' k : ℕ, G (k + 1) * ((f (k + 1) - f (k + 2) : ℝ) : ℂ)) =
    ∑' k : ℕ, G (k + 1) * (d k : ℂ) from rfl, hsplit_MH,
    show M * (f 1 : ℂ) + (∑' k : ℕ, H (k + 1) * (d k : ℂ)) - M =
      M * ((f 1 - 1 : ℝ) : ℂ) + ∑' k : ℕ, H (k + 1) * (d k : ℂ) by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; linarith

/-- Uniform Abel summation bound for damped rational partial theta series at
$\alpha \in \mathbb{Q}$. For any damping sequence $f : \mathbb{N} \to \mathbb{R}$ decaying to $0$
with summable first and second differences, the error between
$\sum_{r \ge 0} \psi(r) e^{2\pi i \alpha r^2 / 16} f(r)$ and $\vartheta_\psi(\alpha)$ is
controlled by $|f(1) - 1|$ and the total variation of the first differences of $f$. -/
theorem exists_abel_bound_varthetaPsiRat (α : ℚ) :
    ∃ B ≥ 0, ∀ f : ℕ → ℝ,
      Summable (fun r : ℕ ↦ (psi r : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) * (f r : ℂ)) →
      Tendsto f atTop (nhds 0) →
      Summable (fun k : ℕ ↦ |f (k + 1) - f (k + 2)|) →
      Summable (fun k : ℕ ↦ |f (k + 1) - 2 * f (k + 2) + f (k + 3)|) →
      ‖(∑' r : ℕ, (psi r : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) * (f r : ℂ)) -
          varthetaPsiRat α‖ ≤
        ‖varthetaPsiRat α‖ * |f 1 - 1| +
          B * ∑' k : ℕ, |f (k + 1) - 2 * f (k + 2) + f (k + 3)| := by
  let P : ℕ := 16 * α.den
  have hP : 0 < P := by have := α.pos; dsimp [P]; omega
  let g : ℕ → ℂ := fun r ↦ psiOsc α r
  obtain ⟨B, hB_nonneg, hB_bound⟩ := norm_tsum_periodic_sub_mean_le hP (psiOsc_zero α)
    (fun n ↦ by dsimp [g, P]; simpa [Nat.cast_add] using psiOsc_periodic α n)
    (sum_Icc_psiOsc_eq_zero α)
  have hmean : (1 / (P : ℂ)) * (∑ n ∈ Finset.Icc 1 P, ∑ k ∈ Finset.Icc 1 n, g k) =
      varthetaPsiRat α := (varthetaPsiRat_eq_mean_partialSum α).symm
  refine ⟨B, hB_nonneg, fun f hgf hf0 hdf1 hdf2 ↦ ?_⟩
  have hgf' : Summable (fun r : ℕ ↦ g r * (f r : ℂ)) := hgf.congr fun r ↦ by
    dsimp [g, psiOsc]; simp
  have hbd := hB_bound f hgf' hf0 hdf1 hdf2
  rw [hmean] at hbd
  simpa [g, psiOsc] using hbd

private lemma two_mul_self_mul_exp_neg_sq_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    2 * a * x * Real.exp (-a * x ^ 2) ≤ Real.sqrt (2 * a) := by
  rw [show -a * x ^ 2 = -(a * x ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  have h1 : 1 + a * x ^ 2 ≤ Real.exp (a * x ^ 2) := by linarith [Real.add_one_le_exp (a * x ^ 2)]
  have h2a : Real.sqrt (2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have h2 : 2 * a * x ≤ Real.sqrt (2 * a) * (1 + a * x ^ 2) := by
    have hsq : 0 ≤ (Real.sqrt (2 * a) * x - 1) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt (2 * a) * x - 1) ^ 2 = 2 * a * x ^ 2 - 2 * Real.sqrt (2 * a) * x + 1 :=
      by calc (Real.sqrt (2 * a) * x - 1) ^ 2
          = Real.sqrt (2 * a) ^ 2 * x ^ 2 - 2 * Real.sqrt (2 * a) * x + 1 := by ring
        _ = _ := by rw [h2a]
    nlinarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * a)]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))

private lemma unimodal_variation_bound {u : ℕ → ℝ} {x₀ : ℝ} {ξ : ℕ → ℝ} {M : ℝ}
    (hξ_mono : ∀ k, ξ k ≤ ξ (k + 1)) (hu_nonneg : ∀ k, 0 ≤ u k) (hu_le : ∀ k, u k ≤ M)
    (hu_inc : ∀ k, ξ (k + 1) ≤ x₀ → u k ≤ u (k + 1))
    (hu_dec : ∀ k, x₀ ≤ ξ k → u (k + 1) ≤ u k) (N : ℕ) :
    ∑ k ∈ Finset.range N, |u k - u (k + 1)| ≤ 3 * M := by
  have hstep (n : ℕ) (hn : ∀ k < n, ξ (k + 1) ≤ x₀) :
      ∑ k ∈ Finset.range n, |u k - u (k + 1)| ≤ M := by
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu_inc k (hn k (Finset.mem_range.mp hk))))]]
    have htele := sum_range_sub_tele (fun k ↦ -u k) n
    simp only [neg_sub_neg] at htele; rw [htele]; linarith [hu_le n, hu_nonneg 0]
  by_cases hall : ∀ k < N, ξ (k + 1) ≤ x₀
  · linarith [hstep N hall, hu_nonneg 0, hu_le 0]
  · push Not at hall
    let k₀ := Nat.find hall
    have hk₀_spec : k₀ < N ∧ x₀ < ξ (k₀ + 1) := Nat.find_spec hall
    have hk₀_min : ∀ k < k₀, ξ (k + 1) ≤ x₀ := fun k hk ↦ by
      have hnot := Nat.find_min hall hk; push Not at hnot; exact hnot (lt_trans hk hk₀_spec.1)
    have hmono_le : ∀ i j : ℕ, i ≤ j → ξ i ≤ ξ j := fun i j hij ↦ by
      induction hij with | refl => exact le_rfl | step _ ih => exact ih.trans (hξ_mono _)
    rw [show Finset.range N = Finset.range (k₀ + 1) ∪ Finset.Ico (k₀ + 1) N by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.sum_union (by rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega),
      Finset.sum_range_succ]
    have hhead := hstep k₀ hk₀_min
    have hmid : |u k₀ - u (k₀ + 1)| ≤ M := abs_le.mpr
      ⟨by linarith [hu_nonneg k₀, hu_le (k₀ + 1)], by linarith [hu_le k₀, hu_nonneg (k₀ + 1)]⟩
    have htail : ∑ k ∈ Finset.Ico (k₀ + 1) N, |u k - u (k + 1)| ≤ M := by
      rw [Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (sub_nonneg.mpr
        (hu_dec k (hk₀_spec.2.le.trans (hmono_le _ _ (Finset.mem_Ico.mp hk).1))))]
      have htele_Ico : ∀ m : ℕ, k₀ + 1 ≤ m →
          ∑ k ∈ Finset.Ico (k₀ + 1) m, (u k - u (k + 1)) = u (k₀ + 1) - u m := by
        intro m hm; induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
      rw [htele_Ico N hk₀_spec.1]; linarith [hu_le (k₀ + 1), hu_nonneg N]
    linarith

private lemma gaussian_second_diff_bound {a : ℝ} (ha : 0 < a) :
    let f : ℕ → ℝ := fun r ↦ Real.exp (-a * (r : ℝ) ^ 2)
    Summable (fun k : ℕ ↦ |f (k + 1) - f (k + 2)|) ∧
    Summable (fun k : ℕ ↦ |f (k + 1) - 2 * f (k + 2) + f (k + 3)|) ∧
    ∑' k : ℕ, |f (k + 1) - 2 * f (k + 2) + f (k + 3)| ≤ 3 * Real.sqrt (2 * a) := by
  intro f
  have hf_dec (k : ℕ) : f (k + 2) ≤ f (k + 1) := Real.exp_le_exp.mpr <| by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (k + 1))
      (by exact_mod_cast Nat.le_succ (k + 1) : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ)) 2
    nlinarith
  have hdf1_sum : Summable (fun k : ℕ ↦ |f (k + 1) - f (k + 2)|) :=
    summable_of_sum_range_le (c := f 1) (fun _ ↦ abs_nonneg _) fun N ↦ by
      rw [Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (sub_nonneg.mpr (hf_dec k)),
        sum_range_sub_tele (fun k ↦ f (k + 1)) N]
      linarith [Real.exp_pos (-a * ((N + 1 : ℕ) : ℝ) ^ 2)]
  let h : ℝ → ℝ := fun x ↦ Real.exp (-a * x ^ 2)
  have hh_deriv (x : ℝ) : HasDerivAt h (-2 * a * x * Real.exp (-a * x ^ 2)) x := by
    convert ((hasDerivAt_pow 2 x).const_mul (-a)).exp using 1; ring
  have hξ_ex (k : ℕ) : ∃ c ∈ Ioo ((k : ℝ) + 1) ((k : ℝ) + 2),
      f (k + 2) - f (k + 1) = -2 * a * c * Real.exp (-a * c ^ 2) := by
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope h
      (fun x ↦ -2 * a * x * Real.exp (-a * x ^ 2)) (by linarith : (k : ℝ) + 1 < (k : ℝ) + 2)
      (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hh_deriv x)
    refine ⟨c, hc_mem, ?_⟩
    have h1 : h ((k : ℝ) + 1) = f (k + 1) := by dsimp [h, f]; push_cast; rfl
    have h2 : h ((k : ℝ) + 2) = f (k + 2) := by dsimp [h, f]; push_cast; rfl
    rw [h1, h2, show ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 by ring, div_one] at hc_eq; exact hc_eq.symm
  choose ξ hξ_mem hξ_eq using hξ_ex
  let g : ℝ → ℝ := fun x ↦ 2 * a * x * Real.exp (-a * x ^ 2)
  have hg_deriv (x : ℝ) :
      HasDerivAt g (2 * a * (1 - 2 * a * x ^ 2) * Real.exp (-a * x ^ 2)) x := by
    refine (((hasDerivAt_id x).const_mul (2 * a)).mul (hh_deriv x)).congr_deriv ?_
    dsimp [h]; ring
  let x₀ : ℝ := 1 / Real.sqrt (2 * a)
  have hx₀_sq : 2 * a * x₀ ^ 2 = 1 := by
    dsimp [x₀]
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  have hg_mono : MonotoneOn g (Icc 0 x₀) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [(hg_deriv x).deriv]
        have hx_le := pow_le_pow_left₀ (interior_Icc (a := 0) (b := x₀) ▸ hx).1.le
          (interior_Icc (a := 0) (b := x₀) ▸ hx).2.le 2
        have : 0 ≤ 1 - 2 * a * x ^ 2 := by nlinarith
        positivity
  have hg_anti : AntitoneOn g (Ici x₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici x₀)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [(hg_deriv x).deriv]
        have hx_ge := pow_le_pow_left₀ (by positivity : 0 ≤ x₀)
          (interior_Ici (a := x₀) ▸ hx).le 2
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)) (Real.exp_pos _).le
  let u : ℕ → ℝ := fun k ↦ g (ξ k)
  have hu_eq (k : ℕ) : u k = f (k + 1) - f (k + 2) := by dsimp [u, g]; linarith [hξ_eq k]
  have hξ_pos (k : ℕ) : 0 ≤ ξ k := by linarith [(hξ_mem k).1, Nat.cast_nonneg (α := ℝ) k]
  have hξ_step (k : ℕ) : ξ k ≤ ξ (k + 1) := by
    have h1 := (hξ_mem k).2; have h2 := (hξ_mem (k + 1)).1; push_cast at h2; linarith
  have hpart_le (N : ℕ) :
      ∑ k ∈ Finset.range N, |f (k + 1) - 2 * f (k + 2) + f (k + 3)| ≤ 3 * Real.sqrt (2 * a) := by
    simp_rw [show ∀ k, |f (k + 1) - 2 * f (k + 2) + f (k + 3)| = |u k - u (k + 1)| from
      fun k ↦ by rw [hu_eq k, hu_eq (k + 1)]; congr 1; ring]
    exact unimodal_variation_bound hξ_step (fun k ↦ by have := hξ_pos k; positivity)
      (fun k ↦ two_mul_self_mul_exp_neg_sq_le ha (hξ_pos k))
      (fun k hk ↦ hg_mono ⟨hξ_pos k, (hξ_step k).trans hk⟩ ⟨hξ_pos (k + 1), hk⟩ (hξ_step k))
      (fun k hk ↦ hg_anti hk (hk.trans (hξ_step k)) (hξ_step k)) N
  have hdf2_sum := summable_of_sum_range_le (fun _ ↦ abs_nonneg _) hpart_le
  exact ⟨hdf1_sum, hdf2_sum, hdf2_sum.tsum_le_of_sum_range_le hpart_le⟩

/-- Vertical radial limit $\lim_{t \to 0^+} \vartheta_\psi(\alpha + it) = \vartheta_\psi(\alpha)$
for every $\alpha \in \mathbb{Q}$. -/
theorem tendsto_varthetaPsi_rat (α : ℚ) :
    Tendsto (fun t : ℝ ↦ varthetaPsi ((α : ℂ) + (t : ℂ) * Complex.I))
      (nhdsWithin 0 (Ioi 0)) (nhds (varthetaPsiRat α)) := by
  obtain ⟨B, hB_nonneg, hB_bound⟩ := exists_abel_bound_varthetaPsiRat α
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let c : ℝ := Real.pi / 8
  have hc : 0 < c := by positivity
  let M : ℂ := varthetaPsiRat α
  have hf1_lim : Tendsto (fun t : ℝ ↦ ‖M‖ * |Real.exp (-c * t) - 1| +
      B * (3 * Real.sqrt (2 * (c * t)))) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun t : ℝ ↦ ‖M‖ * |Real.exp (-c * t) - 1| +
        B * (3 * Real.sqrt (2 * (c * t)))) := by fun_prop
    simpa using hcont.tendsto 0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hf1_lim ε hε
  refine ⟨δ, hδ_pos, fun t ht_pos ht_dist ↦ ?_⟩
  have ht : 0 < t := ht_pos
  let f : ℕ → ℝ := fun r ↦ Real.exp (-(c * t) * (r : ℝ) ^ 2)
  have hterm_eq (r : ℕ) : (psi r : ℂ) * Complex.exp
        (2 * Real.pi * Complex.I * ((α : ℂ) + (t : ℂ) * Complex.I) * (r : ℂ) ^ 2 / 16) =
      (psi r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) *
        (f r : ℂ) := by
    dsimp [f, c]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) + (t : ℂ) * Complex.I) * (r : ℂ) ^ 2 / 16 =
        2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16 +
          ((-(Real.pi / 8 * t) * (r : ℝ) ^ 2 : ℝ) : ℂ) by
          push_cast; linear_combination (Real.pi * t * (r : ℂ) ^ 2 / 8) * Complex.I_sq,
      Complex.exp_add, Complex.ofReal_exp]; ring
  have hgf_sum : Summable (fun r : ℕ ↦ (psi r : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) * (f r : ℂ)) :=
    (summable_varthetaPsi_term (by simp [ht] : 0 < ((α : ℂ) + (t : ℂ) * Complex.I).im)).congr
      hterm_eq
  have hf0 : Tendsto f atTop (nhds 0) := Real.tendsto_exp_atBot.comp <|
    Tendsto.const_mul_atTop_of_neg (by linarith [mul_pos hc ht] : -(c * t) < 0)
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨hdf1, hdf2, hdf2_le⟩ := gaussian_second_diff_bound (mul_pos hc ht)
  have hbd := hB_bound f hgf_sum hf0 hdf1 hdf2
  rw [dist_eq_norm, varthetaPsi_def, tsum_congr hterm_eq]
  have hf1_eq : f 1 = Real.exp (-c * t) := by dsimp [f]; ring_nf
  have hle : ‖(∑' r : ℕ, (psi r : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (r : ℂ) ^ 2 / 16) * (f r : ℂ)) - M‖ ≤
      ‖M‖ * |Real.exp (-c * t) - 1| + B * (3 * Real.sqrt (2 * (c * t))) := by
    rw [← hf1_eq]
    exact hbd.trans (add_le_add_right (mul_le_mul_of_nonneg_left hdf2_le hB_nonneg) _)
  have hlt := hδ ht_dist
  rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hlt
  exact lt_of_le_of_lt hle hlt

/-- Vertical radial limit $\lim_{t \to 0^+} \Theta(\alpha + it) = \Theta(\alpha)$ for every
$\alpha \in \mathbb{Q}$. -/
theorem tendsto_theta_rat (α : ℚ) :
    Tendsto (fun t : ℝ ↦ thetaUpper ((α : ℂ) + (t : ℂ) * Complex.I))
      (nhdsWithin 0 (Ioi 0)) (nhds (thetaRat α)) := by
  have h2 : Tendsto (fun t : ℝ ↦ 2 * t) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun _ ht ↦
      mul_pos two_pos ht⟩
    simpa using ((by fun_prop : Continuous (fun t : ℝ ↦ 2 * t)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [thetaRat_def]
  exact ((tendsto_varthetaPsi_rat (2 * α)).comp h2).congr fun t ↦ by
    dsimp [Function.comp_apply]; rw [thetaUpper_def]; congr 1; push_cast; ring

/-- $T^2$-shift identity on $\mathbb{Q}$:
$\vartheta_\psi(\alpha + 2) = e^{\pi i / 4} \vartheta_\psi(\alpha)$. -/
theorem varthetaPsiRat_add_two (α : ℚ) :
    varthetaPsiRat (α + 2) = Complex.exp (Real.pi * Complex.I / 4) * varthetaPsiRat α := by
  have hshift (z : ℂ) :
      varthetaPsi (z + 2) = Complex.exp (Real.pi * Complex.I / 4) * varthetaPsi z := by
    rw [varthetaPsi_def, varthetaPsi_def, ← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
    by_cases hr : psi r = 0
    · simp [hr]
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, (r : ℤ) ^ 2 = 8 * k + 1 := by
        have := sq_mod_eight_of_psi_ne_zero hr; have := Int.mul_ediv_add_emod ((r : ℤ) ^ 2) 8
        exact ⟨(r : ℤ) ^ 2 / 8, by omega⟩
      have hkc : (r : ℂ) ^ 2 = 8 * (k : ℂ) + 1 := by exact_mod_cast hk
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * (z + 2) * (r : ℂ) ^ 2 / 16 =
          (Real.pi * Complex.I / 4 + 2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16) +
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
        calc 2 * (Real.pi : ℂ) * Complex.I * (z + 2) * (r : ℂ) ^ 2 / 16
            = 2 * Real.pi * Complex.I * z * (r : ℂ) ^ 2 / 16 +
                Real.pi * Complex.I * (8 * (k : ℂ) + 1) / 4 := by rw [← hkc]; ring
          _ = _ := by ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]; ring
  have h1 := tendsto_varthetaPsi_rat (α + 2)
  have h2 := (tendsto_varthetaPsi_rat α).const_mul (Complex.exp (Real.pi * Complex.I / 4))
  have hcongr : (fun t : ℝ ↦ varthetaPsi (((α + 2 : ℚ) : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ ↦ Complex.exp (Real.pi * Complex.I / 4) *
        varthetaPsi ((α : ℂ) + (t : ℂ) * Complex.I) := by
    ext t; rw [← hshift]; congr 1; push_cast; ring
  rw [hcongr] at h1
  exact tendsto_nhds_unique h1 h2

/-- Reflection symmetry on $\mathbb{Q}$:
$\vartheta_\psi(-\alpha) = \overline{\vartheta_\psi(\alpha)}$. -/
theorem varthetaPsiRat_neg (α : ℚ) : varthetaPsiRat (-α) = starRingEnd ℂ (varthetaPsiRat α) := by
  have h1 := tendsto_varthetaPsi_rat (-α)
  have h2 := (Complex.continuous_conj.tendsto (varthetaPsiRat α)).comp (tendsto_varthetaPsi_rat α)
  have hcongr : (fun t : ℝ ↦ varthetaPsi (((-α : ℚ) : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ ↦ starRingEnd ℂ (varthetaPsi ((α : ℂ) + (t : ℂ) * Complex.I)) := by
    ext t; rw [varthetaPsi_def, varthetaPsi_def, Complex.conj_tsum]
    refine tsum_congr fun r ↦ ?_
    rw [map_mul, map_intCast, ← Complex.exp_conj]
    congr 2; simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I,
      map_add, map_ofNat, Complex.conj_natCast, map_ratCast, Rat.cast_neg]; ring
  rw [hcongr] at h1
  exact tendsto_nhds_unique h1 h2

/-! ### 2. Eichler integrals and transformation law on the lower half-plane -/

/-- Vertical Eichler ray integral from $w_0$ to $i\infty$:
$(32i)^{-1/2} \int_0^\infty \Theta_\psi(w_0 + it)(w_0 + it - z)^{-1/2} i\,dt$. -/
@[nolint defsWithUnderscore]
noncomputable def eichlerRayIntegral (w₀ z : ℂ) : ℂ :=
  ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
    ∫ t in Ioi (0 : ℝ), thetaShadowPsi (w₀ + (t : ℂ) * Complex.I) *
      (w₀ + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ)) * Complex.I

/-- Definitional equation for `eichlerRayIntegral`. -/
lemma eichlerRayIntegral_def (w₀ z : ℂ) : eichlerRayIntegral w₀ z =
    ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
      ∫ t in Ioi (0 : ℝ), thetaShadowPsi (w₀ + (t : ℂ) * Complex.I) *
        (w₀ + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ)) * Complex.I := by rfl

/-- The lower-half-plane non-holomorphic Eichler integral
$E(z) = (32i)^{-1/2} \int_{\overline{z}}^{i\infty} \Theta_\psi(w)(w - z)^{-1/2}\,dw$. -/
@[nolint defsWithUnderscore]
noncomputable def eichlerLower (z : ℂ) : ℂ := eichlerRayIntegral (starRingEnd ℂ z) z

/-- Definitional equation for `eichlerLower`. -/
lemma eichlerLower_def (z : ℂ) : eichlerLower z = eichlerRayIntegral (starRingEnd ℂ z) z := by rfl

/-- The non-holomorphic Eichler integral
$\widehat{\Theta}_\psi(\tau) = (32i)^{-1/2} \int_{-\overline{\tau}}^{i\infty}
\Theta_\psi(w)(w + \tau)^{-1/2}\,dw = E(-\tau)$ for $\mathrm{im}\,\tau > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def widehatThetaPsi (τ : ℂ) : ℂ := eichlerLower (-τ)

/-- Definitional equation for `widehatThetaPsi`. -/
lemma widehatThetaPsi_def (τ : ℂ) : widehatThetaPsi τ = eichlerLower (-τ) := by rfl

/-- Explicit vertical ray integral representation of `widehatThetaPsi`. -/
theorem widehatThetaPsi_eq_integral (τ : ℂ) : widehatThetaPsi τ =
    ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
      ∫ t in Ioi (0 : ℝ), thetaShadowPsi (-starRingEnd ℂ τ + (t : ℂ) * Complex.I) *
        (-starRingEnd ℂ τ + (t : ℂ) * Complex.I + τ) ^ (-(1 / 2 : ℂ)) * Complex.I := by
  rw [widehatThetaPsi_def, eichlerLower_def, map_neg, eichlerRayIntegral_def]; simp [sub_neg_eq_add]

/-- The modular obstruction cocycle $r_{\gamma,\psi}(z)$ for $\gamma \in \mathrm{SL}_2(\mathbb{Z})$,
equal to $0$ when $\gamma_{1,0} = 0$ and to the vertical Eichler integral from
$\gamma^{-1}(i\infty) = -d/c$ to $i\infty$ when $c = \gamma_{1,0} \neq 0$. -/
@[nolint defsWithUnderscore]
noncomputable def rGammaPsi (γ : SL(2, ℤ)) (z : ℂ) : ℂ :=
  if γ 1 0 = 0 then 0 else eichlerRayIntegral (-(γ 1 1 : ℂ) / (γ 1 0 : ℂ)) z

/-- Definitional equation for `rGammaPsi`. -/
lemma rGammaPsi_def (γ : SL(2, ℤ)) (z : ℂ) :
    rGammaPsi γ z =
      if γ 1 0 = 0 then 0 else eichlerRayIntegral (-(γ 1 1 : ℂ) / (γ 1 0 : ℂ)) z := by rfl

@[simp] lemma rGammaPsi_of_one_zero_eq_zero {γ : SL(2, ℤ)} (hc : γ 1 0 = 0) (z : ℂ) :
    rGammaPsi γ z = 0 := by simp [rGammaPsi_def, hc]

/-- At the identity matrix, `rGammaPsi 1` vanishes identically. -/
lemma rGammaPsi_one (z : ℂ) : rGammaPsi 1 z = 0 := by simp

/-- The dilated modular obstruction $R_{\delta,\psi}(\tau) = r_{D\delta D^{-1},\psi}(2\tau)$
for $\delta \in \Gamma_\Theta$. -/
@[nolint defsWithUnderscore]
noncomputable def RDeltaPsi (δ : gammaThetaConj) (τ : ℂ) : ℂ := rGammaPsi (conjByD δ) (2 * τ)

/-- Definitional equation for `RDeltaPsi`. -/
lemma RDeltaPsi_def (δ : gammaThetaConj) (τ : ℂ) :
    RDeltaPsi δ τ = rGammaPsi (conjByD δ) (2 * τ) := by rfl

@[simp] lemma RDeltaPsi_one (τ : ℂ) : RDeltaPsi 1 τ = 0 := by simp [RDeltaPsi_def]

/-- Norm of a real complex power: `‖u ^ (s : ℂ)‖ = ‖u‖ ^ s` for `u ≠ 0`. -/
lemma norm_cpow_real {u : ℂ} (hu : u ≠ 0) (s : ℝ) : ‖u ^ (s : ℂ)‖ = ‖u‖ ^ s := by
  rw [Complex.cpow_def_of_ne_zero hu, Complex.norm_exp]
  simp [Complex.mul_re, Complex.log_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hu)]

/-- Integrability of `t ↦ rexp (-a * t)` on `(0, ∞)` for `a > 0`. -/
lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ -(1 / a) * Real.exp (-a * t)
  have hg_deriv (t : ℝ) : HasDerivAt g (Real.exp (-a * t)) t := by
    refine ((((hasDerivAt_id t).const_mul (-a)).exp).const_mul (-(1 / a))).congr_deriv ?_
    simp only [id_eq]; field_simp [ha.ne']
  have hg_lim : Tendsto g atTop (nhds 0) := by
    simpa [g] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by linarith : -a < 0) tendsto_id)).const_mul (-(1 / a))
  exact integrableOn_Ioi_deriv_of_nonneg (hg_deriv 0).continuousAt.continuousWithinAt
    (fun t _ ↦ hg_deriv t) (fun t _ ↦ (Real.exp_pos _).le) hg_lim

/-- Determinant relation `a * d - b * c = 1` for a matrix in `SL(2, ℤ)`. -/
lemma sl_det_one (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.det_coe; rwa [Matrix.det_fin_two] at h

private lemma moebius_lower_conj (γ : SL(2, ℤ)) {z : ℂ} (hz : z.im < 0) :
    let τ_z : ℍ := ⟨starRingEnd ℂ z, by simpa using hz⟩
    starRingEnd ℂ (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))) =
      ((γ • τ_z : ℍ) : ℂ) := by
  intro τ_z; rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [τ_z, map_div₀]

private lemma moebius_lower_im_neg (γ : SL(2, ℤ)) {z : ℂ} (hz : z.im < 0) :
    (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))).im < 0 := by
  let τ_z : ℍ := ⟨starRingEnd ℂ z, by simpa using hz⟩
  have him := congrArg Complex.im (moebius_lower_conj γ hz); rw [Complex.conj_im] at him
  have hpos : 0 < ((γ • τ_z : ℍ) : ℂ).im := (γ • τ_z).im_pos
  linarith

private lemma cpow_neg_half_moebius {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) {w z : ℂ}
    (hw : 0 < w.im) (hz : z.im < 0) :
    (w - z) ^ (-(1 / 2 : ℂ)) =
      (((γ 0 0 : ℂ) * w + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) -
          ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))) ^ (-(1 / 2 : ℂ)) *
        ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ)) *
        ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ)) := by
  set p : ℂ := (γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)
  set q : ℂ := (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)
  set w' : ℂ := ((γ 0 0 : ℂ) * w + (γ 0 1 : ℂ)) / p
  set z' : ℂ := ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / q
  have hc_real : (γ 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hp_im : p.im = (γ 1 0 : ℝ) * w.im := by simp [p]
  have hq_im : q.im = (γ 1 0 : ℝ) * z.im := by simp [q]
  have hp0 : p ≠ 0 := fun h ↦
    mul_ne_zero hc_real hw.ne' (hp_im ▸ by simpa using congrArg Complex.im h)
  have hq0 : q ≠ 0 := fun h ↦
    mul_ne_zero hc_real hz.ne (hq_im ▸ by simpa using congrArg Complex.im h)
  have hw'_im : 0 < w'.im := by
    let τ_w : ℍ := ⟨w, hw⟩
    rw [show w' = ((γ • τ_w : ℍ) : ℂ) by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [w', p, τ_w]]
    exact (γ • τ_w).im_pos
  have hz'_im : z'.im < 0 := moebius_lower_im_neg γ hz
  let u : ℂ := w - z; let u' : ℂ := w' - z'
  have hu_im : 0 < u.im := by simp [u]; linarith
  have hu'_im : 0 < u'.im := by simp [u']; linarith
  have hu0 : u ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have hu'0 : u' ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have hdet : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
    exact_mod_cast sl_det_one γ
  have hprod : u' * p * q = u := by
    rw [show u' = w' - z' from rfl, show (w' - z') * p * q = (w' * p) * q - (z' * q) * p by ring,
      div_mul_cancel₀ _ hp0, div_mul_cancel₀ _ hq0]
    dsimp [u, p, q]; linear_combination (w - z) * hdet
  have harg_pos {v : ℂ} (hv : 0 < v.im) : 0 < v.arg ∧ v.arg < Real.pi :=
    ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hv.le) fun h ↦ by
      have := Complex.arg_eq_zero_iff.mp h.symm; linarith,
     Complex.arg_lt_pi_iff.mpr (Or.inr hv.ne')⟩
  have harg_neg {v : ℂ} (hv : v.im < 0) : -Real.pi < v.arg ∧ v.arg < 0 :=
    ⟨Complex.neg_pi_lt_arg v, Complex.arg_neg_iff.mpr hv⟩
  have hpq_arg : -Real.pi < p.arg + q.arg ∧ p.arg + q.arg < Real.pi := by
    rcases lt_or_gt_of_ne hc_real with hc_neg | hc_pos
    · obtain ⟨h1, h2⟩ := harg_neg (hp_im ▸ mul_neg_of_neg_of_pos hc_neg hw)
      obtain ⟨h3, h4⟩ := harg_pos (hq_im ▸ mul_pos_of_neg_of_neg hc_neg hz)
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨h1, h2⟩ := harg_pos (hp_im ▸ mul_pos hc_pos hw)
      obtain ⟨h3, h4⟩ := harg_neg (hq_im ▸ mul_neg_of_pos_of_neg hc_pos hz)
      exact ⟨by linarith, by linarith⟩
  obtain ⟨hu_pos, hu_lt⟩ := harg_pos hu_im; obtain ⟨hu'_pos, hu'_lt⟩ := harg_pos hu'_im
  have hexp_eq : Complex.exp (Complex.log u' + Complex.log p + Complex.log q) =
      Complex.exp (Complex.log u) := by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hu'0, Complex.exp_log hp0,
      Complex.exp_log hq0, Complex.exp_log hu0, hprod]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have him_eq := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, add_zero, show (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi
      by simp] at him_eq
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) < 1 := (mul_lt_mul_iff_left₀ (by positivity : 0 < 2 * Real.pi)).mp
      (by linarith [hpq_arg.2])
    have h2 : (-1 : ℝ) < (k : ℝ) := (mul_lt_mul_iff_left₀ (by positivity : 0 < 2 * Real.pi)).mp
      (by linarith [hpq_arg.1])
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  rw [Complex.cpow_def_of_ne_zero hu0, Complex.cpow_def_of_ne_zero hu'0,
    Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hq0, ← hk, add_mul, add_mul,
    Complex.exp_add, Complex.exp_add]

private noncomputable def eichlerIntegrand (z w : ℂ) : ℂ :=
  ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ * thetaShadowPsi w * (w - z) ^ (-(1 / 2 : ℂ))

private lemma differentiableOn_eichlerIntegrand {z : ℂ} (hz : z.im < 0) :
    DifferentiableOn ℂ (eichlerIntegrand z) {w : ℂ | 0 < w.im} := fun w hw ↦ by
  have hw_pos : 0 < w.im := hw
  have hθ := (differentiableOn_thetaShadowPsi w hw).differentiableAt
    ((Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hw_pos)
  exact ((hθ.const_mul _).mul ((differentiableAt_id.sub (differentiableAt_const z)).cpow_const
    (Or.inr (by simp; linarith)))).differentiableWithinAt

/-- Continuity of `thetaShadowPsi` along a vertical ray `s ↦ w + i * s` at any point in
$\mathbb{H}$. -/
lemma continuousAt_thetaShadowPsi_ray (w : ℂ) {t : ℝ} (him : 0 < (w + (t : ℂ) * Complex.I).im) :
    ContinuousAt (fun s : ℝ ↦ thetaShadowPsi (w + (s : ℂ) * Complex.I)) t :=
  ContinuousAt.comp (f := fun s : ℝ ↦ w + (s : ℂ) * Complex.I)
    ((differentiableOn_thetaShadowPsi _ him).differentiableAt
      ((Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds him) |>.continuousAt)
    (by fun_prop : Continuous (fun s : ℝ ↦ w + (s : ℂ) * Complex.I)).continuousAt

private lemma aestronglyMeasurable_eichlerIntegrand_ray {z w : ℂ} (hz : z.im < 0)
    (hw : 0 ≤ w.im) : AEStronglyMeasurable
      (fun t : ℝ ↦ eichlerIntegrand z (w + (t : ℂ) * Complex.I) * Complex.I)
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
  have ht_pos : 0 < t := ht
  have him_pos : 0 < (w + (t : ℂ) * Complex.I).im := by simp; linarith
  have hcont_f := (differentiableOn_eichlerIntegrand hz _ him_pos).differentiableAt
    ((Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds him_pos) |>.continuousAt
  exact ((ContinuousAt.comp (f := fun s : ℝ ↦ w + (s : ℂ) * Complex.I) hcont_f
    (by fun_prop : Continuous _).continuousAt).mul continuousAt_const).continuousWithinAt

private lemma norm_eichlerIntegrand_le {z w : ℂ} (hz : z.im < 0) (hw : 0 < w.im) :
    ‖eichlerIntegrand z w‖ ≤
      ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ * (-z.im) ^ (-(1 / 2 : ℝ)) *
        ‖thetaShadowPsi w‖ := by
  have hwz_im : -z.im ≤ ‖w - z‖ :=
    (show -z.im ≤ |(w - z).im| by rw [abs_of_pos (by simp; linarith)]; simp; linarith).trans
      (Complex.abs_im_le_norm (w - z))
  have hwz0 : w - z ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have hrpow : ‖(w - z) ^ (-(1 / 2 : ℂ))‖ ≤ (-z.im) ^ (-(1 / 2 : ℝ)) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real hwz0]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hwz_im (by norm_num)
  dsimp [eichlerIntegrand]; rw [norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq (by ring)

private lemma hasDerivAt_neg_eichlerRayIntegral {z w₀ : ℂ} (hz : z.im < 0) (hw₀ : 0 < w₀.im) :
    HasDerivAt (fun w : ℂ ↦ -eichlerRayIntegral w z) (eichlerIntegrand z w₀) w₀ := by
  let f : ℂ → ℂ := eichlerIntegrand z
  have hdiff_U : DifferentiableOn ℂ f {w : ℂ | 0 < w.im} := differentiableOn_eichlerIntegrand hz
  let r : ℝ := w₀.im / 4; have hr : 0 < r := by positivity
  obtain ⟨C₁, hC₁, hdecay⟩ := norm_thetaShadowPsi_le_of_le_im (y₀ := r) hr
  have hz_rpow : 0 ≤ (-z.im) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  let K₀ : ℝ := ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ * (-z.im) ^ (-(1 / 2 : ℝ)) * C₁
  have hK₀ : 0 ≤ K₀ := mul_nonneg (mul_nonneg (norm_nonneg _) hz_rpow) hC₁.le
  have hf_bound_im {ζ : ℂ} (hζ : r ≤ ζ.im) : ‖f ζ‖ ≤ K₀ * Real.exp (-Real.pi * ζ.im / 8) :=
    (norm_eichlerIntegrand_le hz (lt_of_lt_of_le hr hζ)).trans
      ((mul_le_mul_of_nonneg_left (hdecay ζ hζ) (mul_nonneg (norm_nonneg _) hz_rpow)).trans_eq
        (by dsimp [K₀]; ring))
  have hball_im {w : ℂ} (hw : w ∈ Metric.ball w₀ r) : 3 * r < w.im := by
    have hd := (Complex.abs_im_le_norm (w - w₀)).trans_lt (mem_ball_iff_norm.mp hw)
    rw [abs_lt] at hd; simp only [Complex.sub_im] at hd; dsimp [r] at hd ⊢; linarith
  have hderiv_bound {w : ℂ} (hw : w ∈ Metric.ball w₀ r) {t : ℝ} (ht : 0 < t) :
      ‖deriv f (w + (t : ℂ) * Complex.I)‖ ≤ (K₀ / r) * Real.exp (-Real.pi * t / 8) := by
    have hw_im := hball_im hw
    let c : ℂ := w + (t : ℂ) * Complex.I
    have hcl_sub : Metric.closedBall c r ⊆ {ζ : ℂ | 0 < ζ.im} := fun ζ hζ ↦ by
      have hd := (Complex.abs_im_le_norm (ζ - c)).trans (mem_closedBall_iff_norm.mp hζ)
      rw [abs_le] at hd; simp only [Complex.sub_im, c, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hd
      change 0 < ζ.im; linarith
    refine (norm_deriv_le_of_forall_mem_sphere_norm_le hr
      ((hdiff_U.mono (Metric.closure_ball_subset_closedBall.trans hcl_sub)).diffContOnCl)
      fun ζ hζ ↦ ?_).trans_eq (div_mul_eq_mul_div _ _ _).symm
    have hd := (Complex.abs_im_le_norm (ζ - c)).trans
      (mem_closedBall_iff_norm.mp (Metric.sphere_subset_closedBall hζ))
    rw [abs_le] at hd; simp only [Complex.sub_im, c, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hd
    exact (hf_bound_im (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) hK₀)
  let F : ℂ → ℝ → ℂ := fun w t ↦ f (w + (t : ℂ) * Complex.I) * Complex.I
  let F' : ℂ → ℝ → ℂ := fun w t ↦ deriv f (w + (t : ℂ) * Complex.I) * Complex.I
  have hF_meas : ∀ᶠ w in nhds w₀, AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) := by
    filter_upwards [Metric.ball_mem_nhds w₀ hr] with w hw
    exact aestronglyMeasurable_eichlerIntegrand_ray hz (by linarith [hball_im hw])
  have hF_int : IntegrableOn (F w₀) (Ioi 0) :=
    ((integrableOn_exp_neg_mul_Ioi (by positivity : 0 < Real.pi / 8)).const_mul K₀).mono'
      hF_meas.self_of_nhds ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have ht' : 0 < t := ht; dsimp [F]; rw [norm_mul, Complex.norm_I, mul_one]
        exact (hf_bound_im (by simp; dsimp [r]; linarith)).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by simp; nlinarith [Real.pi_pos, hw₀])) hK₀))
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht' : 0 < t := ht
    have hda : AnalyticAt ℂ f (w₀ + (t : ℂ) * Complex.I) := hdiff_U.analyticAt
      ((Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp; linarith))
    exact ((ContinuousAt.comp (f := fun s : ℝ ↦ w₀ + (s : ℂ) * Complex.I) hda.deriv.continuousAt
      (by fun_prop : Continuous _).continuousAt).mul continuousAt_const).continuousWithinAt
  have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ w ∈ Metric.ball w₀ r,
      HasDerivAt (F · t) (F' w t) w :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht w hw ↦ by
      have ht' : 0 < t := ht
      have hw_im : 0 < (w + (t : ℂ) * Complex.I).im := by simp; linarith [hball_im hw]
      have hdf := (hdiff_U _ hw_im).differentiableAt
        ((Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hw_im) |>.hasDerivAt
      simpa [F, F'] using (hdf.comp w ((hasDerivAt_id w).add_const _)).mul_const Complex.I
  have h_bd : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ w ∈ Metric.ball w₀ r,
      ‖F' w t‖ ≤ (K₀ / r) * Real.exp (-(Real.pi / 8) * t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht w hw ↦ by
      dsimp [F']; rw [norm_mul, Complex.norm_I, mul_one,
        show -(Real.pi / 8) * t = -Real.pi * t / 8 by ring]; exact hderiv_bound hw ht
  obtain ⟨hF'_int, hint_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w₀ hr) hF_meas hF_int hF'_meas h_bd
    ((integrableOn_exp_neg_mul_Ioi (by positivity)).const_mul (K₀ / r)) h_diff
  have hftc : ∫ t in Ioi (0 : ℝ), F' w₀ t = -f w₀ := by
    have hray_deriv (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
        HasDerivAt (fun s : ℝ ↦ f (w₀ + (s : ℂ) * Complex.I)) (F' w₀ t) t := by
      have ht0 : 0 ≤ t := ht
      have hw_im : 0 < (w₀ + (t : ℂ) * Complex.I).im := by simp; linarith
      have hdf := ((hdiff_U _ hw_im).differentiableAt
        ((Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hw_im)).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ w₀ + (s : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add w₀
      exact hdf.comp t hlin
    have hray_lim : Tendsto (fun s : ℝ ↦ f (w₀ + (s : ℂ) * Complex.I)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hexp_lim : Tendsto (fun s : ℝ ↦ K₀ * Real.exp (-(Real.pi / 8) * s)) atTop (nhds 0) := by
        simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
          (by linarith [Real.pi_pos] : -(Real.pi / 8) < 0) tendsto_id)).const_mul K₀
      refine squeeze_zero' (eventually_ge_atTop 0 |>.mono fun _ _ ↦ norm_nonneg _)
        (eventually_ge_atTop 0 |>.mono fun s hs ↦ ?_) hexp_lim
      refine (hf_bound_im (by simp; dsimp [r]; linarith)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK₀)
      simp; nlinarith [Real.pi_pos, hw₀]
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hray_deriv hF'_int hray_lim
  have heq_fn : (fun w : ℂ ↦ -eichlerRayIntegral w z) = fun w ↦ -(∫ t in Ioi (0 : ℝ), F w t) := by
    ext w; rw [eichlerRayIntegral_def, ← integral_const_mul]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [F, f, eichlerIntegrand]; ring
  rw [heq_fn]
  have hneg_d : HasDerivAt (fun w : ℂ ↦ -(∫ t in Ioi (0 : ℝ), F w t))
      (-(∫ t in Ioi (0 : ℝ), F' w₀ t)) w₀ := hint_deriv.neg
  rwa [hftc, neg_neg] at hneg_d

private lemma rpow_neg_three_halves_mul_exp_inv_le {c₀ y : ℝ} (hc₀ : 0 < c₀) (hy : 0 < y) :
    y ^ (-(3 / 2 : ℝ)) * Real.exp (-c₀ / y) ≤ (4 / c₀ ^ 2) * Real.sqrt y := by
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have hhalf : 1 + c₀ / (2 * y) ≤ Real.exp (c₀ / (2 * y)) := by
    linarith [Real.add_one_le_exp (c₀ / (2 * y))]
  have hsq : (c₀ / (2 * y)) ^ 2 ≤ Real.exp (c₀ / y) :=
    (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans
      ((pow_le_pow_left₀ (by positivity) hhalf 2).trans_eq
        (by rw [sq, ← Real.exp_add]; congr 1; ring))
  rw [show y ^ (-(3 / 2 : ℝ)) = Real.sqrt y / y ^ 2 by
    rw [Real.sqrt_eq_rpow, show -(3 / 2 : ℝ) = 1 / 2 + -(2 : ℝ) by norm_num, Real.rpow_add hy,
      Real.rpow_neg hy.le, Real.rpow_two, ← div_eq_mul_inv],
    show Real.sqrt y / y ^ 2 = (4 / c₀ ^ 2) * Real.sqrt y * (c₀ / (2 * y)) ^ 2 by
      field_simp [hc₀.ne', hy.ne']; ring]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

private lemma eichlerLower_sub_slash_parabolic {γ : SL(2, ℤ)} (hγ : γ ∈ ModularGroup.GammaTheta)
    (hc : γ 1 0 = 0) (hd_pos : 0 < γ 1 1) {z : ℂ} (hz : z.im < 0) :
    eichlerLower z - (muPsi γ)⁻¹ * ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ)) *
      eichlerLower (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))) =
    rGammaPsi γ z := by
  have hdet := sl_det_one γ; rw [hc, mul_zero, sub_zero] at hdet
  rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet).resolve_right (fun h ↦ by omega) with
    ⟨ha, hd⟩
  rw [rGammaPsi_of_one_zero_eq_zero hc, hc, hd]
  simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_one, Complex.one_cpow, mul_one, ha,
    one_mul, div_one]
  have heq : eichlerLower (z + (γ 0 1 : ℂ)) = muPsi γ * eichlerLower z := by
    rw [eichlerLower_def, eichlerLower_def, eichlerRayIntegral_def, eichlerRayIntegral_def,
      map_add, map_intCast]
    have hcongr : ∫ t in Ioi (0 : ℝ),
          thetaShadowPsi (starRingEnd ℂ z + (γ 0 1 : ℂ) + (t : ℂ) * Complex.I) *
            (starRingEnd ℂ z + (γ 0 1 : ℂ) + (t : ℂ) * Complex.I - (z + (γ 0 1 : ℂ))) ^
              (-(1 / 2 : ℂ)) * Complex.I =
        muPsi γ * ∫ t in Ioi (0 : ℝ), thetaShadowPsi (starRingEnd ℂ z + (t : ℂ) * Complex.I) *
          (starRingEnd ℂ z + (t : ℂ) * Complex.I - z) ^ (-(1 / 2 : ℂ)) * Complex.I := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := ht
      let τ_t : ℍ := ⟨starRingEnd ℂ z + (t : ℂ) * Complex.I, by simp; linarith⟩
      have hθ := thetaShadowPsi_smul hγ τ_t
      rw [show ((γ • τ_t : ℍ) : ℂ) = starRingEnd ℂ z + (γ 0 1 : ℂ) + (t : ℂ) * Complex.I by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [τ_t, ha, hc, hd]; ring,
        show UpperHalfPlane.denom γ τ_t = 1 by rw [ModularGroup.denom_apply]; simp [hc, hd],
        Complex.one_cpow, mul_one] at hθ
      change _ = muPsi γ * (thetaShadowPsi (τ_t : ℂ) * _ * Complex.I)
      rw [hθ, show starRingEnd ℂ z + (γ 0 1 : ℂ) + (t : ℂ) * Complex.I - (z + (γ 0 1 : ℂ)) =
        starRingEnd ℂ z + (t : ℂ) * Complex.I - z by ring]; ring
    rw [hcongr]; ring
  rw [heq, inv_mul_cancel_left₀ (muPsi_ne_zero γ), sub_self]

private lemma nonparabolic_cusp_curve_cone_and_tendsto {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0)
    {w'₀ : ℂ} (hw'₀_im : 0 < w'₀.im) :
    let ζ : ℝ → ℂ := fun s ↦ w'₀ + (s : ℂ) * Complex.I
    let w : ℝ → ℂ := fun s ↦
      ((γ 1 1 : ℂ) * ζ s - (γ 0 1 : ℂ)) / (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ))
    let x₀ : ℝ := -(γ 1 1 : ℝ) / (γ 1 0 : ℝ)
    (∃ K > 0, ∀ {s : ℝ}, 0 ≤ s → |(w s).re - x₀| ≤ K * (w s).im) ∧
      Tendsto w atTop (nhds (x₀ : ℂ)) := by
  intro ζ w x₀
  have hc_real : (γ 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hc_cplx : (γ 1 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hdet_c : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
    exact_mod_cast sl_det_one γ
  have hden_inv_ne {s : ℝ} (hs : 0 ≤ s) : -(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [ζ, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, add_zero, neg_zero,
      Complex.zero_im] at him
    exact mul_ne_zero hc_real (by linarith : w'₀.im + s ≠ 0) (by linarith)
  have hw_sub_x0 {s : ℝ} (hs : 0 ≤ s) :
      w s - (x₀ : ℂ) = 1 / ((γ 1 0 : ℂ) * (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ))) := by
    rw [eq_div_iff (mul_ne_zero hc_cplx (hden_inv_ne hs)),
      show (w s - (x₀ : ℂ)) * ((γ 1 0 : ℂ) * (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ))) =
        (γ 1 0 : ℂ) * (w s * (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ))) -
          ((x₀ : ℂ) * (γ 1 0 : ℂ)) * (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ)) by ring,
      show w s = ((γ 1 1 : ℂ) * ζ s - (γ 0 1 : ℂ)) / (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ)) from rfl,
      div_mul_cancel₀ _ (hden_inv_ne hs),
      show (x₀ : ℂ) * (γ 1 0 : ℂ) = -(γ 1 1 : ℂ) by dsimp [x₀]; push_cast; field_simp [hc_cplx]]
    linear_combination hdet_c
  let A : ℝ := -(γ 1 0 : ℝ) * w'₀.re + (γ 0 0 : ℝ)
  let K : ℝ := (|A| + 1) / (|(γ 1 0 : ℝ)| * w'₀.im)
  refine ⟨⟨K, by positivity, fun {s} hs ↦ ?_⟩, ?_⟩
  · let B : ℝ := -(γ 1 0 : ℝ) * (w'₀.im + s)
    have hden_re_im : -(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ) = (A : ℂ) + (B : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [A, B, ζ]
    have hAB_pos : 0 < A ^ 2 + B ^ 2 := by
      have : B ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc_real) (by linarith); positivity
    have hw_re_im : w s - (x₀ : ℂ) =
        ((A / ((γ 1 0 : ℝ) * (A ^ 2 + B ^ 2)) : ℝ) : ℂ) +
          (((w'₀.im + s) / (A ^ 2 + B ^ 2) : ℝ) : ℂ) * Complex.I := by
      rw [hw_sub_x0 hs, hden_re_im,
        show (w'₀.im + s) / (A ^ 2 + B ^ 2) = -B / ((γ 1 0 : ℝ) * (A ^ 2 + B ^ 2)) by
          dsimp [B]; field_simp [hc_real],
        div_eq_iff (mul_ne_zero hc_cplx (hden_re_im ▸ hden_inv_ne hs))]
      have hne3 : (A : ℂ) ^ 2 + (B : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hAB_pos.ne'
      push_cast; field_simp [hc_cplx, hne3]; linear_combination ((B : ℂ) ^ 2) * Complex.I_sq
    have hre : (w s).re - x₀ = A / ((γ 1 0 : ℝ) * (A ^ 2 + B ^ 2)) := by
      have h := congrArg Complex.re hw_re_im
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero] at h; linarith
    have him : (w s).im = (w'₀.im + s) / (A ^ 2 + B ^ 2) := by
      have h := congrArg Complex.im hw_re_im
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one] at h; linarith
    rw [hre, him, abs_div, abs_mul, abs_of_pos hAB_pos]
    refine (by gcongr; linarith : |A| / (|(γ 1 0 : ℝ)| * (A ^ 2 + B ^ 2)) ≤
        (|A| + 1) / (|(γ 1 0 : ℝ)| * (A ^ 2 + B ^ 2))).trans ?_
    rw [_root_.div_mul_div_comm (|A| + 1) (|(γ 1 0 : ℝ)| * w'₀.im) (w'₀.im + s) (A ^ 2 + B ^ 2),
      div_le_div_iff₀ (by positivity) (by positivity),
      show (|A| + 1) * (|(γ 1 0 : ℝ)| * w'₀.im * (A ^ 2 + B ^ 2)) =
        (|A| + 1) * w'₀.im * (|(γ 1 0 : ℝ)| * (A ^ 2 + B ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun s : ℝ ↦ |(γ 1 0 : ℝ)| * (|(γ 1 0 : ℝ)| * (w'₀.im + s))) atTop atTop :=
      Tendsto.const_mul_atTop (abs_pos.mpr hc_real)
        (Tendsto.const_mul_atTop (abs_pos.mpr hc_real)
          (tendsto_atTop_add_const_left _ w'₀.im tendsto_id))
    have hnorm_lim : Tendsto (fun s : ℝ ↦ 1 / (|(γ 1 0 : ℝ)| * (|(γ 1 0 : ℝ)| * (w'₀.im + s))))
        atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp h1).congr fun s ↦ by simp [one_div, Function.comp_apply]
    refine squeeze_zero' (eventually_ge_atTop 0 |>.mono fun _ _ ↦ norm_nonneg _)
      (eventually_ge_atTop 0 |>.mono fun s hs ↦ ?_) hnorm_lim
    rw [hw_sub_x0 hs, norm_div, norm_one, norm_mul, Complex.norm_intCast, ← Int.cast_abs]
    have him_ge : |(γ 1 0 : ℝ)| * (w'₀.im + s) ≤ ‖-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ)‖ :=
      (show |(-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ)).im| = |(γ 1 0 : ℝ)| * (w'₀.im + s) by
        simp [ζ, abs_mul, abs_of_pos (by linarith : 0 < w'₀.im + s)]) ▸ Complex.abs_im_le_norm _
    push_cast; gcongr

private lemma tendsto_neg_eichlerRayIntegral_cusp {γ : SL(2, ℤ)} (hγ : γ ∈ ModularGroup.GammaTheta)
    (hc : γ 1 0 ≠ 0) {z : ℂ} (hz : z.im < 0) {w : ℝ → ℂ} {K : ℝ} (hK_pos : 0 < K)
    (hw_im : ∀ {s : ℝ}, 0 ≤ s → 0 < (w s).im)
    (hw_cone : ∀ {s : ℝ}, 0 ≤ s → |(w s).re - (-(γ 1 1 : ℝ) / (γ 1 0 : ℝ))| ≤ K * (w s).im)
    (hw_tendsto : Tendsto w atTop (nhds ((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ))) :
    Tendsto (fun s : ℝ ↦ -eichlerRayIntegral (w s) z) atTop
      (nhds (-eichlerRayIntegral ((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ) z)) := by
  let x₀ : ℝ := -(γ 1 1 : ℝ) / (γ 1 0 : ℝ)
  obtain ⟨C_c, hC_c, c₀, hc₀, δ_c, hδ_c, hcusp_bd⟩ :=
    thetaShadowPsi_cusp_approach_bound hγ hc hK_pos
  obtain ⟨C_i, hC_i, hinf_bd⟩ := norm_thetaShadowPsi_le_of_le_im (lt_min hδ_c one_pos)
  have hz_rpow : 0 ≤ (-z.im) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  let M_c : ℝ := max (C_c * (4 / c₀ ^ 2) * Real.sqrt δ_c) C_i
  let M_z : ℝ := ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ * (-z.im) ^ (-(1 / 2 : ℝ))
  have hM_z : 0 ≤ M_z := mul_nonneg (norm_nonneg _) hz_rpow
  let dom : ℝ → ℝ := fun t ↦
    M_z * (if t ≤ 1 then M_c else C_i * Real.exp (-(Real.pi / 8) * t))
  have hdom_int : IntegrableOn dom (Ioi 0) := by
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun h ↦ le_or_gt t 1 |>.imp (fun hle ↦ ⟨h, hle⟩) id,
        fun h ↦ h.elim And.left fun hgt ↦ by linarith⟩]
    refine IntegrableOn.union ?_ ?_
    · exact (integrableOn_const (C := M_z * M_c) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun t ht ↦ by simp [dom, ht.2]) measurableSet_Ioc
    · have hexp_int : IntegrableOn (fun t ↦ M_z * C_i * Real.exp (-(Real.pi / 8) * t)) (Ioi 1) :=
        ((integrableOn_exp_neg_mul_Ioi (by positivity : 0 < Real.pi / 8)).mono_set
          (Ioi_subset_Ioi zero_le_one)).const_mul (M_z * C_i)
      exact hexp_int.congr_fun (fun t ht ↦ by simp [dom, not_le.mpr ht, mul_assoc])
        measurableSet_Ioi
  have hneg_eq : ∀ u : ℂ, -eichlerRayIntegral u z = -(∫ t in Ioi (0 : ℝ),
      eichlerIntegrand z (u + (t : ℂ) * Complex.I) * Complex.I) := fun u ↦ by
    rw [eichlerRayIntegral_def, ← integral_const_mul]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [eichlerIntegrand]; ring
  simp_rw [hneg_eq]
  refine Tendsto.neg (tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact aestronglyMeasurable_eichlerIntegrand_ray hz (hw_im hs).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    let u := w s + (t : ℂ) * Complex.I
    have hu_im : (w s).im + t = u.im := by simp [u]
    have hu_pos : 0 < u.im := by rw [← hu_im]; linarith [hw_im hs]
    rw [norm_mul, Complex.norm_I, mul_one]
    refine (norm_eichlerIntegrand_le hz hu_pos).trans ?_
    change M_z * ‖thetaShadowPsi u‖ ≤ dom t
    dsimp [dom]; refine mul_le_mul_of_nonneg_left ?_ hM_z
    split_ifs with ht1
    · by_cases hu_δ : u.im ≤ min δ_c 1
      · have hu_cone : |u.re - x₀| ≤ K * u.im := by
          rw [show u.re = (w s).re by simp [u], ← hu_im]; nlinarith [hw_cone hs, hK_pos]
        have h1 : ‖thetaShadowPsi u‖ ≤ C_c * ((4 / c₀ ^ 2) * Real.sqrt u.im) :=
          (hcusp_bd u hu_pos (hu_δ.trans (min_le_left _ _)) hu_cone).trans (by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (rpow_neg_three_halves_mul_exp_inv_le hc₀ hu_pos)
              hC_c.le)
        exact h1.trans ((by rw [← mul_assoc]; gcongr
                            exact hu_δ.trans (min_le_left _ _) :
          C_c * ((4 / c₀ ^ 2) * Real.sqrt u.im) ≤
            C_c * (4 / c₀ ^ 2) * Real.sqrt δ_c).trans (le_max_left _ _))
      · push Not at hu_δ
        exact ((hinf_bd u hu_δ.le).trans (mul_le_of_le_one_right hC_i.le
          (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hu_pos])))).trans (le_max_right _ _)
    · push Not at ht1
      exact (hinf_bd u ((min_le_right _ _).trans (by rw [← hu_im]; linarith [hw_im hs]))).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by rw [← hu_im]; nlinarith [Real.pi_pos, hw_im hs])) hC_i.le)
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    have him_pos : 0 < ((x₀ : ℂ) + (t : ℂ) * Complex.I).im := by simp [ht_pos]
    have hcont := ((differentiableOn_eichlerIntegrand hz _ him_pos).differentiableAt
      ((Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds him_pos)).continuousAt
    exact (hcont.tendsto.comp (hw_tendsto.add_const ((t : ℂ) * Complex.I))).mul_const _

/-- Exact weight-$1/2$ modular transformation law of `eichlerLower` on the lower half-plane
$\{z \in \mathbb{C} \mid \mathrm{im}\,z < 0\}$ for $\gamma \in \Gamma_\theta$ whose denominator
avoids the negative real branch cut ($\gamma_{1,0} \neq 0$ or $\gamma_{1,1} > 0$). -/
theorem eichlerLower_sub_slash_eq_rGammaPsi {γ : SL(2, ℤ)} (hγ : γ ∈ ModularGroup.GammaTheta)
    (hden : γ 1 0 ≠ 0 ∨ 0 < γ 1 1) {z : ℂ} (hz : z.im < 0) :
    eichlerLower z - (muPsi γ)⁻¹ * ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ)) *
      eichlerLower (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))) =
    rGammaPsi γ z := by
  by_cases hc : γ 1 0 = 0
  · exact eichlerLower_sub_slash_parabolic hγ hc (hden.resolve_left (not_not.mpr hc)) hz
  · set z' : ℂ := ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))
    have hz'_im : z'.im < 0 := moebius_lower_im_neg γ hz
    set w'₀ : ℂ := starRingEnd ℂ z'
    have hw'₀_im : 0 < w'₀.im := by simp [w'₀]; linarith
    let τ_z : ℍ := ⟨starRingEnd ℂ z, by simpa using hz⟩
    have hw'₀_eq : w'₀ = ((γ • τ_z : ℍ) : ℂ) := moebius_lower_conj γ hz
    let ζ : ℝ → ℂ := fun s ↦ w'₀ + (s : ℂ) * Complex.I
    let w : ℝ → ℂ := fun s ↦
      ((γ 1 1 : ℂ) * ζ s - (γ 0 1 : ℂ)) / (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ))
    have hw_eq_smul {s : ℝ} (hs : 0 ≤ s) :
        w s = ((γ⁻¹ • (⟨ζ s, by simp [ζ]; linarith⟩ : ℍ) : ℍ) : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [w, SL2_inv_expl, sub_eq_add_neg]
    have hw_im {s : ℝ} (hs : 0 ≤ s) : 0 < (w s).im := by
      rw [hw_eq_smul hs]; exact (γ⁻¹ • (⟨ζ s, by simp [ζ]; linarith⟩ : ℍ)).im_pos
    have hγ_ws {s : ℝ} (hs : 0 ≤ s) : ((γ • (⟨w s, hw_im hs⟩ : ℍ) : ℍ) : ℂ) = ζ s := by
      have hts : (⟨w s, hw_im hs⟩ : ℍ) = γ⁻¹ • (⟨ζ s, by simp [ζ]; linarith⟩ : ℍ) := by
        ext; exact hw_eq_smul hs
      rw [hts, smul_inv_smul]
    have hw0 : w 0 = starRingEnd ℂ z := by
      have ht0 : (⟨ζ 0, by simp [ζ]; linarith⟩ : ℍ) = γ • τ_z := by ext; simp [ζ, hw'₀_eq]
      exact (hw_eq_smul le_rfl).trans (by rw [ht0, inv_smul_smul])
    have hden_inv_ne {s : ℝ} (hs : 0 ≤ s) : -(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ) ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [ζ, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, add_zero, neg_zero,
        Complex.zero_im] at him
      exact mul_ne_zero (Int.cast_ne_zero.mpr hc) (by linarith : w'₀.im + s ≠ 0) (by linarith)
    have hdet_c : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
      exact_mod_cast sl_det_one γ
    have hden_prod {s : ℝ} (hs : 0 ≤ s) :
        ((γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ)) * (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ)) = 1 := by
      rw [show ((γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ)) * (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ)) =
          (γ 1 0 : ℂ) * (w s * (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ))) +
            (γ 1 1 : ℂ) * (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ)) by ring,
        show w s = ((γ 1 1 : ℂ) * ζ s - (γ 0 1 : ℂ)) / (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ)) from rfl,
        div_mul_cancel₀ _ (hden_inv_ne hs)]
      linear_combination hdet_c
    have hw_deriv {s : ℝ} (hs : 0 ≤ s) :
        HasDerivAt w (((γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ)) ^ 2 * Complex.I) s := by
      have hζ_d : HasDerivAt ζ Complex.I s := by
        simpa [ζ] using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add w'₀
      refine (((hζ_d.const_mul (γ 1 1 : ℂ)).sub_const (γ 0 1 : ℂ)).div
        ((hζ_d.const_mul (-(γ 1 0 : ℂ))).add_const (γ 0 0 : ℂ)) (hden_inv_ne hs)).congr_deriv ?_
      rw [show (γ 1 1 : ℂ) * Complex.I * (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ)) -
          ((γ 1 1 : ℂ) * ζ s - (γ 0 1 : ℂ)) * (-(γ 1 0 : ℂ) * Complex.I) = Complex.I by
        linear_combination Complex.I * hdet_c, div_eq_iff (pow_ne_zero 2 (hden_inv_ne hs)),
        show ((γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ)) ^ 2 * Complex.I *
            (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ)) ^ 2 =
          (((γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ)) * (-(γ 1 0 : ℂ) * ζ s + (γ 0 0 : ℂ))) ^ 2 *
            Complex.I by ring, hden_prod hs, one_pow, one_mul]
    let F : ℂ → ℂ := fun ζ₀ ↦ -eichlerRayIntegral ζ₀ z
    let c_fac : ℂ := (muPsi γ)⁻¹ * ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ))
    have hcomp_deriv {s : ℝ} (hs : 0 < s) :
        HasDerivAt (fun t : ℝ ↦ F (w t)) (c_fac * (eichlerIntegrand z' (ζ s) * Complex.I)) s := by
      refine ((hasDerivAt_neg_eichlerRayIntegral hz (hw_im hs.le)).comp s
        (hw_deriv hs.le)).congr_deriv ?_
      dsimp [eichlerIntegrand, c_fac]
      let τ_ws : ℍ := ⟨w s, hw_im hs.le⟩
      have hθ := thetaShadowPsi_smul hγ τ_ws
      rw [show ((γ • τ_ws : ℍ) : ℂ) = ζ s from hγ_ws hs.le, ModularGroup.denom_apply] at hθ
      have hp0 : (γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ) ≠ 0 := fun h0 ↦
        zero_ne_one (α := ℂ) (by simpa [h0] using hden_prod hs.le)
      have hp32_ne : ((γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ)) ^ (3 / 2 : ℂ) ≠ 0 :=
        (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hp0
      have hθ_ws : thetaShadowPsi (w s) = (muPsi γ)⁻¹ *
          (((γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ)) ^ (3 / 2 : ℂ))⁻¹ * thetaShadowPsi (ζ s) := by
        change thetaShadowPsi (τ_ws : ℂ) = _
        field_simp [muPsi_ne_zero γ, hp32_ne]; linear_combination -hθ
      have hmoeb := cpow_neg_half_moebius hc (hw_im hs.le) hz
      rw [show (((γ 0 0 : ℂ) * w s + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ))) = ζ s by
        rw [← hγ_ws hs.le, UpperHalfPlane.coe_specialLinearGroup_apply]; rfl] at hmoeb
      have hp_cancel : (((γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ)) ^ (3 / 2 : ℂ))⁻¹ *
          ((γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ)) *
          ((γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ)) ^ 2 = 1 := by
        have hadd1 : ((γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ)) *
            ((γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ)) ^ (2 : ℂ) =
            ((γ 1 0 : ℂ) * w s + (γ 1 1 : ℂ)) ^ (3 / 2 : ℂ) := by
          rw [← Complex.cpow_add _ _ hp0]; norm_num
        rw [Complex.cpow_ofNat] at hadd1; rw [mul_assoc, hadd1, inv_mul_cancel₀ hp32_ne]
      rw [hθ_ws, hmoeb]
      linear_combination ((muPsi γ)⁻¹ * ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-(1 / 2 : ℂ)) *
        ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ * thetaShadowPsi (ζ s) *
        (ζ s - z') ^ (-(1 / 2 : ℂ)) * Complex.I) * hp_cancel
    obtain ⟨⟨K, hK_pos, hw_cone⟩, hw_tendsto⟩ :=
      nonparabolic_cusp_curve_cone_and_tendsto hc hw'₀_im
    have hF_lim : Tendsto (fun s : ℝ ↦ F (w s)) atTop
        (nhds (-eichlerRayIntegral ((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ) z)) :=
      tendsto_neg_eichlerRayIntegral_cusp hγ hc hz hK_pos hw_im hw_cone hw_tendsto
    have hFw_cont : ContinuousWithinAt (fun s : ℝ ↦ F (w s)) (Ici 0) 0 :=
      ((hasDerivAt_neg_eichlerRayIntegral hz (hw_im le_rfl)).comp 0
        (hw_deriv le_rfl)).continuousAt.continuousWithinAt
    have hrhs_int : IntegrableOn
        (fun s : ℝ ↦ c_fac * (eichlerIntegrand z' (ζ s) * Complex.I)) (Ioi 0) := by
      obtain ⟨C_z', hC_z', hbd_z'⟩ := norm_thetaShadowPsi_le_of_le_im hw'₀_im
      have hz'_rpow : 0 ≤ (-z'.im) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
      let M' : ℝ := ‖c_fac‖ *
        (‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ * (-z'.im) ^ (-(1 / 2 : ℝ)) * C_z')
      refine ((integrableOn_exp_neg_mul_Ioi (by positivity : 0 < Real.pi / 8)).const_mul M').mono'
        ((aestronglyMeasurable_eichlerIntegrand_ray hz'_im hw'₀_im.le).const_mul c_fac)
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
      have hs_pos : 0 < s := hs; have him_ge : w'₀.im ≤ (ζ s).im := by simp [ζ]; linarith
      have h1 : ‖eichlerIntegrand z' (ζ s) * Complex.I‖ ≤
          ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖ * (-z'.im) ^ (-(1 / 2 : ℝ)) *
            (C_z' * Real.exp (-(Real.pi / 8) * s)) := by
        rw [norm_mul, Complex.norm_I, mul_one]
        exact (norm_eichlerIntegrand_le hz'_im (lt_of_lt_of_le hw'₀_im him_ge)).trans
          (mul_le_mul_of_nonneg_left ((hbd_z' (ζ s) him_ge).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by simp [ζ]; nlinarith [Real.pi_pos, hw'₀_im])) hC_z'.le))
            (mul_nonneg (norm_nonneg _) hz'_rpow))
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by dsimp [M']; ring)
    have hftc_s := integral_Ioi_of_hasDerivAt_of_tendsto hFw_cont
      (fun s hs ↦ hcomp_deriv hs) hrhs_int hF_lim
    have hint_ez' :
        ∫ s in Ioi (0 : ℝ), eichlerIntegrand z' (ζ s) * Complex.I = eichlerLower z' := by
      rw [eichlerLower_def, eichlerRayIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        dsimp [eichlerIntegrand, ζ, w'₀]; ring
    rw [integral_const_mul, hint_ez', hw0] at hftc_s
    change c_fac * eichlerLower z' =
      -eichlerRayIntegral ((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ) z - -eichlerLower z at hftc_s
    rw [show ((-(γ 1 1 : ℝ) / (γ 1 0 : ℝ) : ℝ) : ℂ) = -(γ 1 1 : ℂ) / (γ 1 0 : ℂ) by
      push_cast; rfl] at hftc_s
    simp only [rGammaPsi_def, hc, ↓reduceIte]; dsimp [c_fac] at hftc_s; linear_combination -hftc_s

end Papers.arxiv_2606_11011
