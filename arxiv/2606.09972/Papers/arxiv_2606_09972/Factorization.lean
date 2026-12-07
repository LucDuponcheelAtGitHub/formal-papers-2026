module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Sobko, "Maximal Transcendentality of
   the Double-Scaled PCM", arXiv:2606.09972 (v2), https://arxiv.org/abs/2606.09972v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2606_09972.ZetaRing

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Dougall
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Wiener–Hopf Factorization, Section 1 Erratum, and Bell Series Transcendentality

Formalization of the analytic Wiener–Hopf factors $G_+(p)$ and $R_+(p)$, the $\eta$-series
factorization $R_+(p) = e^{ip\log 2} U(p) V(p)$ on the unit disk, the symmetric product on
$\mathbb{R}_{>0}$ with the Section 1 kernel erratum and corrected factor, the formal exponential
Bell power series for $R_+$, $U$, $V$, and $R_+^{-1}$ with uniform transcendentality, parity and
purity properties, and the analytic convergence bridge on $\|p\| < 1$, from Evgeny Sobko,
*Maximal Transcendentality of the Double-Scaled PCM*
(`arXiv:2606.09972v2`, `MTDSPCM.tex:161-165, 176-218`).

## Formalization Notes
- `MTDSPCM.tex:161-165` (`arXiv:2606.09972v2`): $G_+(p)$ as written satisfies
  $(G_+(p)\overline{G_+(p)})^{-1} = \frac{\pi p^2}{2}\coth(\frac{\pi p}{2})$ for $p > 0$ (verified
  at $p = 1$: $(G_+(1)\overline{G_+(1)})^{-1} \ne \coth(\frac{\pi}{2})$). The true symmetric factor
  of $\coth(\frac{\pi|p|}{2})$ is `whKernelFactorPlus`.
-/

public section

namespace Papers.arxiv_2606_09972

open scoped PowerSeries
open Complex (I Gamma exp)
open Combinatorics (completeBellPoly)
open MvPolynomial (IsWeightedHomogeneous)
open PaperLib.DirichletEta
open PowerSeries (completeBellSeries expGenSeries invOfUnit)

/-! ### 1. Analytic Wiener–Hopf Factors, Duplication, and Disk Factorization -/

/-- Regularized analytic Wiener–Hopf factor $R_+(p)$. -/
noncomputable def whRegularPlus (p : ℂ) : ℂ :=
  ((Real.sqrt Real.pi : ℂ))⁻¹ * Gamma (1 / 2 - I * p / 2) / Gamma (1 - I * p / 2)
theorem whRegularPlus_def : whRegularPlus = fun p : ℂ ↦
    ((Real.sqrt Real.pi : ℂ))⁻¹ * Gamma (1 / 2 - I * p / 2) / Gamma (1 - I * p / 2) := by rfl
@[simp] theorem whRegularPlus_apply (p : ℂ) : whRegularPlus p =
    ((Real.sqrt Real.pi : ℂ))⁻¹ * Gamma (1 / 2 - I * p / 2) / Gamma (1 - I * p / 2) := by rfl

/-- Normalization $R_+(0) = 1$. -/
theorem whRegularPlus_zero : whRegularPlus 0 = 1 := by
  rw [whRegularPlus_apply, mul_zero, zero_div, sub_zero, sub_zero, Complex.Gamma_one, div_one,
    Complex.Gamma_one_half_eq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos))

private lemma half_sub_ne_neg_nat {c : ℂ} (hc : 1 / 2 ≤ c.re) {p : ℂ} (hp : -1 < p.im)
    (n : ℕ) : c - I * p / 2 ≠ -(n : ℂ) := by
  intro h; have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, zero_sub, Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Nonvanishing of $R_+(p)$ on the half-plane $\mathrm{Im}\, p > -1$. -/
theorem whRegularPlus_ne_zero {p : ℂ} (hp : -1 < p.im) : whRegularPlus p ≠ 0 := by
  rw [whRegularPlus_apply]
  exact div_ne_zero (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr Real.pi_pos)))
    (Complex.Gamma_ne_zero (half_sub_ne_neg_nat (by norm_num) hp)))
    (Complex.Gamma_ne_zero (half_sub_ne_neg_nat (by norm_num) hp))
theorem whRegularPlus_ne_zero_of_im_pos {p : ℂ} (hp : 0 < p.im) : whRegularPlus p ≠ 0 :=
  whRegularPlus_ne_zero (by linarith)
theorem whRegularPlus_ne_zero_of_norm_lt_one {p : ℂ} (hp : ‖p‖ < 1) : whRegularPlus p ≠ 0 :=
  whRegularPlus_ne_zero (by linarith [(neg_le_abs p.im).trans (Complex.abs_im_le_norm p)])

/-- Analyticity of $R_+(p)$ on $\mathrm{Im}\, p > -1$. -/
theorem analyticOnNhd_whRegularPlus :
    AnalyticOnNhd ℂ whRegularPlus {p : ℂ | -1 < p.im} := fun p hp ↦ by
  have hlin (c : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ c - I * z / 2) p :=
    analyticAt_const.fun_sub
      ((analyticAt_const.fun_mul analyticAt_id).fun_div analyticAt_const two_ne_zero)
  have hg (c : ℂ) (hc : 1 / 2 ≤ c.re) : AnalyticAt ℂ (fun z ↦ Gamma (c - I * z / 2)) p :=
    AnalyticAt.comp (g := Gamma) (f := fun z ↦ c - I * z / 2)
      (Complex.analyticAt_Gamma (half_sub_ne_neg_nat hc hp)) (hlin c)
  simpa [whRegularPlus_def] using (analyticAt_const.fun_mul (hg (1 / 2) (by norm_num))).fun_div
    (hg 1 (by norm_num)) (Complex.Gamma_ne_zero (half_sub_ne_neg_nat (by norm_num) hp))
theorem analyticOnNhd_whRegularPlus_upperHalfPlane :
    AnalyticOnNhd ℂ whRegularPlus {p : ℂ | 0 < p.im} :=
  analyticOnNhd_whRegularPlus.mono fun _ hp ↦ by change -1 < _; change 0 < _ at hp; linarith
theorem analyticOnNhd_whRegularPlus_ball :
    AnalyticOnNhd ℂ whRegularPlus (Metric.ball 0 1) :=
  analyticOnNhd_whRegularPlus.mono fun p hp ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hp; change -1 < p.im
    linarith [(neg_le_abs p.im).trans (Complex.abs_im_le_norm p)]

/-- Paper Wiener–Hopf factor $G_+(p) = p^{-1/2} R_+(p)$ (`MTDSPCM.tex:163`). -/
noncomputable def whFactorPlus (p : ℂ) : ℂ := p ^ (-(1 / 2 : ℂ)) * whRegularPlus p
theorem whFactorPlus_def :
    whFactorPlus = fun p : ℂ ↦ p ^ (-(1 / 2 : ℂ)) * whRegularPlus p := by rfl
@[simp] theorem whFactorPlus_apply (p : ℂ) :
    whFactorPlus p = p ^ (-(1 / 2 : ℂ)) * whRegularPlus p := by rfl
/-- Explicit real-axis form of $G_+(p)$ for $p > 0$. -/
theorem whFactorPlus_of_pos {p : ℝ} (hp : 0 < p) :
    whFactorPlus p = ((Real.sqrt p : ℂ))⁻¹ * whRegularPlus p := by
  rw [whFactorPlus_apply, show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hp.le, Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
  push_cast; rfl
theorem whFactorPlus_ne_zero {p : ℂ} (hp : 0 < p.im) : whFactorPlus p ≠ 0 := by
  rw [whFactorPlus_apply]
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl fun h ↦ by simp [h] at hp))
    (whRegularPlus_ne_zero_of_im_pos hp)
theorem analyticOnNhd_whFactorPlus :
    AnalyticOnNhd ℂ whFactorPlus {p : ℂ | 0 < p.im} := fun p hp ↦
  (analyticAt_id.cpow analyticAt_const (Or.inr (ne_of_gt hp))).mul
    (analyticOnNhd_whRegularPlus_upperHalfPlane p hp)

/-- Even-eta exponential factor $U(p)$ (`\eqref{U}`). -/
noncomputable def whEvenFactor (p : ℂ) : ℂ :=
  exp (∑' l : ℕ, (I * p) ^ (2 * l + 2) / (2 * l + 2) * dirichletEta (2 * l + 2))
theorem whEvenFactor_def : whEvenFactor = fun p : ℂ ↦
    exp (∑' l : ℕ, (I * p) ^ (2 * l + 2) / (2 * l + 2) * dirichletEta (2 * l + 2)) := by rfl
@[simp] theorem whEvenFactor_apply (p : ℂ) : whEvenFactor p =
    exp (∑' l : ℕ, (I * p) ^ (2 * l + 2) / (2 * l + 2) * dirichletEta (2 * l + 2)) := by rfl
/-- Odd-eta exponential factor $V(p)$ (`\eqref{V}`). -/
noncomputable def whOddFactor (p : ℂ) : ℂ :=
  exp (∑' l : ℕ, (I * p) ^ (2 * l + 3) / (2 * l + 3) * dirichletEta (2 * l + 3))
theorem whOddFactor_def : whOddFactor = fun p : ℂ ↦
    exp (∑' l : ℕ, (I * p) ^ (2 * l + 3) / (2 * l + 3) * dirichletEta (2 * l + 3)) := by rfl
@[simp] theorem whOddFactor_apply (p : ℂ) : whOddFactor p =
    exp (∑' l : ℕ, (I * p) ^ (2 * l + 3) / (2 * l + 3) * dirichletEta (2 * l + 3)) := by rfl

/-- Legendre duplication representation of $R_+(p)$ for $\mathrm{Im}\, p > -1$. -/
theorem whRegularPlus_eq_two_cpow_mul_Gamma {p : ℂ} (hp : -1 < p.im) :
    whRegularPlus p = (2 : ℂ) ^ (I * p) * Gamma (1 - I * p) / Gamma (1 - I * p / 2) ^ 2 := by
  have hdup := Complex.Gamma_mul_Gamma_add_half (1 / 2 - I * p / 2)
  rw [show 1 / 2 - I * p / 2 + 1 / 2 = 1 - I * p / 2 by ring,
    show 2 * (1 / 2 - I * p / 2) = 1 - I * p by ring,
    show 1 - (1 - I * p) = I * p by ring] at hdup
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hg := Complex.Gamma_ne_zero (half_sub_ne_neg_nat (c := 1) (by norm_num) hp)
  rw [whRegularPlus_apply, div_eq_div_iff hg (pow_ne_zero 2 hg),
    show ((Real.sqrt Real.pi : ℂ))⁻¹ * Gamma (1 / 2 - I * p / 2) * Gamma (1 - I * p / 2) ^ 2 =
      ((Real.sqrt Real.pi : ℂ))⁻¹ * (Gamma (1 / 2 - I * p / 2) * Gamma (1 - I * p / 2)) *
        Gamma (1 - I * p / 2) by ring, hdup,
    show ((Real.sqrt Real.pi : ℂ))⁻¹ * (Gamma (1 - I * p) * 2 ^ (I * p) * Real.sqrt Real.pi) *
        Gamma (1 - I * p / 2) =
      ((Real.sqrt Real.pi : ℂ))⁻¹ * (Real.sqrt Real.pi : ℂ) *
        (2 ^ (I * p) * Gamma (1 - I * p) * Gamma (1 - I * p / 2)) by ring,
    inv_mul_cancel₀ hpi, one_mul]

private lemma summable_one_div_add_one_sq : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
  by simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

private lemma norm_riemannZeta_add_two_le (m : ℕ) :
    ‖riemannZeta ((m : ℂ) + 2)‖ ≤ ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
  have hre2 : (2 : ℝ) ≤ ((m : ℂ) + 2).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.re_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith)]
  have hle (k : ℕ) :
      ‖(1 : ℂ) / ((k : ℂ) + 1) ^ ((m : ℂ) + 2)‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    rw [norm_div, norm_one, show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), ← Real.rpow_two]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hre2)
  have hs := summable_one_div_add_one_sq.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hs).trans
    (Summable.tsum_le_tsum hle hs summable_one_div_add_one_sq)

private lemma norm_dirichletEta_le {n : ℕ} (hn : 1 ≤ n) : ‖dirichletEta n‖ ≤
    max ‖(Real.log 2 : ℂ)‖ (2 * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [dirichletEta_one]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [dirichletEta_eq_of_ne_one (by exact_mod_cast hn1), norm_mul,
      show ((m + 2 : ℕ) : ℂ) = (m : ℂ) + 2 by push_cast; ring]
    have h12 : ‖1 - (2 : ℂ) ^ (1 - ((m : ℂ) + 2))‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have hle0 : (1 - ((m : ℂ) + 2)).re ≤ 0 := by simp; linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [norm_one]; nth_rw 1 [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      linarith [Real.rpow_le_one_of_one_le_of_nonpos one_le_two hle0]
    exact le_max_of_le_right
      (mul_le_mul h12 (norm_riemannZeta_add_two_le m) (norm_nonneg _) zero_le_two)

private lemma summable_eta_div_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(if n = 0 then (0 : ℂ) else dirichletEta n / n) * z ^ n‖) := by
  let M : ℝ := max ‖(Real.log 2 : ℂ)‖ (2 * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2)
  refine ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left M).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow]; rcases eq_or_ne n 0 with rfl | hn0
  · simp only [↓reduceIte, norm_zero, pow_zero, mul_one]
    exact le_trans (norm_nonneg _) (le_max_left _ _)
  · simp only [hn0, ↓reduceIte, norm_div]
    have h1 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast Nat.pos_of_ne_zero hn0
    exact mul_le_mul_of_nonneg_right
      ((div_le_self (norm_nonneg _) h1).trans (norm_dirichletEta_le (Nat.pos_of_ne_zero hn0)))
      (pow_nonneg (norm_nonneg z) n)

private lemma summable_riemannZeta_div_mul_pow {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun m : ℕ ↦ riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * w ^ (m + 2)) := by
  let M := ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2
  have hg : Summable (fun m : ℕ ↦ M * ‖w‖ ^ (m + 2)) :=
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left M).comp_injective
      (fun _ _ h ↦ Nat.add_right_cancel h)
  refine (hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_).of_norm
  rw [norm_mul, norm_div, norm_pow]
  have h1 : (1 : ℝ) ≤ ‖(m : ℂ) + 2‖ := by
    rw [show (m : ℂ) + 2 = ((m + 2 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    exact_mod_cast (by omega : 1 ≤ m + 2)
  exact mul_le_mul_of_nonneg_right
    ((div_le_self (norm_nonneg _) h1).trans (norm_riemannZeta_add_two_le m))
    (pow_nonneg (norm_nonneg w) _)

private lemma tsum_even_add_odd_of_summable {f : ℕ → ℂ} (hf : Summable f) :
    ∑' n : ℕ, f n = (∑' l : ℕ, f (2 * l)) + ∑' l : ℕ, f (2 * l + 1) := by
  let e : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (2 * ·) (2 * · + 1)
      invFun := fun n ↦ if Even n then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := by
        rintro (l | l)
        · simp [even_two_mul l]
        · have ho : ¬ Even (2 * l + 1) := by rintro ⟨k, hk⟩; omega
          simp [ho, show (2 * l + 1) / 2 = l by omega]
      right_inv := fun n ↦ by
        dsimp; split_ifs with h
        · obtain ⟨k, rfl⟩ := h; simp; omega
        · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp h; simp; omega }
  rw [← e.tsum_eq]
  exact (hf.comp_injective (e.injective.comp Sum.inl_injective)).tsum_sum
    (hf.comp_injective (e.injective.comp Sum.inr_injective))

/-- Unit-disk factorization $R_+(p) = e^{ip\log 2} U(p) V(p)$ (`\eqref{R_+}`). -/
theorem whRegularPlus_eq_exp_mul_whEvenFactor_mul_whOddFactor {p : ℂ} (hp : ‖p‖ < 1) :
    whRegularPlus p = exp (I * p * Real.log 2) * whEvenFactor p * whOddFactor p := by
  have him : -1 < p.im := by linarith [(neg_le_abs p.im).trans (Complex.abs_im_le_norm p)]
  set z : ℂ := I * p
  have hz : ‖z‖ < 1 := by simpa [z, norm_mul, Complex.norm_I, one_mul] using hp
  have hz2 : ‖z / 2‖ < 1 := by rw [norm_div, Complex.norm_ofNat]; linarith
  have h2z : (2 : ℂ) ^ z = exp (z * Real.log 2) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), mul_comm, Complex.ofReal_log (by norm_num)]
    norm_num
  have hpow2 : (fun m : ℕ ↦ (2 : ℂ) * (riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) *
      (z / 2) ^ (m + 2))) = fun m ↦ (2 : ℂ) ^ (1 - ((m + 2 : ℕ) : ℂ)) *
        riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * z ^ (m + 2) := funext fun m ↦ by
    rw [div_pow, show (2 : ℂ) ^ (1 - ((m + 2 : ℕ) : ℂ)) = (2 : ℂ) * ((2 : ℂ) ^ (m + 2))⁻¹ by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one,
        Complex.cpow_neg, Complex.cpow_natCast]]; ring
  have hcomb : (∑' m : ℕ, riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * z ^ (m + 2)) -
        2 * ∑' m : ℕ, riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * (z / 2) ^ (m + 2) =
      ∑' m : ℕ, z ^ (m + 2) / (m + 2) * dirichletEta (m + 2) := by
    rw [← tsum_mul_left, hpow2, ← (summable_riemannZeta_div_mul_pow hz).tsum_sub
      (by rw [← hpow2]; exact (summable_riemannZeta_div_mul_pow hz2).mul_left 2)]
    refine tsum_congr fun m ↦ ?_
    rw [dirichletEta_eq_of_ne_one (by exact_mod_cast (by omega : m + 2 ≠ 1))]; push_cast; ring
  have hs_eta : Summable (fun m : ℕ ↦ z ^ (m + 2) / (m + 2) * dirichletEta (m + 2)) :=
    ((summable_eta_div_mul_pow hz).of_norm.comp_injective
      (fun a b (h : a + 2 = b + 2) ↦ by omega)).congr fun m ↦ by
      simp only [Function.comp_apply, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        ↓reduceIte]; push_cast; ring
  have hsplit : (∑' m : ℕ, z ^ (m + 2) / (m + 2) * dirichletEta (m + 2)) =
      (∑' l : ℕ, z ^ (2 * l + 2) / (2 * l + 2) * dirichletEta (2 * l + 2)) +
      (∑' l : ℕ, z ^ (2 * l + 3) / (2 * l + 3) * dirichletEta (2 * l + 3)) := by
    rw [tsum_even_add_odd_of_summable hs_eta]; congr 1
    · exact tsum_congr fun l ↦ by simp only [Nat.cast_mul, Nat.cast_ofNat]
    · exact tsum_congr fun l ↦ by
        rw [show (2 * l + 1 : ℕ) + 2 = 2 * l + 3 by omega,
          show ((2 * l + 1 : ℕ) : ℂ) + 2 = 2 * (l : ℂ) + 3 by push_cast; ring]
  rw [whRegularPlus_eq_two_cpow_mul_Gamma him, h2z,
    Complex.Gamma_one_sub_eq_exp_tsum_riemannZeta hz,
    Complex.Gamma_one_sub_eq_exp_tsum_riemannZeta hz2, ← Complex.exp_nat_mul, Nat.cast_ofNat,
    ← Complex.exp_add, ← Complex.exp_sub, whEvenFactor_apply, whOddFactor_apply,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; rw [show z * Real.log 2 + (Real.eulerMascheroniConstant * z +
        ∑' m : ℕ, riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * z ^ (m + 2)) -
      2 * (Real.eulerMascheroniConstant * (z / 2) +
        ∑' m : ℕ, riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * (z / 2) ^ (m + 2)) =
      z * Real.log 2 + ((∑' m : ℕ, riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * z ^ (m + 2)) -
        2 * ∑' m : ℕ, riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * (z / 2) ^ (m + 2)) by ring,
    hcomb, hsplit]; ring

/-! ### 2. Symmetric Product on $\mathbb{R}_{>0}$ and Section 1 Kernel Erratum -/

/-- Conjugation symmetry $\overline{R_+(p)} = R_+(-p)$ for $p \in \mathbb{R}$. -/
theorem whRegularPlus_conj_ofReal (p : ℝ) :
    starRingEnd ℂ (whRegularPlus p) = whRegularPlus (-p) := by
  rw [whRegularPlus_apply, whRegularPlus_apply]
  simp only [map_div₀, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.Gamma_conj,
    map_sub, map_one, Complex.conj_I, Complex.conj_ofNat]
  rw [show 1 / 2 - -I * (p : ℂ) / 2 = 1 / 2 - I * -(p : ℂ) / 2 by ring,
    show 1 - -I * (p : ℂ) / 2 = 1 - I * -(p : ℂ) / 2 by ring]

/-- Real-axis symmetric product $R_+(p) R_+(-p) = \frac{2}{\pi p}\tanh(\frac{\pi p}{2})$. -/
theorem whRegularPlus_mul_neg (p : ℝ) (hp : p ≠ 0) : whRegularPlus p * whRegularPlus (-p) =
    ((2 / (Real.pi * p) * Real.tanh (Real.pi * p / 2) : ℝ) : ℂ) := by
  let z : ℂ := I * p / 2
  have hz : z ≠ 0 := by simp [z, hp]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpiz : Real.pi * z = ((Real.pi * p / 2 : ℝ) : ℂ) * I := by simp [z]; ring
  have hnum : Gamma (1 / 2 - z) * Gamma (1 / 2 + z) =
      Real.pi / (Real.cosh (Real.pi * p / 2) : ℂ) := by
    have h1 := Complex.Gamma_mul_Gamma_one_sub (1 / 2 - z)
    rw [show 1 - (1 / 2 - z) = 1 / 2 + z by ring] at h1
    rw [h1, show Real.pi * (1 / 2 - z) = Real.pi / 2 - Real.pi * z by ring,
      Complex.sin_pi_div_two_sub, hpiz, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have hden : Gamma (1 - z) * Gamma (1 + z) =
      z * Real.pi / ((Real.sinh (Real.pi * p / 2) : ℂ) * I) := by
    rw [show 1 + z = z + 1 by ring, Complex.Gamma_add_one z hz]
    have h1 := Complex.Gamma_mul_Gamma_one_sub z
    rw [hpiz, Complex.sin_mul_I, ← Complex.ofReal_sinh] at h1
    rw [mul_left_comm, mul_comm (Gamma (1 - z)), h1]; ring
  have hcosh : (Real.cosh (Real.pi * p / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hsinh : (Real.sinh (Real.pi * p / 2) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ne_eq, Real.sinh_eq_zero]
    exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hp) two_ne_zero
  rw [whRegularPlus_apply, whRegularPlus_apply,
    show I * -(p : ℂ) / 2 = -z by simp [z]; ring, sub_neg_eq_add, sub_neg_eq_add,
    show ((Real.sqrt Real.pi : ℂ)⁻¹ * Gamma (1 / 2 - z) / Gamma (1 - z)) *
        ((Real.sqrt Real.pi : ℂ)⁻¹ * Gamma (1 / 2 + z) / Gamma (1 + z)) =
      (((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ))⁻¹ *
        (Gamma (1 / 2 - z) * Gamma (1 / 2 + z))) / (Gamma (1 - z) * Gamma (1 + z)) by ring,
    show (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = Real.pi by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le],
    hnum, hden, Real.tanh_eq_sinh_div_cosh]
  have hp_c : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  push_cast; field_simp [hpi, hcosh, hsinh, hz, hp_c]; simp only [z]; field_simp [hp_c]

private lemma real_mul_whRegularPlus_mul_conj_inv {c p : ℝ} (hc : c ≠ 0) (hp : p ≠ 0) :
    ((c : ℂ) * whRegularPlus p * starRingEnd ℂ ((c : ℂ) * whRegularPlus p))⁻¹ =
      ((Real.pi * p / (2 * c ^ 2) * Real.coth (Real.pi * p / 2) : ℝ) : ℂ) := by
  rw [map_mul, Complex.conj_ofReal, whRegularPlus_conj_ofReal,
    show (c : ℂ) * whRegularPlus p * ((c : ℂ) * whRegularPlus (-p)) =
      ((c ^ 2 : ℝ) : ℂ) * (whRegularPlus p * whRegularPlus (-p)) by push_cast; ring,
    whRegularPlus_mul_neg p hp, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Real.coth_eq_inv_tanh]
  congr 1; field_simp [Real.pi_ne_zero, hp, hc]

/-- For $p > 0$, $(G_+(p)\overline{G_+(p)})^{-1} = \frac{\pi p^2}{2}\coth(\frac{\pi p}{2})$. -/
theorem whFactorPlus_mul_conj_inv_of_pos {p : ℝ} (hp : 0 < p) :
    (whFactorPlus p * starRingEnd ℂ (whFactorPlus p))⁻¹ =
      ((Real.pi * p ^ 2 / 2 * Real.coth (Real.pi * p / 2) : ℝ) : ℂ) := by
  rw [whFactorPlus_of_pos hp, ← Complex.ofReal_inv,
    real_mul_whRegularPlus_mul_conj_inv (inv_ne_zero (Real.sqrt_ne_zero'.mpr hp)) hp.ne']
  congr 1; rw [inv_pow, Real.sq_sqrt hp.le]; field_simp [hp.ne']

/-- Section 1 erratum witness at $p = 1$:
$(G_+(1)\overline{G_+(1)})^{-1} \ne \coth(\frac{\pi}{2})$. -/
theorem whFactorPlus_one_mul_conj_inv_ne_coth :
    (whFactorPlus 1 * starRingEnd ℂ (whFactorPlus 1))⁻¹ ≠ (Real.coth (Real.pi / 2) : ℂ) := by
  have h1 := whFactorPlus_mul_conj_inv_of_pos zero_lt_one
  simp only [Complex.ofReal_one, one_pow, mul_one] at h1
  rw [h1]; intro heq
  have hcoth : 1 < Real.coth (Real.pi / 2) := Real.one_lt_coth_of_pos (half_pos Real.pi_pos)
  have hpi2 : Real.pi / 2 = 1 :=
    mul_right_cancel₀ (by linarith) (by simpa using Complex.ofReal_inj.mp heq)
  linarith [Real.pi_gt_three]

/-- Corrected Wiener–Hopf factor of the symmetric kernel $\coth(\frac{\pi|p|}{2})$. -/
noncomputable def whKernelFactorPlus (p : ℂ) : ℂ :=
  (p / 2) ^ (1 / 2 : ℂ) * Gamma (1 / 2 - I * p / 2) / Gamma (1 - I * p / 2)
theorem whKernelFactorPlus_def : whKernelFactorPlus = fun p : ℂ ↦
    (p / 2) ^ (1 / 2 : ℂ) * Gamma (1 / 2 - I * p / 2) / Gamma (1 - I * p / 2) := by rfl
@[simp] theorem whKernelFactorPlus_apply (p : ℂ) : whKernelFactorPlus p =
    (p / 2) ^ (1 / 2 : ℂ) * Gamma (1 / 2 - I * p / 2) / Gamma (1 - I * p / 2) := by rfl

/-- Exact factorization
$(G_+^{\mathrm{kern}}(p)\overline{G_+^{\mathrm{kern}}(p)})^{-1} = \coth(\frac{\pi p}{2})$
for $p > 0$. -/
theorem whKernelFactorPlus_mul_conj_inv_of_pos {p : ℝ} (hp : 0 < p) :
    (whKernelFactorPlus p * starRingEnd ℂ (whKernelFactorPlus p))⁻¹ =
      (Real.coth (Real.pi * p / 2) : ℂ) := by
  have hsqrt_eq : whKernelFactorPlus p = (Real.sqrt (Real.pi * p / 2) : ℂ) * whRegularPlus p := by
    rw [whKernelFactorPlus_apply, whRegularPlus_apply,
      show (p / 2 : ℂ) = (((p / 2 : ℝ) : ℂ)) by push_cast; rfl,
      show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      show Real.sqrt (Real.pi * p / 2) = Real.sqrt Real.pi * Real.sqrt (p / 2) by
        rw [mul_div_assoc, Real.sqrt_mul Real.pi_pos.le], Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
  rw [hsqrt_eq, real_mul_whRegularPlus_mul_conj_inv
    (Real.sqrt_ne_zero'.mpr (by positivity)) hp.ne', Real.sq_sqrt (by positivity)]
  congr 1; field_simp [Real.pi_ne_zero, hp.ne']

/-! ### 3. Formal Power Series, Complete Bell Polynomials, and Uniform Transcendentality -/

/-- Logarithmic Bell input sequence for $R_+$, $x_n = (n-1)! \eta(n)$ ($n \ge 1$), $x_0 = 0$. -/
noncomputable def symRLogSeq : ℕ → ZetaPoly
  | 0 => 0 | n + 1 => algebraMap ℚ ZetaPoly (n.factorial : ℚ) * symEta (n + 1)
theorem symRLogSeq_def : symRLogSeq = fun n : ℕ ↦ match n with
    | 0 => 0 | k + 1 => algebraMap ℚ ZetaPoly (k.factorial : ℚ) * symEta (k + 1) := by rfl
@[simp] theorem symRLogSeq_zero : symRLogSeq 0 = 0 := by rfl
@[simp] theorem symRLogSeq_succ (n : ℕ) :
    symRLogSeq (n + 1) = algebraMap ℚ ZetaPoly (n.factorial : ℚ) * symEta (n + 1) := by rfl
/-- Logarithmic Bell input sequence for $e^{X\log 2}$. -/
noncomputable def symLogTwoExpSeq (n : ℕ) : ZetaPoly := if n = 1 then symLogTwo else 0
theorem symLogTwoExpSeq_def : symLogTwoExpSeq = fun n ↦ if n = 1 then symLogTwo else 0 := by rfl
@[simp] theorem symLogTwoExpSeq_apply (n : ℕ) :
    symLogTwoExpSeq n = if n = 1 then symLogTwo else 0 := by rfl
/-- Logarithmic Bell input sequence for $U(X)$ supported at even $n \ge 2$. -/
noncomputable def symULogSeq (n : ℕ) : ZetaPoly := if Even n then symRLogSeq n else 0
theorem symULogSeq_def : symULogSeq = fun n ↦ if Even n then symRLogSeq n else 0 := by rfl
@[simp] theorem symULogSeq_apply (n : ℕ) :
    symULogSeq n = if Even n then symRLogSeq n else 0 := by rfl
/-- Logarithmic Bell input sequence for $V(X)$ supported at odd $n \ge 3$. -/
noncomputable def symVLogSeq (n : ℕ) : ZetaPoly := if Odd n ∧ 3 ≤ n then symRLogSeq n else 0
theorem symVLogSeq_def : symVLogSeq = fun n ↦ if Odd n ∧ 3 ≤ n then symRLogSeq n else 0 := by rfl
@[simp] theorem symVLogSeq_apply (n : ℕ) :
    symVLogSeq n = if Odd n ∧ 3 ≤ n then symRLogSeq n else 0 := by rfl

private lemma symRLogSeq_eq_add (n : ℕ) :
    symRLogSeq n = symLogTwoExpSeq n + symULogSeq n + symVLogSeq n := by
  rcases n with _ | _ | _ | k
  · simp
  · simp [show ¬ Even 1 by decide]
  · simp [show Even 2 by decide, show ¬ Odd 2 by decide]
  · simp only [symLogTwoExpSeq_apply, show k + 3 ≠ 1 by omega, ↓reduceIte, zero_add,
      symULogSeq_apply, symVLogSeq_apply]
    rcases Nat.even_or_odd (k + 3) with he | ho
    · simp [he, Nat.not_odd_iff_even.mpr he]
    · simp [Nat.not_even_iff_odd.mpr ho, ho, show 3 ≤ k + 3 by omega]

/-- Formal power series $R_+(X) = \sum_{n\ge 0} r_n X^n$. -/
noncomputable def symRSeries : ZetaPoly⟦X⟧ := completeBellSeries symRLogSeq
theorem symRSeries_def : symRSeries = completeBellSeries symRLogSeq := by rfl
/-- Inverse formal power series $R_+^{-1}(X) = \sum_{n\ge 0} \bar r_n X^n$. -/
noncomputable def symRInvSeries : ZetaPoly⟦X⟧ := invOfUnit symRSeries 1
theorem symRInvSeries_def : symRInvSeries = invOfUnit symRSeries 1 := by rfl
/-- Coefficient $r_n$ of $R_+(X)$. -/
noncomputable def symRCoeff (n : ℕ) : ZetaPoly := symRSeries.coeff n
theorem symRCoeff_def : symRCoeff = fun n ↦ symRSeries.coeff n := by rfl
@[simp] theorem symRCoeff_apply (n : ℕ) : symRCoeff n = symRSeries.coeff n := by rfl
/-- Coefficient $\bar r_n$ of $R_+^{-1}(X)$. -/
noncomputable def symRInvCoeff (n : ℕ) : ZetaPoly := symRInvSeries.coeff n
theorem symRInvCoeff_def : symRInvCoeff = fun n ↦ symRInvSeries.coeff n := by rfl
@[simp] theorem symRInvCoeff_apply (n : ℕ) : symRInvCoeff n = symRInvSeries.coeff n := by rfl
/-- Formal power series $e^{X \log 2}$. -/
noncomputable def symExpLogTwoSeries : ZetaPoly⟦X⟧ := completeBellSeries symLogTwoExpSeq
theorem symExpLogTwoSeries_def : symExpLogTwoSeries = completeBellSeries symLogTwoExpSeq := by rfl
/-- Inverse formal power series $e^{-X \log 2}$. -/
noncomputable def symExpLogTwoInvSeries : ZetaPoly⟦X⟧ := invOfUnit symExpLogTwoSeries 1
theorem symExpLogTwoInvSeries_def : symExpLogTwoInvSeries = invOfUnit symExpLogTwoSeries 1 := by rfl
/-- Coefficient of $e^{X \log 2}$. -/
noncomputable def symExpLogTwoCoeff (n : ℕ) : ZetaPoly := symExpLogTwoSeries.coeff n
theorem symExpLogTwoCoeff_def : symExpLogTwoCoeff = fun n ↦ symExpLogTwoSeries.coeff n := by rfl
@[simp] theorem symExpLogTwoCoeff_apply (n : ℕ) :
    symExpLogTwoCoeff n = symExpLogTwoSeries.coeff n := by rfl
/-- Coefficient of $e^{-X \log 2}$. -/
noncomputable def symExpLogTwoInvCoeff (n : ℕ) : ZetaPoly := symExpLogTwoInvSeries.coeff n
theorem symExpLogTwoInvCoeff_def :
    symExpLogTwoInvCoeff = fun n ↦ symExpLogTwoInvSeries.coeff n := by rfl
@[simp] theorem symExpLogTwoInvCoeff_apply (n : ℕ) :
    symExpLogTwoInvCoeff n = symExpLogTwoInvSeries.coeff n := by rfl
/-- Formal even-zeta factor series $U(X)$. -/
noncomputable def symUSeries : ZetaPoly⟦X⟧ := completeBellSeries symULogSeq
theorem symUSeries_def : symUSeries = completeBellSeries symULogSeq := by rfl
/-- Inverse formal even-zeta factor series $U^{-1}(X)$. -/
noncomputable def symUInvSeries : ZetaPoly⟦X⟧ := invOfUnit symUSeries 1
theorem symUInvSeries_def : symUInvSeries = invOfUnit symUSeries 1 := by rfl
/-- Coefficient $u_n$ of $U(X)$. -/
noncomputable def symUCoeff (n : ℕ) : ZetaPoly := symUSeries.coeff n
theorem symUCoeff_def : symUCoeff = fun n ↦ symUSeries.coeff n := by rfl
@[simp] theorem symUCoeff_apply (n : ℕ) : symUCoeff n = symUSeries.coeff n := by rfl
/-- Coefficient $\bar u_n$ of $U^{-1}(X)$. -/
noncomputable def symUInvCoeff (n : ℕ) : ZetaPoly := symUInvSeries.coeff n
theorem symUInvCoeff_def : symUInvCoeff = fun n ↦ symUInvSeries.coeff n := by rfl
@[simp] theorem symUInvCoeff_apply (n : ℕ) : symUInvCoeff n = symUInvSeries.coeff n := by rfl
/-- Formal odd-zeta factor series $V(X)$. -/
noncomputable def symVSeries : ZetaPoly⟦X⟧ := completeBellSeries symVLogSeq
theorem symVSeries_def : symVSeries = completeBellSeries symVLogSeq := by rfl
/-- Inverse formal odd-zeta factor series $V^{-1}(X)$. -/
noncomputable def symVInvSeries : ZetaPoly⟦X⟧ := invOfUnit symVSeries 1
theorem symVInvSeries_def : symVInvSeries = invOfUnit symVSeries 1 := by rfl
/-- Coefficient $v_n$ of $V(X)$. -/
noncomputable def symVCoeff (n : ℕ) : ZetaPoly := symVSeries.coeff n
theorem symVCoeff_def : symVCoeff = fun n ↦ symVSeries.coeff n := by rfl
@[simp] theorem symVCoeff_apply (n : ℕ) : symVCoeff n = symVSeries.coeff n := by rfl
/-- Coefficient $\bar v_n$ of $V^{-1}(X)$. -/
noncomputable def symVInvCoeff (n : ℕ) : ZetaPoly := symVInvSeries.coeff n
theorem symVInvCoeff_def : symVInvCoeff = fun n ↦ symVInvSeries.coeff n := by rfl
@[simp] theorem symVInvCoeff_apply (n : ℕ) : symVInvCoeff n = symVInvSeries.coeff n := by rfl
/-- Formal $\pi$-free product $e^{X\log 2} V(X)$. -/
noncomputable def symExpVLogTwoSeries : ZetaPoly⟦X⟧ := symExpLogTwoSeries * symVSeries
theorem symExpVLogTwoSeries_def : symExpVLogTwoSeries = symExpLogTwoSeries * symVSeries := by rfl
/-- Inverse formal $\pi$-free product $e^{-X\log 2} V^{-1}(X)$. -/
noncomputable def symExpVLogTwoInvSeries : ZetaPoly⟦X⟧ := symExpLogTwoInvSeries * symVInvSeries
theorem symExpVLogTwoInvSeries_def :
    symExpVLogTwoInvSeries = symExpLogTwoInvSeries * symVInvSeries := by rfl
/-- Coefficient of $e^{X\log 2} V(X)$. -/
noncomputable def symExpVLogTwoCoeff (n : ℕ) : ZetaPoly := symExpVLogTwoSeries.coeff n
theorem symExpVLogTwoCoeff_def :
    symExpVLogTwoCoeff = fun n ↦ symExpVLogTwoSeries.coeff n := by rfl
@[simp] theorem symExpVLogTwoCoeff_apply (n : ℕ) :
    symExpVLogTwoCoeff n = symExpVLogTwoSeries.coeff n := by rfl
/-- Coefficient of $e^{-X\log 2} V^{-1}(X)$. -/
noncomputable def symExpVLogTwoInvCoeff (n : ℕ) : ZetaPoly := symExpVLogTwoInvSeries.coeff n
theorem symExpVLogTwoInvCoeff_def :
    symExpVLogTwoInvCoeff = fun n ↦ symExpVLogTwoInvSeries.coeff n := by rfl
@[simp] theorem symExpVLogTwoInvCoeff_apply (n : ℕ) :
    symExpVLogTwoInvCoeff n = symExpVLogTwoInvSeries.coeff n := by rfl

private lemma subst_exp_add {A : Type*} [CommRing A] [Algebra ℚ A] {g₁ g₂ : A⟦X⟧}
    (hg₁ : PowerSeries.constantCoeff g₁ = 0) (hg₂ : PowerSeries.constantCoeff g₂ = 0) :
    (PowerSeries.exp A).subst (g₁ + g₂) =
      (PowerSeries.exp A).subst g₁ * (PowerSeries.exp A).subst g₂ := by
  have h12 : PowerSeries.constantCoeff (g₁ + g₂) = 0 := by rw [map_add, hg₁, hg₂, add_zero]
  have hc1 := PowerSeries.constantCoeff_subst_exp hg₁
  have hc2 := PowerSeries.constantCoeff_subst_exp hg₂
  rw [← PowerSeries.logOf_inj (PowerSeries.constantCoeff_subst_exp h12)
      (by rw [map_mul, hc1, hc2, mul_one]),
    PowerSeries.logOf_subst_exp h12, PowerSeries.logOf_mul hc1 hc2,
    PowerSeries.logOf_subst_exp hg₁, PowerSeries.logOf_subst_exp hg₂]

private lemma expGenSeries_neg {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    expGenSeries (-x) = -expGenSeries x := by ext n; cases n <;> simp [mul_neg]

private lemma completeBellSeries_add {R : Type*} [CommRing R] [Algebra ℚ R] (x y : ℕ → R) :
    completeBellSeries (x + y) = completeBellSeries x * completeBellSeries y := by
  have hxy : expGenSeries (x + y) = expGenSeries x + expGenSeries y := by
    ext n; cases n <;> simp [mul_add]
  rw [← PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries,
    ← PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries,
    ← PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries, hxy,
    subst_exp_add (PowerSeries.constantCoeff_expGenSeries x)
      (PowerSeries.constantCoeff_expGenSeries y)]

private lemma invOfUnit_completeBellSeries {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    invOfUnit (completeBellSeries x) 1 = completeBellSeries (-x) := by
  have hprod : completeBellSeries x * completeBellSeries (-x) = 1 := by
    rw [← completeBellSeries_add, add_neg_cancel,
      ← PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries,
      show expGenSeries (0 : ℕ → R) = 0 by ext n; cases n <;> simp,
      PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp]; simp
  rw [← mul_one (invOfUnit (completeBellSeries x) 1), ← hprod, ← mul_assoc,
    PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]

/-- Complete Bell polynomial formula `\eqref{coefsn}` for $r_n$. -/
theorem symRCoeff_eq_completeBellPoly (n : ℕ) :
    symRCoeff n = (n.factorial : ℚ)⁻¹ • completeBellPoly n symRLogSeq := by
  rw [symRCoeff_apply, symRSeries_def, PowerSeries.coeff_completeBellSeries, Algebra.smul_def]
/-- Formal factorization $R_+(X) = e^{X\log 2} U(X) V(X)$. -/
theorem symRSeries_eq_mul : symRSeries = symExpLogTwoSeries * symUSeries * symVSeries := by
  rw [symRSeries_def, symExpLogTwoSeries_def, symUSeries_def, symVSeries_def,
    show symRLogSeq = symLogTwoExpSeq + symULogSeq + symVLogSeq from funext symRLogSeq_eq_add,
    completeBellSeries_add, completeBellSeries_add]
theorem symRInvSeries_eq_completeBellSeries :
    symRInvSeries = completeBellSeries (-symRLogSeq) := invOfUnit_completeBellSeries symRLogSeq
theorem symUInvSeries_eq_completeBellSeries :
    symUInvSeries = completeBellSeries (-symULogSeq) := invOfUnit_completeBellSeries symULogSeq
theorem symVInvSeries_eq_completeBellSeries :
    symVInvSeries = completeBellSeries (-symVLogSeq) := invOfUnit_completeBellSeries symVLogSeq
theorem symExpLogTwoInvSeries_eq_completeBellSeries :
    symExpLogTwoInvSeries = completeBellSeries (-symLogTwoExpSeq) :=
  invOfUnit_completeBellSeries symLogTwoExpSeq
theorem symExpVLogTwoSeries_eq_completeBellSeries :
    symExpVLogTwoSeries = completeBellSeries (symLogTwoExpSeq + symVLogSeq) := by
  rw [symExpVLogTwoSeries_def, symExpLogTwoSeries_def, symVSeries_def, completeBellSeries_add]
theorem symExpVLogTwoInvSeries_eq_completeBellSeries :
    symExpVLogTwoInvSeries = completeBellSeries (-(symLogTwoExpSeq + symVLogSeq)) := by
  rw [symExpVLogTwoInvSeries_def, symExpLogTwoInvSeries_eq_completeBellSeries,
    symVInvSeries_eq_completeBellSeries, ← completeBellSeries_add, neg_add]
theorem symRSeries_mul_symRInvSeries : symRSeries * symRInvSeries = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by simp [symRSeries_def])
theorem symUSeries_mul_symUInvSeries : symUSeries * symUInvSeries = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by simp [symUSeries_def])
theorem symVSeries_mul_symVInvSeries : symVSeries * symVInvSeries = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by simp [symVSeries_def])
theorem symExpLogTwoSeries_mul_symExpLogTwoInvSeries :
    symExpLogTwoSeries * symExpLogTwoInvSeries = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by simp [symExpLogTwoSeries_def])
theorem symExpVLogTwoSeries_mul_symExpVLogTwoInvSeries :
    symExpVLogTwoSeries * symExpVLogTwoInvSeries = 1 := by
  rw [symExpVLogTwoSeries_def, symExpVLogTwoInvSeries_def,
    show symExpLogTwoSeries * symVSeries * (symExpLogTwoInvSeries * symVInvSeries) =
      (symExpLogTwoSeries * symExpLogTwoInvSeries) * (symVSeries * symVInvSeries) by ring,
    symExpLogTwoSeries_mul_symExpLogTwoInvSeries, symVSeries_mul_symVInvSeries, mul_one]

private lemma isWeightedHomogeneous_sum {σ R : Type*} [CommRing R] {w : σ → ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) {m : ℕ}
    (hf : ∀ i ∈ s, IsWeightedHomogeneous w (f i) m) :
    IsWeightedHomogeneous w (∑ i ∈ s, f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isWeightedHomogeneous_zero R w m
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- General uniform transcendentality of complete exponential Bell polynomials. -/
theorem isWeightedHomogeneous_completeBellPoly_of_isWeightedHomogeneous
    {σ R : Type*} [CommRing R] [Algebra ℚ R] {w : σ → ℕ} {x : ℕ → MvPolynomial σ R}
    (hx : ∀ m, 1 ≤ m → IsWeightedHomogeneous w (x m) m) (n : ℕ) :
    IsWeightedHomogeneous w (completeBellPoly n x) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simpa [Combinatorics.completeBellPoly_zero] using MvPolynomial.isWeightedHomogeneous_one R w
    | succ m =>
      rw [Combinatorics.completeBellPoly_succ_eq_sum_choose]
      refine isWeightedHomogeneous_sum _ _ fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hterm := (hx (j + 1) (Nat.succ_pos j)).mul (ih (m - j) (by omega))
      rw [show j + 1 + (m - j) = m + 1 by omega] at hterm
      rw [mul_assoc, show (m.choose j : MvPolynomial σ R) = MvPolynomial.C (m.choose j : R) by simp]
      exact hterm.C_mul _

private lemma isWh_bell {x : ℕ → ZetaPoly} (hx : ∀ m, IsWeightedHomogeneous zetaWeight (x m) m)
    (n : ℕ) : IsWeightedHomogeneous zetaWeight ((completeBellSeries x).coeff n) n := by
  rw [PowerSeries.coeff_completeBellSeries, MvPolynomial.algebraMap_eq]
  exact (isWeightedHomogeneous_completeBellPoly_of_isWeightedHomogeneous (fun m _ ↦ hx m) n).C_mul _
private lemma isWh_bell_neg {x : ℕ → ZetaPoly} (hx : ∀ m, IsWeightedHomogeneous zetaWeight (x m) m)
    (n : ℕ) : IsWeightedHomogeneous zetaWeight ((completeBellSeries (-x)).coeff n) n :=
  isWh_bell (fun m ↦ (hx m).neg) n
private lemma isWh_R (m : ℕ) : IsWeightedHomogeneous zetaWeight (symRLogSeq m) m := by
  cases m with
  | zero => simpa using MvPolynomial.isWeightedHomogeneous_zero ℚ zetaWeight 0
  | succ k =>
    rw [symRLogSeq_succ, MvPolynomial.algebraMap_eq]
    exact (isWeightedHomogeneous_symEta (k + 1)).C_mul _
private lemma isWh_log2 (m : ℕ) : IsWeightedHomogeneous zetaWeight (symLogTwoExpSeq m) m := by
  rcases eq_or_ne m 1 with rfl | hm1
  · simp [isWeightedHomogeneous_symLogTwo]
  · simp [hm1, MvPolynomial.isWeightedHomogeneous_zero]
private lemma isWh_ite (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
    IsWeightedHomogeneous zetaWeight (if P m then symRLogSeq m else 0) m := by
  split_ifs
  · exact isWh_R m
  · exact MvPolynomial.isWeightedHomogeneous_zero ℚ zetaWeight m

theorem isWeightedHomogeneous_symRCoeff (n : ℕ) :
    IsWeightedHomogeneous zetaWeight (symRCoeff n) n := isWh_bell isWh_R n
theorem isWeightedHomogeneous_symRInvCoeff (n : ℕ) :
    IsWeightedHomogeneous zetaWeight (symRInvCoeff n) n := by
  rw [symRInvCoeff_apply, symRInvSeries_eq_completeBellSeries]; exact isWh_bell_neg isWh_R n
theorem isWeightedHomogeneous_symUCoeff (n : ℕ) :
    IsWeightedHomogeneous zetaWeight (symUCoeff n) n := isWh_bell (isWh_ite Even) n
theorem isWeightedHomogeneous_symUInvCoeff (n : ℕ) :
    IsWeightedHomogeneous zetaWeight (symUInvCoeff n) n := by
  rw [symUInvCoeff_apply, symUInvSeries_eq_completeBellSeries]
  exact isWh_bell_neg (isWh_ite Even) n
theorem isWeightedHomogeneous_symVCoeff (n : ℕ) :
    IsWeightedHomogeneous zetaWeight (symVCoeff n) n :=
  isWh_bell (isWh_ite (fun m ↦ Odd m ∧ 3 ≤ m)) n
theorem isWeightedHomogeneous_symVInvCoeff (n : ℕ) :
    IsWeightedHomogeneous zetaWeight (symVInvCoeff n) n := by
  rw [symVInvCoeff_apply, symVInvSeries_eq_completeBellSeries]
  exact isWh_bell_neg (isWh_ite (fun k ↦ Odd k ∧ 3 ≤ k)) n
theorem isWeightedHomogeneous_symExpLogTwoCoeff (n : ℕ) :
    IsWeightedHomogeneous zetaWeight (symExpLogTwoCoeff n) n := isWh_bell isWh_log2 n
theorem isWeightedHomogeneous_symExpLogTwoInvCoeff (n : ℕ) :
    IsWeightedHomogeneous zetaWeight (symExpLogTwoInvCoeff n) n := by
  rw [symExpLogTwoInvCoeff_apply, symExpLogTwoInvSeries_eq_completeBellSeries]
  exact isWh_bell_neg isWh_log2 n
theorem isWeightedHomogeneous_symExpVLogTwoCoeff (n : ℕ) :
    IsWeightedHomogeneous zetaWeight (symExpVLogTwoCoeff n) n := by
  rw [symExpVLogTwoCoeff_apply, symExpVLogTwoSeries_eq_completeBellSeries]
  exact isWh_bell (fun m ↦ (isWh_log2 m).add (isWh_ite (fun k ↦ Odd k ∧ 3 ≤ k) m)) n
theorem isWeightedHomogeneous_symExpVLogTwoInvCoeff (n : ℕ) :
    IsWeightedHomogeneous zetaWeight (symExpVLogTwoInvCoeff n) n := by
  rw [symExpVLogTwoInvCoeff_apply, symExpVLogTwoInvSeries_eq_completeBellSeries]
  exact isWh_bell_neg (fun m ↦ (isWh_log2 m).add (isWh_ite (fun k ↦ Odd k ∧ 3 ≤ k) m)) n

private lemma completeBellPoly_odd_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R] {x : ℕ → R}
    (hx : ∀ m, Odd m → x m = 0) (n : ℕ) (hn : Odd n) : completeBellPoly n x = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact absurd hn (by decide)
    | succ m =>
      rw [Combinatorics.completeBellPoly_succ_eq_sum_choose]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases Nat.even_or_odd (j + 1) with ⟨b, _⟩ | ho
      · obtain ⟨a, _⟩ := hn; rw [ih (m - j) (by omega) ⟨a - b, by omega⟩, mul_zero]
      · rw [hx (j + 1) ho, mul_zero, zero_mul]

theorem symUCoeff_odd (k : ℕ) : symUCoeff (2 * k + 1) = 0 := by
  rw [symUCoeff_apply, symUSeries_def, PowerSeries.coeff_completeBellSeries,
    completeBellPoly_odd_eq_zero (fun m hm ↦ by simp [Nat.not_even_iff_odd.mpr hm]) _ ⟨k, rfl⟩,
    mul_zero]
theorem symUInvCoeff_odd (k : ℕ) : symUInvCoeff (2 * k + 1) = 0 := by
  rw [symUInvCoeff_apply, symUInvSeries_eq_completeBellSeries, PowerSeries.coeff_completeBellSeries,
    completeBellPoly_odd_eq_zero (fun m hm ↦ by simp [Nat.not_even_iff_odd.mpr hm]) _ ⟨k, rfl⟩,
    mul_zero]

private lemma degZero_bell (v : ZetaVar) {x : ℕ → ZetaPoly}
    (hx : ∀ m, 1 ≤ m → MvPolynomial.degreeOf v (x m) = 0) (n : ℕ) :
    MvPolynomial.degreeOf v ((completeBellSeries x).coeff n) = 0 := by
  have hpoly (k : ℕ) : MvPolynomial.degreeOf v (completeBellPoly k x) = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simp [Combinatorics.completeBellPoly_zero]
      | succ m =>
        rw [Combinatorics.completeBellPoly_succ_eq_sum_choose]
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le _ _ _).trans
          (Finset.sup_le fun j hj ↦ ?_))
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 := MvPolynomial.degreeOf_mul_le v
          ((m.choose j : ZetaPoly) * x (j + 1)) (completeBellPoly (m - j) x)
        have h2 := MvPolynomial.degreeOf_C_mul_le (x (j + 1)) v (m.choose j : ℚ)
        rw [← MvPolynomial.algebraMap_eq, show (algebraMap ℚ ZetaPoly) (m.choose j : ℚ) =
          (m.choose j : ZetaPoly) by simp] at h2
        rw [Nat.eq_zero_of_le_zero (h2.trans_eq (hx (j + 1) (Nat.succ_pos j))),
          ih (m - j) (by omega), zero_add] at h1; exact h1
  rw [PowerSeries.coeff_completeBellSeries, MvPolynomial.algebraMap_eq]
  exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_C_mul_le _ v _).trans_eq (hpoly n))

private lemma log2Free_bell {x : ℕ → ZetaPoly} (hx : ∀ m, IsLogTwoFree (x m)) (n : ℕ) :
    IsLogTwoFree ((completeBellSeries x).coeff n) :=
  (isLogTwoFree_def _).mpr (degZero_bell .logTwo (fun m _ ↦ (isLogTwoFree_def _).mp (hx m)) n)
private lemma piFree_bell {x : ℕ → ZetaPoly} (hx : ∀ m, IsPiFree (x m)) (n : ℕ) :
    IsPiFree ((completeBellSeries x).coeff n) :=
  (isPiFree_def _).mpr (degZero_bell .piSq (fun m _ ↦ (isPiFree_def _).mp (hx m)) n)
private lemma log2Free_R_ne1 {m : ℕ} (hm : m ≠ 1) : IsLogTwoFree (symRLogSeq m) := by
  cases m with
  | zero => simp
  | succ k =>
    rw [symRLogSeq_succ, MvPolynomial.algebraMap_eq]
    exact (isLogTwoFree_C _).mul (isLogTwoFree_symEta_of_ne_one hm)
private lemma log2Free_U (m : ℕ) : IsLogTwoFree (symULogSeq m) := by
  rw [symULogSeq_apply]; split_ifs with he
  · exact log2Free_R_ne1 fun h1 ↦ by subst h1; exact absurd he (by decide)
  · exact isLogTwoFree_zero
private lemma log2Free_V (m : ℕ) : IsLogTwoFree (symVLogSeq m) := by
  rw [symVLogSeq_apply]; split_ifs with hv
  · exact log2Free_R_ne1 (by omega)
  · exact isLogTwoFree_zero
private lemma piFree_V (m : ℕ) : IsPiFree (symVLogSeq m) := by
  rw [symVLogSeq_apply]; split_ifs with hv
  · obtain ⟨k, rfl⟩ := hv.1; rw [symRLogSeq_succ, MvPolynomial.algebraMap_eq]
    exact (isPiFree_C _).mul (isPiFree_symEta_odd k)
  · exact isPiFree_zero
private lemma piFree_log2 (m : ℕ) : IsPiFree (symLogTwoExpSeq m) := by
  rw [symLogTwoExpSeq_apply]; split_ifs <;> simp

theorem isLogTwoFree_symUCoeff (n : ℕ) : IsLogTwoFree (symUCoeff n) := log2Free_bell log2Free_U n
theorem isLogTwoFree_symUInvCoeff (n : ℕ) : IsLogTwoFree (symUInvCoeff n) := by
  rw [symUInvCoeff_apply, symUInvSeries_eq_completeBellSeries]
  exact log2Free_bell (fun m ↦ (log2Free_U m).neg) n
theorem piDeg_symUCoeff_le (n : ℕ) : piDeg (symUCoeff n) ≤ n :=
  piDeg_le_of_isWeightedHomogeneous (isWeightedHomogeneous_symUCoeff n)
theorem piDeg_symUInvCoeff_le (n : ℕ) : piDeg (symUInvCoeff n) ≤ n :=
  piDeg_le_of_isWeightedHomogeneous (isWeightedHomogeneous_symUInvCoeff n)
theorem isPureOddZeta_symVCoeff (n : ℕ) : IsPureOddZeta (symVCoeff n) :=
  (isPureOddZeta_def _).mpr ⟨piFree_bell piFree_V n, log2Free_bell log2Free_V n⟩
theorem isPureOddZeta_symVInvCoeff (n : ℕ) : IsPureOddZeta (symVInvCoeff n) := by
  rw [isPureOddZeta_def, symVInvCoeff_apply, symVInvSeries_eq_completeBellSeries]
  exact ⟨piFree_bell (fun m ↦ (piFree_V m).neg) n, log2Free_bell (fun m ↦ (log2Free_V m).neg) n⟩
theorem isPiFree_symExpVLogTwoCoeff (n : ℕ) : IsPiFree (symExpVLogTwoCoeff n) := by
  rw [symExpVLogTwoCoeff_apply, symExpVLogTwoSeries_eq_completeBellSeries]
  exact piFree_bell (fun m ↦ (piFree_log2 m).add (piFree_V m)) n
theorem isPiFree_symExpVLogTwoInvCoeff (n : ℕ) : IsPiFree (symExpVLogTwoInvCoeff n) := by
  rw [symExpVLogTwoInvCoeff_apply, symExpVLogTwoInvSeries_eq_completeBellSeries]
  exact piFree_bell (fun m ↦ ((piFree_log2 m).add (piFree_V m)).neg) n

/-- Ring homomorphism setting $\log 2 \mapsto 0$ while fixing $\pi^2$ and $\zeta(2k+3)$. -/
noncomputable def killLogTwo : ZetaPoly →+* ZetaPoly :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun v ↦
    match v with | .logTwo => 0 | .piSq => symPiSq | .oddZeta k => symOddZeta k
theorem killLogTwo_def : killLogTwo = MvPolynomial.eval₂Hom MvPolynomial.C fun v ↦
    match v with | .logTwo => 0 | .piSq => symPiSq | .oddZeta k => symOddZeta k := by rfl
theorem killLogTwo_apply (p : ZetaPoly) : killLogTwo p = MvPolynomial.eval₂ MvPolynomial.C
    (fun v ↦ match v with | .logTwo => 0 | .piSq => symPiSq | .oddZeta k => symOddZeta k) p := by
  rfl
@[simp] theorem killLogTwo_symLogTwo : killLogTwo symLogTwo = 0 := by
  rw [symLogTwo_def, killLogTwo_apply, MvPolynomial.eval₂_X]
@[simp] theorem killLogTwo_symPiSq : killLogTwo symPiSq = symPiSq := by
  nth_rw 1 [symPiSq_def]; rw [killLogTwo_apply, MvPolynomial.eval₂_X]
@[simp] theorem killLogTwo_symOddZeta (k : ℕ) : killLogTwo (symOddZeta k) = symOddZeta k := by
  nth_rw 1 [symOddZeta_def]; rw [killLogTwo_apply, MvPolynomial.eval₂_X]

theorem killLogTwo_eq_self_of_isLogTwoFree {p : ZetaPoly} (hp : IsLogTwoFree p) :
    killLogTwo p = p := by
  conv_lhs => rw [MvPolynomial.as_sum (p := p)]
  conv_rhs => rw [MvPolynomial.as_sum (p := p)]
  rw [map_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d .logTwo = 0 := Nat.eq_zero_of_le_zero ((MvPolynomial.le_degreeOf_of_mem_support
    .logTwo hd).trans (le_of_eq ((isLogTwoFree_def p).mp hp)))
  rw [MvPolynomial.monomial_eq, map_mul, show killLogTwo (MvPolynomial.C (p.coeff d)) =
      MvPolynomial.C (p.coeff d) by rw [killLogTwo_apply, MvPolynomial.eval₂_C],
    Finsupp.prod, map_prod]
  congr 1; refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hv_ne : v ≠ .logTwo := fun h ↦ by subst h; exact (Finsupp.mem_support_iff.mp hv) hd0
  rw [map_pow]; congr 1; cases v with
  | logTwo => exact absurd rfl hv_ne
  | piSq => rw [← symPiSq_def]; exact killLogTwo_symPiSq
  | oddZeta k => rw [← symOddZeta_def]; exact killLogTwo_symOddZeta k

theorem killLogTwo_symExpVLogTwoCoeff (n : ℕ) :
    killLogTwo (symExpVLogTwoCoeff n) = symVCoeff n := by
  rw [symExpVLogTwoCoeff_apply, symExpVLogTwoSeries_eq_completeBellSeries,
    ← PowerSeries.coeff_map, PowerSeries.map_completeBellSeries, symVCoeff_apply, symVSeries_def]
  congr 2; funext m; rw [Pi.add_apply, map_add, show killLogTwo (symLogTwoExpSeq m) = 0 by
      rw [symLogTwoExpSeq_apply]; split_ifs <;> simp,
    zero_add, killLogTwo_eq_self_of_isLogTwoFree (log2Free_V m)]

theorem killLogTwo_symExpVLogTwoInvCoeff (n : ℕ) :
    killLogTwo (symExpVLogTwoInvCoeff n) = symVInvCoeff n := by
  rw [symExpVLogTwoInvCoeff_apply, symExpVLogTwoInvSeries_eq_completeBellSeries,
    ← PowerSeries.coeff_map, PowerSeries.map_completeBellSeries,
    symVInvCoeff_apply, symVInvSeries_eq_completeBellSeries]
  congr 2; funext m; simp only [Pi.neg_apply, Pi.add_apply, map_neg, map_add,
    show killLogTwo (symLogTwoExpSeq m) = 0 by rw [symLogTwoExpSeq_apply]; split_ifs <;> simp,
    zero_add, killLogTwo_eq_self_of_isLogTwoFree (log2Free_V m)]

/-! ### 4. Analytic Convergence Bridge on the Open Unit Disk -/

private lemma pow_coeff_mul_summable_and_hasSum (F : ℂ⟦X⟧) (z : ℂ)
    (hz : Summable fun n : ℕ ↦ ‖F.coeff n * z ^ n‖) (k : ℕ) :
    Summable (fun m : ℕ ↦ ‖(F ^ k).coeff m * z ^ m‖) ∧
      HasSum (fun m : ℕ ↦ (F ^ k).coeff m * z ^ m) ((∑' n, F.coeff n * z ^ n) ^ k) ∧
      (∑' m : ℕ, ‖(F ^ k).coeff m * z ^ m‖) ≤ (∑' n : ℕ, ‖F.coeff n * z ^ n‖) ^ k := by
  set S : ℝ := ∑' n : ℕ, ‖F.coeff n * z ^ n‖
  induction k with
  | zero =>
    have hnorm0 : (fun m : ℕ ↦ ‖((1 : ℂ⟦X⟧).coeff m) * z ^ m‖) =
        fun m ↦ if m = 0 then (1 : ℝ) else 0 := by ext m; cases m <;> simp [PowerSeries.coeff_one]
    have hhs0 := hasSum_ite_eq 0 (1 : ℝ); rw [← hnorm0] at hhs0
    refine ⟨hhs0.summable, ?_, by rw [pow_zero, pow_zero, hhs0.tsum_eq]⟩
    rw [pow_zero]; exact (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun m ↦ by
      cases m <;> simp [PowerSeries.coeff_one]
  | succ k ih =>
    rcases ih with ⟨hnk, ih_sum, ih_le⟩
    have hcoeff (m : ℕ) : (F ^ (k + 1)).coeff m * z ^ m = ∑ j ∈ Finset.range (m + 1),
        ((F ^ k).coeff j * z ^ j) * (F.coeff (m - j) * z ^ (m - j)) := by
      rw [pow_succ, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (F ^ k).coeff i * F.coeff j),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show z ^ m = z ^ j * z ^ (m - j) by rw [← pow_add, Nat.add_sub_cancel' hjm]]; ring
    have hsn : Summable fun m : ℕ ↦ ‖(F ^ (k + 1)).coeff m * z ^ m‖ :=
      (summable_norm_sum_mul_range_of_summable_norm hnk hz).congr fun m ↦ by rw [hcoeff m]
    have hhas : HasSum (fun m : ℕ ↦ (F ^ (k + 1)).coeff m * z ^ m)
        ((∑' n, F.coeff n * z ^ n) ^ (k + 1)) := by
      have hp := hasSum_sum_range_mul_of_summable_norm hnk hz
      rw [ih_sum.tsum_eq, ← pow_succ] at hp; exact hp.congr_fun fun m ↦ hcoeff m
    have hfn : Summable fun j ↦ ‖‖(F ^ k).coeff j * z ^ j‖‖ :=
      hnk.congr fun j ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
    have hgn : Summable fun j ↦ ‖‖F.coeff j * z ^ j‖‖ :=
      hz.congr fun j ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
    have hle_pt (m : ℕ) : ‖(F ^ (k + 1)).coeff m * z ^ m‖ ≤ ∑ j ∈ Finset.range (m + 1),
        ‖(F ^ k).coeff j * z ^ j‖ * ‖F.coeff (m - j) * z ^ (m - j)‖ := by
      rw [hcoeff m]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)
    refine ⟨hsn, hhas, ?_⟩
    calc ∑' m, ‖(F ^ (k + 1)).coeff m * z ^ m‖
        ≤ ∑' m, ∑ j ∈ Finset.range (m + 1),
            ‖(F ^ k).coeff j * z ^ j‖ * ‖F.coeff (m - j) * z ^ (m - j)‖ :=
            Summable.tsum_le_tsum hle_pt hsn
              (summable_norm_sum_mul_range_of_summable_norm hfn hgn).of_norm
      _ = (∑' j, ‖(F ^ k).coeff j * z ^ j‖) * S :=
            (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfn hgn).symm
      _ ≤ S ^ k * S := mul_le_mul_of_nonneg_right ih_le (tsum_nonneg fun _ ↦ norm_nonneg _)
      _ = S ^ (k + 1) := (pow_succ S k).symm

private lemma summable_prod_bell_terms (F : ℂ⟦X⟧) (z : ℂ)
    (hz : Summable fun n : ℕ ↦ ‖F.coeff n * z ^ n‖) :
    Summable fun km : ℕ × ℕ ↦ ((km.1.factorial : ℂ))⁻¹ * (F ^ km.1).coeff km.2 * z ^ km.2 := by
  refine Summable.of_norm ?_; rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun k ↦ by simpa [mul_assoc, norm_mul, norm_inv, Complex.norm_natCast] using
    (pow_coeff_mul_summable_and_hasSum F z hz k).1.mul_left (k.factorial : ℝ)⁻¹, ?_⟩
  set S : ℝ := ∑' n, ‖F.coeff n * z ^ n‖
  refine (by simpa [div_eq_inv_mul, mul_comm] using Real.summable_pow_div_factorial S :
      Summable fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * S ^ k).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [show (fun m : ℕ ↦ ‖((k.factorial : ℂ))⁻¹ * (F ^ k).coeff m * z ^ m‖) =
    fun m ↦ (k.factorial : ℝ)⁻¹ * ‖(F ^ k).coeff m * z ^ m‖ from
      funext fun m ↦ by simp [mul_assoc, norm_inv], tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (pow_coeff_mul_summable_and_hasSum F z hz k).2.2 (by positivity)

private lemma hasSum_exp_completeBellSeries {c : ℕ → ℂ} (hc0 : c 0 = 0) {z : ℂ}
    (hz : Summable (fun n : ℕ ↦ ‖c n * z ^ n‖)) :
    HasSum (fun m : ℕ ↦
      ((completeBellSeries (fun n ↦ (n.factorial : ℂ) * c n)).coeff m) * z ^ m)
      (exp (∑' n : ℕ, c n * z ^ n)) := by
  let x : ℕ → ℂ := fun n ↦ (n.factorial : ℂ) * c n
  let F : ℂ⟦X⟧ := expGenSeries x
  have hFc : ∀ n, F.coeff n = c n := fun n ↦ by
    cases n with
    | zero => simp [F, PowerSeries.coeff_expGenSeries_zero, hc0]
    | succ n =>
      dsimp only [F]; rw [PowerSeries.coeff_expGenSeries_succ, map_inv₀, map_natCast]
      simp [x, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))]
  have hFz : Summable fun n : ℕ ↦ ‖F.coeff n * z ^ n‖ := by simpa [hFc] using hz
  have hT := summable_prod_bell_terms F z hFz
  have hrow (k : ℕ) : (∑' m : ℕ, ((k.factorial : ℂ))⁻¹ * (F ^ k).coeff m * z ^ m) =
      ((k.factorial : ℂ))⁻¹ * (∑' n, c n * z ^ n) ^ k := by
    simp only [mul_assoc, tsum_mul_left,
      (pow_coeff_mul_summable_and_hasSum F z hFz k).2.1.tsum_eq, hFc]
  have hexp_val : exp (∑' n : ℕ, c n * z ^ n) =
      ∑' k : ℕ, ∑' m : ℕ, ((k.factorial : ℂ))⁻¹ * (F ^ k).coeff m * z ^ m := by
    simp_rw [hrow, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact tsum_congr fun k ↦ by ring
  have hcol (m : ℕ) : (∑' k : ℕ, ((k.factorial : ℂ))⁻¹ * (F ^ k).coeff m * z ^ m) =
      ((completeBellSeries x).coeff m) * z ^ m := by
    have hzero (k : ℕ) (hk : m < k) : ((k.factorial : ℂ))⁻¹ * (F ^ k).coeff m * z ^ m = 0 := by
      have h1 := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow m k x
      simp only [PowerSeries.coeff_smul, smul_eq_mul, map_inv₀, map_natCast,
        Combinatorics.incompleteBellPoly_eq_zero_of_lt hk, mul_zero] at h1
      simp [F, (mul_eq_zero.mp h1).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))]
    rw [tsum_eq_sum (s := Finset.range (m + 1)) fun k hk ↦
        hzero k (Nat.lt_of_not_ge fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))),
      PowerSeries.coeff_completeBellSeries, map_inv₀, map_natCast,
      Combinatorics.completeBellPoly_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow m k x
    simp only [PowerSeries.coeff_smul, smul_eq_mul, map_inv₀, map_natCast] at h1; simp only [F, h1]
  have hT_unc : Summable (Function.uncurry fun k m : ℕ ↦
      ((k.factorial : ℂ))⁻¹ * (F ^ k).coeff m * z ^ m) := hT
  have hswap : HasSum (fun m : ℕ ↦ ∑' k : ℕ, ((k.factorial : ℂ))⁻¹ * (F ^ k).coeff m * z ^ m)
      (∑' k : ℕ, ∑' m : ℕ, ((k.factorial : ℂ))⁻¹ * (F ^ k).coeff m * z ^ m) := by
    rw [← hT_unc.tsum_comm]; exact hT.prod_symm.prod.hasSum
  rw [← hexp_val] at hswap; exact hswap.congr_fun fun m ↦ (hcol m).symm

private lemma hasSum_zetaEval_completeBellSeries {y : ℕ → ZetaPoly} {c : ℕ → ℂ}
    (hc0 : c 0 = 0) (hyc : ∀ n : ℕ, 1 ≤ n → (zetaEval ((expGenSeries y).coeff n) : ℂ) = c n)
    {z : ℂ} (hz : Summable (fun n : ℕ ↦ ‖c n * z ^ n‖)) :
    HasSum (fun m : ℕ ↦ (zetaEval ((completeBellSeries y).coeff m) : ℂ) * z ^ m)
      (exp (∑' n : ℕ, c n * z ^ n)) := by
  let φ : ZetaPoly →+* ℂ := Complex.ofRealHom.comp zetaEval
  have hseq (n : ℕ) (hn : 1 ≤ n) : φ (y n) = (n.factorial : ℂ) * c n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hyn := hyc (k + 1) hn
    rw [PowerSeries.coeff_expGenSeries_succ, map_mul, zetaEval_algebraMap,
      Complex.ofReal_mul, Complex.ofReal_ratCast, Rat.cast_inv, Rat.cast_natCast] at hyn
    have hfn : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc φ (y (k + 1)) = ((k + 1).factorial : ℂ) *
          (((k + 1).factorial : ℂ)⁻¹ * φ (y (k + 1))) := by field_simp [hfn]
      _ = ((k + 1).factorial : ℂ) * c (k + 1) := by
          simpa [φ] using congrArg (((k + 1).factorial : ℂ) * ·) hyn
  refine (hasSum_exp_completeBellSeries hc0 hz).congr_fun fun m ↦ ?_
  congr 1; rw [← show φ ((completeBellSeries y).coeff m) =
      (zetaEval ((completeBellSeries y).coeff m) : ℂ) from rfl,
    ← PowerSeries.coeff_map, PowerSeries.map_completeBellSeries,
    PowerSeries.coeff_completeBellSeries, PowerSeries.coeff_completeBellSeries]
  congr 1; exact Combinatorics.completeBellPoly_congr fun k hk _ ↦ hseq k hk

private lemma zetaEval_expGenSeries_symRLogSeq {n : ℕ} (hn : 1 ≤ n) :
    (zetaEval ((expGenSeries symRLogSeq).coeff n) : ℂ) = dirichletEta n / n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hη : (zetaEval (symEta (k + 1)) : ℂ) = dirichletEta ((k + 1 : ℕ) : ℂ) := by
    rw [zetaEval_symEta hn]
    exact Complex.ext rfl (by simpa using (dirichletEta_nat_im_eq_zero (k + 1)).symm)
  rw [PowerSeries.coeff_expGenSeries_succ, symRLogSeq_succ, ← mul_assoc, ← map_mul,
    map_mul, zetaEval_algebraMap]; push_cast; rw [hη, Nat.factorial_succ]
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  push_cast; field_simp [hfk, hk1]

private lemma summable_eta_div_of_le {z : ℂ} (hz : ‖z‖ < 1) {c : ℕ → ℂ}
    (hc0 : c 0 = 0) (hc : ∀ n, 1 ≤ n → c n = 0 ∨ c n = dirichletEta n / n) :
    Summable fun n : ℕ ↦ ‖c n * z ^ n‖ := by
  refine (summable_eta_div_mul_pow hz).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hc0]
  · simp only [hn0, ↓reduceIte]; rcases hc n (Nat.pos_of_ne_zero hn0) with h0 | hval
    · rw [h0, zero_mul, norm_zero]; exact norm_nonneg _
    · rw [hval]

private lemma tsum_eta_div_mul_pow_eq {p : ℂ} (hp : ‖p‖ < 1) :
    exp (∑' n : ℕ, (if n = 0 then (0 : ℂ) else dirichletEta n / n) * (I * p) ^ n) =
      whRegularPlus p := by
  set z : ℂ := I * p
  have hz : ‖z‖ < 1 := by simpa [z, norm_mul, Complex.norm_I, one_mul] using hp
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else dirichletEta n / n
  have hs : Summable fun n : ℕ ↦ c n * z ^ n := (summable_eta_div_mul_pow hz).of_norm
  have hs1 : Summable fun n : ℕ ↦ c (n + 1) * z ^ (n + 1) := hs.comp_injective Nat.succ_injective
  have hs2 : Summable fun m : ℕ ↦ c (m + 2) * z ^ (m + 2) := hs1.comp_injective Nat.succ_injective
  have hsplit1 : (∑' n : ℕ, c n * z ^ n) = z * Real.log 2 + ∑' m : ℕ, c (m + 2) * z ^ (m + 2) := by
    rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
    simp only [show c 0 = 0 by simp [c], pow_zero, mul_one, zero_add,
      show c 1 = Real.log 2 by simp [c, dirichletEta_one], pow_one, mul_comm (Real.log 2 : ℂ) z]
  have hsplit2 : (∑' m : ℕ, c (m + 2) * z ^ (m + 2)) =
      (∑' l : ℕ, z ^ (2 * l + 2) / (2 * l + 2) * dirichletEta (2 * l + 2)) +
      (∑' l : ℕ, z ^ (2 * l + 3) / (2 * l + 3) * dirichletEta (2 * l + 3)) := by
    rw [tsum_even_add_odd_of_summable hs2]; congr 1
    · exact tsum_congr fun l ↦ by
        simp only [c, show 2 * l + 2 ≠ 0 by omega, ↓reduceIte]; push_cast; ring
    · exact tsum_congr fun l ↦ by
        simp only [c, show 2 * l + 1 + 2 ≠ 0 by omega, ↓reduceIte]
        rw [show 2 * l + 1 + 2 = 2 * l + 3 by omega]; push_cast; ring
  rw [hsplit1, hsplit2, Complex.exp_add, Complex.exp_add,
    show z * Real.log 2 = I * p * Real.log 2 by rfl, ← whEvenFactor_apply p,
    ← whOddFactor_apply p, ← mul_assoc, ← whRegularPlus_eq_exp_mul_whEvenFactor_mul_whOddFactor hp]

/-- Unit-disk power series convergence of $U(p) = \sum_{n=0}^\infty u_n (ip)^n$. -/
theorem hasSum_zetaEval_symUCoeff (p : ℂ) (hp : ‖p‖ < 1) :
    HasSum (fun n ↦ (zetaEval (symUCoeff n) : ℂ) * (I * p) ^ n) (whEvenFactor p) := by
  set z : ℂ := I * p
  have hz : ‖z‖ < 1 := by simpa [z, norm_mul, Complex.norm_I, one_mul] using hp
  let c : ℕ → ℂ := fun n ↦ if Even n ∧ 2 ≤ n then dirichletEta n / n else 0
  have hnorm : Summable fun n : ℕ ↦ ‖c n * z ^ n‖ :=
    summable_eta_div_of_le hz (by simp [c]) fun n _ ↦ by dsimp [c]; split_ifs <;> simp
  have hyc (n : ℕ) (hn : 1 ≤ n) : (zetaEval ((expGenSeries symULogSeq).coeff n) : ℂ) = c n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [PowerSeries.coeff_expGenSeries_succ, symULogSeq_apply]
    rcases Nat.even_or_odd (k + 1) with he | ho
    · have hk2 : 2 ≤ k + 1 := by
        rcases eq_or_ne k 0 with rfl | _
        · exact absurd he (by decide)
        · omega
      simp only [he, ↓reduceIte, c, hk2, and_self]
      simpa [PowerSeries.coeff_expGenSeries_succ] using zetaEval_expGenSeries_symRLogSeq hn
    · simp [Nat.not_even_iff_odd.mpr ho, c]
  have htsum : (∑' n : ℕ, c n * z ^ n) =
      ∑' l : ℕ, z ^ (2 * l + 2) / (2 * l + 2) * dirichletEta (2 * l + 2) := by
    have hs := hnorm.of_norm; rw [tsum_even_add_odd_of_summable hs]
    have hodd : (∑' l : ℕ, c (2 * l + 1) * z ^ (2 * l + 1)) = 0 := by
      simp [c, show ∀ l : ℕ, ¬ Even (2 * l + 1) by intro l ⟨k, hk⟩; omega]
    have hs_even : Summable fun l : ℕ ↦ c (2 * l) * z ^ (2 * l) :=
      hs.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)
    rw [hodd, add_zero, hs_even.tsum_eq_zero_add]
    simp only [mul_zero, show c 0 = 0 by simp [c], pow_zero, mul_one, zero_add]
    refine tsum_congr fun l ↦ ?_
    simp only [c, show Even (2 * (l + 1)) ∧ 2 ≤ 2 * (l + 1) from ⟨even_two_mul _, by omega⟩,
      and_self, ↓reduceIte]
    rw [show 2 * (l + 1) = 2 * l + 2 by omega]; push_cast; ring
  have hmain := hasSum_zetaEval_completeBellSeries (by simp [c]) hyc hnorm
  rw [htsum, ← whEvenFactor_apply p] at hmain
  exact hmain.congr_fun fun n ↦ by simp only [symUCoeff_apply, symUSeries_def]

/-- Unit-disk power series convergence of $V(p) = \sum_{n=0}^\infty v_n (ip)^n$. -/
theorem hasSum_zetaEval_symVCoeff (p : ℂ) (hp : ‖p‖ < 1) :
    HasSum (fun n ↦ (zetaEval (symVCoeff n) : ℂ) * (I * p) ^ n) (whOddFactor p) := by
  set z : ℂ := I * p
  have hz : ‖z‖ < 1 := by simpa [z, norm_mul, Complex.norm_I, one_mul] using hp
  let c : ℕ → ℂ := fun n ↦ if Odd n ∧ 3 ≤ n then dirichletEta n / n else 0
  have hnorm : Summable fun n : ℕ ↦ ‖c n * z ^ n‖ :=
    summable_eta_div_of_le hz (by simp [c]) fun n _ ↦ by dsimp [c]; split_ifs <;> simp
  have hyc (n : ℕ) (hn : 1 ≤ n) : (zetaEval ((expGenSeries symVLogSeq).coeff n) : ℂ) = c n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [PowerSeries.coeff_expGenSeries_succ, symVLogSeq_apply]; split_ifs with hv
    · simp only [c, hv, and_self, ↓reduceIte]
      simpa [PowerSeries.coeff_expGenSeries_succ] using zetaEval_expGenSeries_symRLogSeq hn
    · simp only [c, hv, ↓reduceIte, mul_zero, map_zero, Complex.ofReal_zero]
  have htsum : (∑' n : ℕ, c n * z ^ n) =
      ∑' l : ℕ, z ^ (2 * l + 3) / (2 * l + 3) * dirichletEta (2 * l + 3) := by
    have hs := hnorm.of_norm; rw [tsum_even_add_odd_of_summable hs]
    have heven : (∑' l : ℕ, c (2 * l) * z ^ (2 * l)) = 0 := by
      simp [c, show ∀ l : ℕ, ¬ Odd (2 * l) from fun l ↦ Nat.not_odd_iff_even.mpr (even_two_mul l)]
    have hs_odd : Summable fun l : ℕ ↦ c (2 * l + 1) * z ^ (2 * l + 1) :=
      hs.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)
    rw [heven, zero_add, hs_odd.tsum_eq_zero_add]
    simp only [mul_zero, zero_mul, zero_add, show c 1 = 0 by simp [c]]
    refine tsum_congr fun l ↦ ?_
    simp only [c, show Odd (2 * (l + 1) + 1) ∧ 3 ≤ 2 * (l + 1) + 1 from ⟨⟨l + 1, rfl⟩, by omega⟩,
      and_self, ↓reduceIte]
    rw [show 2 * (l + 1) + 1 = 2 * l + 3 by omega]; push_cast; ring
  have hmain := hasSum_zetaEval_completeBellSeries (by simp [c]) hyc hnorm
  rw [htsum, ← whOddFactor_apply p] at hmain
  exact hmain.congr_fun fun n ↦ by simp only [symVCoeff_apply, symVSeries_def]

/-- Unit-disk power series convergence of $R_+(p) = \sum_{n=0}^\infty r_n (ip)^n$. -/
theorem hasSum_zetaEval_symRCoeff (p : ℂ) (hp : ‖p‖ < 1) :
    HasSum (fun n ↦ (zetaEval (symRCoeff n) : ℂ) * (I * p) ^ n) (whRegularPlus p) := by
  have hz : ‖I * p‖ < 1 := by simpa [norm_mul, Complex.norm_I, one_mul] using hp
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else dirichletEta n / n
  have hyc (n : ℕ) (hn : 1 ≤ n) : (zetaEval ((expGenSeries symRLogSeq).coeff n) : ℂ) = c n := by
    simp [c, show n ≠ 0 by omega, zetaEval_expGenSeries_symRLogSeq hn]
  have hmain := hasSum_zetaEval_completeBellSeries (by simp [c]) hyc (summable_eta_div_mul_pow hz)
  rw [tsum_eta_div_mul_pow_eq hp] at hmain
  exact hmain.congr_fun fun n ↦ by simp only [symRCoeff_apply, symRSeries_def]

/-- Unit-disk power series convergence of $R_+^{-1}(p) = \sum_{n=0}^\infty \bar r_n (ip)^n$. -/
theorem hasSum_zetaEval_symRInvCoeff (p : ℂ) (hp : ‖p‖ < 1) :
    HasSum (fun n ↦ (zetaEval (symRInvCoeff n) : ℂ) * (I * p) ^ n) (whRegularPlus p)⁻¹ := by
  have hz : ‖I * p‖ < 1 := by simpa [norm_mul, Complex.norm_I, one_mul] using hp
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else -(dirichletEta n / n)
  have hyc (n : ℕ) (hn : 1 ≤ n) :
      (zetaEval ((expGenSeries (-symRLogSeq)).coeff n) : ℂ) = c n := by
    have hR := zetaEval_expGenSeries_symRLogSeq hn
    rw [expGenSeries_neg, map_neg, map_neg, Complex.ofReal_neg, hR]; simp [c, show n ≠ 0 by omega]
  have hnorm : Summable fun n : ℕ ↦ ‖c n * (I * p) ^ n‖ :=
    (summable_eta_div_mul_pow hz).congr fun n ↦ by by_cases hn0 : n = 0 <;> simp [c, hn0, neg_mul]
  have hexp_inv : exp (∑' n : ℕ, c n * (I * p) ^ n) = (whRegularPlus p)⁻¹ := by
    rw [show (fun n : ℕ ↦ c n * (I * p) ^ n) =
        fun n : ℕ ↦ -((if n = 0 then (0 : ℂ) else dirichletEta n / n) * (I * p) ^ n) from
      funext fun n ↦ by by_cases hn0 : n = 0 <;> simp [c, hn0, neg_mul],
      tsum_neg, Complex.exp_neg, tsum_eta_div_mul_pow_eq hp]
  have hmain := hasSum_zetaEval_completeBellSeries (by simp [c]) hyc hnorm
  rw [hexp_inv] at hmain
  exact hmain.congr_fun fun n ↦ by
    simp only [symRInvCoeff_apply, symRInvSeries_eq_completeBellSeries]

end Papers.arxiv_2606_09972
