module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2601_15259.PlasmaDispersion

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Asymptotic Expansions of the Plasma Dispersion Function

Half-plane, off-real-axis, and uniform horizontal-strip asymptotic expansions
$Z^+(\zeta) = -\zeta^{-1} - \zeta^{-3} + \mathcal{O}(\zeta^{-5})$ and
$Z(\zeta) = -\zeta^{-1} - \zeta^{-3} + \mathcal{O}(\zeta^{-5})$ for `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.norm_plasmaDispersionBranchPos_le_of_im_nonneg`,
  `Papers.arxiv_2601_15259.norm_plasmaDispersionBranchPos_add_inv_le_of_im_nonneg`,
  `Papers.arxiv_2601_15259.norm_plasmaDispersionBranchPos_add_inv_add_inv_cube_le_of_im_nonneg`:
  explicit upper-half-plane bounds for $Z^+$.
* `Papers.arxiv_2601_15259.norm_plasmaDispersion_le_of_im_ne_zero`,
  `Papers.arxiv_2601_15259.norm_plasmaDispersion_add_inv_le_of_im_ne_zero`,
  `Papers.arxiv_2601_15259.norm_plasmaDispersion_add_inv_add_inv_cube_le_of_im_ne_zero`,
  `Papers.arxiv_2601_15259.isBigO_plasmaDispersion_add_inv_add_inv_cube`:
  off-real-axis asymptotic expansion for $Z$.
* `Papers.arxiv_2601_15259.norm_plasmaDispersionBranchPos_le_of_strip`,
  `Papers.arxiv_2601_15259.norm_plasmaDispersionBranchPos_add_inv_le_of_strip`,
  `Papers.arxiv_2601_15259.norm_plasmaDispersionBranchPos_add_inv_add_inv_cube_le_of_strip`,
  `Papers.arxiv_2601_15259.isBigO_plasmaDispersionBranchPos_strip`:
  uniform horizontal-strip bounds and $\mathcal{O}(\zeta^{-5})$ expansion for $Z^+$.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 2.2
  (`\label{asymptoticsZ}`, lines 150--155) and Section 5.2 (Stokes line $\arg(\zeta) = -\pi/2$,
  lines 625--647).

## Formalization Notes

* None in this module.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2601_15259

private lemma re_I_mul_sub_half_sq_asymp (ζ : ℂ) (r : ℝ) :
    (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2).re = -ζ.im * r - r ^ 2 / 2 := by
  rw [Complex.sub_re, mul_assoc, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, mul_comm ζ (r : ℂ), Complex.im_ofReal_mul, ← Complex.ofReal_pow,
    Complex.div_ofNat_re, Complex.ofReal_re]; ring

private lemma ofReal_setIntegral_Ioi_asymp {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
    ((∫ r in Set.Ioi (0 : ℝ), f r : ℝ) : ℂ) = ∫ r in Set.Ioi (0 : ℝ), (f r : ℂ) :=
  (Complex.ofRealCLM.integral_comp_comm hf).symm

private lemma norm_pow_mul_cexp_dom_le (k : ℕ) (ζ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ) ^ k * Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)‖ ≤
      Real.exp (ζ.im ^ 2) * (r ^ (k : ℝ) * Real.exp (-(1 / 4 : ℝ) * r ^ 2)) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp,
    re_I_mul_sub_half_sq_asymp, ← Real.rpow_natCast r k, mul_comm (Real.exp (ζ.im ^ 2)), mul_assoc,
    ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [sq_nonneg (r / 2 - (-ζ.im))])) (Real.rpow_nonneg hr _)

private def momentIntegral (k : ℕ) (ζ : ℂ) : ℂ :=
  ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) ^ k * Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)

private lemma hasDerivAt_cexp_I_mul_sub_half_sq (ζ : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ζ * (s : ℂ) - (s : ℂ) ^ 2 / 2))
      ((Complex.I * ζ - (r : ℂ)) *
        Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)) r := by
  have ha : HasDerivAt (fun s : ℝ ↦ Complex.I * ζ * (s : ℂ)) (Complex.I * ζ) r := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (Complex.I * ζ)
  have hb : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2 / 2) (r : ℂ) r := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := r)).pow 2).div_const (2 : ℂ)).congr_deriv
      (by simp)
  simpa [Pi.sub_apply] using (ha.sub hb).cexp.congr_deriv (by simp [Pi.sub_apply]; ring)

private lemma tendsto_pow_mul_cexp_atTop (k : ℕ) (ζ : ℂ) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ k *
      Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have h0 : Tendsto (fun r : ℝ ↦ Real.exp (ζ.im ^ 2) *
      (r ^ (k : ℝ) * Real.exp (-(1 / 4 : ℝ) * r ^ 2))) atTop (𝓝 0) := by
    simpa using ((rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0 : ℝ) < 1 / 4)
      (k : ℝ)).trans_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num)))).const_mul _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦ norm_pow_mul_cexp_dom_le k ζ hr)

private lemma momentIntegral_zero_eq (ζ : ℂ) :
    Complex.I * ζ * momentIntegral 0 ζ = momentIntegral 1 ζ - 1 := by
  let f : ℝ → ℂ := fun r ↦ Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)
  have h0 := (integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq 0 ζ).const_mul (Complex.I * ζ)
  have h1 := integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq 1 ζ
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ ↦ hasDerivAt_cexp_I_mul_sub_half_sq ζ r)
    ((h0.sub h1).congr (Eventually.of_forall fun r ↦ by dsimp only [Pi.sub_apply, f]; ring))
    (by simpa [f] using tendsto_pow_mul_cexp_atTop 0 ζ)
  rw [show (fun r : ℝ ↦ (Complex.I * ζ - (r : ℂ)) * f r) = fun r : ℝ ↦ Complex.I * ζ *
      ((r : ℂ) ^ 0 * f r) - ((r : ℂ) ^ 1 * f r) from funext fun r ↦ by simp [f]; ring,
    integral_sub h0 h1, integral_const_mul] at hval
  simp only [Complex.ofReal_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero, Complex.exp_zero, zero_sub] at hval
  dsimp only [momentIntegral]; exact eq_sub_of_add_eq (by linear_combination hval)

private lemma momentIntegral_succ_eq (n : ℕ) (ζ : ℂ) :
    Complex.I * ζ * momentIntegral (n + 1) ζ =
      momentIntegral (n + 2) ζ - ((n + 1 : ℕ) : ℂ) * momentIntegral n ζ := by
  let f : ℝ → ℂ := fun r ↦ (r : ℂ) ^ (n + 1) *
    Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)
  let f' : ℝ → ℂ := fun r ↦ ((n + 1 : ℕ) : ℂ) * ((r : ℂ) ^ n *
      Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)) + Complex.I * ζ * f r -
      (r : ℂ) ^ (n + 2) * Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)
  have hn0 :=
    (integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq n ζ).const_mul ((n + 1 : ℕ) : ℂ)
  have hn1 :=
    (integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq (n + 1) ζ).const_mul (Complex.I * ζ)
  have hn2 := integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq (n + 2) ζ
  have h01 : IntegrableOn (fun r : ℝ ↦ ((n + 1 : ℕ) : ℂ) * ((r : ℂ) ^ n *
      Complex.exp (Complex.I * ζ * (r : ℂ) - (r : ℂ) ^ 2 / 2)) +
      Complex.I * ζ * f r) (Set.Ioi 0) := hn0.add hn1
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' r) r := fun r _ ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * (r : ℂ) ^ n) r :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_pow (n + 1) r)).congr_deriv
        (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)
    convert hp.mul (hasDerivAt_cexp_I_mul_sub_half_sq ζ r) using 1
    dsimp only [f, f']; rw [pow_succ _ (n + 1)]; ring
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (h01.sub hn2)
    (tendsto_pow_mul_cexp_atTop (n + 1) ζ)
  rw [show f 0 = 0 by dsimp only [f]; rw [Complex.ofReal_zero, zero_pow n.succ_ne_zero, zero_mul],
    sub_zero] at hval
  change ∫ r in Set.Ioi (0 : ℝ), (((n + 1 : ℕ) : ℂ) * ((r : ℂ) ^ n * _) +
      Complex.I * ζ * f r) - ((r : ℂ) ^ (n + 2) * _) = 0 at hval
  rw [integral_sub h01 hn2, integral_add hn0 hn1, integral_const_mul,
    integral_const_mul] at hval
  dsimp only [momentIntegral]; exact eq_sub_of_add_eq (by linear_combination hval)

private lemma norm_momentIntegral_le (k : ℕ) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    ‖momentIntegral k ζ‖ ≤ (momentIntegral k 0).re := by
  have hre_int : IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-r ^ 2 / 2)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq k 0).norm
      (fun r hr ↦ by rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr),
        Complex.norm_exp, re_I_mul_sub_half_sq_asymp]; simp [neg_div]) measurableSet_Ioi
  have hle : ‖momentIntegral k ζ‖ ≤ ∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ 2 / 2) := by
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq k ζ).norm hre_int measurableSet_Ioi
      fun r hr ↦ ?_)
    have hr0 : 0 ≤ r := le_of_lt (Set.mem_Ioi.mp hr)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp,
      re_I_mul_sub_half_sq_asymp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg hζ hr0])) (pow_nonneg hr0 k)
  have h0 : momentIntegral k 0 =
      ((∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) := by
    rw [ofReal_setIntegral_Ioi_asymp hre_int]; dsimp only [momentIntegral]; congr 1; ext r
    push_cast; simp [mul_zero, neg_div]
  rw [h0, Complex.ofReal_re]; exact hle

private lemma momentIntegral_one_zero : momentIntegral 1 0 = 1 := by
  have h := momentIntegral_zero_eq 0; simp only [mul_zero, zero_mul] at h
  exact eq_of_sub_eq_zero h.symm
private lemma momentIntegral_three_zero : momentIntegral 3 0 = 2 := by
  have h := momentIntegral_succ_eq 1 0; simp only [mul_zero, zero_mul, Nat.reduceAdd,
    Nat.cast_ofNat, momentIntegral_one_zero, mul_one] at h; exact eq_of_sub_eq_zero h.symm
private lemma momentIntegral_five_zero : momentIntegral 5 0 = 8 := by
  have h := momentIntegral_succ_eq 3 0; simp only [mul_zero, zero_mul, Nat.reduceAdd,
    Nat.cast_ofNat, momentIntegral_three_zero] at h
  have := eq_of_sub_eq_zero h.symm; norm_num at this; exact this
private lemma norm_momentIntegral_odd_bounds {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    ‖momentIntegral 1 ζ‖ ≤ 1 ∧ ‖momentIntegral 3 ζ‖ ≤ 2 ∧ ‖momentIntegral 5 ζ‖ ≤ 8 :=
  ⟨by simpa [momentIntegral_one_zero] using norm_momentIntegral_le 1 hζ,
   by simpa [momentIntegral_three_zero] using norm_momentIntegral_le 3 hζ,
   by simpa [momentIntegral_five_zero] using norm_momentIntegral_le 5 hζ⟩

private lemma plasmaDispersionBranchPos_asymptotic_identities {ζ : ℂ} (hζ : ζ ≠ 0) :
    plasmaDispersionBranchPos ζ = (-1 + momentIntegral 1 ζ) / ζ ∧
      plasmaDispersionBranchPos ζ + 1 / ζ =
        (-1 + 3 * momentIntegral 1 ζ - momentIntegral 3 ζ) / ζ ^ 3 ∧
      plasmaDispersionBranchPos ζ + 1 / ζ + 1 / ζ ^ 3 =
        (-3 + 15 * momentIntegral 1 ζ - 10 * momentIntegral 3 ζ + momentIntegral 5 ζ) /
          ζ ^ 5 := by
  have hZ : momentIntegral 0 ζ = -Complex.I * plasmaDispersionBranchPos ζ := by
    rw [plasmaDispersionBranchPos_eq_I_mul_integral]; simp [momentIntegral, ← mul_assoc]
  have e0 := momentIntegral_zero_eq ζ; have e1 := momentIntegral_succ_eq 0 ζ
  have e2 := momentIntegral_succ_eq 1 ζ; have e3 := momentIntegral_succ_eq 2 ζ
  have e4 := momentIntegral_succ_eq 3 ζ
  simp only [Nat.cast_one, Nat.reduceAdd, Nat.cast_ofNat, one_mul] at e1 e2 e3 e4
  rw [hZ, show Complex.I * ζ * (-Complex.I * plasmaDispersionBranchPos ζ) =
    -(Complex.I ^ 2) * (ζ * plasmaDispersionBranchPos ζ) by ring, Complex.I_sq] at e0
  have g1 : ζ * plasmaDispersionBranchPos ζ = -1 + momentIntegral 1 ζ := by linear_combination e0
  have me1 := congrArg (Complex.I * ζ * ·) e1
  rw [show Complex.I * ζ * (Complex.I * ζ * momentIntegral 1 ζ) =
    Complex.I ^ 2 * (ζ ^ 2 * momentIntegral 1 ζ) by ring, Complex.I_sq,
    show Complex.I * ζ * (momentIntegral 2 ζ - momentIntegral 0 ζ) = Complex.I * ζ *
      momentIntegral 2 ζ - Complex.I * ζ * (-Complex.I * plasmaDispersionBranchPos ζ) by
      rw [hZ]; ring, show Complex.I * ζ * (-Complex.I * plasmaDispersionBranchPos ζ) =
      -(Complex.I ^ 2) * (ζ * plasmaDispersionBranchPos ζ) by ring, Complex.I_sq] at me1
  have hm1 : ζ ^ 2 * momentIntegral 1 ζ = -1 + 3 * momentIntegral 1 ζ - momentIntegral 3 ζ := by
    linear_combination -me1 - e2 + g1
  have me3 := congrArg (Complex.I * ζ * ·) e3
  rw [show Complex.I * ζ * (Complex.I * ζ * momentIntegral 3 ζ) =
    Complex.I ^ 2 * (ζ ^ 2 * momentIntegral 3 ζ) by ring, Complex.I_sq] at me3
  have hm3 : -(ζ ^ 2 * momentIntegral 3 ζ) =
      momentIntegral 5 ζ - 7 * momentIntegral 3 ζ + 6 * momentIntegral 1 ζ := by
    linear_combination me3 + e4 - 3 * e2
  have g2 : ζ ^ 2 * (plasmaDispersionBranchPos ζ * ζ + 1) =
      -1 + 3 * momentIntegral 1 ζ - momentIntegral 3 ζ := by linear_combination ζ ^ 2 * g1 + hm1
  have g3 : ζ ^ 2 * (ζ ^ 2 * (plasmaDispersionBranchPos ζ * ζ + 1) + 1) =
      -3 + 15 * momentIntegral 1 ζ - 10 * momentIntegral 3 ζ + momentIntegral 5 ζ := by
    linear_combination ζ ^ 2 * g2 + 3 * hm1 + hm3
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hζ] <;> [linear_combination g1; exact g2; exact g3]

/-- Upper-half-plane asymptotic bound $\lVert Z^+(\zeta) \rVert \le 2\lVert\zeta\rVert^{-1}$ for
$\mathrm{Im}\,\zeta \ge 0$, $\zeta \neq 0$. -/
theorem norm_plasmaDispersionBranchPos_le_of_im_nonneg {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ : 0 ≤ ζ.im) :
    ‖plasmaDispersionBranchPos ζ‖ ≤ 2 * ‖ζ‖⁻¹ := by
  rw [(plasmaDispersionBranchPos_asymptotic_identities hζ0).1, norm_div, div_eq_mul_inv]
  have ⟨h1, _⟩ := norm_momentIntegral_odd_bounds hζ
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by
    rw [norm_neg, norm_one]; linarith)) (inv_nonneg.mpr (norm_nonneg _))

/-- Upper-half-plane asymptotic bound $\lVert Z^+(\zeta) + \zeta^{-1} \rVert \le
6\lVert\zeta\rVert^{-3}$ for $\mathrm{Im}\,\zeta \ge 0$, $\zeta \neq 0$. -/
theorem norm_plasmaDispersionBranchPos_add_inv_le_of_im_nonneg {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : 0 ≤ ζ.im) : ‖plasmaDispersionBranchPos ζ + 1 / ζ‖ ≤ 6 * ‖ζ‖⁻¹ ^ 3 := by
  rw [(plasmaDispersionBranchPos_asymptotic_identities hζ0).2.1, norm_div, norm_pow]
  rw [div_eq_mul_inv, inv_pow]
  have ⟨h1, h3, _⟩ := norm_momentIntegral_odd_bounds hζ
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have htri := (norm_sub_le (-1 + 3 * momentIntegral 1 ζ) (momentIntegral 3 ζ)).trans
    (add_le_add (norm_add_le (-1 : ℂ) (3 * momentIntegral 1 ζ)) le_rfl)
  simp only [norm_neg, norm_one, norm_mul, Complex.norm_ofNat] at htri; linarith

/-- Upper-half-plane asymptotic bound $\lVert Z^+(\zeta) + \zeta^{-1} + \zeta^{-3} \rVert \le
46\lVert\zeta\rVert^{-5}$ for $\mathrm{Im}\,\zeta \ge 0$, $\zeta \neq 0$. -/
theorem norm_plasmaDispersionBranchPos_add_inv_add_inv_cube_le_of_im_nonneg {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : 0 ≤ ζ.im) :
    ‖plasmaDispersionBranchPos ζ + 1 / ζ + 1 / ζ ^ 3‖ ≤ 46 * ‖ζ‖⁻¹ ^ 5 := by
  rw [(plasmaDispersionBranchPos_asymptotic_identities hζ0).2.2, norm_div, norm_pow]
  rw [div_eq_mul_inv, inv_pow]
  have ⟨h1, h3, h5⟩ := norm_momentIntegral_odd_bounds hζ
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have htri := (norm_add_le (-3 + 15 * momentIntegral 1 ζ - 10 * momentIntegral 3 ζ)
    (momentIntegral 5 ζ)).trans (add_le_add ((norm_sub_le (-3 + 15 * momentIntegral 1 ζ)
    (10 * momentIntegral 3 ζ)).trans (add_le_add (norm_add_le (-3 : ℂ)
    (15 * momentIntegral 1 ζ)) le_rfl)) le_rfl)
  simp only [norm_neg, norm_mul, Complex.norm_ofNat] at htri; linarith

private lemma norm_plasmaDispersion_add_of_im_ne_zero {ζ : ℂ} (hζ : ζ.im ≠ 0) (f : ℂ → ℂ)
    (hf_neg : ∀ z, f (-z) = -f z) {B : ℂ → ℝ} (hB_neg : ∀ z, B (-z) = B z)
    (hb : ∀ {z : ℂ}, z ≠ 0 → 0 ≤ z.im → ‖plasmaDispersionBranchPos z + f z‖ ≤ B z) :
    ‖plasmaDispersion ζ + f ζ‖ ≤ B ζ := by
  have hζ0 : ζ ≠ 0 := fun h ↦ hζ (by rw [h]; simp)
  rcases hζ.lt_or_gt with h | h
  · rw [plasmaDispersion_of_im_neg h, plasmaDispersionBranchNeg_eq_neg_comp_neg,
      show -plasmaDispersionBranchPos (-ζ) + f ζ = -(plasmaDispersionBranchPos (-ζ) + f (-ζ)) by
        rw [hf_neg]; ring, norm_neg, ← hB_neg ζ]
    exact hb (neg_ne_zero.mpr hζ0) (by simp [h.le])
  · rw [plasmaDispersion_of_im_pos h]; exact hb hζ0 h.le

theorem norm_plasmaDispersion_le_of_im_ne_zero {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    ‖plasmaDispersion ζ‖ ≤ 2 * ‖ζ‖⁻¹ := by
  simpa using norm_plasmaDispersion_add_of_im_ne_zero hζ (B := fun z ↦ 2 * ‖z‖⁻¹) 0
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun hz0 hz ↦ by simpa using norm_plasmaDispersionBranchPos_le_of_im_nonneg hz0 hz)
theorem norm_plasmaDispersion_add_inv_le_of_im_ne_zero {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    ‖plasmaDispersion ζ + 1 / ζ‖ ≤ 6 * ‖ζ‖⁻¹ ^ 3 :=
  norm_plasmaDispersion_add_of_im_ne_zero hζ (B := fun z ↦ 6 * ‖z‖⁻¹ ^ 3) (fun z ↦ 1 / z)
    (fun z ↦ by ring) (fun _ ↦ by simp)
    (fun hz0 hz ↦ norm_plasmaDispersionBranchPos_add_inv_le_of_im_nonneg hz0 hz)
theorem norm_plasmaDispersion_add_inv_add_inv_cube_le_of_im_ne_zero {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    ‖plasmaDispersion ζ + 1 / ζ + 1 / ζ ^ 3‖ ≤ 46 * ‖ζ‖⁻¹ ^ 5 := by
  have h := norm_plasmaDispersion_add_of_im_ne_zero hζ (B := fun z ↦ 46 * ‖z‖⁻¹ ^ 5)
    (fun z ↦ 1 / z + 1 / z ^ 3) (fun z ↦ by ring) (fun _ ↦ by simp) (fun hz0 hz ↦ by
      simpa only [← add_assoc] using
        norm_plasmaDispersionBranchPos_add_inv_add_inv_cube_le_of_im_nonneg hz0 hz)
  simpa only [← add_assoc] using h

/-- Asymptotic expansion $Z(\zeta) + \zeta^{-1} + \zeta^{-3} = \mathcal{O}(\zeta^{-5})$ off
the real axis. -/
theorem isBigO_plasmaDispersion_add_inv_add_inv_cube :
    (fun ζ : ℂ ↦ plasmaDispersion ζ + 1 / ζ + 1 / ζ ^ 3) =O[
      Bornology.cobounded ℂ ⊓ 𝓟 {ζ : ℂ | ζ.im ≠ 0}] (fun ζ : ℂ ↦ ‖ζ‖⁻¹ ^ 5) := by
  refine IsBigO.of_bound 46 ?_; rw [eventually_inf_principal]
  filter_upwards with ζ hζ; rw [Real.norm_of_nonneg (by positivity)]
  exact norm_plasmaDispersion_add_inv_add_inv_cube_le_of_im_ne_zero hζ

private lemma norm_pow_mul_cexp_neg_half_sq_le_of_im_le (n : ℕ) {Y : ℝ} {ζ : ℂ}
    (hY : |ζ.im| ≤ Y) : ‖ζ‖ ^ n * ‖Complex.exp (-ζ ^ 2 / 2)‖ ≤
      Real.exp (Y ^ 2 / 2) * (2 ^ n * (1 + 2 ^ n * (Nat.factorial n : ℝ) + (max Y 0) ^ n)) := by
  have hfac : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have h2n : |ζ.re| ^ (2 * n) ≤ 2 ^ n * (Nat.factorial n : ℝ) * Real.exp (ζ.re ^ 2 / 2) := by
    calc |ζ.re| ^ (2 * n) = 2 ^ n * (Nat.factorial n : ℝ) *
          ((ζ.re ^ 2 / 2) ^ n / (Nat.factorial n : ℝ)) := by
          rw [pow_mul, sq_abs, div_pow]; field_simp [hfac.ne']
      _ ≤ _ := by gcongr; exact Real.pow_div_factorial_le_exp _ (by positivity) n
  have hn : |ζ.re| ^ n ≤ 1 + |ζ.re| ^ (2 * n) := by
    rcases le_or_gt |ζ.re| 1 with h1 | h1
    · exact (pow_le_one₀ (abs_nonneg _) h1).trans
        (by linarith [pow_nonneg (abs_nonneg ζ.re) (2 * n)])
    · linarith [pow_le_pow_right₀ h1.le (by omega : n ≤ 2 * n)]
  have hexp_re : Real.exp (-ζ.re ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ζ.re])
  have hx : |ζ.re| ^ n * Real.exp (-ζ.re ^ 2 / 2) ≤ 1 + 2 ^ n * (Nat.factorial n : ℝ) := by
    have hmul : Real.exp (ζ.re ^ 2 / 2) * Real.exp (-ζ.re ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show ζ.re ^ 2 / 2 + -ζ.re ^ 2 / 2 = 0 by ring, Real.exp_zero]
    calc |ζ.re| ^ n * Real.exp (-ζ.re ^ 2 / 2)
        ≤ (1 + 2 ^ n * (Nat.factorial n : ℝ) * Real.exp (ζ.re ^ 2 / 2)) *
            Real.exp (-ζ.re ^ 2 / 2) := by gcongr; linarith
      _ = Real.exp (-ζ.re ^ 2 / 2) + 2 ^ n * (Nat.factorial n : ℝ) := by
          rw [add_mul, mul_assoc, hmul, mul_one, one_mul]
      _ ≤ _ := by gcongr
  have hsum : ‖ζ‖ ≤ 2 * max |ζ.re| (max Y 0) := (Complex.norm_le_abs_re_add_abs_im ζ).trans
    (by linarith [le_max_left |ζ.re| (max Y 0),
      (hY.trans (le_max_left Y 0)).trans (le_max_right |ζ.re| (max Y 0))])
  have hζle : ‖ζ‖ ^ n ≤ 2 ^ n * (|ζ.re| ^ n + (max Y 0) ^ n) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hsum n).trans_eq (mul_pow _ _ n) |>.trans ?_
    gcongr; rcases le_total |ζ.re| (max Y 0) with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg ζ.re) n]
    · rw [max_eq_left h]; linarith [pow_nonneg (le_max_right Y 0) n]
  have him : Real.exp (ζ.im ^ 2 / 2) ≤ Real.exp (Y ^ 2 / 2) := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (sq_le_sq' (abs_le.mp hY).1 (abs_le.mp hY).2) zero_le_two)
  have hexp : ‖Complex.exp (-ζ ^ 2 / 2)‖ =
      Real.exp (ζ.im ^ 2 / 2) * Real.exp (-ζ.re ^ 2 / 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]; congr 1
    simp [neg_div, sq, Complex.mul_re, Complex.div_ofNat_re]; ring
  rw [hexp]
  calc ‖ζ‖ ^ n * (Real.exp (ζ.im ^ 2 / 2) * Real.exp (-ζ.re ^ 2 / 2))
      ≤ (2 ^ n * (|ζ.re| ^ n + (max Y 0) ^ n)) *
          (Real.exp (Y ^ 2 / 2) * Real.exp (-ζ.re ^ 2 / 2)) := by gcongr
    _ = Real.exp (Y ^ 2 / 2) * (2 ^ n * (|ζ.re| ^ n * Real.exp (-ζ.re ^ 2 / 2) +
          (max Y 0) ^ n * Real.exp (-ζ.re ^ 2 / 2))) := by ring
    _ ≤ _ := by
        gcongr
        exact mul_le_of_le_one_right (pow_nonneg (le_max_right Y 0) n) hexp_re

private lemma exists_strip_err_bound (n : ℕ) (c₀ : ℝ) (hc₀ : 0 < c₀) (f : ℂ → ℂ)
    (hf_pos : ∀ z : ℂ, z ≠ 0 → 0 ≤ z.im → ‖plasmaDispersionBranchPos z + f z‖ ≤ c₀ * ‖z‖⁻¹ ^ n)
    (hf_neg : ∀ z : ℂ, f (-z) = -f z) (Y : ℝ) :
    ∃ C > 0, ∀ ζ : ℂ, ζ ≠ 0 → |ζ.im| ≤ Y →
      ‖plasmaDispersionBranchPos ζ + f ζ‖ ≤ C * ‖ζ‖⁻¹ ^ n := by
  let K : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (Y ^ 2 / 2) *
    (2 ^ n * (1 + 2 ^ n * (Nat.factorial n : ℝ) + (max Y 0) ^ n))
  refine ⟨c₀ + K, by positivity, fun ζ hζ0 hY ↦ ?_⟩
  rcases le_or_gt 0 ζ.im with hpos | hneg
  · exact (hf_pos ζ hζ0 hpos).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  · have hsum : plasmaDispersionBranchPos ζ + f ζ = -(plasmaDispersionBranchPos (-ζ) + f (-ζ)) +
        Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-ζ ^ 2 / 2) := by
      rw [plasmaDispersionBranchPos_eq_neg_comp_neg_add ζ, hf_neg]; ring
    have h1 := hf_pos (-ζ) (neg_ne_zero.mpr hζ0) (by simp [hneg.le]); rw [norm_neg] at h1
    have hK : Real.sqrt (2 * Real.pi) * (‖ζ‖ ^ n * ‖Complex.exp (-ζ ^ 2 / 2)‖) ≤ K := by
      calc Real.sqrt (2 * Real.pi) * (‖ζ‖ ^ n * ‖Complex.exp (-ζ ^ 2 / 2)‖)
          ≤ Real.sqrt (2 * Real.pi) * (Real.exp (Y ^ 2 / 2) *
              (2 ^ n * (1 + 2 ^ n * (Nat.factorial n : ℝ) + (max Y 0) ^ n))) :=
            mul_le_mul_of_nonneg_left (norm_pow_mul_cexp_neg_half_sq_le_of_im_le n hY)
              (Real.sqrt_nonneg _)
        _ = K := by dsimp only [K]; ring
    have hexp_le : Real.sqrt (2 * Real.pi) * ‖Complex.exp (-ζ ^ 2 / 2)‖ ≤ K * ‖ζ‖⁻¹ ^ n := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (norm_pos_iff.mpr hζ0) n)]
      calc Real.sqrt (2 * Real.pi) * ‖Complex.exp (-ζ ^ 2 / 2)‖ * ‖ζ‖ ^ n
          = Real.sqrt (2 * Real.pi) * (‖ζ‖ ^ n * ‖Complex.exp (-ζ ^ 2 / 2)‖) := by ring
        _ ≤ K := hK
    calc ‖plasmaDispersionBranchPos ζ + f ζ‖
        ≤ ‖plasmaDispersionBranchPos (-ζ) + f (-ζ)‖ +
            ‖Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-ζ ^ 2 / 2)‖ := by
          rw [hsum, ← norm_neg (plasmaDispersionBranchPos (-ζ) + f (-ζ))]; exact norm_add_le _ _
      _ ≤ c₀ * ‖ζ‖⁻¹ ^ n + Real.sqrt (2 * Real.pi) * ‖Complex.exp (-ζ ^ 2 / 2)‖ := by
          gcongr; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ _ := by linarith

theorem norm_plasmaDispersionBranchPos_le_of_strip (Y : ℝ) :
    ∃ C > 0, ∀ ζ : ℂ, ζ ≠ 0 → |ζ.im| ≤ Y → ‖plasmaDispersionBranchPos ζ‖ ≤ C * ‖ζ‖⁻¹ := by
  simpa using exists_strip_err_bound 1 2 two_pos 0
    (fun z hz0 hz ↦ by simpa using norm_plasmaDispersionBranchPos_le_of_im_nonneg hz0 hz)
    (fun _ ↦ by simp) Y
theorem norm_plasmaDispersionBranchPos_add_inv_le_of_strip (Y : ℝ) :
    ∃ C > 0, ∀ ζ : ℂ, ζ ≠ 0 → |ζ.im| ≤ Y →
      ‖plasmaDispersionBranchPos ζ + 1 / ζ‖ ≤ C * ‖ζ‖⁻¹ ^ 3 :=
  exists_strip_err_bound 3 6 (by norm_num) (fun z ↦ 1 / z)
    (fun _ hz0 hz ↦ norm_plasmaDispersionBranchPos_add_inv_le_of_im_nonneg hz0 hz)
    (fun z ↦ by ring) Y
theorem norm_plasmaDispersionBranchPos_add_inv_add_inv_cube_le_of_strip (Y : ℝ) :
    ∃ C > 0, ∀ ζ : ℂ, ζ ≠ 0 → |ζ.im| ≤ Y →
      ‖plasmaDispersionBranchPos ζ + 1 / ζ + 1 / ζ ^ 3‖ ≤ C * ‖ζ‖⁻¹ ^ 5 := by
  obtain ⟨C, hC0, hC⟩ := exists_strip_err_bound 5 46 (by norm_num) (fun z ↦ 1 / z + 1 / z ^ 3)
    (fun _ hz0 hz ↦ by
      simpa only [← add_assoc] using
        norm_plasmaDispersionBranchPos_add_inv_add_inv_cube_le_of_im_nonneg hz0 hz)
    (fun z ↦ by ring) Y
  exact ⟨C, hC0, fun ζ hζ0 hY ↦ by simpa only [← add_assoc] using hC ζ hζ0 hY⟩

/-- Uniform horizontal-strip asymptotic expansion
$Z^+(\zeta) + \zeta^{-1} + \zeta^{-3} = \mathcal{O}(\zeta^{-5})$ as $\zeta \to \infty$ inside
any horizontal strip $\{|\mathrm{Im}\,\zeta| \le Y\}$. -/
theorem isBigO_plasmaDispersionBranchPos_strip (Y : ℝ) :
    (fun ζ : ℂ ↦ plasmaDispersionBranchPos ζ + 1 / ζ + 1 / ζ ^ 3) =O[
      Bornology.cobounded ℂ ⊓ 𝓟 {ζ : ℂ | |ζ.im| ≤ Y}] (fun ζ : ℂ ↦ ‖ζ‖⁻¹ ^ 5) := by
  obtain ⟨C, _, hC⟩ := norm_plasmaDispersionBranchPos_add_inv_add_inv_cube_le_of_strip Y
  refine IsBigO.of_bound C ?_; rw [eventually_inf_principal]
  have hne : ∀ᶠ ζ : ℂ in Bornology.cobounded ℂ, ζ ≠ 0 :=
    (tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).mono fun ζ hζ h0 ↦ by
      rw [h0, norm_zero] at hζ; linarith
  filter_upwards [hne] with ζ hζ0 hY; rw [Real.norm_of_nonneg (by positivity)]; exact hC ζ hζ0 hY

end Papers.arxiv_2601_15259
end
end
