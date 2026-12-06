module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04162.ExamplesGammaBase
public import Papers.arxiv_2604_04162.ExamplesGammaPoles

import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2604_04162.TransitionFinitePoles
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Gamma Quotient Example (`ex:gamma`, Part 5): Shifted Strips & Transitions

Shifted bilateral Laplace representations on $\Omega_{-n, -n + 1}$ and
$\Omega_{\mathrm{Re}\,a + n - 1, \mathrm{Re}\,a + n}$, `IsAbsContLaplacePair`, pointwise
differences, and finite-pole transition formulas via `lem_transitionforfinite_of_separatrix`
(`ex:gamma`, `eq:confluenttrans`, L848–873) of Fontinha–Buescu–Ramalho (`arXiv:2604.04162`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Topology

private lemma add_nat_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) (n : ℕ) : z + n ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma re_pos_Gamma_ne_zero {z : ℂ} (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun k hk ↦ add_nat_ne_zero_of_re_pos hz k (by linear_combination hk)

private lemma norm_cexp_mul_ofReal (z : ℂ) (t : ℝ) :
    ‖Complex.exp (z * t)‖ = Real.exp (z.re * t) := by rw [Complex.norm_exp]; simp

private lemma integral_Iic_cexp_mul {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Iic (0 : ℝ), Complex.exp (w * t) = w⁻¹ := by
  simpa [mul_comm w] using integral_exp_mul_complex_Iic (a := w) hw 0

/-! ### 5. Shifted Determining Functions & Transition Identities (`ex:gamma`, L848–868) -/

private lemma real_ne_nat_of_Ioo {a b : ℤ} (hab : b ≤ a + 1) (x : ℝ)
    (h1 : (a : ℝ) < x) (h2 : x < (b : ℝ)) (k : ℕ) : x ≠ k := fun h ↦ by
  have ha : a < (k : ℤ) := by exact_mod_cast h ▸ h1
  have hb : (k : ℤ) < b := by exact_mod_cast h ▸ h2
  omega

private lemma nat_eq_of_Ioo (n k : ℕ) (x : ℝ)
    (h1 : (n : ℝ) - 1 < x) (h2 : x < (n : ℝ) + 1) (hx : x = k) : k = n := by
  have h1' : (n : ℤ) - 1 < (k : ℤ) := by exact_mod_cast hx ▸ h1
  have h2' : (k : ℤ) < (n : ℤ) + 1 := by exact_mod_cast hx ▸ h2
  omega

/-- Exponential growth bound for `gammaLeftFn a b n t` as $t \to -\infty$ (`t ≤ 0`) when
`1 ≤ n`, `0 < a.re`, `0 < b.re`. -/
theorem exists_bound_gammaLeftFn_nonpos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ t ≤ 0, ‖gammaLeftFn a b n t‖ ≤ C * Real.exp ((-(n : ℝ) + 1) * t) := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := exists_bound_gammaBaseFn_nonpos ha hb
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨C₀ + ∑ j ∈ Finset.range n, ‖gammaLeftCoeff a b j‖ + 1, by positivity, fun t ht ↦ ?_⟩
  have h1 := (hbd₀ t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_right (show -(n : ℝ) + 1 ≤ a.re by linarith) ht)) hC₀.le)
  have h2 : ∑ j ∈ Finset.range n, ‖gammaLeftCoeff a b j * Complex.exp (-(j : ℂ) * t)‖ ≤
      (∑ j ∈ Finset.range n, ‖gammaLeftCoeff a b j‖) * Real.exp ((-(n : ℝ) + 1) * t) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
    rw [norm_mul, norm_cexp_mul_ofReal, Complex.neg_re, Complex.natCast_re]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) ht)) (norm_nonneg _)
  rw [gammaLeftFn_apply]
  exact ((norm_sub_le _ _).trans (add_le_add h1 ((norm_sum_le _ _).trans h2))).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- Exponential decay bound for `gammaLeftFn a b n t` as $t \to +\infty$ (`0 ≤ t`) for all
`0 < a.re`, `0 < b.re`, and `n : ℕ`. -/
theorem exists_bound_gammaLeftFn_nonneg {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (n : ℕ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ‖gammaLeftFn a b n t‖ ≤ C * Real.exp (-(n : ℝ) * t) := by
  have hGa := re_pos_Gamma_ne_zero ha
  have hterm_eq : ∀ j : ℕ, Complex.Gamma a *
      (Complex.regularizedHGFunCoeff {a} {b} j * (-1 : ℂ) ^ j) = gammaLeftCoeff a b j := fun j ↦ by
    have hpoch : Complex.Gamma (a + j) = (ascPochhammer ℂ j).eval a * Complex.Gamma a :=
      (div_eq_iff hGa).mp (Complex.Gamma_add_nat_div_Gamma_eq a fun k hk ↦
        add_nat_ne_zero_of_re_pos ha k (by linear_combination hk))
    simp only [Complex.regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
      gammaLeftCoeff_apply, hpoch]; ring
  have hsumm_all : Summable fun j : ℕ ↦ ‖gammaLeftCoeff a b j‖ :=
    ((Complex.summable_norm_regularizedHGFun (a := {a}) (b := {b}) (by simp) (-1)).mul_left
      ‖Complex.Gamma a‖).congr fun j ↦ by rw [← norm_mul, hterm_eq j]
  have hsumm_n := (summable_nat_add_iff n).2 hsumm_all
  refine ⟨(∑' j : ℕ, ‖gammaLeftCoeff a b (j + n)‖) + 1,
    add_pos_of_nonneg_of_pos (tsum_nonneg fun _ ↦ norm_nonneg _) one_pos, fun t ht ↦ ?_⟩
  have hseries : HasSum (fun j : ℕ ↦ gammaLeftCoeff a b j * Complex.exp (-(j : ℂ) * t))
      (gammaBaseFn a b t) := by
    have h := (Complex.hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp)
      (-(Real.exp (-t) : ℂ))).mul_left (Complex.Gamma a)
    rw [← gammaBaseFn_eq_Gamma_mul_regularizedHGFun a
      (fun k ↦ add_nat_ne_zero_of_re_pos hb k) t] at h
    refine h.congr_fun fun j ↦ ?_
    have hexp : (-(Real.exp (-t) : ℂ)) ^ j = (-1 : ℂ) ^ j * Complex.exp (-(j : ℂ) * t) := by
      rw [neg_eq_neg_one_mul, mul_pow, Complex.ofReal_exp, ← Complex.exp_nat_mul]
      congr 1; congr 1; push_cast; ring
    rw [hexp, ← mul_assoc, ← mul_assoc, mul_assoc (Complex.Gamma a), hterm_eq j]
  have htail : HasSum (fun j : ℕ ↦ gammaLeftCoeff a b (j + n) *
      Complex.exp (-((j + n : ℕ) : ℂ) * t)) (gammaLeftFn a b n t) := by
    rw [gammaLeftFn_apply]; exact (hasSum_nat_add_iff' n).2 hseries
  have hbd_j : ∀ j : ℕ, ‖gammaLeftCoeff a b (j + n) * Complex.exp (-((j + n : ℕ) : ℂ) * t)‖ ≤
      ‖gammaLeftCoeff a b (j + n)‖ * Real.exp (-(n : ℝ) * t) := fun j ↦ by
    rw [norm_mul, norm_cexp_mul_ofReal, Complex.neg_re, Complex.natCast_re, Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) j]) ht)) (norm_nonneg _)
  have hsumm_term := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_j (hsumm_n.mul_right _)
  calc ‖gammaLeftFn a b n t‖
      = ‖∑' j : ℕ, gammaLeftCoeff a b (j + n) * Complex.exp (-((j + n : ℕ) : ℂ) * t)‖ := by
        rw [htail.tsum_eq]
    _ ≤ ∑' j : ℕ, ‖gammaLeftCoeff a b (j + n) * Complex.exp (-((j + n : ℕ) : ℂ) * t)‖ :=
        norm_tsum_le_tsum_norm hsumm_term
    _ ≤ ∑' j : ℕ, ‖gammaLeftCoeff a b (j + n)‖ * Real.exp (-(n : ℝ) * t) :=
        Summable.tsum_le_tsum hbd_j hsumm_term (hsumm_n.mul_right _)
    _ ≤ ((∑' j : ℕ, ‖gammaLeftCoeff a b (j + n)‖) + 1) * Real.exp (-(n : ℝ) * t) := by
        rw [tsum_mul_right]; gcongr; linarith

/-- Integrability of `t ↦ exp (-s * t) * gammaLeftFn a b n t` on `ℝ` on $\Omega_{-n, -n + 1}$
when `1 ≤ n`. -/
theorem integrable_cexp_neg_mul_gammaLeftFn {a b s : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    {n : ℕ} (hn : 1 ≤ n) (hsL : -(n : ℝ) < s.re) (hsR : s.re < -(n : ℝ) + 1) :
    Integrable (fun t : ℝ ↦ Complex.exp (-s * t) * gammaLeftFn a b n t) volume := by
  obtain ⟨_, _, hbd₁⟩ := exists_bound_gammaLeftFn_nonpos ha hb hn
  obtain ⟨_, _, hbd₂⟩ := exists_bound_gammaLeftFn_nonneg ha hb n
  exact integrable_cexp_neg_mul_of_bounds (continuous_gammaLeftFn a b n) hbd₁ hbd₂ hsL hsR

private lemma integral_eq_Iic_add_Ioi {g : ℝ → ℂ} (hg : Integrable g volume) :
    ∫ t : ℝ, g t = (∫ t in Iic (0 : ℝ), g t) + ∫ t in Ioi (0 : ℝ), g t := by
  rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    hg.integrableOn hg.integrableOn, Iic_union_Ioi, setIntegral_univ]

private lemma add_sum_div_eq_of_lt_re {f_ic f_oi : ℝ → ℂ} {c p : ℕ → ℂ} {n : ℕ} {z : ℂ}
    (hdiff : ∀ t : ℝ, f_ic t - f_oi t = ∑ j ∈ Finset.range n, c j * Complex.exp (p j * t))
    (hf_ic : Integrable (fun t : ℝ ↦ Complex.exp (-z * t) * f_ic t) volume)
    (hf_oi : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) * f_oi t) (Ioi 0))
    (hp : ∀ j ∈ Finset.range n, (p j).re < z.re) :
    (∫ t in Iic (0 : ℝ), Complex.exp (-z * t) * f_ic t) +
      (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * f_oi t) +
      ∑ j ∈ Finset.range n, c j / (z - p j) = ∫ t : ℝ, Complex.exp (-z * t) * f_ic t := by
  have h1 : ∀ j ∈ Finset.range n, IntegrableOn (fun t : ℝ ↦
      Complex.exp (-z * t) * (c j * Complex.exp (p j * t))) (Ioi 0) := fun j hj ↦
    integrableOn_cexp_neg_mul_Ioi (by fun_prop) (C := ‖c j‖) (L := (p j).re)
      (fun t _ ↦ by rw [norm_mul, norm_cexp_mul_ofReal]) (hp j hj)
  have hsum_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) *
      ∑ j ∈ Finset.range n, c j * Complex.exp (p j * t)) (Ioi 0) := by
    simp_rw [Finset.mul_sum]; exact integrable_finsetSum _ h1
  have hsum_eq : ∑ j ∈ Finset.range n, c j / (z - p j) = ∫ t in Ioi (0 : ℝ),
      Complex.exp (-z * t) * ∑ j ∈ Finset.range n, c j * Complex.exp (p j * t) := by
    have h2 : ∀ j ∈ Finset.range n, c j / (z - p j) =
        ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * (c j * Complex.exp (p j * t)) := fun j hj ↦ by
      rw [div_eq_mul_inv, ← integral_Ioi_cexp_neg_mul (by simp [hp j hj] : 0 < (z - p j).re),
        ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [show -(z - p j) * (t : ℂ) = -z * t + p j * t by ring, Complex.exp_add]; ring
    rw [Finset.sum_congr rfl h2, ← MeasureTheory.integral_finsetSum _ h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [Finset.mul_sum]
  have hIoi : (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * f_oi t) +
      ∑ j ∈ Finset.range n, c j / (z - p j) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * f_ic t := by
    rw [hsum_eq, ← integral_add hf_oi hsum_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [← hdiff t]; ring
  rw [add_assoc, hIoi, ← integral_eq_Iic_add_Ioi hf_ic]

private lemma add_sum_div_eq_of_re_lt {f_ic f_oi : ℝ → ℂ} {c p : ℕ → ℂ} {n : ℕ} {z : ℂ}
    (hdiff : ∀ t : ℝ, f_ic t - f_oi t = ∑ j ∈ Finset.range n, c j * Complex.exp (p j * t))
    (hf_ic : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) * f_ic t) (Iic 0))
    (hf_oi : Integrable (fun t : ℝ ↦ Complex.exp (-z * t) * f_oi t) volume)
    (hp : ∀ j ∈ Finset.range n, z.re < (p j).re) :
    (∫ t in Iic (0 : ℝ), Complex.exp (-z * t) * f_ic t) +
      (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * f_oi t) +
      ∑ j ∈ Finset.range n, c j / (z - p j) = ∫ t : ℝ, Complex.exp (-z * t) * f_oi t := by
  have h1 : ∀ j ∈ Finset.range n, IntegrableOn (fun t : ℝ ↦
      Complex.exp (-z * t) * (c j * Complex.exp (p j * t))) (Iic 0) := fun j hj ↦
    integrableOn_cexp_neg_mul_Iic (by fun_prop) (C := ‖c j‖) (R := (p j).re)
      (fun t _ ↦ by rw [norm_mul, norm_cexp_mul_ofReal]) (hp j hj)
  have hsum_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) *
      ∑ j ∈ Finset.range n, c j * Complex.exp (p j * t)) (Iic 0) := by
    simp_rw [Finset.mul_sum]; exact integrable_finsetSum _ h1
  have hsum_eq : ∑ j ∈ Finset.range n, c j / (z - p j) = -∫ t in Iic (0 : ℝ),
      Complex.exp (-z * t) * ∑ j ∈ Finset.range n, c j * Complex.exp (p j * t) := by
    have h2 : ∀ j ∈ Finset.range n, c j / (z - p j) =
        -∫ t in Iic (0 : ℝ), Complex.exp (-z * t) * (c j * Complex.exp (p j * t)) := fun j hj ↦ by
      rw [show c j / (z - p j) = -(c j * (p j - z)⁻¹) by
          rw [← neg_sub (p j) z, div_neg, div_eq_mul_inv],
        ← integral_Iic_cexp_mul (by simp [hp j hj] : 0 < (p j - z).re), ← integral_const_mul]
      congr 1; exact setIntegral_congr_fun measurableSet_Iic fun t _ ↦ by
        rw [show (p j - z) * (t : ℂ) = -z * t + p j * t by ring, Complex.exp_add]; ring
    rw [Finset.sum_congr rfl h2, Finset.sum_neg_distrib, ← MeasureTheory.integral_finsetSum _ h1]
    congr 1; exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by simp only [Finset.mul_sum]
  have hIic : (∫ t in Iic (0 : ℝ), Complex.exp (-z * t) * f_ic t) +
      ∑ j ∈ Finset.range n, c j / (z - p j) =
      ∫ t in Iic (0 : ℝ), Complex.exp (-z * t) * f_oi t := by
    rw [hsum_eq, ← sub_eq_add_neg, ← integral_sub hf_ic hsum_int]
    exact setIntegral_congr_fun measurableSet_Iic fun t _ ↦ by rw [← hdiff t]; ring
  rw [add_assoc, add_comm (∫ t in Ioi (0 : ℝ), _), ← add_assoc, hIic,
    ← integral_eq_Iic_add_Ioi hf_oi]

private lemma integral_cexp_neg_mul_bridge {a b s : ℂ} (ha : 0 < a.re)
    {f_ic f_oi f : ℝ → ℂ} {c p : ℕ → ℂ} {n : ℕ} {C_ic xD₁ C_oi xD₀ C_fL sR C_fR sL y₀ : ℝ}
    (hf_ic : Continuous f_ic) (hf_oi : Continuous f_oi) (hf : Continuous f)
    (hbd_ic : ∀ t ≤ 0, ‖f_ic t‖ ≤ C_ic * Real.exp (xD₁ * t))
    (hbd_oi : ∀ t : ℝ, 0 ≤ t → ‖f_oi t‖ ≤ C_oi * Real.exp (xD₀ * t))
    (hbd_fL : ∀ t ≤ 0, ‖f t‖ ≤ C_fL * Real.exp (sR * t))
    (hbd_fR : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C_fR * Real.exp (sL * t))
    (hQ_D : AnalyticOnNhd ℂ (gammaQuotient a b)
      ((Complex.re ⁻¹' Ioi xD₀ ∩ Complex.re ⁻¹' Iio xD₁) ∩ Complex.im ⁻¹' Ioi y₀))
    (hQ_S : AnalyticOnNhd ℂ (gammaQuotient a b) (verticalStrip (sL : EReal) (sR : EReal)))
    (hz₀_D : xD₀ < a.re / 2 ∧ a.re / 2 < xD₁)
    (hD_eq : ∀ z : ℂ, 0 < z.re → z.re < a.re →
      (∫ t in Iic (0 : ℝ), Complex.exp (-z * t) * f_ic t) +
        (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * f_oi t) +
        ∑ j ∈ Finset.range n, c j / (z - p j) = gammaQuotient a b z)
    (hS_eq : ∀ z ∈ verticalStrip (sL : EReal) (sR : EReal),
      (∫ t in Iic (0 : ℝ), Complex.exp (-z * t) * f_ic t) +
        (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * f_oi t) +
        ∑ j ∈ Finset.range n, c j / (z - p j) = ∫ t : ℝ, Complex.exp (-z * t) * f t)
    (hp_im : ∀ j ∈ Finset.range n, (p j).im ≤ y₀)
    (hSub : ∀ z ∈ verticalStrip (sL : EReal) (sR : EReal), xD₀ < z.re ∧ z.re < xD₁)
    (hsL : sL < s.re) (hsR : s.re < sR) :
    ∫ t : ℝ, Complex.exp (-s * t) * f t = gammaQuotient a b s := by
  let H : ℂ → ℂ := fun z ↦ (∫ t in Iic (0 : ℝ), Complex.exp (-z * t) * f_ic t) +
    (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * f_oi t) + ∑ j ∈ Finset.range n, c j / (z - p j)
  let D : Set ℂ := (Complex.re ⁻¹' Ioi xD₀ ∩ Complex.re ⁻¹' Iio xD₁) ∩ Complex.im ⁻¹' Ioi y₀
  have hH_an : AnalyticOnNhd ℂ H D := fun z ⟨⟨hz1, hz2⟩, hz3⟩ ↦
    ((analyticOnNhd_laplace_Iic hf_ic hbd_ic z
      ((mem_verticalStrip_iff _ _ _).2 ⟨EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.2 hz2⟩)).fun_add
      (analyticOnNhd_laplace_Ioi hf_oi hbd_oi z
      ((mem_verticalStrip_iff _ _ _).2 ⟨EReal.coe_lt_coe_iff.2 hz1, EReal.coe_lt_top _⟩))).fun_add
      (Finset.analyticAt_fun_sum _ fun j hj ↦ analyticAt_const.div
        (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr fun h ↦ by
          have := congrArg Complex.im h; linarith [hp_im j hj, show y₀ < z.im from hz3]))
  have hD_pre : IsPreconnected D :=
    (((convex_Ioi xD₀).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Iio xD₁).linear_preimage Complex.reCLM.toLinearMap)).inter
      ((convex_Ioi y₀).linear_preimage Complex.imCLM.toLinearMap) |>.isPreconnected
  let z₀ : ℂ := ((a.re / 2 : ℝ) : ℂ) + ((y₀ + 1 : ℝ) : ℂ) * Complex.I
  have hz₀_ev : H =ᶠ[𝓝 z₀] gammaQuotient a b := by
    have hopen : IsOpen (Complex.re ⁻¹' Ioi (0 : ℝ) ∩ Complex.re ⁻¹' Iio a.re) :=
      (isOpen_Ioi.preimage Complex.continuous_re).inter (isOpen_Iio.preimage Complex.continuous_re)
    filter_upwards [hopen.mem_nhds ⟨by simp [z₀, ha], by simp [z₀]; linarith⟩] with z hz
    exact hD_eq z hz.1 hz.2
  have hD_eqOn := hH_an.eqOn_of_preconnected_of_eventuallyEq hQ_D hD_pre
    ⟨⟨by simp [z₀, hz₀_D.1], by simp [z₀, hz₀_D.2]⟩, by simp [z₀]⟩ hz₀_ev
  let z₁ : ℂ := (((sL + sR) / 2 : ℝ) : ℂ) + ((y₀ + 1 : ℝ) : ℂ) * Complex.I
  have hsLR : sL < sR := hsL.trans hsR
  have hz₁_S : z₁ ∈ verticalStrip (sL : EReal) (sR : EReal) := (mem_verticalStrip_iff _ _ _).2
    ⟨EReal.coe_lt_coe_iff.2 (by simp [z₁]; linarith),
      EReal.coe_lt_coe_iff.2 (by simp [z₁]; linarith)⟩
  have hz₁_ev : (fun z ↦ ∫ t : ℝ, Complex.exp (-z * t) * f t) =ᶠ[𝓝 z₁] gammaQuotient a b := by
    have hU := (isOpen_verticalStrip (sL : EReal) (sR : EReal)).inter
      ((isOpen_Ioi : IsOpen (Ioi y₀)).preimage Complex.continuous_im)
    filter_upwards [hU.mem_nhds ⟨hz₁_S, by simp [z₁]⟩] with z ⟨hzS, hzim⟩
    rw [← hS_eq z hzS]; exact hD_eqOn ⟨hSub z hzS, hzim⟩
  exact ((analyticOnNhd_laplace_strip hf hbd_fL hbd_fR).eqOn_of_preconnected_of_eventuallyEq
    hQ_S (isPreconnected_verticalStrip _ _) hz₁_S hz₁_ev)
    ((mem_verticalStrip_iff _ _ _).2 ⟨EReal.coe_lt_coe_iff.2 hsL, EReal.coe_lt_coe_iff.2 hsR⟩)

/-- Left-strip bilateral Laplace integral of `gammaLeftFn a b n` on $\Omega_{-n, -n + 1}$
(`1 ≤ n`). -/
theorem integral_cexp_neg_mul_gammaLeftFn {a b s : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    {n : ℕ} (hn : 1 ≤ n) (hsL : -(n : ℝ) < s.re) (hsR : s.re < -(n : ℝ) + 1) :
    ∫ t : ℝ, Complex.exp (-s * t) * gammaLeftFn a b n t = gammaQuotient a b s := by
  obtain ⟨_, _, hbd₀⟩ := exists_bound_gammaBaseFn_nonpos ha hb
  obtain ⟨_, _, hbd_L⟩ := exists_bound_gammaLeftFn_nonneg ha hb n
  obtain ⟨_, _, hbd_L'⟩ := exists_bound_gammaLeftFn_nonpos ha hb hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiff : ∀ t : ℝ, gammaBaseFn a b t - gammaLeftFn a b n t =
      ∑ j ∈ Finset.range n, gammaLeftCoeff a b j * Complex.exp (-(j : ℂ) * t) := fun t ↦ by
    rw [gammaLeftFn_apply]; ring
  refine integral_cexp_neg_mul_bridge (y₀ := 0) ha (continuous_gammaBaseFn a b)
    (continuous_gammaLeftFn a b n) (continuous_gammaLeftFn a b n) hbd₀ hbd_L hbd_L' hbd_L
    (fun z ⟨⟨_, hz2⟩, hz3⟩ ↦ analyticAt_gammaQuotient_of_ne
      (fun k h ↦ by
        have := congrArg Complex.im h; simp at this; linarith [show 0 < z.im from hz3])
      (fun k h ↦ by have := congrArg Complex.re h; simp at this
                    linarith [show z.re < a.re from hz2, Nat.cast_nonneg (α := ℝ) k]))
    (fun z hz ↦ by
      rw [mem_verticalStrip_iff] at hz
      have hzL := EReal.coe_lt_coe_iff.1 hz.1; have hzR := EReal.coe_lt_coe_iff.1 hz.2
      refine analyticAt_gammaQuotient_of_ne (fun k h ↦ real_ne_nat_of_Ioo (a := (n : ℤ) - 1)
        (b := n) (by omega) (-z.re) (by push_cast; linarith) (by push_cast; linarith) k
        (by have := congrArg Complex.re h; simp at this; linarith))
        (fun k h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]))
    ⟨by linarith, by linarith⟩
    (fun z hz0 hza ↦ (add_sum_div_eq_of_lt_re hdiff
      (integrable_cexp_neg_mul_gammaBaseFn ha hb hz0 hza)
      (integrableOn_cexp_neg_mul_Ioi (continuous_gammaLeftFn a b n) hbd_L
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (fun j _ ↦ by simp; linarith [Nat.cast_nonneg (α := ℝ) j])).trans
      (integral_cexp_neg_mul_gammaBaseFn ha hb hz0 hza))
    (fun z hz ↦ by
      rw [mem_verticalStrip_iff] at hz
      have hzL := EReal.coe_lt_coe_iff.1 hz.1; have hzR := EReal.coe_lt_coe_iff.1 hz.2
      exact add_sum_div_eq_of_re_lt hdiff
        (integrableOn_cexp_neg_mul_Iic (continuous_gammaBaseFn a b) hbd₀ (by linarith))
        (integrable_cexp_neg_mul_gammaLeftFn ha hb hn hzL hzR)
        (fun j hj ↦ by
          have : (j + 1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)
          simp; linarith))
    (fun _ _ ↦ by simp)
    (fun z hz ↦ by
      rw [mem_verticalStrip_iff] at hz
      exact ⟨EReal.coe_lt_coe_iff.1 hz.1, (EReal.coe_lt_coe_iff.1 hz.2).trans (by linarith)⟩)
    hsL hsR

/-- Shifted bilateral Laplace representation of `gammaLeftFn a b n` on $\Omega_{-n, -n + 1}$
(`1 ≤ n`). -/
theorem gammaLeftFn_hasBilateralLaplace {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    {n : ℕ} (hn : 1 ≤ n) :
    BilateralLaplace.HasBilateralLaplaceOnStrip (absContPrimitive (gammaLeftFn a b n))
      (-(n : ℝ) : EReal) ((-(n : ℝ) + 1 : ℝ) : EReal) (gammaQuotient a b) :=
  hasBilateralLaplaceOnStrip_of_integral (locallyIntegrable_gammaLeftFn a b n)
    (fun _ hsL hsR ↦ integrable_cexp_neg_mul_gammaLeftFn ha hb hn
      (EReal.coe_lt_coe_iff.1 hsL) (EReal.coe_lt_coe_iff.1 hsR))
    (fun _ hsL hsR ↦ integral_cexp_neg_mul_gammaLeftFn ha hb hn
      (EReal.coe_lt_coe_iff.1 hsL) (EReal.coe_lt_coe_iff.1 hsR))

/-- Exponential growth bound for `gammaRightFn a b n t` as $t \to +\infty$ (`0 ≤ t`) when
`1 ≤ n` and `0 < a.re`. -/
theorem exists_bound_gammaRightFn_nonneg {a b : ℂ} (ha : 0 < a.re) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ‖gammaRightFn a b n t‖ ≤ C * Real.exp ((a.re + n - 1) * t) := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := exists_bound_gammaBaseFn_nonneg a b
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨C₀ + ∑ j ∈ Finset.range n, ‖gammaRightCoeff a b j‖ + 1, by positivity, fun t ht ↦ ?_⟩
  have h1 := (hbd₀ t ht).trans (le_mul_of_one_le_right hC₀.le
    (Real.one_le_exp (mul_nonneg (show (0 : ℝ) ≤ a.re + n - 1 by linarith) ht)))
  have h2 : ∑ j ∈ Finset.range n, ‖gammaRightCoeff a b j * Complex.exp ((a + j) * t)‖ ≤
      (∑ j ∈ Finset.range n, ‖gammaRightCoeff a b j‖) * Real.exp ((a.re + n - 1) * t) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' : (j + 1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)
    rw [norm_mul, norm_cexp_mul_ofReal, Complex.add_re, Complex.natCast_re]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)) (norm_nonneg _)
  rw [gammaRightFn_apply]
  exact ((norm_add_le _ _).trans (add_le_add h1 ((norm_sum_le _ _).trans h2))).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- Integrability of `t ↦ exp (-s * t) * gammaRightFn a b n t` on `ℝ` on
$\Omega_{\mathrm{Re}\,a + n - 1, \mathrm{Re}\,a + n}$ when `1 ≤ n`. -/
theorem integrable_cexp_neg_mul_gammaRightFn {a b s : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    {n : ℕ} (hn : 1 ≤ n) (hsL : a.re + n - 1 < s.re) (hsR : s.re < a.re + n) :
    Integrable (fun t : ℝ ↦ Complex.exp (-s * t) * gammaRightFn a b n t) volume := by
  obtain ⟨_, _, hbd₁⟩ := exists_bound_gammaRightFn_nonpos ha hb n
  obtain ⟨_, _, hbd₂⟩ := exists_bound_gammaRightFn_nonneg (b := b) ha hn
  exact integrable_cexp_neg_mul_of_bounds (continuous_gammaRightFn a b n) hbd₁ hbd₂ hsL hsR

/-- Right-strip bilateral Laplace integral of `gammaRightFn a b n` on
$\Omega_{\mathrm{Re}\,a + n - 1, \mathrm{Re}\,a + n}$ (`1 ≤ n`). -/
theorem integral_cexp_neg_mul_gammaRightFn {a b s : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    {n : ℕ} (hn : 1 ≤ n) (hsL : a.re + n - 1 < s.re) (hsR : s.re < a.re + n) :
    ∫ t : ℝ, Complex.exp (-s * t) * gammaRightFn a b n t = gammaQuotient a b s := by
  obtain ⟨_, _, hbd_R⟩ := exists_bound_gammaRightFn_nonpos (a := a) (b := b) ha hb n
  obtain ⟨_, _, hbd_R'⟩ := exists_bound_gammaRightFn_nonneg (b := b) ha hn
  obtain ⟨C_B, _, hbd_B⟩ := exists_bound_gammaBaseFn_nonneg a b
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbd_B0 : ∀ t : ℝ, 0 ≤ t → ‖gammaBaseFn a b t‖ ≤ C_B * Real.exp (0 * t) := fun t ht ↦
    (hbd_B t ht).trans_eq (by simp)
  have hdiff : ∀ t : ℝ, gammaRightFn a b n t - gammaBaseFn a b t =
      ∑ j ∈ Finset.range n, gammaRightCoeff a b j * Complex.exp ((a + j) * t) := fun t ↦ by
    rw [gammaRightFn_apply]; ring
  refine integral_cexp_neg_mul_bridge (y₀ := a.im) ha (continuous_gammaRightFn a b n)
    (continuous_gammaBaseFn a b) (continuous_gammaRightFn a b n) hbd_R hbd_B0 hbd_R hbd_R'
    (fun z ⟨⟨hz1, _⟩, hz3⟩ ↦ analyticAt_gammaQuotient_of_ne
      (fun k h ↦ by have := congrArg Complex.re h; simp at this
                    linarith [show 0 < z.re from hz1, Nat.cast_nonneg (α := ℝ) k])
      (fun k h ↦ by
        have := congrArg Complex.im h; simp at this; linarith [show a.im < z.im from hz3]))
    (fun z hz ↦ by
      rw [mem_verticalStrip_iff] at hz
      have hzL := EReal.coe_lt_coe_iff.1 hz.1; have hzR := EReal.coe_lt_coe_iff.1 hz.2
      refine analyticAt_gammaQuotient_of_ne
        (fun k h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k])
        (fun k h ↦ real_ne_nat_of_Ioo (a := (n : ℤ) - 1) (b := n) (by omega) (z.re - a.re)
          (by push_cast; linarith) (by push_cast; linarith) k
          (by have := congrArg Complex.re h; simp at this; linarith)))
    ⟨by linarith, by linarith⟩
    (fun z hz0 hza ↦ (add_sum_div_eq_of_re_lt hdiff
      (integrableOn_cexp_neg_mul_Iic (continuous_gammaRightFn a b n) hbd_R
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (integrable_cexp_neg_mul_gammaBaseFn ha hb hz0 hza)
      (fun j _ ↦ by simp; linarith [Nat.cast_nonneg (α := ℝ) j])).trans
      (integral_cexp_neg_mul_gammaBaseFn ha hb hz0 hza))
    (fun z hz ↦ by
      rw [mem_verticalStrip_iff] at hz
      have hzL := EReal.coe_lt_coe_iff.1 hz.1; have hzR := EReal.coe_lt_coe_iff.1 hz.2
      exact add_sum_div_eq_of_lt_re hdiff (integrable_cexp_neg_mul_gammaRightFn ha hb hn hzL hzR)
        (integrableOn_cexp_neg_mul_Ioi (continuous_gammaBaseFn a b) hbd_B0 (by linarith))
        (fun j hj ↦ by
          have : (j + 1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)
          simp; linarith))
    (fun _ _ ↦ by simp)
    (fun z hz ↦ by
      rw [mem_verticalStrip_iff] at hz
      exact ⟨by linarith [EReal.coe_lt_coe_iff.1 hz.1], EReal.coe_lt_coe_iff.1 hz.2⟩)
    hsL hsR

/-- Shifted bilateral Laplace representation of `gammaRightFn a b n` on
$\Omega_{\mathrm{Re}\,a + n - 1, \mathrm{Re}\,a + n}$ (`1 ≤ n`). -/
theorem gammaRightFn_hasBilateralLaplace {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    {n : ℕ} (hn : 1 ≤ n) :
    BilateralLaplace.HasBilateralLaplaceOnStrip (absContPrimitive (gammaRightFn a b n))
      ((a.re + n - 1 : ℝ) : EReal) ((a.re + n : ℝ) : EReal) (gammaQuotient a b) :=
  hasBilateralLaplaceOnStrip_of_integral (locallyIntegrable_gammaRightFn a b n)
    (fun _ hsL hsR ↦ integrable_cexp_neg_mul_gammaRightFn ha hb hn
      (EReal.coe_lt_coe_iff.1 hsL) (EReal.coe_lt_coe_iff.1 hsR))
    (fun _ hsL hsR ↦ integral_cexp_neg_mul_gammaRightFn ha hb hn
      (EReal.coe_lt_coe_iff.1 hsL) (EReal.coe_lt_coe_iff.1 hsR))

/-- Pointwise transition difference $f_{n+1}(t) - f_n(t)$ across the right pole $s = a + n$. -/
theorem gammaRightFn_succ_sub (a b : ℂ) (n : ℕ) (t : ℝ) :
    gammaRightFn a b (n + 1) t - gammaRightFn a b n t =
      gammaRightCoeff a b n * Complex.exp ((a + n) * t) := by
  simp only [gammaRightFn_apply, Finset.sum_range_succ]; ring

/-- Pointwise transition difference $f_{-n}(t) - f_{-n-1}(t)$ across the left pole $s = -n$
(Eq. (24)). -/
theorem gammaLeftFn_sub_succ (a b : ℂ) (n : ℕ) (t : ℝ) :
    gammaLeftFn a b n t - gammaLeftFn a b (n + 1) t =
      gammaLeftCoeff a b n * Complex.exp (-(n : ℂ) * t) := by
  simp only [gammaLeftFn_apply, Finset.sum_range_succ]; ring

private lemma isAbsContLaplacePair_of_strips {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    {L : EReal} {c : ℝ} {R : EReal} (hac : L < (c : EReal)) (hcb : (c : EReal) < R)
    (hl_loc : LocallyIntegrable f_l volume) (hr_loc : LocallyIntegrable f_r volume)
    (hl_rep : BilateralLaplace.HasBilateralLaplaceOnStrip (absContPrimitive f_l) L (c : EReal) F)
    (hr_rep : BilateralLaplace.HasBilateralLaplaceOnStrip (absContPrimitive f_r) (c : EReal) R F)
    (hmer : MeromorphicOn F (verticalStrip L R)) :
    IsAbsContLaplacePair F f_l f_r L c R where
  hac := hac; hcb := hcb; meromorphicOn := hmer; locInt_left := hl_loc; locInt_right := hr_loc
  rep_left s hs := by
    rw [mem_verticalStrip_iff] at hs
    exact (hasBilateralLaplace_absContPrimitive_iff hl_loc s (F s)).1
      ((BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).1 hl_rep s hs.1 hs.2)
  rep_right s hs := by
    rw [mem_verticalStrip_iff] at hs
    exact (hasBilateralLaplace_absContPrimitive_iff hr_loc s (F s)).1
      ((BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).1 hr_rep s hs.1 hs.2)

private lemma isAbsContLaplacePair_mono {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    {L L' : EReal} {c : ℝ} {R' R : EReal} (hp : IsAbsContLaplacePair F f_l f_r L c R)
    (hLL : L ≤ L') (hLc : L' < (c : EReal)) (hcR : (c : EReal) < R') (hRR : R' ≤ R) :
    IsAbsContLaplacePair F f_l f_r L' c R' where
  hac := hLc; hcb := hcR; locInt_left := hp.locInt_left; locInt_right := hp.locInt_right
  meromorphicOn s hs := hp.meromorphicOn s (by
    rw [mem_verticalStrip_iff] at hs ⊢; exact ⟨lt_of_le_of_lt hLL hs.1, lt_of_lt_of_le hs.2 hRR⟩)
  rep_left s hs := hp.rep_left s <| by
    rw [mem_verticalStrip_iff] at hs ⊢; exact ⟨lt_of_le_of_lt hLL hs.1, hs.2⟩
  rep_right s hs := hp.rep_right s <| by
    rw [mem_verticalStrip_iff] at hs ⊢; exact ⟨hs.1, lt_of_lt_of_le hs.2 hRR⟩

/-- `IsAbsContLaplacePair` for `(gammaLeftFn a b 1, gammaBaseFn a b)` across $\mathrm{Re}\,s = 0$
on $\Omega_{-1, \mathrm{Re}\,a}$. -/
theorem isAbsContLaplacePair_gammaQuotient_left_zero {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IsAbsContLaplacePair (gammaQuotient a b) (gammaLeftFn a b 1) (gammaBaseFn a b)
      ((-1 : ℝ) : EReal) 0 (a.re : EReal) :=
  isAbsContLaplacePair_of_strips (EReal.coe_lt_coe_iff.2 (by norm_num))
    (EReal.coe_lt_coe_iff.2 ha) (locallyIntegrable_gammaLeftFn a b 1)
    (locallyIntegrable_gammaBaseFn a b)
    (by simpa using gammaLeftFn_hasBilateralLaplace ha hb (n := 1) le_rfl)
    (by simpa using hasBilateralLaplaceOnStrip_gammaBaseFn ha hb)
    (meromorphicOn_gammaQuotient a b _)

/-- `IsAbsContLaplacePair` for `(gammaLeftFn a b (n + 1), gammaLeftFn a b n)` across
$\mathrm{Re}\,s = -n$ on $\Omega_{-n - 1, -n + 1}$ (`1 ≤ n`). -/
theorem isAbsContLaplacePair_gammaQuotient_left {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    {n : ℕ} (hn : 1 ≤ n) :
    IsAbsContLaplacePair (gammaQuotient a b) (gammaLeftFn a b (n + 1)) (gammaLeftFn a b n)
      ((-(n + 1 : ℝ) : ℝ) : EReal) (-(n : ℝ)) ((-(n : ℝ) + 1 : ℝ) : EReal) := by
  have hL : BilateralLaplace.HasBilateralLaplaceOnStrip (absContPrimitive (gammaLeftFn a b (n + 1)))
      ((-(n + 1 : ℝ) : ℝ) : EReal) ((-(n : ℝ) : ℝ) : EReal) (gammaQuotient a b) := by
    convert gammaLeftFn_hasBilateralLaplace ha hb (n := n + 1) (Nat.le_add_left 1 n) using 2 <;>
      (congr 1; push_cast; ring)
  exact isAbsContLaplacePair_of_strips (EReal.coe_lt_coe_iff.2 (by linarith))
    (EReal.coe_lt_coe_iff.2 (by linarith)) (locallyIntegrable_gammaLeftFn a b (n + 1))
    (locallyIntegrable_gammaLeftFn a b n) hL (gammaLeftFn_hasBilateralLaplace ha hb hn)
    (meromorphicOn_gammaQuotient a b _)

/-- `IsAbsContLaplacePair` for `(gammaBaseFn a b, gammaRightFn a b 1)` across
$\mathrm{Re}\,s = \mathrm{Re}\,a$ on $\Omega_{0, \mathrm{Re}\,a + 1}$. -/
theorem isAbsContLaplacePair_gammaQuotient_right_zero {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IsAbsContLaplacePair (gammaQuotient a b) (gammaBaseFn a b) (gammaRightFn a b 1)
      (0 : EReal) a.re ((a.re + 1 : ℝ) : EReal) := by
  have hR : BilateralLaplace.HasBilateralLaplaceOnStrip (absContPrimitive (gammaRightFn a b 1))
      (a.re : EReal) ((a.re + 1 : ℝ) : EReal) (gammaQuotient a b) := by
    have h := gammaRightFn_hasBilateralLaplace ha hb (n := 1) le_rfl
    rwa [show a.re + (1 : ℕ) - 1 = a.re by simp, show a.re + (1 : ℕ) = a.re + 1 by simp] at h
  exact isAbsContLaplacePair_of_strips (EReal.coe_lt_coe_iff.2 ha)
    (EReal.coe_lt_coe_iff.2 (by linarith)) (locallyIntegrable_gammaBaseFn a b)
    (locallyIntegrable_gammaRightFn a b 1) (hasBilateralLaplaceOnStrip_gammaBaseFn ha hb) hR
    (meromorphicOn_gammaQuotient a b _)

/-- `IsAbsContLaplacePair` for `(gammaRightFn a b n, gammaRightFn a b (n + 1))` across
$\mathrm{Re}\,s = \mathrm{Re}\,a + n$ on $\Omega_{\mathrm{Re}\,a + n - 1, \mathrm{Re}\,a + n + 1}$
(`1 ≤ n`). -/
theorem isAbsContLaplacePair_gammaQuotient_right {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    {n : ℕ} (hn : 1 ≤ n) :
    IsAbsContLaplacePair (gammaQuotient a b) (gammaRightFn a b n) (gammaRightFn a b (n + 1))
      ((a.re + n - 1 : ℝ) : EReal) (a.re + n) ((a.re + n + 1 : ℝ) : EReal) := by
  have hR : BilateralLaplace.HasBilateralLaplaceOnStrip
      (absContPrimitive (gammaRightFn a b (n + 1))) ((a.re + n : ℝ) : EReal)
      ((a.re + n + 1 : ℝ) : EReal) (gammaQuotient a b) := by
    have h := gammaRightFn_hasBilateralLaplace ha hb (n := n + 1) (Nat.le_add_left 1 n)
    rwa [show a.re + (n + 1 : ℕ) - 1 = a.re + n by push_cast; ring,
      show a.re + (n + 1 : ℕ) = a.re + n + 1 by push_cast; ring] at h
  exact isAbsContLaplacePair_of_strips (EReal.coe_lt_coe_iff.2 (by linarith))
    (EReal.coe_lt_coe_iff.2 (by linarith)) (locallyIntegrable_gammaRightFn a b n)
    (locallyIntegrable_gammaRightFn a b (n + 1)) (gammaRightFn_hasBilateralLaplace ha hb hn) hR
    (meromorphicOn_gammaQuotient a b _)

private lemma transition_of_singleton_simple_pole {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    {c δ p₀ : ℝ} {g : ℂ → ℂ} (hδ : 0 < δ)
    (hLP : IsAbsContLaplacePair F f_l f_r ((c - δ : ℝ) : EReal) c ((c + δ : ℝ) : EReal))
    (hPL : SatisfiesPLCondition F (c - δ) (c + δ))
    (hAn : ∀ s ∈ verticalStrip ((c - δ : ℝ) : EReal) ((c + δ : ℝ) : EReal),
      s ≠ (c : ℂ) + (p₀ : ℂ) * Complex.I → AnalyticAt ℂ F s)
    (hg_an : AnalyticAt ℂ g ((c : ℂ) + (p₀ : ℂ) * Complex.I))
    (hfg : F =ᶠ[𝓝[≠] ((c : ℂ) + (p₀ : ℂ) * Complex.I)]
      fun s ↦ (s - ((c : ℂ) + (p₀ : ℂ) * Complex.I))⁻¹ * g s)
    (hcont : Continuous fun t : ℝ ↦ f_r t - f_l t) (t : ℝ) :
    f_r t - f_l t =
      Complex.exp (((c : ℂ) + (p₀ : ℂ) * Complex.I) * t) * g ((c : ℂ) + (p₀ : ℂ) * Complex.I) := by
  obtain ⟨hgd_an, hL⟩ := laurent_of_nhdsNE_inv_mul hg_an hfg
  simpa using lem_transitionforfinite_of_separatrix (by linarith) (by linarith) hLP hPL
    (P := {p₀}) (fun s hs hp ↦ hAn s hs (hp p₀ (Finset.mem_singleton_self p₀)))
    (r := fun _ ↦ 1) (a_coeff := fun _ _ ↦ g ((c : ℂ) + (p₀ : ℂ) * Complex.I))
    (g := fun _ ↦ dslope g ((c : ℂ) + (p₀ : ℂ) * Complex.I))
    (fun p hp ↦ by rcases Finset.mem_singleton.1 hp with rfl; exact hgd_an)
    (fun p hp ↦ by rcases Finset.mem_singleton.1 hp with rfl; exact hL) hcont t

/-- Derivation of the left-pole transition identity (`eq:confluenttrans`) via
`lem_transitionforfinite_of_separatrix` and `satisfiesPLCondition_gammaQuotient` across `s = -n`.
-/
theorem gammaLeft_transition_formula {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (n : ℕ) (t : ℝ) :
    gammaLeftFn a b n t - gammaLeftFn a b (n + 1) t =
      Complex.exp (-(n : ℂ) * t) * gammaLeftCoeff a b n := by
  let δ : ℝ := min (1 / 2) (a.re / 2); let c : ℝ := -(n : ℝ)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos ha)
  have hδ12 : δ ≤ 1 / 2 := min_le_left _ _; have hδa : δ ≤ a.re / 2 := min_le_right _ _
  have hLP : IsAbsContLaplacePair (gammaQuotient a b) (gammaLeftFn a b (n + 1))
      (gammaLeftFn a b n) ((c - δ : ℝ) : EReal) c ((c + δ : ℝ) : EReal) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [c] using isAbsContLaplacePair_mono (isAbsContLaplacePair_gammaQuotient_left_zero ha hb)
        (EReal.coe_le_coe_iff.2 (by linarith)) (EReal.coe_lt_coe_iff.2 (by linarith : -δ < 0))
        (EReal.coe_lt_coe_iff.2 (by linarith : (0 : ℝ) < δ)) (EReal.coe_le_coe_iff.2 (by linarith))
    · exact isAbsContLaplacePair_mono (isAbsContLaplacePair_gammaQuotient_left ha hb hn)
        (EReal.coe_le_coe_iff.2 (by simp [c]; linarith)) (EReal.coe_lt_coe_iff.2 (by linarith))
        (EReal.coe_lt_coe_iff.2 (by linarith)) (EReal.coe_le_coe_iff.2 (by simp [c]; linarith))
  have hPL : SatisfiesPLCondition (gammaQuotient a b) (c - δ) (c + δ) :=
    satisfiesPLCondition_gammaQuotient (by linarith)
      (fun k ↦ ⟨fun h ↦ real_ne_nat_of_Ioo (a := n) (b := (n : ℤ) + 1) (by omega)
          (-(c - δ)) (by push_cast; linarith) (by push_cast; linarith) k (by linarith),
        fun h ↦ real_ne_nat_of_Ioo (a := (n : ℤ) - 1) (b := n) (by omega)
          (-(c + δ)) (by push_cast; linarith) (by push_cast; linarith) k (by linarith)⟩)
      (fun k ↦ ⟨fun _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k],
        fun _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]⟩)
  obtain ⟨g, hg_an, hg_val, _, hfg⟩ := gammaQuotient_near_neg_nat ha hb n
  have hca : (c : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = -(n : ℂ) := by simp [c]
  have htr := transition_of_singleton_simple_pole (p₀ := 0) hδ hLP hPL
    (fun s hs hp ↦ by
      rw [mem_verticalStrip_iff] at hs
      have hs1 := EReal.coe_lt_coe_iff.1 hs.1; have hs2 := EReal.coe_lt_coe_iff.1 hs.2
      refine analyticAt_gammaQuotient_of_ne (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      · have hkn := nat_eq_of_Ioo n k (-s.re) (by linarith) (by linarith)
          (by have := congrArg Complex.re hk; simp at this; linarith)
        subst hkn; exact hp (by rw [hca]; exact hk)
      · have := congrArg Complex.re hk; simp at this
        linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k])
    (by rwa [hca]) (by rwa [hca])
    ((continuous_gammaLeftFn a b n).sub (continuous_gammaLeftFn a b (n + 1))) t
  rwa [hca, hg_val] at htr

/-- Derivation of the right-pole transition identity via `lem_transitionforfinite_of_separatrix` and
`satisfiesPLCondition_gammaQuotient` across `s = a + n`. -/
theorem gammaRight_transition_formula {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (n : ℕ) (t : ℝ) :
    gammaRightFn a b (n + 1) t - gammaRightFn a b n t =
      Complex.exp ((a + n) * t) * gammaRightCoeff a b n := by
  let δ : ℝ := min (1 / 2) (a.re / 2); let c : ℝ := a.re + n
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos ha)
  have hδ12 : δ ≤ 1 / 2 := min_le_left _ _; have hδa : δ ≤ a.re / 2 := min_le_right _ _
  have hLP : IsAbsContLaplacePair (gammaQuotient a b) (gammaRightFn a b n)
      (gammaRightFn a b (n + 1)) ((c - δ : ℝ) : EReal) c ((c + δ : ℝ) : EReal) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [c] using isAbsContLaplacePair_mono
        (isAbsContLaplacePair_gammaQuotient_right_zero ha hb)
        (EReal.coe_le_coe_iff.2 (by linarith))
        (EReal.coe_lt_coe_iff.2 (by linarith : a.re - δ < a.re))
        (EReal.coe_lt_coe_iff.2 (by linarith : a.re < a.re + δ))
        (EReal.coe_le_coe_iff.2 (by linarith))
    · exact isAbsContLaplacePair_mono (isAbsContLaplacePair_gammaQuotient_right ha hb hn)
        (EReal.coe_le_coe_iff.2 (by simp [c]; linarith)) (EReal.coe_lt_coe_iff.2 (by linarith))
        (EReal.coe_lt_coe_iff.2 (by linarith)) (EReal.coe_le_coe_iff.2 (by simp [c]; linarith))
  have hPL : SatisfiesPLCondition (gammaQuotient a b) (c - δ) (c + δ) :=
    satisfiesPLCondition_gammaQuotient (by linarith)
      (fun k ↦ ⟨fun _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k],
        fun _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]⟩)
      (fun k ↦ ⟨fun h ↦ real_ne_nat_of_Ioo (a := (n : ℤ) - 1) (b := n) (by omega)
          (c - δ - a.re) (by push_cast; linarith) (by push_cast; linarith) k (by linarith),
        fun h ↦ real_ne_nat_of_Ioo (a := n) (b := (n : ℤ) + 1) (by omega)
          (c + δ - a.re) (by push_cast; linarith) (by push_cast; linarith) k (by linarith)⟩)
  obtain ⟨g, hg_an, hg_val, hfg⟩ := gammaQuotient_near_add_nat (b := b) ha n
  have hca : (c : ℂ) + (a.im : ℂ) * Complex.I = a + n := by apply Complex.ext <;> simp [c]
  have htr := transition_of_singleton_simple_pole (p₀ := a.im) hδ hLP hPL
    (fun s hs hp ↦ by
      rw [mem_verticalStrip_iff] at hs
      have hs1 := EReal.coe_lt_coe_iff.1 hs.1; have hs2 := EReal.coe_lt_coe_iff.1 hs.2
      refine analyticAt_gammaQuotient_of_ne (fun k hk ↦ by
        have := congrArg Complex.re hk; simp at this
        linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]) (fun k hk ↦ by
        have hkn := nat_eq_of_Ioo n k (s.re - a.re) (by linarith) (by linarith)
          (by have := congrArg Complex.re hk; simp at this; linarith)
        subst hkn; exact hp (by rw [hca]; exact hk)))
    (by rwa [hca]) (by rwa [hca])
    ((continuous_gammaRightFn a b (n + 1)).sub (continuous_gammaRightFn a b n)) t
  rwa [hca, hg_val] at htr

end Papers.arxiv_2604_04162
