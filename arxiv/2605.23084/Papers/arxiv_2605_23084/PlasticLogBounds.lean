module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Eric F. Bravo, Florian Luca,
   "Cullen and Woodall numbers in Padovan and Perrin sequences", arXiv:2605.23084v1,
   https://arxiv.org/abs/2605.23084v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
public import PaperLib.NumberTheory.DiophantineApproximation.MatveevThreeLogs
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2605_23084.PlasticField
public import TauCeti.FieldTheory.Minpoly.Primitive

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.MahlerMeasure

/-!
# Galois Conjugation, Logarithmic Proximity, and Matveev Threshold Bounds (`arXiv:2605.23084v1`)

Algebraic conjugation, $\mathbb{Q}$-linear independence of logarithms, logarithmic proximity
estimates, parameter dominance inequalities, and rational elimination of the Matveev--Newton and
Laurent--Mignotte--Nesterenko thresholds for Herbert Batte, Eric F. Bravo, and Florian Luca,
*Cullen and Woodall numbers in Padovan and Perrin sequences* (`arXiv:2605.23084v1`, 2026-05-21),
proved under standard Lean axioms:

- Correspondence of `NumberField.absLogHeight₁` with the paper's explicit primitive-polynomial
  Weil height formula.
- The $\mathbb{Q}$-algebra embedding $\sigma : \mathbb{Q}(\alpha) \to_{\mathbb{Q}} \mathbb{C}$
  sending $\alpha \mapsto \beta$ and $c_\alpha \mapsto c_\beta$, nonvanishing of the linear forms,
  $\mathbb{Q}$-linear independence of $(\log 2, \log(m / c_\alpha), \log \alpha)$ for all $m \ge 1$
  and of $(\log 2, \log m, \log \alpha)$ whenever $m$ has an odd prime factor, and multiplicative
  independence of $(2, \alpha)$.
- Sharp rational bounds on $\alpha$ and $\log \alpha$, logarithmic proximity for $|z - 1| <
  0.35 / 2^m$, and Matveev coefficient dominance for $m \ge 4$.
- Rational elimination of the three-logarithm Matveev and two-logarithm LMN upper-bound
  inequalities for all $m \ge 5.6 \times 10^{14}$ (Padovan--Woodall) and $m \ge 5.4 \times 10^{14}$
  (Perrin--Cullen).

## Main declarations

- `Papers.arxiv_2605_23084.absLogHeight₁_eq_paper_formula`.
- `Papers.arxiv_2605_23084.plasticToBetaHom`,
  `Papers.arxiv_2605_23084.plasticToBetaHom_alpha`,
  `Papers.arxiv_2605_23084.plasticToBetaHom_plasticC`.
- `Papers.arxiv_2605_23084.padovan_linearForm_ne_zero`,
  `Papers.arxiv_2605_23084.perrin_linearForm_ne_zero`,
  `Papers.arxiv_2605_23084.linearIndependent_log_padovan`,
  `Papers.arxiv_2605_23084.linearIndependent_log_perrin_of_odd_prime`,
  `Papers.arxiv_2605_23084.isMulIndepPair_two_plasticAlpha`.
- `Papers.arxiv_2605_23084.abs_log_lt_two_zpow_neg`,
  `Papers.arxiv_2605_23084.log_abs_lt_neg_mul_log_two`,
  `Papers.arxiv_2605_23084.plasticAlpha_lt_tight`,
  `Papers.arxiv_2605_23084.log_plasticAlpha_lt`,
  `Papers.arxiv_2605_23084.log_plasticAlpha_gt`.
- `Papers.arxiv_2605_23084.three_mul_log_add_log_23_div_le`,
  `Papers.arxiv_2605_23084.log_natCast_div_log_two_le`,
  `Papers.arxiv_2605_23084.mul_log_plasticAlpha_div_three_log_two_le`,
  `Papers.arxiv_2605_23084.abs_log_natCast_div_plasticC_le`.
- `Papers.arxiv_2605_23084.matveev_bound_padovan_lt_self`,
  `Papers.arxiv_2605_23084.matveev_bound_perrin_lt_self`,
  `Papers.arxiv_2605_23084.lmn_bound_perrin_two_pow_lt_self`.

## Source correspondence

- `Cullen_and_Woodall_numbers_in_Padovan_and_Perrin_sequences.tex`
  (§2.3 `\label{def}`, §3.1 `\label{E5}`--`\label{E2}`, §4.1 `\label{E8}`--`\label{E4}`):
  Definition 2.17 Weil height formula, Galois conjugation nonvanishing arguments, logarithmic
  proximity inequalities, Matveev parameter bounds, and threshold elimination at
  $5.6 \times 10^{14}$ and $5.4 \times 10^{14}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23084

open Polynomial

/-! ### Explicit Weil Height Formula -/

private lemma log_max_one_norm_eq (z : ℂ) :
    Real.log (max 1 ‖z‖) = max (Real.log ‖z‖) 0 := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · rw [max_eq_left hz, Real.log_one]
    rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
    · simp [← h0]
    · exact (max_eq_right (Real.log_nonpos hpos.le hz)).symm
  · rw [max_eq_right hz.le]
    exact (max_eq_left (Real.log_pos hz).le).symm

private lemma prod_max_one_norm_pos_and_log (s : Multiset ℂ) :
    0 < (s.map fun z ↦ max 1 ‖z‖).prod ∧
      Real.log ((s.map fun z ↦ max 1 ‖z‖).prod) =
        (s.map fun z ↦ max (Real.log ‖z‖) 0).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha : 0 < max 1 ‖a‖ := zero_lt_one.trans_le (le_max_left 1 ‖a‖)
    refine ⟨mul_pos ha ih.1, ?_⟩
    rw [Real.log_mul ha.ne' ih.1.ne', log_max_one_norm_eq, ih.2]

/-- Explicit expression of the absolute logarithmic Weil height in terms of the leading
coefficient of the primitive minimal polynomial and the complex conjugate roots. -/
theorem absLogHeight₁_eq_paper_formula {F : Type*} [Field F] [CharZero F] {η : F}
    (hη : IsAlgebraic ℚ η) :
    NumberField.absLogHeight₁ η =
      (Real.log |(TauCeti.primitiveMinpoly η).leadingCoeff| +
        (((minpoly ℚ η).aroots ℂ).map fun z ↦ max (Real.log ‖z‖) 0).sum) /
        (minpoly ℚ η).natDegree := by
  have hdeg_pos : 0 < (minpoly ℚ η).natDegree := minpoly.natDegree_pos hη.isIntegral
  have hdeg_ne : ((minpoly ℚ η).natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
  have hlc_int_pos : 0 < (TauCeti.primitiveMinpoly η).leadingCoeff :=
    TauCeti.leadingCoeff_primitiveMinpoly_pos η
  have hlc_pos : 0 < ((TauCeti.primitiveMinpoly η).leadingCoeff : ℝ) :=
    Int.cast_pos.mpr hlc_int_pos
  have hprod := prod_max_one_norm_pos_and_log ((minpoly ℚ η).aroots ℂ)
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ η
  rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod,
    Real.log_mul hlc_pos.ne' hprod.1.ne', hprod.2] at hlog
  have habs :
      Real.log |(TauCeti.primitiveMinpoly η).leadingCoeff| =
        Real.log ((TauCeti.primitiveMinpoly η).leadingCoeff : ℝ) := by
    congr 1
    exact_mod_cast abs_of_pos hlc_int_pos
  rw [eq_div_iff hdeg_ne, habs]
  linarith

/-! ### Galois Conjugation and Linear-Form Nonvanishing -/

private theorem aeval_padovanBeta_minpoly_gen :
    Polynomial.aeval padovanBeta
      (minpoly ℚ (IntermediateField.adjoin.powerBasis isIntegral_plasticAlpha).gen) = 0 := by
  let gen := (IntermediateField.adjoin.powerBasis isIntegral_plasticAlpha).gen
  have hmin : minpoly ℚ gen = phiPoly := by
    refine (minpoly.eq_of_irreducible_of_monic phiPoly_irreducible ?_ phiPoly_monic).symm
    apply Subtype.ext
    have hg : (gen : ℝ) = plasticAlpha := by
      simp [gen, IntermediateField.adjoin.powerBasis_gen]
    simp only [phiPoly_def, map_sub, map_pow, Polynomial.aeval_X, map_one]
    push_cast
    rw [hg]
    linarith [plasticAlpha_cube]
  rw [hmin, phiPoly_def]
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  linear_combination padovanBeta_cube

/-- The $\mathbb{Q}$-algebra homomorphism $\sigma : \mathbb{Q}(\alpha) \to_{\mathbb{Q}}
\mathbb{C}$ sending the real plastic root $\alpha$ to its complex conjugate root $\beta$. -/
noncomputable def plasticToBetaHom : plasticField →ₐ[ℚ] ℂ :=
  ((IntermediateField.adjoin.powerBasis isIntegral_plasticAlpha).lift
    padovanBeta aeval_padovanBeta_minpoly_gen).comp
    (IntermediateField.equivOfEq plasticField_def).toAlgHom

/-- `plasticToBetaHom` maps $\alpha \in \mathbb{Q}(\alpha)$ to $\beta$. -/
@[simp]
theorem plasticToBetaHom_alpha :
    plasticToBetaHom ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩ = padovanBeta := by
  rw [plasticToBetaHom, AlgHom.comp_apply]
  have hgen :
      (IntermediateField.equivOfEq plasticField_def).toAlgHom
          ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩ =
        (IntermediateField.adjoin.powerBasis isIntegral_plasticAlpha).gen := by
    apply Subtype.ext
    simp [IntermediateField.adjoin.powerBasis_gen]
  rw [hgen, PowerBasis.lift_gen]

/-- `plasticToBetaHom` maps $c_\alpha \in \mathbb{Q}(\alpha)$ to $c_\beta$. -/
@[simp]
theorem plasticToBetaHom_plasticC :
    plasticToBetaHom ⟨plasticC, plasticC_mem_plasticField⟩ = padovanC padovanBeta := by
  let αK : plasticField := ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩
  have hcK : (⟨plasticC, plasticC_mem_plasticField⟩ : plasticField) =
      (αK ^ 2 + αK) / (3 * αK ^ 2 - 1) := by
    apply Subtype.ext
    push_cast [αK]
    exact plasticC_def
  rw [hcK, map_div₀, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    plasticToBetaHom_alpha, padovanC_def]

/-- Nonvanishing of the three-logarithm linear form in the Padovan--Woodall equation for
$m \ge 4$. -/
theorem padovan_linearForm_ne_zero {m n : ℕ} (hm : 4 ≤ m) :
    (m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / plasticC) -
      (n : ℝ) * Real.log plasticAlpha ≠ 0 := by
  intro h0
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hdiv_pos : 0 < (m : ℝ) / plasticC := div_pos hm_pos plasticC_pos
  have heq :
      (m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / plasticC) =
        (n : ℝ) * Real.log plasticAlpha := sub_eq_zero.mp h0
  have hexp := congrArg Real.exp heq
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_log hdiv_pos, Real.exp_nat_mul, Real.exp_log plasticAlpha_pos] at hexp
  have hreal : plasticC * plasticAlpha ^ n = (m : ℝ) * (2 : ℝ) ^ m := by
    have hc_ne : plasticC ≠ 0 := plasticC_pos.ne'
    calc plasticC * plasticAlpha ^ n
        = plasticC * ((2 : ℝ) ^ m * ((m : ℝ) / plasticC)) := by rw [hexp]
      _ = (m : ℝ) * (2 : ℝ) ^ m := by field_simp [hc_ne]
  let αK : plasticField := ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩
  let cK : plasticField := ⟨plasticC, plasticC_mem_plasticField⟩
  have hfield : cK * αK ^ n = (m : plasticField) * (2 : plasticField) ^ m := by
    apply Subtype.ext
    push_cast [αK, cK]
    exact hreal
  have hbeta := congrArg plasticToBetaHom hfield
  simp only [map_mul, map_pow, map_natCast, map_ofNat,
    plasticToBetaHom_plasticC, plasticToBetaHom_alpha, αK, cK] at hbeta
  have hnorm := congrArg norm hbeta
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_ofNat] at hnorm
  have hpow_le : ‖padovanBeta‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (norm_padovanBeta_lt.le.trans (by norm_num))
  have hlhs_lt : ‖padovanC padovanBeta‖ * ‖padovanBeta‖ ^ n < 0.25 := by
    calc ‖padovanC padovanBeta‖ * ‖padovanBeta‖ ^ n
        ≤ ‖padovanC padovanBeta‖ * 1 :=
          mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
      _ < 0.25 := by linarith [norm_padovanC_padovanBeta_lt]
  have hm_ge : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h2_ge : (16 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hrhs_ge : (64 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ m := by nlinarith
  linarith

/-- Nonvanishing of the three-logarithm linear form in the Perrin--Cullen equation for
$m \ge 1$. -/
theorem perrin_linearForm_ne_zero {m n : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.log 2 + Real.log (m : ℝ) - (n : ℝ) * Real.log plasticAlpha ≠ 0 := by
  intro h0
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have heq : (m : ℝ) * Real.log 2 + Real.log (m : ℝ) = (n : ℝ) * Real.log plasticAlpha :=
    sub_eq_zero.mp h0
  have hexp := congrArg Real.exp heq
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_log hm_pos, Real.exp_nat_mul, Real.exp_log plasticAlpha_pos] at hexp
  let αK : plasticField := ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩
  have hfield : αK ^ n = (m : plasticField) * (2 : plasticField) ^ m := by
    apply Subtype.ext
    push_cast [αK]
    change plasticAlpha ^ n = (m : ℝ) * (2 : ℝ) ^ m
    linarith [hexp]
  have hbeta := congrArg plasticToBetaHom hfield
  simp only [map_pow, map_mul, map_natCast, map_ofNat, plasticToBetaHom_alpha, αK] at hbeta
  have hnorm := congrArg norm hbeta
  rw [norm_pow, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_ofNat] at hnorm
  have hlhs_le : ‖padovanBeta‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (norm_padovanBeta_lt.le.trans (by norm_num))
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hrhs_ge : (2 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ m := by nlinarith
  linarith

/-! ### Logarithmic Proximity -/

/-- Logarithmic proximity estimate: if $m \ge 1$ and $|z - 1| < 0.35 / 2^m$, then
$|\log z| < 2^{-m}$. -/
theorem abs_log_lt_two_zpow_neg {z : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hz : |z - 1| < 0.35 / (2 : ℝ) ^ m) :
    |Real.log z| < (2 : ℝ) ^ (-(m : ℤ)) := by
  have h2m_pos : 0 < (2 : ℝ) ^ m := by positivity
  have h2m_ge : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hdiv_le : 0.35 / (2 : ℝ) ^ m ≤ 0.175 := by
    rw [div_le_iff₀ h2m_pos]
    linarith
  have hz_abs := abs_lt.mp hz
  have hz_gt : 0.825 < z := by linarith
  have hz_pos : 0 < z := by linarith
  rw [zpow_neg, zpow_natCast, ← one_div]
  rcases le_or_gt 1 z with hz1 | hz1
  · rw [abs_of_nonneg (Real.log_nonneg hz1)]
    calc Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz_pos
      _ < 0.35 / (2 : ℝ) ^ m := hz_abs.2
      _ < 1 / (2 : ℝ) ^ m := div_lt_div_of_pos_right (by norm_num) h2m_pos
  · rw [abs_of_nonpos (Real.log_nonpos hz_pos.le hz1.le), ← Real.log_inv]
    have hinv_sub : z⁻¹ - 1 = (1 - z) / z := by field_simp [hz_pos.ne']
    have h1z_pos : 0 < 1 - z := by linarith
    calc Real.log z⁻¹ ≤ z⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hz_pos)
      _ = (1 - z) / z := hinv_sub
      _ < (0.35 / (2 : ℝ) ^ m) / 0.825 := by
        exact (div_lt_div_of_pos_left h1z_pos (by norm_num) hz_gt).trans
          (div_lt_div_of_pos_right (by linarith [hz_abs.1]) (by norm_num))
      _ < 1 / (2 : ℝ) ^ m := by
        rw [div_right_comm]
        exact div_lt_div_of_pos_right (by norm_num) h2m_pos

/-- Logarithmic upper bound $\log |\Lambda| < -m \log 2$ from $|\Lambda| < 2^{-m}$ for nonzero
$\Lambda$. -/
theorem log_abs_lt_neg_mul_log_two {Λ : ℝ} {m : ℕ} (hΛ : Λ ≠ 0)
    (h : |Λ| < (2 : ℝ) ^ (-(m : ℤ))) :
    Real.log |Λ| < -(m : ℝ) * Real.log 2 := by
  have hlog := Real.log_lt_log (abs_pos.mpr hΛ) h
  simpa [Real.log_zpow] using hlog

/-! ### Tight Bounds on $\alpha$, $\log \alpha$, and Matveev Parameters -/

/-- Tight rational upper bound $\alpha < 1.324718$. -/
theorem plasticAlpha_lt_tight : plasticAlpha < 1.324718 := by
  by_contra hge
  push Not at hge
  have hcube := plasticAlpha_cube
  have hval : (0 : ℝ) < 1.324718 ^ 3 - 1.324718 - 1 := by norm_num
  have hdiff :
      (plasticAlpha ^ 3 - plasticAlpha - 1) - (1.324718 ^ 3 - 1.324718 - 1) =
        (plasticAlpha - 1.324718) *
          (plasticAlpha ^ 2 + 1.324718 * plasticAlpha + 1.324718 ^ 2 - 1) := by ring
  have hfac_pos : 0 < plasticAlpha ^ 2 + 1.324718 * plasticAlpha + 1.324718 ^ 2 - 1 := by
    nlinarith
  have hnonneg :
      0 ≤ (plasticAlpha - 1.324718) *
        (plasticAlpha ^ 2 + 1.324718 * plasticAlpha + 1.324718 ^ 2 - 1) :=
    mul_nonneg (sub_nonneg.mpr hge) hfac_pos.le
  linarith

/-- Rational upper bound $\log \alpha < 28121 / 100000$. -/
theorem log_plasticAlpha_lt : Real.log plasticAlpha < 28121 / 100000 := by
  have hsum : (1.324718 : ℝ) ≤
      ∑ i ∈ Finset.range 7, (28121 / 100000 : ℝ) ^ i / i.factorial := by
    norm_num [Finset.sum_range_succ]
  have hexp : plasticAlpha < Real.exp (28121 / 100000) :=
    plasticAlpha_lt_tight.trans_le
      (hsum.trans (Real.sum_le_exp_of_nonneg (by norm_num) 7))
  have hlog := Real.log_lt_log plasticAlpha_pos hexp
  simpa [Real.log_exp] using hlog

/-- Rational lower bound $0.28 < \log \alpha$. -/
theorem log_plasticAlpha_gt : 0.28 < Real.log plasticAlpha := by
  have hbound := Real.exp_bound' (x := (0.28 : ℝ)) (by norm_num) (by norm_num)
    (n := 5) (by decide)
  have hlt : Real.exp 0.28 < 1.324717 := by
    refine hbound.trans_lt ?_
    norm_num [Finset.sum_range_succ]
  have hexp : Real.exp 0.28 < plasticAlpha := hlt.trans plasticAlpha_bounds.1
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp
  simpa [Real.log_exp] using hlog

private lemma mul_twenty_three_cube_le_eight_pow {m : ℕ} (hm : 4 ≤ m) :
    23 * m ^ 3 ≤ 8 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) ^ 3 ≤ 8 * k ^ 3 := by
      have hk2 : 4 * k ≤ k ^ 2 := by nlinarith
      have hk3 : 4 * k ^ 2 ≤ k ^ 3 := by nlinarith
      nlinarith
    calc 23 * (k + 1) ^ 3 ≤ 23 * (8 * k ^ 3) := Nat.mul_le_mul_left 23 hstep
      _ = 8 * (23 * k ^ 3) := by ring
      _ ≤ 8 * 8 ^ k := Nat.mul_le_mul_left 8 ih
      _ = 8 ^ (k + 1) := by ring

/-- Matveev coefficient dominance $(3 \log m + \log 23) / (3 \log 2) \le m$ for $m \ge 4$. -/
theorem three_mul_log_add_log_23_div_le {m : ℕ} (hm : 4 ≤ m) :
    (3 * Real.log (m : ℝ) + Real.log 23) / (3 * Real.log 2) ≤ (m : ℝ) := by
  have hlog2_pos : 0 < 3 * Real.log 2 := by positivity
  rw [div_le_iff₀ hlog2_pos]
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hnat : (23 : ℝ) * (m : ℝ) ^ 3 ≤ (8 : ℝ) ^ m := by
    exact_mod_cast mul_twenty_three_cube_le_eight_pow hm
  have hlog := Real.log_le_log (by positivity) hnat
  have hlhs : Real.log ((23 : ℝ) * (m : ℝ) ^ 3) = 3 * Real.log (m : ℝ) + Real.log 23 := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 3 hm_pos.ne'), Real.log_pow]
    ring
  have hrhs : Real.log ((8 : ℝ) ^ m) = (m : ℝ) * (3 * Real.log 2) := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [Real.log_pow, h8, Real.log_pow]
    ring
  linarith

/-- Matveev coefficient dominance $(\log m) / (\log 2) \le m$ for $m \ge 1$. -/
theorem log_natCast_div_log_two_le {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m : ℝ) / Real.log 2 ≤ (m : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2_pos]
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hle : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast m.lt_two_pow_self.le
  have hlog := Real.log_le_log hm_pos hle
  simpa [Real.log_pow] using hlog

/-- Matveev coefficient dominance $n \log \alpha / (3 \log 2) \le m$ for $m \ge 1$ and
$n < 4 m + 2$. -/
theorem mul_log_plasticAlpha_div_three_log_two_le {m n : ℕ} (hm : 1 ≤ m)
    (hn : n < 4 * m + 2) :
    (n : ℝ) * Real.log plasticAlpha / (3 * Real.log 2) ≤ (m : ℝ) := by
  have hlog2_pos : 0 < 3 * Real.log 2 := by positivity
  rw [div_le_iff₀ hlog2_pos]
  have hn_cast : (n : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 5 * m)
  have hα_pos : 0 < Real.log plasticAlpha := Real.log_pos one_lt_plasticAlpha
  calc (n : ℝ) * Real.log plasticAlpha
      ≤ (5 * (m : ℝ)) * Real.log plasticAlpha :=
        mul_le_mul_of_nonneg_right hn_cast hα_pos.le
    _ ≤ (5 * (m : ℝ)) * (28121 / 100000) :=
        mul_le_mul_of_nonneg_left log_plasticAlpha_lt.le (by positivity)
    _ ≤ (m : ℝ) * (3 * 0.6931471803) := by nlinarith
    _ ≤ (m : ℝ) * (3 * Real.log 2) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg m)

/-- Upper bound $|\log (m / c_\alpha)| \le 3 \log m + \log 23$ for $m \ge 1$. -/
theorem abs_log_natCast_div_plasticC_le {m : ℕ} (hm : 1 ≤ m) :
    |Real.log ((m : ℝ) / plasticC)| ≤ 3 * Real.log (m : ℝ) + Real.log 23 := by
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := zero_lt_one.trans_le hm_ge1
  have hdiv_ge1 : 1 ≤ (m : ℝ) / plasticC := by
    rw [one_le_div plasticC_pos]
    exact plasticC_lt_one.le.trans hm_ge1
  rw [abs_of_nonneg (Real.log_nonneg hdiv_ge1), div_eq_mul_inv,
    Real.log_mul hm_pos.ne' (inv_ne_zero plasticC_pos.ne')]
  have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  have hinv_le : plasticC⁻¹ ≤ 23 := by
    rw [inv_le_comm₀ plasticC_pos (by norm_num)]
    linarith [plasticC_bounds.1]
  have hlogc_le : Real.log plasticC⁻¹ ≤ Real.log 23 :=
    Real.log_le_log (inv_pos.mpr plasticC_pos) hinv_le
  linarith

/-! ### Rational Elimination of the Matveev--Newton Thresholds -/

private lemma log_le_of_div_two_pow_le {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (k : ℕ)
    (hy : x / (2 : ℝ) ^ k ≤ ∑ i ∈ Finset.range 7, r ^ i / i.factorial) :
    Real.log x ≤ (k : ℝ) * (6931471808 / 10000000000) + r := by
  have h2k_pos : 0 < (2 : ℝ) ^ k := by positivity
  have hexp : x / (2 : ℝ) ^ k ≤ Real.exp r := hy.trans (Real.sum_le_exp_of_nonneg hr 7)
  have hlog := Real.log_le_log (div_pos hx h2k_pos) hexp
  rw [Real.log_div hx.ne' h2k_pos.ne', Real.log_pow, Real.log_exp] at hlog
  have hl2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (6931471808 / 10000000000) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg k)
  linarith

private lemma log_three_mul_exp_one_le :
    Real.log (3 * Real.exp 1) ≤ 1 + 6931471808 / 10000000000 + 10137 / 25000 := by
  have hl3 : Real.log 3 ≤ (1 : ℕ) * (6931471808 / 10000000000) + 10137 / 25000 :=
    log_le_of_div_two_pow_le (by norm_num) (by norm_num) 1 (by norm_num [Finset.sum_range_succ])
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp]
  norm_num at hl3 ⊢
  linarith

private lemma matveevThreeKappa_three_one_le :
    PaperLib.Complex.matveevThreeKappa 3 1 ≤
      11796480 * (27182818286 / 10000000000 : ℝ) ^ 4 *
        (26.25 + 4 * (6931471808 / 10000000000) + 16593 / 100000) := by
  rw [PaperLib.Complex.matveevThreeKappa_def]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_lt : Real.exp 1 ≤ 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have h3e_eq : Real.exp 1 * (3 : ℝ) = 3 * Real.exp 1 := by ring
  have hl3e_pos : 0 < Real.log (3 * Real.exp 1) := by
    refine Real.log_pos ?_
    linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
  have h9_le :
      (3 : ℝ) ^ 2 * Real.log (Real.exp 1 * (3 : ℝ)) ≤
        9 * (1 + 6931471808 / 10000000000 + 10137 / 25000) := by
    rw [h3e_eq]
    linarith [log_three_mul_exp_one_le]
  have hlog9_hi :
      Real.log (9 * (1 + 6931471808 / 10000000000 + 10137 / 25000 : ℝ)) ≤
        (4 : ℕ) * (6931471808 / 10000000000) + 16593 / 100000 :=
    log_le_of_div_two_pow_le (by norm_num) (by norm_num) 4 (by norm_num [Finset.sum_range_succ])
  have hlog_part :
      26.25 + Real.log ((3 : ℝ) ^ 2 * Real.log (Real.exp 1 * (3 : ℝ))) ≤
        26.25 + 4 * (6931471808 / 10000000000) + 16593 / 100000 := by
    have hpos : 0 < (3 : ℝ) ^ 2 * Real.log (Real.exp 1 * (3 : ℝ)) := by
      rw [h3e_eq]
      positivity
    have hmon := Real.log_le_log hpos h9_le
    norm_num at hlog9_hi ⊢
    linarith
  have hpref_eq :
      5 * (16 : ℝ) ^ 5 / (6 * (1 : ℕ)) * Real.exp 1 ^ 3 * (7 + 2 * (1 : ℕ)) *
          (3 * Real.exp 1 / 2) ^ 1 =
        11796480 * Real.exp 1 ^ 4 := by push_cast; ring
  rw [hpref_eq]
  have he4_le : Real.exp 1 ^ 4 ≤ (27182818286 / 10000000000 : ℝ) ^ 4 :=
    pow_le_pow_left₀ he_pos.le he_lt 4
  have hge1 : 1 ≤ (3 : ℝ) ^ 2 * Real.log (Real.exp 1 * (3 : ℝ)) := by
    rw [h3e_eq, Real.log_mul (by norm_num) he_pos.ne', Real.log_exp]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hpart_pos : 0 ≤ 26.25 + Real.log ((3 : ℝ) ^ 2 * Real.log (Real.exp 1 * (3 : ℝ))) :=
    add_nonneg (by norm_num) (Real.log_nonneg hge1)
  exact mul_le_mul (mul_le_mul_of_nonneg_left he4_le (by norm_num)) hlog_part hpart_pos
    (by positivity)

private lemma log_twenty_three_le :
    Real.log 23 ≤ 4 * (6931471808 / 10000000000) + 9073 / 25000 := by
  have h := log_le_of_div_two_pow_le (x := 23) (r := 9073 / 25000)
    (by norm_num) (by norm_num) 4 (by norm_num [Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

private lemma log_arg_le_of_div_two_pow_le {m₀ r : ℝ} (hm₀ : 0 < m₀) (hr : 0 ≤ r)
    (hy : 4.5 * m₀ * (1 + 6931471808 / 10000000000 + 10137 / 25000) / (2 : ℝ) ^ 52 ≤
      ∑ i ∈ Finset.range 7, r ^ i / i.factorial) :
    Real.log (4.5 * Real.exp 1 * m₀ * Real.log (3 * Real.exp 1)) ≤
      1 + 52 * (6931471808 / 10000000000) + r := by
  have hl3e_pos : 0 < Real.log (3 * Real.exp 1) := by
    refine Real.log_pos ?_
    linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
  have hsplit :
      4.5 * Real.exp 1 * m₀ * Real.log (3 * Real.exp 1) =
        Real.exp 1 * (4.5 * m₀ * Real.log (3 * Real.exp 1)) := by ring
  rw [hsplit, Real.log_mul (Real.exp_ne_zero 1) (by positivity), Real.log_exp]
  have hsub_le :
      4.5 * m₀ * Real.log (3 * Real.exp 1) ≤
        4.5 * m₀ * (1 + 6931471808 / 10000000000 + 10137 / 25000) :=
    mul_le_mul_of_nonneg_left log_three_mul_exp_one_le (by positivity)
  have hhi := log_le_of_div_two_pow_le (by positivity) hr 52 hy
  have hmon := Real.log_le_log (by positivity) hsub_le
  norm_num at hhi ⊢
  linarith

private lemma log_arg_nonneg {m : ℝ} (hm : 1 ≤ m) :
    0 ≤ Real.log (4.5 * Real.exp 1 * m * Real.log (3 * Real.exp 1)) := by
  refine Real.log_nonneg ?_
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hl3e : (1 : ℝ) ≤ Real.log (3 * Real.exp 1) := by
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
  calc (1 : ℝ) ≤ 4.5 * 1 * 1 * 1 := by norm_num
    _ ≤ 4.5 * Real.exp 1 * m * Real.log (3 * Real.exp 1) := by gcongr

private lemma cube_root_decomp {m m₀ : ℝ} (hm₀ : 0 < m₀) (hm : m₀ ≤ m) :
    ∃ y : ℝ, 0 ≤ y ∧ m = m₀ * (1 + y) ^ 3 ∧
      Real.log m ≤ Real.log m₀ + 3 * y ∧
      Real.log (4.5 * Real.exp 1 * m * Real.log (3 * Real.exp 1)) ≤
        Real.log (4.5 * Real.exp 1 * m₀ * Real.log (3 * Real.exp 1)) + 3 * y := by
  have hdiv_ge : 1 ≤ m / m₀ := (one_le_div hm₀).mpr hm
  have hdiv_pos : 0 < m / m₀ := zero_lt_one.trans_le hdiv_ge
  let u : ℝ := (m / m₀) ^ ((1 : ℝ) / 3)
  have hu_ge : 1 ≤ u := Real.one_le_rpow hdiv_ge (by norm_num)
  have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge
  have hu_cube : u ^ 3 = m / m₀ := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hdiv_pos.le]
    norm_num
  have hm_eq : m = m₀ * u ^ 3 := by rw [hu_cube, mul_div_cancel₀ m hm₀.ne']
  have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  refine ⟨u - 1, sub_nonneg.mpr hu_ge, by rw [add_sub_cancel, hm_eq], ?_, ?_⟩
  · rw [hm_eq, Real.log_mul hm₀.ne' (pow_ne_zero 3 hu_pos.ne'), Real.log_pow]
    push_cast
    linarith
  · have hl3e_pos : 0 < Real.log (3 * Real.exp 1) := by
      refine Real.log_pos ?_
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
    have hbase_pos : 0 < 4.5 * Real.exp 1 * m₀ * Real.log (3 * Real.exp 1) := by positivity
    have harg_eq :
        4.5 * Real.exp 1 * m * Real.log (3 * Real.exp 1) =
          (4.5 * Real.exp 1 * m₀ * Real.log (3 * Real.exp 1)) * u ^ 3 := by
      rw [hm_eq]; ring
    rw [harg_eq, Real.log_mul hbase_pos.ne' (pow_ne_zero 3 hu_pos.ne'), Real.log_pow]
    push_cast
    linarith

/-- Elimination of the Padovan--Woodall Matveev upper-bound inequality: for all real
$m \ge 5.6 \times 10^{14}$, the Matveev right-hand side is strictly less than $m$. -/
theorem matveev_bound_padovan_lt_self {m : ℝ} (hm : 5.6 * (10 : ℝ) ^ 14 ≤ m) :
    27 * PaperLib.Complex.matveevThreeKappa 3 1 * Real.log plasticAlpha *
      (3 * Real.log m + Real.log 23) *
      Real.log (4.5 * Real.exp 1 * m * Real.log (3 * Real.exp 1)) < m := by
  have hmP_pos : (0 : ℝ) < 5.6 * (10 : ℝ) ^ 14 := by positivity
  rcases cube_root_decomp hmP_pos hm with ⟨y, hy_nonneg, hm_eq, hlogm, hlogarg⟩
  have hlog_mP :
      Real.log (5.6 * (10 : ℝ) ^ 14) ≤ 48 * (6931471808 / 10000000000) + 68791 / 100000 := by
    have h := log_le_of_div_two_pow_le hmP_pos (r := 68791 / 100000) (by norm_num) 48
      (by norm_num [Finset.sum_range_succ])
    norm_num at h ⊢
    exact h
  have hlog_argP :
      Real.log (4.5 * Real.exp 1 * (5.6 * (10 : ℝ) ^ 14) * Real.log (3 * Real.exp 1)) ≤
        1 + 52 * (6931471808 / 10000000000) + 4017 / 25000 :=
    log_arg_le_of_div_two_pow_le hmP_pos (by norm_num) (by norm_num [Finset.sum_range_succ])
  let C_hi : ℝ :=
    27 * (11796480 * (27182818286 / 10000000000 : ℝ) ^ 4 *
      (26.25 + 4 * (6931471808 / 10000000000) + 16593 / 100000)) * (28121 / 100000)
  let L1_hi : ℝ :=
    3 * (48 * (6931471808 / 10000000000) + 68791 / 100000) +
      (4 * (6931471808 / 10000000000) + 9073 / 25000)
  let L2_hi : ℝ := 1 + 52 * (6931471808 / 10000000000) + 4017 / 25000
  have hα_pos : 0 < Real.log plasticAlpha := Real.log_pos one_lt_plasticAlpha
  have hC_le : 27 * PaperLib.Complex.matveevThreeKappa 3 1 * Real.log plasticAlpha ≤ C_hi :=
    mul_le_mul (mul_le_mul_of_nonneg_left matveevThreeKappa_three_one_le (by norm_num))
      log_plasticAlpha_lt.le hα_pos.le (by positivity)
  have hm_ge1 : 1 ≤ m := by linarith
  have hL1_nonneg : 0 ≤ 3 * Real.log m + Real.log 23 :=
    add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hm_ge1))
      (Real.log_nonneg (by norm_num))
  have hL1_le : 3 * Real.log m + Real.log 23 ≤ L1_hi + 9 * y := by
    calc 3 * Real.log m + Real.log 23
        ≤ 3 * (Real.log (5.6 * (10 : ℝ) ^ 14) + 3 * y) + Real.log 23 := by gcongr
      _ ≤ 3 * ((48 * (6931471808 / 10000000000) + 68791 / 100000) + 3 * y) +
            (4 * (6931471808 / 10000000000) + 9073 / 25000) := by
          gcongr
          exact log_twenty_three_le
      _ = L1_hi + 9 * y := by dsimp only [L1_hi]; ring
  have hL2_le : Real.log (4.5 * Real.exp 1 * m * Real.log (3 * Real.exp 1)) ≤ L2_hi + 3 * y := by
    calc Real.log (4.5 * Real.exp 1 * m * Real.log (3 * Real.exp 1))
        ≤ Real.log (4.5 * Real.exp 1 * (5.6 * (10 : ℝ) ^ 14) * Real.log (3 * Real.exp 1)) +
            3 * y := hlogarg
      _ ≤ L2_hi + 3 * y := add_le_add_left hlog_argP (3 * y)
  have hprod_le :
      27 * PaperLib.Complex.matveevThreeKappa 3 1 * Real.log plasticAlpha *
          (3 * Real.log m + Real.log 23) *
          Real.log (4.5 * Real.exp 1 * m * Real.log (3 * Real.exp 1)) ≤
        C_hi * (L1_hi + 9 * y) * (L2_hi + 3 * y) :=
    mul_le_mul (mul_le_mul hC_le hL1_le hL1_nonneg (by positivity))
      hL2_le (log_arg_nonneg hm_ge1) (by positivity)
  have hc0 : C_hi * L1_hi * L2_hi < 5.6 * (10 : ℝ) ^ 14 := by norm_num [C_hi, L1_hi, L2_hi]
  have hc1 : C_hi * (9 * L2_hi + 3 * L1_hi) ≤ 3 * (5.6 * (10 : ℝ) ^ 14) := by
    norm_num [C_hi, L1_hi, L2_hi]
  have hc2 : 27 * C_hi ≤ 3 * (5.6 * (10 : ℝ) ^ 14) := by norm_num [C_hi]
  have hpoly :
      C_hi * (L1_hi + 9 * y) * (L2_hi + 3 * y) < (5.6 * (10 : ℝ) ^ 14) * (1 + y) ^ 3 := by
    have hdiff :
        (5.6 * (10 : ℝ) ^ 14) * (1 + y) ^ 3 - C_hi * (L1_hi + 9 * y) * (L2_hi + 3 * y) =
          (5.6 * (10 : ℝ) ^ 14 - C_hi * L1_hi * L2_hi) +
            (3 * (5.6 * (10 : ℝ) ^ 14) - C_hi * (9 * L2_hi + 3 * L1_hi)) * y +
            (3 * (5.6 * (10 : ℝ) ^ 14) - 27 * C_hi) * y ^ 2 +
            (5.6 * (10 : ℝ) ^ 14) * y ^ 3 := by ring
    have h0 : 0 < 5.6 * (10 : ℝ) ^ 14 - C_hi * L1_hi * L2_hi := sub_pos.mpr hc0
    have h1 : 0 ≤ (3 * (5.6 * (10 : ℝ) ^ 14) - C_hi * (9 * L2_hi + 3 * L1_hi)) * y :=
      mul_nonneg (sub_nonneg.mpr hc1) hy_nonneg
    have h2 : 0 ≤ (3 * (5.6 * (10 : ℝ) ^ 14) - 27 * C_hi) * y ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hc2) (sq_nonneg y)
    have h3 : 0 ≤ (5.6 * (10 : ℝ) ^ 14) * y ^ 3 :=
      mul_nonneg hmP_pos.le (pow_nonneg hy_nonneg 3)
    linarith
  exact hprod_le.trans_lt (hm_eq ▸ hpoly)

/-- Elimination of the Perrin--Cullen Matveev upper-bound inequality: for all real
$m \ge 5.4 \times 10^{14}$, the Matveev right-hand side is strictly less than $m$. -/
theorem matveev_bound_perrin_lt_self {m : ℝ} (hm : 5.4 * (10 : ℝ) ^ 14 ≤ m) :
    81 * PaperLib.Complex.matveevThreeKappa 3 1 * Real.log plasticAlpha * Real.log m *
      Real.log (4.5 * Real.exp 1 * m * Real.log (3 * Real.exp 1)) < m := by
  have hmR_pos : (0 : ℝ) < 5.4 * (10 : ℝ) ^ 14 := by positivity
  rcases cube_root_decomp hmR_pos hm with ⟨y, hy_nonneg, hm_eq, hlogm, hlogarg⟩
  have hlog_mR :
      Real.log (5.4 * (10 : ℝ) ^ 14) ≤ 48 * (6931471808 / 10000000000) + 32577 / 50000 := by
    have h := log_le_of_div_two_pow_le hmR_pos (r := 32577 / 50000) (by norm_num) 48
      (by norm_num [Finset.sum_range_succ])
    norm_num at h ⊢
    exact h
  have hlog_argR :
      Real.log (4.5 * Real.exp 1 * (5.4 * (10 : ℝ) ^ 14) * Real.log (3 * Real.exp 1)) ≤
        1 + 52 * (6931471808 / 10000000000) + 12431 / 100000 :=
    log_arg_le_of_div_two_pow_le hmR_pos (by norm_num) (by norm_num [Finset.sum_range_succ])
  let C_hi : ℝ :=
    81 * (11796480 * (27182818286 / 10000000000 : ℝ) ^ 4 *
      (26.25 + 4 * (6931471808 / 10000000000) + 16593 / 100000)) * (28121 / 100000)
  let L1_hi : ℝ := 48 * (6931471808 / 10000000000) + 32577 / 50000
  let L2_hi : ℝ := 1 + 52 * (6931471808 / 10000000000) + 12431 / 100000
  have hα_pos : 0 < Real.log plasticAlpha := Real.log_pos one_lt_plasticAlpha
  have hC_le : 81 * PaperLib.Complex.matveevThreeKappa 3 1 * Real.log plasticAlpha ≤ C_hi :=
    mul_le_mul (mul_le_mul_of_nonneg_left matveevThreeKappa_three_one_le (by norm_num))
      log_plasticAlpha_lt.le hα_pos.le (by positivity)
  have hm_ge1 : 1 ≤ m := by linarith
  have hL1_le : Real.log m ≤ L1_hi + 3 * y :=
    hlogm.trans (add_le_add_left hlog_mR (3 * y))
  have hL2_le : Real.log (4.5 * Real.exp 1 * m * Real.log (3 * Real.exp 1)) ≤ L2_hi + 3 * y :=
    hlogarg.trans (add_le_add_left hlog_argR (3 * y))
  have hprod_le :
      81 * PaperLib.Complex.matveevThreeKappa 3 1 * Real.log plasticAlpha * Real.log m *
          Real.log (4.5 * Real.exp 1 * m * Real.log (3 * Real.exp 1)) ≤
        C_hi * (L1_hi + 3 * y) * (L2_hi + 3 * y) :=
    mul_le_mul (mul_le_mul hC_le hL1_le (Real.log_nonneg hm_ge1) (by positivity))
      hL2_le (log_arg_nonneg hm_ge1) (by positivity)
  have hc0 : C_hi * L1_hi * L2_hi < 5.4 * (10 : ℝ) ^ 14 := by norm_num [C_hi, L1_hi, L2_hi]
  have hc1 : C_hi * (3 * L2_hi + 3 * L1_hi) ≤ 3 * (5.4 * (10 : ℝ) ^ 14) := by
    norm_num [C_hi, L1_hi, L2_hi]
  have hc2 : 9 * C_hi ≤ 3 * (5.4 * (10 : ℝ) ^ 14) := by norm_num [C_hi]
  have hpoly :
      C_hi * (L1_hi + 3 * y) * (L2_hi + 3 * y) < (5.4 * (10 : ℝ) ^ 14) * (1 + y) ^ 3 := by
    have hdiff :
        (5.4 * (10 : ℝ) ^ 14) * (1 + y) ^ 3 - C_hi * (L1_hi + 3 * y) * (L2_hi + 3 * y) =
          (5.4 * (10 : ℝ) ^ 14 - C_hi * L1_hi * L2_hi) +
            (3 * (5.4 * (10 : ℝ) ^ 14) - C_hi * (3 * L2_hi + 3 * L1_hi)) * y +
            (3 * (5.4 * (10 : ℝ) ^ 14) - 9 * C_hi) * y ^ 2 +
            (5.4 * (10 : ℝ) ^ 14) * y ^ 3 := by ring
    have h0 : 0 < 5.4 * (10 : ℝ) ^ 14 - C_hi * L1_hi * L2_hi := sub_pos.mpr hc0
    have h1 : 0 ≤ (3 * (5.4 * (10 : ℝ) ^ 14) - C_hi * (3 * L2_hi + 3 * L1_hi)) * y :=
      mul_nonneg (sub_nonneg.mpr hc1) hy_nonneg
    have h2 : 0 ≤ (3 * (5.4 * (10 : ℝ) ^ 14) - 9 * C_hi) * y ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hc2) (sq_nonneg y)
    have h3 : 0 ≤ (5.4 * (10 : ℝ) ^ 14) * y ^ 3 :=
      mul_nonneg hmR_pos.le (pow_nonneg hy_nonneg 3)
    linarith
  exact hprod_le.trans_lt (hm_eq ▸ hpoly)

/-! ### $\mathbb{Q}$-Linear Independence of Logarithms and Two-Logarithm LMN Elimination -/

private noncomputable def plasticNormHom : plasticField →*₀ ℂ where
  toFun x := ((x : ℝ) : ℂ) * plasticToBetaHom x * star (plasticToBetaHom x)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    push_cast
    simp only [map_mul, star_mul]
    ring

private lemma plasticNormHom_natCast (n : ℕ) :
    plasticNormHom (n : plasticField) = (n : ℂ) ^ 3 := by
  simp only [plasticNormHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    map_natCast, star_natCast]
  push_cast
  ring

private lemma plasticNormHom_two : plasticNormHom (2 : plasticField) = 8 := by
  rw [show (2 : plasticField) = ((2 : ℕ) : plasticField) by norm_num, plasticNormHom_natCast]
  norm_num

private lemma plasticNormHom_alpha :
    plasticNormHom ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩ = 1 := by
  simp only [plasticNormHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    plasticToBetaHom_alpha, ← padovanGamma_eq_star]
  exact vieta_prod

private lemma plasticNormHom_plasticC :
    plasticNormHom ⟨plasticC, plasticC_mem_plasticField⟩ = 1 / 23 := by
  simp only [plasticNormHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    ofReal_plasticC, plasticToBetaHom_plasticC, ← padovanC_gamma_eq_star]
  exact prod_padovanC_eq

private lemma nat_pow_ne_two_pow_of_odd_prime {N p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpN : p ∣ N) {a b : ℕ} (hb : b ≠ 0) : N ^ b ≠ 2 ^ a := by
  intro heq
  have hp_pow : p ∣ N ^ b := dvd_pow hpN hb
  rw [heq] at hp_pow
  have hp_two : p ∣ 2 := hp.dvd_of_dvd_pow hp_pow
  rcases Nat.prime_two.eq_one_or_self_of_dvd p hp_two with rfl | rfl
  · exact Nat.not_prime_one hp
  · exact hp2 rfl

private lemma eight_zpow_mul_nat_zpow_eq_one {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpN : p ∣ N) {a₀ a₁ : ℤ}
    (h : (8 : ℂ) ^ a₀ * (N : ℂ) ^ a₁ = 1) : a₀ = 0 ∧ a₁ = 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h8_ne : (8 : ℂ) ≠ 0 := by norm_num
  have h8_pow : ∀ k : ℕ, (8 : ℕ) ^ k = 2 ^ (3 * k) := fun k ↦ by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
  rcases Int.eq_nat_or_neg a₀ with ⟨k₀, rfl | rfl⟩ <;>
    rcases Int.eq_nat_or_neg a₁ with ⟨k₁, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast] at h
    have hnat : 8 ^ k₀ * N ^ k₁ = 1 := by exact_mod_cast h
    have hk1 : k₁ = 0 := by
      by_contra hk1_ne
      exact hp.not_dvd_one ((dvd_pow hpN hk1_ne).trans (hnat ▸ dvd_mul_left (N ^ k₁) (8 ^ k₀)))
    subst hk1
    simp only [pow_zero, mul_one] at hnat
    have hk0 : k₀ = 0 := by
      by_contra hk0_ne
      have hge : 8 ^ 1 ≤ 8 ^ k₀ := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp [hk0]
  · rw [zpow_natCast, zpow_neg, zpow_natCast, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero k₁ hN_ne),
      one_mul] at h
    have hnat : 8 ^ k₀ = N ^ k₁ := by exact_mod_cast h
    have hk1 : k₁ = 0 := by
      by_contra hk1_ne
      exact nat_pow_ne_two_pow_of_odd_prime hp hp2 hpN hk1_ne (hnat.symm.trans (h8_pow k₀))
    subst hk1
    simp only [pow_zero] at hnat
    have hk0 : k₀ = 0 := by
      by_contra hk0_ne
      have hge : 8 ^ 1 ≤ 8 ^ k₀ := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp [hk0]
  · rw [zpow_neg, zpow_natCast, zpow_natCast, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero k₀ h8_ne),
      mul_one] at h
    have hnat : N ^ k₁ = 8 ^ k₀ := by exact_mod_cast h
    have hk1 : k₁ = 0 := by
      by_contra hk1_ne
      exact nat_pow_ne_two_pow_of_odd_prime hp hp2 hpN hk1_ne (hnat.trans (h8_pow k₀))
    subst hk1
    simp only [pow_zero] at hnat
    have hk0 : k₀ = 0 := by
      by_contra hk0_ne
      have hge : 8 ^ 1 ≤ 8 ^ k₀ := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp [hk0]
  · rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← mul_inv, inv_eq_one] at h
    have hnat : 8 ^ k₀ * N ^ k₁ = 1 := by exact_mod_cast h
    have hk1 : k₁ = 0 := by
      by_contra hk1_ne
      exact hp.not_dvd_one ((dvd_pow hpN hk1_ne).trans (hnat ▸ dvd_mul_left (N ^ k₁) (8 ^ k₀)))
    subst hk1
    simp only [pow_zero, mul_one] at hnat
    have hk0 : k₀ = 0 := by
      by_contra hk0_ne
      have hge : 8 ^ 1 ≤ 8 ^ k₀ := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp [hk0]

private lemma exp_int_mul_log {x : ℝ} (hx : 0 < x) (a : ℤ) :
    Real.exp ((a : ℝ) * Real.log x) = x ^ a := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos hx a)]

private lemma rat_triple_clear_den (q : Fin 3 → ℚ) :
    ∃ (D : ℕ) (a : Fin 3 → ℤ), 0 < D ∧
      (∀ j : Fin 3, (D : ℝ) * (q j : ℝ) = (a j : ℝ)) ∧
      (∀ j : Fin 3, a j = 0 → q j = 0) := by
  let D : ℕ := (q 0).den * (q 1).den * (q 2).den
  have h0 : 0 < (q 0).den := (q 0).den_pos
  have h1 : 0 < (q 1).den := (q 1).den_pos
  have h2 : 0 < (q 2).den := (q 2).den_pos
  have hD : 0 < D := mul_pos (mul_pos h0 h1) h2
  let a : Fin 3 → ℤ :=
    ![(q 0).num * ((q 1).den * (q 2).den),
      (q 1).num * ((q 0).den * (q 2).den),
      (q 2).num * ((q 0).den * (q 1).den)]
  refine ⟨D, a, hD, ?_, ?_⟩
  · intro j
    fin_cases j <;>
    · dsimp [D, a]
      rw [Rat.cast_def]
      push_cast
      field_simp [(Nat.cast_ne_zero (R := ℝ)).mpr h0.ne',
        (Nat.cast_ne_zero (R := ℝ)).mpr h1.ne',
        (Nat.cast_ne_zero (R := ℝ)).mpr h2.ne']
  · intro j hj
    fin_cases j
    · dsimp [a] at hj
      have hden_ne : (((q 1).den : ℤ) * (q 2).den) ≠ 0 := by positivity
      exact Rat.num_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right hden_ne)
    · dsimp [a] at hj
      have hden_ne : (((q 0).den : ℤ) * (q 2).den) ≠ 0 := by positivity
      exact Rat.num_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right hden_ne)
    · dsimp [a] at hj
      have hden_ne : (((q 0).den : ℤ) * (q 1).den) ≠ 0 := by positivity
      exact Rat.num_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right hden_ne)

/-- $\mathbb{Q}$-linear independence of $\log 2$, $\log(m / c_\alpha)$, and $\log \alpha$ for all
$m \ge 1$. -/
theorem linearIndependent_log_padovan {m : ℕ} (hm : 1 ≤ m) :
    LinearIndependent ℚ ![Real.log 2, Real.log ((m : ℝ) / plasticC), Real.log plasticAlpha] := by
  refine Fintype.linearIndependent_iff.mpr fun q hq j ↦ ?_
  rcases rat_triple_clear_den q with ⟨D, a, -, hDa, haq⟩
  have hsum_q :
      (q 0 : ℝ) * Real.log 2 + (q 1 : ℝ) * Real.log ((m : ℝ) / plasticC) +
        (q 2 : ℝ) * Real.log plasticAlpha = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def] using hq
  have hsum_a :
      (a 0 : ℝ) * Real.log 2 + (a 1 : ℝ) * Real.log ((m : ℝ) / plasticC) +
        (a 2 : ℝ) * Real.log plasticAlpha = 0 := by
    calc (a 0 : ℝ) * Real.log 2 + (a 1 : ℝ) * Real.log ((m : ℝ) / plasticC) +
          (a 2 : ℝ) * Real.log plasticAlpha
        = ((D : ℝ) * (q 0 : ℝ)) * Real.log 2 +
            ((D : ℝ) * (q 1 : ℝ)) * Real.log ((m : ℝ) / plasticC) +
            ((D : ℝ) * (q 2 : ℝ)) * Real.log plasticAlpha := by
          rw [hDa 0, hDa 1, hDa 2]
      _ = (D : ℝ) * ((q 0 : ℝ) * Real.log 2 + (q 1 : ℝ) * Real.log ((m : ℝ) / plasticC) +
            (q 2 : ℝ) * Real.log plasticAlpha) := by ring
      _ = 0 := by rw [hsum_q, mul_zero]
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hdiv_pos : 0 < (m : ℝ) / plasticC := div_pos hm_pos plasticC_pos
  have hexp := congrArg Real.exp hsum_a
  rw [Real.exp_zero, Real.exp_add, Real.exp_add,
    exp_int_mul_log (by norm_num : (0 : ℝ) < 2), exp_int_mul_log hdiv_pos,
    exp_int_mul_log plasticAlpha_pos] at hexp
  let αK : plasticField := ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩
  let cK : plasticField := ⟨plasticC, plasticC_mem_plasticField⟩
  have hfield : (2 : plasticField) ^ a 0 * ((m : plasticField) / cK) ^ a 1 * αK ^ a 2 = 1 := by
    apply Subtype.ext
    push_cast [αK, cK]
    exact hexp
  have hnorm := congrArg plasticNormHom hfield
  rw [map_one, map_mul, map_mul, map_zpow₀, map_zpow₀, map_zpow₀, map_div₀,
    plasticNormHom_two, plasticNormHom_natCast, plasticNormHom_plasticC,
    plasticNormHom_alpha, one_zpow, mul_one] at hnorm
  have hdiv23 : ((m : ℂ) ^ 3 / (1 / 23 : ℂ)) = ((23 * m ^ 3 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [hdiv23] at hnorm
  have ha01 := eight_zpow_mul_nat_zpow_eq_one (N := 23 * m ^ 3) (p := 23)
    (by positivity) (by decide) (by decide) (dvd_mul_right 23 (m ^ 3)) hnorm
  have ha2 : a 2 = 0 := by
    simp only [ha01.1, ha01.2, Int.cast_zero, zero_mul, zero_add] at hsum_a
    exact Int.cast_eq_zero.mp
      ((mul_eq_zero.mp hsum_a).resolve_right (Real.log_pos one_lt_plasticAlpha).ne')
  refine haq j ?_
  fin_cases j
  · exact ha01.1
  · exact ha01.2
  · exact ha2

/-- $\mathbb{Q}$-linear independence of $\log 2$, $\log m$, and $\log \alpha$ whenever $m \ge 1$ is
divisible by an odd prime $p$. -/
theorem linearIndependent_log_perrin_of_odd_prime {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpm : p ∣ m) :
    LinearIndependent ℚ ![Real.log 2, Real.log (m : ℝ), Real.log plasticAlpha] := by
  refine Fintype.linearIndependent_iff.mpr fun q hq j ↦ ?_
  rcases rat_triple_clear_den q with ⟨D, a, -, hDa, haq⟩
  have hsum_q :
      (q 0 : ℝ) * Real.log 2 + (q 1 : ℝ) * Real.log (m : ℝ) +
        (q 2 : ℝ) * Real.log plasticAlpha = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def] using hq
  have hsum_a :
      (a 0 : ℝ) * Real.log 2 + (a 1 : ℝ) * Real.log (m : ℝ) +
        (a 2 : ℝ) * Real.log plasticAlpha = 0 := by
    calc (a 0 : ℝ) * Real.log 2 + (a 1 : ℝ) * Real.log (m : ℝ) +
          (a 2 : ℝ) * Real.log plasticAlpha
        = ((D : ℝ) * (q 0 : ℝ)) * Real.log 2 +
            ((D : ℝ) * (q 1 : ℝ)) * Real.log (m : ℝ) +
            ((D : ℝ) * (q 2 : ℝ)) * Real.log plasticAlpha := by
          rw [hDa 0, hDa 1, hDa 2]
      _ = (D : ℝ) * ((q 0 : ℝ) * Real.log 2 + (q 1 : ℝ) * Real.log (m : ℝ) +
            (q 2 : ℝ) * Real.log plasticAlpha) := by ring
      _ = 0 := by rw [hsum_q, mul_zero]
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hexp := congrArg Real.exp hsum_a
  rw [Real.exp_zero, Real.exp_add, Real.exp_add,
    exp_int_mul_log (by norm_num : (0 : ℝ) < 2), exp_int_mul_log hm_pos,
    exp_int_mul_log plasticAlpha_pos] at hexp
  let αK : plasticField := ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩
  have hfield : (2 : plasticField) ^ a 0 * (m : plasticField) ^ a 1 * αK ^ a 2 = 1 := by
    apply Subtype.ext
    push_cast [αK]
    exact hexp
  have hnorm := congrArg plasticNormHom hfield
  rw [map_one, map_mul, map_mul, map_zpow₀, map_zpow₀, map_zpow₀,
    plasticNormHom_two, plasticNormHom_natCast, plasticNormHom_alpha, one_zpow,
    mul_one] at hnorm
  have hm3_cast : ((m : ℂ) ^ 3) = ((m ^ 3 : ℕ) : ℂ) := by push_cast; rfl
  rw [hm3_cast] at hnorm
  have ha01 := eight_zpow_mul_nat_zpow_eq_one (N := m ^ 3) (p := p)
    (pow_pos hm 3) hp hp2 (dvd_pow hpm (by decide)) hnorm
  have ha2 : a 2 = 0 := by
    simp only [ha01.1, ha01.2, Int.cast_zero, zero_mul, zero_add] at hsum_a
    exact Int.cast_eq_zero.mp
      ((mul_eq_zero.mp hsum_a).resolve_right (Real.log_pos one_lt_plasticAlpha).ne')
  refine haq j ?_
  fin_cases j
  · exact ha01.1
  · exact ha01.2
  · exact ha2

/-- Multiplicative independence of $2$ and the plastic number $\alpha$. -/
theorem isMulIndepPair_two_plasticAlpha : PaperLib.Real.IsMulIndepPair 2 plasticAlpha := by
  refine PaperLib.Real.isMulIndepPair_iff.mpr
    ⟨by norm_num, plasticAlpha_pos.ne', fun k₁ k₂ h ↦ ?_⟩
  let αK : plasticField := ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩
  have hfield : (2 : plasticField) ^ k₁ * αK ^ k₂ = 1 := by
    apply Subtype.ext
    push_cast [αK]
    exact h
  have hnorm := congrArg plasticNormHom hfield
  rw [map_one, map_mul, map_zpow₀, map_zpow₀, plasticNormHom_two, plasticNormHom_alpha,
    one_zpow, mul_one] at hnorm
  have h8C : (((8 : ℝ) ^ k₁ : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa using hnorm
  have h8R : (8 : ℝ) ^ k₁ = 1 := Complex.ofReal_injective h8C
  have hk₁ : k₁ = 0 := (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp h8R
  subst hk₁
  rw [zpow_zero, one_mul] at h
  exact ⟨rfl, (zpow_eq_one_iff_right₀ plasticAlpha_pos.le one_lt_plasticAlpha.ne').mp h⟩

/-- Elimination of the Laurent--Mignotte--Nesterenko two-logarithm upper-bound inequality in the
$m = 2^k$ Perrin--Cullen branch: for all $k \ge 2$, $n < 4 \cdot 2^k + 1$, and
$2^k \ge 5.4 \times 10^{14}$, the LMN right-hand side is strictly less than $2^k \log 2$. -/
theorem lmn_bound_perrin_two_pow_lt_self {k n : ℕ} (hk : 2 ≤ k) (hn : n < 4 * 2 ^ k + 1)
    (hm : 5.4 * (10 : ℝ) ^ 14 ≤ ((2 ^ k : ℕ) : ℝ)) :
    PaperLib.Real.lmnLowerBoundRHS 3 2 (Real.exp (1 / 3)) ((2 ^ k + k : ℕ) : ℤ) (-(n : ℤ)) <
      ((2 ^ k : ℕ) : ℝ) * Real.log 2 := by
  set m : ℕ := 2 ^ k
  have hk_le_m : k ≤ m := k.lt_two_pow_self.le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set b' : ℝ :=
    PaperLib.Real.lmnCoeffBound 3 2 (Real.exp (1 / 3)) ((m + k : ℕ) : ℤ) (-(n : ℤ)) with hb'_eq
  have hb'_def :
      b' = ((m + k : ℕ) : ℝ) + (n : ℝ) / (3 * Real.log 2) := by
    rw [hb'_eq, PaperLib.Real.lmnCoeffBound_def, Real.log_exp]
    have hmk_nn : (0 : ℝ) ≤ ((m + k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    simp only [Int.cast_natCast, Int.cast_neg, abs_neg, abs_of_nonneg hmk_nn, abs_of_nonneg hn_nn]
    ring
  have hb'_pos : 0 < b' := by
    rw [hb'_def]
    have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k)
    have hdiv_nn : 0 ≤ (n : ℝ) / (3 * Real.log 2) := by positivity
    linarith
  have hb'_le : b' ≤ 4 * (m : ℝ) := by
    rw [hb'_def]
    have hmk_le : ((m + k : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + k ≤ 2 * m)
    have hn_le : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * m)
    have h3l2 : (2 : ℝ) ≤ 3 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv_le : (n : ℝ) / (3 * Real.log 2) ≤ 2 * (m : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  let w : ℝ := (4 * (m : ℝ)) ^ ((1 : ℝ) / 4)
  have hw1000 : (1000 : ℝ) ≤ w := by
    have h1000 : (1000 : ℝ) = ((1000 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast 1000 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h1000]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hw_pos : 0 < w := by linarith
  have hw4 : w ^ 4 = 4 * (m : ℝ) := by
    dsimp [w]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlog_b' : Real.log b' ≤ 4 * (w - 1) := by
    calc Real.log b' ≤ Real.log (4 * (m : ℝ)) := Real.log_le_log hb'_pos hb'_le
      _ = Real.log (w ^ 4) := by rw [hw4]
      _ = 4 * Real.log w := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ 4 * (w - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hw_pos) (by norm_num)
  have hmax_le :
      max (Real.log b' + 0.14) (max (21 / (3 : ℝ)) (1 / 2)) ≤ 5 * w := by
    refine max_le (by linarith) (max_le (by linarith) (by linarith))
  have hmax_nn :
      0 ≤ max (Real.log b' + 0.14) (max (21 / (3 : ℝ)) (1 / 2)) :=
    (le_max_of_le_right (le_max_right _ _)).trans' (by norm_num)
  have hsq_le :
      (max (Real.log b' + 0.14) (max (21 / (3 : ℝ)) (1 / 2))) ^ 2 ≤ 25 * w ^ 2 := by
    calc (max (Real.log b' + 0.14) (max (21 / (3 : ℝ)) (1 / 2))) ^ 2
        ≤ (5 * w) ^ 2 := pow_le_pow_left₀ hmax_nn hmax_le 2
      _ = 25 * w ^ 2 := by ring
  have hw2_ge : (1000000 : ℝ) ≤ w ^ 2 := by nlinarith
  have hm_ge_w2 : 250000 * w ^ 2 ≤ (m : ℝ) := by
    have h4m : 1000000 * w ^ 2 ≤ w ^ 2 * w ^ 2 :=
      mul_le_mul_of_nonneg_right hw2_ge (sq_nonneg w)
    have hw4' : w ^ 2 * w ^ 2 = 4 * (m : ℝ) := by linarith [show w ^ 2 * w ^ 2 = w ^ 4 by ring, hw4]
    linarith
  have hcoeff_lt :
      657.18 * (max (Real.log b' + 0.14) (max (21 / (3 : ℝ)) (1 / 2))) ^ 2 < (m : ℝ) := by
    have hw2_pos : 0 < w ^ 2 := sq_pos_of_pos hw_pos
    linarith
  rw [PaperLib.Real.lmnLowerBoundRHS_def, ← hb'_eq, Real.log_exp]
  have hrew :
      24.34 * ((3 : ℕ) : ℝ) ^ 4 *
          (max (Real.log b' + 0.14) (max (21 / ((3 : ℕ) : ℝ)) (1 / 2))) ^ 2 *
          Real.log 2 * (1 / 3) =
        (657.18 * (max (Real.log b' + 0.14) (max (21 / (3 : ℝ)) (1 / 2))) ^ 2) * Real.log 2 := by
    push_cast
    ring
  rw [hrew]
  exact mul_lt_mul_of_pos_right hcoeff_lt hl2_pos

end Papers.arxiv_2605_23084
