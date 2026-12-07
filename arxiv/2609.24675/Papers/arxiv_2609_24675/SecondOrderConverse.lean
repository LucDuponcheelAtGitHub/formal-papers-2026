module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiaosheng Zhang, Lin Zhou, Xuelong Li,
   "Exact Second-Order Asymptotics for Covert Communication over DMCs with Variational Distance
   Constraints", arXiv:2609.24675 (v2), https://arxiv.org/abs/2609.24675v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import PaperLib.Probability.GaussianTail.SzarekWerner
public import Papers.arxiv_2609_24675.ChannelModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Second-Order Converse for Covert Communication under Variational Distance

This module formalizes the second-order converse bound for covert communication over binary-input
discrete memoryless channels under a variational distance constraint (`arXiv:2609.24675v2`,
Theorem 2 converse matching Tahmasbi & Bloch 2019, Eq. (29)), proved completely in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `gaussianQInv`, `gaussianQInv_def`, `gaussianQ_gaussianQInv`, `gaussianQ_neg_gaussianQInv`,
  `gaussianQInv_pos_half_one_sub`, `gaussianQInv_lipschitz_on_Icc`: inverse Gaussian tail
  function $Q^{-1}(u)$, exact evaluation and reflection identities, positivity on $(0, 1/2)$, and
  a local Lipschitz bound on compact subintervals $[a, b] \subseteq (0, 1)$.
* `hammingWeight`, `exists_key_subcode_bounded_weight`: warden score test combining i.i.d. and
  non-i.i.d. Berry–Esseen bounds with Chebyshev's inequality to extract, from any covert code, a
  secret-key subcode of size at least $M / n$ whose codewords have Hamming weight bounded by
  $(2 \Gamma / \sqrt{\chi_2(Q_1 \| Q_0)}) \sqrt{n} + C_1$.
* `maxMsgSizeV_upper_bound`: Neyman–Pearson and Berry–Esseen/Chebyshev converse yielding
  $\log M_{\mathbb{V}}^*(n, \epsilon, \delta) \le
  \frac{2 \Gamma D_P}{\sqrt{\chi_2(Q_1 \| Q_0)}} n^{1/2} -
  \sqrt{\frac{2 \Gamma V_P}{\sqrt{\chi_2(Q_1 \| Q_0)}}} Q^{-1}(\epsilon) n^{1/4} +
  C \log n$.

## Source correspondence

* Section II.C (Theorem 2 converse) and Section IV.B of
  `latex_0920.tex` (`arXiv:2609.24675v2`), implementing the converse
  argument of Tahmasbi & Bloch (2019, Eq. (29)).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2609_24675

/-! ### 1. Inverse Gaussian tail function and local Lipschitz bound -/

section GaussianQuantileInv

/-- Inverse standard Gaussian upper-tail function $Q^{-1}(u)$, defined as the $(1 - u)$-quantile
of the standard Gaussian law `gaussianReal 0 1`. -/
noncomputable def gaussianQInv (u : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).quantile (1 - u)

/-- Definitional unfolding of `gaussianQInv`. -/
theorem gaussianQInv_def (u : ℝ) :
    gaussianQInv u = (ProbabilityTheory.gaussianReal 0 1).quantile (1 - u) := rfl

/-- Evaluation of `gaussianQ` at `gaussianQInv u` for `u ∈ Set.Ioo 0 1`. -/
@[simp, grind =]
theorem gaussianQ_gaussianQInv {u : ℝ} (hu : u ∈ Set.Ioo 0 1) : gaussianQ (gaussianQInv u) = u := by
  rw [gaussianQInv_def, gaussianQ_quantile_gaussianReal ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩,
    sub_sub_cancel]

/-- Evaluation of `gaussianQ` at `-gaussianQInv u` for `u ∈ Set.Ioo 0 1`. -/
theorem gaussianQ_neg_gaussianQInv {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    gaussianQ (-gaussianQInv u) = 1 - u := by
  rw [gaussianQ_neg, gaussianQ_gaussianQInv hu]

/-- Evaluation of `gaussianQInv` at `1 / 2`. -/
@[grind =]
theorem gaussianQInv_half : gaussianQInv (1 / 2) = 0 := by
  rw [gaussianQInv_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    quantile_gaussianReal_zero_one_half]

/-- Antisymmetry `gaussianQInv (1 - u) = -gaussianQInv u` for `u ∈ Set.Ioo 0 1`. -/
theorem gaussianQInv_one_sub {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    gaussianQInv (1 - u) = -gaussianQInv u := by
  rw [gaussianQInv_def, sub_sub_cancel, gaussianQInv_def,
    quantile_gaussianReal_zero_one_one_sub hu, neg_neg]

/-- Strict positivity of `gaussianQInv u` on `Set.Ioo 0 (1 / 2)`. -/
theorem gaussianQInv_pos_of_lt_half {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    0 < gaussianQInv u := by
  rw [gaussianQInv_def, quantile_gaussianReal_zero_one_one_sub ⟨hu0, by linarith⟩, neg_pos]
  exact quantile_gaussianReal_zero_one_lt_zero ⟨hu0, hu1⟩

/-- Strict positivity of `gaussianQInv ((1 - δ) / 2)` for `0 < δ < 1`. -/
theorem gaussianQInv_pos_half_one_sub {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < gaussianQInv ((1 - δ) / 2) :=
  gaussianQInv_pos_of_lt_half (by linarith) (by linarith)

/-- `gaussianQInv` is strictly decreasing on `Set.Ioo 0 1`. -/
theorem strictAntiOn_gaussianQInv : StrictAntiOn gaussianQInv (Set.Ioo 0 1) := by
  intro u hu v hv huv; by_contra hle
  have hq : gaussianQ (gaussianQInv v) ≤ gaussianQ (gaussianQInv u) :=
    antitone_gaussianQ (not_lt.mp hle)
  rw [gaussianQ_gaussianQInv hv, gaussianQ_gaussianQInv hu] at hq; linarith

private lemma abs_gaussianQInv_le_on_Icc {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b)
    {w : ℝ} (hw : w ∈ Set.Icc a b) :
    |gaussianQInv w| ≤ max |gaussianQInv a| |gaussianQInv b| := by
  have ha01 : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha, hab.trans_lt hb⟩
  have hb01 : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_le hab, hb⟩
  have hw01 : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_le hw.1, hw.2.trans_lt hb⟩
  have hlo : gaussianQInv b ≤ gaussianQInv w := by
    rcases eq_or_lt_of_le hw.2 with rfl | hwb
    · exact le_rfl
    · exact (strictAntiOn_gaussianQInv hw01 hb01 hwb).le
  have hhi : gaussianQInv w ≤ gaussianQInv a := by
    rcases eq_or_lt_of_le hw.1 with rfl | haw
    · exact le_rfl
    · exact (strictAntiOn_gaussianQInv ha01 hw01 haw).le
  have hneg := neg_le_abs (gaussianQInv b)
  have hmax_r : |gaussianQInv b| ≤ max |gaussianQInv a| |gaussianQInv b| := le_max_right _ _
  have hmax_l : |gaussianQInv a| ≤ max |gaussianQInv a| |gaussianQInv b| := le_max_left _ _
  exact abs_le.mpr ⟨by linarith [neg_le_neg hlo], by linarith [le_abs_self (gaussianQInv a)]⟩

private lemma gaussianQInv_lip_ordered {a b u v : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b)
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (hlt : gaussianQInv u < gaussianQInv v) :
    ((Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(max |gaussianQInv a| |gaussianQInv b|) ^ 2 / 2)) *
      |gaussianQInv v - gaussianQInv u| ≤ |v - u| := by
  let M : ℝ := max |gaussianQInv a| |gaussianQInv b|
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-M ^ 2 / 2)
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
  have hv01 : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_le hv.1, hv.2.trans_lt hb⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope gaussianQ (fun x ↦ -gaussianPDFReal 0 1 x)
    hlt continuous_gaussianQ.continuousOn (fun x _ ↦ hasDerivAt_gaussianQ x)
  have hξ_abs : |ξ| ≤ M := abs_le.mpr
    ⟨by linarith [abs_le.mp (abs_gaussianQInv_le_on_Icc ha hb hab hu), hξ.1],
     by linarith [abs_le.mp (abs_gaussianQInv_le_on_Icc ha hb hab hv), hξ.2]⟩
  have hφ_ge : c ≤ gaussianPDFReal 0 1 ξ := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(ξ ^ 2 / 2) = -ξ ^ 2 / 2 by ring]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    linarith [show ξ ^ 2 ≤ M ^ 2 by nlinarith [abs_le.mp hξ_abs, abs_nonneg ξ]]
  rw [gaussianQ_gaussianQInv hv01, gaussianQ_gaussianQInv hu01] at hslope
  have heq : v - u = -gaussianPDFReal 0 1 ξ * (gaussianQInv v - gaussianQInv u) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
  rw [show |v - u| = gaussianPDFReal 0 1 ξ * |gaussianQInv v - gaussianQInv u| by
    rw [heq, abs_mul, abs_neg, abs_of_pos (gaussianPDFReal_pos 0 1 ξ one_ne_zero)]]
  exact mul_le_mul_of_nonneg_right hφ_ge (abs_nonneg _)

/-- Local Lipschitz bound for `gaussianQInv` on any compact subinterval `[a, b] ⊆ (0, 1)`. -/
theorem gaussianQInv_lipschitz_on_Icc {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) :
    ∃ L : ℝ, 0 < L ∧ ∀ u ∈ Set.Icc a b, ∀ η : ℝ, u + η ∈ Set.Icc a b →
      |gaussianQInv (u + η) - gaussianQInv u| ≤ L * |η| := by
  let M : ℝ := max |gaussianQInv a| |gaussianQInv b|
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-M ^ 2 / 2)
  have hc_pos : 0 < c := by positivity
  refine ⟨c⁻¹, inv_pos.mpr hc_pos, fun u hu η huη ↦ ?_⟩
  rcases lt_trichotomy (gaussianQInv u) (gaussianQInv (u + η)) with hlt | heq | hgt
  · have hmul := gaussianQInv_lip_ordered ha hb hab hu huη hlt
    rw [show u + η - u = η by ring] at hmul; exact (le_inv_mul_iff₀ hc_pos).mpr hmul
  · simp [heq, mul_nonneg (inv_nonneg.mpr hc_pos.le) (abs_nonneg η)]
  · have hmul := gaussianQInv_lip_ordered ha hb hab huη hu hgt
    rw [show u - (u + η) = -η by ring, abs_neg, abs_sub_comm] at hmul
    exact (le_inv_mul_iff₀ hc_pos).mpr hmul

end GaussianQuantileInv

/-! ### 2. Finite-PMF probability, Chebyshev, and Berry–Esseen helpers -/

section FinitePMFHelpers

private lemma measureReal_pmf_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : PMF α) (E : Set α) [DecidablePred (· ∈ E)] :
    P.toMeasure.real E = ∑ a : α, if a ∈ E then (P a).toReal else 0 := by
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  rw [Measure.real, PMF.toMeasure_apply P hE, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ by by_cases ha : a ∈ E <;> simp [ha, P.apply_ne_top a]]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; by_cases ha : a ∈ E <;> simp [ha]

private lemma measureReal_setOf_gt_eq_one_sub_le {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : PMF α) (f : α → ℝ) (τ : ℝ) :
    P.toMeasure.real {a | τ < f a} = 1 - P.toMeasure.real {a | f a ≤ τ} := by
  have hEc : {a : α | τ < f a} = ({a : α | f a ≤ τ})ᶜ := by ext a; simp [not_le]
  rw [hEc, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]

/-- Variational distance `tvPMF P Q` dominates the probability difference on any event `E`. -/
theorem tvPMF_ge_measureReal_sub {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : PMF α) (E : Set α) :
    P.toMeasure.real E - Q.toMeasure.real E ≤ tvPMF P Q := by
  classical
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hcompl (R : PMF α) : R.toMeasure.real E + R.toMeasure.real Eᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hE.compl, Set.union_compl_self, probReal_univ]
  have hdiff_c : P.toMeasure.real E - Q.toMeasure.real E =
      -(P.toMeasure.real Eᶜ - Q.toMeasure.real Eᶜ) := by linarith [hcompl P, hcompl Q]
  have hdouble : 2 * (P.toMeasure.real E - Q.toMeasure.real E) =
      ∑ a : α, if a ∈ E then (P a).toReal - (Q a).toReal else (Q a).toReal - (P a).toReal := by
    have h1 : 2 * (P.toMeasure.real E - Q.toMeasure.real E) =
        (P.toMeasure.real E - Q.toMeasure.real E) -
          (P.toMeasure.real Eᶜ - Q.toMeasure.real Eᶜ) := by linarith
    rw [h1, measureReal_pmf_eq_sum P E, measureReal_pmf_eq_sum Q E,
      measureReal_pmf_eq_sum P Eᶜ, measureReal_pmf_eq_sum Q Eᶜ,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; by_cases ha : a ∈ E <;> simp [ha]
  rw [tvPMF_def]
  have hle : 2 * (P.toMeasure.real E - Q.toMeasure.real E) ≤
      ∑ a : α, |(P a).toReal - (Q a).toReal| := by
    rw [hdouble]; refine Finset.sum_le_sum fun a _ ↦ ?_
    split_ifs <;> [exact le_abs_self _; exact (by rw [← abs_neg, neg_sub]; exact le_abs_self _)]
  linarith

private lemma exists_mem_finset_measureReal_le_inv_card {α β : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : PMF α) (dec : α → β) {S : Finset β} (hS : S.Nonempty) :
    ∃ w ∈ S, P.toMeasure.real {a : α | dec a = w} ≤ 1 / (S.card : ℝ) := by
  let _ : Fintype α := Fintype.ofFinite α
  by_contra hno; push Not at hno
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have h1 : ∑ _w ∈ S, (1 / (S.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hS_pos.ne']
  have hsum_gt : (1 : ℝ) < ∑ w ∈ S, P.toMeasure.real {a : α | dec a = w} := by
    rw [← h1]; exact Finset.sum_lt_sum_of_nonempty hS hno
  have hsum_le : ∑ w ∈ S, P.toMeasure.real {a : α | dec a = w} ≤ 1 := by
    classical
    simp_rw [measureReal_pmf_eq_sum]
    rw [Finset.sum_comm, ← P.sum_toReal_eq_one]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have h_eq : ∑ w ∈ S, (if a ∈ {a' | dec a' = w} then (P a).toReal else 0) =
        ∑ w ∈ S, (if dec a = w then (P a).toReal else 0) :=
      Finset.sum_congr rfl fun w _ ↦ if_congr (iff_of_eq Set.mem_ofPred_eq) rfl rfl
    rw [h_eq, Finset.sum_ite_eq]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  linarith

/-- Hamming weight (number of `true` coordinates) of a binary vector `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

/-- Definitional unfolding of `hammingWeight`. -/
theorem hammingWeight_def {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (Finset.univ.filter fun i ↦ x i = true).card := rfl

/-- The Hamming weight of a length-`n` binary vector is at most `n`. -/
theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  rw [hammingWeight_def]
  exact (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin n)

private lemma sum_ite_true_else {n : ℕ} (x : Fin n → Bool) (c₁ c₀ : ℝ) :
    (∑ i : Fin n, if x i = true then c₁ else c₀) =
      (hammingWeight x : ℝ) * c₁ + ((n - hammingWeight x : ℕ) : ℝ) * c₀ := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i : Fin n ↦ x i = true)
  rw [Finset.card_fin] at hpart
  have hcompl : (Finset.univ.filter fun i : Fin n ↦ ¬(x i = true)).card = n - hammingWeight x := by
    rw [hammingWeight_def]; omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    hcompl, ← hammingWeight_def]

private lemma sum_ite_true_const {n : ℕ} (x : Fin n → Bool) (c : ℝ) :
    (∑ i : Fin n, if x i = true then c else 0) = (hammingWeight x : ℝ) * c := by
  rw [sum_ite_true_else, mul_zero, add_zero]

private lemma sqrt_cube_eq {x : ℝ} (hx : 0 ≤ x) : (√x) ^ 3 = x * √x := by
  calc (√x) ^ 3 = (√x) ^ 2 * √x := by ring
    _ = x * √x := by rw [Real.sq_sqrt hx]

private lemma berryEsseen_coeff_rescale {m s ρ : ℝ} (hm : 0 < m) (hs : 0 < s) :
    27 * (m * ρ) / (√(m * s)) ^ 3 = (27 * ρ / (√s) ^ 3) / √m := by
  have hsqm : 0 < √m := Real.sqrt_pos.mpr hm
  have hsqs : 0 < √s := Real.sqrt_pos.mpr hs
  rw [Real.sqrt_mul hm.le, mul_pow, sqrt_cube_eq hm.le]
  field_simp [hm.ne', hsqm.ne', hsqs.ne']

private lemma sqrt_le_sqrt_add_div {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d)
    (hab : a - b ≤ d) : √a ≤ √b + d / √b := by
  have hsqb : 0 < √b := Real.sqrt_pos.mpr hb
  have hprod : (√a - √b) * (√a + √b) = a - b := by
    linear_combination Real.sq_sqrt ha - Real.sq_sqrt hb.le
  rcases le_or_gt a b with hle | _
  · linarith [sub_nonpos.mpr (Real.sqrt_le_sqrt hle), div_nonneg hd hsqb.le]
  · have hdiff : √a - √b = (a - b) / (√a + √b) := by
      rw [← hprod, mul_div_cancel_right₀ _ (by positivity)]
    have h1 : √a - √b ≤ d / √b := by
      rw [hdiff]
      exact div_le_div₀ hd hab hsqb (le_add_of_nonneg_left (Real.sqrt_nonneg a))
    linarith

private lemma one_div_le_one_div_sqrt {n : ℕ} (hn : 1 ≤ n) : 1 / (n : ℝ) ≤ 1 / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  refine one_div_le_one_div_of_le hsqrt_pos ?_
  calc √(n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) :=
      le_mul_of_one_le_right hsqrt_pos.le (Real.le_sqrt_of_sq_le (by simpa using hn_ge_1))
    _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le

private lemma log_le_add_two_log_of_exp_bound {M n : ℕ} (hM : 0 < M) (hn : 0 < n) {γ : ℝ}
    (hexp : 1 / (n : ℝ) ≤ Real.exp γ * ((n : ℝ) / (M : ℝ))) :
    Real.log (M : ℝ) ≤ γ + 2 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 := mul_le_mul_of_nonneg_right hexp hM_pos.le
  rw [mul_assoc, div_mul_cancel₀ _ hM_pos.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
  rw [one_div, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h2
  have hM_le : (M : ℝ) ≤ (n : ℝ) ^ 2 * Real.exp γ := by linarith
  have hlog := Real.log_le_log hM_pos hM_le
  rw [Real.log_mul (pow_pos hn_pos 2).ne' (Real.exp_pos γ).ne', Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog; linarith

private lemma integral_pmf_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : PMF α) (f : α → ℝ) :
    ∫ a, f a ∂P.toMeasure = ∑ a : α, (P a).toReal * f a := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton P a (measurableSet_singleton a)]

private lemma measurable_of_finite_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) : Measurable f :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private lemma prodPMF_eval_integral {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (p : Fin n → PMF α) (i : Fin n) (h : α → ℝ) :
    ∫ z, h (z i) ∂(prodPMF p).toMeasure = ∑ a : α, (p i a).toReal * h a := by
  rw [prodPMF_toMeasure]
  have hm : AEMeasurable (fun z : Fin n → α ↦ z i) (Measure.pi fun j ↦ (p j).toMeasure) :=
    (measurable_pi_apply i).aemeasurable
  have hmp : Measure.map (fun z : Fin n → α ↦ z i) (Measure.pi fun j ↦ (p j).toMeasure) =
      (p i).toMeasure :=
    (measurePreserving_eval (fun j ↦ (p j).toMeasure) i).map_eq
  have ha : AEStronglyMeasurable h
      (Measure.map (fun z : Fin n → α ↦ z i) (Measure.pi fun j ↦ (p j).toMeasure)) :=
    hmp ▸ (measurable_of_finite_singleton h).aestronglyMeasurable
  rw [← integral_map hm ha, hmp, integral_pmf_eq_sum]

private lemma prodPMF_sum_integral_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (p : Fin n → PMF α) (g : Fin n → α → ℝ) :
    ∫ z, (∑ i : Fin n, g i (z i)) ∂(prodPMF p).toMeasure =
      ∑ i : Fin n, ∑ a : α, (p i a).toReal * g i a := by
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun i _ ↦ prodPMF_eval_integral p i (g i)

private lemma prodPMF_sum_variance_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (p : Fin n → PMF α) (g : Fin n → α → ℝ) :
    Var[fun z ↦ ∑ i : Fin n, g i (z i); (prodPMF p).toMeasure] =
      ∑ i : Fin n, ∑ a : α, (p i a).toReal * (g i a - ∑ b : α, (p i b).toReal * g i b) ^ 2 := by
  rw [prodPMF_toMeasure]
  have hfun : (fun z : Fin n → α ↦ ∑ i : Fin n, g i (z i)) =
      ∑ i : Fin n, (fun z : Fin n → α ↦ g i (z i)) := by ext z; simp
  rw [hfun, variance_sum_pi fun i ↦
    (memLp_two_iff_integrable_sq (measurable_of_finite_singleton (g i)).aestronglyMeasurable).2
      Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [variance_eq_integral (measurable_of_finite_singleton (g i)).aemeasurable,
    integral_pmf_eq_sum, integral_pmf_eq_sum]

private lemma prodPMF_sum_chebyshev {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (p : Fin n → PMF α) (g : Fin n → α → ℝ)
    {c : ℝ} (hc : 0 < c) :
    (prodPMF p).toMeasure.real
        {z : Fin n → α | c ≤ |∑ i : Fin n, g i (z i) -
          ∑ i : Fin n, ∑ a : α, (p i a).toReal * g i a|} ≤
      (∑ i : Fin n, ∑ a : α,
        (p i a).toReal * (g i a - ∑ b : α, (p i b).toReal * g i b) ^ 2) / c ^ 2 := by
  let S : (Fin n → α) → ℝ := fun z ↦ ∑ i : Fin n, g i (z i)
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_of_finite_singleton (g i)).comp (measurable_pi_apply i)
  have hS_mem : MemLp S 2 (prodPMF p).toMeasure :=
    (memLp_two_iff_integrable_sq hS_meas.aestronglyMeasurable).2 Integrable.of_finite
  have hcheb := meas_ge_le_variance_div_sq hS_mem hc
  rw [prodPMF_sum_integral_eq, prodPMF_sum_variance_eq] at hcheb
  rw [measureReal_def]
  have hnn : 0 ≤ (∑ i : Fin n, ∑ a : α,
      (p i a).toReal * (g i a - ∑ b : α, (p i b).toReal * g i b) ^ 2) / c ^ 2 :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (sq_nonneg c)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq (ENNReal.toReal_ofReal hnn)

private lemma prodPMF_sum_berryEsseen {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (p : Fin n → PMF α) (g : Fin n → α → ℝ)
    (hB : 0 < ∑ i : Fin n, ∑ a : α,
      (p i a).toReal * (g i a - ∑ b : α, (p i b).toReal * g i b) ^ 2)
    (x : ℝ) :
    |(prodPMF p).toMeasure.real
        {z : Fin n → α |
          (√(∑ i : Fin n, ∑ a : α,
            (p i a).toReal * (g i a - ∑ b : α, (p i b).toReal * g i b) ^ 2))⁻¹ *
            (∑ i : Fin n, g i (z i) - ∑ i : Fin n, ∑ a : α, (p i a).toReal * g i a) ≤ x} -
          cdf (gaussianReal 0 1) x| ≤
      27 * (∑ i : Fin n, ∑ a : α,
          (p i a).toReal * |g i a - ∑ b : α, (p i b).toReal * g i b| ^ 3) /
        (√(∑ i : Fin n, ∑ a : α,
          (p i a).toReal * (g i a - ∑ b : α, (p i b).toReal * g i b) ^ 2)) ^ 3 := by
  let μ : Fin n → ℝ := fun i ↦ ∑ b : α, (p i b).toReal * g i b
  let ξ : Fin n → α → ℝ := fun i a ↦ g i a - μ i
  let X : ℕ → (Fin n → α) → ℝ := fun j z ↦ if h : j < n then ξ ⟨j, h⟩ (z ⟨j, h⟩) else 0
  have hX_meas : ∀ j < n, Measurable (X j) := fun j hj ↦ by
    have hEq : X j = fun z ↦ ξ ⟨j, hj⟩ (z ⟨j, hj⟩) := by ext z; dsimp [X]; rw [dite_eq_left hj]
    rw [hEq]
    exact (measurable_of_finite_singleton (ξ ⟨j, hj⟩)).comp
      (measurable_pi_apply (⟨j, hj⟩ : Fin n))
  have hind : iIndepFun ((Finset.range n).restrict X) (prodPMF p).toMeasure := by
    rw [prodPMF_toMeasure]
    have hind_pi : iIndepFun (fun (i : Fin n) (z : Fin n → α) ↦ ξ i (z i))
        (Measure.pi fun i ↦ (p i).toMeasure) :=
      iIndepFun_pi fun i ↦ (measurable_of_finite_singleton (ξ i)).aemeasurable
    let e : Finset.range n → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have he_inj : Function.Injective e := fun j₁ j₂ h ↦ Subtype.ext (congrArg Fin.val h)
    refine (hind_pi.precomp he_inj).congr fun j ↦ ae_of_all _ fun z ↦ ?_
    change ξ ⟨j.1, Finset.mem_range.mp j.2⟩ (z ⟨j.1, Finset.mem_range.mp j.2⟩) = X j.1 z
    dsimp only [X]; rw [dite_eq_left (Finset.mem_range.mp j.2)]
  have hcoord_int : ∀ (j : ℕ) (hj : j < n) (φ : ℝ → ℝ),
      ∫ z, φ (X j z) ∂(prodPMF p).toMeasure =
        ∑ a : α, (p ⟨j, hj⟩ a).toReal * φ (ξ ⟨j, hj⟩ a) := fun j hj φ ↦ by
    have hEq : (fun z ↦ φ (X j z)) = fun z ↦ φ (ξ ⟨j, hj⟩ (z ⟨j, hj⟩)) := by
      ext z; dsimp [X]; rw [dite_eq_left hj]
    rw [hEq]; exact prodPMF_eval_integral p ⟨j, hj⟩ (fun a ↦ φ (ξ ⟨j, hj⟩ a))
  have hmean : ∀ j < n, ∫ z, X j z ∂(prodPMF p).toMeasure = 0 := fun j hj ↦ by
    have h1 := hcoord_int j hj id
    simp only [id_def] at h1
    rw [h1]
    simp_rw [ξ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
      one_mul]
    exact sub_self _
  have hvar_eq : ∑ j ∈ Finset.range n, ∫ z, X j z ^ 2 ∂(prodPMF p).toMeasure =
      ∑ i : Fin n, ∑ a : α, (p i a).toReal * ξ i a ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ z, X j z ^ 2 ∂(prodPMF p).toMeasure)]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord_int i.1 i.2 (fun t ↦ t ^ 2)
  have hcube_eq : ∑ j ∈ Finset.range n, ∫ z, |X j z| ^ 3 ∂(prodPMF p).toMeasure =
      ∑ i : Fin n, ∑ a : α, (p i a).toReal * |ξ i a| ^ 3 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ z, |X j z| ^ 3 ∂(prodPMF p).toMeasure)]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord_int i.1 i.2 (fun t ↦ |t| ^ 3)
  have hsum_eq : ∀ z : Fin n → α,
      ∑ j ∈ Finset.range n, X j z = ∑ i : Fin n, g i (z i) - ∑ i : Fin n, μ i := fun z ↦ by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X j z)]
    have hterm : ∀ i : Fin n, X i.1 z = g i (z i) - μ i := fun i ↦ by
      dsimp only [X, ξ]; rw [dite_eq_left i.2]
    simp_rw [hterm, Finset.sum_sub_distrib]
  have hB' : 0 < ∑ j ∈ Finset.range n, ∫ z, X j z ^ 2 ∂(prodPMF p).toMeasure := by rwa [hvar_eq]
  have hsSup := sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div
    (fun j hj ↦ (hX_meas j hj).aemeasurable) hind (fun _ _ ↦ Integrable.of_finite) hmean hB'
  have hbdd : BddAbove (Set.range fun y : ℝ ↦
      |(prodPMF p).toMeasure.real
          {z | (√(∑ j ∈ Finset.range n, ∫ z', X j z' ^ 2 ∂(prodPMF p).toMeasure))⁻¹ *
            ∑ j ∈ Finset.range n, X j z ≤ y} - cdf (gaussianReal 0 1) y|) := by
    refine ⟨1, ?_⟩; rintro _ ⟨y, rfl⟩
    have hm0 : 0 ≤ (prodPMF p).toMeasure.real
        {z | (√(∑ j ∈ Finset.range n, ∫ z', X j z' ^ 2 ∂(prodPMF p).toMeasure))⁻¹ *
          ∑ j ∈ Finset.range n, X j z ≤ y} := measureReal_nonneg
    have hm1 : (prodPMF p).toMeasure.real
        {z | (√(∑ j ∈ Finset.range n, ∫ z', X j z' ^ 2 ∂(prodPMF p).toMeasure))⁻¹ *
          ∑ j ∈ Finset.range n, X j z ≤ y} ≤ 1 := measureReal_le_one
    exact abs_le.mpr
      ⟨by linarith [cdf_le_one (gaussianReal 0 1) y],
       by linarith [cdf_nonneg (gaussianReal 0 1) y]⟩
  have hpt := (le_csSup hbdd ⟨x, rfl⟩).trans hsSup
  rw [hvar_eq, hcube_eq] at hpt
  simpa only [hsum_eq, μ, ξ] using hpt

end FinitePMFHelpers

/-! ### 3. Weight-split + warden Berry–Esseen + Chebyshev lemma -/

section WardenWeightSplit

private noncomputable def wardenScore {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (z : Z) : ℝ :=
  (C.Q₁ z).toReal / (C.Q₀ z).toReal - 1

private noncomputable def wardenThird₀ {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) : ℝ :=
  ∑ z : Z, (C.Q₀ z).toReal * |wardenScore C z| ^ 3

private noncomputable def wardenVar₁ {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) : ℝ :=
  ∑ z : Z, (C.Q₁ z).toReal * (wardenScore C z - C.chiSqWarden) ^ 2

private noncomputable def wardenThird₁ {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) : ℝ :=
  ∑ z : Z, (C.Q₁ z).toReal * |wardenScore C z - C.chiSqWarden| ^ 3

private lemma wardenScore_mean_Q₀ {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) : ∑ z : Z, (C.Q₀ z).toReal * wardenScore C z = 0 := by
  have hterm : ∀ z : Z, (C.Q₀ z).toReal * wardenScore C z = (C.Q₁ z).toReal - (C.Q₀ z).toReal :=
    fun z ↦ by
      by_cases hQ : C.Q₀ z = 0
      · have hQ1 : C.Q₁ z = 0 := C.warden_ac z hQ
        simp [wardenScore, hQ, hQ1]
      · dsimp only [wardenScore]; field_simp [(ENNReal.toReal_pos hQ (C.Q₀.apply_ne_top z)).ne']
  simp_rw [hterm, Finset.sum_sub_distrib, C.Q₁.sum_toReal_eq_one, C.Q₀.sum_toReal_eq_one, sub_self]

private lemma wardenScore_sq_Q₀ {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) :
    ∑ z : Z, (C.Q₀ z).toReal * wardenScore C z ^ 2 = C.chiSqWarden := by
  rw [BinaryCovertDMC.chiSqWarden_def, chiSqPMF_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hQ : C.Q₀ z = 0
  · simp [wardenScore, hQ]
  · dsimp only [wardenScore]; field_simp [(ENNReal.toReal_pos hQ (C.Q₀.apply_ne_top z)).ne']

private lemma wardenScore_mean_Q₁ {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) :
    ∑ z : Z, (C.Q₁ z).toReal * wardenScore C z = C.chiSqWarden := by
  rw [BinaryCovertDMC.chiSqWarden_def, chiSqPMF_eq_sum_sq_div_sub_one C.Q₁ C.Q₀ C.warden_ac]
  have hterm : ∀ z : Z, (C.Q₁ z).toReal * wardenScore C z =
      (C.Q₁ z).toReal ^ 2 / (C.Q₀ z).toReal - (C.Q₁ z).toReal := fun z ↦ by
    by_cases hQ : C.Q₀ z = 0
    · simp [wardenScore, hQ]
    · dsimp only [wardenScore]; field_simp [(ENNReal.toReal_pos hQ (C.Q₀.apply_ne_top z)).ne']
  simp_rw [hterm, Finset.sum_sub_distrib, C.Q₁.sum_toReal_eq_one]

private lemma wardenScore_mean_channel {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (b : Bool) :
    ∑ z : Z, (C.wardenChannel b z).toReal * wardenScore C z =
      if b = true then C.chiSqWarden else 0 := by
  cases b
  · simpa [BinaryCovertDMC.Q₀_def] using wardenScore_mean_Q₀ C
  · simpa [BinaryCovertDMC.Q₁_def] using wardenScore_mean_Q₁ C

private lemma wardenScore_sum_mean_eq {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {n : ℕ} (x : Fin n → Bool) :
    ∑ i : Fin n, ∑ z : Z, (C.wardenChannel (x i) z).toReal * wardenScore C z =
      (hammingWeight x : ℝ) * C.chiSqWarden := by
  simp_rw [wardenScore_mean_channel]; exact sum_ite_true_const x C.chiSqWarden

private lemma wardenScore_sum_var_eq {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {n : ℕ} (x : Fin n → Bool) :
    ∑ i : Fin n, ∑ z : Z, (C.wardenChannel (x i) z).toReal *
        (wardenScore C z - ∑ b : Z, (C.wardenChannel (x i) b).toReal * wardenScore C b) ^ 2 =
      (hammingWeight x : ℝ) * wardenVar₁ C + ((n - hammingWeight x : ℕ) : ℝ) * C.chiSqWarden := by
  have hvar_i : ∀ i : Fin n, ∑ z : Z, (C.wardenChannel (x i) z).toReal *
      (wardenScore C z - ∑ b : Z, (C.wardenChannel (x i) b).toReal * wardenScore C b) ^ 2 =
      if x i = true then wardenVar₁ C else C.chiSqWarden := fun i ↦ by
    rw [wardenScore_mean_channel]; cases hx : x i
    · simpa [← BinaryCovertDMC.Q₀_def] using wardenScore_sq_Q₀ C
    · simp only [↓reduceIte, ← BinaryCovertDMC.Q₁_def]; rfl
  simp_rw [hvar_i]; exact sum_ite_true_else x (wardenVar₁ C) C.chiSqWarden

private lemma gaussianQ_sub_ge_of_shift {Γ r n : ℝ}
    (hΓ : 0 < Γ) (hr : 0 < r) (hsmall : r / √n ≤ 1) (hn : 0 < n) :
    gaussianQ (Γ + r / √n) ≤
      gaussianQ Γ - gaussianPDFReal 0 1 (Γ + 1) * (r / √n) := by
  have hsqrt_pos : 0 < √n := Real.sqrt_pos.mpr hn
  have hlt : Γ < Γ + r / √n := lt_add_of_pos_right Γ (div_pos hr hsqrt_pos)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope gaussianQ (fun x ↦ -gaussianPDFReal 0 1 x)
    hlt continuous_gaussianQ.continuousOn (fun x _ ↦ hasDerivAt_gaussianQ x)
  have heq : gaussianQ (Γ + r / √n) - gaussianQ Γ = -gaussianPDFReal 0 1 ξ * (r / √n) := by
    rw [hslope, show Γ + r / √n - Γ = r / √n by ring,
      div_mul_cancel₀ _ (div_ne_zero hr.ne' hsqrt_pos.ne')]
  have hφ_ge : gaussianPDFReal 0 1 (Γ + 1) ≤ gaussianPDFReal 0 1 ξ := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one,
      show -(ξ ^ 2 / 2) = -ξ ^ 2 / 2 by ring,
      show -((Γ + 1) ^ 2 / 2) = -(Γ + 1) ^ 2 / 2 by ring]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [hξ.1, hξ.2]
  linarith [mul_le_mul_of_nonneg_right hφ_ge (div_nonneg hr.le hsqrt_pos.le)]

private lemma warden_null_tail_le {Y Z : Type*} [Fintype Y] [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (C : BinaryCovertDMC Y Z) {δ : ℝ} (hδ1 : δ < 1)
    (hδ0 : 0 < δ) {n : ℕ} (hn : 0 < n) :
    (constProdPMF C.Q₀ n).toMeasure.real
        {z : Fin n → Z | gaussianQInv ((1 - δ) / 2) * √((n : ℝ) * C.chiSqWarden) <
          ∑ i : Fin n, wardenScore C (z i)} ≤
      (1 - δ) / 2 + (27 * wardenThird₀ C / (√C.chiSqWarden) ^ 3) / √(n : ℝ) := by
  let Γ : ℝ := gaussianQInv ((1 - δ) / 2)
  have hΓ_mem : (1 - δ) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hχ_pos : 0 < C.chiSqWarden := C.chiSqWarden_pos
  let p₀ : Fin n → PMF Z := fun _ ↦ C.Q₀
  have hB₀ : ∑ i : Fin n, ∑ z : Z, (p₀ i z).toReal *
      (wardenScore C z - ∑ b : Z, (p₀ i b).toReal * wardenScore C b) ^ 2 =
      (n : ℝ) * C.chiSqWarden := by
    have h1 : ∀ i : Fin n, ∑ z : Z, (p₀ i z).toReal *
        (wardenScore C z - ∑ b : Z, (p₀ i b).toReal * wardenScore C b) ^ 2 = C.chiSqWarden :=
      fun _ ↦ by simp only [p₀, wardenScore_mean_Q₀, sub_zero, wardenScore_sq_Q₀]
    simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hμ₀ : ∑ i : Fin n, ∑ z : Z, (p₀ i z).toReal * wardenScore C z = 0 := by
    simp_rw [p₀, wardenScore_mean_Q₀, Finset.sum_const_zero]
  have hρ₀ : ∑ i : Fin n, ∑ z : Z, (p₀ i z).toReal *
      |wardenScore C z - ∑ b : Z, (p₀ i b).toReal * wardenScore C b| ^ 3 =
      (n : ℝ) * wardenThird₀ C := by
    have h1 : ∀ i : Fin n, ∑ z : Z, (p₀ i z).toReal *
        |wardenScore C z - ∑ b : Z, (p₀ i b).toReal * wardenScore C b| ^ 3 = wardenThird₀ C :=
      fun _ ↦ by simp only [p₀, wardenScore_mean_Q₀, sub_zero]; rfl
    simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hbe₀ := prodPMF_sum_berryEsseen p₀ (fun _ ↦ wardenScore C)
    (hB₀.symm ▸ mul_pos hn_pos hχ_pos) Γ
  rw [hB₀, hμ₀, hρ₀, ← constProdPMF_def, berryEsseen_coeff_rescale hn_pos hχ_pos] at hbe₀
  let τ : ℝ := Γ * √((n : ℝ) * C.chiSqWarden)
  have hset_le : {z : Fin n → Z |
      (√((n : ℝ) * C.chiSqWarden))⁻¹ * (∑ i : Fin n, wardenScore C (z i) - 0) ≤ Γ} =
      {z | ∑ i : Fin n, wardenScore C (z i) ≤ τ} := by
    ext z; simp only [Set.mem_ofPred_eq, sub_zero, τ]
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hn_pos hχ_pos)), mul_comm Γ]
  rw [hset_le] at hbe₀
  have hcompl := measureReal_setOf_gt_eq_one_sub_le (constProdPMF C.Q₀ n)
    (fun z ↦ ∑ i : Fin n, wardenScore C (z i)) τ
  have hcdf : 1 - cdf (gaussianReal 0 1) Γ = (1 - δ) / 2 := by
    rw [← gaussianQ_eq_one_sub_cdf, gaussianQ_gaussianQInv hΓ_mem]
  linarith [(abs_le.mp hbe₀).1]

private lemma warden_alt_lower_tail_chebyshev {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (C : BinaryCovertDMC Y Z)
    {δ C_big : ℝ} (hδ1 : δ < 1)
    (hC_big_ge : 2 * gaussianQInv ((1 - δ) / 2) / √C.chiSqWarden < C_big)
    (hC_big_cheb : 2 * √(4 * (C.chiSqWarden + wardenVar₁ C) / (1 - δ)) / C.chiSqWarden ≤ C_big)
    {n : ℕ} (hn : 0 < n) {x : Fin n → Bool}
    (hbig : C_big * √(n : ℝ) ≤ (hammingWeight x : ℝ)) :
    (channelProdPMF C.wardenChannel x).toMeasure.real
        {z : Fin n → Z | ∑ i : Fin n, wardenScore C (z i) ≤
          gaussianQInv ((1 - δ) / 2) * √((n : ℝ) * C.chiSqWarden)} ≤
      (1 - δ) / 4 := by
  let Γ : ℝ := gaussianQInv ((1 - δ) / 2)
  let τ : ℝ := Γ * √((n : ℝ) * C.chiSqWarden)
  let w : ℕ := hammingWeight x
  let V_max : ℝ := C.chiSqWarden + wardenVar₁ C
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hχ_pos : 0 < C.chiSqWarden := C.chiSqWarden_pos
  have hsqχ_pos : 0 < √C.chiSqWarden := Real.sqrt_pos.mpr hχ_pos
  have hσ₁_nn : 0 ≤ wardenVar₁ C :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hV_max_pos : 0 < V_max := by dsimp only [V_max]; linarith
  have hC_big_pos : 0 < C_big :=
    (div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (div_pos (by positivity)
      (sub_pos.mpr hδ1)))) hχ_pos).trans_le hC_big_cheb
  let px : Fin n → PMF Z := fun i ↦ C.wardenChannel (x i)
  let gx : Fin n → Z → ℝ := fun _ ↦ wardenScore C
  have hmean_sum := wardenScore_sum_mean_eq C x
  have hvar_sum := wardenScore_sum_var_eq C x
  have hτ_le : τ ≤ (1 / 2 : ℝ) * (w : ℝ) * C.chiSqWarden := by
    have h2 : (2 * Γ / √C.chiSqWarden) * √(n : ℝ) ≤ (w : ℝ) :=
      (mul_le_mul_of_nonneg_right hC_big_ge.le hsqrt_n_pos.le).trans hbig
    have h3 : 2 * Γ * √(n : ℝ) / √C.chiSqWarden * C.chiSqWarden = 2 * τ := by
      dsimp only [τ]; rw [Real.sqrt_mul hn_pos.le]; field_simp [hsqχ_pos.ne']
      rw [Real.sq_sqrt hχ_pos.le]
    have h4 := mul_le_mul_of_nonneg_right h2 hχ_pos.le
    rw [show 2 * Γ / √C.chiSqWarden * √(n : ℝ) * C.chiSqWarden =
      2 * Γ * √(n : ℝ) / √C.chiSqWarden * C.chiSqWarden by ring, h3] at h4
    linarith
  have hc_pos : 0 < (w : ℝ) * C.chiSqWarden - τ := by
    have hpos1 : 0 < (1 / 2 : ℝ) * (C_big * √(n : ℝ)) * C.chiSqWarden := by positivity
    have hpos2 : (1 / 2 : ℝ) * (C_big * √(n : ℝ)) * C.chiSqWarden ≤
        (1 / 2 : ℝ) * (w : ℝ) * C.chiSqWarden := by nlinarith [hχ_pos.le]
    linarith
  have hcheb := prodPMF_sum_chebyshev px gx hc_pos
  have hsub_event : {z : Fin n → Z | ∑ i : Fin n, wardenScore C (z i) ≤ τ} ⊆
      {z : Fin n → Z | (w : ℝ) * C.chiSqWarden - τ ≤
        |∑ i : Fin n, gx i (z i) - ∑ i : Fin n, ∑ z' : Z, (px i z').toReal * gx i z'|} := by
    intro z hz; simp only [Set.mem_ofPred_eq] at hz ⊢; rw [hmean_sum]
    exact le_trans (by linarith) (neg_le_abs _)
  have hmeas_le : (channelProdPMF C.wardenChannel x).toMeasure.real
      {z | ∑ i : Fin n, wardenScore C (z i) ≤ τ} ≤
      (channelProdPMF C.wardenChannel x).toMeasure.real
        {z | (w : ℝ) * C.chiSqWarden - τ ≤
          |∑ i : Fin n, gx i (z i) - ∑ i : Fin n, ∑ z' : Z, (px i z').toReal * gx i z'|} := by
    rw [channelProdPMF_def]; exact measureReal_mono hsub_event
  have hvar_le : (w : ℝ) * wardenVar₁ C + ((n - w : ℕ) : ℝ) * C.chiSqWarden ≤ (n : ℝ) * V_max := by
    have h1 : ((n - w : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n w
    have h2 : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hammingWeight_le x
    dsimp only [V_max]; nlinarith [hχ_pos.le, hσ₁_nn]
  have hden_ge : (n : ℝ) * (C_big * C.chiSqWarden / 2) ^ 2 ≤
      ((w : ℝ) * C.chiSqWarden - τ) ^ 2 := by
    have h1 : √(n : ℝ) * (C_big * C.chiSqWarden / 2) ≤ (w : ℝ) * C.chiSqWarden - τ := by
      have h2 : (1 / 2 : ℝ) * (C_big * √(n : ℝ)) * C.chiSqWarden ≤
          (1 / 2 : ℝ) * (w : ℝ) * C.chiSqWarden := by nlinarith [hχ_pos.le]
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow, Real.sq_sqrt hn_pos.le] at hsq
  have hdiv_le : ((w : ℝ) * wardenVar₁ C + ((n - w : ℕ) : ℝ) * C.chiSqWarden) /
      ((w : ℝ) * C.chiSqWarden - τ) ^ 2 ≤ (1 - δ) / 4 := by
    refine (div_le_div₀ (by positivity) hvar_le (by positivity) hden_ge).trans ?_
    rw [mul_div_mul_left _ _ hn_pos.ne']
    have hCbig_sq : 4 * V_max / (1 - δ) ≤ (C_big * C.chiSqWarden / 2) ^ 2 := by
      have hcb2 : √(4 * V_max / (1 - δ)) ≤ C_big * C.chiSqWarden / 2 := by
        have := mul_le_mul_of_nonneg_right hC_big_cheb hχ_pos.le
        rw [div_mul_cancel₀ _ hχ_pos.ne'] at this; linarith
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcb2 2
      rwa [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hV_max_pos.le)
        (sub_pos.mpr hδ1).le)] at hsq
    rw [div_le_iff₀ (by positivity)] at hCbig_sq ⊢; linarith
  rw [hvar_sum] at hcheb; exact (hmeas_le.trans hcheb).trans hdiv_le

private lemma warden_alt_lower_tail_berryEsseen {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (C : BinaryCovertDMC Y Z)
    {δ C_big C₀ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC_big_pos : 0 < C_big) (hC₀_nn : 0 ≤ C₀)
    {n : ℕ} (hn_ge_1 : (1 : ℝ) ≤ √(n : ℝ)) (h4C : 4 * C_big ^ 2 ≤ √(n : ℝ))
    (hR_le : ((C₀ + (27 * max (wardenThird₀ C) (wardenThird₁ C) /
        (√(C.chiSqWarden / 2)) ^ 3) + 2) /
        gaussianPDFReal 0 1 (gaussianQInv ((1 - δ) / 2) + 1)) ≤ √(n : ℝ))
    {x : Fin n → Bool}
    (hw_lo : (2 * gaussianQInv ((1 - δ) / 2) / √C.chiSqWarden) * √(n : ℝ) +
        (gaussianQInv ((1 - δ) / 2) * (C_big * |wardenVar₁ C - C.chiSqWarden| / √C.chiSqWarden) +
          ((C₀ + (27 * max (wardenThird₀ C) (wardenThird₁ C) / (√(C.chiSqWarden / 2)) ^ 3) + 2) /
            gaussianPDFReal 0 1 (gaussianQInv ((1 - δ) / 2) + 1)) *
          (√C.chiSqWarden + C_big * |wardenVar₁ C - C.chiSqWarden| / √C.chiSqWarden)) /
          C.chiSqWarden ≤ (hammingWeight x : ℝ))
    (hmid : (hammingWeight x : ℝ) < C_big * √(n : ℝ)) :
    (channelProdPMF C.wardenChannel x).toMeasure.real
        {z : Fin n → Z | ∑ i : Fin n, wardenScore C (z i) ≤
          gaussianQInv ((1 - δ) / 2) * √((n : ℝ) * C.chiSqWarden)} ≤
      (1 - δ) / 2 - (C₀ + 2) / √(n : ℝ) := by
  let Γ : ℝ := gaussianQInv ((1 - δ) / 2)
  have hΓ_pos : 0 < Γ := gaussianQInv_pos_half_one_sub hδ0 hδ1
  have hΓ_mem : (1 - δ) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let τ : ℝ := Γ * √((n : ℝ) * C.chiSqWarden)
  let w : ℕ := hammingWeight x
  let M₃ : ℝ := max (wardenThird₀ C) (wardenThird₁ C)
  let C_be : ℝ := 27 * M₃ / (√(C.chiSqWarden / 2)) ^ 3
  let K_A : ℝ := C_big * |wardenVar₁ C - C.chiSqWarden| / √C.chiSqWarden
  let φ_min : ℝ := gaussianPDFReal 0 1 (Γ + 1)
  let R_need : ℝ := (C₀ + C_be + 2) / φ_min
  let c_num : ℝ := R_need * (√C.chiSqWarden + K_A)
  let C₁ : ℝ := (Γ * K_A + c_num) / C.chiSqWarden
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hsq := pow_le_pow_left₀ zero_le_one hn_ge_1 2
    rw [one_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq; linarith
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hχ_pos : 0 < C.chiSqWarden := C.chiSqWarden_pos
  have hsqχ_pos : 0 < √C.chiSqWarden := Real.sqrt_pos.mpr hχ_pos
  have hσ₁_nn : 0 ≤ wardenVar₁ C :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hM₃_nn : 0 ≤ M₃ := le_trans (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (abs_nonneg _) 3)) (le_max_left _ _)
  have hC_be_nn : 0 ≤ C_be := div_nonneg (mul_nonneg (by norm_num) hM₃_nn) (by positivity)
  have hK_A_nn : 0 ≤ K_A := by positivity
  have hφ_min_pos : 0 < φ_min := gaussianPDFReal_pos 0 1 (Γ + 1) one_ne_zero
  have hR_need_pos : 0 < R_need := div_pos (by linarith) hφ_min_pos
  have hc_num_pos : 0 < c_num := mul_pos hR_need_pos (by positivity)
  have hC₁_nn : 0 ≤ C₁ :=
    div_nonneg (add_nonneg (mul_nonneg hΓ_pos.le hK_A_nn) hc_num_pos.le) hχ_pos.le
  have hC₁_num : C₁ * C.chiSqWarden - Γ * K_A = c_num := by
    dsimp only [C₁]; field_simp [hχ_pos.ne']; ring
  let px : Fin n → PMF Z := fun i ↦ C.wardenChannel (x i)
  let gx : Fin n → Z → ℝ := fun _ ↦ wardenScore C
  have hmean_sum := wardenScore_sum_mean_eq C x
  have hvar_sum := wardenScore_sum_var_eq C x
  have hw_le_n : w ≤ n := hammingWeight_le x
  let B : ℝ := (w : ℝ) * wardenVar₁ C + ((n - w : ℕ) : ℝ) * C.chiSqWarden
  have hw_half : (w : ℝ) ≤ (n : ℝ) / 2 := by
    have h2 : 4 * C_big ^ 2 * √(n : ℝ) ≤ (n : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_right h4C hsqrt_n_pos.le
      rwa [Real.mul_self_sqrt hn_pos.le] at h3
    have h4 : (C_big * √(n : ℝ)) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by
      nlinarith [sq_nonneg (√(n : ℝ)), Real.sq_sqrt hn_pos.le]
    have h5 := Real.sqrt_le_sqrt h4
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h5; linarith
  have hB_ge : (n : ℝ) * (C.chiSqWarden / 2) ≤ B := by
    have hnw_ge : (n : ℝ) / 2 ≤ ((n - w : ℕ) : ℝ) := by rw [Nat.cast_sub hw_le_n]; linarith
    dsimp only [B]; nlinarith [mul_le_mul_of_nonneg_right hnw_ge hχ_pos.le,
      mul_nonneg (Nat.cast_nonneg w) hσ₁_nn]
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB_ge
  have hsqrtB_pos : 0 < √B := Real.sqrt_pos.mpr hB_pos
  let t : ℝ := (τ - (w : ℝ) * C.chiSqWarden) / √B
  have hbe := prodPMF_sum_berryEsseen px gx (hvar_sum.symm ▸ hB_pos) t
  rw [hvar_sum, hmean_sum] at hbe
  have hset_eq : {z : Fin n → Z |
      (√B)⁻¹ * (∑ i : Fin n, gx i (z i) - (w : ℝ) * C.chiSqWarden) ≤ t} =
      {z : Fin n → Z | ∑ i : Fin n, wardenScore C (z i) ≤ τ} := by
    ext z; simp only [Set.mem_ofPred_eq, t]
    have hS : ∑ i : Fin n, gx i (z i) = ∑ i : Fin n, wardenScore C (z i) := rfl
    rw [hS, inv_mul_le_iff₀ hsqrtB_pos, mul_div_cancel₀ _ hsqrtB_pos.ne']
    constructor <;> intro h <;> linarith
  change |(channelProdPMF C.wardenChannel x).toMeasure.real
      {z | (√B)⁻¹ * (∑ i : Fin n, gx i (z i) - (w : ℝ) * C.chiSqWarden) ≤ t} -
      cdf (gaussianReal 0 1) t| ≤ _ at hbe
  rw [hset_eq] at hbe
  have hbe_err : 27 * (∑ i : Fin n, ∑ z : Z, (px i z).toReal *
      |wardenScore C z - ∑ b : Z, (px i b).toReal * wardenScore C b| ^ 3) / (√B) ^ 3 ≤
      C_be / √(n : ℝ) := by
    have hcube_i : ∀ i : Fin n, ∑ z : Z, (px i z).toReal *
        |wardenScore C z - ∑ b : Z, (px i b).toReal * wardenScore C b| ^ 3 ≤ M₃ := fun i ↦ by
      rw [wardenScore_mean_channel]
      cases hx : x i
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, px, hx, ← BinaryCovertDMC.Q₀_def]
        exact le_max_left _ _
      · simp only [↓reduceIte, px, hx, ← BinaryCovertDMC.Q₁_def]; exact le_max_right _ _
    have hcube_sum : ∑ i : Fin n, ∑ z : Z, (px i z).toReal *
        |wardenScore C z - ∑ b : Z, (px i b).toReal * wardenScore C b| ^ 3 ≤ (n : ℝ) * M₃ :=
      (Finset.sum_le_sum fun i _ ↦ hcube_i i).trans (by simp)
    have hden : (√((n : ℝ) * (C.chiSqWarden / 2))) ^ 3 ≤ (√B) ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hB_ge) 3
    have hnum : 27 * ∑ i : Fin n, ∑ z : Z, (px i z).toReal *
        |wardenScore C z - ∑ b : Z, (px i b).toReal * wardenScore C b| ^ 3 ≤
        27 * ((n : ℝ) * M₃) := mul_le_mul_of_nonneg_left hcube_sum (by norm_num)
    calc (27 * ∑ i : Fin n, ∑ z : Z, (px i z).toReal *
          |wardenScore C z - ∑ b : Z, (px i b).toReal * wardenScore C b| ^ 3) / (√B) ^ 3
        ≤ (27 * ((n : ℝ) * M₃)) / (√((n : ℝ) * (C.chiSqWarden / 2))) ^ 3 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = C_be / √(n : ℝ) := berryEsseen_coeff_rescale hn_pos (half_pos hχ_pos)
  let A₀ : ℝ := √((n : ℝ) * C.chiSqWarden)
  have hA₀_pos : 0 < A₀ := Real.sqrt_pos.mpr (mul_pos hn_pos hχ_pos)
  have hA_diff : √B ≤ A₀ + K_A := by
    have hB_diff : B - (n : ℝ) * C.chiSqWarden ≤
        C_big * |wardenVar₁ C - C.chiSqWarden| * √(n : ℝ) := by
      rw [show B - (n : ℝ) * C.chiSqWarden = (w : ℝ) * (wardenVar₁ C - C.chiSqWarden) by
        dsimp only [B]; rw [Nat.cast_sub hw_le_n]; ring]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg w)).trans
        ((mul_le_mul_of_nonneg_right (hmid.le : (w : ℝ) ≤ _) (abs_nonneg _)).trans_eq (by ring))
    have hKA_eq : (C_big * |wardenVar₁ C - C.chiSqWarden| * √(n : ℝ)) / A₀ = K_A := by
      dsimp only [A₀, K_A]; rw [Real.sqrt_mul hn_pos.le]
      field_simp [hsqrt_n_pos.ne', hsqχ_pos.ne']
    rw [← hKA_eq]
    exact sqrt_le_sqrt_add_div hB_pos.le (mul_pos hn_pos hχ_pos) (by positivity) hB_diff
  have hμ_sub_τ : Γ * A₀ + C₁ * C.chiSqWarden ≤ (w : ℝ) * C.chiSqWarden - τ := by
    have hw_mul := mul_le_mul_of_nonneg_right hw_lo hχ_pos.le
    have h2Γ : (2 * Γ / √C.chiSqWarden * √(n : ℝ) + C₁) * C.chiSqWarden =
        2 * Γ * A₀ + C₁ * C.chiSqWarden := by
      have hdivχ : C.chiSqWarden / √C.chiSqWarden = √C.chiSqWarden := by
        rw [div_eq_iff hsqχ_pos.ne', Real.mul_self_sqrt hχ_pos.le]
      dsimp only [A₀]; rw [Real.sqrt_mul hn_pos.le]
      calc (2 * Γ / √C.chiSqWarden * √(n : ℝ) + C₁) * C.chiSqWarden
          = 2 * Γ * √(n : ℝ) * (C.chiSqWarden / √C.chiSqWarden) + C₁ * C.chiSqWarden := by ring
        _ = 2 * Γ * (√(n : ℝ) * √C.chiSqWarden) + C₁ * C.chiSqWarden := by rw [hdivχ]; ring
    change ((2 * Γ / √C.chiSqWarden) * √(n : ℝ) + C₁) * C.chiSqWarden ≤ _ at hw_mul
    rw [h2Γ] at hw_mul; dsimp only [τ, A₀] at *; linarith
  have hneg_t : Γ + c_num / ((√C.chiSqWarden + K_A) * √(n : ℝ)) ≤ -t := by
    have h1 : Γ * A₀ + C₁ * C.chiSqWarden = Γ * (A₀ + K_A) + c_num := by linarith [hC₁_num]
    have h_nt_nn : 0 ≤ -t := by
      have : 0 ≤ (w : ℝ) * C.chiSqWarden - τ :=
        (add_nonneg (mul_nonneg hΓ_pos.le hA₀_pos.le) (mul_nonneg hC₁_nn hχ_pos.le)).trans hμ_sub_τ
      rw [show -t = ((w : ℝ) * C.chiSqWarden - τ) / √B by dsimp only [t]; ring]
      exact div_nonneg this hsqrtB_pos.le
    have h2 : Γ * (A₀ + K_A) + c_num ≤ -t * (A₀ + K_A) := by
      have hnt : -t * √B = (w : ℝ) * C.chiSqWarden - τ := by
        dsimp only [t]; field_simp [hsqrtB_pos.ne']; ring
      linarith [mul_le_mul_of_nonneg_left hA_diff h_nt_nn]
    have hAK_pos : 0 < A₀ + K_A := by positivity
    have hAK_le : A₀ + K_A ≤ (√C.chiSqWarden + K_A) * √(n : ℝ) := by
      dsimp only [A₀]; rw [Real.sqrt_mul hn_pos.le]; nlinarith [hK_A_nn, hn_ge_1]
    have hdiv : Γ + c_num / (A₀ + K_A) ≤ -t := by
      rw [← mul_le_mul_iff_left₀ hAK_pos, add_mul, div_mul_cancel₀ _ hAK_pos.ne']; linarith
    linarith [div_le_div_of_nonneg_left hc_num_pos.le hAK_pos hAK_le]
  have hq_le : gaussianQ (-t) ≤ (1 - δ) / 2 - (C₀ + C_be + 2) / √(n : ℝ) := by
    have hanti := antitone_gaussianQ hneg_t
    have hc_eq : c_num / ((√C.chiSqWarden + K_A) * √(n : ℝ)) = R_need / √(n : ℝ) := by
      dsimp only [c_num]; field_simp [(by positivity : √C.chiSqWarden + K_A ≠ 0), hsqrt_n_pos.ne']
    rw [hc_eq] at hanti
    have hshift := gaussianQ_sub_ge_of_shift hΓ_pos hR_need_pos
      ((div_le_one hsqrt_n_pos).mpr hR_le) hn_pos
    have hφ_cancel : φ_min * (R_need / √(n : ℝ)) = (C₀ + C_be + 2) / √(n : ℝ) := by
      dsimp only [R_need]; rw [mul_div_assoc', mul_div_cancel₀ _ hφ_min_pos.ne']
    rw [gaussianQ_gaussianQInv hΓ_mem, hφ_cancel] at hshift
    exact hanti.trans hshift
  rw [show cdf (gaussianReal 0 1) t = gaussianQ (-t) by rw [gaussianQ_eq_cdf_neg, neg_neg]] at hbe
  dsimp only [gx] at hbe
  have hsplit_div : (C₀ + C_be + 2) / √(n : ℝ) = (C₀ + 2) / √(n : ℝ) + C_be / √(n : ℝ) := by ring
  linarith only [(abs_le.mp hbe).2, hbe_err, hq_le, hsplit_div]

/-- **Warden weight-split + Berry–Esseen + Chebyshev lemma**: for any binary covert DMC `C` and
covertness level `0 < δ < 1`, there exist constants `C₁` and `n₀ ≥ 1` depending only on `C` and
`δ` such that for any `(M, K, n)` covert code with `n ≥ n₀` satisfying
`tvPMF (code.inducedWardenDist C) (constProdPMF C.Q₀ n) ≤ δ`, there exists a secret key `s₀` and a
message subset `S₀` of size at least `M / n` whose codewords all have Hamming weight strictly less
than `(2 * gaussianQInv ((1 - δ) / 2) / √C.chiSqWarden) * √n + C₁`. -/
theorem exists_key_subcode_bounded_weight {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C₁ : ℝ) (n₀ : ℕ), 0 < n₀ ∧
      ∀ {M K n : ℕ}, n₀ ≤ n → ∀ (code : CovertCode Y Z M K n),
        tvPMF (code.inducedWardenDist C) (constProdPMF C.Q₀ n) ≤ δ →
          ∃ (s₀ : Fin K) (S₀ : Finset (Fin M)),
            (M : ℝ) / (n : ℝ) ≤ (S₀.card : ℝ) ∧
              ∀ w ∈ S₀, (hammingWeight (code.encoder s₀ w) : ℝ) <
                (2 * gaussianQInv ((1 - δ) / 2) / √C.chiSqWarden) * √(n : ℝ) + C₁ := by
  classical
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  let Γ : ℝ := gaussianQInv ((1 - δ) / 2)
  have hΓ_pos : 0 < Γ := gaussianQInv_pos_half_one_sub hδ0 hδ1
  have hχ_pos : 0 < C.chiSqWarden := C.chiSqWarden_pos
  have hsqχ_pos : 0 < √C.chiSqWarden := Real.sqrt_pos.mpr hχ_pos
  have hσ₁_nn : 0 ≤ wardenVar₁ C :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hρ₀_nn : 0 ≤ wardenThird₀ C :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (abs_nonneg _) 3)
  let C₀ : ℝ := 27 * wardenThird₀ C / (√C.chiSqWarden) ^ 3
  have hC₀_nn : 0 ≤ C₀ := div_nonneg (mul_nonneg (by norm_num) hρ₀_nn) (pow_nonneg hsqχ_pos.le 3)
  let V_max : ℝ := C.chiSqWarden + wardenVar₁ C
  let C_big : ℝ := max (2 * Γ / √C.chiSqWarden + 1)
    (2 * √(4 * V_max / (1 - δ)) / C.chiSqWarden)
  have hC_big_ge : 2 * Γ / √C.chiSqWarden < C_big := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hC_big_cheb : 2 * √(4 * V_max / (1 - δ)) / C.chiSqWarden ≤ C_big := le_max_right _ _
  have hC_big_pos : 0 < C_big := lt_trans (by positivity) hC_big_ge
  let C_be : ℝ := 27 * max (wardenThird₀ C) (wardenThird₁ C) / (√(C.chiSqWarden / 2)) ^ 3
  let K_A : ℝ := C_big * |wardenVar₁ C - C.chiSqWarden| / √C.chiSqWarden
  let R_need : ℝ := (C₀ + C_be + 2) / gaussianPDFReal 0 1 (Γ + 1)
  let C₁ : ℝ := (Γ * K_A + R_need * (√C.chiSqWarden + K_A)) / C.chiSqWarden
  let A_thr : ℝ := max (max 1 (4 * C_big ^ 2)) (max R_need (4 * (C₀ + C_be + 2) / (1 - δ)))
  let n₀ : ℕ := Nat.ceil (A_thr ^ 2) + 1
  have hn₀_pos : 0 < n₀ := Nat.succ_pos _
  refine ⟨C₁, n₀, hn₀_pos, fun {M K n} hn code htv ↦ ?_⟩
  have hn_lt : 0 < n := lt_of_lt_of_le hn₀_pos hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_lt
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_n_ge : A_thr ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le
    ((Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn))
  have hn_ge_1 : (1 : ℝ) ≤ √(n : ℝ) :=
    (le_trans (le_max_left 1 _) (le_max_left _ _)).trans hsqrt_n_ge
  have h_4Cbig : 4 * C_big ^ 2 ≤ √(n : ℝ) :=
    (le_trans (le_max_right 1 _) (le_max_left _ _)).trans hsqrt_n_ge
  have h_R_le : R_need ≤ √(n : ℝ) :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hsqrt_n_ge
  have hC₀_quarter : (C₀ + 2) / √(n : ℝ) ≤ (1 - δ) / 4 := by
    have h_err_small : 4 * (C₀ + C_be + 2) / (1 - δ) ≤ √(n : ℝ) :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hsqrt_n_ge
    have h4 : 4 * (C₀ + 2) ≤ (1 - δ) * √(n : ℝ) := by
      have := (div_le_iff₀ (sub_pos.mpr hδ1)).mp h_err_small; linarith [show 0 ≤ C_be by positivity]
    rw [div_le_div_iff₀ hsqrt_n_pos (by norm_num)]; linarith
  let S_stat : (Fin n → Z) → ℝ := fun z ↦ ∑ i : Fin n, wardenScore C (z i)
  let τ : ℝ := Γ * √((n : ℝ) * C.chiSqWarden)
  let E_test : Set (Fin n → Z) := {z | τ < S_stat z}
  have hstep1 : (constProdPMF C.Q₀ n).toMeasure.real E_test ≤ (1 - δ) / 2 + C₀ / √(n : ℝ) :=
    warden_null_tail_le C hδ1 hδ0 hn_lt
  let w₀ : ℝ := (2 * Γ / √C.chiSqWarden) * √(n : ℝ) + C₁
  have hstep2 : ∀ x : Fin n → Bool, w₀ ≤ (hammingWeight x : ℝ) →
      (channelProdPMF C.wardenChannel x).toMeasure.real {z | S_stat z ≤ τ} ≤
        (1 - δ) / 2 - (C₀ + 2) / √(n : ℝ) := fun x hx_w ↦ by
    rcases le_or_gt (C_big * √(n : ℝ)) (hammingWeight x : ℝ) with hbig | hmid
    · linarith [warden_alt_lower_tail_chebyshev C hδ1 hC_big_ge hC_big_cheb hn_lt hbig]
    · exact warden_alt_lower_tail_berryEsseen C hδ0 hδ1 hC_big_pos hC₀_nn hn_ge_1 h_4Cbig h_R_le
        hx_w hmid
  let bad : Finset (Fin K × Fin M) :=
    Finset.univ.filter fun p ↦ w₀ ≤ (hammingWeight (code.encoder p.1 p.2) : ℝ)
  let good : Finset (Fin K × Fin M) :=
    Finset.univ.filter fun p ↦ ¬(w₀ ≤ (hammingWeight (code.encoder p.1 p.2) : ℝ))
  have hpart : bad.card + good.card = K * M := by
    simpa [bad, good, Fintype.card_prod, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K × Fin M)))
        (p := fun p ↦ w₀ ≤ (hammingWeight (code.encoder p.1 p.2) : ℝ))
  have hgood_ge : (K : ℝ) * (M : ℝ) / (n : ℝ) ≤ (good.card : ℝ) := by
    by_contra hlt; push Not at hlt
    have hbad_gt : (bad.card : ℝ) > (1 - 1 / (n : ℝ)) * ((K : ℝ) * (M : ℝ)) := by
      have h1 : (bad.card : ℝ) + (good.card : ℝ) = (K : ℝ) * (M : ℝ) := by exact_mod_cast hpart
      linarith [show (1 - 1 / (n : ℝ)) * ((K : ℝ) * (M : ℝ)) =
        (K : ℝ) * (M : ℝ) - (K : ℝ) * (M : ℝ) / (n : ℝ) by ring]
    have hE_ind : (code.inducedWardenDist C).toMeasure.real E_test =
        (1 / ((K : ℝ) * (M : ℝ))) * ∑ p : Fin K × Fin M,
          (channelProdPMF C.wardenChannel (code.encoder p.1 p.2)).toMeasure.real E_test := by
      have h_prod : ∀ z : Fin n → Z,
          (∑ s : Fin K, ∑ w : Fin M,
            (channelProdPMF C.wardenChannel (code.encoder s w) z).toReal) =
          ∑ p : Fin K × Fin M,
            (channelProdPMF C.wardenChannel (code.encoder p.1 p.2) z).toReal :=
        fun z ↦ (Fintype.sum_prod_type
          (fun p : Fin K × Fin M ↦
            (channelProdPMF C.wardenChannel (code.encoder p.1 p.2) z).toReal)).symm
      rw [measureReal_pmf_eq_sum]
      simp_rw [CovertCode.toReal_inducedWardenDist_apply, h_prod]
      have hswap : ∀ z : Fin n → Z,
          (if z ∈ E_test then (1 / ((K : ℝ) * (M : ℝ))) *
            ∑ p : Fin K × Fin M,
              (channelProdPMF C.wardenChannel (code.encoder p.1 p.2) z).toReal else 0) =
          (1 / ((K : ℝ) * (M : ℝ))) * ∑ p : Fin K × Fin M,
            (if z ∈ E_test then
              (channelProdPMF C.wardenChannel (code.encoder p.1 p.2) z).toReal else 0) := by
        intro z; split_ifs <;> simp
      simp_rw [hswap, ← Finset.mul_sum]; rw [Finset.sum_comm]
      congr 1; exact Finset.sum_congr rfl fun p _ ↦ (measureReal_pmf_eq_sum _ _).symm
    have hbad_prob : ∀ p ∈ bad, (1 + δ) / 2 + (C₀ + 2) / √(n : ℝ) ≤
        (channelProdPMF C.wardenChannel (code.encoder p.1 p.2)).toMeasure.real E_test := by
      intro p hp
      have hle := hstep2 (code.encoder p.1 p.2) (Finset.mem_filter.mp hp).2
      have hcompl := measureReal_setOf_gt_eq_one_sub_le
        (channelProdPMF C.wardenChannel (code.encoder p.1 p.2)) S_stat τ
      change (channelProdPMF C.wardenChannel (code.encoder p.1 p.2)).toMeasure.real E_test =
        _ at hcompl
      linarith
    have hsum_ge : (bad.card : ℝ) * ((1 + δ) / 2 + (C₀ + 2) / √(n : ℝ)) ≤
        ∑ p : Fin K × Fin M,
          (channelProdPMF C.wardenChannel (code.encoder p.1 p.2)).toMeasure.real E_test := by
      have h1 : (bad.card : ℝ) * ((1 + δ) / 2 + (C₀ + 2) / √(n : ℝ)) =
          ∑ _p ∈ bad, ((1 + δ) / 2 + (C₀ + 2) / √(n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ p ∈ bad,
          (channelProdPMF C.wardenChannel (code.encoder p.1 p.2)).toMeasure.real E_test ≤
          ∑ p : Fin K × Fin M,
            (channelProdPMF C.wardenChannel (code.encoder p.1 p.2)).toMeasure.real E_test :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
          fun _ _ _ ↦ measureReal_nonneg
      exact h1.trans_le ((Finset.sum_le_sum hbad_prob).trans h2)
    have hKM_pos : (0 : ℝ) < (K : ℝ) * (M : ℝ) :=
      mul_pos (Nat.cast_pos.mpr code.K_pos) (Nat.cast_pos.mpr code.M_pos)
    have hE_ind_lb : (1 - 1 / (n : ℝ)) * ((1 + δ) / 2 + (C₀ + 2) / √(n : ℝ)) <
        (code.inducedWardenDist C).toMeasure.real E_test := by
      rw [hE_ind]
      have hmul : (1 - 1 / (n : ℝ)) * ((K : ℝ) * (M : ℝ)) *
          ((1 + δ) / 2 + (C₀ + 2) / √(n : ℝ)) <
          (bad.card : ℝ) * ((1 + δ) / 2 + (C₀ + 2) / √(n : ℝ)) := by
        nlinarith [show 0 < (1 + δ) / 2 + (C₀ + 2) / √(n : ℝ) by positivity]
      have hdiv := mul_lt_mul_of_pos_left (lt_of_lt_of_le hmul hsum_ge) (one_div_pos.mpr hKM_pos)
      have h_id : 1 / ((K : ℝ) * (M : ℝ)) * ((1 - 1 / (n : ℝ)) * ((K : ℝ) * (M : ℝ)) *
          ((1 + δ) / 2 + (C₀ + 2) / √(n : ℝ))) =
          (1 - 1 / (n : ℝ)) * ((1 + δ) / 2 + (C₀ + 2) / √(n : ℝ)) := by
        calc _ = ((K : ℝ) * (M : ℝ) * ((K : ℝ) * (M : ℝ))⁻¹) *
              ((1 - 1 / (n : ℝ)) * ((1 + δ) / 2 + (C₀ + 2) / √(n : ℝ))) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hKM_pos.ne', one_mul]
      linarith only [hdiv, h_id]
    have htv_sub := tvPMF_ge_measureReal_sub (code.inducedWardenDist C) (constProdPMF C.Q₀ n) E_test
    have hprod_le : 1 / (n : ℝ) * ((1 + δ) / 2 + (C₀ + 2) / √(n : ℝ)) ≤ 2 / √(n : ℝ) := by
      calc 1 / (n : ℝ) * ((1 + δ) / 2 + (C₀ + 2) / √(n : ℝ))
          ≤ 1 / (n : ℝ) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 1 / √(n : ℝ) * 2 :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_sqrt hn_lt) (by norm_num)
        _ = 2 / √(n : ℝ) := by ring
    have h_expand : (1 - 1 / (n : ℝ)) * ((1 + δ) / 2 + (C₀ + 2) / √(n : ℝ)) =
        ((1 + δ) / 2 + (C₀ + 2) / √(n : ℝ)) -
        1 / (n : ℝ) * ((1 + δ) / 2 + (C₀ + 2) / √(n : ℝ)) := by ring
    have h_split : (C₀ + 2) / √(n : ℝ) = C₀ / √(n : ℝ) + 2 / √(n : ℝ) := by ring
    linarith only [htv, htv_sub, hstep1, hE_ind_lb, hprod_le, h_expand, h_split]
  have hslice : ∃ s₀ : Fin K,
      (M : ℝ) / (n : ℝ) ≤ ((good.filter fun p ↦ p.1 = s₀).card : ℝ) := by
    have _ : Nonempty (Fin K) := ⟨⟨0, code.K_pos⟩⟩
    by_contra hno; push Not at hno
    have hsum_card : good.card = ∑ s : Fin K, (good.filter fun p ↦ p.1 = s).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hlt_sum : (good.card : ℝ) < ∑ _s : Fin K, (M : ℝ) / (n : ℝ) := by
      rw [hsum_card]; push_cast
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ hno s
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_div_assoc] at hlt_sum; linarith
  obtain ⟨s₀, hs₀⟩ := hslice
  let S₀ : Finset (Fin M) := (good.filter fun p ↦ p.1 = s₀).image Prod.snd
  have hS₀_card : S₀.card = (good.filter fun p ↦ p.1 = s₀).card :=
    Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦
      Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
  refine ⟨s₀, S₀, by rwa [hS₀_card], fun w hw ↦ ?_⟩
  rcases Finset.mem_image.mp hw with ⟨⟨s', w'⟩, hmem, rfl⟩
  have hgood_mem := (Finset.mem_filter.mp hmem).1
  have hs_eq : s' = s₀ := (Finset.mem_filter.mp hmem).2
  subst hs_eq
  exact lt_of_not_ge (Finset.mem_filter.mp hgood_mem).2

end WardenWeightSplit

/-! ### 4. Neyman–Pearson reliability bound and second-order converse -/

section SecondOrderConverse

private noncomputable def mainScore {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (y : Y) : ℝ :=
  Real.log ((C.P₁ y).toReal / (C.P₀ y).toReal)

private noncomputable def mainLLR {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {n : ℕ} (x : Fin n → Bool) (y : Fin n → Y) : ℝ :=
  ∑ i : Fin n, if x i = true then mainScore C (y i) else 0

private lemma mainLLR_mean_eq {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {n : ℕ} (x : Fin n → Bool) :
    ∑ i : Fin n, ∑ y₀ : Y, (C.mainChannel (x i) y₀).toReal *
        (if x i = true then mainScore C y₀ else 0) = (hammingWeight x : ℝ) * C.D_P := by
  have hmean_i : ∀ i : Fin n, ∑ y₀ : Y, (C.mainChannel (x i) y₀).toReal *
      (if x i = true then mainScore C y₀ else 0) = if x i = true then C.D_P else 0 := fun i ↦ by
    cases hx : x i
    · simp
    · simp only [↓reduceIte, BinaryCovertDMC.D_P_def, klPMF_def, mainScore]; rfl
  simp_rw [hmean_i]; exact sum_ite_true_const x C.D_P

private lemma mainLLR_var_eq {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {n : ℕ} (x : Fin n → Bool) :
    ∑ i : Fin n, ∑ y₀ : Y, (C.mainChannel (x i) y₀).toReal *
        ((if x i = true then mainScore C y₀ else 0) -
          ∑ b : Y, (C.mainChannel (x i) b).toReal *
            (if x i = true then mainScore C b else 0)) ^ 2 = (hammingWeight x : ℝ) * C.V_P := by
  have hmean_i : ∀ i : Fin n, ∑ b : Y, (C.mainChannel (x i) b).toReal *
      (if x i = true then mainScore C b else 0) = if x i = true then C.D_P else 0 := fun i ↦ by
    cases hx : x i
    · simp
    · simp only [↓reduceIte, BinaryCovertDMC.D_P_def, klPMF_def, mainScore]; rfl
  have hvar_i : ∀ i : Fin n, ∑ y₀ : Y, (C.mainChannel (x i) y₀).toReal *
      ((if x i = true then mainScore C y₀ else 0) -
        ∑ b : Y, (C.mainChannel (x i) b).toReal *
          (if x i = true then mainScore C b else 0)) ^ 2 =
      if x i = true then C.V_P else 0 := fun i ↦ by
    rw [hmean_i i]
    cases hx : x i
    · simp
    · simp only [↓reduceIte, BinaryCovertDMC.V_P_def, mainScore]; rfl
  simp_rw [hvar_i]; exact sum_ite_true_const x C.V_P

private lemma neyman_pearson_channelProdPMF {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (C : BinaryCovertDMC Y Z) {n : ℕ} (x : Fin n → Bool) (D : Set (Fin n → Y)) (γ : ℝ) :
    (channelProdPMF C.mainChannel x).toMeasure.real D ≤
      Real.exp γ * (constProdPMF C.P₀ n).toMeasure.real D +
        (channelProdPMF C.mainChannel x).toMeasure.real {y | γ < mainLLR C x y} := by
  classical
  rw [measureReal_pmf_eq_sum, measureReal_pmf_eq_sum, measureReal_pmf_eq_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hyD : y ∈ D
  · simp only [hyD, ↓reduceIte, Set.mem_ofPred_eq]
    by_cases hγ : γ < mainLLR C x y
    · simp only [hγ, ↓reduceIte]
      exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos γ).le ENNReal.toReal_nonneg)
    · have hle : mainLLR C x y ≤ γ := not_lt.mp hγ
      simp only [hγ, ↓reduceIte, add_zero]
      by_cases hP0 : (channelProdPMF C.mainChannel x y).toReal = 0
      · rw [hP0]; exact mul_nonneg (Real.exp_pos γ).le ENNReal.toReal_nonneg
      · have hP_pos : 0 < (channelProdPMF C.mainChannel x y).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hP0)
        rw [toReal_channelProdPMF_apply] at hP_pos
        have hi_pos : ∀ i : Fin n, 0 < (C.mainChannel (x i) (y i)).toReal := by
          by_contra hno; push Not at hno; obtain ⟨i₀, hi₀⟩ := hno
          have hi₀_eq : (C.mainChannel (x i₀) (y i₀)).toReal = 0 :=
            le_antisymm hi₀ ENNReal.toReal_nonneg
          have hprod0 : (∏ i : Fin n, (C.mainChannel (x i) (y i)).toReal) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀_eq
          linarith
        have hP₀_pos : ∀ i : Fin n, 0 < (C.P₀ (y i)).toReal := fun i ↦ by
          have hi := hi_pos i
          cases hx : x i
          · simpa [hx, BinaryCovertDMC.P₀_def] using hi
          · rw [hx] at hi
            change 0 < (C.P₁ (y i)).toReal at hi
            have hP₁_ne : C.P₁ (y i) ≠ 0 := fun h0 ↦ by rw [h0, ENNReal.toReal_zero] at hi; linarith
            exact ENNReal.toReal_pos (fun h0 ↦ hP₁_ne (C.main_ac (y i) h0)) (C.P₀.apply_ne_top _)
        have hexp_eq : Real.exp (mainLLR C x y) * (constProdPMF C.P₀ n y).toReal =
            (channelProdPMF C.mainChannel x y).toReal := by
          rw [mainLLR, Real.exp_sum, constProdPMF_def, toReal_prodPMF_apply,
            toReal_channelProdPMF_apply, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          cases hx : x i
          · simp [BinaryCovertDMC.P₀_def]
          · simp only [↓reduceIte, mainScore]
            have hP₁_pos : 0 < (C.P₁ (y i)).toReal := by
              simpa [hx, BinaryCovertDMC.P₁_def] using hi_pos i
            have hP₀i_pos := hP₀_pos i
            rw [Real.exp_log (div_pos hP₁_pos hP₀i_pos), div_mul_cancel₀ _ hP₀i_pos.ne']; rfl
        rw [← hexp_eq]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) ENNReal.toReal_nonneg
  · simp only [hyD, ↓reduceIte, mul_zero, zero_add]
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

private lemma mainLLR_tail_chebyshev {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (C : BinaryCovertDMC Y Z) {n : ℕ} (x : Fin n → Bool) {t : ℝ} (ht : 0 < t) :
    (channelProdPMF C.mainChannel x).toMeasure.real
        {y : Fin n → Y | (hammingWeight x : ℝ) * C.D_P + t < mainLLR C x y} ≤
      ((hammingWeight x : ℝ) * C.V_P) / t ^ 2 := by
  let px : Fin n → PMF Y := fun i ↦ C.mainChannel (x i)
  let gx : Fin n → Y → ℝ := fun i y₀ ↦ if x i = true then mainScore C y₀ else 0
  have hcheb := prodPMF_sum_chebyshev px gx ht
  rw [mainLLR_mean_eq C x, mainLLR_var_eq C x] at hcheb
  have hsub : {y : Fin n → Y | (hammingWeight x : ℝ) * C.D_P + t < mainLLR C x y} ⊆
      {y : Fin n → Y | t ≤ |∑ i : Fin n, gx i (y i) - (hammingWeight x : ℝ) * C.D_P|} := by
    intro y hy; simp only [Set.mem_ofPred_eq] at hy ⊢
    change t ≤ |mainLLR C x y - (hammingWeight x : ℝ) * C.D_P|
    exact le_trans (by linarith) (le_abs_self _)
  rw [channelProdPMF_def]; exact (measureReal_mono hsub).trans hcheb

private lemma mainLLR_tail_berryEsseen {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (C : BinaryCovertDMC Y Z) {n : ℕ} (x : Fin n → Bool) (hx_pos : 0 < hammingWeight x)
    (u : ℝ) :
    |(channelProdPMF C.mainChannel x).toMeasure.real
        {y : Fin n → Y | mainLLR C x y ≤
          (hammingWeight x : ℝ) * C.D_P - √((hammingWeight x : ℝ) * C.V_P) * u} -
        gaussianQ u| ≤
      (27 * (∑ y₀ : Y, (C.P₁ y₀).toReal * |mainScore C y₀ - C.D_P| ^ 3) / (√C.V_P) ^ 3) /
        √(hammingWeight x : ℝ) := by
  let w : ℕ := hammingWeight x
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hx_pos
  have hV_pos : 0 < C.V_P := C.V_P_pos
  let px : Fin n → PMF Y := fun i ↦ C.mainChannel (x i)
  let gx : Fin n → Y → ℝ := fun i y₀ ↦ if x i = true then mainScore C y₀ else 0
  let ρ_P : ℝ := ∑ y₀ : Y, (C.P₁ y₀).toReal * |mainScore C y₀ - C.D_P| ^ 3
  have hmean_sum := mainLLR_mean_eq C x
  have hvar_sum := mainLLR_var_eq C x
  have hB_pos : 0 < ∑ i : Fin n, ∑ y₀ : Y, (px i y₀).toReal *
      (gx i y₀ - ∑ b : Y, (px i b).toReal * gx i b) ^ 2 := by
    rw [hvar_sum]; exact mul_pos hw_pos hV_pos
  have hcube_i : ∀ i : Fin n, ∑ y₀ : Y, (px i y₀).toReal *
      |gx i y₀ - ∑ b : Y, (px i b).toReal * gx i b| ^ 3 =
      if x i = true then ρ_P else 0 := fun i ↦ by
    cases hx : x i
    · simp [gx, hx]
    · simp only [px, gx, hx, ↓reduceIte, ρ_P]
      refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
      change (C.P₁ y₀).toReal * |mainScore C y₀ - ∑ b : Y, (C.P₁ b).toReal * mainScore C b| ^ 3 = _
      have hD : ∑ b : Y, (C.P₁ b).toReal * mainScore C b = C.D_P := rfl
      rw [hD]
  have hcube_sum : ∑ i : Fin n, ∑ y₀ : Y, (px i y₀).toReal *
      |gx i y₀ - ∑ b : Y, (px i b).toReal * gx i b| ^ 3 = (w : ℝ) * ρ_P := by
    simp_rw [hcube_i]; exact sum_ite_true_const x ρ_P
  have hbe := prodPMF_sum_berryEsseen px gx hB_pos (-u)
  rw [hvar_sum, hmean_sum, hcube_sum] at hbe
  have hset_eq : {y : Fin n → Y |
      (√((w : ℝ) * C.V_P))⁻¹ * (∑ i : Fin n, gx i (y i) - (w : ℝ) * C.D_P) ≤ -u} =
      {y : Fin n → Y | mainLLR C x y ≤ (w : ℝ) * C.D_P - √((w : ℝ) * C.V_P) * u} := by
    ext y; simp only [Set.mem_ofPred_eq]
    have hLLR : ∑ i : Fin n, gx i (y i) = mainLLR C x y := rfl
    rw [hLLR, inv_mul_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hw_pos hV_pos))]
    constructor <;> intro h <;> linarith
  change |(channelProdPMF C.mainChannel x).toMeasure.real
      {y | (√((w : ℝ) * C.V_P))⁻¹ * (∑ i : Fin n, gx i (y i) - (w : ℝ) * C.D_P) ≤ -u} -
      cdf (gaussianReal 0 1) (-u)| ≤ _ at hbe
  rw [hset_eq, ← gaussianQ_eq_cdf_neg, berryEsseen_coeff_rescale hw_pos hV_pos] at hbe
  exact hbe

private lemma converse_exponent_mono_le {D_P V_P q_ε w w_max : ℝ}
    (hD : 0 < D_P) (hw0 : 0 ≤ w) (hww : w ≤ w_max) (hdom : √V_P * |q_ε| ≤ √w_max * D_P) :
    w * D_P - √(w * V_P) * q_ε ≤ w_max * D_P - √(w_max * V_P) * q_ε := by
  have hw_max_nn : 0 ≤ w_max := hw0.trans hww
  have hsq_diff : w_max - w = (√w_max - √w) * (√w_max + √w) := by
    linear_combination Real.sq_sqrt hw0 - Real.sq_sqrt hw_max_nn
  have hdiff_nn : 0 ≤ √w_max - √w := sub_nonneg.mpr (Real.sqrt_le_sqrt hww)
  have hlin1 : √V_P * |q_ε| ≤ (√w_max + √w) * D_P :=
    hdom.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg w)) hD.le)
  have hlin2 : (√w_max - √w) * (√V_P * q_ε) ≤ (√w_max - √w) * ((√w_max + √w) * D_P) :=
    mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (le_abs_self q_ε) (Real.sqrt_nonneg V_P)).trans hlin1) hdiff_nn
  rw [Real.sqrt_mul hw0, Real.sqrt_mul hw_max_nn]
  have hLHS : (w_max * D_P - √w_max * √V_P * q_ε) - (w * D_P - √w * √V_P * q_ε) =
      (√w_max - √w) * ((√w_max + √w) * D_P) - (√w_max - √w) * (√V_P * q_ε) := by
    linear_combination hsq_diff * D_P
  linarith

private lemma converse_edge_shift {D_P V_P q_ε ell₀ C₁_pos : ℝ}
    (hell1 : 1 ≤ ell₀) (hC₁ : 0 ≤ C₁_pos) :
    (ell₀ + C₁_pos) * D_P - √((ell₀ + C₁_pos) * V_P) * q_ε ≤
      ell₀ * D_P - √(ell₀ * V_P) * q_ε + C₁_pos * (D_P + √V_P * |q_ε|) := by
  have hell_pos : 0 < ell₀ := by linarith
  have hwmax_nn : 0 ≤ ell₀ + C₁_pos := by linarith
  have hsqV_nn : 0 ≤ √V_P := Real.sqrt_nonneg V_P
  have hdiff_nn : 0 ≤ √(ell₀ + C₁_pos) - √ell₀ :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_right hC₁))
  have hdiff_sqrt : √(ell₀ + C₁_pos) - √ell₀ ≤ C₁_pos := by
    have h1 := sqrt_le_sqrt_add_div hwmax_nn hell_pos hC₁ (by ring_nf; exact le_rfl)
    have h2 : C₁_pos / √ell₀ ≤ C₁_pos :=
      div_le_self hC₁ (Real.le_sqrt_of_sq_le (by simpa using hell1))
    linarith
  rw [Real.sqrt_mul hwmax_nn, Real.sqrt_mul hell_pos.le]
  have hq_err : (√ell₀ * √V_P - √(ell₀ + C₁_pos) * √V_P) * q_ε ≤ C₁_pos * √V_P * |q_ε| := by
    have h1 : (√ell₀ * √V_P - √(ell₀ + C₁_pos) * √V_P) * q_ε ≤
        |(√ell₀ - √(ell₀ + C₁_pos)) * √V_P * q_ε| := by
      rw [show (√ell₀ * √V_P - √(ell₀ + C₁_pos) * √V_P) * q_ε =
        (√ell₀ - √(ell₀ + C₁_pos)) * √V_P * q_ε by ring]; exact le_abs_self _
    rw [abs_mul, abs_mul, abs_of_nonneg hsqV_nn, abs_sub_comm, abs_of_nonneg hdiff_nn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdiff_sqrt hsqV_nn) (abs_nonneg _))
  linarith

/-- **Second-order converse for variational distance covertness (`maxMsgSizeV`)**:
for any binary covert DMC `C`, reliability level `0 < ε < 1`, and covertness level `0 < δ < 1`,
there exist constants `C_conv` and `n₀ ≥ 1` depending only on `C`, `ε`, and `δ` such that for all
`n ≥ n₀`,
`Real.log (maxMsgSizeV C n ε δ : ℝ) ≤
  (2 * gaussianQInv ((1 - δ) / 2) * C.D_P / √C.chiSqWarden) * √n -
  √(2 * gaussianQInv ((1 - δ) / 2) * C.V_P / √C.chiSqWarden) * gaussianQInv ε * n ^ (1 / 4 : ℝ) +
  C_conv * Real.log n`. -/
theorem maxMsgSizeV_upper_bound {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C_conv : ℝ) (n₀ : ℕ), 0 < n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        Real.log (maxMsgSizeV C n ε δ : ℝ) ≤
          (2 * gaussianQInv ((1 - δ) / 2) * C.D_P / √C.chiSqWarden) * √(n : ℝ) -
            √(2 * gaussianQInv ((1 - δ) / 2) * C.V_P / √C.chiSqWarden) *
              gaussianQInv ε * (n : ℝ) ^ (1 / 4 : ℝ) +
            C_conv * Real.log (n : ℝ) := by
  classical
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  obtain ⟨C₁, n₀_w, hn₀_w_pos, hsplit⟩ := exists_key_subcode_bounded_weight C hδ0 hδ1
  let Γ : ℝ := gaussianQInv ((1 - δ) / 2)
  have hΓ_pos : 0 < Γ := gaussianQInv_pos_half_one_sub hδ0 hδ1
  have hχ_pos : 0 < C.chiSqWarden := C.chiSqWarden_pos
  have hD_pos : 0 < C.D_P := C.D_P_pos
  have hV_pos : 0 < C.V_P := C.V_P_pos
  have hsqV_pos : 0 < √C.V_P := Real.sqrt_pos.mpr hV_pos
  let ρ_P : ℝ := ∑ y₀ : Y, (C.P₁ y₀).toReal * |mainScore C y₀ - C.D_P| ^ 3
  have hρ_P_nn : 0 ≤ ρ_P :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (abs_nonneg _) 3)
  let C_BE_P : ℝ := 27 * ρ_P / (√C.V_P) ^ 3
  have hC_BE_P_nn : 0 ≤ C_BE_P := by positivity
  obtain ⟨L_lip, hL_pos, hLip⟩ := gaussianQInv_lipschitz_on_Icc hε0
    (by linarith : (1 + ε) / 2 < 1) (by linarith : ε ≤ (1 + ε) / 2)
  let q_ε : ℝ := gaussianQInv ε
  let α_coeff : ℝ := 2 * Γ / √C.chiSqWarden
  have hα_pos : 0 < α_coeff := by positivity
  let C₁_pos : ℝ := max C₁ 0
  have hC₁_nn : 0 ≤ C₁_pos := le_max_right _ _
  let k_min : ℕ := Nat.ceil ((4 * C_BE_P / (1 - ε)) ^ 2) + 1
  let K_small : ℝ := (k_min : ℝ) * C.D_P + √((k_min : ℝ) * C.V_P / ((1 - ε) / 2)) + 1
  let K_lip : ℝ := √C.V_P * L_lip * (C_BE_P + 1)
  let K_edge : ℝ := C₁_pos * (C.D_P + √C.V_P * |q_ε|)
  let C_const : ℝ := max K_small (K_lip + K_edge)
  have hC_const_nn : 0 ≤ C_const := le_trans (by positivity) (le_max_left _ _)
  let C_conv : ℝ := C_const + 2
  let R_sqrt : ℝ := max (max 1 (4 / (1 - ε)))
    (max (1 / α_coeff) ((√C.V_P * |q_ε| / C.D_P) ^ 2 / α_coeff))
  let n₀ : ℕ := max (max n₀_w 3) (Nat.ceil (R_sqrt ^ 2) + 1)
  have hn₀_pos : 0 < n₀ :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨C_conv, n₀, hn₀_pos, fun n hn ↦ ?_⟩
  have hn_w : n₀_w ≤ n := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hn
  have hn_ge_3 : 3 ≤ n := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hn
  have hn_ge_1_nat : 1 ≤ n := le_trans (by norm_num) hn_ge_3
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hn₀_pos hn)
  have hlog_n_ge_1 : 1 ≤ Real.log (n : ℝ) := by
    have hexp_le : Real.exp 1 ≤ (n : ℝ) :=
      Real.exp_one_lt_three.le.trans (by exact_mod_cast hn_ge_3)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
  have hsqrt_n_ge : R_sqrt ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le
    ((Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn)))
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hinv_sqrt_n_le : 1 / √(n : ℝ) ≤ (1 - ε) / 4 := by
    have h1 : 4 ≤ √(n : ℝ) * (1 - ε) := (div_le_iff₀ (sub_pos.mpr hε1)).mp
      ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hsqrt_n_ge)
    rw [div_le_div_iff₀ hsqrt_n_pos (by norm_num)]; linarith
  have h_ell0_ge_1 : 1 ≤ α_coeff * √(n : ℝ) :=
    (div_le_iff₀' hα_pos).mp ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hsqrt_n_ge)
  have h_dom : √C.V_P * |q_ε| ≤ √(α_coeff * √(n : ℝ) + C₁_pos) * C.D_P := by
    have h4 : √C.V_P * |q_ε| ≤ √(α_coeff * √(n : ℝ)) * C.D_P := (div_le_iff₀ hD_pos).mp
      (Real.le_sqrt_of_sq_le ((div_le_iff₀' hα_pos).mp
        ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hsqrt_n_ge)))
    exact h4.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right hC₁_nn)) hD_pos.le)
  have h_lt_n : 0 < n := lt_of_lt_of_le hn₀_pos hn
  obtain ⟨K, code, hrel, htv⟩ := exists_covertCodeV_maxMsgSizeV C h_lt_n hε0.le hε1 hδ0.le
  let M : ℕ := maxMsgSizeV C n ε δ
  have hM_pos : 0 < M := code.M_pos
  obtain ⟨s₀, S₀, hS₀_card, hS₀_wt⟩ := hsplit hn_w code htv
  have hS₀_pos : 0 < S₀.card :=
    Nat.cast_pos.mp (lt_of_lt_of_le (div_pos (by positivity) hn_pos) hS₀_card)
  obtain ⟨wstar, hwstar, hQ_avg⟩ :=
    exists_mem_finset_measureReal_le_inv_card (constProdPMF C.P₀ n) (fun y ↦ code.decoder y s₀)
      (Finset.card_pos.mp hS₀_pos)
  have hQ_le : (constProdPMF C.P₀ n).toMeasure.real {y : Fin n → Y | code.decoder y s₀ = wstar} ≤
      (n : ℝ) / (M : ℝ) :=
    hQ_avg.trans (by
      rw [one_div_le (Nat.cast_pos.mpr hS₀_pos) (div_pos hn_pos (Nat.cast_pos.mpr hM_pos)),
        one_div_div]; exact hS₀_card)
  let x : Fin n → Bool := code.encoder s₀ wstar
  let D : Set (Fin n → Y) := {y | code.decoder y s₀ = wstar}
  have hrel_D : 1 - ε ≤ (channelProdPMF C.mainChannel x).toMeasure.real D := by
    have herr : code.errProb C s₀ wstar ≤ ε := (code.errProb_le_maxErrProb C s₀ wstar).trans hrel
    rw [code.errProb_eq_one_sub C s₀ wstar] at herr
    have hmeas_D : (channelProdPMF C.mainChannel x).toMeasure.real D =
        ∑ y : Fin n → Y, if code.decoder y s₀ = wstar then
          (channelProdPMF C.mainChannel x y).toReal else 0 := by rw [measureReal_pmf_eq_sum]; rfl
    rw [hmeas_D]; linarith
  let wt : ℕ := hammingWeight x
  have hwt_le_wmax : (wt : ℝ) ≤ α_coeff * √(n : ℝ) + C₁_pos :=
    (hS₀_wt wstar hwstar).le.trans (add_le_add_right (le_max_left C₁ 0) _)
  have hlogM_le : ∃ γ : ℝ, Real.log (M : ℝ) ≤ γ + 2 * Real.log (n : ℝ) ∧
      γ ≤ α_coeff * √(n : ℝ) * C.D_P -
        √(α_coeff * √(n : ℝ) * C.V_P) * q_ε + C_const := by
    by_cases hwt_small : wt < k_min
    · let t_cheb : ℝ := √((k_min : ℝ) * C.V_P / ((1 - ε) / 2)) + 1
      let γ : ℝ := (wt : ℝ) * C.D_P + t_cheb
      refine ⟨γ, ?_, ?_⟩
      · have hnp := neyman_pearson_channelProdPMF C x D γ
        have htail := mainLLR_tail_chebyshev C x (by positivity : 0 < t_cheb)
        have htail_le : ((wt : ℝ) * C.V_P) / t_cheb ^ 2 ≤ (1 - ε) / 2 := by
          have hnum : (wt : ℝ) * C.V_P ≤ (k_min : ℝ) * C.V_P :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hwt_small.le) hV_pos.le
          have hden : (k_min : ℝ) * C.V_P / ((1 - ε) / 2) ≤ t_cheb ^ 2 := by
            have h1 : √((k_min : ℝ) * C.V_P / ((1 - ε) / 2)) ≤ t_cheb := by
              dsimp only [t_cheb]; linarith
            simpa [Real.sq_sqrt (by positivity : 0 ≤ (k_min : ℝ) * C.V_P / ((1 - ε) / 2))] using
              pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
          have hk_ne : (k_min : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          field_simp [hk_ne, hV_pos.ne', (sub_pos.mpr hε1).ne']
        have hinv_n_le : 1 / (n : ℝ) ≤ (1 - ε) / 2 :=
          (one_div_le_one_div_sqrt hn_ge_1_nat).trans (by linarith only [hinv_sqrt_n_le, hε1])
        have hmul_Q := mul_le_mul_of_nonneg_left hQ_le (Real.exp_pos γ).le
        dsimp only [γ] at hnp
        exact log_le_add_two_log_of_exp_bound hM_pos h_lt_n
          (by linarith only [hrel_D, hnp, htail, htail_le, hinv_n_le, hmul_Q])
      · have hγ_le_K : γ ≤ K_small := by
          dsimp only [γ, t_cheb, K_small]
          linarith only [mul_le_mul_of_nonneg_right
            (by exact_mod_cast hwt_small.le : (wt : ℝ) ≤ k_min) hD_pos.le]
        have h0_le_exp : 0 ≤ α_coeff * √(n : ℝ) * C.D_P -
            √(α_coeff * √(n : ℝ) * C.V_P) * q_ε := by
          have hdom0 : √C.V_P * |q_ε| ≤ √(α_coeff * √(n : ℝ)) * C.D_P :=
            (div_le_iff₀ hD_pos).mp (Real.le_sqrt_of_sq_le ((div_le_iff₀' hα_pos).mp
              ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hsqrt_n_ge)))
          have hsq : α_coeff * √(n : ℝ) * C.D_P =
              √(α_coeff * √(n : ℝ)) * (√(α_coeff * √(n : ℝ)) * C.D_P) := by
            rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
          rw [Real.sqrt_mul (by positivity), hsq]
          have hq1 : √(α_coeff * √(n : ℝ)) * √C.V_P * q_ε ≤
              √(α_coeff * √(n : ℝ)) * (√C.V_P * |q_ε|) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_abs_self q_ε) hsqV_pos.le) (Real.sqrt_nonneg _)
          linarith only [hq1,
            mul_le_mul_of_nonneg_left hdom0 (Real.sqrt_nonneg (α_coeff * √(n : ℝ)))]
        linarith only [hγ_le_K, h0_le_exp, le_max_left K_small (K_lip + K_edge)]
    · have hwt_ge : k_min ≤ wt := not_lt.mp hwt_small
      have hwt_pos_nat : 0 < wt := lt_of_lt_of_le (Nat.succ_pos _) hwt_ge
      have hwt_pos : (0 : ℝ) < (wt : ℝ) := Nat.cast_pos.mpr hwt_pos_nat
      have hsqrt_wt_pos : 0 < √(wt : ℝ) := Real.sqrt_pos.mpr hwt_pos
      have hk_ge_bound : 4 * C_BE_P / (1 - ε) ≤ √(wt : ℝ) := Real.le_sqrt_of_sq_le
        ((Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hwt_ge))
      have hBE_quarter : C_BE_P / √(wt : ℝ) ≤ (1 - ε) / 4 := by
        have h1 : 4 * C_BE_P ≤ √(wt : ℝ) * (1 - ε) := (div_le_iff₀ (sub_pos.mpr hε1)).mp hk_ge_bound
        rw [div_le_div_iff₀ hsqrt_wt_pos (by norm_num)]; linarith
      have hsqrt_wt_le_n : √(wt : ℝ) ≤ √(n : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hammingWeight_le x)
      let η : ℝ := C_BE_P / √(wt : ℝ) + 1 / √(n : ℝ)
      let ε_n : ℝ := ε + η
      have hη_nn : 0 ≤ η := by positivity
      have hη_le : η ≤ (1 - ε) / 2 := by linarith only [hBE_quarter, hinv_sqrt_n_le]
      have hε_mem : ε ∈ Set.Icc ε ((1 + ε) / 2) := ⟨le_rfl, by linarith⟩
      have hεn_mem : ε_n ∈ Set.Icc ε ((1 + ε) / 2) :=
        ⟨by dsimp only [ε_n]; linarith, by dsimp only [ε_n]; linarith⟩
      have hεn_oo : ε_n ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨hε0.trans_le hεn_mem.1, hεn_mem.2.trans_lt (by linarith)⟩
      let γ : ℝ := (wt : ℝ) * C.D_P - √((wt : ℝ) * C.V_P) * gaussianQInv ε_n
      refine ⟨γ, ?_, ?_⟩
      · have hnp := neyman_pearson_channelProdPMF C x D γ
        have hbe := mainLLR_tail_berryEsseen C x hwt_pos_nat (gaussianQInv ε_n)
        change |(channelProdPMF C.mainChannel x).toMeasure.real
            {y | mainLLR C x y ≤ γ} - gaussianQ (gaussianQInv ε_n)| ≤ C_BE_P / √(wt : ℝ) at hbe
        rw [gaussianQ_gaussianQInv hεn_oo] at hbe
        have hle_γ : ε + 1 / √(n : ℝ) ≤
            (channelProdPMF C.mainChannel x).toMeasure.real {y | mainLLR C x y ≤ γ} := by
          linarith only [(abs_le.mp hbe).1]
        have hcompl := measureReal_setOf_gt_eq_one_sub_le
          (channelProdPMF C.mainChannel x) (mainLLR C x) γ
        have hmul_Q := mul_le_mul_of_nonneg_left hQ_le (Real.exp_pos γ).le
        exact log_le_add_two_log_of_exp_bound hM_pos h_lt_n
          ((one_div_le_one_div_sqrt hn_ge_1_nat).trans
            (by linarith only [hrel_D, hnp, hcompl, hle_γ, hmul_Q]))
      · have hlip := hLip ε hε_mem η hεn_mem
        rw [abs_of_nonneg hη_nn] at hlip
        have h_lip_term : √((wt : ℝ) * C.V_P) * |gaussianQInv ε_n - q_ε| ≤ K_lip := by
          have h1 : √((wt : ℝ) * C.V_P) * |gaussianQInv ε_n - q_ε| ≤
              √C.V_P * L_lip * (√(wt : ℝ) * η) := by
            rw [Real.sqrt_mul hwt_pos.le]
            calc √(wt : ℝ) * √C.V_P * |gaussianQInv ε_n - q_ε|
                ≤ √(wt : ℝ) * √C.V_P * (L_lip * η) := mul_le_mul_of_nonneg_left hlip (by positivity)
              _ = √C.V_P * L_lip * (√(wt : ℝ) * η) := by ring
          have h2 : √(wt : ℝ) * η ≤ C_BE_P + 1 := by
            dsimp only [η]; rw [mul_add, mul_div_cancel₀ _ hsqrt_wt_pos.ne']
            linarith only [show √(wt : ℝ) * (1 / √(n : ℝ)) ≤ 1 by
              rw [mul_one_div]; exact (div_le_one hsqrt_n_pos).mpr hsqrt_wt_le_n]
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        have h_lip_bound : γ ≤ (wt : ℝ) * C.D_P - √((wt : ℝ) * C.V_P) * q_ε + K_lip := by
          have h1 : √((wt : ℝ) * C.V_P) * (q_ε - gaussianQInv ε_n) ≤
              √((wt : ℝ) * C.V_P) * |gaussianQInv ε_n - q_ε| :=
            mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _)
              (Real.sqrt_nonneg _)
          dsimp only [γ]; linarith only [h1, h_lip_term]
        have hmono := converse_exponent_mono_le hD_pos hwt_pos.le hwt_le_wmax h_dom
        have h_edge := converse_edge_shift (D_P := C.D_P) (V_P := C.V_P) (q_ε := q_ε)
          h_ell0_ge_1 hC₁_nn
        linarith only [h_lip_bound, hmono, h_edge, le_max_right K_small (K_lip + K_edge)]
  obtain ⟨γ, hlog_γ, hγ_ub⟩ := hlogM_le
  have hquarter : √(α_coeff * √(n : ℝ) * C.V_P) =
      √(2 * Γ * C.V_P / √C.chiSqWarden) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show α_coeff * √(n : ℝ) * C.V_P = (2 * Γ * C.V_P / √C.chiSqWarden) * √(n : ℝ) by
        dsimp only [α_coeff]; ring, Real.sqrt_mul (by positivity)]
    congr 1; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
  have hlin : α_coeff * √(n : ℝ) * C.D_P = (2 * Γ * C.D_P / √C.chiSqWarden) * √(n : ℝ) := by
    dsimp only [α_coeff]; ring
  rw [hquarter, hlin] at hγ_ub
  have hconst_log : C_const + 2 * Real.log (n : ℝ) ≤ C_conv * Real.log (n : ℝ) := by
    dsimp only [C_conv]; nlinarith only [hC_const_nn, hlog_n_ge_1]
  linarith only [hlog_γ, hγ_ub, hconst_log]

end SecondOrderConverse

end Papers.arxiv_2609_24675

end
