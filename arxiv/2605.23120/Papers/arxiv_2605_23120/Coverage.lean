module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "The Closure of LCD-to-GI
   Reductions via Generalized Inner Products", arXiv:2605.23120 (v2),
   https://arxiv.org/abs/2605.23120v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2605_23120.Enumeration

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Coverage Fractions and Asymptotic Limits of the Orthogonal Projector Method

Formalizes Section 7, Table 1,
Proposition `\label{prop:coverage}`, and Proposition `\label{prop:fixedk}` of
`arXiv:2605.23120v2` under standard Lean axioms.

## Formalization notes

None in the results formalized in this module.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_23120

open Filter Finset TauCeti
open scoped Topology

section Definitions

/-- Number `𝒢(n, k, q)` of `k`-dimensional linear codes of length `n` over `𝔽_q`. -/
def numCodes (q n k : ℕ) : ℕ := qBinom q n k

/-- Definitional unfolding of `numCodes`. -/
theorem numCodes_def (q n k : ℕ) : numCodes q n k = qBinom q n k := by rfl

/-- `numCodes (Fintype.card F) n k` counts `k`-dimensional linear codes in `Fin n → F`. -/
theorem numCodes_eq_natCard (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    numCodes (Fintype.card F) n k =
      Nat.card {C : LinearCode F (Fin n) // Module.finrank F C = k} := by
  rw [numCodes_def, Submodule.natCard_finrank_eq (F := F) (V := Fin n → F) k,
    Nat.card_eq_fintype_card, Module.finrank_fin_fun]

/-- Fraction `p_LCD(n, k, q)` of `[n, k]_q` codes that are Euclidean LCD. -/
def pLCD (F : Type*) [Field F] [Fintype F] (n k : ℕ) : ℝ :=
  (lcdCount F n k : ℝ) / (numCodes (Fintype.card F) n k : ℝ)

/-- Definitional unfolding of `pLCD`. -/
theorem pLCD_def (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    pLCD F n k = (lcdCount F n k : ℝ) / (numCodes (Fintype.card F) n k : ℝ) := by rfl

/-- Fraction `p_GI(n, k, q)` of `[n, k]_q` codes that are GI-reducible. -/
def pGI (F : Type*) [Field F] [Fintype F] (n k : ℕ) : ℝ :=
  (giReducibleCount F n k : ℝ) / (numCodes (Fintype.card F) n k : ℝ)

/-- Definitional unfolding of `pGI`. -/
theorem pGI_def (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    pGI F n k = (giReducibleCount F n k : ℝ) / (numCodes (Fintype.card F) n k : ℝ) := by rfl

/-- Asymptotic LCD fraction `P_∞(q) = ∏_{i ≥ 1} (1 + q^{-i})^{-1}`. -/
def pInf (q : ℝ) : ℝ := ∏' i : ℕ, (1 + q ^ (-((i + 1 : ℕ) : ℤ)))⁻¹

/-- Definitional unfolding of `pInf`. -/
theorem pInf_def (q : ℝ) : pInf q = ∏' i : ℕ, (1 + q ^ (-((i + 1 : ℕ) : ℤ)))⁻¹ := by rfl

/-- Fixed-dimension asymptotic LCD fraction `P_k(q) = ∏_{i=1}^{⌈k/2⌉} (1 - q^{1 - 2i})`. -/
def pFixedK (q : ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.Icc 1 ((k + 1) / 2), (1 - q ^ (1 - 2 * (i : ℤ)))

/-- Definitional unfolding of `pFixedK`. -/
theorem pFixedK_def (q : ℝ) (k : ℕ) :
    pFixedK q k = ∏ i ∈ Finset.Icc 1 ((k + 1) / 2), (1 - q ^ (1 - 2 * (i : ℤ))) := by rfl

/-- Base case `P_0(q) = 1`. -/
@[simp] theorem pFixedK_zero (q : ℝ) : pFixedK q 0 = 1 := by simp [pFixedK_def]

/-- Even-dimension specialization `P_{2r}(q) = ∏_{i=1}^{r} (1 - q^{1 - 2i})`. -/
theorem pFixedK_even (q : ℝ) (r : ℕ) :
    pFixedK q (2 * r) = ∏ i ∈ Finset.Icc 1 r, (1 - q ^ (1 - 2 * (i : ℤ))) := by
  rw [pFixedK_def, show (2 * r + 1) / 2 = r by omega]

/-- Odd-dimension specialization `P_{2r+1}(q) = ∏_{i=1}^{r+1} (1 - q^{1 - 2i})`. -/
theorem pFixedK_odd (q : ℝ) (r : ℕ) :
    pFixedK q (2 * r + 1) = ∏ i ∈ Finset.Icc 1 (r + 1), (1 - q ^ (1 - 2 * (i : ℤ))) := by
  rw [pFixedK_def, show (2 * r + 1 + 1) / 2 = r + 1 by omega]

/-- Reindexing `pFixedK q k` as a `Finset.range` product over odd negative powers of `q`. -/
theorem pFixedK_eq_prod_range (q : ℝ) (k : ℕ) :
    pFixedK q k = ∏ j ∈ Finset.range ((k + 1) / 2), (1 - q ^ (-((2 * j + 1 : ℕ) : ℤ))) := by
  rw [pFixedK_def]; induction (k + 1) / 2 with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ih,
      show (1 : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) = -((2 * m + 1 : ℕ) : ℤ) by push_cast; ring]

/-- For even `k`, `P_k(q) = P_{k-1}(q)`. -/
theorem pFixedK_eq_pred_of_even (q : ℝ) {k : ℕ} (hk : Even k) : pFixedK q k =
    pFixedK q (k - 1) := by
  rcases eq_or_ne k 0 with rfl | _
  · rfl
  · obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp hk
    rw [pFixedK_def, pFixedK_def, show (2 * r + 1) / 2 = (2 * r - 1 + 1) / 2 by omega]

/-- For odd `k`, `P_k(q) = (1 - q^{-k}) * P_{k-1}(q)`. -/
theorem pFixedK_eq_mul_pred_of_odd (q : ℝ) {k : ℕ} (hk : Odd k) :
    pFixedK q k = (1 - q ^ (-(k : ℤ))) * pFixedK q (k - 1) := by
  obtain ⟨r, rfl⟩ := hk
  rw [pFixedK_eq_prod_range, pFixedK_eq_prod_range, show (2 * r + 1 + 1) / 2 = r + 1 by omega,
    show (2 * r + 1 - 1 + 1) / 2 = r by omega, Finset.prod_range_succ, mul_comm]

/-- For `1 < q`, `P_k(q) > 0` for all `k`. -/
theorem pFixedK_pos {q : ℝ} (hq : 1 < q) (k : ℕ) : 0 < pFixedK q k := by
  rw [pFixedK_eq_prod_range]; refine Finset.prod_pos fun j _ => ?_
  have hpow : q ^ (-((2 * j + 1 : ℕ) : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast, inv_lt_one_iff₀]; exact Or.inr (one_lt_pow₀ hq (by omega))
  linarith
end Definitions

section InfiniteProduct
private theorem inv_norm_lt_one {q : ℝ} (hq : 1 < q) : ‖q⁻¹‖ < 1 := by
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]; exact inv_lt_one_of_one_lt₀ hq

private theorem zpow_neg_natCast_eq_inv_pow {q : ℝ} (n : ℕ) : q ^ (-(n : ℤ)) = (q⁻¹) ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- For `1 < q`, the product `∏_{i ≥ 1} (1 + q^{-i})` is multipliable. -/
theorem multipliable_one_add_zpow {q : ℝ} (hq : 1 < q) :
    Multipliable (fun i : ℕ => 1 + q ^ (-((i + 1 : ℕ) : ℤ))) := by
  simpa only [← zpow_neg_natCast_eq_inv_pow] using
    TauCeti.multipliable_one_add_pow (inv_norm_lt_one hq)

/-- For `1 < q`, the odd-exponent product `∏_{j ≥ 0} (1 - q^{-(2j+1)})` is multipliable. -/
theorem multipliable_one_sub_odd_inv_pow {q : ℝ} (hq : 1 < q) :
    Multipliable (fun j : ℕ => 1 - q ^ (-((2 * j + 1 : ℕ) : ℤ))) := by
  simpa only [← zpow_neg_natCast_eq_inv_pow] using
    TauCeti.multipliable_one_sub_pow_odd (inv_norm_lt_one hq)

private theorem tprod_one_add_mul_odd_eq_one {q : ℝ} (hq : 1 < q) :
    (∏' i : ℕ, (1 + q ^ (-((i + 1 : ℕ) : ℤ)))) *
      (∏' j : ℕ, (1 - q ^ (-((2 * j + 1 : ℕ) : ℤ)))) = 1 := by
  simpa only [← zpow_neg_natCast_eq_inv_pow] using
    TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd (inv_norm_lt_one hq)

/-- For `1 < q`, the product `∏_{i ≥ 1} (1 + q^{-i})^{-1}` is multipliable. -/
theorem multipliable_one_add_inv_pow {q : ℝ} (hq : 1 < q) :
    Multipliable (fun i : ℕ => (1 + q ^ (-((i + 1 : ℕ) : ℤ)))⁻¹) :=
  (multipliable_one_add_zpow hq).inv₀ (left_ne_zero_of_mul_eq_one (tprod_one_add_mul_odd_eq_one hq))

/-- **Euler's partition product identity**: for `1 < q`,
`∏_{i ≥ 1} (1 + q^{-i})^{-1} = ∏_{j ≥ 0} (1 - q^{-(2j+1)})`. -/
theorem pInf_eq_tprod_odd {q : ℝ} (hq : 1 < q) :
    pInf q = ∏' j : ℕ, (1 - q ^ (-((2 * j + 1 : ℕ) : ℤ))) := by
  have hmul := tprod_one_add_mul_odd_eq_one hq
  rw [pInf_def, (multipliable_one_add_zpow hq).tprod_inv₀ (left_ne_zero_of_mul_eq_one hmul)]
  exact inv_eq_of_mul_eq_one_right hmul

/-- For `1 < q`, `P_∞(q) > 0`. -/
theorem pInf_pos {q : ℝ} (hq : 1 < q) : 0 < pInf q := by
  rw [pInf_eq_tprod_odd hq]
  have hnn : 0 ≤ ∏' j : ℕ, (1 - q ^ (-((2 * j + 1 : ℕ) : ℤ))) := tprod_nonneg fun j => by
    rw [zpow_neg, zpow_natCast, sub_nonneg, inv_le_one_iff₀]; exact Or.inr (one_le_pow₀ hq.le)
  have hne : ∏' j : ℕ, (1 - q ^ (-((2 * j + 1 : ℕ) : ℤ))) ≠ 0 := by
    simpa only [← zpow_neg_natCast_eq_inv_pow] using
      TauCeti.tprod_one_sub_pow_odd_ne_zero (inv_norm_lt_one hq)
  exact lt_of_le_of_ne hnn hne.symm

/-- **Product shift identity**: for `1 < q`,
`(1 + q⁻¹) * ∏_{i ≥ 1} (1 + q^{-i})^{-1} = ∏_{i ≥ 2} (1 + q^{-i})^{-1}`. -/
theorem one_add_inv_mul_pInf_eq {q : ℝ} (hq : 1 < q) :
    (1 + q⁻¹) * pInf q = ∏' i : ℕ, (1 + q ^ (-((i + 2 : ℕ) : ℤ)))⁻¹ := by
  have hshift := TauCeti.tprod_one_sub_pow_mul_eq (inv_norm_lt_one hq) (-1 : ℝ)
  have hm1 := multipliable_one_add_zpow hq
  have hm2 : Multipliable (fun i : ℕ => 1 + q ^ (-((i + 2 : ℕ) : ℤ))) := by
    refine (TauCeti.multipliable_one_sub_pow_mul (inv_norm_lt_one hq) (-q⁻¹)).congr fun i => ?_
    rw [zpow_neg, zpow_natCast, inv_pow]; ring
  have hne1 := left_ne_zero_of_mul_eq_one (tprod_one_add_mul_odd_eq_one hq)
  have hshift' : ∏' i : ℕ, (1 + q ^ (-((i + 1 : ℕ) : ℤ))) =
      (1 + q⁻¹) * ∏' i : ℕ, (1 + q ^ (-((i + 2 : ℕ) : ℤ))) := by
    have hl : (fun i : ℕ => 1 - (q⁻¹) ^ (i + 1) * (-1 : ℝ)) =
        fun i : ℕ => 1 + q ^ (-((i + 1 : ℕ) : ℤ)) :=
          funext fun i => by rw [zpow_neg_natCast_eq_inv_pow]; ring
    have hr : (fun i : ℕ => 1 - (q⁻¹) ^ (i + 1) * (q⁻¹ * (-1 : ℝ))) =
        fun i : ℕ => 1 + q ^ (-((i + 2 : ℕ) : ℤ)) := funext fun i => by
      rw [zpow_neg_natCast_eq_inv_pow, pow_succ]; ring
    rw [hl, hr] at hshift; simpa [mul_neg, mul_one, sub_neg_eq_add] using hshift
  have hne2 : ∏' i : ℕ, (1 + q ^ (-((i + 2 : ℕ) : ℤ))) ≠ 0 :=
    fun h0 => hne1 (by rw [h0, mul_zero] at hshift'; exact hshift')
  have hadd : 1 + q⁻¹ ≠ 0 := by have := inv_pos.mpr (by linarith : 0 < q); linarith
  rw [pInf_def, hm1.tprod_inv₀ hne1, hm2.tprod_inv₀ hne2, hshift', mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hadd, one_mul]
end InfiniteProduct

section FiniteProductReduction
private theorem three_le_card_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) : 3 ≤ Fintype.card F := by
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card; by_contra hlt
  have hcard : Fintype.card F = 2 := by omega
  have hcard0 : (Fintype.card F : F) = 0 := by simp
  rw [hcard, Nat.cast_ofNat] at hcard0
  have hdiv : ringChar F ∣ 2 := ringChar.dvd (by simpa using hcard0)
  obtain ⟨p, _⟩ := CharP.exists F; rw [ringChar.eq F p] at hdiv hF
  rcases CharP.char_is_prime_or_zero F p with hpr | rfl
  · exact hF ((Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left hpr.ne_one)
  · exact absurd (CharP.cast_eq_zero_iff F 0 2 |>.mp (by simpa using hcard0)) (by decide)

private theorem one_lt_card_real {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    (1 : ℝ) < (Fintype.card F : ℝ) := by
  have := three_le_card_of_ringChar_ne_two hF; exact_mod_cast (by omega : 1 < Fintype.card F)

private theorem cast_qBinom_real (q n k : ℕ) : ((qBinom q n k : ℕ) : ℝ) = qBinom (q : ℝ) n k := by
  simpa using RingHom.map_qBinom (Nat.castRingHom ℝ) q n k

private theorem cast_qBinom_int (q n k : ℕ) : ((qBinom q n k : ℕ) : ℤ) = qBinom (q : ℤ) n k := by
  simpa using RingHom.map_qBinom (Nat.castRingHom ℤ) q n k

private theorem intCast_qBinom_sq (q m r : ℕ) :
    ((qBinom ((q : ℤ) ^ 2) m r : ℤ) : ℝ) = qBinom ((q : ℝ) ^ 2) m r := by
  rw [← Nat.cast_pow, ← cast_qBinom_int, Int.cast_natCast, cast_qBinom_real, Nat.cast_pow]

/-- Absorption identity for Gaussian binomial coefficients. -/
theorem qBinom_absorption (q : ℕ) {n k : ℕ} (hn : 1 ≤ n) :
    qBinom q n (k + 1) * (q ^ (k + 1) - 1) = qBinom q (n - 1) k * (q ^ n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  rcases eq_or_ne q 0 with rfl | hq0
  · rcases lt_or_ge m k with hmk | hkm
    · rw [qBinom_eq_zero_of_lt 0 (by omega : m + 1 < k + 1), qBinom_eq_zero_of_lt 0 hmk]; ring
    · simp [qBinom_zero_eq_ite, hkm, Nat.succ_le_succ hkm]
  · rcases lt_or_ge m k with hmk | hkm
    · rw [qBinom_eq_zero_of_lt q (by omega : m + 1 < k + 1), qBinom_eq_zero_of_lt q hmk]; ring
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
      rw [qBinom_succ_succ, add_mul, mul_assoc, qBinom_mul_pow_sub_one, ← mul_assoc,
        mul_comm (q ^ (k + 1)) (qBinom q m k), mul_assoc, ← mul_add]; congr 1
      zify [Nat.one_le_pow (k + 1) q hq1,
        Nat.one_le_pow (m - k) q hq1, Nat.one_le_pow (m + 1) q hq1]
      have hpow : (q : ℤ) ^ (k + 1) * (q : ℤ) ^ (m - k) = (q : ℤ) ^ (m + 1) := by
        rw [← pow_add]; congr 1; omega
      linarith

/-- Ratio of `numCodes q (n - 2) (k - 1)` to `numCodes q n k` in `ℕ`-multiplicative form. -/
theorem numCodes_sub_two_sub_one_mul (q : ℕ) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hn2 : 2 ≤ n) :
    numCodes q n k * (q ^ k - 1) * (q ^ (n - k) - 1) =
      numCodes q (n - 2) (k - 1) * (q ^ n - 1) * (q ^ (n - 1) - 1) := by
  simp only [numCodes_def]
  have h1 : qBinom q n k * (q ^ k - 1) = qBinom q (n - 1) (k - 1) * (q ^ n - 1) := by
    have ha := qBinom_absorption q (n := n) (k := k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega] at ha
  have h2 : qBinom q (n - 1) (k - 1) * (q ^ (n - k) - 1) =
      qBinom q (n - 2) (k - 1) * (q ^ (n - 1) - 1) := by
    have hs1 := qBinom_symm q (n := n - 1) (k := k - 1) (by omega)
    have hs2 := qBinom_symm q (n := n - 2) (k := n - k - 1) (by omega)
    rw [show n - 1 - (k - 1) = n - k by omega] at hs1
    rw [show n - 2 - (n - k - 1) = k - 1 by omega] at hs2; rw [← hs1, hs2]
    have ha := qBinom_absorption q (n := n - 1) (k := n - k - 1) (by omega)
    rwa [show n - k - 1 + 1 = n - k by omega, show n - 1 - 1 = n - 2 by omega] at ha
  linear_combination (q ^ (n - k) - 1) * h1 + (q ^ n - 1) * h2

/-- Exact ratio `numCodes q (n - 2) (k - 1) / numCodes q n k` for `1 ≤ k < n`, `2 ≤ n`, `2 ≤ q`. -/
theorem qBinom_sub_two_sub_one_div_qBinom {q : ℕ} (hq : 2 ≤ q) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hn2 : 2 ≤ n) :
    (numCodes q (n - 2) (k - 1) : ℝ) / (numCodes q n k : ℝ) =
      (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - k) - 1)) /
        (((q : ℝ) ^ n - 1) * ((q : ℝ) ^ (n - 1) - 1)) := by
  have hq1 : 1 ≤ q := by omega
  have hreal : ((numCodes q n k * (q ^ k - 1) * (q ^ (n - k) - 1) : ℕ) : ℝ) =
      ((numCodes q (n - 2) (k - 1) * (q ^ n - 1) * (q ^ (n - 1) - 1) : ℕ) : ℝ) := by
    exact_mod_cast numCodes_sub_two_sub_one_mul q hk1 hkn hn2
  push_cast [Nat.one_le_pow k q hq1, Nat.one_le_pow (n - k) q hq1,
    Nat.one_le_pow n q hq1, Nat.one_le_pow (n - 1) q hq1] at hreal
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hposG : (0 : ℝ) < (numCodes q n k : ℝ) := by
    rw [numCodes_def]; exact_mod_cast Nat.qBinom_pos q (Nat.le_of_lt hkn)
  have h1 : (0 : ℝ) < (q : ℝ) ^ n - 1 := sub_pos.mpr (one_lt_pow₀ hqR (by omega))
  have h2 : (0 : ℝ) < (q : ℝ) ^ (n - 1) - 1 := sub_pos.mpr (one_lt_pow₀ hqR (by omega))
  rw [div_eq_div_iff hposG.ne' (mul_pos h1 h2).ne']; linarith

private theorem one_sub_zpow_ne_zero {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 1 ≤ m) :
    1 - q ^ (-(m : ℤ)) ≠ 0 := by
  have hlt : q ^ (-(m : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast, inv_lt_one_iff₀]; exact Or.inr (one_lt_pow₀ hq (by omega))
  linarith

private theorem prod_range_two_mul {α : Type*} [CommMonoid α] (f : ℕ → α) (r : ℕ) :
    ∏ j ∈ Finset.range (2 * r), f j =
      (∏ j ∈ Finset.range r, f (2 * j)) * (∏ j ∈ Finset.range r, f (2 * j + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ]; ac_rfl

private theorem qBinom_mul_prod_range_aux {q : ℕ} (hq : 2 ≤ q) {n k : ℕ} (hkn : k ≤ n) :
    qBinom (q : ℝ) n k * (∏ j ∈ Finset.range k, (1 - (q : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))) =
      (q : ℝ) ^ (k * (n - k)) * ∏ j ∈ Finset.range k, (1 - (q : ℝ) ^ (-((n - j : ℕ) : ℤ))) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hkn); rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep : qBinom (q : ℝ) n (k + 1) * ((q : ℝ) ^ (k + 1) - 1) =
        qBinom (q : ℝ) n k * ((q : ℝ) ^ (n - k) - 1) := by
      have hreal : ((qBinom q n (k + 1) * (q ^ (k + 1) - 1) : ℕ) : ℝ) =
          ((qBinom q n k * (q ^ (n - k) - 1) : ℕ) : ℝ) := by
            exact_mod_cast qBinom_mul_pow_sub_one q n k
      push_cast [Nat.one_le_pow (k + 1) q (by omega), Nat.one_le_pow (n - k) q (by omega)] at hreal
      rwa [cast_qBinom_real, cast_qBinom_real] at hreal
    have hden : (q : ℝ) ^ (k + 1) * (1 - (q : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) =
      (q : ℝ) ^ (k + 1) - 1 := by
      rw [mul_sub, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hq0)]
    have hnum : (q : ℝ) ^ (n - k) * (1 - (q : ℝ) ^ (-((n - k : ℕ) : ℤ))) =
      (q : ℝ) ^ (n - k) - 1 := by
      rw [mul_sub, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hq0)]
    have hpow : (q : ℝ) ^ (k + 1) * (q : ℝ) ^ ((k + 1) * (n - (k + 1))) =
        (q : ℝ) ^ (k * (n - k)) * (q : ℝ) ^ (n - k) := by
      rw [← pow_add, ← pow_add]; congr 1; rw [show n - k = n - (k + 1) + 1 by omega]; ring
    apply mul_left_cancel₀ (pow_ne_zero (k + 1) hq0)
    set P1 := ∏ j ∈ Finset.range k, (1 - (q : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))
    set P2 := ∏ j ∈ Finset.range k, (1 - (q : ℝ) ^ (-((n - j : ℕ) : ℤ)))
    calc (q : ℝ) ^ (k + 1) * (qBinom (q : ℝ) n (k + 1) *
          (P1 * (1 - (q : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))))
        = (qBinom (q : ℝ) n (k + 1) * ((q : ℝ) ^ (k + 1) - 1)) * P1 := by rw [← hden]; ring
      _ = (qBinom (q : ℝ) n k * P1) * ((q : ℝ) ^ (n - k) - 1) := by rw [hstep]; ring
      _ = ((q : ℝ) ^ (k * (n - k)) * (q : ℝ) ^ (n - k)) * P2 *
          (1 - (q : ℝ) ^ (-((n - k : ℕ) : ℤ))) := by rw [ihk, ← hnum]; ring
      _ = _ := by rw [← hpow]; ring

/-- Product formula for Gaussian `q`-binomial coefficients over `ℝ`. -/
theorem qBinom_mul_prod_range {q : ℕ} (hq : 2 ≤ q) {n k : ℕ} (hkn : k ≤ n) :
    qBinom (q : ℝ) n k * (∏ j ∈ Finset.range k, (1 - (q : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))) =
      (q : ℝ) ^ (k * (n - k)) *
        ∏ j ∈ Finset.range k, (1 - (q : ℝ) ^ (-((n - k + j + 1 : ℕ) : ℤ))) := by
  rw [qBinom_mul_prod_range_aux hq hkn]; congr 1
  rw [← Finset.prod_range_reflect (fun j => 1 - (q : ℝ) ^ (-((n - k + j + 1 : ℕ) : ℤ))) k]
  exact Finset.prod_congr rfl fun j hj => by rw [Finset.mem_range] at hj; congr 3; omega

private theorem qBinom_sq_mul_prod_range {q : ℕ} (hq : 2 ≤ q) {m r : ℕ} (hrm : r ≤ m) :
    qBinom ((q : ℝ) ^ 2) m r * (∏ j ∈ Finset.range r, (1 - (q : ℝ) ^ (-((2 * (j + 1) : ℕ) : ℤ)))) =
      (q : ℝ) ^ (2 * r * (m - r)) *
        (∏ j ∈ Finset.range r, (1 - (q : ℝ) ^ (-((2 * (m - r + j + 1) : ℕ) : ℤ)))) := by
  have hG2 := qBinom_mul_prod_range (q := q ^ 2) (by nlinarith) (n := m) (k := r) hrm
  have hsq : ∀ a : ℕ, ((q : ℝ) ^ 2) ^ (-(a : ℤ)) = (q : ℝ) ^ (-((2 * a : ℕ) : ℤ)) := fun a => by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← pow_mul, mul_comm]
  simp only [Nat.cast_pow, hsq] at hG2
  rwa [show ((q : ℝ) ^ 2) ^ (r * (m - r)) = (q : ℝ) ^ (2 * r * (m - r)) by
    rw [← pow_mul]; congr 1; ring] at hG2

private theorem lcdCount_even_k_real {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {n m r : ℕ} (hrm : r ≤ m) (hn : n = 2 * m ∨ n = 2 * m + 1) :
    (lcdCount F n (2 * r) : ℝ) = (Fintype.card F : ℝ) ^ (2 * r * (m - r + (n - 2 * m))) *
      qBinom ((Fintype.card F : ℝ) ^ 2) m r := by
  classical
  set q := Fintype.card F; have hk : ¬ Odd (2 * r) := Nat.not_odd_iff_even.mpr ⟨r, by omega⟩
  have hlcd := lcdCount_odd_eq hF (n := n) (k := 2 * r) (by rcases hn with rfl | rfl <;> omega)
  rcases hn with rfl | rfl
  · have he : Even (2 * m) := ⟨m, by omega⟩
    simp only [hk, he, ↓reduceIte, show 2 * m / 2 = m by omega, show 2 * r / 2 = r by omega] at hlcd
    have hz : (lcdCount F (2 * m) (2 * r) : ℤ) =
        ((q ^ ((2 * r * (2 * m - 2 * r)) / 2) * qBinom (q ^ 2) m r : ℕ) : ℤ) := by
      rw [hlcd, Nat.cast_mul, Nat.cast_pow, cast_qBinom_int, Nat.cast_pow]
    rw [Int.ofNat.inj hz, Nat.cast_mul, Nat.cast_pow, cast_qBinom_real, Nat.cast_pow]; congr 2
    rw [show 2 * m - 2 * m = 0 by omega, add_zero, show 2 * r * (2 * m - 2 * r) =
      2 * (2 * r * (m - r)) by
      rw [show 2 * m - 2 * r = 2 * (m - r) by omega]; ring, Nat.mul_div_right _ (by decide)]
  · have ho : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    simp only [hk, ho, ↓reduceIte, show (2 * m + 1 - 1) / 2 = m by omega,
      show 2 * r / 2 = r by omega] at hlcd
    have hz : (lcdCount F (2 * m + 1) (2 * r) : ℤ) =
        ((q ^ ((2 * r * (2 * m + 1 - 2 * r + 1)) / 2) * qBinom (q ^ 2) m r : ℕ) : ℤ) := by
      rw [hlcd, Nat.cast_mul, Nat.cast_pow, cast_qBinom_int, Nat.cast_pow]
    rw [Int.ofNat.inj hz, Nat.cast_mul, Nat.cast_pow, cast_qBinom_real, Nat.cast_pow]; congr 2
    rw [show 2 * m + 1 - 2 * m = 1 by omega, show 2 * r * (2 * m + 1 - 2 * r + 1) =
      2 * (2 * r * (m - r + 1)) by rw [show 2 * m + 1 - 2 * r + 1 = 2 * (m - r + 1) by omega]; ring,
      Nat.mul_div_right _ (by decide)]

private theorem pLCD_even_k_helper {q n m r a : ℕ} (hq : 3 ≤ q) (hrm : r ≤ m) (h2r : 2 * r ≤ n)
    (ha : a + 2 * r * (m - r) = 2 * r * (n - 2 * r)) {P_lcd P_other L : ℝ} (hP_ne : P_lcd ≠ 0)
    (hsplit : (∏ j ∈ Finset.range (2 * r), (1 - (q : ℝ) ^ (-((n - 2 * r + j + 1 : ℕ) : ℤ)))) =
      P_lcd * P_other)
    (hmatch : P_other = ∏ j ∈ Finset.range r, (1 - (q : ℝ) ^ (-((2 * (m - r + j + 1) : ℕ) : ℤ))))
    (hL : L = (q : ℝ) ^ a * qBinom ((q : ℝ) ^ 2) m r) :
    L / (numCodes q n (2 * r) : ℝ) =
      (∏ j ∈ Finset.range r, (1 - (q : ℝ) ^ (-((2 * j + 1 : ℕ) : ℤ)))) / P_lcd := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hG := qBinom_mul_prod_range (q := q) (by omega) h2r
  have hG2 := qBinom_sq_mul_prod_range (q := q) (by omega) hrm
  have hpowG : (q : ℝ) ^ (2 * r * (n - 2 * r)) = (q : ℝ) ^ a * (q : ℝ) ^ (2 * r * (m - r)) := by
    rw [← ha, pow_add]
  have hden2 : (∏ j ∈ Finset.range r, (1 - (q : ℝ) ^ (-((2 * j + 1 + 1 : ℕ) : ℤ)))) =
      ∏ j ∈ Finset.range r, (1 - (q : ℝ) ^ (-((2 * (j + 1) : ℕ) : ℤ))) :=
    Finset.prod_congr rfl fun j _ => by ring_nf
  set D2 := ∏ j ∈ Finset.range r, (1 - (q : ℝ) ^ (-((2 * (j + 1) : ℕ) : ℤ)))
  have hden2_ne : D2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => one_sub_zpow_ne_zero hqR (by omega)
  have hGpos : (0 : ℝ) < (numCodes q n (2 * r) : ℝ) := by
    rw [numCodes_def]; exact_mod_cast Nat.qBinom_pos q h2r
  rw [prod_range_two_mul, hden2, hsplit, hpowG] at hG
  rw [hL, div_eq_div_iff hGpos.ne' hP_ne, numCodes_def, cast_qBinom_real]
  apply mul_right_cancel₀ hden2_ne
  calc (q : ℝ) ^ a * qBinom ((q : ℝ) ^ 2) m r * P_lcd * D2
      = (q : ℝ) ^ a * (qBinom ((q : ℝ) ^ 2) m r * D2) * P_lcd := by ring
    _ = (q : ℝ) ^ a * (q : ℝ) ^ (2 * r * (m - r)) * (P_lcd * P_other) := by rw [hG2, ← hmatch]; ring
    _ = _ := by rw [← hG]; ring

/-- Closed-form finite product for `pLCD F (2 * m) (2 * r)` in odd characteristic. -/
theorem pLCD_even_even_eq {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {m r : ℕ} (hrm : r ≤ m) :
    pLCD F (2 * m) (2 * r) = ∏ j ∈ Finset.range r,
      (1 - (Fintype.card F : ℝ) ^ (-((2 * j + 1 : ℕ) : ℤ))) /
        (1 - (Fintype.card F : ℝ) ^ (-((2 * m - 2 * r + 2 * j + 1 : ℕ) : ℤ))) := by
  set q : ℕ := Fintype.card F
  have hqR : (1 : ℝ) < (q : ℝ) := by
    exact_mod_cast (by have := three_le_card_of_ringChar_ne_two hF; omega : 1 < q)
  have hP_ne : (∏ j ∈ Finset.range r,
      (1 - (q : ℝ) ^ (-((2 * m - 2 * r + 2 * j + 1 : ℕ) : ℤ)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => one_sub_zpow_ne_zero hqR (by omega)
  have hL := lcdCount_even_k_real hF hrm (Or.inl (rfl : 2 * m = 2 * m))
  rw [show 2 * m - 2 * m = 0 by omega, add_zero] at hL; rw [pLCD_def, Finset.prod_div_distrib]
  refine pLCD_even_k_helper (three_le_card_of_ringChar_ne_two hF) hrm (by omega)
    (by zify [show 2 * r ≤ 2 * m by omega, hrm]; ring) hP_ne (prod_range_two_mul _ r)
    (Finset.prod_congr rfl fun j _ => by congr 3; omega) hL

/-- Closed-form finite product for `pLCD F (2 * m + 1) (2 * r)` in odd characteristic. -/
theorem pLCD_odd_even_eq {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {m r : ℕ} (hrm : r ≤ m) :
    pLCD F (2 * m + 1) (2 * r) = ∏ j ∈ Finset.range r,
      (1 - (Fintype.card F : ℝ) ^ (-((2 * j + 1 : ℕ) : ℤ))) /
        (1 - (Fintype.card F : ℝ) ^ (-((2 * m - 2 * r + 2 * j + 3 : ℕ) : ℤ))) := by
  set q : ℕ := Fintype.card F
  have hqR : (1 : ℝ) < (q : ℝ) := by
    exact_mod_cast (by have := three_le_card_of_ringChar_ne_two hF; omega : 1 < q)
  have hP_ne : (∏ j ∈ Finset.range r,
      (1 - (q : ℝ) ^ (-((2 * m - 2 * r + 2 * j + 3 : ℕ) : ℤ)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => one_sub_zpow_ne_zero hqR (by omega)
  have hL := lcdCount_even_k_real hF hrm (Or.inr (rfl : 2 * m + 1 = 2 * m + 1))
  rw [show 2 * m + 1 - 2 * m = 1 by omega] at hL
  have hsplit : (∏ j ∈ Finset.range (2 * r),
        (1 - (q : ℝ) ^ (-((2 * m + 1 - 2 * r + j + 1 : ℕ) : ℤ)))) =
      (∏ j ∈ Finset.range r, (1 - (q : ℝ) ^ (-((2 * m - 2 * r + 2 * j + 3 : ℕ) : ℤ)))) *
        (∏ j ∈ Finset.range r, (1 - (q : ℝ) ^ (-((2 * m + 1 - 2 * r + 2 * j + 1 : ℕ) : ℤ)))) := by
    rw [prod_range_two_mul, mul_comm]; congr 1
    exact Finset.prod_congr rfl fun j _ => by congr 3; omega
  rw [pLCD_def, Finset.prod_div_distrib]
  exact pLCD_even_k_helper (three_le_card_of_ringChar_ne_two hF) hrm (by omega)
    (by zify [show 2 * r ≤ 2 * m + 1 by omega, hrm]; ring) hP_ne hsplit
    (Finset.prod_congr rfl fun j _ => by congr 3; omega) hL

private theorem one_sub_zpow_eq_div {q : ℝ} (hq : q ≠ 0) (a : ℕ) :
    1 - q ^ (-(a : ℤ)) = (q ^ a - 1) / q ^ a := by
  rw [zpow_neg, zpow_natCast, sub_div, div_self (pow_ne_zero a hq), one_div]

private theorem numCodes_absorption_real {q n k : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    (numCodes q n (k + 1) : ℝ) * ((q : ℝ) ^ (k + 1) - 1) =
      (numCodes q (n - 1) k : ℝ) * ((q : ℝ) ^ n - 1) := by
  simp only [numCodes_def]
  have hreal : ((qBinom q n (k + 1) * (q ^ (k + 1) - 1) : ℕ) : ℝ) =
      ((qBinom q (n - 1) k * (q ^ n - 1) : ℕ) : ℝ) := by exact_mod_cast qBinom_absorption q hn
  push_cast [Nat.one_le_pow (k + 1) q (by omega), Nat.one_le_pow n q (by omega)] at hreal
  exact hreal

private theorem frac_three_mul {a b c d e f g h : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hf : f ≠ 0) (hh : h ≠ 0) :
    ((a / b) / (c / d)) * (e / f) * (g / h) = (a * d * e * g) / (b * c * f * h) := by field_simp

private theorem frac_two_mul {a b c d e f : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hf : f ≠ 0) : ((a / b) / (c / d)) * (e / f) = (a * d * e) / (b * c * f) := by field_simp

/-- Odd-`k`, even-`n` reduction of `pLCD F (2 * m) (2 * r + 1)` to `pLCD F (2 * m - 1) (2 * r)`. -/
theorem pLCD_even_odd_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {m r : ℕ} (hrm : 2 * r + 1 ≤ 2 * m) :
    pLCD F (2 * m) (2 * r + 1) =
      ((1 - (quadraticChar F ((-1 : F) ^ m) : ℝ) * (Fintype.card F : ℝ) ^ (-(m : ℤ))) /
          (1 - (Fintype.card F : ℝ) ^ (-((2 * m : ℕ) : ℤ)))) *
        (1 - (Fintype.card F : ℝ) ^ (-((2 * r + 1 : ℕ) : ℤ))) * pLCD F (2 * m - 1) (2 * r) := by
  set q : ℕ := Fintype.card F; have hq3 : 3 ≤ q := three_le_card_of_ringChar_ne_two hF
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have h2r_le : 2 * r ≤ 2 * r * (m - r) := Nat.le_mul_of_pos_right (2 * r) (by omega)
  have hge : 2 * r + 1 ≤ 2 * r * (m - r) + m := by omega
  have hlcd1 := lcdCount_odd_eq hF (n := 2 * m) (k := 2 * r + 1) hrm
  simp only [show Odd (2 * r + 1) from ⟨r, rfl⟩, show Even (2 * m) from ⟨m, by omega⟩,
    ↓reduceIte, show 2 * m / 2 = m by omega, show (2 * r + 1 - 1) / 2 = r by omega] at hlcd1
  have hexp1 : ((2 * r + 1) * (2 * m - (2 * r + 1)) - 1) / 2 =
    2 * r * (m - r) + m - (2 * r + 1) := by
    have hp : 1 ≤ (2 * r + 1) * (2 * m - (2 * r + 1)) := Nat.mul_pos (by omega) (by omega)
    rw [show (2 * r + 1) * (2 * m - (2 * r + 1)) - 1 = 2 * (2 * r * (m - r) + m - (2 * r + 1)) by
      zify [hrm, hp, hge, show r ≤ m by omega]; ring, Nat.mul_div_right _ (by decide)]
  rw [hexp1] at hlcd1
  have hlcd1R : (lcdCount F (2 * m) (2 * r + 1) : ℝ) =
    (q : ℝ) ^ (2 * r * (m - r) + m - (2 * r + 1)) *
      ((q : ℝ) ^ m - (quadraticChar F ((-1 : F) ^ m) : ℝ)) * qBinom ((q : ℝ) ^ 2) (m - 1) r := by
    have h1 := congrArg (Int.cast (R := ℝ)) hlcd1
    rw [Int.cast_natCast] at h1; rw [h1]; push_cast; rw [intCast_qBinom_sq]
  have hlcd2R : (lcdCount F (2 * m - 1) (2 * r) : ℝ) =
      (q : ℝ) ^ (2 * r * (m - r)) * qBinom ((q : ℝ) ^ 2) (m - 1) r := by
    have h2 := lcdCount_even_k_real hF (m := m - 1) (r := r) (by omega)
      (Or.inr (rfl : 2 * (m - 1) + 1 = 2 * (m - 1) + 1))
    rw [show 2 * (m - 1) + 1 - 2 * (m - 1) = 1 by omega, show m - 1 - r + 1 = m - r by omega,
      show 2 * (m - 1) + 1 = 2 * m - 1 by omega] at h2; exact h2
  have hG2 : (0 : ℝ) < (numCodes q (2 * m - 1) (2 * r) : ℝ) := by
    rw [numCodes_def]; exact_mod_cast Nat.qBinom_pos q (by omega : 2 * r ≤ 2 * m - 1)
  have hq2m1 : (q : ℝ) ^ (2 * m) - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hqR (by omega))).ne'
  have hq2r1 : (q : ℝ) ^ (2 * r + 1) - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hqR (by omega))).ne'
  have hGeq : (numCodes q (2 * m) (2 * r + 1) : ℝ) = (numCodes q (2 * m - 1) (2 * r) : ℝ) *
      ((q : ℝ) ^ (2 * m) - 1) / ((q : ℝ) ^ (2 * r + 1) - 1) := by
    rw [eq_div_iff hq2r1, numCodes_absorption_real (by omega) (by omega)]
  have hpow_match : (q : ℝ) ^ (2 * r * (m - r) + m - (2 * r + 1)) * (q : ℝ) ^ (2 * r + 1) =
      (q : ℝ) ^ (2 * r * (m - r)) * (q : ℝ) ^ m := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hpow_m2 : (q : ℝ) ^ m * (q : ℝ) ^ m = (q : ℝ) ^ (2 * m) := by rw [← pow_add]; congr 1; omega
  have hz1 : 1 - (quadraticChar F ((-1 : F) ^ m) : ℝ) * (q : ℝ) ^ (-(m : ℤ)) =
      ((q : ℝ) ^ m - (quadraticChar F ((-1 : F) ^ m) : ℝ)) / (q : ℝ) ^ m := by
    rw [zpow_neg, zpow_natCast, sub_div, div_self (pow_ne_zero m hq0), div_eq_mul_inv]
  rw [pLCD_def, pLCD_def, hlcd1R, hlcd2R, hGeq, hz1, one_sub_zpow_eq_div hq0 (2 * m),
    one_sub_zpow_eq_div hq0 (2 * r + 1), div_div_eq_mul_div,
    frac_three_mul (pow_ne_zero m hq0) hq2m1 (pow_ne_zero (2 * m) hq0)
      (pow_ne_zero (2 * r + 1) hq0) hG2.ne',
    div_eq_div_iff (mul_ne_zero hG2.ne' hq2m1) (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero m hq0) hq2m1) (pow_ne_zero (2 * r + 1) hq0)) hG2.ne')]
  set S0 := ((q : ℝ) ^ m - (quadraticChar F ((-1 : F) ^ m) : ℝ)) * qBinom ((q : ℝ) ^ 2) (m - 1) r *
    ((q : ℝ) ^ (2 * r + 1) - 1) * ((q : ℝ) ^ (2 * m) - 1) * (numCodes q (2 * m - 1) (2 * r) : ℝ)
  calc (q : ℝ) ^ (2 * r * (m - r) + m - (2 * r + 1)) * ((q : ℝ) ^ m - _) * _ * _ *
        ((q : ℝ) ^ m * ((q : ℝ) ^ (2 * m) - 1) * (q : ℝ) ^ (2 * r + 1) * _)
      = ((q : ℝ) ^ (2 * r * (m - r) + m - (2 * r + 1)) * (q : ℝ) ^ (2 * r + 1)) *
          ((q : ℝ) ^ m * S0) := by ring
    _ = (q : ℝ) ^ (2 * r * (m - r)) * ((q : ℝ) ^ m * (q : ℝ) ^ m) * S0 := by rw [hpow_match]; ring
    _ = _ := by rw [hpow_m2]; ring

/-- Odd-`k`, odd-`n` reduction of `pLCD F (2 * m + 1) (2 * r + 1)` to `pLCD F (2 * m) (2 * r)`. -/
theorem pLCD_odd_odd_eq {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {m r : ℕ} (hrm : r ≤ m) :
    pLCD F (2 * m + 1) (2 * r + 1) = ((1 - (Fintype.card F : ℝ) ^ (-((2 * r + 1 : ℕ) : ℤ))) /
      (1 - (Fintype.card F : ℝ) ^ (-((2 * m + 1 : ℕ) : ℤ)))) * pLCD F (2 * m) (2 * r) := by
  classical
  set q : ℕ := Fintype.card F; have hq3 : 3 ≤ q := three_le_card_of_ringChar_ne_two hF
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hlcd1 := lcdCount_odd_eq hF (n := 2 * m + 1) (k := 2 * r + 1) (by omega)
  simp only [show Odd (2 * r + 1) from ⟨r, rfl⟩, Nat.not_even_iff_odd.mpr ⟨m, rfl⟩, ↓reduceIte,
    show (2 * m + 1 - 1) / 2 = m by omega, show (2 * r + 1 - 1) / 2 = r by omega] at hlcd1
  have hlcd1R : (lcdCount F (2 * m + 1) (2 * r + 1) : ℝ) =
      (q : ℝ) ^ (2 * (r + 1) * (m - r)) * qBinom ((q : ℝ) ^ 2) m r := by
    have hz : (lcdCount F (2 * m + 1) (2 * r + 1) : ℤ) =
        ((q ^ (((2 * r + 1 + 1) * (2 * m + 1 - (2 * r + 1))) / 2) *
          qBinom (q ^ 2) m r : ℕ) : ℤ) := by
      rw [hlcd1, Nat.cast_mul, Nat.cast_pow, cast_qBinom_int, Nat.cast_pow]
    rw [Int.ofNat.inj hz, Nat.cast_mul, Nat.cast_pow, cast_qBinom_real, Nat.cast_pow]; congr 2
    rw [show (2 * r + 1 + 1) * (2 * m + 1 - (2 * r + 1)) = 2 * (2 * (r + 1) * (m - r)) by
      rw [show 2 * m + 1 - (2 * r + 1) = 2 * (m - r) by omega]; ring,
      Nat.mul_div_right _ (by decide)]
  have hlcd2R := lcdCount_even_k_real hF hrm (Or.inl (rfl : 2 * m = 2 * m))
  rw [show 2 * m - 2 * m = 0 by omega, add_zero] at hlcd2R
  have hG2 : (0 : ℝ) < (numCodes q (2 * m) (2 * r) : ℝ) := by
    rw [numCodes_def]; exact_mod_cast Nat.qBinom_pos q (by omega : 2 * r ≤ 2 * m)
  have hq2m1 : (q : ℝ) ^ (2 * m + 1) - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hqR (by omega))).ne'
  have hq2r1 : (q : ℝ) ^ (2 * r + 1) - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hqR (by omega))).ne'
  have hGeq : (numCodes q (2 * m + 1) (2 * r + 1) : ℝ) = (numCodes q (2 * m) (2 * r) : ℝ) *
      ((q : ℝ) ^ (2 * m + 1) - 1) / ((q : ℝ) ^ (2 * r + 1) - 1) := by
    have habs := numCodes_absorption_real (q := q) (n := 2 * m + 1) (k := 2 * r)
      (by omega) (by omega)
    rw [show 2 * m + 1 - 1 = 2 * m by omega] at habs; rw [eq_div_iff hq2r1, habs]
  have hpow_match : (q : ℝ) ^ (2 * (r + 1) * (m - r)) * (q : ℝ) ^ (2 * r + 1) =
      (q : ℝ) ^ (2 * r * (m - r)) * (q : ℝ) ^ (2 * m + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; zify [hrm]; ring
  rw [pLCD_def, pLCD_def, hlcd1R, hlcd2R, hGeq, one_sub_zpow_eq_div hq0 (2 * r + 1),
    one_sub_zpow_eq_div hq0 (2 * m + 1), div_div_eq_mul_div,
    frac_two_mul (pow_ne_zero (2 * r + 1) hq0) hq2m1 (pow_ne_zero (2 * m + 1) hq0) hG2.ne',
    div_eq_div_iff (mul_ne_zero hG2.ne' hq2m1)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero (2 * r + 1) hq0) hq2m1) hG2.ne')]
  set T := qBinom ((q : ℝ) ^ 2) m r * ((q : ℝ) ^ (2 * r + 1) - 1) *
    ((q : ℝ) ^ (2 * m + 1) - 1) * (numCodes q (2 * m) (2 * r) : ℝ)
  calc (q : ℝ) ^ (2 * (r + 1) * (m - r)) * qBinom ((q : ℝ) ^ 2) m r * ((q : ℝ) ^ (2 * r + 1) - 1) *
        ((q : ℝ) ^ (2 * r + 1) * ((q : ℝ) ^ (2 * m + 1) - 1) * (numCodes q (2 * m) (2 * r) : ℝ))
      = ((q : ℝ) ^ (2 * (r + 1) * (m - r)) * (q : ℝ) ^ (2 * r + 1)) * T := by ring
    _ = ((q : ℝ) ^ (2 * r * (m - r)) * (q : ℝ) ^ (2 * m + 1)) * T := by rw [hpow_match]
    _ = _ := by ring

/-- Bundled 4-parity finite-product reduction for `pLCD` in odd characteristic. -/
theorem lcdCount_div_qBinom_odd_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    (∀ {m r : ℕ}, r ≤ m → pLCD F (2 * m) (2 * r) = ∏ j ∈ Finset.range r,
      (1 - (Fintype.card F : ℝ) ^ (-((2 * j + 1 : ℕ) : ℤ))) /
        (1 - (Fintype.card F : ℝ) ^ (-((2 * m - 2 * r + 2 * j + 1 : ℕ) : ℤ)))) ∧
    (∀ {m r : ℕ}, r ≤ m → pLCD F (2 * m + 1) (2 * r) = ∏ j ∈ Finset.range r,
      (1 - (Fintype.card F : ℝ) ^ (-((2 * j + 1 : ℕ) : ℤ))) /
        (1 - (Fintype.card F : ℝ) ^ (-((2 * m - 2 * r + 2 * j + 3 : ℕ) : ℤ)))) ∧
    (∀ {m r : ℕ}, 2 * r + 1 ≤ 2 * m → pLCD F (2 * m) (2 * r + 1) =
      ((1 - (quadraticChar F ((-1 : F) ^ m) : ℝ) * (Fintype.card F : ℝ) ^ (-(m : ℤ))) /
          (1 - (Fintype.card F : ℝ) ^ (-((2 * m : ℕ) : ℤ)))) *
        (1 - (Fintype.card F : ℝ) ^ (-((2 * r + 1 : ℕ) : ℤ))) * pLCD F (2 * m - 1) (2 * r)) ∧
    (∀ {m r : ℕ}, r ≤ m → pLCD F (2 * m + 1) (2 * r + 1) =
      ((1 - (Fintype.card F : ℝ) ^ (-((2 * r + 1 : ℕ) : ℤ))) /
          (1 - (Fintype.card F : ℝ) ^ (-((2 * m + 1 : ℕ) : ℤ)))) * pLCD F (2 * m) (2 * r)) :=
  ⟨fun h => pLCD_even_even_eq hF h, fun h => pLCD_odd_even_eq hF h,
   fun h => pLCD_even_odd_eq hF h, fun h => pLCD_odd_odd_eq hF h⟩

private theorem qBinom_sq_int_pos (q m r : ℕ) (h : r ≤ m) :
    (0 : ℤ) < qBinom ((q : ℤ) ^ 2) m r := by
  rw [← Nat.cast_pow, ← cast_qBinom_int]; exact_mod_cast Nat.qBinom_pos (q ^ 2) h

/-- Positivity of `lcdCount F n k` for all `k ≤ n` in odd characteristic. -/
theorem lcdCount_pos_of_le {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hkn : k ≤ n) : 0 < lcdCount F n k := by
  classical
  cases nonempty_fintype F
  have hq3 : 3 ≤ Fintype.card F := three_le_card_of_ringChar_ne_two hF
  have hz : (0 : ℤ) < (lcdCount F n k : ℤ) := by
    rw [lcdCount_odd_eq hF hkn]; by_cases hk : Odd k <;> by_cases hn : Even n
    · obtain ⟨r, rfl⟩ := hk; obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
      have hqp : (3 : ℤ) ≤ (Fintype.card F : ℤ) ^ (2 * m / 2) :=
        le_trans (by exact_mod_cast hq3) (le_self_pow₀ (by omega) (by omega))
      have hch : quadraticChar F ((-1 : F) ^ (2 * m / 2)) ≤ 1 := by
        rcases quadraticChar_dichotomy (pow_ne_zero (2 * m / 2)
          (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))) with h | h <;> omega
      simp only [show Odd (2 * r + 1) from ⟨r, rfl⟩, hn, ↓reduceIte]
      exact mul_pos (mul_pos (pow_pos (by omega) _) (by omega))
        (qBinom_sq_int_pos (Fintype.card F) (2 * m / 2 - 1) ((2 * r + 1 - 1) / 2) (by omega))
    · obtain ⟨r, rfl⟩ := hk; obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hn
      simp only [show Odd (2 * r + 1) from ⟨r, rfl⟩, hn, ↓reduceIte]
      exact mul_pos (pow_pos (by omega) _) (qBinom_sq_int_pos _ _ _ (by omega))
    · obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hk)
      obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn; simp only [hk, hn, ↓reduceIte]
      exact mul_pos (pow_pos (by omega) _) (qBinom_sq_int_pos _ _ _ (by omega))
    · obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hk)
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hn; simp only [hk, hn, ↓reduceIte]
      exact mul_pos (pow_pos (by omega) _) (qBinom_sq_int_pos _ _ _ (by omega))
  exact_mod_cast hz
end FiniteProductReduction

section AsymptoticCoverage
private theorem zpow_neg_two_lt_one {q : ℝ} (hq : 1 < q) : q ^ (-2 : ℤ) < 1 := by
  rw [zpow_neg, zpow_ofNat, inv_lt_one_iff₀]; exact Or.inr (one_lt_pow₀ hq (by decide))

private theorem prod_one_sub_le_one (s : Finset ℕ) (u : ℕ → ℝ)
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (hu1 : ∀ i ∈ s, u i ≤ 1) : ∏ i ∈ s, (1 - u i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hs1 := ih (fun i hi => hu0 i (mem_insert_of_mem hi))
      (fun i hi => hu1 i (mem_insert_of_mem hi))
    have h0 : 0 ≤ ∏ i ∈ s, (1 - u i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hu1 i (mem_insert_of_mem hi))
    nlinarith [hu0 a (mem_insert_self a s)]

private theorem one_sub_sum_le_prod_one_sub (s : Finset ℕ) (u : ℕ → ℝ)
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (hu1 : ∀ i ∈ s, u i ≤ 1) : 1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 := hu0 a (mem_insert_self a s); have ha1 := hu1 a (mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ u i := fun i hi => hu0 i (mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, u i ≤ 1 := fun i hi => hu1 i (mem_insert_of_mem hi)
    rw [sum_insert ha, prod_insert ha]
    calc 1 - (u a + ∑ i ∈ s, u i) = (1 - u a) * (1 - ∑ i ∈ s, u i) - u a * ∑ i ∈ s, u i := by ring
      _ ≤ (1 - u a) * (1 - ∑ i ∈ s, u i) := sub_le_self _ (mul_nonneg ha0 (sum_nonneg hs0))
      _ ≤ (1 - u a) * ∏ i ∈ s, (1 - u i) :=
        mul_le_mul_of_nonneg_left (ih hs0 hs1) (sub_nonneg.mpr ha1)

private theorem sum_range_two_step_le {q : ℝ} (hq : 1 < q) (a r : ℕ) :
    ∑ j ∈ Finset.range r, q ^ (-((a + 2 * j : ℕ) : ℤ)) ≤ q ^ (-(a : ℤ)) / (1 - q ^ (-2 : ℤ)) := by
  have hx0 : 0 ≤ q ^ (-2 : ℤ) := zpow_nonneg (by linarith) _; have hx1 := zpow_neg_two_lt_one hq
  have hterm : ∀ j : ℕ, q ^ (-((a + 2 * j : ℕ) : ℤ)) = q ^ (-(a : ℤ)) * (q ^ (-2 : ℤ)) ^ j :=
    fun j => by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by linarith)]; congr 1; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]; rw [geom_sum_eq hx1.ne, ← neg_div_neg_eq, neg_sub, neg_sub,
    mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hx1.le)
  have hpow : 0 ≤ (q ^ (-2 : ℤ)) ^ r := pow_nonneg hx0 r
  have hqa : 0 ≤ q ^ (-(a : ℤ)) := zpow_nonneg (by linarith) _; nlinarith

private theorem tendsto_inv_zpow_atTop {q : ℝ} (hq : 1 < q) :
    Tendsto (fun m : ℕ => q ^ (-(m : ℤ))) atTop (𝓝 0) := by
  simp_rw [zpow_neg_natCast_eq_inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith))
    (inv_lt_one_of_one_lt₀ hq)

private def pLCDPref (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) : ℝ :=
  if Odd k then
    if Even n then (1 - (quadraticChar F ((-1 : F) ^ (n / 2)) : ℝ) *
      (Fintype.card F : ℝ) ^ (-((n / 2 : ℕ) : ℤ))) / (1 - (Fintype.card F : ℝ) ^ (-(n : ℤ)))
    else (1 - (Fintype.card F : ℝ) ^ (-(n : ℤ)))⁻¹
  else 1

private def pLCDDenomStart (n k : ℕ) : ℕ :=
  if Even k then if Even n then n - k + 1 else n - k + 2
  else if Even n then n - k + 2 else n - k + 1

private def pLCDDenom (q : ℝ) (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (k / 2), (1 - q ^ (-((pLCDDenomStart n k + 2 * j : ℕ) : ℤ)))

private theorem pLCDDenom_bounds {q : ℝ} (hq : 1 < q) (n k : ℕ) :
    1 - q ^ (-((n - k + 1 : ℕ) : ℤ)) / (1 - q ^ (-2 : ℤ)) ≤ pLCDDenom q n k ∧
      pLCDDenom q n k ≤ 1 := by
  have hs : n - k + 1 ≤ pLCDDenomStart n k := by simp only [pLCDDenomStart]; split_ifs <;> omega
  have hu0 : ∀ j ∈ Finset.range (k / 2), 0 ≤ q ^ (-((pLCDDenomStart n k + 2 * j : ℕ) : ℤ)) :=
    fun j _ => zpow_nonneg (by linarith) _
  have hu1 : ∀ j ∈ Finset.range (k / 2), q ^ (-((pLCDDenomStart n k + 2 * j : ℕ) : ℤ)) ≤ 1 :=
    fun j _ => by rw [zpow_neg, zpow_natCast, inv_le_one_iff₀]; exact Or.inr (one_le_pow₀ hq.le)
  refine ⟨?_, prod_one_sub_le_one _ _ hu0 hu1⟩
  have h1 := one_sub_sum_le_prod_one_sub (Finset.range (k / 2)) _ hu0 hu1
  have h2 := sum_range_two_step_le hq (pLCDDenomStart n k) (k / 2)
  have h3 : q ^ (-(pLCDDenomStart n k : ℤ)) ≤ q ^ (-((n - k + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hq.le hs)
  have h4 := div_le_div_of_nonneg_right h3 (sub_nonneg.mpr (zpow_neg_two_lt_one hq).le)
  change 1 - ∑ x ∈ Finset.range (k / 2), q ^ (-((pLCDDenomStart n k + 2 * x : ℕ) : ℤ)) ≤
    pLCDDenom q n k at h1; linarith

private theorem pLCDDenom_congr {q : ℝ} {n k : ℕ} (r a : ℕ) (hkr : k / 2 = r)
    (hs : pLCDDenomStart n k = a) (f : ℕ → ℕ) (hf : ∀ j, f j = a + 2 * j) :
    (∏ j ∈ Finset.range r, (1 - q ^ (-((f j : ℕ) : ℤ)))) = pLCDDenom q n k := by
  rw [pLCDDenom, hkr, hs]; exact Finset.prod_congr rfl fun j _ => by rw [hf j]

private theorem pLCD_eq_pref_mul_pFixedK_div {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hkn : k < n) :
    pLCD F n k = pLCDPref F n k * pFixedK (Fintype.card F) k / pLCDDenom (Fintype.card F) n k := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hnum_odd : ∀ r : ℕ, (1 - q ^ (-((2 * r + 1 : ℕ) : ℤ))) *
      (∏ j ∈ Finset.range r, (1 - q ^ (-((2 * j + 1 : ℕ) : ℤ)))) = pFixedK q (2 * r + 1) :=
    fun r => by
      rw [pFixedK_eq_prod_range, show (2 * r + 1 + 1) / 2 = r + 1 by omega,
        Finset.prod_range_succ, mul_comm]
  have hnum_even : ∀ r : ℕ, (∏ j ∈ Finset.range r, (1 - q ^ (-((2 * j + 1 : ℕ) : ℤ)))) =
      pFixedK q (2 * r) := fun r => by rw [pFixedK_eq_prod_range, show (2 * r + 1) / 2 = r by omega]
  by_cases hk : Odd k <;> by_cases hn : Even n
  · obtain ⟨r, rfl⟩ := hk; obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
    have h2 := pLCD_odd_even_eq hF (m := m - 1) (r := r) (by omega)
    rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega] at h2
    have hden := pLCDDenom_congr (q := q) (n := 2 * m) (k := 2 * r + 1) r (2 * m - 2 * r + 1)
      (by omega) (by simp [pLCDDenomStart, show ¬ Even (2 * r + 1) from
        Nat.not_even_iff_odd.mpr ⟨r, rfl⟩, show Even (2 * m) from ⟨m, by omega⟩]; omega)
      (fun j => 2 * (m - 1) - 2 * r + 2 * j + 3) (fun j => by omega)
    have hpref : pLCDPref F (2 * m) (2 * r + 1) =
        (1 - (quadraticChar F ((-1 : F) ^ m) : ℝ) * q ^ (-(m : ℤ))) /
          (1 - q ^ (-((2 * m : ℕ) : ℤ))) := by
      simp [pLCDPref, show Odd (2 * r + 1) from ⟨r, rfl⟩, show Even (2 * m) from ⟨m, by omega⟩,
        show 2 * m / 2 = m by omega, q]
    rw [pLCD_even_odd_eq hF (m := m) (r := r) (by omega), h2, Finset.prod_div_distrib, hden, hpref,
      ← hnum_odd]; ring
  · obtain ⟨r, rfl⟩ := hk; obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hn
    have hden := pLCDDenom_congr (q := q) (n := 2 * m + 1) (k := 2 * r + 1) r (2 * m - 2 * r + 1)
      (by omega) (by simp [pLCDDenomStart, show ¬ Even (2 * r + 1) from
        Nat.not_even_iff_odd.mpr ⟨r, rfl⟩, Nat.not_even_iff_odd.mpr ⟨m, rfl⟩])
      (fun j => 2 * m - 2 * r + 2 * j + 1) (fun j => by omega)
    have hpref : pLCDPref F (2 * m + 1) (2 * r + 1) = (1 - q ^ (-((2 * m + 1 : ℕ) : ℤ)))⁻¹ := by
      simp [pLCDPref, show Odd (2 * r + 1) from ⟨r, rfl⟩, Nat.not_even_iff_odd.mpr ⟨m, rfl⟩, q]
    rw [pLCD_odd_odd_eq hF (m := m) (r := r) (by omega), pLCD_even_even_eq hF (m := m) (r := r)
      (by omega), Finset.prod_div_distrib, hden, hpref, ← hnum_odd, div_eq_mul_inv]; ring
  · obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hk)
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
    have hden := pLCDDenom_congr (q := q) (n := 2 * m) (k := 2 * r) r (2 * m - 2 * r + 1)
      (by omega) (by simp [pLCDDenomStart, show Even (2 * r) from ⟨r, by omega⟩,
        show Even (2 * m) from ⟨m, by omega⟩])
      (fun j => 2 * m - 2 * r + 2 * j + 1) (fun j => by omega)
    rw [pLCD_even_even_eq hF (m := m) (r := r) (by omega), Finset.prod_div_distrib, hnum_even, hden,
      show pLCDPref F (2 * m) (2 * r) = 1 by simp [pLCDPref, hk], one_mul]
  · obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hk)
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hn
    have hden := pLCDDenom_congr (q := q) (n := 2 * m + 1) (k := 2 * r) r (2 * m - 2 * r + 3)
      (by omega) (by simp [pLCDDenomStart, show Even (2 * r) from ⟨r, by omega⟩,
        Nat.not_even_iff_odd.mpr ⟨m, rfl⟩]; omega)
      (fun j => 2 * m - 2 * r + 2 * j + 3) (fun j => by omega)
    rw [pLCD_odd_even_eq hF (m := m) (r := r) (by omega), Finset.prod_div_distrib, hnum_even, hden,
      show pLCDPref F (2 * m + 1) (2 * r) = 1 by simp [pLCDPref, hk], one_mul]

private theorem abs_pLCDPref_sub_one_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hn : 2 ≤ n) :
    |pLCDPref F n k - 1| ≤
      2 * ((Fintype.card F : ℝ) ^ (-(n : ℤ)) + (Fintype.card F : ℝ) ^ (-((n / 2 : ℕ) : ℤ))) := by
  set q : ℝ := (Fintype.card F : ℝ); have hq3 : 3 ≤ Fintype.card F :=
    three_le_card_of_ringChar_ne_two hF
  have hqR : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card F)
  have hb0 : 0 ≤ q ^ (-(n : ℤ)) := zpow_nonneg (by linarith) _
  have ha0 : 0 ≤ q ^ (-((n / 2 : ℕ) : ℤ)) := zpow_nonneg (by linarith) _
  have hq2 : (2 : ℝ) ≤ q := by
    change (2 : ℝ) ≤ (Fintype.card F : ℝ); exact_mod_cast (by omega : 2 ≤ Fintype.card F)
  have h2q : (2 : ℝ) ≤ q ^ n := le_trans hq2 (le_self_pow₀ hqR.le (by omega))
  have hb_half : q ^ (-(n : ℤ)) ≤ 1 / 2 := by
    rw [zpow_neg, zpow_natCast, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h2q
  have hne : 1 - q ^ (-(n : ℤ)) ≠ 0 := by linarith
  simp only [pLCDPref]; split_ifs with hk hne_even
  · set s : ℝ := (quadraticChar F ((-1 : F) ^ (n / 2)) : ℝ)
    have hs : |s| ≤ 1 := by
      rcases quadraticChar_dichotomy (pow_ne_zero (n / 2)
        (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))) with h | h <;> simp [s, h]
    rw [show (1 - s * q ^ (-((n / 2 : ℕ) : ℤ))) / (1 - q ^ (-(n : ℤ))) - 1 =
        (q ^ (-(n : ℤ)) - s * q ^ (-((n / 2 : ℕ) : ℤ))) /
          (1 - q ^ (-(n : ℤ))) by field_simp [hne]; ring,
      abs_div, abs_of_pos (by linarith : 0 < 1 - q ^ (-(n : ℤ)))]
    calc |q ^ (-(n : ℤ)) - s * q ^ (-((n / 2 : ℕ) : ℤ))| / (1 - q ^ (-(n : ℤ)))
        ≤ (|q ^ (-(n : ℤ))| + |s * q ^ (-((n / 2 : ℕ) : ℤ))|) / (1 / 2) := by
          gcongr
          · exact abs_sub _ _
          · linarith
      _ ≤ 2 * (q ^ (-(n : ℤ)) + q ^ (-((n / 2 : ℕ) : ℤ))) := by
          rw [abs_of_nonneg hb0, abs_mul, abs_of_nonneg ha0, div_div_eq_mul_div, div_one]
          nlinarith [mul_le_mul_of_nonneg_right hs ha0]
  · rw [show (1 - q ^ (-(n : ℤ)))⁻¹ - 1 = q ^ (-(n : ℤ)) / (1 - q ^ (-(n : ℤ))) by
        field_simp [hne]; ring,
      abs_div, abs_of_nonneg hb0, abs_of_pos (by linarith : 0 < 1 - q ^ (-(n : ℤ)))]
    calc q ^ (-(n : ℤ)) / (1 - q ^ (-(n : ℤ))) ≤ q ^ (-(n : ℤ)) / (1 / 2) := by gcongr; linarith
      _ ≤ 2 * (q ^ (-(n : ℤ)) + q ^ (-((n / 2 : ℕ) : ℤ))) := by linarith
  · rw [sub_self, abs_zero]; positivity

private theorem tendsto_pLCDPref_of_tendsto {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {α : Type*} {l : Filter α} {fn fk : α → ℕ} (hn : Tendsto fn l atTop) :
    Tendsto (fun x => pLCDPref F (fn x) (fk x)) l (𝓝 1) := by
  have hqR := one_lt_card_real hF
  have hn2 : Tendsto (fun x => fn x / 2) l atTop :=
    tendsto_atTop.mpr fun b => by filter_upwards [hn.eventually_ge_atTop (2 * b)] with x hx; omega
  have hbound : Tendsto (fun x => 2 * ((Fintype.card F : ℝ) ^ (-(fn x : ℤ)) +
      (Fintype.card F : ℝ) ^ (-((fn x / 2 : ℕ) : ℤ)))) l (𝓝 0) := by
    simpa only [Function.comp_apply, add_zero, mul_zero] using
      (((tendsto_inv_zpow_atTop hqR).comp hn).add
        ((tendsto_inv_zpow_atTop hqR).comp hn2)).const_mul 2
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [hn.eventually_ge_atTop 2] with x hx
  simpa only [Real.norm_eq_abs] using abs_pLCDPref_sub_one_le hF hx

private theorem tendsto_pLCDDenom_of_tendsto {q : ℝ} (hq : 1 < q) {α : Type*} {l : Filter α}
    {fn fk : α → ℕ} (hsub : Tendsto (fun x => fn x - fk x) l atTop) :
    Tendsto (fun x => pLCDDenom q (fn x) (fk x)) l (𝓝 1) := by
  have hsub1 : Tendsto (fun x => fn x - fk x + 1) l atTop :=
    tendsto_atTop.mpr fun b => by filter_upwards [hsub.eventually_ge_atTop b] with x hx; omega
  have hlow : Tendsto (fun x => 1 - q ^ (-((fn x - fk x + 1 : ℕ) : ℤ)) / (1 - q ^ (-2 : ℤ)))
      l (𝓝 (1 - 0 / (1 - q ^ (-2 : ℤ)))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_inv_zpow_atTop hq).comp hsub1).div_const (1 - q ^ (-2 : ℤ)))
  rw [zero_div, sub_zero] at hlow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (Eventually.of_forall fun x => (pLCDDenom_bounds hq (fn x) (fk x)).1)
    (Eventually.of_forall fun x => (pLCDDenom_bounds hq (fn x) (fk x)).2)

private theorem tendsto_pLCD_of_tendsto {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {α : Type*} {l : Filter α} {fn fk : α → ℕ}
    (hk : Tendsto fk l atTop) (hsub : Tendsto (fun x => fn x - fk x) l atTop) :
    Tendsto (fun x => pLCD F (fn x) (fk x)) l (𝓝 (pInf (Fintype.card F))) := by
  let _ := Classical.decEq F; have hqR := one_lt_card_real hF
  have hn : Tendsto fn l atTop :=
    tendsto_atTop.mpr fun b => by filter_upwards [hsub.eventually_ge_atTop b] with x hx; omega
  have hr : Tendsto (fun x => (fk x + 1) / 2) l atTop :=
    tendsto_atTop.mpr fun b => by filter_upwards [hk.eventually_ge_atTop (2 * b)] with x hx; omega
  have hP : Tendsto (fun x => pFixedK (Fintype.card F) (fk x)) l (𝓝 (pInf (Fintype.card F))) := by
    have hprod := (multipliable_one_sub_odd_inv_pow hqR).tendsto_prod_tprod_nat
    rw [← pInf_eq_tprod_odd hqR] at hprod; simp_rw [pFixedK_eq_prod_range]; exact hprod.comp hr
  have hcomb : Tendsto (fun x => pLCDPref F (fn x) (fk x) * pFixedK (Fintype.card F) (fk x) /
      pLCDDenom (Fintype.card F) (fn x) (fk x)) l (𝓝 (1 * pInf (Fintype.card F) / 1)) :=
    ((tendsto_pLCDPref_of_tendsto hF hn).mul hP).div
      (tendsto_pLCDDenom_of_tendsto hqR hsub) one_ne_zero
  rw [one_mul, div_one] at hcomb; refine hcomb.congr' ?_
  filter_upwards [hsub.eventually_ge_atTop 1] with x hx
  exact (pLCD_eq_pref_mul_pFixedK_div hF (by omega : fk x < fn x)).symm

private theorem comap_min_proj_tendsto :
    Tendsto Prod.snd (Filter.comap (fun p : ℕ × ℕ => min p.2 (p.1 - p.2)) atTop) atTop ∧
    Tendsto (fun p : ℕ × ℕ => p.1 - p.2)
      (Filter.comap (fun p : ℕ × ℕ => min p.2 (p.1 - p.2)) atTop) atTop :=
  ⟨tendsto_atTop.mpr fun M => Filter.mem_comap.mpr ⟨Set.Ici M, Filter.Ici_mem_atTop M,
    fun _ hp => Set.mem_ofPred.mpr ((Set.mem_Ici.mp hp).trans (min_le_left _ _))⟩,
   tendsto_atTop.mpr fun M => Filter.mem_comap.mpr ⟨Set.Ici M, Filter.Ici_mem_atTop M,
    fun _ hp => Set.mem_ofPred.mpr ((Set.mem_Ici.mp hp).trans (min_le_right _ _))⟩⟩

private theorem epsilon_M_of_comap {f : ℕ × ℕ → ℝ} {L : ℝ}
    (h : Tendsto f (Filter.comap (fun p : ℕ × ℕ => min p.2 (p.1 - p.2)) atTop) (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, ∀ n k : ℕ, M ≤ k → M ≤ n - k → |f (n, k) - L| < ε := by
  obtain ⟨s, hs, hsub_s⟩ := Filter.mem_comap.mp (Metric.tendsto_nhds.mp h ε hε)
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hs; exact ⟨M, fun n k h1 h2 => by
    simpa only [Real.dist_eq] using Set.mem_ofPred.mp (hsub_s (hM (min k (n - k)) (le_min h1 h2)))⟩

/-- Asymptotic LCD coverage in explicit `ε-M` form: as `min k (n - k) → ∞`,
`pLCD F n k → P_∞(|F|)`. -/
theorem abs_pLCD_sub_pInf_lt {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ n k : ℕ, M ≤ k → M ≤ n - k → |pLCD F n k - pInf (Fintype.card F)| < ε :=
  epsilon_M_of_comap
    (tendsto_pLCD_of_tendsto hF comap_min_proj_tendsto.1 comap_min_proj_tendsto.2) hε

/-- **Asymptotic LCD coverage**: as `min k (n - k) → ∞` with `k ≤ n`,
`pLCD F n k → P_∞(|F|)`. -/
theorem tendsto_pLCD_atTop_min {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    Tendsto (fun p : ℕ × ℕ => pLCD F p.1 p.2)
      (Filter.comap (fun p : ℕ × ℕ => min p.2 (p.1 - p.2)) Filter.atTop ⊓
        Filter.principal {p : ℕ × ℕ | p.2 ≤ p.1}) (𝓝 (pInf (Fintype.card F))) :=
  tendsto_pLCD_of_tendsto hF (comap_min_proj_tendsto.1.mono_left inf_le_left)
    (comap_min_proj_tendsto.2.mono_left inf_le_left)

private def giFactor1 (F : Type*) [Field F] [Fintype F] (n : ℕ) : ℝ :=
  ((isotropicNonzeroSumCount F n / (Fintype.card F - 1) : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ (n - 2)

private def giFactor2 (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) (γ : F) : ℝ :=
  (typeLCDCount F (n - 2) (k - 1) γ (quadraticChar F (-1 : F)) : ℝ) /
    (lcdCount F (n - 2) (k - 1) : ℝ)

private def giFactor4 (q n k : ℕ) : ℝ :=
  (q : ℝ) ^ (n - 2) * (numCodes q (n - 2) (k - 1) : ℝ) / (numCodes q n k : ℝ)

private theorem pGI_eq_pLCD_add_factors {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {γ : F} (hγ : ¬ IsSquare γ) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    pGI F n k = pLCD F n k + giFactor1 F n * giFactor2 F n k γ * pLCD F (n - 2) (k - 1) *
      giFactor4 (Fintype.card F) n k := by
  have henum : (giReducibleCount F n k : ℝ) = (lcdCount F n k : ℝ) +
      ((isotropicNonzeroSumCount F n / (Fintype.card F - 1) : ℕ) : ℝ) *
        (typeLCDCount F (n - 2) (k - 1) γ (quadraticChar F (-1 : F)) : ℝ) := by
    exact_mod_cast giReducibleCount_eq (n := n) hF hk1 hγ
  have hposL : (0 : ℝ) < (lcdCount F (n - 2) (k - 1) : ℝ) :=
    by exact_mod_cast lcdCount_pos_of_le hF (by omega : k - 1 ≤ n - 2)
  have hposG1 : (0 : ℝ) < (numCodes (Fintype.card F) (n - 2) (k - 1) : ℝ) := by
    rw [numCodes_def]; exact_mod_cast Nat.qBinom_pos (Fintype.card F) (by omega : k - 1 ≤ n - 2)
  have hposG2 : (0 : ℝ) < (numCodes (Fintype.card F) n k : ℝ) := by
    rw [numCodes_def]; exact_mod_cast Nat.qBinom_pos (Fintype.card F) (Nat.le_of_lt hkn)
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := by positivity
  rw [pGI_def, pLCD_def, henum, add_div]; congr 1
  simp only [giFactor1, giFactor2, giFactor4, pLCD_def]; field_simp [hq0, hposL.ne', hposG1.ne',
    hposG2.ne']

private theorem abs_giFactor1_sub_one_le {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {n : ℕ} (hn : 4 ≤ n) :
    |giFactor1 F n - 1| ≤ (Fintype.card F : ℝ) ^ (-((n / 2 - 1 : ℕ) : ℤ)) := by
  classical
  set q : ℕ := Fintype.card F; have hq3 : 3 ≤ q := three_le_card_of_ringChar_ne_two hF
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hdiv : ((isotropicNonzeroSumCount F n / (q - 1) : ℕ) : ℤ) * ((q : ℤ) - 1) =
      (isotropicNonzeroSumCount F n : ℤ) := by
    have h1 := congrArg (Nat.cast (R := ℤ)) (Nat.div_mul_cancel (dvd_isotropicNonzeroSumCount F n))
    rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at h1
  have hK := isotropicNonzeroSumCount_eq hF (by omega : 2 ≤ n); rw [← hdiv] at hK
  have hqsub : (q : ℤ) - 1 ≠ 0 := by omega
  rw [giFactor1]
  by_cases hdvd : ringChar F ∣ n
  · simp only [hdvd, ↓reduceIte] at hK
    have hk := congrArg (Int.cast (R := ℝ)) (mul_right_cancel₀ hqsub (by linarith :
      ((isotropicNonzeroSumCount F n / (q - 1) : ℕ) : ℤ) * ((q : ℤ) - 1) =
        (q : ℤ) ^ (n - 2) * ((q : ℤ) - 1)))
    rw [Int.cast_natCast, Int.cast_pow, Int.cast_natCast] at hk
    rw [hk, div_self (pow_ne_zero _ hq0), sub_self, abs_zero]; exact zpow_nonneg hq_nn _
  · by_cases he : Even n
    · simp only [hdvd, he, ↓reduceIte] at hK
      set s : ℤ := quadraticChar F ((-1 : F) ^ (n / 2))
      have hk := congrArg (Int.cast (R := ℝ)) (mul_right_cancel₀ hqsub (by linear_combination hK :
        ((isotropicNonzeroSumCount F n / (q - 1) : ℕ) : ℤ) * ((q : ℤ) - 1) =
          ((q : ℤ) ^ (n - 2) + s * (q : ℤ) ^ (n / 2 - 1)) * ((q : ℤ) - 1)))
      rw [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_pow,
        Int.cast_natCast] at hk
      have hpow : (q : ℝ) ^ (n / 2 - 1) * (q : ℝ) ^ (n / 2 - 1) = (q : ℝ) ^ (n - 2) := by
        rw [← pow_add]; congr 1; obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he; omega
      have hdiff : ((q : ℝ) ^ (n - 2) + (s : ℝ) * (q : ℝ) ^ (n / 2 - 1)) / (q : ℝ) ^ (n - 2) - 1 =
          (s : ℝ) * (q : ℝ) ^ (-((n / 2 - 1 : ℕ) : ℤ)) := by
        rw [div_sub_one (pow_ne_zero _ hq0), zpow_neg, zpow_natCast, ← one_div, mul_one_div,
          div_eq_div_iff (pow_ne_zero _ hq0) (pow_ne_zero _ hq0)]; linear_combination (s : ℝ) * hpow
      have hs1 : |(s : ℝ)| ≤ 1 := by
        rcases quadraticChar_dichotomy (pow_ne_zero (n / 2)
          (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))) with h | h <;> simp [s, h]
      rw [hk, hdiff, abs_mul, abs_of_nonneg (zpow_nonneg hq_nn _)]
      exact mul_le_of_le_one_left (zpow_nonneg hq_nn _) hs1
    · simp only [hdvd, he, ↓reduceIte] at hK
      set s : ℤ := quadraticChar F ((-1 : F) ^ ((n - 1) / 2) * (n : F))
      have hk := congrArg (Int.cast (R := ℝ)) (mul_right_cancel₀ hqsub (by linear_combination hK :
        ((isotropicNonzeroSumCount F n / (q - 1) : ℕ) : ℤ) * ((q : ℤ) - 1) =
          ((q : ℤ) ^ (n - 2) - s * (q : ℤ) ^ ((n - 3) / 2)) * ((q : ℤ) - 1)))
      rw [Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_pow,
        Int.cast_natCast] at hk
      have hpow : (q : ℝ) ^ ((n - 3) / 2) * (q : ℝ) ^ ((n - 1) / 2) = (q : ℝ) ^ (n - 2) := by
        rw [← pow_add]; congr 1; obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he; omega
      have hdiff : ((q : ℝ) ^ (n - 2) - (s : ℝ) * (q : ℝ) ^ ((n - 3) / 2)) / (q : ℝ) ^ (n - 2) - 1 =
          -(s : ℝ) * (q : ℝ) ^ (-(((n - 1) / 2 : ℕ) : ℤ)) := by
        rw [div_sub_one (pow_ne_zero _ hq0), zpow_neg, zpow_natCast, ← one_div, mul_one_div,
          div_eq_div_iff (pow_ne_zero _ hq0) (pow_ne_zero _ hq0)]
        linear_combination -(s : ℝ) * hpow
      have hne_n : (n : F) ≠ 0 := by
        have : CharP F (ringChar F) := ringChar.charP F
        exact mt (CharP.cast_eq_zero_iff F (ringChar F) n).mp hdvd
      have hs1 : |(s : ℝ)| ≤ 1 := by
        rcases quadraticChar_dichotomy (mul_ne_zero (pow_ne_zero ((n - 1) / 2)
          (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))) hne_n) with h | h <;> simp [s, h]
      have hle : (q : ℝ) ^ (-(((n - 1) / 2 : ℕ) : ℤ)) ≤ (q : ℝ) ^ (-((n / 2 - 1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hqR.le (by omega))
      rw [hk, hdiff, abs_mul, abs_neg, abs_of_nonneg (zpow_nonneg hq_nn _)]
      exact (mul_le_of_le_one_left (zpow_nonneg hq_nn _) hs1).trans hle

private theorem abs_giFactor2_sub_one_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {γ : F} (hγ : ¬ IsSquare γ) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hn : 4 ≤ n) :
    |giFactor2 F n k γ - 1| ≤ 4 * (Fintype.card F : ℝ) ^ (-(((n - 2) / 2 : ℕ) : ℤ)) := by
  set q : ℕ := Fintype.card F; have hq3 : 3 ≤ q := three_le_card_of_ringChar_ne_two hF
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hchi : quadraticChar F (-1 : F) = 1 ∨ quadraticChar F (-1 : F) = -1 :=
    quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
  have htype := typeLCDCount_eq_of_le hF (by omega : k - 1 ≤ n - 2) hγ hchi
  have hlcd := lcdCount_odd_eq hF (n := n - 2) (k := k - 1) (by omega); rw [giFactor2]
  by_cases hcond : Odd (k - 1) ∧ Even (n - 2)
  · simp only [hcond, and_self, ↓reduceIte] at htype hlcd
    have hqb_pos : (0 : ℝ) < qBinom ((q : ℝ) ^ 2) ((n - 2) / 2 - 1) ((k - 1 - 1) / 2) := by
      rw [← Nat.cast_pow, ← cast_qBinom_real]; exact_mod_cast Nat.qBinom_pos (q ^ 2) (by
        obtain ⟨a, ha⟩ := hcond.1; obtain ⟨b, hb⟩ := even_iff_two_dvd.mp hcond.2; omega)
    have htR : (typeLCDCount F (n - 2) (k - 1) γ (quadraticChar F (-1 : F)) : ℝ) =
        (q : ℝ) ^ (((k - 1) * (n - 2 - (k - 1)) - 1) / 2) * ((q : ℝ) ^ ((n - 2) / 2) -
          (quadraticChar F (-1 : F) : ℝ) * (quadraticChar F ((-1 : F) ^ ((n - 2) / 2)) : ℝ)) *
          qBinom ((q : ℝ) ^ 2) ((n - 2) / 2 - 1) ((k - 1 - 1) / 2) := by
      have h1 := congrArg (Int.cast (R := ℝ)) htype
      rw [Int.cast_natCast] at h1; rw [h1]; push_cast; rw [intCast_qBinom_sq]
    have hlR : (lcdCount F (n - 2) (k - 1) : ℝ) =
      (q : ℝ) ^ (((k - 1) * (n - 2 - (k - 1)) - 1) / 2) *
        ((q : ℝ) ^ ((n - 2) / 2) - (quadraticChar F ((-1 : F) ^ ((n - 2) / 2)) : ℝ)) *
        qBinom ((q : ℝ) ^ 2) ((n - 2) / 2 - 1) ((k - 1 - 1) / 2) := by
      have h1 := congrArg (Int.cast (R := ℝ)) hlcd
      rw [Int.cast_natCast] at h1; rw [h1]; push_cast; rw [intCast_qBinom_sq]
    set A : ℝ := (q : ℝ) ^ ((n - 2) / 2); set εc : ℝ := (quadraticChar F (-1 : F) : ℝ)
    set sc : ℝ := (quadraticChar F ((-1 : F) ^ ((n - 2) / 2)) : ℝ)
    have hA : 3 ≤ A := le_trans (by exact_mod_cast hq3) (le_self_pow₀ hqR.le (by omega))
    have hsc : |sc| ≤ 1 := by
      rcases quadraticChar_dichotomy (pow_ne_zero ((n - 2) / 2)
        (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))) with h | h <;> simp [sc, h]
    have hεc : |εc| ≤ 1 := by rcases hchi with h | h <;> simp [εc, h]
    have hden_pos : A / 2 ≤ A - sc := by linarith [le_trans (le_abs_self sc) hsc]
    have hden_ne : A - sc ≠ 0 := by linarith
    have hqp_ne : (q : ℝ) ^ (((k - 1) * (n - 2 - (k - 1)) - 1) / 2) ≠ 0 :=
      pow_ne_zero _ (by linarith)
    rw [htR, hlR, mul_div_mul_right _ _ hqb_pos.ne', mul_div_mul_left _ _ hqp_ne]
    rw [show (A - εc * sc) / (A - sc) - 1 = (1 - εc) * sc / (A - sc) by field_simp [hden_ne]; ring,
      abs_div, abs_of_pos (by linarith : 0 < A - sc)]
    have hnum : |(1 - εc) * sc| ≤ 2 := by
      rw [abs_mul]; calc |1 - εc| * |sc| ≤ (|1| + |εc|) * 1 := by gcongr; exact abs_sub _ _
        _ ≤ 2 := by norm_num; linarith
    calc |(1 - εc) * sc| / (A - sc) ≤ 2 / (A / 2) := by gcongr
      _ = 4 * (q : ℝ) ^ (-(((n - 2) / 2 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_natCast, div_div_eq_mul_div, ← div_eq_mul_inv]; ring
  · simp only [hcond, ↓reduceIte] at htype
    have hpos : (lcdCount F (n - 2) (k - 1) : ℝ) ≠ 0 :=
      by exact_mod_cast (lcdCount_pos_of_le hF (by omega : k - 1 ≤ n - 2)).ne'
    have heq : (typeLCDCount F (n - 2) (k - 1) γ (quadraticChar F (-1 : F)) : ℝ) =
        (lcdCount F (n - 2) (k - 1) : ℝ) := by exact_mod_cast htype
    rw [heq, div_self hpos, sub_self,
      abs_zero]; exact mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _)

private theorem giFactor4_eq {q n k : ℕ} (hq : 2 ≤ q) (hk1 : 1 ≤ k) (hkn : k < n) (hn2 : 2 ≤ n) :
    giFactor4 q n k = ((1 - (q : ℝ) ^ (-(k : ℤ))) / (q : ℝ)) *
      (1 - (q : ℝ) ^ (-((n - k : ℕ) : ℤ))) /
        ((1 - (q : ℝ) ^ (-(n : ℤ))) * (1 - (q : ℝ) ^ (-((n - 1 : ℕ) : ℤ)))) := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  rw [giFactor4, mul_div_assoc, qBinom_sub_two_sub_one_div_qBinom hq hk1 hkn hn2,
    one_sub_zpow_eq_div hq0 k, one_sub_zpow_eq_div hq0 (n - k),
    one_sub_zpow_eq_div hq0 n, one_sub_zpow_eq_div hq0 (n - 1)]
  have h1 : (q : ℝ) ^ n - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hqR (by omega))).ne'
  have h2 : (q : ℝ) ^ (n - 1) - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hqR (by omega))).ne'
  have hpow : (q : ℝ) ^ k * (q : ℝ) ^ (n - k) = (q : ℝ) ^ n := by rw [← pow_add]; congr 1; omega
  have hpow2 : (q : ℝ) ^ (n - 2) * (q : ℝ) = (q : ℝ) ^ (n - 1) := by rw [← pow_succ]; congr 1; omega
  field_simp [hq0, h1, h2]
  calc (q : ℝ) ^ (n - 2) * (q : ℝ) ^ k * ((q : ℝ) ^ k - 1) * (q : ℝ) ^ (n - k) * ((q : ℝ) ^ (n -
    k) - 1) * q
      = ((q : ℝ) ^ (n - 2) * q) * ((q : ℝ) ^ k * (q : ℝ) ^ (n - k)) * ((q : ℝ) ^ k - 1) *
          ((q : ℝ) ^ (n - k) - 1) := by ring
    _ = ((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - k) - 1) * (q : ℝ) ^ n * (q : ℝ) ^ (n - 1) := by
          rw [hpow, hpow2]; ring

private theorem tendsto_giFactor1 {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {α : Type*} {l : Filter α} {fn : α → ℕ} (hn : Tendsto fn l atTop) :
    Tendsto (fun x => giFactor1 F (fn x)) l (𝓝 1) := by
  have hqR := one_lt_card_real hF
  have hsub : Tendsto (fun x => fn x / 2 - 1) l atTop := tendsto_atTop.mpr fun b => by
    filter_upwards [hn.eventually_ge_atTop (2 * b + 2)] with x hx; omega
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_inv_zpow_atTop hqR).comp hsub)
  filter_upwards [hn.eventually_ge_atTop 4] with x hx; exact abs_giFactor1_sub_one_le hF hx

private theorem tendsto_giFactor2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {γ : F} (hγ : ¬ IsSquare γ) {α : Type*} {l : Filter α} {fn fk : α → ℕ}
    (hn : Tendsto fn l atTop) (hk1 : ∀ᶠ x in l, 1 ≤ fk x) (hkn : ∀ᶠ x in l, fk x < fn x) :
    Tendsto (fun x => giFactor2 F (fn x) (fk x) γ) l (𝓝 1) := by
  have hqR := one_lt_card_real hF
  have hsub : Tendsto (fun x => (fn x - 2) / 2) l atTop := tendsto_atTop.mpr fun b => by
    filter_upwards [hn.eventually_ge_atTop (2 * b + 2)] with x hx; omega
  have hbound : Tendsto (fun x => 4 * (Fintype.card F : ℝ) ^ (-(((fn x - 2) / 2 : ℕ) : ℤ)))
      l (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_inv_zpow_atTop hqR).comp hsub).const_mul 4
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [hn.eventually_ge_atTop 4, hk1, hkn] with x hx4 h1 hlt
  exact abs_giFactor2_sub_one_le hF hγ h1 hlt hx4

private theorem tendsto_giFactor4 {q : ℕ} (hq : 2 ≤ q) {α : Type*} {l : Filter α}
    {fn fk : α → ℕ} {c : ℝ} (hfk : Tendsto (fun x => (q : ℝ) ^ (-(fk x : ℤ))) l (𝓝 c))
    (hn : Tendsto fn l atTop) (hsub : Tendsto (fun x => fn x - fk x) l atTop)
    (hk1 : ∀ᶠ x in l, 1 ≤ fk x) :
    Tendsto (fun x => giFactor4 q (fn x) (fk x)) l (𝓝 ((1 - c) / (q : ℝ))) := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hn1 : Tendsto (fun x => fn x - 1) l atTop :=
    tendsto_atTop.mpr fun b => by filter_upwards [hn.eventually_ge_atTop (b + 1)] with x hx; omega
  have hden0 : ((1 - (0 : ℝ)) * (1 - 0)) ≠ 0 := by norm_num
  have hlim : Tendsto (fun x => ((1 - (q : ℝ) ^ (-(fk x : ℤ))) / (q : ℝ)) *
      (1 - (q : ℝ) ^ (-((fn x - fk x : ℕ) : ℤ))) /
        ((1 - (q : ℝ) ^ (-(fn x : ℤ))) * (1 - (q : ℝ) ^ (-((fn x - 1 : ℕ) : ℤ)))))
      l (𝓝 (((1 - c) / (q : ℝ)) * (1 - 0) / ((1 - 0) * (1 - 0)))) :=
    ((((tendsto_const_nhds.sub hfk).div_const _).mul
      (tendsto_const_nhds.sub ((tendsto_inv_zpow_atTop hqR).comp hsub)))).div
      ((tendsto_const_nhds.sub ((tendsto_inv_zpow_atTop hqR).comp hn)).mul
        (tendsto_const_nhds.sub ((tendsto_inv_zpow_atTop hqR).comp hn1))) hden0
  simp only [sub_zero, mul_one, div_one] at hlim; refine hlim.congr' ?_
  filter_upwards [hk1, hsub.eventually_ge_atTop 1, hn.eventually_ge_atTop 2] with x hx1 hxs hx2
  exact (giFactor4_eq hq hx1 (by omega) hx2).symm

private theorem tendsto_pGI_of_tendsto {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {α : Type*} {l : Filter α} {fn fk : α → ℕ}
    (hk : Tendsto fk l atTop) (hsub : Tendsto (fun x => fn x - fk x) l atTop) :
    Tendsto (fun x => pGI F (fn x) (fk x)) l
      (𝓝 ((1 + (Fintype.card F : ℝ)⁻¹) * pInf (Fintype.card F))) := by
  let _ := Classical.decEq F; obtain ⟨γ, hγ⟩ := exists_nonsquare_unit hF
  set q : ℕ := Fintype.card F; have hq3 : 3 ≤ q := three_le_card_of_ringChar_ne_two hF
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hn : Tendsto fn l atTop :=
    tendsto_atTop.mpr fun b => by filter_upwards [hsub.eventually_ge_atTop b] with x hx; omega
  have hk_sh : Tendsto (fun x => fk x - 1) l atTop :=
    tendsto_atTop.mpr fun b => by filter_upwards [hk.eventually_ge_atTop (b + 1)] with x hx; omega
  have hsub_sh : Tendsto (fun x => (fn x - 2) - (fk x - 1)) l atTop := tendsto_atTop.mpr fun b => by
    filter_upwards [hk.eventually_ge_atTop 1, hsub.eventually_ge_atTop (b + 1)] with x hx1 hxs
    omega
  have hf4 := tendsto_giFactor4 (q := q) (by omega) ((tendsto_inv_zpow_atTop hqR).comp hk) hn hsub
    (hk.eventually_ge_atTop 1)
  have hcomb := (tendsto_pLCD_of_tendsto hF hk hsub).add
    ((((tendsto_giFactor1 hF hn).mul (tendsto_giFactor2 hF hγ hn (hk.eventually_ge_atTop 1)
      (by filter_upwards [hsub.eventually_ge_atTop 1] with x hx; omega))).mul
      (tendsto_pLCD_of_tendsto hF hk_sh hsub_sh)).mul hf4)
  rw [show pInf (q : ℝ) + 1 * 1 * pInf (q : ℝ) * ((1 - 0) / (q : ℝ)) =
      (1 + (q : ℝ)⁻¹) * pInf (q : ℝ) by rw [sub_zero, one_div]; ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hk.eventually_ge_atTop 1, hsub.eventually_ge_atTop 1] with x hx1 hxs
  exact (pGI_eq_pLCD_add_factors hF hγ hx1 (by omega)).symm

/-- Asymptotic GI coverage in explicit `ε-M` form. -/
theorem abs_pGI_sub_lt {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ n k : ℕ, M ≤ k → M ≤ n - k →
      |pGI F n k - (1 + (Fintype.card F : ℝ)⁻¹) * pInf (Fintype.card F)| < ε :=
  epsilon_M_of_comap
    (tendsto_pGI_of_tendsto hF comap_min_proj_tendsto.1 comap_min_proj_tendsto.2) hε

/-- **Asymptotic GI coverage**: for odd `q`, as `k → ∞` and
`n - k → ∞`, `pGI F n k → (1 + q⁻¹) * P_∞(q)`. -/
theorem tendsto_pGI_coverage {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    Tendsto (fun p : ℕ × ℕ => pGI F p.1 p.2)
      (Filter.comap Prod.snd Filter.atTop ⊓ Filter.comap (fun p : ℕ × ℕ => p.1 - p.2) Filter.atTop)
      (𝓝 ((1 + (Fintype.card F : ℝ)⁻¹) * pInf (Fintype.card F))) :=
  tendsto_pGI_of_tendsto hF (tendsto_comap.mono_left inf_le_left)
    (tendsto_comap.mono_left inf_le_right)

/-- Shifted-product form of `tendsto_pGI_coverage`:
`pGI F n k → ∏_{i ≥ 2} (1 + q^{-i})^{-1}`. -/
theorem tendsto_pGI_coverage' {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    Tendsto (fun p : ℕ × ℕ => pGI F p.1 p.2)
      (Filter.comap Prod.snd Filter.atTop ⊓ Filter.comap (fun p : ℕ × ℕ => p.1 - p.2) Filter.atTop)
      (𝓝 (∏' i : ℕ, (1 + (Fintype.card F : ℝ) ^ (-((i + 2 : ℕ) : ℤ)))⁻¹)) := by
  rw [← one_add_inv_mul_pInf_eq (one_lt_card_real hF)]; exact tendsto_pGI_coverage hF
end AsymptoticCoverage

section FixedDimension
/-- **Fixed-dimension LCD limit**: `pLCD F n k → P_k(|F|)` as `n → ∞`. -/
theorem tendsto_pLCD_fixed_dim {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) (k : ℕ) :
    Tendsto (fun n : ℕ => pLCD F n k) atTop (𝓝 (pFixedK (Fintype.card F) k)) := by
  let _ := Classical.decEq F; have hqR := one_lt_card_real hF
  have hsub : Tendsto (fun n : ℕ => n - k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + k, fun n hn => by omega⟩
  have hcomb : Tendsto (fun n : ℕ => pLCDPref F n k * pFixedK (Fintype.card F) k /
      pLCDDenom (Fintype.card F) n k) atTop (𝓝 (1 * pFixedK (Fintype.card F) k / 1)) :=
    ((tendsto_pLCDPref_of_tendsto hF tendsto_id).mul tendsto_const_nhds).div
      (tendsto_pLCDDenom_of_tendsto hqR hsub) one_ne_zero
  rw [one_mul, div_one] at hcomb; refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  exact (pLCD_eq_pref_mul_pFixedK_div hF (by omega)).symm

/-- **Fixed-dimension GI limit**: for fixed `1 ≤ k`,
`pGI F n k → P_k(|F|) + ((1 - |F|^{-k}) / |F|) * P_{k-1}(|F|)` as `n → ∞`. -/
theorem tendsto_pGI_fixed_dim {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => pGI F n k) atTop (𝓝 (pFixedK (Fintype.card F) k +
        ((1 - (Fintype.card F : ℝ) ^ (-(k : ℤ))) / (Fintype.card F : ℝ)) *
          pFixedK (Fintype.card F) (k - 1))) := by
  let _ := Classical.decEq F; obtain ⟨γ, hγ⟩ := exists_nonsquare_unit hF
  set q : ℕ := Fintype.card F; have hq3 : 3 ≤ q := three_le_card_of_ringChar_ne_two hF
  have hn2 : Tendsto (fun n : ℕ => n - 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + 2, fun n hn => by omega⟩
  have hnk : Tendsto (fun n : ℕ => n - k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + k, fun n hn => by omega⟩
  have hf4 := tendsto_giFactor4 (q := q) (by omega) tendsto_const_nhds tendsto_id hnk
    (Eventually.of_forall fun _ => hk)
  have hcomb := (tendsto_pLCD_fixed_dim hF k).add ((((tendsto_giFactor1 hF tendsto_id).mul
    (tendsto_giFactor2 hF hγ tendsto_id (Eventually.of_forall fun _ => hk)
      (eventually_ge_atTop (k + 1)))).mul ((tendsto_pLCD_fixed_dim hF (k - 1)).comp hn2)).mul hf4)
  rw [show pFixedK (q : ℝ) k + 1 * 1 * pFixedK (q : ℝ) (k - 1) *
      ((1 - (q : ℝ) ^ (-(k : ℤ))) / (q : ℝ)) = pFixedK (q : ℝ) k +
      ((1 - (q : ℝ) ^ (-(k : ℤ))) / (q : ℝ)) * pFixedK (q : ℝ) (k - 1) by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  exact (pGI_eq_pLCD_add_factors hF hγ hk (by omega)).symm

/-- Fixed-dimension coverage ratio limit when `k` is odd. -/
theorem tendsto_pGI_div_pLCD_fixed_dim_odd {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {k : ℕ} (hk : Odd k) :
    Tendsto (fun n : ℕ => pGI F n k / pLCD F n k) atTop (𝓝 (1 + (Fintype.card F : ℝ)⁻¹)) := by
  have hk1 : 1 ≤ k := by obtain ⟨r, rfl⟩ := hk; omega
  have hqR := one_lt_card_real hF
  have hpos : pFixedK (Fintype.card F) k ≠ 0 := (pFixedK_pos hqR k).ne'
  have hdiv := (tendsto_pGI_fixed_dim hF hk1).div (tendsto_pLCD_fixed_dim hF k) hpos
  have hfactor : 1 - (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≠ 0 := one_sub_zpow_ne_zero hqR hk1
  have hpos1 : pFixedK (Fintype.card F) (k - 1) ≠ 0 := (pFixedK_pos hqR (k - 1)).ne'
  have hlim : (pFixedK (Fintype.card F) k +
      ((1 - (Fintype.card F : ℝ) ^ (-(k : ℤ))) / (Fintype.card F : ℝ)) *
        pFixedK (Fintype.card F) (k - 1)) / pFixedK (Fintype.card F) k =
      1 + (Fintype.card F : ℝ)⁻¹ := by
    rw [pFixedK_eq_mul_pred_of_odd _ hk]
    field_simp [hfactor, hpos1, (by linarith : (Fintype.card F : ℝ) ≠ 0)]
  rwa [hlim] at hdiv

/-- Fixed-dimension coverage ratio limit when `k` is even (`1 ≤ k`). -/
theorem tendsto_pGI_div_pLCD_fixed_dim_even {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {k : ℕ} (hk1 : 1 ≤ k) (hk : Even k) :
    Tendsto (fun n : ℕ => pGI F n k / pLCD F n k) atTop
      (𝓝 (1 + (1 - (Fintype.card F : ℝ) ^ (-(k : ℤ))) / (Fintype.card F : ℝ))) := by
  have hqR := one_lt_card_real hF
  have hpos : pFixedK (Fintype.card F) k ≠ 0 := (pFixedK_pos hqR k).ne'
  have hdiv := (tendsto_pGI_fixed_dim hF hk1).div (tendsto_pLCD_fixed_dim hF k) hpos
  have hlim : (pFixedK (Fintype.card F) k +
      ((1 - (Fintype.card F : ℝ) ^ (-(k : ℤ))) / (Fintype.card F : ℝ)) *
        pFixedK (Fintype.card F) (k - 1)) / pFixedK (Fintype.card F) k =
      1 + (1 - (Fintype.card F : ℝ) ^ (-(k : ℤ))) / (Fintype.card F : ℝ) := by
    rw [← pFixedK_eq_pred_of_even _ hk]; field_simp [hpos, (by linarith : (Fintype.card F : ℝ) ≠ 0)]
  rwa [hlim] at hdiv

/-- Bundled fixed-dimension coverage ratio limit for all `1 ≤ k`. -/
theorem tendsto_pGI_div_pLCD_fixed_dim {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {k : ℕ} (hk1 : 1 ≤ k) :
    Tendsto (fun n : ℕ => pGI F n k / pLCD F n k) atTop (𝓝 (if Odd k then 1 + (Fintype.card F : ℝ)⁻¹
      else 1 + (1 - (Fintype.card F : ℝ) ^ (-(k : ℤ))) / (Fintype.card F : ℝ))) := by
  by_cases hk : Odd k
  · simp only [hk, ↓reduceIte]; exact tendsto_pGI_div_pLCD_fixed_dim_odd hF hk
  · simp only [hk, ↓reduceIte]
    exact tendsto_pGI_div_pLCD_fixed_dim_even hF hk1 (Nat.not_odd_iff_even.mp hk)
end FixedDimension

section TableOne
private def qBinomLin (q n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (qBinomLin q n k * (q ^ (n - k) - 1)) / (q ^ (k + 1) - 1)

private theorem qBinom_eq_qBinomLin {q : ℕ} (hq : 2 ≤ q) (n k : ℕ) :
    qBinom q n k = qBinomLin q n k := by
  induction k with
  | zero => simp [qBinomLin]
  | succ k ih =>
    have hpos : 0 < q ^ (k + 1) - 1 := by
      have : 1 < q ^ (k + 1) := one_lt_pow₀ (by omega : 1 < q) (by omega); omega
    have h := qBinom_mul_pow_sub_one q n k; rw [ih] at h
    exact (Nat.div_eq_of_eq_mul_left hpos h.symm).symm

private def chiNegOne (p : ℕ) : ℤ := if p % 4 = 1 then 1 else -1

private def lcdFormulaEven (p n k : ℕ) : ℤ :=
  if k % 2 = 1 then (p : ℤ) ^ ((k * (n - k) - 1) / 2) *
    ((p : ℤ) ^ (n / 2) - (chiNegOne p) ^ (n / 2)) *
    (qBinomLin (p ^ 2) (n / 2 - 1) ((k - 1) / 2) : ℤ)
  else (p : ℤ) ^ ((k * (n - k)) / 2) * (qBinomLin (p ^ 2) (n / 2) (k / 2) : ℤ)

private def kDivFormulaEven (p n : ℕ) : ℤ :=
  if n % p = 0 then (p : ℤ) ^ (n - 2)
  else (p : ℤ) ^ (n - 2) + (chiNegOne p) ^ (n / 2) * (p : ℤ) ^ (n / 2 - 1)

private def typeLCDNegFormula (p m r : ℕ) : ℤ :=
  if r % 2 = 1 ∧ m % 2 = 0 then (p : ℤ) ^ ((r * (m - r) - 1) / 2) *
    ((p : ℤ) ^ (m / 2) - chiNegOne p * (chiNegOne p) ^ (m / 2)) *
    (qBinomLin (p ^ 2) (m / 2 - 1) ((r - 1) / 2) : ℤ)
  else if r % 2 = 1 then
    (p : ℤ) ^ (((r + 1) * (m - r)) / 2) * (qBinomLin (p ^ 2) ((m - 1) / 2) ((r - 1) / 2) : ℤ)
  else if m % 2 = 0 then (p : ℤ) ^ ((r * (m - r)) / 2) * (qBinomLin (p ^ 2) (m / 2) (r / 2) : ℤ)
  else (p : ℤ) ^ ((r * (m - r + 1)) / 2) * (qBinomLin (p ^ 2) ((m - 1) / 2) (r / 2) : ℤ)

private def giFormulaEven (p n k : ℕ) : ℤ :=
  lcdFormulaEven p n k + kDivFormulaEven p n * typeLCDNegFormula p (n - 2) (k - 1)

private theorem quadraticChar_zmod_neg_one {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    quadraticChar (ZMod p) (-1 : ZMod p) = chiNegOne p := by
  have hp : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp2; rw [chiNegOne]
  by_cases h1 : p % 4 = 1
  · simp only [h1, ↓reduceIte]
    exact quadraticChar_neg_one_of_card_mod_four_eq_one (by rw [ZMod.card]; exact h1)
  · simp only [h1, ↓reduceIte]
    exact quadraticChar_neg_one_of_card_mod_four_eq_three (by rw [ZMod.card]; omega)

private theorem lcdCount_zmod_even_eq (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    {n k : ℕ} (hkn : k ≤ n) (hn : Even n) : (lcdCount (ZMod p) n k : ℤ) = lcdFormulaEven p n k := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hp2_le : 2 ≤ p ^ 2 := by nlinarith [Fact.out (p := Nat.Prime p) |>.two_le]
  rw [lcdCount_odd_eq hchar hkn, ZMod.card, lcdFormulaEven]; by_cases hk : Odd k
  · simp only [hk, hn, Nat.odd_iff.mp hk, ↓reduceIte, map_pow, quadraticChar_zmod_neg_one hp2,
      ← Nat.cast_pow, ← cast_qBinom_int, qBinom_eq_qBinomLin hp2_le]
  · simp only [hk, hn, show k % 2 ≠ 1 from fun h => hk (Nat.odd_iff.mpr h), ↓reduceIte,
      ← Nat.cast_pow, ← cast_qBinom_int, qBinom_eq_qBinomLin hp2_le]

private theorem giReducibleCount_zmod_even_eq (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hn : Even n) :
    (giReducibleCount (ZMod p) n k : ℤ) = giFormulaEven p n k := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hp_ge2 : 2 ≤ p := Fact.out (p := Nat.Prime p) |>.two_le
  have hp2_le : 2 ≤ p ^ 2 := by nlinarith
  have hne2 : 2 ≤ n := by obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn; omega
  have henum := giReducibleCount_odd_eq hchar hk1 hkn
  have hK := isotropicNonzeroSumCount_eq hchar hne2
  have hdvd : (ringChar (ZMod p) ∣ n) ↔ n % p = 0 := by
    rw [ZMod.ringChar_zmod_n, Nat.dvd_iff_mod_eq_zero]
  have hkdiv : ((isotropicNonzeroSumCount (ZMod p) n / (Fintype.card (ZMod p) - 1) : ℕ) : ℤ) =
      kDivFormulaEven p n := by
    have h1 : (isotropicNonzeroSumCount (ZMod p) n / (p - 1)) * (p - 1) =
        isotropicNonzeroSumCount (ZMod p) n := by
      simpa [ZMod.card] using Nat.div_mul_cancel (dvd_isotropicNonzeroSumCount (ZMod p) n)
    have hmul := congrArg (Nat.cast (R := ℤ)) h1
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hmul
    rw [ZMod.card] at hK ⊢; simp only [hdvd] at hK; rw [← hmul] at hK
    have hpsub : (p : ℤ) - 1 ≠ 0 := by omega
    rw [kDivFormulaEven]; by_cases hm : n % p = 0
    · simp only [hm, ↓reduceIte] at hK ⊢; exact mul_right_cancel₀ hpsub (by linarith)
    · simp only [hm, hn, ↓reduceIte, map_pow, quadraticChar_zmod_neg_one hp2] at hK ⊢
      exact mul_right_cancel₀ hpsub (by linear_combination hK)
  have heven2 : Even (n - 2) := by
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn; exact ⟨m - 1, by omega⟩
  have htype : (if Odd (k - 1) ∧ Even (n - 2) then
        (Fintype.card (ZMod p) : ℤ) ^ (((k - 1) * (n - 1 - k) - 1) / 2) *
          ((Fintype.card (ZMod p) : ℤ) ^ ((n - 2) / 2) - quadraticChar (ZMod p) (-1 : ZMod p) *
            quadraticChar (ZMod p) ((-1 : ZMod p) ^ ((n - 2) / 2))) *
          qBinom ((Fintype.card (ZMod p) : ℤ) ^ 2) ((n - 2) / 2 - 1) ((k - 2) / 2)
      else (lcdCount (ZMod p) (n - 2) (k - 1) : ℤ)) = typeLCDNegFormula p (n - 2) (k - 1) := by
    rw [typeLCDNegFormula, ZMod.card]; by_cases ho : Odd (k - 1)
    · simp only [ho, heven2, Nat.odd_iff.mp ho, Nat.even_iff.mp heven2, and_self, ↓reduceIte,
        map_pow, quadraticChar_zmod_neg_one hp2, ← Nat.cast_pow, ← cast_qBinom_int,
        qBinom_eq_qBinomLin hp2_le, show n - 1 - k = n - 2 - (k - 1) by omega,
        show (k - 2) / 2 = (k - 1 - 1) / 2 by omega]
    · have ho_mod : (k - 1) % 2 ≠ 1 := fun h => ho (Nat.odd_iff.mpr h)
      simp only [ho, false_and, ↓reduceIte, ho_mod, Nat.even_iff.mp heven2]
      rw [lcdCount_zmod_even_eq p hp2 (by omega) heven2, lcdFormulaEven]; simp [ho_mod]
  rw [henum, lcdCount_zmod_even_eq p hp2 (Nat.le_of_lt hkn) hn, hkdiv, htype, giFormulaEven]

private def rowMatches (p : ℕ) (r : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let n := r.1; let k := r.2.1; let l4 := r.2.2.1; let g4 := r.2.2.2.1; let r4 := r.2.2.2.2
  let G : ℤ := (qBinomLin p n k : ℤ); let L : ℤ := lcdFormulaEven p n k
  let GI : ℤ := giFormulaEven p n k
  decide (1 ≤ k ∧ k < n ∧ n % 2 = 0 ∧ 0 < L ∧ |100000 * L - 10 * G * (l4 : ℤ)| ≤ 5 * G ∧
    |100000 * GI - 10 * G * (g4 : ℤ)| ≤ 5 * G ∧ |100000 * GI - 10 * L * (r4 : ℤ)| ≤ 5 * L)

private theorem abs_div_sub_dec_le_of_int {a b : ℤ} {c : ℕ} (hb : 0 < b)
    (h : |100000 * a - 10 * b * (c : ℤ)| ≤ 5 * b) :
    |(a : ℝ) / (b : ℝ) - (c : ℝ) / 10000| ≤ (5 : ℝ) / 100000 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hR : |100000 * (a : ℝ) - 10 * (b : ℝ) * (c : ℝ)| ≤ 5 * (b : ℝ) := by exact_mod_cast h
  rw [show (a : ℝ) / (b : ℝ) - (c : ℝ) / 10000 = (100000 * (a : ℝ) - 10 * (b : ℝ) * (c : ℝ)) /
      (100000 * (b : ℝ)) by field_simp [hbR.ne']; ring, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 100000 * (b : ℝ))]
  calc |100000 * (a : ℝ) - 10 * (b : ℝ) * (c : ℝ)| / (100000 * (b : ℝ))
      ≤ (5 * (b : ℝ)) / (100000 * (b : ℝ)) := by gcongr
    _ = (5 : ℝ) / 100000 := by field_simp [hbR.ne']

private theorem table1_of_all {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (hall : rows.all (rowMatches p) = true) :
    ∀ r ∈ rows, |pLCD (ZMod p) r.1 r.2.1 - (r.2.2.1 : ℝ) / 10000| ≤ (5 : ℝ) / 100000 ∧
      |pGI (ZMod p) r.1 r.2.1 - (r.2.2.2.1 : ℝ) / 10000| ≤ (5 : ℝ) / 100000 ∧
      |pGI (ZMod p) r.1 r.2.1 / pLCD (ZMod p) r.1 r.2.1 - (r.2.2.2.2 : ℝ) / 10000| ≤
        (5 : ℝ) / 100000 := by
  intro r hr; have hp_ge2 : 2 ≤ p := Fact.out (p := Nat.Prime p) |>.two_le
  rcases of_decide_eq_true ((List.all_eq_true.mp hall) r hr) with ⟨hk1, hkn, hn2, hLpos, h1, h2, h3⟩
  have hev : Even r.1 := Nat.even_iff.mpr hn2
  have hGeq : (numCodes (Fintype.card (ZMod p)) r.1 r.2.1 : ℝ) =
    ((qBinomLin p r.1 r.2.1 : ℤ) : ℝ) := by
    rw [numCodes_def, ZMod.card, qBinom_eq_qBinomLin hp_ge2]; simp
  have hGpos : (0 : ℤ) < (qBinomLin p r.1 r.2.1 : ℤ) := by
    rw [← qBinom_eq_qBinomLin hp_ge2]; exact_mod_cast Nat.qBinom_pos p (Nat.le_of_lt hkn)
  have hLeq : (lcdCount (ZMod p) r.1 r.2.1 : ℝ) = (lcdFormulaEven p r.1 r.2.1 : ℝ) := by
    exact_mod_cast lcdCount_zmod_even_eq p hp2 (Nat.le_of_lt hkn) hev
  have hGIeq : (giReducibleCount (ZMod p) r.1 r.2.1 : ℝ) = (giFormulaEven p r.1 r.2.1 : ℝ) := by
    exact_mod_cast giReducibleCount_zmod_even_eq p hp2 hk1 hkn hev
  have hrat : pGI (ZMod p) r.1 r.2.1 / pLCD (ZMod p) r.1 r.2.1 =
      (giFormulaEven p r.1 r.2.1 : ℝ) / (lcdFormulaEven p r.1 r.2.1 : ℝ) := by
    have hGposR : (0 : ℝ) < ((qBinomLin p r.1 r.2.1 : ℤ) : ℝ) := by exact_mod_cast hGpos
    have hLposR : (0 : ℝ) < (lcdFormulaEven p r.1 r.2.1 : ℝ) := by exact_mod_cast hLpos
    rw [pGI_def, pLCD_def, hGIeq, hLeq, hGeq]; field_simp [hGposR.ne', hLposR.ne']
  exact ⟨by rw [pLCD_def, hLeq, hGeq]; exact abs_div_sub_dec_le_of_int hGpos h1,
    by rw [pGI_def, hGIeq, hGeq]; exact abs_div_sub_dec_le_of_int hGpos h2,
    by rw [hrat]; exact abs_div_sub_dec_le_of_int hLpos h3⟩

/-- Table 1 entries for `q = 3`. -/
abbrev table1RowsQ3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(4, 1, 6000, 9000, 15000), (4, 2, 6923, 8769, 12667), (6, 1, 6923, 9148, 13214),
   (6, 2, 6694, 8901, 13297), (6, 3, 6694, 8846, 13214), (8, 1, 6585, 8890, 13500),
   (8, 2, 6670, 8644, 12959), (8, 4, 6449, 8547, 13252), (12, 1, 6658, 8880, 13338),
   (12, 2, 6667, 8634, 12951), (12, 6, 6397, 8514, 13311), (16, 1, 6666, 8889, 13335),
   (16, 2, 6667, 8642, 12963), (16, 8, 6391, 8520, 13332)]

/-- Table 1 entries for `q = 5`. -/
abbrev table1RowsQ5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(4, 1, 7692, 9615, 12500), (4, 2, 8065, 9553, 11846), (6, 1, 7937, 9601, 12097),
   (6, 2, 8003, 9537, 11917), (6, 3, 7876, 9527, 12097), (8, 1, 7987, 9600, 12019),
   (8, 2, 8000, 9536, 11920), (8, 4, 7939, 9521, 11994), (12, 1, 7999, 9600, 12001),
   (12, 2, 8000, 9536, 11920), (12, 6, 7934, 9520, 12000), (16, 1, 8000, 9600, 12000),
   (16, 2, 8000, 9536, 11920), (16, 8, 7933, 9520, 12000)]

/-- Table 1 entries for `q = 7`. -/
abbrev table1RowsQ7 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(4, 1, 8400, 9800, 11667), (4, 2, 8596, 9775, 11371), (6, 1, 8596, 9796, 11395),
   (6, 2, 8572, 9771, 11399), (6, 3, 8572, 9768, 11395), (8, 1, 8568, 9796, 11433),
   (8, 2, 8571, 9771, 11399), (8, 4, 8547, 9767, 11427), (12, 1, 8571, 9796, 11429),
   (12, 2, 8571, 9771, 11399), (12, 6, 8546, 9767, 11429), (16, 1, 8571, 9796, 11429),
   (16, 2, 8571, 9771, 11399), (16, 8, 8546, 9767, 11429)]

local instance instFactPrimeThreeCov : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance instFactPrimeFiveCov : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance instFactPrimeSevenCov : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Verification of all 14 rows of Table 1 for `q = 3` (`± 5 × 10⁻⁵`). -/
theorem table_coverage_bounds_q3 :
    ∀ r ∈ table1RowsQ3, |pLCD (ZMod 3) r.1 r.2.1 - (r.2.2.1 : ℝ) / 10000| ≤ (5 : ℝ) / 100000 ∧
      |pGI (ZMod 3) r.1 r.2.1 - (r.2.2.2.1 : ℝ) / 10000| ≤ (5 : ℝ) / 100000 ∧
      |pGI (ZMod 3) r.1 r.2.1 / pLCD (ZMod 3) r.1 r.2.1 - (r.2.2.2.2 : ℝ) / 10000| ≤
        (5 : ℝ) / 100000 := table1_of_all (p := 3) (by decide) table1RowsQ3 (by decide)

/-- Verification of all 14 rows of Table 1 for `q = 5` (`± 5 × 10⁻⁵`). -/
theorem table_coverage_bounds_q5 :
    ∀ r ∈ table1RowsQ5, |pLCD (ZMod 5) r.1 r.2.1 - (r.2.2.1 : ℝ) / 10000| ≤ (5 : ℝ) / 100000 ∧
      |pGI (ZMod 5) r.1 r.2.1 - (r.2.2.2.1 : ℝ) / 10000| ≤ (5 : ℝ) / 100000 ∧
      |pGI (ZMod 5) r.1 r.2.1 / pLCD (ZMod 5) r.1 r.2.1 - (r.2.2.2.2 : ℝ) / 10000| ≤
        (5 : ℝ) / 100000 := table1_of_all (p := 5) (by decide) table1RowsQ5 (by decide)

/-- Verification of all 14 rows of Table 1 for `q = 7` (`± 5 × 10⁻⁵`). -/
theorem table_coverage_bounds_q7 :
    ∀ r ∈ table1RowsQ7, |pLCD (ZMod 7) r.1 r.2.1 - (r.2.2.1 : ℝ) / 10000| ≤ (5 : ℝ) / 100000 ∧
      |pGI (ZMod 7) r.1 r.2.1 - (r.2.2.2.1 : ℝ) / 10000| ≤ (5 : ℝ) / 100000 ∧
      |pGI (ZMod 7) r.1 r.2.1 / pLCD (ZMod 7) r.1 r.2.1 - (r.2.2.2.2 : ℝ) / 10000| ≤
        (5 : ℝ) / 100000 := table1_of_all (p := 7) (by decide) table1RowsQ7 (by decide)

/-- Bundled verification of all 14 rows of Table 1
across `q ∈ {3, 5, 7}`. -/
theorem table_coverage_bounds :
    (∀ r ∈ table1RowsQ3, |pLCD (ZMod 3) r.1 r.2.1 - (r.2.2.1 : ℝ) / 10000| ≤ (5 : ℝ) / 100000 ∧
      |pGI (ZMod 3) r.1 r.2.1 - (r.2.2.2.1 : ℝ) / 10000| ≤ (5 : ℝ) / 100000 ∧
      |pGI (ZMod 3) r.1 r.2.1 / pLCD (ZMod 3) r.1 r.2.1 - (r.2.2.2.2 : ℝ) / 10000| ≤
        (5 : ℝ) / 100000) ∧
    (∀ r ∈ table1RowsQ5, |pLCD (ZMod 5) r.1 r.2.1 - (r.2.2.1 : ℝ) / 10000| ≤ (5 : ℝ) / 100000 ∧
      |pGI (ZMod 5) r.1 r.2.1 - (r.2.2.2.1 : ℝ) / 10000| ≤ (5 : ℝ) / 100000 ∧
      |pGI (ZMod 5) r.1 r.2.1 / pLCD (ZMod 5) r.1 r.2.1 - (r.2.2.2.2 : ℝ) / 10000| ≤
        (5 : ℝ) / 100000) ∧
    (∀ r ∈ table1RowsQ7, |pLCD (ZMod 7) r.1 r.2.1 - (r.2.2.1 : ℝ) / 10000| ≤ (5 : ℝ) / 100000 ∧
      |pGI (ZMod 7) r.1 r.2.1 - (r.2.2.2.1 : ℝ) / 10000| ≤ (5 : ℝ) / 100000 ∧
      |pGI (ZMod 7) r.1 r.2.1 / pLCD (ZMod 7) r.1 r.2.1 - (r.2.2.2.2 : ℝ) / 10000| ≤
        (5 : ℝ) / 100000) :=
  ⟨table_coverage_bounds_q3, table_coverage_bounds_q5, table_coverage_bounds_q7⟩

end TableOne
end Papers.arxiv_2605_23120
