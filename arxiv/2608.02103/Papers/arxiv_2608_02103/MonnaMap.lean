module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Paulina Halwas, Ell
   Ari Nitsche, Ángel Morán Ledezma, "$p$-Adic Diffusion and Random Walks on $[0, 1]$",
   arXiv:2608.02103, https://arxiv.org/abs/2608.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The Monna Map and Disc Transport Properties

Formalizes Section 2 of Bradley, Halwas, Nitsche, and Morán Ledezma, *$p$-Adic Diffusion and
Random Walks on $[0, 1]$* (`arXiv:2608.02103v2`), under standard Lean axioms:

- `monnaInt` on $\mathbb{Z}_p$ and `monnaMap` on $\mathbb{Q}_p$, scaling (`monnaMap_zpow_mul`),
  and coset additivity (`monnaMap_coset_add`).
- $1$-Lipschitz bounds (`lipschitzWith_monnaInt`, `lipschitzWith_monnaMap`, `abs_monnaMap_sub_le`).
- Disc images (`monnaInt_image_closedBall`, `monnaMap_image_disc`, `monnaMap_image_compl_disc`),
  countability of `monnaExceptionalSet` ($N_p$), and bijection `monnaMap_bijOn_compl`.
-/

public section

namespace Papers.arxiv_2608_02103

open scoped unitInterval ENNReal NNReal

noncomputable section

section MonnaDefinition

variable (p : ℕ) [Fact p.Prime]

private lemma hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma hp0 : (0 : ℝ) < p := zero_lt_one.trans (hp1 p)
private lemma hpQ0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
private lemma pQ_cancel {a b : ℤ} (h : a + b = 0) (x : ℚ_[p]) :
    (p : ℚ_[p]) ^ a * ((p : ℚ_[p]) ^ b * x) = x := by
  rw [← mul_assoc, ← zpow_add₀ (hpQ0 p), h, zpow_zero, one_mul]
private lemma pR_cancel {a b : ℤ} (h : a + b = 0) (t : ℝ) :
    (p : ℝ) ^ a * ((p : ℝ) ^ b * t) = t := by
  rw [← mul_assoc, ← zpow_add₀ (hp0 p).ne', h, zpow_zero, one_mul]

private lemma digit_le_sub_one {d : ℕ} (hd : d < p) : (d : ℝ) ≤ (p : ℝ) - 1 := by
  have h : (d : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_sub_one_of_lt hd)
  rwa [Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one] at h

private lemma hasSum_monna_geom :
    HasSum (fun i : ℕ ↦ ((p : ℝ) - 1) * (p : ℝ) ^ (-(i + 1 : ℤ))) 1 := by
  have ht : (fun i : ℕ ↦ ((p : ℝ) - 1) * (p : ℝ) ^ (-(i + 1 : ℤ))) =
      fun i : ℕ ↦ ((p : ℝ) - 1) * (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ i := funext fun i ↦ by
    rw [neg_add, zpow_add₀ (hp0 p).ne', zpow_neg_one, zpow_neg, zpow_natCast, inv_pow]; ring
  rw [ht]; convert (hasSum_geometric_of_lt_one (inv_nonneg.mpr (hp0 p).le)
    (inv_lt_one_of_one_lt₀ (hp1 p))).mul_left (((p : ℝ) - 1) * (p : ℝ)⁻¹) using 1
  field_simp [(hp0 p).ne', sub_ne_zero.mpr (hp1 p).ne']

private lemma summable_monna_digits {d : ℕ → ℕ} (hd : ∀ i, d i < p) :
    Summable fun i : ℕ ↦ (d i : ℝ) * (p : ℝ) ^ (-(i + 1 : ℤ)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun i ↦ mul_le_mul_of_nonneg_right (digit_le_sub_one p (hd i)) (by positivity))
    (hasSum_monna_geom p).summable

/-- Real series defining `monnaInt` always lands in `[0, 1]`. -/
lemma monnaInt_mem_unitInterval (x : ℤ_[p]) :
    (∑' i : ℕ, (x.digit i : ℝ) * (p : ℝ) ^ (-(i + 1 : ℤ))) ∈ I :=
  ⟨tsum_nonneg fun _ ↦ by positivity,
   ((summable_monna_digits p x.digit_lt).tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_right
     (digit_le_sub_one p (x.digit_lt i)) (by positivity))
     (hasSum_monna_geom p).summable).trans_eq (hasSum_monna_geom p).tsum_eq⟩

/-- Restriction of the base-`p` Monna map to `ℤ_[p]`, mapping `∑ x_i p^i` to `∑ x_i p^{-i-1}`. -/
def monnaInt (x : ℤ_[p]) : I :=
  ⟨∑' i : ℕ, (x.digit i : ℝ) * (p : ℝ) ^ (-(i + 1 : ℤ)), monnaInt_mem_unitInterval p x⟩

/-- Unfolding formula for the real value of `monnaInt`. -/
theorem monnaInt_def (x : ℤ_[p]) :
    (monnaInt p x : ℝ) = ∑' i : ℕ, (x.digit i : ℝ) * (p : ℝ) ^ (-(i + 1 : ℤ)) := by rfl

private lemma summable_natCast_mul_pow (a : ℕ → ℕ) :
    Summable fun i : ℕ ↦ (a i : ℤ_[p]) * (p : ℤ_[p]) ^ i := by
  simpa only [mul_comm] using PadicInt.summable_pow_mul fun i ↦ (a i : ℤ_[p])

private lemma digit_add_p_pow_mul_eq {a k : ℕ} (ha : a < p ^ k) (z : ℤ_[p]) (i : ℕ) :
    ((a : ℤ_[p]) + (p : ℤ_[p]) ^ k * z).digit i =
      if i < k then (a : ℤ_[p]).digit i else z.digit (i - k) := by
  let b : ℕ → ℕ := fun j ↦ if j < k then (a : ℤ_[p]).digit j else z.digit (j - k)
  have hb : ∀ j, b j < p := fun j ↦ by by_cases hj : j < k <;> simp [b, hj, PadicInt.digit_lt]
  have hsum : (a : ℤ_[p]) + (p : ℤ_[p]) ^ k * z = ∑' j : ℕ, (b j : ℤ_[p]) * (p : ℤ_[p]) ^ j := by
    rw [← (summable_natCast_mul_pow p b).sum_add_tsum_nat_add k]
    congr 1
    · rw [← Nat.mod_eq_of_lt ha, ← PadicInt.appr_natCast a k,
        PadicInt.appr_eq_sum_digit_mul_pow, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [b, Finset.mem_range.mp hj]
    · rw [← PadicInt.tsum_digit_mul_pow z, ← (summable_natCast_mul_pow p z.digit).tsum_mul_left]
      exact tsum_congr fun j ↦ by simp [b, show ¬ j + k < k by omega, pow_add]; ring
  rw [hsum, PadicInt.digit_tsum_natCast_mul_pow hb i]

/-- Base-`p` digits of `a < p ^ k` vanish at indices `k ≤ i`. -/
lemma digit_natCast_eq_zero_of_lt {a k i : ℕ} (ha : a < p ^ k) (hi : k ≤ i) :
    (a : ℤ_[p]).digit i = 0 := by
  simpa [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi), PadicInt.zero_digit] using
    digit_add_p_pow_mul_eq p ha 0 i

/-- The Monna map sends `0 : ℤ_[p]` to `0 : I`. -/
@[simp] theorem monnaInt_zero : monnaInt p 0 = 0 := by
  ext; simp [monnaInt_def, PadicInt.zero_digit]

/-- For `a < p ^ k`, `monnaInt p (a : ℤ_[p])` is the finite `k`-term base-`p` sum. -/
theorem monnaInt_natCast_lt {a k : ℕ} (ha : a < p ^ k) :
    (monnaInt p (a : ℤ_[p]) : ℝ) =
      ∑ i ∈ Finset.range k, ((a : ℤ_[p]).digit i : ℝ) * (p : ℝ) ^ (-(i + 1 : ℤ)) := by
  rw [monnaInt_def, ← (summable_monna_digits p (a : ℤ_[p]).digit_lt).sum_add_tsum_nat_add k,
    show (∑' j : ℕ, ((a : ℤ_[p]).digit (j + k) : ℝ) * (p : ℝ) ^ (-(↑(j + k) + 1 : ℤ))) =
      ∑' _ : ℕ, (0 : ℝ) from tsum_congr fun j ↦ by
      simp [digit_natCast_eq_zero_of_lt p ha (Nat.le_add_left k j)], tsum_zero, add_zero]

/-- Decomposing `monnaInt` on a cylinder `a + p^k z` (`a < p^k`). -/
@[simp] theorem monnaInt_add_p_pow_mul {a k : ℕ} (ha : a < p ^ k) (z : ℤ_[p]) :
    (monnaInt p ((a : ℤ_[p]) + (p : ℤ_[p]) ^ k * z) : ℝ) =
      (monnaInt p (a : ℤ_[p]) : ℝ) + (p : ℝ) ^ (-(k : ℤ)) * (monnaInt p z : ℝ) := by
  have hdig : ∀ i, ((a : ℤ_[p]) + (p : ℤ_[p]) ^ k * z).digit i < p := PadicInt.digit_lt _
  rw [monnaInt_def, ← (summable_monna_digits p hdig).sum_add_tsum_nat_add k,
    monnaInt_natCast_lt p ha, monnaInt_def, ← (summable_monna_digits p z.digit_lt).tsum_mul_left]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [digit_add_p_pow_mul_eq p ha z, ite_eq_left (Finset.mem_range.mp hi)]
  · exact tsum_congr fun j ↦ by
      rw [digit_add_p_pow_mul_eq p ha z, ite_eq_right_iff.mpr (by omega), add_tsub_cancel_right,
        show -(↑(j + k) + 1 : ℤ) = -(k : ℤ) + -(j + 1 : ℤ) by omega, zpow_add₀ (hp0 p).ne']; ring

private lemma monnaInt_p_pow_mul (d : ℕ) (z : ℤ_[p]) :
    (monnaInt p ((p : ℤ_[p]) ^ d * z) : ℝ) = (p : ℝ) ^ (-(d : ℤ)) * (monnaInt p z : ℝ) := by
  simpa using monnaInt_add_p_pow_mul p (a := 0) (k := d) (pow_pos (Fact.out : p.Prime).pos d) z

/-- Multiplication by `p` on `ℤ_[p]` scales `monnaInt` by `p⁻¹`. -/
@[simp] theorem monnaInt_mul_p (x : ℤ_[p]) :
    (monnaInt p ((p : ℤ_[p]) * x) : ℝ) = (p : ℝ)⁻¹ * (monnaInt p x : ℝ) := by
  simpa using monnaInt_p_pow_mul p 1 x

private lemma monnaInt_appr_add_digitShift (z : ℤ_[p]) (k : ℕ) :
    (monnaInt p z : ℝ) = (monnaInt p (z.appr k : ℤ_[p]) : ℝ) +
      (p : ℝ) ^ (-(k : ℤ)) * (monnaInt p ((PadicInt.digitShift (p := p))^[k] z) : ℝ) := by
  conv_lhs => rw [PadicInt.eq_appr_add_pow_mul_iterate_digitShift z k]
  exact monnaInt_add_p_pow_mul p (z.appr_lt k) _

private lemma monnaInt_neg_one : monnaInt p (-1 : ℤ_[p]) = 1 := by
  ext; rw [monnaInt_def, Set.Icc.coe_one, ← (hasSum_monna_geom p).tsum_eq]
  exact tsum_congr fun i ↦ by
    rw [PadicInt.neg_one_digit, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]

/-- Only `-1 : ℤ_[p]` satisfies `monnaInt p z = 1`. -/
lemma eq_neg_one_of_monnaInt_eq_one {z : ℤ_[p]} (hz : (monnaInt p z : ℝ) = 1) :
    z = -1 := by
  by_contra hne
  obtain ⟨i0, hi0⟩ : ∃ i : ℕ, z.digit i ≠ (-1 : ℤ_[p]).digit i := by
    by_contra hall; push Not at hall; exact hne (PadicInt.ext_digit hall)
  have hlt : (z.digit i0 : ℝ) < (p : ℝ) - 1 := by
    rw [PadicInt.neg_one_digit] at hi0
    have h : (z.digit i0 : ℝ) < ((p - 1 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (lt_of_le_of_ne (Nat.le_sub_one_of_lt (z.digit_lt i0)) hi0)
    rwa [Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one] at h
  have hsum : (monnaInt p z : ℝ) < 1 := by
    rw [monnaInt_def, ← (hasSum_monna_geom p).tsum_eq]
    exact (summable_monna_digits p z.digit_lt).tsum_lt_tsum (fun i ↦ mul_le_mul_of_nonneg_right
      (digit_le_sub_one p (z.digit_lt i)) (by positivity))
      (mul_lt_mul_of_pos_right hlt (zpow_pos (hp0 p) _)) (hasSum_monna_geom p).summable
  linarith

private lemma eq_zero_of_monnaInt_eq_zero {z : ℤ_[p]} (hz : (monnaInt p z : ℝ) = 0) : z = 0 :=
  PadicInt.ext_digit fun j ↦ by
    rw [PadicInt.zero_digit]
    exact Nat.cast_eq_zero.mp <| le_antisymm
      (nonpos_of_mul_nonpos_left ((hz ▸ (monnaInt_def p z) ▸
        (summable_monna_digits p z.digit_lt).le_tsum j fun _ _ ↦ by positivity))
        (zpow_pos (hp0 p) _)) (Nat.cast_nonneg _)

private lemma norm_pow_mul_le_one {k : ℕ} {x : ℚ_[p]} (hk : (-x.valuation).toNat ≤ k) :
    ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
  by_cases hx : x = 0; · simp [hx]
  · rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hx, inv_pow,
      ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (hp0 p).ne']
    have := Int.self_le_toNat (-x.valuation); exact zpow_le_one_of_nonpos₀ (hp1 p).le (by omega)

/-- Scaling `x : ℚ_[p]` by `p ^ (-x.valuation).toNat` produces a `p`-adic integer. -/
lemma norm_pow_toNat_neg_valuation_mul_le_one (x : ℚ_[p]) :
    ‖(p : ℚ_[p]) ^ (-x.valuation).toNat * x‖ ≤ 1 := norm_pow_mul_le_one p le_rfl

/-- The Monna map $\rho : \mathbb{Q}_p \to \mathbb{R}_+$ sending $\sum_{i=\gamma}^\infty x_i
p^i$ to $\sum_{i=\gamma}^\infty x_i p^{-i-1}$. -/
def monnaMap (x : ℚ_[p]) : ℝ :=
  let k : ℕ := (-x.valuation).toNat
  (p : ℝ) ^ k * (monnaInt p ⟨(p : ℚ_[p]) ^ k * x, norm_pow_toNat_neg_valuation_mul_le_one p x⟩ : ℝ)

/-- Unfolding formula for `monnaMap`. -/
theorem monnaMap_def (x : ℚ_[p]) :
    monnaMap p x = (p : ℝ) ^ (-x.valuation).toNat *
      (monnaInt p ⟨(p : ℚ_[p]) ^ (-x.valuation).toNat * x,
        norm_pow_toNat_neg_valuation_mul_le_one p x⟩ : ℝ) := by rfl

/-- `monnaMap p x` is always non-negative. -/
theorem monnaMap_nonneg (x : ℚ_[p]) : 0 ≤ monnaMap p x :=
  mul_nonneg (pow_nonneg (hp0 p).le _) (monnaInt p _).2.1

private lemma monnaMap_eq_pow_mul_monnaInt {m : ℕ} {x : ℚ_[p]} (hm : ‖(p : ℚ_[p]) ^ m * x‖ ≤ 1) :
    monnaMap p x = (p : ℝ) ^ m * (monnaInt p ⟨(p : ℚ_[p]) ^ m * x, hm⟩ : ℝ) := by
  let k := (-x.valuation).toNat
  have hkm : k ≤ m := by
    by_cases hx : x = 0; · simp [k, hx]
    · have hv : ((p : ℚ_[p]) ^ m * x).valuation = (m : ℤ) + x.valuation :=
        zpow_natCast (p : ℚ_[p]) m ▸ Padic.valuation_p_zpow_mul (m : ℤ) hx
      rw [Padic.norm_eq_zpow_neg_valuation (mul_ne_zero (pow_ne_zero m (hpQ0 p)) hx), hv] at hm
      have := (zpow_le_one_iff_right₀ (hp1 p)).mp hm; omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  let z0 : ℤ_[p] := ⟨(p : ℚ_[p]) ^ k * x, norm_pow_toNat_neg_valuation_mul_le_one p x⟩
  have hz : (⟨(p : ℚ_[p]) ^ (k + d) * x, hm⟩ : ℤ_[p]) = (p : ℤ_[p]) ^ d * z0 := Subtype.ext <| by
    change (p : ℚ_[p]) ^ (k + d) * x = ((p : ℤ_[p]) ^ d * z0 : ℤ_[p])
    rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, pow_add]; ring
  rw [monnaMap_def]; change (p : ℝ) ^ k * (monnaInt p z0 : ℝ) = _
  rw [hz, monnaInt_p_pow_mul, pow_add, mul_assoc ((p : ℝ) ^ k), ← zpow_natCast (p : ℝ) d,
    pR_cancel p (add_neg_cancel _)]

/-- On `ℤ_[p] ⊂ ℚ_[p]`, `monnaMap` restricts to `monnaInt`. -/
@[simp] theorem monnaMap_coe_padicInt (z : ℤ_[p]) :
    monnaMap p (z : ℚ_[p]) = (monnaInt p z : ℝ) := by
  have h0 : ‖(p : ℚ_[p]) ^ 0 * (z : ℚ_[p])‖ ≤ 1 := by simpa [PadicInt.norm_coe] using z.2
  rw [monnaMap_eq_pow_mul_monnaInt p h0, show (⟨(p : ℚ_[p]) ^ 0 * (z : ℚ_[p]), h0⟩ : ℤ_[p]) = z
    from Subtype.ext (by simp), pow_zero, one_mul]

/-- Scaling property: $\rho(p^m x) = p^{-m} \rho(x)$ for all $m \in \mathbb{Z}$ and $x \in
\mathbb{Q}_p$. -/
theorem monnaMap_zpow_mul (m : ℤ) (x : ℚ_[p]) :
    monnaMap p ((p : ℚ_[p]) ^ m * x) = (p : ℝ) ^ (-m) * monnaMap p x := by
  let N := max (-x.valuation).toNat ((-x.valuation).toNat + m).toNat; let M := ((N : ℤ) - m).toNat
  have hMN : (M : ℤ) + m = N := by
    have : (-x.valuation).toNat + m ≤ N :=
      le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr (le_max_right _ _))
    rw [Int.toNat_of_nonneg (by omega)]; ring
  have hprod : (p : ℚ_[p]) ^ M * ((p : ℚ_[p]) ^ m * x) = (p : ℚ_[p]) ^ N * x := by
    rw [← mul_assoc, ← zpow_natCast (p : ℚ_[p]) M, ← zpow_add₀ (hpQ0 p), hMN, zpow_natCast]
  have hNn : ‖(p : ℚ_[p]) ^ N * x‖ ≤ 1 := norm_pow_mul_le_one p (le_max_left _ _)
  have hMn : ‖(p : ℚ_[p]) ^ M * ((p : ℚ_[p]) ^ m * x)‖ ≤ 1 := by rwa [hprod]
  rw [monnaMap_eq_pow_mul_monnaInt p hMn, monnaMap_eq_pow_mul_monnaInt p hNn,
    show (⟨(p : ℚ_[p]) ^ M * ((p : ℚ_[p]) ^ m * x), hMn⟩ : ℤ_[p]) = ⟨(p : ℚ_[p]) ^ N * x, hNn⟩
      from Subtype.ext hprod, ← zpow_natCast (p : ℝ) M, ← zpow_natCast (p : ℝ) N, ← mul_assoc,
    ← zpow_add₀ (hp0 p).ne']
  congr 2; omega

/-- Coset additivity: for $n = p^{-M} a$ ($a < p^M$) and $z \in \mathbb{Z}_p$,
$\rho(n + z) = \rho(n) + \rho(z)$. -/
theorem monnaMap_coset_add {M a : ℕ} (ha : a < p ^ M) (z : ℤ_[p]) :
    monnaMap p ((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p]) + (z : ℚ_[p])) =
      monnaMap p ((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p])) + (monnaInt p z : ℝ) := by
  let w : ℤ_[p] := (a : ℤ_[p]) + (p : ℤ_[p]) ^ M * z
  have hprod : (p : ℚ_[p]) ^ M * ((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p]) + (z : ℚ_[p])) =
      (w : ℚ_[p]) := by
    rw [mul_add, ← zpow_natCast (p : ℚ_[p]) M, pQ_cancel p (add_neg_cancel _)]
    simp [w, PadicInt.coe_natCast]
  have hw : ‖(p : ℚ_[p]) ^ M * ((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p]) + (z : ℚ_[p]))‖ ≤ 1 :=
    hprod ▸ w.2
  have ha0 : monnaMap p ((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p])) =
      (p : ℝ) ^ M * (monnaInt p (a : ℤ_[p]) : ℝ) := by
    rw [← PadicInt.coe_natCast a, monnaMap_zpow_mul, neg_neg, zpow_natCast,
      monnaMap_coe_padicInt]
  rw [monnaMap_eq_pow_mul_monnaInt p hw, show (⟨_, hw⟩ : ℤ_[p]) = w from Subtype.ext hprod,
    monnaInt_add_p_pow_mul p ha z, mul_add, ← ha0, ← zpow_natCast (p : ℝ) M,
    pR_cancel p (add_neg_cancel _)]

end MonnaDefinition

section Lipschitz

variable (p : ℕ) [Fact p.Prime]

private lemma first_diff_digit {x y : ℤ_[p]} (hxy : x ≠ y) :
    ∃ k : ℕ, x.appr k = y.appr k ∧ x.digit k ≠ y.digit k := by
  classical
  have hex : ∃ k : ℕ, x.digit k ≠ y.digit k := by
    by_contra hall; push Not at hall; exact hxy (PadicInt.ext_digit hall)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rw [PadicInt.appr_eq_sum_digit_mul_pow, PadicInt.appr_eq_sum_digit_mul_pow]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Classical.not_not.mp fun hne ↦ Nat.find_min hex (Finset.mem_range.mp hi) hne]

/-- `monnaInt` is $1$-Lipschitz from $\mathbb{Z}_p$ to $[0, 1]$. -/
theorem lipschitzWith_monnaInt : LipschitzWith 1 (monnaInt p) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, dist_eq_norm]
  by_cases hxy : x = y
  · simp [hxy]
  · obtain ⟨k, happr, hk⟩ := first_diff_digit p hxy
    have hnorm : (p : ℝ) ^ (-(k : ℤ)) ≤ ‖x - y‖ := by
      have hgt : (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < ‖x - y‖ := by
        by_contra hle; push Not at hle
        have hyappr : ‖y - (x.appr (k + 1) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
          rw [show y - (x.appr (k + 1) : ℤ_[p]) = (y - x) + (x - (x.appr (k + 1) : ℤ_[p])) by ring]
          exact le_trans (PadicInt.nonarchimedean _ _)
            (max_le (by rwa [norm_sub_rev]) (PadicInt.norm_sub_appr_le x (k + 1)))
        have hap := (PadicInt.appr_eq_iff_norm_sub_le y (x.appr_lt (k + 1))).mpr hyappr
        have hapk : y.appr k = x.appr k := by
          rw [← PadicInt.appr_mod_pow y (Nat.le_succ k), hap,
            PadicInt.appr_mod_pow x (Nat.le_succ k)]
        rw [PadicInt.digit_def, PadicInt.digit_def, hap, hapk] at hk; exact hk rfl
      rw [PadicInt.norm_def, PadicInt.coe_sub, Padic.norm_eq_zpow_neg_valuation
        (fun h0 ↦ hk (by rw [Subtype.ext (sub_eq_zero.mp h0)]))] at hgt ⊢
      have := (zpow_lt_zpow_iff_right₀ (hp1 p)).mp hgt
      exact (zpow_le_zpow_iff_right₀ (hp1 p)).mpr (by omega)
    rw [monnaInt_appr_add_digitShift p x k, monnaInt_appr_add_digitShift p y k, happr,
      show ∀ a b c d : ℝ, (a + b * c) - (a + b * d) = b * (c - d) by intros; ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p : ℝ) ^ (-(k : ℤ)))]
    exact (mul_le_of_le_one_right (by positivity)
      (abs_sub_le_of_nonneg_of_le (monnaInt p _).2.1 (monnaInt p _).2.2
        (monnaInt p _).2.1 (monnaInt p _).2.2)).trans hnorm

/-- `monnaMap` is $1$-Lipschitz on $\mathbb{Q}_p$. -/
theorem lipschitzWith_monnaMap : LipschitzWith 1 (monnaMap p) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  let m := max (-x.valuation).toNat (-y.valuation).toNat
  have hxm : ‖(p : ℚ_[p]) ^ m * x‖ ≤ 1 := norm_pow_mul_le_one p (le_max_left _ _)
  have hym : ‖(p : ℚ_[p]) ^ m * y‖ ≤ 1 := norm_pow_mul_le_one p (le_max_right _ _)
  let zx : ℤ_[p] := ⟨(p : ℚ_[p]) ^ m * x, hxm⟩; let zy : ℤ_[p] := ⟨(p : ℚ_[p]) ^ m * y, hym⟩
  rw [monnaMap_eq_pow_mul_monnaInt p hxm, monnaMap_eq_pow_mul_monnaInt p hym, ← mul_sub, abs_mul,
    abs_of_nonneg (pow_nonneg (hp0 p).le m)]
  have hlip := (lipschitzWith_monnaInt p).dist_le_mul zx zy
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, dist_eq_norm, PadicInt.norm_def,
    PadicInt.coe_sub, show (zx : ℚ_[p]) - (zy : ℚ_[p]) = (p : ℚ_[p]) ^ m * (x - y) from by
      change (p : ℚ_[p]) ^ m * x - (p : ℚ_[p]) ^ m * y = _; ring,
    norm_mul, norm_pow, Padic.norm_p, inv_pow] at hlip
  calc (p : ℝ) ^ m * |(monnaInt p zx : ℝ) - (monnaInt p zy : ℝ)|
      ≤ (p : ℝ) ^ m * (((p : ℝ) ^ m)⁻¹ * ‖x - y‖) := mul_le_mul_of_nonneg_left hlip (by positivity)
    _ = ‖x - y‖ := by rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m (hp0 p).ne'), one_mul]

/-- Explicit $1$-Lipschitz inequality $|\rho(x) - \rho(y)| \le |x - y|_p$. -/
theorem abs_monnaMap_sub_le (x y : ℚ_[p]) : |monnaMap p x - monnaMap p y| ≤ ‖x - y‖ := by
  have h := (lipschitzWith_monnaMap p).dist_le_mul x y
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h

end Lipschitz

section PropertiesMonna

variable (p : ℕ) [Fact p.Prime]

/-- Greedy base-`p` digit extraction for a real number in `[0, 1)`. -/
def monnaDigit (t : ℝ) (i : ℕ) : ℕ := ⌊t * (p : ℝ) ^ (i + 1)⌋₊ % p

omit [Fact p.Prime] in
/-- Definitional unfolding of `monnaDigit`. -/
theorem monnaDigit_def (t : ℝ) (i : ℕ) :
    monnaDigit p t i = ⌊t * (p : ℝ) ^ (i + 1)⌋₊ % p := by rfl

/-- Every greedy base-`p` digit is strictly less than `p`. -/
lemma monnaDigit_lt (t : ℝ) (i : ℕ) : monnaDigit p t i < p :=
  Nat.mod_lt _ (Fact.out : p.Prime).pos

/-- Canonical measurable right-inverse of `monnaInt` on `[0, 1]`. -/
def monnaIntInv (y : I) : ℤ_[p] :=
  if (y : ℝ) = 1 then -1
  else ∑' i : ℕ, (monnaDigit p (y : ℝ) i : ℤ_[p]) * (p : ℤ_[p]) ^ i

/-- Definitional unfolding of `monnaIntInv`. -/
theorem monnaIntInv_def (y : I) : monnaIntInv p y = if (y : ℝ) = 1 then -1
    else ∑' i : ℕ, (monnaDigit p (y : ℝ) i : ℤ_[p]) * (p : ℤ_[p]) ^ i := by rfl

private lemma sum_monnaDigit_eq_floor_div {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t < 1) (k : ℕ) :
    (∑ i ∈ Finset.range k, (monnaDigit p t i : ℝ) * (p : ℝ) ^ (-(i + 1 : ℤ))) =
      (⌊t * (p : ℝ) ^ k⌋₊ : ℝ) / (p : ℝ) ^ k := by
  have hp := hp0 p
  induction k with
  | zero => simp [Nat.floor_eq_zero.mpr ht1]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    let N0 := ⌊t * (p : ℝ) ^ k⌋₊; let N1 := ⌊t * (p : ℝ) ^ (k + 1)⌋₊
    have hdiv : N1 / p = N0 := by
      dsimp only [N1, N0]
      rw [← Nat.floor_div_natCast, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne']
    have hdec : (N1 : ℝ) = (p : ℝ) * (N0 : ℝ) + (monnaDigit p t k : ℝ) := by
      have hnat := (Nat.div_add_mod N1 p).symm; rw [hdiv] at hnat
      simpa [monnaDigit, N0, N1] using congrArg (Nat.cast : ℕ → ℝ) hnat
    change (N0 : ℝ) / (p : ℝ) ^ k + (monnaDigit p t k : ℝ) * (p : ℝ) ^ (-(↑(k + 1) : ℤ)) =
      (N1 : ℝ) / (p : ℝ) ^ (k + 1)
    rw [zpow_neg, zpow_natCast, hdec, pow_succ]; field_simp [hp.ne']

/-- Base-`p` floor approximations `⌊y * p^k⌋ / p^k` converge to `y`. -/
lemma tendsto_floor_mul_pow_div (y : I) :
    Filter.Tendsto (fun k : ℕ ↦ (⌊(y : ℝ) * (p : ℝ) ^ k⌋₊ : ℝ) / (p : ℝ) ^ k)
      Filter.atTop (nhds (y : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun k : ℕ ↦ (y : ℝ) - ((p : ℝ)⁻¹) ^ k) (h := fun _ ↦ (y : ℝ)) ?_ tendsto_const_nhds
    (fun k ↦ ?_) (fun k ↦ (div_le_iff₀ (pow_pos (hp0 p) k)).mpr
      (Nat.floor_le (mul_nonneg y.2.1 (by positivity))))
  · simpa using (tendsto_const_nhds (x := (y : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (hp0 p).le)
        (inv_lt_one_of_one_lt₀ (hp1 p)))
  · have hp := pow_pos (hp0 p) k; dsimp only; rw [inv_pow, sub_le_iff_le_add]
    calc (y : ℝ) = ((y : ℝ) * (p : ℝ) ^ k) / (p : ℝ) ^ k := (mul_div_cancel_right₀ _ hp.ne').symm
      _ ≤ ((⌊(y : ℝ) * (p : ℝ) ^ k⌋₊ : ℝ) + 1) / (p : ℝ) ^ k :=
          div_le_div_of_nonneg_right (Nat.lt_floor_add_one _).le hp.le
      _ = _ := by rw [add_div, one_div]

/-- `monnaIntInv` is an everywhere right-inverse to `monnaInt` on `[0, 1]`. -/
theorem monnaInt_monnaIntInv (y : I) : monnaInt p (monnaIntInv p y) = y := by
  ext
  by_cases hy1 : (y : ℝ) = 1
  · simp [monnaIntInv, hy1, monnaInt_neg_one]
  · have hdig : ∀ i, (monnaIntInv p y).digit i = monnaDigit p (y : ℝ) i := fun i ↦ by
      rw [show monnaIntInv p y = ∑' j, (monnaDigit p (y : ℝ) j : ℤ_[p]) * (p : ℤ_[p]) ^ j by
        simp [monnaIntInv, hy1], PadicInt.digit_tsum_natCast_mul_pow (monnaDigit_lt p (y : ℝ))]
    have ht1 : Filter.Tendsto (fun k : ℕ ↦
        ∑ i ∈ Finset.range k, ((monnaIntInv p y).digit i : ℝ) * (p : ℝ) ^ (-(i + 1 : ℤ)))
        Filter.atTop (nhds (monnaInt p (monnaIntInv p y) : ℝ)) :=
      (summable_monna_digits p (monnaIntInv p y).digit_lt).hasSum.tendsto_sum_nat
    simp_rw [hdig, sum_monnaDigit_eq_floor_div p y.2.1 (lt_of_le_of_ne y.2.2 hy1)] at ht1
    exact tendsto_nhds_unique ht1 (tendsto_floor_mul_pow_div p y)

private lemma mem_closedBall_padicInt_iff (a z : ℤ_[p]) (k : ℕ) :
    ‖z - a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ↔
      ∃ w : ℤ_[p], z = (a.appr k : ℤ_[p]) + (p : ℤ_[p]) ^ k * w := by
  refine ⟨fun hz ↦ ⟨(PadicInt.digitShift (p := p))^[k] z, ?_⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  · have hza : ‖z - (a.appr k : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
      rw [show z - (a.appr k : ℤ_[p]) = (z - a) + (a - (a.appr k : ℤ_[p])) by ring]
      exact le_trans (PadicInt.nonarchimedean _ _) (max_le hz (PadicInt.norm_sub_appr_le a k))
    exact ((PadicInt.appr_eq_iff_norm_sub_le z (a.appr_lt k)).mpr hza) ▸
      PadicInt.eq_appr_add_pow_mul_iterate_digitShift z k
  · rw [hw, show ((a.appr k : ℤ_[p]) + (p : ℤ_[p]) ^ k * w) - a =
        (p : ℤ_[p]) ^ k * w + ((a.appr k : ℤ_[p]) - a) by ring]
    refine le_trans (PadicInt.nonarchimedean _ _) (max_le ?_
      (norm_sub_rev a (a.appr k : ℤ_[p]) ▸ PadicInt.norm_sub_appr_le a k))
    rw [PadicInt.norm_def, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
      norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact mul_le_of_le_one_right (by positivity) w.2

private lemma monna_shifted_inv {lo : ℝ} {k : ℤ} {y : ℝ}
    (ht : (y - lo) * (p : ℝ) ^ k ∈ I) :
    lo + (p : ℝ) ^ (-k) * (monnaInt p (monnaIntInv p ⟨(y - lo) * (p : ℝ) ^ k, ht⟩) : ℝ) = y := by
  have hval := congrArg Subtype.val (monnaInt_monnaIntInv p ⟨(y - lo) * (p : ℝ) ^ k, ht⟩)
  change lo + (p : ℝ) ^ (-k) * (monnaInt p (monnaIntInv p ⟨_, ht⟩) : ℝ) = y
  rw [hval]; dsimp only
  rw [mul_comm (y - lo), ← mul_assoc, ← zpow_add₀ (hp0 p).ne', neg_add_cancel, zpow_zero, one_mul,
    add_sub_cancel]

/-- Image of a closed ball in `ℤ_[p]` under `monnaInt` is a closed `p`-adic subinterval of `I`. -/
theorem monnaInt_image_closedBall (a : ℤ_[p]) (k : ℕ) :
    monnaInt p '' {z : ℤ_[p] | ‖z - a‖ ≤ (p : ℝ) ^ (-(k : ℤ))} =
      {y : I | (monnaInt p (a.appr k : ℤ_[p]) : ℝ) ≤ (y : ℝ) ∧
        (y : ℝ) ≤ (monnaInt p (a.appr k : ℤ_[p]) : ℝ) + (p : ℝ) ^ (-(k : ℤ))} := by
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_closedBall_padicInt_iff]
  refine ⟨fun ⟨_, ⟨w, rfl⟩, h⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · subst h; rw [monnaInt_add_p_pow_mul p (a.appr_lt k)]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (monnaInt p w).2.1),
      by nlinarith [zpow_nonneg (hp0 p).le (-(k : ℤ)), (monnaInt p w).2.2]⟩
  · have ht : ((y : ℝ) - monnaInt p (a.appr k : ℤ_[p])) * (p : ℝ) ^ (k : ℤ) ∈ I :=
      ⟨mul_nonneg (sub_nonneg.mpr hlo) (by positivity),
       (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq (by
         rw [← zpow_add₀ (hp0 p).ne', neg_add_cancel, zpow_zero])⟩
    refine ⟨_, ⟨monnaIntInv p ⟨_, ht⟩, rfl⟩, Subtype.ext ?_⟩
    rw [monnaInt_add_p_pow_mul p (a.appr_lt k)]; exact monna_shifted_inv p ht

private lemma monnaMap_disc_eval {M a : ℕ} (ha : a < p ^ M) {m k : ℤ} (hmk : m ≤ k) (z : ℤ_[p]) :
    monnaMap p ((p : ℚ_[p]) ^ m * ((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p])) +
        (p : ℚ_[p]) ^ k * (z : ℚ_[p])) =
      (p : ℝ) ^ (-m) * monnaMap p ((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p])) +
        (p : ℝ) ^ (-k) * (monnaInt p z : ℝ) := by
  have hzpow : (p : ℚ_[p]) ^ m * (((p : ℤ_[p]) ^ (k - m).toNat * z : ℤ_[p]) : ℚ_[p]) =
      (p : ℚ_[p]) ^ k * (z : ℚ_[p]) := by
    rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, ← mul_assoc,
      ← zpow_natCast (p : ℚ_[p]) (k - m).toNat, ← zpow_add₀ (hpQ0 p),
      show m + ((k - m).toNat : ℤ) = k by rw [Int.toNat_of_nonneg (by omega)]; ring]
  rw [show (p : ℚ_[p]) ^ m * ((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p])) +
      (p : ℚ_[p]) ^ k * (z : ℚ_[p]) =
      (p : ℚ_[p]) ^ m * ((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p]) +
        (((p : ℤ_[p]) ^ (k - m).toNat * z : ℤ_[p]) : ℚ_[p])) by rw [mul_add, hzpow],
    monnaMap_zpow_mul, monnaMap_coset_add p ha, monnaInt_p_pow_mul, mul_add, ← mul_assoc,
    ← zpow_add₀ (hp0 p).ne']
  congr 3; omega

/-- Image of a $p$-adic disc $p^m n + p^k \mathbb{Z}_p$ ($m \le k$) under `monnaMap`. -/
theorem monnaMap_image_disc {M a : ℕ} (ha : a < p ^ M) {m k : ℤ} (hmk : m ≤ k) :
    let n : ℚ_[p] := (p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p])
    monnaMap p '' {x : ℚ_[p] | ∃ z : ℤ_[p],
        x = (p : ℚ_[p]) ^ m * n + (p : ℚ_[p]) ^ k * (z : ℚ_[p])} =
      Set.Icc ((p : ℝ) ^ (-m) * monnaMap p n)
        ((p : ℝ) ^ (-m) * monnaMap p n + (p : ℝ) ^ (-k)) := by
  intro n; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun ⟨_, ⟨z, rfl⟩, h⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · subst h; rw [monnaMap_disc_eval p ha hmk]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (monnaInt p z).2.1),
      by nlinarith [zpow_nonneg (hp0 p).le (-k), (monnaInt p z).2.2]⟩
  · have ht : (y - (p : ℝ) ^ (-m) * monnaMap p n) * (p : ℝ) ^ k ∈ I :=
      ⟨mul_nonneg (sub_nonneg.mpr hlo) (by positivity),
       (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq (by
         rw [← zpow_add₀ (hp0 p).ne', neg_add_cancel, zpow_zero])⟩
    refine ⟨_, ⟨monnaIntInv p ⟨_, ht⟩, rfl⟩, ?_⟩
    rw [monnaMap_disc_eval p ha hmk]; exact monna_shifted_inv p ht

/-- The countable rational exceptional set $N_p = \{a / p^n \mid a \in \mathbb{N} \setminus \{0\},
n \ge 1\} \subset \mathbb{Q}_p$ where real base-$p$ expansions are non-unique. -/
def monnaExceptionalSet : Set ℚ_[p] :=
  {x | ∃ (a n : ℕ), 0 < a ∧ 1 ≤ n ∧ x = (a : ℚ_[p]) / (p : ℚ_[p]) ^ n}

/-- The exceptional set $N_p$ is countable. -/
theorem countable_monnaExceptionalSet : (monnaExceptionalSet p).Countable :=
  (Set.countable_range fun q : ℕ × ℕ ↦ (q.1 : ℚ_[p]) / (p : ℚ_[p]) ^ q.2).mono <| by
    rintro x ⟨a, n, _, _, rfl⟩; exact ⟨(a, n), rfl⟩

private lemma monnaInt_iterate_digitShift_succ (z : ℤ_[p]) (k : ℕ) :
    (monnaInt p ((PadicInt.digitShift (p := p))^[k] z) : ℝ) =
      (z.digit k : ℝ) * (p : ℝ)⁻¹ +
        (p : ℝ)⁻¹ * (monnaInt p ((PadicInt.digitShift (p := p))^[k + 1] z) : ℝ) := by
  have hlt : z.digit k < p ^ 1 := by rw [pow_one]; exact z.digit_lt k
  have heq : (PadicInt.digitShift (p := p))^[k] z =
      (z.digit k : ℤ_[p]) + (p : ℤ_[p]) ^ 1 * (PadicInt.digitShift (p := p))^[k + 1] z := by
    conv_lhs =>
      rw [PadicInt.eq_digit_zero_add_mul_digitShift ((PadicInt.digitShift (p := p))^[k] z)]
    rw [show ((PadicInt.digitShift (p := p))^[k] z).digit 0 = z.digit k by
      simpa using PadicInt.digit_iterate_digitShift z k 0, pow_one, Function.iterate_succ_apply']
  rw [heq, monnaInt_add_p_pow_mul p hlt, monnaInt_natCast_lt p hlt]
  simp [PadicInt.digit_zero, PadicInt.appr_natCast, Nat.mod_eq_of_lt (z.digit_lt k)]

private lemma monnaInt_eq_digit_split {z₁ z₂ : ℤ_[p]} (h : monnaInt p z₁ = monnaInt p z₂)
    (hne : z₁ ≠ z₂) : ∃ k : ℕ, z₁.digit k ≠ z₂.digit k ∧
      (z₁.digit k : ℝ) + (monnaInt p ((PadicInt.digitShift (p := p))^[k + 1] z₁) : ℝ) =
        (z₂.digit k : ℝ) + (monnaInt p ((PadicInt.digitShift (p := p))^[k + 1] z₂) : ℝ) := by
  obtain ⟨k, happr, hk⟩ := first_diff_digit p hne
  have hsum := congrArg Subtype.val h
  rw [monnaInt_appr_add_digitShift p z₁ k, monnaInt_appr_add_digitShift p z₂ k, happr] at hsum
  have hs := mul_left_cancel₀ (zpow_ne_zero _ (hp0 p).ne') (add_left_cancel hsum)
  rw [monnaInt_iterate_digitShift_succ p z₁ k, monnaInt_iterate_digitShift_succ p z₂ k] at hs
  have hs' := congrArg ((p : ℝ) * ·) hs; field_simp [(hp0 p).ne'] at hs'; exact ⟨k, hk, hs'⟩

/-- Any two `ℤ_[p]` elements with equal `monnaInt` image are equal unless one is in `ℕ_{>0}`. -/
lemma eq_or_natCast_of_monnaInt_eq {z₁ z₂ : ℤ_[p]} (h : monnaInt p z₁ = monnaInt p z₂) :
    z₁ = z₂ ∨ (∃ a : ℕ, 0 < a ∧ z₁ = (a : ℤ_[p])) ∨ (∃ a : ℕ, 0 < a ∧ z₂ = (a : ℤ_[p])) := by
  by_cases h12 : z₁ = z₂; · exact Or.inl h12
  obtain ⟨k, hk, hs⟩ := monnaInt_eq_digit_split p h h12
  have hnat (z : ℤ_[p]) (hdk : 0 < z.digit k)
      (h0 : (monnaInt p ((PadicInt.digitShift (p := p))^[k + 1] z) : ℝ) = 0) :
      ∃ a : ℕ, 0 < a ∧ z = (a : ℤ_[p]) :=
    ⟨z.appr (k + 1), by have := PadicInt.appr_succ_eq_add_digit_mul_pow z k
                        have := Nat.mul_pos hdk (pow_pos (Fact.out : p.Prime).pos k); omega,
      by have heq := PadicInt.eq_appr_add_pow_mul_iterate_digitShift z (k + 1)
         rwa [eq_zero_of_monnaInt_eq_zero p h0, mul_zero, add_zero] at heq⟩
  have h1 := (monnaInt p ((PadicInt.digitShift (p := p))^[k + 1] z₁)).2
  have h2 := (monnaInt p ((PadicInt.digitShift (p := p))^[k + 1] z₂)).2
  rcases lt_trichotomy (z₁.digit k) (z₂.digit k) with hlt | heq | hgt
  · have : (z₁.digit k : ℝ) + 1 ≤ z₂.digit k := by exact_mod_cast hlt
    exact Or.inr (Or.inr (hnat z₂ (Nat.zero_lt_of_lt hlt) (by linarith [h1.2, h2.1])))
  · exact absurd heq hk
  · have : (z₂.digit k : ℝ) + 1 ≤ z₁.digit k := by exact_mod_cast hgt
    exact Or.inr (Or.inl (hnat z₁ (Nat.zero_lt_of_lt hgt) (by linarith [h2.2, h1.1])))

/-- `monnaInt` is injective on natural numbers below `p ^ K`. -/
lemma natCast_eq_of_monnaInt_eq {a b K : ℕ} (ha : a < p ^ K) (hb : b < p ^ K)
    (h : monnaInt p (a : ℤ_[p]) = monnaInt p (b : ℤ_[p])) : a = b := by
  by_contra hne
  have hab : (a : ℤ_[p]) ≠ (b : ℤ_[p]) := fun h0 ↦ hne <| by
    have := congrArg (fun x : ℤ_[p] ↦ x.appr K) h0
    rwa [PadicInt.appr_natCast, PadicInt.appr_natCast, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb] at this
  obtain ⟨k, hk, hs⟩ := monnaInt_eq_digit_split p h hab
  have hlt1 (u : ℕ) (hu : u < p ^ K) :
      (monnaInt p ((PadicInt.digitShift (p := p))^[k + 1] (u : ℤ_[p])) : ℝ) < 1 :=
    lt_of_le_of_ne (monnaInt p _).2.2 fun h1 ↦ by
      have hd := congrArg (fun z : ℤ_[p] ↦ z.digit K) (eq_neg_one_of_monnaInt_eq_one p h1)
      rw [PadicInt.digit_iterate_digitShift, PadicInt.neg_one_digit,
        digit_natCast_eq_zero_of_lt p hu (Nat.le_add_right K (k + 1))] at hd
      have := (Fact.out : p.Prime).two_le; omega
  have ha0 := (monnaInt p ((PadicInt.digitShift (p := p))^[k + 1] (a : ℤ_[p]))).2.1
  have hb0 := (monnaInt p ((PadicInt.digitShift (p := p))^[k + 1] (b : ℤ_[p]))).2.1
  have ha1 := hlt1 a ha; have hb1 := hlt1 b hb
  rcases lt_trichotomy ((a : ℤ_[p]).digit k) ((b : ℤ_[p]).digit k) with hlt | heq | hgt
  · have : (((a : ℤ_[p]).digit k : ℝ) + 1) ≤ (b : ℤ_[p]).digit k := by exact_mod_cast hlt
    linarith
  · exact hk heq
  · have : (((b : ℤ_[p]).digit k : ℝ) + 1) ≤ (a : ℤ_[p]).digit k := by exact_mod_cast hgt
    linarith

private lemma exists_non_natCast_monnaInt_eq {a : ℕ} (ha : 0 < a) :
    ∃ z' : ℤ_[p], (∀ b : ℕ, 0 < b → z' ≠ (b : ℤ_[p])) ∧
      monnaInt p z' = monnaInt p (a : ℤ_[p]) := by
  let k := Nat.log p a
  have hlog_lt : a < p ^ (k + 1) := Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt a
  have happr : (a : ℤ_[p]).appr (k + 1) = a := by
    rw [PadicInt.appr_natCast, Nat.mod_eq_of_lt hlog_lt]
  have hk_pos : 1 ≤ (a : ℤ_[p]).digit k := by
    rw [PadicInt.digit_eq_appr_div, happr]
    exact Nat.div_pos (Nat.pow_log_le_self p ha.ne') (pow_pos (Fact.out : p.Prime).pos k)
  let c := (a : ℤ_[p]).appr k + ((a : ℤ_[p]).digit k - 1) * p ^ k
  have hc_lt : c < p ^ (k + 1) := by
    have hs := PadicInt.appr_succ_eq_add_digit_mul_pow (a : ℤ_[p]) k; rw [happr] at hs
    have := Nat.le_mul_of_pos_left (p ^ k) hk_pos
    have : c = a - p ^ k := by
      rw [show c = (a : ℤ_[p]).appr k + ((a : ℤ_[p]).digit k * p ^ k - p ^ k) by
        dsimp [c]; rw [Nat.sub_mul, one_mul]]; omega
    omega
  refine ⟨(c : ℤ_[p]) + (p : ℤ_[p]) ^ (k + 1) * (-1 : ℤ_[p]), fun b _ hzb ↦ ?_, Subtype.ext ?_⟩
  · have hdig := congrArg (fun w : ℤ_[p] ↦ w.digit (k + 1 + b)) hzb
    rw [digit_add_p_pow_mul_eq p hc_lt (-1), ite_eq_right_iff.mpr (by omega),
      PadicInt.neg_one_digit, digit_natCast_eq_zero_of_lt p (lt_of_lt_of_le
        (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left b (k + 1)))) le_rfl] at hdig
    have := (Fact.out : p.Prime).two_le; omega
  · have hce : (c : ℤ_[p]) = ((a : ℤ_[p]).appr k : ℤ_[p]) +
        (p : ℤ_[p]) ^ k * (((a : ℤ_[p]).digit k - 1 : ℕ) : ℤ_[p]) := by dsimp [c]; push_cast; ring
    have htail : ∀ i < k + 1,
        (c : ℤ_[p]).digit i = if i = k then (a : ℤ_[p]).digit k - 1 else (a : ℤ_[p]).digit i := by
      intro i hik; rw [hce, digit_add_p_pow_mul_eq p ((a : ℤ_[p]).appr_lt k)]
      by_cases hi : i < k
      · have h1 : ((a : ℤ_[p]).appr k : ℤ_[p]).appr (i + 1) = (a : ℤ_[p]).appr (i + 1) := by
          rw [PadicInt.appr_natCast]; exact PadicInt.appr_mod_pow _ (Nat.succ_le_of_lt hi)
        have h0 : ((a : ℤ_[p]).appr k : ℤ_[p]).appr i = (a : ℤ_[p]).appr i := by
          rw [PadicInt.appr_natCast]; exact PadicInt.appr_mod_pow _ hi.le
        rw [ite_eq_left hi, ite_eq_right (by omega),
          PadicInt.digit_def, PadicInt.digit_def, h1, h0]
      · have hik_eq : i = k := by omega
        subst hik_eq
        simp [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) ((a : ℤ_[p]).digit_lt _))]
    rw [monnaInt_add_p_pow_mul p hc_lt (-1), monnaInt_neg_one, Set.Icc.coe_one, mul_one,
      monnaInt_natCast_lt p hc_lt, monnaInt_natCast_lt p hlog_lt,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl fun i hi ↦ by
        have := Finset.mem_range.mp hi
        rw [htail i (by omega), ite_eq_right_iff.mpr (by omega)],
      show (c : ℤ_[p]).digit k = (a : ℤ_[p]).digit k - 1 by simpa using htail k (by omega),
      Nat.cast_sub hk_pos, Nat.cast_one, show -(↑(k + 1) : ℤ) = -(k + 1 : ℤ) by omega]; ring

private lemma notMem_monnaExceptionalSet_of_not_nat {M : ℕ} {w : ℤ_[p]}
    (hw : ∀ a : ℕ, 0 < a → w ≠ (a : ℤ_[p])) :
    (p : ℚ_[p]) ^ (-(M : ℤ)) * (w : ℚ_[p]) ∉ monnaExceptionalSet p := by
  rintro ⟨a, n, ha, _, hxeq⟩
  have hQ : ((p : ℤ_[p]) ^ n * w : ℤ_[p]) = ((a * p ^ M : ℕ) : ℤ_[p]) := Subtype.ext <| by
    rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_natCast]
    have hmul := congrArg ((p : ℚ_[p]) ^ (M : ℤ) * ·) hxeq
    rw [pQ_cancel p (add_neg_cancel _), zpow_natCast] at hmul
    rw [Nat.cast_mul, Nat.cast_pow, hmul]; field_simp [pow_ne_zero n (hpQ0 p)]
  let K := a * p ^ M + 1
  have hlt_K : a * p ^ M < p ^ K :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨b, hb⟩ := (PadicInt.exists_forall_ge_digit_eq_zero_iff w).mp ⟨K, fun j hj ↦ by
    have hdig := congrArg (fun u : ℤ_[p] ↦ u.digit (j + n)) hQ
    rw [show ((p : ℤ_[p]) ^ n * w).digit (j + n) = w.digit j from by
      simpa [show ¬ j + n < n by omega] using
        digit_add_p_pow_mul_eq p (pow_pos (Fact.out : p.Prime).pos n) w (j + n),
      digit_natCast_eq_zero_of_lt p hlt_K (le_trans hj (Nat.le_add_right j n))] at hdig
    exact hdig⟩
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; rw [← hb, Nat.cast_zero, mul_zero] at hQ
    have hap := congrArg (fun x : ℤ_[p] ↦ x.appr K) hQ
    rw [show (0 : ℤ_[p]).appr K = 0 from PadicInt.appr_natCast 0 K,
      PadicInt.appr_natCast, Nat.mod_eq_of_lt hlt_K] at hap
    exact Nat.ne_of_gt (Nat.mul_pos ha (pow_pos (Fact.out : p.Prime).pos M)) hap.symm
  exact hw b hb0 hb.symm

private lemma digit_monnaIntInv_nat_div {j k i : ℕ} (hj : j < p ^ k) (hi : k ≤ i)
    (ht : (j : ℝ) / (p : ℝ) ^ k ∈ I) :
    (monnaIntInv p ⟨(j : ℝ) / (p : ℝ) ^ k, ht⟩).digit i = 0 := by
  have hne1 : ((⟨(j : ℝ) / (p : ℝ) ^ k, ht⟩ : I) : ℝ) ≠ 1 :=
    ne_of_lt ((div_lt_one (pow_pos (hp0 p) k)).mpr (by exact_mod_cast hj))
  rw [show monnaIntInv p ⟨(j : ℝ) / (p : ℝ) ^ k, ht⟩ =
      ∑' r : ℕ, (monnaDigit p ((j : ℝ) / (p : ℝ) ^ k) r : ℤ_[p]) * (p : ℤ_[p]) ^ r by
    dsimp only [monnaIntInv]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
    PadicInt.digit_tsum_natCast_mul_pow (monnaDigit_lt p _)]
  have hmul : (j : ℝ) / (p : ℝ) ^ k * (p : ℝ) ^ (i + 1) = ((j * p ^ (i + 1 - k) : ℕ) : ℝ) := by
    rw [show (p : ℝ) ^ (i + 1) = (p : ℝ) ^ k * (p : ℝ) ^ (i + 1 - k) from by
      rw [← pow_add]; congr 1; omega, Nat.cast_mul, Nat.cast_pow]
    field_simp [pow_ne_zero k (hp0 p).ne']
  dsimp only [monnaDigit]
  rw [hmul, Nat.floor_natCast, show i + 1 - k = (i - k) + 1 by omega, pow_succ, ← mul_assoc,
    Nat.mul_mod_left]

/-- The Monna map restricts to a bijection $\mathbb{Q}_p \setminus N_p \xrightarrow{\sim}
[0, \infty)$. -/
theorem monnaMap_bijOn_compl :
    Set.BijOn (monnaMap p) (Set.univ \ monnaExceptionalSet p) (Set.Ici (0 : ℝ)) := by
  refine ⟨fun x _ ↦ monnaMap_nonneg p x, ?_, ?_⟩
  · rintro x₁ ⟨_, hx₁⟩ x₂ ⟨_, hx₂⟩ hmap
    let M := max 1 (max (-x₁.valuation).toNat (-x₂.valuation).toNat)
    have hm1 : ‖(p : ℚ_[p]) ^ M * x₁‖ ≤ 1 :=
      norm_pow_mul_le_one p (le_trans (le_max_left _ _) (le_max_right _ _))
    have hm2 : ‖(p : ℚ_[p]) ^ M * x₂‖ ≤ 1 :=
      norm_pow_mul_le_one p (le_trans (le_max_right _ _) (le_max_right _ _))
    have hz_int : monnaInt p ⟨(p : ℚ_[p]) ^ M * x₁, hm1⟩ =
        monnaInt p ⟨(p : ℚ_[p]) ^ M * x₂, hm2⟩ := Subtype.ext (mul_left_cancel₀
      (pow_ne_zero M (hp0 p).ne') ((monnaMap_eq_pow_mul_monnaInt p hm1).symm.trans
        (hmap.trans (monnaMap_eq_pow_mul_monnaInt p hm2))))
    have hnot_ex {x : ℚ_[p]} {hm : ‖(p : ℚ_[p]) ^ M * x‖ ≤ 1} (hx : x ∉ monnaExceptionalSet p)
        {a : ℕ} (ha : 0 < a) (hza : (⟨(p : ℚ_[p]) ^ M * x, hm⟩ : ℤ_[p]) = (a : ℤ_[p])) : False :=
      hx ⟨a, M, ha, le_max_left _ _, eq_div_of_mul_eq (pow_ne_zero M (hpQ0 p)) (by
        rw [mul_comm]
        simpa [PadicInt.coe_natCast] using congrArg (Subtype.val : ℤ_[p] → ℚ_[p]) hza)⟩
    rcases eq_or_natCast_of_monnaInt_eq p hz_int with h12 | ⟨a, ha, hza⟩ | ⟨a, ha, hza⟩
    · exact mul_left_cancel₀ (pow_ne_zero M (hpQ0 p)) (congrArg (Subtype.val : ℤ_[p] → ℚ_[p]) h12)
    · exact False.elim (hnot_ex hx₁ ha hza)
    · exact False.elim (hnot_ex hx₂ ha hza)
  · intro y hy
    obtain ⟨M, hy_lt⟩ := pow_unbounded_of_one_lt (max 1 y) (hp1 p)
    have htI : y / (p : ℝ) ^ M ∈ I := ⟨div_nonneg hy (by positivity),
      (div_le_one (pow_pos (hp0 p) M)).mpr (le_trans (le_max_right 1 y) hy_lt.le)⟩
    let z := monnaIntInv p ⟨y / (p : ℝ) ^ M, htI⟩
    have hval {w : ℤ_[p]} (hw : monnaInt p w = monnaInt p z) :
        monnaMap p ((p : ℚ_[p]) ^ (-(M : ℤ)) * (w : ℚ_[p])) = y := by
      rw [monnaMap_zpow_mul, neg_neg, monnaMap_coe_padicInt, hw,
        congrArg Subtype.val (monnaInt_monnaIntInv p ⟨y / (p : ℝ) ^ M, htI⟩), zpow_natCast,
        mul_div_cancel₀ _ (pow_ne_zero M (hp0 p).ne')]
    by_cases hnat : ∃ a : ℕ, 0 < a ∧ z = (a : ℤ_[p])
    · obtain ⟨a, ha, hza⟩ := hnat
      obtain ⟨z', hz'_not, hz'_eq⟩ := exists_non_natCast_monnaInt_eq p ha
      exact ⟨_, ⟨trivial, notMem_monnaExceptionalSet_of_not_nat p hz'_not⟩,
        hval (hz'_eq.trans (congrArg (monnaInt p) hza.symm))⟩
    · push Not at hnat
      exact ⟨_, ⟨trivial, notMem_monnaExceptionalSet_of_not_nat p hnat⟩, hval rfl⟩

/-- Reversed `k`-digit base-`p` integer value of `a`. -/
def padicRevDigits (k a : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (a : ℤ_[p]).digit i * p ^ (k - 1 - i)

/-- Definitional unfolding of `padicRevDigits`. -/
theorem padicRevDigits_def (k a : ℕ) :
    padicRevDigits p k a = ∑ i ∈ Finset.range k, (a : ℤ_[p]).digit i * p ^ (k - 1 - i) := by rfl

/-- On `a < p ^ M`, `monnaInt p a` equals `padicRevDigits p M a / p ^ M`. -/
lemma monnaInt_natCast_eq_div {b M : ℕ} (hb : b < p ^ M) :
    (monnaInt p (b : ℤ_[p]) : ℝ) = (padicRevDigits p M b : ℝ) / (p : ℝ) ^ M := by
  rw [monnaInt_natCast_lt p hb]
  have hmul : (padicRevDigits p M b : ℝ) =
      (p : ℝ) ^ M * ∑ i ∈ Finset.range M, ((b : ℤ_[p]).digit i : ℝ) * (p : ℝ) ^ (-(i + 1 : ℤ)) := by
    rw [Finset.mul_sum]; dsimp [padicRevDigits]; rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by
      have := Finset.mem_range.mp hi
      rw [Nat.cast_mul, Nat.cast_pow, ← zpow_natCast (p : ℝ) M, ← zpow_natCast (p : ℝ) (M - 1 - i),
        mul_left_comm, ← zpow_add₀ (hp0 p).ne',
        show (M : ℤ) + -(i + 1 : ℤ) = ((M - 1 - i : ℕ) : ℤ) by omega]
  rw [hmul, mul_comm ((p : ℝ) ^ M), mul_div_cancel_right₀ _ (pow_ne_zero M (hp0 p).ne')]

/-- On `a < p ^ M`, `monnaMap p (p ^ (-M) * a)` equals `padicRevDigits p M a`. -/
lemma monnaMap_coset_eq_revDigits {M a : ℕ} (ha : a < p ^ M) :
    monnaMap p ((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p])) = (padicRevDigits p M a : ℝ) := by
  have h1 := monnaMap_zpow_mul p (-(M : ℤ)) ((a : ℤ_[p]) : ℚ_[p])
  rwa [monnaMap_coe_padicInt, neg_neg, PadicInt.coe_natCast, monnaInt_natCast_eq_div p ha,
    zpow_natCast, mul_div_cancel₀ _ (pow_ne_zero M (hp0 p).ne')] at h1

private lemma revDigits_eq_zero_iff {M a : ℕ} (ha : a < p ^ M) :
    padicRevDigits p M a = 0 ↔ a = 0 := ⟨fun h0 ↦ natCast_eq_of_monnaInt_eq p ha
  (Nat.zero_lt_of_lt ha) (Subtype.ext <| by
    have h := monnaMap_zpow_mul p (M : ℤ) ((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p]))
    rw [pQ_cancel p (add_neg_cancel _), monnaMap_coset_eq_revDigits p ha, h0, Nat.cast_zero,
      mul_zero, ← PadicInt.coe_natCast, monnaMap_coe_padicInt] at h
    rw [h, Nat.cast_zero, monnaInt_zero, Set.Icc.coe_zero]),
  fun h0 ↦ by
    have h := monnaMap_coset_eq_revDigits p ha; subst h0
    have h0' : (monnaMap p ((p : ℚ_[p]) ^ (-(M : ℤ)) * (0 : ℕ))) = 0 := by
      simpa [monnaInt_zero] using monnaMap_coe_padicInt p (0 : ℤ_[p])
    exact Nat.cast_eq_zero.mp (h.symm.trans h0')⟩

private lemma exists_two_preimages_monnaMap {K : ℤ} {B : ℕ} (hB : 0 < B) :
    ∃ x₁ x₂ : ℚ_[p], x₁ ≠ x₂ ∧
      monnaMap p x₁ = (p : ℝ) ^ (-K) * (B : ℝ) ∧ monnaMap p x₂ = (p : ℝ) ^ (-K) * (B : ℝ) := by
  have hB_lt : B < p ^ B := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have htB : (B : ℝ) / (p : ℝ) ^ B ∈ I :=
    ⟨by positivity, (div_le_one (pow_pos (hp0 p) B)).mpr (by exact_mod_cast hB_lt.le)⟩
  obtain ⟨A, hAwB⟩ := (PadicInt.exists_forall_ge_digit_eq_zero_iff (monnaIntInv p ⟨_, htB⟩)).mp
    ⟨B, fun i hi ↦ digit_monnaIntInv_nat_div p hB_lt hi htB⟩
  have hmonna_A : (monnaInt p (A : ℤ_[p]) : ℝ) = (B : ℝ) / (p : ℝ) ^ B :=
    hAwB ▸ congrArg Subtype.val (monnaInt_monnaIntInv p ⟨_, htB⟩)
  have hA_pos : 0 < A := Nat.pos_of_ne_zero fun hA0 ↦ by
    subst hA0; rw [Nat.cast_zero, monnaInt_zero, Set.Icc.coe_zero] at hmonna_A
    exact Nat.ne_of_gt hB (Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hmonna_A.symm).resolve_right
      (pow_ne_zero B (hp0 p).ne')))
  obtain ⟨z', hz'_not, hz'_eq⟩ := exists_non_natCast_monnaInt_eq p hA_pos
  have heval (w : ℤ_[p]) (hw : monnaInt p w = monnaInt p (A : ℤ_[p])) :
      monnaMap p ((p : ℚ_[p]) ^ (K - (B : ℤ)) * (w : ℚ_[p])) = (p : ℝ) ^ (-K) * (B : ℝ) := by
    rw [monnaMap_zpow_mul, monnaMap_coe_padicInt, hw, hmonna_A,
      show -(K - (B : ℤ)) = -K + (B : ℤ) by ring, zpow_add₀ (hp0 p).ne', zpow_natCast,
      mul_assoc, mul_div_cancel₀ _ (pow_ne_zero B (hp0 p).ne')]
  refine ⟨_, _, fun h12 ↦ ?_, heval (A : ℤ_[p]) rfl, heval z' hz'_eq⟩
  have hmul := congrArg ((p : ℚ_[p]) ^ ((B : ℤ) - K) * ·) h12
  rw [pQ_cancel p (by ring), pQ_cancel p (by ring)] at hmul
  exact hz'_not A hA_pos (Subtype.ext (by simpa [PadicInt.coe_natCast] using hmul)).symm

private lemma mem_disc_zero_of_monnaMap_mem {M a d : ℕ} (ha : a < p ^ M) {x : ℚ_[p]}
    (hlo : if a = 0 then monnaMap p ((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p])) ≤ monnaMap p x
      else monnaMap p ((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p])) < monnaMap p x)
    (hhi : monnaMap p x < monnaMap p ((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p])) +
      (p : ℝ) ^ (-(d : ℤ))) :
    ∃ w : ℤ_[p], x = (p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p]) + (p : ℚ_[p]) ^ d * (w : ℚ_[p]) := by
  let N0 := (-x.valuation).toNat; let K := max M N0
  let w0 : ℤ_[p] := ⟨(p : ℚ_[p]) ^ N0 * x, norm_pow_toNat_neg_valuation_mul_le_one p x⟩
  let a' := w0.appr N0 * p ^ (K - N0); let z' := (PadicInt.digitShift (p := p))^[N0] w0
  have hmul_lt {u R : ℕ} (hu : u < p ^ R) (hRK : R ≤ K) : u * p ^ (K - R) < p ^ K :=
    (Nat.mul_lt_mul_of_pos_right hu (pow_pos (Fact.out : p.Prime).pos _)).trans_le
      (by rw [← pow_add, Nat.add_sub_of_le hRK])
  have haK := hmul_lt ha (le_max_left M N0)
  have ha'K := hmul_lt (w0.appr_lt N0) (le_max_right M N0)
  have hzpow_mul (u R : ℕ) (hRK : R ≤ K) : (p : ℚ_[p]) ^ (-(K : ℤ)) *
      ((u * p ^ (K - R) : ℕ) : ℚ_[p]) = (p : ℚ_[p]) ^ (-(R : ℤ)) * (u : ℚ_[p]) := by
    rw [Nat.cast_mul, Nat.cast_pow, show -(K : ℤ) = -(R : ℤ) + -((K - R : ℕ) : ℤ) by omega,
      zpow_add₀ (hpQ0 p), mul_assoc, mul_left_comm ((p : ℚ_[p]) ^ (-((K - R : ℕ) : ℤ))),
      ← zpow_natCast (p : ℚ_[p]) (K - R), ← zpow_add₀ (hpQ0 p), neg_add_cancel, zpow_zero,
      mul_one]
  have hx_eq : x = (p : ℚ_[p]) ^ (-(K : ℤ)) * (a' : ℚ_[p]) + (z' : ℚ_[p]) := by
    have hw : (w0 : ℚ_[p]) = (w0.appr N0 : ℚ_[p]) + (p : ℚ_[p]) ^ N0 * (z' : ℚ_[p]) := by
      simpa [PadicInt.coe_natCast] using congrArg (Subtype.val : ℤ_[p] → ℚ_[p])
        (PadicInt.eq_appr_add_pow_mul_iterate_digitShift w0 N0)
    have hxw : x = (p : ℚ_[p]) ^ (-(N0 : ℤ)) * (w0 : ℚ_[p]) := by
      change x = (p : ℚ_[p]) ^ (-(N0 : ℤ)) * ((p : ℚ_[p]) ^ N0 * x)
      rw [← zpow_natCast (p : ℚ_[p]) N0, pQ_cancel p (neg_add_cancel _)]
    rw [hzpow_mul _ _ (le_max_right M N0), hxw, hw, mul_add, ← zpow_natCast (p : ℚ_[p]) N0,
      pQ_cancel p (neg_add_cancel _)]
  have hn_eq : (p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p]) =
      (p : ℚ_[p]) ^ (-(K : ℤ)) * ((a * p ^ (K - M) : ℕ) : ℚ_[p]) :=
    (hzpow_mul _ _ (le_max_left M N0)).symm
  have hN1 := monnaMap_coset_eq_revDigits p ha; have hN2 := monnaMap_coset_eq_revDigits p ha'K
  have hmap : monnaMap p x = (padicRevDigits p K a' : ℝ) + (monnaInt p z' : ℝ) := by
    rw [hx_eq, monnaMap_coset_add p ha'K, hN2]
  have hN12 : padicRevDigits p M a = padicRevDigits p K a' := by
    have hd1 : (p : ℝ) ^ (-(d : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (hp1 p).le (by omega)
    have h1 : padicRevDigits p M a ≤ padicRevDigits p K a' := by
      by_contra hlt; push Not at hlt
      have hc : (padicRevDigits p K a' : ℝ) + 1 ≤ padicRevDigits p M a := by exact_mod_cast hlt
      by_cases hm1 : (monnaInt p z' : ℝ) = 1
      · have heq0 : a ≠ 0 := fun ha0 ↦ by have := (revDigits_eq_zero_iff p ha).mpr ha0; omega
        rw [ite_eq_right_iff.mpr (by omega), hN1, hmap] at hlo; linarith
      · have hlt1 := lt_of_le_of_ne (monnaInt p z').2.2 hm1
        have hlo_real : (padicRevDigits p M a : ℝ) ≤ padicRevDigits p K a' + (monnaInt p z' : ℝ) :=
          hmap ▸ (by rw [← hN1]; split_ifs at hlo <;> linarith)
        linarith
    have h2 : padicRevDigits p K a' ≤ padicRevDigits p M a := by
      by_contra hlt; push Not at hlt
      have hc : (padicRevDigits p M a : ℝ) + 1 ≤ padicRevDigits p K a' := by exact_mod_cast hlt
      rw [hN1, hmap] at hhi; linarith [(monnaInt p z').2.1]
    omega
  have haeq : a' = a * p ^ (K - M) := natCast_eq_of_monnaInt_eq p ha'K haK (Subtype.ext <| by
    have eval_z (u : ℕ) : (p : ℝ) ^ (K : ℤ) * (monnaInt p (u : ℤ_[p]) : ℝ) =
        monnaMap p ((p : ℚ_[p]) ^ (-(K : ℤ)) * (u : ℚ_[p])) := by
      rw [← monnaMap_coe_padicInt, PadicInt.coe_natCast]
      simpa using (monnaMap_zpow_mul p (-(K : ℤ)) (u : ℚ_[p])).symm
    exact mul_left_cancel₀ (zpow_ne_zero (K : ℤ) (hp0 p).ne') (by
      rw [eval_z, eval_z, ← hn_eq, hN1, hN2, hN12]))
  have hhi2 : (monnaInt p z' : ℝ) < (p : ℝ) ^ (-(d : ℤ)) := by rw [hN1, hmap, hN12] at hhi; linarith
  have hz_dig : ∀ i < d, z'.digit i = 0 := fun i hid ↦ by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (z'.digit i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have hle : (z'.digit i : ℝ) * (p : ℝ) ^ (-(i + 1 : ℤ)) ≤ (monnaInt p z' : ℝ) :=
      (monnaInt_def p z') ▸ (summable_monna_digits p z'.digit_lt).le_tsum i fun _ _ ↦ by positivity
    have hpow : (p : ℝ) ^ (-(d : ℤ)) ≤ (p : ℝ) ^ (-(i + 1 : ℤ)) :=
      (zpow_le_zpow_iff_right₀ (hp1 p)).mpr (by omega)
    nlinarith [zpow_pos (hp0 p) (-(i + 1 : ℤ))]
  have hz_eq : z' = (p : ℤ_[p]) ^ d * ((PadicInt.digitShift (p := p))^[d] z') := by
    have h := PadicInt.eq_appr_add_pow_mul_iterate_digitShift z' d
    have hzappr : z'.appr d = 0 := by
      rw [PadicInt.appr_eq_sum_digit_mul_pow]
      exact Finset.sum_eq_zero fun i hi ↦ by simp [hz_dig i (Finset.mem_range.mp hi)]
    rwa [hzappr, Nat.cast_zero, zero_add] at h
  refine ⟨(PadicInt.digitShift (p := p))^[d] z', ?_⟩
  rw [hx_eq, haeq, ← hn_eq]; conv_lhs => rw [hz_eq]
  rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]

/-- Image of the complement of a $p$-adic disc $p^m n + p^k \mathbb{Z}_p$ ($m \le k$) under
`monnaMap`. -/
theorem monnaMap_image_compl_disc {M a : ℕ} (ha : a < p ^ M) {m k : ℤ} (hmk : m ≤ k) :
    let n : ℚ_[p] := (p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p])
    monnaMap p '' (Set.univ \
        {x : ℚ_[p] | ∃ z : ℤ_[p], x = (p : ℚ_[p]) ^ m * n + (p : ℚ_[p]) ^ k * (z : ℚ_[p])}) =
      if a = 0 then Set.Ici (0 : ℝ) \ Set.Ico 0 ((p : ℝ) ^ (-k))
      else Set.Ici (0 : ℝ) \ Set.Ioo ((p : ℝ) ^ (-m) * monnaMap p n)
          ((p : ℝ) ^ (-m) * monnaMap p n + (p : ℝ) ^ (-k)) := by
  intro n; let d := (k - m).toNat; have hN1 := monnaMap_coset_eq_revDigits p ha
  let D : Set ℚ_[p] :=
    {x : ℚ_[p] | ∃ z : ℤ_[p], x = (p : ℚ_[p]) ^ m * n + (p : ℚ_[p]) ^ k * (z : ℚ_[p])}
  have hin_D_of {x : ℚ_[p]}
      (hlo : if a = 0 then (p : ℝ) ^ (-m) * monnaMap p n ≤ monnaMap p x
        else (p : ℝ) ^ (-m) * monnaMap p n < monnaMap p x)
      (hhi : monnaMap p x < (p : ℝ) ^ (-m) * monnaMap p n + (p : ℝ) ^ (-k)) : x ∈ D := by
    have hpm : (0 : ℝ) < (p : ℝ) ^ m := zpow_pos (hp0 p) m
    have hlo' : if a = 0 then monnaMap p n ≤ monnaMap p ((p : ℚ_[p]) ^ (-m) * x)
        else monnaMap p n < monnaMap p ((p : ℚ_[p]) ^ (-m) * x) := by
      by_cases ha0 : a = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha0 h)] at hlo ⊢
        conv_rhs => rw [monnaMap_zpow_mul, neg_neg]
        exact le_trans (pR_cancel p (add_neg_cancel _) _).symm.le
          (mul_le_mul_of_nonneg_left hlo hpm.le)
      · rw [ite_eq_right_iff.mpr (by omega)] at hlo ⊢
        conv_rhs => rw [monnaMap_zpow_mul, neg_neg]
        exact lt_of_eq_of_lt (pR_cancel p (add_neg_cancel _) _).symm
          (mul_lt_mul_of_pos_left hlo hpm)
    have hhi' : monnaMap p ((p : ℚ_[p]) ^ (-m) * x) < monnaMap p n + (p : ℝ) ^ (-(d : ℤ)) := by
      rw [monnaMap_zpow_mul, neg_neg]
      calc (p : ℝ) ^ m * monnaMap p x
          < (p : ℝ) ^ m * ((p : ℝ) ^ (-m) * monnaMap p n + (p : ℝ) ^ (-k)) :=
            mul_lt_mul_of_pos_left hhi hpm
        _ = monnaMap p n + (p : ℝ) ^ (-(d : ℤ)) := by
            rw [mul_add, pR_cancel p (add_neg_cancel _), ← zpow_add₀ (hp0 p).ne',
              show m + -k = -(d : ℤ) by omega]
    obtain ⟨w, hw⟩ := mem_disc_zero_of_monnaMap_mem p ha hlo' hhi'
    refine ⟨w, ?_⟩
    calc x = (p : ℚ_[p]) ^ m * ((p : ℚ_[p]) ^ (-m) * x) := (pQ_cancel p (add_neg_cancel _) x).symm
      _ = (p : ℚ_[p]) ^ m * n + (p : ℚ_[p]) ^ k * (w : ℚ_[p]) := by
          rw [hw, mul_add]; congr 1; rw [← mul_assoc, ← zpow_natCast (p : ℚ_[p]) d,
            ← zpow_add₀ (hpQ0 p), show m + (d : ℤ) = k by omega]
  have htwo {K : ℤ} {B : ℕ} (hB : 0 < B) (y : ℝ) (hy : y = (p : ℝ) ^ (-K) * (B : ℝ))
      {w0 : ℚ_[p]} (hu : ∀ x ∈ D, monnaMap p x = y → x = w0) : ∃ x ∉ D, monnaMap p x = y := by
    obtain ⟨x1, x2, hx12, h1, h2⟩ := exists_two_preimages_monnaMap p (K := K) (B := B) hB
    by_cases hx1 : x1 ∈ D
    · exact ⟨x2, fun hx2 ↦ hx12 ((hu x1 hx1 (hy ▸ h1)).trans (hu x2 hx2 (hy ▸ h2)).symm), hy ▸ h2⟩
    · exact ⟨x1, hx1, hy ▸ h1⟩
  have hpre (y : ℝ) (hy0 : 0 ≤ y)
      (hc : y ∉ Set.Icc ((p : ℝ) ^ (-m) * monnaMap p n)
          ((p : ℝ) ^ (-m) * monnaMap p n + (p : ℝ) ^ (-k)) ∨
        y = (p : ℝ) ^ (-m) * monnaMap p n + (p : ℝ) ^ (-k) ∨
        (a ≠ 0 ∧ y = (p : ℝ) ^ (-m) * monnaMap p n)) :
      ∃ x ∉ D, monnaMap p x = y := by
    rcases hc with hnot | rfl | ⟨ha_ne, rfl⟩
    · obtain ⟨x, _, hmx⟩ := (monnaMap_bijOn_compl p).surjOn hy0
      exact ⟨x, fun hxD ↦ hnot ((monnaMap_image_disc p ha hmk) ▸ ⟨x, hxD, hmx⟩), hmx⟩
    · have hy_B : (p : ℝ) ^ (-m) * monnaMap p n + (p : ℝ) ^ (-k) =
          (p : ℝ) ^ (-k) * ((p ^ d * padicRevDigits p M a + 1 : ℕ) : ℝ) := by
        rw [hN1, show (p : ℝ) ^ (-m) * (padicRevDigits p M a : ℝ) =
            (p : ℝ) ^ (-k) * ((p : ℝ) ^ (d : ℤ) * (padicRevDigits p M a : ℝ))
          by rw [← mul_assoc, ← zpow_add₀ (hp0 p).ne']; congr 2; omega]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, zpow_natCast]; ring
      refine htwo (Nat.succ_pos _) _ hy_B
        (w0 := (p : ℚ_[p]) ^ m * n + (p : ℚ_[p]) ^ k * ((-1 : ℤ_[p]) : ℚ_[p]))
        fun x ⟨z, hx⟩ hmx ↦ ?_
      subst hx
      have hmx' : (p : ℝ) ^ (-m) * monnaMap p n + (p : ℝ) ^ (-k) * (monnaInt p z : ℝ) =
          (p : ℝ) ^ (-m) * monnaMap p n + (p : ℝ) ^ (-k) * 1 := by
        rw [← monnaMap_disc_eval p ha hmk z, hmx, mul_one]
      rw [eq_neg_one_of_monnaInt_eq_one p (mul_left_cancel₀ (zpow_ne_zero (-k) (hp0 p).ne')
        (add_left_cancel hmx'))]
    · have hN1_pos : 0 < padicRevDigits p M a :=
        Nat.pos_of_ne_zero (mt (revDigits_eq_zero_iff p ha).mp ha_ne)
      refine htwo hN1_pos _ (by rw [hN1]) (w0 := (p : ℚ_[p]) ^ m * n) fun x ⟨z, hx⟩ hmx ↦ ?_
      subst hx
      have hmx' : (p : ℝ) ^ (-m) * monnaMap p n + (p : ℝ) ^ (-k) * (monnaInt p z : ℝ) =
          (p : ℝ) ^ (-m) * monnaMap p n + (p : ℝ) ^ (-k) * 0 := by
        rw [← monnaMap_disc_eval p ha hmk z, hmx, mul_zero, add_zero]
      rw [eq_zero_of_monnaInt_eq_zero p (mul_left_cancel₀ (zpow_ne_zero (-k) (hp0 p).ne')
        (add_left_cancel hmx')), PadicInt.coe_zero, mul_zero, add_zero]
  split_ifs with ha0
  · have h0n : monnaMap p n = 0 := by
      subst ha0; simpa [n, ← PadicInt.coe_natCast, monnaInt_zero] using
        monnaMap_coe_padicInt p (0 : ℤ_[p])
    ext y
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_Ici, Set.mem_Ico]
    refine ⟨fun ⟨x, hxD, hx⟩ ↦ ⟨hx ▸ monnaMap_nonneg p x, fun ⟨_, hhi⟩ ↦ hxD (hin_D_of
      (by simp only [ha0, ↓reduceIte, h0n, mul_zero]; exact monnaMap_nonneg p x)
      (by rw [hx, h0n, mul_zero, zero_add]; exact hhi))⟩, fun ⟨hy0, hnot⟩ ↦ ?_⟩
    by_cases hyR : y = (p : ℝ) ^ (-m) * monnaMap p n + (p : ℝ) ^ (-k)
    · exact hpre y hy0 (Or.inr (Or.inl hyR))
    · exact hpre y hy0 (Or.inl fun ⟨_, h2⟩ ↦ hnot ⟨hy0, lt_of_le_of_ne
        (by rwa [h0n, mul_zero, zero_add] at h2) (by rwa [h0n, mul_zero, zero_add] at hyR)⟩)
  · ext y
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_Ici, Set.mem_Ioo]
    refine ⟨fun ⟨x, hxD, hx⟩ ↦ ⟨hx ▸ monnaMap_nonneg p x, fun ⟨hlo, hhi⟩ ↦ hxD (hin_D_of
      (by rw [ite_eq_right_iff.mpr (by omega), hx]; exact hlo) (hx ▸ hhi))⟩,
      fun ⟨hy0, hnot⟩ ↦ ?_⟩
    by_cases hyL : y = (p : ℝ) ^ (-m) * monnaMap p n
    · exact hpre y hy0 (Or.inr (Or.inr ⟨ha0, hyL⟩))
    · by_cases hyR : y = (p : ℝ) ^ (-m) * monnaMap p n + (p : ℝ) ^ (-k)
      · exact hpre y hy0 (Or.inr (Or.inl hyR))
      · exact hpre y hy0 (Or.inl fun ⟨h1, h2⟩ ↦
          hnot ⟨lt_of_le_of_ne h1 (Ne.symm hyL), lt_of_le_of_ne h2 hyR⟩)

end PropertiesMonna

section QuotientBijection

variable (p : ℕ) [Fact p.Prime]

/-- The additive subgroup $\mathbb{Z}_p \subset \mathbb{Q}_p$ of $p$-adic integers. -/
def padicIntAddSubgroup : AddSubgroup ℚ_[p] :=
  (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.range

/-- Definitional unfolding of `padicIntAddSubgroup`. -/
theorem padicIntAddSubgroup_def :
    padicIntAddSubgroup p = (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.range := by rfl

/-- Membership in `padicIntAddSubgroup p` is equivalent to `‖x‖ ≤ 1`. -/
theorem mem_padicIntAddSubgroup_iff {x : ℚ_[p]} :
    x ∈ padicIntAddSubgroup p ↔ ‖x‖ ≤ 1 :=
  ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

private lemma exists_coset_rep_monna (x : ℚ_[p]) :
    ∃ (M a : ℕ) (z : ℤ_[p]), a < p ^ M ∧
      x = (p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p]) + (z : ℚ_[p]) := by
  let k := (-x.valuation).toNat
  let w0 : ℤ_[p] := ⟨(p : ℚ_[p]) ^ k * x, norm_pow_toNat_neg_valuation_mul_le_one p x⟩
  refine ⟨k, w0.appr k, (PadicInt.digitShift (p := p))^[k] w0, w0.appr_lt k, ?_⟩
  have hw : (w0 : ℚ_[p]) = (w0.appr k : ℚ_[p]) +
      (p : ℚ_[p]) ^ k * (((PadicInt.digitShift (p := p))^[k] w0 : ℤ_[p]) : ℚ_[p]) := by
    simpa [PadicInt.coe_natCast] using congrArg (Subtype.val : ℤ_[p] → ℚ_[p])
      (PadicInt.eq_appr_add_pow_mul_iterate_digitShift w0 k)
  have hxw : x = (p : ℚ_[p]) ^ (-(k : ℤ)) * (w0 : ℚ_[p]) := by
    change x = (p : ℚ_[p]) ^ (-(k : ℤ)) * ((p : ℚ_[p]) ^ k * x)
    rw [← zpow_natCast (p : ℚ_[p]) k, pQ_cancel p (neg_add_cancel _)]
  rw [hw, mul_add, ← zpow_natCast (p : ℚ_[p]) k, pQ_cancel p (neg_add_cancel _)] at hxw
  exact hxw

private lemma monnaMap_coset_image_eq {M a : ℕ} (ha : a < p ^ M) :
    monnaMap p '' {x : ℚ_[p] |
        (x : ℚ_[p] ⧸ padicIntAddSubgroup p) =
          (((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p]) : ℚ_[p]) :
            ℚ_[p] ⧸ padicIntAddSubgroup p)} =
      Set.Icc (padicRevDigits p M a : ℝ) ((padicRevDigits p M a : ℝ) + 1) := by
  let n : ℚ_[p] := (p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p])
  have hset : {x : ℚ_[p] | (x : ℚ_[p] ⧸ padicIntAddSubgroup p) =
        (n : ℚ_[p] ⧸ padicIntAddSubgroup p)} =
      {x : ℚ_[p] | ∃ z : ℤ_[p], x = (p : ℚ_[p]) ^ (0 : ℤ) * n + (p : ℚ_[p]) ^ (0 : ℤ) * z} := by
    ext x
    simp only [Set.mem_ofPred_eq, QuotientAddGroup.eq, mem_padicIntAddSubgroup_iff, zpow_zero,
      one_mul]
    constructor
    · intro hx
      have hnx : ‖-n + x‖ ≤ 1 := by simpa [neg_add_eq_sub, norm_sub_rev] using hx
      refine ⟨⟨-n + x, hnx⟩, ?_⟩
      change x = n + (-n + x)
      ring
    · rintro ⟨z, rfl⟩
      simpa [add_comm, norm_sub_rev] using z.2
  rw [hset, monnaMap_image_disc p ha le_rfl, neg_zero, zpow_zero, one_mul,
    monnaMap_coset_eq_revDigits p ha]

/-- **Section 2 Remark (`L353–359`)**: The induced map
$\overline{\rho} : \mathbb{Q}_p / \mathbb{Z}_p \to \mathbb{N}$ taking each coset $x + \mathbb{Z}_p$
to the canonical base-$p$ natural number $\inf \rho(x + \mathbb{Z}_p)$. -/
def monnaQuot (q : ℚ_[p] ⧸ padicIntAddSubgroup p) : ℕ :=
  Nat.floor (sInf (monnaMap p '' {x : ℚ_[p] | (x : ℚ_[p] ⧸ padicIntAddSubgroup p) = q}))

/-- Definitional unfolding of `monnaQuot`. -/
theorem monnaQuot_def (q : ℚ_[p] ⧸ padicIntAddSubgroup p) :
    monnaQuot p q =
      Nat.floor (sInf (monnaMap p '' {x : ℚ_[p] | (x : ℚ_[p] ⧸ padicIntAddSubgroup p) = q})) := by
  rfl

/-- Evaluation of `monnaQuot` on a canonical coset $p^{-M} a + z + \mathbb{Z}_p$ (`a < p^M`). -/
theorem monnaQuot_mk_coset {M a : ℕ} (ha : a < p ^ M) (z : ℤ_[p]) :
    monnaQuot p (((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p]) + (z : ℚ_[p]) : ℚ_[p])) =
      padicRevDigits p M a := by
  have hmk : ((((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p]) + (z : ℚ_[p]) : ℚ_[p]) :
        ℚ_[p] ⧸ padicIntAddSubgroup p)) =
      (((p : ℚ_[p]) ^ (-(M : ℤ)) * (a : ℚ_[p]) : ℚ_[p]) : ℚ_[p] ⧸ padicIntAddSubgroup p) := by
    rw [QuotientAddGroup.eq, mem_padicIntAddSubgroup_iff]
    simpa [sub_eq_add_neg, add_assoc] using z.2
  rw [monnaQuot_def, hmk, monnaMap_coset_image_eq p ha, csInf_Icc (by linarith), Nat.floor_natCast]

/-- **Section 2 Remark (`L353–359`)**: The induced quotient map
$\overline{\rho} : \mathbb{Q}_p / \mathbb{Z}_p \to \mathbb{N}$ is bijective. -/
theorem monnaQuot_bijective : Function.Bijective (monnaQuot p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using QuotientAddGroup.induction_on with | H x₁ =>
    induction q₂ using QuotientAddGroup.induction_on with | H x₂ =>
    obtain ⟨M₁, a₁, z₁, ha₁, hx₁⟩ := exists_coset_rep_monna p x₁
    obtain ⟨M₂, a₂, z₂, ha₂, hx₂⟩ := exists_coset_rep_monna p x₂
    rw [hx₁, hx₂, monnaQuot_mk_coset p ha₁ z₁, monnaQuot_mk_coset p ha₂ z₂] at hq
    let K := max M₁ M₂
    have hmul_lt {u R : ℕ} (hu : u < p ^ R) (hRK : R ≤ K) : u * p ^ (K - R) < p ^ K :=
      (Nat.mul_lt_mul_of_pos_right hu (pow_pos hp_pos _)).trans_le
        (by rw [← pow_add, Nat.add_sub_of_le hRK])
    have ha1K := hmul_lt ha₁ (le_max_left M₁ M₂)
    have ha2K := hmul_lt ha₂ (le_max_right M₁ M₂)
    have hzpow_mul (u R : ℕ) (hRK : R ≤ K) : (p : ℚ_[p]) ^ (-(K : ℤ)) *
        ((u * p ^ (K - R) : ℕ) : ℚ_[p]) = (p : ℚ_[p]) ^ (-(R : ℤ)) * (u : ℚ_[p]) := by
      rw [Nat.cast_mul, Nat.cast_pow, show -(K : ℤ) = -(R : ℤ) + -((K - R : ℕ) : ℤ) by omega,
        zpow_add₀ (hpQ0 p), mul_assoc, mul_left_comm ((p : ℚ_[p]) ^ (-((K - R : ℕ) : ℤ))),
        ← zpow_natCast (p : ℚ_[p]) (K - R), ← zpow_add₀ (hpQ0 p), neg_add_cancel, zpow_zero,
        mul_one]
    have hK1 := monnaMap_coset_eq_revDigits p ha1K
    have hK2 := monnaMap_coset_eq_revDigits p ha2K
    rw [hzpow_mul a₁ M₁ (le_max_left _ _), monnaMap_coset_eq_revDigits p ha₁] at hK1
    rw [hzpow_mul a₂ M₂ (le_max_right _ _), monnaMap_coset_eq_revDigits p ha₂] at hK2
    have hrevK : padicRevDigits p K (a₁ * p ^ (K - M₁)) = padicRevDigits p K (a₂ * p ^ (K - M₂)) :=
      Nat.cast_injective (R := ℝ) (hK1.symm.trans ((congrArg (Nat.cast : ℕ → ℝ) hq).trans hK2))
    have haeq : a₁ * p ^ (K - M₁) = a₂ * p ^ (K - M₂) :=
      natCast_eq_of_monnaInt_eq p ha1K ha2K (Subtype.ext <| by
        rw [monnaInt_natCast_eq_div p ha1K, monnaInt_natCast_eq_div p ha2K, hrevK])
    have hrep : (p : ℚ_[p]) ^ (-(M₁ : ℤ)) * (a₁ : ℚ_[p]) =
        (p : ℚ_[p]) ^ (-(M₂ : ℤ)) * (a₂ : ℚ_[p]) := by
      rw [← hzpow_mul a₁ M₁ (le_max_left _ _), ← hzpow_mul a₂ M₂ (le_max_right _ _), haeq]
    rw [hx₁, hx₂, QuotientAddGroup.eq, mem_padicIntAddSubgroup_iff, hrep]
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using (z₂ - z₁).2
  · intro m
    have hm : m < p ^ m := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    have ht : (m : ℝ) / (p : ℝ) ^ m ∈ I :=
      ⟨by positivity, (div_le_one (pow_pos (hp0 p) m)).mpr (by exact_mod_cast hm.le)⟩
    let w := monnaIntInv p ⟨(m : ℝ) / (p : ℝ) ^ m, ht⟩
    have hw_zero : ∀ i ≥ m, w.digit i = 0 := fun i hi ↦ digit_monnaIntInv_nat_div p hm hi ht
    have hshift0 : (PadicInt.digitShift (p := p))^[m] w = 0 := PadicInt.ext_digit fun i ↦ by
      rw [PadicInt.digit_iterate_digitShift, PadicInt.zero_digit]
      exact hw_zero (i + m) (Nat.le_add_left m i)
    have hwa : w = (w.appr m : ℤ_[p]) := by
      have h := PadicInt.eq_appr_add_pow_mul_iterate_digitShift w m
      rwa [hshift0, mul_zero, add_zero] at h
    refine ⟨(((p : ℚ_[p]) ^ (-(m : ℤ)) * (w.appr m : ℚ_[p]) : ℚ_[p]) :
        ℚ_[p] ⧸ padicIntAddSubgroup p), ?_⟩
    have hcos := monnaQuot_mk_coset p (w.appr_lt m) 0
    simp only [PadicInt.coe_zero, add_zero] at hcos
    rw [hcos]
    have heval : (padicRevDigits p m (w.appr m) : ℝ) = (m : ℝ) := by
      have hdiv := monnaInt_natCast_eq_div p (w.appr_lt m)
      rw [← hwa, congrArg Subtype.val (monnaInt_monnaIntInv p ⟨(m : ℝ) / (p : ℝ) ^ m, ht⟩)] at hdiv
      exact mul_right_cancel₀ (inv_ne_zero (pow_ne_zero m (hp0 p).ne'))
        (by simpa [div_eq_mul_inv] using hdiv.symm)
    exact Nat.cast_injective (R := ℝ) heval

/-- **Section 2 Remark (`L353–359`)**: Quotient equivalence
$\mathbb{Q}_p / \mathbb{Z}_p \simeq \mathbb{N}$ induced by `monnaQuot p`. -/
def monnaQuotEquiv : (ℚ_[p] ⧸ padicIntAddSubgroup p) ≃ ℕ :=
  Equiv.ofBijective (monnaQuot p) (monnaQuot_bijective p)

/-- Underlying function of `monnaQuotEquiv` is `monnaQuot`. -/
@[simp] theorem monnaQuotEquiv_apply (q : ℚ_[p] ⧸ padicIntAddSubgroup p) :
    monnaQuotEquiv p q = monnaQuot p q := by rfl

end QuotientBijection

end

end Papers.arxiv_2608_02103
