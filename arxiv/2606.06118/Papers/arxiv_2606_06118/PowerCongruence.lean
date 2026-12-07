module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Liangxun Li, "On a conjecture
   on Romanoff type sumsets", arXiv:2606.06118, https://arxiv.org/abs/2606.06118. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06118.NonIntMomentSum

import Papers.arxiv_2606_06118.ErdosTuranOrder
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Power Congruences Modulo $N$ and the Integer-Exponent Moment Sum Bound

Formalization of Lemma 3.6 (`Ding-Li.tex:509-519`, Chen–Xu Theorem 3.1) and Lemma 3.7 from Yuchen
Ding and Liangxun Li, *On a conjecture on Romanoff type sumsets* (`arXiv:2606.06118v2`).

## Main declarations

- `Papers.arxiv_2606_06118.powerCongruenceCount`: count of integers
  $1 \le y \le \lfloor K \rfloor_+$ satisfying $y^r \equiv a \pmod{N}$.
- `Papers.arxiv_2606_06118.powerCongruenceCount_le_of_pow_le`,
  `Papers.arxiv_2606_06118.powerCongruenceCount_le_one_of_le`: Chen–Xu power congruence bounds
  (Ding–Li, Lemma 3.6).
- `Papers.arxiv_2606_06118.twoPowPolyCongruenceMax`,
  `Papers.arxiv_2606_06118.sum_twoPowPolyCongruenceMax_le`: integer-exponent sum bound
  (Ding–Li, Lemma 3.7).

## Source correspondence

- `Ding-Li.tex`:
  - Lemma 3.6 (`Ding-Li.tex:509-519`): `powerCongruenceCount`,
    `powerCongruenceCount_le_of_pow_le`, `powerCongruenceCount_le_one_of_le`.
  - Lemma 3.7 (`Ding-Li.tex:521-552`): `twoPowPolyCongruenceMax`,
    `sum_twoPowPolyCongruenceMax_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06118

open Finset
open scoped ArithmeticFunction

/-! ### 1. Chen–Xu Power Congruence Root Bounds (Lemma 3.6) -/

section PowerCongruence

/-- Number of integers $1 \le y \le \lfloor K \rfloor_+$ satisfying $y^r \equiv a \pmod{N}$. -/
@[expose]
noncomputable def powerCongruenceCount (N r : ℕ) (a : ℤ) (K : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊K⌋₊).filter fun y : ℕ ↦ ((y : ℤ) ^ r - a) % (N : ℤ) = 0).card

/-- Definitional unfolding of `powerCongruenceCount`. -/
lemma powerCongruenceCount_def (N r : ℕ) (a : ℤ) (K : ℝ) :
    powerCongruenceCount N r a K =
      ((Finset.Icc 1 ⌊K⌋₊).filter fun y : ℕ ↦ ((y : ℤ) ^ r - a) % (N : ℤ) = 0).card := rfl

private def modPowerRootCount (m r : ℕ) (a : ℤ) : ℕ :=
  ((Finset.range m).filter fun x : ℕ ↦ ((x : ℤ) ^ r - a) % (m : ℤ) = 0).card

private lemma modPowerRootCount_eq_card_zmod {m : ℕ} [NeZero m] (r : ℕ) (a : ℤ) :
    modPowerRootCount m r a =
      (Finset.univ.filter fun x : ZMod m ↦ x ^ r = (a : ZMod m)).card := by
  rw [modPowerRootCount]
  refine Finset.card_bij (fun x _ ↦ (x : ZMod m)) (fun x hx ↦ ?_)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun z hz ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range, ← Int.dvd_iff_emod_eq_zero,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
      sub_eq_zero] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx.2
  · simp only [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hx₁.1, ZMod.val_natCast_of_lt hx₂.1] at hval
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩,
      ZMod.natCast_zmod_val z⟩
    rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hz]

private lemma modPowerRootCount_one_eq_one {m : ℕ} (hm : 1 ≤ m) (a : ℤ) :
    modPowerRootCount m 1 a = 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [modPowerRootCount_eq_card_zmod]
  have hset : (Finset.univ.filter fun x : ZMod m ↦ x ^ 1 = (a : ZMod m)) = {(a : ZMod m)} := by
    ext x
    simp [pow_one]
  rw [hset, Finset.card_singleton]

private lemma card_units_pow_eq_le_of_isCyclic {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [IsCyclic G] {r : ℕ} (hr : 1 ≤ r) (g : G) :
    (Finset.univ.filter fun x : G ↦ x ^ r = g).card ≤ r := by
  by_cases hempty : (Finset.univ.filter fun x : G ↦ x ^ r = g).card = 0
  · omega
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
  have hx₀_eq : x₀ ^ r = g := (Finset.mem_filter.mp hx₀).2
  have hsub : (Finset.univ.filter fun x : G ↦ x ^ r = g) ⊆
      (Finset.univ.filter fun y : G ↦ y ^ r = 1).image (fun y ↦ x₀ * y) := by
    intro x hx
    have hx_eq : x ^ r = g := (Finset.mem_filter.mp hx).2
    refine Finset.mem_image.mpr ⟨x₀⁻¹ * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    obtain ⟨k₀, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen x₀)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen x)
    rw [← zpow_neg, ← zpow_add, ← zpow_natCast, ← zpow_mul]
    rw [← zpow_natCast, ← zpow_mul] at hx₀_eq hx_eq
    have hdiff : (-k₀ + k) * (r : ℤ) = k * (r : ℤ) - k₀ * (r : ℤ) := by ring
    rw [hdiff, zpow_sub, hx_eq, hx₀_eq, mul_inv_cancel]
  have hker : (Finset.univ.filter fun y : G ↦ y ^ r = 1).card ≤ r := by
    let n := Fintype.card G
    have hn_pos : 0 < n := Fintype.card_pos
    have hord_gen : orderOf gen = n :=
      (orderOf_eq_card_of_forall_mem_zpowers hgen).trans Nat.card_eq_fintype_card
    let d := Nat.gcd r n
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n hr
    have hd_dvd_r : d ∣ r := Nat.gcd_dvd_left r n
    have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right r n
    let step := n / d
    have hstep_mul : step * d = n := Nat.div_mul_cancel hd_dvd_n
    have hmap : Finset.univ.filter (fun y : G ↦ y ^ r = 1) ⊆
        (Finset.range d).image (fun k : ℕ ↦ gen ^ (k * step)) := by
      intro y hy
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen y)
      have hyr : (gen ^ m) ^ r = 1 := (Finset.mem_filter.mp hy).2
      rw [← zpow_natCast (gen ^ m) r, ← zpow_mul] at hyr
      have hdvd_ord : (n : ℤ) ∣ m * (r : ℤ) := by
        let q := (m * (r : ℤ)) % (n : ℤ)
        have hq0 : 0 ≤ q := Int.emod_nonneg _ (by exact_mod_cast hn_pos.ne')
        have hq_lt : q < (n : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hn_pos)
        have hdecomp : m * (r : ℤ) = (n : ℤ) * ((m * (r : ℤ)) / (n : ℤ)) + q :=
          (Int.mul_ediv_add_emod _ _).symm
        have hgen_n : gen ^ (n : ℤ) = 1 := by
          rw [zpow_natCast, ← hord_gen, pow_orderOf_eq_one]
        have hgen_q : gen ^ q.toNat = 1 := by
          have hq_cast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
          rw [← zpow_natCast, hq_cast]
          have h1 :
              gen ^ (m * (r : ℤ)) = (gen ^ (n : ℤ)) ^ ((m * (r : ℤ)) / (n : ℤ)) * gen ^ q := by
            conv_lhs => rw [hdecomp]
            rw [zpow_add, zpow_mul]
          rw [hyr, hgen_n, one_zpow, one_mul] at h1
          exact h1.symm
        have hord_q : n ∣ q.toNat := by
          rw [← hord_gen]; exact orderOf_dvd_of_pow_eq_one hgen_q
        have hq_nat_lt : q.toNat < n := by exact_mod_cast (Int.toNat_of_nonneg hq0 ▸ hq_lt)
        have hq_zero : q = 0 := by
          have hqn0 : q.toNat = 0 := Nat.eq_zero_of_dvd_of_lt hord_q hq_nat_lt
          have hq_cast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
          rw [← hq_cast, hqn0, Nat.cast_zero]
        exact Int.dvd_of_emod_eq_zero hq_zero
      have hdvd_step : (step : ℤ) ∣ m := by
        obtain ⟨q, hq⟩ := hdvd_ord
        have hd_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have h1 : ((step * d : ℕ) : ℤ) * q = m * ((d * (r / d) : ℕ) : ℤ) := by
          rw [hstep_mul, Nat.mul_div_cancel' hd_dvd_r]; exact hq.symm
        simp only [Nat.cast_mul] at h1
        have h1' : (d : ℤ) * ((step : ℤ) * q) = (d : ℤ) * (m * ((r / d : ℕ) : ℤ)) := by
          linear_combination h1
        have h2 : (step : ℤ) * q = m * ((r / d : ℕ) : ℤ) := mul_left_cancel₀ hd_ne h1'
        have hcop_sr : Nat.Coprime step (r / d) :=
          (Nat.coprime_div_gcd_div_gcd hd_pos).symm
        have h2_abs : step * q.natAbs = m.natAbs * (r / d) := by
          have h := congr_arg Int.natAbs h2
          simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
        have hdvd_abs : step ∣ m.natAbs :=
          hcop_sr.dvd_of_dvd_mul_right ⟨q.natAbs, h2_abs.symm⟩
        exact Int.natCast_dvd.mpr hdvd_abs
      obtain ⟨t, rfl⟩ := hdvd_step
      let k : ℕ := (t % (d : ℤ)).toNat
      have hk_lt : k < d := by
        have h1 : 0 ≤ t % (d : ℤ) := Int.emod_nonneg t (by exact_mod_cast hd_pos.ne')
        have h2 : t % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos t (by exact_mod_cast hd_pos)
        exact_mod_cast (Int.toNat_of_nonneg h1 ▸ h2)
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
      have hkt : (k : ℤ) = t % (d : ℤ) := Int.toNat_of_nonneg
        (Int.emod_nonneg t (by exact_mod_cast hd_pos.ne'))
      have hmod_eq : ((k * step : ℕ) : ℤ) ≡ (step : ℤ) * t [ZMOD (n : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have hdiv : (d : ℤ) ∣ t - (k : ℤ) := by
          refine ⟨t / (d : ℤ), ?_⟩
          rw [hkt]
          linarith [Int.mul_ediv_add_emod t (d : ℤ)]
        obtain ⟨c, hc⟩ := hdiv
        refine ⟨c, ?_⟩
        have hsn : ((step * d : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hstep_mul
        push_cast at hsn ⊢
        linear_combination (step : ℤ) * hc + c * hsn
      rw [← zpow_natCast gen (k * step), zpow_eq_zpow_iff_modEq, hord_gen]
      exact hmod_eq
    calc (Finset.univ.filter fun y : G ↦ y ^ r = 1).card
        ≤ ((Finset.range d).image (fun k : ℕ ↦ gen ^ (k * step))).card := Finset.card_le_card hmap
      _ ≤ (Finset.range d).card := Finset.card_image_le
      _ = d := Finset.card_range d
      _ ≤ r := Nat.le_of_dvd hr hd_dvd_r
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hker

private lemma card_two_pow_units_pow_eq_le {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (g : (ZMod (2 ^ m))ˣ) :
    (Finset.univ.filter fun x : (ZMod (2 ^ m))ˣ ↦ x ^ r = g).card ≤ 2 * r := by
  by_cases hempty : (Finset.univ.filter fun x : (ZMod (2 ^ m))ˣ ↦ x ^ r = g).card = 0
  · omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
  have hx₀_eq : x₀ ^ r = g := (Finset.mem_filter.mp hx₀).2
  have hsub : (Finset.univ.filter fun x : (ZMod (2 ^ m))ˣ ↦ x ^ r = g) ⊆
      (Finset.univ.filter fun y : (ZMod (2 ^ m))ˣ ↦ y ^ r = 1).image (fun y ↦ x₀ * y) := by
    intro x hx
    have hx_eq : x ^ r = g := (Finset.mem_filter.mp hx).2
    refine Finset.mem_image.mpr ⟨x₀⁻¹ * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    rw [mul_pow, inv_pow, hx_eq, ← hx₀_eq, inv_mul_cancel]
  have hker : (Finset.univ.filter fun y : (ZMod (2 ^ m))ˣ ↦ y ^ r = 1).card ≤ 2 * r := by
    let s := r.factorization 2
    have hs_dvd : 2 ^ s ∣ r := Nat.ordProj_dvd r 2
    have hs_le : 2 ^ s ≤ r := Nat.le_of_dvd hr hs_dvd
    have hcop_odd : Nat.Coprime (r / 2 ^ s) (2 ^ (m - 1)) := by
      have hnot2 : ¬ 2 ∣ r / 2 ^ s := Nat.not_dvd_ordCompl (n := r) Nat.prime_two (by omega)
      exact ((Nat.prime_two.coprime_iff_not_dvd).mpr hnot2).symm.pow_right _
    have htot : Fintype.card (ZMod (2 ^ m))ˣ = 2 ^ (m - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two hm]
      simp
    have hodd_inj : ∀ y : (ZMod (2 ^ m))ˣ, y ^ r = 1 → y ^ (2 ^ s) = 1 := by
      intro y hyr
      have h1 : (y ^ (2 ^ s)) ^ (r / 2 ^ s) = 1 := by
        rw [← pow_mul, Nat.mul_div_cancel' hs_dvd, hyr]
      have h2 : (y ^ (2 ^ s)) ^ (2 ^ (m - 1)) = 1 := by
        rw [← htot]; exact pow_card_eq_one
      have hord_dvd : orderOf (y ^ (2 ^ s)) ∣ Nat.gcd (r / 2 ^ s) (2 ^ (m - 1)) :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
      rw [hcop_odd.gcd_eq_one, Nat.dvd_one] at hord_dvd
      exact orderOf_eq_one_iff.mp hord_dvd
    by_cases hm_small : m ≤ s + 2
    · calc (Finset.univ.filter fun y : (ZMod (2 ^ m))ˣ ↦ y ^ r = 1).card
          ≤ (Finset.univ : Finset (ZMod (2 ^ m))ˣ).card := Finset.card_filter_le _ _
        _ = 2 ^ (m - 1) := by rw [Finset.card_univ, htot]
        _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 * 2 ^ s := by rw [pow_succ, mul_comm]
        _ ≤ 2 * r := Nat.mul_le_mul_left 2 hs_le
    · have hm_gt : s + 3 ≤ m := by omega
      have hsq_mod : ∀ u : ℕ, (u ^ (2 ^ s)) % (2 ^ m) = 1 →
          u % (2 ^ (m - s)) = 1 ∨ u % (2 ^ (m - s)) = 2 ^ (m - s) - 1 := by
        intro u hu
        have h2m : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ m)
        have hpow_pos : 1 ≤ u ^ (2 ^ s) := by
          by_contra h0
          have hzero : u ^ (2 ^ s) = 0 := by omega
          rw [hzero, Nat.zero_mod] at hu
          omega
        have hdvd_m : 2 ^ m ∣ u ^ (2 ^ s) - 1 := by
          refine (Nat.modEq_iff_dvd' hpow_pos).mp ?_
          change 1 % 2 ^ m = u ^ (2 ^ s) % 2 ^ m
          rw [hu, Nat.mod_eq_of_lt (by omega)]
        have hu_odd : Odd u := by
          by_contra hev
          rw [Nat.not_odd_iff_even] at hev
          have h2_u : 2 ∣ u := even_iff_two_dvd.mp hev
          have h2_pow : 2 ∣ u ^ (2 ^ s) := dvd_pow h2_u (by positivity)
          have h2_sub : 2 ∣ u ^ (2 ^ s) - 1 := (dvd_pow_self 2 (by omega)).trans hdvd_m
          omega
        have hstep_ind : ∀ k : ℕ, k ≤ s →
            2 ^ (m - s + k) ∣ u ^ (2 ^ k) - 1 →
              u % (2 ^ (m - s)) = 1 ∨ u % (2 ^ (m - s)) = 2 ^ (m - s) - 1 := by
          intro k
          induction k with
          | zero =>
            intro _ hdvd0
            rw [pow_zero, pow_one, add_zero] at hdvd0
            have h1 : 1 ≤ u := by obtain ⟨w, hw⟩ := hu_odd; omega
            have hmod : 1 % 2 ^ (m - s) = u % 2 ^ (m - s) := (Nat.modEq_iff_dvd' h1).mpr hdvd0
            left
            have hlt : 1 < 2 ^ (m - s) := Nat.one_lt_two_pow (by omega)
            rw [Nat.mod_eq_of_lt hlt] at hmod
            exact hmod.symm
          | succ k ih =>
            intro hks hdvd_succ
            have hpow_split : u ^ (2 ^ (k + 1)) - 1 = (u ^ (2 ^ k) - 1) * (u ^ (2 ^ k) + 1) := by
              have h1 : 1 ≤ u ^ (2 ^ k) := Nat.one_le_pow _ _ (by obtain ⟨w, hw⟩ := hu_odd; omega)
              have h1sq : 1 ≤ (u ^ (2 ^ k)) ^ 2 := Nat.one_le_pow _ _ h1
              have h2 : u ^ (2 ^ (k + 1)) = (u ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
              rw [h2]
              zify [h1, h1sq]
              ring
            rw [hpow_split] at hdvd_succ
            have hodd_pow : Odd (u ^ (2 ^ k)) := hu_odd.pow
            have h2_not_4 : ¬ 4 ∣ u ^ (2 ^ k) - 1 ∨ ¬ 4 ∣ u ^ (2 ^ k) + 1 := by
              obtain ⟨t, ht⟩ := hodd_pow
              omega
            rcases h2_not_4 with hnot1 | hnot2
            · have h2_dvd1 : 2 ∣ u ^ (2 ^ k) - 1 := by obtain ⟨t, ht⟩ := hodd_pow; omega
              have hcop' : Nat.Coprime (2 ^ (m - s + k)) ((u ^ (2 ^ k) - 1) / 2) :=
                Nat.Coprime.pow_left _
                  ((Nat.prime_two.coprime_iff_not_dvd).mpr fun h2 ↦ hnot1 (by omega))
              have hdvd_prod2 :
                  2 ^ (m - s + (k + 1)) ∣ 2 * (((u ^ (2 ^ k) - 1) / 2) * (u ^ (2 ^ k) + 1)) := by
                have heq : 2 * (((u ^ (2 ^ k) - 1) / 2) * (u ^ (2 ^ k) + 1)) =
                    (u ^ (2 ^ k) - 1) * (u ^ (2 ^ k) + 1) := by
                  rw [← mul_assoc, Nat.mul_div_cancel' h2_dvd1]
                rwa [heq]
              rw [show m - s + (k + 1) = (m - s + k) + 1 by omega, pow_succ, mul_comm _ 2]
                at hdvd_prod2
              have hdvd_cancel : 2 ^ (m - s + k) ∣ ((u ^ (2 ^ k) - 1) / 2) * (u ^ (2 ^ k) + 1) :=
                Nat.dvd_of_mul_dvd_mul_left two_pos hdvd_prod2
              have hdvd_plus : 2 ^ (m - s + k) ∣ u ^ (2 ^ k) + 1 :=
                hcop'.dvd_of_dvd_mul_left hdvd_cancel
              cases k with
              | zero =>
                rw [pow_zero, pow_one, add_zero] at hdvd_plus
                right
                set M := 2 ^ (m - s)
                have h1 : 1 ≤ u := by obtain ⟨w, hw⟩ := hu_odd; omega
                have hlt : 1 < M := Nat.one_lt_two_pow (by omega)
                obtain ⟨c, hc⟩ := hdvd_plus
                have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hc
                have hu_eq : u = M * (c - 1) + (M - 1) := by
                  have hMc : M * c = M * (c - 1) + M := by
                    conv_lhs => rw [← Nat.sub_add_cancel hc1, Nat.mul_add, mul_one]
                  omega
                rw [hu_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              | succ k' =>
                have hgt2 : 2 ≤ m - s + (k' + 1) := by omega
                have h4_plus : 4 ∣ u ^ (2 ^ (k' + 1)) + 1 :=
                  (Nat.pow_dvd_pow 2 hgt2).trans hdvd_plus
                have hodd_prev : Odd (u ^ (2 ^ k')) := hu_odd.pow
                obtain ⟨t, ht⟩ := hodd_prev
                obtain ⟨c, hc⟩ := h4_plus
                have hsq : u ^ (2 ^ (k' + 1)) = (u ^ (2 ^ k')) ^ 2 := by rw [pow_succ, pow_mul]
                rw [hsq, ht] at hc
                have hexp : (2 * t + 1) ^ 2 + 1 = 4 * (t * t + t) + 2 := by ring
                rw [hexp] at hc
                omega
            · have h2_dvd2 : 2 ∣ u ^ (2 ^ k) + 1 := by obtain ⟨t, ht⟩ := hodd_pow; omega
              have hcop' : Nat.Coprime (2 ^ (m - s + k)) ((u ^ (2 ^ k) + 1) / 2) :=
                Nat.Coprime.pow_left _
                  ((Nat.prime_two.coprime_iff_not_dvd).mpr fun h2 ↦ hnot2 (by omega))
              have hdvd_prod2 :
                  2 ^ (m - s + (k + 1)) ∣ 2 * ((u ^ (2 ^ k) - 1) * ((u ^ (2 ^ k) + 1) / 2)) := by
                have heq : 2 * ((u ^ (2 ^ k) - 1) * ((u ^ (2 ^ k) + 1) / 2)) =
                    (u ^ (2 ^ k) - 1) * (u ^ (2 ^ k) + 1) := by
                  rw [mul_left_comm, Nat.mul_div_cancel' h2_dvd2]
                rwa [heq]
              rw [show m - s + (k + 1) = (m - s + k) + 1 by omega, pow_succ, mul_comm _ 2]
                at hdvd_prod2
              have hdvd_cancel : 2 ^ (m - s + k) ∣ (u ^ (2 ^ k) - 1) * ((u ^ (2 ^ k) + 1) / 2) :=
                Nat.dvd_of_mul_dvd_mul_left two_pos hdvd_prod2
              exact ih (by omega) (hcop'.dvd_of_dvd_mul_right hdvd_cancel)
        have hdvd_s : 2 ^ (m - s + s) ∣ u ^ (2 ^ s) - 1 := by
          rwa [Nat.sub_add_cancel (by omega)]
        exact hstep_ind s le_rfl hdvd_s
      let M := 2 ^ (m - s)
      have hM_pos : 0 < M := Nat.two_pow_pos _
      have hM_mul : M * 2 ^ s = 2 ^ m := by
        dsimp [M]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
      let T_set : Finset ℕ :=
        (Finset.range (2 ^ s)).image (fun q ↦ 1 + q * M) ∪
          (Finset.range (2 ^ s)).image (fun q ↦ (M - 1) + q * M)
      have hinj_val : Set.InjOn (fun y : (ZMod (2 ^ m))ˣ ↦ (y : ZMod (2 ^ m)).val)
          (Finset.univ.filter fun y : (ZMod (2 ^ m))ˣ ↦ y ^ r = 1) := by
        intro y₁ _ y₂ _ heq
        exact Units.ext (ZMod.val_injective _ heq)
      have hmaps_val : ∀ y ∈ Finset.univ.filter (fun y : (ZMod (2 ^ m))ˣ ↦ y ^ r = 1),
          (y : ZMod (2 ^ m)).val ∈ T_set := by
        intro y hy
        have hy_s : y ^ (2 ^ s) = 1 := hodd_inj y (Finset.mem_filter.mp hy).2
        have hval_pow : ((y : ZMod (2 ^ m)).val ^ (2 ^ s)) % (2 ^ m) = 1 := by
          have h2m_ne1 : 2 ^ m ≠ 1 := by
            have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 3 ≤ m)
            omega
          have h1 : (((y : ZMod (2 ^ m)).val ^ (2 ^ s) : ℕ) : ZMod (2 ^ m)) = 1 := by
            push_cast
            rw [ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, hy_s, Units.val_one]
          have h2 := congrArg ZMod.val h1
          rwa [ZMod.val_natCast, ZMod.val_one'' h2m_ne1] at h2
        have hlt_m : (y : ZMod (2 ^ m)).val < M * 2 ^ s := by
          rw [hM_mul]; exact ZMod.val_lt _
        have hq_lt : (y : ZMod (2 ^ m)).val / M < 2 ^ s :=
          Nat.div_lt_of_lt_mul
            (by linarith [show M * 2 ^ s = 2 ^ s * M by ring])
        have hdiv_mod : (y : ZMod (2 ^ m)).val % M + ((y : ZMod (2 ^ m)).val / M) * M =
            (y : ZMod (2 ^ m)).val := by
          rw [mul_comm]; exact Nat.mod_add_div _ _
        rcases hsq_mod _ hval_pow with h1 | h2
        · apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨(y : ZMod (2 ^ m)).val / M, Finset.mem_range.mpr hq_lt, ?_⟩
          rw [← h1, hdiv_mod]
        · apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨(y : ZMod (2 ^ m)).val / M, Finset.mem_range.mpr hq_lt, ?_⟩
          rw [← h2, hdiv_mod]
      calc (Finset.univ.filter fun y : (ZMod (2 ^ m))ˣ ↦ y ^ r = 1).card
          ≤ T_set.card := Finset.card_le_card_of_injOn _ hmaps_val hinj_val
        _ ≤ ((Finset.range (2 ^ s)).image (fun q ↦ 1 + q * M)).card +
              ((Finset.range (2 ^ s)).image (fun q ↦ (M - 1) + q * M)).card :=
            Finset.card_union_le _ _
        _ ≤ 2 ^ s + 2 ^ s := Nat.add_le_add
            (Finset.card_image_le.trans_eq (Finset.card_range _))
            (Finset.card_image_le.trans_eq (Finset.card_range _))
        _ = 2 * 2 ^ s := (two_mul _).symm
        _ ≤ 2 * r := Nat.mul_le_mul_left 2 hs_le
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hker

/-- **Chen–Xu Theorem 3.1, part (ii)** (Ding–Li, Lemma 3.6(ii)): if
$(N : \mathbb{R}) \ge K^r$ with $N, r \ge 1$ and $K > 0$, then $y^r \equiv a \pmod{N}$ has at most
one solution $1 \le y \le \lfloor K \rfloor_+$. -/
theorem powerCongruenceCount_le_one_of_le {N r : ℕ} (_hN : 1 ≤ N) (hr : 1 ≤ r) (a : ℤ)
    {K : ℝ} (hK : 0 < K) (hNK : K ^ r ≤ (N : ℝ)) :
    powerCongruenceCount N r a K ≤ 1 := by
  rw [powerCongruenceCount_def, Finset.card_le_one]
  intro y₁ hy₁ y₂ hy₂
  rcases Finset.mem_filter.mp hy₁ with ⟨hy₁_Icc, hmod₁⟩
  rcases Finset.mem_filter.mp hy₂ with ⟨hy₂_Icc, hmod₂⟩
  rcases Finset.mem_Icc.mp hy₁_Icc with ⟨hy₁_ge1, hy₁_leK⟩
  rcases Finset.mem_Icc.mp hy₂_Icc with ⟨hy₂_ge1, hy₂_leK⟩
  have hy₁_pow_pos : 1 ≤ y₁ ^ r := Nat.one_le_pow r y₁ hy₁_ge1
  have hy₂_pow_pos : 1 ≤ y₂ ^ r := Nat.one_le_pow r y₂ hy₂_ge1
  have hy₁_pow_le : y₁ ^ r ≤ N := by
    have h1 : (y₁ : ℝ) ≤ K := (Nat.le_floor_iff hK.le).mp hy₁_leK
    have h2 : ((y₁ ^ r : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 r).trans hNK
    exact_mod_cast h2
  have hy₂_pow_le : y₂ ^ r ≤ N := by
    have h1 : (y₂ : ℝ) ≤ K := (Nat.le_floor_iff hK.le).mp hy₂_leK
    have h2 : ((y₂ ^ r : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 r).trans hNK
    exact_mod_cast h2
  have hdvd : (N : ℤ) ∣ ((y₁ : ℤ) ^ r - (y₂ : ℤ) ^ r) := by
    have h1 := Int.dvd_of_emod_eq_zero hmod₁
    have h2 := Int.dvd_of_emod_eq_zero hmod₂
    simpa using dvd_sub h1 h2
  have hy_pow_eq : y₁ ^ r = y₂ ^ r := by
    rcases le_total (y₁ ^ r) (y₂ ^ r) with hle | hge
    · by_contra hne
      have hpos : 0 < y₂ ^ r - y₁ ^ r := by omega
      have hdvdN : N ∣ y₂ ^ r - y₁ ^ r := by
        have hdvd' : (N : ℤ) ∣ ((y₂ ^ r - y₁ ^ r : ℕ) : ℤ) := by
          push_cast [hle]; simpa using dvd_neg.mpr hdvd
        exact Int.natCast_dvd_natCast.mp hdvd'
      have hle_diff := Nat.le_of_dvd hpos hdvdN
      omega
    · by_contra hne
      have hpos : 0 < y₁ ^ r - y₂ ^ r := by omega
      have hdvdN : N ∣ y₁ ^ r - y₂ ^ r := by
        have hdvd' : (N : ℤ) ∣ ((y₁ ^ r - y₂ ^ r : ℕ) : ℤ) := by
          push_cast [hge]; exact hdvd
        exact Int.natCast_dvd_natCast.mp hdvd'
      have hle_diff := Nat.le_of_dvd hpos hdvdN
      omega
  exact Nat.pow_left_injective (by omega : r ≠ 0) hy_pow_eq

private lemma exists_prime_pow_mod_cover {p e r : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hr : 2 ≤ r)
    (a : ℤ) :
    ∃ (M : ℕ) (S : Finset ℕ),
      M ∣ p ^ e ∧ 1 ≤ M ∧ S ⊆ Finset.range M ∧ S.card ≤ 2 * r ∧
      (∀ x : ℕ, ((x : ℤ) ^ r - a) % ((p ^ e : ℕ) : ℤ) = 0 → x % M ∈ S) ∧
      ((S.card : ℝ) / (M : ℝ) ≤
        (if p ≤ (2 * r) ^ r then (2 * r : ℝ) else 1) * ((p ^ e : ℕ) : ℝ) ^ (-(1 / (r : ℝ)))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hpe_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos e
  have hcoeff_ge1 : 1 ≤ (if p ≤ (2 * r) ^ r then (2 * r : ℝ) else 1) := by
    split_ifs
    · exact_mod_cast (by omega : 1 ≤ 2 * r)
    · exact le_rfl
  by_cases hdvd_a : (p ^ e : ℤ) ∣ a
  · let c := (e + r - 1) / r
    have hc_le_e : c ≤ e := by
      dsimp [c]
      refine Nat.div_le_of_le_mul ?_
      have h1 : 1 ≤ e := he
      have h2 : 2 ≤ r := hr
      zify [show 1 ≤ e + r by omega, h1, h2]
      nlinarith
    have he_le_rc : e ≤ r * c := by
      have h1 := Nat.lt_mul_div_succ (e + r - 1) (by omega : 0 < r)
      rw [Nat.mul_add, mul_one] at h1
      dsimp [c]
      omega
    have hM_pos : 1 ≤ p ^ c := Nat.one_le_pow c p hp.pos
    refine ⟨p ^ c, {0}, pow_dvd_pow p hc_le_e, hM_pos,
      Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hM_pos), by simp; omega, ?_, ?_⟩
    · intro x hmod
      have hdvd_xr : (p ^ e : ℤ) ∣ (x : ℤ) ^ r := by
        have h1 : (p ^ e : ℤ) ∣ (x : ℤ) ^ r - a := Int.dvd_of_emod_eq_zero hmod
        simpa using dvd_add h1 hdvd_a
      have hdvd_xrN : p ^ e ∣ x ^ r := by exact_mod_cast hdvd_xr
      have hdvd_xc : p ^ c ∣ x := by
        rcases eq_or_ne x 0 with rfl | hx0
        · exact dvd_zero _
        · have hv : e ≤ (x ^ r).factorization p :=
            (hp.pow_dvd_iff_le_factorization (pow_ne_zero r hx0)).mp hdvd_xrN
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hv
          have hc_lt : c < x.factorization p + 1 := by
            dsimp [c]
            rw [Nat.div_lt_iff_lt_mul (by omega : 0 < r), Nat.add_mul, one_mul, mul_comm]
            omega
          exact (pow_dvd_pow p (Nat.lt_succ_iff.mp hc_lt)).trans (Nat.ordProj_dvd x p)
      rw [Finset.mem_singleton, Nat.mod_eq_zero_of_dvd hdvd_xc]
    · have hpow_le : ((p ^ e : ℕ) : ℝ) ^ (1 / (r : ℝ)) ≤ ((p ^ c : ℕ) : ℝ) := by
        refine le_of_pow_le_pow_left₀ (n := r) (by omega) (by positivity) ?_
        rw [← Real.rpow_natCast (((p ^ e : ℕ) : ℝ) ^ (1 / (r : ℝ))) r,
          ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hr_pos.ne', Real.rpow_one]
        norm_cast
        rw [← pow_mul, mul_comm]
        exact Nat.pow_le_pow_right hp.pos he_le_rc
      have hdiv_le : (1 : ℝ) / ((p ^ c : ℕ) : ℝ) ≤ ((p ^ e : ℕ) : ℝ) ^ (-(1 / (r : ℝ))) := by
        rw [Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
        exact one_div_le_one_div_of_le (by positivity) hpow_le
      rw [Finset.card_singleton, Nat.cast_one]
      calc (1 : ℝ) / ((p ^ c : ℕ) : ℝ)
          ≤ 1 * ((p ^ e : ℕ) : ℝ) ^ (-(1 / (r : ℝ))) := by linarith
        _ ≤ (if p ≤ (2 * r) ^ r then (2 * r : ℝ) else 1) *
              ((p ^ e : ℕ) : ℝ) ^ (-(1 / (r : ℝ))) :=
            mul_le_mul_of_nonneg_right hcoeff_ge1 (by positivity)
  · have ha_ne : a ≠ 0 := fun h0 ↦ hdvd_a (h0 ▸ dvd_zero _)
    have ha_abs_ne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha_ne
    let v := a.natAbs.factorization p
    have hv_lt : v < e := by
      by_contra hge
      push Not at hge
      have hdvd_abs : p ^ e ∣ a.natAbs := (pow_dvd_pow p hge).trans (Nat.ordProj_dvd a.natAbs p)
      exact hdvd_a (Int.natCast_dvd.mpr hdvd_abs)
    by_cases hrv : r ∣ v
    · let u := v / r
      have hru : r * u = v := Nat.mul_div_cancel' hrv
      have hu_lt_e : u < e := by nlinarith
      have hv_dvd_abs : p ^ v ∣ a.natAbs := Nat.ordProj_dvd a.natAbs p
      obtain ⟨a₀, ha₀_eq⟩ := Int.natCast_dvd.mpr hv_dvd_abs
      have hnot_dvd_a₀ : ¬ (p : ℤ) ∣ a₀ := by
        intro hp_a₀
        have hp_abs : p ∣ a₀.natAbs := Int.natCast_dvd.mp hp_a₀
        have ha_abs_eq : a.natAbs = p ^ v * a₀.natAbs := by
          rw [ha₀_eq, Int.natAbs_mul, Int.natAbs_natCast]
        have hdvd_v1 : p ^ (v + 1) ∣ a.natAbs := by
          rw [ha_abs_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ v) hp_abs
        have hv1_le : v + 1 ≤ v := (hp.pow_dvd_iff_le_factorization ha_abs_ne).mp hdvd_v1
        omega
      let m := e - v
      have hm_pos : 1 ≤ m := by omega
      have hcop_a₀ : Nat.Coprime a₀.natAbs (p ^ m) := by
        refine Nat.Coprime.pow_right m ?_
        exact ((hp.coprime_iff_not_dvd).mpr fun h ↦ hnot_dvd_a₀ (Int.natCast_dvd.mpr h)).symm
      let g₀ : (ZMod (p ^ m))ˣ :=
        ZMod.unitOfCoprime a₀.natAbs hcop_a₀ * (if 0 ≤ a₀ then 1 else -1)
      have hg₀_coe : (g₀ : ZMod (p ^ m)) = (a₀ : ZMod (p ^ m)) := by
        dsimp [g₀]
        split_ifs with h0
        · have ha₀_cast : ((a₀.natAbs : ℕ) : ZMod (p ^ m)) = (a₀ : ZMod (p ^ m)) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg h0]
          simp [ha₀_cast]
        · have ha₀_cast : ((a₀.natAbs : ℕ) : ZMod (p ^ m)) = -(a₀ : ZMod (p ^ m)) := by
            rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (by omega), Int.cast_neg]
          simp [ha₀_cast]
      have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
      let R_set : Finset (ZMod (p ^ m))ˣ :=
        Finset.univ.filter fun w : (ZMod (p ^ m))ˣ ↦ w ^ r = g₀
      have hR_card : R_set.card ≤ 2 * r := by
        by_cases hp2 : p = 2
        · subst hp2
          exact card_two_pow_units_pow_eq_le hm_pos (by omega : 1 ≤ r) g₀
        · have : IsCyclic (ZMod (p ^ m))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 m
          exact (card_units_pow_eq_le_of_isCyclic (by omega) g₀).trans (by omega : r ≤ 2 * r)
      let M := p ^ (u + m)
      let S : Finset ℕ := R_set.image fun w : (ZMod (p ^ m))ˣ ↦ p ^ u * (w : ZMod (p ^ m)).val
      have hu_le_v : u ≤ v := by nlinarith
      have hum_le_e : u + m ≤ e := by dsimp [m]; omega
      have hM_pos : 1 ≤ M := Nat.one_le_pow (u + m) p hp.pos
      have hS_sub : S ⊆ Finset.range M := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨w, _, rfl⟩
        rw [Finset.mem_range]
        calc p ^ u * (w : ZMod (p ^ m)).val
            < p ^ u * p ^ m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos hp.pos u)
          _ = M := (pow_add p u m).symm
      refine ⟨M, S, pow_dvd_pow p hum_le_e, hM_pos, hS_sub,
        Finset.card_image_le.trans hR_card, ?_, ?_⟩
      · intro x hmod
        have hdvd_sub : (p ^ e : ℤ) ∣ (x : ℤ) ^ r - a := Int.dvd_of_emod_eq_zero hmod
        have hdvd_v_sub : (p ^ v : ℤ) ∣ (x : ℤ) ^ r - a :=
          (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hv_lt.le)).trans hdvd_sub
        have hdvd_xr_v : (p ^ v : ℤ) ∣ (x : ℤ) ^ r := by
          simpa using dvd_add hdvd_v_sub (Int.natCast_dvd.mpr hv_dvd_abs)
        have hdvd_xr_vN : p ^ v ∣ x ^ r := by exact_mod_cast hdvd_xr_v
        have hdvd_xu : p ^ u ∣ x := by
          rcases eq_or_ne x 0 with rfl | hx0
          · exact dvd_zero _
          · have hvx : v ≤ (x ^ r).factorization p :=
              (hp.pow_dvd_iff_le_factorization (pow_ne_zero r hx0)).mp hdvd_xr_vN
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hvx
            have hu_le : u ≤ x.factorization p := Nat.div_le_of_le_mul (by nlinarith)
            exact (pow_dvd_pow p hu_le).trans (Nat.ordProj_dvd x p)
        obtain ⟨z, rfl⟩ := hdvd_xu
        have hz_congr : (p ^ m : ℤ) ∣ (z : ℤ) ^ r - a₀ := by
          have he_split : (p ^ e : ℤ) = (p ^ v : ℤ) * (p ^ m : ℤ) := by
            norm_cast; rw [← pow_add]; congr 1; dsimp [m]; omega
          have hzr_eq : ((p ^ u * z : ℕ) : ℤ) ^ r - a = (p ^ v : ℤ) * ((z : ℤ) ^ r - a₀) := by
            push_cast; rw [mul_pow, ← pow_mul, mul_comm u r, hru, ha₀_eq, Nat.cast_pow]; ring
          rw [he_split, hzr_eq] at hdvd_sub
          exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr (pow_ne_zero v hp.ne_zero))
            hdvd_sub
        have hz_zmod : ((z : ℕ) : ZMod (p ^ m)) ^ r = (a₀ : ZMod (p ^ m)) := by
          rw [← sub_eq_zero, ← Int.cast_natCast, ← Int.cast_pow, ← Int.cast_sub,
            ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact hz_congr
        have hz_unit : IsUnit ((z : ℕ) : ZMod (p ^ m)) := by
          have hunit_pow : IsUnit (((z : ℕ) : ZMod (p ^ m)) ^ r) := by
            rw [hz_zmod, ← hg₀_coe]; exact g₀.isUnit
          exact (isUnit_pow_iff (by omega : r ≠ 0)).mp hunit_pow
        let w : (ZMod (p ^ m))ˣ := hz_unit.unit
        have hw_coe : (w : ZMod (p ^ m)) = ((z : ℕ) : ZMod (p ^ m)) := IsUnit.unit_spec hz_unit
        have hw_mem : w ∈ R_set := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.ext ?_⟩
          rw [Units.val_pow_eq_pow_val, hw_coe, hz_zmod, hg₀_coe]
        have hx_decomp : p ^ u * z = p ^ u * (w : ZMod (p ^ m)).val + (z / p ^ m) * M := by
          have hz_dm : z = (w : ZMod (p ^ m)).val + (z / p ^ m) * p ^ m := by
            rw [hw_coe, ZMod.val_natCast, mul_comm]; exact (Nat.mod_add_div z (p ^ m)).symm
          calc p ^ u * z
              = p ^ u * ((w : ZMod (p ^ m)).val + (z / p ^ m) * p ^ m) := by rw [← hz_dm]
            _ = p ^ u * (w : ZMod (p ^ m)).val + (z / p ^ m) * (p ^ u * p ^ m) := by ring
            _ = p ^ u * (w : ZMod (p ^ m)).val + (z / p ^ m) * M := by rw [← pow_add]
        have hlt_M : p ^ u * (w : ZMod (p ^ m)).val < M := by
          calc p ^ u * (w : ZMod (p ^ m)).val
              < p ^ u * p ^ m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos hp.pos u)
            _ = M := (pow_add p u m).symm
        rw [hx_decomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_M]
        exact Finset.mem_image.mpr ⟨w, hw_mem, rfl⟩
      · have he1_le : e + 1 ≤ r * (u + m) := by
          have h2m : 2 * m ≤ r * m := Nat.mul_le_mul_right m hr
          have hru_sum : r * (u + m) = v + r * m := by rw [Nat.mul_add, hru]
          have hm_eq : v + m = e := by dsimp [m]; omega
          omega
        have hS_le : (S.card : ℝ) ≤ 2 * (r : ℝ) := by
          exact_mod_cast (Finset.card_image_le.trans hR_card)
        by_cases hp_small : p ≤ (2 * r) ^ r
        · rw [ite_eq_left hp_small]
          have hpow_le : ((p ^ e : ℕ) : ℝ) ^ (1 / (r : ℝ)) ≤ (M : ℝ) := by
            refine le_of_pow_le_pow_left₀ (n := r) (by omega) (by positivity) ?_
            rw [← Real.rpow_natCast (((p ^ e : ℕ) : ℝ) ^ (1 / (r : ℝ))) r,
              ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hr_pos.ne', Real.rpow_one]
            dsimp [M]; norm_cast
            rw [← pow_mul, mul_comm]
            exact Nat.pow_le_pow_right hp.pos (by omega)
          have hdiv1 : (1 : ℝ) / (M : ℝ) ≤ ((p ^ e : ℕ) : ℝ) ^ (-(1 / (r : ℝ))) := by
            rw [Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
            exact one_div_le_one_div_of_le (by positivity) hpow_le
          calc (S.card : ℝ) / (M : ℝ)
              ≤ (2 * (r : ℝ)) / (M : ℝ) :=
                div_le_div_of_nonneg_right hS_le (Nat.cast_nonneg _)
            _ = (2 * (r : ℝ)) * (1 / (M : ℝ)) := by ring
            _ ≤ (2 * (r : ℝ)) * ((p ^ e : ℕ) : ℝ) ^ (-(1 / (r : ℝ))) :=
                mul_le_mul_of_nonneg_left hdiv1 (by positivity)
        · rw [ite_eq_right hp_small, one_mul]
          have hp_gt : ((2 * r) ^ r : ℝ) < (p : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hp_small
          have hmul_le : (2 * (r : ℝ)) * ((p ^ e : ℕ) : ℝ) ^ (1 / (r : ℝ)) ≤ (M : ℝ) := by
            refine le_of_pow_le_pow_left₀ (n := r) (by omega) (by positivity) ?_
            rw [mul_pow, ← Real.rpow_natCast (((p ^ e : ℕ) : ℝ) ^ (1 / (r : ℝ))) r,
              ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hr_pos.ne', Real.rpow_one]
            have h1 : (2 * (r : ℝ)) ^ r * ((p ^ e : ℕ) : ℝ) ≤ (p : ℝ) * ((p ^ e : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hp_gt.le (Nat.cast_nonneg _)
            have h2 : (p : ℝ) * ((p ^ e : ℕ) : ℝ) ≤ (M : ℝ) ^ r := by
              dsimp [M]; norm_cast
              rw [← pow_succ', ← pow_mul, mul_comm _ r]
              exact Nat.pow_le_pow_right hp.pos he1_le
            exact h1.trans h2
          calc (S.card : ℝ) / (M : ℝ)
              ≤ (2 * (r : ℝ)) / (M : ℝ) :=
                div_le_div_of_nonneg_right hS_le (Nat.cast_nonneg _)
            _ ≤ ((p ^ e : ℕ) : ℝ) ^ (-(1 / (r : ℝ))) := by
                rw [div_le_iff₀ (by positivity), Real.rpow_neg (Nat.cast_nonneg _),
                  mul_comm _ (M : ℝ), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
                exact hmul_le
    · refine ⟨p ^ e, ∅, dvd_rfl, Nat.one_le_pow e p hp.pos, Finset.empty_subset _, by simp, ?_, ?_⟩
      · intro x hmod
        exfalso
        have hdvd_sub : (p ^ e : ℤ) ∣ (x : ℤ) ^ r - a := Int.dvd_of_emod_eq_zero hmod
        have hdvd_v1 : (p ^ (v + 1) : ℤ) ∣ (x : ℤ) ^ r - a :=
          (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (by omega))).trans hdvd_sub
        have hxr_ne : x ^ r ≠ 0 := by
          intro h0
          have h0' : (x : ℤ) ^ r = 0 := by exact_mod_cast h0
          rw [h0', zero_sub, dvd_neg] at hdvd_v1
          have hv1_le : v + 1 ≤ v :=
            (hp.pow_dvd_iff_le_factorization ha_abs_ne).mp (Int.natCast_dvd.mp hdvd_v1)
          omega
        by_cases hv_xr : v + 1 ≤ (x ^ r).factorization p
        · have hdvd_xr : (p ^ (v + 1) : ℤ) ∣ (x : ℤ) ^ r :=
            Int.natCast_dvd_natCast.mpr ((pow_dvd_pow p hv_xr).trans (Nat.ordProj_dvd (x ^ r) p))
          have hdvd_a' : (p ^ (v + 1) : ℤ) ∣ a := by simpa using dvd_sub hdvd_xr hdvd_v1
          have hv1_le : v + 1 ≤ v :=
            (hp.pow_dvd_iff_le_factorization ha_abs_ne).mp (Int.natCast_dvd.mp hdvd_a')
          omega
        · have hlt_xr : (x ^ r).factorization p ≤ v := by omega
          have hdiv_lt : (x ^ r).factorization p < v := by
            rcases lt_or_eq_of_le hlt_xr with hlt | heq
            · exact hlt
            · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at heq
              exact absurd ⟨x.factorization p, heq.symm⟩ hrv
          have hv_a : (x ^ r).factorization p + 1 ≤ v := by omega
          have hdvd_a'' : (p ^ ((x ^ r).factorization p + 1) : ℤ) ∣ a :=
            Int.natCast_dvd.mpr ((pow_dvd_pow p hv_a).trans (Nat.ordProj_dvd a.natAbs p))
          have hdvd_sub'' : (p ^ ((x ^ r).factorization p + 1) : ℤ) ∣ (x : ℤ) ^ r - a :=
            (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (by omega))).trans hdvd_v1
          have hdvd_xr' : (p ^ ((x ^ r).factorization p + 1) : ℤ) ∣ (x : ℤ) ^ r := by
            simpa using dvd_add hdvd_sub'' hdvd_a''
          have hle_self : (x ^ r).factorization p + 1 ≤ (x ^ r).factorization p :=
            (hp.pow_dvd_iff_le_factorization hxr_ne).mp (Int.natCast_dvd.mp hdvd_xr')
          omega
      · simp only [Finset.card_empty, CharP.cast_eq_zero, zero_div]
        positivity

private lemma exists_mod_cover_of_primeFactors {N r : ℕ} (hr : 2 ≤ r) (a : ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 1 ≤ N.factorization p) :
    ∃ (M : ℕ) (S : Finset ℕ),
      M ∣ (∏ p ∈ P, p ^ N.factorization p) ∧ 1 ≤ M ∧ S ⊆ Finset.range M ∧
      (∀ y : ℕ, ((y : ℤ) ^ r - a) % ((∏ p ∈ P, p ^ N.factorization p : ℕ) : ℤ) = 0 → y % M ∈ S) ∧
      (S.card : ℝ) ≤ (2 * (r : ℝ)) ^ P.card ∧
      ((S.card : ℝ) / (M : ℝ) ≤
        (∏ p ∈ P, if p ≤ (2 * r) ^ r then (2 * r : ℝ) else 1) *
          ((∏ p ∈ P, p ^ N.factorization p : ℕ) : ℝ) ^ (-(1 / (r : ℝ)))) := by
  induction P using Finset.cons_induction with
  | empty =>
    refine ⟨1, {0}, by simp, le_rfl, by simp, ?_, by simp, by simp⟩
    intro y _; simp [Nat.mod_one]
  | cons p T hpT ih =>
    have hp := (hP p (Finset.mem_cons_self p T)).1
    have he := (hP p (Finset.mem_cons_self p T)).2
    have hT : ∀ q ∈ T, q.Prime ∧ 1 ≤ N.factorization q :=
      fun q hq ↦ hP q (Finset.mem_cons_of_mem hq)
    obtain ⟨M₁, S₁, hM₁_dvd, hM₁_pos, hS₁_sub, hS₁_card, hmod₁, hdens₁⟩ :=
      exists_prime_pow_mod_cover hp he hr a
    obtain ⟨M₂, S₂, hM₂_dvd, hM₂_pos, hS₂_sub, hmod₂, hS₂_card, hdens₂⟩ := ih hT
    let q_p := p ^ N.factorization p
    let N_T := ∏ q ∈ T, q ^ N.factorization q
    have hcop_q : q_p.Coprime N_T := by
      refine Nat.Coprime.prod_right fun q hq ↦ Nat.Coprime.pow _ _ ?_
      exact (Nat.coprime_primes hp (hT q hq).1).mpr fun heq ↦ hpT (heq ▸ hq)
    have hcop_M : M₁.Coprime M₂ :=
      (hcop_q.coprime_dvd_left hM₁_dvd).coprime_dvd_right hM₂_dvd
    have : NeZero M₁ := ⟨by omega⟩
    have : NeZero M₂ := ⟨by omega⟩
    have : NeZero (M₁ * M₂) := ⟨mul_ne_zero (by omega) (by omega)⟩
    let e_crt := ZMod.chineseRemainder hcop_M
    let S : Finset ℕ := (S₁ ×ˢ S₂).image fun uv : ℕ × ℕ ↦
      (e_crt.symm ((uv.1 : ZMod M₁), (uv.2 : ZMod M₂))).val
    have hS_card_nat : S.card ≤ S₁.card * S₂.card :=
      Finset.card_image_le.trans_eq (Finset.card_product S₁ S₂)
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons]
    refine ⟨M₁ * M₂, S, mul_dvd_mul hM₁_dvd hM₂_dvd, Nat.mul_pos hM₁_pos hM₂_pos, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨uv, _, rfl⟩
      exact Finset.mem_range.mpr (ZMod.val_lt _)
    · intro y hmod
      have hdvd_prod : ((q_p * N_T : ℕ) : ℤ) ∣ (y : ℤ) ^ r - a := Int.dvd_of_emod_eq_zero hmod
      have hy₁ : y % M₁ ∈ S₁ := hmod₁ y (Int.emod_eq_zero_of_dvd
        ((Int.natCast_dvd_natCast.mpr (dvd_mul_right q_p N_T)).trans hdvd_prod))
      have hy₂ : y % M₂ ∈ S₂ := hmod₂ y (Int.emod_eq_zero_of_dvd
        ((Int.natCast_dvd_natCast.mpr (dvd_mul_left N_T q_p)).trans hdvd_prod))
      have hcrt_eq : e_crt (y : ZMod (M₁ * M₂)) =
          (((y % M₁ : ℕ) : ZMod M₁), ((y % M₂ : ℕ) : ZMod M₂)) := by
        ext <;> simp [e_crt, ZMod.natCast_mod]
      have hval_eq : y % (M₁ * M₂) =
          (e_crt.symm (((y % M₁ : ℕ) : ZMod M₁), ((y % M₂ : ℕ) : ZMod M₂))).val := by
        rw [← hcrt_eq, e_crt.symm_apply_apply, ZMod.val_natCast]
      rw [hval_eq]
      exact Finset.mem_image.mpr ⟨(y % M₁, y % M₂), Finset.mem_product.mpr ⟨hy₁, hy₂⟩, rfl⟩
    · calc (S.card : ℝ)
          ≤ (S₁.card : ℝ) * (S₂.card : ℝ) := by exact_mod_cast hS_card_nat
        _ ≤ (2 * (r : ℝ)) * (2 * (r : ℝ)) ^ T.card :=
            mul_le_mul (by exact_mod_cast hS₁_card) hS₂_card (Nat.cast_nonneg _) (by positivity)
        _ = (2 * (r : ℝ)) ^ (T.card + 1) := by rw [pow_succ, mul_comm]
    · have hdiv_split : (S.card : ℝ) / ((M₁ * M₂ : ℕ) : ℝ) ≤
          ((S₁.card : ℝ) / (M₁ : ℝ)) * ((S₂.card : ℝ) / (M₂ : ℝ)) := by
        rw [Nat.cast_mul, div_mul_div_comm]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hS_card_nat) (by positivity)
      calc (S.card : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)
          ≤ ((S₁.card : ℝ) / (M₁ : ℝ)) * ((S₂.card : ℝ) / (M₂ : ℝ)) := hdiv_split
        _ ≤ ((if p ≤ (2 * r) ^ r then (2 * r : ℝ) else 1) * (q_p : ℝ) ^ (-(1 / (r : ℝ)))) *
              ((∏ q ∈ T, if q ≤ (2 * r) ^ r then (2 * r : ℝ) else 1) *
                (N_T : ℝ) ^ (-(1 / (r : ℝ)))) :=
            mul_le_mul hdens₁ hdens₂ (by positivity) (by positivity)
        _ = (if p ≤ (2 * r) ^ r then (2 * r : ℝ) else 1) *
              (∏ q ∈ T, if q ≤ (2 * r) ^ r then (2 * r : ℝ) else 1) *
              ((q_p : ℝ) ^ (-(1 / (r : ℝ))) * (N_T : ℝ) ^ (-(1 / (r : ℝ)))) := by ring
        _ = (if p ≤ (2 * r) ^ r then (2 * r : ℝ) else 1) *
              (∏ q ∈ T, if q ≤ (2 * r) ^ r then (2 * r : ℝ) else 1) *
              ((q_p * N_T : ℕ) : ℝ) ^ (-(1 / (r : ℝ))) := by
            rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- **Chen–Xu Theorem 3.1, part (i)** (Ding–Li, Lemma 3.6(i)): for positive
integers $N, r \ge 1$, $a \in \mathbb{Z}$, $K > 0$, and $\varepsilon > 0$,
$$\#\{1 \le y \le K : y^r \equiv a \pmod{N}\} < c \bigl(K N^{-1/r} + N^\varepsilon\bigr)$$
for a constant $c > 0$ depending only on $r$ and $\varepsilon$. -/
theorem powerCongruenceCount_le_of_pow_le {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (a : ℤ) (K : ℝ), 1 ≤ N → 0 < K →
      (powerCongruenceCount N r a K : ℝ) <
        c * (K * (N : ℝ) ^ (-(1 / (r : ℝ))) + (N : ℝ) ^ ε) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · refine ⟨3, by norm_num, fun N a K hN hK ↦ ?_⟩
    simp only [Nat.cast_one, div_one, Real.rpow_neg_one]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    by_cases hNK : K ≤ (N : ℝ)
    · have hle1 : (powerCongruenceCount N 1 a K : ℝ) ≤ 1 := by
        exact_mod_cast powerCongruenceCount_le_one_of_le hN le_rfl a hK (by simpa using hNK)
      have h1_le_Neps : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN_ge1 hε.le
      have hX_ge1 : 1 ≤ K * (N : ℝ)⁻¹ + (N : ℝ) ^ ε := by
        linarith [show 0 ≤ K * (N : ℝ)⁻¹ by positivity]
      calc (powerCongruenceCount N 1 a K : ℝ)
          ≤ 1 := hle1
        _ ≤ K * (N : ℝ)⁻¹ + (N : ℝ) ^ ε := hX_ge1
        _ < 3 * (K * (N : ℝ)⁻¹ + (N : ℝ) ^ ε) := by linarith
    · push Not at hNK
      let S := (Finset.Icc 1 ⌊K⌋₊).filter fun y : ℕ ↦ ((y : ℤ) ^ 1 - a) % (N : ℤ) = 0
      let R_mod := (Finset.range N).filter fun x : ℕ ↦ ((x : ℤ) ^ 1 - a) % (N : ℤ) = 0
      have hsub : S ⊆ (Finset.range (⌊K⌋₊ / N + 1) ×ˢ R_mod).image fun qx ↦ qx.1 * N + qx.2 := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hy_Icc, hmod⟩
        have hy_leK := (Finset.mem_Icc.mp hy_Icc).2
        have hx_mem : y % N ∈ R_mod := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt y hN), ?_⟩
          have heq : (((y % N : ℕ) : ℤ) ^ 1 - a) ≡ ((y : ℤ) ^ 1 - a) [ZMOD (N : ℤ)] := by
            gcongr; exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq y N)
          rwa [Int.ModEq, Int.emod_eq_zero_of_dvd (Int.dvd_of_emod_eq_zero hmod)] at heq
        refine Finset.mem_image.mpr ⟨(y / N, y % N),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Nat.div_le_div_right hy_leK)), hx_mem⟩, ?_⟩
        rw [mul_comm]; exact Nat.div_add_mod y N
      have hnat : powerCongruenceCount N 1 a K ≤ ⌊K⌋₊ / N + 1 := by
        rw [powerCongruenceCount_def]
        calc S.card
            ≤ ((Finset.range (⌊K⌋₊ / N + 1) ×ˢ R_mod).image fun qx ↦ qx.1 * N + qx.2).card :=
              Finset.card_le_card hsub
          _ ≤ (⌊K⌋₊ / N + 1) * modPowerRootCount N 1 a :=
              Finset.card_image_le.trans_eq (by rw [Finset.card_product, Finset.card_range]; rfl)
          _ = ⌊K⌋₊ / N + 1 := by rw [modPowerRootCount_one_eq_one hN a, mul_one]
      have hblocks_le : ((⌊K⌋₊ / N + 1 : ℕ) : ℝ) ≤ K / (N : ℝ) + 1 := by
        push_cast
        have h1 : ((⌊K⌋₊ / N : ℕ) : ℝ) ≤ (⌊K⌋₊ : ℝ) / (N : ℝ) :=
          (le_div_iff₀ hN_pos).mpr (by exact_mod_cast Nat.div_mul_le_self ⌊K⌋₊ N)
        have h2 : (⌊K⌋₊ : ℝ) / (N : ℝ) ≤ K / (N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.floor_le hK.le) hN_pos.le
        linarith
      have h1_lt_KN : 1 ≤ K * (N : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hN_pos]; exact hNK.le
      have hNeps_pos : 0 < 3 * (N : ℝ) ^ ε := by positivity
      calc (powerCongruenceCount N 1 a K : ℝ)
          ≤ ((⌊K⌋₊ / N + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        _ ≤ K / (N : ℝ) + 1 := hblocks_le
        _ = K * (N : ℝ)⁻¹ + 1 := by rw [div_eq_mul_inv]
        _ ≤ 2 * (K * (N : ℝ)⁻¹) := by linarith
        _ < 3 * (K * (N : ℝ)⁻¹ + (N : ℝ) ^ ε) := by linarith
  · have hone_le_prod_2r : ∀ (I : Finset ℕ), (1 : ℝ) ≤ ∏ _p ∈ I, (2 * r : ℝ) := fun I ↦
      Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
        (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun _ _ ↦ by
        exact_mod_cast (by omega : 1 ≤ 2 * r)
    let C_r : ℝ := ∏ _p ∈ Finset.Icc 1 ((2 * r) ^ r), (2 * r : ℝ)
    let B_eps : ℕ := ⌊(2 * (r : ℝ)) ^ (1 / ε)⌋₊
    let C_eps : ℝ := ∏ _p ∈ Finset.Icc 1 B_eps, (2 * r : ℝ)
    have hC_ge1 : 1 ≤ C_r := hone_le_prod_2r _
    have hCeps_ge1 : 1 ≤ C_eps := hone_le_prod_2r _
    refine ⟨C_r + C_eps + 1, by positivity, fun N a K hN hK ↦ ?_⟩
    have hN0 : N ≠ 0 := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hprod_N : (∏ p ∈ N.primeFactors, p ^ N.factorization p) = N :=
      Nat.prod_factorization_pow_eq_self hN0
    have hN_props : ∀ p ∈ N.primeFactors, p.Prime ∧ 1 ≤ N.factorization p := fun p hp ↦
      ⟨Nat.prime_of_mem_primeFactors hp,
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hN0
          (Nat.dvd_of_mem_primeFactors hp)⟩
    obtain ⟨M, S_N, hM_dvd, hM_pos, hS_sub, hmod_S, hcard_S_prime, hdens_S⟩ :=
      exists_mod_cover_of_primeFactors hr2 a N.primeFactors hN_props
    rw [hprod_N] at hM_dvd hmod_S hdens_S
    have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    let Sol := (Finset.Icc 1 ⌊K⌋₊).filter fun y : ℕ ↦ ((y : ℤ) ^ r - a) % (N : ℤ) = 0
    have hsub_blocks : Sol ⊆
        (Finset.range (⌊K⌋₊ / M + 1) ×ˢ S_N).image fun qx ↦ qx.1 * M + qx.2 := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hy_Icc, hmod⟩
      have hy_leK := (Finset.mem_Icc.mp hy_Icc).2
      refine Finset.mem_image.mpr ⟨(y / M, y % M),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right hy_leK)), hmod_S y hmod⟩, ?_⟩
      rw [mul_comm]; exact Nat.div_add_mod y M
    have hnat_Sol : powerCongruenceCount N r a K ≤ (⌊K⌋₊ / M + 1) * S_N.card := by
      rw [powerCongruenceCount_def]
      exact ((Finset.card_le_card hsub_blocks).trans Finset.card_image_le).trans_eq
        (by rw [Finset.card_product, Finset.card_range])
    have hblocks_le : ((⌊K⌋₊ / M + 1 : ℕ) : ℝ) ≤ K / (M : ℝ) + 1 := by
      push_cast
      have h1 : ((⌊K⌋₊ / M : ℕ) : ℝ) ≤ (⌊K⌋₊ : ℝ) / (M : ℝ) :=
        (le_div_iff₀ hM_posR).mpr (by exact_mod_cast Nat.div_mul_le_self ⌊K⌋₊ M)
      have h2 : (⌊K⌋₊ : ℝ) / (M : ℝ) ≤ K / (M : ℝ) :=
        div_le_div_of_nonneg_right (Nat.floor_le hK.le) hM_posR.le
      linarith
    have hprod_le_Cr :
        (∏ p ∈ N.primeFactors, if p ≤ (2 * r) ^ r then (2 * r : ℝ) else 1) ≤ C_r := by
      let S_sm := N.primeFactors.filter fun p ↦ p ≤ (2 * r) ^ r
      have hsub_Icc : S_sm ⊆ Finset.Icc 1 ((2 * r) ^ r) := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpN, hple⟩
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpN).one_le, hple⟩
      calc (∏ p ∈ N.primeFactors, if p ≤ (2 * r) ^ r then (2 * r : ℝ) else 1)
          = ∏ p ∈ S_sm, if p ≤ (2 * r) ^ r then (2 * r : ℝ) else 1 := by
            refine (Finset.prod_subset (Finset.filter_subset _ _) fun p _ hpnot ↦ ?_).symm
            have hgt : ¬ p ≤ (2 * r) ^ r := fun hle ↦ hpnot (Finset.mem_filter.mpr ⟨‹_›, hle⟩)
            exact ite_eq_right hgt
        _ = ∏ _p ∈ S_sm, (2 * r : ℝ) :=
            Finset.prod_congr rfl fun p hp ↦ ite_eq_left (Finset.mem_filter.mp hp).2
        _ ≤ C_r := by
            dsimp [C_r]
            rw [← Finset.prod_sdiff hsub_Icc]
            exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity)
              (hone_le_prod_2r _)
    have hdens_Cr : (S_N.card : ℝ) / (M : ℝ) ≤ C_r * (N : ℝ) ^ (-(1 / (r : ℝ))) :=
      hdens_S.trans (mul_le_mul_of_nonneg_right hprod_le_Cr (by positivity))
    have hcard_eps : (S_N.card : ℝ) ≤ C_eps * (N : ℝ) ^ ε := by
      have hterm : ∀ p ∈ N.primeFactors,
          (2 * (r : ℝ)) ≤ (if p ≤ B_eps then (2 * r : ℝ) else 1) * (p : ℝ) ^ ε := by
        intro p hp
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
        by_cases hple : p ≤ B_eps
        · rw [ite_eq_left hple]
          have h1 : (1 : ℝ) ≤ (p : ℝ) ^ ε := Real.one_le_rpow hp_ge1 hε.le
          nlinarith [show (0 : ℝ) ≤ 2 * (r : ℝ) by positivity]
        · rw [ite_eq_right hple, one_mul]
          have hp_gt : (2 * (r : ℝ)) ^ (1 / ε) < (p : ℝ) :=
            (Nat.floor_lt (by positivity)).mp (Nat.lt_of_not_ge hple)
          calc 2 * (r : ℝ) = ((2 * (r : ℝ)) ^ (1 / ε)) ^ ε := by
                rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one]
            _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hp_gt.le hε.le
      have hprod_term : (2 * (r : ℝ)) ^ N.primeFactors.card ≤
          (∏ p ∈ N.primeFactors, if p ≤ B_eps then (2 * r : ℝ) else 1) *
            (∏ p ∈ N.primeFactors, (p : ℝ)) ^ ε := by
        rw [← Finset.prod_const]
        have hprod_rpow : ∀ (T : Finset ℕ),
            (∏ p ∈ T, (p : ℝ) ^ ε) = (∏ p ∈ T, (p : ℝ)) ^ ε := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | @insert q s hq ih =>
            rw [Finset.prod_insert hq, Finset.prod_insert hq, ih,
              Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
        rw [← hprod_rpow, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
      have hprod_le_Ceps :
          (∏ p ∈ N.primeFactors, if p ≤ B_eps then (2 * r : ℝ) else 1) ≤ C_eps := by
        let S_sm := N.primeFactors.filter fun p ↦ p ≤ B_eps
        have hsub_Icc : S_sm ⊆ Finset.Icc 1 B_eps := fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨hpN, hple⟩
          exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpN).one_le, hple⟩
        calc (∏ p ∈ N.primeFactors, if p ≤ B_eps then (2 * r : ℝ) else 1)
            = ∏ p ∈ S_sm, if p ≤ B_eps then (2 * r : ℝ) else 1 := by
              refine (Finset.prod_subset (Finset.filter_subset _ _) fun p _ hpnot ↦ ?_).symm
              have hgt : ¬ p ≤ B_eps := fun hle ↦ hpnot (Finset.mem_filter.mpr ⟨‹_›, hle⟩)
              exact ite_eq_right hgt
          _ = ∏ _p ∈ S_sm, (2 * r : ℝ) :=
              Finset.prod_congr rfl fun p hp ↦ ite_eq_left (Finset.mem_filter.mp hp).2
          _ ≤ C_eps := by
              dsimp [C_eps]
              rw [← Finset.prod_sdiff hsub_Icc]
              exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity)
                (hone_le_prod_2r _)
      have hrad_le_N : (∏ p ∈ N.primeFactors, (p : ℝ)) ^ ε ≤ (N : ℝ) ^ ε := by
        refine Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) ?_ hε.le
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
      calc (S_N.card : ℝ)
          ≤ (2 * (r : ℝ)) ^ N.primeFactors.card := hcard_S_prime
        _ ≤ (∏ p ∈ N.primeFactors, if p ≤ B_eps then (2 * r : ℝ) else 1) *
              (∏ p ∈ N.primeFactors, (p : ℝ)) ^ ε := hprod_term
        _ ≤ C_eps * (N : ℝ) ^ ε :=
            mul_le_mul hprod_le_Ceps hrad_le_N (by positivity) (by positivity)
    have hmain : (powerCongruenceCount N r a K : ℝ) ≤
        C_r * (K * (N : ℝ) ^ (-(1 / (r : ℝ)))) + C_eps * (N : ℝ) ^ ε := by
      calc (powerCongruenceCount N r a K : ℝ)
          ≤ ((⌊K⌋₊ / M + 1 : ℕ) : ℝ) * (S_N.card : ℝ) := by exact_mod_cast hnat_Sol
        _ ≤ (K / (M : ℝ) + 1) * (S_N.card : ℝ) :=
            mul_le_mul_of_nonneg_right hblocks_le (Nat.cast_nonneg _)
        _ = ((S_N.card : ℝ) / (M : ℝ)) * K + (S_N.card : ℝ) := by ring
        _ ≤ (C_r * (N : ℝ) ^ (-(1 / (r : ℝ)))) * K + C_eps * (N : ℝ) ^ ε :=
            add_le_add (mul_le_mul_of_nonneg_right hdens_Cr hK.le) hcard_eps
        _ = C_r * (K * (N : ℝ) ^ (-(1 / (r : ℝ)))) + C_eps * (N : ℝ) ^ ε := by ring
    have hterm1_nn : 0 ≤ K * (N : ℝ) ^ (-(1 / (r : ℝ))) := by positivity
    have hterm2_pos : 0 < (N : ℝ) ^ ε := by positivity
    nlinarith

end PowerCongruence

/-! ### 2. Integer-Exponent Sum Bound (Lemma 3.7) -/

section IntegerExponentSum

/-- Maximum over residue classes $f \in \{0, \dots, d - 1\}$ of the number of integers
$1 \le m_1 \le (\log(2x)/\log 2)^{1/r_1}$ satisfying $2^{m_1^{r_1}} \equiv f \pmod{d}$. -/
@[expose]
noncomputable def twoPowPolyCongruenceMax (d r₁ : ℕ) (x : ℝ) : ℕ :=
  (Finset.range d).sup fun f : ℕ ↦
    ((Finset.Icc 1 ⌊(Real.log (2 * x) / Real.log 2) ^ (1 / (r₁ : ℝ))⌋₊).filter
      fun m₁ : ℕ ↦ ((2 ^ (m₁ ^ r₁) : ℤ) - (f : ℤ)) % (d : ℤ) = 0).card

/-- Definitional unfolding of `twoPowPolyCongruenceMax`. -/
lemma twoPowPolyCongruenceMax_def (d r₁ : ℕ) (x : ℝ) :
    twoPowPolyCongruenceMax d r₁ x =
      (Finset.range d).sup fun f : ℕ ↦
        ((Finset.Icc 1 ⌊(Real.log (2 * x) / Real.log 2) ^ (1 / (r₁ : ℝ))⌋₊).filter
          fun m₁ : ℕ ↦ ((2 ^ (m₁ ^ r₁) : ℤ) - (f : ℤ)) % (d : ℤ) = 0).card := rfl

private lemma card_twoPowPolyCongruence_le_powerCongruence {d r₁ : ℕ} (hd : 1 ≤ d)
    (hodd : ¬ 2 ∣ d) (_hr₁ : 1 ≤ r₁) (f : ℕ) {x : ℝ} (_hx : 4 ≤ x) :
    ∃ a₀ < ordTwo d,
      ((Finset.Icc 1 ⌊(Real.log (2 * x) / Real.log 2) ^ (1 / (r₁ : ℝ))⌋₊).filter
        fun m₁ : ℕ ↦ ((2 ^ (m₁ ^ r₁) : ℤ) - (f : ℤ)) % (d : ℤ) = 0).card ≤
        powerCongruenceCount (ordTwo d) r₁ (a₀ : ℤ)
          ((Real.log (2 * x) / Real.log 2) ^ (1 / (r₁ : ℝ))) := by
  let S := (Finset.Icc 1 ⌊(Real.log (2 * x) / Real.log 2) ^ (1 / (r₁ : ℝ))⌋₊).filter
    fun m₁ : ℕ ↦ ((2 ^ (m₁ ^ r₁) : ℤ) - (f : ℤ)) % (d : ℤ) = 0
  have hord_pos : 1 ≤ ordTwo d := one_le_ordTwo_of_odd hd hodd
  by_cases hempty : S.card = 0
  · exact ⟨0, hord_pos, by rw [hempty]; exact Nat.zero_le _⟩
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
  have hmod₀ : ((2 ^ (m₀ ^ r₁) : ℤ) - (f : ℤ)) % (d : ℤ) = 0 := (Finset.mem_filter.mp hm₀).2
  have : NeZero d := ⟨by omega⟩
  have h2_unit : IsUnit (2 : ZMod d) := by
    rw [← Nat.cast_ofNat, ZMod.isUnit_iff_coprime]
    exact (Nat.prime_two.coprime_iff_not_dvd).mpr hodd
  have hsub : ∀ m₁ ∈ S,
      ((m₁ : ℤ) ^ r₁ - (((m₀ ^ r₁) % (ordTwo d) : ℕ) : ℤ)) % (ordTwo d : ℤ) = 0 := by
    intro m₁ hm₁
    have hmod₁ : ((2 ^ (m₁ ^ r₁) : ℤ) - (f : ℤ)) % (d : ℤ) = 0 := (Finset.mem_filter.mp hm₁).2
    have hpow_eq : (2 : ZMod d) ^ (m₁ ^ r₁) = (2 : ZMod d) ^ (m₀ ^ r₁) := by
      have h1 : ((2 : ZMod d) ^ (m₁ ^ r₁)) = (f : ZMod d) := by
        rw [← sub_eq_zero, ← Int.cast_ofNat, ← Int.cast_pow, ← Int.cast_natCast, ← Int.cast_sub,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact Int.dvd_of_emod_eq_zero hmod₁
      have h0 : ((2 : ZMod d) ^ (m₀ ^ r₁)) = (f : ZMod d) := by
        rw [← sub_eq_zero, ← Int.cast_ofNat, ← Int.cast_pow, ← Int.cast_natCast, ← Int.cast_sub,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact Int.dvd_of_emod_eq_zero hmod₀
      rw [h1, h0]
    let u2 : (ZMod d)ˣ := h2_unit.unit
    have hu2 : (u2 : ZMod d) = (2 : ZMod d) := IsUnit.unit_spec h2_unit
    have hu_pow : u2 ^ (m₁ ^ r₁) = u2 ^ (m₀ ^ r₁) := Units.ext (by simpa [hu2] using hpow_eq)
    have hord_u2 : orderOf u2 = ordTwo d := by
      rw [ordTwo_def, ← hu2, orderOf_units]
    have hmod_ord : (m₁ ^ r₁) ≡ (m₀ ^ r₁) [MOD ordTwo d] := by
      rw [← hord_u2, ← pow_eq_pow_iff_modEq]
      exact hu_pow
    rw [← Int.dvd_iff_emod_eq_zero, ← Int.modEq_iff_dvd, ← Int.natCast_pow, Int.natCast_modEq_iff]
    exact (hmod_ord.trans (Nat.mod_modEq _ _).symm).symm
  let a₀ : ℕ := (m₀ ^ r₁) % (ordTwo d)
  refine ⟨a₀, Nat.mod_lt _ hord_pos, ?_⟩
  rw [powerCongruenceCount_def]
  refine Finset.card_le_card fun m₁ hm₁ ↦ ?_
  rw [Finset.mem_filter]
  exact ⟨(Finset.mem_filter.mp hm₁).1, hsub m₁ hm₁⟩

/-- **Integer-exponent sum bound** (Ding–Li, Lemma 3.7): for any real $k > 0$
and positive integer $r_1 \ge 1$, there exist $C > 0$ and $X_0 \ge 4$ such that for all $x \ge X_0$,
$$\sum_{\substack{d \ge 1,\ 2 \nmid d \\ P^+(d) \le \log x}}
  \frac{\mu(d)^2 k^{3 \omega(d)}}{d} \max_f \#\bigl\{1 \le m_1 \le (\log(2x)/\log 2)^{1/r_1} :
    2^{m_1^{r_1}} \equiv f \pmod{d}\bigr\} \le C (\log x)^{1 / r_1}.$$ -/
theorem sum_twoPowPolyCongruenceMax_le {k : ℝ} (hk : 0 < k) {r₁ : ℕ} (hr₁ : 1 ≤ r₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 4 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        (∑ d ∈ oddSmoothSquarefree ⌊Real.log x⌋₊,
          ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
            k ^ (3 * ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
            (twoPowPolyCongruenceMax d r₁ x : ℝ)) ≤
            C * (Real.log x) ^ (1 / (r₁ : ℝ)) := by
  have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast hr₁
  let ε : ℝ := 1 / (2 * (r₁ : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨c_cx, hc_cx_pos, hc_cx⟩ := powerCongruenceCount_le_of_pow_le hr₁ hε
  let B : ℝ := k ^ 3
  have hB : 0 < B := pow_pos hk 3
  have hET_sum := summable_erdosTuranOrderTerm hB (one_div_pos.mpr hr₁_pos)
  let S_ET : ℝ := ∑' d : ℕ, erdosTuranOrderTerm B (1 / (r₁ : ℝ)) d
  have hS_ET_nn : 0 ≤ S_ET := tsum_erdosTuranOrderTerm_nonneg hB (one_div_pos.mpr hr₁_pos)
  let γ : ℝ := EulerProduct.meisselMertensConstant
  let K_mert : ℝ := |γ| + 15
  let C_mert : ℝ := Real.exp (B * K_mert)
  let C_tot : ℝ := c_cx * (4 ^ (1 / (r₁ : ℝ)) * S_ET + 4 ^ ε * C_mert * (B / ε) ^ B) + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let L₀ : ℝ := max (Real.exp (max 2 (B / ε))) ((2 : ℝ) ^ (1 / ε))
  let X₀ : ℝ := Real.exp L₀
  have hL₀_ge2 : 2 ≤ L₀ := by
    have h1 : (2 : ℝ) ≤ Real.exp (max 2 (B / ε)) :=
      le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)])
        (Real.exp_le_exp.mpr (le_max_left _ _))
    exact h1.trans (le_max_left _ _)
  have hX₀_ge4 : 4 ≤ X₀ := by
    calc (4 : ℝ) ≤ Real.exp 2 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          rw [show (2 : ℝ) = (1 : ℝ) + 1 by ring, Real.exp_add]
          nlinarith
      _ ≤ Real.exp L₀ := Real.exp_le_exp.mpr hL₀_ge2
  refine ⟨C_tot, by positivity, X₀, hX₀_ge4, fun x hx ↦ ?_⟩
  have hx_ge4 : 4 ≤ x := le_trans hX₀_ge4 hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge_L₀ : L₀ ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hlogx_ge : Real.exp (max 2 (B / ε)) ≤ Real.log x :=
    (le_max_left _ _).trans hlogx_ge_L₀
  have hlogx_ge2 : 2 ≤ Real.log x := hL₀_ge2.trans hlogx_ge_L₀
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloglogx_ge : max 2 (B / ε) ≤ Real.log (Real.log x) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hlogx_ge
    rwa [Real.log_exp] at h1
  have hloglogx_pos : 0 < Real.log (Real.log x) := by
    have : 2 ≤ max 2 (B / ε) := le_max_left _ _
    linarith
  let K : ℝ := (Real.log (2 * x) / Real.log 2) ^ (1 / (r₁ : ℝ))
  have h2x_le_x2 : 2 * x ≤ x ^ 2 := by nlinarith
  have hlog2x_le : Real.log (2 * x) / Real.log 2 ≤ 4 * Real.log x := by
    have h1 : Real.log (2 * x) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) h2x_le_x2
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    have hlog2_ge : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [div_le_iff₀ hlog2]
    nlinarith [hlogx_pos.le]
  have hq_pos : 0 < Real.log (2 * x) / Real.log 2 :=
    div_pos (Real.log_pos (by linarith)) hlog2
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hq_pos _
  have hK_pow_le : K ^ r₁ ≤ 4 * Real.log x := by
    dsimp [K]
    rw [← Real.rpow_natCast ((Real.log (2 * x) / Real.log 2) ^ (1 / (r₁ : ℝ))) r₁,
      ← Real.rpow_mul hq_pos.le, one_div_mul_cancel hr₁_pos.ne', Real.rpow_one]
    exact hlog2x_le
  have hK_le : K ≤ 4 ^ (1 / (r₁ : ℝ)) * (Real.log x) ^ (1 / (r₁ : ℝ)) := by
    dsimp [K]
    calc (Real.log (2 * x) / Real.log 2) ^ (1 / (r₁ : ℝ))
        ≤ (4 * Real.log x) ^ (1 / (r₁ : ℝ)) :=
          Real.rpow_le_rpow hq_pos.le hlog2x_le (by positivity)
      _ = 4 ^ (1 / (r₁ : ℝ)) * (Real.log x) ^ (1 / (r₁ : ℝ)) :=
          Real.mul_rpow (by norm_num) hlogx_pos.le
  let D_set := oddSmoothSquarefree ⌊Real.log x⌋₊
  have hmax_bound : ∀ d ∈ D_set, (twoPowPolyCongruenceMax d r₁ x : ℝ) ≤
      c_cx * (K * (ordTwo d : ℝ) ^ (-(1 / (r₁ : ℝ))) + (4 * Real.log x) ^ ε) := by
    intro d hd
    rcases mem_oddSmoothSquarefree_iff.mp hd with ⟨hd1, hodd, _, _⟩
    have hord1 : 1 ≤ ordTwo d := one_le_ordTwo_of_odd hd1 hodd
    have hord_pos : (0 : ℝ) < (ordTwo d : ℝ) := by exact_mod_cast hord1
    have hterm : ∀ a : ℕ,
        (powerCongruenceCount (ordTwo d) r₁ (a : ℤ) K : ℝ) ≤
          c_cx * (K * (ordTwo d : ℝ) ^ (-(1 / (r₁ : ℝ))) + (4 * Real.log x) ^ ε) := by
      intro a
      by_cases hord_large : K ^ r₁ ≤ (ordTwo d : ℝ)
      · have hle1 : (powerCongruenceCount (ordTwo d) r₁ (a : ℤ) K : ℝ) ≤ 1 := by
          exact_mod_cast powerCongruenceCount_le_one_of_le hord1 hr₁ (a : ℤ) hK_pos hord_large
        have h2_le_eps : (2 : ℝ) ≤ (4 * Real.log x) ^ ε := by
          have h2pow_le : (2 : ℝ) ^ (1 / ε) ≤ 4 * Real.log x :=
            ((le_max_right _ _).trans hlogx_ge_L₀).trans (by linarith)
          calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
                rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hε.ne', Real.rpow_one]
            _ ≤ (4 * Real.log x) ^ ε :=
                Real.rpow_le_rpow (by positivity) h2pow_le hε.le
        have hhalf_le_cx : 1 / 2 ≤ c_cx := by
          have h0 := hc_cx 1 0 1 le_rfl zero_lt_one
          have hcnt1 : powerCongruenceCount 1 r₁ 0 1 = 1 := by
            rw [powerCongruenceCount_def]; simp
          rw [hcnt1] at h0
          push_cast at h0
          simp only [Real.one_rpow, one_mul] at h0
          linarith
        calc (powerCongruenceCount (ordTwo d) r₁ (a : ℤ) K : ℝ)
            ≤ 1 := hle1
          _ = (1 / 2) * 2 := by norm_num
          _ ≤ (1 / 2) * (K * (ordTwo d : ℝ) ^ (-(1 / (r₁ : ℝ))) + (4 * Real.log x) ^ ε) := by
              linarith [show 0 ≤ K * (ordTwo d : ℝ) ^ (-(1 / (r₁ : ℝ))) by positivity]
          _ ≤ c_cx * (K * (ordTwo d : ℝ) ^ (-(1 / (r₁ : ℝ))) + (4 * Real.log x) ^ ε) :=
              mul_le_mul_of_nonneg_right hhalf_le_cx (by positivity)
      · push Not at hord_large
        have hord_le_4log : (ordTwo d : ℝ) ≤ 4 * Real.log x :=
          le_trans hord_large.le hK_pow_le
        have heps_le : (ordTwo d : ℝ) ^ ε ≤ (4 * Real.log x) ^ ε :=
          Real.rpow_le_rpow hord_pos.le hord_le_4log hε.le
        have h0 := (hc_cx (ordTwo d) (a : ℤ) K hord1 hK_pos).le
        exact h0.trans (mul_le_mul_of_nonneg_left (by linarith) hc_cx_pos.le)
    have hsup_real : ∀ s : Finset ℕ,
        (∀ f ∈ s,
          (((Finset.Icc 1 ⌊(Real.log (2 * x) / Real.log 2) ^ (1 / (r₁ : ℝ))⌋₊).filter
            fun m₁ : ℕ ↦ ((2 ^ (m₁ ^ r₁) : ℤ) - (f : ℤ)) % (d : ℤ) = 0).card : ℝ) ≤
          c_cx * (K * (ordTwo d : ℝ) ^ (-(1 / (r₁ : ℝ))) + (4 * Real.log x) ^ ε)) →
        ((s.sup fun f : ℕ ↦
          ((Finset.Icc 1 ⌊(Real.log (2 * x) / Real.log 2) ^ (1 / (r₁ : ℝ))⌋₊).filter
            fun m₁ : ℕ ↦ ((2 ^ (m₁ ^ r₁) : ℤ) - (f : ℤ)) % (d : ℤ) = 0).card : ℕ) : ℝ) ≤
          c_cx * (K * (ordTwo d : ℝ) ^ (-(1 / (r₁ : ℝ))) + (4 * Real.log x) ^ ε) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro _
          simp only [Finset.sup_empty, bot_eq_zero, Nat.cast_zero]
          positivity
      | @insert f s _ ih =>
          intro hs
          simp only [Finset.sup_insert, Nat.cast_max, max_le_iff]
          exact ⟨hs f (Finset.mem_insert_self f s),
            ih fun g hg ↦ hs g (Finset.mem_insert_of_mem hg)⟩
    rw [twoPowPolyCongruenceMax]
    refine hsup_real (Finset.range d) fun f _ ↦ ?_
    obtain ⟨a₀, _, ha₀⟩ := card_twoPowPolyCongruence_le_powerCongruence hd1 hodd hr₁ f hx_ge4
    have ha₀R : (((Finset.Icc 1 ⌊(Real.log (2 * x) / Real.log 2) ^ (1 / (r₁ : ℝ))⌋₊).filter
        fun m₁ : ℕ ↦ ((2 ^ (m₁ ^ r₁) : ℤ) - (f : ℤ)) % (d : ℤ) = 0).card : ℝ) ≤
        (powerCongruenceCount (ordTwo d) r₁ (a₀ : ℤ) K : ℝ) := by
      exact_mod_cast ha₀
    exact ha₀R.trans (hterm a₀)
  have hsplit_sum :
      (∑ d ∈ D_set,
        ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
          k ^ (3 * (ArithmeticFunction.cardDistinctFactors d)) / (d : ℝ)) *
          (twoPowPolyCongruenceMax d r₁ x : ℝ)) ≤
        c_cx * K * (∑ d ∈ D_set, erdosTuranOrderTerm B (1 / (r₁ : ℝ)) d) +
          c_cx * (4 * Real.log x) ^ ε *
            (∑ d ∈ D_set,
              ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    rcases mem_oddSmoothSquarefree_iff.mp hd with ⟨hd1, hodd, _, _⟩
    have hB_pow : k ^ (3 * (ArithmeticFunction.cardDistinctFactors d)) =
        B ^ (ArithmeticFunction.cardDistinctFactors d) := by
      dsimp [B]; rw [pow_mul]
    have hET_eq : erdosTuranOrderTerm B (1 / (r₁ : ℝ)) d =
        ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
          B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
          (ordTwo d : ℝ) ^ (-(1 / (r₁ : ℝ))) := by
      rw [erdosTuranOrderTerm_def, ite_eq_left ⟨hd1, hodd⟩, Real.rpow_neg (Nat.cast_nonneg _)]
      ring
    calc ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
            k ^ (3 * (ArithmeticFunction.cardDistinctFactors d)) / (d : ℝ)) *
          (twoPowPolyCongruenceMax d r₁ x : ℝ)
        ≤ ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
              B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) *
            (c_cx * (K * (ordTwo d : ℝ) ^ (-(1 / (r₁ : ℝ))) + (4 * Real.log x) ^ ε)) := by
          rw [hB_pow]
          exact mul_le_mul_of_nonneg_left (hmax_bound d hd) (by positivity)
      _ = c_cx * K * erdosTuranOrderTerm B (1 / (r₁ : ℝ)) d +
            c_cx * (4 * Real.log x) ^ ε *
              ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) := by
          rw [hET_eq]; ring
  have hsum1_le : ∑ d ∈ D_set, erdosTuranOrderTerm B (1 / (r₁ : ℝ)) d ≤ S_ET :=
    hET_sum.sum_le_tsum D_set fun d _ ↦ erdosTuranOrderTerm_nonneg hB.le _ d
  let P_log := ∏ p ∈ Nat.primesLE ⌊Real.log x⌋₊, p
  have hP_pos : 1 ≤ P_log := Finset.one_le_prod fun p hp ↦ (Nat.prime_of_mem_primesLE hp).one_le
  have hP_pf : P_log.primeFactors = Nat.primesLE ⌊Real.log x⌋₊ := by
    ext p
    simp only [Nat.mem_primeFactors, P_log]
    refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ?_, fun hp ↦ ?_⟩
    · rcases (hp.prime.dvd_finsetProd_iff id).mp hdvd with ⟨q, hq, hpq⟩
      have hpeq : q = p := (Nat.prime_of_mem_primesLE hq).dvd_iff_eq hp.ne_one |>.mp hpq
      rwa [← hpeq]
    · exact ⟨Nat.prime_of_mem_primesLE hp, Finset.dvd_prod_of_mem id hp, by omega⟩
  have hsum2_le :
      ∑ d ∈ D_set,
        ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
          B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) ≤
        C_mert * (Real.log (Real.log x)) ^ B := by
    let D_sq := D_set.filter Squarefree
    have hsq_eq :
        ∑ d ∈ D_set,
          ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
            B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) =
          ∑ d ∈ D_sq, (B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) := by
      symm
      dsimp [D_sq]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hsq : Squarefree d
      · rw [ite_eq_left hsq, ArithmeticFunction.moebius_apply_of_squarefree hsq]
        norm_cast
        have hsq1 : ((Int.negSucc 0 ^ ArithmeticFunction.cardFactors d) ^ 2 : ℤ) = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; simp
        rw [hsq1]; norm_num
      · rw [ite_eq_right hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
    have hD_dvd : ∀ d ∈ D_sq, Squarefree d ∧ d ∣ P_log := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdD, hsq⟩
      rcases mem_oddSmoothSquarefree_iff.mp hdD with ⟨_, _, _, hpf⟩
      refine ⟨hsq, ?_⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦ ?_
      rw [Nat.mem_primesLE]
      exact ⟨hpf p hp, Nat.prime_of_mem_primeFactors hp⟩
    have hmert :=
      EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hlogx_ge2
    rw [abs_le] at hmert
    have h15 : 15 / Real.log (Real.log x) ≤ 15 :=
      div_le_self (by norm_num) (by linarith [le_max_left 2 (B / ε)])
    have hm2_le : EulerProduct.mertensSecondSum (Real.log x) ≤
        Real.log (Real.log (Real.log x)) + K_mert := by
      have : γ ≤ |γ| := le_abs_self γ
      simp only [γ, K_mert] at this ⊢
      linarith [hmert.2]
    calc ∑ d ∈ D_set,
          ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
            B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ))
        = ∑ d ∈ D_sq, (B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) := hsq_eq
      _ ≤ ∏ p ∈ P_log.primeFactors, (1 + B / (p : ℝ)) :=
          sum_squarefree_dvd_le_prod hP_pos hB.le D_sq hD_dvd
      _ ≤ ∏ p ∈ P_log.primeFactors, Real.exp (B / (p : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦
            by linarith [Real.add_one_le_exp (B / (p : ℝ))]
      _ = Real.exp (B * EulerProduct.mertensSecondSum (Real.log x)) := by
          rw [← Real.exp_sum, hP_pf, EulerProduct.mertensSecondSum_eq, Finset.mul_sum]
          simp only [div_eq_mul_inv, one_mul]
      _ ≤ Real.exp (B * (Real.log (Real.log (Real.log x)) + K_mert)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm2_le hB.le)
      _ = C_mert * (Real.log (Real.log x)) ^ B := by
          rw [mul_add, Real.exp_add, mul_comm B (Real.log (Real.log (Real.log x))),
            ← Real.rpow_def_of_pos hloglogx_pos, mul_comm]
  have hloglog_le : (Real.log (Real.log x)) ^ B ≤ ((B / ε) ^ B) * (Real.log x) ^ ε := by
    have h1 : Real.log (Real.log x) ≤ (B / ε) * (Real.log x) ^ (ε / B) := by
      have hu_pos : 0 < (Real.log x) ^ (ε / B) := Real.rpow_pos_of_pos hlogx_pos _
      have hlog_eq : Real.log ((Real.log x) ^ (ε / B)) = (ε / B) * Real.log (Real.log x) :=
        Real.log_rpow hlogx_pos _
      have hle : Real.log ((Real.log x) ^ (ε / B)) ≤ (Real.log x) ^ (ε / B) :=
        Real.log_le_self hu_pos.le
      rw [hlog_eq] at hle
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      rw [div_mul_eq_mul_div, div_le_iff₀ hB] at hle
      nlinarith
    calc (Real.log (Real.log x)) ^ B
        ≤ ((B / ε) * (Real.log x) ^ (ε / B)) ^ B :=
          Real.rpow_le_rpow hloglogx_pos.le h1 hB.le
      _ = (B / ε) ^ B * ((Real.log x) ^ (ε / B)) ^ B :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (B / ε) ^ B * (Real.log x) ^ ε := by
          rw [← Real.rpow_mul hlogx_pos.le, div_mul_cancel₀ _ hB.ne']
  have hterm2_le :
      c_cx * (4 * Real.log x) ^ ε * (C_mert * (Real.log (Real.log x)) ^ B) ≤
        c_cx * (4 ^ ε * C_mert * (B / ε) ^ B) * (Real.log x) ^ (1 / (r₁ : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hlogx_pos.le]
    calc c_cx * (4 ^ ε * (Real.log x) ^ ε) * (C_mert * (Real.log (Real.log x)) ^ B)
        ≤ c_cx * (4 ^ ε * (Real.log x) ^ ε) * (C_mert * (((B / ε) ^ B) * (Real.log x) ^ ε)) := by
          gcongr
      _ = c_cx * (4 ^ ε * C_mert * (B / ε) ^ B) * ((Real.log x) ^ ε * (Real.log x) ^ ε) := by
          ring
      _ = c_cx * (4 ^ ε * C_mert * (B / ε) ^ B) * (Real.log x) ^ (1 / (r₁ : ℝ)) := by
          rw [← Real.rpow_add hlogx_pos]
          congr 2
          dsimp [ε]; field_simp [hr₁_pos.ne']; ring
  have hterm1_le :
      c_cx * K * S_ET ≤ c_cx * (4 ^ (1 / (r₁ : ℝ)) * S_ET) * (Real.log x) ^ (1 / (r₁ : ℝ)) := by
    calc c_cx * K * S_ET
        ≤ c_cx * (4 ^ (1 / (r₁ : ℝ)) * (Real.log x) ^ (1 / (r₁ : ℝ))) * S_ET := by gcongr
      _ = c_cx * (4 ^ (1 / (r₁ : ℝ)) * S_ET) * (Real.log x) ^ (1 / (r₁ : ℝ)) := by ring
  calc (∑ d ∈ D_set,
        ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
          k ^ (3 * (ArithmeticFunction.cardDistinctFactors d)) / (d : ℝ)) *
          (twoPowPolyCongruenceMax d r₁ x : ℝ))
      ≤ c_cx * K * (∑ d ∈ D_set, erdosTuranOrderTerm B (1 / (r₁ : ℝ)) d) +
          c_cx * (4 * Real.log x) ^ ε *
            (∑ d ∈ D_set,
              ((ArithmeticFunction.moebius d : ℝ) ^ 2 *
                B ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ))) :=
        hsplit_sum
    _ ≤ c_cx * K * S_ET + c_cx * (4 * Real.log x) ^ ε * (C_mert * (Real.log (Real.log x)) ^ B) := by
        gcongr
    _ ≤ c_cx * (4 ^ (1 / (r₁ : ℝ)) * S_ET) * (Real.log x) ^ (1 / (r₁ : ℝ)) +
          c_cx * (4 ^ ε * C_mert * (B / ε) ^ B) * (Real.log x) ^ (1 / (r₁ : ℝ)) :=
        add_le_add hterm1_le hterm2_le
    _ ≤ C_tot * (Real.log x) ^ (1 / (r₁ : ℝ)) := by
        dsimp [C_tot]
        have : 0 ≤ (Real.log x) ^ (1 / (r₁ : ℝ)) := by positivity
        nlinarith

end IntegerExponentSum

end Papers.arxiv_2606_06118
