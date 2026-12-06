module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky and Armin Weiß, "The
   Complexity of Finding Coset-Generating Polymorphisms and the Promise Metaproblem",
   lipics-icalp-2026-169, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.169. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.lipics_icalp_2026_169.MatchingBipartite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.IntervalCases
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Order-Two Cosets, Dihedral Groups, Order-`4p` Classification, and Prime Finding

This module formalizes the group-theoretic machinery of Section 7:

* `IsOrderTwoCoset`: left cosets of order-2 subgroups and their pair characterization;
* **Lemma 17** (`lemma17_dihedral_orderTwoCosets`): characterization of order-2 cosets in
  `DihedralGroup (2 * m)` for `0 < m` (with guard `0 < m`, since `DihedralGroup 0` is infinite);
* **Remark 18** (`remark18_dihedral_odd_orderTwoCosets`): characterization of order-2 cosets in
  `DihedralGroup r` for odd `r` as edges of `K_{r,r}`;
* `order_four_mul_prime_classification`: Sylow classification of groups of order `4 * p` for
  prime `p ≥ 5` with respect to order-2 elements;
* `matchingBipartite_of_orderTwoCoset_graph`: any graph with a vertex of degree at least `4`
  embedded into a group of order `4 * p` (`p ≥ 5` prime) whose edges map to order-2 cosets lies
  in `MatchingBipartite`;
* `findPrimeGe5`: polynomial-time unary Bertrand prime finder (`5 ≤ p`, `p.Prime`, `n ≤ 2 * p`).
-/

public section

namespace Papers.lipics_icalp_2026_169

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Cosets of Order-2 Subgroups -/

/-- A subset `S ⊆ G` is a coset of a subgroup of order 2 if `S = g H` for some `g ∈ G` and
`H ≤ G` with `Nat.card H = 2`. -/
@[expose] public def IsOrderTwoCoset {G : Type*} [Group G] (S : Set G) : Prop :=
  ∃ (g : G) (H : Subgroup G), Nat.card H = 2 ∧ S = {x | ∃ h ∈ H, x = g * h}

theorem isOrderTwoCoset_pair_iff {G : Type*} [Group G] {u v : G} (hne : u ≠ v) :
    IsOrderTwoCoset ({u, v} : Set G) ↔ orderOf (u⁻¹ * v) = 2 := by
  constructor
  · rintro ⟨g, H, hcard, hS⟩
    have hu : u ∈ ({u, v} : Set G) := by simp
    have hv : v ∈ ({u, v} : Set G) := by simp
    rw [hS] at hu hv
    obtain ⟨h₁, hh₁, rfl⟩ := hu
    obtain ⟨h₂, hh₂, rfl⟩ := hv
    have hmem : (g * h₁)⁻¹ * (g * h₂) ∈ H := by
      have heq : (g * h₁)⁻¹ * (g * h₂) = h₁⁻¹ * h₂ := by group
      rw [heq]
      exact H.mul_mem (H.inv_mem hh₁) hh₂
    have hne1 : (g * h₁)⁻¹ * (g * h₂) ≠ 1 := fun h =>
      hne (inv_mul_eq_one.mp h)
    have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
    let x : H := ⟨(g * h₁)⁻¹ * (g * h₂), hmem⟩
    have hx1 : x ≠ 1 := fun h => hne1 (congrArg Subtype.val h)
    have hdvd : orderOf x ∣ 2 := hcard ▸ _root_.orderOf_dvd_natCard x
    have hpos : 0 < orderOf x := orderOf_pos x
    have hx_ne1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
    have hx2 : orderOf x = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h | h
      · exact absurd h hx_ne1
      · exact h
    simpa [x, Subgroup.orderOf_coe] using hx2
  · intro hord
    let h : G := u⁻¹ * v
    refine ⟨u, Subgroup.zpowers h, ?_, ?_⟩
    · rw [Nat.card_zpowers]; exact hord
    · ext x
      change x ∈ ({u, v} : Set G) ↔ ∃ h₁ ∈ Subgroup.zpowers h, x = u * h₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (hx | hx)
        · exact ⟨1, Subgroup.one_mem _, by rw [hx, mul_one]⟩
        · exact ⟨h, Subgroup.mem_zpowers h, by rw [hx]; simp [h]⟩
      · rintro ⟨y, hy, rfl⟩
        rw [Subgroup.mem_zpowers_iff_of_orderOf_eq_two hord] at hy
        rcases hy with rfl | rfl
        · left; exact mul_one u
        · right; simp

/-! ### Order-2 Elements and Cosets in Dihedral Groups (Lemma 17 and Remark 18) -/

theorem dihedralGroup_orderOf_eq_two_iff_odd {r : ℕ} (hr : Odd r) (h : DihedralGroup r) :
    orderOf h = 2 ↔ ∃ l : ZMod r, h = DihedralGroup.sr l := by
  have : NeZero r := ⟨(Odd.pos hr).ne'⟩
  constructor
  · intro hord
    rcases h with i | l
    · exfalso
      have hsq : DihedralGroup.r i ^ 2 = 1 := by
        rw [← hord]; exact pow_orderOf_eq_one _
      have h2i : (2 : ZMod r) * i = 0 := by
        rw [sq, DihedralGroup.r_mul_r, DihedralGroup.one_def, DihedralGroup.r.injEq] at hsq
        simpa [two_mul] using hsq
      have hr_dvd : r ∣ 2 * i.val := by
        have hval := congrArg ZMod.val h2i
        rw [ZMod.val_mul, ZMod.val_zero] at hval
        have h2v : (2 : ZMod r).val = 2 % r := ZMod.val_natCast (n := r) 2
        rw [h2v, Nat.mod_mul_mod] at hval
        exact Nat.dvd_of_mod_eq_zero (by simpa using hval)
      have hcop : Nat.Coprime r 2 := hr.coprime_two_right
      have hdiv : r ∣ i.val := hcop.dvd_of_dvd_mul_left hr_dvd
      have hilt : i.val < r := ZMod.val_lt i
      have hiz : i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv hilt
      have hi0 : i = 0 := by rw [← ZMod.natCast_zmod_val i, hiz, Nat.cast_zero]
      rw [hi0, DihedralGroup.r_zero, orderOf_one] at hord
      omega
    · exact ⟨l, rfl⟩
  · rintro ⟨l, rfl⟩
    exact DihedralGroup.orderOf_sr l

/-- **Remark 18**: For odd `r ≥ 1`, the cosets of order-2 subgroups of `DihedralGroup r` are
precisely the edges `{r k, sr l}` of `K_{r, r}`. -/
theorem remark18_dihedral_odd_orderTwoCosets {r : ℕ} (hr : Odd r) {u v : DihedralGroup r}
    (hne : u ≠ v) :
    IsOrderTwoCoset ({u, v} : Set (DihedralGroup r)) ↔
      ∃ k l : ZMod r, (u = DihedralGroup.r k ∧ v = DihedralGroup.sr l) ∨
        (u = DihedralGroup.sr l ∧ v = DihedralGroup.r k) := by
  rw [isOrderTwoCoset_pair_iff hne, dihedralGroup_orderOf_eq_two_iff_odd hr]
  constructor
  · rintro ⟨i, hi⟩
    have hv : v = u * DihedralGroup.sr i := by rw [← hi]; group
    rcases u with k | l
    · exact ⟨k, i - k, Or.inl ⟨rfl, by rw [hv, DihedralGroup.r_mul_sr]⟩⟩
    · exact ⟨i - l, l, Or.inr ⟨rfl, by rw [hv, DihedralGroup.sr_mul_sr]⟩⟩
  · rintro ⟨k, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨l + k, by simp [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, sub_neg_eq_add]⟩
    · exact ⟨l + k, by simp [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r]⟩

theorem dihedralGroup_orderOf_eq_two_iff_even {m : ℕ} (hm : 0 < m)
    (h : DihedralGroup (2 * m)) :
    orderOf h = 2 ↔
      h = DihedralGroup.r (m : ZMod (2 * m)) ∨ ∃ l : ZMod (2 * m), h = DihedralGroup.sr l := by
  have : NeZero (2 * m) := ⟨by omega⟩
  constructor
  · intro hord
    rcases h with i | l
    · left
      have hsq : DihedralGroup.r i ^ 2 = 1 := by
        simp [← hord]
      have h2i : (2 : ZMod (2 * m)) * i = 0 := by
        rw [sq, DihedralGroup.r_mul_r, DihedralGroup.one_def, DihedralGroup.r.injEq] at hsq
        simpa [two_mul] using hsq
      have hmod : (2 * i.val) % (2 * m) = 0 := by
        have hv := congrArg ZMod.val h2i
        rw [ZMod.val_zero, ZMod.val_mul] at hv
        have h2v : (2 : ZMod (2 * m)).val = 2 % (2 * m) := ZMod.val_natCast (n := 2 * m) 2
        rwa [h2v, Nat.mod_mul_mod] at hv
      have hdvd : 2 * m ∣ 2 * i.val := Nat.dvd_of_mod_eq_zero hmod
      have hmdvd : m ∣ i.val := Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd
      obtain ⟨q, hq⟩ := hmdvd
      have hilt : i.val < 2 * m := ZMod.val_lt i
      have hq_lt : q < 2 := by
        by_contra hge
        have : 2 ≤ q := by omega
        have : m * 2 ≤ m * q := Nat.mul_le_mul_left m this
        omega
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · exfalso
        have hiz : i = 0 := by rw [← ZMod.natCast_zmod_val i, hq, mul_zero, Nat.cast_zero]
        rw [hiz, DihedralGroup.r_zero, orderOf_one] at hord
        omega
      · rw [← ZMod.natCast_zmod_val i, hq, mul_one]
    · right; exact ⟨l, rfl⟩
  · rintro (rfl | ⟨l, rfl⟩)
    · apply orderOf_eq_prime
      · rw [sq, DihedralGroup.r_mul_r, ← Nat.cast_add, ← two_mul, ZMod.natCast_self,
          DihedralGroup.r_zero]
      · intro h1
        rw [DihedralGroup.one_def, DihedralGroup.r.injEq] at h1
        have hval := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
        omega
    · exact DihedralGroup.orderOf_sr l

/-- **Lemma 17 (with `0 < m` guard)**: For `m > 0`, the pair `{u, v}` (`u ≠ v`) is a coset
of an order-2 subgroup of `DihedralGroup (2 * m)` iff either `v = u * r m` (a rotation-by-180°
matching edge) or one of `u, v` is a rotation and the other is a reflection. -/
theorem lemma17_dihedral_orderTwoCosets_pair {m : ℕ} (hm : 0 < m)
    {u v : DihedralGroup (2 * m)} (hne : u ≠ v) :
    IsOrderTwoCoset ({u, v} : Set (DihedralGroup (2 * m))) ↔
      v = u * DihedralGroup.r (m : ZMod (2 * m)) ∨
        ∃ k l : ZMod (2 * m), (u = DihedralGroup.r k ∧ v = DihedralGroup.sr l) ∨
          (u = DihedralGroup.sr l ∧ v = DihedralGroup.r k) := by
  rw [isOrderTwoCoset_pair_iff hne, dihedralGroup_orderOf_eq_two_iff_even hm]
  constructor
  · rintro (heq | ⟨i, hi⟩)
    · left; rw [← heq]; group
    · right
      have hv : v = u * DihedralGroup.sr i := by rw [← hi]; group
      rcases u with k | l
      · exact ⟨k, i - k, Or.inl ⟨rfl, by rw [hv, DihedralGroup.r_mul_sr]⟩⟩
      · exact ⟨i - l, l, Or.inr ⟨rfl, by rw [hv, DihedralGroup.sr_mul_sr]⟩⟩
  · rintro (rfl | ⟨k, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · left; group
    · right; exact ⟨l + k, by simp [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, sub_neg_eq_add]⟩
    · right; exact ⟨l + k, by simp [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r]⟩

/-- Set-level statement of **Lemma 17** (`0 < m`): the set of nontrivial cosets of order-2
subgroups of `DihedralGroup (2 * m)` equals `{ {d^k, s d^l} } ∪ { {a, a d^m} }`. -/
theorem lemma17_dihedral_orderTwoCosets {m : ℕ} (hm : 0 < m) :
    {S : Set (DihedralGroup (2 * m)) | S.Nontrivial ∧ IsOrderTwoCoset S} =
      {S | ∃ k l : ZMod (2 * m), S = ({DihedralGroup.r k, DihedralGroup.sr l} : Set _)} ∪
      {S | ∃ a : DihedralGroup (2 * m),
        S = ({a, a * DihedralGroup.r (m : ZMod (2 * m))} : Set _)} := by
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨u, hu, v, hv, huv⟩, hcos⟩
    have hcos_save := hcos
    obtain ⟨g, H, hcard, hS⟩ := hcos
    have hsub : S = ({u, v} : Set (DihedralGroup (2 * m))) := by
      ext x
      have hx_imp (hx : x ∈ S) : x = u ∨ x = v := by
        rw [hS] at hu hv hx
        obtain ⟨h₁, hh₁, rfl⟩ := hu
        obtain ⟨h₂, hh₂, rfl⟩ := hv
        obtain ⟨h₃, hh₃, rfl⟩ := hx
        classical
        have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
        let _ : Fintype H := Fintype.ofFinite H
        have hne12 : (⟨h₁, hh₁⟩ : H) ≠ ⟨h₂, hh₂⟩ := fun h =>
          huv (congrArg (fun z : H => g * z.1) h)
        have hall : (⟨h₃, hh₃⟩ : H) = ⟨h₁, hh₁⟩ ∨ (⟨h₃, hh₃⟩ : H) = ⟨h₂, hh₂⟩ := by
          by_contra hneither
          push Not at hneither
          have hv12 : h₁ ≠ h₂ := fun h => hne12 (Subtype.ext h)
          have hv13 : h₁ ≠ h₃ := fun h => hneither.1 (Subtype.ext h.symm)
          have hv23 : h₂ ≠ h₃ := fun h => hneither.2 (Subtype.ext h.symm)
          have hfin : ({⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩, ⟨h₃, hh₃⟩} : Finset H).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hv23]
            · simp [hv12, hv13]
          have hle : ({⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩, ⟨h₃, hh₃⟩} : Finset H).card ≤ Fintype.card H :=
            Finset.card_le_univ _
          have hc : Fintype.card H = 2 := by rw [← Nat.card_eq_fintype_card, hcard]
          omega
        rcases hall with h | h
        · left; exact congrArg (fun z : H => g * z.1) h
        · right; exact congrArg (fun z : H => g * z.1) h
      constructor
      · intro hx; simpa using hx_imp hx
      · intro hx; rcases hx with rfl | rfl <;> assumption
    have hcos2 : IsOrderTwoCoset ({u, v} : Set (DihedralGroup (2 * m))) := hsub ▸ hcos_save
    rw [hsub]
    rcases (lemma17_dihedral_orderTwoCosets_pair hm huv).1 hcos2 with
        rfl | ⟨k, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · right; exact ⟨u, rfl⟩
    · left; exact ⟨k, l, rfl⟩
    · left; exact ⟨k, l, Set.pair_comm _ _⟩
  · rintro (⟨k, l, rfl⟩ | ⟨a, rfl⟩)
    · have hne : DihedralGroup.r k ≠ DihedralGroup.sr l := fun h => by cases h
      refine ⟨⟨_, by simp, _, by simp, hne⟩,
        (lemma17_dihedral_orderTwoCosets_pair hm hne).2
          (Or.inr ⟨k, l, Or.inl ⟨rfl, rfl⟩⟩)⟩
    · have : NeZero (2 * m) := ⟨by omega⟩
      have hm0 : DihedralGroup.r (m : ZMod (2 * m)) ≠ 1 := fun h1 => by
        rw [DihedralGroup.one_def, DihedralGroup.r.injEq] at h1
        have hval := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have hne : a ≠ a * DihedralGroup.r (m : ZMod (2 * m)) := fun h =>
        hm0 (by simpa using h.symm)
      refine ⟨⟨_, by simp, _, by simp, hne⟩,
        (lemma17_dihedral_orderTwoCosets_pair hm hne).2 (Or.inl rfl)⟩

/-! ### Sylow Classification of Groups of Order `4 * p` (`p ≥ 5` prime) -/

private lemma zmod_sq_eq_one_cases {p : ℕ} (hp : Nat.Prime p) {k : ℕ}
    (hk : (k : ZMod p) ^ 2 = 1) : (k : ZMod p) = 1 ∨ (k : ZMod p) = -1 := by
  have hzero : ((((k : ℤ) - 1) * ((k : ℤ) + 1) : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination hk
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
  have hnat : p ∣ ((k : ℤ) - 1).natAbs * ((k : ℤ) + 1).natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natCast_dvd.1 hzero
  rcases hp.dvd_mul.1 hnat with h1 | h2
  · left
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (Int.natCast_dvd.2 h1)
    push_cast at hz
    exact sub_eq_zero.1 hz
  · right
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (Int.natCast_dvd.2 h2)
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz

private lemma pow_eq_self_or_inv_of_conj_sq {G : Type*} [Group G] {p : ℕ} (hp : Nat.Prime p)
    {d s : G} (hd : orderOf d = p) (hs2 : s * s = 1)
    (hconj : s * d * s⁻¹ ∈ Subgroup.zpowers d) :
    s * d * s⁻¹ = d ∨ s * d * s⁻¹ = d⁻¹ := by
  obtain ⟨k_int, hk_eq⟩ := Subgroup.mem_zpowers_iff.1 hconj
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨k, hk_mod⟩ : ∃ k : ℕ, (k : ZMod p) = (k_int : ZMod p) :=
    ⟨(k_int : ZMod p).val, by simp⟩
  have hk_pow : s * d * s⁻¹ = d ^ k := by
    rw [← hk_eq, ← zpow_natCast d k, zpow_eq_zpow_iff_modEq, hd]
    rw [← ZMod.intCast_eq_intCast_iff, ← hk_mod]
    simp
  have hconj2 : s * (s * d * s⁻¹) * s⁻¹ = d := by
    have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
    rw [hsi]
    calc s * (s * d * s) * s = (s * s) * d * (s * s) := by group
      _ = d := by rw [hs2, one_mul, mul_one]
  have hpow2 : d ^ (k ^ 2) = d := by
    calc d ^ (k ^ 2) = d ^ (k * k) := by rw [sq]
      _ = (d ^ k) ^ k := pow_mul d k k
      _ = (s * d * s⁻¹) ^ k := by rw [hk_pow]
      _ = s * (d ^ k) * s⁻¹ := by rw [conj_pow]
      _ = s * (s * d * s⁻¹) * s⁻¹ := by rw [← hk_pow]
      _ = d := hconj2
  have hz : (k : ZMod p) ^ 2 = 1 := by
    have h1 : d ^ (k ^ 2) = d ^ 1 := by simpa using hpow2
    rw [pow_eq_pow_iff_modEq, hd] at h1
    have h2 := ZMod.natCast_eq_natCast_iff (k ^ 2) 1 p |>.2 h1
    simpa using h2
  rcases zmod_sq_eq_one_cases hp hz with hc | hc
  · left
    rw [hk_pow]
    have h1 : d ^ k = d ^ 1 := by
      rw [pow_eq_pow_iff_modEq, hd, ← ZMod.natCast_eq_natCast_iff]
      simpa using hc
    simpa using h1
  · right
    rw [hk_pow, ← zpow_natCast d k, ← zpow_neg_one d, zpow_eq_zpow_iff_modEq, hd,
      ← ZMod.intCast_eq_intCast_iff]
    simpa using hc

/-- Classification of order-2 elements in a finite group `G` of order `4 * p` (`p ≥ 5` prime):
either `G` has at most 3 elements of order 2, or every order-2 element lies in a subgroup
`K ≤ G` isomorphic to `DihedralGroup p` (`Odd p`), or `G` itself is isomorphic to
`DihedralGroup (2 * p)`. -/
theorem order_four_mul_prime_classification (G : Type*) [Group G] [Fintype G]
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hcard : Nat.card G = 4 * p) :
    ((Finset.univ.filter fun h : G => orderOf h = 2).card ≤ 3) ∨
    (∃ (K : Subgroup G) (q : G), Nonempty (DihedralGroup p ≃* K) ∧
      (∀ h : G, orderOf h = 2 → h ∈ K) ∧ (∀ x : G, x ∈ K ∨ q⁻¹ * x ∈ K)) ∨
    Nonempty (DihedralGroup (2 * p) ≃* G) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp_odd : Odd p := (hp.eq_two_or_odd'.resolve_left (by omega))
  have h4ndvd : ¬ p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h2ndvd : ¬ 2 ∣ p := by
    intro h2
    have h2eq := (Nat.dvd_prime hp).1 h2
    omega
  let P : Sylow p G := default
  have hcardP : Nat.card P = p := by
    rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul (by omega) hp.ne_zero,
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h4ndvd,
      hp.factorization_self, zero_add, pow_one]
  have hidxP : P.index = 4 := by
    have hmul : Nat.card (P : Subgroup G) * (P : Subgroup G).index = Nat.card G :=
      (P : Subgroup G).card_mul_index
    rw [hcardP, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [mul_comm] using hmul)
  have hnsyl : Nat.card (Sylow p G) = 1 := by
    have hdvd : Nat.card (Sylow p G) ∣ 4 := hidxP ▸ P.card_dvd_index
    have hmod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
    have hpos : 0 < Nat.card (Sylow p G) := Nat.card_pos
    have hle : Nat.card (Sylow p G) ≤ 4 := Nat.le_of_dvd (by omega) hdvd
    have hp_dvd : p ∣ Nat.card (Sylow p G) - 1 := by
      have := hmod.symm
      exact (Nat.modEq_iff_dvd' hpos).1 this
    have hlt : Nat.card (Sylow p G) - 1 < p := by omega
    have hz : Nat.card (Sylow p G) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hp_dvd hlt
    omega
  have : Subsingleton (Sylow p G) := Nat.card_eq_one_iff_unique.1 hnsyl |>.1
  have hP_normal : P.Normal := P.normal_of_subsingleton
  have hP_cyc : IsCyclic P := isCyclic_of_prime_card hcardP
  obtain ⟨d₀, hd₀_gen⟩ := IsCyclic.exists_generator (α := P)
  let d : G := d₀.1
  have hd_mem : d ∈ (P : Subgroup G) := d₀.2
  have hd_gen : (P : Subgroup G) = Subgroup.zpowers d := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hd₀_gen ⟨x, hx⟩)
      exact Subgroup.mem_zpowers_iff.2 ⟨k, congrArg Subtype.val hk⟩
    · intro hx
      exact (Subgroup.zpowers_le.2 hd_mem) hx
  have hd_ord : orderOf d = p := by
    have hsub : orderOf d₀ = p := by
      calc orderOf d₀ = Nat.card P := orderOf_eq_card_of_forall_mem_zpowers hd₀_gen
        _ = p := hcardP
    simpa [d] using hsub
  let Q : Sylow 2 G := default
  have hcardQ : Nat.card Q = 4 := by
    rw [Q.card_eq_multiplicity, hcard, Nat.factorization_mul (by omega) hp.ne_zero,
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h2ndvd, add_zero,
      show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same]
  have hPQ_disj : Disjoint (P : Subgroup G) (Q : Subgroup G) :=
    (IsPGroup.disjoint_of_ne 2 p (by omega) _ _ Q.isPGroup P.isPGroup).symm
  have hPQ_top : (P : Subgroup G) ⊔ (Q : Subgroup G) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    have hdiv1 : p ∣ Nat.card ((P : Subgroup G) ⊔ (Q : Subgroup G) : Subgroup G) :=
      calc p = Nat.card (P : Subgroup G) := hcardP.symm
        _ ∣ Nat.card ((P : Subgroup G) ⊔ (Q : Subgroup G) : Subgroup G) :=
          Subgroup.card_dvd_of_le (le_sup_left : (P : Subgroup G) ≤ _)
    have hdiv2 : 4 ∣ Nat.card ((P : Subgroup G) ⊔ (Q : Subgroup G) : Subgroup G) :=
      calc 4 = Nat.card (Q : Subgroup G) := hcardQ.symm
        _ ∣ Nat.card ((P : Subgroup G) ⊔ (Q : Subgroup G) : Subgroup G) :=
          Subgroup.card_dvd_of_le (le_sup_right : (Q : Subgroup G) ≤ _)
    have hcop : Nat.Coprime p 4 := hp.coprime_iff_not_dvd.2 h4ndvd
    have hdiv4p : 4 * p ∣ Nat.card ((P : Subgroup G) ⊔ (Q : Subgroup G) : Subgroup G) := by
      rw [mul_comm]
      exact hcop.mul_dvd_of_dvd_of_dvd hdiv1 hdiv2
    have hle : Nat.card ((P : Subgroup G) ⊔ (Q : Subgroup G) : Subgroup G) ≤ Nat.card G :=
      Subgroup.card_le_card_group _
    have hge : Nat.card G ≤ Nat.card ((P : Subgroup G) ⊔ (Q : Subgroup G) : Subgroup G) := by
      rw [hcard]
      exact Nat.le_of_dvd Nat.card_pos hdiv4p
    exact le_antisymm hle hge
  let π : G →* G ⧸ (P : Subgroup G) := QuotientGroup.mk' (P : Subgroup G)
  have hπ_Q : Subgroup.map π (Q : Subgroup G) = ⊤ := by
    have htop := Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective _)
    rw [← hPQ_top, Subgroup.map_sup] at htop
    have hker : Subgroup.map π (P : Subgroup G) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      exact (QuotientGroup.eq_one_iff _).2 hx
    rwa [hker, bot_sup_eq] at htop
  by_cases hcyc : ∃ q ∈ (Q : Subgroup G), orderOf q = 4
  · obtain ⟨q, hqQ, hqord⟩ := hcyc
    have hQ_eq : (Q : Subgroup G) = Subgroup.zpowers q := by
      refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hqQ) ?_).symm
      rw [Nat.card_zpowers, hqord, hcardQ]
    let s : G := q ^ 2
    have hs2 : s * s = 1 := by
      have h4 : q ^ 4 = 1 := hqord ▸ pow_orderOf_eq_one q
      calc s * s = q ^ 2 * q ^ 2 := rfl
        _ = q ^ 4 := by group
        _ = 1 := h4
    have hs1 : s ≠ 1 := fun h => by
      have hdvd : 4 ∣ 2 := hqord ▸ orderOf_dvd_of_pow_eq_one h
      omega
    have hsQ : s ∈ (Q : Subgroup G) := Q.1.pow_mem hqQ 2
    let K : Subgroup G := (P : Subgroup G) ⊔ Subgroup.zpowers s
    have hcos_K : ∀ h : G, h * h = 1 → h ∈ K := fun h hh => by
      have hπh_mem : π h ∈ Subgroup.map π (Q : Subgroup G) := hπ_Q ▸ Subgroup.mem_top _
      obtain ⟨y, hyQ, hπy⟩ := hπh_mem
      have hy2P : y ^ 2 ∈ (P : Subgroup G) := by
        have h1 : π (y ^ 2) = 1 := by rw [map_pow, hπy, ← map_pow, sq, hh, map_one]
        rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
      have hy2Q : y ^ 2 ∈ (Q : Subgroup G) := Q.1.pow_mem hyQ 2
      have hy2_bot : y ^ 2 ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) := ⟨hy2P, hy2Q⟩
      rw [hPQ_disj.eq_bot, Subgroup.mem_bot] at hy2_bot
      rw [hQ_eq] at hyQ
      change y ∈ Subgroup.zpowers q at hyQ
      rw [Subgroup.mem_zpowers_iff] at hyQ
      obtain ⟨k, hk⟩ := hyQ
      have hq2k : q ^ (2 * k) = 1 := by
        calc q ^ (2 * k) = (q ^ k) ^ (2 : ℕ) := by
              rw [show (2 * k : ℤ) = k * (2 : ℕ) by ring, zpow_mul, zpow_natCast]
          _ = y ^ 2 := by rw [hk]
          _ = 1 := hy2_bot
      have hdvd4 : (4 : ℤ) ∣ 2 * k := by
        have := orderOf_dvd_iff_zpow_eq_one.2 hq2k
        rwa [hqord] at this
      have hk_even : (2 : ℤ) ∣ k := by omega
      obtain ⟨j, rfl⟩ := hk_even
      have hy_K : y ∈ K := Subgroup.mem_sup_right (Subgroup.mem_zpowers_iff.2 ⟨j, by
        rw [← hk]; simp only [s]; group⟩)
      have hhyP : h * y⁻¹ ∈ K := Subgroup.mem_sup_left (by
        have h1 : π (h * y⁻¹) = 1 := by rw [map_mul, map_inv, hπy, mul_inv_cancel]
        rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1)
      have heq : h = (h * y⁻¹) * y := by group
      rw [heq]
      exact K.mul_mem hhyP hy_K
    have hconj : s * d * s⁻¹ ∈ Subgroup.zpowers d := by
      rw [← hd_gen]
      exact hP_normal.conj_mem d hd_mem s
    rcases pow_eq_self_or_inv_of_conj_sq hp hd_ord hs2 hconj with hcomm | hinv
    · left
      have hsub : (Finset.univ.filter fun h : G => orderOf h = 2) ⊆ {s} := by
        intro h hh
        rw [Finset.mem_filter] at hh
        have hsq : h * h = 1 := by rw [← sq, ← hh.2, pow_orderOf_eq_one]
        have hh1 : h ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hh; omega
        have hπh_mem : π h ∈ Subgroup.map π (Q : Subgroup G) := hπ_Q ▸ Subgroup.mem_top _
        obtain ⟨y, hyQ, hπy⟩ := hπh_mem
        have hy2P : y ^ 2 ∈ (P : Subgroup G) := by
          have h1 : π (y ^ 2) = 1 := by rw [map_pow, hπy, ← map_pow, sq, hsq, map_one]
          rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
        have hy2_bot : y ^ 2 ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) :=
          ⟨hy2P, Q.1.pow_mem hyQ 2⟩
        rw [hPQ_disj.eq_bot, Subgroup.mem_bot] at hy2_bot
        rw [hQ_eq] at hyQ
        change y ∈ Subgroup.zpowers q at hyQ
        rw [Subgroup.mem_zpowers_iff] at hyQ
        obtain ⟨k, hk⟩ := hyQ
        have hq2k : q ^ (2 * k) = 1 := by
          calc q ^ (2 * k) = (q ^ k) ^ (2 : ℕ) := by
                rw [show (2 * k : ℤ) = k * (2 : ℕ) by ring, zpow_mul, zpow_natCast]
            _ = y ^ 2 := by rw [hk]
            _ = 1 := hy2_bot
        have hdvd4 : (4 : ℤ) ∣ 2 * k := by
          have := orderOf_dvd_iff_zpow_eq_one.2 hq2k
          rwa [hqord] at this
        obtain ⟨j, rfl⟩ := (by omega : (2 : ℤ) ∣ k)
        have hy_z : y ∈ Subgroup.zpowers s := Subgroup.mem_zpowers_iff.2 ⟨j, by
          rw [← hk]; simp only [s]; group⟩
        have hs_ord : orderOf s = 2 := orderOf_eq_prime (by rw [sq]; exact hs2) hs1
        have hy_cases : y = 1 ∨ y = s := by
          rwa [Subgroup.mem_zpowers_iff_of_orderOf_eq_two hs_ord] at hy_z
        have hcomm_sd : Commute s d := by
          simp only [Commute, SemiconjBy]
          calc s * d = (s * d * s⁻¹) * s := by group
            _ = d * s := by rw [hcomm]
        have hxy_comm : Commute (h * y⁻¹) y := by
          have hPxy : h * y⁻¹ ∈ Subgroup.zpowers d := by
            rw [← hd_gen]
            have h1 : π (h * y⁻¹) = 1 := by rw [map_mul, map_inv, hπy, mul_inv_cancel]
            rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
          obtain ⟨k1, hk1⟩ := Subgroup.mem_zpowers_iff.1 hPxy
          obtain ⟨k2, hk2⟩ := Subgroup.mem_zpowers_iff.1 hy_z
          rw [← hk1, ← hk2]
          exact (hcomm_sd.symm.zpow_left k1).zpow_right k2
        have hxP : h * y⁻¹ ∈ (P : Subgroup G) := by
          have h1 : π (h * y⁻¹) = 1 := by rw [map_mul, map_inv, hπy, mul_inv_cancel]
          rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
        have hx2 : (h * y⁻¹) ^ 2 = 1 := by
          have hmul : ((h * y⁻¹) * y) ^ 2 = (h * y⁻¹) ^ 2 * y ^ 2 := hxy_comm.mul_pow 2
          have hh_eq : (h * y⁻¹) * y = h := by group
          rw [hh_eq, sq, hsq, hy2_bot, mul_one] at hmul
          exact hmul.symm
        have hx1 : h * y⁻¹ = 1 := by
          have hx_ord_dvd_2 : orderOf (h * y⁻¹) ∣ 2 := orderOf_dvd_of_pow_eq_one hx2
          have : Finite P := Nat.finite_of_card_ne_zero (by rw [hcardP]; omega)
          have hx_ord_dvd_p : orderOf (h * y⁻¹) ∣ p := by
            have := orderOf_dvd_natCard (⟨h * y⁻¹, hxP⟩ : (P : Subgroup G))
            rw [hcardP] at this
            simpa [Subgroup.orderOf_coe] using this
          have hcop : Nat.Coprime 2 p := hp_odd.coprime_two_left
          exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hcop hx_ord_dvd_2 hx_ord_dvd_p)
        rcases hy_cases with rfl | rfl
        · exfalso; exact hh1 (by simpa using hx1)
        · simp [mul_inv_eq_one.1 hx1]
      exact (Finset.card_le_card hsub).trans (by simp)
    · right; left
      let t : G := s * d
      have ht2 : t * t = 1 := by
        have hsd : s * d * s⁻¹ = d⁻¹ := hinv
        have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
        rw [hsi] at hsd
        calc t * t = (s * d * s) * d := by simp only [t]; group
          _ = d⁻¹ * d := by rw [hsd]
          _ = 1 := inv_mul_cancel d
      have ht1 : t ≠ 1 := fun h => by
        have hd_eq : d = s⁻¹ := eq_inv_of_mul_eq_one_right h
        have hsP : s ∈ (P : Subgroup G) := by
          rw [← inv_inv s, ← hd_eq]
          exact P.1.inv_mem hd_mem
        have hs_bot : s ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) := ⟨hsP, hsQ⟩
        rw [hPQ_disj.eq_bot, Subgroup.mem_bot] at hs_bot
        exact hs1 hs_bot
      have hst : s * t = d := by simp only [t]; rw [← mul_assoc, hs2, one_mul]
      have hsK_mem : s ∈ K := Subgroup.mem_sup_right (Subgroup.mem_zpowers s)
      have htK_mem : t ∈ K := K.mul_mem hsK_mem (Subgroup.mem_sup_left hd_mem)
      have hK_gen : Subgroup.closure
          ({(⟨s, hsK_mem⟩ : K), (⟨t, htK_mem⟩ : K)} : Set K) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨x, hx⟩ _
        let sK : K := ⟨s, hsK_mem⟩
        let tK : K := ⟨t, htK_mem⟩
        let cl := Subgroup.closure ({sK, tK} : Set K)
        have hs_cl : sK ∈ cl := Subgroup.subset_closure (by simp)
        have ht_cl : tK ∈ cl := Subgroup.subset_closure (by simp)
        have hd_cl : (⟨d, Subgroup.mem_sup_left hd_mem⟩ : K) ∈ cl := by
          have : (⟨d, Subgroup.mem_sup_left hd_mem⟩ : K) = sK * tK := Subtype.ext hst.symm
          rw [this]; exact cl.mul_mem hs_cl ht_cl
        have hle : K ≤ cl.map K.subtype := by
          change (P : Subgroup G) ⊔ Subgroup.zpowers s ≤ cl.map K.subtype
          refine sup_le ?_ ?_
          · rw [hd_gen, Subgroup.zpowers_le]
            exact ⟨⟨d, _⟩, hd_cl, rfl⟩
          · rw [Subgroup.zpowers_le]
            exact ⟨sK, hs_cl, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hle hx
        rwa [← (Subtype.ext hyx : y = ⟨x, hx⟩)]
      refine ⟨K, q, ⟨TauCeti.dihedralGroupMulEquiv (G := K)
        (Subtype.ext hs2) (Subtype.ext ht2) (fun h => hs1 (congrArg Subtype.val h))
        (fun h => ht1 (congrArg Subtype.val h))
        (by
          have hstK : (⟨s, hsK_mem⟩ : K) * ⟨t, htK_mem⟩ = ⟨d, Subgroup.mem_sup_left hd_mem⟩ :=
            Subtype.ext hst
          rw [hstK]
          simpa [Subgroup.orderOf_coe] using hd_ord)
        hK_gen⟩, fun h hh => hcos_K h (by rw [← sq, ← hh, pow_orderOf_eq_one]), fun x => ?_⟩
      have hπx_mem : π x ∈ Subgroup.map π (Q : Subgroup G) := hπ_Q ▸ Subgroup.mem_top _
      obtain ⟨y, hyQ, hπy⟩ := hπx_mem
      rw [hQ_eq] at hyQ
      change y ∈ Subgroup.zpowers q at hyQ
      rw [Subgroup.mem_zpowers_iff] at hyQ
      obtain ⟨k, hk⟩ := hyQ
      have hrem : k % 2 = 0 ∨ k % 2 = 1 := Int.emod_two_eq_zero_or_one k
      have hk_split : ∃ j : ℤ, k = 2 * j ∨ k = 2 * j + 1 := by
        rcases hrem with h | h
        · exact ⟨k / 2, Or.inl (by omega)⟩
        · exact ⟨k / 2, Or.inr (by omega)⟩
      obtain ⟨j, rfl | rfl⟩ := hk_split
      · left
        have hyK : y ∈ K := Subgroup.mem_sup_right (Subgroup.mem_zpowers_iff.2 ⟨j, by
          rw [← hk]; simp only [s]; group⟩)
        have hxK : x * y⁻¹ ∈ K := Subgroup.mem_sup_left (by
          have h1 : π (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hπy, mul_inv_cancel]
          rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1)
        have heq : x = (x * y⁻¹) * y := by group
        rw [heq]; exact K.mul_mem hxK hyK
      · right
        have hy_eq : q⁻¹ * y = s ^ j := by
          rw [← hk]; simp only [s]; group
        have hqyxK : q⁻¹ * y ∈ K := by
          rw [hy_eq]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers_iff.2 ⟨j, rfl⟩)
        have hxy_P : (q⁻¹ * x) * (q⁻¹ * y)⁻¹ ∈ (P : Subgroup G) := by
          have : (q⁻¹ * x) * (q⁻¹ * y)⁻¹ = q⁻¹ * (x * y⁻¹) * q := by group
          rw [this]
          simpa using hP_normal.conj_mem _ (by
            have h1 : π (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hπy, mul_inv_cancel]
            rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1) q⁻¹
        have heq : q⁻¹ * x = ((q⁻¹ * x) * (q⁻¹ * y)⁻¹) * (q⁻¹ * y) := by group
        rw [heq]
        exact K.mul_mem (Subgroup.mem_sup_left hxy_P) hqyxK
  · push Not at hcyc
    have hQ_sq : ∀ q ∈ (Q : Subgroup G), q * q = 1 := fun q hq => by
      have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcardQ]; omega)
      have hdvd : orderOf (⟨q, hq⟩ : (Q : Subgroup G)) ∣ 4 := by
        rw [← hcardQ]
        exact orderOf_dvd_natCard (⟨q, hq⟩ : (Q : Subgroup G))
      have hcoe : orderOf q = orderOf (⟨q, hq⟩ : (Q : Subgroup G)) :=
        Subgroup.orderOf_coe (⟨q, hq⟩ : (Q : Subgroup G))
      have hord_dvd : orderOf q ∣ 4 := hcoe.symm ▸ hdvd
      have hpos : 0 < orderOf q := orderOf_pos q
      have hne4 : orderOf q ≠ 4 := hcyc q hq
      have hle4 : orderOf q ≤ 4 := Nat.le_of_dvd (by omega) hord_dvd
      have h2 : orderOf q ∣ 2 := by
        rcases (show orderOf q = 1 ∨ orderOf q = 2 ∨ orderOf q = 3 ∨ orderOf q = 4 by omega) with
          h | h | h | h
        · rw [h]; exact one_dvd 2
        · rw [h]
        · rw [h] at hord_dvd; omega
        · exact absurd h hne4
      simpa [sq] using orderOf_dvd_iff_pow_eq_one.1 h2
    have hQ_inv (q : G) (hq : q ∈ (Q : Subgroup G)) : q⁻¹ = q :=
      inv_eq_of_mul_eq_one_right (hQ_sq q hq)
    have hQ_comm : ∀ x y : G, x ∈ (Q : Subgroup G) → y ∈ (Q : Subgroup G) → x * y = y * x := by
      intro x y hx hy
      calc x * y = (x * y)⁻¹ := (hQ_inv (x * y) (Q.1.mul_mem hx hy)).symm
        _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
        _ = y * x := by rw [hQ_inv y hy, hQ_inv x hx]
    have hQ_conj : ∀ q ∈ (Q : Subgroup G), q * d * q⁻¹ = d ∨ q * d * q⁻¹ = d⁻¹ := fun q hq =>
      pow_eq_self_or_inv_of_conj_sq hp hd_ord (hQ_sq q hq)
        (by rw [← hd_gen]; exact hP_normal.conj_mem d hd_mem q)
    by_cases hQ_cent : ∀ q ∈ (Q : Subgroup G), q * d * q⁻¹ = d
    · left
      have hsub : (Finset.univ.filter fun h : G => orderOf h = 2) ⊆
          (Finset.univ.filter fun h : G => h ∈ (Q : Subgroup G) ∧ h ≠ 1) := by
        intro h hh
        rw [Finset.mem_filter] at hh ⊢
        refine ⟨Finset.mem_univ _, ?_, fun h1 => by rw [h1, orderOf_one] at hh; omega⟩
        have hsq : h * h = 1 := by rw [← sq, ← hh.2, pow_orderOf_eq_one]
        have hπh_mem : π h ∈ Subgroup.map π (Q : Subgroup G) := hπ_Q ▸ Subgroup.mem_top _
        obtain ⟨y, hyQ, hπy⟩ := hπh_mem
        have hxP : h * y⁻¹ ∈ (P : Subgroup G) := by
          have h1 : π (h * y⁻¹) = 1 := by rw [map_mul, map_inv, hπy, mul_inv_cancel]
          rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
        have hcomm_yd : Commute y d := by
          calc y * d = (y * d * y⁻¹) * y := by group
            _ = d * y := by rw [hQ_cent y hyQ]
        have hxy_comm : Commute (h * y⁻¹) y := by
          have hPxy : h * y⁻¹ ∈ Subgroup.zpowers d := hd_gen ▸ hxP
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hPxy
          rw [← hk]
          exact hcomm_yd.symm.zpow_left k
        have hx2 : (h * y⁻¹) ^ 2 = 1 := by
          have hmul : ((h * y⁻¹) * y) ^ 2 = (h * y⁻¹) ^ 2 * y ^ 2 := hxy_comm.mul_pow 2
          have hh_eq : (h * y⁻¹) * y = h := by group
          have hy2 : y ^ 2 = 1 := by rw [sq, hQ_sq y hyQ]
          rw [hh_eq, sq, hsq, hy2, mul_one] at hmul
          exact hmul.symm
        have hx1 : h * y⁻¹ = 1 := by
          have hx_ord_dvd_2 : orderOf (h * y⁻¹) ∣ 2 := orderOf_dvd_of_pow_eq_one hx2
          have : Finite P := Nat.finite_of_card_ne_zero (by rw [hcardP]; omega)
          have hx_ord_dvd_p : orderOf (h * y⁻¹) ∣ p := by
            have := orderOf_dvd_natCard (⟨h * y⁻¹, hxP⟩ : (P : Subgroup G))
            rw [hcardP] at this
            simpa [Subgroup.orderOf_coe] using this
          have hcop : Nat.Coprime 2 p := hp_odd.coprime_two_left
          exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hcop hx_ord_dvd_2 hx_ord_dvd_p)
        have heq_hy : h = y := mul_inv_eq_one.1 hx1
        exact heq_hy ▸ hyQ
      have hcard_Q_minus :
          (Finset.univ.filter fun h : G => h ∈ (Q : Subgroup G) ∧ h ≠ 1).card = 3 := by
        have h1 : (Finset.univ.filter fun h : G => h ∈ (Q : Subgroup G)) =
            insert (1 : G) (Finset.univ.filter fun h : G => h ∈ (Q : Subgroup G) ∧ h ≠ 1) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hx; by_cases hx1 : x = 1 <;> [exact Or.inl hx1; exact Or.inr ⟨hx, hx1⟩]
          · rintro (rfl | ⟨hx, _⟩) <;> [exact Q.1.one_mem; exact hx]
        have hnot : (1 : G) ∉ Finset.univ.filter fun h : G => h ∈ (Q : Subgroup G) ∧ h ≠ 1 := by
          simp
        have hcQ : (Finset.univ.filter fun h : G => h ∈ (Q : Subgroup G)).card = 4 := by
          have heq : (Finset.univ.filter fun h : G => h ∈ (Q : Subgroup G)).card =
              Fintype.card Q := by
            rw [Fintype.card_subtype]
          rw [heq, ← Nat.card_eq_fintype_card, hcardQ]
        rw [h1, Finset.card_insert_of_notMem hnot] at hcQ
        omega
      exact (Finset.card_le_card hsub).trans hcard_Q_minus.le
    · right; right
      push Not at hQ_cent
      obtain ⟨s, hsQ, hs_nc⟩ := hQ_cent
      have hs_inv : s * d * s⁻¹ = d⁻¹ := (hQ_conj s hsQ).resolve_left hs_nc
      have hs2 : s * s = 1 := hQ_sq s hsQ
      have hs1 : s ≠ 1 := fun h1 => by rw [h1, inv_one, one_mul, mul_one] at hs_nc; exact hs_nc rfl
      have hex_z : ∃ z ∈ (Q : Subgroup G), z ≠ 1 ∧ z ≠ s := by
        by_contra hnone
        push Not at hnone
        have hsub : (Finset.univ.filter fun q : G => q ∈ (Q : Subgroup G)) ⊆
            ({1, s} : Finset G) := by
          intro q hq
          rw [Finset.mem_filter] at hq
          by_cases h1 : q = 1
          · simp [h1]
          · simp [hnone q hq.2 h1]
        have hcQ : (Finset.univ.filter fun q : G => q ∈ (Q : Subgroup G)).card = 4 := by
          have heq : (Finset.univ.filter fun q : G => q ∈ (Q : Subgroup G)).card =
              Fintype.card Q := by
            rw [Fintype.card_subtype]
          rw [heq, ← Nat.card_eq_fintype_card, hcardQ]
        have hle2 : (Finset.univ.filter fun q : G => q ∈ (Q : Subgroup G)).card ≤ 2 :=
          (Finset.card_le_card hsub).trans (Finset.card_le_two)
        omega
      obtain ⟨w, hwQ, hw1, hws⟩ := hex_z
      have hz_ex : ∃ z ∈ (Q : Subgroup G), z ≠ 1 ∧ z * d * z⁻¹ = d := by
        rcases hQ_conj w hwQ with hw_c | hw_i
        · exact ⟨w, hwQ, hw1, hw_c⟩
        · refine ⟨s * w, Q.1.mul_mem hsQ hwQ, fun h => hws ?_, ?_⟩
          · have hsi : s⁻¹ = s := hQ_inv s hsQ
            calc w = s⁻¹ * (s * w) := by group
              _ = s * 1 := by rw [hsi, h]
              _ = s := mul_one s
          · calc (s * w) * d * (s * w)⁻¹ = s * (w * d * w⁻¹) * s⁻¹ := by group
              _ = s * d⁻¹ * s⁻¹ := by rw [hw_i]
              _ = (s * d * s⁻¹)⁻¹ := by group
              _ = (d⁻¹)⁻¹ := by rw [hs_inv]
              _ = d := inv_inv d
      obtain ⟨z, hzQ, hz1, hz_c⟩ := hz_ex
      have hz2 : z * z = 1 := hQ_sq z hzQ
      have hzd : z * d = d * z := by
        calc z * d = (z * d * z⁻¹) * z := by group
          _ = d * z := by rw [hz_c]
      have hsz : s * z = z * s := hQ_comm s z hsQ hzQ
      have hzs_ne : z ≠ s := fun h => by
        rw [h, hs_inv] at hz_c
        have hd2 : d ^ 2 = 1 := by calc d ^ 2 = d * d := sq d
          _ = d * d⁻¹ := by nth_rw 2 [← hz_c]
          _ = 1 := mul_inv_cancel d
        have hdvd : p ∣ 2 := hd_ord ▸ orderOf_dvd_of_pow_eq_one hd2
        have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
        omega
      let t : G := s * (z * d)
      have ht2 : t * t = 1 := by
        have hsi : s⁻¹ = s := hQ_inv s hsQ
        have hds : d * s = s * d⁻¹ := by
          have : s * d * s = d⁻¹ := by rwa [hsi] at hs_inv
          calc d * s = s * s * d * s := by rw [hs2, one_mul]
            _ = s * (s * d * s) := by group
            _ = s * d⁻¹ := by rw [this]
        have hzd_inv : z * d⁻¹ = d⁻¹ * z := by
          calc z * d⁻¹ = (d * z⁻¹)⁻¹ := by group
            _ = (z⁻¹ * d)⁻¹ := by rw [hQ_inv z hzQ, hzd]
            _ = d⁻¹ * z := by group
        calc t * t = s * z * (d * s) * z * d := by simp only [t]; group
          _ = s * z * (s * d⁻¹) * z * d := by rw [hds]
          _ = (s * z) * s * (d⁻¹ * z) * d := by group
          _ = (z * s) * s * (z * d⁻¹) * d := by rw [hsz, hzd_inv]
          _ = z * (s * s) * z * (d⁻¹ * d) := by group
          _ = (z * z) * (d⁻¹ * d) := by rw [hs2, mul_one]
          _ = 1 := by rw [hz2, inv_mul_cancel, mul_one]
      have ht1 : t ≠ 1 := fun h => by
        have hszd : (s * z) * d = 1 := by simpa only [t, mul_assoc] using h
        have hd_eq : d = (s * z)⁻¹ := (mul_eq_one_iff_inv_eq.1 hszd).symm
        have hdQ : d ∈ (Q : Subgroup G) := by
          rw [hd_eq]; exact Q.1.inv_mem (Q.1.mul_mem hsQ hzQ)
        have hbot : d ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) := ⟨hd_mem, hdQ⟩
        rw [hPQ_disj.eq_bot, Subgroup.mem_bot] at hbot
        rw [hbot, orderOf_one] at hd_ord
        omega
      have hst : s * t = z * d := by simp only [t]; rw [← mul_assoc, hs2, one_mul]
      have hst_ord : orderOf (s * t) = 2 * p := by
        rw [hst]
        have hz_ord : orderOf z = 2 := orderOf_eq_prime (by rw [sq]; exact hz2) hz1
        rw [← hz_ord, ← hd_ord]
        exact Commute.orderOf_mul_eq_mul_orderOf_of_coprime hzd
          (by rw [hz_ord, hd_ord]; exact hp_odd.coprime_two_left)
      have hgen : Subgroup.closure ({s, t} : Set G) = ⊤ := by
        let cl := Subgroup.closure ({s, t} : Set G)
        have hs_cl : s ∈ cl := Subgroup.subset_closure (by simp)
        have ht_cl : t ∈ cl := Subgroup.subset_closure (by simp)
        have hzd_cl : z * d ∈ cl := hst ▸ cl.mul_mem hs_cl ht_cl
        have hd2_cl : d ^ 2 ∈ cl := by
          have heq : (z * d) ^ 2 = d ^ 2 := by
            calc (z * d) ^ 2 = z ^ 2 * d ^ 2 := Commute.mul_pow hzd 2
              _ = 1 * d ^ 2 := by rw [sq, hz2]
              _ = d ^ 2 := one_mul _
          rw [← heq]
          exact cl.pow_mem hzd_cl 2
        have hd_cl : d ∈ cl := by
          obtain ⟨k, hk⟩ := hp_odd
          have hpow : d ^ (p + 1) = (d ^ 2) ^ (k + 1) := by
            rw [← pow_mul, hk]; ring_nf
          have hdp : d ^ p = 1 := hd_ord ▸ pow_orderOf_eq_one d
          have heq : d = (d ^ 2) ^ (k + 1) := by
            rw [← hpow, pow_succ, hdp, one_mul]
          rw [heq]
          exact cl.pow_mem hd2_cl (k + 1)
        have hz_cl : z ∈ cl := by
          have : z = (z * d) * d⁻¹ := by group
          rw [this]; exact cl.mul_mem hzd_cl (cl.inv_mem hd_cl)
        have hP_le : (P : Subgroup G) ≤ cl := by
          rw [hd_gen, Subgroup.zpowers_le]; exact hd_cl
        have hQ_le : (Q : Subgroup G) ≤ cl := by
          have hsub : (Finset.univ.filter fun q : G => q ∈ (Q : Subgroup G)) ⊆
              ({1, z, s, s * z} : Finset G) := by
            by_contra hnsub
            rw [Finset.not_subset] at hnsub
            obtain ⟨x, hxQ, hx_not⟩ := hnsub
            have hsz1 : s * z ≠ 1 := fun h => hzs_ne (by
              rw [← hQ_inv s hsQ]; exact eq_inv_of_mul_eq_one_right h)
            have hszz : s * z ≠ z := fun h => hs1 (by simpa using h)
            have hszs : s * z ≠ s := fun h => hz1 (by simpa using h)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
            have hnot4 : (s * z) ∉ ({x} : Finset G) := by simp [Ne.symm hx_not.2.2.2]
            have hnot3 : s ∉ ({s * z, x} : Finset G) := by
              simp [hszs.symm, Ne.symm hx_not.2.2.1]
            have hnot2 : z ∉ ({s, s * z, x} : Finset G) := by
              simp [hzs_ne, hszz.symm, Ne.symm hx_not.2.1]
            have hnot1 : (1 : G) ∉ ({z, s, s * z, x} : Finset G) := by
              simp [hz1.symm, hs1.symm, hsz1.symm, Ne.symm hx_not.1]
            have hx_card : ({1, z, s, s * z, x} : Finset G).card = 5 := by
              rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
                Finset.card_insert_of_notMem hnot3, Finset.card_insert_of_notMem hnot4,
                Finset.card_singleton]
            have hle : ({1, z, s, s * z, x} : Finset G).card ≤
                (Finset.univ.filter fun q : G => q ∈ (Q : Subgroup G)).card := by
              apply Finset.card_le_card
              intro q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rcases hq with rfl | rfl | rfl | rfl | rfl
              · exact Q.1.one_mem
              · exact hzQ
              · exact hsQ
              · exact Q.1.mul_mem hsQ hzQ
              · exact (Finset.mem_filter.1 hxQ).2
            have hcQ : (Finset.univ.filter fun q : G => q ∈ (Q : Subgroup G)).card = 4 := by
              have : (Finset.univ.filter fun q : G => q ∈ (Q : Subgroup G)).card = Fintype.card Q :=
                by rw [Fintype.card_subtype]
              rw [this, ← Nat.card_eq_fintype_card, hcardQ]
            omega
          intro q hqQ
          have hmem : q ∈ ({1, z, s, s * z} : Finset G) :=
            hsub (Finset.mem_filter.2 ⟨Finset.mem_univ q, hqQ⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · exact cl.one_mem
          · exact hz_cl
          · exact hs_cl
          · exact cl.mul_mem hs_cl hz_cl
        change cl = ⊤
        rw [eq_top_iff, ← hPQ_top]
        exact sup_le hP_le hQ_le
      exact ⟨TauCeti.dihedralGroupMulEquiv hs2 ht2 hs1 ht1 hst_ord hgen⟩

/-! ### Graph Embedding Implies `MatchingBipartite` -/

/-- If a graph `G` has a vertex of degree at least 4 (4 distinct neighbors among declared vertices),
and embeds injectively into a group `H` of order `4 * p` (`p ≥ 5` prime) sending edges to cosets
of order-2 subgroups of `H`, then `G` admits a matching-plus-bipartite edge partition. -/
theorem matchingBipartite_of_orderTwoCoset_graph {G : Graph} {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hcard : Nat.card H = 4 * p)
    (f : {v // v ∈ G.vertices} → H) (hf : Function.Injective f)
    (u₀ : {v // v ∈ G.vertices}) (v₁ v₂ v₃ v₄ : {v // v ∈ G.vertices})
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (ha1 : G.induced.Adj u₀ v₁) (ha2 : G.induced.Adj u₀ v₂)
    (ha3 : G.induced.Adj u₀ v₃) (ha4 : G.induced.Adj u₀ v₄)
    (hcos : ∀ u v : {v // v ∈ G.vertices}, G.induced.Adj u v →
      IsOrderTwoCoset ({f u, f v} : Set H)) :
    G ∈ MatchingBipartite := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have hord2 : ∀ u v : {v // v ∈ G.vertices}, G.induced.Adj u v →
      orderOf ((f u)⁻¹ * f v) = 2 := fun u v huv => by
    have hne : f u ≠ f v := fun h => G.induced.loopless.irrefl u (hf h ▸ huv)
    exact (isOrderTwoCoset_pair_iff hne).1 (hcos u v huv)
  have hdeg4 : 4 ≤ (Finset.univ.filter fun h : H => orderOf h = 2).card := by
    let e1 : H := (f u₀)⁻¹ * f v₁
    let e2 : H := (f u₀)⁻¹ * f v₂
    let e3 : H := (f u₀)⁻¹ * f v₃
    let e4 : H := (f u₀)⁻¹ * f v₄
    have hne12 : e1 ≠ e2 := fun h => h12 (hf (by simpa [e1, e2] using h))
    have hne13 : e1 ≠ e3 := fun h => h13 (hf (by simpa [e1, e3] using h))
    have hne14 : e1 ≠ e4 := fun h => h14 (hf (by simpa [e1, e4] using h))
    have hne23 : e2 ≠ e3 := fun h => h23 (hf (by simpa [e2, e3] using h))
    have hne24 : e2 ≠ e4 := fun h => h24 (hf (by simpa [e2, e4] using h))
    have hne34 : e3 ≠ e4 := fun h => h34 (hf (by simpa [e3, e4] using h))
    have hsub : ({e1, e2, e3, e4} : Finset H) ⊆
        Finset.univ.filter fun h : H => orderOf h = 2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact hord2 u₀ v₁ ha1
      · exact hord2 u₀ v₂ ha2
      · exact hord2 u₀ v₃ ha3
      · exact hord2 u₀ v₄ ha4
    have hcard4 : ({e1, e2, e3, e4} : Finset H).card = 4 := by
      repeat rw [Finset.card_insert_of_notMem]
      · simp
      · simp [hne34]
      · simp [hne23, hne24]
      · simp [hne12, hne13, hne14]
    exact hcard4 ▸ Finset.card_le_card hsub
  rw [mem_matchingBipartite_iff, hasMatchingBipartitePartition_iff_coloring]
  rcases order_four_mul_prime_classification H hp hp5 hcard with hle3 | ⟨K, q, ⟨e⟩, hK,
    hsplit⟩ | he
  · omega
  · have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
    let isRefl : DihedralGroup p → Bool
      | .r _ => false
      | .sr _ => true
    let col : ℕ → Bool := fun x =>
      if hx : x ∈ G.vertices then
        if hfx : f ⟨x, hx⟩ ∈ K then isRefl (e.symm ⟨f ⟨x, hx⟩, hfx⟩)
        else isRefl (e.symm ⟨q⁻¹ * f ⟨x, hx⟩, (hsplit _).resolve_left hfx⟩)
      else false
    refine ⟨col, fun u hu v₁ hv₁ v₂ hv₂ hadj₁ _ hc₁ _ => ?_⟩
    exfalso
    have hu1 : G.induced.Adj ⟨u, hu⟩ ⟨v₁, hv₁⟩ := hadj₁
    have h1_ord : orderOf ((f ⟨u, hu⟩)⁻¹ * f ⟨v₁, hv₁⟩) = 2 := hord2 ⟨u, hu⟩ ⟨v₁, hv₁⟩ hu1
    have h1_mem : (f ⟨u, hu⟩)⁻¹ * f ⟨v₁, hv₁⟩ ∈ K := hK _ h1_ord
    have heqv : f ⟨u, hu⟩ ∈ K ↔ f ⟨v₁, hv₁⟩ ∈ K := by
      constructor
      · intro hfu
        have : f ⟨v₁, hv₁⟩ = f ⟨u, hu⟩ * ((f ⟨u, hu⟩)⁻¹ * f ⟨v₁, hv₁⟩) := by group
        rw [this]; exact K.mul_mem hfu h1_mem
      · intro hfv
        have : f ⟨u, hu⟩ = f ⟨v₁, hv₁⟩ * ((f ⟨u, hu⟩)⁻¹ * f ⟨v₁, hv₁⟩)⁻¹ := by group
        rw [this]; exact K.mul_mem hfv (K.inv_mem h1_mem)
    have hpair_diff (a b : K) (hne : a ≠ b) (hord : orderOf (a⁻¹ * b) = 2) :
        isRefl (e.symm a) ≠ isRefl (e.symm b) := by
      have hne_d : e.symm a ≠ e.symm b := fun h => hne (e.symm.injective h)
      have hord_d : orderOf ((e.symm a)⁻¹ * e.symm b) = 2 := by
        rw [← map_inv, ← map_mul, MulEquiv.orderOf_eq]
        exact hord
      have hcos_d : IsOrderTwoCoset ({e.symm a, e.symm b} : Set (DihedralGroup p)) :=
        (isOrderTwoCoset_pair_iff hne_d).2 hord_d
      obtain ⟨k, l, ⟨ha_d, hb_d⟩ | ⟨ha_d, hb_d⟩⟩ :=
        (remark18_dihedral_odd_orderTwoCosets hp_odd hne_d).1 hcos_d
      · simp [ha_d, hb_d, isRefl]
      · simp [ha_d, hb_d, isRefl]
    have hcol_eq : col u = col v₁ := hc₁
    by_cases hfu : f ⟨u, hu⟩ ∈ K
    · have hfv : f ⟨v₁, hv₁⟩ ∈ K := heqv.1 hfu
      have hneK : (⟨f ⟨u, hu⟩, hfu⟩ : K) ≠ ⟨f ⟨v₁, hv₁⟩, hfv⟩ := fun h =>
        G.induced.loopless.irrefl ⟨u, hu⟩ (hf (congrArg Subtype.val h) ▸ hu1)
      have hordK : orderOf ((⟨f ⟨u, hu⟩, hfu⟩ : K)⁻¹ * ⟨f ⟨v₁, hv₁⟩, hfv⟩) = 2 := by
        change orderOf (⟨(f ⟨u, hu⟩)⁻¹ * f ⟨v₁, hv₁⟩, _⟩ : K) = 2
        simpa [Subgroup.orderOf_coe] using h1_ord
      have hdiff := hpair_diff ⟨f ⟨u, hu⟩, hfu⟩ ⟨f ⟨v₁, hv₁⟩, hfv⟩ hneK hordK
      simp only [col, hu, hv₁, hfu, hfv, ↓reduceDIte] at hcol_eq
      exact hdiff hcol_eq
    · have hfv : f ⟨v₁, hv₁⟩ ∉ K := fun h => hfu (heqv.2 h)
      have hqu : q⁻¹ * f ⟨u, hu⟩ ∈ K := (hsplit _).resolve_left hfu
      have hqv : q⁻¹ * f ⟨v₁, hv₁⟩ ∈ K := (hsplit _).resolve_left hfv
      have hneK : (⟨q⁻¹ * f ⟨u, hu⟩, hqu⟩ : K) ≠ ⟨q⁻¹ * f ⟨v₁, hv₁⟩, hqv⟩ := fun h => by
        have hfeq : f ⟨u, hu⟩ = f ⟨v₁, hv₁⟩ := mul_left_cancel (congrArg Subtype.val h)
        exact G.induced.loopless.irrefl ⟨u, hu⟩ (hf hfeq ▸ hu1)
      have hordK : orderOf ((⟨q⁻¹ * f ⟨u, hu⟩, hqu⟩ : K)⁻¹ * ⟨q⁻¹ * f ⟨v₁, hv₁⟩, hqv⟩) = 2 := by
        have heq_mul : (q⁻¹ * f ⟨u, hu⟩)⁻¹ * (q⁻¹ * f ⟨v₁, hv₁⟩) = (f ⟨u, hu⟩)⁻¹ * f ⟨v₁, hv₁⟩ := by
          group
        have hmulK : (⟨q⁻¹ * f ⟨u, hu⟩, hqu⟩ : K)⁻¹ * ⟨q⁻¹ * f ⟨v₁, hv₁⟩, hqv⟩ =
            ⟨(f ⟨u, hu⟩)⁻¹ * f ⟨v₁, hv₁⟩, h1_mem⟩ := Subtype.ext heq_mul
        rw [hmulK]
        simpa [Subgroup.orderOf_coe] using h1_ord
      have hdiff := hpair_diff ⟨q⁻¹ * f ⟨u, hu⟩, hqu⟩ ⟨q⁻¹ * f ⟨v₁, hv₁⟩, hqv⟩ hneK hordK
      simp only [col, hu, hv₁, hfu, hfv, ↓reduceDIte] at hcol_eq
      exact hdiff hcol_eq
  · obtain ⟨e⟩ := he
    have hp_pos : 0 < p := hp.pos
    let isRefl : DihedralGroup (2 * p) → Bool
      | .r _ => false
      | .sr _ => true
    let col : ℕ → Bool := fun x =>
      if hx : x ∈ G.vertices then isRefl (e.symm (f ⟨x, hx⟩)) else false
    refine ⟨col, fun u hu v₁ hv₁ v₂ hv₂ hadj₁ hadj₂ hc₁ hc₂ => ?_⟩
    have hpair_eq (v : {v // v ∈ G.vertices}) (hadj : G.induced.Adj ⟨u, hu⟩ v)
        (hce : col u = col v.1) :
        e.symm (f v) = e.symm (f ⟨u, hu⟩) * DihedralGroup.r (p : ZMod (2 * p)) := by
      have hne_d : e.symm (f ⟨u, hu⟩) ≠ e.symm (f v) := fun h =>
        G.induced.loopless.irrefl ⟨u, hu⟩ (hf (e.symm.injective h) ▸ hadj)
      have hord_d : orderOf ((e.symm (f ⟨u, hu⟩))⁻¹ * e.symm (f v)) = 2 := by
        rw [← map_inv, ← map_mul, MulEquiv.orderOf_eq]
        exact hord2 ⟨u, hu⟩ v hadj
      rcases (lemma17_dihedral_orderTwoCosets_pair hp_pos hne_d).1
          ((isOrderTwoCoset_pair_iff hne_d).2 hord_d) with hrot | ⟨k, l, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact hrot
      · exfalso
        have hcol_d : isRefl (e.symm (f ⟨u, hu⟩)) = isRefl (e.symm (f v)) := by
          simpa [col, hu, v.2] using hce
        simp [ha, hb, isRefl] at hcol_d
      · exfalso
        have hcol_d : isRefl (e.symm (f ⟨u, hu⟩)) = isRefl (e.symm (f v)) := by
          simpa [col, hu, v.2] using hce
        simp [ha, hb, isRefl] at hcol_d
    have h1 := hpair_eq ⟨v₁, hv₁⟩ hadj₁ hc₁
    have h2 := hpair_eq ⟨v₂, hv₂⟩ hadj₂ hc₂
    exact congrArg Subtype.val (hf (e.symm.injective (h1.trans h2.symm)))

/-! ### Polynomial-Time Bertrand Prime Finder (`p ≥ 5` prime with `n ≤ 2 * p`) -/

/-- Executable primality test for natural numbers (polynomial-time under `encUnary`). -/
@[expose] public def isPrimeNat (p : ℕ) : Bool :=
  decide (1 < p) && (List.range p).all fun d => decide (d < 2) || !(p % d == 0)

theorem isPrimeNat_eq_true_iff (p : ℕ) : isPrimeNat p = true ↔ Nat.Prime p := by
  rw [Nat.prime_def_lt]
  simp only [isPrimeNat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hp1, hall⟩
    refine ⟨hp1, fun m hm hdvd => ?_⟩
    rcases hall m hm with hlt2 | hndvd
    · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · simp at hdvd; omega
      · rfl
    · exfalso
      rw [Nat.mod_eq_zero_of_dvd hdvd] at hndvd
      simp at hndvd
  · rintro ⟨hp2, hprime⟩
    refine ⟨by omega, fun d hd => ?_⟩
    by_cases hlt : d < 2
    · exact Or.inl hlt
    · right
      rw [beq_eq_false_iff_ne]
      intro hmod
      have hd1 := hprime d hd (Nat.dvd_of_mod_eq_zero hmod)
      omega

/-- Search for a prime `p ≥ 5` satisfying `n ≤ 2 * p` using Bertrand's bound `p ≤ 2 * max 5 n`.
Runs in polynomial time under `encUnary`. -/
@[expose] public def findPrimeGe5 (n : ℕ) : ℕ :=
  ((List.range (2 * max 5 n + 1)).filter fun p =>
    decide (5 ≤ p) && decide (n ≤ 2 * p) && isPrimeNat p).getD 0 5

theorem findPrimeGe5_spec (n : ℕ) :
    let p := findPrimeGe5 n
    5 ≤ p ∧ Nat.Prime p ∧ n ≤ 2 * p := by
  let m := max 4 (n / 2)
  have hm0 : m ≠ 0 := by omega
  obtain ⟨q, hq_prime, hmq, hq2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm0
  have hq5 : 5 ≤ q := by omega
  have hnq : n ≤ 2 * q := by omega
  have hqm : q < 2 * max 5 n + 1 := by omega
  have hq_mem : q ∈ (List.range (2 * max 5 n + 1)).filter (fun p =>
      decide (5 ≤ p) && decide (n ≤ 2 * p) && isPrimeNat p) := by
    rw [List.mem_filter]
    refine ⟨List.mem_range.2 hqm, ?_⟩
    simp [hq5, hnq, (isPrimeNat_eq_true_iff q).2 hq_prime]
  have hne : ((List.range (2 * max 5 n + 1)).filter (fun p =>
      decide (5 ≤ p) && decide (n ≤ 2 * p) && isPrimeNat p)) ≠ [] :=
    List.ne_nil_of_mem hq_mem
  have hpos : 0 < ((List.range (2 * max 5 n + 1)).filter (fun p =>
      decide (5 ≤ p) && decide (n ≤ 2 * p) && isPrimeNat p)).length :=
    List.length_pos_iff_ne_nil.2 hne
  have hget : findPrimeGe5 n ∈ (List.range (2 * max 5 n + 1)).filter (fun p =>
      decide (5 ≤ p) && decide (n ≤ 2 * p) && isPrimeNat p) := by
    unfold findPrimeGe5
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    exact List.getElem_mem hpos
  rw [List.mem_filter] at hget
  simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimeNat_eq_true_iff] at hget
  exact ⟨hget.2.1.1, hget.2.2, hget.2.1.2⟩

private lemma computableInPolyTime_decide_le {γ : Type} {enc : γ ↪ List Bool}
    {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) enc encBool := by
  have heq : (fun x => decide (f x ≤ g x)) = fun x => f x - g x == 0 := by
    funext x
    cases h : (f x - g x == 0)
    · simp only [beq_eq_false_iff_ne] at h; simp [show ¬ f x ≤ g x by omega]
    · simp only [beq_iff_eq] at h; simp [show f x ≤ g x by omega]
  rw [heq]
  exact unary_beq (unary_sub' hf hg) (const 0)

private lemma computableInPolyTime_decide_lt {γ : Type} {enc : γ ↪ List Bool}
    {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => decide (f x < g x)) enc encBool :=
  computableInPolyTime_decide_le (unary_add' hf (const 1)) hg

@[fun_prop]
theorem computableInPolyTime_isPrimeNat :
    ComputableInPolyTime isPrimeNat encUnary encBool := by
  have hgt : ComputableInPolyTime (fun p : ℕ => decide (1 < p)) encUnary encBool :=
    computableInPolyTime_decide_lt (const 1) id'
  have hr : ComputableInPolyTime (fun p : ℕ => List.range p) encUnary (encList encUnary) :=
    ComputableInPolyTime.range
  have htest : ComputableInPolyTime (fun q : ℕ × ℕ =>
      decide (q.2 < 2) || !(q.1 % q.2 == 0)) (encPair encUnary encUnary) encBool := by
    have hlt2 := computableInPolyTime_decide_lt (snd encUnary encUnary) (const 2)
    have hmod : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 % q.2)
        (encPair encUnary encUnary) encUnary := unary_mod
    have hzero := unary_beq hmod (const 0)
    exact bool_or' hlt2 (bool_not.comp hzero)
  have hall := allWithInput (test := fun p d => decide (d < 2) || !(p % d == 0)) hr htest
  exact bool_and' hgt hall

@[fun_prop]
theorem computableInPolyTime_findPrimeGe5 :
    ComputableInPolyTime findPrimeGe5 encUnary encUnary := by
  have hmax : ComputableInPolyTime (fun n : ℕ => 2 * max 5 n + 1) encUnary encUnary := by
    have hm : ComputableInPolyTime (fun n : ℕ => max 5 n) encUnary encUnary :=
      unary_max.comp ((const 5).prod id')
    exact unary_add' (unary_mul' (const 2) hm) (const 1)
  have hr : ComputableInPolyTime (fun n : ℕ => List.range (2 * max 5 n + 1))
      encUnary (encList encUnary) :=
    ComputableInPolyTime.range.comp hmax
  have hpred : ComputableInPolyTime (fun q : ℕ × ℕ =>
      decide (5 ≤ q.2) && decide (q.1 ≤ 2 * q.2) && isPrimeNat q.2)
      (encPair encUnary encUnary) encBool := by
    have h5 := computableInPolyTime_decide_le (const 5) (snd encUnary encUnary)
    have h2n := computableInPolyTime_decide_le (fst encUnary encUnary)
      (unary_mul' (const 2) (snd encUnary encUnary))
    have hp := computableInPolyTime_isPrimeNat.comp (snd encUnary encUnary)
    exact bool_and' (bool_and' h5 h2n) hp
  have hfilt := filterWithInput
    (test := fun n p => decide (5 ≤ p) && decide (n ≤ 2 * p) && isPrimeNat p) hr hpred
  unfold findPrimeGe5
  exact listGetDWithInput hfilt (const 0) 5

end Papers.lipics_icalp_2026_169

