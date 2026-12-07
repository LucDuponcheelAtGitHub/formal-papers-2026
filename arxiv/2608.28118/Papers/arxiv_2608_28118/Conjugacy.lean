module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh
   Kumar, "Enumeration of certain permutation group polynomials", arXiv:2608.28118v1,
   https://arxiv.org/abs/2608.28118v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Conjugacy and Normalizer-Piece Infrastructure for Regular Subgroups

This module develops the Section 4 conjugacy and counting machinery for regular subgroups of
symmetric groups from Hasan, Kaur, and Kumar (arXiv:2608.28118), formalized in Lean with standard
Lean axioms inside `namespace Papers.«arxiv-2608.28118»`.

## Main declarations

- `canonicalBlockPerm`, `canonicalBlockPerm_apply`, `canonicalBlockPerm_pow_apply`,
  `orderOf_canonicalBlockPerm`: the canonical block-cycle permutation on `Fin (p ^ n)` composed of
  `p ^ (n - r₂)` disjoint cycles of length `p ^ r₂`.
- `conjugate_of_same_relations`: conjugacy in `Equiv.Perm (Fin (p ^ n))` of two regular
  two-generator subgroups sharing the canonical block generator `canonicalBlockPerm`, the
  commutation relation `a * b * a⁻¹ = b ^ r`, and the power overlap
  `a ^ p^(n-r₂) = b ^ p^(n-r₁)`.
- `exists_conj_eq_of_mulEquiv_of_fixedPointFree`: general conjugacy of any two isomorphic
  finite regular subgroups of `Equiv.Perm α`.
- `normalizerPiece`, `normalizer_closure_pair_eq_biUnion`, `pairwiseDisjoint_normalizerPiece`,
  `centralizer_closure_pair_eq_normalizerPiece`, `card_conjugates_eq_factorial_div_normalizer`:
  partition of the normalizer of a two-generator subgroup into conjugation-target fibers and the
  orbit-stabilizer formula for the number of conjugate subgroups in `Equiv.Perm α`.

## Source correspondence

- `LPP.tex` (Section 4):
  - `canonicalBlockPerm`, `conjugate_of_same_relations`: canonical block cycle and the conjugacy
    lemma for subgroups sharing generator relations.
  - `exists_conj_eq_of_mulEquiv_of_fixedPointFree`: general regular-subgroup conjugacy remark.
  - `normalizerPiece`, `normalizer_closure_pair_eq_biUnion`,
    `centralizer_closure_pair_eq_normalizerPiece`, `card_conjugates_eq_factorial_div_normalizer`:
    normalizer fiber decomposition and conjugate subgroup counting.
-/

@[expose] public section

namespace Papers.arxiv_2608_28118

section CanonicalBlockPerm

/-- Equivalence between `Fin (p ^ (n - r₂)) × Fin (p ^ r₂)` and `Fin (p ^ n)` when
`r₂ ≤ n`. -/
def blockEquiv (p n r₂ : ℕ) (hr₂ : r₂ ≤ n) :
    Fin (p ^ (n - r₂)) × Fin (p ^ r₂) ≃ Fin (p ^ n) :=
  finProdFinEquiv.trans <| finCongr <| by rw [← pow_add, Nat.sub_add_cancel hr₂]

/-- The canonical block-cycle permutation on `Fin (p ^ n)` consisting of `p ^ (n - r₂)` disjoint
cycles `(i * p^r₂, i * p^r₂ + 1, ..., i * p^r₂ + p^r₂ - 1)` of length `p ^ r₂`. -/
def canonicalBlockPerm (p n r₂ : ℕ) (hr₂ : r₂ ≤ n) : Equiv.Perm (Fin (p ^ n)) :=
  (blockEquiv p n r₂ hr₂).permCongr <|
    Equiv.prodCongr (Equiv.refl (Fin (p ^ (n - r₂)))) (finRotate (p ^ r₂))

/-- Arithmetic bound showing `i * p ^ r₂ + j < p ^ n` for block index `i < p ^ (n - r₂)` and
offset `j < p ^ r₂`. -/
lemma block_lt_pow {p n r₂ i j : ℕ} (hr₂ : r₂ ≤ n) (hi : i < p ^ (n - r₂))
    (hj : j < p ^ r₂) :
    i * p ^ r₂ + j < p ^ n := by
  have hpow : p ^ n = p ^ (n - r₂) * p ^ r₂ := by
    rw [← pow_add, Nat.sub_add_cancel hr₂]
  have hmul : (i + 1) * p ^ r₂ ≤ p ^ (n - r₂) * p ^ r₂ := Nat.mul_le_mul_right _ hi
  have hadd : i * p ^ r₂ + j < (i + 1) * p ^ r₂ := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_lt_add_left hj _
  exact lt_of_lt_of_le hadd (hmul.trans_eq hpow.symm)

/-- Explicit action of `canonicalBlockPerm` on `i * p ^ r₂ + j`. -/
theorem canonicalBlockPerm_apply (p n r₂ : ℕ) (hp : 0 < p) (hr₂ : r₂ ≤ n)
    {i j : ℕ} (hi : i < p ^ (n - r₂)) (hj : j < p ^ r₂) :
    (canonicalBlockPerm p n r₂ hr₂
      ⟨i * p ^ r₂ + j, block_lt_pow hr₂ hi hj⟩ : ℕ) = i * p ^ r₂ + (j + 1) % p ^ r₂ := by
  have hpr : 0 < p ^ r₂ := pow_pos hp r₂
  let x : Fin (p ^ (n - r₂)) × Fin (p ^ r₂) := (⟨i, hi⟩, ⟨j, hj⟩)
  have hx : blockEquiv p n r₂ hr₂ x = ⟨i * p ^ r₂ + j, block_lt_pow hr₂ hi hj⟩ := by
    ext
    change j + p ^ r₂ * i = i * p ^ r₂ + j
    ring
  rw [← hx]
  have heq : canonicalBlockPerm p n r₂ hr₂ (blockEquiv p n r₂ hr₂ x) =
      blockEquiv p n r₂ hr₂ (⟨i, hi⟩, finRotate (p ^ r₂) ⟨j, hj⟩) := by
    rw [canonicalBlockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  rw [heq]
  have hne : NeZero (p ^ r₂) := ⟨hpr.ne'⟩
  have hrot : (finRotate (p ^ r₂) ⟨j, hj⟩ : ℕ) = (j + 1) % p ^ r₂ := by
    rw [finRotate_apply]
    change (j + 1 % p ^ r₂) % p ^ r₂ = (j + 1) % p ^ r₂
    simp [Nat.add_mod]
  change (finRotate (p ^ r₂) ⟨j, hj⟩ : ℕ) + p ^ r₂ * i = i * p ^ r₂ + (j + 1) % p ^ r₂
  rw [hrot]
  ring

/-- Explicit action of powers `(canonicalBlockPerm p n r₂ hr₂) ^ k` on `i * p ^ r₂ + j`. -/
theorem canonicalBlockPerm_pow_apply (p n r₂ : ℕ) (hp : 0 < p) (hr₂ : r₂ ≤ n) (k : ℕ)
    {i j : ℕ} (hi : i < p ^ (n - r₂)) (hj : j < p ^ r₂) :
    (((canonicalBlockPerm p n r₂ hr₂) ^ k)
      ⟨i * p ^ r₂ + j, block_lt_pow hr₂ hi hj⟩ : ℕ) = i * p ^ r₂ + (j + k) % p ^ r₂ := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, add_zero]
    rw [Nat.mod_eq_of_lt hj]
  | succ k ih =>
    have hpr : 0 < p ^ r₂ := pow_pos hp r₂
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hlt : (j + k) % p ^ r₂ < p ^ r₂ := Nat.mod_lt _ hpr
    have hfin : ((canonicalBlockPerm p n r₂ hr₂) ^ k)
        ⟨i * p ^ r₂ + j, block_lt_pow hr₂ hi hj⟩ =
        ⟨i * p ^ r₂ + (j + k) % p ^ r₂, block_lt_pow hr₂ hi hlt⟩ := Fin.ext (ih hj)
    rw [hfin, canonicalBlockPerm_apply p n r₂ hp hr₂ hi hlt]
    congr 1
    rw [Nat.add_mod ((j + k) % p ^ r₂) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- The order of `canonicalBlockPerm p n r₂ hr₂` is `p ^ r₂`. -/
theorem orderOf_canonicalBlockPerm (p n r₂ : ℕ) (hp : 0 < p) (hr₂ : r₂ ≤ n) :
    orderOf (canonicalBlockPerm p n r₂ hr₂) = p ^ r₂ := by
  have hpr : 0 < p ^ r₂ := pow_pos hp r₂
  have hpnr : 0 < p ^ (n - r₂) := pow_pos hp (n - r₂)
  rw [orderOf_eq_iff hpr]
  refine ⟨?_, fun m hm hmpos => ?_⟩
  · ext x
    have hpow : p ^ n = p ^ (n - r₂) * p ^ r₂ := by
      rw [← pow_add, Nat.sub_add_cancel hr₂]
    have hi : (x : ℕ) / p ^ r₂ < p ^ (n - r₂) := by
      rw [Nat.div_lt_iff_lt_mul hpr, ← hpow]
      exact x.isLt
    have hj : (x : ℕ) % p ^ r₂ < p ^ r₂ := Nat.mod_lt _ hpr
    have hdivmod : (x : ℕ) / p ^ r₂ * p ^ r₂ + (x : ℕ) % p ^ r₂ = x := by
      rw [mul_comm, Nat.div_add_mod]
    have hx : x = ⟨(x : ℕ) / p ^ r₂ * p ^ r₂ + (x : ℕ) % p ^ r₂, block_lt_pow hr₂ hi hj⟩ :=
      Fin.ext hdivmod.symm
    change ((canonicalBlockPerm p n r₂ hr₂ ^ p ^ r₂) x : ℕ) = (x : ℕ)
    conv_lhs => rw [hx]
    rw [canonicalBlockPerm_pow_apply p n r₂ hp hr₂ (p ^ r₂) hi hj,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj, hdivmod]
  · intro hm1
    have h0 := congrArg (fun σ : Equiv.Perm (Fin (p ^ n)) =>
      (σ ⟨0 * p ^ r₂ + 0, block_lt_pow hr₂ hpnr hpr⟩ : ℕ)) hm1
    rw [canonicalBlockPerm_pow_apply p n r₂ hp hr₂ m hpnr hpr] at h0
    simp only [zero_mul, zero_add, Equiv.Perm.coe_one, id_eq, Nat.mod_eq_of_lt hm] at h0
    exact hmpos.ne' h0

end CanonicalBlockPerm

section SameRelationsConjugacy

private lemma closure_pair_subset_zpowers_mul_powers {G : Type*} [Group G] {a b : G}
    {r m : ℕ} (hr : Nat.Coprime r (orderOf b)) (hconj : a * b * a⁻¹ = b ^ r)
    (hm : a ^ m ∈ Subgroup.zpowers b) (hmpos : 0 < m)
    {g : G} (hg : g ∈ Subgroup.closure {a, b}) :
    ∃ (k : ℤ) (u : ℕ), u < m ∧ g = b ^ k * a ^ u := by
  have hmul_b_left : ∀ k₁ : ℤ, ∀ u₁ : ℕ, ∃ k' : ℤ,
      b * (b ^ k₁ * a ^ u₁) = b ^ k' * a ^ u₁ := fun k₁ u₁ =>
    ⟨1 + k₁, by rw [← mul_assoc, ← zpow_one_add]⟩
  have hmul_b_inv_left : ∀ k₁ : ℤ, ∀ u₁ : ℕ, ∃ k' : ℤ,
      b⁻¹ * (b ^ k₁ * a ^ u₁) = b ^ k' * a ^ u₁ := fun k₁ u₁ =>
    ⟨-1 + k₁, by rw [← mul_assoc, ← zpow_neg_one, ← zpow_add]⟩
  have h_a_zpow_b : ∀ z : ℤ, a * b ^ z = b ^ ((r : ℤ) * z) * a := by
    intro z
    have hconj_z : a * b ^ z * a⁻¹ = (b ^ r) ^ z := by
      calc
        a * b ^ z * a⁻¹ = (MulAut.conj a) (b ^ z) := rfl
        _ = ((MulAut.conj a) b) ^ z := map_zpow (MulAut.conj a) b z
        _ = (b ^ r) ^ z := by rw [MulAut.conj_apply, hconj]
    calc
      a * b ^ z = (a * b ^ z * a⁻¹) * a := by group
      _ = (b ^ r) ^ z * a := by rw [hconj_z]
      _ = b ^ ((r : ℤ) * z) * a := by rw [← zpow_natCast, ← zpow_mul]
  have h_ainv_zpow_b : ∃ s : ℕ, ∀ z : ℤ, a⁻¹ * b ^ z = b ^ ((s : ℤ) * z) * a⁻¹ := by
    obtain ⟨s, hs⟩ := exists_pow_eq_self_of_coprime hr
    refine ⟨s, fun z => ?_⟩
    have ha_conj_s : a * (b ^ s) * a⁻¹ = b := by
      calc
        a * (b ^ s) * a⁻¹ = (a * b * a⁻¹) ^ s := by simp [conj_pow]
        _ = (b ^ r) ^ s := by rw [hconj]
        _ = b := hs
    have hconj_inv : a⁻¹ * b * a = b ^ s := by
      calc
        a⁻¹ * b * a = a⁻¹ * (a * b ^ s * a⁻¹) * a := by rw [ha_conj_s]
        _ = b ^ s := by group
    have hconj_z : a⁻¹ * b ^ z * a = (b ^ s) ^ z := by
      calc
        a⁻¹ * b ^ z * a = (MulAut.conj a⁻¹) (b ^ z) := by rw [MulAut.conj_apply, inv_inv]
        _ = ((MulAut.conj a⁻¹) b) ^ z := map_zpow (MulAut.conj a⁻¹) b z
        _ = (b ^ s) ^ z := by
          rw [MulAut.conj_apply, inv_inv, hconj_inv]
    calc
      a⁻¹ * b ^ z = (a⁻¹ * b ^ z * a) * a⁻¹ := by group
      _ = (b ^ s) ^ z * a⁻¹ := by rw [hconj_z]
      _ = b ^ ((s : ℤ) * z) * a⁻¹ := by rw [← zpow_natCast, ← zpow_mul]
  obtain ⟨s, hs⟩ := h_ainv_zpow_b
  obtain ⟨km, hkm⟩ := hm
  have hkm' : b ^ km = a ^ m := hkm
  have hreduce : ∀ k₁ : ℤ, ∀ u₁ : ℕ, ∃ (k' : ℤ) (u' : ℕ),
      u' < m ∧ b ^ k₁ * a ^ u₁ = b ^ k' * a ^ u' := by
    intro k₁ u₁
    have hdiv : u₁ = m * (u₁ / m) + u₁ % m := (Nat.div_add_mod u₁ m).symm
    have heq : b ^ k₁ * a ^ u₁ = b ^ (k₁ + (u₁ / m : ℕ) * km) * a ^ (u₁ % m) := by
      calc
        b ^ k₁ * a ^ u₁ = b ^ k₁ * a ^ (m * (u₁ / m) + u₁ % m) := by rw [← hdiv]
        _ = b ^ k₁ * ((a ^ m) ^ (u₁ / m) * a ^ (u₁ % m)) := by rw [pow_add, pow_mul]
        _ = b ^ k₁ * ((b ^ km) ^ (u₁ / m) * a ^ (u₁ % m)) := by rw [hkm']
        _ = b ^ k₁ * (b ^ (km * (u₁ / m : ℕ)) * a ^ (u₁ % m)) := by
          rw [← zpow_natCast, ← zpow_mul]
        _ = b ^ (k₁ + (u₁ / m : ℕ) * km) * a ^ (u₁ % m) := by
          rw [← mul_assoc, ← zpow_add, mul_comm km]
    exact ⟨k₁ + (u₁ / m : ℕ) * km, u₁ % m, Nat.mod_lt u₁ hmpos, heq⟩
  have hmul_a_left : ∀ k₁ : ℤ, ∀ u₁ : ℕ, ∃ k' : ℤ,
      a * (b ^ k₁ * a ^ u₁) = b ^ k' * a ^ (u₁ + 1) := fun k₁ u₁ => by
    refine ⟨(r : ℤ) * k₁, ?_⟩
    calc
      a * (b ^ k₁ * a ^ u₁) = (a * b ^ k₁) * a ^ u₁ := by rw [mul_assoc]
      _ = (b ^ ((r : ℤ) * k₁) * a) * a ^ u₁ := by rw [h_a_zpow_b]
      _ = b ^ ((r : ℤ) * k₁) * a ^ (u₁ + 1) := by rw [mul_assoc, ← pow_succ']
  have hmul_ainv_left : ∀ k₁ : ℤ, ∀ u₁ : ℕ, ∃ (k' : ℤ) (u' : ℕ),
      u' < m ∧ a⁻¹ * (b ^ k₁ * a ^ u₁) = b ^ k' * a ^ u' := by
    intro k₁ u₁
    cases u₁ with
    | zero =>
      obtain ⟨k', u', hu', heq⟩ := hreduce ((s : ℤ) * k₁ - km) (m - 1)
      refine ⟨k', u', hu', ?_⟩
      have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hmpos
      calc
        a⁻¹ * (b ^ k₁ * a ^ 0) = b ^ ((s : ℤ) * k₁) * a⁻¹ := by simp [hs k₁]
        _ = b ^ ((s : ℤ) * k₁) * ((a ^ m)⁻¹ * a ^ (m - 1)) := by
          congr 1
          calc
            a⁻¹ = (a ^ m)⁻¹ * a ^ m * a⁻¹ := by group
            _ = (a ^ m)⁻¹ * a ^ ((m - 1) + 1) * a⁻¹ := by rw [hm1]
            _ = (a ^ m)⁻¹ * (a ^ (m - 1) * a) * a⁻¹ := by rw [pow_succ]
            _ = (a ^ m)⁻¹ * a ^ (m - 1) := by group
        _ = b ^ ((s : ℤ) * k₁) * (b ^ (-km) * a ^ (m - 1)) := by
          rw [← hkm', zpow_neg]
        _ = b ^ ((s : ℤ) * k₁ - km) * a ^ (m - 1) := by
          rw [← mul_assoc, ← zpow_add, ← sub_eq_add_neg]
        _ = b ^ k' * a ^ u' := heq
    | succ u₁ =>
      obtain ⟨k', u', hu', heq⟩ := hreduce ((s : ℤ) * k₁) u₁
      refine ⟨k', u', hu', ?_⟩
      calc
        a⁻¹ * (b ^ k₁ * a ^ (u₁ + 1)) = (a⁻¹ * b ^ k₁) * (a * a ^ u₁) := by
          rw [mul_assoc, pow_succ']
        _ = (b ^ ((s : ℤ) * k₁) * a⁻¹) * (a * a ^ u₁) := by rw [hs]
        _ = b ^ ((s : ℤ) * k₁) * a ^ u₁ := by group
        _ = b ^ k' * a ^ u' := heq
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0, 0, hmpos, by simp⟩
  | mul_left x hx y hy ih =>
    obtain ⟨k₁, u₁, hu₁, rfl⟩ := ih
    rcases hx with rfl | rfl
    · obtain ⟨k', hk'⟩ := hmul_a_left k₁ u₁
      obtain ⟨k₂, u₂, hu₂, heq⟩ := hreduce k' (u₁ + 1)
      exact ⟨k₂, u₂, hu₂, hk'.trans heq⟩
    · obtain ⟨k', hk'⟩ := hmul_b_left k₁ u₁
      exact ⟨k', u₁, hu₁, hk'⟩
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨k₁, u₁, hu₁, rfl⟩ := ih
    rcases hx with rfl | rfl
    · exact hmul_ainv_left k₁ u₁
    · obtain ⟨k', hk'⟩ := hmul_b_inv_left k₁ u₁
      exact ⟨k', u₁, hu₁, hk'⟩

private lemma closure_pair_eq_image_fin_prod {G : Type*} [Group G] {a b : G}
    {r m : ℕ} (hr : Nat.Coprime r (orderOf b)) (hconj : a * b * a⁻¹ = b ^ r)
    (hm : a ^ m ∈ Subgroup.zpowers b) (hmpos : 0 < m) (hbpos : 0 < orderOf b)
    (g : G) (hg : g ∈ Subgroup.closure {a, b}) :
    ∃ (k : Fin (orderOf b)) (u : Fin m), g = b ^ (k : ℕ) * a ^ (u : ℕ) := by
  obtain ⟨kz, u, hu, rfl⟩ := closure_pair_subset_zpowers_mul_powers hr hconj hm hmpos hg
  have hmod : (kz % (orderOf b : ℤ)).toNat < orderOf b := by
    have hposZ : (0 : ℤ) < orderOf b := Int.natCast_pos.mpr hbpos
    have h1 : 0 ≤ kz % (orderOf b : ℤ) := Int.emod_nonneg kz hposZ.ne'
    have h2 : kz % (orderOf b : ℤ) < orderOf b := Int.emod_lt_of_pos kz hposZ
    omega
  refine ⟨⟨(kz % (orderOf b : ℤ)).toNat, hmod⟩, ⟨u, hu⟩, ?_⟩
  congr 1
  have hb_eq : b ^ (orderOf b : ℤ) = 1 := by simp [zpow_natCast, pow_orderOf_eq_one]
  have hposZ : (0 : ℤ) < orderOf b := Int.natCast_pos.mpr hbpos
  have hnonneg : 0 ≤ kz % (orderOf b : ℤ) := Int.emod_nonneg kz hposZ.ne'
  have hkz : kz = (orderOf b : ℤ) * (kz / (orderOf b : ℤ)) + kz % (orderOf b : ℤ) :=
    (Int.ediv_mul_add_emod kz (orderOf b : ℤ)).symm.trans (by rw [mul_comm])
  calc
    b ^ kz = b ^ ((orderOf b : ℤ) * (kz / (orderOf b : ℤ)) + kz % (orderOf b : ℤ)) := by
      conv_lhs => rw [hkz]
    _ = (b ^ (orderOf b : ℤ)) ^ (kz / (orderOf b : ℤ)) * b ^ (kz % (orderOf b : ℤ)) := by
      rw [zpow_add, zpow_mul]
    _ = b ^ (kz % (orderOf b : ℤ)) := by rw [hb_eq, one_zpow, one_mul]
    _ = b ^ ((kz % (orderOf b : ℤ)).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hnonneg]
    _ = b ^ ((kz % (orderOf b : ℤ)).toNat) := zpow_natCast b _

private lemma closure_pair_normalForm_bijective {α : Type*} [Fintype α]
    {a b : Equiv.Perm α} {r m : ℕ}
    (hr : Nat.Coprime r (orderOf b)) (hconj : a * b * a⁻¹ = b ^ r)
    (hm : a ^ m ∈ Subgroup.zpowers b)
    (hcard : Nat.card (Subgroup.closure {a, b}) = orderOf b * m)
    (halpha : Fintype.card α = orderOf b * m)
    (hfree : ∀ g ∈ Subgroup.closure {a, b}, g ≠ 1 → ∀ x : α, g x ≠ x) (x₀ : α) :
    Function.Bijective (fun p : Fin (orderOf b) × Fin m =>
      (b ^ (p.1 : ℕ) * a ^ (p.2 : ℕ)) x₀) := by
  classical
  have hbpos : 0 < orderOf b := orderOf_pos b
  have hmpos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0, mul_zero] at hcard
    exact Nat.card_pos.ne' hcard
  let f : Fin (orderOf b) × Fin m → Subgroup.closure {a, b} := fun p =>
    ⟨b ^ (p.1 : ℕ) * a ^ (p.2 : ℕ),
      Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
        (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    obtain ⟨k, u, rfl⟩ := closure_pair_eq_image_fin_prod hr hconj hm hmpos hbpos g hg
    exact ⟨(k, u), rfl⟩
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨hf_surj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
  let act : Subgroup.closure {a, b} → α := fun g => (g : Equiv.Perm α) x₀
  have hact_inj : Function.Injective act := by
    intro g₁ g₂ h12
    have h12' : (g₁ : Equiv.Perm α) x₀ = (g₂ : Equiv.Perm α) x₀ := h12
    have hfix : (((g₁ : Equiv.Perm α)⁻¹ * (g₂ : Equiv.Perm α)) x₀) = x₀ := by
      change (g₁ : Equiv.Perm α).symm ((g₂ : Equiv.Perm α) x₀) = x₀
      rw [← h12']
      exact (g₁ : Equiv.Perm α).symm_apply_apply x₀
    have hmem : (g₁ : Equiv.Perm α)⁻¹ * (g₂ : Equiv.Perm α) ∈ Subgroup.closure {a, b} :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ g₁.2) g₂.2
    by_contra hne
    have hne1 : (g₁ : Equiv.Perm α)⁻¹ * (g₂ : Equiv.Perm α) ≠ 1 := by
      intro h1
      apply hne
      apply Subtype.ext
      exact inv_mul_eq_one.mp h1
    exact hfree _ hmem hne1 x₀ hfix
  have hact_bij : Function.Bijective act := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hact_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, hcard, halpha]
  exact hact_bij.comp hf_bij

/-- For `1 < p` and `r₂ ≤ n - 1`, let `b := canonicalBlockPerm p n r₂ _` in
`Equiv.Perm (Fin (p ^ n))` and suppose `r` is coprime to `orderOf b`. If `a` and `a'` form
regular (fixed-point-free, cardinality `p ^ n`) subgroups `Subgroup.closure {a, b}` and
`Subgroup.closure {a', b}` satisfying the conjugation relations `a * b * a⁻¹ = b ^ r` and
`a' * b * a'⁻¹ = b ^ r`, together with the power-overlap relations
`a ^ p ^ (n - r₂) = b ^ p ^ (n - r₁) = a' ^ p ^ (n - r₂)`, then there exists
`σ : Equiv.Perm (Fin (p ^ n))` such that `σ * a * σ⁻¹ = a'`, `σ * b * σ⁻¹ = b`, and
`Subgroup.map (MulAut.conj σ).toMonoidHom` sends `Subgroup.closure {a, b}` to
`Subgroup.closure {a', b}`. -/
theorem conjugate_of_same_relations (p n r₁ r₂ r : ℕ) (hp : 1 < p) (hr₂n : r₂ ≤ n - 1)
    {a a' : Equiv.Perm (Fin (p ^ n))}
    (hconj : a * canonicalBlockPerm p n r₂ (by omega) * a⁻¹ =
      (canonicalBlockPerm p n r₂ (by omega)) ^ r)
    (hconj' : a' * canonicalBlockPerm p n r₂ (by omega) * a'⁻¹ =
      (canonicalBlockPerm p n r₂ (by omega)) ^ r)
    (hpow : a ^ (p ^ (n - r₂)) =
      (canonicalBlockPerm p n r₂ (by omega)) ^ (p ^ (n - r₁)))
    (hpow' : a' ^ (p ^ (n - r₂)) =
      (canonicalBlockPerm p n r₂ (by omega)) ^ (p ^ (n - r₁)))
    (hcop : Nat.Coprime r (orderOf (canonicalBlockPerm p n r₂ (by omega))))
    (hcard : Nat.card (Subgroup.closure ({a, canonicalBlockPerm p n r₂ (by omega)} :
      Set (Equiv.Perm (Fin (p ^ n))))) = p ^ n)
    (hcard' : Nat.card (Subgroup.closure ({a', canonicalBlockPerm p n r₂ (by omega)} :
      Set (Equiv.Perm (Fin (p ^ n))))) = p ^ n)
    (hfree : ∀ g ∈ Subgroup.closure ({a, canonicalBlockPerm p n r₂ (by omega)} :
      Set (Equiv.Perm (Fin (p ^ n)))), g ≠ 1 → ∀ x, g x ≠ x)
    (hfree' : ∀ g ∈ Subgroup.closure ({a', canonicalBlockPerm p n r₂ (by omega)} :
      Set (Equiv.Perm (Fin (p ^ n)))), g ≠ 1 → ∀ x, g x ≠ x) :
    ∃ σ : Equiv.Perm (Fin (p ^ n)),
      σ * a * σ⁻¹ = a' ∧
      σ * canonicalBlockPerm p n r₂ (by omega) * σ⁻¹ =
        canonicalBlockPerm p n r₂ (by omega) ∧
      Subgroup.map (MulAut.conj σ).toMonoidHom
        (Subgroup.closure {a, canonicalBlockPerm p n r₂ (by omega)}) =
        Subgroup.closure {a', canonicalBlockPerm p n r₂ (by omega)} := by
  classical
  have hp0 : 0 < p := by omega
  have hr₂ : r₂ ≤ n := by omega
  let b := canonicalBlockPerm p n r₂ hr₂
  have hb_ord : orderOf b = p ^ r₂ := orderOf_canonicalBlockPerm p n r₂ hp0 hr₂
  have hm_mem : a ^ (p ^ (n - r₂)) ∈ Subgroup.zpowers b := by
    rw [hpow]
    exact ⟨(p ^ (n - r₁) : ℕ), zpow_natCast b (p ^ (n - r₁))⟩
  have hm_mem' : a' ^ (p ^ (n - r₂)) ∈ Subgroup.zpowers b := by
    rw [hpow']
    exact ⟨(p ^ (n - r₁) : ℕ), zpow_natCast b (p ^ (n - r₁))⟩
  have hmul_ord : orderOf b * p ^ (n - r₂) = p ^ n := by
    rw [hb_ord, ← pow_add, Nat.add_sub_cancel' hr₂]
  have hcard_mul : Nat.card (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin (p ^ n))))) =
      orderOf b * p ^ (n - r₂) := hcard.trans hmul_ord.symm
  have hcard_mul' : Nat.card (Subgroup.closure ({a', b} : Set (Equiv.Perm (Fin (p ^ n))))) =
      orderOf b * p ^ (n - r₂) := hcard'.trans hmul_ord.symm
  have halpha : Fintype.card (Fin (p ^ n)) = orderOf b * p ^ (n - r₂) := by
    rw [Fintype.card_fin, hmul_ord]
  let x₀ : Fin (p ^ n) := ⟨0, pow_pos hp0 n⟩
  have hbij := closure_pair_normalForm_bijective hcop hconj hm_mem hcard_mul halpha hfree x₀
  have hbij' := closure_pair_normalForm_bijective hcop hconj' hm_mem' hcard_mul' halpha hfree' x₀
  let e : Fin (orderOf b) × Fin (p ^ (n - r₂)) ≃ Fin (p ^ n) := Equiv.ofBijective _ hbij
  let e' : Fin (orderOf b) × Fin (p ^ (n - r₂)) ≃ Fin (p ^ n) := Equiv.ofBijective _ hbij'
  let σ : Equiv.Perm (Fin (p ^ n)) := e.symm.trans e'
  have hσ_apply : ∀ (k : Fin (orderOf b)) (u : Fin (p ^ (n - r₂))),
      σ ((b ^ (k : ℕ) * a ^ (u : ℕ)) x₀) = (b ^ (k : ℕ) * a' ^ (u : ℕ)) x₀ := by
    intro k u
    change e' (e.symm (e (k, u))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hm_pos : 0 < p ^ (n - r₂) := pow_pos hp0 (n - r₂)
  have hb_pos : 0 < orderOf b := orderOf_pos b
  have hmod_b : ∀ k : ℕ, b ^ k = b ^ (k % orderOf b) := fun k => (pow_mod_orderOf b k).symm
  have hσ_conj_b : σ * b * σ⁻¹ = b := by
    rw [mul_inv_eq_iff_eq_mul]
    ext y
    obtain ⟨⟨k, u⟩, hy⟩ := e.surjective y
    have hy' : y = (b ^ (k : ℕ) * a ^ (u : ℕ)) x₀ := hy.symm
    change ((σ * b) y : ℕ) = ((b * σ) y : ℕ)
    rw [hy', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have hleft : b ((b ^ (k : ℕ) * a ^ (u : ℕ)) x₀) =
        (b ^ ((k : ℕ) + 1) * a ^ (u : ℕ)) x₀ := by
      change (b * (b ^ (k : ℕ) * a ^ (u : ℕ))) x₀ = _
      rw [← mul_assoc, ← pow_succ']
    have hk1_lt : ((k : ℕ) + 1) % orderOf b < orderOf b := Nat.mod_lt _ hb_pos
    have hleft' : b ((b ^ (k : ℕ) * a ^ (u : ℕ)) x₀) =
        (b ^ ((⟨((k : ℕ) + 1) % orderOf b, hk1_lt⟩ : Fin (orderOf b)) : ℕ) *
          a ^ (u : ℕ)) x₀ := by
      rw [hleft]
      congr 2
      exact hmod_b ((k : ℕ) + 1)
    change (σ (b ((b ^ (k : ℕ) * a ^ (u : ℕ)) x₀)) : ℕ) =
      (b (σ ((b ^ (k : ℕ) * a ^ (u : ℕ)) x₀)) : ℕ)
    rw [hleft', hσ_apply, hσ_apply]
    have hright : (b ^ ((⟨((k : ℕ) + 1) % orderOf b, hk1_lt⟩ : Fin (orderOf b)) : ℕ) *
        a' ^ (u : ℕ)) x₀ = b ((b ^ (k : ℕ) * a' ^ (u : ℕ)) x₀) := by
      dsimp only
      rw [← hmod_b ((k : ℕ) + 1), pow_succ', mul_assoc, Equiv.Perm.mul_apply]
    rw [hright]
  have hab_nat : ∀ k : ℕ, a * b ^ k = b ^ (r * k) * a := by
    intro k
    have hc : a * b ^ k * a⁻¹ = (b ^ r) ^ k := by
      calc
        a * b ^ k * a⁻¹ = (MulAut.conj a) (b ^ k) := rfl
        _ = ((MulAut.conj a) b) ^ k := map_pow (MulAut.conj a) b k
        _ = (b ^ r) ^ k := by rw [MulAut.conj_apply, hconj]
    calc
      a * b ^ k = (a * b ^ k * a⁻¹) * a := by group
      _ = (b ^ r) ^ k * a := by rw [hc]
      _ = b ^ (r * k) * a := by rw [← pow_mul]
  have hab'_nat : ∀ k : ℕ, a' * b ^ k = b ^ (r * k) * a' := by
    intro k
    have hc : a' * b ^ k * a'⁻¹ = (b ^ r) ^ k := by
      calc
        a' * b ^ k * a'⁻¹ = (MulAut.conj a') (b ^ k) := rfl
        _ = ((MulAut.conj a') b) ^ k := map_pow (MulAut.conj a') b k
        _ = (b ^ r) ^ k := by rw [MulAut.conj_apply, hconj']
    calc
      a' * b ^ k = (a' * b ^ k * a'⁻¹) * a' := by group
      _ = (b ^ r) ^ k * a' := by rw [hc]
      _ = b ^ (r * k) * a' := by rw [← pow_mul]
  have hσ_conj_a : σ * a * σ⁻¹ = a' := by
    rw [mul_inv_eq_iff_eq_mul]
    ext y
    obtain ⟨⟨k, u⟩, hy⟩ := e.surjective y
    have hy' : y = (b ^ (k : ℕ) * a ^ (u : ℕ)) x₀ := hy.symm
    change ((σ * a) y : ℕ) = ((a' * σ) y : ℕ)
    rw [hy', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change (σ (a ((b ^ (k : ℕ) * a ^ (u : ℕ)) x₀)) : ℕ) =
      (a' (σ ((b ^ (k : ℕ) * a ^ (u : ℕ)) x₀)) : ℕ)
    rw [hσ_apply]
    have hmul_a : a * (b ^ (k : ℕ) * a ^ (u : ℕ)) = b ^ (r * (k : ℕ)) * a ^ ((u : ℕ) + 1) := by
      calc
        a * (b ^ (k : ℕ) * a ^ (u : ℕ)) = (a * b ^ (k : ℕ)) * a ^ (u : ℕ) := by rw [mul_assoc]
        _ = (b ^ (r * (k : ℕ)) * a) * a ^ (u : ℕ) := by rw [hab_nat]
        _ = b ^ (r * (k : ℕ)) * a ^ ((u : ℕ) + 1) := by rw [mul_assoc, ← pow_succ']
    have hmul_a' : a' * (b ^ (k : ℕ) * a' ^ (u : ℕ)) =
        b ^ (r * (k : ℕ)) * a' ^ ((u : ℕ) + 1) := by
      calc
        a' * (b ^ (k : ℕ) * a' ^ (u : ℕ)) = (a' * b ^ (k : ℕ)) * a' ^ (u : ℕ) := by rw [mul_assoc]
        _ = (b ^ (r * (k : ℕ)) * a') * a' ^ (u : ℕ) := by rw [hab'_nat]
        _ = b ^ (r * (k : ℕ)) * a' ^ ((u : ℕ) + 1) := by rw [mul_assoc, ← pow_succ']
    by_cases hu : (u : ℕ) + 1 < p ^ (n - r₂)
    · have hk_lt : (r * (k : ℕ)) % orderOf b < orderOf b := Nat.mod_lt _ hb_pos
      have hl : a ((b ^ (k : ℕ) * a ^ (u : ℕ)) x₀) =
          (b ^ ((⟨(r * (k : ℕ)) % orderOf b, hk_lt⟩ : Fin (orderOf b)) : ℕ) *
            a ^ ((⟨(u : ℕ) + 1, hu⟩ : Fin (p ^ (n - r₂))) : ℕ)) x₀ := by
        rw [← Equiv.Perm.mul_apply, hmul_a]
        dsimp only
        rw [← hmod_b (r * (k : ℕ))]
      rw [hl, hσ_apply]
      dsimp only
      rw [← hmod_b (r * (k : ℕ)), ← hmul_a', Equiv.Perm.mul_apply]
    · have hu_eq : (u : ℕ) + 1 = p ^ (n - r₂) := by
        have := u.isLt
        omega
      have hk_lt : (r * (k : ℕ) + p ^ (n - r₁)) % orderOf b < orderOf b := Nat.mod_lt _ hb_pos
      have hl : a ((b ^ (k : ℕ) * a ^ (u : ℕ)) x₀) =
          (b ^ ((⟨(r * (k : ℕ) + p ^ (n - r₁)) % orderOf b, hk_lt⟩ : Fin (orderOf b)) : ℕ) *
            a ^ ((⟨0, hm_pos⟩ : Fin (p ^ (n - r₂))) : ℕ)) x₀ := by
        rw [← Equiv.Perm.mul_apply, hmul_a, hu_eq, hpow]
        dsimp only
        rw [pow_zero, mul_one, ← pow_add, ← hmod_b]
      rw [hl, hσ_apply]
      dsimp only
      have hrhs : (b ^ (r * (k : ℕ) + p ^ (n - r₁)) * 1) x₀ =
          a' ((b ^ (k : ℕ) * a' ^ (u : ℕ)) x₀) := by
        have hstep : a' ^ p ^ (n - r₂) = a' ^ ((u : ℕ) + 1) := by rw [hu_eq]
        rw [mul_one, pow_add, ← hpow', hstep, ← hmul_a', Equiv.Perm.mul_apply]
      rw [pow_zero, ← hmod_b, hrhs]
  refine ⟨σ, hσ_conj_a, hσ_conj_b, ?_⟩
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl | rfl, rfl⟩
    · left; exact hσ_conj_a
    · right; exact hσ_conj_b
  · rintro (rfl | rfl)
    · exact ⟨a, Or.inl rfl, hσ_conj_a⟩
    · exact ⟨b, Or.inr rfl, hσ_conj_b⟩

end SameRelationsConjugacy

section GeneralRegularConjugacy

/-- Any two isomorphic regular subgroups `G, H : Subgroup (Equiv.Perm α)` on a finite type `α`
(subgroups of cardinality `Fintype.card α` whose non-identity elements act without fixed points)
are conjugate in `Equiv.Perm α`. -/
theorem exists_conj_eq_of_mulEquiv_of_fixedPointFree {α : Type*} [Fintype α]
    {G H : Subgroup (Equiv.Perm α)}
    (hG_card : Nat.card G = Fintype.card α)
    (hH_card : Nat.card H = Fintype.card α)
    (hG_free : ∀ g ∈ G, g ≠ 1 → ∀ x : α, g x ≠ x)
    (hH_free : ∀ h ∈ H, h ≠ 1 → ∀ x : α, h x ≠ x)
    (hiso : Nonempty (G ≃* H)) :
    ∃ σ : Equiv.Perm α, Subgroup.map (MulAut.conj σ).toMonoidHom G = H := by
  classical
  rcases isEmpty_or_nonempty α with hempty | hne
  · refine ⟨1, ?_⟩
    have : Subsingleton (Equiv.Perm α) := ⟨fun f g => Equiv.ext fun x => isEmptyElim x⟩
    exact Subsingleton.elim _ _
  obtain ⟨φ⟩ := hiso
  obtain ⟨x₀⟩ := hne
  let orbitG : G → α := fun g => (g : Equiv.Perm α) x₀
  let orbitH : H → α := fun h => (h : Equiv.Perm α) x₀
  have hG_inj : Function.Injective orbitG := by
    intro g₁ g₂ h12
    have h12' : (g₁ : Equiv.Perm α) x₀ = (g₂ : Equiv.Perm α) x₀ := h12
    by_contra hne_g
    have hne1 : (g₁ : Equiv.Perm α)⁻¹ * (g₂ : Equiv.Perm α) ≠ 1 := by
      intro h1
      exact hne_g (Subtype.ext (inv_mul_eq_one.mp h1))
    have hfix : (((g₁ : Equiv.Perm α)⁻¹ * (g₂ : Equiv.Perm α)) x₀) = x₀ := by
      change (g₁ : Equiv.Perm α).symm ((g₂ : Equiv.Perm α) x₀) = x₀
      rw [← h12']
      exact (g₁ : Equiv.Perm α).symm_apply_apply x₀
    exact hG_free _ (G.mul_mem (G.inv_mem g₁.2) g₂.2) hne1 x₀ hfix
  have hH_inj : Function.Injective orbitH := by
    intro h₁ h₂ h12
    have h12' : (h₁ : Equiv.Perm α) x₀ = (h₂ : Equiv.Perm α) x₀ := h12
    by_contra hne_h
    have hne1 : (h₁ : Equiv.Perm α)⁻¹ * (h₂ : Equiv.Perm α) ≠ 1 := by
      intro h1
      exact hne_h (Subtype.ext (inv_mul_eq_one.mp h1))
    have hfix : (((h₁ : Equiv.Perm α)⁻¹ * (h₂ : Equiv.Perm α)) x₀) = x₀ := by
      change (h₁ : Equiv.Perm α).symm ((h₂ : Equiv.Perm α) x₀) = x₀
      rw [← h12']
      exact (h₁ : Equiv.Perm α).symm_apply_apply x₀
    exact hH_free _ (H.mul_mem (H.inv_mem h₁.2) h₂.2) hne1 x₀ hfix
  have hG_bij : Function.Bijective orbitG :=
    (Fintype.bijective_iff_injective_and_card orbitG).mpr
      ⟨hG_inj, (Nat.card_eq_fintype_card.symm.trans hG_card)⟩
  have hH_bij : Function.Bijective orbitH :=
    (Fintype.bijective_iff_injective_and_card orbitH).mpr
      ⟨hH_inj, (Nat.card_eq_fintype_card.symm.trans hH_card)⟩
  let eG : G ≃ α := Equiv.ofBijective orbitG hG_bij
  let eH : H ≃ α := Equiv.ofBijective orbitH hH_bij
  let σ : Equiv.Perm α := (eG.symm.trans φ.toEquiv).trans eH
  have hσ_apply : ∀ g : G, σ ((g : Equiv.Perm α) x₀) = ((φ g : H) : Equiv.Perm α) x₀ := by
    intro g
    change eH (φ (eG.symm (eG g))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨σ, ?_⟩
  ext y
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have heq : (MulAut.conj σ).toMonoidHom g = ((φ ⟨g, hg⟩ : H) : Equiv.Perm α) := by
      change σ * g * σ⁻¹ = _
      rw [mul_inv_eq_iff_eq_mul]
      ext z
      obtain ⟨g', hg'⟩ := eG.surjective z
      have hz : z = (g' : Equiv.Perm α) x₀ := hg'.symm
      rw [hz, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have hl : g ((g' : Equiv.Perm α) x₀) =
          ((⟨g * g'.1, G.mul_mem hg g'.2⟩ : G) : Equiv.Perm α) x₀ := rfl
      rw [hl, hσ_apply, hσ_apply]
      have hmul_eq : (⟨g * g'.1, G.mul_mem hg g'.2⟩ : G) = ⟨g, hg⟩ * g' := rfl
      rw [hmul_eq, map_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply]
    rw [heq]
    exact (φ ⟨g, hg⟩).2
  · intro hy
    refine ⟨(φ.symm ⟨y, hy⟩ : G), (φ.symm ⟨y, hy⟩).2, ?_⟩
    change σ * (φ.symm ⟨y, hy⟩ : G) * σ⁻¹ = y
    rw [mul_inv_eq_iff_eq_mul]
    ext z
    obtain ⟨g', hg'⟩ := eG.surjective z
    have hz : z = (g' : Equiv.Perm α) x₀ := hg'.symm
    rw [hz, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have hmul : ((φ.symm ⟨y, hy⟩ : G) : Equiv.Perm α) ((g' : Equiv.Perm α) x₀) =
        ((φ.symm ⟨y, hy⟩ * g' : G) : Equiv.Perm α) x₀ := rfl
    rw [hmul, hσ_apply, hσ_apply, map_mul, MulEquiv.apply_symm_apply, Subgroup.coe_mul,
      Equiv.Perm.mul_apply]

end GeneralRegularConjugacy

section NormalizerPiecesAndCounting

/-- The normalizer fiber of permutations `h : Equiv.Perm α` conjugating `(a, b)` to `(x, y)`. -/
def normalizerPiece {α : Type*} (a b x y : Equiv.Perm α) : Set (Equiv.Perm α) :=
  {h : Equiv.Perm α | h * a * h⁻¹ = x ∧ h * b * h⁻¹ = y}

/-- Unfolding lemma for `normalizerPiece`. -/
lemma normalizerPiece_def {α : Type*} (a b x y : Equiv.Perm α) :
    normalizerPiece a b x y = {h : Equiv.Perm α | h * a * h⁻¹ = x ∧ h * b * h⁻¹ = y} := rfl

/-- Membership characterization for `normalizerPiece`. -/
@[simp, grind =]
theorem mem_normalizerPiece_iff {α : Type*} {a b x y h : Equiv.Perm α} :
    h ∈ normalizerPiece a b x y ↔ h * a * h⁻¹ = x ∧ h * b * h⁻¹ = y := Iff.rfl

/-- `Finset` version of `normalizerPiece` when `α` is finite with decidable equality. -/
def normalizerPieceFinset {α : Type*} [Fintype α] [DecidableEq α]
    (a b x y : Equiv.Perm α) : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun h => h * a * h⁻¹ = x ∧ h * b * h⁻¹ = y

/-- Membership characterization for `normalizerPieceFinset`. -/
@[simp, grind =]
theorem mem_normalizerPieceFinset_iff {α : Type*} [Fintype α] [DecidableEq α]
    {a b x y h : Equiv.Perm α} :
    h ∈ normalizerPieceFinset a b x y ↔ h * a * h⁻¹ = x ∧ h * b * h⁻¹ = y := by
  simp [normalizerPieceFinset]

/-- The `Finset` `normalizerPieceFinset a b x y` has underlying set `normalizerPiece a b x y`. -/
@[simp, grind =]
theorem coe_normalizerPieceFinset {α : Type*} [Fintype α] [DecidableEq α]
    (a b x y : Equiv.Perm α) :
    (normalizerPieceFinset a b x y : Set (Equiv.Perm α)) = normalizerPiece a b x y := by
  ext h
  simp

/-- Pairwise disjointness of `normalizerPiece a b x y` across distinct target pairs `(x, y)`. -/
theorem pairwiseDisjoint_normalizerPiece {α : Type*} (a b : Equiv.Perm α) :
    Set.PairwiseDisjoint Set.univ (fun p : Equiv.Perm α × Equiv.Perm α =>
      normalizerPiece a b p.1 p.2) := by
  rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hne
  change Disjoint (normalizerPiece a b x₁ y₁) (normalizerPiece a b x₂ y₂)
  rw [Set.disjoint_left]
  rintro h ⟨hx₁, hy₁⟩ ⟨hx₂, hy₂⟩
  exact hne (Prod.ext (hx₁.symm.trans hx₂) (hy₁.symm.trans hy₂))

/-- When `G = Subgroup.closure {a, b}` is a finite two-generator subgroup of `Equiv.Perm α`,
its normalizer decomposes as the union of `normalizerPiece a b x y` over `(x, y) ∈ G × G`. -/
theorem normalizer_closure_pair_eq_biUnion {α : Type*} [Finite α]
    (a b : Equiv.Perm α) :
    (Subgroup.normalizer (Subgroup.closure ({a, b} : Set (Equiv.Perm α)) : Set (Equiv.Perm α)) :
      Set (Equiv.Perm α)) =
      ⋃ x ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm α)),
        ⋃ y ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm α)),
          normalizerPiece a b x y := by
  let G : Subgroup (Equiv.Perm α) := Subgroup.closure {a, b}
  ext h
  simp only [SetLike.mem_coe, Set.mem_iUnion, mem_normalizerPiece_iff]
  constructor
  · intro hh
    have ha : h * a * h⁻¹ ∈ G :=
      (Subgroup.mem_normalizer_iff.mp hh a).mp (Subgroup.subset_closure (by simp))
    have hb : h * b * h⁻¹ ∈ G :=
      (Subgroup.mem_normalizer_iff.mp hh b).mp (Subgroup.subset_closure (by simp))
    exact ⟨h * a * h⁻¹, ha, h * b * h⁻¹, hb, rfl, rfl⟩
  · rintro ⟨x, hx, y, hy, hxa, hyb⟩
    apply Subgroup.mem_normalizer_fintype
    intro g hg
    change g ∈ G at hg
    induction hg using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact hxa ▸ hx
      · exact hyb ▸ hy
    | one => simp
    | mul z₁ z₂ _ _ hz₁ hz₂ =>
      have hmul : h * (z₁ * z₂) * h⁻¹ = (h * z₁ * h⁻¹) * (h * z₂ * h⁻¹) := by group
      rw [hmul]
      exact G.mul_mem hz₁ hz₂
    | inv z _ hz =>
      have hinv : h * z⁻¹ * h⁻¹ = (h * z * h⁻¹)⁻¹ := by group
      rw [hinv]
      exact G.inv_mem hz

/-- The centralizer of `Subgroup.closure {a, b}` in `Equiv.Perm α` equals
`normalizerPiece a b a b`. -/
theorem centralizer_closure_pair_eq_normalizerPiece {α : Type*} (a b : Equiv.Perm α) :
    (Subgroup.centralizer (Subgroup.closure ({a, b} : Set (Equiv.Perm α)) : Set (Equiv.Perm α)) :
      Set (Equiv.Perm α)) = normalizerPiece a b a b := by
  ext h
  simp only [SetLike.mem_coe, Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, mem_normalizerPiece_iff]
  constructor
  · intro hh
    have ha : a * h = h * a := hh a (Or.inl rfl)
    have hb : b * h = h * b := hh b (Or.inr rfl)
    exact ⟨(eq_mul_inv_iff_mul_eq.mpr ha).symm, (eq_mul_inv_iff_mul_eq.mpr hb).symm⟩
  · rintro ⟨ha, hb⟩ g (rfl | rfl)
    · exact eq_mul_inv_iff_mul_eq.mp ha.symm
    · exact eq_mul_inv_iff_mul_eq.mp hb.symm

/-- Cardinality of the normalizer of `G = Subgroup.closure {a, b}` expressed as the sum of
`(normalizerPieceFinset a b x y).card` over `x ∈ G`, `y ∈ G`. -/
theorem card_normalizer_closure_pair {α : Type*} [Fintype α] [DecidableEq α]
    (a b : Equiv.Perm α) :
    Nat.card (Subgroup.normalizer
      (Subgroup.closure ({a, b} : Set (Equiv.Perm α)) : Set (Equiv.Perm α))) =
      ∑ x ∈ @Finset.filter (Equiv.Perm α)
          (· ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm α)))
          (fun _ => Classical.propDecidable _) Finset.univ,
        ∑ y ∈ @Finset.filter (Equiv.Perm α)
            (· ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm α)))
            (fun _ => Classical.propDecidable _) Finset.univ,
          (normalizerPieceFinset a b x y).card := by
  classical
  let G := Subgroup.closure ({a, b} : Set (Equiv.Perm α))
  let N := Subgroup.normalizer (G : Set (Equiv.Perm α))
  let Gf : Finset (Equiv.Perm α) := Finset.univ.filter (fun σ : Equiv.Perm α => σ ∈ G)
  let Nf : Finset (Equiv.Perm α) := Finset.univ.filter (fun σ : Equiv.Perm α => σ ∈ N)
  let S : Finset (Equiv.Perm α × Equiv.Perm α) := Gf ×ˢ Gf
  have hdisj : (S : Set (Equiv.Perm α × Equiv.Perm α)).PairwiseDisjoint
      (fun p => normalizerPieceFinset a b p.1 p.2) := by
    rintro p _ q _ hpq
    change Disjoint (normalizerPieceFinset a b p.1 p.2) (normalizerPieceFinset a b q.1 q.2)
    rw [Finset.disjoint_left]
    intro h hp hq
    rw [mem_normalizerPieceFinset_iff] at hp hq
    exact hpq (Prod.ext (hp.1.symm.trans hq.1) (hp.2.symm.trans hq.2))
  have hN_eq : Nf = S.biUnion (fun p => normalizerPieceFinset a b p.1 p.2) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, mem_normalizerPieceFinset_iff, Nf, S, Gf]
    have hset := normalizer_closure_pair_eq_biUnion a b
    have hmem : h ∈ N ↔ h ∈ ⋃ x ∈ G, ⋃ y ∈ G, normalizerPiece a b x y := by
      change h ∈ (N : Set (Equiv.Perm α)) ↔ _
      rw [hset]
    simp only [Set.mem_iUnion, mem_normalizerPiece_iff] at hmem
    rw [hmem]
    constructor
    · rintro ⟨x, hx, y, hy, hx', hy'⟩
      exact ⟨(x, y), ⟨hx, hy⟩, hx', hy'⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hx', hy'⟩
      exact ⟨x, hx, y, hy, hx', hy'⟩
  have hcardN : Nat.card N = Nf.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype Nf (fun x => by simp [Nf])]
  rw [hcardN, hN_eq, Finset.card_biUnion hdisj, Finset.sum_product]

/-- Divisibility of the normalizer cardinality of `G` into `(Fintype.card α)!`. -/
theorem card_normalizer_dvd_factorial {α : Type*} [Fintype α]
    (G : Subgroup (Equiv.Perm α)) :
    Nat.card (Subgroup.normalizer (G : Set (Equiv.Perm α))) ∣ Nat.factorial (Fintype.card α) := by
  classical
  rw [← Fintype.card_perm, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_subgroup_dvd_card (Subgroup.normalizer (G : Set (Equiv.Perm α)))

/-- The number of subgroups `H : Subgroup (Equiv.Perm α)` conjugate to `G` in `Equiv.Perm α`
equals `(Fintype.card α)! / Nat.card (Subgroup.normalizer (G : Set (Equiv.Perm α)))`. -/
theorem card_conjugates_eq_factorial_div_normalizer {α : Type*} [Fintype α]
    (G : Subgroup (Equiv.Perm α)) :
    Nat.card {H : Subgroup (Equiv.Perm α) |
      ∃ σ : Equiv.Perm α, Subgroup.map (MulAut.conj σ).toMonoidHom G = H} =
      Nat.factorial (Fintype.card α) / Nat.card (Subgroup.normalizer (G : Set (Equiv.Perm α))) := by
  classical
  let φ : Equiv.Perm α ⧸ Subgroup.normalizer (G : Set (Equiv.Perm α)) →
      {H : Subgroup (Equiv.Perm α) |
        ∃ σ : Equiv.Perm α, Subgroup.map (MulAut.conj σ).toMonoidHom G = H} :=
    Quotient.lift (fun σ => ⟨Subgroup.map (MulAut.conj σ).toMonoidHom G, σ, rfl⟩)
      (fun σ₁ σ₂ hrel => by
        have hrel' : σ₁⁻¹ * σ₂ ∈ Subgroup.normalizer (G : Set (Equiv.Perm α)) :=
          QuotientGroup.leftRel_apply.mp hrel
        have hfix : Subgroup.map (MulAut.conj (σ₁⁻¹ * σ₂)).toMonoidHom G = G :=
          Subgroup.mem_normalizer_iff_map_conj_eq.mp hrel'
        apply Subtype.ext
        have hcomp : Subgroup.map (MulAut.conj σ₂).toMonoidHom G =
            Subgroup.map (MulAut.conj σ₁).toMonoidHom
              (Subgroup.map (MulAut.conj (σ₁⁻¹ * σ₂)).toMonoidHom G) := by
          rw [Subgroup.map_map]
          congr 1
          ext g
          simp [mul_assoc]
        change Subgroup.map (MulAut.conj σ₁).toMonoidHom G =
          Subgroup.map (MulAut.conj σ₂).toMonoidHom G
        rw [hcomp, hfix])
  have hbij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂
      induction q₁ using Quotient.inductionOn' with | h σ₁ =>
      induction q₂ using Quotient.inductionOn' with | h σ₂ =>
      intro heq
      have heq' : Subgroup.map (MulAut.conj σ₁).toMonoidHom G =
          Subgroup.map (MulAut.conj σ₂).toMonoidHom G := congrArg Subtype.val heq
      have hfix : Subgroup.map (MulAut.conj (σ₁⁻¹ * σ₂)).toMonoidHom G = G := by
        have hcomp : Subgroup.map (MulAut.conj (σ₁⁻¹ * σ₂)).toMonoidHom G =
            Subgroup.map (MulAut.conj σ₁⁻¹).toMonoidHom
              (Subgroup.map (MulAut.conj σ₂).toMonoidHom G) := by
          rw [Subgroup.map_map]
          congr 1
        rw [hcomp, ← heq', Subgroup.map_map]
        have hid : ((MulAut.conj σ₁⁻¹).toMonoidHom.comp (MulAut.conj σ₁).toMonoidHom) =
            MonoidHom.id (Equiv.Perm α) := by
          ext g
          simp [mul_assoc]
        rw [hid, Subgroup.map_id]
      apply Quotient.sound'
      exact QuotientGroup.leftRel_apply.mpr (Subgroup.mem_normalizer_iff_map_conj_eq.mpr hfix)
    · rintro ⟨H, σ, rfl⟩
      exact ⟨QuotientGroup.mk σ, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), ← Subgroup.index_eq_card,
    ← Fintype.card_perm, ← Nat.card_eq_fintype_card,
    ← Subgroup.index_mul_card (Subgroup.normalizer (G : Set (Equiv.Perm α))),
    Nat.mul_div_cancel _ Nat.card_pos]

end NormalizerPiecesAndCounting

end Papers.arxiv_2608_28118
