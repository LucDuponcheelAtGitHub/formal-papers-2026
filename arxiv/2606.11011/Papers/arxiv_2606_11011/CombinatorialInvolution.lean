module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_11011.CombinatorialBijectionA
public import Papers.arxiv_2606_11011.Defs

/-!
# Sign-Reversing Involutive Proof of the Bivariate Master Identity

Combinatorial proof via an explicit weight-preserving, sign-reversing involution of the bivariate
master identity `(1 + q^2) ℬ(z, q) - (1 + q) 𝒜(z, q) = -q^4 / (1 - q^3)` in Section 3.3 of
`arXiv:2606.11011`, constructed directly on Mathlib's canonical `Nat.Partition` type and
independent of the analytic proof in Section 2.

## Main declarations

* **Section 3.3 (Sign-reversing involutive proof of the bivariate master identity)**:
  `SignedAugmented`, `SignedAugmented.sign`, `masterInvolution`, `masterInvolution_involutive`,
  `masterInvolution_sign_reversing`, `masterInvolution_fixedPoints`,
  `master_coeff_relation_combinatorial`, `master_bivariate_formal_combinatorial`.

## Source correspondence

* Section 3.3 (Eq. (1.8) of arXiv:2606.11011): `SignedAugmented`,
  `masterInvolution`, `masterInvolution_involutive`, `masterInvolution_sign_reversing`,
  `masterInvolution_fixedPoints`, `master_coeff_relation_combinatorial`,
  `master_bivariate_formal_combinatorial`.

-/

public section

namespace Papers.arxiv_2606_11011

open Finset

/-! ### Section 3.3: Sign-reversing involutive proof of the bivariate master identity -/

section Section33

/-- Signed augmented partitions representing the terms of `(1 + q^2) ℬ(z, q) - (1 + q) 𝒜(z, q)`
at total weight `n` and `r` non-compulsory parts `> 1`. -/
inductive SignedAugmented (n r : ℕ) : Type
  /-- Positive `ℬ`-object with marker `1` (weight `0`). -/
  | posB1 (p : Nat.Partition n) (hp : IsB2Partition p) (hr : nonCompulsoryCount p = r)
  /-- Positive `ℬ`-object with marker `q^2` (weight `2`, requiring `2 ≤ n`). -/
  | posBq2 (hn : 2 ≤ n) (p : Nat.Partition (n - 2)) (hp : IsB2Partition p)
      (hr : nonCompulsoryCount p = r)
  /-- Negative `𝒜`-object with marker `1` (weight `0`). -/
  | negA1 (p : Nat.Partition n) (hp : IsA2Partition p) (hr : nonCompulsoryCount p = r)
  /-- Negative `𝒜`-object with marker `q` (weight `1`, requiring `1 ≤ n`). -/
  | negAq (hn : 1 ≤ n) (p : Nat.Partition (n - 1)) (hp : IsA2Partition p)
      (hr : nonCompulsoryCount p = r)
  deriving DecidableEq

attribute [nolint defsWithUnderscore]
  instDecidableEqSignedAugmented instDecidableEqSignedAugmented.decEq

/-- Sign (`+1` for `ℬ`-objects, `-1` for `𝒜`-objects) of an element of `SignedAugmented n r`. -/
@[expose, nolint defsWithUnderscore] def SignedAugmented.sign {n r : ℕ} : SignedAugmented n r → ℤ
  | .posB1 .. => 1
  | .posBq2 .. => 1
  | .negA1 .. => -1
  | .negAq .. => -1

@[simp] theorem SignedAugmented.sign_posB1 {n r : ℕ} (p : Nat.Partition n) (hp : IsB2Partition p)
    (hr : nonCompulsoryCount p = r) : (SignedAugmented.posB1 p hp hr).sign = 1 := rfl

@[simp] theorem SignedAugmented.sign_posBq2 {n r : ℕ} (hn : 2 ≤ n) (p : Nat.Partition (n - 2))
    (hp : IsB2Partition p) (hr : nonCompulsoryCount p = r) :
    (SignedAugmented.posBq2 hn p hp hr).sign = 1 := rfl

@[simp] theorem SignedAugmented.sign_negA1 {n r : ℕ} (p : Nat.Partition n) (hp : IsA2Partition p)
    (hr : nonCompulsoryCount p = r) : (SignedAugmented.negA1 p hp hr).sign = -1 := rfl

@[simp] theorem SignedAugmented.sign_negAq {n r : ℕ} (hn : 1 ≤ n) (p : Nat.Partition (n - 1))
    (hp : IsA2Partition p) (hr : nonCompulsoryCount p = r) :
    (SignedAugmented.negAq hn p hp hr).sign = -1 := rfl

@[nolint defsWithUnderscore]
noncomputable instance instFintypeSignedAugmented (n r : ℕ) : Fintype (SignedAugmented n r) := by
  let S1 := b2RefinedFinset n r
  let S2 : Finset (PLift (2 ≤ n) × Nat.Partition (n - 2)) :=
    (if h : 2 ≤ n then {PLift.up h} else ∅) ×ˢ b2RefinedFinset (n - 2) r
  let S3 := a2RefinedFinset n r
  let S4 : Finset (PLift (1 ≤ n) × Nat.Partition (n - 1)) :=
    (if h : 1 ≤ n then {PLift.up h} else ∅) ×ˢ a2RefinedFinset (n - 1) r
  exact Fintype.ofEquiv ((S1 ⊕ S2) ⊕ (S3 ⊕ S4))
    { toFun := fun x ↦ match x with
        | .inl (.inl p) =>
            .posB1 p.1 (mem_b2RefinedFinset.mp p.2).1 (mem_b2RefinedFinset.mp p.2).2
        | .inl (.inr q) => .posBq2 q.1.1.down q.1.2
            (mem_b2RefinedFinset.mp (Finset.mem_product.mp q.2).2).1
            (mem_b2RefinedFinset.mp (Finset.mem_product.mp q.2).2).2
        | .inr (.inl p) =>
            .negA1 p.1 (mem_a2RefinedFinset.mp p.2).1 (mem_a2RefinedFinset.mp p.2).2
        | .inr (.inr q) => .negAq q.1.1.down q.1.2
            (mem_a2RefinedFinset.mp (Finset.mem_product.mp q.2).2).1
            (mem_a2RefinedFinset.mp (Finset.mem_product.mp q.2).2).2
      invFun := fun y ↦ match y with
        | .posB1 p hp hr => .inl (.inl ⟨p, mem_b2RefinedFinset.mpr ⟨hp, hr⟩⟩)
        | .posBq2 hn p hp hr => .inl (.inr ⟨(PLift.up hn, p), Finset.mem_product.mpr
            ⟨by rw [dite_eq_left hn]; exact Finset.mem_singleton_self _,
              mem_b2RefinedFinset.mpr ⟨hp, hr⟩⟩⟩)
        | .negA1 p hp hr => .inr (.inl ⟨p, mem_a2RefinedFinset.mpr ⟨hp, hr⟩⟩)
        | .negAq hn p hp hr => .inr (.inr ⟨(PLift.up hn, p), Finset.mem_product.mpr
            ⟨by rw [dite_eq_left hn]; exact Finset.mem_singleton_self _,
              mem_a2RefinedFinset.mpr ⟨hp, hr⟩⟩⟩)
      left_inv := fun x ↦ by
        rcases x with (⟨p, hp⟩ | ⟨⟨⟨hn⟩, p⟩, hq⟩) | (⟨p, hp⟩ | ⟨⟨⟨hn⟩, p⟩, hq⟩) <;> rfl
      right_inv := fun y ↦ by cases y <;> rfl }

private def isPosB1 {n r : ℕ} : SignedAugmented n r → Bool
  | .posB1 .. => true
  | _ => false

private def isPosBq2 {n r : ℕ} : SignedAugmented n r → Bool
  | .posBq2 .. => true
  | _ => false

private def isNegA1 {n r : ℕ} : SignedAugmented n r → Bool
  | .negA1 .. => true
  | _ => false

private def isNegAq {n r : ℕ} : SignedAugmented n r → Bool
  | .negAq .. => true
  | _ => false

private theorem sum_sign_signedAugmented (n r : ℕ) :
    (∑ x : SignedAugmented n r, x.sign) =
      (b2Refined n r : ℤ) + (if 2 ≤ n then (b2Refined (n - 2) r : ℤ) else 0) -
        ((a2Refined n r : ℤ) + (if 1 ≤ n then (a2Refined (n - 1) r : ℤ) else 0)) := by
  have h1 : ∀ x : SignedAugmented n r, x.sign =
      (if isPosB1 x then (1 : ℤ) else 0) + (if isPosBq2 x then (1 : ℤ) else 0) -
        (if isNegA1 x then (1 : ℤ) else 0) - (if isNegAq x then (1 : ℤ) else 0) := by
    intro x; cases x <;> simp [SignedAugmented.sign, isPosB1, isPosBq2, isNegA1, isNegAq]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hc1 : (∑ x : SignedAugmented n r, if isPosB1 x then (1 : ℤ) else 0) = b2Refined n r := by
    rw [Finset.sum_boole, b2Refined_def]; congr 1
    refine Finset.card_bij'
      (fun x hx ↦ match x, (Finset.mem_filter.mp hx).2 with
        | .posB1 p _ _, _ => p
        | .posBq2 .., h | .negA1 .., h | .negAq .., h => absurd h Bool.false_ne_true)
      (fun p hp ↦ .posB1 p (mem_b2RefinedFinset.mp hp).1 (mem_b2RefinedFinset.mp hp).2)
      (fun x hx ↦ by
        cases x with
        | posB1 p hp hr => exact mem_b2RefinedFinset.mpr ⟨hp, hr⟩
        | _ => exact False.elim (Bool.false_ne_true (Finset.mem_filter.mp hx).2))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun x hx ↦ by
        cases x with
        | posB1 _ _ _ => rfl
        | _ => exact False.elim (Bool.false_ne_true (Finset.mem_filter.mp hx).2))
      (fun _ _ ↦ rfl)
  have hc2 : (∑ x : SignedAugmented n r, if isPosBq2 x then (1 : ℤ) else 0) =
      if 2 ≤ n then (b2Refined (n - 2) r : ℤ) else 0 := by
    rw [Finset.sum_boole]
    by_cases hn : 2 ≤ n
    · rw [ite_eq_left hn, b2Refined_def]; congr 1
      refine Finset.card_bij'
        (fun x hx ↦ match x, (Finset.mem_filter.mp hx).2 with
          | .posBq2 _ p _ _, _ => p
          | .posB1 .., h | .negA1 .., h | .negAq .., h => absurd h Bool.false_ne_true)
        (fun p hp ↦ .posBq2 hn p (mem_b2RefinedFinset.mp hp).1 (mem_b2RefinedFinset.mp hp).2)
        (fun x hx ↦ by
          cases x with
          | posBq2 _ p hp hr => exact mem_b2RefinedFinset.mpr ⟨hp, hr⟩
          | _ => exact False.elim (Bool.false_ne_true (Finset.mem_filter.mp hx).2))
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun x hx ↦ by
          cases x with
          | posBq2 _ _ _ _ => rfl
          | _ => exact False.elim (Bool.false_ne_true (Finset.mem_filter.mp hx).2))
        (fun _ _ ↦ rfl)
    · rw [ite_eq_right hn]; simp only [Nat.cast_eq_zero, Finset.card_eq_zero]
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      cases x with
      | posBq2 hn' _ _ _ => exact hn hn'
      | _ => exact Bool.false_ne_true (Finset.mem_filter.mp hx).2
  have hc3 : (∑ x : SignedAugmented n r, if isNegA1 x then (1 : ℤ) else 0) = a2Refined n r := by
    rw [Finset.sum_boole, a2Refined_def]; congr 1
    refine Finset.card_bij'
      (fun x hx ↦ match x, (Finset.mem_filter.mp hx).2 with
        | .negA1 p _ _, _ => p
        | .posB1 .., h | .posBq2 .., h | .negAq .., h => absurd h Bool.false_ne_true)
      (fun p hp ↦ .negA1 p (mem_a2RefinedFinset.mp hp).1 (mem_a2RefinedFinset.mp hp).2)
      (fun x hx ↦ by
        cases x with
        | negA1 p hp hr => exact mem_a2RefinedFinset.mpr ⟨hp, hr⟩
        | _ => exact False.elim (Bool.false_ne_true (Finset.mem_filter.mp hx).2))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun x hx ↦ by
        cases x with
        | negA1 _ _ _ => rfl
        | _ => exact False.elim (Bool.false_ne_true (Finset.mem_filter.mp hx).2))
      (fun _ _ ↦ rfl)
  have hc4 : (∑ x : SignedAugmented n r, if isNegAq x then (1 : ℤ) else 0) =
      if 1 ≤ n then (a2Refined (n - 1) r : ℤ) else 0 := by
    rw [Finset.sum_boole]
    by_cases hn : 1 ≤ n
    · rw [ite_eq_left hn, a2Refined_def]; congr 1
      refine Finset.card_bij'
        (fun x hx ↦ match x, (Finset.mem_filter.mp hx).2 with
          | .negAq _ p _ _, _ => p
          | .posB1 .., h | .posBq2 .., h | .negA1 .., h => absurd h Bool.false_ne_true)
        (fun p hp ↦ .negAq hn p (mem_a2RefinedFinset.mp hp).1 (mem_a2RefinedFinset.mp hp).2)
        (fun x hx ↦ by
          cases x with
          | negAq _ p hp hr => exact mem_a2RefinedFinset.mpr ⟨hp, hr⟩
          | _ => exact False.elim (Bool.false_ne_true (Finset.mem_filter.mp hx).2))
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun x hx ↦ by
          cases x with
          | negAq _ _ _ _ => rfl
          | _ => exact False.elim (Bool.false_ne_true (Finset.mem_filter.mp hx).2))
        (fun _ _ ↦ rfl)
    · rw [ite_eq_right hn]; simp only [Nat.cast_eq_zero, Finset.card_eq_zero]
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      cases x with
      | negAq hn' _ _ _ => exact hn hn'
      | _ => exact Bool.false_ne_true (Finset.mem_filter.mp hx).2
  rw [hc1, hc2, hc3, hc4]; ring

private def paramL {w : ℕ} (p : Nat.Partition w) : ℕ := p.parts.count 1 + 1

private def paramK {w : ℕ} (p : Nat.Partition w) (hp : IsB2Partition p) : ℕ :=
  multisetMin (s := p.parts.filter (1 < ·)) (by
    obtain ⟨l, k, _, hk1, _, _, h2k, _⟩ := hp
    exact fun h0 ↦ Multiset.notMem_zero (2 * k) (h0 ▸ Multiset.mem_filter.mpr ⟨h2k, by omega⟩)) / 2

private theorem paramLK_of_isB2With {w l k : ℕ} {p : Nat.Partition w}
    (h : IsB2PartitionWith l k p) : paramL p = l ∧ paramK p ⟨l, k, h⟩ = k := by
  rcases h with ⟨hl, hk1, hkl, hc1, h2k, hbd, hodd⟩
  refine ⟨by dsimp [paramL]; omega, ?_⟩; dsimp [paramK]
  rw [multisetMin_eq _ (Multiset.mem_filter.mpr ⟨h2k, by omega⟩) fun x hx ↦
    (hbd x (Multiset.mem_filter.mp hx).1 (Multiset.mem_filter.mp hx).2).1]; omega

private theorem paramK_irrel {w : ℕ} {p : Nat.Partition w} (h1 h2 : IsB2Partition p) :
    paramK p h1 = paramK p h2 := rfl

private theorem isB2With_params {w : ℕ} {p : Nat.Partition w} (hp : IsB2Partition p) :
    IsB2PartitionWith (paramL p) (paramK p hp) p := by
  have ⟨l, k, hlk⟩ := hp; obtain ⟨hl, hk⟩ := paramLK_of_isB2With hlk
  rw [hl, paramK_irrel hp ⟨l, k, hlk⟩, hk]; exact hlk

private theorem isA2With_params {w : ℕ} {p : Nat.Partition w} (hp : IsA2Partition p) :
    IsA2PartitionWith (paramL p) (paramK p hp.isB2Partition) p := by
  have ⟨l, k, hlk⟩ := hp; obtain ⟨hl, hk⟩ := paramLK_of_isB2With hlk.isB2PartitionWith
  rw [hl, paramK_irrel hp.isB2Partition ⟨l, k, hlk.isB2PartitionWith⟩, hk]; exact hlk

/-- Whether an `𝒜`-object `p` contains at least one copy of its largest optional even part
`E_m = 2l - 2` (multiplicity `≥ 2` when `m = 1`, `≥ 1` when `m ≥ 2`). -/
private def hasOptTopEven {w : ℕ} (p : Nat.Partition w) (hp : IsA2Partition p) : Bool :=
  let l := paramL p; let k := paramK p hp.isB2Partition
  if l = k + 1 then decide (2 ≤ p.parts.count (2 * k)) else decide (2 * l - 2 ∈ p.parts)

private theorem isA2_of_isB2_not_topOdd {w : ℕ} {p : Nat.Partition w} (hp : IsB2Partition p)
    (hnot : 2 * paramL p - 1 ∉ p.parts) : IsA2Partition p := by
  have hlk := isB2With_params hp
  refine ⟨paramL p, paramK p hp, hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2.1,
    fun m hm hm1 ↦ ⟨(hlk.2.2.2.2.2.1 m hm hm1).1, ?_⟩, hlk.2.2.2.2.2.2⟩
  have hle := (hlk.2.2.2.2.2.1 m hm hm1).2
  have hne : m ≠ 2 * paramL p - 1 := fun h ↦ hnot (h ▸ hm)
  omega

private theorem nonCompulsoryCount_cons_erase {w₁ w₂ a b : ℕ} (p : Nat.Partition w₁)
    (q : Nat.Partition w₂) (ha : 1 < a) (hb : 1 < b) (ham : a ∈ p.parts)
    (hq : q.parts = b ::ₘ p.parts.erase a) : nonCompulsoryCount q = nonCompulsoryCount p := by
  have hfilt : q.parts.filter (1 < ·) = b ::ₘ (p.parts.filter (1 < ·)).erase a := by
    rw [hq, Multiset.filter_cons, ite_eq_left hb, Multiset.singleton_add, multiset_filter_erase]
  simp_rw [nonCompulsoryCount_def, partsGtOneCount_def]
  rw [hfilt, multiset_card_cons_erase (Multiset.mem_filter.mpr ⟨ham, ha⟩)]

private theorem b1TopOdd_hn {n : ℕ} {p : Nat.Partition n} (hp : IsB2Partition p)
    (htop : 2 * paramL p - 1 ∈ p.parts) : 1 ≤ n := by
  have hlk := isB2With_params hp
  have hle := Nat.Partition.le_of_mem_parts htop
  have := hlk.1; omega

private def b1TopOddPart {n : ℕ} (p : Nat.Partition n) (hp : IsB2Partition p)
    (htop : 2 * paramL p - 1 ∈ p.parts) : Nat.Partition (n - 1) where
  parts := (2 * paramL p - 2) ::ₘ p.parts.erase (2 * paramL p - 1)
  parts_pos {x} hx := by
    have hlk := isB2With_params hp
    rcases Multiset.mem_cons.mp hx with rfl | h3
    · have := hlk.1; omega
    · exact p.parts_pos (Multiset.mem_of_mem_erase h3)
  parts_sum := by
    have hlk := isB2With_params hp
    have hs := multiset_sum_cons_erase (b := 2 * paramL p - 2) htop
    have hle := Nat.Partition.le_of_mem_parts htop
    rw [p.parts_sum] at hs; have := hlk.1; omega

private theorem b1TopOddPart_parts {n : ℕ} (p : Nat.Partition n) (hp : IsB2Partition p)
    (htop : 2 * paramL p - 1 ∈ p.parts) :
    (b1TopOddPart p hp htop).parts =
      (2 * paramL p - 2) ::ₘ p.parts.erase (2 * paramL p - 1) := rfl

private theorem b1TopOddPart_isA2 {n : ℕ} (p : Nat.Partition n) (hp : IsB2Partition p)
    (htop : 2 * paramL p - 1 ∈ p.parts) : IsA2Partition (b1TopOddPart p hp htop) := by
  rcases isB2With_params hp with ⟨hl2, hk1, hkl, hc1, h2k, hbd, hodd⟩
  let q := b1TopOddPart p hp htop
  have hqp : q.parts = (2 * paramL p - 2) ::ₘ p.parts.erase (2 * paramL p - 1) := rfl
  have hco : p.parts.count (2 * paramL p - 1) = 1 :=
    hodd (2 * paramL p - 1) htop (by omega) ⟨paramL p - 1, by omega⟩
  refine ⟨paramL p, paramK p hp, hl2, hk1, hkl, ?_, ?_, ?_, ?_⟩
  · rw [hqp, Multiset.count_cons_of_ne (by omega), Multiset.count_erase_of_ne (by omega), hc1]
  · rw [hqp]
    rcases eq_or_ne (paramK p hp) (paramL p - 1) with hke | hkne
    · rw [show 2 * paramK p hp = 2 * paramL p - 2 by omega]; exact Multiset.mem_cons_self _ _
    · have hne : 2 * paramK p hp ≠ 2 * paramL p - 1 := by omega
      exact Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hne).mpr h2k)
  · intro m hm hm1; rw [hqp] at hm
    rcases Multiset.mem_cons.mp hm with rfl | h3
    · omega
    · obtain ⟨hm_p, hm_ne⟩ := mem_erase_of_count_eq_one hco h3
      have := hbd m hm_p hm1; omega
  · intro m hm hm1 hodd_m; rw [hqp] at hm
    rcases Multiset.mem_cons.mp hm with rfl | h3
    · exact absurd hodd_m (Nat.not_odd_iff_even.mpr ⟨paramL p - 1, by omega⟩)
    · obtain ⟨hm_p, hm_ne⟩ := mem_erase_of_count_eq_one hco h3
      have hne2 : m ≠ 2 * paramL p - 2 := fun h ↦
        (Nat.not_odd_iff_even.mpr ⟨paramL p - 1, by omega⟩) (h ▸ hodd_m)
      rw [hqp, Multiset.count_cons_of_ne hne2, Multiset.count_erase_of_ne hm_ne]
      exact hodd m hm_p hm1 hodd_m

private theorem b1TopOddPart_nc {n : ℕ} (p : Nat.Partition n) (hp : IsB2Partition p)
    (htop : 2 * paramL p - 1 ∈ p.parts) :
    nonCompulsoryCount (b1TopOddPart p hp htop) = nonCompulsoryCount p := by
  have hl2 := (isB2With_params hp).1
  exact nonCompulsoryCount_cons_erase (a := 2 * paramL p - 1) (b := 2 * paramL p - 2)
    p (b1TopOddPart p hp htop) (by omega) (by omega) htop rfl

private theorem hasOptTopEven_mem {w : ℕ} {p : Nat.Partition w} (hp : IsA2Partition p)
    (hopt : hasOptTopEven p hp = true) : 2 * paramL p - 2 ∈ p.parts := by
  have hlk := isA2With_params hp
  have hl2 := hlk.1; have hk1 := hlk.2.1; have hkl := hlk.2.2.1
  dsimp [hasOptTopEven] at hopt
  by_cases hlk1 : paramL p = paramK p hp.isB2Partition + 1
  · rw [ite_eq_left hlk1, decide_eq_true_eq] at hopt
    rw [show 2 * paramL p - 2 = 2 * paramK p hp.isB2Partition by omega]
    exact Multiset.count_pos.mp (by omega)
  · rwa [ite_eq_right hlk1, decide_eq_true_eq] at hopt

private def aqOptTopEvenPart {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition (n - 1))
    (hp : IsA2Partition p) (hopt : hasOptTopEven p hp = true) : Nat.Partition n where
  parts := (2 * paramL p - 1) ::ₘ p.parts.erase (2 * paramL p - 2)
  parts_pos {x} hx := by
    have hl2 := (isA2With_params hp).1
    rcases Multiset.mem_cons.mp hx with rfl | h3
    · omega
    · exact p.parts_pos (Multiset.mem_of_mem_erase h3)
  parts_sum := by
    have hmem := hasOptTopEven_mem hp hopt
    have hle_n := Nat.Partition.le_of_mem_parts hmem
    have hs := multiset_sum_cons_erase (b := 2 * paramL p - 1) hmem
    have hl2 := (isA2With_params hp).1
    rw [p.parts_sum] at hs; omega

private theorem aqOptTopEvenPart_parts {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition (n - 1))
    (hp : IsA2Partition p) (hopt : hasOptTopEven p hp = true) :
    (aqOptTopEvenPart hn p hp hopt).parts =
      (2 * paramL p - 1) ::ₘ p.parts.erase (2 * paramL p - 2) := rfl

private theorem aqOptTopEvenPart_isB2 {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition (n - 1))
    (hp : IsA2Partition p) (hopt : hasOptTopEven p hp = true) :
    IsB2Partition (aqOptTopEvenPart hn p hp hopt) := by
  rcases isA2With_params hp with ⟨hl2, hk1, hkl, hc1, h2k, hbd, hodd⟩
  let q := aqOptTopEvenPart hn p hp hopt
  have hqp : q.parts = (2 * paramL p - 1) ::ₘ p.parts.erase (2 * paramL p - 2) := rfl
  refine ⟨paramL p, paramK p hp.isB2Partition, hl2, hk1, hkl, ?_, ?_, ?_, ?_⟩
  · rw [hqp, Multiset.count_cons_of_ne (by omega), Multiset.count_erase_of_ne (by omega), hc1]
  · rw [hqp]
    by_cases hlk1 : paramL p = paramK p hp.isB2Partition + 1
    · dsimp [hasOptTopEven] at hopt; rw [ite_eq_left hlk1, decide_eq_true_eq] at hopt
      rw [show 2 * paramL p - 2 = 2 * paramK p hp.isB2Partition by omega]
      refine Multiset.mem_cons_of_mem (Multiset.count_pos.mp ?_)
      rw [Multiset.count_erase_self]; omega
    · exact Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne (by omega)).mpr h2k)
  · intro m hm hm1; rw [hqp] at hm
    rcases Multiset.mem_cons.mp hm with rfl | h3
    · omega
    · have := hbd m (Multiset.mem_of_mem_erase h3) hm1; omega
  · intro m hm hm1 hodd_m; rw [hqp] at hm
    rcases Multiset.mem_cons.mp hm with rfl | h3
    · have hnot : 2 * paramL p - 1 ∉ p.parts := fun hm' ↦ by
        have := (hbd _ hm' (by omega)).2; omega
      rw [hqp, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr fun h ↦ hnot (Multiset.mem_of_mem_erase h)]
    · have hm_p := Multiset.mem_of_mem_erase h3
      have hne1 : m ≠ 2 * paramL p - 1 := fun h ↦ by
        have := (hbd m hm_p hm1).2; omega
      have hne2 : m ≠ 2 * paramL p - 2 := fun h ↦
        (Nat.not_odd_iff_even.mpr ⟨paramL p - 1, by omega⟩) (h ▸ hodd_m)
      rw [hqp, Multiset.count_cons_of_ne hne1, Multiset.count_erase_of_ne hne2]
      exact hodd m hm_p hm1 hodd_m

private theorem aqOptTopEvenPart_nc {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition (n - 1))
    (hp : IsA2Partition p) (hopt : hasOptTopEven p hp = true) :
    nonCompulsoryCount (aqOptTopEvenPart hn p hp hopt) = nonCompulsoryCount p := by
  have hl2 := (isA2With_params hp).1
  have hmem := hasOptTopEven_mem hp hopt
  exact nonCompulsoryCount_cons_erase (a := 2 * paramL p - 2) (b := 2 * paramL p - 1)
    p (aqOptTopEvenPart hn p hp hopt) (by omega) (by omega) hmem rfl

private theorem aqNoOpt_hn {n : ℕ} {p : Nat.Partition (n - 1)} (hp : IsA2Partition p)
    (hlt : paramK p hp.isB2Partition < paramL p - 1) : 2 ≤ n := by
  rcases isA2With_params hp with ⟨hl2, hk1, _, hc1, h2k, _, _⟩
  have hgt := multiset_gt_one_sum p
  have h2k1 : 2 * paramK p hp.isB2Partition ∈ p.parts.filter (1 < ·) :=
    Multiset.mem_filter.mpr ⟨h2k, by omega⟩
  have hle := Multiset.le_sum_of_mem h2k1
  omega

private def aqNoOptPart {n : ℕ} (p : Nat.Partition (n - 1)) (hp : IsA2Partition p)
    (hlt : paramK p hp.isB2Partition < paramL p - 1) : Nat.Partition (n - 2) where
  parts := p.parts.erase 1
  parts_pos {x} hx := p.parts_pos (Multiset.mem_of_mem_erase hx)
  parts_sum := by
    rcases isA2With_params hp with ⟨hl2, hk1, _, hc1, _, _, _⟩
    have h1mem : 1 ∈ p.parts := Multiset.count_pos.mp (by omega)
    have hs := congrArg Multiset.sum (Multiset.cons_erase h1mem)
    have hn2 := aqNoOpt_hn hp hlt
    rw [Multiset.sum_cons, p.parts_sum] at hs; omega

private theorem aqNoOptPart_parts {n : ℕ} (p : Nat.Partition (n - 1)) (hp : IsA2Partition p)
    (hlt : paramK p hp.isB2Partition < paramL p - 1) :
    (aqNoOptPart p hp hlt).parts = p.parts.erase 1 := rfl

private theorem aqNoOptPart_isB2 {n : ℕ} (p : Nat.Partition (n - 1)) (hp : IsA2Partition p)
    (hopt : hasOptTopEven p hp = false) (hlt : paramK p hp.isB2Partition < paramL p - 1) :
    IsB2Partition (aqNoOptPart p hp hlt) := by
  rcases isA2With_params hp with ⟨hl2, hk1, hkl, hc1, h2k, hbd, hodd⟩
  have hnot_top : 2 * paramL p - 2 ∉ p.parts := by
    dsimp [hasOptTopEven] at hopt
    rw [ite_eq_right (by omega), decide_eq_false_iff_not] at hopt
    exact hopt
  let q := aqNoOptPart p hp hlt
  have hqp : q.parts = p.parts.erase 1 := rfl
  refine ⟨paramL p - 1, paramK p hp.isB2Partition, by omega, hk1, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hqp, Multiset.count_erase_self, hc1]
  · rw [hqp]; exact (Multiset.mem_erase_of_ne (by omega)).mpr h2k
  · intro m hm hm1; rw [hqp] at hm
    have hm_p := Multiset.mem_of_mem_erase hm
    have hbdm := hbd m hm_p hm1
    have hne : m ≠ 2 * paramL p - 2 := fun h ↦ hnot_top (h ▸ hm_p)
    omega
  · intro m hm hm1 hodd_m; rw [hqp] at hm
    have hm_p := Multiset.mem_of_mem_erase hm
    rw [hqp, Multiset.count_erase_of_ne (by omega)]
    exact hodd m hm_p hm1 hodd_m

private theorem aqNoOptPart_nc {n : ℕ} (p : Nat.Partition (n - 1)) (hp : IsA2Partition p)
    (hlt : paramK p hp.isB2Partition < paramL p - 1) :
    nonCompulsoryCount (aqNoOptPart p hp hlt) = nonCompulsoryCount p := by
  have hqp : (aqNoOptPart p hp hlt).parts = p.parts.erase 1 := rfl
  have hfilt : (aqNoOptPart p hp hlt).parts.filter (1 < ·) = p.parts.filter (1 < ·) := by
    rw [hqp, multiset_filter_erase, Multiset.erase_of_notMem (by simp)]
  simp_rw [nonCompulsoryCount_def, partsGtOneCount_def]
  rw [hfilt]

private def bq2Part {n : ℕ} (hn : 2 ≤ n) (p : Nat.Partition (n - 2)) : Nat.Partition (n - 1) where
  parts := 1 ::ₘ p.parts
  parts_pos {x} hx := by
    rcases Multiset.mem_cons.mp hx with rfl | h
    · exact Nat.zero_lt_one
    · exact p.parts_pos h
  parts_sum := by rw [Multiset.sum_cons, p.parts_sum]; omega

private theorem bq2Part_parts {n : ℕ} (hn : 2 ≤ n) (p : Nat.Partition (n - 2)) :
    (bq2Part hn p).parts = 1 ::ₘ p.parts := rfl

private theorem bq2Part_isA2 {n : ℕ} (hn : 2 ≤ n) (p : Nat.Partition (n - 2))
    (hp : IsB2Partition p) : IsA2Partition (bq2Part hn p) := by
  rcases isB2With_params hp with ⟨hl2, hk1, hkl, hc1, h2k, hbd, hodd⟩
  let q := bq2Part hn p
  have hqp : q.parts = 1 ::ₘ p.parts := rfl
  refine ⟨paramL p + 1, paramK p hp, by omega, hk1, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hqp, Multiset.count_cons_self, hc1]; omega
  · rw [hqp]; exact Multiset.mem_cons_of_mem h2k
  · intro m hm hm1; rw [hqp] at hm
    rcases Multiset.mem_cons.mp hm with rfl | h
    · omega
    · have := hbd m h hm1; omega
  · intro m hm hm1 hodd_m; rw [hqp] at hm
    rcases Multiset.mem_cons.mp hm with rfl | h
    · omega
    · rw [hqp, Multiset.count_cons_of_ne (by omega)]
      exact hodd m h hm1 hodd_m

private theorem bq2Part_nc {n : ℕ} (hn : 2 ≤ n) (p : Nat.Partition (n - 2)) :
    nonCompulsoryCount (bq2Part hn p) = nonCompulsoryCount p := by
  have hqp : (bq2Part hn p).parts = 1 ::ₘ p.parts := rfl
  have hfilt : (bq2Part hn p).parts.filter (1 < ·) = p.parts.filter (1 < ·) := by
    rw [hqp, Multiset.filter_cons, ite_eq_right (by decide), zero_add]
  simp_rw [nonCompulsoryCount_def, partsGtOneCount_def]
  rw [hfilt]

/-- The explicit weight-preserving, sign-reversing involution of Section 3.3
proving equation (1.6). -/
@[nolint defsWithUnderscore]
def masterInvolution (n r : ℕ) : SignedAugmented n r → SignedAugmented n r
  | .posB1 p hp hr =>
    if htop : 2 * paramL p - 1 ∈ p.parts then
      .negAq (b1TopOdd_hn hp htop) (b1TopOddPart p hp htop)
        (b1TopOddPart_isA2 p hp htop) ((b1TopOddPart_nc p hp htop).trans hr)
    else
      .negA1 p (isA2_of_isB2_not_topOdd hp htop) hr
  | .negA1 p hp hr => .posB1 p hp.isB2Partition hr
  | .negAq hn p hp hr =>
    if hopt : hasOptTopEven p hp = true then
      .posB1 (aqOptTopEvenPart hn p hp hopt) (aqOptTopEvenPart_isB2 hn p hp hopt)
        ((aqOptTopEvenPart_nc hn p hp hopt).trans hr)
    else
      if hlt : paramK p hp.isB2Partition < paramL p - 1 then
        .posBq2 (aqNoOpt_hn hp hlt) (aqNoOptPart p hp hlt)
          (aqNoOptPart_isB2 p hp (Bool.eq_false_iff.mpr hopt) hlt)
          ((aqNoOptPart_nc p hp hlt).trans hr)
      else
        .negAq hn p hp hr
  | .posBq2 hn p hp hr =>
    .negAq (by omega) (bq2Part hn p) (bq2Part_isA2 hn p hp) ((bq2Part_nc hn p).trans hr)

/-- `masterInvolution` is an involution (`f (f x) = x`) for all `n, r : ℕ`. -/
theorem masterInvolution_involutive (n r : ℕ) : Function.Involutive (masterInvolution n r) := by
  intro x; cases x with
  | posB1 p hp hr =>
    dsimp only [masterInvolution]; by_cases htop : 2 * paramL p - 1 ∈ p.parts
    · rw [dite_eq_left htop]
      set q := b1TopOddPart p hp htop
      have hqp : q.parts = (2 * paramL p - 2) ::ₘ p.parts.erase (2 * paramL p - 1) := rfl
      have hqa : IsA2Partition q := b1TopOddPart_isA2 p hp htop
      rcases isB2With_params hp with ⟨hl2, hk1, hkl, hc1, h2k, hbd, hodd⟩
      have hlk_q := isA2With_params hqa
      have hlp : paramL q = paramL p := by
        dsimp [paramL]; rw [hqp, Multiset.count_cons_of_ne (by omega),
          Multiset.count_erase_of_ne (by omega)]
      have hkp : paramK q hqa.isB2Partition = paramK p hp := by
        have hco : p.parts.count (2 * paramL p - 1) = 1 :=
          hodd (2 * paramL p - 1) htop (by omega) ⟨paramL p - 1, by omega⟩
        have h1 : IsB2PartitionWith (paramL p) (paramK p hp) q := by
          have hqc1 : q.parts.count 1 = paramL p - 1 := by
            rw [hqp, Multiset.count_cons_of_ne (by omega), Multiset.count_erase_of_ne (by omega),
              hc1]
          have hq_mem_2k : 2 * paramK p hp ∈ q.parts := by
            rw [hqp]; rcases eq_or_ne (paramK p hp) (paramL p - 1) with hk | hk
            · rw [show 2 * paramK p hp = 2 * paramL p - 2 by omega]
              exact Multiset.mem_cons_self _ _
            · exact Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne (by omega)).mpr h2k)
          refine ⟨hl2, hk1, hkl, hqc1, hq_mem_2k, fun m hm hm1 ↦ ?_, ?_⟩
          · rw [hqp] at hm; rcases Multiset.mem_cons.mp hm with rfl | h3
            · omega
            · exact ⟨(hbd m (Multiset.mem_of_mem_erase h3) hm1).1,
                (hbd m (Multiset.mem_of_mem_erase h3) hm1).2⟩
          · intro m hm hm1 hodd_m; rw [hqp] at hm
            rcases Multiset.mem_cons.mp hm with rfl | h3
            · exact absurd hodd_m (Nat.not_odd_iff_even.mpr ⟨paramL p - 1, by omega⟩)
            · obtain ⟨hm_p, hm_ne⟩ := mem_erase_of_count_eq_one hco h3
              have hne2 : m ≠ 2 * paramL p - 2 := fun h ↦
                (Nat.not_odd_iff_even.mpr ⟨paramL p - 1, by omega⟩) (h ▸ hodd_m)
              rw [hqp, Multiset.count_cons_of_ne hne2, Multiset.count_erase_of_ne hm_ne]
              exact hodd m hm_p hm1 hodd_m
        exact (hlk_q.isB2PartitionWith.unique_params h1).2
      have hopt : hasOptTopEven q hqa = true := by
        dsimp [hasOptTopEven]; rw [hlp, hkp]; split_ifs with hlk1
        · rw [decide_eq_true_eq, hqp, show 2 * paramL p - 2 = 2 * paramK p hp by omega,
            Multiset.count_cons_self, Multiset.count_erase_of_ne (by omega)]
          have := Multiset.one_le_count_iff_mem.mpr h2k; omega
        · rw [decide_eq_true_eq, hqp]; exact Multiset.mem_cons_self _ _
      dsimp only [masterInvolution]; rw [dite_eq_left hopt]
      congr 1; apply Nat.Partition.ext
      rw [aqOptTopEvenPart_parts, hlp, hqp, Multiset.erase_cons_head, Multiset.cons_erase htop]
    · rw [dite_eq_right htop]
  | negA1 p hp hr =>
    dsimp only [masterInvolution]
    have hnot : 2 * paramL p - 1 ∉ p.parts := fun hmem ↦ by
      have hlk := isA2With_params hp
      have hl2 := hlk.1
      have := (hlk.2.2.2.2.2.1 (2 * paramL p - 1) hmem (by omega)).2
      omega
    rw [dite_eq_right hnot]
  | negAq hn p hp hr =>
    dsimp only [masterInvolution]; by_cases hopt : hasOptTopEven p hp = true
    · rw [dite_eq_left hopt]
      set q := aqOptTopEvenPart hn p hp hopt
      have hqp : q.parts = (2 * paramL p - 1) ::ₘ p.parts.erase (2 * paramL p - 2) := rfl
      have hlk_p := isA2With_params hp
      have hl2 := hlk_p.1
      have hlp : paramL q = paramL p := by
        dsimp [paramL]; rw [hqp, Multiset.count_cons_of_ne (by omega),
          Multiset.count_erase_of_ne (by omega)]
      have htop : 2 * paramL q - 1 ∈ q.parts := by
        rw [hlp, hqp]; exact Multiset.mem_cons_self _ _
      dsimp only [masterInvolution]; rw [dite_eq_left htop]
      have hmem := hasOptTopEven_mem hp hopt
      congr 1; apply Nat.Partition.ext
      rw [b1TopOddPart_parts, hlp, hqp, Multiset.erase_cons_head, Multiset.cons_erase hmem]
    · rw [dite_eq_right hopt]; by_cases hlt : paramK p hp.isB2Partition < paramL p - 1
      · rw [dite_eq_left hlt]
        set q := aqNoOptPart p hp hlt
        have hqp : q.parts = p.parts.erase 1 := rfl
        have hlk_p := isA2With_params hp
        have hl2 := hlk_p.1; have hc1 := hlk_p.2.2.2.1
        have h1mem : 1 ∈ p.parts := Multiset.count_pos.mp (by omega)
        dsimp only [masterInvolution]
        congr 1; apply Nat.Partition.ext; rw [bq2Part_parts, hqp, Multiset.cons_erase h1mem]
      · rw [dite_eq_right hlt]; dsimp only [masterInvolution]
        rw [dite_eq_right hopt, dite_eq_right hlt]
  | posBq2 hn p hp hr =>
    dsimp only [masterInvolution]
    set q := bq2Part hn p
    have hqp : q.parts = 1 ::ₘ p.parts := rfl
    have hqa : IsA2Partition q := bq2Part_isA2 hn p hp
    rcases isB2With_params hp with ⟨hl2, hk1, hkl, hc1, h2k, hbd, hodd⟩
    have hlk_q := isA2With_params hqa
    have hlq : paramL q = paramL p + 1 := by
      dsimp [paramL]; rw [hqp, Multiset.count_cons_self]
    have hkq : paramK q hqa.isB2Partition = paramK p hp := by
      have h1 : IsB2PartitionWith (paramL p + 1) (paramK p hp) q := by
        refine ⟨by omega, hk1, by omega, ?_, ?_, ?_, ?_⟩
        · rw [hqp, Multiset.count_cons_self, hc1]; omega
        · rw [hqp]; exact Multiset.mem_cons_of_mem h2k
        · intro m hm hm1; rw [hqp] at hm; rcases Multiset.mem_cons.mp hm with rfl | hm'
          · omega
          · have := hbd m hm' hm1; omega
        · intro m hm hm1 hodd_m; rw [hqp] at hm; rcases Multiset.mem_cons.mp hm with rfl | hm'
          · omega
          · rw [hqp, Multiset.count_cons_of_ne (by omega)]
            exact hodd m hm' hm1 hodd_m
      exact (hlk_q.isB2PartitionWith.unique_params h1).2
    have hlt : paramK q hqa.isB2Partition < paramL q - 1 := by rw [hlq, hkq]; omega
    have hopt_not : ¬ hasOptTopEven q hqa = true := by
      dsimp [hasOptTopEven]; rw [hlq, hkq, ite_eq_right (by omega), decide_eq_true_eq, hqp]
      intro hmem; rcases Multiset.mem_cons.mp hmem with h1 | hm'
      · omega
      · have := (hbd _ hm' (by omega)).2; omega
    rw [dite_eq_right hopt_not, dite_eq_left hlt]
    congr 1; apply Nat.Partition.ext; rw [aqNoOptPart_parts, hqp, Multiset.erase_cons_head]

/-- `masterInvolution` reverses signs on every non-fixed point. -/
theorem masterInvolution_sign_reversing {n r : ℕ} {x : SignedAugmented n r}
    (hx : masterInvolution n r x ≠ x) :
    (masterInvolution n r x).sign = -x.sign := by
  cases x with
  | posB1 p hp hr =>
    dsimp only [masterInvolution]; split_ifs <;> simp
  | posBq2 hn p hp hr =>
    dsimp only [masterInvolution]; simp
  | negA1 p hp hr =>
    dsimp only [masterInvolution]; simp
  | negAq hn p hp hr =>
    dsimp only [masterInvolution] at hx ⊢
    by_cases hopt : hasOptTopEven p hp = true
    · rw [dite_eq_left hopt]; simp
    · rw [dite_eq_right hopt] at hx ⊢
      by_cases hlt : paramK p hp.isB2Partition < paramL p - 1
      · rw [dite_eq_left hlt]; simp
      · rw [dite_eq_right hlt] at hx; exact absurd rfl hx

private theorem fixed_boundary_partition {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1) :
    let k := (n - 1) / 3
    ∃ p : Nat.Partition (n - 1),
      p.parts = Multiset.replicate k 1 + {2 * k} ∧ IsA2Partition p ∧ nonCompulsoryCount p = 0 := by
  set k := (n - 1) / 3
  have hk1 : 1 ≤ k := by omega
  have hsum : (Multiset.replicate k 1 + ({2 * k} : Multiset ℕ)).sum = n - 1 := by
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
      Multiset.sum_singleton]; omega
  let p : Nat.Partition (n - 1) :=
    { parts := Multiset.replicate k 1 + {2 * k}
      parts_pos {x} hx := by
        rcases Multiset.mem_add.mp hx with h1 | h2
        · rw [(Multiset.mem_replicate.mp h1).2]; exact Nat.zero_lt_one
        · rw [Multiset.mem_singleton.mp h2]; omega
      parts_sum := hsum }
  have hpp : p.parts = Multiset.replicate k 1 + {2 * k} := rfl
  have hpa : IsA2PartitionWith (k + 1) k p := by
    refine ⟨by omega, hk1, by omega, ?_, ?_, ?_, ?_⟩
    · rw [hpp, Multiset.count_add, Multiset.count_replicate, ite_eq_left rfl,
        Multiset.count_singleton, ite_eq_right (by omega), add_zero]; omega
    · rw [hpp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
    · intro m hm hm1; rw [hpp] at hm; rcases Multiset.mem_add.mp hm with h1 | h2
      · rw [(Multiset.mem_replicate.mp h1).2] at hm1; omega
      · rw [Multiset.mem_singleton.mp h2]; omega
    · intro m hm hm1 hodd; rw [hpp] at hm; rcases Multiset.mem_add.mp hm with h1 | h2
      · rw [(Multiset.mem_replicate.mp h1).2] at hm1; omega
      · rw [Multiset.mem_singleton.mp h2] at hodd
        exact absurd hodd (Nat.not_odd_iff_even.mpr ⟨k, by omega⟩)
  have hnc : nonCompulsoryCount p = 0 := by
    rw [nonCompulsoryCount_def, partsGtOneCount_def]
    have hf : p.parts.filter (1 < ·) = {2 * k} := by
      rw [hpp, Multiset.filter_add, multiset_filter_gt_one_replicate_one, zero_add,
        multiset_filter_gt_one_of_forall fun x hx ↦ by rw [Multiset.mem_singleton.mp hx]; omega]
    rw [hf, Multiset.card_singleton]
  exact ⟨p, rfl, ⟨k + 1, k, hpa⟩, hnc⟩

/-- Exact characterization of the fixed points of `masterInvolution n r`: they are precisely the
boundary partitions `(2k, 1^k)` with marker `q`, occurring iff `r = 0 ∧ 4 ≤ n ∧ n % 3 = 1` (and
empty otherwise). -/
theorem masterInvolution_fixedPoints (n r : ℕ) :
    ((Finset.univ.filter fun x : SignedAugmented n r ↦ masterInvolution n r x = x).card =
      if r = 0 ∧ 4 ≤ n ∧ n % 3 = 1 then 1 else 0) ∧
    ∀ x : SignedAugmented n r, masterInvolution n r x = x ↔
      ∃ hn : 1 ≤ n, ∃ (p : Nat.Partition (n - 1)) (hp : IsA2Partition p)
        (hr' : nonCompulsoryCount p = r),
        x = .negAq hn p hp hr' ∧ r = 0 ∧ 4 ≤ n ∧ n % 3 = 1 ∧
        p.parts = Multiset.replicate ((n - 1) / 3) 1 + {2 * ((n - 1) / 3)} := by
  have hchar : ∀ x : SignedAugmented n r, masterInvolution n r x = x ↔
      ∃ hn : 1 ≤ n, ∃ (p : Nat.Partition (n - 1)) (hp : IsA2Partition p)
        (hr' : nonCompulsoryCount p = r),
        x = .negAq hn p hp hr' ∧ r = 0 ∧ 4 ≤ n ∧ n % 3 = 1 ∧
        p.parts = Multiset.replicate ((n - 1) / 3) 1 + {2 * ((n - 1) / 3)} := by
    intro x; constructor
    · intro hfix; cases x with
      | posB1 p hp hr =>
        have hne : masterInvolution n r (.posB1 p hp hr) ≠ .posB1 p hp hr := by
          dsimp only [masterInvolution]; split_ifs <;> simp
        exact absurd hfix hne
      | posBq2 hn p hp hr =>
        have hne : masterInvolution n r (.posBq2 hn p hp hr) ≠ .posBq2 hn p hp hr := by
          dsimp only [masterInvolution]; simp
        exact absurd hfix hne
      | negA1 p hp hr =>
        have hne : masterInvolution n r (.negA1 p hp hr) ≠ .negA1 p hp hr := by
          dsimp only [masterInvolution]; simp
        exact absurd hfix hne
      | negAq hn p hp hr =>
        have hopt : ¬ hasOptTopEven p hp = true := fun h ↦ by
          dsimp only [masterInvolution] at hfix; rw [dite_eq_left h] at hfix; cases hfix
        have hlt : ¬ paramK p hp.isB2Partition < paramL p - 1 := fun h ↦ by
          dsimp only [masterInvolution] at hfix
          rw [dite_eq_right hopt, dite_eq_left h] at hfix; cases hfix
        rcases isA2With_params hp with ⟨hl2, hk1, hkl, hc1, h2k, hbd, _⟩
        have hleq : paramL p = paramK p hp.isB2Partition + 1 := by omega
        have hcnt2k : p.parts.count (2 * paramK p hp.isB2Partition) = 1 := by
          dsimp [hasOptTopEven] at hopt
          rw [ite_eq_left hleq, decide_eq_true_eq] at hopt
          have := Multiset.one_le_count_iff_mem.mpr h2k; omega
        set k := paramK p hp.isB2Partition
        have hfilt : p.parts.filter (1 < ·) = {2 * k} := by
          rw [Multiset.ext]; intro m; rw [Multiset.count_filter, Multiset.count_singleton]
          by_cases hm : 1 < m
          · rw [ite_eq_left hm]; by_cases hm2k : m = 2 * k
            · subst hm2k; simp [hcnt2k]
            · rw [ite_eq_right hm2k, Multiset.count_eq_zero]
              intro hmem; have hbdm := hbd m hmem hm; omega
          · rw [ite_eq_right hm, ite_eq_right (by omega)]
        have hparts : p.parts = Multiset.replicate k 1 + {2 * k} := by
          rw [multiset_replicate_one_add_gt_one p, hc1, hleq, Nat.add_sub_cancel, hfilt]
        have hr0 : r = 0 := by
          rw [← hr, nonCompulsoryCount_def, partsGtOneCount_def, hfilt, Multiset.card_singleton]
        have hsum : n - 1 = 3 * k := by
          have hs := congrArg Multiset.sum hparts; rw [p.parts_sum, Multiset.sum_add,
            Multiset.sum_replicate, smul_eq_mul, mul_one, Multiset.sum_singleton] at hs; omega
        have hkeq : k = (n - 1) / 3 := by omega
        exact ⟨hn, p, hp, hr, rfl, hr0, by omega, by omega, hkeq ▸ hparts⟩
    · rintro ⟨hn, p, hp, hr', rfl, rfl, hn4, hmod, hparts⟩
      have hlk := isA2With_params hp; set k := (n - 1) / 3
      have hk1 : 1 ≤ k := by omega
      have hc1 : paramL p = k + 1 := by
        dsimp [paramL]; rw [hparts, Multiset.count_add, Multiset.count_replicate, ite_eq_left rfl,
          Multiset.count_singleton, ite_eq_right (by omega), add_zero]
      have hk_eq : paramK p hp.isB2Partition = k := by
        have hfilt : p.parts.filter (1 < ·) = {2 * k} := by
          rw [hparts, Multiset.filter_add, multiset_filter_gt_one_replicate_one, zero_add,
            multiset_filter_gt_one_of_forall fun x hx ↦ by rw [Multiset.mem_singleton.mp hx]; omega]
        dsimp [paramK]
        rw [multisetMin_eq _ (by rw [hfilt]; exact Multiset.mem_singleton_self _) fun x hx ↦ by
          rw [hfilt, Multiset.mem_singleton] at hx; omega]
        omega
      have hopt : ¬ hasOptTopEven p hp = true := by
        dsimp [hasOptTopEven]; rw [hc1, hk_eq, ite_eq_left rfl, decide_eq_true_eq, hparts,
          Multiset.count_add, Multiset.count_replicate, ite_eq_right (by omega),
          Multiset.count_singleton_self]; decide
      have hlt : ¬ paramK p hp.isB2Partition < paramL p - 1 := by rw [hc1, hk_eq]; omega
      dsimp only [masterInvolution]; rw [dite_eq_right hopt, dite_eq_right hlt]
  refine ⟨?_, hchar⟩
  by_cases hcond : r = 0 ∧ 4 ≤ n ∧ n % 3 = 1
  · rw [ite_eq_left hcond]
    obtain ⟨p0, hp0_parts, hp0_a2, hp0_nc⟩ := fixed_boundary_partition hcond.2.1 hcond.2.2
    let x0 : SignedAugmented n r := .negAq (by omega) p0 hp0_a2 (hp0_nc.trans hcond.1.symm)
    have hsing : Finset.univ.filter (fun x : SignedAugmented n r ↦ masterInvolution n r x = x) =
        {x0} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hchar]
      constructor
      · rintro ⟨hn, p, hp, hr', rfl, _, _, _, hparts⟩
        congr 1; exact Nat.Partition.ext (hparts.trans hp0_parts.symm)
      · rintro rfl; exact ⟨by omega, p0, hp0_a2, hp0_nc.trans hcond.1.symm, rfl, hcond.1,
          hcond.2.1, hcond.2.2, hp0_parts⟩
    simp [hsing]
  · rw [ite_eq_right hcond, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; rw [Finset.mem_filter, hchar] at hx
    obtain ⟨_, _, _, _, _, hr0, hn4, hmod, _⟩ := hx.2; exact hcond ⟨hr0, hn4, hmod⟩

private theorem sum_sign_eq_sum_fixedPoints {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (s : α → ℤ) (hf : Function.Involutive f)
    (hs : ∀ x, f x ≠ x → s (f x) = -s x) :
    (∑ x : α, s x) = ∑ x ∈ Finset.univ.filter (fun x ↦ f x = x), s x := by
  let F := Finset.univ.filter (fun x : α ↦ f x = x)
  let T := Finset.univ.filter (fun x : α ↦ f x ≠ x)
  have hsplit : (∑ x : α, s x) = (∑ x ∈ F, s x) + ∑ x ∈ T, s x := by
    have hd : Disjoint F T := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : F ∪ T = Finset.univ := by
      ext x; simp only [F, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : f x = x <;> simp [h]
    rw [← Finset.sum_union hd, hu]
  have hT : (∑ x ∈ T, s x) = -∑ x ∈ T, s x := by
    calc (∑ x ∈ T, s x) = ∑ x ∈ T, s (f x) := by
          refine Finset.sum_bij (fun x _ ↦ f x)
            (fun x hx ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_filter.mp hx).2 (hf.injective h)⟩)
            (fun _ _ _ _ h ↦ hf.injective h)
            (fun y hy ↦ ⟨f y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
              (Finset.mem_filter.mp hy).2 (by rw [← h, hf y])⟩, hf y⟩)
            (fun x _ ↦ congrArg s (hf x).symm)
      _ = ∑ x ∈ T, (-s x) := Finset.sum_congr rfl fun x hx ↦ hs x (Finset.mem_filter.mp hx).2
      _ = -∑ x ∈ T, s x := by rw [Finset.sum_neg_distrib]
  have hT0 : ∑ x ∈ T, s x = 0 := by omega
  rw [hsplit, hT0, add_zero]

/-- Coefficient-level master relation proved purely combinatorially from `masterInvolution`. -/
theorem master_coeff_relation_combinatorial (n r : ℕ) :
    (b2Refined n r : ℤ) + (if 2 ≤ n then (b2Refined (n - 2) r : ℤ) else 0) -
      ((a2Refined n r : ℤ) + (if 1 ≤ n then (a2Refined (n - 1) r : ℤ) else 0)) =
    if r = 0 ∧ 4 ≤ n ∧ n % 3 = 1 then -1 else 0 := by
  rw [← sum_sign_signedAugmented,
    sum_sign_eq_sum_fixedPoints (masterInvolution n r) SignedAugmented.sign
      (masterInvolution_involutive n r) (fun _ hx ↦ masterInvolution_sign_reversing hx)]
  obtain ⟨hcard, hchar⟩ := masterInvolution_fixedPoints n r
  by_cases hcond : r = 0 ∧ 4 ≤ n ∧ n % 3 = 1
  · rw [ite_eq_left hcond] at hcard ⊢
    obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hcard
    rw [hx0, Finset.sum_singleton]
    have hx0_mem : x0 ∈ Finset.univ.filter (fun x : SignedAugmented n r ↦
        masterInvolution n r x = x) := hx0 ▸ Finset.mem_singleton_self x0
    obtain ⟨hn, p, hp, hr', rfl, _, _, _, _⟩ := (hchar x0).mp (Finset.mem_filter.mp hx0_mem).2
    rfl
  · rw [ite_eq_right hcond] at hcard ⊢
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]

/-- Involutive combinatorial proof of the bivariate master identity:
`(1 - q^3) ((1 + q^2) ℬ(z, q) - (1 + q) 𝒜(z, q)) = -q^4` in `ℤ[z]⟦q⟧`. -/
theorem master_bivariate_formal_combinatorial :
    (1 - PowerSeries.X ^ 3) *
      ((1 + PowerSeries.X ^ 2) * calB - (1 + PowerSeries.X) * calA) =
    -PowerSeries.X ^ 4 := by
  set D : PowerSeries (Polynomial ℤ) :=
    (1 + PowerSeries.X ^ 2) * calB - (1 + PowerSeries.X) * calA
  have hD : ∀ n r, (PowerSeries.coeff n D).coeff r =
      if r = 0 ∧ 4 ≤ n ∧ n % 3 = 1 then -1 else 0 := fun n r ↦ by
    dsimp [D]
    rw [map_sub, Polynomial.coeff_sub, coeff_coeff_one_add_X_pow_mul 2,
      show (1 + PowerSeries.X : PowerSeries (Polynomial ℤ)) = 1 + PowerSeries.X ^ 1 by
        rw [pow_one],
      coeff_coeff_one_add_X_pow_mul 1]
    simp_rw [coeff_coeff_calB, coeff_coeff_calA]
    exact master_coeff_relation_combinatorial n r
  ext n r
  rw [sub_mul, one_mul, map_sub, Polynomial.coeff_sub, PowerSeries.coeff_X_pow_mul',
    map_neg, Polynomial.coeff_neg, PowerSeries.coeff_X_pow]
  by_cases hn3 : 3 ≤ n
  · rw [ite_eq_left hn3, hD n r, hD (n - 3) r]
    by_cases hr0 : r = 0
    · subst hr0; by_cases hn4 : n = 4
      · subst hn4; simp
      · rw [ite_eq_right hn4, Polynomial.coeff_zero, neg_zero]
        have hiff : (0 = 0 ∧ 4 ≤ n ∧ n % 3 = 1) ↔ (0 = 0 ∧ 4 ≤ n - 3 ∧ (n - 3) % 3 = 1) := by
          have hmod : n % 3 = (n - 3) % 3 := by
            conv_lhs => rw [show n = (n - 3) + 3 by omega, Nat.add_mod_right]
          omega
        by_cases hc : 0 = 0 ∧ 4 ≤ n ∧ n % 3 = 1
        · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), sub_self]
        · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc (hiff.mpr h)), sub_zero]
    · rw [ite_eq_right (fun h ↦ hr0 h.1), ite_eq_right (fun h ↦ hr0 h.1), sub_zero]
      split_ifs with hn4
      · simp [Polynomial.coeff_one, hr0]
      · simp
  · rw [ite_eq_right hn3, Polynomial.coeff_zero, sub_zero, hD n r,
      ite_eq_right (fun h ↦ hn3 (by omega : 3 ≤ n)),
      ite_eq_right (fun h ↦ hn3 (by omega : 3 ≤ n)), Polynomial.coeff_zero, neg_zero]

end Section33

end Papers.arxiv_2606_11011
