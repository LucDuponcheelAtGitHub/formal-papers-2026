module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Eisenbrand, Samuel Fiorini, Lars
   Rohwedder, and Jiaye Wei, "Polyhedral extended formulations that approximate the Gomory
   closure for packing problems", arXiv:2607.09222 (v1), https://arxiv.org/abs/2607.09222.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.TreeProtocol
public import Papers.arxiv_2607_09222.Averaging

import Mathlib.Data.Nat.Log

/-!
# Generalized Yannakakis Deterministic Communication Protocol for Small-RHS Cuts

This module formalizes the deterministic communication protocol of Eisenbrand, Fiorini, Rohwedder,
and Wei for computing the slack `δ - cᵀ z` of valid small-right-hand-side packing inequalities
`cᵀ x ≤ δ` (`δ ≤ δ_max`) on binary integer solutions using `CommunicationComplexity.CommTree`:

- **Forcing sets, tight sets, and downward-closed feasible supports**:
  `forcingSet`, `forcingCard`, `IsTightSet`, `IsDownwardClosedSupports`, `feasibleSupports`,
  together with cardinality bounds (`IsTightSet.card_le`), disjointness with feasible supersets
  (`disjoint_forcingSet_of_subset`), and containment of residual positive-weight coordinates in the
  forcing set (`IsTightSet.diff_subset_forcingSet`).
- **Combinatorial rectangle decomposition on `CommunicationComplexity.CommTree`**:
  `commTree_reachLabel_eq_sum_leafRegions`, decomposing `((T.reachLabel a b : ℕ) : ℝ)` over
  `T.leafRegions` (`T.numLeaves ≤ 2 ^ T.depth`).
- **Generalized Yannakakis protocol (Rules 1–4) and step API**:
  `yannakakisProtocol`, invariance of Bob's input outside `J` (`yannakakisProtocol_eval_inter_eq`),
  and exact evaluation and depth step lemmas (`yannakakisProtocol_eval_zero`,
  `yannakakisProtocol_eval_card_le_two`, `yannakakisProtocol_eval_rule2`,
  `yannakakisProtocol_eval_rule3`, `yannakakisProtocol_eval_rule4`, `yannakakisProtocol_depth_zero`,
  `yannakakisProtocol_depth_card_le_two`, `yannakakisProtocol_depth_step`).

## Main declarations

- `Papers.«arxiv-2607.09222».forcingSet`, `Papers.«arxiv-2607.09222».forcingCard`,
  `Papers.«arxiv-2607.09222».IsTightSet`, `Papers.«arxiv-2607.09222».IsDownwardClosedSupports`,
  `Papers.«arxiv-2607.09222».feasibleSupports`
- `Papers.«arxiv-2607.09222».commTree_reachLabel_eq_sum_leafRegions`
- `Papers.«arxiv-2607.09222».AliceInput`, `Papers.«arxiv-2607.09222».BobInput`,
  `Papers.«arxiv-2607.09222».yannakakisProtocol`,
  `Papers.«arxiv-2607.09222».yannakakisProtocol_eval_inter_eq`,
  `Papers.«arxiv-2607.09222».yannakakisProtocol_eval_rule2`,
  `Papers.«arxiv-2607.09222».yannakakisProtocol_eval_rule3`,
  `Papers.«arxiv-2607.09222».yannakakisProtocol_eval_rule4`,
  `Papers.«arxiv-2607.09222».yannakakisProtocol_depth_step`

## Source correspondence

Formalizes the deterministic communication protocol from `main/`:

- Forcing sets, tight sets, communication-tree rectangle decomposition, and Rules 1–4 of the
  generalized Yannakakis protocol (`main/extended_formulations_small_rhs.tex`, lines 12–63,
  Lemma 11): `forcingSet`, `forcingCard`, `IsTightSet`,
  `commTree_reachLabel_eq_sum_leafRegions`, `yannakakisProtocol`, and its step lemmas.

-/

public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2607_09222

open CommunicationComplexity

/-! ### Forcing sets, tight sets, and downward-closed binary supports -/

section ForcingAndTight

/-- The forcing set of `S` relative to active variables `J` and feasible binary supports `ℱ`:
all `j' ∈ J` that vanish in every feasible support `B ∈ ℱ` containing `S`. -/
@[expose] def forcingSet {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) : Finset (Fin n) :=
  J.filter fun j' ↦ ∀ B ∈ ℱ, S ⊆ B → j' ∉ B

/-- Definitional equality for `forcingSet`. -/
lemma forcingSet_def {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) :
    forcingSet J ℱ S = J.filter fun j' ↦ ∀ B ∈ ℱ, S ⊆ B → j' ∉ B := rfl

/-- Membership in `forcingSet J ℱ S`. -/
@[simp, grind =]
lemma mem_forcingSet_iff {n : ℕ} {J : Finset (Fin n)} {ℱ : Finset (Finset (Fin n))}
    {S : Finset (Fin n)} {j' : Fin n} :
    j' ∈ forcingSet J ℱ S ↔ j' ∈ J ∧ ∀ B ∈ ℱ, S ⊆ B → j' ∉ B := by
  simp [forcingSet]

/-- Every forcing set is a subset of the active variable set `J`. -/
lemma forcingSet_subset {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) : forcingSet J ℱ S ⊆ J :=
  Finset.filter_subset _ _

/-- The cardinality of `forcingSet J ℱ S`. -/
@[expose] def forcingCard {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) : ℕ :=
  (forcingSet J ℱ S).card

/-- Definitional equality for `forcingCard`. -/
lemma forcingCard_def {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) : forcingCard J ℱ S = (forcingSet J ℱ S).card := rfl

/-- `forcingCard J ℱ S` is at most `J.card`. -/
lemma forcingCard_le_card {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) : forcingCard J ℱ S ≤ J.card :=
  Finset.card_le_card (forcingSet_subset J ℱ S)

/-- If `S ⊆ B` and `B ∈ ℱ`, then `forcingSet J ℱ S` is disjoint from `B`. -/
lemma disjoint_forcingSet_of_subset {n : ℕ} {J : Finset (Fin n)} {ℱ : Finset (Finset (Fin n))}
    {S B : Finset (Fin n)} (hSB : S ⊆ B) (hB : B ∈ ℱ) :
    Disjoint (forcingSet J ℱ S) B := by
  rw [Finset.disjoint_left]
  intro j' hj' hj'B
  exact (mem_forcingSet_iff.mp hj').2 B hB hSB hj'B

/-- A subset `S` is **tight** for Alice's inequality `cᵀ x ≤ δ` on active variables `J` and feasible
supports `ℱ` if `S ⊆ {j ∈ J | 0 < c j}`, `∑ j ∈ S, c j = δ`, and `S ∈ ℱ`. -/
@[expose] def IsTightSet {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (c : Fin n → ℕ) (δ : ℕ) (S : Finset (Fin n)) : Prop :=
  S ⊆ (J.filter fun j ↦ 0 < c j) ∧ (∑ j ∈ S, c j = δ) ∧ S ∈ ℱ

/-- Definitional equality for `IsTightSet`. -/
lemma isTightSet_def {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (c : Fin n → ℕ) (δ : ℕ) (S : Finset (Fin n)) :
    IsTightSet J ℱ c δ S ↔
      S ⊆ (J.filter fun j ↦ 0 < c j) ∧ (∑ j ∈ S, c j = δ) ∧ S ∈ ℱ := Iff.rfl

/-- Every tight set `S` has cardinality at most `δ`. -/
lemma IsTightSet.card_le {n : ℕ} {J : Finset (Fin n)} {ℱ : Finset (Finset (Fin n))}
    {c : Fin n → ℕ} {δ : ℕ} {S : Finset (Fin n)} (hS : IsTightSet J ℱ c δ S) :
    S.card ≤ δ := by
  calc
    S.card = ∑ _j ∈ S, 1 := by simp
    _ ≤ ∑ j ∈ S, c j := Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp (hS.1 hj)).2
    _ = δ := hS.2.1

/-- For a valid inequality `∑ j ∈ Y ∩ J, c j ≤ δ` (`Y ∈ ℱ`), every positive-weight active
coordinate outside a tight set `S` belongs to `forcingSet J ℱ S`. -/
lemma IsTightSet.diff_subset_forcingSet {n : ℕ} {J : Finset (Fin n)}
    {ℱ : Finset (Finset (Fin n))} {c : Fin n → ℕ} {δ : ℕ}
    (hvalid : ∀ Y ∈ ℱ, ∑ j ∈ Y ∩ J, c j ≤ δ) {S : Finset (Fin n)}
    (hS : IsTightSet J ℱ c δ S) :
    (J.filter fun j ↦ 0 < c j) \ S ⊆ forcingSet J ℱ S := by
  intro j' hj'
  rcases Finset.mem_sdiff.mp hj' with ⟨hj'K, hj'S⟩
  rcases Finset.mem_filter.mp hj'K with ⟨hj'J, hcj'⟩
  refine mem_forcingSet_iff.mpr ⟨hj'J, fun Y hY hSY hj'Y ↦ ?_⟩
  have hins_sub : insert j' S ⊆ Y ∩ J := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact Finset.mem_inter.mpr ⟨hj'Y, hj'J⟩
    · exact Finset.mem_inter.mpr ⟨hSY huS, (Finset.mem_filter.mp (hS.1 huS)).1⟩
  have hsum_gt : δ < ∑ u ∈ insert j' S, c u := by
    rw [Finset.sum_insert hj'S, hS.2.1]
    omega
  have hsum_le : ∑ u ∈ insert j' S, c u ≤ δ :=
    (Finset.sum_le_sum_of_subset hins_sub).trans (hvalid Y hY)
  omega

/-- A family `ℱ` of supports is downward-closed if every subset of a member of `ℱ` lies in `ℱ`. -/
@[expose] def IsDownwardClosedSupports {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃Y Y' : Finset (Fin n)⦄, Y ∈ ℱ → Y' ⊆ Y → Y' ∈ ℱ

/-- Definitional equality for `IsDownwardClosedSupports`. -/
lemma isDownwardClosedSupports_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    IsDownwardClosedSupports ℱ ↔ ∀ ⦃Y Y' : Finset (Fin n)⦄, Y ∈ ℱ → Y' ⊆ Y → Y' ∈ ℱ := Iff.rfl

/-- The finite set of binary supports `B : Finset (Fin n)` whose incidence vector lies in
`packingPolyhedron A b`. -/
noncomputable def feasibleSupports {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun B : Finset (Fin n) ↦
    (fun j : Fin n ↦ if j ∈ B then (1 : ℝ) else 0) ∈ packingPolyhedron A b

/-- Membership in `feasibleSupports A b`. -/
@[simp, grind =]
lemma mem_feasibleSupports_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {B : Finset (Fin n)} :
    B ∈ feasibleSupports A b ↔
      (fun j : Fin n ↦ if j ∈ B then (1 : ℝ) else 0) ∈ packingPolyhedron A b := by
  classical
  simp [feasibleSupports]

/-- For a nonnegative packing matrix `A`, `feasibleSupports A b` is downward-closed. -/
lemma isDownwardClosedSupports_feasibleSupports {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (b : Fin m → ℝ) :
    IsDownwardClosedSupports (feasibleSupports A b) := by
  intro Y Y' hY hY'
  rw [mem_feasibleSupports_iff] at hY ⊢
  refine isDownwardMonotone_packingPolyhedron hA b hY (fun j ↦ ?_) (fun j ↦ ?_)
  · split_ifs <;> norm_num
  · by_cases hj' : j ∈ Y'
    · simp [hj', hY' hj']
    · simp only [hj', ↓reduceIte]; split_ifs <;> norm_num

end ForcingAndTight

/-! ### Combinatorial rectangle decomposition on `CommunicationComplexity.CommTree` -/

section ProtocolTree

/-- **Combinatorial rectangle decomposition.** For any communication tree `T : CommTree α β ℕ`,
its output `((T.reachLabel a b : ℕ) : ℝ)` decomposes as a sum of `T.numLeaves` (`≤ 2 ^ T.depth`)
rank-`1` nonnegative rectangle indicators over `T.leafRegions`. -/
theorem commTree_reachLabel_eq_sum_leafRegions {α β : Type*} (T : CommTree α β ℕ)
    (a : α) (b : β) :
    ((T.reachLabel a b : ℕ) : ℝ) =
      ∑ idx : Fin T.numLeaves,
        Set.indicator (T.leafRegions idx).1 (fun _ ↦ ((T.leafRegions idx).2.2 : ℝ)) a *
          Set.indicator (T.leafRegions idx).2.1 (fun _ ↦ (1 : ℝ)) b := by
  classical
  obtain ⟨idx₀, ⟨ha₀, hb₀⟩, huniq⟩ := T.existsUnique_leafRegions a b
  have hval₀ : T.reachLabel a b = (T.leafRegions idx₀).2.2 :=
    T.reachLabel_eq_of_mem_leafRegions ha₀ hb₀
  have hterm (idx : Fin T.numLeaves) :
      Set.indicator (T.leafRegions idx).1 (fun _ ↦ ((T.leafRegions idx).2.2 : ℝ)) a *
        Set.indicator (T.leafRegions idx).2.1 (fun _ ↦ (1 : ℝ)) b =
      if idx = idx₀ then ((T.reachLabel a b : ℕ) : ℝ) else 0 := by
    by_cases h : idx = idx₀
    · subst h
      rw [Set.indicator_of_mem ha₀, Set.indicator_of_mem hb₀, ← hval₀, mul_one,
        ite_eq_left rfl]
    · have hnot : ¬ (a ∈ (T.leafRegions idx).1 ∧ b ∈ (T.leafRegions idx).2.1) := by
        rintro ⟨ha, hb⟩
        exact h (huniq idx ⟨ha, hb⟩)
      rw [not_and_or] at hnot
      rw [ite_eq_right h]
      rcases hnot with ha | hb
      · rw [Set.indicator_of_notMem ha, zero_mul]
      · rw [Set.indicator_of_notMem hb, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial]

end ProtocolTree

/-! ### Generalized Yannakakis protocol (Rules 1–4) -/

section YannakakisProtocol

/-- Alice's input: integer weight vector `c : Fin n → ℕ` and right-hand side `δ : ℕ`. -/
abbrev AliceInput (n : ℕ) := (Fin n → ℕ) × ℕ

/-- Bob's input: feasible binary support `B : Finset (Fin n)`. -/
abbrev BobInput (n : ℕ) := Finset (Fin n)

private def natToBits (k x : ℕ) : Fin k → Bool :=
  fun i ↦ x.testBit i.1

private def bitsToNat {k : ℕ} (bs : Fin k → Bool) : ℕ :=
  ∑ i : Fin k, if bs i then 2 ^ i.1 else 0

private lemma bitsToNat_natToBits (k x : ℕ) (hx : x < 2 ^ k) :
    bitsToNat (natToBits k x) = x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hx
    subst hx
    simp [bitsToNat]
  | succ k ih =>
    have hdiv : x / 2 < 2 ^ k := by
      rw [pow_succ'] at hx
      exact Nat.div_lt_of_lt_mul hx
    have hsplit : bitsToNat (natToBits (k + 1) x) =
        (if natToBits (k + 1) x 0 then 1 else 0) +
          ∑ i : Fin k, if natToBits (k + 1) x i.succ then 2 ^ (i.1 + 1) else 0 := by
      rw [bitsToNat, Fin.sum_univ_succ]
      simp
    have htail :
        (∑ i : Fin k, if natToBits (k + 1) x i.succ then 2 ^ (i.1 + 1) else 0) =
          2 * bitsToNat (natToBits k (x / 2)) := by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if x.testBit (i.1 + 1) then 2 ^ (i.1 + 1) else 0) =
        2 * if (x / 2).testBit i.1 then 2 ^ i.1 else 0
      rw [Nat.testBit_succ, pow_succ']
      split_ifs <;> ring
    rw [hsplit, htail, ih (x / 2) hdiv]
    change (if x.testBit 0 then 1 else 0) + 2 * (x / 2) = x
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

private def aliceSendBits {α β γ : Type*} (k : ℕ) (bits : α → Fin k → Bool)
    (cont : (Fin k → Bool) → CommTree α β γ) : CommTree α β γ :=
  match k with
  | 0 => cont Fin.elim0
  | k + 1 =>
    .alice (fun a ↦ bits a 0)
      (aliceSendBits k (fun a i ↦ bits a i.succ) fun bs ↦ cont (Fin.cons false bs))
      (aliceSendBits k (fun a i ↦ bits a i.succ) fun bs ↦ cont (Fin.cons true bs))

private lemma aliceSendBits_eval {α β γ : Type*} (k : ℕ) (bits : α → Fin k → Bool)
    (cont : (Fin k → Bool) → CommTree α β γ) (a : α) (b : β) :
    (aliceSendBits k bits cont).reachLabel a b = (cont (bits a)).reachLabel a b := by
  induction k with
  | zero =>
    have h0 : Fin.elim0 = bits a := Subsingleton.elim _ _
    simp [aliceSendBits, h0]
  | succ k ih =>
    simp only [aliceSendBits, CommTree.reachLabel_alice]
    cases h : bits a 0
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      have hcons : Fin.cons false (fun i : Fin k ↦ bits a i.succ) = bits a := by
        ext i; refine Fin.cases ?_ (fun j ↦ rfl) i; exact h.symm
      rw [hcons]
    · simp only [↓reduceIte, ih]
      have hcons : Fin.cons true (fun i : Fin k ↦ bits a i.succ) = bits a := by
        ext i; refine Fin.cases ?_ (fun j ↦ rfl) i; exact h.symm
      rw [hcons]

private lemma aliceSendBits_depth_le {α β γ : Type*} (k : ℕ) (bits : α → Fin k → Bool)
    (cont : (Fin k → Bool) → CommTree α β γ) {B : ℕ}
    (hB : ∀ bs, (cont bs).depth ≤ B) :
    (aliceSendBits k bits cont).depth ≤ k + B := by
  induction k with
  | zero => simp [aliceSendBits, hB]
  | succ k ih =>
    simp only [aliceSendBits, CommTree.depth_alice]
    have hz := ih (fun a i ↦ bits a i.succ) (fun bs ↦ cont (Fin.cons false bs))
      fun bs ↦ hB _
    have ho := ih (fun a i ↦ bits a i.succ) (fun bs ↦ cont (Fin.cons true bs))
      fun bs ↦ hB _
    omega

private def bobSendBits {α β γ : Type*} (k : ℕ) (bits : β → Fin k → Bool)
    (cont : (Fin k → Bool) → CommTree α β γ) : CommTree α β γ :=
  match k with
  | 0 => cont Fin.elim0
  | k + 1 =>
    .bob (fun b ↦ bits b 0)
      (bobSendBits k (fun b i ↦ bits b i.succ) fun bs ↦ cont (Fin.cons false bs))
      (bobSendBits k (fun b i ↦ bits b i.succ) fun bs ↦ cont (Fin.cons true bs))

private lemma bobSendBits_eval {α β γ : Type*} (k : ℕ) (bits : β → Fin k → Bool)
    (cont : (Fin k → Bool) → CommTree α β γ) (a : α) (b : β) :
    (bobSendBits k bits cont).reachLabel a b = (cont (bits b)).reachLabel a b := by
  induction k with
  | zero =>
    have h0 : Fin.elim0 = bits b := Subsingleton.elim _ _
    simp [bobSendBits, h0]
  | succ k ih =>
    simp only [bobSendBits, CommTree.reachLabel_bob]
    cases h : bits b 0
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      have hcons : Fin.cons false (fun i : Fin k ↦ bits b i.succ) = bits b := by
        ext i; refine Fin.cases ?_ (fun j ↦ rfl) i; exact h.symm
      rw [hcons]
    · simp only [↓reduceIte, ih]
      have hcons : Fin.cons true (fun i : Fin k ↦ bits b i.succ) = bits b := by
        ext i; refine Fin.cases ?_ (fun j ↦ rfl) i; exact h.symm
      rw [hcons]

private lemma bobSendBits_depth_le {α β γ : Type*} (k : ℕ) (bits : β → Fin k → Bool)
    (cont : (Fin k → Bool) → CommTree α β γ) {B : ℕ}
    (hB : ∀ bs, (cont bs).depth ≤ B) :
    (bobSendBits k bits cont).depth ≤ k + B := by
  induction k with
  | zero => simp [bobSendBits, hB]
  | succ k ih =>
    simp only [bobSendBits, CommTree.depth_bob]
    have hz := ih (fun b i ↦ bits b i.succ) (fun bs ↦ cont (Fin.cons false bs))
      fun bs ↦ hB _
    have ho := ih (fun b i ↦ bits b i.succ) (fun bs ↦ cont (Fin.cons true bs))
      fun bs ↦ hB _
    omega

private def aliceSendElements {α β γ : Type*} (k : ℕ) :
    (r : ℕ) → (α → Fin r → Fin (2 ^ k)) → (β → Fin (2 ^ k) → Bool) →
    ((Fin r → Fin (2 ^ k) × Bool) → CommTree α β γ) → CommTree α β γ
  | 0, _, _, cont => cont Fin.elim0
  | r + 1, elems, query, cont =>
    aliceSendBits k (fun a ↦ natToBits k (elems a 0).1) fun bs ↦
      let idx : Fin (2 ^ k) := ⟨bitsToNat bs % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      .bob (fun b ↦ query b idx)
        (aliceSendElements k r (fun a i ↦ elems a i.succ) query fun rest ↦
          cont (Fin.cons (idx, false) rest))
        (aliceSendElements k r (fun a i ↦ elems a i.succ) query fun rest ↦
          cont (Fin.cons (idx, true) rest))

private lemma aliceSendElements_eval {α β γ : Type*} (k r : ℕ)
    (elems : α → Fin r → Fin (2 ^ k)) (query : β → Fin (2 ^ k) → Bool)
    (cont : (Fin r → Fin (2 ^ k) × Bool) → CommTree α β γ) (a : α) (b : β) :
    (aliceSendElements k r elems query cont).reachLabel a b =
      (cont (fun t ↦ (elems a t, query b (elems a t)))).reachLabel a b := by
  induction r with
  | zero =>
    have h0 : Fin.elim0 = fun t : Fin 0 ↦ (elems a t, query b (elems a t)) :=
      Subsingleton.elim _ _
    simp [aliceSendElements, h0]
  | succ r ih =>
    simp only [aliceSendElements, aliceSendBits_eval, CommTree.reachLabel_bob]
    have hidx :
        (⟨bitsToNat (natToBits k (elems a 0).1) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ :
          Fin (2 ^ k)) = elems a 0 := by
      apply Fin.ext
      dsimp only
      rw [bitsToNat_natToBits k _ (elems a 0).2, Nat.mod_eq_of_lt (elems a 0).2]
    simp only [hidx, ih]
    cases hq : query b (elems a 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine congrArg (fun f ↦ (cont f).reachLabel a b)
        (funext fun t ↦ Fin.cases (Prod.ext rfl hq.symm) (fun _ ↦ rfl) t)
    · simp only [↓reduceIte]
      refine congrArg (fun f ↦ (cont f).reachLabel a b)
        (funext fun t ↦ Fin.cases (Prod.ext rfl hq.symm) (fun _ ↦ rfl) t)

private lemma aliceSendElements_depth_le {α β γ : Type*} (k r : ℕ)
    (elems : α → Fin r → Fin (2 ^ k)) (query : β → Fin (2 ^ k) → Bool)
    (cont : (Fin r → Fin (2 ^ k) × Bool) → CommTree α β γ) {B : ℕ}
    (hB : ∀ ps, (cont ps).depth ≤ B) :
    (aliceSendElements k r elems query cont).depth ≤ r * (k + 1) + B := by
  induction r with
  | zero => simp [aliceSendElements, hB]
  | succ r ih =>
    simp only [aliceSendElements]
    refine (aliceSendBits_depth_le (B := 1 + r * (k + 1) + B) k _ _ fun bs ↦ ?_).trans ?_
    · simp only [CommTree.depth_bob]
      have hz := ih (fun a i ↦ elems a i.succ)
        (fun rest ↦ cont (Fin.cons
          (⟨bitsToNat bs % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩, false) rest)) fun ps ↦ hB _
      have ho := ih (fun a i ↦ elems a i.succ)
        (fun rest ↦ cont (Fin.cons
          (⟨bitsToNat bs % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩, true) rest)) fun ps ↦ hB _
      omega
    · have hmul : (r + 1) * (k + 1) = k + (1 + r * (k + 1)) := by ring
      omega

private def bobSendElements {α β γ : Type*} (k : ℕ) :
    (r : ℕ) → (β → Fin r → Fin (2 ^ k)) → (α → Fin (2 ^ k) → Bool) →
    ((Fin r → Fin (2 ^ k) × Bool) → CommTree α β γ) → CommTree α β γ
  | 0, _, _, cont => cont Fin.elim0
  | r + 1, elems, query, cont =>
    bobSendBits k (fun b ↦ natToBits k (elems b 0).1) fun bs ↦
      let idx : Fin (2 ^ k) := ⟨bitsToNat bs % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      .alice (fun a ↦ query a idx)
        (bobSendElements k r (fun b i ↦ elems b i.succ) query fun rest ↦
          cont (Fin.cons (idx, false) rest))
        (bobSendElements k r (fun b i ↦ elems b i.succ) query fun rest ↦
          cont (Fin.cons (idx, true) rest))

private lemma bobSendElements_eval {α β γ : Type*} (k r : ℕ)
    (elems : β → Fin r → Fin (2 ^ k)) (query : α → Fin (2 ^ k) → Bool)
    (cont : (Fin r → Fin (2 ^ k) × Bool) → CommTree α β γ) (a : α) (b : β) :
    (bobSendElements k r elems query cont).reachLabel a b =
      (cont (fun t ↦ (elems b t, query a (elems b t)))).reachLabel a b := by
  induction r with
  | zero =>
    have h0 : Fin.elim0 = fun t : Fin 0 ↦ (elems b t, query a (elems b t)) :=
      Subsingleton.elim _ _
    simp [bobSendElements, h0]
  | succ r ih =>
    simp only [bobSendElements, bobSendBits_eval, CommTree.reachLabel_alice]
    have hidx :
        (⟨bitsToNat (natToBits k (elems b 0).1) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ :
          Fin (2 ^ k)) = elems b 0 := by
      apply Fin.ext
      dsimp only
      rw [bitsToNat_natToBits k _ (elems b 0).2, Nat.mod_eq_of_lt (elems b 0).2]
    simp only [hidx, ih]
    cases hq : query a (elems b 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine congrArg (fun f ↦ (cont f).reachLabel a b)
        (funext fun t ↦ Fin.cases (Prod.ext rfl hq.symm) (fun _ ↦ rfl) t)
    · simp only [↓reduceIte]
      refine congrArg (fun f ↦ (cont f).reachLabel a b)
        (funext fun t ↦ Fin.cases (Prod.ext rfl hq.symm) (fun _ ↦ rfl) t)

private lemma bobSendElements_depth_le {α β γ : Type*} (k r : ℕ)
    (elems : β → Fin r → Fin (2 ^ k)) (query : α → Fin (2 ^ k) → Bool)
    (cont : (Fin r → Fin (2 ^ k) × Bool) → CommTree α β γ) {B : ℕ}
    (hB : ∀ ps, (cont ps).depth ≤ B) :
    (bobSendElements k r elems query cont).depth ≤ r * (k + 1) + B := by
  induction r with
  | zero => simp [bobSendElements, hB]
  | succ r ih =>
    simp only [bobSendElements]
    refine (bobSendBits_depth_le (B := 1 + r * (k + 1) + B) k _ _ fun bs ↦ ?_).trans ?_
    · simp only [CommTree.depth_alice]
      have hz := ih (fun b i ↦ elems b i.succ)
        (fun rest ↦ cont (Fin.cons
          (⟨bitsToNat bs % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩, false) rest)) fun ps ↦ hB _
      have ho := ih (fun b i ↦ elems b i.succ)
        (fun rest ↦ cont (Fin.cons
          (⟨bitsToNat bs % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩, true) rest)) fun ps ↦ hB _
      omega
    · have hmul : (r + 1) * (k + 1) = k + (1 + r * (k + 1)) := by ring
      omega

private lemma exists_surj_indices {n : ℕ} {J S : Finset (Fin n)} (hSJ : S ⊆ J)
    (hne : S.Nonempty) {d : ℕ} (hcard : S.card ≤ d) :
    ∃ idx : Fin d → Fin (2 ^ Nat.clog 2 J.card),
      (Finset.univ.biUnion fun t ↦ (J.toList[(idx t).1]?).toFinset) = S := by
  classical
  let k := Nat.clog 2 J.card
  have hJ_pow : J.card ≤ 2 ^ k := Nat.le_pow_clog (by decide) J.card
  obtain ⟨s₀, hs₀⟩ := hne
  let e : S ≃ Fin S.card := S.equivFin
  let elemOf : Fin d → Fin n := fun t ↦ if ht : t.1 < S.card then (e.symm ⟨t.1, ht⟩).1 else s₀
  have helem_mem (t : Fin d) : elemOf t ∈ S := by
    dsimp only [elemOf]
    split_ifs with ht
    · exact (e.symm ⟨t.1, ht⟩).2
    · exact hs₀
  have hidx_lt (t : Fin d) : J.toList.idxOf (elemOf t) < 2 ^ k := by
    have hm : elemOf t ∈ J.toList := Finset.mem_toList.mpr (hSJ (helem_mem t))
    exact (List.idxOf_lt_length_iff.mpr hm).trans_le ((Finset.length_toList J).symm ▸ hJ_pow)
  refine ⟨fun t ↦ ⟨J.toList.idxOf (elemOf t), hidx_lt t⟩, ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset, Option.mem_def]
  constructor
  · rintro ⟨t, ht⟩
    have hm : elemOf t ∈ J.toList := Finset.mem_toList.mpr (hSJ (helem_mem t))
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hm), Option.some.injEq,
      List.getElem_idxOf] at ht
    exact ht ▸ helem_mem t
  · intro hx
    let i : Fin S.card := e ⟨x, hx⟩
    have hit : i.1 < d := i.2.trans_le hcard
    refine ⟨⟨i.1, hit⟩, ?_⟩
    have heq : elemOf ⟨i.1, hit⟩ = x := by
      dsimp only [elemOf]
      split_ifs with hlt
      · exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
      · exact False.elim (hlt i.2)
    have hm : x ∈ J.toList := Finset.mem_toList.mpr (hSJ hx)
    rw [heq, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hm), List.getElem_idxOf]

private noncomputable def encodeSubset {n : ℕ} (J S : Finset (Fin n)) (d : ℕ) :
    Fin d → Fin (2 ^ Nat.clog 2 J.card) := by
  classical
  exact if h : S ⊆ J ∧ S.Nonempty ∧ S.card ≤ d then
    Classical.choose (exists_surj_indices h.1 h.2.1 h.2.2)
  else
    fun _ ↦ ⟨0, Nat.two_pow_pos _⟩

private lemma biUnion_encodeSubset_eq {n : ℕ} {J S : Finset (Fin n)} {d : ℕ}
    (hSJ : S ⊆ J) (hne : S.Nonempty) (hcard : S.card ≤ d) :
    (Finset.univ.biUnion fun t ↦ (J.toList[(encodeSubset J S d t).1]?).toFinset) = S := by
  classical
  dsimp only [encodeSubset]
  rw [dite_eq_left ⟨hSJ, hne, hcard⟩]
  exact Classical.choose_spec (exists_surj_indices hSJ hne hcard)

private noncomputable def decodeSubset {n : ℕ} (J : Finset (Fin n)) {k d : ℕ}
    (ps : Fin d → Fin (2 ^ k) × Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.biUnion fun t ↦ (J.toList[(ps t).1.1]?).toFinset

private noncomputable def decodeInter {n : ℕ} (J : Finset (Fin n)) {k d : ℕ}
    (ps : Fin d → Fin (2 ^ k) × Bool) : Finset (Fin n) := by
  classical
  exact (Finset.univ.filter fun t ↦ (ps t).2).biUnion fun t ↦ (J.toList[(ps t).1.1]?).toFinset

private lemma decodeInter_eq_inter {n : ℕ} (J : Finset (Fin n)) {k d : ℕ}
    (elems : Fin d → Fin (2 ^ k)) (pred : Fin n → Prop) [DecidablePred pred] :
    decodeInter J (fun t ↦ (elems t, (J.toList[(elems t).1]?).elim false fun j ↦ decide (pred j))) =
      (Finset.univ.biUnion fun t ↦ (J.toList[(elems t).1]?).toFinset).filter pred := by
  classical
  ext x
  simp only [decodeInter, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Option.mem_toFinset]
  constructor
  · rintro ⟨t, hpt, hxt⟩
    rw [hxt] at hpt
    simp only [Option.elim_some, decide_eq_true_eq] at hpt
    exact ⟨⟨t, hxt⟩, hpt⟩
  · rintro ⟨⟨t, hxt⟩, hpt⟩
    refine ⟨t, ?_, hxt⟩
    rw [hxt]
    simp [hpt]

private def rule2CondAux {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n))) (d : ℕ)
    (X : Finset (Fin n)) : Prop :=
  ∃ S : Finset (Fin n), S ⊆ X ∧ S.card ≤ d ∧ J.card ≤ 2 * forcingCard J ℱ S

private noncomputable def rule2SetAux {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (d : ℕ) (X : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact if h : rule2CondAux J ℱ d X then Classical.choose h else ∅

private def rule2Cond {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n))) (d : ℕ)
    (B : BobInput n) : Prop :=
  rule2CondAux J ℱ d (B ∩ J)

private noncomputable def rule2Set {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (d : ℕ) (B : BobInput n) : Finset (Fin n) :=
  rule2SetAux J ℱ d (B ∩ J)

private lemma rule2Set_spec {n : ℕ} {J : Finset (Fin n)} {ℱ : Finset (Finset (Fin n))} {d : ℕ}
    {B : BobInput n} (h : rule2Cond J ℱ d B) :
    rule2Set J ℱ d B ⊆ B ∩ J ∧ (rule2Set J ℱ d B).card ≤ d ∧
      J.card ≤ 2 * forcingCard J ℱ (rule2Set J ℱ d B) := by
  classical
  have h' : rule2CondAux J ℱ d (B ∩ J) := h
  dsimp only [rule2Set, rule2SetAux]
  rw [dite_eq_left h']
  exact Classical.choose_spec h'

private lemma rule2Set_inter_self {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (d : ℕ) (B : BobInput n) :
    rule2Set J ℱ d (B ∩ J) = rule2Set J ℱ d B :=
  congrArg (rule2SetAux J ℱ d) (by rw [Finset.inter_assoc, Finset.inter_self])

private def rule3Cond {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (a : AliceInput n) : Prop :=
  ∃ S : Finset (Fin n), IsTightSet J ℱ a.1 a.2 S ∧ 2 * forcingCard J ℱ S < J.card

private noncomputable def rule3Set {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (a : AliceInput n) : Finset (Fin n) := by
  classical
  exact if h : rule3Cond J ℱ a then Classical.choose h else ∅

private lemma rule3Set_spec {n : ℕ} {J : Finset (Fin n)} {ℱ : Finset (Finset (Fin n))}
    {a : AliceInput n} (h : rule3Cond J ℱ a) :
    IsTightSet J ℱ a.1 a.2 (rule3Set J ℱ a) ∧ 2 * forcingCard J ℱ (rule3Set J ℱ a) < J.card := by
  classical
  dsimp only [rule3Set]
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- **Generalized Yannakakis deterministic communication protocol (Rules 1–4).**
Given active coordinates `J`, feasible binary supports `ℱ`, and right-hand side bound `δ_max`,
Alice (holding `(c, δ)` with `δ ≤ δ_max`) and Bob (holding `B ∈ ℱ`) compute the slack
`δ - ∑ j ∈ B ∩ J, c j` by recursively applying Rules 1–4. -/
noncomputable def yannakakisProtocol {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) (δ_max : ℕ) :
    CommTree (AliceInput n) (BobInput n) ℕ := by
  classical
  exact if hd0 : δ_max = 0 then
    .leaf 0
  else if hJ2 : J.card ≤ 2 then
    bobSendBits J.card (fun B i ↦ (J.toList[i.1]?).elim false fun j ↦ decide (j ∈ B)) fun bs ↦
      let BJ : Finset (Fin n) :=
        (Finset.univ.filter fun i : Fin J.card ↦ bs i).biUnion fun i ↦ (J.toList[i.1]?).toFinset
      let bLen := Nat.clog 2 (δ_max + 1)
      aliceSendBits bLen (fun a ↦ natToBits bLen (a.2 - ∑ j ∈ BJ, a.1 j)) fun bsSlack ↦
        .leaf (bitsToNat bsSlack)
  else
    let k := Nat.clog 2 J.card
    .bob (fun B ↦ decide (rule2Cond J ℱ δ_max B))
      (.alice (fun a ↦ decide (rule3Cond J ℱ a))
        (let ℱ' := ℱ.filter fun Y ↦
          ∀ S ⊆ J, S.card ≤ δ_max → J.card ≤ 2 * forcingCard J ℱ S → ¬ (S ⊆ Y)
        ((yannakakisProtocol J ℱ' (δ_max - 1)).restrict
          (fun a ↦ (a.1, a.2 - 1)) id).mapLeaves (· + 1))
        (aliceSendBits 1 (fun a _ ↦ decide (rule3Set J ℱ a).Nonempty)
          fun aFlag ↦
            if aFlag 0 then
              aliceSendElements k δ_max
                (fun a ↦ encodeSubset J (rule3Set J ℱ a) δ_max)
                (fun B idx ↦ (J.toList[idx.1]?).elim false fun j ↦ decide (j ∈ B))
                fun ps ↦
                  let S := decodeSubset J ps
                  let BS := decodeInter J ps
                  let J' := forcingSet J ℱ S
                  let ℱ' := (ℱ.filter fun Y ↦ Y ∩ S = BS).image fun Y ↦ Y ∩ J'
                  if hlt : J'.card ≤ J.card / 2 then
                    (yannakakisProtocol J' ℱ' δ_max).restrict
                      (fun a ↦ (a.1, a.2 - ∑ j ∈ BS, a.1 j)) id
                  else
                    .leaf 0
            else
              let J' := forcingSet J ℱ ∅
              let ℱ' := (ℱ.filter fun Y ↦ Y ∩ ∅ = ∅).image fun Y ↦ Y ∩ J'
              if hlt : J'.card ≤ J.card / 2 then
                yannakakisProtocol J' ℱ' δ_max
              else
                .leaf 0))
      (bobSendBits 1 (fun B _ ↦ decide (rule2Set J ℱ δ_max B).Nonempty)
        fun bFlag ↦
          if bFlag 0 then
            bobSendElements k δ_max
              (fun B ↦ encodeSubset J (rule2Set J ℱ δ_max B) δ_max)
              (fun a idx ↦
                (J.toList[idx.1]?).elim false fun j ↦ decide (j ∈ J ∧ 0 < a.1 j))
              fun ps ↦
                let S := decodeSubset J ps
                let KS := decodeInter J ps
                let J' := (J \ forcingSet J ℱ S) \ S
                let ℱ' := (ℱ.filter fun Y ↦ S ⊆ Y).image fun Y ↦ Y ∩ J'
                if hlt : J'.card ≤ J.card / 2 then
                  (yannakakisProtocol J' ℱ' δ_max).restrict
                    (fun a ↦ (a.1, a.2 - ∑ j ∈ KS, a.1 j)) id
                else
                  .leaf 0
          else
            let J' := J \ forcingSet J ℱ ∅
            let ℱ' := ℱ.image fun Y ↦ Y ∩ J'
            if hlt : J'.card ≤ J.card / 2 then
              yannakakisProtocol J' ℱ' δ_max
            else
              .leaf 0)
termination_by (J.card, δ_max)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (Nat.lt_of_le_of_lt hlt (by omega))
    | exact Prod.Lex.right _ (by omega)

private lemma biUnion_toList_inter {n : ℕ} (J B : Finset (Fin n)) :
    (Finset.univ.filter fun i : Fin J.card ↦
        (J.toList[i.1]?).elim false fun j ↦ decide (j ∈ B)).biUnion
      (fun i : Fin J.card ↦ (J.toList[i.1]?).toFinset) = B ∩ J := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Option.mem_toFinset, Finset.mem_inter]
  constructor
  · rintro ⟨i, hi, hix⟩
    rw [hix] at hi
    simp only [Option.elim_some, decide_eq_true_eq] at hi
    have hxlist : x ∈ J.toList := List.mem_iff_getElem?.mpr ⟨i.1, hix⟩
    exact ⟨hi, Finset.mem_toList.mp hxlist⟩
  · rintro ⟨hxB, hxJ⟩
    have hxlist : x ∈ J.toList := Finset.mem_toList.mpr hxJ
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hxlist
    have hkcard : k < J.card := by simpa [Finset.length_toList] using hk
    refine ⟨⟨k, hkcard⟩, ?_, ?_⟩
    · have hget' : J.toList[k]? = some x := (List.getElem?_eq_getElem hk).trans (by rw [hget])
      rw [hget']
      simp [hxB]
    · exact (List.getElem?_eq_getElem hk).trans (by rw [hget])

private lemma sum_filter_pos_eq {n : ℕ} (S J : Finset (Fin n)) (c : Fin n → ℕ)
    (hSJ : S ⊆ J) :
    (∑ j ∈ S.filter fun j ↦ j ∈ J ∧ 0 < c j, c j) = ∑ j ∈ S, c j := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  by_cases hpos : 0 < c j
  · simp [hSJ hj, hpos]
  · have hc0 : c j = 0 := Nat.eq_zero_of_not_pos hpos
    simp [hc0]

private lemma rule2Cond_inter_iff {n : ℕ} (J : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (δ_max : ℕ) (B : BobInput n) :
    rule2Cond J ℱ δ_max (B ∩ J) ↔ rule2Cond J ℱ δ_max B := by
  simp only [rule2Cond, Finset.inter_assoc, Finset.inter_self]

/-- Base-case evaluation of `yannakakisProtocol` when `δ_max = 0`. -/
lemma yannakakisProtocol_eval_zero {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) (a : AliceInput n) (B : BobInput n) :
    (yannakakisProtocol J ℱ 0).reachLabel a B = 0 := by
  rw [yannakakisProtocol]
  simp

/-- Base-case evaluation of `yannakakisProtocol` when `J.card ≤ 2` and `δ_max ≠ 0`. -/
lemma yannakakisProtocol_eval_card_le_two {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) {δ_max : ℕ} (hd0 : δ_max ≠ 0) (hJ2 : J.card ≤ 2)
    (a : AliceInput n) (B : BobInput n) (ha : a.2 ≤ δ_max) :
    (yannakakisProtocol J ℱ δ_max).reachLabel a B = a.2 - ∑ j ∈ B ∩ J, a.1 j := by
  classical
  rw [yannakakisProtocol, dite_eq_right hd0, dite_eq_left hJ2]
  rw [bobSendBits_eval, aliceSendBits_eval, CommTree.reachLabel_leaf]
  have hBJ :
      (Finset.univ.filter fun i : Fin J.card ↦
          (J.toList[i.1]?).elim false fun j ↦ decide (j ∈ B)).biUnion
        (fun i : Fin J.card ↦ (J.toList[i.1]?).toFinset) = B ∩ J :=
    biUnion_toList_inter J B
  have hlt : a.2 - ∑ j ∈ B ∩ J, a.1 j < 2 ^ Nat.clog 2 (δ_max + 1) := by
    have hpow : δ_max + 1 ≤ 2 ^ Nat.clog 2 (δ_max + 1) := Nat.le_pow_clog (by decide) _
    omega
  change bitsToNat (natToBits (Nat.clog 2 (δ_max + 1)) (a.2 -
    ∑ j ∈ (Finset.univ.filter fun i : Fin J.card ↦
        (J.toList[i.1]?).elim false fun j ↦ decide (j ∈ B)).biUnion
      (fun i : Fin J.card ↦ (J.toList[i.1]?).toFinset), a.1 j)) = a.2 - ∑ j ∈ B ∩ J, a.1 j
  rw [hBJ]
  exact bitsToNat_natToBits _ _ hlt

/-- Bob's input only enters `yannakakisProtocol` through `B ∩ J`. -/
lemma yannakakisProtocol_eval_inter_eq {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) (δ_max : ℕ) (a : AliceInput n) (B : BobInput n) :
    (yannakakisProtocol J ℱ δ_max).reachLabel a (B ∩ J) =
      (yannakakisProtocol J ℱ δ_max).reachLabel a B := by
  classical
  by_cases hd0 : δ_max = 0
  · subst hd0; simp [yannakakisProtocol_eval_zero]
  by_cases hJ2 : J.card ≤ 2
  · conv_lhs => rw [yannakakisProtocol, dite_eq_right hd0, dite_eq_left hJ2]
    conv_rhs => rw [yannakakisProtocol, dite_eq_right hd0, dite_eq_left hJ2]
    rw [bobSendBits_eval, aliceSendBits_eval, bobSendBits_eval, aliceSendBits_eval]
    simp only [CommTree.reachLabel_leaf]
    have h1 := biUnion_toList_inter J (B ∩ J)
    have h2 := biUnion_toList_inter J B
    rw [Finset.inter_assoc, Finset.inter_self] at h1
    congr 2
    exact congrArg (fun S ↦ a.2 - ∑ j ∈ S, a.1 j) (by rw [h1, h2])
  conv_lhs => rw [yannakakisProtocol, dite_eq_right hd0, dite_eq_right hJ2]
  conv_rhs => rw [yannakakisProtocol, dite_eq_right hd0, dite_eq_right hJ2]
  simp only [CommTree.reachLabel_bob]
  by_cases h2 : rule2Cond J ℱ δ_max B
  · have h2L : rule2Cond J ℱ δ_max (B ∩ J) := (rule2Cond_inter_iff J ℱ δ_max B).mpr h2
    simp only [h2L, h2, decide_true, ↓reduceIte, bobSendBits_eval, rule2Set_inter_self]
    by_cases hSne : (rule2Set J ℱ δ_max B).Nonempty
    · simp only [hSne, decide_true, ↓reduceIte, bobSendElements_eval, rule2Set_inter_self]
      split_ifs with hlt
      · simp only [CommTree.reachLabel_restrict, id_eq]
        let ps : Fin δ_max → Fin (2 ^ Nat.clog 2 J.card) × Bool :=
          fun t ↦ (encodeSubset J (rule2Set J ℱ δ_max B) δ_max t,
            (J.toList[(encodeSubset J (rule2Set J ℱ δ_max B) δ_max t).1]?).elim false
              fun j ↦ decide (j ∈ J ∧ 0 < a.1 j))
        let S := decodeSubset J ps
        let KS := decodeInter J ps
        let J' := (J \ forcingSet J ℱ S) \ S
        let ℱ' := (ℱ.filter fun Y ↦ S ⊆ Y).image fun Y ↦ Y ∩ J'
        have hJ'sub : J' ⊆ J := Finset.sdiff_subset.trans Finset.sdiff_subset
        have h1 := yannakakisProtocol_eval_inter_eq J' ℱ' δ_max
          (a.1, a.2 - ∑ j ∈ KS, a.1 j) (B ∩ J)
        have h2' := yannakakisProtocol_eval_inter_eq J' ℱ' δ_max
          (a.1, a.2 - ∑ j ∈ KS, a.1 j) B
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hJ'sub] at h1
        exact h1.symm.trans h2'
      · rfl
    · simp only [hSne, decide_false, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hlt
      · have hJ'sub : J \ forcingSet J ℱ ∅ ⊆ J := Finset.sdiff_subset
        have h1 := yannakakisProtocol_eval_inter_eq (J \ forcingSet J ℱ ∅)
          (ℱ.image fun Y ↦ Y ∩ (J \ forcingSet J ℱ ∅)) δ_max a (B ∩ J)
        have h2' := yannakakisProtocol_eval_inter_eq (J \ forcingSet J ℱ ∅)
          (ℱ.image fun Y ↦ Y ∩ (J \ forcingSet J ℱ ∅)) δ_max a B
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hJ'sub] at h1
        exact h1.symm.trans h2'
      · rfl
  · have h2L : ¬ rule2Cond J ℱ δ_max (B ∩ J) := mt (rule2Cond_inter_iff J ℱ δ_max B).mp h2
    simp only [h2L, h2, decide_false, Bool.false_eq_true, ↓reduceIte, CommTree.reachLabel_alice]
    by_cases h3 : rule3Cond J ℱ a
    · simp only [h3, decide_true, ↓reduceIte, aliceSendBits_eval]
      by_cases hSne : (rule3Set J ℱ a).Nonempty
      · simp only [hSne, decide_true, ↓reduceIte, aliceSendElements_eval]
        have hqeq :
            (fun t ↦ (encodeSubset J (rule3Set J ℱ a) δ_max t,
              (J.toList[(encodeSubset J (rule3Set J ℱ a) δ_max t).1]?).elim false
                fun j ↦ decide (j ∈ B ∩ J))) =
            (fun t ↦ (encodeSubset J (rule3Set J ℱ a) δ_max t,
              (J.toList[(encodeSubset J (rule3Set J ℱ a) δ_max t).1]?).elim false
                fun j ↦ decide (j ∈ B))) := by
          ext t
          · rfl
          · cases hget : J.toList[(encodeSubset J (rule3Set J ℱ a) δ_max t).1]? with
            | none => rfl
            | some j =>
              have hjJ : j ∈ J :=
                Finset.mem_toList.mp (List.mem_iff_getElem?.mpr ⟨_, hget⟩)
              simp [hjJ]
        rw [hqeq]
        split_ifs with hlt
        · simp only [CommTree.reachLabel_restrict, id_eq]
          let ps : Fin δ_max → Fin (2 ^ Nat.clog 2 J.card) × Bool :=
            fun t ↦ (encodeSubset J (rule3Set J ℱ a) δ_max t,
              (J.toList[(encodeSubset J (rule3Set J ℱ a) δ_max t).1]?).elim false
                fun j ↦ decide (j ∈ B))
          let S := decodeSubset J ps
          let BS := decodeInter J ps
          let J' := forcingSet J ℱ S
          let ℱ' := (ℱ.filter fun Y ↦ Y ∩ S = BS).image fun Y ↦ Y ∩ J'
          have hJ'sub : J' ⊆ J := forcingSet_subset J ℱ S
          have h1 := yannakakisProtocol_eval_inter_eq J' ℱ' δ_max
            (a.1, a.2 - ∑ j ∈ BS, a.1 j) (B ∩ J)
          have h2' := yannakakisProtocol_eval_inter_eq J' ℱ' δ_max
            (a.1, a.2 - ∑ j ∈ BS, a.1 j) B
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hJ'sub] at h1
          exact h1.symm.trans h2'
        · rfl
      · simp only [hSne, decide_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hlt
        · have hJ'sub : forcingSet J ℱ ∅ ⊆ J := forcingSet_subset J ℱ ∅
          have h1 := yannakakisProtocol_eval_inter_eq (forcingSet J ℱ ∅)
            ((ℱ.filter fun Y ↦ Y ∩ ∅ = ∅).image fun Y ↦ Y ∩ forcingSet J ℱ ∅) δ_max a (B ∩ J)
          have h2' := yannakakisProtocol_eval_inter_eq (forcingSet J ℱ ∅)
            ((ℱ.filter fun Y ↦ Y ∩ ∅ = ∅).image fun Y ↦ Y ∩ forcingSet J ℱ ∅) δ_max a B
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hJ'sub] at h1
          exact h1.symm.trans h2'
        · rfl
    · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte,
        CommTree.reachLabel_mapLeaves, CommTree.reachLabel_restrict, id_eq]
      congr 1
      exact yannakakisProtocol_eval_inter_eq J
        (ℱ.filter fun Y ↦ ∀ S ⊆ J, S.card ≤ δ_max → J.card ≤ 2 * forcingCard J ℱ S → ¬ (S ⊆ Y))
        (δ_max - 1) (a.1, a.2 - 1) B
termination_by (J.card, δ_max)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (Nat.lt_of_le_of_lt hlt (by omega))
    | exact Prod.Lex.right _ (by omega)

/-- Rule 2 evaluation step for `yannakakisProtocol`. -/
lemma yannakakisProtocol_eval_rule2 {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) {δ_max : ℕ} (hd0 : δ_max ≠ 0) (hJ2 : 2 < J.card)
    (a : AliceInput n) {B : BobInput n}
    (h2 : ∃ S, S ⊆ B ∩ J ∧ S.card ≤ δ_max ∧ J.card ≤ 2 * forcingCard J ℱ S) :
    ∃ S, S ⊆ B ∩ J ∧ S.card ≤ δ_max ∧ J.card ≤ 2 * forcingCard J ℱ S ∧
      let J' := (J \ forcingSet J ℱ S) \ S
      let ℱ' := (ℱ.filter fun Y ↦ S ⊆ Y).image fun Y ↦ Y ∩ J'
      J'.card ≤ J.card / 2 ∧
      (yannakakisProtocol J ℱ δ_max).reachLabel a B =
        (yannakakisProtocol J' ℱ' δ_max).reachLabel (a.1, a.2 - ∑ j ∈ S, a.1 j) B := by
  classical
  have h2' : rule2Cond J ℱ δ_max B := h2
  set S := rule2Set J ℱ δ_max B
  have hS := rule2Set_spec h2'
  have hSJ : S ⊆ J := hS.1.trans Finset.inter_subset_right
  have hcard_le : ((J \ forcingSet J ℱ S) \ S).card ≤ J.card / 2 := by
    have h1 : ((J \ forcingSet J ℱ S) \ S).card ≤ (J \ forcingSet J ℱ S).card :=
      Finset.card_le_card Finset.sdiff_subset
    have h2_card : (J \ forcingSet J ℱ S).card = J.card - forcingCard J ℱ S :=
      Finset.card_sdiff_of_subset (forcingSet_subset J ℱ S)
    have hf : J.card ≤ 2 * forcingCard J ℱ S := hS.2.2
    omega
  refine ⟨S, hS.1, hS.2.1, hS.2.2, hcard_le, ?_⟩
  rw [yannakakisProtocol, dite_eq_right hd0, dite_eq_right (by omega : ¬ J.card ≤ 2)]
  simp only [CommTree.reachLabel_bob, h2', decide_true, ↓reduceIte, bobSendBits_eval]
  by_cases hSne : S.Nonempty
  · simp only [S] at hSne ⊢
    simp only [hSne, decide_true, ↓reduceIte, bobSendElements_eval]
    have hdec :
        decodeSubset J (fun t ↦ (encodeSubset J (rule2Set J ℱ δ_max B) δ_max t,
          (J.toList[(encodeSubset J (rule2Set J ℱ δ_max B) δ_max t).1]?).elim false
            fun j ↦ decide (j ∈ J ∧ 0 < a.1 j))) = S := by
      simpa [decodeSubset] using biUnion_encodeSubset_eq hSJ hSne hS.2.1
    have hKS :
        decodeInter J (fun t ↦ (encodeSubset J (rule2Set J ℱ δ_max B) δ_max t,
          (J.toList[(encodeSubset J (rule2Set J ℱ δ_max B) δ_max t).1]?).elim false
            fun j ↦ decide (j ∈ J ∧ 0 < a.1 j))) = S.filter fun j ↦ j ∈ J ∧ 0 < a.1 j := by
      rw [decodeInter_eq_inter]
      rw [biUnion_encodeSubset_eq hSJ hSne hS.2.1]
    rw [hdec, hKS, dite_eq_left hcard_le, CommTree.reachLabel_restrict, id_eq,
      sum_filter_pos_eq S J a.1 hSJ]
  · simp only [S] at hSne
    simp only [hSne, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.not_nonempty_iff_eq_empty] at hSne
    have hJeq : J \ forcingSet J ℱ ∅ = (J \ forcingSet J ℱ S) \ S := by simp [S, hSne]
    have hℱeq :
        (ℱ.image fun Y ↦ Y ∩ (J \ forcingSet J ℱ ∅)) =
          ((ℱ.filter fun Y ↦ S ⊆ Y).image fun Y ↦ Y ∩ ((J \ forcingSet J ℱ S) \ S)) := by
      simp [S, hSne]
    rw [hℱeq, hJeq, dite_eq_left hcard_le, show S = ∅ from hSne]
    simp

/-- Rule 3 evaluation step for `yannakakisProtocol`. -/
lemma yannakakisProtocol_eval_rule3 {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) {δ_max : ℕ} (hd0 : δ_max ≠ 0) (hJ2 : 2 < J.card)
    {a : AliceInput n} {B : BobInput n} (ha : a.2 ≤ δ_max)
    (hnot2 : ¬ ∃ S, S ⊆ B ∩ J ∧ S.card ≤ δ_max ∧ J.card ≤ 2 * forcingCard J ℱ S)
    (h3 : ∃ S, IsTightSet J ℱ a.1 a.2 S ∧ 2 * forcingCard J ℱ S < J.card) :
    ∃ S, IsTightSet J ℱ a.1 a.2 S ∧ 2 * forcingCard J ℱ S < J.card ∧
      let J' := forcingSet J ℱ S
      let ℱ' := (ℱ.filter fun Y ↦ Y ∩ S = B ∩ S).image fun Y ↦ Y ∩ J'
      J'.card ≤ J.card / 2 ∧
      (yannakakisProtocol J ℱ δ_max).reachLabel a B =
        (yannakakisProtocol J' ℱ' δ_max).reachLabel (a.1, a.2 - ∑ j ∈ B ∩ S, a.1 j) B := by
  classical
  have h2' : ¬ rule2Cond J ℱ δ_max B := hnot2
  have h3' : rule3Cond J ℱ a := h3
  set S := rule3Set J ℱ a
  have hS := rule3Set_spec h3'
  have hSJ : S ⊆ J := hS.1.1.trans (Finset.filter_subset _ _)
  have hScard : S.card ≤ δ_max := hS.1.card_le.trans ha
  have hcard_le : (forcingSet J ℱ S).card ≤ J.card / 2 := by
    have hflt : 2 * (forcingSet J ℱ S).card < J.card := by
      simpa [S, forcingCard_def] using hS.2
    omega
  refine ⟨S, hS.1, hS.2, hcard_le, ?_⟩
  rw [yannakakisProtocol, dite_eq_right hd0, dite_eq_right (by omega : ¬ J.card ≤ 2)]
  simp only [CommTree.reachLabel_bob, h2', decide_false, Bool.false_eq_true, ↓reduceIte,
    CommTree.reachLabel_alice, h3', decide_true, aliceSendBits_eval]
  by_cases hSne : S.Nonempty
  · simp only [S] at hSne ⊢
    simp only [hSne, decide_true, ↓reduceIte, aliceSendElements_eval]
    have hdec :
        decodeSubset J (fun t ↦ (encodeSubset J (rule3Set J ℱ a) δ_max t,
          (J.toList[(encodeSubset J (rule3Set J ℱ a) δ_max t).1]?).elim false
            fun j ↦ decide (j ∈ B))) = S := by
      simpa [decodeSubset] using biUnion_encodeSubset_eq hSJ hSne hScard
    have hBS :
        decodeInter J (fun t ↦ (encodeSubset J (rule3Set J ℱ a) δ_max t,
          (J.toList[(encodeSubset J (rule3Set J ℱ a) δ_max t).1]?).elim false
            fun j ↦ decide (j ∈ B))) = B ∩ S := by
      rw [decodeInter_eq_inter, biUnion_encodeSubset_eq hSJ hSne hScard]
      ext j
      simp [and_comm]
    rw [hdec, hBS, dite_eq_left hcard_le, CommTree.reachLabel_restrict, id_eq]
  · simp only [S] at hSne
    simp only [hSne, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.not_nonempty_iff_eq_empty] at hSne
    rw [show S = ∅ from hSne, dite_eq_left (by simpa [S, hSne] using hcard_le)]
    simp

/-- Rule 4 evaluation step for `yannakakisProtocol`. -/
lemma yannakakisProtocol_eval_rule4 {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) {δ_max : ℕ} (hd0 : δ_max ≠ 0) (hJ2 : 2 < J.card)
    {a : AliceInput n} {B : BobInput n}
    (hnot2 : ¬ ∃ S, S ⊆ B ∩ J ∧ S.card ≤ δ_max ∧ J.card ≤ 2 * forcingCard J ℱ S)
    (hnot3 : ¬ ∃ S, IsTightSet J ℱ a.1 a.2 S ∧ 2 * forcingCard J ℱ S < J.card) :
    let ℱ' := ℱ.filter fun Y ↦
      ∀ S ⊆ J, S.card ≤ δ_max → J.card ≤ 2 * forcingCard J ℱ S → ¬ (S ⊆ Y)
    (yannakakisProtocol J ℱ δ_max).reachLabel a B =
      (yannakakisProtocol J ℱ' (δ_max - 1)).reachLabel (a.1, a.2 - 1) B + 1 := by
  classical
  have h2' : ¬ rule2Cond J ℱ δ_max B := hnot2
  have h3' : ¬ rule3Cond J ℱ a := hnot3
  rw [yannakakisProtocol, dite_eq_right hd0, dite_eq_right (by omega : ¬ J.card ≤ 2)]
  simp only [CommTree.reachLabel_bob, h2', decide_false, Bool.false_eq_true, ↓reduceIte,
    CommTree.reachLabel_alice, h3', CommTree.reachLabel_mapLeaves,
    CommTree.reachLabel_restrict, id_eq]

/-- Base-case depth of `yannakakisProtocol` when `δ_max = 0`. -/
lemma yannakakisProtocol_depth_zero {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) :
    (yannakakisProtocol J ℱ 0).depth = 0 := by
  rw [yannakakisProtocol]
  simp [CommTree.depth_leaf]

/-- Base-case depth of `yannakakisProtocol` when `J.card ≤ 2` and `δ_max ≠ 0`. -/
lemma yannakakisProtocol_depth_card_le_two {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) {δ_max : ℕ} (hd0 : δ_max ≠ 0) (hJ2 : J.card ≤ 2) :
    (yannakakisProtocol J ℱ δ_max).depth ≤ J.card + Nat.clog 2 (δ_max + 1) := by
  classical
  rw [yannakakisProtocol, dite_eq_right hd0, dite_eq_left hJ2]
  refine bobSendBits_depth_le _ _ _ fun bs ↦ ?_
  refine (aliceSendBits_depth_le (B := 0) _ _ _ fun _ ↦
    by simp [CommTree.depth_leaf]).trans_eq (Nat.add_zero _)

/-- Recursive depth bound for `yannakakisProtocol` when `2 < J.card` and `δ_max ≠ 0`. -/
lemma yannakakisProtocol_depth_step {n : ℕ} (J : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) {δ_max : ℕ} (hd0 : δ_max ≠ 0) (hJ2 : 2 < J.card)
    {B_half B_pred : ℕ}
    (hHalf : ∀ (J' : Finset (Fin n)) (ℱ' : Finset (Finset (Fin n))),
      J'.card ≤ J.card / 2 → (yannakakisProtocol J' ℱ' δ_max).depth ≤ B_half)
    (hPred : ∀ ℱ' : Finset (Finset (Fin n)),
      (yannakakisProtocol J ℱ' (δ_max - 1)).depth ≤ B_pred) :
    (yannakakisProtocol J ℱ δ_max).depth ≤
      max (3 + δ_max * (Nat.clog 2 J.card + 1) + B_half) (2 + B_pred) := by
  classical
  rw [yannakakisProtocol, dite_eq_right hd0, dite_eq_right (by omega : ¬ J.card ≤ 2)]
  rw [CommTree.depth_bob]
  refine le_trans (Nat.add_le_add_left
    (max_le (c := max (2 + δ_max * (Nat.clog 2 J.card + 1) + B_half) (1 + B_pred)) ?_ ?_) 1)
    (by omega)
  · rw [CommTree.depth_alice]
    refine le_trans (Nat.add_le_add_left
      (max_le (c := max (1 + δ_max * (Nat.clog 2 J.card + 1) + B_half) B_pred) ?_ ?_) 1)
      (by omega)
    · rw [CommTree.depth_mapLeaves, CommTree.depth_restrict]
      exact (hPred _).trans (le_max_right _ _)
    · refine (aliceSendBits_depth_le (B := δ_max * (Nat.clog 2 J.card + 1) + B_half) 1 _ _
        fun aFlag ↦ ?_).trans (by omega)
      by_cases h0 : aFlag 0
      · simp only [h0, ↓reduceIte]
        refine aliceSendElements_depth_le _ _ _ _ _ fun ps ↦ ?_
        split_ifs with hlt
        · rw [CommTree.depth_restrict]
          exact hHalf _ _ hlt
        · simp [CommTree.depth_leaf]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hlt
        · exact (hHalf _ _ hlt).trans (Nat.le_add_left _ _)
        · simp [CommTree.depth_leaf]
  · refine (bobSendBits_depth_le (B := δ_max * (Nat.clog 2 J.card + 1) + B_half) 1 _ _
      fun bFlag ↦ ?_).trans (by omega)
    by_cases h0 : bFlag 0
    · simp only [h0, ↓reduceIte]
      refine bobSendElements_depth_le _ _ _ _ _ fun ps ↦ ?_
      split_ifs with hlt
      · rw [CommTree.depth_restrict]
        exact hHalf _ _ hlt
      · simp [CommTree.depth_leaf]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hlt
      · exact (hHalf _ _ hlt).trans (Nat.le_add_left _ _)
      · simp [CommTree.depth_leaf]

end YannakakisProtocol

end Papers.arxiv_2607_09222
