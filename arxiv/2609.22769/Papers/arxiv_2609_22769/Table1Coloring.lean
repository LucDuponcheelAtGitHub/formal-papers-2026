module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Nikandish,
   "Annihilating-Ideal Graphs and Orthogonality Graphs over F_2", arXiv:2609.22769 (v2),
   https://arxiv.org/abs/2609.22769. Original paper copyright (c) 2026 R. Nikandish,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2609_22769.OrthogonalityGraph

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Table 1 Explicit Five-Coloring of $\mathcal{O}_4^*$

This module formalizes the explicit proper $5$-coloring of the reduced subspace orthogonality
graph $\mathcal{O}_4^*$ over $\mathbb{F}_2^4$ from Section 3, Table 1 of
R. Nikandish, *"Annihilating-Ideal Graphs and Orthogonality Graphs over $\mathbb{F}_2$"*
(`arXiv:2609.22769v2`, `counter_example.tex`, `lines 696–738`;
all declarations in `namespace Papers.arxiv_2609_22769`, proved under standard Lean axioms).

We encode the $66$ nonzero subspaces of $\mathbb{F}_2^4$ via binary-integer generator lists,
verify pairwise injectivity by XOR-span bitmasks and non-orthogonality within each color class,
establish the exact color-class cardinalities $(29, 20, 9, 6, 2)$, and conclude that
$\mathcal{O}_4^*$ is $5$-colorable.

## Main declarations

- `nikandishSubspaceColor`: deterministic $5$-coloring map on subspaces of $\mathbb{F}_2^4$
  assigning `0` to $\bot$ and each nonzero subspace to its Table 1 color in `Fin 5`.
- `nikandishFiveColoring`: explicit proper $5$-coloring of `nonzeroSubspaceOrthogGraph 4`.
- `nikandishFiveColoring_apply`: evaluation equation for `nikandishFiveColoring`.
- `nikandishFiveColoring_class_cards`: exact color-class sizes $(29, 20, 9, 6, 2)$.
- `colorable_five_nonzeroSubspaceOrthogGraph_four`: $5$-colorability of
  `nonzeroSubspaceOrthogGraph 4`.

## Source correspondence

- `counter_example.tex` (`arXiv:2609.22769v2`, Section 3):
  - Table 1 (, `lines 696–738`): `nikandishSubspaceColor`,
    `nikandishFiveColoring`, `nikandishFiveColoring_apply`, `nikandishFiveColoring_class_cards`,
    `colorable_five_nonzeroSubspaceOrthogGraph_four`.
-/

public section

namespace Papers.arxiv_2609_22769

/-! ### Exact Table 1 Five-Coloring of $\mathcal{O}_4^*$ -/

section FiveColoring

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

private def bitVec4Nat (m : ℕ) : Fin 4 → ZMod 2 :=
  fun i ↦ if m.testBit (3 - i.1) then 1 else 0

private lemma bitVec4Nat_zero : bitVec4Nat 0 = 0 := by decide

private lemma bitVec4Nat_fin16_eq_zero (m : Fin 16) : bitVec4Nat m.1 = 0 → m.1 = 0 := by
  revert m
  decide

private lemma bitVec4Nat_eq_zero_iff {m : ℕ} (hm : m < 16) : bitVec4Nat m = 0 ↔ m = 0 :=
  ⟨fun h ↦ bitVec4Nat_fin16_eq_zero ⟨m, hm⟩ h, fun h ↦ h ▸ bitVec4Nat_zero⟩

private lemma bitVec4Nat_xor (a b : ℕ) :
    bitVec4Nat (a ^^^ b) = bitVec4Nat a + bitVec4Nat b := by
  ext i
  simp only [bitVec4Nat, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit (3 - i.1) <;> cases b.testBit (3 - i.1) <;> rfl

private def boolDot4Nat (u w : ℕ) : Bool :=
  (((u &&& w).testBit 3).toNat + ((u &&& w).testBit 2).toNat +
    ((u &&& w).testBit 1).toNat + ((u &&& w).testBit 0).toNat) % 2 == 1

private lemma bool_four_sum_zmod2 (b0 b1 b2 b3 : Bool) :
    ((if b0 then (1 : ZMod 2) else 0) + (if b1 then 1 else 0) +
      (if b2 then 1 else 0) + (if b3 then 1 else 0)) =
      if (b0.toNat + b1.toNat + b2.toNat + b3.toNat) % 2 == 1 then 1 else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private lemma bitVec4Nat_dotProduct (u w : ℕ) :
    bitVec4Nat u ⬝ᵥ bitVec4Nat w = if boolDot4Nat u w then 1 else 0 := by
  change (∑ i : Fin 4, bitVec4Nat u i * bitVec4Nat w i) = if boolDot4Nat u w then 1 else 0
  rw [Fin.sum_univ_four]
  have hmul (k : Fin 4) :
      bitVec4Nat u k * bitVec4Nat w k = if (u &&& w).testBit (3 - k.1) then 1 else 0 := by
    simp only [bitVec4Nat, Nat.testBit_and]
    cases u.testBit (3 - k.1) <;> cases w.testBit (3 - k.1) <;> rfl
  rw [hmul 0, hmul 1, hmul 2, hmul 3]
  exact bool_four_sum_zmod2 ((u &&& w).testBit 3) ((u &&& w).testBit 2)
    ((u &&& w).testBit 1) ((u &&& w).testBit 0)

private def table1Vec15List : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

private def table1Entry4Nat (k : ℕ) : List ℕ × Fin 5 :=
  match k with
  | 0 => ([1], 0) | 1 => ([2], 1) | 2 => ([3], 0)
  | 3 => ([3, 1], 0) | 4 => ([4], 2) | 5 => ([5], 0)
  | 6 => ([5, 1], 0) | 7 => ([6], 4) | 8 => ([6, 2], 1)
  | 9 => ([6, 3], 0) | 10 => ([7], 1) | 11 => ([7, 3], 1)
  | 12 => ([7, 2], 1) | 13 => ([7, 1], 0) | 14 => ([7, 2, 1], 0)
  | 15 => ([8], 3) | 16 => ([9], 0) | 17 => ([9, 1], 0)
  | 18 => ([10], 1) | 19 => ([10, 2], 1) | 20 => ([10, 3], 0)
  | 21 => ([11], 3) | 22 => ([11, 3], 3) | 23 => ([11, 2], 1)
  | 24 => ([11, 1], 0) | 25 => ([11, 2, 1], 0) | 26 => ([12], 3)
  | 27 => ([12, 4], 2) | 28 => ([12, 5], 0) | 29 => ([12, 6], 1)
  | 30 => ([12, 7], 1) | 31 => ([13], 4) | 32 => ([13, 5], 2)
  | 33 => ([13, 4], 2) | 34 => ([13, 7], 1) | 35 => ([13, 6], 3)
  | 36 => ([13, 1], 0) | 37 => ([13, 4, 1], 0) | 38 => ([13, 6, 1], 0)
  | 39 => ([14], 2) | 40 => ([14, 6], 2) | 41 => ([14, 7], 0)
  | 42 => ([14, 4], 2) | 43 => ([14, 5], 0) | 44 => ([14, 2], 1)
  | 45 => ([14, 4, 2], 1) | 46 => ([14, 5, 2], 0) | 47 => ([14, 3], 0)
  | 48 => ([14, 4, 3], 0) | 49 => ([14, 5, 3], 0) | 50 => ([15], 2)
  | 51 => ([15, 7], 1) | 52 => ([15, 6], 1) | 53 => ([15, 5], 3)
  | 54 => ([15, 4], 2) | 55 => ([15, 3], 1) | 56 => ([15, 5, 3], 0)
  | 57 => ([15, 4, 3], 1) | 58 => ([15, 2], 1) | 59 => ([15, 5, 2], 1)
  | 60 => ([15, 4, 2], 1) | 61 => ([15, 1], 0) | 62 => ([15, 6, 1], 0)
  | 63 => ([15, 4, 1], 0) | 64 => ([15, 2, 1], 0) | _ => ([15, 4, 2, 1], 0)

private def inXorSpanNat4 : List ℕ → ℕ → Bool
  | [], v => v == 0
  | m :: ms, v => inXorSpanNat4 ms v || inXorSpanNat4 ms (v ^^^ m)

private lemma inXorSpanNat4_iff_mem_span (L : List ℕ) (hL : ∀ m ∈ L, m < 16)
    {v : ℕ} (hv : v < 16) :
    inXorSpanNat4 L v = true ↔
      bitVec4Nat v ∈ Submodule.span (ZMod 2) (bitVec4Nat '' {m | m ∈ L}) := by
  induction L generalizing v with
  | nil =>
    have hemp : ({m : ℕ | m ∈ ([] : List ℕ)} : Set ℕ) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ↦ List.not_mem_nil
    rw [inXorSpanNat4, beq_iff_eq, hemp, Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot, bitVec4Nat_eq_zero_iff hv]
  | cons m ms ih =>
    have hm16 : m < 16 := hL m List.mem_cons_self
    have hms16 : ∀ x ∈ ms, x < 16 := fun x hx ↦ hL x (List.mem_cons_of_mem m hx)
    have hset :
        (bitVec4Nat '' {x | x ∈ m :: ms}) = {bitVec4Nat m} ∪ bitVec4Nat '' {x | x ∈ ms} := by
      ext y
      simp only [List.mem_cons, Set.mem_image, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hx.elim (fun h ↦ .inl (hy ▸ h ▸ rfl)) (fun h ↦ .inr ⟨x, h, hy⟩),
        fun h ↦ h.elim (fun hy ↦ ⟨m, .inl rfl, hy.symm⟩) (fun ⟨x, hx, hy⟩ ↦ ⟨x, .inr hx, hy⟩)⟩
    rw [inXorSpanNat4, Bool.or_eq_true, ih hms16 hv,
      ih hms16 (Nat.xor_lt_two_pow (n := 4) hv hm16), bitVec4Nat_xor, hset,
      Submodule.span_union, Submodule.mem_sup]
    constructor
    · rintro (h | h)
      · exact ⟨0, Submodule.zero_mem _, bitVec4Nat v, h, zero_add _⟩
      · refine ⟨bitVec4Nat m, Submodule.mem_span_singleton_self _,
          bitVec4Nat v + bitVec4Nat m, h, ?_⟩
        ext i
        simp only [Pi.add_apply]
        rw [add_left_comm, ZModModule.add_self, add_zero]
    · rintro ⟨y, hy, w, hw, hyw⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rcases zmod2_cases c with rfl | rfl
      · rw [zero_smul, zero_add] at hyw
        exact Or.inl (hyw ▸ hw)
      · rw [one_smul] at hyw
        right
        have hveq : bitVec4Nat v + bitVec4Nat m = w := by
          rw [← hyw]
          ext i
          simp only [Pi.add_apply]
          rw [add_comm (bitVec4Nat m i) (w i), add_assoc, ZModModule.add_self, add_zero]
        exact hveq.symm ▸ hw

private def table1Mask4Nat (k : ℕ) : ℕ :=
  table1Vec15List.foldr
    (fun v acc ↦ 2 * acc + if inXorSpanNat4 (table1Entry4Nat k).1 v then 1 else 0) 0

private lemma table1Mask4_strictMono_step :
    ∀ i : Fin 65, table1Mask4Nat i.1 < table1Mask4Nat (i.1 + 1) := by decide

private lemma table1Vec15List_lt16 : ∀ v ∈ table1Vec15List, v < 16 := by decide

private lemma table1Entry4_basis_valid :
    ∀ k : Fin 66,
      (∃ g ∈ (table1Entry4Nat k.1).1, 0 < g ∧ g < 16) ∧
      (∀ g ∈ (table1Entry4Nat k.1).1, g < 16) := by decide

private lemma table1Entry4_same_color_dot :
    ∀ k₁ k₂ : Fin 66, k₁ ≠ k₂ → (table1Entry4Nat k₁.1).2 = (table1Entry4Nat k₂.1).2 →
      ∃ g₁ ∈ (table1Entry4Nat k₁.1).1, ∃ g₂ ∈ (table1Entry4Nat k₂.1).1,
        boolDot4Nat g₁ g₂ = true := by
  intro k₁
  fin_cases k₁ <;> decide

private def table1SubspaceSpan (k : Fin 66) : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
  Submodule.span (ZMod 2) (bitVec4Nat '' {m | m ∈ (table1Entry4Nat k.1).1})

private lemma table1SubspaceSpan_ne_bot (k : Fin 66) : table1SubspaceSpan k ≠ ⊥ := by
  obtain ⟨g, hg_mem, hg_pos, hg_lt⟩ := (table1Entry4_basis_valid k).1
  intro hbot
  have hmem : bitVec4Nat g ∈ (⊥ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) :=
    hbot ▸ Submodule.subset_span ⟨g, hg_mem, rfl⟩
  exact Nat.ne_of_gt hg_pos ((bitVec4Nat_eq_zero_iff hg_lt).mp ((Submodule.mem_bot _).mp hmem))

private lemma foldr_congr_mem {α β : Type*} (l : List α) (f₁ f₂ : α → β → β) (init : β)
    (h : ∀ a ∈ l, ∀ b, f₁ a b = f₂ a b) : l.foldr f₁ init = l.foldr f₂ init := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons, ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))]
    exact h a List.mem_cons_self _

private lemma table1SubspaceSpan_injective : Function.Injective table1SubspaceSpan := by
  let f : Fin 66 → ℕ := fun k ↦ table1Mask4Nat k.1
  have hstrict : StrictMono f :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ table1Mask4_strictMono_step i
  intro k₁ k₂ hspan
  apply hstrict.injective
  refine foldr_congr_mem table1Vec15List _ _ 0 fun v hv acc ↦ ?_
  have hv16 := table1Vec15List_lt16 v hv
  have h1 := (table1Entry4_basis_valid k₁).2
  have h2 := (table1Entry4_basis_valid k₂).2
  have hiff :
      inXorSpanNat4 (table1Entry4Nat k₁.1).1 v =
        inXorSpanNat4 (table1Entry4Nat k₂.1).1 v := by
    apply Bool.eq_iff_iff.mpr
    rw [inXorSpanNat4_iff_mem_span _ h1 hv16, inXorSpanNat4_iff_mem_span _ h2 hv16]
    change bitVec4Nat v ∈ table1SubspaceSpan k₁ ↔ bitVec4Nat v ∈ table1SubspaceSpan k₂
    rw [hspan]
  rw [hiff]

private noncomputable def table1ToSubspace :
    Fin 66 → {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥} :=
  fun k ↦ ⟨table1SubspaceSpan k, table1SubspaceSpan_ne_bot k⟩

private lemma table1ToSubspace_bijective : Function.Bijective table1ToSubspace := by
  classical
  have hinj : Function.Injective table1ToSubspace :=
    fun _ _ h ↦ table1SubspaceSpan_injective (congrArg Subtype.val h)
  have hcard :
      Fintype.card (Fin 66) =
        Fintype.card {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥} := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, natCard_nonzero_submodule_f2]
    decide
  exact (Fintype.bijective_iff_injective_and_card table1ToSubspace).mpr ⟨hinj, hcard⟩

private noncomputable def table1Equiv :
    Fin 66 ≃ {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥} :=
  Equiv.ofBijective table1ToSubspace table1ToSubspace_bijective

/-- Deterministic $5$-coloring map on subspaces of $\mathbb{F}_2^4$ matching Table 1 of
`arXiv:2609.22769v2`: `nikandishSubspaceColor` assigns `0` to $\bot$ and
maps each nonzero subspace $U \le \mathbb{F}_2^4$ to its exact $0$-indexed Table 1 color in
`Fin 5` (corresponding to Table 1 colors $1, \dots, 5$, with class sizes $(29, 20, 9, 6, 2)$). -/
noncomputable def nikandishSubspaceColor (U : Submodule (ZMod 2) (Fin 4 → ZMod 2)) : Fin 5 := by
  classical
  exact if h : U ≠ ⊥ then (table1Entry4Nat (table1Equiv.symm ⟨U, h⟩).1).2 else 0

private lemma nikandishSubspaceColor_table1SubspaceSpan (k : Fin 66) :
    nikandishSubspaceColor (table1SubspaceSpan k) = (table1Entry4Nat k.1).2 := by
  dsimp only [nikandishSubspaceColor]
  split_ifs with h
  · exact congrArg (fun j : Fin 66 ↦ (table1Entry4Nat j.1).2)
      (table1Equiv.symm_apply_apply k)
  · exact absurd (table1SubspaceSpan_ne_bot k) h

private lemma not_le_euclideanDual_of_mem_dotProduct_one
    {U W : Submodule (ZMod 2) (Fin 4 → ZMod 2)} {u w : Fin 4 → ZMod 2}
    (hu : u ∈ U) (hw : w ∈ W) (hd : u ⬝ᵥ w = 1) : ¬ U ≤ W.euclideanDual := by
  intro hle
  have h0 := Submodule.mem_euclideanDual.mp (hle hu) w hw
  rw [dotProduct_comm, hd] at h0
  exact one_ne_zero h0

/-- Exact Table 1 proper $5$-coloring of the reduced subspace orthogonality graph
$\mathcal{O}_4^*$. -/
noncomputable def nikandishFiveColoring :
    (nonzeroSubspaceOrthogGraph 4).Coloring (Fin 5) :=
  SimpleGraph.Coloring.mk (fun U ↦ nikandishSubspaceColor U.1) fun {U W} hadj hc ↦ by
    rw [nonzeroSubspaceOrthogGraph_adj] at hadj
    rcases hadj with ⟨hne, hle⟩
    let k₁ : Fin 66 := table1Equiv.symm U
    let k₂ : Fin 66 := table1Equiv.symm W
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (table1Equiv.symm.injective h)
    have hU_eq : table1SubspaceSpan k₁ = U.1 :=
      congrArg Subtype.val (table1Equiv.apply_symm_apply U)
    have hW_eq : table1SubspaceSpan k₂ = W.1 :=
      congrArg Subtype.val (table1Equiv.apply_symm_apply W)
    have hU_col : nikandishSubspaceColor U.1 = (table1Entry4Nat k₁.1).2 := by
      rw [← hU_eq]
      exact nikandishSubspaceColor_table1SubspaceSpan k₁
    have hW_col : nikandishSubspaceColor W.1 = (table1Entry4Nat k₂.1).2 := by
      rw [← hW_eq]
      exact nikandishSubspaceColor_table1SubspaceSpan k₂
    rw [hU_col, hW_col] at hc
    obtain ⟨g₁, hg₁, g₂, hg₂, hdot⟩ := table1Entry4_same_color_dot k₁ k₂ hk_ne hc
    have hg₁_U : bitVec4Nat g₁ ∈ U.1 := hU_eq ▸ Submodule.subset_span ⟨g₁, hg₁, rfl⟩
    have hg₂_W : bitVec4Nat g₂ ∈ W.1 := hW_eq ▸ Submodule.subset_span ⟨g₂, hg₂, rfl⟩
    have hdot' : bitVec4Nat g₁ ⬝ᵥ bitVec4Nat g₂ = 1 := by
      rw [bitVec4Nat_dotProduct, hdot]
      rfl
    exact not_le_euclideanDual_of_mem_dotProduct_one hg₁_U hg₂_W hdot' hle

@[simp, grind =]
theorem nikandishFiveColoring_apply
    (U : {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥}) :
    nikandishFiveColoring U = nikandishSubspaceColor U.1 :=
  rfl.symm

private lemma natCard_colorClass_eq (c : Fin 5) :
    Nat.card {U // nikandishFiveColoring U = c} =
      (Finset.univ.filter fun k : Fin 66 ↦ (table1Entry4Nat k.1).2 = c).card := by
  have heq :
      ∀ k : Fin 66, nikandishFiveColoring (table1Equiv k) = (table1Entry4Nat k.1).2 := by
    intro k
    rw [nikandishFiveColoring_apply]
    exact nikandishSubspaceColor_table1SubspaceSpan k
  let e : {k : Fin 66 // (table1Entry4Nat k.1).2 = c} ≃
      {U // nikandishFiveColoring U = c} :=
    { toFun := fun k ↦ ⟨table1Equiv k.1, (heq k.1).trans k.2⟩
      invFun := fun U ↦ ⟨table1Equiv.symm U.1, by
        rw [← heq (table1Equiv.symm U.1), table1Equiv.apply_symm_apply]
        exact U.2⟩
      left_inv := fun k ↦ Subtype.ext (table1Equiv.symm_apply_apply k.1)
      right_inv := fun U ↦ Subtype.ext (table1Equiv.apply_symm_apply U.1) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Exact sizes of the five color classes of `nikandishFiveColoring` matching Table 1 of
`arXiv:2609.22769v2`: $(29, 20, 9, 6, 2)$ for colors $0, 1, 2, 3, 4$ (Table 1 colors
$1, 2, 3, 4, 5$). -/
theorem nikandishFiveColoring_class_cards :
    Nat.card {U // nikandishFiveColoring U = 0} = 29 ∧
      Nat.card {U // nikandishFiveColoring U = 1} = 20 ∧
      Nat.card {U // nikandishFiveColoring U = 2} = 9 ∧
      Nat.card {U // nikandishFiveColoring U = 3} = 6 ∧
      Nat.card {U // nikandishFiveColoring U = 4} = 2 := by
  rw [natCard_colorClass_eq 0, natCard_colorClass_eq 1, natCard_colorClass_eq 2,
    natCard_colorClass_eq 3, natCard_colorClass_eq 4]
  decide

/-- The reduced subspace orthogonality graph $\mathcal{O}_4^*$ is $5$-colorable. -/
theorem colorable_five_nonzeroSubspaceOrthogGraph_four :
    (nonzeroSubspaceOrthogGraph 4).Colorable 5 :=
  ⟨nikandishFiveColoring⟩

end FiveColoring

end Papers.arxiv_2609_22769

end
