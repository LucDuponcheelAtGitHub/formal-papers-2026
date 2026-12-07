module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jagiella,
   "On canonicity of almost linear minimal orders", arXiv:2609.36313 (v2),
   https://arxiv.org/abs/2609.36313v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36313.MinimalOrders

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Stable Embeddedness and Minimality of the Lower Part in Pure Minimal Orders

This module formalizes the pure-order trace equivalence, minimality, and stable embeddedness of
`L(M)` in Section 5 (Theorem 5.1, `minimal2.tex`, lines 435–444, proving `[Jag14, Theorem 6]`
from first principles) of Grzegorz Jagiella, *On canonicity of almost linear minimal orders*
(`arXiv:2609.36313v2`), under standard Lean axioms.

## Main declarations

- `lowerPart_lowerPart_eq_univ`, `isTypeOm_lowerPart_strictOrder`,
  `isNormalized_lowerPart_strictOrder`: `L(L(M)) = L(M)` and `Type(ω)` normalization of
  `(L(M), <)`.
- `definable_lowerPart_trace_of_definable`,
  `exists_lowerPart_definable_trace_of_definable_lowerPart`,
  `exists_trace_of_definable_lowerPart`, `definable_lowerPart_iff_exists_trace`,
  `definableRel₂_lowerPart_iff_exists_trace`,
  `exists_definableRel₂_trace_of_definableRel₂_lowerPart`: exact correspondence between subsets
  and binary relations definable in `(L(M), <)` and traces of subsets definable in `(M, <)`.
- `isMinimal_lowerPart_strictOrder`, `stablyEmbedded_lowerPart_strictOrder`: minimality and stable
  embeddedness of `(L(M), <)` in `(M, <)`.

## Source correspondence

- Section 5 (Theorem 5.1, `minimal2.tex`, lines 435–444):
  `exists_trace_of_definable_lowerPart`, `definable_lowerPart_trace_of_definable`,
  `definable_lowerPart_iff_exists_trace`, `definableRel₂_lowerPart_iff_exists_trace`,
  `isMinimal_lowerPart_strictOrder`, `stablyEmbedded_lowerPart_strictOrder`,
  `lowerPart_lowerPart_eq_univ`, `isTypeOm_lowerPart_strictOrder`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open Set FirstOrder FirstOrder.Language

universe w

/-! ### 1. `Type(ω)` Property of `L(M)` -/

section TypeOmLowerPart

/-- Every element of `L(M)` lies in `L(L(M))` under the restricted order `<`. -/
theorem lowerPart_lowerPart_eq_univ (M : Type w) [LT M] :
    lowerPart ((· < ·) : ↥(lowerPart ((· < ·) : M → M → Prop)) →
      ↥(lowerPart ((· < ·) : M → M → Prop)) → Prop) = Set.univ := by
  ext a; simp only [mem_lowerPart_iff, mem_univ, iff_true]
  exact a.2.preimage Subtype.val_injective.injOn

/-- The restricted order `<` on `L(M)` is of `Type(ω)`. -/
theorem isTypeOm_lowerPart_strictOrder (M : Type w) [LT M] :
    IsTypeOm ((· < ·) : ↥(lowerPart ((· < ·) : M → M → Prop)) →
      ↥(lowerPart ((· < ·) : M → M → Prop)) → Prop) := by
  rw [isTypeOm_iff, lowerPart_lowerPart_eq_univ, compl_univ]; exact Set.finite_empty

/-- The restricted order `<` on `L(M)` is normalized (`L(L(M)) = L(M)`). -/
theorem isNormalized_lowerPart_strictOrder (M : Type w) [LT M] :
    IsNormalized ((· < ·) : ↥(lowerPart ((· < ·) : M → M → Prop)) →
      ↥(lowerPart ((· < ·) : M → M → Prop)) → Prop) :=
  Or.inl ⟨isTypeOm_lowerPart_strictOrder M, lowerPart_lowerPart_eq_univ M⟩

end TypeOmLowerPart

/-! ### 2. Rectangular L–U Decomposition of Pure-Order Formulas -/

section RectDecomposition

private abbrev LowerSub (M : Type w) [LT M] := ↥(lowerPart ((· < ·) : M → M → Prop))
private abbrev UpperSub (M : Type w) [LT M] := ↥(upperPart ((· < ·) : M → M → Prop))
private abbrev IncompSub (M : Type w) [LT M] := ↥(incompPart ((· < ·) : M → M → Prop))

private lemma finite_incompPart_of_infinite_lowerPart {M : Type w} [LT M]
    [IsStrictOrder M (· < ·)]
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    (hLinf : (lowerPart ((· < ·) : M → M → Prop)).Infinite) :
    (incompPart ((· < ·) : M → M → Prop)).Finite := by
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  let R : M → M → Prop := (· < ·)
  rcases isType_cases hmin (definableRel₂_lt Set.univ) with h₀ | hOm | hmO | hOmO
  · exact (hLinf (h₀.subset (disjoint_lowerPart_incompPart R hmin).subset_compl_right)).elim
  · exact hOm.subset (disjoint_lowerPart_incompPart R hmin).symm.subset_compl_right
  · exact (hLinf (hmO.subset (disjoint_lowerPart_upperPart R hmin).subset_compl_right)).elim
  · exact hOmO.2.2

private def IsRectDecomp {M : Type w} [LT M] (r s : ℕ)
    (P : (Fin r → LowerSub M) → (Fin s → UpperSub M) → Prop) : Prop :=
  let _ : Language.strictOrder.Structure (LowerSub M) := strictOrderStructure (LowerSub M)
  ∃ (t : ℕ) (A : Fin t → Set (Fin r → LowerSub M)) (B : Fin t → Set (Fin s → UpperSub M)),
    (∀ j : Fin t, (Set.univ : Set (LowerSub M)).Definable Language.strictOrder (A j)) ∧
    ∀ (x : Fin r → LowerSub M) (y : Fin s → UpperSub M), P x y ↔ ∃ j : Fin t, x ∈ A j ∧ y ∈ B j

private lemma IsRectDecomp.congr {M : Type w} [LT M] {r s : ℕ}
    {P Q : (Fin r → LowerSub M) → (Fin s → UpperSub M) → Prop}
    (hP : IsRectDecomp r s P) (hPQ : ∀ x y, P x y ↔ Q x y) : IsRectDecomp r s Q :=
  let ⟨t, A, B, hA, hiff⟩ := hP
  ⟨t, A, B, hA, fun x y ↦ (hPQ x y).symm.trans (hiff x y)⟩
private lemma isRectDecomp_false {M : Type w} [LT M] (r s : ℕ) :
    IsRectDecomp (M := M) r s (fun _ _ ↦ False) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j,
    fun _ _ ↦ ⟨False.elim, fun ⟨j, _⟩ ↦ Fin.elim0 j⟩⟩
private lemma isRectDecomp_true {M : Type w} [LT M] (r s : ℕ) :
    IsRectDecomp (M := M) r s (fun _ _ ↦ True) := by
  let _ : Language.strictOrder.Structure (LowerSub M) := strictOrderStructure (LowerSub M)
  exact ⟨1, fun _ ↦ Set.univ, fun _ ↦ Set.univ, fun _ ↦ Set.definable_univ,
    fun _ _ ↦ ⟨fun _ ↦ ⟨0, trivial, trivial⟩, fun _ ↦ trivial⟩⟩
private lemma isRectDecomp_left {M : Type w} [LT M] {r s : ℕ} {A₀ : Set (Fin r → LowerSub M)}
    (hA₀ : @Set.Definable (LowerSub M) (Set.univ : Set (LowerSub M)) Language.strictOrder
      (strictOrderStructure (LowerSub M)) (Fin r) A₀) :
    IsRectDecomp r s (fun x _ ↦ x ∈ A₀) :=
  ⟨1, fun _ ↦ A₀, fun _ ↦ Set.univ, fun _ ↦ hA₀,
    fun _ _ ↦ ⟨fun h ↦ ⟨0, h, trivial⟩, fun ⟨_, h, _⟩ ↦ h⟩⟩
private lemma isRectDecomp_right {M : Type w} [LT M] {r s : ℕ}
    (B₀ : Set (Fin s → UpperSub M)) : IsRectDecomp (M := M) r s (fun _ y ↦ y ∈ B₀) := by
  let _ : Language.strictOrder.Structure (LowerSub M) := strictOrderStructure (LowerSub M)
  exact ⟨1, fun _ ↦ Set.univ, fun _ ↦ B₀, fun _ ↦ Set.definable_univ,
    fun _ _ ↦ ⟨fun h ↦ ⟨0, trivial, h⟩, fun ⟨_, _, h⟩ ↦ h⟩⟩

private lemma IsRectDecomp.or {M : Type w} [LT M] {r s : ℕ}
    {P₁ P₂ : (Fin r → LowerSub M) → (Fin s → UpperSub M) → Prop}
    (h₁ : IsRectDecomp r s P₁) (h₂ : IsRectDecomp r s P₂) :
    IsRectDecomp r s (fun x y ↦ P₁ x y ∨ P₂ x y) := by
  obtain ⟨t₁, A₁, B₁, hA₁, hiff₁⟩ := h₁; obtain ⟨t₂, A₂, B₂, hA₂, hiff₂⟩ := h₂
  refine ⟨t₁ + t₂, Fin.addCases A₁ A₂, Fin.addCases B₁ B₂,
    fun j ↦ Fin.addCases (fun i ↦ by simpa using hA₁ i) (fun i ↦ by simpa using hA₂ i) j,
    fun x y ↦ ?_⟩
  dsimp only; rw [hiff₁, hiff₂]
  refine ⟨fun h ↦ h.elim
    (fun ⟨j₁, hx, hy⟩ ↦ ⟨Fin.castAdd t₂ j₁, by simpa using hx, by simpa using hy⟩)
    (fun ⟨j₂, hx, hy⟩ ↦ ⟨Fin.natAdd t₁ j₂, by simpa using hx, by simpa using hy⟩), ?_⟩
  rintro ⟨j, hxy⟩; revert hxy
  exact Fin.addCases (fun j₁ h ↦ Or.inl ⟨j₁, by simpa using h.1, by simpa using h.2⟩)
    (fun j₂ h ↦ Or.inr ⟨j₂, by simpa using h.1, by simpa using h.2⟩) j

private lemma IsRectDecomp.biUnion_finset {M : Type w} [LT M] {r s : ℕ} {ι : Type*}
    (F : Finset ι) {P : ι → (Fin r → LowerSub M) → (Fin s → UpperSub M) → Prop}
    (hP : ∀ i ∈ F, IsRectDecomp r s (P i)) :
    IsRectDecomp r s (fun x y ↦ ∃ i ∈ F, P i x y) := by
  classical
  induction F using Finset.induction with
  | empty => exact (isRectDecomp_false r s).congr fun _ _ ↦ by simp
  | @insert a G _ ih =>
    exact ((hP a (Finset.mem_insert_self a G)).or
      (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))).congr fun _ _ ↦ by simp

private lemma IsRectDecomp.and {M : Type w} [LT M] {r s : ℕ}
    {P₁ P₂ : (Fin r → LowerSub M) → (Fin s → UpperSub M) → Prop}
    (h₁ : IsRectDecomp r s P₁) (h₂ : IsRectDecomp r s P₂) :
    IsRectDecomp r s (fun x y ↦ P₁ x y ∧ P₂ x y) := by
  let _ : Language.strictOrder.Structure (LowerSub M) := strictOrderStructure (LowerSub M)
  obtain ⟨t₁, A₁, B₁, hA₁, hiff₁⟩ := h₁; obtain ⟨t₂, A₂, B₂, hA₂, hiff₂⟩ := h₂
  refine ⟨t₁ * t₂,
    fun k ↦ A₁ (finProdFinEquiv.symm k).1 ∩ A₂ (finProdFinEquiv.symm k).2,
    fun k ↦ B₁ (finProdFinEquiv.symm k).1 ∩ B₂ (finProdFinEquiv.symm k).2,
    fun k ↦ (hA₁ _).inter (hA₂ _), fun x y ↦ ?_⟩
  dsimp only; rw [hiff₁, hiff₂]
  exact ⟨fun ⟨⟨j₁, hx₁, hy₁⟩, ⟨j₂, hx₂, hy₂⟩⟩ ↦
      ⟨finProdFinEquiv (j₁, j₂), by simp [hx₁, hx₂], by simp [hy₁, hy₂]⟩,
    fun ⟨k, ⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩ ↦
      ⟨⟨(finProdFinEquiv.symm k).1, hx₁, hy₁⟩, ⟨(finProdFinEquiv.symm k).2, hx₂, hy₂⟩⟩⟩

private lemma isRectDecomp_not_aux {M : Type w} [LT M] {r s : ℕ} :
    ∀ (t : ℕ) (A : Fin t → Set (Fin r → LowerSub M)) (B : Fin t → Set (Fin s → UpperSub M)),
      (∀ j : Fin t, @Set.Definable (LowerSub M) (Set.univ : Set (LowerSub M)) Language.strictOrder
        (strictOrderStructure (LowerSub M)) (Fin r) (A j)) →
      IsRectDecomp r s (fun x y ↦ ¬ ∃ j : Fin t, x ∈ A j ∧ y ∈ B j)
  | 0, _, _, _ =>
    (isRectDecomp_true r s).congr fun _ _ ↦ ⟨fun _ ⟨j, _⟩ ↦ Fin.elim0 j, fun _ ↦ trivial⟩
  | t + 1, A, B, hA => by
    let _ : Language.strictOrder.Structure (LowerSub M) := strictOrderStructure (LowerSub M)
    have hlast := (isRectDecomp_left (s := s) (hA (Fin.last t)).compl).or
      (isRectDecomp_right (B (Fin.last t))ᶜ)
    have hinit := isRectDecomp_not_aux t (fun j ↦ A j.castSucc) (fun j ↦ B j.castSucc)
      (fun j ↦ hA j.castSucc)
    refine (hinit.and hlast).congr fun x y ↦ ?_
    rw [Fin.exists_fin_succ']; simp only [mem_compl_iff, not_or, not_and_or]

private lemma IsRectDecomp.not {M : Type w} [LT M] {r s : ℕ}
    {P : (Fin r → LowerSub M) → (Fin s → UpperSub M) → Prop} (h : IsRectDecomp r s P) :
    IsRectDecomp r s (fun x y ↦ ¬ P x y) :=
  let ⟨t, A, B, hA, hiff⟩ := h
  (isRectDecomp_not_aux t A B hA).congr fun x y ↦ not_congr (hiff x y).symm
private lemma IsRectDecomp.imp {M : Type w} [LT M] {r s : ℕ}
    {P₁ P₂ : (Fin r → LowerSub M) → (Fin s → UpperSub M) → Prop}
    (h₁ : IsRectDecomp r s P₁) (h₂ : IsRectDecomp r s P₂) :
    IsRectDecomp r s (fun x y ↦ P₁ x y → P₂ x y) :=
  (h₁.not.or h₂).congr fun _ _ ↦ imp_iff_not_or.symm
private lemma IsRectDecomp.exists_left {M : Type w} [LT M] {r s : ℕ}
    {P : (Fin (r + 1) → LowerSub M) → (Fin s → UpperSub M) → Prop}
    (h : IsRectDecomp (r + 1) s P) : IsRectDecomp r s (fun x y ↦ ∃ zL, P (Fin.snoc x zL) y) := by
  let _ : Language.strictOrder.Structure (LowerSub M) := strictOrderStructure (LowerSub M)
  obtain ⟨t, A, B, hA, hiff⟩ := h
  let f : Fin (r + 1) → Fin r ⊕ Fin 1 := Fin.lastCases (Sum.inr 0) Sum.inl
  have hf_eq : ∀ (x : Fin r → LowerSub M) (u : Fin 1 → LowerSub M),
      Sum.elim x u ∘ f = Fin.snoc x (u 0) := fun x u ↦ by
    ext i; exact Fin.lastCases (by simp [f]) (fun j ↦ by simp [f]) i
  refine ⟨t, fun j ↦ {x | ∃ u : Fin 1 → LowerSub M, Sum.elim x u ∈ (fun g ↦ g ∘ f) ⁻¹' A j}, B,
    fun j ↦ ((hA j).preimage_comp f).exists_of_finite, fun x y ↦ ?_⟩
  simp only [hiff, mem_ofPred_eq, mem_preimage, hf_eq]
  exact ⟨fun ⟨zL, j, hx, hy⟩ ↦ ⟨j, ⟨fun _ ↦ zL, hx⟩, hy⟩,
    fun ⟨j, ⟨u, hx⟩, hy⟩ ↦ ⟨u 0, j, hx, hy⟩⟩
private lemma IsRectDecomp.exists_right {M : Type w} [LT M] {r s : ℕ}
    {P : (Fin r → LowerSub M) → (Fin (s + 1) → UpperSub M) → Prop}
    (h : IsRectDecomp r (s + 1) P) : IsRectDecomp r s (fun x y ↦ ∃ zU, P x (Fin.snoc y zU)) := by
  obtain ⟨t, A, B, hA, hiff⟩ := h
  refine ⟨t, A, fun j ↦ {y | ∃ zU, Fin.snoc y zU ∈ B j}, hA, fun x y ↦ ?_⟩
  simp only [hiff, mem_ofPred_eq]
  exact ⟨fun ⟨zU, j, hx, hy⟩ ↦ ⟨j, hx, zU, hy⟩, fun ⟨j, hx, zU, hy⟩ ↦ ⟨zU, j, hx, hy⟩⟩
private abbrev VarSpec (r s : ℕ) (M : Type w) := Fin r ⊕ (Fin s ⊕ M)
private def evalRight {M : Type w} [LT M] {s : ℕ} (v : Fin s ⊕ M) (y : Fin s → UpperSub M) : M :=
  match v with | .inl b => (y b).1 | .inr c => c
private def evalSpec {M : Type w} [LT M] {r s : ℕ}
    (u : VarSpec r s M) (x : Fin r → LowerSub M) (y : Fin s → UpperSub M) : M :=
  match u with | .inl a => (x a).1 | .inr v => evalRight v y
private lemma isRectDecomp_eq_left_right {M : Type w} [LT M] [IsStrictOrder M (· < ·)]
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    {r s : ℕ} (a : Fin r) (v : Fin s ⊕ M) :
    IsRectDecomp r s (fun x y ↦ (x a).1 = evalRight v y) := by
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  let _ : Language.strictOrder.Structure (LowerSub M) := strictOrderStructure (LowerSub M)
  match v with
  | .inl b =>
    have hdLU := Set.disjoint_left.mp (disjoint_lowerPart_upperPart ((· < ·) : M → M → Prop) hmin)
    refine (isRectDecomp_false r s).congr fun x y ↦ ⟨False.elim, fun h ↦ ?_⟩
    dsimp [evalRight] at h; exact hdLU (x a).2 (h ▸ (y b).2)
  | .inr c =>
    by_cases hc : c ∈ lowerPart ((· < ·) : M → M → Prop)
    · have hd : (Set.univ : Set (LowerSub M)).Definable Language.strictOrder
          {x : Fin r → LowerSub M | x a = ⟨c, hc⟩} :=
        (Set.Definable.singleton_of_mem Language.strictOrder
          (Set.mem_univ (⟨c, hc⟩ : LowerSub M))).preimage_comp (fun _ : Fin 1 ↦ a)
      exact (isRectDecomp_left hd).congr fun x _ ↦ Subtype.ext_iff
    · refine (isRectDecomp_false r s).congr fun x _ ↦ ⟨False.elim, fun h ↦ ?_⟩
      dsimp [evalRight] at h; exact hc (h ▸ (x a).2)

private lemma isRectDecomp_eq {M : Type w} [LT M] [IsStrictOrder M (· < ·)]
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    {r s : ℕ} (u₁ u₂ : VarSpec r s M) :
    IsRectDecomp r s (fun x y ↦ evalSpec u₁ x y = evalSpec u₂ x y) := by
  let _ : Language.strictOrder.Structure (LowerSub M) := strictOrderStructure (LowerSub M)
  match u₁, u₂ with
  | .inl a₁, .inl a₂ =>
    have hd : (Set.univ : Set (LowerSub M)).Definable Language.strictOrder
        {x : Fin r → LowerSub M | x a₁ = x a₂} :=
      (Set.Definable.diagonal Language.strictOrder
        (Set.univ : Set (LowerSub M))).preimage_comp ![a₁, a₂]
    exact (isRectDecomp_left hd).congr fun x _ ↦ Subtype.ext_iff
  | .inl a, .inr v => exact isRectDecomp_eq_left_right hmin a v
  | .inr v, .inl a => exact (isRectDecomp_eq_left_right hmin a v).congr fun _ _ ↦ eq_comm
  | .inr v₁, .inr v₂ => exact isRectDecomp_right {y | evalRight v₁ y = evalRight v₂ y}

private lemma isRectDecomp_lt {M : Type w} [LT M] [IsStrictOrder M (· < ·)]
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    {r s : ℕ} (u₁ u₂ : VarSpec r s M) :
    IsRectDecomp r s (fun x y ↦ evalSpec u₁ x y < evalSpec u₂ x y) := by
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  let _ : Language.strictOrder.Structure (LowerSub M) := strictOrderStructure (LowerSub M)
  match u₁, u₂ with
  | .inl a₁, .inl a₂ =>
    exact isRectDecomp_left
      ((definableRel₂_lt (Set.univ : Set (LowerSub M))).preimage_comp ![a₁, a₂])
  | .inl a, .inr (.inl b) =>
    exact (isRectDecomp_true r s).congr fun x y ↦
      ⟨fun _ ↦ rel_of_mem_lowerPart_of_mem_upperPart hmin (x a).2 (y b).2, fun _ ↦ trivial⟩
  | .inr (.inl b), .inl a =>
    exact (isRectDecomp_false r s).congr fun x y ↦
      ⟨False.elim, fun h ↦ asymm (rel_of_mem_lowerPart_of_mem_upperPart hmin (x a).2 (y b).2) h⟩
  | .inl a, .inr (.inr c) =>
    rcases mem_lowerPart_or_upperPart_or_incompPart hmin (definableRel₂_lt Set.univ) c with
      hcL | hcU | hcI
    · exact isRectDecomp_left (((definableRel₂_lt (Set.univ : Set (LowerSub M))).definable₁_left
        (Set.mem_univ (⟨c, hcL⟩ : LowerSub M))).preimage_comp (fun _ : Fin 1 ↦ a))
    · exact (isRectDecomp_true r s).congr fun x _ ↦
        ⟨fun _ ↦ rel_of_mem_lowerPart_of_mem_upperPart hmin (x a).2 hcU, fun _ ↦ trivial⟩
    · have hfin : {z : LowerSub M | (z : M) < c}.Finite :=
        (finite_lowerCone_of_mem_incompPart hcI).preimage Subtype.val_injective.injOn
      exact isRectDecomp_left
        ((definable₁_of_finite (L := strictOrder) hfin).preimage_comp (fun _ : Fin 1 ↦ a))
  | .inr (.inr c), .inl a =>
    by_cases hcL : c ∈ lowerPart ((· < ·) : M → M → Prop)
    · exact isRectDecomp_left (((definableRel₂_lt (Set.univ : Set (LowerSub M))).definable₁_right
        (Set.mem_univ (⟨c, hcL⟩ : LowerSub M))).preimage_comp (fun _ : Fin 1 ↦ a))
    · exact (isRectDecomp_false r s).congr fun x _ ↦
        ⟨False.elim, fun h ↦ hcL (mem_lowerPart_of_rel (x a).2 h)⟩
  | .inr v₁, .inr v₂ => exact isRectDecomp_right {y | evalRight v₁ y < evalRight v₂ y}

private lemma realize_term_strictOrder {M : Type w} [LT M] {β : Type*}
    (t : Language.strictOrder.Term β) (env : β → M) :
    @Term.realize Language.strictOrder M (strictOrderStructure M) β env t =
      env (strictOrder.Term.toVar t) := by
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  rw [← strictOrder.Term.var_toVar t]; rfl
private def extendAssign {α : Type*} {k r s r' s' : ℕ} {M : Type w}
    (mapOld : VarSpec r s M → VarSpec r' s' M) (lastVal : VarSpec r' s' M)
    (assign : (α ⊕ Fin k) → VarSpec r s M) : (α ⊕ Fin (k + 1)) → VarSpec r' s' M :=
  Sum.elim (fun a ↦ mapOld (assign (.inl a)))
    (Fin.lastCases lastVal (fun j ↦ mapOld (assign (.inr j))))
private lemma eval_extendAssign {M : Type w} [LT M] {α : Type*} {k r s r' s' : ℕ}
    (mapOld : VarSpec r s M → VarSpec r' s' M) (lastVal : VarSpec r' s' M)
    (assign : (α ⊕ Fin k) → VarSpec r s M) (x : Fin r → LowerSub M) (y : Fin s → UpperSub M)
    (x' : Fin r' → LowerSub M) (y' : Fin s' → UpperSub M) (z : M)
    (hmap : ∀ u, evalSpec (mapOld u) x' y' = evalSpec u x y)
    (hlast : evalSpec lastVal x' y' = z) :
    (fun a ↦ evalSpec (extendAssign mapOld lastVal assign (.inl a)) x' y') =
        (fun a ↦ evalSpec (assign (.inl a)) x y) ∧
      (fun i ↦ evalSpec (extendAssign mapOld lastVal assign (.inr i)) x' y') =
        Fin.snoc (fun j ↦ evalSpec (assign (.inr j)) x y) z :=
  ⟨funext fun a ↦ hmap _, funext fun i ↦ Fin.lastCases (by simpa [extendAssign] using hlast)
    (fun j ↦ by simpa [extendAssign] using hmap _) i⟩

private lemma isRectDecomp_boundedFormula {M : Type w} [LT M] [IsStrictOrder M (· < ·)]
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    (hLinf : (lowerPart ((· < ·) : M → M → Prop)).Infinite) {α : Type*} :
    ∀ {k : ℕ} (φ : Language.strictOrder.BoundedFormula α k) (r s : ℕ)
      (assign : (α ⊕ Fin k) → VarSpec r s M),
      IsRectDecomp r s (fun x y ↦
        @BoundedFormula.Realize Language.strictOrder M (strictOrderStructure M) α k φ
          (fun a ↦ evalSpec (assign (.inl a)) x y)
          (fun i ↦ evalSpec (assign (.inr i)) x y))
  | _, .falsum, r, s, _ => isRectDecomp_false r s
  | _, .equal t₁ t₂, r, s, assign => by
    let _ : Language.strictOrder.Structure M := strictOrderStructure M
    refine (isRectDecomp_eq hmin (assign (strictOrder.Term.toVar t₁))
      (assign (strictOrder.Term.toVar t₂))).congr fun x y ↦ ?_
    simp only [BoundedFormula.Realize, realize_term_strictOrder]
    cases h₁ : strictOrder.Term.toVar t₁ <;> cases h₂ : strictOrder.Term.toVar t₂ <;> rfl
  | _, .rel R ts, r, s, assign => by
    let _ : Language.strictOrder.Structure M := strictOrderStructure M
    cases R
    refine (isRectDecomp_lt hmin (assign (strictOrder.Term.toVar (ts 0)))
      (assign (strictOrder.Term.toVar (ts 1)))).congr fun x y ↦ ?_
    simp only [BoundedFormula.Realize]
    change _ ↔ Term.realize _ (ts 0) < Term.realize _ (ts 1)
    rw [realize_term_strictOrder, realize_term_strictOrder]
    cases h₁ : strictOrder.Term.toVar (ts 0) <;> cases h₂ : strictOrder.Term.toVar (ts 1) <;> rfl
  | _, .imp f₁ f₂, r, s, assign =>
    (isRectDecomp_boundedFormula hmin hLinf f₁ r s assign).imp
      (isRectDecomp_boundedFormula hmin hLinf f₂ r s assign)
  | k, .all f, r, s, assign => by
    classical
    let _ : Language.strictOrder.Structure M := strictOrderStructure M
    have hI_fin := finite_incompPart_of_infinite_lowerPart hmin hLinf
    let I_fin : Finset M := hI_fin.toFinset
    let liftL : VarSpec r s M → VarSpec (r + 1) s M := Sum.map Fin.castSucc id
    let liftU : VarSpec r s M → VarSpec r (s + 1) M := Sum.map id (Sum.map Fin.castSucc id)
    let assignL := extendAssign liftL (.inl (Fin.last r)) assign
    let assignU := extendAssign liftU (.inr (.inl (Fin.last s))) assign
    let assignI (c : M) := extendAssign id (.inr (.inr c)) assign
    have hL_part := (isRectDecomp_boundedFormula hmin hLinf f (r + 1) s assignL).not.exists_left
    have hU_part := (isRectDecomp_boundedFormula hmin hLinf f r (s + 1) assignU).not.exists_right
    have hI_part := IsRectDecomp.biUnion_finset I_fin fun c _ ↦
      (isRectDecomp_boundedFormula hmin hLinf f r s (assignI c)).not
    refine (hL_part.or (hU_part.or hI_part)).not.congr fun x y ↦ ?_
    have heL := fun zL : LowerSub M ↦
      eval_extendAssign liftL (.inl (Fin.last r)) assign x y (Fin.snoc x zL) y zL.1
        (by rintro (_ | _) <;> simp [liftL, evalSpec]) (by simp [evalSpec])
    have heU := fun zU : UpperSub M ↦
      eval_extendAssign liftU (.inr (.inl (Fin.last s))) assign x y x (Fin.snoc y zU) zU.1
        (by rintro (_ | (_ | _)) <;> simp [liftU, evalSpec, evalRight])
        (by simp [evalSpec, evalRight])
    have heI := fun c : M ↦
      eval_extendAssign id (.inr (.inr c)) assign x y x y c (fun _ ↦ rfl) rfl
    simp only [BoundedFormula.realize_all, assignL, assignU, assignI,
      fun zL ↦ (heL zL).1, fun zL ↦ (heL zL).2, fun zU ↦ (heU zU).1, fun zU ↦ (heU zU).2,
      fun c ↦ (heI c).1, fun c ↦ (heI c).2]
    refine ⟨fun h z ↦ ?_, fun hall h ↦ ?_⟩
    · by_contra hnz
      rcases mem_lowerPart_or_upperPart_or_incompPart hmin (definableRel₂_lt Set.univ) z with
        hzL | hzU | hzI
      exacts [h (Or.inl ⟨⟨z, hzL⟩, hnz⟩), h (Or.inr (Or.inl ⟨⟨z, hzU⟩, hnz⟩)),
        h (Or.inr (Or.inr ⟨z, hI_fin.mem_toFinset.mpr hzI, hnz⟩))]
    · rcases h with ⟨zL, hz⟩ | ⟨zU, hz⟩ | ⟨c, _, hz⟩
      exacts [hz (hall zL.1), hz (hall zU.1), hz (hall c)]

end RectDecomposition

/-! ### 3. Trace Definability in Both Directions -/

section TraceEquivalence

variable {M : Type w} [LT M] [IsStrictOrder M (· < ·)]

/-- For any subset `X ⊆ M^n` definable with parameters in `(M, <)`, its trace on `L(M)^n` is
definable with parameters in `(L(M), <)`. -/
theorem definable_lowerPart_trace_of_definable
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    (hLinf : (lowerPart ((· < ·) : M → M → Prop)).Infinite) {n : ℕ} {X : Set (Fin n → M)}
    (hX : @Set.Definable M (Set.univ : Set M) Language.strictOrder (strictOrderStructure M)
      (Fin n) X) :
    @Set.Definable ↥(lowerPart ((· < ·) : M → M → Prop))
      (Set.univ : Set ↥(lowerPart ((· < ·) : M → M → Prop))) Language.strictOrder
      (strictOrderStructure ↥(lowerPart ((· < ·) : M → M → Prop))) (Fin n)
      ((fun v : Fin n → ↥(lowerPart ((· < ·) : M → M → Prop)) ↦ Subtype.val ∘ v) ⁻¹' X) := by
  classical
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  let _ : Language.strictOrder.Structure (LowerSub M) := strictOrderStructure (LowerSub M)
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hX
  let assign : ((↥(Set.univ : Set M) ⊕ Fin n) ⊕ Fin 0) → VarSpec n 0 M :=
    Sum.elim (Sum.elim (fun c ↦ .inr (.inr c.1)) (fun a ↦ .inl a)) Fin.elim0
  obtain ⟨t, A, B, hA, hiff⟩ := isRectDecomp_boundedFormula hmin hLinf φ n 0 assign
  let y₀ : Fin 0 → UpperSub M := Fin.elim0
  let J : Finset (Fin t) := Finset.univ.filter fun j : Fin t ↦ y₀ ∈ B j
  convert Set.definable_biUnion_finset hA J using 1; ext x
  have hval : (fun a : ↥(Set.univ : Set M) ⊕ Fin n ↦ evalSpec (assign (.inl a)) x y₀) =
      Sum.elim Subtype.val (Subtype.val ∘ x) := by ext (_ | _) <;> rfl
  have hxs : (fun i : Fin 0 ↦ evalSpec (assign (.inr i)) x y₀) = default := Subsingleton.elim _ _
  have hx := hiff x y₀; dsimp only at hx
  change BoundedFormula.Realize φ (Sum.elim Subtype.val (Subtype.val ∘ x)) default ↔
    x ∈ ⋃ j ∈ J, A j
  rw [← hval, ← hxs, hx]
  simp only [mem_iUnion, J, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  exact ⟨fun ⟨j, hxA, hyB⟩ ↦ ⟨j, hyB, hxA⟩, fun ⟨j, hyB, hxA⟩ ↦ ⟨j, hxA, hyB⟩⟩

private lemma finite_range_upperSections_of_definable
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    (hLinf : (lowerPart ((· < ·) : M → M → Prop)).Infinite) {n : ℕ} {S : Set (Fin (n + 1) → M)}
    (hS : @Set.Definable M (Set.univ : Set M) Language.strictOrder (strictOrderStructure M)
      (Fin (n + 1)) S) :
    (Set.range fun x : Fin n → LowerSub M ↦
      {z : UpperSub M | Fin.snoc (Subtype.val ∘ x) z.1 ∈ S}).Finite := by
  classical
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hS
  let assign : ((↥(Set.univ : Set M) ⊕ Fin (n + 1)) ⊕ Fin 0) → VarSpec n 1 M :=
    Sum.elim (Sum.elim (fun c ↦ .inr (.inr c.1))
      (Fin.lastCases (.inr (.inl 0)) (fun a ↦ .inl a))) Fin.elim0
  obtain ⟨t, A, B, _, hiff⟩ := isRectDecomp_boundedFormula hmin hLinf φ n 1 assign
  have hsec : ∀ (x : Fin n → LowerSub M) (z : UpperSub M),
      φ.Realize (Sum.elim Subtype.val (Fin.snoc (Subtype.val ∘ x) z.1)) ↔
        ∃ j : Fin t, x ∈ A j ∧ (fun _ : Fin 1 ↦ z) ∈ B j := fun x z ↦ by
    have hval : (fun a : ↥(Set.univ : Set M) ⊕ Fin (n + 1) ↦
        evalSpec (assign (.inl a)) x (fun _ ↦ z)) =
        Sum.elim Subtype.val (Fin.snoc (Subtype.val ∘ x) z.1) := by
      ext (_ | i); · rfl
      exact Fin.lastCases (by simp [assign, evalSpec, evalRight])
        (fun a ↦ by simp [assign, evalSpec]) i
    have hxs : (fun i : Fin 0 ↦ evalSpec (assign (.inr i)) x (fun _ ↦ z)) = default :=
      Subsingleton.elim _ _
    have hx := hiff x (fun _ ↦ z); dsimp only at hx
    change BoundedFormula.Realize φ _ default ↔ _; rw [← hval, ← hxs]; exact hx
  refine ((Set.finite_univ : (Set.univ : Set (Set (Fin t))).Finite).image
    (fun J : Set (Fin t) ↦ ⋃ j ∈ J, {z : UpperSub M | (fun _ : Fin 1 ↦ z) ∈ B j})).subset ?_
  rintro _ ⟨x, rfl⟩; refine ⟨{j : Fin t | x ∈ A j}, mem_univ _, Set.ext fun z ↦ ?_⟩
  simp only [mem_ofPred_eq, hsec, mem_iUnion, exists_prop]

private lemma exists_lowerPart_definable_trace_snoc
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    (hLinf : (lowerPart ((· < ·) : M → M → Prop)).Infinite) {n : ℕ} {S : Set (Fin (n + 1) → M)}
    (hS : @Set.Definable M (lowerPart ((· < ·) : M → M → Prop)) Language.strictOrder
      (strictOrderStructure M) (Fin (n + 1)) S) :
    ∃ E : Set (Fin n → M),
      @Set.Definable M (lowerPart ((· < ·) : M → M → Prop)) Language.strictOrder
        (strictOrderStructure M) (Fin n) E ∧
      ∀ x : Fin n → LowerSub M,
        (∃ z : LowerSub M, Fin.snoc (Subtype.val ∘ x) z.1 ∈ S) ↔ (Subtype.val ∘ x) ∈ E := by
  classical
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  let L_set : Set M := lowerPart ((· < ·) : M → M → Prop)
  let W : (Fin n → M) → Set M := fun u ↦ {w : M | ∃ z : M, z < w ∧ Fin.snoc u z ∈ S}
  let W_rel : Set ((Fin n ⊕ Fin 1) → M) := {p | p (.inr 0) ∈ W (p ∘ .inl)}
  have hW_rel : L_set.Definable Language.strictOrder W_rel := by
    let g : Fin (n + 1) → (Fin n ⊕ Fin 1) ⊕ Fin 1 :=
      Fin.lastCases (Sum.inr 0) (fun j ↦ Sum.inl (Sum.inl j))
    have hlt_part : L_set.Definable Language.strictOrder
        {r : ((Fin n ⊕ Fin 1) ⊕ Fin 1) → M | r (Sum.inr 0) < r (Sum.inl (Sum.inr 0))} :=
      (definableRel₂_lt L_set).preimage_comp ![Sum.inr 0, Sum.inl (Sum.inr 0)]
    convert (hlt_part.inter (hS.preimage_comp g)).exists_of_finite using 1; ext p
    simp only [W_rel, W, mem_ofPred_eq, mem_inter_iff, mem_preimage, Sum.elim_inr, Sum.elim_inl]
    refine ⟨fun ⟨z, hzw, hzS⟩ ↦ ⟨fun _ ↦ z, hzw, ?_⟩, fun ⟨q, hqw, hqS⟩ ↦ ⟨q 0, hqw, ?_⟩⟩
    · convert hzS using 1; ext i; exact Fin.lastCases (by simp [g]) (fun j ↦ by simp [g]) i
    · convert hqS using 1; ext i; exact Fin.lastCases (by simp [g]) (fun j ↦ by simp [g]) i
  have hW_def₁ : ∀ u : Fin n → M, (Set.univ : Set M).Definable₁ Language.strictOrder (W u) :=
    fun u ↦ by
      have hmap : (Set.univ : Set M).DefinableMap Language.strictOrder
          (fun v : Fin 1 → M ↦ Sum.elim u v) := fun
        | .inl j => Language.strictOrder.definableFun_const (Fin 1) (mem_univ (u j))
        | .inr 0 => DefinableFun.proj Language.strictOrder (i := 0)
      simpa [Set.Definable₁, W_rel, Sum.elim_comp_inl] using
        (hW_rel.mono (subset_univ L_set)).preimage_map hmap
  have hW_fin_of_neg : ∀ x : Fin n → LowerSub M,
      (¬ ∃ z : LowerSub M, Fin.snoc (Subtype.val ∘ x) z.1 ∈ S) →
        (W (Subtype.val ∘ x)).Finite := fun x hneg ↦
    (hmin.2 _ (hW_def₁ (Subtype.val ∘ x))).resolve_right
      (hLinf.mono fun w hwL ⟨z, hzw, hzS⟩ ↦ hneg ⟨⟨z, mem_lowerPart_of_rel hwL hzw⟩, hzS⟩)
  let _ : Finite (IncompSub M) := (finite_incompPart_of_infinite_lowerPart hmin hLinf).to_subtype
  let secU : (Fin n → LowerSub M) → Set (UpperSub M) :=
    fun x ↦ {z | Fin.snoc (Subtype.val ∘ x) z.1 ∈ S}
  let secI : (Fin n → LowerSub M) → Set (IncompSub M) :=
    fun x ↦ {z | Fin.snoc (Subtype.val ∘ x) z.1 ∈ S}
  have hrngU := finite_range_upperSections_of_definable hmin hLinf (hS.mono (subset_univ L_set))
  have hrngI : (Set.range secI).Finite := Set.toFinite _
  let buildW : Set (UpperSub M) × Set (IncompSub M) → Set M := fun p ↦
    {w : M | (∃ z ∈ p.1, z.1 < w) ∨ (∃ z ∈ p.2, z.1 < w)}
  have hW_eq_of_neg : ∀ x : Fin n → LowerSub M,
      (¬ ∃ z : LowerSub M, Fin.snoc (Subtype.val ∘ x) z.1 ∈ S) →
        W (Subtype.val ∘ x) = buildW (secU x, secI x) := fun x hneg ↦ by
    ext w; simp only [W, buildW, secU, secI, mem_ofPred_eq]
    refine ⟨fun ⟨z, hzw, hzS⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨z, hzS, hzw⟩ ↦ ⟨z.1, hzw, hzS⟩)
      (fun ⟨z, hzS, hzw⟩ ↦ ⟨z.1, hzw, hzS⟩)⟩
    rcases mem_lowerPart_or_upperPart_or_incompPart hmin (definableRel₂_lt Set.univ) z with
      hzL | hzU | hzI
    exacts [(hneg ⟨⟨z, hzL⟩, hzS⟩).elim, Or.inl ⟨⟨z, hzU⟩, hzS, hzw⟩, Or.inr ⟨⟨z, hzI⟩, hzS, hzw⟩]
  let fam : Set (Set M) :=
    {D | ∃ x : Fin n → LowerSub M,
      (¬ ∃ z : LowerSub M, Fin.snoc (Subtype.val ∘ x) z.1 ∈ S) ∧ D = W (Subtype.val ∘ x)}
  have hfam_fin : fam.Finite :=
    ((hrngU.prod hrngI).image buildW).subset fun _ ⟨x, hneg, hD⟩ ↦
      ⟨(secU x, secI x), ⟨mem_range_self x, mem_range_self x⟩, hD ▸ (hW_eq_of_neg x hneg).symm⟩
  have hF_bad_fin : (⋃₀ fam).Finite := hfam_fin.sUnion fun _ ⟨x, hneg, hD⟩ ↦
    hD ▸ hW_fin_of_neg x hneg
  let K : ℕ := hF_bad_fin.toFinset.card
  let E : Set (Fin n → M) :=
    {u : Fin n → M | ∃ w : Fin (K + 1) → M, Function.Injective w ∧ ∀ i, w i ∈ W u}
  have hE_def : L_set.Definable Language.strictOrder E := by
    have hpair : ∀ p : Fin (K + 1) × Fin (K + 1), L_set.Definable Language.strictOrder
        {g : (Fin n ⊕ Fin (K + 1)) → M | p.1 = p.2 ∨ g (.inr p.1) ≠ g (.inr p.2)} := fun p ↦ by
      by_cases hp : p.1 = p.2
      · convert (Set.definable_univ : L_set.Definable Language.strictOrder Set.univ) using 1
        ext g; simp [hp]
      · convert ((Set.Definable.diagonal Language.strictOrder L_set).preimage_comp
          ![Sum.inr p.1, Sum.inr p.2]).compl using 1; ext g; simp [hp]
    have hinj_def : L_set.Definable Language.strictOrder
        {g : (Fin n ⊕ Fin (K + 1)) → M |
          ∀ p : Fin (K + 1) × Fin (K + 1), p.1 = p.2 ∨ g (.inr p.1) ≠ g (.inr p.2)} := by
      convert Set.definable_iInter_of_finite hpair using 1; ext g; simp
    have hmem_def : L_set.Definable Language.strictOrder
        {g : (Fin n ⊕ Fin (K + 1)) → M | ∀ i : Fin (K + 1), g (.inr i) ∈ W (g ∘ .inl)} := by
      convert Set.definable_iInter_of_finite (fun i : Fin (K + 1) ↦
        hW_rel.preimage_comp (Sum.map id (fun _ : Fin 1 ↦ i))) using 1
      ext g; simp [W_rel, Function.comp_def]
    convert (hinj_def.inter hmem_def).exists_of_finite using 1
    ext u; simp only [E, mem_ofPred_eq, mem_inter_iff, Sum.elim_inr, Sum.elim_comp_inl]
    exact exists_congr fun w ↦ and_congr_left'
      ⟨fun hinj ⟨i, j⟩ ↦ or_iff_not_imp_left.mpr fun hne hweq ↦ hne (hinj hweq),
        fun h i j hij ↦ (h (i, j)).resolve_right (not_not.mpr hij)⟩
  refine ⟨E, hE_def, fun x ↦ ⟨fun ⟨z₀, hz₀S⟩ ↦ ?_, fun ⟨w, hwinj, hwmem⟩ ↦ ?_⟩⟩
  · have : Infinite M := hmin.1
    have hW_inf : (W (Subtype.val ∘ x)).Infinite :=
      Set.infinite_of_finite_compl (z₀.2.subset fun w hw hzw ↦ hw ⟨z₀.1, hzw, hz₀S⟩)
    let emb := hW_inf.natEmbedding
    exact ⟨fun i ↦ (emb i.1).1,
      Subtype.val_injective.comp (emb.injective.comp Fin.val_injective), fun i ↦ (emb i.1).2⟩
  · by_contra hneg
    have hsub : W (Subtype.val ∘ x) ⊆ ⋃₀ fam := Set.subset_sUnion_of_mem ⟨x, hneg, rfl⟩
    let F := hF_bad_fin.toFinset
    let w' : Fin (K + 1) → ↥F := fun i ↦ ⟨w i, hF_bad_fin.mem_toFinset.mpr (hsub (hwmem i))⟩
    have hle := Fintype.card_le_of_injective w' fun _ _ hij ↦ hwinj (congr_arg Subtype.val hij)
    simp only [Fintype.card_fin, Fintype.card_coe, F, K] at hle; omega

private def evalTermL {α : Type*} {k : ℕ}
    (v : α → LowerSub M) (t : Language.strictOrder.Term (α ⊕ Fin k)) (w : Fin k → M) : M :=
  match strictOrder.Term.toVar t with | .inl a => (v a).1 | .inr i => w i
omit [IsStrictOrder M (· < ·)] in
private lemma evalTermL_comp_val {α : Type*} {k : ℕ}
    (v : α → LowerSub M) (t : Language.strictOrder.Term (α ⊕ Fin k)) (xs : Fin k → LowerSub M) :
    evalTermL v t (Subtype.val ∘ xs) =
      (@Term.realize Language.strictOrder (LowerSub M) (strictOrderStructure (LowerSub M))
        _ (Sum.elim v xs) t).1 := by
  rw [realize_term_strictOrder]; unfold evalTermL; cases strictOrder.Term.toVar t <;> rfl
omit [IsStrictOrder M (· < ·)] in
private lemma definable_pair_evalTermL {α : Type*} {k : ℕ}
    (v : α → LowerSub M) (t₁ t₂ : Language.strictOrder.Term (α ⊕ Fin k)) {R : M → M → Prop}
    (hR : @DefinableRel₂ M (lowerPart ((· < ·) : M → M → Prop)) Language.strictOrder
      (strictOrderStructure M) R) :
    @Set.Definable M (lowerPart ((· < ·) : M → M → Prop)) Language.strictOrder
      (strictOrderStructure M) (Fin k)
      {w : Fin k → M | R (evalTermL v t₁ w) (evalTermL v t₂ w)} := by
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  let L_set : Set M := lowerPart ((· < ·) : M → M → Prop)
  have hterm : ∀ t : Language.strictOrder.Term (α ⊕ Fin k),
      L_set.DefinableFun Language.strictOrder (evalTermL v t) := fun t ↦ by
    unfold evalTermL; cases strictOrder.Term.toVar t with
    | inl a => exact Language.strictOrder.definableFun_const (Fin k) (v a).2
    | inr i => exact DefinableFun.proj Language.strictOrder (i := i)
  let pairMap : (Fin k → M) → Fin 2 → M :=
    fun w i ↦ if i = 0 then evalTermL v t₁ w else evalTermL v t₂ w
  have hmap : L_set.DefinableMap Language.strictOrder pairMap := fun i ↦ by
    by_cases hi : i = 0 <;> simp only [pairMap, hi, ↓reduceIte]; exacts [hterm t₁, hterm t₂]
  exact hR.preimage_map hmap

private lemma exists_lowerPart_definable_trace_boundedFormula
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    (hLinf : (lowerPart ((· < ·) : M → M → Prop)).Infinite) {α : Type*} (v : α → LowerSub M) :
    ∀ {k : ℕ} (φ : Language.strictOrder.BoundedFormula α k),
      ∃ X : Set (Fin k → M),
        @Set.Definable M (lowerPart ((· < ·) : M → M → Prop)) Language.strictOrder
          (strictOrderStructure M) (Fin k) X ∧
        ∀ xs : Fin k → LowerSub M,
          @BoundedFormula.Realize Language.strictOrder (LowerSub M)
            (strictOrderStructure (LowerSub M)) α k φ v xs ↔ (Subtype.val ∘ xs) ∈ X
  | _, .falsum => by
    let _ := strictOrderStructure M; exact ⟨∅, Set.definable_empty, fun _ ↦ Iff.rfl⟩
  | _, .equal t₁ t₂ => by
    let _ := strictOrderStructure M; let _ := strictOrderStructure (LowerSub M)
    refine ⟨_, definable_pair_evalTermL v t₁ t₂ (definableRel₂_eq _), fun xs ↦ ?_⟩
    simp only [BoundedFormula.Realize, mem_ofPred_eq, evalTermL_comp_val, Subtype.ext_iff]
  | _, .rel R ts => by
    let _ := strictOrderStructure M; let _ := strictOrderStructure (LowerSub M); cases R
    refine ⟨_, definable_pair_evalTermL v (ts 0) (ts 1) (definableRel₂_lt _), fun xs ↦ ?_⟩
    simp only [BoundedFormula.Realize, mem_ofPred_eq, evalTermL_comp_val]; rfl
  | _, .imp f₁ f₂ => by
    let _ := strictOrderStructure M; let _ := strictOrderStructure (LowerSub M)
    obtain ⟨X₁, hX₁, hiff₁⟩ := exists_lowerPart_definable_trace_boundedFormula hmin hLinf v f₁
    obtain ⟨X₂, hX₂, hiff₂⟩ := exists_lowerPart_definable_trace_boundedFormula hmin hLinf v f₂
    refine ⟨X₁ᶜ ∪ X₂, hX₁.compl.union hX₂, fun xs ↦ ?_⟩
    simp only [BoundedFormula.realize_imp, hiff₁, hiff₂, mem_union, mem_compl_iff]
    exact imp_iff_not_or
  | _, .all f => by
    let _ := strictOrderStructure M; let _ := strictOrderStructure (LowerSub M)
    obtain ⟨X', hX', hiff'⟩ := exists_lowerPart_definable_trace_boundedFormula hmin hLinf v f
    obtain ⟨E, hE, hE_iff⟩ := exists_lowerPart_definable_trace_snoc hmin hLinf hX'.compl
    refine ⟨Eᶜ, hE.compl, fun xs ↦ ?_⟩
    have hsnoc : ∀ z : LowerSub M,
        Subtype.val ∘ Fin.snoc xs z = Fin.snoc (Subtype.val ∘ xs) z.1 := fun z ↦ by
      ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i
    rw [BoundedFormula.realize_all, mem_compl_iff, ← hE_iff]
    simp only [mem_compl_iff, ← hsnoc, ← hiff']; push Not; rfl

/-- Strengthened parameter-preserving trace lift: every subset `Y ⊆ L(M)^n` definable with
parameters in `(L(M), <)` is the trace on `L(M)^n` of a subset `X ⊆ M^n` definable in `(M, <)`
using parameters from `L(M)` alone. -/
theorem exists_lowerPart_definable_trace_of_definable_lowerPart
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    (hLinf : (lowerPart ((· < ·) : M → M → Prop)).Infinite) {n : ℕ}
    {Y : Set (Fin n → ↥(lowerPart ((· < ·) : M → M → Prop)))}
    (hY : @Set.Definable ↥(lowerPart ((· < ·) : M → M → Prop))
      (Set.univ : Set ↥(lowerPart ((· < ·) : M → M → Prop))) Language.strictOrder
      (strictOrderStructure ↥(lowerPart ((· < ·) : M → M → Prop))) (Fin n) Y) :
    ∃ X : Set (Fin n → M),
      @Set.Definable M (lowerPart ((· < ·) : M → M → Prop)) Language.strictOrder
        (strictOrderStructure M) (Fin n) X ∧
      Y = (fun v : Fin n → ↥(lowerPart ((· < ·) : M → M → Prop)) ↦ Subtype.val ∘ v) ⁻¹' X := by
  let _ : Language.strictOrder.Structure (LowerSub M) := strictOrderStructure (LowerSub M)
  obtain ⟨φ₀, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hY
  obtain ⟨X, hX, hiff⟩ := exists_lowerPart_definable_trace_boundedFormula hmin hLinf Subtype.val
    (BoundedFormula.relabel id φ₀ :
      Language.strictOrder.BoundedFormula ↥(Set.univ : Set (LowerSub M)) (n + 0))
  refine ⟨X, hX, Set.ext fun xs ↦ ?_⟩
  have hrel := BoundedFormula.realize_relabel (m := n) (n := 0) (g := id) (φ := φ₀)
    (v := Subtype.val) (xs := xs)
  have hcast : xs ∘ Fin.castAdd 0 = xs := funext fun _ ↦ rfl
  have hnat : xs ∘ (Fin.natAdd n : Fin 0 → Fin (n + 0)) = default := Subsingleton.elim _ _
  rw [Function.comp_id, hcast, hnat] at hrel; exact hrel.symm.trans (hiff xs)

/-- Every subset `Y ⊆ L(M)^n` definable with parameters in `(L(M), <)` is the trace on `L(M)^n` of
a subset `X ⊆ M^n` definable with parameters in `(M, <)`. -/
theorem exists_trace_of_definable_lowerPart
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    (hLinf : (lowerPart ((· < ·) : M → M → Prop)).Infinite) {n : ℕ}
    {Y : Set (Fin n → ↥(lowerPart ((· < ·) : M → M → Prop)))}
    (hY : @Set.Definable ↥(lowerPart ((· < ·) : M → M → Prop))
      (Set.univ : Set ↥(lowerPart ((· < ·) : M → M → Prop))) Language.strictOrder
      (strictOrderStructure ↥(lowerPart ((· < ·) : M → M → Prop))) (Fin n) Y) :
    ∃ X : Set (Fin n → M),
      @Set.Definable M (Set.univ : Set M) Language.strictOrder (strictOrderStructure M)
        (Fin n) X ∧
      Y = (fun v : Fin n → ↥(lowerPart ((· < ·) : M → M → Prop)) ↦ Subtype.val ∘ v) ⁻¹' X := by
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  obtain ⟨X, hX, hYX⟩ := exists_lowerPart_definable_trace_of_definable_lowerPart hmin hLinf hY
  exact ⟨X, hX.mono (subset_univ _), hYX⟩

/-- Exact trace characterization of definable sets in `(L(M), <)` for any minimal pure strict
order `(M, <)` with `L(M)` infinite: a subset `Y ⊆ L(M)^n` is definable in `(L(M), <)` if and only
if `Y` is the trace of a subset `X ⊆ M^n` definable in `(M, <)`. -/
theorem definable_lowerPart_iff_exists_trace
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    (hLinf : (lowerPart ((· < ·) : M → M → Prop)).Infinite) (n : ℕ)
    (Y : Set (Fin n → ↥(lowerPart ((· < ·) : M → M → Prop)))) :
    @Set.Definable ↥(lowerPart ((· < ·) : M → M → Prop))
      (Set.univ : Set ↥(lowerPart ((· < ·) : M → M → Prop))) Language.strictOrder
      (strictOrderStructure ↥(lowerPart ((· < ·) : M → M → Prop))) (Fin n) Y ↔
    ∃ X : Set (Fin n → M),
      @Set.Definable M (Set.univ : Set M) Language.strictOrder (strictOrderStructure M)
        (Fin n) X ∧
      Y = (fun v : Fin n → ↥(lowerPart ((· < ·) : M → M → Prop)) ↦ Subtype.val ∘ v) ⁻¹' X :=
  ⟨exists_trace_of_definable_lowerPart hmin hLinf,
    fun ⟨_, hX, hYX⟩ ↦ hYX ▸ definable_lowerPart_trace_of_definable hmin hLinf hX⟩

/-- Binary-relation specialization of the pure-order trace equivalence: a binary relation `R` on
`L(M)` is definable in `(L(M), <)` iff it is the restriction to `L(M)` of a binary relation `S` on
`M` definable in `(M, <)`. -/
theorem definableRel₂_lowerPart_iff_exists_trace
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    (hLinf : (lowerPart ((· < ·) : M → M → Prop)).Infinite)
    (R : ↥(lowerPart ((· < ·) : M → M → Prop)) →
      ↥(lowerPart ((· < ·) : M → M → Prop)) → Prop) :
    @DefinableRel₂ ↥(lowerPart ((· < ·) : M → M → Prop))
      (Set.univ : Set ↥(lowerPart ((· < ·) : M → M → Prop))) Language.strictOrder
      (strictOrderStructure ↥(lowerPart ((· < ·) : M → M → Prop))) R ↔
    ∃ S : M → M → Prop,
      @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder (strictOrderStructure M) S ∧
      ∀ x y : ↥(lowerPart ((· < ·) : M → M → Prop)), R x y ↔ S x.1 y.1 := by
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  let _ : Language.strictOrder.Structure (LowerSub M) := strictOrderStructure (LowerSub M)
  rw [definableRel₂_iff_definable, definable_lowerPart_iff_exists_trace hmin hLinf 2]
  refine ⟨fun ⟨X, hX, hYX⟩ ↦ ⟨fun a b ↦ ![a, b] ∈ X, ?_, fun x y ↦ ?_⟩,
    fun ⟨S, hS, hRS⟩ ↦ ⟨{v : Fin 2 → M | S (v 0) (v 1)}, hS, Set.ext fun v ↦ hRS (v 0) (v 1)⟩⟩
  · rw [definableRel₂_iff_definable]; convert hX using 1; ext v
    have hv : ![v 0, v 1] = v := by ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]
    simp [hv]
  · have hmem := congr_arg (![x, y] ∈ ·) hYX
    have hv : Subtype.val ∘ ![x, y] = ![x.1, y.1] := by ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]
    simpa [hv] using hmem

/-- One-way binary-relation trace lift from `(L(M), <)` to `(M, <)`. -/
theorem exists_definableRel₂_trace_of_definableRel₂_lowerPart
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    (hLinf : (lowerPart ((· < ·) : M → M → Prop)).Infinite)
    {R : ↥(lowerPart ((· < ·) : M → M → Prop)) →
      ↥(lowerPart ((· < ·) : M → M → Prop)) → Prop}
    (hR : @DefinableRel₂ ↥(lowerPart ((· < ·) : M → M → Prop))
      (Set.univ : Set ↥(lowerPart ((· < ·) : M → M → Prop))) Language.strictOrder
      (strictOrderStructure ↥(lowerPart ((· < ·) : M → M → Prop))) R) :
    ∃ S : M → M → Prop,
      @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder (strictOrderStructure M) S ∧
      ∀ x y : ↥(lowerPart ((· < ·) : M → M → Prop)), R x y ↔ S x.1 y.1 :=
  (definableRel₂_lowerPart_iff_exists_trace hmin hLinf R).mp hR

end TraceEquivalence

/-! ### 4. Minimality and Stable Embeddedness of `(L(M), <)` -/

section MinimalityAndStableEmbedding

variable {M : Type w} [LT M] [IsStrictOrder M (· < ·)]

/-- If `(M, <)` is a minimal structure in `Language.strictOrder` with `L(M)` infinite, then its
substructure `(L(M), <)` is minimal in `Language.strictOrder`. -/
theorem isMinimal_lowerPart_strictOrder
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    (hLinf : (lowerPart ((· < ·) : M → M → Prop)).Infinite) :
    @Language.IsMinimal Language.strictOrder ↥(lowerPart ((· < ·) : M → M → Prop))
      (strictOrderStructure ↥(lowerPart ((· < ·) : M → M → Prop))) := by
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  let _ : Language.strictOrder.Structure (LowerSub M) := strictOrderStructure (LowerSub M)
  refine Language.isMinimal_iff.mpr ⟨hLinf.to_subtype, fun D hD ↦ ?_⟩
  obtain ⟨X, hX, hDX⟩ := exists_trace_of_definable_lowerPart hmin hLinf (n := 1) hD
  let X₁ : Set M := {a : M | (fun _ : Fin 1 ↦ a) ∈ X}
  have hX₁_def : (Set.univ : Set M).Definable₁ Language.strictOrder X₁ := by
    rw [Set.Definable₁]; convert hX using 1; ext u
    have hu : (fun _ : Fin 1 ↦ u 0) = u := funext fun i ↦ congr_arg u (Subsingleton.elim 0 i)
    simp [X₁, hu]
  have hD_eq : D = Subtype.val ⁻¹' X₁ := Set.ext fun x ↦ by
    simpa [X₁, Function.comp_def] using congr_arg ((fun _ : Fin 1 ↦ x) ∈ ·) hDX
  rcases hmin.2 X₁ hX₁_def with hfin | hcfin
  · exact Or.inl (hD_eq ▸ hfin.preimage Subtype.val_injective.injOn)
  · refine Or.inr ?_
    rw [hD_eq, ← preimage_compl]; exact hcfin.preimage Subtype.val_injective.injOn

/-- Stable embeddedness of `L(M)` in `(M, <)`: for every `M`-definable subset `X ⊆ M^n`, its trace
on `L(M)^n` is definable in `(L(M), <)` and coincides with `X₀ ∩ L(M)^n` for a subset `X₀ ⊆ M^n`
definable in `(M, <)` with parameters from `L(M)` alone. -/
theorem stablyEmbedded_lowerPart_strictOrder
    (hmin : @Language.IsMinimal Language.strictOrder M (strictOrderStructure M))
    (hLinf : (lowerPart ((· < ·) : M → M → Prop)).Infinite) {n : ℕ} {X : Set (Fin n → M)}
    (hX : @Set.Definable M (Set.univ : Set M) Language.strictOrder (strictOrderStructure M)
      (Fin n) X) :
    @Set.Definable ↥(lowerPart ((· < ·) : M → M → Prop))
        (Set.univ : Set ↥(lowerPart ((· < ·) : M → M → Prop))) Language.strictOrder
        (strictOrderStructure ↥(lowerPart ((· < ·) : M → M → Prop))) (Fin n)
        ((fun v : Fin n → ↥(lowerPart ((· < ·) : M → M → Prop)) ↦ Subtype.val ∘ v) ⁻¹' X) ∧
      ∃ X₀ : Set (Fin n → M),
        @Set.Definable M (lowerPart ((· < ·) : M → M → Prop)) Language.strictOrder
          (strictOrderStructure M) (Fin n) X₀ ∧
        X ∩ {u : Fin n → M | ∀ i, u i ∈ lowerPart ((· < ·) : M → M → Prop)} =
          X₀ ∩ {u : Fin n → M | ∀ i, u i ∈ lowerPart ((· < ·) : M → M → Prop)} := by
  have htr := definable_lowerPart_trace_of_definable hmin hLinf hX
  obtain ⟨X₀, hX₀, heq_tr⟩ :=
    exists_lowerPart_definable_trace_of_definable_lowerPart hmin hLinf htr
  refine ⟨htr, X₀, hX₀, Set.ext fun u ↦ ?_⟩
  simp only [mem_inter_iff, mem_ofPred_eq]; refine and_congr_left fun hu ↦ ?_
  let v : Fin n → ↥(lowerPart ((· < ·) : M → M → Prop)) := fun i ↦ ⟨u i, hu i⟩
  simpa [v, Function.comp_def] using congr_arg (v ∈ ·) heq_tr

end MinimalityAndStableEmbedding

end Papers.arxiv_2609_36313
