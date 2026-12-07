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

public import Mathlib.Algebra.Group.Submonoid.Basic
public import Papers.arxiv_2609_36313.OmegaQE

/-!
# Definable Orders on $(\omega, \le)$

This module formalizes the second part of Section 4 of Grzegorz Jagiella, *On canonicity of
almost linear minimal orders* (`arXiv:2609.36313v2`) under standard Lean axioms, characterizing
definable partial orders with infinite increasing chains on $(\mathbb{N}, \le)$ up to agreement
on a cofinite subset via difference orders $\le_H$ for cofinite additive submonoids
$H \le (\mathbb{N}, +)$.

## Main declarations

- `natSubmonoidLe`, `definable₂_empty_natSubmonoidLe_of_cofinite`,
  `definable₂_natSubmonoidLe_of_cofinite`, `isPartialOrder_natSubmonoidLe_iff`,
  `isPartialOrder_natSubmonoidLe_iff_exists_addSubmonoid`: the difference relation $\le_H$,
  its $\emptyset$-definability for cofinite $H$, and its partial-order characterization via
  additive submonoids of `ℕ`.
- `exists_cofinite_addSubmonoid_of_definable_order`,
  `exists_cofinite_set_addSubmonoid_of_definable_order`: classification of $(\mathbb{N}, \le)$-
  definable partial orders with infinite strictly increasing chains as almost equal to $\le_H$ for
  a cofinite additive submonoid $H \le (\mathbb{N}, +)$.

## Source correspondence

- Section 4 (`minimal2.tex:414-430`):
  - Difference orders and Fact 4.2 (`minimal2.tex:414-423`):
    `natSubmonoidLe`, `definable₂_empty_natSubmonoidLe_of_cofinite`,
    `definable₂_natSubmonoidLe_of_cofinite`, `isPartialOrder_natSubmonoidLe_iff`,
    `isPartialOrder_natSubmonoidLe_iff_exists_addSubmonoid`.
  - Classification of definable orders on $(\omega, \le)$ (Lemma 4.3, `minimal2.tex:425-430`):
    `exists_cofinite_addSubmonoid_of_definable_order`,
    `exists_cofinite_set_addSubmonoid_of_definable_order`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open FirstOrder.Language.BoundedFormula

/-! ### Difference Orders `≤_H` and Additive Submonoids of `ℕ` -/

/-- For a subset `H : Set ℕ`, `natSubmonoidLe H` is the binary relation $x \le_H y$ defined by
$x \le y \wedge y - x \in H$. -/
@[expose]
def natSubmonoidLe (H : Set ℕ) (x y : ℕ) : Prop :=
  x ≤ y ∧ y - x ∈ H

/-- Definitional unfolding of `natSubmonoidLe`. -/
lemma natSubmonoidLe_def (H : Set ℕ) (x y : ℕ) :
    natSubmonoidLe H x y = (x ≤ y ∧ y - x ∈ H) := rfl

/-- Characterization of `natSubmonoidLe H x y` as `x ≤ y ∧ y - x ∈ H`. -/
@[simp, grind =]
theorem natSubmonoidLe_iff {H : Set ℕ} {x y : ℕ} :
    natSubmonoidLe H x y ↔ x ≤ y ∧ y - x ∈ H := Iff.rfl

section SubmonoidLeDefinability

attribute [local instance] omegaOrderSuccZeroStructure
attribute [local instance] FirstOrder.Language.orderStructure

/-- Whenever `H ⊆ ℕ` is cofinite (`Hᶜ.Finite`), the relation `{(x, y) | natSubmonoidLe H x y}` is
`∅`-definable in `(ℕ, ≤)`. -/
theorem definable₂_empty_natSubmonoidLe_of_cofinite {H : Set ℕ} (hH : Hᶜ.Finite) :
    @Set.Definable₂ ℕ ∅ Language.order (orderStructure ℕ)
      {p : ℕ × ℕ | natSubmonoidLe H p.1 p.2} := by
  classical
  rw [Set.Definable₂, definable_order_iff_omegaOrderSuccZero, Set.empty_definable_iff]
  let bad : List ℕ := hH.toFinset.toList
  let xTerm : omegaOrderSuccZero.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let yTerm : omegaOrderSuccZero.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let excl : List (omegaOrderSuccZero.Formula (Fin 2)) :=
    bad.map fun d ↦ ∼(yTerm.bdEqual (omegaAddConstTerm xTerm d))
  refine ⟨xTerm.le yTerm ⊓ listInf excl, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, natSubmonoidLe_iff, Formula.Realize, realize_inf, Term.realize_le,
    realize_listInf, excl, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    realize_not, realize_bdEqual, realize_omegaAddConstTerm, xTerm, yTerm, Term.realize_var,
    Sum.elim_inl, bad, Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_compl_iff]
  refine and_congr_right fun hle ↦ ?_
  constructor
  · intro hmem d hd hEq
    exact hd (by simpa [hEq, Nat.add_sub_cancel_left] using hmem)
  · intro hnot
    by_contra hnotH
    exact hnot (v 1 - v 0) hnotH (by omega)

/-- Whenever `H ⊆ ℕ` is cofinite (`Hᶜ.Finite`), the relation `{(x, y) | natSubmonoidLe H x y}` is
definable with parameters in `(ℕ, ≤)`. -/
theorem definable₂_natSubmonoidLe_of_cofinite {H : Set ℕ} (hH : Hᶜ.Finite) :
    @Set.Definable₂ ℕ Set.univ Language.order (orderStructure ℕ)
      {p : ℕ × ℕ | natSubmonoidLe H p.1 p.2} :=
  (definable₂_empty_natSubmonoidLe_of_cofinite hH).mono (Set.empty_subset _)

end SubmonoidLeDefinability

/-- `natSubmonoidLe H` is a partial order on `ℕ` if and only if `0 ∈ H` and `H` is closed under
addition. -/
theorem isPartialOrder_natSubmonoidLe_iff {H : Set ℕ} :
    IsPartialOrder ℕ (natSubmonoidLe H) ↔
      0 ∈ H ∧ ∀ ⦃a b : ℕ⦄, a ∈ H → b ∈ H → a + b ∈ H := by
  constructor
  · intro hpo
    refine ⟨?_, fun {a b} ha hb ↦ ?_⟩
    · have hrefl := hpo.refl 0
      simpa [natSubmonoidLe_iff] using hrefl
    · have hab : natSubmonoidLe H 0 a := ⟨Nat.zero_le a, by simpa using ha⟩
      have hbc : natSubmonoidLe H a (a + b) := ⟨Nat.le_add_right a b, by simpa using hb⟩
      have hac := hpo.trans 0 a (a + b) hab hbc
      simpa [natSubmonoidLe_iff] using hac
  · rintro ⟨h0, hadd⟩
    refine
      { refl := fun x ↦ ⟨le_rfl, by simpa using h0⟩
        trans := fun a b c ⟨hab, hbaH⟩ ⟨hbc, hcbH⟩ ↦
          ⟨hab.trans hbc, ?_⟩
        antisymm := fun a b ⟨hab, _⟩ ⟨hba, _⟩ ↦ le_antisymm hab hba }
    have hsum : (b - a) + (c - b) = c - a := by omega
    rw [← hsum]
    exact hadd hbaH hcbH

/-- `natSubmonoidLe H` is a partial order on `ℕ` if and only if `H` is the carrier of an
`AddSubmonoid ℕ`. -/
theorem isPartialOrder_natSubmonoidLe_iff_exists_addSubmonoid {H : Set ℕ} :
    IsPartialOrder ℕ (natSubmonoidLe H) ↔ ∃ M : AddSubmonoid ℕ, (M : Set ℕ) = H := by
  rw [isPartialOrder_natSubmonoidLe_iff]
  constructor
  · rintro ⟨h0, hadd⟩
    exact ⟨{ carrier := H, zero_mem' := h0, add_mem' := @hadd }, rfl⟩
  · rintro ⟨M, rfl⟩
    exact ⟨M.zero_mem, fun {_ _} ha hb ↦ M.add_mem ha hb⟩

/-! ### Classification of Definable Orders on `(ℕ, ≤)` up to Cofinite Agreement -/

section Classification

attribute [local instance] omegaOrderSuccZeroStructure
attribute [local instance] FirstOrder.Language.orderStructure

/-- Every quantifier-free binary formula in `omegaOrderSuccZero` over finite parameters eventually
depends only on the integer difference `(y : ℤ) - (x : ℤ)`, and its difference predicate is
eventually constant on both large positive and large negative differences. -/
private lemma eventually_diff_of_qf_binary {γ : Type*}
    {φ : omegaOrderSuccZero.BoundedFormula (γ ⊕ Fin 2) 0} (hφ : φ.IsQF)
    (u : γ → ℕ) :
    ∃ (K W : ℕ) (P : ℤ → Prop) (Tpos Tneg : Prop),
      (∀ x ≥ K, ∀ y ≥ K,
        φ.Realize (Sum.elim u ![x, y]) default ↔ P ((y : ℤ) - (x : ℤ))) ∧
      (∀ d : ℤ, (W : ℤ) < d → (P d ↔ Tpos)) ∧
      (∀ d : ℤ, d < -(W : ℤ) → (P d ↔ Tneg)) := by
  have hterm : ∀ t : omegaOrderSuccZero.Term ((γ ⊕ Fin 2) ⊕ Fin 0),
      (∃ c : ℕ, ∀ x y : ℕ, t.realize (Sum.elim (Sum.elim u ![x, y]) default) = c) ∨
      (∃ a : ℕ, ∀ x y : ℕ, t.realize (Sum.elim (Sum.elim u ![x, y]) default) = x + a) ∨
      (∃ b : ℕ, ∀ x y : ℕ, t.realize (Sum.elim (Sum.elim u ![x, y]) default) = y + b) := by
    intro t
    rcases omegaTerm_realize_cases t with ⟨k, hk⟩ | ⟨(g | j) | i, k, hk⟩
    · exact Or.inl ⟨k, fun x y ↦ hk _⟩
    · exact Or.inl ⟨u g + k, fun x y ↦ hk _⟩
    · fin_cases j
      · exact Or.inr (Or.inl ⟨k, fun x y ↦ hk _⟩)
      · exact Or.inr (Or.inr ⟨k, fun x y ↦ hk _⟩)
    · exact Fin.elim0 i
  have hle_case : ∀ t₁ t₂ : omegaOrderSuccZero.Term ((γ ⊕ Fin 2) ⊕ Fin 0),
      ∃ (K W : ℕ) (P : ℤ → Prop) (Tpos Tneg : Prop),
        (∀ x ≥ K, ∀ y ≥ K,
          (t₁.realize (Sum.elim (Sum.elim u ![x, y]) default) ≤
            t₂.realize (Sum.elim (Sum.elim u ![x, y]) default)) ↔ P ((y : ℤ) - (x : ℤ))) ∧
        (∀ d : ℤ, (W : ℤ) < d → (P d ↔ Tpos)) ∧
        (∀ d : ℤ, d < -(W : ℤ) → (P d ↔ Tneg)) := by
    intro t₁ t₂
    rcases hterm t₁ with ⟨c₁, h₁⟩ | ⟨a₁, h₁⟩ | ⟨b₁, h₁⟩ <;>
      rcases hterm t₂ with ⟨c₂, h₂⟩ | ⟨a₂, h₂⟩ | ⟨b₂, h₂⟩
    · exact ⟨0, 0, fun _ ↦ c₁ ≤ c₂, c₁ ≤ c₂, c₁ ≤ c₂,
        fun x _ y _ ↦ by rw [h₁ x y, h₂ x y], fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
    · refine ⟨c₁, 0, fun _ ↦ True, True, True, fun x _ y _ ↦ ?_,
        fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
      rw [h₁ x y, h₂ x y]; simp; omega
    · refine ⟨c₁, 0, fun _ ↦ True, True, True, fun x _ y _ ↦ ?_,
        fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
      rw [h₁ x y, h₂ x y]; simp; omega
    · refine ⟨c₂ + 1, 0, fun _ ↦ False, False, False, fun x _ y _ ↦ ?_,
        fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
      rw [h₁ x y, h₂ x y]; simp; omega
    · refine ⟨0, 0, fun _ ↦ a₁ ≤ a₂, a₁ ≤ a₂, a₁ ≤ a₂, fun x _ y _ ↦ ?_,
        fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
      rw [h₁ x y, h₂ x y]; omega
    · refine ⟨0, a₁ + b₂, fun d ↦ (a₁ : ℤ) - (b₂ : ℤ) ≤ d, True, False,
        fun x _ y _ ↦ ?_, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
      · rw [h₁ x y, h₂ x y]; omega
      · simp; omega
      · simp; omega
    · refine ⟨c₂ + 1, 0, fun _ ↦ False, False, False, fun x _ y _ ↦ ?_,
        fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
      rw [h₁ x y, h₂ x y]; simp; omega
    · refine ⟨0, b₁ + a₂, fun d ↦ d ≤ (a₂ : ℤ) - (b₁ : ℤ), False, True,
        fun x _ y _ ↦ ?_, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
      · rw [h₁ x y, h₂ x y]; omega
      · simp; omega
      · simp; omega
    · refine ⟨0, 0, fun _ ↦ b₁ ≤ b₂, b₁ ≤ b₂, b₁ ≤ b₂, fun x _ y _ ↦ ?_,
        fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
      rw [h₁ x y, h₂ x y]; omega
  induction hφ with
  | falsum =>
    exact ⟨0, 0, fun _ ↦ False, False, False,
      fun _ _ _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
  | @of_isAtomic ψ hA =>
    cases hA with
    | equal t₁ t₂ =>
      obtain ⟨K₁, W₁, P₁, Tp₁, Tn₁, hK₁, hpos₁, hneg₁⟩ := hle_case t₁ t₂
      obtain ⟨K₂, W₂, P₂, Tp₂, Tn₂, hK₂, hpos₂, hneg₂⟩ := hle_case t₂ t₁
      refine ⟨max K₁ K₂, max W₁ W₂, fun d ↦ P₁ d ∧ P₂ d, Tp₁ ∧ Tp₂, Tn₁ ∧ Tn₂,
        fun x hx y hy ↦ ?_, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
      · change t₁.realize (Sum.elim (Sum.elim u ![x, y]) default) =
            t₂.realize (Sum.elim (Sum.elim u ![x, y]) default) ↔ _
        rw [le_antisymm_iff, hK₁ x (le_of_max_le_left hx) y (le_of_max_le_left hy),
          hK₂ x (le_of_max_le_right hx) y (le_of_max_le_right hy)]
      · exact and_congr (hpos₁ d (lt_of_le_of_lt (Int.ofNat_le.mpr (le_max_left _ _)) hd))
          (hpos₂ d (lt_of_le_of_lt (Int.ofNat_le.mpr (le_max_right _ _)) hd))
      · have hw₁ : d < -(W₁ : ℤ) := by
          have : (W₁ : ℤ) ≤ (max W₁ W₂ : ℕ) := Int.ofNat_le.mpr (le_max_left _ _)
          omega
        have hw₂ : d < -(W₂ : ℤ) := by
          have : (W₂ : ℤ) ≤ (max W₁ W₂ : ℕ) := Int.ofNat_le.mpr (le_max_right _ _)
          omega
        exact and_congr (hneg₁ d hw₁) (hneg₂ d hw₂)
    | @rel k R ts =>
      obtain ⟨rfl, hR⟩ := omegaOrderSuccZero_rel_eq_leSymb R
      cases hR
      obtain ⟨K, W, P, Tp, Tn, hK, hpos, hneg⟩ := hle_case (ts 0) (ts 1)
      refine ⟨K, W, P, Tp, Tn, fun x hx y hy ↦ ?_, hpos, hneg⟩
      change RelMap (leSymb : omegaOrderSuccZero.Relations 2) _ ↔ _
      rw [relMap_leSymb]
      exact hK x hx y hy
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨K₁, W₁, P₁, Tp₁, Tn₁, hK₁, hpos₁, hneg₁⟩ := ih₁
    obtain ⟨K₂, W₂, P₂, Tp₂, Tn₂, hK₂, hpos₂, hneg₂⟩ := ih₂
    refine ⟨max K₁ K₂, max W₁ W₂, fun d ↦ P₁ d → P₂ d, Tp₁ → Tp₂, Tn₁ → Tn₂,
      fun x hx y hy ↦ ?_, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
    · rw [realize_imp, hK₁ x (le_of_max_le_left hx) y (le_of_max_le_left hy),
        hK₂ x (le_of_max_le_right hx) y (le_of_max_le_right hy)]
    · exact imp_congr (hpos₁ d (lt_of_le_of_lt (Int.ofNat_le.mpr (le_max_left _ _)) hd))
        (hpos₂ d (lt_of_le_of_lt (Int.ofNat_le.mpr (le_max_right _ _)) hd))
    · have hw₁ : d < -(W₁ : ℤ) := by
        have : (W₁ : ℤ) ≤ (max W₁ W₂ : ℕ) := Int.ofNat_le.mpr (le_max_left _ _)
        omega
      have hw₂ : d < -(W₂ : ℤ) := by
        have : (W₂ : ℤ) ≤ (max W₁ W₂ : ℕ) := Int.ofNat_le.mpr (le_max_right _ _)
        omega
      exact imp_congr (hneg₁ d hw₁) (hneg₂ d hw₂)

/-- Every partial order `R` on `ℕ` definable with parameters in `(ℕ, ≤)` that admits an infinite
strictly increasing chain agrees on `{n : ℕ | K ≤ n}` (for some threshold `K : ℕ`) with
`natSubmonoidLe H` for a cofinite additive submonoid `H : AddSubmonoid ℕ`. -/
theorem exists_cofinite_addSubmonoid_of_definable_order {R : ℕ → ℕ → Prop}
    (hpo : IsPartialOrder ℕ R)
    (hdef : @Set.Definable₂ ℕ Set.univ Language.order (orderStructure ℕ)
      {p : ℕ × ℕ | R p.1 p.2})
    (hchain : ∃ f : ℕ → ℕ, ∀ n : ℕ, R (f n) (f (n + 1)) ∧ f n ≠ f (n + 1)) :
    ∃ (H : AddSubmonoid ℕ) (K : ℕ),
      (H : Set ℕ)ᶜ.Finite ∧ ∀ a ≥ K, ∀ b ≥ K, R a b ↔ natSubmonoidLe (H : Set ℕ) a b := by
  rw [Set.Definable₂, definable_order_iff_omegaOrderSuccZero] at hdef
  obtain ⟨A₀, -, hdef₀⟩ := Set.definable_iff_finitely_definable.mp hdef
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hdef₀
  obtain ⟨ψ, hψQF, hIff⟩ := hasQuantifierElimination_omegaOrderSuccZero.exists_isQF φ
  obtain ⟨K, W, P, Tpos, _, hKP, hPpos, _⟩ :=
    eventually_diff_of_qf_binary hψQF (Subtype.val : ↥(A₀ : Set ℕ) → ℕ)
  have hR_P : ∀ x ≥ K, ∀ y ≥ K, R x y ↔ P ((y : ℤ) - (x : ℤ)) := by
    intro x hx y hy
    have hmem : R x y ↔ ![x, y] ∈ Set.ofPred (fun v : Fin 2 → ℕ ↦ φ.Realize (Sum.elim (↑) v)) := by
      have heq := congr_arg (![x, y] ∈ ·) hφ
      simpa only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] using heq.to_iff
    rw [hmem, Set.mem_ofPred_eq, Formula.Realize]
    refine (hIff (Sum.elim (↑) ![x, y]) _).trans ?_
    convert hKP x hx y hy using 2
  obtain ⟨f, hf⟩ := hchain
  have hf_lt : ∀ m n : ℕ, m < n → R (f m) (f n) ∧ f m ≠ f n := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    induction k with
    | zero => simpa using hf m
    | succ k ih =>
      have hk := ih (by omega)
      have hstep := hf (m + k + 1)
      have htr : R (f m) (f (m + (k + 1) + 1)) := hpo.trans _ _ _ hk.1 hstep.1
      refine ⟨htr, fun heq ↦ ?_⟩
      have h1 : R (f (m + k + 1)) (f m) := heq ▸ hstep.1
      exact hk.2 (hpo.antisymm _ _ hk.1 h1)
  have hf_inj : Function.Injective f := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact absurd hmn (hf_lt m n hlt).2
    · rfl
    · exact absurd hmn.symm (hf_lt n m hgt).2
  have hex_ge : ∀ B m₀ : ℕ, ∃ n > m₀, B ≤ f n := by
    intro B m₀
    by_contra! hbound
    let g : Fin (B + 1) → Fin B := fun i ↦
      ⟨f (m₀ + 1 + i.1), hbound (m₀ + 1 + i.1) (by omega)⟩
    have hginj : Function.Injective g := by
      intro i j hij
      have hval : f (m₀ + 1 + i.1) = f (m₀ + 1 + j.1) := Fin.ext_iff.mp hij
      have hm := hf_inj hval
      ext; omega
    have hcard := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_fin] at hcard
    omega
  have h_ev_ge_K : ∃ n₀ : ℕ, ∀ n ≥ n₀, K ≤ f n := by
    classical
    let S : Finset ℕ := (Finset.range K).preimage f hf_inj.injOn
    refine ⟨S.sup id + 1, fun n hn ↦ ?_⟩
    by_contra hlt
    have hmem : n ∈ S := Finset.mem_preimage.mpr (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
    have hle : n ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  obtain ⟨n₀, hn₀⟩ := h_ev_ge_K
  obtain ⟨n₁, hn₁_gt, hn₁_big⟩ := hex_ge (f n₀ + W + 1) n₀
  have hTpos : Tpos := by
    have hR01 : R (f n₀) (f n₁) := (hf_lt n₀ n₁ hn₁_gt).1
    have hP01 : P ((f n₁ : ℤ) - (f n₀ : ℤ)) :=
      (hR_P (f n₀) (hn₀ n₀ le_rfl) (f n₁) (hn₀ n₁ (le_of_lt hn₁_gt))).mp hR01
    exact (hPpos ((f n₁ : ℤ) - (f n₀ : ℤ)) (by omega)).mp hP01
  have hno_neg : ∀ d : ℕ, 0 < d → ¬ P (-(d : ℤ)) := by
    intro d hd hPd
    have hstep : ∀ x ≥ K, R (x + d) x := by
      intro x hx
      rw [hR_P (x + d) (by omega) x hx]
      have hdiff : ((x : ℤ) - ((x + d : ℕ) : ℤ)) = -(d : ℤ) := by omega
      rwa [hdiff]
    have hiter : ∀ m : ℕ, R (K + m * d) K := by
      intro m
      induction m with
      | zero => simpa using hpo.refl K
      | succ m ih =>
        have h1 : K + (m + 1) * d = (K + m * d) + d := by ring
        rw [h1]
        exact hpo.trans _ _ _ (hstep (K + m * d) (by omega)) ih
    have hdown : R (K + (W + 1) * d) K := hiter (W + 1)
    have hbig : (W : ℤ) < (((W + 1) * d : ℕ) : ℤ) := by
      have hle : W + 1 ≤ (W + 1) * d := Nat.le_mul_of_pos_right (W + 1) hd
      omega
    have hup : R K (K + (W + 1) * d) := by
      rw [hR_P K le_rfl (K + (W + 1) * d) (by omega)]
      have hdiff : (((K + (W + 1) * d : ℕ) : ℤ) - (K : ℤ)) = (((W + 1) * d : ℕ) : ℤ) := by
        push_cast; ring
      rw [hdiff]
      exact (hPpos _ hbig).mpr hTpos
    have heq : K = K + (W + 1) * d := hpo.antisymm _ _ hup hdown
    have hpos_prod : 0 < (W + 1) * d := Nat.mul_pos (Nat.succ_pos W) hd
    omega
  let Hset : Set ℕ := {d : ℕ | P (d : ℤ)}
  have h0_mem : 0 ∈ Hset := by
    have hrefl : R K K := hpo.refl K
    have hP0 := (hR_P K le_rfl K le_rfl).mp hrefl
    simpa [Hset] using hP0
  have hadd_mem : ∀ {a b : ℕ}, a ∈ Hset → b ∈ Hset → a + b ∈ Hset := by
    intro a b ha hb
    have h1 : R K (K + a) := by
      rw [hR_P K le_rfl (K + a) (by omega)]
      have hd : (((K + a : ℕ) : ℤ) - (K : ℤ)) = (a : ℤ) := by omega
      rwa [hd]
    have h2 : R (K + a) (K + a + b) := by
      rw [hR_P (K + a) (by omega) (K + a + b) (by omega)]
      have hd : (((K + a + b : ℕ) : ℤ) - ((K + a : ℕ) : ℤ)) = (b : ℤ) := by omega
      rwa [hd]
    have h3 : R K (K + a + b) := hpo.trans _ _ _ h1 h2
    have hPab := (hR_P K le_rfl (K + a + b) (by omega)).mp h3
    have hd : (((K + a + b : ℕ) : ℤ) - (K : ℤ)) = ((a + b : ℕ) : ℤ) := by omega
    rw [hd] at hPab
    exact hPab
  let H : AddSubmonoid ℕ :=
    { carrier := Hset
      zero_mem' := h0_mem
      add_mem' := hadd_mem }
  have hcofin : (H : Set ℕ)ᶜ.Finite := by
    refine (Set.finite_le_nat W).subset fun d hd ↦ ?_
    change d ≤ W
    by_contra hgt
    have hgt' : (W : ℤ) < (d : ℤ) := by omega
    exact hd ((hPpos (d : ℤ) hgt').mpr hTpos)
  refine ⟨H, K, hcofin, fun a ha b hb ↦ ?_⟩
  rw [hR_P a ha b hb, natSubmonoidLe_iff]
  by_cases hab : a ≤ b
  · have hdiff : (b : ℤ) - (a : ℤ) = ((b - a : ℕ) : ℤ) := by omega
    rw [hdiff]
    exact ⟨fun hP ↦ ⟨hab, hP⟩, fun ⟨_, hP⟩ ↦ hP⟩
  · have hlt : b < a := Nat.lt_of_not_ge hab
    have hdiff : (b : ℤ) - (a : ℤ) = -((a - b : ℕ) : ℤ) := by omega
    rw [hdiff]
    exact iff_of_false (hno_neg (a - b) (by omega)) (fun ⟨h, _⟩ ↦ hab h)

/-- Cofinite-set formulation of the classification of `(ℕ, ≤)`-definable partial orders on `ℕ`
with infinite strictly increasing chains: there exist a cofinite additive submonoid
`H : AddSubmonoid ℕ` and a cofinite subset `C ⊆ ℕ` on which `R` agrees with `natSubmonoidLe H`.
-/
theorem exists_cofinite_set_addSubmonoid_of_definable_order {R : ℕ → ℕ → Prop}
    (hpo : IsPartialOrder ℕ R)
    (hdef : @Set.Definable₂ ℕ Set.univ Language.order (orderStructure ℕ)
      {p : ℕ × ℕ | R p.1 p.2})
    (hchain : ∃ f : ℕ → ℕ, ∀ n : ℕ, R (f n) (f (n + 1)) ∧ f n ≠ f (n + 1)) :
    ∃ (H : AddSubmonoid ℕ) (C : Set ℕ),
      (H : Set ℕ)ᶜ.Finite ∧ Cᶜ.Finite ∧
        ∀ a ∈ C, ∀ b ∈ C, R a b ↔ natSubmonoidLe (H : Set ℕ) a b := by
  obtain ⟨H, K, hH, hK⟩ := exists_cofinite_addSubmonoid_of_definable_order hpo hdef hchain
  refine ⟨H, {n : ℕ | K ≤ n}, hH, ?_, fun a ha b hb ↦ hK a ha b hb⟩
  refine (Set.finite_lt_nat K).subset fun n hn ↦ ?_
  change ¬ K ≤ n at hn
  exact Nat.lt_of_not_ge hn

end Classification

end Papers.arxiv_2609_36313
