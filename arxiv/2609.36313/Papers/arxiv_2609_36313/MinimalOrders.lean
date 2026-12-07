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

public import Papers.arxiv_2609_36313.AlmostEqual
public import Papers.arxiv_2609_36313.TanovicDichotomy
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.WithBot

import Mathlib.Data.Set.Finite.Lattice

/-!
# Four-Type Classification, Normalization, Chains, and Minimal Linear Orders

This module formalizes Section 2 (lines 180–239) of Grzegorz Jagiella, *On canonicity of almost
linear minimal orders* (`arXiv:2609.36313v2`), under standard Lean axioms.

## Main declarations

- `IsTypeZero`, `IsTypeOm`, `IsTypemO`, `IsTypeOmO`, `isType_cases`: unconditional four-type
  classification, flip-duality, `AlmostEqual` invariance, and pairwise disjointness.
- `exists_cofinite_isAntichain_of_isTypeZero`, `almostEqual_of_isTypeZero`: cofinite antichain
  characterization of `Type(∅)` orders (`minimal2.tex`, line 187).
- `normalization`, `IsNormalized`, `isStrictOrder_normalization`,
  `almostEqual_normalization_of_nonZero`, `almostEqual_normalization`,
  `definableRel₂_normalization`, `isNormalized_normalization`, `IsNormalized.normalization_eq`,
  `isNormalized_iff_normalization_eq`: canonical normalization and exact part preservation.
- `prependSet`, `appendSet`, `isolateSet`, `prependSmallest`, `appendGreatest`, `isolateIncomp`,
  `IsNormalized.parts_empty_or_infinite`, `exists_almostEqual_parts_empty_or_infinite`: single-
  element and finite-set part adjustments and forcing each part empty or infinite
  (`minimal2.tex`, line 189).
- `exists_ascending_chain_iff`, `exists_descending_chain_iff`,
  `not_exists_omega_plus_one_of_isNormalized_isTypeOm`,
  `not_exists_one_plus_omegaDual_of_isNormalized_isTypemO`: chain characterizations of types.
- `type_fixed_of_isTypeOm`, `type_fixed_of_isTypemO`, `type_fixed_of_isTypeOmO`: type invariance.
- `infinite_minimal_linearOrder_orderIso`, `infinite_minimal_linearOrder_interdefinable`,
  `not_nonempty_orderIso_nat_nat_add_natDual`, `strictOrder_orderDual_definable`: classification
  of infinite minimal linear orders (`minimal2.tex`, lines 187 and 235–237).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313
open Set FirstOrder FirstOrder.Language

/-! ### 1. Four-Type Classification -/
section TypeDefs
variable {M : Type*}
/-- A binary relation `R` on `M` is of `Type(∅)` if `incompPart R` is cofinite. -/
@[expose]
def IsTypeZero (R : M → M → Prop) : Prop := (incompPart R)ᶜ.Finite
/-- Definitional unfolding of `IsTypeZero`. -/
theorem isTypeZero_def (R : M → M → Prop) : IsTypeZero R = (incompPart R)ᶜ.Finite := rfl
/-- Characterization of `IsTypeZero`. -/
@[simp, grind =] theorem isTypeZero_iff {R : M → M → Prop} :
    IsTypeZero R ↔ (incompPart R)ᶜ.Finite := Iff.rfl

/-- A binary relation `R` on `M` is of `Type(ω)` if `lowerPart R` is cofinite. -/
@[expose]
def IsTypeOm (R : M → M → Prop) : Prop := (lowerPart R)ᶜ.Finite
/-- Definitional unfolding of `IsTypeOm`. -/
theorem isTypeOm_def (R : M → M → Prop) : IsTypeOm R = (lowerPart R)ᶜ.Finite := rfl
/-- Characterization of `IsTypeOm`. -/
@[simp, grind =] theorem isTypeOm_iff {R : M → M → Prop} :
    IsTypeOm R ↔ (lowerPart R)ᶜ.Finite := Iff.rfl

/-- A binary relation `R` on `M` is of `Type(ω*)` if `upperPart R` is cofinite. -/
@[expose]
def IsTypemO (R : M → M → Prop) : Prop := (upperPart R)ᶜ.Finite
/-- Definitional unfolding of `IsTypemO`. -/
theorem isTypemO_def (R : M → M → Prop) : IsTypemO R = (upperPart R)ᶜ.Finite := rfl
/-- Characterization of `IsTypemO`. -/
@[simp, grind =] theorem isTypemO_iff {R : M → M → Prop} :
    IsTypemO R ↔ (upperPart R)ᶜ.Finite := Iff.rfl

/-- A binary relation `R` on `M` is of `Type(ω + ω*)` if `lowerPart R` and `upperPart R` are
infinite while `incompPart R` is finite. -/
@[expose]
def IsTypeOmO (R : M → M → Prop) : Prop :=
  (lowerPart R).Infinite ∧ (upperPart R).Infinite ∧ (incompPart R).Finite
/-- Definitional unfolding of `IsTypeOmO`. -/
theorem isTypeOmO_def (R : M → M → Prop) :
    IsTypeOmO R = ((lowerPart R).Infinite ∧ (upperPart R).Infinite ∧ (incompPart R).Finite) := rfl
/-- Characterization of `IsTypeOmO`. -/
@[simp, grind =] theorem isTypeOmO_iff {R : M → M → Prop} :
    IsTypeOmO R ↔ (lowerPart R).Infinite ∧ (upperPart R).Infinite ∧ (incompPart R).Finite :=
  Iff.rfl

private lemma incompPart_flip' (R : M → M → Prop) :
    incompPart (_root_.flip R) = incompPart R := by
  ext a
  exact iff_of_eq (congr_arg Set.Finite (congr_arg compl (Set.ext fun _ ↦ not_congr or_comm)))

/-- Flipping `R` swaps `IsTypeOm` and `IsTypemO`. -/
theorem isTypeOm_flip_iff {R : M → M → Prop} : IsTypeOm (_root_.flip R) ↔ IsTypemO R := Iff.rfl
/-- Flipping `R` swaps `IsTypemO` and `IsTypeOm`. -/
theorem isTypemO_flip_iff {R : M → M → Prop} : IsTypemO (_root_.flip R) ↔ IsTypeOm R := Iff.rfl
/-- Flipping `R` preserves `IsTypeZero`. -/
theorem isTypeZero_flip_iff {R : M → M → Prop} : IsTypeZero (_root_.flip R) ↔ IsTypeZero R := by
  simp only [isTypeZero_iff, incompPart_flip']
/-- Flipping `R` preserves `IsTypeOmO`. -/
theorem isTypeOmO_flip_iff {R : M → M → Prop} : IsTypeOmO (_root_.flip R) ↔ IsTypeOmO R := by
  change (upperPart R).Infinite ∧ (lowerPart R).Infinite ∧ (incompPart (_root_.flip R)).Finite ↔ _
  rw [incompPart_flip', isTypeOmO_iff]; tauto

private lemma isStrictOrder_flip (R : M → M → Prop) [IsStrictOrder M R] :
    IsStrictOrder M (_root_.flip R) :=
  { irrefl := fun a ha ↦ irrefl (r := R) a ha
    trans := fun _ _ _ h₁ h₂ ↦ _root_.trans (r := R) h₂ h₁ }

private lemma lowerPart_almostEqual_props {P Q : M → M → Prop} (h : AlmostEqual P Q) :
    ((lowerPart P)ᶜ.Finite ↔ (lowerPart Q)ᶜ.Finite) ∧
      ((lowerPart P).Finite ↔ (lowerPart Q).Finite) ∧
      ((lowerPart P).Infinite ↔ (lowerPart Q).Infinite) := by
  classical
  obtain ⟨C, hCfin, hPQ⟩ := h
  have hagree : C ∩ lowerPart P = C ∩ lowerPart Q := Set.ext fun a ↦ and_congr_right fun haC ↦
    ⟨fun hP ↦ (hCfin.union hP).subset fun x hxQ ↦
      if hxC : x ∈ C then Or.inr fun hxP ↦ hxQ ((hPQ a haC x hxC).mp hxP) else Or.inl hxC,
    fun hQ ↦ (hCfin.union hQ).subset fun x hxP ↦
      if hxC : x ∈ C then Or.inr fun hxQ ↦ hxP ((hPQ a haC x hxC).mpr hxQ) else Or.inl hxC⟩
  have hfin : ∀ {X Y : Set M}, C ∩ X = C ∩ Y → (X.Finite ↔ Y.Finite) := fun heq ↦
    ⟨fun hX ↦ (hCfin.union (hX.inter_of_right C)).subset fun y hy ↦
      if hyC : y ∈ C then Or.inr (heq.symm ▸ ⟨hyC, hy⟩) else Or.inl hyC,
    fun hY ↦ (hCfin.union (hY.inter_of_right C)).subset fun x hx ↦
      if hxC : x ∈ C then Or.inr (heq ▸ ⟨hxC, hx⟩) else Or.inl hxC⟩
  have hc : C ∩ (lowerPart P)ᶜ = C ∩ (lowerPart Q)ᶜ := by
    ext a; have := congr_arg (a ∈ ·) hagree; simp only [mem_inter_iff, mem_compl_iff] at this ⊢
    tauto
  exact ⟨hfin hc, hfin hagree, not_congr (hfin hagree)⟩

private lemma almostEqual_flip {R S : M → M → Prop} (h : AlmostEqual R S) :
    AlmostEqual (_root_.flip R) (_root_.flip S) :=
  let ⟨C, hC, hRS⟩ := h; ⟨C, hC, fun a ha b hb ↦ hRS b hb a ha⟩
private lemma almostEqual_incompRel {R S : M → M → Prop} (h : AlmostEqual R S) :
    AlmostEqual (fun a x ↦ ¬ (R x a ∨ R a x)) (fun a x ↦ ¬ (S x a ∨ S a x)) :=
  let ⟨C, hC, hRS⟩ := h
  ⟨C, hC, fun a ha x hx ↦ not_congr (or_congr (hRS x hx a ha) (hRS a ha x hx))⟩

/-- `AlmostEqual` preserves `IsTypeOm`. -/
theorem AlmostEqual.isTypeOm_iff {R S : M → M → Prop} (h : AlmostEqual R S) :
    IsTypeOm R ↔ IsTypeOm S := (lowerPart_almostEqual_props h).1
/-- `AlmostEqual` preserves `IsTypemO`. -/
theorem AlmostEqual.isTypemO_iff {R S : M → M → Prop} (h : AlmostEqual R S) :
    IsTypemO R ↔ IsTypemO S := (lowerPart_almostEqual_props (almostEqual_flip h)).1
/-- `AlmostEqual` preserves `IsTypeZero`. -/
theorem AlmostEqual.isTypeZero_iff {R S : M → M → Prop} (h : AlmostEqual R S) :
    IsTypeZero R ↔ IsTypeZero S := (lowerPart_almostEqual_props (almostEqual_incompRel h)).1
/-- `AlmostEqual` preserves `IsTypeOmO`. -/
theorem AlmostEqual.isTypeOmO_iff {R S : M → M → Prop} (h : AlmostEqual R S) :
    IsTypeOmO R ↔ IsTypeOmO S :=
  and_congr (lowerPart_almostEqual_props h).2.2
    (and_congr (lowerPart_almostEqual_props (almostEqual_flip h)).2.2
      (lowerPart_almostEqual_props (almostEqual_incompRel h)).2.1)
end TypeDefs

section MinimalTypes
universe u v w
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {R : M → M → Prop}

private lemma parts_of_isTypeZero (h : IsTypeZero R) (hmin : L.IsMinimal M) :
    (incompPart R).Infinite ∧ (lowerPart R).Finite ∧ (upperPart R).Finite :=
  ⟨@Set.infinite_of_finite_compl _ hmin.1 _ h,
    h.subset (disjoint_lowerPart_incompPart R hmin).subset_compl_right,
    h.subset (disjoint_upperPart_incompPart R hmin).subset_compl_right⟩
private lemma parts_of_isTypeOm [IsStrictOrder M R] (h : IsTypeOm R) (hmin : L.IsMinimal M) :
    (lowerPart R).Infinite ∧ (upperPart R).Finite ∧ (incompPart R).Finite :=
  ⟨@Set.infinite_of_finite_compl _ hmin.1 _ h,
    h.subset (disjoint_lowerPart_upperPart R hmin).symm.subset_compl_right,
    h.subset (disjoint_lowerPart_incompPart R hmin).symm.subset_compl_right⟩
private lemma parts_of_isTypemO [IsStrictOrder M R] (h : IsTypemO R) (hmin : L.IsMinimal M) :
    (upperPart R).Infinite ∧ (lowerPart R).Finite ∧ (incompPart R).Finite :=
  ⟨@Set.infinite_of_finite_compl _ hmin.1 _ h,
    h.subset (disjoint_lowerPart_upperPart R hmin).subset_compl_right,
    h.subset (disjoint_upperPart_incompPart R hmin).symm.subset_compl_right⟩

/-- `IsTypeZero R` and `IsTypeOm R` are mutually exclusive in a minimal structure. -/
theorem not_isTypeZero_and_isTypeOm (hmin : L.IsMinimal M) : ¬ (IsTypeZero R ∧ IsTypeOm R) :=
  fun ⟨h₀, hω⟩ ↦ @Set.infinite_of_finite_compl _ hmin.1 _ hω (parts_of_isTypeZero h₀ hmin).2.1
/-- `IsTypeZero R` and `IsTypemO R` are mutually exclusive in a minimal structure. -/
theorem not_isTypeZero_and_isTypemO (hmin : L.IsMinimal M) : ¬ (IsTypeZero R ∧ IsTypemO R) :=
  fun ⟨h₀, hω⟩ ↦ @Set.infinite_of_finite_compl _ hmin.1 _ hω (parts_of_isTypeZero h₀ hmin).2.2
/-- `IsTypeZero R` and `IsTypeOmO R` are mutually exclusive in a minimal structure. -/
theorem not_isTypeZero_and_isTypeOmO (hmin : L.IsMinimal M) : ¬ (IsTypeZero R ∧ IsTypeOmO R) :=
  fun ⟨h₀, hω⟩ ↦ (parts_of_isTypeZero h₀ hmin).1 hω.2.2
/-- `IsTypeOm R` and `IsTypemO R` are mutually exclusive for a strict order on a minimal `M`. -/
theorem not_isTypeOm_and_isTypemO [IsStrictOrder M R] (hmin : L.IsMinimal M) :
    ¬ (IsTypeOm R ∧ IsTypemO R) :=
  fun ⟨h₁, h₂⟩ ↦ (parts_of_isTypemO h₂ hmin).1 (parts_of_isTypeOm h₁ hmin).2.1
/-- `IsTypeOm R` and `IsTypeOmO R` are mutually exclusive for a strict order on a minimal `M`. -/
theorem not_isTypeOm_and_isTypeOmO [IsStrictOrder M R] (hmin : L.IsMinimal M) :
    ¬ (IsTypeOm R ∧ IsTypeOmO R) := fun ⟨h₁, h₂⟩ ↦ h₂.2.1 (parts_of_isTypeOm h₁ hmin).2.1
/-- `IsTypemO R` and `IsTypeOmO R` are mutually exclusive for a strict order on a minimal `M`. -/
theorem not_isTypemO_and_isTypeOmO [IsStrictOrder M R] (hmin : L.IsMinimal M) :
    ¬ (IsTypemO R ∧ IsTypeOmO R) := fun ⟨h₁, h₂⟩ ↦ h₂.1 (parts_of_isTypemO h₁ hmin).2.1

/-- Exhaustiveness of the four-type classification for any `M`-definable strict partial order `R`
on a minimal structure `(M, L)`. -/
theorem isType_cases [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (hR : DefinableRel₂ (Set.univ : Set M) L R) :
    IsTypeZero R ∨ IsTypeOm R ∨ IsTypemO R ∨ IsTypeOmO R := by
  classical
  have : Infinite M := hmin.1
  have hcov := mem_lowerPart_or_upperPart_or_incompPart hmin hR
  by_cases hI : (incompPart R).Finite
  · by_cases hL : (lowerPart R).Infinite
    · exact if hU : (upperPart R).Infinite then Or.inr (Or.inr (Or.inr ⟨hL, hU, hI⟩))
        else Or.inr (Or.inl ((Set.not_infinite.mp hU |>.union hI).subset fun x hx ↦
          (hcov x).resolve_left hx))
    · exact if hU : (upperPart R).Infinite then
        Or.inr (Or.inr (Or.inl ((Set.not_infinite.mp hL |>.union hI).subset fun x hx ↦
          (hcov x).elim Or.inl fun h ↦ Or.inr (h.resolve_left hx))))
      else (Set.infinite_univ (lowerPart_union_upperPart_union_incompPart hmin hR ▸
          ((Set.not_infinite.mp hL).union (Set.not_infinite.mp hU)).union hI)).elim
  · exact Or.inl (incompPart_compl_finite_of_infinite hmin hR hI)
end MinimalTypes

/-! ### 2. Normalization of Strict Orders -/

section NormalizationDefs
variable {M : Type*}

/-- Canonical normalization of `R`, rearranging finite exceptional parts into an antichain. -/
@[expose]
def normalization (R : M → M → Prop) (x y : M) : Prop :=
  (IsTypeOm R ∧ ((x ∉ lowerPart R ∧ y ∈ lowerPart R) ∨
    (x ∈ lowerPart R ∧ y ∈ lowerPart R ∧ R x y))) ∨
  (¬ IsTypeOm R ∧ IsTypemO R ∧ ((x ∈ upperPart R ∧ y ∉ upperPart R) ∨
    (x ∈ upperPart R ∧ y ∈ upperPart R ∧ R x y))) ∨
  (¬ IsTypeOm R ∧ ¬ IsTypemO R ∧ IsTypeOmO R ∧ ((x ∈ incompPart R ∧ y ∉ incompPart R) ∨
    (x ∉ incompPart R ∧ y ∉ incompPart R ∧ R x y)))

/-- Definitional unfolding of `normalization`. -/
theorem normalization_def (R : M → M → Prop) : normalization R = fun x y ↦
    (IsTypeOm R ∧ ((x ∉ lowerPart R ∧ y ∈ lowerPart R) ∨
      (x ∈ lowerPart R ∧ y ∈ lowerPart R ∧ R x y))) ∨
    (¬ IsTypeOm R ∧ IsTypemO R ∧ ((x ∈ upperPart R ∧ y ∉ upperPart R) ∨
      (x ∈ upperPart R ∧ y ∈ upperPart R ∧ R x y))) ∨
    (¬ IsTypeOm R ∧ ¬ IsTypemO R ∧ IsTypeOmO R ∧ ((x ∈ incompPart R ∧ y ∉ incompPart R) ∨
      (x ∉ incompPart R ∧ y ∉ incompPart R ∧ R x y))) := rfl

private lemma normalization_cases (R : M → M → Prop) :
    (IsTypeOm R ∧ normalization R = fun x y ↦
      (x ∉ lowerPart R ∧ y ∈ lowerPart R) ∨ (x ∈ lowerPart R ∧ y ∈ lowerPart R ∧ R x y)) ∨
    (IsTypemO R ∧ normalization R = fun x y ↦
      (x ∈ upperPart R ∧ y ∉ upperPart R) ∨ (x ∈ upperPart R ∧ y ∈ upperPart R ∧ R x y)) ∨
    (IsTypeOmO R ∧ normalization R = fun x y ↦
      (x ∈ incompPart R ∧ y ∉ incompPart R) ∨ (x ∉ incompPart R ∧ y ∉ incompPart R ∧ R x y)) ∨
    (¬ IsTypeOm R ∧ ¬ IsTypemO R ∧ ¬ IsTypeOmO R ∧ normalization R = fun _ _ ↦ False) := by
  by_cases h₁ : IsTypeOm R
  · exact Or.inl ⟨h₁, by ext; dsimp only [normalization]; tauto⟩
  · by_cases h₂ : IsTypemO R
    · exact Or.inr (Or.inl ⟨h₂, by ext; dsimp only [normalization]; tauto⟩)
    · by_cases h₃ : IsTypeOmO R
      · exact Or.inr (Or.inr (Or.inl ⟨h₃, by ext; dsimp only [normalization]; tauto⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h₁, h₂, h₃, by ext; dsimp only [normalization]; tauto⟩))

/-- A binary relation `R` on `M` is *normalized* if its finite exceptional parts are empty (or `R`
itself is empty in the `Type(∅)` case). -/
@[expose]
def IsNormalized (R : M → M → Prop) : Prop :=
  (IsTypeOm R ∧ lowerPart R = Set.univ) ∨ (IsTypemO R ∧ upperPart R = Set.univ) ∨
    (IsTypeOmO R ∧ incompPart R = ∅) ∨ (IsTypeZero R ∧ R = fun _ _ ↦ False)
/-- Definitional unfolding of `IsNormalized`. -/
theorem isNormalized_def (R : M → M → Prop) : IsNormalized R =
    ((IsTypeOm R ∧ lowerPart R = Set.univ) ∨ (IsTypemO R ∧ upperPart R = Set.univ) ∨
      (IsTypeOmO R ∧ incompPart R = ∅) ∨ (IsTypeZero R ∧ R = fun _ _ ↦ False)) := rfl
/-- Characterization of `IsNormalized`. -/
@[simp, grind =]
theorem isNormalized_iff {R : M → M → Prop} : IsNormalized R ↔
    (IsTypeOm R ∧ lowerPart R = Set.univ) ∨ (IsTypemO R ∧ upperPart R = Set.univ) ∨
      (IsTypeOmO R ∧ incompPart R = ∅) ∨ (IsTypeZero R ∧ R = fun _ _ ↦ False) := Iff.rfl

private lemma isStrictOrder_prepend (R : M → M → Prop) [IsStrictOrder M R] (S : Set M) :
    IsStrictOrder M (fun x y ↦ (x ∉ S ∧ y ∈ S) ∨ (x ∈ S ∧ y ∈ S ∧ R x y)) where
  irrefl x h := h.elim (fun h₁ ↦ h₁.1 h₁.2) (fun h₂ ↦ irrefl x h₂.2.2)
  trans _ _ _ hxy hyz := by
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy, h₁⟩ <;> rcases hyz with ⟨hy', _⟩ | ⟨_, hz, h₂⟩
    exacts [(hy' hy).elim, Or.inl ⟨hx, hz⟩, (hy' hy).elim, Or.inr ⟨hx, hz, _root_.trans h₁ h₂⟩]

/-- For any strict partial order `R`, `normalization R` is a strict partial order. -/
instance isStrictOrder_normalization (R : M → M → Prop) [IsStrictOrder M R] :
    IsStrictOrder M (normalization R) := by
  rcases normalization_cases R with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, _, e⟩ <;> rw [e]
  · exact isStrictOrder_prepend R (lowerPart R)
  · convert @isStrictOrder_flip M _
      (@isStrictOrder_prepend M _ (isStrictOrder_flip R) (upperPart R)) using 1
    ext x y; simp [_root_.flip]; tauto
  · convert isStrictOrder_prepend R (incompPart R)ᶜ using 1; ext x y; simp
  · exact { irrefl := fun _ h ↦ h, trans := fun _ _ _ h _ ↦ h }

/-- Formula for `normalization R` when `IsTypeOm R`. -/
theorem normalization_of_isTypeOm {R : M → M → Prop} (h : IsTypeOm R) : normalization R =
    fun x y ↦ (x ∉ lowerPart R ∧ y ∈ lowerPart R) ∨ (x ∈ lowerPart R ∧ y ∈ lowerPart R ∧ R x y) :=
  by ext; dsimp only [normalization]; tauto
end NormalizationDefs

section NormalizationHelpers
universe u v w
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private lemma definable₁_exists_mem {P : Set M} (hP : (Set.univ : Set M).Definable₁ L P)
    {Q : M → M → Prop} (hQ : DefinableRel₂ (Set.univ : Set M) L Q) :
    (Set.univ : Set M).Definable₁ L {x : M | ∃ y ∈ P, Q x y} := by
  classical
  have hall : (Set.univ : Set M).Definable₁ L {x : M | ∀ y ∈ P, ¬ Q x y} := by
    rw [Set.Definable₁]
    refine (congr_arg (Set.Definable Set.univ L) (Set.ext fun v ↦ ?_)).mpr
      (((hP.preimage_comp (fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1))).compl.union
        (hQ.preimage_comp ![Sum.inl (0 : Fin 1), Sum.inr (0 : Fin 1)]).compl).forall_of_finite)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, Function.comp_def,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Sum.elim_inl]
    exact ⟨fun h u ↦ or_iff_not_imp_left.mpr fun hn ↦ h (u 0) (not_not.mp hn),
      fun h y hyP hQy ↦ (h (fun _ ↦ y)).resolve_left (fun hnP ↦ hnP hyP) hQy⟩
  exact (Set.ext fun _ ↦ by simp : {x : M | ∃ y ∈ P, Q x y} = {x : M | ∀ y ∈ P, ¬ Q x y}ᶜ) ▸
    hall.compl

private lemma finite_exists_max_rel {R : M → M → Prop} [IsStrictOrder M R]
    {S : Set M} (hS : S.Finite) (hne : S.Nonempty) : ∃ m ∈ S, ∀ y ∈ S, ¬ R m y := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty hne).elim
  | @insert a t _ _ ih =>
    rcases Set.eq_empty_or_nonempty t with rfl | htne
    · exact ⟨a, mem_insert a ∅, fun y hy hay ↦
        (mem_insert_iff.mp hy).elim (fun h ↦ irrefl a (h ▸ hay)) (notMem_empty y)⟩
    · obtain ⟨m, hm, hmmax⟩ := ih htne
      exact if hma : R m a then ⟨a, mem_insert a t, fun y hy hay ↦ (mem_insert_iff.mp hy).elim
          (fun h ↦ irrefl a (h ▸ hay)) fun hyt ↦ hmmax y hyt (_root_.trans hma hay)⟩
        else ⟨m, mem_insert_of_mem a hm, fun y hy hmy ↦ (mem_insert_iff.mp hy).elim
          (fun h ↦ hma (h ▸ hmy)) fun hyt ↦ hmmax y hyt hmy⟩
end NormalizationHelpers

section NormalizationMinimal
universe u v w
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {R : M → M → Prop}

private lemma definableRel₂_mem_left {S : Set M} (hS : (Set.univ : Set M).Definable₁ L S) :
    DefinableRel₂ (Set.univ : Set M) L (fun x _ ↦ x ∈ S) := by
  simpa [definableRel₂_iff_definable, Set.Definable₁] using hS.preimage_comp fun _ : Fin 1 ↦ 0
private lemma definableRel₂_mem_right {S : Set M} (hS : (Set.univ : Set M).Definable₁ L S) :
    DefinableRel₂ (Set.univ : Set M) L (fun _ y ↦ y ∈ S) := by
  simpa [definableRel₂_iff_definable, Set.Definable₁] using hS.preimage_comp fun _ : Fin 1 ↦ 1

/-- If `R` is `M`-definable in `L`, then `normalization R` is `M`-definable in `L`. -/
theorem definableRel₂_normalization (hR : DefinableRel₂ (Set.univ : Set M) L R) :
    DefinableRel₂ (Set.univ : Set M) L (normalization R) := by
  rcases normalization_cases R with ⟨h₁, e⟩ | ⟨h₂, e⟩ | ⟨h₃, e⟩ | ⟨_, _, _, e⟩ <;> rw [e]
  · have hL := definable₁_of_compl_finite (L := L) h₁
    exact ((definableRel₂_mem_left hL).not.and (definableRel₂_mem_right hL)).or
      ((definableRel₂_mem_left hL).and ((definableRel₂_mem_right hL).and hR))
  · have hU := definable₁_of_compl_finite (L := L) h₂
    exact ((definableRel₂_mem_left hU).and (definableRel₂_mem_right hU).not).or
      ((definableRel₂_mem_left hU).and ((definableRel₂_mem_right hU).and hR))
  · have hI := definable₁_of_finite (L := L) h₃.2.2
    exact ((definableRel₂_mem_left hI).and (definableRel₂_mem_right hI).not).or
      ((definableRel₂_mem_left hI).not.and ((definableRel₂_mem_right hI).not.and hR))
  · exact Set.definable_empty

/-- Formula for `normalization R` when `IsTypemO R` on a minimal structure. -/
theorem normalization_of_isTypemO [IsStrictOrder M R] (hmin : L.IsMinimal M) (h : IsTypemO R) :
    normalization R = fun x y ↦
      (x ∈ upperPart R ∧ y ∉ upperPart R) ∨ (x ∈ upperPart R ∧ y ∈ upperPart R ∧ R x y) := by
  have := not_isTypeOm_and_isTypemO (R := R) hmin; ext; dsimp only [normalization]; tauto
/-- Formula for `normalization R` when `IsTypeOmO R` on a minimal structure. -/
theorem normalization_of_isTypeOmO [IsStrictOrder M R] (hmin : L.IsMinimal M) (h : IsTypeOmO R) :
    normalization R = fun x y ↦ (x ∈ incompPart R ∧ y ∉ incompPart R) ∨
      (x ∉ incompPart R ∧ y ∉ incompPart R ∧ R x y) := by
  have := not_isTypeOm_and_isTypeOmO (R := R) hmin
  have := not_isTypemO_and_isTypeOmO (R := R) hmin; ext; dsimp only [normalization]; tauto
/-- Formula for `normalization R` when `IsTypeZero R` on a minimal structure. -/
theorem normalization_of_isTypeZero (hmin : L.IsMinimal M) (h : IsTypeZero R) :
    normalization R = fun _ _ ↦ False := by
  have := not_isTypeZero_and_isTypeOm (R := R) hmin
  have := not_isTypeZero_and_isTypemO (R := R) hmin
  have := not_isTypeZero_and_isTypeOmO (R := R) hmin; ext; dsimp only [normalization]; tauto

/-- Every `M`-definable `Type(∅)` strict partial order on a minimal structure is an antichain on
a cofinite subset of `M` (`minimal2.tex:187`). -/
theorem exists_cofinite_isAntichain_of_isTypeZero [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (hR : DefinableRel₂ (Set.univ : Set M) L R) (h₀ : IsTypeZero R) :
    ∃ C : Set M, Cᶜ.Finite ∧ IsAntichain R C := by
  classical
  have : Infinite M := hmin.1
  obtain ⟨hI_inf, _, hU_fin⟩ := parts_of_isTypeZero h₀ hmin
  let S : Set M := (upperPart R)ᶜ
  have hSc : Sᶜ.Finite := by simpa only [S, compl_compl] using hU_fin
  let MaxS : Set M := {x : M | x ∈ S ∧ ∀ y ∈ S, ¬ R x y}
  have hS_def : (Set.univ : Set M).Definable₁ L S := (definable₁_of_finite (L := L) hU_fin).compl
  have hMaxS_def : (Set.univ : Set M).Definable₁ L MaxS := by
    rw [Set.Definable₁]
    convert hS_def.inter (definable₁_exists_mem hS_def hR).compl using 1
    ext v; simp [MaxS]
  have hMaxS_anti : IsAntichain R MaxS := fun _ hx _ hy _ hxy ↦ hx.2 _ hy.1 hxy
  have hMaxS_disj_L : Disjoint MaxS (lowerPart R) := Set.disjoint_left.mpr fun a haMax haL ↦
    let ⟨y, hay, hyS⟩ := (Set.infinite_of_finite_compl (by
      rw [compl_inter]; exact haL.union hSc : ({y : M | R a y} ∩ S)ᶜ.Finite)).nonempty
    haMax.2 y hyS hay
  have hMaxS_sub_I : MaxS ⊆ incompPart R := fun a haMax ↦ by
    rcases mem_lowerPart_or_upperPart_or_incompPart hmin hR a with haL | haU | haI
    · exact (Set.disjoint_left.mp hMaxS_disj_L haMax haL).elim
    · exact (haMax.1 haU).elim
    · exact haI
  have hI_cov : incompPart R ⊆ MaxS ∪ ⋃ m ∈ MaxS, lowerCone R m := fun x hxI ↦ by
    let T : Set M := insert x (upperCone R x ∩ S)
    have hT_fin : T.Finite :=
      ((finite_upperCone_of_mem_incompPart hxI).inter_of_left S).insert x
    obtain ⟨m, hmT, hmmax⟩ := finite_exists_max_rel (R := R) hT_fin ⟨x, mem_insert x _⟩
    have hmS : m ∈ S := (mem_insert_iff.mp hmT).elim
      (fun h ↦ h.symm ▸ Set.disjoint_right.mp (disjoint_upperPart_incompPart R hmin) hxI) (·.2)
    have hmMax : m ∈ MaxS := ⟨hmS, fun z hzS hmz ↦ hmmax z (mem_insert_of_mem _
      ⟨(mem_insert_iff.mp hmT).elim (fun h ↦ h ▸ hmz) fun hm' ↦ _root_.trans hm'.1 hmz,
        hzS⟩) hmz⟩
    exact (mem_insert_iff.mp hmT).elim (fun h ↦ Or.inl (h ▸ hmMax))
      fun hm' ↦ Or.inr (mem_biUnion hmMax hm'.1)
  have hMaxS_inf : MaxS.Infinite := fun hMaxS_fin ↦ hI_inf ((hMaxS_fin.union
    (hMaxS_fin.biUnion fun _ hm ↦ finite_lowerCone_of_mem_incompPart
      (hMaxS_sub_I hm))).subset hI_cov)
  exact ⟨MaxS, (hmin.2 MaxS hMaxS_def).resolve_left hMaxS_inf, hMaxS_anti⟩

/-- Every `M`-definable `Type(∅)` strict partial order on a minimal structure is almost equal to
the empty relation `fun _ _ ↦ False` (`minimal2.tex:187`). -/
theorem almostEqual_of_isTypeZero [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (hR : DefinableRel₂ (Set.univ : Set M) L R) (h₀ : IsTypeZero R) :
    AlmostEqual R (fun _ _ ↦ False) :=
  let ⟨C, hC, hanti⟩ := exists_cofinite_isAntichain_of_isTypeZero hmin hR h₀
  ⟨C, hC, fun a ha b hb ↦ ⟨fun hab ↦ (eq_or_ne a b).elim (fun h ↦ irrefl b (h ▸ hab))
    (fun hne ↦ hanti ha hb hne hab), False.elim⟩⟩

/-- Every strict order of non-zero type (`Type(ω)`, `Type(ω*)`, or `Type(ω + ω*)`) on a minimal
structure is almost equal to its normalization. -/
theorem almostEqual_normalization_of_nonZero [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (hnon0 : IsTypeOm R ∨ IsTypemO R ∨ IsTypeOmO R) : AlmostEqual R (normalization R) := by
  rcases hnon0 with hOm | hmO | hOmO
  · refine ⟨lowerPart R, hOm, fun a ha b hb ↦ ?_⟩; rw [normalization_of_isTypeOm hOm]
    exact ⟨fun h ↦ Or.inr ⟨ha, hb, h⟩, fun h ↦ h.elim (fun h₁ ↦ (h₁.1 ha).elim) (·.2.2)⟩
  · refine ⟨upperPart R, hmO, fun a ha b hb ↦ ?_⟩; rw [normalization_of_isTypemO hmin hmO]
    exact ⟨fun h ↦ Or.inr ⟨ha, hb, h⟩, fun h ↦ h.elim (fun h₁ ↦ (h₁.2 hb).elim) (·.2.2)⟩
  · refine ⟨(incompPart R)ᶜ, by simpa using hOmO.2.2, fun a ha b hb ↦ ?_⟩
    rw [normalization_of_isTypeOmO hmin hOmO]
    exact ⟨fun h ↦ Or.inr ⟨ha, hb, h⟩, fun h ↦ h.elim (fun h₁ ↦ (ha h₁.1).elim) (·.2.2)⟩

/-- Every `M`-definable strict partial order on a minimal structure is almost equal to its
normalization (`minimal2.tex`, Section 2). -/
theorem almostEqual_normalization [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (hR : DefinableRel₂ (Set.univ : Set M) L R) : AlmostEqual R (normalization R) :=
  (isType_cases hmin hR).elim (fun h₀ ↦ (normalization_of_isTypeZero hmin h₀).symm ▸
    almostEqual_of_isTypeZero hmin hR h₀) (almostEqual_normalization_of_nonZero hmin)

/-- When `IsTypeOm R`, `lowerPart (normalization R) = Set.univ`. -/
theorem lowerPart_normalization_of_isTypeOm (h : IsTypeOm R) :
    lowerPart (normalization R) = Set.univ := by
  classical
  ext a; simp only [mem_lowerPart_iff, normalization_of_isTypeOm h, mem_univ, iff_true]
  exact if ha : a ∈ lowerPart R then (h.union ha).subset fun y hy ↦
    if hyL : y ∈ lowerPart R then Or.inr fun hR ↦ hy (Or.inr ⟨ha, hyL, hR⟩) else Or.inl hyL
  else h.subset fun y hy hyL ↦ hy (Or.inl ⟨ha, hyL⟩)

/-- When `IsTypemO R` in a minimal structure, `upperPart (normalization R) = Set.univ`. -/
theorem upperPart_normalization_of_isTypemO [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (h : IsTypemO R) : upperPart (normalization R) = Set.univ := by
  classical
  ext a; simp only [mem_upperPart_iff, normalization_of_isTypemO hmin h, mem_univ, iff_true]
  exact if ha : a ∈ upperPart R then (h.union ha).subset fun x hx ↦
    if hxU : x ∈ upperPart R then Or.inr fun hR ↦ hx (Or.inr ⟨hxU, ha, hR⟩) else Or.inl hxU
  else h.subset fun x hx hxU ↦ hx (Or.inl ⟨hxU, ha⟩)

/-- Exact part formulas for `normalization R` when `IsTypeOmO R`. -/
theorem parts_normalization_of_isTypeOmO [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (hR : DefinableRel₂ (Set.univ : Set M) L R) (h : IsTypeOmO R) :
    incompPart (normalization R) = ∅ ∧
      lowerPart (normalization R) = lowerPart R ∪ incompPart R ∧
      upperPart (normalization R) = upperPart R := by
  classical
  have hnorm_eq := normalization_of_isTypeOmO hmin h
  have hLI_sub : lowerPart R ∪ incompPart R ⊆ lowerPart (normalization R) := fun a ha ↦ by
    rw [mem_lowerPart_iff, hnorm_eq]; rcases ha with haL | haI
    · have ha_notI := Set.disjoint_left.mp (disjoint_lowerPart_incompPart R hmin) haL
      exact (h.2.2.union haL).subset fun y hy ↦ if hyI : y ∈ incompPart R then Or.inl hyI
        else Or.inr fun hR ↦ hy (Or.inr ⟨ha_notI, hyI, hR⟩)
    · exact h.2.2.subset fun y hy ↦
        if hyI : y ∈ incompPart R then hyI else (hy (Or.inl ⟨haI, hyI⟩)).elim
  have hU_sub : upperPart R ⊆ upperPart (normalization R) := fun a haU ↦ by
    rw [mem_upperPart_iff, hnorm_eq]
    have ha_notI := Set.disjoint_left.mp (disjoint_upperPart_incompPart R hmin) haU
    exact haU.subset fun x hx hxR ↦ hx
      (if hxI : x ∈ incompPart R then Or.inl ⟨hxI, ha_notI⟩ else Or.inr ⟨hxI, ha_notI, hxR⟩)
  have hdLU := Set.disjoint_left.mp (disjoint_lowerPart_upperPart (normalization R) hmin)
  have hdLI := Set.disjoint_left.mp (disjoint_lowerPart_incompPart (normalization R) hmin)
  have hdUI := Set.disjoint_left.mp (disjoint_upperPart_incompPart (normalization R) hmin)
  have hcov := mem_lowerPart_or_upperPart_or_incompPart hmin hR
  refine ⟨eq_empty_iff_forall_notMem.mpr fun a haI' ↦ ?_,
    Set.Subset.antisymm (fun a haL' ↦ ?_) hLI_sub, Set.Subset.antisymm (fun a haU' ↦ ?_) hU_sub⟩
  · exact (hcov a).elim (fun hL ↦ hdLI (hLI_sub (Or.inl hL)) haI')
      fun h ↦ h.elim (fun hU ↦ hdUI (hU_sub hU) haI') fun hI ↦ hdLI (hLI_sub (Or.inr hI)) haI'
  · exact (hcov a).elim Or.inl fun h ↦ h.elim (fun hU ↦ (hdLU haL' (hU_sub hU)).elim) Or.inr
  · exact (hcov a).elim (fun hL ↦ (hdLU (hLI_sub (Or.inl hL)) haU').elim)
      fun h ↦ h.elim id fun hI ↦ (hdLU (hLI_sub (Or.inr hI)) haU').elim

/-- For any definable strict order `R` on a minimal structure, `normalization R` is normalized. -/
theorem isNormalized_normalization [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (hR : DefinableRel₂ (Set.univ : Set M) L R) : IsNormalized (normalization R) := by
  rcases normalization_cases R with ⟨h₁, _⟩ | ⟨h₂, _⟩ | ⟨h₃, _⟩ | ⟨_, _, _, heq⟩
  · have hL := lowerPart_normalization_of_isTypeOm h₁; exact Or.inl ⟨by simp [IsTypeOm, hL], hL⟩
  · have hU := upperPart_normalization_of_isTypemO hmin h₂
    exact Or.inr (Or.inl ⟨by simp [IsTypemO, hU], hU⟩)
  · obtain ⟨hI, hL, hU⟩ := parts_normalization_of_isTypeOmO hmin hR h₃
    exact Or.inr (Or.inr (Or.inl ⟨⟨hL ▸ h₃.1.mono Set.subset_union_left,
      hU ▸ h₃.2.1, hI ▸ Set.finite_empty⟩, hI⟩))
  · have hI : incompPart (normalization R) = Set.univ := by ext a; simp [heq]
    exact Or.inr (Or.inr (Or.inr ⟨by simp [IsTypeZero, hI], heq⟩))

/-- Every normalized strict order on a minimal structure equals its own normalization. -/
theorem IsNormalized.normalization_eq [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (h : IsNormalized R) : normalization R = R := by
  rcases h with ⟨hOm, hL⟩ | ⟨hmO, hU⟩ | ⟨hOmO, hI⟩ | ⟨h₀, hR⟩
  · ext x y; rw [normalization_of_isTypeOm hOm, hL]; simp
  · ext x y; rw [normalization_of_isTypemO hmin hmO, hU]; simp
  · ext x y; rw [normalization_of_isTypeOmO hmin hOmO, hI]; simp
  · rw [normalization_of_isTypeZero hmin h₀, hR]

/-- A definable strict order on a minimal structure is normalized iff it equals its own
normalization. -/
theorem isNormalized_iff_normalization_eq [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (hR : DefinableRel₂ (Set.univ : Set M) L R) : IsNormalized R ↔ normalization R = R :=
  ⟨fun h ↦ h.normalization_eq hmin, fun heq ↦ heq ▸ isNormalized_normalization hmin hR⟩
end NormalizationMinimal

section FiniteAdjustmentDefs
variable {M : Type*}

private lemma set_compl_finite_iff_sdiff {s F : Set M} (hF : F.Finite) :
    (sᶜ \ F).Finite ↔ sᶜ.Finite :=
  ⟨fun h ↦ (hF.union h).subset fun x hx ↦
    (Classical.em (x ∈ F)).elim Or.inl fun hxF ↦ Or.inr ⟨hx, hxF⟩, fun h ↦ h.sdiff⟩
private lemma set_union_compl_finite_iff {s F : Set M} (hF : F.Finite) :
    (F ∪ sᶜ).Finite ↔ sᶜ.Finite :=
  ⟨fun h ↦ h.subset Set.subset_union_right, fun h ↦ hF.union h⟩

/-- Prepending `F` as an antichain strictly below `Fᶜ` while preserving `R` on `Fᶜ`. -/
@[expose]
def prependSet (R : M → M → Prop) (F : Set M) (x y : M) : Prop :=
  (x ∈ F ∧ y ∉ F) ∨ (x ∉ F ∧ y ∉ F ∧ R x y)
/-- Definitional unfolding of `prependSet`. -/
theorem prependSet_def (R : M → M → Prop) (F : Set M) :
    prependSet R F = fun x y ↦ (x ∈ F ∧ y ∉ F) ∨ (x ∉ F ∧ y ∉ F ∧ R x y) := rfl
/-- Characterization of `prependSet`. -/
@[simp, grind =] theorem prependSet_iff {R : M → M → Prop} {F : Set M} {x y : M} :
    prependSet R F x y ↔ (x ∈ F ∧ y ∉ F) ∨ (x ∉ F ∧ y ∉ F ∧ R x y) := Iff.rfl
/-- `prependSet R F` is a strict partial order whenever `R` is. -/
instance isStrictOrder_prependSet (R : M → M → Prop) [IsStrictOrder M R] (F : Set M) :
    IsStrictOrder M (prependSet R F) where
  irrefl x h := h.elim (fun h₁ ↦ h₁.2 h₁.1) (fun h₂ ↦ irrefl x h₂.2.2)
  trans _ _ _ hxy hyz := by
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy, h₁⟩ <;> rcases hyz with ⟨hy', _⟩ | ⟨_, hz, h₂⟩
    exacts [(hy hy').elim, Or.inl ⟨hx, hz⟩, (hy hy').elim, Or.inr ⟨hx, hz, _root_.trans h₁ h₂⟩]
/-- `prependSet R F` is almost equal to `R` whenever `F` is finite. -/
theorem almostEqual_prependSet (R : M → M → Prop) {F : Set M} (hF : F.Finite) :
    AlmostEqual R (prependSet R F) :=
  ⟨Fᶜ, by simpa using hF, fun a ha b hb ↦ ⟨fun h ↦ Or.inr ⟨ha, hb, h⟩,
    fun h ↦ h.elim (fun h₁ ↦ (ha h₁.1).elim) (·.2.2)⟩⟩
/-- Every element of a finite set `F` lies in `lowerPart (prependSet R F)`. -/
theorem subset_lowerPart_prependSet (R : M → M → Prop) {F : Set M} (hF : F.Finite) :
    F ⊆ lowerPart (prependSet R F) := fun a ha ↦ by
  rw [mem_lowerPart_iff]
  exact hF.subset fun y hy ↦ Classical.byContradiction fun hyF ↦ hy (Or.inl ⟨ha, hyF⟩)
/-- Outside `F`, `prependSet R F` preserves `lowerPart`, `upperPart`, and `incompPart` when `F` is
finite. -/
theorem parts_iff_of_notMem_prependSet (R : M → M → Prop) {F : Set M} (hF : F.Finite) {x : M}
    (hx : x ∉ F) :
    (x ∈ lowerPart (prependSet R F) ↔ x ∈ lowerPart R) ∧
      (x ∈ upperPart (prependSet R F) ↔ x ∈ upperPart R) ∧
      (x ∈ incompPart (prependSet R F) ↔ x ∈ incompPart R) := by
  classical
  have hL_eq : {y : M | prependSet R F x y}ᶜ = F ∪ {y : M | R x y}ᶜ := by
    ext y; by_cases hy : y ∈ F <;> simp [hx, hy]
  have hU_eq : {y : M | prependSet R F y x}ᶜ = {y : M | R y x}ᶜ \ F := by
    ext y; by_cases hy : y ∈ F <;> simp [hx, hy]
  have hI_eq : {y : M | ¬ (prependSet R F y x ∨ prependSet R F x y)}ᶜ =
      F ∪ {y : M | ¬ (R y x ∨ R x y)}ᶜ := by
    ext y; by_cases hy : y ∈ F <;> simp [hx, hy]
  simp only [mem_lowerPart_iff, mem_upperPart_iff, mem_incompPart_iff, hL_eq, hU_eq, hI_eq]
  exact ⟨set_union_compl_finite_iff hF, set_compl_finite_iff_sdiff hF,
    set_union_compl_finite_iff hF⟩

/-- Appending `F` as an antichain strictly above `Fᶜ` while preserving `R` on `Fᶜ`. -/
@[expose]
def appendSet (R : M → M → Prop) (F : Set M) (x y : M) : Prop :=
  (x ∉ F ∧ y ∈ F) ∨ (x ∉ F ∧ y ∉ F ∧ R x y)
/-- Definitional unfolding of `appendSet`. -/
theorem appendSet_def (R : M → M → Prop) (F : Set M) :
    appendSet R F = fun x y ↦ (x ∉ F ∧ y ∈ F) ∨ (x ∉ F ∧ y ∉ F ∧ R x y) := rfl
/-- Characterization of `appendSet`. -/
@[simp, grind =] theorem appendSet_iff {R : M → M → Prop} {F : Set M} {x y : M} :
    appendSet R F x y ↔ (x ∉ F ∧ y ∈ F) ∨ (x ∉ F ∧ y ∉ F ∧ R x y) := Iff.rfl
private lemma appendSet_eq_flip_prependSet (R : M → M → Prop) (F : Set M) :
    appendSet R F = _root_.flip (prependSet (_root_.flip R) F) := by
  ext x y; simp only [appendSet_iff, prependSet_iff, _root_.flip]; tauto
/-- `appendSet R F` is a strict partial order whenever `R` is. -/
instance isStrictOrder_appendSet (R : M → M → Prop) [IsStrictOrder M R] (F : Set M) :
    IsStrictOrder M (appendSet R F) := by
  rw [appendSet_eq_flip_prependSet]
  exact @isStrictOrder_flip M _ (@isStrictOrder_prependSet M _ (isStrictOrder_flip R) F)
/-- `appendSet R F` is almost equal to `R` whenever `F` is finite. -/
theorem almostEqual_appendSet (R : M → M → Prop) {F : Set M} (hF : F.Finite) :
    AlmostEqual R (appendSet R F) := by
  rw [appendSet_eq_flip_prependSet]
  exact almostEqual_flip (almostEqual_prependSet (_root_.flip R) hF)
/-- Every element of a finite set `F` lies in `upperPart (appendSet R F)`. -/
theorem subset_upperPart_appendSet (R : M → M → Prop) {F : Set M} (hF : F.Finite) :
    F ⊆ upperPart (appendSet R F) :=
  (appendSet_eq_flip_prependSet R F).symm ▸ subset_lowerPart_prependSet (_root_.flip R) hF
/-- Outside `F`, `appendSet R F` preserves `lowerPart`, `upperPart`, and `incompPart` when `F` is
finite. -/
theorem parts_iff_of_notMem_appendSet (R : M → M → Prop) {F : Set M} (hF : F.Finite) {x : M}
    (hx : x ∉ F) :
    (x ∈ lowerPart (appendSet R F) ↔ x ∈ lowerPart R) ∧
      (x ∈ upperPart (appendSet R F) ↔ x ∈ upperPart R) ∧
      (x ∈ incompPart (appendSet R F) ↔ x ∈ incompPart R) := by
  rw [appendSet_eq_flip_prependSet, incompPart_flip']
  have h := parts_iff_of_notMem_prependSet (_root_.flip R) hF hx
  exact ⟨h.2.1, h.1, (incompPart_flip' R ▸ h.2.2)⟩

/-- Isolating `F` as an incomparable antichain while preserving `R` on `Fᶜ`. -/
@[expose]
def isolateSet (R : M → M → Prop) (F : Set M) (x y : M) : Prop := x ∉ F ∧ y ∉ F ∧ R x y
/-- Definitional unfolding of `isolateSet`. -/
theorem isolateSet_def (R : M → M → Prop) (F : Set M) :
    isolateSet R F = fun x y ↦ x ∉ F ∧ y ∉ F ∧ R x y := rfl
/-- Characterization of `isolateSet`. -/
@[simp, grind =] theorem isolateSet_iff {R : M → M → Prop} {F : Set M} {x y : M} :
    isolateSet R F x y ↔ x ∉ F ∧ y ∉ F ∧ R x y := Iff.rfl
/-- `isolateSet R F` is a strict partial order whenever `R` is. -/
instance isStrictOrder_isolateSet (R : M → M → Prop) [IsStrictOrder M R] (F : Set M) :
    IsStrictOrder M (isolateSet R F) where
  irrefl x h := irrefl x h.2.2
  trans _ _ _ h₁ h₂ := ⟨h₁.1, h₂.2.1, _root_.trans h₁.2.2 h₂.2.2⟩
/-- `isolateSet R F` is almost equal to `R` whenever `F` is finite. -/
theorem almostEqual_isolateSet (R : M → M → Prop) {F : Set M} (hF : F.Finite) :
    AlmostEqual R (isolateSet R F) :=
  ⟨Fᶜ, by simpa using hF, fun a ha b hb ↦ ⟨fun h ↦ ⟨ha, hb, h⟩, (·.2.2)⟩⟩
/-- Every element of `F` lies in `incompPart (isolateSet R F)`. -/
theorem subset_incompPart_isolateSet (R : M → M → Prop) (F : Set M) :
    F ⊆ incompPart (isolateSet R F) := fun a ha ↦ by
  rw [mem_incompPart_iff]
  have heq : {x : M | ¬ (isolateSet R F x a ∨ isolateSet R F a x)}ᶜ = ∅ := by
    ext x; simp [isolateSet_iff, ha]
  rw [heq]; exact Set.finite_empty
/-- Outside `F`, `isolateSet R F` preserves `lowerPart`, `upperPart`, and `incompPart` when `F` is
finite. -/
theorem parts_iff_of_notMem_isolateSet (R : M → M → Prop) {F : Set M} (hF : F.Finite) {x : M}
    (hx : x ∉ F) :
    (x ∈ lowerPart (isolateSet R F) ↔ x ∈ lowerPart R) ∧
      (x ∈ upperPart (isolateSet R F) ↔ x ∈ upperPart R) ∧
      (x ∈ incompPart (isolateSet R F) ↔ x ∈ incompPart R) := by
  classical
  have hL_eq : {y : M | isolateSet R F x y}ᶜ = F ∪ {y : M | R x y}ᶜ := by
    ext y; by_cases hy : y ∈ F <;> simp [hx, hy]
  have hU_eq : {y : M | isolateSet R F y x}ᶜ = F ∪ {y : M | R y x}ᶜ := by
    ext y; by_cases hy : y ∈ F <;> simp [hx, hy]
  have hI_eq : {y : M | ¬ (isolateSet R F y x ∨ isolateSet R F x y)}ᶜ =
      {y : M | ¬ (R y x ∨ R x y)}ᶜ \ F := by
    ext y; by_cases hy : y ∈ F <;> simp [hx, hy]
  simp only [mem_lowerPart_iff, mem_upperPart_iff, mem_incompPart_iff, hL_eq, hU_eq, hI_eq]
  exact ⟨set_union_compl_finite_iff hF, set_union_compl_finite_iff hF,
    set_compl_finite_iff_sdiff hF⟩

/-- Declaring `a : M` to be the smallest element while preserving `R` on `M \ {a}`. -/
@[expose]
def prependSmallest (R : M → M → Prop) (a x y : M) : Prop :=
  (x = a ∧ y ≠ a) ∨ (x ≠ a ∧ y ≠ a ∧ R x y)
/-- Definitional unfolding of `prependSmallest`. -/
theorem prependSmallest_def (R : M → M → Prop) (a : M) :
    prependSmallest R a = fun x y ↦ (x = a ∧ y ≠ a) ∨ (x ≠ a ∧ y ≠ a ∧ R x y) := rfl
/-- Characterization of `prependSmallest`. -/
@[simp, grind =] theorem prependSmallest_iff {R : M → M → Prop} {a x y : M} :
    prependSmallest R a x y ↔ (x = a ∧ y ≠ a) ∨ (x ≠ a ∧ y ≠ a ∧ R x y) := Iff.rfl
private lemma prependSmallest_eq_prependSet (R : M → M → Prop) (a : M) :
    prependSmallest R a = prependSet R {a} := by ext x y; simp
/-- `prependSmallest R a` is a strict partial order whenever `R` is. -/
instance isStrictOrder_prependSmallest (R : M → M → Prop) [IsStrictOrder M R] (a : M) :
    IsStrictOrder M (prependSmallest R a) :=
  prependSmallest_eq_prependSet R a ▸ isStrictOrder_prependSet R {a}
/-- `prependSmallest R a` is almost equal to `R`. -/
theorem almostEqual_prependSmallest (R : M → M → Prop) (a : M) :
    AlmostEqual R (prependSmallest R a) :=
  prependSmallest_eq_prependSet R a ▸ almostEqual_prependSet R (Set.finite_singleton a)
/-- `a` lies in `lowerPart (prependSmallest R a)`. -/
theorem mem_lowerPart_prependSmallest (R : M → M → Prop) (a : M) :
    a ∈ lowerPart (prependSmallest R a) := prependSmallest_eq_prependSet R a ▸
  subset_lowerPart_prependSet R (Set.finite_singleton a) (Set.mem_singleton a)
/-- Outside `{a}`, `prependSmallest R a` preserves `lowerPart`, `upperPart`, and `incompPart`. -/
theorem parts_iff_of_ne_prependSmallest (R : M → M → Prop) {a x : M} (hx : x ≠ a) :
    (x ∈ lowerPart (prependSmallest R a) ↔ x ∈ lowerPart R) ∧
      (x ∈ upperPart (prependSmallest R a) ↔ x ∈ upperPart R) ∧
      (x ∈ incompPart (prependSmallest R a) ↔ x ∈ incompPart R) :=
  prependSmallest_eq_prependSet R a ▸ parts_iff_of_notMem_prependSet R (Set.finite_singleton a) hx

/-- Declaring `a : M` to be the greatest element while preserving `R` on `M \ {a}`. -/
@[expose]
def appendGreatest (R : M → M → Prop) (a x y : M) : Prop :=
  (x ≠ a ∧ y = a) ∨ (x ≠ a ∧ y ≠ a ∧ R x y)
/-- Definitional unfolding of `appendGreatest`. -/
theorem appendGreatest_def (R : M → M → Prop) (a : M) :
    appendGreatest R a = fun x y ↦ (x ≠ a ∧ y = a) ∨ (x ≠ a ∧ y ≠ a ∧ R x y) := rfl
/-- Characterization of `appendGreatest`. -/
@[simp, grind =] theorem appendGreatest_iff {R : M → M → Prop} {a x y : M} :
    appendGreatest R a x y ↔ (x ≠ a ∧ y = a) ∨ (x ≠ a ∧ y ≠ a ∧ R x y) := Iff.rfl
private lemma appendGreatest_eq_appendSet (R : M → M → Prop) (a : M) :
    appendGreatest R a = appendSet R {a} := by ext x y; simp
/-- `appendGreatest R a` is a strict partial order whenever `R` is. -/
instance isStrictOrder_appendGreatest (R : M → M → Prop) [IsStrictOrder M R] (a : M) :
    IsStrictOrder M (appendGreatest R a) :=
  appendGreatest_eq_appendSet R a ▸ isStrictOrder_appendSet R {a}
/-- `appendGreatest R a` is almost equal to `R`. -/
theorem almostEqual_appendGreatest (R : M → M → Prop) (a : M) :
    AlmostEqual R (appendGreatest R a) :=
  appendGreatest_eq_appendSet R a ▸ almostEqual_appendSet R (Set.finite_singleton a)
/-- `a` lies in `upperPart (appendGreatest R a)`. -/
theorem mem_upperPart_appendGreatest (R : M → M → Prop) (a : M) :
    a ∈ upperPart (appendGreatest R a) := appendGreatest_eq_appendSet R a ▸
  subset_upperPart_appendSet R (Set.finite_singleton a) (Set.mem_singleton a)
/-- Outside `{a}`, `appendGreatest R a` preserves `lowerPart`, `upperPart`, and `incompPart`. -/
theorem parts_iff_of_ne_appendGreatest (R : M → M → Prop) {a x : M} (hx : x ≠ a) :
    (x ∈ lowerPart (appendGreatest R a) ↔ x ∈ lowerPart R) ∧
      (x ∈ upperPart (appendGreatest R a) ↔ x ∈ upperPart R) ∧
      (x ∈ incompPart (appendGreatest R a) ↔ x ∈ incompPart R) :=
  appendGreatest_eq_appendSet R a ▸ parts_iff_of_notMem_appendSet R (Set.finite_singleton a) hx

/-- Isolating `a : M` as an incomparable element while preserving `R` on `M \ {a}`. -/
@[expose]
def isolateIncomp (R : M → M → Prop) (a x y : M) : Prop := x ≠ a ∧ y ≠ a ∧ R x y
/-- Definitional unfolding of `isolateIncomp`. -/
theorem isolateIncomp_def (R : M → M → Prop) (a : M) :
    isolateIncomp R a = fun x y ↦ x ≠ a ∧ y ≠ a ∧ R x y := rfl
/-- Characterization of `isolateIncomp`. -/
@[simp, grind =] theorem isolateIncomp_iff {R : M → M → Prop} {a x y : M} :
    isolateIncomp R a x y ↔ x ≠ a ∧ y ≠ a ∧ R x y := Iff.rfl
private lemma isolateIncomp_eq_isolateSet (R : M → M → Prop) (a : M) :
    isolateIncomp R a = isolateSet R {a} := by ext x y; simp
/-- `isolateIncomp R a` is a strict partial order whenever `R` is. -/
instance isStrictOrder_isolateIncomp (R : M → M → Prop) [IsStrictOrder M R] (a : M) :
    IsStrictOrder M (isolateIncomp R a) :=
  isolateIncomp_eq_isolateSet R a ▸ isStrictOrder_isolateSet R {a}
/-- `isolateIncomp R a` is almost equal to `R`. -/
theorem almostEqual_isolateIncomp (R : M → M → Prop) (a : M) :
    AlmostEqual R (isolateIncomp R a) :=
  isolateIncomp_eq_isolateSet R a ▸ almostEqual_isolateSet R (Set.finite_singleton a)
/-- `a` lies in `incompPart (isolateIncomp R a)`. -/
theorem mem_incompPart_isolateIncomp (R : M → M → Prop) (a : M) :
    a ∈ incompPart (isolateIncomp R a) :=
  isolateIncomp_eq_isolateSet R a ▸ subset_incompPart_isolateSet R {a} (Set.mem_singleton a)
/-- Outside `{a}`, `isolateIncomp R a` preserves `lowerPart`, `upperPart`, and `incompPart`. -/
theorem parts_iff_of_ne_isolateIncomp (R : M → M → Prop) {a x : M} (hx : x ≠ a) :
    (x ∈ lowerPart (isolateIncomp R a) ↔ x ∈ lowerPart R) ∧
      (x ∈ upperPart (isolateIncomp R a) ↔ x ∈ upperPart R) ∧
      (x ∈ incompPart (isolateIncomp R a) ↔ x ∈ incompPart R) :=
  isolateIncomp_eq_isolateSet R a ▸ parts_iff_of_notMem_isolateSet R (Set.finite_singleton a) hx
end FiniteAdjustmentDefs

section FiniteAdjustmentsMinimal
universe u v w
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {R : M → M → Prop}

/-- If `R` is `M`-definable and `F` is finite, then `prependSet R F` is `M`-definable. -/
theorem definableRel₂_prependSet (hR : DefinableRel₂ (Set.univ : Set M) L R) {F : Set M}
    (hF : F.Finite) : DefinableRel₂ (Set.univ : Set M) L (prependSet R F) :=
  let hF_def := definable₁_of_finite (L := L) hF
  let hL := definableRel₂_mem_left hF_def
  let hR' := definableRel₂_mem_right hF_def
  (prependSet_def R F).symm ▸ (hL.and hR'.not).or (hL.not.and (hR'.not.and hR))
/-- If `R` is `M`-definable and `F` is finite, then `appendSet R F` is `M`-definable. -/
theorem definableRel₂_appendSet (hR : DefinableRel₂ (Set.univ : Set M) L R) {F : Set M}
    (hF : F.Finite) : DefinableRel₂ (Set.univ : Set M) L (appendSet R F) := by
  rw [appendSet_eq_flip_prependSet]; exact (definableRel₂_prependSet hR.swap hF).swap
/-- If `R` is `M`-definable and `F` is finite, then `isolateSet R F` is `M`-definable. -/
theorem definableRel₂_isolateSet (hR : DefinableRel₂ (Set.univ : Set M) L R) {F : Set M}
    (hF : F.Finite) : DefinableRel₂ (Set.univ : Set M) L (isolateSet R F) :=
  let hF_def := definable₁_of_finite (L := L) hF
  (isolateSet_def R F).symm ▸
    (definableRel₂_mem_left hF_def).not.and ((definableRel₂_mem_right hF_def).not.and hR)
/-- If `R` is `M`-definable, then `prependSmallest R a` is `M`-definable. -/
theorem definableRel₂_prependSmallest (hR : DefinableRel₂ (Set.univ : Set M) L R) (a : M) :
    DefinableRel₂ (Set.univ : Set M) L (prependSmallest R a) :=
  prependSmallest_eq_prependSet R a ▸ definableRel₂_prependSet hR (Set.finite_singleton a)
/-- If `R` is `M`-definable, then `appendGreatest R a` is `M`-definable. -/
theorem definableRel₂_appendGreatest (hR : DefinableRel₂ (Set.univ : Set M) L R) (a : M) :
    DefinableRel₂ (Set.univ : Set M) L (appendGreatest R a) :=
  appendGreatest_eq_appendSet R a ▸ definableRel₂_appendSet hR (Set.finite_singleton a)
/-- If `R` is `M`-definable, then `isolateIncomp R a` is `M`-definable. -/
theorem definableRel₂_isolateIncomp (hR : DefinableRel₂ (Set.univ : Set M) L R) (a : M) :
    DefinableRel₂ (Set.univ : Set M) L (isolateIncomp R a) :=
  isolateIncomp_eq_isolateSet R a ▸ definableRel₂_isolateSet hR (Set.finite_singleton a)

/-- For any normalized strict order on a minimal structure, each of `lowerPart`, `upperPart`, and
`incompPart` is either empty or infinite (`minimal2.tex:189`). -/
theorem IsNormalized.parts_empty_or_infinite [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (hnorm : IsNormalized R) :
    (lowerPart R = ∅ ∨ (lowerPart R).Infinite) ∧
      (upperPart R = ∅ ∨ (upperPart R).Infinite) ∧
      (incompPart R = ∅ ∨ (incompPart R).Infinite) := by
  have : Infinite M := hmin.1
  rcases hnorm with ⟨_, hL⟩ | ⟨_, hU⟩ | ⟨hOmO, hI⟩ | ⟨_, hR⟩
  · exact ⟨Or.inr (hL ▸ Set.infinite_univ),
      Or.inl (by simpa [hL] using disjoint_lowerPart_upperPart R hmin),
      Or.inl (by simpa [hL] using disjoint_lowerPart_incompPart R hmin)⟩
  · exact ⟨Or.inl (by simpa [hU] using disjoint_lowerPart_upperPart R hmin),
      Or.inr (hU ▸ Set.infinite_univ),
      Or.inl (by simpa [hU] using disjoint_upperPart_incompPart R hmin)⟩
  · exact ⟨Or.inr hOmO.1, Or.inr hOmO.2.1, Or.inl hI⟩
  · have hI : incompPart R = Set.univ := by ext a; simp [hR]
    exact ⟨Or.inl (by simpa [hI] using disjoint_lowerPart_incompPart R hmin),
      Or.inl (by simpa [hI] using disjoint_upperPart_incompPart R hmin),
      Or.inr (hI ▸ Set.infinite_univ)⟩

/-- Every `M`-definable strict partial order `R` on a minimal structure is almost equal to a
definable strict partial order `R'` whose three parts `lowerPart R'`, `upperPart R'`, and
`incompPart R'` are each either empty or infinite (`minimal2.tex:189`). -/
theorem exists_almostEqual_parts_empty_or_infinite [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (hR : DefinableRel₂ (Set.univ : Set M) L R) :
    ∃ R' : M → M → Prop, IsStrictOrder M R' ∧ DefinableRel₂ (Set.univ : Set M) L R' ∧
      AlmostEqual R R' ∧
      (lowerPart R' = ∅ ∨ (lowerPart R').Infinite) ∧
      (upperPart R' = ∅ ∨ (upperPart R').Infinite) ∧
      (incompPart R' = ∅ ∨ (incompPart R').Infinite) :=
  let ⟨hL, hU, hI⟩ := (isNormalized_normalization hmin hR).parts_empty_or_infinite hmin
  ⟨normalization R, isStrictOrder_normalization R, definableRel₂_normalization hR,
    almostEqual_normalization hmin hR, hL, hU, hI⟩
end FiniteAdjustmentsMinimal

/-! ### 3. Chain Characterizations of Order Types -/

section ChainCharacterization
universe u v w
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {R : M → M → Prop}

private lemma injective_of_strictChain {α : Type*} [LinearOrder α] [IsStrictOrder M R]
    {f : α → M} (hf : ∀ a b : α, a < b → R (f a) (f b)) : Function.Injective f := fun a b hab ↦
  (lt_trichotomy a b).elim (fun h ↦ (irrefl (f b) (hab ▸ hf a b h)).elim)
    fun h ↦ h.elim id fun hgt ↦ (irrefl (f b) (hab ▸ hf b a hgt)).elim

private lemma infinite_lowerPart_iff_ascending [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (hR : DefinableRel₂ (Set.univ : Set M) L R) :
    (lowerPart R).Infinite ↔ ∃ f : ℕ → M, ∀ i j : ℕ, i < j → R (f i) (f j) := by
  refine ⟨fun hL ↦ let ⟨f, _, _, hlt⟩ := exists_strict_ascending_chain_in_lowerPart hL; ⟨f, hlt⟩,
    fun ⟨f, hf⟩ ↦ ?_⟩
  have hinj := injective_of_strictChain hf
  refine (Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.mpr fun i ↦ ?_)
  have hginj : Function.Injective (fun k : ℕ ↦ f (i + 1 + k)) :=
    fun a b hab ↦ by have := hinj hab; omega
  exact (hmin.2 _ (hR.definable₁_right (mem_univ (f i)))).resolve_left
    ((Set.infinite_range_of_injective hginj).mono
      (Set.range_subset_iff.mpr fun k ↦ hf i (i + 1 + k) (by omega)))

/-- For any `M`-definable strict partial order `R` on a minimal structure `(M, L)`, `(M, R)`
contains an infinite ascending chain iff `R` has type `Type(ω)` or `Type(ω + ω*)`. -/
theorem exists_ascending_chain_iff [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (hR : DefinableRel₂ (Set.univ : Set M) L R) :
    (∃ f : ℕ → M, ∀ i j : ℕ, i < j → R (f i) (f j)) ↔ IsTypeOm R ∨ IsTypeOmO R := by
  rw [← infinite_lowerPart_iff_ascending hmin hR]
  refine ⟨fun hL ↦ ?_, fun h ↦ h.elim (fun hOm ↦ (parts_of_isTypeOm hOm hmin).1) (·.1)⟩
  rcases isType_cases hmin hR with h₀ | hOm | hmO | hOmO
  exacts [(hL (parts_of_isTypeZero h₀ hmin).2.1).elim, Or.inl hOm,
    (hL (parts_of_isTypemO hmO hmin).2.1).elim, Or.inr hOmO]

/-- For any `M`-definable strict partial order `R` on a minimal structure `(M, L)`, `(M, R)`
contains an infinite descending chain iff `R` has type `Type(ω*)` or `Type(ω + ω*)`. -/
theorem exists_descending_chain_iff [IsStrictOrder M R] (hmin : L.IsMinimal M)
    (hR : DefinableRel₂ (Set.univ : Set M) L R) :
    (∃ f : ℕ → M, ∀ i j : ℕ, i < j → R (f j) (f i)) ↔ IsTypemO R ∨ IsTypeOmO R := by
  have := isStrictOrder_flip R
  exact (exists_ascending_chain_iff (R := _root_.flip R) hmin hR.swap).trans
    (or_congr isTypeOm_flip_iff isTypeOmO_flip_iff)

/-- A normalized `Type(ω)` strict order on a minimal structure does not contain a chain of order
type `ω + 1` (`WithTop ℕ`). -/
theorem not_exists_omega_plus_one_of_isNormalized_isTypeOm [IsStrictOrder M R]
    (hmin : L.IsMinimal M) (hnorm : IsNormalized R) (hOm : IsTypeOm R) :
    ¬ ∃ f : WithTop ℕ → M, ∀ a b : WithTop ℕ, a < b → R (f a) (f b) := by
  have hL : lowerPart R = Set.univ := hnorm.elim (·.2) fun h ↦ h.elim
    (fun h ↦ (not_isTypeOm_and_isTypemO hmin ⟨hOm, h.1⟩).elim) fun h ↦ h.elim
    (fun h ↦ (not_isTypeOm_and_isTypeOmO hmin ⟨hOm, h.1⟩).elim)
    (fun h ↦ (not_isTypeZero_and_isTypeOm hmin ⟨h.1, hOm⟩).elim)
  rintro ⟨f, hf⟩
  exact Set.infinite_range_of_injective ((injective_of_strictChain hf).comp WithTop.coe_injective)
    ((finite_lowerCone_of_mem_lowerPart (R := R) (hL.symm ▸ mem_univ (f ⊤))).subset
      (Set.range_subset_iff.mpr fun n ↦ hf (n : WithTop ℕ) ⊤ (WithTop.coe_lt_top n)))

/-- A normalized `Type(ω*)` strict order on a minimal structure does not contain a chain of order
type `1 + ω*` (`WithBot ℕᵒᵈ`). -/
theorem not_exists_one_plus_omegaDual_of_isNormalized_isTypemO [IsStrictOrder M R]
    (hmin : L.IsMinimal M) (hnorm : IsNormalized R) (hmO : IsTypemO R) :
    ¬ ∃ f : WithBot ℕᵒᵈ → M, ∀ a b : WithBot ℕᵒᵈ, a < b → R (f a) (f b) := by
  have hU : upperPart R = Set.univ := hnorm.elim
    (fun h ↦ (not_isTypeOm_and_isTypemO hmin ⟨h.1, hmO⟩).elim) fun h ↦ h.elim (·.2) fun h ↦ h.elim
    (fun h ↦ (not_isTypemO_and_isTypeOmO hmin ⟨hmO, h.1⟩).elim)
    (fun h ↦ (not_isTypeZero_and_isTypemO hmin ⟨h.1, hmO⟩).elim)
  rintro ⟨f, hf⟩
  have hginj : Function.Injective (fun n : ℕ ↦ f ((OrderDual.toDual n : ℕᵒᵈ) : WithBot ℕᵒᵈ)) :=
    (injective_of_strictChain hf).comp (WithBot.coe_injective.comp OrderDual.toDual.injective)
  exact Set.infinite_range_of_injective hginj
    ((finite_upperCone_of_mem_upperPart (R := R) (hU.symm ▸ mem_univ (f ⊥))).subset
      (Set.range_subset_iff.mpr fun n ↦ hf ⊥ _ (WithBot.bot_lt_coe (OrderDual.toDual n))))
end ChainCharacterization

/-! ### 4. Type Invariance Across Non-Trivial Definable Orders -/

section TypeInvariance
universe u v w
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private lemma infinite_lowerPart_or_upperPart_of_infinite_chain {S : M → M → Prop}
    (hmin : L.IsMinimal M) (hS : DefinableRel₂ (Set.univ : Set M) L S)
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain S C) :
    (lowerPart S).Infinite ∨ (upperPart S).Infinite := by
  classical
  obtain ⟨C, hCinf, hC⟩ := hchain
  have hsub : C ⊆ lowerPart S ∪ upperPart S := fun x hxC ↦ by
    have hdiff : (C \ {x}).Infinite := hCinf.sdiff (Set.finite_singleton x)
    have hcov : C \ {x} ⊆ {y : M | S x y} ∪ {y : M | S y x} := fun y ⟨hyC, hyne⟩ ↦
      hC hxC hyC (Ne.symm hyne)
    exact if hUx : {y : M | S x y}.Infinite then
      Or.inl ((hmin.2 _ (hS.definable₁_right (mem_univ x))).resolve_left hUx)
    else Or.inr ((hmin.2 _ (hS.definable₁_left (mem_univ x))).resolve_left fun hLfin ↦
      hdiff (((Set.not_infinite.mp hUx).union hLfin).subset hcov))
  by_contra hnot; push Not at hnot; exact hCinf ((hnot.1.union hnot.2).subset hsub)

/-- If `(M, R)` is of `Type(ω)` on a minimal structure `(M, L)` and `S` is any `M`-definable
strict partial order with an infinite chain, then `(M, S)` is either `Type(ω)` or `Type(ω*)`. -/
theorem type_fixed_of_isTypeOm {R S : M → M → Prop} [IsStrictOrder M R] [IsStrictOrder M S]
    (hmin : L.IsMinimal M) (hR : DefinableRel₂ (Set.univ : Set M) L R)
    (hS : DefinableRel₂ (Set.univ : Set M) L S)
    (hchainS : ∃ C : Set M, C.Infinite ∧ IsChain S C) (hOm : IsTypeOm R) :
    IsTypeOm S ∨ IsTypemO S := by
  classical
  have : Infinite M := hmin.1
  have hnot_both : ¬ ((lowerPart S).Infinite ∧ (upperPart S).Infinite) := fun ⟨hLS, hUS⟩ ↦ by
    let M₀ : Set M := {x : M | ∃ y ∈ lowerPart R, R x y ∧ S y x}
    have hM₀_def := definable₁_exists_mem (definable₁_of_compl_finite hOm) (hR.and hS.swap)
    have hsub_M₀ : lowerPart R ∩ upperPart S ⊆ M₀ := fun x ⟨hxR, hxU⟩ ↦
      have hc : (lowerPart R ∩ ({y : M | R x y} ∩ {y : M | S y x}))ᶜ.Finite := by
        rw [compl_inter, compl_inter]; exact hOm.union (hxR.union hxU)
      let ⟨y, hyR, hxy, hyx⟩ := (Set.infinite_of_finite_compl hc).nonempty; ⟨y, hyR, hxy, hyx⟩
    have hM₀c_fin : M₀ᶜ.Finite := (hmin.2 M₀ hM₀_def).resolve_left
      ((hUS.sdiff hOm).mono fun x (hx : x ∈ upperPart S \ (lowerPart R)ᶜ) ↦
        hsub_M₀ ⟨not_not.mp hx.2, hx.1⟩)
    have hc : (lowerPart R ∩ M₀)ᶜ.Finite := by rw [compl_inter]; exact hOm.union hM₀c_fin
    have hA_inf : ((lowerPart R ∩ M₀) ∩ lowerPart S).Infinite :=
      (hLS.sdiff hc).mono fun x (hx : x ∈ lowerPart S \ (lowerPart R ∩ M₀)ᶜ) ↦
        ⟨not_not.mp hx.2, hx.1⟩
    refine hA_inf (((hM₀c_fin.inter_of_left (lowerPart R)).biUnion fun _ hu ↦
      finite_lowerCone_of_mem_lowerPart hu.2).subset ?_)
    rintro x ⟨⟨_, hxM₀⟩, hxLS⟩
    obtain ⟨u, ⟨huR, hxu, hux⟩, humax⟩ := finite_exists_max_rel (R := R)
      (S := {y : M | y ∈ lowerPart R ∧ R x y ∧ S y x})
      ((finite_lowerCone_of_mem_lowerPart hxLS).subset fun _ hy ↦ hy.2.2) hxM₀
    exact mem_biUnion ⟨fun ⟨z, hzR, huz, hzu⟩ ↦
      humax z ⟨hzR, _root_.trans hxu huz, _root_.trans hzu hux⟩ huz, huR⟩ hxu
  have hcov := mem_lowerPart_or_upperPart_or_incompPart hmin hS
  rcases infinite_lowerPart_or_upperPart_of_infinite_chain hmin hS hchainS with hLS | hUS
  · have hUS : (upperPart S).Finite := Set.not_infinite.mp fun hUS ↦ hnot_both ⟨hLS, hUS⟩
    have hIS : (incompPart S).Finite := Set.not_infinite.mp fun hI ↦ hLS
      (lowerPart_finite_of_upperPart_finite_of_incompPart_infinite hmin hS hI hUS).1
    exact Or.inl ((hUS.union hIS).subset fun x hx ↦ (hcov x).resolve_left hx)
  · have hLS : (lowerPart S).Finite := Set.not_infinite.mp fun hLS ↦ hnot_both ⟨hLS, hUS⟩
    have hIS : (incompPart S).Finite := Set.not_infinite.mp fun hI ↦ hUS
      (upperPart_finite_of_lowerPart_finite_of_incompPart_infinite hmin hS hI hLS).1
    exact Or.inr ((hLS.union hIS).subset fun x hx ↦
      (hcov x).elim Or.inl fun h ↦ Or.inr (h.resolve_left hx))

/-- Dual invariance: if `(M, R)` is of `Type(ω*)` on a minimal structure `(M, L)` and `S` is any
`M`-definable strict partial order with an infinite chain, then `(M, S)` is either `Type(ω)` or
`Type(ω*)`. -/
theorem type_fixed_of_isTypemO {R S : M → M → Prop} [IsStrictOrder M R] [IsStrictOrder M S]
    (hmin : L.IsMinimal M) (hR : DefinableRel₂ (Set.univ : Set M) L R)
    (hS : DefinableRel₂ (Set.univ : Set M) L S)
    (hchainS : ∃ C : Set M, C.Infinite ∧ IsChain S C) (hmO : IsTypemO R) :
    IsTypeOm S ∨ IsTypemO S :=
  @type_fixed_of_isTypeOm _ _ _ _ _ (isStrictOrder_flip R) _ hmin hR.swap hS hchainS hmO

/-- If `(M, R)` is of `Type(ω + ω*)` on a minimal structure `(M, L)` and `S` is any `M`-definable
strict partial order with an infinite chain, then `(M, S)` is also of `Type(ω + ω*)`. -/
theorem type_fixed_of_isTypeOmO {R S : M → M → Prop} [IsStrictOrder M R] [IsStrictOrder M S]
    (hmin : L.IsMinimal M) (hR : DefinableRel₂ (Set.univ : Set M) L R)
    (hS : DefinableRel₂ (Set.univ : Set M) L S)
    (hchainS : ∃ C : Set M, C.Infinite ∧ IsChain S C) (hOmO : IsTypeOmO R) : IsTypeOmO S := by
  have hchainR : ∃ C : Set M, C.Infinite ∧ IsChain R C := by
    obtain ⟨f, -, -, hlt⟩ := exists_strict_ascending_chain_in_lowerPart hOmO.1
    refine ⟨Set.range f, Set.infinite_range_of_injective (injective_of_strictChain hlt), ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact (lt_trichotomy i j).elim (fun h ↦ Or.inl (hlt i j h)) fun h ↦
      h.elim (fun heq ↦ (hne (congr_arg f heq)).elim) fun hgt ↦ Or.inr (hlt j i hgt)
  rcases isType_cases hmin hS with h₀ | hOmS | hmOS | hOmOS
  · exact (infinite_lowerPart_or_upperPart_of_infinite_chain hmin hS hchainS).elim
      (fun hLS ↦ (hLS (parts_of_isTypeZero h₀ hmin).2.1).elim)
      (fun hUS ↦ (hUS (parts_of_isTypeZero h₀ hmin).2.2).elim)
  · exact (type_fixed_of_isTypeOm hmin hS hR hchainR hOmS).elim
      (fun hOmR ↦ (not_isTypeOm_and_isTypeOmO hmin ⟨hOmR, hOmO⟩).elim)
      (fun hmOR ↦ (not_isTypemO_and_isTypeOmO hmin ⟨hmOR, hOmO⟩).elim)
  · exact (type_fixed_of_isTypemO hmin hS hR hchainR hmOS).elim
      (fun hOmR ↦ (not_isTypeOm_and_isTypeOmO hmin ⟨hOmR, hOmO⟩).elim)
      (fun hmOR ↦ (not_isTypemO_and_isTypeOmO hmin ⟨hmOR, hOmO⟩).elim)
  · exact hOmOS
end TypeInvariance

/-! ### 5. Infinite Minimal Linear Orders -/

section MinimalLinearOrders

private noncomputable def relIsoNatOfFiniteLowerCone {B : Type*} {Q : B → B → Prop}
    [IsStrictTotalOrder B Q] [Infinite B] (hfin : ∀ b : B, {x : B | Q x b}.Finite) :
    Q ≃r ((· < ·) : ℕ → ℕ → Prop) := by
  classical
  let rank : B → ℕ := fun b ↦ (hfin b).toFinset.card
  have hrel : ∀ {a b : B}, Q a b → rank a < rank b := fun {a b} hab ↦
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun x hx ↦ (hfin b).mem_toFinset.mpr (_root_.trans ((hfin a).mem_toFinset.mp hx) hab),
        fun heq ↦ irrefl a ((hfin a).mem_toFinset.mp (heq ▸ (hfin b).mem_toFinset.mpr hab))⟩)
  have hinj : Function.Injective rank := fun a b hab ↦
    (trichotomous_of Q a b).elim (fun h ↦ (Nat.ne_of_lt (hrel h) hab).elim)
      fun h ↦ h.elim id fun hgt ↦ (Nat.ne_of_gt (hrel hgt) hab).elim
  have hiff : ∀ {a b : B}, rank a < rank b ↔ Q a b := fun {a b} ↦
    ⟨fun hlt ↦ (trichotomous_of Q a b).elim id fun h ↦ h.elim
      (fun heq ↦ (Nat.lt_irrefl _ (heq ▸ hlt)).elim)
      (fun hgt ↦ (Nat.lt_asymm hlt (hrel hgt)).elim), hrel⟩
  have hsurj : Function.Surjective rank := fun n ↦ by
    have hns : ¬ Set.range rank ⊆ (Finset.range (n + 1) : Set ℕ) :=
      fun hsub ↦ Set.infinite_range_of_injective hinj ((Finset.finite_toSet _).subset hsub)
    obtain ⟨_, ⟨b, rfl⟩, hbn⟩ := Set.not_subset.mp hns
    have hle : n ≤ rank b := by simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hbn; omega
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨b, rfl⟩
    · have himg : (hfin b).toFinset.image rank = Finset.range (rank b) :=
        Finset.eq_of_subset_of_card_le
          (fun _ hm ↦ let ⟨x, hx, hrx⟩ := Finset.mem_image.mp hm
            hrx ▸ Finset.mem_range.mpr (hrel ((hfin b).mem_toFinset.mp hx)))
          (by rw [Finset.card_range, Finset.card_image_of_injective _ hinj])
      obtain ⟨x, _, hrankx⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_range.mpr hlt)
      exact ⟨x, hrankx⟩
  exact { toEquiv := Equiv.ofBijective rank ⟨hinj, hsurj⟩, map_rel_iff' := hiff }

private noncomputable def orderIsoNatOfFiniteIio {B : Type*} [LinearOrder B] [Infinite B]
    (hfin : ∀ b : B, {x : B | x < b}.Finite) : B ≃o ℕ :=
  let e := relIsoNatOfFiniteLowerCone (Q := (· < ·)) hfin
  { toEquiv := e.toEquiv, map_rel_iff' := by
      simp only [le_iff_lt_or_eq]; exact or_congr e.map_rel_iff e.injective.eq_iff }

private noncomputable def orderIsoNatDualOfFiniteIoi {B : Type*} [LinearOrder B] [Infinite B]
    (hfin : ∀ b : B, {x : B | b < x}.Finite) : B ≃o ℕᵒᵈ :=
  let _ : Infinite Bᵒᵈ := Infinite.of_injective OrderDual.toDual OrderDual.toDual.injective
  OrderIso.dual (orderIsoNatOfFiniteIio (B := Bᵒᵈ) fun b ↦ hfin (OrderDual.ofDual b))

private noncomputable def orderIsoSumLexOfPartition {A : Type*} [LinearOrder A]
    {S T : Set A} (hcov : S ∪ T = Set.univ) (hdisj : Disjoint S T)
    (hlt : ∀ x ∈ S, ∀ y ∈ T, x < y) : A ≃o ↥S ⊕ₗ ↥T := by
  classical
  have hT_iff : ∀ a : A, a ∈ T ↔ a ∈ Sᶜ := fun a ↦
    ⟨fun haT haS ↦ Set.disjoint_left.mp hdisj haS haT,
      fun haSc ↦ (hcov.symm ▸ mem_univ a : a ∈ S ∪ T).resolve_left haSc⟩
  let e : ↥S ⊕ₗ ↥T ≃ A := toLex.symm.trans
    ((Equiv.sumCongr (.refl ↥S) (Equiv.subtypeEquivRight hT_iff)).trans (Equiv.Set.sumCompl S))
  refine OrderIso.symm { toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }
  obtain ⟨x | x, rfl⟩ := toLex.surjective u <;> obtain ⟨y | y, rfl⟩ := toLex.surjective v
  · simp [e, Sum.Lex.toLex_le_toLex]
  · simp [e, Sum.Lex.toLex_le_toLex, Sum.Lex.sep, (hlt x.1 x.2 y.1 y.2).le]
  · simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Equiv.refl_apply, Sum.map_inl, Sum.map_inr, Equiv.subtypeEquivRight_apply,
      Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr, Sum.Lex.toLex_le_toLex]
    exact ⟨fun h ↦ (not_le_of_gt (hlt y.1 y.2 x.1 x.2) h).elim, fun h ↦ by cases h⟩
  · simp [e, Sum.Lex.toLex_le_toLex]

private lemma incompPart_eq_empty_of_linearOrder (A : Type*) [LinearOrder A] [Infinite A] :
    incompPart ((· < ·) : A → A → Prop) = ∅ := by
  ext a; simp only [mem_incompPart_iff, mem_empty_iff_false, iff_false]
  have heq : {x : A | ¬ (x < a ∨ a < x)} = {a} := Set.ext fun x ↦
    ⟨fun h ↦ le_antisymm (not_lt.mp fun hgt ↦ h (Or.inr hgt))
      (not_lt.mp fun hlt ↦ h (Or.inl hlt)), fun h ↦ by subst h; simp⟩
  rw [heq]; exact (Set.finite_singleton a).infinite_compl

private noncomputable def orderIsoNatSumDualOfIsTypeOmO {A : Type*} [LinearOrder A] [Infinite A]
    (hmin : @Language.IsMinimal Language.strictOrder A (strictOrderStructure A))
    (hOmO : IsTypeOmO ((· < ·) : A → A → Prop)) : A ≃o ℕ ⊕ₗ ℕᵒᵈ := by
  let _ : Language.strictOrder.Structure A := strictOrderStructure A
  let R : A → A → Prop := (· < ·)
  have hcov := lowerPart_union_upperPart_union_incompPart hmin
    (definableRel₂_self_strictOrderStructureOfRel R Set.univ)
  rw [incompPart_eq_empty_of_linearOrder A, union_empty] at hcov
  let _ : Infinite ↥(lowerPart R) := hOmO.1.to_subtype
  let _ : Infinite ↥(upperPart R) := hOmO.2.1.to_subtype
  exact (orderIsoSumLexOfPartition hcov (disjoint_lowerPart_upperPart R hmin) fun x hx y hy ↦
    rel_of_mem_lowerPart_of_mem_upperPart (R := R) hmin hx hy).trans (OrderIso.sumLexCongr
      (orderIsoNatOfFiniteIio fun b ↦
        ((finite_lowerCone_of_mem_lowerPart b.2).preimage Subtype.val_injective.injOn).subset
          fun _ h ↦ h)
      (orderIsoNatDualOfFiniteIoi fun b ↦
        ((finite_upperCone_of_mem_upperPart b.2).preimage Subtype.val_injective.injOn).subset
          fun _ h ↦ h))

/-- Every normalized infinite linear order `A` minimal in `Language.strictOrder` is
order-isomorphic to `ℕ`, `ℕᵒᵈ`, or `ℕ ⊕ₗ ℕᵒᵈ`. -/
theorem infinite_minimal_linearOrder_orderIso {A : Type*} [LinearOrder A] [Infinite A]
    (hmin : @Language.IsMinimal Language.strictOrder A (strictOrderStructure A))
    (hnorm : IsNormalized ((· < ·) : A → A → Prop)) :
    Nonempty (A ≃o ℕ) ∨ Nonempty (A ≃o ℕᵒᵈ) ∨ Nonempty (A ≃o ℕ ⊕ₗ ℕᵒᵈ) := by
  rcases hnorm with ⟨_, hL⟩ | ⟨_, hU⟩ | ⟨hOmO, _⟩ | ⟨h₀, _⟩
  · exact Or.inl ⟨orderIsoNatOfFiniteIio fun b ↦
      finite_lowerCone_of_mem_lowerPart (R := (· < ·)) (hL.symm ▸ mem_univ b)⟩
  · exact Or.inr (Or.inl ⟨orderIsoNatDualOfFiniteIoi fun b ↦
      finite_upperCone_of_mem_upperPart (R := (· < ·)) (hU.symm ▸ mem_univ b)⟩)
  · exact Or.inr (Or.inr ⟨orderIsoNatSumDualOfIsTypeOmO hmin hOmO⟩)
  · exact (Set.infinite_univ
      (by simpa [IsTypeZero, incompPart_eq_empty_of_linearOrder A] using h₀)).elim

/-- `ℕ` is not order-isomorphic to `ℕ ⊕ₗ ℕᵒᵈ`. -/
theorem not_nonempty_orderIso_nat_nat_add_natDual : ¬ Nonempty (ℕ ≃o ℕ ⊕ₗ ℕᵒᵈ) := by
  rintro ⟨e⟩
  let topElem : ℕ ⊕ₗ ℕᵒᵈ := Sum.inrₗ (OrderDual.toDual 0)
  have hlt : topElem < e (e.symm topElem + 1) := by
    simpa using e.strictMono (Nat.lt_succ_self (e.symm topElem))
  refine not_lt_of_ge (Sum.Lex.le_def.mpr ?_) hlt
  rcases ofLex (e (e.symm topElem + 1)) with k | d
  exacts [Sum.Lex.sep _ _, Sum.Lex.inr (Nat.zero_le (OrderDual.ofDual d))]

/-- In `(A, <)` (`strictOrderStructure A`), the reversed strict order `fun x y : A ↦ y < x` is
`∅`-definable. -/
theorem strictOrder_orderDual_definable (A : Type*) [LT A] :
    @DefinableRel₂ A (∅ : Set A) Language.strictOrder (strictOrderStructure A)
      (fun x y : A ↦ y < x) :=
  let _ : Language.strictOrder.Structure A := strictOrderStructure A
  (definableRel₂_self_strictOrderStructureOfRel ((· < ·) : A → A → Prop) ∅).swap

section
universe u v
private lemma exists_interdef_relIso_nat_of_isTypeOm {B : Type*} {L : Language.{u, v}}
    [L.Structure B] (hmin : L.IsMinimal B) (Q : B → B → Prop) [IsStrictTotalOrder B Q]
    (hQ : DefinableRel₂ (Set.univ : Set B) L Q) (hOm : IsTypeOm Q) :
    ∃ R' : B → B → Prop, DefinableRel₂ (Set.univ : Set B) L R' ∧
      @DefinableRel₂ B (Set.univ : Set B) Language.strictOrder (strictOrderStructureOfRel R') Q ∧
      Nonempty (R' ≃r ((· < ·) : ℕ → ℕ → Prop)) := by
  classical
  have : Infinite B := hmin.1
  let C := lowerPart Q
  let R' : B → B → Prop := fun x y ↦ (x ∉ C ∧ y ∈ C) ∨ ((x ∈ C ↔ y ∈ C) ∧ Q x y)
  have hae : AlmostEqual Q R' := ⟨C, hOm, fun x hx y hy ↦
    ⟨fun h ↦ Or.inr ⟨⟨fun _ ↦ hy, fun _ ↦ hx⟩, h⟩,
      fun h ↦ h.elim (fun h₁ ↦ (h₁.1 hx).elim) (·.2)⟩⟩
  have hsto : IsStrictTotalOrder B R' := {
    irrefl := fun x h ↦ h.elim (fun h₁ ↦ h₁.1 h₁.2) (fun h₂ ↦ irrefl x h₂.2)
    trans := fun _ _ _ hxy hyz ↦ by
      rcases hxy with ⟨hx, hy⟩ | ⟨hxy, hQ₁⟩ <;> rcases hyz with ⟨hy', hz⟩ | ⟨hyz, hQ₂⟩
      exacts [(hy' hy).elim, Or.inl ⟨hx, hyz.mp hy⟩,
        Or.inl ⟨fun hxC ↦ hy' (hxy.mp hxC), hz⟩, Or.inr ⟨hxy.trans hyz, _root_.trans hQ₁ hQ₂⟩]
    trichotomous := fun x y hxy hyx ↦ by
      have hc : x ∈ C ↔ y ∈ C :=
        ⟨fun hx ↦ not_not.mp fun hy ↦ hyx (Or.inl ⟨hy, hx⟩),
          fun hy ↦ not_not.mp fun hx ↦ hxy (Or.inl ⟨hx, hy⟩)⟩
      exact Std.Trichotomous.trichotomous (r := Q) x y (fun h ↦ hxy (Or.inr ⟨hc, h⟩))
        (fun h ↦ hyx (Or.inr ⟨hc.symm, h⟩)) }
  have hfin : ∀ b : B, {x : B | R' x b}.Finite := fun b ↦
    if hb : b ∈ C then (hOm.union (finite_lowerCone_of_mem_lowerPart hb)).subset fun x hx ↦
      if hxC : x ∈ C then Or.inr (hx.elim (fun h₁ ↦ (h₁.1 hxC).elim) (·.2)) else Or.inl hxC
    else hOm.subset fun x hx hxC ↦ hx.elim (fun h₁ ↦ hb h₁.2) fun h₂ ↦ hb (h₂.1.mp hxC)
  have hC := definable₁_of_compl_finite (L := L) hOm
  have hR'_def := ((definableRel₂_mem_left hC).not.and (definableRel₂_mem_right hC)).or
    (((definableRel₂_mem_left hC).iff (definableRel₂_mem_right hC)).and hQ)
  exact ⟨R', hR'_def, (interdefinable_of_almostEqual hmin hQ hR'_def hae).2,
    ⟨@relIsoNatOfFiniteLowerCone B R' hsto _ hfin⟩⟩
end

/-- Up to interdefinability, every infinite linear order `A` minimal in `Language.strictOrder` is
isomorphic to either `(ℕ, <)` or `(ℕ ⊕ₗ ℕᵒᵈ, <)`. -/
theorem infinite_minimal_linearOrder_interdefinable {A : Type*} [LinearOrder A] [Infinite A]
    (hmin : @Language.IsMinimal Language.strictOrder A (strictOrderStructure A)) :
    ∃ R' : A → A → Prop,
      @DefinableRel₂ A (Set.univ : Set A) Language.strictOrder (strictOrderStructure A) R' ∧
      @DefinableRel₂ A (Set.univ : Set A) Language.strictOrder (strictOrderStructureOfRel R')
        ((· < ·) : A → A → Prop) ∧
      (Nonempty (R' ≃r ((· < ·) : ℕ → ℕ → Prop)) ∨
        Nonempty (R' ≃r ((· < ·) : ℕ ⊕ₗ ℕᵒᵈ → ℕ ⊕ₗ ℕᵒᵈ → Prop))) := by
  let _ : Language.strictOrder.Structure A := strictOrderStructure A
  let R : A → A → Prop := (· < ·)
  have hlt_def := definableRel₂_self_strictOrderStructureOfRel R Set.univ
  have hI : incompPart R = ∅ := incompPart_eq_empty_of_linearOrder A
  rcases isType_cases hmin hlt_def with h₀ | hOm | hmO | hOmO
  · exact (Set.infinite_univ (by simpa [IsTypeZero, hI] using h₀)).elim
  · obtain ⟨R', hR'₁, hR'₂, hrel⟩ := exists_interdef_relIso_nat_of_isTypeOm hmin R hlt_def hOm
    exact ⟨R', hR'₁, hR'₂, Or.inl hrel⟩
  · let _ : IsStrictTotalOrder A (Function.swap R) :=
      { irrefl := fun a h ↦ irrefl (r := R) a h
        trans := fun _ _ _ h₁ h₂ ↦ _root_.trans (r := R) h₂ h₁
        trichotomous := fun a b h₁ h₂ ↦ Std.Trichotomous.trichotomous (r := R) a b h₂ h₁ }
    obtain ⟨R', hR'₁, hR'₂, hrel⟩ :=
      exists_interdef_relIso_nat_of_isTypeOm hmin (Function.swap R) hlt_def.swap hmO
    let _ := strictOrderStructureOfRel R'
    exact ⟨R', hR'₁, hR'₂.swap, Or.inl hrel⟩
  · exact ⟨R, hlt_def, hlt_def, Or.inr ⟨(orderIsoNatSumDualOfIsTypeOmO hmin hOmO).toRelIsoLT⟩⟩
end MinimalLinearOrders

end Papers.arxiv_2609_36313
