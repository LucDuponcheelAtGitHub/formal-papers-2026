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

public import Papers.arxiv_2609_36313.DimOneInterpretations

/-!
# Almost Equality, Interdefinability, and the Canonical Level Map

This module formalizes Section 2 preliminaries of Grzegorz Jagiella, *On canonicity of almost
linear minimal orders* (`arXiv:2609.36313v2`), under standard Lean axioms, covering almost equality
of binary relations on cofinite sets, interdefinability in minimal structures, order rigidity of
`(ℕ, <)`, and the canonical level map and finite definable level sets for orders interpreting
`(ℕ, <)`.

## Main declarations

- `AlmostEqual`, `almostEqual_def`, `almostEqual_iff`, `AlmostEqual.refl`, `AlmostEqual.symm`,
  `AlmostEqual.trans`, `equivalence_almostEqual`, `almostEqualSetoid`: agreement of binary
  relations on a cofinite subset and the resulting equivalence relation.
- `strictOrderStructureOfRel`, `definableRel₂_self_strictOrderStructureOfRel`,
  `definable_of_definable_empty`, `definable_empty_symmDiff_of_almostEqual`,
  `definableRel₂_strictOrder_of_almostEqual`, `interdefinable_of_almostEqual`: definability of the
  symmetric difference in `Language.empty` and interdefinability of almost equal binary relations
  in minimal structures.
- `nat_orderIso_eq_refl`, `nat_lt_relIso_eq_refl`, `eq_of_surjective_nat_lt_iff`: rigidity of
  `(ℕ, <)` and uniqueness of surjective projections onto `(ℕ, <)`.
- `OrderInterprets.levelMap`, `OrderInterprets.levelMap_def`, `OrderInterprets.surjective_levelMap`,
  `OrderInterprets.levelMap_lt_iff`, `OrderInterprets.levelMap_le_iff`,
  `OrderInterprets.levelMap_eq_iff`, `OrderInterprets.eq_levelMap_of_surjective`,
  `OrderInterprets.levelSet`, `OrderInterprets.levelSet_def`, `OrderInterprets.mem_levelSet_iff`,
  `OrderInterprets.levelSet_eq_incompSet`, `OrderInterprets.nonempty_levelSet`,
  `OrderInterprets.definable₁_levelSet`, `OrderInterprets.finite_levelSet`: canonical level map
  `M → ℕ` and finite definable level fibers for orders interpreting `(ℕ, <)`.

## Source correspondence

- Section 2 (Definition 2.1, `minimal2.tex`,
  lines 149–163 and 240–247): `AlmostEqual`, `equivalence_almostEqual`, `almostEqualSetoid`,
  `definable_empty_symmDiff_of_almostEqual`, `definableRel₂_strictOrder_of_almostEqual`,
  `interdefinable_of_almostEqual`, `nat_orderIso_eq_refl`, `nat_lt_relIso_eq_refl`,
  `eq_of_surjective_nat_lt_iff`, `OrderInterprets.levelMap`, `OrderInterprets.levelSet`,
  `OrderInterprets.definable₁_levelSet`, `OrderInterprets.finite_levelSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open Set FirstOrder FirstOrder.Language

/-! ### 1. Almost Equality and Interdefinability in Minimal Structures -/

section AlmostEquality

section PureAlmostEqual

variable {M : Type*}

/-- Two binary relations `R` and `S` on `M` are *almost equal* (`AlmostEqual R S`) if they agree on
some cofinite subset `C ⊆ M`. -/
@[expose]
def AlmostEqual (R S : M → M → Prop) : Prop :=
  ∃ C : Set M, Cᶜ.Finite ∧ ∀ a ∈ C, ∀ b ∈ C, (R a b ↔ S a b)

/-- Definitional unfolding of `AlmostEqual`. -/
theorem almostEqual_def (R S : M → M → Prop) :
    AlmostEqual R S = (∃ C : Set M, Cᶜ.Finite ∧ ∀ a ∈ C, ∀ b ∈ C, (R a b ↔ S a b)) := rfl

@[grind =]
theorem almostEqual_iff {R S : M → M → Prop} :
    AlmostEqual R S ↔ ∃ C : Set M, Cᶜ.Finite ∧ ∀ a ∈ C, ∀ b ∈ C, (R a b ↔ S a b) := Iff.rfl

/-- Reflexivity of `AlmostEqual`. -/
@[refl]
theorem AlmostEqual.refl (R : M → M → Prop) : AlmostEqual R R :=
  ⟨Set.univ, by simp, fun _ _ _ _ ↦ Iff.rfl⟩

/-- Symmetry of `AlmostEqual`. -/
@[symm]
theorem AlmostEqual.symm {R S : M → M → Prop} (h : AlmostEqual R S) : AlmostEqual S R := by
  obtain ⟨C, hC, hRS⟩ := h
  exact ⟨C, hC, fun a ha b hb ↦ (hRS a ha b hb).symm⟩

/-- Transitivity of `AlmostEqual`. -/
@[trans]
theorem AlmostEqual.trans {R S T : M → M → Prop} (h₁ : AlmostEqual R S) (h₂ : AlmostEqual S T) :
    AlmostEqual R T := by
  obtain ⟨C₁, hC₁, hRS⟩ := h₁
  obtain ⟨C₂, hC₂, hST⟩ := h₂
  refine ⟨C₁ ∩ C₂, ?_, fun a ha b hb ↦ (hRS a ha.1 b hb.1).trans (hST a ha.2 b hb.2)⟩
  rw [compl_inter]
  exact hC₁.union hC₂

/-- `AlmostEqual` is an equivalence relation on binary relations `M → M → Prop`. -/
theorem equivalence_almostEqual : Equivalence (@AlmostEqual M) :=
  ⟨AlmostEqual.refl, AlmostEqual.symm, AlmostEqual.trans⟩

/-- `Setoid` of binary relations on `M` up to almost equality. -/
@[expose, instance_reducible]
def almostEqualSetoid (M : Type*) : Setoid (M → M → Prop) :=
  ⟨AlmostEqual, equivalence_almostEqual⟩

end PureAlmostEqual

section MinimalInterdefinability

universe u v w

/-- Build a `Language.strictOrder.Structure M` from any binary relation `R : M → M → Prop`. -/
@[expose, instance_reducible]
def strictOrderStructureOfRel {M : Type w} (R : M → M → Prop) :
    Language.strictOrder.Structure M :=
  @strictOrderStructure M ⟨R⟩

/-- In `strictOrderStructureOfRel R`, `R` itself is `∅`-definable (and hence `A`-definable). -/
theorem definableRel₂_self_strictOrderStructureOfRel {M : Type w} (R : M → M → Prop) (A : Set M) :
    @DefinableRel₂ M A Language.strictOrder (strictOrderStructureOfRel R) R := by
  let _ : LT M := ⟨R⟩
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  exact definableRel₂_lt A

/-- Any set definable in `(Language.empty, emptyStructure)` is definable in any `L.Structure M`. -/
theorem definable_of_definable_empty {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type*} {A : Set M} {s : Set (α → M)}
    (hs : @Set.Definable M A Language.empty emptyStructure α s) :
    A.Definable L s := by
  let _ : Language.empty.Structure M := emptyStructure
  have hexp : (LHom.ofIsEmpty Language.empty L).IsExpansionOn M :=
    { map_onFunction := fun {_} f _ ↦ Empty.elim f
      map_onRelation := fun {_} r _ ↦ Empty.elim r }
  exact hs.map_expansion (LHom.ofIsEmpty Language.empty L)

/-- In a minimal structure `M`, the symmetric difference of two `M`-definable binary relations
that are almost equal is definable with parameters in the pure language of equality
`Language.empty` (`emptyStructure`). -/
theorem definable_empty_symmDiff_of_almostEqual {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hmin : L.IsMinimal M) {R S : M → M → Prop}
    (hR : DefinableRel₂ (Set.univ : Set M) L R)
    (hS : DefinableRel₂ (Set.univ : Set M) L S)
    (hae : AlmostEqual R S) :
    @Set.Definable M (Set.univ : Set M) Language.empty emptyStructure (Fin 2)
      {v : Fin 2 → M | ¬ (R (v 0) (v 1) ↔ S (v 0) (v 1))} := by
  let _ : Language.empty.Structure M := emptyStructure
  obtain ⟨C, hCfin, hagree⟩ := hae
  let D : M → M → Prop := fun x y ↦ ¬ (R x y ↔ S x y)
  have hD_def : DefinableRel₂ (Set.univ : Set M) L D := (hR.iff hS).not
  have hsec_empty_right : ∀ a : M,
      @Set.Definable₁ M (Set.univ : Set M) Language.empty emptyStructure {y : M | D a y} := by
    intro a
    have hsecL : (Set.univ : Set M).Definable₁ L {y : M | D a y} :=
      hD_def.definable₁_right (mem_univ a)
    rcases hmin.2 {y : M | D a y} hsecL with hfin | hcfin
    · exact @definable₁_of_finite M Language.empty emptyStructure _ hfin
    · exact @definable₁_of_compl_finite M Language.empty emptyStructure _ hcfin
  have hsec_empty_left : ∀ b : M,
      @Set.Definable₁ M (Set.univ : Set M) Language.empty emptyStructure {x : M | D x b} := by
    intro b
    have hsecL : (Set.univ : Set M).Definable₁ L {x : M | D x b} :=
      hD_def.definable₁_left (mem_univ b)
    rcases hmin.2 {x : M | D x b} hsecL with hfin | hcfin
    · exact @definable₁_of_finite M Language.empty emptyStructure _ hfin
    · exact @definable₁_of_compl_finite M Language.empty emptyStructure _ hcfin
  have hrow : ∀ a : M,
      @Set.Definable M (Set.univ : Set M) Language.empty emptyStructure (Fin 2)
        {v : Fin 2 → M | v 0 = a ∧ D a (v 1)} := fun a ↦ by
    have h1 : @Set.Definable M (Set.univ : Set M) Language.empty emptyStructure (Fin 2)
        {v : Fin 2 → M | v 0 = a} :=
      (@Set.DefinableFun.proj M Language.empty emptyStructure (Fin 2) (Set.univ : Set M) 0)
        |>.ofPred_eq_const (mem_univ a)
    have h2 : @Set.Definable M (Set.univ : Set M) Language.empty emptyStructure (Fin 2)
        {v : Fin 2 → M | D a (v 1)} := by
      simpa [Set.Definable₁] using (hsec_empty_right a).preimage_comp (fun _ : Fin 1 ↦ (1 : Fin 2))
    exact h1.inter h2
  have hcol : ∀ b : M,
      @Set.Definable M (Set.univ : Set M) Language.empty emptyStructure (Fin 2)
        {v : Fin 2 → M | v 1 = b ∧ D (v 0) b} := fun b ↦ by
    have h1 : @Set.Definable M (Set.univ : Set M) Language.empty emptyStructure (Fin 2)
        {v : Fin 2 → M | v 1 = b} :=
      (@Set.DefinableFun.proj M Language.empty emptyStructure (Fin 2) (Set.univ : Set M) 1)
        |>.ofPred_eq_const (mem_univ b)
    have h2 : @Set.Definable M (Set.univ : Set M) Language.empty emptyStructure (Fin 2)
        {v : Fin 2 → M | D (v 0) b} := by
      simpa [Set.Definable₁] using (hsec_empty_left b).preimage_comp (fun _ : Fin 1 ↦ (0 : Fin 2))
    exact h1.inter h2
  classical
  let F : Finset M := hCfin.toFinset
  have hrows : @Set.Definable M (Set.univ : Set M) Language.empty emptyStructure (Fin 2)
      (⋃ a ∈ F, {v : Fin 2 → M | v 0 = a ∧ D a (v 1)}) :=
    Set.definable_biUnion_finset hrow F
  have hcols : @Set.Definable M (Set.univ : Set M) Language.empty emptyStructure (Fin 2)
      (⋃ b ∈ F, {v : Fin 2 → M | v 1 = b ∧ D (v 0) b}) :=
    Set.definable_biUnion_finset hcol F
  convert hrows.union hcols using 1
  ext v
  simp only [mem_ofPred_eq, mem_union, mem_iUnion, exists_prop, F, Finite.mem_toFinset,
    mem_compl_iff]
  constructor
  · intro hD
    by_cases hv0 : v 0 ∈ C
    · by_cases hv1 : v 1 ∈ C
      · exact (hD (hagree (v 0) hv0 (v 1) hv1)).elim
      · exact Or.inr ⟨v 1, hv1, rfl, hD⟩
    · exact Or.inl ⟨v 0, hv0, rfl, hD⟩
  · rintro (⟨a, _, rfl, hD⟩ | ⟨b, _, rfl, hD⟩) <;> exact hD

/-- In a minimal structure `M`, if `R` and `S` are `M`-definable binary relations and
`AlmostEqual R S`, then `S` is `M`-definable in `(M, R)` (`strictOrderStructureOfRel R`). -/
theorem definableRel₂_strictOrder_of_almostEqual {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hmin : L.IsMinimal M) {R S : M → M → Prop}
    (hR : DefinableRel₂ (Set.univ : Set M) L R)
    (hS : DefinableRel₂ (Set.univ : Set M) L S)
    (hae : AlmostEqual R S) :
    @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder
      (strictOrderStructureOfRel R) S := by
  let instR : Language.strictOrder.Structure M := strictOrderStructureOfRel R
  have hdiff_empty := definable_empty_symmDiff_of_almostEqual hmin hR hS hae
  have hdiff_R : @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder instR
      (fun x y ↦ ¬ (R x y ↔ S x y)) :=
    @definable_of_definable_empty Language.strictOrder M instR _ _ _ hdiff_empty
  have hR_self : @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder instR R :=
    definableRel₂_self_strictOrderStructureOfRel R Set.univ
  have heq : S = fun x y ↦ (R x y ∧ ¬ ¬ (R x y ↔ S x y)) ∨ (¬ R x y ∧ ¬ (R x y ↔ S x y)) := by
    ext x y; tauto
  rw [heq]
  exact (@DefinableRel₂.and M Language.strictOrder instR _ _ _ hR_self
    (@DefinableRel₂.not M Language.strictOrder instR _ _ hdiff_R)).or
    (@DefinableRel₂.and M Language.strictOrder instR _ _ _
      (@DefinableRel₂.not M Language.strictOrder instR _ _ hR_self) hdiff_R)

/-- Interdefinability of almost equal definable relations in a minimal structure: `S` is
`M`-definable in `(M, R)` and `R` is `M`-definable in `(M, S)`. -/
theorem interdefinable_of_almostEqual {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hmin : L.IsMinimal M) {R S : M → M → Prop}
    (hR : DefinableRel₂ (Set.univ : Set M) L R)
    (hS : DefinableRel₂ (Set.univ : Set M) L S)
    (hae : AlmostEqual R S) :
    @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder
        (strictOrderStructureOfRel R) S ∧
      @DefinableRel₂ M (Set.univ : Set M) Language.strictOrder
        (strictOrderStructureOfRel S) R :=
  ⟨definableRel₂_strictOrder_of_almostEqual hmin hR hS hae,
   definableRel₂_strictOrder_of_almostEqual hmin hS hR hae.symm⟩

end MinimalInterdefinability

end AlmostEquality

/-! ### 2. Rigidity of `(ℕ, <)` and the Canonical Level Map -/

section LevelMap

/-- Every order automorphism of `ℕ` is the identity `OrderIso.refl ℕ`. -/
theorem nat_orderIso_eq_refl (e : ℕ ≃o ℕ) : e = OrderIso.refl ℕ := by
  ext n
  exact le_antisymm (by simpa using e.symm.strictMono.id_le (e n)) (e.strictMono.id_le n)

/-- Any strict-order isomorphism `((· < ·) : ℕ → ℕ → Prop) ≃r ((· < ·) : ℕ → ℕ → Prop)` is the
identity. -/
theorem nat_lt_relIso_eq_refl (e : ((· < ·) : ℕ → ℕ → Prop) ≃r ((· < ·) : ℕ → ℕ → Prop)) :
    (e : ℕ → ℕ) = id := by
  let o : ℕ ≃o ℕ := {
    toEquiv := e.toEquiv
    map_rel_iff' := fun {a b} ↦ by
      simp only [le_iff_lt_or_eq]
      exact or_congr e.map_rel_iff e.injective.eq_iff
  }
  have ho : o = OrderIso.refl ℕ := nat_orderIso_eq_refl o
  ext n
  exact congr_arg (fun f : ℕ ≃o ℕ ↦ f n) ho

/-- Uniqueness of surjective projections onto `(ℕ, <)`: if `π₁, π₂ : M → ℕ` are surjective maps
that both pull `<` back to `R`, then `π₁ = π₂`. -/
theorem eq_of_surjective_nat_lt_iff {M : Type*} {R : M → M → Prop} {π₁ π₂ : M → ℕ}
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂)
    (h₁ : ∀ x y : M, R x y ↔ π₁ x < π₁ y) (h₂ : ∀ x y : M, R x y ↔ π₂ x < π₂ y) :
    π₁ = π₂ := by
  have hlt : ∀ x y : M, π₁ x < π₁ y ↔ π₂ x < π₂ y := fun x y ↦ (h₁ x y).symm.trans (h₂ x y)
  have heq : ∀ x y : M, π₁ x = π₁ y ↔ π₂ x = π₂ y := fun x y ↦ by
    constructor <;> intro h
    · exact le_antisymm (not_lt.mp fun hgt ↦ (lt_irrefl (π₁ x)) (h ▸ (hlt y x).mpr hgt))
        (not_lt.mp fun hgt ↦ (lt_irrefl (π₁ x)) (h ▸ (hlt x y).mpr hgt))
    · exact le_antisymm (not_lt.mp fun hgt ↦ (lt_irrefl (π₂ x)) (h ▸ (hlt y x).mp hgt))
        (not_lt.mp fun hgt ↦ (lt_irrefl (π₂ x)) (h ▸ (hlt x y).mp hgt))
  let e₁ : Quotient (Setoid.ker π₁) ≃ ℕ := Setoid.quotientKerEquivOfSurjective π₁ hsurj₁
  let e₂ : Quotient (Setoid.ker π₂) ≃ ℕ := Setoid.quotientKerEquivOfSurjective π₂ hsurj₂
  let eQ : Quotient (Setoid.ker π₁) ≃ Quotient (Setoid.ker π₂) :=
    Quotient.congrRight fun x y ↦ heq x y
  let e : ((· < ·) : ℕ → ℕ → Prop) ≃r ((· < ·) : ℕ → ℕ → Prop) := {
    toEquiv := e₁.symm.trans (eQ.trans e₂)
    map_rel_iff' := fun {a b} ↦ by
      obtain ⟨x, rfl⟩ := hsurj₁ a
      obtain ⟨y, rfl⟩ := hsurj₁ b
      have hx₁ : e₁.symm (π₁ x) = Quotient.mk (Setoid.ker π₁) x :=
        e₁.symm_apply_eq.mpr rfl
      have hy₁ : e₁.symm (π₁ y) = Quotient.mk (Setoid.ker π₁) y :=
        e₁.symm_apply_eq.mpr rfl
      change e₂ (eQ (e₁.symm (π₁ x))) < e₂ (eQ (e₁.symm (π₁ y))) ↔ π₁ x < π₁ y
      rw [hx₁, hy₁]
      exact (hlt x y).symm
  }
  have hid := nat_lt_relIso_eq_refl e
  ext x
  have hx : e (π₁ x) = π₁ x := congr_fun hid (π₁ x)
  have hx₁ : e₁.symm (π₁ x) = Quotient.mk (Setoid.ker π₁) x :=
    e₁.symm_apply_eq.mpr rfl
  have heval : e (π₁ x) = π₂ x := by
    change e₂ (eQ (e₁.symm (π₁ x))) = π₂ x
    rw [hx₁]
    rfl
  exact hx.symm.trans heval

section OrderInterpretsLevel

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The canonical surjective level map `Lev_R : M → ℕ` associated to an order `R` satisfying
`OrderInterprets L M R ℕ`. -/
@[expose]
noncomputable def OrderInterprets.levelMap {R : M → M → Prop}
    (hR : OrderInterprets L M R ℕ) : M → ℕ :=
  (orderInterprets_iff_exists_surjective.mp hR).2.2.choose

/-- Definitional unfolding of `OrderInterprets.levelMap`. -/
theorem OrderInterprets.levelMap_def {R : M → M → Prop} (hR : OrderInterprets L M R ℕ) :
    hR.levelMap = (orderInterprets_iff_exists_surjective.mp hR).2.2.choose := rfl

/-- `hR.levelMap` is surjective onto `ℕ`. -/
theorem OrderInterprets.surjective_levelMap {R : M → M → Prop} (hR : OrderInterprets L M R ℕ) :
    Function.Surjective hR.levelMap :=
  (orderInterprets_iff_exists_surjective.mp hR).2.2.choose_spec.1

@[simp, grind =]
theorem OrderInterprets.levelMap_lt_iff {R : M → M → Prop} (hR : OrderInterprets L M R ℕ)
    {x y : M} : hR.levelMap x < hR.levelMap y ↔ R x y :=
  ((orderInterprets_iff_exists_surjective.mp hR).2.2.choose_spec.2 x y).symm

@[simp, grind =]
theorem OrderInterprets.levelMap_le_iff {R : M → M → Prop} (hR : OrderInterprets L M R ℕ)
    {x y : M} : hR.levelMap x ≤ hR.levelMap y ↔ ¬ R y x := by
  rw [← not_lt, hR.levelMap_lt_iff]

@[simp, grind =]
theorem OrderInterprets.levelMap_eq_iff {R : M → M → Prop} (hR : OrderInterprets L M R ℕ)
    {x y : M} : hR.levelMap x = hR.levelMap y ↔ RelIncomp R x y := by
  rw [relIncomp_iff, ← hR.levelMap_lt_iff, ← hR.levelMap_lt_iff]
  omega

/-- Canonical uniqueness of `hR.levelMap`: any surjective `π : M → ℕ` satisfying
`∀ x y, R x y ↔ π x < π y` equals `hR.levelMap`. -/
theorem OrderInterprets.eq_levelMap_of_surjective {R : M → M → Prop}
    (hR : OrderInterprets L M R ℕ) {π : M → ℕ} (hsurj : Function.Surjective π)
    (hπ : ∀ x y : M, R x y ↔ π x < π y) : π = hR.levelMap :=
  eq_of_surjective_nat_lt_iff hsurj hR.surjective_levelMap hπ
    fun _ _ ↦ hR.levelMap_lt_iff.symm

/-- The `n`-th level `{x : M | hR.levelMap x = n}` of `M` with respect to `R`. -/
@[expose]
noncomputable def OrderInterprets.levelSet {R : M → M → Prop} (hR : OrderInterprets L M R ℕ)
    (n : ℕ) : Set M :=
  hR.levelMap ⁻¹' {n}

/-- Definitional unfolding of `OrderInterprets.levelSet`. -/
theorem OrderInterprets.levelSet_def {R : M → M → Prop} (hR : OrderInterprets L M R ℕ) (n : ℕ) :
    hR.levelSet n = hR.levelMap ⁻¹' {n} := rfl

@[simp, grind =]
theorem OrderInterprets.mem_levelSet_iff {R : M → M → Prop} (hR : OrderInterprets L M R ℕ)
    {n : ℕ} {x : M} : x ∈ hR.levelSet n ↔ hR.levelMap x = n := Iff.rfl

/-- Every level `hR.levelSet n` coincides with `incompSet R a` whenever `hR.levelMap a = n`. -/
theorem OrderInterprets.levelSet_eq_incompSet {R : M → M → Prop} (hR : OrderInterprets L M R ℕ)
    {n : ℕ} {a : M} (ha : hR.levelMap a = n) :
    hR.levelSet n = incompSet R a := by
  ext x
  rw [hR.mem_levelSet_iff, ← ha, hR.levelMap_eq_iff, mem_incompSet_iff]

/-- Every level `hR.levelSet n` is nonempty. -/
theorem OrderInterprets.nonempty_levelSet {R : M → M → Prop} (hR : OrderInterprets L M R ℕ)
    (n : ℕ) : (hR.levelSet n).Nonempty := by
  obtain ⟨a, ha⟩ := hR.surjective_levelMap n
  exact ⟨a, ha⟩

/-- Every level `hR.levelSet n` is `M`-definable in `L`. -/
theorem OrderInterprets.definable₁_levelSet {R : M → M → Prop} (hR : OrderInterprets L M R ℕ)
    (n : ℕ) : (Set.univ : Set M).Definable₁ L (hR.levelSet n) := by
  obtain ⟨a, ha⟩ := hR.surjective_levelMap n
  rw [hR.levelSet_eq_incompSet ha]
  exact hR.definableRel₂.incompSet (mem_univ a)

/-- When `(L, M)` is minimal, every level `hR.levelSet n` is finite. -/
theorem OrderInterprets.finite_levelSet {R : M → M → Prop} (hR : OrderInterprets L M R ℕ)
    (hmin : L.IsMinimal M) (n : ℕ) : (hR.levelSet n).Finite := by
  rcases hmin.2 (hR.levelSet n) (hR.definable₁_levelSet n) with hfin | hcfin
  · exact hfin
  · exfalso
    have hinf_compl : ((hR.levelSet n)ᶜ).Infinite := by
      choose s hs using hR.surjective_levelMap
      let g : ℕ → M := fun k ↦ s (n + 1 + k)
      have hginj : Function.Injective g := fun i j hij ↦ by
        have hval : n + 1 + i = n + 1 + j := by simpa [g, hs] using congr_arg hR.levelMap hij
        omega
      have hgsub : Set.range g ⊆ (hR.levelSet n)ᶜ := by
        rintro _ ⟨k, rfl⟩ hmem
        have hk : n + 1 + k = n := by simpa [g, hs] using hmem
        omega
      exact (Set.infinite_range_of_injective hginj).mono hgsub
    exact hinf_compl hcfin

end OrderInterpretsLevel

end LevelMap

end Papers.arxiv_2609_36313
