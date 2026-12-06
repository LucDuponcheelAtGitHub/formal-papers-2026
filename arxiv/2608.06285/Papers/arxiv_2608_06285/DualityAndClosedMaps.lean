module

public import Mathlib.CategoryTheory.Equivalence
public import Papers.arxiv_2608_06285.OpenMaps
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases

/-!
# Basic Closed Maps, the Dual b0-Space, and the Duality Principle

This module formalizes Section 10 of *Basic zero-dimensional spaces: a unifying framework for
continuity and openness* (`arXiv:2608.06285`, by João Areias and Jorge Picado, CC0 1.0).

## Main declarations

- `BasicContinuousMap.IsBasicClosed`, `BasicContinuousMap.isBasicClosed_def`,
  `BasicContinuousMap.isBasicClosed_iff`, `BasicContinuousMap.isBasicClosed_id`,
  `BasicContinuousMap.IsBasicClosed.comp`: basic closed maps between b0-spaces, identity, and
  composition.
- `isBasicClosed_ofClosureSystem_iff`, `isBasicClosed_ofTopologicalSpace_iff`: coincidence of basic
  closed maps with closed maps for $T_D$-closure spaces and $T_D$-topological spaces
  (Remark 10.1(1)).
- `B0Space.dual`, `B0Space.dual_opens`, `B0Space.dual_dual`, `B0Space.dual_closedElem`,
  `B0Space.dual_openOfClosed`, `B0Space.dual_basisElem`: the dual b0-space
  `S.dual = (S.Carrier, S.opens, S.Bd)` and its involutive identities.
- `BasicContinuousMap.dual`, `BasicContinuousMap.dual_id`, `BasicContinuousMap.dual_comp`,
  `BasicContinuousMap.dual_dual_heq`, `BasicContinuousMap.dual_basicImage`,
  `BasicContinuousMap.dual_basicPreimage`, `BasicContinuousMap.isBasicClosed_iff_dual_isBasicOpen`:
  the dual map `f.dual : S.dual → T.dual` (Lemma 10.2) and the duality between basic closed and
  basic open maps.
- `dualityFunctor`, `dualityFunctor_comp_self`, `dualityEquiv`: the self-inverse duality
  endofunctor and categorical equivalence on `B0ds`.
- `B0Space.finGenCloseds`, `B0Space.dual_finGenOpens`, `BasicContinuousMap.basicPreimage_closeds`,
  `BasicContinuousMap.basicPreimage_mem_finGenCloseds`, `BasicContinuousMap.finClosedPreimage`,
  `BasicContinuousMap.dual_finOpenPreimage`: finitely generated closed domains and the finite
  closed restriction `f.finClosedPreimage : T.finGenCloseds → S.finGenCloseds`.
- `isBasicClosed_iff_exists_leftAdjoint_finClosedPreimage`: Joyal–Tierney characterization of basic
  closed maps when `S.closeds` is closed under finite meets (Theorem 10.3).
- `duality_principle`, `duality_principle_map`, `duality_principle_isBasicClosed_iff`: the
  duality principle for `B0ds` (Proposition 10.4), together with
  `exists_basicContinuous_preimage_closeds_not_preimage_opens` witnessing Note 10.5 via the
  3-element chain locale.

## Source correspondence

- `Basic_Zero_Spaces.tex`:
  - Section 10:
    - Definition of basic closed map: `BasicContinuousMap.IsBasicClosed`,
      `BasicContinuousMap.isBasicClosed_def`, `BasicContinuousMap.isBasicClosed_iff`.
    - Remark 10.1(1): `isBasicClosed_ofClosureSystem_iff`,
      `isBasicClosed_ofTopologicalSpace_iff`.
    - Dual b0-space and Lemma 10.2: `B0Space.dual`, `BasicContinuousMap.dual`,
      `dualityFunctor`, `dualityEquiv`, `BasicContinuousMap.isBasicClosed_iff_dual_isBasicOpen`.
    - Finitely generated closed domains and finite closed restriction: `B0Space.finGenCloseds`,
      `BasicContinuousMap.finClosedPreimage`.
    - Theorem 10.3:
      `isBasicClosed_iff_exists_leftAdjoint_finClosedPreimage`.
    - Proposition 10.4 (Duality principle): `duality_principle`, `duality_principle_map`,
      `duality_principle_isBasicClosed_iff`.
    - Note 10.5:
      `exists_basicContinuous_preimage_closeds_not_preimage_opens`.

## Formalization Notes

- **Remark 10.1(1) (`Basic_Zero_Spaces.tex:1141-1144`)**: Because `B0Space.ofClosureSystem` relies
  on Proposition 3.6 (`Basic_Zero_Spaces.tex:536-540`), the domain closure space in
  `isBasicClosed_ofClosureSystem_iff` carries the groundedness hypothesis `(h₁ : ∅ ∈ 𝒞₁)`
  (strictly needed for `B0Space.ofClosureSystem 𝒞₁ h₁`; see
  `exists_closureSystem_not_b0Space_of_not_empty_mem`). On the $T_D$ codomain `𝒞₂`, groundedness
  `∅ ∈ 𝒞₂` holds automatically by `IsTDClosureSystem.empty_mem`.
-/

public section

namespace Papers.arxiv_2608_06285

universe u v w

open Set Order CategoryTheory

/-! ### Definition of basic closed maps -/

section BasicClosedDef

/-- A basic continuous map `f : BasicContinuousMap S T` is a *basic closed map* if for every
closed domain `B : S.closeds`, the basic image `(f.basicImage (S.closedElem B) : Set T)` belongs
to `T.closeds`. -/
@[expose] def BasicContinuousMap.IsBasicClosed {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) : Prop :=
  ∀ B : S.closeds, (f.basicImage (S.closedElem B) : Set T) ∈ T.closeds

/-- Unfolding formula for `BasicContinuousMap.IsBasicClosed`. -/
theorem BasicContinuousMap.isBasicClosed_def {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) :
    f.IsBasicClosed = ∀ B : S.closeds, (f.basicImage (S.closedElem B) : Set T) ∈ T.closeds := rfl

@[simp, grind =]
theorem BasicContinuousMap.isBasicClosed_iff {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) :
    f.IsBasicClosed ↔ ∀ B : S.closeds, (f.basicImage (S.closedElem B) : Set T) ∈ T.closeds :=
  Iff.rfl

/-- The identity basic continuous map is a basic closed map. -/
theorem BasicContinuousMap.isBasicClosed_id (S : B0Space.{u}) :
    (BasicContinuousMap.id S).IsBasicClosed := by
  intro B
  have himg : (BasicContinuousMap.id S).basicImage (S.closedElem B) = S.closedElem B := by
    apply le_antisymm
    · rw [BasicContinuousMap.basicImage_le_iff_image_subset]; simp
    · have h1 := (BasicContinuousMap.id S).image_subset_basicImage (S.closedElem B)
      rw [BasicContinuousMap.coe_id, Set.image_id] at h1
      exact h1
  rw [himg]
  exact B.2

/-- The composition of two basic closed maps is a basic closed map. -/
theorem BasicContinuousMap.IsBasicClosed.comp {S₁ : B0Space.{u}} {S₂ : B0Space.{v}}
    {S₃ : B0Space.{w}} {g : BasicContinuousMap S₂ S₃} {f : BasicContinuousMap S₁ S₂}
    (hg : g.IsBasicClosed) (hf : f.IsBasicClosed) :
    (g.comp f).IsBasicClosed := by
  intro B
  let C : S₂.closeds := ⟨(f.basicImage (S₁.closedElem B) : Set S₂), hf B⟩
  have hcomp : (g.comp f).basicImage (S₁.closedElem B) = g.basicImage (S₂.closedElem C) := by
    apply le_antisymm
    · rw [BasicContinuousMap.basicImage_le_iff_image_subset, BasicContinuousMap.coe_comp,
        Set.image_comp]
      exact (Set.image_mono (f.image_subset_basicImage (S₁.closedElem B))).trans
        (g.image_subset_basicImage (S₂.closedElem C))
    · let K := (g.comp f).basicImage (S₁.closedElem B)
      rcases S₃.basis_generates' K with ⟨ι, n, E, F, hK⟩
      change g.basicImage (S₂.closedElem C) ≤ K
      rw [hK]
      refine le_iInf fun i ↦ ?_
      rw [g.basicImage_le_iff_image_subset, g.image_subset_iSup_basisElem_iff]
      change f.basicImage (S₁.closedElem B) ≤ ⨆ j : Fin (n i),
        S₂.basisElem (g.closedPreimage (E i j)) (g.closedPreimage (F i j))
      rw [f.basicImage_le_iff_image_subset, f.image_subset_iSup_basisElem_iff]
      change (S₁.closedElem B : Set S₁) ⊆ ((⨆ j : Fin (n i),
        S₁.basisElem ((g.comp f).closedPreimage (E i j))
          ((g.comp f).closedPreimage (F i j)) : S₁.Bd) : Set S₁)
      rw [← (g.comp f).image_subset_iSup_basisElem_iff, ← (g.comp f).basicImage_le_iff_image_subset]
      have hKi : K ≤ ⨆ j : Fin (n i), S₃.basisElem (E i j) (F i j) := by
        rw [hK]
        exact iInf_le _ i
      exact hKi
  rw [hcomp]
  exact hg C

end BasicClosedDef

/-! ### Remark 10.1(1): $T_D$-closure spaces and $T_D$-topological spaces -/

section TDClosedMaps

/-- **Remark 10.1(1) (closure spaces)**: Between grounded closure spaces where the codomain is
$T_D$, a basic continuous map is basic closed if and only if it maps closed sets (`B ∈ 𝒞₁`) to
closed sets (`f '' B ∈ 𝒞₂`). -/
theorem isBasicClosed_ofClosureSystem_iff {X : Type u} {Y : Type v}
    (𝒞₁ : Order.ClosureSystem X) (h₁ : ∅ ∈ 𝒞₁)
    (𝒞₂ : Order.ClosureSystem Y) (h₂ : ∅ ∈ 𝒞₂) (hTD : IsTDClosureSystem 𝒞₂)
    (f : BasicContinuousMap (B0Space.ofClosureSystem 𝒞₁ h₁) (B0Space.ofClosureSystem 𝒞₂ h₂)) :
    f.IsBasicClosed ↔ ∀ B ∈ 𝒞₁, f '' B ∈ 𝒞₂ := by
  simp only [BasicContinuousMap.isBasicClosed_iff,
    basicImage_eq_image_of_isTDClosureSystem 𝒞₂ h₂ hTD, B0Space.coe_closedElem]
  exact ⟨fun h B hB ↦ h ⟨B, hB⟩, fun h B ↦ h B.1 B.2⟩

/-- **Remark 10.1(1) (topological spaces)**: For topological spaces where the codomain is $T_D$,
a basic continuous map between their closure-space b0-spaces is basic closed if and only if it is
a closed map (`IsClosedMap f`). -/
theorem isBasicClosed_ofTopologicalSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (hY : IsTDTopologicalSpace Y)
    (f : BasicContinuousMap
      (B0Space.ofClosureSystem (closedClosureSystem X) isClosed_empty)
      (B0Space.ofClosureSystem (closedClosureSystem Y) isClosed_empty)) :
    f.IsBasicClosed ↔ IsClosedMap f := by
  rw [isBasicClosed_ofClosureSystem_iff (closedClosureSystem X) isClosed_empty
    (closedClosureSystem Y) isClosed_empty
    ((isTDTopologicalSpace_iff_isTDClosureSystem Y).mp hY) f]
  rfl

end TDClosedMaps

/-! ### The dual b0-space and dual basic continuous map (Lemma 10.2) -/

section DualB0Space

namespace B0Space

/-- Every basic domain `M : S.Bd` of a b0-space `S` is generated from `S.opens` via
`U ⊔ ¬V` in the sense required by `B0Space.basis_generates`. -/
private lemma dual_basis_generates_aux (S : B0Space.{u}) (M : S.Bd) :
    M.1 ∈ Order.ClosureSystem.sInfClosure
      {W : Set S.Carrier | ∃ (n : ℕ) (U V : Fin n → S.opens),
        W = ((⨆ i : Fin n, ((⟨(U i).1, S.opens_subset (U i).2⟩ : S.Bd) ⊔
          (⟨(Classical.choose (V i).2).1, S.closeds_subset (Classical.choose (V i).2).2⟩ :
            S.Bd))) : S.Bd).1} := by
  classical
  rcases S.basis_generates M with ⟨𝒴, h𝒴, hInter⟩
  refine ⟨𝒴, fun W hW ↦ ?_, hInter⟩
  rcases h𝒴 hW with ⟨n, C, D, hW_eq⟩
  let U : Fin n → S.opens := fun i ↦ ⟨(S.openOfClosed (D i) : Set S), ⟨D i, rfl⟩⟩
  let V : Fin n → S.opens := fun i ↦ ⟨(S.openOfClosed (C i) : Set S), ⟨C i, rfl⟩⟩
  refine ⟨n, U, V, ?_⟩
  rw [hW_eq]
  congr 1
  refine iSup_congr fun i ↦ ?_
  have hVi_compl : IsCompl (⟨(V i).1, S.opens_subset (V i).2⟩ : S.Bd)
      (S.closedElem (C i)) := (S.isCompl_openOfClosed (C i)).symm
  have hchosen_compl : IsCompl (⟨(V i).1, S.opens_subset (V i).2⟩ : S.Bd)
      (⟨(Classical.choose (V i).2).1, S.closeds_subset (Classical.choose (V i).2).2⟩ : S.Bd) := by
    have hV_spec : (S.openOfClosed (Classical.choose (V i).2) : Set S) = (V i).1 :=
      Classical.choose_spec (V i).2
    have hV_eq : S.openOfClosed (Classical.choose (V i).2) =
        (⟨(V i).1, S.opens_subset (V i).2⟩ : S.Bd) := Subtype.ext hV_spec
    have hc := (S.isCompl_openOfClosed (Classical.choose (V i).2)).symm
    rw [hV_eq] at hc
    exact hc
  have hC_eq : S.closedElem (C i) =
      (⟨(Classical.choose (V i).2).1, S.closeds_subset (Classical.choose (V i).2).2⟩ : S.Bd) :=
    B0Space.isCompl_unique_of_inf_sup S.inf_sup_left hVi_compl hchosen_compl
  have hD_eq : (⟨(U i).1, S.opens_subset (U i).2⟩ : S.Bd) = S.openOfClosed (D i) := rfl
  have hDi_eq : (S.exists_isCompl_closed (D i)).choose = S.openOfClosed (D i) := rfl
  rw [← hC_eq, hD_eq, hDi_eq, sup_comm]
  rfl

/-- The *dual b0-space* `S.dual = (S.Carrier, S.opens, S.Bd)` whose closed domains are precisely
the open domains of `S`. -/
@[expose] noncomputable def dual (S : B0Space.{u}) : B0Space.{u} where
  Carrier := S.Carrier
  closeds := S.opens
  basicDomains := S.Bd
  closeds_subset := S.opens_subset
  inf_sup_left := S.inf_sup_left
  exists_isCompl_closed U :=
    ⟨S.closedElem (Classical.choose U.2), by
      have hU : (⟨U.1, S.opens_subset U.2⟩ : S.Bd) = S.openOfClosed (Classical.choose U.2) :=
        Subtype.ext (Classical.choose_spec U.2).symm
      rw [hU]
      exact (S.isCompl_openOfClosed (Classical.choose U.2)).symm⟩
  basis_generates M := by
    rcases S.dual_basis_generates_aux M with ⟨𝒴, h𝒴, hInter⟩
    refine ⟨𝒴, fun W hW ↦ ?_, hInter⟩
    rcases h𝒴 hW with ⟨n, U, V, hW_eq⟩
    refine ⟨n, U, V, ?_⟩
    rw [hW_eq]
    congr 1
    refine iSup_congr fun i ↦ ?_
    congr 1
    have hV_spec : (S.openOfClosed (Classical.choose (V i).2) : Set S) = (V i).1 :=
      Classical.choose_spec (V i).2
    have hcompl1 : IsCompl (⟨(V i).1, S.opens_subset (V i).2⟩ : S.Bd)
        (S.closedElem (Classical.choose (V i).2)) := by
      have hV_eq : S.openOfClosed (Classical.choose (V i).2) =
          (⟨(V i).1, S.opens_subset (V i).2⟩ : S.Bd) := Subtype.ext hV_spec
      have hc := (S.isCompl_openOfClosed (Classical.choose (V i).2)).symm
      rw [hV_eq] at hc
      exact hc
    have hcompl2 : IsCompl (⟨(V i).1, S.opens_subset (V i).2⟩ : S.Bd)
        (Exists.choose (p := fun O : S.Bd ↦
          IsCompl (⟨(V i).1, S.opens_subset (V i).2⟩ : S.Bd) O)
          ⟨S.closedElem (Classical.choose (V i).2), hcompl1⟩) :=
      Exists.choose_spec _
    have huniq := B0Space.isCompl_unique_of_inf_sup S.inf_sup_left hcompl1 hcompl2
    exact Subtype.ext (congrArg Subtype.val huniq)

/-- The underlying carrier of `S.dual` is `S.Carrier`. -/
theorem dual_carrier (S : B0Space.{u}) : S.dual.Carrier = S.Carrier := rfl

@[simp]
theorem dual_bd (S : B0Space.{u}) : S.dual.Bd = S.Bd := rfl

@[simp]
theorem dual_closeds (S : B0Space.{u}) : S.dual.closeds = S.opens := rfl

/-- The open complement of `U : S.dual.closeds` (`= S.opens`) in `S.dual` is the closed domain
`C` of `S` with `U = ¬C`. -/
theorem dual_openOfClosed_of_eq (S : B0Space.{u}) {C : S.closeds} {U : S.dual.closeds}
    (hU : U.1 = (S.openOfClosed C : Set S)) :
    (S.dual.openOfClosed U : S.Bd) = S.closedElem C := by
  have hcompl : IsCompl (S.dual.closedElem U : S.dual.Bd) (S.closedElem C : S.dual.Bd) := by
    have hU' : (S.dual.closedElem U : S.dual.Bd) = S.openOfClosed C := Subtype.ext hU
    rw [hU']
    exact (S.isCompl_openOfClosed C).symm
  exact S.dual.openOfClosed_eq_of_isCompl hcompl

/-- In `S.dual`, the open complement of the open domain `¬C` is `C`. -/
@[simp]
theorem dual_openOfClosed_openOfClosed (S : B0Space.{u}) (C : S.closeds) :
    (S.dual.openOfClosed (⟨(S.openOfClosed C : Set S), ⟨C, rfl⟩⟩ : S.dual.closeds) : S.Bd) =
      S.closedElem C :=
  S.dual_openOfClosed_of_eq rfl

/-- In `S.dual`, the closed element associated to `¬C` is `S.openOfClosed C`. -/
@[simp]
theorem dual_closedElem_openOfClosed (S : B0Space.{u}) (C : S.closeds) :
    (S.dual.closedElem (⟨(S.openOfClosed C : Set S), ⟨C, rfl⟩⟩ : S.dual.closeds) : S.Bd) =
      S.openOfClosed C :=
  rfl

/-- The open domains of the dual space `S.dual` are precisely the closed domains of `S`. -/
@[simp]
theorem dual_opens (S : B0Space.{u}) : (S.dual.opens : Set (Set S)) = S.closeds := by
  ext A
  simp only [B0Space.mem_opens_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hUA⟩
    rcases U.2 with ⟨C, hCU⟩
    have h1 : (S.dual.openOfClosed U : S.Bd) = S.closedElem C :=
      S.dual_openOfClosed_of_eq hCU.symm
    have h2 : A = C.1 := by
      rw [← hUA]
      exact congrArg Subtype.val h1
    rw [h2]
    exact C.2
  · intro hA
    let C : S.closeds := ⟨A, hA⟩
    refine ⟨(⟨(S.openOfClosed C : Set S), ⟨C, rfl⟩⟩ : S.dual.closeds), ?_⟩
    exact congrArg Subtype.val (S.dual_openOfClosed_openOfClosed C)

/-- Taking the dual b0-space twice is involutive: `S.dual.dual = S`. -/
@[simp]
theorem dual_dual (S : B0Space.{u}) : S.dual.dual = S := by
  have hcl : (S.dual.dual.closeds : Set (Set S)) = S.closeds := S.dual_opens
  cases S with
  | mk X cl bd hsub hdist hex hgen =>
    change B0Space.mk X _ bd _ _ _ _ = B0Space.mk X cl bd hsub hdist hex hgen
    congr 1

/-- Basic elements `U ⊔ ¬V` in `S.dual` correspond to `D ⊔ ¬C` in `S` when `U = ¬C` and
`V = ¬D`. -/
theorem dual_basisElem (S : B0Space.{u}) (C D : S.closeds) :
    (S.dual.basisElem
      (⟨(S.openOfClosed C : Set S), ⟨C, rfl⟩⟩ : S.dual.closeds)
      (⟨(S.openOfClosed D : Set S), ⟨D, rfl⟩⟩ : S.dual.closeds) : S.Bd) = S.basisElem D C := by
  rw [B0Space.basisElem_def, B0Space.basisElem_def]
  change (S.dual.closedElem (⟨(S.openOfClosed C : Set S), ⟨C, rfl⟩⟩ : S.dual.closeds) : S.Bd) ⊔
      (S.dual.openOfClosed (⟨(S.openOfClosed D : Set S), ⟨D, rfl⟩⟩ : S.dual.closeds) : S.Bd) =
    S.closedElem D ⊔ S.openOfClosed C
  rw [S.dual_closedElem_openOfClosed C, S.dual_openOfClosed_openOfClosed D, sup_comm]
  rfl

/-- View `C : S.closeds` as an open domain of `S.dual`. -/
@[expose] def toDualOpen {S : B0Space.{u}} (C : S.closeds) : S.dual.opens :=
  ⟨C.1, (S.dual_opens.symm ▸ C.2 : C.1 ∈ S.dual.opens)⟩

/-- View `U : S.dual.opens` as a closed domain of `S`. -/
@[expose] def ofDualOpen {S : B0Space.{u}} (U : S.dual.opens) : S.closeds :=
  ⟨U.1, (S.dual_opens ▸ U.2 : U.1 ∈ S.closeds)⟩

@[simp]
theorem openElem_toDualOpen {S : B0Space.{u}} (C : S.closeds) :
    (S.dual.openElem (toDualOpen C) : S.Bd) = S.closedElem C := rfl

@[simp]
theorem closedElem_ofDualOpen {S : B0Space.{u}} (U : S.dual.opens) :
    S.closedElem (ofDualOpen U) = (S.dual.openElem U : S.Bd) := rfl

end B0Space

namespace BasicContinuousMap

section DualMap

variable {S : B0Space.{u}} {T : B0Space.{v}}

/-- **Lemma 10.2**: Every basic continuous map `f : BasicContinuousMap S T` induces a dual basic
continuous map `f.dual : BasicContinuousMap S.dual T.dual` with the same underlying function
`⇑f` and basic preimage `f.basicPreimage`. -/
@[expose] noncomputable def dual (f : BasicContinuousMap S T) :
    BasicContinuousMap S.dual T.dual where
  toFun := f
  closedPreimage U := ⟨(f.basicPreimage (T.dual.closedElem U : T.Bd) : Set S), by
    rcases U.2 with ⟨C, hCU⟩
    have hU : (T.dual.closedElem U : T.Bd) = T.openOfClosed C := Subtype.ext hCU.symm
    change (f.basicPreimage (T.dual.closedElem U : T.Bd) : Set S) ∈ S.opens
    rw [hU, f.basicPreimage_openOfClosed C]
    exact ⟨f.closedPreimage C, rfl⟩⟩
  preimage_zeroDom' := f.preimage_zeroDom
  image_subset_iff_subset_closedPreimage' U V := by
    change (f '' U.1 ⊆ V.1) ↔
      (U.1 ⊆ (f.basicPreimage (T.dual.closedElem V : T.Bd) : Set S))
    exact (f.le_basicPreimage_iff_image_subset (S.dual.closedElem U : S.Bd)
      (T.dual.closedElem V : T.Bd)).symm
  openOfClosed_closedPreimage_le_preimage' U := by
    rcases U.2 with ⟨C, hCU⟩
    have hU_closed : (T.dual.closedElem U : T.Bd) = T.openOfClosed C := Subtype.ext hCU.symm
    have hpre_eq : (⟨(f.basicPreimage (T.dual.closedElem U : T.Bd) : Set S), by
        rw [hU_closed, f.basicPreimage_openOfClosed C]
        exact ⟨f.closedPreimage C, rfl⟩⟩ : S.dual.closeds) =
        ⟨(S.openOfClosed (f.closedPreimage C) : Set S), ⟨f.closedPreimage C, rfl⟩⟩ := by
      apply Subtype.ext
      change (f.basicPreimage (T.dual.closedElem U : T.Bd) : Set S) =
        (S.openOfClosed (f.closedPreimage C) : Set S)
      rw [hU_closed, f.basicPreimage_openOfClosed C]
    have hL : (S.dual.openOfClosed
        ⟨(S.openOfClosed (f.closedPreimage C) : Set S), ⟨f.closedPreimage C, rfl⟩⟩ : S.Bd) =
        S.closedElem (f.closedPreimage C) := S.dual_openOfClosed_openOfClosed _
    have hR : (T.dual.openOfClosed U : T.Bd) = T.closedElem C :=
      T.dual_openOfClosed_of_eq hCU.symm
    have hpre_set : (S.dual.openOfClosed
        ⟨(f.basicPreimage (T.dual.closedElem U : T.Bd) : Set S), by
          rw [hU_closed, f.basicPreimage_openOfClosed C]
          exact ⟨f.closedPreimage C, rfl⟩⟩ : S.Bd) =
        S.closedElem (f.closedPreimage C) := by
      have h1 : (S.dual.openOfClosed
          ⟨(f.basicPreimage (T.dual.closedElem U : T.Bd) : Set S), by
            rw [hU_closed, f.basicPreimage_openOfClosed C]
            exact ⟨f.closedPreimage C, rfl⟩⟩ : S.dual.Bd) =
          S.dual.openOfClosed
            ⟨(S.openOfClosed (f.closedPreimage C) : Set S), ⟨f.closedPreimage C, rfl⟩⟩ :=
        congrArg S.dual.openOfClosed hpre_eq
      exact h1.trans hL
    have hpre_val : Subtype.val (S.dual.openOfClosed
        ⟨(f.basicPreimage (T.dual.closedElem U : T.Bd) : Set S), by
          rw [hU_closed, f.basicPreimage_openOfClosed C]
          exact ⟨f.closedPreimage C, rfl⟩⟩) =
        (S.closedElem (f.closedPreimage C) : Set S) :=
      congrArg Subtype.val hpre_set
    have hR_val : Subtype.val (T.dual.openOfClosed U) = (T.closedElem C : Set T) :=
      congrArg Subtype.val hR
    change Subtype.val (S.dual.openOfClosed _) ⊆ f ⁻¹' Subtype.val (T.dual.openOfClosed U)
    rw [hpre_val, hR_val]
    exact f.closedPreimage_subset_preimage C
  iSup_basisElem_closedPreimage_le_preimage' n U V := by
    let fPre : T.dual.closeds → S.dual.closeds := fun W ↦
      ⟨(f.basicPreimage (T.dual.closedElem W : T.Bd) : Set S), by
        rcases W.2 with ⟨C, hCW⟩
        have hW : (T.dual.closedElem W : T.Bd) = T.openOfClosed C := Subtype.ext hCW.symm
        change (f.basicPreimage (T.dual.closedElem W : T.Bd) : Set S) ∈ S.opens
        rw [hW, f.basicPreimage_openOfClosed C]
        exact ⟨f.closedPreimage C, rfl⟩⟩
    have hfPre_elem : ∀ W : T.dual.closeds,
        (S.dual.closedElem (fPre W) : S.Bd) = f.basicPreimage (T.dual.closedElem W : T.Bd) :=
      fun _ ↦ rfl
    have hfPre_open : ∀ W : T.dual.closeds,
        (S.dual.openOfClosed (fPre W) : S.Bd) = f.basicPreimage (T.dual.openOfClosed W : T.Bd) :=
      fun W ↦ by
        have hcompl : IsCompl (f.basicPreimage (T.dual.closedElem W : T.Bd))
            (f.basicPreimage (T.dual.openOfClosed W : T.Bd)) :=
          f.basicPreimage_map_isCompl (T.dual.isCompl_openOfClosed W)
        rw [← hfPre_elem W] at hcompl
        exact S.dual.openOfClosed_eq_of_isCompl hcompl
    refine Set.image_subset_iff.mp ((f.le_basicPreimage_iff_image_subset _ _).mp ?_)
    refine iSup_le fun i ↦ ?_
    change (S.dual.basisElem (fPre (U i)) (fPre (V i)) : S.Bd) ≤
      f.basicPreimage (⨆ j : Fin n, (T.dual.basisElem (U j) (V j) : T.Bd))
    rw [B0Space.basisElem_def, hfPre_elem (U i), hfPre_open (V i)]
    refine sup_le ?_ ?_
    · exact f.basicPreimage_mono
        (le_sup_left.trans (le_iSup (fun j ↦ (T.dual.basisElem (U j) (V j) : T.Bd)) i))
    · exact f.basicPreimage_mono
        (le_sup_right.trans (le_iSup (fun j ↦ (T.dual.basisElem (U j) (V j) : T.Bd)) i))

@[simp]
theorem coe_dual (f : BasicContinuousMap S T) : (⇑f.dual : S → T) = ⇑f := rfl

@[simp]
theorem dual_apply (f : BasicContinuousMap S T) (x : S) : f.dual x = f x := rfl

/-- The basic image under `f.dual` coincides with the basic image under `f`. -/
@[simp]
theorem dual_basicImage (f : BasicContinuousMap S T) (M : S.Bd) :
    (f.dual.basicImage M : T.Bd) = f.basicImage M := rfl

/-- The basic preimage under `f.dual` coincides with the basic preimage under `f`. -/
@[simp]
theorem dual_basicPreimage (f : BasicContinuousMap S T) (K : T.Bd) :
    (f.dual.basicPreimage K : S.Bd) = f.basicPreimage K := by
  apply le_antisymm
  · change (f.dual.basicPreimage K : S.Bd) ≤ f.basicPreimage K
    exact (f.le_basicPreimage_iff_image_subset (f.dual.basicPreimage K : S.Bd) K).mpr
      (Set.image_subset_iff.mpr (f.dual.basicPreimage_le_preimage K))
  · change (f.basicPreimage K : S.dual.Bd) ≤ f.dual.basicPreimage K
    exact (f.dual.le_basicPreimage_iff_image_subset (f.basicPreimage K : S.dual.Bd) K).mpr
      ((f.le_basicPreimage_iff_image_subset (f.basicPreimage K) K).mp le_rfl)

/-- `dual` preserves identity morphisms. -/
@[simp]
theorem dual_id (S : B0Space.{u}) :
    (BasicContinuousMap.id S).dual = BasicContinuousMap.id S.dual :=
  DFunLike.coe_injective (funext fun (_ : S.Carrier) ↦ rfl)

/-- `dual` is functorial on composition. -/
@[simp]
theorem dual_comp {S₁ : B0Space.{u}} {S₂ : B0Space.{v}} {S₃ : B0Space.{w}}
    (g : BasicContinuousMap S₂ S₃) (f : BasicContinuousMap S₁ S₂) :
    (g.comp f).dual = g.dual.comp f.dual :=
  DFunLike.coe_injective
    (show ((g.comp f).dual : S₁ → S₃) = (g.dual.comp f.dual : S₁ → S₃) from rfl)

/-- Taking the dual map twice recovers `f` (under the canonical identity `S.dual.dual = S`). -/
theorem dual_dual_heq (f : BasicContinuousMap S T) : HEq f.dual.dual f := by
  have hS : S.dual.dual = S := S.dual_dual
  have hT : T.dual.dual = T := T.dual_dual
  have heq :
      ∀ {S' : B0Space.{u}} {T' : B0Space.{v}}
        (hS' : S' = S) (hT' : T' = T)
        (g : BasicContinuousMap S' T'),
        (∀ x : S', HEq (g x) (f (cast (congrArg B0Space.Carrier hS') x))) →
          HEq g f := by
    intro S' T' hS' hT' g hg
    cases hS'
    cases hT'
    refine heq_of_eq (DFunLike.coe_injective (funext fun x ↦ eq_of_heq (hg x)))
  exact heq hS hT f.dual.dual fun x ↦ by
    have hx : (f.dual.dual x : T) = f (x : S) := rfl
    exact heq_of_eq hx

/-- For any `f : BasicContinuousMap S T`, `f` is basic closed if and only if `f.dual` is basic
open. -/
theorem isBasicClosed_iff_dual_isBasicOpen (f : BasicContinuousMap S T) :
    f.IsBasicClosed ↔ f.dual.IsBasicOpen := by
  simp only [BasicContinuousMap.isBasicClosed_iff, BasicContinuousMap.isBasicOpen_iff,
    B0Space.dual_opens]
  refine ⟨fun h U ↦ h (B0Space.ofDualOpen U), fun h B ↦ h (B0Space.toDualOpen B)⟩

/-- Dual statement: `f` is basic open if and only if `f.dual` is basic closed. -/
theorem isBasicOpen_iff_dual_isBasicClosed (f : BasicContinuousMap S T) :
    f.IsBasicOpen ↔ f.dual.IsBasicClosed := by
  simp only [BasicContinuousMap.isBasicOpen_iff, BasicContinuousMap.isBasicClosed_iff,
    B0Space.dual_closeds]
  exact Iff.rfl

end DualMap

end BasicContinuousMap

end DualB0Space

/-! ### The self-inverse duality functor and equivalence on `B0ds` -/

section DualityFunctor

/-- The self-inverse duality endofunctor `𝒟 : B0ds ⥤ B0ds` sending `S ↦ S.dual` and
`f ↦ f.dual`. -/
@[expose] noncomputable def dualityFunctor : B0ds.{u} ⥤ B0ds.{u} where
  obj S := S.dual
  map f := f.dual
  map_id S := BasicContinuousMap.dual_id S
  map_comp f g := BasicContinuousMap.dual_comp g f

@[simp]
theorem dualityFunctor_obj (S : B0ds.{u}) : dualityFunctor.obj S = S.dual := rfl

@[simp]
theorem dualityFunctor_map {S T : B0ds.{u}} (f : S ⟶ T) : dualityFunctor.map f = f.dual := rfl

/-- `dualityFunctor` is strictly self-inverse: `dualityFunctor ⋙ dualityFunctor = 𝟭 B0ds`. -/
theorem dualityFunctor_comp_self : dualityFunctor.{u} ⋙ dualityFunctor.{u} = 𝟭 B0ds.{u} := by
  refine CategoryTheory.Functor.hext (fun S ↦ S.dual_dual) (fun S T f ↦ ?_)
  exact f.dual_dual_heq

/-- Canonical isomorphism `S.dual.dual ≅ S` in `B0ds`. -/
noncomputable def dualDualIso (S : B0ds.{u}) : S.dual.dual ≅ S :=
  eqToIso S.dual_dual

/-- Self-inverse categorical equivalence `B0ds ≌ B0ds` induced by `dualityFunctor`. -/
noncomputable def dualityEquiv : B0ds.{u} ≌ B0ds.{u} where
  functor := dualityFunctor
  inverse := dualityFunctor
  unitIso := NatIso.ofComponents (fun S ↦ (dualDualIso S).symm)
    (fun {S T} (f : BasicContinuousMap S T) ↦ by
    have hS : S.dual.dual = S := S.dual_dual
    have hT : T.dual.dual = T := T.dual_dual
    have hnat :
        ∀ {S' T' : B0ds.{u}} (hS' : S' = S) (hT' : T' = T)
          (g : BasicContinuousMap S' T')
          (hfg : ∀ x : S', HEq (g x) (f (cast (congrArg B0Space.Carrier hS') x))),
          ((f : S ⟶ T) ≫ (eqToIso hT').symm.hom : S ⟶ T') =
            ((eqToIso hS').symm.hom ≫ g : S ⟶ T') := by
      intro S' T' hS' hT' g hfg
      cases hS'
      cases hT'
      simp only [eqToIso_refl, Iso.symm_hom, Iso.refl_inv, Category.comp_id, Category.id_comp]
      exact (DFunLike.coe_injective (funext fun x ↦ (eq_of_heq (hfg x)).symm) : f = g)
    exact hnat hS hT f.dual.dual (fun _ ↦ HEq.rfl))
  counitIso := NatIso.ofComponents dualDualIso (fun {S T} (f : BasicContinuousMap S T) ↦ by
    have hS : S.dual.dual = S := S.dual_dual
    have hT : T.dual.dual = T := T.dual_dual
    have hnat :
        ∀ {S' T' : B0ds.{u}} (hS' : S' = S) (hT' : T' = T)
          (g : BasicContinuousMap S' T')
          (hfg : ∀ x : S', HEq (g x) (f (cast (congrArg B0Space.Carrier hS') x))),
          ((g : S' ⟶ T') ≫ (eqToIso hT').hom : S' ⟶ T) =
            ((eqToIso hS').hom ≫ (f : S ⟶ T) : S' ⟶ T) := by
      intro S' T' hS' hT' g hfg
      cases hS'
      cases hT'
      simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]
      exact (DFunLike.coe_injective (funext fun x ↦ eq_of_heq (hfg x)) : g = f)
    exact hnat hS hT f.dual.dual (fun _ ↦ HEq.rfl))
  functor_unitIso_comp S := by
    have hcomp :
        ∀ {S' : B0ds.{u}} (h₁ : S' = S) (h₂ : S'.dual = S.dual),
          dualityFunctor.map (eqToIso h₁).symm.hom ≫ (eqToIso h₂).hom = 𝟙 S.dual := by
      intro S' h₁ h₂
      cases h₁
      rw [Subsingleton.elim h₂ rfl]
      change dualityFunctor.map (𝟙 S) ≫ 𝟙 (dualityFunctor.obj S) = 𝟙 (dualityFunctor.obj S)
      rw [Category.comp_id, CategoryTheory.Functor.map_id]
    exact hcomp S.dual_dual S.dual.dual_dual

end DualityFunctor

/-! ### Finitely generated closed domains and Theorem 10.3 -/

section FinGenCloseds

namespace B0Space

/-- The set `𝒞^𝔣(S)` of *finitely generated closed domains* of a b0-space `S`, formed as finite
joins of finite meets of closed domains in `S.Bd`. -/
@[expose] def finGenCloseds (S : B0Space.{u}) : Set S.Bd :=
  {M : S.Bd | ∃ (n : ℕ) (m : Fin n → ℕ) (C : ∀ i : Fin n, Fin (m i) → S.closeds),
    M = ⨆ i : Fin n, ⨅ j : Fin (m i), S.closedElem (C i j)}

/-- Unfolding formula for `B0Space.finGenCloseds`. -/
theorem finGenCloseds_def (S : B0Space.{u}) :
    S.finGenCloseds =
      {M : S.Bd | ∃ (n : ℕ) (m : Fin n → ℕ) (C : ∀ i : Fin n, Fin (m i) → S.closeds),
        M = ⨆ i : Fin n, ⨅ j : Fin (m i), S.closedElem (C i j)} := rfl

@[simp, grind =]
theorem mem_finGenCloseds_iff {S : B0Space.{u}} {M : S.Bd} :
    M ∈ S.finGenCloseds ↔ ∃ (n : ℕ) (m : Fin n → ℕ) (C : ∀ i : Fin n, Fin (m i) → S.closeds),
      M = ⨆ i : Fin n, ⨅ j : Fin (m i), S.closedElem (C i j) := Iff.rfl

/-- In `S.dual`, the finitely generated open domains coincide with `S.finGenCloseds`. -/
@[simp]
theorem dual_finGenOpens (S : B0Space.{u}) : (S.dual.finGenOpens : Set S.Bd) = S.finGenCloseds := by
  ext M
  simp only [B0Space.mem_finGenOpens_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, m, U, rfl⟩
    exact ⟨n, m, fun i j ↦ ofDualOpen (U i j), rfl⟩
  · rintro ⟨n, m, C, rfl⟩
    exact ⟨n, m, fun i j ↦ toDualOpen (C i j), rfl⟩

/-- `⊥` is a finitely generated closed domain. -/
theorem bot_mem_finGenCloseds (S : B0Space.{u}) : (⊥ : S.Bd) ∈ S.finGenCloseds := by
  rw [← S.dual_finGenOpens]
  exact S.dual.bot_mem_finGenOpens

/-- `⊤` is a finitely generated closed domain. -/
theorem top_mem_finGenCloseds (S : B0Space.{u}) : (⊤ : S.Bd) ∈ S.finGenCloseds := by
  rw [← S.dual_finGenOpens]
  exact S.dual.top_mem_finGenOpens

/-- Every closed domain `S.closedElem C` is a finitely generated closed domain. -/
theorem closedElem_mem_finGenCloseds (S : B0Space.{u}) (C : S.closeds) :
    S.closedElem C ∈ S.finGenCloseds :=
  ⟨1, fun _ ↦ 1, fun _ _ ↦ C, by simp⟩

/-- Any finite meet of closed domains belongs to `S.finGenCloseds`. -/
theorem iInf_closeds_mem_finGenCloseds (S : B0Space.{u}) (n : ℕ) (C : Fin n → S.closeds) :
    (⨅ i : Fin n, S.closedElem (C i)) ∈ S.finGenCloseds :=
  ⟨1, fun _ ↦ n, fun _ ↦ C, by simp⟩

/-- `S.finGenCloseds` is closed under binary joins `⊔`. -/
theorem sup_mem_finGenCloseds {S : B0Space.{u}} {M₁ M₂ : S.Bd}
    (h₁ : M₁ ∈ S.finGenCloseds) (h₂ : M₂ ∈ S.finGenCloseds) :
    M₁ ⊔ M₂ ∈ S.finGenCloseds := by
  rw [← S.dual_finGenOpens] at h₁ h₂ ⊢
  exact S.dual.sup_mem_finGenOpens h₁ h₂

/-- `S.finGenCloseds` is closed under binary meets `⊓`. -/
theorem inf_mem_finGenCloseds {S : B0Space.{u}} {M₁ M₂ : S.Bd}
    (h₁ : M₁ ∈ S.finGenCloseds) (h₂ : M₂ ∈ S.finGenCloseds) :
    M₁ ⊓ M₂ ∈ S.finGenCloseds := by
  rw [← S.dual_finGenOpens] at h₁ h₂ ⊢
  exact S.dual.inf_mem_finGenOpens h₁ h₂

/-- The bounded distributive lattice structure on `S.finGenCloseds` inherited from `S.Bd`. -/
instance instDistribLatticeFinGenCloseds (S : B0Space.{u}) : DistribLattice S.finGenCloseds where
  sup a b := ⟨a.1 ⊔ b.1, sup_mem_finGenCloseds a.2 b.2⟩
  le_sup_left a b := (le_sup_left : a.1 ≤ a.1 ⊔ b.1)
  le_sup_right a b := (le_sup_right : b.1 ≤ a.1 ⊔ b.1)
  sup_le a b c h₁ h₂ := (sup_le h₁ h₂ : a.1 ⊔ b.1 ≤ c.1)
  inf a b := ⟨a.1 ⊓ b.1, inf_mem_finGenCloseds a.2 b.2⟩
  inf_le_left a b := (inf_le_left : a.1 ⊓ b.1 ≤ a.1)
  inf_le_right a b := (inf_le_right : a.1 ⊓ b.1 ≤ b.1)
  le_inf a b c h₁ h₂ := (le_inf h₁ h₂ : a.1 ≤ b.1 ⊓ c.1)
  le_sup_inf x y z := le_sup_inf (x := x.1) (y := y.1) (z := z.1)

/-- The bounded order structure on `S.finGenCloseds` inherited from `S.Bd`. -/
instance instBoundedOrderFinGenCloseds (S : B0Space.{u}) : BoundedOrder S.finGenCloseds where
  top := ⟨⊤, top_mem_finGenCloseds S⟩
  le_top a := (le_top : a.1 ≤ ⊤)
  bot := ⟨⊥, bot_mem_finGenCloseds S⟩
  bot_le a := (bot_le : ⊥ ≤ a.1)

@[simp]
theorem coe_bot_finGenCloseds (S : B0Space.{u}) : ((⊥ : S.finGenCloseds) : S.Bd) = ⊥ := rfl

@[simp]
theorem coe_top_finGenCloseds (S : B0Space.{u}) : ((⊤ : S.finGenCloseds) : S.Bd) = ⊤ := rfl

@[simp]
theorem coe_sup_finGenCloseds (S : B0Space.{u}) (a b : S.finGenCloseds) :
    ((a ⊔ b : S.finGenCloseds) : S.Bd) = (a : S.Bd) ⊔ (b : S.Bd) := rfl

@[simp]
theorem coe_inf_finGenCloseds (S : B0Space.{u}) (a b : S.finGenCloseds) :
    ((a ⊓ b : S.finGenCloseds) : S.Bd) = (a : S.Bd) ⊓ (b : S.Bd) := rfl

/-- Canonical order isomorphism `S.dual.finGenOpens ≃o S.finGenCloseds`. -/
@[expose] noncomputable def dualFinGenOpensIso (S : B0Space.{u}) :
    S.dual.finGenOpens ≃o S.finGenCloseds where
  toFun M := ⟨M.1, (S.dual_finGenOpens ▸ M.2 : (M.1 : S.Bd) ∈ S.finGenCloseds)⟩
  invFun M := ⟨M.1, (S.dual_finGenOpens.symm ▸ M.2 : (M.1 : S.Bd) ∈ S.dual.finGenOpens)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem coe_dualFinGenOpensIso (S : B0Space.{u}) (M : S.dual.finGenOpens) :
    ((S.dualFinGenOpensIso M : S.finGenCloseds) : S.Bd) = (M : S.dual.Bd) := rfl

@[simp]
theorem coe_dualFinGenOpensIso_symm (S : B0Space.{u}) (M : S.finGenCloseds) :
    ((S.dualFinGenOpensIso.symm M : S.dual.finGenOpens) : S.dual.Bd) = (M : S.Bd) := rfl

end B0Space

namespace BasicContinuousMap

variable {S : B0Space.{u}} {T : B0Space.{v}}

/-- The basic preimage of any closed domain `C : T.closeds` is a closed domain of `S`. -/
theorem basicPreimage_closeds (f : BasicContinuousMap S T) (C : T.closeds) :
    (f.basicPreimage (T.closedElem C) : Set S) ∈ S.closeds := by
  rw [f.basicPreimage_closedElem C]
  exact (f.closedPreimage C).2

/-- `f.basicPreimage` maps finitely generated closed domains of `T` into `S.finGenCloseds`. -/
theorem basicPreimage_mem_finGenCloseds (f : BasicContinuousMap S T) {K : T.Bd}
    (hK : K ∈ T.finGenCloseds) : f.basicPreimage K ∈ S.finGenCloseds := by
  rw [← S.dual_finGenOpens]
  change f.basicPreimage K ∈ S.dual.finGenOpens
  rw [← f.dual_basicPreimage K]
  exact f.dual.basicPreimage_mem_finGenOpens (T.dual_finGenOpens.symm ▸ hK)

/-- The finite closed restriction `f_←^{𝔣𝔠} : T.finGenCloseds → S.finGenCloseds` of
`f.basicPreimage`. -/
@[expose] def finClosedPreimage (f : BasicContinuousMap S T)
    (C : T.finGenCloseds) : S.finGenCloseds :=
  ⟨f.basicPreimage C.1, f.basicPreimage_mem_finGenCloseds C.2⟩

/-- Unfolding formula for `BasicContinuousMap.finClosedPreimage`. -/
theorem finClosedPreimage_def (f : BasicContinuousMap S T) :
    f.finClosedPreimage = fun C : T.finGenCloseds ↦
      ⟨f.basicPreimage C.1, f.basicPreimage_mem_finGenCloseds C.2⟩ := rfl

@[simp, grind =]
theorem coe_finClosedPreimage (f : BasicContinuousMap S T) (C : T.finGenCloseds) :
    (f.finClosedPreimage C : S.Bd) = f.basicPreimage C.1 := rfl

/-- `f.finClosedPreimage` is monotone. -/
theorem finClosedPreimage_mono (f : BasicContinuousMap S T) : Monotone f.finClosedPreimage :=
  fun _ _ h ↦ f.basicPreimage_mono h

/-- `f.finClosedPreimage` preserves `⊥`. -/
@[simp]
theorem finClosedPreimage_bot (f : BasicContinuousMap S T) :
    f.finClosedPreimage ⊥ = ⊥ := by
  apply Subtype.ext
  rw [coe_finClosedPreimage, B0Space.coe_bot_finGenCloseds, B0Space.coe_bot_finGenCloseds]
  exact f.basicPreimage_bot

/-- `f.finClosedPreimage` preserves `⊤`. -/
@[simp]
theorem finClosedPreimage_top (f : BasicContinuousMap S T) :
    f.finClosedPreimage ⊤ = ⊤ := by
  apply Subtype.ext
  rw [coe_finClosedPreimage, B0Space.coe_top_finGenCloseds, B0Space.coe_top_finGenCloseds]
  exact map_top f.basicPreimageCoframeHom

/-- `f.finClosedPreimage` preserves binary joins `⊔`. -/
@[simp]
theorem finClosedPreimage_sup (f : BasicContinuousMap S T) (C D : T.finGenCloseds) :
    f.finClosedPreimage (C ⊔ D) = f.finClosedPreimage C ⊔ f.finClosedPreimage D := by
  apply Subtype.ext
  rw [coe_finClosedPreimage, B0Space.coe_sup_finGenCloseds, B0Space.coe_sup_finGenCloseds,
    coe_finClosedPreimage, coe_finClosedPreimage]
  exact f.basicPreimage_sup C.1 D.1

/-- `f.finClosedPreimage` preserves binary meets `⊓`. -/
@[simp]
theorem finClosedPreimage_inf (f : BasicContinuousMap S T) (C D : T.finGenCloseds) :
    f.finClosedPreimage (C ⊓ D) = f.finClosedPreimage C ⊓ f.finClosedPreimage D := by
  apply Subtype.ext
  rw [coe_finClosedPreimage, B0Space.coe_inf_finGenCloseds, B0Space.coe_inf_finGenCloseds,
    coe_finClosedPreimage, coe_finClosedPreimage]
  exact map_inf f.basicPreimageCoframeHom C.1 D.1

/-- Under `S.dualFinGenOpensIso` and `T.dualFinGenOpensIso`, the finite open restriction of
`f.dual` coincides with `f.finClosedPreimage`. -/
theorem dual_finOpenPreimage (f : BasicContinuousMap S T) (D : T.finGenCloseds) :
    S.dualFinGenOpensIso (f.dual.finOpenPreimage (T.dualFinGenOpensIso.symm D)) =
      f.finClosedPreimage D := by
  apply Subtype.ext
  change (f.dual.basicPreimage D.1 : S.Bd) = f.basicPreimage D.1
  exact f.dual_basicPreimage D.1

end BasicContinuousMap

/-- **Theorem 10.3**: Let `S` be a b0-space such that `S.closeds` is closed
under finite meets (`Λ^𝔣 𝒞(S) = 𝒞(S)`), and let `T` be an arbitrary b0-space. A basic
continuous map `f : BasicContinuousMap S T` is a basic closed map if and only if
`f.finClosedPreimage` admits a left adjoint `h : S.finGenCloseds → T.finGenCloseds` sending
closed domains to closed domains and satisfying the Frobenius condition
`h (C ⊓ f_←[⨅ i, D i]) = h C ⊓ ⨅ i, D i`. -/
theorem isBasicClosed_iff_exists_leftAdjoint_finClosedPreimage
    {S : B0Space.{u}} {T : B0Space.{v}}
    (hS : ∀ (n : ℕ) (C : Fin n → S.closeds),
      ((⨅ i : Fin n, S.closedElem (C i) : S.Bd) : Set S) ∈ S.closeds)
    (f : BasicContinuousMap S T) :
    f.IsBasicClosed ↔
      ∃ h : S.finGenCloseds → T.finGenCloseds,
        GaloisConnection h f.finClosedPreimage ∧
        (∀ C : S.closeds, ((h ⟨S.closedElem C, S.closedElem_mem_finGenCloseds C⟩ : T.Bd) :
          Set T) ∈ T.closeds) ∧
        (∀ (C : S.closeds) (n : ℕ) (D : Fin n → T.closeds),
          (h ⟨S.closedElem C ⊓ f.basicPreimage (⨅ i : Fin n, T.closedElem (D i)),
            S.inf_mem_finGenCloseds (S.closedElem_mem_finGenCloseds C)
              (f.basicPreimage_mem_finGenCloseds (T.iInf_closeds_mem_finGenCloseds n D))⟩ : T.Bd) =
            (h ⟨S.closedElem C, S.closedElem_mem_finGenCloseds C⟩ : T.Bd) ⊓
              (⨅ i : Fin n, T.closedElem (D i))) := by
  have hS_dual : ∀ (n : ℕ) (U : Fin n → S.dual.opens),
      ((⨅ i : Fin n, S.dual.openElem (U i) : S.dual.Bd) : Set S.dual) ∈ S.dual.opens := by
    intro n U
    change ((⨅ i : Fin n, S.dual.openElem (U i) : S.Bd) : Set S) ∈ S.dual.opens
    rw [B0Space.dual_opens]
    exact hS n (fun i ↦ B0Space.ofDualOpen (U i))
  rw [BasicContinuousMap.isBasicClosed_iff_dual_isBasicOpen,
    isBasicOpen_iff_exists_leftAdjoint_finOpenPreimage hS_dual f.dual]
  refine ⟨?_, ?_⟩
  · rintro ⟨h', hgc', hopen', hfrob'⟩
    let h : S.finGenCloseds → T.finGenCloseds := fun M ↦
      T.dualFinGenOpensIso (h' (S.dualFinGenOpensIso.symm M))
    refine ⟨h, ?_, ?_, ?_⟩
    · intro M K
      have hsub : h M ≤ K ↔ h' (S.dualFinGenOpensIso.symm M) ≤ T.dualFinGenOpensIso.symm K :=
        Iff.rfl
      rw [hsub, hgc']
      change S.dualFinGenOpensIso.symm M ≤ f.dual.finOpenPreimage (T.dualFinGenOpensIso.symm K) ↔
        M ≤ f.finClosedPreimage K
      rw [← f.dual_finOpenPreimage K]
      exact S.dualFinGenOpensIso.symm_apply_le
    · intro C
      have h1 := hopen' (B0Space.toDualOpen C)
      change ((h ⟨S.closedElem C, S.closedElem_mem_finGenCloseds C⟩ : T.Bd) : Set T) ∈
        T.dual.opens at h1
      rwa [B0Space.dual_opens] at h1
    · intro C n D
      have h1 := hfrob' (B0Space.toDualOpen C) n (fun i ↦ B0Space.toDualOpen (D i))
      have harg : (⟨S.dual.openElem (B0Space.toDualOpen C) ⊓
            f.dual.basicPreimage (⨅ i : Fin n, T.dual.openElem (B0Space.toDualOpen (D i))),
          S.dual.inf_mem_finGenOpens (S.dual.openElem_mem_finGenOpens (B0Space.toDualOpen C))
            (f.dual.basicPreimage_mem_finGenOpens
              (iInf_opens_mem_finGenOpens T.dual n (fun i ↦ B0Space.toDualOpen (D i))))⟩ :
            S.dual.finGenOpens) =
          S.dualFinGenOpensIso.symm ⟨S.closedElem C ⊓
              f.basicPreimage (⨅ i : Fin n, T.closedElem (D i)),
            S.inf_mem_finGenCloseds (S.closedElem_mem_finGenCloseds C)
              (f.basicPreimage_mem_finGenCloseds (T.iInf_closeds_mem_finGenCloseds n D))⟩ := by
        apply Subtype.ext
        change (S.closedElem C : S.dual.Bd) ⊓
            f.dual.basicPreimage (⨅ i : Fin n, (T.closedElem (D i) : T.dual.Bd)) =
          S.closedElem C ⊓ f.basicPreimage (⨅ i : Fin n, T.closedElem (D i))
        exact congrArg (S.closedElem C ⊓ ·) (f.dual_basicPreimage _)
      rw [harg] at h1
      exact h1
  · rintro ⟨h, hgc, hclosed, hfrob⟩
    let h' : S.dual.finGenOpens → T.dual.finGenOpens := fun M ↦
      T.dualFinGenOpensIso.symm (h (S.dualFinGenOpensIso M))
    refine ⟨h', ?_, ?_, ?_⟩
    · intro M K
      change T.dualFinGenOpensIso.symm (h (S.dualFinGenOpensIso M)) ≤ K ↔
        M ≤ f.dual.finOpenPreimage K
      have hK_eq : K = T.dualFinGenOpensIso.symm (T.dualFinGenOpensIso K) := rfl
      rw [hK_eq, T.dualFinGenOpensIso.symm.le_iff_le, hgc, ← f.dual_finOpenPreimage]
      exact S.dualFinGenOpensIso.le_iff_le
    · intro U
      have h1 := hclosed (B0Space.ofDualOpen U)
      change (((T.dualFinGenOpensIso (h' ⟨S.dual.openElem U,
          S.dual.openElem_mem_finGenOpens U⟩) : T.finGenCloseds) : T.Bd) : Set T) ∈
        T.closeds at h1
      change (((h' ⟨S.dual.openElem U, S.dual.openElem_mem_finGenOpens U⟩ :
          T.dual.finGenOpens) : T.dual.Bd) : Set T.dual) ∈ T.dual.opens
      rw [B0Space.dual_opens]
      exact h1
    · intro U n V
      have h1 := hfrob (B0Space.ofDualOpen U) n (fun i ↦ B0Space.ofDualOpen (V i))
      have harg : (⟨S.closedElem (B0Space.ofDualOpen U) ⊓
            f.basicPreimage (⨅ i : Fin n, T.closedElem (B0Space.ofDualOpen (V i))),
          S.inf_mem_finGenCloseds (S.closedElem_mem_finGenCloseds (B0Space.ofDualOpen U))
            (f.basicPreimage_mem_finGenCloseds
              (T.iInf_closeds_mem_finGenCloseds n (fun i ↦ B0Space.ofDualOpen (V i))))⟩ :
            S.finGenCloseds) =
          S.dualFinGenOpensIso ⟨S.dual.openElem U ⊓
              f.dual.basicPreimage (⨅ i : Fin n, T.dual.openElem (V i)),
            S.dual.inf_mem_finGenOpens (S.dual.openElem_mem_finGenOpens U)
              (f.dual.basicPreimage_mem_finGenOpens
                (iInf_opens_mem_finGenOpens T.dual n V))⟩ := by
        apply Subtype.ext
        change (S.dual.openElem U : S.Bd) ⊓
            f.basicPreimage (⨅ i : Fin n, (T.dual.openElem (V i) : T.Bd)) =
          (S.dual.openElem U : S.dual.Bd) ⊓
            f.dual.basicPreimage (⨅ i : Fin n, T.dual.openElem (V i))
        exact congrArg ((S.dual.openElem U : S.Bd) ⊓ ·) (f.dual_basicPreimage _).symm
      rw [harg] at h1
      exact h1

end FinGenCloseds

/-! ### Proposition 10.4 (Duality principle) and Note 10.5 -/

section DualityPrinciple

/-- **Proposition 10.4 (Duality principle — space statements)**: Any property `P : B0Space → Prop`
holds for all b0-spaces if and only if its dual interpretation `fun S ↦ P S.dual` holds for all
b0-spaces. -/
theorem duality_principle (P : B0Space.{u} → Prop) :
    (∀ S : B0Space.{u}, P S) ↔ (∀ S : B0Space.{u}, P S.dual) :=
  ⟨fun h S ↦ h S.dual, fun h S ↦ S.dual_dual ▸ h S.dual⟩

/-- **Proposition 10.4 (Duality principle — morphism statements)**: Any property
`P : ∀ {S T : B0Space}, BasicContinuousMap S T → Prop` holds for all basic continuous maps if and
only if its dual interpretation `fun f ↦ P f.dual` holds for all basic continuous maps. -/
theorem duality_principle_map
    (P : ∀ {S T : B0Space.{u}}, BasicContinuousMap S T → Prop) :
    (∀ {S T : B0Space.{u}} (f : BasicContinuousMap S T), P f) ↔
      (∀ {S T : B0Space.{u}} (f : BasicContinuousMap S T), P f.dual) := by
  refine ⟨fun h S T f ↦ h f.dual, fun h S T f ↦ ?_⟩
  have hdual := h f.dual
  have hS : S.dual.dual = S := S.dual_dual
  have hT : T.dual.dual = T := T.dual_dual
  have hcast :
      ∀ {S' T' : B0Space.{u}} (hS' : S' = S) (hT' : T' = T)
        (g : BasicContinuousMap S' T'),
        HEq g f → P g → P f := by
    intro S' T' hS' hT' g hg hPg
    cases hS'
    cases hT'
    cases eq_of_heq hg
    exact hPg
  exact hcast hS hT f.dual.dual f.dual_dual_heq hdual

/-- **Proposition 10.4 (Duality principle summary)**: Equivalence between `IsBasicClosed` and
`IsBasicOpen` under `dual`. -/
theorem duality_principle_isBasicClosed_iff {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) :
    (f.IsBasicClosed ↔ f.dual.IsBasicOpen) ∧ (f.IsBasicOpen ↔ f.dual.IsBasicClosed) :=
  ⟨BasicContinuousMap.isBasicClosed_iff_dual_isBasicOpen f,
    BasicContinuousMap.isBasicOpen_iff_dual_isBasicClosed f⟩

private def note105Star : Fin 3 → Set Bool
  | 0 => ∅
  | 1 => {false}
  | 2 => Set.univ

private noncomputable def note105Map (s : Set Bool) : Fin 3 := by
  classical
  exact if s = Set.univ then 2 else if false ∈ s then 1 else 0

private lemma note105Star_mono : Monotone note105Star := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [note105Star]

private lemma note105_gc : GaloisConnection note105Star note105Map := by
  classical
  intro a s
  fin_cases a
  · simp [note105Star]
  · simp only [note105Star, Set.singleton_subset_iff, note105Map]
    split_ifs with h1 h2
    · have hf : false ∈ s := h1 ▸ Set.mem_univ false
      simp [hf]
    · simp [h2]
    · simp [h2]
  · simp only [note105Star, Set.univ_subset_iff, note105Map]
    split_ifs with h1 h2
    · simp [h1]
    · constructor
      · intro hs
        exact absurd hs h1
      · intro hle
        exact absurd hle (by decide)
    · constructor
      · intro hs
        exact absurd hs h1
      · intro hle
        exact absurd hle (by decide)

private noncomputable def note105FrameHom : FrameHom (Fin 3) (Set Bool) where
  toFun := note105Star
  map_inf' a b := by
    fin_cases a <;> fin_cases b <;> simp [note105Star]
  map_top' := rfl
  map_sSup' s := by
    apply le_antisymm
    · by_cases hs2 : (2 : Fin 3) ∈ s
      · have h2 : sSup s = 2 := le_antisymm le_top (le_sSup hs2)
        rw [h2]
        exact le_sSup ⟨2, hs2, rfl⟩
      · by_cases hs1 : (1 : Fin 3) ∈ s
        · have hle : sSup s ≤ 1 := sSup_le fun x hx ↦ by
            fin_cases x
            · exact by decide
            · exact le_rfl
            · exact absurd hx hs2
          have h1 : sSup s = 1 := le_antisymm hle (le_sSup hs1)
          rw [h1]
          exact le_sSup ⟨1, hs1, rfl⟩
        · have hle : sSup s ≤ 0 := sSup_le fun x hx ↦ by
            fin_cases x
            · exact le_rfl
            · exact absurd hx hs1
            · exact absurd hx hs2
          have h0 : sSup s = 0 := le_antisymm hle bot_le
          rw [h0]
          exact Set.empty_subset _
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact note105Star_mono (le_sSup hx)

private lemma fin3_one_himp_zero : ((1 : Fin 3) ⇨ 0) = 0 := by
  apply le_antisymm _ bot_le
  by_contra hlt
  have h1 : (1 : Fin 3) ≤ 1 ⇨ 0 := by
    rcases eq_or_lt_of_le (bot_le : (0 : Fin 3) ≤ 1 ⇨ 0) with h0 | hpos
    · exact absurd (le_of_eq h0.symm) hlt
    · exact Nat.succ_le_of_lt hpos
  have hle := inf_le_inf_right (1 : Fin 3) h1
  rw [inf_idem] at hle
  have hinf : ((1 : Fin 3) ⇨ 0) ⊓ 1 ≤ 0 := HeytingSemilattice.himp_inf_le
  exact absurd (hle.trans hinf) (by decide)

/-- **Note 10.5**: There exists a basic continuous map `f : S → T`
satisfying `f ⁻¹' C ∈ S.closeds` for every `C ∈ T.closeds`, while `f ⁻¹' V ∉ S.opens` for some
`V ∈ T.opens`. -/
theorem exists_basicContinuous_preimage_closeds_not_preimage_opens :
    ∃ (S T : B0Space.{0}) (f : BasicContinuousMap S T),
      (∀ C ∈ T.closeds, f ⁻¹' C ∈ S.closeds) ∧
      ∃ V ∈ T.opens, f ⁻¹' V ∉ S.opens := by
  refine ⟨B0Space.ofLocale (Set Bool), B0Space.ofLocale (Fin 3),
    BasicContinuousMap.ofLocalicMap note105FrameHom note105_gc, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    refine ⟨note105Star b, ?_⟩
    ext x
    simp only [Set.mem_preimage, HeytingSemilattice.mem_closedSet_iff]
    change note105Star b ⊆ x ↔ b ≤ note105Map x
    exact note105_gc b x
  · refine ⟨HeytingSemilattice.openSet (1 : Fin 3), ?_, ?_⟩
    · let C1 : (B0Space.ofLocale (Fin 3)).closeds :=
        ⟨HeytingSemilattice.closedSet (1 : Fin 3), ⟨1, rfl⟩⟩
      refine ⟨C1, ?_⟩
      have h1 : (B0Space.ofLocale (Fin 3)).closedElem C1 =
          sublocaleOrderIso (Fin 3) (Sublocale.closedSublocale (1 : Fin 3)) :=
        Subtype.ext (Sublocale.coe_closedSublocale (1 : Fin 3)).symm
      have hcompl : IsCompl ((B0Space.ofLocale (Fin 3)).closedElem C1)
          (sublocaleOrderIso (Fin 3) (Sublocale.openSublocale (1 : Fin 3)) :
            (B0Space.ofLocale (Fin 3)).Bd) :=
        h1 ▸ (sublocaleOrderIso (Fin 3)).isCompl_iff.mp
          (Sublocale.isCompl_closedSublocale_openSublocale (1 : Fin 3))
      exact (congrArg Subtype.val
        ((B0Space.ofLocale (Fin 3)).openOfClosed_eq_of_isCompl hcompl)).trans
        (Set.ext fun _ ↦
          Sublocale.mem_openSublocale_iff.trans HeytingSemilattice.mem_openSet_iff.symm)
    · rintro ⟨C, hC⟩
      rcases C.2 with ⟨a, ha⟩
      have hcompl : IsCompl ((B0Space.ofLocale (Set Bool)).closedElem C)
          (sublocaleOrderIso (Set Bool) (Sublocale.openSublocale a) :
            (B0Space.ofLocale (Set Bool)).Bd) := by
        have hC' : (B0Space.ofLocale (Set Bool)).closedElem C =
            sublocaleOrderIso (Set Bool) (Sublocale.closedSublocale a) :=
          Subtype.ext (ha.symm.trans (Sublocale.coe_closedSublocale a).symm)
        rw [hC']
        exact (sublocaleOrderIso (Set Bool)).isCompl_iff.mp
          (Sublocale.isCompl_closedSublocale_openSublocale a)
      have hopen : ((B0Space.ofLocale (Set Bool)).openOfClosed C : Set (Set Bool)) =
          HeytingSemilattice.openSet a :=
        (congrArg Subtype.val
          ((B0Space.ofLocale (Set Bool)).openOfClosed_eq_of_isCompl hcompl)).trans
          (Set.ext fun _ ↦
            Sublocale.mem_openSublocale_iff.trans HeytingSemilattice.mem_openSet_iff.symm)
      have heq : HeytingSemilattice.openSet a =
          (BasicContinuousMap.ofLocalicMap note105FrameHom note105_gc) ⁻¹'
            HeytingSemilattice.openSet (1 : Fin 3) := by
        rw [← hopen]
        exact hC
      have h_empty : (∅ : Set Bool) ∈
          (BasicContinuousMap.ofLocalicMap note105FrameHom note105_gc) ⁻¹'
            HeytingSemilattice.openSet (1 : Fin 3) := by
        change note105Map ∅ ∈ HeytingSemilattice.openSet (1 : Fin 3)
        have hmap0 : note105Map ∅ = 0 := by
          classical
          have hne : (∅ : Set Bool) ≠ Set.univ := Set.empty_ne_univ
          dsimp only [note105Map]
          split_ifs with h1 h2
          · exact absurd h1 hne
          · exact absurd h2 (Set.notMem_empty false)
          · rfl
        rw [hmap0, HeytingSemilattice.mem_openSet_iff]
        exact fin3_one_himp_zero
      rw [← heq, HeytingSemilattice.mem_openSet_iff] at h_empty
      have ha_univ : a = Set.univ := by
        ext b
        simp only [Set.mem_univ, iff_true]
        by_contra hb
        have hsub : ({b} : Set Bool) ≤ a ⇨ (∅ : Set Bool) := by
          rw [le_himp_iff]
          intro x hx
          rcases hx with ⟨hxa, hxb⟩
          rw [Set.mem_singleton_iff] at hxa
          subst hxa
          exact absurd hxb hb
        rw [h_empty] at hsub
        exact Set.notMem_empty b (hsub (Set.mem_singleton b))
      have h_singleton : ({false} : Set Bool) ∈ HeytingSemilattice.openSet a := by
        rw [ha_univ, HeytingSemilattice.mem_openSet_iff]
        exact HeytingSemilattice.top_himp ({false} : Set Bool)
      rw [heq, Set.mem_preimage] at h_singleton
      have hmap_sf : (BasicContinuousMap.ofLocalicMap note105FrameHom note105_gc)
          ({false} : Set Bool) = 1 := by
        classical
        change note105Map {false} = 1
        have hne : ({false} : Set Bool) ≠ Set.univ := by
          intro h
          have : true ∈ ({false} : Set Bool) := h ▸ Set.mem_univ true
          simp at this
        have hmem : false ∈ ({false} : Set Bool) := Set.mem_singleton false
        dsimp only [note105Map]
        split_ifs with h1
        · exact absurd h1 hne
        · rfl
      rw [hmap_sf, HeytingSemilattice.mem_openSet_iff] at h_singleton
      have h11 : ((1 : Fin 3) ⇨ 1) = (2 : Fin 3) := HeytingSemilattice.himp_self 1
      rw [h11] at h_singleton
      exact absurd h_singleton (by decide)

end DualityPrinciple

end Papers.arxiv_2608_06285
