module

public import Papers.arxiv_2608_06285.ContinuousAndHeyting
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Basic Open Maps and the Joyal–Tierney Theorem for b0-Spaces

This module formalizes Section 8 of *Basic zero-dimensional spaces: a unifying framework for
continuity and openness* (`arXiv:2608.06285`, by João Areias and Jorge Picado, CC0 1.0).

## Main declarations

- `BasicContinuousMap.IsBasicOpen`, `BasicContinuousMap.isBasicOpen_def`,
  `BasicContinuousMap.isBasicOpen_iff`: a basic continuous map `f : BasicContinuousMap S T` is a
  basic open map when `f.basicImage (S.openElem U)` is an open domain of `T` for every
  `U : S.opens`.
- `IsTDClosureSystem`, `IsTDTopologicalSpace`, `IsTDClosureSystem.empty_mem`,
  `bd_eq_top_of_isTDClosureSystem`, `basicImage_eq_image_of_isTDClosureSystem`,
  `isBasicOpen_ofClosureSystem_iff`, `isBasicOpen_ofTopologicalSpace_iff`: coincidence of basic
  open maps with open maps for $T_D$-closure spaces and $T_D$-topological spaces (Note 8.1(1)).
- `BasicContinuousMap.basicPreimageCoframeHom`, `BasicContinuousMap.basicPreimage_openElem`,
  `B0Space.finGenOpens`, `B0Space.instBoundedOrderFinGenOpens`,
  `B0Space.instDistribLatticeFinGenOpens`, `BasicContinuousMap.finOpenPreimage`: the coframe
  homomorphism structure of `f.basicPreimage`, the bounded distributive sublattice
  `S.finGenOpens` of finitely generated open domains, and the finite open restriction
  `f.finOpenPreimage : T.finGenOpens → S.finGenOpens`.
- `isCompl_inf_le_iff_le_sup`, `BasicContinuousMap.basicImage_inf_basicPreimage_iInf_opens`,
  `BasicContinuousMap.basicImage_inf_basicPreimage_openElem`: complement residuation equivalence
  (Remark 8.2) and the Frobenius condition for open domains (Lemma 8.3).
- `isBasicOpen_iff_exists_leftAdjoint_finOpenPreimage`: Joyal–Tierney characterization of basic
  open maps when `S.opens` is closed under finite meets (Theorem 8.4).
- `counterexampleSpace₁`, `counterexampleSpace₂`, `counterexampleMap`,
  `counterexampleMap_isBasicOpen`, `counterexample_not_finOpen_preserved`,
  `counterexample_not_iInf_opens_closed`, `counterexample_exists_leftAdjoint_finOpenPreimage`:
  the 8-element and 4-element Boolean algebra example from Remark 8.5 showing why `g_→` fails to
  map `finGenOpens` to `finGenOpens`, together with a disproof of Remark 8.5's literal claim that
  `g_←^{𝔣𝔬}` lacks a left adjoint satisfying conditions (1) and (2) of Theorem 8.4.
- `BasicContinuousMap.openPreimage`, `isBasicOpen_iff_exists_leftAdjoint_openPreimage`: simplified
  Joyal–Tierney characterization when basic images of open domains are intersections of
  `¬V ⊔ W` for open domains `V, W` (Proposition 8.6).

## Source correspondence

- `Basic_Zero_Spaces.tex`:
  - Section 8:
    - Definition of basic open map: `BasicContinuousMap.IsBasicOpen`,
      `BasicContinuousMap.isBasicOpen_def`, `BasicContinuousMap.isBasicOpen_iff`.
    - Note 8.1: `IsTDClosureSystem`, `IsTDTopologicalSpace`, `IsTDClosureSystem.empty_mem`,
      `bd_eq_top_of_isTDClosureSystem`, `basicImage_eq_image_of_isTDClosureSystem`,
      `isBasicOpen_ofClosureSystem_iff`, `isBasicOpen_ofTopologicalSpace_iff`.
    - Finitely generated open domains and finite open restriction: `B0Space.finGenOpens`,
      `BasicContinuousMap.basicPreimage_openElem`, `BasicContinuousMap.finOpenPreimage`.
    - Remark 8.2: `isCompl_inf_le_iff_le_sup`.
    - Lemma 8.3:
      `BasicContinuousMap.basicImage_inf_basicPreimage_iInf_opens`,
      `BasicContinuousMap.basicImage_inf_basicPreimage_openElem`.
    - Theorem 8.4:
      `isBasicOpen_iff_exists_leftAdjoint_finOpenPreimage`.
    - Remark 8.5: `counterexampleSpace₁`, `counterexampleSpace₂`, `counterexampleMap`,
      `counterexampleMap_isBasicOpen`, `counterexample_not_finOpen_preserved`,
      `counterexample_not_iInf_opens_closed`, `counterexample_exists_leftAdjoint_finOpenPreimage`.
    - Proposition 8.6:
      `BasicContinuousMap.openPreimage`, `isBasicOpen_iff_exists_leftAdjoint_openPreimage`.

## Formalization Notes

- **Note 8.1(1) (`Basic_Zero_Spaces.tex:860-865`)**: Because `B0Space.ofClosureSystem` relies on
  Proposition 3.6 (`Basic_Zero_Spaces.tex:536-540`), the domain closure space in
  `isBasicOpen_ofClosureSystem_iff` carries the groundedness hypothesis `(h₁ : ∅ ∈ 𝒞₁)` (which
  is strictly needed for `B0Space.ofClosureSystem 𝒞₁ h₁`; see
  `exists_closureSystem_not_b0Space_of_not_empty_mem`). On the $T_D$ codomain `𝒞₂`, groundedness
  `∅ ∈ 𝒞₂` holds automatically by `IsTDClosureSystem.empty_mem`.
- **Remark 8.5 (`Basic_Zero_Spaces.tex:956-1025`)**: `counterexampleMap` is basic open
  (`counterexampleMap_isBasicOpen`), `counterexampleSpace₁` violates `Λ^𝔣 𝒪(S₁) = 𝒪(S₁)`
  (`counterexample_not_iInf_opens_closed`), and `counterexampleMap.basicImage` fails to map
  `↓b ∈ 𝒪^𝔣(B₁)` into `𝒪^𝔣(B₂)` (`counterexample_not_finOpen_preserved`), so the construction
  `U ↦ g_→[U]` from the `⇒` proof of Theorem 8.4 fails here. However, the literal statement in
  `Basic_Zero_Spaces.tex:1024` that `g_←^{𝔣𝔬}` admits no left adjoint `h` satisfying conditions
  (1) and (2) of Theorem 8.4 is false: `counterexample_exists_leftAdjoint_finOpenPreimage`
  constructs an explicit left adjoint `h` satisfying both (1) and (2). (The mistake in Remark 8.5
  arises because the `⇐` proof of Theorem 8.4 only yields `g_→[U] = h[U]` for `U ∈ 𝒪(S)`, not for
  all `U ∈ 𝒪^𝔣(S)`.)
-/

public section

namespace Papers.arxiv_2608_06285

universe u v w

open Set Order

/-! ### Definition of basic open maps -/

section BasicOpenDef

/-- A basic continuous map `f : BasicContinuousMap S T` is a *basic open map* if for every
open domain `U : S.opens`, the basic image `(f.basicImage (S.openElem U) : Set T)` belongs to
`T.opens`. -/
@[expose] def BasicContinuousMap.IsBasicOpen {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) : Prop :=
  ∀ U : S.opens, (f.basicImage (S.openElem U) : Set T) ∈ T.opens

/-- Unfolding formula for `BasicContinuousMap.IsBasicOpen`. -/
theorem BasicContinuousMap.isBasicOpen_def {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) :
    f.IsBasicOpen = ∀ U : S.opens, (f.basicImage (S.openElem U) : Set T) ∈ T.opens := rfl

@[simp, grind =]
theorem BasicContinuousMap.isBasicOpen_iff {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) :
    f.IsBasicOpen ↔ ∀ U : S.opens, (f.basicImage (S.openElem U) : Set T) ∈ T.opens := Iff.rfl

/-- The identity basic continuous map is a basic open map. -/
theorem BasicContinuousMap.isBasicOpen_id (S : B0Space.{u}) :
    (BasicContinuousMap.id S).IsBasicOpen := by
  intro U
  have himg : (BasicContinuousMap.id S).basicImage (S.openElem U) = S.openElem U := by
    apply le_antisymm
    · rw [BasicContinuousMap.basicImage_le_iff_image_subset]; simp
    · have h1 := (BasicContinuousMap.id S).image_subset_basicImage (S.openElem U)
      rw [BasicContinuousMap.coe_id, Set.image_id] at h1
      exact h1
  rw [himg]
  exact U.2

/-- The composition of two basic open maps is a basic open map. -/
theorem BasicContinuousMap.IsBasicOpen.comp {S₁ : B0Space.{u}} {S₂ : B0Space.{v}}
    {S₃ : B0Space.{w}} {g : BasicContinuousMap S₂ S₃} {f : BasicContinuousMap S₁ S₂}
    (hg : g.IsBasicOpen) (hf : f.IsBasicOpen) :
    (g.comp f).IsBasicOpen := by
  intro U
  let V : S₂.opens := ⟨(f.basicImage (S₁.openElem U) : Set S₂), hf U⟩
  have hcomp : (g.comp f).basicImage (S₁.openElem U) = g.basicImage (S₂.openElem V) := by
    apply le_antisymm
    · rw [BasicContinuousMap.basicImage_le_iff_image_subset, BasicContinuousMap.coe_comp,
        Set.image_comp]
      exact (Set.image_mono (f.image_subset_basicImage (S₁.openElem U))).trans
        (g.image_subset_basicImage (S₂.openElem V))
    · let K := (g.comp f).basicImage (S₁.openElem U)
      rcases S₃.basis_generates' K with ⟨ι, n, C, D, hK⟩
      change g.basicImage (S₂.openElem V) ≤ K
      rw [hK]
      refine le_iInf fun i ↦ ?_
      rw [g.basicImage_le_iff_image_subset, g.image_subset_iSup_basisElem_iff]
      change f.basicImage (S₁.openElem U) ≤ ⨆ j : Fin (n i),
        S₂.basisElem (g.closedPreimage (C i j)) (g.closedPreimage (D i j))
      rw [f.basicImage_le_iff_image_subset, f.image_subset_iSup_basisElem_iff]
      change S₁.openElem U ≤ ⨆ j : Fin (n i),
        S₁.basisElem ((g.comp f).closedPreimage (C i j)) ((g.comp f).closedPreimage (D i j))
      change (S₁.openElem U : Set S₁) ⊆ ((⨆ j : Fin (n i),
        S₁.basisElem ((g.comp f).closedPreimage (C i j))
          ((g.comp f).closedPreimage (D i j)) : S₁.Bd) : Set S₁)
      rw [← (g.comp f).image_subset_iSup_basisElem_iff, ← (g.comp f).basicImage_le_iff_image_subset]
      have hKi : K ≤ ⨆ j : Fin (n i), S₃.basisElem (C i j) (D i j) := by
        rw [hK]
        exact iInf_le _ i
      exact hKi
  rw [hcomp]
  exact hg V

end BasicOpenDef

/-! ### Note 8.1(1): $T_D$-closure spaces and $T_D$-topological spaces -/

section TDSpaces

/-- A closure system `𝒞` on `X` is *$T_D$* if `𝒞.toClosureOperator {x} \ {x} ∈ 𝒞` for every
`x : X`. -/
@[expose] def IsTDClosureSystem {X : Type u} (𝒞 : Order.ClosureSystem X) : Prop :=
  ∀ x : X, 𝒞.toClosureOperator {x} \ {x} ∈ 𝒞

/-- Unfolding formula for `IsTDClosureSystem`. -/
theorem isTDClosureSystem_def {X : Type u} (𝒞 : Order.ClosureSystem X) :
    IsTDClosureSystem 𝒞 = ∀ x : X, 𝒞.toClosureOperator {x} \ {x} ∈ 𝒞 := rfl

@[simp, grind =]
theorem isTDClosureSystem_iff {X : Type u} (𝒞 : Order.ClosureSystem X) :
    IsTDClosureSystem 𝒞 ↔ ∀ x : X, 𝒞.toClosureOperator {x} \ {x} ∈ 𝒞 := Iff.rfl

/-- A topological space `X` is *$T_D$* if `closure {x} \ {x}` is closed for every `x : X`. -/
@[expose] def IsTDTopologicalSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, IsClosed (closure ({x} : Set X) \ {x})

/-- Unfolding formula for `IsTDTopologicalSpace`. -/
theorem isTDTopologicalSpace_def (X : Type u) [TopologicalSpace X] :
    IsTDTopologicalSpace X = ∀ x : X, IsClosed (closure ({x} : Set X) \ {x}) := rfl

@[simp, grind =]
theorem isTDTopologicalSpace_iff (X : Type u) [TopologicalSpace X] :
    IsTDTopologicalSpace X ↔ ∀ x : X, IsClosed (closure ({x} : Set X) \ {x}) := Iff.rfl

/-- The closure system of closed subsets of a topological space `X`. -/
@[expose] def closedClosureSystem (X : Type u) [TopologicalSpace X] : Order.ClosureSystem X :=
  Order.ClosureSystem.mk {s : Set X | IsClosed s} isClosed_univ fun _ hS ↦ isClosed_sInter hS

private lemma closedClosureSystem_toClosureOperator_apply (X : Type u) [TopologicalSpace X]
    (A : Set X) : (closedClosureSystem X).toClosureOperator A = closure A := by
  apply Set.Subset.antisymm
  · exact Set.sInter_subset_of_mem ⟨isClosed_closure, subset_closure⟩
  · refine Set.subset_sInter ?_
    rintro Y ⟨hY, hAY⟩
    exact hY.closure_subset_iff.mpr hAY

/-- A topological space `X` is $T_D$ if and only if its closure system of closed sets is $T_D$. -/
theorem isTDTopologicalSpace_iff_isTDClosureSystem (X : Type u) [TopologicalSpace X] :
    IsTDTopologicalSpace X ↔ IsTDClosureSystem (closedClosureSystem X) := by
  simp only [isTDTopologicalSpace_iff, isTDClosureSystem_iff,
    closedClosureSystem_toClosureOperator_apply]
  rfl

/-- Every $T_D$-closure system is grounded (`∅ ∈ 𝒞`): if `A = ⋂₀ 𝒞` were nonempty with `x ∈ A`,
then `𝒞.toClosureOperator {x} = A`, so $T_D$ would give `A \ {x} ∈ 𝒞`, contradicting
`A = ⋂₀ 𝒞`. -/
theorem IsTDClosureSystem.empty_mem {X : Type u} {𝒞 : Order.ClosureSystem X}
    (hTD : IsTDClosureSystem 𝒞) : ∅ ∈ 𝒞 := by
  let A : Set X := ⋂₀ (𝒞 : Set (Set X))
  have hA : A ∈ 𝒞 := 𝒞.sInter_mem fun _ h ↦ h
  by_cases hne : A.Nonempty
  · rcases hne with ⟨x, hxA⟩
    have hcl : 𝒞.toClosureOperator {x} = A := by
      apply Set.Subset.antisymm
      · exact Set.sInter_subset_of_mem ⟨hA, Set.singleton_subset_iff.mpr hxA⟩
      · refine Set.subset_sInter ?_
        rintro Y ⟨hY, _⟩
        exact Set.sInter_subset_of_mem hY
    have hdiff : A \ {x} ∈ 𝒞 := by
      rw [← hcl]
      exact hTD x
    have hsub : A ⊆ A \ {x} := Set.sInter_subset_of_mem hdiff
    exact False.elim ((hsub hxA).2 rfl)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rwa [← hne]

/-- **Note 8.1(1) (part 1)**: For a grounded $T_D$-closure system `(X, 𝒞)` (note that
`IsTDClosureSystem.empty_mem` yields `∅ ∈ 𝒞` automatically), every subset of `X` is a basic domain
of `B0Space.ofClosureSystem 𝒞 hempty`. -/
theorem bd_eq_top_of_isTDClosureSystem {X : Type u} (𝒞 : Order.ClosureSystem X)
    (hempty : ∅ ∈ 𝒞) (hTD : IsTDClosureSystem 𝒞) (A : Set X) :
    A ∈ (B0Space.ofClosureSystem 𝒞 hempty).Bd := by
  have hpt : ∀ x : X, ({x} : Set X)ᶜ ∈ (B0Space.ofClosureSystem 𝒞 hempty).Bd := by
    intro x
    let C : Set X := 𝒞.toClosureOperator {x} \ {x}
    let D : Set X := 𝒞.toClosureOperator {x}
    have hC : C ∈ 𝒞 := hTD x
    have hD : D ∈ 𝒞 := 𝒞.sInter_mem fun _ hY ↦ hY.1
    have hxD : ({x} : Set X) ⊆ D := 𝒞.toClosureOperator.le_closure {x}
    have heq : C ∪ Dᶜ = ({x} : Set X)ᶜ := by
      ext y
      simp only [C, D, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff]
      refine ⟨?_, ?_⟩
      · rintro (⟨_, hyx⟩ | hyD)
        · exact hyx
        · exact fun hyx ↦ hyD (hxD (by simp [hyx]))
      · intro hyx
        by_cases hyD : y ∈ 𝒞.toClosureOperator {x}
        · exact Or.inl ⟨hyD, hyx⟩
        · exact Or.inr hyD
    exact Order.ClosureSystem.subset_sInfFinSupClosure _ ⟨C, hC, D, hD, heq⟩
  have hA : A = ⋂₀ {U : Set X | ∃ x ∈ Aᶜ, ({x} : Set X)ᶜ = U} := by
    ext y
    simp only [Set.mem_sInter, Set.mem_ofPred_eq]
    refine ⟨fun hy t ⟨x, hxA, hxt⟩ ↦ ?_, fun h ↦ ?_⟩
    · subst hxt
      rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      rintro rfl
      exact hxA hy
    · by_contra hyA
      have hmem := h ({y}ᶜ) ⟨y, hyA, rfl⟩
      exact hmem (Set.mem_singleton y)
  rw [hA]
  refine (B0Space.ofClosureSystem 𝒞 hempty).Bd.sInter_mem ?_
  rintro _ ⟨x, _, rfl⟩
  exact hpt x

/-- In a grounded $T_D$-closure space, the basic closure of every subset is itself. -/
theorem basicClosure_eq_of_isTDClosureSystem {X : Type u} (𝒞 : Order.ClosureSystem X)
    (hempty : ∅ ∈ 𝒞) (hTD : IsTDClosureSystem 𝒞) (Z : Set X) :
    ((B0Space.ofClosureSystem 𝒞 hempty).basicClosure Z : Set X) = Z := by
  apply Set.Subset.antisymm
  · exact (B0Space.basicClosure_le_iff
      (M := (⟨Z, bd_eq_top_of_isTDClosureSystem 𝒞 hempty hTD Z⟩ :
        (B0Space.ofClosureSystem 𝒞 hempty).Bd))).mpr Subset.rfl
  · exact (B0Space.ofClosureSystem 𝒞 hempty).subset_basicClosure Z

/-- **Note 8.1(1) (part 2)**: For any basic continuous map into a grounded $T_D$-closure space,
the basic image `f.basicImage M` coincides with the set-theoretic image `f '' M`. -/
theorem basicImage_eq_image_of_isTDClosureSystem {S : B0Space.{u}} {Y : Type v}
    (𝒞₂ : Order.ClosureSystem Y) (h₂ : ∅ ∈ 𝒞₂) (hTD : IsTDClosureSystem 𝒞₂)
    (f : BasicContinuousMap S (B0Space.ofClosureSystem 𝒞₂ h₂)) (M : S.Bd) :
    (f.basicImage M : Set Y) = f '' (M : Set S) :=
  basicClosure_eq_of_isTDClosureSystem 𝒞₂ h₂ hTD (f '' (M : Set S))

private lemma coe_openOfClosed_of_isTopological' {S : B0Space.{u}} (hS : S.Bd.IsTopological)
    (C : S.closeds) : (S.openOfClosed C : Set S) = C.1ᶜ := by
  have hcompl := S.isCompl_openOfClosed C
  have hsup_coe : ∀ U V : S.Bd, ((U ⊔ V : S.Bd) : Set S) = (U : Set S) ∪ (V : Set S) :=
    fun U V ↦ congrArg Subtype.val (hS.sup_subtype U V)
  have hdisj : C.1 ∩ (S.openOfClosed C : Set S) = ∅ := by
    have h1 := congrArg Subtype.val hcompl.inf_eq_bot
    rwa [Order.ClosureSystem.coe_inf, B0Space.coe_closedElem,
      congrArg Subtype.val hS.bot_subtype] at h1
  have hcodisj : C.1 ∪ (S.openOfClosed C : Set S) = Set.univ := by
    have h2 := congrArg Subtype.val hcompl.sup_eq_top
    rwa [hsup_coe, B0Space.coe_closedElem, Order.ClosureSystem.coe_top] at h2
  ext x
  simp only [Set.mem_compl_iff]
  refine ⟨fun hx hxC ↦ ?_, fun hxC ↦ ?_⟩
  · have : x ∈ C.1 ∩ (S.openOfClosed C : Set S) := ⟨hxC, hx⟩
    rwa [hdisj] at this
  · have : x ∈ C.1 ∪ (S.openOfClosed C : Set S) := by rw [hcodisj]; trivial
    exact this.resolve_left hxC

/-- Characterization of open domains in `B0Space.ofClosureSystem 𝒞 hempty`. -/
theorem mem_opens_ofClosureSystem_iff {X : Type u} (𝒞 : Order.ClosureSystem X) (hempty : ∅ ∈ 𝒞)
    (U : Set X) :
    U ∈ (B0Space.ofClosureSystem 𝒞 hempty).opens ↔ Uᶜ ∈ 𝒞 := by
  have htop : (B0Space.ofClosureSystem 𝒞 hempty).Bd.IsTopological :=
    isTopological_bd_ofGenerated X 𝒞 hempty 𝒞.univ_mem
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hCU⟩
    dsimp only at hCU
    rw [← hCU, coe_openOfClosed_of_isTopological' htop C, compl_compl]
    exact C.2
  · intro hU
    refine ⟨⟨Uᶜ, hU⟩, ?_⟩
    dsimp only
    rw [coe_openOfClosed_of_isTopological' htop, compl_compl]

/-- **Note 8.1(1) (part 3)**: Between grounded closure spaces where the codomain is $T_D$, a
basic continuous map is basic open if and only if it maps open sets (`Uᶜ ∈ 𝒞₁`) to open sets
(`(f '' U)ᶜ ∈ 𝒞₂`). -/
theorem isBasicOpen_ofClosureSystem_iff {X : Type u} {Y : Type v}
    (𝒞₁ : Order.ClosureSystem X) (h₁ : ∅ ∈ 𝒞₁)
    (𝒞₂ : Order.ClosureSystem Y) (h₂ : ∅ ∈ 𝒞₂) (hTD : IsTDClosureSystem 𝒞₂)
    (f : BasicContinuousMap (B0Space.ofClosureSystem 𝒞₁ h₁) (B0Space.ofClosureSystem 𝒞₂ h₂)) :
    f.IsBasicOpen ↔ ∀ U : Set X, Uᶜ ∈ 𝒞₁ → (f '' U)ᶜ ∈ 𝒞₂ := by
  simp only [BasicContinuousMap.isBasicOpen_iff,
    basicImage_eq_image_of_isTDClosureSystem 𝒞₂ h₂ hTD, B0Space.coe_openElem]
  refine ⟨fun h U hU ↦ ?_, fun h U ↦ ?_⟩
  · exact (mem_opens_ofClosureSystem_iff 𝒞₂ h₂ _).mp
      (h ⟨U, (mem_opens_ofClosureSystem_iff 𝒞₁ h₁ U).mpr hU⟩)
  · exact (mem_opens_ofClosureSystem_iff 𝒞₂ h₂ _).mpr
      (h U.1 ((mem_opens_ofClosureSystem_iff 𝒞₁ h₁ U.1).mp U.2))

/-- **Note 8.1(1) (part 4)**: For topological spaces where the codomain is $T_D$, a basic
continuous map between their closure-space b0-spaces is basic open if and only if it is an open
map (`IsOpenMap f`). -/
theorem isBasicOpen_ofTopologicalSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (hY : IsTDTopologicalSpace Y)
    (f : BasicContinuousMap
      (B0Space.ofClosureSystem (closedClosureSystem X) isClosed_empty)
      (B0Space.ofClosureSystem (closedClosureSystem Y) isClosed_empty)) :
    f.IsBasicOpen ↔ IsOpenMap f := by
  rw [isBasicOpen_ofClosureSystem_iff (closedClosureSystem X) isClosed_empty
    (closedClosureSystem Y) isClosed_empty
    ((isTDTopologicalSpace_iff_isTDClosureSystem Y).mp hY)]
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · exact isClosed_compl_iff.mp (h U (isClosed_compl_iff.mpr hU))
  · exact isClosed_compl_iff.mpr (h U (isClosed_compl_iff.mp hU))

end TDSpaces

/-! ### Coframe structure of `basicPreimage`, finitely generated open domains,
and `finOpenPreimage` -/

section FinGenOpens

namespace BasicContinuousMap

variable {S : B0Space.{u}} {T : B0Space.{v}}

/-- The basic preimage of any open domain `V : T.opens` is an open domain of `S`. -/
theorem basicPreimage_openElem (f : BasicContinuousMap S T) (V : T.opens) :
    (f.basicPreimage (T.openElem V) : Set S) ∈ S.opens := by
  rcases V.2 with ⟨C, hC⟩
  have hV : T.openElem V = T.openOfClosed C := Subtype.ext hC.symm
  rw [hV, f.basicPreimage_openOfClosed]
  exact ⟨f.closedPreimage C, rfl⟩

/-- **Theorem 6.1**: For any basic continuous map `f : BasicContinuousMap S T`, the basic preimage
`f.basicPreimage : T.Bd → S.Bd` is a `CoframeHom`. -/
@[expose] def basicPreimageCoframeHom (f : BasicContinuousMap S T) : CoframeHom T.Bd S.Bd where
  toFun := f.basicPreimage
  map_sup' := f.basicPreimage_sup
  map_bot' := f.basicPreimage_bot
  map_sInf' := f.basicPreimage_sInf

@[simp]
theorem coe_basicPreimageCoframeHom (f : BasicContinuousMap S T) :
    ⇑f.basicPreimageCoframeHom = f.basicPreimage := rfl

end BasicContinuousMap

namespace B0Space

/-- The set `𝒪^𝔣(S)` of *finitely generated open domains* of a b0-space `S`, formed as finite
joins of finite meets of open domains in `S.Bd`. -/
@[expose] def finGenOpens (S : B0Space.{u}) : Set S.Bd :=
  {M : S.Bd | ∃ (n : ℕ) (m : Fin n → ℕ) (U : ∀ i : Fin n, Fin (m i) → S.opens),
    M = ⨆ i : Fin n, ⨅ j : Fin (m i), S.openElem (U i j)}

/-- Unfolding formula for `B0Space.finGenOpens`. -/
theorem finGenOpens_def (S : B0Space.{u}) :
    S.finGenOpens = {M : S.Bd | ∃ (n : ℕ) (m : Fin n → ℕ) (U : ∀ i : Fin n, Fin (m i) → S.opens),
      M = ⨆ i : Fin n, ⨅ j : Fin (m i), S.openElem (U i j)} := rfl

@[simp, grind =]
theorem mem_finGenOpens_iff {S : B0Space.{u}} {M : S.Bd} :
    M ∈ S.finGenOpens ↔ ∃ (n : ℕ) (m : Fin n → ℕ) (U : ∀ i : Fin n, Fin (m i) → S.opens),
      M = ⨆ i : Fin n, ⨅ j : Fin (m i), S.openElem (U i j) := Iff.rfl

/-- `⊥` is a finitely generated open domain. -/
theorem bot_mem_finGenOpens (S : B0Space.{u}) : (⊥ : S.Bd) ∈ S.finGenOpens :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩

/-- `⊤` is a finitely generated open domain. -/
theorem top_mem_finGenOpens (S : B0Space.{u}) : (⊤ : S.Bd) ∈ S.finGenOpens :=
  ⟨1, fun _ ↦ 0, fun _ ↦ Fin.elim0, by simp⟩

/-- Every open domain `S.openElem U` is a finitely generated open domain. -/
theorem openElem_mem_finGenOpens (S : B0Space.{u}) (U : S.opens) :
    S.openElem U ∈ S.finGenOpens :=
  ⟨1, fun _ ↦ 1, fun _ _ ↦ U, by simp⟩

/-- `S.finGenOpens` is closed under binary joins `⊔`. -/
theorem sup_mem_finGenOpens {S : B0Space.{u}} {M₁ M₂ : S.Bd}
    (h₁ : M₁ ∈ S.finGenOpens) (h₂ : M₂ ∈ S.finGenOpens) :
    M₁ ⊔ M₂ ∈ S.finGenOpens := by
  rcases h₁ with ⟨n₁, m₁, U₁, rfl⟩
  rcases h₂ with ⟨n₂, m₂, U₂, rfl⟩
  let s : Fin (n₁ + n₂) → Σ d : ℕ, Fin d → S.opens := fun k ↦
    Sum.elim (fun i ↦ ⟨m₁ i, U₁ i⟩) (fun i ↦ ⟨m₂ i, U₂ i⟩) (finSumFinEquiv.symm k)
  have hs₁ : ∀ i : Fin n₁, s (finSumFinEquiv (Sum.inl i)) = ⟨m₁ i, U₁ i⟩ := fun i ↦ by
    dsimp only [s]
    rw [Equiv.symm_apply_apply, Sum.elim_inl]
  have hs₂ : ∀ j : Fin n₂, s (finSumFinEquiv (Sum.inr j)) = ⟨m₂ j, U₂ j⟩ := fun j ↦ by
    dsimp only [s]
    rw [Equiv.symm_apply_apply, Sum.elim_inr]
  refine ⟨n₁ + n₂, fun k ↦ (s k).1, fun k ↦ (s k).2, ?_⟩
  rw [← finSumFinEquiv.iSup_comp, iSup_sum]
  congr 1
  · refine iSup_congr fun i ↦ ?_
    dsimp only [Function.comp]
    rw [hs₁ i]
  · refine iSup_congr fun j ↦ ?_
    dsimp only [Function.comp]
    rw [hs₂ j]

private lemma iSup_fin_succ' {L : Type*} [CompleteLattice L] (n : ℕ) (a : Fin (n + 1) → L) :
    (⨆ i : Fin (n + 1), a i) = a 0 ⊔ ⨆ i : Fin n, a i.succ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le (Fin.cases le_sup_left fun i ↦ ?_)
    exact (le_iSup (fun j : Fin n ↦ a j.succ) i).trans le_sup_right
  · exact sup_le (le_iSup a 0) (iSup_le fun i ↦ le_iSup a i.succ)

private lemma iInf_fin_succ' {L : Type*} [CompleteLattice L] (n : ℕ) (a : Fin (n + 1) → L) :
    (⨅ i : Fin (n + 1), a i) = a 0 ⊓ ⨅ i : Fin n, a i.succ := by
  refine le_antisymm ?_ ?_
  · exact le_inf (iInf_le a 0) (le_iInf fun i ↦ iInf_le a i.succ)
  · refine le_iInf (Fin.cases inf_le_left fun i ↦ ?_)
    exact inf_le_right.trans (iInf_le (fun j : Fin n ↦ a j.succ) i)

private lemma iSup_fin_inf_left (S : B0Space.{u}) (n : ℕ) (a : Fin n → S.Bd) (b : S.Bd) :
    (⨆ i : Fin n, a i) ⊓ b = ⨆ i : Fin n, (a i ⊓ b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iSup_fin_succ', iSup_fin_succ', inf_sup_right, ih]

private lemma iSup_fin_inf_iSup_fin (S : B0Space.{u}) (n₁ n₂ : ℕ)
    (a : Fin n₁ → S.Bd) (b : Fin n₂ → S.Bd) :
    (⨆ i : Fin n₁, a i) ⊓ (⨆ j : Fin n₂, b j) =
      ⨆ k : Fin (n₁ * n₂), (a (finProdFinEquiv.symm k).1 ⊓ b (finProdFinEquiv.symm k).2) := by
  rw [iSup_fin_inf_left]
  simp_rw [inf_comm _ (⨆ j : Fin n₂, b j), iSup_fin_inf_left, inf_comm (b _)]
  rw [← finProdFinEquiv.iSup_comp, iSup_prod]
  simp

private lemma iInf_fin_inf_iInf_fin {L : Type*} [CompleteLattice L]
    (m₁ m₂ : ℕ) (a : Fin m₁ → L) (b : Fin m₂ → L) :
    (⨅ j₁ : Fin m₁, a j₁) ⊓ (⨅ j₂ : Fin m₂, b j₂) =
      ⨅ k : Fin (m₁ + m₂), Sum.elim a b (finSumFinEquiv.symm k) := by
  rw [← finSumFinEquiv.iInf_comp, iInf_sum]
  simp

/-- `S.finGenOpens` is closed under binary meets `⊓`. -/
theorem inf_mem_finGenOpens {S : B0Space.{u}} {M₁ M₂ : S.Bd}
    (h₁ : M₁ ∈ S.finGenOpens) (h₂ : M₂ ∈ S.finGenOpens) :
    M₁ ⊓ M₂ ∈ S.finGenOpens := by
  rcases h₁ with ⟨n₁, m₁, U₁, rfl⟩
  rcases h₂ with ⟨n₂, m₂, U₂, rfl⟩
  let idx : Fin (n₁ * n₂) → Fin n₁ × Fin n₂ := finProdFinEquiv.symm
  refine ⟨n₁ * n₂, fun k ↦ m₁ (idx k).1 + m₂ (idx k).2,
    fun k j ↦ Sum.elim (U₁ (idx k).1) (U₂ (idx k).2) (finSumFinEquiv.symm j), ?_⟩
  rw [iSup_fin_inf_iSup_fin]
  refine iSup_congr fun k ↦ ?_
  have h1 := iInf_fin_inf_iInf_fin (m₁ (idx k).1) (m₂ (idx k).2)
    (fun j ↦ S.openElem (U₁ (idx k).1 j)) (fun j ↦ S.openElem (U₂ (idx k).2 j))
  rw [h1]
  refine iInf_congr fun j ↦ ?_
  rcases h : finSumFinEquiv.symm j with j₁ | j₂ <;> simp [h]

/-- Minimality: any subset of `S.Bd` containing `S.openElem` and closed under `⊥`, `⊤`, `⊔`, `⊓`
contains `S.finGenOpens`. -/
theorem finGenOpens_subset_of_closed {S : B0Space.{u}} {K : Set S.Bd}
    (hopen : ∀ U : S.opens, S.openElem U ∈ K)
    (hbot : (⊥ : S.Bd) ∈ K) (htop : (⊤ : S.Bd) ∈ K)
    (hsup : ∀ a ∈ K, ∀ b ∈ K, a ⊔ b ∈ K)
    (hinf : ∀ a ∈ K, ∀ b ∈ K, a ⊓ b ∈ K) :
    S.finGenOpens ⊆ K := by
  have hiInf : ∀ (m : ℕ) (U : Fin m → S.opens), (⨅ j : Fin m, S.openElem (U j)) ∈ K := by
    intro m
    induction m with
    | zero => intro _; simpa using htop
    | succ m ih =>
      intro U
      rw [iInf_fin_succ']
      exact hinf _ (hopen (U 0)) _ (ih fun j ↦ U j.succ)
  have hiSup : ∀ (n : ℕ) (f : Fin n → S.Bd), (∀ i, f i ∈ K) → (⨆ i : Fin n, f i) ∈ K := by
    intro n
    induction n with
    | zero => intro _ _; simpa using hbot
    | succ n ih =>
      intro f hf
      rw [iSup_fin_succ']
      exact hsup _ (hf 0) _ (ih (fun i ↦ f i.succ) fun i ↦ hf i.succ)
  rintro _ ⟨n, m, U, rfl⟩
  exact hiSup n _ fun i ↦ hiInf (m i) (U i)

/-- The bounded distributive lattice structure on `S.finGenOpens` inherited from `S.Bd`. -/
instance instDistribLatticeFinGenOpens (S : B0Space.{u}) : DistribLattice S.finGenOpens where
  sup a b := ⟨a.1 ⊔ b.1, sup_mem_finGenOpens a.2 b.2⟩
  le_sup_left a b := (le_sup_left : a.1 ≤ a.1 ⊔ b.1)
  le_sup_right a b := (le_sup_right : b.1 ≤ a.1 ⊔ b.1)
  sup_le a b c h₁ h₂ := (sup_le h₁ h₂ : a.1 ⊔ b.1 ≤ c.1)
  inf a b := ⟨a.1 ⊓ b.1, inf_mem_finGenOpens a.2 b.2⟩
  inf_le_left a b := (inf_le_left : a.1 ⊓ b.1 ≤ a.1)
  inf_le_right a b := (inf_le_right : a.1 ⊓ b.1 ≤ b.1)
  le_inf a b c h₁ h₂ := (le_inf h₁ h₂ : a.1 ≤ b.1 ⊓ c.1)
  le_sup_inf x y z := le_sup_inf (x := x.1) (y := y.1) (z := z.1)

/-- The bounded order structure on `S.finGenOpens` inherited from `S.Bd`. -/
instance instBoundedOrderFinGenOpens (S : B0Space.{u}) : BoundedOrder S.finGenOpens where
  top := ⟨⊤, top_mem_finGenOpens S⟩
  le_top a := (le_top : a.1 ≤ ⊤)
  bot := ⟨⊥, bot_mem_finGenOpens S⟩
  bot_le a := (bot_le : ⊥ ≤ a.1)

@[simp]
theorem coe_bot_finGenOpens (S : B0Space.{u}) : ((⊥ : S.finGenOpens) : S.Bd) = ⊥ := rfl

@[simp]
theorem coe_top_finGenOpens (S : B0Space.{u}) : ((⊤ : S.finGenOpens) : S.Bd) = ⊤ := rfl

@[simp]
theorem coe_sup_finGenOpens (S : B0Space.{u}) (a b : S.finGenOpens) :
    ((a ⊔ b : S.finGenOpens) : S.Bd) = (a : S.Bd) ⊔ (b : S.Bd) := rfl

@[simp]
theorem coe_inf_finGenOpens (S : B0Space.{u}) (a b : S.finGenOpens) :
    ((a ⊓ b : S.finGenOpens) : S.Bd) = (a : S.Bd) ⊓ (b : S.Bd) := rfl

end B0Space

namespace BasicContinuousMap

variable {S : B0Space.{u}} {T : B0Space.{v}}

/-- `f.basicPreimage` maps finitely generated open domains of `T` into `S.finGenOpens`. -/
theorem basicPreimage_mem_finGenOpens (f : BasicContinuousMap S T) {K : T.Bd}
    (hK : K ∈ T.finGenOpens) : f.basicPreimage K ∈ S.finGenOpens := by
  refine T.finGenOpens_subset_of_closed
    (K := {M : T.Bd | f.basicPreimage M ∈ S.finGenOpens}) ?_ ?_ ?_ ?_ ?_ hK
  · intro V
    change f.basicPreimage (T.openElem V) ∈ S.finGenOpens
    have hV : f.basicPreimage (T.openElem V) =
        S.openElem ⟨(f.basicPreimage (T.openElem V) : Set S), f.basicPreimage_openElem V⟩ := rfl
    rw [hV]
    exact S.openElem_mem_finGenOpens _
  · change f.basicPreimage (⊥ : T.Bd) ∈ S.finGenOpens
    rw [f.basicPreimage_bot]
    exact S.bot_mem_finGenOpens
  · change f.basicPreimage (⊤ : T.Bd) ∈ S.finGenOpens
    have htop : f.basicPreimage (⊤ : T.Bd) = ⊤ := map_top f.basicPreimageCoframeHom
    rw [htop]
    exact S.top_mem_finGenOpens
  · intro a ha b hb
    change f.basicPreimage (a ⊔ b) ∈ S.finGenOpens
    rw [f.basicPreimage_sup]
    exact S.sup_mem_finGenOpens ha hb
  · intro a ha b hb
    change f.basicPreimage (a ⊓ b) ∈ S.finGenOpens
    have hinf : f.basicPreimage (a ⊓ b) = f.basicPreimage a ⊓ f.basicPreimage b :=
      map_inf f.basicPreimageCoframeHom a b
    rw [hinf]
    exact S.inf_mem_finGenOpens ha hb

/-- The finite open restriction `f_←^{𝔣𝔬} : T.finGenOpens → S.finGenOpens` of `f.basicPreimage`. -/
@[expose] def finOpenPreimage (f : BasicContinuousMap S T) (V : T.finGenOpens) : S.finGenOpens :=
  ⟨f.basicPreimage V.1, f.basicPreimage_mem_finGenOpens V.2⟩

/-- Unfolding formula for `BasicContinuousMap.finOpenPreimage`. -/
theorem finOpenPreimage_def (f : BasicContinuousMap S T) :
    f.finOpenPreimage = fun V : T.finGenOpens ↦
      ⟨f.basicPreimage V.1, f.basicPreimage_mem_finGenOpens V.2⟩ := rfl

@[simp, grind =]
theorem coe_finOpenPreimage (f : BasicContinuousMap S T) (V : T.finGenOpens) :
    (f.finOpenPreimage V : S.Bd) = f.basicPreimage V.1 := rfl

/-- `f.finOpenPreimage` is monotone. -/
theorem finOpenPreimage_mono (f : BasicContinuousMap S T) : Monotone f.finOpenPreimage :=
  fun _ _ h ↦ f.basicPreimage_mono h

/-- `f.finOpenPreimage` preserves `⊥`. -/
@[simp]
theorem finOpenPreimage_bot (f : BasicContinuousMap S T) :
    f.finOpenPreimage ⊥ = ⊥ := by
  apply Subtype.ext
  rw [coe_finOpenPreimage, B0Space.coe_bot_finGenOpens, B0Space.coe_bot_finGenOpens]
  exact f.basicPreimage_bot

/-- `f.finOpenPreimage` preserves `⊤`. -/
@[simp]
theorem finOpenPreimage_top (f : BasicContinuousMap S T) :
    f.finOpenPreimage ⊤ = ⊤ := by
  apply Subtype.ext
  rw [coe_finOpenPreimage, B0Space.coe_top_finGenOpens, B0Space.coe_top_finGenOpens]
  exact map_top f.basicPreimageCoframeHom

/-- `f.finOpenPreimage` preserves binary joins `⊔`. -/
@[simp]
theorem finOpenPreimage_sup (f : BasicContinuousMap S T) (U V : T.finGenOpens) :
    f.finOpenPreimage (U ⊔ V) = f.finOpenPreimage U ⊔ f.finOpenPreimage V := by
  apply Subtype.ext
  rw [coe_finOpenPreimage, B0Space.coe_sup_finGenOpens, B0Space.coe_sup_finGenOpens,
    coe_finOpenPreimage, coe_finOpenPreimage]
  exact f.basicPreimage_sup U.1 V.1

/-- `f.finOpenPreimage` preserves binary meets `⊓`. -/
@[simp]
theorem finOpenPreimage_inf (f : BasicContinuousMap S T) (U V : T.finGenOpens) :
    f.finOpenPreimage (U ⊓ V) = f.finOpenPreimage U ⊓ f.finOpenPreimage V := by
  apply Subtype.ext
  rw [coe_finOpenPreimage, B0Space.coe_inf_finGenOpens, B0Space.coe_inf_finGenOpens,
    coe_finOpenPreimage, coe_finOpenPreimage]
  exact map_inf f.basicPreimageCoframeHom U.1 V.1

end BasicContinuousMap

end FinGenOpens

/-! ### Remark 8.2 and Lemma 8.3: Complement residuation and the Frobenius condition -/

section Frobenius

/-- **Remark 8.2**: In any bounded distributive lattice `L`, if `c'` is a complement of `c`, then
`a ≤ b ⊔ c' ↔ a ⊓ c ≤ b`. -/
theorem isCompl_inf_le_iff_le_sup {L : Type*} [DistribLattice L] [BoundedOrder L]
    {a b c c' : L} (hc : IsCompl c c') :
    a ≤ b ⊔ c' ↔ a ⊓ c ≤ b := by
  rw [inf_comm a c, sup_comm b c']
  exact (B0Space.isCompl_residuation_distrib hc a b).symm

private lemma isCompl_inf_sup_distrib {L : Type*} [DistribLattice L] [BoundedOrder L]
    {a a' b b' : L} (ha : IsCompl a a') (hb : IsCompl b b') :
    IsCompl (a ⊓ b) (a' ⊔ b') := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · calc
      (a ⊓ b) ⊓ (a' ⊔ b') = ((a ⊓ b) ⊓ a') ⊔ ((a ⊓ b) ⊓ b') := inf_sup_left (a ⊓ b) a' b'
      _ = ((a ⊓ a') ⊓ b) ⊔ (a ⊓ (b ⊓ b')) := by rw [inf_right_comm a b a', inf_assoc a b b']
      _ = ⊥ := by rw [ha.inf_eq_bot, hb.inf_eq_bot, bot_inf_eq, inf_bot_eq, bot_sup_eq]
  · calc
      (a ⊓ b) ⊔ (a' ⊔ b') = (a ⊔ (a' ⊔ b')) ⊓ (b ⊔ (a' ⊔ b')) := sup_inf_right a b (a' ⊔ b')
      _ = ((a ⊔ a') ⊔ b') ⊓ ((b ⊔ b') ⊔ a') := by
        rw [sup_assoc a a' b', sup_left_comm b a' b', sup_comm a' (b ⊔ b')]
      _ = ⊤ := by rw [ha.sup_eq_top, hb.sup_eq_top, top_sup_eq, top_sup_eq, top_inf_eq]

private lemma isCompl_iInf_iSup_fin (S : B0Space.{u}) (n : ℕ) (a a' : Fin n → S.Bd)
    (ha : ∀ i, IsCompl (a i) (a' i)) :
    IsCompl (⨅ i : Fin n, a i) (⨆ i : Fin n, a' i) := by
  induction n with
  | zero => simp [isCompl_top_bot]
  | succ n ih =>
    rw [B0Space.iInf_fin_succ', B0Space.iSup_fin_succ']
    exact isCompl_inf_sup_distrib (ha 0)
      (ih (fun i ↦ a i.succ) (fun i ↦ a' i.succ) fun i ↦ ha i.succ)

private lemma exists_isCompl_iInf_opens (T : B0Space.{v}) (n : ℕ) (V : Fin n → T.opens) :
    ∃ V' : T.Bd, IsCompl (⨅ i : Fin n, T.openElem (V i)) V' := by
  let C : Fin n → T.closeds := fun i ↦ Classical.choose (V i).2
  have hV : ∀ i : Fin n, T.openElem (V i) = T.openOfClosed (C i) := fun i ↦
    Subtype.ext (Classical.choose_spec (V i).2).symm
  refine ⟨⨆ i : Fin n, T.closedElem (C i), ?_⟩
  simp_rw [hV]
  exact isCompl_iInf_iSup_fin T n _ _ fun i ↦ (T.isCompl_openOfClosed (C i)).symm

private lemma basicImage_inf_basicPreimage_of_isCompl {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) (M : S.Bd) {V V' : T.Bd} (hV : IsCompl V V') :
    f.basicImage (M ⊓ f.basicPreimage V) = f.basicImage M ⊓ V := by
  refine le_antisymm ?_ ?_
  · exact le_inf (f.basicImage_mono inf_le_left)
      ((f.basicImage_mono inf_le_right).trans (f.basicImage_galoisConnection.l_u_le V))
  · rw [← isCompl_inf_le_iff_le_sup hV]
    have hcomplS : IsCompl (f.basicPreimage V) (f.basicPreimage V') :=
      f.basicPreimage_map_isCompl hV
    have hM : M ≤ (M ⊓ f.basicPreimage V) ⊔ f.basicPreimage V' := by
      rw [sup_inf_right, hcomplS.sup_eq_top, inf_top_eq]
      exact le_sup_left
    calc
      f.basicImage M ≤ f.basicImage ((M ⊓ f.basicPreimage V) ⊔ f.basicPreimage V') :=
        f.basicImage_mono hM
      _ = f.basicImage (M ⊓ f.basicPreimage V) ⊔ f.basicImage (f.basicPreimage V') :=
        f.basicImage_galoisConnection.l_sup
      _ ≤ f.basicImage (M ⊓ f.basicPreimage V) ⊔ V' :=
        sup_le_sup_left (f.basicImage_galoisConnection.l_u_le V') _

/-- **Lemma 8.3**: For any basic continuous map `f : BasicContinuousMap S T`, `U : S.opens`,
`n : ℕ`, and `V : Fin n → T.opens`, the Frobenius identity
`f.basicImage (S.openElem U ⊓ f.basicPreimage (⨅ i, T.openElem (V i))) =
  f.basicImage (S.openElem U) ⊓ ⨅ i, T.openElem (V i)` holds. -/
theorem BasicContinuousMap.basicImage_inf_basicPreimage_iInf_opens {S : B0Space.{u}}
    {T : B0Space.{v}} (f : BasicContinuousMap S T) (U : S.opens) (n : ℕ) (V : Fin n → T.opens) :
    f.basicImage (S.openElem U ⊓ f.basicPreimage (⨅ i : Fin n, T.openElem (V i))) =
      f.basicImage (S.openElem U) ⊓ (⨅ i : Fin n, T.openElem (V i)) := by
  rcases exists_isCompl_iInf_opens T n V with ⟨V', hV⟩
  exact basicImage_inf_basicPreimage_of_isCompl f (S.openElem U) hV

/-- Special case of **Lemma 8.3** for a single open domain `V : T.opens`. -/
theorem BasicContinuousMap.basicImage_inf_basicPreimage_openElem {S : B0Space.{u}}
    {T : B0Space.{v}} (f : BasicContinuousMap S T) (U : S.opens) (V : T.opens) :
    f.basicImage (S.openElem U ⊓ f.basicPreimage (T.openElem V)) =
      f.basicImage (S.openElem U) ⊓ T.openElem V := by
  have h := f.basicImage_inf_basicPreimage_iInf_opens U 1 (fun _ ↦ V)
  simpa using h

end Frobenius

/-! ### Theorem 8.4: Joyal–Tierney characterization of basic open maps -/

section JoyalTierney

/-- Helper: any finite meet of open domains belongs to `T.finGenOpens`. -/
theorem iInf_opens_mem_finGenOpens (T : B0Space.{v}) (n : ℕ) (V : Fin n → T.opens) :
    (⨅ i : Fin n, T.openElem (V i)) ∈ T.finGenOpens :=
  ⟨1, fun _ ↦ n, fun _ ↦ V, by simp⟩

private lemma iSup_openOfClosed_mem_finGenOpens (T : B0Space.{v}) (m : ℕ) (D : Fin m → T.closeds) :
    (⨆ j : Fin m, T.openOfClosed (D j)) ∈ T.finGenOpens := by
  let W : Fin m → T.opens := fun j ↦ ⟨(T.openOfClosed (D j) : Set T), ⟨D j, rfl⟩⟩
  refine ⟨m, fun _ ↦ 1, fun j _ ↦ W j, ?_⟩
  simp only [iInf_unique]
  rfl

/-- **Theorem 8.4 (Joyal–Tierney characterization of basic open maps)**: Let `S` be a b0-space
such that `S.opens` is closed under finite meets (`Λ^𝔣 𝒪(S) = 𝒪(S)`), and let `T` be an arbitrary
b0-space. A basic continuous map `f : BasicContinuousMap S T` is a basic open map if and only if
`f.finOpenPreimage` admits a left adjoint `h : S.finGenOpens → T.finGenOpens` sending open
domains to open domains and satisfying the Frobenius condition on `U ⊓ f_←[⨅ i, V i]`. -/
theorem isBasicOpen_iff_exists_leftAdjoint_finOpenPreimage {S : B0Space.{u}} {T : B0Space.{v}}
    (hS : ∀ (n : ℕ) (U : Fin n → S.opens),
      ((⨅ i : Fin n, S.openElem (U i) : S.Bd) : Set S) ∈ S.opens)
    (f : BasicContinuousMap S T) :
    f.IsBasicOpen ↔
      ∃ h : S.finGenOpens → T.finGenOpens,
        GaloisConnection h f.finOpenPreimage ∧
        (∀ U : S.opens, ((h ⟨S.openElem U, S.openElem_mem_finGenOpens U⟩ : T.Bd) : Set T) ∈
          T.opens) ∧
        (∀ (U : S.opens) (n : ℕ) (V : Fin n → T.opens),
          (h ⟨S.openElem U ⊓ f.basicPreimage (⨅ i : Fin n, T.openElem (V i)),
            S.inf_mem_finGenOpens (S.openElem_mem_finGenOpens U)
              (f.basicPreimage_mem_finGenOpens (iInf_opens_mem_finGenOpens T n V))⟩ : T.Bd) =
            (h ⟨S.openElem U, S.openElem_mem_finGenOpens U⟩ : T.Bd) ⊓
              (⨅ i : Fin n, T.openElem (V i))) := by
  refine ⟨fun hf ↦ ?_, fun ⟨h, hgc, hopen, hfrob⟩ ↦ ?_⟩
  · have hmemT : ∀ M ∈ S.finGenOpens, f.basicImage M ∈ T.finGenOpens := by
      rintro _ ⟨n, m, U, rfl⟩
      induction n with
      | zero =>
        rw [iSup_of_empty, f.basicImage_galoisConnection.l_bot]
        exact T.bot_mem_finGenOpens
      | succ n ih =>
        rw [B0Space.iSup_fin_succ', f.basicImage_galoisConnection.l_sup]
        let W₀ : S.opens :=
          ⟨((⨅ j : Fin (m 0), S.openElem (U 0 j) : S.Bd) : Set S), hS (m 0) (U 0)⟩
        have hW₀ : (⨅ j : Fin (m 0), S.openElem (U 0 j)) = S.openElem W₀ := rfl
        rw [hW₀]
        have hhead : f.basicImage (S.openElem W₀) ∈ T.finGenOpens := by
          have heq : f.basicImage (S.openElem W₀) =
              T.openElem ⟨(f.basicImage (S.openElem W₀) : Set T), hf W₀⟩ := rfl
          rw [heq]
          exact T.openElem_mem_finGenOpens _
        exact T.sup_mem_finGenOpens hhead (ih (fun i ↦ m i.succ) (fun i ↦ U i.succ))
    refine ⟨fun M ↦ ⟨f.basicImage M.1, hmemT M.1 M.2⟩, ?_, fun U ↦ hf U, ?_⟩
    · intro M K
      exact f.basicImage_galoisConnection M.1 K.1
    · intro U n V
      exact f.basicImage_inf_basicPreimage_iInf_opens U n V
  · intro U
    let Uf : S.finGenOpens := ⟨S.openElem U, S.openElem_mem_finGenOpens U⟩
    have hle₁ : f.basicImage (S.openElem U) ≤ (h Uf : T.Bd) :=
      f.basicImage_galoisConnection.l_le (hgc.le_u_l Uf)
    have hle₂ : (h Uf : T.Bd) ≤ f.basicImage (S.openElem U) := by
      rcases T.basis_generates' (f.basicImage (S.openElem U)) with ⟨ι, m, C, D, hgen⟩
      rw [hgen]
      refine le_iInf fun i ↦ ?_
      have himg_le : f.basicImage (S.openElem U) ≤
          ⨆ j : Fin (m i), T.basisElem (C i j) (D i j) := by
        rw [hgen]
        exact iInf_le _ i
      have hdecomp : (⨆ j : Fin (m i), T.basisElem (C i j) (D i j)) =
          (⨆ j : Fin (m i), T.openOfClosed (D i j)) ⊔
            (⨆ j : Fin (m i), T.closedElem (C i j)) := by
        simp_rw [B0Space.basisElem_def]
        rw [iSup_sup_eq, sup_comm]
      let W : T.finGenOpens :=
        ⟨⨆ j : Fin (m i), T.openOfClosed (D i j), iSup_openOfClosed_mem_finGenOpens T (m i) (D i)⟩
      let V : Fin (m i) → T.opens := fun j ↦
        ⟨(T.openOfClosed (C i j) : Set T), ⟨C i j, rfl⟩⟩
      let Vinf : T.Bd := ⨅ j : Fin (m i), T.openElem (V j)
      let V' : T.Bd := ⨆ j : Fin (m i), T.closedElem (C i j)
      have hcomplV : IsCompl Vinf V' := by
        have hVeq : ∀ j : Fin (m i), T.openElem (V j) = T.openOfClosed (C i j) := fun _ ↦ rfl
        simp_rw [Vinf, hVeq]
        exact isCompl_iInf_iSup_fin T (m i) _ _ fun j ↦ (T.isCompl_openOfClosed (C i j)).symm
      rw [hdecomp] at himg_le ⊢
      rw [isCompl_inf_le_iff_le_sup hcomplV] at himg_le ⊢
      rw [← f.basicImage_inf_basicPreimage_iInf_opens U (m i) V] at himg_le
      have hsub : ⟨S.openElem U ⊓ f.basicPreimage Vinf,
          S.inf_mem_finGenOpens (S.openElem_mem_finGenOpens U)
            (f.basicPreimage_mem_finGenOpens (iInf_opens_mem_finGenOpens T (m i) V))⟩ ≤
          f.finOpenPreimage W :=
        (f.basicImage_galoisConnection _ W.1).mp himg_le
      have hh : (h ⟨S.openElem U ⊓ f.basicPreimage Vinf,
          S.inf_mem_finGenOpens (S.openElem_mem_finGenOpens U)
            (f.basicPreimage_mem_finGenOpens (iInf_opens_mem_finGenOpens T (m i) V))⟩ : T.Bd) ≤
          W.1 :=
        (hgc _ W).mpr hsub
      rwa [hfrob U (m i) V] at hh
    have heq : f.basicImage (S.openElem U) = (h Uf : T.Bd) := le_antisymm hle₁ hle₂
    rw [heq]
    exact hopen U

end JoyalTierney

/-! ### Remark 8.5: Counterexample showing necessity of `Λ^𝔣 𝒪(S) = 𝒪(S)` -/

section CounterexampleRemark85

/-- The closure system `𝔍_p(B)` of all principal ideals `{↓u | u : B}` of a finite Boolean
algebra `B`. -/
def principalIdealClosureSystem (B : Type u) [BooleanAlgebra B] [Fintype B] :
    Order.ClosureSystem B :=
  Order.ClosureSystem.mk (Set.range (Set.Iic : B → Set B)) ⟨⊤, Set.Iic_top⟩ fun S hS ↦ by
    have hSfin : S.Finite := Set.toFinite S
    revert hS
    refine Set.Finite.induction_on S hSfin ?_ ?_
    · intro _
      rw [Set.sInter_empty]
      exact ⟨⊤, Set.Iic_top⟩
    · intro A S' _ _ ih hS
      rw [Set.sInter_insert]
      rcases hS (Set.mem_insert A S') with ⟨u, hu⟩
      rcases ih (fun B' hB' ↦ hS (Set.mem_insert_of_mem A hB')) with ⟨v, hv⟩
      rw [← hu, ← hv, Set.Iic_inter_Iic]
      exact ⟨u ⊓ v, rfl⟩

/-- Order isomorphism `B ≃o principalIdealClosureSystem B` sending `u` to `↓u`. -/
noncomputable def principalIdealOrderIso (B : Type u) [BooleanAlgebra B] [Fintype B] :
    B ≃o principalIdealClosureSystem B where
  toFun u := ⟨Set.Iic u, ⟨u, rfl⟩⟩
  invFun A := A.2.choose
  left_inv u := Set.Iic_inj.mp (Set.mem_range.mp ⟨u, rfl⟩).choose_spec
  right_inv A := Subtype.ext A.2.choose_spec
  map_rel_iff' := Set.Iic_subset_Iic

private lemma principalIdealOrderIso_isCompl (B : Type u) [BooleanAlgebra B] [Fintype B] (u : B) :
    IsCompl (principalIdealOrderIso B u) (principalIdealOrderIso B uᶜ) :=
  (principalIdealOrderIso B).isCompl_iff.mp isCompl_compl

/-- Any finite Boolean algebra `B` equipped with a subset `F : Set B` whose elements `a ⊔ bᶜ`
cover `B` forms a b0-space `(B, {↓a | a ∈ F}, 𝔍_p(B))`. -/
noncomputable abbrev B0Space.ofPrincipalIdealBooleanAlgebra (B : Type u) [BooleanAlgebra B]
    [Fintype B] (F : Set B) (hgen : ∀ u : B, ∃ a ∈ F, ∃ b ∈ F, a ⊔ bᶜ = u) : B0Space.{u} where
  Carrier := B
  closeds := Set.Iic '' F
  basicDomains := principalIdealClosureSystem B
  closeds_subset := by
    rintro _ ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  inf_sup_left a b c := (principalIdealOrderIso B).symm.injective (by
    simp only [map_inf, map_sup]
    exact _root_.inf_sup_left _ _ _)
  exists_isCompl_closed C := by
    let u := (principalIdealOrderIso B).symm ⟨C.1, by rcases C.2 with ⟨a, _, ha⟩; exact ⟨a, ha⟩⟩
    refine ⟨principalIdealOrderIso B uᶜ, ?_⟩
    have hC : (⟨C.1, by rcases C.2 with ⟨a, _, ha⟩; exact ⟨a, ha⟩⟩ :
        principalIdealClosureSystem B) = principalIdealOrderIso B u :=
      ((principalIdealOrderIso B).apply_symm_apply _).symm
    rw [hC]
    exact principalIdealOrderIso_isCompl B u
  basis_generates M := by
    rcases M.2 with ⟨u, hu⟩
    rcases hgen u with ⟨a, ha, b, hb, hab⟩
    let ca : Set.Iic '' F := ⟨Set.Iic a, ⟨a, ha, rfl⟩⟩
    let cb : Set.Iic '' F := ⟨Set.Iic b, ⟨b, hb, rfl⟩⟩
    refine ⟨{M.1}, ?_, Set.sInter_singleton M.1⟩
    rintro _ rfl
    refine ⟨1, fun _ ↦ ca, fun _ ↦ cb, ?_⟩
    simp only [iSup_unique]
    rw [← hu]
    have hb_eq : (⟨cb.1, ⟨b, rfl⟩⟩ : principalIdealClosureSystem B) =
        principalIdealOrderIso B b := rfl
    have hcompl_b : IsCompl (⟨cb.1, ⟨b, rfl⟩⟩ : principalIdealClosureSystem B)
        (principalIdealOrderIso B bᶜ) :=
      hb_eq ▸ principalIdealOrderIso_isCompl B b
    let hex : ∃ O : principalIdealClosureSystem B,
        IsCompl (⟨cb.1, ⟨b, rfl⟩⟩ : principalIdealClosureSystem B) O :=
      ⟨principalIdealOrderIso B bᶜ, hcompl_b⟩
    have hcompl_B : IsCompl b ((principalIdealOrderIso B).symm hex.choose) := by
      rw [(principalIdealOrderIso B).isCompl_iff, (principalIdealOrderIso B).apply_symm_apply]
      exact hex.choose_spec
    have huniq_B : (principalIdealOrderIso B).symm hex.choose = bᶜ :=
      (isCompl_compl.right_unique hcompl_B).symm
    have huniq : hex.choose = principalIdealOrderIso B bᶜ := by
      rw [← huniq_B, (principalIdealOrderIso B).apply_symm_apply]
    change Set.Iic u = ((principalIdealOrderIso B a ⊔ hex.choose :
      principalIdealClosureSystem B) : Set B)
    rw [huniq, ← (principalIdealOrderIso B).map_sup, hab]
    rfl

/-- The open complement of a closed principal ideal `↓u` in `ofPrincipalIdealBooleanAlgebra` is
`↓(uᶜ)`. -/
theorem openOfClosed_ofPrincipalIdeal_eq {B : Type u} [BooleanAlgebra B] [Fintype B]
    {F : Set B} {hgen : ∀ u : B, ∃ a ∈ F, ∃ b ∈ F, a ⊔ bᶜ = u}
    (C : (B0Space.ofPrincipalIdealBooleanAlgebra B F hgen).closeds) (u : B)
    (hCu : C.1 = Set.Iic u) :
    ((B0Space.ofPrincipalIdealBooleanAlgebra B F hgen).openOfClosed C : Set B) = Set.Iic uᶜ := by
  have h1 : (B0Space.ofPrincipalIdealBooleanAlgebra B F hgen).closedElem C =
      principalIdealOrderIso B u := Subtype.ext hCu
  have hcompl : IsCompl ((B0Space.ofPrincipalIdealBooleanAlgebra B F hgen).closedElem C)
      (principalIdealOrderIso B uᶜ) :=
    h1 ▸ principalIdealOrderIso_isCompl B u
  exact congrArg Subtype.val
    ((B0Space.ofPrincipalIdealBooleanAlgebra B F hgen).openOfClosed_eq_of_isCompl hcompl)

/-- The bottom basic domain of `principalIdealClosureSystem B` is `↓⊥ = {⊥}`. -/
theorem bot_ofPrincipalIdeal_eq {B : Type u} [BooleanAlgebra B] [Fintype B] :
    ((⊥ : principalIdealClosureSystem B) : Set B) = Set.Iic (⊥ : B) := by
  apply Set.Subset.antisymm
  · intro x hx
    exact hx (Set.Iic (⊥ : B)) ⟨⟨Set.Iic (⊥ : B), ⟨⊥, rfl⟩⟩, Set.mem_univ _, rfl⟩
  · intro x hx
    rw [Set.mem_Iic, le_bot_iff] at hx
    subst hx
    rintro _ ⟨u, _, rfl⟩
    obtain ⟨w, hw⟩ := u.2
    rw [← hw]
    exact bot_le

/-- The 8-element Boolean algebra `B₁` from Remark 8.5, realized as `Bool × Bool × Bool`. -/
abbrev CounterexampleB1 : Type := Bool × Bool × Bool

/-- The 4-element Boolean algebra `B₂` from Remark 8.5, realized as `Bool × Bool`. -/
abbrev CounterexampleB2 : Type := Bool × Bool

/-- Element `0` of `B₁`. -/
def b1Zero : CounterexampleB1 := (false, false, false)

/-- Atom `a` of `B₁`. -/
def b1A : CounterexampleB1 := (true, false, false)

/-- Atom `b` of `B₁`. -/
def b1B : CounterexampleB1 := (false, true, false)

/-- Atom `c` of `B₁`. -/
def b1C : CounterexampleB1 := (false, false, true)

/-- Coatom `d = a ⊔ b` of `B₁`. -/
def b1D : CounterexampleB1 := (true, true, false)

/-- Coatom `e = a ⊔ c` of `B₁`. -/
def b1E : CounterexampleB1 := (true, false, true)

/-- Coatom `f = b ⊔ c` of `B₁`. -/
def b1F : CounterexampleB1 := (false, true, true)

/-- Top element `1` of `B₁`. -/
def b1One : CounterexampleB1 := (true, true, true)

/-- Element `0` of `B₂`. -/
def b2Zero : CounterexampleB2 := (false, false)

/-- Atom `x` of `B₂`. -/
def b2X : CounterexampleB2 := (true, false)

/-- Atom `y` of `B₂`. -/
def b2Y : CounterexampleB2 := (false, true)

/-- Top element `1` of `B₂`. -/
def b2One : CounterexampleB2 := (true, true)

/-- The generating Finset `{0, a, b, c, 1}` of `B₁` in Remark 8.5. -/
def counterexampleGen₁ : Finset CounterexampleB1 := {b1Zero, b1A, b1B, b1C, b1One}

/-- The generating Finset `{0, y, 1}` of `B₂` in Remark 8.5. -/
def counterexampleGen₂ : Finset CounterexampleB2 := {b2Zero, b2Y, b2One}

/-- Every element of `B₁` has the form `a ⊔ bᶜ` with `a, b ∈ counterexampleGen₁`. -/
theorem counterexampleGen₁_spec :
    ∀ u : CounterexampleB1,
      ∃ a ∈ (counterexampleGen₁ : Set CounterexampleB1),
        ∃ b ∈ (counterexampleGen₁ : Set CounterexampleB1), a ⊔ bᶜ = u := by
  decide

/-- Every element of `B₂` has the form `a ⊔ bᶜ` with `a, b ∈ counterexampleGen₂`. -/
theorem counterexampleGen₂_spec :
    ∀ u : CounterexampleB2,
      ∃ a ∈ (counterexampleGen₂ : Set CounterexampleB2),
        ∃ b ∈ (counterexampleGen₂ : Set CounterexampleB2), a ⊔ bᶜ = u := by
  decide

/-- The b0-space `(B₁, {↓0, ↓a, ↓b, ↓c, ↓1}, 𝔍_p(B₁))` from Remark 8.5. -/
noncomputable abbrev counterexampleSpace₁ : B0Space.{0} :=
  B0Space.ofPrincipalIdealBooleanAlgebra CounterexampleB1 counterexampleGen₁ counterexampleGen₁_spec

/-- The b0-space `(B₂, {↓0, ↓y, ↓1}, 𝔍_p(B₂))` from Remark 8.5. -/
noncomputable abbrev counterexampleSpace₂ : B0Space.{0} :=
  B0Space.ofPrincipalIdealBooleanAlgebra CounterexampleB2 counterexampleGen₂ counterexampleGen₂_spec

/-- The underlying map `g : B₁ → B₂` of Remark 8.5 (`g 0 = 0`, `g b = y`, `g a = g c = g e = x`,
`g d = g f = g 1 = 1`). -/
def counterexampleFun (p : CounterexampleB1) : CounterexampleB2 :=
  (p.1 || p.2.2, p.2.1)

private lemma counterexample_preimage_exists :
    ∀ v ∈ (counterexampleGen₂ : Set CounterexampleB2),
      ∃ u ∈ (counterexampleGen₁ : Set CounterexampleB1),
        ∀ p : CounterexampleB1, counterexampleFun p ≤ v ↔ p ≤ u := by
  decide

private lemma counterexample_open_preimage_mem :
    ∀ v ∈ (counterexampleGen₂ : Set CounterexampleB2),
      ∀ u ∈ (counterexampleGen₁ : Set CounterexampleB1),
        (∀ p : CounterexampleB1, counterexampleFun p ≤ v ↔ p ≤ u) →
          ∀ p : CounterexampleB1, p ≤ uᶜ → counterexampleFun p ≤ vᶜ := by
  decide

/-- `counterexampleFun` preserves binary joins `⊔`. -/
theorem counterexample_map_sup :
    ∀ q₁ q₂ : CounterexampleB1,
      counterexampleFun (q₁ ⊔ q₂) = counterexampleFun q₁ ⊔ counterexampleFun q₂ := by
  decide

private lemma counterexample_image_Iic (u : CounterexampleB1) :
    counterexampleFun '' Set.Iic u = Set.Iic (counterexampleFun u) := by
  ext y
  simp only [Set.mem_image, Set.mem_Iic]
  revert u y
  decide

/-- The preimage of every closed domain of `counterexampleSpace₂` is a closed domain of
`counterexampleSpace₁`. -/
theorem counterexample_preimage_closeds (C : counterexampleSpace₂.closeds) :
    counterexampleFun ⁻¹' C.1 ∈ counterexampleSpace₁.closeds := by
  rcases C.2 with ⟨v, hv, hCv⟩
  rcases counterexample_preimage_exists v hv with ⟨u, hu, hiff⟩
  refine ⟨u, hu, ?_⟩
  rw [← hCv]
  ext p
  exact (hiff p).symm

/-- Open-complement preimage inclusion for `counterexampleFun`. -/
theorem counterexample_open_preimage_subset (C : counterexampleSpace₂.closeds) :
    (counterexampleSpace₁.openOfClosed
        ⟨counterexampleFun ⁻¹' C.1, counterexample_preimage_closeds C⟩ : Set CounterexampleB1) ⊆
      counterexampleFun ⁻¹' (counterexampleSpace₂.openOfClosed C : Set CounterexampleB2) := by
  rcases C.2 with ⟨v, hv, hCv⟩
  rcases counterexample_preimage_exists v hv with ⟨u, hu, hiff⟩
  have hpre : counterexampleFun ⁻¹' C.1 = Set.Iic u := by
    rw [← hCv]; ext p; exact hiff p
  rw [openOfClosed_ofPrincipalIdeal_eq _ u hpre,
    openOfClosed_ofPrincipalIdeal_eq C v hCv.symm]
  exact counterexample_open_preimage_mem v hv u hu hiff

/-- The basic continuous map `g : counterexampleSpace₁ → counterexampleSpace₂` of Remark 8.5. -/
noncomputable def counterexampleMap :
    BasicContinuousMap counterexampleSpace₁ counterexampleSpace₂ where
  toFun := counterexampleFun
  closedPreimage C := ⟨counterexampleFun ⁻¹' C.1, counterexample_preimage_closeds C⟩
  preimage_zeroDom' := by
    change counterexampleFun ⁻¹' ((⊥ : principalIdealClosureSystem CounterexampleB2) :
      Set CounterexampleB2) =
      ((⊥ : principalIdealClosureSystem CounterexampleB1) : Set CounterexampleB1)
    rw [bot_ofPrincipalIdeal_eq, bot_ofPrincipalIdeal_eq]
    ext p
    simp only [Set.mem_preimage, Set.mem_Iic, counterexampleFun]
    revert p
    decide
  image_subset_iff_subset_closedPreimage' _ _ := Set.image_subset_iff
  openOfClosed_closedPreimage_le_preimage' C := counterexample_open_preimage_subset C
  iSup_basisElem_closedPreimage_le_preimage' n C D := by
    have hsupIic : ∀ {B : Type} [BooleanAlgebra B] [Fintype B]
        (M₁ M₂ : principalIdealClosureSystem B) (w₁ w₂ : B),
        (M₁ : Set B) = Set.Iic w₁ → (M₂ : Set B) = Set.Iic w₂ →
        ((M₁ ⊔ M₂ : principalIdealClosureSystem B) : Set B) = Set.Iic (w₁ ⊔ w₂) := by
      intro B _ _ M₁ M₂ w₁ w₂ h₁ h₂
      rw [(Subtype.ext h₁ : M₁ = principalIdealOrderIso B w₁),
        (Subtype.ext h₂ : M₂ = principalIdealOrderIso B w₂),
        ← (principalIdealOrderIso B).map_sup]
      rfl
    have hsingle : ∀ (C₀ D₀ : counterexampleSpace₂.closeds),
        ∃ (v₀ : CounterexampleB1) (u₀ : CounterexampleB2),
          ((counterexampleSpace₁.basisElem
              ⟨counterexampleFun ⁻¹' C₀.1, counterexample_preimage_closeds C₀⟩
              ⟨counterexampleFun ⁻¹' D₀.1, counterexample_preimage_closeds D₀⟩ :
              counterexampleSpace₁.Bd) : Set CounterexampleB1) = Set.Iic v₀ ∧
          ((counterexampleSpace₂.basisElem C₀ D₀ :
              counterexampleSpace₂.Bd) : Set CounterexampleB2) = Set.Iic u₀ ∧
          counterexampleFun v₀ ≤ u₀ := by
      intro C₀ D₀
      obtain ⟨uC₀, hC₀⟩ : ∃ u, (C₀.1 : Set CounterexampleB2) = Set.Iic u :=
        let ⟨u, _, h⟩ := C₀.2; ⟨u, h.symm⟩
      obtain ⟨uD₀, hD₀⟩ : ∃ u, (D₀.1 : Set CounterexampleB2) = Set.Iic u :=
        let ⟨u, _, h⟩ := D₀.2; ⟨u, h.symm⟩
      obtain ⟨vC₀, hvC₀⟩ : ∃ v, counterexampleFun ⁻¹' C₀.1 = Set.Iic v :=
        let ⟨v, _, h⟩ := counterexample_preimage_closeds C₀; ⟨v, h.symm⟩
      obtain ⟨vD₀, hvD₀⟩ : ∃ v, counterexampleFun ⁻¹' D₀.1 = Set.Iic v :=
        let ⟨v, _, h⟩ := counterexample_preimage_closeds D₀; ⟨v, h.symm⟩
      refine ⟨vC₀ ⊔ vD₀ᶜ, uC₀ ⊔ uD₀ᶜ, ?_, ?_, ?_⟩
      · rw [B0Space.basisElem_def]
        exact hsupIic _ _ vC₀ vD₀ᶜ hvC₀ (openOfClosed_ofPrincipalIdeal_eq _ vD₀ hvD₀)
      · rw [B0Space.basisElem_def]
        exact hsupIic _ _ uC₀ uD₀ᶜ hC₀ (openOfClosed_ofPrincipalIdeal_eq D₀ uD₀ hD₀)
      · rw [counterexample_map_sup]
        refine sup_le ?_ ?_
        · have hvmem : vC₀ ∈ counterexampleFun ⁻¹' C₀.1 := hvC₀ ▸ Set.self_mem_Iic
          rw [Set.mem_preimage, hC₀, Set.mem_Iic] at hvmem
          exact hvmem.trans le_sup_left
        · have hvmem : vD₀ᶜ ∈ (counterexampleSpace₁.openOfClosed
              ⟨counterexampleFun ⁻¹' D₀.1, counterexample_preimage_closeds D₀⟩ :
              Set CounterexampleB1) := by
            rw [openOfClosed_ofPrincipalIdeal_eq _ vD₀ hvD₀]; exact Set.self_mem_Iic
          have hmem' := counterexample_open_preimage_subset D₀ hvmem
          rw [Set.mem_preimage, openOfClosed_ofPrincipalIdeal_eq D₀ uD₀ hD₀, Set.mem_Iic] at hmem'
          exact hmem'.trans le_sup_right
    have hex : ∀ (k : ℕ) (C' D' : Fin k → counterexampleSpace₂.closeds),
        ∃ (v : CounterexampleB1) (u : CounterexampleB2),
          ((⨆ i : Fin k, counterexampleSpace₁.basisElem
              ⟨counterexampleFun ⁻¹' (C' i).1, counterexample_preimage_closeds (C' i)⟩
              ⟨counterexampleFun ⁻¹' (D' i).1, counterexample_preimage_closeds (D' i)⟩ :
              counterexampleSpace₁.Bd) : Set CounterexampleB1) = Set.Iic v ∧
          ((⨆ i : Fin k, counterexampleSpace₂.basisElem (C' i) (D' i) :
              counterexampleSpace₂.Bd) : Set CounterexampleB2) = Set.Iic u ∧
          counterexampleFun v ≤ u := by
      intro k
      induction k with
      | zero =>
        intro _ _
        refine ⟨⊥, ⊥, ?_, ?_, by decide⟩
        · rw [iSup_of_empty]
          exact bot_ofPrincipalIdeal_eq
        · rw [iSup_of_empty]
          exact bot_ofPrincipalIdeal_eq
      | succ k ih =>
        intro C' D'
        rcases hsingle (C' 0) (D' 0) with ⟨v₀, u₀, hv₀, hu₀, hle₀⟩
        rcases ih (fun i ↦ C' i.succ) (fun i ↦ D' i.succ) with ⟨v₁, u₁, hv₁, hu₁, hle₁⟩
        refine ⟨v₀ ⊔ v₁, u₀ ⊔ u₁, ?_, ?_, ?_⟩
        · rw [B0Space.iSup_fin_succ']
          exact hsupIic _ _ v₀ v₁ hv₀ hv₁
        · rw [B0Space.iSup_fin_succ']
          exact hsupIic _ _ u₀ u₁ hu₀ hu₁
        · rw [counterexample_map_sup]
          exact sup_le_sup hle₀ hle₁
    rcases hex n C D with ⟨v, u, hv, hu, hvu⟩
    rw [hv, hu]
    intro p hp
    rw [Set.mem_preimage, Set.mem_Iic]
    rw [Set.mem_Iic] at hp
    have hmono : Monotone counterexampleFun := by
      intro q₁ q₂ hq
      have h1 := counterexample_map_sup q₁ q₂
      rw [sup_of_le_right hq] at h1
      exact le_sup_left.trans h1.symm.le
    exact (hmono hp).trans hvu

private lemma counterexampleMap_basicImage_Iic (u : CounterexampleB1) :
    (counterexampleMap.basicImage (principalIdealOrderIso CounterexampleB1 u) :
      Set CounterexampleB2) = Set.Iic (counterexampleFun u) := by
  apply Set.Subset.antisymm
  · exact (B0Space.basicClosure_le_iff (S := counterexampleSpace₂)
      (M := principalIdealOrderIso CounterexampleB2 (counterexampleFun u))).mpr
      (counterexample_image_Iic u).le
  · rw [← counterexample_image_Iic u]
    exact counterexampleMap.image_subset_basicImage (principalIdealOrderIso CounterexampleB1 u)

private lemma counterexample_basicOpen_aux :
    ∀ u ∈ (counterexampleGen₁ : Set CounterexampleB1),
      ∃ v ∈ (counterexampleGen₂ : Set CounterexampleB2), counterexampleFun uᶜ = vᶜ := by
  decide

/-- **Remark 8.5 (part 1)**: `counterexampleMap` is a basic open map. -/
theorem counterexampleMap_isBasicOpen : counterexampleMap.IsBasicOpen := by
  intro U
  rcases U.2 with ⟨C, hCU⟩
  have hU : counterexampleSpace₁.openElem U = counterexampleSpace₁.openOfClosed C :=
    Subtype.ext hCU.symm
  rw [hU]
  rcases C.2 with ⟨u, hu, hCu⟩
  have hopen : counterexampleSpace₁.openOfClosed C =
      principalIdealOrderIso CounterexampleB1 uᶜ :=
    Subtype.ext (openOfClosed_ofPrincipalIdeal_eq C u hCu.symm)
  rw [hopen, counterexampleMap_basicImage_Iic]
  rcases counterexample_basicOpen_aux u hu with ⟨v, hv, hEq⟩
  refine ⟨⟨Set.Iic v, ⟨v, hv, rfl⟩⟩, ?_⟩
  change ((counterexampleSpace₂.openOfClosed ⟨Set.Iic v, ⟨v, hv, rfl⟩⟩ :
    Set CounterexampleB2)) = Set.Iic (counterexampleFun uᶜ)
  rw [openOfClosed_ofPrincipalIdeal_eq _ v rfl, hEq]

private lemma counterexampleSpace₂_finGenOpens_subset :
    counterexampleSpace₂.finGenOpens ⊆
      {M : counterexampleSpace₂.Bd |
        ∃ v ∈ ({b2Zero, b2X, b2One} : Finset CounterexampleB2),
          M = principalIdealOrderIso CounterexampleB2 v} := by
  refine counterexampleSpace₂.finGenOpens_subset_of_closed ?_
    ⟨b2Zero, by simp, Subtype.ext bot_ofPrincipalIdeal_eq⟩
    ⟨b2One, by simp, Subtype.ext Set.Iic_top.symm⟩ ?_ ?_
  · rintro ⟨_, C, rfl⟩
    rcases C.2 with ⟨v, hv, hCv⟩
    exact ⟨vᶜ, by clear C hCv; revert v hv; decide,
      Subtype.ext (openOfClosed_ofPrincipalIdeal_eq C v hCv.symm)⟩
  · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
    exact ⟨w₁ ⊔ w₂, by revert w₁ hw₁ w₂ hw₂; decide,
      ((principalIdealOrderIso CounterexampleB2).map_sup w₁ w₂).symm⟩
  · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
    exact ⟨w₁ ⊓ w₂, by revert w₁ hw₁ w₂ hw₂; decide,
      ((principalIdealOrderIso CounterexampleB2).map_inf w₁ w₂).symm⟩

private def counterexampleUd : counterexampleSpace₁.opens :=
  ⟨Set.Iic b1D, ⟨⟨Set.Iic b1C, ⟨b1C, by simp [counterexampleGen₁], rfl⟩⟩,
    openOfClosed_ofPrincipalIdeal_eq _ b1C rfl⟩⟩

private def counterexampleUf : counterexampleSpace₁.opens :=
  ⟨Set.Iic b1F, ⟨⟨Set.Iic b1A, ⟨b1A, by simp [counterexampleGen₁], rfl⟩⟩,
    openOfClosed_ofPrincipalIdeal_eq _ b1A rfl⟩⟩

private lemma counterexampleUd_inf_Uf :
    counterexampleSpace₁.openElem counterexampleUd ⊓
      counterexampleSpace₁.openElem counterexampleUf =
      principalIdealOrderIso CounterexampleB1 b1B :=
  Subtype.ext (by
    change Set.Iic b1D ∩ Set.Iic b1F = Set.Iic b1B
    rw [Set.Iic_inter_Iic, show b1D ⊓ b1F = b1B by decide])

private lemma counterexample_b1B_mem_finGenOpens :
    (principalIdealOrderIso CounterexampleB1 b1B : counterexampleSpace₁.Bd) ∈
      counterexampleSpace₁.finGenOpens := by
  rw [← counterexampleUd_inf_Uf]
  exact counterexampleSpace₁.inf_mem_finGenOpens
    (counterexampleSpace₁.openElem_mem_finGenOpens counterexampleUd)
    (counterexampleSpace₁.openElem_mem_finGenOpens counterexampleUf)

/-- **Remark 8.5 (part 2)**: There exists a finitely generated open domain `W = ↓b = ↓d ⊓ ↓f` in
`counterexampleSpace₁.finGenOpens` whose basic image `g_→[↓b] = ↓y` does not belong to
`counterexampleSpace₂.finGenOpens`. -/
theorem counterexample_not_finOpen_preserved :
    ∃ W : counterexampleSpace₁.finGenOpens,
      counterexampleMap.basicImage W.1 ∉ counterexampleSpace₂.finGenOpens := by
  refine ⟨⟨principalIdealOrderIso CounterexampleB1 b1B, counterexample_b1B_mem_finGenOpens⟩,
    fun hmem2 ↦ ?_⟩
  have himg_eq : counterexampleMap.basicImage (principalIdealOrderIso CounterexampleB1 b1B) =
      principalIdealOrderIso CounterexampleB2 b2Y :=
    Subtype.ext (counterexampleMap_basicImage_Iic b1B)
  rw [himg_eq] at hmem2
  rcases counterexampleSpace₂_finGenOpens_subset hmem2 with ⟨w, hw, hwEq⟩
  have hwy : b2Y = w := (principalIdealOrderIso CounterexampleB2).injective hwEq
  subst hwy; revert hw; decide

/-- **Remark 8.5 (part 3)**: In `counterexampleSpace₁`, `Λ^𝔣 𝒪(S₁) ≠ 𝒪(S₁)` since `↓b = ↓d ⊓ ↓f`
is a binary meet of open domains that is not itself an open domain. -/
theorem counterexample_not_iInf_opens_closed :
    ¬ ∀ (n : ℕ) (U : Fin n → counterexampleSpace₁.opens),
      ((⨅ i : Fin n, counterexampleSpace₁.openElem (U i) : counterexampleSpace₁.Bd) :
        Set CounterexampleB1) ∈ counterexampleSpace₁.opens := by
  intro hall
  have h2 := hall 2 ![counterexampleUd, counterexampleUf]
  have hmeet :
      (⨅ i : Fin 2, counterexampleSpace₁.openElem (![counterexampleUd, counterexampleUf] i)) =
        principalIdealOrderIso CounterexampleB1 b1B := by
    rw [B0Space.iInf_fin_succ', iInf_unique]; exact counterexampleUd_inf_Uf
  rw [hmeet] at h2
  rcases h2 with ⟨C, hCb⟩; rcases C.2 with ⟨u, hu, hCu⟩
  have heq := openOfClosed_ofPrincipalIdeal_eq C u hCu.symm
  dsimp only at hCb; rw [heq] at hCb
  change Set.Iic uᶜ = Set.Iic b1B at hCb
  rw [Set.Iic_inj] at hCb; clear C hCu heq; revert u hu hCb; decide

private def counterexampleLeftAdjFun (u : CounterexampleB1) : CounterexampleB2 :=
  if u = b1Zero then b2Zero else if u ≤ b1E then b2X else b2One

private def counterexamplePreFun (v : CounterexampleB2) : CounterexampleB1 :=
  if v = b2Zero then b1Zero else if v = b2X then b1E else b1One

private lemma counterexampleLeftAdjFun_mem_opens (u : CounterexampleB1) :
    (principalIdealOrderIso CounterexampleB2 (counterexampleLeftAdjFun u) :
      Set CounterexampleB2) ∈ counterexampleSpace₂.opens := by
  have hex : ∃ v ∈ (counterexampleGen₂ : Set CounterexampleB2),
      vᶜ = counterexampleLeftAdjFun u := by revert u; decide
  rcases hex with ⟨v, hv, hvEq⟩
  refine ⟨⟨Set.Iic v, ⟨v, hv, rfl⟩⟩, ?_⟩
  change (counterexampleSpace₂.openOfClosed ⟨Set.Iic v, ⟨v, hv, rfl⟩⟩ : Set CounterexampleB2) = _
  rw [openOfClosed_ofPrincipalIdeal_eq _ v rfl, hvEq]; rfl

/-- **Remark 8.5 (correction to the literal non-existence claim)**: Although `g_→[↓b] = ↓y`
falls outside `counterexampleSpace₂.finGenOpens` (`counterexample_not_finOpen_preserved`), the
finite open restriction `counterexampleMap.finOpenPreimage` *does* admit a left adjoint
`h : counterexampleSpace₁.finGenOpens → counterexampleSpace₂.finGenOpens` satisfying both
conditions (1) and (2) of Theorem 8.4 (`isBasicOpen_iff_exists_leftAdjoint_finOpenPreimage`). -/
theorem counterexample_exists_leftAdjoint_finOpenPreimage :
    ∃ h : counterexampleSpace₁.finGenOpens → counterexampleSpace₂.finGenOpens,
      GaloisConnection h counterexampleMap.finOpenPreimage ∧
      (∀ U : counterexampleSpace₁.opens,
        ((h ⟨counterexampleSpace₁.openElem U,
          counterexampleSpace₁.openElem_mem_finGenOpens U⟩ : counterexampleSpace₂.Bd) :
          Set CounterexampleB2) ∈ counterexampleSpace₂.opens) ∧
      (∀ (U : counterexampleSpace₁.opens) (n : ℕ) (V : Fin n → counterexampleSpace₂.opens),
        (h ⟨counterexampleSpace₁.openElem U ⊓
            counterexampleMap.basicPreimage (⨅ i : Fin n, counterexampleSpace₂.openElem (V i)),
            counterexampleSpace₁.inf_mem_finGenOpens
              (counterexampleSpace₁.openElem_mem_finGenOpens U)
              (counterexampleMap.basicPreimage_mem_finGenOpens
                (iInf_opens_mem_finGenOpens counterexampleSpace₂ n V))⟩ :
            counterexampleSpace₂.Bd) =
          (h ⟨counterexampleSpace₁.openElem U,
            counterexampleSpace₁.openElem_mem_finGenOpens U⟩ : counterexampleSpace₂.Bd) ⊓
            (⨅ i : Fin n, counterexampleSpace₂.openElem (V i))) := by
  let h : counterexampleSpace₁.finGenOpens → counterexampleSpace₂.finGenOpens := fun W ↦
    ⟨(principalIdealOrderIso CounterexampleB2
        (counterexampleLeftAdjFun ((principalIdealOrderIso CounterexampleB1).symm W.1)) :
        counterexampleSpace₂.Bd),
      counterexampleSpace₂.openElem_mem_finGenOpens ⟨_, counterexampleLeftAdjFun_mem_opens _⟩⟩
  have hadj : ∀ (u : CounterexampleB1) (v : CounterexampleB2),
      v ∈ ({b2Zero, b2X, b2One} : Finset CounterexampleB2) →
        (counterexampleLeftAdjFun u ≤ v ↔ counterexampleFun u ≤ v) := by decide
  have hpre : ∀ (w : CounterexampleB1) (v : CounterexampleB2),
      v ∈ ({b2Zero, b2X, b2One} : Finset CounterexampleB2) →
        (counterexampleFun w ≤ v ↔ w ≤ counterexamplePreFun v) := by decide
  have himg_le : ∀ (u : CounterexampleB1) (v : CounterexampleB2),
      (counterexampleMap.basicImage (principalIdealOrderIso CounterexampleB1 u) ≤
        principalIdealOrderIso CounterexampleB2 v) ↔ counterexampleFun u ≤ v := fun u v ↦ by
    change (counterexampleMap.basicImage (principalIdealOrderIso CounterexampleB1 u) :
      Set CounterexampleB2) ⊆ Set.Iic v ↔ counterexampleFun u ≤ v
    rw [counterexampleMap_basicImage_Iic u, Set.Iic_subset_Iic]
  have hpre_eq : ∀ v ∈ ({b2Zero, b2X, b2One} : Finset CounterexampleB2),
      counterexampleMap.basicPreimage (principalIdealOrderIso CounterexampleB2 v) =
        principalIdealOrderIso CounterexampleB1 (counterexamplePreFun v) := fun v hv ↦ by
    refine le_antisymm ?_ ?_
    · set w := (principalIdealOrderIso CounterexampleB1).symm
        (counterexampleMap.basicPreimage (principalIdealOrderIso CounterexampleB2 v))
      have hle : counterexampleMap.basicPreimage (principalIdealOrderIso CounterexampleB2 v) =
          principalIdealOrderIso CounterexampleB1 w :=
        ((principalIdealOrderIso CounterexampleB1).apply_symm_apply _).symm
      rw [hle, (principalIdealOrderIso CounterexampleB1).le_iff_le]
      exact (hpre w v hv).mp ((himg_le w v).mp
        ((counterexampleMap.basicImage_le_iff_le_basicPreimage _ _).mpr hle.ge))
    · rw [← counterexampleMap.basicImage_le_iff_le_basicPreimage, himg_le]
      exact (hpre (counterexamplePreFun v) v hv).mpr le_rfl
  refine ⟨h, fun W V ↦ ?_, fun _ ↦ counterexampleLeftAdjFun_mem_opens _, fun U n V ↦ ?_⟩
  · rcases counterexampleSpace₂_finGenOpens_subset V.2 with ⟨v, hv, hV⟩
    change (h W : counterexampleSpace₂.Bd) ≤ V.1 ↔ W.1 ≤ counterexampleMap.basicPreimage V.1
    rw [hV, ← counterexampleMap.basicImage_le_iff_le_basicPreimage]
    set u := (principalIdealOrderIso CounterexampleB1).symm W.1
    have hW : W.1 = principalIdealOrderIso CounterexampleB1 u :=
      ((principalIdealOrderIso CounterexampleB1).apply_symm_apply W.1).symm
    rw [(show ((h W : counterexampleSpace₂.Bd) ≤ principalIdealOrderIso CounterexampleB2 v) ↔
      counterexampleLeftAdjFun u ≤ v from (principalIdealOrderIso CounterexampleB2).le_iff_le)]
    conv_rhs => rw [hW]
    rw [himg_le u v]; exact hadj u v hv
  · rcases U.2 with ⟨C, hCU⟩; rcases C.2 with ⟨c, hc, hCc⟩
    have hU_eq : counterexampleSpace₁.openElem U = principalIdealOrderIso CounterexampleB1 cᶜ :=
      Subtype.ext (by change U.1 = Set.Iic cᶜ; rw [← hCU]
                      exact openOfClosed_ofPrincipalIdeal_eq C c hCc.symm)
    rcases counterexampleSpace₂_finGenOpens_subset
        (iInf_opens_mem_finGenOpens counterexampleSpace₂ n V) with ⟨v, hv, hV⟩
    have hfrob : ∀ c ∈ (counterexampleGen₁ : Set CounterexampleB1),
        ∀ v ∈ ({b2Zero, b2X, b2One} : Finset CounterexampleB2),
          counterexampleLeftAdjFun (cᶜ ⊓ counterexamplePreFun v) =
            counterexampleLeftAdjFun cᶜ ⊓ v := by decide
    change principalIdealOrderIso CounterexampleB2
        (counterexampleLeftAdjFun ((principalIdealOrderIso CounterexampleB1).symm
          (counterexampleSpace₁.openElem U ⊓
            counterexampleMap.basicPreimage (⨅ i : Fin n, counterexampleSpace₂.openElem (V i))))) =
      principalIdealOrderIso CounterexampleB2
          (counterexampleLeftAdjFun ((principalIdealOrderIso CounterexampleB1).symm
            (counterexampleSpace₁.openElem U))) ⊓
        (⨅ i : Fin n, counterexampleSpace₂.openElem (V i))
    rw [hU_eq, hV, hpre_eq v hv, ← (principalIdealOrderIso CounterexampleB1).map_inf,
      OrderIso.symm_apply_apply, OrderIso.symm_apply_apply,
      ← (principalIdealOrderIso CounterexampleB2).map_inf, hfrob c hc v hv]

end CounterexampleRemark85

/-! ### Proposition 8.6: Simplified Joyal–Tierney characterization for basic open maps -/

section SimplifiedJoyalTierney

/-- The open-domain restriction `f_←^𝔬 : T.opens → S.opens` of `f.basicPreimage`. -/
@[expose] noncomputable def BasicContinuousMap.openPreimage {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) (V : T.opens) : S.opens :=
  ⟨(f.basicPreimage (T.openElem V) : Set S), f.basicPreimage_openElem V⟩

/-- Unfolding formula for `BasicContinuousMap.openPreimage`. -/
theorem BasicContinuousMap.openPreimage_def {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) :
    f.openPreimage = fun V : T.opens ↦
      ⟨(f.basicPreimage (T.openElem V) : Set S), f.basicPreimage_openElem V⟩ := rfl

@[simp, grind =]
theorem BasicContinuousMap.openElem_openPreimage {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) (V : T.opens) :
    S.openElem (f.openPreimage V) = f.basicPreimage (T.openElem V) := rfl

/-- `f.openPreimage` is monotone. -/
theorem BasicContinuousMap.openPreimage_mono {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) : Monotone f.openPreimage :=
  fun _ _ h ↦ f.basicPreimage_mono h

/-- Helper: binary meet of open domains belongs to `S.opens` under `Λ^𝔣 𝒪(S) = 𝒪(S)`. -/
theorem inf_openElem_mem_opens {S : B0Space.{u}}
    (hS : ∀ (n : ℕ) (U : Fin n → S.opens),
      ((⨅ i : Fin n, S.openElem (U i) : S.Bd) : Set S) ∈ S.opens)
    (U₁ U₂ : S.opens) :
    ((S.openElem U₁ ⊓ S.openElem U₂ : S.Bd) : Set S) ∈ S.opens := by
  have h := hS 2 ![U₁, U₂]
  have heq : (⨅ i : Fin 2, S.openElem (![U₁, U₂] i)) = S.openElem U₁ ⊓ S.openElem U₂ := by
    rw [B0Space.iInf_fin_succ', iInf_unique]; rfl
  rwa [heq] at h

/-- **Proposition 8.6**: Let `S` and `T` be b0-spaces whose families of open domains are closed
under finite meets (`Λ^𝔣 𝒪(S) = 𝒪(S)` and `Λ^𝔣 𝒪(T) = 𝒪(T)`), and suppose that for every
`U : S.opens`, `f.basicImage (S.openElem U)` is the meet in `T.Bd` of all `V' ⊔ T.openElem W`
above it with `V, W : T.opens` and `IsCompl (T.openElem V) V'`. Then `f` is a basic open map if
and only if `f.openPreimage : T.opens → S.opens` has a left adjoint `h : S.opens → T.opens`
satisfying the Frobenius condition `h (U ⊓ f_←[V]) = h U ⊓ V`. -/
theorem isBasicOpen_iff_exists_leftAdjoint_openPreimage {S : B0Space.{u}} {T : B0Space.{v}}
    (hS : ∀ (n : ℕ) (U : Fin n → S.opens),
      ((⨅ i : Fin n, S.openElem (U i) : S.Bd) : Set S) ∈ S.opens)
    (hT : ∀ (n : ℕ) (V : Fin n → T.opens),
      ((⨅ i : Fin n, T.openElem (V i) : T.Bd) : Set T) ∈ T.opens)
    (f : BasicContinuousMap S T)
    (happrox : ∀ U : S.opens,
      f.basicImage (S.openElem U) =
        sInf {M : T.Bd | ∃ (V W : T.opens) (V' : T.Bd),
          IsCompl (T.openElem V) V' ∧ M = V' ⊔ T.openElem W ∧
            f.basicImage (S.openElem U) ≤ M}) :
    f.IsBasicOpen ↔
      ∃ h : S.opens → T.opens,
        GaloisConnection h f.openPreimage ∧
        ∀ (U : S.opens) (V : T.opens),
          T.openElem (h ⟨((S.openElem U ⊓ f.basicPreimage (T.openElem V) : S.Bd) : Set S),
            inf_openElem_mem_opens hS U (f.openPreimage V)⟩) =
            T.openElem (h U) ⊓ T.openElem V := by
  refine ⟨fun hf ↦ ?_, fun ⟨h, hgc, hfrob⟩ ↦ ?_⟩
  · refine ⟨fun U ↦ ⟨(f.basicImage (S.openElem U) : Set T), hf U⟩,
      fun U V ↦ f.basicImage_galoisConnection (S.openElem U) (T.openElem V), fun U V ↦ ?_⟩
    exact f.basicImage_inf_basicPreimage_openElem U V
  · intro U
    have hle₁ : f.basicImage (S.openElem U) ≤ T.openElem (h U) :=
      f.basicImage_galoisConnection.l_le (hgc.le_u_l U)
    have hle₂ : T.openElem (h U) ≤ f.basicImage (S.openElem U) := by
      rw [happrox U]
      refine le_sInf ?_
      rintro _ ⟨V, W, V', hV, rfl, himg_le⟩
      rw [sup_comm V' (T.openElem W), isCompl_inf_le_iff_le_sup hV] at himg_le ⊢
      rw [← f.basicImage_inf_basicPreimage_openElem U V] at himg_le
      have hsub : (⟨((S.openElem U ⊓ f.basicPreimage (T.openElem V) : S.Bd) : Set S),
          inf_openElem_mem_opens hS U (f.openPreimage V)⟩ : S.opens) ≤ f.openPreimage W :=
        (f.basicImage_galoisConnection _ (T.openElem W)).mp himg_le
      have hh : T.openElem (h ⟨((S.openElem U ⊓ f.basicPreimage (T.openElem V) : S.Bd) : Set S),
          inf_openElem_mem_opens hS U (f.openPreimage V)⟩) ≤ T.openElem W := (hgc _ W).mpr hsub
      rw [hfrob U V] at hh
      have hT_used : T.openElem (h U) ⊓ T.openElem V =
          T.openElem ⟨_, inf_openElem_mem_opens hT (h U) V⟩ := rfl
      rw [hT_used] at hh ⊢; exact hh
    rw [le_antisymm hle₁ hle₂]; exact (h U).2

end SimplifiedJoyalTierney

end Papers.arxiv_2608_06285
