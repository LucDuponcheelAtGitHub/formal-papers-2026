module

public import Papers.arxiv_2608_06285.Basic

/-!
# Basic Images and Preimages for Basic Zero-Dimensional Spaces

This module formalizes Section 4 of *Basic zero-dimensional spaces: a unifying framework for
continuity and openness* (`arXiv:2608.06285`, by João Areias and Jorge Picado, CC0 1.0).

## Main declarations

- `B0Space.basicClosure`, `B0Space.basicClosure_def`, `B0Space.coe_basicClosure`,
  `B0Space.basicClosure_le_iff`, `B0Space.subset_basicClosure_iff`, `B0Space.subset_basicClosure`,
  `B0Space.basicClosure_mono`, `B0Space.basicClosure_coe`: the closure operator
  `⟨Z⟩ = ⋂₀ {M ∈ S.Bd | Z ⊆ M}` associated with the closure system `S.Bd`.
- `BasicContinuousMap.basicImage`, `BasicContinuousMap.basicImage_def`,
  `BasicContinuousMap.basicImage_le_iff_image_subset`, `BasicContinuousMap.image_subset_basicImage`,
  `BasicContinuousMap.basicImage_mono`: the basic image map `f_→(M) = ⟨f '' M⟩`.
- `BasicContinuousMap.image_subset_iSup_basisElem_iff`: adjunction equivalence between
  `f '' M ⊆ ⨆ i, (C i ⊔ ¬D i)` and `M ⊆ ⨆ i, (f.closedPreimage (C i) ⊔ ¬f.closedPreimage (D i))`.
- `BasicContinuousMap.basicImage_sSup`, `BasicContinuousMap.basicPreimage`,
  `BasicContinuousMap.basicPreimage_def`, `BasicContinuousMap.basicImage_galoisConnection`,
  `BasicContinuousMap.basicImage_le_iff_le_basicPreimage`,
  `BasicContinuousMap.le_basicPreimage_iff_image_subset`, `BasicContinuousMap.basicPreimage_sInf`,
  `BasicContinuousMap.basicPreimage_iInf`, `BasicContinuousMap.basicPreimage_mono`,
  `BasicContinuousMap.basicPreimage_le_preimage`: preservation of arbitrary joins by `f_→`,
  existence of the right adjoint basic preimage `f_←`, and its order properties.
- `BasicContinuousMap.basicPreimage_sInf_iSup_basisElem`: explicit intersection-of-finite-joins
  formula for `f_←[K]`.

## Source correspondence

- `Basic_Zero_Spaces.tex`:
  - Section 4:
    - Basic closure and basic image: `B0Space.basicClosure`, `B0Space.subset_basicClosure_iff`,
      `BasicContinuousMap.basicImage`, `BasicContinuousMap.basicImage_le_iff_image_subset`.
    - Lemma 4.1:
      `BasicContinuousMap.image_subset_iSup_basisElem_iff`.
    - Proposition 4.2: `BasicContinuousMap.basicImage_sSup`,
      `BasicContinuousMap.basicPreimage`, `BasicContinuousMap.basicImage_galoisConnection`,
      `BasicContinuousMap.le_basicPreimage_iff_image_subset`.
    - Proposition 4.3:
      `BasicContinuousMap.basicPreimage_sInf_iSup_basisElem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06285

universe u v

open Set Order

/-! ### Section 4: Basic images and preimages -/

namespace B0Space

/-- The basic closure `⟨Z⟩ = ⋂₀ {M ∈ S.Bd | Z ⊆ M}` of a subset `Z : Set S`, viewed as an element
of `S.Bd`. -/
@[expose] def basicClosure (S : B0Space.{u}) (Z : Set S) : S.Bd :=
  ⟨S.Bd.toClosureOperator Z, S.Bd.sInter_mem fun _ hY ↦ hY.1⟩

/-- Unfolding formula for `basicClosure`. -/
theorem basicClosure_def (S : B0Space.{u}) (Z : Set S) :
    S.basicClosure Z = ⟨S.Bd.toClosureOperator Z, S.Bd.sInter_mem fun _ hY ↦ hY.1⟩ := rfl

@[simp, grind =]
theorem coe_basicClosure (S : B0Space.{u}) (Z : Set S) :
    (S.basicClosure Z : Set S) = S.Bd.toClosureOperator Z := rfl

/-- Adjunction between subset inclusion and `B0Space.basicClosure`. -/
@[simp, grind =]
theorem basicClosure_le_iff {S : B0Space.{u}} {Z : Set S} {M : S.Bd} :
    S.basicClosure Z ≤ M ↔ Z ⊆ (M : Set S) :=
  ⟨fun h ↦ (Set.subset_sInter fun _ (hY : _ ∈ S.Bd ∧ Z ⊆ _) ↦ hY.2).trans h,
    fun h ↦ Set.sInter_subset_of_mem ⟨M.2, h⟩⟩

/-- `Z ⊆ M ↔ ⟨Z⟩ ≤ M` for any subset `Z : Set S` and basic domain `M : S.Bd`. -/
theorem subset_basicClosure_iff {S : B0Space.{u}} {Z : Set S} {M : S.Bd} :
    Z ⊆ (M : Set S) ↔ S.basicClosure Z ≤ M := basicClosure_le_iff.symm

/-- Every subset `Z : Set S` is contained in its basic closure `S.basicClosure Z`. -/
theorem subset_basicClosure (S : B0Space.{u}) (Z : Set S) : Z ⊆ (S.basicClosure Z : Set S) :=
  S.basicClosure_le_iff.mp le_rfl

/-- `S.basicClosure` is monotone. -/
theorem basicClosure_mono (S : B0Space.{u}) {Z₁ Z₂ : Set S} (h : Z₁ ⊆ Z₂) :
    S.basicClosure Z₁ ≤ S.basicClosure Z₂ :=
  basicClosure_le_iff.mpr (h.trans (S.subset_basicClosure Z₂))

/-- The basic closure of a basic domain `M : S.Bd` is `M` itself. -/
@[simp]
theorem basicClosure_coe (S : B0Space.{u}) (M : S.Bd) : S.basicClosure (M : Set S) = M :=
  le_antisymm (basicClosure_le_iff.mpr Subset.rfl) (S.subset_basicClosure M)

end B0Space

namespace BasicContinuousMap

section BasicImagePreimage

variable {S : B0Space.{u}} {T : B0Space.{v}}

/-- The basic image `f_→(M) = ⟨f '' M⟩` of a basic domain `M : S.Bd` under a basic continuous
map `f : BasicContinuousMap S T`. -/
@[expose] def basicImage (f : BasicContinuousMap S T) (M : S.Bd) : T.Bd :=
  T.basicClosure (f '' (M : Set S))

/-- Unfolding formula for `basicImage`. -/
theorem basicImage_def (f : BasicContinuousMap S T) (M : S.Bd) :
    f.basicImage M = T.basicClosure (f '' (M : Set S)) := rfl

@[simp, grind =]
theorem basicImage_le_iff_image_subset (f : BasicContinuousMap S T) (M : S.Bd) (K : T.Bd) :
    f.basicImage M ≤ K ↔ f '' (M : Set S) ⊆ (K : Set T) := by
  rw [f.basicImage_def]; exact T.basicClosure_le_iff

/-- The set-theoretic image `f '' M` is contained in `f.basicImage M`. -/
theorem image_subset_basicImage (f : BasicContinuousMap S T) (M : S.Bd) :
    f '' (M : Set S) ⊆ (f.basicImage M : Set T) := by
  rw [f.basicImage_def]; exact T.subset_basicClosure _

/-- `f.basicImage` is monotone. -/
theorem basicImage_mono (f : BasicContinuousMap S T) : Monotone f.basicImage :=
  fun _ _ h ↦ by simp only [f.basicImage_def]; exact T.basicClosure_mono (Set.image_mono h)

/-- **Lemma 4.1**: For any basic continuous map `f : BasicContinuousMap S T`, basic domain
`M : S.Bd`, natural number `n : ℕ`, and families `C, D : Fin n → T.closeds`,
`f '' M ⊆ ⨆ i, (C i ⊔ ¬D i)` if and only if
`M ⊆ ⨆ i, (f.closedPreimage (C i) ⊔ ¬f.closedPreimage (D i))`. -/
theorem image_subset_iSup_basisElem_iff (f : BasicContinuousMap S T) (M : S.Bd)
    (n : ℕ) (C D : Fin n → T.closeds) :
    f '' (M : Set S) ⊆ ((⨆ i : Fin n, T.basisElem (C i) (D i) : T.Bd) : Set T) ↔
      (M : Set S) ⊆
        ((⨆ i : Fin n, S.basisElem (f.closedPreimage (C i)) (f.closedPreimage (D i)) :
          S.Bd) : Set S) := by
  refine ⟨fun h ↦ ?_, fun h ↦ Set.image_subset_iff.mpr
    (h.trans (f.iSup_basisElem_closedPreimage_le_preimage n C D))⟩
  let K : T.Bd := ⨆ i : Fin n, T.basisElem (C i) (D i)
  let K' : T.Bd := ⨅ i : Fin n, (T.openOfClosed (C i) ⊓ T.closedElem (D i))
  let L : S.Bd := ⨆ i : Fin n, S.basisElem (f.closedPreimage (C i)) (f.closedPreimage (D i))
  let L' : S.Bd := ⨅ i : Fin n,
    (S.openOfClosed (f.closedPreimage (C i)) ⊓ S.closedElem (f.closedPreimage (D i)))
  have hK : IsCompl K K' := B0Space.isCompl_iSup_basisElem n C D
  have hL : IsCompl L L' :=
    B0Space.isCompl_iSup_basisElem n (f.closedPreimage ∘ C) (f.closedPreimage ∘ D)
  have hL'_pre : (L' : Set S) ⊆ f ⁻¹' (K' : Set T) := by
    intro x hx
    rw [Set.mem_preimage]
    have hx' : ∀ i : Fin n, x ∈ (S.openOfClosed (f.closedPreimage (C i)) : Set S) ∧
        x ∈ (f.closedPreimage (D i)).1 := by
      have hx1 : x ∈ ((⨅ i : Fin n,
          (S.openOfClosed (f.closedPreimage (C i)) ⊓ S.closedElem (f.closedPreimage (D i))) :
          S.Bd) : Set S) := hx
      rw [← sInf_range, Order.ClosureSystem.coe_sInf] at hx1
      intro i
      have hmem := hx1 _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rwa [Order.ClosureSystem.coe_inf, B0Space.coe_closedElem] at hmem
    have hK'_mem : f x ∈ ((⨅ i : Fin n, (T.openOfClosed (C i) ⊓ T.closedElem (D i)) :
        T.Bd) : Set T) := by
      rw [← sInf_range, Order.ClosureSystem.coe_sInf]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [Order.ClosureSystem.coe_inf, B0Space.coe_closedElem]
      exact ⟨f.openOfClosed_closedPreimage_le_preimage (C i) (hx' i).1,
        f.closedPreimage_subset_preimage (D i) (hx' i).2⟩
    exact hK'_mem
  have hdisj : ((M ⊓ L' : S.Bd) : Set S) ⊆ (S.zeroDom : Set S) := by
    rw [Order.ClosureSystem.coe_inf, ← f.preimage_zeroDom]
    intro x ⟨hxM, hxL'⟩
    have h1 : f x ∈ (K : Set T) := h ⟨x, hxM, rfl⟩
    have h2 : f x ∈ (K' : Set T) := hL'_pre hxL'
    have h3 : f x ∈ ((K ⊓ K' : T.Bd) : Set T) := ⟨h1, h2⟩
    rwa [hK.inf_eq_bot] at h3
  have hbot : M ⊓ L' ≤ ⊥ := hdisj
  simpa using (B0Space.isCompl_residuation_distrib hL.symm M ⊥).mp (by rwa [inf_comm])

/-- **Proposition 4.2 (part 1)**: The basic image map `f.basicImage : S.Bd → T.Bd` preserves
arbitrary suprema. -/
theorem basicImage_sSup (f : BasicContinuousMap S T) (ℳ : Set S.Bd) :
    f.basicImage (sSup ℳ) = sSup (f.basicImage '' ℳ) := by
  refine le_antisymm ?_ (sSup_le fun _ ⟨M, hM, hMeq⟩ ↦ hMeq ▸ f.basicImage_mono (le_sSup hM))
  let K : T.Bd := sSup (f.basicImage '' ℳ)
  rcases T.basis_generates' K with ⟨ι, n, C, D, hK⟩
  change f.basicImage (sSup ℳ) ≤ K
  rw [hK]
  refine le_iInf fun i ↦ ?_
  rw [f.basicImage_le_iff_image_subset, f.image_subset_iSup_basisElem_iff]
  change sSup ℳ ≤ ⨆ j : Fin (n i),
    S.basisElem (f.closedPreimage (C i j)) (f.closedPreimage (D i j))
  refine sSup_le fun M hM ↦ ?_
  change (M : Set S) ⊆ ((⨆ j : Fin (n i),
    S.basisElem (f.closedPreimage (C i j)) (f.closedPreimage (D i j)) : S.Bd) : Set S)
  rw [← f.image_subset_iSup_basisElem_iff, ← f.basicImage_le_iff_image_subset]
  have hMK : f.basicImage M ≤ K := le_sSup ⟨M, hM, rfl⟩
  rw [hK] at hMK
  exact hMK.trans (iInf_le _ i)

/-- **Proposition 4.2 (part 2)**: The basic preimage map `f_← : T.Bd → S.Bd` of a basic continuous
map `f : BasicContinuousMap S T`, defined as the right adjoint `K ↦ sSup {M | f.basicImage M ≤ K}`
of `f.basicImage`. -/
@[expose] def basicPreimage (f : BasicContinuousMap S T) (K : T.Bd) : S.Bd :=
  sSup {M : S.Bd | f.basicImage M ≤ K}

/-- Unfolding formula for `basicPreimage`. -/
theorem basicPreimage_def (f : BasicContinuousMap S T) :
    f.basicPreimage = fun K : T.Bd ↦ sSup {M : S.Bd | f.basicImage M ≤ K} := rfl

/-- **Proposition 4.2 (part 3)**: `f.basicImage` is left adjoint to `f.basicPreimage`. -/
theorem basicImage_galoisConnection (f : BasicContinuousMap S T) :
    GaloisConnection f.basicImage f.basicPreimage := by
  intro M K
  refine ⟨fun h ↦ le_sSup h, fun h ↦ ?_⟩
  calc
    f.basicImage M ≤ f.basicImage (f.basicPreimage K) := f.basicImage_mono h
    _ = sSup (f.basicImage '' {M' : S.Bd | f.basicImage M' ≤ K}) := f.basicImage_sSup _
    _ ≤ K := sSup_le fun _ ⟨_, hM', hMeq⟩ ↦ hMeq ▸ hM'

/-- Adjunction equivalence `f.basicImage M ≤ K ↔ M ≤ f.basicPreimage K`. -/
theorem basicImage_le_iff_le_basicPreimage (f : BasicContinuousMap S T) (M : S.Bd) (K : T.Bd) :
    f.basicImage M ≤ K ↔ M ≤ f.basicPreimage K := f.basicImage_galoisConnection M K

/-- Set-image characterization `M ≤ f.basicPreimage K ↔ f '' M ⊆ K`. -/
@[simp, grind =]
theorem le_basicPreimage_iff_image_subset (f : BasicContinuousMap S T) (M : S.Bd) (K : T.Bd) :
    M ≤ f.basicPreimage K ↔ f '' (M : Set S) ⊆ (K : Set T) :=
  (f.basicImage_le_iff_le_basicPreimage M K).symm.trans (f.basicImage_le_iff_image_subset M K)

/-- `f.basicPreimage` preserves arbitrary infima `sInf`. -/
theorem basicPreimage_sInf (f : BasicContinuousMap S T) (𝒦 : Set T.Bd) :
    f.basicPreimage (sInf 𝒦) = sInf (f.basicPreimage '' 𝒦) := by
  rw [f.basicImage_galoisConnection.u_sInf, sInf_image]

/-- `f.basicPreimage` preserves indexed infima `⨅`. -/
theorem basicPreimage_iInf (f : BasicContinuousMap S T) {ι : Sort*} (K : ι → T.Bd) :
    f.basicPreimage (⨅ i, K i) = ⨅ i, f.basicPreimage (K i) :=
  f.basicImage_galoisConnection.u_iInf

/-- `f.basicPreimage` is monotone. -/
theorem basicPreimage_mono (f : BasicContinuousMap S T) : Monotone f.basicPreimage :=
  f.basicImage_galoisConnection.monotone_u

/-- `f.basicPreimage K` is always contained in the set-theoretic preimage `f ⁻¹' K`. -/
theorem basicPreimage_le_preimage (f : BasicContinuousMap S T) (K : T.Bd) :
    (f.basicPreimage K : Set S) ⊆ f ⁻¹' (K : Set T) :=
  Set.image_subset_iff.mp ((f.le_basicPreimage_iff_image_subset (f.basicPreimage K) K).mp le_rfl)

/-- **Proposition 4.3**: Explicit formula for the basic preimage of any basic domain written as an
intersection of finite joins of basic elements `C i j ⊔ ¬D i j`. -/
theorem basicPreimage_sInf_iSup_basisElem (f : BasicContinuousMap S T)
    {ι : Type*} (n : ι → ℕ) (C D : ∀ i : ι, Fin (n i) → T.closeds) :
    f.basicPreimage (⨅ i : ι, ⨆ j : Fin (n i), T.basisElem (C i j) (D i j)) =
      ⨅ i : ι, ⨆ j : Fin (n i),
        S.basisElem (f.closedPreimage (C i j)) (f.closedPreimage (D i j)) := by
  rw [f.basicPreimage_iInf]
  refine iInf_congr fun i ↦ ?_
  refine le_antisymm ?_ ?_
  · refine sSup_le fun M' hM' ↦ ?_
    change f.basicImage M' ≤ _ at hM'
    rw [f.basicImage_le_iff_image_subset, f.image_subset_iSup_basisElem_iff] at hM'
    exact hM'
  · exact (f.le_basicPreimage_iff_image_subset _ _).mpr
      ((f.image_subset_iSup_basisElem_iff _ (n i) (C i) (D i)).mpr Subset.rfl)

end BasicImagePreimage

end BasicContinuousMap

end Papers.arxiv_2608_06285
