module

public import PaperLib.Order.Heyting.Semilattice
public import Papers.arxiv_2608_06285.Examples
public import Papers.arxiv_2608_06285.Images
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Heyting.Basic

/-!
# Extension Theorem, Coframe Basic Preimage, and Heyting Semilattice b0-Spaces

This module formalizes Sections 5, 6, and 7 of *Basic zero-dimensional spaces: a unifying framework
for continuity and openness* (`arXiv:2608.06285`, by João Areias and Jorge Picado, CC0 1.0).

## Main declarations

- `BasicContinuousMap.basicPreimage_closedElem`,
  `BasicContinuousMap.basicPreimage_closedElem_mem_closeds`,
  `BasicContinuousMap.basicPreimage_openOfClosed`,
  `BasicContinuousMap.isCompl_basicPreimage_closedElem_openOfClosed`,
  `isBasicContinuous_iff_exists_preimage`, `basicPreimage_unique_of_adj`: extension
  characterization `(BC1')`–`(BC4')` of basic continuous maps via the basic preimage
  `f_← : T.Bd → S.Bd` and uniqueness of the right adjoint basic preimage.
- `BasicContinuousMap.basicPreimage_bot`, `BasicContinuousMap.basicPreimage_sup`,
  `BasicContinuousMap.basicPreimageHom`, `BasicContinuousMap.coe_basicPreimageHom`,
  `BasicContinuousMap.basicPreimageHom_apply`, `BasicContinuousMap.basicPreimage_map_isCompl`:
  the basic preimage `f_← : T.Bd → S.Bd` is a `CoframeHom` and preserves complementary pairs.
- `B0Space.ofHeytingSemilattice`, `closedSet_eq_iInter_closedIdeal_sup_openIdeal`,
  `closedSet_mem_bd_ofHeytingSemilattice`, `openSet_mem_bd_ofHeytingSemilattice`,
  `isCompl_closedSet_openSet_ofHeytingSemilattice`: the b0-space `(H, 𝔠 H, Bd(H))` associated to
  any Heyting semilattice `H`, closedness and complementation of `closedSet a` and `openSet a`.
- `range_nucleus_eq_sInter_ofHeytingSemilattice`, `range_nucleus_mem_bd_ofHeytingSemilattice`:
  every nuclear range `Set.range ν` belongs to `Bd(H)` as `⋂₀ {𝔠 a ⊔ 𝔬 b | ν a = ν b}`.
- `isContinuous_iff_preimage_closed_open`, `BasicContinuousMap.ofHeytingContinuous`,
  `BasicContinuousMap.coe_ofHeytingContinuous`,
  `BasicContinuousMap.closedPreimage_ofHeytingContinuous`,
  `basicPreimage_ofHeytingContinuous_openSet`, `isContinuous_iff_isBasicContinuous_and_monotone`,
  `exists_basicContinuous_not_monotone_heytingSemilattice`: preimage characterization of
  continuous maps ($l$-morphisms) between Heyting semilattices, induced basic continuous maps,
  the open-set basic preimage formula `f_←[𝔬 b] = 𝔬 (f^*(b))`, equivalence between continuity and
  monotone basic continuity, and a finite counterexample showing basic continuous maps between
  Heyting semilattices need not be monotone.

## Source correspondence

- `Basic_Zero_Spaces.tex`:
  - Section 5:
    - Theorem 5.1: `BasicContinuousMap.basicPreimage_closedElem`,
      `BasicContinuousMap.basicPreimage_closedElem_mem_closeds`,
      `BasicContinuousMap.basicPreimage_openOfClosed`,
      `BasicContinuousMap.isCompl_basicPreimage_closedElem_openOfClosed`,
      `isBasicContinuous_iff_exists_preimage`, `basicPreimage_unique_of_adj`.
  - Section 6:
    - Theorem 6.1: `BasicContinuousMap.basicPreimage_bot`,
      `BasicContinuousMap.basicPreimage_sup`, `BasicContinuousMap.basicPreimageHom`,
      `BasicContinuousMap.coe_basicPreimageHom`, `BasicContinuousMap.basicPreimageHom_apply`.
    - Corollary 6.2: `BasicContinuousMap.basicPreimage_map_isCompl`.
  - Section 7:
    - Heyting semilattice b0-space and Proposition 7.1: `B0Space.ofHeytingSemilattice`,
      `closedSet_eq_iInter_closedIdeal_sup_openIdeal`, `closedSet_mem_bd_ofHeytingSemilattice`,
      `openSet_mem_bd_ofHeytingSemilattice`, `isCompl_closedSet_openSet_ofHeytingSemilattice`.
    - Proposition 7.3: `range_nucleus_eq_sInter_ofHeytingSemilattice`,
      `range_nucleus_mem_bd_ofHeytingSemilattice`.
    - Theorem 7.4: `isContinuous_iff_preimage_closed_open`.
    - Proposition 7.5: `BasicContinuousMap.ofHeytingContinuous`,
      `BasicContinuousMap.coe_ofHeytingContinuous`,
      `BasicContinuousMap.closedPreimage_ofHeytingContinuous`.
    - Corollary 7.6:
      `basicPreimage_ofHeytingContinuous_openSet`.
    - Proposition 7.7: `isContinuous_iff_isBasicContinuous_and_monotone`.
    - Remark 7.8: `exists_basicContinuous_not_monotone_heytingSemilattice`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06285

universe u v

open Set Order

/-! ### Section 5: Extension characterization of basic continuous maps -/

namespace BasicContinuousMap

section Extension

variable {S : B0Space.{u}} {T : B0Space.{v}}

/-- On closed domains `T.closedElem C`, the basic preimage `f.basicPreimage` agrees with
`S.closedElem (f.closedPreimage C)`. -/
theorem basicPreimage_closedElem (f : BasicContinuousMap S T) (C : T.closeds) :
    f.basicPreimage (T.closedElem C) = S.closedElem (f.closedPreimage C) := by
  refine le_antisymm ?_ ?_
  · let M : S.Bd := f.basicPreimage (T.closedElem C)
    have hM_img : f '' (M : Set S) ⊆ C.1 :=
      (f.le_basicPreimage_iff_image_subset M (T.closedElem C)).mp le_rfl
    have hdisj : ((M ⊓ S.openOfClosed (f.closedPreimage C) : S.Bd) : Set S) ⊆
        (S.zeroDom : Set S) := by
      rw [Order.ClosureSystem.coe_inf, ← f.preimage_zeroDom]
      intro x ⟨hxM, hxO⟩
      have h1 : f x ∈ (T.closedElem C : Set T) := hM_img ⟨x, hxM, rfl⟩
      have h2 : f x ∈ (T.openOfClosed C : Set T) :=
        f.openOfClosed_closedPreimage_le_preimage C hxO
      have h3 : f x ∈ ((T.closedElem C ⊓ T.openOfClosed C : T.Bd) : Set T) := ⟨h1, h2⟩
      rwa [(T.isCompl_openOfClosed C).inf_eq_bot] at h3
    have hbot : M ⊓ S.openOfClosed (f.closedPreimage C) ≤ ⊥ := hdisj
    have hres := (B0Space.isCompl_residuation_distrib
      (S.isCompl_openOfClosed (f.closedPreimage C)).symm M ⊥).mp (by rwa [inf_comm])
    simpa using hres
  · exact (f.le_basicPreimage_iff_image_subset (S.closedElem (f.closedPreimage C))
      (T.closedElem C)).mpr
      ((f.image_subset_iff_subset_closedPreimage (f.closedPreimage C) C).mpr Subset.rfl)

/-- For every closed domain `C : T.closeds`, the carrier of `f.basicPreimage (T.closedElem C)`
belongs to `S.closeds`. -/
theorem basicPreimage_closedElem_mem_closeds (f : BasicContinuousMap S T) (C : T.closeds) :
    (f.basicPreimage (T.closedElem C) : Set S) ∈ S.closeds := by
  rw [f.basicPreimage_closedElem C]
  exact (f.closedPreimage C).2

/-- On open domains `T.openOfClosed C`, the basic preimage `f.basicPreimage` agrees with
`S.openOfClosed (f.closedPreimage C)`. -/
theorem basicPreimage_openOfClosed (f : BasicContinuousMap S T) (C : T.closeds) :
    f.basicPreimage (T.openOfClosed C) = S.openOfClosed (f.closedPreimage C) := by
  refine le_antisymm ?_ ?_
  · let M : S.Bd := f.basicPreimage (T.openOfClosed C)
    have hM_img : f '' (M : Set S) ⊆ (T.openOfClosed C : Set T) :=
      (f.le_basicPreimage_iff_image_subset M (T.openOfClosed C)).mp le_rfl
    have hdisj : ((M ⊓ S.closedElem (f.closedPreimage C) : S.Bd) : Set S) ⊆
        (S.zeroDom : Set S) := by
      rw [Order.ClosureSystem.coe_inf, B0Space.coe_closedElem, ← f.preimage_zeroDom]
      intro x ⟨hxM, hxC⟩
      have h1 : f x ∈ (T.closedElem C : Set T) := f.closedPreimage_subset_preimage C hxC
      have h2 : f x ∈ (T.openOfClosed C : Set T) := hM_img ⟨x, hxM, rfl⟩
      have h3 : f x ∈ ((T.closedElem C ⊓ T.openOfClosed C : T.Bd) : Set T) := ⟨h1, h2⟩
      rwa [(T.isCompl_openOfClosed C).inf_eq_bot] at h3
    have hbot : M ⊓ S.closedElem (f.closedPreimage C) ≤ ⊥ := hdisj
    have hres := (B0Space.isCompl_residuation_distrib
      (S.isCompl_openOfClosed (f.closedPreimage C)) M ⊥).mp (by rwa [inf_comm])
    simpa using hres
  · exact (f.le_basicPreimage_iff_image_subset (S.openOfClosed (f.closedPreimage C))
      (T.openOfClosed C)).mpr
      (Set.image_subset_iff.mpr (f.openOfClosed_closedPreimage_le_preimage C))

/-- For every closed domain `C : T.closeds`, `f.basicPreimage (T.closedElem C)` and
`f.basicPreimage (T.openOfClosed C)` are complements in `S.Bd`. -/
theorem isCompl_basicPreimage_closedElem_openOfClosed (f : BasicContinuousMap S T)
    (C : T.closeds) :
    IsCompl (f.basicPreimage (T.closedElem C)) (f.basicPreimage (T.openOfClosed C)) := by
  rw [f.basicPreimage_closedElem C, f.basicPreimage_openOfClosed C]
  exact S.isCompl_openOfClosed (f.closedPreimage C)

end Extension

end BasicContinuousMap

/-- **Theorem 5.1 (Extension, part 1)**: A map `f : S → T` between b0-spaces is basic continuous if
and only if `f ⁻¹' T.zeroDom = S.zeroDom` and there exists a map `fPre : T.Bd → S.Bd` satisfying
(BC2')–(BC4'). -/
theorem isBasicContinuous_iff_exists_preimage {S : B0Space.{u}} {T : B0Space.{v}}
    (f : S → T) :
    IsBasicContinuous f ↔
      f ⁻¹' (T.zeroDom : Set T) = (S.zeroDom : Set S) ∧
        ∃ fPre : T.Bd → S.Bd,
          (∀ (M : S.Bd) (K : T.Bd), f '' (M : Set S) ⊆ (K : Set T) ↔ M ≤ fPre K) ∧
          (∀ C : T.closeds, (fPre (T.closedElem C) : Set S) ∈ S.closeds) ∧
          (∀ C : T.closeds, IsCompl (fPre (T.closedElem C)) (fPre (T.openOfClosed C))) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hBC1, fPre, hBC2', hBC3', hBC4'⟩ ↦ ?_⟩
  · let g : BasicContinuousMap S T := hf.toBasicContinuousMap
    refine ⟨g.preimage_zeroDom, g.basicPreimage, ?_, ?_, ?_⟩
    · exact fun M K ↦ (g.le_basicPreimage_iff_image_subset M K).symm
    · exact g.basicPreimage_closedElem_mem_closeds
    · exact g.isCompl_basicPreimage_closedElem_openOfClosed
  · let fCl : T.closeds → S.closeds := fun C ↦ ⟨(fPre (T.closedElem C) : Set S), hBC3' C⟩
    have hfCl_elem : ∀ C : T.closeds, S.closedElem (fCl C) = fPre (T.closedElem C) :=
      fun _ ↦ Subtype.ext rfl
    have hfCl_open : ∀ C : T.closeds, S.openOfClosed (fCl C) = fPre (T.openOfClosed C) :=
      fun C ↦ S.openOfClosed_eq_of_isCompl ((hfCl_elem C).symm ▸ hBC4' C)
    have hfPre_mono : Monotone fPre := fun K₁ K₂ hle ↦
      (hBC2' (fPre K₁) K₂).mp (((hBC2' (fPre K₁) K₁).mpr le_rfl).trans hle)
    refine ⟨hBC1, fCl, ?_, ?_, ?_⟩
    · intro B C
      change f '' (S.closedElem B : Set S) ⊆ (T.closedElem C : Set T) ↔
        S.closedElem B ≤ S.closedElem (fCl C)
      rw [hfCl_elem C]
      exact hBC2' (S.closedElem B) (T.closedElem C)
    · intro C
      rw [hfCl_open C]
      exact Set.image_subset_iff.mp
        ((hBC2' (fPre (T.openOfClosed C)) (T.openOfClosed C)).mpr le_rfl)
    · intro n C D
      refine Set.image_subset_iff.mp ((hBC2' _ _).mpr ?_)
      refine iSup_le fun i ↦ ?_
      rw [B0Space.basisElem_def, hfCl_elem (C i), hfCl_open (D i)]
      have h1 : fPre (T.closedElem (C i)) ≤ fPre (T.basisElem (C i) (D i)) :=
        hfPre_mono le_sup_left
      have h2 : fPre (T.openOfClosed (D i)) ≤ fPre (T.basisElem (C i) (D i)) :=
        hfPre_mono le_sup_right
      exact (sup_le h1 h2).trans (hfPre_mono (le_iSup (fun j ↦ T.basisElem (C j) (D j)) i))

/-- **Theorem 5.1 (Extension, part 2)**: Any map `fPre : T.Bd → S.Bd` satisfying the adjunction
(BC2') for a basic continuous map `f : BasicContinuousMap S T` coincides with `f.basicPreimage`. -/
theorem basicPreimage_unique_of_adj {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) (fPre : T.Bd → S.Bd)
    (hadj : ∀ (M : S.Bd) (K : T.Bd), f '' (M : Set S) ⊆ (K : Set T) ↔ M ≤ fPre K) :
    fPre = f.basicPreimage := by
  funext K
  refine le_antisymm ?_ ?_
  · exact (f.le_basicPreimage_iff_image_subset (fPre K) K).mpr ((hadj (fPre K) K).mpr le_rfl)
  · exact (hadj (f.basicPreimage K) K).mp
      ((f.le_basicPreimage_iff_image_subset (f.basicPreimage K) K).mp le_rfl)

/-! ### Section 6: The basic preimage as a coframe homomorphism -/

namespace BasicContinuousMap

section CoframeHomSection

variable {S : B0Space.{u}} {T : B0Space.{v}}

/-- The basic preimage preserves the bottom basic domain `⊥`. -/
@[simp]
theorem basicPreimage_bot (f : BasicContinuousMap S T) : f.basicPreimage ⊥ = ⊥ := by
  refine le_antisymm ?_ bot_le
  have h1 : (f.basicPreimage ⊥ : Set S) ⊆ f ⁻¹' ((⊥ : T.Bd) : Set T) :=
    f.basicPreimage_le_preimage ⊥
  rwa [f.preimage_bot] at h1

private lemma iSup_fin_add_eq {α : Type*} [CompleteLattice α] {a b : ℕ} (g : Fin (a + b) → α) :
    (⨆ r : Fin (a + b), g r) =
      (⨆ j : Fin a, g (finSumFinEquiv (Sum.inl j))) ⊔
        (⨆ q : Fin b, g (finSumFinEquiv (Sum.inr q))) := by
  rw [← finSumFinEquiv.iSup_comp, iSup_sum]

/-- The basic preimage preserves binary suprema `K ⊔ L`. -/
theorem basicPreimage_sup (f : BasicContinuousMap S T) (K L : T.Bd) :
    f.basicPreimage (K ⊔ L) = f.basicPreimage K ⊔ f.basicPreimage L := by
  rcases T.basis_generates' K with ⟨ι, n, C, D, hK⟩
  rcases T.basis_generates' L with ⟨κ, m, E, F, hL⟩
  let A : ι → T.Bd := fun i ↦ ⨆ j : Fin (n i), T.basisElem (C i j) (D i j)
  let B : κ → T.Bd := fun p ↦ ⨆ q : Fin (m p), T.basisElem (E p q) (F p q)
  let G : ∀ ip : ι × κ, Fin (n ip.1 + m ip.2) → T.closeds :=
    fun ip r ↦ Sum.elim (C ip.1) (E ip.2) (finSumFinEquiv.symm r)
  let H : ∀ ip : ι × κ, Fin (n ip.1 + m ip.2) → T.closeds :=
    fun ip r ↦ Sum.elim (D ip.1) (F ip.2) (finSumFinEquiv.symm r)
  have hKL : K ⊔ L =
      ⨅ ip : ι × κ, ⨆ r : Fin (n ip.1 + m ip.2), T.basisElem (G ip r) (H ip r) := by
    calc
      K ⊔ L = (⨅ i : ι, A i) ⊔ (⨅ p : κ, B p) := by rw [hK, hL]
      _ = ⨅ i : ι, (A i ⊔ ⨅ p : κ, B p) := iInf_sup_eq A (⨅ p : κ, B p)
      _ = ⨅ i : ι, ⨅ p : κ, (A i ⊔ B p) := iInf_congr fun i ↦ sup_iInf_eq (A i) B
      _ = ⨅ ip : ι × κ, (A ip.1 ⊔ B ip.2) :=
          (iInf_prod (f := fun ip : ι × κ ↦ A ip.1 ⊔ B ip.2)).symm
      _ = ⨅ ip : ι × κ, ⨆ r : Fin (n ip.1 + m ip.2), T.basisElem (G ip r) (H ip r) := by
        refine iInf_congr fun ip ↦ ?_
        rw [iSup_fin_add_eq]
        simp [G, H, A, B]
  rw [hKL, f.basicPreimage_sInf_iSup_basisElem]
  have hterm : ∀ ip : ι × κ,
      (⨆ r : Fin (n ip.1 + m ip.2),
        S.basisElem (f.closedPreimage (G ip r)) (f.closedPreimage (H ip r))) =
      (⨆ j : Fin (n ip.1),
          S.basisElem (f.closedPreimage (C ip.1 j)) (f.closedPreimage (D ip.1 j))) ⊔
        (⨆ q : Fin (m ip.2),
          S.basisElem (f.closedPreimage (E ip.2 q)) (f.closedPreimage (F ip.2 q))) := by
    intro ip
    rw [iSup_fin_add_eq]
    simp [G, H]
  simp_rw [hterm]
  let A' : ι → S.Bd := fun i ↦
    ⨆ j : Fin (n i), S.basisElem (f.closedPreimage (C i j)) (f.closedPreimage (D i j))
  let B' : κ → S.Bd := fun p ↦
    ⨆ q : Fin (m p), S.basisElem (f.closedPreimage (E p q)) (f.closedPreimage (F p q))
  calc
    (⨅ ip : ι × κ, (A' ip.1 ⊔ B' ip.2))
      = ⨅ i : ι, ⨅ p : κ, (A' i ⊔ B' p) :=
          iInf_prod (f := fun ip : ι × κ ↦ A' ip.1 ⊔ B' ip.2)
    _ = ⨅ i : ι, (A' i ⊔ ⨅ p : κ, B' p) :=
          iInf_congr fun i ↦ (sup_iInf_eq (A' i) B').symm
    _ = (⨅ i : ι, A' i) ⊔ (⨅ p : κ, B' p) := (iInf_sup_eq A' (⨅ p : κ, B' p)).symm
    _ = f.basicPreimage K ⊔ f.basicPreimage L := by
      rw [hK, hL, f.basicPreimage_sInf_iSup_basisElem, f.basicPreimage_sInf_iSup_basisElem]

/-- **Theorem 6.1**: For every basic continuous map `f : BasicContinuousMap S T`, the basic
preimage `f.basicPreimage : T.Bd → S.Bd` is a `CoframeHom`. -/
@[expose] def basicPreimageHom (f : BasicContinuousMap S T) : CoframeHom T.Bd S.Bd where
  toFun := f.basicPreimage
  map_sup' := f.basicPreimage_sup
  map_bot' := f.basicPreimage_bot
  map_sInf' := f.basicPreimage_sInf

@[simp]
theorem coe_basicPreimageHom (f : BasicContinuousMap S T) :
    ⇑f.basicPreimageHom = f.basicPreimage := rfl

@[simp]
theorem basicPreimageHom_apply (f : BasicContinuousMap S T) (K : T.Bd) :
    f.basicPreimageHom K = f.basicPreimage K := rfl

/-- **Corollary 6.2**: For every basic continuous map `f : BasicContinuousMap S T`, the basic
preimage `f.basicPreimage` preserves complementary pairs in `T.Bd`. -/
theorem basicPreimage_map_isCompl (f : BasicContinuousMap S T) {K L : T.Bd} (h : IsCompl K L) :
    IsCompl (f.basicPreimage K) (f.basicPreimage L) :=
  f.basicPreimageHom.map_isCompl h

end CoframeHomSection

end BasicContinuousMap

/-! ### Section 7: Application to Heyting semilattices -/

section HeytingSemilatticeB0

/-- Generating ideals `{closedIdeal a ⊔ openIdeal b | a, b : H}` in `HeytingSemilattice.Ideal H`. -/
@[expose] def heytingBasisIdeals (H : Type u) [HeytingSemilattice H] :
    Set (HeytingSemilattice.Ideal H) :=
  {I : HeytingSemilattice.Ideal H |
    ∃ a b : H, HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.openIdeal b = I}

/-- Finite joins in `HeytingSemilattice.Ideal H` of elements from `heytingBasisIdeals H`. -/
@[expose] def heytingFinSupIdeals (H : Type u) [HeytingSemilattice H] :
    Set (HeytingSemilattice.Ideal H) :=
  {I : HeytingSemilattice.Ideal H |
    ∃ (n : ℕ) (f : Fin n → HeytingSemilattice.Ideal H),
      (∀ i, f i ∈ heytingBasisIdeals H) ∧ (⨆ i, f i) = I}

/-- Arbitrary meets in `HeytingSemilattice.Ideal H` of elements from `heytingFinSupIdeals H`. -/
@[expose] def heytingBdIdeals (H : Type u) [HeytingSemilattice H] :
    Set (HeytingSemilattice.Ideal H) :=
  {I : HeytingSemilattice.Ideal H | ∃ K ⊆ heytingFinSupIdeals H, sInf K = I}

private lemma isCompl_sup_inf_ideal {H : Type u} [HeytingSemilattice H]
    {a a' b b' : HeytingSemilattice.Ideal H} (ha : IsCompl a a') (hb : IsCompl b b') :
    IsCompl (a ⊔ b) (a' ⊓ b') := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · calc
      (a ⊔ b) ⊓ (a' ⊓ b') = (a ⊓ (a' ⊓ b')) ⊔ (b ⊓ (a' ⊓ b')) := inf_sup_right a b (a' ⊓ b')
      _ = ((a ⊓ a') ⊓ b') ⊔ ((b ⊓ b') ⊓ a') := by
        rw [inf_assoc a a' b', inf_left_comm b a' b', inf_comm a' (b ⊓ b')]
      _ = ⊥ := by rw [ha.inf_eq_bot, hb.inf_eq_bot, bot_inf_eq, bot_inf_eq, bot_sup_eq]
  · calc
      (a ⊔ b) ⊔ (a' ⊓ b') = ((a ⊔ b) ⊔ a') ⊓ ((a ⊔ b) ⊔ b') := sup_inf_left (a ⊔ b) a' b'
      _ = ((a ⊔ a') ⊔ b) ⊓ (a ⊔ (b ⊔ b')) := by rw [sup_right_comm a b a', sup_assoc a b b']
      _ = ⊤ := by rw [ha.sup_eq_top, hb.sup_eq_top, top_sup_eq, sup_top_eq, top_inf_eq]

private lemma mem_heytingFinSupIdeals_of_basis {H : Type u} [HeytingSemilattice H]
    {I : HeytingSemilattice.Ideal H} (hI : I ∈ heytingBasisIdeals H) :
    I ∈ heytingFinSupIdeals H :=
  ⟨1, fun _ ↦ I, fun _ ↦ hI, iSup_unique (f := fun _ : Fin 1 ↦ I)⟩

private lemma bot_mem_heytingFinSupIdeals (H : Type u) [HeytingSemilattice H] :
    (⊥ : HeytingSemilattice.Ideal H) ∈ heytingFinSupIdeals H :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, iSup_of_empty _⟩

private lemma sup_mem_heytingFinSupIdeals {H : Type u} [HeytingSemilattice H]
    {I J : HeytingSemilattice.Ideal H} (hI : I ∈ heytingFinSupIdeals H)
    (hJ : J ∈ heytingFinSupIdeals H) :
    I ⊔ J ∈ heytingFinSupIdeals H := by
  rcases hI with ⟨n, f, hf, rfl⟩
  rcases hJ with ⟨m, g, hg, rfl⟩
  refine ⟨n + m, fun r ↦ Sum.elim f g (finSumFinEquiv.symm r), fun r ↦ ?_, ?_⟩
  · dsimp only
    rcases finSumFinEquiv.symm r with i | j
    · exact hf i
    · exact hg j
  · rw [← finSumFinEquiv.iSup_comp, iSup_sum]
    simp

private lemma finset_sup_mem_heytingFinSupIdeals {H : Type u} [HeytingSemilattice H] {ι : Type*}
    (s : Finset ι) (f : ι → HeytingSemilattice.Ideal H)
    (hf : ∀ i ∈ s, f i ∈ heytingFinSupIdeals H) :
    s.sup f ∈ heytingFinSupIdeals H := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; rw [Finset.sup_empty]; exact bot_mem_heytingFinSupIdeals H
  | @insert k s' _ ih =>
    intro hf
    rw [Finset.sup_insert]
    exact sup_mem_heytingFinSupIdeals (hf k (Finset.mem_insert_self k s'))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isComplemented_of_mem_heytingFinSupIdeals {H : Type u} [HeytingSemilattice H]
    {I : HeytingSemilattice.Ideal H} (hI : I ∈ heytingFinSupIdeals H) :
    IsComplemented I := by
  classical
  rcases hI with ⟨n, f, hf, rfl⟩
  have hcompl_i : ∀ i : Fin n, ∃ c : HeytingSemilattice.Ideal H, IsCompl (f i) c := by
    intro i
    rcases hf i with ⟨a, b, hab⟩
    rw [← hab]
    exact ⟨_, isCompl_sup_inf_ideal (HeytingSemilattice.isCompl_closedIdeal_openIdeal a)
      (HeytingSemilattice.isCompl_closedIdeal_openIdeal b).symm⟩
  have hsup : (⨆ i : Fin n, f i) = Finset.univ.sup f := by
    rw [Finset.sup_eq_iSup]; simp
  rw [hsup]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact isComplemented_bot
  | @insert k s _ ih =>
    rw [Finset.sup_insert]
    rcases hcompl_i k with ⟨ck, hck⟩
    rcases ih with ⟨cs, hcs⟩
    exact ⟨ck ⊓ cs, isCompl_sup_inf_ideal hck hcs⟩

private lemma sup_sInf_eq_iInf_of_isCompl_ideal {H : Type u} [HeytingSemilattice H]
    {w w' : HeytingSemilattice.Ideal H} (hw : IsCompl w w')
    (U : Set (HeytingSemilattice.Ideal H)) :
    w ⊔ sInf U = ⨅ u ∈ U, w ⊔ u := by
  refine le_antisymm (le_iInf₂ fun u hu ↦ sup_le_sup_left (sInf_le hu) w) ?_
  rw [← B0Space.isCompl_residuation_distrib hw.symm]
  refine le_sInf fun u hu ↦ ?_
  rw [B0Space.isCompl_residuation_distrib hw.symm]
  exact iInf₂_le u hu

private lemma mem_heytingBdIdeals_of_finSup {H : Type u} [HeytingSemilattice H]
    {I : HeytingSemilattice.Ideal H} (hI : I ∈ heytingFinSupIdeals H) :
    I ∈ heytingBdIdeals H :=
  ⟨{I}, Set.singleton_subset_iff.mpr hI, sInf_singleton⟩

/-- The top ideal `⊤` belongs to `heytingBdIdeals H`. -/
lemma top_mem_heytingBdIdeals (H : Type u) [HeytingSemilattice H] :
    (⊤ : HeytingSemilattice.Ideal H) ∈ heytingBdIdeals H :=
  ⟨∅, Set.empty_subset _, sInf_empty⟩

private lemma bot_mem_heytingBdIdeals (H : Type u) [HeytingSemilattice H] :
    (⊥ : HeytingSemilattice.Ideal H) ∈ heytingBdIdeals H :=
  mem_heytingBdIdeals_of_finSup (bot_mem_heytingFinSupIdeals H)

/-- `heytingBdIdeals H` is closed under arbitrary meets `sInf`. -/
lemma sInf_mem_heytingBdIdeals {H : Type u} [HeytingSemilattice H]
    {S : Set (HeytingSemilattice.Ideal H)} (hS : S ⊆ heytingBdIdeals H) :
    sInf S ∈ heytingBdIdeals H := by
  refine ⟨⋃₀ {K | K ⊆ heytingFinSupIdeals H ∧ sInf K ∈ S}, ?_, ?_⟩
  · rintro _ ⟨K, hK, ha⟩; exact hK.1 ha
  · refine le_antisymm ?_ ?_
    · refine le_sInf fun x hxS ↦ ?_
      rcases hS hxS with ⟨K, hK, rfl⟩
      exact le_sInf fun a haK ↦ sInf_le ⟨K, ⟨hK, hxS⟩, haK⟩
    · refine le_sInf ?_
      rintro a ⟨K, hK, haK⟩
      exact (sInf_le hK.2).trans (sInf_le haK)

private lemma inf_mem_heytingBdIdeals {H : Type u} [HeytingSemilattice H]
    {I J : HeytingSemilattice.Ideal H} (hI : I ∈ heytingBdIdeals H)
    (hJ : J ∈ heytingBdIdeals H) :
    I ⊓ J ∈ heytingBdIdeals H := by
  rw [← sInf_pair]
  refine sInf_mem_heytingBdIdeals ?_
  rintro x (rfl | rfl) <;> assumption

/-- **Proposition 7.1 (key intersection identity)**: For every element `a` of a Heyting semilattice
`H`, `closedSet a = ⋂ b : H, ((closedIdeal a ⊔ openIdeal b : Ideal H) : Set H)`. -/
theorem closedSet_eq_iInter_closedIdeal_sup_openIdeal {H : Type u} [HeytingSemilattice H] (a : H) :
    HeytingSemilattice.closedSet a =
      ⋂ b : H, ((HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.openIdeal b :
        HeytingSemilattice.Ideal H) : Set H) := by
  ext x
  simp only [HeytingSemilattice.mem_closedSet_iff, Set.mem_iInter, SetLike.mem_coe]
  refine ⟨fun hax b ↦ ?_, fun hx ↦ ?_⟩
  · exact (le_sup_left : HeytingSemilattice.closedIdeal a ≤
      HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.openIdeal b) hax
  · rcases HeytingSemilattice.Ideal.mem_sup_iff.mp (hx (x ⊓ a)) with ⟨a', ha', u, hu, hxu⟩
    rw [HeytingSemilattice.mem_closedIdeal_iff] at ha'
    rw [HeytingSemilattice.mem_openIdeal_iff] at hu
    have htop : (x ⊓ a) ⇨ x = ⊤ :=
      HeytingSemilattice.himp_eq_top_iff.mpr (inf_le_left : x ⊓ a ≤ x)
    have ha'_top : (x ⊓ a) ⇨ a' = ⊤ :=
      HeytingSemilattice.himp_eq_top_iff.mpr (inf_le_right.trans ha')
    rw [← hxu] at htop
    rw [← HeytingSemilattice.himp_inf_distrib, hxu, ha'_top, top_inf_eq, hu] at htop
    rw [← hxu, htop, inf_top_eq]
    exact ha'

private lemma closedIdeal_eq_sInf_ka {H : Type u} [HeytingSemilattice H] (a : H) :
    HeytingSemilattice.closedIdeal a =
      sInf {I : HeytingSemilattice.Ideal H |
        ∃ b : H, HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.openIdeal b = I} := by
  apply SetLike.coe_injective
  rw [HeytingSemilattice.Ideal.coe_sInf, HeytingSemilattice.coe_closedIdeal,
    closedSet_eq_iInter_closedIdeal_sup_openIdeal a]
  ext x
  simp only [Set.mem_sInter, Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro hx _ ⟨I, ⟨b, rfl⟩, rfl⟩
    exact hx b
  · intro hx b
    exact hx _ ⟨_, ⟨b, rfl⟩, rfl⟩

/-- Every closed ideal `closedIdeal a` belongs to `heytingBdIdeals H`. -/
lemma closedIdeal_mem_heytingBdIdeals {H : Type u} [HeytingSemilattice H] (a : H) :
    HeytingSemilattice.closedIdeal a ∈ heytingBdIdeals H :=
  ⟨{I | ∃ b : H, HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.openIdeal b = I},
    fun _ ⟨b, hb⟩ ↦ mem_heytingFinSupIdeals_of_basis ⟨a, b, hb⟩,
    (closedIdeal_eq_sInf_ka a).symm⟩

/-- Every open ideal `openIdeal a` belongs to `heytingBdIdeals H`. -/
lemma openIdeal_mem_heytingBdIdeals {H : Type u} [HeytingSemilattice H] (a : H) :
    HeytingSemilattice.openIdeal a ∈ heytingBdIdeals H := by
  have htop_bot : HeytingSemilattice.closedIdeal (⊤ : H) = ⊥ :=
    SetLike.coe_injective
      (HeytingSemilattice.closedSet_top.trans HeytingSemilattice.Ideal.coe_bot.symm)
  exact mem_heytingBdIdeals_of_finSup
    (mem_heytingFinSupIdeals_of_basis ⟨⊤, a, by rw [htop_bot, bot_sup_eq]⟩)

/-- The closure system `Bd(H)` of basic domains of a Heyting semilattice `H`. -/
abbrev heytingBasicDomains (H : Type u) [HeytingSemilattice H] : Order.ClosureSystem H :=
  Order.ClosureSystem.mk
    {S : Set H | ∃ I ∈ heytingBdIdeals H, (I : Set H) = S}
    ⟨⊤, top_mem_heytingBdIdeals H, HeytingSemilattice.Ideal.coe_top⟩
    (fun 𝒮 h𝒮 ↦ by
      classical
      let I : 𝒮 → HeytingSemilattice.Ideal H := fun S ↦ (h𝒮 S.2).choose
      have hI : ∀ S : 𝒮, I S ∈ heytingBdIdeals H := fun S ↦ (h𝒮 S.2).choose_spec.1
      have hIS : ∀ S : 𝒮, (I S : Set H) = S.1 := fun S ↦ (h𝒮 S.2).choose_spec.2
      refine ⟨sInf (Set.range I), sInf_mem_heytingBdIdeals (by rintro _ ⟨S, rfl⟩; exact hI S), ?_⟩
      ext x
      simp only [HeytingSemilattice.Ideal.coe_sInf, Set.mem_sInter]
      refine ⟨fun hx S hS ↦ ?_, fun hx T hT ↦ ?_⟩
      · have hxI : x ∈ (I ⟨S, hS⟩ : Set H) := hx _ ⟨_, ⟨⟨S, hS⟩, rfl⟩, rfl⟩
        rwa [hIS ⟨S, hS⟩] at hxI
      · rcases hT with ⟨_, ⟨S, rfl⟩, rfl⟩
        have hS_mem : x ∈ S.1 := hx S.1 S.2
        rwa [← hIS S] at hS_mem)

private lemma coe_bot_heytingBasicDomains {H : Type u} [HeytingSemilattice H] :
    ((⊥ : heytingBasicDomains H) : Set H) = HeytingSemilattice.topSingleton := by
  refine Set.Subset.antisymm ?_ ?_
  · exact (bot_le : (⊥ : heytingBasicDomains H) ≤
      ⟨HeytingSemilattice.topSingleton, ⟨⊥, bot_mem_heytingBdIdeals H,
        HeytingSemilattice.Ideal.coe_bot⟩⟩)
  · intro x hx
    rw [HeytingSemilattice.mem_topSingleton_iff.mp hx]
    rcases (⊥ : heytingBasicDomains H).2 with ⟨I, _, hI⟩
    rw [← hI]
    exact I.top_mem

/-- Order isomorphism between `{I : Ideal H // I ∈ heytingBdIdeals H}` and
`heytingBasicDomains H`. -/
@[expose] noncomputable def heytingIdealOrderIso (H : Type u) [HeytingSemilattice H] :
    {I : HeytingSemilattice.Ideal H // I ∈ heytingBdIdeals H} ≃o heytingBasicDomains H where
  toFun I := ⟨(I.1 : Set H), ⟨I.1, I.2, rfl⟩⟩
  invFun M := ⟨M.2.choose, M.2.choose_spec.1⟩
  left_inv I := Subtype.ext (SetLike.coe_injective (Exists.choose_spec (⟨I.1, I.2, rfl⟩ :
    ∃ J ∈ heytingBdIdeals H, (J : Set H) = I.1)).2)
  right_inv M := Subtype.ext M.2.choose_spec.2
  map_rel_iff' := fun {_ _} ↦ Iff.rfl

private lemma sup_heytingBasicDomains_eq_sInf {H : Type u} [HeytingSemilattice H]
    (I₁ I₂ : {I : HeytingSemilattice.Ideal H // I ∈ heytingBdIdeals H})
    (K₁ K₂ : Set (HeytingSemilattice.Ideal H))
    (hK₁ : K₁ ⊆ heytingFinSupIdeals H) (hK₂ : K₂ ⊆ heytingFinSupIdeals H)
    (hI₁ : I₁.1 = sInf K₁) (hI₂ : I₂.1 = sInf K₂) :
    ((heytingIdealOrderIso H I₁ ⊔ heytingIdealOrderIso H I₂ : heytingBasicDomains H) : Set H) =
      ((sInf {C | ∃ A ∈ K₁, ∃ B ∈ K₂, A ⊔ B = C} : HeytingSemilattice.Ideal H) : Set H) := by
  have hsup_mem : sInf {C | ∃ A ∈ K₁, ∃ B ∈ K₂, A ⊔ B = C} ∈ heytingBdIdeals H :=
    ⟨{C | ∃ A ∈ K₁, ∃ B ∈ K₂, A ⊔ B = C},
      (by rintro _ ⟨A, hA, B, hB, rfl⟩; exact sup_mem_heytingFinSupIdeals (hK₁ hA) (hK₂ hB)),
      rfl⟩
  let S₀ : heytingBasicDomains H := heytingIdealOrderIso H ⟨_, hsup_mem⟩
  have hle_S₀ : heytingIdealOrderIso H I₁ ⊔ heytingIdealOrderIso H I₂ ≤ S₀ := by
    refine sup_le ?_ ?_
    · change I₁.1 ≤ sInf {C | ∃ A ∈ K₁, ∃ B ∈ K₂, A ⊔ B = C}
      rw [hI₁]
      refine le_sInf ?_
      rintro _ ⟨A, hA, B, hB, rfl⟩
      exact (sInf_le hA).trans le_sup_left
    · change I₂.1 ≤ sInf {C | ∃ A ∈ K₁, ∃ B ∈ K₂, A ⊔ B = C}
      rw [hI₂]
      refine le_sInf ?_
      rintro _ ⟨A, hA, B, hB, rfl⟩
      exact (sInf_le hB).trans le_sup_right
  have hS₀_le : S₀ ≤ heytingIdealOrderIso H I₁ ⊔ heytingIdealOrderIso H I₂ := by
    let Msup := (heytingIdealOrderIso H).symm
      (heytingIdealOrderIso H I₁ ⊔ heytingIdealOrderIso H I₂)
    have hMsup_eq : heytingIdealOrderIso H Msup =
        heytingIdealOrderIso H I₁ ⊔ heytingIdealOrderIso H I₂ :=
      (heytingIdealOrderIso H).apply_symm_apply _
    rcases Msup.2 with ⟨K₃, hK₃, hM₃⟩
    have hI₁_M : sInf K₁ ≤ Msup.1 := by
      rw [← hI₁]
      change heytingIdealOrderIso H I₁ ≤ heytingIdealOrderIso H Msup
      rw [hMsup_eq]; exact le_sup_left
    have hI₂_M : sInf K₂ ≤ Msup.1 := by
      rw [← hI₂]
      change heytingIdealOrderIso H I₂ ≤ heytingIdealOrderIso H Msup
      rw [hMsup_eq]; exact le_sup_right
    rw [← hMsup_eq]
    change sInf {C | ∃ A ∈ K₁, ∃ B ∈ K₂, A ⊔ B = C} ≤ Msup.1
    rw [← hM₃]
    refine le_sInf fun M hMK₃ ↦ ?_
    rcases isComplemented_of_mem_heytingFinSupIdeals (hK₃ hMK₃) with ⟨M', hM'⟩
    have hMK₁ : sInf K₁ ≤ M := hI₁_M.trans (hM₃ ▸ sInf_le hMK₃)
    have hMK₂ : sInf K₂ ≤ M := hI₂_M.trans (hM₃ ▸ sInf_le hMK₃)
    have h1 : M = ⨅ A ∈ K₁, M ⊔ A := by
      calc
        M = M ⊔ sInf K₁ := (sup_of_le_left hMK₁).symm
        _ = ⨅ A ∈ K₁, M ⊔ A := sup_sInf_eq_iInf_of_isCompl_ideal hM' K₁
    have h2 : M = ⨅ B ∈ K₂, B ⊔ M := by
      calc
        M = M ⊔ sInf K₂ := (sup_of_le_left hMK₂).symm
        _ = ⨅ B ∈ K₂, M ⊔ B := sup_sInf_eq_iInf_of_isCompl_ideal hM' K₂
        _ = ⨅ B ∈ K₂, B ⊔ M := iInf_congr fun B ↦ iInf_congr fun _ ↦ sup_comm M B
    calc
      sInf {C | ∃ A ∈ K₁, ∃ B ∈ K₂, A ⊔ B = C}
        = ⨅ A ∈ K₁, ⨅ B ∈ K₂, A ⊔ B := by
          refine le_antisymm (le_iInf₂ fun A hA ↦ le_iInf₂ fun B hB ↦
              sInf_le ⟨A, hA, B, hB, rfl⟩)
            (le_sInf fun _ ⟨A, hA, B, hB, hEq⟩ ↦ hEq ▸ iInf₂_le_of_le A hA (iInf₂_le B hB))
      _ ≤ ⨅ B ∈ K₂, ⨅ A ∈ K₁, B ⊔ (M ⊔ A) := by
          refine le_iInf₂ fun B hB ↦ le_iInf₂ fun A hA ↦ ?_
          exact (iInf₂_le_of_le A hA (iInf₂_le B hB)).trans
            (by rw [sup_comm A B]; exact sup_le_sup_left le_sup_right B)
      _ = ⨅ B ∈ K₂, (B ⊔ ⨅ A ∈ K₁, M ⊔ A) := by
          refine iInf_congr fun B ↦ iInf_congr fun hB ↦ ?_
          rcases isComplemented_of_mem_heytingFinSupIdeals (hK₂ hB) with ⟨B', hB'⟩
          have hsupU := (sup_sInf_eq_iInf_of_isCompl_ideal hB' ((fun A ↦ M ⊔ A) '' K₁)).symm
          rwa [sInf_image, iInf_image] at hsupU
      _ = M := by rw [← h1, ← h2]
  exact congrArg Subtype.val (le_antisymm hle_S₀ hS₀_le)

private lemma sup_heytingBasicDomains_closed_open {H : Type u} [HeytingSemilattice H] (a b : H) :
    (heytingIdealOrderIso H ⟨HeytingSemilattice.closedIdeal a, closedIdeal_mem_heytingBdIdeals a⟩ ⊔
      heytingIdealOrderIso H ⟨HeytingSemilattice.openIdeal b, openIdeal_mem_heytingBdIdeals b⟩ :
        heytingBasicDomains H) =
      heytingIdealOrderIso H ⟨HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.openIdeal b,
        mem_heytingBdIdeals_of_finSup (mem_heytingFinSupIdeals_of_basis ⟨a, b, rfl⟩)⟩ := by
  let K₁ : Set (HeytingSemilattice.Ideal H) :=
    {I | ∃ d : H, HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.openIdeal d = I}
  let K₂ : Set (HeytingSemilattice.Ideal H) := {HeytingSemilattice.openIdeal b}
  have hK₁ : K₁ ⊆ heytingFinSupIdeals H :=
    fun _ ⟨d, hd⟩ ↦ mem_heytingFinSupIdeals_of_basis ⟨a, d, hd⟩
  have htop_bot : HeytingSemilattice.closedIdeal (⊤ : H) = ⊥ :=
    SetLike.coe_injective
      (HeytingSemilattice.closedSet_top.trans HeytingSemilattice.Ideal.coe_bot.symm)
  have hK₂ : K₂ ⊆ heytingFinSupIdeals H := by
    rintro _ rfl
    exact mem_heytingFinSupIdeals_of_basis ⟨⊤, b, by rw [htop_bot, bot_sup_eq]⟩
  have hcoe := sup_heytingBasicDomains_eq_sInf
    ⟨HeytingSemilattice.closedIdeal a, closedIdeal_mem_heytingBdIdeals a⟩
    ⟨HeytingSemilattice.openIdeal b, openIdeal_mem_heytingBdIdeals b⟩
    K₁ K₂ hK₁ hK₂ (closedIdeal_eq_sInf_ka a) sInf_singleton.symm
  apply Subtype.ext
  rw [hcoe]
  apply congrArg (SetLike.coe : HeytingSemilattice.Ideal H → Set H)
  refine le_antisymm ?_ ?_
  · have hsup : (⨅ u ∈ K₁, HeytingSemilattice.openIdeal b ⊔ u) =
        HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.openIdeal b := by
      have h0 := (sup_sInf_eq_iInf_of_isCompl_ideal
          (HeytingSemilattice.isCompl_closedIdeal_openIdeal b).symm K₁).symm
      rwa [← closedIdeal_eq_sInf_ka a, sup_comm] at h0
    have hle_iInf : sInf {C | ∃ A ∈ K₁, ∃ B ∈ K₂, A ⊔ B = C} ≤
        ⨅ u ∈ K₁, HeytingSemilattice.openIdeal b ⊔ u := by
      refine le_iInf₂ fun A ⟨d, hd⟩ ↦ ?_
      have hmem : A ⊔ HeytingSemilattice.openIdeal b ∈
          {C | ∃ A ∈ K₁, ∃ B ∈ K₂, A ⊔ B = C} := ⟨A, ⟨d, hd⟩, _, rfl, rfl⟩
      exact (sInf_le hmem).trans_eq (sup_comm A (HeytingSemilattice.openIdeal b))
    exact hle_iInf.trans_eq hsup
  · refine le_sInf ?_
    rintro _ ⟨A, ⟨d, rfl⟩, _, rfl, rfl⟩
    have hle : HeytingSemilattice.closedIdeal a ≤
        HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.openIdeal d := le_sup_left
    exact sup_le_sup_right hle (HeytingSemilattice.openIdeal b)

private lemma sup_heytingBasicDomains_finSup {H : Type u} [HeytingSemilattice H]
    {I₁ I₂ : HeytingSemilattice.Ideal H} (h₁ : I₁ ∈ heytingFinSupIdeals H)
    (h₂ : I₂ ∈ heytingFinSupIdeals H)
    (M₁₂ : {I : HeytingSemilattice.Ideal H // I ∈ heytingBdIdeals H})
    (hM₁₂ : M₁₂.1 = I₁ ⊔ I₂) :
    (heytingIdealOrderIso H ⟨I₁, mem_heytingBdIdeals_of_finSup h₁⟩ ⊔
      heytingIdealOrderIso H ⟨I₂, mem_heytingBdIdeals_of_finSup h₂⟩ :
        heytingBasicDomains H) =
      heytingIdealOrderIso H M₁₂ := by
  apply Subtype.ext
  have hcoe := sup_heytingBasicDomains_eq_sInf
    ⟨I₁, mem_heytingBdIdeals_of_finSup h₁⟩ ⟨I₂, mem_heytingBdIdeals_of_finSup h₂⟩
    {I₁} {I₂} (Set.singleton_subset_iff.mpr h₁) (Set.singleton_subset_iff.mpr h₂)
    sInf_singleton.symm sInf_singleton.symm
  rw [hcoe]
  apply congrArg (SetLike.coe : HeytingSemilattice.Ideal H → Set H)
  rw [hM₁₂]
  exact le_antisymm (sInf_le ⟨I₁, rfl, I₂, rfl, rfl⟩)
    (le_sInf fun _ ⟨_, hA, _, hB, hEq⟩ ↦ hEq ▸ hA ▸ hB ▸ le_rfl)

private lemma isCompl_heytingBasicDomains {H : Type u} [HeytingSemilattice H]
    {I₁ I₂ : HeytingSemilattice.Ideal H} (h₁ : I₁ ∈ heytingBdIdeals H)
    (h₂ : I₂ ∈ heytingBdIdeals H) (hc : IsCompl I₁ I₂) :
    IsCompl (heytingIdealOrderIso H ⟨I₁, h₁⟩) (heytingIdealOrderIso H ⟨I₂, h₂⟩) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [Order.ClosureSystem.coe_inf, coe_bot_heytingBasicDomains]
    change (I₁ : Set H) ∩ (I₂ : Set H) = HeytingSemilattice.topSingleton
    rw [← HeytingSemilattice.Ideal.coe_inf, hc.inf_eq_bot, HeytingSemilattice.Ideal.coe_bot]
  · rw [Order.ClosureSystem.coe_top]
    rcases h₁ with ⟨K₁, hK₁, rfl⟩
    rcases h₂ with ⟨K₂, hK₂, rfl⟩
    rw [sup_heytingBasicDomains_eq_sInf ⟨sInf K₁, ⟨K₁, hK₁, rfl⟩⟩ ⟨sInf K₂, ⟨K₂, hK₂, rfl⟩⟩
      K₁ K₂ hK₁ hK₂ rfl rfl]
    have htop : sInf {C | ∃ A ∈ K₁, ∃ B ∈ K₂, A ⊔ B = C} = ⊤ := by
      refine top_unique (le_sInf fun _ ⟨A, hA, B, hB, hEq⟩ ↦ ?_)
      have h1 : ⊤ ≤ sInf K₁ ⊔ sInf K₂ := hc.sup_eq_top.ge
      exact hEq ▸ h1.trans (sup_le_sup (sInf_le hA) (sInf_le hB))
    rw [htop, HeytingSemilattice.Ideal.coe_top]

/-- Distributivity `M₁ ⊓ (M₂ ⊔ M₃) = (M₁ ⊓ M₂) ⊔ (M₁ ⊓ M₃)` in `heytingBasicDomains H`. -/
lemma inf_sup_left_heytingBasicDomains {H : Type u} [HeytingSemilattice H]
    (M₁ M₂ M₃ : heytingBasicDomains H) :
    M₁ ⊓ (M₂ ⊔ M₃) = (M₁ ⊓ M₂) ⊔ (M₁ ⊓ M₃) := by
  let I₁ := (heytingIdealOrderIso H).symm M₁
  let I₂ := (heytingIdealOrderIso H).symm M₂
  let I₃ := (heytingIdealOrderIso H).symm M₃
  have hM₁ : M₁ = heytingIdealOrderIso H I₁ := ((heytingIdealOrderIso H).apply_symm_apply M₁).symm
  have hM₂ : M₂ = heytingIdealOrderIso H I₂ := ((heytingIdealOrderIso H).apply_symm_apply M₂).symm
  have hM₃ : M₃ = heytingIdealOrderIso H I₃ := ((heytingIdealOrderIso H).apply_symm_apply M₃).symm
  rw [hM₁, hM₂, hM₃]
  refine le_antisymm ?_ ?_
  · rcases I₂.2 with ⟨K₂, hK₂, hI₂⟩
    rcases I₃.2 with ⟨K₃, hK₃, hI₃⟩
    have h12 : (heytingIdealOrderIso H I₁ ⊓ heytingIdealOrderIso H I₂) =
        heytingIdealOrderIso H ⟨I₁.1 ⊓ I₂.1, inf_mem_heytingBdIdeals I₁.2 I₂.2⟩ :=
      Subtype.ext (HeytingSemilattice.Ideal.coe_inf I₁.1 I₂.1).symm
    have h13 : (heytingIdealOrderIso H I₁ ⊓ heytingIdealOrderIso H I₃) =
        heytingIdealOrderIso H ⟨I₁.1 ⊓ I₃.1, inf_mem_heytingBdIdeals I₁.2 I₃.2⟩ :=
      Subtype.ext (HeytingSemilattice.Ideal.coe_inf I₁.1 I₃.1).symm
    rw [h12, h13]
    rcases I₁.2 with ⟨K₁, hK₁, hI₁⟩
    let K₁₂ : Set (HeytingSemilattice.Ideal H) := K₁ ∪ K₂
    let K₁₃ : Set (HeytingSemilattice.Ideal H) := K₁ ∪ K₃
    have hK₁₂ : K₁₂ ⊆ heytingFinSupIdeals H := Set.union_subset hK₁ hK₂
    have hK₁₃ : K₁₃ ⊆ heytingFinSupIdeals H := Set.union_subset hK₁ hK₃
    have hI₁₂ : (⟨I₁.1 ⊓ I₂.1, inf_mem_heytingBdIdeals I₁.2 I₂.2⟩ :
        {I : HeytingSemilattice.Ideal H // I ∈ heytingBdIdeals H}).1 = sInf K₁₂ := by
      change I₁.1 ⊓ I₂.1 = sInf (K₁ ∪ K₂)
      rw [← hI₁, ← hI₂, sInf_union]
    have hI₁₃ : (⟨I₁.1 ⊓ I₃.1, inf_mem_heytingBdIdeals I₁.2 I₃.2⟩ :
        {I : HeytingSemilattice.Ideal H // I ∈ heytingBdIdeals H}).1 = sInf K₁₃ := by
      change I₁.1 ⊓ I₃.1 = sInf (K₁ ∪ K₃)
      rw [← hI₁, ← hI₃, sInf_union]
    change ((heytingIdealOrderIso H I₁ ⊓
        (heytingIdealOrderIso H I₂ ⊔ heytingIdealOrderIso H I₃) :
          heytingBasicDomains H) : Set H) ⊆
        ((heytingIdealOrderIso H ⟨I₁.1 ⊓ I₂.1, inf_mem_heytingBdIdeals I₁.2 I₂.2⟩ ⊔
          heytingIdealOrderIso H ⟨I₁.1 ⊓ I₃.1, inf_mem_heytingBdIdeals I₁.2 I₃.2⟩ :
            heytingBasicDomains H) : Set H)
    rw [Order.ClosureSystem.coe_inf,
      sup_heytingBasicDomains_eq_sInf I₂ I₃ K₂ K₃ hK₂ hK₃ hI₂.symm hI₃.symm,
      sup_heytingBasicDomains_eq_sInf _ _ K₁₂ K₁₃ hK₁₂ hK₁₃ hI₁₂ hI₁₃]
    change (I₁.1 : Set H) ∩ (sInf {C | ∃ B ∈ K₂, ∃ D ∈ K₃, B ⊔ D = C} :
      HeytingSemilattice.Ideal H) ⊆
      (sInf {C | ∃ A ∈ K₁ ∪ K₂, ∃ B ∈ K₁ ∪ K₃, A ⊔ B = C} : HeytingSemilattice.Ideal H)
    rw [← HeytingSemilattice.Ideal.coe_inf]
    change I₁.1 ⊓ sInf {C | ∃ B ∈ K₂, ∃ D ∈ K₃, B ⊔ D = C} ≤
      sInf {C | ∃ A ∈ K₁ ∪ K₂, ∃ B ∈ K₁ ∪ K₃, A ⊔ B = C}
    refine le_sInf ?_
    rintro _ ⟨A, hA, B, hB, rfl⟩
    rcases hA with hAK₁ | hAK₂
    · have hleA : I₁.1 ≤ A := by rw [← hI₁]; exact sInf_le hAK₁
      exact inf_le_left.trans (hleA.trans le_sup_left)
    · rcases hB with hBK₁ | hBK₃
      · have hleB : I₁.1 ≤ B := by rw [← hI₁]; exact sInf_le hBK₁
        exact inf_le_left.trans (hleB.trans le_sup_right)
      · exact inf_le_right.trans (sInf_le ⟨A, hAK₂, B, hBK₃, rfl⟩)
  · exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)

/-- Open basic domain `openIdeal a` complementary to a closed domain `C = closedSet a`. -/
noncomputable def openOfClosedHeytingBasicDomains {H : Type u} [HeytingSemilattice H]
    (C : Set.range (HeytingSemilattice.closedSet : H → Set H)) : heytingBasicDomains H :=
  heytingIdealOrderIso H ⟨HeytingSemilattice.openIdeal C.2.choose, openIdeal_mem_heytingBdIdeals _⟩

/-- `openOfClosedHeytingBasicDomains C` complements `C` in `heytingBasicDomains H`. -/
lemma isCompl_openOfClosedHeytingBasicDomains {H : Type u} [HeytingSemilattice H]
    (C : Set.range (HeytingSemilattice.closedSet : H → Set H)) :
    IsCompl
      (⟨C.1, ⟨HeytingSemilattice.closedIdeal C.2.choose,
        closedIdeal_mem_heytingBdIdeals C.2.choose, C.2.choose_spec⟩⟩ : heytingBasicDomains H)
      (openOfClosedHeytingBasicDomains C) := by
  let a : H := C.2.choose
  have ha : HeytingSemilattice.closedSet a = C.1 := C.2.choose_spec
  have hC : (⟨C.1, ⟨HeytingSemilattice.closedIdeal a,
      closedIdeal_mem_heytingBdIdeals a, ha⟩⟩ : heytingBasicDomains H) =
      heytingIdealOrderIso H
        ⟨HeytingSemilattice.closedIdeal a, closedIdeal_mem_heytingBdIdeals a⟩ :=
    Subtype.ext ha.symm
  unfold openOfClosedHeytingBasicDomains
  rw [hC]
  exact isCompl_heytingBasicDomains (closedIdeal_mem_heytingBdIdeals a)
    (openIdeal_mem_heytingBdIdeals a) (HeytingSemilattice.isCompl_closedIdeal_openIdeal a)

private lemma finset_sup_heytingBasicDomains_finSup {H : Type u} [HeytingSemilattice H]
    {ι : Type*} (s : Finset ι) (f : ι → HeytingSemilattice.Ideal H)
    (hf : ∀ i, f i ∈ heytingFinSupIdeals H) :
    (s.sup (fun i ↦ heytingIdealOrderIso H ⟨f i, mem_heytingBdIdeals_of_finSup (hf i)⟩) :
      heytingBasicDomains H) =
      heytingIdealOrderIso H ⟨s.sup f,
        mem_heytingBdIdeals_of_finSup (finset_sup_mem_heytingFinSupIdeals s f fun i _ ↦ hf i)⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    apply Subtype.ext
    rw [coe_bot_heytingBasicDomains]
    change HeytingSemilattice.topSingleton =
      (((∅ : Finset ι).sup f : HeytingSemilattice.Ideal H) : Set H)
    rw [Finset.sup_empty, HeytingSemilattice.Ideal.coe_bot]
  | @insert k s' _ ih =>
    rw [Finset.sup_insert, ih]
    exact sup_heytingBasicDomains_finSup (hf k)
      (finset_sup_mem_heytingFinSupIdeals s' f fun i _ ↦ hf i) _ Finset.sup_insert

/-- **Section 7**: Every Heyting semilattice `H` induces a b0-space `(H, 𝔠 H, Bd(H))` whose
closed domains are `{closedSet a | a : H}` and whose basic domains `Bd(H)` are generated under
arbitrary intersections by finite joins in `HeytingSemilattice.Ideal H` of
`{closedIdeal a ⊔ openIdeal b | a, b : H}`. -/
noncomputable abbrev B0Space.ofHeytingSemilattice (H : Type u) [HeytingSemilattice H] :
    B0Space.{u} where
  Carrier := H
  closeds := Set.range (HeytingSemilattice.closedSet : H → Set H)
  basicDomains := heytingBasicDomains H
  closeds_subset := by
    rintro _ ⟨a, rfl⟩
    exact ⟨HeytingSemilattice.closedIdeal a, closedIdeal_mem_heytingBdIdeals a, rfl⟩
  inf_sup_left := inf_sup_left_heytingBasicDomains
  exists_isCompl_closed C :=
    ⟨openOfClosedHeytingBasicDomains C, isCompl_openOfClosedHeytingBasicDomains C⟩
  basis_generates M := by
    classical
    rcases M.2 with ⟨I, ⟨K, hK, hKI⟩, hIM⟩
    rw [← hIM, ← hKI]
    refine ⟨((↑) : HeytingSemilattice.Ideal H → Set H) '' K, ?_, ?_⟩
    · rintro _ ⟨W, hWK, rfl⟩
      rcases hK hWK with ⟨m, f, hf, hfm⟩
      rw [← hfm]
      have hmem : ∀ i : Fin m, ∃ a b : H,
          HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.openIdeal b = f i := fun i ↦ hf i
      let a : Fin m → H := fun i ↦ (hmem i).choose
      let b : Fin m → H := fun i ↦ (hmem i).choose_spec.choose
      let cA : Fin m → Set.range (HeytingSemilattice.closedSet : H → Set H) := fun i ↦
        ⟨HeytingSemilattice.closedSet (a i), Set.mem_range.mpr ⟨a i, rfl⟩⟩
      let cB : Fin m → Set.range (HeytingSemilattice.closedSet : H → Set H) := fun i ↦
        ⟨HeytingSemilattice.closedSet (b i), Set.mem_range.mpr ⟨b i, rfl⟩⟩
      refine ⟨m, cA, cB, ?_⟩
      have hterm : ∀ i : Fin m,
          ((⟨(cA i).1, ⟨HeytingSemilattice.closedIdeal (a i),
              closedIdeal_mem_heytingBdIdeals (a i), rfl⟩⟩ : heytingBasicDomains H) ⊔
            (⟨openOfClosedHeytingBasicDomains (cB i),
              isCompl_openOfClosedHeytingBasicDomains (cB i)⟩ :
              ∃ O : heytingBasicDomains H, _).choose) =
          heytingIdealOrderIso H ⟨f i, mem_heytingBdIdeals_of_finSup
            (mem_heytingFinSupIdeals_of_basis (hf i))⟩ := by
        intro i
        let wEx : ∃ O : heytingBasicDomains H,
            IsCompl (⟨(cB i).1, ⟨HeytingSemilattice.closedIdeal (b i),
              closedIdeal_mem_heytingBdIdeals (b i), rfl⟩⟩ : heytingBasicDomains H) O :=
          ⟨openOfClosedHeytingBasicDomains (cB i),
            isCompl_openOfClosedHeytingBasicDomains (cB i)⟩
        have hcompl_i := isCompl_heytingBasicDomains (closedIdeal_mem_heytingBdIdeals (b i))
          (openIdeal_mem_heytingBdIdeals (b i))
          (HeytingSemilattice.isCompl_closedIdeal_openIdeal (b i))
        have hchoose_eq : wEx.choose = heytingIdealOrderIso H
            ⟨HeytingSemilattice.openIdeal (b i), openIdeal_mem_heytingBdIdeals (b i)⟩ :=
          B0Space.isCompl_unique_of_inf_sup inf_sup_left_heytingBasicDomains
            wEx.choose_spec hcompl_i
        have hcA_eq : (⟨(cA i).1, ⟨HeytingSemilattice.closedIdeal (a i),
              closedIdeal_mem_heytingBdIdeals (a i), rfl⟩⟩ : heytingBasicDomains H) =
            heytingIdealOrderIso H ⟨HeytingSemilattice.closedIdeal (a i),
              closedIdeal_mem_heytingBdIdeals (a i)⟩ := rfl
        change ((⟨(cA i).1, ⟨HeytingSemilattice.closedIdeal (a i),
            closedIdeal_mem_heytingBdIdeals (a i), rfl⟩⟩ : heytingBasicDomains H) ⊔
              wEx.choose) = _
        rw [hcA_eq, hchoose_eq, sup_heytingBasicDomains_closed_open (a i) (b i)]
        exact Subtype.ext (congrArg SetLike.coe (hmem i).choose_spec.choose_spec)
      have hsup_bd : (⨆ i : Fin m,
          ((⟨(cA i).1, ⟨HeytingSemilattice.closedIdeal (a i),
              closedIdeal_mem_heytingBdIdeals (a i), rfl⟩⟩ : heytingBasicDomains H) ⊔
            (⟨openOfClosedHeytingBasicDomains (cB i),
              isCompl_openOfClosedHeytingBasicDomains (cB i)⟩ :
              ∃ O : heytingBasicDomains H, _).choose)) =
          heytingIdealOrderIso H ⟨⨆ i : Fin m, f i, mem_heytingBdIdeals_of_finSup
            ⟨m, f, hf, rfl⟩⟩ := by
        simp_rw [hterm]
        have hleft : (⨆ i : Fin m, heytingIdealOrderIso H ⟨f i,
              mem_heytingBdIdeals_of_finSup (mem_heytingFinSupIdeals_of_basis (hf i))⟩) =
            Finset.univ.sup (fun i : Fin m ↦ heytingIdealOrderIso H ⟨f i,
              mem_heytingBdIdeals_of_finSup (mem_heytingFinSupIdeals_of_basis (hf i))⟩) := by
          rw [Finset.sup_eq_iSup]; simp
        have hright : (⨆ i : Fin m, f i) = Finset.univ.sup f := by
          rw [Finset.sup_eq_iSup]; simp
        rw [hleft, finset_sup_heytingBasicDomains_finSup Finset.univ f
          fun i ↦ mem_heytingFinSupIdeals_of_basis (hf i)]
        exact Subtype.ext (congrArg SetLike.coe hright.symm)
      exact congrArg Subtype.val hsup_bd.symm
    · exact HeytingSemilattice.Ideal.coe_sInf K

private lemma coe_zeroDom_ofHeytingSemilattice (H : Type u) [HeytingSemilattice H] :
    ((B0Space.ofHeytingSemilattice H).zeroDom : Set H) = HeytingSemilattice.topSingleton :=
  coe_bot_heytingBasicDomains

private lemma coe_openOfClosed_ofHeytingSemilattice {H : Type u} [HeytingSemilattice H]
    (C : (B0Space.ofHeytingSemilattice H).closeds) (a : H)
    (hC : C.1 = HeytingSemilattice.closedSet a) :
    ((B0Space.ofHeytingSemilattice H).openOfClosed C : Set H) = HeytingSemilattice.openSet a := by
  have h1 : (B0Space.ofHeytingSemilattice H).closedElem C =
      heytingIdealOrderIso H ⟨HeytingSemilattice.closedIdeal a,
        closedIdeal_mem_heytingBdIdeals a⟩ := Subtype.ext hC
  have hcompl : IsCompl ((B0Space.ofHeytingSemilattice H).closedElem C)
      (heytingIdealOrderIso H ⟨HeytingSemilattice.openIdeal a,
        openIdeal_mem_heytingBdIdeals a⟩) := by
    rw [h1]
    exact isCompl_heytingBasicDomains (closedIdeal_mem_heytingBdIdeals a)
      (openIdeal_mem_heytingBdIdeals a) (HeytingSemilattice.isCompl_closedIdeal_openIdeal a)
  exact congrArg Subtype.val ((B0Space.ofHeytingSemilattice H).openOfClosed_eq_of_isCompl hcompl)

/-- **Proposition 7.1 (part 1)**: Every closed set `closedSet a` belongs to the basic domains
of `B0Space.ofHeytingSemilattice H`. -/
theorem closedSet_mem_bd_ofHeytingSemilattice (H : Type u) [HeytingSemilattice H] (a : H) :
    HeytingSemilattice.closedSet a ∈ (B0Space.ofHeytingSemilattice H).Bd :=
  ⟨HeytingSemilattice.closedIdeal a, closedIdeal_mem_heytingBdIdeals a, rfl⟩

/-- **Proposition 7.1 (part 2)**: Every open set `openSet a` belongs to the basic domains
of `B0Space.ofHeytingSemilattice H`. -/
theorem openSet_mem_bd_ofHeytingSemilattice (H : Type u) [HeytingSemilattice H] (a : H) :
    HeytingSemilattice.openSet a ∈ (B0Space.ofHeytingSemilattice H).Bd :=
  ⟨HeytingSemilattice.openIdeal a, openIdeal_mem_heytingBdIdeals a, rfl⟩

/-- **Proposition 7.1 (part 3)**: `closedSet a` and `openSet a` form a complementary pair in
`(B0Space.ofHeytingSemilattice H).Bd`. -/
theorem isCompl_closedSet_openSet_ofHeytingSemilattice (H : Type u) [HeytingSemilattice H]
    (a : H) :
    IsCompl
      (⟨HeytingSemilattice.closedSet a, closedSet_mem_bd_ofHeytingSemilattice H a⟩ :
        (B0Space.ofHeytingSemilattice H).Bd)
      ⟨HeytingSemilattice.openSet a, openSet_mem_bd_ofHeytingSemilattice H a⟩ :=
  isCompl_heytingBasicDomains (closedIdeal_mem_heytingBdIdeals a)
    (openIdeal_mem_heytingBdIdeals a) (HeytingSemilattice.isCompl_closedIdeal_openIdeal a)

/-- **Proposition 7.3 (, formula)**: For every nucleus `ν : Nucleus H`,
`Set.range ν` equals `⋂₀ {((closedIdeal a ⊔ openIdeal b : Ideal H) : Set H) | ν a = ν b}`. -/
theorem range_nucleus_eq_sInter_ofHeytingSemilattice {H : Type u} [HeytingSemilattice H]
    (ν : Nucleus H) :
    Set.range ν =
      ⋂₀ {S : Set H | ∃ a b : H, ν a = ν b ∧
        S = ((HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.openIdeal b :
          HeytingSemilattice.Ideal H) : Set H)} := by
  rw [HeytingSemilattice.Nucleus.range_eq_sInter ν]
  ext x
  simp only [Set.mem_sInter, Set.mem_ofPred_eq]
  refine ⟨fun hx S ⟨a, b, hab, hS⟩ ↦ ?_, fun hx S ⟨a, b, hab, hS⟩ ↦ ?_⟩
  · subst hS
    have hmem := hx (Set.image2 (· ⊓ ·) (HeytingSemilattice.closedSet a)
      (HeytingSemilattice.openSet b)) ⟨a, b, hab, rfl⟩
    change x ∈ ((HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.openIdeal b :
      HeytingSemilattice.Ideal H) : Set H)
    rwa [HeytingSemilattice.Ideal.sup_coe_eq_image2_inf]
  · subst hS
    have hmem := hx ((HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.openIdeal b :
      HeytingSemilattice.Ideal H) : Set H) ⟨a, b, hab, rfl⟩
    rwa [SetLike.mem_coe, ← SetLike.mem_coe,
      HeytingSemilattice.Ideal.sup_coe_eq_image2_inf] at hmem

/-- **Proposition 7.3**: Every nuclear range `Set.range ν` belongs to
`(B0Space.ofHeytingSemilattice H).Bd`. -/
theorem range_nucleus_mem_bd_ofHeytingSemilattice {H : Type u} [HeytingSemilattice H]
    (ν : Nucleus H) :
    Set.range ν ∈ (B0Space.ofHeytingSemilattice H).Bd := by
  rw [range_nucleus_eq_sInter_ofHeytingSemilattice ν]
  refine (B0Space.ofHeytingSemilattice H).Bd.sInter_mem ?_
  rintro _ ⟨a, b, _, rfl⟩
  exact ⟨HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.openIdeal b,
    mem_heytingBdIdeals_of_finSup (mem_heytingFinSupIdeals_of_basis ⟨a, b, rfl⟩), rfl⟩

/-- **Theorem 7.4**: Characterization of continuous maps
(`HeytingSemilattice.IsContinuous`) via preimages of `{⊤}`, `closedSet b`, and `openSet b`. -/
theorem isContinuous_iff_preimage_closed_open {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂] (f : H₁ → H₂) :
    HeytingSemilattice.IsContinuous f ↔
      f ⁻¹' HeytingSemilattice.topSingleton = HeytingSemilattice.topSingleton ∧
        ∃ fStar : H₂ → H₁,
          (∀ b : H₂, f ⁻¹' HeytingSemilattice.closedSet b =
            HeytingSemilattice.closedSet (fStar b)) ∧
          (∀ b : H₂, HeytingSemilattice.openSet (fStar b) ⊆
            f ⁻¹' HeytingSemilattice.openSet b) := by
  refine ⟨fun hf ↦ ?_, fun ⟨htop, fStar, hcl, hopen⟩ ↦ ?_⟩
  · rcases hf with ⟨fStar, hgc, htop_f, hinf_f⟩
    refine ⟨?_, fStar, fun b ↦ ?_, fun b x hx ↦ ?_⟩
    · ext x
      simp only [Set.mem_preimage, HeytingSemilattice.mem_topSingleton_iff]
      refine ⟨fun hfx ↦ eq_top_iff.mpr ?_, fun hx ↦ hx ▸ ?_⟩
      · calc
          (⊤ : H₁) = fStar ⊤ := htop_f.symm
          _ = fStar (f x) := by rw [hfx]
          _ ≤ x := hgc.l_u_le x
      · exact hgc.u_top
    · ext x
      simp only [Set.mem_preimage, HeytingSemilattice.mem_closedSet_iff]
      exact (hgc b x).symm
    · rw [Set.mem_preimage, HeytingSemilattice.mem_openSet_iff]
      rw [HeytingSemilattice.mem_openSet_iff] at hx
      have hfrob_eq : f (fStar b ⇨ x) = b ⇨ f x := by
        refine eq_of_forall_le_iff fun c ↦ ?_
        rw [← hgc c (fStar b ⇨ x), HeytingSemilattice.le_himp_iff, ← hinf_f c b,
          hgc (c ⊓ b) x, ← HeytingSemilattice.le_himp_iff]
      rw [← hfrob_eq, hx]
  · have hgc : GaloisConnection fStar f := fun b a ↦ by
      have hmem : a ∈ f ⁻¹' HeytingSemilattice.closedSet b ↔
          a ∈ HeytingSemilattice.closedSet (fStar b) := by rw [hcl b]
      exact hmem.symm
    have hker : ∀ a : H₁, f a = ⊤ → a = ⊤ := fun a ha ↦ by
      have hmem : a ∈ f ⁻¹' HeytingSemilattice.topSingleton := ha
      rw [htop, HeytingSemilattice.mem_topSingleton_iff] at hmem
      exact hmem
    refine (HeytingSemilattice.isContinuous_iff_frobenius f).mpr ⟨hker, fStar, hgc, fun a b ↦ ?_⟩
    refine le_antisymm ?_ ?_
    · rw [HeytingSemilattice.le_himp_iff]
      calc
        f (fStar b ⇨ a) ⊓ b ≤ f (fStar b ⇨ a) ⊓ f (fStar b) :=
          inf_le_inf_left _ (hgc.le_u_l b)
        _ = f ((fStar b ⇨ a) ⊓ fStar b) := hgc.u_inf.symm
        _ ≤ f a := hgc.monotone_u HeytingSemilattice.himp_inf_le
    · have h1 : fStar b ⇨ a ∈ HeytingSemilattice.openSet (fStar b) := ⟨a, rfl⟩
      have h2 : b ⇨ f (fStar b ⇨ a) = f (fStar b ⇨ a) :=
        HeytingSemilattice.mem_openSet_iff.mp (hopen b h1)
      rw [← h2]
      exact HeytingSemilattice.himp_le_himp_left
        (hgc.monotone_u HeytingSemilattice.le_himp)

private lemma iSup_basisElem_ofHeytingSemilattice_coe {H : Type u} [HeytingSemilattice H]
    {n : ℕ} (a b : Fin n → H) :
    ((⨆ i : Fin n, (B0Space.ofHeytingSemilattice H).basisElem
        ⟨HeytingSemilattice.closedSet (a i), Set.mem_range.mpr ⟨a i, rfl⟩⟩
        ⟨HeytingSemilattice.closedSet (b i), Set.mem_range.mpr ⟨b i, rfl⟩⟩ :
        (B0Space.ofHeytingSemilattice H).Bd) : Set H) =
      ((⨆ i : Fin n,
          (HeytingSemilattice.closedIdeal (a i) ⊔ HeytingSemilattice.openIdeal (b i) :
            HeytingSemilattice.Ideal H) : HeytingSemilattice.Ideal H) : Set H) := by
  classical
  let f : Fin n → HeytingSemilattice.Ideal H := fun i ↦
    HeytingSemilattice.closedIdeal (a i) ⊔ HeytingSemilattice.openIdeal (b i)
  have hf : ∀ i, f i ∈ heytingFinSupIdeals H := fun i ↦
    mem_heytingFinSupIdeals_of_basis ⟨a i, b i, rfl⟩
  have hterm : ∀ i : Fin n,
      ((B0Space.ofHeytingSemilattice H).basisElem
        ⟨HeytingSemilattice.closedSet (a i), Set.mem_range.mpr ⟨a i, rfl⟩⟩
        ⟨HeytingSemilattice.closedSet (b i), Set.mem_range.mpr ⟨b i, rfl⟩⟩ :
          heytingBasicDomains H) =
      heytingIdealOrderIso H ⟨f i, mem_heytingBdIdeals_of_finSup (hf i)⟩ := fun i ↦ by
    rw [B0Space.basisElem_def]
    have hcl : (B0Space.ofHeytingSemilattice H).closedElem
        ⟨HeytingSemilattice.closedSet (a i), Set.mem_range.mpr ⟨a i, rfl⟩⟩ =
        heytingIdealOrderIso H ⟨HeytingSemilattice.closedIdeal (a i),
          closedIdeal_mem_heytingBdIdeals (a i)⟩ := rfl
    have hop : (B0Space.ofHeytingSemilattice H).openOfClosed
        ⟨HeytingSemilattice.closedSet (b i), Set.mem_range.mpr ⟨b i, rfl⟩⟩ =
        heytingIdealOrderIso H ⟨HeytingSemilattice.openIdeal (b i),
          openIdeal_mem_heytingBdIdeals (b i)⟩ :=
      Subtype.ext (coe_openOfClosed_ofHeytingSemilattice _ (b i) rfl)
    rw [hcl, hop]
    exact sup_heytingBasicDomains_closed_open (a i) (b i)
  change ((⨆ i : Fin n, (B0Space.ofHeytingSemilattice H).basisElem
      ⟨HeytingSemilattice.closedSet (a i), Set.mem_range.mpr ⟨a i, rfl⟩⟩
      ⟨HeytingSemilattice.closedSet (b i), Set.mem_range.mpr ⟨b i, rfl⟩⟩ :
      heytingBasicDomains H) : Set H) = _
  simp_rw [hterm]
  have hleft : (⨆ i : Fin n, heytingIdealOrderIso H ⟨f i, mem_heytingBdIdeals_of_finSup (hf i)⟩) =
      Finset.univ.sup (fun i : Fin n ↦
        heytingIdealOrderIso H ⟨f i, mem_heytingBdIdeals_of_finSup (hf i)⟩) := by
    rw [Finset.sup_eq_iSup]; simp
  have hright : (⨆ i : Fin n, f i) = Finset.univ.sup f := by
    rw [Finset.sup_eq_iSup]; simp
  rw [hleft, hright, finset_sup_heytingBasicDomains_finSup Finset.univ f hf]
  rfl

/-- **Proposition 7.5**: Every continuous map
`f : H₁ → H₂` between Heyting semilattices induces a `BasicContinuousMap` from
`B0Space.ofHeytingSemilattice H₁` to `B0Space.ofHeytingSemilattice H₂`. -/
@[expose] noncomputable def BasicContinuousMap.ofHeytingContinuous {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂] {f : H₁ → H₂}
    (hf : HeytingSemilattice.IsContinuous f) :
    BasicContinuousMap (B0Space.ofHeytingSemilattice H₁) (B0Space.ofHeytingSemilattice H₂) := by
  classical
  have hpre := (isContinuous_iff_preimage_closed_open f).mp hf
  let fStar : H₂ → H₁ := hpre.2.choose
  have hcl : ∀ b : H₂, f ⁻¹' HeytingSemilattice.closedSet b =
      HeytingSemilattice.closedSet (fStar b) := hpre.2.choose_spec.1
  have hopen : ∀ b : H₂, HeytingSemilattice.openSet (fStar b) ⊆
      f ⁻¹' HeytingSemilattice.openSet b := hpre.2.choose_spec.2
  have hgc : GaloisConnection fStar f := fun b a ↦ by
    have hmem : a ∈ f ⁻¹' HeytingSemilattice.closedSet b ↔
        a ∈ HeytingSemilattice.closedSet (fStar b) := by rw [hcl b]
    exact hmem.symm
  have hfrob : ∀ (a : H₁) (b : H₂), f (fStar b ⇨ a) = b ⇨ f a := by
    rcases hf with ⟨gStar, hgc_g, _, hinf_g⟩
    have hg_eq : fStar = gStar := funext fun b ↦ hgc.l_unique hgc_g (fun _ ↦ rfl)
    subst hg_eq
    intro a b
    refine eq_of_forall_le_iff fun c ↦ ?_
    rw [← hgc c (fStar b ⇨ a), HeytingSemilattice.le_himp_iff, ← hinf_g c b,
      hgc (c ⊓ b) a, ← HeytingSemilattice.le_himp_iff]
  exact
    { toFun := f
      closedPreimage := fun C ↦
        ⟨HeytingSemilattice.closedSet (fStar (Set.mem_range.mp C.2).choose),
          Set.mem_range.mpr ⟨_, rfl⟩⟩
      preimage_zeroDom' := by
        change f ⁻¹' ((B0Space.ofHeytingSemilattice H₂).zeroDom : Set H₂) =
          ((B0Space.ofHeytingSemilattice H₁).zeroDom : Set H₁)
        rw [coe_zeroDom_ofHeytingSemilattice, coe_zeroDom_ofHeytingSemilattice]
        exact hpre.1
      image_subset_iff_subset_closedPreimage' := fun B C ↦ by
        rcases B.2 with ⟨a, ha⟩
        let b : H₂ := (Set.mem_range.mp C.2).choose
        have hb : C.1 = HeytingSemilattice.closedSet b := (Set.mem_range.mp C.2).choose_spec.symm
        change f '' B.1 ⊆ C.1 ↔ B.1 ⊆ HeytingSemilattice.closedSet (fStar b)
        rw [← ha, Set.image_subset_iff, hb, hcl b]
      openOfClosed_closedPreimage_le_preimage' := fun C ↦ by
        let b : H₂ := (Set.mem_range.mp C.2).choose
        have hb : C.1 = HeytingSemilattice.closedSet b := (Set.mem_range.mp C.2).choose_spec.symm
        rw [coe_openOfClosed_ofHeytingSemilattice _ (fStar b) rfl,
          coe_openOfClosed_ofHeytingSemilattice C b hb]
        exact hopen b
      iSup_basisElem_closedPreimage_le_preimage' := fun n C D ↦ by
        let a : Fin n → H₂ := fun i ↦
          (Set.mem_range.mp ((C i).2 : (C i).1 ∈ Set.range HeytingSemilattice.closedSet)).choose
        let b : Fin n → H₂ := fun i ↦
          (Set.mem_range.mp ((D i).2 : (D i).1 ∈ Set.range HeytingSemilattice.closedSet)).choose
        have hCa : ∀ i, (C i).1 = HeytingSemilattice.closedSet (a i) :=
          fun i ↦ (Set.mem_range.mp (C i).2).choose_spec.symm
        have hDb : ∀ i, (D i).1 = HeytingSemilattice.closedSet (b i) :=
          fun i ↦ (Set.mem_range.mp (D i).2).choose_spec.symm
        have hC2 : C = fun i ↦ ⟨HeytingSemilattice.closedSet (a i),
            Set.mem_range.mpr ⟨a i, rfl⟩⟩ := by
          funext i; exact Subtype.ext (hCa i)
        have hD2 : D = fun i ↦ ⟨HeytingSemilattice.closedSet (b i),
            Set.mem_range.mpr ⟨b i, rfl⟩⟩ := by
          funext i; exact Subtype.ext (hDb i)
        change ((⨆ i : Fin n, (B0Space.ofHeytingSemilattice H₁).basisElem
            ⟨HeytingSemilattice.closedSet (fStar (a i)), Set.mem_range.mpr ⟨_, rfl⟩⟩
            ⟨HeytingSemilattice.closedSet (fStar (b i)), Set.mem_range.mpr ⟨_, rfl⟩⟩ :
              (B0Space.ofHeytingSemilattice H₁).Bd) : Set H₁) ⊆
            f ⁻¹' ((⨆ i : Fin n, (B0Space.ofHeytingSemilattice H₂).basisElem
              (C i) (D i) : (B0Space.ofHeytingSemilattice H₂).Bd) : Set H₂)
        rw [hC2, hD2]
        dsimp only
        rw [iSup_basisElem_ofHeytingSemilattice_coe (fun i ↦ fStar (a i)) (fun i ↦ fStar (b i)),
          iSup_basisElem_ofHeytingSemilattice_coe a b]
        let J₁ : Fin n → HeytingSemilattice.Ideal H₁ := fun i ↦
          HeytingSemilattice.closedIdeal (fStar (a i)) ⊔
            HeytingSemilattice.openIdeal (fStar (b i))
        let J₂ : Fin n → HeytingSemilattice.Ideal H₂ := fun i ↦
          HeytingSemilattice.closedIdeal (a i) ⊔ HeytingSemilattice.openIdeal (b i)
        have hsub : ∀ s : Finset (Fin n),
            ((s.sup J₁ : HeytingSemilattice.Ideal H₁) : Set H₁) ⊆
              f ⁻¹' ((s.sup J₂ : HeytingSemilattice.Ideal H₂) : Set H₂) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sup_empty, Finset.sup_empty,
              HeytingSemilattice.Ideal.coe_bot, HeytingSemilattice.Ideal.coe_bot]
            exact hpre.1.symm.subset
          | @insert k s' _ ih =>
            intro x hx
            rw [Finset.sup_insert, SetLike.mem_coe, HeytingSemilattice.Ideal.mem_sup_iff] at hx
            rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
            rw [Set.mem_preimage, hgc.u_inf, Finset.sup_insert, SetLike.mem_coe,
              HeytingSemilattice.Ideal.mem_sup_iff]
            refine ⟨f x₁, ?_, f x₂, ih hx₂, rfl⟩
            rw [HeytingSemilattice.Ideal.mem_sup_iff] at hx₁
            rcases hx₁ with ⟨z, hz, u, hu, rfl⟩
            rw [HeytingSemilattice.mem_closedIdeal_iff] at hz
            rw [HeytingSemilattice.mem_openIdeal_iff] at hu
            refine HeytingSemilattice.Ideal.mem_sup_iff.mpr
              ⟨f z, ?_, f u, ?_, (hgc.u_inf).symm⟩
            · rw [HeytingSemilattice.mem_closedIdeal_iff]
              exact hgc.le_iff_le.mp hz
            · rw [HeytingSemilattice.mem_openIdeal_iff]
              rw [← hfrob u (b k), hu]
        have hfin₁ : (⨆ i : Fin n, J₁ i) = Finset.univ.sup J₁ := by
          rw [Finset.sup_eq_iSup]; simp
        have hfin₂ : (⨆ i : Fin n, J₂ i) = Finset.univ.sup J₂ := by
          rw [Finset.sup_eq_iSup]; simp
        change ((⨆ i : Fin n, J₁ i : HeytingSemilattice.Ideal H₁) : Set H₁) ⊆
          f ⁻¹' ((⨆ i : Fin n, J₂ i : HeytingSemilattice.Ideal H₂) : Set H₂)
        rw [hfin₁, hfin₂]
        exact hsub Finset.univ }

/-- Coercion of `BasicContinuousMap.ofHeytingContinuous hf` agrees with `f`. -/
@[simp]
theorem BasicContinuousMap.coe_ofHeytingContinuous {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂] {f : H₁ → H₂}
    (hf : HeytingSemilattice.IsContinuous f) :
    ⇑(BasicContinuousMap.ofHeytingContinuous hf) = f := by
  dsimp [BasicContinuousMap.ofHeytingContinuous]
  rfl

/-- On closed sets `closedSet b`, the closed preimage of `BasicContinuousMap.ofHeytingContinuous`
equals `closedSet (fStar b)`. -/
theorem BasicContinuousMap.closedPreimage_ofHeytingContinuous {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂] {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f) (b : H₂) :
    ((BasicContinuousMap.ofHeytingContinuous hf).closedPreimage
        ⟨HeytingSemilattice.closedSet b, Set.mem_range.mpr ⟨b, rfl⟩⟩).1 =
      HeytingSemilattice.closedSet (fStar b) := by
  let g := BasicContinuousMap.ofHeytingContinuous hf
  have h1 : (g.closedPreimage ⟨HeytingSemilattice.closedSet b,
      Set.mem_range.mpr ⟨b, rfl⟩⟩).1 ⊆ HeytingSemilattice.closedSet (fStar b) := by
    have hsub := g.closedPreimage_subset_preimage
      ⟨HeytingSemilattice.closedSet b, Set.mem_range.mpr ⟨b, rfl⟩⟩
    intro x hx
    have hx1 : g x ∈ HeytingSemilattice.closedSet b := hsub hx
    dsimp only [g] at hx1
    rw [BasicContinuousMap.coe_ofHeytingContinuous] at hx1
    exact gc.le_iff_le.mpr hx1
  have h2 : HeytingSemilattice.closedSet (fStar b) ⊆
      (g.closedPreimage ⟨HeytingSemilattice.closedSet b,
        Set.mem_range.mpr ⟨b, rfl⟩⟩).1 := by
    refine (g.image_subset_iff_subset_closedPreimage
      ⟨HeytingSemilattice.closedSet (fStar b), Set.mem_range.mpr ⟨fStar b, rfl⟩⟩
      ⟨HeytingSemilattice.closedSet b, Set.mem_range.mpr ⟨b, rfl⟩⟩).mp ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [g]
    rw [BasicContinuousMap.coe_ofHeytingContinuous]
    exact gc.le_iff_le.mp hx
  exact Set.Subset.antisymm h1 h2

/-- **Corollary 7.6**: For a continuous map `f : H₁ → H₂`
between Heyting semilattices with left adjoint `fStar`, the basic preimage of `openSet b` under
`g := BasicContinuousMap.ofHeytingContinuous hf` equals `openSet (fStar b)`. -/
theorem basicPreimage_ofHeytingContinuous_openSet {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂] {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f) (b : H₂) :
    ((BasicContinuousMap.ofHeytingContinuous hf).basicPreimage
        ⟨HeytingSemilattice.openSet b, openSet_mem_bd_ofHeytingSemilattice H₂ b⟩ : Set H₁) =
      HeytingSemilattice.openSet (fStar b) := by
  let g := BasicContinuousMap.ofHeytingContinuous hf
  let C : (B0Space.ofHeytingSemilattice H₂).closeds :=
    ⟨HeytingSemilattice.closedSet b, Set.mem_range.mpr ⟨b, rfl⟩⟩
  have hopen_eq : (⟨HeytingSemilattice.openSet b, openSet_mem_bd_ofHeytingSemilattice H₂ b⟩ :
      (B0Space.ofHeytingSemilattice H₂).Bd) =
      (B0Space.ofHeytingSemilattice H₂).openOfClosed C :=
    Subtype.ext (coe_openOfClosed_ofHeytingSemilattice C b rfl).symm
  rw [hopen_eq, g.basicPreimage_openOfClosed C]
  exact coe_openOfClosed_ofHeytingSemilattice _ (fStar b)
    (BasicContinuousMap.closedPreimage_ofHeytingContinuous gc hf b)

/-- **Proposition 7.7**: A map `f : H₁ → H₂` between Heyting semilattices is continuous
(`HeytingSemilattice.IsContinuous f`) if and only if it is basic continuous between
`B0Space.ofHeytingSemilattice H₁` and `B0Space.ofHeytingSemilattice H₂` and monotone. -/
theorem isContinuous_iff_isBasicContinuous_and_monotone {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂] (f : H₁ → H₂) :
    HeytingSemilattice.IsContinuous f ↔
      IsBasicContinuous (S := B0Space.ofHeytingSemilattice H₁)
        (T := B0Space.ofHeytingSemilattice H₂) f ∧ Monotone f := by
  refine ⟨fun hf ↦ ⟨?_, hf.monotone⟩, fun ⟨hbc, hmono⟩ ↦ ?_⟩
  · have hbc_g := (BasicContinuousMap.ofHeytingContinuous hf).isBasicContinuous
    rwa [BasicContinuousMap.coe_ofHeytingContinuous] at hbc_g
  · let g := hbc.toBasicContinuousMap
    let fStar : H₂ → H₁ := fun b ↦
      (Set.mem_range.mp (g.closedPreimage ⟨HeytingSemilattice.closedSet b,
        Set.mem_range.mpr ⟨b, rfl⟩⟩).2).choose
    have hfStar_spec : ∀ b : H₂, HeytingSemilattice.closedSet (fStar b) =
        (g.closedPreimage ⟨HeytingSemilattice.closedSet b, Set.mem_range.mpr ⟨b, rfl⟩⟩).1 :=
      fun b ↦ (Set.mem_range.mp (g.closedPreimage ⟨HeytingSemilattice.closedSet b,
        Set.mem_range.mpr ⟨b, rfl⟩⟩).2).choose_spec
    have hcl : ∀ b : H₂, f ⁻¹' HeytingSemilattice.closedSet b =
        HeytingSemilattice.closedSet (fStar b) := fun b ↦ by
      ext a
      have ha : a ∈ HeytingSemilattice.closedSet (fStar b) ↔
          HeytingSemilattice.closedSet a ⊆ HeytingSemilattice.closedSet (fStar b) :=
        ⟨fun h x hx ↦ h.trans hx, fun h ↦ h (le_rfl : a ≤ a)⟩
      have hfa : f a ∈ HeytingSemilattice.closedSet b ↔
          f '' HeytingSemilattice.closedSet a ⊆ HeytingSemilattice.closedSet b := by
        refine ⟨?_, fun h ↦ h ⟨a, le_rfl, rfl⟩⟩
        rintro hle _ ⟨x, hx, rfl⟩
        exact hle.trans (hmono hx)
      rw [Set.mem_preimage, hfa, ha, hfStar_spec b]
      exact g.image_subset_iff_subset_closedPreimage
        ⟨HeytingSemilattice.closedSet a, Set.mem_range.mpr ⟨a, rfl⟩⟩
        ⟨HeytingSemilattice.closedSet b, Set.mem_range.mpr ⟨b, rfl⟩⟩
    refine (isContinuous_iff_preimage_closed_open f).mpr ⟨?_, fStar, hcl, fun b ↦ ?_⟩
    · have hbot := g.preimage_zeroDom
      rwa [coe_zeroDom_ofHeytingSemilattice, coe_zeroDom_ofHeytingSemilattice] at hbot
    · have hopen := g.openOfClosed_closedPreimage_le_preimage
        ⟨HeytingSemilattice.closedSet b, Set.mem_range.mpr ⟨b, rfl⟩⟩
      rwa [coe_openOfClosed_ofHeytingSemilattice _ (fStar b) (hfStar_spec b).symm,
        coe_openOfClosed_ofHeytingSemilattice _ b rfl] at hopen

/-! ### Remark 7.8: A non-monotone basic continuous map between Heyting semilattices -/

section Remark78

private def remark78Fun (p : Bool × Bool) : Bool × Bool :=
  match p with
  | (false, false) => (true, false)
  | q => q

private lemma remark78Fun_not_monotone : ¬ Monotone remark78Fun := by
  intro hmono
  have hle : remark78Fun (false, false) ≤ remark78Fun (false, true) :=
    hmono (by simp [Prod.le_def] : (false, false) ≤ (false, true))
  revert hle
  decide

private lemma remark78Fun_ne_false_false {p : Bool × Bool} (hp : p ≠ (false, false)) :
    remark78Fun p = p := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b
  · exact absurd rfl hp
  · rfl
  · rfl
  · rfl

private lemma remark78_closedIdeal_isUpperSet (a : Bool × Bool) :
    IsUpperSet ((HeytingSemilattice.closedIdeal a : HeytingSemilattice.Ideal (Bool × Bool)) :
      Set (Bool × Bool)) := by
  intro x y hxy hx
  exact hx.trans hxy

private lemma remark78_openIdeal_isUpperSet (b : Bool × Bool) :
    IsUpperSet ((HeytingSemilattice.openIdeal b : HeytingSemilattice.Ideal (Bool × Bool)) :
      Set (Bool × Bool)) := by
  intro x y hxy hx
  rw [SetLike.mem_coe, HeytingSemilattice.mem_openIdeal_iff] at hx ⊢
  rcases Prod.le_def.mp hxy with ⟨hxy1, hxy2⟩
  ext
  · have hx1 := congrArg Prod.fst hx
    rw [fst_himp] at hx1 ⊢
    revert hxy1 hx1
    cases b.1 <;> cases x.1 <;> cases y.1 <;> decide
  · have hx2 := congrArg Prod.snd hx
    rw [snd_himp] at hx2 ⊢
    revert hxy2 hx2
    cases b.2 <;> cases x.2 <;> cases y.2 <;> decide

private lemma remark78_sup_isUpperSet {I₁ I₂ : HeytingSemilattice.Ideal (Bool × Bool)}
    (h₁ : IsUpperSet (I₁ : Set (Bool × Bool))) (h₂ : IsUpperSet (I₂ : Set (Bool × Bool))) :
    IsUpperSet ((I₁ ⊔ I₂ : HeytingSemilattice.Ideal (Bool × Bool)) : Set (Bool × Bool)) := by
  intro x y hxy hx
  rcases HeytingSemilattice.Ideal.mem_sup_iff.mp hx with ⟨u, hu, v, hv, rfl⟩
  refine SetLike.mem_coe.mpr (HeytingSemilattice.Ideal.mem_sup_iff.mpr
    ⟨u ⊔ y, h₁ le_sup_left hu, v ⊔ y, h₂ le_sup_left hv, ?_⟩)
  rw [sup_comm u y, sup_comm v y, ← sup_inf_left, sup_eq_left.mpr hxy]

private lemma remark78_iSup_isUpperSet {n : ℕ} (C D : Fin n → Bool × Bool) :
    IsUpperSet ((⨆ i : Fin n,
      (HeytingSemilattice.closedIdeal (C i) ⊔ HeytingSemilattice.openIdeal (D i) :
        HeytingSemilattice.Ideal (Bool × Bool)) :
        HeytingSemilattice.Ideal (Bool × Bool)) : Set (Bool × Bool)) := by
  classical
  let J : Fin n → HeytingSemilattice.Ideal (Bool × Bool) := fun i ↦
    HeytingSemilattice.closedIdeal (C i) ⊔ HeytingSemilattice.openIdeal (D i)
  have hsup : (⨆ i : Fin n, J i) = Finset.univ.sup J := by
    rw [Finset.sup_eq_iSup]; simp
  change IsUpperSet ((⨆ i : Fin n, J i : HeytingSemilattice.Ideal (Bool × Bool)) :
    Set (Bool × Bool))
  rw [hsup]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, HeytingSemilattice.Ideal.coe_bot]
    intro x y hxy hx
    rw [HeytingSemilattice.mem_topSingleton_iff] at hx ⊢
    exact top_unique (hx ▸ hxy)
  | @insert k s _ ih =>
    rw [Finset.sup_insert]
    exact remark78_sup_isUpperSet
      (remark78_sup_isUpperSet (remark78_closedIdeal_isUpperSet (C k))
        (remark78_openIdeal_isUpperSet (D k))) ih

/-- **Remark 7.8**: There exist Heyting semilattices `H₁, H₂` (taking `H₁ = H₂ = Bool × Bool`)
and a basic continuous map `f : BasicContinuousMap (B0Space.ofHeytingSemilattice H₁)
(B0Space.ofHeytingSemilattice H₂)` such that `f` is not monotone (and hence not continuous). -/
theorem exists_basicContinuous_not_monotone_heytingSemilattice :
    ∃ (H₁ H₂ : Type) (_ : HeytingSemilattice H₁) (_ : HeytingSemilattice H₂)
      (f : BasicContinuousMap (B0Space.ofHeytingSemilattice H₁)
        (B0Space.ofHeytingSemilattice H₂)),
      ¬ Monotone f := by
  classical
  let S := B0Space.ofHeytingSemilattice (Bool × Bool)
  let cl : (Bool × Bool) → S.closeds :=
    fun a ↦ ⟨HeytingSemilattice.closedSet a, Set.mem_range.mpr ⟨a, rfl⟩⟩
  let fCl : S.closeds → S.closeds := _root_.id
  have htop_eq : ∀ p : Bool × Bool,
      remark78Fun p = (⊤ : Bool × Bool) ↔ p = (⊤ : Bool × Bool) := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> decide
  have hBC1 :
      remark78Fun ⁻¹' (S.zeroDom : Set (Bool × Bool)) = (S.zeroDom : Set (Bool × Bool)) := by
    rw [coe_zeroDom_ofHeytingSemilattice]
    ext p
    simp only [Set.mem_preimage, HeytingSemilattice.mem_topSingleton_iff]
    exact htop_eq p
  have hcl_iff : ∀ a b : Bool × Bool,
      remark78Fun '' HeytingSemilattice.closedSet a ⊆ HeytingSemilattice.closedSet b ↔
        HeytingSemilattice.closedSet a ⊆ HeytingSemilattice.closedSet b := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Set.subset_def, HeytingSemilattice.mem_closedSet_iff]
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> intro x hx <;>
        (rcases x with ⟨x₁, x₂⟩; cases x₁ <;> cases x₂ <;> simp_all [remark78Fun, Prod.le_def])
  have hBC2 : ∀ B C : S.closeds,
      remark78Fun '' B.1 ⊆ C.1 ↔ B.1 ⊆ (fCl C).1 := fun B C ↦ by
    rcases B.2 with ⟨a, ha⟩
    rcases C.2 with ⟨b, hb⟩
    change remark78Fun '' B.1 ⊆ C.1 ↔ B.1 ⊆ C.1
    rw [← ha, ← hb]
    exact hcl_iff a b
  have hopen_sub : ∀ b : Bool × Bool,
      HeytingSemilattice.openSet b ⊆ remark78Fun ⁻¹' HeytingSemilattice.openSet b := by
    rintro ⟨b₁, b₂⟩ ⟨x₁, x₂⟩ hx
    by_cases hp : (x₁, x₂) = (false, false)
    · rcases Prod.ext_iff.mp hp with ⟨rfl, rfl⟩
      rw [Set.mem_preimage, HeytingSemilattice.mem_openSet_iff]
      rw [HeytingSemilattice.mem_openSet_iff] at hx
      have hx1 : b₁ = true := by
        have h1 := congrArg Prod.fst hx
        rw [fst_himp] at h1
        cases b₁ <;> simp_all
      have hx2 : b₂ = true := by
        have h2 := congrArg Prod.snd hx
        rw [snd_himp] at h2
        cases b₂ <;> simp_all
      subst hx1 hx2
      decide
    · rw [Set.mem_preimage, remark78Fun_ne_false_false hp]
      exact hx
  have hBC3 : ∀ C : S.closeds,
      (S.openOfClosed (fCl C) : Set (Bool × Bool)) ⊆
        remark78Fun ⁻¹' (S.openOfClosed C : Set (Bool × Bool)) := fun C ↦ by
    rcases C.2 with ⟨b, hb⟩
    change (S.openOfClosed C : Set (Bool × Bool)) ⊆
      remark78Fun ⁻¹' (S.openOfClosed C : Set (Bool × Bool))
    rw [coe_openOfClosed_ofHeytingSemilattice C b hb.symm]
    exact hopen_sub b
  have hBC4 : ∀ (n : ℕ) (C D : Fin n → S.closeds),
      ((⨆ i : Fin n, S.basisElem (fCl (C i)) (fCl (D i)) : S.Bd) : Set (Bool × Bool)) ⊆
        remark78Fun ⁻¹' ((⨆ i : Fin n, S.basisElem (C i) (D i) : S.Bd) : Set (Bool × Bool)) := by
    intro n C D
    let a : Fin n → Bool × Bool := fun i ↦ (Set.mem_range.mp ((C i).2 : (C i).1 ∈
      Set.range HeytingSemilattice.closedSet)).choose
    let b : Fin n → Bool × Bool := fun i ↦ (Set.mem_range.mp ((D i).2 : (D i).1 ∈
      Set.range HeytingSemilattice.closedSet)).choose
    have hCa : ∀ i, (C i).1 = HeytingSemilattice.closedSet (a i) :=
      fun i ↦ (Set.mem_range.mp (C i).2).choose_spec.symm
    have hDb : ∀ i, (D i).1 = HeytingSemilattice.closedSet (b i) :=
      fun i ↦ (Set.mem_range.mp (D i).2).choose_spec.symm
    have hC2 : C = fun i ↦ cl (a i) := funext fun i ↦ Subtype.ext (hCa i)
    have hD2 : D = fun i ↦ cl (b i) := funext fun i ↦ Subtype.ext (hDb i)
    change ((⨆ i : Fin n, S.basisElem (C i) (D i) : S.Bd) : Set (Bool × Bool)) ⊆
      remark78Fun ⁻¹' ((⨆ i : Fin n, S.basisElem (C i) (D i) : S.Bd) : Set (Bool × Bool))
    rw [hC2, hD2]
    dsimp only [cl]
    rw [iSup_basisElem_ofHeytingSemilattice_coe a b]
    intro p hp
    rw [Set.mem_preimage]
    by_cases hff : p = (false, false)
    · subst hff
      exact (remark78_iSup_isUpperSet a b)
        (by simp [Prod.le_def] : (false, false) ≤ (true, false)) hp
    · rwa [remark78Fun_ne_false_false hff]
  refine ⟨Bool × Bool, Bool × Bool, inferInstance, inferInstance,
    { toFun := remark78Fun
      closedPreimage := fCl
      preimage_zeroDom' := hBC1
      image_subset_iff_subset_closedPreimage' := hBC2
      openOfClosed_closedPreimage_le_preimage' := hBC3
      iSup_basisElem_closedPreimage_le_preimage' := hBC4 }, ?_⟩
  exact remark78Fun_not_monotone

end Remark78

end HeytingSemilatticeB0

end Papers.arxiv_2608_06285
