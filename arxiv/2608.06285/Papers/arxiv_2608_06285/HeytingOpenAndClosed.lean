module

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2608_06285.ContinuousAndHeyting
public import Papers.arxiv_2608_06285.DualityAndClosedMaps

/-!
# Open and Closed Maps Between Heyting Semilattices and Heyting Lattices

This module formalizes Remark 8.1(2), Section 9, Remark 10.1(2), and Section 11 of *Basic
zero-dimensional spaces: a unifying framework for continuity and openness* (`arXiv:2608.06285`, by
João Areias and Jorge Picado, CC0 1.0).

## Main declarations

- `HeytingSemilattice.IsOpen`, `basicImage_openSet_ofHeytingContinuous`,
  `isBasicOpen_ofHeytingContinuous_iff`: coincidence of open maps and basic open maps for
  continuous maps between Heyting semilattices (Remark 8.1(2)).
- `openSetOrderIso`: the canonical order isomorphism `H ≃o (B0Space.ofHeytingSemilattice H).opens`.
- `frobenius_iff_himp_hom`: equivalence between the Frobenius condition on `f_!` and
  `⇨`-preservation of `f^*` in an adjoint triple `f_! ⊣ f^* ⊣ f` (Lemma 9.2).
- `heytingSemilattice_isOpen_tfae`: five-way Joyal–Tierney characterization of open continuous
  maps between Heyting semilattices (Theorem 9.3).
- `localic_isOpen_iff_completeHeytingHom`: Joyal–Tierney characterization of open localic maps as
  having an adjoint frame homomorphism preserving arbitrary meets and `⇨` (Theorem 9.1).
- `HeytingSemilattice.IsClosed`, `basicImage_closedSet_ofHeytingAlgebra`,
  `isBasicClosed_ofHeytingAlgebra_iff`: coincidence of closed maps and basic closed maps
  for continuous maps between Heyting lattices (Remark 10.1(2)).
- `closedSetOrderIso`: the canonical order anti-isomorphism
  `Hᵒᵈ ≃o (B0Space.ofHeytingSemilattice H).closeds`.
- `heytingAlgebra_isClosed_tfae`: five-way characterization of closed continuous maps
  between Heyting lattices via `f (a ⊔ f^* b) = f a ⊔ b` and `f '' (𝔠 a) = 𝔠 (f a)` (Theorem 11.1).

## Source correspondence

- `Basic_Zero_Spaces.tex`:
  - Remark 8.1(2): `HeytingSemilattice.IsOpen`,
    `basicImage_openSet_ofHeytingContinuous`, `isBasicOpen_ofHeytingContinuous_iff`.
  - Section 9:
    - Theorem 9.1 (Joyal–Tierney Theorem for locales): `localic_isOpen_iff_completeHeytingHom`.
    - Lemma 9.2: `frobenius_iff_himp_hom`.
    - Theorem 9.3: `heytingSemilattice_isOpen_tfae`,
      `heytingSemilattice_isOpen_iff_isBasicOpen`,
      `heytingSemilattice_isOpen_iff_exists_leftAdjoint_frobenius`,
      `heytingSemilattice_isOpen_iff_isRightAdjoint_himp_hom`.
  - Remark 10.1(2): `HeytingSemilattice.IsClosed`,
    `basicImage_closedSet_ofHeytingAlgebra`,
    `isBasicClosed_ofHeytingAlgebra_iff`.
  - Section 11:
    - Theorem 11.1: `heytingAlgebra_isClosed_tfae`,
      `heytingAlgebra_isClosed_iff_isBasicClosed`,
      `heytingAlgebra_isClosed_iff_sup_fStar`,
      `heytingAlgebra_isClosed_iff_image_closedSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06285

universe u v

open Set Order

private lemma iInf_fin_succ_eq {L : Type*} [CompleteLattice L] (n : ℕ) (a : Fin (n + 1) → L) :
    (⨅ i : Fin (n + 1), a i) = a 0 ⊓ ⨅ i : Fin n, a i.succ :=
  le_antisymm
    (le_inf (iInf_le a 0) (le_iInf fun i ↦ iInf_le a i.succ))
    (le_iInf fun i ↦ Fin.cases inf_le_left (fun j ↦ inf_le_right.trans (iInf_le _ j)) i)

private lemma iSup_fin_succ_eq {L : Type*} [CompleteLattice L] (n : ℕ) (a : Fin (n + 1) → L) :
    (⨆ i : Fin (n + 1), a i) = a 0 ⊔ ⨆ i : Fin n, a i.succ :=
  le_antisymm
    (iSup_le fun i ↦
      Fin.cases le_sup_left (fun j ↦ (le_iSup (fun k : Fin n ↦ a k.succ) j).trans le_sup_right) i)
    (sup_le (le_iSup a 0) (iSup_le fun i ↦ le_iSup a i.succ))

/-! ### Remark 8.1(2): Open maps vs basic open maps between Heyting semilattices -/

section HeytingOpenDef

/-- A map `f : H₁ → H₂` between Heyting semilattices is *open* if the image of every open set
`openSet a` is an open set `openSet b` of `H₂`. -/
@[expose] def HeytingSemilattice.IsOpen {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂] (f : H₁ → H₂) : Prop :=
  ∀ a : H₁, f '' HeytingSemilattice.openSet a ∈ Set.range HeytingSemilattice.openSet

/-- Unfolding formula for `HeytingSemilattice.IsOpen`. -/
theorem HeytingSemilattice.isOpen_def {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂] (f : H₁ → H₂) :
    HeytingSemilattice.IsOpen f =
      ∀ a : H₁, f '' HeytingSemilattice.openSet a ∈ Set.range HeytingSemilattice.openSet := rfl

@[simp, grind =]
theorem HeytingSemilattice.isOpen_iff {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂] (f : H₁ → H₂) :
    HeytingSemilattice.IsOpen f ↔
      ∀ a : H₁, f '' HeytingSemilattice.openSet a ∈ Set.range HeytingSemilattice.openSet := Iff.rfl

private lemma coe_openOfClosed_ofHeytingSemilattice' {H : Type u} [HeytingSemilattice H]
    (C : (B0Space.ofHeytingSemilattice H).closeds) (a : H)
    (hC : C.1 = HeytingSemilattice.closedSet a) :
    ((B0Space.ofHeytingSemilattice H).openOfClosed C : Set H) = HeytingSemilattice.openSet a := by
  have h1 : (B0Space.ofHeytingSemilattice H).closedElem C =
      ⟨HeytingSemilattice.closedSet a, closedSet_mem_bd_ofHeytingSemilattice H a⟩ :=
    Subtype.ext hC
  have hcompl : IsCompl ((B0Space.ofHeytingSemilattice H).closedElem C)
      ⟨HeytingSemilattice.openSet a, openSet_mem_bd_ofHeytingSemilattice H a⟩ := by
    rw [h1]
    exact isCompl_closedSet_openSet_ofHeytingSemilattice H a
  exact congrArg Subtype.val ((B0Space.ofHeytingSemilattice H).openOfClosed_eq_of_isCompl hcompl)

/-- On `B0Space.ofHeytingSemilattice H`, the family `opens` equals `Set.range openSet`. -/
theorem opens_ofHeytingSemilattice_eq_range (H : Type u) [HeytingSemilattice H] :
    (B0Space.ofHeytingSemilattice H).opens = Set.range HeytingSemilattice.openSet := by
  ext U
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hCU⟩
    rcases C.2 with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [← hCU]
    exact (coe_openOfClosed_ofHeytingSemilattice' C a ha.symm).symm
  · rintro ⟨a, rfl⟩
    let C : (B0Space.ofHeytingSemilattice H).closeds :=
      ⟨HeytingSemilattice.closedSet a, ⟨a, rfl⟩⟩
    exact ⟨C, coe_openOfClosed_ofHeytingSemilattice' C a rfl⟩

/-- For a continuous map `f : H₁ → H₂` between Heyting semilattices, the basic image of
`openSet a` coincides with the set-theoretic image `f '' openSet a`. -/
theorem basicImage_openSet_ofHeytingContinuous {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {f : H₁ → H₂} (hf : HeytingSemilattice.IsContinuous f) (a : H₁) :
    ((BasicContinuousMap.ofHeytingContinuous hf).basicImage
        ⟨HeytingSemilattice.openSet a, openSet_mem_bd_ofHeytingSemilattice H₁ a⟩ : Set H₂) =
      f '' HeytingSemilattice.openSet a := by
  let g := BasicContinuousMap.ofHeytingContinuous hf
  have hnuc : HeytingSemilattice.IsNuclearRange (f '' HeytingSemilattice.openSet a) :=
    hf.image_isNuclearRange (HeytingSemilattice.isNuclearRange_openSet a)
  let M : (B0Space.ofHeytingSemilattice H₂).Bd :=
    ⟨Set.range hnuc.choose, range_nucleus_mem_bd_ofHeytingSemilattice hnuc.choose⟩
  have hM : (M : Set H₂) = f '' HeytingSemilattice.openSet a := hnuc.choose_spec
  apply Set.Subset.antisymm
  · have hle : g.basicImage
        ⟨HeytingSemilattice.openSet a, openSet_mem_bd_ofHeytingSemilattice H₁ a⟩ ≤ M := by
      rw [g.basicImage_le_iff_image_subset]
      dsimp only [g]
      rw [BasicContinuousMap.coe_ofHeytingContinuous, hM]
    have hle' : (g.basicImage
        ⟨HeytingSemilattice.openSet a, openSet_mem_bd_ofHeytingSemilattice H₁ a⟩ : Set H₂) ⊆
        (M : Set H₂) := Subtype.coe_le_coe.mpr hle
    rwa [hM] at hle'
  · have hsub := g.image_subset_basicImage
      ⟨HeytingSemilattice.openSet a, openSet_mem_bd_ofHeytingSemilattice H₁ a⟩
    dsimp only [g] at hsub
    rwa [BasicContinuousMap.coe_ofHeytingContinuous] at hsub

/-- **Remark 8.1(2)**: A continuous map `f : H₁ → H₂` between
Heyting semilattices is basic open if and only if it is open. -/
theorem isBasicOpen_ofHeytingContinuous_iff {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {f : H₁ → H₂} (hf : HeytingSemilattice.IsContinuous f) :
    (BasicContinuousMap.ofHeytingContinuous hf).IsBasicOpen ↔ HeytingSemilattice.IsOpen f := by
  refine ⟨fun hbo a ↦ ?_, fun ho U ↦ ?_⟩
  · let U : (B0Space.ofHeytingSemilattice H₁).opens :=
      ⟨HeytingSemilattice.openSet a, by rw [opens_ofHeytingSemilattice_eq_range]; exact ⟨a, rfl⟩⟩
    have hmem := hbo U
    rw [opens_ofHeytingSemilattice_eq_range] at hmem
    have hU : (B0Space.ofHeytingSemilattice H₁).openElem U =
        ⟨HeytingSemilattice.openSet a, openSet_mem_bd_ofHeytingSemilattice H₁ a⟩ := rfl
    rwa [hU, basicImage_openSet_ofHeytingContinuous hf a] at hmem
  · have hUmem : U.1 ∈ Set.range (HeytingSemilattice.openSet : H₁ → Set H₁) := by
      rw [← opens_ofHeytingSemilattice_eq_range]
      exact U.2
    rcases hUmem with ⟨a, ha⟩
    have hU : (B0Space.ofHeytingSemilattice H₁).openElem U =
        ⟨HeytingSemilattice.openSet a, openSet_mem_bd_ofHeytingSemilattice H₁ a⟩ :=
      Subtype.ext ha.symm
    rw [hU, basicImage_openSet_ofHeytingContinuous hf a, opens_ofHeytingSemilattice_eq_range]
    exact ho a

end HeytingOpenDef

/-! ### Section 9: Open maps between Heyting semilattices and the Joyal–Tierney Theorem -/

section Section9JoyalTierney

/-- The canonical order isomorphism `a ↦ openSet a` from a Heyting semilattice `H` onto
`(B0Space.ofHeytingSemilattice H).opens`. -/
@[expose] noncomputable def openSetOrderIso (H : Type u) [HeytingSemilattice H] :
    H ≃o (B0Space.ofHeytingSemilattice H).opens :=
  OrderIso.ofSurjective
    { toFun := fun a ↦ ⟨HeytingSemilattice.openSet a,
        by rw [opens_ofHeytingSemilattice_eq_range]; exact ⟨a, rfl⟩⟩
      inj' := fun _ _ h ↦ le_antisymm
        (HeytingSemilattice.openSet_subset_openSet_iff.mp (congrArg Subtype.val h).le)
        (HeytingSemilattice.openSet_subset_openSet_iff.mp (congrArg Subtype.val h).ge)
      map_rel_iff' := HeytingSemilattice.openSet_subset_openSet_iff }
    (fun U ↦ by
      have hU : U.1 ∈ Set.range (HeytingSemilattice.openSet : H → Set H) := by
        rw [← opens_ofHeytingSemilattice_eq_range]
        exact U.2
      rcases hU with ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩)

@[simp]
theorem coe_openSetOrderIso_apply {H : Type u} [HeytingSemilattice H] (a : H) :
    ((openSetOrderIso H a : (B0Space.ofHeytingSemilattice H).opens) : Set H) =
      HeytingSemilattice.openSet a := rfl

theorem openElem_openSetOrderIso {H : Type u} [HeytingSemilattice H] (a : H) :
    (B0Space.ofHeytingSemilattice H).openElem (openSetOrderIso H a) =
      ⟨HeytingSemilattice.openSet a, openSet_mem_bd_ofHeytingSemilattice H a⟩ := rfl

private lemma openSet_inf_ofHeytingSemilattice {H : Type u} [HeytingSemilattice H] (a b : H) :
    HeytingSemilattice.openSet (a ⊓ b) =
      HeytingSemilattice.openSet a ∩ HeytingSemilattice.openSet b := by
  ext x
  simp only [HeytingSemilattice.mem_openSet_iff, Set.mem_inter_iff, ← HeytingSemilattice.himp_himp]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by rw [hb, ha]⟩
  · calc a ⇨ x = a ⇨ (a ⇨ (b ⇨ x)) := congrArg (a ⇨ ·) h.symm
      _ = a ⇨ (b ⇨ x) := HeytingSemilattice.himp_idem a (b ⇨ x)
      _ = x := h
  · calc b ⇨ x = b ⇨ (a ⇨ (b ⇨ x)) := congrArg (b ⇨ ·) h.symm
      _ = a ⇨ (b ⇨ (b ⇨ x)) := HeytingSemilattice.himp_himp_comm b a (b ⇨ x)
      _ = a ⇨ (b ⇨ x) := by rw [HeytingSemilattice.himp_idem]
      _ = x := h

/-- **Lemma 9.2 (, `\cite{EPP}`)**: For an adjoint triple `f_! ⊣ f^* ⊣ f`
between Heyting semilattices, `f_!` satisfies the Frobenius condition `f_!(a ⊓ f^*(b)) = f_!(a) ⊓ b`
if and only if `f^*` preserves Heyting implication `f^*(b ⇨ c) = f^*(b) ⇨ f^*(c)`. -/
theorem frobenius_iff_himp_hom {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {fShriek : H₁ → H₂} {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc₁ : GaloisConnection fShriek fStar) (_gc₂ : GaloisConnection fStar f) :
    (∀ (a : H₁) (b : H₂), fShriek (a ⊓ fStar b) = fShriek a ⊓ b) ↔
      (∀ (b c : H₂), fStar (b ⇨ c) = fStar b ⇨ fStar c) := by
  refine ⟨fun hfrob b c ↦ le_antisymm ?_ ?_, fun hhimp a b ↦ le_antisymm ?_ ?_⟩
  · rw [HeytingSemilattice.le_himp_iff, ← gc₁.u_inf]
    exact gc₁.monotone_u HeytingSemilattice.himp_inf_le
  · rw [← gc₁.le_iff_le, HeytingSemilattice.le_himp_iff, ← hfrob (fStar b ⇨ fStar c) b,
      gc₁.le_iff_le, ← HeytingSemilattice.le_himp_iff]
  · exact le_inf (gc₁.monotone_l inf_le_left) (gc₁.le_iff_le.mpr inf_le_right)
  · rw [← HeytingSemilattice.le_himp_iff, gc₁.le_iff_le, hhimp, HeytingSemilattice.le_himp_iff]
    exact gc₁.le_u_l _

private lemma openPreimage_ofHeytingContinuous_eq {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f) (b : H₂) :
    (BasicContinuousMap.ofHeytingContinuous hf).openPreimage (openSetOrderIso H₂ b) =
      openSetOrderIso H₁ (fStar b) := by
  apply Subtype.ext
  exact basicPreimage_ofHeytingContinuous_openSet gc hf b

private lemma openSetOrderIso_inf_fStar {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f) (a : H₁) (b : H₂) :
    (((B0Space.ofHeytingSemilattice H₁).openElem (openSetOrderIso H₁ a) ⊓
        (BasicContinuousMap.ofHeytingContinuous hf).basicPreimage
          ((B0Space.ofHeytingSemilattice H₂).openElem (openSetOrderIso H₂ b)) :
        (B0Space.ofHeytingSemilattice H₁).Bd) : Set H₁) =
      HeytingSemilattice.openSet (a ⊓ fStar b) := by
  have heq : (((B0Space.ofHeytingSemilattice H₁).openElem (openSetOrderIso H₁ a) ⊓
        (BasicContinuousMap.ofHeytingContinuous hf).basicPreimage
          ((B0Space.ofHeytingSemilattice H₂).openElem (openSetOrderIso H₂ b)) :
        (B0Space.ofHeytingSemilattice H₁).Bd) : Set H₁) =
      HeytingSemilattice.openSet a ∩
        ((BasicContinuousMap.ofHeytingContinuous hf).basicPreimage
          ⟨HeytingSemilattice.openSet b, openSet_mem_bd_ofHeytingSemilattice H₂ b⟩ : Set H₁) :=
    rfl
  rw [heq, basicPreimage_ofHeytingContinuous_openSet gc hf b]
  exact (openSet_inf_ofHeytingSemilattice a (fStar b)).symm

private lemma iInf_opens_mem_ofHeytingSemilattice (H : Type u) [HeytingSemilattice H]
    (n : ℕ) (U : Fin n → (B0Space.ofHeytingSemilattice H).opens) :
    ((⨅ i : Fin n, (B0Space.ofHeytingSemilattice H).openElem (U i) :
        (B0Space.ofHeytingSemilattice H).Bd) : Set H) ∈
      (B0Space.ofHeytingSemilattice H).opens := by
  rw [opens_ofHeytingSemilattice_eq_range]
  induction n with
  | zero =>
    refine ⟨⊤, ?_⟩
    rw [iInf_of_empty, Order.ClosureSystem.coe_top, HeytingSemilattice.openSet_top]
  | succ n ih =>
    rcases ih (fun i ↦ U i.succ) with ⟨b, hb⟩
    have h0 : (U 0).1 ∈ Set.range (HeytingSemilattice.openSet : H → Set H) := by
      rw [← opens_ofHeytingSemilattice_eq_range]
      exact (U 0).2
    rcases h0 with ⟨a, ha⟩
    refine ⟨a ⊓ b, ?_⟩
    rw [iInf_fin_succ_eq, Order.ClosureSystem.coe_inf, B0Space.coe_openElem, ← ha, ← hb]
    exact openSet_inf_ofHeytingSemilattice a b

private lemma basicImage_openElem_approx_ofHeytingContinuous {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {f : H₁ → H₂} (hf : HeytingSemilattice.IsContinuous f)
    (U : (B0Space.ofHeytingSemilattice H₁).opens) :
    (BasicContinuousMap.ofHeytingContinuous hf).basicImage
        ((B0Space.ofHeytingSemilattice H₁).openElem U) =
      sInf {M : (B0Space.ofHeytingSemilattice H₂).Bd |
        ∃ (V W : (B0Space.ofHeytingSemilattice H₂).opens)
          (V' : (B0Space.ofHeytingSemilattice H₂).Bd),
          IsCompl ((B0Space.ofHeytingSemilattice H₂).openElem V) V' ∧
          M = V' ⊔ (B0Space.ofHeytingSemilattice H₂).openElem W ∧
          (BasicContinuousMap.ofHeytingContinuous hf).basicImage
            ((B0Space.ofHeytingSemilattice H₁).openElem U) ≤ M} := by
  have hUmem : U.1 ∈ Set.range (HeytingSemilattice.openSet : H₁ → Set H₁) := by
    rw [← opens_ofHeytingSemilattice_eq_range]
    exact U.2
  rcases hUmem with ⟨a, ha⟩
  have hU : (B0Space.ofHeytingSemilattice H₁).openElem U =
      ⟨HeytingSemilattice.openSet a, openSet_mem_bd_ofHeytingSemilattice H₁ a⟩ :=
    Subtype.ext ha.symm
  rw [hU]
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨_, _, _, _, rfl, hle⟩
    exact hle
  · have hnuc : HeytingSemilattice.IsNuclearRange (f '' HeytingSemilattice.openSet a) :=
      hf.image_isNuclearRange (HeytingSemilattice.isNuclearRange_openSet a)
    rcases hnuc with ⟨ν, hν⟩
    apply Subtype.coe_le_coe.mp
    rw [basicImage_openSet_ofHeytingContinuous hf a, ← hν,
      range_nucleus_eq_sInter_ofHeytingSemilattice ν]
    refine Set.sInter_subset_sInter ?_
    rintro _ ⟨x, z, hxz, rfl⟩
    let V : (B0Space.ofHeytingSemilattice H₂).opens := openSetOrderIso H₂ x
    let W : (B0Space.ofHeytingSemilattice H₂).opens := openSetOrderIso H₂ z
    let V' : (B0Space.ofHeytingSemilattice H₂).Bd :=
      ⟨HeytingSemilattice.closedSet x, closedSet_mem_bd_ofHeytingSemilattice H₂ x⟩
    have hcompl : IsCompl ((B0Space.ofHeytingSemilattice H₂).openElem V) V' :=
      (isCompl_closedSet_openSet_ofHeytingSemilattice H₂ x).symm
    let I₀ : HeytingSemilattice.Ideal H₂ :=
      HeytingSemilattice.closedIdeal x ⊔ HeytingSemilattice.openIdeal z
    let M₀ : (B0Space.ofHeytingSemilattice H₂).Bd :=
      ⟨(I₀ : Set H₂), ⟨I₀, ⟨{I₀}, Set.singleton_subset_iff.mpr
        ⟨1, fun _ ↦ I₀, fun _ ↦ ⟨x, z, rfl⟩, iSup_unique (f := fun _ : Fin 1 ↦ I₀)⟩,
        sInf_singleton⟩, rfl⟩⟩
    have hM_eq : ((V' ⊔ (B0Space.ofHeytingSemilattice H₂).openElem W :
        (B0Space.ofHeytingSemilattice H₂).Bd) : Set H₂) =
        ((HeytingSemilattice.closedIdeal x ⊔ HeytingSemilattice.openIdeal z :
          HeytingSemilattice.Ideal H₂) : Set H₂) := by
      have heq_bd : V' ⊔ (B0Space.ofHeytingSemilattice H₂).openElem W = M₀ := by
        refine le_antisymm (sup_le ?_ ?_) ?_
        · exact Subtype.coe_le_coe.mp
            (le_sup_left : HeytingSemilattice.closedIdeal x ≤ I₀)
        · exact Subtype.coe_le_coe.mp
            (le_sup_right : HeytingSemilattice.openIdeal z ≤ I₀)
        · rcases (V' ⊔ (B0Space.ofHeytingSemilattice H₂).openElem W).2 with ⟨I, _, hI⟩
          have hxI : HeytingSemilattice.closedIdeal x ≤ I := by
            intro y hy
            change y ∈ (I : Set H₂)
            rw [hI]
            exact (le_sup_left : V' ≤ V' ⊔ (B0Space.ofHeytingSemilattice H₂).openElem W) hy
          have hzI : HeytingSemilattice.openIdeal z ≤ I := by
            intro y hy
            change y ∈ (I : Set H₂)
            rw [hI]
            exact (le_sup_right : (B0Space.ofHeytingSemilattice H₂).openElem W ≤
              V' ⊔ (B0Space.ofHeytingSemilattice H₂).openElem W) hy
          apply Subtype.coe_le_coe.mp
          rw [← hI]
          exact sup_le hxI hzI
      exact congrArg Subtype.val heq_bd
    have himg_le : (BasicContinuousMap.ofHeytingContinuous hf).basicImage
        ⟨HeytingSemilattice.openSet a, openSet_mem_bd_ofHeytingSemilattice H₁ a⟩ ≤
        V' ⊔ (B0Space.ofHeytingSemilattice H₂).openElem W := by
      apply Subtype.coe_le_coe.mp
      rw [basicImage_openSet_ofHeytingContinuous hf a, ← hν,
        range_nucleus_eq_sInter_ofHeytingSemilattice ν, hM_eq]
      exact Set.sInter_subset_of_mem ⟨x, z, hxz, rfl⟩
    exact ⟨V' ⊔ (B0Space.ofHeytingSemilattice H₂).openElem W,
      ⟨V, W, V', hcompl, rfl, himg_le⟩, hM_eq⟩

/-- The open domain `openSet a ∩ f_←[openSet b]` inside
`(B0Space.ofHeytingSemilattice H₁).opens`. -/
@[expose] noncomputable def openInfPreimage {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f)
    (a : H₁) (b : H₂) : (B0Space.ofHeytingSemilattice H₁).opens :=
  ⟨(((B0Space.ofHeytingSemilattice H₁).openElem (openSetOrderIso H₁ a) ⊓
      (BasicContinuousMap.ofHeytingContinuous hf).basicPreimage
        ((B0Space.ofHeytingSemilattice H₂).openElem (openSetOrderIso H₂ b)) :
      (B0Space.ofHeytingSemilattice H₁).Bd) : Set H₁),
    by
      rw [openSetOrderIso_inf_fStar gc hf a b, opens_ofHeytingSemilattice_eq_range]
      exact ⟨a ⊓ fStar b, rfl⟩⟩

/-- Unfolding formula for `openInfPreimage`. -/
theorem openInfPreimage_def {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f)
    (a : H₁) (b : H₂) :
    (openInfPreimage gc hf a b : Set H₁) =
      (((B0Space.ofHeytingSemilattice H₁).openElem (openSetOrderIso H₁ a) ⊓
        (BasicContinuousMap.ofHeytingContinuous hf).basicPreimage
          ((B0Space.ofHeytingSemilattice H₂).openElem (openSetOrderIso H₂ b)) :
        (B0Space.ofHeytingSemilattice H₁).Bd) : Set H₁) := rfl

private lemma openInfPreimage_eq {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f)
    (a : H₁) (b : H₂) :
    openInfPreimage gc hf a b = openSetOrderIso H₁ (a ⊓ fStar b) :=
  Subtype.ext (openSetOrderIso_inf_fStar gc hf a b)

/-- **Theorem 9.3**: The following five conditions are equivalent for a
continuous map `f : H₁ → H₂` between Heyting semilattices with left adjoint `fStar : H₂ → H₁`:
- `(i)` `f` is open (`HeytingSemilattice.IsOpen f`);
- `(ii)` `f` is basic open (`(BasicContinuousMap.ofHeytingContinuous hf).IsBasicOpen`);
- `(iii)` `f_←^𝔬 : opens(H₂) → opens(H₁)` has a left adjoint `h : opens(H₁) → opens(H₂)`
  satisfying the Frobenius condition `h (𝔬 a ⊓ f_←[𝔬 b]) = h (𝔬 a) ⊓ 𝔬 b`;
- `(iv)` `fStar` has a left adjoint `fShriek : H₁ → H₂` satisfying
  `fShriek (a ⊓ fStar b) = fShriek a ⊓ b`;
- `(v)` `fStar` is a right adjoint preserving Heyting implication
  `fStar (b ⇨ c) = fStar b ⇨ fStar c`. -/
theorem heytingSemilattice_isOpen_tfae {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f) :
    List.TFAE [
      HeytingSemilattice.IsOpen f,
      (BasicContinuousMap.ofHeytingContinuous hf).IsBasicOpen,
      ∃ h : (B0Space.ofHeytingSemilattice H₁).opens → (B0Space.ofHeytingSemilattice H₂).opens,
        GaloisConnection h (BasicContinuousMap.ofHeytingContinuous hf).openPreimage ∧
        ∀ (a : H₁) (b : H₂),
          (h (openInfPreimage gc hf a b) : Set H₂) =
            (h (openSetOrderIso H₁ a) : Set H₂) ∩ HeytingSemilattice.openSet b,
      ∃ fShriek : H₁ → H₂,
        GaloisConnection fShriek fStar ∧
        ∀ (a : H₁) (b : H₂), fShriek (a ⊓ fStar b) = fShriek a ⊓ b,
      ∃ fShriek : H₁ → H₂,
        GaloisConnection fShriek fStar ∧
        ∀ (b c : H₂), fStar (b ⇨ c) = fStar b ⇨ fStar c
    ] := by
  let g := BasicContinuousMap.ofHeytingContinuous hf
  let e₁ := openSetOrderIso H₁
  let e₂ := openSetOrderIso H₂
  tfae_have 1 ↔ 2 := (isBasicOpen_ofHeytingContinuous_iff hf).symm
  tfae_have 2 ↔ 3 := by
    rw [isBasicOpen_iff_exists_leftAdjoint_openPreimage
      (iInf_opens_mem_ofHeytingSemilattice H₁)
      (iInf_opens_mem_ofHeytingSemilattice H₂)
      g (basicImage_openElem_approx_ofHeytingContinuous hf)]
    refine ⟨fun ⟨h, hgc, hfrob⟩ ↦ ⟨h, hgc, fun a b ↦ ?_⟩,
      fun ⟨h, hgc, hfrob⟩ ↦ ⟨h, hgc, fun U V ↦ ?_⟩⟩
    · exact congrArg Subtype.val (hfrob (e₁ a) (e₂ b))
    · rcases e₁.surjective U with ⟨a, rfl⟩
      rcases e₂.surjective V with ⟨b, rfl⟩
      apply Subtype.ext
      exact hfrob a b
  tfae_have 3 ↔ 4 := by
    refine ⟨fun ⟨h, hgc, hfrob⟩ ↦ ?_, fun ⟨fShriek, hgc, hfrob⟩ ↦ ?_⟩
    · refine ⟨fun a ↦ e₂.symm (h (e₁ a)), fun a b ↦ ?_, fun a b ↦ ?_⟩
      · rw [e₂.symm_apply_le, hgc, openPreimage_ofHeytingContinuous_eq gc hf, e₁.le_iff_le]
      · apply e₂.injective
        rw [e₂.apply_symm_apply]
        apply Subtype.ext
        have hstep := hfrob a b
        rw [openInfPreimage_eq gc hf a b] at hstep
        dsimp only [e₁, e₂] at hstep ⊢
        rw [hstep, coe_openSetOrderIso_apply, openSet_inf_ofHeytingSemilattice,
          ← coe_openSetOrderIso_apply ((openSetOrderIso H₂).symm _),
          (openSetOrderIso H₂).apply_symm_apply]
    · let h : (B0Space.ofHeytingSemilattice H₁).opens → (B0Space.ofHeytingSemilattice H₂).opens :=
        fun U ↦ e₂ (fShriek (e₁.symm U))
      refine ⟨h, fun U V ↦ ?_, fun a b ↦ ?_⟩
      · dsimp only [h]
        rcases e₂.surjective V with ⟨b, rfl⟩
        rw [openPreimage_ofHeytingContinuous_eq gc hf b, e₂.le_iff_le, hgc, ← e₁.symm_apply_le]
      · rw [openInfPreimage_eq gc hf a b]
        dsimp only [h]
        rw [e₁.symm_apply_apply, e₁.symm_apply_apply, hfrob a b, coe_openSetOrderIso_apply,
          coe_openSetOrderIso_apply]
        exact openSet_inf_ofHeytingSemilattice (fShriek a) b
  tfae_have 4 ↔ 5 :=
    ⟨fun ⟨fShriek, hgc, hfrob⟩ ↦ ⟨fShriek, hgc, (frobenius_iff_himp_hom hgc gc).mp hfrob⟩,
      fun ⟨fShriek, hgc, hhimp⟩ ↦ ⟨fShriek, hgc, (frobenius_iff_himp_hom hgc gc).mpr hhimp⟩⟩
  tfae_finish

/-- **Theorem 9.3 (`(i) ↔ (ii)`)**: Openness vs basic openness for continuous maps between
Heyting semilattices. -/
theorem heytingSemilattice_isOpen_iff_isBasicOpen {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {f : H₁ → H₂} (hf : HeytingSemilattice.IsContinuous f) :
    HeytingSemilattice.IsOpen f ↔ (BasicContinuousMap.ofHeytingContinuous hf).IsBasicOpen :=
  (isBasicOpen_ofHeytingContinuous_iff hf).symm

/-- **Theorem 9.3 (`(i) ↔ (iv)`)**: A continuous map `f : H₁ → H₂` between Heyting semilattices
is open if and only if `fStar` has a left adjoint `fShriek` satisfying Frobenius reciprocity. -/
theorem heytingSemilattice_isOpen_iff_exists_leftAdjoint_frobenius {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f) :
    HeytingSemilattice.IsOpen f ↔
      ∃ fShriek : H₁ → H₂,
        GaloisConnection fShriek fStar ∧
        ∀ (a : H₁) (b : H₂), fShriek (a ⊓ fStar b) = fShriek a ⊓ b :=
  (heytingSemilattice_isOpen_tfae gc hf).out 1 4

/-- **Theorem 9.3 (`(i) ↔ (v)`)**: A continuous map `f : H₁ → H₂` between Heyting semilattices
is open if and only if `fStar` is a right adjoint preserving `⇨`. -/
theorem heytingSemilattice_isOpen_iff_isRightAdjoint_himp_hom {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f) :
    HeytingSemilattice.IsOpen f ↔
      ∃ fShriek : H₁ → H₂,
        GaloisConnection fShriek fStar ∧
        ∀ (b c : H₂), fStar (b ⇨ c) = fStar b ⇨ fStar c :=
  (heytingSemilattice_isOpen_tfae gc hf).out 1 5

/-- **Theorem 9.1 (Joyal–Tierney Theorem for locales, `\cite{JT84}`)**: A localic map
`f : L → M` with adjoint frame homomorphism `fStar : FrameHom M L` is open if and only if
`fStar` is a complete Heyting homomorphism (preserving arbitrary meets and `⇨`). -/
theorem localic_isOpen_iff_completeHeytingHom {L : Type u} {M : Type v}
    [Order.Frame L] [Order.Frame M]
    (fStar : FrameHom M L) {f : L → M} (gc : GaloisConnection fStar f) :
    HeytingSemilattice.IsOpen f ↔
      (∀ S : Set M, fStar (sInf S) = sInf (fStar '' S)) ∧
      (∀ (b c : M), fStar (b ⇨ c) = fStar b ⇨ fStar c) := by
  have hf : HeytingSemilattice.IsContinuous f :=
    (HeytingSemilattice.isContinuous_iff (f := f)).mpr
      ⟨fStar, gc, map_top fStar, fun a b ↦ map_inf fStar a b⟩
  rw [heytingSemilattice_isOpen_iff_isRightAdjoint_himp_hom gc hf]
  refine ⟨fun ⟨fShriek, hgc, hhimp⟩ ↦ ⟨fun S ↦ ?_, hhimp⟩,
    fun ⟨hsInf, hhimp⟩ ↦ ⟨fun a ↦ sInf {b : M | a ≤ fStar b}, fun a b ↦ ?_, hhimp⟩⟩
  · rw [hgc.u_sInf, sInf_image]
  · refine ⟨fun hle ↦ ?_, fun hle ↦ sInf_le hle⟩
    calc a ≤ sInf (fStar '' {y : M | a ≤ fStar y}) :=
          le_sInf fun x ⟨y, hy, hxy⟩ ↦ hxy ▸ hy
      _ = fStar (sInf {y : M | a ≤ fStar y}) := (hsInf _).symm
      _ ≤ fStar b := gc.monotone_l hle

end Section9JoyalTierney

/-! ### Remark 10.1(2) and Section 11: Closed maps between Heyting lattices -/

section Section11ClosedMaps

/-- A map `f : H₁ → H₂` between Heyting semilattices is *closed* if the image of every closed set
`closedSet a` is a closed set `closedSet b` of `H₂`. -/
@[expose] def HeytingSemilattice.IsClosed {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂] (f : H₁ → H₂) : Prop :=
  ∀ a : H₁, f '' HeytingSemilattice.closedSet a ∈ Set.range HeytingSemilattice.closedSet

/-- Unfolding formula for `HeytingSemilattice.IsClosed`. -/
theorem HeytingSemilattice.isClosed_def {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂] (f : H₁ → H₂) :
    HeytingSemilattice.IsClosed f =
      ∀ a : H₁, f '' HeytingSemilattice.closedSet a ∈ Set.range HeytingSemilattice.closedSet := rfl

@[simp, grind =]
theorem HeytingSemilattice.isClosed_iff {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂] (f : H₁ → H₂) :
    HeytingSemilattice.IsClosed f ↔
      ∀ a : H₁, f '' HeytingSemilattice.closedSet a ∈ Set.range HeytingSemilattice.closedSet :=
  Iff.rfl

private lemma isNuclearRange_closedSet_ofHeytingAlgebra
    {H : Type u} [HeytingAlgebra H] (a : H) :
    HeytingSemilattice.IsNuclearRange (HeytingSemilattice.closedSet a) :=
  (HeytingSemilattice.forall_isNuclearRange_closedSet_iff_exists_generalizedHeytingAlgebra.mpr
    ⟨inferInstance, rfl⟩) a

/-- For a continuous map `f : H₁ → H₂` between Heyting lattices (`HeytingAlgebra`),
the basic image of `closedSet a` coincides with the set-theoretic image `f '' closedSet a`. -/
theorem basicImage_closedSet_ofHeytingAlgebra {H₁ : Type u} {H₂ : Type v}
    [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    {f : H₁ → H₂} (hf : HeytingSemilattice.IsContinuous f) (a : H₁) :
    ((BasicContinuousMap.ofHeytingContinuous hf).basicImage
        ⟨HeytingSemilattice.closedSet a, closedSet_mem_bd_ofHeytingSemilattice H₁ a⟩ : Set H₂) =
      f '' HeytingSemilattice.closedSet a := by
  let g := BasicContinuousMap.ofHeytingContinuous hf
  have hnuc : HeytingSemilattice.IsNuclearRange (f '' HeytingSemilattice.closedSet a) :=
    hf.image_isNuclearRange (isNuclearRange_closedSet_ofHeytingAlgebra a)
  let M : (B0Space.ofHeytingSemilattice H₂).Bd :=
    ⟨Set.range hnuc.choose, range_nucleus_mem_bd_ofHeytingSemilattice hnuc.choose⟩
  have hM : (M : Set H₂) = f '' HeytingSemilattice.closedSet a := hnuc.choose_spec
  apply Set.Subset.antisymm
  · have hle : g.basicImage
        ⟨HeytingSemilattice.closedSet a, closedSet_mem_bd_ofHeytingSemilattice H₁ a⟩ ≤ M := by
      rw [g.basicImage_le_iff_image_subset]
      dsimp only [g]
      rw [BasicContinuousMap.coe_ofHeytingContinuous, hM]
    have hle' : (g.basicImage
        ⟨HeytingSemilattice.closedSet a, closedSet_mem_bd_ofHeytingSemilattice H₁ a⟩ : Set H₂) ⊆
        (M : Set H₂) := Subtype.coe_le_coe.mpr hle
    rwa [hM] at hle'
  · have hsub := g.image_subset_basicImage
      ⟨HeytingSemilattice.closedSet a, closedSet_mem_bd_ofHeytingSemilattice H₁ a⟩
    dsimp only [g] at hsub
    rwa [BasicContinuousMap.coe_ofHeytingContinuous] at hsub

/-- **Remark 10.1(2)**: A continuous map `f : H₁ → H₂`
between Heyting lattices is basic closed if and only if it is closed. -/
theorem isBasicClosed_ofHeytingAlgebra_iff {H₁ : Type u} {H₂ : Type v}
    [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    {f : H₁ → H₂} (hf : HeytingSemilattice.IsContinuous f) :
    (BasicContinuousMap.ofHeytingContinuous hf).IsBasicClosed ↔ HeytingSemilattice.IsClosed f := by
  refine ⟨fun hbc a ↦ ?_, fun hc C ↦ ?_⟩
  · let C : (B0Space.ofHeytingSemilattice H₁).closeds :=
      ⟨HeytingSemilattice.closedSet a, ⟨a, rfl⟩⟩
    have hmem := hbc C
    have hC : (B0Space.ofHeytingSemilattice H₁).closedElem C =
        ⟨HeytingSemilattice.closedSet a, closedSet_mem_bd_ofHeytingSemilattice H₁ a⟩ := rfl
    rwa [hC, basicImage_closedSet_ofHeytingAlgebra hf a] at hmem
  · rcases C.2 with ⟨a, ha⟩
    have hC : (B0Space.ofHeytingSemilattice H₁).closedElem C =
        ⟨HeytingSemilattice.closedSet a, closedSet_mem_bd_ofHeytingSemilattice H₁ a⟩ :=
      Subtype.ext ha.symm
    rw [hC, basicImage_closedSet_ofHeytingAlgebra hf a]
    exact hc a

/-- The canonical order anti-isomorphism `a ↦ closedSet a` from `Hᵒᵈ` onto
`(B0Space.ofHeytingSemilattice H).closeds`. -/
@[expose] noncomputable def closedSetOrderIso (H : Type u) [HeytingSemilattice H] :
    Hᵒᵈ ≃o (B0Space.ofHeytingSemilattice H).closeds :=
  OrderIso.ofSurjective
    { toFun := fun a ↦
        ⟨HeytingSemilattice.closedSet (OrderDual.ofDual a), ⟨OrderDual.ofDual a, rfl⟩⟩
      inj' := fun _ _ h ↦ OrderDual.ofDual.injective (le_antisymm
        (HeytingSemilattice.closedSet_subset_closedSet_iff.mp (congrArg Subtype.val h).ge)
        (HeytingSemilattice.closedSet_subset_closedSet_iff.mp (congrArg Subtype.val h).le))
      map_rel_iff' := HeytingSemilattice.closedSet_subset_closedSet_iff }
    (fun C ↦ by
      rcases C.2 with ⟨a, ha⟩
      exact ⟨OrderDual.toDual a, Subtype.ext ha⟩)

@[simp]
theorem coe_closedSetOrderIso_apply {H : Type u} [HeytingSemilattice H] (a : H) :
    ((closedSetOrderIso H (OrderDual.toDual a) :
        (B0Space.ofHeytingSemilattice H).closeds) : Set H) =
      HeytingSemilattice.closedSet a := rfl

private lemma closedPreimage_ofHeytingContinuous_eq {H₁ : Type u} {H₂ : Type v}
    [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f) (b : H₂) :
    (BasicContinuousMap.ofHeytingContinuous hf).closedPreimage
        (closedSetOrderIso H₂ (OrderDual.toDual b)) =
      closedSetOrderIso H₁ (OrderDual.toDual (fStar b)) := by
  apply Subtype.ext
  exact BasicContinuousMap.closedPreimage_ofHeytingContinuous gc hf b

private lemma closedSetOrderIso_sup_fStar {H₁ : Type u} {H₂ : Type v}
    [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f) (a : H₁) (b : H₂) :
    (((B0Space.ofHeytingSemilattice H₁).closedElem (closedSetOrderIso H₁ (OrderDual.toDual a)) ⊓
        (BasicContinuousMap.ofHeytingContinuous hf).basicPreimage
          ((B0Space.ofHeytingSemilattice H₂).closedElem
            (closedSetOrderIso H₂ (OrderDual.toDual b))) :
        (B0Space.ofHeytingSemilattice H₁).Bd) : Set H₁) =
      HeytingSemilattice.closedSet (a ⊔ fStar b) := by
  have hcl : (((BasicContinuousMap.ofHeytingContinuous hf).basicPreimage
      ((B0Space.ofHeytingSemilattice H₂).closedElem
        (closedSetOrderIso H₂ (OrderDual.toDual b))) :
      (B0Space.ofHeytingSemilattice H₁).Bd) : Set H₁) =
      HeytingSemilattice.closedSet (fStar b) := by
    rw [BasicContinuousMap.basicPreimage_closedElem]
    exact BasicContinuousMap.closedPreimage_ofHeytingContinuous gc hf b
  have heq : (((B0Space.ofHeytingSemilattice H₁).closedElem
        (closedSetOrderIso H₁ (OrderDual.toDual a)) ⊓
      (BasicContinuousMap.ofHeytingContinuous hf).basicPreimage
        ((B0Space.ofHeytingSemilattice H₂).closedElem
          (closedSetOrderIso H₂ (OrderDual.toDual b))) :
      (B0Space.ofHeytingSemilattice H₁).Bd) : Set H₁) =
      HeytingSemilattice.closedSet a ∩
        (((BasicContinuousMap.ofHeytingContinuous hf).basicPreimage
          ((B0Space.ofHeytingSemilattice H₂).closedElem
            (closedSetOrderIso H₂ (OrderDual.toDual b))) :
          (B0Space.ofHeytingSemilattice H₁).Bd) : Set H₁) :=
    rfl
  rw [heq, hcl, HeytingSemilattice.closedSet_sup]

private lemma coe_bot_bd_ofHeytingSemilattice (H : Type u) [HeytingSemilattice H] :
    ((⊥ : (B0Space.ofHeytingSemilattice H).Bd) : Set H) =
      HeytingSemilattice.closedSet ⊤ := by
  apply Set.Subset.antisymm
  · exact Subtype.coe_le_coe.mpr
      (bot_le : (⊥ : (B0Space.ofHeytingSemilattice H).Bd) ≤
        ⟨HeytingSemilattice.closedSet ⊤, closedSet_mem_bd_ofHeytingSemilattice H ⊤⟩)
  · intro x hx
    rw [HeytingSemilattice.closedSet_top, HeytingSemilattice.mem_topSingleton_iff] at hx
    rcases (⊥ : (B0Space.ofHeytingSemilattice H).Bd).2 with ⟨I, _, hI⟩
    rw [hx, ← hI]
    exact I.top_mem

private lemma iInf_closeds_mem_ofHeytingAlgebra (H : Type u) [HeytingAlgebra H]
    (n : ℕ) (C : Fin n → (B0Space.ofHeytingSemilattice H).closeds) :
    ((⨅ i : Fin n, (B0Space.ofHeytingSemilattice H).closedElem (C i) :
        (B0Space.ofHeytingSemilattice H).Bd) : Set H) ∈
      (B0Space.ofHeytingSemilattice H).closeds := by
  induction n with
  | zero =>
    refine ⟨⊥, ?_⟩
    rw [iInf_of_empty, Order.ClosureSystem.coe_top, HeytingSemilattice.closedSet_bot]
  | succ n ih =>
    rcases ih (fun i ↦ C i.succ) with ⟨b, hb⟩
    rcases (C 0).2 with ⟨a, ha⟩
    refine ⟨a ⊔ b, ?_⟩
    rw [iInf_fin_succ_eq, Order.ClosureSystem.coe_inf, B0Space.coe_closedElem, ← ha, ← hb]
    exact HeytingSemilattice.closedSet_sup a b

private lemma iSup_iInf_closeds_mem_ofHeytingAlgebra (H : Type u) [HeytingAlgebra H]
    (n : ℕ) (m : Fin n → ℕ)
    (C : ∀ i : Fin n, Fin (m i) → (B0Space.ofHeytingSemilattice H).closeds) :
    ((⨆ i : Fin n, ⨅ j : Fin (m i), (B0Space.ofHeytingSemilattice H).closedElem (C i j) :
        (B0Space.ofHeytingSemilattice H).Bd) : Set H) ∈
      (B0Space.ofHeytingSemilattice H).closeds := by
  induction n with
  | zero =>
    refine ⟨⊤, ?_⟩
    rw [iSup_of_empty]
    exact (coe_bot_bd_ofHeytingSemilattice H).symm
  | succ n ih =>
    rcases ih (fun i : Fin n ↦ m i.succ) (fun i : Fin n ↦ C i.succ) with ⟨b, hb⟩
    rcases iInf_closeds_mem_ofHeytingAlgebra H (m 0) (C 0) with ⟨a, ha⟩
    rw [iSup_fin_succ_eq]
    let Ma : (B0Space.ofHeytingSemilattice H).Bd :=
      ⟨HeytingSemilattice.closedSet a, closedSet_mem_bd_ofHeytingSemilattice H a⟩
    let Mb : (B0Space.ofHeytingSemilattice H).Bd :=
      ⟨HeytingSemilattice.closedSet b, closedSet_mem_bd_ofHeytingSemilattice H b⟩
    have h0 : (⨅ j : Fin (m 0), (B0Space.ofHeytingSemilattice H).closedElem (C 0 j)) = Ma :=
      Subtype.ext ha.symm
    have h1 : (⨆ i : Fin n, ⨅ j : Fin (m i.succ),
        (B0Space.ofHeytingSemilattice H).closedElem (C i.succ j)) = Mb :=
      Subtype.ext hb.symm
    rw [h0, h1]
    have hsup : ((Ma ⊔ Mb : (B0Space.ofHeytingSemilattice H).Bd) : Set H) =
        HeytingSemilattice.closedSet (a ⊓ b) := by
      let M₀ : (B0Space.ofHeytingSemilattice H).Bd :=
        ⟨HeytingSemilattice.closedSet (a ⊓ b), closedSet_mem_bd_ofHeytingSemilattice H (a ⊓ b)⟩
      have hM₀_coe : (M₀ : Set H) =
          ((HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.closedIdeal b :
            HeytingSemilattice.Ideal H) : Set H) := by
        dsimp only [M₀]
        rw [HeytingSemilattice.Ideal.sup_coe_eq_image2_inf, HeytingSemilattice.coe_closedIdeal,
          HeytingSemilattice.coe_closedIdeal, HeytingSemilattice.closedSet_inf]
      have heq_bd : Ma ⊔ Mb = M₀ := by
        refine le_antisymm (sup_le ?_ ?_) ?_
        · apply Subtype.coe_le_coe.mp
          rw [hM₀_coe]
          exact (le_sup_left : HeytingSemilattice.closedIdeal a ≤
            HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.closedIdeal b)
        · apply Subtype.coe_le_coe.mp
          rw [hM₀_coe]
          exact (le_sup_right : HeytingSemilattice.closedIdeal b ≤
            HeytingSemilattice.closedIdeal a ⊔ HeytingSemilattice.closedIdeal b)
        · rcases (Ma ⊔ Mb).2 with ⟨I, _, hI⟩
          have haI : HeytingSemilattice.closedIdeal a ≤ I := by
            intro y hy
            change y ∈ (I : Set H)
            rw [hI]
            exact (le_sup_left : Ma ≤ Ma ⊔ Mb) hy
          have hbI : HeytingSemilattice.closedIdeal b ≤ I := by
            intro y hy
            change y ∈ (I : Set H)
            rw [hI]
            exact (le_sup_right : Mb ≤ Ma ⊔ Mb) hy
          apply Subtype.coe_le_coe.mp
          rw [hM₀_coe, ← hI]
          exact sup_le haI hbI
      exact congrArg Subtype.val heq_bd
    rw [hsup]
    exact ⟨a ⊓ b, rfl⟩

private lemma finGenCloseds_ofHeytingAlgebra_eq_closeds
    (H : Type u) [HeytingAlgebra H] :
    ((B0Space.ofHeytingSemilattice H).finGenCloseds :
        Set (B0Space.ofHeytingSemilattice H).Bd) =
      {M : (B0Space.ofHeytingSemilattice H).Bd |
        (M : Set H) ∈ (B0Space.ofHeytingSemilattice H).closeds} := by
  ext M
  refine ⟨fun hM ↦ ?_, fun hM ↦ (B0Space.ofHeytingSemilattice H).closedElem_mem_finGenCloseds
    ⟨(M : Set H), hM⟩⟩
  rcases (B0Space.ofHeytingSemilattice H).mem_finGenCloseds_iff.mp hM with ⟨n, m, C, rfl⟩
  exact iSup_iInf_closeds_mem_ofHeytingAlgebra H n m C

private noncomputable def closedSetToFinGenCloseds {H : Type u} [HeytingAlgebra H]
    (C : (B0Space.ofHeytingSemilattice H).closeds) :
    (B0Space.ofHeytingSemilattice H).finGenCloseds :=
  ⟨(B0Space.ofHeytingSemilattice H).closedElem C,
    (B0Space.ofHeytingSemilattice H).closedElem_mem_finGenCloseds C⟩

private noncomputable def finGenClosedsToClosedSet {H : Type u} [HeytingAlgebra H]
    (M : (B0Space.ofHeytingSemilattice H).finGenCloseds) :
    (B0Space.ofHeytingSemilattice H).closeds :=
  ⟨(M.1 : Set H),
    (Set.ext_iff.mp (finGenCloseds_ofHeytingAlgebra_eq_closeds H) M.1).mp M.2⟩

private noncomputable def finGenClosedsOrderIsoCloseds (H : Type u) [HeytingAlgebra H] :
    (B0Space.ofHeytingSemilattice H).finGenCloseds ≃o
      (B0Space.ofHeytingSemilattice H).closeds where
  toFun := finGenClosedsToClosedSet
  invFun := closedSetToFinGenCloseds
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- The closed domain `closedSet a ∩ f_←[closedSet b]` inside
`(B0Space.ofHeytingSemilattice H₁).closeds`. -/
@[expose] noncomputable def closedSupPreimage {H₁ : Type u} {H₂ : Type v}
    [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f)
    (a : H₁) (b : H₂) : (B0Space.ofHeytingSemilattice H₁).closeds :=
  ⟨(((B0Space.ofHeytingSemilattice H₁).closedElem (closedSetOrderIso H₁ (OrderDual.toDual a)) ⊓
      (BasicContinuousMap.ofHeytingContinuous hf).basicPreimage
        ((B0Space.ofHeytingSemilattice H₂).closedElem
          (closedSetOrderIso H₂ (OrderDual.toDual b))) :
      (B0Space.ofHeytingSemilattice H₁).Bd) : Set H₁),
    by
      rw [closedSetOrderIso_sup_fStar gc hf a b]
      exact ⟨a ⊔ fStar b, rfl⟩⟩

/-- Unfolding formula for `closedSupPreimage`. -/
theorem closedSupPreimage_def {H₁ : Type u} {H₂ : Type v}
    [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f)
    (a : H₁) (b : H₂) :
    (closedSupPreimage gc hf a b : Set H₁) =
      (((B0Space.ofHeytingSemilattice H₁).closedElem (closedSetOrderIso H₁ (OrderDual.toDual a)) ⊓
        (BasicContinuousMap.ofHeytingContinuous hf).basicPreimage
          ((B0Space.ofHeytingSemilattice H₂).closedElem
            (closedSetOrderIso H₂ (OrderDual.toDual b))) :
        (B0Space.ofHeytingSemilattice H₁).Bd) : Set H₁) := rfl

private lemma closedSupPreimage_eq {H₁ : Type u} {H₂ : Type v}
    [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f)
    (a : H₁) (b : H₂) :
    closedSupPreimage gc hf a b = closedSetOrderIso H₁ (OrderDual.toDual (a ⊔ fStar b)) :=
  Subtype.ext (closedSetOrderIso_sup_fStar gc hf a b)

/-- **Theorem 11.1**: The following five conditions are equivalent for a
continuous map `f : H₁ → H₂` between Heyting lattices (`HeytingAlgebra`) with left adjoint
`fStar : H₂ → H₁`:
- `(i)` `f` is closed (`HeytingSemilattice.IsClosed f`);
- `(ii)` `f` is basic closed (`(BasicContinuousMap.ofHeytingContinuous hf).IsBasicClosed`);
- `(iii)` `f_←^𝔠 : closeds(H₂) → closeds(H₁)` has a left adjoint `h : closeds(H₁) → closeds(H₂)`
  satisfying `h (𝔠 a ⊓ f_←[𝔠 b]) = h (𝔠 a) ⊓ 𝔠 b`;
- `(iv)` for every `a : H₁` and `b : H₂`, `f (a ⊔ fStar b) = f a ⊔ b`;
- `(v)` for every `a : H₁`, `f '' (𝔠 a) = 𝔠 (f a)`. -/
theorem heytingAlgebra_isClosed_tfae {H₁ : Type u} {H₂ : Type v}
    [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f) :
    List.TFAE [
      HeytingSemilattice.IsClosed f,
      (BasicContinuousMap.ofHeytingContinuous hf).IsBasicClosed,
      ∃ h : (B0Space.ofHeytingSemilattice H₁).closeds → (B0Space.ofHeytingSemilattice H₂).closeds,
        GaloisConnection h (BasicContinuousMap.ofHeytingContinuous hf).closedPreimage ∧
        ∀ (a : H₁) (b : H₂),
          (h (closedSupPreimage gc hf a b) : Set H₂) =
            (h (closedSetOrderIso H₁ (OrderDual.toDual a)) : Set H₂) ∩
              HeytingSemilattice.closedSet b,
      ∀ (a : H₁) (b : H₂), f (a ⊔ fStar b) = f a ⊔ b,
      ∀ a : H₁, f '' HeytingSemilattice.closedSet a = HeytingSemilattice.closedSet (f a)
    ] := by
  let g := BasicContinuousMap.ofHeytingContinuous hf
  let c₁ := closedSetOrderIso H₁
  let c₂ := closedSetOrderIso H₂
  let k₁ := finGenClosedsOrderIsoCloseds H₁
  let k₂ := finGenClosedsOrderIsoCloseds H₂
  tfae_have 1 ↔ 2 := (isBasicClosed_ofHeytingAlgebra_iff hf).symm
  tfae_have 2 ↔ 3 := by
    rw [isBasicClosed_iff_exists_leftAdjoint_finClosedPreimage
      (iInf_closeds_mem_ofHeytingAlgebra H₁) g]
    refine ⟨fun ⟨h', hgc', hcl', hfrob'⟩ ↦ ?_, fun ⟨h, hgc, hfrob⟩ ↦ ?_⟩
    · let h : (B0Space.ofHeytingSemilattice H₁).closeds →
          (B0Space.ofHeytingSemilattice H₂).closeds :=
        fun C ↦ k₂ (h' (k₁.symm C))
      refine ⟨h, fun C D ↦ ?_, fun a b ↦ ?_⟩
      · dsimp only [h]
        have hpre : k₁ (g.finClosedPreimage (k₂.symm D)) = g.closedPreimage D := by
          apply Subtype.ext
          have hb := congrArg Subtype.val (BasicContinuousMap.basicPreimage_closedElem g D)
          exact hb
        rw [← k₂.le_symm_apply, hgc', k₁.symm_apply_le, hpre]
      · have h1 := hfrob' (c₁ (OrderDual.toDual a)) 1 (fun _ ↦ c₂ (OrderDual.toDual b))
        simp only [iInf_unique] at h1
        have h1val := congrArg Subtype.val h1
        dsimp only [h, k₁, k₂, finGenClosedsOrderIsoCloseds, finGenClosedsToClosedSet,
          closedSetToFinGenCloseds]
        exact h1val
    · let h' : (B0Space.ofHeytingSemilattice H₁).finGenCloseds →
          (B0Space.ofHeytingSemilattice H₂).finGenCloseds :=
        fun M ↦ k₂.symm (h (k₁ M))
      refine ⟨h', fun M K ↦ ?_, fun C ↦ ?_, fun C n D ↦ ?_⟩
      · dsimp only [h']
        have hpre : g.closedPreimage (k₂ K) = k₁ (g.finClosedPreimage K) := by
          apply Subtype.ext
          have hb := congrArg Subtype.val (BasicContinuousMap.basicPreimage_closedElem g (k₂ K))
          exact hb.symm
        rw [k₂.symm_apply_le, hgc, hpre, k₁.le_iff_le]
      · exact (h (k₁ (k₁.symm C))).2
      · let C' : (B0Space.ofHeytingSemilattice H₁).closeds := C
        let D' : (B0Space.ofHeytingSemilattice H₂).closeds :=
          ⟨((⨅ i : Fin n, (B0Space.ofHeytingSemilattice H₂).closedElem (D i) :
              (B0Space.ofHeytingSemilattice H₂).Bd) : Set H₂),
            iInf_closeds_mem_ofHeytingAlgebra H₂ n D⟩
        rcases c₁.surjective C' with ⟨a', ha'⟩
        rcases c₂.surjective D' with ⟨b', hb'⟩
        have ha : C = c₁ a' := ha'.symm
        have hb : D' = c₂ b' := hb'.symm
        let a : H₁ := OrderDual.ofDual a'
        let b : H₂ := OrderDual.ofDual b'
        have ha2 : C = c₁ (OrderDual.toDual a) := ha
        have hb2 : D' = c₂ (OrderDual.toDual b) := hb
        have hstep := hfrob a b
        have hD_eq : (⨅ i : Fin n, (B0Space.ofHeytingSemilattice H₂).closedElem (D i)) =
            (B0Space.ofHeytingSemilattice H₂).closedElem (c₂ (OrderDual.toDual b)) :=
          Subtype.ext
            (show ((⨅ i : Fin n, (B0Space.ofHeytingSemilattice H₂).closedElem (D i) :
                  (B0Space.ofHeytingSemilattice H₂).Bd) : Set H₂) =
                ((c₂ (OrderDual.toDual b) : (B0Space.ofHeytingSemilattice H₂).closeds) : Set H₂)
              from congrArg Subtype.val hb2)
        apply Subtype.ext
        change ((h (k₁ ⟨(B0Space.ofHeytingSemilattice H₁).closedElem C ⊓
              g.basicPreimage (⨅ i : Fin n,
                (B0Space.ofHeytingSemilattice H₂).closedElem (D i)), _⟩) :
            (B0Space.ofHeytingSemilattice H₂).closeds) : Set H₂) =
          (((h (k₁ (k₁.symm C)) : (B0Space.ofHeytingSemilattice H₂).closeds) : Set H₂) ∩
            ((⨅ i : Fin n, (B0Space.ofHeytingSemilattice H₂).closedElem (D i) :
              (B0Space.ofHeytingSemilattice H₂).Bd) : Set H₂))
        have hk1 : k₁ (k₁.symm C) = C := k₁.apply_symm_apply C
        rw [hk1]
        have hk1_arg : k₁ ⟨(B0Space.ofHeytingSemilattice H₁).closedElem C ⊓
              g.basicPreimage (⨅ i : Fin n,
                (B0Space.ofHeytingSemilattice H₂).closedElem (D i)),
            (B0Space.ofHeytingSemilattice H₁).inf_mem_finGenCloseds
              ((B0Space.ofHeytingSemilattice H₁).closedElem_mem_finGenCloseds C)
              (g.basicPreimage_mem_finGenCloseds
                ((B0Space.ofHeytingSemilattice H₂).iInf_closeds_mem_finGenCloseds n D))⟩ =
            closedSupPreimage gc hf a b := by
          apply Subtype.ext
          change (((B0Space.ofHeytingSemilattice H₁).closedElem C ⊓
                g.basicPreimage (⨅ i : Fin n,
                  (B0Space.ofHeytingSemilattice H₂).closedElem (D i)) :
                (B0Space.ofHeytingSemilattice H₁).Bd) : Set H₁) =
              (((B0Space.ofHeytingSemilattice H₁).closedElem (c₁ (OrderDual.toDual a)) ⊓
                g.basicPreimage ((B0Space.ofHeytingSemilattice H₂).closedElem
                  (c₂ (OrderDual.toDual b))) :
                (B0Space.ofHeytingSemilattice H₁).Bd) : Set H₁)
          rw [ha2, hD_eq]
        rw [hk1_arg, hstep, ha2]
        have hD_val : ((⨅ i : Fin n, (B0Space.ofHeytingSemilattice H₂).closedElem (D i) :
            (B0Space.ofHeytingSemilattice H₂).Bd) : Set H₂) =
            HeytingSemilattice.closedSet b := congrArg Subtype.val hb2
        rw [hD_val]
  tfae_have 3 ↔ 4 := by
    refine ⟨fun ⟨h, hgc, hfrob⟩ a b ↦ ?_, fun hsup ↦ ?_⟩
    · have hadj : GaloisConnection fStar
          (fun x : H₁ ↦ OrderDual.ofDual (c₂.symm (h (c₁ (OrderDual.toDual x))))) := by
        intro y x
        have hle1 : fStar y ≤ x ↔
            c₁ (OrderDual.toDual x) ≤ c₁ (OrderDual.toDual (fStar y)) :=
          c₁.le_iff_le.symm
        rw [hle1, ← closedPreimage_ofHeytingContinuous_eq gc hf y, ← hgc, ← c₂.symm_apply_le]
        exact Iff.rfl
      have huniq : ∀ x : H₁,
          f x = OrderDual.ofDual (c₂.symm (h (c₁ (OrderDual.toDual x)))) :=
        fun x ↦ gc.u_unique hadj (fun _ ↦ rfl)
      have hh_eq : ∀ x : H₁,
          h (c₁ (OrderDual.toDual x)) = c₂ (OrderDual.toDual (f x)) := fun x ↦ by
        have hx := congrArg (fun z : H₂ ↦ c₂ (OrderDual.toDual z)) (huniq x).symm
        simpa using hx
      have hstep := hfrob a b
      rw [closedSupPreimage_eq gc hf a b, hh_eq (a ⊔ fStar b), hh_eq a,
        coe_closedSetOrderIso_apply, coe_closedSetOrderIso_apply,
        ← HeytingSemilattice.closedSet_sup] at hstep
      exact le_antisymm
        (HeytingSemilattice.closedSet_subset_closedSet_iff.mp hstep.ge)
        (HeytingSemilattice.closedSet_subset_closedSet_iff.mp hstep.le)
    · let h : (B0Space.ofHeytingSemilattice H₁).closeds →
          (B0Space.ofHeytingSemilattice H₂).closeds :=
        fun C ↦ c₂ (OrderDual.toDual (f (OrderDual.ofDual (c₁.symm C))))
      refine ⟨h, fun C D ↦ ?_, fun a b ↦ ?_⟩
      · dsimp only [h]
        rcases c₂.surjective D with ⟨y', hy'⟩
        rw [← hy']
        let y : H₂ := OrderDual.ofDual y'
        change c₂ (OrderDual.toDual (f (OrderDual.ofDual (c₁.symm C)))) ≤
              c₂ (OrderDual.toDual y) ↔
            C ≤ g.closedPreimage (c₂ (OrderDual.toDual y))
        rw [closedPreimage_ofHeytingContinuous_eq gc hf y, c₂.le_iff_le, ← c₁.symm_apply_le]
        exact (gc y (OrderDual.ofDual (c₁.symm C))).symm
      · rw [closedSupPreimage_eq gc hf a b]
        dsimp only [h]
        rw [c₁.symm_apply_apply, c₁.symm_apply_apply, coe_closedSetOrderIso_apply,
          coe_closedSetOrderIso_apply, OrderDual.ofDual_toDual, OrderDual.ofDual_toDual,
          ← HeytingSemilattice.closedSet_sup, hsup a b]
  tfae_have 4 → 5 := by
    intro hsup a
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hf.monotone hx
    · intro b hb
      refine ⟨a ⊔ fStar b, le_sup_left, ?_⟩
      rw [hsup a b, sup_eq_right.mpr hb]
  tfae_have 5 → 1 := fun himg a ↦ ⟨f a, (himg a).symm⟩
  tfae_finish

/-- **Theorem 11.1 (`(i) ↔ (ii)`)**: Closedness vs basic closedness for continuous maps between
Heyting lattices. -/
theorem heytingAlgebra_isClosed_iff_isBasicClosed {H₁ : Type u} {H₂ : Type v}
    [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    {f : H₁ → H₂} (hf : HeytingSemilattice.IsContinuous f) :
    HeytingSemilattice.IsClosed f ↔ (BasicContinuousMap.ofHeytingContinuous hf).IsBasicClosed :=
  (isBasicClosed_ofHeytingAlgebra_iff hf).symm

/-- **Theorem 11.1 (`(i) ↔ (iv)`)**: A continuous map `f : H₁ → H₂` between Heyting lattices is
closed if and only if `f (a ⊔ fStar b) = f a ⊔ b` for all `a : H₁` and `b : H₂`. -/
theorem heytingAlgebra_isClosed_iff_sup_fStar {H₁ : Type u} {H₂ : Type v}
    [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f) :
    HeytingSemilattice.IsClosed f ↔ ∀ (a : H₁) (b : H₂), f (a ⊔ fStar b) = f a ⊔ b :=
  (heytingAlgebra_isClosed_tfae gc hf).out 1 4

/-- **Theorem 11.1 (`(i) ↔ (v)`)**: A continuous map `f : H₁ → H₂` between Heyting lattices is
closed if and only if `f '' (𝔠 a) = 𝔠 (f a)` for every `a : H₁`. -/
theorem heytingAlgebra_isClosed_iff_image_closedSet {H₁ : Type u} {H₂ : Type v}
    [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    {fStar : H₂ → H₁} {f : H₁ → H₂}
    (gc : GaloisConnection fStar f) (hf : HeytingSemilattice.IsContinuous f) :
    HeytingSemilattice.IsClosed f ↔
      ∀ a : H₁, f '' HeytingSemilattice.closedSet a = HeytingSemilattice.closedSet (f a) :=
  (heytingAlgebra_isClosed_tfae gc hf).out 1 5

end Section11ClosedMaps

end Papers.arxiv_2608_06285
