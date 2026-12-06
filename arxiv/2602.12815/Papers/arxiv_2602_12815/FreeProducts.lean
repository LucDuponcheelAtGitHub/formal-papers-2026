module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrinit Singh, "Subgroup measures and
   profinite rigidity in free groups", arXiv:2602.12815 (v2), https://arxiv.org/abs/2602.12815v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12815.SetwiseVsMarked

import PaperLib.GroupTheory.FreeGroup.HallSeparability
import TauCeti.GroupTheory.FreeGroup.ResiduallyP
import TauCeti.GroupTheory.ResiduallyFinite

/-!
# Free-Product Theorems for Profinite Rigidity

Formalizes `arXiv:2602.12815v2` (Shrinit Singh), Sections 5.1, 5.2, and 5.4 (first part):
the free-product gluing criterion (`def:setup`, `lem:product-measure`, `lem:factorwise`,
`cor:betai`, `lem:gluing`), the free-product theorem for marked and setwise profinite rigidity
(`thm:free-prod`, `prop:free-prod-setwise`), and transitivity of profinite rigidity along
intermediate subgroups (`prop:acl-intermediate`). Uses only standard Lean axioms; results
depending on the unrefereed Jaikin-Zapirain--Souza--Zalesski preprint take `hJSZ` explicitly as a
hypothesis.
-/

public section

universe u

namespace Papers.arxiv_2602_12815

open CategoryTheory

private abbrev Comp (G : Type u) [Group G] :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)
private abbrev etaH (G : Type u) [Group G] :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom
private abbrev etaF (G : Type u) [Group G] :=
  ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G)

/-! ### 0. Shared Subgroup and Rigidity Helpers -/

/-- The homomorphic image of a finitely generated subgroup is finitely generated. -/
theorem fg_map {G₁ G₂ : Type*} [Group G₁] [Group G₂] (f : G₁ →* G₂) {H : Subgroup G₁}
    (hH : H.FG) : (H.map f).FG := by
  have _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
  exact (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective (f.subgroupMap_surjective H))

/-- The supremum of a finite family of finitely generated subgroups is finitely generated. -/
theorem fg_iSup_of_finite {G : Type*} [Group G] {ι : Type*} [Finite ι]
    {P : ι → Subgroup G} (hP : ∀ i, (P i).FG) : (⨆ i, P i).FG := by
  cases nonempty_fintype ι
  rw [show (⨆ i, P i) = Finset.univ.sup P from by simp [Finset.sup_eq_iSup]]
  exact Finset.sup_induction ((Subgroup.fg_iff _).mpr ⟨∅, by simp, Set.finite_empty⟩)
    (fun _ ha _ hb ↦ ha.sup hb) fun i _ ↦ hP i

/-- A finitely generated subgroup `K ≤ A` remains finitely generated as a subgroup of `A`. -/
theorem subgroupOf_fg_of_fg {G : Type*} [Group G] {A K : Subgroup G}
    (hK : K.FG) (hKA : K ≤ A) : (K.subgroupOf A).FG := by
  have _ : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr hK
  exact (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective
    (f := (Subgroup.subgroupOfEquivOfLe hKA).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hKA).symm.surjective)

/-- Every cyclic subgroup `⟨g⟩` is finitely generated. -/
theorem fg_zpowers {G : Type*} [Group G] (g : G) : (Subgroup.zpowers g).FG :=
  (Subgroup.fg_iff _).mpr ⟨{g}, (Subgroup.zpowers_eq_closure g).symm, Set.finite_singleton g⟩

private lemma fg_of_mulEquiv_fg {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} (e : H₁ ≃* H₂) (h₁ : H₁.FG) : H₂.FG := by
  have _ : Group.FG H₁ := (Group.fg_iff_subgroup_fg H₁).mpr h₁
  exact (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective (f := e.toMonoidHom) e.surjective)

/-- The trivial subgroup `⊥ ≤ G` is profinitely rigid. -/
theorem isProfinitelyRigid_bot {G : Type*} [Group G] :
    IsProfinitelyRigid (⊥ : Subgroup G) := by
  rw [isProfinitelyRigid_iff]
  intro L _ α _
  have hL : L = ⊥ := (Subgroup.eq_bot_iff_forall L).mpr fun y hy ↦ by
    simpa using congrArg (fun z : (⊥ : Subgroup G) ↦ (α z : G))
      (Subsingleton.elim (α.symm ⟨y, hy⟩) 1)
  subst hL
  exact ⟨MulEquiv.refl G, Subgroup.map_id ⊥, fun h ↦ by simp [Subsingleton.elim h 1]⟩

private lemma map_mulEquiv_conj {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (φ : MulAut G₂) {H L : Subgroup G₁}
    (h : (H.map e.toMonoidHom).map φ.toMonoidHom = L.map e.toMonoidHom) :
    H.map ((e.trans φ).trans e.symm).toMonoidHom = L := by
  rw [show ((e.trans φ).trans e.symm).toMonoidHom =
      e.symm.toMonoidHom.comp (φ.toMonoidHom.comp e.toMonoidHom) from rfl,
    ← Subgroup.map_map, ← Subgroup.map_map, h, Subgroup.map_map,
    show e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G₁ from
      MonoidHom.ext fun x ↦ e.symm_apply_apply x, Subgroup.map_id]

private lemma areMeasureEquivalent_map_mulEquiv_iff' {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {H₁ H₂ : Subgroup G₁} (α : H₁ ≃* H₂) :
    let eH₁ := Subgroup.equivMapOfInjective H₁ e.toMonoidHom (fun _ _ h ↦ e.injective h)
    let eH₂ := Subgroup.equivMapOfInjective H₂ e.toMonoidHom (fun _ _ h ↦ e.injective h)
    AreMeasureEquivalent ((eH₁.symm.trans α).trans eH₂) ↔ AreMeasureEquivalent α := by
  intro eH₁ eH₂
  simp only [PaperLib.Subgroup.sameSubgroupMeasures_iff]
  refine forall₃_congr fun K _ _ ↦ ?_
  have hcard : ∀ (S : Subgroup G₁) (h : S →* K),
      Nat.card { f : G₂ →* K // f.comp (S.map e.toMonoidHom).subtype =
        h.comp (Subgroup.equivMapOfInjective S e.toMonoidHom
          (fun _ _ h ↦ e.injective h)).symm.toMonoidHom } =
      Nat.card { f : G₁ →* K // f.comp S.subtype = h } := fun S h ↦ Nat.card_congr
    ⟨fun f ↦ ⟨f.1.comp e.toMonoidHom, MonoidHom.ext fun x ↦ by
        have hx := DFunLike.congr_fun f.2
          (Subgroup.equivMapOfInjective S e.toMonoidHom (fun _ _ h ↦ e.injective h) x)
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
          MulEquiv.symm_apply_apply] at hx
        exact hx⟩,
     fun f ↦ ⟨f.1.comp e.symm.toMonoidHom, MonoidHom.ext fun ⟨y, x, hx, hxy⟩ ↦ by
        have hsym : (Subgroup.equivMapOfInjective S e.toMonoidHom
            (fun _ _ h ↦ e.injective h)).symm ⟨y, x, hx, hxy⟩ = ⟨x, hx⟩ :=
          (Subgroup.equivMapOfInjective S e.toMonoidHom _).injective
            ((Subgroup.equivMapOfInjective S e.toMonoidHom _).apply_symm_apply _ |>.trans
              (Subtype.ext hxy.symm))
        change f.1 (e.symm y) = h ((Subgroup.equivMapOfInjective S e.toMonoidHom _).symm _)
        rw [show e.symm y = x by rw [← hxy]; exact e.symm_apply_apply x, hsym]
        exact DFunLike.congr_fun f.2 ⟨x, hx⟩⟩,
     fun _ ↦ Subtype.ext (by ext _; simp), fun _ ↦ Subtype.ext (by ext _; simp)⟩
  have hcomp (h₂ : H₂ →* K) :
      (h₂.comp eH₂.symm.toMonoidHom).comp ((eH₁.symm.trans α).trans eH₂).toMonoidHom =
      (h₂.comp α.toMonoidHom).comp eH₁.symm.toMonoidHom := MonoidHom.ext fun x ↦ by
    change h₂ (eH₂.symm (eH₂ (α (eH₁.symm x)))) = _
    rw [eH₂.symm_apply_apply]
    rfl
  refine ⟨fun h h₂ ↦ ?_, fun h h₂' ↦ ?_⟩
  · have hc := h (h₂.comp eH₂.symm.toMonoidHom)
    rwa [hcomp h₂, hcard H₂ h₂, hcard H₁ (h₂.comp α.toMonoidHom)] at hc
  · let h₂ := h₂'.comp eH₂.toMonoidHom
    rw [show h₂' = h₂.comp eH₂.symm.toMonoidHom from
      MonoidHom.ext fun x ↦ by change h₂' x = h₂' (eH₂ (eH₂.symm x)); rw [eH₂.apply_symm_apply],
      hcomp h₂, hcard H₂ h₂, hcard H₁ (h₂.comp α.toMonoidHom)]
    exact h h₂

private lemma isProfinitelyRigid_of_mulEquiv' {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {H : Subgroup G₁} (hrig : IsProfinitelyRigid (H.map e.toMonoidHom)) :
    IsProfinitelyRigid H := by
  rw [isProfinitelyRigid_iff] at hrig ⊢
  intro L hL α hα
  let eH := Subgroup.equivMapOfInjective H e.toMonoidHom (fun _ _ h ↦ e.injective h)
  let eL := Subgroup.equivMapOfInjective L e.toMonoidHom (fun _ _ h ↦ e.injective h)
  obtain ⟨φ, hφmap, hφpt⟩ := hrig (L.map e.toMonoidHom) (fg_map e.toMonoidHom hL)
    ((eH.symm.trans α).trans eL) ((areMeasureEquivalent_map_mulEquiv_iff' e α).mpr hα)
  refine ⟨(e.trans φ).trans e.symm, map_mulEquiv_conj e φ hφmap, fun h ↦ ?_⟩
  have h1 : φ (e h.1) = e (α h).1 := (hφpt (eH h)).trans <| by
    change (eL (α (eH.symm (eH h))) : G₂) = e (α h).1
    rw [eH.symm_apply_apply]
    rfl
  change e.symm (φ (e h.1)) = (α h).1
  rw [h1, e.symm_apply_apply]

/-- Marked profinite rigidity is invariant under ambient group isomorphisms. -/
theorem isProfinitelyRigid_map_mulEquiv_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₁) :
    IsProfinitelyRigid (H.map e.toMonoidHom) ↔ IsProfinitelyRigid H :=
  ⟨isProfinitelyRigid_of_mulEquiv' e, fun h ↦ isProfinitelyRigid_of_mulEquiv' e.symm <| by
    rwa [Subgroup.map_map, show e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G₁ from
      MonoidHom.ext fun x ↦ e.symm_apply_apply x, Subgroup.map_id]⟩

private lemma isSetwiseProfinitelyRigid_of_mulEquiv' {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {H : Subgroup G₁} (hrig : IsSetwiseProfinitelyRigid (H.map e.toMonoidHom)) :
    IsSetwiseProfinitelyRigid H := by
  rw [isSetwiseProfinitelyRigid_iff] at hrig ⊢
  rintro L hL ⟨α, hα⟩
  obtain ⟨φ, hφmap⟩ := hrig (L.map e.toMonoidHom) (fg_map e.toMonoidHom hL)
    ⟨_, (areMeasureEquivalent_map_mulEquiv_iff' e α).mpr hα⟩
  exact ⟨(e.trans φ).trans e.symm, map_mulEquiv_conj e φ hφmap⟩

/-- Setwise profinite rigidity is invariant under ambient group isomorphisms. -/
theorem isSetwiseProfinitelyRigid_map_mulEquiv_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₁) :
    IsSetwiseProfinitelyRigid (H.map e.toMonoidHom) ↔ IsSetwiseProfinitelyRigid H :=
  ⟨isSetwiseProfinitelyRigid_of_mulEquiv' e, fun h ↦
    isSetwiseProfinitelyRigid_of_mulEquiv' e.symm <| by
      rwa [Subgroup.map_map, show e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G₁ from
        MonoidHom.ext fun x ↦ e.symm_apply_apply x, Subgroup.map_id]⟩

/-- For an internal free product `F = ∏* A_i` and subgroups `P_i ≤ A_i`, the subgroups `P_i`
form an internal free product decomposition of `⨆ i, P_i`. -/
theorem isInternal_iSup_of_le {F : Type*} [Group F] {ι : Type*}
    {A P : ι → Subgroup F} (hA : IsInternalFreeProdI A) (hPA : ∀ i, P i ≤ A i) :
    IsInternalFreeProdI (fun i ↦ (P i).subgroupOf (⨆ j, P j)) := by
  let S := ⨆ j, P j
  let g : Monoid.CoprodI (fun i ↦ ↥((P i).subgroupOf S)) →* F :=
    hA.mulEquiv.toMonoidHom.comp (coprodIMap fun i ↦
      (Subgroup.inclusion (hPA i)).comp (Subgroup.subgroupOfEquivOfLe (le_iSup P i)).toMonoidHom)
  have hg_inj : Function.Injective g :=
    hA.mulEquiv.injective.comp <| coprodIMap_injective fun i ↦
      (Subgroup.inclusion_injective (hPA i)).comp
        (Subgroup.subgroupOfEquivOfLe (le_iSup P i)).injective
  let f : Monoid.CoprodI (fun i ↦ ↥((P i).subgroupOf S)) →* S :=
    Monoid.CoprodI.lift fun i ↦ ((P i).subgroupOf S).subtype
  have hcomp : S.subtype.comp f = g := Monoid.CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦ by
    change ((f (Monoid.CoprodI.of x) : S) : F) = g (Monoid.CoprodI.of x)
    simp only [f, g, Monoid.CoprodI.lift_of, MonoidHom.comp_apply, coprodIMap_of,
      MulEquiv.coe_toMonoidHom, hA.mulEquiv_apply_of]
    rfl
  rw [isInternalFreeProdI_iff]
  refine ⟨fun x y hxy ↦ hg_inj (by rw [← hcomp]; exact congrArg S.subtype hxy), fun s ↦ ?_⟩
  have hle : S ≤ f.range.map S.subtype := iSup_le fun i x hx ↦
    ⟨⟨x, le_iSup P i hx⟩, ⟨Monoid.CoprodI.of (M := fun j ↦ ↥((P j).subgroupOf S)) (i := i)
      ⟨⟨x, le_iSup P i hx⟩, hx⟩, by simp [f]⟩, rfl⟩
  obtain ⟨t, ht, hts⟩ := hle s.2
  exact (Subtype.ext hts) ▸ ht

/-- A free group `FreeGroup α` is the internal free product of its cyclic coordinate factors
`⟨FreeGroup.of a⟩`. -/
theorem isInternal_zpowers_freeGroup_of (α : Type*) :
    IsInternalFreeProdI (fun a : α ↦ Subgroup.zpowers (FreeGroup.of a)) := by
  let inv : FreeGroup α →* Monoid.CoprodI (fun a : α ↦ ↥(Subgroup.zpowers (FreeGroup.of a))) :=
    FreeGroup.lift fun a ↦
      Monoid.CoprodI.of (M := fun b ↦ ↥(Subgroup.zpowers (FreeGroup.of b))) (i := a)
        ⟨FreeGroup.of a, Subgroup.mem_zpowers _⟩
  let toF : Monoid.CoprodI (fun a : α ↦ ↥(Subgroup.zpowers (FreeGroup.of a))) →* FreeGroup α :=
    Monoid.CoprodI.lift fun a ↦ (Subgroup.zpowers (FreeGroup.of a)).subtype
  exact IsInternalFreeProdI.of_mulEquiv
    (MonoidHom.toMulEquiv toF inv
      (Monoid.CoprodI.ext_hom _ _ fun a ↦ MonoidHom.ext fun ⟨x, m, hm⟩ ↦ by
        rw [show (⟨x, m, hm⟩ : Subgroup.zpowers (FreeGroup.of a)) =
          ⟨FreeGroup.of a, Subgroup.mem_zpowers _⟩ ^ m from Subtype.ext hm.symm]
        simp [toF, inv])
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp [toF, inv])) fun _ _ ↦ by simp [toF]

/-! ### 1. Setup and Gluing Criterion (`def:setup`, `lem:product-measure`, `lem:factorwise`,
`cor:betai`, `lem:gluing`) -/

/-- **Setup `def:setup` (`main.tex:1430-1439`)**: if `F = ∏* A_i`, `H_i ≤ A_i`, and
`α : (⨆ i, H_i) ≃* L`, then the images `L_i = α(H_i)` form an internal free product
decomposition of `L`. -/
theorem isInternal_setupFactor {F : Type*} [Group F] {ι : Type*}
    {A H_fac : ι → Subgroup F} {L : Subgroup F}
    (hA : IsInternalFreeProdI A) (hHA : ∀ i, H_fac i ≤ A i)
    (α : (⨆ j, H_fac j : Subgroup F) ≃* L) :
    IsInternalFreeProdI (fun i ↦ (setupFactor α i).subgroupOf L) := by
  have h1 := (isInternal_iSup_of_le hA hHA).map_mulEquiv α
  have heq : (fun i ↦ ((H_fac i).subgroupOf (⨆ j, H_fac j)).map α.toMonoidHom) =
      (fun i ↦ (setupFactor α i).subgroupOf L) := by
    funext i
    ext ⟨y, hy⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, mem_setupFactor_iff]
    exact ⟨fun ⟨⟨x, _⟩, hxH, hxy⟩ ↦ ⟨x, hxH, congrArg Subtype.val hxy⟩,
      fun ⟨x, hxH, hxy⟩ ↦ ⟨⟨x, le_iSup H_fac i hxH⟩, hxH, Subtype.ext hxy⟩⟩
  exact heq ▸ h1

private noncomputable def homCoprodIInternalEquiv {F G : Type*} [Group F] [Group G] {ι : Type*}
    {A : ι → Subgroup F} (hA : IsInternalFreeProdI A) :
    (F →* G) ≃ (∀ i : ι, A i →* G) where
  toFun f i := f.comp (A i).subtype
  invFun g := (Monoid.CoprodI.lift g).comp hA.mulEquiv.symm.toMonoidHom
  left_inv f := MonoidHom.ext fun x ↦ by
    obtain ⟨w, rfl⟩ := hA.mulEquiv.surjective x
    have hlift : Monoid.CoprodI.lift (fun i ↦ f.comp (A i).subtype) =
        f.comp hA.mulEquiv.toMonoidHom :=
      Monoid.CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun a ↦ by simp [hA.mulEquiv_apply_of]
    dsimp only
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hA.mulEquiv.symm_apply_apply]
    exact DFunLike.congr_fun hlift w
  right_inv g := funext fun i ↦ MonoidHom.ext fun a ↦ by
    change Monoid.CoprodI.lift g (hA.mulEquiv.symm (a : F)) = g i a
    rw [hA.mulEquiv_symm_apply_coe, Monoid.CoprodI.lift_of]

private noncomputable def homCoprodIFiberEquiv {F G : Type*} [Group F] [Group G] {ι : Type*}
    {A P : ι → Subgroup F} (hA : IsInternalFreeProdI A) (hPA : ∀ i, P i ≤ A i)
    (h : (⨆ j, P j : Subgroup F) →* G) :
    { f : F →* G // f.comp (⨆ j, P j : Subgroup F).subtype = h } ≃
      (∀ i : ι, { ψ : A i →* G // ψ.comp ((P i).subgroupOf (A i)).subtype =
        (h.comp (Subgroup.inclusion (le_iSup P i))).comp
          (Subgroup.subgroupOfEquivOfLe (hPA i)).toMonoidHom }) where
  toFun f i := ⟨f.1.comp (A i).subtype, MonoidHom.ext fun ⟨⟨x, _⟩, hxP⟩ ↦
    DFunLike.congr_fun f.2 ⟨x, le_iSup P i hxP⟩⟩
  invFun g := ⟨(homCoprodIInternalEquiv hA).symm (fun i ↦ (g i).1), by
    have hP := isInternal_iSup_of_le hA hPA
    refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨w, rfl⟩ := hP.mulEquiv.surjective x
    have h1 : (((homCoprodIInternalEquiv hA).symm fun i ↦ (g i).1).comp
        (⨆ j, P j : Subgroup F).subtype).comp hP.mulEquiv.toMonoidHom =
        h.comp hP.mulEquiv.toMonoidHom :=
      Monoid.CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun ⟨⟨p, hpS⟩, hpP⟩ ↦ by
        change (homCoprodIInternalEquiv hA).symm (fun j ↦ (g j).1) p = h ⟨p, hpS⟩
        have hval := DFunLike.congr_fun
          (congrFun ((homCoprodIInternalEquiv hA).right_inv (fun j ↦ (g j).1)) i) ⟨p, hPA i hpP⟩
        change (homCoprodIInternalEquiv hA).symm (fun j ↦ (g j).1) p =
          (g i).1 ⟨p, hPA i hpP⟩ at hval
        rw [hval]
        exact DFunLike.congr_fun (g i).2 ⟨⟨p, hPA i hpP⟩, hpP⟩
    exact DFunLike.congr_fun h1 w⟩
  left_inv f := Subtype.ext ((homCoprodIInternalEquiv hA).left_inv f.1)
  right_inv g := funext fun i ↦ Subtype.ext
    (congrFun ((homCoprodIInternalEquiv hA).right_inv (fun j ↦ (g j).1)) i)

/-- **Lemma `lem:product-measure` (`main.tex:1445-1466`, fiber cardinality product)**:
for `F = ∏* A_i` and `P_i ≤ A_i`, the fiber cardinalities over `⨆ i, P_i` factor as the product
of the factorwise fiber cardinalities in `A_i`. -/
theorem natCard_hom_iSup_fiber_eq_prod {F G : Type*} [Group F] [Group.FG F]
    [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {A P : ι → Subgroup F} (hA : IsInternalFreeProdI A) (hPA : ∀ i, P i ≤ A i)
    (h : (⨆ j, P j : Subgroup F) →* G) :
    Nat.card { f : F →* G // f.comp (⨆ j, P j : Subgroup F).subtype = h } =
      ∏ i : ι, Nat.card { ψ : A i →* G // ψ.comp ((P i).subgroupOf (A i)).subtype =
        (h.comp (Subgroup.inclusion (le_iSup P i))).comp
          (Subgroup.subgroupOfEquivOfLe (hPA i)).toMonoidHom } := by
  have _ : ∀ i, Finite (A i →* G) := fun i ↦ by
    have _ : Group.FG (A i) := (Group.IsFreeFactor.of_coprodI_bijective hA i).group_fg
    exact Group.finite_monoidHom_of_fg_of_finite (A i) G
  rw [Nat.card_congr (homCoprodIFiberEquiv hA hPA h), Nat.card_pi]

/-- **Lemma `lem:product-measure` (`main.tex:1445-1466`)**: for `F = ∏* A_i` and `P_i ≤ A_i`,
the induced measure on `⨆ i, P_i` is the product of the induced measures on the `P_i` (computed
equivalently in `F` or in `A_i`). -/
theorem subgroupMeasureProb_iSup_of_isInternal {F G : Type*} [Group F] [Group.FG F]
    [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {A P : ι → Subgroup F} (hA : IsInternalFreeProdI A) (hPA : ∀ i, P i ≤ A i)
    (h : (⨆ j, P j : Subgroup F) →* G) :
    subgroupMeasureProb (⨆ j, P j) G h =
      ∏ i : ι, subgroupMeasureProb (P i) G (h.comp (Subgroup.inclusion (le_iSup P i))) := by
  have _ : ∀ i, Finite (A i →* G) := fun i ↦ by
    have _ : Group.FG (A i) := (Group.IsFreeFactor.of_coprodI_bijective hA i).group_fg
    exact Group.finite_monoidHom_of_fg_of_finite (A i) G
  rw [subgroupMeasureProb_def, natCard_hom_iSup_fiber_eq_prod hA hPA h,
    Nat.card_congr (homCoprodIInternalEquiv (G := G) hA), Nat.card_pi]
  push_cast
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← subgroupMeasureProb_def,
      ← subgroupMeasureProb_eq_of_isInternal (hA.splitSingle i) (hPA i)]

/-- **Lemma `lem:factorwise` (`main.tex:1468-1494`)**: in the free-product setup (`def:setup`),
if `α : H ≃* L` is a measure equivalence, then each factor restriction `α_i : H_i ≃* L_i` is
a measure equivalence. -/
theorem areMeasureEquivalent_setupFactorEquiv {F : Type*} [Group F] [Group.FG F]
    {ι : Type*} [Finite ι] {A H_fac : ι → Subgroup F} {L : Subgroup F}
    (hA : IsInternalFreeProdI A) (hHA : ∀ i, H_fac i ≤ A i)
    (α : (⨆ j, H_fac j : Subgroup F) ≃* L) (hα : AreMeasureEquivalent α) (i₀ : ι) :
    AreMeasureEquivalent (setupFactorEquiv α i₀) := by
  classical
  cases nonempty_fintype ι
  rw [← subgroupMeasureProb_eq_iff_areMeasureEquivalent]
  intro G _ _ h₀
  have hL_int := isInternal_setupFactor hA hHA α
  have hL_le : ∀ i, setupFactor α i ≤ L := fun i x hx ↦ by
    obtain ⟨h, hh, rfl⟩ := (mem_setupFactor_iff α i x).mp hx
    exact (α ⟨h, le_iSup H_fac i hh⟩).2
  have _ : Finite (F →* G) := Group.finite_monoidHom_of_fg_of_finite F G
  have _ : Fintype (F →* G) := Fintype.ofFinite _
  let eL : (L →* G) ≃ (∀ i : ι, setupFactor α i →* G) :=
    (homCoprodIInternalEquiv hL_int).trans (Equiv.piCongrRight fun i ↦
      ⟨fun g ↦ g.comp (Subgroup.subgroupOfEquivOfLe (hL_le i)).symm.toMonoidHom,
       fun g ↦ g.comp (Subgroup.subgroupOfEquivOfLe (hL_le i)).toMonoidHom,
       fun _ ↦ by ext _; simp, fun _ ↦ by ext _; simp⟩)
  have heL_apply : ∀ (h : L →* G) (i : ι), eL h i = h.comp (Subgroup.inclusion (hL_le i)) :=
    fun _ _ ↦ MonoidHom.ext fun _ ↦ rfl
  have heL_comp_α : ∀ (h : L →* G) (i : ι),
      (h.comp α.toMonoidHom).comp (Subgroup.inclusion (le_iSup H_fac i)) =
        (eL h i).comp (setupFactorEquiv α i).toMonoidHom := fun h i ↦ MonoidHom.ext fun ⟨x, hx⟩ ↦
    congrArg h (Subtype.ext (coe_setupFactorEquiv_apply α i ⟨x, hx⟩).symm)
  let T : (i : ι) → Finset (setupFactor α i →* G) := fun i ↦
    (Finset.univ.image fun f : F →* G ↦ f.comp (setupFactor α i).subtype) ∪
      (Finset.univ.image fun f : F →* G ↦
        (f.comp (H_fac i).subtype).comp (setupFactorEquiv α i).symm.toMonoidHom)
  have hsum_T_H : ∀ i : ι,
      ∑ hi ∈ T i, subgroupMeasureProb (H_fac i) G (hi.comp (setupFactorEquiv α i).toMonoidHom) =
        1 := fun i ↦ by
    have _ : Nonempty (F →* G) := ⟨1⟩
    simp only [subgroupMeasureProb_def, ← Finset.sum_div, ← Nat.cast_sum]
    let e : (Σ hi : T i, { f : F →* G //
        f.comp (H_fac i).subtype = hi.1.comp (setupFactorEquiv α i).toMonoidHom }) ≃ (F →* G) :=
      ⟨fun p ↦ p.2.1,
       fun f ↦ ⟨⟨(f.comp (H_fac i).subtype).comp (setupFactorEquiv α i).symm.toMonoidHom,
         Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩)⟩,
         ⟨f, by ext x; simp⟩⟩,
       fun ⟨⟨hi, _⟩, ⟨f, hf⟩⟩ ↦ by
         have he : (f.comp (H_fac i).subtype).comp (setupFactorEquiv α i).symm.toMonoidHom = hi :=
           by rw [hf]; ext y; simp
         refine Sigma.ext (Subtype.ext he) ?_
         cases he
         rfl,
       fun _ ↦ rfl⟩
    rw [show ∑ hi ∈ T i, Nat.card { f : F →* G //
        f.comp (H_fac i).subtype = hi.comp (setupFactorEquiv α i).toMonoidHom } =
        Nat.card (F →* G) by
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, ← Finset.sum_attach]
      exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card]
    exact div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let S : (i : ι) → Finset (setupFactor α i →* G) := fun i ↦
    if h : i = i₀ then {h ▸ h₀} else T i
  have hlhs : ∑ g ∈ Fintype.piFinset S, subgroupMeasureProb L G (eL.symm g) =
      subgroupMeasureProb (setupFactor α i₀) G h₀ := by
    have _ : Nonempty (F →* G) := ⟨1⟩
    simp only [subgroupMeasureProb_def, ← Finset.sum_div, ← Nat.cast_sum]
    congr 1
    norm_cast
    let e : (Σ g : Fintype.piFinset S, { f : F →* G // f.comp L.subtype = eL.symm g.1 }) ≃
        { f : F →* G // f.comp (setupFactor α i₀).subtype = h₀ } :=
      ⟨fun ⟨⟨g, hg⟩, ⟨f, hf⟩⟩ ↦ ⟨f, by
          have hg0 : g i₀ = h₀ := by simpa [S] using Fintype.mem_piFinset.mp hg i₀
          rw [← hg0, show g i₀ = eL (eL.symm g) i₀ by simp, heL_apply, ← hf]
          ext x
          rfl⟩,
       fun f ↦ ⟨⟨eL (f.1.comp L.subtype), Fintype.mem_piFinset.mpr fun i ↦ by
          by_cases hi : i = i₀
          · subst hi
            simp only [S, dite_true, Finset.mem_singleton, heL_apply]
            exact f.2
          · simp only [S, hi, dite_false, heL_apply]
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f.1, Finset.mem_univ _, rfl⟩)⟩,
         ⟨f.1, by simp⟩⟩,
       fun ⟨⟨g, _⟩, ⟨f, hf⟩⟩ ↦ by
         have hge : eL (f.comp L.subtype) = g := by rw [hf]; simp
         refine Sigma.ext (Subtype.ext hge) ?_
         cases hge
         rfl,
       fun _ ↦ rfl⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card
  have hrhs : ∑ g ∈ Fintype.piFinset S, subgroupMeasureProb L G (eL.symm g) =
      subgroupMeasureProb (H_fac i₀) G (h₀.comp (setupFactorEquiv α i₀).toMonoidHom) := by
    have hmeq := (subgroupMeasureProb_eq_iff_areMeasureEquivalent α).mpr hα G
    have hterm : ∀ g : ∀ i : ι, setupFactor α i →* G,
        subgroupMeasureProb L G (eL.symm g) =
          ∏ i : ι, subgroupMeasureProb (H_fac i) G
            ((g i).comp (setupFactorEquiv α i).toMonoidHom) := fun g ↦ by
      rw [hmeq (eL.symm g), subgroupMeasureProb_iSup_of_isInternal hA hHA]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [heL_comp_α (eL.symm g) i, eL.apply_symm_apply]
    simp_rw [hterm]
    rw [← Finset.prod_univ_sum S (fun i (hi : setupFactor α i →* G) ↦
        subgroupMeasureProb (H_fac i) G (hi.comp (setupFactorEquiv α i).toMonoidHom)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      Finset.prod_eq_one fun i hi ↦ by simpa [S, Finset.ne_of_mem_erase hi] using hsum_T_H i,
      mul_one]
    simp [S]
  exact hlhs.symm.trans hrhs

/-- **Corollary `cor:betai` (`main.tex:1496-1508`)**: in `def:setup`, if `H_i` is finitely
generated and profinitely rigid in `F`, then `α_i : H_i ≃* L_i` extends to `β_i ∈ Aut(F)`. -/
theorem exists_mulAut_setupFactor {F : Type*} [Group F] [Group.FG F]
    {ι : Type*} [Finite ι] {A H_fac : ι → Subgroup F} {L : Subgroup F}
    (hA : IsInternalFreeProdI A) (hHA : ∀ i, H_fac i ≤ A i)
    (α : (⨆ j, H_fac j : Subgroup F) ≃* L) (hα : AreMeasureEquivalent α)
    {i : ι} (hHi : (H_fac i).FG) (hrig : IsProfinitelyRigid (H_fac i)) :
    ∃ β : MulAut F, (H_fac i).map β.toMonoidHom = setupFactor α i ∧
      ∀ h : H_fac i, (β h : F) = setupFactorEquiv α i h :=
  (isProfinitelyRigid_iff _).mp hrig (setupFactor α i)
    (fg_of_mulEquiv_fg (setupFactorEquiv α i) hHi) (setupFactorEquiv α i)
    (areMeasureEquivalent_setupFactorEquiv hA hHA α hα i)

/-- **Lemma `lem:gluing` (`main.tex:1513-1528`)**: given `F = ∏* A_i` in a finitely generated free
group and `β_i ∈ Aut(F)` whose images `β_i(A_i)` generate `F`, there is a unique `φ ∈ Aut(F)`
agreeing with `β_i` on each `A_i`. -/
theorem existsUnique_mulAut_gluing {F : Type*} [Group F] [IsFreeGroup F] [Group.FG F]
    {ι : Type*} {A : ι → Subgroup F} (hA : IsInternalFreeProdI A)
    (β : ι → MulAut F) (hgen : ⨆ i, (A i).map (β i).toMonoidHom = ⊤) :
    ∃! φ : MulAut F, ∀ i (a : A i), φ a = β i a := by
  let ψ : F →* F :=
    (Monoid.CoprodI.lift fun i ↦ (β i).toMonoidHom.comp (A i).subtype).comp
      hA.mulEquiv.symm.toMonoidHom
  have hψ_apply : ∀ i (a : A i), ψ a = β i a := fun i a ↦ by
    dsimp only [ψ]
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hA.mulEquiv_symm_apply_coe,
      Monoid.CoprodI.lift_of]
    rfl
  have hsurj : Function.Surjective ψ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen]
    exact iSup_le fun i _ ⟨a, ha, hae⟩ ↦ ⟨a, (hψ_apply i ⟨a, ha⟩).trans hae⟩
  have hrf : Group.ResiduallyFinite F := by
    let e := IsFreeGroup.toFreeGroup (G := F)
    rw [Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup]
    intro x hx
    have hex : e x ≠ 1 := fun h ↦ hx (e.injective (h.trans (map_one e).symm))
    obtain ⟨N, hnot⟩ :=
      Group.exists_finiteIndexNormalSubgroup_notMem (G := FreeGroup (IsFreeGroup.Generators F))
        (e x) hex
    have hfinQ : Finite (F ⧸ N.toSubgroup.comap e.toMonoidHom) := by
      let q : F ⧸ N.toSubgroup.comap e.toMonoidHom →
          FreeGroup (IsFreeGroup.Generators F) ⧸ N.toSubgroup :=
        Quotient.map' e.toMonoidHom fun a b hab ↦ by
          rw [QuotientGroup.leftRel_apply] at hab ⊢
          simpa [map_mul, map_inv] using hab
      have hqinj : Function.Injective q := by
        intro u v huv
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective u
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective v
        rw [QuotientGroup.eq]
        have hm := QuotientGroup.eq.mp huv
        simpa [Subgroup.mem_comap, map_mul, map_inv] using hm
      have _ : Finite (FreeGroup (IsFreeGroup.Generators F) ⧸ N.toSubgroup) :=
        Subgroup.finite_quotient_of_finiteIndex
      exact Finite.of_injective q hqinj
    have _ : (N.toSubgroup.comap e.toMonoidHom).FiniteIndex :=
      Subgroup.finiteIndex_of_finite_quotient
    exact ⟨⟨N.toSubgroup.comap e.toMonoidHom, Subgroup.Normal.comap inferInstance e.toMonoidHom,
      inferInstance⟩, hnot⟩
  have hinj : Function.Injective ψ := hrf.injective_of_surjective hsurj
  let φ : MulAut F := MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩
  refine ⟨φ, fun i a ↦ hψ_apply i a, fun φ' hφ' ↦ MulEquiv.ext fun x ↦ ?_⟩
  have hle : (⊤ : Subgroup F) ≤ φ'.toMonoidHom.eqLocus φ.toMonoidHom := by
    rw [← hA.iSup_eq_top]
    refine iSup_le fun i a ha ↦ ?_
    change φ' a = φ a
    rw [hφ' i ⟨a, ha⟩]
    exact (hψ_apply i ⟨a, ha⟩).symm
  exact hle trivial

/-! ### 2. The Free-Product Theorem (`thm:free-prod`, `prop:free-prod-setwise`) -/

private lemma completionClosure_map_aut_of_hΘ {G : Type u} [Group G] {H L : Subgroup G}
    (α : H ≃* L) (Θ : Comp G ≃ₜ* Comp G) (hΘ : ∀ h : H, Θ (etaF G h.1) = etaF G (α h).1) :
    (completionClosure H).toSubgroup.map Θ.toMulEquiv.toMonoidHom =
      (completionClosure L).toSubgroup := by
  have hmap : (H.map (etaH G)).map Θ.toMulEquiv.toMonoidHom = L.map (etaH G) := by
    ext y
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨(α ⟨h, hh⟩).1, (α ⟨h, hh⟩).2, (hΘ ⟨h, hh⟩).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h, hh⟩ := α.surjective ⟨x, hx⟩
      exact ⟨etaH G h.1, ⟨h.1, h.2, rfl⟩,
        (hΘ h).trans (congrArg (etaH G) (congrArg Subtype.val hh))⟩
  ext y
  rw [completionClosure_toSubgroup, completionClosure_toSubgroup]
  change y ∈ Θ.toHomeomorph '' closure ((H.map (etaH G) : Subgroup (Comp G)) : Set (Comp G)) ↔ _
  rw [Homeomorph.image_closure]
  exact (congrArg (y ∈ closure ·) (congrArg SetLike.coe hmap)).to_iff

private lemma completionClosure_algClosure_map_eq
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {H L : Subgroup F} (hH : H.FG) (hL : L.FG) (hHne : H ≠ ⊥) (hLne : L ≠ ⊥)
    (Θ : Comp F ≃ₜ* Comp F)
    (hΘHL : (completionClosure H).toSubgroup.map Θ.toMulEquiv.toMonoidHom =
      (completionClosure L).toSubgroup) :
    (completionClosure (algClosure H)).toSubgroup.map Θ.toMulEquiv.toMonoidHom =
      (completionClosure (algClosure L)).toSubgroup := by
  have hle : ∀ (K₁ K₂ : Subgroup F), K₁.FG → K₁ ≠ ⊥ → (Ψ : Comp F ≃ₜ* Comp F) →
      (completionClosure K₁).toSubgroup.map Ψ.toMulEquiv.toMonoidHom =
        (completionClosure K₂).toSubgroup →
      (completionClosure (algClosure K₁)).toSubgroup.map Ψ.toMulEquiv.toMonoidHom ≤
        (completionClosure (algClosure K₂)).toSubgroup := fun K₁ K₂ hK₁ hK₁ne Ψ hΨ ↦ by
    let L' : ClosedSubgroup (Comp F) :=
      ⟨(completionClosure (algClosure K₂)).toSubgroup.comap Ψ.symm.symm.toMulEquiv.toMonoidHom,
        (completionClosure (algClosure K₂)).isClosed'.preimage Ψ.symm.symm.continuous⟩
    have hL'ff := (isFreeProfiniteFactor_completionClosure_algClosure K₂).of_continuousMulEquiv
      Ψ.symm
    have hKL' : (completionClosure K₁).toSubgroup ≤ L'.toSubgroup := fun x hx ↦ by
      have hmem : Ψ x ∈ (completionClosure K₂).toSubgroup := hΨ ▸ ⟨x, hx, rfl⟩
      rw [completionClosure_toSubgroup] at hmem
      change Ψ x ∈ (completionClosure (algClosure K₂)).toSubgroup
      rw [completionClosure_toSubgroup]
      exact Subgroup.topologicalClosure_mono (Subgroup.map_mono (Subgroup.le_algebraicClosure K₂))
        hmem
    rintro _ ⟨x, hx, rfl⟩
    exact completionClosure_algClosure_le_of_isFreeProfiniteFactor hJSZ hK₁ hK₁ne hL'ff hKL' hx
  have hΘLH : (completionClosure L).toSubgroup.map Θ.symm.toMulEquiv.toMonoidHom =
      (completionClosure H).toSubgroup := by
    rw [← hΘHL, Subgroup.map_map,
      show Θ.symm.toMulEquiv.toMonoidHom.comp Θ.toMulEquiv.toMonoidHom = MonoidHom.id _ from
        MonoidHom.ext fun x ↦ Θ.symm_apply_apply x, Subgroup.map_id]
  exact le_antisymm (hle H L hH hHne Θ hΘHL) fun y hy ↦
    ⟨Θ.symm y, hle L H hL hLne Θ.symm hΘLH ⟨y, hy, rfl⟩, Θ.apply_symm_apply y⟩

private lemma exists_mulAut_gluing_of_factorwise
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {ι : Type*} [Finite ι] {A H_fac : ι → Subgroup F} {L : Subgroup F}
    (hA : IsInternalFreeProdI A)
    (hfg : ∀ i, (H_fac i).FG) (hne : ∀ i, H_fac i ≠ ⊥) (hacl : ∀ i, algClosure (H_fac i) = A i)
    (hL : L.FG) (α : (⨆ j, H_fac j : Subgroup F) ≃* L) (hα : AreMeasureEquivalent α)
    (β : ι → MulAut F) (hβ : ∀ i, (H_fac i).map (β i).toMonoidHom = setupFactor α i) :
    ∃ φ : MulAut F, ∀ i (a : A i), φ a = β i a := by
  let B : ι → Subgroup F := fun i ↦ (A i).map (β i).toMonoidHom
  have hB_eq : ∀ i, B i = algClosure (setupFactor α i) := fun i ↦ by
    have h1 := Subgroup.algebraicClosure_map_mulEquiv (β i) (H_fac i)
    change algClosure ((H_fac i).map (β i).toMonoidHom) =
      (algClosure (H_fac i)).map (β i).toMonoidHom at h1
    rw [hβ i, hacl i] at h1
    exact h1.symm
  let M : Subgroup F := ⨆ i, B i
  have hM_fg : M.FG := fg_iSup_of_finite fun i ↦
    fg_map (β i).toMonoidHom (Group.IsFreeFactor.of_coprodI_bijective hA i).fg
  obtain ⟨Θ, hΘ⟩ := (areMeasureEquivalent_iff_exists_continuousMulEquiv_completion
    (fg_iSup_of_finite hfg) hL α).mp hα
  have hΘ_Bi : ∀ i, (completionClosure (A i)).toSubgroup.map Θ.toMulEquiv.toMonoidHom =
      (completionClosure (B i)).toSubgroup := fun i ↦ by
    have hLi_ne : setupFactor α i ≠ ⊥ := fun hbot ↦ hne i <|
      (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ by
        have h1 : setupFactorEquiv α i ⟨x, hx⟩ = 1 :=
          Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ (setupFactorEquiv α i ⟨x, hx⟩).2))
        have h2 := congrArg (setupFactorEquiv α i).symm h1
        rw [(setupFactorEquiv α i).symm_apply_apply, map_one] at h2
        exact congrArg Subtype.val h2
    rw [← hacl i, hB_eq i]
    exact completionClosure_algClosure_map_eq hJSZ (hfg i)
      (fg_of_mulEquiv_fg (setupFactorEquiv α i) (hfg i)) (hne i) hLi_ne Θ
      (completionClosure_map_aut_of_hΘ (setupFactorEquiv α i) Θ fun h ↦ by
        rw [coe_setupFactorEquiv_apply]
        exact hΘ ⟨h.1, le_iSup H_fac i h.2⟩)
  have hclM_top : (completionClosure M).toSubgroup = ⊤ := by
    let K : Subgroup (Comp F) := (completionClosure M).toSubgroup.comap Θ.toMulEquiv.toMonoidHom
    have hK_eta : ∀ x : F, etaF F x ∈ K := fun x ↦
      (show (⊤ : Subgroup F) ≤ K.comap (etaH F) by
        rw [← hA.iSup_eq_top]
        refine iSup_le fun i a ha ↦ ?_
        have hmemA : etaF F a ∈ (completionClosure (A i)).toSubgroup := by
          rw [completionClosure_toSubgroup]
          exact Subgroup.le_topologicalClosure _ ⟨a, ha, rfl⟩
        have hmemB : Θ (etaF F a) ∈ (completionClosure (B i)).toSubgroup :=
          hΘ_Bi i ▸ ⟨etaF F a, hmemA, rfl⟩
        rw [completionClosure_toSubgroup] at hmemB
        change Θ (etaF F a) ∈ (completionClosure M).toSubgroup
        rw [completionClosure_toSubgroup]
        exact Subgroup.topologicalClosure_mono (Subgroup.map_mono (le_iSup B i)) hmemB) trivial
    have hK_top : K = ⊤ := eq_top_iff.mpr fun y _ ↦ by
      have h1 : y ∈ closure (Set.range (etaF F)) := by
        rw [(ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of F)).closure_range]
        exact Set.mem_univ y
      exact closure_minimal (Set.range_subset_iff.mpr hK_eta)
        ((completionClosure M).isClosed'.preimage Θ.continuous) h1
    exact eq_top_iff.mpr fun y _ ↦ by
      have hy' : Θ.symm y ∈ K := by rw [hK_top]; exact trivial
      change Θ (Θ.symm y) ∈ (completionClosure M).toSubgroup at hy'
      rwa [Θ.apply_symm_apply] at hy'
  have hM_top : M = ⊤ := by
    have hsep := (Subgroup.isSeparable_iff_comap_topologicalClosure_eq M).mp
      (IsFreeGroup.isSeparable_of_fg M hM_fg)
    rw [← completionClosure_toSubgroup, hclM_top] at hsep
    exact hsep.symm.trans (Subgroup.comap_top _)
  obtain ⟨φ, hφ, _⟩ := existsUnique_mulAut_gluing hA β hM_top
  exact ⟨φ, hφ⟩

private lemma algClosure_bot {G : Type u} [Group G] :
    algClosure (⊥ : Subgroup G) = ⊥ :=
  Subgroup.algebraicClosure_eq_self_of_isFreeFactor (Group.isFreeFactor_bot _)

private lemma normalized_reduction_data
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F] {ι : Type*}
    {A H_fac : ι → Subgroup F} (hA : IsInternalFreeProdI A) (hHA : ∀ i, H_fac i ≤ A i)
    (hfg : ∀ i, (H_fac i).FG) :
    let F' := ⨆ i, algClosure (H_fac i)
    let I := { i : ι // H_fac i ≠ ⊥ }
    let A' : I → Subgroup F' := fun i ↦ (algClosure (H_fac i.1)).subgroupOf F'
    let H' : I → Subgroup F' := fun i ↦ (H_fac i.1).subgroupOf F'
    IsInternalFreeProdI A' ∧ (⨆ i, H_fac i).subgroupOf F' = ⨆ i : I, H' i ∧
    (∀ i : I, H' i ≤ A' i) ∧ (∀ i : I, (H' i).FG) ∧ (∀ i : I, H' i ≠ ⊥) ∧
    (∀ i : I, algClosure (H' i) = A' i) := by
  intro F' I A' H'
  have haclH : algClosure (⨆ i, H_fac i) = F' := algClosure_iSup_of_isInternal hA H_fac hHA
  have hF'ff : Group.IsFreeFactor _ F' := haclH ▸ algClosure_isFreeFactorIn _
  have hA_F' : IsInternalFreeProdI (fun i : ι ↦ (algClosure (H_fac i)).subgroupOf F') := by
    have h2 := (isInternal_algClosure_iSup_of_isInternal hA H_fac hHA).map_mulEquiv
      (MulEquiv.subgroupCongr haclH)
    have hfun : (fun i ↦ ((algClosure (H_fac i)).subgroupOf (algClosure (⨆ j, H_fac j))).map
        (MulEquiv.subgroupCongr haclH).toMonoidHom) =
        (fun i ↦ (algClosure (H_fac i)).subgroupOf F') := by
      funext i
      ext ⟨x, hx⟩
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
      refine ⟨fun ⟨⟨y, _⟩, hy, hyx⟩ ↦ ?_, fun hx' ↦ ⟨⟨x, haclH.symm ▸ hx⟩, hx', rfl⟩⟩
      have hyx' : y = x := congrArg (fun z : F' ↦ (z : F)) hyx
      subst hyx'
      exact hy
    exact hfun ▸ h2
  have hA'_sup : (⨆ i : I, A' i) = ⊤ := by
    rw [eq_top_iff, ← hA_F'.iSup_eq_top]
    refine iSup_le fun i ↦ ?_
    by_cases hi : H_fac i = ⊥
    · rw [hi, algClosure_bot, Subgroup.bot_subgroupOf]
      exact bot_le
    · exact le_iSup A' ⟨i, hi⟩
  have hA' : IsInternalFreeProdI A' := by
    have hmap := (hA_F'.subgroupOf_iSup (f := fun i : I ↦ i.1) Subtype.val_injective).map_mulEquiv
      ((MulEquiv.subgroupCongr hA'_sup).trans Subgroup.topEquiv)
    have hfun : (fun i : I ↦ ((A' i).subgroupOf (⨆ j : I, A' j)).map
        ((MulEquiv.subgroupCongr hA'_sup).trans Subgroup.topEquiv).toMonoidHom) = A' := by
      funext i
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
      exact ⟨fun ⟨⟨y, _⟩, hy, hyx⟩ ↦ (hyx : y = x) ▸ hy, fun hx ↦ ⟨⟨x, hA'_sup ▸ trivial⟩, hx, rfl⟩⟩
    exact hfun ▸ hmap
  have hHiF' : ∀ i : ι, H_fac i ≤ F' := fun i ↦
    (Subgroup.le_algebraicClosure (H_fac i)).trans (le_iSup (fun j ↦ algClosure (H_fac j)) i)
  have hH'_eq : (⨆ i, H_fac i).subgroupOf F' = ⨆ i : I, H' i := by
    refine le_antisymm ?_ (iSup_le fun i x hx ↦ le_iSup H_fac i.1 hx)
    rintro ⟨x, hxF'⟩ hxH
    have hle : (⨆ i, H_fac i) ≤ (⨆ i : I, H' i).map F'.subtype := iSup_le fun i y hy ↦ by
      by_cases hi : H_fac i = ⊥
      · rw [hi] at hy
        rw [Subgroup.mem_bot.mp hy]
        exact Subgroup.one_mem _
      · exact ⟨⟨y, hHiF' i hy⟩, le_iSup H' ⟨i, hi⟩ hy, rfl⟩
    obtain ⟨⟨y, hyF'⟩, hy, hyx⟩ := hle hxH
    exact (Subtype.ext hyx : (⟨y, hyF'⟩ : F') = ⟨x, hxF'⟩) ▸ hy
  refine ⟨hA', hH'_eq, fun i _ hx ↦ Subgroup.le_algebraicClosure (H_fac i.1) hx,
    fun i ↦ subgroupOf_fg_of_fg (hfg i.1) (hHiF' i.1), fun i hbot ↦ i.2 <|
      (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦
        congrArg Subtype.val (Subgroup.mem_bot.mp (hbot ▸ hx : (⟨x, hHiF' i.1 hx⟩ : F') ∈ ⊥)),
    fun i ↦ (algClosure_subgroupOf_eq (hHiF' i.1) hF'ff).symm⟩

private lemma isProfinitelyRigid_iSup_of_all
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {ι : Type*} [Finite ι] {A H_fac : ι → Subgroup F}
    (hA : IsInternalFreeProdI A) (hHA : ∀ i, H_fac i ≤ A i)
    (hfg : ∀ i, (H_fac i).FG) (hrig : ∀ i, IsProfinitelyRigid (H_fac i)) :
    IsProfinitelyRigid (⨆ i, H_fac i) := by
  let F' := ⨆ i, algClosure (H_fac i)
  have hred := prop_reduce_iii hJSZ hA hHA hfg
  have _ : Group.FG F' := hred.1.group_fg
  have _ : IsFreeGroup F' := hred.1.isFreeGroup
  rw [hred.2.2.2.2.1]
  let I := { i : ι // H_fac i ≠ ⊥ }
  have _ : Finite I := Subtype.finite
  let H' : I → Subgroup F' := fun i ↦ (H_fac i.1).subgroupOf F'
  obtain ⟨hA', hH'_eq, hH'A', hH'fg, hH'ne, hH'acl⟩ := normalized_reduction_data hA hHA hfg
  rw [hH'_eq, isProfinitelyRigid_iff]
  intro L hL α hα
  choose β hβmap hβpt using fun i : I ↦
    exists_mulAut_setupFactor hA' hH'A' α hα (hH'fg i) ((hred.2.2.2.1 i.1).1.mp (hrig i.1))
  obtain ⟨φ, hφ⟩ :=
    exists_mulAut_gluing_of_factorwise hJSZ hA' hH'fg hH'ne hH'acl hL α hα β hβmap
  have hφpt : ∀ h : (⨆ i : I, H' i : Subgroup F'), (φ h.1 : F') = (α h).1 := fun h ↦
    (show (⊤ : Subgroup (⨆ i : I, H' i : Subgroup F')) ≤
        (φ.toMonoidHom.comp (⨆ i : I, H' i : Subgroup F').subtype).eqLocus
          (L.subtype.comp α.toMonoidHom) by
      rw [← (isInternal_iSup_of_le hA' hH'A').iSup_eq_top]
      refine iSup_le fun i ⟨x, hx⟩ hxi ↦ ?_
      change φ x = (α ⟨x, hx⟩).1
      rw [hφ i ⟨x, hH'A' i hxi⟩, hβpt i ⟨x, hxi⟩, coe_setupFactorEquiv_apply]) trivial
  refine ⟨φ, Subgroup.ext fun y ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hφpt ⟨x, hx⟩ ▸ (α ⟨x, hx⟩).2,
    fun hy ↦ let ⟨h, hh⟩ := α.surjective ⟨y, hy⟩
      ⟨h.1, h.2, (hφpt h).trans (congrArg Subtype.val hh)⟩⟩, hφpt⟩

private lemma areMeasureEquivalent_trans_subgroupCongr' {G : Type*} [Group G]
    {H K₁ K₂ : Subgroup G} (α : H ≃* K₁) (hK : K₁ = K₂) :
    AreMeasureEquivalent (α.trans (MulEquiv.subgroupCongr hK)) ↔ AreMeasureEquivalent α := by
  subst hK
  exact iff_of_eq (congrArg AreMeasureEquivalent (by ext x; rfl))

private lemma isProfinitelyRigid_factor_of_iSup
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {ι : Type*} [Finite ι] {A H_fac : ι → Subgroup F}
    (hA : IsInternalFreeProdI A) (hHA : ∀ i, H_fac i ≤ A i)
    (hfg : ∀ i, (H_fac i).FG) (hrig : IsProfinitelyRigid (⨆ i, H_fac i)) (j : ι) :
    IsProfinitelyRigid (H_fac j) := by
  classical
  cases nonempty_fintype ι
  by_cases hHj : H_fac j = ⊥
  · rw [hHj]
    exact isProfinitelyRigid_bot
  rw [(prop_reduce_i hJSZ (hfg j)).1, isProfinitelyRigid_iff]
  let Aj := algClosure (H_fac j)
  have hAjff : Group.IsFreeFactor _ Aj := algClosure_isFreeFactorIn _
  obtain ⟨Cj, hAjCj⟩ := (Group.isFreeFactor_iff (H := Aj)).mp hAjff
  have hHjAj : H_fac j ≤ Aj := Subgroup.le_algebraicClosure (H_fac j)
  have hAjleA : Aj ≤ A j := Subgroup.algebraicClosure_le_of_isFreeFactor
    (Group.IsFreeFactor.of_coprodI_bijective hA j) (hHA j)
  have _ : Group.FG Aj := hAjff.group_fg
  have _ : IsFreeGroup Aj := hAjff.isFreeGroup
  intro L₀ hL₀ α₀ hα₀
  let Lj : Subgroup F := L₀.map Aj.subtype
  have hLjAj : Lj ≤ Aj := Subgroup.map_subtype_le L₀
  have hLjA : Lj ≤ A j := hLjAj.trans hAjleA
  have hLjsub : Lj.subgroupOf Aj = L₀ :=
    Subgroup.comap_map_eq_self_of_injective Aj.subtype_injective _
  let αj : H_fac j ≃* Lj := ((Subgroup.subgroupOfEquivOfLe hHjAj).symm.trans α₀).trans
    ((MulEquiv.subgroupCongr hLjsub.symm).trans (Subgroup.subgroupOfEquivOfLe hLjAj))
  have hαj : AreMeasureEquivalent αj := by
    rw [areMeasureEquivalent_of_isInternal_iff hAjCj hHjAj hLjAj αj,
      show (((Subgroup.subgroupOfEquivOfLe hHjAj).trans αj).trans
        (Subgroup.subgroupOfEquivOfLe hLjAj).symm) = α₀.trans (MulEquiv.subgroupCongr hLjsub.symm)
        from by ext k; simp [αj], areMeasureEquivalent_trans_subgroupCongr']
    exact hα₀
  let L_fac : ι → Subgroup F := fun i ↦ if i = j then Lj else H_fac i
  have hLA : ∀ i, L_fac i ≤ A i := fun i ↦ by
    by_cases hi : i = j
    · subst hi
      simpa [L_fac] using hLjA
    · simpa [L_fac, hi] using hHA i
  have hLfg : ∀ i, (L_fac i).FG := fun i ↦ by
    by_cases hi : i = j
    · subst hi
      simpa [L_fac] using fg_map Aj.subtype hL₀
    · simpa [L_fac, hi] using hfg i
  let αi : ∀ i : ι, H_fac i ≃* L_fac i := fun i ↦
    if hi : i = j then (hi ▸ αj).trans (MulEquiv.subgroupCongr (by simp [L_fac, hi]))
    else MulEquiv.subgroupCongr (by simp [L_fac, hi])
  have hαi : ∀ i : ι, AreMeasureEquivalent (αi i) := fun i ↦ by
    by_cases hi : i = j
    · subst hi
      rw [show αi i = αj.trans (MulEquiv.subgroupCongr (by simp [L_fac])) by simp [αi],
        areMeasureEquivalent_trans_subgroupCongr']
      exact hαj
    · rw [show αi i = (MulEquiv.refl (H_fac i)).trans
        (MulEquiv.subgroupCongr (by simp [L_fac, hi])) by ext x; simp [αi, hi],
        areMeasureEquivalent_trans_subgroupCongr']
      exact PaperLib.Subgroup.SameSubgroupMeasures.refl _
  let hH_int := isInternal_iSup_of_le hA hHA
  let hL_int := isInternal_iSup_of_le hA hLA
  let e_fac : ∀ i : ι, ↥((H_fac i).subgroupOf (⨆ k, H_fac k)) ≃*
      ↥((L_fac i).subgroupOf (⨆ k, L_fac k)) := fun i ↦
    ((Subgroup.subgroupOfEquivOfLe (le_iSup H_fac i)).trans (αi i)).trans
      (Subgroup.subgroupOfEquivOfLe (le_iSup L_fac i)).symm
  let mapCop : Monoid.CoprodI (fun i ↦ ↥((H_fac i).subgroupOf (⨆ k, H_fac k))) ≃*
      Monoid.CoprodI (fun i ↦ ↥((L_fac i).subgroupOf (⨆ k, L_fac k))) :=
    MulEquiv.coprodICongr e_fac
  let α : (⨆ i, H_fac i : Subgroup F) ≃* (⨆ i, L_fac i : Subgroup F) :=
    (hH_int.mulEquiv.symm.trans mapCop).trans hL_int.mulEquiv
  have hα_apply : ∀ (i : ι) (x : H_fac i), (α ⟨x.1, le_iSup H_fac i x.2⟩ : F) = (αi i x : F) :=
    fun i x ↦ by
      change ((hL_int.mulEquiv (mapCop (hH_int.mulEquiv.symm
        (((⟨⟨x.1, le_iSup H_fac i x.2⟩, x.2⟩ : (H_fac i).subgroupOf (⨆ k, H_fac k)) :
          (⨆ k, H_fac k : Subgroup F))))) : (⨆ k, L_fac k : Subgroup F)) : F) = (αi i x : F)
      rw [hH_int.mulEquiv_symm_apply_coe, show mapCop (Monoid.CoprodI.of
          (M := fun k ↦ ↥((H_fac k).subgroupOf (⨆ m, H_fac m))) (i := i)
          ⟨⟨x.1, le_iSup H_fac i x.2⟩, x.2⟩) = Monoid.CoprodI.of
          (M := fun k ↦ ↥((L_fac k).subgroupOf (⨆ m, L_fac m))) (i := i)
          (e_fac i ⟨⟨x.1, le_iSup H_fac i x.2⟩, x.2⟩) from MulEquiv.coprodICongr_apply_of e_fac _,
        hL_int.mulEquiv_apply_of]
      rfl
  have hα : AreMeasureEquivalent α := by
    rw [← subgroupMeasureProb_eq_iff_areMeasureEquivalent]
    intro G _ _ h
    rw [subgroupMeasureProb_iSup_of_isInternal hA hLA h,
      subgroupMeasureProb_iSup_of_isInternal hA hHA (h.comp α.toMonoidHom)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [(subgroupMeasureProb_eq_iff_areMeasureEquivalent (αi i)).mpr (hαi i) G _]
    congr 1
    ext x
    exact congrArg h (Subtype.ext (hα_apply i x).symm)
  obtain ⟨φ, hφL, hφpt⟩ :=
    (isProfinitelyRigid_iff _).mp hrig (⨆ i, L_fac i) (fg_iSup_of_finite hLfg) α hα
  have hφHj : (H_fac j).map φ.toMonoidHom = Lj := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change φ x ∈ Lj
      rw [hφpt ⟨x, le_iSup H_fac j hx⟩, hα_apply j ⟨x, hx⟩]
      simpa [L_fac] using (αi j ⟨x, hx⟩).2
    · intro hy
      obtain ⟨x, hx⟩ := (αi j).surjective ⟨y, by simpa [L_fac] using hy⟩
      refine ⟨x.1, x.2, ?_⟩
      change φ x.1 = y
      rw [hφpt ⟨x.1, le_iSup H_fac j x.2⟩, hα_apply j x, hx]
  have hφAj : Aj.map φ.toMonoidHom = Aj := by
    have hsub : Aj.map (φ : F →* F) ≤ Aj := by
      have h1 := Subgroup.algebraicClosure_map_mulEquiv φ (H_fac j)
      change algClosure ((H_fac j).map φ.toMonoidHom) = Aj.map (φ : F →* F) at h1
      rw [← h1, hφHj]
      exact Subgroup.algebraicClosure_le_of_isFreeFactor hAjff hLjAj
    have hff1 : Group.IsFreeFactor _ (Aj.map (φ : F →* F)) := hAjff.map_mulEquiv φ
    have hffA := IsFreeGroup.isFreeFactor_of_le_isFreeFactor hff1 hsub
    have _ : Group.FG (Aj.map (φ : F →* F)) := hff1.group_fg
    have _ : Group.FG ((Aj.map (φ : F →* F)).subgroupOf Aj) := hffA.group_fg
    have hr : Group.rank ((Aj.map (φ : F →* F)).subgroupOf Aj) = Group.rank Aj :=
      (Group.rank_congr (Subgroup.subgroupOfEquivOfLe hsub)).trans
        (Group.rank_congr (Subgroup.equivMapOfInjective Aj (φ : F →* F)
          (fun _ _ h ↦ φ.injective h)).symm)
    have htop := IsFreeGroup.eq_top_of_isFreeFactor_of_rank_eq hffA hr
    exact le_antisymm hsub fun a ha ↦ by
      have hmem : (⟨a, ha⟩ : Aj) ∈ (Aj.map (φ : F →* F)).subgroupOf Aj := by
        rw [htop]
        exact trivial
      exact Subgroup.mem_subgroupOf.mp hmem
  refine ⟨stabRestrictHom Aj ⟨φ, mem_stabAut.mpr hφAj⟩, Subgroup.ext fun a ↦ ⟨?_, ?_⟩, fun k ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← hLjsub]
    change ((stabRestrictHom Aj ⟨φ, mem_stabAut.mpr hφAj⟩ x : Aj) : F) ∈ Lj
    rw [coe_stabRestrictHom_apply, ← hφHj]
    exact ⟨x.1, hx, rfl⟩
  · intro ha
    have haL : a.1 ∈ Lj := by
      have hmem : a ∈ Lj.subgroupOf Aj := by rw [hLjsub]; exact ha
      exact Subgroup.mem_subgroupOf.mp hmem
    rw [← hφHj] at haL
    obtain ⟨x, hx, hxa⟩ := haL
    exact ⟨⟨x, hHjAj hx⟩, hx, Subtype.ext
      ((coe_stabRestrictHom_apply Aj ⟨φ, mem_stabAut.mpr hφAj⟩ ⟨x, hHjAj hx⟩).trans hxa)⟩
  · apply Subtype.ext
    rw [coe_stabRestrictHom_apply Aj ⟨φ, mem_stabAut.mpr hφAj⟩ k.1,
      hφpt ⟨k.1.1, le_iSup H_fac j k.2⟩, hα_apply j ⟨k.1.1, k.2⟩]
    simp [αi, αj]
    rfl

/-- **Theorem `thm:free-prod` (`main.tex:327-337, 1543-1678`, equivalence)**: assuming `hJSZ`, for
an internal free product `F = ∏* A_i` and finitely generated `H_i ≤ A_i`, `⨆ i, H_i` is
profinitely rigid in `F` iff every `H_i` is profinitely rigid in `F`. -/
theorem isProfinitelyRigid_iSup_of_isInternal_iff
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {ι : Type*} [Finite ι] {A H_fac : ι → Subgroup F}
    (hA : IsInternalFreeProdI A) (hHA : ∀ i, H_fac i ≤ A i) (hfg : ∀ i, (H_fac i).FG) :
    IsProfinitelyRigid (⨆ i, H_fac i) ↔ ∀ i, IsProfinitelyRigid (H_fac i) :=
  ⟨isProfinitelyRigid_factor_of_iSup hJSZ hA hHA hfg,
    isProfinitelyRigid_iSup_of_all hJSZ hA hHA hfg⟩

/-- **Theorem `thm:free-prod` (`main.tex:335-336`, universal extension)**: in the same setting,
if every `H_i` is profinitely rigid in `F`, then `⨆ i, H_i` is universally profinitely rigid. -/
theorem isUniversallyProfinitelyRigid_iSup_of_isInternal
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {ι : Type*} [Finite ι] {A H_fac : ι → Subgroup F}
    (hA : IsInternalFreeProdI A) (hHA : ∀ i, H_fac i ≤ A i) (hfg : ∀ i, (H_fac i).FG)
    (hrig : ∀ i, IsProfinitelyRigid (H_fac i)) :
    IsUniversallyProfinitelyRigid (⨆ i, H_fac i) :=
  (isProfinitelyRigid_iff_isUniversallyProfinitelyRigid hJSZ (fg_iSup_of_finite hfg)).mp
    (isProfinitelyRigid_iSup_of_all hJSZ hA hHA hfg hrig)

/-- **Proposition `prop:free-prod-setwise` (`main.tex:1684-1700`)**: assuming `hJSZ`, for an
internal free product `F = ∏* A_i` and finitely generated `H_i ≤ A_i`, if every `H_i` is setwise
profinitely rigid in `F`, then `⨆ i, H_i` is setwise profinitely rigid and universally setwise
profinitely rigid in `F`. -/
theorem isSetwiseProfinitelyRigid_iSup_of_isInternal
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {ι : Type*} [Finite ι] {A H_fac : ι → Subgroup F}
    (hA : IsInternalFreeProdI A) (hHA : ∀ i, H_fac i ≤ A i) (hfg : ∀ i, (H_fac i).FG)
    (hset : ∀ i, IsSetwiseProfinitelyRigid (H_fac i)) :
    IsSetwiseProfinitelyRigid (⨆ i, H_fac i) ∧
      IsUniversallySetwiseProfinitelyRigid (⨆ i, H_fac i) := by
  have hmain : IsSetwiseProfinitelyRigid (⨆ i, H_fac i) := by
    let F' := ⨆ i, algClosure (H_fac i)
    have hred := prop_reduce_iii hJSZ hA hHA hfg
    have _ : Group.FG F' := hred.1.group_fg
    have _ : IsFreeGroup F' := hred.1.isFreeGroup
    rw [hred.2.2.2.2.2]
    let I := { i : ι // H_fac i ≠ ⊥ }
    have _ : Finite I := Subtype.finite
    let H' : I → Subgroup F' := fun i ↦ (H_fac i.1).subgroupOf F'
    obtain ⟨hA', hH'_eq, hH'A', hH'fg, hH'ne, hH'acl⟩ := normalized_reduction_data hA hHA hfg
    rw [hH'_eq, isSetwiseProfinitelyRigid_iff]
    rintro L hL ⟨α, hα⟩
    choose β hβmap using fun i : I ↦
      (isSetwiseProfinitelyRigid_iff _).mp ((hred.2.2.2.1 i.1).2.mp (hset i.1)) (setupFactor α i)
        (fg_of_mulEquiv_fg (setupFactorEquiv α i) (hH'fg i))
        ⟨setupFactorEquiv α i, areMeasureEquivalent_setupFactorEquiv hA' hH'A' α hα i⟩
    obtain ⟨φ, hφ⟩ :=
      exists_mulAut_gluing_of_factorwise hJSZ hA' hH'fg hH'ne hH'acl hL α hα β hβmap
    refine ⟨φ, ?_⟩
    rw [Subgroup.map_iSup]
    have hmap_i : ∀ i : I, (H' i).map φ.toMonoidHom = setupFactor α i := fun i ↦ by
      rw [← hβmap i]
      ext y
      simp only [Subgroup.mem_map]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (hφ i ⟨x, hH'A' i hx⟩).symm.trans hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (hφ i ⟨x, hH'A' i hx⟩).trans hxy⟩⟩
    rw [iSup_congr hmap_i]
    refine le_antisymm (iSup_le fun i y hy ↦ by
      obtain ⟨h, hh, rfl⟩ := (mem_setupFactor_iff α i y).mp hy
      exact (α ⟨h, le_iSup H' i hh⟩).2)
      fun y hy ↦ (show (⨆ i : I, (setupFactor α i).subgroupOf L).map L.subtype ≤
        ⨆ i : I, setupFactor α i by
        rw [Subgroup.map_iSup]
        exact iSup_mono fun i _ ⟨⟨_, _⟩, hx, hxe⟩ ↦ hxe ▸ hx)
        ⟨⟨y, hy⟩, (isInternal_setupFactor hA' hH'A' α).iSup_eq_top ▸ trivial, rfl⟩
  exact ⟨hmain, (isSetwiseProfinitelyRigid_iff_isUniversallySetwiseProfinitelyRigid hJSZ
    (fg_iSup_of_finite hfg)).mp hmain⟩

/-! ### 3. Transitivity Along Intermediate Subgroups (`prop:acl-intermediate`) -/

/-- **Proposition `prop:acl-intermediate` (`main.tex:1896-1921`)**: if `K ≤ H ≤ F` are finitely
generated subgroups of a finitely generated free group with `acl_F(K) ≤ H`, then
`acl_H(K) = acl_F(K)` and (assuming `hJSZ`) both marked and setwise profinite rigidity of `K` in
`H` coincide with profinite rigidity of `K` in `F`. -/
theorem algClosure_intermediate_and_rigidity_iff
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {K H : Subgroup F} (hKH : K ≤ H) (hK : K.FG) (hH : H.FG) (hacl : algClosure K ≤ H) :
    (algClosure K).subgroupOf H = algClosure (K.subgroupOf H) ∧
    (IsProfinitelyRigid (K.subgroupOf H) ↔ IsProfinitelyRigid K) ∧
    (IsSetwiseProfinitelyRigid (K.subgroupOf H) ↔ IsSetwiseProfinitelyRigid K) := by
  have _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
  have hacl_eq := IsFreeGroup.algebraicClosure_eq_of_intermediate hKH hacl
  let eAcl : algClosure (K.subgroupOf H) ≃* algClosure K :=
    (MulEquiv.subgroupCongr hacl_eq.symm).trans (Subgroup.subgroupOfEquivOfLe hacl)
  have hK_map : ((K.subgroupOf H).subgroupOf (algClosure (K.subgroupOf H))).map eAcl.toMonoidHom =
      K.subgroupOf (algClosure K) := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨⟨⟨y, _⟩, _⟩, hyK, hyx⟩
      have hyx' : y = x := congrArg (fun z : algClosure K ↦ (z : F)) hyx
      subst hyx'
      exact hyK
    · intro hxK
      have hxK' : x ∈ K := Subgroup.mem_subgroupOf.mp hxK
      have hx_acl : (⟨x, hKH hxK'⟩ : H) ∈ algClosure (K.subgroupOf H) := by
        change (⟨x, hKH hxK'⟩ : H) ∈ Subgroup.algebraicClosure (K.subgroupOf H)
        rw [← hacl_eq]
        exact hx
      exact ⟨⟨⟨x, hKH hxK'⟩, hx_acl⟩, hxK', rfl⟩
  have h1 := prop_reduce_i hJSZ hK
  have h2 := prop_reduce_i hJSZ (subgroupOf_fg_of_fg hK hKH)
  exact ⟨hacl_eq,
    by rw [h1.1, h2.1, ← hK_map, isProfinitelyRigid_map_mulEquiv_iff],
    by rw [h1.2, h2.2, ← hK_map, isSetwiseProfinitelyRigid_map_mulEquiv_iff]⟩

/-! ### 4. Non-Vacuity Witness -/

/-- Unconditional non-vacuity witness for the free-product setup (`def:setup`,
`lem:product-measure`, `thm:free-prod`): nontrivial internal free product in `F_2` with proper
nontrivial finitely generated subgroups `H_i ≤ A_i` (standard Lean axioms only). -/
theorem witness_internal_free_product_setup :
    let A : Fin 2 → Subgroup (FreeGroup (Fin 2)) := fun i ↦ Subgroup.zpowers (FreeGroup.of i)
    let H_fac : Fin 2 → Subgroup (FreeGroup (Fin 2)) :=
      fun i ↦ Subgroup.zpowers (FreeGroup.of i ^ (2 : ℤ))
    IsInternalFreeProdI A ∧ (∀ i, H_fac i ≤ A i) ∧ (∀ i, (H_fac i).FG) ∧
      (∀ i, H_fac i ≠ ⊥) ∧ (∀ i, H_fac i ≠ A i) := by
  refine ⟨isInternal_zpowers_freeGroup_of (Fin 2), fun i ↦ Subgroup.zpowers_le.mpr ⟨2, rfl⟩,
    fun _ ↦ fg_zpowers _, fun i hbot ↦ ?_, fun i heq ↦ ?_⟩
  · have h1 : FreeGroup.of i ^ (2 : ℤ) ∈ (⊥ : Subgroup _) :=
      (show Subgroup.zpowers (FreeGroup.of i ^ (2 : ℤ)) = ⊥ from hbot) ▸ Subgroup.mem_zpowers _
    have h2 := congrArg (FreeGroup.lift fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ))
      (Subgroup.mem_bot.mp h1)
    simp at h2
  · obtain ⟨t, ht⟩ : FreeGroup.of i ∈ Subgroup.zpowers (FreeGroup.of i ^ (2 : ℤ)) :=
      (show Subgroup.zpowers (FreeGroup.of i ^ (2 : ℤ)) = _ from heq) ▸ Subgroup.mem_zpowers _
    have h4 : (Multiplicative.ofAdd (1 : ℤ) ^ (2 : ℤ)) ^ t = Multiplicative.ofAdd (1 : ℤ) := by
      simpa [map_zpow] using
        congrArg (FreeGroup.lift fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ)) ht
    rw [← zpow_mul, ← ofAdd_zsmul] at h4
    have : (2 : ℤ) * t = 1 := by simpa using Multiplicative.ofAdd.injective h4
    omega

end Papers.arxiv_2602_12815
