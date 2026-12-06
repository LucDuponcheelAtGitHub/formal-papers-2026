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

public import PaperLib.GroupTheory.Automorphism.AbelianizationSurj
public import PaperLib.GroupTheory.FiniteAbelian.LatticeInvariantFactors
public import Papers.arxiv_2602_12815.Preliminaries

import PaperLib.GroupTheory.FreeGroup.HallSeparability
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Profinite.Completion

/-!
# Setwise versus Marked Profinite Rigidity, Measure Invariants, and Universality

Formalizes `arXiv:2602.12815v2` (Shrinit Singh), Section 3: measure-preserving automorphisms
(`lem:aut`, `lem:groupoid`, `thm:setwise-marked`, `cor:ff-setwise-marked`), measure invariants
(`lem:abelian-invariant`, `prop:invariants`, rigidity of free factors, `ex:invariants`), and
universality and reduction to the algebraic closure (`thm:universal`, `prop:reduce`).
Uses standard Lean axioms except the published Parzanchevski--Puder (`[PP]`) theorem; results
depending on `lem:smallest-factor` take the unrefereed
Jaikin-Zapirain--Souza--Zalesski splitting statement (`hJSZ`) explicitly.
-/

public section

universe u

namespace Papers.arxiv_2602_12815

open CategoryTheory
open scoped Pointwise commutatorElement

private abbrev Comp (G : Type u) [Group G] :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)
private abbrev etaH (G : Type u) [Group G] :=
    (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom
private abbrev etaF (G : Type u) [Group G] := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G)

private lemma areMeasureEquivalent_trans_subgroupCongr {G : Type*} [Group G]
    {H K₁ K₂ : Subgroup G} (α : H ≃* K₁) (hK : K₁ = K₂) :
    AreMeasureEquivalent (α.trans (MulEquiv.subgroupCongr hK)) ↔ AreMeasureEquivalent α := by
  subst hK; exact iff_of_eq (congrArg AreMeasureEquivalent (by ext x; rfl))

private lemma fg_map {G₁ G₂ : Type*} [Group G₁] [Group G₂] (f : G₁ →* G₂) {H : Subgroup G₁}
    (hH : H.FG) : (H.map f).FG := by
  have _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
  exact (Group.fg_iff_subgroup_fg (H.map f)).mp
    (Group.fg_of_surjective (f.subgroupMap_surjective H))

private lemma map_trans_toMonoidHom {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (e₁ : G₁ ≃* G₂) (e₂ : G₂ ≃* G₃) (H : Subgroup G₁) :
    H.map (e₁.trans e₂).toMonoidHom = (H.map e₁.toMonoidHom).map e₂.toMonoidHom := by
  rw [Subgroup.map_map]; rfl

private lemma map_symm_cancel {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₁) : (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by
  rw [Subgroup.map_map, show e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G₁ from
    MonoidHom.ext fun x ↦ e.symm_apply_apply x, Subgroup.map_id]

private lemma map_symm_cancel_left {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₂) : (H.map e.symm.toMonoidHom).map e.toMonoidHom = H := by
  rw [Subgroup.map_map, show e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id G₂ from
    MonoidHom.ext fun x ↦ e.apply_symm_apply x, Subgroup.map_id]

private noncomputable def equivMapAut {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₁) : H ≃* H.map e.toMonoidHom :=
  Subgroup.equivMapOfInjective H e.toMonoidHom (fun _ _ h ↦ e.injective h)

/-! ### 1. Measure-Preserving Automorphisms (`lem:aut`, `lem:groupoid`, `thm:setwise-marked`,
`cor:ff-setwise-marked`) -/

/-- **Lemma `lem:aut` (`main.tex:710-713`)**: for every `ψ ∈ Aut(G)` and `H ≤ G`, the restriction
`ψ|_H : H ≃* ψ(H)` is a measure equivalence. -/
theorem areMeasureEquivalent_restrict_mulAut {G : Type*} [Group G] (ψ : MulAut G) (H : Subgroup G) :
    AreMeasureEquivalent
      (Subgroup.equivMapOfInjective H ψ.toMonoidHom (fun _ _ h ↦ ψ.injective h)) := by
  simp only [PaperLib.Subgroup.sameSubgroupMeasures_iff]; intro K _ _ h
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨f.1.comp ψ.toMonoidHom, by
        ext x; exact DFunLike.congr_fun f.2 ⟨ψ x.1, x.1, x.2, rfl⟩⟩
      invFun := fun f ↦ ⟨f.1.comp ψ.symm.toMonoidHom, by
        ext ⟨y, x, hx, hxy⟩
        have hfx : f.1 x = h ⟨ψ x, x, hx, rfl⟩ := DFunLike.congr_fun f.2 ⟨x, hx⟩
        change f.1 (ψ.symm y) = h ⟨y, x, hx, hxy⟩
        rw [show ψ.symm y = x by rw [← hxy]; exact ψ.symm_apply_apply x, hfx]
        exact congrArg h (Subtype.ext hxy)⟩
      left_inv := fun f ↦ Subtype.ext (by ext x; simp)
      right_inv := fun f ↦ Subtype.ext (by ext x; simp) }

/-- Every automorphism of `H` induced by the setwise stabilizer of `H` in `Aut(G)` lies in
`MP_G(H)` (`lem:aut`, `main.tex:267, 760`). -/
theorem stabRestrictHom_range_le_mpSubgroup {G : Type*} [Group G] (H : Subgroup G) :
    (stabRestrictHom H).range ≤ mpSubgroup H := by
  rintro γ ⟨⟨ψ, hψ⟩, rfl⟩; rw [mem_mpSubgroup]
  have heq : stabRestrictHom H ⟨ψ, hψ⟩ =
      (equivMapAut ψ H).trans (MulEquiv.subgroupCongr (mem_stabAut.mp hψ)) := by
    ext x; exact coe_stabRestrictHom_apply H ⟨ψ, hψ⟩ x
  rw [heq, areMeasureEquivalent_trans_subgroupCongr]; exact areMeasureEquivalent_restrict_mulAut ψ H

/-- **Lemma `lem:groupoid` (`main.tex:733-735`, composition)**: measure equivalences are closed
under composition. -/
theorem areMeasureEquivalent_comp {G : Type*} [Group G] {H₁ H₂ H₃ : Subgroup G}
    {α : H₁ ≃* H₂} {β : H₂ ≃* H₃} (hα : AreMeasureEquivalent α) (hβ : AreMeasureEquivalent β) :
    AreMeasureEquivalent (α.trans β) := hα.trans hβ

/-- **Lemma `lem:groupoid` (`main.tex:733-735`, inversion)**: measure equivalences are closed
under inversion. -/
theorem areMeasureEquivalent_symm {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    {α : H₁ ≃* H₂} (hα : AreMeasureEquivalent α) :
    AreMeasureEquivalent α.symm := hα.symm

/-- **Theorem `thm:setwise-marked` (`main.tex:269-276, 765-790`)**: a finitely generated subgroup
`H ≤ G` is profinitely rigid iff it is setwise profinitely rigid and `MP_G(H) = im(ρ_H)`. -/
theorem isProfinitelyRigid_iff_setwise_and_mp {G : Type*} [Group G] {H : Subgroup G} (hH : H.FG) :
    IsProfinitelyRigid H ↔
      IsSetwiseProfinitelyRigid H ∧ mpSubgroup H = (stabRestrictHom H).range := by
  rw [isProfinitelyRigid_iff, isSetwiseProfinitelyRigid_iff]; constructor
  · intro hrig
    refine ⟨fun L hL ⟨α, hα⟩ ↦ (hrig L hL α hα).imp fun _ h ↦ h.1,
      le_antisymm (fun γ hγ ↦ ?_) (stabRestrictHom_range_le_mpSubgroup H)⟩
    obtain ⟨φ, hφH, hφpt⟩ := hrig H hH γ (mem_mpSubgroup.mp hγ)
    exact ⟨⟨φ, mem_stabAut.mpr hφH⟩, by
      ext h; exact (coe_stabRestrictHom_apply H ⟨φ, mem_stabAut.mpr hφH⟩ h).trans (hφpt h)⟩
  · rintro ⟨hset, hmp⟩ L hL α hα
    obtain ⟨ψ, hψ⟩ := hset L hL ⟨α, hα⟩
    let eψ : H ≃* L := (equivMapAut ψ H).trans (MulEquiv.subgroupCongr hψ)
    have heψ : AreMeasureEquivalent eψ :=
      (areMeasureEquivalent_trans_subgroupCongr _ hψ).mpr (areMeasureEquivalent_restrict_mulAut ψ H)
    obtain ⟨⟨δ, hδ⟩, hδγ⟩ : α.trans eψ.symm ∈ (stabRestrictHom H).range :=
      hmp ▸ mem_mpSubgroup.mpr (areMeasureEquivalent_comp hα (areMeasureEquivalent_symm heψ))
    refine ⟨δ.trans ψ, by rw [map_trans_toMonoidHom, mem_stabAut.mp hδ, hψ], fun h ↦ ?_⟩
    have hδh : (δ h.1 : G) = ((α.trans eψ.symm) h : H).1 := by
      have h1 := coe_stabRestrictHom_apply H ⟨δ, hδ⟩ h; rw [hδγ] at h1; exact h1.symm
    change ψ (δ h.1) = (α h).1; rw [hδh]; exact congrArg Subtype.val (eψ.apply_symm_apply (α h))

/-- **Corollary `cor:ff-setwise-marked` (`main.tex:280-283, 800-806`)**: for a free factor `H`
of a finitely generated group `F`, marked and setwise profinite rigidity coincide. -/
theorem isProfinitelyRigid_iff_setwise_of_isFreeFactorIn {F : Type*} [Group F] [Group.FG F]
    {H : Subgroup F} (hH : Group.IsFreeFactor _ H) :
    IsProfinitelyRigid H ↔ IsSetwiseProfinitelyRigid H := by
  rw [isProfinitelyRigid_iff_setwise_and_mp hH.fg]
  refine ⟨fun h ↦ h.1, fun hset ↦ ⟨hset, le_antisymm (fun γ _ ↦ ?_)
    (stabRestrictHom_range_le_mpSubgroup H)⟩⟩
  obtain ⟨φ, hφ⟩ := hH.exists_mulAut_restrict_eq γ
  have hstab : H.map φ.toMonoidHom = H := by
    ext x; constructor
    · rintro ⟨h, hh, rfl⟩; change φ h ∈ H; rw [hφ ⟨h, hh⟩]; exact (γ ⟨h, hh⟩).2
    · intro hx; refine ⟨(γ.symm ⟨x, hx⟩).1, (γ.symm ⟨x, hx⟩).2, ?_⟩
      change φ (γ.symm ⟨x, hx⟩).1 = x; rw [hφ (γ.symm ⟨x, hx⟩)]
      exact congrArg Subtype.val (γ.apply_symm_apply ⟨x, hx⟩)
  exact ⟨⟨φ, mem_stabAut.mpr hstab⟩, by
    ext h; exact (coe_stabRestrictHom_apply H ⟨φ, mem_stabAut.mpr hstab⟩ h).trans (hφ h)⟩

/-! ### 2. Measure Invariants (`lem:abelian-invariant`, `prop:invariants`, free factors,
`ex:invariants`) -/

/-- The additive image `π(H) ≤ ℤ^n` of a subgroup `H ≤ F_n` under abelianization
(`sec:invariants`, `main.tex:816-831`). -/
noncomputable def abSubmodule {n : ℕ} (H : Subgroup (FreeGroup (Fin n))) :
    Submodule ℤ (Fin n → ℤ) :=
  AddSubgroup.toIntSubmodule (AddSubgroup.toSubgroup.symm (H.map (FreeGroup.abPiHom n)))

@[simp]
theorem mem_abSubmodule {n : ℕ} {H : Subgroup (FreeGroup (Fin n))} {v : Fin n → ℤ} :
    v ∈ abSubmodule H ↔ Multiplicative.ofAdd v ∈ H.map (FreeGroup.abPiHom n) := by
  rw [abSubmodule]; rfl

private lemma completionClosure_map_aut_of_hΘ {G : Type u} [Group G] {H L : Subgroup G}
    (α : H ≃* L) (Θ : Comp G ≃ₜ* Comp G) (hΘ : ∀ h : H, Θ (etaF G h.1) = etaF G (α h).1) :
    (completionClosure H).toSubgroup.map Θ.toMulEquiv.toMonoidHom =
      (completionClosure L).toSubgroup := by
  have hmap : (H.map (etaH G)).map Θ.toMulEquiv.toMonoidHom = L.map (etaH G) := by
    ext y; constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨(α ⟨h, hh⟩).1, (α ⟨h, hh⟩).2, (hΘ ⟨h, hh⟩).symm⟩
    · rintro ⟨x, hx, rfl⟩; obtain ⟨h, hh⟩ := α.surjective ⟨x, hx⟩
      exact ⟨etaH G h.1, ⟨h.1, h.2, rfl⟩,
        (hΘ h).trans (congrArg (etaH G) (congrArg Subtype.val hh))⟩
  ext y; rw [completionClosure_toSubgroup, completionClosure_toSubgroup]
  have himg : Θ.toHomeomorph '' ((H.map (etaH G) : Subgroup (Comp G)) : Set (Comp G)) =
      ((H.map (etaH G)).map Θ.toMulEquiv.toMonoidHom : Set (Comp G)) := rfl
  change y ∈ Θ.toHomeomorph '' closure ((H.map (etaH G) : Subgroup (Comp G)) : Set (Comp G)) ↔
    y ∈ closure ((L.map (etaH G) : Subgroup (Comp G)) : Set (Comp G))
  rw [Homeomorph.image_closure, himg, hmap]

private lemma completionClosure_eq_ker_coordinateHom {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] (hfi : N.FiniteIndex) :
    (completionClosure N).toSubgroup =
      (TauCeti.ProfiniteCompletion.coordinateHom G ⟨N, ‹_›, hfi⟩).ker := by
  let φ := TauCeti.ProfiniteCompletion.coordinateHom G ⟨N, ‹_›, hfi⟩
  have hopen : IsOpen (φ.ker : Set (Comp G)) := by
    let _ : TopologicalSpace (G ⧸ N) := ⊥
    have _ : DiscreteTopology (G ⧸ N) := ⟨rfl⟩
    exact (isOpen_discrete ({1} : Set (G ⧸ N))).preimage
      (TauCeti.ProfiniteCompletion.continuous_coordinateHom G ⟨N, ‹_›, hfi⟩)
  have hclosed : IsClosed (φ.ker : Set (Comp G)) := Subgroup.isClosed_of_isOpen _ hopen
  have hmem : ∀ g : G, etaF G g ∈ φ.ker ↔ g ∈ N := fun g ↦ by
    rw [MonoidHom.mem_ker, TauCeti.ProfiniteCompletion.coordinateHom_etaFn,
      QuotientGroup.eq_one_iff]
  rw [completionClosure_toSubgroup]
  refine le_antisymm (Subgroup.topologicalClosure_minimal _ (by
    rintro _ ⟨g, hgN, rfl⟩; exact (hmem g).mpr hgN) hclosed) fun x hx ↦ ?_
  change x ∈ closure ((N.map (etaH G) : Subgroup (Comp G)) : Set (Comp G))
  rw [mem_closure_iff]; intro W hW hxW
  obtain ⟨g, hgW, hgK⟩ :=
    (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of G)).exists_mem_open
      (hW.inter hopen) ⟨x, hxW, hx⟩
  exact ⟨etaF G g, hgW, g, (hmem g).mp hgK, rfl⟩

private lemma isOpen_completionClosure_of_finiteIndex_normal {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] (hfi : N.FiniteIndex) :
    IsOpen ((completionClosure N).toSubgroup : Set (Comp G)) := by
  rw [completionClosure_eq_ker_coordinateHom N hfi]
  let _ : TopologicalSpace (G ⧸ N) := ⊥
  have _ : DiscreteTopology (G ⧸ N) := ⟨rfl⟩
  exact (isOpen_discrete ({1} : Set (G ⧸ N))).preimage
    (TauCeti.ProfiniteCompletion.continuous_coordinateHom G ⟨N, ‹_›, hfi⟩)

private lemma isOpen_completionClosure_of_finiteIndex {G : Type u} [Group G]
    (K : Subgroup G) (hfi : K.FiniteIndex) :
    IsOpen ((completionClosure K).toSubgroup : Set (Comp G)) := by
  have _ : K.FiniteIndex := hfi
  have hle : (completionClosure K.normalCore).toSubgroup ≤ (completionClosure K).toSubgroup := by
    rw [completionClosure_toSubgroup, completionClosure_toSubgroup]
    exact Subgroup.topologicalClosure_mono (Subgroup.map_mono K.normalCore_le)
  exact Subgroup.isOpen_mono hle
    (isOpen_completionClosure_of_finiteIndex_normal K.normalCore inferInstance)

private lemma completionClosure_normal_of_normal {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] (hfi : N.FiniteIndex) :
    (completionClosure N).toSubgroup.Normal := by
  rw [completionClosure_eq_ker_coordinateHom N hfi]
  exact MonoidHom.normal_ker _

private lemma quotient_completion_equiv {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (hfi : N.FiniteIndex) :
    let _ : (completionClosure N).toSubgroup.Normal := completionClosure_normal_of_normal N hfi
    Nonempty ((G ⧸ N) ≃* Comp G ⧸ (completionClosure N).toSubgroup) := by
  let _ : (completionClosure N).toSubgroup.Normal := completionClosure_normal_of_normal N hfi
  let φ := TauCeti.ProfiniteCompletion.coordinateHom G ⟨N, ‹_›, hfi⟩
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨etaF G g, TauCeti.ProfiniteCompletion.coordinateHom_etaFn G ⟨N, ‹_›, hfi⟩ g⟩
  exact ⟨((QuotientGroup.quotientMulEquivOfEq
    (completionClosure_eq_ker_coordinateHom N hfi)).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)).symm⟩

private lemma index_completionClosure_eq {G : Type u} [Group G]
    (K : Subgroup G) (hfi : K.FiniteIndex) :
    K.index = (completionClosure K).toSubgroup.index := by
  have _ : K.FiniteIndex := hfi
  have hKopen : IsOpen ((completionClosure K).toSubgroup : Set (Comp G)) :=
    isOpen_completionClosure_of_finiteIndex K hfi
  have hNopen : IsOpen ((completionClosure K.normalCore).toSubgroup : Set (Comp G)) :=
    isOpen_completionClosure_of_finiteIndex_normal K.normalCore inferInstance
  have hcomap : (completionClosure K).toSubgroup.comap (etaH G) = K := by
    refine le_antisymm (fun g hg ↦ ?_) (fun g hg ↦ by
      rw [Subgroup.mem_comap, completionClosure_toSubgroup]
      exact Subgroup.le_topologicalClosure _ ⟨g, hg, rfl⟩)
    rw [Subgroup.mem_comap, completionClosure_toSubgroup] at hg
    change etaH G g ∈ closure ((K.map (etaH G) : Subgroup (Comp G)) : Set (Comp G)) at hg
    have hnb : IsOpen ((Homeomorph.mulLeft (etaH G g)) ''
        ((completionClosure K.normalCore).toSubgroup : Set (Comp G))) :=
      (Homeomorph.mulLeft (etaH G g)).isOpenMap _ hNopen
    have hmem0 : etaH G g ∈ (Homeomorph.mulLeft (etaH G g)) ''
        ((completionClosure K.normalCore).toSubgroup : Set (Comp G)) :=
      ⟨1, (completionClosure K.normalCore).toSubgroup.one_mem, mul_one _⟩
    obtain ⟨y, ⟨u, huN, rfl⟩, k, hkK, hky⟩ := (mem_closure_iff.mp hg) _ hnb hmem0
    have hker : etaH G (g⁻¹ * k) ∈ (completionClosure K.normalCore).toSubgroup := by
      rw [map_mul, map_inv]
      have : (etaH G g)⁻¹ * etaH G k = u := by
        have h1 : etaH G g * u = etaH G k := hky.symm; rw [← h1]; group
      rw [this]; exact huN
    rw [completionClosure_eq_ker_coordinateHom K.normalCore inferInstance,
      MonoidHom.mem_ker] at hker
    have hgk : g⁻¹ * k ∈ K.normalCore := by
      rw [← QuotientGroup.eq_one_iff]
      exact (TauCeti.ProfiniteCompletion.coordinateHom_etaFn G
        ⟨K.normalCore, inferInstance, inferInstance⟩ (g⁻¹ * k)).symm.trans hker
    have hkg : k⁻¹ * g ∈ K := K.normalCore_le (by
      simpa [mul_inv_rev] using K.normalCore.inv_mem hgk)
    have hge : g = k * (k⁻¹ * g) := by group
    rw [hge]; exact K.mul_mem hkK hkg
  let f : G ⧸ K → Comp G ⧸ (completionClosure K).toSubgroup :=
    Quotient.map' (etaH G) fun a b hab ↦ by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      rw [← map_inv (etaH G), ← map_mul (etaH G)]
      rw [← hcomap] at hab
      exact hab
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [QuotientGroup.eq]
    have hmem : (etaH G a)⁻¹ * etaH G b ∈ (completionClosure K).toSubgroup :=
      QuotientGroup.eq.mp hxy
    rw [← map_inv (etaH G), ← map_mul (etaH G)] at hmem
    exact hcomap ▸ hmem
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨g, u, hu, hxu⟩ :=
      (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of G)).exists_mem_open
        ((Homeomorph.mulLeft x).isOpenMap _ hKopen)
        ⟨x, 1, (completionClosure K).toSubgroup.one_mem, mul_one x⟩
    refine ⟨QuotientGroup.mk g, QuotientGroup.eq.mpr ?_⟩
    have hinv : (etaH G g)⁻¹ * x = u⁻¹ := by
      have : x * u = etaH G g := hxu; rw [← this]; group
    rw [hinv]; exact (completionClosure K).toSubgroup.inv_mem hu
  exact Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)

private def abExpWords (m : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.commutatorWord, FreeGroup.of (0 : Fin 2) ^ m}

private lemma verbalSubgroup_abExpWords_eq {n m : ℕ} :
    Group.verbalSubgroup (FreeGroup (Fin n)) (abExpWords m) =
      (((m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup.toSubgroup).comap
        (FreeGroup.abPiHom n) := by
  have hcomm_le : commutator (FreeGroup (Fin n)) ≤
      Group.verbalSubgroup (FreeGroup (Fin n)) (abExpWords m) := by
    rw [commutator, Subgroup.commutator_le]; intro x _ y _
    have hev := Group.evalWord_mem_verbalSubgroup (G := FreeGroup (Fin n))
      (Set.mem_insert _ _ : FreeGroup.commutatorWord ∈ abExpWords m) ![x, y]
    rwa [FreeGroup.evalWord_commutatorWord_eq_commutatorElement] at hev
  have hpow_mem : ∀ x : FreeGroup (Fin n),
      x ^ m ∈ Group.verbalSubgroup (FreeGroup (Fin n)) (abExpWords m) := fun x ↦ by
    have hev := Group.evalWord_mem_verbalSubgroup (G := FreeGroup (Fin n))
      (Set.mem_insert_of_mem _ (Set.mem_singleton _) :
        FreeGroup.of (0 : Fin 2) ^ m ∈ abExpWords m) ![x, 1]
    rwa [show FreeGroup.evalWord (FreeGroup.of (0 : Fin 2) ^ m)
      (![x, 1] : Fin 2 → FreeGroup (Fin n)) = x ^ m by simp] at hev
  refine le_antisymm ?_ ?_
  · rw [Group.verbalSubgroup_eq_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨hv, rfl⟩, g, rfl⟩
    change FreeGroup.abPiHom n (FreeGroup.evalWord v g) ∈
      ((m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup.toSubgroup
    rcases hv with rfl | rfl
    · have h1 : FreeGroup.abPiHom n (FreeGroup.evalWord FreeGroup.commutatorWord g) = 1 := by
        rw [FreeGroup.evalWord_commutatorWord_eq_commutatorElement, commutatorElement_def,
          map_mul, map_mul, map_mul, map_inv, map_inv]
        rw [mul_assoc (FreeGroup.abPiHom n (g 0)), mul_comm (FreeGroup.abPiHom n (g 1)),
          ← mul_assoc, mul_inv_cancel_right, mul_inv_cancel]
      rw [h1]; exact Subgroup.one_mem _
    · simp only [FreeGroup.evalWord_pow, FreeGroup.evalWord_of, map_pow]
      refine ⟨Multiplicative.toAdd (FreeGroup.abPiHom n (g 0)), Submodule.mem_top, ?_⟩
      change Multiplicative.ofAdd ((m : ℤ) • Multiplicative.toAdd (FreeGroup.abPiHom n (g 0))) =
        (FreeGroup.abPiHom n (g 0)) ^ m
      rw [natCast_zsmul, ofAdd_nsmul, ofAdd_toAdd]
  · intro w hw; obtain ⟨v, -, hv⟩ := hw
    have hv' : Multiplicative.toAdd (FreeGroup.abPiHom n w) = (m : ℤ) • v := hv.symm
    let L : List (FreeGroup (Fin n)) := (List.finRange n).map fun i ↦ (FreeGroup.of i ^ v i) ^ m
    have hL_mem : L.prod ∈ Group.verbalSubgroup (FreeGroup (Fin n)) (abExpWords m) :=
      Subgroup.list_prod_mem _ fun x hx ↦ by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact hpow_mem _
    have hab_eq : FreeGroup.abPiHom n L.prod = FreeGroup.abPiHom n w := by
      apply Multiplicative.toAdd.injective; rw [hv', map_list_prod, List.map_map]
      have hprod : ((List.finRange n).map (FreeGroup.abPiHom n ∘
          fun i ↦ (FreeGroup.of i ^ v i) ^ m)).prod =
          ∏ i : Fin n, FreeGroup.abPiHom n ((FreeGroup.of i ^ v i) ^ m) :=
        (Fin.prod_univ_def _).symm
      rw [hprod, toAdd_prod]; ext j
      simp only [map_pow, map_zpow, FreeGroup.abPiHom_of, toAdd_pow, toAdd_zpow, toAdd_ofAdd,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul]
      simp [Pi.single_apply, mul_comm]
    have hdiff : w * L.prod⁻¹ ∈ commutator (FreeGroup (Fin n)) := by
      rw [← FreeGroup.ker_abPiHom n, MonoidHom.mem_ker, map_mul, map_inv, hab_eq, mul_inv_cancel]
    simpa [mul_assoc] using Subgroup.mul_mem _ (hcomm_le hdiff) hL_mem

private lemma sup_abExpWords_eq_comap {n m : ℕ} (H : Subgroup (FreeGroup (Fin n))) :
    H ⊔ Group.verbalSubgroup (FreeGroup (Fin n)) (abExpWords m) =
      ((abSubmodule H ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup.toSubgroup).comap
        (FreeGroup.abPiHom n) := by
  have hN := verbalSubgroup_abExpWords_eq (n := n) (m := m)
  refine le_antisymm (sup_le (fun h hh ↦ Submodule.mem_sup_left (mem_abSubmodule.mpr ⟨h, hh, rfl⟩))
    (fun u hu ↦ by rw [hN] at hu; exact Submodule.mem_sup_right hu)) ?_
  intro w hw; obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Submodule.mem_sup.mp hw
  obtain ⟨h, hhH, hh⟩ := mem_abSubmodule.mp hv₁
  obtain ⟨u, hu⟩ := FreeGroup.abPiHom_surjective n (Multiplicative.ofAdd v₂)
  have huN : u ∈ Group.verbalSubgroup (FreeGroup (Fin n)) (abExpWords m) := by
    rw [hN, Subgroup.mem_comap, hu]; exact hv₂
  have hker : h⁻¹ * w * u⁻¹ ∈ (FreeGroup.abPiHom n).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, hh, hu]
    apply Multiplicative.toAdd.injective
    have hw' : Multiplicative.toAdd (FreeGroup.abPiHom n w) = v₁ + v₂ := by simpa using hv12.symm
    change -v₁ + Multiplicative.toAdd (FreeGroup.abPiHom n w) + -v₂ = 0; rw [hw']; abel
  have hkerN : h⁻¹ * w * u⁻¹ ∈ Group.verbalSubgroup (FreeGroup (Fin n)) (abExpWords m) := by
    rw [hN, Subgroup.mem_comap, MonoidHom.mem_ker.mp hker]; exact Subgroup.one_mem _
  rw [show w = h * ((h⁻¹ * w * u⁻¹) * u) by group]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hhH)
    (Subgroup.mem_sup_right (Subgroup.mul_mem _ hkerN huN))

private lemma normal_sup_abExpWords {n m : ℕ} (H : Subgroup (FreeGroup (Fin n))) :
    (H ⊔ Group.verbalSubgroup (FreeGroup (Fin n)) (abExpWords m)).Normal := by
  rw [sup_abExpWords_eq_comap H]; exact Subgroup.Normal.comap inferInstance (FreeGroup.abPiHom n)

private noncomputable def quotientAbExpEquiv {n m : ℕ} (H : Subgroup (FreeGroup (Fin n)))
    [(H ⊔ Group.verbalSubgroup (FreeGroup (Fin n)) (abExpWords m)).Normal] :
    (FreeGroup (Fin n) ⧸ (H ⊔ Group.verbalSubgroup (FreeGroup (Fin n)) (abExpWords m))) ≃*
      Multiplicative ((Fin n → ℤ) ⧸
        (abSubmodule H ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup) := by
  let M := abSubmodule H ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))
  let q : FreeGroup (Fin n) →* Multiplicative ((Fin n → ℤ) ⧸ M.toAddSubgroup) :=
    (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' M.toAddSubgroup)).comp
      (FreeGroup.abPiHom n)
  have hq_ker : q.ker = H ⊔ Group.verbalSubgroup (FreeGroup (Fin n)) (abExpWords m) := by
    rw [sup_abExpWords_eq_comap H]; ext w
    change QuotientAddGroup.mk (Multiplicative.toAdd (FreeGroup.abPiHom n w)) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]; rfl
  exact (QuotientGroup.quotientMulEquivOfEq hq_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective q
      ((QuotientAddGroup.mk'_surjective M.toAddSubgroup).comp (FreeGroup.abPiHom_surjective n)))

private lemma finiteIndex_sup_abExpWords {n m : ℕ} (hm : 0 < m)
    (H : Subgroup (FreeGroup (Fin n))) :
    (H ⊔ Group.verbalSubgroup (FreeGroup (Fin n)) (abExpWords m)).FiniteIndex := by
  have hM₀_snf : ((m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).snfChain = List.replicate n m := by
    rw [Submodule.snfChain_eq_iff]
    refine ⟨fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; exact hm,
      List.isChain_replicate_of_rel n (dvd_refl m), by simp, 1, ?_⟩
    simp only [Units.val_one, Matrix.mulVecLin_one, Submodule.map_id]
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨v, -, rfl⟩
      change (m : ℤ) • v ∈ _
      rw [show (m : ℤ) • v = ∑ i : Fin n, v i • ((m : ℤ) • Pi.single i (1 : ℤ)) by
        ext j; simp [Finset.sum_apply, Pi.single_apply, mul_comm]]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨i.1, by simp⟩, by simp⟩
    · rintro _ ⟨i, rfl⟩
      have hlen : (List.replicate n m).length ≤ n := by simp
      refine ⟨Pi.single (Fin.castLE hlen i) (1 : ℤ), Submodule.mem_top, ?_⟩
      change (m : ℤ) • (Pi.single (Fin.castLE hlen i) (1 : ℤ) : Fin n → ℤ) = _; simp
  have _ : ((m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup.FiniteIndex :=
    (Submodule.finiteIndex_iff_snfChain_length_eq _).mpr (by rw [hM₀_snf, List.length_replicate])
  have _ : (abSubmodule H ⊔ (m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_of_le
      (H := ((m : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).toAddSubgroup)
      (fun _ hx ↦ Submodule.mem_sup_right hx)
  have _ := normal_sup_abExpWords (m := m) H
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  exact Finite.of_equiv _ (quotientAbExpEquiv H).symm.toEquiv

/-- **Lemma `lem:abelian-invariant` (`main.tex:827-861`)**: if finitely generated subgroups
`H, L ≤ F_n` are measure equivalent, their abelianized images in `ℤ^n` have the same Smith
invariant factors and lie in the same `GL_n(ℤ)`-orbit. -/
theorem snfChain_map_abPiHom_eq_of_areMeasureEquivalent {n : ℕ}
    {H L : Subgroup (FreeGroup (Fin n))} (hH : H.FG) (hL : L.FG)
    {α : H ≃* L} (hα : AreMeasureEquivalent α) :
    (abSubmodule H).snfChain = (abSubmodule L).snfChain ∧
      ∃ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
        (abSubmodule H).map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = abSubmodule L := by
  obtain ⟨Θ, hΘ⟩ := (areMeasureEquivalent_iff_exists_continuousMulEquiv_completion hH hL α).mp hα
  have hΘHL := completionClosure_map_aut_of_hΘ α Θ hΘ
  have hsnf : (abSubmodule H).snfChain = (abSubmodule L).snfChain := by
    apply Submodule.snfChain_eq_of_forall_quotient_smul_addEquiv; intro m hm
    let V := abExpWords m; let N := Group.verbalSubgroup (FreeGroup (Fin n)) V
    let SH := H ⊔ N; let SL := L ⊔ N
    have hSHn : SH.Normal := normal_sup_abExpWords H
    have hSLn : SL.Normal := normal_sup_abExpWords L
    have hSHfi : SH.FiniteIndex := finiteIndex_sup_abExpWords hm H
    have hSLfi : SL.FiniteIndex := finiteIndex_sup_abExpWords hm L
    have hNfi : N.FiniteIndex := by simpa [bot_sup_eq] using finiteIndex_sup_abExpWords hm ⊥
    have hNopen : IsOpen ((completionClosure N).toSubgroup : Set (Comp (FreeGroup (Fin n)))) :=
      isOpen_completionClosure_of_finiteIndex N hNfi
    have hsup_cl (K : Subgroup (FreeGroup (Fin n))) :
        (completionClosure (K ⊔ N)).toSubgroup =
          (completionClosure K).toSubgroup ⊔ (completionClosure N).toSubgroup := by
      rw [completionClosure_toSubgroup, completionClosure_toSubgroup, completionClosure_toSubgroup]
      refine le_antisymm ?_ (sup_le
        (Subgroup.topologicalClosure_mono (Subgroup.map_mono le_sup_left))
        (Subgroup.topologicalClosure_mono (Subgroup.map_mono le_sup_right)))
      refine Subgroup.topologicalClosure_minimal _ ?_
        (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right
          (by simpa [completionClosure_toSubgroup] using hNopen)))
      rw [Subgroup.map_sup]
      exact sup_le ((Subgroup.le_topologicalClosure _).trans le_sup_left)
        ((Subgroup.le_topologicalClosure _).trans le_sup_right)
    have hΘS : (completionClosure SH).toSubgroup.map Θ.toMulEquiv.toMonoidHom =
        (completionClosure SL).toSubgroup := by
      rw [hsup_cl H, hsup_cl L, Subgroup.map_sup, hΘHL,
        completionClosure_verbalSubgroup_map_aut V Θ]
    have _ : (completionClosure SH).toSubgroup.Normal :=
      completionClosure_normal_of_normal SH hSHfi
    have _ : (completionClosure SL).toSubgroup.Normal :=
      completionClosure_normal_of_normal SL hSLfi
    have ⟨e1⟩ := quotient_completion_equiv SH hSHfi; have ⟨e2⟩ := quotient_completion_equiv SL hSLfi
    let eComp : (Comp (FreeGroup (Fin n)) ⧸ (completionClosure SH).toSubgroup) ≃*
        (Comp (FreeGroup (Fin n)) ⧸ (completionClosure SL).toSubgroup) :=
      QuotientGroup.congr (completionClosure SH).toSubgroup (completionClosure SL).toSubgroup
        Θ.toMulEquiv hΘS
    exact ⟨MulEquiv.toAdditive (((quotientAbExpEquiv H).symm.trans e1).trans
      (eComp.trans (e2.symm.trans (quotientAbExpEquiv L))))⟩
  exact ⟨hsnf, Submodule.exists_glInt_map_eq_of_snfChain_eq hsnf⟩

/-- **Proposition `prop:invariants` (i) (`main.tex:866`)**: measure-equivalent finitely generated
subgroups have equal rank. -/
theorem rank_eq_of_areMeasureEquivalent {G : Type*} [Group G] {H L : Subgroup G}
    [Group.FG H] [Group.FG L] {α : H ≃* L} (_hα : AreMeasureEquivalent α) :
    Group.rank H = Group.rank L := Group.rank_congr α

/-- **Proposition `prop:invariants` (ii) (`main.tex:867-868`)**: in a finitely generated LERF
group, measure-equivalent finitely generated subgroups simultaneously have finite index and have
the same index. -/
theorem finiteIndex_iff_and_index_eq_of_areMeasureEquivalent {F : Type u} [Group F] [Group.FG F]
    [Group.IsLERF F] {H L : Subgroup F} (hH : H.FG) (hL : L.FG)
    {α : H ≃* L} (hα : AreMeasureEquivalent α) :
    (H.FiniteIndex ↔ L.FiniteIndex) ∧ H.index = L.index := by
  obtain ⟨Θ, hΘ⟩ := (areMeasureEquivalent_iff_exists_continuousMulEquiv_completion hH hL α).mp hα
  have hΘHL := completionClosure_map_aut_of_hΘ α Θ hΘ
  have hfi_iff_open : ∀ {K : Subgroup F}, K.IsSeparable →
      (K.FiniteIndex ↔ IsOpen ((completionClosure K).toSubgroup : Set (Comp F))) := by
    intro K hKsep; constructor
    · intro hfi; exact isOpen_completionClosure_of_finiteIndex K hfi
    · intro hopen
      let U : OpenSubgroup (Comp F) := ⟨(completionClosure K).toSubgroup, hopen⟩
      have _ : U.toSubgroup.FiniteIndex := OpenSubgroup.finiteIndex_toSubgroup U
      have hcomap : U.toSubgroup.comap (etaH F) = K := by
        change (completionClosure K).toSubgroup.comap (etaH F) = K
        rw [completionClosure_toSubgroup]
        exact (Subgroup.isSeparable_iff_comap_topologicalClosure_eq K).mp hKsep
      have hfinQ : Finite (F ⧸ K) := by
        let q : F ⧸ K → Comp F ⧸ U.toSubgroup :=
          Quotient.map' (etaH F) fun a b hab ↦ by
            rw [QuotientGroup.leftRel_apply] at hab ⊢
            rw [← map_inv (etaH F), ← map_mul (etaH F)]
            rw [← hcomap] at hab
            exact hab
        have hqinj : Function.Injective q := by
          intro x y hxy
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
          rw [QuotientGroup.eq]
          have hmem : (etaH F a)⁻¹ * etaH F b ∈ U.toSubgroup := QuotientGroup.eq.mp hxy
          rw [← map_inv (etaH F), ← map_mul (etaH F)] at hmem
          exact hcomap ▸ hmem
        have _ : Finite (Comp F ⧸ U.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
        exact Finite.of_injective q hqinj
      exact Subgroup.finiteIndex_of_finite_quotient
  have hopen_iff : IsOpen ((completionClosure H).toSubgroup : Set (Comp F)) ↔
      IsOpen ((completionClosure L).toSubgroup : Set (Comp F)) := by
    have hset : Θ.toHomeomorph '' ((completionClosure H).toSubgroup : Set (Comp F)) =
        ((completionClosure L).toSubgroup : Set (Comp F)) := by rw [← hΘHL]; rfl
    rw [← hset, Homeomorph.isOpen_image]
  have hfi_iff : H.FiniteIndex ↔ L.FiniteIndex :=
    (hfi_iff_open hH.isSeparable).trans (hopen_iff.trans (hfi_iff_open hL.isSeparable).symm)
  refine ⟨hfi_iff, ?_⟩
  by_cases hfiH : H.FiniteIndex
  · have hfiL : L.FiniteIndex := hfi_iff.mp hfiH
    have hHidx : H.index = (completionClosure H).toSubgroup.index :=
      index_completionClosure_eq H hfiH
    have hLidx : L.index = (completionClosure L).toSubgroup.index :=
      index_completionClosure_eq L hfiL
    rw [hHidx, hLidx, ← hΘHL]; exact (Subgroup.index_map_equiv _ Θ.toMulEquiv).symm
  · have h0 : ∀ {K : Subgroup F}, ¬ K.FiniteIndex → K.index = 0 := fun hn ↦
      Subgroup.index_eq_zero_iff_infinite.mpr
        (not_finite_iff_infinite.mp fun h ↦ hn (Subgroup.finiteIndex_iff_finite_quotient.mpr h))
    rw [h0 hfiH, h0 (fun h ↦ hfiH (hfi_iff.mpr h))]

/-- **Proposition `prop:invariants` (iii) (`main.tex:869`, using `[PP]`)**: measure-equivalent
finitely generated subgroups of a finitely generated free group are simultaneously free factors. -/
theorem isFreeFactorIn_iff_of_areMeasureEquivalent {F : Type u} [Group F] [IsFreeGroup F]
    [Group.FG F] {H L : Subgroup F} (hH : H.FG) (hL : L.FG)
    {α : H ≃* L} (hα : AreMeasureEquivalent α) :
    Group.IsFreeFactor _ H ↔ Group.IsFreeFactor _ L := by
  rw [← hasUniformSubgroupMeasure_iff_isFreeFactorIn hH,
    ← hasUniformSubgroupMeasure_iff_isFreeFactorIn hL]
  simp only [PaperLib.Subgroup.hasUniformSubgroupMeasure_iff]
  have hmeq := (PaperLib.Subgroup.sameSubgroupMeasures_iff α).mp hα
  have hmeq' := (PaperLib.Subgroup.sameSubgroupMeasures_iff α.symm).mp hα.symm
  exact ⟨fun hunif K _ _ h₁ h₂ ↦ by rw [hmeq K h₁, hmeq K h₂]; exact hunif K _ _,
    fun hunif K _ _ h₁ h₂ ↦ by rw [hmeq' K h₁, hmeq' K h₂]; exact hunif K _ _⟩

private lemma natCard_continuousMonoidHom_completion_zmod2 {G : Type u} [Group G] [IsFreeGroup G]
    [Group.FG G] :
    @Nat.card (@ContinuousMonoidHom (Comp G) (ULift.{u} (Multiplicative (ZMod 2))) _ _ _ ⊥) =
      2 ^ Group.rank G := by
  let _ : TopologicalSpace (ULift.{u} (Multiplicative (ZMod 2))) := ⊥
  have _ : DiscreteTopology (ULift.{u} (Multiplicative (ZMod 2))) := ⟨rfl⟩
  have _ : IsTopologicalGroup (ULift.{u} (Multiplicative (ZMod 2))) := ⟨⟩
  let Z2 : ProfiniteGrp.{u} := ProfiniteGrp.of (ULift.{u} (Multiplicative (ZMod 2)))
  have e1 : (Comp G →ₜ* ULift.{u} (Multiplicative (ZMod 2))) ≃
      (G →* ULift.{u} (Multiplicative (ZMod 2))) :=
    { toFun := fun φ ↦ φ.toMonoidHom.comp (etaH G)
      invFun := fun f ↦ (ProfiniteGrp.ProfiniteCompletion.lift (P := Z2) (GrpCat.ofHom f)).hom
      left_inv := fun φ ↦ congrArg ProfiniteGrp.Hom.hom <|
        ProfiniteGrp.ProfiniteCompletion.lift_unique
          (ProfiniteGrp.ProfiniteCompletion.lift (P := Z2)
            (GrpCat.ofHom (φ.toMonoidHom.comp (etaH G))))
          (ProfiniteGrp.ofHom φ)
          (by rw [ProfiniteGrp.ProfiniteCompletion.lift_eta]; rfl)
      right_inv := fun f ↦ MonoidHom.ext fun g ↦
        congrArg (fun m : GrpCat.of G ⟶ ↧Z2 ↦ m g)
          (ProfiniteGrp.ProfiniteCompletion.lift_eta (P := Z2) (GrpCat.ofHom f)) }
  obtain ⟨eG⟩ := IsFreeGroup.nonempty_mulEquiv_of_rank_eq
    (G := G) (H := FreeGroup (Fin (Group.rank G))) (by rw [FreeGroup.rank_eq_card, Nat.card_fin])
  have e2 : (G →* ULift.{u} (Multiplicative (ZMod 2))) ≃
      (Fin (Group.rank G) → ULift.{u} (Multiplicative (ZMod 2))) :=
    { toFun := fun f i ↦ f (eG.symm (FreeGroup.of i))
      invFun := fun v ↦ (FreeGroup.lift v).comp eG.toMonoidHom
      left_inv := fun f ↦ MonoidHom.ext fun g ↦ by
        have h1 : FreeGroup.lift (fun i ↦ f (eG.symm (FreeGroup.of i))) =
            f.comp eG.symm.toMonoidHom := FreeGroup.ext_hom _ _ fun i ↦ by simp
        change FreeGroup.lift (fun i ↦ f (eG.symm (FreeGroup.of i))) (eG g) = f g
        rw [h1]; simp
      right_inv := fun v ↦ funext fun i ↦ by simp }
  rw [Nat.card_congr (e1.trans e2), Nat.card_fun, Nat.card_fin, Nat.card_ulift,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private lemma completionClosure_algClosure_map_le
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {H L : Subgroup F} (hH : H.FG) (hHbot : H ≠ ⊥) (Θ : Comp F ≃ₜ* Comp F)
    (hΘHL : (completionClosure H).toSubgroup.map Θ.toMulEquiv.toMonoidHom =
      (completionClosure L).toSubgroup) :
    (completionClosure (algClosure H)).toSubgroup.map Θ.toMulEquiv.toMonoidHom ≤
      (completionClosure (algClosure L)).toSubgroup := by
  let L' : ClosedSubgroup (Comp F) :=
    ⟨(completionClosure (algClosure L)).toSubgroup.comap Θ.symm.symm.toMulEquiv.toMonoidHom,
      (completionClosure (algClosure L)).isClosed'.preimage Θ.symm.symm.continuous⟩
  have hL'ff : IsFreeProfiniteFactor L' :=
    (isFreeProfiniteFactor_completionClosure_algClosure L).of_continuousMulEquiv Θ.symm
  have hHL' : (completionClosure H).toSubgroup ≤ L'.toSubgroup := fun x hx ↦ by
    change Θ x ∈ (completionClosure (algClosure L)).toSubgroup
    have hmem : Θ x ∈ (completionClosure L).toSubgroup := hΘHL ▸ ⟨x, hx, rfl⟩
    rw [completionClosure_toSubgroup] at hmem ⊢
    exact Subgroup.topologicalClosure_mono (Subgroup.map_mono (Subgroup.le_algebraicClosure L)) hmem
  rintro _ ⟨x, hx, rfl⟩
  exact completionClosure_algClosure_le_of_isFreeProfiniteFactor hJSZ hH hHbot hL'ff hHL' hx

/-- **Proposition `prop:invariants` (iv) (`main.tex:870-871`)**: assuming `hJSZ`, measure-equivalent
finitely generated subgroups of a finitely generated free group have algebraic closures of equal
rank, hence in the same `Aut(F)`-orbit. -/
theorem rank_algClosure_eq_and_exists_mulAut_of_areMeasureEquivalent
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {H L : Subgroup F} (hH : H.FG) (hL : L.FG)
    {α : H ≃* L} (hα : AreMeasureEquivalent α) :
    have _ : Group.FG (algClosure H) := (algClosure_isFreeFactorIn H).group_fg
    have _ : Group.FG (algClosure L) := (algClosure_isFreeFactorIn L).group_fg
    Group.rank (algClosure H) = Group.rank (algClosure L) ∧
      ∃ β : MulAut F, (algClosure H).map β.toMonoidHom = algClosure L := by
  by_cases hHbot : H = ⊥
  · subst hHbot
    have hLbot : L = ⊥ := (Subgroup.eq_bot_iff_forall L).mpr fun y hy ↦ by
      have h2 := congrArg α (Subsingleton.elim (α.symm ⟨y, hy⟩) 1)
      rw [α.apply_symm_apply, map_one] at h2; exact congrArg Subtype.val h2
    subst hLbot; exact ⟨rfl, MulEquiv.refl F, Subgroup.map_id _⟩
  · have hLbot : L ≠ ⊥ := fun hLb ↦ hHbot <| (Subgroup.eq_bot_iff_forall H).mpr fun x hx ↦ by
      have h1 : α ⟨x, hx⟩ = 1 := by
        have _ : Subsingleton L := hLb ▸ inferInstance; exact Subsingleton.elim _ _
      have h2 := congrArg α.symm h1
      rw [α.symm_apply_apply, map_one] at h2; exact congrArg Subtype.val h2
    obtain ⟨Θ, hΘ⟩ := (areMeasureEquivalent_iff_exists_continuousMulEquiv_completion hH hL α).mp hα
    have hΘHL := completionClosure_map_aut_of_hΘ α Θ hΘ
    have hΘLH : (completionClosure L).toSubgroup.map Θ.symm.toMulEquiv.toMonoidHom =
        (completionClosure H).toSubgroup := by rw [← hΘHL]; exact map_symm_cancel Θ.toMulEquiv _
    have hle1 := completionClosure_algClosure_map_le hJSZ hH hHbot Θ hΘHL
    have hle2 := completionClosure_algClosure_map_le hJSZ hL hLbot Θ.symm hΘLH
    have hΘacl : (completionClosure (algClosure H)).toSubgroup.map Θ.toMulEquiv.toMonoidHom =
        (completionClosure (algClosure L)).toSubgroup :=
      le_antisymm hle1 fun y hy ↦ ⟨Θ.symm y, hle2 ⟨y, hy, rfl⟩, Θ.apply_symm_apply y⟩
    have hmem1 : ∀ x : ↥((algClosure H).map (etaH F)).topologicalClosure,
        Θ x.1 ∈ ((algClosure L).map (etaH F)).topologicalClosure := fun x ↦ by
      have hy' : Θ x.1 ∈ (completionClosure (algClosure L)).toSubgroup :=
        hΘacl ▸ ⟨x.1, (completionClosure_toSubgroup (algClosure H)).symm ▸ x.2, rfl⟩
      rwa [completionClosure_toSubgroup] at hy'
    have hmem2 : ∀ y : ↥((algClosure L).map (etaH F)).topologicalClosure,
        Θ.symm y.1 ∈ ((algClosure H).map (etaH F)).topologicalClosure := fun y ↦ by
      have hx' : Θ.symm y.1 ∈ (completionClosure (algClosure H)).toSubgroup :=
        hle2 ⟨y.1, (completionClosure_toSubgroup (algClosure L)).symm ▸ y.2, rfl⟩
      rwa [completionClosure_toSubgroup] at hx'
    let eCl : ↥((algClosure H).map (etaH F)).topologicalClosure ≃ₜ*
        ↥((algClosure L).map (etaH F)).topologicalClosure :=
      { toFun := fun x ↦ ⟨Θ x.1, hmem1 x⟩
        invFun := fun y ↦ ⟨Θ.symm y.1, hmem2 y⟩
        left_inv := fun x ↦ Subtype.ext (Θ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (Θ.apply_symm_apply y.1)
        map_mul' := fun x y ↦ Subtype.ext (map_mul Θ x.1 y.1)
        continuous_toFun := (Θ.continuous.comp continuous_subtype_val).subtype_mk hmem1
        continuous_invFun := (Θ.symm.continuous.comp continuous_subtype_val).subtype_mk hmem2 }
    have hAHff := algClosure_isFreeFactorIn H; have hALff := algClosure_isFreeFactorIn L
    have _ : Group.FG (algClosure H) := hAHff.group_fg
    have _ : Group.FG (algClosure L) := hALff.group_fg
    have _ : IsFreeGroup (algClosure H) := hAHff.isFreeGroup
    have _ : IsFreeGroup (algClosure L) := hALff.isFreeGroup
    let eComp : Comp (algClosure H) ≃ₜ* Comp (algClosure L) :=
      ((algClosure H).completionContinuousMulEquivTopologicalClosure hAHff.fg).trans
        (eCl.trans ((algClosure L).completionContinuousMulEquivTopologicalClosure hALff.fg).symm)
    have hcard : 2 ^ Group.rank (algClosure H) = 2 ^ Group.rank (algClosure L) := by
      let _ : TopologicalSpace (ULift.{u} (Multiplicative (ZMod 2))) := ⊥
      rw [← natCard_continuousMonoidHom_completion_zmod2 (G := algClosure H),
        ← natCard_continuousMonoidHom_completion_zmod2 (G := algClosure L)]
      exact Nat.card_congr
        { toFun := fun φ ↦ φ.comp ⟨eComp.symm.toMulEquiv.toMonoidHom, eComp.symm.continuous⟩
          invFun := fun ψ ↦ ψ.comp ⟨eComp.toMulEquiv.toMonoidHom, eComp.continuous⟩
          left_inv := fun φ ↦ ContinuousMonoidHom.ext fun x ↦ congrArg φ (eComp.symm_apply_apply x)
          right_inv := fun ψ ↦
            ContinuousMonoidHom.ext fun x ↦ congrArg ψ (eComp.apply_symm_apply x) }
    have hrank := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard
    exact ⟨hrank, IsFreeGroup.exists_mulAut_map_eq_of_isFreeFactor hAHff hALff hrank⟩

/-- **Proposition `prop:invariants` (`main.tex:863-911`, bundled)**: all five measure-equivalence
invariants for finitely generated subgroups `H, L ≤ F_n`. -/
theorem prop_invariants
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{0})
    {n : ℕ} {H L : Subgroup (FreeGroup (Fin n))} (hH : H.FG) (hL : L.FG)
    {α : H ≃* L} (hα : AreMeasureEquivalent α) :
    have _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
    have _ : Group.FG L := (Group.fg_iff_subgroup_fg L).mpr hL
    have _ : Group.FG (algClosure H) := (algClosure_isFreeFactorIn H).group_fg
    have _ : Group.FG (algClosure L) := (algClosure_isFreeFactorIn L).group_fg
    Group.rank H = Group.rank L ∧
    ((H.FiniteIndex ↔ L.FiniteIndex) ∧ H.index = L.index) ∧
    (Group.IsFreeFactor _ H ↔ Group.IsFreeFactor _ L) ∧
    (Group.rank (algClosure H) = Group.rank (algClosure L) ∧
      ∃ β : MulAut (FreeGroup (Fin n)), (algClosure H).map β.toMonoidHom = algClosure L) ∧
    ((abSubmodule H).snfChain = (abSubmodule L).snfChain ∧
      ∃ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
        (abSubmodule H).map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = abSubmodule L) :=
  have _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
  have _ : Group.FG L := (Group.fg_iff_subgroup_fg L).mpr hL
  ⟨rank_eq_of_areMeasureEquivalent hα,
   finiteIndex_iff_and_index_eq_of_areMeasureEquivalent hH hL hα,
   isFreeFactorIn_iff_of_areMeasureEquivalent hH hL hα,
   rank_algClosure_eq_and_exists_mulAut_of_areMeasureEquivalent hJSZ hH hL hα,
   snfChain_map_abPiHom_eq_of_areMeasureEquivalent hH hL hα⟩

/-- **Unlabelled Corollary (`main.tex:914-928`, setwise)**: every free factor of a finitely
generated free group is setwise profinitely rigid (uses `[PP]`, does not require `hJSZ`). -/
theorem isSetwiseProfinitelyRigid_of_isFreeFactorIn {F : Type u} [Group F] [IsFreeGroup F]
    [Group.FG F] {H : Subgroup F} (hH : Group.IsFreeFactor _ H) :
    IsSetwiseProfinitelyRigid H := by
  rw [isSetwiseProfinitelyRigid_iff]; rintro L hL ⟨α, hα⟩
  have hLff := (isFreeFactorIn_iff_of_areMeasureEquivalent hH.fg hL hα).mp hH
  have _ : Group.FG H := hH.group_fg; have _ : Group.FG L := hLff.group_fg
  exact IsFreeGroup.exists_mulAut_map_eq_of_isFreeFactor hH hLff
    (rank_eq_of_areMeasureEquivalent hα)

/-- **Unlabelled Corollary (`main.tex:914-928`, marked)**: every free factor of a finitely
generated free group is profinitely rigid (uses `[PP]`, does not require `hJSZ`). -/
theorem isProfinitelyRigid_of_isFreeFactorIn {F : Type u} [Group F] [IsFreeGroup F]
    [Group.FG F] {H : Subgroup F} (hH : Group.IsFreeFactor _ H) :
    IsProfinitelyRigid H :=
  (isProfinitelyRigid_iff_setwise_of_isFreeFactorIn hH).mpr
    (isSetwiseProfinitelyRigid_of_isFreeFactorIn hH)

/-! ### 3. Example `ex:invariants` (`main.tex:929-943`) -/

private lemma rank_ge_two_of_noncomm {G : Type*} [Group G] [IsFreeGroup G] [Group.FG G]
    {a b : G} (hab : a * b ≠ b * a) : 2 ≤ Group.rank G := by
  by_contra hlt
  obtain ⟨e⟩ := IsFreeGroup.nonempty_mulEquiv_of_rank_eq
    (G := G) (H := FreeGroup (Fin (Group.rank G))) (by rw [FreeGroup.rank_eq_card, Nat.card_fin])
  have hcomm : ∀ x y : FreeGroup (Fin (Group.rank G)), x * y = y * x := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : Group.rank G ≤ 1) with h0 | h1
    · rw [h0]; intro x y
      have h1' : ∀ z : FreeGroup (Fin 0), z = 1 := fun z ↦ by
        induction z using FreeGroup.induction_on with
        | one => rfl | of i => exact Fin.elim0 i | inv_of i _ => exact Fin.elim0 i
        | mul _ _ hu hv => rw [hu, hv, mul_one]
      rw [h1' x, h1' y]
    · rw [h1]; intro x y
      have hpow : ∀ z : FreeGroup (Fin 1), ∃ k : ℤ, z = FreeGroup.of (0 : Fin 1) ^ k := fun z ↦ by
        induction z using FreeGroup.induction_on with
        | one => exact ⟨0, by simp⟩
        | of i => exact ⟨1, by fin_cases i; simp⟩
        | inv_of i _ => exact ⟨-1, by fin_cases i; simp⟩
        | mul _ _ hu hv =>
          obtain ⟨k₁, rfl⟩ := hu; obtain ⟨k₂, rfl⟩ := hv; exact ⟨k₁ + k₂, by rw [zpow_add]⟩
      obtain ⟨k₁, rfl⟩ := hpow x; obtain ⟨k₂, rfl⟩ := hpow y
      rw [← zpow_add, ← zpow_add, add_comm]
  exact hab (e.injective (by rw [map_mul, map_mul]; exact hcomm (e a) (e b)))

private lemma abSubmodule_closure_pair_pow (a b : ℕ) :
    abSubmodule (Subgroup.closure
      ({FreeGroup.of (0 : Fin 2) ^ a, FreeGroup.of (1 : Fin 2) ^ b} : Set (FreeGroup (Fin 2)))) =
      Submodule.span ℤ ({(a : ℤ) • Pi.single (0 : Fin 2) 1,
        (b : ℤ) • Pi.single (1 : Fin 2) 1} : Set (Fin 2 → ℤ)) := by
  let v₀ : Fin 2 → ℤ := (a : ℤ) • Pi.single (0 : Fin 2) 1
  let v₁ : Fin 2 → ℤ := (b : ℤ) • Pi.single (1 : Fin 2) 1
  have hab0 : FreeGroup.abPiHom 2 (FreeGroup.of (0 : Fin 2) ^ a) = Multiplicative.ofAdd v₀ := by
    rw [map_pow, FreeGroup.abPiHom_of, ← ofAdd_nsmul, ← natCast_zsmul]
  have hab1 : FreeGroup.abPiHom 2 (FreeGroup.of (1 : Fin 2) ^ b) = Multiplicative.ofAdd v₁ := by
    rw [map_pow, FreeGroup.abPiHom_of, ← ofAdd_nsmul, ← natCast_zsmul]
  have hmap : (Subgroup.closure ({FreeGroup.of (0 : Fin 2) ^ a,
      FreeGroup.of (1 : Fin 2) ^ b} : Set (FreeGroup (Fin 2)))).map (FreeGroup.abPiHom 2) =
      Subgroup.closure ({Multiplicative.ofAdd v₀, Multiplicative.ofAdd v₁} :
        Set (Multiplicative (Fin 2 → ℤ))) := by
    rw [MonoidHom.map_closure, Set.image_pair, hab0, hab1]
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [mem_abSubmodule, hmap] at hv
    have hle : Subgroup.closure ({Multiplicative.ofAdd v₀, Multiplicative.ofAdd v₁} :
        Set (Multiplicative (Fin 2 → ℤ))) ≤
        (Submodule.span ℤ ({v₀, v₁} : Set (Fin 2 → ℤ))).toAddSubgroup.toSubgroup := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · change v₀ ∈ Submodule.span ℤ ({v₀, v₁} : Set (Fin 2 → ℤ))
        exact Submodule.subset_span (Set.mem_insert v₀ _)
      · change v₁ ∈ Submodule.span ℤ ({v₀, v₁} : Set (Fin 2 → ℤ))
        exact Submodule.subset_span (Set.mem_insert_of_mem v₀ (Set.mem_singleton v₁))
    exact hle hv
  · rintro _ (rfl | rfl)
    · change v₀ ∈ abSubmodule _; rw [mem_abSubmodule, hmap]; exact Subgroup.subset_closure (by simp)
    · change v₁ ∈ abSubmodule _; rw [mem_abSubmodule, hmap]; exact Subgroup.subset_closure (by simp)

private def perm5Cycle : Equiv.Perm (Fin 5) :=
  ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩
private def perm3Cycle : Equiv.Perm (Fin 5) :=
  ⟨![1, 2, 0, 3, 4], ![2, 0, 1, 3, 4], by decide, by decide⟩

private lemma freeGroup_pow_noncomm_witness {a b : ℕ}
    (hne : perm5Cycle ^ a * perm3Cycle ^ b ≠ perm3Cycle ^ b * perm5Cycle ^ a) :
    (FreeGroup.of (0 : Fin 2) ^ a) * (FreeGroup.of (1 : Fin 2) ^ b) ≠
      (FreeGroup.of (1 : Fin 2) ^ b) * (FreeGroup.of (0 : Fin 2) ^ a) := fun heq ↦ by
  have h := congrArg (FreeGroup.lift ![perm5Cycle, perm3Cycle]) heq
  exact hne (by simpa using h)

private lemma example_invariants_common {a b : ℕ}
    (hncF : (FreeGroup.of (0 : Fin 2) ^ a) * (FreeGroup.of (1 : Fin 2) ^ b) ≠
      (FreeGroup.of (1 : Fin 2) ^ b) * (FreeGroup.of (0 : Fin 2) ^ a))
    (hne_top : Subgroup.closure
      ({FreeGroup.of (0 : Fin 2) ^ a, FreeGroup.of (1 : Fin 2) ^ b} : Set (FreeGroup (Fin 2))) ≠
        ⊤) :
    let K := Subgroup.closure
      ({FreeGroup.of (0 : Fin 2) ^ a, FreeGroup.of (1 : Fin 2) ^ b} : Set (FreeGroup (Fin 2)))
    have _ : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr
      ((Subgroup.fg_iff _).mpr ⟨_, rfl, (Set.finite_singleton _).insert _⟩)
    K.FG ∧ Group.rank K = 2 ∧ ¬ K.FiniteIndex ∧ ¬ Group.IsFreeFactor _ K ∧ algClosure K = ⊤ := by
  let K := Subgroup.closure
    ({FreeGroup.of (0 : Fin 2) ^ a, FreeGroup.of (1 : Fin 2) ^ b} : Set (FreeGroup (Fin 2)))
  have hfg : K.FG := (Subgroup.fg_iff _).mpr ⟨_, rfl, (Set.finite_singleton _).insert _⟩
  have _ : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr hfg
  let g₀ : K := ⟨FreeGroup.of 0 ^ a, Subgroup.subset_closure (Set.mem_insert _ _)⟩
  let g₁ : K := ⟨FreeGroup.of 1 ^ b, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩
  let f : FreeGroup (Fin 2) →* K := FreeGroup.lift ![g₀, g₁]
  have hle2 : Group.rank K ≤ 2 := by
    have hsurj : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
      have hle : K ≤ f.range.map K.subtype := by
        rw [Subgroup.closure_le]; rintro _ (rfl | rfl)
        · exact ⟨g₀, ⟨FreeGroup.of 0, by simp [f]⟩, rfl⟩
        · exact ⟨g₁, ⟨FreeGroup.of 1, by simp [f]⟩, rfl⟩
      obtain ⟨z, ⟨w, rfl⟩, hzx⟩ := hle hx; exact ⟨w, Subtype.ext hzx⟩
    have hr := Group.rank_le_of_surjective f hsurj
    rwa [FreeGroup.rank_eq_card, Nat.card_fin] at hr
  have hrank : Group.rank K = 2 :=
    le_antisymm hle2 (rank_ge_two_of_noncomm (a := g₀) (b :=
      g₁) fun h ↦ hncF (congrArg Subtype.val h))
  have hnfi : ¬ K.FiniteIndex := fun hfi ↦ by
    have _ : K.FiniteIndex := hfi
    have hr := FreeGroup.rank_subgroup_of_finiteIndex K
    rw [hrank, Nat.card_fin] at hr
    have hidx : K.index = 1 := by omega
    exact hne_top (Subgroup.index_eq_one.mp hidx)
  have hnff : ¬ Group.IsFreeFactor _ K := fun hff ↦
    hne_top (IsFreeGroup.eq_top_of_isFreeFactor_of_rank_eq hff
      (by rw [hrank, FreeGroup.rank_eq_card, Nat.card_fin]))
  have hacl : algClosure K = ⊤ := by
    have hff := algClosure_isFreeFactorIn K
    have _ : Group.FG (algClosure K) := hff.group_fg
    have _ : IsFreeGroup (algClosure K) := hff.isFreeGroup
    have hleA : Group.rank (algClosure K) ≤ 2 := by
      simpa [FreeGroup.rank_eq_card] using IsFreeGroup.rank_le_of_isFreeFactor hff
    have hgeA : 2 ≤ Group.rank (algClosure K) := rank_ge_two_of_noncomm
      (a := ⟨g₀.1, Subgroup.le_algebraicClosure K g₀.2⟩)
      (b := ⟨g₁.1, Subgroup.le_algebraicClosure K g₁.2⟩) (fun h ↦ hncF (congrArg Subtype.val h))
    exact IsFreeGroup.eq_top_of_isFreeFactor_of_rank_eq hff
      (by rw [FreeGroup.rank_eq_card, Nat.card_fin]; omega)
  exact ⟨hfg, hrank, hnfi, hnff, hacl⟩

private lemma snfChain_span_diag_two (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hdvd : d₁ ∣ d₂) :
    (Submodule.span ℤ ({(d₁ : ℤ) • Pi.single (0 : Fin 2) 1,
      (d₂ : ℤ) • Pi.single (1 : Fin 2) 1} : Set (Fin 2 → ℤ))).snfChain = [d₁, d₂] := by
  rw [Submodule.snfChain_eq_iff]
  refine ⟨by simp [hd₁, hd₂], by simp [hdvd], by simp, 1, ?_⟩
  simp only [Units.val_one, Matrix.mulVecLin_one, Submodule.map_id]
  congr 1; ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]; constructor
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by simp⟩, rfl⟩
    · exact ⟨⟨1, by simp⟩, rfl⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩; have hi2 : i < 2 := by simpa using hi
    interval_cases i
    · left; rfl
    · right; rfl

/-- **Example `ex:invariants` (`main.tex:929-940`, separation)**: `H = ⟨x₁^2, x₂^2⟩` and
`L = ⟨x₁, x₂^4⟩` in `F_2` share invariants (i)--(iv) but have distinct invariant factor chains
`[2, 2]` and `[1, 4]`, hence are not measure equivalent. -/
theorem example_invariants_separation :
    let x₁ := FreeGroup.of (0 : Fin 2)
    let x₂ := FreeGroup.of (1 : Fin 2)
    let H := Subgroup.closure ({x₁ ^ 2, x₂ ^ 2} : Set (FreeGroup (Fin 2)))
    let L := Subgroup.closure ({x₁ ^ 1, x₂ ^ 4} : Set (FreeGroup (Fin 2)))
    have _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr
      ((Subgroup.fg_iff _).mpr ⟨_, rfl, (Set.finite_singleton _).insert _⟩)
    have _ : Group.FG L := (Group.fg_iff_subgroup_fg L).mpr
      ((Subgroup.fg_iff _).mpr ⟨_, rfl, (Set.finite_singleton _).insert _⟩)
    Group.rank H = 2 ∧ Group.rank L = 2 ∧
    ¬ H.FiniteIndex ∧ ¬ L.FiniteIndex ∧
    ¬ Group.IsFreeFactor _ H ∧ ¬ Group.IsFreeFactor _ L ∧
    algClosure H = ⊤ ∧ algClosure L = ⊤ ∧
    (abSubmodule H).snfChain = [2, 2] ∧ (abSubmodule L).snfChain = [1, 4] ∧
    ¬ ∃ α : H ≃* L, AreMeasureEquivalent α := by
  let x₁ := FreeGroup.of (0 : Fin 2); let x₂ := FreeGroup.of (1 : Fin 2)
  let H := Subgroup.closure ({x₁ ^ 2, x₂ ^ 2} : Set (FreeGroup (Fin 2)))
  let L := Subgroup.closure ({x₁ ^ 1, x₂ ^ 4} : Set (FreeGroup (Fin 2)))
  have hHne : H ≠ ⊤ := fun htop ↦ by
    have hmem : Pi.single (0 : Fin 2) (1 : ℤ) ∈ abSubmodule H :=
      mem_abSubmodule.mpr ⟨x₁, htop ▸ trivial, FreeGroup.abPiHom_of 2 0⟩
    rw [abSubmodule_closure_pair_pow 2 2, Submodule.mem_span_pair] at hmem
    obtain ⟨c₁, c₂, hc⟩ := hmem; have h0 := congrFun hc 0; simp at h0; omega
  have hLne : L ≠ ⊤ := fun htop ↦ by
    have hmem : Pi.single (1 : Fin 2) (1 : ℤ) ∈ abSubmodule L :=
      mem_abSubmodule.mpr ⟨x₂, htop ▸ trivial, FreeGroup.abPiHom_of 2 1⟩
    rw [abSubmodule_closure_pair_pow 1 4, Submodule.mem_span_pair] at hmem
    obtain ⟨c₁, c₂, hc⟩ := hmem; have h1 := congrFun hc 1; simp at h1; omega
  obtain ⟨hHfg, hHrk, hHnfi, hHnff, hHacl⟩ := example_invariants_common
    (freeGroup_pow_noncomm_witness (a := 2) (b := 2) (by decide)) hHne
  obtain ⟨hLfg, hLrk, hLnfi, hLnff, hLacl⟩ := example_invariants_common
    (freeGroup_pow_noncomm_witness (a := 1) (b := 4) (by decide)) hLne
  have hHsnf : (abSubmodule H).snfChain = [2, 2] :=
    (abSubmodule_closure_pair_pow 2 2) ▸
      snfChain_span_diag_two 2 2 (by decide) (by decide) (by decide)
  have hLsnf : (abSubmodule L).snfChain = [1, 4] :=
    (abSubmodule_closure_pair_pow 1 4) ▸
      snfChain_span_diag_two 1 4 (by decide) (by decide) (by decide)
  refine ⟨hHrk, hLrk, hHnfi, hLnfi, hHnff, hLnff, hHacl, hLacl, hHsnf, hLsnf, ?_⟩
  rintro ⟨α, hα⟩
  have hsnf := (snfChain_map_abPiHom_eq_of_areMeasureEquivalent hHfg hLfg hα).1
  rw [hHsnf, hLsnf] at hsnf; exact absurd hsnf (by decide)

/-- **Example `ex:invariants` (`main.tex:940-943`, Chinese remainder theorem)**:
`H' = ⟨x₁^2, x₂^3⟩` and `L' = ⟨x₁^6, x₂⟩` in `F_2` both have invariant factor chain `[1, 6]`. -/
theorem example_invariants_crt :
    let x₁ := FreeGroup.of (0 : Fin 2)
    let x₂ := FreeGroup.of (1 : Fin 2)
    let H' := Subgroup.closure ({x₁ ^ 2, x₂ ^ 3} : Set (FreeGroup (Fin 2)))
    let L' := Subgroup.closure ({x₁ ^ 6, x₂ ^ 1} : Set (FreeGroup (Fin 2)))
    (abSubmodule H').snfChain = [1, 6] ∧ (abSubmodule L').snfChain = [1, 6] := by
  let x₁ := FreeGroup.of (0 : Fin 2); let x₂ := FreeGroup.of (1 : Fin 2)
  let H' := Subgroup.closure ({x₁ ^ 2, x₂ ^ 3} : Set (FreeGroup (Fin 2)))
  let L' := Subgroup.closure ({x₁ ^ 6, x₂ ^ 1} : Set (FreeGroup (Fin 2)))
  have hTsnf : (Submodule.span ℤ ({(1 : ℤ) • Pi.single (0 : Fin 2) 1,
      (6 : ℤ) • Pi.single (1 : Fin 2) 1} : Set (Fin 2 → ℤ))).snfChain = [1, 6] := by
    simpa using snfChain_span_diag_two 1 6 (by decide) (by decide) (by decide)
  let γ₁ : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
    ⟨![![-1, 1], ![3, -2]], ![![2, 1], ![3, 1]], by decide, by decide⟩
  let γ₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
    ⟨![![0, 1], ![1, 0]], ![![0, 1], ![1, 0]], by decide, by decide⟩
  have hH'map : (abSubmodule H').map (γ₁ : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin =
      Submodule.span ℤ ({(1 : ℤ) • Pi.single (0 : Fin 2) 1,
        (6 : ℤ) • Pi.single (1 : Fin 2) 1} : Set (Fin 2 → ℤ)) := by
    rw [abSubmodule_closure_pair_pow 2 3, Submodule.map_span, Set.image_pair]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ (rfl | rfl)
      · exact Submodule.mem_span_pair.mpr ⟨-2, 1, by ext i; fin_cases i <;> decide⟩
      · exact Submodule.mem_span_pair.mpr ⟨3, -1, by ext i; fin_cases i <;> decide⟩
    · rintro _ (rfl | rfl)
      · exact Submodule.mem_span_pair.mpr ⟨1, 1, by ext i; fin_cases i <;> decide⟩
      · exact Submodule.mem_span_pair.mpr ⟨3, 2, by ext i; fin_cases i <;> decide⟩
  have hL'map : (abSubmodule L').map (γ₂ : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin =
      Submodule.span ℤ ({(1 : ℤ) • Pi.single (0 : Fin 2) 1,
        (6 : ℤ) • Pi.single (1 : Fin 2) 1} : Set (Fin 2 → ℤ)) := by
    rw [abSubmodule_closure_pair_pow 6 1, Submodule.map_span, Set.image_pair]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ (rfl | rfl)
      · exact Submodule.mem_span_pair.mpr ⟨0, 1, by ext i; fin_cases i <;> decide⟩
      · exact Submodule.mem_span_pair.mpr ⟨1, 0, by ext i; fin_cases i <;> decide⟩
    · rintro _ (rfl | rfl)
      · exact Submodule.mem_span_pair.mpr ⟨0, 1, by ext i; fin_cases i <;> decide⟩
      · exact Submodule.mem_span_pair.mpr ⟨1, 0, by ext i; fin_cases i <;> decide⟩
  exact ⟨by rw [← Submodule.snfChain_map_glInt (abSubmodule H') γ₁, hH'map, hTsnf],
    by rw [← Submodule.snfChain_map_glInt (abSubmodule L') γ₂, hL'map, hTsnf]⟩

/-! ### 4. Universality and Reduction to the Algebraic Closure (`thm:universal`, `prop:reduce`) -/

private lemma areMeasureEquivalent_map_mulEquiv_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {H₁ H₂ : Subgroup G₁} (α : H₁ ≃* H₂) :
    AreMeasureEquivalent (((equivMapAut e H₁).symm.trans α).trans (equivMapAut e H₂)) ↔
      AreMeasureEquivalent α := by
  simp only [PaperLib.Subgroup.sameSubgroupMeasures_iff]; refine forall₃_congr fun K _ _ ↦ ?_
  have hcard : ∀ (S : Subgroup G₁) (h : S →* K),
      Nat.card { f : G₂ →* K // f.comp (S.map e.toMonoidHom).subtype =
        h.comp (equivMapAut e S).symm.toMonoidHom } =
      Nat.card { f : G₁ →* K // f.comp S.subtype = h } := fun S h ↦
    Nat.card_congr
      { toFun := fun f ↦ ⟨f.1.comp e.toMonoidHom, MonoidHom.ext fun x ↦ by
          have hx := DFunLike.congr_fun f.2 (equivMapAut e S x)
          simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
            MulEquiv.symm_apply_apply] at hx
          exact hx⟩
        invFun := fun f ↦ ⟨f.1.comp e.symm.toMonoidHom, MonoidHom.ext fun ⟨y, x, hx, hxy⟩ ↦ by
          have hx' := DFunLike.congr_fun f.2 ⟨x, hx⟩
          have hsym : (equivMapAut e S).symm ⟨y, x, hx, hxy⟩ = ⟨x, hx⟩ :=
            (equivMapAut e S).injective
              ((equivMapAut e S).apply_symm_apply _ |>.trans (Subtype.ext hxy.symm))
          change f.1 (e.symm y) = h ((equivMapAut e S).symm ⟨y, x, hx, hxy⟩)
          rw [show e.symm y = x by rw [← hxy]; exact e.symm_apply_apply x, hsym]; exact hx'⟩
        left_inv := fun f ↦ Subtype.ext (by ext x; simp)
        right_inv := fun f ↦ Subtype.ext (by ext x; simp) }
  have hcomp (h₂ : H₂ →* K) :
      (h₂.comp (equivMapAut e H₂).symm.toMonoidHom).comp
        (((equivMapAut e H₁).symm.trans α).trans (equivMapAut e H₂)).toMonoidHom =
      (h₂.comp α.toMonoidHom).comp (equivMapAut e H₁).symm.toMonoidHom :=
    MonoidHom.ext fun x ↦ by
      change h₂ ((equivMapAut e H₂).symm ((equivMapAut e H₂) (α ((equivMapAut e H₁).symm x)))) = _
      rw [(equivMapAut e H₂).symm_apply_apply]; rfl
  constructor
  · intro h h₂; have hc := h (h₂.comp (equivMapAut e H₂).symm.toMonoidHom)
    rwa [hcomp h₂, hcard H₂ h₂, hcard H₁ (h₂.comp α.toMonoidHom)] at hc
  · intro h h₂'
    let h₂ : H₂ →* K := h₂'.comp (equivMapAut e H₂).toMonoidHom
    have hh₂ : h₂' = h₂.comp (equivMapAut e H₂).symm.toMonoidHom := MonoidHom.ext fun x ↦ by
      change h₂' x = h₂' ((equivMapAut e H₂) ((equivMapAut e H₂).symm x))
      rw [(equivMapAut e H₂).apply_symm_apply]
    rw [hh₂, hcomp h₂, hcard H₂ h₂, hcard H₁ (h₂.comp α.toMonoidHom)]; exact h h₂

private lemma isProfinitelyRigid_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {H : Subgroup G₁} (hrig : IsProfinitelyRigid (H.map e.toMonoidHom)) :
    IsProfinitelyRigid H := by
  rw [isProfinitelyRigid_iff] at hrig ⊢; intro L hL α hα
  let α' := ((equivMapAut e H).symm.trans α).trans (equivMapAut e L)
  obtain ⟨φ, hφmap, hφpt⟩ := hrig (L.map e.toMonoidHom) (fg_map e.toMonoidHom hL) α'
    ((areMeasureEquivalent_map_mulEquiv_iff e α).mpr hα)
  refine ⟨(e.trans φ).trans e.symm,
    by rw [map_trans_toMonoidHom, map_trans_toMonoidHom, hφmap, map_symm_cancel], fun h ↦ ?_⟩
  have h1 : φ (e h.1) = e (α h).1 := (hφpt (equivMapAut e H h)).trans <| by
    change (equivMapAut e L (α ((equivMapAut e H).symm (equivMapAut e H h))) : G₂) = e (α h).1
    rw [(equivMapAut e H).symm_apply_apply]; rfl
  change e.symm (φ (e h.1)) = (α h).1; rw [h1, e.symm_apply_apply]

private lemma isProfinitelyRigid_map_mulEquiv_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₁) :
    IsProfinitelyRigid (H.map e.toMonoidHom) ↔ IsProfinitelyRigid H :=
  ⟨isProfinitelyRigid_of_mulEquiv e, fun h ↦
    isProfinitelyRigid_of_mulEquiv e.symm (by rwa [map_symm_cancel])⟩

private lemma isSetwiseProfinitelyRigid_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {H : Subgroup G₁} (hrig : IsSetwiseProfinitelyRigid (H.map e.toMonoidHom)) :
    IsSetwiseProfinitelyRigid H := by
  rw [isSetwiseProfinitelyRigid_iff] at hrig ⊢; rintro L hL ⟨α, hα⟩
  obtain ⟨φ, hφmap⟩ := hrig (L.map e.toMonoidHom) (fg_map e.toMonoidHom hL)
    ⟨_, (areMeasureEquivalent_map_mulEquiv_iff e α).mpr hα⟩
  exact ⟨(e.trans φ).trans e.symm,
    by rw [map_trans_toMonoidHom, map_trans_toMonoidHom, hφmap, map_symm_cancel]⟩

private lemma isSetwiseProfinitelyRigid_map_mulEquiv_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₁) :
    IsSetwiseProfinitelyRigid (H.map e.toMonoidHom) ↔ IsSetwiseProfinitelyRigid H :=
  ⟨isSetwiseProfinitelyRigid_of_mulEquiv e, fun h ↦
    isSetwiseProfinitelyRigid_of_mulEquiv e.symm (by rwa [map_symm_cancel])⟩

private lemma isFreeGroup_coprod {F P : Type u} [Group F] [Group P]
    [IsFreeGroup F] [IsFreeGroup P] : IsFreeGroup (Monoid.Coprod F P) := by
  let eF := IsFreeGroup.toFreeGroup F; let eP := IsFreeGroup.toFreeGroup P
  let toC : FreeGroup (IsFreeGroup.Generators F ⊕ IsFreeGroup.Generators P) →* Monoid.Coprod F P :=
    FreeGroup.lift (Sum.elim (fun a ↦ Monoid.Coprod.inl (eF.symm (FreeGroup.of a)))
      (fun b ↦ Monoid.Coprod.inr (eP.symm (FreeGroup.of b))))
  let fromC : Monoid.Coprod F P →*
      FreeGroup (IsFreeGroup.Generators F ⊕ IsFreeGroup.Generators P) :=
    Monoid.Coprod.lift ((FreeGroup.map Sum.inl).comp eF.toMonoidHom)
      ((FreeGroup.map Sum.inr).comp eP.toMonoidHom)
  have h1 : fromC.comp toC = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun s ↦ by cases s <;> simp [toC, fromC]
  have h2 : toC.comp fromC = MonoidHom.id _ := Monoid.Coprod.hom_ext
    (MonoidHom.ext fun x ↦ by
      have hfg : toC.comp (FreeGroup.map Sum.inl) = Monoid.Coprod.inl.comp eF.symm.toMonoidHom :=
        FreeGroup.ext_hom _ _ fun a ↦ by simp [toC]
      change (toC.comp (FreeGroup.map Sum.inl)) (eF x) = Monoid.Coprod.inl x; rw [hfg]; simp)
    (MonoidHom.ext fun y ↦ by
      have hfg : toC.comp (FreeGroup.map Sum.inr) = Monoid.Coprod.inr.comp eP.symm.toMonoidHom :=
        FreeGroup.ext_hom _ _ fun b ↦ by simp [toC]
      change (toC.comp (FreeGroup.map Sum.inr)) (eP y) = Monoid.Coprod.inr y; rw [hfg]; simp)
  exact IsFreeGroup.ofMulEquiv ⟨⟨toC, fromC, DFunLike.congr_fun h1, DFunLike.congr_fun h2⟩,
    toC.map_mul'⟩

private lemma subgroupOf_fg_of_fg {G : Type*} [Group G] {A K : Subgroup G}
    (hK : K.FG) (hKA : K ≤ A) : (K.subgroupOf A).FG := by
  have _ : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr hK
  exact (Group.fg_iff_subgroup_fg (K.subgroupOf A)).mp
    (Group.fg_of_surjective (f := (Subgroup.subgroupOfEquivOfLe hKA).symm.toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hKA).symm.surjective)

private lemma exists_aut_align_algClosure
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {H L : Subgroup F} (hH : H.FG) (hL : L.FG)
    {α : H ≃* L} (hα : AreMeasureEquivalent α) :
    ∃ (β : MulAut F) (L' : Subgroup F) (α' : H ≃* L'),
      L' = L.map β.symm.toMonoidHom ∧ L'.FG ∧ L' ≤ algClosure H ∧
      algClosure L' = algClosure H ∧ AreMeasureEquivalent α' ∧
      ∀ h : H, (α' h : F) = β.symm (α h).1 := by
  obtain ⟨_, β, hβ⟩ := rank_algClosure_eq_and_exists_mulAut_of_areMeasureEquivalent hJSZ hH hL hα
  let L' := L.map β.symm.toMonoidHom
  have hL'acl : algClosure L' = algClosure H := by
    have h1 := Subgroup.algebraicClosure_map_mulEquiv β.symm L
    change algClosure L' = (algClosure L).map β.symm.toMonoidHom at h1
    rw [h1, ← hβ, map_symm_cancel]
  exact ⟨β, L', α.trans (equivMapAut β.symm L), rfl, fg_map β.symm.toMonoidHom hL,
    hL'acl ▸ Subgroup.le_algebraicClosure L', hL'acl,
    areMeasureEquivalent_comp hα (areMeasureEquivalent_restrict_mulAut β.symm L), fun _ ↦ rfl⟩

/-- **Proposition `prop:reduce` (i) (`main.tex:1020-1022`)**: assuming `hJSZ`, a finitely generated
subgroup `H ≤ F` is (setwise) profinitely rigid in `F` iff it is (setwise) profinitely rigid in
its algebraic closure `acl_F(H)`. -/
theorem prop_reduce_i
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {H : Subgroup F} (hH : H.FG) :
    (IsProfinitelyRigid H ↔ IsProfinitelyRigid (H.subgroupOf (algClosure H))) ∧
    (IsSetwiseProfinitelyRigid H ↔ IsSetwiseProfinitelyRigid (H.subgroupOf (algClosure H))) := by
  let A := algClosure H; have hAff : Group.IsFreeFactor _ A := algClosure_isFreeFactorIn H
  obtain ⟨C, hAC⟩ := (Group.isFreeFactor_iff (H := A)).mp hAff
  have hHA : H ≤ A := Subgroup.le_algebraicClosure H
  have _ : Group.FG A := hAff.group_fg; have _ : IsFreeGroup A := hAff.isFreeGroup
  have hdown : ∀ (L₀ : Subgroup A) (hL₀ : L₀.FG) (α₀ : H.subgroupOf A ≃* L₀),
      AreMeasureEquivalent α₀ →
      ∃ (L : Subgroup F) (hLA : L ≤ A), L.FG ∧ L.subgroupOf A = L₀ ∧
        ∃ α : H ≃* L, AreMeasureEquivalent α ∧
          ∀ k : H, (α k : F) = (α₀ ((Subgroup.subgroupOfEquivOfLe hHA).symm k) : A).1 := by
    intro L₀ hL₀ α₀ hα₀; let L := L₀.map A.subtype
    have hLA : L ≤ A := Subgroup.map_subtype_le L₀
    have hLsub : L.subgroupOf A = L₀ :=
      Subgroup.comap_map_eq_self_of_injective A.subtype_injective L₀
    let α : H ≃* L := ((Subgroup.subgroupOfEquivOfLe hHA).symm.trans α₀).trans
      ((MulEquiv.subgroupCongr hLsub.symm).trans (Subgroup.subgroupOfEquivOfLe hLA))
    have hα : AreMeasureEquivalent α := by
      rw [areMeasureEquivalent_of_isInternal_iff hAC hHA hLA α]
      have heq : (((Subgroup.subgroupOfEquivOfLe hHA).trans α).trans
          (Subgroup.subgroupOfEquivOfLe hLA).symm) =
            α₀.trans (MulEquiv.subgroupCongr hLsub.symm) := by
        ext k; simp [α]
      rw [heq, areMeasureEquivalent_trans_subgroupCongr]; exact hα₀
    exact ⟨L, hLA, fg_map A.subtype hL₀, hLsub, α, hα, fun k ↦ by simp [α]⟩
  have hstabA : ∀ (φ : MulAut F) (L : Subgroup F), L ≤ A → H.map φ.toMonoidHom = L →
      A.map φ.toMonoidHom = A := fun φ L hLA hHL ↦ by
    have hsub : A.map φ.toMonoidHom ≤ A := by
      have h1 := Subgroup.algebraicClosure_map_mulEquiv φ H
      change algClosure (H.map φ.toMonoidHom) = A.map φ.toMonoidHom at h1
      rw [← h1, hHL]; exact Subgroup.algebraicClosure_le_of_isFreeFactor hAff hLA
    have hff1 : Group.IsFreeFactor _ (A.map φ.toMonoidHom) := hAff.map_mulEquiv φ
    have hffA : Group.IsFreeFactor _ ((A.map φ.toMonoidHom).subgroupOf A) :=
      IsFreeGroup.isFreeFactor_of_le_isFreeFactor hff1 hsub
    have _ : Group.FG (A.map φ.toMonoidHom) := hff1.group_fg
    have _ : Group.FG ((A.map φ.toMonoidHom).subgroupOf A) := hffA.group_fg
    have hr : Group.rank ((A.map φ.toMonoidHom).subgroupOf A) = Group.rank A :=
      (Group.rank_congr (Subgroup.subgroupOfEquivOfLe hsub)).trans
        (Group.rank_congr (equivMapAut φ A).symm)
    exact le_antisymm hsub fun a ha ↦
      (IsFreeGroup.eq_top_of_isFreeFactor_of_rank_eq hffA hr ▸ trivial :
        (⟨a, ha⟩ : A) ∈ (A.map φ.toMonoidHom).subgroupOf A)
  have hmap_res : ∀ (φ : MulAut F) (L : Subgroup F) (L₀ : Subgroup A),
      L.subgroupOf A = L₀ → H.map φ.toMonoidHom = L → (hφA : A.map φ.toMonoidHom = A) →
      (H.subgroupOf A).map (stabRestrictHom A ⟨φ, mem_stabAut.mpr hφA⟩).toMonoidHom = L₀ := by
    intro φ L L₀ hLsub hφL hφA; ext a; constructor
    · rintro ⟨x, hx, rfl⟩; rw [← hLsub]
      change ((stabRestrictHom A ⟨φ, mem_stabAut.mpr hφA⟩ x : A) : F) ∈ L
      rw [coe_stabRestrictHom_apply, ← hφL]; exact ⟨x.1, hx, rfl⟩
    · intro ha; have haL : a.1 ∈ L := by rw [← hLsub] at ha; exact ha
      rw [← hφL] at haL; obtain ⟨k, hk, hka⟩ := haL
      exact ⟨⟨k, hHA hk⟩, hk, Subtype.ext
        ((coe_stabRestrictHom_apply A ⟨φ, mem_stabAut.mpr hφA⟩ ⟨k, hHA hk⟩).trans hka)⟩
  have hmap_ext : ∀ (φ₀ : MulAut A) (φ₁ : MulAut F) (L' : Subgroup F) (hL'A : L' ≤ A),
      (∀ a : A, φ₁ a = φ₀ a) → (H.subgroupOf A).map φ₀.toMonoidHom = L'.subgroupOf A →
      H.map φ₁.toMonoidHom = L' := by
    intro φ₀ φ₁ L' hL'A hφ₁ hφ₀map; ext x; constructor
    · rintro ⟨y, hy, rfl⟩; change φ₁ y ∈ L'; rw [hφ₁ ⟨y, hHA hy⟩]
      exact (hφ₀map ▸ ⟨⟨y, hHA hy⟩, hy, rfl⟩ : φ₀ ⟨y, hHA hy⟩ ∈ L'.subgroupOf A)
    · intro hx
      have hx' : (⟨x, hL'A hx⟩ : A) ∈ (H.subgroupOf A).map φ₀.toMonoidHom := by
        rw [hφ₀map]; exact hx
      obtain ⟨⟨y, hyA⟩, hyH, hyx⟩ := hx'
      refine ⟨y, hyH, ?_⟩; change φ₁ y = x; rw [hφ₁ ⟨y, hyA⟩]; exact congrArg Subtype.val hyx
  constructor
  · rw [isProfinitelyRigid_iff, isProfinitelyRigid_iff]; constructor
    · intro hrig L₀ hL₀ α₀ hα₀
      obtain ⟨L, hLA, hLfg, hLsub, α, hα, hαpt⟩ := hdown L₀ hL₀ α₀ hα₀
      obtain ⟨φ, hφL, hφpt⟩ := hrig L hLfg α hα; have hφA := hstabA φ L hLA hφL
      refine ⟨stabRestrictHom A ⟨φ, mem_stabAut.mpr hφA⟩, hmap_res φ L L₀ hLsub hφL hφA, fun k ↦ ?_⟩
      apply Subtype.ext
      rw [coe_stabRestrictHom_apply A ⟨φ, mem_stabAut.mpr hφA⟩ k.1, hφpt ⟨k.1.1, k.2⟩,
        hαpt ⟨k.1.1, k.2⟩]; rfl
    · intro hrig L hL α hα
      obtain ⟨β, L', α₁, hL'eq, hL'fg, hL'A, -, hα₁, hα₁pt⟩ :=
        exists_aut_align_algClosure hJSZ hH hL hα
      let α' := ((Subgroup.subgroupOfEquivOfLe hHA).trans α₁).trans
        (Subgroup.subgroupOfEquivOfLe hL'A).symm
      obtain ⟨φ₀, hφ₀map, hφ₀pt⟩ := hrig (L'.subgroupOf A) (subgroupOf_fg_of_fg hL'fg hL'A) α'
        ((areMeasureEquivalent_of_isInternal_iff hAC hHA hL'A α₁).mp hα₁)
      obtain ⟨φ₁, hφ₁⟩ := hAff.exists_mulAut_restrict_eq φ₀
      refine ⟨φ₁.trans β, by
        rw [map_trans_toMonoidHom, hmap_ext φ₀ φ₁ L' hL'A hφ₁ hφ₀map, hL'eq,
          map_symm_cancel_left], fun k ↦ ?_⟩
      change β (φ₁ k.1) = (α k).1; rw [hφ₁ ⟨k.1, hHA k.2⟩]
      have h1 := congrArg Subtype.val (hφ₀pt ((Subgroup.subgroupOfEquivOfLe hHA).symm k))
      change (φ₀ ⟨k.1, hHA k.2⟩ : A).1 = (α₁ k).1 at h1
      rw [h1, hα₁pt k, β.apply_symm_apply]
  · rw [isSetwiseProfinitelyRigid_iff, isSetwiseProfinitelyRigid_iff]; constructor
    · intro hrig L₀ hL₀ ⟨α₀, hα₀⟩
      obtain ⟨L, hLA, hLfg, hLsub, α, hα, -⟩ := hdown L₀ hL₀ α₀ hα₀
      obtain ⟨φ, hφL⟩ := hrig L hLfg ⟨α, hα⟩; have hφA := hstabA φ L hLA hφL
      exact ⟨stabRestrictHom A ⟨φ, mem_stabAut.mpr hφA⟩, hmap_res φ L L₀ hLsub hφL hφA⟩
    · intro hrig L hL ⟨α, hα⟩
      obtain ⟨β, L', α₁, hL'eq, hL'fg, hL'A, -, hα₁, -⟩ :=
        exists_aut_align_algClosure hJSZ hH hL hα
      obtain ⟨φ₀, hφ₀map⟩ := hrig (L'.subgroupOf A) (subgroupOf_fg_of_fg hL'fg hL'A)
        ⟨_, (areMeasureEquivalent_of_isInternal_iff hAC hHA hL'A α₁).mp hα₁⟩
      obtain ⟨φ₁, hφ₁⟩ := hAff.exists_mulAut_restrict_eq φ₀
      exact ⟨φ₁.trans β, by
        rw [map_trans_toMonoidHom, hmap_ext φ₀ φ₁ L' hL'A hφ₁ hφ₀map, hL'eq, map_symm_cancel_left]⟩

private lemma rigidity_coprod_inl_iff_aux
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F P : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    [Group P] [IsFreeGroup P] [Group.FG P] {K : Subgroup F} (hK : K.FG) :
    (IsProfinitelyRigid K ↔
      IsProfinitelyRigid (K.map (Monoid.Coprod.inl : F →* Monoid.Coprod F P))) ∧
    (IsSetwiseProfinitelyRigid K ↔
      IsSetwiseProfinitelyRigid (K.map (Monoid.Coprod.inl : F →* Monoid.Coprod F P))) := by
  have _ : IsFreeGroup (Monoid.Coprod F P) := isFreeGroup_coprod
  have _ : Group.FG (Monoid.Coprod F P) := Group.fg_iff_monoid_fg.mpr inferInstance
  let inl : F →* Monoid.Coprod F P := Monoid.Coprod.inl
  let K' : Subgroup (Monoid.Coprod F P) := K.map inl
  have hinl_ff : Group.IsFreeFactor _ inl.range := (Group.isFreeFactor_iff (H := inl.range)).mpr
    ⟨(Monoid.Coprod.inr : P →* Monoid.Coprod F P).range, Monoid.Coprod.bijective_inl_inr_range⟩
  have hK'le : K' ≤ inl.range := Subgroup.map_le_range inl K
  have hacl_le : algClosure K' ≤ inl.range :=
    Subgroup.algebraicClosure_le_of_isFreeFactor hinl_ff hK'le
  let eF : F ≃* inl.range := MulEquiv.ofBijective inl.rangeRestrict
    ⟨fun a b h ↦ Monoid.Coprod.inl_injective (congrArg Subtype.val h), inl.rangeRestrict_surjective⟩
  have hK_map : K.map eF.toMonoidHom = K'.subgroupOf inl.range := by
    ext ⟨x, hx⟩; constructor
    · rintro ⟨a, ha, hax⟩; exact ⟨a, ha, congrArg Subtype.val hax⟩
    · rintro ⟨a, ha, hax⟩; exact ⟨a, ha, Subtype.ext hax⟩
  have hacl_map : (algClosure K).map eF.toMonoidHom = (algClosure K').subgroupOf inl.range := by
    have h1 := Subgroup.algebraicClosure_map_mulEquiv eF K
    change algClosure (K.map eF.toMonoidHom) = (algClosure K).map eF.toMonoidHom at h1
    rw [← h1, hK_map, algClosure_subgroupOf_eq hK'le hinl_ff]
  let eAcl : algClosure K ≃* algClosure K' :=
    ((equivMapAut eF (algClosure K)).trans (MulEquiv.subgroupCongr hacl_map)).trans
      (Subgroup.subgroupOfEquivOfLe hacl_le)
  have hK_eAcl : (K.subgroupOf (algClosure K)).map eAcl.toMonoidHom =
      K'.subgroupOf (algClosure K') := by
    ext ⟨y, hy⟩; constructor
    · rintro ⟨⟨x, hxA⟩, hxK, hxy⟩; exact ⟨x, hxK, congrArg Subtype.val hxy⟩
    · rintro ⟨x, hxK, hxy⟩; exact ⟨⟨x, Subgroup.le_algebraicClosure K hxK⟩, hxK, Subtype.ext hxy⟩
  have h1 := prop_reduce_i hJSZ hK; have h2 := prop_reduce_i hJSZ (fg_map inl hK)
  exact ⟨by rw [h1.1, h2.1, ← hK_eAcl, isProfinitelyRigid_map_mulEquiv_iff],
    by rw [h1.2, h2.2, ← hK_eAcl, isSetwiseProfinitelyRigid_map_mulEquiv_iff]⟩

/-- **Theorem `thm:universal` (i) (`main.tex:300-305, 953-1008`)**: assuming `hJSZ`, marked
profinite rigidity of `K ≤ F` is equivalent to marked profinite rigidity of `K` in `F ∗ P`. -/
theorem isProfinitelyRigid_coprod_inl_iff
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F P : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    [Group P] [IsFreeGroup P] [Group.FG P] {K : Subgroup F} (hK : K.FG) :
    IsProfinitelyRigid K ↔
      IsProfinitelyRigid (K.map (Monoid.Coprod.inl : F →* Monoid.Coprod F P)) :=
  (rigidity_coprod_inl_iff_aux hJSZ hK).1

/-- **Theorem `thm:universal` (ii) (`main.tex:300-308, 953-1008`)**: assuming `hJSZ`, setwise
profinite rigidity of `K ≤ F` is equivalent to setwise profinite rigidity of `K` in `F ∗ P`. -/
theorem isSetwiseProfinitelyRigid_coprod_inl_iff
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F P : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    [Group P] [IsFreeGroup P] [Group.FG P] {K : Subgroup F} (hK : K.FG) :
    IsSetwiseProfinitelyRigid K ↔
      IsSetwiseProfinitelyRigid (K.map (Monoid.Coprod.inl : F →* Monoid.Coprod F P)) :=
  (rigidity_coprod_inl_iff_aux hJSZ hK).2

/-- **Theorem `thm:universal` (consequence, marked, `main.tex:309-311`)**: assuming `hJSZ`,
marked profinite rigidity coincides with universal marked profinite rigidity. -/
theorem isProfinitelyRigid_iff_isUniversallyProfinitelyRigid
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F] {K : Subgroup F} (hK : K.FG) :
    IsProfinitelyRigid K ↔ IsUniversallyProfinitelyRigid K := by
  rw [isUniversallyProfinitelyRigid_iff]
  exact ⟨fun h P _ _ _ ↦ (isProfinitelyRigid_coprod_inl_iff hJSZ hK).mp h,
    fun h ↦ (isProfinitelyRigid_coprod_inl_iff
      (P := FreeGroup (ULift.{u} (Fin 0))) hJSZ hK).mpr (h (FreeGroup (ULift.{u} (Fin 0))))⟩

/-- **Theorem `thm:universal` (consequence, setwise, `main.tex:309-311`)**: assuming `hJSZ`,
setwise profinite rigidity coincides with universal setwise profinite rigidity. -/
theorem isSetwiseProfinitelyRigid_iff_isUniversallySetwiseProfinitelyRigid
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F] {K : Subgroup F} (hK : K.FG) :
    IsSetwiseProfinitelyRigid K ↔ IsUniversallySetwiseProfinitelyRigid K := by
  rw [isUniversallySetwiseProfinitelyRigid_iff]
  exact ⟨fun h P _ _ _ ↦ (isSetwiseProfinitelyRigid_coprod_inl_iff hJSZ hK).mp h,
    fun h ↦ (isSetwiseProfinitelyRigid_coprod_inl_iff
      (P := FreeGroup (ULift.{u} (Fin 0))) hJSZ hK).mpr (h (FreeGroup (ULift.{u} (Fin 0))))⟩

/-- **Proposition `prop:reduce` (ii) (`main.tex:1023-1025, 1040-1048`)**: assuming `hJSZ`, in
testing marked or setwise profinite rigidity of `H ≤ F`, one may restrict comparison subgroups `L`
to satisfy `L ≤ acl_F(H)` and `acl_F(L) = acl_F(H)`. -/
theorem prop_reduce_ii
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F] {H : Subgroup F} (hH : H.FG) :
    (IsProfinitelyRigid H ↔
      ∀ L : Subgroup F, L.FG → L ≤ algClosure H → algClosure L = algClosure H →
        ∀ α : H ≃* L, AreMeasureEquivalent α →
          ∃ φ : MulAut F, H.map φ.toMonoidHom = L ∧ ∀ h : H, (φ h : F) = α h) ∧
    (IsSetwiseProfinitelyRigid H ↔
      ∀ L : Subgroup F, L.FG → L ≤ algClosure H → algClosure L = algClosure H →
        (∃ α : H ≃* L, AreMeasureEquivalent α) →
          ∃ φ : MulAut F, H.map φ.toMonoidHom = L) := by
  simp only [isProfinitelyRigid_iff, isSetwiseProfinitelyRigid_iff]; constructor
  · refine ⟨fun hrig L hL _ _ α hα ↦ hrig L hL α hα, fun hred L hL α hα ↦ ?_⟩
    obtain ⟨β, L', α', hL'eq, hL'fg, hL'le, hL'acl, hα', hα'pt⟩ :=
      exists_aut_align_algClosure hJSZ hH hL hα
    obtain ⟨φ, hφL', hφpt⟩ := hred L' hL'fg hL'le hL'acl α' hα'
    exact ⟨φ.trans β, by rw [map_trans_toMonoidHom, hφL', hL'eq, map_symm_cancel_left], fun h ↦ by
      change β (φ h.1) = (α h).1; rw [hφpt h, hα'pt h, β.apply_symm_apply]⟩
  · refine ⟨fun hrig L hL _ _ hα ↦ hrig L hL hα, fun hred L hL ⟨α, hα⟩ ↦ ?_⟩
    obtain ⟨β, L', α', hL'eq, hL'fg, hL'le, hL'acl, hα', -⟩ :=
      exists_aut_align_algClosure hJSZ hH hL hα
    obtain ⟨φ, hφL'⟩ := hred L' hL'fg hL'le hL'acl ⟨α', hα'⟩
    exact ⟨φ.trans β, by rw [map_trans_toMonoidHom, hφL', hL'eq, map_symm_cancel_left]⟩

/-- **Proposition `prop:reduce` (iii) (`main.tex:1026-1033, 1050-1064`)**: for an internal free
product `F = ∏* A_i` and finitely generated `H_i ≤ A_i`, `F' := ⨆ i, acl_F(H_i)` is a free factor
containing `H := ⨆ i, H_i` with `acl_F(H) = F'`, and assuming `hJSZ`, (setwise) profinite rigidity
of each `H_i` and of `H` holds in `F` iff it holds in `F'`. -/
theorem prop_reduce_iii
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {ι : Type*} [Finite ι] {A H_fac : ι → Subgroup F}
    (hA : IsInternalFreeProdI A) (hHA : ∀ i, H_fac i ≤ A i) (hfg : ∀ i, (H_fac i).FG) :
    let H := ⨆ i, H_fac i
    let F' := ⨆ i, algClosure (H_fac i)
    Group.IsFreeFactor _ F' ∧ H ≤ F' ∧ algClosure H = F' ∧
    (∀ i,
      (IsProfinitelyRigid (H_fac i) ↔ IsProfinitelyRigid ((H_fac i).subgroupOf F')) ∧
      (IsSetwiseProfinitelyRigid (H_fac i) ↔
        IsSetwiseProfinitelyRigid ((H_fac i).subgroupOf F'))) ∧
    (IsProfinitelyRigid H ↔ IsProfinitelyRigid (H.subgroupOf F')) ∧
    (IsSetwiseProfinitelyRigid H ↔ IsSetwiseProfinitelyRigid (H.subgroupOf F')) := by
  let H := ⨆ i, H_fac i; let F' := ⨆ i, algClosure (H_fac i)
  have haclH : algClosure H = F' := algClosure_iSup_of_isInternal hA H_fac hHA
  have hF'ff : Group.IsFreeFactor _ F' := haclH ▸ algClosure_isFreeFactorIn H
  have hHF' : H ≤ F' := iSup_mono fun i ↦ Subgroup.le_algebraicClosure (H_fac i)
  have hHfg : H.FG := by
    cases nonempty_fintype ι
    rw [show H = Finset.univ.sup H_fac from by simp [H, Finset.sup_eq_iSup]]
    exact Finset.sup_induction ((Subgroup.fg_iff _).mpr ⟨∅, by simp, Set.finite_empty⟩)
      (fun _ ha _ hb ↦ ha.sup hb) fun i _ ↦ hfg i
  have _ : Group.FG F' := hF'ff.group_fg; have _ : IsFreeGroup F' := hF'ff.isFreeGroup
  have hHrig := prop_reduce_i hJSZ hHfg
  have hF'eq : H.subgroupOf (algClosure H) =
      (H.subgroupOf F').map (MulEquiv.subgroupCongr haclH.symm).toMonoidHom := by
    ext ⟨x, hx⟩; constructor
    · intro hxH; exact ⟨⟨x, haclH ▸ hx⟩, hxH, rfl⟩
    · rintro ⟨⟨a, ha⟩, haH, hax⟩; have heq : a = x := congrArg Subtype.val hax; exact heq ▸ haH
  refine ⟨hF'ff, hHF', haclH, fun i ↦ ?_, ?_, ?_⟩
  · have hAileF' : algClosure (H_fac i) ≤ F' := le_iSup (fun j ↦ algClosure (H_fac j)) i
    have hHiF' : H_fac i ≤ F' := (Subgroup.le_algebraicClosure (H_fac i)).trans hAileF'
    have h1 := prop_reduce_i hJSZ (hfg i)
    have h2 := prop_reduce_i hJSZ (subgroupOf_fg_of_fg (hfg i) hHiF')
    have hacl_i : algClosure ((H_fac i).subgroupOf F') = (algClosure (H_fac i)).subgroupOf F' :=
      (algClosure_subgroupOf_eq hHiF' hF'ff).symm
    let eAi : algClosure ((H_fac i).subgroupOf F') ≃* algClosure (H_fac i) :=
      (MulEquiv.subgroupCongr hacl_i).trans (Subgroup.subgroupOfEquivOfLe hAileF')
    have hmap_i : (((H_fac i).subgroupOf F').subgroupOf (algClosure ((H_fac i).subgroupOf F'))).map
        eAi.toMonoidHom = (H_fac i).subgroupOf (algClosure (H_fac i)) := by
      ext ⟨x, hx⟩; constructor
      · rintro ⟨⟨⟨y, hyF'⟩, hyA⟩, hyH, hxy⟩
        have heq : y = x := congrArg Subtype.val hxy; exact heq ▸ hyH
      · intro hxH
        have hxA : (⟨x, hHiF' hxH⟩ : F') ∈ algClosure ((H_fac i).subgroupOf F') := by
          rw [hacl_i]; exact hx
        exact ⟨⟨⟨x, hHiF' hxH⟩, hxA⟩, hxH, rfl⟩
    exact ⟨by rw [h1.1, h2.1, ← hmap_i, isProfinitelyRigid_map_mulEquiv_iff],
      by rw [h1.2, h2.2, ← hmap_i, isSetwiseProfinitelyRigid_map_mulEquiv_iff]⟩
  · rw [hHrig.1, hF'eq, isProfinitelyRigid_map_mulEquiv_iff]
  · rw [hHrig.2, hF'eq, isSetwiseProfinitelyRigid_map_mulEquiv_iff]

end Papers.arxiv_2602_12815
