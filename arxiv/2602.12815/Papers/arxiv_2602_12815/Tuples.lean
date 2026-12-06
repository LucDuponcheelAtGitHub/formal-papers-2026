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

public import Papers.arxiv_2602_12815.Defs
import PaperLib.GroupTheory.FreeGroup.HallSeparability
import Mathlib.GroupTheory.Rank

/-!
# Tuples and Induced Distributions

Formalization of the tuple-rigidity theory from `arXiv:2602.12815v2` (*Subgroup measures and
profinite rigidity in free groups*, Shrinit Singh):

- `tfae_tuplesSameMeasure`: the five-way profinite characterization of measure-equivalent tuples
  in a finitely generated group (`thm:tuple-char`), proved under standard Lean axioms.
- `isProfinitelyRigid_of_isTupleProfinitelyRigid`, `isTupleProfinitelyRigid_of_isProfinitelyRigid`,
  and `isProfinitelyRigid_iff_tuple`: equivalence between marked subgroup profinite rigidity and
  tuple profinite rigidity for ordered generating tuples (`thm:tuples`), proved under standard
  Lean axioms.
- `isTupleProfinitelyRigid_of_isFreeFactorIn`: tuple profinite rigidity for any tuple generating
  a free factor of a finitely generated free group (`cor:freefactor-tuple`), via the
  Parzanchevski–Puder uniform-measure characterization of free factors.
- Non-degenerate joint-hypothesis witnesses `witness_tuple_and_subgroup_rigidity` and
  `witness_tuple_and_subgroup_rigidity_standard_axioms`.
-/

public section

universe u v

namespace Papers.arxiv_2602_12815

open CategoryTheory

/-! ### 1. Profinite Characterization of Tuple Measure-Equivalence (`thm:tuple-char`) -/

/-- Five-way equivalence characterizing when two tuples in a finitely generated group induce the
same evaluation measures on all finite groups. -/
theorem tfae_tuplesSameMeasure {Γ : Type u} [Group Γ] [Group.FG Γ] {ι : Type v}
    (T T' : ι → Γ) :
    List.TFAE [
      ∃ Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ) ≃ₜ*
          ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ),
        ∀ i, Θ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) (T i)) =
          ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) (T' i),
      TuplesSameMeasure T T',
      ∀ (G : Type) [Group G] [Finite G] (g : ι → G),
        Group.epiEvalCount T g = Group.epiEvalCount T' g,
      ∀ (G : Type) [Group G] [Finite G],
        imEpiTuple G T = imEpiTuple G T',
      ∀ (G : Type) [Group G] [Finite G],
        ∃ f : MulAut (cofinalQuotient Γ G),
          ∀ i, f (QuotientGroup.mk (T i)) = QuotientGroup.mk (T' i)
    ] := by
  have hbase := Group.tfae_tuple_measureEq.{u, 0, v} T T'
  have h2 : TuplesSameMeasure T T' ↔
      ∀ (G : Type) [Group G] [Finite G] (g : ι → G),
        Group.homEvalCount T g = Group.homEvalCount T' g :=
    tuplesSameMeasure_iff T T'
  have h4 : (∀ (G : Type) [Group G] [Finite G], imEpiTuple G T = imEpiTuple G T') ↔
      ∀ (G : Type) [Group G] [Finite G],
        { g : ι → G | ∃ φ : Γ →* G, Function.Surjective φ ∧ φ ∘ T = g } =
        { g : ι → G | ∃ φ : Γ →* G, Function.Surjective φ ∧ φ ∘ T' = g } := by
    constructor <;> intro h G _ _ <;> ext g
    · simpa only [mem_imEpiTuple, Set.mem_ofPred_eq] using iff_of_eq (congrArg (g ∈ ·) (h G))
    · simpa only [mem_imEpiTuple, Set.mem_ofPred_eq] using iff_of_eq (congrArg (g ∈ ·) (h G))
  tfae_have 1 ↔ 2 := (hbase.out 1 2).trans h2.symm
  tfae_have 2 ↔ 3 := h2.trans (hbase.out 2 3)
  tfae_have 3 ↔ 4 := (hbase.out 3 4).trans h4.symm
  tfae_have 4 ↔ 5 := h4.trans (hbase.out 4 5)
  tfae_finish

/-! ### 2. Dictionary Between Tuple Rigidity and Marked Subgroup Rigidity (`thm:tuples`) -/

private theorem monoidHom_eq_of_eq_on_generators {Γ : Type*} [Group Γ] {H : Subgroup Γ}
    {ι : Type*} {T : ι → Γ} (hT : Subgroup.closure (Set.range T) = H)
    {G : Type*} [Group G] {f₁ f₂ : H →* G}
    (hgen : ∀ i, f₁ ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩ =
      f₂ ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩) : f₁ = f₂ := by
  ext ⟨x, hx⟩
  refine Subgroup.closure_induction
    (p := fun y hy ↦ f₁ ⟨y, hT ▸ hy⟩ = f₂ ⟨y, hT ▸ hy⟩) ?_ ?_ ?_ ?_ (hT ▸ hx)
  · rintro _ ⟨i, rfl⟩; exact hgen i
  · change f₁ 1 = f₂ 1; rw [map_one, map_one]
  · intro a b ha hb iha ihb
    have h1 : (⟨a * b, hT ▸ Subgroup.mul_mem _ ha hb⟩ : H) =
        ⟨a, hT ▸ ha⟩ * ⟨b, hT ▸ hb⟩ := rfl
    rw [h1, map_mul, map_mul, iha, ihb]
  · intro a ha iha
    have h1 : (⟨a⁻¹, hT ▸ Subgroup.inv_mem _ ha⟩ : H) = (⟨a, hT ▸ ha⟩ : H)⁻¹ := rfl
    rw [h1, map_inv, map_inv, iha]

private theorem homEvalCount_eq_card_restrict {Γ : Type*} [Group Γ] {H : Subgroup Γ}
    {ι : Type*} {T : ι → Γ} (hT : Subgroup.closure (Set.range T) = H)
    {G : Type*} [Group G] {g : ι → G} {h : H →* G}
    (hh : ∀ i, h ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩ = g i) :
    Group.homEvalCount T g = Nat.card { φ : Γ →* G // φ.comp H.subtype = h } := by
  rw [Group.homEvalCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun φ ↦ ⟨fun hφ ↦ ?_, fun hφ ↦ ?_⟩)
  · refine monoidHom_eq_of_eq_on_generators hT fun i ↦ ?_
    change φ (T i) = h ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩
    rw [hh i]; exact congrFun hφ i
  · funext i
    have hi := DFunLike.congr_fun hφ ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩
    change φ (T i) = h ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩ at hi
    change φ (T i) = g i; rw [hi, hh i]

private theorem homEvalCount_eq_zero_of_not_exists_hom {Γ : Type*} [Group Γ] {H : Subgroup Γ}
    {ι : Type*} {T : ι → Γ} (hT : Subgroup.closure (Set.range T) = H)
    {G : Type*} [Group G] {g : ι → G}
    (hno : ¬ ∃ h : H →* G, ∀ i, h ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩ = g i) :
    Group.homEvalCount T g = 0 := by
  rw [Group.homEvalCount_def]
  have : IsEmpty { φ : Γ →* G // φ ∘ T = g } :=
    ⟨fun ⟨φ, hφ⟩ ↦ hno ⟨φ.comp H.subtype, fun i ↦ congrFun hφ i⟩⟩
  exact Nat.card_of_isEmpty

private theorem closure_range_map_mulEquiv {Γ : Type*} [Group Γ] {H L : Subgroup Γ}
    {ι : Type*} {T : ι → Γ} (hT : Subgroup.closure (Set.range T) = H) (α : H ≃* L) :
    Subgroup.closure
        (Set.range fun i ↦ (α ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩ : Γ)) = L := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact (α ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩).2
  · intro y hy
    let x : H := α.symm ⟨y, hy⟩
    have hx : x.1 ∈ Subgroup.closure (Set.range T) := hT ▸ x.2
    have hmem : ∀ z (hz : z ∈ Subgroup.closure (Set.range T)),
        (α ⟨z, hT ▸ hz⟩ : Γ) ∈ Subgroup.closure
          (Set.range fun i ↦ (α ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩ : Γ)) := by
      intro z hz
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨i, rfl⟩; exact Subgroup.subset_closure ⟨i, rfl⟩
      · have h1 : (α ⟨1, hT ▸ Subgroup.one_mem _⟩ : Γ) = 1 := congrArg Subtype.val (map_one α)
        rw [h1]; exact Subgroup.one_mem _
      · intro a b ha hb iha ihb
        have hmul : (α ⟨a * b, hT ▸ Subgroup.mul_mem _ ha hb⟩ : Γ) =
            (α ⟨a, hT ▸ ha⟩ : Γ) * (α ⟨b, hT ▸ hb⟩ : Γ) :=
          congrArg Subtype.val (map_mul α ⟨a, hT ▸ ha⟩ ⟨b, hT ▸ hb⟩)
        rw [hmul]; exact Subgroup.mul_mem _ iha ihb
      · intro a ha iha
        have hinv : (α ⟨a⁻¹, hT ▸ Subgroup.inv_mem _ ha⟩ : Γ) =
            (α ⟨a, hT ▸ ha⟩ : Γ)⁻¹ :=
          congrArg Subtype.val (map_inv α ⟨a, hT ▸ ha⟩)
        rw [hinv]; exact Subgroup.inv_mem _ iha
    have hxy : (α ⟨x.1, hT ▸ hx⟩ : Γ) = y := congrArg Subtype.val (α.apply_symm_apply ⟨y, hy⟩)
    rw [← hxy]; exact hmem x.1 hx

/-- If a generating tuple of a subgroup `H ≤ Γ` is profinitely rigid as a tuple in `Γ`, then `H`
is profinitely rigid in `Γ`. -/
theorem isProfinitelyRigid_of_isTupleProfinitelyRigid {Γ : Type u} [Group Γ]
    {H : Subgroup Γ} {ι : Type v} {T : ι → Γ}
    (hT : Subgroup.closure (Set.range T) = H) (hrig : IsTupleProfinitelyRigid T) :
    IsProfinitelyRigid H := by
  rw [isProfinitelyRigid_iff]
  intro L _hL α hα
  let memT : ∀ i, T i ∈ H := fun i ↦ hT ▸ Subgroup.subset_closure ⟨i, rfl⟩
  let T' : ι → Γ := fun i ↦ (α ⟨T i, memT i⟩ : Γ)
  have hT' : Subgroup.closure (Set.range T') = L := closure_range_map_mulEquiv hT α
  have hsame : TuplesSameMeasure T T' := by
    rw [tuplesSameMeasure_iff]
    intro G _ _ g
    by_cases hex : ∃ h : H →* G, ∀ i, h ⟨T i, memT i⟩ = g i
    · rcases hex with ⟨h, hh⟩
      let h' : L →* G := h.comp α.symm.toMonoidHom
      have hh' : ∀ i, h' ⟨T' i, hT' ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩ = g i := fun i ↦ by
        have hsub : (⟨T' i, hT' ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩ : L) = α ⟨T i, memT i⟩ :=
          Subtype.ext rfl
        rw [hsub]; change h (α.symm (α ⟨T i, memT i⟩)) = g i
        rw [α.symm_apply_apply, hh i]
      rw [homEvalCount_eq_card_restrict hT hh, homEvalCount_eq_card_restrict hT' hh']
      have hmeq := (PaperLib.Subgroup.sameSubgroupMeasures_iff α).1 hα G h'
      have hcomp : h'.comp α.toMonoidHom = h := by
        ext x; change h (α.symm (α x)) = h x; rw [α.symm_apply_apply]
      rw [hcomp] at hmeq; exact hmeq.symm
    · have hex' : ¬ ∃ h' : L →* G,
          ∀ i, h' ⟨T' i, hT' ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩ = g i := by
        rintro ⟨h', hh'⟩
        refine hex ⟨h'.comp α.toMonoidHom, fun i ↦ ?_⟩
        have hsub : α ⟨T i, memT i⟩ = ⟨T' i, hT' ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩ :=
          Subtype.ext rfl
        change h' (α ⟨T i, memT i⟩) = g i; rw [hsub, hh' i]
      rw [homEvalCount_eq_zero_of_not_exists_hom hT hex,
        homEvalCount_eq_zero_of_not_exists_hom hT' hex']
  obtain ⟨φ, hφT⟩ := (isTupleProfinitelyRigid_iff T).1 hrig T' hsame
  have hφ_eq : ∀ h : H, (φ h : Γ) = (α h : Γ) := by
    have hhom : φ.toMonoidHom.comp H.subtype = L.subtype.comp α.toMonoidHom :=
      monoidHom_eq_of_eq_on_generators hT fun i ↦ congrFun hφT i
    intro h; exact DFunLike.congr_fun hhom h
  refine ⟨φ, ?_, hφ_eq⟩
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; change φ x ∈ L; rw [hφ_eq ⟨x, hx⟩]; exact (α ⟨x, hx⟩).2
  · intro hy; refine ⟨(α.symm ⟨y, hy⟩ : Γ), (α.symm ⟨y, hy⟩).2, ?_⟩
    change φ (α.symm ⟨y, hy⟩ : Γ) = y; rw [hφ_eq (α.symm ⟨y, hy⟩)]
    exact congrArg Subtype.val (α.apply_symm_apply ⟨y, hy⟩)

private theorem exists_eta_image_in_closure {Γ : Type u} [Group Γ] {ι : Type v}
    {T T' : ι → Γ} {H H' : Subgroup Γ}
    (hT : Subgroup.closure (Set.range T) = H)
    (hT' : Subgroup.closure (Set.range T') = H')
    (Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ))
    (hΘ : ∀ i, Θ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) (T i)) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) (T' i))
    (x : H) :
    ∃ y : H', Θ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) x.1) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) y.1 := by
  let η : Γ →* ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ) :=
    (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of Γ)).hom
  have hx : x.1 ∈ Subgroup.closure (Set.range T) := hT ▸ x.2
  refine Subgroup.closure_induction
    (p := fun z _ ↦ ∃ y : H', Θ (η z) = η y.1) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    exact ⟨⟨T' i, hT' ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩, hΘ i⟩
  · refine ⟨1, ?_⟩; change Θ (η 1) = η 1; rw [map_one, map_one]
  · rintro a b _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩
    refine ⟨ya * yb, ?_⟩; change Θ (η (a * b)) = η (ya.1 * yb.1)
    rw [map_mul, map_mul, map_mul, hya, hyb]
  · rintro a _ ⟨ya, hya⟩
    refine ⟨ya⁻¹, ?_⟩; change Θ (η a⁻¹) = η (ya.1⁻¹); rw [map_inv, map_inv, map_inv, hya]

/-- In a finitely generated residually finite group `Γ`, every finite generating tuple of a
profinitely rigid subgroup `H ≤ Γ` is profinitely rigid as a tuple in `Γ`. -/
theorem isTupleProfinitelyRigid_of_isProfinitelyRigid {Γ : Type u} [Group Γ] [Group.FG Γ]
    [Group.ResiduallyFinite Γ] {H : Subgroup Γ} {ι : Type v} [Finite ι] {T : ι → Γ}
    (hT : Subgroup.closure (Set.range T) = H) (hrig : IsProfinitelyRigid H) :
    IsTupleProfinitelyRigid T := by
  rw [isTupleProfinitelyRigid_iff]
  intro T' hsame
  let H' : Subgroup Γ := Subgroup.closure (Set.range T')
  have hH'_fg : H'.FG := (Subgroup.fg_iff H').2 ⟨Set.range T', rfl, Set.finite_range T'⟩
  obtain ⟨Θ, hΘ⟩ := ((tfae_tuplesSameMeasure T T').out 2 1).1 hsame
  let η : Γ →* ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ) :=
    (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of Γ)).hom
  have hη : Function.Injective η :=
    (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite
      (G := GrpCat.of Γ)).2 inferInstance
  have hex : ∀ x : H, ∃ y : H', Θ (η x.1) = η y.1 :=
    exists_eta_image_in_closure hT rfl Θ hΘ
  have hΘsymm : ∀ i, Θ.symm (η (T' i)) = η (T i) := fun i ↦ by
    change Θ.symm (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) (T' i)) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) (T i)
    rw [← hΘ i, Θ.symm_apply_apply]
  have hex_inv : ∀ y : H', ∃ x : H, Θ.symm (η y.1) = η x.1 :=
    exists_eta_image_in_closure rfl hT Θ.symm hΘsymm
  classical
  let αFun : H → H' := fun x ↦ Classical.choose (hex x)
  have hαFun : ∀ x : H, Θ (η x.1) = η (αFun x).1 := fun x ↦ Classical.choose_spec (hex x)
  let αHom : H →* H' :=
    { toFun := αFun
      map_one' := Subtype.ext <| hη <| by
        rw [← hαFun 1]; change Θ (η 1) = η 1; rw [map_one, map_one]
      map_mul' := fun x y ↦ Subtype.ext <| hη <| by
        rw [← hαFun (x * y)]; change Θ (η (x.1 * y.1)) = η ((αFun x).1 * (αFun y).1)
        rw [map_mul, map_mul, map_mul, hαFun x, hαFun y] }
  have hα_bij : Function.Bijective αHom := by
    refine ⟨fun x₁ x₂ hx ↦ Subtype.ext <| hη <| Θ.injective ?_, fun y ↦ ?_⟩
    · rw [hαFun x₁, hαFun x₂]; exact congrArg (fun z : H' ↦ η z.1) hx
    · obtain ⟨x, hx⟩ := hex_inv y
      refine ⟨x, Subtype.ext <| hη ?_⟩
      change η (αFun x).1 = η y.1; rw [← hαFun x, ← hx, Θ.apply_symm_apply]
  let α : H ≃* H' := MulEquiv.ofBijective αHom hα_bij
  have hαT : ∀ i, (α ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩ : Γ) = T' i := fun i ↦ hη <| by
    change η (αFun ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩).1 = η (T' i)
    rw [← hαFun]; exact hΘ i
  have hmeq : AreMeasureEquivalent α := by
    change PaperLib.Subgroup.SameSubgroupMeasures α
    rw [PaperLib.Subgroup.sameSubgroupMeasures_iff]
    intro K _ _ h'
    let g : ι → K := fun i ↦ h' ⟨T' i, Subgroup.subset_closure ⟨i, rfl⟩⟩
    have hh' : ∀ i, h' ⟨T' i, Subgroup.subset_closure ⟨i, rfl⟩⟩ = g i := fun _ ↦ rfl
    have hh : ∀ i, (h'.comp α.toMonoidHom) ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩ = g i :=
      fun i ↦ by
        change h' (α ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩) = g i
        have hsub : α ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩ =
            ⟨T' i, Subgroup.subset_closure ⟨i, rfl⟩⟩ := Subtype.ext (hαT i)
        rw [hsub]
    rw [← homEvalCount_eq_card_restrict (T := T') rfl hh',
      ← homEvalCount_eq_card_restrict (T := T) hT hh]
    exact ((tuplesSameMeasure_iff T T').1 hsame K g).symm
  obtain ⟨φ, _hmap, hφ⟩ := (isProfinitelyRigid_iff H).1 hrig H' hH'_fg α hmeq
  refine ⟨φ, funext fun i ↦ ?_⟩
  change φ (T i) = T' i; rw [← hαT i]
  exact hφ ⟨T i, hT ▸ Subgroup.subset_closure ⟨i, rfl⟩⟩

/-- In a finitely generated residually finite group `Γ`, a finitely generated subgroup `H ≤ Γ` is
profinitely rigid if and only if some (equivalently, every) finite ordered generating tuple of `H`
is profinitely rigid as a tuple in `Γ`. -/
theorem isProfinitelyRigid_iff_tuple {Γ : Type u} [Group Γ] [Group.FG Γ]
    [Group.ResiduallyFinite Γ] {H : Subgroup Γ} (hH : H.FG) :
    List.TFAE [
      IsProfinitelyRigid H,
      ∃ (k : ℕ) (T : Fin k → Γ),
        Subgroup.closure (Set.range T) = H ∧ IsTupleProfinitelyRigid T,
      ∀ (k : ℕ) (T : Fin k → Γ),
        Subgroup.closure (Set.range T) = H → IsTupleProfinitelyRigid T
    ] := by
  tfae_have 1 → 3 := fun hrig _ T hT ↦ isTupleProfinitelyRigid_of_isProfinitelyRigid hT hrig
  tfae_have 3 → 2 := by
    intro hall
    obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff H).1 hH
    let F : Finset Γ := hSfin.toFinset
    let e : Fin F.card ≃ F := F.equivFin.symm
    let T : Fin F.card → Γ := fun i ↦ (e i : Γ)
    have hrange : Set.range T = S := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact hSfin.mem_toFinset.1 (e i).2
      · intro hx; refine ⟨e.symm ⟨x, hSfin.mem_toFinset.2 hx⟩, ?_⟩
        change (e (e.symm ⟨x, hSfin.mem_toFinset.2 hx⟩) : Γ) = x; rw [e.apply_symm_apply]
    have hT : Subgroup.closure (Set.range T) = H := by rw [hrange, hS]
    exact ⟨F.card, T, hT, hall F.card T hT⟩
  tfae_have 2 → 1 := fun ⟨_, _, hT, hrig⟩ ↦ isProfinitelyRigid_of_isTupleProfinitelyRigid hT hrig
  tfae_finish

/-! ### 3. Tuple Rigidity for Free Factors of Free Groups (`cor:freefactor-tuple`) -/

private theorem hasUniformSubgroupMeasure_of_sameSubgroupMeasures {G : Type*} [Group G]
    {H L : Subgroup G} {α : H ≃* L} (hα : AreMeasureEquivalent α)
    (hunif : PaperLib.Subgroup.HasUniformSubgroupMeasure H) :
    PaperLib.Subgroup.HasUniformSubgroupMeasure L := by
  rw [PaperLib.Subgroup.hasUniformSubgroupMeasure_iff] at hunif ⊢
  intro K _ _ h₁ h₂
  rw [(PaperLib.Subgroup.sameSubgroupMeasures_iff α).1 hα K h₁,
    (PaperLib.Subgroup.sameSubgroupMeasures_iff α).1 hα K h₂]
  exact hunif K (h₁.comp α.toMonoidHom) (h₂.comp α.toMonoidHom)

private theorem isProfinitelyRigid_of_isFreeFactorIn_aux {F : Type u} [Group F]
    [IsFreeGroup F] [Group.FG F] {H : Subgroup F} (hH : Group.IsFreeFactor _ H) :
    IsProfinitelyRigid H := by
  rw [isProfinitelyRigid_iff]
  intro L hL α hα
  have hunifL : PaperLib.Subgroup.HasUniformSubgroupMeasure L :=
    hasUniformSubgroupMeasure_of_sameSubgroupMeasures hα
      (PaperLib.Group.IsFreeFactor.hasUniformSubgroupMeasure hH)
  have hL_ff : Group.IsFreeFactor _ L :=
    PaperLib.FreeGroup.parzanchevskiPuder_isFreeFactor_of_uniform_measure hL hunifL
  have : Group.FG H := hH.group_fg
  have : Group.FG L := hL_ff.group_fg
  obtain ⟨ψ, hψ⟩ := IsFreeGroup.exists_mulAut_map_eq_of_isFreeFactor hH hL_ff (Group.rank_congr α)
  let β : H ≃* L :=
    { toFun := fun h ↦ ⟨ψ h.1, Eq.mp (congrArg (fun S : Subgroup F ↦ ψ h.1 ∈ S) hψ)
        (Subgroup.mem_map_of_mem _ h.2)⟩
      invFun := fun l ↦ ⟨ψ.symm l.1, by
        obtain ⟨x, hx, hxe⟩ := Eq.mp (congrArg (fun S : Subgroup F ↦ l.1 ∈ S) hψ.symm) l.2
        have : ψ.symm l.1 = x := by rw [← hxe]; exact ψ.symm_apply_apply x
        rwa [this]⟩
      left_inv := fun h ↦ Subtype.ext (ψ.symm_apply_apply h.1)
      right_inv := fun l ↦ Subtype.ext (ψ.apply_symm_apply l.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ψ x.1 y.1) }
  obtain ⟨φ₀, hφ₀⟩ := hH.exists_mulAut_restrict_eq (α.trans β.symm)
  let φ : MulAut F := φ₀.trans ψ
  have hφ_eq : ∀ h : H, (φ h : F) = (α h : F) := fun h ↦ by
    change ψ (φ₀ h.1) = (α h : F); rw [hφ₀ h]
    change (β ((α.trans β.symm) h) : F) = (α h : F)
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  refine ⟨φ, ?_, hφ_eq⟩
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; change φ x ∈ L; rw [hφ_eq ⟨x, hx⟩]; exact (α ⟨x, hx⟩).2
  · intro hy; refine ⟨(α.symm ⟨y, hy⟩ : F), (α.symm ⟨y, hy⟩).2, ?_⟩
    change φ (α.symm ⟨y, hy⟩ : F) = y; rw [hφ_eq (α.symm ⟨y, hy⟩)]
    exact congrArg Subtype.val (α.apply_symm_apply ⟨y, hy⟩)

/-- **Corollary `cor:freefactor-tuple` (`main.tex:2118-2121`)**: any finite tuple in a finitely
generated free group `F_n` whose generated subgroup is a free factor of `F_n` is profinitely rigid
as a tuple in `F_n`. -/
theorem isTupleProfinitelyRigid_of_isFreeFactorIn {n k : ℕ}
    (T : Fin k → FreeGroup (Fin n))
    (hT : Group.IsFreeFactor _ (Subgroup.closure (Set.range T))) :
    IsTupleProfinitelyRigid T := by
  have : Group.ResiduallyFinite (FreeGroup (Fin n)) :=
    IsFreeGroup.residuallyFinite (FreeGroup (Fin n))
  exact isTupleProfinitelyRigid_of_isProfinitelyRigid rfl
    (isProfinitelyRigid_of_isFreeFactorIn_aux hT)

/-! ### 4. Concrete Non-Degenerate Joint-Hypothesis Witnesses -/

private theorem zpowers_of_zero_isFreeFactorIn_finTwo :
    Group.IsFreeFactor (FreeGroup (Fin 2)) (Subgroup.zpowers (FreeGroup.of (0 : Fin 2))) := by
  rw [Group.isFreeFactor_iff]
  refine ⟨Subgroup.zpowers (FreeGroup.of (1 : Fin 2)), ?_⟩
  let H := Subgroup.zpowers (FreeGroup.of (0 : Fin 2))
  let K := Subgroup.zpowers (FreeGroup.of (1 : Fin 2))
  let invHom : FreeGroup (Fin 2) →* Monoid.Coprod H K := FreeGroup.lift fun i : Fin 2 ↦
    if i = 0 then Monoid.Coprod.inl ⟨FreeGroup.of 0, Subgroup.mem_zpowers _⟩
    else Monoid.Coprod.inr ⟨FreeGroup.of 1, Subgroup.mem_zpowers _⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨invHom, fun w ↦ ?_, fun x ↦ ?_⟩
  · have hcomp : invHom.comp (Monoid.Coprod.lift H.subtype K.subtype) = MonoidHom.id _ := by
      apply Monoid.Coprod.hom_ext
      · ext ⟨x, hx⟩; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
        have hpow : (⟨FreeGroup.of (0 : Fin 2) ^ m, Subgroup.mem_zpowers_iff.2 ⟨m, rfl⟩⟩ : H) =
            (⟨FreeGroup.of (0 : Fin 2), Subgroup.mem_zpowers _⟩ : H) ^ m := Subtype.ext rfl
        rw [hpow]
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, map_zpow,
          Monoid.Coprod.lift_apply_inl, Subgroup.coe_subtype, invHom, FreeGroup.lift_apply_of,
          ↓reduceIte]
      · ext ⟨x, hx⟩; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
        have hpow : (⟨FreeGroup.of (1 : Fin 2) ^ m, Subgroup.mem_zpowers_iff.2 ⟨m, rfl⟩⟩ : K) =
            (⟨FreeGroup.of (1 : Fin 2), Subgroup.mem_zpowers _⟩ : K) ^ m := Subtype.ext rfl
        rw [hpow]
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, map_zpow,
          Monoid.Coprod.lift_apply_inr, Subgroup.coe_subtype, invHom, FreeGroup.lift_apply_of]
        rfl
    exact DFunLike.congr_fun hcomp w
  · have hcomp : (Monoid.Coprod.lift H.subtype K.subtype).comp invHom = MonoidHom.id _ := by
      apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp [invHom]
    exact DFunLike.congr_fun hcomp x

private theorem closure_range_singleton_tuple {Γ : Type*} [Group Γ] (w : Γ) :
    Subgroup.closure (Set.range ![w]) = Subgroup.zpowers w := by
  have hrange : Set.range ![w] = {w} := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; fin_cases i; rfl
    · rintro rfl; exact ⟨0, rfl⟩
  rw [hrange, Subgroup.zpowers_eq_closure]

/-- Concrete non-degenerate joint-hypothesis witness in `F_2`: the 1-tuple `T = ![x₀]` generates
a proper nontrivial finitely generated free factor `H = ⟨x₀⟩ ≤ F_2` which is both profinitely
rigid as a subgroup and profinitely rigid as a tuple. -/
theorem witness_tuple_and_subgroup_rigidity :
    let T : Fin 1 → FreeGroup (Fin 2) := ![FreeGroup.of (0 : Fin 2)]
    let H : Subgroup (FreeGroup (Fin 2)) := Subgroup.zpowers (FreeGroup.of (0 : Fin 2))
    H ≠ ⊥ ∧ H ≠ ⊤ ∧ H.FG ∧ Group.IsFreeFactor _ H ∧
      Subgroup.closure (Set.range T) = H ∧
      IsProfinitelyRigid H ∧ IsTupleProfinitelyRigid T := by
  intro T H
  have hT : Subgroup.closure (Set.range T) = H :=
    closure_range_singleton_tuple (FreeGroup.of (0 : Fin 2))
  have hff : Group.IsFreeFactor _ H := zpowers_of_zero_isFreeFactorIn_finTwo
  exact ⟨FreeGroup.zpowers_of_zero_ne_bot, FreeGroup.zpowers_of_zero_ne_top,
    hff.fg, hff, hT, isProfinitelyRigid_of_isFreeFactorIn_aux hff,
    isTupleProfinitelyRigid_of_isFreeFactorIn T (hT.symm ▸ hff)⟩

/-- Concrete non-degenerate joint-hypothesis witness under standard Lean axioms alone (zero
megatheorems): in `F_1`, the 1-tuple `T = ![x₀²]` generates a proper nontrivial finitely generated
subgroup `H = ⟨x₀²⟩ ≤ F_1` which is profinitely rigid both as a tuple and as a subgroup. -/
theorem witness_tuple_and_subgroup_rigidity_standard_axioms :
    let w : FreeGroup (Fin 1) := FreeGroup.of (0 : Fin 1) ^ (2 : ℤ)
    let T : Fin 1 → FreeGroup (Fin 1) := ![w]
    let H : Subgroup (FreeGroup (Fin 1)) := Subgroup.zpowers w
    H ≠ ⊥ ∧ H ≠ ⊤ ∧ H.FG ∧ Subgroup.closure (Set.range T) = H ∧
      IsProfinitelyRigid H ∧ IsTupleProfinitelyRigid T := by
  intro w T H
  have hT : Subgroup.closure (Set.range T) = H := closure_range_singleton_tuple w
  let ψ : FreeGroup (Fin 1) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ℤ)
  have hne_bot : H ≠ ⊥ := by
    intro hbot
    have hw1 : w = 1 := Subgroup.mem_bot.1 (hbot ▸ Subgroup.mem_zpowers w)
    have hmap : Multiplicative.toAdd (ψ w) = Multiplicative.toAdd (ψ 1) :=
      congrArg (fun x ↦ Multiplicative.toAdd (ψ x)) hw1
    have h1 : Multiplicative.toAdd (ψ w) = (2 : ℤ) := by simp [w, ψ]
    have h2 : Multiplicative.toAdd (ψ 1) = (0 : ℤ) := by simp
    exact absurd (h1.symm.trans (hmap.trans h2)) (by decide)
  have hne_top : H ≠ ⊤ := by
    intro htop
    obtain ⟨m, hm⟩ :=
      Subgroup.mem_zpowers_iff.1 (htop ▸ Subgroup.mem_top (FreeGroup.of (0 : Fin 1)))
    have hmap : Multiplicative.toAdd (ψ (w ^ m)) =
        Multiplicative.toAdd (ψ (FreeGroup.of (0 : Fin 1))) :=
      congrArg (fun x ↦ Multiplicative.toAdd (ψ x)) hm
    have h1 : Multiplicative.toAdd (ψ (w ^ m)) = m * 2 := by simp [w, ψ]
    have h2 : Multiplicative.toAdd (ψ (FreeGroup.of (0 : Fin 1))) = 1 := by simp [ψ]
    have h3 := h1.symm.trans (hmap.trans h2); omega
  have hfg : H.FG := (Subgroup.fg_iff H).2 ⟨{w}, (Subgroup.zpowers_eq_closure w).symm,
    Set.finite_singleton w⟩
  have hrigT : IsTupleProfinitelyRigid T := by
    rw [isTupleProfinitelyRigid_iff]; intro T' hsame
    have hword : PaperLib.FreeGroup.SameWordMeasures (T' 0) w := by
      rw [PaperLib.FreeGroup.sameWordMeasures_iff]; intro G _ _ g
      have hcnt := (tuplesSameMeasure_iff T T').1 hsame G ![g]
      rw [Group.homEvalCount_def, Group.homEvalCount_def] at hcnt
      have e1 : { φ : FreeGroup (Fin 1) →* G // φ ∘ T = ![g] } ≃
          { φ : FreeGroup (Fin 1) →* G // φ w = g } := Equiv.subtypeEquivRight fun φ ↦
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
      have e2 : { φ : FreeGroup (Fin 1) →* G // φ ∘ T' = ![g] } ≃
          { φ : FreeGroup (Fin 1) →* G // φ (T' 0) = g } := Equiv.subtypeEquivRight fun φ ↦
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
      rw [← Nat.card_congr e2, ← hcnt, Nat.card_congr e1]
    obtain ⟨φ, hφ⟩ := (PaperLib.FreeGroup.isWordProfinitelyRigid_iff w).1
      (PaperLib.FreeGroup.isWordProfinitelyRigid_of_pow 2) (T' 0) hword
    exact ⟨φ, funext fun i ↦ by fin_cases i; exact hφ⟩
  exact ⟨hne_bot, hne_top, hfg, hT,
    isProfinitelyRigid_of_isTupleProfinitelyRigid hT hrigT, hrigT⟩

end Papers.arxiv_2602_12815
