module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kowalski, Katarzyna Słomczyńska,
   "A generic construction of free algebras in varieties of Hilbert algebras and Brouwerian
   semilattices", arXiv:2607.18852v1, https://arxiv.org/abs/2607.18852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18852.Defs
public import Papers.arxiv_2607_18852.SubtractiveOrderable
public import Papers.arxiv_2607_18852.MastingAndPure

import PaperLib.Order.Lattice.AntichainBirkhoff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Irreducible

/-!
# Antichain Representation of Hilbert Algebras and Brouwerian Semilattices (`arXiv:2607.18852v1`)

Formalization of Section 5 of Kowalski and Słomczyńska, *A generic construction of free algebras
in varieties of Hilbert algebras and Brouwerian semilattices* (`arXiv:2607.18852v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `hilbert_rel_principal_one_iff`, `brouwerian_rel_principal_one_iff`, `lt_cmCover`,
  `cmCover_le_of_lt`, `cmCover_isAtom_quotient`, `mem_cmMapSSet_iff_quotMk_eq_opremum`,
  `cmPoset_isAntichain_cmMapSSet`, `congruence_finite_of_finite`, `cmPoset_finite_of_finite`:
  principal congruence, cover, opremum, finiteness, and antichain lemmas on `CmPoset`.
- `thm_irreducible_charact_hi`, `thm_irreducible_charact_br`: intrinsic and meet-irreducible
  characterizations of `irrElements` (`thm:irreducible-charact`).
- `irrClosedSet`, `irrClosedSubstructure`, `irrClosedSubstructureEquivPureHilbert`,
  `thm_repr_fin_Hi`: pure irreducible skeleton and congruence isomorphism (`thm:repr-fin-Hi`).
- `acHilbertStr`, `acBrouwerianStr`, `acToUpperSet`, `acToUpperSetIso`, `lem_antichain_alg`,
  `AcAlg.singleton`, `AcAlg.himp_singleton_singleton`: antichain algebras (`lem:antichain-alg`).
- `cmMapS`, `cmMapSEmbedding_hi`, `cmMapS_br`, `cmMapSEmbedding_br`, `thm_mono_fin_br`:
  antichain representation embeddings and finite Brouwerian isomorphism (`thm:mono`).
- `thm_repres_singleton`, `thm_repres_congruence_iso`: bijection between `irrElements A` and
  singletons in `CmPoset`, and congruence lattice isomorphism (`thm:repres`).
- `thm_transit_hi`, `thm_transit_br`: subset closure of the image of `S` (`thm:transit`).

## Source correspondence

Companion to `free-hilbert-algebras-final.tex`
(`arXiv:2607.18852v1`), Section 5 (`thm:irreducible-charact`, `thm:repr-fin-Hi`,
`def:ant-order`, `def:antichain-alg`, `lem:antichain-alg`, `thm:mono`, `thm:repres`,
`thm:transit`).
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra BrouwerianSemilattice HilbertFilter HilbertCongruence)

/-! ### 1. Principal Congruences, `cmCover`, and `cmMapSSet` Basics -/

section Helpers

private lemma oneVal_hi (A : Type w) [HilbertAlgebra A] :
    @oneVal hilbertLanguage hilbertOneTerm A (hilbertStructure A) = ⊤ :=
  let _ := hilbertStructure A; (oneVal_def _ _).trans (realize_hilbertOneTerm _)

private lemma oneVal_br (B : Type w) [BrouwerianSemilattice B] :
    @oneVal brouwerianLanguage brouwerianOneTerm B (brouwerianStructure B) = ⊤ :=
  let _ := brouwerianStructure B; (oneVal_def _ _).trans (realize_brouwerianOneTerm _)

private lemma exists_hilbertStr {M : Type w} (s : hilbertLanguage.Structure M)
    (h : @IsHilbertStructure M s) : ∃ inst : HilbertAlgebra M, @hilbertStructure M inst = s :=
  ⟨@hilbertAlgebraOfStructure M s h, @hilbertStructure_hilbertAlgebraOfStructure M s h⟩

private lemma brouwerian_inf_cong {B : Type*} [BrouwerianSemilattice B]
    (c : @HilbertCongruence B BrouwerianSemilattice.toHilbertAlgebra)
    {x y : Fin 2 → B} (h : ∀ i, c (x i) (y i)) : c (x 0 ⊓ x 1) (y 0 ⊓ y 1) := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  have hstep (u₁ u₂ v₁ v₂ : B) (hu : c (u₁ ⇨ u₂) ⊤) (hv : c (v₁ ⇨ v₂) ⊤) :
      c ((u₁ ⊓ v₁) ⇨ (u₂ ⊓ v₂)) ⊤ := by
    have hl {p q : B} (hpq : p ≤ q) : HilbertAlgebra.hilbertLe p q :=
      (HilbertAlgebra.hilbertLe_iff _ _).mpr
        ((BrouwerianSemilattice.le_iff_himp_eq_top _ _).mp hpq)
    have h12 : ((u₁ ⊓ v₁) ⇨ u₂) ⊓ ((u₁ ⊓ v₁) ⇨ v₂) ∈ c.toFilter := HilbertFilter.inf_mem
      c.toFilter (c.toFilter.mem_of_hilbertLe (HilbertAlgebra.himp_anti_left (hl inf_le_left) u₂)
        (c.mem_toFilter.mpr hu)) (c.toFilter.mem_of_hilbertLe
          (HilbertAlgebra.himp_anti_left (hl inf_le_right) v₂) (c.mem_toFilter.mpr hv))
    exact c.mem_toFilter.mp (by rwa [← BrouwerianSemilattice.himp_inf_distrib] at h12)
  have hx := (c.rel_iff_himp_top (x 0) (y 0)).mp (h 0)
  have hy := (c.rel_iff_himp_top (x 1) (y 1)).mp (h 1)
  exact (c.rel_iff_himp_top _ _).mpr ⟨hstep _ _ _ _ hx.1 hy.1, hstep _ _ _ _ hx.2 hy.2⟩

private def localBrouwerianFilterOrderIsoCongruence (B : Type*) [BrouwerianSemilattice B] :
    @HilbertFilter B BrouwerianSemilattice.toHilbertAlgebra ≃o
      @Congruence brouwerianLanguage B (brouwerianStructure B) :=
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := brouwerianStructure B
  (HilbertFilter.congruenceOrderIso B).trans
    ⟨⟨fun c ↦ ⟨c.toSetoid, fun {_} f {_ _} h ↦ by
        cases f <;> [exact c.refl ⊤; exact brouwerian_inf_cong c h;
          exact c.himp_equiv (h 0) (h 1)]⟩,
      fun (c : brouwerianLanguage.Congruence B) ↦ ⟨c.toSetoid, fun hx hy ↦
        c.fun_equiv (f := BrouwerianOp.imp) (x := ![_, _]) (y := ![_, _]) fun i ↦ by
          fin_cases i <;> assumption⟩,
      fun _ ↦ HilbertCongruence.ext fun _ _ ↦ Iff.rfl,
      fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl⟩, Iff.rfl⟩

private lemma localBrouwerianFilterOrderIsoCongruence_rel {B : Type w} [BrouwerianSemilattice B]
    (F : @HilbertFilter B BrouwerianSemilattice.toHilbertAlgebra) (x y : B) :
    localBrouwerianFilterOrderIsoCongruence B F x y ↔
      @HImp.himp B BrouwerianSemilattice.toHilbertAlgebra.toHImp x y ∈ F ∧
        @HImp.himp B BrouwerianSemilattice.toHilbertAlgebra.toHImp y x ∈ F := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  exact HilbertFilter.congruenceOrderIso_apply F x y

/-- In any Hilbert algebra `A`, `θ(1, a)` relates `1` and `b` iff `a ⇨ b = ⊤`. -/
theorem hilbert_rel_principal_one_iff {A : Type w} [HilbertAlgebra A] (a b : A) :
    @Congruence.principal hilbertLanguage A (hilbertStructure A) (⊤ : A) a (⊤ : A) b ↔
      a ⇨ b = ⊤ := by
  let _ := hilbertStructure A
  have h1 := (congLe_iff_rel (L := hilbertLanguage) (one := hilbertOneTerm)
    (M := A) (a := a) (b := b)).symm.trans (congLe_hilbertAlgebra_iff a b)
  rwa [oneVal_hi A] at h1

/-- In any Brouwerian semilattice `B`, `θ(1, a)` relates `1` and `b` iff `a ≤ b`. -/
theorem brouwerian_rel_principal_one_iff {B : Type w} [BrouwerianSemilattice B] (a b : B) :
    @Congruence.principal brouwerianLanguage B (brouwerianStructure B) (⊤ : B) a (⊤ : B) b ↔
      a ≤ b := by
  let _ := brouwerianStructure B
  have h1 := (congLe_iff_rel (L := brouwerianLanguage) (one := brouwerianOneTerm)
    (M := B) (a := a) (b := b)).symm.trans (congLe_brouwerianSemilattice_iff a b)
  rwa [oneVal_br B] at h1

private lemma hilbertFilterOrderIsoCongruence_principal {A : Type w} [HilbertAlgebra A] (a : A) :
    hilbertFilterOrderIsoCongruence A (HilbertFilter.principal a) =
      @Congruence.principal hilbertLanguage A (hilbertStructure A) (⊤ : A) a := by
  let _ := hilbertStructure A
  refine le_antisymm ?_ ?_
  · rw [← (hilbertFilterOrderIsoCongruence A).symm.map_rel_iff,
      (hilbertFilterOrderIsoCongruence A).symm_apply_apply, HilbertFilter.principal_le_iff]
    have h := (hilbertFilterOrderIsoCongruence_rel
      ((hilbertFilterOrderIsoCongruence A).symm (Congruence.principal (⊤ : A) a)) ⊤ a).mp
      ((hilbertFilterOrderIsoCongruence A).apply_symm_apply _ ▸ Congruence.self_principal ⊤ a)
    rw [HilbertAlgebra.top_himp] at h; exact h.1
  · rw [Congruence.principal_le_iff, hilbertFilterOrderIsoCongruence_rel,
      HilbertAlgebra.top_himp, HilbertAlgebra.himp_top]
    exact ⟨HilbertFilter.self_mem_principal a, (HilbertFilter.principal a).top_mem⟩

private lemma brouwerianFilterOrderIsoCongruence_principal {B : Type w}
    [BrouwerianSemilattice B] (b : B) :
    localBrouwerianFilterOrderIsoCongruence B
        (@HilbertFilter.principal B BrouwerianSemilattice.toHilbertAlgebra b) =
      @Congruence.principal brouwerianLanguage B (brouwerianStructure B) (⊤ : B) b := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := brouwerianStructure B
  refine le_antisymm ?_ ?_
  · rw [← (localBrouwerianFilterOrderIsoCongruence B).symm.map_rel_iff,
      (localBrouwerianFilterOrderIsoCongruence B).symm_apply_apply,
      HilbertFilter.principal_le_iff]
    have h := (localBrouwerianFilterOrderIsoCongruence_rel
      ((localBrouwerianFilterOrderIsoCongruence B).symm (Congruence.principal (⊤ : B) b)) ⊤ b).mp
      ((localBrouwerianFilterOrderIsoCongruence B).apply_symm_apply _ ▸
        Congruence.self_principal ⊤ b)
    rw [HilbertAlgebra.top_himp] at h; exact h.1
  · rw [Congruence.principal_le_iff, localBrouwerianFilterOrderIsoCongruence_rel,
      HilbertAlgebra.top_himp, HilbertAlgebra.himp_top]
    exact ⟨HilbertFilter.self_mem_principal b, (HilbertFilter.principal b).top_mem⟩

private lemma hilbertCongr_le_sup_inf (A : Type w) [HilbertAlgebra A] :
    let _ := hilbertStructure A
    ∀ x y z : hilbertLanguage.Congruence A, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ y ⊓ z := fun x y z ↦ by
  let _ := hilbertStructure A
  have hCD := isCongruenceDistributiveClass_varHi ⟨A, hilbertStructure A⟩
    (mem_varHi_iff.mpr (instIsHilbertStructureOfHilbertStructure A))
  exact (isCongruenceDistributive_iff.mp hCD).le_sup_inf x y z

/-- Every completely meet-irreducible congruence `μ` sits strictly below `cmCover μ.1`. -/
theorem lt_cmCover {L : Language.{u, v}} {M : Type w} [L.Structure M] (μ : CmPoset L M) :
    μ.1 < cmCover μ.1 := by
  rw [cmCover_def]; exact isCompletelyMeetIrred_iff_lt_sInf.mp μ.2

/-- Every congruence strictly above `μ.1` lies above `cmCover μ.1`. -/
theorem cmCover_le_of_lt {L : Language.{u, v}} {M : Type w} [L.Structure M] {μ : CmPoset L M}
    {c : L.Congruence M} (hc : μ.1 < c) : cmCover μ.1 ≤ c := by
  rw [cmCover_def]; exact sInf_le hc

/-- `cmCover μ.1` is an atom in the congruence lattice of `μ.1.Quotient` (the monolith). -/
theorem cmCover_isAtom_quotient {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (μ : CmPoset L M) :
    let mon : L.Congruence μ.1.Quotient :=
      μ.1.correspondence ⟨cmCover μ.1, (lt_cmCover μ).le⟩
    IsAtom mon ∧ mon.IsMonolith := by
  intro mon
  have hne : mon ≠ ⊥ := fun h ↦ by
    have heq := congrArg (μ.1.correspondence).symm h
    rw [(μ.1.correspondence).symm_apply_apply, Congruence.correspondence_symm_bot] at heq
    exact (lt_cmCover μ).ne' (congrArg Subtype.val heq)
  have hle : ∀ c : L.Congruence μ.1.Quotient, c ≠ ⊥ → mon ≤ c := fun c hc ↦ by
    have hlt : μ.1 < ((μ.1.correspondence).symm c).1 :=
      lt_of_le_of_ne ((μ.1.correspondence).symm c).2 fun h ↦ hc (by
        have hsub : (μ.1.correspondence).symm c = ⟨μ.1, le_rfl⟩ := Subtype.ext h.symm
        rw [← (μ.1.correspondence).apply_symm_apply c, hsub, Congruence.correspondence_bot])
    have hcov : (⟨cmCover μ.1, (lt_cmCover μ).le⟩ : {d : L.Congruence M // μ.1 ≤ d}) ≤
        (μ.1.correspondence).symm c := Subtype.mk_le_mk.mpr (cmCover_le_of_lt hlt)
    have hmon_le := (μ.1.correspondence).map_rel_iff.mpr hcov
    rwa [(μ.1.correspondence).apply_symm_apply c] at hmon_le
  exact ⟨⟨hne, fun b hb ↦ by_contra fun hb_ne ↦ hb.ne (le_antisymm hb.le (hle b hb_ne))⟩,
    ⟨hne, hle⟩⟩

private lemma quotient_monolith_opremum {L : Language.{u, v}} (one : L.Term Empty)
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hF : IsFregean L one V) {M : Bundled.{w} L.Structure} (hM : M ∈ V)
    (μ : CmPoset L M) {op : μ.1.Quotient} (hop : IsOpremum one μ.1.Quotient op) :
    let mon := μ.1.correspondence ⟨cmCover μ.1, (lt_cmCover μ).le⟩
    ∀ x : μ.1.Quotient, mon (oneVal one μ.1.Quotient) x ↔
      x = oneVal one μ.1.Quotient ∨ x = op := by
  intro mon
  have hmon : mon.IsMonolith := (cmCover_isAtom_quotient μ).2
  have hQ : Bundled.of (c := L.Structure) μ.1.Quotient ∈ V := hV.quotient_mem hM μ.1
  obtain ⟨⟨op', ⟨hop'_ne, hop'_iff⟩, _⟩, _⟩ :=
    (hF _ hQ).isCongruenceOrderableOn.monolith_card hmon
  have hop_ne : op ≠ oneVal one μ.1.Quotient := ((isOpremum_iff one _ op).mp hop).1
  have hmon_op' : mon = Congruence.principal (L := L) (oneVal one μ.1.Quotient) op' :=
    le_antisymm
      (hmon.le_of_ne_bot fun hb ↦
        hop'_ne (Congruence.bot_rel.mp (hb ▸ Congruence.self_principal _ _)).symm)
      (Congruence.principal_le_iff.mpr ((hop'_iff op').mpr (Or.inr rfl)))
  have hop_eq : op = op' := (hF _ hQ).isCongruenceOrderableOn op op' (le_antisymm
    (congLe_iff.mp (((isOpremum_iff one _ op).mp hop).2 op' hop'_ne))
    (by
      change Congruence.principal (L := L) (oneVal one μ.1.Quotient) op' ≤
        Congruence.principal (L := L) (oneVal one μ.1.Quotient) op
      rw [← hmon_op']
      exact hmon.le_of_ne_bot fun hb ↦
        hop_ne (Congruence.bot_rel.mp (hb ▸ Congruence.self_principal _ _)).symm))
  exact hop_eq ▸ hop'_iff

/-- In any Fregean equational variety `V`, `μ ∈ cmMapSSet L one a` iff `μ.1.quotMk a` equals
the opremum of `μ.1.Quotient`. -/
theorem mem_cmMapSSet_iff_quotMk_eq_opremum {L : Language.{u, v}} (one : L.Term Empty)
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hF : IsFregean L one V) {M : Bundled.{w} L.Structure} (hM : M ∈ V)
    (μ : CmPoset L M) {op : μ.1.Quotient} (hop : IsOpremum one μ.1.Quotient op) (a : M) :
    μ ∈ cmMapSSet L one a ↔ μ.1.quotMk a = op := by
  rw [mem_cmMapSSet_iff]
  let mon : L.Congruence μ.1.Quotient := μ.1.correspondence ⟨cmCover μ.1, (lt_cmCover μ).le⟩
  have hmon_iff := quotient_monolith_opremum one hV hF hM μ hop
  have hop_ne : op ≠ oneVal one μ.1.Quotient := ((isOpremum_iff one _ op).mp hop).1
  constructor
  · intro hcov
    have hne : μ.1.quotMk a ≠ oneVal one μ.1.Quotient := fun heq ↦ by
      rw [← HomClass.map_oneVal μ.1.quotMk one, Congruence.quotMk_eq_iff] at heq
      rw [sup_eq_left.mpr (Congruence.principal_le_iff.mpr (μ.1.symm heq))] at hcov
      exact (lt_cmCover μ).ne hcov
    have hcov_rel : cmCover μ.1 (oneVal one M) a :=
      hcov ▸ (le_sup_right : Congruence.principal (L := L) (oneVal one M) a ≤ _)
        (Congruence.self_principal _ _)
    have hmon_rel : mon (oneVal one μ.1.Quotient) (μ.1.quotMk a) := by
      dsimp only [mon]
      rwa [← HomClass.map_oneVal μ.1.quotMk one, Congruence.correspondence_apply,
        Congruence.quotCongruence_quotMk]
    exact ((hmon_iff _).mp hmon_rel).resolve_left hne
  · intro ha
    have hnot : ¬ μ.1 (oneVal one M) a := fun h ↦
      hop_ne (ha.symm.trans ((Congruence.quotMk_eq_iff.mpr (μ.1.symm h)).trans
        (HomClass.map_oneVal μ.1.quotMk one)))
    have hlt : μ.1 < μ.1 ⊔ Congruence.principal (L := L) (oneVal one M) a :=
      lt_of_le_of_ne le_sup_left fun h ↦
        hnot ((le_sup_right.trans_eq h.symm) (Congruence.self_principal _ _))
    have hcov : cmCover μ.1 (oneVal one M) a := by
      have hmon_rel : mon (oneVal one μ.1.Quotient) (μ.1.quotMk a) :=
        ha.symm ▸ ((hmon_iff op).mpr (Or.inr rfl))
      dsimp only [mon] at hmon_rel
      rwa [← HomClass.map_oneVal μ.1.quotMk one, Congruence.correspondence_apply,
        Congruence.quotCongruence_quotMk] at hmon_rel
    exact le_antisymm (sup_le (lt_cmCover μ).le (Congruence.principal_le_iff.mpr hcov))
      (cmCover_le_of_lt hlt)

private lemma exists_cm_ge_mem_cmMapSSet {L : Language.{u, v}} (one : L.Term Empty)
    {M : Type w} [L.Structure M] {c₀ : L.Congruence M} {a : M}
    (hnot : ¬ c₀ (oneVal one M) a) :
    ∃ ν : CmPoset L M, c₀ ≤ ν.1 ∧ ν ∈ cmMapSSet L one a := by
  obtain ⟨ν, hν⟩ := Congruence.exists_maximal_ge_not_rel (c₀ := c₀) hnot
  have hν_max := Congruence.maximal_not_rel_of_maximal_ge_not_rel hν
  refine ⟨⟨ν, Congruence.isCompletelyMeetIrred_of_maximal_ge_not_rel hν⟩, hν.prop.1, ?_⟩
  rw [mem_cmMapSSet_iff]
  exact le_antisymm
    (sup_le (lt_cmCover ⟨ν, _⟩).le
      (le_sup_right.trans (Congruence.sup_principal_le_of_maximal_not_rel hν_max
        (lt_cmCover ⟨ν, _⟩))))
    (cmCover_le_of_lt (Congruence.lt_sup_principal_of_not_rel hν.prop.2))

/-- For every `a : M`, `cmMapSSet L one a` is an antichain in `CmPoset L M`. -/
theorem cmPoset_isAntichain_cmMapSSet {L : Language.{u, v}} (one : L.Term Empty) {M : Type w}
    [L.Structure M] (a : M) : IsAntichain (· ≤ ·) (cmMapSSet L one a) := by
  intro μ hμ ν hν hne hle
  have hcov : cmCover μ.1 ≤ ν.1 :=
    cmCover_le_of_lt (lt_of_le_of_ne hle fun h ↦ hne (Subtype.ext h))
  have hpri : Congruence.principal (L := L) (oneVal one M) a ≤ ν.1 :=
    (le_sup_right.trans_eq ((mem_cmMapSSet_iff L one).mp hμ)).trans hcov
  have hnu : ν.1 ⊔ Congruence.principal (L := L) (oneVal one M) a = ν.1 := sup_eq_left.mpr hpri
  rw [(mem_cmMapSSet_iff L one).mp hν] at hnu
  exact (lt_cmCover ν).ne' hnu

/-- Any finite `L`-structure has finitely many congruences. -/
theorem congruence_finite_of_finite (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [Finite M] : Finite (L.Congruence M) :=
  Finite.of_injective (fun c : L.Congruence M ↦ (c : M → M → Prop)) DFunLike.coe_injective

/-- Any finite `L`-structure has a finite poset `CmPoset L M`. -/
theorem cmPoset_finite_of_finite (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [Finite M] : Finite (CmPoset L M) :=
  let _ := congruence_finite_of_finite L M; Subtype.finite

private lemma exists_principal_of_supIrred_hilbert {A : Type w} [HilbertAlgebra A] [Finite A]
    {J : @Congruence hilbertLanguage A (hilbertStructure A)} (hJ : SupIrred J) :
    ∃ a ∈ irrElements A,
      J = @Congruence.principal hilbertLanguage A (hilbertStructure A) (⊤ : A) a := by
  let _ := hilbertStructure A
  let _ := Fintype.ofFinite A
  let _ : DistribLattice (hilbertLanguage.Congruence A) :=
    { (inferInstance : Lattice (hilbertLanguage.Congruence A)) with
      le_sup_inf := hilbertCongr_le_sup_inf A }
  let _ : DecidablePred (fun x : A ↦ J (oneVal hilbertOneTerm A) x) := Classical.decPred _
  let _ := Classical.decEq (hilbertLanguage.Congruence A)
  let S : Finset A := Finset.univ.filter (fun x : A ↦ J (oneVal hilbertOneTerm A) x)
  have hbi := isOneRegularOn_iff_eq_biSup_principal.mp (isOneRegularOn_hilbertAlgebra A) J
  have hJ_eq : J = S.sup (fun x ↦ Congruence.principal (L := hilbertLanguage) (⊤ : A) x) := by
    refine le_antisymm ?_ ?_
    · rw [hbi]
      refine iSup₂_le fun x hx ↦ ?_
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      simpa only [oneVal_hi A] using
        Finset.le_sup (f := fun y ↦ Congruence.principal (L := hilbertLanguage) (⊤ : A) y) hxS
    · refine Finset.sup_le fun x hx ↦ Congruence.principal_le_iff.mpr ?_
      have hx' := (Finset.mem_filter.mp hx).2
      rwa [oneVal_hi A] at hx'
  have hle_sup : J ≤ (S.image (fun x ↦ Congruence.principal (L := hilbertLanguage) (⊤ : A) x)).sup
      id := by
    rw [Finset.sup_image]; exact hJ_eq.le
  obtain ⟨K, hK, hJK⟩ := hJ.le_finset_sup_iff.mp hle_sup
  obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hK
  have haJ : Congruence.principal (L := hilbertLanguage) (⊤ : A) a ≤ J :=
    Congruence.principal_le_iff.mpr
      (by have h := (Finset.mem_filter.mp haS).2; rwa [oneVal_hi A] at h)
  have heq : J = Congruence.principal (L := hilbertLanguage) (⊤ : A) a := le_antisymm hJK haJ
  refine ⟨a, ?_, heq⟩
  rw [mem_irrElements_iff]; dsimp only
  rwa [oneVal_hi A, ← heq]

end Helpers

/-! ### 2. Intrinsic Characterization of Irreducible Elements (`thm:irreducible-charact`) -/

section IrreducibleCharact

/-- **Theorem `thm:irreducible-charact` (Hilbert algebra case)**: for any Hilbert algebra `A`
and `a ≠ ⊤`, `a ∈ irrElements A`, `SupIrred (θ(1, a))`, and `∀ m, m ⇨ a = ⊤ ∨ m ⇨ a = a`
are equivalent. -/
theorem thm_irreducible_charact_hi {A : Type w} [HilbertAlgebra A]
    {a : A} (ha : a ≠ ⊤) :
    List.TFAE
      [ a ∈ irrElements A,
        @SupIrred (@Congruence hilbertLanguage A (hilbertStructure A)) _
          (@Congruence.principal hilbertLanguage A (hilbertStructure A) (⊤ : A) a),
        ∀ m : A, m ⇨ a = ⊤ ∨ m ⇨ a = a ] := by
  let _ := hilbertStructure A
  let _ : DistribLattice (hilbertLanguage.Congruence A) :=
    { (inferInstance : Lattice (hilbertLanguage.Congruence A)) with
      le_sup_inf := hilbertCongr_le_sup_inf A }
  tfae_have 1 ↔ 2 := by rw [mem_irrElements_iff]; dsimp only; rw [oneVal_hi A]
  tfae_have 2 → 3 := fun hSup m ↦ by
    let θa := Congruence.principal (L := hilbertLanguage) (⊤ : A) a
    let θm := Congruence.principal (L := hilbertLanguage) (⊤ : A) m
    let θma := Congruence.principal (L := hilbertLanguage) (⊤ : A) (m ⇨ a)
    have hle : θa ≤ θma ⊔ θm := by
      rw [Congruence.principal_le_iff]
      have h1 : (θma ⊔ θm) (⊤ : A) (m ⇨ a) :=
        (le_sup_left : θma ≤ θma ⊔ θm) (Congruence.self_principal _ _)
      have h2 : (θma ⊔ θm) (⊤ : A) m :=
        (le_sup_right : θm ≤ θma ⊔ θm) (Congruence.self_principal _ _)
      have h3 := (θma ⊔ θm).fun_equiv (f := HilbertOp.imp) (x := ![⊤, a]) (y := ![m, a])
        fun i ↦ by fin_cases i; exacts [h2, (θma ⊔ θm).refl a]
      change (θma ⊔ θm) (⊤ ⇨ a) (m ⇨ a) at h3
      rw [HilbertAlgebra.top_himp] at h3
      exact (θma ⊔ θm).trans h1 ((θma ⊔ θm).symm h3)
    rcases (supIrred_iff_ne_bot_and_le_sup_or.mp hSup).2 θma θm hle with h1 | h2
    · right
      exact HilbertAlgebra.eq_of_himp_eq_top
        ((hilbert_rel_principal_one_iff (m ⇨ a) a).mp (Congruence.principal_le_iff.mp h1))
        (HilbertAlgebra.himp_self_right a m)
    · left; exact (hilbert_rel_principal_one_iff m a).mp (Congruence.principal_le_iff.mp h2)
  tfae_have 3 → 2 := fun h3 ↦ by
    let Fa : HilbertFilter A :=
      { carrier := {b : A | a ⇨ b = ⊤ ∧ b ⇨ a = a}
        top_mem' := ⟨HilbertAlgebra.himp_top a, HilbertAlgebra.top_himp a⟩
        imp_mem' := fun {c d} ⟨hac, hca⟩ ⟨hacd, hcda⟩ ↦ by
          have had : a ⇨ d = ⊤ := by
            have h := HilbertAlgebra.himp_distrib a c d
            rw [hac, HilbertAlgebra.top_himp] at h
            exact h.symm.trans hacd
          have hda : d ⇨ a = a := calc
            d ⇨ a = d ⇨ (c ⇨ a) := by rw [hca]
            _ = c ⇨ (d ⇨ a) := HilbertAlgebra.himp_left_comm d c a
            _ = (c ⇨ d) ⇨ (c ⇨ a) := HilbertAlgebra.himp_distrib c d a
            _ = (c ⇨ d) ⇨ a := by rw [hca]
            _ = a := hcda
          exact ⟨had, hda⟩ }
    let θFa := hilbertFilterOrderIsoCongruence A Fa
    let θa := Congruence.principal (L := hilbertLanguage) (⊤ : A) a
    have hnot : ¬ θFa (⊤ : A) a := by
      rw [hilbertFilterOrderIsoCongruence_rel, HilbertAlgebra.top_himp]
      rintro ⟨⟨_, haa⟩, _⟩; exact ha (HilbertAlgebra.himp_self a ▸ haa).symm
    have hα_le : ∀ α : hilbertLanguage.Congruence A, α < θa → α ≤ θFa := fun α hα ↦ by
      refine isOneRegularOn_iff_le.mp (isOneRegularOn_hilbertAlgebra A) α θFa fun m hm ↦ ?_
      rw [oneVal_hi A] at hm ⊢
      rw [hilbertFilterOrderIsoCongruence_rel, HilbertAlgebra.top_himp, HilbertAlgebra.himp_top]
      refine ⟨⟨(hilbert_rel_principal_one_iff a m).mp (hα.le hm), ?_⟩, Fa.top_mem⟩
      have hne : m ≠ a := by
        rintro rfl; exact hα.ne (le_antisymm hα.le (Congruence.principal_le_iff.mpr hm))
      rcases h3 m with htop | hself
      · exact absurd (HilbertAlgebra.eq_of_himp_eq_top htop
          ((hilbert_rel_principal_one_iff a m).mp (hα.le hm))) hne
      · exact hself
    rw [supIrred_iff_ne_bot_and_forall]
    refine ⟨fun hbot ↦ ha (Congruence.bot_rel.mp (hbot ▸ Congruence.self_principal _ a)).symm,
      fun α β hαβ ↦ ?_⟩
    by_contra hno; push Not at hno
    have hαlt : α < θa := lt_of_le_of_ne (le_sup_left.trans_eq hαβ) hno.1
    have hβlt : β < θa := lt_of_le_of_ne (le_sup_right.trans_eq hαβ) hno.2
    exact hnot ((hαβ.symm.trans_le (sup_le (hα_le α hαlt) (hα_le β hβlt)))
      (Congruence.self_principal _ a))
  tfae_finish

/-- **Theorem `thm:irreducible-charact` (Brouwerian semilattice case)**: for any
Brouwerian semilattice `B` and `b ≠ ⊤`, irreducibility in `B^→`, sup-irreducibility of `θ(1, b)`,
`∀ m, m ⇨ b ∈ {⊤, b}`, and meet-irreducibility `InfIrred b` are all equivalent. -/
theorem thm_irreducible_charact_br {B : Type w} [BrouwerianSemilattice B]
    {b : B} (hb : b ≠ ⊤) :
    let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
    List.TFAE
      [ b ∈ irrElements B,
        @SupIrred (@Congruence brouwerianLanguage B (brouwerianStructure B)) _
          (@Congruence.principal brouwerianLanguage B (brouwerianStructure B) (⊤ : B) b),
        ∀ m : B, m ⇨ b = ⊤ ∨ m ⇨ b = b,
        InfIrred b ] := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := hilbertStructure B
  let _ := brouwerianStructure B
  let e : hilbertLanguage.Congruence B ≃o brouwerianLanguage.Congruence B :=
    (hilbertFilterOrderIsoCongruence B).symm.trans (localBrouwerianFilterOrderIsoCongruence B)
  have he_pri :
      e (Congruence.principal (L := hilbertLanguage) (⊤ : B) b) =
        Congruence.principal (L := brouwerianLanguage) (⊤ : B) b := by
    dsimp [e]
    rw [← hilbertFilterOrderIsoCongruence_principal b, OrderIso.symm_apply_apply,
      brouwerianFilterOrderIsoCongruence_principal b]
  have h13 := thm_irreducible_charact_hi (A := B) hb
  tfae_have 1 ↔ 2 := by
    rw [mem_irrElements_iff]; dsimp only
    rw [oneVal_hi B, ← he_pri, OrderIso.supIrred_iff]
  tfae_have 1 ↔ 3 := h13.out 1 3
  tfae_have 3 → 4 := fun h3 ↦ by
    refine ⟨fun hmax ↦ hb (top_le_iff.mp (hmax le_top)), fun {x y} hxy ↦ ?_⟩
    rcases h3 x with htop | hself
    · left; exact le_antisymm ((BrouwerianSemilattice.himp_eq_top_iff x b).mp htop)
        (hxy ▸ inf_le_left)
    · right
      have hyx : y ≤ x ⇨ b :=
        (BrouwerianSemilattice.le_himp_iff y x b).mpr (by rw [inf_comm, hxy])
      exact le_antisymm (hself ▸ hyx) (hxy ▸ inf_le_right)
  tfae_have 4 → 3 := fun hInf m ↦ by
    have hmin : (m ⇨ b) ⊓ ((m ⇨ b) ⇨ b) = b := by
      rw [BrouwerianSemilattice.inf_himp_eq_inf,
        inf_eq_right.mpr (BrouwerianSemilattice.le_himp m b)]
    rcases hInf.2 hmin with hm | hmm
    · exact Or.inr hm
    · left; rw [BrouwerianSemilattice.himp_eq_top_iff]
      exact hmm ▸ (BrouwerianSemilattice.le_himp_iff m (m ⇨ b) b).mpr
        ((BrouwerianSemilattice.inf_himp_eq_inf m b).le.trans inf_le_right)
  tfae_finish

end IrreducibleCharact

/-! ### 3. Congruence Skeleton of Finite Hilbert Algebras (`thm:repr-fin-Hi`) -/

section ReprFinHi

/-- Underlying set `I(A) ∪ {1}` of the pure irreducible skeleton of `A`. -/
def irrClosedSet (A : Type w) [HilbertAlgebra A] : Set A :=
  insert (⊤ : A) (irrElements A)

theorem irrClosedSet_def (A : Type w) [HilbertAlgebra A] :
    irrClosedSet A = insert (⊤ : A) (irrElements A) := by rfl

@[simp] theorem mem_irrClosedSet_iff {A : Type w} [HilbertAlgebra A] {x : A} :
    x ∈ irrClosedSet A ↔ x = ⊤ ∨ x ∈ irrElements A := by rfl

private lemma ne_top_of_mem_irrElements {A : Type w} [HilbertAlgebra A] {a : A}
    (ha : a ∈ irrElements A) : a ≠ ⊤ := fun heq ↦ by
  let _ := hilbertStructure A
  rw [mem_irrElements_iff] at ha; dsimp only at ha
  rw [oneVal_hi A, heq, Congruence.principal_self] at ha
  exact ha.ne_bot rfl

/-- Pure irreducible skeleton `I(A) ∪ {1}` as a `hilbertLanguage.Substructure A`. -/
def irrClosedSubstructure (A : Type w) [HilbertAlgebra A] :
    @Language.Substructure hilbertLanguage A (hilbertStructure A) :=
  let _ := hilbertStructure A
  { carrier := irrClosedSet A
    fun_mem := fun {n} f xs hxs ↦ by
      cases f
      · left; rfl
      · change xs 0 ⇨ xs 1 ∈ irrClosedSet A
        rcases mem_irrClosedSet_iff.mp (hxs 1) with h1 | h1
        · left; rw [h1, HilbertAlgebra.himp_top]
        · have h13 := (thm_irreducible_charact_hi (ne_top_of_mem_irrElements h1)).out 1 3
          rcases h13.mp h1 (xs 0) with htop | hself
          · left; exact htop
          · right; rwa [hself] }

@[simp] theorem coe_irrClosedSubstructure (A : Type w) [HilbertAlgebra A] :
    (irrClosedSubstructure A : Set A) = irrClosedSet A := by rfl

@[simp] theorem mem_irrClosedSubstructure_iff {A : Type w} [HilbertAlgebra A] {x : A} :
    x ∈ irrClosedSubstructure A ↔ x ∈ irrClosedSet A := by rfl

/-- `irrClosedSubstructure A` satisfies the Hilbert algebra equations. -/
theorem isHilbertStructure_irrClosedSubstructure (A : Type w) [HilbertAlgebra A] :
    @IsHilbertStructure (irrClosedSubstructure A) inferInstance :=
  ⟨fun _ ↦ Subtype.ext (HilbertAlgebra.himp_self _),
   fun _ ↦ Subtype.ext (HilbertAlgebra.top_himp _),
   fun _ _ _ ↦ Subtype.ext (HilbertAlgebra.himp_distrib _ _ _),
   fun _ _ ↦ Subtype.ext (HilbertAlgebra.himp_comm_antisymm _ _)⟩

/-- Every pair in `irrClosedSubstructure A` satisfies `x ⇨ y = ⊤ ∨ x ⇨ y = y`. -/
theorem irrClosedSubstructure_pure_dichotomy {A : Type w} [HilbertAlgebra A]
    (x y : irrClosedSubstructure A) :
    let _ : HilbertAlgebra (irrClosedSubstructure A) :=
      @hilbertAlgebraOfStructure _ inferInstance (isHilbertStructure_irrClosedSubstructure A)
    x ⇨ y = ⊤ ∨ x ⇨ y = y := by
  let _ : HilbertAlgebra (irrClosedSubstructure A) :=
    @hilbertAlgebraOfStructure _ inferInstance (isHilbertStructure_irrClosedSubstructure A)
  rcases mem_irrClosedSet_iff.mp (mem_irrClosedSubstructure_iff.mp y.2) with hy | hy
  · left; rw [Subtype.ext_iff]; change x.1 ⇨ y.1 = ⊤; rw [hy, HilbertAlgebra.himp_top]
  · have h13 := (thm_irreducible_charact_hi (ne_top_of_mem_irrElements hy)).out 1 3
    rcases h13.mp hy x.1 with htop | hself
    · left; rw [Subtype.ext_iff]; exact htop
    · right; rw [Subtype.ext_iff]; exact hself

/-- The skeleton `irrClosedSubstructure A` is isomorphic to
`PureHilbert {a : A // a ∈ irrElements A}`. -/
noncomputable def irrClosedSubstructureEquivPureHilbert (A : Type w) [HilbertAlgebra A] :
    let _ : PartialOrder {a : A // a ∈ irrElements A} :=
      @PartialOrder.lift {a : A // a ∈ irrElements A} A (HilbertAlgebra.toPartialOrder A)
        Subtype.val Subtype.val_injective
    let _ : hilbertLanguage.Structure (PureHilbert {a : A // a ∈ irrElements A}) :=
      hilbertStructure _
    let _ := hilbertStructure A
    irrClosedSubstructure A ≃[hilbertLanguage] PureHilbert {a : A // a ∈ irrElements A} := by
  let _ := HilbertAlgebra.toPartialOrder A
  let _ : PartialOrder {a : A // a ∈ irrElements A} :=
    PartialOrder.lift Subtype.val Subtype.val_injective
  let _ := PureHilbert.instHilbertAlgebra (P := {a : A // a ∈ irrElements A})
  let _ := hilbertStructure (PureHilbert {a : A // a ∈ irrElements A})
  let _ := hilbertStructure A
  let _ : DecidablePred (fun x : A ↦ x = ⊤) := Classical.decPred _
  let f : irrClosedSubstructure A → PureHilbert {a : A // a ∈ irrElements A} := fun x ↦
    if hx : x.1 = ⊤ then ⊤ else PureHilbert.of ⟨x.1,
      (mem_irrClosedSet_iff.mp (mem_irrClosedSubstructure_iff.mp x.2)).resolve_left hx⟩
  let g : PureHilbert {a : A // a ∈ irrElements A} → irrClosedSubstructure A := fun y ↦
    match y.toOption with
    | none => ⟨⊤, mem_irrClosedSubstructure_iff.mpr (Or.inl rfl)⟩
    | some p => ⟨p.1, mem_irrClosedSubstructure_iff.mpr (Or.inr p.2)⟩
  refine ⟨⟨f, g, fun x ↦ ?_, fun y ↦ ?_⟩, fun {_} fn xs ↦ ?_, fun r _ ↦ isEmptyElim r⟩
  · by_cases hx : x.1 = ⊤ <;> exact Subtype.ext (by simp [f, g, hx])
  · rcases PureHilbert.eq_top_or_exists_of y with rfl | ⟨p, rfl⟩
    · simp [g, f]
    · simp [g, f, ne_top_of_mem_irrElements p.2]
  · cases fn
    · change f ⟨⊤, _⟩ = ⊤; simp [f]
    · change f ⟨(xs 0).1 ⇨ (xs 1).1, _⟩ = f (xs 0) ⇨ f (xs 1)
      by_cases h0 : (xs 0).1 = ⊤ <;> by_cases h1 : (xs 1).1 = ⊤
      · simp [f, h0, h1]
      · simp [f, h0, h1, HilbertAlgebra.top_himp]
      · simp [f, h0, h1, HilbertAlgebra.himp_top]
      · have hy : (xs 1).1 ∈ irrElements A :=
          (mem_irrClosedSet_iff.mp (mem_irrClosedSubstructure_iff.mp (xs 1).2)).resolve_left h1
        have h13 := (thm_irreducible_charact_hi h1).out 1 3
        have h3 := h13.mp hy (xs 0).1
        classical
        simp only [f, h0, h1, ↓reduceDIte, PureHilbert.of_himp_of]
        have hle : (⟨(xs 0).1, (mem_irrClosedSet_iff.mp
            (mem_irrClosedSubstructure_iff.mp (xs 0).2)).resolve_left h0⟩ :
            {a : A // a ∈ irrElements A}) ≤ ⟨(xs 1).1, hy⟩ ↔ (xs 0).1 ⇨ (xs 1).1 = ⊤ :=
          HilbertAlgebra.toPartialOrder_le_iff (xs 0).1 (xs 1).1
        rcases h3 with htop | hself
        · simp [htop, hle.mpr htop]
        · have hnot : ¬ (⟨(xs 0).1, (mem_irrClosedSet_iff.mp
              (mem_irrClosedSubstructure_iff.mp (xs 0).2)).resolve_left h0⟩ :
              {a : A // a ∈ irrElements A}) ≤ ⟨(xs 1).1, hy⟩ :=
            fun h ↦ h1 (hself.symm.trans (hle.mp h))
          simp [hself, h1, hnot]

private lemma irrClosedSubstructure_congrRestrict_surjective (A : Type w) [HilbertAlgebra A] :
    Function.Surjective (fun α : @Congruence hilbertLanguage A (hilbertStructure A) ↦
      @Congruence.restrict hilbertLanguage A (hilbertStructure A) α
        (irrClosedSubstructure A)) := by
  let _ := hilbertStructure A
  let S := irrClosedSubstructure A
  let sstr : hilbertLanguage.Structure S := inferInstance
  obtain ⟨instS, heqS⟩ := @exists_hilbertStr S sstr (isHilbertStructure_irrClosedSubstructure A)
  have hreg : @IsOneRegularOn hilbertLanguage hilbertOneTerm S sstr := by
    rw [← heqS]; exact @isOneRegularOn_hilbertAlgebra S instS
  let oneS : S := @oneVal hilbertLanguage hilbertOneTerm S sstr
  have honeS : oneS.1 = (⊤ : A) := by
    have h1 := HomClass.map_oneVal (L := hilbertLanguage) S.subtype hilbertOneTerm
    rwa [Substructure.subtype_apply, oneVal_hi A] at h1
  intro β
  let T : Set A := {a : A | a ∈ irrElements A ∧ ∃ ha : a ∈ S, β oneS ⟨a, ha⟩}
  let F : HilbertFilter A := HilbertFilter.closure T
  let α : hilbertLanguage.Congruence A := hilbertFilterOrderIsoCongruence A F
  refine ⟨α, hreg (α.restrict S) β fun y ↦ ?_⟩
  rw [Congruence.restrict_rel]
  change α oneS.1 y.1 ↔ β oneS y
  rw [honeS, hilbertFilterOrderIsoCongruence_rel, HilbertAlgebra.top_himp,
    HilbertAlgebra.himp_top, and_iff_left F.top_mem]
  by_cases hy : y.1 = ⊤
  · have hy_eq : y = oneS := Subtype.ext (hy.trans honeS.symm)
    rw [hy, hy_eq]; exact ⟨fun _ ↦ β.refl oneS, fun _ ↦ F.top_mem⟩
  · have hy_irr : y.1 ∈ irrElements A :=
      (mem_irrClosedSet_iff.mp (mem_irrClosedSubstructure_iff.mp y.2)).resolve_left hy
    constructor
    · intro hyF
      obtain ⟨L, hLT, hLy⟩ := HilbertFilter.mem_closure_iff.mp hyF
      have hfold : ∀ M : List A, (∀ u ∈ M, u ⇨ y.1 = y.1) → M.foldr (· ⇨ ·) y.1 = y.1 := by
        intro M hall
        induction M with
        | nil => rfl
        | cons u tl ih =>
          simp only [List.foldr_cons]
          rw [ih fun v hv ↦ hall v (List.mem_cons_of_mem u hv), hall u List.mem_cons_self]
      have hne_all : ¬ ∀ u ∈ L, u ⇨ y.1 = y.1 := fun hall ↦ hy (hLy ▸ hfold L hall).symm
      push Not at hne_all
      obtain ⟨u, huL, huy_ne⟩ := hne_all
      have h13 := (thm_irreducible_charact_hi hy).out 1 3
      have huy : u ⇨ y.1 = ⊤ := (h13.mp hy_irr u).resolve_right huy_ne
      obtain ⟨_, huS, hβu⟩ := hLT u huL
      have himp_eq : sstr.funMap HilbertOp.imp ![⟨u, huS⟩, y] = oneS := Subtype.ext (by
        have hmap := S.subtype.toHom.map_fun (HilbertOp.imp : hilbertLanguage.Functions 2)
          ![⟨u, huS⟩, y]
        have harg : (⇑S.subtype.toHom ∘ ![⟨u, huS⟩, y]) = ![u, y.1] :=
          funext fun i ↦ by fin_cases i <;> rfl
        rw [harg] at hmap
        exact hmap.trans (huy.trans honeS.symm))
      have himp_one : sstr.funMap HilbertOp.imp ![oneS, y] = y := Subtype.ext (by
        have hmap := S.subtype.toHom.map_fun (HilbertOp.imp : hilbertLanguage.Functions 2)
          ![oneS, y]
        have harg : (⇑S.subtype.toHom ∘ ![oneS, y]) = ![oneS.1, y.1] :=
          funext fun i ↦ by fin_cases i <;> rfl
        rw [harg] at hmap
        exact hmap.trans (by
          change oneS.1 ⇨ y.1 = y.1; rw [honeS]; exact HilbertAlgebra.top_himp y.1))
      have hrel := β.fun_equiv (f := HilbertOp.imp) (x := ![oneS, y]) (y := ![⟨u, huS⟩, y])
        fun i ↦ by fin_cases i; exacts [hβu, β.refl y]
      rw [himp_one, himp_eq] at hrel
      exact β.symm hrel
    · intro hyβ
      exact HilbertFilter.subset_closure (S := T) ⟨hy_irr, y.2, hyβ⟩

/-- Order isomorphism `Con(A) ≃o Con(irrClosedSubstructure A)` for any finite Hilbert algebra `A`.
-/
noncomputable def irrClosedSubstructureCongrOrderIso (A : Type w) [HilbertAlgebra A] [Finite A] :
    @Congruence hilbertLanguage A (hilbertStructure A) ≃o
      @Congruence hilbertLanguage (irrClosedSubstructure A) inferInstance := by
  let _ := hilbertStructure A
  let _ : DistribLattice (hilbertLanguage.Congruence A) :=
    { (inferInstance : Lattice (hilbertLanguage.Congruence A)) with
      le_sup_inf := hilbertCongr_le_sup_inf A }
  let _ := congruence_finite_of_finite hilbertLanguage A
  let S := irrClosedSubstructure A
  let f : hilbertLanguage.Congruence A → hilbertLanguage.Congruence S := fun α ↦ α.restrict S
  have hrel : ∀ α β : hilbertLanguage.Congruence A, f α ≤ f β ↔ α ≤ β := fun α β ↦ by
    refine ⟨fun h ↦ le_iff_forall_supIrred.mpr fun J hJ hJα ↦ ?_, fun h _ _ hxy ↦ h hxy⟩
    obtain ⟨a, ha, rfl⟩ := exists_principal_of_supIrred_hilbert hJ
    have haS : a ∈ S := mem_irrClosedSubstructure_iff.mpr (Or.inr ha)
    exact Congruence.principal_le_iff.mpr (h (hJα (Congruence.self_principal (⊤ : A) a) :
      f α ⟨⊤, mem_irrClosedSubstructure_iff.mpr (Or.inl rfl)⟩ ⟨a, haS⟩))
  let e : hilbertLanguage.Congruence A ≃ hilbertLanguage.Congruence S := Equiv.ofBijective f
    ⟨fun α β h ↦ le_antisymm ((hrel α β).mp h.le) ((hrel β α).mp h.ge),
      irrClosedSubstructure_congrRestrict_surjective A⟩
  exact ⟨e, fun {α β} ↦ hrel α β⟩

/-- **Theorem `thm:repr-fin-Hi`**: for any finite Hilbert algebra `A`, `irrClosedSubstructure A`
is a subalgebra of `A` whose congruence lattice is order-isomorphic to `Congruence A`. -/
theorem thm_repr_fin_Hi (A : Type w) [HilbertAlgebra A] [Finite A] :
    Nonempty (@Congruence hilbertLanguage (irrClosedSubstructure A) inferInstance ≃o
      @Congruence hilbertLanguage A (hilbertStructure A)) :=
  ⟨(irrClosedSubstructureCongrOrderIso A).symm⟩

end ReprFinHi

/-! ### 4. Antichain Algebras (`lem:antichain-alg`) -/

section AntichainAlgebras

/-- Canonical `hilbertLanguage.Structure` on `AcAlg P`. -/
@[expose, instance_reducible]
noncomputable def acHilbertStr (P : Type w) [PartialOrder P] :
    hilbertLanguage.Structure (AcAlg P) :=
  @hilbertStructure (AcAlg P) Order.BrouwerianSemilattice.toHilbertAlgebra

/-- Canonical `brouwerianLanguage.Structure` on `AcAlg P`. -/
@[expose, instance_reducible]
noncomputable def acBrouwerianStr (P : Type w) [PartialOrder P] :
    brouwerianLanguage.Structure (AcAlg P) :=
  brouwerianStructure (AcAlg P)

/-- `AcAlg P` is a Hilbert algebra (`AcAlg P ∈ varHi`). -/
theorem acHilbertBundled_mem_varHi (P : Type w) [PartialOrder P] :
    (⟨AcAlg P, acHilbertStr P⟩ : Bundled.{w} hilbertLanguage.Structure) ∈ varHi.{w} :=
  mem_varHi_iff.mpr
    (@instIsHilbertStructureOfHilbertStructure (AcAlg P)
      Order.BrouwerianSemilattice.toHilbertAlgebra)

/-- `AcAlg P` is a Brouwerian semilattice (`AcAlg P ∈ varBr`). -/
theorem acBrouwerianBundled_mem_varBr (P : Type w) [PartialOrder P] :
    (⟨AcAlg P, acBrouwerianStr P⟩ : Bundled.{w} brouwerianLanguage.Structure) ∈ varBr.{w} :=
  mem_varBr_iff.mpr (instIsBrouwerianStructureOfBrouwerianStructure (AcAlg P))

/-- Canonical order embedding `φ : AcAlg P ↪o OrderDual (UpperSet P)` sending an antichain `C`
to `P \ ↓C` in `(Up(P); ⊆)`. -/
def acToUpperSet (P : Type w) [PartialOrder P] : AcAlg P ↪o OrderDual (UpperSet P) where
  toFun C := OrderDual.toDual (lowerClosure (C : Set P)).compl
  inj' C₁ C₂ h := by
    have hmap (A B : AcAlg P) :
        OrderDual.toDual (lowerClosure (A : Set P)).compl ≤
          OrderDual.toDual (lowerClosure (B : Set P)).compl ↔ A ≤ B := by
      rw [OrderDual.toDual_le_toDual, LowerSet.compl_le_compl, AcAlg.le_iff_antichain]
      exact Order.Antichain.lowerClosure_le_lowerClosure_iff
    exact le_antisymm ((hmap C₁ C₂).mp h.le) ((hmap C₂ C₁).mp h.ge)
  map_rel_iff' {C B} := by
    change OrderDual.toDual (lowerClosure (C : Set P)).compl ≤
      OrderDual.toDual (lowerClosure (B : Set P)).compl ↔ C ≤ B
    rw [OrderDual.toDual_le_toDual, LowerSet.compl_le_compl, AcAlg.le_iff_antichain]
    exact Order.Antichain.lowerClosure_le_lowerClosure_iff

@[simp] theorem acToUpperSet_apply {P : Type w} [PartialOrder P] (C : AcAlg P) :
    ((OrderDual.ofDual (acToUpperSet P C) : UpperSet P) : Set P) =
      (lowerClosure (C : Set P) : Set P)ᶜ := by rfl

/-- When `P` is finite, `acToUpperSet P` promotes to an `OrderIso`. -/
noncomputable def acToUpperSetIso (P : Type w) [PartialOrder P] [Finite P] :
    AcAlg P ≃o OrderDual (UpperSet P) where
  toEquiv := Equiv.ofBijective (acToUpperSet P) ⟨(acToUpperSet P).injective, fun U ↦ by
    let I : LowerSet P := (OrderDual.ofDual U).compl
    refine ⟨⟨I.maximalAntichain⟩, OrderDual.ofDual.injective (UpperSet.ext (Set.ext fun p ↦ ?_))⟩
    change p ∈ ((OrderDual.ofDual (acToUpperSet P ⟨I.maximalAntichain⟩) : UpperSet P) : Set P) ↔
      p ∈ ((OrderDual.ofDual U : UpperSet P) : Set P)
    rw [acToUpperSet_apply, Set.mem_compl_iff]
    change ¬ p ∈ (lowerClosure (I.maximalAntichain : Set P) : Set P) ↔ p ∈ OrderDual.ofDual U
    rw [LowerSet.lowerClosure_maximalAntichain]
    change ¬ p ∈ (OrderDual.ofDual U).compl ↔ p ∈ OrderDual.ofDual U
    rw [UpperSet.mem_compl_iff, not_not]⟩
  map_rel_iff' := (acToUpperSet P).map_rel_iff'

/-- **Lemma `lem:antichain-alg`**: for any poset `P`, `AcAlg P` is a Hilbert algebra and
Brouwerian semilattice, and `C ↦ P \ ↓C` is an order embedding into `(Up(P); ⊆)` (and an order
isomorphism when `P` is finite). -/
theorem lem_antichain_alg (P : Type w) [PartialOrder P] :
    (let _ := acHilbertStr P; IsHilbertStructure (AcAlg P)) ∧
    (let _ := acBrouwerianStr P; IsBrouwerianStructure (AcAlg P)) ∧
    (∀ C B : AcAlg P, acToUpperSet P C ≤ acToUpperSet P B ↔ C ≤ B) ∧
    (Finite P → Function.Bijective (acToUpperSet P)) :=
  ⟨mem_varHi_iff.mp (acHilbertBundled_mem_varHi P),
   mem_varBr_iff.mp (acBrouwerianBundled_mem_varBr P),
   fun _ _ ↦ (acToUpperSet P).map_rel_iff',
   fun _ ↦ (acToUpperSetIso P).bijective⟩

namespace AcAlg

/-- Singleton antichain `{p}` in `AcAlg P`. -/
def singleton {P : Type*} [PartialOrder P] (p : P) : AcAlg P :=
  ⟨Order.Antichain.singleton p⟩

@[simp] theorem mem_singleton_iff {P : Type*} [PartialOrder P] {p x : P} :
    x ∈ singleton p ↔ x = p := by rfl

@[simp] theorem coe_singleton {P : Type*} [PartialOrder P] (p : P) :
    (singleton p : Set P) = {p} := Order.Antichain.coe_singleton p

theorem singleton_le_singleton_iff {P : Type*} [PartialOrder P] {c b : P} :
    singleton c ≤ singleton b ↔ b ≤ c := by
  rw [le_iff_antichain]; exact Order.Antichain.singleton_le_singleton_iff

/-- Implication of singletons in `AcAlg P`: `{c} ⇨ {b} = ⊤` if `b ≤ c`, else `{b}`. -/
theorem himp_singleton_singleton {P : Type*} [PartialOrder P] (c b : P) [Decidable (b ≤ c)] :
    singleton c ⇨ singleton b = if b ≤ c then ⊤ else singleton b := by
  by_cases hbc : b ≤ c
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbc h]
    apply SetLike.ext; intro x
    change x ∈ singleton c ⇨ singleton b ↔ x ∈ ((⊤ : AcAlg P) : Set P)
    rw [coe_top, Set.mem_empty_iff_false, iff_false]
    simp only [mem_himp_iff, mem_singleton_iff, forall_eq]
    rintro ⟨rfl, h⟩; exact h hbc
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbc]
    apply SetLike.ext; intro x
    simp only [mem_himp_iff, mem_singleton_iff, forall_eq]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun h ↦ hbc (hx ▸ h)⟩⟩

/-- Every element `C : AcAlg P` on a finite poset is the `Finset.inf` of its singletons. -/
theorem eq_finset_inf_singleton {P : Type*} [PartialOrder P] [Finite P] (C : AcAlg P) :
    (C : Set P).toFinite.toFinset.inf singleton = C := by
  let S := (C : Set P).toFinite.toFinset
  refine le_antisymm ?_ ?_
  · rw [le_iff_forall]
    intro μ hμ
    exact (le_iff_forall.mp (Finset.inf_le ((Set.Finite.mem_toFinset _).mpr hμ)))
      μ (mem_singleton_iff.mpr rfl)
  · refine Finset.le_inf fun μ hμ ↦ ?_
    rw [le_iff_forall]
    intro x hx; rw [mem_singleton_iff] at hx
    exact ⟨μ, (Set.Finite.mem_toFinset _).mp hμ, hx ▸ le_rfl⟩

end AcAlg

end AntichainAlgebras

/-! ### 5. Representation (`thm:mono`, `thm:repres`, `thm:transit`) -/

section Representation

/-- The representation map `S : A → AcAlg (CmPoset hilbertLanguage A)`. -/
def cmMapS (A : Type w) [HilbertAlgebra A] (a : A) :
    @AcAlg (@CmPoset hilbertLanguage A (hilbertStructure A)) inferInstance :=
  ⟨⟨@cmMapSSet hilbertLanguage hilbertOneTerm A (hilbertStructure A) a,
    @cmPoset_isAntichain_cmMapSSet hilbertLanguage hilbertOneTerm A (hilbertStructure A) a⟩⟩

theorem cmMapS_def (A : Type w) [HilbertAlgebra A] (a : A) :
    cmMapS A a = ⟨⟨@cmMapSSet hilbertLanguage hilbertOneTerm A (hilbertStructure A) a,
      @cmPoset_isAntichain_cmMapSSet hilbertLanguage hilbertOneTerm A (hilbertStructure A) a⟩⟩ :=
  by rfl

@[simp] theorem mem_cmMapS_iff {A : Type w} [HilbertAlgebra A] {a : A}
    {μ : @CmPoset hilbertLanguage A (hilbertStructure A)} :
    μ ∈ cmMapS A a ↔ μ ∈ @cmMapSSet hilbertLanguage hilbertOneTerm A (hilbertStructure A) a :=
  by rfl

@[simp] theorem coe_cmMapS {A : Type w} [HilbertAlgebra A] (a : A) :
    (cmMapS A a : Set (@CmPoset hilbertLanguage A (hilbertStructure A))) =
      @cmMapSSet hilbertLanguage hilbertOneTerm A (hilbertStructure A) a := by rfl

private lemma himp_eq_op_iff_hilbert {D : Type w} [HilbertAlgebra D] {op : D}
    (hop : @IsOpremum hilbertLanguage hilbertOneTerm D (hilbertStructure D) op) (x y : D) :
    x ⇨ y = op ↔ x = ⊤ ∧ y = op := by
  let _ := hilbertStructure D
  refine ⟨fun hxy ↦ ?_, by rintro ⟨rfl, rfl⟩; exact HilbertAlgebra.top_himp _⟩
  have hx : x = ⊤ := by_contra fun hxne ↦ by
    have hle : x ⇨ op = ⊤ := (congLe_hilbertAlgebra_iff x op).mp
      (((isOpremum_iff _ _ _).mp hop).2 x (oneVal_hi D ▸ hxne))
    rw [← hxy, HilbertAlgebra.himp_idem_left, hxy] at hle
    exact (oneVal_hi D ▸ ((isOpremum_iff _ _ _).mp hop).1) hle
  refine ⟨hx, ?_⟩; rwa [hx, HilbertAlgebra.top_himp] at hxy

/-- `cmMapS A` is injective on every Hilbert algebra `A`. -/
theorem cmMapS_injective (A : Type w) [HilbertAlgebra A] : Function.Injective (cmMapS A) := by
  let _ := hilbertStructure A
  intro a b hab
  by_contra hne
  obtain ⟨μ0, hμ0⟩ := Congruence.exists_maximal_not_rel (L := hilbertLanguage) hne
  let μ : CmPoset hilbertLanguage A :=
    ⟨μ0, Congruence.isCompletelyMeetIrred_of_maximal_not_rel hμ0⟩
  have hA : Bundled.of (c := hilbertLanguage.Structure) A ∈ varHi.{w} :=
    mem_varHi_iff.mpr (instIsHilbertStructureOfHilbertStructure A)
  have hQ : Bundled.of (c := hilbertLanguage.Structure) μ.1.Quotient ∈ varHi.{w} :=
    isEquationalVariety_varHi.quotient_mem hA μ.1
  obtain ⟨op, hop⟩ := (lemma_1_fregean_si hilbertOneTerm isFregean_varHi hQ).mp
    (Congruence.isSubdirectlyIrreducible_quotient_iff.mpr μ.2)
  let mon := μ.1.correspondence ⟨cmCover μ.1, (lt_cmCover μ).le⟩
  have hmon : mon.IsMonolith := (cmCover_isAtom_quotient μ).2
  have hmon_iff := quotient_monolith_opremum hilbertOneTerm isEquationalVariety_varHi
    isFregean_varHi hA μ hop
  have hop_ne : op ≠ oneVal hilbertOneTerm μ.1.Quotient := ((isOpremum_iff _ _ _).mp hop).1
  have hmon_ab : mon (μ.1.quotMk a) (μ.1.quotMk b) := by
    dsimp only [mon]
    rw [Congruence.correspondence_apply, Congruence.quotCongruence_quotMk]
    exact (Congruence.sup_principal_le_of_maximal_not_rel hμ0 (lt_cmCover μ))
      ((le_sup_right : Congruence.principal (L := hilbertLanguage) a b ≤ _)
        (Congruence.self_principal a b))
  have hq_ne : μ.1.quotMk a ≠ μ.1.quotMk b := fun h ↦ hμ0.prop (μ.1.quotMk_eq_iff.mp h)
  have h_or : ∀ u v : μ.1.Quotient, u ≠ v → mon u v →
      u = oneVal hilbertOneTerm μ.1.Quotient ∨ u = op := fun u v huv hrel ↦ by
    by_contra hno
    refine huv (((isFregean_varHi _ hQ).isCongruenceOrderableOn.monolith_card hmon).2 u ?_ v hrel)
    change ¬ mon (oneVal hilbertOneTerm μ.1.Quotient) u
    rw [hmon_iff u]; exact hno
  have hmem (x : A) : μ ∈ cmMapS A x ↔ μ.1.quotMk x = op :=
    mem_cmMapSSet_iff_quotMk_eq_opremum hilbertOneTerm isEquationalVariety_varHi
      isFregean_varHi hA μ hop x
  rcases h_or _ _ hq_ne hmon_ab with ha1 | haop <;>
    rcases h_or _ _ hq_ne.symm (mon.symm hmon_ab) with hb1 | hbop
  · exact hq_ne (ha1.trans hb1.symm)
  · have hμb : μ ∈ cmMapS A b := (hmem b).mpr hbop
    rw [← hab, hmem a] at hμb; exact hop_ne (hμb.symm.trans ha1)
  · have hμa : μ ∈ cmMapS A a := (hmem a).mpr haop
    rw [hab, hmem b] at hμa; exact hop_ne (hμa.symm.trans hb1)
  · exact hq_ne (haop.trans hbop.symm)

@[simp] theorem cmMapS_top (A : Type w) [HilbertAlgebra A] : cmMapS A ⊤ = ⊤ := by
  let _ := hilbertStructure A
  apply SetLike.ext; intro μ
  rw [mem_cmMapS_iff, mem_cmMapSSet_iff]
  change (μ.1 ⊔ Congruence.principal (oneVal hilbertOneTerm A) ⊤ = cmCover μ.1) ↔
    μ ∈ ((⊤ : AcAlg (CmPoset hilbertLanguage A)) : Set _)
  rw [oneVal_hi A, Congruence.principal_self, sup_bot_eq, AcAlg.coe_top,
    Set.mem_empty_iff_false, iff_false]
  exact (lt_cmCover μ).ne

@[simp] theorem cmMapS_himp {A : Type w} [HilbertAlgebra A] (a b : A) :
    cmMapS A (a ⇨ b) = cmMapS A a ⇨ cmMapS A b := by
  let _ := hilbertStructure A
  have hA : Bundled.of (c := hilbertLanguage.Structure) A ∈ varHi.{w} :=
    mem_varHi_iff.mpr (instIsHilbertStructureOfHilbertStructure A)
  apply SetLike.ext; intro μ
  rw [AcAlg.mem_himp_iff, mem_cmMapS_iff, mem_cmMapS_iff]
  have hQ : Bundled.of (c := hilbertLanguage.Structure) μ.1.Quotient ∈ varHi.{w} :=
    isEquationalVariety_varHi.quotient_mem hA μ.1
  obtain ⟨op, hop⟩ := (lemma_1_fregean_si hilbertOneTerm isFregean_varHi hQ).mp
    (Congruence.isSubdirectlyIrreducible_quotient_iff.mpr μ.2)
  obtain ⟨instQ, heqQ⟩ := exists_hilbertStr
    (inferInstance : hilbertLanguage.Structure μ.1.Quotient) (mem_varHi_iff.mp hQ)
  have hmem_iff (x : A) : μ ∈ cmMapSSet hilbertLanguage hilbertOneTerm x ↔ μ.1.quotMk x = op :=
    mem_cmMapSSet_iff_quotMk_eq_opremum hilbertOneTerm isEquationalVariety_varHi
      isFregean_varHi hA μ hop x
  rw [hmem_iff (a ⇨ b), hmem_iff b]
  have hq_imp : μ.1.quotMk (a ⇨ b) =
      @HImp.himp _ instQ.toHImp (μ.1.quotMk a) (μ.1.quotMk b) := by
    have h1 := μ.1.funMap_quotMk (HilbertOp.imp : hilbertLanguage.Functions 2) ![a, b]
    have h2 : (fun i ↦ μ.1.quotMk (![a, b] i)) = ![μ.1.quotMk a, μ.1.quotMk b] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [h2] at h1
    change _ = @Structure.funMap _ _ (@hilbertStructure _ instQ) 2 HilbertOp.imp
      ![μ.1.quotMk a, μ.1.quotMk b]
    rw [heqQ]; exact h1.symm
  have hq_top : (@Top.top _ instQ.toTop : μ.1.Quotient) = oneVal hilbertOneTerm μ.1.Quotient :=
    ((congrArg (fun s ↦ @oneVal hilbertLanguage hilbertOneTerm μ.1.Quotient s) heqQ.symm).trans
      (@oneVal_hi _ instQ)).symm
  have h_imp_op : μ.1.quotMk (a ⇨ b) = op ↔
      μ.1.quotMk a = oneVal hilbertOneTerm μ.1.Quotient ∧ μ.1.quotMk b = op := by
    rw [hq_imp, ← hq_top]
    let _ := instQ
    have hop' : @IsOpremum hilbertLanguage hilbertOneTerm μ.1.Quotient
        (@hilbertStructure _ instQ) op := by rwa [heqQ]
    exact himp_eq_op_iff_hilbert hop' (μ.1.quotMk a) (μ.1.quotMk b)
  rw [h_imp_op]
  refine ⟨fun ⟨ha1, hb⟩ ↦ ⟨hb, fun ν hνa hle ↦ ?_⟩, fun ⟨hb, hno⟩ ↦ ⟨?_, hb⟩⟩
  · have ha_rel : μ.1 (oneVal hilbertOneTerm A) a := by
      rw [← HomClass.map_oneVal μ.1.quotMk hilbertOneTerm, Congruence.quotMk_eq_iff] at ha1
      exact μ.1.symm ha1
    have hν_cov : ν.1 ⊔ Congruence.principal (oneVal hilbertOneTerm A) a = ν.1 :=
      sup_eq_left.mpr (Congruence.principal_le_iff.mpr (hle ha_rel))
    rw [mem_cmMapS_iff, mem_cmMapSSet_iff, hν_cov] at hνa
    exact (lt_cmCover ν).ne hνa
  · by_contra hnot
    have hnot' : ¬ μ.1 (oneVal hilbertOneTerm A) a := fun h ↦
      hnot ((Congruence.quotMk_eq_iff.mpr (μ.1.symm h)).trans
        (HomClass.map_oneVal μ.1.quotMk hilbertOneTerm))
    obtain ⟨ν, hμν, hνa⟩ := exists_cm_ge_mem_cmMapSSet hilbertOneTerm hnot'
    exact hno ν ((mem_cmMapS_iff).mpr hνa) hμν

/-- **Theorem `thm:mono` (Hilbert algebra case)**: injective embedding
`A ↪[hilbertLanguage] AcAlg (CmPoset hilbertLanguage A)`. -/
noncomputable def cmMapSEmbedding_hi (A : Type w) [HilbertAlgebra A] :
    let _ : hilbertLanguage.Structure A := hilbertStructure A
    let _ : hilbertLanguage.Structure (AcAlg (CmPoset hilbertLanguage A)) := acHilbertStr _
    A ↪[hilbertLanguage] AcAlg (CmPoset hilbertLanguage A) :=
  let _ := hilbertStructure A
  let _ := acHilbertStr (CmPoset hilbertLanguage A)
  let _ : HilbertAlgebra (AcAlg (CmPoset hilbertLanguage A)) :=
    Order.BrouwerianSemilattice.toHilbertAlgebra
  ⟨⟨cmMapS A, cmMapS_injective A⟩, fun {_} f xs ↦ by
    cases f; exacts [cmMapS_top A, cmMapS_himp (xs 0) (xs 1)],
   fun r _ ↦ isEmptyElim r⟩

/-- The representation map `S_Br : B → AcAlg (CmPoset brouwerianLanguage B)`. -/
def cmMapS_br (B : Type w) [BrouwerianSemilattice B] (b : B) :
    @AcAlg (@CmPoset brouwerianLanguage B (brouwerianStructure B)) inferInstance :=
  ⟨⟨@cmMapSSet brouwerianLanguage brouwerianOneTerm B (brouwerianStructure B) b,
    @cmPoset_isAntichain_cmMapSSet brouwerianLanguage brouwerianOneTerm B
      (brouwerianStructure B) b⟩⟩

@[simp] theorem mem_cmMapS_br_iff {B : Type w} [BrouwerianSemilattice B] {b : B}
    {μ : @CmPoset brouwerianLanguage B (brouwerianStructure B)} :
    μ ∈ cmMapS_br B b ↔
      μ ∈ @cmMapSSet brouwerianLanguage brouwerianOneTerm B (brouwerianStructure B) b :=
  by rfl

@[simp] theorem coe_cmMapS_br {B : Type w} [BrouwerianSemilattice B] (b : B) :
    (cmMapS_br B b : Set (@CmPoset brouwerianLanguage B (brouwerianStructure B))) =
      @cmMapSSet brouwerianLanguage brouwerianOneTerm B (brouwerianStructure B) b := by rfl

/-- Canonical order isomorphism `CmPoset brouwerianLanguage B ≃o CmPoset hilbertLanguage B`. -/
def cmPosetReductOrderIso (B : Type w) [BrouwerianSemilattice B] :
    @CmPoset brouwerianLanguage B (brouwerianStructure B) ≃o
      @CmPoset hilbertLanguage B (@hilbertStructure B BrouwerianSemilattice.toHilbertAlgebra) :=
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := hilbertStructure B; let _ := brouwerianStructure B
  let e : brouwerianLanguage.Congruence B ≃o hilbertLanguage.Congruence B :=
    (localBrouwerianFilterOrderIsoCongruence B).symm.trans (hilbertFilterOrderIsoCongruence B)
  { toFun := fun μ ↦ ⟨e μ.1, e.isCompletelyMeetIrred_iff.mpr μ.2⟩
    invFun := fun ν ↦ ⟨e.symm ν.1, e.symm.isCompletelyMeetIrred_iff.mpr ν.2⟩
    left_inv := fun μ ↦ Subtype.ext (e.symm_apply_apply μ.1)
    right_inv := fun ν ↦ Subtype.ext (e.apply_symm_apply ν.1)
    map_rel_iff' := fun {_ _} ↦ e.le_iff_le }

private lemma mem_cmMapS_br_iff_mem_cmMapS {B : Type w} [BrouwerianSemilattice B] (b : B)
    (μ : @CmPoset brouwerianLanguage B (brouwerianStructure B)) :
    μ ∈ cmMapS_br B b ↔
      @cmPosetReductOrderIso B _ μ ∈ @cmMapS B BrouwerianSemilattice.toHilbertAlgebra b := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := hilbertStructure B; let _ := brouwerianStructure B
  let e : brouwerianLanguage.Congruence B ≃o hilbertLanguage.Congruence B :=
    (localBrouwerianFilterOrderIsoCongruence B).symm.trans (hilbertFilterOrderIsoCongruence B)
  have he_pri (x : B) :
      e (Congruence.principal (L := brouwerianLanguage) (oneVal brouwerianOneTerm B) x) =
        Congruence.principal (L := hilbertLanguage) (oneVal hilbertOneTerm B) x := by
    dsimp [e]
    rw [oneVal_br B, oneVal_hi B, ← brouwerianFilterOrderIsoCongruence_principal x,
      OrderIso.symm_apply_apply, hilbertFilterOrderIsoCongruence_principal x]
  have he_cov : e (cmCover μ.1) = cmCover (e μ.1) := by
    rw [cmCover_def, cmCover_def, map_sInf]
    congr 1; ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨d, hd, hdc⟩ ↦ hdc ▸ e.lt_iff_lt.mpr hd,
      fun hc ↦ ⟨e.symm c, e.lt_iff_lt.mp (by simpa), e.apply_symm_apply c⟩⟩
  rw [mem_cmMapS_br_iff, mem_cmMapSSet_iff, mem_cmMapS_iff, mem_cmMapSSet_iff]
  change μ.1 ⊔ Congruence.principal (oneVal brouwerianOneTerm B) b = cmCover μ.1 ↔
    e μ.1 ⊔ Congruence.principal (oneVal hilbertOneTerm B) b = cmCover (e μ.1)
  rw [← e.apply_eq_iff_eq, map_sup, he_pri b, he_cov]

private lemma cmPosetReductOrderIso_cmMapS_br {B : Type w} [BrouwerianSemilattice B] (b : B) :
    (@cmMapS B BrouwerianSemilattice.toHilbertAlgebra b :
        Set (@CmPoset hilbertLanguage B (@hilbertStructure B
          BrouwerianSemilattice.toHilbertAlgebra))) =
      cmPosetReductOrderIso B ''
        (cmMapS_br B b : Set (@CmPoset brouwerianLanguage B (brouwerianStructure B))) := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  ext ν
  simp only [Set.mem_image, SetLike.mem_coe, mem_cmMapS_br_iff_mem_cmMapS]
  exact ⟨fun h ↦ ⟨(cmPosetReductOrderIso B).symm ν, by simpa using h, by simp⟩,
    fun ⟨μ, hμ, h⟩ ↦ h ▸ hμ⟩

/-- `cmMapS_br B` is injective on every Brouwerian semilattice `B`. -/
theorem cmMapS_br_injective (B : Type w) [BrouwerianSemilattice B] :
    Function.Injective (cmMapS_br B) := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  intro a b hab
  apply cmMapS_injective B
  apply SetLike.ext; intro ν
  change ν ∈ (cmMapS B a : Set _) ↔ ν ∈ (cmMapS B b : Set _)
  rw [cmPosetReductOrderIso_cmMapS_br a, cmPosetReductOrderIso_cmMapS_br b,
    congrArg SetLike.coe hab]

@[simp] theorem cmMapS_br_top (B : Type w) [BrouwerianSemilattice B] : cmMapS_br B ⊤ = ⊤ := by
  let _ := brouwerianStructure B
  apply SetLike.ext; intro μ
  rw [mem_cmMapS_br_iff, mem_cmMapSSet_iff]
  change (μ.1 ⊔ Congruence.principal (oneVal brouwerianOneTerm B) ⊤ = cmCover μ.1) ↔
    μ ∈ ((⊤ : AcAlg (CmPoset brouwerianLanguage B)) : Set _)
  rw [oneVal_br B, Congruence.principal_self, sup_bot_eq, AcAlg.coe_top,
    Set.mem_empty_iff_false, iff_false]
  exact (lt_cmCover μ).ne

@[simp] theorem cmMapS_br_himp {B : Type w} [BrouwerianSemilattice B] (a b : B) :
    cmMapS_br B (a ⇨ b) = cmMapS_br B a ⇨ cmMapS_br B b := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := hilbertStructure B; let _ := brouwerianStructure B
  apply SetLike.ext; intro μ
  have h1 := iff_of_eq (congrArg (fun C : AcAlg (CmPoset hilbertLanguage B) ↦
    cmPosetReductOrderIso B μ ∈ C) (cmMapS_himp (A := B) a b))
  simp only [AcAlg.mem_himp_iff] at h1
  change (cmPosetReductOrderIso B μ ∈ cmMapS B (a ⇨ b)) ↔ _ at h1
  rw [AcAlg.mem_himp_iff, mem_cmMapS_br_iff_mem_cmMapS, mem_cmMapS_br_iff_mem_cmMapS]
  refine h1.trans (and_congr Iff.rfl ⟨fun h ν hνa hμν ↦ ?_, fun h ν hνa hμν ↦ ?_⟩)
  · exact h (cmPosetReductOrderIso B ν) ((mem_cmMapS_br_iff_mem_cmMapS a ν).mp hνa)
      ((cmPosetReductOrderIso B).le_iff_le.mpr hμν)
  · exact h ((cmPosetReductOrderIso B).symm ν)
      ((mem_cmMapS_br_iff_mem_cmMapS a _).mpr (by simpa using hνa))
      ((cmPosetReductOrderIso B).le_iff_le.mp (by simpa using hμν))

@[simp] theorem cmMapS_br_inf {B : Type w} [BrouwerianSemilattice B] (a b : B) :
    cmMapS_br B (a ⊓ b) = cmMapS_br B a ⊓ cmMapS_br B b := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := brouwerianStructure B
  have hpri_inf :
      Congruence.principal (L := brouwerianLanguage) (oneVal brouwerianOneTerm B) (a ⊓ b) =
        Congruence.principal (L := brouwerianLanguage) (oneVal brouwerianOneTerm B) a ⊔
          Congruence.principal (L := brouwerianLanguage) (oneVal brouwerianOneTerm B) b := by
    rw [oneVal_br B, ← brouwerianFilterOrderIsoCongruence_principal (a ⊓ b),
      ← brouwerianFilterOrderIsoCongruence_principal a,
      ← brouwerianFilterOrderIsoCongruence_principal b, ← map_sup]
    congr 1; apply HilbertFilter.ext; intro x
    simp only [HilbertFilter.mem_sup_principal, HilbertFilter.mem_principal,
      BrouwerianSemilattice.toHilbertAlgebra_himp, BrouwerianSemilattice.toHilbertAlgebra_top,
      BrouwerianSemilattice.himp_eq_top_iff]
    exact (BrouwerianSemilattice.le_himp_iff a b x).symm
  apply SetLike.ext; intro μ
  rw [AcAlg.mem_inf_iff]
  change μ ∈ cmMapS_br B (a ⊓ b) ↔
    Maximal (fun x ↦ x ∈ (cmMapS_br B a : Set _) ∪ (cmMapS_br B b : Set _)) μ
  rw [mem_cmMapS_br_iff, mem_cmMapSSet_iff, hpri_inf]
  constructor
  · intro hμ
    have hμ_mem : μ ∈ cmMapS_br B a ∨ μ ∈ cmMapS_br B b := by
      by_contra hno; rw [not_or] at hno
      have h_eq_self (z : B)
          (hz : Congruence.principal (L := brouwerianLanguage) (oneVal brouwerianOneTerm B) z ≤
            Congruence.principal (L := brouwerianLanguage) (oneVal brouwerianOneTerm B) a ⊔
              Congruence.principal (L := brouwerianLanguage) (oneVal brouwerianOneTerm B) b)
          (hno_z : μ ∉ cmMapS_br B z) :
          μ.1 ⊔ Congruence.principal (L := brouwerianLanguage) (oneVal brouwerianOneTerm B) z =
            μ.1 := by
        by_contra hne
        have hlt : μ.1 <
            μ.1 ⊔ Congruence.principal (L := brouwerianLanguage) (oneVal brouwerianOneTerm B) z :=
          lt_of_le_of_ne le_sup_left (Ne.symm hne)
        have hsup := sup_le (lt_cmCover μ).le (hz.trans ((le_sup_right : _ ≤ _ ⊔ _).trans_eq hμ))
        exact hno_z ((mem_cmMapS_br_iff.trans (mem_cmMapSSet_iff _ _)).mpr
          (le_antisymm hsup (cmCover_le_of_lt hlt)))
      have heq : μ.1 ⊔ (Congruence.principal (oneVal brouwerianOneTerm B) a ⊔
          Congruence.principal (oneVal brouwerianOneTerm B) b) = μ.1 := by
        rw [← sup_assoc, h_eq_self a le_sup_left hno.1, h_eq_self b le_sup_right hno.2]
      rw [hμ] at heq; exact (lt_cmCover μ).ne' heq
    refine ⟨hμ_mem, fun ν hν hμν ↦ ?_⟩
    by_cases heq : μ = ν
    · exact heq.ge
    · have hpri_le : Congruence.principal (oneVal brouwerianOneTerm B) a ⊔
          Congruence.principal (oneVal brouwerianOneTerm B) b ≤ ν.1 :=
        (le_sup_right.trans_eq hμ).trans
          (cmCover_le_of_lt (lt_of_le_of_ne hμν fun h ↦ heq (Subtype.ext h)))
      rcases hν with hνa | hνb
      · have hsup : ν.1 ⊔ Congruence.principal (oneVal brouwerianOneTerm B) a = ν.1 :=
          sup_eq_left.mpr (le_sup_left.trans hpri_le)
        rw [SetLike.mem_coe, mem_cmMapS_br_iff, mem_cmMapSSet_iff, hsup] at hνa
        exact absurd hνa (lt_cmCover ν).ne
      · have hsup : ν.1 ⊔ Congruence.principal (oneVal brouwerianOneTerm B) b = ν.1 :=
          sup_eq_left.mpr (le_sup_right.trans hpri_le)
        rw [SetLike.mem_coe, mem_cmMapS_br_iff, mem_cmMapSSet_iff, hsup] at hνb
        exact absurd hνb (lt_cmCover ν).ne
  · rintro ⟨hμ_mem, hmax⟩
    have hstep (x y : B) (hx : μ ∈ cmMapS_br B x)
        (hy_max : ∀ ν : CmPoset brouwerianLanguage B, ν ∈ cmMapS_br B y → μ ≤ ν → ν ≤ μ) :
        μ.1 ⊔ (Congruence.principal (oneVal brouwerianOneTerm B) x ⊔
          Congruence.principal (oneVal brouwerianOneTerm B) y) = cmCover μ.1 := by
      rw [mem_cmMapS_br_iff, mem_cmMapSSet_iff] at hx
      rw [← sup_assoc, hx]
      refine le_antisymm (sup_le le_rfl (Congruence.principal_le_iff.mpr ?_)) le_sup_left
      by_contra hnot
      obtain ⟨ν, hcovν, hνy⟩ := exists_cm_ge_mem_cmMapSSet brouwerianOneTerm hnot
      have hlt : μ < ν := Subtype.mk_lt_mk.mpr (lt_of_lt_of_le (lt_cmCover μ) hcovν)
      exact hlt.not_ge (hy_max ν hνy hlt.le)
    rcases hμ_mem with hμa | hμb
    · exact hstep a b hμa fun ν hνb ↦ hmax (Or.inr hνb)
    · rw [sup_comm (a := Congruence.principal (oneVal brouwerianOneTerm B) a)]
      exact hstep b a hμb fun ν hνa ↦ hmax (Or.inl hνa)

/-- **Theorem `thm:mono` (Brouwerian semilattice case)**: injective embedding
`B ↪[brouwerianLanguage] AcAlg (CmPoset brouwerianLanguage B)`. -/
noncomputable def cmMapSEmbedding_br (B : Type w) [BrouwerianSemilattice B] :
    let _ : brouwerianLanguage.Structure B := brouwerianStructure B
    let _ : brouwerianLanguage.Structure (AcAlg (CmPoset brouwerianLanguage B)) :=
      acBrouwerianStr _
    B ↪[brouwerianLanguage] AcAlg (CmPoset brouwerianLanguage B) :=
  let _ := brouwerianStructure B
  let _ := acBrouwerianStr (CmPoset brouwerianLanguage B)
  ⟨⟨cmMapS_br B, cmMapS_br_injective B⟩, fun {_} f xs ↦ by
    cases f; exacts [cmMapS_br_top B, cmMapS_br_inf (xs 0) (xs 1), cmMapS_br_himp (xs 0) (xs 1)],
   fun r _ ↦ isEmptyElim r⟩

/-- **Theorem `thm:repres` (part 1)**: for any finite Hilbert algebra `A`, `cmMapS A` maps
`irrElements A` onto the singleton antichains of `CmPoset hilbertLanguage A`. -/
theorem thm_repres_singleton (A : Type w) [HilbertAlgebra A] [Finite A] :
    cmMapS A '' irrElements A =
      {C : AcAlg (@CmPoset hilbertLanguage A (hilbertStructure A)) |
        ∃ μ : @CmPoset hilbertLanguage A (hilbertStructure A), C = AcAlg.singleton μ} := by
  let _ := hilbertStructure A
  let _ : DistribLattice (hilbertLanguage.Congruence A) :=
    { (inferInstance : Lattice (hilbertLanguage.Congruence A)) with
      le_sup_inf := hilbertCongr_le_sup_inf A }
  have hsingle : ∀ a ∈ irrElements A, ∃ μ : CmPoset hilbertLanguage A,
      cmMapS A a = AcAlg.singleton μ := fun a ha ↦ by
    have hnot : ¬ (⊥ : hilbertLanguage.Congruence A) (oneVal hilbertOneTerm A) a := by
      rw [Congruence.bot_rel, oneVal_hi A]; exact (ne_top_of_mem_irrElements ha).symm
    obtain ⟨μ, _, hμa⟩ := exists_cm_ge_mem_cmMapSSet hilbertOneTerm hnot
    refine ⟨μ, SetLike.ext fun ν ↦ ?_⟩
    rw [AcAlg.mem_singleton_iff, mem_cmMapS_iff]
    refine ⟨fun hνa ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ hμa⟩
    have hnot_le : ¬ μ ≤ ν := fun h ↦ cmPoset_isAntichain_cmMapSSet _ a hμa hνa (Ne.symm hne) h
    have hlt : ν.1 < ν.1 ⊔ μ.1 := lt_of_le_of_ne le_sup_left fun h ↦
      hnot_le ((le_sup_right : μ.1 ≤ ν.1 ⊔ μ.1).trans_eq h.symm)
    let θa := Congruence.principal (L := hilbertLanguage) (oneVal hilbertOneTerm A) a
    have hθ_le : θa ≤ ν.1 ⊔ μ.1 :=
      (le_sup_right.trans_eq ((mem_cmMapSSet_iff _ _).mp hνa)).trans (cmCover_le_of_lt hlt)
    have hlt_μ : θa ⊓ μ.1 < θa := lt_of_le_of_ne inf_le_left fun h ↦ by
      have hcov : μ.1 ⊔ θa = μ.1 := sup_eq_left.mpr (h ▸ inf_le_right)
      rw [(mem_cmMapSSet_iff _ _).mp hμa] at hcov; exact (lt_cmCover μ).ne' hcov
    have hlt_ν : θa ⊓ ν.1 < θa := lt_of_le_of_ne inf_le_left fun h ↦ by
      have hcov : ν.1 ⊔ θa = ν.1 := sup_eq_left.mpr (h ▸ inf_le_right)
      rw [(mem_cmMapSSet_iff _ _).mp hνa] at hcov; exact (lt_cmCover ν).ne' hcov
    have hdistrib : θa = (θa ⊓ ν.1) ⊔ (θa ⊓ μ.1) := by rw [← inf_sup_left, inf_eq_left.mpr hθ_le]
    have h12 := (thm_irreducible_charact_hi (ne_top_of_mem_irrElements ha)).out 1 2
    have hSup : SupIrred θa := by simpa only [θa, oneVal_hi A] using h12.mp ha
    rcases hSup.2 hdistrib.symm with h1 | h2
    exacts [hlt_ν.ne h1, hlt_μ.ne h2]
  ext C; constructor
  · rintro ⟨a, ha, rfl⟩; exact hsingle a ha
  · rintro ⟨μ, rfl⟩
    let _ := congruence_finite_of_finite hilbertLanguage A
    let T : Set (hilbertLanguage.Congruence A) := {α | α ≤ cmCover μ.1 ∧ ¬ α ≤ μ.1}
    have hTne : T.toFinite.toFinset.Nonempty :=
      ⟨cmCover μ.1, (Set.Finite.mem_toFinset _).mpr ⟨le_rfl, (lt_cmCover μ).not_ge⟩⟩
    obtain ⟨α₀, hα₀min⟩ := Finset.exists_minimal hTne
    have hα₀T := (Set.Finite.mem_toFinset _).mp hα₀min.1
    have hα₀Sup : SupIrred α₀ := by
      rw [supIrred_iff_ne_bot_and_forall]
      refine ⟨fun hbot ↦ hα₀T.2 (hbot ▸ bot_le), fun α₁ α₂ h12 ↦ ?_⟩
      by_cases h1 : α₁ ≤ μ.1
      · have h2T : α₂ ∈ T.toFinite.toFinset := (Set.Finite.mem_toFinset _).mpr
          ⟨(le_sup_right.trans_eq h12).trans hα₀T.1, fun h2 ↦ hα₀T.2 (h12 ▸ sup_le h1 h2)⟩
        right; exact le_antisymm (le_sup_right.trans_eq h12)
          (hα₀min.2 h2T (le_sup_right.trans_eq h12))
      · have h1T : α₁ ∈ T.toFinite.toFinset := (Set.Finite.mem_toFinset _).mpr
          ⟨(le_sup_left.trans_eq h12).trans hα₀T.1, h1⟩
        left; exact le_antisymm (le_sup_left.trans_eq h12)
          (hα₀min.2 h1T (le_sup_left.trans_eq h12))
    obtain ⟨a, ha, rfl⟩ := exists_principal_of_supIrred_hilbert hα₀Sup
    have hμa : μ ∈ cmMapS A a := by
      rw [mem_cmMapS_iff, mem_cmMapSSet_iff, oneVal_hi A]
      have hlt : μ.1 < μ.1 ⊔ Congruence.principal (⊤ : A) a :=
        lt_of_le_of_ne le_sup_left fun h ↦ hα₀T.2 ((le_sup_right : _ ≤ μ.1 ⊔ _).trans_eq h.symm)
      exact le_antisymm (sup_le (lt_cmCover μ).le hα₀T.1) (cmCover_le_of_lt hlt)
    obtain ⟨ν, hν⟩ := hsingle a ha
    have hμν : μ = ν := AcAlg.mem_singleton_iff.mp (hν ▸ hμa)
    exact ⟨a, ha, hμν ▸ hν⟩

private lemma exists_cmMapS_br_eq_singleton {B : Type w} [BrouwerianSemilattice B] [Finite B]
    (μ : @CmPoset brouwerianLanguage B (brouwerianStructure B)) :
    ∃ b : B, cmMapS_br B b = AcAlg.singleton μ := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := hilbertStructure B
  have hmem : AcAlg.singleton (cmPosetReductOrderIso B μ) ∈ cmMapS B '' irrElements B := by
    rw [thm_repres_singleton B]; exact ⟨cmPosetReductOrderIso B μ, rfl⟩
  obtain ⟨b, _, hb⟩ := hmem
  refine ⟨b, SetLike.ext fun ν ↦ ?_⟩
  rw [AcAlg.mem_singleton_iff, mem_cmMapS_br_iff_mem_cmMapS]
  change cmPosetReductOrderIso B ν ∈ cmMapS B b ↔ ν = μ
  rw [hb, AcAlg.mem_singleton_iff, (cmPosetReductOrderIso B).injective.eq_iff]

/-- **Theorem `thm:mono` (part 3, finite Brouwerian case)**: for any finite Brouwerian
semilattice `B`, `cmMapS_br B` is surjective, giving
`B ≃[brouwerianLanguage] AcAlg (CmPoset brouwerianLanguage B)`. -/
theorem cmMapS_br_surjective (B : Type w) [BrouwerianSemilattice B] [Finite B] :
    Function.Surjective (cmMapS_br B) := by
  let _ := brouwerianStructure B
  let _ := cmPoset_finite_of_finite brouwerianLanguage B
  let _ := Classical.decEq (CmPoset brouwerianLanguage B)
  intro C
  choose f hf using exists_cmMapS_br_eq_singleton (B := B)
  let S := (C : Set (CmPoset brouwerianLanguage B)).toFinite.toFinset
  refine ⟨S.inf f, ?_⟩
  have hmap : ∀ s : Finset (CmPoset brouwerianLanguage B),
      cmMapS_br B (s.inf f) = s.inf (fun μ ↦ cmMapS_br B (f μ)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [cmMapS_br_top]
    | @insert x s hx ih => simp [cmMapS_br_inf, ih]
  rw [hmap S]; simp_rw [hf]
  exact AcAlg.eq_finset_inf_singleton C

/-- Explicit isomorphism `B ≃[brouwerianLanguage] AcAlg (CmPoset brouwerianLanguage B)` for finite
`B`. -/
noncomputable def thm_mono_fin_br (B : Type w) [BrouwerianSemilattice B] [Finite B] :
    let _ : brouwerianLanguage.Structure B := brouwerianStructure B
    let _ : brouwerianLanguage.Structure (AcAlg (CmPoset brouwerianLanguage B)) :=
      acBrouwerianStr _
    B ≃[brouwerianLanguage] AcAlg (CmPoset brouwerianLanguage B) :=
  let _ := brouwerianStructure B
  let _ := acBrouwerianStr (CmPoset brouwerianLanguage B)
  Language.Equiv.ofBijective (cmMapSEmbedding_br B).toHom
    ⟨cmMapS_br_injective B, cmMapS_br_surjective B⟩

private lemma irrElements_acAlg_eq_range_singleton (P : Type w) [PartialOrder P] :
    @irrElements (AcAlg P) Order.BrouwerianSemilattice.toHilbertAlgebra =
      Set.range AcAlg.singleton := by
  let _ : HilbertAlgebra (AcAlg P) := Order.BrouwerianSemilattice.toHilbertAlgebra
  ext C; constructor
  · intro hC
    have hne : C ≠ ⊤ := ne_top_of_mem_irrElements hC
    have hnonempty : (C : Set P).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ hne (by
      apply SetLike.ext; intro p
      rw [← SetLike.mem_coe, h, ← SetLike.mem_coe, AcAlg.coe_top])
    obtain ⟨μ, hμ⟩ := hnonempty
    have h13 := (thm_irreducible_charact_hi hne).out 1 3
    rcases h13.mp hC (AcAlg.singleton μ) with htop | hself
    · refine ⟨μ, SetLike.ext fun ν ↦ ?_⟩
      rw [AcAlg.mem_singleton_iff]
      refine ⟨fun h ↦ h ▸ hμ, fun hν ↦ by_contra fun hne_ν ↦ ?_⟩
      have hmem : ν ∈ AcAlg.singleton μ ⇨ C := by
        rw [AcAlg.mem_himp_iff]
        refine ⟨hν, fun x hx hle ↦ ?_⟩
        rw [AcAlg.mem_singleton_iff] at hx; subst hx
        exact hne_ν (C.toAntichain.isAntichain.eq hν hμ hle)
      rw [htop] at hmem
      exact (Set.mem_empty_iff_false ν).mp (AcAlg.coe_top (P := P) ▸ hmem)
    · exfalso
      have hnot : μ ∉ AcAlg.singleton μ ⇨ C := by simp [AcAlg.mem_himp_iff]
      rw [hself] at hnot; exact hnot hμ
  · rintro ⟨μ, rfl⟩
    have hne : AcAlg.singleton μ ≠ ⊤ := fun h ↦ by
      have : μ ∈ ((⊤ : AcAlg P) : Set P) := h ▸ AcAlg.mem_singleton_iff.mpr rfl
      rw [AcAlg.coe_top] at this; exact this
    have h13 := (thm_irreducible_charact_hi hne).out 1 3
    refine h13.mpr fun D ↦ ?_
    by_cases hμ : μ ∈ D ⇨ AcAlg.singleton μ
    · right; apply SetLike.ext; intro x
      rw [AcAlg.mem_himp_iff, AcAlg.mem_singleton_iff]
      exact ⟨fun hx ↦ hx.1, fun hx ↦ hx ▸ hμ⟩
    · left; apply SetLike.ext; intro x
      change x ∈ D ⇨ AcAlg.singleton μ ↔ x ∈ ((⊤ : AcAlg P) : Set P)
      rw [AcAlg.mem_himp_iff, AcAlg.mem_singleton_iff, AcAlg.coe_top, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨rfl, hnot⟩; exact hμ ((AcAlg.mem_himp_iff).mpr ⟨rfl, hnot⟩)

/-- **Theorem `thm:repres` (part 2)**: for any finite Hilbert algebra `A`, the congruence
lattices of `Ac(Cm(A))`, `Acm(Cm(A))`, and `A` are isomorphic. -/
theorem thm_repres_congruence_iso (A : Type w) [HilbertAlgebra A] [Finite A] :
    let P := @CmPoset hilbertLanguage A (hilbertStructure A)
    let _ := acHilbertStr P
    let _ := acBrouwerianStr P
    (∀ α : Setoid (AcAlg P),
      (∃ c : @Congruence hilbertLanguage (AcAlg P) (acHilbertStr P), c.toSetoid = α) ↔
        (∃ c : @Congruence brouwerianLanguage (AcAlg P) (acBrouwerianStr P), c.toSetoid = α)) ∧
    Nonempty (@Congruence hilbertLanguage (AcAlg P) (acHilbertStr P) ≃o
      @Congruence brouwerianLanguage (AcAlg P) (acBrouwerianStr P)) ∧
    Nonempty (@Congruence brouwerianLanguage (AcAlg P) (acBrouwerianStr P) ≃o
      @Congruence hilbertLanguage A (hilbertStructure A)) := by
  let _ := hilbertStructure A
  let P := CmPoset hilbertLanguage A
  let _ : HilbertAlgebra (AcAlg P) := Order.BrouwerianSemilattice.toHilbertAlgebra
  let _ := acHilbertStr P; let _ := acBrouwerianStr P
  have hPfin : Finite P := cmPoset_finite_of_finite hilbertLanguage A
  have hAcFin : Finite (AcAlg P) :=
    Finite.of_injective (fun C : AcAlg P ↦ (C : Set P)) SetLike.coe_injective
  let eHB : hilbertLanguage.Congruence (AcAlg P) ≃o brouwerianLanguage.Congruence (AcAlg P) :=
    (hilbertFilterOrderIsoCongruence (AcAlg P)).symm.trans
      (localBrouwerianFilterOrderIsoCongruence (AcAlg P))
  have hsetoid : ∀ α : Setoid (AcAlg P),
      (∃ c : hilbertLanguage.Congruence (AcAlg P), c.toSetoid = α) ↔
        (∃ c : brouwerianLanguage.Congruence (AcAlg P), c.toSetoid = α) := fun α ↦ by
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨eHB c, Setoid.ext fun x y ↦ ?_⟩
      change (localBrouwerianFilterOrderIsoCongruence (AcAlg P)
        ((hilbertFilterOrderIsoCongruence (AcAlg P)).symm c)) x y ↔ c x y
      rw [localBrouwerianFilterOrderIsoCongruence_rel, ← hilbertFilterOrderIsoCongruence_rel,
        (hilbertFilterOrderIsoCongruence (AcAlg P)).apply_symm_apply]
    · rintro ⟨c, rfl⟩
      refine ⟨eHB.symm c, Setoid.ext fun x y ↦ ?_⟩
      change (hilbertFilterOrderIsoCongruence (AcAlg P)
        ((localBrouwerianFilterOrderIsoCongruence (AcAlg P)).symm c)) x y ↔ c x y
      rw [hilbertFilterOrderIsoCongruence_rel, ← localBrouwerianFilterOrderIsoCongruence_rel,
        (localBrouwerianFilterOrderIsoCongruence (AcAlg P)).apply_symm_apply]
  have himg : cmMapS A '' (irrClosedSubstructure A : Set A) =
      (irrClosedSubstructure (AcAlg P) : Set (AcAlg P)) := by
    rw [coe_irrClosedSubstructure, coe_irrClosedSubstructure, irrClosedSet_def, irrClosedSet_def,
      Set.image_insert_eq, cmMapS_top, thm_repres_singleton A,
      irrElements_acAlg_eq_range_singleton P]
    congr 1; ext C
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact exists_congr fun _ ↦ eq_comm
  let f : irrClosedSubstructure A → irrClosedSubstructure (AcAlg P) := fun x ↦
    ⟨cmMapS A x.1, by rw [← SetLike.mem_coe, ← himg]; exact Set.mem_image_of_mem (cmMapS A) x.2⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun x y hxy ↦ Subtype.ext (cmMapS_injective A (congrArg Subtype.val hxy)),
     fun ⟨C, hC⟩ ↦ by
       obtain ⟨a, ha, rfl⟩ := (himg.symm ▸ hC : C ∈ cmMapS A '' (irrClosedSubstructure A : Set A))
       exact ⟨⟨a, ha⟩, rfl⟩⟩
  let eSkel : irrClosedSubstructure A ≃[hilbertLanguage] irrClosedSubstructure (AcAlg P) :=
    Language.Equiv.ofBijective
      ⟨f, fun {_} fn xs ↦ by
        cases fn
        · exact Subtype.ext (cmMapS_top A)
        · exact Subtype.ext (cmMapS_himp (xs 0).1 (xs 1).1),
       fun r _ ↦ isEmptyElim r⟩ hf_bij
  exact ⟨hsetoid, ⟨eHB⟩, ⟨eHB.symm.trans ((irrClosedSubstructureCongrOrderIso (AcAlg P)).trans
    (eSkel.congruenceOrderIso.symm.trans (irrClosedSubstructureCongrOrderIso A).symm))⟩⟩

private lemma exists_cmMapS_sdiff_list {A : Type w} [HilbertAlgebra A] [Finite A] (a : A) :
    ∀ ds : List (@CmPoset hilbertLanguage A (hilbertStructure A)), ds.Nodup →
      (∀ μ ∈ ds, μ ∈ cmMapS A a) →
      ∃ b : A, (cmMapS A b : Set _) = (cmMapS A a : Set _) \ {μ | μ ∈ ds} := by
  let _ := hilbertStructure A
  intro ds hnd hsub
  induction ds with
  | nil => exact ⟨a, by simp⟩
  | cons ν tl ih =>
    obtain ⟨b0, hb0⟩ := ih (List.nodup_cons.mp hnd).2
      fun μ hμ ↦ hsub μ (List.mem_cons_of_mem ν hμ)
    have hν_b0 : ν ∈ cmMapS A b0 := by
      rw [← SetLike.mem_coe, hb0]; exact ⟨hsub ν List.mem_cons_self, (List.nodup_cons.mp hnd).1⟩
    obtain ⟨c, _, hc⟩ := (thm_repres_singleton A ▸ ⟨ν, rfl⟩ :
      AcAlg.singleton ν ∈ cmMapS A '' irrElements A)
    refine ⟨c ⇨ b0, ?_⟩
    ext μ
    change μ ∈ cmMapS A (c ⇨ b0) ↔ μ ∈ (cmMapS A a : Set _) ∧ μ ∉ ν :: tl
    rw [cmMapS_himp, hc, AcAlg.mem_himp_iff]
    simp only [AcAlg.mem_singleton_iff, forall_eq]
    change μ ∈ (cmMapS A b0 : Set _) ∧ ¬ μ ≤ ν ↔ _
    rw [hb0]
    simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_ofPred_eq, List.mem_cons, not_or]
    exact ⟨fun ⟨⟨hμa, hμtl⟩, hnot⟩ ↦ ⟨hμa, fun h ↦ hnot (h ▸ le_rfl), hμtl⟩,
      fun ⟨hμa, hμν, hμtl⟩ ↦ ⟨⟨hμa, hμtl⟩, fun hle ↦ hμν
        ((cmMapS A b0).toAntichain.isAntichain.eq
          (AcAlg.mem_coe_antichain.mpr (by rw [← SetLike.mem_coe, hb0]; exact ⟨hμa, hμtl⟩))
          (AcAlg.mem_coe_antichain.mpr hν_b0) hle)⟩⟩

/-- **Theorem `thm:transit` (Hilbert algebra case)**: for any finite Hilbert algebra `A` and
`a : A`, every subset `L ⊆ S(a)` lies in the image of `S`. -/
theorem thm_transit_hi {A : Type w} [HilbertAlgebra A] [Finite A] (a : A)
    {L : Set (@CmPoset hilbertLanguage A (hilbertStructure A))}
    (hL : L ⊆ @cmMapSSet hilbertLanguage hilbertOneTerm A (hilbertStructure A) a) :
    ∃ b : A, (cmMapS A b : Set _) = L := by
  let _ := hilbertStructure A
  let _ := cmPoset_finite_of_finite hilbertLanguage A
  let D : Set (CmPoset hilbertLanguage A) := cmMapSSet hilbertLanguage hilbertOneTerm a \ L
  let ds := D.toFinite.toFinset.toList
  have hsub : ∀ μ ∈ ds, μ ∈ cmMapS A a := fun μ hμ ↦
    ((Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp hμ)).1
  obtain ⟨b, hb⟩ := exists_cmMapS_sdiff_list a ds (Finset.nodup_toList _) hsub
  refine ⟨b, hb.trans ?_⟩
  ext μ
  simp only [Set.mem_sdiff, SetLike.mem_coe, mem_cmMapS_iff, Set.mem_ofPred_eq, ds,
    Finset.mem_toList, Set.Finite.mem_toFinset, D, not_and, not_not]
  exact ⟨fun ⟨hμa, h⟩ ↦ h hμa, fun hμL ↦ ⟨hL hμL, fun _ ↦ hμL⟩⟩

/-- **Theorem `thm:transit` (Brouwerian semilattice case)**: for any finite Brouwerian
semilattice `B` and `b : B`, every subset `L ⊆ S(b)` lies in the image of `S`. -/
theorem thm_transit_br {B : Type w} [BrouwerianSemilattice B] [Finite B] (b : B)
    {L : Set (@CmPoset brouwerianLanguage B (brouwerianStructure B))}
    (hL : L ⊆ @cmMapSSet brouwerianLanguage brouwerianOneTerm B (brouwerianStructure B) b) :
    ∃ c : B, (cmMapS_br B c : Set _) = L := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := hilbertStructure B; let _ := brouwerianStructure B
  let L' : Set (CmPoset hilbertLanguage B) := cmPosetReductOrderIso B '' L
  have hL' : L' ⊆ cmMapSSet hilbertLanguage hilbertOneTerm b := by
    rintro ν ⟨μ, hμ, rfl⟩
    rw [← mem_cmMapS_iff, ← mem_cmMapS_br_iff_mem_cmMapS]
    exact hL hμ
  obtain ⟨c, hc⟩ := thm_transit_hi b hL'
  refine ⟨c, Set.image_injective.mpr (cmPosetReductOrderIso B).injective ?_⟩
  rw [← cmPosetReductOrderIso_cmMapS_br c, hc]

end Representation

end Papers.arxiv_2607_18852
