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
public import Papers.arxiv_2607_18852.AntichainRepresentation
public import Papers.arxiv_2607_18852.LayerPoset

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Zero-Expanded Layer Poset (`arXiv:2607.18852v1`)

Formalizes the layer-poset construction of Section 7 (`\label{sec:zero}`) of Kowalski and
Słomczyńska, *A generic construction of free algebras in varieties of Hilbert algebras and
Brouwerian semilattices* (`arXiv:2607.18852v1`), over canonical `Mathlib` and `PaperLib` carriers
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `lem_P1_ho`, `mastingBot`, `Masting.zero_imp`, `masting_quot_equiv_of_cm_ho`,
  `lem_layers_gen_ho`, `lem_layers_ho`: layer `P_1(n)` (`2^n`) and inductive layers (`n + 1`).

## Source correspondence

Section 7 (`lem:P1-with-0` and `lem:layers` for `Ho`) in
`free-hilbert-algebras-final.tex` (`arXiv:2607.18852v1`).
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra HilbertFilter ThreeVHilbert)

/-! ### Local Helpers -/

section Helpers

private lemma structure_ext {L : Language.{u, v}} {A : Type w} [L.IsAlgebraic]
    {s₁ s₂ : L.Structure A} (h : ∀ {n} (f : L.Functions n) x, s₁.funMap f x = s₂.funMap f x) :
    s₁ = s₂ := by
  cases s₁; cases s₂; congr <;> [funext n f x; funext n r]; exacts [h f x, isEmptyElim r]

private lemma oneVal_hi (A : Type w) [HilbertAlgebra A] :
    @oneVal hilbertLanguage hilbertOneTerm A (hilbertStructure A) = ⊤ :=
  let _ := hilbertStructure A; (oneVal_def _ _).trans (realize_hilbertOneTerm _)

private lemma oneVal_ho (A : Type w) [HilbertAlgebra A] [Bot A] :
    @oneVal hilbertZeroLanguage hilbertZeroOneTerm A (hilbertZeroStructure A) = ⊤ :=
  let _ := hilbertZeroStructure A; (oneVal_def _ _).trans (realize_hilbertZeroOneTerm _)

private lemma oneVal_reduct_eq_ho (M : Type w) [hilbertZeroLanguage.Structure M] :
    @oneVal hilbertLanguage hilbertOneTerm M (hilbertZeroToHilbertStr M) =
      @oneVal hilbertZeroLanguage hilbertZeroOneTerm M _ := by
  let _ := hilbertZeroToHilbertStr M
  rw [oneVal_def, hilbertOneTerm_def, oneVal_def, hilbertZeroOneTerm_def]
  exact Term.realize_constants.trans <| (congrArg (Structure.funMap (L := hilbertZeroLanguage)
    (HilbertZeroOp.one : hilbertZeroLanguage.Functions 0)) (Subsingleton.elim _ _)).trans
    Term.realize_constants.symm

private def congrStructureOrderIso {L : Language.{u, v}} {Q : Type w} {s₁ s₂ : L.Structure Q}
    (h : s₁ = s₂) : @Congruence L Q s₁ ≃o @Congruence L Q s₂ := by
  subst h; exact OrderIso.refl _

@[reducible] private def conToHi (A : Type w) [hilbertZeroLanguage.Structure A]
    (c : hilbertZeroLanguage.Congruence A) :
    @Congruence hilbertLanguage A (hilbertZeroToHilbertStr A) :=
  let _ := hilbertZeroToHilbertStr A
  ⟨c.toSetoid, fun {n} f {_ _} h ↦ match n, f with
    | 0, .one => c.fun_equiv (f := HilbertZeroOp.one) h
    | 2, .imp => c.fun_equiv (f := HilbertZeroOp.imp) h⟩

@[reducible] private def hoConToHi (A : Type w) [hilbertZeroLanguage.Structure A] :
    hilbertZeroLanguage.Congruence A ≃o
      @Congruence hilbertLanguage A (hilbertZeroToHilbertStr A) :=
  let _ := hilbertZeroToHilbertStr A
  { toFun := conToHi A
    invFun := fun c ↦ ⟨c.toSetoid, fun {n} f {x y} h ↦ match n, f with
      | 0, .one => c.fun_equiv (f := HilbertOp.one) h
      | 0, .zero => Subsingleton.elim x y ▸ c.refl _
      | 2, .imp => c.fun_equiv (f := HilbertOp.imp) h⟩
    left_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl
    right_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl, map_rel_iff' := Iff.rfl }

@[reducible] private def hoCmToHi (A : Type w) [hilbertZeroLanguage.Structure A] :
    CmPoset hilbertZeroLanguage A ≃o @CmPoset hilbertLanguage A (hilbertZeroToHilbertStr A) :=
  let _ := hilbertZeroToHilbertStr A; let e := hoConToHi A
  { toFun := fun μ ↦ ⟨e μ.1, e.isCompletelyMeetIrred_iff.mpr μ.2⟩
    invFun := fun μ ↦ ⟨e.symm μ.1, e.symm.isCompletelyMeetIrred_iff.mpr μ.2⟩
    left_inv := fun μ ↦ Subtype.ext (e.symm_apply_apply μ.1)
    right_inv := fun μ ↦ Subtype.ext (e.apply_symm_apply μ.1)
    map_rel_iff' := fun {a b} ↦ e.map_rel_iff (a := a.1) (b := b.1) }

private lemma isCompletelyMeetIrred_correspondence_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (c : L.Congruence M) (d : {d : L.Congruence M // c ≤ d}) :
    IsCompletelyMeetIrred (c.correspondence d) ↔ IsCompletelyMeetIrred d.1 := by
  refine ⟨fun hν ↦ ?_, fun hd ↦ ?_⟩
  · rw [isCompletelyMeetIrred_iff_lt_sInf] at hν ⊢
    refine lt_of_le_not_ge (le_sInf fun _ h ↦ h.le) fun hs ↦ hν.not_ge ?_
    rw [← c.correspondence.symm.le_iff_le, c.correspondence.symm_apply_apply]
    refine Subtype.coe_le_coe.mp (le_trans (le_sInf fun b (hb : d.1 < b) ↦ ?_) hs)
    have hlt := c.correspondence.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr hb : d < ⟨b, d.2.trans hb.le⟩)
    exact (c.correspondence.symm.monotone
      (sInf_le (s := {η | c.correspondence d < η}) hlt)).trans_eq
      (c.correspondence.symm_apply_apply _)
  · rw [isCompletelyMeetIrred_iff_lt_sInf] at hd ⊢
    have hc : c ≤ sInf {b : L.Congruence M | d.1 < b} := le_sInf fun _ hb ↦ d.2.trans hb.le
    refine lt_of_le_not_ge (le_sInf fun _ h ↦ h.le) fun hs ↦ hd.not_ge <|
      (Subtype.mk_le_mk (hx := hc) (hy := d.2)).mp <| c.correspondence.le_iff_le.mp <|
        le_trans (le_sInf fun η (hη : c.correspondence d < η) ↦ ?_) hs
    have hlt := c.correspondence.symm.lt_iff_lt.mpr hη
    rw [c.correspondence.symm_apply_apply] at hlt
    exact (c.correspondence.monotone (Subtype.mk_le_mk.mpr
      (sInf_le (Subtype.coe_lt_coe.mpr hlt)))).trans_eq
      (c.correspondence.apply_symm_apply η)

private lemma lt_iff_mem_of_cmCover_eq_iInf {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hd : IsDistribLattice (L.Congruence M)) [Finite (CmPoset L M)]
    {G : UpperSet (CmPoset L M)} (hGne : (G : Set (CmPoset L M)).Nonempty)
    {μ : CmPoset L M} (hcov : cmCover μ.1 = ⨅ ν ∈ (G : Set (CmPoset L M)), ν.1)
    (ν : CmPoset L M) : μ < ν ↔ ν ∈ G := ⟨fun hlt ↦ by
  classical
  have := Fintype.ofFinite (CmPoset L M); let _ := hd.toDistribLattice
  have hfin : ∀ t : Finset (CmPoset L M), (ht : t.Nonempty) →
      t.inf' ht (fun ρ ↦ ρ.1) ≤ ν.1 → ∃ ρ ∈ t, ρ.1 ≤ ν.1 := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => exact fun ht _ ↦ (Finset.not_nonempty_empty ht).elim
    | @insert a t' _ ih =>
      intro _ hle'; by_cases ht' : t'.Nonempty
      · rw [Finset.inf'_insert ht'] at hle'
        rcases ν.2.infIrred.2 (by rw [← sup_inf_right, sup_eq_right.mpr hle']) with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a t', le_sup_left.trans h1.le⟩
        · obtain ⟨ρ, hρ, hρν⟩ := ih ht' (le_sup_left.trans h2.le)
          exact ⟨ρ, Finset.mem_insert_of_mem hρ, hρν⟩
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ht'
        exact ⟨a, Finset.mem_singleton_self a, by simpa using hle'⟩
  obtain ⟨ρ, hρG, hρν⟩ := hfin (Set.toFinset (G : Set (CmPoset L M)))
    (Set.toFinset_nonempty.mpr hGne) (le_trans (le_iInf₂ fun b hb ↦ Finset.inf'_le
      (fun ρ : CmPoset L M ↦ ρ.1) (Set.mem_toFinset.mpr hb)) (hcov ▸ cmCover_def μ.1 ▸ sInf_le hlt))
  exact G.upper hρν (Set.mem_toFinset.mp hρG),
  fun hνG ↦ Subtype.mk_lt_mk.mpr (lt_of_lt_of_le (hcov ▸ lt_cmCover μ) (iInf₂_le ν hνG))⟩

end Helpers

/-! ### 1. First Layer `P_1(n)` for `V₀ ⊆ varHo` (`lem:P1-with-0`) -/

section LayerOneHo

/-- Canonical valuation `f_J : ULift (Fin n) → TwoHo` mapping `i ∈ J` to `1` and `i ∉ J` to `0`. -/
@[expose] noncomputable def fJHo {n : ℕ} (J : Set (Fin n)) (u : ULift.{w} (Fin n)) : TwoHo.{w} :=
  fJHi J u
theorem fJHo_def {n : ℕ} (J : Set (Fin n)) (u : ULift.{w} (Fin n)) :
    fJHo J u = fJHi J u := by rfl
@[simp] theorem fJHo_apply_mem {n : ℕ} {J : Set (Fin n)} {i : Fin n} (hi : i ∈ J) :
    fJHo J (ULift.up.{w} i) = TwoHi.one := fJHi_apply_mem hi
@[simp] theorem fJHo_apply_notMem {n : ℕ} {J : Set (Fin n)} {i : Fin n} (hi : i ∉ J) :
    fJHo J (ULift.up.{w} i) = TwoHi.zero := fJHi_apply_notMem hi

/-- Unique homomorphism `FreeHo V₀ n →[hilbertZeroLanguage] TwoHo` extending `fJHo`. -/
noncomputable def liftFJHo {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (hnt : ∃ A ∈ V₀, Nontrivial A)
    {n : ℕ} (J : Set (Fin n)) : FreeHo V₀ n →[hilbertZeroLanguage] TwoHo.{w} :=
  FreeAlgebra.liftOfMem (nontrivial_var_contains_two_ho hV₀ hV₀sub hnt) (fJHo J)

/-- Kernel congruence `μ_J = ker (liftFJHo J)` on `FreeHo V₀ n`. -/
noncomputable def muLayer1Ho (V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure))
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (hnt : ∃ A ∈ V₀, Nontrivial A)
    (n : ℕ) (J : Set (Fin n)) : hilbertZeroLanguage.Congruence (FreeHo V₀ n) :=
  Congruence.ker (liftFJHo hV₀ hV₀sub hnt J)

theorem muLayer1Ho_one_iot_iff {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (hnt : ∃ A ∈ V₀, Nontrivial A)
    {n : ℕ} (J : Set (Fin n)) (i : Fin n) :
    muLayer1Ho V₀ hV₀ hV₀sub hnt n J (oneVal hilbertZeroOneTerm (FreeHo V₀ n))
      (FreeAlgebra.iot V₀ (ULift.{w} (Fin n)) (ULift.up i)) ↔ i ∈ J := by
  classical
  rw [muLayer1Ho, Congruence.ker_rel, HomClass.map_oneVal, oneVal_ho TwoHo.{w}, TwoHi.top_eq_one,
    liftFJHo, FreeAlgebra.liftOfMem_iot]
  by_cases hi : i ∈ J <;> simp [fJHo_def, fJHi_def, hi, TwoHi.zero_ne_one.symm]

private lemma liftFJHo_surjective {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (hnt : ∃ A ∈ V₀, Nontrivial A)
    {n : ℕ} (J : Set (Fin n)) : Function.Surjective (liftFJHo hV₀ hV₀sub hnt J) := fun y ↦ by
  rcases TwoHi.eq_zero_or_one y with rfl | rfl
  · exact ⟨Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default,
      (liftFJHo hV₀ hV₀sub hnt J).map_fun HilbertZeroOp.zero default⟩
  · exact ⟨oneVal hilbertZeroOneTerm _, by rw [HomClass.map_oneVal, oneVal_ho TwoHo.{w},
      TwoHi.top_eq_one]⟩

/-- Every subset `J : Set (Fin n)` (including `Set.univ`) yields a completely meet-irreducible
congruence `muLayer1Ho J` of depth `1` (`lem:P1-with-0`). -/
theorem muLayer1Ho_isCompletelyMeetIrred {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (hnt : ∃ A ∈ V₀, Nontrivial A)
    {n : ℕ} {J : Set (Fin n)} : IsCompletelyMeetIrred (muLayer1Ho V₀ hV₀ hV₀sub hnt n J) :=
  muLayer1_isCompletelyMeetIrred_of_surj isSimpleStructure_twoHo
    (liftFJHo_surjective hV₀ hV₀sub hnt J)

theorem muLayer1Ho_mem_depthLayer_one {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (hnt : ∃ A ∈ V₀, Nontrivial A)
    {n : ℕ} [Fintype (CmPoset hilbertZeroLanguage (FreeHo V₀ n))] (J : Set (Fin n)) :
    (⟨muLayer1Ho V₀ hV₀ hV₀sub hnt n J, muLayer1Ho_isCompletelyMeetIrred hV₀ hV₀sub hnt⟩ :
      CmPoset hilbertZeroLanguage (FreeHo V₀ n)) ∈
      Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) 1 :=
  let _ := finite_freeAlgebra_ho hV₀ hV₀sub n
  muLayer1_mem_depthLayer_one_of_surj isSimpleStructure_twoHo (liftFJHo_surjective hV₀ hV₀sub hnt J)

theorem muLayer1Ho_inj {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (hnt : ∃ A ∈ V₀, Nontrivial A)
    (n : ℕ) : Function.Injective (muLayer1Ho V₀ hV₀ hV₀sub hnt n) := fun J₁ J₂ h ↦
  Set.ext fun i ↦ by rw [← muLayer1Ho_one_iot_iff hV₀ hV₀sub hnt J₁ i,
    ← muLayer1Ho_one_iot_iff hV₀ hV₀sub hnt J₂ i, h]

/-- **Lemma `lem:P1-with-0`**: for any nontrivial subvariety `V₀ ⊆ varHo`, `P_1(n)` consists
precisely of `muLayer1Ho J` for all subsets `J : Set (Fin n)`, and has cardinality `2 ^ n`. -/
theorem lem_P1_ho {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (hnt : ∃ A ∈ V₀, Nontrivial A)
    (n : ℕ) [Fintype (CmPoset hilbertZeroLanguage (FreeHo V₀ n))] :
    Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) 1 =
      {μ : CmPoset hilbertZeroLanguage (FreeHo V₀ n) |
        ∃ J : Set (Fin n), μ.1 = muLayer1Ho V₀ hV₀ hV₀sub hnt n J} ∧
    Nat.card (Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) 1) = 2 ^ n := by
  have _ := finite_freeAlgebra_ho hV₀ hV₀sub n
  have hFV := hV₀sub (freeAlgebra_mem_of_variety hV₀ n)
  have hset : Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) 1 =
      {μ : CmPoset hilbertZeroLanguage (FreeHo V₀ n) |
        ∃ J : Set (Fin n), μ.1 = muLayer1Ho V₀ hV₀ hV₀sub hnt n J} := by
    ext μ; refine ⟨fun hμ ↦ ?_, fun ⟨J, hμ⟩ ↦ ?_⟩
    · rw [Order.mem_depthLayer_iff, posetPointDepth_eq_one_iff_isSimpleStructure] at hμ
      obtain ⟨e⟩ := simple_varHo_equiv_twoHo (isEquationalVariety_varHo.quotient_mem hFV μ.1) hμ
      let φ : FreeHo V₀ n →[hilbertZeroLanguage] TwoHo.{w} := e.toHom.comp μ.1.quotMk
      let J : Set (Fin n) := {i | φ (FreeAlgebra.iot V₀ _ (ULift.up i)) = TwoHi.one}
      have hφ_eq : φ = liftFJHo hV₀ hV₀sub hnt J := FreeAlgebra.hom_ext fun u ↦ by
        rw [liftFJHo, FreeAlgebra.liftOfMem_iot]; by_cases hu : u.down ∈ J
        exacts [(fJHo_apply_mem hu).trans hu.symm |>.symm,
          (fJHo_apply_notMem hu).trans ((TwoHi.eq_zero_or_one _).resolve_right hu).symm |>.symm]
      exact ⟨J, by rw [muLayer1Ho, ← hφ_eq]; exact ((Congruence.ker_comp_of_injective
        e.toHom μ.1.quotMk e.injective).trans μ.1.ker_quotMk).symm⟩
    · exact (Subtype.ext hμ : μ = ⟨_, muLayer1Ho_isCompletelyMeetIrred hV₀ hV₀sub hnt⟩) ▸
        muLayer1Ho_mem_depthLayer_one hV₀ hV₀sub hnt J
  refine ⟨hset, ?_⟩; rw [hset]; classical
  refine (Nat.card_congr (Equiv.ofBijective
    (fun J : Set (Fin n) ↦ ⟨⟨muLayer1Ho V₀ hV₀ hV₀sub hnt n J,
      muLayer1Ho_isCompletelyMeetIrred hV₀ hV₀sub hnt⟩, ⟨J, rfl⟩⟩)
    ⟨fun J₁ J₂ h ↦ muLayer1Ho_inj hV₀ hV₀sub hnt n (congrArg (·.1.1) h),
      fun ⟨_, J, hμ⟩ ↦ ⟨J, Subtype.ext (Subtype.ext hμ.symm)⟩⟩)).symm.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]

end LayerOneHo

/-! ### 2. Zero-Expanded Masting and Inductive Layers `P_k(n)` (`lem:layers`) -/

section LayersHo

/-- Zero constant on `Masting A` given by `Masting.of (⊥ : A)`. -/
@[expose, instance_reducible]
def mastingBot {A : Type*} [Bot A] : Bot (Masting A) := ⟨Masting.of (⊥ : A)⟩
theorem mastingBot_def {A : Type*} [Bot A] :
    @Bot.bot (Masting A) mastingBot = Masting.of (⊥ : A) := by rfl

/-- If `⊥ ⇨ x = ⊤` in `A`, then `⊥ ⇨ y = ⊤` in `Masting A`. -/
theorem Masting.zero_imp {A : Type*} [HilbertAlgebra A] [Bot A]
    (hz : ∀ x : A, (⊥ : A) ⇨ x = ⊤) (y : Masting A) :
    let _ := mastingBot (A := A); (⊥ : Masting A) ⇨ y = ⊤ := by
  let _ := mastingBot (A := A); change Masting.of (⊥ : A) ⇨ y = ⊤
  rcases Masting.eq_top_or_exists_of y with rfl | ⟨b, rfl⟩
  exacts [HilbertAlgebra.himp_top _, Masting.of_himp_of_eq_top (hz b)]

/-- Canonical `Order.HilbertAlgebra` on `c.Quotient` when `Bundled.of M ∈ varHo`. -/
@[instance_reducible]
noncomputable def quotHilbertZeroAlgebra {M : Type w} [hilbertZeroLanguage.Structure M]
    (hM : Bundled.of (c := hilbertZeroLanguage.Structure) M ∈ varHo.{w})
    (c : hilbertZeroLanguage.Congruence M) : HilbertAlgebra c.Quotient :=
  @hilbertZeroAlgebraOfStructure c.Quotient c.instStructureQuotient
    (mem_varHo_iff.mp (isEquationalVariety_varHo.quotient_mem hM c))

/-- Canonical `Bot` on `c.Quotient` for `c : hilbertZeroLanguage.Congruence M`. -/
@[instance_reducible]
def quotHilbertZeroBot {M : Type w} [hilbertZeroLanguage.Structure M]
    (c : hilbertZeroLanguage.Congruence M) : Bot c.Quotient :=
  @hilbertZeroBotOfStructure c.Quotient c.instStructureQuotient

theorem hilbertZeroStructure_quotHilbertZeroAlgebra {M : Type w} [hilbertZeroLanguage.Structure M]
    (hM : Bundled.of (c := hilbertZeroLanguage.Structure) M ∈ varHo.{w})
    (c : hilbertZeroLanguage.Congruence M) :
    @hilbertZeroStructure c.Quotient (quotHilbertZeroAlgebra hM c) (quotHilbertZeroBot c) =
      c.instStructureQuotient :=
  structure_ext fun {n} f _ ↦ match n, f with
    | 0, .one | 0, .zero => congrArg (c.instStructureQuotient.funMap _) (Subsingleton.elim _ _)
    | 2, .imp => congrArg (c.instStructureQuotient.funMap _) (funext fun i ↦ by fin_cases i <;> rfl)

theorem quotHilbertZeroAlgebra_top {M : Type w} [hilbertZeroLanguage.Structure M]
    (hM : Bundled.of (c := hilbertZeroLanguage.Structure) M ∈ varHo.{w})
    (c : hilbertZeroLanguage.Congruence M) :
    @Top.top c.Quotient (quotHilbertZeroAlgebra hM c).toTop =
      @oneVal hilbertZeroLanguage hilbertZeroOneTerm c.Quotient c.instStructureQuotient := by
  let _ := quotHilbertZeroAlgebra hM c; let _ := quotHilbertZeroBot c
  have h1 := @oneVal_ho c.Quotient (quotHilbertZeroAlgebra hM c) (quotHilbertZeroBot c)
  rw [hilbertZeroStructure_quotHilbertZeroAlgebra hM c] at h1; exact h1.symm

/-- `Masting c.Quotient` lies in `varHo` for every congruence `c` of `M ∈ varHo`. -/
theorem mastingQuot_mem_varHo {M : Type w} [hilbertZeroLanguage.Structure M]
    (hM : Bundled.of (c := hilbertZeroLanguage.Structure) M ∈ varHo.{w})
    (c : hilbertZeroLanguage.Congruence M) :
    let _ := quotHilbertZeroAlgebra hM c; let _ := quotHilbertZeroBot c
    let _ := mastingBot (A := c.Quotient); let _ := hilbertZeroStructure (Masting c.Quotient)
    Bundled.of (c := hilbertZeroLanguage.Structure) (Masting c.Quotient) ∈ varHo.{w} := by
  let _ := quotHilbertZeroAlgebra hM c; let _ := quotHilbertZeroBot c
  let _ := mastingBot (A := c.Quotient); let _ := hilbertZeroStructure (Masting c.Quotient)
  have hZ := mem_varHo_iff.mp (isEquationalVariety_varHo.quotient_mem hM c)
  exact (@mem_varHo_iff ⟨Masting c.Quotient, _⟩).mpr
    ⟨HilbertAlgebra.himp_self, HilbertAlgebra.top_himp, HilbertAlgebra.himp_distrib,
     HilbertAlgebra.himp_comm_antisymm, Masting.zero_imp hZ.zero_imp⟩

private lemma not_rel_bot_of_ne_top {M : Type w} [hilbertZeroLanguage.Structure M]
    (hM : Bundled.of (c := hilbertZeroLanguage.Structure) M ∈ varHo.{w})
    {c : hilbertZeroLanguage.Congruence M} (hc : c ≠ ⊤) :
    ¬ c (oneVal hilbertZeroOneTerm M)
      (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default) := fun hrel ↦ by
  have hZ := mem_varHo_iff.mp hM
  have hone : oneVal hilbertZeroOneTerm M =
      Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one default := by
    rw [oneVal_def, hilbertZeroOneTerm_def]
    exact Term.realize_constants.trans (congrArg (Structure.funMap (L := hilbertZeroLanguage)
      (HilbertZeroOp.one : hilbertZeroLanguage.Functions 0)) (Subsingleton.elim _ _))
  have hall (x : M) : c (oneVal hilbertZeroOneTerm M) x := by
    have h := c.fun_equiv (f := HilbertZeroOp.imp) (x := ![oneVal hilbertZeroOneTerm M, x])
      (y := ![Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default, x])
      fun i ↦ by fin_cases i; exacts [hrel, c.refl x]
    change c (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
      ![oneVal hilbertZeroOneTerm M, x]) _ at h
    rw [hone, hZ.one_imp, hZ.zero_imp, ← hone] at h; exact c.symm h
  exact hc (eq_top_iff.mpr fun x y _ ↦ c.trans (c.symm (hall x)) (hall y))

private lemma quotHilbertAlgebra_reduct_eq {M : Type w} [hilbertZeroLanguage.Structure M]
    (hM : Bundled.of (c := hilbertZeroLanguage.Structure) M ∈ varHo.{w})
    (c : hilbertZeroLanguage.Congruence M) :
    @quotHilbertAlgebra M (hilbertZeroToHilbertStr M) (mem_varHi_hilbertZeroToHilbert hM)
      (hoConToHi M c) = quotHilbertZeroAlgebra hM c := by
  let _ := hilbertZeroToHilbertStr M; let c' := hoConToHi M c
  have hMhi := mem_varHi_hilbertZeroToHilbert hM
  let inst₁ := @quotHilbertAlgebra M (hilbertZeroToHilbertStr M) hMhi c'
  let inst₂ := quotHilbertZeroAlgebra hM c
  let _ := quotHilbertZeroBot c
  have hs₁ := @hilbertStructure_quotHilbertAlgebra M (hilbertZeroToHilbertStr M) hMhi c'
  have hs₂ := hilbertZeroStructure_quotHilbertZeroAlgebra hM c
  refine HilbertAlgebra.ext fun x y ↦ ?_
  obtain ⟨a, rfl⟩ := c'.quotMk_surjective x; obtain ⟨b, rfl⟩ := c'.quotMk_surjective y
  have h1 : @HImp.himp c'.Quotient inst₁.toHImp (c'.quotMk a) (c'.quotMk b) =
      c'.quotMk (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![a, b]) := by
    change (@hilbertStructure c'.Quotient inst₁).funMap
      (HilbertOp.imp : hilbertLanguage.Functions 2) ![c'.quotMk a, c'.quotMk b] = _
    rw [hs₁]
    have ha : ![c'.quotMk a, c'.quotMk b] = fun i ↦ c'.quotMk (![a, b] i) :=
      funext fun i ↦ by fin_cases i <;> rfl
    exact (congrArg (@Structure.funMap hilbertLanguage c'.Quotient c'.instStructureQuotient 2
      (HilbertOp.imp : hilbertLanguage.Functions 2)) ha).trans
      (c'.funMap_quotMk (HilbertOp.imp : hilbertLanguage.Functions 2) ![a, b])
  have h2 : @HImp.himp c.Quotient inst₂.toHImp (c.quotMk a) (c.quotMk b) =
      c.quotMk (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![a, b]) := by
    change (@hilbertZeroStructure c.Quotient inst₂ _).funMap
      (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2) ![c.quotMk a, c.quotMk b] = _
    rw [hs₂]
    have ha : ![c.quotMk a, c.quotMk b] = fun i ↦ c.quotMk (![a, b] i) :=
      funext fun i ↦ by fin_cases i <;> rfl
    exact (congrArg (c.instStructureQuotient.funMap
      (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2)) ha).trans
      (c.funMap_quotMk (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2) ![a, b])
  exact h1.trans h2.symm

private lemma eCon_cmCover {M : Type w} [hilbertZeroLanguage.Structure M]
    (c : hilbertZeroLanguage.Congruence M) :
    let _ := hilbertZeroToHilbertStr M; cmCover (hoConToHi M c) = hoConToHi M (cmCover c) := by
  let _ := hilbertZeroToHilbertStr M; let e := hoConToHi M
  change cmCover (e c) = e (cmCover c); rw [cmCover_def, cmCover_def, map_sInf]; congr 1; ext d
  exact ⟨fun hd ↦ ⟨e.symm d, e.lt_iff_lt.mp (by rwa [e.apply_symm_apply]), e.apply_symm_apply d⟩,
    fun ⟨a, ha, had⟩ ↦ had ▸ e.lt_iff_lt.mpr ha⟩

private lemma masting_equiv_transfer {M : Type w} [hilbertZeroLanguage.Structure M]
    (hM : Bundled.of (c := hilbertZeroLanguage.Structure) M ∈ varHo.{w})
    (μ : CmPoset hilbertZeroLanguage M) {γ : hilbertZeroLanguage.Congruence M}
    (hγ : γ = cmCover μ.1)
    {inst₁ inst₂ : HilbertAlgebra γ.Quotient} (hinst : inst₁ = inst₂)
    (htop_eq : @Top.top γ.Quotient inst₂.toTop =
      @oneVal hilbertZeroLanguage hilbertZeroOneTerm γ.Quotient γ.instStructureQuotient)
    (e_hi : let _ := hilbertZeroToHilbertStr M
      @Language.Equiv hilbertLanguage (conToHi M μ.1).Quotient (Masting γ.Quotient)
        (@Congruence.instStructureQuotient hilbertLanguage M (hilbertZeroToHilbertStr M)
          (conToHi M μ.1))
        (@hilbertStructure (Masting γ.Quotient) (@Masting.instHilbertAlgebra γ.Quotient inst₁)))
    (he_hi : let _ := hilbertZeroToHilbertStr M
      let _ := @hilbertStructure (Masting γ.Quotient) (@Masting.instHilbertAlgebra γ.Quotient inst₁)
      ∀ x : M, e_hi.toEquiv ((conToHi M μ.1).quotMk x) = by
        classical
        exact if μ.1 (oneVal hilbertZeroOneTerm M) x then ⊤
          else if γ (oneVal hilbertZeroOneTerm M) x then
            @Masting.op γ.Quotient inst₁.toTop else Masting.of (γ.quotMk x)) :
    let _ := inst₂; let _ := quotHilbertZeroBot γ; let _ := mastingBot (A := γ.Quotient)
    let _ := hilbertZeroStructure (Masting γ.Quotient)
    ∃ e : μ.1.Quotient ≃[hilbertZeroLanguage] Masting γ.Quotient, ∀ x : M, e (μ.1.quotMk x) = by
      classical
      exact if μ.1 (oneVal hilbertZeroOneTerm M) x then ⊤
        else if γ (oneVal hilbertZeroOneTerm M) x then Masting.op else Masting.of (γ.quotMk x) := by
  subst hinst hγ; let _ := inst₁; let _ := quotHilbertZeroBot (cmCover μ.1)
  let _ := mastingBot (A := (cmCover μ.1).Quotient)
  let _ := hilbertZeroStructure (Masting (cmCover μ.1).Quotient)
  let _ := hilbertZeroToHilbertStr M
  let _ := @hilbertStructure (Masting (cmCover μ.1).Quotient)
    (@Masting.instHilbertAlgebra (cmCover μ.1).Quotient inst₁)
  let cμ := conToHi M μ.1; let z₀ : M := Structure.funMap (L := hilbertZeroLanguage)
    HilbertZeroOp.zero default
  have he_zero : e_hi.toEquiv (cμ.quotMk z₀) = Masting.of ((cmCover μ.1).quotMk z₀) := by
    have hμz := not_rel_bot_of_ne_top hM μ.2.ne_top; rw [he_hi z₀]
    classical
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hμz]
    by_cases hγz : cmCover μ.1 (oneVal hilbertZeroOneTerm M) z₀
    · have htop : (cmCover μ.1).quotMk (oneVal hilbertZeroOneTerm M) =
          @Top.top (cmCover μ.1).Quotient inst₁.toTop :=
        (HomClass.map_oneVal (cmCover μ.1).quotMk hilbertZeroOneTerm).trans htop_eq.symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hγz h, Masting.op_def, Masting.of_def, ← htop,
        (cmCover μ.1).quotMk_eq_iff.mpr hγz]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hγz
  let qCast : μ.1.Quotient ≃ cμ.Quotient := Equiv.cast rfl
  let e₀ : μ.1.Quotient ≃ Masting (cmCover μ.1).Quotient := qCast.trans e_hi.toEquiv
  have he₀ (a : M) : e₀ (μ.1.quotMk a) = e_hi.toEquiv (cμ.quotMk a) := rfl
  refine ⟨⟨e₀, fun {n} fn xs ↦ match n, fn with
    | 0, .one => by
      have hxs : xs = fun i ↦ μ.1.quotMk (Fin.elim0 i) := Subsingleton.elim _ _
      have hq : Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one xs =
          μ.1.quotMk (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one Fin.elim0) :=
        hxs ▸ μ.1.funMap_quotMk HilbertZeroOp.one Fin.elim0
      have hc : e₀ (μ.1.quotMk (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one
            Fin.elim0)) =
          e_hi.toEquiv (cμ.quotMk ((hilbertZeroToHilbertStr M).funMap
            (HilbertOp.one : hilbertLanguage.Functions 0) Fin.elim0)) := rfl
      have hcm := congrArg e_hi.toEquiv (cμ.funMap_quotMk
        (HilbertOp.one : hilbertLanguage.Functions 0) Fin.elim0)
      have hmap : e_hi.toEquiv (@Structure.funMap hilbertLanguage cμ.Quotient
            cμ.instStructureQuotient 0 (HilbertOp.one : hilbertLanguage.Functions 0)
            (fun i ↦ cμ.quotMk (Fin.elim0 i))) =
          (⊤ : Masting (cmCover μ.1).Quotient) :=
        e_hi.map_fun (HilbertOp.one : hilbertLanguage.Functions 0) (fun i ↦ cμ.quotMk (Fin.elim0 i))
      have hrhs : (⊤ : Masting (cmCover μ.1).Quotient) =
          Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one (fun i ↦ e₀ (xs i)) := rfl
      exact (congrArg e₀ hq).trans (hc.trans (hcm.symm.trans (hmap.trans hrhs)))
    | 0, .zero => by
      have hxs : xs = fun i ↦ μ.1.quotMk (Fin.elim0 i) := Subsingleton.elim _ _
      have hq : Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero xs =
          μ.1.quotMk (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero Fin.elim0) :=
        hxs ▸ μ.1.funMap_quotMk HilbertZeroOp.zero Fin.elim0
      have hrhs : Masting.of ((cmCover μ.1).quotMk z₀) =
          Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero (fun i ↦ e₀ (xs i)) := by
        change Masting.of ((cmCover μ.1).quotMk z₀) = @Bot.bot _ mastingBot
        rw [mastingBot_def]; exact congrArg Masting.of (congrArg (cmCover μ.1).quotMk
          (congrArg (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero)
            (Subsingleton.elim _ _)))
      exact (congrArg e₀ hq).trans ((he₀ _).trans (he_zero.trans hrhs))
    | 2, .imp => by
      obtain ⟨x₀, hx₀⟩ := μ.1.quotMk_surjective (xs 0)
      obtain ⟨x₁, hx₁⟩ := μ.1.quotMk_surjective (xs 1)
      have hxs : xs = fun i ↦ μ.1.quotMk (![x₀, x₁] i) :=
        funext fun i ↦ by fin_cases i <;> [exact hx₀.symm; exact hx₁.symm]
      have hq : Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp xs =
          μ.1.quotMk (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![x₀, x₁]) :=
        hxs ▸ μ.1.funMap_quotMk HilbertZeroOp.imp ![x₀, x₁]
      have hc : e₀ (μ.1.quotMk (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
            ![x₀, x₁])) =
          e_hi.toEquiv (cμ.quotMk ((hilbertZeroToHilbertStr M).funMap
            (HilbertOp.imp : hilbertLanguage.Functions 2) ![x₀, x₁])) := rfl
      have hcm := congrArg e_hi.toEquiv (cμ.funMap_quotMk
        (HilbertOp.imp : hilbertLanguage.Functions 2) ![x₀, x₁])
      have hmap := e_hi.map_fun (HilbertOp.imp : hilbertLanguage.Functions 2)
        (fun i ↦ cμ.quotMk (![x₀, x₁] i))
      have h0 : e_hi.toEquiv (cμ.quotMk x₀) = e₀ (xs 0) :=
        (he₀ x₀).symm.trans (congrArg e₀ hx₀)
      have h1 : e_hi.toEquiv (cμ.quotMk x₁) = e₀ (xs 1) :=
        (he₀ x₁).symm.trans (congrArg e₀ hx₁)
      have hrhs : @Structure.funMap hilbertLanguage (Masting (cmCover μ.1).Quotient)
            (@hilbertStructure _ (@Masting.instHilbertAlgebra _ inst₁)) 2
            (HilbertOp.imp : hilbertLanguage.Functions 2)
            (e_hi ∘ fun i ↦ cμ.quotMk (![x₀, x₁] i)) =
          Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp (fun i ↦ e₀ (xs i)) := by
        change e_hi.toEquiv (cμ.quotMk x₀) ⇨ e_hi.toEquiv (cμ.quotMk x₁) = e₀ (xs 0) ⇨ e₀ (xs 1)
        rw [h0, h1]
      exact (congrArg e₀ hq).trans (hc.trans (hcm.symm.trans (hmap.trans hrhs))),
    fun r _ ↦ isEmptyElim r⟩, fun x ↦ (he₀ x).trans (he_hi x)⟩

theorem masting_quot_equiv_of_cm_ho {M : Type w} [hilbertZeroLanguage.Structure M]
    (hM : Bundled.of (c := hilbertZeroLanguage.Structure) M ∈ varHo.{w})
    (μ : CmPoset hilbertZeroLanguage M) :
    let γ := cmCover μ.1; let _ := quotHilbertZeroAlgebra hM γ; let _ := quotHilbertZeroBot γ
    let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
    ∃ e : μ.1.Quotient ≃[hilbertZeroLanguage] Masting γ.Quotient, ∀ x : M, e (μ.1.quotMk x) =
      let _ := Classical.propDecidable
      if μ.1 (oneVal hilbertZeroOneTerm M) x then ⊤
      else if γ (oneVal hilbertZeroOneTerm M) x then Masting.op else Masting.of (γ.quotMk x) := by
  dsimp only; let γ := cmCover μ.1; let _ := hilbertZeroToHilbertStr M
  have hP := @masting_quot_equiv_of_cm M (hilbertZeroToHilbertStr M)
    (mem_varHi_hilbertZeroToHilbert hM)
    ⟨hoConToHi M μ.1, (hoConToHi M).isCompletelyMeetIrred_iff.mpr μ.2⟩
  rw [eCon_cmCover μ.1] at hP; obtain ⟨e_hi, he_hi⟩ := hP
  refine masting_equiv_transfer hM μ rfl (quotHilbertAlgebra_reduct_eq hM γ)
    (quotHilbertZeroAlgebra_top hM γ) e_hi fun x ↦ ?_
  have hx := he_hi x
  rw [oneVal_reduct_eq_ho M] at hx
  exact hx

theorem freeAlgebra_mem_varHo {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (n : ℕ) :
    Bundled.of (c := hilbertZeroLanguage.Structure) (FreeHo V₀ n) ∈ varHo.{w} :=
  hV₀sub (freeAlgebra_mem_of_variety hV₀ n)

/-- `X_one c = {i : Fin n | c 1 x_i}` for a congruence `c` on `FreeHo V₀ n`. -/
def freeOneSetHo {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)} {n : ℕ}
    (c : hilbertZeroLanguage.Congruence (FreeHo V₀ n)) : Set (Fin n) :=
  {i : Fin n | c (oneVal hilbertZeroOneTerm (FreeHo V₀ n)) (FreeAlgebra.iot V₀ _ (ULift.up i))}

@[simp] theorem mem_freeOneSetHo_iff {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)} {n : ℕ}
    {c : hilbertZeroLanguage.Congruence (FreeHo V₀ n)} {i : Fin n} :
    i ∈ freeOneSetHo c ↔
      c (oneVal hilbertZeroOneTerm (FreeHo V₀ n)) (FreeAlgebra.iot V₀ _ (ULift.up i)) := Iff.rfl

/-- Generator map `f_L^G` on `ULift (Fin n)` into `Masting γ.Quotient`. -/
noncomputable def fLGHo {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)} {n : ℕ}
    (hF : Bundled.of (c := hilbertZeroLanguage.Structure) (FreeHo V₀ n) ∈ varHo.{w})
    (γ : hilbertZeroLanguage.Congruence (FreeHo V₀ n))
    (L : Set (Fin n)) (u : ULift.{w} (Fin n)) : Masting γ.Quotient :=
  let _ := Classical.propDecidable; let _ := quotHilbertZeroAlgebra hF γ
  if u.down ∈ L then ⊤ else if u.down ∈ freeOneSetHo γ then Masting.op
  else Masting.of (γ.quotMk (FreeAlgebra.iot V₀ _ u))

/-- Homomorphic extension `f̄_L^γ : FreeHo V₀ n →[hilbertZeroLanguage] Masting γ.Quotient`. -/
noncomputable def liftFLGHo {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)} {n : ℕ}
    (hF : Bundled.of (c := hilbertZeroLanguage.Structure) (FreeHo V₀ n) ∈ varHo.{w})
    (γ : hilbertZeroLanguage.Congruence (FreeHo V₀ n)) (L : Set (Fin n))
    (hMast : let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
      let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
      Bundled.of (c := hilbertZeroLanguage.Structure) (Masting γ.Quotient) ∈ V₀) :
    let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
    let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
    FreeHo V₀ n →[hilbertZeroLanguage] Masting γ.Quotient :=
  let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
  let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
  FreeAlgebra.liftOfMem (B := Masting γ.Quotient) hMast (fLGHo hF γ L)

@[simp] theorem liftFLGHo_iot {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)} {n : ℕ}
    (hF : Bundled.of (c := hilbertZeroLanguage.Structure) (FreeHo V₀ n) ∈ varHo.{w})
    (γ : hilbertZeroLanguage.Congruence (FreeHo V₀ n)) (L : Set (Fin n))
    (hMast : let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
      let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
      Bundled.of (c := hilbertZeroLanguage.Structure) (Masting γ.Quotient) ∈ V₀)
    (u : ULift.{w} (Fin n)) :
    liftFLGHo hF γ L hMast (FreeAlgebra.iot V₀ _ u) = fLGHo hF γ L u :=
  let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
  let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
  FreeAlgebra.liftOfMem_iot (B := Masting γ.Quotient) hMast (fLGHo hF γ L) u

/-- Next-layer congruence `μ_L^G = ker (f̄_L^G)` in `FreeHo V₀ n`. -/
noncomputable def muNextHo {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)} {n : ℕ}
    (hF : Bundled.of (c := hilbertZeroLanguage.Structure) (FreeHo V₀ n) ∈ varHo.{w})
    (G : UpperSet (CmPoset hilbertZeroLanguage (FreeHo V₀ n))) (L : Set (Fin n))
    (hMast : let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertZeroLanguage (FreeHo V₀ n))), μ.1
      let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
      let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
      Bundled.of (c := hilbertZeroLanguage.Structure) (Masting γ.Quotient) ∈ V₀) :
    hilbertZeroLanguage.Congruence (FreeHo V₀ n) :=
  let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertZeroLanguage (FreeHo V₀ n))), μ.1
  let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
  let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
  Congruence.ker (liftFLGHo hF γ L hMast)

private lemma liftFLGHo_surjective {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)} {n : ℕ}
    (hF : Bundled.of (c := hilbertZeroLanguage.Structure) (FreeHo V₀ n) ∈ varHo.{w})
    {γ : hilbertZeroLanguage.Congruence (FreeHo V₀ n)} {L : Set (Fin n)}
    (hLsub : L ⊆ freeOneSetHo γ) (hLne : L ≠ freeOneSetHo γ)
    (hMast : let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
      let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
      Bundled.of (c := hilbertZeroLanguage.Structure) (Masting γ.Quotient) ∈ V₀) :
    let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
    let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
    Function.Surjective (liftFLGHo hF γ L hMast) := by
  let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
  let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
  let _ := hilbertZeroToHilbertStr (FreeHo V₀ n); let _ := hilbertStructure (Masting γ.Quotient)
  let z₀ : FreeHo V₀ n := Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default
  let S : Set (FreeHo V₀ n) := insert z₀ (Set.range (FreeAlgebra.iot V₀ _))
  let T : hilbertZeroLanguage.Substructure (FreeHo V₀ n) :=
    ⟨(Substructure.closure hilbertLanguage S : Set _), fun {m} fn xs hxs ↦ match m, fn with
      | 0, .one => (Substructure.closure hilbertLanguage S).fun_mem HilbertOp.one xs hxs
      | 0, .zero => Subsingleton.elim xs default ▸ Substructure.subset_closure (Or.inl rfl)
      | 2, .imp => (Substructure.closure hilbertLanguage S).fun_mem HilbertOp.imp xs hxs⟩
  have hgen : Substructure.closure hilbertLanguage S = ⊤ := SetLike.ext' <| congrArg SetLike.coe <|
    eq_top_iff.mpr <| (FreeAlgebra.closure_range_iot V₀ _).symm.trans_le <|
      (Substructure.closure_le (S := T)).mpr fun _ hx ↦ Substructure.subset_closure (Or.inr hx)
  obtain ⟨i₀, hi₀γ, hi₀L⟩ : ∃ i₀ : Fin n, i₀ ∈ freeOneSetHo γ ∧ i₀ ∉ L := by
    by_contra h; push Not at h; exact hLne (Set.Subset.antisymm hLsub fun i hi ↦ h i hi)
  let φ' : @Hom hilbertLanguage (FreeHo V₀ n) (Masting γ.Quotient)
      (hilbertZeroToHilbertStr (FreeHo V₀ n)) (hilbertStructure (Masting γ.Quotient)) :=
    ⟨liftFLGHo hF γ L hMast, fun {m} fn xs ↦ match m, fn with
      | 0, .one => (liftFLGHo hF γ L hMast).map_fun HilbertZeroOp.one xs
      | 2, .imp => (liftFLGHo hF γ L hMast).map_fun HilbertZeroOp.imp xs, fun r _ ↦ isEmptyElim r⟩
  refine @liftFLG_surjective_core (FreeHo V₀ n) (hilbertZeroToHilbertStr _)
    (mem_varHi_hilbertZeroToHilbert hF) (hoConToHi _ γ) S hgen
    (hilbertStructure (Masting γ.Quotient))
    (congrArg (fun inst ↦ @hilbertStructure (Masting γ.Quotient)
      (@Masting.instHilbertAlgebra γ.Quotient inst)) (quotHilbertAlgebra_reduct_eq hF γ))
    φ' ⟨FreeAlgebra.iot V₀ _ (ULift.up i₀), by
      change liftFLGHo hF γ L hMast (FreeAlgebra.iot V₀ _ (ULift.up i₀)) = _
      rw [liftFLGHo_iot]; simp only [fLGHo, hi₀γ, hi₀L, ↓reduceIte]
      exact congrArg (fun inst ↦ @Masting.op _ inst.toTop)
        (quotHilbertAlgebra_reduct_eq hF γ).symm⟩ ?_
  rintro x (rfl | ⟨⟨i⟩, rfl⟩) hx
  · exact ⟨z₀, (liftFLGHo hF γ L hMast).map_fun HilbertZeroOp.zero default⟩
  · refine ⟨FreeAlgebra.iot V₀ _ (ULift.up i), ?_⟩
    change liftFLGHo hF γ L hMast (FreeAlgebra.iot V₀ _ (ULift.up i)) = _
    rw [liftFLGHo_iot]
    have hiγ : i ∉ freeOneSetHo γ := fun h ↦ hx (oneVal_reduct_eq_ho (FreeHo V₀ n) ▸ h)
    have hiL : i ∉ L := fun h ↦ hiγ (hLsub h); simp [fLGHo, hiL, hiγ]; rfl

private lemma freeOneSetHo_ne_of_cover {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    {n : ℕ} (hF : Bundled.of (c := hilbertZeroLanguage.Structure) (FreeHo V₀ n) ∈ varHo.{w})
    (μ : CmPoset hilbertZeroLanguage (FreeHo V₀ n))
    (γ : hilbertZeroLanguage.Congruence (FreeHo V₀ n)) (hγ : γ = cmCover μ.1) (hγ_ne : γ ≠ ⊤) :
    let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
    let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
    (freeOneSetHo μ.1 ≠ freeOneSetHo γ) ∧
      ∃ e : μ.1.Quotient ≃[hilbertZeroLanguage] Masting γ.Quotient, ∀ x, e (μ.1.quotMk x) =
        let _ := Classical.propDecidable
        if μ.1 (oneVal hilbertZeroOneTerm _) x then ⊤
        else if γ (oneVal hilbertZeroOneTerm _) x then Masting.op else Masting.of (γ.quotMk x) := by
  subst hγ; dsimp only; let γ := cmCover μ.1; let _ := quotHilbertZeroAlgebra hF γ
  let _ := quotHilbertZeroBot γ; let _ := mastingBot (A := γ.Quotient)
  let _ := hilbertZeroStructure (Masting γ.Quotient); let _ := hilbertStructure (Masting γ.Quotient)
  obtain ⟨e, he⟩ := masting_quot_equiv_of_cm_ho hF μ; refine ⟨fun heq ↦ ?_, e, he⟩
  have hbot_ne : (⊥ : Masting γ.Quotient) ≠ Masting.op := by
    rw [mastingBot_def, Masting.op_def.trans (Masting.of_def _).symm, ne_eq, Masting.of_inj,
      quotHilbertZeroAlgebra_top hF γ, ← HomClass.map_oneVal γ.quotMk hilbertZeroOneTerm]
    change ¬ γ.quotMk (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default) =
      γ.quotMk (oneVal hilbertZeroOneTerm (FreeHo V₀ n))
    rw [eq_comm, γ.quotMk_eq_iff]; exact not_rel_bot_of_ne_top hF hγ_ne
  let S : hilbertZeroLanguage.Substructure (Masting γ.Quotient) :=
    ⟨{y | y ≠ Masting.op}, fun {m} fn xs hxs ↦ match m, fn with
      | 0, .one => Masting.op_ne_top.symm | 0, .zero => hbot_ne
      | 2, .imp => hilbert_ne_op_closed' (isSubdirectlyIrreducible_masting_hilbert γ.Quotient)
          (isOpremum_masting_hilbert γ.Quotient) (xs 0) (xs 1) (hxs 0) (hxs 1)⟩
  have hle : Substructure.closure hilbertZeroLanguage (Set.range (FreeAlgebra.iot V₀ _)) ≤
      S.comap (e.toHom.comp μ.1.quotMk) := Substructure.closure_le.mpr (by
    rintro _ ⟨⟨i⟩, rfl⟩; change e (μ.1.quotMk (FreeAlgebra.iot V₀ _ (ULift.up i))) ≠ Masting.op
    rw [he, ← mem_freeOneSetHo_iff (c := μ.1), ← mem_freeOneSetHo_iff (c := γ)]
    classical
    by_cases h1 : i ∈ freeOneSetHo μ.1; · simp [h1, Masting.op_ne_top.symm]
    have h2 : i ∉ freeOneSetHo γ := fun h ↦ h1 (heq ▸ h); simp only [h1, h2, ↓reduceIte]
    intro heq_op; rw [Masting.op_def.trans (Masting.of_def _).symm, Masting.of_inj,
      quotHilbertZeroAlgebra_top hF γ, ← HomClass.map_oneVal γ.quotMk hilbertZeroOneTerm,
      eq_comm, γ.quotMk_eq_iff] at heq_op; exact h2 heq_op)
  rw [FreeAlgebra.closure_range_iot] at hle
  obtain ⟨x, hx⟩ := (e.surjective.comp μ.1.quotMk_surjective) (Masting.op : Masting γ.Quotient)
  exact (show Masting.op ∈ S from hx ▸ hle (Substructure.mem_top x)) rfl

/-- **Lemma `lem:layers-gen` (with zero)**: inductive characterization of layers `P_k(n)`
(`k ≥ 2`) and height bound `min (n + 1) (posetDepth (CmPoset _ F))` for `V₀ ⊆ varHo`. -/
theorem lem_layers_gen_ho {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (n : ℕ)
    [Fintype (CmPoset hilbertZeroLanguage (FreeHo V₀ n))] :
    let C := CmPoset hilbertZeroLanguage (FreeHo V₀ n)
    let hF := freeAlgebra_mem_varHo hV₀ hV₀sub n
    (∀ k : ℕ, 2 ≤ k →
      (∀ (G : UpperSet C) (L : Set (Fin n)),
        (G : Set C) ⊆ ⋃ r ∈ Finset.Icc 1 (k - 1), Order.depthLayer C r →
        ((G : Set C) ∩ Order.depthLayer C (k - 1)).Nonempty →
        let γ := ⨅ μ ∈ (G : Set C), μ.1; L ⊆ freeOneSetHo γ → L ≠ freeOneSetHo γ →
        (hMast : let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
          let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
          Bundled.of (c := hilbertZeroLanguage.Structure) (Masting γ.Quotient) ∈ V₀) →
        ∃ (hμ : IsCompletelyMeetIrred (muNextHo hF G L hMast)),
          Order.posetPointDepth (⟨muNextHo hF G L hMast, hμ⟩ : C) = k ∧
          cmCover (muNextHo hF G L hMast) = γ ∧ freeOneSetHo (muNextHo hF G L hMast) = L) ∧
      (∀ μ ∈ Order.depthLayer C k,
        let G : UpperSet C := ⟨{ν | μ < ν}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
        let γ := ⨅ ν ∈ (G : Set C), ν.1; let L := freeOneSetHo μ.1
        (G : Set C) ⊆ ⋃ r ∈ Finset.Icc 1 (k - 1), Order.depthLayer C r ∧
        ((G : Set C) ∩ Order.depthLayer C (k - 1)).Nonempty ∧
        L ⊆ freeOneSetHo γ ∧ L ≠ freeOneSetHo γ ∧
        (∀ ν : C, μ < ν → ∃ i : Fin n, i ∈ freeOneSetHo ν.1 ∧ i ∉ L) ∧
        ∃ (hMast : let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
          let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
          Bundled.of (c := hilbertZeroLanguage.Structure) (Masting γ.Quotient) ∈ V₀),
          μ.1 = muNextHo hF G L hMast)) ∧
    Order.posetDepth C ≤ n + 1 ∧
      (∀ r : ℕ, min (n + 1) (Order.posetDepth C) < r → Order.depthLayer C r = ∅) := by
  dsimp only; have hF := freeAlgebra_mem_varHo hV₀ hV₀sub n
  have hFV := freeAlgebra_mem_of_variety hV₀ n
  have hstep_sub : ∀ μ ν : CmPoset hilbertZeroLanguage (FreeHo V₀ n),
      μ < ν → freeOneSetHo μ.1 ⊂ freeOneSetHo ν.1 := fun μ ν hμν ↦
    ⟨fun _ hi ↦ hμν.le hi, fun hsub ↦ (freeOneSetHo_ne_of_cover hF μ _ rfl fun htop ↦
      ν.2.ne_top (top_unique (htop ▸ cmCover_le_of_lt hμν))).1 <| Set.Subset.antisymm
        (fun _ hi ↦ (lt_cmCover μ).le hi) fun _ hi ↦ hsub ((cmCover_le_of_lt hμν) hi)⟩
  have hdepth_le : Order.posetDepth (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) ≤ n + 1 := by
    refine csSup_le (Order.posetDepth_set_nonempty _) fun m ⟨_, f, hf⟩ ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm; · exact Nat.zero_le _
    classical
    let s (i : Fin m) : Finset (Fin n) := (freeOneSetHo (f i).1).toFinset
    have hlt : StrictMono s := fun i j hij ↦ Finset.ssubset_iff_subset_ne.mpr
      ⟨fun a ha ↦ Set.mem_toFinset.mpr ((hstep_sub _ _ (hf hij)).1 (Set.mem_toFinset.mp ha)),
        fun heq ↦ (hstep_sub _ _ (hf hij)).ne
          (Set.ext fun a ↦ by simpa [s] using Finset.ext_iff.mp heq a)⟩
    exact Nat.le_add_of_sub_le ((card_chain_ssubset_le s hlt hm).trans
      ((Finset.card_le_univ _).trans_eq (Finset.card_fin n)))
  refine ⟨fun k hk ↦ ⟨fun G L hG hGne hLsub hLne hMast ↦ ?_, fun μ hμ ↦ ?_⟩, hdepth_le,
    fun r hr ↦ Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_⟩
  · let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertZeroLanguage (FreeHo V₀ n))), μ.1
    let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
    let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
    let _ := hilbertZeroToHilbertStr (FreeHo V₀ n); let _ := hilbertStructure (Masting γ.Quotient)
    let ePos := hoCmToHi (FreeHo V₀ n); let eCon := hoConToHi (FreeHo V₀ n)
    have _ : Fintype (CmPoset hilbertLanguage (FreeHo V₀ n)) := Fintype.ofEquiv _ ePos.toEquiv
    let G' : UpperSet (CmPoset hilbertLanguage (FreeHo V₀ n)) :=
      ⟨ePos '' (G : Set _), fun _ ν hle ⟨a, ha, haν⟩ ↦
        ⟨ePos.symm ν, G.upper (ePos.le_iff_le.mp (by simpa [haν] using hle)) ha,
          ePos.apply_symm_apply ν⟩⟩
    have hG' : (G' : Set (CmPoset hilbertLanguage (FreeHo V₀ n))) ⊆
        ⋃ r ∈ Finset.Icc 1 (k - 1), Order.depthLayer _ r := by
      rintro _ ⟨a, ha, rfl⟩; obtain ⟨r, hr, har⟩ := Set.mem_iUnion₂.mp (hG ha)
      exact Set.mem_iUnion₂.mpr ⟨r, hr, Order.mem_depthLayer_iff.mpr
        ((orderIso_posetPointDepth ePos a).trans (Order.mem_depthLayer_iff.mp har))⟩
    have hG'ne : ((G' : Set (CmPoset hilbertLanguage (FreeHo V₀ n))) ∩
        Order.depthLayer _ (k - 1)).Nonempty :=
      let ⟨a, haG, had⟩ := hGne; ⟨ePos a, ⟨a, haG, rfl⟩, Order.mem_depthLayer_iff.mpr
        ((orderIso_posetPointDepth ePos a).trans (Order.mem_depthLayer_iff.mp had))⟩
    have hγ' : eCon γ = ⨅ ν ∈ (G' : Set (CmPoset hilbertLanguage (FreeHo V₀ n))), ν.1 := by
      change eCon (⨅ μ ∈ (G : Set (CmPoset hilbertZeroLanguage (FreeHo V₀ n))), μ.1) = _
      simp_rw [map_iInf]
      exact le_antisymm (le_iInf₂ fun ν ⟨μ, hμ, hμν⟩ ↦ hμν ▸ iInf₂_le μ hμ)
        (le_iInf₂ fun μ hμ ↦ iInf₂_le (ePos μ) ⟨μ, hμ, rfl⟩)
    let φ := liftFLGHo hF γ L hMast
    let φ' : @Hom hilbertLanguage (FreeHo V₀ n) (Masting γ.Quotient)
        (hilbertZeroToHilbertStr (FreeHo V₀ n)) (hilbertStructure (Masting γ.Quotient)) :=
      ⟨φ, fun {m} fn xs ↦ match m, fn with
        | 0, .one => φ.map_fun HilbertZeroOp.one xs
        | 2, .imp => φ.map_fun HilbertZeroOp.imp xs, fun r _ ↦ isEmptyElim r⟩
    have hinst := quotHilbertAlgebra_reduct_eq hF γ
    obtain ⟨hμ', hcov', _, hdepth'⟩ := @muNext_core_props (FreeHo V₀ n) (hilbertZeroToHilbertStr _)
      (mem_varHi_hilbertZeroToHilbert hF) _ k hk G' hG' hG'ne (eCon γ) hγ'
      (hilbertStructure (Masting γ.Quotient)) (congrArg (fun inst ↦
        @hilbertStructure (Masting γ.Quotient) (@Masting.instHilbertAlgebra _ inst)) hinst)
      φ' (liftFLGHo_surjective hF hLsub hLne hMast) fun c hc_top hc_op hc_of x ↦ by
        let _ : hilbertLanguage.Structure (Masting (eCon γ).Quotient) :=
          hilbertStructure (Masting γ.Quotient)
        let _ : hilbertZeroLanguage.Structure (Masting (eCon γ).Quotient) :=
          hilbertZeroStructure (Masting γ.Quotient)
        let _ : hilbertZeroLanguage.Structure (eCon γ).Quotient := γ.instStructureQuotient
        let c_ho : Masting γ.Quotient →[hilbertZeroLanguage] γ.Quotient :=
          ⟨fun y ↦ (c.toFun y : γ.Quotient), fun {m} fn xs ↦ match m, fn with
            | 0, .one => by
              have hxs : xs = Fin.elim0 := Subsingleton.elim _ _
              have h1 := c.map_fun' (HilbertOp.one : hilbertLanguage.Functions 0)
                (Fin.elim0 : Fin 0 → Masting (eCon γ).Quotient)
              have hq : @Structure.funMap hilbertLanguage (eCon γ).Quotient
                    (eCon γ).instStructureQuotient 0 HilbertOp.one
                    (fun i ↦ c.toFun (Fin.elim0 i)) =
                  @Structure.funMap hilbertZeroLanguage γ.Quotient γ.instStructureQuotient
                    0 HilbertZeroOp.one (fun i ↦ (c.toFun (xs i) : γ.Quotient)) := by
                have h2 := (eCon γ).funMap_quotMk (HilbertOp.one : hilbertLanguage.Functions 0)
                  (Fin.elim0 : Fin 0 → FreeHo V₀ n)
                have h3 := γ.funMap_quotMk (HilbertZeroOp.one : hilbertZeroLanguage.Functions 0)
                  (Fin.elim0 : Fin 0 → FreeHo V₀ n)
                rw [Subsingleton.elim (fun i ↦ c.toFun (Fin.elim0 i))
                    (fun i ↦ (eCon γ).quotMk (Fin.elim0 i)),
                  Subsingleton.elim (fun i ↦ (c.toFun (xs i) : γ.Quotient))
                    (fun i ↦ γ.quotMk (Fin.elim0 i)), h2, h3]
                rfl
              rw [hxs]
              exact h1.trans (hq.trans (congrArg (@Structure.funMap hilbertZeroLanguage γ.Quotient
                γ.instStructureQuotient 0 HilbertZeroOp.one) (Subsingleton.elim _ _)))
            | 0, .zero => by
              have hxs : xs = Fin.elim0 := Subsingleton.elim _ _
              rw [hxs]
              have hbot : c.toFun (Masting.of (⊥ : γ.Quotient)) = (⊥ : γ.Quotient) :=
                hc_of (⊥ : γ.Quotient)
              exact hbot.trans (congrArg (@Structure.funMap hilbertZeroLanguage γ.Quotient
                γ.instStructureQuotient 0 HilbertZeroOp.zero) (Subsingleton.elim _ _))
            | 2, .imp => by
              have h1 := c.map_fun' (HilbertOp.imp : hilbertLanguage.Functions 2) xs
              obtain ⟨a₀, ha₀⟩ := γ.quotMk_surjective (c.toFun (xs 0))
              obtain ⟨a₁, ha₁⟩ := γ.quotMk_surjective (c.toFun (xs 1))
              have hfa : (fun i ↦ c.toFun (xs i)) = fun i ↦ (eCon γ).quotMk (![a₀, a₁] i) :=
                funext fun i ↦ by fin_cases i <;> [exact ha₀.symm; exact ha₁.symm]
              have hfb : (fun i ↦ (c.toFun (xs i) : γ.Quotient)) =
                  fun i ↦ γ.quotMk (![a₀, a₁] i) :=
                funext fun i ↦ by fin_cases i <;> [exact ha₀.symm; exact ha₁.symm]
              have hq1 : @Structure.funMap hilbertLanguage (eCon γ).Quotient
                    (eCon γ).instStructureQuotient 2
                    (HilbertOp.imp : hilbertLanguage.Functions 2)
                    (fun i ↦ c.toFun (xs i)) =
                  @Structure.funMap hilbertLanguage (eCon γ).Quotient
                    (eCon γ).instStructureQuotient 2
                    (HilbertOp.imp : hilbertLanguage.Functions 2)
                    (fun i ↦ (eCon γ).quotMk (![a₀, a₁] i)) :=
                congrArg (@Structure.funMap hilbertLanguage (eCon γ).Quotient
                  (eCon γ).instStructureQuotient 2 (HilbertOp.imp : hilbertLanguage.Functions 2))
                  hfa
              have hq2 := (eCon γ).funMap_quotMk
                (HilbertOp.imp : hilbertLanguage.Functions 2) ![a₀, a₁]
              have hq3 := γ.funMap_quotMk
                (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2) ![a₀, a₁]
              have hq4 : @Structure.funMap hilbertZeroLanguage γ.Quotient γ.instStructureQuotient
                    2 (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2)
                    (fun i ↦ γ.quotMk (![a₀, a₁] i)) =
                  @Structure.funMap hilbertZeroLanguage γ.Quotient γ.instStructureQuotient
                    2 (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2)
                    (fun i ↦ (c.toFun (xs i) : γ.Quotient)) :=
                congrArg (@Structure.funMap hilbertZeroLanguage γ.Quotient γ.instStructureQuotient
                  2 (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2)) hfb.symm
              exact h1.trans (hq1.trans (hq2.trans (hq3.symm.trans hq4))),
            fun r _ ↦ isEmptyElim r⟩
        refine DFunLike.congr_fun (show c_ho.comp φ = γ.quotMk from FreeAlgebra.hom_ext fun ⟨i⟩ ↦ by
          change c.toFun (φ (FreeAlgebra.iot V₀ _ (ULift.up i))) = γ.quotMk _
          rw [liftFLGHo_iot, fLGHo]
          classical
          split_ifs with h1 h2
          · exact hc_top.trans (HomClass.map_oneVal (eCon γ).quotMk hilbertOneTerm ▸
              ((eCon γ).quotMk_eq_iff.mpr (oneVal_reduct_eq_ho (FreeHo V₀ n) ▸ hLsub h1)))
          · have h_op : (Masting.op : Masting γ.Quotient) = @Masting.op (eCon γ).Quotient
                  (@quotHilbertAlgebra (FreeHo V₀ n) (hilbertZeroToHilbertStr _)
                    (mem_varHi_hilbertZeroToHilbert hF) (eCon γ)).toTop :=
              (congrArg (fun inst ↦ @Masting.op γ.Quotient inst.toTop) hinst).symm
            have hc_op' : c.toFun (@Masting.op (eCon γ).Quotient
                  (@quotHilbertAlgebra (FreeHo V₀ n) (hilbertZeroToHilbertStr _)
                    (mem_varHi_hilbertZeroToHilbert hF) (eCon γ)).toTop) =
                oneVal hilbertOneTerm (eCon γ).Quotient := hc_op
            exact (congrArg c.toFun h_op).trans (hc_op'.trans
              (HomClass.map_oneVal (eCon γ).quotMk hilbertOneTerm ▸ ((eCon γ).quotMk_eq_iff.mpr
                (oneVal_reduct_eq_ho (FreeHo V₀ n) ▸ mem_freeOneSetHo_iff.mp h2))))
          · exact hc_of _) x
    have hker_eq : Congruence.ker φ' = eCon (muNextHo hF G L hMast) :=
      Congruence.ext fun _ _ ↦ Iff.rfl
    have hμ_cm : IsCompletelyMeetIrred (muNextHo hF G L hMast) :=
      eCon.isCompletelyMeetIrred_iff.mp (hker_eq ▸ hμ')
    have hcov'' : cmCover (Congruence.ker φ') =
        eCon (⨅ μ ∈ (G : Set (CmPoset hilbertZeroLanguage (FreeHo V₀ n))), μ.1) := hcov'
    refine ⟨hμ_cm, ?_, eCon.injective (by rw [← eCon_cmCover, ← hker_eq, hcov'']), ?_⟩
    · rw [← orderIso_posetPointDepth ePos, show ePos ⟨muNextHo hF G L hMast, hμ_cm⟩ =
        ⟨Congruence.ker φ', hμ'⟩ from Subtype.ext hker_eq.symm]; exact hdepth'
    · ext i; change Congruence.ker φ _ _ ↔ _; rw [Congruence.ker_rel, HomClass.map_oneVal,
        oneVal_ho (Masting γ.Quotient), liftFLGHo_iot hF γ L hMast _]
      by_cases hiL : i ∈ L <;> by_cases hiγ : i ∈ freeOneSetHo γ <;>
        simp [fLGHo, hiL, hiγ, Masting.op_ne_top.symm, Masting.top_ne_of]
  · rw [Order.mem_depthLayer_iff] at hμ
    let C := CmPoset hilbertZeroLanguage (FreeHo V₀ n)
    let G : UpperSet C := ⟨{ν | μ < ν}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
    let γ := ⨅ ν ∈ (G : Set C), ν.1; let L := freeOneSetHo μ.1
    have hG_sub : (G : Set C) ⊆ ⋃ r ∈ Finset.Icc 1 (k - 1), Order.depthLayer C r := fun ν hν ↦
      Set.mem_iUnion₂.mpr ⟨Order.posetPointDepth ν, Finset.mem_Icc.mpr
        ⟨Order.one_le_posetPointDepth ν,
          by have := Order.posetPointDepth_strict_anti (show μ < ν from hν); omega⟩,
        Order.mem_depthLayer_iff.mpr rfl⟩
    obtain ⟨ν₀, hμν₀, hν₀d⟩ := exists_gt_posetPointDepth_pred hk hμ
    have hγ_cov : γ = cmCover μ.1 := by
      rw [cmCover_eq_sInf_cmPoset μ]
      exact le_antisymm (le_iInf fun ⟨ν, hν⟩ ↦ iInf₂_le ν hν)
        (le_iInf fun ν ↦ le_iInf fun hν ↦ iInf_le (fun ρ : {ρ : C // μ < ρ} ↦ ρ.1.1) ⟨ν, hν⟩)
    have hγ_ne : γ ≠ ⊤ := fun htop ↦
      ν₀.2.ne_top (top_unique (htop ▸ hγ_cov ▸ cmCover_le_of_lt hμν₀))
    have ⟨hLne, e, he⟩ := freeOneSetHo_ne_of_cover hF μ γ hγ_cov hγ_ne
    let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
    let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
    have hMast : Bundled.of (c := hilbertZeroLanguage.Structure) (Masting γ.Quotient) ∈ V₀ :=
      (isEquationalVariety_iff_closed.mp hV₀).2.1 (mem_classS_of_embedding
        (hV₀.quotient_mem hFV μ.1)
        (e.symm.toEmbedding : Masting γ.Quotient ↪[hilbertZeroLanguage] μ.1.Quotient))
    have hhom_eq : e.toHom.comp μ.1.quotMk = liftFLGHo hF γ L hMast :=
      FreeAlgebra.hom_ext fun ⟨i⟩ ↦ by
        rw [Hom.comp_apply, Equiv.coe_toHom, liftFLGHo_iot, he, fLGHo]; classical
        simp only [← mem_freeOneSetHo_iff (c := μ.1), ← mem_freeOneSetHo_iff (c := γ)]
        change (if i ∈ L then _ else _) = _; split_ifs <;> rfl
    exact ⟨hG_sub, ⟨ν₀, hμν₀, Order.mem_depthLayer_iff.mpr hν₀d⟩,
      fun _ hi ↦ (hγ_cov ▸ (lt_cmCover μ).le) hi, hLne,
      fun ν hμν ↦ Set.not_subset.mp (hstep_sub μ ν hμν).2, ⟨hMast, by
        rw [muNextHo, ← hhom_eq]
        exact ((Congruence.ker_comp_of_injective e.toHom μ.1.quotMk e.injective).trans
          μ.1.ker_quotMk).symm⟩⟩
  · rw [Order.mem_depthLayer_iff] at hμ; have := Order.posetPointDepth_le_posetDepth μ; omega

/-- **Lemma `lem:layers` (with zero)**: specialization of `lem_layers_gen_ho` to `V₀ = varHo`,
where `Masting γ.Quotient ∈ varHo` holds unconditionally and `posetDepth = n + 1`. -/
theorem lem_layers_ho (n : ℕ) [Fintype (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n))] :
    let C := CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)
    let hF := freeAlgebra_mem_varHo isEquationalVariety_varHo Set.Subset.rfl n
    (∀ k : ℕ, 2 ≤ k →
      (∀ (G : UpperSet C) (L : Set (Fin n)),
        (G : Set C) ⊆ ⋃ r ∈ Finset.Icc 1 (k - 1), Order.depthLayer C r →
        ((G : Set C) ∩ Order.depthLayer C (k - 1)).Nonempty →
        let γ := ⨅ μ ∈ (G : Set C), μ.1; L ⊆ freeOneSetHo γ → L ≠ freeOneSetHo γ →
        ∃ (hμ : IsCompletelyMeetIrred (muNextHo hF G L (mastingQuot_mem_varHo hF γ))),
          Order.posetPointDepth (⟨muNextHo hF G L (mastingQuot_mem_varHo hF γ), hμ⟩ : C) = k ∧
          cmCover (muNextHo hF G L (mastingQuot_mem_varHo hF γ)) = γ ∧
          freeOneSetHo (muNextHo hF G L (mastingQuot_mem_varHo hF γ)) = L) ∧
      (∀ μ ∈ Order.depthLayer C k,
        let G : UpperSet C := ⟨{ν | μ < ν}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
        let γ := ⨅ ν ∈ (G : Set C), ν.1
        μ.1 = muNextHo hF G (freeOneSetHo μ.1) (mastingQuot_mem_varHo hF γ))) ∧
    Order.posetDepth C = n + 1 ∧ (∀ r : ℕ, n + 1 < r → Order.depthLayer C r = ∅) := by
  dsimp only; have hF := freeAlgebra_mem_varHo isEquationalVariety_varHo Set.Subset.rfl n
  obtain ⟨hgen, hle, hvanish⟩ := lem_layers_gen_ho isEquationalVariety_varHo Set.Subset.rfl n
  have hnt : ∃ A ∈ varHo.{w}, Nontrivial A := ⟨Bundled.of TwoHo.{w},
    (@mem_varHo_iff (Bundled.of TwoHo.{w})).mpr TwoHi.instIsHilbertZeroStructure,
    TwoHi.instNontrivial⟩
  have hchain : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 →
      ∃ μ ∈ Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)) k,
        freeOneSetHo μ.1 = {i : Fin n | k ≤ i.1 + 1} := fun k hk1 hkn ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; let J : Set (Fin n) := {i : Fin n | 1 ≤ i.1 + 1}
        exact ⟨⟨muLayer1Ho varHo.{w} isEquationalVariety_varHo Set.Subset.rfl hnt n J,
          muLayer1Ho_isCompletelyMeetIrred isEquationalVariety_varHo Set.Subset.rfl hnt⟩,
          muLayer1Ho_mem_depthLayer_one isEquationalVariety_varHo Set.Subset.rfl hnt J,
          Set.ext fun i ↦ muLayer1Ho_one_iot_iff _ Set.Subset.rfl hnt J i⟩
      · obtain ⟨ck, hck_layer, hck_one⟩ := ih (by omega) (by omega)
        let G : UpperSet (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)) := UpperSet.Ici ck
        have hG : (G : Set (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n))) ⊆
            ⋃ r ∈ Finset.Icc 1 k, Order.depthLayer _ r := fun ν hν ↦
          Set.mem_iUnion₂.mpr ⟨Order.posetPointDepth ν, Finset.mem_Icc.mpr
            ⟨Order.one_le_posetPointDepth ν,
              (Order.posetPointDepth_antitone hν).trans_eq (Order.mem_depthLayer_iff.mp hck_layer)⟩,
            Order.mem_depthLayer_iff.mpr rfl⟩
        let γ := ⨅ ν ∈ (G : Set (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n))), ν.1
        have hγ_eq : γ = ck.1 := le_antisymm
          (iInf₂_le ck (UpperSet.mem_Ici_iff.mpr (le_rfl : ck ≤ ck))) (le_iInf fun _ ↦ le_iInf id)
        let L : Set (Fin n) := {i : Fin n | k + 1 ≤ i.1 + 1}
        have hLsub : L ⊆ freeOneSetHo γ := fun i hi ↦ hγ_eq ▸ hck_one ▸ Nat.le_of_succ_le hi
        have hLne : L ≠ freeOneSetHo γ := fun heq ↦ by
          have hklt : k - 1 < n := by omega
          have hin : (⟨k - 1, hklt⟩ : Fin n) ∈ L :=
            heq ▸ (by rw [hγ_eq, hck_one]; change k ≤ (k - 1) + 1; omega)
          change k + 1 ≤ (k - 1) + 1 at hin; omega
        obtain ⟨hμ, hdepth, _, hone⟩ := (hgen (k + 1) (by omega)).1 G L hG
          ⟨ck, (UpperSet.mem_Ici_iff.mpr (le_rfl : ck ≤ ck)), hck_layer⟩ hLsub hLne
          (mastingQuot_mem_varHo hF γ)
        exact ⟨⟨muNextHo hF G L (mastingQuot_mem_varHo hF γ), hμ⟩,
          Order.mem_depthLayer_iff.mpr hdepth, hone⟩
  have hdepth_eq : Order.posetDepth (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)) = n + 1 := by
    refine le_antisymm hle ?_; obtain ⟨cn, hcn, _⟩ := hchain (n + 1) (by omega) le_rfl
    exact (Order.mem_depthLayer_iff.mp hcn).symm.trans_le (Order.posetPointDepth_le_posetDepth cn)
  refine ⟨fun k hk ↦ ⟨fun G L hG hGne hLsub hLne ↦ (hgen k hk).1 G L hG hGne hLsub hLne
    (mastingQuot_mem_varHo hF _), fun μ hμ ↦ ?_⟩, hdepth_eq,
    fun r hr ↦ hvanish r (by rw [min_eq_right hle, hdepth_eq]; exact hr)⟩
  obtain ⟨_, _, _, _, _, _, hker⟩ := (hgen k hk).2 μ hμ; exact hker

end LayersHo


end Papers.arxiv_2607_18852
