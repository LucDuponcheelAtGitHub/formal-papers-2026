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
public import Papers.arxiv_2607_18852.LayerPosetZero

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option

/-!
# Zero-Lifted Varieties, Quotient Theorem, and Interlacing (`arXiv:2607.18852v1`)

Formalizes the quotient isomorphism and poset interlacing theorems of Section 7 (`\label{sec:zero}`)
of Kowalski and Słomczyńska, *A generic construction of free algebras in varieties of Hilbert
algebras and Brouwerian semilattices* (`arXiv:2607.18852v1`), over canonical `Mathlib` and
`PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `zeroLiftVariety`, `isEquationalVariety_zeroLiftVariety`, `thm_quotient_hi`: zero-lifted
  varieties `V₀` and `F_{V₀}(n) ≃ F_V(n + 1) / ϑ` (`thm:quotient`).
- `cmPoset_zeroLift_embed_upset_succ`, `cmPoset_varHi_embed_upset_varHo`,
  `not_forall_orderEmbedding_cmPoset_zeroLift`: upset interlacing for `varHi`/`varHo` and
  refutation of the left poset embedding for general `V ⊆ varHi` (`Masting ThreeVHilbert`).

## Source correspondence & errata

Section 7 (`thm:quotient` and upset interlacing) in
`free-hilbert-algebras-final.tex` (`arXiv:2607.18852v1`),
and `Papers/arxiv-2607.18852/README.md` (`## Formalization Notes`) regarding
`Cm(F_V(n)) ↪ Cm(F_{V₀}(n))`.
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
      (sInf_le (Subtype.coe_lt_coe.mpr hlt)))).trans_eq (c.correspondence.apply_symm_apply η)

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

/-! ### 3. Zero-Lifted Varieties and Quotient Isomorphism (`thm:quotient`) -/

section QuotientTheorem

/-- Syntactic lift `Term_{→, 1} → Term_{→, 0, 1}`. -/
def liftHilbertTermToZero {α : Type*} : hilbertLanguage.Term α → hilbertZeroLanguage.Term α
  | .var a => .var a
  | .func f ts => match f with
    | .one => hilbertZeroOneTerm
    | .imp => hilbertZeroImpTerm (liftHilbertTermToZero (ts 0)) (liftHilbertTermToZero (ts 1))

theorem realize_liftHilbertTermToZero {α : Type*} {A : Type w} [hilbertZeroLanguage.Structure A]
    (t : hilbertLanguage.Term α) (v : α → A) :
    let _ := hilbertZeroToHilbertStr A; t.realize v = (liftHilbertTermToZero t).realize v := by
  induction t with
  | var _ => rfl
  | @func n f ts ih => match n, f with
    | 0, .one =>
      change Structure.funMap (L := hilbertZeroLanguage)
        (HilbertZeroOp.one : hilbertZeroLanguage.Functions 0) _ = _
      rw [liftHilbertTermToZero, hilbertZeroOneTerm_def]
      exact (congrArg (Structure.funMap (L := hilbertZeroLanguage)
        (HilbertZeroOp.one : hilbertZeroLanguage.Functions 0)) (Subsingleton.elim _ _)).trans
        Term.realize_constants.symm
    | 2, .imp =>
      change Structure.funMap (L := hilbertZeroLanguage)
        (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2) _ = _
      rw [liftHilbertTermToZero, hilbertZeroImpTerm_def]
      exact (congrArg (Structure.funMap (L := hilbertZeroLanguage)
        (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2))
        (funext fun i ↦ by fin_cases i <;> exact ih _)).trans Term.realize_functions_apply₂.symm

/-- Zero-expanded variety `V₀` associated to `V ⊆ varHi`: `{A ∈ varHo | A^→ ∈ V}`. -/
def zeroLiftVariety (V : Set (Bundled.{w} hilbertLanguage.Structure)) :
    Set (Bundled.{w} hilbertZeroLanguage.Structure) :=
  {A | A ∈ varHo.{w} ∧ hilbertZeroToHilbert A ∈ V}
theorem zeroLiftVariety_def (V : Set (Bundled.{w} hilbertLanguage.Structure)) :
    zeroLiftVariety V = {A | A ∈ varHo.{w} ∧ hilbertZeroToHilbert A ∈ V} := by rfl
@[simp] theorem mem_zeroLiftVariety_iff {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    {A : Bundled.{w} hilbertZeroLanguage.Structure} :
    A ∈ zeroLiftVariety V ↔ A ∈ varHo.{w} ∧ hilbertZeroToHilbert A ∈ V := by rfl

theorem isEquationalVariety_zeroLiftVariety {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) : IsEquationalVariety (zeroLiftVariety V) := by
  rcases hV with ⟨E, rfl⟩
  let E₀ : Set hilbertZeroLanguage.FinEquation := hilbertZeroFinEquations ∪
    (fun e : hilbertLanguage.FinEquation ↦
      ⟨e.1, liftHilbertTermToZero e.2.1, liftHilbertTermToZero e.2.2⟩) '' E
  refine ⟨E₀, Set.ext fun A ↦ ?_⟩
  rw [mem_modelsFinEquations_iff, mem_zeroLiftVariety_iff, varHo_def, mem_modelsFinEquations_iff,
    mem_modelsFinEquations_iff]
  simp only [E₀, Set.mem_union, Set.mem_image, or_imp, forall_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine and_congr Iff.rfl (forall₂_congr fun e _ ↦ ?_)
  let _ := A.str; let _ := hilbertZeroToHilbertStr A
  rw [satisfiesEquation_iff, satisfiesEquation_iff]; refine forall_congr' fun v ↦ ?_
  change @Term.realize hilbertLanguage A (hilbertZeroToHilbertStr A) _ v e.2.1 =
      @Term.realize hilbertLanguage A (hilbertZeroToHilbertStr A) _ v e.2.2 ↔ _
  rw [realize_liftHilbertTermToZero (A := (A : Type w)) e.2.1 v,
    realize_liftHilbertTermToZero (A := (A : Type w)) e.2.2 v]

private lemma hilbert_imp_quot_one_of_struct {F : Type w} [sF : hilbertLanguage.Structure F]
    (instF : HilbertAlgebra F) (hsF : @hilbertStructure F instF = sF)
    (ϑ : hilbertLanguage.Congruence F) {S_gen : Set F}
    (hgen : Substructure.closure hilbertLanguage S_gen = ⊤) (z : F)
    (hS : ∀ x ∈ S_gen, ϑ (z ⇨ x) (oneVal hilbertOneTerm F)) (x : F) :
    ϑ (z ⇨ x) (oneVal hilbertOneTerm F) := by
  subst hsF; let _ := hilbertStructure F
  let S : hilbertLanguage.Substructure F :=
    ⟨{y | ϑ (z ⇨ y) (oneVal hilbertOneTerm F)}, fun {m} fn xs hxs ↦
    match m, fn with
    | 0, .one => by
      change ϑ (z ⇨ ⊤) (oneVal hilbertOneTerm F); rw [HilbertAlgebra.himp_top, oneVal_hi F]
      exact ϑ.refl _
    | 2, .imp => by
      change ϑ (z ⇨ (xs 0 ⇨ xs 1)) _; rw [HilbertAlgebra.himp_distrib]
      exact ϑ.trans (ϑ.fun_equiv (f := (HilbertOp.imp : hilbertLanguage.Functions 2))
        (x := ![z ⇨ xs 0, z ⇨ xs 1]) (y := ![oneVal hilbertOneTerm F, oneVal hilbertOneTerm F])
        fun i ↦ by fin_cases i <;> exact hxs _) (by
          change ϑ (oneVal hilbertOneTerm F ⇨ oneVal hilbertOneTerm F) _
          rw [oneVal_hi F, HilbertAlgebra.himp_self]; exact ϑ.refl _)⟩
  have hS_top : S = ⊤ := eq_top_iff.mpr (hgen ▸ (Substructure.closure_le (S := S)).mpr hS)
  exact (show x ∈ S from hS_top ▸ Substructure.mem_top x)

/-- **Theorem `thm:quotient` (Hilbert algebra case)**: for any variety `V ⊆ varHi` and `n ≥ 1`,
`FreeHo (zeroLiftVariety V) n` is isomorphic to `FreeHi V (n + 1) / ϑ`, where
`ϑ = ⨆ i : Fin n, θ(x_n ⇨ x_i, 1)` and `0` is `x_n / ϑ`. -/
theorem thm_quotient_hi {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) {n : ℕ} (hn : 1 ≤ n) :
    let F := FreeHi V (n + 1)
    let _ : HilbertAlgebra F :=
      @hilbertAlgebraOfStructure F _ (mem_varHi_iff.mp (hVsub (freeAlgebra_mem_of_variety hV _)))
    let ϑ : hilbertLanguage.Congruence F :=
      ⨆ i : Fin n, Congruence.principal (L := hilbertLanguage)
        (FreeAlgebra.iot V _ (ULift.up (Fin.last n)) ⇨
          FreeAlgebra.iot V _ (ULift.up i.castSucc))
        (oneVal hilbertOneTerm F)
    let _ := quotHilbertAlgebra (hVsub (freeAlgebra_mem_of_variety hV (n + 1))) ϑ
    let _ : Bot ϑ.Quotient := ⟨ϑ.quotMk (FreeAlgebra.iot V _ (ULift.up (Fin.last n)))⟩
    let _ := hilbertZeroStructure ϑ.Quotient
    Bundled.of (c := hilbertZeroLanguage.Structure) ϑ.Quotient ∈ zeroLiftVariety V ∧
      Nonempty (FreeHo (zeroLiftVariety V) n ≃[hilbertZeroLanguage] ϑ.Quotient) := by
  dsimp only; have _ := hn; let F := FreeHi V (n + 1)
  have hFV := freeAlgebra_mem_of_variety hV (n + 1); have hF := hVsub hFV
  let sF : hilbertLanguage.Structure F := inferInstance
  let instF : HilbertAlgebra F := @hilbertAlgebraOfStructure F sF (mem_varHi_iff.mp hF)
  have hsF : @hilbertStructure F instF = sF :=
    @hilbertStructure_hilbertAlgebraOfStructure F sF (mem_varHi_iff.mp hF)
  let ϑ : hilbertLanguage.Congruence F := ⨆ i : Fin n, Congruence.principal (L := hilbertLanguage)
    (FreeAlgebra.iot V _ (ULift.up (Fin.last n)) ⇨ FreeAlgebra.iot V _ (ULift.up i.castSucc))
    (oneVal hilbertOneTerm F)
  let _ := quotHilbertAlgebra hF ϑ
  let _ : Bot ϑ.Quotient := ⟨ϑ.quotMk (FreeAlgebra.iot V _ (ULift.up (Fin.last n)))⟩
  let _ := hilbertZeroStructure ϑ.Quotient
  have hQ_struct : @hilbertZeroToHilbertStr ϑ.Quotient (hilbertZeroStructure ϑ.Quotient) =
      ϑ.instStructureQuotient := hilbertStructure_quotHilbertAlgebra hF ϑ
  have hQ_map {m} (fn : hilbertLanguage.Functions m) (xs : Fin m → ϑ.Quotient) :
      @Structure.funMap hilbertLanguage ϑ.Quotient ϑ.instStructureQuotient m fn xs =
      @Structure.funMap hilbertLanguage ϑ.Quotient (hilbertZeroToHilbertStr ϑ.Quotient) m fn xs :=
    congrArg (fun s : hilbertLanguage.Structure ϑ.Quotient ↦ s.funMap fn xs) hQ_struct.symm
  have hz : ∀ q : ϑ.Quotient, (⊥ : ϑ.Quotient) ⇨ q = ⊤ := fun q ↦ by
    obtain ⟨x, rfl⟩ := ϑ.quotMk_surjective q
    have hrel := hilbert_imp_quot_one_of_struct instF hsF ϑ (FreeAlgebra.closure_range_iot V _)
      (FreeAlgebra.iot V _ (ULift.up (Fin.last n))) (fun y hy ↦ by
        rcases hy with ⟨⟨j⟩, rfl⟩
        exact Fin.lastCases
          (by rw [HilbertAlgebra.himp_self, ← oneVal_hi F, hsF]; exact ϑ.refl _)
          (fun i ↦ le_iSup (fun i : Fin n ↦ Congruence.principal (L := hilbertLanguage)
            (FreeAlgebra.iot V _ (ULift.up (Fin.last n)) ⇨
              FreeAlgebra.iot V _ (ULift.up i.castSucc))
            (oneVal hilbertOneTerm F)) i (Congruence.self_principal _ _)) j) x
    have himp : ϑ.quotMk (FreeAlgebra.iot V _ (ULift.up (Fin.last n)) ⇨ x) =
        (⊥ : ϑ.Quotient) ⇨ ϑ.quotMk x := by
      have h1 : FreeAlgebra.iot V _ (ULift.up (Fin.last n)) ⇨ x =
          Structure.funMap (L := hilbertLanguage) (HilbertOp.imp : hilbertLanguage.Functions 2)
            ![FreeAlgebra.iot V _ (ULift.up (Fin.last n)), x] := by rw [← hsF]; rfl
      rw [h1, ϑ.quotMk.map_fun (HilbertOp.imp : hilbertLanguage.Functions 2),
        hQ_map (HilbertOp.imp : hilbertLanguage.Functions 2)]; rfl
    exact himp.symm.trans ((ϑ.quotMk_eq_iff.mpr hrel).trans
      ((HomClass.map_oneVal ϑ.quotMk hilbertOneTerm).trans (quotHilbertAlgebra_top hF ϑ).symm))
  have hQ_mem : Bundled.of (c := hilbertZeroLanguage.Structure) ϑ.Quotient ∈ zeroLiftVariety V :=
    ⟨(@mem_varHo_iff ⟨ϑ.Quotient, _⟩).mpr
      ⟨HilbertAlgebra.himp_self, HilbertAlgebra.top_himp, HilbertAlgebra.himp_distrib,
       HilbertAlgebra.himp_comm_antisymm, hz⟩,
     (isEquationalVariety_iff_closed.mp hV).1 ⟨⟨ϑ.Quotient, ϑ.instStructureQuotient⟩,
       hV.quotient_mem hFV ϑ, ⟨id, fun fn xs ↦ hQ_map fn xs, fun r _ ↦ isEmptyElim r⟩,
       Function.surjective_id⟩⟩
  refine ⟨hQ_mem, ?_⟩
  let F₀ := FreeHo (zeroLiftVariety V) n
  have hF₀ := freeAlgebra_mem_of_variety (isEquationalVariety_zeroLiftVariety hV) n
  let _ := hilbertZeroToHilbertStr F₀
  let α : F₀ →[hilbertZeroLanguage] ϑ.Quotient := FreeAlgebra.liftOfMem hQ_mem
    fun u ↦ ϑ.quotMk (FreeAlgebra.iot V _ (ULift.up u.down.castSucc))
  let v₀ : ULift.{w} (Fin (n + 1)) → F₀ := fun u ↦ Fin.lastCases
    (Structure.funMap (L := hilbertZeroLanguage)
      (HilbertZeroOp.zero : hilbertZeroLanguage.Functions 0) default)
    (fun i ↦ FreeAlgebra.iot (zeroLiftVariety V) _ (ULift.up i)) u.down
  let f : F →[hilbertLanguage] F₀ := FreeAlgebra.liftOfMem (B := F₀) hF₀.2 v₀
  have hϑ_le : ϑ ≤ Congruence.ker f := iSup_le fun i ↦ Congruence.principal_le_iff.mpr <| by
    have himp : FreeAlgebra.iot V _ (ULift.up (Fin.last n)) ⇨
        FreeAlgebra.iot V _ (ULift.up i.castSucc) =
        Structure.funMap (L := hilbertLanguage) (HilbertOp.imp : hilbertLanguage.Functions 2)
          ![FreeAlgebra.iot V _ (ULift.up (Fin.last n)),
            FreeAlgebra.iot V _ (ULift.up i.castSucc)] := by rw [← hsF]; rfl
    rw [Congruence.ker_rel, HomClass.map_oneVal, oneVal_reduct_eq_ho F₀, himp,
      f.map_fun (HilbertOp.imp : hilbertLanguage.Functions 2)]
    have hargs : f ∘ ![FreeAlgebra.iot V _ (ULift.up (Fin.last n)),
        FreeAlgebra.iot V _ (ULift.up i.castSucc)] =
        ![Structure.funMap (L := hilbertZeroLanguage)
            (HilbertZeroOp.zero : hilbertZeroLanguage.Functions 0) default,
          FreeAlgebra.iot (zeroLiftVariety V) _ (ULift.up i)] := funext fun j ↦ by
      fin_cases j
      · change f (FreeAlgebra.iot V _ (ULift.up (Fin.last n))) = _
        rw [FreeAlgebra.liftOfMem_iot (L := hilbertLanguage) (B := F₀) hF₀.2 v₀]; simp [v₀]
      · change f (FreeAlgebra.iot V _ (ULift.up i.castSucc)) = _
        rw [FreeAlgebra.liftOfMem_iot (L := hilbertLanguage) (B := F₀) hF₀.2 v₀]; simp [v₀]
    rw [hargs]; change @Structure.funMap hilbertZeroLanguage F₀ _ 2 HilbertZeroOp.imp _ = _
    rw [(mem_varHo_iff.mp hF₀.1).zero_imp, oneVal_def, hilbertZeroOneTerm_def]
    exact (congrArg (Structure.funMap (L := hilbertZeroLanguage)
      (HilbertZeroOp.one : hilbertZeroLanguage.Functions 0)) (Subsingleton.elim _ _)).trans
      Term.realize_constants.symm
  let β_hi : ϑ.Quotient →[hilbertLanguage] F₀ := ϑ.lift f hϑ_le
  let β : ϑ.Quotient →[hilbertZeroLanguage] F₀ := ⟨β_hi, fun {m} fn xs ↦ match m, fn with
    | 0, .one => (congrArg β_hi (hQ_map HilbertOp.one xs).symm).trans
        (β_hi.map_fun (HilbertOp.one : hilbertLanguage.Functions 0) xs)
    | 0, .zero => by
      rw [Subsingleton.elim xs Fin.elim0]
      change β_hi (ϑ.quotMk (FreeAlgebra.iot V _ (ULift.up (Fin.last n)))) = _
      rw [ϑ.lift_quotMk, FreeAlgebra.liftOfMem_iot (L := hilbertLanguage) (B := F₀) hF₀.2 v₀]
      simp only [v₀, Fin.lastCases_last]
      exact congrArg (Structure.funMap (L := hilbertZeroLanguage)
        (HilbertZeroOp.zero : hilbertZeroLanguage.Functions 0)) (Subsingleton.elim _ _)
    | 2, .imp => (congrArg β_hi (hQ_map HilbertOp.imp xs).symm).trans
        (β_hi.map_fun (HilbertOp.imp : hilbertLanguage.Functions 2) xs), fun r _ ↦ isEmptyElim r⟩
  have hcomp_eq : β.comp α = Hom.id _ _ := FreeAlgebra.hom_ext fun ⟨i⟩ ↦ by
    change β_hi (α (FreeAlgebra.iot _ _ (ULift.up i))) = _
    rw [FreeAlgebra.liftOfMem_iot, ϑ.lift_quotMk,
      FreeAlgebra.liftOfMem_iot (L := hilbertLanguage) (B := F₀) hF₀.2 v₀]; simp [v₀]; rfl
  let α_hi : @Hom hilbertLanguage F₀ ϑ.Quotient (hilbertZeroToHilbertStr F₀)
      ϑ.instStructureQuotient := ⟨α, fun {m} fn xs ↦ match m, fn with
    | 0, .one => (α.map_fun HilbertZeroOp.one xs).trans (hQ_map HilbertOp.one _).symm
    | 2, .imp => (α.map_fun HilbertZeroOp.imp xs).trans (hQ_map HilbertOp.imp _).symm,
    fun r _ ↦ isEmptyElim r⟩
  have hsub_id : α_hi.comp f = ϑ.quotMk := FreeAlgebra.hom_ext fun ⟨j⟩ ↦ by
    change α (f (FreeAlgebra.iot V _ (ULift.up j))) = ϑ.quotMk _
    rw [FreeAlgebra.liftOfMem_iot (L := hilbertLanguage) (B := F₀) hF₀.2 v₀]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [v₀, Fin.lastCases_last]; exact α.map_fun HilbertZeroOp.zero default
    · simp only [v₀, Fin.lastCases_castSucc]; exact FreeAlgebra.liftOfMem_iot hQ_mem _ _
  exact ⟨⟨⟨α, β, fun x ↦ DFunLike.congr_fun hcomp_eq x, fun q ↦ by
    obtain ⟨x, rfl⟩ := ϑ.quotMk_surjective q
    change α (β_hi (ϑ.quotMk x)) = _; rw [ϑ.lift_quotMk]; exact DFunLike.congr_fun hsub_id x⟩,
    α.map_fun', fun r x ↦ isEmptyElim r⟩⟩

end QuotientTheorem

/-! ### 4. Upset Interlacing and Erratum Counterexample -/

section InterlacingAndErratum

/-- For every variety `V ⊆ varHi` and `n ≥ 1`, `Cm(F_{V₀}(n))` embeds as an upset in
`Cm(F_V(n + 1))`. -/
theorem cmPoset_zeroLift_embed_upset_succ {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : CmPoset hilbertZeroLanguage (FreeHo (zeroLiftVariety V) n) ↪o
      CmPoset hilbertLanguage (FreeHi V (n + 1)),
      ∀ x y, e x ≤ y → ∃ z, e z = y := by
  let F := FreeHi V (n + 1); have hF := hVsub (freeAlgebra_mem_of_variety hV (n + 1))
  let _ : HilbertAlgebra F := @hilbertAlgebraOfStructure F _ (mem_varHi_iff.mp hF)
  let ϑ : hilbertLanguage.Congruence F := ⨆ i : Fin n, Congruence.principal (L := hilbertLanguage)
    (FreeAlgebra.iot V _ (ULift.up (Fin.last n)) ⇨ FreeAlgebra.iot V _ (ULift.up i.castSucc))
    (oneVal hilbertOneTerm F)
  let _ := quotHilbertAlgebra hF ϑ
  let _ : Bot ϑ.Quotient := ⟨ϑ.quotMk (FreeAlgebra.iot V _ (ULift.up (Fin.last n)))⟩
  let _ := hilbertZeroStructure ϑ.Quotient
  obtain ⟨_, ⟨eqv⟩⟩ := thm_quotient_hi hV hVsub hn
  let e13 := eqv.congruenceOrderIso.trans
    ((hoConToHi ϑ.Quotient).trans
      (congrStructureOrderIso (hilbertStructure_quotHilbertAlgebra hF ϑ)))
  let eAll := e13.trans ϑ.correspondence.symm
  let e : CmPoset hilbertZeroLanguage (FreeHo (zeroLiftVariety V) n) ↪o CmPoset hilbertLanguage F :=
    { toFun := fun μ ↦ ⟨(eAll μ.1).1, by
        have h := e13.isCompletelyMeetIrred_iff.mpr μ.2
        exact (isCompletelyMeetIrred_correspondence_iff ϑ (eAll μ.1)).mp (by simpa [eAll] using h)⟩
      inj' := fun _ _ h ↦ Subtype.ext (eAll.injective
        (Subtype.ext (congrArg (Subtype.val : CmPoset hilbertLanguage F → _) h)))
      map_rel_iff' := fun {μ₁ μ₂} ↦ by
        change (eAll μ₁.1).1 ≤ (eAll μ₂.1).1 ↔ μ₁.1 ≤ μ₂.1
        rw [← Subtype.mk_le_mk (hx := (eAll μ₁.1).2) (hy := (eAll μ₂.1).2), eAll.le_iff_le] }
  refine ⟨e, fun x y hxy ↦ ?_⟩; have hϑy : ϑ ≤ y.1 := (eAll x.1).2.trans hxy
  refine ⟨⟨e13.symm (ϑ.correspondence ⟨y.1, hϑy⟩), e13.symm.isCompletelyMeetIrred_iff.mpr
    ((isCompletelyMeetIrred_correspondence_iff ϑ ⟨y.1, hϑy⟩).mpr y.2)⟩, Subtype.ext ?_⟩
  change (ϑ.correspondence.symm (e13 (e13.symm (ϑ.correspondence ⟨y.1, hϑy⟩)))).1 = y.1
  rw [e13.apply_symm_apply, ϑ.correspondence.symm_apply_apply]

private lemma layerStepFun {C₁ C₂ : Type w} [PartialOrder C₁] [PartialOrder C₂]
    [Fintype C₁] [Fintype C₂] {n k : ℕ}
    (lab₁ : C₁ → Set (Fin n)) (lab₂ : C₂ → Set (Fin n)) (U₁ : UpperSet C₁) (U₂ : UpperSet C₂)
    (ek : {x : C₁ // Order.posetPointDepth x ≤ k ∧ x ∈ U₁} ≃o
      {y : C₂ // Order.posetPointDepth y ≤ k ∧ y ∈ U₂})
    (hek_d : ∀ x, Order.posetPointDepth (ek x).1 = Order.posetPointDepth x.1)
    (hek_f : ∀ x, lab₂ (ek x).1 = lab₁ x.1)
    (desc₁ : ∀ μ : C₁, Order.posetPointDepth μ = k + 1 → μ ∈ U₁ →
      let G : UpperSet C₁ := ⟨{ρ | μ < ρ}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
      (G : Set C₁) ⊆ ⋃ r ∈ Finset.Icc 1 k, Order.depthLayer C₁ r ∧
      ((G : Set C₁) ∩ Order.depthLayer C₁ k).Nonempty ∧
      lab₁ μ ⊆ (⋂ ρ ∈ (G : Set C₁), lab₁ ρ) ∧ lab₁ μ ≠ (⋂ ρ ∈ (G : Set C₁), lab₁ ρ))
    (mk₂ : ∀ (G : UpperSet C₂) (L : Set (Fin n)),
      (G : Set C₂) ⊆ ⋃ r ∈ Finset.Icc 1 k, Order.depthLayer C₂ r →
      ((G : Set C₂) ∩ Order.depthLayer C₂ k).Nonempty →
      L ⊆ (⋂ ρ ∈ (G : Set C₂), lab₂ ρ) → L ≠ (⋂ ρ ∈ (G : Set C₂), lab₂ ρ) →
      ∃ ν : C₂, Order.posetPointDepth ν = k + 1 ∧ lab₂ ν = L ∧ (∀ η : C₂, ν < η ↔ η ∈ G))
    (closed₂ : ∀ ν : C₂, Order.posetPointDepth ν = k + 1 → (∀ η : C₂, ν < η → η ∈ U₂) → ν ∈ U₂) :
    ∃ f : {x : C₁ // Order.posetPointDepth x ≤ k + 1 ∧ x ∈ U₁} →
        {y : C₂ // Order.posetPointDepth y ≤ k + 1 ∧ y ∈ U₂},
      (∀ x (hx : Order.posetPointDepth x.1 ≤ k), (f x).1 = (ek ⟨x.1, hx, x.2.2⟩).1) ∧
      (∀ x, Order.posetPointDepth (f x).1 = Order.posetPointDepth x.1) ∧
      (∀ x, lab₂ (f x).1 = lab₁ x.1) ∧
      (∀ x, ¬ Order.posetPointDepth x.1 ≤ k →
        ∀ ρ : {x : C₁ // Order.posetPointDepth x ≤ k ∧ x ∈ U₁}, x.1 < ρ.1 ↔ (f x).1 < (ek ρ).1) ∧
      Monotone f := by
  let A₁ := {x : C₁ // Order.posetPointDepth x ≤ k + 1 ∧ x ∈ U₁}
  let B₁ := {y : C₂ // Order.posetPointDepth y ≤ k + 1 ∧ y ∈ U₂}
  have hstep (μ : A₁) (hgt : ¬ Order.posetPointDepth μ.1 ≤ k) :
      ∃ ν : B₁, Order.posetPointDepth ν.1 = k + 1 ∧ lab₂ ν.1 = lab₁ μ.1 ∧
        ∀ ρ : {x : C₁ // Order.posetPointDepth x ≤ k ∧ x ∈ U₁}, μ.1 < ρ.1 ↔ ν.1 < (ek ρ).1 := by
    have hμd : Order.posetPointDepth μ.1 = k + 1 :=
      le_antisymm μ.2.1 (Nat.succ_le_of_lt (Nat.lt_of_not_le hgt))
    obtain ⟨hG₁, hG₁ne, hL₁sub, hL₁ne⟩ := desc₁ μ.1 hμd μ.2.2
    let G' : UpperSet C₂ := ⟨{ν | ∃ ρ : {x : C₁ // Order.posetPointDepth x ≤ k ∧ x ∈ U₁},
        μ.1 < ρ.1 ∧ (ek ρ).1 = ν}, fun ν₁ ν₂ hle ⟨ρ, hμρ, hν₁⟩ ↦ by
      have hν₂B : Order.posetPointDepth ν₂ ≤ k ∧ ν₂ ∈ U₂ :=
        ⟨(Order.posetPointDepth_antitone hle).trans (hν₁ ▸ (ek ρ).2.1),
          U₂.upper hle (hν₁ ▸ (ek ρ).2.2)⟩
      exact ⟨ek.symm ⟨ν₂, hν₂B⟩, lt_of_lt_of_le hμρ
        (show ρ ≤ ek.symm ⟨ν₂, hν₂B⟩ from ek.le_iff_le.mp
          (by rw [ek.apply_symm_apply]; exact Subtype.mk_le_mk.mpr (hν₁ ▸ hle))),
        congrArg Subtype.val (ek.apply_symm_apply ⟨ν₂, hν₂B⟩)⟩⟩
    have hG'sub : (G' : Set C₂) ⊆ ⋃ r ∈ Finset.Icc 1 k, Order.depthLayer C₂ r := by
      rintro _ ⟨ρ, hμρ, rfl⟩; obtain ⟨r, hr, hρr⟩ := Set.mem_iUnion₂.mp (hG₁ hμρ)
      exact Set.mem_iUnion₂.mpr ⟨r, hr, Order.mem_depthLayer_iff.mpr
        ((hek_d ρ).trans (Order.mem_depthLayer_iff.mp hρr))⟩
    have hG'ne : ((G' : Set C₂) ∩ Order.depthLayer C₂ k).Nonempty := by
      obtain ⟨ρ, hμρ, hρd⟩ := hG₁ne
      have hρle : Order.posetPointDepth ρ ≤ k := (Order.mem_depthLayer_iff.mp hρd).le
      exact ⟨(ek ⟨ρ, hρle, U₁.upper hμρ.le μ.2.2⟩).1, ⟨_, hμρ, rfl⟩,
        Order.mem_depthLayer_iff.mpr ((hek_d _).trans (Order.mem_depthLayer_iff.mp hρd))⟩
    have hγ_eq : (⋂ ν ∈ (G' : Set C₂), lab₂ ν) = ⋂ ρ ∈ {ρ : C₁ | μ.1 < ρ}, lab₁ ρ := by
      ext i; simp only [Set.mem_iInter]
      refine ⟨fun h ρ hμρ ↦ ?_, fun h ν ⟨ρ, hμρ, hν⟩ ↦ hν ▸ hek_f ρ ▸ h ρ.1 hμρ⟩
      have hρle : Order.posetPointDepth ρ ≤ k := by
        have := Order.posetPointDepth_strict_anti hμρ; omega
      exact hek_f ⟨ρ, hρle, U₁.upper hμρ.le μ.2.2⟩ ▸ h _ ⟨_, hμρ, rfl⟩
    obtain ⟨ν, hνd, hνf, hup⟩ := mk₂ G' (lab₁ μ.1) hG'sub hG'ne (hγ_eq ▸ hL₁sub) (hγ_eq ▸ hL₁ne)
    have hνU : ν ∈ U₂ := closed₂ ν hνd fun η hνη ↦ let ⟨ρ, _, h⟩ := (hup η).mp hνη; h ▸ (ek ρ).2.2
    exact ⟨⟨ν, hνd.le, hνU⟩, hνd, hνf, fun ρ ↦ ⟨fun hμρ ↦ (hup (ek ρ).1).mpr ⟨ρ, hμρ, rfl⟩,
      fun hνρ ↦ let ⟨ρ', hμρ', heq⟩ := (hup (ek ρ).1).mp hνρ
        (congrArg Subtype.val (ek.injective (Subtype.ext heq))).symm ▸ hμρ'⟩⟩
  classical
  let f : A₁ → B₁ := fun μ ↦ if h : Order.posetPointDepth μ.1 ≤ k then
      ⟨(ek ⟨μ.1, h, μ.2.2⟩).1, (ek ⟨μ.1, h, μ.2.2⟩).2.1.trans (Nat.le_succ k),
        (ek ⟨μ.1, h, μ.2.2⟩).2.2⟩
    else (hstep μ h).choose
  have hf_pos (μ : A₁) (h : Order.posetPointDepth μ.1 ≤ k) : (f μ).1 = (ek ⟨μ.1, h, μ.2.2⟩).1 :=
    congrArg (fun x : B₁ ↦ x.1) (dite_eq_left h)
  have hf_neg (μ : A₁) (h : ¬ Order.posetPointDepth μ.1 ≤ k) : f μ = (hstep μ h).choose :=
    dite_eq_right h
  have hf_d (μ : A₁) : Order.posetPointDepth (f μ).1 = Order.posetPointDepth μ.1 := by
    by_cases h : Order.posetPointDepth μ.1 ≤ k
    · rw [hf_pos μ h]; exact hek_d ⟨μ.1, h, μ.2.2⟩
    · rw [hf_neg μ h]; exact (hstep μ h).choose_spec.1.trans
        (le_antisymm μ.2.1 (Nat.succ_le_of_lt (Nat.lt_of_not_le h))).symm
  have hf_f (μ : A₁) : lab₂ (f μ).1 = lab₁ μ.1 := by
    by_cases h : Order.posetPointDepth μ.1 ≤ k
    · rw [hf_pos μ h]; exact hek_f ⟨μ.1, h, μ.2.2⟩
    · rw [hf_neg μ h]; exact (hstep μ h).choose_spec.2.1
  have hf_rel (μ : A₁) (h : ¬ Order.posetPointDepth μ.1 ≤ k)
      (ρ : {x : C₁ // Order.posetPointDepth x ≤ k ∧ x ∈ U₁}) : μ.1 < ρ.1 ↔ (f μ).1 < (ek ρ).1 :=
    (hf_neg μ h) ▸ (hstep μ h).choose_spec.2.2 ρ
  refine ⟨f, hf_pos, hf_d, hf_f, hf_rel, fun μ₁ μ₂ hle ↦ ?_⟩
  have hle' : μ₁.1 ≤ μ₂.1 := hle
  by_cases h2 : Order.posetPointDepth μ₂.1 ≤ k
  · by_cases h1 : Order.posetPointDepth μ₁.1 ≤ k
    · change (f μ₁).1 ≤ (f μ₂).1; rw [hf_pos μ₁ h1, hf_pos μ₂ h2]; exact ek.monotone hle'
    · exact Subtype.mk_le_mk.mpr (((hf_rel μ₁ h1 ⟨μ₂.1, h2, μ₂.2.2⟩).mp
        (lt_of_le_of_ne hle' fun heq ↦ h1 (heq ▸ h2))).le.trans_eq (hf_pos μ₂ h2).symm)
  · have h1d : Order.posetPointDepth μ₁.1 = k + 1 := le_antisymm μ₁.2.1
      (Nat.succ_le_of_lt
        (Nat.lt_of_not_le fun h ↦ h2 ((Order.posetPointDepth_antitone hle').trans h)))
    have h2d : Order.posetPointDepth μ₂.1 = k + 1 :=
      le_antisymm μ₂.2.1 (Nat.succ_le_of_lt (Nat.lt_of_not_le h2))
    obtain rfl : μ₁ = μ₂ := by_contra fun hne ↦ absurd (Order.posetPointDepth_strict_anti
      (lt_of_le_of_ne hle' fun heq ↦ hne (Subtype.ext heq))) (by rw [h1d, h2d]; omega)
    exact le_rfl

private lemma step_left_inv {C₁ C₂ : Type w} [PartialOrder C₁] [PartialOrder C₂]
    [Fintype C₁] [Fintype C₂] {n k : ℕ} {lab₁ : C₁ → Set (Fin n)} {lab₂ : C₂ → Set (Fin n)}
    {U₁ : UpperSet C₁} {U₂ : UpperSet C₂}
    (ek : {x : C₁ // Order.posetPointDepth x ≤ k ∧ x ∈ U₁} ≃o
      {y : C₂ // Order.posetPointDepth y ≤ k ∧ y ∈ U₂})
    {f : {x : C₁ // Order.posetPointDepth x ≤ k + 1 ∧ x ∈ U₁} →
      {y : C₂ // Order.posetPointDepth y ≤ k + 1 ∧ y ∈ U₂}}
    {g : {y : C₂ // Order.posetPointDepth y ≤ k + 1 ∧ y ∈ U₂} →
      {x : C₁ // Order.posetPointDepth x ≤ k + 1 ∧ x ∈ U₁}}
    (hf_pos : ∀ x (hx : Order.posetPointDepth x.1 ≤ k), (f x).1 = (ek ⟨x.1, hx, x.2.2⟩).1)
    (hf_d : ∀ x, Order.posetPointDepth (f x).1 = Order.posetPointDepth x.1)
    (hf_f : ∀ x, lab₂ (f x).1 = lab₁ x.1)
    (hf_rel : ∀ x, ¬ Order.posetPointDepth x.1 ≤ k →
      ∀ ρ : {x : C₁ // Order.posetPointDepth x ≤ k ∧ x ∈ U₁}, x.1 < ρ.1 ↔ (f x).1 < (ek ρ).1)
    (hg_pos : ∀ y (hy : Order.posetPointDepth y.1 ≤ k), (g y).1 = (ek.symm ⟨y.1, hy, y.2.2⟩).1)
    (hg_d : ∀ y, Order.posetPointDepth (g y).1 = Order.posetPointDepth y.1)
    (hg_f : ∀ y, lab₁ (g y).1 = lab₂ y.1)
    (hg_rel : ∀ y, ¬ Order.posetPointDepth y.1 ≤ k →
      ∀ ρ : {y : C₂ // Order.posetPointDepth y ≤ k ∧ y ∈ U₂}, y.1 < ρ.1 ↔ (g y).1 < (ek.symm ρ).1)
    (uniq₁ : ∀ μ₁ μ₂ : C₁, Order.posetPointDepth μ₁ = k + 1 → Order.posetPointDepth μ₂ = k + 1 →
      (∀ ρ, μ₁ < ρ ↔ μ₂ < ρ) → lab₁ μ₁ = lab₁ μ₂ → μ₁ = μ₂) :
    Function.LeftInverse g f := fun μ ↦ by
  by_cases h : Order.posetPointDepth μ.1 ≤ k
  · have h' : Order.posetPointDepth (f μ).1 ≤ k := (hf_d μ).le.trans h
    have h1 : (⟨(f μ).1, h', (f μ).2.2⟩ : {y // _}) = ek ⟨μ.1, h, μ.2.2⟩ := Subtype.ext (hf_pos μ h)
    exact Subtype.ext ((hg_pos (f μ) h').trans (by
      rw [h1]; exact congrArg Subtype.val (ek.symm_apply_apply ⟨μ.1, h, μ.2.2⟩)))
  · have hμd : Order.posetPointDepth μ.1 = k + 1 :=
      le_antisymm μ.2.1 (Nat.succ_le_of_lt (Nat.lt_of_not_le h))
    have h' : ¬ Order.posetPointDepth (f μ).1 ≤ k := by rw [hf_d]; exact h
    have hgd : Order.posetPointDepth (g (f μ)).1 = k + 1 := (hg_d (f μ)).trans ((hf_d μ).trans hμd)
    refine Subtype.ext (uniq₁ (g (f μ)).1 μ.1 hgd hμd (fun ρ ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩)
      ((hg_f (f μ)).trans (hf_f μ)))
    · have hρle : Order.posetPointDepth ρ ≤ k := by
        have := Order.posetPointDepth_strict_anti h1; omega
      exact (hf_rel μ h ⟨ρ, hρle, U₁.upper h1.le (g (f μ)).2.2⟩).mpr
        ((hg_rel (f μ) h' (ek ⟨ρ, hρle, U₁.upper h1.le (g (f μ)).2.2⟩)).mpr
          (by rwa [ek.symm_apply_apply]))
    · have hρle : Order.posetPointDepth ρ ≤ k := by
        have := Order.posetPointDepth_strict_anti h1; omega
      have h2 := (hg_rel (f μ) h' (ek ⟨ρ, hρle, U₁.upper h1.le μ.2.2⟩)).mp
        ((hf_rel μ h ⟨ρ, hρle, U₁.upper h1.le μ.2.2⟩).mp h1)
      rwa [ek.symm_apply_apply] at h2

/-- **Right-to-middle upset interlacing (`varHi` into `varHo`)**: `Cm(F_{Hi}(n))` embeds as the
upset `{μ | ¬ μ ≤ μ_univ}` in `Cm(F_{Ho}(n))`. -/
theorem cmPoset_varHi_embed_upset_varHo (n : ℕ) :
    let hnt : ∃ A ∈ varHo.{w}, Nontrivial A := ⟨Bundled.of TwoHo.{w},
      (@mem_varHo_iff (Bundled.of TwoHo.{w})).mpr TwoHi.instIsHilbertZeroStructure,
      TwoHi.instNontrivial⟩
    let μUniv : CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n) :=
      ⟨muLayer1Ho varHo.{w} isEquationalVariety_varHo Set.Subset.rfl hnt n Set.univ,
        muLayer1Ho_isCompletelyMeetIrred _ Set.Subset.rfl hnt⟩
    ∃ e : CmPoset hilbertLanguage (FreeHi varHi.{w} n) ↪o
      CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n),
      Set.range e = {μ | ¬ μ ≤ μUniv} ∧ (∀ x y, e x ≤ y → ∃ z, e z = y) := by
  dsimp only
  let hntHo : ∃ A ∈ varHo.{w}, Nontrivial A := ⟨Bundled.of TwoHo.{w},
    (@mem_varHo_iff (Bundled.of TwoHo.{w})).mpr TwoHi.instIsHilbertZeroStructure,
    TwoHi.instNontrivial⟩
  let hntHi : ∃ A ∈ varHi.{w}, Nontrivial A := ⟨Bundled.of TwoHi.{w},
    (@mem_varHi_iff (Bundled.of TwoHi.{w})).mpr
      (instIsHilbertStructureOfHilbertStructure TwoHi.{w}),
    TwoHi.instNontrivial⟩
  let μUniv : CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n) :=
    ⟨muLayer1Ho varHo.{w} isEquationalVariety_varHo Set.Subset.rfl hntHo n Set.univ,
      muLayer1Ho_isCompletelyMeetIrred _ Set.Subset.rfl hntHo⟩
  let _ := finite_freeAlgebra_hi isEquationalVariety_varHi Set.Subset.rfl n
  let _ := finite_freeAlgebra_ho isEquationalVariety_varHo Set.Subset.rfl n
  let _ := fintypeCmPoset (L := hilbertLanguage) (M := FreeHi varHi.{w} n)
  let _ := fintypeCmPoset (L := hilbertZeroLanguage) (M := FreeHo varHo.{w} n)
  let C₁ := CmPoset hilbertLanguage (FreeHi varHi.{w} n)
  let C₂ := CmPoset hilbertZeroLanguage (FreeHo varHo.{w} n)
  let hF₁ := freeAlgebra_mem_varHi isEquationalVariety_varHi Set.Subset.rfl n
  let hF₂ := freeAlgebra_mem_varHo isEquationalVariety_varHo Set.Subset.rfl n
  have hd₁ : IsDistribLattice (hilbertLanguage.Congruence (FreeHi varHi.{w} n)) :=
    isCongruenceDistributive_iff.mp (isCongruenceDistributiveClass_varHi _ hF₁)
  have hd₂ : IsDistribLattice (hilbertZeroLanguage.Congruence (FreeHo varHo.{w} n)) := by
    let _ := hilbertZeroToHilbertStr (FreeHo varHo.{w} n)
    have hCD : IsDistribLattice (@Congruence hilbertLanguage (FreeHo varHo.{w} n) _) :=
      isCongruenceDistributive_iff.mp
        (isCongruenceDistributiveClass_varHi _ (mem_varHi_hilbertZeroToHilbert hF₂))
    exact OrderIso.isDistribLattice (hoConToHi (FreeHo varHo.{w} n)).symm
  let U₁ : UpperSet C₁ := ⟨Set.univ, fun _ _ _ _ ↦ Set.mem_univ _⟩
  let U₂ : UpperSet C₂ := ⟨{ν | ¬ ν ≤ μUniv}, fun _ _ hle hν h ↦ hν (hle.trans h)⟩
  let A (k : ℕ) := {μ : C₁ // Order.posetPointDepth μ ≤ k ∧ μ ∈ U₁}
  let B (k : ℕ) := {ν : C₂ // Order.posetPointDepth ν ≤ k ∧ ν ∈ U₂}
  have hμUniv_depth : Order.posetPointDepth μUniv = 1 :=
    Order.mem_depthLayer_iff.mp (muLayer1Ho_mem_depthLayer_one _ Set.Subset.rfl hntHo Set.univ)
  have hind : ∀ k : ℕ, ∃ e : A k ≃o B k,
      (∀ μ : A k, Order.posetPointDepth (e μ).1 = Order.posetPointDepth μ.1) ∧
      (∀ μ : A k, freeOneSetHo (e μ).1.1 = freeOneSetHi μ.1.1) := fun k ↦ by
    induction k with
    | zero =>
      have : IsEmpty (A 0) :=
        ⟨fun μ ↦ by have := Order.one_le_posetPointDepth μ.1; have := μ.2.1; omega⟩
      have : IsEmpty (B 0) :=
        ⟨fun ν ↦ by have := Order.one_le_posetPointDepth ν.1; have := ν.2.1; omega⟩
      exact ⟨⟨⟨isEmptyElim, isEmptyElim, fun μ ↦ isEmptyElim μ, fun ν ↦ isEmptyElim ν⟩,
        fun {μ} ↦ isEmptyElim μ⟩, fun μ ↦ isEmptyElim μ, fun μ ↦ isEmptyElim μ⟩
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hdA (μ : A 1) : Order.posetPointDepth μ.1 = 1 := by
          have := Order.one_le_posetPointDepth μ.1; have := μ.2.1; omega
        have hdB (ν : B 1) : Order.posetPointDepth ν.1 = 1 := by
          have := Order.one_le_posetPointDepth ν.1; have := ν.2.1; omega
        have hJ_hi (μ : A 1) : freeOneSetHi μ.1.1 ≠ Set.univ := fun huniv ↦
          μ.1.2.ne_top (hi_congruence_eq_top_of_one_iot hF₁ μ.1.1 fun i ↦ by
            rw [← mem_freeOneSetHi_iff, huniv]; trivial)
        have hJ_ho (ν : B 1) : freeOneSetHo ν.1.1 ≠ Set.univ := fun huniv ↦ by
          obtain ⟨J, hJ⟩ := ((lem_P1_ho isEquationalVariety_varHo Set.Subset.rfl hntHo n).1 ▸
            Order.mem_depthLayer_iff.mpr (hdB ν) : ν.1 ∈ _)
          have hJu : J = Set.univ := Set.ext fun i ↦ (muLayer1Ho_one_iot_iff _ Set.Subset.rfl hntHo
            J i).symm.trans (by rw [← hJ, ← mem_freeOneSetHo_iff, huniv])
          exact ν.2.2 (le_of_eq (Subtype.ext (hJ.trans (hJu ▸ rfl))))
        let toFun : A 1 → B 1 := fun μ ↦
          ⟨⟨muLayer1Ho varHo.{w} isEquationalVariety_varHo Set.Subset.rfl hntHo n
              (freeOneSetHi μ.1.1), muLayer1Ho_isCompletelyMeetIrred _ Set.Subset.rfl hntHo⟩,
            (Order.mem_depthLayer_iff.mp
              (muLayer1Ho_mem_depthLayer_one _ Set.Subset.rfl hntHo _)).le,
            fun hle ↦ by
              let ν : C₂ := ⟨muLayer1Ho varHo.{w} isEquationalVariety_varHo Set.Subset.rfl hntHo n
                (freeOneSetHi μ.1.1), muLayer1Ho_isCompletelyMeetIrred _ Set.Subset.rfl hntHo⟩
              have hd : Order.posetPointDepth ν = 1 :=
                Order.mem_depthLayer_iff.mp (muLayer1Ho_mem_depthLayer_one _ Set.Subset.rfl hntHo _)
              have heq : ν = μUniv := by_contra fun hne ↦ by
                have := Order.posetPointDepth_strict_anti (lt_of_le_of_ne hle hne)
                rw [hd, hμUniv_depth] at this; omega
              have heq' : (muLayer1Ho varHo.{w} isEquationalVariety_varHo Set.Subset.rfl hntHo n
                  (freeOneSetHi μ.1.1)) =
                  muLayer1Ho varHo.{w} isEquationalVariety_varHo Set.Subset.rfl hntHo n Set.univ :=
                congrArg Subtype.val heq
              exact hJ_hi μ (Set.ext fun i ↦
                (muLayer1Ho_one_iot_iff _ Set.Subset.rfl hntHo (freeOneSetHi μ.1.1) i).symm.trans
                  (by rw [heq']
                      exact muLayer1Ho_one_iot_iff _ Set.Subset.rfl hntHo Set.univ i))⟩
        let invFun : B 1 → A 1 := fun ν ↦
          ⟨⟨muLayer1Hi varHi.{w} isEquationalVariety_varHi Set.Subset.rfl hntHi n
              (freeOneSetHo ν.1.1),
              muLayer1Hi_isCompletelyMeetIrred _ Set.Subset.rfl hntHi (hJ_ho ν)⟩,
            (Order.mem_depthLayer_iff.mp
              (muLayer1Hi_mem_depthLayer_one _ Set.Subset.rfl hntHi (hJ_ho ν))).le,
            Set.mem_univ _⟩
        have hleft : Function.LeftInverse invFun toFun := fun μ ↦ by
          obtain ⟨J, _, hμ⟩ := ((lem_P1_hi isEquationalVariety_varHi Set.Subset.rfl hntHi n).1 ▸
            Order.mem_depthLayer_iff.mpr (hdA μ) : μ.1 ∈ _)
          have hJ : freeOneSetHo (toFun μ).1.1 = J := Set.ext fun i ↦ by
            change i ∈ freeOneSetHo (muLayer1Ho varHo.{w} isEquationalVariety_varHo
              Set.Subset.rfl hntHo n (freeOneSetHi μ.1.1)) ↔ i ∈ J
            rw [mem_freeOneSetHo_iff, muLayer1Ho_one_iot_iff _ Set.Subset.rfl hntHo _ i,
              mem_freeOneSetHi_iff, hμ]
            exact muLayer1Hi_one_iot_iff _ Set.Subset.rfl hntHi J i
          exact Subtype.ext (Subtype.ext (by change muLayer1Hi _ _ _ _ _ _ = μ.1.1; rw [hJ, ← hμ]))
        have hright : Function.RightInverse invFun toFun := fun ν ↦ by
          obtain ⟨J, hJ⟩ := ((lem_P1_ho isEquationalVariety_varHo Set.Subset.rfl hntHo n).1 ▸
            Order.mem_depthLayer_iff.mpr (hdB ν) : ν.1 ∈ _)
          have hJ' : freeOneSetHi (invFun ν).1.1 = J := Set.ext fun i ↦ by
            change i ∈ freeOneSetHi (muLayer1Hi varHi.{w} isEquationalVariety_varHi
              Set.Subset.rfl hntHi n (freeOneSetHo ν.1.1)) ↔ i ∈ J
            rw [mem_freeOneSetHi_iff, muLayer1Hi_one_iot_iff _ Set.Subset.rfl hntHi _ i,
              mem_freeOneSetHo_iff, hJ]
            exact muLayer1Ho_one_iot_iff _ Set.Subset.rfl hntHo J i
          exact Subtype.ext (Subtype.ext (by change muLayer1Ho _ _ _ _ _ _ = ν.1.1; rw [hJ', ← hJ]))
        refine ⟨⟨⟨toFun, invFun, hleft, hright⟩, fun {μ₁ μ₂} ↦ ?_⟩,
          fun μ ↦ (hdB (toFun μ)).trans (hdA μ).symm, fun μ ↦ Set.ext fun i ↦ ?_⟩
        · have h1 : toFun μ₁ ≤ toFun μ₂ ↔ toFun μ₁ = toFun μ₂ := ⟨fun h ↦ by_contra fun hne ↦ by
            have := Order.posetPointDepth_strict_anti
              (lt_of_le_of_ne h (fun heq ↦ hne (Subtype.ext heq)) : (toFun μ₁).1 < (toFun μ₂).1)
            rw [hdB (toFun μ₁), hdB (toFun μ₂)] at this; omega, le_of_eq⟩
          have h2 : μ₁ ≤ μ₂ ↔ μ₁ = μ₂ := ⟨fun h ↦ by_contra fun hne ↦ by
            have := Order.posetPointDepth_strict_anti
              (lt_of_le_of_ne h (fun heq ↦ hne (Subtype.ext heq)) : μ₁.1 < μ₂.1)
            rw [hdA μ₁, hdA μ₂] at this; omega, le_of_eq⟩
          exact h1.trans (hleft.injective.eq_iff.trans h2.symm)
        · change i ∈ freeOneSetHo (muLayer1Ho varHo.{w} isEquationalVariety_varHo
            Set.Subset.rfl hntHo n (freeOneSetHi μ.1.1)) ↔ i ∈ freeOneSetHi μ.1.1
          rw [mem_freeOneSetHo_iff]
          exact muLayer1Ho_one_iot_iff _ Set.Subset.rfl hntHo (freeOneSetHi μ.1.1) i
      · obtain ⟨ek, hek_d, hek_f⟩ := ih
        have hk2 : 2 ≤ k + 1 := Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr hk0)
        have hgen1 := (lem_layers_hi n).1 (k + 1) hk2
        have hgen2 := (lem_layers_ho n).1 (k + 1) hk2
        have hgen1g := (lem_layers_gen_hi isEquationalVariety_varHi Set.Subset.rfl n).1 (k + 1) hk2
        have hgen2g := (lem_layers_gen_ho isEquationalVariety_varHo Set.Subset.rfl n).1 (k + 1) hk2
        have hinf1 (G : UpperSet C₁) :
            freeOneSetHi (⨅ ρ ∈ (G : Set C₁), ρ.1) = ⋂ ρ ∈ (G : Set C₁), freeOneSetHi ρ.1 := by
          ext i; simp only [mem_freeOneSetHi_iff, Congruence.iInf_rel, Set.mem_iInter]
        have hinf2 (G : UpperSet C₂) :
            freeOneSetHo (⨅ ν ∈ (G : Set C₂), ν.1) = ⋂ ν ∈ (G : Set C₂), freeOneSetHo ν.1 := by
          ext i; simp only [mem_freeOneSetHo_iff, Congruence.iInf_rel, Set.mem_iInter]
        have hdesc1 (μ : C₁) (hμd : Order.posetPointDepth μ = k + 1) (_ : μ ∈ U₁) :
            let G : UpperSet C₁ := ⟨{ρ | μ < ρ}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
            (G : Set C₁) ⊆ ⋃ r ∈ Finset.Icc 1 k, Order.depthLayer C₁ r ∧
            ((G : Set C₁) ∩ Order.depthLayer C₁ k).Nonempty ∧
            freeOneSetHi μ.1 ⊆ (⋂ ρ ∈ (G : Set C₁), freeOneSetHi ρ.1) ∧
            freeOneSetHi μ.1 ≠ (⋂ ρ ∈ (G : Set C₁), freeOneSetHi ρ.1) := by
          obtain ⟨hG, hGne, hLsub, hLne, _, _⟩ := hgen1g.2 μ (Order.mem_depthLayer_iff.mpr hμd)
          exact ⟨by simpa using hG, by simpa using hGne, hinf1 _ ▸ hLsub, hinf1 _ ▸ hLne⟩
        have hdesc2 (ν : C₂) (hνd : Order.posetPointDepth ν = k + 1) (_ : ν ∈ U₂) :
            let G : UpperSet C₂ := ⟨{η | ν < η}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
            (G : Set C₂) ⊆ ⋃ r ∈ Finset.Icc 1 k, Order.depthLayer C₂ r ∧
            ((G : Set C₂) ∩ Order.depthLayer C₂ k).Nonempty ∧
            freeOneSetHo ν.1 ⊆ (⋂ η ∈ (G : Set C₂), freeOneSetHo η.1) ∧
            freeOneSetHo ν.1 ≠ (⋂ η ∈ (G : Set C₂), freeOneSetHo η.1) := by
          obtain ⟨hG, hGne, hLsub, hLne, _, _⟩ := hgen2g.2 ν (Order.mem_depthLayer_iff.mpr hνd)
          exact ⟨by simpa using hG, by simpa using hGne, hinf2 _ ▸ hLsub, hinf2 _ ▸ hLne⟩
        have hmk1 (G : UpperSet C₁) (L : Set (Fin n))
            (hG : (G : Set C₁) ⊆ ⋃ r ∈ Finset.Icc 1 k, Order.depthLayer C₁ r)
            (hGne : ((G : Set C₁) ∩ Order.depthLayer C₁ k).Nonempty)
            (hLs : L ⊆ ⋂ ρ ∈ (G : Set C₁), freeOneSetHi ρ.1)
            (hLn : L ≠ ⋂ ρ ∈ (G : Set C₁), freeOneSetHi ρ.1) :
            ∃ μ : C₁, Order.posetPointDepth μ = k + 1 ∧ freeOneSetHi μ.1 = L ∧
              (∀ ρ : C₁, μ < ρ ↔ ρ ∈ G) := by
          obtain ⟨hμ, hd, hcov, hf⟩ := hgen1.1 G L (by simpa using hG) (by simpa using hGne)
            (hinf1 G ▸ hLs) (hinf1 G ▸ hLn)
          exact ⟨⟨_, hμ⟩, hd, hf, lt_iff_mem_of_cmCover_eq_iInf hd₁ ⟨_, hGne.some_mem.1⟩ hcov⟩
        have hmk2 (G : UpperSet C₂) (L : Set (Fin n))
            (hG : (G : Set C₂) ⊆ ⋃ r ∈ Finset.Icc 1 k, Order.depthLayer C₂ r)
            (hGne : ((G : Set C₂) ∩ Order.depthLayer C₂ k).Nonempty)
            (hLs : L ⊆ ⋂ ν ∈ (G : Set C₂), freeOneSetHo ν.1)
            (hLn : L ≠ ⋂ ν ∈ (G : Set C₂), freeOneSetHo ν.1) :
            ∃ ν : C₂, Order.posetPointDepth ν = k + 1 ∧ freeOneSetHo ν.1 = L ∧
              (∀ η : C₂, ν < η ↔ η ∈ G) := by
          obtain ⟨hν, hd, hcov, hf⟩ := hgen2.1 G L (by simpa using hG) (by simpa using hGne)
            (hinf2 G ▸ hLs) (hinf2 G ▸ hLn)
          exact ⟨⟨_, hν⟩, hd, hf, lt_iff_mem_of_cmCover_eq_iInf hd₂ ⟨_, hGne.some_mem.1⟩ hcov⟩
        have hcl2 (ν : C₂) (hνd : Order.posetPointDepth ν = k + 1)
            (hall : ∀ η : C₂, ν < η → η ∈ U₂) : ν ∈ U₂ := fun hle ↦
          hall μUniv (lt_of_le_of_ne hle fun heq ↦ by
            have := congrArg Order.posetPointDepth heq
            rw [hνd, hμUniv_depth] at this; omega) le_rfl
        obtain ⟨f, hf_pos, hf_d, hf_f, hf_rel, hf_mono⟩ := layerStepFun
          (fun μ : C₁ ↦ freeOneSetHi μ.1) (fun ν : C₂ ↦ freeOneSetHo ν.1)
          U₁ U₂ ek hek_d hek_f hdesc1 hmk2 hcl2
        obtain ⟨g, hg_pos, hg_d, hg_f, hg_rel, hg_mono⟩ := layerStepFun
          (fun ν : C₂ ↦ freeOneSetHo ν.1) (fun μ : C₁ ↦ freeOneSetHi μ.1)
          U₂ U₁ ek.symm
          (fun ν ↦ (hek_d (ek.symm ν)).symm.trans
            (congrArg (fun x : B k ↦ Order.posetPointDepth x.1) (ek.apply_symm_apply ν)))
          (fun ν ↦ (hek_f (ek.symm ν)).symm.trans
            (congrArg (fun x : B k ↦ freeOneSetHo x.1.1) (ek.apply_symm_apply ν)))
          hdesc2 hmk1 (fun _ _ _ ↦ Set.mem_univ _)
        have hleft := step_left_inv (lab₁ := fun μ : C₁ ↦ freeOneSetHi μ.1)
          (lab₂ := fun ν : C₂ ↦ freeOneSetHo ν.1) ek hf_pos hf_d hf_f hf_rel hg_pos hg_d hg_f
          hg_rel fun μ₁ μ₂ h1d h2d hrel hfeq ↦ by
            have hmid : muNextHi hF₁ ⟨{ρ | μ₁ < ρ}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
                  (freeOneSetHi μ₁.1) (mastingQuot_mem_varHi hF₁ _) =
                muNextHi hF₁ ⟨{ρ | μ₂ < ρ}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
                  (freeOneSetHi μ₂.1) (mastingQuot_mem_varHi hF₁ _) := by
              have hGeq : (⟨{ρ | μ₁ < ρ}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩ :
                    UpperSet C₁) = ⟨{ρ | μ₂ < ρ}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩ :=
                    SetLike.coe_injective (Set.ext fun ρ ↦ hrel ρ)
              have hmu_eq : ∀ {G₁ G₂ : UpperSet C₁} (_ : G₁ = G₂) {L₁ L₂ : Set (Fin n)}
                  (_ : L₁ = L₂) hM₁ hM₂, muNextHi hF₁ G₁ L₁ hM₁ = muNextHi hF₁ G₂ L₂ hM₂ := by
                rintro _ _ rfl _ _ rfl _ _; rfl
              exact hmu_eq hGeq hfeq _ _
            exact Subtype.ext
              (((hgen1.2 μ₁ (Order.mem_depthLayer_iff.mpr h1d)).trans hmid).trans
                (hgen1.2 μ₂ (Order.mem_depthLayer_iff.mpr h2d)).symm)
        have hright := step_left_inv (lab₁ := fun ν : C₂ ↦ freeOneSetHo ν.1)
          (lab₂ := fun μ : C₁ ↦ freeOneSetHi μ.1) ek.symm hg_pos hg_d hg_f hg_rel hf_pos hf_d
          hf_f hf_rel fun ν₁ ν₂ h1d h2d hrel hfeq ↦ by
            have hmid : muNextHo hF₂ ⟨{η | ν₁ < η}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
                  (freeOneSetHo ν₁.1) (mastingQuot_mem_varHo hF₂ _) =
                muNextHo hF₂ ⟨{η | ν₂ < η}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
                  (freeOneSetHo ν₂.1) (mastingQuot_mem_varHo hF₂ _) := by
              have hGeq : (⟨{η | ν₁ < η}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩ :
                    UpperSet C₂) = ⟨{η | ν₂ < η}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩ :=
                    SetLike.coe_injective (Set.ext fun η ↦ hrel η)
              have hmu_eq : ∀ {G₁ G₂ : UpperSet C₂} (_ : G₁ = G₂) {L₁ L₂ : Set (Fin n)}
                  (_ : L₁ = L₂) hM₁ hM₂, muNextHo hF₂ G₁ L₁ hM₁ = muNextHo hF₂ G₂ L₂ hM₂ := by
                rintro _ _ rfl _ _ rfl _ _; rfl
              exact hmu_eq hGeq hfeq _ _
            exact Subtype.ext
              (((hgen2.2 ν₁ (Order.mem_depthLayer_iff.mpr h1d)).trans hmid).trans
                (hgen2.2 ν₂ (Order.mem_depthLayer_iff.mpr h2d)).symm)
        exact ⟨⟨⟨f, g, hleft, hright⟩, fun {μ₁ μ₂} ↦
          ⟨fun h ↦ hleft μ₁ ▸ hleft μ₂ ▸ hg_mono h, fun h ↦ hf_mono h⟩⟩, hf_d, hf_f⟩
  obtain ⟨en, _, _⟩ := hind (n + 1)
  have hμ_depth (μ : C₁) : Order.posetPointDepth μ ≤ n + 1 := by
    have := Order.posetPointDepth_le_posetDepth μ; rw [(lem_layers_hi n).2.1] at this; omega
  have hν_depth (ν : C₂) : Order.posetPointDepth ν ≤ n + 1 := by
    have := Order.posetPointDepth_le_posetDepth ν; rw [(lem_layers_ho n).2.1] at this; exact this
  let e : C₁ ↪o C₂ :=
    { toFun := fun μ ↦ (en ⟨μ, hμ_depth μ, Set.mem_univ _⟩).1
      inj' := fun _ _ h ↦ congrArg Subtype.val (en.injective (Subtype.ext h))
      map_rel_iff' := fun {μ₁ μ₂} ↦ en.le_iff_le (x := ⟨μ₁, hμ_depth μ₁, Set.mem_univ _⟩)
        (y := ⟨μ₂, hμ_depth μ₂, Set.mem_univ _⟩) }
  have hrange : Set.range e = {ν : C₂ | ¬ ν ≤ μUniv} := by
    ext ν; refine ⟨fun ⟨μ, hμ⟩ ↦ hμ ▸ (en ⟨μ, hμ_depth μ, Set.mem_univ _⟩).2.2, fun hν ↦ ?_⟩
    exact ⟨(en.symm ⟨ν, hν_depth ν, hν⟩).1,
      congrArg Subtype.val (en.apply_symm_apply ⟨ν, hν_depth ν, hν⟩)⟩
  refine ⟨e, hrange, fun x y hxy ↦ ?_⟩; change y ∈ Set.range e; rw [hrange]
  have hx : e x ∈ Set.range e := ⟨x, rfl⟩; rw [hrange] at hx; exact fun hle ↦ hx (hxy.trans hle)

private lemma ultramem_finset_of_mem_univ {ι α : Type*} (U : Ultrafilter ι) [Finite α]
    (f : ι → α) : ∃ a : α, {i : ι | f i = a} ∈ U := by
  let _ := Fintype.ofFinite α; let _ := Classical.decEq α
  have hmem : ∀ s : Finset α, {i : ι | f i ∈ s} ∈ U → ∃ a ∈ s, {i : ι | f i = a} ∈ U := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => intro h; simp [Set.ofPred_false] at h
    | @insert a s _ ih =>
      intro h; have hu : {i : ι | f i ∈ insert a s} = {i : ι | f i = a} ∪ {i : ι | f i ∈ s} := by
        ext i; simp
      rcases Ultrafilter.union_mem_iff.mp (hu ▸ h) with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨b, hbs, hb⟩ := ih hs; exact ⟨b, Finset.mem_insert_of_mem hbs, hb⟩
  obtain ⟨a, _, ha⟩ := hmem Finset.univ ((show {i : ι | f i ∈ (Finset.univ : Finset α)} = Set.univ
    from by ext; simp) ▸ U.univ_mem)
  exact ⟨a, ha⟩

private lemma isPrime_of_isCompletelyMeetIrred_distrib {α : Type*} [CompleteLattice α]
    [IsDistribLattice α] {θ : α} (hθ : IsCompletelyMeetIrred θ) (a b : α) (hab : a ⊓ b ≤ θ) :
    a ≤ θ ∨ b ≤ θ := by
  by_contra hno; push Not at hno
  have hs (x : α) (hx : ¬ x ≤ θ) : sInf {c : α | θ < c} ≤ θ ⊔ x :=
    sInf_le (lt_of_le_of_ne le_sup_left fun h ↦ hx (le_sup_right.trans_eq h.symm))
  exact (isCompletelyMeetIrred_iff_lt_sInf.mp hθ).not_ge
    ((le_inf (hs a hno.1) (hs b hno.2)).trans ((IsDistribLattice.le_sup_inf θ a b).trans
      (sup_le le_rfl hab)))

private lemma mem_classHS_singleton_of_si_mem_classHSP_of_finite_cd {L : Language.{0, 0}}
    [L.IsAlgebraic] {M : Bundled.{w} L.Structure} [Finite M]
    (hCD : IsCongruenceDistributiveClass (classHSP {M}))
    {D : Bundled.{w} L.Structure} (hD : D ∈ classHSP {M}) (hSI : IsSubdirectlyIrreducible L D) :
    D ∈ classH (classS {M}) := by
  obtain ⟨S₀, ⟨P₀, ⟨ι, A, hA, ⟨e₁⟩⟩, ⟨e₀⟩⟩, f, hf⟩ := hD
  have _ : IsDistribLattice (L.Congruence S₀) := isCongruenceDistributive_iff.mp
    (hCD S₀ (subset_classH _ (mem_classS_of_embedding ⟨ι, A, hA, ⟨e₁⟩⟩ e₀)))
  let e : S₀ ↪[L] ∀ i, A i := e₁.toEmbedding.comp e₀; let θ : L.Congruence S₀ := Congruence.ker f
  have eD : θ.Quotient ≃[L] D := Congruence.quotientKerEquivOfSurjective f hf
  have hθ : IsCompletelyMeetIrred θ :=
    Congruence.isSubdirectlyIrreducible_quotient_iff.mp (eD.isSubdirectlyIrreducible_iff.mpr hSI)
  have hAe (i : ι) : A i ≃[L] M := hA i ▸ Language.Equiv.refl L M
  let φ : ι → S₀ →[L] M := fun i ↦ (hAe i).toHom.comp
    ((Hom.proj L (fun j ↦ (A j : Type w)) i).comp e.toHom)
  let η : Set ι → L.Congruence S₀ := fun J ↦ ⨅ j ∈ J, Congruence.ker (φ j)
  have hη_empty : η ∅ = ⊤ := by ext; simp [η]
  have hη_univ : η Set.univ = ⊥ := by
    ext x y; simp only [η, Set.mem_univ, iInf_pos, Congruence.iInf_rel, Congruence.ker_rel,
      Congruence.bot_rel]
    exact ⟨fun h ↦ e.injective (funext fun i ↦ (hAe i).injective (h i)), fun h i ↦ congrArg (φ i) h⟩
  have hη_union (J₁ J₂ : Set ι) : η (J₁ ∪ J₂) = η J₁ ⊓ η J₂ := by
    ext; simp only [η, Set.mem_union, Congruence.inf_rel, Congruence.iInf_rel,
      Congruence.ker_rel, or_imp, forall_and]
  have hη_anti {J₁ J₂ : Set ι} (h : J₁ ⊆ J₂) : η J₂ ≤ η J₁ := fun x y hxy ↦ by
    simp only [η, Congruence.iInf_rel] at hxy ⊢; exact fun j hj ↦ hxy j (h hj)
  let F : Filter ι :=
    { sets := {J : Set ι | ¬ (η Jᶜ ≤ θ)}
      univ_sets := by change ¬ (η Set.univᶜ ≤ θ); simp [hη_empty, hθ.ne_top]
      sets_of_superset := fun hJ₁ hsub hle ↦
        hJ₁ ((hη_anti (Set.compl_subset_compl.mpr hsub)).trans hle)
      inter_sets := fun hJ₁ hJ₂ hle ↦ by
        rw [Set.compl_inter, hη_union] at hle
        exact (isPrime_of_isCompletelyMeetIrred_distrib hθ _ _ hle).elim hJ₁ hJ₂ }
  have hF_neBot : F.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    have hempty : (∅ : Set ι) ∈ F := hbot ▸ Filter.mem_bot
    change ¬ (η ∅ᶜ ≤ θ) at hempty; simp [hη_univ] at hempty
  obtain ⟨U, hUF⟩ := Ultrafilter.exists_le F
  let ηU : L.Congruence S₀ := ⨆ J : {J : Set ι // J ∈ U}, η J.1
  have hηU_le_θ : ηU ≤ θ := iSup_le fun J ↦ by
    have hJc : J.1ᶜ ∉ F := fun h ↦ (Ultrafilter.compl_notMem_iff.mpr J.2) (hUF h)
    change ¬ ¬ (η (J.1ᶜ)ᶜ ≤ θ) at hJc; rwa [compl_compl, not_not] at hJc
  choose g hg using fun x : S₀ ↦ ultramem_finset_of_mem_univ U fun i ↦ φ i x
  let gHom : S₀ →[L] M := ⟨g, fun {n} fn xs ↦ by
    have hall : ({i : ι | φ i (Structure.funMap fn xs) = g (Structure.funMap fn xs)} ∩
        ⋂ j : Fin n, {i : ι | φ i (xs j) = g (xs j)}) ∈ U :=
      Filter.inter_mem (hg _) ((Filter.iInter_mem).mpr fun j ↦ hg (xs j))
    obtain ⟨i, hi₀, hij⟩ := U.nonempty_of_mem hall; rw [Set.mem_iInter] at hij
    calc g (Structure.funMap fn xs) = φ i (Structure.funMap fn xs) := hi₀.symm
      _ = Structure.funMap fn (fun j ↦ φ i (xs j)) := (φ i).map_fun fn xs
      _ = Structure.funMap fn (fun j ↦ g (xs j)) :=
        congrArg (Structure.funMap fn) (funext fun j ↦ hij j), fun r _ ↦ isEmptyElim r⟩
  have hηU_le_ker : ηU ≤ Congruence.ker gHom := iSup_le fun J x y hxy ↦ by
    obtain ⟨i, hiJ, hix, hiy⟩ := U.nonempty_of_mem
      (Filter.inter_mem J.2 (Filter.inter_mem (hg x) (hg y)))
    simp only [η, Congruence.iInf_rel, Congruence.ker_rel] at hxy
    exact hix.symm.trans ((hxy i hiJ).trans hiy)
  have hker_le_ηU : Congruence.ker gHom ≤ ηU := fun x y hxy ↦ by
    refine le_iSup (fun J : {J : Set ι // J ∈ U} ↦ η J.1)
      ⟨{i | φ i x = g x} ∩ {i | φ i y = g y}, Filter.inter_mem (hg x) (hg y)⟩ ?_
    simp only [η, Congruence.iInf_rel, Congruence.ker_rel]
    exact fun j hj ↦ hj.1.trans (((Congruence.ker_rel gHom).mp hxy).trans hj.2.symm)
  let emb : ηU.Quotient ↪[L] M := ⟨⟨ηU.lift gHom hηU_le_ker,
    (ηU.injective_lift_iff hηU_le_ker).mpr (le_antisymm hηU_le_ker hker_le_ηU)⟩,
    (ηU.lift gHom hηU_le_ker).map_fun', fun r _ ↦ isEmptyElim r⟩
  let q : Bundled.of (c := L.Structure) ηU.Quotient →[L] D :=
    eD.toHom.comp (ηU.lift θ.quotMk (hηU_le_θ.trans_eq θ.ker_quotMk.symm))
  exact mem_classH_of_surjective (mem_classS_of_embedding (Set.mem_singleton M) emb) q fun y ↦ by
    obtain ⟨x, hx⟩ := θ.quotMk_surjective (eD.symm y); refine ⟨ηU.quotMk x, ?_⟩
    change eD (ηU.lift θ.quotMk (hηU_le_θ.trans_eq θ.ker_quotMk.symm) (ηU.quotMk x)) = y
    rw [ηU.lift_quotMk, hx, eD.apply_symm_apply]

private noncomputable def mastingThreeVCollapse :
    let _ := hilbertStructure (Masting ThreeVHilbert); let _ := hilbertStructure ThreeVHilbert
    Masting ThreeVHilbert →[hilbertLanguage] ThreeVHilbert :=
  let _ := hilbertStructure (Masting ThreeVHilbert); let _ := hilbertStructure ThreeVHilbert
  let f : Masting ThreeVHilbert → ThreeVHilbert :=
    fun x ↦ match x.toOption with | none => ⊤ | some a => a
  ⟨f, fun {n} fn xs ↦ match n, fn with
    | 0, .one => rfl
    | 2, .imp => by
      change f (xs 0 ⇨ xs 1) = f (xs 0) ⇨ f (xs 1)
      rcases Masting.eq_top_or_exists_of (xs 0) with h0 | ⟨a, h0⟩ <;>
        rcases Masting.eq_top_or_exists_of (xs 1) with h1 | ⟨b, h1⟩ <;> first
        | (simp [h0, h1, f, HilbertAlgebra.himp_self, HilbertAlgebra.top_himp,
            HilbertAlgebra.himp_top]; done)
        | (rw [h0, h1]; dsimp [f]; rw [Masting.of_himp_of]
           by_cases hab : a ⇨ b = ⊤ <;> simp [hab, Masting.toOption_of]),
    fun r _ ↦ isEmptyElim r⟩

private lemma threeV_left_himp_right : ThreeVHilbert.left ⇨ ThreeVHilbert.right = .right := by
  have h1 : ThreeVHilbert.left ⇨ ThreeVHilbert.right ≠ .top := fun h ↦
    ThreeVHilbert.not_exists_common_lower_bound
      ⟨.left, HilbertAlgebra.hilbertLe_refl _, (HilbertAlgebra.hilbertLe_iff _ _).mpr h⟩
  have h2 : ThreeVHilbert.left ⇨ ThreeVHilbert.right ≠ .left := fun h ↦
    ThreeVHilbert.not_exists_common_lower_bound
      ⟨ThreeVHilbert.right, h ▸ HilbertAlgebra.hilbertLe_himp_right ThreeVHilbert.right
        ThreeVHilbert.left, HilbertAlgebra.hilbertLe_refl _⟩
  cases h : ThreeVHilbert.left ⇨ ThreeVHilbert.right
  · exact absurd h h2
  · rfl
  · exact absurd h h1

private lemma threeV_right_himp_left : ThreeVHilbert.right ⇨ ThreeVHilbert.left = .left := by
  have h1 : ThreeVHilbert.right ⇨ ThreeVHilbert.left ≠ .top := fun h ↦
    ThreeVHilbert.not_exists_common_lower_bound
      ⟨.right, (HilbertAlgebra.hilbertLe_iff _ _).mpr h, HilbertAlgebra.hilbertLe_refl _⟩
  have h2 : ThreeVHilbert.right ⇨ ThreeVHilbert.left ≠ .right := fun h ↦
    ThreeVHilbert.not_exists_common_lower_bound
      ⟨ThreeVHilbert.left, HilbertAlgebra.hilbertLe_refl _,
        h ▸ HilbertAlgebra.hilbertLe_himp_right ThreeVHilbert.left ThreeVHilbert.right⟩
  cases h : ThreeVHilbert.right ⇨ ThreeVHilbert.left
  · rfl
  · exact absurd h h2
  · exact absurd h h1

private def threeVToTwoHi (z : ThreeVHilbert) (hz : z ≠ .top) :
    let _ := hilbertStructure ThreeVHilbert; ThreeVHilbert →[hilbertLanguage] TwoHi.{0} :=
  let _ := hilbertStructure ThreeVHilbert
  let f : ThreeVHilbert → TwoHi.{0} := fun x ↦ if x = z then TwoHi.zero else TwoHi.one
  ⟨f, fun {n} fn xs ↦ match n, fn with
    | 0, .one => by
      change (if (⊤ : ThreeVHilbert) = z then TwoHi.zero else TwoHi.one) = TwoHi.one
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hz
    | 2, .imp => by
      change f (xs 0 ⇨ xs 1) = f (xs 0) ⇨ f (xs 1)
      have htop : (⊤ : ThreeVHilbert) = .top := rfl
      have htop2 : (⊤ : TwoHi.{0}) = TwoHi.one.{0} := TwoHi.top_eq_one
      have h3_top (x : ThreeVHilbert) : x ⇨ .top = .top := HilbertAlgebra.himp_top x
      have htop_3 (x : ThreeVHilbert) : .top ⇨ x = x := HilbertAlgebra.top_himp x
      have h01 : TwoHi.zero.{0} ⇨ TwoHi.one.{0} = TwoHi.one.{0} := by
        rw [TwoHi.himp_eq]; rfl
      have h10 : TwoHi.one.{0} ⇨ TwoHi.zero.{0} = TwoHi.zero.{0} := by
        rw [TwoHi.himp_eq]; rfl
      rcases z with _ | _ | _
      · rcases xs 0 with _ | _ | _ <;> rcases xs 1 with _ | _ | _ <;>
          simp only [f, HilbertAlgebra.himp_self, htop, htop2, h3_top, htop_3,
            threeV_left_himp_right, threeV_right_himp_left, ↓reduceIte, reduceCtorEq, h01, h10]
      · rcases xs 0 with _ | _ | _ <;> rcases xs 1 with _ | _ | _ <;>
          simp only [f, HilbertAlgebra.himp_self, htop, htop2, h3_top, htop_3,
            threeV_left_himp_right, threeV_right_himp_left, ↓reduceIte, reduceCtorEq, h01, h10]
      · exact absurd rfl hz,
    fun r _ ↦ isEmptyElim r⟩

private lemma hilbertZero_card_le_three_cm_eq (B : Type) [hilbertZeroLanguage.Structure B]
    (hZ : IsHilbertZeroStructure B) [Fintype B] (hB3 : Fintype.card B ≤ 3)
    (τ₁ τ₂ : CmPoset hilbertZeroLanguage B) (h1 : ⊥ < τ₁.1) (h2 : ⊥ < τ₂.1) : τ₁ = τ₂ := by
  let _ : HilbertAlgebra B := @hilbertZeroAlgebraOfStructure B _ hZ
  let _ : Bot B := @hilbertZeroBotOfStructure B _; let _ := Classical.decEq B
  have hone_rel (c : hilbertZeroLanguage.Congruence B) (hc : c ≠ ⊤) : ¬ c (⊤ : B) ⊥ := fun h ↦ by
    have hall (x : B) : c x ⊤ := by
      have h' := c.fun_equiv (f := HilbertZeroOp.imp) (x := ![⊤, x]) (y := ![⊥, x])
        fun i ↦ by fin_cases i; exacts [h, c.refl x]
      change c (⊤ ⇨ x) (⊥ ⇨ x) at h'
      rwa [HilbertAlgebra.top_himp, show (⊥ : B) ⇨ x = ⊤ from hZ.zero_imp x] at h'
    exact hc (eq_top_iff.mpr fun x y _ ↦ c.trans (hall x) (c.symm (hall y)))
  have hbot_class (c : hilbertZeroLanguage.Congruence B) (hc : c ≠ ⊤) {z : B} (hcz : c ⊥ z) :
      z = ⊥ := by
    by_contra hne
    have hzt : z ≠ ⊤ := fun h ↦ hone_rel c hc (h ▸ c.symm hcz)
    have hbt : (⊥ : B) ≠ ⊤ := fun h ↦ hone_rel c hc (h ▸ c.refl ⊤)
    have h3 : Finset.card ({⊥, z, ⊤} : Finset B) = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hzt]; simp [Ne.symm hne, hbt]
    have hin : z ⇨ ⊥ ∈ ({⊥, z, ⊤} : Finset B) := by_contra fun hnot ↦
      have h4 : 3 < (insert (z ⇨ ⊥) ({⊥, z, ⊤} : Finset B)).card :=
        h3 ▸ Finset.card_lt_card (Finset.ssubset_insert hnot)
      have hle : (insert (z ⇨ ⊥) ({⊥, z, ⊤} : Finset B)).card ≤ Fintype.card B :=
        Finset.card_le_univ _
      not_lt.mpr (hle.trans hB3) h4
    have hc_imp : c ⊤ (z ⇨ ⊥) := by
      have h' := c.fun_equiv (f := HilbertZeroOp.imp) (x := ![⊥, ⊥]) (y := ![z, ⊥])
        fun i ↦ by fin_cases i; exacts [hcz, c.refl ⊥]
      change c (⊥ ⇨ ⊥) (z ⇨ ⊥) at h'; rwa [HilbertAlgebra.himp_self] at h'
    rcases (by simpa [Finset.mem_insert, Finset.mem_singleton] using hin :
        z ⇨ ⊥ = ⊥ ∨ z ⇨ ⊥ = z ∨ z ⇨ ⊥ = ⊤) with h | h | h
    · exact hone_rel c hc (h ▸ hc_imp)
    · exact hone_rel c hc (c.trans hc_imp (h.symm ▸ c.symm hcz))
    · exact hne (HilbertAlgebra.hilbertLe_antisymm ((HilbertAlgebra.hilbertLe_iff _ _).mpr h)
        ((HilbertAlgebra.hilbertLe_iff _ _).mpr (hZ.zero_imp z)))
  have hchar (c : hilbertZeroLanguage.Congruence B) (hc_top : c ≠ ⊤) (hc_bot : c ≠ ⊥) :
      ∀ u v : B, c u v ↔ u = v ∨ (u ≠ ⊥ ∧ v ≠ ⊥) := by
    obtain ⟨x₀, y₀, hxy, hcxy⟩ : ∃ x₀ y₀ : B, x₀ ≠ y₀ ∧ c x₀ y₀ := by
      by_contra h; push Not at h
      exact hc_bot (Congruence.ext fun u v ↦ ⟨fun huv ↦ by_contra fun hne ↦ h u v hne huv,
        fun huv ↦ huv ▸ c.refl u⟩)
    have hx₀ : x₀ ≠ ⊥ := fun h ↦ by
      rw [h] at hcxy; exact hxy (h.trans (hbot_class c hc_top hcxy).symm)
    have hy₀ : y₀ ≠ ⊥ := fun h ↦ by
      have hc' : c ⊥ x₀ := h ▸ c.symm hcxy
      exact hxy ((hbot_class c hc_top hc').trans h.symm)
    have hall (w : B) : w ∈ ({⊥, x₀, y₀} : Finset B) := by_contra fun hnot ↦
      have h3 : Finset.card ({⊥, x₀, y₀} : Finset B) = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]; simp [hx₀.symm, hy₀.symm]
      have h4 : 3 < (insert w ({⊥, x₀, y₀} : Finset B)).card :=
        h3 ▸ Finset.card_lt_card (Finset.ssubset_insert hnot)
      have hle : (insert w ({⊥, x₀, y₀} : Finset B)).card ≤ Fintype.card B :=
        Finset.card_le_univ _
      not_lt.mpr (hle.trans hB3) h4
    refine fun u v ↦ ⟨fun huv ↦ ?_, ?_⟩
    · by_cases h : u = v; · exact Or.inl h
      exact Or.inr ⟨fun hu ↦ h (hu.trans (hbot_class c hc_top (hu ▸ huv)).symm),
        fun hv ↦ h ((hbot_class c hc_top (hv ▸ c.symm huv)).trans hv.symm)⟩
    · rintro (rfl | ⟨hu, hv⟩); · exact c.refl u
      rcases (by simpa [hu] using hall u : u = x₀ ∨ u = y₀) with hu' | hu' <;>
        rcases (by simpa [hv] using hall v : v = x₀ ∨ v = y₀) with hv' | hv' <;>
        rw [hu', hv']
      exacts [c.refl x₀, hcxy, c.symm hcxy, c.refl y₀]
  exact Subtype.ext (Congruence.ext fun u v ↦
    (hchar τ₁.1 τ₁.2.ne_top h1.ne.symm u v).trans (hchar τ₂.1 τ₂.2.ne_top h2.ne.symm u v).symm)

/-- **Counterexample to the left interlacing `Cm(F_V(n)) ↪ Cm(F_{V₀}(n))`**:
for `V = HSP(Masting ThreeVHilbert)` and `n = 3`, there is no order embedding (in particular no
upset embedding) from `Cm(F_V(3))` into `Cm(F_{V₀}(3))`. -/
theorem not_forall_orderEmbedding_cmPoset_zeroLift :
    ¬ ∀ (V : Set (Bundled.{0} hilbertLanguage.Structure)),
      IsEquationalVariety V → V ⊆ varHi.{0} → ∀ n : ℕ,
        Nonempty (CmPoset hilbertLanguage (FreeHi V n) ↪o
          CmPoset hilbertZeroLanguage (FreeHo (zeroLiftVariety V) n)) := by
  intro hall
  let M := Masting ThreeVHilbert
  let _ : Fintype ThreeVHilbert := Fintype.ofEquiv (Fin 3)
    ⟨![.left, .right, .top], fun | .left => 0 | .right => 1 | .top => 2,
     fun i ↦ by fin_cases i <;> rfl, fun | .left => rfl | .right => rfl | .top => rfl⟩
  have _ : Finite M := Finite.of_equiv (Option ThreeVHilbert)
    ⟨fun o ↦ ⟨o⟩, Masting.toOption, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ := hilbertStructure M; let _ := hilbertStructure ThreeVHilbert
  let MB : Bundled.{0} hilbertLanguage.Structure := Bundled.of M
  have _ : Finite MB := ‹Finite M›
  let V : Set (Bundled.{0} hilbertLanguage.Structure) := classHSP {MB}
  have hV := isEquationalVariety_classHSP {MB}
  have hMB_varHi : MB ∈ varHi.{0} :=
    (@mem_varHi_iff MB).mpr (instIsHilbertStructureOfHilbertStructure M)
  have hVsub : V ⊆ varHi.{0} :=
    let hcl := isEquationalVariety_iff_closed.mp isEquationalVariety_varHi
    classHSP_subset (Set.singleton_subset_iff.mpr hMB_varHi) hcl.1 hcl.2.1 hcl.2.2
  have hCD : IsCongruenceDistributiveClass V :=
    fun A hA ↦ isCongruenceDistributiveClass_varHi A (hVsub hA)
  let F := FreeHi V 3; have hMB_V : MB ∈ V := subset_classHSP {MB} rfl
  let v : Fin 3 → M | 0 => Masting.of .left | 1 => Masting.of .right | 2 => Masting.op
  let φ : F →[hilbertLanguage] M := FreeAlgebra.liftOfMem hMB_V (fun u ↦ v u.down)
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    rcases Masting.eq_top_or_exists_of y with rfl | ⟨_ | _ | _, rfl⟩
    · exact ⟨oneVal hilbertOneTerm F, by rw [HomClass.map_oneVal, oneVal_hi M]⟩
    · exact ⟨FreeAlgebra.iot V _ (ULift.up 0), FreeAlgebra.liftOfMem_iot hMB_V _ _⟩
    · exact ⟨FreeAlgebra.iot V _ (ULift.up 1), FreeAlgebra.liftOfMem_iot hMB_V _ _⟩
    · exact ⟨FreeAlgebra.iot V _ (ULift.up 2), (FreeAlgebra.liftOfMem_iot hMB_V _ _).trans
        (Masting.op_def.trans (Masting.of_def _).symm)⟩
  let μ₀ : CmPoset hilbertLanguage F := ⟨Congruence.ker φ,
    Congruence.isSubdirectlyIrreducible_quotient_iff.mp <|
      (Language.Equiv.isSubdirectlyIrreducible_iff
        (Congruence.quotientKerEquivOfSurjective φ hφ_surj)).mpr
          (isSubdirectlyIrreducible_masting_hilbert ThreeVHilbert)⟩
  let ψ₁ := (threeVToTwoHi .left (by decide)).comp (mastingThreeVCollapse.comp φ)
  let ψ₂ := (threeVToTwoHi .right (by decide)).comp (mastingThreeVCollapse.comp φ)
  have hcoll_of (a : ThreeVHilbert) : mastingThreeVCollapse (Masting.of a) = a :=
    Masting.of_def a ▸ rfl
  have hcoll_op : mastingThreeVCollapse (Masting.op : M) = (⊤ : ThreeVHilbert) := by
    change (match (Masting.op : M).toOption with | none => ⊤ | some a => a) = ⊤
    rw [Masting.toOption_op]
  have hthreeV_top (z : ThreeVHilbert) (hz : z ≠ .top) :
      threeVToTwoHi z hz (⊤ : ThreeVHilbert) = TwoHi.one := by
    change (if (⊤ : ThreeVHilbert) = z then TwoHi.zero else TwoHi.one) = TwoHi.one
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hz
  have hψ (z : ThreeVHilbert) (hz : z ≠ .top) (i : Fin 3) :
      ((threeVToTwoHi z hz).comp (mastingThreeVCollapse.comp φ))
        (FreeAlgebra.iot V _ (ULift.up i)) =
        ![if (ThreeVHilbert.left = z) then TwoHi.zero else TwoHi.one,
          if (ThreeVHilbert.right = z) then TwoHi.zero else TwoHi.one, TwoHi.one] i := by
    change threeVToTwoHi z hz (mastingThreeVCollapse (φ _)) = _
    rw [FreeAlgebra.liftOfMem_iot]
    fin_cases i
    · simp only [v, hcoll_of]; rfl
    · simp only [v, hcoll_of]; rfl
    · simp only [v, hcoll_op]
      exact hthreeV_top z hz
  have hψ₁ (i : Fin 3) : ψ₁ (FreeAlgebra.iot V _ (ULift.up i)) =
      ![TwoHi.zero, TwoHi.one, TwoHi.one] i := by
    dsimp only [ψ₁]; simpa using hψ .left (by decide) i
  have hψ₂ (i : Fin 3) : ψ₂ (FreeAlgebra.iot V _ (ULift.up i)) =
      ![TwoHi.one, TwoHi.zero, TwoHi.one] i := by
    dsimp only [ψ₂]; simpa using hψ .right (by decide) i
  let ρ₁ : CmPoset hilbertLanguage F := ⟨Congruence.ker ψ₁,
    muLayer1_isCompletelyMeetIrred_of_surj isSimpleStructure_twoHi fun y ↦ by
      rcases TwoHi.eq_zero_or_one y with rfl | rfl; exacts [⟨_, hψ₁ 0⟩, ⟨_, hψ₁ 1⟩]⟩
  let ρ₂ : CmPoset hilbertLanguage F := ⟨Congruence.ker ψ₂,
    muLayer1_isCompletelyMeetIrred_of_surj isSimpleStructure_twoHi fun y ↦ by
      rcases TwoHi.eq_zero_or_one y with rfl | rfl; exacts [⟨_, hψ₂ 1⟩, ⟨_, hψ₂ 0⟩]⟩
  have hμ₀_lt (ρ : CmPoset hilbertLanguage F) (g : M →[hilbertLanguage] TwoHi.{0})
      (hρ : ρ.1 = Congruence.ker (g.comp φ)) (hg : g Masting.op = TwoHi.one) : μ₀ < ρ := by
    refine lt_of_le_of_ne (fun _ _ h ↦ ?_) fun heq ↦ ?_
    · rw [hρ]; exact congrArg g h
    · have h1 : ρ.1 (oneVal hilbertOneTerm F) (FreeAlgebra.iot V _ (ULift.up 2)) := by
        rw [hρ, Congruence.ker_rel, HomClass.map_oneVal, oneVal_hi TwoHi.{0}, Hom.comp_apply,
          FreeAlgebra.liftOfMem_iot]; exact hg.symm
      rw [← heq] at h1
      change φ (oneVal hilbertOneTerm F) = φ (FreeAlgebra.iot V _ (ULift.up 2)) at h1
      rw [HomClass.map_oneVal, oneVal_hi M, FreeAlgebra.liftOfMem_iot] at h1
      exact Masting.op_ne_top.symm h1
  have hμ₀₁ := hμ₀_lt ρ₁ ((threeVToTwoHi .left (by decide)).comp mastingThreeVCollapse) rfl
    (by simp [Hom.comp_apply, hcoll_op, hthreeV_top])
  have hμ₀₂ := hμ₀_lt ρ₂ ((threeVToTwoHi .right (by decide)).comp mastingThreeVCollapse) rfl
    (by simp [Hom.comp_apply, hcoll_op, hthreeV_top])
  have hnot₁₂ : ¬ ρ₁ ≤ ρ₂ := fun hle ↦ by
    have h1 : ρ₁.1 (oneVal hilbertOneTerm F) (FreeAlgebra.iot V _ (ULift.up 1)) := by
      change ψ₁ _ = ψ₁ _; rw [HomClass.map_oneVal, oneVal_hi TwoHi.{0}, hψ₁ 1]; rfl
    have h2 : ψ₂ (oneVal hilbertOneTerm F) = ψ₂ (FreeAlgebra.iot V _ (ULift.up 1)) := hle h1
    rw [HomClass.map_oneVal, oneVal_hi TwoHi.{0}, hψ₂ 1] at h2; exact TwoHi.zero_ne_one h2.symm
  obtain ⟨e⟩ := hall V hV hVsub 3
  let σ₀ := e μ₀; let σ₁ := e ρ₁; let σ₂ := e ρ₂
  have hσ₀₁ : σ₀ < σ₁ := e.lt_iff_lt.mpr hμ₀₁; have hσ₀₂ : σ₀ < σ₂ := e.lt_iff_lt.mpr hμ₀₂
  have hσ₁₂ : ¬ σ₁ ≤ σ₂ := fun h ↦ hnot₁₂ (e.le_iff_le.mp h)
  let B := σ₀.1.Quotient
  have hB_varHo : Bundled.of (c := hilbertZeroLanguage.Structure) B ∈ zeroLiftVariety V :=
    (isEquationalVariety_zeroLiftVariety hV).quotient_mem
      (freeAlgebra_mem_of_variety (isEquationalVariety_zeroLiftVariety hV) 3) σ₀.1
  have hB_SI : IsSubdirectlyIrreducible hilbertZeroLanguage B :=
    Congruence.isSubdirectlyIrreducible_quotient_iff.mpr σ₀.2
  let τ₁ : CmPoset hilbertZeroLanguage B :=
    ⟨σ₀.1.correspondence ⟨σ₁.1, hσ₀₁.le⟩,
      (isCompletelyMeetIrred_correspondence_iff σ₀.1 ⟨σ₁.1, hσ₀₁.le⟩).mpr σ₁.2⟩
  let τ₂ : CmPoset hilbertZeroLanguage B :=
    ⟨σ₀.1.correspondence ⟨σ₂.1, hσ₀₂.le⟩,
      (isCompletelyMeetIrred_correspondence_iff σ₀.1 ⟨σ₂.1, hσ₀₂.le⟩).mpr σ₂.2⟩
  have hτ_lt (σ : CmPoset hilbertZeroLanguage (FreeHo (zeroLiftVariety V) 3)) (hσ : σ₀ < σ) :
      (⊥ : hilbertZeroLanguage.Congruence B) < σ₀.1.correspondence ⟨σ.1, hσ.le⟩ :=
    lt_of_le_of_ne bot_le fun heq ↦ hσ.ne <| Subtype.ext <| by
      rw [← Congruence.correspondence_bot σ₀.1] at heq
      exact Subtype.mk.inj (σ₀.1.correspondence.injective heq)
  have hτ₁₂ : τ₁ ≠ τ₂ := fun h ↦ hσ₁₂ <| le_of_eq <| Subtype.ext <|
    Subtype.mk.inj (σ₀.1.correspondence.injective (congrArg Subtype.val h))
  have hBhi_SI : @IsSubdirectlyIrreducible hilbertLanguage B (hilbertZeroToHilbertStr B) := by
    let _ := hilbertZeroToHilbertStr B
    rw [isSubdirectlyIrreducible_iff, ← map_bot (hoConToHi B),
      (hoConToHi B).isCompletelyMeetIrred_iff]
    exact isSubdirectlyIrreducible_iff.mp hB_SI
  have hMB_fin : Fintype.card M = 4 := by
    change Fintype.card (Masting ThreeVHilbert) = 4
    rw [Fintype.card_congr (⟨Masting.toOption, fun o ↦ ⟨o⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      Masting ThreeVHilbert ≃ Option ThreeVHilbert), Fintype.card_option]
    decide
  let instFMB : Fintype MB := Fintype.ofFinite MB
  have hMB_fin' : Fintype.card MB = 4 :=
    (@Fintype.card_congr MB M instFMB _ (Equiv.refl M)).trans hMB_fin
  let Bhi := hilbertZeroToHilbert (Bundled.of (c := hilbertZeroLanguage.Structure) B)
  obtain ⟨S, ⟨_, hS_mem, ⟨emb⟩⟩, q, hq⟩ :=
    mem_classHS_singleton_of_si_mem_classHSP_of_finite_cd (M := MB) hCD
      (D := Bhi) hB_varHo.2 hBhi_SI
  rcases Set.mem_singleton_iff.mp hS_mem with rfl
  have _ : Finite S := Finite.of_injective emb emb.injective
  have _ : Finite B := Finite.of_surjective q hq
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype Bhi := ‹Fintype B›
  let _ : hilbertLanguage.Structure B := hilbertZeroToHilbertStr B
  have hcardS : Fintype.card S ≤ 4 :=
    (Fintype.card_le_of_injective (fun x : S ↦ (emb x : MB)) emb.injective).trans_eq hMB_fin'
  have hcardB : Fintype.card B ≤ Fintype.card S :=
    Fintype.card_le_of_surjective (fun x : S ↦ (q x : B)) hq
  by_cases hB4 : Fintype.card B = 4
  · have hS4 : Fintype.card S = 4 := le_antisymm hcardS (hB4 ▸ hcardB)
    let eBM : B ≃[hilbertLanguage] M :=
      (Language.Equiv.ofBijective (M := S) (N := MB) emb.toHom
        ((Fintype.bijective_iff_injective_and_card (fun x : S ↦ (emb x : MB))).mpr
          ⟨emb.injective, hS4.trans hMB_fin'.symm⟩)).comp
      (Language.Equiv.ofBijective (M := S) (N := Bhi) q
        ((Fintype.bijective_iff_surjective_and_card (fun x : S ↦ (q x : Bhi))).mpr
          ⟨hq, hS4.trans hB4.symm⟩)).symm
    let z₀ : B := Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default
    have hz_all (y : M) : eBM z₀ ⇨ y = ⊤ := by
      have hz := (mem_varHo_iff.mp hB_varHo.1).zero_imp (eBM.symm y : B)
      have h1 : eBM ((hilbertZeroToHilbertStr B).funMap HilbertOp.imp ![z₀, eBM.symm y]) =
          eBM ((hilbertZeroToHilbertStr B).funMap HilbertOp.one default) := congrArg eBM hz
      have h2 := eBM.map_fun HilbertOp.imp ![z₀, eBM.symm y]
      have h3 := eBM.map_fun HilbertOp.one (Fin.elim0 : Fin 0 → B)
      rw [h1] at h2
      change _ = eBM z₀ ⇨ eBM (eBM.symm y) at h2
      rw [eBM.apply_symm_apply] at h2
      have htop : eBM ((hilbertZeroToHilbertStr B).funMap HilbertOp.one default) = (⊤ : M) := by
        convert h3
      exact h2.symm.trans htop
    rcases Masting.eq_top_or_exists_of (eBM z₀) with htop | ⟨a, ha⟩
    · exact Masting.of_ne_top _
        (by simpa [htop, HilbertAlgebra.top_himp] using hz_all (Masting.of .left))
    · have hle_w (w : ThreeVHilbert) : HilbertAlgebra.hilbertLe a w := by
        have h1 := hz_all (Masting.of w); rw [ha] at h1
        classical
        by_contra hnot
        have hne : a ⇨ w ≠ ⊤ := fun h ↦ hnot ((HilbertAlgebra.hilbertLe_iff _ _).mpr h)
        rw [Masting.of_himp_of, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h1
        exact Masting.of_ne_top _ h1
      exact ThreeVHilbert.not_exists_common_lower_bound ⟨a, hle_w .left, hle_w .right⟩
  · exact hτ₁₂ (hilbertZero_card_le_three_cm_eq B (mem_varHo_iff.mp hB_varHo.1) (by omega) τ₁ τ₂
      (hτ_lt σ₁ hσ₀₁) (hτ_lt σ₂ hσ₀₂))

end InterlacingAndErratum

end Papers.arxiv_2607_18852
