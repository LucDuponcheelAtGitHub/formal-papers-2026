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
public import Papers.arxiv_2607_18852.AntichainRepresentation
public import Papers.arxiv_2607_18852.LayerPoset
public import Papers.arxiv_2607_18852.FreeExtension
public import Papers.arxiv_2607_18852.SubvarietyLattice
public import Papers.arxiv_2607_18852.LayerPosetZero
public import Papers.arxiv_2607_18852.ZeroQuotientAndInterlacing
public import Papers.arxiv_2607_18852.BoundedHeightAndWidth

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
# Free Brouwerian Semilattices, Zero Quotients, and Interlacing (`arXiv:2607.18852v1`)

Formalizes Sections 6.2 (`thm:same-con`, `thm:free-Br-semi`) and 7 (`thm:same-con` with zero,
`thm:free-Br-semi-0`, `thm:quotient` for `Br`/`Bo`, and Brouwerian upset interlacing) of
Kowalski and Słomczyńska, *A generic construction of free algebras in varieties of Hilbert
algebras and Brouwerian semilattices* (`arXiv:2607.18852v1`), over canonical `Mathlib` and
`PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `FreeBr`, `FreeBo`, `thm_same_con`, `thm_free_br_semi`: free Brouwerian semilattices via free
  extensions of free Hilbert algebras.
- `thm_same_con_zero`, `thm_free_br_semi_0`, `zeroLiftVarietyBr`,
  `subvarietyEmbedBoHo_zeroLiftVarietyBr`, `thm_quotient_br`,
  `cmPoset_zeroLiftBr_embed_upset_succ`, `cmPoset_varBr_embed_upset_varBo`: bounded Brouwerian
  semilattices, quotient theorem, and upset interlacing.

## Source correspondence

Sections 6.2 and 7 in `free-hilbert-algebras-final.tex`
(`arXiv:2607.18852v1`).
-/

public section

universe u v w w'

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra BrouwerianSemilattice HilbertFilter)

/-! ### Local Helpers -/

section Helpers

private lemma structure_ext {L : Language.{u, v}} {A : Type w} [L.IsAlgebraic]
    {s₁ s₂ : L.Structure A} (h : ∀ {n} (f : L.Functions n) x, s₁.funMap f x = s₂.funMap f x) :
    s₁ = s₂ := by
  cases s₁; cases s₂; congr <;> [funext n f x; funext n r]; exacts [h f x, isEmptyElim r]

private lemma hilbertZeroStructure_eq {A : Type w} (s : hilbertZeroLanguage.Structure A)
    (hZ : @IsHilbertZeroStructure A s) :
    @hilbertZeroStructure A (@hilbertZeroAlgebraOfStructure A s hZ)
      (@hilbertZeroBotOfStructure A s) = s :=
  @structure_ext _ A _ _ s fun {n} f _ ↦ match n, f with
    | 0, .one | 0, .zero => congrArg (s.funMap _) (Subsingleton.elim _ _)
    | 2, .imp => congrArg (s.funMap _) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma brouwerianZeroStructure_eq {B : Type w} (s : brouwerianZeroLanguage.Structure B)
    (hZ : @IsBrouwerianZeroStructure B s) :
    @brouwerianZeroStructure B (@brouwerianZeroSemilatticeOfStructure B s hZ)
      (@brouwerianZeroBotOfStructure B s) = s :=
  @structure_ext _ B _ _ s fun {n} f _ ↦ match n, f with
    | 0, .one | 0, .zero => congrArg (s.funMap _) (Subsingleton.elim _ _)
    | 2, .inf | 2, .imp => congrArg (s.funMap _) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma oneVal_hi (A : Type w) [HilbertAlgebra A] :
    @oneVal hilbertLanguage hilbertOneTerm A (hilbertStructure A) = ⊤ :=
  let _ := hilbertStructure A; (oneVal_def _ _).trans (realize_hilbertOneTerm _)

private lemma oneVal_br (B : Type w) [BrouwerianSemilattice B] :
    @oneVal brouwerianLanguage brouwerianOneTerm B (brouwerianStructure B) = ⊤ :=
  let _ := brouwerianStructure B; (oneVal_def _ _).trans (realize_brouwerianOneTerm _)

private lemma oneVal_ho (A : Type w) [HilbertAlgebra A] [Bot A] :
    @oneVal hilbertZeroLanguage hilbertZeroOneTerm A (hilbertZeroStructure A) = ⊤ :=
  let _ := hilbertZeroStructure A; (oneVal_def _ _).trans (realize_hilbertZeroOneTerm _)

private lemma oneVal_bo (B : Type w) [BrouwerianSemilattice B] [Bot B] :
    @oneVal brouwerianZeroLanguage brouwerianZeroOneTerm B (brouwerianZeroStructure B) = ⊤ :=
  let _ := brouwerianZeroStructure B; (oneVal_def _ _).trans (realize_brouwerianZeroOneTerm _)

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

private def embOfHomInj {L : Language.{u, v}} [L.IsAlgebraic] {M N : Type w}
    {s₁ s₂ : L.Structure M} {sN : L.Structure N} (hs : s₁ = s₂)
    (f : @Hom L M N s₂ sN) (hf : Function.Injective f) : @Embedding L M N s₁ sN := by
  subst hs; exact ⟨⟨f, hf⟩, f.map_fun', fun r _ ↦ isEmptyElim r⟩

private lemma embOfHomInj_apply {L : Language.{u, v}} [L.IsAlgebraic] {M N : Type w}
    {s₁ s₂ : L.Structure M} {sN : L.Structure N} (hs : s₁ = s₂)
    (f : @Hom L M N s₂ sN) (hf : Function.Injective f) (x : M) :
    embOfHomInj hs f hf x = f x := by
  subst hs; rfl

private def cmPosetOfCongrIso {L₁ L₂ : Language.{u, v}} {M₁ M₂ : Type w}
    [L₁.Structure M₁] [L₂.Structure M₂] (e : L₁.Congruence M₁ ≃o L₂.Congruence M₂) :
    CmPoset L₁ M₁ ≃o CmPoset L₂ M₂ where
  toFun μ := ⟨e μ.1, e.isCompletelyMeetIrred_iff.mpr μ.2⟩
  invFun ν := ⟨e.symm ν.1, e.symm.isCompletelyMeetIrred_iff.mpr ν.2⟩
  left_inv μ := Subtype.ext (e.symm_apply_apply μ.1)
  right_inv ν := Subtype.ext (e.apply_symm_apply ν.1)
  map_rel_iff' {_ _} := e.le_iff_le

private def cmPosetOfEquiv {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) : CmPoset L M ≃o CmPoset L N :=
  cmPosetOfCongrIso e.congruenceOrderIso

private lemma mem_classS_iff_mem_of_variety {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    {A : Bundled.{w} L.Structure} : A ∈ classS V ↔ A ∈ V :=
  ⟨fun h ↦ (isEquationalVariety_iff_closed.mp hV).2.1 h, fun h ↦ subset_classS V h⟩

private lemma freeAlgebra_inter_equiv_of_mem {L : Language.{0, 0}} [L.IsAlgebraic]
    {V₁ V₂ : Set (Bundled.{w} L.Structure)} (_ : IsEquationalVariety V₁)
    (hV₂ : IsEquationalVariety V₂) (hsub : V₂ ⊆ V₁) (n : ℕ)
    (hMem : Bundled.of (c := L.Structure) (FreeAlgebra V₁ (ULift.{w} (Fin n))) ∈ V₂) :
    Nonempty (FreeAlgebra V₂ (ULift.{w} (Fin n)) ≃[L]
      FreeAlgebra V₁ (ULift.{w} (Fin n))) := by
  let f : FreeAlgebra V₁ (ULift.{w} (Fin n)) →[L] FreeAlgebra V₂ (ULift.{w} (Fin n)) :=
    FreeAlgebra.liftOfMem (hsub (freeAlgebra_mem_of_variety hV₂ n)) (FreeAlgebra.iot V₂ _)
  let g : FreeAlgebra V₂ (ULift.{w} (Fin n)) →[L] FreeAlgebra V₁ (ULift.{w} (Fin n)) :=
    FreeAlgebra.liftOfMem hMem (FreeAlgebra.iot V₁ _)
  have hfg : f.comp g = Hom.id _ _ := FreeAlgebra.hom_ext fun x ↦ by
    change f (g (FreeAlgebra.iot V₂ _ x)) = _
    rw [FreeAlgebra.liftOfMem_iot, FreeAlgebra.liftOfMem_iot]; rfl
  have hgf : g.comp f = Hom.id _ _ := FreeAlgebra.hom_ext fun x ↦ by
    change g (f (FreeAlgebra.iot V₁ _ x)) = _
    rw [FreeAlgebra.liftOfMem_iot, FreeAlgebra.liftOfMem_iot]; rfl
  exact ⟨⟨⟨g, f, fun x ↦ DFunLike.congr_fun hfg x, fun x ↦ DFunLike.congr_fun hgf x⟩,
    g.map_fun', fun r _ ↦ isEmptyElim r⟩⟩

private lemma isCompletelyMeetIrred_correspondence_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (c : L.Congruence M) (d : {d : L.Congruence M // c ≤ d}) :
    IsCompletelyMeetIrred (c.correspondence d) ↔ IsCompletelyMeetIrred d.1 := by
  refine ⟨fun hν ↦ ?_, fun hd ↦ ?_⟩ <;> rw [isCompletelyMeetIrred_iff_lt_sInf] at *
  · refine lt_of_le_not_ge (le_sInf fun _ h ↦ h.le) fun hs ↦ hν.not_ge ?_
    rw [← c.correspondence.symm.le_iff_le, c.correspondence.symm_apply_apply]
    refine Subtype.coe_le_coe.mp (le_trans (le_sInf fun b (hb : d.1 < b) ↦ ?_) hs)
    exact (c.correspondence.symm.monotone (sInf_le (s := {η | c.correspondence d < η})
      (c.correspondence.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr hb :
        d < ⟨b, d.2.trans hb.le⟩)))).trans_eq (c.correspondence.symm_apply_apply _)
  · have hc : c ≤ sInf {b : L.Congruence M | d.1 < b} := le_sInf fun _ hb ↦ d.2.trans hb.le
    refine lt_of_le_not_ge (le_sInf fun _ h ↦ h.le) fun hs ↦ hd.not_ge <|
      (Subtype.mk_le_mk (hx := hc) (hy := d.2)).mp <| c.correspondence.le_iff_le.mp <|
        le_trans (le_sInf fun η (hη : c.correspondence d < η) ↦ ?_) hs
    have hlt := c.correspondence.symm.lt_iff_lt.mpr hη
    rw [c.correspondence.symm_apply_apply] at hlt
    exact (c.correspondence.monotone (Subtype.mk_le_mk.mpr
      (sInf_le (Subtype.coe_lt_coe.mpr hlt)))).trans_eq (c.correspondence.apply_symm_apply η)

private def cmPosetFreeAlgebraCast {L : Language.{0, 0}}
    {V₁ V₂ : Set (Bundled.{w} L.Structure)} (h : V₁ = V₂) (X : Type w) :
    CmPoset L (FreeAlgebra V₁ X) ≃o CmPoset L (FreeAlgebra V₂ X) := by
  subst h; exact OrderIso.refl _

end Helpers

/-! ### 1. Free Brouwerian Semilattices (`thm:same-con`, `thm:free-Br-semi`) -/

section FreeBrouwerian

/-- Free `n`-generated algebra `F_W(n)` for a class `W` of `brouwerianLanguage`-structures. -/
abbrev FreeBr (W : Set (Bundled.{w} brouwerianLanguage.Structure)) (n : ℕ) : Type w :=
  FreeAlgebra W (ULift.{w} (Fin n))

/-- Free `n`-generated algebra `F_{W_0}(n)` for a class `W₀` of `brouwerianZeroLanguage`-structures.
-/
abbrev FreeBo (W₀ : Set (Bundled.{w} brouwerianZeroLanguage.Structure)) (n : ℕ) : Type w :=
  FreeAlgebra W₀ (ULift.{w} (Fin n))

/-- The free algebra `FreeBr W n` lies in `varBr` whenever `W ⊆ varBr`. -/
theorem freeAlgebra_mem_varBr {W : Set (Bundled.{w} brouwerianLanguage.Structure)}
    (hW : IsEquationalVariety W) (hWsub : W ⊆ varBr.{w}) (n : ℕ) :
    Bundled.of (c := brouwerianLanguage.Structure) (FreeBr W n) ∈ varBr.{w} :=
  hWsub (freeAlgebra_mem_of_variety hW n)

/-- The free algebra `FreeBo W₀ n` lies in `varBo` whenever `W₀ ⊆ varBo`. -/
theorem freeAlgebra_mem_varBo {W₀ : Set (Bundled.{w} brouwerianZeroLanguage.Structure)}
    (hW₀ : IsEquationalVariety W₀) (hW₀sub : W₀ ⊆ varBo.{w}) (n : ℕ) :
    Bundled.of (c := brouwerianZeroLanguage.Structure) (FreeBo W₀ n) ∈ varBo.{w} :=
  hW₀sub (freeAlgebra_mem_of_variety hW₀ n)

/-- Every finitely generated free algebra in a subvariety `W ⊆ varBr` is finite. -/
theorem finite_freeAlgebra_br {W : Set (Bundled.{w} brouwerianLanguage.Structure)}
    (hW : IsEquationalVariety W) (hWsub : W ⊆ varBr.{w}) (n : ℕ) : Finite (FreeBr W n) :=
  isLocallyFiniteClass_varBr.finite_of_isFinitelyGenerated (hWsub (freeAlgebra_mem_of_variety hW n))
    ⟨Set.range (FreeAlgebra.iot W _), Set.finite_range _, FreeAlgebra.closure_range_iot W _⟩

/-- Every finitely generated free algebra in a subvariety `W₀ ⊆ varBo` is finite. -/
theorem finite_freeAlgebra_bo {W₀ : Set (Bundled.{w} brouwerianZeroLanguage.Structure)}
    (hW₀ : IsEquationalVariety W₀) (hW₀sub : W₀ ⊆ varBo.{w}) (n : ℕ) : Finite (FreeBo W₀ n) :=
  isLocallyFiniteClass_varBo.finite_of_isFinitelyGenerated
    (hW₀sub (freeAlgebra_mem_of_variety hW₀ n))
    ⟨Set.range (FreeAlgebra.iot W₀ _), Set.finite_range _, FreeAlgebra.closure_range_iot W₀ _⟩

private lemma freeHi_subvarietyEmbed_finite (W : SubvarietyClass varBr.{w}) (n : ℕ) :
    Finite (FreeHi (subvarietyEmbedBrHi W : Set _) n) :=
  finite_freeAlgebra_hi (subvarietyEmbedBrHi W).isVariety (subvarietyEmbedBrHi W).subset n

@[instance_reducible]
private noncomputable def freeHi_subvarietyEmbed_inst (W : SubvarietyClass varBr.{w}) (n : ℕ) :
    HilbertAlgebra (FreeHi (subvarietyEmbedBrHi W : Set _) n) :=
  @hilbertAlgebraOfStructure (FreeHi _ n) _
    (mem_varHi_iff.mp (freeAlgebra_mem_varHi (subvarietyEmbedBrHi W).isVariety
      (subvarietyEmbedBrHi W).subset n))

private lemma freeHi_subvarietyEmbed_structure_eq (W : SubvarietyClass varBr.{w}) (n : ℕ) :
    @hilbertStructure (FreeHi (subvarietyEmbedBrHi W : Set _) n)
        (freeHi_subvarietyEmbed_inst W n) =
      (inferInstance : hilbertLanguage.Structure _) :=
  @hilbertStructure_hilbertAlgebraOfStructure (FreeHi _ n) inferInstance
    (mem_varHi_iff.mp (freeAlgebra_mem_varHi (subvarietyEmbedBrHi W).isVariety
      (subvarietyEmbedBrHi W).subset n))

private lemma freeHi_subvarietyEmbed_equiv_freeExtensionBr (W : SubvarietyClass varBr.{w})
    (n : ℕ) :
    let V : Set (Bundled.{w} hilbertLanguage.Structure) := (subvarietyEmbedBrHi W : Set _)
    let inst : HilbertAlgebra (FreeHi V n) := @hilbertAlgebraOfStructure (FreeHi V n) _
      (mem_varHi_iff.mp (freeAlgebra_mem_varHi (V := V) (subvarietyEmbedBrHi W).isVariety
        (subvarietyEmbedBrHi W).subset n))
    let _ := acBrouwerianStr (@CmPoset hilbertLanguage (FreeHi V n) (@hilbertStructure _ inst))
    ∃ e : freeExtensionBr (FreeHi V n) ≃[brouwerianLanguage] FreeBr W n,
      ∀ u, e (cmMapS (FreeHi V n) (FreeAlgebra.iot V _ u)) =
        FreeAlgebra.iot (W : Set (Bundled.{w} brouwerianLanguage.Structure)) _ u := by
  dsimp only
  let V : Set (Bundled.{w} hilbertLanguage.Structure) := (subvarietyEmbedBrHi W : Set _)
  have _ := freeHi_subvarietyEmbed_finite W n
  let instFHi : HilbertAlgebra (FreeHi V n) := freeHi_subvarietyEmbed_inst W n
  have hsFHi := freeHi_subvarietyEmbed_structure_eq W n
  let _ := acBrouwerianStr (@CmPoset hilbertLanguage (FreeHi V n) (@hilbertStructure _ instFHi))
  have hFBr_W : Bundled.of (c := brouwerianLanguage.Structure) (FreeBr W n) ∈ W :=
    freeAlgebra_mem_of_variety W.isVariety n
  have hFBr_V : Bundled.of (c := hilbertLanguage.Structure)
      (brouwerianToHilbert (Bundled.of (FreeBr W n))) ∈ V :=
    (brouwerianToHilbert_mem_subvarietyEmbedBrHi_iff (W.subset hFBr_W)).mpr hFBr_W
  let W' : Set (Bundled.{w} brouwerianLanguage.Structure) := W
  let φ : @Hom hilbertLanguage (FreeHi V n) (brouwerianToHilbert (Bundled.of (FreeBr W n)))
      inferInstance (brouwerianToHilbert (Bundled.of (FreeBr W n))).str :=
    FreeAlgebra.liftOfMem (B := brouwerianToHilbert (Bundled.of (FreeBr W n))) hFBr_V
      (FreeAlgebra.iot W' _)
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    induction x using FreeAlgebra.induction_on with | h t₁
    induction y using FreeAlgebra.induction_on with | h t₂
    have heq_br : equationalCongruence W' (ULift.{w} (Fin n))
        (reductHilbertTerm t₁) (reductHilbertTerm t₂) := by
      rw [← FreeAlgebra.quotMk_eq_iff, ← FreeAlgebra.realize_iot, ← FreeAlgebra.realize_iot]
      have h1 := FreeAlgebra.liftOfMem_quotMk (B := brouwerianToHilbert (Bundled.of (FreeBr W n)))
        hFBr_V (FreeAlgebra.iot W' _) t₁
      have h2 := FreeAlgebra.liftOfMem_quotMk (B := brouwerianToHilbert (Bundled.of (FreeBr W n)))
        hFBr_V (FreeAlgebra.iot W' _) t₂
      change φ (FreeAlgebra.quotMk V _ t₁) = @Term.realize hilbertLanguage (FreeBr W n)
        (brouwerianHilbertReductStr _) _ _ t₁ at h1
      change φ (FreeAlgebra.quotMk V _ t₂) = @Term.realize hilbertLanguage (FreeBr W n)
        (brouwerianHilbertReductStr _) _ _ t₂ at h2
      rw [h1, h2, realize_reductHilbertTerm, realize_reductHilbertTerm] at hxy; exact hxy
    rw [FreeAlgebra.quotMk_eq_iff, equationalCongruence_rel]
    intro A hAV; rw [show V = classS (brouwerianToHilbert '' W') from lem_f_charact W] at hAV
    rcases hAV with ⟨_, ⟨B, hBW, rfl⟩, ⟨emb⟩⟩; let _ := B.str
    refine emb.satisfiesEquation (satisfiesEquation_iff.mpr fun v ↦ ?_)
    change @Term.realize hilbertLanguage B (brouwerianHilbertReductStr B) _ v t₁ =
      @Term.realize hilbertLanguage B (brouwerianHilbertReductStr B) _ v t₂
    rw [realize_reductHilbertTerm (B := (B : Type w)) t₁ v,
      realize_reductHilbertTerm (B := (B : Type w)) t₂ v]
    exact satisfiesEquation_iff.mp ((equationalCongruence_rel.mp heq_br) B hBW) v
  obtain ⟨ψ, hψ_comp, _⟩ := (lem_min_ext.{w, w} (FreeHi V n)).2.2 (Bundled.of (FreeBr W n))
    (W.subset hFBr_W) (embOfHomInj hsFHi φ hφ_inj)
  have hgen : ∀ u, ψ (cmMapS (FreeHi V n) (FreeAlgebra.iot V _ u)) = FreeAlgebra.iot W' _ u :=
    fun u ↦ by
      rw [hψ_comp, embOfHomInj_apply]; exact FreeAlgebra.liftOfMem_iot hFBr_V _ u
  have hψ_surj : Function.Surjective ψ := fun x ↦ by
    have hle : Substructure.closure brouwerianLanguage (Set.range (FreeAlgebra.iot W' _)) ≤
        (ψ.toHom.range : brouwerianLanguage.Substructure (FreeBr W' n)) :=
      Substructure.closure_le.mpr fun _ ⟨u, hu⟩ ↦
        ⟨cmMapS _ (FreeAlgebra.iot V _ u), hu ▸ hgen u⟩
    exact (FreeAlgebra.closure_range_iot W' _ ▸ hle) (Substructure.mem_top x)
  exact ⟨Language.Equiv.ofBijective ψ.toHom ⟨ψ.injective, hψ_surj⟩, hgen⟩

/-- **Theorem `thm:same-con`**: for any subvariety `W ⊆ varBr` and `n : ℕ`, with `V = f(W)`,
the free extension `⟨F_V(n)⟩` is isomorphic to `F_W(n)`, and hence `Con(F_W(n)) ≃o Con(F_V(n))`
and `Cm(F_W(n)) ≃o Cm(F_V(n))`. -/
theorem thm_same_con (W : SubvarietyClass varBr.{w}) (n : ℕ) :
    let V : Set (Bundled.{w} hilbertLanguage.Structure) := (subvarietyEmbedBrHi W : Set _)
    let _ : HilbertAlgebra (FreeHi V n) := @hilbertAlgebraOfStructure (FreeHi V n) _
      (mem_varHi_iff.mp (freeAlgebra_mem_varHi (V := V) (subvarietyEmbedBrHi W).isVariety
        (subvarietyEmbedBrHi W).subset n))
    Nonempty (freeExtensionBrBundled (FreeHi V n) ≃[brouwerianLanguage] FreeBr W n) ∧
    Nonempty (brouwerianLanguage.Congruence (FreeBr W n) ≃o
      hilbertLanguage.Congruence (FreeHi V n)) ∧
    Nonempty (CmPoset brouwerianLanguage (FreeBr W n) ≃o
      CmPoset hilbertLanguage (FreeHi V n)) := by
  dsimp only
  let V : Set (Bundled.{w} hilbertLanguage.Structure) := (subvarietyEmbedBrHi W : Set _)
  have _ := freeHi_subvarietyEmbed_finite W n
  let instFHi : HilbertAlgebra (FreeHi V n) := freeHi_subvarietyEmbed_inst W n
  have hsFHi := freeHi_subvarietyEmbed_structure_eq W n
  obtain ⟨e, _⟩ := freeHi_subvarietyEmbed_equiv_freeExtensionBr W n
  obtain ⟨eExt⟩ := (lem_min_ext.{w, 0} (FreeHi V n)).2.1
  let _ := acBrouwerianStr (@CmPoset hilbertLanguage (FreeHi V n) (@hilbertStructure _ instFHi))
  let eCon := e.symm.congruenceOrderIso.trans (eExt.symm.trans (congrStructureOrderIso hsFHi))
  exact ⟨⟨e.comp (bundledEquivOfEq (freeExtensionBrBundled_def (FreeHi V n)))⟩,
    ⟨eCon⟩, ⟨cmPosetOfCongrIso eCon⟩⟩

private lemma thm_free_br_semi_transport (W : SubvarietyClass varBr.{w})
    (V : Set (Bundled.{w} hilbertLanguage.Structure)) (n : ℕ)
    (instFHi : HilbertAlgebra (FreeHi V n))
    {s : hilbertLanguage.Structure (FreeHi V n)}
    (hs : @hilbertStructure (FreeHi V n) instFHi = s)
    (e1 : @Language.Equiv brouwerianLanguage
      (AcAlg (@CmPoset hilbertLanguage (FreeHi V n) (@hilbertStructure _ instFHi)))
      (FreeBr W n)
      (acBrouwerianStr (@CmPoset hilbertLanguage (FreeHi V n) (@hilbertStructure _ instFHi)))
      inferInstance)
    (he1 : ∀ u, e1 (@cmMapS (FreeHi V n) instFHi (FreeAlgebra.iot V _ u)) =
      FreeAlgebra.iot (W : Set (Bundled.{w} brouwerianLanguage.Structure)) _ u) :
    let _ := @acBrouwerianStr (@CmPoset hilbertLanguage (FreeHi V n) s) inferInstance
    @Nonempty (@Language.Equiv brouwerianLanguage (FreeBr W n)
      (AcAlg (@CmPoset hilbertLanguage (FreeHi V n) s)) inferInstance _) ∧
    @Substructure.closure brouwerianLanguage
      (AcAlg (@CmPoset hilbertLanguage (FreeHi V n) s)) _
      (⋃ i : Fin n, {C : AcAlg (@CmPoset hilbertLanguage (FreeHi V n) s) |
        (C : Set _) ⊆ @cmMapSSet hilbertLanguage hilbertOneTerm (FreeHi V n) s
          (FreeAlgebra.iot V _ (ULift.up i))}) = ⊤ := by
  subst hs
  let s0 := @hilbertStructure (FreeHi V n) instFHi
  let P := @CmPoset hilbertLanguage (FreeHi V n) s0
  let _ : brouwerianLanguage.Structure (AcAlg P) := @acBrouwerianStr P inferInstance
  let G : Set (AcAlg P) :=
    ⋃ i : Fin n, {C : AcAlg P |
      (C : Set _) ⊆ @cmMapSSet hilbertLanguage hilbertOneTerm (FreeHi V n) s0
        (FreeAlgebra.iot V _ (ULift.up i))}
  have hgen : Substructure.closure brouwerianLanguage G = ⊤ := eq_top_iff.mpr fun C _ ↦ by
    have hle : Substructure.closure brouwerianLanguage
        (Set.range (FreeAlgebra.iot (W : Set (Bundled.{w} brouwerianLanguage.Structure)) _)) ≤
        (Substructure.closure brouwerianLanguage G).comap e1.symm.toHom :=
      Substructure.closure_le.mpr fun _ ⟨⟨i⟩, h⟩ ↦ Substructure.subset_closure <|
        Set.mem_iUnion.mpr ⟨i, by
          have hi := he1 (ULift.up i)
          rw [← h, ← hi]
          have heq : e1.symm.toHom (e1 (@cmMapS (FreeHi V n) instFHi
              (FreeAlgebra.iot V _ (ULift.up i)))) =
            @cmMapS (FreeHi V n) instFHi (FreeAlgebra.iot V _ (ULift.up i)) :=
            e1.symm_apply_apply _
          rw [heq]
          exact fun _ hm ↦ (@mem_cmMapS_iff (FreeHi V n) instFHi _ _).mp hm⟩
    rw [FreeAlgebra.closure_range_iot] at hle
    simpa using hle (Substructure.mem_top (e1 C))
  exact ⟨⟨e1.symm⟩, hgen⟩

/-- **Theorem `thm:free-Br-semi`**: for any subvariety `W ⊆ varBr` and `n ≥ 1`, with `V = f(W)`,
`FreeBr W n` is isomorphic to `AcAlg (CmPoset hilbertLanguage (FreeHi V n))`, and the
Brouwerian substructure generated by `⋃ i, pw(S(x_i))` is the entire algebra. -/
theorem thm_free_br_semi (W : SubvarietyClass varBr.{w}) {n : ℕ} (hn : 1 ≤ n) :
    let V : Set (Bundled.{w} hilbertLanguage.Structure) := (subvarietyEmbedBrHi W : Set _)
    let _ := acBrouwerianStr (CmPoset hilbertLanguage (FreeHi V n))
    Nonempty (FreeBr W n ≃[brouwerianLanguage] AcAlg (CmPoset hilbertLanguage (FreeHi V n))) ∧
    Substructure.closure brouwerianLanguage (⋃ i : Fin n,
      {C : AcAlg (CmPoset hilbertLanguage (FreeHi V n)) |
        (C : Set _) ⊆ cmMapSSet hilbertLanguage hilbertOneTerm
          (FreeAlgebra.iot V _ (ULift.up i))}) = ⊤ := by
  dsimp only; have _ := hn
  let V : Set (Bundled.{w} hilbertLanguage.Structure) := (subvarietyEmbedBrHi W : Set _)
  obtain ⟨e1, he1⟩ := freeHi_subvarietyEmbed_equiv_freeExtensionBr W n
  exact thm_free_br_semi_transport W V n (freeHi_subvarietyEmbed_inst W n)
    (freeHi_subvarietyEmbed_structure_eq W n) e1 he1

end FreeBrouwerian

/-! ### 2. Bounded Brouwerian Semilattices, Zero Quotients, and Interlacing (`sec:zero`) -/

section ZeroBrouwerian

/-- Canonical `brouwerianZeroLanguage.Structure` on `AcAlg P` using `acBot P`. -/
@[expose, instance_reducible]
noncomputable def acBrouwerianZeroStr (P : Type w) [PartialOrder P] :
    brouwerianZeroLanguage.Structure (AcAlg P) :=
  @brouwerianZeroStructure (AcAlg P) AcAlg.instBrouwerianSemilattice (acBot P)

/-- Brouwerian-with-zero isomorphism `AcAlg P₀ ≃[brouwerianZeroLanguage] AcAlg P₁` induced by an
order isomorphism `e : P₀ ≃o P₁`. -/
noncomputable def acAlgZeroEquivOfOrderIso {P₀ : Type w} {P₁ : Type w'}
    [PartialOrder P₀] [PartialOrder P₁] (e : P₀ ≃o P₁) :
    @Equiv brouwerianZeroLanguage (AcAlg P₀) (AcAlg P₁)
      (acBrouwerianZeroStr P₀) (acBrouwerianZeroStr P₁) := by
  let _ := acBrouwerianZeroStr P₀; let _ := acBrouwerianZeroStr P₁
  let mapA := Order.Antichain.mapOrderIso e
  let f : AcAlg P₀ → AcAlg P₁ := fun C ↦ ⟨mapA C.toAntichain⟩
  let g : AcAlg P₁ → AcAlg P₀ := fun D ↦ ⟨mapA.symm D.toAntichain⟩
  have hgf : ∀ D, f (g D) = D := fun D ↦ AcAlg.ext (mapA.apply_symm_apply _)
  have hord : ∀ C₁ C₂, f C₁ ≤ f C₂ ↔ C₁ ≤ C₂ := fun C₁ C₂ ↦ by
    rw [AcAlg.le_iff_antichain, AcAlg.le_iff_antichain]; exact mapA.le_iff_le
  have hbot : f (acBot P₀).bot = (acBot P₁).bot := SetLike.ext fun y ↦ by
    have hmem : y ∈ f (acBot P₀).bot ↔ e.symm y ∈ (acBot P₀).bot := Order.Antichain.mem_map_iff
    rw [hmem, mem_acBot_iff, mem_acBot_iff]
    exact ⟨fun hm z hle ↦ e.symm.le_iff_le.mp (hm (e.symm.monotone hle)),
      fun hm z hle ↦ e.le_iff_le.mp
        ((hm (e.apply_symm_apply y ▸ e.monotone hle)).trans_eq (e.apply_symm_apply y).symm)⟩
  refine ⟨⟨f, g, fun C ↦ AcAlg.ext (mapA.symm_apply_apply _), hgf⟩, fun {m} fn xs ↦ ?_,
    fun r _ ↦ isEmptyElim r⟩
  match m, fn with
  | 0, .one => exact AcAlg.ext (map_bot mapA)
  | 0, .zero => exact hbot
  | 2, .inf => exact AcAlg.ext (map_sup mapA _ _)
  | 2, .imp =>
    change f (xs 0 ⇨ xs 1) = f (xs 0) ⇨ f (xs 1); refine eq_of_forall_le_iff fun X ↦ ?_
    rw [← hgf X, BrouwerianSemilattice.le_himp_iff, hord,
      ← (AcAlg.ext (map_sup mapA _ _) : f (g X ⊓ xs 0) = f (g X) ⊓ f (xs 0)), hord,
      BrouwerianSemilattice.le_himp_iff]

private lemma freeHo_subvarietyEmbed_isZ (W₀ : SubvarietyClass varBo.{w}) (n : ℕ) :
    IsHilbertZeroStructure (FreeHo (subvarietyEmbedBoHo W₀ : Set _) n) :=
  mem_varHo_iff.mp (freeAlgebra_mem_varHo (subvarietyEmbedBoHo W₀).isVariety
    (subvarietyEmbedBoHo W₀).subset n)

private lemma freeHo_subvarietyEmbed_finite (W₀ : SubvarietyClass varBo.{w}) (n : ℕ) :
    Finite (FreeHo (subvarietyEmbedBoHo W₀ : Set _) n) :=
  finite_freeAlgebra_ho (subvarietyEmbedBoHo W₀).isVariety (subvarietyEmbedBoHo W₀).subset n

@[instance_reducible]
private noncomputable def freeHo_subvarietyEmbed_inst (W₀ : SubvarietyClass varBo.{w}) (n : ℕ) :
    HilbertAlgebra (FreeHo (subvarietyEmbedBoHo W₀ : Set _) n) :=
  @hilbertZeroAlgebraOfStructure (FreeHo _ n) inferInstance (freeHo_subvarietyEmbed_isZ W₀ n)

@[instance_reducible]
private def freeHo_subvarietyEmbed_bot (W₀ : SubvarietyClass varBo.{w}) (n : ℕ) :
    Bot (FreeHo (subvarietyEmbedBoHo W₀ : Set _) n) :=
  @hilbertZeroBotOfStructure (FreeHo _ n) inferInstance

private lemma freeHo_subvarietyEmbed_structure_eq (W₀ : SubvarietyClass varBo.{w}) (n : ℕ) :
    @hilbertZeroStructure (FreeHo (subvarietyEmbedBoHo W₀ : Set _) n)
        (freeHo_subvarietyEmbed_inst W₀ n) (freeHo_subvarietyEmbed_bot W₀ n) =
      (inferInstance : hilbertZeroLanguage.Structure _) :=
  hilbertZeroStructure_eq _ (freeHo_subvarietyEmbed_isZ W₀ n)

private lemma freeHo_subvarietyEmbed_equiv_freeExtensionBo (W₀ : SubvarietyClass varBo.{w})
    (n : ℕ) :
    let V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure) := (subvarietyEmbedBoHo W₀ : Set _)
    let _ : HilbertAlgebra (FreeHo V₀ n) := @hilbertZeroAlgebraOfStructure (FreeHo V₀ n) _
      (mem_varHo_iff.mp (freeAlgebra_mem_varHo (V₀ := V₀) (subvarietyEmbedBoHo W₀).isVariety
        (subvarietyEmbedBoHo W₀).subset n))
    let _ : Bot (FreeHo V₀ n) := @hilbertZeroBotOfStructure (FreeHo V₀ n) _
    let _ := freeExtensionBoStr (FreeHo V₀ n)
    ∃ e : freeExtensionBo (FreeHo V₀ n) ≃[brouwerianZeroLanguage] FreeBo W₀ n,
      ∀ u, e (cmMapS_ho (FreeHo V₀ n) (FreeAlgebra.iot V₀ _ u)) =
        FreeAlgebra.iot (W₀ : Set (Bundled.{w} brouwerianZeroLanguage.Structure)) _ u := by
  dsimp only
  let V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure) := (subvarietyEmbedBoHo W₀ : Set _)
  have hZ := freeHo_subvarietyEmbed_isZ W₀ n
  let instFHo := freeHo_subvarietyEmbed_inst W₀ n; let botFHo := freeHo_subvarietyEmbed_bot W₀ n
  have hsFHo := freeHo_subvarietyEmbed_structure_eq W₀ n
  have _ := freeHo_subvarietyEmbed_finite W₀ n; let _ := freeExtensionBoStr (FreeHo V₀ n)
  have hFBo_W₀ : Bundled.of (c := brouwerianZeroLanguage.Structure) (FreeBo W₀ n) ∈ W₀ :=
    freeAlgebra_mem_of_variety W₀.isVariety n
  have hFBo_V : Bundled.of (c := hilbertZeroLanguage.Structure)
      (brouwerianZeroToHilbertZero (Bundled.of (FreeBo W₀ n))) ∈ V₀ :=
    (brouwerianZeroToHilbertZero_mem_subvarietyEmbedBoHo_iff (W₀.subset hFBo_W₀)).mpr hFBo_W₀
  let W₀' : Set (Bundled.{w} brouwerianZeroLanguage.Structure) := W₀
  let φ : @Hom hilbertZeroLanguage (FreeHo V₀ n)
      (brouwerianZeroToHilbertZero (Bundled.of (FreeBo W₀ n))) inferInstance
      (brouwerianZeroToHilbertZero (Bundled.of (FreeBo W₀ n))).str :=
    FreeAlgebra.liftOfMem (B := brouwerianZeroToHilbertZero (Bundled.of (FreeBo W₀ n)))
      hFBo_V (FreeAlgebra.iot W₀' _)
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    induction x using FreeAlgebra.induction_on with | h t₁
    induction y using FreeAlgebra.induction_on with | h t₂
    have heq_bo : equationalCongruence W₀' (ULift.{w} (Fin n))
        (reductHilbertZeroTerm t₁) (reductHilbertZeroTerm t₂) := by
      rw [← FreeAlgebra.quotMk_eq_iff, ← FreeAlgebra.realize_iot, ← FreeAlgebra.realize_iot]
      have h1 := FreeAlgebra.liftOfMem_quotMk
        (B := brouwerianZeroToHilbertZero (Bundled.of (FreeBo W₀ n))) hFBo_V
        (FreeAlgebra.iot W₀' _) t₁
      have h2 := FreeAlgebra.liftOfMem_quotMk
        (B := brouwerianZeroToHilbertZero (Bundled.of (FreeBo W₀ n))) hFBo_V
        (FreeAlgebra.iot W₀' _) t₂
      change φ (FreeAlgebra.quotMk V₀ _ t₁) = @Term.realize hilbertZeroLanguage (FreeBo W₀ n)
        (brouwerianZeroHilbertReductStr _) _ _ t₁ at h1
      change φ (FreeAlgebra.quotMk V₀ _ t₂) = @Term.realize hilbertZeroLanguage (FreeBo W₀ n)
        (brouwerianZeroHilbertReductStr _) _ _ t₂ at h2
      rw [h1, h2, realize_reductHilbertZeroTerm, realize_reductHilbertZeroTerm] at hxy; exact hxy
    rw [FreeAlgebra.quotMk_eq_iff, equationalCongruence_rel]
    intro A hAV; rw [show V₀ = classS (brouwerianZeroToHilbertZero '' W₀') from
      lem_f_charact_zero W₀] at hAV
    rcases hAV with ⟨_, ⟨B, hBW, rfl⟩, ⟨emb⟩⟩; let _ := B.str
    refine emb.satisfiesEquation (satisfiesEquation_iff.mpr fun v ↦ ?_)
    change @Term.realize hilbertZeroLanguage B (brouwerianZeroHilbertReductStr B) _ v t₁ =
      @Term.realize hilbertZeroLanguage B (brouwerianZeroHilbertReductStr B) _ v t₂
    rw [realize_reductHilbertZeroTerm (B := (B : Type w)) t₁ v,
      realize_reductHilbertZeroTerm (B := (B : Type w)) t₂ v]
    exact satisfiesEquation_iff.mp ((equationalCongruence_rel.mp heq_bo) B hBW) v
  obtain ⟨ψ, hψ_comp, _⟩ := (lem_min_ext_zero.{w, w} (FreeHo V₀ n) (fun x ↦ hZ.zero_imp x)).2.2
    (Bundled.of (FreeBo W₀ n)) (W₀.subset hFBo_W₀) (embOfHomInj hsFHo φ hφ_inj)
  have hgen : ∀ u, ψ (cmMapS_ho (FreeHo V₀ n) (FreeAlgebra.iot V₀ _ u)) =
      FreeAlgebra.iot W₀' _ u := fun u ↦ by
    rw [hψ_comp, embOfHomInj_apply]; exact FreeAlgebra.liftOfMem_iot hFBo_V _ u
  have hψ_surj : Function.Surjective ψ := fun x ↦ by
    have hle : Substructure.closure brouwerianZeroLanguage (Set.range (FreeAlgebra.iot W₀' _)) ≤
        (ψ.toHom.range : brouwerianZeroLanguage.Substructure (FreeBo W₀' n)) :=
      Substructure.closure_le.mpr fun _ ⟨u, hu⟩ ↦
        ⟨cmMapS_ho _ (FreeAlgebra.iot V₀ _ u), hu ▸ hgen u⟩
    exact (FreeAlgebra.closure_range_iot W₀' _ ▸ hle) (Substructure.mem_top x)
  exact ⟨Language.Equiv.ofBijective ψ.toHom ⟨ψ.injective, hψ_surj⟩, hgen⟩

/-- **Theorem `thm:same-con` (with zero)**: for any subvariety `W₀ ⊆ varBo` and `n : ℕ`, with
`V₀ = f_0(W₀)`, `⟨F_{V₀}(n)⟩ ≃ F_{W₀}(n)`, `Con(F_{W₀}(n)) ≃o Con(F_{V₀}(n))`, and
`Cm(F_{W₀}(n)) ≃o Cm(F_{V₀}(n))`. -/
theorem thm_same_con_zero (W₀ : SubvarietyClass varBo.{w}) (n : ℕ) :
    let V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure) := (subvarietyEmbedBoHo W₀ : Set _)
    let _ : HilbertAlgebra (FreeHo V₀ n) := @hilbertZeroAlgebraOfStructure (FreeHo V₀ n) _
      (mem_varHo_iff.mp (freeAlgebra_mem_varHo (V₀ := V₀) (subvarietyEmbedBoHo W₀).isVariety
        (subvarietyEmbedBoHo W₀).subset n))
    let _ : Bot (FreeHo V₀ n) := @hilbertZeroBotOfStructure (FreeHo V₀ n) _
    Nonempty (freeExtensionBoBundled (FreeHo V₀ n) ≃[brouwerianZeroLanguage] FreeBo W₀ n) ∧
    Nonempty (brouwerianZeroLanguage.Congruence (FreeBo W₀ n) ≃o
      hilbertZeroLanguage.Congruence (FreeHo V₀ n)) ∧
    Nonempty (CmPoset brouwerianZeroLanguage (FreeBo W₀ n) ≃o
      CmPoset hilbertZeroLanguage (FreeHo V₀ n)) := by
  dsimp only
  let V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure) := (subvarietyEmbedBoHo W₀ : Set _)
  have hZ := freeHo_subvarietyEmbed_isZ W₀ n; have _ := freeHo_subvarietyEmbed_finite W₀ n
  let instFHo := freeHo_subvarietyEmbed_inst W₀ n; let botFHo := freeHo_subvarietyEmbed_bot W₀ n
  have hsFHo := freeHo_subvarietyEmbed_structure_eq W₀ n
  obtain ⟨e, _⟩ := freeHo_subvarietyEmbed_equiv_freeExtensionBo W₀ n
  obtain ⟨eExt⟩ := (lem_min_ext_zero.{w, 0} (FreeHo V₀ n) (fun x ↦ hZ.zero_imp x)).2.1
  let _ := freeExtensionBoStr (FreeHo V₀ n)
  let eCon := e.symm.congruenceOrderIso.trans (eExt.symm.trans (congrStructureOrderIso hsFHo))
  exact ⟨⟨e.comp (bundledEquivOfEq (freeExtensionBoBundled_def (FreeHo V₀ n)))⟩,
    ⟨eCon⟩, ⟨cmPosetOfCongrIso eCon⟩⟩

private lemma thm_free_br_semi_0_transport (W₀ : SubvarietyClass varBo.{w})
    (V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)) (n : ℕ)
    (instFHo : HilbertAlgebra (FreeHo V₀ n)) (botFHo : Bot (FreeHo V₀ n))
    {s : hilbertZeroLanguage.Structure (FreeHo V₀ n)}
    (hs : @hilbertZeroStructure (FreeHo V₀ n) instFHo botFHo = s)
    (hfin : @Finite (@CmPoset hilbertZeroLanguage (FreeHo V₀ n) s))
    (hfin_type : @Fintype (@CmPoset hilbertZeroLanguage (FreeHo V₀ n) s))
    (e1 : @Language.Equiv brouwerianZeroLanguage
      (AcAlg (@CmPoset hilbertZeroLanguage (FreeHo V₀ n) (@hilbertZeroStructure _ instFHo botFHo)))
      (FreeBo W₀ n)
      (@freeExtensionBoStr (FreeHo V₀ n) instFHo botFHo) inferInstance)
    (he1 : ∀ u, e1 (@cmMapS_ho (FreeHo V₀ n) instFHo botFHo (FreeAlgebra.iot V₀ _ u)) =
      FreeAlgebra.iot (W₀ : Set (Bundled.{w} brouwerianZeroLanguage.Structure)) _ u) :
    let _ := @acBrouwerianZeroStr (@CmPoset hilbertZeroLanguage (FreeHo V₀ n) s) inferInstance
    let _ := hfin; let _ := hfin_type
    @Nonempty (@Language.Equiv brouwerianZeroLanguage (FreeBo W₀ n)
      (AcAlg (@CmPoset hilbertZeroLanguage (FreeHo V₀ n) s)) inferInstance _) ∧
    @Substructure.closure brouwerianZeroLanguage
      (AcAlg (@CmPoset hilbertZeroLanguage (FreeHo V₀ n) s)) _
      ((⋃ i : Fin n, {C : AcAlg (@CmPoset hilbertZeroLanguage (FreeHo V₀ n) s) |
        (C : Set _) ⊆ @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm (FreeHo V₀ n) s
          (FreeAlgebra.iot V₀ _ (ULift.up i))}) ∪
      {C : AcAlg (@CmPoset hilbertZeroLanguage (FreeHo V₀ n) s) |
        (C : Set _) ⊆ Order.depthLayer (@CmPoset hilbertZeroLanguage (FreeHo V₀ n) s) 1}) =
      ⊤ := by
  subst hs
  let s0 := @hilbertZeroStructure (FreeHo V₀ n) instFHo botFHo
  let P := @CmPoset hilbertZeroLanguage (FreeHo V₀ n) s0
  let _ := @acBrouwerianZeroStr P inferInstance
  let _ := hfin; let _ := hfin_type
  let G : Set (AcAlg P) :=
    (⋃ i : Fin n, {C : AcAlg P |
      (C : Set _) ⊆ @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm (FreeHo V₀ n) s0
        (FreeAlgebra.iot V₀ _ (ULift.up i))}) ∪
    {C : AcAlg P | (C : Set _) ⊆ Order.depthLayer P 1}
  have hgen : Substructure.closure brouwerianZeroLanguage G = ⊤ := eq_top_iff.mpr fun C _ ↦ by
    have hle : Substructure.closure brouwerianZeroLanguage
        (Set.range (FreeAlgebra.iot (W₀ : Set (Bundled.{w} brouwerianZeroLanguage.Structure)) _)) ≤
        (Substructure.closure brouwerianZeroLanguage G).comap e1.symm.toHom :=
      Substructure.closure_le.mpr fun _ ⟨⟨i⟩, h⟩ ↦ Substructure.subset_closure <| Or.inl <|
        Set.mem_iUnion.mpr ⟨i, by
          have hi := he1 (ULift.up i)
          rw [← h, ← hi]
          have heq : e1.symm.toHom (e1 (@cmMapS_ho (FreeHo V₀ n) instFHo botFHo
              (FreeAlgebra.iot V₀ _ (ULift.up i)))) =
            @cmMapS_ho (FreeHo V₀ n) instFHo botFHo (FreeAlgebra.iot V₀ _ (ULift.up i)) :=
            e1.symm_apply_apply _
          rw [heq]
          exact fun _ hm ↦ (@mem_cmMapS_ho_iff (FreeHo V₀ n) instFHo botFHo _ _).mp hm⟩
    rw [FreeAlgebra.closure_range_iot] at hle
    simpa using hle (Substructure.mem_top (e1 C))
  exact ⟨⟨e1.symm⟩, hgen⟩

/-- **Theorem `thm:free-Br-semi-0`**: for any subvariety `W₀ ⊆ varBo` and `n ≥ 1`, with
`V₀ = f_0(W₀)`, `FreeBo W₀ n` is isomorphic to
`AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n))`, and the bounded-Brouwerian substructure
generated by `(⋃ i, pw(S(x_i))) ∪ pw(P_1(n))` equals `⊤`. -/
theorem thm_free_br_semi_0 (W₀ : SubvarietyClass varBo.{w}) {n : ℕ} (hn : 1 ≤ n) :
    let V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure) := (subvarietyEmbedBoHo W₀ : Set _)
    let _ := acBrouwerianZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀ n))
    let _ : Finite (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) :=
      @cmPoset_finite_of_finite hilbertZeroLanguage (FreeHo V₀ n) _
        (finite_freeAlgebra_ho (V₀ := V₀) (subvarietyEmbedBoHo W₀).isVariety
          (subvarietyEmbedBoHo W₀).subset n)
    let _ := Fintype.ofFinite (CmPoset hilbertZeroLanguage (FreeHo V₀ n))
    Nonempty (FreeBo W₀ n ≃[brouwerianZeroLanguage]
      AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n))) ∧
    Substructure.closure brouwerianZeroLanguage
      ((⋃ i : Fin n, {C : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) |
        (C : Set _) ⊆ cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm
          (FreeAlgebra.iot V₀ _ (ULift.up i))}) ∪
      {C : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) |
        (C : Set _) ⊆ Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) 1}) = ⊤ := by
  dsimp only; have _ := hn
  let V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure) := (subvarietyEmbedBoHo W₀ : Set _)
  let hfin_cm : Finite (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) :=
    @cmPoset_finite_of_finite hilbertZeroLanguage (FreeHo V₀ n) _
      (freeHo_subvarietyEmbed_finite W₀ n)
  let hft_cm : Fintype (CmPoset hilbertZeroLanguage (FreeHo V₀ n)) := @Fintype.ofFinite _ hfin_cm
  obtain ⟨e1, he1⟩ := freeHo_subvarietyEmbed_equiv_freeExtensionBo W₀ n
  exact thm_free_br_semi_0_transport W₀ V₀ n (freeHo_subvarietyEmbed_inst W₀ n)
    (freeHo_subvarietyEmbed_bot W₀ n) (freeHo_subvarietyEmbed_structure_eq W₀ n)
    hfin_cm hft_cm e1 he1

/-- Syntactic lift `Term_{∧, →, 1} → Term_{∧, →, 0, 1}`. -/
def liftBrouwerianTermToZero {α : Type*} :
    brouwerianLanguage.Term α → brouwerianZeroLanguage.Term α
  | .var a => .var a
  | .func f ts => match f with
    | .one => brouwerianZeroOneTerm
    | .inf => brouwerianZeroInfTerm (liftBrouwerianTermToZero (ts 0))
        (liftBrouwerianTermToZero (ts 1))
    | .imp => brouwerianZeroImpTerm (liftBrouwerianTermToZero (ts 0))
        (liftBrouwerianTermToZero (ts 1))

/-- `{∧, →, 1}`-reduct structure on a `brouwerianZeroLanguage.Structure B`. -/
@[expose, instance_reducible]
def brouwerianZeroToBrouwerianStr (B : Type*) [brouwerianZeroLanguage.Structure B] :
    brouwerianLanguage.Structure B where
  funMap {n} f x := match n, f with
    | 0, .one => Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.one x
    | 2, .inf => Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf x
    | 2, .imp => Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.imp x
  RelMap {_} r := Empty.elim r

/-- Bundled `{∧, →, 1}`-reduct of a `brouwerianZeroLanguage` structure. -/
@[expose] def brouwerianZeroToBrouwerian (B : Bundled.{w} brouwerianZeroLanguage.Structure) :
    Bundled.{w} brouwerianLanguage.Structure :=
  ⟨B, @brouwerianZeroToBrouwerianStr B B.str⟩

theorem brouwerianZeroToBrouwerian_def (B : Bundled.{w} brouwerianZeroLanguage.Structure) :
    brouwerianZeroToBrouwerian B = ⟨B, @brouwerianZeroToBrouwerianStr B B.str⟩ := by rfl

@[simp] theorem brouwerianZeroToBrouwerian_coe
    (B : Bundled.{w} brouwerianZeroLanguage.Structure) :
    (brouwerianZeroToBrouwerian B : Type w) = (B : Type w) := by rfl

private lemma oneVal_reduct_eq_bo (B : Type w) [brouwerianZeroLanguage.Structure B] :
    @oneVal brouwerianLanguage brouwerianOneTerm B (brouwerianZeroToBrouwerianStr B) =
      @oneVal brouwerianZeroLanguage brouwerianZeroOneTerm B _ := by
  let _ := brouwerianZeroToBrouwerianStr B
  rw [oneVal_def, brouwerianOneTerm_def, oneVal_def, brouwerianZeroOneTerm_def]
  exact Term.realize_constants.trans <| (congrArg (Structure.funMap (L := brouwerianZeroLanguage)
    (BrouwerianZeroOp.one : brouwerianZeroLanguage.Functions 0)) (Subsingleton.elim _ _)).trans
    Term.realize_constants.symm

theorem realize_liftBrouwerianTermToZero {α : Type*} {B : Type w}
    [brouwerianZeroLanguage.Structure B] (t : brouwerianLanguage.Term α) (v : α → B) :
    let _ := brouwerianZeroToBrouwerianStr B
    t.realize v = (liftBrouwerianTermToZero t).realize v := by
  induction t with
  | var _ => rfl
  | @func n f ts ih => match n, f with
    | 0, .one =>
      change Structure.funMap (L := brouwerianZeroLanguage)
        (BrouwerianZeroOp.one : brouwerianZeroLanguage.Functions 0) _ = _
      rw [liftBrouwerianTermToZero, brouwerianZeroOneTerm_def]
      exact (congrArg (Structure.funMap (L := brouwerianZeroLanguage)
        (BrouwerianZeroOp.one : brouwerianZeroLanguage.Functions 0))
        (Subsingleton.elim _ _)).trans Term.realize_constants.symm
    | 2, .inf =>
      change Structure.funMap (L := brouwerianZeroLanguage)
        (BrouwerianZeroOp.inf : brouwerianZeroLanguage.Functions 2) _ = _
      rw [liftBrouwerianTermToZero, brouwerianZeroInfTerm_def]
      exact (congrArg (Structure.funMap (L := brouwerianZeroLanguage)
        (BrouwerianZeroOp.inf : brouwerianZeroLanguage.Functions 2))
        (funext fun i ↦ by fin_cases i <;> exact ih _)).trans Term.realize_functions_apply₂.symm
    | 2, .imp =>
      change Structure.funMap (L := brouwerianZeroLanguage)
        (BrouwerianZeroOp.imp : brouwerianZeroLanguage.Functions 2) _ = _
      rw [liftBrouwerianTermToZero, brouwerianZeroImpTerm_def]
      exact (congrArg (Structure.funMap (L := brouwerianZeroLanguage)
        (BrouwerianZeroOp.imp : brouwerianZeroLanguage.Functions 2))
        (funext fun i ↦ by fin_cases i <;> exact ih _)).trans Term.realize_functions_apply₂.symm

theorem mem_varBr_brouwerianZeroToBrouwerian {B : Bundled.{w} brouwerianZeroLanguage.Structure}
    (hB : B ∈ varBo.{w}) : brouwerianZeroToBrouwerian B ∈ varBr.{w} :=
  let hb := mem_varBo_iff.mp hB
  (@mem_varBr_iff (brouwerianZeroToBrouwerian B)).mpr
    ⟨hb.inf_assoc, hb.inf_comm, hb.inf_idem, hb.imp_self, hb.inf_imp_eq_inf, hb.inf_imp⟩

/-- Zero-expanded variety `W₀` associated to `W ⊆ varBr`: `{B ∈ varBo | B_red ∈ W}`. -/
def zeroLiftVarietyBr (W : Set (Bundled.{w} brouwerianLanguage.Structure)) :
    Set (Bundled.{w} brouwerianZeroLanguage.Structure) :=
  {B | B ∈ varBo.{w} ∧ brouwerianZeroToBrouwerian B ∈ W}

theorem zeroLiftVarietyBr_def (W : Set (Bundled.{w} brouwerianLanguage.Structure)) :
    zeroLiftVarietyBr W = {B | B ∈ varBo.{w} ∧ brouwerianZeroToBrouwerian B ∈ W} := by rfl

@[simp] theorem mem_zeroLiftVarietyBr_iff {W : Set (Bundled.{w} brouwerianLanguage.Structure)}
    {B : Bundled.{w} brouwerianZeroLanguage.Structure} :
    B ∈ zeroLiftVarietyBr W ↔ B ∈ varBo.{w} ∧ brouwerianZeroToBrouwerian B ∈ W := by rfl

theorem isEquationalVariety_zeroLiftVarietyBr
    {W : Set (Bundled.{w} brouwerianLanguage.Structure)} (hW : IsEquationalVariety W) :
    IsEquationalVariety (zeroLiftVarietyBr W) := by
  rcases hW with ⟨E, rfl⟩
  let E₀ : Set brouwerianZeroLanguage.FinEquation := brouwerianZeroFinEquations ∪
    (fun e : brouwerianLanguage.FinEquation ↦
      ⟨e.1, liftBrouwerianTermToZero e.2.1, liftBrouwerianTermToZero e.2.2⟩) '' E
  refine ⟨E₀, Set.ext fun B ↦ ?_⟩
  rw [mem_modelsFinEquations_iff, mem_zeroLiftVarietyBr_iff, varBo_def,
    mem_modelsFinEquations_iff, mem_modelsFinEquations_iff]
  simp only [E₀, Set.mem_union, Set.mem_image, or_imp, forall_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine and_congr Iff.rfl (forall₂_congr fun e _ ↦ ?_)
  let _ := B.str; let _ := brouwerianZeroToBrouwerianStr B
  rw [satisfiesEquation_iff, satisfiesEquation_iff]; refine forall_congr' fun v ↦ ?_
  change @Term.realize brouwerianLanguage B (brouwerianZeroToBrouwerianStr B) _ v e.2.1 =
      @Term.realize brouwerianLanguage B (brouwerianZeroToBrouwerianStr B) _ v e.2.2 ↔ _
  rw [realize_liftBrouwerianTermToZero (B := (B : Type w)) e.2.1 v,
    realize_liftBrouwerianTermToZero (B := (B : Type w)) e.2.2 v]

/-- Canonical `Order.BrouwerianSemilattice` on `c.Quotient` when `Bundled.of M ∈ varBr`. -/
@[instance_reducible]
noncomputable def quotBrouwerianSemilattice {M : Type w} [brouwerianLanguage.Structure M]
    (hM : Bundled.of (c := brouwerianLanguage.Structure) M ∈ varBr.{w})
    (c : brouwerianLanguage.Congruence M) : BrouwerianSemilattice c.Quotient :=
  @brouwerianSemilatticeOfStructure c.Quotient c.instStructureQuotient
    (mem_varBr_iff.mp (isEquationalVariety_varBr.quotient_mem hM c))

private lemma brouwerianStructure_quotBrouwerianSemilattice {M : Type w}
    [brouwerianLanguage.Structure M]
    (hM : Bundled.of (c := brouwerianLanguage.Structure) M ∈ varBr.{w})
    (c : brouwerianLanguage.Congruence M) :
    @brouwerianStructure c.Quotient (quotBrouwerianSemilattice hM c) =
      c.instStructureQuotient :=
  @brouwerianStructure_brouwerianSemilatticeOfStructure c.Quotient c.instStructureQuotient
    (mem_varBr_iff.mp (isEquationalVariety_varBr.quotient_mem hM c))

private lemma brouwerianZeroToBrouwerianStr_quot_eq {M : Type w}
    [brouwerianLanguage.Structure M]
    (hM : Bundled.of (c := brouwerianLanguage.Structure) M ∈ varBr.{w})
    (c : brouwerianLanguage.Congruence M) [Bot c.Quotient] :
    let _ := quotBrouwerianSemilattice hM c; let _ := brouwerianZeroStructure c.Quotient
    @brouwerianZeroToBrouwerianStr c.Quotient (brouwerianZeroStructure c.Quotient) =
      c.instStructureQuotient := by
  let _ := quotBrouwerianSemilattice hM c; let _ := brouwerianZeroStructure c.Quotient
  exact (@structure_ext brouwerianLanguage c.Quotient _ _ (@brouwerianStructure c.Quotient _)
    fun {_} fn _ ↦ by cases fn <;> rfl).trans (brouwerianStructure_quotBrouwerianSemilattice hM c)

private lemma quotBrouwerianSemilattice_top {M : Type w} [brouwerianLanguage.Structure M]
    (hM : Bundled.of (c := brouwerianLanguage.Structure) M ∈ varBr.{w})
    (c : brouwerianLanguage.Congruence M) :
    @Top.top c.Quotient (quotBrouwerianSemilattice hM c).toTop =
      @oneVal brouwerianLanguage brouwerianOneTerm c.Quotient c.instStructureQuotient := by
  have h1 := @oneVal_br c.Quotient (quotBrouwerianSemilattice hM c)
  rw [brouwerianStructure_quotBrouwerianSemilattice hM c] at h1; exact h1.symm

private def boConToBr (B : Type w) [brouwerianZeroLanguage.Structure B] :
    brouwerianZeroLanguage.Congruence B ≃o
      @Congruence brouwerianLanguage B (brouwerianZeroToBrouwerianStr B) :=
  let _ := brouwerianZeroToBrouwerianStr B
  { toFun := fun c ↦ ⟨c.toSetoid, fun {n} f {_ _} h ↦ match n, f with
      | 0, .one => c.fun_equiv (f := BrouwerianZeroOp.one) h
      | 2, .inf => c.fun_equiv (f := BrouwerianZeroOp.inf) h
      | 2, .imp => c.fun_equiv (f := BrouwerianZeroOp.imp) h⟩
    invFun := fun c ↦ ⟨c.toSetoid, fun {n} f {x y} h ↦ match n, f with
      | 0, .one => c.fun_equiv (f := BrouwerianOp.one) h
      | 0, .zero => Subsingleton.elim x y ▸ c.refl _
      | 2, .inf => c.fun_equiv (f := BrouwerianOp.inf) h
      | 2, .imp => c.fun_equiv (f := BrouwerianOp.imp) h⟩
    left_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl
    right_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl, map_rel_iff' := Iff.rfl }

private def hoConToHiLocal (A : Type w) [hilbertZeroLanguage.Structure A] :
    hilbertZeroLanguage.Congruence A ≃o
      @Congruence hilbertLanguage A (hilbertZeroToHilbertStr A) :=
  let _ := hilbertZeroToHilbertStr A
  { toFun := fun c ↦ ⟨c.toSetoid, fun {n} f {_ _} h ↦ match n, f with
      | 0, .one => c.fun_equiv (f := HilbertZeroOp.one) h
      | 2, .imp => c.fun_equiv (f := HilbertZeroOp.imp) h⟩
    invFun := fun c ↦ ⟨c.toSetoid, fun {n} f {x y} h ↦ match n, f with
      | 0, .one => c.fun_equiv (f := HilbertOp.one) h
      | 0, .zero => Subsingleton.elim x y ▸ c.refl _
      | 2, .imp => c.fun_equiv (f := HilbertOp.imp) h⟩
    left_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl
    right_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl, map_rel_iff' := Iff.rfl }

theorem subvarietyEmbedBoHo_zeroLiftVarietyBr (W : SubvarietyClass varBr.{w}) :
    let W₀ : SubvarietyClass varBo.{w} :=
      ⟨zeroLiftVarietyBr W, isEquationalVariety_zeroLiftVarietyBr W.isVariety,
        fun _ h ↦ (mem_zeroLiftVarietyBr_iff.mp h).1⟩
    (subvarietyEmbedBoHo W₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)) =
      zeroLiftVariety (subvarietyEmbedBrHi W : Set _) := by
  dsimp only
  let W₀ : SubvarietyClass varBo.{w} := ⟨zeroLiftVarietyBr W,
    isEquationalVariety_zeroLiftVarietyBr W.isVariety, fun _ h ↦ (mem_zeroLiftVarietyBr_iff.mp h).1⟩
  have hsub1 := (subvarietyEmbedBoHo W₀).subset
  have hsub2 : zeroLiftVariety (subvarietyEmbedBrHi W : Set _) ⊆ varHo.{w} :=
    fun _ h ↦ (mem_zeroLiftVariety_iff.mp h).1
  have hiff : ∀ A : Bundled.{w} hilbertZeroLanguage.Structure, A ∈ varHo.{w} → Finite A →
      (A ∈ subvarietyEmbedBoHo W₀ ↔ A ∈ zeroLiftVariety (subvarietyEmbedBrHi W : Set _)) := by
    rintro ⟨A, astr⟩ hA _; have hZ := mem_varHo_iff.mp hA
    obtain ⟨instA, instBotA, rfl⟩ := exists_hilbertZeroStr astr hZ
    let _ := instA; let _ := instBotA; let _ := hilbertZeroStructure A
    let _ := freeExtensionBoStr A; let _ := hilbertStructure A
    let _ := acBrouwerianStr (CmPoset hilbertLanguage A)
    let _ := acBrouwerianStr (CmPoset hilbertZeroLanguage A)
    have hbun : brouwerianZeroToBrouwerian (freeExtensionBoBundled A) =
        ⟨freeExtensionBo A, acBrouwerianStr (CmPoset hilbertZeroLanguage A)⟩ := by
      rw [brouwerianZeroToBrouwerian_def, freeExtensionBoBundled_def]
      exact congrArg (fun s ↦ (⟨freeExtensionBo A, s⟩ : Bundled.{w} brouwerianLanguage.Structure))
        (@structure_ext brouwerianLanguage _ _ _ _ fun {m} fn _ ↦ by cases fn <;> rfl)
    obtain ⟨eBr⟩ :
        Nonempty (brouwerianZeroToBrouwerian (freeExtensionBoBundled A) ≃[brouwerianLanguage]
          freeExtensionBrBundled A) :=
      ⟨(bundledEquivOfEq (freeExtensionBrBundled_def A).symm).comp
        ((acAlgEquivOfOrderIso (cmPosetZeroOrderIso A)).comp (bundledEquivOfEq hbun))⟩
    have hhi_eq : hilbertZeroToHilbert ⟨A, hilbertZeroStructure A⟩ =
        @Bundled.of hilbertLanguage.Structure A (hilbertStructure A) :=
      congrArg (fun s ↦ (⟨A, s⟩ : Bundled.{w} hilbertLanguage.Structure))
        (@structure_ext hilbertLanguage _ _ _ _ fun {m} fn _ ↦ by cases fn <;> rfl)
    have hb1 : (⟨A, hilbertZeroStructure A⟩ : Bundled.{w} hilbertZeroLanguage.Structure) ∈
        subvarietyEmbedBoHo W₀ ↔ freeExtensionBoBundled A ∈ W₀ := by
      have hW₀sub : (W₀ : Set _) ⊆ varBo.{w} := W₀.subset
      rw [← SetLike.mem_coe, lem_f_charact_zero W₀]
      change Bundled.of (c := hilbertZeroLanguage.Structure) A ∈
        classS (brouwerianZeroToHilbertZero '' (W₀ : Set _)) ↔ _
      rw [mem_classS_reduct_zero_iff_freeExtensionBo hW₀sub A hZ.zero_imp]
      exact mem_classS_iff_mem_of_variety W₀.isVariety
    have hb2 : freeExtensionBoBundled A ∈ W₀ ↔ freeExtensionBrBundled A ∈ W := by
      change freeExtensionBoBundled A ∈ zeroLiftVarietyBr (W : Set _) ↔ _
      rw [mem_zeroLiftVarietyBr_iff, and_iff_right (freeExtensionBoBundled_mem_varBo A)]
      exact ⟨fun h ↦ (isEquationalVariety_iff_closed.mp W.isVariety).2.1
          (mem_classS_of_embedding h eBr.symm.toEmbedding),
        fun h ↦ (isEquationalVariety_iff_closed.mp W.isVariety).2.1
          (mem_classS_of_embedding h eBr.toEmbedding)⟩
    have hb3 : freeExtensionBrBundled A ∈ W ↔
        (⟨A, hilbertZeroStructure A⟩ : Bundled.{w} hilbertZeroLanguage.Structure) ∈
          zeroLiftVariety (subvarietyEmbedBrHi W : Set _) := by
      have hWsub : (W : Set _) ⊆ varBr.{w} := W.subset
      rw [mem_zeroLiftVariety_iff, and_iff_right hA, hhi_eq, ← SetLike.mem_coe, lem_f_charact W]
      change _ ↔ Bundled.of (c := hilbertLanguage.Structure) A ∈
        classS (brouwerianToHilbert '' (W : Set _))
      rw [mem_classS_reduct_iff_freeExtensionBr hWsub A]
      exact (mem_classS_iff_mem_of_variety W.isVariety).symm
    exact hb1.trans (hb2.trans hb3)
  exact Set.Subset.antisymm
    (subset_of_forall_finite_si_mem (subvarietyEmbedBoHo W₀).isVariety
      (isEquationalVariety_zeroLiftVariety (subvarietyEmbedBrHi W).isVariety)
      (isLocallyFiniteClass_varHo.mono hsub1) fun A hA hAfin _ ↦ (hiff A (hsub1 hA) hAfin).mp hA)
    (subset_of_forall_finite_si_mem
      (isEquationalVariety_zeroLiftVariety (subvarietyEmbedBrHi W).isVariety)
      (subvarietyEmbedBoHo W₀).isVariety (isLocallyFiniteClass_varHo.mono hsub2)
      fun A hA hAfin _ ↦ (hiff A (hsub2 hA) hAfin).mpr hA)

private lemma brouwerian_imp_quot_one_of_struct {F : Type w} [sF : brouwerianLanguage.Structure F]
    (instF : BrouwerianSemilattice F) (hsF : @brouwerianStructure F instF = sF)
    (ϑ : brouwerianLanguage.Congruence F) {S_gen : Set F}
    (hgen : Substructure.closure brouwerianLanguage S_gen = ⊤) (z : F)
    (hS : ∀ x ∈ S_gen, ϑ (z ⇨ x) (oneVal brouwerianOneTerm F)) (x : F) :
    ϑ (z ⇨ x) (oneVal brouwerianOneTerm F) := by
  subst hsF; let _ := brouwerianStructure F
  let S : brouwerianLanguage.Substructure F :=
    ⟨{y | ϑ (z ⇨ y) (oneVal brouwerianOneTerm F)}, fun {m} fn xs hxs ↦ match m, fn with
    | 0, .one => by
      change ϑ (z ⇨ ⊤) _; rw [BrouwerianSemilattice.himp_top, oneVal_br F]; exact ϑ.refl _
    | 2, .inf => by
      change ϑ (z ⇨ (xs 0 ⊓ xs 1)) _; rw [BrouwerianSemilattice.himp_inf_distrib]
      refine ϑ.trans (ϑ.fun_equiv (f := BrouwerianOp.inf) (x := ![z ⇨ xs 0, z ⇨ xs 1])
        (y := ![oneVal _ F, oneVal _ F]) fun i ↦ by fin_cases i <;> exact hxs _) ?_
      change ϑ (oneVal _ F ⊓ oneVal _ F) _; rw [oneVal_br F, inf_idem]; exact ϑ.refl _
    | 2, .imp => by
      change ϑ (z ⇨ (xs 0 ⇨ xs 1)) _; rw [BrouwerianSemilattice.himp_distrib]
      refine ϑ.trans (ϑ.fun_equiv (f := BrouwerianOp.imp) (x := ![z ⇨ xs 0, z ⇨ xs 1])
        (y := ![oneVal _ F, oneVal _ F]) fun i ↦ by fin_cases i <;> exact hxs _) ?_
      change ϑ (oneVal _ F ⇨ oneVal _ F) _
      rw [oneVal_br F, BrouwerianSemilattice.himp_self]; exact ϑ.refl _⟩
  exact show x ∈ S from (eq_top_iff.mpr (hgen ▸ (Substructure.closure_le (S := S)).mpr hS)) ▸
    Substructure.mem_top x

/-- **Theorem `thm:quotient` (Brouwerian semilattice case)**: for any variety `W ⊆ varBr` and
`n ≥ 1`, `FreeBo (zeroLiftVarietyBr W) n` is isomorphic to `FreeBr W (n + 1) / ϑ`, where
`ϑ = ⨆ i : Fin n, θ(x_n ⇨ x_i, 1)` and `0` is `x_n / ϑ`. -/
theorem thm_quotient_br {W : Set (Bundled.{w} brouwerianLanguage.Structure)}
    (hW : IsEquationalVariety W) (hWsub : W ⊆ varBr.{w}) {n : ℕ} (hn : 1 ≤ n) :
    let F := FreeBr W (n + 1)
    let _ : BrouwerianSemilattice F := @brouwerianSemilatticeOfStructure F _
      (mem_varBr_iff.mp (hWsub (freeAlgebra_mem_of_variety hW _)))
    let ϑ : brouwerianLanguage.Congruence F :=
      ⨆ i : Fin n, Congruence.principal (L := brouwerianLanguage)
        (FreeAlgebra.iot W _ (ULift.up (Fin.last n)) ⇨
          FreeAlgebra.iot W _ (ULift.up i.castSucc))
        (oneVal brouwerianOneTerm F)
    let _ := quotBrouwerianSemilattice (hWsub (freeAlgebra_mem_of_variety hW (n + 1))) ϑ
    let _ : Bot ϑ.Quotient := ⟨ϑ.quotMk (FreeAlgebra.iot W _ (ULift.up (Fin.last n)))⟩
    let _ := brouwerianZeroStructure ϑ.Quotient
    Bundled.of (c := brouwerianZeroLanguage.Structure) ϑ.Quotient ∈ zeroLiftVarietyBr W ∧
      Nonempty (FreeBo (zeroLiftVarietyBr W) n ≃[brouwerianZeroLanguage] ϑ.Quotient) := by
  dsimp only; have _ := hn; let F := FreeBr W (n + 1)
  have hFW := freeAlgebra_mem_of_variety hW (n + 1); have hF := hWsub hFW
  let sF : brouwerianLanguage.Structure F := inferInstance
  let instF : BrouwerianSemilattice F :=
    @brouwerianSemilatticeOfStructure F sF (mem_varBr_iff.mp hF)
  have hsF : @brouwerianStructure F instF = sF :=
    @brouwerianStructure_brouwerianSemilatticeOfStructure F sF (mem_varBr_iff.mp hF)
  let xLast := FreeAlgebra.iot W _ (ULift.up (Fin.last n))
  let xCast (i : Fin n) := FreeAlgebra.iot W _ (ULift.up i.castSucc)
  let ϑ : brouwerianLanguage.Congruence F :=
    ⨆ i : Fin n, Congruence.principal (L := brouwerianLanguage)
      (xLast ⇨ xCast i) (oneVal brouwerianOneTerm F)
  let _ := quotBrouwerianSemilattice hF ϑ
  let _ : Bot ϑ.Quotient := ⟨ϑ.quotMk xLast⟩; let _ := brouwerianZeroStructure ϑ.Quotient
  have hQ_struct := brouwerianZeroToBrouwerianStr_quot_eq hF ϑ
  have hQ_map {m} (fn : brouwerianLanguage.Functions m) (xs : Fin m → ϑ.Quotient) :
      @Structure.funMap brouwerianLanguage ϑ.Quotient ϑ.instStructureQuotient m fn xs =
      @Structure.funMap brouwerianLanguage ϑ.Quotient
        (brouwerianZeroToBrouwerianStr ϑ.Quotient) m fn xs :=
    congrArg (fun s : brouwerianLanguage.Structure ϑ.Quotient ↦ s.funMap fn xs) hQ_struct.symm
  have hz : ∀ q : ϑ.Quotient, (⊥ : ϑ.Quotient) ⇨ q = ⊤ := fun q ↦ by
    obtain ⟨x, rfl⟩ := ϑ.quotMk_surjective q
    have hrel := brouwerian_imp_quot_one_of_struct instF hsF ϑ (FreeAlgebra.closure_range_iot W _)
      xLast (fun y ⟨⟨j⟩, hy⟩ ↦ hy ▸ Fin.lastCases
        (by rw [BrouwerianSemilattice.himp_self, ← oneVal_br F, hsF]; exact ϑ.refl _)
        (fun i ↦ le_iSup (fun i : Fin n ↦ Congruence.principal (L := brouwerianLanguage)
          (xLast ⇨ xCast i) (oneVal brouwerianOneTerm F)) i
          (Congruence.self_principal _ _)) j) x
    have himp : ϑ.quotMk (xLast ⇨ x) = (⊥ : ϑ.Quotient) ⇨ ϑ.quotMk x := by
      have h1 : xLast ⇨ x =
          Structure.funMap (L := brouwerianLanguage) BrouwerianOp.imp ![xLast, x] := by
        rw [← hsF]; rfl
      rw [h1, ϑ.quotMk.map_fun BrouwerianOp.imp, hQ_map BrouwerianOp.imp]; rfl
    exact himp.symm.trans ((ϑ.quotMk_eq_iff.mpr hrel).trans
      ((HomClass.map_oneVal ϑ.quotMk brouwerianOneTerm).trans
        (quotBrouwerianSemilattice_top hF ϑ).symm))
  have hQ_mem : Bundled.of (c := brouwerianZeroLanguage.Structure) ϑ.Quotient ∈
      zeroLiftVarietyBr W :=
    ⟨(@mem_varBo_iff ⟨ϑ.Quotient, _⟩).mpr ⟨inf_assoc, inf_comm, inf_idem,
      BrouwerianSemilattice.himp_self, BrouwerianSemilattice.inf_himp_eq_inf,
      BrouwerianSemilattice.inf_himp, hz⟩,
     (isEquationalVariety_iff_closed.mp hW).1 ⟨⟨ϑ.Quotient, ϑ.instStructureQuotient⟩,
       hW.quotient_mem hFW ϑ, ⟨id, fun fn xs ↦ hQ_map fn xs, fun r _ ↦ isEmptyElim r⟩,
       Function.surjective_id⟩⟩
  refine ⟨hQ_mem, ?_⟩; let F₀ := FreeBo (zeroLiftVarietyBr W) n
  have hF₀ := freeAlgebra_mem_of_variety (isEquationalVariety_zeroLiftVarietyBr hW) n
  let _ := brouwerianZeroToBrouwerianStr F₀
  let α : F₀ →[brouwerianZeroLanguage] ϑ.Quotient :=
    FreeAlgebra.liftOfMem hQ_mem fun u ↦ ϑ.quotMk (xCast u.down)
  let v₀ : ULift.{w} (Fin (n + 1)) → F₀ := fun u ↦ Fin.lastCases
    (Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.zero default)
    (fun i ↦ FreeAlgebra.iot (zeroLiftVarietyBr W) _ (ULift.up i)) u.down
  let f : F →[brouwerianLanguage] F₀ := FreeAlgebra.liftOfMem (B := F₀) hF₀.2 v₀
  have hϑ_le : ϑ ≤ Congruence.ker f := iSup_le fun i ↦ Congruence.principal_le_iff.mpr <| by
    have himp : xLast ⇨ xCast i =
        Structure.funMap (L := brouwerianLanguage) BrouwerianOp.imp ![xLast, xCast i] := by
      rw [← hsF]; rfl
    rw [Congruence.ker_rel, HomClass.map_oneVal, oneVal_reduct_eq_bo F₀, himp,
      f.map_fun BrouwerianOp.imp]
    have hargs : f ∘ ![xLast, xCast i] =
        ![Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.zero default,
          FreeAlgebra.iot (zeroLiftVarietyBr W) _ (ULift.up i)] := funext fun j ↦ by
      fin_cases j <;> change f (FreeAlgebra.iot W _ _) = _ <;>
        rw [FreeAlgebra.liftOfMem_iot (L := brouwerianLanguage) (B := F₀) hF₀.2 v₀] <;> simp [v₀]
    rw [hargs]; change @Structure.funMap brouwerianZeroLanguage F₀ _ 2 BrouwerianZeroOp.imp _ = _
    rw [(mem_varBo_iff.mp hF₀.1).zero_imp, oneVal_def, brouwerianZeroOneTerm_def]
    exact (congrArg (Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.one)
      (Subsingleton.elim _ _)).trans Term.realize_constants.symm
  let β_br : ϑ.Quotient →[brouwerianLanguage] F₀ := ϑ.lift f hϑ_le
  let β : ϑ.Quotient →[brouwerianZeroLanguage] F₀ := ⟨β_br, fun {m} fn xs ↦ match m, fn with
    | 0, .one => (congrArg β_br (hQ_map BrouwerianOp.one xs).symm).trans
        (β_br.map_fun BrouwerianOp.one xs)
    | 0, .zero => by
      rw [Subsingleton.elim xs Fin.elim0]; change β_br (ϑ.quotMk xLast) = _
      rw [ϑ.lift_quotMk, FreeAlgebra.liftOfMem_iot (L := brouwerianLanguage) (B := F₀) hF₀.2 v₀]
      simp only [v₀, Fin.lastCases_last]
      exact congrArg (Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.zero)
        (Subsingleton.elim _ _)
    | 2, .inf => (congrArg β_br (hQ_map BrouwerianOp.inf xs).symm).trans
        (β_br.map_fun BrouwerianOp.inf xs)
    | 2, .imp => (congrArg β_br (hQ_map BrouwerianOp.imp xs).symm).trans
        (β_br.map_fun BrouwerianOp.imp xs), fun r _ ↦ isEmptyElim r⟩
  have hcomp_eq : β.comp α = Hom.id _ _ := FreeAlgebra.hom_ext fun ⟨i⟩ ↦ by
    change β_br (α (FreeAlgebra.iot _ _ (ULift.up i))) = _
    rw [FreeAlgebra.liftOfMem_iot, ϑ.lift_quotMk,
      FreeAlgebra.liftOfMem_iot (L := brouwerianLanguage) (B := F₀) hF₀.2 v₀]; simp [v₀]; rfl
  let α_br : @Hom brouwerianLanguage F₀ ϑ.Quotient (brouwerianZeroToBrouwerianStr F₀)
      ϑ.instStructureQuotient := ⟨α, fun {m} fn xs ↦ match m, fn with
    | 0, .one => (α.map_fun BrouwerianZeroOp.one xs).trans (hQ_map BrouwerianOp.one _).symm
    | 2, .inf => (α.map_fun BrouwerianZeroOp.inf xs).trans (hQ_map BrouwerianOp.inf _).symm
    | 2, .imp => (α.map_fun BrouwerianZeroOp.imp xs).trans (hQ_map BrouwerianOp.imp _).symm,
    fun r _ ↦ isEmptyElim r⟩
  have hsub_id : α_br.comp f = ϑ.quotMk := FreeAlgebra.hom_ext fun ⟨j⟩ ↦ by
    change α (f (FreeAlgebra.iot W _ (ULift.up j))) = ϑ.quotMk _
    rw [FreeAlgebra.liftOfMem_iot (L := brouwerianLanguage) (B := F₀) hF₀.2 v₀]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [v₀, Fin.lastCases_last]; exact α.map_fun BrouwerianZeroOp.zero default
    · simp only [v₀, Fin.lastCases_castSucc]; exact FreeAlgebra.liftOfMem_iot hQ_mem _ _
  exact ⟨⟨⟨α, β, fun x ↦ DFunLike.congr_fun hcomp_eq x, fun q ↦ by
    obtain ⟨x, rfl⟩ := ϑ.quotMk_surjective q
    change α (β_br (ϑ.quotMk x)) = _; rw [ϑ.lift_quotMk]; exact DFunLike.congr_fun hsub_id x⟩,
    α.map_fun', fun r _ ↦ isEmptyElim r⟩⟩

/-- For every variety `W ⊆ varBr` and `n ≥ 1`, `Cm(F_{W₀}(n))` embeds as an upset in
`Cm(F_W(n + 1))`. -/
theorem cmPoset_zeroLiftBr_embed_upset_succ {W : Set (Bundled.{w} brouwerianLanguage.Structure)}
    (hW : IsEquationalVariety W) (hWsub : W ⊆ varBr.{w}) {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : CmPoset brouwerianZeroLanguage (FreeBo (zeroLiftVarietyBr W) n) ↪o
      CmPoset brouwerianLanguage (FreeBr W (n + 1)),
      ∀ x y, e x ≤ y → ∃ z, e z = y := by
  let F := FreeBr W (n + 1); have hF := hWsub (freeAlgebra_mem_of_variety hW (n + 1))
  let _ : BrouwerianSemilattice F := @brouwerianSemilatticeOfStructure F _ (mem_varBr_iff.mp hF)
  let ϑ : brouwerianLanguage.Congruence F :=
    ⨆ i : Fin n, Congruence.principal (L := brouwerianLanguage)
      (FreeAlgebra.iot W _ (ULift.up (Fin.last n)) ⇨ FreeAlgebra.iot W _ (ULift.up i.castSucc))
      (oneVal brouwerianOneTerm F)
  let _ := quotBrouwerianSemilattice hF ϑ
  let _ : Bot ϑ.Quotient := ⟨ϑ.quotMk (FreeAlgebra.iot W _ (ULift.up (Fin.last n)))⟩
  let _ := brouwerianZeroStructure ϑ.Quotient
  obtain ⟨_, ⟨eqv⟩⟩ := thm_quotient_br hW hWsub hn
  let e13 := eqv.congruenceOrderIso.trans
    ((boConToBr ϑ.Quotient).trans
      (congrStructureOrderIso (brouwerianZeroToBrouwerianStr_quot_eq hF ϑ)))
  let eAll := e13.trans ϑ.correspondence.symm
  refine ⟨⟨⟨fun μ ↦ ⟨(eAll μ.1).1, (isCompletelyMeetIrred_correspondence_iff ϑ (eAll μ.1)).mp
        (by simpa [eAll] using e13.isCompletelyMeetIrred_iff.mpr μ.2)⟩,
      fun _ _ h ↦ Subtype.ext (eAll.injective
        (Subtype.ext (congrArg (Subtype.val : CmPoset brouwerianLanguage F → _) h)))⟩,
    fun {μ₁ μ₂} ↦ by
      change (eAll μ₁.1).1 ≤ (eAll μ₂.1).1 ↔ μ₁.1 ≤ μ₂.1
      rw [← Subtype.mk_le_mk (hx := (eAll μ₁.1).2) (hy := (eAll μ₂.1).2), eAll.le_iff_le]⟩,
    fun x y hxy ↦ ?_⟩
  have hϑy : ϑ ≤ y.1 := (eAll x.1).2.trans hxy
  refine ⟨⟨e13.symm (ϑ.correspondence ⟨y.1, hϑy⟩), e13.symm.isCompletelyMeetIrred_iff.mpr
    ((isCompletelyMeetIrred_correspondence_iff ϑ ⟨y.1, hϑy⟩).mpr y.2)⟩, Subtype.ext ?_⟩
  change (ϑ.correspondence.symm (e13 (e13.symm (ϑ.correspondence ⟨y.1, hϑy⟩)))).1 = y.1
  rw [e13.apply_symm_apply, ϑ.correspondence.symm_apply_apply]

theorem subvarietyEmbedBrHi_top :
    let Wtop : SubvarietyClass varBr.{w} := ⟨varBr.{w}, isEquationalVariety_varBr, Set.Subset.rfl⟩
    (subvarietyEmbedBrHi Wtop : Set _) = varHi.{w} := by
  dsimp only
  let Wtop : SubvarietyClass varBr.{w} := ⟨varBr.{w}, isEquationalVariety_varBr, Set.Subset.rfl⟩
  refine Set.Subset.antisymm (subvarietyEmbedBrHi Wtop).subset
    (subset_of_forall_finite_si_mem isEquationalVariety_varHi (subvarietyEmbedBrHi Wtop).isVariety
      isLocallyFiniteClass_varHi fun ⟨A, astr⟩ hA _ _ ↦ ?_)
  obtain ⟨instA, rfl⟩ := exists_hilbertStr astr (mem_varHi_iff.mp hA)
  let _ := instA; let _ := hilbertStructure A; rw [lem_f_charact Wtop]
  have hWtop : (Wtop : Set _) ⊆ varBr.{w} := Wtop.subset
  change Bundled.of (c := hilbertLanguage.Structure) A ∈
    classS (brouwerianToHilbert '' (Wtop : Set _))
  rw [mem_classS_reduct_iff_freeExtensionBr hWtop A]
  exact subset_classS _ (freeExtensionBrBundled_mem_varBr A)

theorem subvarietyEmbedBoHo_top :
    let W₀top : SubvarietyClass varBo.{w} := ⟨varBo.{w}, isEquationalVariety_varBo, Set.Subset.rfl⟩
    (subvarietyEmbedBoHo W₀top : Set _) = varHo.{w} := by
  dsimp only
  let W₀top : SubvarietyClass varBo.{w} := ⟨varBo.{w}, isEquationalVariety_varBo, Set.Subset.rfl⟩
  refine Set.Subset.antisymm (subvarietyEmbedBoHo W₀top).subset
    (subset_of_forall_finite_si_mem isEquationalVariety_varHo (subvarietyEmbedBoHo W₀top).isVariety
      isLocallyFiniteClass_varHo fun ⟨A, astr⟩ hA _ _ ↦ ?_)
  have hZ := mem_varHo_iff.mp hA
  obtain ⟨instA, instBotA, rfl⟩ := exists_hilbertZeroStr astr hZ
  let _ := instA; let _ := instBotA; let _ := hilbertZeroStructure A; rw [lem_f_charact_zero W₀top]
  have hW₀top : (W₀top : Set _) ⊆ varBo.{w} := W₀top.subset
  change Bundled.of (c := hilbertZeroLanguage.Structure) A ∈
    classS (brouwerianZeroToHilbertZero '' (W₀top : Set _))
  rw [mem_classS_reduct_zero_iff_freeExtensionBo hW₀top A hZ.zero_imp]
  exact subset_classS _ (freeExtensionBoBundled_mem_varBo A)

/-- **Left upset interlacing for Brouwerian varieties (`W` into `W₀`)**: for every variety
`W ⊆ varBr` and `n : ℕ`, `Cm(F_W(n))` embeds as an upset in `Cm(F_{W₀}(n))` (since `F_W(n)` is
finite, its least element `⊥` yields a `Bo`-expansion `(F_W(n), ⊥) ∈ W₀`). -/
theorem cmPoset_br_embed_upset_zeroLiftBr
    {W : Set (Bundled.{w} brouwerianLanguage.Structure)}
    (hW : IsEquationalVariety W) (hWsub : W ⊆ varBr.{w}) (n : ℕ) :
    ∃ e : CmPoset brouwerianLanguage (FreeBr W n) ↪o
      CmPoset brouwerianZeroLanguage (FreeBo (zeroLiftVarietyBr W) n),
      ∀ x y, e x ≤ y → ∃ z, e z = y := by
  let F := FreeBr W n
  have _ : Finite F := finite_freeAlgebra_br hW hWsub n
  let _ : Fintype F := Fintype.ofFinite F
  have hFW : Bundled.of (c := brouwerianLanguage.Structure) F ∈ varBr.{w} :=
    freeAlgebra_mem_varBr hW hWsub n
  let instF : BrouwerianSemilattice F := @brouwerianSemilatticeOfStructure F _
    (mem_varBr_iff.mp hFW)
  have hsF : @brouwerianStructure F instF = (inferInstance : brouwerianLanguage.Structure F) :=
    @brouwerianStructure_brouwerianSemilatticeOfStructure F inferInstance
      (mem_varBr_iff.mp hFW)
  let _ := instF
  let zBot : F := Finset.univ.inf id
  have hzBot_le (x : F) : zBot ≤ x := Finset.inf_le (Finset.mem_univ x)
  let _ : Bot F := ⟨zBot⟩
  let _ := brouwerianZeroStructure F
  let sF : brouwerianLanguage.Structure F := FreeAlgebra.instStructureFreeAlgebra W _
  let F_alg : Bundled.{w} brouwerianZeroLanguage.Structure :=
    ⟨F, brouwerianZeroStructure F⟩
  have hRed_str : @brouwerianZeroToBrouwerianStr F (brouwerianZeroStructure F) = sF :=
    (@structure_ext brouwerianLanguage F _ _ (@brouwerianStructure F instF)
      fun {_} fn _ ↦ by cases fn <;> rfl).trans hsF
  have hRed_eq : brouwerianZeroToBrouwerian F_alg = ⟨F, sF⟩ := by
    rw [brouwerianZeroToBrouwerian_def]
    exact congrArg (fun s ↦ (⟨F, s⟩ : Bundled.{w} brouwerianLanguage.Structure)) hRed_str
  have hz_imp (x : F) :
      @Structure.funMap brouwerianZeroLanguage F (brouwerianZeroStructure F) 2
          BrouwerianZeroOp.imp
          ![@Structure.funMap brouwerianZeroLanguage F (brouwerianZeroStructure F) 0
              BrouwerianZeroOp.zero default, x] =
        @Structure.funMap brouwerianZeroLanguage F (brouwerianZeroStructure F) 0
          BrouwerianZeroOp.one default := by
    change zBot ⇨ x = ⊤
    exact le_antisymm le_top
      ((BrouwerianSemilattice.le_himp_iff ⊤ zBot x).mpr (inf_le_right.trans (hzBot_le x)))
  have hF_mem_W₀ : F_alg ∈ zeroLiftVarietyBr W := by
    rw [mem_zeroLiftVarietyBr_iff]
    refine ⟨(@mem_varBo_iff F_alg).mpr
      ⟨inf_assoc, inf_comm, inf_idem, BrouwerianSemilattice.himp_self,
        BrouwerianSemilattice.inf_himp_eq_inf, BrouwerianSemilattice.inf_himp, hz_imp⟩, ?_⟩
    rw [hRed_eq]
    exact freeAlgebra_mem_of_variety hW n
  let v_gen : ULift.{w} (Fin n) → F := fun u ↦ FreeAlgebra.iot W (ULift.{w} (Fin n)) u
  let φ : @Hom brouwerianZeroLanguage (FreeBo (zeroLiftVarietyBr W) n) F
      inferInstance (brouwerianZeroStructure F) :=
    FreeAlgebra.liftOfMem (B := F_alg) hF_mem_W₀ v_gen
  have hφ_iot : ∀ u : ULift.{w} (Fin n),
      φ (FreeAlgebra.iot (zeroLiftVarietyBr W) (ULift.{w} (Fin n)) u) = v_gen u :=
    fun u ↦ FreeAlgebra.liftOfMem_iot (B := F_alg) hF_mem_W₀ v_gen u
  let _ := brouwerianZeroToBrouwerianStr (FreeBo (zeroLiftVarietyBr W) n)
  let φ_br : @Hom brouwerianLanguage (FreeBo (zeroLiftVarietyBr W) n) F
      (brouwerianZeroToBrouwerianStr (FreeBo (zeroLiftVarietyBr W) n)) sF :=
    { toFun := φ
      map_fun' := fun {m} fn xs ↦ match m, fn with
        | 0, .one =>
          (φ.map_fun BrouwerianZeroOp.one xs).trans <| by
            change (brouwerianZeroToBrouwerianStr F).funMap BrouwerianOp.one (φ ∘ xs) =
              sF.funMap BrouwerianOp.one (φ ∘ xs)
            rw [hRed_str]
        | 2, .inf =>
          (φ.map_fun BrouwerianZeroOp.inf xs).trans <| by
            change (brouwerianZeroToBrouwerianStr F).funMap BrouwerianOp.inf (φ ∘ xs) =
              sF.funMap BrouwerianOp.inf (φ ∘ xs)
            rw [hRed_str]
        | 2, .imp =>
          (φ.map_fun BrouwerianZeroOp.imp xs).trans <| by
            change (brouwerianZeroToBrouwerianStr F).funMap BrouwerianOp.imp (φ ∘ xs) =
              sF.funMap BrouwerianOp.imp (φ ∘ xs)
            rw [hRed_str]
      map_rel' := fun r _ ↦ isEmptyElim r }
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    have hle : @Substructure.closure brouwerianLanguage F sF
        (Set.range (FreeAlgebra.iot W (ULift.{w} (Fin n)))) ≤ φ_br.range :=
      Substructure.closure_le.mpr fun _ ⟨u, hu⟩ ↦
        ⟨FreeAlgebra.iot (zeroLiftVarietyBr W) _ u, hu ▸ hφ_iot u⟩
    have htop := FreeAlgebra.closure_range_iot W (ULift.{w} (Fin n))
    change _ = (⊤ : @Substructure brouwerianLanguage F sF) at htop
    rw [htop] at hle
    exact hle (@Substructure.mem_top brouwerianLanguage F sF x)
  let eqv := Congruence.quotientKerEquivOfSurjective φ hφ_surj
  let θ := Congruence.ker φ
  let e13 := (congrStructureOrderIso hRed_str.symm).trans
    ((boConToBr F).symm.trans eqv.symm.congruenceOrderIso)
  let eAll := e13.trans θ.correspondence.symm
  refine ⟨⟨⟨fun μ ↦ ⟨(eAll μ.1).1, (isCompletelyMeetIrred_correspondence_iff θ (eAll μ.1)).mp
        (by simpa [eAll] using e13.isCompletelyMeetIrred_iff.mpr μ.2)⟩,
      fun _ _ h ↦ Subtype.ext (eAll.injective
        (Subtype.ext (congrArg (Subtype.val : CmPoset brouwerianZeroLanguage _ → _) h)))⟩,
    fun {μ₁ μ₂} ↦ by
      change (eAll μ₁.1).1 ≤ (eAll μ₂.1).1 ↔ μ₁.1 ≤ μ₂.1
      rw [← Subtype.mk_le_mk (hx := (eAll μ₁.1).2) (hy := (eAll μ₂.1).2), eAll.le_iff_le]⟩,
    fun x y hxy ↦ ?_⟩
  have hθy : θ ≤ y.1 := (eAll x.1).2.trans hxy
  refine ⟨⟨e13.symm (θ.correspondence ⟨y.1, hθy⟩), e13.symm.isCompletelyMeetIrred_iff.mpr
    ((isCompletelyMeetIrred_correspondence_iff θ ⟨y.1, hθy⟩).mpr y.2)⟩, Subtype.ext ?_⟩
  change (θ.correspondence.symm (e13 (e13.symm (θ.correspondence ⟨y.1, hθy⟩)))).1 = y.1
  rw [e13.apply_symm_apply, θ.correspondence.symm_apply_apply]

/-- **Full upset interlacing chain for every Brouwerian variety `W ⊆ varBr` (`n ≥ 1`)**:
`Cm(F_W(n)) ↪o Cm(F_{W₀}(n)) ↪o Cm(F_W(n + 1))` where both embeddings are upset embeddings. -/
theorem cmPoset_br_interlacing {W : Set (Bundled.{w} brouwerianLanguage.Structure)}
    (hW : IsEquationalVariety W) (hWsub : W ⊆ varBr.{w}) {n : ℕ} (hn : 1 ≤ n) :
    (∃ e₁ : CmPoset brouwerianLanguage (FreeBr W n) ↪o
        CmPoset brouwerianZeroLanguage (FreeBo (zeroLiftVarietyBr W) n),
        ∀ x y, e₁ x ≤ y → ∃ z, e₁ z = y) ∧
    (∃ e₂ : CmPoset brouwerianZeroLanguage (FreeBo (zeroLiftVarietyBr W) n) ↪o
        CmPoset brouwerianLanguage (FreeBr W (n + 1)),
        ∀ x y, e₂ x ≤ y → ∃ z, e₂ z = y) :=
  ⟨cmPoset_br_embed_upset_zeroLiftBr hW hWsub n, cmPoset_zeroLiftBr_embed_upset_succ hW hWsub hn⟩

/-- **Full upset interlacing chain for every Hilbert variety `V = subvarietyEmbedBrHi W`
(`W ⊆ varBr`, `n ≥ 1`)**: `Cm(F_V(n)) ↪o Cm(F_{V₀}(n)) ↪o Cm(F_V(n + 1))` as upset embeddings. -/
theorem cmPoset_subvarietyEmbedBrHi_interlacing (W : SubvarietyClass varBr.{w}) {n : ℕ}
    (hn : 1 ≤ n) :
    let V : Set (Bundled.{w} hilbertLanguage.Structure) := (subvarietyEmbedBrHi W : Set _)
    (∃ e₁ : CmPoset hilbertLanguage (FreeHi V n) ↪o
        CmPoset hilbertZeroLanguage (FreeHo (zeroLiftVariety V) n),
        ∀ x y, e₁ x ≤ y → ∃ z, e₁ z = y) ∧
    (∃ e₂ : CmPoset hilbertZeroLanguage (FreeHo (zeroLiftVariety V) n) ↪o
        CmPoset hilbertLanguage (FreeHi V (n + 1)),
        ∀ x y, e₂ x ≤ y → ∃ z, e₂ z = y) := by
  dsimp only
  let V : Set (Bundled.{w} hilbertLanguage.Structure) := (subvarietyEmbedBrHi W : Set _)
  let W₀ : SubvarietyClass varBo.{w} :=
    ⟨zeroLiftVarietyBr W, isEquationalVariety_zeroLiftVarietyBr W.isVariety,
      fun _ h ↦ (mem_zeroLiftVarietyBr_iff.mp h).1⟩
  have hV : IsEquationalVariety V := (subvarietyEmbedBrHi W).isVariety
  have hVsub : V ⊆ varHi.{w} := (subvarietyEmbedBrHi W).subset
  obtain ⟨e₁, he₁_up⟩ := cmPoset_br_embed_upset_zeroLiftBr W.isVariety W.subset n
  obtain ⟨e₂, he₂_up⟩ := cmPoset_zeroLift_embed_upset_succ hV hVsub hn
  refine ⟨?_, ⟨e₂, he₂_up⟩⟩
  obtain ⟨_, _, ⟨eBr⟩⟩ := thm_same_con W n
  obtain ⟨_, _, ⟨eBo⟩⟩ := thm_same_con_zero W₀ n
  let eHo_cast := cmPosetFreeAlgebraCast (subvarietyEmbedBoHo_zeroLiftVarietyBr W)
    (ULift.{w} (Fin n))
  let e := (eBr.symm.toOrderEmbedding.comp e₁).comp
    (eBo.toOrderEmbedding.comp eHo_cast.toOrderEmbedding)
  refine ⟨e, fun x y hxy ↦ ?_⟩
  have hxy' : e₁ (eBr.symm x) ≤ eBo.symm (eHo_cast.symm y) := by
    have h1 := eHo_cast.symm.monotone hxy
    have h2 := eBo.symm.monotone h1
    change eBo.symm (eHo_cast.symm (eHo_cast (eBo (e₁ (eBr.symm x))))) ≤
      eBo.symm (eHo_cast.symm y) at h2
    rwa [eHo_cast.symm_apply_apply, eBo.symm_apply_apply] at h2
  obtain ⟨z, hz⟩ := he₁_up (eBr.symm x) (eBo.symm (eHo_cast.symm y)) hxy'
  refine ⟨eBr z, ?_⟩
  change eHo_cast (eBo (e₁ (eBr.symm (eBr z)))) = y
  rw [eBr.symm_apply_apply, hz, eBo.apply_symm_apply, eHo_cast.apply_symm_apply]

/-- **Right-to-middle upset interlacing (`varBr` into `varBo`)**: `Cm(F_{Br}(n))` embeds as an
upset in `Cm(F_{Bo}(n))`. -/
theorem cmPoset_varBr_embed_upset_varBo (n : ℕ) :
    ∃ e : CmPoset brouwerianLanguage (FreeBr varBr.{w} n) ↪o
      CmPoset brouwerianZeroLanguage (FreeBo varBo.{w} n),
      ∀ x y, e x ≤ y → ∃ z, e z = y := by
  let Wtop : SubvarietyClass varBr.{w} := ⟨varBr.{w}, isEquationalVariety_varBr, Set.Subset.rfl⟩
  let W₀top : SubvarietyClass varBo.{w} := ⟨varBo.{w}, isEquationalVariety_varBo, Set.Subset.rfl⟩
  obtain ⟨_, _, ⟨eBr⟩⟩ := thm_same_con Wtop n; obtain ⟨_, _, ⟨eBo⟩⟩ := thm_same_con_zero W₀top n
  obtain ⟨eHi, _, heHi_up⟩ := cmPoset_varHi_embed_upset_varHo.{w} n
  let eHi_cast := cmPosetFreeAlgebraCast (subvarietyEmbedBrHi_top.{w}) (ULift.{w} (Fin n))
  let eHo_cast := cmPosetFreeAlgebraCast (subvarietyEmbedBoHo_top.{w}).symm (ULift.{w} (Fin n))
  let e := (eBr.toOrderEmbedding.comp eHi_cast.toOrderEmbedding).comp
    (eHi.comp (eHo_cast.toOrderEmbedding.comp eBo.symm.toOrderEmbedding))
  refine ⟨e, fun x y hxy ↦ ?_⟩
  have h1 : eBo (eBo.symm (eHo_cast (eHi (eHi_cast (eBr x))))) ≤ eBo y := eBo.monotone hxy
  rw [eBo.apply_symm_apply] at h1
  have hxy' : eHi (eHi_cast (eBr x)) ≤ eHo_cast.symm (eBo y) := by
    simpa only [OrderIso.symm_apply_apply] using eHo_cast.symm.monotone h1
  obtain ⟨z, hz⟩ := heHi_up (eHi_cast (eBr x)) (eHo_cast.symm (eBo y)) hxy'
  refine ⟨eBr.symm (eHi_cast.symm z), ?_⟩
  change eBo.symm (eHo_cast (eHi (eHi_cast (eBr (eBr.symm (eHi_cast.symm z)))))) = y
  rw [eBr.apply_symm_apply, eHi_cast.apply_symm_apply, hz, eHo_cast.apply_symm_apply,
    eBo.symm_apply_apply]

end ZeroBrouwerian

end Papers.arxiv_2607_18852
