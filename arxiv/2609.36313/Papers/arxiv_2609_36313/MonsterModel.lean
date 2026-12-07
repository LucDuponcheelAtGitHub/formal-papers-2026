module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jagiella,
   "On canonicity of almost linear minimal orders", arXiv:2609.36313 (v2),
   https://arxiv.org/abs/2609.36313v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36313.AlmostEqual
public import PaperLib.ModelTheory.Saturation.Defs
public import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
public import PaperLib.ModelTheory.Saturation.DefinableSetDichotomy
public import Mathlib.ModelTheory.Types

/-!
# Monster Models, Unique Non-Algebraic Types, and Almost Equality

This module formalizes Remark 2.2 of Grzegorz Jagiella, *On canonicity of almost linear minimal
orders* (`arXiv:2609.36313v2`), under standard Lean axioms: `inducedConstantsStructure` (`L[[M]]`
along `e : M ↪ₑ[L] Mbar`), `IsNonAlgebraicType` / `existsUnique_isNonAlgebraicType` / `nonAlgType`
(unique non-algebraic $1$-type over minimal `M`), `RealizesTypeOver` / `typeRealizations` /
`realizes_isNonAlgebraicType_iff_notMem_range` (`p(Mbar) = Mbar \ range e`), and
`AlmostEqual.realize_iff_of_realizes_nonAlg` / `almostEqual_iff_agree_on_nonAlg` / `extendRel₂` /
`almostEqual_iff_extendRel₂_eq_on_nonAlg` / `exists_monster_almostEqual_iff_agree_on_nonAlg`.

## Source correspondence

- Section 2 (Remark 2.2, `minimal2.tex`, lines 160–162): all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open Cardinal FirstOrder FirstOrder.Language Set

universe u v w w'

section InducedConstants

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Canonical `L[[M]]`-structure on `Mbar` induced by `e : M ↪ₑ[L] Mbar`, interpreting each
constant `m : M` as `e m`. -/
@[expose, instance_reducible]
def inducedConstantsStructure {Mbar : Type w'} [L.Structure Mbar] (e : M ↪ₑ[L] Mbar) :
    L[[M]].Structure Mbar :=
  @Language.withConstantsStructure L Mbar _ M (constantsOn.structure e)

/-- Under `inducedConstantsStructure e`, `Mbar` models `L[[M]].completeTheory M`. -/
theorem models_completeTheory_of_elementaryEmbedding {Mbar : Type w'} [L.Structure Mbar]
    (e : M ↪ₑ[L] Mbar) :
    @Theory.Model L[[M]] Mbar (inducedConstantsStructure e) (L[[M]].completeTheory M) := by
  let _ : (constantsOn M).Structure Mbar := constantsOn.structure e
  refine ⟨fun φ hM ↦ ?_⟩
  have hM' := (Formula.realize_equivSentence_symm_con M φ).mpr hM
  have hN' : (Formula.equivSentence.symm φ).Realize e := by
    simpa only [Function.comp_id] using (e.map_formula (Formula.equivSentence.symm φ) id).mpr hM'
  exact (Formula.realize_equivSentence_symm Mbar φ e).mp hN'

omit M in
private lemma formula_realize_constantsVarsEquiv {N : Type w'} [L.Structure N]
    {α β : Type*} [(L.withConstants α).Structure N] [(L.lhomWithConstants α).IsExpansionOn N]
    (φ : (L.withConstants α).Formula β) (v : β → N) :
    Formula.Realize (BoundedFormula.constantsVarsEquiv φ : L.Formula (α ⊕ β))
        (Sum.elim (fun a ↦ (L.con a : N)) v) ↔ φ.Realize v :=
  BoundedFormula.realize_constantsVarsEquiv

/-- Evaluating an `L[[M]]`-formula at `e ∘ v` in `(Mbar, inducedConstantsStructure e)` agrees with
evaluating it at `v` in `M`. -/
theorem realize_withConstants_comp {Mbar : Type w'} [L.Structure Mbar] (e : M ↪ₑ[L] Mbar)
    {α : Type*} (φ : L[[M]].Formula α) (v : α → M) :
    @Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) α φ (e ∘ v) ↔ φ.Realize v := by
  let _ : (constantsOn M).Structure Mbar := constantsOn.structure e
  have hexp : (L.lhomWithConstants M).IsExpansionOn Mbar := L.withConstants_expansion M
  have hM : Formula.Realize (BoundedFormula.constantsVarsEquiv φ : L.Formula (M ⊕ α))
      (Sum.elim id v) ↔ φ.Realize v := formula_realize_constantsVarsEquiv φ v
  have hN : Formula.Realize (BoundedFormula.constantsVarsEquiv φ : L.Formula (M ⊕ α))
      (Sum.elim e (e ∘ v)) ↔
      @Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) α φ (e ∘ v) :=
    @formula_realize_constantsVarsEquiv L Mbar _ _ _ (L.withConstantsStructure M) hexp φ (e ∘ v)
  have heq : (Sum.elim e (e ∘ v) : M ⊕ α → Mbar) = e ∘ Sum.elim id v := by ext (m | a) <;> rfl
  rw [← hN, heq]
  exact (e.map_formula (BoundedFormula.constantsVarsEquiv φ) (Sum.elim id v)).trans hM

private lemma vec2_eq_self {α : Type*} (v : Fin 2 → α) : ![v 0, v 1] = v := by
  ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]

private lemma vec1_eq_self {α : Type*} (v : Fin 1 → α) : (fun _ : Fin 1 ↦ v 0) = v :=
  funext fun i ↦ congr_arg v (Subsingleton.elim 0 i)

private noncomputable def toUnivFormula {α : Type*} (φ : L[[M]].Formula α) :
    L[[↥(Set.univ : Set M)]].Formula α :=
  (L.lhomWithConstantsMap (fun m : M ↦ (⟨m, Set.mem_univ m⟩ : ↥(Set.univ : Set M)))).onFormula φ

private lemma realize_toUnivFormula {α : Type*} (φ : L[[M]].Formula α) (v : α → M) :
    (toUnivFormula φ).Realize v ↔ φ.Realize v := by
  let toU : M → ↥(Set.univ : Set M) := fun m ↦ ⟨m, Set.mem_univ m⟩
  have _ : (@LHom.constantsOnMap M ↥(Set.univ : Set M) toU).IsExpansionOn M :=
    constantsOnMap_isExpansionOn rfl
  have _ : (L.lhomWithConstantsMap toU).IsExpansionOn M := LHom.sumMap_isExpansionOn _ _ M
  exact LHom.realize_onFormula (L.lhomWithConstantsMap toU) φ

/-- A binary relation `R : M → M → Prop` is `M`-definable (`DefinableRel₂ Set.univ L R`) iff it is
realized in `M` by some `L[[M]]`-formula in two free variables. -/
theorem definableRel₂_univ_iff_exists_formula_withConstants {R : M → M → Prop} :
    DefinableRel₂ (Set.univ : Set M) L R ↔
      ∃ φ : L[[M]].Formula (Fin 2), ∀ x y : M, φ.Realize ![x, y] ↔ R x y := by
  rw [definableRel₂_iff_definable]
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun ⟨φ, hφ⟩ ↦ ⟨toUnivFormula φ, ?_⟩⟩
  · let f : L[[↥(Set.univ : Set M)]] →ᴸ L[[M]] := L.lhomWithConstantsMap Subtype.val
    have _ : (@LHom.constantsOnMap ↥(Set.univ : Set M) M Subtype.val).IsExpansionOn M :=
      constantsOnMap_isExpansionOn rfl
    have _ : f.IsExpansionOn M := LHom.sumMap_isExpansionOn _ _ M
    refine ⟨f.onFormula ψ, fun x y ↦ ?_⟩
    rw [LHom.realize_onFormula]
    simpa only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] using
      (congr_arg ((![x, y] : Fin 2 → M) ∈ ·) hψ).symm.to_iff
  · ext v; simp only [mem_ofPred_eq, realize_toUnivFormula]
    have hv := (hφ (v 0) (v 1)).symm; rwa [vec2_eq_self] at hv

private lemma definable₁_of_withConstants_formula (φ : L[[M]].Formula (Fin 1)) :
    (Set.univ : Set M).Definable₁ L {x : M | φ.Realize (fun _ : Fin 1 ↦ x)} :=
  ⟨toUnivFormula φ, by ext v; simp only [mem_ofPred_eq, realize_toUnivFormula, vec1_eq_self]⟩

private lemma realize_completeTheory_iAlls {Mbar : Type w'} [L.Structure Mbar]
    (e : M ↪ₑ[L] Mbar) {n : ℕ} (ψ : L[[M]].Formula (Fin n)) (hM : ∀ v : Fin n → M, ψ.Realize v) :
    ∀ v : Fin n → Mbar,
      @Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) (Fin n) ψ v := by
  let _ : (constantsOn M).Structure Mbar := constantsOn.structure e
  let σ : L[[M]].Sentence := Formula.iAlls (Fin n) (ψ.relabel Sum.inr)
  have hσM : M ⊨ σ := by
    simp only [σ, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel]
    intro v; simpa only [Sum.elim_comp_inr] using hM v
  have hσN := (models_completeTheory_of_elementaryEmbedding e).realize_of_mem σ hσM
  simp only [σ, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel] at hσN
  intro v; simpa only [Sum.elim_comp_inr] using hσN v

end InducedConstants

section NonAlgebraicType

variable {L : Language.{u, v}}

/-- A complete $1$-type `p` over `M` is *non-algebraic* if every formula in `p` defines an
infinite subset of `M`. -/
@[expose]
def IsNonAlgebraicType (M : Type w) [L.Structure M]
    (p : (L[[M]].completeTheory M).CompleteType (Fin 1)) : Prop :=
  ∀ σ : L[[M]][[Fin 1]].Sentence, σ ∈ p →
    {x : M | (Formula.equivSentence.symm σ).Realize (fun _ : Fin 1 ↦ x)}.Infinite

/-- Definitional unfolding of `IsNonAlgebraicType`. -/
theorem isNonAlgebraicType_def (M : Type w) [L.Structure M]
    (p : (L[[M]].completeTheory M).CompleteType (Fin 1)) :
    IsNonAlgebraicType M p = (∀ σ : L[[M]][[Fin 1]].Sentence, σ ∈ p →
      {x : M | (Formula.equivSentence.symm σ).Realize (fun _ : Fin 1 ↦ x)}.Infinite) := rfl

/-- Propositional unfolding of `IsNonAlgebraicType`. -/
@[grind =]
theorem isNonAlgebraicType_iff {M : Type w} [L.Structure M]
    {p : (L[[M]].completeTheory M).CompleteType (Fin 1)} :
    IsNonAlgebraicType M p ↔ ∀ σ : L[[M]][[Fin 1]].Sentence, σ ∈ p →
      {x : M | (Formula.equivSentence.symm σ).Realize (fun _ : Fin 1 ↦ x)}.Infinite := Iff.rfl

variable {M : Type w} [L.Structure M]

/-- Characterization of `IsNonAlgebraicType` directly in terms of `L[[M]].Formula (Fin 1)`. -/
theorem isNonAlgebraicType_iff_forall_formula
    {p : (L[[M]].completeTheory M).CompleteType (Fin 1)} :
    IsNonAlgebraicType M p ↔ ∀ φ : L[[M]].Formula (Fin 1), Formula.equivSentence φ ∈ p →
      {x : M | φ.Realize (fun _ : Fin 1 ↦ x)}.Infinite := by
  rw [isNonAlgebraicType_iff]
  refine ⟨fun h φ hφ ↦ by simpa only [_root_.Equiv.symm_apply_apply] using h _ hφ,
    fun h σ hσ ↦ h _ (by simpa only [_root_.Equiv.apply_symm_apply] using hσ)⟩

/-- In any elementary extension `e : M ↪ₑ[L] Mbar`, the complete $1$-type over `M` of any element
`a ∉ Set.range e` is non-algebraic. -/
theorem isNonAlgebraicType_typeOf_of_notMem_range {Mbar : Type w'} [L.Structure Mbar]
    (e : M ↪ₑ[L] Mbar) {a : Mbar} (ha : a ∉ Set.range e) :
    IsNonAlgebraicType M (@Theory.typeOf L[[M]] (L[[M]].completeTheory M) (Fin 1) Mbar
      (inducedConstantsStructure e) ⟨a⟩ (models_completeTheory_of_elementaryEmbedding e)
      (fun _ ↦ a)) := by
  intro σ hσ hfin
  let φ : L[[M]].Formula (Fin 1) := Formula.equivSentence.symm σ
  let F : Finset M := hfin.toFinset
  let disj : L[[M]].Formula (Fin 1) :=
    (F.toList.map fun m : M ↦ (Term.var 0).equal (Constants.term (L.con m))).foldr (· ⊔ ·) ⊥
  have himpM : ∀ v : Fin 1 → M, (φ.imp disj).Realize v := fun v hv ↦ by
    have hv0 : v 0 ∈ F :=
      hfin.mem_toFinset.mpr (by change φ.Realize (fun _ ↦ v 0); rwa [vec1_eq_self])
    change BoundedFormula.Realize _ v default; rw [BoundedFormula.realize_foldr_sup]
    refine ⟨_, List.mem_map.mpr ⟨v 0, Finset.mem_toList.mpr hv0, rfl⟩, ?_⟩
    change ((Term.var 0).equal (Constants.term (L.con (v 0)))).Realize v
    simp only [Formula.realize_equal, Term.realize_var, Term.realize_constants]; rfl
  let _ : L[[M]].Structure Mbar := inducedConstantsStructure e
  have hdisj : disj.Realize (fun _ : Fin 1 ↦ a) :=
    realize_completeTheory_iAlls e (φ.imp disj) himpM (fun _ : Fin 1 ↦ a)
      ((@Theory.CompleteType.mem_typeOf L[[M]] (L[[M]].completeTheory M) (Fin 1) Mbar
        (inducedConstantsStructure e) ⟨a⟩ (models_completeTheory_of_elementaryEmbedding e)
        (fun _ ↦ a) σ).mp hσ)
  change BoundedFormula.Realize _ _ default at hdisj
  rw [BoundedFormula.realize_foldr_sup] at hdisj
  obtain ⟨χ, hχ, hχa⟩ := hdisj; rcases List.mem_map.mp hχ with ⟨m, -, rfl⟩
  change Formula.Realize ((Term.var 0).equal (Constants.term (L.con m))) _ at hχa
  simp only [Formula.realize_equal, Term.realize_var, Term.realize_constants] at hχa
  exact ha ⟨m, hχa.symm⟩

/-- In a minimal structure `M`, there exists a unique non-algebraic complete $1$-type over `M`. -/
theorem existsUnique_isNonAlgebraicType (hmin : L.IsMinimal M) :
    ∃! p : (L[[M]].completeTheory M).CompleteType (Fin 1), IsNonAlgebraicType M p := by
  have _ : Infinite M := hmin.1
  obtain ⟨Mbar, sMbar, e, hsat, hcard⟩ :=
    L.exists_elementaryEmbedding_isLambdaSaturated_succ_lift_mk M
  have hinfUniv : {x : Fin 1 → M | (⊤ : L.Formula (Empty ⊕ Fin 1)).Realize
      (Sum.elim Empty.elim x)}.Infinite :=
    Set.infinite_univ.mono fun _ _ ↦ Formula.realize_top.mpr trivial
  have hle_Mbar : Order.succ (Cardinal.lift.{max u v} #M) ≤ #Mbar :=
    (e.le_mk_of_infinite_definable hsat Empty.elim ⊤ hinfUniv).trans_eq (Cardinal.mk_congr
      { toFun := fun v ↦ v.1 0, invFun := fun z ↦ ⟨fun _ ↦ z, by simp⟩,
        left_inv := fun v ↦ Subtype.ext (vec1_eq_self v.1), right_inv := fun _ ↦ rfl })
  obtain ⟨a, ha⟩ : ∃ a : Mbar, a ∉ Set.range e := by
    by_contra! hall
    exact (hcard.trans_le hle_Mbar).ne (by rw [Set.eq_univ_of_forall hall, Cardinal.mk_univ])
  let q := @Theory.typeOf L[[M]] (L[[M]].completeTheory M) (Fin 1) Mbar
    (inducedConstantsStructure e) ⟨a⟩ (models_completeTheory_of_elementaryEmbedding e) (fun _ ↦ a)
  have hq : IsNonAlgebraicType M q := isNonAlgebraicType_typeOf_of_notMem_range e ha
  refine ⟨q, hq, fun p hp ↦ SetLike.ext fun σ ↦ ?_⟩
  let φ : L[[M]].Formula (Fin 1) := Formula.equivSentence.symm σ
  rcases hmin.2 {x : M | φ.Realize (fun _ : Fin 1 ↦ x)}
    (definable₁_of_withConstants_formula φ) with hfin | hcfin
  · exact ⟨fun h ↦ False.elim (hp σ h hfin), fun h ↦ False.elim (hq σ h hfin)⟩
  · have heq_not : Formula.equivSentence.symm σ.not = φ.not := Formula.equivSentence.injective
      (by simp only [Formula.equivSentence_not, Formula.equivSentence.apply_symm_apply, φ])
    have hfin' : {x : M | (Formula.equivSentence.symm σ.not).Realize
        (fun _ : Fin 1 ↦ x)}.Finite := by simp only [heq_not, Formula.realize_not]; exact hcfin
    exact ⟨fun _ ↦ (q.mem_or_not_mem σ).resolve_right fun h ↦ hq σ.not h hfin',
      fun _ ↦ (p.mem_or_not_mem σ).resolve_right fun h ↦ hp σ.not h hfin'⟩

/-- The canonical unique non-algebraic complete $1$-type over a minimal structure `M`. -/
@[expose]
noncomputable def nonAlgType (hmin : L.IsMinimal M) :
    (L[[M]].completeTheory M).CompleteType (Fin 1) :=
  (existsUnique_isNonAlgebraicType hmin).exists.choose

/-- Definitional unfolding of `nonAlgType`. -/
theorem nonAlgType_def (hmin : L.IsMinimal M) :
    nonAlgType hmin = (existsUnique_isNonAlgebraicType hmin).exists.choose := rfl

/-- `nonAlgType hmin` is non-algebraic. -/
theorem isNonAlgebraicType_nonAlgType (hmin : L.IsMinimal M) :
    IsNonAlgebraicType M (nonAlgType hmin) :=
  (existsUnique_isNonAlgebraicType hmin).exists.choose_spec

/-- Every non-algebraic complete $1$-type over `M` equals `nonAlgType hmin`. -/
theorem eq_nonAlgType_of_isNonAlgebraicType (hmin : L.IsMinimal M)
    {p : (L[[M]].completeTheory M).CompleteType (Fin 1)} (hp : IsNonAlgebraicType M p) :
    p = nonAlgType hmin :=
  (existsUnique_isNonAlgebraicType hmin).unique hp (isNonAlgebraicType_nonAlgType hmin)

end NonAlgebraicType

section TypeRealizations

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- An element `a : Mbar` realizes `p` over `M` along `e : M ↪ₑ[L] Mbar` if every formula in `p`
holds at `a` under `inducedConstantsStructure e`. -/
@[expose]
def RealizesTypeOver {Mbar : Type w'} [L.Structure Mbar] (e : M ↪ₑ[L] Mbar)
    (p : (L[[M]].completeTheory M).CompleteType (Fin 1)) (a : Mbar) : Prop :=
  ∀ σ : L[[M]][[Fin 1]].Sentence, σ ∈ p →
    @Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) (Fin 1)
      (Formula.equivSentence.symm σ) (fun _ : Fin 1 ↦ a)

/-- Definitional unfolding of `RealizesTypeOver`. -/
theorem realizesTypeOver_def {Mbar : Type w'} [L.Structure Mbar] (e : M ↪ₑ[L] Mbar)
    (p : (L[[M]].completeTheory M).CompleteType (Fin 1)) (a : Mbar) :
    RealizesTypeOver e p a = (∀ σ : L[[M]][[Fin 1]].Sentence, σ ∈ p →
      @Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) (Fin 1)
        (Formula.equivSentence.symm σ) (fun _ : Fin 1 ↦ a)) := rfl

/-- Propositional unfolding of `RealizesTypeOver`. -/
@[grind =]
theorem realizesTypeOver_iff {Mbar : Type w'} [L.Structure Mbar] {e : M ↪ₑ[L] Mbar}
    {p : (L[[M]].completeTheory M).CompleteType (Fin 1)} {a : Mbar} :
    RealizesTypeOver e p a ↔ ∀ σ : L[[M]][[Fin 1]].Sentence, σ ∈ p →
      @Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) (Fin 1)
        (Formula.equivSentence.symm σ) (fun _ : Fin 1 ↦ a) := Iff.rfl

/-- `RealizesTypeOver e p a` holds iff `p` equals `typeOf (fun _ ↦ a)` in
`(Mbar, inducedConstantsStructure e)`. -/
theorem realizesTypeOver_iff_typeOf_eq {Mbar : Type w'} [L.Structure Mbar]
    (e : M ↪ₑ[L] Mbar) (p : (L[[M]].completeTheory M).CompleteType (Fin 1)) (a : Mbar) :
    RealizesTypeOver e p a ↔
      @Theory.typeOf L[[M]] (L[[M]].completeTheory M) (Fin 1) Mbar
        (inducedConstantsStructure e) ⟨a⟩ (models_completeTheory_of_elementaryEmbedding e)
        (fun _ ↦ a) = p := by
  let _ : L[[M]].Structure Mbar := inducedConstantsStructure e
  let _ : Nonempty Mbar := ⟨a⟩
  have _ : Mbar ⊨ L[[M]].completeTheory M := models_completeTheory_of_elementaryEmbedding e
  refine ⟨fun ha ↦ SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_,
    fun hσ ↦ Theory.CompleteType.mem_typeOf.mpr (ha σ hσ)⟩, fun heq σ hσ ↦ ?_⟩
  · by_contra hnp
    have hnot_q : σ.not ∈ (L[[M]].completeTheory M).typeOf (fun _ : Fin 1 ↦ a) :=
      Theory.CompleteType.mem_typeOf.mpr (ha σ.not ((p.not_mem_iff σ).mpr hnp))
    exact ((Theory.CompleteType.not_mem_iff _ σ).mp hnot_q) hσ
  · rw [← heq] at hσ; exact Theory.CompleteType.mem_typeOf.mp hσ

/-- The set `p(Mbar)` of realizations of `p` in `Mbar` along `e : M ↪ₑ[L] Mbar`. -/
@[expose]
def typeRealizations {Mbar : Type w'} [L.Structure Mbar] (e : M ↪ₑ[L] Mbar)
    (p : (L[[M]].completeTheory M).CompleteType (Fin 1)) : Set Mbar :=
  {a : Mbar | RealizesTypeOver e p a}

/-- Definitional unfolding of `typeRealizations`. -/
theorem typeRealizations_def {Mbar : Type w'} [L.Structure Mbar] (e : M ↪ₑ[L] Mbar)
    (p : (L[[M]].completeTheory M).CompleteType (Fin 1)) :
    typeRealizations e p = {a : Mbar | RealizesTypeOver e p a} := rfl

/-- Membership characterization for `typeRealizations`. -/
@[simp, grind =]
theorem mem_typeRealizations_iff {Mbar : Type w'} [L.Structure Mbar] {e : M ↪ₑ[L] Mbar}
    {p : (L[[M]].completeTheory M).CompleteType (Fin 1)} {a : Mbar} :
    a ∈ typeRealizations e p ↔ RealizesTypeOver e p a := Iff.rfl

/-- No element in `Set.range e` can realize a non-algebraic complete $1$-type over `M`. -/
theorem notMem_range_of_realizes_isNonAlgebraicType {Mbar : Type w'} [L.Structure Mbar]
    (e : M ↪ₑ[L] Mbar) {p : (L[[M]].completeTheory M).CompleteType (Fin 1)}
    (hp : IsNonAlgebraicType M p) {a : Mbar} (ha : RealizesTypeOver e p a) : a ∉ Set.range e := by
  rintro ⟨m, rfl⟩
  let φ : L[[M]].Formula (Fin 1) := (Term.var 0).equal (Constants.term (L.con m))
  have hfin : {x : M | φ.Realize (fun _ : Fin 1 ↦ x)}.Finite :=
    (show {x : M | φ.Realize (fun _ : Fin 1 ↦ x)} = {m} from by
      ext x; simp only [mem_ofPred_eq, mem_singleton_iff, φ, Formula.realize_equal,
        Term.realize_var, Term.realize_constants]; rfl) ▸ Set.finite_singleton m
  have hnmem : Formula.equivSentence φ ∉ p := fun hmem ↦ by
    apply hp (Formula.equivSentence φ) hmem; simpa only [_root_.Equiv.symm_apply_apply] using hfin
  have hreal := ha (Formula.equivSentence φ).not ((p.not_mem_iff _).mpr hnmem)
  rw [← Formula.equivSentence_not, _root_.Equiv.symm_apply_apply] at hreal
  let _ : L[[M]].Structure Mbar := inducedConstantsStructure e
  change Formula.Realize φ.not (fun _ : Fin 1 ↦ e m) at hreal
  simp only [φ, Formula.realize_not, Formula.realize_equal, Term.realize_var,
    Term.realize_constants] at hreal
  exact hreal rfl

/-- In any elementary extension `e : M ↪ₑ[L] Mbar` of a minimal structure `M`, `a : Mbar` realizes
a non-algebraic type `p` over `M` iff `a ∉ Set.range e`. -/
theorem realizes_isNonAlgebraicType_iff_notMem_range (hmin : L.IsMinimal M)
    {Mbar : Type w'} [L.Structure Mbar] (e : M ↪ₑ[L] Mbar)
    {p : (L[[M]].completeTheory M).CompleteType (Fin 1)}
    (hp : IsNonAlgebraicType M p) {a : Mbar} : RealizesTypeOver e p a ↔ a ∉ Set.range e := by
  refine ⟨notMem_range_of_realizes_isNonAlgebraicType e hp, fun ha ↦ ?_⟩
  rw [realizesTypeOver_iff_typeOf_eq]
  exact (existsUnique_isNonAlgebraicType hmin).unique
    (isNonAlgebraicType_typeOf_of_notMem_range e ha) hp

/-- In any elementary extension `e : M ↪ₑ[L] Mbar` of a minimal structure `M`,
`typeRealizations e p` for the non-algebraic type `p` equals `(Set.range e)ᶜ`. -/
theorem typeRealizations_isNonAlgebraicType_eq_compl_range (hmin : L.IsMinimal M)
    {Mbar : Type w'} [L.Structure Mbar] (e : M ↪ₑ[L] Mbar)
    {p : (L[[M]].completeTheory M).CompleteType (Fin 1)} (hp : IsNonAlgebraicType M p) :
    typeRealizations e p = (Set.range e)ᶜ :=
  Set.ext fun _ ↦ realizes_isNonAlgebraicType_iff_notMem_range hmin e hp

end TypeRealizations

section MonsterAlmostEqual

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- If `R` and `S` are almost equal `M`-definable binary relations represented by `φR, φS`, then
in any elementary extension `e : M ↪ₑ[L] Mbar`, `φR` and `φS` agree on all pairs `(a, b)` of
realizations of a non-algebraic $1$-type `p` over `M`. -/
theorem AlmostEqual.realize_iff_of_realizes_nonAlg {Mbar : Type w'} [L.Structure Mbar]
    (e : M ↪ₑ[L] Mbar) {p : (L[[M]].completeTheory M).CompleteType (Fin 1)}
    (hp : IsNonAlgebraicType M p) {R S : M → M → Prop} {φR φS : L[[M]].Formula (Fin 2)}
    (hR : ∀ x y : M, φR.Realize ![x, y] ↔ R x y) (hS : ∀ x y : M, φS.Realize ![x, y] ↔ S x y)
    (hae : AlmostEqual R S) :
    ∀ a b : Mbar, RealizesTypeOver e p a → RealizesTypeOver e p b →
      (@Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) (Fin 2) φR ![a, b] ↔
        @Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) (Fin 2) φS ![a, b]) := by
  classical
  obtain ⟨C, hCfin, hagree⟩ := hae
  let F : Finset M := hCfin.toFinset
  let neqFinset (i : Fin 2) : L[[M]].Formula (Fin 2) :=
    formulaListInf (F.toList.map fun m : M ↦ ((Term.var i).equal (Constants.term (L.con m))).not)
  let ψ₂ : L[[M]].Formula (Fin 2) := (neqFinset 0 ⊓ neqFinset 1).imp (φR.iff φS)
  have hψM : ∀ v : Fin 2 → M, ψ₂.Realize v := fun v ↦ by
    rw [Formula.realize_imp, Formula.realize_inf, Formula.realize_iff]
    rintro ⟨hv0, hv1⟩
    have hvC : ∀ i : Fin 2, (neqFinset i).Realize v → v i ∈ C := fun i hvi ↦ by
      by_contra hnot; rw [realize_formulaListInf] at hvi
      have hmem := hvi _ (List.mem_map.mpr
        ⟨v i, Finset.mem_toList.mpr (hCfin.mem_toFinset.mpr hnot), rfl⟩)
      simp only [Formula.realize_not, Formula.realize_equal, Term.realize_var,
        Term.realize_constants] at hmem
      exact hmem rfl
    rw [← vec2_eq_self v]
    exact (hR (v 0) (v 1)).trans
      ((hagree (v 0) (hvC 0 hv0) (v 1) (hvC 1 hv1)).trans (hS (v 0) (v 1)).symm)
  intro a b ha hb
  have hψN := realize_completeTheory_iAlls e ψ₂ hψM ![a, b]
  let _ : L[[M]].Structure Mbar := inducedConstantsStructure e
  change Formula.Realize ψ₂ ![a, b] at hψN
  rw [Formula.realize_imp, Formula.realize_inf, Formula.realize_iff] at hψN
  have hneq : ∀ (i : Fin 2) (c : Mbar), c = ![a, b] i → c ∉ Set.range e →
      (neqFinset i).Realize ![a, b] := fun i c hc hcnot ↦ by
    rw [realize_formulaListInf]; rintro χ hχ; rcases List.mem_map.mp hχ with ⟨m, -, rfl⟩
    simp only [Formula.realize_not, Formula.realize_equal, Term.realize_var,
      Term.realize_constants, ← hc]
    exact fun h ↦ hcnot ⟨m, h.symm⟩
  exact hψN ⟨hneq 0 a rfl (notMem_range_of_realizes_isNonAlgebraicType e hp ha),
    hneq 1 b rfl (notMem_range_of_realizes_isNonAlgebraicType e hp hb)⟩

/-- In any sufficiently saturated elementary extension `e : M ↪ₑ[L] Mbar` of a minimal structure
`M` (`#(Set.range e) < κ` and `IsLambdaSaturated Mbar κ`), two `M`-definable binary relations
represented by `φR, φS` are almost equal iff `φR` and `φS` agree on `p(Mbar)^2`. -/
theorem almostEqual_iff_agree_on_nonAlg (hmin : L.IsMinimal M)
    {Mbar : Type w'} [L.Structure Mbar] (e : M ↪ₑ[L] Mbar)
    {κ : Cardinal.{w'}} (hsat : L.IsLambdaSaturated Mbar κ) (hcard : #(Set.range e) < κ)
    {p : (L[[M]].completeTheory M).CompleteType (Fin 1)} (hp : IsNonAlgebraicType M p)
    {R S : M → M → Prop} {φR φS : L[[M]].Formula (Fin 2)}
    (hR : ∀ x y : M, φR.Realize ![x, y] ↔ R x y) (hS : ∀ x y : M, φS.Realize ![x, y] ↔ S x y) :
    AlmostEqual R S ↔
      ∀ a b : Mbar, RealizesTypeOver e p a → RealizesTypeOver e p b →
        (@Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) (Fin 2) φR ![a, b] ↔
          @Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) (Fin 2) φS ![a, b]) := by
  refine ⟨fun hae ↦ hae.realize_iff_of_realizes_nonAlg e hp hR hS, fun hagree ↦ ?_⟩
  classical
  by_contra hnot_ae
  let I : Type w' := ↥(Set.range e); let param : I → Mbar := Subtype.val
  let inv : M → I := fun m ↦ ⟨e m, m, rfl⟩; let pre : I → M := fun i ↦ i.2.choose
  have hpre_spec : ∀ i : I, e (pre i) = i.1 := fun i ↦ i.2.choose_spec
  have _ : Infinite I := have _ : Infinite M := hmin.1
    Infinite.of_injective inv fun m₁ m₂ hm ↦ e.injective (congr_arg Subtype.val hm)
  have hκ : (ℵ₀ : Cardinal.{w'}) ≤ κ := (Cardinal.aleph0_le_mk I).trans hcard.le
  let neF (j : Fin 2) (i : I) : L.Formula (I ⊕ Fin 2) :=
    ((Term.var (Sum.inr j)).equal (Term.var (Sum.inl i))).not
  let diffLM : L[[M]].Formula (Fin 2) := (φR.iff φS).not
  let diffL : L.Formula (I ⊕ Fin 2) :=
    Formula.relabel (Sum.map inv id) (BoundedFormula.constantsVarsEquiv diffLM)
  let q : Set (L.Formula (I ⊕ Fin 2)) := {diffL} ∪ Set.range (neF 0) ∪ Set.range (neF 1)
  have hdiff_M : ∀ w : Fin 2 → M,
      diffL.Realize (Sum.elim pre w) ↔ ¬ (R (w 0) (w 1) ↔ S (w 0) (w 1)) := fun w ↦ by
    dsimp only [diffL]; rw [Formula.realize_relabel]
    have hsum : Sum.elim pre w ∘ Sum.map inv id = Sum.elim id w := by
      ext (m | j) <;> [exact e.injective (hpre_spec (inv m)); rfl]
    have hcv : Formula.Realize (BoundedFormula.constantsVarsEquiv diffLM : L.Formula (M ⊕ Fin 2))
        (Sum.elim id w) ↔ diffLM.Realize w := formula_realize_constantsVarsEquiv diffLM w
    rw [hsum, hcv]; simp only [diffLM, Formula.realize_not, Formula.realize_iff]
    rw [show φR.Realize w ↔ R (w 0) (w 1) by simpa only [vec2_eq_self] using hR (w 0) (w 1),
      show φS.Realize w ↔ S (w 0) (w 1) by simpa only [vec2_eq_self] using hS (w 0) (w 1)]
  have hdiff_N : ∀ v : Fin 2 → Mbar, diffL.Realize (Sum.elim param v) ↔
      ¬ (@Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) (Fin 2) φR v ↔
          @Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) (Fin 2) φS v) := fun v ↦ by
    let _ : (constantsOn M).Structure Mbar := constantsOn.structure e
    have hexp : (L.lhomWithConstants M).IsExpansionOn Mbar := L.withConstants_expansion M
    dsimp only [diffL]; rw [Formula.realize_relabel]
    have hsum : Sum.elim param v ∘ Sum.map inv id = Sum.elim e v := by ext (m | j) <;> rfl
    have hcv : Formula.Realize (BoundedFormula.constantsVarsEquiv diffLM : L.Formula (M ⊕ Fin 2))
        (Sum.elim e v) ↔
        @Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) (Fin 2) diffLM v :=
      @formula_realize_constantsVarsEquiv L Mbar _ M (Fin 2)
        (L.withConstantsStructure M) hexp diffLM v
    rw [hsum, hcv]; simp only [diffLM, Formula.realize_not, Formula.realize_iff]
  have hq : L.IsFinitelySatisfiableOver param q := by
    rw [isFinitelySatisfiableOver_iff]; intro s hs
    let F : Finset M :=
      (s.biUnion fun χ ↦ if h : ∃ i : I, neF 0 i = χ then {pre h.choose} else ∅) ∪
      (s.biUnion fun χ ↦ if h : ∃ i : I, neF 1 i = χ then {pre h.choose} else ∅)
    obtain ⟨x, hx, y, hy, hxy⟩ :
        ∃ x ∈ (F : Set M)ᶜ, ∃ y ∈ (F : Set M)ᶜ, ¬ (R x y ↔ S x y) := by
      by_contra! hcov; exact hnot_ae ⟨(F : Set M)ᶜ, by simp, hcov⟩
    refine ⟨fun j ↦ e (![x, y] j), fun χ hχ ↦ ?_⟩
    have hcomp : Sum.elim param (fun j ↦ e (![x, y] j)) = e ∘ Sum.elim pre ![x, y] := by
      ext (i | j) <;> [exact (hpre_spec i).symm; rfl]
    rw [hcomp, e.map_formula]
    rcases hs hχ with (rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact (hdiff_M ![x, y]).mpr hxy
    · have hpos : ∃ i' : I, neF 0 i' = neF 0 i := ⟨i, rfl⟩
      have him : pre hpos.choose ∈ F := Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨neF 0 i, hχ, by rw [dite_eq_left hpos]; simp⟩)
      rw [← hpos.choose_spec]; simp only [neF, Formula.realize_not, Formula.realize_equal,
        Term.realize_var, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero]
      exact fun heq ↦ hx (heq ▸ him)
    · have hpos : ∃ i' : I, neF 1 i' = neF 1 i := ⟨i, rfl⟩
      have him : pre hpos.choose ∈ F := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨neF 1 i, hχ, by rw [dite_eq_left hpos]; simp⟩)
      rw [← hpos.choose_spec]; simp only [neF, Formula.realize_not, Formula.realize_equal,
        Term.realize_var, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact fun heq ↦ hy (heq ▸ him)
  obtain ⟨v, hv⟩ := hsat.exists_realize_fin_type hκ hcard param q hq
  have hv_not : ∀ j : Fin 2, v j ∉ Set.range e := by
    rintro j ⟨m, hm⟩
    have hmem := hv (neF j (inv m)) (match j with
      | ⟨0, _⟩ => Or.inl (Or.inr ⟨inv m, rfl⟩) | ⟨1, _⟩ => Or.inr ⟨inv m, rfl⟩)
    simp only [neF, Formula.realize_not, Formula.realize_equal, Term.realize_var,
      Sum.elim_inr, Sum.elim_inl] at hmem
    exact hmem hm.symm
  have hdiff_v := (hdiff_N v).mp (hv diffL (Or.inl (Or.inl rfl)))
  rw [← vec2_eq_self v] at hdiff_v
  exact hdiff_v (hagree (v 0) (v 1)
    ((realizes_isNonAlgebraicType_iff_notMem_range hmin e hp).mpr (hv_not 0))
    ((realizes_isNonAlgebraicType_iff_notMem_range hmin e hp).mpr (hv_not 1)))

/-- Canonical extension of an `M`-definable binary relation `R : M → M → Prop` to `Mbar` along
`e : M ↪ₑ[L] Mbar`. -/
@[expose]
noncomputable def extendRel₂ {Mbar : Type w'} [L.Structure Mbar] (e : M ↪ₑ[L] Mbar)
    {R : M → M → Prop} (hR : DefinableRel₂ (Set.univ : Set M) L R) (a b : Mbar) : Prop :=
  @Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) (Fin 2)
    (definableRel₂_univ_iff_exists_formula_withConstants.mp hR).choose ![a, b]

/-- Definitional unfolding of `extendRel₂`. -/
theorem extendRel₂_def {Mbar : Type w'} [L.Structure Mbar] (e : M ↪ₑ[L] Mbar)
    {R : M → M → Prop} (hR : DefinableRel₂ (Set.univ : Set M) L R) (a b : Mbar) :
    extendRel₂ e hR a b = @Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) (Fin 2)
      (definableRel₂_univ_iff_exists_formula_withConstants.mp hR).choose ![a, b] := rfl

/-- `extendRel₂ e hR` agrees in `Mbar` with any `L[[M]]`-formula defining `R` on `M`. -/
theorem extendRel₂_iff_of_formula {Mbar : Type w'} [L.Structure Mbar] (e : M ↪ₑ[L] Mbar)
    {R : M → M → Prop} (hR : DefinableRel₂ (Set.univ : Set M) L R)
    {φ : L[[M]].Formula (Fin 2)} (hφ : ∀ x y : M, φ.Realize ![x, y] ↔ R x y) (a b : Mbar) :
    extendRel₂ e hR a b ↔
      @Formula.Realize L[[M]] Mbar (inducedConstantsStructure e) (Fin 2) φ ![a, b] := by
  let φ₀ := (definableRel₂_univ_iff_exists_formula_withConstants.mp hR).choose
  have hM : ∀ v : Fin 2 → M, (φ₀.iff φ).Realize v := fun v ↦ by
    rw [Formula.realize_iff, ← vec2_eq_self v]
    exact ((definableRel₂_univ_iff_exists_formula_withConstants.mp hR).choose_spec
      (v 0) (v 1)).trans (hφ (v 0) (v 1)).symm
  have hN := realize_completeTheory_iAlls e (φ₀.iff φ) hM ![a, b]
  let _ : L[[M]].Structure Mbar := inducedConstantsStructure e
  change Formula.Realize (φ₀.iff φ) ![a, b] at hN; rw [Formula.realize_iff] at hN; exact hN

/-- `extendRel₂ e hR` pulls back to `R` along `e : M ↪ₑ[L] Mbar`. -/
@[simp, grind =]
theorem extendRel₂_apply {Mbar : Type w'} [L.Structure Mbar] (e : M ↪ₑ[L] Mbar)
    {R : M → M → Prop} (hR : DefinableRel₂ (Set.univ : Set M) L R) (x y : M) :
    extendRel₂ e hR (e x) (e y) ↔ R x y := by
  have himg : (![e x, e y] : Fin 2 → Mbar) = e ∘ ![x, y] := by
    ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]
  rw [extendRel₂_def, himg, realize_withConstants_comp]
  exact (definableRel₂_univ_iff_exists_formula_withConstants.mp hR).choose_spec x y

/-- Formula-free monster-model characterization of almost equality: in any sufficiently saturated
elementary extension `e : M ↪ₑ[L] Mbar` of a minimal structure `M` (`#(Set.range e) < κ` and
`IsLambdaSaturated Mbar κ`), `R` and `S` are almost equal iff `extendRel₂ e hR` and
`extendRel₂ e hS` agree on `p(Mbar)^2`. -/
theorem almostEqual_iff_extendRel₂_eq_on_nonAlg (hmin : L.IsMinimal M)
    {Mbar : Type w'} [L.Structure Mbar] (e : M ↪ₑ[L] Mbar)
    {κ : Cardinal.{w'}} (hsat : L.IsLambdaSaturated Mbar κ) (hcard : #(Set.range e) < κ)
    {p : (L[[M]].completeTheory M).CompleteType (Fin 1)} (hp : IsNonAlgebraicType M p)
    {R S : M → M → Prop} (hR : DefinableRel₂ (Set.univ : Set M) L R)
    (hS : DefinableRel₂ (Set.univ : Set M) L S) :
    AlmostEqual R S ↔ ∀ a ∈ typeRealizations e p, ∀ b ∈ typeRealizations e p,
      (extendRel₂ e hR a b ↔ extendRel₂ e hS a b) := by
  obtain ⟨φR, hφR⟩ := definableRel₂_univ_iff_exists_formula_withConstants.mp hR
  obtain ⟨φS, hφS⟩ := definableRel₂_univ_iff_exists_formula_withConstants.mp hS
  rw [almostEqual_iff_agree_on_nonAlg hmin e hsat hcard hp hφR hφS]
  exact ⟨fun h a ha b hb ↦ (extendRel₂_iff_of_formula e hR hφR a b).trans
    ((h a b ha hb).trans (extendRel₂_iff_of_formula e hS hφS a b).symm),
    fun h a b ha hb ↦ (extendRel₂_iff_of_formula e hR hφR a b).symm.trans
      ((h a ha b hb).trans (extendRel₂_iff_of_formula e hS hφS a b))⟩

/-- Existential monster-model theorem: every minimal structure `M` admits an elementary extension
`e : M ↪ₑ[L] Mbar` saturated above `#M` in which `M`-definable `R, S` are almost equal iff
`extendRel₂ e hR` and `extendRel₂ e hS` agree on `p(Mbar)^2`. -/
theorem exists_monster_almostEqual_iff_agree_on_nonAlg (hmin : L.IsMinimal M) :
    ∃ (Mbar : Type (max u v w)) (_ : L.Structure Mbar) (e : M ↪ₑ[L] Mbar),
      L.IsLambdaSaturated Mbar (Order.succ (Cardinal.lift.{max u v} #M)) ∧
      #(Set.range e) < Order.succ (Cardinal.lift.{max u v} #M) ∧
      ∀ {p : (L[[M]].completeTheory M).CompleteType (Fin 1)}, IsNonAlgebraicType M p →
        ∀ {R S : M → M → Prop} (hR : DefinableRel₂ (Set.univ : Set M) L R)
          (hS : DefinableRel₂ (Set.univ : Set M) L S),
          AlmostEqual R S ↔ ∀ a ∈ typeRealizations e p, ∀ b ∈ typeRealizations e p,
            (extendRel₂ e hR a b ↔ extendRel₂ e hS a b) := by
  obtain ⟨Mbar, sMbar, e, hsat, hcard⟩ :=
    L.exists_elementaryEmbedding_isLambdaSaturated_succ_lift_mk M
  exact ⟨Mbar, sMbar, e, hsat, hcard, fun {p} hp {R S} hR hS ↦
    almostEqual_iff_extendRel₂_eq_on_nonAlg hmin e hsat hcard hp hR hS⟩

end MonsterAlmostEqual

end Papers.arxiv_2609_36313
