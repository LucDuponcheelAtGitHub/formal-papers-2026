module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar A. Valenzuela Nuncio, "Compactness via
   Consistency Properties", arXiv:2609.26509v2, https://arxiv.org/abs/2609.26509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26509.ConsistencyDefs
import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Semantic and Satisfiability Instances of Infinitary Consistency Properties

Constructs two canonical semantic instances of `InfConsistencyProperty` over `L[[C]]` together
with concrete infinite intended-domain witnesses on `ℕ`:

1. `InfConsistencyProperty.ofModel`: `< μ`-sized $\mathcal{L}_{\kappa\omega}(L[[C]])$ theories
   modeled by a fixed nonempty `L[[C]]`-structure `M` whose elements are named by `C`.
2. `InfConsistencyProperty.ofSatisfiable`: `< μ`-sized $\mathcal{L}_{\kappa\omega}(L[[C]])$
   theories satisfiable in `Type w`, when `μ` is regular, `κ ≤ μ`, and `μ ≤ #C`.

## Main declarations

- `Papers.«arxiv-2609.26509».InfConsistencyProperty.ofModel`, `mem_ofModel_iff`,
  `isSubsetClosed_ofModel`, `isSmallSaturated_ofModel`
- `Papers.«arxiv-2609.26509».InfConsistencyProperty.ofSatisfiable`, `mem_ofSatisfiable_iff`,
  `isSubsetClosed_ofSatisfiable`, `isConstPermInvariant_ofSatisfiable`
- `Papers.«arxiv-2609.26509».natWithConstantsStructure`, `InfConsistencyProperty.natWitness`,
  `InfConsistencyProperty.mem_natWitness_zero_ne_one`,
  `InfConsistencyProperty.natSatisfiableWitness`,
  `InfConsistencyProperty.mem_natSatisfiableWitness_zero_ne_one`

## Source correspondence

- Compiled source: `main_1_.tex` (`arXiv:2609.26509v2`)
- Section 2, clauses `(c1)`–`(c9)` and Theorem 4 (Compactness) (`ofModel`, `ofSatisfiable`).
- See `README.md#formalization-notes` for formalization notes on `(c8)` and `ofModel`.
-/

public section

universe u v uι uκ uC uμ u' w

namespace Papers.arxiv_2609_26509

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaInf Cardinal

/-! ### Private Cardinality, Injectivity, and Model-Preservation Helpers -/

section Helpers

private theorem hasCardinalLT_of_lift_le {X : Type*} {κ : Cardinal.{uκ}} {μ : Cardinal.{uμ}}
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (h : HasCardinalLT X κ) : HasCardinalLT X μ :=
  (hasCardinalLT_lift_iff X μ).mp (((hasCardinalLT_lift_iff X κ).mpr h).of_le hκμ)

private theorem hasCardinalLT_biUnion {α : Type*} {β : Type*} {μ : Cardinal.{uμ}}
    (hμ : μ.IsRegular) {A : Set α} (hA : HasCardinalLT A μ) (F : α → Set β)
    (hF : ∀ a ∈ A, HasCardinalLT (F a) μ) :
    HasCardinalLT (⋃ a ∈ A, F a : Set β) μ := by
  have : Fact μ.IsRegular := ⟨hμ⟩
  refine (hasCardinalLT_iUnion (fun x : A ↦ F x.1) hA fun x ↦ hF x.1 x.2).of_surjective
    (fun ⟨y, hy⟩ ↦ ⟨y, by simpa only [Set.mem_iUnion, Subtype.exists] using hy⟩) ?_
  rintro ⟨y, hy⟩; simp only [Set.mem_iUnion] at hy
  obtain ⟨a, ha, hmem⟩ := hy; exact ⟨⟨y, Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hmem⟩⟩, rfl⟩

private theorem hasCardinalLT_image {α : Type*} {β : Type*} {μ : Cardinal.{uμ}}
    {A : Set α} (hA : HasCardinalLT A μ) (f : α → β) : HasCardinalLT (f '' A : Set β) μ :=
  hA.of_surjective (fun x ↦ ⟨f x.1, x.1, x.2, rfl⟩)
    (by rintro ⟨_, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩)

private theorem term_con_injective {L : Language.{u, v}} {C : Type uC} {α : Type*} :
    Function.Injective (fun c : C ↦ ((L.con c).term : L[[C]].Term α)) :=
  fun _ _ h ↦ Sum.inr_injective (eq_of_heq (Term.func.inj h).2.1)

private theorem not_injective {L : Language.{u, v}} {ι : Type uι} {α : Type*} {n : ℕ} :
    Function.Injective (BoundedFormulaInf.not : L.BoundedFormulaInf ι α n → _) :=
  fun _ _ h ↦ (BoundedFormulaInf.imp.inj h).1

private theorem all_injective {L : Language.{u, v}} {ι : Type uι} {α : Type*} {n : ℕ} :
    Function.Injective (BoundedFormulaInf.all : L.BoundedFormulaInf ι α (n + 1) → _) :=
  fun _ _ h ↦ BoundedFormulaInf.all.inj h

private theorem ex_injective {L : Language.{u, v}} {ι : Type uι} {α : Type*} {n : ℕ} :
    Function.Injective (BoundedFormulaInf.ex : L.BoundedFormulaInf ι α (n + 1) → _) :=
  fun _ _ h ↦ not_injective (all_injective (not_injective h))

private theorem iInf_injective {L : Language.{u, v}} {ι : Type uι} {α : Type*} {n : ℕ} :
    Function.Injective (BoundedFormulaInf.iInf : (ι → L.BoundedFormulaInf ι α n) → _) :=
  fun _ _ h ↦ BoundedFormulaInf.iInf.inj h

private theorem iSup_injective {L : Language.{u, v}} {ι : Type uι} {α : Type*} {n : ℕ} :
    Function.Injective (BoundedFormulaInf.iSup : (ι → L.BoundedFormulaInf ι α n) → _) :=
  fun _ _ h ↦ BoundedFormulaInf.iSup.inj h

private theorem equal_con_injective {L : Language.{u, v}} {ι : Type uι} {C : Type uC} :
    Function.Injective (fun p : C × C ↦
      (BoundedFormulaInf.equal (L.con p.1).term (L.con p.2).term : L[[C]].SentenceInf ι)) := by
  rintro ⟨c₁, c₂⟩ ⟨d₁, d₂⟩ h
  obtain ⟨h₁, h₂⟩ := BoundedFormulaInf.equal.inj h
  exact Prod.ext (term_con_injective h₁) (term_con_injective h₂)

private theorem card_biUnion_iInf_lt {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    {σ : L[[C]].TheoryInf ι} (hinf : ∀ φ ∈ σ, IsInfFormula κ φ) (hcard : HasCardinalLT σ μ)
    {S : Set (ι → L[[C]].SentenceInf ι)}
    (hS : ∀ φs ∈ S, (BoundedFormulaInf.iInf φs : L[[C]].SentenceInf ι) ∈ σ) :
    HasCardinalLT (⋃ φs ∈ S, Set.range φs : Set (L[[C]].SentenceInf ι)) μ := by
  have hS_lt : HasCardinalLT S μ := hcard.of_injective
    (fun x ↦ ⟨BoundedFormulaInf.iInf x.1, hS x.1 x.2⟩)
    fun _ _ h ↦ Subtype.ext (iInf_injective (congrArg Subtype.val h))
  exact hasCardinalLT_biUnion hμ hS_lt Set.range fun φs hφs ↦
    hasCardinalLT_of_lift_le hκμ (isInfFormula_iInf_iff.mp (hinf _ (hS φs hφs))).2

private theorem card_image_all_lt {L : Language.{u, v}} {ι : Type uι} {C : Type uC}
    {μ : Cardinal.{uμ}} (hμ : μ.IsRegular) {σ : L[[C]].TheoryInf ι}
    (hcard : HasCardinalLT σ μ) {S : Set (L[[C]].BoundedFormulaInf ι Empty 1)}
    (hS : ∀ φ ∈ S, φ.all ∈ σ) {D : Set C} (hD : HasCardinalLT D μ) :
    HasCardinalLT {ψ | ∃ φ ∈ S, ∃ c ∈ D, ψ = φ.inst (L.con c).term} μ := by
  have hS_lt : HasCardinalLT S μ := hcard.of_injective
    (fun x ↦ ⟨x.1.all, hS x.1 x.2⟩)
    fun _ _ h ↦ Subtype.ext (all_injective (congrArg Subtype.val h))
  refine (hasCardinalLT_prod hμ.aleph0_le hS_lt hD).of_surjective
    (fun p ↦ ⟨p.1.1.inst (L.con p.2.1).term, p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩) ?_
  rintro ⟨_, φ, hφ, c, hc, rfl⟩; exact ⟨(⟨φ, hφ⟩, ⟨c, hc⟩), rfl⟩

private theorem step_not_model {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} {M : Type w} [L[[C]].Structure M] (hμ : μ.IsRegular)
    {σ : L[[C]].TheoryInf ι} (hinf : ∀ φ ∈ σ, IsInfFormula κ φ) (hcard : HasCardinalLT σ μ)
    (hM : σ.Model M) {S : Set (L[[C]].SentenceInf ι)} (hS : ∀ φ ∈ S, φ.not ∈ σ) :
    (∀ ψ ∈ σ ∪ moveNeg '' S, IsInfFormula κ ψ) ∧
      HasCardinalLT (σ ∪ moveNeg '' S : Set (L[[C]].SentenceInf ι)) μ ∧
      (σ ∪ moveNeg '' S).Model M := by
  have hS_lt : HasCardinalLT S μ := hcard.of_injective (fun x ↦ ⟨x.1.not, hS x.1 x.2⟩)
    fun _ _ h ↦ Subtype.ext (not_injective (congrArg Subtype.val h))
  refine ⟨?_, hasCardinalLT_union hμ.aleph0_le hcard (hasCardinalLT_image hS_lt moveNeg), ?_⟩
  · rintro ψ (hψ | ⟨φ, hφ, rfl⟩)
    · exact hinf ψ hψ
    · exact isInfFormula_moveNeg (isInfFormula_not_iff.mp (hinf φ.not (hS φ hφ)))
  · rw [TheoryInf.model_union_iff]
    refine ⟨hM, TheoryInf.model_iff.mpr fun ψ ⟨φ, hφ, hψ⟩ ↦ ?_⟩
    subst hψ
    have hφ_inf := isInfFormula_not_iff.mp (hinf φ.not (hS φ hφ))
    have hnot := SentenceInf.realize_not.mp (hM.realize_of_mem (hS φ hφ))
    rw [SentenceInf.realize_def, FormulaInf.realize_def] at hnot ⊢
    exact (realize_moveNeg hφ_inf Empty.elim default).mpr hnot

private theorem step_iInf_model {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} {M : Type w} [L[[C]].Structure M] (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    {σ : L[[C]].TheoryInf ι} (hinf : ∀ φ ∈ σ, IsInfFormula κ φ) (hcard : HasCardinalLT σ μ)
    (hM : σ.Model M) {S : Set (ι → L[[C]].SentenceInf ι)}
    (hS : ∀ φs ∈ S, (BoundedFormulaInf.iInf φs : L[[C]].SentenceInf ι) ∈ σ) :
    (∀ ψ ∈ σ ∪ ⋃ φs ∈ S, Set.range φs, IsInfFormula κ ψ) ∧
      HasCardinalLT (σ ∪ ⋃ φs ∈ S, Set.range φs : Set (L[[C]].SentenceInf ι)) μ ∧
      (σ ∪ ⋃ φs ∈ S, Set.range φs).Model M := by
  refine ⟨?_, hasCardinalLT_union hμ.aleph0_le hcard (card_biUnion_iInf_lt hμ hκμ hinf hcard hS),
    ?_⟩
  · rintro ψ (hψ | hψ)
    · exact hinf ψ hψ
    · simp only [Set.mem_iUnion, Set.mem_range] at hψ
      obtain ⟨φs, hφs, i, rfl⟩ := hψ
      exact (isInfFormula_iInf_iff.mp (hinf _ (hS φs hφs))).1 i
  · rw [TheoryInf.model_union_iff]
    refine ⟨hM, TheoryInf.model_iff.mpr fun ψ hψ ↦ ?_⟩
    simp only [Set.mem_iUnion, Set.mem_range] at hψ
    obtain ⟨φs, hφs, i, rfl⟩ := hψ
    exact SentenceInf.realize_iInf.mp (hM.realize_of_mem (hS φs hφs)) i

private theorem step_all_model {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} {M : Type w} [L[[C]].Structure M] (hμ : μ.IsRegular)
    {σ : L[[C]].TheoryInf ι} (hinf : ∀ φ ∈ σ, IsInfFormula κ φ) (hcard : HasCardinalLT σ μ)
    (hM : σ.Model M) {S : Set (L[[C]].BoundedFormulaInf ι Empty 1)}
    (hS : ∀ φ ∈ S, φ.all ∈ σ) {D : Set C} (hD : HasCardinalLT D μ) :
    (∀ ψ ∈ σ ∪ {ψ | ∃ φ ∈ S, ∃ c ∈ D, ψ = φ.inst (L.con c).term}, IsInfFormula κ ψ) ∧
      HasCardinalLT (σ ∪ {ψ | ∃ φ ∈ S, ∃ c ∈ D, ψ = φ.inst (L.con c).term} :
        Set (L[[C]].SentenceInf ι)) μ ∧
      (σ ∪ {ψ | ∃ φ ∈ S, ∃ c ∈ D, ψ = φ.inst (L.con c).term}).Model M := by
  refine ⟨?_, hasCardinalLT_union hμ.aleph0_le hcard (card_image_all_lt hμ hcard hS hD), ?_⟩
  · rintro ψ (hψ | ⟨φ, hφ, _, _, rfl⟩)
    · exact hinf ψ hψ
    · exact (isInfFormula_all_iff.mp (hinf φ.all (hS φ hφ))).inst _
  · rw [TheoryInf.model_union_iff]
    refine ⟨hM, TheoryInf.model_iff.mpr fun ψ ⟨φ, hφ, _, _, hψ⟩ ↦ ?_⟩
    subst hψ; exact SentenceInf.realize_inst_of_realize_all (hM.realize_of_mem (hS φ hφ)) _

private theorem step_iSup_model {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} {M : Type w} [L[[C]].Structure M] (hμ : μ.IsRegular)
    {σ : L[[C]].TheoryInf ι} (hinf : ∀ φ ∈ σ, IsInfFormula κ φ) (hcard : HasCardinalLT σ μ)
    (hM : σ.Model M) {S : Set (ι → L[[C]].SentenceInf ι)}
    (hS : ∀ φs ∈ S, (BoundedFormulaInf.iSup φs : L[[C]].SentenceInf ι) ∈ σ) :
    ∃ χ : (ι → L[[C]].SentenceInf ι) → L[[C]].SentenceInf ι,
      (∀ φs ∈ S, χ φs ∈ Set.range φs) ∧
      (∀ ψ ∈ σ ∪ χ '' S, IsInfFormula κ ψ) ∧
      HasCardinalLT (σ ∪ χ '' S : Set (L[[C]].SentenceInf ι)) μ ∧
      (σ ∪ χ '' S).Model M := by
  classical
  have hex : ∀ φs : S, ∃ i : ι, SentenceInf.Realize (φs.1 i) M := fun φs ↦
    SentenceInf.realize_iSup.mp (hM.realize_of_mem (hS φs.1 φs.2))
  let χ : (ι → L[[C]].SentenceInf ι) → L[[C]].SentenceInf ι := fun φs ↦
    if h : φs ∈ S then φs (Classical.choose (hex ⟨φs, h⟩)) else .falsum
  have hS_lt : HasCardinalLT S μ := hcard.of_injective
    (fun x ↦ ⟨BoundedFormulaInf.iSup x.1, hS x.1 x.2⟩)
    fun _ _ h ↦ Subtype.ext (iSup_injective (congrArg Subtype.val h))
  refine ⟨χ, fun φs hφs ↦ ?_, ?_,
    hasCardinalLT_union hμ.aleph0_le hcard (hasCardinalLT_image hS_lt χ), ?_⟩
  · dsimp [χ]; simp only [hφs, dite_true]; exact ⟨_, rfl⟩
  · rintro ψ (hψ | ⟨φs, hφs, rfl⟩)
    · exact hinf ψ hψ
    · dsimp [χ]; simp only [hφs, dite_true]
      exact (isInfFormula_iSup_iff.mp (hinf _ (hS φs hφs))).1 _
  · rw [TheoryInf.model_union_iff]
    refine ⟨hM, TheoryInf.model_iff.mpr fun ψ ⟨φs, hφs, hψ⟩ ↦ ?_⟩
    subst hψ; dsimp [χ]; simp only [hφs, dite_true]
    exact Classical.choose_spec (hex ⟨φs, hφs⟩)

private theorem step_eq_symm_model {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} {M : Type w} [L[[C]].Structure M] (hμ : μ.IsRegular)
    {σ : L[[C]].TheoryInf ι} (hinf : ∀ φ ∈ σ, IsInfFormula κ φ) (hcard : HasCardinalLT σ μ)
    (hM : σ.Model M) {S : Set (C × C)}
    (hS : ∀ p ∈ S,
      (BoundedFormulaInf.equal (L.con p.1).term (L.con p.2).term : L[[C]].SentenceInf ι) ∈ σ) :
    (∀ ψ ∈ σ ∪ {ψ | ∃ p ∈ S, ψ = BoundedFormulaInf.equal (L.con p.2).term (L.con p.1).term},
        IsInfFormula κ ψ) ∧
      HasCardinalLT (σ ∪ {ψ | ∃ p ∈ S,
        ψ = (BoundedFormulaInf.equal (L.con p.2).term (L.con p.1).term : L[[C]].SentenceInf ι)} :
        Set (L[[C]].SentenceInf ι)) μ ∧
      (σ ∪ {ψ | ∃ p ∈ S,
        ψ = BoundedFormulaInf.equal (L.con p.2).term (L.con p.1).term}).Model M := by
  have hS_lt : HasCardinalLT S μ := hcard.of_injective (fun x ↦ ⟨_, hS x.1 x.2⟩)
    fun _ _ h ↦ Subtype.ext (equal_con_injective (congrArg Subtype.val h))
  have himg_lt : HasCardinalLT {ψ | ∃ p ∈ S, ψ =
      (BoundedFormulaInf.equal (L.con p.2).term (L.con p.1).term : L[[C]].SentenceInf ι)} μ :=
    hS_lt.of_surjective
      (fun x ↦ ⟨BoundedFormulaInf.equal (L.con x.1.2).term (L.con x.1.1).term, x.1, x.2, rfl⟩)
      (by rintro ⟨_, p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩)
  refine ⟨?_, hasCardinalLT_union hμ.aleph0_le hcard himg_lt, ?_⟩
  · rintro ψ (hψ | ⟨_, _, rfl⟩); exacts [hinf ψ hψ, isInfFormula_equal _ _]
  · rw [TheoryInf.model_union_iff]
    refine ⟨hM, TheoryInf.model_iff.mpr fun ψ ⟨p, hp, hψ⟩ ↦ ?_⟩
    subst hψ; have heq := hM.realize_of_mem (hS p hp)
    simp only [SentenceInf.realize_def, FormulaInf.realize_def, realize_equal] at heq ⊢
    exact heq.symm

private theorem step_eq_subst_model {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} {M : Type w} [L[[C]].Structure M] (hμ : μ.IsRegular)
    {σ : L[[C]].TheoryInf ι} (hinf : ∀ φ ∈ σ, IsInfFormula κ φ) (hcard : HasCardinalLT σ μ)
    (hM : σ.Model M)
    {S : Set (L[[C]].BoundedFormulaInf ι Empty 1 × C × L[[C]].Term (Empty ⊕ Fin 0))}
    (hS_card : HasCardinalLT S μ)
    (hS : ∀ t ∈ S, IsInfFormula κ t.1 ∧ t.1.inst t.2.2 ∈ σ ∧
      (BoundedFormulaInf.equal (L.con t.2.1).term t.2.2 : L[[C]].SentenceInf ι) ∈ σ) :
    (∀ ψ ∈ σ ∪ {ψ | ∃ t ∈ S, ψ = t.1.inst (L.con t.2.1).term}, IsInfFormula κ ψ) ∧
      HasCardinalLT (σ ∪ {ψ | ∃ t ∈ S, ψ = t.1.inst (L.con t.2.1).term} :
        Set (L[[C]].SentenceInf ι)) μ ∧
      (σ ∪ {ψ | ∃ t ∈ S, ψ = t.1.inst (L.con t.2.1).term}).Model M := by
  have himg_lt : HasCardinalLT {ψ | ∃ t ∈ S, ψ = t.1.inst (L.con t.2.1).term} μ :=
    hS_card.of_surjective (fun x ↦ ⟨x.1.1.inst (L.con x.1.2.1).term, x.1, x.2, rfl⟩)
      (by rintro ⟨_, t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩)
  refine ⟨?_, hasCardinalLT_union hμ.aleph0_le hcard himg_lt, ?_⟩
  · rintro ψ (hψ | ⟨t, ht, rfl⟩); exacts [hinf ψ hψ, (hS t ht).1.inst _]
  · rw [TheoryInf.model_union_iff]
    refine ⟨hM, TheoryInf.model_iff.mpr fun ψ ⟨t, ht, hψ⟩ ↦ ?_⟩
    subst hψ; have heq := hM.realize_of_mem (hS t ht).2.2
    simp only [SentenceInf.realize_def, FormulaInf.realize_def, realize_equal] at heq
    have heq' : SentenceInf.Realize
        (BoundedFormulaInf.equal t.2.2 (L.con t.2.1).term : L[[C]].SentenceInf ι) M := by
      simp only [SentenceInf.realize_def, FormulaInf.realize_def, realize_equal]; exact heq.symm
    exact SentenceInf.realize_inst_of_realize_equal heq' (hM.realize_of_mem (hS t ht).2.1)

private theorem exists_inj_to_compl {C : Type uC} {μ : Cardinal.{uμ}} {T : Type u'}
    (hμ : μ.IsRegular) (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C)
    {A : Set C} (hA : HasCardinalLT A μ) (hT : HasCardinalLT T μ) :
    Nonempty (T ↪ (Aᶜ : Set C)) := by
  have hnot : ¬ Cardinal.lift.{u', uC} #(Aᶜ : Set C) < Cardinal.lift.{uC, u'} #T := by
    intro hlt
    have hlt1 : Cardinal.lift.{uμ, max u' uC} (Cardinal.lift.{u', uC} #(Aᶜ : Set C)) <
        Cardinal.lift.{uμ, max u' uC} (Cardinal.lift.{uC, u'} #T) := Cardinal.lift_lt.mpr hlt
    have hT' : Cardinal.lift.{uC, max uμ u'} (Cardinal.lift.{uμ, u'} #T) <
        Cardinal.lift.{uC, max uμ u'} (Cardinal.lift.{u', uμ} μ) := Cardinal.lift_lt.mpr hT
    have hAc_lt : Cardinal.lift.{max uμ u', uC} #(Aᶜ : Set C) <
        Cardinal.lift.{max u' uC, uμ} μ := by
      simp only [Cardinal.lift_lift] at hlt1 hT'; exact hlt1.trans hT'
    have hA' : Cardinal.lift.{max uμ u', uC} #A < Cardinal.lift.{max u' uC, uμ} μ := by
      have h1 : Cardinal.lift.{u', max uμ uC} (Cardinal.lift.{uμ, uC} #A) <
          Cardinal.lift.{u', max uμ uC} (Cardinal.lift.{uC, uμ} μ) := Cardinal.lift_lt.mpr hA
      simpa only [Cardinal.lift_lift] using h1
    have haleph : (ℵ₀ : Cardinal.{max u' uC uμ}) ≤ Cardinal.lift.{max u' uC, uμ} μ := by
      simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr hμ.aleph0_le
    have hcov : #C ≤ #A + #(Aᶜ : Set C) := by
      have huniv : (Set.univ : Set C) ⊆ A ∪ Aᶜ := fun _ _ ↦ em _
      exact Cardinal.mk_univ.symm.le.trans
        ((Cardinal.mk_le_mk_of_subset huniv).trans (Cardinal.mk_union_le A Aᶜ))
    have hcov' : Cardinal.lift.{max u' uμ, uC} #C ≤
        Cardinal.lift.{max uμ u', uC} #A + Cardinal.lift.{max uμ u', uC} #(Aᶜ : Set C) := by
      simpa only [Cardinal.lift_add, Cardinal.lift_lift] using
        Cardinal.lift_le.{max u' uμ, uC}.mpr hcov
    have hC' : Cardinal.lift.{max u' uC, uμ} μ ≤ Cardinal.lift.{max u' uμ, uC} #C := by
      have h1 : Cardinal.lift.{u', max uC uμ} (Cardinal.lift.{uC, uμ} μ) ≤
          Cardinal.lift.{u', max uC uμ} (Cardinal.lift.{uμ, uC} #C) := Cardinal.lift_le.mpr hC
      simpa only [Cardinal.lift_lift] using h1
    exact not_lt.mpr (hC'.trans hcov') (Cardinal.add_lt_of_lt haleph hA' hAc_lt)
  exact Cardinal.mk_ne_zero_iff.mp (mt Cardinal.mk_embedding_eq_zero_iff_lift_lt.mp hnot)

end Helpers

/-! ### Semantic and Satisfiability Consistency Properties -/

namespace InfConsistencyProperty

section OfModel

variable {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}} {C : Type uC}
  {μ : Cardinal.{uμ}}

/-- The `< μ`-sized $\mathcal{L}_{\kappa\omega}(L[[C]])$ theories realized in a nonempty
`L[[C]]`-structure `M` whose elements are all named by constants in `C` form a consistency
property. -/
def ofModel (M : Type w) [L[[C]].Structure M] [Nonempty M]
    (hM : Function.Surjective fun c : C ↦ (L.con c : M))
    (hμ : μ.IsRegular) (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ) :
    InfConsistencyProperty L ι κ C μ where
  sets := {σ | (∀ φ ∈ σ, IsInfFormula κ φ) ∧
    Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ ∧
    σ.Model M}
  isInf _ hs := hs.1
  card_lt _ hs := hs.2.1
  no_contradiction _ hs _ h := hs.2.2.not_notMem h
  not_mem _ hs _ hS := step_not_model hμ hs.1 hs.2.1 hs.2.2 hS
  iInf_mem _ hs _ hS := step_iInf_model hμ hκμ hs.1 hs.2.1 hs.2.2 hS
  all_mem _ hs _ hS _ hD := step_all_model hμ hs.1 hs.2.1 hs.2.2 hS hD
  iSup_mem _ hs _ hS := step_iSup_model hμ hs.1 hs.2.1 hs.2.2 hS
  ex_mem σ hs S hS := by
    classical
    obtain ⟨c₀, _⟩ := hM (Classical.arbitrary M)
    have hex : ∀ φ : S, ∃ c : C, SentenceInf.Realize (φ.1.inst (L.con c).term) M := by
      intro φ
      have hr := SentenceInf.realize_not.mp (hs.2.2.realize_of_mem (hS φ.1 φ.2))
      simp only [SentenceInf.realize_def, FormulaInf.realize_def, realize_all, not_forall,
        realize_not, not_not] at hr
      obtain ⟨m, hm⟩ := hr; obtain ⟨c, rfl⟩ := hM m; refine ⟨c, ?_⟩
      rw [SentenceInf.realize_def, realize_inst, Term.realize_constants]
      simpa only [Fin.snoc_zero] using hm
    let w : L[[C]].BoundedFormulaInf ι Empty 1 → C := fun φ ↦
      if h : φ ∈ S then Classical.choose (hex ⟨φ, h⟩) else c₀
    have hS_lt : HasCardinalLT S μ := HasCardinalLT.of_injective hs.2.1
      (fun x ↦ ⟨x.1.ex, hS x.1 x.2⟩)
      fun _ _ h ↦ Subtype.ext (ex_injective (congrArg Subtype.val h))
    have himg_lt : HasCardinalLT {ψ | ∃ φ ∈ S, ψ = φ.inst (L.con (w φ)).term} μ :=
      hS_lt.of_surjective (fun x ↦ ⟨x.1.inst (L.con (w x.1)).term, x.1, x.2, rfl⟩)
        (by rintro ⟨_, φ, hφ, rfl⟩; exact ⟨⟨φ, hφ⟩, rfl⟩)
    refine ⟨w, ?_, hasCardinalLT_union hμ.aleph0_le hs.2.1 himg_lt, ?_⟩
    · rintro ψ (hψ | ⟨φ, hφ, rfl⟩)
      · exact hs.1 ψ hψ
      · exact (isInfFormula_ex_iff.mp (hs.1 φ.ex (hS φ hφ))).inst _
    · rw [TheoryInf.model_union_iff]
      refine ⟨hs.2.2, TheoryInf.model_iff.mpr fun ψ ⟨φ, hφ, hψ⟩ ↦ ?_⟩
      subst hψ; dsimp [w]; simp only [hφ, dite_true]
      exact Classical.choose_spec (hex ⟨φ, hφ⟩)
  eq_symm _ hs _ hS := step_eq_symm_model hμ hs.1 hs.2.1 hs.2.2 hS
  eq_subst _ hs _ hS_card hS := step_eq_subst_model hμ hs.1 hs.2.1 hs.2.2 hS_card hS
  eq_name σ hs T hT := by
    classical
    obtain ⟨c₀, _⟩ := hM (Classical.arbitrary M)
    have hex : ∀ t : T, ∃ c : C, SentenceInf.Realize
        (BoundedFormulaInf.equal (L.con c).term t.1 : L[[C]].SentenceInf ι) M := by
      intro t; obtain ⟨c, hc⟩ := hM (t.1.realize (Sum.elim Empty.elim default)); refine ⟨c, ?_⟩
      simp only [SentenceInf.realize_def, FormulaInf.realize_def, realize_equal,
        Term.realize_constants]; exact hc
    let w : L[[C]].Term (Empty ⊕ Fin 0) → C := fun t ↦
      if h : t ∈ T then Classical.choose (hex ⟨t, h⟩) else c₀
    have himg_lt : HasCardinalLT {ψ | ∃ t ∈ T, ψ =
        (BoundedFormulaInf.equal (L.con (w t)).term t : L[[C]].SentenceInf ι)} μ :=
      HasCardinalLT.of_surjective hT
        (fun x ↦ ⟨BoundedFormulaInf.equal (L.con (w x.1)).term x.1, x.1, x.2, rfl⟩)
        (by rintro ⟨_, t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩)
    refine ⟨w, ?_, hasCardinalLT_union hμ.aleph0_le hs.2.1 himg_lt, ?_⟩
    · rintro ψ (hψ | ⟨_, _, rfl⟩); exacts [hs.1 ψ hψ, isInfFormula_equal _ _]
    · rw [TheoryInf.model_union_iff]
      refine ⟨hs.2.2, TheoryInf.model_iff.mpr fun ψ ⟨t, ht, hψ⟩ ↦ ?_⟩
      subst hψ; dsimp [w]; simp only [ht, dite_true]
      exact Classical.choose_spec (hex ⟨t, ht⟩)

/-- Membership characterization for `ofModel`. -/
@[simp]
theorem mem_ofModel_iff (M : Type w) [L[[C]].Structure M] [Nonempty M]
    {hM : Function.Surjective fun c : C ↦ (L.con c : M)}
    {hμ : μ.IsRegular} {hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ}
    {σ : L[[C]].TheoryInf ι} :
    σ ∈ ofModel M hM hμ hκμ ↔
      (∀ φ ∈ σ, IsInfFormula κ φ) ∧
        Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ ∧
        σ.Model M :=
  Iff.rfl

/-- `ofModel` is downward subset-closed. -/
theorem isSubsetClosed_ofModel {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} (M : Type w) [L[[C]].Structure M] [Nonempty M]
    (hM : Function.Surjective fun c : C ↦ (L.con c : M))
    (hμ : μ.IsRegular) (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ) :
    IsTheorySubsetClosed (ofModel (L := L) (ι := ι) M hM hμ hκμ).sets := by
  rw [isTheorySubsetClosed_iff]; rintro σ τ hτ hσ
  rw [mem_sets, mem_ofModel_iff] at hσ ⊢
  exact ⟨fun φ hφ ↦ hσ.1 φ (hτ hφ),
    (Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset hτ)).trans_lt hσ.2.1, hσ.2.2.mono hτ⟩

/-- `ofModel` is `(κ, μ)`-small-saturated whenever `1 < κ`. -/
theorem isSmallSaturated_ofModel {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} (M : Type w) [L[[C]].Structure M] [Nonempty M]
    (hM : Function.Surjective fun c : C ↦ (L.con c : M))
    (hμ : μ.IsRegular) (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (hκ : (1 : Cardinal.{uκ}) < κ) :
    IsSmallSaturated κ μ (ofModel (L := L) (ι := ι) M hM hμ hκμ).sets := by
  rw [isSmallSaturated_iff]; intro σ hinf hcard hsub
  rw [mem_sets, mem_ofModel_iff]
  refine ⟨hinf, hcard, TheoryInf.model_iff.mpr fun φ hφ ↦ ?_⟩
  have hsingle : ({φ} : L[[C]].TheoryInf ι) ∈
      smallSubsetsSet (ofModel (L := L) (ι := ι) M hM hμ hκμ).sets κ := by
    refine hsub {φ} (Set.singleton_subset_iff.mpr hφ) ?_
    rw [Cardinal.mk_singleton, Cardinal.lift_one]
    simpa only [Cardinal.lift_one] using Cardinal.lift_lt.mpr hκ
  rw [mem_smallSubsetsSet_iff] at hsingle
  obtain ⟨τ, hτ, hsubτ, _⟩ := hsingle
  rw [mem_sets, mem_ofModel_iff] at hτ
  exact hτ.2.2.realize_of_mem (hsubτ (Set.mem_singleton φ))

end OfModel

section OfSatisfiable

variable {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}} {C : Type uC}
  {μ : Cardinal.{uμ}}

private theorem card_constantSupport_union_lt (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    {σ : L[[C]].TheoryInf ι} (hinf : ∀ φ ∈ σ, IsInfFormula κ φ) (hcard : HasCardinalLT σ μ) :
    HasCardinalLT (⋃ φ ∈ σ, φ.constantSupport : Set C) μ :=
  hasCardinalLT_biUnion hμ hcard (fun φ ↦ φ.constantSupport)
    fun φ hφ ↦ card_constantSupport_lt hμ hκμ (hinf φ hφ)

private theorem realize_sentence_withConstants_congr {M : Type w} [S_L : L.Structure M]
    {e e' : C → M} (φ : L[[C]].SentenceInf ι) (h : Set.EqOn e e' φ.constantSupport) :
    @SentenceInf.Realize L[[C]] ι φ M
        (@withConstantsStructure L M S_L C (constantsOn.structure e)) ↔
      @SentenceInf.Realize L[[C]] ι φ M
        (@withConstantsStructure L M S_L C (constantsOn.structure e')) := by
  let S₁ : L[[C]].Structure M := @withConstantsStructure L M S_L C (constantsOn.structure e)
  let S₂ : L[[C]].Structure M := @withConstantsStructure L M S_L C (constantsOn.structure e')
  rw [@SentenceInf.realize_def L[[C]] ι φ M S₁, @SentenceInf.realize_def L[[C]] ι φ M S₂,
    @FormulaInf.realize_def L[[C]] ι Empty M S₁ φ Empty.elim,
    @FormulaInf.realize_def L[[C]] ι Empty M S₂ φ Empty.elim]
  exact BoundedFormulaInf.realize_congr_of_eqOn_constantSupport φ h Empty.elim default

private theorem nonempty_of_lift_le (hμ : μ.IsRegular)
    (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C) : Nonempty C := by
  have h0 : Cardinal.lift.{uC, uμ} 0 < Cardinal.lift.{uC, uμ} μ := Cardinal.lift_lt.mpr hμ.pos
  have hpos : Cardinal.lift.{uμ, uC} 0 < Cardinal.lift.{uμ, uC} #C := by
    rw [Cardinal.lift_zero] at h0 ⊢; exact h0.trans_le hC
  exact Cardinal.mk_ne_zero_iff.mp (ne_of_gt (Cardinal.lift_lt.mp hpos))

private theorem ofSatisfiable_setup {I : Type u'} {M : Type w} [S_L : L.Structure M]
    {σ : L[[C]].TheoryInf ι} {A : Set C} (f : I ↪ (Aᶜ : Set C)) (e : C → M)
    (hsub : (⋃ φ ∈ σ, φ.constantSupport) ⊆ A)
    (hS_e : @TheoryInf.Model L[[C]] ι σ M
      (@withConstantsStructure L M S_L C (constantsOn.structure e)))
    (val : I → M) :
    ∃ e' : C → M, Set.EqOn e e' A ∧ (∀ p : I, e' (f p).1 = val p) ∧
      @TheoryInf.Model L[[C]] ι σ M
        (@withConstantsStructure L M S_L C (constantsOn.structure e')) := by
  classical
  let e' : C → M := fun c ↦ if hc : ∃ p : I, (f p).1 = c then val (Classical.choose hc) else e c
  have he'On : Set.EqOn e e' A := fun c hc ↦ by
    dsimp [e']; split_ifs with h
    · rw [← Classical.choose_spec h] at hc; exact False.elim ((f (Classical.choose h)).2 hc)
    · rfl
  have he'Val : ∀ p : I, e' (f p).1 = val p := fun p ↦ by
    have hc : ∃ q : I, (f q).1 = (f p).1 := ⟨p, rfl⟩
    dsimp [e']; simp only [hc, dite_true]
    exact congrArg val (f.injective (Subtype.ext (Classical.choose_spec hc)))
  refine ⟨e', he'On, he'Val, (@TheoryInf.model_iff L[[C]] ι σ M
    (@withConstantsStructure L M S_L C (constantsOn.structure e'))).mpr fun ψ hψ ↦ ?_⟩
  exact (realize_sentence_withConstants_congr ψ
    (he'On.mono ((Set.subset_biUnion_of_mem (u := fun χ ↦ χ.constantSupport) hψ).trans hsub))).mp
    (@TheoryInf.Model.realize_of_mem L[[C]] ι σ M
      (@withConstantsStructure L M S_L C (constantsOn.structure e)) hS_e ψ hψ)

private theorem ex_mem_ofSatisfiable (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C)
    {σ : L[[C]].TheoryInf ι} (hinf : ∀ φ ∈ σ, IsInfFormula κ φ) (hcard : HasCardinalLT σ μ)
    (hsat : σ.IsSatisfiableIn.{max u uC, v, uι, w})
    (S : Set (L[[C]].BoundedFormulaInf ι Empty 1)) (hS : ∀ φ ∈ S, φ.ex ∈ σ) :
    ∃ w : L[[C]].BoundedFormulaInf ι Empty 1 → C,
      (∀ φ ∈ σ ∪ {ψ | ∃ φ ∈ S, ψ = φ.inst (L.con (w φ)).term}, IsInfFormula κ φ) ∧
      HasCardinalLT (σ ∪ {ψ | ∃ φ ∈ S, ψ = φ.inst (L.con (w φ)).term} :
        Set (L[[C]].SentenceInf ι)) μ ∧
      (σ ∪ {ψ | ∃ φ ∈ S, ψ = φ.inst (L.con (w φ)).term}).IsSatisfiableIn.{
        max u uC, v, uι, w} := by
  classical
  have hS_lt : HasCardinalLT S μ := hcard.of_injective (fun x ↦ ⟨x.1.ex, hS x.1 x.2⟩)
    fun _ _ h ↦ Subtype.ext (ex_injective (congrArg Subtype.val h))
  obtain ⟨f⟩ := exists_inj_to_compl hμ hC (card_constantSupport_union_lt hμ hκμ hinf hcard) hS_lt
  have hneC : Nonempty C := nonempty_of_lift_le hμ hC
  let w : L[[C]].BoundedFormulaInf ι Empty 1 → C := fun φ ↦
    if h : φ ∈ S then (f ⟨φ, h⟩).1 else Classical.arbitrary C
  have himg_lt : HasCardinalLT {ψ | ∃ φ ∈ S, ψ = φ.inst (L.con (w φ)).term} μ :=
    hS_lt.of_surjective (fun x ↦ ⟨x.1.inst (L.con (w x.1)).term, x.1, x.2, rfl⟩)
      (by rintro ⟨_, φ, hφ, rfl⟩; exact ⟨⟨φ, hφ⟩, rfl⟩)
  refine ⟨w, ?_, hasCardinalLT_union hμ.aleph0_le hcard himg_lt, ?_⟩
  · rintro ψ (hψ | ⟨φ, hφ, rfl⟩)
    · exact hinf ψ hψ
    · exact (isInfFormula_ex_iff.mp (hinf φ.ex (hS φ hφ))).inst _
  · obtain ⟨M, S_M, hneM, hM⟩ := (TheoryInf.isSatisfiableIn_iff).mp hsat
    let S_L : L.Structure M := (L.lhomWithConstants C).reduct M
    let e : C → M := fun c ↦ @Structure.funMap L[[C]] M S_M 0 (L.con c) Fin.elim0
    let S_e : L[[C]].Structure M := @withConstantsStructure L M S_L C (constantsOn.structure e)
    have hM_e : @TheoryInf.Model L[[C]] ι σ M S_e :=
      (congrArg (fun inst ↦ @TheoryInf.Model L[[C]] ι σ M inst)
        (@withConstantsStructure_reduct_eq L C M S_M).symm).mp hM
    have hex : ∀ p : S, ∃ m : M,
        @BoundedFormulaInf.Realize L[[C]] ι Empty M S_e 1 p.1 Empty.elim (fun _ ↦ m) := by
      intro p
      have hr := @TheoryInf.Model.realize_of_mem L[[C]] ι σ M S_e hM_e p.1.ex (hS p.1 p.2)
      rw [@SentenceInf.realize_def L[[C]] ι _ M S_e,
        @FormulaInf.realize_def L[[C]] ι Empty M S_e _ Empty.elim,
        @realize_ex L[[C]] ι Empty 0 M S_e] at hr
      obtain ⟨m, hm⟩ := hr; exact ⟨m, by simpa only [Fin.snoc_zero] using hm⟩
    let witness : S → M := fun p ↦ Classical.choose (hex p)
    obtain ⟨e', he'On, he'Val, hM'⟩ :=
      ofSatisfiable_setup (S_L := S_L) f e subset_rfl hM_e witness
    let S_M' : L[[C]].Structure M := @withConstantsStructure L M S_L C (constantsOn.structure e')
    refine (TheoryInf.isSatisfiableIn_iff).mpr ⟨M, S_M', hneM, ?_⟩
    rw [@TheoryInf.model_union_iff L[[C]] ι σ _ M S_M']
    refine ⟨hM', (@TheoryInf.model_iff L[[C]] ι _ M S_M').mpr fun ψ ⟨φ, hφ, hψ⟩ ↦ ?_⟩
    subst hψ
    have hφ_sub : φ.constantSupport ⊆ ⋃ χ ∈ σ, χ.constantSupport := by
      rw [← constantSupport_ex φ]
      exact Set.subset_biUnion_of_mem (u := fun χ ↦ χ.constantSupport) (hS φ hφ)
    have hw : e' (w φ) = witness ⟨φ, hφ⟩ := by
      dsimp [w]; simp only [hφ, dite_true]; exact he'Val ⟨φ, hφ⟩
    have hm := Classical.choose_spec (hex ⟨φ, hφ⟩)
    rw [BoundedFormulaInf.realize_congr_of_eqOn_constantSupport φ (he'On.mono hφ_sub)] at hm
    rw [@SentenceInf.realize_def L[[C]] ι _ M S_M', @realize_inst L[[C]] ι Empty M S_M']
    have hval : @Term.realize L[[C]] M S_M' (Empty ⊕ Fin 0) (Sum.elim Empty.elim default)
        (L.con (w φ)).term = witness ⟨φ, hφ⟩ := hw
    simpa only [hval] using hm

private theorem eq_name_ofSatisfiable (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C)
    {σ : L[[C]].TheoryInf ι} (hinf : ∀ φ ∈ σ, IsInfFormula κ φ) (hcard : HasCardinalLT σ μ)
    (hsat : σ.IsSatisfiableIn.{max u uC, v, uι, w})
    (T : Set (L[[C]].Term (Empty ⊕ Fin 0))) (hT : HasCardinalLT T μ) :
    ∃ w : L[[C]].Term (Empty ⊕ Fin 0) → C,
      (∀ φ ∈ σ ∪ {ψ | ∃ t ∈ T, ψ = (BoundedFormulaInf.equal (L.con (w t)).term t :
          L[[C]].SentenceInf ι)}, IsInfFormula κ φ) ∧
      HasCardinalLT (σ ∪ {ψ | ∃ t ∈ T, ψ = (BoundedFormulaInf.equal (L.con (w t)).term t :
          L[[C]].SentenceInf ι)} : Set (L[[C]].SentenceInf ι)) μ ∧
      (σ ∪ {ψ | ∃ t ∈ T, ψ = (BoundedFormulaInf.equal (L.con (w t)).term t :
          L[[C]].SentenceInf ι)}).IsSatisfiableIn.{max u uC, v, uι, w} := by
  classical
  let CT : Set C := ⋃ t ∈ T, t.constantSupport
  have hCT : HasCardinalLT CT μ := hasCardinalLT_biUnion hμ hT (fun t ↦ t.constantSupport)
    fun t _ ↦ by have : Finite t.constantSupport := t.finite_constantSupport.to_subtype
                 exact hasCardinalLT_of_finite _ μ hμ.aleph0_le
  obtain ⟨f⟩ := exists_inj_to_compl hμ hC
    (hasCardinalLT_union hμ.aleph0_le (card_constantSupport_union_lt hμ hκμ hinf hcard) hCT) hT
  have hneC : Nonempty C := nonempty_of_lift_le hμ hC
  let w : L[[C]].Term (Empty ⊕ Fin 0) → C := fun t ↦
    if h : t ∈ T then (f ⟨t, h⟩).1 else Classical.arbitrary C
  have himg_lt : HasCardinalLT {ψ | ∃ t ∈ T,
      ψ = (BoundedFormulaInf.equal (L.con (w t)).term t : L[[C]].SentenceInf ι)} μ :=
    hT.of_surjective (fun x ↦ ⟨BoundedFormulaInf.equal (L.con (w x.1)).term x.1, x.1, x.2, rfl⟩)
      (by rintro ⟨_, t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩)
  refine ⟨w, ?_, hasCardinalLT_union hμ.aleph0_le hcard himg_lt, ?_⟩
  · rintro ψ (hψ | ⟨_, _, rfl⟩); exacts [hinf ψ hψ, isInfFormula_equal _ _]
  · obtain ⟨M, S_M, hneM, hM⟩ := (TheoryInf.isSatisfiableIn_iff).mp hsat
    let S_L : L.Structure M := (L.lhomWithConstants C).reduct M
    let e : C → M := fun c ↦ @Structure.funMap L[[C]] M S_M 0 (L.con c) Fin.elim0
    let S_e : L[[C]].Structure M := @withConstantsStructure L M S_L C (constantsOn.structure e)
    have hM_e : @TheoryInf.Model L[[C]] ι σ M S_e :=
      (congrArg (fun inst ↦ @TheoryInf.Model L[[C]] ι σ M inst)
        (@withConstantsStructure_reduct_eq L C M S_M).symm).mp hM
    let val : T → M := fun p ↦ @Term.realize L[[C]] M S_e
      (Empty ⊕ Fin 0) (Sum.elim Empty.elim default) p.1
    obtain ⟨e', he'On, he'Val, hM'⟩ :=
      ofSatisfiable_setup (S_L := S_L) f e Set.subset_union_left hM_e val
    let S_M' : L[[C]].Structure M := @withConstantsStructure L M S_L C (constantsOn.structure e')
    refine (TheoryInf.isSatisfiableIn_iff).mpr ⟨M, S_M', hneM, ?_⟩
    rw [@TheoryInf.model_union_iff L[[C]] ι σ _ M S_M']
    refine ⟨hM', (@TheoryInf.model_iff L[[C]] ι _ M S_M').mpr fun ψ ⟨t, ht, hψ⟩ ↦ ?_⟩
    subst hψ
    have ht_sub : t.constantSupport ⊆ (⋃ φ ∈ σ, φ.constantSupport) ∪ CT :=
      (Set.subset_biUnion_of_mem (u := fun u ↦ u.constantSupport) ht).trans Set.subset_union_right
    have hw : e' (w t) = val ⟨t, ht⟩ := by
      dsimp [w]; simp only [ht, dite_true]; exact he'Val ⟨t, ht⟩
    rw [@SentenceInf.realize_def L[[C]] ι _ M S_M',
      @FormulaInf.realize_def L[[C]] ι Empty M S_M' _ Empty.elim,
      @realize_equal L[[C]] ι Empty 0 M S_M']
    have hlhs : @Term.realize L[[C]] M S_M' (Empty ⊕ Fin 0) (Sum.elim Empty.elim default)
        (L.con (w t)).term = val ⟨t, ht⟩ := hw
    have hrhs : @Term.realize L[[C]] M S_M' (Empty ⊕ Fin 0) (Sum.elim Empty.elim default) t =
        val ⟨t, ht⟩ :=
      (Term.realize_congr_of_eqOn_constantSupport t (he'On.mono ht_sub) _).symm
    rw [hlhs, hrhs]

private theorem lift_sat_step {σ' : L[[C]].TheoryInf ι} {M : Type w} {S_M : L[[C]].Structure M}
    (hneM : Nonempty M) (hstep : (∀ ψ ∈ σ', IsInfFormula κ ψ) ∧ HasCardinalLT σ' μ ∧
      @TheoryInf.Model L[[C]] ι σ' M S_M) :
    (∀ ψ ∈ σ', IsInfFormula κ ψ) ∧
      Cardinal.lift.{uμ, max u uC v uι} #σ' < Cardinal.lift.{max u uC v uι, uμ} μ ∧
      σ'.IsSatisfiableIn.{max u uC, v, uι, w} :=
  ⟨hstep.1, hstep.2.1, (TheoryInf.isSatisfiableIn_iff).mpr ⟨M, S_M, hneM, hstep.2.2⟩⟩

/-- All `< μ`-sized $\mathcal{L}_{\kappa\omega}(L[[C]])$ theories satisfiable in `Type w` form a
consistency property, provided `μ` is regular, `κ ≤ μ`, and `μ ≤ #C`. -/
def ofSatisfiable (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C) :
    InfConsistencyProperty L ι κ C μ where
  sets := {σ | (∀ φ ∈ σ, IsInfFormula κ φ) ∧
    Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ ∧
    σ.IsSatisfiableIn.{max u uC, v, uι, w}}
  isInf _ hs := hs.1
  card_lt _ hs := hs.2.1
  no_contradiction _ hs _ h := by
    obtain ⟨_, _, _, hM⟩ := (TheoryInf.isSatisfiableIn_iff).mp hs.2.2; exact hM.not_notMem h
  not_mem _ hs _ hS := by
    obtain ⟨_, _, hneM, hM⟩ := (TheoryInf.isSatisfiableIn_iff).mp hs.2.2
    exact lift_sat_step hneM (step_not_model hμ hs.1 hs.2.1 hM hS)
  iInf_mem _ hs _ hS := by
    obtain ⟨_, _, hneM, hM⟩ := (TheoryInf.isSatisfiableIn_iff).mp hs.2.2
    exact lift_sat_step hneM (step_iInf_model hμ hκμ hs.1 hs.2.1 hM hS)
  all_mem _ hs _ hS _ hD := by
    obtain ⟨_, _, hneM, hM⟩ := (TheoryInf.isSatisfiableIn_iff).mp hs.2.2
    exact lift_sat_step hneM (step_all_model hμ hs.1 hs.2.1 hM hS hD)
  iSup_mem _ hs _ hS := by
    obtain ⟨_, _, hneM, hM⟩ := (TheoryInf.isSatisfiableIn_iff).mp hs.2.2
    obtain ⟨χ, hχ, hstep⟩ := step_iSup_model hμ hs.1 hs.2.1 hM hS
    exact ⟨χ, hχ, lift_sat_step hneM hstep⟩
  ex_mem _ hs S hS := ex_mem_ofSatisfiable hμ hκμ hC hs.1 hs.2.1 hs.2.2 S hS
  eq_symm _ hs _ hS := by
    obtain ⟨_, _, hneM, hM⟩ := (TheoryInf.isSatisfiableIn_iff).mp hs.2.2
    exact lift_sat_step hneM (step_eq_symm_model hμ hs.1 hs.2.1 hM hS)
  eq_subst _ hs _ hS_card hS := by
    obtain ⟨_, _, hneM, hM⟩ := (TheoryInf.isSatisfiableIn_iff).mp hs.2.2
    exact lift_sat_step hneM (step_eq_subst_model hμ hs.1 hs.2.1 hM hS_card hS)
  eq_name _ hs T hT := eq_name_ofSatisfiable hμ hκμ hC hs.1 hs.2.1 hs.2.2 T hT

/-- Membership characterization for `ofSatisfiable`. -/
@[simp]
theorem mem_ofSatisfiable_iff {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} {hμ : μ.IsRegular}
    {hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ}
    {hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C}
    {σ : L[[C]].TheoryInf ι} :
    σ ∈ ofSatisfiable.{u, v, uι, uκ, uC, uμ, w} (L := L) (ι := ι) hμ hκμ hC ↔
      (∀ φ ∈ σ, IsInfFormula κ φ) ∧
        Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ ∧
        σ.IsSatisfiableIn.{max u uC, v, uι, w} := Iff.rfl

/-- `ofSatisfiable` is downward subset-closed. -/
theorem isSubsetClosed_ofSatisfiable {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C) :
    IsTheorySubsetClosed
      (ofSatisfiable.{u, v, uι, uκ, uC, uμ, w} (L := L) (ι := ι) hμ hκμ hC).sets := by
  rw [isTheorySubsetClosed_iff]; rintro σ τ hτ hσ
  rw [mem_sets, mem_ofSatisfiable_iff] at hσ ⊢
  exact ⟨fun φ hφ ↦ hσ.1 φ (hτ hφ),
    (Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset hτ)).trans_lt hσ.2.1, hσ.2.2.mono hτ⟩

/-- `ofSatisfiable` is constant-permutation invariant. -/
theorem isConstPermInvariant_ofSatisfiable {L : Language.{u, v}} {ι : Type uι}
    {κ : Cardinal.{uκ}} {C : Type uC} {μ : Cardinal.{uμ}} (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C) :
    IsConstPermInvariant
      (ofSatisfiable.{u, v, uι, uκ, uC, uμ, w} (L := L) (ι := ι) hμ hκμ hC).sets := by
  rw [isConstPermInvariant_iff]; intro π σ hσ
  rw [mem_sets, mem_ofSatisfiable_iff] at hσ ⊢
  refine ⟨fun ψ ⟨φ, hφ, hψ⟩ ↦ hψ ▸ (hσ.1 φ hφ).onBoundedFormulaInf _,
    (Cardinal.lift_le.mpr Cardinal.mk_image_le).trans_lt hσ.2.1,
    (isSatisfiableIn_image_withConstantsPerm_iff π σ).mpr hσ.2.2⟩

end OfSatisfiable

end InfConsistencyProperty

/-! ### Non-Degenerate Infinite Witnesses on `ℕ` -/

section Witnesses

private theorem finite_single_lt_aleph0 {α : Type u} (a : α) :
    Cardinal.lift.{0, u} #({a} : Set α) < Cardinal.lift.{u, 0} (ℵ₀ : Cardinal.{0}) := by
  rw [Cardinal.mk_singleton, Cardinal.lift_one]
  simpa only [Cardinal.lift_one, Cardinal.lift_aleph0] using
    Cardinal.lift_lt.{0, u}.mpr Cardinal.one_lt_aleph0

/-- Canonical `Language.empty[[ℕ]]`-structure on `ℕ` interpreting constants along `e : ℕ → ℕ`. -/
@[instance_reducible]
def natWithConstantsStructure (e : ℕ → ℕ) : Language.empty[[ℕ]].Structure ℕ :=
  @withConstantsStructure Language.empty ℕ Language.emptyStructure ℕ (constantsOn.structure e)

namespace InfConsistencyProperty

/-- Concrete infinite witness: the consistency property of `< ℵ₀`-sized
$\mathcal{L}_{\omega\omega}$ theories true in `ℕ` with constants interpreted as `ℕ`. -/
def natWitness :
    InfConsistencyProperty Language.empty ℕ (ℵ₀ : Cardinal.{0}) ℕ (ℵ₀ : Cardinal.{0}) :=
  @ofModel Language.empty ℕ (ℵ₀ : Cardinal.{0}) ℕ (ℵ₀ : Cardinal.{0}) ℕ
    (natWithConstantsStructure id) _ Function.surjective_id Cardinal.isRegular_aleph0 le_rfl

private theorem nat_zero_ne_one_model :
    @TheoryInf.Model Language.empty[[ℕ]] ℕ
      {(BoundedFormulaInf.equal (Language.empty.con 0).term
          (Language.empty.con 1).term :
          Language.empty[[ℕ]].SentenceInf ℕ).not}
      ℕ (natWithConstantsStructure id) := by
  rw [@TheoryInf.model_singleton_iff Language.empty[[ℕ]] ℕ ℕ (natWithConstantsStructure id),
    @SentenceInf.realize_not Language.empty[[ℕ]] ℕ ℕ (natWithConstantsStructure id),
    @SentenceInf.realize_def Language.empty[[ℕ]] ℕ _ ℕ (natWithConstantsStructure id),
    @FormulaInf.realize_def Language.empty[[ℕ]] ℕ Empty ℕ (natWithConstantsStructure id) _
      Empty.elim,
    @realize_equal Language.empty[[ℕ]] ℕ Empty 0 ℕ (natWithConstantsStructure id)]
  change (0 : ℕ) ≠ 1
  omega

/-- `natWitness` contains `{ (equal (L.con 0).term (L.con 1).term).not }`. -/
theorem mem_natWitness_zero_ne_one :
    ({(BoundedFormulaInf.equal (Language.empty.con 0).term
        (Language.empty.con 1).term :
        Language.empty[[ℕ]].SentenceInf ℕ).not} :
      Language.empty[[ℕ]].TheoryInf ℕ) ∈ natWitness := by
  rw [natWitness]
  refine (@mem_ofModel_iff Language.empty ℕ (ℵ₀ : Cardinal.{0}) ℕ (ℵ₀ : Cardinal.{0}) ℕ
    (natWithConstantsStructure id) _ Function.surjective_id Cardinal.isRegular_aleph0 le_rfl _).mpr
    ⟨fun φ hφ ↦ by rw [Set.mem_singleton_iff.mp hφ]; exact (isInfFormula_equal _ _).not,
     finite_single_lt_aleph0 _, nat_zero_ne_one_model⟩

/-- Concrete infinite witness for `ofSatisfiable` at `κ = ℵ₀`, `μ = ℵ₀` over `Language.empty`,
`ι = ℕ`, `C = ℕ`. -/
def natSatisfiableWitness :
    InfConsistencyProperty Language.empty ℕ (ℵ₀ : Cardinal.{0}) ℕ (ℵ₀ : Cardinal.{0}) :=
  ofSatisfiable.{0, 0, 0, 0, 0, 0, 0} Cardinal.isRegular_aleph0 le_rfl (by simp)

/-- `natSatisfiableWitness` contains `{ (equal (L.con 0).term (L.con 1).term).not }`. -/
theorem mem_natSatisfiableWitness_zero_ne_one :
    ({(BoundedFormulaInf.equal (Language.empty.con 0).term
        (Language.empty.con 1).term :
        Language.empty[[ℕ]].SentenceInf ℕ).not} :
      Language.empty[[ℕ]].TheoryInf ℕ) ∈ natSatisfiableWitness := by
  rw [natSatisfiableWitness, mem_ofSatisfiable_iff]
  exact ⟨fun φ hφ ↦ by rw [Set.mem_singleton_iff.mp hφ]; exact (isInfFormula_equal _ _).not,
    finite_single_lt_aleph0 _,
    (TheoryInf.isSatisfiableIn_iff).mpr
      ⟨ℕ, natWithConstantsStructure id, inferInstance, nat_zero_ne_one_model⟩⟩

end InfConsistencyProperty

end Witnesses

end Papers.arxiv_2609_26509
