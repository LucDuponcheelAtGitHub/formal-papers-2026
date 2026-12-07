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
# Stagewise Henkin Chain and Limit Theory for the Model Existence Theorem

Formalizes the inductive $\omega$-chain $(\sigma_n, D_n)$ and limit theory
$\sigma^+ = \bigcup_{n < \omega} \sigma_n$ from the proof of Theorem 1 (Model Existence Theorem) in
Section 2 of `arXiv:2609.26509v2`, together with all Henkin closure properties of $\sigma^+$ and the
constant equivalence setoid `constSetoid` on $C_\infty = \bigcup_{n < \omega} D_n$.

## Main declarations

- `Papers.«arxiv-2609.26509».atomicTemplates`, `finite_atomicTemplates`,
  `isInfFormula_of_mem_atomicTemplates`
- `Papers.«arxiv-2609.26509».chain`, `chainTheory`, `chainSupport`, `limitTheory`, `limitSupport`
- `Papers.«arxiv-2609.26509».subset_limitTheory`, `limitTheory_card_lt`,
  `limitTheory_no_contradiction`, `limitTheory_not`, `limitTheory_iInf`, `limitTheory_all`,
  `limitTheory_iSup`, `limitTheory_ex`, `limitTheory_eq_symm`, `limitTheory_eq_subst_single`,
  `limitTheory_eq_name_term`, `limitTheory_eq_refl`, `limitTheory_eq_trans`
- `Papers.«arxiv-2609.26509».constSetoid`, `quotient_constSetoid_eq_iff`

## Source correspondence

- Compiled source: `main_1_.tex` (`arXiv:2609.26509v2`)
- Section 2, proof of Theorem 1 (Model Existence Theorem, lines 242–269): `chain`, `limitTheory`,
  `limitTheory_card_lt`, `constSetoid`, and closure lemmas for `(c1)`–`(c9)`.
- See `README.md#formalization-notes` for formalization notes on regularity, `κ ≤ μ`, countable
  unions at `μ = ℵ₀`, and `C_∞` reflexivity.
-/

public section

universe u v uι uκ uC uμ

namespace Papers.arxiv_2609_26509

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaInf Cardinal

/-! ### Private Cardinality and Injectivity Helpers -/

section Helpers

private theorem hasCardinalLT_biUnion {α : Type*} {β : Type*} {μ : Cardinal.{uμ}}
    (hμ : μ.IsRegular) {A : Set α} (hA : HasCardinalLT A μ) (F : α → Set β)
    (hF : ∀ a ∈ A, HasCardinalLT (F a) μ) : HasCardinalLT (⋃ a ∈ A, F a : Set β) μ := by
  have : Fact μ.IsRegular := ⟨hμ⟩
  refine (hasCardinalLT_iUnion (fun x : A ↦ F x.1) hA fun x ↦ hF x.1 x.2).of_surjective
    (fun ⟨y, hy⟩ ↦ ⟨y, by simpa only [Set.mem_iUnion, Subtype.exists] using hy⟩) ?_
  rintro ⟨y, hy⟩; simp only [Set.mem_iUnion] at hy
  obtain ⟨a, ha, hmem⟩ := hy; exact ⟨⟨y, Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hmem⟩⟩, rfl⟩

private theorem hasCardinalLT_insert {α : Type*} {μ : Cardinal.{uμ}} (hμ : μ.IsRegular)
    (a : α) {s : Set α} (hs : HasCardinalLT s μ) : HasCardinalLT (insert a s : Set α) μ := by
  rw [Set.insert_eq]
  exact hasCardinalLT_union hμ.aleph0_le (hasCardinalLT_of_finite _ μ hμ.aleph0_le) hs

private theorem hasCardinalLT_image {α : Type*} {β : Type*} {μ : Cardinal.{uμ}}
    {A : Set α} (hA : HasCardinalLT A μ) (f : α → β) : HasCardinalLT (f '' A : Set β) μ :=
  hA.of_surjective (fun x ↦ ⟨f x.1, x.1, x.2, rfl⟩)
    (by rintro ⟨_, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩)

private theorem term_con_injective {L : Language.{u, v}} {C : Type uC} {α : Type*} :
    Function.Injective (fun c : C ↦ ((L.con c).term : L[[C]].Term α)) :=
  fun _ _ h ↦ Sum.inr_injective (eq_of_heq (Term.func.inj h).2.1)

private theorem ex_injective {L : Language.{u, v}} {ι : Type uι} {α : Type*} {n : ℕ} :
    Function.Injective (BoundedFormulaInf.ex : L.BoundedFormulaInf ι α (n + 1) → _) :=
  fun _ _ h ↦ (BoundedFormulaInf.imp.inj
    (BoundedFormulaInf.all.inj (BoundedFormulaInf.imp.inj h).1)).1

private theorem equal_con_term_injective {L : Language.{u, v}} {ι : Type uι} {C : Type uC} :
    Function.Injective (fun p : C × L[[C]].Term (Empty ⊕ Fin 0) ↦
      (BoundedFormulaInf.equal (L.con p.1).term p.2 : L[[C]].SentenceInf ι)) := by
  rintro ⟨c₁, t₁⟩ ⟨c₂, t₂⟩ h
  obtain ⟨h₁, h₂⟩ := BoundedFormulaInf.equal.inj h
  exact Prod.ext (term_con_injective h₁) h₂

end Helpers

/-! ### Finite Single-Slot Atomic Templates for Clause `(c8)` -/

section AtomicTemplates

variable {L : Language.{u, v}} {ι : Type uι} {C : Type uC}

private def lift0 (t : L[[C]].Term (Empty ⊕ Fin 0)) : L[[C]].Term (Empty ⊕ Fin 1) :=
  t.relabel (Sum.map id finZeroElim)

private theorem subst_lift0 (t s : L[[C]].Term (Empty ⊕ Fin 0)) :
    (lift0 t).subst (Sum.elim (Term.var ∘ Sum.inl) fun _ ↦ s) = t := by
  rw [lift0, Term.subst_relabel]
  conv_rhs => rw [← Term.subst_var t]
  congr 1; funext x; rcases x with x | x <;> [exact x.elim; exact x.elim0]

private def tmplEqLeft (t₂ : L[[C]].Term (Empty ⊕ Fin 0)) :
    L[[C]].BoundedFormulaInf ι Empty 1 :=
  equal (Term.var (Sum.inr 0)) (lift0 t₂)

private def tmplEqRight (t₁ : L[[C]].Term (Empty ⊕ Fin 0)) :
    L[[C]].BoundedFormulaInf ι Empty 1 :=
  equal (lift0 t₁) (Term.var (Sum.inr 0))

private def tmplEqFuncArg (t₁ : L[[C]].Term (Empty ⊕ Fin 0)) {l : ℕ}
    (f : L[[C]].Functions l) (ts : Fin l → L[[C]].Term (Empty ⊕ Fin 0)) (j : Fin l) :
    L[[C]].BoundedFormulaInf ι Empty 1 :=
  equal (lift0 t₁)
    (Term.func f (Function.update (fun i ↦ lift0 (ts i)) j (Term.var (Sum.inr 0))))

private def tmplRelArg {l : ℕ} (R : L[[C]].Relations l)
    (ts : Fin l → L[[C]].Term (Empty ⊕ Fin 0)) (j : Fin l) :
    L[[C]].BoundedFormulaInf ι Empty 1 :=
  rel R (Function.update (fun i ↦ lift0 (ts i)) j (Term.var (Sum.inr 0)))

private theorem inst_tmplEqLeft (t₂ s : L[[C]].Term (Empty ⊕ Fin 0)) :
    (tmplEqLeft (ι := ι) t₂).inst s = equal s t₂ := by
  rw [tmplEqLeft, inst_def, substBounds_equal, subst_lift0]; rfl

private theorem inst_tmplEqRight (t₁ s : L[[C]].Term (Empty ⊕ Fin 0)) :
    (tmplEqRight (ι := ι) t₁).inst s = equal t₁ s := by
  rw [tmplEqRight, inst_def, substBounds_equal, subst_lift0]; rfl

private theorem inst_tmplEqFuncArg (t₁ : L[[C]].Term (Empty ⊕ Fin 0)) {l : ℕ}
    (f : L[[C]].Functions l) (ts : Fin l → L[[C]].Term (Empty ⊕ Fin 0)) (j : Fin l)
    (s : L[[C]].Term (Empty ⊕ Fin 0)) :
    (tmplEqFuncArg (ι := ι) t₁ f ts j).inst s =
      equal t₁ (Term.func f (Function.update ts j s)) := by
  rw [tmplEqFuncArg, inst_def, substBounds_equal, subst_lift0]
  change equal t₁ (Term.func f fun i ↦
    (Function.update (fun i ↦ lift0 (ts i)) j (Term.var (Sum.inr 0)) i).subst
      (Sum.elim (Term.var ∘ Sum.inl) fun _ ↦ s)) =
    equal t₁ (Term.func f (Function.update ts j s))
  congr 2; funext i
  rcases eq_or_ne i j with rfl | hij
  · simp only [Function.update_self]; rfl
  · simp only [Function.update_of_ne hij, subst_lift0]

private theorem inst_tmplRelArg {l : ℕ} (R : L[[C]].Relations l)
    (ts : Fin l → L[[C]].Term (Empty ⊕ Fin 0)) (j : Fin l)
    (s : L[[C]].Term (Empty ⊕ Fin 0)) :
    (tmplRelArg (ι := ι) R ts j).inst s = rel R (Function.update ts j s) := by
  rw [tmplRelArg, inst_def, substBounds_rel]
  congr 1; funext i
  rcases eq_or_ne i j with rfl | hij
  · simp only [Function.update_self]; rfl
  · simp only [Function.update_of_ne hij, subst_lift0]

private theorem inst_not_eq (φ : L[[C]].BoundedFormulaInf ι Empty 1)
    (s : L[[C]].Term (Empty ⊕ Fin 0)) : φ.not.inst s = (φ.inst s).not := by
  rw [inst_def, substBounds_not, inst_def]

private def equalRightTemplates (t₁ : L[[C]].Term (Empty ⊕ Fin 0)) :
    L[[C]].Term (Empty ⊕ Fin 0) → Set (L[[C]].BoundedFormulaInf ι Empty 1)
  | .var _ => ∅
  | .func f ts => Set.range (tmplEqFuncArg t₁ f ts)

private def negAtomicTemplates :
    L[[C]].SentenceInf ι → Set (L[[C]].BoundedFormulaInf ι Empty 1)
  | .equal t₁ t₂ => {(tmplEqLeft t₂).not, (tmplEqRight t₁).not}
  | .rel R ts => Set.range fun j ↦ (tmplRelArg R ts j).not
  | _ => ∅

/-- Finite set of single-slot atomic and negated-atomic templates extracted from a sentence `ψ`
for applying clause `(c8)` with `< μ` cardinality control. -/
def atomicTemplates :
    L[[C]].SentenceInf ι → Set (L[[C]].BoundedFormulaInf ι Empty 1)
  | .equal t₁ t₂ => {tmplEqLeft t₂, tmplEqRight t₁} ∪ equalRightTemplates t₁ t₂
  | .rel R ts => Set.range (tmplRelArg R ts)
  | .imp φ .falsum => negAtomicTemplates φ
  | _ => ∅

/-- Every sentence `ψ` yields only finitely many single-slot atomic templates. -/
theorem finite_atomicTemplates (ψ : L[[C]].SentenceInf ι) : (atomicTemplates ψ).Finite := by
  cases ψ with
  | equal _ t₂ =>
    refine ((Set.finite_singleton _).insert _).union ?_
    cases t₂ with | var _ => exact Set.finite_empty | func _ _ => exact Set.finite_range _
  | rel _ _ => exact Set.finite_range _
  | imp φ ψ' => cases ψ' with
    | falsum => cases φ with
      | equal _ _ => exact (Set.finite_singleton _).insert _
      | rel _ _ => exact Set.finite_range _
      | _ => exact Set.finite_empty
    | _ => exact Set.finite_empty
  | _ => exact Set.finite_empty

/-- Every template in `atomicTemplates ψ` belongs to the $\mathcal{L}_{\kappa\omega}$ fragment. -/
theorem isInfFormula_of_mem_atomicTemplates {κ : Cardinal.{uκ}}
    {ψ : L[[C]].SentenceInf ι} {χ : L[[C]].BoundedFormulaInf ι Empty 1}
    (hχ : χ ∈ atomicTemplates ψ) : IsInfFormula κ χ := by
  cases ψ with
  | equal _ t₂ =>
    rcases hχ with (rfl | rfl) | h
    · exact IsInfFormula.equal _ _
    · exact IsInfFormula.equal _ _
    · cases t₂ with
      | var _ => exact h.elim
      | func _ _ => obtain ⟨_, rfl⟩ := h; exact IsInfFormula.equal _ _
  | rel _ _ => obtain ⟨_, rfl⟩ := hχ; exact IsInfFormula.rel _ _
  | imp φ ψ' => cases ψ' with
    | falsum => cases φ with
      | equal _ _ => rcases hχ with rfl | rfl <;> exact (IsInfFormula.equal _ _).not
      | rel _ _ => obtain ⟨_, rfl⟩ := hχ; exact (IsInfFormula.rel _ _).not
      | _ => exact hχ.elim
    | _ => exact hχ.elim
  | _ => exact hχ.elim

private theorem tmplEqLeft_mem (t₁ t₂ : L[[C]].Term (Empty ⊕ Fin 0)) :
    tmplEqLeft (ι := ι) t₂ ∈ atomicTemplates (equal t₁ t₂) := by simp [atomicTemplates]

private theorem tmplEqRight_mem (t₁ t₂ : L[[C]].Term (Empty ⊕ Fin 0)) :
    tmplEqRight (ι := ι) t₁ ∈ atomicTemplates (equal t₁ t₂) := by simp [atomicTemplates]

private theorem tmplEqFuncArg_mem (t₁ : L[[C]].Term (Empty ⊕ Fin 0)) {l : ℕ}
    (f : L[[C]].Functions l) (ts : Fin l → L[[C]].Term (Empty ⊕ Fin 0)) (j : Fin l) :
    tmplEqFuncArg (ι := ι) t₁ f ts j ∈ atomicTemplates (equal t₁ (Term.func f ts)) := by
  simp [atomicTemplates, equalRightTemplates]

private theorem tmplRelArg_mem {l : ℕ} (R : L[[C]].Relations l)
    (ts : Fin l → L[[C]].Term (Empty ⊕ Fin 0)) (j : Fin l) :
    tmplRelArg (ι := ι) R ts j ∈ atomicTemplates (rel R ts) := by simp [atomicTemplates]

private theorem not_tmplEqLeft_mem (t₁ t₂ : L[[C]].Term (Empty ⊕ Fin 0)) :
    (tmplEqLeft (ι := ι) t₂).not ∈ atomicTemplates (equal t₁ t₂).not := by
  simp [atomicTemplates, negAtomicTemplates, BoundedFormulaInf.not]

private theorem not_tmplEqRight_mem (t₁ t₂ : L[[C]].Term (Empty ⊕ Fin 0)) :
    (tmplEqRight (ι := ι) t₁).not ∈ atomicTemplates (equal t₁ t₂).not := by
  simp [atomicTemplates, negAtomicTemplates, BoundedFormulaInf.not]

private theorem not_tmplRelArg_mem {l : ℕ} (R : L[[C]].Relations l)
    (ts : Fin l → L[[C]].Term (Empty ⊕ Fin 0)) (j : Fin l) :
    (tmplRelArg (ι := ι) R ts j).not ∈ atomicTemplates (rel R ts).not := by
  simp [atomicTemplates, negAtomicTemplates, BoundedFormulaInf.not]

end AtomicTemplates

/-! ### Stagewise Henkin Chain `(σ_n, D_n)` and Limit Theory `σ⁺` -/

section ChainConstruction

variable {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}} {C : Type uC}
  {μ : Cardinal.{uμ}} (P : InfConsistencyProperty L ι κ C μ)
  (hμ : μ.IsRegular) (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
  {σ₀ : L[[C]].TheoryInf ι} (hσ₀ : σ₀ ∈ P)

/-- Base witness constant in `C` extracted from `σ₀ ∈ P` via clause `(c6)` on `∅`. -/
noncomputable def baseConst : C :=
  (P.ex_mem σ₀ hσ₀ ∅ fun _ h ↦ False.elim h).choose BoundedFormulaInf.falsum

private theorem exists_stepNot (τ : L[[C]].TheoryInf ι) (hτ : τ ∈ P) :
    ∃ τ' : L[[C]].TheoryInf ι, τ ⊆ τ' ∧ τ' ∈ P ∧ ∀ φ, φ.not ∈ τ → moveNeg φ ∈ τ' :=
  ⟨τ ∪ moveNeg '' {φ | φ.not ∈ τ}, Set.subset_union_left, P.not_mem τ hτ _ fun _ h ↦ h,
    fun φ hφ ↦ Set.mem_union_right _ ⟨φ, hφ, rfl⟩⟩

private theorem exists_stepIInf (τ : L[[C]].TheoryInf ι) (hτ : τ ∈ P) :
    ∃ τ' : L[[C]].TheoryInf ι, τ ⊆ τ' ∧ τ' ∈ P ∧
      ∀ φs : ι → L[[C]].SentenceInf ι,
        (BoundedFormulaInf.iInf φs : L[[C]].SentenceInf ι) ∈ τ → ∀ i, φs i ∈ τ' :=
  ⟨τ ∪ ⋃ φs ∈ {φs | (BoundedFormulaInf.iInf φs : L[[C]].SentenceInf ι) ∈ τ}, Set.range φs,
    Set.subset_union_left, P.iInf_mem τ hτ _ fun _ h ↦ h,
    fun φs hφs i ↦ Set.mem_union_right _
      (Set.mem_iUnion.mpr ⟨φs, Set.mem_iUnion.mpr ⟨hφs, i, rfl⟩⟩)⟩

private theorem exists_stepAll (τ : L[[C]].TheoryInf ι) (hτ : τ ∈ P) (D : Set C)
    (hD : HasCardinalLT D μ) :
    ∃ τ' : L[[C]].TheoryInf ι, τ ⊆ τ' ∧ τ' ∈ P ∧
      ∀ (φ : L[[C]].BoundedFormulaInf ι Empty 1) (c : C),
        φ.all ∈ τ → c ∈ D → φ.inst (L.con c).term ∈ τ' :=
  ⟨τ ∪ {ψ | ∃ φ ∈ {φ | φ.all ∈ τ}, ∃ c ∈ D, ψ = φ.inst (L.con c).term}, Set.subset_union_left,
    P.all_mem τ hτ _ (fun _ h ↦ h) D hD,
    fun φ c hφ hc ↦ Set.mem_union_right _ ⟨φ, hφ, c, hc, rfl⟩⟩

private theorem exists_stepISup (τ : L[[C]].TheoryInf ι) (hτ : τ ∈ P) :
    ∃ τ' : L[[C]].TheoryInf ι, τ ⊆ τ' ∧ τ' ∈ P ∧
      ∀ φs : ι → L[[C]].SentenceInf ι,
        (BoundedFormulaInf.iSup φs : L[[C]].SentenceInf ι) ∈ τ → ∃ i, φs i ∈ τ' := by
  obtain ⟨χ, hχ_mem, hχ_set⟩ :=
    P.iSup_mem τ hτ {φs | (BoundedFormulaInf.iSup φs : L[[C]].SentenceInf ι) ∈ τ} fun _ h ↦ h
  refine ⟨τ ∪ χ '' _, Set.subset_union_left, hχ_set, fun φs hφs ↦ ?_⟩
  obtain ⟨i, hi⟩ := hχ_mem φs hφs; exact ⟨i, Set.mem_union_right _ ⟨φs, hφs, hi.symm⟩⟩

private theorem exists_stepEx (τ : L[[C]].TheoryInf ι) (hτ : τ ∈ P) :
    ∃ (τ' : L[[C]].TheoryInf ι) (Cex : Set C), τ ⊆ τ' ∧ τ' ∈ P ∧ HasCardinalLT Cex μ ∧
      ∀ φ : L[[C]].BoundedFormulaInf ι Empty 1,
        φ.ex ∈ τ → ∃ c ∈ Cex, φ.inst (L.con c).term ∈ τ' := by
  let S : Set (L[[C]].BoundedFormulaInf ι Empty 1) := {φ | φ.ex ∈ τ}
  obtain ⟨w, hw⟩ := P.ex_mem τ hτ S fun _ h ↦ h
  have hS_lt : HasCardinalLT S μ := HasCardinalLT.of_injective (P.card_lt τ hτ)
    (fun x ↦ ⟨x.1.ex, x.2⟩) fun _ _ h ↦ Subtype.ext (ex_injective (congrArg Subtype.val h))
  exact ⟨τ ∪ {ψ | ∃ φ ∈ S, ψ = φ.inst (L.con (w φ)).term}, w '' S, Set.subset_union_left, hw,
    hasCardinalLT_image hS_lt w,
    fun φ hφ ↦ ⟨w φ, ⟨φ, hφ, rfl⟩, Set.mem_union_right _ ⟨φ, hφ, rfl⟩⟩⟩

private theorem exists_stepEqSymm (τ : L[[C]].TheoryInf ι) (hτ : τ ∈ P) :
    ∃ τ' : L[[C]].TheoryInf ι, τ ⊆ τ' ∧ τ' ∈ P ∧
      ∀ c d : C, (equal (L.con c).term (L.con d).term : L[[C]].SentenceInf ι) ∈ τ →
        (equal (L.con d).term (L.con c).term : L[[C]].SentenceInf ι) ∈ τ' :=
  ⟨τ ∪ {ψ | ∃ p ∈ {p : C × C |
      (equal (L.con p.1).term (L.con p.2).term : L[[C]].SentenceInf ι) ∈ τ},
      ψ = equal (L.con p.2).term (L.con p.1).term},
    Set.subset_union_left, P.eq_symm τ hτ _ fun _ h ↦ h,
    fun c d hcd ↦ Set.mem_union_right _ ⟨(c, d), hcd, rfl⟩⟩

private theorem exists_stepEqSubst (hμ : μ.IsRegular) (τ : L[[C]].TheoryInf ι) (hτ : τ ∈ P) :
    ∃ τ' : L[[C]].TheoryInf ι, τ ⊆ τ' ∧ τ' ∈ P ∧
      ∀ ψ ∈ τ, ∀ χ ∈ atomicTemplates ψ, ∀ (c : C) (t : L[[C]].Term (Empty ⊕ Fin 0)),
        χ.inst t ∈ τ → (equal (L.con c).term t : L[[C]].SentenceInf ι) ∈ τ →
        χ.inst (L.con c).term ∈ τ' := by
  let Templates : Set (L[[C]].BoundedFormulaInf ι Empty 1) := ⋃ ψ ∈ τ, atomicTemplates ψ
  let EqPairs : Set (C × L[[C]].Term (Empty ⊕ Fin 0)) :=
    {p | (equal (L.con p.1).term p.2 : L[[C]].SentenceInf ι) ∈ τ}
  let S : Set (L[[C]].BoundedFormulaInf ι Empty 1 × C × L[[C]].Term (Empty ⊕ Fin 0)) :=
    {t | t.1 ∈ Templates ∧ t.2 ∈ EqPairs ∧ t.1.inst t.2.2 ∈ τ}
  have hτ_lt : HasCardinalLT τ μ := P.card_lt τ hτ
  have hTemplates : HasCardinalLT Templates μ :=
    hasCardinalLT_biUnion hμ hτ_lt atomicTemplates fun ψ _ ↦ by
      have : Finite (atomicTemplates ψ) := (finite_atomicTemplates ψ).to_subtype
      exact hasCardinalLT_of_finite _ μ hμ.aleph0_le
  have hEqPairs : HasCardinalLT EqPairs μ := hτ_lt.of_injective (fun p ↦ ⟨_, p.2⟩)
    fun _ _ h ↦ Subtype.ext (equal_con_term_injective (congrArg Subtype.val h))
  have hS_lt : HasCardinalLT S μ :=
    (hasCardinalLT_prod hμ.aleph0_le hTemplates hEqPairs).of_injective
      (fun t ↦ (⟨t.1.1, t.2.1⟩, ⟨t.1.2, t.2.2.1⟩)) fun _ _ h ↦ by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
  have hS_mem : ∀ t ∈ S, IsInfFormula κ t.1 ∧ t.1.inst t.2.2 ∈ τ ∧
      (equal (L.con t.2.1).term t.2.2 : L[[C]].SentenceInf ι) ∈ τ := by
    rintro ⟨χ, c, t⟩ ⟨hχ, hct, hinst⟩
    simp only [Templates, Set.mem_iUnion] at hχ; obtain ⟨ψ, _, hχψ⟩ := hχ
    exact ⟨isInfFormula_of_mem_atomicTemplates hχψ, hinst, hct⟩
  exact ⟨τ ∪ {ψ | ∃ t ∈ S, ψ = t.1.inst (L.con t.2.1).term}, Set.subset_union_left,
    P.eq_subst τ hτ S hS_lt hS_mem, fun ψ hψ χ hχ c t hinst hct ↦
      Set.mem_union_right _ ⟨(χ, c, t),
        ⟨Set.mem_iUnion.mpr ⟨ψ, Set.mem_iUnion.mpr ⟨hψ, hχ⟩⟩, hct, hinst⟩, rfl⟩⟩

private theorem exists_stepEqName (τ : L[[C]].TheoryInf ι) (hτ : τ ∈ P)
    (T : Set (L[[C]].Term (Empty ⊕ Fin 0))) (hT : HasCardinalLT T μ) :
    ∃ (τ' : L[[C]].TheoryInf ι) (Cname : Set C), τ ⊆ τ' ∧ τ' ∈ P ∧ HasCardinalLT Cname μ ∧
      ∀ t ∈ T, ∃ c ∈ Cname, (equal (L.con c).term t : L[[C]].SentenceInf ι) ∈ τ' := by
  obtain ⟨w, hw⟩ := P.eq_name τ hτ T hT
  exact ⟨τ ∪ {ψ | ∃ t ∈ T, ψ = equal (L.con (w t)).term t}, w '' T, Set.subset_union_left, hw,
    hasCardinalLT_image hT w,
    fun t ht ↦ ⟨w t, ⟨t, ht, rfl⟩, Set.mem_union_right _ ⟨t, ht, rfl⟩⟩⟩

private abbrev ChainState : Type _ :=
  {p : L[[C]].TheoryInf ι × Set C //
    p.1 ∈ P ∧ Cardinal.lift.{uμ, uC} #p.2 < Cardinal.lift.{uC, uμ} μ}

private def IsChainNext (c₀ : C) (s s' : ChainState P) : Prop :=
  s.1.1 ⊆ s'.1.1 ∧ s.1.2 ⊆ s'.1.2 ∧
    (⋃ φ ∈ s'.1.1, φ.constantSupport) ⊆ s'.1.2 ∧
    (∀ φ, φ.not ∈ s.1.1 → moveNeg φ ∈ s'.1.1) ∧
    (∀ φs : ι → L[[C]].SentenceInf ι,
      (BoundedFormulaInf.iInf φs : L[[C]].SentenceInf ι) ∈ s.1.1 → ∀ i, φs i ∈ s'.1.1) ∧
    (∀ (φ : L[[C]].BoundedFormulaInf ι Empty 1) (c : C),
      φ.all ∈ s.1.1 → c ∈ s.1.2 → φ.inst (L.con c).term ∈ s'.1.1) ∧
    (∀ φs : ι → L[[C]].SentenceInf ι,
      (BoundedFormulaInf.iSup φs : L[[C]].SentenceInf ι) ∈ s.1.1 → ∃ i, φs i ∈ s'.1.1) ∧
    (∀ φ : L[[C]].BoundedFormulaInf ι Empty 1,
      φ.ex ∈ s.1.1 → ∃ c ∈ s'.1.2, φ.inst (L.con c).term ∈ s'.1.1) ∧
    (∀ c d : C, (equal (L.con c).term (L.con d).term : L[[C]].SentenceInf ι) ∈ s.1.1 →
      (equal (L.con d).term (L.con c).term : L[[C]].SentenceInf ι) ∈ s'.1.1) ∧
    (∀ ψ ∈ s.1.1, ∀ χ ∈ atomicTemplates ψ, ∀ (c : C) (t : L[[C]].Term (Empty ⊕ Fin 0)),
      χ.inst t ∈ s.1.1 → (equal (L.con c).term t : L[[C]].SentenceInf ι) ∈ s.1.1 →
      χ.inst (L.con c).term ∈ s'.1.1) ∧
    (∀ t ∈ insert (L.con c₀).term ((⋃ φ ∈ s.1.1, closedTermsIn φ) ∪
        ((fun c : C ↦ (L.con c).term) '' (s.1.2 ∪ ⋃ φ ∈ s.1.1, φ.constantSupport))),
      ∃ c ∈ s'.1.2, (equal (L.con c).term t : L[[C]].SentenceInf ι) ∈ s'.1.1)

private theorem exists_chainStep (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ) (c₀ : C)
    (s : ChainState P) : ∃ s' : ChainState P, IsChainNext P c₀ s s' := by
  let σ := s.1.1; let D := s.1.2
  have hσ : σ ∈ P := s.2.1; have hD : HasCardinalLT D μ := s.2.2
  let CSet : Set C := D ∪ ⋃ φ ∈ σ, φ.constantSupport
  have hCSet : HasCardinalLT CSet μ := hasCardinalLT_union hμ.aleph0_le hD
    (hasCardinalLT_biUnion hμ (P.card_lt σ hσ) (fun φ ↦ φ.constantSupport)
      fun φ hφ ↦ card_constantSupport_lt hμ hκμ (P.isInf σ hσ φ hφ))
  let TSet : Set (L[[C]].Term (Empty ⊕ Fin 0)) := insert (L.con c₀).term
    ((⋃ φ ∈ σ, closedTermsIn φ) ∪ ((fun c : C ↦ (L.con c).term) '' CSet))
  have hTSet : HasCardinalLT TSet μ := hasCardinalLT_insert hμ _ (hasCardinalLT_union hμ.aleph0_le
    (hasCardinalLT_biUnion hμ (P.card_lt σ hσ) closedTermsIn
      fun φ hφ ↦ card_closedTermsIn_lt hμ hκμ (P.isInf σ hσ φ hφ)) (hasCardinalLT_image hCSet _))
  obtain ⟨τ₁, h01, hτ₁, hnot⟩ := exists_stepNot P σ hσ
  obtain ⟨τ₂, h12, hτ₂, hiInf⟩ := exists_stepIInf P τ₁ hτ₁
  obtain ⟨τ₃, h23, hτ₃, hall⟩ := exists_stepAll P τ₂ hτ₂ CSet hCSet
  obtain ⟨τ₄, h34, hτ₄, hiSup⟩ := exists_stepISup P τ₃ hτ₃
  obtain ⟨τ₅, Cex, h45, hτ₅, hCex, hex⟩ := exists_stepEx P τ₄ hτ₄
  obtain ⟨τ₆, h56, hτ₆, hsymm⟩ := exists_stepEqSymm P τ₅ hτ₅
  obtain ⟨τ₇, h67, hτ₇, hsubst⟩ := exists_stepEqSubst P hμ τ₆ hτ₆
  obtain ⟨τ₈, Cname, h78, hτ₈, hCname, hname⟩ := exists_stepEqName P τ₇ hτ₇ TSet hTSet
  have h68 : τ₆ ⊆ τ₈ := h67.trans h78; have h58 : τ₅ ⊆ τ₈ := h56.trans h68
  have h48 : τ₄ ⊆ τ₈ := h45.trans h58; have h38 : τ₃ ⊆ τ₈ := h34.trans h48
  have h28 : τ₂ ⊆ τ₈ := h23.trans h38; have h18 : τ₁ ⊆ τ₈ := h12.trans h28
  have h02 : σ ⊆ τ₂ := h01.trans h12; have h03 : σ ⊆ τ₃ := h02.trans h23
  have h04 : σ ⊆ τ₄ := h03.trans h34; have h05 : σ ⊆ τ₅ := h04.trans h45
  have h06 : σ ⊆ τ₆ := h05.trans h56; have h08 : σ ⊆ τ₈ := h01.trans h18
  let Cτ₈ : Set C := ⋃ φ ∈ τ₈, φ.constantSupport
  have hCτ₈ : HasCardinalLT Cτ₈ μ := hasCardinalLT_biUnion hμ (P.card_lt τ₈ hτ₈)
    (fun φ ↦ φ.constantSupport) fun φ hφ ↦ card_constantSupport_lt hμ hκμ (P.isInf τ₈ hτ₈ φ hφ)
  have hD' : HasCardinalLT (D ∪ CSet ∪ Cex ∪ Cname ∪ Cτ₈ : Set C) μ :=
    hasCardinalLT_union hμ.aleph0_le (hasCardinalLT_union hμ.aleph0_le (hasCardinalLT_union
      hμ.aleph0_le (hasCardinalLT_union hμ.aleph0_le hD hCSet) hCex) hCname) hCτ₈
  refine ⟨⟨(τ₈, _), hτ₈, hD'⟩, h08,
    Set.subset_union_left.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left)), Set.subset_union_right,
    fun φ hφ ↦ h18 (hnot φ hφ), fun φs hφs i ↦ h28 (hiInf φs (h01 hφs) i),
    fun φ c hφ hc ↦ h38 (hall φ c (h02 hφ) (Or.inl hc)),
    fun φs hφs ↦ let ⟨i, hi⟩ := hiSup φs (h03 hφs); ⟨i, h48 hi⟩,
    fun φ hφ ↦ let ⟨c, hc, hi⟩ := hex φ (h04 hφ); ⟨c, Or.inl (Or.inl (Or.inr hc)), h58 hi⟩,
    fun c d hcd ↦ h68 (hsymm c d (h05 hcd)),
    fun ψ hψ χ hχ c t hinst hct ↦ h78 (hsubst ψ (h06 hψ) χ hχ c t (h06 hinst) (h06 hct)),
    fun t ht ↦ let ⟨c, hc, heq⟩ := hname t ht; ⟨c, Or.inl (Or.inr hc), heq⟩⟩

private noncomputable def chainStep (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ) (c₀ : C)
    (s : ChainState P) : ChainState P :=
  (exists_chainStep P hμ hκμ c₀ s).choose

private theorem chainStep_spec (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ) (c₀ : C)
    (s : ChainState P) : IsChainNext P c₀ s (chainStep P hμ hκμ c₀ s) :=
  (exists_chainStep P hμ hκμ c₀ s).choose_spec

/-- The $\omega$-indexed Henkin chain $(\sigma_n, D_n)$ starting at $(\sigma_0, \{c_0\})$ and
closing each stage under clauses `(c2)`–`(c9)`. -/
noncomputable def chain :
    ℕ → {p : L[[C]].TheoryInf ι × Set C //
      p.1 ∈ P ∧ Cardinal.lift.{uμ, uC} #p.2 < Cardinal.lift.{uC, uμ} μ}
  | 0 => ⟨(σ₀, {baseConst P hσ₀}), hσ₀, hasCardinalLT_of_finite _ μ hμ.aleph0_le⟩
  | n + 1 => chainStep P hμ hκμ (baseConst P hσ₀) (chain n)

/-- Theory component $\sigma_n$ at stage `n` of the Henkin chain. -/
noncomputable def chainTheory (n : ℕ) : L[[C]].TheoryInf ι := (chain P hμ hκμ hσ₀ n).1.1

/-- Constant-support component $D_n \subseteq C$ at stage `n` of the Henkin chain. -/
noncomputable def chainSupport (n : ℕ) : Set C := (chain P hμ hκμ hσ₀ n).1.2

/-- Every stage $\sigma_n$ belongs to `P`. -/
theorem chainTheory_mem (n : ℕ) : chainTheory P hμ hκμ hσ₀ n ∈ P := (chain P hμ hκμ hσ₀ n).2.1

/-- Every constant support $D_n$ has cardinality strictly less than `μ`. -/
theorem chainSupport_card_lt (n : ℕ) :
    Cardinal.lift.{uμ, uC} #(chainSupport P hμ hκμ hσ₀ n) < Cardinal.lift.{uC, uμ} μ :=
  (chain P hμ hκμ hσ₀ n).2.2

/-- Monotonicity of both components $(\sigma_n, D_n)$ along `m ≤ n`. -/
theorem chain_mono {m n : ℕ} (hmn : m ≤ n) :
    chainTheory P hμ hκμ hσ₀ m ⊆ chainTheory P hμ hκμ hσ₀ n ∧
    chainSupport P hμ hκμ hσ₀ m ⊆ chainSupport P hμ hκμ hσ₀ n := by
  induction n with
  | zero => obtain rfl := Nat.le_zero.mp hmn; exact ⟨subset_rfl, subset_rfl⟩
  | succ n ih =>
    rcases Nat.le_succ_iff.mp hmn with h | rfl
    · have ⟨h1, h2⟩ := ih h
      have hs := chainStep_spec P hμ hκμ (baseConst P hσ₀) (chain P hμ hκμ hσ₀ n)
      exact ⟨h1.trans hs.1, h2.trans hs.2.1⟩
    · exact ⟨subset_rfl, subset_rfl⟩

/-- Limit theory $\sigma^+ = \bigcup_{n : \mathbb{N}} \sigma_n$ of the Henkin chain. -/
noncomputable def limitTheory : L[[C]].TheoryInf ι := ⋃ n : ℕ, chainTheory P hμ hκμ hσ₀ n

/-- Limit constant domain $C_\infty = \bigcup_{n : \mathbb{N}} D_n$ of the Henkin chain. -/
noncomputable def limitSupport : Set C := ⋃ n : ℕ, chainSupport P hμ hκμ hσ₀ n

/-- Every stage $\sigma_n$ is contained in `limitTheory`. -/
theorem chainTheory_subset_limitTheory (n : ℕ) :
    chainTheory P hμ hκμ hσ₀ n ⊆ limitTheory P hμ hκμ hσ₀ :=
  Set.subset_iUnion (chainTheory P hμ hκμ hσ₀) n

/-- Every stage support $D_n$ is contained in `limitSupport`. -/
theorem chainSupport_subset_limitSupport (n : ℕ) :
    chainSupport P hμ hκμ hσ₀ n ⊆ limitSupport P hμ hκμ hσ₀ :=
  Set.subset_iUnion (chainSupport P hμ hκμ hσ₀) n

/-- The initial theory $\sigma_0$ is contained in `limitTheory`. -/
theorem subset_limitTheory : σ₀ ⊆ limitTheory P hμ hκμ hσ₀ :=
  chainTheory_subset_limitTheory P hμ hκμ hσ₀ 0

/-- The base constant belongs to `limitSupport`. -/
theorem baseConst_mem_limitSupport : baseConst P hσ₀ ∈ limitSupport P hμ hκμ hσ₀ :=
  chainSupport_subset_limitSupport P hμ hκμ hσ₀ 0 (Set.mem_singleton _)

/-- Every sentence in `limitTheory` belongs to the $\mathcal{L}_{\kappa\omega}$ fragment. -/
theorem limitTheory_isInf {φ : L[[C]].SentenceInf ι}
    (hφ : φ ∈ limitTheory P hμ hκμ hσ₀) : IsInfFormula κ φ := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hφ
  exact P.isInf _ (chainTheory_mem P hμ hκμ hσ₀ n) φ hn

/-- When `μ` is uncountable (`ℵ₀ < μ`), `limitTheory` has cardinality strictly less than `μ`. -/
theorem limitTheory_card_lt (hμ_uncount : (ℵ₀ : Cardinal.{uμ}) < μ) :
    Cardinal.lift.{uμ, max u uC v uι} #(limitTheory P hμ hκμ hσ₀) <
      Cardinal.lift.{max u uC v uι, uμ} μ := by
  have : Fact μ.IsRegular := ⟨hμ⟩
  have hnat : HasCardinalLT ℕ μ := by simpa [HasCardinalLT] using hμ_uncount
  exact hasCardinalLT_iUnion (chainTheory P hμ hκμ hσ₀) hnat
    fun n ↦ P.card_lt _ (chainTheory_mem P hμ hκμ hσ₀ n)

/-- When `μ` is uncountable (`ℵ₀ < μ`), `limitSupport` has cardinality strictly less than `μ`. -/
theorem limitSupport_card_lt (hμ_uncount : (ℵ₀ : Cardinal.{uμ}) < μ) :
    Cardinal.lift.{uμ, uC} #(limitSupport P hμ hκμ hσ₀) < Cardinal.lift.{uC, uμ} μ := by
  have : Fact μ.IsRegular := ⟨hμ⟩
  have hnat : HasCardinalLT ℕ μ := by simpa [HasCardinalLT] using hμ_uncount
  exact hasCardinalLT_iUnion (chainSupport P hμ hκμ hσ₀) hnat (chainSupport_card_lt P hμ hκμ hσ₀)

/-- Clause `(c1)` at the limit: `limitTheory` never contains both `φ` and `φ.not`. -/
theorem limitTheory_no_contradiction {φ : L[[C]].SentenceInf ι}
    (hφ : φ ∈ limitTheory P hμ hκμ hσ₀) (hnφ : φ.not ∈ limitTheory P hμ hκμ hσ₀) : False := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hφ; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hnφ
  exact P.no_contradiction _ (chainTheory_mem P hμ hκμ hσ₀ (max m k)) φ
    ((chain_mono P hμ hκμ hσ₀ (le_max_left m k)).1 hm)
    ((chain_mono P hμ hκμ hσ₀ (le_max_right m k)).1 hk)

/-- Clause `(c2)` at the limit: `φ.not ∈ limitTheory` implies `moveNeg φ ∈ limitTheory`. -/
theorem limitTheory_not {φ : L[[C]].SentenceInf ι}
    (hφ : φ.not ∈ limitTheory P hμ hκμ hσ₀) : moveNeg φ ∈ limitTheory P hμ hκμ hσ₀ :=
  let ⟨n, hn⟩ := Set.mem_iUnion.mp hφ
  chainTheory_subset_limitTheory P hμ hκμ hσ₀ (n + 1)
    ((chainStep_spec P hμ hκμ (baseConst P hσ₀) (chain P hμ hκμ hσ₀ n)).2.2.2.1 φ hn)

/-- Clause `(c3)` at the limit: `⋀ φs ∈ limitTheory` implies every `φs i ∈ limitTheory`. -/
theorem limitTheory_iInf {φs : ι → L[[C]].SentenceInf ι}
    (hφs : (BoundedFormulaInf.iInf φs : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀)
    (i : ι) : φs i ∈ limitTheory P hμ hκμ hσ₀ :=
  let ⟨n, hn⟩ := Set.mem_iUnion.mp hφs
  chainTheory_subset_limitTheory P hμ hκμ hσ₀ (n + 1)
    ((chainStep_spec P hμ hκμ (baseConst P hσ₀) (chain P hμ hκμ hσ₀ n)).2.2.2.2.1 φs hn i)

/-- Clause `(c4)` at the limit: `φ.all ∈ limitTheory` and `c ∈ limitSupport` imply
`φ.inst (L.con c).term ∈ limitTheory`. -/
theorem limitTheory_all {φ : L[[C]].BoundedFormulaInf ι Empty 1}
    (hφ : φ.all ∈ limitTheory P hμ hκμ hσ₀) {c : C} (hc : c ∈ limitSupport P hμ hκμ hσ₀) :
    φ.inst (L.con c).term ∈ limitTheory P hμ hκμ hσ₀ := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hφ; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hc
  exact chainTheory_subset_limitTheory P hμ hκμ hσ₀ (max m k + 1)
    ((chainStep_spec P hμ hκμ (baseConst P hσ₀) (chain P hμ hκμ hσ₀ (max m k))).2.2.2.2.2.1
      φ c ((chain_mono P hμ hκμ hσ₀ (le_max_left m k)).1 hm)
        ((chain_mono P hμ hκμ hσ₀ (le_max_right m k)).2 hk))

/-- Clause `(c5)` at the limit: `⋁ φs ∈ limitTheory` implies `φs i ∈ limitTheory` for some `i`. -/
theorem limitTheory_iSup {φs : ι → L[[C]].SentenceInf ι}
    (hφs : (BoundedFormulaInf.iSup φs : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀) :
    ∃ i, φs i ∈ limitTheory P hμ hκμ hσ₀ := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hφs
  obtain ⟨i, hi⟩ :=
    (chainStep_spec P hμ hκμ (baseConst P hσ₀) (chain P hμ hκμ hσ₀ n)).2.2.2.2.2.2.1 φs hn
  exact ⟨i, chainTheory_subset_limitTheory P hμ hκμ hσ₀ (n + 1) hi⟩

/-- Clause `(c6)` at the limit: `φ.ex ∈ limitTheory` yields a witness `c ∈ limitSupport` with
`φ.inst (L.con c).term ∈ limitTheory`. -/
theorem limitTheory_ex {φ : L[[C]].BoundedFormulaInf ι Empty 1}
    (hφ : φ.ex ∈ limitTheory P hμ hκμ hσ₀) :
    ∃ c ∈ limitSupport P hμ hκμ hσ₀, φ.inst (L.con c).term ∈ limitTheory P hμ hκμ hσ₀ := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hφ
  obtain ⟨c, hc, hinst⟩ :=
    (chainStep_spec P hμ hκμ (baseConst P hσ₀) (chain P hμ hκμ hσ₀ n)).2.2.2.2.2.2.2.1 φ hn
  exact ⟨c, chainSupport_subset_limitSupport P hμ hκμ hσ₀ (n + 1) hc,
    chainTheory_subset_limitTheory P hμ hκμ hσ₀ (n + 1) hinst⟩

/-- Clause `(c7)` at the limit: constant equality in `limitTheory` is symmetric. -/
theorem limitTheory_eq_symm {c d : C}
    (hcd : (equal (L.con c).term (L.con d).term : L[[C]].SentenceInf ι) ∈
      limitTheory P hμ hκμ hσ₀) :
    (equal (L.con d).term (L.con c).term : L[[C]].SentenceInf ι) ∈
      limitTheory P hμ hκμ hσ₀ :=
  let ⟨n, hn⟩ := Set.mem_iUnion.mp hcd
  chainTheory_subset_limitTheory P hμ hκμ hσ₀ (n + 1)
    ((chainStep_spec P hμ hκμ (baseConst P hσ₀) (chain P hμ hκμ hσ₀ n)).2.2.2.2.2.2.2.2.1
      c d hn)

/-- Clause `(c8)` at the limit for single-slot atomic templates `χ ∈ atomicTemplates ψ`. -/
theorem limitTheory_eq_subst_single {ψ : L[[C]].SentenceInf ι}
    (hψ : ψ ∈ limitTheory P hμ hκμ hσ₀) {χ : L[[C]].BoundedFormulaInf ι Empty 1}
    (hχ : χ ∈ atomicTemplates ψ) {c : C} {t : L[[C]].Term (Empty ⊕ Fin 0)}
    (hinst : χ.inst t ∈ limitTheory P hμ hκμ hσ₀)
    (hct : (equal (L.con c).term t : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀) :
    χ.inst (L.con c).term ∈ limitTheory P hμ hκμ hσ₀ := by
  obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp hψ; obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp hinst
  obtain ⟨m₃, hm₃⟩ := Set.mem_iUnion.mp hct
  let N := max m₁ (max m₂ m₃)
  exact chainTheory_subset_limitTheory P hμ hκμ hσ₀ (N + 1)
    ((chainStep_spec P hμ hκμ (baseConst P hσ₀) (chain P hμ hκμ hσ₀ N)).2.2.2.2.2.2.2.2.2.1
      ψ ((chain_mono P hμ hκμ hσ₀ (le_max_left m₁ (max m₂ m₃))).1 hm₁) χ hχ c t
      ((chain_mono P hμ hκμ hσ₀ ((le_max_left m₂ m₃).trans (le_max_right m₁ _))).1 hm₂)
      ((chain_mono P hμ hκμ hσ₀ ((le_max_right m₂ m₃).trans (le_max_right m₁ _))).1 hm₃))

/-- Clause `(c9)` at the limit: every closed subterm occurring in a sentence of `limitTheory` is
named by some constant in `limitSupport`. -/
theorem limitTheory_eq_name_term {φ : L[[C]].SentenceInf ι}
    (hφ : φ ∈ limitTheory P hμ hκμ hσ₀) {t : L[[C]].Term (Empty ⊕ Fin 0)}
    (ht : t ∈ closedTermsIn φ) :
    ∃ c ∈ limitSupport P hμ hκμ hσ₀,
      (equal (L.con c).term t : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀ := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hφ
  obtain ⟨c, hc, heq⟩ :=
    (chainStep_spec P hμ hκμ (baseConst P hσ₀) (chain P hμ hκμ hσ₀ n)).2.2.2.2.2.2.2.2.2.2 t
      (Set.mem_insert_of_mem _ (Set.mem_union_left _
        (Set.mem_iUnion.mpr ⟨φ, Set.mem_iUnion.mpr ⟨hn, ht⟩⟩)))
  exact ⟨c, chainSupport_subset_limitSupport P hμ hκμ hσ₀ (n + 1) hc,
    chainTheory_subset_limitTheory P hμ hκμ hσ₀ (n + 1) heq⟩

/-- Left-hand substitution in a positive equality in `limitTheory`. -/
theorem limitTheory_eq_subst_left {u₁ u₂ : L[[C]].Term (Empty ⊕ Fin 0)} {c : C}
    (hu : (equal u₁ u₂ : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀)
    (hcu : (equal (L.con c).term u₁ : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀) :
    (equal (L.con c).term u₂ : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀ := by
  have hres := limitTheory_eq_subst_single P hμ hκμ hσ₀ hu
    (tmplEqLeft_mem u₁ u₂) (by rw [inst_tmplEqLeft]; exact hu) hcu
  rwa [inst_tmplEqLeft] at hres

/-- Right-hand substitution in a positive equality in `limitTheory`. -/
theorem limitTheory_eq_subst_right {u₁ u₂ : L[[C]].Term (Empty ⊕ Fin 0)} {c : C}
    (hu : (equal u₁ u₂ : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀)
    (hcu : (equal (L.con c).term u₂ : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀) :
    (equal u₁ (L.con c).term : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀ := by
  have hres := limitTheory_eq_subst_single P hμ hκμ hσ₀ hu
    (tmplEqRight_mem u₁ u₂) (by rw [inst_tmplEqRight]; exact hu) hcu
  rwa [inst_tmplEqRight] at hres

/-- Left-hand substitution in a negated equality in `limitTheory`. -/
theorem limitTheory_not_eq_subst_left {u₁ u₂ : L[[C]].Term (Empty ⊕ Fin 0)} {c : C}
    (hu : (equal u₁ u₂ : L[[C]].SentenceInf ι).not ∈ limitTheory P hμ hκμ hσ₀)
    (hcu : (equal (L.con c).term u₁ : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀) :
    (equal (L.con c).term u₂ : L[[C]].SentenceInf ι).not ∈ limitTheory P hμ hκμ hσ₀ := by
  have hres := limitTheory_eq_subst_single P hμ hκμ hσ₀ hu
    (not_tmplEqLeft_mem u₁ u₂) (by rw [inst_not_eq, inst_tmplEqLeft]; exact hu) hcu
  rwa [inst_not_eq, inst_tmplEqLeft] at hres

/-- Right-hand substitution in a negated equality in `limitTheory`. -/
theorem limitTheory_not_eq_subst_right {u₁ u₂ : L[[C]].Term (Empty ⊕ Fin 0)} {c : C}
    (hu : (equal u₁ u₂ : L[[C]].SentenceInf ι).not ∈ limitTheory P hμ hκμ hσ₀)
    (hcu : (equal (L.con c).term u₂ : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀) :
    (equal u₁ (L.con c).term : L[[C]].SentenceInf ι).not ∈ limitTheory P hμ hκμ hσ₀ := by
  have hres := limitTheory_eq_subst_single P hμ hκμ hσ₀ hu
    (not_tmplEqRight_mem u₁ u₂) (by rw [inst_not_eq, inst_tmplEqRight]; exact hu) hcu
  rwa [inst_not_eq, inst_tmplEqRight] at hres

/-- Reflexivity `(c = c) ∈ limitTheory` for every constant `c ∈ limitSupport`. -/
theorem limitTheory_eq_refl {c : C} (hc : c ∈ limitSupport P hμ hκμ hσ₀) :
    (equal (L.con c).term (L.con c).term : L[[C]].SentenceInf ι) ∈
      limitTheory P hμ hκμ hσ₀ := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hc
  obtain ⟨d, _, hdc⟩ :=
    (chainStep_spec P hμ hκμ (baseConst P hσ₀) (chain P hμ hκμ hσ₀ n)).2.2.2.2.2.2.2.2.2.2
      (L.con c).term (Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨c, Or.inl hn, rfl⟩))
  have hdc_lim := chainTheory_subset_limitTheory P hμ hκμ hσ₀ (n + 1) hdc
  exact limitTheory_eq_subst_left P hμ hκμ hσ₀ hdc_lim
    (limitTheory_eq_symm P hμ hκμ hσ₀ hdc_lim)

/-- Transitivity of constant equality in `limitTheory`. -/
theorem limitTheory_eq_trans {c d e : C}
    (hcd : (equal (L.con c).term (L.con d).term : L[[C]].SentenceInf ι) ∈
      limitTheory P hμ hκμ hσ₀)
    (hde : (equal (L.con d).term (L.con e).term : L[[C]].SentenceInf ι) ∈
      limitTheory P hμ hκμ hσ₀) :
    (equal (L.con c).term (L.con e).term : L[[C]].SentenceInf ι) ∈
      limitTheory P hμ hκμ hσ₀ :=
  limitTheory_eq_subst_left P hμ hκμ hσ₀ hde hcd

private theorem limitTheory_finset_arg_subst {l : ℕ}
    (F : (Fin l → L[[C]].Term (Empty ⊕ Fin 0)) → L[[C]].SentenceInf ι)
    (tmpl : (Fin l → L[[C]].Term (Empty ⊕ Fin 0)) → Fin l →
      L[[C]].BoundedFormulaInf ι Empty 1)
    (htmpl_mem : ∀ u j, tmpl u j ∈ atomicTemplates (F u))
    (htmpl_inst : ∀ u j s, (tmpl u j).inst s = F (Function.update u j s))
    {ts : Fin l → L[[C]].Term (Empty ⊕ Fin 0)} {c' : Fin l → C}
    (h : F ts ∈ limitTheory P hμ hκμ hσ₀)
    (hc' : ∀ i, (equal (L.con (c' i)).term (ts i) : L[[C]].SentenceInf ι) ∈
      limitTheory P hμ hκμ hσ₀) :
    F (fun i ↦ (L.con (c' i)).term) ∈ limitTheory P hμ hκμ hσ₀ := by
  classical
  have key : ∀ A : Finset (Fin l),
      F (fun i ↦ if i ∈ A then (L.con (c' i)).term else ts i) ∈ limitTheory P hμ hκμ hσ₀ := by
    intro A; induction A using Finset.induction_on with
    | empty => simpa using h
    | insert j A hj ih =>
      let u : Fin l → L[[C]].Term (Empty ⊕ Fin 0) :=
        fun i ↦ if i ∈ A then (L.con (c' i)).term else ts i
      have huj : u j = ts j := by dsimp [u]; simp [hj]
      have hres := limitTheory_eq_subst_single P hμ hκμ hσ₀ ih (htmpl_mem u j)
        (by rw [htmpl_inst, ← huj, Function.update_eq_self]; exact ih) (hc' j)
      rw [htmpl_inst] at hres
      convert hres using 2; funext i; rcases eq_or_ne i j with rfl | hij <;> simp [*, u]
  simpa using key Finset.univ

/-- Multi-argument constant substitution under a function symbol in `limitTheory`. -/
theorem limitTheory_equal_func_subst {a : L[[C]].Term (Empty ⊕ Fin 0)} {l : ℕ}
    {f : L[[C]].Functions l} {ts : Fin l → L[[C]].Term (Empty ⊕ Fin 0)} {c' : Fin l → C}
    (h : (equal a (Term.func f ts) : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀)
    (hc' : ∀ i, (equal (L.con (c' i)).term (ts i) : L[[C]].SentenceInf ι) ∈
      limitTheory P hμ hκμ hσ₀) :
    (equal a (Term.func f fun i ↦ (L.con (c' i)).term) : L[[C]].SentenceInf ι) ∈
      limitTheory P hμ hκμ hσ₀ :=
  limitTheory_finset_arg_subst P hμ hκμ hσ₀ (fun u ↦ equal a (Term.func f u))
    (tmplEqFuncArg a f) (fun u j ↦ tmplEqFuncArg_mem a f u j)
    (fun u j s ↦ inst_tmplEqFuncArg a f u j s) h hc'

/-- Multi-argument constant substitution under a positive relation symbol in `limitTheory`. -/
theorem limitTheory_rel_subst {l : ℕ} {R : L[[C]].Relations l}
    {ts : Fin l → L[[C]].Term (Empty ⊕ Fin 0)} {c' : Fin l → C}
    (h : (rel R ts : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀)
    (hc' : ∀ i, (equal (L.con (c' i)).term (ts i) : L[[C]].SentenceInf ι) ∈
      limitTheory P hμ hκμ hσ₀) :
    (rel R fun i ↦ (L.con (c' i)).term : L[[C]].SentenceInf ι) ∈
      limitTheory P hμ hκμ hσ₀ :=
  limitTheory_finset_arg_subst P hμ hκμ hσ₀ (fun u ↦ rel R u) (tmplRelArg R)
    (fun u j ↦ tmplRelArg_mem R u j) (fun u j s ↦ inst_tmplRelArg R u j s) h hc'

/-- Multi-argument constant substitution under a negated relation symbol in `limitTheory`. -/
theorem limitTheory_not_rel_subst {l : ℕ} {R : L[[C]].Relations l}
    {ts : Fin l → L[[C]].Term (Empty ⊕ Fin 0)} {c' : Fin l → C}
    (h : (rel R ts : L[[C]].SentenceInf ι).not ∈ limitTheory P hμ hκμ hσ₀)
    (hc' : ∀ i, (equal (L.con (c' i)).term (ts i) : L[[C]].SentenceInf ι) ∈
      limitTheory P hμ hκμ hσ₀) :
    (rel R fun i ↦ (L.con (c' i)).term : L[[C]].SentenceInf ι).not ∈
      limitTheory P hμ hκμ hσ₀ :=
  limitTheory_finset_arg_subst P hμ hκμ hσ₀ (fun u ↦ (rel R u).not)
    (fun u j ↦ (tmplRelArg R u j).not) (fun u j ↦ not_tmplRelArg_mem R u j)
    (fun u j s ↦ by rw [inst_not_eq, inst_tmplRelArg]) h hc'

/-- Cardinality of `limitSupport` is bounded by `#limitTheory` via `c ↦ (c = c) ∈ limitTheory`. -/
theorem card_limitSupport_le_limitTheory :
    Cardinal.lift.{max u v uι, uC} #(limitSupport P hμ hκμ hσ₀) ≤
      #(limitTheory P hμ hκμ hσ₀) := by
  let f : ULift.{max u v uι} (limitSupport P hμ hκμ hσ₀) → limitTheory P hμ hκμ hσ₀ :=
    fun c ↦ ⟨equal (L.con c.down.1).term (L.con c.down.1).term,
      limitTheory_eq_refl P hμ hκμ hσ₀ c.down.2⟩
  have hinj : Function.Injective f := fun _ _ h ↦
    ULift.down_injective (Subtype.ext
      (term_con_injective (BoundedFormulaInf.equal.inj (congrArg Subtype.val h)).1))
  simpa only [Cardinal.mk_uLift] using Cardinal.mk_le_of_injective hinj

/-- Equivalence setoid $c \simeq d \iff (c = d) \in \sigma^+$ on `limitSupport`. -/
noncomputable def constSetoid : Setoid (limitSupport P hμ hκμ hσ₀) where
  r c d := (equal (L.con c.1).term (L.con d.1).term : L[[C]].SentenceInf ι) ∈
    limitTheory P hμ hκμ hσ₀
  iseqv :=
    ⟨fun c ↦ limitTheory_eq_refl P hμ hκμ hσ₀ c.2,
     fun h ↦ limitTheory_eq_symm P hμ hκμ hσ₀ h,
     fun h1 h2 ↦ limitTheory_eq_trans P hμ hκμ hσ₀ h1 h2⟩

/-- Definitional unfolding of `constSetoid` relation. -/
theorem constSetoid_r_iff {c d : limitSupport P hμ hκμ hσ₀} :
    (constSetoid P hμ hκμ hσ₀).r c d ↔
      (equal (L.con c.1).term (L.con d.1).term : L[[C]].SentenceInf ι) ∈
        limitTheory P hμ hκμ hσ₀ :=
  Iff.rfl

@[simp]
theorem quotient_constSetoid_eq_iff {c d : limitSupport P hμ hκμ hσ₀} :
    Quotient.mk (constSetoid P hμ hκμ hσ₀) c = Quotient.mk (constSetoid P hμ hκμ hσ₀) d ↔
      (equal (L.con c.1).term (L.con d.1).term : L[[C]].SentenceInf ι) ∈
        limitTheory P hμ hκμ hσ₀ :=
  Quotient.eq

end ChainConstruction

end Papers.arxiv_2609_26509
