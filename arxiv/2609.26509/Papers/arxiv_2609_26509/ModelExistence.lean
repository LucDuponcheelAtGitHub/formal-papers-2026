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

public import Papers.arxiv_2609_26509.HenkinChain
public import Papers.arxiv_2609_26509.SemanticInstances

/-!
# Model Existence Theorem for $\mathcal{L}_{\kappa\omega}$ Consistency Properties

Completes Theorem 1 (Model Existence Theorem) of `arXiv:2609.26509v2` using the Henkin chain limit
theory `limitTheory` and constant equivalence setoid `constSetoid` constructed in
`Papers.«arxiv-2609.26509».HenkinChain`.

The quotient carrier `TermModel` (`Quotient (constSetoid ...)`) carries a canonical
`L[[C]]`-structure `termModelStructure` whose elements are all named by constants in `C`,
satisfying `#TermModel ≤ #limitTheory` (strictly `< μ` when `ℵ₀ < μ`), the closed-term evaluation
identity `term_eval_eq_const`, and the two-polarity Truth Lemma `realize_of_mem_limitTheory` over
`IsInfFormula κ φ`.

## Main declarations

- `Papers.«arxiv-2609.26509».TermModel`: quotient carrier `Quotient (constSetoid P hμ hκμ hσ₀)`.
- `Papers.«arxiv-2609.26509».termModelStructure`, `termFunMap`, `termRelMap`,
  `term_eval_eq_const`, `card_termModel_le_limitTheory`, `realize_of_mem_limitTheory`:
  canonical `L[[C]]`-structure, closed-term evaluation, cardinality bound, and Truth Lemma.
- `Papers.«arxiv-2609.26509».InfConsistencyProperty.exists_named_model_of_mem`,
  `exists_model_of_mem`, `isSatisfiableIn_of_mem`, `exists_reduct_model_of_mem`,
  `isSatisfiableIn_reduct_of_mem`: Model Existence Theorem (Theorem 1) and reduct /
  universe-lifted corollaries.
- `Papers.«arxiv-2609.26509».InfConsistencyProperty.natSatisfiableWitness_zero_ne_one_model`:
  concrete non-vacuous application to `natSatisfiableWitness`.

## Source correspondence

- Compiled source: `main_1_.tex` (`arXiv:2609.26509v2`)
- Section 2, Theorem 1 (Model Existence Theorem, lines 270–287): `TermModel`,
  `termModelStructure`, `term_eval_eq_const`, `card_termModel_le_limitTheory`,
  `realize_of_mem_limitTheory`, `exists_named_model_of_mem`, `exists_model_of_mem`.
- See `README.md#formalization-notes` for formalization notes on the regularity, `κ ≤ μ`, and
  `C_∞` domain hypotheses in Theorem 1.
-/

public section

universe u v uι uκ uC uμ w

namespace Papers.arxiv_2609_26509

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaInf Cardinal

/-! ### Quotient Term Model and Closed-Term Evaluation -/

section TermModel

variable {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}} {C : Type uC}
  {μ : Cardinal.{uμ}} (P : InfConsistencyProperty L ι κ C μ)
  (hμ : μ.IsRegular) (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
  {σ₀ : L[[C]].TheoryInf ι} (hσ₀ : σ₀ ∈ P)

/-- The Henkin quotient carrier `C_∞ / ~` for the limit theory `limitTheory P hμ hκμ hσ₀`. -/
abbrev TermModel : Type uC :=
  Quotient (constSetoid P hμ hκμ hσ₀)

/-- Function interpretation on `TermModel`: chooses a representative tuple `(c' i)` and constant
`d` with `(d = f(c' 1, ..., c' l)) ∈ σ⁺`, falling back to `baseConst`. -/
noncomputable def termFunMap {l : ℕ} (f : L[[C]].Functions l)
    (x : Fin l → TermModel P hμ hκμ hσ₀) : TermModel P hμ hκμ hσ₀ := by
  classical
  exact if h : ∃ (c' : Fin l → limitSupport P hμ hκμ hσ₀) (d : limitSupport P hμ hκμ hσ₀),
      (∀ i, Quotient.mk (constSetoid P hμ hκμ hσ₀) (c' i) = x i) ∧
      (equal (L.con d.1).term (Term.func f fun i ↦ (L.con (c' i).1).term) :
        L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀
    then Quotient.mk (constSetoid P hμ hκμ hσ₀) h.choose_spec.choose
    else Quotient.mk (constSetoid P hμ hκμ hσ₀)
      ⟨baseConst P hσ₀, baseConst_mem_limitSupport P hμ hκμ hσ₀⟩

/-- Relation interpretation on `TermModel`: `R(x_1, ..., x_l)` holds iff `R(c' 1, ..., c' l) ∈ σ⁺`
for some representatives `c' i` of `x i`. -/
def termRelMap {l : ℕ} (R : L[[C]].Relations l)
    (x : Fin l → TermModel P hμ hκμ hσ₀) : Prop :=
  ∃ c' : Fin l → limitSupport P hμ hκμ hσ₀,
    (∀ i, Quotient.mk (constSetoid P hμ hκμ hσ₀) (c' i) = x i) ∧
    (rel R fun i ↦ (L.con (c' i).1).term : L[[C]].SentenceInf ι) ∈
      limitTheory P hμ hκμ hσ₀

/-- Definitional unfolding of `termRelMap`. -/
theorem termRelMap_def {l : ℕ} (R : L[[C]].Relations l)
    (x : Fin l → TermModel P hμ hκμ hσ₀) :
    termRelMap P hμ hκμ hσ₀ R x ↔
      ∃ c' : Fin l → limitSupport P hμ hκμ hσ₀,
        (∀ i, Quotient.mk (constSetoid P hμ hκμ hσ₀) (c' i) = x i) ∧
        (rel R fun i ↦ (L.con (c' i).1).term : L[[C]].SentenceInf ι) ∈
          limitTheory P hμ hκμ hσ₀ :=
  Iff.rfl

/-- Canonical `L[[C]]`-structure on `TermModel`. -/
@[expose, instance_reducible]
noncomputable def termModelStructure :
    L[[C]].Structure (TermModel P hμ hκμ hσ₀) where
  funMap := termFunMap P hμ hκμ hσ₀
  RelMap := termRelMap P hμ hκμ hσ₀

private theorem termFunMap_eq_mk_of_mem {l : ℕ} (f : L[[C]].Functions l)
    {x : Fin l → TermModel P hμ hκμ hσ₀} {c' : Fin l → limitSupport P hμ hκμ hσ₀}
    {d : limitSupport P hμ hκμ hσ₀}
    (hx : ∀ i, Quotient.mk (constSetoid P hμ hκμ hσ₀) (c' i) = x i)
    (hd : (equal (L.con d.1).term (Term.func f fun i ↦ (L.con (c' i).1).term) :
      L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀) :
    termFunMap P hμ hκμ hσ₀ f x = Quotient.mk (constSetoid P hμ hκμ hσ₀) d := by
  classical
  have hex : ∃ (c' : Fin l → limitSupport P hμ hκμ hσ₀) (d : limitSupport P hμ hκμ hσ₀),
      (∀ i, Quotient.mk (constSetoid P hμ hκμ hσ₀) (c' i) = x i) ∧
      (equal (L.con d.1).term (Term.func f fun i ↦ (L.con (c' i).1).term) :
        L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀ :=
    ⟨c', d, hx, hd⟩
  dsimp [termFunMap]
  simp only [hex, dite_true]
  let c'' := hex.choose
  let d'' := hex.choose_spec.choose
  obtain ⟨hx'', hd''⟩ := hex.choose_spec.choose_spec
  have hcc : ∀ i, (equal (L.con (c' i).1).term (L.con (c'' i).1).term :
      L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀ :=
    fun i ↦ (quotient_constSetoid_eq_iff P hμ hκμ hσ₀).mp ((hx i).trans (hx'' i).symm)
  have hd''_rew := limitTheory_equal_func_subst P hμ hκμ hσ₀ hd'' hcc
  exact (quotient_constSetoid_eq_iff P hμ hκμ hσ₀).mpr
    (limitTheory_eq_subst_right P hμ hκμ hσ₀ hd''_rew hd)

private theorem con_eq_mk (c : limitSupport P hμ hκμ hσ₀) :
    let : L[[C]].Structure (TermModel P hμ hκμ hσ₀) := termModelStructure P hμ hκμ hσ₀
    (L.con c.1 : TermModel P hμ hκμ hσ₀) = Quotient.mk (constSetoid P hμ hκμ hσ₀) c := by
  let : L[[C]].Structure (TermModel P hμ hκμ hσ₀) := termModelStructure P hμ hκμ hσ₀
  change termFunMap P hμ hκμ hσ₀ (L.con c.1) Fin.elim0 =
    Quotient.mk (constSetoid P hμ hκμ hσ₀) c
  refine termFunMap_eq_mk_of_mem P hμ hκμ hσ₀ (L.con c.1) (c' := Fin.elim0) (d := c)
    (fun i ↦ i.elim0) ?_
  have hcon : (Term.func (L.con c.1) fun i : Fin 0 ↦
      ((L.con ((Fin.elim0 i : limitSupport P hμ hκμ hσ₀).1)).term :
        L[[C]].Term (Empty ⊕ Fin 0))) = (L.con c.1).term := by
    simp only [Constants.term]
    congr 1
    exact funext fun i ↦ i.elim0
  rw [hcon]
  exact limitTheory_eq_refl P hμ hκμ hσ₀ c.2

/-- Closed-term evaluation lemma: if `(d = t) ∈ σ⁺` and `t ∈ closedTermsIn φ` for some
`φ ∈ σ⁺`, then `t` evaluates in `TermModel` to `⟦d⟧`. -/
theorem term_eval_eq_const {φ : L[[C]].SentenceInf ι}
    (hφ : φ ∈ limitTheory P hμ hκμ hσ₀) :
    ∀ {t : L[[C]].Term (Empty ⊕ Fin 0)}, t ∈ closedTermsIn φ →
      ∀ {d : limitSupport P hμ hκμ hσ₀},
        (equal (L.con d.1).term t : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀ →
        let : L[[C]].Structure (TermModel P hμ hκμ hσ₀) := termModelStructure P hμ hκμ hσ₀
        t.realize (Sum.elim Empty.elim default) = Quotient.mk (constSetoid P hμ hκμ hσ₀) d := by
  let : L[[C]].Structure (TermModel P hμ hκμ hσ₀) := termModelStructure P hμ hκμ hσ₀
  intro t
  induction t with
  | var a =>
    intro _ _ _
    rcases a with a | a
    · exact a.elim
    · exact a.elim0
  | func f ts ih =>
    intro ht d hd
    have hts : ∀ i, ts i ∈ closedTermsIn φ := fun i ↦ by
      refine closedTermsIn_subterm_closed φ ht ?_
      rw [termSubterms_func]
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, self_mem_termSubterms _⟩)
    choose c' hc'_mem hc'_eq using fun i ↦
      limitTheory_eq_name_term P hμ hκμ hσ₀ hφ (hts i)
    let c'' : Fin _ → limitSupport P hμ hκμ hσ₀ := fun i ↦ ⟨c' i, hc'_mem i⟩
    have hih : ∀ i, (ts i).realize (Sum.elim Empty.elim default) =
        Quotient.mk (constSetoid P hμ hκμ hσ₀) (c'' i) :=
      fun i ↦ ih i (hts i) (hc'_eq i)
    have hd' := limitTheory_equal_func_subst P hμ hκμ hσ₀ hd hc'_eq
    change termFunMap P hμ hκμ hσ₀ f (fun i ↦ (ts i).realize (Sum.elim Empty.elim default)) =
      Quotient.mk (constSetoid P hμ hκμ hσ₀) d
    simp only [hih]
    exact termFunMap_eq_mk_of_mem P hμ hκμ hσ₀ f (fun _ ↦ rfl) hd'

private theorem term_realize_closedTermsIn {φ : L[[C]].SentenceInf ι}
    (hφ : φ ∈ limitTheory P hμ hκμ hσ₀) {t : L[[C]].Term (Empty ⊕ Fin 0)}
    (ht : t ∈ closedTermsIn φ) :
    let : L[[C]].Structure (TermModel P hμ hκμ hσ₀) := termModelStructure P hμ hκμ hσ₀
    ∃ d : limitSupport P hμ hκμ hσ₀,
      (equal (L.con d.1).term t : L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀ ∧
      t.realize (Sum.elim Empty.elim default) = Quotient.mk (constSetoid P hμ hκμ hσ₀) d := by
  obtain ⟨d, hd_mem, hd_eq⟩ := limitTheory_eq_name_term P hμ hκμ hσ₀ hφ ht
  exact ⟨⟨d, hd_mem⟩, hd_eq, term_eval_eq_const P hμ hκμ hσ₀ hφ ht hd_eq⟩

/-- Cardinality of `TermModel` is at most `#limitSupport`, hence bounded by `#limitTheory`. -/
theorem card_termModel_le_limitTheory :
    Cardinal.lift.{max u v uι, uC} #(TermModel P hμ hκμ hσ₀) ≤
      #(limitTheory P hμ hκμ hσ₀) := by
  have hq : #(TermModel P hμ hκμ hσ₀) ≤ #(limitSupport P hμ hκμ hσ₀) :=
    Cardinal.mk_quotient_le
  exact (Cardinal.lift_le.{max u v uι, uC}.mpr hq).trans
    (card_limitSupport_le_limitTheory P hμ hκμ hσ₀)

/-- Cardinality of `TermModel` is strictly less than `μ` whenever `μ` is uncountable. -/
theorem card_termModel_lt (hμ_uncount : (ℵ₀ : Cardinal.{uμ}) < μ) :
    Cardinal.lift.{uμ, uC} #(TermModel P hμ hκμ hσ₀) < Cardinal.lift.{uC, uμ} μ :=
  (Cardinal.lift_le.{uμ, uC}.mpr Cardinal.mk_quotient_le).trans_lt
    (limitSupport_card_lt P hμ hκμ hσ₀ hμ_uncount)

end TermModel

/-! ### Two-Polarity Truth Lemma -/

section TruthLemma

variable {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}} {C : Type uC}
  {μ : Cardinal.{uμ}} (P : InfConsistencyProperty L ι κ C μ)
  (hμ : μ.IsRegular) (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
  {σ₀ : L[[C]].TheoryInf ι} (hσ₀ : σ₀ ∈ P)

private theorem truth_atomic_equal {m : ℕ} (t₁ t₂ : L[[C]].Term (Empty ⊕ Fin m))
    (c : Fin m → limitSupport P hμ hκμ hσ₀) :
    let : L[[C]].Structure (TermModel P hμ hκμ hσ₀) := termModelStructure P hμ hκμ hσ₀
    (substBounds (fun i ↦ (L.con (c i).1).term)
        (equal t₁ t₂ : L[[C]].BoundedFormulaInf ι Empty m) ∈ limitTheory P hμ hκμ hσ₀ →
      (equal t₁ t₂ : L[[C]].BoundedFormulaInf ι Empty m).Realize Empty.elim
        fun i ↦ Quotient.mk (constSetoid P hμ hκμ hσ₀) (c i)) ∧
    ((substBounds (fun i ↦ (L.con (c i).1).term)
        (equal t₁ t₂ : L[[C]].BoundedFormulaInf ι Empty m)).not ∈ limitTheory P hμ hκμ hσ₀ →
      ¬ (equal t₁ t₂ : L[[C]].BoundedFormulaInf ι Empty m).Realize Empty.elim
        fun i ↦ Quotient.mk (constSetoid P hμ hκμ hσ₀) (c i)) := by
  let : L[[C]].Structure (TermModel P hμ hκμ hσ₀) := termModelStructure P hμ hκμ hσ₀
  let σc : Fin m → L[[C]].Term (Empty ⊕ Fin 0) := fun i ↦ (L.con (c i).1).term
  let u₁ := t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σc)
  let u₂ := t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σc)
  have hreal : BoundedFormulaInf.Realize (M := TermModel P hμ hκμ hσ₀)
        (equal u₁ u₂ : L[[C]].SentenceInf ι) Empty.elim default ↔
      (equal t₁ t₂ : L[[C]].BoundedFormulaInf ι Empty m).Realize Empty.elim
        fun i ↦ Quotient.mk (constSetoid P hμ hκμ hσ₀) (c i) := by
    have hsub := BoundedFormulaInf.realize_substBounds (M := TermModel P hμ hκμ hσ₀)
      σc (equal t₁ t₂ : L[[C]].BoundedFormulaInf ι Empty m) Empty.elim default
    simp only [substBounds_equal] at hsub
    rw [hsub]
    simp only [σc, Term.realize_constants, con_eq_mk]
  constructor
  · intro h
    rw [substBounds_equal] at h
    have hu₁ : u₁ ∈ closedTermsIn (equal u₁ u₂ : L[[C]].SentenceInf ι) := by
      rw [closedTermsIn_equal_zero]; exact Or.inl (self_mem_termSubterms _)
    have hu₂ : u₂ ∈ closedTermsIn (equal u₁ u₂ : L[[C]].SentenceInf ι) := by
      rw [closedTermsIn_equal_zero]; exact Or.inr (self_mem_termSubterms _)
    obtain ⟨d₁, hd₁_eq, hd₁_real⟩ := term_realize_closedTermsIn P hμ hκμ hσ₀ h hu₁
    obtain ⟨d₂, hd₂_eq, hd₂_real⟩ := term_realize_closedTermsIn P hμ hκμ hσ₀ h hu₂
    have h1 := limitTheory_eq_subst_left P hμ hκμ hσ₀ h hd₁_eq
    have h2 := limitTheory_eq_subst_right P hμ hκμ hσ₀ h1 hd₂_eq
    rw [← hreal, realize_equal, hd₁_real, hd₂_real]
    exact (quotient_constSetoid_eq_iff P hμ hκμ hσ₀).mpr h2
  · intro h hr
    rw [substBounds_equal] at h
    have hu₁ : u₁ ∈ closedTermsIn (equal u₁ u₂ : L[[C]].SentenceInf ι).not := by
      rw [closedTermsIn_not, closedTermsIn_equal_zero]; exact Or.inl (self_mem_termSubterms _)
    have hu₂ : u₂ ∈ closedTermsIn (equal u₁ u₂ : L[[C]].SentenceInf ι).not := by
      rw [closedTermsIn_not, closedTermsIn_equal_zero]; exact Or.inr (self_mem_termSubterms _)
    obtain ⟨d₁, hd₁_eq, hd₁_real⟩ := term_realize_closedTermsIn P hμ hκμ hσ₀ h hu₁
    obtain ⟨d₂, hd₂_eq, hd₂_real⟩ := term_realize_closedTermsIn P hμ hκμ hσ₀ h hu₂
    have heq : (equal (L.con d₁.1).term (L.con d₂.1).term : L[[C]].SentenceInf ι) ∈
        limitTheory P hμ hκμ hσ₀ := by
      rw [← hreal, realize_equal, hd₁_real, hd₂_real] at hr
      exact (quotient_constSetoid_eq_iff P hμ hκμ hσ₀).mp hr
    have h1 := limitTheory_not_eq_subst_left P hμ hκμ hσ₀ h hd₁_eq
    have h2 := limitTheory_not_eq_subst_right P hμ hκμ hσ₀ h1 hd₂_eq
    exact limitTheory_no_contradiction P hμ hκμ hσ₀ heq h2

private theorem truth_atomic_rel {m l : ℕ} (R : L[[C]].Relations l)
    (ts : Fin l → L[[C]].Term (Empty ⊕ Fin m)) (c : Fin m → limitSupport P hμ hκμ hσ₀) :
    let : L[[C]].Structure (TermModel P hμ hκμ hσ₀) := termModelStructure P hμ hκμ hσ₀
    (substBounds (fun i ↦ (L.con (c i).1).term) (rel R ts : L[[C]].BoundedFormulaInf ι Empty m) ∈
        limitTheory P hμ hκμ hσ₀ →
      (rel R ts : L[[C]].BoundedFormulaInf ι Empty m).Realize Empty.elim
        fun i ↦ Quotient.mk (constSetoid P hμ hκμ hσ₀) (c i)) ∧
    ((substBounds (fun i ↦ (L.con (c i).1).term)
        (rel R ts : L[[C]].BoundedFormulaInf ι Empty m)).not ∈ limitTheory P hμ hκμ hσ₀ →
      ¬ (rel R ts : L[[C]].BoundedFormulaInf ι Empty m).Realize Empty.elim
        fun i ↦ Quotient.mk (constSetoid P hμ hκμ hσ₀) (c i)) := by
  let : L[[C]].Structure (TermModel P hμ hκμ hσ₀) := termModelStructure P hμ hκμ hσ₀
  let σc : Fin m → L[[C]].Term (Empty ⊕ Fin 0) := fun i ↦ (L.con (c i).1).term
  let ts' : Fin l → L[[C]].Term (Empty ⊕ Fin 0) :=
    fun j ↦ (ts j).subst (Sum.elim (Term.var ∘ Sum.inl) σc)
  have hreal : BoundedFormulaInf.Realize (M := TermModel P hμ hκμ hσ₀)
        (rel R ts' : L[[C]].SentenceInf ι) Empty.elim default ↔
      (rel R ts : L[[C]].BoundedFormulaInf ι Empty m).Realize Empty.elim
        fun i ↦ Quotient.mk (constSetoid P hμ hκμ hσ₀) (c i) := by
    have hsub := BoundedFormulaInf.realize_substBounds (M := TermModel P hμ hκμ hσ₀)
      σc (rel R ts : L[[C]].BoundedFormulaInf ι Empty m) Empty.elim default
    simp only [substBounds_rel] at hsub
    rw [hsub]
    simp only [σc, Term.realize_constants, con_eq_mk]
  constructor
  · intro h
    rw [substBounds_rel] at h
    have hts : ∀ j, ts' j ∈ closedTermsIn (rel R ts' : L[[C]].SentenceInf ι) := fun j ↦ by
      rw [closedTermsIn_rel_zero]; exact Set.mem_iUnion.mpr ⟨j, self_mem_termSubterms _⟩
    choose d' hd'_mem hd'_eq using fun j ↦
      limitTheory_eq_name_term P hμ hκμ hσ₀ h (hts j)
    let d'' : Fin l → limitSupport P hμ hκμ hσ₀ := fun j ↦ ⟨d' j, hd'_mem j⟩
    have hrel_mem := limitTheory_rel_subst P hμ hκμ hσ₀ h hd'_eq
    rw [← hreal, realize_rel]
    refine ⟨d'', fun j ↦ ?_, hrel_mem⟩
    exact (term_eval_eq_const P hμ hκμ hσ₀ h (hts j) (hd'_eq j)).symm
  · intro h hr
    rw [substBounds_rel] at h
    have hts : ∀ j, ts' j ∈ closedTermsIn (rel R ts' : L[[C]].SentenceInf ι).not := fun j ↦ by
      rw [closedTermsIn_not, closedTermsIn_rel_zero]
      exact Set.mem_iUnion.mpr ⟨j, self_mem_termSubterms _⟩
    choose d' hd'_mem hd'_eq using fun j ↦
      limitTheory_eq_name_term P hμ hκμ hσ₀ h (hts j)
    let d'' : Fin l → limitSupport P hμ hκμ hσ₀ := fun j ↦ ⟨d' j, hd'_mem j⟩
    rw [← hreal, realize_rel] at hr
    obtain ⟨c', hc'_mk, hc'_rel⟩ := hr
    have hc'_eq : ∀ j, (equal (L.con (c' j).1).term (ts' j) : L[[C]].SentenceInf ι) ∈
        limitTheory P hμ hκμ hσ₀ := by
      intro j
      have hcd : (equal (L.con (c' j).1).term (L.con (d'' j).1).term :
          L[[C]].SentenceInf ι) ∈ limitTheory P hμ hκμ hσ₀ :=
        (quotient_constSetoid_eq_iff P hμ hκμ hσ₀).mp
          ((hc'_mk j).trans (term_eval_eq_const P hμ hκμ hσ₀ h (hts j) (hd'_eq j)))
      exact limitTheory_eq_subst_left P hμ hκμ hσ₀ (hd'_eq j) hcd
    have hnot_rel := limitTheory_not_rel_subst P hμ hκμ hσ₀ h hc'_eq
    exact limitTheory_no_contradiction P hμ hκμ hσ₀ hc'_rel hnot_rel

private theorem truth_lemma :
    ∀ {n : ℕ} {φ : L[[C]].BoundedFormulaInf ι Empty n},
      IsInfFormula κ φ →
      ∀ c : Fin n → limitSupport P hμ hκμ hσ₀,
        let : L[[C]].Structure (TermModel P hμ hκμ hσ₀) := termModelStructure P hμ hκμ hσ₀
        (substBounds (fun i ↦ (L.con (c i).1).term) φ ∈ limitTheory P hμ hκμ hσ₀ →
          φ.Realize Empty.elim fun i ↦ Quotient.mk (constSetoid P hμ hκμ hσ₀) (c i)) ∧
        ((substBounds (fun i ↦ (L.con (c i).1).term) φ).not ∈ limitTheory P hμ hκμ hσ₀ →
          ¬ φ.Realize Empty.elim fun i ↦ Quotient.mk (constSetoid P hμ hκμ hσ₀) (c i)) := by
  let : L[[C]].Structure (TermModel P hμ hκμ hσ₀) := termModelStructure P hμ hκμ hσ₀
  have hterm {n : ℕ} (c : Fin n → limitSupport P hμ hκμ hσ₀)
      (d : limitSupport P hμ hκμ hσ₀) :
      (fun i ↦ (L.con (Fin.snoc (α := fun _ ↦ limitSupport P hμ hκμ hσ₀) c d i).1).term :
        _ → L[[C]].Term (Empty ⊕ Fin 0)) =
        Fin.snoc (fun i ↦ (L.con (c i).1).term) (L.con d.1).term :=
    Fin.comp_snoc (fun k : limitSupport P hμ hκμ hσ₀ ↦ (L.con k.1).term) c d
  have hsnoc {n : ℕ} (c : Fin n → limitSupport P hμ hκμ hσ₀)
      (d : limitSupport P hμ hκμ hσ₀) :
      (fun i ↦ Quotient.mk (constSetoid P hμ hκμ hσ₀)
        (Fin.snoc (α := fun _ ↦ limitSupport P hμ hκμ hσ₀) c d i)) =
        Fin.snoc (fun i ↦ Quotient.mk (constSetoid P hμ hκμ hσ₀) (c i))
          (Quotient.mk (constSetoid P hμ hκμ hσ₀) d) :=
    Fin.comp_snoc (Quotient.mk (constSetoid P hμ hκμ hσ₀)) c d
  intro n φ hφ
  induction hφ with
  | equal t₁ t₂ => exact fun c ↦ truth_atomic_equal P hμ hκμ hσ₀ t₁ t₂ c
  | rel R ts => exact fun c ↦ truth_atomic_rel P hμ hκμ hσ₀ R ts c
  | not _ ih =>
    intro c
    simp only [substBounds_not, realize_not]
    refine ⟨fun h ↦ (ih c).2 h, fun h hn ↦ ?_⟩
    have hmv := limitTheory_not P hμ hκμ hσ₀ h
    rw [moveNeg_not] at hmv
    exact hn ((ih c).1 hmv)
  | @all n φ _ ih =>
    intro c
    simp only [substBounds_all, realize_all]
    refine ⟨fun h y ↦ ?_, fun h hall ↦ ?_⟩
    · obtain ⟨d, rfl⟩ := Quotient.mk_surjective y
      have hinst := limitTheory_all P hμ hκμ hσ₀ h d.2
      rw [inst_substBounds_liftSubst, ← hterm] at hinst
      have hd := (ih (Fin.snoc c d)).1 hinst
      rwa [hsnoc] at hd
    · have hmv := limitTheory_not P hμ hκμ hσ₀ h
      rw [moveNeg_all] at hmv
      obtain ⟨d, hd_mem, hd_inst⟩ := limitTheory_ex P hμ hκμ hσ₀ hmv
      rw [inst_def, substBounds_not, ← inst_def, inst_substBounds_liftSubst] at hd_inst
      let d' : limitSupport P hμ hκμ hσ₀ := ⟨d, hd_mem⟩
      rw [← hterm c d'] at hd_inst
      have hn := (ih (Fin.snoc c d')).2 hd_inst
      rw [hsnoc] at hn
      exact hn (hall _)
  | iSup _ _ ih =>
    intro c
    simp only [substBounds_iSup, realize_iSup]
    refine ⟨fun h ↦ ?_, fun h ⟨i, hi⟩ ↦ ?_⟩
    · obtain ⟨i, hi⟩ := limitTheory_iSup P hμ hκμ hσ₀ h
      exact ⟨i, (ih i c).1 hi⟩
    · have hmv := limitTheory_not P hμ hκμ hσ₀ h
      rw [moveNeg_iSup] at hmv
      exact (ih i c).2 (limitTheory_iInf P hμ hκμ hσ₀ hmv i) hi
  | iInf _ _ ih =>
    intro c
    simp only [substBounds_iInf, realize_iInf]
    refine ⟨fun h i ↦ (ih i c).1 (limitTheory_iInf P hμ hκμ hσ₀ h i), fun h hall ↦ ?_⟩
    have hmv := limitTheory_not P hμ hκμ hσ₀ h
    rw [moveNeg_iInf] at hmv
    obtain ⟨i, hi⟩ := limitTheory_iSup P hμ hκμ hσ₀ hmv
    exact (ih i c).2 hi (hall i)

/-- Two-polarity Truth Lemma: every sentence in `limitTheory` is realized in `TermModel`. -/
theorem realize_of_mem_limitTheory {φ : L[[C]].SentenceInf ι}
    (hφ : φ ∈ limitTheory P hμ hκμ hσ₀) :
    let : L[[C]].Structure (TermModel P hμ hκμ hσ₀) := termModelStructure P hμ hκμ hσ₀
    SentenceInf.Realize φ (TermModel P hμ hκμ hσ₀) := by
  let : L[[C]].Structure (TermModel P hμ hκμ hσ₀) := termModelStructure P hμ hκμ hσ₀
  have hφ' : substBounds
      (fun i : Fin 0 ↦ (L.con (Fin.elim0 i : limitSupport P hμ hκμ hσ₀).1).term) φ ∈
        limitTheory P hμ hκμ hσ₀ := by
    rwa [Subsingleton.elim
        (fun i : Fin 0 ↦ (L.con (Fin.elim0 i : limitSupport P hμ hκμ hσ₀).1).term)
        fun i ↦ Term.var (Sum.inr i),
      substBounds_var]
  have hreal := (truth_lemma P hμ hκμ hσ₀ (limitTheory_isInf P hμ hκμ hσ₀ hφ) Fin.elim0).1 hφ'
  rw [SentenceInf.realize_def, FormulaInf.realize_def,
    Subsingleton.elim (default : Fin 0 → TermModel P hμ hκμ hσ₀)
      fun i ↦ Quotient.mk (constSetoid P hμ hκμ hσ₀) (Fin.elim0 i)]
  exact hreal

end TruthLemma

/-! ### Model Existence Theorem (Theorem 1) and Corollaries -/

namespace InfConsistencyProperty

section ModelExistence

/-- Model existence with surjective constant interpretation: every member `σ ∈ P` of an infinitary
consistency property has a nonempty `L[[C]]`-model in `Type uC` whose elements are all named by
constants in `C`, provided `μ` is regular and `κ ≤ μ`. -/
theorem exists_named_model_of_mem {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} (P : InfConsistencyProperty L ι κ C μ)
    (hμ : μ.IsRegular) (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    {σ : L[[C]].TheoryInf ι} (hσ : σ ∈ P) :
    ∃ (M : Type uC) (_ : L[[C]].Structure M),
      Nonempty M ∧ (Function.Surjective fun c : C ↦ (L.con c : M)) ∧ σ.Model M := by
  let : L[[C]].Structure (TermModel P hμ hκμ hσ) := termModelStructure P hμ hκμ hσ
  have hne : Nonempty (TermModel P hμ hκμ hσ) :=
    ⟨Quotient.mk (constSetoid P hμ hκμ hσ)
      ⟨baseConst P hσ, baseConst_mem_limitSupport P hμ hκμ hσ⟩⟩
  refine ⟨TermModel P hμ hκμ hσ, inferInstance, hne, fun x ↦ ?_,
    (TheoryInf.model_iff).mpr fun φ hφ ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := Quotient.mk_surjective x
    exact ⟨c.1, con_eq_mk P hμ hκμ hσ c⟩
  · exact realize_of_mem_limitTheory P hμ hκμ hσ (subset_limitTheory P hμ hκμ hσ hφ)

/-- Model Existence Theorem (Theorem 1): every member `σ ∈ P` of an infinitary
consistency property has a nonempty `L[[C]]`-model in `Type uC`, provided `μ` is regular and
`κ ≤ μ`. -/
theorem exists_model_of_mem {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} (P : InfConsistencyProperty L ι κ C μ)
    (hμ : μ.IsRegular) (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    {σ : L[[C]].TheoryInf ι} (hσ : σ ∈ P) :
    ∃ (M : Type uC) (_ : L[[C]].Structure M), Nonempty M ∧ σ.Model M := by
  obtain ⟨M, S, hne, _, hM⟩ := P.exists_named_model_of_mem hμ hκμ hσ
  exact ⟨M, S, hne, hM⟩

/-- Universe-lifted satisfiability of any member `σ ∈ P` when `μ` is regular and `κ ≤ μ`. -/
theorem isSatisfiableIn_of_mem {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} (P : InfConsistencyProperty L ι κ C μ)
    (hμ : μ.IsRegular) (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    {σ : L[[C]].TheoryInf ι} (hσ : σ ∈ P) :
    σ.IsSatisfiableIn.{max u uC, v, uι, max uC w} := by
  obtain ⟨M, _, hne, hM⟩ := P.exists_model_of_mem hμ hκμ hσ
  exact hM.isSatisfiableIn_ulift

/-- Reduct model existence for any `L`-theory whose image under `L.lhomWithConstants C` lies in
a member `σ ∈ P` of an infinitary consistency property, when `μ` is regular and `κ ≤ μ`. -/
theorem exists_reduct_model_of_mem {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} (P : InfConsistencyProperty L ι κ C μ)
    (hμ : μ.IsRegular) (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    {Δ : L.TheoryInf ι} {σ : L[[C]].TheoryInf ι}
    (hΔ : (L.lhomWithConstants C).onBoundedFormulaInf '' Δ ⊆ σ) (hσ : σ ∈ P) :
    ∃ (M : Type uC) (_ : L.Structure M), Nonempty M ∧ Δ.Model M := by
  obtain ⟨M, _, hne, hM⟩ := P.exists_model_of_mem hμ hκμ hσ
  let : L.Structure M := (L.lhomWithConstants C).reduct M
  refine ⟨M, inferInstance, hne, (TheoryInf.model_iff).mpr fun φ hφ ↦ ?_⟩
  exact (LHom.realize_sentenceInf_onBoundedFormulaInf (L.lhomWithConstants C) φ).mp
    (hM.realize_of_mem (hΔ ⟨φ, hφ, rfl⟩))

/-- Universe-lifted satisfiability for any `L`-theory whose image under `L.lhomWithConstants C`
lies in a member `σ ∈ P` of an infinitary consistency property, when `μ` is regular and
`κ ≤ μ`. -/
theorem isSatisfiableIn_reduct_of_mem {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} (P : InfConsistencyProperty L ι κ C μ)
    (hμ : μ.IsRegular) (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    {Δ : L.TheoryInf ι} {σ : L[[C]].TheoryInf ι}
    (hΔ : (L.lhomWithConstants C).onBoundedFormulaInf '' Δ ⊆ σ) (hσ : σ ∈ P) :
    Δ.IsSatisfiableIn.{u, v, uι, max uC w} := by
  obtain ⟨M, _, hne, hM⟩ := P.exists_reduct_model_of_mem hμ hκμ hΔ hσ
  exact hM.isSatisfiableIn_ulift

/-- Concrete non-vacuous application of `exists_model_of_mem` to `natSatisfiableWitness` and
`mem_natSatisfiableWitness_zero_ne_one`. -/
theorem natSatisfiableWitness_zero_ne_one_model :
    ∃ (M : Type 0) (_ : Language.empty[[ℕ]].Structure M),
      Nonempty M ∧
      ({(BoundedFormulaInf.equal (Language.empty.con 0).term
          (Language.empty.con 1).term :
          Language.empty[[ℕ]].SentenceInf ℕ).not} :
        Language.empty[[ℕ]].TheoryInf ℕ).Model M :=
  natSatisfiableWitness.exists_model_of_mem Cardinal.isRegular_aleph0 le_rfl
    mem_natSatisfiableWitness_zero_ne_one

end ModelExistence

end InfConsistencyProperty

end Papers.arxiv_2609_26509
