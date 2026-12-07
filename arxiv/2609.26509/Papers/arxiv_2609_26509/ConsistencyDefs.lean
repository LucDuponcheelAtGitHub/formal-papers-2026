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

public import Mathlib.Basic.SetLike.Basic
public import Papers.arxiv_2609_26509.SyntaxSupport

/-!
# Infinitary Consistency Properties `(c1)`–`(c9)` and Structural Predicates

Defines the paper's $\mu$-sized infinitary consistency properties `InfConsistencyProperty` over
$\mathcal{L}_{\kappa\omega}(L[[C]])$ sentences (`(c1)`–`(c9)`), equips them with `SetLike` and
`PartialOrder` interfaces and indexed-family accessors, and develops structural predicates on
families of theories (`IsTheorySubsetClosed`, `smallSubsetsSet`, `IsSmallSaturated`, and
`IsConstPermInvariant`).

## Main declarations

- `Papers.«arxiv-2609.26509».InfConsistencyProperty`: $\mu$-consistency properties over `L[[C]]`
  satisfying `(c1)`–`(c9)` for $\mathcal{L}_{\kappa\omega}$ theories, with `SetLike`,
  `PartialOrder`, and indexed-family lemmas (`iSup_mem_indexed`, `ex_mem_indexed`,
  `eq_name_indexed`).
- `Papers.«arxiv-2609.26509».IsTheorySubsetClosed`: downward subset closure of a theory family.
- `Papers.«arxiv-2609.26509».smallSubsetsSet`: $\bigcup_{\sigma \in \Sigma} \mathcal{P}_\kappa
  \sigma$, with `isTheorySubsetClosed_smallSubsetsSet`.
- `Papers.«arxiv-2609.26509».IsSmallSaturated` and `IsSmallSaturated.isTheorySubsetClosed`:
  `(κ, μ)`-small-saturation and its automatic downward subset closure.
- `Papers.«arxiv-2609.26509».withConstantsPerm`, `lhomWithConstantsMap_onTerm_con`,
  `lhomWithConstantsMap_onTerm_eq_self`, `lhomWithConstantsMap_onBoundedFormulaInf_eq_self`,
  `isSatisfiableIn_image_withConstantsPerm_iff`: constant-permutation language equivalences on
  `L[[C]]` built on `FirstOrder.Language.lhomWithConstantsMap`.
- `Papers.«arxiv-2609.26509».IsConstPermInvariant` and `IsConstPermInvariant.smallSubsetsSet`:
  constant-permutation invariance and preservation under `smallSubsetsSet`.

## Source correspondence

- Compiled source: `main_1_.tex` (`arXiv:2609.26509v2`)
- Section 2, clauses `(c1)`–`(c9)`: `InfConsistencyProperty`.
- Section 2, Theorem 4 (Compactness): `smallSubsetsSet`, `IsTheorySubsetClosed`,
  `IsSmallSaturated`, `withConstantsPerm`, `IsConstPermInvariant`.
- See `README.md#formalization-notes` for formalization notes on `(c8)` (`#S < μ`).
-/

public section

universe u v uι uκ uC uμ uI uα w

namespace Papers.arxiv_2609_26509

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaInf Cardinal

/-! ### Infinitary Consistency Properties `(c1)`–`(c9)` -/

/-- A consistency property for $\mathcal{L}_{\kappa\omega}(L[[C]])$ theories of cardinality
strictly less than `μ`, satisfying the Henkin closure clauses `(c1)`–`(c9)`. -/
@[ext]
structure InfConsistencyProperty (L : Language.{u, v}) (ι : Type uι) (κ : Cardinal.{uκ})
    (C : Type uC) (μ : Cardinal.{uμ}) where
  /-- The family of consistent `< μ`-sized $\mathcal{L}_{\kappa\omega}(L[[C]])$ theories. -/
  sets : Set (L[[C]].TheoryInf ι)
  /-- Every sentence in every member belongs to the $\mathcal{L}_{\kappa\omega}$ fragment. -/
  isInf : ∀ σ ∈ sets, ∀ φ ∈ σ, IsInfFormula κ φ
  /-- Every member has cardinality strictly less than `μ`. -/
  card_lt : ∀ σ ∈ sets,
    Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ
  /-- Clause `(c1)`: no member contains a sentence together with its negation. -/
  no_contradiction : ∀ σ ∈ sets, ∀ φ : L[[C]].SentenceInf ι, φ ∈ σ → φ.not ∉ σ
  /-- Clause `(c2)`: negated sentences in `σ` allow adjoining their inward negations `moveNeg`. -/
  not_mem : ∀ σ ∈ sets, ∀ S : Set (L[[C]].SentenceInf ι),
    (∀ φ ∈ S, φ.not ∈ σ) → σ ∪ moveNeg '' S ∈ sets
  /-- Clause `(c3)`: infinitary conjunctions in `σ` allow adjoining all their conjuncts. -/
  iInf_mem : ∀ σ ∈ sets, ∀ S : Set (ι → L[[C]].SentenceInf ι),
    (∀ φs ∈ S, (BoundedFormulaInf.iInf φs : L[[C]].SentenceInf ι) ∈ σ) →
      σ ∪ ⋃ φs ∈ S, Set.range φs ∈ sets
  /-- Clause `(c4)`: universal sentences in `σ` allow instantiating at any `< μ`-sized set of
  constants `D ⊆ C`. -/
  all_mem : ∀ σ ∈ sets, ∀ S : Set (L[[C]].BoundedFormulaInf ι Empty 1),
    (∀ φ ∈ S, φ.all ∈ σ) → ∀ D : Set C,
      Cardinal.lift.{uμ, uC} #D < Cardinal.lift.{uC, uμ} μ →
      σ ∪ {ψ | ∃ φ ∈ S, ∃ c ∈ D, ψ = φ.inst (L.con c).term} ∈ sets
  /-- Clause `(c5)`: infinitary disjunctions in `σ` admit a choice function whose image may be
  adjoined to `σ`. -/
  iSup_mem : ∀ σ ∈ sets, ∀ S : Set (ι → L[[C]].SentenceInf ι),
    (∀ φs ∈ S, (BoundedFormulaInf.iSup φs : L[[C]].SentenceInf ι) ∈ σ) →
      ∃ χ : (ι → L[[C]].SentenceInf ι) → L[[C]].SentenceInf ι,
        (∀ φs ∈ S, χ φs ∈ Set.range φs) ∧ σ ∪ χ '' S ∈ sets
  /-- Clause `(c6)`: existential sentences in `σ` admit witness constants in `C` whose instances
  may be adjoined to `σ`. -/
  ex_mem : ∀ σ ∈ sets, ∀ S : Set (L[[C]].BoundedFormulaInf ι Empty 1),
    (∀ φ ∈ S, φ.ex ∈ σ) → ∃ w : L[[C]].BoundedFormulaInf ι Empty 1 → C,
      σ ∪ {ψ | ∃ φ ∈ S, ψ = φ.inst (L.con (w φ)).term} ∈ sets
  /-- Clause `(c7)`: equalities between constants in `σ` allow adjoining reversed equalities. -/
  eq_symm : ∀ σ ∈ sets, ∀ S : Set (C × C),
    (∀ p ∈ S, (BoundedFormulaInf.equal (L.con p.1).term (L.con p.2).term :
        L[[C]].SentenceInf ι) ∈ σ) →
      σ ∪ {ψ | ∃ p ∈ S, ψ = BoundedFormulaInf.equal (L.con p.2).term (L.con p.1).term} ∈ sets
  /-- Clause `(c8)`: `< μ`-sized substitution of constants `c` for closed terms `t` when `φ[t]` and
  `c = t` belong to `σ`. -/
  eq_subst : ∀ σ ∈ sets,
    ∀ S : Set (L[[C]].BoundedFormulaInf ι Empty 1 × C × L[[C]].Term (Empty ⊕ Fin 0)),
      Cardinal.lift.{uμ, max u uC v uι} #S < Cardinal.lift.{max u uC v uι, uμ} μ →
      (∀ t ∈ S, IsInfFormula κ t.1 ∧ t.1.inst t.2.2 ∈ σ ∧
        (BoundedFormulaInf.equal (L.con t.2.1).term t.2.2 : L[[C]].SentenceInf ι) ∈ σ) →
      σ ∪ {ψ | ∃ t ∈ S, ψ = t.1.inst (L.con t.2.1).term} ∈ sets
  /-- Clause `(c9)`: any `< μ`-sized set `T` of closed terms can be named by constants in `C`. -/
  eq_name : ∀ σ ∈ sets, ∀ T : Set (L[[C]].Term (Empty ⊕ Fin 0)),
    Cardinal.lift.{uμ, max u uC} #T < Cardinal.lift.{max u uC, uμ} μ →
    ∃ w : L[[C]].Term (Empty ⊕ Fin 0) → C,
      σ ∪ {ψ | ∃ t ∈ T, ψ = BoundedFormulaInf.equal (L.con (w t)).term t} ∈ sets

namespace InfConsistencyProperty

section SetLikeAndIndexedAPI

variable {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}} {C : Type uC}
  {μ : Cardinal.{uμ}}

/-- Treat an infinitary consistency property as a set-like collection of `L[[C]]`-theories. -/
instance instSetLike : SetLike (InfConsistencyProperty L ι κ C μ) (L[[C]].TheoryInf ι) where
  coe P := P.sets
  coe_injective p q h := by cases p; cases q; congr!

/-- Coercing a consistency property to a `Set` yields its `sets` field. -/
theorem coe_sets (P : InfConsistencyProperty L ι κ C μ) :
    (P : Set (L[[C]].TheoryInf ι)) = P.sets :=
  Eq.symm rfl

@[simp]
theorem mem_sets {P : InfConsistencyProperty L ι κ C μ} {σ : L[[C]].TheoryInf ι} :
    σ ∈ P.sets ↔ σ ∈ P :=
  Iff.rfl

/-- Partial order on consistency properties given by inclusion of their underlying families. -/
instance instPartialOrder : PartialOrder (InfConsistencyProperty L ι κ C μ) :=
  PartialOrder.ofSetLike (InfConsistencyProperty L ι κ C μ)

/-- Ordering consistency properties corresponds to inclusion of their underlying families. -/
theorem le_iff_subset {P Q : InfConsistencyProperty L ι κ C μ} :
    P ≤ Q ↔ P.sets ⊆ Q.sets :=
  Iff.rfl

/-- Indexed-family formulation of clause `(c5)`: given `Φ : I → (ι → L[[C]].SentenceInf ι)` with
each `⋁ (Φ i) ∈ σ`, there exists `χ : I → L[[C]].SentenceInf ι` selecting `χ i ∈ Set.range (Φ i)`
with `σ ∪ Set.range χ ∈ P`. -/
theorem iSup_mem_indexed (P : InfConsistencyProperty L ι κ C μ) {σ : L[[C]].TheoryInf ι}
    (hσ : σ ∈ P) {I : Type uI} (Φ : I → ι → L[[C]].SentenceInf ι)
    (hΦ : ∀ i, (BoundedFormulaInf.iSup (Φ i) : L[[C]].SentenceInf ι) ∈ σ) :
    ∃ χ : I → L[[C]].SentenceInf ι,
      (∀ i, χ i ∈ Set.range (Φ i)) ∧ σ ∪ Set.range χ ∈ P := by
  obtain ⟨χ₀, hχ₀_mem, hχ₀_set⟩ := P.iSup_mem σ hσ (Set.range Φ) (by rintro _ ⟨i, rfl⟩; exact hΦ i)
  refine ⟨fun i ↦ χ₀ (Φ i), fun i ↦ hχ₀_mem (Φ i) ⟨i, rfl⟩, ?_⟩
  have heq : Set.range (fun i ↦ χ₀ (Φ i)) = χ₀ '' Set.range Φ := by ext; simp
  rwa [heq]

/-- Indexed-family formulation of clause `(c6)`: given `φ : I → L[[C]].BoundedFormulaInf ι Empty 1`
with each `(φ i).ex ∈ σ`, there exists `c : I → C` with `σ ∪ {(φ i)[c i] | i} ∈ P`. -/
theorem ex_mem_indexed (P : InfConsistencyProperty L ι κ C μ) {σ : L[[C]].TheoryInf ι}
    (hσ : σ ∈ P) {I : Type uI} (φ : I → L[[C]].BoundedFormulaInf ι Empty 1)
    (hφ : ∀ i, (φ i).ex ∈ σ) :
    ∃ c : I → C, σ ∪ Set.range (fun i ↦ (φ i).inst (L.con (c i)).term) ∈ P := by
  obtain ⟨w, hw⟩ := P.ex_mem σ hσ (Set.range φ) (by rintro _ ⟨i, rfl⟩; exact hφ i)
  refine ⟨fun i ↦ w (φ i), ?_⟩
  have heq : Set.range (fun i ↦ (φ i).inst (L.con (w (φ i))).term) =
      {ψ | ∃ θ ∈ Set.range φ, ψ = θ.inst (L.con (w θ)).term} := by ext; simp [eq_comm]
  rwa [heq]

/-- Indexed-family formulation of clause `(c9)`: given `#I < μ` and closed terms `t : I → Term`,
there exists `c : I → C` with `σ ∪ {c i = t i | i} ∈ P`. -/
theorem eq_name_indexed (P : InfConsistencyProperty L ι κ C μ) {σ : L[[C]].TheoryInf ι}
    (hσ : σ ∈ P) {I : Type uI}
    (hI : Cardinal.lift.{uμ, uI} #I < Cardinal.lift.{uI, uμ} μ)
    (t : I → L[[C]].Term (Empty ⊕ Fin 0)) :
    ∃ c : I → C,
      σ ∪ Set.range (fun i ↦
        (BoundedFormulaInf.equal (L.con (c i)).term (t i) : L[[C]].SentenceInf ι)) ∈ P := by
  have hrange : Cardinal.lift.{uμ, max u uC} #(Set.range t) <
      Cardinal.lift.{max u uC, uμ} μ := by
    have h0 : Cardinal.lift.{uI, max u uC} #(Set.range t) ≤
        Cardinal.lift.{max u uC, uI} #I := Cardinal.mk_range_le_lift
    have h1 :
        Cardinal.lift.{uμ, max uI u uC} (Cardinal.lift.{uI, max u uC} #(Set.range t)) ≤
          Cardinal.lift.{uμ, max uI u uC} (Cardinal.lift.{max u uC, uI} #I) :=
      Cardinal.lift_le.mpr h0
    have h2 :
        Cardinal.lift.{max u uC, max uI uμ} (Cardinal.lift.{uμ, uI} #I) <
          Cardinal.lift.{max u uC, max uI uμ} (Cardinal.lift.{uI, uμ} μ) :=
      Cardinal.lift_lt.mpr hI
    simp only [Cardinal.lift_lift] at h1 h2
    have hgoal :
        Cardinal.lift.{uI, max u uC uμ} (Cardinal.lift.{uμ, max u uC} #(Set.range t)) <
          Cardinal.lift.{uI, max u uC uμ} (Cardinal.lift.{max u uC, uμ} μ) := by
      simpa only [Cardinal.lift_lift] using h1.trans_lt h2
    exact Cardinal.lift_lt.mp hgoal
  obtain ⟨w, hw⟩ := P.eq_name σ hσ (Set.range t) hrange
  refine ⟨fun i ↦ w (t i), ?_⟩
  have heq : Set.range (fun i ↦
      (BoundedFormulaInf.equal (L.con (w (t i))).term (t i) : L[[C]].SentenceInf ι)) =
      {ψ | ∃ u ∈ Set.range t, ψ = BoundedFormulaInf.equal (L.con (w u)).term u} := by
    ext; simp [eq_comm]
  rwa [heq]

end SetLikeAndIndexedAPI

end InfConsistencyProperty

/-! ### Structural Properties of Theory Families -/

section StructuralProperties

variable {L : Language.{u, v}} {ι : Type uι} {C : Type uC}

/-- A family of `L[[C]]`-theories is subset-closed when every subtheory of a member belongs to the
family. -/
def IsTheorySubsetClosed (sets : Set (L[[C]].TheoryInf ι)) : Prop :=
  ∀ {σ τ : L[[C]].TheoryInf ι}, τ ⊆ σ → σ ∈ sets → τ ∈ sets

/-- Definitional unfolding of `IsTheorySubsetClosed`. -/
theorem isTheorySubsetClosed_def (sets : Set (L[[C]].TheoryInf ι)) :
    IsTheorySubsetClosed sets ↔
      ∀ {σ τ : L[[C]].TheoryInf ι}, τ ⊆ σ → σ ∈ sets → τ ∈ sets :=
  Iff.rfl

@[simp]
theorem isTheorySubsetClosed_iff (sets : Set (L[[C]].TheoryInf ι)) :
    IsTheorySubsetClosed sets ↔
      ∀ {σ τ : L[[C]].TheoryInf ι}, τ ⊆ σ → σ ∈ sets → τ ∈ sets :=
  Iff.rfl

/-- The family $\bigcup_{\sigma \in \Sigma} \mathcal{P}_\kappa \sigma$ of `< κ`-sized subsets of
members of `sets`. -/
def smallSubsetsSet (sets : Set (L[[C]].TheoryInf ι)) (κ : Cardinal.{uκ}) :
    Set (L[[C]].TheoryInf ι) :=
  ⋃ σ ∈ sets, {s | s ⊆ σ ∧
    Cardinal.lift.{uκ, max u uC v uι} #s < Cardinal.lift.{max u uC v uι, uκ} κ}

/-- Definitional unfolding of `smallSubsetsSet`. -/
theorem smallSubsetsSet_def (sets : Set (L[[C]].TheoryInf ι)) (κ : Cardinal.{uκ}) :
    smallSubsetsSet sets κ =
      ⋃ σ ∈ sets, {s | s ⊆ σ ∧
        Cardinal.lift.{uκ, max u uC v uι} #s < Cardinal.lift.{max u uC v uι, uκ} κ} :=
  Eq.symm rfl

@[simp]
theorem mem_smallSubsetsSet_iff {sets : Set (L[[C]].TheoryInf ι)} {κ : Cardinal.{uκ}}
    {s : L[[C]].TheoryInf ι} :
    s ∈ smallSubsetsSet sets κ ↔
      ∃ σ ∈ sets, s ⊆ σ ∧
        Cardinal.lift.{uκ, max u uC v uι} #s < Cardinal.lift.{max u uC v uι, uκ} κ := by
  simp only [smallSubsetsSet_def, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, and_left_comm]

/-- `smallSubsetsSet sets κ` is always downward subset-closed. -/
theorem isTheorySubsetClosed_smallSubsetsSet (sets : Set (L[[C]].TheoryInf ι))
    (κ : Cardinal.{uκ}) : IsTheorySubsetClosed (smallSubsetsSet sets κ) := by
  rw [isTheorySubsetClosed_iff]
  rintro σ τ hτ hσ
  rw [mem_smallSubsetsSet_iff] at hσ ⊢
  obtain ⟨ρ, hρ, hσρ, hcard⟩ := hσ
  refine ⟨ρ, hρ, hτ.trans hσρ, ?_⟩
  exact (Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset hτ)).trans_lt hcard

/-- When `sets` is subset-closed and every member has cardinality `< κ`, `smallSubsetsSet sets κ`
coincides with `sets` itself. -/
theorem smallSubsetsSet_eq_self_of_card_lt {sets : Set (L[[C]].TheoryInf ι)} {κ : Cardinal.{uκ}}
    (hclosed : IsTheorySubsetClosed sets)
    (hcard : ∀ σ ∈ sets,
      Cardinal.lift.{uκ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uκ} κ) :
    smallSubsetsSet sets κ = sets := by
  ext s
  rw [mem_smallSubsetsSet_iff]
  refine ⟨fun ⟨σ, hσ, hsσ, _⟩ ↦ (isTheorySubsetClosed_iff sets).mp hclosed hsσ hσ,
    fun hs ↦ ⟨s, hs, subset_rfl, hcard s hs⟩⟩

/-- A family of theories is `(κ, μ)`-small-saturated when any `< μ`-sized
$\mathcal{L}_{\kappa\omega}$ theory whose `< κ`-sized subsets all belong to
`smallSubsetsSet sets κ` already belongs to `sets`. -/
def IsSmallSaturated (κ : Cardinal.{uκ}) (μ : Cardinal.{uμ})
    (sets : Set (L[[C]].TheoryInf ι)) : Prop :=
  ∀ σ : L[[C]].TheoryInf ι, (∀ φ ∈ σ, IsInfFormula κ φ) →
    Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ →
    (∀ s, s ⊆ σ →
      Cardinal.lift.{uκ, max u uC v uι} #s < Cardinal.lift.{max u uC v uι, uκ} κ →
      s ∈ smallSubsetsSet sets κ) →
    σ ∈ sets

/-- Definitional unfolding of `IsSmallSaturated`. -/
theorem isSmallSaturated_def (κ : Cardinal.{uκ}) (μ : Cardinal.{uμ})
    (sets : Set (L[[C]].TheoryInf ι)) :
    IsSmallSaturated κ μ sets ↔
      ∀ σ : L[[C]].TheoryInf ι, (∀ φ ∈ σ, IsInfFormula κ φ) →
        Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ →
        (∀ s, s ⊆ σ →
          Cardinal.lift.{uκ, max u uC v uι} #s < Cardinal.lift.{max u uC v uι, uκ} κ →
          s ∈ smallSubsetsSet sets κ) →
        σ ∈ sets :=
  Iff.rfl

@[simp]
theorem isSmallSaturated_iff (κ : Cardinal.{uκ}) (μ : Cardinal.{uμ})
    (sets : Set (L[[C]].TheoryInf ι)) :
    IsSmallSaturated κ μ sets ↔
      ∀ σ : L[[C]].TheoryInf ι, (∀ φ ∈ σ, IsInfFormula κ φ) →
        Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ →
        (∀ s, s ⊆ σ →
          Cardinal.lift.{uκ, max u uC v uι} #s < Cardinal.lift.{max u uC v uι, uκ} κ →
          s ∈ smallSubsetsSet sets κ) →
        σ ∈ sets :=
  Iff.rfl

/-- Every `(κ, μ)`-small-saturated family of `< μ`-sized $\mathcal{L}_{\kappa\omega}$ theories is
automatically downward subset-closed. -/
theorem IsSmallSaturated.isTheorySubsetClosed {κ : Cardinal.{uκ}} {μ : Cardinal.{uμ}}
    {sets : Set (L[[C]].TheoryInf ι)} (hsat : IsSmallSaturated κ μ sets)
    (hinf : ∀ σ ∈ sets, ∀ φ ∈ σ, IsInfFormula κ φ)
    (hcard : ∀ σ ∈ sets,
      Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ) :
    IsTheorySubsetClosed sets := by
  rw [isTheorySubsetClosed_iff]
  intro σ τ hτσ hσ
  refine (isSmallSaturated_iff κ μ sets).mp hsat τ (fun φ hφ ↦ hinf σ hσ φ (hτσ hφ))
    ((Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset hτσ)).trans_lt (hcard σ hσ)) ?_
  intro s hsτ hs_lt
  exact mem_smallSubsetsSet_iff.mpr ⟨σ, hσ, hsτ.trans hτσ, hs_lt⟩

private theorem lhomWithConstantsMap_id (L : Language.{u, v}) (C : Type uC) :
    L.lhomWithConstantsMap (id : C → C) = LHom.id L[[C]] := by
  apply LHom.funext
  · funext l g
    rcases g with g | c
    · rfl
    · cases l with
      | zero => rfl
      | succ _ => exact c.elim
  · funext l R
    rcases R with R | R
    · rfl
    · exact R.elim

private theorem lhomWithConstantsMap_comp {L : Language.{u, v}} {C : Type uC} (f g : C → C) :
    (L.lhomWithConstantsMap f).comp (L.lhomWithConstantsMap g) =
      L.lhomWithConstantsMap (f ∘ g) := by
  apply LHom.funext
  · funext l h
    rcases h with h | c
    · rfl
    · cases l with
      | zero => rfl
      | succ _ => exact c.elim
  · funext l R
    rcases R with R | R
    · rfl
    · exact R.elim

/-- `L.lhomWithConstantsMap f` maps constant term `(L.con c).term` to `(L.con (f c)).term`. -/
theorem lhomWithConstantsMap_onTerm_con {L : Language.{u, v}} {C : Type uC} {α : Type uα}
    (f : C → C) (c : C) :
    (L.lhomWithConstantsMap f).onTerm ((L.con c).term : L[[C]].Term α) = (L.con (f c)).term := by
  simp only [Constants.term, LHom.onTerm]
  congr 1
  exact funext fun i ↦ Fin.elim0 i

/-- `L.lhomWithConstantsMap f` fixes every `L[[C]]`-term whose constant support is pointwise fixed
by `f`. -/
theorem lhomWithConstantsMap_onTerm_eq_self {L : Language.{u, v}} {C : Type uC}
    {β : Type*} (f : C → C) (t : L[[C]].Term β) (h : Set.EqOn f id t.constantSupport) :
    (L.lhomWithConstantsMap f).onTerm t = t := by
  induction t with
  | var _ => rfl
  | @func l g ts ih =>
    have hsub : ∀ i, (ts i).constantSupport ⊆ (Term.func g ts).constantSupport := by
      intro i d hd
      rw [Term.mem_constantSupport] at hd
      rw [Term.mem_constantSupport, Term.functionsIn_func]
      exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hd⟩)
    cases l with
    | zero =>
      cases g with
      | inl g₀ =>
        change Term.func (Sum.inl g₀) _ = Term.func (Sum.inl g₀) ts
        congr 1
        exact funext fun i ↦ ih i (h.mono (hsub i))
      | inr c =>
        let c' : C := c
        have hts : ts = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        have hterm : Term.func (Sum.inr c : L[[C]].Functions 0) ts = (L.con c').term := by
          rw [hts]; rfl
        have hc : c' ∈ ((L.con c').term : L[[C]].Term β).constantSupport := by
          rw [Term.constantSupport_con]; exact Set.mem_singleton c'
        rw [hterm] at h ⊢
        rw [lhomWithConstantsMap_onTerm_con, h hc]
        rfl
    | succ _ =>
      cases g with
      | inl g₀ =>
        change Term.func (Sum.inl g₀) _ = Term.func (Sum.inl g₀) ts
        congr 1
        exact funext fun i ↦ ih i (h.mono (hsub i))
      | inr c => exact c.elim

/-- `L.lhomWithConstantsMap f` fixes every `L[[C]]`-formula whose constant support is pointwise
fixed by `f`. -/
theorem lhomWithConstantsMap_onBoundedFormulaInf_eq_self {L : Language.{u, v}}
    {C : Type uC} {ι : Type uι} {α : Type*} (f : C → C) :
    ∀ {n : ℕ} (φ : L[[C]].BoundedFormulaInf ι α n), Set.EqOn f id φ.constantSupport →
      (L.lhomWithConstantsMap f).onBoundedFormulaInf φ = φ
  | _, .falsum, _ => LHom.onBoundedFormulaInf_falsum _
  | _, .equal t₁ t₂, h => by
    rw [BoundedFormulaInf.constantSupport_equal] at h
    rw [LHom.onBoundedFormulaInf_equal,
      lhomWithConstantsMap_onTerm_eq_self f t₁ (h.mono Set.subset_union_left),
      lhomWithConstantsMap_onTerm_eq_self f t₂ (h.mono Set.subset_union_right)]
  | _, .rel R ts, h => by
    rw [BoundedFormulaInf.constantSupport_rel] at h
    rw [LHom.onBoundedFormulaInf_rel]
    have hR : (L.lhomWithConstantsMap f).onRelation R = R := by
      cases R with
      | inl _ => rfl
      | inr R₀ => exact R₀.elim
    rw [hR]
    congr 1
    funext i
    exact lhomWithConstantsMap_onTerm_eq_self f (ts i)
      (h.mono (Set.subset_iUnion (fun j ↦ (ts j).constantSupport) i))
  | _, .imp φ ψ, h => by
    rw [BoundedFormulaInf.constantSupport_imp] at h
    rw [LHom.onBoundedFormulaInf_imp,
      lhomWithConstantsMap_onBoundedFormulaInf_eq_self f φ (h.mono Set.subset_union_left),
      lhomWithConstantsMap_onBoundedFormulaInf_eq_self f ψ (h.mono Set.subset_union_right)]
  | _, .all φ, h => by
    rw [BoundedFormulaInf.constantSupport_all] at h
    rw [LHom.onBoundedFormulaInf_all, lhomWithConstantsMap_onBoundedFormulaInf_eq_self f φ h]
  | _, .iSup φs, h => by
    rw [BoundedFormulaInf.constantSupport_iSup] at h
    rw [LHom.onBoundedFormulaInf_iSup]
    congr 1
    funext i
    exact lhomWithConstantsMap_onBoundedFormulaInf_eq_self f (φs i)
      (h.mono (Set.subset_iUnion (fun j ↦ (φs j).constantSupport) i))
  | _, .iInf φs, h => by
    rw [BoundedFormulaInf.constantSupport_iInf] at h
    rw [LHom.onBoundedFormulaInf_iInf]
    congr 1
    funext i
    exact lhomWithConstantsMap_onBoundedFormulaInf_eq_self f (φs i)
      (h.mono (Set.subset_iUnion (fun j ↦ (φs j).constantSupport) i))

private theorem lhomWithConstantsMap_isExpansionOn {L : Language.{u, v}} {C : Type uC} (f : C → C)
    (M : Type w) [L.Structure M] (e : C → M) :
    @LHom.IsExpansionOn L[[C]] L[[C]] (L.lhomWithConstantsMap f) M
      (@withConstantsStructure L M _ C (constantsOn.structure (e ∘ f)))
      (@withConstantsStructure L M _ C (constantsOn.structure e)) := by
  refine @LHom.IsExpansionOn.mk L[[C]] L[[C]] (L.lhomWithConstantsMap f) M
    (@withConstantsStructure L M _ C (constantsOn.structure (e ∘ f)))
    (@withConstantsStructure L M _ C (constantsOn.structure e))
    (fun {l} g _ ↦ ?_) (fun {l} R _ ↦ ?_)
  · rcases g with g | c
    · rfl
    · cases l with
      | zero => rfl
      | succ _ => exact c.elim
  · rcases R with R | R
    · rfl
    · exact R.elim

private theorem model_image_lhomWithConstantsMap_iff {L : Language.{u, v}} {C : Type uC}
    {ι : Type uι} (f : C → C) (M : Type w) [L.Structure M] (e : C → M) (T : L[[C]].TheoryInf ι) :
    @TheoryInf.Model L[[C]] ι ((L.lhomWithConstantsMap f).onBoundedFormulaInf '' T) M
        (@withConstantsStructure L M _ C (constantsOn.structure e)) ↔
      @TheoryInf.Model L[[C]] ι T M
        (@withConstantsStructure L M _ C (constantsOn.structure (e ∘ f))) := by
  simp only [TheoryInf.model_iff, Set.forall_mem_image]
  refine forall₂_congr fun φ _ ↦ ?_
  have hexp := lhomWithConstantsMap_isExpansionOn (L := L) f M e
  exact @LHom.realize_sentenceInf_onBoundedFormulaInf L[[C]] L[[C]] ι (L.lhomWithConstantsMap f) M
    (@withConstantsStructure L M _ C (constantsOn.structure (e ∘ f)))
    (@withConstantsStructure L M _ C (constantsOn.structure e)) hexp φ

/-- Constant-permutation language equivalence `L[[C]] ≃ᴸ L[[C]]` induced by `π : Equiv.Perm C`. -/
@[expose]
def withConstantsPerm (L : Language.{u, v}) {C : Type uC} (π : Equiv.Perm C) :
    L[[C]] ≃ᴸ L[[C]] where
  toLHom := L.lhomWithConstantsMap π
  invLHom := L.lhomWithConstantsMap π.symm
  left_inv := by
    rw [lhomWithConstantsMap_comp]
    change L.lhomWithConstantsMap (π.symm ∘ π) = LHom.id L[[C]]
    simp [lhomWithConstantsMap_id]
  right_inv := by
    rw [lhomWithConstantsMap_comp]
    change L.lhomWithConstantsMap (π ∘ π.symm) = LHom.id L[[C]]
    simp [lhomWithConstantsMap_id]

@[simp]
theorem withConstantsPerm_toLHom (L : Language.{u, v}) {C : Type uC} (π : Equiv.Perm C) :
    (withConstantsPerm L π).toLHom = L.lhomWithConstantsMap π := rfl

@[simp]
theorem withConstantsPerm_invLHom (L : Language.{u, v}) {C : Type uC} (π : Equiv.Perm C) :
    (withConstantsPerm L π).invLHom = L.lhomWithConstantsMap π.symm := rfl

@[simp]
theorem withConstantsPerm_symm (L : Language.{u, v}) {C : Type uC} (π : Equiv.Perm C) :
    (withConstantsPerm L π).symm = withConstantsPerm L π.symm := rfl

/-- `(withConstantsPerm L π).invLHom` cancels `toLHom` on `BoundedFormulaInf`. -/
theorem inv_to_withConstantsPerm_onBoundedFormulaInf {L : Language.{u, v}} {C : Type uC}
    {ι : Type uι} {α : Type uα} {n : ℕ} (π : Equiv.Perm C)
    (φ : L[[C]].BoundedFormulaInf ι α n) :
    (withConstantsPerm L π).invLHom.onBoundedFormulaInf
      ((withConstantsPerm L π).toLHom.onBoundedFormulaInf φ) = φ := by
  rw [← LHom.comp_onBoundedFormulaInf, (withConstantsPerm L π).left_inv,
    LHom.id_onBoundedFormulaInf]

/-- `(withConstantsPerm L π).toLHom` cancels `invLHom` on `BoundedFormulaInf`. -/
theorem to_inv_withConstantsPerm_onBoundedFormulaInf {L : Language.{u, v}} {C : Type uC}
    {ι : Type uι} {α : Type uα} {n : ℕ} (π : Equiv.Perm C)
    (φ : L[[C]].BoundedFormulaInf ι α n) :
    (withConstantsPerm L π).toLHom.onBoundedFormulaInf
      ((withConstantsPerm L π).invLHom.onBoundedFormulaInf φ) = φ := by
  rw [← LHom.comp_onBoundedFormulaInf, (withConstantsPerm L π).right_inv,
    LHom.id_onBoundedFormulaInf]

/-- Satisfiability of an `L[[C]]`-theory is invariant under constant permutations. -/
theorem isSatisfiableIn_image_withConstantsPerm_iff {L : Language.{u, v}} {C : Type uC}
    {ι : Type uι} (π : Equiv.Perm C) (T : L[[C]].TheoryInf ι) :
    TheoryInf.IsSatisfiableIn.{max u uC, v, uι, w}
        ((withConstantsPerm L π).toLHom.onBoundedFormulaInf '' T) ↔
      TheoryInf.IsSatisfiableIn.{max u uC, v, uι, w} T := by
  simp only [TheoryInf.isSatisfiableIn_iff]
  constructor
  · rintro ⟨M, S, hne, hM⟩
    let : L.Structure M := (L.lhomWithConstants C).reduct M
    let e : C → M := fun c ↦ @Structure.funMap L[[C]] M S 0 (L.con c) Fin.elim0
    have hS : S = @withConstantsStructure L M _ C (constantsOn.structure e) :=
      (@withConstantsStructure_reduct_eq L C M S).symm
    refine ⟨M, @withConstantsStructure L M _ C (constantsOn.structure (e ∘ π)), hne, ?_⟩
    rw [withConstantsPerm_toLHom] at hM
    rw [← model_image_lhomWithConstantsMap_iff (L := L) π M e T]
    exact hS ▸ hM
  · rintro ⟨M, S, hne, hM⟩
    let : L.Structure M := (L.lhomWithConstants C).reduct M
    let e : C → M := fun c ↦ @Structure.funMap L[[C]] M S 0 (L.con c) Fin.elim0
    have hS : S = @withConstantsStructure L M _ C (constantsOn.structure e) :=
      (@withConstantsStructure_reduct_eq L C M S).symm
    refine ⟨M, @withConstantsStructure L M _ C (constantsOn.structure (e ∘ π.symm)), hne, ?_⟩
    rw [withConstantsPerm_toLHom, model_image_lhomWithConstantsMap_iff (L := L) π M (e ∘ π.symm) T]
    have hcomp : (e ∘ π.symm) ∘ π = e := by funext c; simp
    rw [hcomp]
    exact hS ▸ hM

/-- A family of `L[[C]]`-theories is constant-permutation invariant when it is closed under
renaming constants along any permutation `π : Equiv.Perm C`. -/
def IsConstPermInvariant (sets : Set (L[[C]].TheoryInf ι)) : Prop :=
  ∀ (π : Equiv.Perm C) {σ : L[[C]].TheoryInf ι}, σ ∈ sets →
    (withConstantsPerm L π).toLHom.onBoundedFormulaInf '' σ ∈ sets

/-- Definitional unfolding of `IsConstPermInvariant`. -/
theorem isConstPermInvariant_def (sets : Set (L[[C]].TheoryInf ι)) :
    IsConstPermInvariant sets ↔
      ∀ (π : Equiv.Perm C) {σ : L[[C]].TheoryInf ι}, σ ∈ sets →
        (withConstantsPerm L π).toLHom.onBoundedFormulaInf '' σ ∈ sets :=
  Iff.rfl

@[simp]
theorem isConstPermInvariant_iff (sets : Set (L[[C]].TheoryInf ι)) :
    IsConstPermInvariant sets ↔
      ∀ (π : Equiv.Perm C) {σ : L[[C]].TheoryInf ι}, σ ∈ sets →
        (withConstantsPerm L π).toLHom.onBoundedFormulaInf '' σ ∈ sets :=
  Iff.rfl

/-- Constant-permutation invariance passes to `smallSubsetsSet`. -/
theorem IsConstPermInvariant.smallSubsetsSet {sets : Set (L[[C]].TheoryInf ι)}
    (h : IsConstPermInvariant sets) (κ : Cardinal.{uκ}) :
    IsConstPermInvariant (Papers.arxiv_2609_26509.smallSubsetsSet sets κ) := by
  rw [isConstPermInvariant_iff] at h ⊢
  intro π s hs
  rw [mem_smallSubsetsSet_iff] at hs ⊢
  obtain ⟨σ, hσ, hsσ, hcard⟩ := hs
  refine ⟨_, h π hσ, Set.image_mono hsσ, ?_⟩
  exact (Cardinal.lift_le.mpr Cardinal.mk_image_le).trans_lt hcard

end StructuralProperties

end Papers.arxiv_2609_26509
