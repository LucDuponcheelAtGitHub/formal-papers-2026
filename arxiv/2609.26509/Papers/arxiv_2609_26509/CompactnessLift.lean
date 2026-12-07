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

public import Papers.arxiv_2609_26509.SmallSubsetsLift
public import Papers.arxiv_2609_26509.SemanticInstances
import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Ultrafilter Lift Clauses and `(1) ↔ (2)` Consistency-Property Equivalence

Completes the scale-generalized `(2) → (1)` lift for Theorem 4 (Compactness) of
`arXiv:2609.26509v2` at an arbitrary regular cardinal parameter `μ` satisfying
`κ ≤ μ ≤ Order.succ lam` and `μ ≤ #C`: proves the ultrafilter-powered closure clauses `(c5)`,
`(c6)`, and `(c9)` (`smallSat_iSup_mem`, `smallSat_ex_mem`, `smallSat_eq_name`), bridges
`InfConsistencyProperty.ofSatisfiable` at scale `κ` to `smallSubsetsSet (smallSatFamily ...) κ`,
and packages the resulting `InfConsistencyProperty` lifts and `(1) ↔ (2)` equivalences at general
regular scale `μ`, at successor scale `Order.succ lam`, and at regular scale `lam` itself.

## Main declarations

- `Papers.«arxiv-2609.26509».InfConsistencyProperty`:
  `ofSatisfiable_sets_eq_smallSubsetsSet_smallSatFamily` and
  `ofSatisfiable_sets_eq_smallSubsetsSet_smallSatFamily_succ` (identification of the `< κ`-sized
  satisfiable consistency property with `smallSubsetsSet (smallSatFamily L ι κ μ C) κ`).
- `Papers.«arxiv-2609.26509».smallSat_iSup_mem`, `smallSat_ex_mem`, `smallSat_eq_name`:
  scale-generalized ultrafilter closure clauses `(c5)`, `(c6)`, and `(c9)`.
- `Papers.«arxiv-2609.26509».InfConsistencyProperty.ofSmallSubsetsAt`,
  `ofSmallSubsetsAt_sets`, `mem_ofSmallSubsetsAt_iff`, `smallSubsets_consistencyProperty_at_iff`:
  scale-generalized `(2) → (1)` lift and `(1) ↔ (2)` equivalence at regular `μ`.
- `Papers.«arxiv-2609.26509».InfConsistencyProperty.ofSmallSubsets`,
  `ofSmallSubsets_sets`, `mem_ofSmallSubsets_iff`, `smallSubsets_consistencyProperty_iff`,
  `smallSubsets_consistencyProperty_self_iff`: Theorem 4 `(2) → (1)` and `(1) ↔ (2)` at
  `Order.succ lam` and at regular `lam`.

## Source correspondence

- Compiled source: `main_1_.tex` (`arXiv:2609.26509v2`), Section 2,
  Theorem 4 (Compactness). See `README.md#formalization-notes` for formalization notes.
-/

public section

universe u v uι uκ uC uμ u' w

namespace Papers.arxiv_2609_26509

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaInf Cardinal Filter

/-! ### Private Cardinality and Injectivity Helpers -/

section Helpers

private theorem hasCardinalLT_of_subset {α : Type*} {κ : Cardinal.{uκ}} {s t : Set α}
    (ht : HasCardinalLT t κ) (h : s ⊆ t) : HasCardinalLT s κ :=
  ht.of_injective (Set.inclusion h) (Set.inclusion_injective h)

private theorem hasCardinalLT_image_lt {α β : Type*} {κ : Cardinal.{uκ}} {s : Set α}
    (hs : HasCardinalLT s κ) (f : α → β) : HasCardinalLT (f '' s : Set β) κ :=
  hs.of_surjective (fun x ↦ ⟨f x.1, x.1, x.2, rfl⟩) fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩

private theorem hasCardinalLT_setOf_exists {α β : Type*} {κ : Cardinal.{uκ}} {s : Set α}
    (hs : HasCardinalLT s κ) (f : α → β) : HasCardinalLT {b | ∃ a ∈ s, b = f a} κ :=
  hs.of_surjective (fun x ↦ ⟨f x.1, x.1, x.2, rfl⟩) fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩

private theorem hasCardinalLT_of_mapsTo_inj {α β : Type*} {κ : Cardinal.{uκ}}
    {σ : Set β} (hσ : HasCardinalLT σ κ) {S : Set α} {f : α → β}
    (hf : Function.Injective f) (hS : ∀ x ∈ S, f x ∈ σ) : HasCardinalLT S κ :=
  hσ.of_injective (fun x ↦ ⟨f x.1, hS x.1 x.2⟩)
    fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))

private theorem ex_injective {L : Language.{u, v}} {ι : Type uι} {α : Type*} {n : ℕ} :
    Function.Injective (BoundedFormulaInf.ex : L.BoundedFormulaInf ι α (n + 1) → _) :=
  fun _ _ h ↦ (BoundedFormulaInf.imp.inj
    (BoundedFormulaInf.all.inj (BoundedFormulaInf.imp.inj h).1)).1

private theorem iSup_injective {L : Language.{u, v}} {ι : Type uι} {α : Type*} {n : ℕ} :
    Function.Injective (BoundedFormulaInf.iSup : (ι → L.BoundedFormulaInf ι α n) → _) :=
  fun _ _ h ↦ BoundedFormulaInf.iSup.inj h

end Helpers

/-! ### Identification of `ofSatisfiable` at `κ` with `smallSubsetsSet (smallSatFamily ...)` -/

namespace InfConsistencyProperty

/-- For any `κ ≤ μ`, the `< κ`-sized subsets of `smallSatFamily L ι κ μ C` coincide with the
underlying family of `InfConsistencyProperty.ofSatisfiable` at scale `κ`. -/
theorem ofSatisfiable_sets_eq_smallSubsetsSet_smallSatFamily
    {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}} {μ : Cardinal.{uμ}} {C : Type uC}
    (hκ : κ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (hC : Cardinal.lift.{uC, uκ} κ ≤ Cardinal.lift.{uκ, uC} #C) :
    (ofSatisfiable.{u, v, uι, uκ, uC, uκ, w} (L := L) (ι := ι) hκ le_rfl hC).sets =
      smallSubsetsSet (smallSatFamily.{u, v, uι, uκ, uC, uμ, w} L ι κ μ C) κ := by
  ext σ
  rw [mem_sets, mem_ofSatisfiable_iff, mem_smallSubsetsSet_smallSatFamily_iff hκμ]

/-- Specialization of `ofSatisfiable_sets_eq_smallSubsetsSet_smallSatFamily` to
`μ = Order.succ lam` when `κ ≤ lam`. -/
theorem ofSatisfiable_sets_eq_smallSubsetsSet_smallSatFamily_succ
    {L : Language.{u, v}} {ι : Type uι} {κ lam : Cardinal.{uκ}} {C : Type uC}
    (hκ : κ.IsRegular) (hκlam : κ ≤ lam)
    (hC : Cardinal.lift.{uC, uκ} κ ≤ Cardinal.lift.{uκ, uC} #C) :
    (ofSatisfiable.{u, v, uι, uκ, uC, uκ, w} (L := L) (ι := ι) hκ le_rfl hC).sets =
      smallSubsetsSet (smallSatFamily.{u, v, uι, uκ, uC, uκ, w} L ι κ (Order.succ lam) C) κ :=
  ofSatisfiable_sets_eq_smallSubsetsSet_smallSatFamily hκ
    (Cardinal.lift_le.mpr (hκlam.trans (Order.lt_succ lam).le)) hC

end InfConsistencyProperty

/-! ### Ultrafilter Closure Clauses `(c5)`, `(c6)`, `(c9)` at General Regular Scale `μ` -/

section UltrafilterClauses

variable {L : Language.{u, v}} {ι : Type uι} {κ lam : Cardinal.{uκ}} {C : Type uC}
  {μ : Cardinal.{uμ}}

/-- Clause `(c5)` (`iSup_mem`) for the `(2) → (1)` lift at arbitrary regular scale `μ` satisfying
`μ ≤ Order.succ lam`, using a fine `κ`-complete ultrafilter on `FineSubsets κ lam`. -/
theorem smallSat_iSup_mem (hμ : μ.IsRegular)
    (hμ_le : Cardinal.lift.{uκ, uμ} μ ≤ Cardinal.lift.{uμ, uκ} (Order.succ lam))
    (hsc : Cardinal.IsLambdaStronglyCompact κ lam)
    {sets : Set (L[[C]].TheoryInf ι)} (hsat : IsSmallSaturated κ μ sets)
    (Q : InfConsistencyProperty L ι κ C κ) (hQ : Q.sets = smallSubsetsSet sets κ)
    {σ : L[[C]].TheoryInf ι} (hσ : σ ∈ sets)
    (hinf : ∀ φ ∈ σ, IsInfFormula κ φ)
    (hcard : Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ)
    (S : Set (ι → L[[C]].SentenceInf ι))
    (hS : ∀ φs ∈ S, (BoundedFormulaInf.iSup φs : L[[C]].SentenceInf ι) ∈ σ) :
    ∃ χ : (ι → L[[C]].SentenceInf ι) → L[[C]].SentenceInf ι,
      (∀ φs ∈ S, χ φs ∈ Set.range φs) ∧
      σ ∪ χ '' S ∈ sets ∧
      (∀ ψ ∈ σ ∪ χ '' S, IsInfFormula κ ψ) ∧
      Cardinal.lift.{uμ, max u uC v uι} #(σ ∪ χ '' S : Set _) <
        Cardinal.lift.{max u uC v uι, uμ} μ := by
  classical
  rcases (isLambdaStronglyCompact_iff κ lam).mp hsc with ⟨_, _, U, hU_inter, hU_fine⟩
  have : CardinalInterFilter (U : Filter (FineSubsets κ lam)) κ := hU_inter
  obtain ⟨σ_s, hσ_s_sub, hσ_s_lt, hσ_s_memU⟩ := exists_fineSubsets_slice hcard hμ_le
  have hσ_memU : ∀ ψ ∈ σ, {s : FineSubsets κ lam | ψ ∈ σ_s s} ∈ (U : Filter _) :=
    hσ_s_memU (U : Filter (FineSubsets κ lam)) hU_fine
  have hσ_s_mem : ∀ s : FineSubsets κ lam, σ_s s ∈ Q.sets := fun s ↦ by
    rw [hQ, mem_smallSubsetsSet_iff]; exact ⟨σ, hσ, hσ_s_sub s, hσ_s_lt s⟩
  let S_s : FineSubsets κ lam → Set (ι → L[[C]].SentenceInf ι) := fun s ↦
    {φs ∈ S | (BoundedFormulaInf.iSup φs : L[[C]].SentenceInf ι) ∈ σ_s s}
  have hchoice : ∀ s : FineSubsets κ lam,
      ∃ χ_s : (ι → L[[C]].SentenceInf ι) → L[[C]].SentenceInf ι,
        (∀ φs ∈ S_s s, χ_s φs ∈ Set.range φs) ∧ σ_s s ∪ χ_s '' S_s s ∈ Q.sets :=
    fun s ↦ Q.iSup_mem (σ_s s) (hσ_s_mem s) (S_s s) fun _ h ↦ h.2
  let χ_s : FineSubsets κ lam → (ι → L[[C]].SentenceInf ι) → L[[C]].SentenceInf ι :=
    fun s ↦ Classical.choose (hchoice s)
  obtain ⟨χ, hχ_range, hstab⟩ := exists_ultrafilter_choice U (.falsum : L[[C]].SentenceInf ι) S
    Set.range (fun φs hφs ↦ (isInfFormula_iSup_iff.mp (hinf _ (hS φs hφs))).2)
    (fun φs ↦ {s | (BoundedFormulaInf.iSup φs : L[[C]].SentenceInf ι) ∈ σ_s s})
    (fun φs hφs ↦ hσ_memU _ (hS φs hφs)) χ_s
    (fun s φs hφs hs ↦ (Classical.choose_spec (hchoice s)).1 φs ⟨hφs, hs⟩)
  have hS_lt : HasCardinalLT S μ := hasCardinalLT_of_mapsTo_inj hcard iSup_injective hS
  have hinf' : ∀ ψ ∈ σ ∪ χ '' S, IsInfFormula κ ψ := by
    rintro ψ (hψ | ⟨φs, hφs, rfl⟩)
    · exact hinf ψ hψ
    · obtain ⟨i, hi⟩ := hχ_range φs hφs
      exact hi ▸ (isInfFormula_iSup_iff.mp (hinf _ (hS φs hφs))).1 i
  have hcard' : HasCardinalLT (σ ∪ χ '' S : Set _) μ :=
    hasCardinalLT_union hμ.aleph0_le hcard (hasCardinalLT_image_lt hS_lt χ)
  refine ⟨χ, hχ_range, (isSmallSaturated_iff κ μ sets).mp hsat _ hinf' hcard'
    fun t htσ htκ ↦ ?_, hinf', hcard'⟩
  let t₁ : L[[C]].TheoryInf ι := t ∩ σ
  let t₂ : L[[C]].TheoryInf ι := t \ σ
  have ht₁_lt : HasCardinalLT t₁ κ := hasCardinalLT_of_subset htκ Set.inter_subset_left
  have hex : ∀ ψ : t₂, ∃ φs ∈ S, χ φs = ψ.1 := fun ψ ↦ (htσ ψ.2.1).resolve_left ψ.2.2
  let S_t : Set (ι → L[[C]].SentenceInf ι) := Set.range fun ψ : t₂ ↦ Classical.choose (hex ψ)
  have hSt_sub : S_t ⊆ S := fun _ ⟨ψ, hψ⟩ ↦ hψ ▸ (Classical.choose_spec (hex ψ)).1
  have hSt_lt : HasCardinalLT S_t κ :=
    (hasCardinalLT_of_subset htκ Set.sdiff_subset).of_surjective
      (fun ψ ↦ ⟨Classical.choose (hex ψ), ψ, rfl⟩) fun ⟨_, ψ, rfl⟩ ↦ ⟨ψ, rfl⟩
  let B : Set (FineSubsets κ lam) := ⋂ ψ : t₁, {s : FineSubsets κ lam | ψ.1 ∈ σ_s s}
  have hB : B ∈ U :=
    (cardinal_iInter_mem_lift (U : Filter (FineSubsets κ lam)) ht₁_lt _).mpr
      fun ψ ↦ hσ_memU ψ.1 ψ.2.2
  obtain ⟨s, hsB, hsSt⟩ := hstab S_t hSt_sub hSt_lt hB
  have hres : σ_s s ∪ χ_s s '' S_s s ∈ smallSubsetsSet sets κ :=
    hQ ▸ (Classical.choose_spec (hchoice s)).2
  refine (isTheorySubsetClosed_iff _).mp (isTheorySubsetClosed_smallSubsetsSet sets κ)
    (fun ψ hψ ↦ ?_) hres
  by_cases hψσ : ψ ∈ σ
  · exact Or.inl (Set.mem_iInter.mp hsB ⟨ψ, hψ, hψσ⟩)
  · let φs₀ := Classical.choose (hex ⟨ψ, hψ, hψσ⟩)
    have hφs₀_mem : φs₀ ∈ S_t := ⟨⟨ψ, hψ, hψσ⟩, rfl⟩
    obtain ⟨hmem_s, hchi_eq⟩ := hsSt φs₀ hφs₀_mem
    exact Or.inr ⟨φs₀, ⟨hSt_sub hφs₀_mem, hmem_s⟩,
      hchi_eq.trans (Classical.choose_spec (hex ⟨ψ, hψ, hψσ⟩)).2⟩

/-- Clause `(c6)` (`ex_mem`) for the `(2) → (1)` lift at arbitrary regular scale `μ` satisfying
`κ ≤ μ ≤ Order.succ lam` and `μ ≤ #C`, using a fine `κ`-complete ultrafilter on
`FineSubsets κ lam` and constant-permutation invariance. -/
theorem smallSat_ex_mem (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (hμ_le : Cardinal.lift.{uκ, uμ} μ ≤ Cardinal.lift.{uμ, uκ} (Order.succ lam))
    (hsc : Cardinal.IsLambdaStronglyCompact κ lam)
    (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C)
    {sets : Set (L[[C]].TheoryInf ι)} (hsat : IsSmallSaturated κ μ sets)
    (hinv : IsConstPermInvariant sets)
    (Q : InfConsistencyProperty L ι κ C κ) (hQ : Q.sets = smallSubsetsSet sets κ)
    {σ : L[[C]].TheoryInf ι} (hσ : σ ∈ sets)
    (hinf : ∀ φ ∈ σ, IsInfFormula κ φ)
    (hcard : Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ)
    (S : Set (L[[C]].BoundedFormulaInf ι Empty 1)) (hS : ∀ φ ∈ S, φ.ex ∈ σ) :
    ∃ w : L[[C]].BoundedFormulaInf ι Empty 1 → C,
      σ ∪ {ψ | ∃ φ ∈ S, ψ = φ.inst (L.con (w φ)).term} ∈ sets ∧
      (∀ ψ ∈ σ ∪ {ψ | ∃ φ ∈ S, ψ = φ.inst (L.con (w φ)).term}, IsInfFormula κ ψ) ∧
      Cardinal.lift.{uμ, max u uC v uι}
          #(σ ∪ {ψ | ∃ φ ∈ S, ψ = φ.inst (L.con (w φ)).term} : Set _) <
        Cardinal.lift.{max u uC v uι, uμ} μ := by
  classical
  rcases (isLambdaStronglyCompact_iff κ lam).mp hsc with ⟨_, _, U, hU_inter, hU_fine⟩
  have : CardinalInterFilter (U : Filter (FineSubsets κ lam)) κ := hU_inter
  obtain ⟨σ_s, hσ_s_sub, hσ_s_lt, hσ_s_memU⟩ := exists_fineSubsets_slice hcard hμ_le
  have hσ_memU : ∀ ψ ∈ σ, {s : FineSubsets κ lam | ψ ∈ σ_s s} ∈ (U : Filter _) :=
    hσ_s_memU (U : Filter (FineSubsets κ lam)) hU_fine
  have hσ_s_mem : ∀ s : FineSubsets κ lam, σ_s s ∈ Q.sets := fun s ↦ by
    rw [hQ, mem_smallSubsetsSet_iff]; exact ⟨σ, hσ, hσ_s_sub s, hσ_s_lt s⟩
  let S_s : FineSubsets κ lam → Set (L[[C]].BoundedFormulaInf ι Empty 1) := fun s ↦
    {φ ∈ S | φ.ex ∈ σ_s s}
  have hchoice : ∀ s : FineSubsets κ lam, ∃ w_s : L[[C]].BoundedFormulaInf ι Empty 1 → C,
      σ_s s ∪ {ψ | ∃ φ ∈ S_s s, ψ = φ.inst (L.con (w_s φ)).term} ∈ Q.sets :=
    fun s ↦ Q.ex_mem (σ_s s) (hσ_s_mem s) (S_s s) fun _ h ↦ h.2
  let w_s : FineSubsets κ lam → L[[C]].BoundedFormulaInf ι Empty 1 → C :=
    fun s ↦ Classical.choose (hchoice s)
  have hS_lt : HasCardinalLT S μ := hasCardinalLT_of_mapsTo_inj hcard ex_injective hS
  let C₀ : Set C := ⋃ φ ∈ σ, φ.constantSupport
  have hC₀ : HasCardinalLT C₀ μ :=
    card_biUnion_lt_of_isRegular hμ hcard (fun φ ↦ φ.constantSupport)
      fun φ hφ ↦ card_constantSupport_lt hμ hκμ (hinf φ hφ)
  obtain ⟨w₀, hw₀⟩ :=
    exists_witness_perm_of_fineSubsets hκ hμ hκμ hC U hS_lt C₀ hC₀ fun s a ↦ w_s s a.1
  have hneC : Nonempty C := nonempty_of_lift_le hμ hC
  let w : L[[C]].BoundedFormulaInf ι Empty 1 → C := fun φ ↦
    if h : φ ∈ S then w₀ ⟨φ, h⟩ else Classical.arbitrary C
  have himg_lt : HasCardinalLT {ψ | ∃ φ ∈ S, ψ = φ.inst (L.con (w φ)).term} μ :=
    hasCardinalLT_setOf_exists hS_lt fun φ ↦ φ.inst (L.con (w φ)).term
  have hinf' : ∀ ψ ∈ σ ∪ {ψ | ∃ φ ∈ S, ψ = φ.inst (L.con (w φ)).term}, IsInfFormula κ ψ := by
    rintro ψ (hψ | ⟨φ, hφ, rfl⟩)
    · exact hinf ψ hψ
    · exact (isInfFormula_ex_iff.mp (hinf φ.ex (hS φ hφ))).inst _
  have hcard' : HasCardinalLT (σ ∪ {ψ | ∃ φ ∈ S, ψ = φ.inst (L.con (w φ)).term} : Set _) μ :=
    hasCardinalLT_union hμ.aleph0_le hcard himg_lt
  refine ⟨w, (isSmallSaturated_iff κ μ sets).mp hsat _ hinf' hcard'
    fun t htσ htκ ↦ ?_, hinf', hcard'⟩
  let t₁ : L[[C]].TheoryInf ι := t ∩ σ
  let t₂ : L[[C]].TheoryInf ι := t \ σ
  have ht₁_lt : HasCardinalLT t₁ κ := hasCardinalLT_of_subset htκ Set.inter_subset_left
  have hex : ∀ ψ : t₂, ∃ a : S, a.1.inst (L.con (w a.1)).term = ψ.1 := fun ψ ↦ by
    obtain ⟨φ, hφ, hψ⟩ := (htσ ψ.2.1).resolve_left ψ.2.2
    exact ⟨⟨φ, hφ⟩, hψ.symm⟩
  let A_t : Set S := Set.range fun ψ : t₂ ↦ Classical.choose (hex ψ)
  have hAt_lt : HasCardinalLT A_t κ :=
    (hasCardinalLT_of_subset htκ Set.sdiff_subset).of_surjective
      (fun ψ ↦ ⟨Classical.choose (hex ψ), ψ, rfl⟩) fun ⟨_, ψ, rfl⟩ ↦ ⟨ψ, rfl⟩
  let C_fix₁ : Set C := ⋃ ψ ∈ t₁, ψ.constantSupport
  let C_fix₂ : Set C := ⋃ a ∈ A_t, a.1.constantSupport
  let C_fix : Set C := C_fix₁ ∪ C_fix₂
  have hCfix_sub : C_fix ⊆ C₀ := by
    rintro c (hc | hc)
    · obtain ⟨ψ, hψ, hcψ⟩ := Set.mem_iUnion₂.mp hc
      exact Set.mem_iUnion₂.mpr ⟨ψ, hψ.2, hcψ⟩
    · obtain ⟨a, _, hca⟩ := Set.mem_iUnion₂.mp hc
      rw [← constantSupport_ex a.1] at hca
      exact Set.mem_iUnion₂.mpr ⟨a.1.ex, hS a.1 a.2, hca⟩
  have hCfix_lt : HasCardinalLT C_fix κ :=
    hasCardinalLT_union hκ.aleph0_le
      (card_biUnion_lt_of_isRegular hκ ht₁_lt (fun ψ ↦ ψ.constantSupport)
        fun ψ hψ ↦ card_constantSupport_lt hκ le_rfl (hinf ψ hψ.2))
      (card_biUnion_lt_of_isRegular hκ hAt_lt (fun a ↦ a.1.constantSupport)
        fun a _ ↦ card_constantSupport_lt hκ le_rfl
          (isInfFormula_ex_iff.mp (hinf a.1.ex (hS a.1 a.2))))
  let ιE : Type (max u uC v uι) := t₁ ⊕ A_t
  have hιE_lt : HasCardinalLT ιE κ :=
    (hasCardinalLT_sum_iff t₁ A_t κ hκ.aleph0_le).mpr ⟨ht₁_lt, hAt_lt⟩
  let E : ιE → Set (FineSubsets κ lam) := Sum.elim
    (fun ψ ↦ {s | ψ.1 ∈ σ_s s}) (fun a ↦ {s | a.1.1.ex ∈ σ_s s})
  obtain ⟨s, π, hsE, hπfix, hπw⟩ := hw₀ A_t C_fix E hAt_lt hCfix_sub hCfix_lt hιE_lt
    fun i ↦ by rcases i with ψ | a; exacts [hσ_memU ψ.1 ψ.2.2, hσ_memU a.1.1.ex (hS a.1.1 a.1.2)]
  let u_s : L[[C]].TheoryInf ι :=
    t₁ ∪ {ψ | ∃ a ∈ A_t, ψ = a.1.inst (L.con (w_s s a.1)).term}
  have hus_sub : u_s ⊆ σ_s s ∪ {ψ | ∃ φ ∈ S_s s, ψ = φ.inst (L.con (w_s s φ)).term} := by
    rintro ψ (hψ | ⟨a, ha, rfl⟩)
    · exact Or.inl (hsE (Sum.inl ⟨ψ, hψ⟩))
    · exact Or.inr ⟨a.1, ⟨a.2, hsE (Sum.inr ⟨a, ha⟩)⟩, rfl⟩
  have hfull : σ_s s ∪ {ψ | ∃ φ ∈ S_s s, ψ = φ.inst (L.con (w_s s φ)).term} ∈
      smallSubsetsSet sets κ :=
    hQ ▸ (Classical.choose_spec (hchoice s))
  have hinv_u := (isConstPermInvariant_iff _).mp (hinv.smallSubsetsSet κ) π
    ((isTheorySubsetClosed_iff _).mp (isTheorySubsetClosed_smallSubsetsSet sets κ) hus_sub hfull)
  refine (isTheorySubsetClosed_iff _).mp (isTheorySubsetClosed_smallSubsetsSet sets κ)
    (fun ψ hψ ↦ ?_) hinv_u
  by_cases hψσ : ψ ∈ σ
  · refine ⟨ψ, Or.inl ⟨hψ, hψσ⟩, ?_⟩
    rw [withConstantsPerm_toLHom]
    exact lhomWithConstantsMap_onBoundedFormulaInf_eq_self (π : C → C) ψ fun c hc ↦
      hπfix c (Or.inl (Set.mem_iUnion₂.mpr ⟨ψ, ⟨hψ, hψσ⟩, hc⟩))
  · let a₀ := Classical.choose (hex ⟨ψ, hψ, hψσ⟩)
    have ha₀ : a₀ ∈ A_t := ⟨⟨ψ, hψ, hψσ⟩, rfl⟩
    refine ⟨a₀.1.inst (L.con (w_s s a₀.1)).term, Or.inr ⟨a₀, ha₀, rfl⟩, ?_⟩
    rw [withConstantsPerm_toLHom, inst_def, LHom.onBoundedFormulaInf_substBounds, ← inst_def]
    have ha₀_eq : (L.lhomWithConstantsMap π).onBoundedFormulaInf a₀.1 = a₀.1 :=
      lhomWithConstantsMap_onBoundedFormulaInf_eq_self (π : C → C) a₀.1 fun c hc ↦
        hπfix c (Or.inr (Set.mem_iUnion₂.mpr ⟨a₀, ha₀, hc⟩))
    have ht_eq : (L.lhomWithConstantsMap π).onTerm ((L.con (w_s s a₀.1)).term :
        L[[C]].Term (Empty ⊕ Fin 0)) = (L.con (w a₀.1)).term := by
      rw [lhomWithConstantsMap_onTerm_con, hπw a₀ ha₀]
      have hw_eq : w a₀.1 = w₀ a₀ := by dsimp [w]; simp only [a₀.2, dite_true]
      rw [hw_eq]
    rw [ha₀_eq, ht_eq]
    exact Classical.choose_spec (hex ⟨ψ, hψ, hψσ⟩)

/-- Clause `(c9)` (`eq_name`) for the `(2) → (1)` lift at arbitrary regular scale `μ` satisfying
`κ ≤ μ ≤ Order.succ lam` and `μ ≤ #C`, using a fine `κ`-complete ultrafilter on
`FineSubsets κ lam` and constant-permutation invariance. -/
theorem smallSat_eq_name (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (hμ_le : Cardinal.lift.{uκ, uμ} μ ≤ Cardinal.lift.{uμ, uκ} (Order.succ lam))
    (hsc : Cardinal.IsLambdaStronglyCompact κ lam)
    (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C)
    {sets : Set (L[[C]].TheoryInf ι)} (hsat : IsSmallSaturated κ μ sets)
    (hinv : IsConstPermInvariant sets)
    (Q : InfConsistencyProperty L ι κ C κ) (hQ : Q.sets = smallSubsetsSet sets κ)
    {σ : L[[C]].TheoryInf ι} (hσ : σ ∈ sets)
    (hinf : ∀ φ ∈ σ, IsInfFormula κ φ)
    (hcard : Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ)
    (T : Set (L[[C]].Term (Empty ⊕ Fin 0)))
    (hT : Cardinal.lift.{uμ, max u uC} #T < Cardinal.lift.{max u uC, uμ} μ) :
    ∃ w : L[[C]].Term (Empty ⊕ Fin 0) → C,
      σ ∪ {ψ | ∃ t ∈ T, ψ = BoundedFormulaInf.equal (L.con (w t)).term t} ∈ sets ∧
      (∀ ψ ∈ σ ∪ {ψ | ∃ t ∈ T, ψ = BoundedFormulaInf.equal (L.con (w t)).term t},
        IsInfFormula κ ψ) ∧
      Cardinal.lift.{uμ, max u uC v uι}
          #(σ ∪ {ψ | ∃ t ∈ T, ψ = BoundedFormulaInf.equal (L.con (w t)).term t} : Set _) <
        Cardinal.lift.{max u uC v uι, uμ} μ := by
  classical
  rcases (isLambdaStronglyCompact_iff κ lam).mp hsc with ⟨_, _, U, hU_inter, hU_fine⟩
  have : CardinalInterFilter (U : Filter (FineSubsets κ lam)) κ := hU_inter
  obtain ⟨σ_s, hσ_s_sub, hσ_s_lt, hσ_s_memU⟩ := exists_fineSubsets_slice hcard hμ_le
  obtain ⟨T_s, hT_s_sub, hT_s_lt, hT_s_memU⟩ := exists_fineSubsets_slice hT hμ_le
  have hσ_memU : ∀ ψ ∈ σ, {s : FineSubsets κ lam | ψ ∈ σ_s s} ∈ (U : Filter _) :=
    hσ_s_memU (U : Filter (FineSubsets κ lam)) hU_fine
  have hT_memU : ∀ t ∈ T, {s : FineSubsets κ lam | t ∈ T_s s} ∈ (U : Filter _) :=
    hT_s_memU (U : Filter (FineSubsets κ lam)) hU_fine
  have hσ_s_mem : ∀ s : FineSubsets κ lam, σ_s s ∈ Q.sets := fun s ↦ by
    rw [hQ, mem_smallSubsetsSet_iff]; exact ⟨σ, hσ, hσ_s_sub s, hσ_s_lt s⟩
  have hchoice : ∀ s : FineSubsets κ lam, ∃ w_s : L[[C]].Term (Empty ⊕ Fin 0) → C,
      σ_s s ∪ {ψ | ∃ t ∈ T_s s, ψ = BoundedFormulaInf.equal (L.con (w_s t)).term t} ∈ Q.sets :=
    fun s ↦ Q.eq_name (σ_s s) (hσ_s_mem s) (T_s s) (hT_s_lt s)
  let w_s : FineSubsets κ lam → L[[C]].Term (Empty ⊕ Fin 0) → C :=
    fun s ↦ Classical.choose (hchoice s)
  let C₀₁ : Set C := ⋃ φ ∈ σ, φ.constantSupport
  let C₀₂ : Set C := ⋃ t ∈ T, t.constantSupport
  let C₀ : Set C := C₀₁ ∪ C₀₂
  have hC₀ : HasCardinalLT C₀ μ :=
    hasCardinalLT_union hμ.aleph0_le
      (card_biUnion_lt_of_isRegular hμ hcard (fun φ ↦ φ.constantSupport)
        fun φ hφ ↦ card_constantSupport_lt hμ hκμ (hinf φ hφ))
      (card_biUnion_lt_of_isRegular hμ hT (fun t ↦ t.constantSupport) fun t _ ↦ by
        have : Finite t.constantSupport := t.finite_constantSupport.to_subtype
        exact hasCardinalLT_of_finite _ μ hμ.aleph0_le)
  obtain ⟨w₀, hw₀⟩ :=
    exists_witness_perm_of_fineSubsets hκ hμ hκμ hC U hT C₀ hC₀ fun s a ↦ w_s s a.1
  have hneC : Nonempty C := nonempty_of_lift_le hμ hC
  let w : L[[C]].Term (Empty ⊕ Fin 0) → C := fun t ↦
    if h : t ∈ T then w₀ ⟨t, h⟩ else Classical.arbitrary C
  have himg_lt : HasCardinalLT
      {ψ | ∃ t ∈ T, ψ = (BoundedFormulaInf.equal (L.con (w t)).term t : L[[C]].SentenceInf ι)}
      μ :=
    hasCardinalLT_setOf_exists hT fun t ↦ BoundedFormulaInf.equal (L.con (w t)).term t
  have hinf' : ∀ ψ ∈ σ ∪ {ψ | ∃ t ∈ T, ψ = BoundedFormulaInf.equal (L.con (w t)).term t},
      IsInfFormula κ ψ := by
    rintro ψ (hψ | ⟨t, _, rfl⟩)
    · exact hinf ψ hψ
    · exact isInfFormula_equal _ _
  have hcard' : HasCardinalLT
      (σ ∪ {ψ | ∃ t ∈ T, ψ = BoundedFormulaInf.equal (L.con (w t)).term t} : Set _) μ :=
    hasCardinalLT_union hμ.aleph0_le hcard himg_lt
  refine ⟨w, (isSmallSaturated_iff κ μ sets).mp hsat _ hinf' hcard'
    fun tsub htsub htκ ↦ ?_, hinf', hcard'⟩
  let t₁ : L[[C]].TheoryInf ι := tsub ∩ σ
  let t₂ : L[[C]].TheoryInf ι := tsub \ σ
  have ht₁_lt : HasCardinalLT t₁ κ := hasCardinalLT_of_subset htκ Set.inter_subset_left
  have hex : ∀ ψ : t₂, ∃ a : T,
      (BoundedFormulaInf.equal (L.con (w a.1)).term a.1 : L[[C]].SentenceInf ι) = ψ.1 := by
    intro ψ; obtain ⟨t, ht, hψ⟩ := (htsub ψ.2.1).resolve_left ψ.2.2; exact ⟨⟨t, ht⟩, hψ.symm⟩
  let A_t : Set T := Set.range fun ψ : t₂ ↦ Classical.choose (hex ψ)
  have hAt_lt : HasCardinalLT A_t κ :=
    (hasCardinalLT_of_subset htκ Set.sdiff_subset).of_surjective
      (fun ψ ↦ ⟨Classical.choose (hex ψ), ψ, rfl⟩) fun ⟨_, ψ, rfl⟩ ↦ ⟨ψ, rfl⟩
  let C_fix₁ : Set C := ⋃ ψ ∈ t₁, ψ.constantSupport
  let C_fix₂ : Set C := ⋃ a ∈ A_t, a.1.constantSupport
  let C_fix : Set C := C_fix₁ ∪ C_fix₂
  have hCfix_sub : C_fix ⊆ C₀ := by
    rintro c (hc | hc)
    · obtain ⟨ψ, hψ, hcψ⟩ := Set.mem_iUnion₂.mp hc
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨ψ, hψ.2, hcψ⟩)
    · obtain ⟨a, _, hca⟩ := Set.mem_iUnion₂.mp hc
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨a.1, a.2, hca⟩)
  have hCfix_lt : HasCardinalLT C_fix κ :=
    hasCardinalLT_union hκ.aleph0_le
      (card_biUnion_lt_of_isRegular hκ ht₁_lt (fun ψ ↦ ψ.constantSupport)
        fun ψ hψ ↦ card_constantSupport_lt hκ le_rfl (hinf ψ hψ.2))
      (card_biUnion_lt_of_isRegular hκ hAt_lt (fun a ↦ a.1.constantSupport) fun a _ ↦ by
        have : Finite a.1.constantSupport := a.1.finite_constantSupport.to_subtype
        exact hasCardinalLT_of_finite _ κ hκ.aleph0_le)
  let ιE : Type (max u uC v uι) := t₁ ⊕ A_t
  have hιE_lt : HasCardinalLT ιE κ :=
    (hasCardinalLT_sum_iff t₁ A_t κ hκ.aleph0_le).mpr ⟨ht₁_lt, hAt_lt⟩
  let E : ιE → Set (FineSubsets κ lam) := Sum.elim
    (fun ψ ↦ {s | ψ.1 ∈ σ_s s}) (fun a ↦ {s | a.1.1 ∈ T_s s})
  obtain ⟨s, π, hsE, hπfix, hπw⟩ := hw₀ A_t C_fix E hAt_lt hCfix_sub hCfix_lt hιE_lt
    fun i ↦ by rcases i with ψ | a; exacts [hσ_memU ψ.1 ψ.2.2, hT_memU a.1.1 a.1.2]
  let u_s : L[[C]].TheoryInf ι :=
    t₁ ∪ {ψ | ∃ a ∈ A_t, ψ = BoundedFormulaInf.equal (L.con (w_s s a.1)).term a.1}
  have hus_sub : u_s ⊆ σ_s s ∪ {ψ | ∃ t ∈ T_s s,
      ψ = BoundedFormulaInf.equal (L.con (w_s s t)).term t} := by
    rintro ψ (hψ | ⟨a, ha, rfl⟩)
    · exact Or.inl (hsE (Sum.inl ⟨ψ, hψ⟩))
    · exact Or.inr ⟨a.1, hsE (Sum.inr ⟨a, ha⟩), rfl⟩
  have hfull : σ_s s ∪ {ψ | ∃ t ∈ T_s s,
      ψ = BoundedFormulaInf.equal (L.con (w_s s t)).term t} ∈ smallSubsetsSet sets κ :=
    hQ ▸ (Classical.choose_spec (hchoice s))
  have hinv_u := (isConstPermInvariant_iff _).mp (hinv.smallSubsetsSet κ) π
    ((isTheorySubsetClosed_iff _).mp (isTheorySubsetClosed_smallSubsetsSet sets κ) hus_sub hfull)
  refine (isTheorySubsetClosed_iff _).mp (isTheorySubsetClosed_smallSubsetsSet sets κ)
    (fun ψ hψ ↦ ?_) hinv_u
  by_cases hψσ : ψ ∈ σ
  · refine ⟨ψ, Or.inl ⟨hψ, hψσ⟩, ?_⟩
    rw [withConstantsPerm_toLHom]
    exact lhomWithConstantsMap_onBoundedFormulaInf_eq_self (π : C → C) ψ fun c hc ↦
      hπfix c (Or.inl (Set.mem_iUnion₂.mpr ⟨ψ, ⟨hψ, hψσ⟩, hc⟩))
  · let a₀ := Classical.choose (hex ⟨ψ, hψ, hψσ⟩)
    have ha₀ : a₀ ∈ A_t := ⟨⟨ψ, hψ, hψσ⟩, rfl⟩
    refine ⟨BoundedFormulaInf.equal (L.con (w_s s a₀.1)).term a₀.1, Or.inr ⟨a₀, ha₀, rfl⟩, ?_⟩
    rw [withConstantsPerm_toLHom, LHom.onBoundedFormulaInf_equal,
      lhomWithConstantsMap_onTerm_con, hπw a₀ ha₀]
    have ha₀_term : (L.lhomWithConstantsMap π).onTerm a₀.1 = a₀.1 :=
      lhomWithConstantsMap_onTerm_eq_self (π : C → C) a₀.1 fun c hc ↦
        hπfix c (Or.inr (Set.mem_iUnion₂.mpr ⟨a₀, ha₀, hc⟩))
    have hw_eq : w a₀.1 = w₀ a₀ := by dsimp [w]; simp only [a₀.2, dite_true]
    rw [ha₀_term, ← hw_eq]
    exact Classical.choose_spec (hex ⟨ψ, hψ, hψσ⟩)

end UltrafilterClauses

/-! ### Lifted Consistency Properties and `(1) ↔ (2)` Equivalences -/

namespace InfConsistencyProperty

section Equivalence

/-- Scale-generalized Theorem 4 `(2) → (1)` (Compactness): for regular `κ` and `μ` with
`κ ≤ μ ≤ Order.succ lam`, `κ` `lam`-strongly compact, `μ ≤ #C`, and `sets`
`(κ, μ)`-small-saturated and constant-permutation invariant, a `κ`-consistency property on
`smallSubsetsSet sets κ` lifts to a `μ`-consistency property on the `(κ, μ)`-sized members of
`sets`. -/
noncomputable def ofSmallSubsetsAt {L : Language.{u, v}} {ι : Type uι} {κ lam : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (hμ_le : Cardinal.lift.{uκ, uμ} μ ≤ Cardinal.lift.{uμ, uκ} (Order.succ lam))
    (hsc : Cardinal.IsLambdaStronglyCompact κ lam)
    (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C)
    {sets : Set (L[[C]].TheoryInf ι)} (hsat : IsSmallSaturated κ μ sets)
    (hinv : IsConstPermInvariant sets)
    (Q : InfConsistencyProperty L ι κ C κ) (hQ : Q.sets = smallSubsetsSet sets κ) :
    InfConsistencyProperty L ι κ C μ where
  sets := {σ ∈ sets | (∀ φ ∈ σ, IsInfFormula κ φ) ∧
    Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ}
  isInf _ hs := hs.2.1
  card_lt _ hs := hs.2.2
  no_contradiction _ hs φ hφ hnφ := smallSat_no_contradiction hκ Q hQ hs.1 φ hφ hnφ
  not_mem _ hs S hS := smallSat_not_mem hκ hμ hsat Q hQ hs.1 hs.2.1 hs.2.2 S hS
  iInf_mem _ hs S hS := smallSat_iInf_mem hκ hμ hκμ hsat Q hQ hs.1 hs.2.1 hs.2.2 S hS
  all_mem _ hs S hS D hD := smallSat_all_mem hκ hμ hsat Q hQ hs.1 hs.2.1 hs.2.2 S hS D hD
  iSup_mem _ hs S hS := smallSat_iSup_mem hμ hμ_le hsc hsat Q hQ hs.1 hs.2.1 hs.2.2 S hS
  ex_mem _ hs S hS :=
    smallSat_ex_mem hκ hμ hκμ hμ_le hsc hC hsat hinv Q hQ hs.1 hs.2.1 hs.2.2 S hS
  eq_symm _ hs S hS := smallSat_eq_symm hκ hμ hsat Q hQ hs.1 hs.2.1 hs.2.2 S hS
  eq_subst _ hs S hS_card hS :=
    smallSat_eq_subst hκ hμ hsat Q hQ hs.1 hs.2.1 hs.2.2 S hS_card hS
  eq_name _ hs T hT :=
    smallSat_eq_name hκ hμ hκμ hμ_le hsc hC hsat hinv Q hQ hs.1 hs.2.1 hs.2.2 T hT

/-- Underlying set family of `ofSmallSubsetsAt`. -/
theorem ofSmallSubsetsAt_sets {L : Language.{u, v}} {ι : Type uι} {κ lam : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (hμ_le : Cardinal.lift.{uκ, uμ} μ ≤ Cardinal.lift.{uμ, uκ} (Order.succ lam))
    (hsc : Cardinal.IsLambdaStronglyCompact κ lam)
    (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C)
    {sets : Set (L[[C]].TheoryInf ι)} (hsat : IsSmallSaturated κ μ sets)
    (hinv : IsConstPermInvariant sets)
    (Q : InfConsistencyProperty L ι κ C κ) (hQ : Q.sets = smallSubsetsSet sets κ) :
    (ofSmallSubsetsAt hκ hμ hκμ hμ_le hsc hC hsat hinv Q hQ).sets =
      {σ ∈ sets | (∀ φ ∈ σ, IsInfFormula κ φ) ∧
        Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ} :=
  Eq.symm rfl

/-- Membership characterization for `ofSmallSubsetsAt`. -/
@[simp]
theorem mem_ofSmallSubsetsAt_iff {L : Language.{u, v}} {ι : Type uι} {κ lam : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} {hκ : κ.IsRegular} {hμ : μ.IsRegular}
    {hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ}
    {hμ_le : Cardinal.lift.{uκ, uμ} μ ≤ Cardinal.lift.{uμ, uκ} (Order.succ lam)}
    {hsc : Cardinal.IsLambdaStronglyCompact κ lam}
    {hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C}
    {sets : Set (L[[C]].TheoryInf ι)} {hsat : IsSmallSaturated κ μ sets}
    {hinv : IsConstPermInvariant sets}
    {Q : InfConsistencyProperty L ι κ C κ} {hQ : Q.sets = smallSubsetsSet sets κ}
    {σ : L[[C]].TheoryInf ι} :
    σ ∈ ofSmallSubsetsAt hκ hμ hκμ hμ_le hsc hC hsat hinv Q hQ ↔
      σ ∈ sets ∧ (∀ φ ∈ σ, IsInfFormula κ φ) ∧
        Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ :=
  Iff.rfl

/-- Scale-generalized Theorem 4 `(1) ↔ (2)` (Compactness): for regular `κ` and `μ` with
`κ ≤ μ ≤ Order.succ lam`, `κ` `lam`-strongly compact, `μ ≤ #C`, and any `(κ, μ)`-sized
`(κ, μ)`-small-saturated constant-permutation invariant family `sets`, `sets` is a `μ`-consistency
property if and only if `smallSubsetsSet sets κ` is a `κ`-consistency property. -/
theorem smallSubsets_consistencyProperty_at_iff {L : Language.{u, v}} {ι : Type uι}
    {κ lam : Cardinal.{uκ}} {C : Type uC} {μ : Cardinal.{uμ}}
    (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (hμ_le : Cardinal.lift.{uκ, uμ} μ ≤ Cardinal.lift.{uμ, uκ} (Order.succ lam))
    (hsc : Cardinal.IsLambdaStronglyCompact κ lam)
    (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C)
    (sets : Set (L[[C]].TheoryInf ι)) (hinf : ∀ σ ∈ sets, ∀ φ ∈ σ, IsInfFormula κ φ)
    (hcard : ∀ σ ∈ sets,
      Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ)
    (hsat : IsSmallSaturated κ μ sets) (hinv : IsConstPermInvariant sets) :
    (∃ P : InfConsistencyProperty L ι κ C μ, P.sets = sets) ↔
      (∃ Q : InfConsistencyProperty L ι κ C κ, Q.sets = smallSubsetsSet sets κ) := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P.smallSubsetsFamily hκ hκμ, P.smallSubsetsFamily_sets hκ hκμ⟩
  · rintro ⟨Q, hQ⟩
    refine ⟨ofSmallSubsetsAt hκ hμ hκμ hμ_le hsc hC hsat hinv Q hQ, ?_⟩
    ext σ; rw [mem_sets, mem_ofSmallSubsetsAt_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hinf σ h, hcard σ h⟩⟩

/-- Theorem 4 `(2) → (1)` (Compactness) at successor scale `Order.succ lam`. -/
noncomputable def ofSmallSubsets {L : Language.{u, v}} {ι : Type uι} {κ lam : Cardinal.{uκ}}
    {C : Type uC} (hκ : κ.IsRegular) (hsc : Cardinal.IsLambdaStronglyCompact κ lam)
    (hC : Cardinal.lift.{uC, uκ} (Order.succ lam) ≤ Cardinal.lift.{uκ, uC} #C)
    {sets : Set (L[[C]].TheoryInf ι)} (hsat : IsSmallSaturated κ (Order.succ lam) sets)
    (hinv : IsConstPermInvariant sets)
    (Q : InfConsistencyProperty L ι κ C κ) (hQ : Q.sets = smallSubsetsSet sets κ) :
    InfConsistencyProperty L ι κ C (Order.succ lam) :=
  ofSmallSubsetsAt hκ (Cardinal.isRegular_succ (hκ.aleph0_le.trans hsc.le))
    (Cardinal.lift_le.mpr (hsc.le.trans (Order.lt_succ lam).le)) le_rfl hsc hC hsat hinv Q hQ

/-- Underlying set family of `ofSmallSubsets`. -/
theorem ofSmallSubsets_sets {L : Language.{u, v}} {ι : Type uι} {κ lam : Cardinal.{uκ}}
    {C : Type uC} (hκ : κ.IsRegular) (hsc : Cardinal.IsLambdaStronglyCompact κ lam)
    (hC : Cardinal.lift.{uC, uκ} (Order.succ lam) ≤ Cardinal.lift.{uκ, uC} #C)
    {sets : Set (L[[C]].TheoryInf ι)} (hsat : IsSmallSaturated κ (Order.succ lam) sets)
    (hinv : IsConstPermInvariant sets)
    (Q : InfConsistencyProperty L ι κ C κ) (hQ : Q.sets = smallSubsetsSet sets κ) :
    (ofSmallSubsets hκ hsc hC hsat hinv Q hQ).sets =
      {σ ∈ sets | (∀ φ ∈ σ, IsInfFormula κ φ) ∧
        Cardinal.lift.{uκ, max u uC v uι} #σ <
          Cardinal.lift.{max u uC v uι, uκ} (Order.succ lam)} :=
  Eq.symm rfl

/-- Membership characterization for `ofSmallSubsets`. -/
@[simp]
theorem mem_ofSmallSubsets_iff {L : Language.{u, v}} {ι : Type uι} {κ lam : Cardinal.{uκ}}
    {C : Type uC} {hκ : κ.IsRegular} {hsc : Cardinal.IsLambdaStronglyCompact κ lam}
    {hC : Cardinal.lift.{uC, uκ} (Order.succ lam) ≤ Cardinal.lift.{uκ, uC} #C}
    {sets : Set (L[[C]].TheoryInf ι)} {hsat : IsSmallSaturated κ (Order.succ lam) sets}
    {hinv : IsConstPermInvariant sets}
    {Q : InfConsistencyProperty L ι κ C κ} {hQ : Q.sets = smallSubsetsSet sets κ}
    {σ : L[[C]].TheoryInf ι} :
    σ ∈ ofSmallSubsets hκ hsc hC hsat hinv Q hQ ↔
      σ ∈ sets ∧ (∀ φ ∈ σ, IsInfFormula κ φ) ∧
        Cardinal.lift.{uκ, max u uC v uι} #σ <
          Cardinal.lift.{max u uC v uι, uκ} (Order.succ lam) :=
  Iff.rfl

/-- Theorem 4 `(1) ↔ (2)` (Compactness) at successor scale `Order.succ lam`. -/
theorem smallSubsets_consistencyProperty_iff {L : Language.{u, v}} {ι : Type uι}
    {κ lam : Cardinal.{uκ}} {C : Type uC}
    (hκ : κ.IsRegular) (hsc : Cardinal.IsLambdaStronglyCompact κ lam)
    (hC : Cardinal.lift.{uC, uκ} (Order.succ lam) ≤ Cardinal.lift.{uκ, uC} #C)
    (sets : Set (L[[C]].TheoryInf ι)) (hinf : ∀ σ ∈ sets, ∀ φ ∈ σ, IsInfFormula κ φ)
    (hcard : ∀ σ ∈ sets,
      Cardinal.lift.{uκ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uκ} (Order.succ lam))
    (hsat : IsSmallSaturated κ (Order.succ lam) sets) (hinv : IsConstPermInvariant sets) :
    (∃ P : InfConsistencyProperty L ι κ C (Order.succ lam), P.sets = sets) ↔
      (∃ Q : InfConsistencyProperty L ι κ C κ, Q.sets = smallSubsetsSet sets κ) :=
  smallSubsets_consistencyProperty_at_iff hκ
    (Cardinal.isRegular_succ (hκ.aleph0_le.trans hsc.le))
    (Cardinal.lift_le.mpr (hsc.le.trans (Order.lt_succ lam).le)) le_rfl hsc hC sets hinf hcard
    hsat hinv

/-- Theorem 4 `(1) ↔ (2)` (Compactness) at regular scale `lam` itself: for regular `κ` and
`lam` with `κ` `lam`-strongly compact, `lam ≤ #C`, and any `(κ, lam)`-sized
`(κ, lam)`-small-saturated constant-permutation invariant family `sets`, `sets` is a
`lam`-consistency property iff `smallSubsetsSet sets κ` is a `κ`-consistency property. -/
theorem smallSubsets_consistencyProperty_self_iff {L : Language.{u, v}} {ι : Type uι}
    {κ lam : Cardinal.{uκ}} {C : Type uC} (hκ : κ.IsRegular) (hlam : lam.IsRegular)
    (hsc : Cardinal.IsLambdaStronglyCompact κ lam)
    (hC : Cardinal.lift.{uC, uκ} lam ≤ Cardinal.lift.{uκ, uC} #C)
    (sets : Set (L[[C]].TheoryInf ι)) (hinf : ∀ σ ∈ sets, ∀ φ ∈ σ, IsInfFormula κ φ)
    (hcard : ∀ σ ∈ sets,
      Cardinal.lift.{uκ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uκ} lam)
    (hsat : IsSmallSaturated κ lam sets) (hinv : IsConstPermInvariant sets) :
    (∃ P : InfConsistencyProperty L ι κ C lam, P.sets = sets) ↔
      (∃ Q : InfConsistencyProperty L ι κ C κ, Q.sets = smallSubsetsSet sets κ) :=
  smallSubsets_consistencyProperty_at_iff hκ hlam (Cardinal.lift_le.mpr hsc.le)
    (Cardinal.lift_le.mpr (Order.lt_succ lam).le) hsc hC sets hinf hcard hsat hinv

end Equivalence

end InfConsistencyProperty

end Papers.arxiv_2609_26509
