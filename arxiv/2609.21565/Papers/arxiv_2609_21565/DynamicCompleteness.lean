module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Li, Jialiang Yan, "Logics of Filter
   Bubbles", arXiv:2609.21565 (v1), https://arxiv.org/abs/2609.21565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21565.DynamicHilbert
public import Papers.arxiv_2609_21565.StaticCompleteness

/-!
# Dynamic Reduction, Strong Completeness of $H_D$, and Decidability of $\mathcal{L}_D$

This module formalizes the dynamic reduction lemma, soundness and strong completeness of $H_D$,
and decidability of $\mathcal{L}_D$ from Section 4.4 of Li and Yan's *Logics of Filter Bubbles*
(`arXiv:2609.21565v1`):

- **Dynamic reduction (Lemma 4.3)**: single-update elimination `elimUpdateStep`
  ($R_{\mathcal{F}} : \mathcal{L}_0 \to \mathcal{L}_0$), full update elimination `elimUpdates`
  ($U : \mathcal{L}_D \to \mathcal{L}_0$), threshold elimination `elimThresholds`
  ($T : \mathcal{L}_0 \to \mathcal{L}_@$), composite reduction `dynRed`
  ($\mathrm{red} = T \circ U : \mathcal{L}_D \to \mathcal{L}_@$), comparison-parametrized
  procedure `dynRedWith` and derivation constructor `dynRedDerivWith`, threshold-freeness
  `isThresholdFree_dynRed`, derivation tree `dynRedDeriv`, and provable equivalence
  `hdProvable_dynRed` ($\vdash_{H_D} \varphi \leftrightarrow \mathrm{red}(\varphi)$).
- **Model conversion on $\mathcal{L}_@$**: relation regeneration `StaticModel.toNetworkModel`
  preserving domain, nominal denotations, atomic valuations, and satisfaction of all
  threshold-free formulas (`StaticModel.satisfies_toNetworkModel_iff`), yielding equivalence of
  static and network satisfiability/validity on $\mathcal{L}_@$.
- **Strong completeness of $H_D$ (Theorem 4.4)**: `hdProves_iff_dynamicConsequence`
  ($\Gamma \vdash_{H_D} \varphi \iff \Gamma \models \varphi$ over network models).
- **Decidability of $\mathcal{L}_D$ (Corollary 4.5)**: Boolean decision procedures
  `decideDynamicSatisfiableWith`, `decideDynamicValidWith`, `decideDynamicSatisfiable`, and
  `decideDynamicValid` with soundness/completeness equivalences and `DecidablePred` instances.

## Main declarations

- `Papers.arxiv_2609_21565.elimUpdateStep`, `Papers.arxiv_2609_21565.elimUpdates`,
  `Papers.arxiv_2609_21565.elimThresholds`, `Papers.arxiv_2609_21565.dynRed`,
  `Papers.arxiv_2609_21565.dynRedWith`, `Papers.arxiv_2609_21565.dynRedDeriv`,
  `Papers.arxiv_2609_21565.dynRedDerivWith`, `Papers.arxiv_2609_21565.hdProvable_dynRed`
- `Papers.arxiv_2609_21565.StaticModel.toNetworkModel`,
  `Papers.arxiv_2609_21565.StaticModel.isNetworkModel_toNetworkModel`,
  `Papers.arxiv_2609_21565.StaticModel.satisfies_toNetworkModel_iff`
- `Papers.arxiv_2609_21565.hdProves_iff_dynamicConsequence`
- `Papers.arxiv_2609_21565.decideDynamicSatisfiableWith`,
  `Papers.arxiv_2609_21565.decideDynamicValidWith`,
  `Papers.arxiv_2609_21565.decideDynamicSatisfiable`,
  `Papers.arxiv_2609_21565.decideDynamicValid`

## Source correspondence

- `main.tex`:
  - Section 4.4 (Lemma 4.3, Theorem 4.4, Corollary 4.5)

## Formalization Notes

Effective dynamic reduction (`updatedSimilarityWith`, `elimUpdateStepWith`, `elimUpdatesWith`,
`elimThresholdsWith`, `dynRedWith`, `dynRedDerivWith`) and dynamic decidability procedures
(`decideDynamicSatisfiableWith`, `decideDynamicValidWith`, `decideDynamicSatisfiable`,
`decideDynamicValid`, and `DecidablePred` instances) take `[Inhabited P]`, `[FinEnum P]`,
`[FinEnum Ω]`, `[EffectiveFeed]` / `[EffectiveFeeds]`, and `[DecidableGridComparison]` so that
every translation, derivation construction, and truth-table decision procedure is computable.
-/

public section

namespace Papers.arxiv_2609_21565

open scoped ThresholdGrid

universe uP uO uA

/-! ### Derived Bridge Forms for $(\mathrm{Net}_r)$ and $(\mathrm{RA}\text{-}\mathbb{T}_r)$ -/

section NoncomputableAxiomAdapters

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Propositional equivalence derivation between `exactProfileListWith` and `exactProfile`. -/
private noncomputable def hdTreeExactProfileEquiv [Nonempty P] [Fintype P] [DecidableEq P]
    [Fintype Ω] [NeZero m] (δ : Set P → Set P → ℝ) (Feeds : Set (FeedModel P Ω m))
    (S : Finset P) :
    HDDerivTree δ Feeds
      (((StaticFormula.exactProfileListWith (Classical.arbitrary P)
          (Finset.univ : Finset P).toList S).toDynamic Feeds).iff
        ((StaticFormula.exactProfile S).toDynamic Feeds)) :=
  .taut fun w ↦ by
    classical
    have h1 : ∀ l : List (StaticFormula P Ω m),
        ((StaticFormula.conjListWith (Classical.arbitrary P) l).toDynamic Feeds).propEval w =
          true ↔ ∀ φ ∈ l, (φ.toDynamic Feeds).propEval w = true := by
      intro l
      rw [StaticFormula.toDynamic_conjListWith, DynamicFormula.propEval_conjListWith]
      simp only [List.mem_map]
      exact ⟨fun h φ hφ ↦ h _ ⟨φ, hφ, rfl⟩, by rintro h _ ⟨φ, hφ, rfl⟩; exact h φ hφ⟩
    have h2 : ∀ l : List (StaticFormula P Ω m),
        ((StaticFormula.conjList l).toDynamic Feeds).propEval w = true ↔
          ∀ φ ∈ l, (φ.toDynamic Feeds).propEval w = true := by
      intro l
      rw [StaticFormula.toDynamic_conjList, DynamicFormula.propEval_conjList]
      simp only [List.mem_map]
      exact ⟨fun h φ hφ ↦ h _ ⟨φ, hφ, rfl⟩, by rintro h _ ⟨φ, hφ, rfl⟩; exact h φ hφ⟩
    rw [DynamicFormula.propEval_iff, beq_iff_eq, Bool.eq_iff_iff,
      StaticFormula.exactProfile_def, StaticFormula.exactProfileListWith_def,
      StaticFormula.toDynamic_and, StaticFormula.toDynamic_and,
      DynamicFormula.propEval_and, DynamicFormula.propEval_and,
      Bool.and_eq_true, Bool.and_eq_true,
      StaticFormula.bigAnd_def, StaticFormula.bigAnd_def, h1, h1, h2, h2]
    simp only [List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
      true_and, decide_eq_true_eq, Finset.mem_sdiff]

/-- Network base scheme $(\mathrm{Net}_r)$ in `bigOr` / `exactProfile` form. -/
noncomputable def HDDerivTree.axNet [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {δ : Set P → Set P → ℝ} {Feeds : Set (FeedModel P Ω m)}
    (r : ThresholdGrid m) (φ : DynamicFormula P Ω m Feeds) :
    HDDerivTree δ Feeds ((DynamicFormula.dia r φ).iff
      (DynamicFormula.bigOr (similarityPairs δ r) fun st ↦
        .and ((StaticFormula.exactProfile st.1).toDynamic Feeds)
          (DynamicFormula.bigOr Finset.univ fun j ↦
            .at j (.and ((StaticFormula.exactProfile st.2).toDynamic Feeds) φ)))) := by
  classical
  let decP : DecidableEq P := Classical.decEq P
  let p₀ : P := Classical.arbitrary P
  let LP : List P := (Finset.univ : Finset P).toList
  let LΩ : List Ω := (Finset.univ : Finset Ω).toList
  let cmp : Finset P → Finset P → ThresholdGrid m → Bool :=
    fun S T r' ↦ @decide (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r') (Classical.propDecidable _)
  have hLP : ∀ p : P, p ∈ LP := fun p ↦ Finset.mem_toList.mpr (Finset.mem_univ p)
  have hLΩ : ∀ j : Ω, j ∈ LΩ := fun j ↦ Finset.mem_toList.mpr (Finset.mem_univ j)
  have hcmp : ∀ (S T : Finset P) (r' : ThresholdGrid m),
      cmp S T r' = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r' :=
    fun S T r' ↦ @decide_eq_true_iff _ (Classical.propDecidable _)
  have hAx := HDDerivTree.axNetWith (δ := δ) (Feeds := Feeds)
    p₀ LP hLP LΩ hLΩ cmp hcmp r φ
  let fWith : Finset P × Finset P → DynamicFormula P Ω m Feeds := fun st ↦
    .and ((StaticFormula.exactProfileListWith p₀ LP st.1).toDynamic Feeds)
      (DynamicFormula.disjListWith p₀ (LΩ.map fun j ↦
        .at j (.and ((StaticFormula.exactProfileListWith p₀ LP st.2).toDynamic Feeds) φ)))
  let fBig : Finset P × Finset P → DynamicFormula P Ω m Feeds := fun st ↦
    .and ((StaticFormula.exactProfile st.1).toDynamic Feeds)
      (DynamicFormula.bigOr Finset.univ fun j ↦
        .at j (.and ((StaticFormula.exactProfile st.2).toDynamic Feeds) φ))
  have hCong : HDDerivTree δ Feeds
      ((DynamicFormula.disjListWith p₀ ((similarityPairsListWith LP cmp r).map fWith)).iff
        (DynamicFormula.disjListWith p₀ ((similarityPairsListWith LP cmp r).map fBig))) := by
    refine hdTreeDisjListWithCongr p₀ (by simp) fun k hk₁ hk₂ ↦ ?_
    have hk : k < (similarityPairsListWith LP cmp r).length := by simpa using hk₁
    let st := (similarityPairsListWith LP cmp r)[k]'hk
    have hmem1 : ((similarityPairsListWith LP cmp r).map fWith)[k]'hk₁ = fWith st := by simp [st]
    have hmem2 : ((similarityPairsListWith LP cmp r).map fBig)[k]'hk₂ = fBig st := by simp [st]
    rw [hmem1, hmem2]
    have hInner1 : HDDerivTree δ Feeds
        ((DynamicFormula.disjListWith p₀ (LΩ.map fun j ↦
            .at j (.and ((StaticFormula.exactProfileListWith p₀ LP st.2).toDynamic Feeds) φ))).iff
          (DynamicFormula.disjListWith p₀ (LΩ.map fun j ↦
            .at j (.and ((StaticFormula.exactProfile st.2).toDynamic Feeds) φ)))) := by
      refine hdTreeDisjListWithCongr p₀ (by simp) fun m₁ hm₁ hm₂ ↦ ?_
      have hm : m₁ < LΩ.length := by simpa using hm₁
      let j := LΩ[m₁]'hm
      have hL1 : (LΩ.map fun j ↦
          DynamicFormula.at j (.and ((StaticFormula.exactProfileListWith p₀ LP st.2).toDynamic
            Feeds) φ))[m₁]'hm₁ =
          DynamicFormula.at j (.and ((StaticFormula.exactProfileListWith p₀ LP st.2).toDynamic
            Feeds) φ) := by simp [j]
      have hL2 : (LΩ.map fun j ↦
          DynamicFormula.at j (.and ((StaticFormula.exactProfile st.2).toDynamic Feeds)
            φ))[m₁]'hm₂ =
          DynamicFormula.at j (.and ((StaticFormula.exactProfile st.2).toDynamic Feeds)
            φ) := by simp [j]
      rw [hL1, hL2]
      exact .repl (.at j (.andLeft .hole φ)) (hdTreeExactProfileEquiv δ Feeds st.2)
    have hInner2 : HDDerivTree δ Feeds
        ((DynamicFormula.disjListWith p₀ (LΩ.map fun j ↦
            .at j (.and ((StaticFormula.exactProfile st.2).toDynamic Feeds) φ))).iff
          (DynamicFormula.bigOr Finset.univ fun j ↦
            .at j (.and ((StaticFormula.exactProfile st.2).toDynamic Feeds) φ))) :=
      .taut fun w ↦ by
        dsimp only [LΩ]
        rw [DynamicFormula.propEval_iff, beq_iff_eq, Bool.eq_iff_iff,
          DynamicFormula.bigOr_def, DynamicFormula.propEval_disjListWith,
          DynamicFormula.propEval_disjList]
    exact hdTreeAndCongr (hdTreeExactProfileEquiv δ Feeds st.1)
      (hdTreeIffTrans hInner1 hInner2)
  have hExt : HDDerivTree δ Feeds
      ((DynamicFormula.disjListWith p₀ ((similarityPairsListWith LP cmp r).map fBig)).iff
        (DynamicFormula.bigOr (similarityPairs δ r) fBig)) :=
    .taut fun w ↦ by
      rw [DynamicFormula.propEval_iff, beq_iff_eq, Bool.eq_iff_iff,
        DynamicFormula.bigOr_def, DynamicFormula.propEval_disjListWith,
        DynamicFormula.propEval_disjList]
      simp only [List.mem_map, Finset.mem_toList, mem_similarityPairs_iff]
      refine ⟨fun ⟨ψ, ⟨st, hst, hψ⟩, hw⟩ ↦ ?_, fun ⟨ψ, ⟨st, hst, hψ⟩, hw⟩ ↦ ?_⟩
      · exact ⟨ψ, ⟨st, (mem_similarityPairsListWith hLP hcmp r st).mp hst, hψ⟩, hw⟩
      · exact ⟨ψ, ⟨st, (mem_similarityPairsListWith hLP hcmp r st).mpr hst, hψ⟩, hw⟩
  exact hdTreeIffTrans hAx (hdTreeIffTrans hCong hExt)

/-- Propositional equivalence derivation between `profileFormulaListWith` and `profileFormula`. -/
noncomputable def hdTreeProfileFormulaEquiv [Nonempty P] [Fintype P] [DecidableEq P] [Fintype Ω]
    [NeZero m] (δ : Set P → Set P → ℝ) (Feeds : Set (FeedModel P Ω m))
    (F : FeedModel P Ω m) (LE : List F.1.Event) (hLE : ∀ e : F.1.Event, e ∈ LE)
    (S : Finset P) (i : Ω) :
    HDDerivTree δ Feeds
      (((StaticFormula.profileFormulaListWith (Classical.arbitrary P)
          (Finset.univ : Finset P).toList F LE S i).toDynamic Feeds).iff
        ((StaticFormula.profileFormula F S i).toDynamic Feeds)) := by
  classical
  rw [StaticFormula.profileFormulaListWith_def, StaticFormula.profileFormula_def,
    StaticFormula.toDynamic_at, StaticFormula.toDynamic_at]
  refine .repl (.at i .hole) (.taut fun w ↦ ?_)
  have h1 : ∀ l : List (StaticFormula P Ω m),
      ((StaticFormula.conjListWith (Classical.arbitrary P) l).toDynamic Feeds).propEval w =
        true ↔ ∀ φ ∈ l, (φ.toDynamic Feeds).propEval w = true := by
    intro l
    rw [StaticFormula.toDynamic_conjListWith, DynamicFormula.propEval_conjListWith]
    simp only [List.mem_map]
    exact ⟨fun h φ hφ ↦ h _ ⟨φ, hφ, rfl⟩, by rintro h _ ⟨φ, hφ, rfl⟩; exact h φ hφ⟩
  have h2 : ∀ l : List (StaticFormula P Ω m),
      ((StaticFormula.conjList l).toDynamic Feeds).propEval w = true ↔
        ∀ φ ∈ l, (φ.toDynamic Feeds).propEval w = true := by
    intro l
    rw [StaticFormula.toDynamic_conjList, DynamicFormula.propEval_conjList]
    simp only [List.mem_map]
    exact ⟨fun h φ hφ ↦ h _ ⟨φ, hφ, rfl⟩, by rintro h _ ⟨φ, hφ, rfl⟩; exact h φ hφ⟩
  rw [DynamicFormula.propEval_iff, beq_iff_eq, Bool.eq_iff_iff,
    StaticFormula.bigAnd_def, h1, h2]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ]
  constructor
  · rintro h ψ ⟨e, _, rfl⟩
    have h₀ := h _ ⟨e, hLE e, rfl⟩
    simp only [StaticFormula.toDynamic_imp, StaticFormula.toDynamic_and,
      DynamicFormula.propEval_imp, DynamicFormula.propEval_and,
      Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
      StaticFormula.bigAnd_def, h1, h2, List.mem_map, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_sdiff] at h₀ ⊢
    exact h₀
  · rintro h ψ ⟨e, _, rfl⟩
    have h₀ := h _ ⟨e, trivial, rfl⟩
    simp only [StaticFormula.toDynamic_imp, StaticFormula.toDynamic_and,
      DynamicFormula.propEval_imp, DynamicFormula.propEval_and,
      Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
      StaticFormula.bigAnd_def, h1, h2, List.mem_map, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_sdiff] at h₀ ⊢
    exact h₀

/-- Propositional equivalence derivation between `updatedSimilarityListWith` and
`updatedSimilarity`. -/
private noncomputable def hdTreeUpdatedSimEquiv [Nonempty P] [Fintype P] [DecidableEq P]
    [Fintype Ω] [NeZero m] (δ : Set P → Set P → ℝ) (Feeds : Set (FeedModel P Ω m))
    (F : FeedModel P Ω m) (LE : List F.1.Event) (hLE : ∀ e : F.1.Event, e ∈ LE)
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (r : ThresholdGrid m) (i j : Ω) :
    HDDerivTree δ Feeds
      (((StaticFormula.updatedSimilarityListWith (Classical.arbitrary P)
          (Finset.univ : Finset P).toList cmp F LE r i j).toDynamic Feeds).iff
        ((StaticFormula.updatedSimilarity δ F r i j).toDynamic Feeds)) := by
  classical
  let p₀ : P := Classical.arbitrary P
  let LP : List P := (Finset.univ : Finset P).toList
  have hLP : ∀ p : P, p ∈ LP := fun p ↦ Finset.mem_toList.mpr (Finset.mem_univ p)
  let gWith : Finset P × Finset P → DynamicFormula P Ω m Feeds := fun st ↦
    .and ((StaticFormula.profileFormulaListWith p₀ LP F LE st.1 i).toDynamic Feeds)
      ((StaticFormula.profileFormulaListWith p₀ LP F LE st.2 j).toDynamic Feeds)
  let gBig : Finset P × Finset P → DynamicFormula P Ω m Feeds := fun st ↦
    .and ((StaticFormula.profileFormula F st.1 i).toDynamic Feeds)
      ((StaticFormula.profileFormula F st.2 j).toDynamic Feeds)
  have hCong : HDDerivTree δ Feeds
      ((DynamicFormula.disjListWith p₀ ((similarityPairsListWith LP cmp r).map gWith)).iff
        (DynamicFormula.disjListWith p₀ ((similarityPairsListWith LP cmp r).map gBig))) := by
    refine hdTreeDisjListWithCongr p₀ (by simp) fun k hk₁ hk₂ ↦ ?_
    have hk : k < (similarityPairsListWith LP cmp r).length := by simpa using hk₁
    let st := (similarityPairsListWith LP cmp r)[k]'hk
    have hmem1 : ((similarityPairsListWith LP cmp r).map gWith)[k]'hk₁ = gWith st := by simp [st]
    have hmem2 : ((similarityPairsListWith LP cmp r).map gBig)[k]'hk₂ = gBig st := by simp [st]
    rw [hmem1, hmem2]
    exact hdTreeAndCongr
      (hdTreeProfileFormulaEquiv δ Feeds F LE hLE st.1 i)
      (hdTreeProfileFormulaEquiv δ Feeds F LE hLE st.2 j)
  have hExt : HDDerivTree δ Feeds
      ((DynamicFormula.disjListWith p₀ ((similarityPairsListWith LP cmp r).map gBig)).iff
        ((StaticFormula.updatedSimilarity δ F r i j).toDynamic Feeds)) :=
    .taut fun w ↦ by
      rw [DynamicFormula.propEval_iff, beq_iff_eq, Bool.eq_iff_iff]
      simp only [StaticFormula.updatedSimilarity_def, StaticFormula.toDynamic_bigOr,
        DynamicFormula.bigOr_def, DynamicFormula.propEval_disjListWith,
        DynamicFormula.propEval_disjList, List.mem_map, Finset.mem_toList,
        Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.subset_univ, true_and]
      refine ⟨fun ⟨ψ, ⟨st, hst, hψ⟩, hw⟩ ↦ ?_, fun ⟨ψ, ⟨st, hst, hψ⟩, hw⟩ ↦ ?_⟩
      · exact ⟨ψ, ⟨st, (mem_similarityPairsListWith hLP hcmp r st).mp hst, hψ⟩, hw⟩
      · exact ⟨ψ, ⟨st, (mem_similarityPairsListWith hLP hcmp r st).mpr hst, hψ⟩, hw⟩
  rw [StaticFormula.updatedSimilarityListWith_def, StaticFormula.toDynamic_disjListWith,
    List.map_map]
  exact hdTreeIffTrans hCong hExt

/-- Similarity-modal reduction scheme $(\mathrm{RA}\text{-}\mathbb{T}_r)$ in `bigOr` /
`updatedSimilarity` form. -/
noncomputable def HDDerivTree.axRAT [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {δ : Set P → Set P → ℝ} {Feeds : Set (FeedModel P Ω m)}
    (F : Feeds) (r : ThresholdGrid m) (φ : DynamicFormula P Ω m Feeds) :
    HDDerivTree δ Feeds ((DynamicFormula.upd F (.dia r φ)).iff
      (DynamicFormula.bigOr Finset.univ fun i ↦
        DynamicFormula.bigOr Finset.univ fun j ↦
          .and (.nom i)
            (.and ((StaticFormula.updatedSimilarity δ F.1 r i j).toDynamic Feeds)
              (.at j (.upd F φ))))) := by
  classical
  let decP : DecidableEq P := Classical.decEq P
  let p₀ : P := Classical.arbitrary P
  let LP : List P := (Finset.univ : Finset P).toList
  let LΩ : List Ω := (Finset.univ : Finset Ω).toList
  let LE : List F.1.1.Event := (Finset.univ : Finset F.1.1.Event).toList
  let cmp : Finset P → Finset P → ThresholdGrid m → Bool :=
    fun S T r' ↦ @decide (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r') (Classical.propDecidable _)
  have hLP : ∀ p : P, p ∈ LP := fun p ↦ Finset.mem_toList.mpr (Finset.mem_univ p)
  have hLΩ : ∀ i : Ω, i ∈ LΩ := fun i ↦ Finset.mem_toList.mpr (Finset.mem_univ i)
  have hLE : ∀ e : F.1.1.Event, e ∈ LE := fun e ↦ Finset.mem_toList.mpr (Finset.mem_univ e)
  have hcmp : ∀ (S T : Finset P) (r' : ThresholdGrid m),
      cmp S T r' = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r' :=
    fun S T r' ↦ @decide_eq_true_iff _ (Classical.propDecidable _)
  have hAx := HDDerivTree.axRATWith (δ := δ) (Feeds := Feeds)
    p₀ LP hLP LΩ hLΩ F LE hLE cmp hcmp r φ
  let rowWith : Ω → DynamicFormula P Ω m Feeds := fun i ↦
    DynamicFormula.disjListWith p₀ (LΩ.map fun j ↦
      .and (.nom i) (.and
        ((StaticFormula.updatedSimilarityListWith p₀ LP cmp F.1 LE r i j).toDynamic Feeds)
        (.at j (.upd F φ))))
  let rowBig : Ω → DynamicFormula P Ω m Feeds := fun i ↦
    DynamicFormula.bigOr Finset.univ fun j ↦
      .and (.nom i) (.and ((StaticFormula.updatedSimilarity δ F.1 r i j).toDynamic Feeds)
        (.at j (.upd F φ)))
  have hOuter : HDDerivTree δ Feeds
      ((DynamicFormula.disjListWith p₀ (LΩ.map rowWith)).iff
        (DynamicFormula.disjListWith p₀ (LΩ.map rowBig))) := by
    refine hdTreeDisjListWithCongr p₀ (by simp) fun k hk₁ hk₂ ↦ ?_
    have hk : k < LΩ.length := by simpa using hk₁
    let i := LΩ[k]'hk
    have hL1 : (LΩ.map rowWith)[k]'hk₁ = rowWith i := by simp [i]
    have hL2 : (LΩ.map rowBig)[k]'hk₂ = rowBig i := by simp [i]
    rw [hL1, hL2]
    have hIn1 : HDDerivTree δ Feeds
        ((rowWith i).iff (DynamicFormula.disjListWith p₀ (LΩ.map fun j ↦
          .and (.nom i) (.and ((StaticFormula.updatedSimilarity δ F.1 r i j).toDynamic Feeds)
            (.at j (.upd F φ)))))) := by
      refine hdTreeDisjListWithCongr p₀ (by simp) fun m₁ hm₁ hm₂ ↦ ?_
      have hm : m₁ < LΩ.length := by simpa using hm₁
      let j := LΩ[m₁]'hm
      have hJ1 : (LΩ.map fun j ↦
          DynamicFormula.and (.nom i)
            (.and ((StaticFormula.updatedSimilarityListWith p₀ LP cmp F.1 LE r i j).toDynamic
              Feeds) (.at j (.upd F φ))))[m₁]'hm₁ =
          DynamicFormula.and (.nom i)
            (.and ((StaticFormula.updatedSimilarityListWith p₀ LP cmp F.1 LE r i j).toDynamic
              Feeds) (.at j (.upd F φ))) := by simp [j]
      have hJ2 : (LΩ.map fun j ↦
          DynamicFormula.and (.nom i)
            (.and ((StaticFormula.updatedSimilarity δ F.1 r i j).toDynamic Feeds)
              (.at j (.upd F φ))))[m₁]'hm₂ =
          DynamicFormula.and (.nom i)
            (.and ((StaticFormula.updatedSimilarity δ F.1 r i j).toDynamic Feeds)
              (.at j (.upd F φ))) := by simp [j]
      rw [hJ1, hJ2]
      exact hdTreeAndCongr (hdTreeIffRefl δ _)
        (hdTreeAndCongr (hdTreeUpdatedSimEquiv δ Feeds F.1 LE hLE cmp hcmp r i j)
          (hdTreeIffRefl δ _))
    have hIn2 : HDDerivTree δ Feeds
        ((DynamicFormula.disjListWith p₀ (LΩ.map fun j ↦
          .and (.nom i) (.and ((StaticFormula.updatedSimilarity δ F.1 r i j).toDynamic Feeds)
            (.at j (.upd F φ))))).iff (rowBig i)) :=
      .taut fun w ↦ by
        dsimp only [rowBig, LΩ]
        rw [DynamicFormula.propEval_iff, beq_iff_eq, Bool.eq_iff_iff,
          DynamicFormula.bigOr_def, DynamicFormula.propEval_disjListWith,
          DynamicFormula.propEval_disjList]
    exact hdTreeIffTrans hIn1 hIn2
  have hExt : HDDerivTree δ Feeds
      ((DynamicFormula.disjListWith p₀ (LΩ.map rowBig)).iff
        (DynamicFormula.bigOr Finset.univ rowBig)) :=
    .taut fun w ↦ by
      dsimp only [rowBig, LΩ]
      rw [DynamicFormula.propEval_iff, beq_iff_eq, Bool.eq_iff_iff,
        DynamicFormula.bigOr_def, DynamicFormula.propEval_disjListWith,
        DynamicFormula.propEval_disjList]
  exact hdTreeIffTrans hAx (hdTreeIffTrans hOuter hExt)

end NoncomputableAxiomAdapters

/-! ### Dynamic Reduction $\mathrm{red} : \mathcal{L}_D \to \mathcal{L}_@$ (Lemma 4.3) -/

section DynamicReduction

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Single-update elimination $R_{\mathcal{F}} : \mathcal{L}_0 \to \mathcal{L}_0$ replacing
$[\mathcal{F}]\chi$ with an equivalent static formula via the reduction schemes. -/
@[expose] noncomputable def elimUpdateStep [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) (F : FeedModel P Ω m) :
    StaticFormula P Ω m → StaticFormula P Ω m
  | .atom p =>
    StaticFormula.bigAnd (Finset.univ : Finset F.1.Event) fun e ↦
      (F.1.pre e).imp (F.1.post e p)
  | .nom i => .nom i
  | .neg ψ => .neg (elimUpdateStep δ F ψ)
  | .and ψ χ => .and (elimUpdateStep δ F ψ) (elimUpdateStep δ F χ)
  | .at i ψ => .at i (elimUpdateStep δ F ψ)
  | .dia r ψ =>
    StaticFormula.bigOr Finset.univ fun i ↦
      StaticFormula.bigOr Finset.univ fun j ↦
        .and (.nom i)
          (.and (StaticFormula.updatedSimilarity δ F r i j)
            (.at j (elimUpdateStep δ F ψ)))

/-- Definitional expansion of `elimUpdateStep`. -/
lemma elimUpdateStep_def [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) (F : FeedModel P Ω m) (χ : StaticFormula P Ω m) :
    elimUpdateStep δ F χ = match χ with
      | .atom p =>
        StaticFormula.bigAnd (Finset.univ : Finset F.1.Event) fun e ↦
          (F.1.pre e).imp (F.1.post e p)
      | .nom i => .nom i
      | .neg ψ => .neg (elimUpdateStep δ F ψ)
      | .and ψ ξ => .and (elimUpdateStep δ F ψ) (elimUpdateStep δ F ξ)
      | .at i ψ => .at i (elimUpdateStep δ F ψ)
      | .dia r ψ =>
        StaticFormula.bigOr Finset.univ fun i ↦
          StaticFormula.bigOr Finset.univ fun j ↦
            .and (.nom i)
              (.and (StaticFormula.updatedSimilarity δ F r i j)
                (.at j (elimUpdateStep δ F ψ))) := by
  cases χ <;> rfl

/-- Recursive update elimination $U : \mathcal{L}_D \to \mathcal{L}_0$ mapping dynamic formulas
to static formulas by iterating `elimUpdateStep`. -/
@[expose] noncomputable def elimUpdates [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} (δ : Set P → Set P → ℝ) :
    DynamicFormula P Ω m Feeds → StaticFormula P Ω m
  | .atom p => .atom p
  | .nom i => .nom i
  | .neg ψ => .neg (elimUpdates δ ψ)
  | .and ψ χ => .and (elimUpdates δ ψ) (elimUpdates δ χ)
  | .dia r ψ => .dia r (elimUpdates δ ψ)
  | .at i ψ => .at i (elimUpdates δ ψ)
  | .upd F ψ => elimUpdateStep δ F.1 (elimUpdates δ ψ)

/-- Definitional expansion of `elimUpdates`. -/
lemma elimUpdates_def [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} (δ : Set P → Set P → ℝ)
    (φ : DynamicFormula P Ω m Feeds) :
    elimUpdates δ φ = match φ with
      | .atom p => .atom p
      | .nom i => .nom i
      | .neg ψ => .neg (elimUpdates δ ψ)
      | .and ψ χ => .and (elimUpdates δ ψ) (elimUpdates δ χ)
      | .dia r ψ => .dia r (elimUpdates δ ψ)
      | .at i ψ => .at i (elimUpdates δ ψ)
      | .upd F ψ => elimUpdateStep δ F.1 (elimUpdates δ ψ) := by
  cases φ <;> rfl

/-- Threshold elimination $T : \mathcal{L}_0 \to \mathcal{L}_@$ replacing $\langle r \rangle \psi$
via the right-hand side of $(\mathrm{Net}_r)$. -/
@[expose] noncomputable def elimThresholds [Nonempty P] [Fintype P] [Fintype Ω]
    (δ : Set P → Set P → ℝ) : StaticFormula P Ω m → StaticFormula P Ω m
  | .atom p => .atom p
  | .nom i => .nom i
  | .neg ψ => .neg (elimThresholds δ ψ)
  | .and ψ χ => .and (elimThresholds δ ψ) (elimThresholds δ χ)
  | .at i ψ => .at i (elimThresholds δ ψ)
  | .dia r ψ =>
    StaticFormula.bigOr (similarityPairs δ r) fun st ↦
      .and (StaticFormula.exactProfile st.1)
        (StaticFormula.bigOr Finset.univ fun j ↦
          .at j (.and (StaticFormula.exactProfile st.2) (elimThresholds δ ψ)))

/-- Definitional expansion of `elimThresholds`. -/
lemma elimThresholds_def [Nonempty P] [Fintype P] [Fintype Ω]
    (δ : Set P → Set P → ℝ) (χ : StaticFormula P Ω m) :
    elimThresholds δ χ = match χ with
      | .atom p => .atom p
      | .nom i => .nom i
      | .neg ψ => .neg (elimThresholds δ ψ)
      | .and ψ ξ => .and (elimThresholds δ ψ) (elimThresholds δ ξ)
      | .at i ψ => .at i (elimThresholds δ ψ)
      | .dia r ψ =>
        StaticFormula.bigOr (similarityPairs δ r) fun st ↦
          .and (StaticFormula.exactProfile st.1)
            (StaticFormula.bigOr Finset.univ fun j ↦
              .at j (.and (StaticFormula.exactProfile st.2) (elimThresholds δ ψ))) := by
  cases χ <;> rfl

/-- Composite dynamic reduction $\mathrm{red} := T \circ U : \mathcal{L}_D \to \mathcal{L}_@$. -/
@[expose] noncomputable def dynRed [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} (δ : Set P → Set P → ℝ)
    (φ : DynamicFormula P Ω m Feeds) : StaticFormula P Ω m :=
  elimThresholds δ (elimUpdates δ φ)

/-- Definitional expansion of `dynRed`. -/
lemma dynRed_def [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} (δ : Set P → Set P → ℝ)
    (φ : DynamicFormula P Ω m Feeds) :
    dynRed δ φ = elimThresholds δ (elimUpdates δ φ) :=
  rfl

/-- Every formula produced by `elimThresholds` belongs to the threshold-free fragment
$\mathcal{L}_@$. -/
@[simp]
theorem isThresholdFree_elimThresholds [Nonempty P] [Fintype P] [Fintype Ω]
    (δ : Set P → Set P → ℝ) (χ : StaticFormula P Ω m) :
    (elimThresholds δ χ).IsThresholdFree := by
  induction χ with
  | atom _ => trivial
  | nom _ => trivial
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | «at» _ _ ih => exact ih
  | dia r ψ ih =>
    rw [elimThresholds_def, StaticFormula.isThresholdFree_bigOr]
    intro st _
    rw [StaticFormula.isThresholdFree_and]
    refine ⟨StaticFormula.isThresholdFree_exactProfile st.1, ?_⟩
    rw [StaticFormula.isThresholdFree_bigOr]
    intro j _
    rw [StaticFormula.isThresholdFree_at, StaticFormula.isThresholdFree_and]
    exact ⟨StaticFormula.isThresholdFree_exactProfile st.2, ih⟩

/-- Every reduced formula $\mathrm{red}(\varphi)$ belongs to the threshold-free fragment
$\mathcal{L}_@$. -/
@[simp]
theorem isThresholdFree_dynRed [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} (δ : Set P → Set P → ℝ)
    (φ : DynamicFormula P Ω m Feeds) :
    (dynRed δ φ).IsThresholdFree :=
  isThresholdFree_elimThresholds δ (elimUpdates δ φ)

/-! #### Effective Presentations, Decidable Grid Comparisons, and Parametrized Reduction -/

/-- An effective presentation of a feed model `F` provides a finite list enumerating all events of
`F`. -/
class EffectiveFeed {P : Type uP} {Ω : Type uO} {m : ℕ} [Nonempty P] [NeZero m]
    (F : FeedModel P Ω m) where
  /-- Computable list enumerating all events of `F`. -/
  eventList : List F.1.Event
  /-- Exhaustiveness of `eventList`. -/
  mem_eventList : ∀ e : F.1.Event, e ∈ eventList

/-- An effective presentation of a collection `Feeds` of feed models provides an `EffectiveFeed`
enumeration for every `F ∈ Feeds`. -/
class EffectiveFeeds {P : Type uP} {Ω : Type uO} {m : ℕ} [Nonempty P] [NeZero m]
    (Feeds : Set (FeedModel P Ω m)) where
  /-- Computable event list for each feed model `F ∈ Feeds`. -/
  eventList : (F : Feeds) → List F.1.1.Event
  /-- Exhaustiveness of `eventList F`. -/
  mem_eventList : ∀ (F : Feeds) (e : F.1.1.Event), e ∈ eventList F

/-- Every `EffectiveFeeds Feeds` instance restricts to `EffectiveFeed F.1` for each `F : Feeds`. -/
instance EffectiveFeeds.toEffectiveFeed {P : Type uP} {Ω : Type uO} {m : ℕ}
    [Nonempty P] [NeZero m] {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (F : Feeds) : EffectiveFeed F.1 where
  eventList := EffectiveFeeds.eventList F
  mem_eventList := EffectiveFeeds.mem_eventList F

/-- Computable decision procedure for grid comparisons $\lceil \delta(S, T) \rceil_G \le r$. -/
class DecidableGridComparison {P : Type uP} (m : ℕ) (δ : Set P → Set P → ℝ) where
  /-- Computable `Decidable` instance for $\lceil \delta(S, T) \rceil_G \le r$. -/
  decLe : ∀ (S T : Finset P) (r : ThresholdGrid m),
    Decidable (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)

/-- Similarity pairs filtered by a Boolean grid-comparison procedure
`cmp : Finset P → Finset P → ThresholdGrid m → Bool`. -/
@[expose] def similarityPairsWith [Fintype P]
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (r : ThresholdGrid m) : Finset (Finset P × Finset P) :=
  let Ppow := (Finset.univ : Finset P).powerset
  (Ppow ×ˢ Ppow).filter fun st ↦ cmp st.1 st.2 r = true

/-- Updated threshold-relation formula $\mathbb{T}_r^{\mathcal{F}}(i, j)$ computed via Boolean
comparison procedure `cmp`. -/
@[expose] def updatedSimilarityWith [Inhabited P] [FinEnum P] [NeZero m]
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (F : FeedModel P Ω m) [EffectiveFeed F] (r : ThresholdGrid m) (i j : Ω) :
    StaticFormula P Ω m :=
  StaticFormula.updatedSimilarityListWith default (FinEnum.toList P) cmp
    F EffectiveFeed.eventList r i j

/-- Single-update elimination $R_{\mathcal{F}}$ parametrized by Boolean comparison procedure
`cmp`. -/
@[expose] def elimUpdateStepWith [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (F : FeedModel P Ω m) [EffectiveFeed F] :
    StaticFormula P Ω m → StaticFormula P Ω m
  | .atom p =>
    StaticFormula.conjListWith default ((EffectiveFeed.eventList (F := F)).map fun e ↦
      (F.1.pre e).imp (F.1.post e p))
  | .nom i => .nom i
  | .neg ψ => .neg (elimUpdateStepWith cmp F ψ)
  | .and ψ χ => .and (elimUpdateStepWith cmp F ψ) (elimUpdateStepWith cmp F χ)
  | .at i ψ => .at i (elimUpdateStepWith cmp F ψ)
  | .dia r ψ =>
    StaticFormula.disjListWith default ((FinEnum.toList Ω).map fun i ↦
      StaticFormula.disjListWith default ((FinEnum.toList Ω).map fun j ↦
        .and (.nom i)
          (.and (updatedSimilarityWith cmp F r i j)
            (.at j (elimUpdateStepWith cmp F ψ)))))

/-- Recursive update elimination $U$ parametrized by Boolean comparison procedure `cmp`. -/
@[expose] def elimUpdatesWith [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool) :
    DynamicFormula P Ω m Feeds → StaticFormula P Ω m
  | .atom p => .atom p
  | .nom i => .nom i
  | .neg ψ => .neg (elimUpdatesWith cmp ψ)
  | .and ψ χ => .and (elimUpdatesWith cmp ψ) (elimUpdatesWith cmp χ)
  | .dia r ψ => .dia r (elimUpdatesWith cmp ψ)
  | .at i ψ => .at i (elimUpdatesWith cmp ψ)
  | .upd F ψ => elimUpdateStepWith cmp F.1 (elimUpdatesWith cmp ψ)

/-- Threshold elimination $T$ parametrized by Boolean comparison procedure `cmp`. -/
@[expose] def elimThresholdsWith [Inhabited P] [FinEnum P] [FinEnum Ω]
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool) :
    StaticFormula P Ω m → StaticFormula P Ω m
  | .atom p => .atom p
  | .nom i => .nom i
  | .neg ψ => .neg (elimThresholdsWith cmp ψ)
  | .and ψ χ => .and (elimThresholdsWith cmp ψ) (elimThresholdsWith cmp χ)
  | .at i ψ => .at i (elimThresholdsWith cmp ψ)
  | .dia r ψ =>
    StaticFormula.disjListWith default ((similarityPairsListWith (FinEnum.toList P) cmp r).map
      fun st ↦
        .and (StaticFormula.exactProfileListWith default (FinEnum.toList P) st.1)
          (StaticFormula.disjListWith default ((FinEnum.toList Ω).map fun j ↦
            .at j (.and (StaticFormula.exactProfileListWith default (FinEnum.toList P) st.2)
              (elimThresholdsWith cmp ψ)))))

/-- Dynamic reduction $\mathrm{red}$ parametrized by a Boolean comparison procedure `cmp`
deciding $\lceil \delta(S, T) \rceil_G \le r$. -/
@[expose] def dynRedWith [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (φ : DynamicFormula P Ω m Feeds) : StaticFormula P Ω m :=
  elimThresholdsWith cmp (elimUpdatesWith cmp φ)

/-- Definitional expansion of `dynRedWith`. -/
lemma dynRedWith_def [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (φ : DynamicFormula P Ω m Feeds) :
    dynRedWith cmp φ = elimThresholdsWith cmp (elimUpdatesWith cmp φ) :=
  rfl

/-- When `cmp` decides $\lceil \delta(S, T) \rceil_G \le r$, `similarityPairsWith cmp r` has the
same elements as `similarityPairs δ r` (and is equal as a `Finset` up to `DecidableEq`). -/
theorem mem_similarityPairsWith_iff [Fintype P]
    {δ : Set P → Set P → ℝ} {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (r : ThresholdGrid m) (st : Finset P × Finset P) :
    st ∈ similarityPairsWith cmp r ↔ st ∈ similarityPairs δ r := by
  simp [similarityPairsWith, hcmp]

/-! #### Syntactic Equivalence Proofs in $H_D$ (Lemma 4.3) -/

section SyntacticDerivations

variable [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
  {Feeds : Set (FeedModel P Ω m)}

/-- Derivation tree in $H_D$ for $[\mathcal{F}]\chi \leftrightarrow R_{\mathcal{F}}(\chi)$. -/
noncomputable def elimUpdateStepDeriv (δ : Set P → Set P → ℝ) (F : Feeds)
    (χ : StaticFormula P Ω m) :
    HDDerivTree δ Feeds
      ((DynamicFormula.upd F (χ.toDynamic Feeds)).iff
        ((elimUpdateStep δ F.1 χ).toDynamic Feeds)) := by
  induction χ with
  | atom p =>
    rw [StaticFormula.toDynamic_atom, elimUpdateStep_def, StaticFormula.toDynamic_bigAnd]
    simpa only [StaticFormula.toDynamic_imp] using HDDerivTree.axRAAtom F p
  | nom i =>
    exact .axRANom F i
  | neg ψ ih =>
    rw [StaticFormula.toDynamic_neg, elimUpdateStep_def, StaticFormula.toDynamic_neg]
    exact hdTreeIffTrans (.axRANeg F (ψ.toDynamic Feeds)) (hdTreeNegCongr ih)
  | and ψ ξ ih₁ ih₂ =>
    rw [StaticFormula.toDynamic_and, elimUpdateStep_def, StaticFormula.toDynamic_and]
    exact hdTreeIffTrans (.axRAConj F (ψ.toDynamic Feeds) (ξ.toDynamic Feeds))
      (hdTreeAndCongr ih₁ ih₂)
  | «at» i ψ ih =>
    rw [StaticFormula.toDynamic_at, elimUpdateStep_def, StaticFormula.toDynamic_at]
    exact hdTreeIffTrans (.axRAAt F i (ψ.toDynamic Feeds)) (.repl (.at i .hole) ih)
  | dia r ψ ih =>
    rw [StaticFormula.toDynamic_dia, elimUpdateStep_def, StaticFormula.toDynamic_bigOr]
    have hRAT := HDDerivTree.axRAT (δ := δ) F r (ψ.toDynamic Feeds)
    refine hdTreeIffTrans hRAT (hdTreeBigOrCongr Finset.univ fun i _ ↦ ?_)
    rw [StaticFormula.toDynamic_bigOr]
    refine hdTreeBigOrCongr Finset.univ fun j _ ↦ ?_
    rw [StaticFormula.toDynamic_and, StaticFormula.toDynamic_nom, StaticFormula.toDynamic_and,
      StaticFormula.toDynamic_at]
    exact hdTreeAndCongr (hdTreeIffRefl δ _)
      (hdTreeAndCongr (hdTreeIffRefl δ _) (.repl (.at j .hole) ih))

/-- Derivation tree in $H_D$ for $\varphi \leftrightarrow U(\varphi)$. -/
noncomputable def elimUpdatesDeriv (δ : Set P → Set P → ℝ)
    (φ : DynamicFormula P Ω m Feeds) :
    HDDerivTree δ Feeds (φ.iff ((elimUpdates δ φ).toDynamic Feeds)) := by
  induction φ with
  | atom p => exact hdTreeIffRefl δ _
  | nom i => exact hdTreeIffRefl δ _
  | neg ψ ih =>
    rw [elimUpdates_def, StaticFormula.toDynamic_neg]
    exact hdTreeNegCongr ih
  | and ψ χ ih₁ ih₂ =>
    rw [elimUpdates_def, StaticFormula.toDynamic_and]
    exact hdTreeAndCongr ih₁ ih₂
  | dia r ψ ih =>
    rw [elimUpdates_def, StaticFormula.toDynamic_dia]
    exact .repl (.dia r .hole) ih
  | «at» i ψ ih =>
    rw [elimUpdates_def, StaticFormula.toDynamic_at]
    exact .repl (.at i .hole) ih
  | upd F ψ ih =>
    rw [elimUpdates_def]
    exact hdTreeIffTrans (.repl (.upd F .hole) ih) (elimUpdateStepDeriv δ F (elimUpdates δ ψ))

/-- Derivation tree in $H_D$ for $\chi \leftrightarrow T(\chi)$. -/
noncomputable def elimThresholdsDeriv (δ : Set P → Set P → ℝ)
    (χ : StaticFormula P Ω m) :
    HDDerivTree δ Feeds ((χ.toDynamic Feeds).iff ((elimThresholds δ χ).toDynamic Feeds)) := by
  induction χ with
  | atom p => exact hdTreeIffRefl δ _
  | nom i => exact hdTreeIffRefl δ _
  | neg ψ ih =>
    rw [StaticFormula.toDynamic_neg, elimThresholds_def, StaticFormula.toDynamic_neg]
    exact hdTreeNegCongr ih
  | and ψ ξ ih₁ ih₂ =>
    rw [StaticFormula.toDynamic_and, elimThresholds_def, StaticFormula.toDynamic_and]
    exact hdTreeAndCongr ih₁ ih₂
  | «at» i ψ ih =>
    rw [StaticFormula.toDynamic_at, elimThresholds_def, StaticFormula.toDynamic_at]
    exact .repl (.at i .hole) ih
  | dia r ψ ih =>
    rw [StaticFormula.toDynamic_dia, elimThresholds_def, StaticFormula.toDynamic_bigOr]
    have hDia : HDDerivTree δ Feeds
        ((DynamicFormula.dia r (ψ.toDynamic Feeds)).iff
          (.dia r ((elimThresholds δ ψ).toDynamic Feeds))) :=
      .repl (.dia r .hole) ih
    have hNet := HDDerivTree.axNet (δ := δ) r ((elimThresholds δ ψ).toDynamic Feeds)
    refine hdTreeIffTrans hDia (hdTreeIffTrans hNet (hdTreeBigOrCongr (similarityPairs δ r)
      fun st _ ↦ ?_))
    rw [StaticFormula.toDynamic_and, StaticFormula.toDynamic_bigOr]
    refine hdTreeAndCongr (hdTreeIffRefl δ _) (hdTreeBigOrCongr Finset.univ fun j _ ↦ ?_)
    rw [StaticFormula.toDynamic_at, StaticFormula.toDynamic_and]
    exact hdTreeIffRefl δ _

/-- **Lemma 4.3 (`lem:dynamic-reduction`), explicit derivation tree**: constructs a derivation
tree in $H_D$ for $\varphi \leftrightarrow \mathrm{red}(\varphi)$. -/
noncomputable def dynRedDeriv (δ : Set P → Set P → ℝ)
    (φ : DynamicFormula P Ω m Feeds) :
    HDDerivTree δ Feeds (φ.iff ((dynRed δ φ).toDynamic Feeds)) :=
  hdTreeIffTrans (elimUpdatesDeriv δ φ) (elimThresholdsDeriv δ (elimUpdates δ φ))

/-- **Lemma 4.3 (`lem:dynamic-reduction`), provability statement**:
$\vdash_{H_D} \varphi \leftrightarrow \mathrm{red}(\varphi)$ for every
$\varphi \in \mathcal{L}_D$. -/
theorem hdProvable_dynRed (δ : Set P → Set P → ℝ)
    (φ : DynamicFormula P Ω m Feeds) :
    HDProvable δ (φ.iff ((dynRed δ φ).toDynamic Feeds)) :=
  ⟨dynRedDeriv δ φ⟩

/-- Semantic equivalence of $\varphi$ and $\mathrm{red}(\varphi)$ at every agent of every
network model relative to $\delta$. -/
theorem dynSatisfies_iff_satisfies_dynRed
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsNetworkModel δ M] (a : M.Agent)
    (φ : DynamicFormula P Ω m Feeds) :
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    M.DynSatisfies δ a φ ↔ M.Satisfies a (dynRed δ φ) := by
  let _ := isStaticNetworkModel_of_isNetworkModel δ M
  have hiff := (StaticModel.dynSatisfies_iff M δ a φ ((dynRed δ φ).toDynamic Feeds)).mp
    (hdDerivTree_sound (dynRedDeriv δ φ) M a)
  exact hiff.trans (StaticModel.dynSatisfies_toDynamic M δ a (dynRed δ φ))

end SyntacticDerivations

section ComputableSyntacticDerivations

/-- Computable derivation tree in $H_D$ for
$[\mathcal{F}]\chi \leftrightarrow R_{\mathcal{F}}^{\mathrm{cmp}}(\chi)$. -/
@[expose] def elimUpdateStepWithDeriv [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    {δ : Set P → Set P → ℝ} {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (F : Feeds) :
    (χ : StaticFormula P Ω m) →
    HDDerivTree δ Feeds
      ((DynamicFormula.upd F (χ.toDynamic Feeds)).iff
        ((elimUpdateStepWith cmp F.1 χ).toDynamic Feeds))
  | .atom p => by
    rw [StaticFormula.toDynamic_atom, elimUpdateStepWith, StaticFormula.toDynamic_conjListWith,
      List.map_map]
    exact .axRAAtomWith (δ := δ) (Feeds := Feeds) default F
      (EffectiveFeeds.eventList F) (EffectiveFeeds.mem_eventList F) p
  | .nom i => .axRANom F i
  | .neg ψ =>
    hdTreeIffTrans (.axRANeg F (ψ.toDynamic Feeds))
      (hdTreeNegCongr (elimUpdateStepWithDeriv hcmp F ψ))
  | .and ψ ξ =>
    hdTreeIffTrans (.axRAConj F (ψ.toDynamic Feeds) (ξ.toDynamic Feeds))
      (hdTreeAndCongr (elimUpdateStepWithDeriv hcmp F ψ) (elimUpdateStepWithDeriv hcmp F ξ))
  | .at i ψ =>
    hdTreeIffTrans (.axRAAt F i (ψ.toDynamic Feeds))
      (.repl (.at i .hole) (elimUpdateStepWithDeriv hcmp F ψ))
  | .dia r ψ => by
    rw [StaticFormula.toDynamic_dia, elimUpdateStepWith, StaticFormula.toDynamic_disjListWith,
      List.map_map]
    have hRAT := HDDerivTree.axRATWith (δ := δ) (Feeds := Feeds) default
      (FinEnum.toList P) FinEnum.mem_toList (FinEnum.toList Ω) FinEnum.mem_toList
      F (EffectiveFeeds.eventList F) (EffectiveFeeds.mem_eventList F) cmp hcmp r
      (ψ.toDynamic Feeds)
    refine hdTreeIffTrans hRAT (hdTreeDisjListWithCongr default (by simp) fun k hk₁ hk₂ ↦ ?_)
    have hk : k < (FinEnum.toList Ω).length := by simpa using hk₁
    let i := (FinEnum.toList Ω)[k]'hk
    have hL1 : (List.map (fun i ↦ DynamicFormula.disjListWith default
        ((FinEnum.toList Ω).map fun j ↦
          .and (.nom i) (.and ((StaticFormula.updatedSimilarityListWith default (FinEnum.toList P)
            cmp F.1 (EffectiveFeeds.eventList F) r i j).toDynamic Feeds)
            (.at j (.upd F (ψ.toDynamic Feeds)))))) (FinEnum.toList Ω))[k]'hk₁ =
        DynamicFormula.disjListWith default ((FinEnum.toList Ω).map fun j ↦
          .and (.nom i) (.and ((StaticFormula.updatedSimilarityListWith default (FinEnum.toList P)
            cmp F.1 (EffectiveFeeds.eventList F) r i j).toDynamic Feeds)
            (.at j (.upd F (ψ.toDynamic Feeds))))) := by
      simp [i]
    have hL2 : (List.map (StaticFormula.toDynamic Feeds ∘ fun i ↦ StaticFormula.disjListWith default
        ((FinEnum.toList Ω).map fun j ↦
          .and (.nom i) (.and (updatedSimilarityWith cmp F.1 r i j)
            (.at j (elimUpdateStepWith cmp F.1 ψ))))) (FinEnum.toList Ω))[k]'hk₂ =
        DynamicFormula.disjListWith default ((FinEnum.toList Ω).map fun j ↦
          .and (.nom i) (.and ((updatedSimilarityWith cmp F.1 r i j).toDynamic Feeds)
            (.at j ((elimUpdateStepWith cmp F.1 ψ).toDynamic Feeds)))) := by
      simp [i, List.map_map, Function.comp_def]
    rw [hL1, hL2]
    refine hdTreeDisjListWithCongr default (by simp) fun m₁ hm₁ hm₂ ↦ ?_
    have hm : m₁ < (FinEnum.toList Ω).length := by simpa using hm₁
    let j := (FinEnum.toList Ω)[m₁]'hm
    have hJ1 : (List.map (fun j ↦ DynamicFormula.and (.nom i)
        (.and ((StaticFormula.updatedSimilarityListWith default (FinEnum.toList P)
          cmp F.1 (EffectiveFeeds.eventList F) r i j).toDynamic Feeds)
          (.at j (.upd F (ψ.toDynamic Feeds))))) (FinEnum.toList Ω))[m₁]'hm₁ =
        .and (.nom i) (.and ((StaticFormula.updatedSimilarityListWith default (FinEnum.toList P)
          cmp F.1 (EffectiveFeeds.eventList F) r i j).toDynamic Feeds)
          (.at j (.upd F (ψ.toDynamic Feeds)))) := by
      simp [j]
    have hJ2 : (List.map (fun j ↦ DynamicFormula.and (.nom i)
        (.and ((updatedSimilarityWith cmp F.1 r i j).toDynamic Feeds)
          (.at j ((elimUpdateStepWith cmp F.1 ψ).toDynamic Feeds)))) (FinEnum.toList Ω))[m₁]'hm₂ =
        .and (.nom i) (.and ((updatedSimilarityWith cmp F.1 r i j).toDynamic Feeds)
          (.at j ((elimUpdateStepWith cmp F.1 ψ).toDynamic Feeds))) := by
      simp [j]
    rw [hJ1, hJ2]
    exact hdTreeAndCongr (hdTreeIffRefl δ _)
      (hdTreeAndCongr (hdTreeIffRefl δ _) (.repl (.at j .hole) (elimUpdateStepWithDeriv hcmp F ψ)))

/-- Computable derivation tree in $H_D$ for $\varphi \leftrightarrow U_{\mathrm{cmp}}(\varphi)$. -/
@[expose] def elimUpdatesWithDeriv [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    {δ : Set P → Set P → ℝ} {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r) :
    (φ : DynamicFormula P Ω m Feeds) →
    HDDerivTree δ Feeds (φ.iff ((elimUpdatesWith cmp φ).toDynamic Feeds))
  | .atom _ => hdTreeIffRefl δ _
  | .nom _ => hdTreeIffRefl δ _
  | .neg ψ => hdTreeNegCongr (elimUpdatesWithDeriv hcmp ψ)
  | .and ψ χ => hdTreeAndCongr (elimUpdatesWithDeriv hcmp ψ) (elimUpdatesWithDeriv hcmp χ)
  | .dia r ψ => .repl (.dia r .hole) (elimUpdatesWithDeriv hcmp ψ)
  | .at i ψ => .repl (.at i .hole) (elimUpdatesWithDeriv hcmp ψ)
  | .upd F ψ =>
    hdTreeIffTrans (.repl (.upd F .hole) (elimUpdatesWithDeriv hcmp ψ))
      (elimUpdateStepWithDeriv hcmp F (elimUpdatesWith cmp ψ))

/-- Computable derivation tree in $H_D$ for $\chi \leftrightarrow T_{\mathrm{cmp}}(\chi)$. -/
@[expose] def elimThresholdsWithDeriv [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)}
    {δ : Set P → Set P → ℝ} {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r) :
    (χ : StaticFormula P Ω m) →
    HDDerivTree δ Feeds ((χ.toDynamic Feeds).iff ((elimThresholdsWith cmp χ).toDynamic Feeds))
  | .atom _ => hdTreeIffRefl δ _
  | .nom _ => hdTreeIffRefl δ _
  | .neg ψ => hdTreeNegCongr (elimThresholdsWithDeriv hcmp ψ)
  | .and ψ ξ =>
    hdTreeAndCongr (elimThresholdsWithDeriv hcmp ψ) (elimThresholdsWithDeriv hcmp ξ)
  | .at i ψ => .repl (.at i .hole) (elimThresholdsWithDeriv hcmp ψ)
  | .dia r ψ => by
    rw [StaticFormula.toDynamic_dia, elimThresholdsWith, StaticFormula.toDynamic_disjListWith,
      List.map_map]
    have hDia : HDDerivTree δ Feeds
        ((DynamicFormula.dia r (ψ.toDynamic Feeds)).iff
          (.dia r ((elimThresholdsWith cmp ψ).toDynamic Feeds))) :=
      .repl (.dia r .hole) (elimThresholdsWithDeriv hcmp ψ)
    have hNet := HDDerivTree.axNetWith (δ := δ) (Feeds := Feeds) default
      (FinEnum.toList P) FinEnum.mem_toList (FinEnum.toList Ω) FinEnum.mem_toList
      cmp hcmp r ((elimThresholdsWith cmp ψ).toDynamic Feeds)
    have hCong : HDDerivTree δ Feeds
        ((DynamicFormula.disjListWith default
            ((similarityPairsListWith (FinEnum.toList P) cmp r).map fun st ↦
              .and ((StaticFormula.exactProfileListWith default (FinEnum.toList P) st.1).toDynamic
                  Feeds)
                (DynamicFormula.disjListWith default ((FinEnum.toList Ω).map fun j ↦
                  .at j (.and ((StaticFormula.exactProfileListWith default
                    (FinEnum.toList P) st.2).toDynamic Feeds)
                    ((elimThresholdsWith cmp ψ).toDynamic Feeds)))))).iff
          (DynamicFormula.disjListWith default
            ((similarityPairsListWith (FinEnum.toList P) cmp r).map
              (StaticFormula.toDynamic Feeds ∘ fun st ↦
                .and (StaticFormula.exactProfileListWith default (FinEnum.toList P) st.1)
                  (StaticFormula.disjListWith default ((FinEnum.toList Ω).map fun j ↦
                    .at j (.and (StaticFormula.exactProfileListWith default
                      (FinEnum.toList P) st.2) (elimThresholdsWith cmp ψ)))))))) := by
      refine hdTreeDisjListWithCongr default (by simp) fun k hk₁ hk₂ ↦ ?_
      have hk : k < (similarityPairsListWith (FinEnum.toList P) cmp r).length := by
        simpa using hk₁
      let st := (similarityPairsListWith (FinEnum.toList P) cmp r)[k]'hk
      have hL1 : (List.map (fun st ↦ DynamicFormula.and
          ((StaticFormula.exactProfileListWith default (FinEnum.toList P) st.1).toDynamic Feeds)
          (DynamicFormula.disjListWith default ((FinEnum.toList Ω).map fun j ↦
            .at j (.and ((StaticFormula.exactProfileListWith default
              (FinEnum.toList P) st.2).toDynamic Feeds)
              ((elimThresholdsWith cmp ψ).toDynamic Feeds)))))
          (similarityPairsListWith (FinEnum.toList P) cmp r))[k]'hk₁ =
          .and ((StaticFormula.exactProfileListWith default
            (FinEnum.toList P) st.1).toDynamic Feeds)
          (DynamicFormula.disjListWith default ((FinEnum.toList Ω).map fun j ↦
            .at j (.and ((StaticFormula.exactProfileListWith default
              (FinEnum.toList P) st.2).toDynamic Feeds)
              ((elimThresholdsWith cmp ψ).toDynamic Feeds)))) := by
        simp [st]
      have hL2 : (List.map (StaticFormula.toDynamic Feeds ∘ fun st ↦ StaticFormula.and
          (StaticFormula.exactProfileListWith default (FinEnum.toList P) st.1)
          (StaticFormula.disjListWith default ((FinEnum.toList Ω).map fun j ↦
            .at j (.and (StaticFormula.exactProfileListWith default (FinEnum.toList P) st.2)
              (elimThresholdsWith cmp ψ)))))
          (similarityPairsListWith (FinEnum.toList P) cmp r))[k]'hk₂ =
          .and ((StaticFormula.exactProfileListWith default
            (FinEnum.toList P) st.1).toDynamic Feeds)
          (DynamicFormula.disjListWith default ((FinEnum.toList Ω).map fun j ↦
            .at j (.and ((StaticFormula.exactProfileListWith default
              (FinEnum.toList P) st.2).toDynamic Feeds)
              ((elimThresholdsWith cmp ψ).toDynamic Feeds)))) := by
        simp [st, List.map_map, Function.comp_def]
      rw [hL1, hL2]
      exact hdTreeIffRefl δ _
    exact hdTreeIffTrans hDia (hdTreeIffTrans hNet hCong)

/-- **Lemma 4.3 (`lem:dynamic-reduction`), comparison-parametrized derivation**: given a Boolean
procedure `cmp` deciding $\lceil \delta(S, T) \rceil_G \le r$, computably constructs a derivation
tree in $H_D$ for $\varphi \leftrightarrow \mathrm{dynRedWith}\ \mathrm{cmp}\ \varphi$. -/
@[expose] def dynRedDerivWith [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    {δ : Set P → Set P → ℝ} {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (φ : DynamicFormula P Ω m Feeds) :
    HDDerivTree δ Feeds (φ.iff ((dynRedWith cmp φ).toDynamic Feeds)) :=
  hdTreeIffTrans (elimUpdatesWithDeriv hcmp φ)
    (elimThresholdsWithDeriv hcmp (elimUpdatesWith cmp φ))

/-- Every formula produced by `elimThresholdsWith cmp` belongs to $\mathcal{L}_@$. -/
@[simp]
theorem isThresholdFree_elimThresholdsWith [Inhabited P] [FinEnum P] [FinEnum Ω]
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool) (χ : StaticFormula P Ω m) :
    (elimThresholdsWith cmp χ).IsThresholdFree := by
  induction χ with
  | atom _ => trivial
  | nom _ => trivial
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | «at» _ _ ih => exact ih
  | dia r ψ ih =>
    rw [elimThresholdsWith, StaticFormula.isThresholdFree_disjListWith]
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨st, _, rfl⟩
    rw [StaticFormula.isThresholdFree_and]
    refine ⟨StaticFormula.isThresholdFree_exactProfileListWith _ _ _, ?_⟩
    rw [StaticFormula.isThresholdFree_disjListWith]
    intro χ hχ
    rcases List.mem_map.mp hχ with ⟨j, _, rfl⟩
    rw [StaticFormula.isThresholdFree_at, StaticFormula.isThresholdFree_and]
    exact ⟨StaticFormula.isThresholdFree_exactProfileListWith _ _ _, ih⟩

/-- Every formula produced by `dynRedWith cmp` belongs to $\mathcal{L}_@$. -/
@[simp]
theorem isThresholdFree_dynRedWith [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool) (φ : DynamicFormula P Ω m Feeds) :
    (dynRedWith cmp φ).IsThresholdFree :=
  isThresholdFree_elimThresholdsWith cmp (elimUpdatesWith cmp φ)

/-- Semantic equivalence of $\varphi$ and `dynRedWith cmp φ` at every agent of every network
model when `cmp` decides $\lceil \delta(S, T) \rceil_G \le r$. -/
theorem dynSatisfies_iff_satisfies_dynRedWith [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    {δ : Set P → Set P → ℝ} [IsNormalizedPseudometric δ]
    {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsNetworkModel δ M] (a : M.Agent)
    (φ : DynamicFormula P Ω m Feeds) :
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    M.DynSatisfies δ a φ ↔ M.Satisfies a (dynRedWith cmp φ) := by
  let _ := isStaticNetworkModel_of_isNetworkModel δ M
  have hiff := (StaticModel.dynSatisfies_iff M δ a φ ((dynRedWith cmp φ).toDynamic Feeds)).mp
    (hdDerivTree_sound (dynRedDerivWith hcmp φ) M a)
  exact hiff.trans (StaticModel.dynSatisfies_toDynamic M δ a (dynRedWith cmp φ))

end ComputableSyntacticDerivations

end DynamicReduction

/-! ### Model Conversion on the Threshold-Free Fragment $\mathcal{L}_@$ -/

section ModelConversion

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Regenerate the threshold relations of a static model $M$ from its attitude profiles via
equation $a \sim_r b \iff \lceil \delta(S_M(a), S_M(b)) \rceil_G \le r$, retaining its agent
domain, nominal denotations, and atomic valuations. -/
@[expose] noncomputable def StaticModel.toNetworkModel (M : StaticModel.{uP, uO, uA} P Ω m)
    (δ : Set P → Set P → ℝ) : StaticModel.{uP, uO, uA} P Ω m :=
  StaticModel.ofAttitude M.Agent M.denote M.valAtom δ

/-- Definitional expansion of `StaticModel.toNetworkModel`. -/
lemma StaticModel.toNetworkModel_def (M : StaticModel.{uP, uO, uA} P Ω m)
    (δ : Set P → Set P → ℝ) :
    M.toNetworkModel δ = StaticModel.ofAttitude M.Agent M.denote M.valAtom δ :=
  rfl

/-- Regenerating relations of any static network model $M$ produces a network model relative
to $\delta$. -/
theorem StaticModel.isNetworkModel_toNetworkModel [NeZero m]
    (M : StaticModel.{uP, uO, uA} P Ω m) [IsStaticNetworkModel M]
    (δ : Set P → Set P → ℝ) :
    IsNetworkModel δ (M.toNetworkModel δ) :=
  let _ := IsStaticNetworkModel.finiteAgent (M := M)
  let _ := IsStaticNetworkModel.nonemptyAgent (M := M)
  StaticModel.isNetworkModel_ofAttitude M.Agent M.denote M.valAtom δ

/-- Every threshold-free formula $\chi \in \mathcal{L}_@$ has identical satisfaction in $M$ and
in the regenerated network model `M.toNetworkModel δ`. -/
theorem StaticModel.satisfies_toNetworkModel_iff (M : StaticModel.{uP, uO, uA} P Ω m)
    (δ : Set P → Set P → ℝ) {χ : StaticFormula P Ω m} (hfree : χ.IsThresholdFree)
    (a : M.Agent) :
    (M.toNetworkModel δ).Satisfies a χ ↔ M.Satisfies a χ :=
  (StaticModel.satisfies_eq_of_equiv_of_isThresholdFree (M₁ := M) (M₂ := M.toNetworkModel δ)
    (Equiv.refl M.Agent) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) hfree a).symm

/-- On the threshold-free fragment $\mathcal{L}_@$, satisfiability over static network models
coincides with satisfiability over network models relative to $\delta$. -/
theorem staticSatisfiable_iff_networkSatisfiable_of_isThresholdFree
    [Nonempty P] [NeZero m] {Feeds : Set (FeedModel P Ω m)}
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    {χ : StaticFormula P Ω m} (hfree : χ.IsThresholdFree) :
    StaticFormula.StaticSatisfiable χ ↔
      DynamicFormula.DynamicSatisfiable δ (χ.toDynamic Feeds) := by
  constructor
  · rintro ⟨M, instM, a, ha⟩
    let N := M.toNetworkModel δ
    have instN : IsNetworkModel δ N := M.isNetworkModel_toNetworkModel δ
    let _ := isStaticNetworkModel_of_isNetworkModel δ N
    let a' : N.Agent := a
    refine ⟨N, instN, a', ?_⟩
    change N.DynSatisfies δ a' (χ.toDynamic Feeds)
    rw [StaticModel.dynSatisfies_toDynamic N δ a' χ]
    exact (M.satisfies_toNetworkModel_iff δ hfree a).mpr ha
  · rintro ⟨M, instM, a, ha⟩
    let instS := isStaticNetworkModel_of_isNetworkModel δ M
    rw [StaticModel.dynSatisfies_toDynamic M δ a χ] at ha
    exact ⟨M, instS, a, ha⟩

/-- On the threshold-free fragment $\mathcal{L}_@$, validity over static network models
coincides with validity over network models relative to $\delta$. -/
theorem staticValid_iff_networkValid_of_isThresholdFree
    [Nonempty P] [NeZero m] {Feeds : Set (FeedModel P Ω m)}
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    {χ : StaticFormula P Ω m} (hfree : χ.IsThresholdFree) :
    StaticFormula.StaticValid χ ↔ DynamicFormula.DynamicValid δ (χ.toDynamic Feeds) := by
  rw [StaticFormula.staticValid_iff_not_staticSatisfiable_neg,
    DynamicFormula.dynamicValid_iff_not_dynamicSatisfiable_neg,
    ← StaticFormula.toDynamic_neg]
  exact not_congr (staticSatisfiable_iff_networkSatisfiable_of_isThresholdFree δ hfree)

end ModelConversion

/-! ### Strong Completeness of $H_D$ (Theorem 4.4) -/

section DynamicCompleteness

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- **Theorem 4.4 (`thm:dynamic-completeness`): Soundness and strong completeness of $H_D$**:
for every normalized pseudometric $\delta$, collection $\Sigma$ of feed models, and
$\Gamma \cup \{\varphi\} \subseteq \mathcal{L}_D$, $\Gamma \vdash_{H_D} \varphi$ if and only if
$\Gamma \models \varphi$ over network models. -/
theorem hdProves_iff_dynamicConsequence [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    {Feeds : Set (FeedModel P Ω m)}
    (Γ : Set (DynamicFormula P Ω m Feeds)) (φ : DynamicFormula P Ω m Feeds) :
    HDProves δ Γ φ ↔ DynamicFormula.DynamicConsequence δ Γ φ := by
  refine ⟨hdProves_sound, fun hsem ↦ ?_⟩
  by_contra hnot
  have hnotH0 : ¬ H0Proves (dynRed δ '' Γ) (dynRed δ φ) := by
    intro hH0
    have hHD0 : HDProves δ (StaticFormula.toDynamic Feeds '' (dynRed δ '' Γ))
        ((dynRed δ φ).toDynamic Feeds) :=
      hH0.toHDProves δ Feeds
    have hHD1 : HDProves δ Γ ((dynRed δ φ).toDynamic Feeds) := by
      refine hHD0.cut_set ?_
      rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
      exact .mp (.thm ⟨hdTreeIffMp (dynRedDeriv δ γ)⟩) (.hyp hγ)
    exact hnot (.mp (.thm ⟨hdTreeIffMpr (dynRedDeriv δ φ)⟩) hHD1)
  have hnotStatic : ¬ StaticFormula.StaticConsequence (dynRed δ '' Γ) (dynRed δ φ) :=
    fun hsc ↦ hnotH0 ((h0Proves_iff_staticConsequence (dynRed δ '' Γ) (dynRed δ φ)).mpr hsc)
  rw [StaticFormula.staticConsequence_iff] at hnotStatic
  push Not at hnotStatic
  rcases hnotStatic with ⟨M, instM, a, hMΓ, hMφ⟩
  let N := M.toNetworkModel δ
  have instN : IsNetworkModel δ N := M.isNetworkModel_toNetworkModel δ
  let _ := isStaticNetworkModel_of_isNetworkModel δ N
  let a' : N.Agent := a
  have hNΓ : ∀ γ ∈ Γ, N.DynSatisfies δ a' γ := by
    intro γ hγ
    have hred : N.DynSatisfies δ a' γ ↔ N.Satisfies a' (dynRed δ γ) :=
      dynSatisfies_iff_satisfies_dynRed δ N a' γ
    rw [hred, M.satisfies_toNetworkModel_iff δ (isThresholdFree_dynRed δ γ) a]
    exact hMΓ (dynRed δ γ) ⟨γ, hγ, rfl⟩
  have hNφ : N.DynSatisfies δ a' φ := @hsem N instN a' hNΓ
  have hredφ : N.DynSatisfies δ a' φ ↔ N.Satisfies a' (dynRed δ φ) :=
    dynSatisfies_iff_satisfies_dynRed δ N a' φ
  rw [hredφ, M.satisfies_toNetworkModel_iff δ (isThresholdFree_dynRed δ φ) a] at hNφ
  exact hMφ hNφ

/-- Weak completeness / theoremhood characterization: $\vdash_{H_D} \varphi \iff \models \varphi$
over network models. -/
theorem hdProvable_iff_dynamicValid [Nonempty P] [Fintype P] [Fintype Ω] [NeZero m]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    {Feeds : Set (FeedModel P Ω m)} (φ : DynamicFormula P Ω m Feeds) :
    HDProvable δ φ ↔ DynamicFormula.DynamicValid δ φ := by
  rw [← hdProves_empty_iff_hdProvable, hdProves_iff_dynamicConsequence,
    DynamicFormula.dynamicValid_def]

end DynamicCompleteness

/-! ### Decidability of $\mathcal{L}_D$ (Corollary 4.5) -/

section DynamicDecidability

variable {P : Type uP} {Ω : Type uO} {m : ℕ}

/-- Computable Boolean decision procedure for dynamic satisfiability of $\varphi \in \mathcal{L}_D$
over network models, parametrized by a Boolean grid-comparison procedure `cmp`. -/
@[expose] def decideDynamicSatisfiableWith [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (φ : DynamicFormula P Ω m Feeds) : Bool :=
  decideStaticSatisfiable (dynRedWith cmp φ)

/-- Computable Boolean decision procedure for dynamic validity of $\varphi \in \mathcal{L}_D$ over
network models, parametrized by a Boolean grid-comparison procedure `cmp`. -/
@[expose] def decideDynamicValidWith [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (cmp : Finset P → Finset P → ThresholdGrid m → Bool)
    (φ : DynamicFormula P Ω m Feeds) : Bool :=
  decideStaticValid (dynRedWith cmp φ)

/-- Dynamic satisfiability of $\varphi$ over network models coincides with static satisfiability
of `dynRedWith cmp φ` when `cmp` decides $\lceil \delta(S, T) \rceil_G \le r$. -/
theorem dynamicSatisfiable_iff_staticSatisfiable_dynRedWith
    [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    {δ : Set P → Set P → ℝ} [IsNormalizedPseudometric δ]
    {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (φ : DynamicFormula P Ω m Feeds) :
    DynamicFormula.DynamicSatisfiable δ φ ↔
      StaticFormula.StaticSatisfiable (dynRedWith cmp φ) := by
  rw [staticSatisfiable_iff_networkSatisfiable_of_isThresholdFree (Feeds := Feeds) δ
    (isThresholdFree_dynRedWith cmp φ)]
  constructor
  · rintro ⟨M, instM, a, ha⟩
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    refine ⟨M, instM, a, ?_⟩
    rw [StaticModel.dynSatisfies_toDynamic]
    exact (dynSatisfies_iff_satisfies_dynRedWith hcmp M a φ).mp ha
  · rintro ⟨M, instM, a, ha⟩
    let _ := isStaticNetworkModel_of_isNetworkModel δ M
    refine ⟨M, instM, a, ?_⟩
    rw [StaticModel.dynSatisfies_toDynamic] at ha
    exact (dynSatisfies_iff_satisfies_dynRedWith hcmp M a φ).mpr ha

/-- **Corollary 4.5 (`cor:dynamic-decidability`), comparison-parametrized satisfiability**:
`decideDynamicSatisfiableWith cmp φ = true` iff $\varphi$ is satisfiable over network models
relative to $\delta$. -/
theorem decideDynamicSatisfiableWith_eq_true_iff
    [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    {δ : Set P → Set P → ℝ} [IsNormalizedPseudometric δ]
    {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (φ : DynamicFormula P Ω m Feeds) :
    decideDynamicSatisfiableWith cmp φ = true ↔ DynamicFormula.DynamicSatisfiable δ φ := by
  rw [decideDynamicSatisfiableWith, decideStaticSatisfiable_eq_true_iff,
    dynamicSatisfiable_iff_staticSatisfiable_dynRedWith hcmp φ]

/-- **Corollary 4.5 (`cor:dynamic-decidability`), comparison-parametrized validity**:
`decideDynamicValidWith cmp φ = true` iff $\varphi$ is valid over network models relative to
$\delta$. -/
theorem decideDynamicValidWith_eq_true_iff
    [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    {δ : Set P → Set P → ℝ} [IsNormalizedPseudometric δ]
    {cmp : Finset P → Finset P → ThresholdGrid m → Bool}
    (hcmp : ∀ (S T : Finset P) (r : ThresholdGrid m),
      cmp S T r = true ↔ gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)
    (φ : DynamicFormula P Ω m Feeds) :
    decideDynamicValidWith cmp φ = true ↔ DynamicFormula.DynamicValid δ φ := by
  rw [decideDynamicValidWith, decideStaticValid_eq_true_iff,
    StaticFormula.staticValid_iff_not_staticSatisfiable_neg,
    DynamicFormula.dynamicValid_iff_not_dynamicSatisfiable_neg,
    dynamicSatisfiable_iff_staticSatisfiable_dynRedWith hcmp (.neg φ)]
  rfl

/-- Computable Boolean decision procedure for dynamic satisfiability of $\varphi \in \mathcal{L}_D$
given a `Decidable` witness `hdec` for grid comparisons $\lceil \delta(S, T) \rceil_G \le r$. -/
@[expose] def decideDynamicSatisfiable [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (δ : Set P → Set P → ℝ)
    (hdec : ∀ (S T : Finset P) (r : ThresholdGrid m),
      Decidable (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r))
    (φ : DynamicFormula P Ω m Feeds) : Bool :=
  decideDynamicSatisfiableWith (fun S T r ↦ @decide _ (hdec S T r)) φ

/-- Computable Boolean decision procedure for dynamic validity of $\varphi \in \mathcal{L}_D$ given
a `Decidable` witness `hdec` for grid comparisons $\lceil \delta(S, T) \rceil_G \le r$. -/
@[expose] def decideDynamicValid [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (δ : Set P → Set P → ℝ)
    (hdec : ∀ (S T : Finset P) (r : ThresholdGrid m),
      Decidable (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r))
    (φ : DynamicFormula P Ω m Feeds) : Bool :=
  decideDynamicValidWith (fun S T r ↦ @decide _ (hdec S T r)) φ

/-- **Corollary 4.5 (`cor:dynamic-decidability`), satisfiability**:
`decideDynamicSatisfiable δ hdec φ = true` iff $\varphi$ is satisfiable over network models. -/
theorem decideDynamicSatisfiable_eq_true_iff
    [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (hdec : ∀ (S T : Finset P) (r : ThresholdGrid m),
      Decidable (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r))
    (φ : DynamicFormula P Ω m Feeds) :
    decideDynamicSatisfiable δ hdec φ = true ↔ DynamicFormula.DynamicSatisfiable δ φ :=
  decideDynamicSatisfiableWith_eq_true_iff (fun S T r ↦ @decide_eq_true_iff _ (hdec S T r)) φ

/-- **Corollary 4.5 (`cor:dynamic-decidability`), validity**:
`decideDynamicValid δ hdec φ = true` iff $\varphi$ is valid over network models. -/
theorem decideDynamicValid_eq_true_iff
    [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (hdec : ∀ (S T : Finset P) (r : ThresholdGrid m),
      Decidable (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r))
    (φ : DynamicFormula P Ω m Feeds) :
    decideDynamicValid δ hdec φ = true ↔ DynamicFormula.DynamicValid δ φ :=
  decideDynamicValidWith_eq_true_iff (fun S T r ↦ @decide_eq_true_iff _ (hdec S T r)) φ

/-- Computable `DecidablePred` constructor for `DynamicFormula.DynamicSatisfiable δ` from decidable
grid comparisons. -/
@[expose, instance_reducible]
def decidableDynamicSatisfiableOfDecidableGrid
    [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (hdec : ∀ (S T : Finset P) (r : ThresholdGrid m),
      Decidable (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)) :
    DecidablePred (DynamicFormula.DynamicSatisfiable (Feeds := Feeds) δ) :=
  fun φ ↦ decidable_of_iff (decideDynamicSatisfiable δ hdec φ = true)
    (decideDynamicSatisfiable_eq_true_iff δ hdec φ)

/-- Computable `DecidablePred` constructor for `DynamicFormula.DynamicValid δ` from decidable
grid comparisons. -/
@[expose, instance_reducible]
def decidableDynamicValidOfDecidableGrid
    [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ]
    (hdec : ∀ (S T : Finset P) (r : ThresholdGrid m),
      Decidable (gridCeil m (δ (S : Set P) (T : Set P)) ≤ r)) :
    DecidablePred (DynamicFormula.DynamicValid (Feeds := Feeds) δ) :=
  fun φ ↦ decidable_of_iff (decideDynamicValid δ hdec φ = true)
    (decideDynamicValid_eq_true_iff δ hdec φ)

/-- Computable `DecidablePred` instance for `DynamicFormula.DynamicSatisfiable δ` under an
effective feed presentation and decidable grid comparisons. -/
instance decidableDynamicSatisfiable
    [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ] [DecidableGridComparison m δ] :
    DecidablePred (DynamicFormula.DynamicSatisfiable (Feeds := Feeds) δ) :=
  decidableDynamicSatisfiableOfDecidableGrid δ DecidableGridComparison.decLe

/-- Computable `DecidablePred` instance for `DynamicFormula.DynamicValid δ` under an effective
feed presentation and decidable grid comparisons. -/
instance decidableDynamicValid
    [Inhabited P] [FinEnum P] [FinEnum Ω] [NeZero m]
    {Feeds : Set (FeedModel P Ω m)} [EffectiveFeeds Feeds]
    (δ : Set P → Set P → ℝ) [IsNormalizedPseudometric δ] [DecidableGridComparison m δ] :
    DecidablePred (DynamicFormula.DynamicValid (Feeds := Feeds) δ) :=
  decidableDynamicValidOfDecidableGrid δ DecidableGridComparison.decLe

end DynamicDecidability

end Papers.arxiv_2609_21565
