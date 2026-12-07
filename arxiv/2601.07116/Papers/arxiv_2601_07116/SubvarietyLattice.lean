module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zidong Gao, Miaomiao Ren, Mengya Yue, "The
   Interval $[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of
   the Continuum", arXiv:2601.07116, https://arxiv.org/abs/2601.07116. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2601_07116.Defs

/-!
# Subvariety Lattice Embeddings, Flat Word Semiring Membership, and Word-Freeness Criteria

Formalization of the general universal-algebraic and word-combinatorial criteria from Section 1
and Section 2 of Zidong Gao, Miaomiao Ren, and Mengya Yue, *The Interval
$[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of the Continuum*
(`arXiv:2601.07116`, compiled source `GRY.tex`):

- **Proposition 1.3 (`GRY.tex:316-361`)**: characterization of order embeddings
  $\mathcal{P}(I) \hookrightarrow \mathcal{L}(\mathcal{V})$ via separated families
  $(A_i, \sigma_i)_{i \in I}$, preservation of arbitrary suprema (`subvarietyMapOfFamily_sSup`),
  and continuum cardinality $2^{\aleph_0}$ of $\mathcal{L}(\mathcal{V})$ and intervals
  $[\mathcal{W}, \mathcal{V}]$ when $I$ is countably infinite (`semantics_orderEmbedding_iff`,
  `card_subvariety_eq_continuum_of_family`, `card_varietyInterval_eq_continuum_of_family`).
- **Lemma 2.1 (`GRY.tex:430-434`, `\cite[Lemma 5.6]{rjzl}`)**: a word $\mathbf{w}$ is
  an isoterm for an ai-semiring $S$ if and only if the flat word semiring $S(\mathbf{w})$ belongs
  to $\mathsf{V}(S)$ (`isIsoterm_iff_flatWordSemiring_mem_variety`,
  `isIsoterm_iff_ulift_flatWordSemiring_mem_variety`).
- **Semigroup isoterm characterization (`GRY.tex:660-663`,
  `\cite[Lemma 3.3.32]{combinatorial-algebra}`)**: a word $\mathbf{w}$ is an isoterm for a
  semigroup $S$ if and only if the multiplicative semigroup reduct of $S(\mathbf{w})$ lies in
  $\mathsf{V}_s(S)$, and every ai-semiring isoterm is a semigroup isoterm
  (`semigroupIsIsoterm_iff_flatWordSemiring_mem_variety`, `SemigroupIsIsoterm.of_isIsoterm`).
- **Proposition 2.2 (`GRY.tex:447-452`)**: $\mathbf{v}$ is $\mathbf{u}$-free
  if and only if $S(\mathbf{v})$ satisfies $\mathbf{u} \approx 0$, so a pairwise free family
  $(\mathbf{w}_i)_{i \in I}$ satisfies $S(\mathbf{w}_i) \models \mathbf{w}_j \approx 0$ iff
  $i \neq j$ (`isWordFree_iff_satisfiesAiZero`, `pairwiseWordFree_satisfiesAiZero_iff`).

## Main declarations

- `subvarietyMapOfFamily`, `subvarietyMapOfFamily_subset_iff`,
  `subvarietyOrderEmbeddingOfFamily`, `subvarietyMapOfFamily_sSup`,
  `exists_family_of_orderEmbedding`, `semantics_orderEmbedding_iff`,
  `card_subvariety_eq_continuum_of_family`, `card_varietyInterval_eq_continuum_of_family`.
- `isIsoterm_iff_ulift_flatWordSemiring_mem_variety`,
  `isIsoterm_iff_flatWordSemiring_mem_variety`.
- `semigroupIsIsoterm_iff_ulift_flatWordSemiring_mem_variety`,
  `semigroupIsIsoterm_iff_flatWordSemiring_mem_variety`, `SemigroupIsIsoterm.of_isIsoterm`.
- `isWordFree_iff_satisfiesAiZero`, `pairwiseWordFree_satisfiesAiZero_iff`.

## Source correspondence

- `GRY.tex` (`arXiv:2601.07116`): Section 1,
  Section 2, and Section 3 (`GRY.tex:660-663`).

## Formalization Notes

See `README.md#formalization-notes`, `LatticeEmbeddingCounterexample.lean`, and `Errata.lean`
(`semantics_latticeEmbedding_false`, `semantics_varphi_not_meet_preserving`,
`semantics_varphi_empty_not_mem_interval`) for the counterexample showing that `(b) => (a)` of
Proposition 1.3 holds as an order embedding (`semantics_orderEmbedding_iff`, with
arbitrary suprema preserved by `subvarietyMapOfFamily_sSup`) rather than a lattice embedding.
-/

public section

namespace Papers.arxiv_2601_07116

universe u

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)
open Cardinal

/-! ### Proposition 1.3: Subvariety Lattice Embeddings and Continuum Intervals -/

section Semantics

/-- Map `M ↦ HSP({A_m | m ∈ M})` from subsets `M : Set I` to subvarieties of `V`. -/
@[expose] def subvarietyMapOfFamily {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{0} L.Structure)} (hV : IsEquationalVariety V)
    {I : Type*} (A : I → Bundled.{0} L.Structure) (hAV : ∀ i, A i ∈ V) :
    Set I → Subvariety L V :=
  fun M ↦
    { carrier := classHSP (A '' M)
      isEquationalVariety := isEquationalVariety_classHSP _
      subset := by
        have hcl := isEquationalVariety_iff_closed.mp hV
        exact (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr
          (Set.image_subset_iff.mpr fun i _ ↦ hAV i) }

theorem subvarietyMapOfFamily_def {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{0} L.Structure)} (hV : IsEquationalVariety V)
    {I : Type*} (A : I → Bundled.{0} L.Structure) (hAV : ∀ i, A i ∈ V) :
    subvarietyMapOfFamily hV A hAV = fun M ↦
      { carrier := classHSP (A '' M)
        isEquationalVariety := isEquationalVariety_classHSP _
        subset := by
          have hcl := isEquationalVariety_iff_closed.mp hV
          exact (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr
            (Set.image_subset_iff.mpr fun i _ ↦ hAV i) } :=
  rfl

@[simp] theorem subvarietyMapOfFamily_carrier {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{0} L.Structure)} (hV : IsEquationalVariety V)
    {I : Type*} (A : I → Bundled.{0} L.Structure) (hAV : ∀ i, A i ∈ V) (M : Set I) :
    (subvarietyMapOfFamily hV A hAV M).carrier = classHSP (A '' M) :=
  rfl

private lemma mem_finEquationalTheory_classHSP_image_iff {L : Language.{0, 0}}
    {I : Type*} (A : I → Bundled.{0} L.Structure) (σ : I → L.FinEquation)
    (hsep : ∀ i j : I, SatisfiesEquation (A i) (σ j).2.1 (σ j).2.2 ↔ i ≠ j)
    (M : Set I) (i : I) :
    σ i ∈ finEquationalTheory (classHSP (A '' M)) ↔ i ∉ M := by
  refine ⟨fun h hiM ↦ ?_, fun hiM ↦ ?_⟩
  · have hAi : A i ∈ classHSP (A '' M) := subset_classHSP _ ⟨i, hiM, rfl⟩
    exact (hsep i i).mp (mem_finEquationalTheory_iff.mp h (A i) hAi) rfl
  · rw [mem_finEquationalTheory_iff]
    intro B hB
    have hsub : A '' M ⊆ modelsFinEquations {σ i} := by
      rintro _ ⟨m, hmM, rfl⟩
      rw [mem_modelsFinEquations_iff]
      intro e he
      rw [Set.mem_singleton_iff.mp he]
      exact (hsep m i).mpr fun hmi ↦ hiM (hmi ▸ hmM)
    exact mem_modelsFinEquations_iff.mp
      (classHSP_subset_modelsFinEquations hsub hB) (σ i) (Set.mem_singleton _)

/-- Under separation `(A_i ⊨ σ_j ↔ i ≠ j)`, `M ⊆ N` iff `HSP({A_m | m ∈ M}) ≤ HSP({A_n | n ∈ N})`.
-/
theorem subvarietyMapOfFamily_subset_iff {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{0} L.Structure)} (hV : IsEquationalVariety V)
    {I : Type*} (A : I → Bundled.{0} L.Structure) (hAV : ∀ i, A i ∈ V)
    (σ : I → L.FinEquation)
    (hsep : ∀ i j : I, SatisfiesEquation (A i) (σ j).2.1 (σ j).2.2 ↔ i ≠ j)
    {M N : Set I} :
    M ⊆ N ↔ subvarietyMapOfFamily hV A hAV M ≤ subvarietyMapOfFamily hV A hAV N := by
  refine ⟨fun hMN ↦ classHSP_mono (Set.image_mono hMN), fun hle i hiM ↦ ?_⟩
  by_contra hiN
  have hσN : σ i ∈ finEquationalTheory (classHSP (A '' N)) :=
    (mem_finEquationalTheory_classHSP_image_iff A σ hsep N i).mpr hiN
  have hσM : σ i ∈ finEquationalTheory (classHSP (A '' M)) :=
    finEquationalTheory_anti hle hσN
  exact (mem_finEquationalTheory_classHSP_image_iff A σ hsep M i).mp hσM hiM

/-- Order embedding `Set I ↪o Subvariety L V` induced by a separated family `(A_i, σ_i)_{i ∈ I}`. -/
@[expose] def subvarietyOrderEmbeddingOfFamily {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{0} L.Structure)} (hV : IsEquationalVariety V)
    {I : Type*} (A : I → Bundled.{0} L.Structure) (hAV : ∀ i, A i ∈ V)
    (σ : I → L.FinEquation)
    (hsep : ∀ i j : I, SatisfiesEquation (A i) (σ j).2.1 (σ j).2.2 ↔ i ≠ j) :
    Set I ↪o Subvariety L V :=
  OrderEmbedding.ofMapLEIff (subvarietyMapOfFamily hV A hAV)
    (fun _ _ ↦ (subvarietyMapOfFamily_subset_iff hV A hAV σ hsep).symm)

theorem subvarietyOrderEmbeddingOfFamily_def {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{0} L.Structure)} (hV : IsEquationalVariety V)
    {I : Type*} (A : I → Bundled.{0} L.Structure) (hAV : ∀ i, A i ∈ V)
    (σ : I → L.FinEquation)
    (hsep : ∀ i j : I, SatisfiesEquation (A i) (σ j).2.1 (σ j).2.2 ↔ i ≠ j) :
    subvarietyOrderEmbeddingOfFamily hV A hAV σ hsep =
      OrderEmbedding.ofMapLEIff (subvarietyMapOfFamily hV A hAV)
        (fun _ _ ↦ (subvarietyMapOfFamily_subset_iff hV A hAV σ hsep).symm) :=
  rfl

@[simp] theorem subvarietyOrderEmbeddingOfFamily_apply {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{0} L.Structure)} (hV : IsEquationalVariety V)
    {I : Type*} (A : I → Bundled.{0} L.Structure) (hAV : ∀ i, A i ∈ V)
    (σ : I → L.FinEquation)
    (hsep : ∀ i j : I, SatisfiesEquation (A i) (σ j).2.1 (σ j).2.2 ↔ i ≠ j)
    (M : Set I) :
    subvarietyOrderEmbeddingOfFamily hV A hAV σ hsep M = subvarietyMapOfFamily hV A hAV M :=
  rfl

/-- `subvarietyMapOfFamily` preserves arbitrary suprema (`Subvariety.sSupFam`). -/
theorem subvarietyMapOfFamily_sSup {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{0} L.Structure)} (hV : IsEquationalVariety V)
    {I : Type*} (A : I → Bundled.{0} L.Structure) (hAV : ∀ i, A i ∈ V)
    {ι : Type*} (M : ι → Set I) :
    subvarietyMapOfFamily hV A hAV (⋃ k, M k) =
      Subvariety.sSupFam hV (fun k ↦ subvarietyMapOfFamily hV A hAV (M k)) := by
  apply Subvariety.ext
  rw [subvarietyMapOfFamily_carrier, Subvariety.sSupFam_carrier]
  refine Set.Subset.antisymm ?_ ?_
  · rw [Set.image_iUnion]
    exact classHSP_mono (Set.iUnion_mono fun k ↦ subset_classHSP (A '' M k))
  · have hcl := isEquationalVariety_iff_closed.mp (isEquationalVariety_classHSP (A '' ⋃ k, M k))
    rw [classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2]
    refine Set.iUnion_subset fun k ↦ ?_
    rw [subvarietyMapOfFamily_carrier]
    exact classHSP_mono (Set.image_mono (Set.subset_iUnion M k))

private lemma classHSP_singleton_freeAlgebra_eq {L : Language.{0, 0}} [L.IsAlgebraic]
    {K : Set (Bundled.{0} L.Structure)} (hK : IsEquationalVariety K) :
    classHSP {Bundled.of (c := L.Structure) (FreeAlgebra K ℕ)} = K := by
  let A : Bundled.{0} L.Structure := Bundled.of (c := L.Structure) (FreeAlgebra K ℕ)
  have hAK : A ∈ K := by
    rw [isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp hK,
      mem_modelsFinEquations_iff]
    intro e he
    exact FreeAlgebra.satisfiesEquation_of_equationalCongruence ℕ
      (mem_finEquationalTheory_iff_equationalCongruence.mp he)
  refine Set.Subset.antisymm ?_ ?_
  · have hcl := isEquationalVariety_iff_closed.mp hK
    exact (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr (Set.singleton_subset_iff.mpr hAK)
  · have hmodK : K = modelsFinEquations (finEquationalTheory K) :=
      isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp hK
    have hmodA : classHSP {A} = modelsFinEquations (finEquationalTheory {A}) :=
      (modelsFinEquations_finEquationalTheory_eq_classHSP.{0, 0, 0} {A}).symm
    conv_lhs => rw [hmodK]
    conv_rhs => rw [hmodA]
    apply modelsFinEquations_anti
    intro e he
    rw [mem_finEquationalTheory_iff]
    intro B hB v
    have hAe : SatisfiesEquation A e.2.1 e.2.2 :=
      mem_finEquationalTheory_iff.mp he A (Set.mem_singleton A)
    let vNat : ℕ → B := fun n ↦ if hn : n < e.1 then v ⟨n, hn⟩ else e.2.1.realize v
    let ψ : FreeAlgebra K ℕ →[L] B := FreeAlgebra.liftOfMem hB vNat
    let u : Fin e.1 → FreeAlgebra K ℕ := fun k ↦ FreeAlgebra.iot K ℕ k.1
    have hψu : ψ ∘ u = v := funext fun k ↦ by
      change FreeAlgebra.liftOfMem hB vNat (FreeAlgebra.iot K ℕ k.1) = v k
      rw [FreeAlgebra.liftOfMem_iot]
      simp [vNat, k.2]
    rw [← hψu, HomClass.realize_term ψ, HomClass.realize_term ψ, hAe u]

/-- Converse direction of Proposition 1.3 (`\cite[Lemma 11.8]{bs}`): any order
embedding `Set I ↪o Subvariety L V` yields a separated family `(A_i, σ_i)_{i ∈ I}` in `V`. -/
theorem exists_family_of_orderEmbedding {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{0} L.Structure)} {I : Type*} (φ : Set I ↪o Subvariety L V) :
    ∃ (A : I → Bundled.{0} L.Structure) (σ : I → L.FinEquation),
      (∀ i, A i ∈ V) ∧ (∀ i j, SatisfiesEquation (A i) (σ j).2.1 (σ j).2.2 ↔ i ≠ j) := by
  let A : I → Bundled.{0} L.Structure :=
    fun i ↦ Bundled.of (c := L.Structure) (FreeAlgebra (φ {i}).carrier ℕ)
  have hHSP : ∀ i, classHSP {A i} = (φ {i}).carrier :=
    fun i ↦ classHSP_singleton_freeAlgebra_eq (φ {i}).isEquationalVariety
  have hAV : ∀ i, A i ∈ V := fun i ↦
    (φ {i}).subset (hHSP i ▸ subset_classHSP {A i} (Set.mem_singleton _))
  have hex : ∀ i : I, ∃ e : L.FinEquation,
      e ∈ finEquationalTheory (φ (Set.univ \ {i})).carrier ∧
        ¬ SatisfiesEquation (A i) e.2.1 e.2.2 := by
    intro i
    have hnot_sub : ¬ (φ {i} ≤ φ (Set.univ \ {i})) := by
      rw [φ.le_iff_le]
      intro h
      exact (h (Set.mem_singleton i)).2 rfl
    rw [Subvariety.le_iff] at hnot_sub
    have hmod := isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp
      (φ (Set.univ \ {i})).isEquationalVariety
    rw [hmod] at hnot_sub
    simp only [Set.subset_def, mem_modelsFinEquations_iff, not_forall] at hnot_sub
    rcases hnot_sub with ⟨B, hBi, e, he, hBnot⟩
    refine ⟨e, he, fun hAsat ↦ hBnot ?_⟩
    have hsub : {A i} ⊆ modelsFinEquations {e} :=
      Set.singleton_subset_iff.mpr (mem_modelsFinEquations_iff.mpr fun e' he' ↦
        Set.mem_singleton_iff.mp he' ▸ hAsat)
    have hBi' : B ∈ classHSP {A i} := (hHSP i).symm ▸ hBi
    exact mem_modelsFinEquations_iff.mp
      (classHSP_subset_modelsFinEquations hsub hBi') e (Set.mem_singleton e)
  choose σ hσ_mem hσ_not using hex
  refine ⟨A, σ, hAV, fun i j ↦ ⟨fun hsat hij ↦ hσ_not j (hij ▸ hsat), fun hij ↦ ?_⟩⟩
  have hle : φ {i} ≤ φ (Set.univ \ {j}) :=
    φ.monotone (Set.singleton_subset_iff.mpr ⟨trivial, hij⟩)
  have hAi : A i ∈ (φ (Set.univ \ {j})).carrier :=
    hle (hHSP i ▸ subset_classHSP {A i} (Set.mem_singleton _))
  exact mem_finEquationalTheory_iff.mp (hσ_mem j) (A i) hAi

/-- **Proposition 1.3 (equivalence)**: `Set I` order-embeds into `Subvariety L V`
iff there exists a family `(A_i)_{i ∈ I}` in `V` and identities `(σ_i)_{i ∈ I}` separating them. -/
theorem semantics_orderEmbedding_iff {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{0} L.Structure)} (hV : IsEquationalVariety V) (I : Type*) :
    Nonempty (Set I ↪o Subvariety L V) ↔
      ∃ (A : I → Bundled.{0} L.Structure) (σ : I → L.FinEquation),
        (∀ i, A i ∈ V) ∧ (∀ i j, SatisfiesEquation (A i) (σ j).2.1 (σ j).2.2 ↔ i ≠ j) :=
  ⟨fun ⟨φ⟩ ↦ exists_family_of_orderEmbedding φ,
   fun ⟨A, σ, hAV, hsep⟩ ↦ ⟨subvarietyOrderEmbeddingOfFamily hV A hAV σ hsep⟩⟩

/-- When `I` is countably infinite and `L` has countably many function symbols, any separated
family `(A_i, σ_i)_{i ∈ I}` in `V` forces `#(Subvariety L V) = 𝔠`. -/
theorem card_subvariety_eq_continuum_of_family {L : Language.{0, 0}} [L.IsAlgebraic]
    (hF : Countable (Σ l : ℕ, L.Functions l))
    {V : Set (Bundled.{0} L.Structure)} (hV : IsEquationalVariety V)
    {I : Type u} [Countable I] [Infinite I]
    (A : I → Bundled.{0} L.Structure) (hAV : ∀ i, A i ∈ V)
    (σ : I → L.FinEquation)
    (hsep : ∀ i j : I, SatisfiesEquation (A i) (σ j).2.1 (σ j).2.2 ↔ i ≠ j) :
    #(Subvariety L V) = 𝔠 := by
  let emb := subvarietyOrderEmbeddingOfFamily hV A hAV σ hsep
  have hle : Cardinal.lift.{1, u} #(Set I) ≤ Cardinal.lift.{u, 1} #(Subvariety L V) :=
    Cardinal.lift_mk_le_lift_mk_of_injective emb.injective
  have hset : #(Set I) = Cardinal.lift.{u, 0} 𝔠 := by
    rw [Cardinal.mk_set, Cardinal.mk_eq_aleph0 I]
    simp [Cardinal.lift_continuum]
  have hlow : Cardinal.lift.{u, 1} (Cardinal.lift.{1, 0} 𝔠) ≤
      Cardinal.lift.{u, 1} #(Subvariety L V) := by
    simpa [hset, Cardinal.lift_continuum] using hle
  have hup : Cardinal.lift.{u, 1} #(Subvariety L V) ≤
      Cardinal.lift.{u, 1} (Cardinal.lift.{1, 0} 𝔠) :=
    Cardinal.lift_le.{u, 1}.mpr
      (by simpa [Cardinal.lift_continuum] using Subvariety.card_le_continuum L hF V)
  have heq : #(Subvariety L V) = Cardinal.lift.{1, 0} 𝔠 :=
    Cardinal.lift_inj.{1, u}.mp (le_antisymm hup hlow)
  simpa [Cardinal.lift_continuum] using heq

/-- If in addition `W ⊆ V` is an equational variety contained in `HSP({A_i})` for every `i ∈ I`,
then the variety interval `[W, V]` has cardinality `𝔠`. -/
theorem card_varietyInterval_eq_continuum_of_family {L : Language.{0, 0}} [L.IsAlgebraic]
    (hF : Countable (Σ l : ℕ, L.Functions l))
    {W V : Set (Bundled.{0} L.Structure)} (hV : IsEquationalVariety V)
    (hWV : W ⊆ V)
    {I : Type u} [Countable I] [Infinite I]
    (A : I → Bundled.{0} L.Structure) (hAV : ∀ i, A i ∈ V)
    (hWA : ∀ i, W ⊆ classHSP {A i})
    (σ : I → L.FinEquation)
    (hsep : ∀ i j : I, SatisfiesEquation (A i) (σ j).2.1 (σ j).2.2 ↔ i ≠ j) :
    #(VarietyInterval L W V) = 𝔠 := by
  let f : Set I → VarietyInterval L W V := fun M ↦
    ⟨classHSP (W ∪ A '' M), isEquationalVariety_classHSP _,
      Set.subset_union_left.trans (subset_classHSP _),
      by
        have hcl := isEquationalVariety_iff_closed.mp hV
        exact (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr
          (Set.union_subset hWV (Set.image_subset_iff.mpr fun i _ ↦ hAV i))⟩
  have hσ_iff : ∀ (M : Set I) (i : I),
      σ i ∈ finEquationalTheory (f M).1 ↔ i ∉ M := by
    intro M i
    refine ⟨fun h hiM ↦ ?_, fun hiM ↦ ?_⟩
    · have hAi : A i ∈ (f M).1 := subset_classHSP _ (Or.inr ⟨i, hiM, rfl⟩)
      exact (hsep i i).mp (mem_finEquationalTheory_iff.mp h (A i) hAi) rfl
    · obtain ⟨j, hji⟩ := Infinite.exists_notMem_finset ({i} : Finset I)
      rw [Finset.mem_singleton] at hji
      have hAj_mod : {A j} ⊆ modelsFinEquations {σ i} :=
        Set.singleton_subset_iff.mpr (mem_modelsFinEquations_iff.mpr fun e he ↦
          Set.mem_singleton_iff.mp he ▸ (hsep j i).mpr hji)
      have hW_mod : W ⊆ modelsFinEquations {σ i} :=
        (hWA j).trans (classHSP_subset_modelsFinEquations hAj_mod)
      have hsub : W ∪ A '' M ⊆ modelsFinEquations {σ i} := by
        refine Set.union_subset hW_mod ?_
        rintro _ ⟨m, hmM, rfl⟩
        rw [mem_modelsFinEquations_iff]
        intro e he
        rw [Set.mem_singleton_iff.mp he]
        exact (hsep m i).mpr fun hmi ↦ hiM (hmi ▸ hmM)
      rw [mem_finEquationalTheory_iff]
      intro B hB
      exact mem_modelsFinEquations_iff.mp
        (classHSP_subset_modelsFinEquations hsub hB) (σ i) (Set.mem_singleton _)
  have hinj : Function.Injective f := by
    intro M N hMN
    ext i
    have hth : finEquationalTheory (f M).1 = finEquationalTheory (f N).1 :=
      congrArg (fun U : VarietyInterval L W V ↦ finEquationalTheory U.1) hMN
    have hiff : i ∉ M ↔ i ∉ N := by
      rw [← hσ_iff M i, ← hσ_iff N i, hth]
    exact not_iff_not.mp hiff
  have hle : Cardinal.lift.{1, u} #(Set I) ≤ Cardinal.lift.{u, 1} #(VarietyInterval L W V) :=
    Cardinal.lift_mk_le_lift_mk_of_injective hinj
  have hset : #(Set I) = Cardinal.lift.{u, 0} 𝔠 := by
    rw [Cardinal.mk_set, Cardinal.mk_eq_aleph0 I]
    simp [Cardinal.lift_continuum]
  have hlow : Cardinal.lift.{u, 1} (Cardinal.lift.{1, 0} 𝔠) ≤
      Cardinal.lift.{u, 1} #(VarietyInterval L W V) := by
    simpa [hset, Cardinal.lift_continuum] using hle
  have hup : Cardinal.lift.{u, 1} #(VarietyInterval L W V) ≤
      Cardinal.lift.{u, 1} (Cardinal.lift.{1, 0} 𝔠) :=
    Cardinal.lift_le.{u, 1}.mpr
      (by simpa [Cardinal.lift_continuum] using VarietyInterval.card_le_continuum L hF W V)
  have heq : #(VarietyInterval L W V) = Cardinal.lift.{1, 0} 𝔠 :=
    Cardinal.lift_inj.{1, u}.mp (le_antisymm hup hlow)
  simpa [Cardinal.lift_continuum] using heq

end Semantics

/-! ### Private Word and Flat-Semiring Helpers -/

section WordAndFlatHelpers

private lemma lift_comp_map {α β S : Type*} [Semigroup S] (f : α → β) (v : β → S)
    (w : FreeSemigroup α) :
    FreeSemigroup.lift v (FreeSemigroup.map f w) = FreeSemigroup.lift (v ∘ f) w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [FreeSemigroup.map_of]
  | ih2 a y _ ih =>
    simp only [map_mul, FreeSemigroup.map_of, FreeSemigroup.lift_of, Function.comp_apply, ih]

private lemma lift_comp_lift {α β S : Type*} [Semigroup S] (φ : α → FreeSemigroup β) (v : β → S)
    (w : FreeSemigroup α) :
    FreeSemigroup.lift v (FreeSemigroup.lift φ w) =
      FreeSemigroup.lift (fun a ↦ FreeSemigroup.lift v (φ a)) w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp
  | ih2 a y _ ih => simp only [map_mul, FreeSemigroup.lift_of, ih]

private lemma lift_eq_of_eqOn_vars {α S : Type*} [Semigroup S] [DecidableEq α] {f g : α → S}
    {w : FreeSemigroup α} (h : ∀ a ∈ w.vars, f a = g a) :
    FreeSemigroup.lift f w = FreeSemigroup.lift g w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [h a (by simp)]
  | ih2 a y _ ih =>
    rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
      h a (by simp), ih (fun b hb ↦ h b (by simp [hb]))]

private lemma lift_id_word {α : Type*} (w : FreeSemigroup α) :
    FreeSemigroup.lift (FreeSemigroup.of : α → FreeSemigroup α) w = w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp
  | ih2 a y _ ih => rw [map_mul, FreeSemigroup.lift_of, ih]

private lemma isSubword_of_mem_toList {α : Type*} {a : α} {w : FreeSemigroup α}
    (ha : a ∈ w.toList) : (FreeSemigroup.of a).IsSubword w := by
  rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_of]
  rcases List.append_of_mem ha with ⟨l, r, hlr⟩
  exact ⟨l, r, by simpa [List.append_assoc] using hlr.symm⟩

private lemma exists_wrapList_of_isSubword {α : Type*} {u w : FreeSemigroup α}
    (h : u.IsSubword w) : ∃ l r : List α, FreeSemigroup.wrapList l u r = w := by
  rcases h with ⟨l, r, hlr⟩
  refine ⟨l, r, FreeSemigroup.toList_injective ?_⟩
  simpa [FreeSemigroup.toList_wrapList, List.append_assoc] using hlr

private lemma wrapList_inj {α : Type*} {l : List α} {u₁ u₂ : FreeSemigroup α} {r : List α}
    (h : FreeSemigroup.wrapList l u₁ r = FreeSemigroup.wrapList l u₂ r) : u₁ = u₂ := by
  have hl := congrArg FreeSemigroup.toList h
  simp only [FreeSemigroup.toList_wrapList, List.append_assoc] at hl
  exact FreeSemigroup.toList_injective (List.append_cancel_right (List.append_cancel_left hl))

private lemma lift_isSubword_of_mem_vars {α β : Type*} [DecidableEq α]
    (φ : α → FreeSemigroup β) {w : FreeSemigroup α} {a : α} (ha : a ∈ w.vars) :
    (φ a).IsSubword (FreeSemigroup.lift φ w) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 b =>
    rw [FreeSemigroup.vars_of, Finset.mem_singleton] at ha
    subst ha
    exact FreeSemigroup.IsSubword.refl _
  | ih2 b y _ ih =>
    rw [map_mul, FreeSemigroup.lift_of]
    rw [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, Finset.mem_union,
      Finset.mem_singleton] at ha
    rcases ha with rfl | hy
    · exact FreeSemigroup.IsSubword.left_of_mul _ _
    · exact (ih hy).trans (FreeSemigroup.IsSubword.right_of_mul _ _)

private lemma length_le_length_lift_of_mem_vars {α β : Type*} [DecidableEq α]
    (φ : α → FreeSemigroup β) {w : FreeSemigroup α} {a : α} (ha : a ∈ w.vars) :
    (φ a).length ≤ (FreeSemigroup.lift φ w).length := by
  rcases lift_isSubword_of_mem_vars φ ha with ⟨l, r, hlr⟩
  have hlen := congrArg List.length hlr
  simp only [FreeSemigroup.length_toList, List.length_append] at hlen
  omega

private lemma length_le_length_wrapList {α : Type*} (l : List α) (u : FreeSemigroup α)
    (r : List α) : u.length ≤ (FreeSemigroup.wrapList l u r).length := by
  have hlen := congrArg List.length (FreeSemigroup.toList_wrapList l u r)
  simp only [FreeSemigroup.length_toList, List.length_append] at hlen
  omega

private lemma flat_add_eq_self_iff {α : Type*} {W : Set (FreeSemigroup α)}
    {a b : FlatWordSemiring W} (hb : b ≠ 0) :
    a + b = b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, AddIdempSemiring.add_self]⟩
  by_contra hab
  rw [FlatWordSemiring.add_eq_of_ne hab] at h
  exact hb h.symm

private lemma eq_of_finsetSum_ne_zero {α ι : Type*} {W : Set (FreeSemigroup α)}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → FlatWordSemiring W)
    (hne : AddIdempSemiring.finsetSum s hs f ≠ 0) {i : ι} (hi : i ∈ s) :
    f i = AddIdempSemiring.finsetSum s hs f :=
  (flat_add_eq_self_iff hne).mp
    (AddIdempSemiring.natLE_iff.mp (AddIdempSemiring.natLE_finsetSum hs f hi))

private lemma lift_flat_eq_zero_of_exists_zero {α β : Type*} {W : Set (FreeSemigroup α)}
    [DecidableEq β] (v : β → FlatWordSemiring W) (w : FreeSemigroup β)
    (h0 : ∃ i ∈ w.vars, v i = 0) :
    FreeSemigroup.lift v w = 0 := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    rcases h0 with ⟨i, hi, hvi⟩
    rw [FreeSemigroup.vars_of, Finset.mem_singleton] at hi
    subst hi
    simpa using hvi
  | ih2 a y _ ih =>
    rcases h0 with ⟨i, hi, hvi⟩
    rw [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, Finset.mem_union,
      Finset.mem_singleton] at hi
    rw [map_mul, FreeSemigroup.lift_of]
    rcases hi with rfl | hy
    · rw [hvi, zero_mul]
    · rw [ih ⟨i, hy, hvi⟩, mul_zero]

private lemma lift_flat_word_of_forall_eq_word {α β : Type*} {W : Set (FreeSemigroup α)}
    [DecidableEq β] (v : β → FlatWordSemiring W) (φ : β → FreeSemigroup α)
    (w : FreeSemigroup β)
    (hφ : ∀ i ∈ w.vars, ∃ hi : φ i ∈ wordSubwords W, v i = FlatWordSemiring.word (φ i) hi)
    (hw : FreeSemigroup.lift φ w ∈ wordSubwords W) :
    FreeSemigroup.lift v w = FlatWordSemiring.word (FreeSemigroup.lift φ w) hw := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    obtain ⟨_, hva⟩ := hφ a (by simp)
    simpa using hva
  | ih2 a y _ ih =>
    obtain ⟨ha, hva⟩ := hφ a (by simp)
    have hy_sub : FreeSemigroup.lift φ y ∈ wordSubwords W := by
      rcases hw with ⟨z, hzW, hz⟩
      refine ⟨z, hzW, ?_⟩
      have hsub : (FreeSemigroup.lift φ y).IsSubword
          (FreeSemigroup.lift φ (FreeSemigroup.of a * y)) := by
        rw [map_mul, FreeSemigroup.lift_of]
        exact FreeSemigroup.IsSubword.right_of_mul _ _
      exact hsub.trans hz
    have ihy := ih (fun i hi ↦ hφ i (by simp [hi])) hy_sub
    have hw' : φ a * FreeSemigroup.lift φ y ∈ wordSubwords W := by
      simpa [map_mul, FreeSemigroup.lift_of] using hw
    rw [map_mul, FreeSemigroup.lift_of, hva, ihy,
      FlatWordSemiring.mul_word_word_of_mem ha hy_sub hw']
    exact FlatWordSemiring.word_inj.mpr (by simp [map_mul, FreeSemigroup.lift_of])

private lemma toList_map_freeSemigroup {α β : Type*} (g : α → β) (w : FreeSemigroup α) :
    (w.map g).toList = w.toList.map g := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [FreeSemigroup.toList_of]
  | ih2 a y _ ihy => simp [map_mul, FreeSemigroup.toList_of, FreeSemigroup.toList_mul, ihy]

private lemma lift_flat_eq_word_iff {α β : Type*} {W : Set (FreeSemigroup α)} [DecidableEq β]
    (v : β → FlatWordSemiring W) (w : FreeSemigroup β) (u : FreeSemigroup α)
    (hu : u ∈ wordSubwords W) :
    FreeSemigroup.lift v w = FlatWordSemiring.word u hu ↔
      ∃ φ : β → FreeSemigroup α,
        (∀ i ∈ w.vars, ∃ hi : φ i ∈ wordSubwords W, v i = FlatWordSemiring.word (φ i) hi) ∧
          FreeSemigroup.lift φ w = u := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ, hφu⟩ ↦
    (lift_flat_word_of_forall_eq_word v φ w hφ (hφu.symm ▸ hu)).trans
      (FlatWordSemiring.word_inj.mpr hφu)⟩
  have hne_var : ∀ i ∈ w.vars, v i ≠ 0 := fun i hi hvi ↦
    FlatWordSemiring.word_ne_zero u hu
      (h.symm.trans (lift_flat_eq_zero_of_exists_zero v w ⟨i, hi, hvi⟩))
  let φ : β → FreeSemigroup α := fun i ↦
    match v i with
    | .zero => u
    | .word x _ => x
  have hφ : ∀ i ∈ w.vars, ∃ hi : φ i ∈ wordSubwords W, v i = FlatWordSemiring.word (φ i) hi := by
    intro i hi
    have hvi_ne := hne_var i hi
    cases hvi : v i with
    | zero => exact (hvi_ne hvi).elim
    | word x hx =>
      have hφi : φ i = x := by simp [φ, hvi]
      exact ⟨hφi ▸ hx, FlatWordSemiring.word_inj.mpr hφi.symm⟩
  refine ⟨φ, hφ, ?_⟩
  have hind : ∀ (z : FreeSemigroup β) (u' : FreeSemigroup α) (hu' : u' ∈ wordSubwords W),
      FreeSemigroup.lift v z = FlatWordSemiring.word u' hu' →
      (∀ i ∈ z.vars, ∃ hi : φ i ∈ wordSubwords W, v i = FlatWordSemiring.word (φ i) hi) →
      FreeSemigroup.lift φ z = u' := by
    intro z
    induction z using FreeSemigroup.recOnMul with
    | ih1 a =>
      intro u' hu' hz hφz
      obtain ⟨_, hva⟩ := hφz a (by simp)
      rw [FreeSemigroup.lift_of] at hz ⊢
      rw [hva] at hz
      exact FlatWordSemiring.word_inj.mp hz
    | ih2 a y _ ih =>
      intro u' hu' hz hφz
      obtain ⟨ha, hva⟩ := hφz a (by simp)
      have hy_ne : FreeSemigroup.lift v y ≠ 0 := fun hy0 ↦ by
        rw [map_mul, hy0, mul_zero] at hz
        exact FlatWordSemiring.word_ne_zero u' hu' hz.symm
      cases hvy : FreeSemigroup.lift v y with
      | zero => exact (hy_ne hvy).elim
      | word uy huy =>
        rw [map_mul, FreeSemigroup.lift_of, hva, hvy, FlatWordSemiring.mul_word_word] at hz
        split_ifs at hz with hauy
        have heq := FlatWordSemiring.word_inj.mp hz
        have ihy := ih uy huy hvy (fun i hi ↦ hφz i (by simp [hi]))
        rw [map_mul, FreeSemigroup.lift_of, ihy]
        exact heq
  exact hind w u hu h hφ

private def termPrependList {α : Type*} :
    List α → addIdempSemiring.Term α → addIdempSemiring.Term α
  | [], t => t
  | a :: l, t => AddIdempSemiring.mulTerm (.var a) (termPrependList l t)

private def termAppendList {α : Type*} (t : addIdempSemiring.Term α) :
    List α → addIdempSemiring.Term α
  | [] => t
  | a :: r => termAppendList (AddIdempSemiring.mulTerm t (.var a)) r

private def termWrapList {α : Type*} (l : List α) (t : addIdempSemiring.Term α)
    (r : List α) : addIdempSemiring.Term α :=
  termAppendList (termPrependList l t) r

private lemma wordSupport_termPrependList {α : Type*} [DecidableEq α]
    (l : List α) (t : addIdempSemiring.Term α) :
    (termPrependList l t).wordSupport = t.wordSupport.image (FreeSemigroup.prependList l) := by
  induction l with
  | nil =>
    ext w
    simp only [termPrependList, Finset.mem_image]
    exact ⟨fun hw ↦ ⟨w, hw, FreeSemigroup.toList_injective
        (by simp [FreeSemigroup.toList_prependList])⟩,
      fun ⟨u, hu, huw⟩ ↦ by
        have h1 : FreeSemigroup.prependList [] u = u :=
          FreeSemigroup.toList_injective (by simp [FreeSemigroup.toList_prependList])
        rwa [← huw, h1]⟩
  | cons a l ih =>
    ext w
    simp only [termPrependList, Term.wordSupport_mulTerm, Term.wordSupport_var, ih,
      AddIdempSemiring.mem_mulFinset, Finset.mem_singleton, Finset.mem_image, exists_eq_left]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨u, hu, FreeSemigroup.toList_injective ?_⟩
      simp [FreeSemigroup.toList_prependList]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨FreeSemigroup.prependList l u, ⟨u, hu, rfl⟩, FreeSemigroup.toList_injective ?_⟩
      simp [FreeSemigroup.toList_prependList]

private lemma wordSupport_termAppendList {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) (r : List α) :
    (termAppendList t r).wordSupport =
      t.wordSupport.image (fun u ↦ FreeSemigroup.appendList u r) := by
  induction r generalizing t with
  | nil =>
    ext w
    simp only [termAppendList, Finset.mem_image]
    exact ⟨fun hw ↦ ⟨w, hw, FreeSemigroup.toList_injective
        (by simp [FreeSemigroup.toList_appendList])⟩,
      fun ⟨u, hu, huw⟩ ↦ by
        have h1 : FreeSemigroup.appendList u [] = u :=
          FreeSemigroup.toList_injective (by simp [FreeSemigroup.toList_appendList])
        rwa [← huw, h1]⟩
  | cons a r ih =>
    ext w
    rw [termAppendList, ih]
    simp only [Term.wordSupport_mulTerm, Term.wordSupport_var, AddIdempSemiring.mem_mulFinset,
      Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
      refine ⟨u, hu, FreeSemigroup.toList_injective ?_⟩
      simp [FreeSemigroup.toList_appendList, List.append_assoc]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u * FreeSemigroup.of a, ⟨u, hu, FreeSemigroup.of a, rfl, rfl⟩,
        FreeSemigroup.toList_injective ?_⟩
      simp [FreeSemigroup.toList_appendList, List.append_assoc]

private lemma wordSupport_termWrapList {α : Type*} [DecidableEq α]
    (l : List α) (t : addIdempSemiring.Term α) (r : List α) :
    (termWrapList l t r).wordSupport =
      t.wordSupport.image (fun u ↦ FreeSemigroup.wrapList l u r) := by
  rw [termWrapList, wordSupport_termAppendList, wordSupport_termPrependList, Finset.image_image]
  rfl

private lemma wordSupport_subst_toTerm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (t : addIdempSemiring.Term α) (φ : α → FreeSemigroup β) :
    (t.subst (fun a ↦ (φ a).toTerm)).wordSupport =
      t.wordSupport.image (FreeSemigroup.lift φ) := by
  induction t using AddIdempSemiring.term_ind with
  | var a => simp
  | add t₁ t₂ ih₁ ih₂ =>
    have hfn : (fun i ↦ (![t₁, t₂] i).subst (fun a ↦ (φ a).toTerm)) =
        ![t₁.subst (fun a ↦ (φ a).toTerm), t₂.subst (fun a ↦ (φ a).toTerm)] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [AddIdempSemiring.addTerm_def, Term.subst, hfn]
    change (t₁.subst (fun a ↦ (φ a).toTerm)).wordSupport ∪
        (t₂.subst (fun a ↦ (φ a).toTerm)).wordSupport =
      (t₁.wordSupport ∪ t₂.wordSupport).image (FreeSemigroup.lift φ)
    rw [Finset.image_union, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    have hfn : (fun i ↦ (![t₁, t₂] i).subst (fun a ↦ (φ a).toTerm)) =
        ![t₁.subst (fun a ↦ (φ a).toTerm), t₂.subst (fun a ↦ (φ a).toTerm)] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [AddIdempSemiring.mulTerm_def, Term.subst, hfn]
    change AddIdempSemiring.mulFinset
        (t₁.subst (fun a ↦ (φ a).toTerm)).wordSupport
        (t₂.subst (fun a ↦ (φ a).toTerm)).wordSupport =
      (AddIdempSemiring.mulFinset t₁.wordSupport t₂.wordSupport).image (FreeSemigroup.lift φ)
    rw [ih₁, ih₂]
    ext w
    simp only [AddIdempSemiring.mem_mulFinset, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u * v, ⟨u, hu, v, hv, rfl⟩, map_mul _ u v⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨FreeSemigroup.lift φ u, ⟨u, hu, rfl⟩,
        FreeSemigroup.lift φ v, ⟨v, hv, rfl⟩, (map_mul _ u v).symm⟩

private lemma satisfiesEquation_termWrapList {S α : Type*} [AddIdempSemiring S]
    (l : List α) {t₁ t₂ : addIdempSemiring.Term α} (r : List α)
    (h : SatisfiesEquation S t₁ t₂) :
    SatisfiesEquation S (termWrapList l t₁ r) (termWrapList l t₂ r) := by
  have hpre : SatisfiesEquation S (termPrependList l t₁) (termPrependList l t₂) := by
    induction l with
    | nil => exact h
    | cons a l ih =>
      intro v
      simp only [termPrependList, AddIdempSemiring.realize_mulTerm, ih v]
  have happ : ∀ (s₁ s₂ : addIdempSemiring.Term α) (r : List α),
      SatisfiesEquation S s₁ s₂ →
        SatisfiesEquation S (termAppendList s₁ r) (termAppendList s₂ r) := by
    intro s₁ s₂ r
    induction r generalizing s₁ s₂ with
    | nil => exact id
    | cons a r ih =>
      intro hs
      exact ih _ _ fun v ↦ by simp only [AddIdempSemiring.realize_mulTerm, hs v]
  exact happ _ _ r hpre

private lemma satisfiesEquation_bundled_ulift_addIdemp_iff {T : Type} [AddIdempSemiring T]
    {α : Type*} {t₁ t₂ : addIdempSemiring.Term α} :
    SatisfiesEquation (AddIdempSemiring.bundled.{u} (ULift.{u} T)) t₁ t₂ ↔
      SatisfiesEquation T t₁ t₂ := by
  let he : @Language.Equiv addIdempSemiring T (ULift.{u} T)
      AddIdempSemiring.toStructure
      (@AddIdempSemiring.toStructure (ULift.{u} T) AddIdempSemiring.instULift) :=
    AddIdempSemiring.mkEquiv (Equiv.ulift (α := T)).symm (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact (@Equiv.satisfiesEquation_iff addIdempSemiring T (ULift.{u} T)
    AddIdempSemiring.toStructure
    (@AddIdempSemiring.toStructure (ULift.{u} T) AddIdempSemiring.instULift)
    he α t₁ t₂).symm

end WordAndFlatHelpers

/-! ### Lemma 2.1: Isoterm Characterization via `FlatWordSemiring` -/

section IsotermCharacterization

/-- **Lemma 2.1 (`\cite[Lemma 5.6]{rjzl}`, universe-polymorphic form)**: a word `w` is
an isoterm for an ai-semiring `S : Type u` iff `ULift.{u} (FlatWordSemiring {w})` lies in
`AddIdempSemiring.variety S`. -/
theorem isIsoterm_iff_ulift_flatWordSemiring_mem_variety (S : Type u) [AddIdempSemiring S]
    {α : Type} [DecidableEq α] (w : FreeSemigroup α) :
    IsIsoterm S w ↔
      AddIdempSemiring.bundled.{u} (ULift.{u} (FlatWordSemiring ({w} : Set (FreeSemigroup α)))) ∈
        AddIdempSemiring.variety S := by
  classical
  let W : Set (FreeSemigroup α) := {w}
  have hwW : w ∈ wordSubwords W := subset_wordSubwords W (Set.mem_singleton w)
  rw [AddIdempSemiring.mem_variety_iff]
  simp only [satisfiesEquation_bundled_ulift_addIdemp_iff.{u}]
  refine ⟨fun hiso e he v ↦ ?_, fun hvar ↦ (isMinimalWord_iff_isIsoterm S w).mp fun u hle ↦ ?_⟩
  · by_cases hboth0 : e.2.1.realize v = 0 ∧ e.2.2.realize v = 0
    · exact hboth0.1.trans hboth0.2.symm
    · have hside : ∀ (P Q : addIdempSemiring.Term (Fin e.1)),
          SatisfiesEquation S P Q → Q.realize v ≠ 0 → P.realize v = Q.realize v := by
        intro P Q hPQ hQ0
        cases hQv : Q.realize v with
        | zero => exact (hQ0 hQv).elim
        | word u hu =>
          have hallQ : ∀ q ∈ Q.wordSupport,
              FreeSemigroup.lift v q = FlatWordSemiring.word u hu := by
            intro q hq
            have hq_eq := eq_of_finsetSum_ne_zero Q.wordSupport Q.wordSupport_nonempty
              (FreeSemigroup.lift v)
              (by rwa [← AddIdempSemiring.realize_eq_finsetSum_wordSupport]) hq
            rwa [← AddIdempSemiring.realize_eq_finsetSum_wordSupport, hQv] at hq_eq
          obtain ⟨q₀, hq₀⟩ := Q.wordSupport_nonempty
          have hu_sub : u.IsSubword w := by
            rcases hu with ⟨w', hw', huw'⟩
            rwa [Set.mem_singleton_iff.mp hw'] at huw'
          obtain ⟨l, r, hlr⟩ := exists_wrapList_of_isSubword hu_sub
          let longWord : FreeSemigroup α :=
            FreeSemigroup.ofList (List.replicate (w.length + 1) w.head) (by simp)
          let φ : Fin e.1 → FreeSemigroup α := fun i ↦
            match v i with
            | .zero => longWord
            | .word x _ => x
          have hφ_eq : ∀ {q : FreeSemigroup (Fin e.1)},
              FreeSemigroup.lift v q = FlatWordSemiring.word u hu →
                FreeSemigroup.lift φ q = u := by
            intro q hq
            obtain ⟨φq, hφq, hφqu⟩ := (lift_flat_eq_word_iff v q u hu).mp hq
            rw [← hφqu]
            refine lift_eq_of_eqOn_vars fun i hi ↦ ?_
            obtain ⟨_, hvi⟩ := hφq i hi
            simp [φ, hvi]
          have hQ_supp : (termWrapList l (Q.subst (fun i ↦ (φ i).toTerm)) r).wordSupport = {w} := by
            rw [wordSupport_termWrapList, wordSupport_subst_toTerm]
            ext z
            simp only [Finset.mem_image, Finset.mem_singleton]
            refine ⟨?_, fun hz ↦ ?_⟩
            · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
              rw [hφ_eq (hallQ q hq), hlr]
            · subst hz
              refine ⟨u, ⟨q₀, hq₀, hφ_eq (hallQ q₀ hq₀)⟩, hlr⟩
          have hSwQ : SatisfiesEquation S w.toTerm
              (termWrapList l (Q.subst (fun i ↦ (φ i).toTerm)) r) :=
            AddIdempSemiring.realize_eq_of_wordSupport_eq
              (by rw [Term.wordSupport_toTerm, hQ_supp])
          have hSwP : SatisfiesEquation S w.toTerm
              (termWrapList l (P.subst (fun i ↦ (φ i).toTerm)) r) :=
            hSwQ.trans (satisfiesEquation_termWrapList l r (hPQ.subst _)).symm
          have hP_supp := hiso _ hSwP
          rw [wordSupport_termWrapList, wordSupport_subst_toTerm] at hP_supp
          have hallP : ∀ p ∈ P.wordSupport,
              FreeSemigroup.lift v p = FlatWordSemiring.word u hu := by
            intro p hp
            have hwrap_mem :
                FreeSemigroup.wrapList l (FreeSemigroup.lift φ p) r ∈ ({w} : Finset _) :=
              hP_supp ▸ Finset.mem_image.mpr ⟨FreeSemigroup.lift φ p,
                Finset.mem_image.mpr ⟨p, hp, rfl⟩, rfl⟩
            have hwrap_eq : FreeSemigroup.wrapList l (FreeSemigroup.lift φ p) r = w :=
              Finset.mem_singleton.mp hwrap_mem
            have hno_zero : ∀ i ∈ p.vars, v i ≠ 0 := by
              intro i hi hvi0
              have hlen1 : longWord.length ≤ (FreeSemigroup.lift φ p).length := by
                have hφi : φ i = longWord := by simp [φ, hvi0]
                simpa [hφi] using length_le_length_lift_of_mem_vars φ hi
              have hlen2 : (FreeSemigroup.lift φ p).length ≤ w.length :=
                hwrap_eq ▸ length_le_length_wrapList l (FreeSemigroup.lift φ p) r
              have hlong : longWord.length = w.length + 1 := by simp [longWord]
              omega
            have hφp_vars : ∀ i ∈ p.vars,
                ∃ hi : φ i ∈ wordSubwords W, v i = FlatWordSemiring.word (φ i) hi := by
              intro i hi
              have hne := hno_zero i hi
              cases hvi : v i with
              | zero => exact (hne hvi).elim
              | word x hx =>
                have hφi : φ i = x := by simp [φ, hvi]
                exact ⟨hφi ▸ hx, FlatWordSemiring.word_inj.mpr hφi.symm⟩
            have hφp_u : FreeSemigroup.lift φ p = u :=
              wrapList_inj (hwrap_eq.trans hlr.symm)
            exact (lift_flat_eq_word_iff v p u hu).mpr ⟨φ, hφp_vars, hφp_u⟩
          rw [AddIdempSemiring.realize_eq_finsetSum_wordSupport]
          have hsum_eq :
              AddIdempSemiring.finsetSum P.wordSupport P.wordSupport_nonempty
                (FreeSemigroup.lift v) =
              AddIdempSemiring.finsetSum P.wordSupport P.wordSupport_nonempty
                (fun _ ↦ FlatWordSemiring.word u hu) :=
            AddIdempSemiring.finsetSum_congr _ _ rfl hallP
          rw [hsum_eq]
          obtain ⟨p₀, hp₀⟩ := P.wordSupport_nonempty
          exact AddIdempSemiring.natLE_antisymm
            ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun _ _ ↦
              AddIdempSemiring.natLE_refl _)
            (AddIdempSemiring.natLE_finsetSum P.wordSupport_nonempty
              (fun _ ↦ FlatWordSemiring.word u hu) hp₀)
      by_cases h20 : e.2.2.realize v = 0
      · have h10 : e.2.1.realize v ≠ 0 := fun h10 ↦ hboth0 ⟨h10, h20⟩
        exact (hside e.2.2 e.2.1 he.symm h10).symm
      · exact hside e.2.1 e.2.2 he h20
  · let F : Finset α := u.vars ∪ w.vars
    have hF_nonempty : F.Nonempty := w.vars_nonempty.mono Finset.subset_union_right
    let β : F ≃ Fin F.card := F.equivFin
    let i₀ : Fin F.card := ⟨0, Finset.card_pos.mpr hF_nonempty⟩
    let g : α → Fin F.card := fun a ↦ if ha : a ∈ F then β ⟨a, ha⟩ else i₀
    let gInv : Fin F.card → α := fun i ↦ (β.symm i).1
    have hgInv_g : ∀ a ∈ F, gInv (g a) = a := by
      intro a ha
      simp [g, gInv, ha]
    let u' : FreeSemigroup (Fin F.card) := u.map g
    let w' : FreeSemigroup (Fin F.card) := w.map g
    have hSe : SatisfiesEquation S (AddIdempSemiring.addTerm u'.toTerm w'.toTerm) w'.toTerm := by
      intro v'
      have hmap_realize : ∀ z : FreeSemigroup α,
          (z.map g).toTerm.realize v' = z.toTerm.realize (v' ∘ g) := fun z ↦ by
        rw [FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm, lift_comp_map]
      simpa [u', w', hmap_realize] using hle (v' ∘ g)
    have hWe : SatisfiesEquation (FlatWordSemiring W)
        (AddIdempSemiring.addTerm u'.toTerm w'.toTerm) w'.toTerm :=
      hvar ⟨F.card, AddIdempSemiring.addTerm u'.toTerm w'.toTerm, w'.toTerm⟩ hSe
    let val : Fin F.card → FlatWordSemiring W := fun i ↦
      if hi : FreeSemigroup.of (gInv i) ∈ wordSubwords W then
        FlatWordSemiring.word (FreeSemigroup.of (gInv i)) hi
      else 0
    have hw_val : w'.toTerm.realize val = FlatWordSemiring.word w hwW := by
      rw [FreeSemigroup.realize_toTerm]
      refine (lift_flat_eq_word_iff val w' w hwW).mpr ⟨fun i ↦ FreeSemigroup.of (gInv i), ?_, ?_⟩
      · intro i hi
        have hi' : i ∈ (w.map g).toList := FreeSemigroup.mem_vars.mp hi
        rw [toList_map_freeSemigroup, List.mem_map] at hi'
        have hsub : (FreeSemigroup.of (gInv i)).IsSubword w :=
          isSubword_of_mem_toList (by
            obtain ⟨a, ha_mem, hga⟩ := hi'
            have haF : a ∈ w.vars := FreeSemigroup.mem_vars.mpr ha_mem
            rw [← hga, hgInv_g a (Finset.mem_union_right _ haF)]
            exact ha_mem)
        have hmem : FreeSemigroup.of (gInv i) ∈ wordSubwords W := ⟨w, rfl, hsub⟩
        refine ⟨hmem, ?_⟩
        dsimp only [val]
        split_ifs
        rfl
      · rw [lift_comp_map]
        have heq : FreeSemigroup.lift (fun a ↦ FreeSemigroup.of (gInv (g a))) w =
            FreeSemigroup.lift FreeSemigroup.of w :=
          lift_eq_of_eqOn_vars fun a ha ↦ by
            rw [hgInv_g a (Finset.mem_union_right _ ha)]
        exact heq.trans (lift_id_word w)
    have hWe_val := hWe val
    rw [AddIdempSemiring.realize_addTerm, hw_val] at hWe_val
    have hu_val : u'.toTerm.realize val = FlatWordSemiring.word w hwW :=
      (flat_add_eq_self_iff (FlatWordSemiring.word_ne_zero w hwW)).mp hWe_val
    rw [FreeSemigroup.realize_toTerm] at hu_val
    obtain ⟨φ, hφ, hφu⟩ := (lift_flat_eq_word_iff val u' w hwW).mp hu_val
    have hφ_eq : ∀ i ∈ u'.vars, φ i = FreeSemigroup.of (gInv i) := by
      intro i hi
      obtain ⟨_, hvi⟩ := hφ i hi
      by_cases hmem : FreeSemigroup.of (gInv i) ∈ wordSubwords W
      · have hvi' : val i = FlatWordSemiring.word (FreeSemigroup.of (gInv i)) hmem := by
          dsimp only [val]
          split_ifs
          rfl
        exact FlatWordSemiring.word_inj.mp (hvi.symm.trans hvi')
      · exfalso
        have hval0 : val i = 0 := by
          dsimp only [val]
          split_ifs
          rfl
        exact FlatWordSemiring.word_ne_zero _ _ (hvi.symm.trans hval0)
    have hu_eq : FreeSemigroup.lift φ u' = u := by
      rw [lift_eq_of_eqOn_vars hφ_eq, lift_comp_map]
      have heq : FreeSemigroup.lift (fun a ↦ FreeSemigroup.of (gInv (g a))) u =
          FreeSemigroup.lift FreeSemigroup.of u :=
        lift_eq_of_eqOn_vars fun a ha ↦ by
          rw [hgInv_g a (Finset.mem_union_left _ ha)]
      exact heq.trans (lift_id_word u)
    exact hu_eq.symm.trans hφu

/-- **Lemma 2.1 (`\cite[Lemma 5.6]{rjzl}`)**: a word `w` is an isoterm for an
ai-semiring `S` iff the flat word semiring `S(w)` belongs to `V(S)`. -/
theorem isIsoterm_iff_flatWordSemiring_mem_variety (S : Type) [AddIdempSemiring S]
    {α : Type} [DecidableEq α] (w : FreeSemigroup α) :
    IsIsoterm S w ↔
      AddIdempSemiring.bundled.{0} (FlatWordSemiring ({w} : Set (FreeSemigroup α))) ∈
        AddIdempSemiring.variety S := by
  rw [isIsoterm_iff_ulift_flatWordSemiring_mem_variety.{0} S w,
    AddIdempSemiring.mem_variety_iff, AddIdempSemiring.mem_variety_iff]
  refine forall_congr' fun e ↦ imp_congr_right fun _ ↦ ?_
  exact satisfiesEquation_bundled_ulift_addIdemp_iff.{0}

end IsotermCharacterization

/-! ### Semigroup Isoterm Characterization (`\cite[Lemma 3.3.32]{combinatorial-algebra}`) -/

section SemigroupIsotermCharacterization

private def semigroupTermToWord {β : Type*} : semigroupLang.Term β → FreeSemigroup β
  | .var a => FreeSemigroup.of a
  | .func .mul ts => semigroupTermToWord (ts 0) * semigroupTermToWord (ts 1)

private lemma realize_semigroupTerm_eq_lift {T β : Type*} [Semigroup T]
    [semigroupLang.Structure T] [CompatibleSemigroup T]
    (t : semigroupLang.Term β) (v : β → T) :
    t.realize v = FreeSemigroup.lift v (semigroupTermToWord t) := by
  induction t with
  | var a => simp [semigroupTermToWord]
  | func g ts ih =>
    cases g
    change Structure.funMap semigroupMulFunc (fun i ↦ (ts i).realize v) =
      FreeSemigroup.lift v (semigroupTermToWord (ts 0) * semigroupTermToWord (ts 1))
    rw [CompatibleSemigroup.funMap_mul, map_mul, ih 0, ih 1]

private lemma satisfiesEquation_semigroupLang_iff {T β : Type*} [Semigroup T]
    [semigroupLang.Structure T] [CompatibleSemigroup T]
    (t₁ t₂ : semigroupLang.Term β) :
    SatisfiesEquation T t₁ t₂ ↔
      SatisfiesEquation T
        (semigroupWordTerm (semigroupTermToWord t₁))
        (semigroupWordTerm (semigroupTermToWord t₂)) := by
  rw [satisfiesEquation_iff, satisfiesEquation_iff]
  exact forall_congr' fun v ↦ by
    rw [realize_semigroupTerm_eq_lift, realize_semigroupTerm_eq_lift,
      realize_semigroupWordTerm, realize_semigroupWordTerm]

private lemma mem_semigroupVariety_iff {S : Type u} [Semigroup S]
    {A : Bundled.{u} semigroupLang.Structure} :
    A ∈ semigroupVariety S ↔
      ∀ e : semigroupLang.FinEquation,
        SatisfiesEquation S e.2.1 e.2.2 → SatisfiesEquation A e.2.1 e.2.2 := by
  rw [semigroupVariety_def, ← modelsFinEquations_finEquationalTheory_eq_classHSP.{0, 0, u},
    mem_modelsFinEquations_iff]
  refine ⟨fun h e he ↦ h e (mem_finEquationalTheory_iff.mpr fun B hB ↦ ?_),
    fun h e he ↦ h e (mem_finEquationalTheory_iff.mp he (bundledSemigroup S) (Set.mem_singleton _))⟩
  rw [Set.mem_singleton_iff.mp hB]
  exact he

private lemma satisfiesEquation_bundled_ulift_semigroup_iff {T : Type} [Semigroup T] {β : Type*}
    {t₁ t₂ : semigroupLang.Term β} :
    SatisfiesEquation (bundledSemigroup.{u} (ULift.{u} T)) t₁ t₂ ↔
      SatisfiesEquation T t₁ t₂ := by
  let e : @Language.Equiv semigroupLang T (ULift.{u} T)
      (toSemigroupStructure T) (toSemigroupStructure (ULift.{u} T)) :=
    @Language.Equiv.mk semigroupLang T (ULift.{u} T)
      (toSemigroupStructure T) (toSemigroupStructure (ULift.{u} T))
      (Equiv.ulift (α := T)).symm
      (fun {_} g _ ↦ by cases g; rfl)
      (fun {_} r _ ↦ Empty.elim r)
  exact (@Equiv.satisfiesEquation_iff semigroupLang T (ULift.{u} T)
    (toSemigroupStructure T) (toSemigroupStructure (ULift.{u} T)) e β t₁ t₂).symm

private lemma lift_wrapList_eq_of_lift_eq {α S : Type*} [Semigroup S] (σ : α → S)
    (l : List α) {x y : FreeSemigroup α} (r : List α)
    (hxy : FreeSemigroup.lift σ x = FreeSemigroup.lift σ y) :
    FreeSemigroup.lift σ (FreeSemigroup.wrapList l x r) =
      FreeSemigroup.lift σ (FreeSemigroup.wrapList l y r) := by
  have hpre : FreeSemigroup.lift σ (FreeSemigroup.prependList l x) =
      FreeSemigroup.lift σ (FreeSemigroup.prependList l y) := by
    cases l with
    | nil => exact hxy
    | cons a t =>
      have hmul : FreeSemigroup.prependList (a :: t) x =
          FreeSemigroup.ofList (a :: t) (List.cons_ne_nil a t) * x :=
        FreeSemigroup.toList_injective (by simp [FreeSemigroup.toList_prependList])
      have hmul' : FreeSemigroup.prependList (a :: t) y =
          FreeSemigroup.ofList (a :: t) (List.cons_ne_nil a t) * y :=
        FreeSemigroup.toList_injective (by simp [FreeSemigroup.toList_prependList])
      rw [hmul, hmul', map_mul, map_mul, hxy]
  cases r with
  | nil =>
    have happ : ∀ z : FreeSemigroup α, FreeSemigroup.appendList z [] = z :=
      fun z ↦ FreeSemigroup.toList_injective (by simp)
    rw [FreeSemigroup.wrapList_def, FreeSemigroup.wrapList_def, happ, happ]
    exact hpre
  | cons b s =>
    have hmul : FreeSemigroup.wrapList l x (b :: s) =
        FreeSemigroup.prependList l x *
          FreeSemigroup.ofList (b :: s) (List.cons_ne_nil b s) :=
      FreeSemigroup.toList_injective
        (by simp [FreeSemigroup.toList_wrapList, List.append_assoc])
    have hmul' : FreeSemigroup.wrapList l y (b :: s) =
        FreeSemigroup.prependList l y *
          FreeSemigroup.ofList (b :: s) (List.cons_ne_nil b s) :=
      FreeSemigroup.toList_injective
        (by simp [FreeSemigroup.toList_wrapList, List.append_assoc])
    rw [hmul, hmul', map_mul, map_mul, hpre]

/-- **Semigroup isoterm characterization (`\cite[Lemma 3.3.32]{combinatorial-algebra}`,
universe-polymorphic form)**: a word `w` is an isoterm for a semigroup `S : Type u` iff
`ULift.{u} (FlatWordSemiring {w})` lies in `semigroupVariety S`. -/
theorem semigroupIsIsoterm_iff_ulift_flatWordSemiring_mem_variety (S : Type u) [Semigroup S]
    {α : Type} (w : FreeSemigroup α) :
    SemigroupIsIsoterm S w ↔
      bundledSemigroup.{u} (ULift.{u} (FlatWordSemiring ({w} : Set (FreeSemigroup α)))) ∈
        semigroupVariety S := by
  classical
  let W : Set (FreeSemigroup α) := {w}
  have hwW : w ∈ wordSubwords W := subset_wordSubwords W (Set.mem_singleton w)
  rw [mem_semigroupVariety_iff]
  simp only [satisfiesEquation_bundled_ulift_semigroup_iff.{u}]
  refine ⟨fun hiso e he v ↦ ?_, fun hvar q hq ↦ ?_⟩
  · rw [satisfiesEquation_semigroupLang_iff] at he
    rw [realize_semigroupTerm_eq_lift, realize_semigroupTerm_eq_lift]
    let p : FreeSemigroup (Fin e.1) := semigroupTermToWord e.2.1
    let q : FreeSemigroup (Fin e.1) := semigroupTermToWord e.2.2
    simp only [satisfiesEquation_iff, realize_semigroupWordTerm] at he
    by_cases hboth0 : FreeSemigroup.lift v p = 0 ∧ FreeSemigroup.lift v q = 0
    · exact hboth0.1.trans hboth0.2.symm
    · have hside : ∀ (p₁ q₁ : FreeSemigroup (Fin e.1)),
          (∀ u : Fin e.1 → S, FreeSemigroup.lift u p₁ = FreeSemigroup.lift u q₁) →
            FreeSemigroup.lift v q₁ ≠ 0 →
              FreeSemigroup.lift v p₁ = FreeSemigroup.lift v q₁ := by
        intro p₁ q₁ hpq hq₁0
        cases hqv : FreeSemigroup.lift v q₁ with
        | zero => exact (hq₁0 hqv).elim
        | word u hu =>
          obtain ⟨φ₀, hφ₀, hφ₀q₁⟩ := (lift_flat_eq_word_iff v q₁ u hu).mp hqv
          have hu_sub : u.IsSubword w := by
            rcases hu with ⟨w', hw', huw'⟩
            rwa [Set.mem_singleton_iff.mp hw'] at huw'
          obtain ⟨l, r, hlr⟩ := exists_wrapList_of_isSubword hu_sub
          let longWord : FreeSemigroup α :=
            FreeSemigroup.ofList (List.replicate (w.length + 1) w.head) (by simp)
          let φ : Fin e.1 → FreeSemigroup α := fun i ↦
            match v i with
            | .zero => longWord
            | .word x _ => x
          have hφq₁ : FreeSemigroup.lift φ q₁ = u := by
            rw [← hφ₀q₁]
            refine lift_eq_of_eqOn_vars fun i hi ↦ ?_
            obtain ⟨_, hvi⟩ := hφ₀ i hi
            simp [φ, hvi]
          let p' : FreeSemigroup α := FreeSemigroup.wrapList l (FreeSemigroup.lift φ p₁) r
          have hSp' : SatisfiesEquation S (semigroupWordTerm w) (semigroupWordTerm p') := by
            intro σ
            simp only [realize_semigroupWordTerm]
            have h1 := hpq (fun i ↦ FreeSemigroup.lift σ (φ i))
            rw [← lift_comp_lift, ← lift_comp_lift, hφq₁] at h1
            rw [← hlr]
            exact lift_wrapList_eq_of_lift_eq σ l r h1.symm
          have hp'_eq : p' = w := hiso p' hSp'
          have hno_zero : ∀ i ∈ p₁.vars, v i ≠ 0 := by
            intro i hi hvi0
            have hlen1 : longWord.length ≤ (FreeSemigroup.lift φ p₁).length := by
              have hφi : φ i = longWord := by simp [φ, hvi0]
              simpa [hφi] using length_le_length_lift_of_mem_vars φ hi
            have hlen2 : (FreeSemigroup.lift φ p₁).length ≤ w.length :=
              hp'_eq ▸ length_le_length_wrapList l (FreeSemigroup.lift φ p₁) r
            have hlong : longWord.length = w.length + 1 := by simp [longWord]
            omega
          have hφp₁_vars : ∀ i ∈ p₁.vars,
              ∃ hi : φ i ∈ wordSubwords W, v i = FlatWordSemiring.word (φ i) hi := by
            intro i hi
            have hne := hno_zero i hi
            cases hvi : v i with
            | zero => exact (hne hvi).elim
            | word x hx =>
              have hφi : φ i = x := by simp [φ, hvi]
              exact ⟨hφi ▸ hx, FlatWordSemiring.word_inj.mpr hφi.symm⟩
          have hφp₁_u : FreeSemigroup.lift φ p₁ = u := wrapList_inj (hp'_eq.trans hlr.symm)
          exact (lift_flat_eq_word_iff v p₁ u hu).mpr ⟨φ, hφp₁_vars, hφp₁_u⟩
      by_cases hq0 : FreeSemigroup.lift v q = 0
      · have hp0 : FreeSemigroup.lift v p ≠ 0 := fun hp0 ↦ hboth0 ⟨hp0, hq0⟩
        exact (hside q p (fun u ↦ (he u).symm) hp0).symm
      · exact hside p q he hq0
  · let F : Finset α := q.vars ∪ w.vars
    have hF_nonempty : F.Nonempty := w.vars_nonempty.mono Finset.subset_union_right
    let β : F ≃ Fin F.card := F.equivFin
    let i₀ : Fin F.card := ⟨0, Finset.card_pos.mpr hF_nonempty⟩
    let g : α → Fin F.card := fun a ↦ if ha : a ∈ F then β ⟨a, ha⟩ else i₀
    let gInv : Fin F.card → α := fun i ↦ (β.symm i).1
    have hgInv_g : ∀ a ∈ F, gInv (g a) = a := by
      intro a ha
      simp [g, gInv, ha]
    let q' : FreeSemigroup (Fin F.card) := q.map g
    let w' : FreeSemigroup (Fin F.card) := w.map g
    have hSe : SatisfiesEquation S (semigroupWordTerm w') (semigroupWordTerm q') := by
      intro v'
      simp only [realize_semigroupWordTerm, w', q', lift_comp_map]
      simpa [realize_semigroupWordTerm] using hq (v' ∘ g)
    have hWe : SatisfiesEquation (FlatWordSemiring W)
        (semigroupWordTerm w') (semigroupWordTerm q') :=
      hvar ⟨F.card, semigroupWordTerm w', semigroupWordTerm q'⟩ hSe
    let val : Fin F.card → FlatWordSemiring W := fun i ↦
      if hi : FreeSemigroup.of (gInv i) ∈ wordSubwords W then
        FlatWordSemiring.word (FreeSemigroup.of (gInv i)) hi
      else 0
    have hw_val : (semigroupWordTerm w').realize val = FlatWordSemiring.word w hwW := by
      rw [realize_semigroupWordTerm]
      refine (lift_flat_eq_word_iff val w' w hwW).mpr ⟨fun i ↦ FreeSemigroup.of (gInv i), ?_, ?_⟩
      · intro i hi
        have hi' : i ∈ (w.map g).toList := FreeSemigroup.mem_vars.mp hi
        rw [toList_map_freeSemigroup, List.mem_map] at hi'
        have hsub : (FreeSemigroup.of (gInv i)).IsSubword w :=
          isSubword_of_mem_toList (by
            obtain ⟨a, ha_mem, hga⟩ := hi'
            have haF : a ∈ w.vars := FreeSemigroup.mem_vars.mpr ha_mem
            rw [← hga, hgInv_g a (Finset.mem_union_right _ haF)]
            exact ha_mem)
        have hmem : FreeSemigroup.of (gInv i) ∈ wordSubwords W := ⟨w, rfl, hsub⟩
        refine ⟨hmem, ?_⟩
        dsimp only [val]
        split_ifs
        rfl
      · rw [lift_comp_map]
        have heq : FreeSemigroup.lift (fun a ↦ FreeSemigroup.of (gInv (g a))) w =
            FreeSemigroup.lift FreeSemigroup.of w :=
          lift_eq_of_eqOn_vars fun a ha ↦ by
            rw [hgInv_g a (Finset.mem_union_right _ ha)]
        exact heq.trans (lift_id_word w)
    have hq_val : (semigroupWordTerm q').realize val = FlatWordSemiring.word w hwW :=
      (hWe val).symm.trans hw_val
    rw [realize_semigroupWordTerm] at hq_val
    obtain ⟨φ, hφ, hφq⟩ := (lift_flat_eq_word_iff val q' w hwW).mp hq_val
    have hφ_eq : ∀ i ∈ q'.vars, φ i = FreeSemigroup.of (gInv i) := by
      intro i hi
      obtain ⟨_, hvi⟩ := hφ i hi
      by_cases hmem : FreeSemigroup.of (gInv i) ∈ wordSubwords W
      · have hvi' : val i = FlatWordSemiring.word (FreeSemigroup.of (gInv i)) hmem := by
          dsimp only [val]
          split_ifs
          rfl
        exact FlatWordSemiring.word_inj.mp (hvi.symm.trans hvi')
      · exfalso
        have hval0 : val i = 0 := by
          dsimp only [val]
          split_ifs
          rfl
        exact FlatWordSemiring.word_ne_zero _ _ (hvi.symm.trans hval0)
    have hq_eq : FreeSemigroup.lift φ q' = q := by
      rw [lift_eq_of_eqOn_vars hφ_eq, lift_comp_map]
      have heq : FreeSemigroup.lift (fun a ↦ FreeSemigroup.of (gInv (g a))) q =
          FreeSemigroup.lift FreeSemigroup.of q :=
        lift_eq_of_eqOn_vars fun a ha ↦ by
          rw [hgInv_g a (Finset.mem_union_left _ ha)]
      exact heq.trans (lift_id_word q)
    exact hq_eq.symm.trans hφq

/-- **Semigroup isoterm characterization (`\cite[Lemma 3.3.32]{combinatorial-algebra}`)**: a word
`w` is an isoterm for a semigroup `S` iff `S(w)` belongs to `V_s(S)`. -/
theorem semigroupIsIsoterm_iff_flatWordSemiring_mem_variety (S : Type) [Semigroup S]
    {α : Type} (w : FreeSemigroup α) :
    SemigroupIsIsoterm S w ↔
      bundledSemigroup.{0} (FlatWordSemiring ({w} : Set (FreeSemigroup α))) ∈
        semigroupVariety S := by
  rw [semigroupIsIsoterm_iff_ulift_flatWordSemiring_mem_variety.{0} S w,
    mem_semigroupVariety_iff, mem_semigroupVariety_iff]
  refine forall_congr' fun e ↦ imp_congr_right fun _ ↦ ?_
  exact satisfiesEquation_bundled_ulift_semigroup_iff.{0}

/-- Every ai-semiring isoterm is also a semigroup isoterm for the multiplicative reduct. -/
theorem SemigroupIsIsoterm.of_isIsoterm {S : Type*} [AddIdempSemiring S]
    {α : Type*} [DecidableEq α] {w : FreeSemigroup α} (hw : IsIsoterm S w) :
    SemigroupIsIsoterm S w := by
  intro q hq
  have hS : SatisfiesEquation S w.toTerm q.toTerm := by
    intro v
    rw [FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm]
    simpa [realize_semigroupWordTerm] using hq v
  have hws := hw q.toTerm hS
  rw [Term.wordSupport_toTerm] at hws
  exact Finset.singleton_inj.mp hws

end SemigroupIsotermCharacterization

/-! ### Proposition 2.2: `u`-Free Words and `u ≈ 0` in `S(v)` -/

section WordFreeness

/-- **Proposition 2.2 (single-word form)**: `v` is `u`-free iff the flat word
semiring `S(v)` satisfies the constant-free zero identity `u ≈ 0` (`SatisfiesAiZero`). -/
theorem isWordFree_iff_satisfiesAiZero {α : Type*} (u v : FreeSemigroup α) :
    IsWordFree u v ↔
      SatisfiesAiZero (FlatWordSemiring ({v} : Set (FreeSemigroup α))) u := by
  classical
  let W : Set (FreeSemigroup α) := {v}
  let SV := FlatWordSemiring W
  have hvW : v ∈ wordSubwords W := subset_wordSubwords W (Set.mem_singleton v)
  rw [isWordFree_iff]
  refine ⟨fun hfree ↦ ?_, fun hz φ hsub ↦ ?_⟩
  · have hzero : ∀ val : Option α → SV, (u.map Option.some).toTerm.realize val = 0 := by
      intro val
      rw [FreeSemigroup.realize_toTerm, lift_comp_map]
      by_cases hex0 : ∃ a ∈ u.vars, val (Option.some a) = 0
      · exact lift_flat_eq_zero_of_exists_zero (val ∘ Option.some) u hex0
      · push Not at hex0
        let φ : α → FreeSemigroup α := fun a ↦
          match val (Option.some a) with
          | .zero => v
          | .word x _ => x
        have hφ : ∀ a ∈ u.vars,
            ∃ ha : φ a ∈ wordSubwords W, val (Option.some a) = FlatWordSemiring.word (φ a) ha := by
          intro a ha
          have hne := hex0 a ha
          cases hva : val (Option.some a) with
          | zero => exact (hne hva).elim
          | word x hx =>
            have hφa : φ a = x := by simp [φ, hva]
            exact ⟨hφa ▸ hx, FlatWordSemiring.word_inj.mpr hφa.symm⟩
        by_contra hnz
        cases hres : FreeSemigroup.lift (val ∘ Option.some) u with
        | zero => exact hnz hres
        | word w hw =>
          obtain ⟨ψ, hψ, hψu⟩ := (lift_flat_eq_word_iff (val ∘ Option.some) u w hw).mp hres
          rcases hw with ⟨v', hv', hwv'⟩
          rw [Set.mem_singleton_iff.mp hv', ← hψu] at hwv'
          exact hfree ψ hwv'
    refine ⟨fun val ↦ ?_, fun val ↦ ?_, fun val ↦ ?_⟩
    · rw [AddIdempSemiring.realize_mulTerm, hzero val, zero_mul]
    · rw [AddIdempSemiring.realize_mulTerm, hzero val, mul_zero]
    · rw [AddIdempSemiring.realize_addTerm, hzero val, Term.realize_var]
      by_cases hnone : val none = 0
      · rw [hnone, AddIdempSemiring.add_self]
      · exact FlatWordSemiring.add_eq_of_ne (Ne.symm hnone)
  · obtain ⟨hR, _, hA⟩ := hz
    let val : Option α → SV := fun o ↦
      match o with
      | none => FlatWordSemiring.word v hvW
      | some a =>
        if ha : φ a ∈ wordSubwords W then FlatWordSemiring.word (φ a) ha else 0
    have hφuW : FreeSemigroup.lift φ u ∈ wordSubwords W := ⟨v, rfl, hsub⟩
    have hu_val : (u.map Option.some).toTerm.realize val =
        FlatWordSemiring.word (FreeSemigroup.lift φ u) hφuW := by
      rw [FreeSemigroup.realize_toTerm, lift_comp_map]
      refine (lift_flat_eq_word_iff (val ∘ Option.some) u _ hφuW).mpr ⟨φ, fun a ha ↦ ?_, rfl⟩
      have hmem : φ a ∈ wordSubwords W :=
        ⟨v, rfl, (lift_isSubword_of_mem_vars φ ha).trans hsub⟩
      refine ⟨hmem, ?_⟩
      dsimp only [Function.comp_apply, val]
      split_ifs
      rfl
    have hA_val : FlatWordSemiring.word v hvW +
        FlatWordSemiring.word (FreeSemigroup.lift φ u) hφuW =
        FlatWordSemiring.word (FreeSemigroup.lift φ u) hφuW := by
      have h1 := hA val
      rw [AddIdempSemiring.realize_addTerm, Term.realize_var, hu_val, add_comm] at h1
      exact h1
    have hφu_eq_v : FreeSemigroup.lift φ u = v :=
      FlatWordSemiring.word_inj.mp
        ((flat_add_eq_self_iff (FlatWordSemiring.word_ne_zero _ hφuW)).mp hA_val).symm
    have hR_val := hR val
    rw [AddIdempSemiring.realize_mulTerm, Term.realize_var, hu_val] at hR_val
    dsimp only [val] at hR_val
    have hv_eq :
        FlatWordSemiring.word (FreeSemigroup.lift φ u) hφuW = FlatWordSemiring.word v hvW :=
      FlatWordSemiring.word_inj.mpr hφu_eq_v
    rw [hv_eq] at hR_val
    have hvv_not : v * v ∉ wordSubwords W := by
      rintro ⟨v', hv', hvv⟩
      rw [Set.mem_singleton_iff.mp hv'] at hvv
      rcases hvv with ⟨l, r, hlr⟩
      have hlen := congrArg List.length hlr
      simp only [FreeSemigroup.toList_mul, List.length_append,
        FreeSemigroup.length_toList] at hlen
      have hvlen : 1 ≤ v.length := by
        rw [← FreeSemigroup.length_toList]
        exact List.length_pos_of_ne_nil (FreeSemigroup.toList_ne_nil v)
      omega
    rw [FlatWordSemiring.mul_word_word_of_notMem hvW hvW hvv_not] at hR_val
    exact FlatWordSemiring.word_ne_zero v hvW hR_val.symm

/-- **Proposition 2.2**: for a pairwise free family of words `(w_i)_{i ∈ I}`,
`S(w_i)` satisfies `w_j ≈ 0` if and only if `i ≠ j`. -/
theorem pairwiseWordFree_satisfiesAiZero_iff {ι α : Type*} {w : ι → FreeSemigroup α}
    (hw : PairwiseWordFree w) (i j : ι) :
    SatisfiesAiZero (FlatWordSemiring ({w i} : Set (FreeSemigroup α))) (w j) ↔ i ≠ j := by
  rw [← isWordFree_iff_satisfiesAiZero, isWordFree_iff]
  refine ⟨fun hfree hij ↦ ?_, fun hij ↦ (isWordFree_iff.mp (hw i j hij))⟩
  subst hij
  exact hfree FreeSemigroup.of (by rw [lift_id_word]; exact FreeSemigroup.IsSubword.refl _)

end WordFreeness

end Papers.arxiv_2601_07116
