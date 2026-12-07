module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Nikandish,
   "Annihilating-Ideal Graphs and Orthogonality Graphs over F_2", arXiv:2609.22769 (v2),
   https://arxiv.org/abs/2609.22769. Original paper copyright (c) 2026 R. Nikandish,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Orthogonality Graphs over $\mathbb{F}_2$

This module formalizes the subspace and vector orthogonality graphs over $\mathbb{F}_2$ associated
with the standard Euclidean dot-product bilinear form on $\mathbb{F}_2^n$, their Gaussian binomial
vertex enumerations, totally isotropic and coordinate-line clique lower bounds, general
orthogonality and radical-quotient clique upper bounds, and the exact evaluation
$\omega(\mathcal{O}_4^*) = 4$ (all declarations in `namespace Papers.arxiv_2609_22769`, proved
under standard Lean axioms).

## Main declarations

- `subspaceOrthogGraph`, `nonzeroSubspaceOrthogGraph`, `vectorOrthogGraph`: the full subspace
  orthogonality graph $\mathcal{O}_n$, its nonzero-subspace induced subgraph
  $\mathcal{O}_n^* = \mathcal{O}_n - \{0\}$, and the nonzero vector orthogonality graph $\Gamma_n$
  over $\mathbb{F}_2^n$.
- `isUniversal_bot_subspaceOrthogGraph`, `nonzeroSubspaceOrthogGraphIsoInduce`,
  `vectorOrthogGraphEmbedding`, `chromaticNumber_vectorOrthogGraph_le`: universal zero-subspace
  vertex, induced subgraph isomorphism, line-graph embedding
  $\Gamma_n \hookrightarrow \mathcal{O}_n^*$, and chromatic monotonicity
  $\chi(\Gamma_n) \le \chi(\mathcal{O}_n^*)$.
- `natCard_submodule_f2`, `natCard_nonzero_submodule_f2`, `natCard_nonzero_le_f2`: Gaussian
  $2$-binomial enumerations of subspaces and nonzero subspaces of $\mathbb{F}_2^n$ and of a given
  subspace $A \le \mathbb{F}_2^n$.
- `exists_dotProduct_self_eq_one`, `isClique_nonzero_le_of_isSelfOrthogonal`,
  `pairedIsotropicSubspace`, `isSelfOrthogonal_pairedIsotropicSubspace`,
  `finrank_pairedIsotropicSubspace`, `max_le_cliqueNum_nonzeroSubspaceOrthogGraph`:
  non-alternating character of the dot product over $\mathbb{F}_2$, cliques from totally isotropic
  subspaces, the explicit $\lfloor n/2 \rfloor$-dimensional paired isotropic subspace, and the
  lower bound $\max\bigl(n, \sum_{k=1}^{\lfloor n/2 \rfloor} \binom{\lfloor n/2 \rfloor}{k}_2\bigr)
  \le \omega(\mathcal{O}_n^*)$.
- `mem_clique_erase_le_euclideanDual`,
  `card_le_one_add_sum_qBinom_of_isClique_nonzeroSubspaceOrthogGraph`,
  `exists_le_half_and_card_le_of_isClique_nonzeroSubspaceOrthogGraph`: dual-subspace containment,
  single-vertex dimension clique bound, and general radical-quotient clique bound in
  $\mathcal{O}_n^*$.
- `card_le_four_of_pairwise_dotProduct_eq_zero`, `ncard_le_four_of_pairwise_dotProduct_eq_zero`,
  `card_le_four_of_isClique_of_mem_finrank_two`,
  `isSelfOrthogonal_of_isClique_of_mem_finrank_two_of_card_eq_four`,
  `exists_isNClique_four_of_finrank_two_of_isSelfOrthogonal`,
  `cliqueNum_nonzeroSubspaceOrthogGraph_four`: pairwise orthogonal vector bound in
  $\mathbb{F}_2^4$, cliques containing a plane in $\mathcal{O}_4^*$ and equality characterization,
  and the exact clique number $\omega(\mathcal{O}_4^*) = 4$.

## Source correspondence

- `counter_example.tex` (`arXiv:2609.22769v2`):
  - Equation  (`lines 289–296`) and `N_n` (`lines 804–807`):
    `natCard_submodule_f2`, `natCard_nonzero_submodule_f2`, `natCard_nonzero_le_f2`.
  - Section 2 definition of $\mathcal{O}_n$ and $\mathcal{O}_n^*$ (`lines 300–316`) and universal
    zero-subspace remark (`lines 350–352`): `subspaceOrthogGraph`, `nonzeroSubspaceOrthogGraph`,
    `nonzeroSubspaceOrthogGraphIsoInduce`, `isUniversal_bot_subspaceOrthogGraph`.
  - Characteristic-2 remarks and Equation  (`lines 367–392`):
    `exists_dotProduct_self_eq_one`, `isClique_nonzero_le_of_isSelfOrthogonal`,
    `pairedIsotropicSubspace`, `isSelfOrthogonal_pairedIsotropicSubspace`,
    `finrank_pairedIsotropicSubspace`, `max_le_cliqueNum_nonzeroSubspaceOrthogGraph`.
  - Lemma  (`lines 426–475`):
    `card_le_four_of_pairwise_dotProduct_eq_zero`, `ncard_le_four_of_pairwise_dotProduct_eq_zero`.
  - Lemma  (`lines 478–550`):
    `card_le_four_of_isClique_of_mem_finrank_two`,
    `isSelfOrthogonal_of_isClique_of_mem_finrank_two_of_card_eq_four`,
    `exists_isNClique_four_of_finrank_two_of_isSelfOrthogonal`.
  - Proof of  (`lines 558–597`):
    `cliqueNum_nonzeroSubspaceOrthogGraph_four`.
  - Section 4 clique bound (`lines 890–921`) and general radical-quotient bound:
    `mem_clique_erase_le_euclideanDual`,
    `card_le_one_add_sum_qBinom_of_isClique_nonzeroSubspaceOrthogGraph`,
    `exists_le_half_and_card_le_of_isClique_nonzeroSubspaceOrthogGraph`.
  - Section 4 vector orthogonality graph $\Gamma_n$ (`lines 956–966`):
    `vectorOrthogGraph`, `vectorOrthogGraphEmbedding`, `chromaticNumber_vectorOrthogGraph_le`.
-/

public section

namespace Papers.arxiv_2609_22769

open SimpleGraph

/-! ### 1. Orthogonality graphs $\mathcal{O}_n$, $\mathcal{O}_n^*$, and $\Gamma_n$ -/

section OrthogonalityGraphs

private lemma zmod_two_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · contradiction
  · rfl

private lemma mem_span_singleton_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v x : V} : x ∈ (ZMod 2 ∙ v) ↔ x = 0 ∨ x = v := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    fin_cases c
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (one_smul _ _)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

private lemma span_singleton_eq_span_singleton_zmod_two {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {u v : V} (hu : u ≠ 0) (h : (ZMod 2 ∙ u) = (ZMod 2 ∙ v)) : u = v := by
  have huv : u ∈ (ZMod 2 ∙ v) := h ▸ Submodule.mem_span_singleton_self u
  rcases mem_span_singleton_zmod_two.mp huv with rfl | rfl
  · exact absurd rfl hu
  · rfl

private lemma exists_unique_ne_zero_of_finrank_eq_one_f2 {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {W : Submodule (ZMod 2) V} (hW : Module.finrank (ZMod 2) W = 1) :
    ∃ v : V, v ≠ 0 ∧ W = (ZMod 2 ∙ v) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨v, hvW⟩, hv0, hspan⟩ := (finrank_eq_one_iff' (K := ZMod 2) (V := W)).mp hW
  have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  refine ⟨v, hv_ne, le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem v W).mpr hvW)⟩
  intro x hx
  obtain ⟨c, hc⟩ := hspan ⟨x, hx⟩
  exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩

/-- The full subspace orthogonality graph $\mathcal{O}_n$ on subspaces of $\mathbb{F}_2^n$, where
two distinct subspaces $U, W \le \mathbb{F}_2^n$ are adjacent when $U \le W^\perp$ with respect to
the standard dot product. -/
@[expose]
def subspaceOrthogGraph (n : ℕ) : SimpleGraph (Submodule (ZMod 2) (Fin n → ZMod 2)) where
  Adj U W := U ≠ W ∧ U ≤ W.euclideanDual
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Submodule.le_euclideanDual_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit characterization of `subspaceOrthogGraph`. -/
theorem subspaceOrthogGraph_def (n : ℕ) :
    subspaceOrthogGraph n =
      { Adj := fun U W ↦ U ≠ W ∧ U ≤ W.euclideanDual
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Submodule.le_euclideanDual_comm.mp h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem subspaceOrthogGraph_adj {n : ℕ} {U W : Submodule (ZMod 2) (Fin n → ZMod 2)} :
    (subspaceOrthogGraph n).Adj U W ↔ U ≠ W ∧ U ≤ W.euclideanDual := Iff.rfl

/-- Two subspaces $U, W \le \mathbb{F}_2^n$ are adjacent in $\mathcal{O}_n$ if and only if they are
distinct and every pair of vectors $u \in U$ and $w \in W$ has zero dot product. -/
theorem subspaceOrthogGraph_adj_iff_forall_dotProduct {n : ℕ}
    {U W : Submodule (ZMod 2) (Fin n → ZMod 2)} :
    (subspaceOrthogGraph n).Adj U W ↔ U ≠ W ∧ ∀ u ∈ U, ∀ w ∈ W, u ⬝ᵥ w = 0 := by
  rw [subspaceOrthogGraph_adj]
  refine and_congr_right' ⟨fun h u hu w hw ↦ ?_, fun h u hu ↦ ?_⟩
  · simpa only [dotProduct_comm] using Submodule.mem_euclideanDual.mp (h hu) w hw
  · rw [Submodule.mem_euclideanDual]
    intro w hw
    simpa only [dotProduct_comm] using h u hu w hw

/-- The zero subspace $\bot$ is a universal vertex of the full subspace orthogonality graph
$\mathcal{O}_n$. -/
theorem isUniversal_bot_subspaceOrthogGraph (n : ℕ) :
    (subspaceOrthogGraph n).IsUniversal ⊥ :=
  fun _ hW ↦ ⟨hW, bot_le⟩

/-- The reduced subspace orthogonality graph $\mathcal{O}_n^* = \mathcal{O}_n - \{0\}$ on nonzero
subspaces of $\mathbb{F}_2^n$, where two distinct nonzero subspaces $U, W$ are adjacent when
$U \le W^\perp$. -/
@[expose]
def nonzeroSubspaceOrthogGraph (n : ℕ) :
    SimpleGraph {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥} where
  Adj U W := U ≠ W ∧ U.1 ≤ W.1.euclideanDual
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Submodule.le_euclideanDual_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit characterization of `nonzeroSubspaceOrthogGraph`. -/
theorem nonzeroSubspaceOrthogGraph_def (n : ℕ) :
    nonzeroSubspaceOrthogGraph n =
      { Adj := fun U W ↦ U ≠ W ∧ U.1 ≤ W.1.euclideanDual
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Submodule.le_euclideanDual_comm.mp h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem nonzeroSubspaceOrthogGraph_adj {n : ℕ}
    {U W : {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥}} :
    (nonzeroSubspaceOrthogGraph n).Adj U W ↔ U ≠ W ∧ U.1 ≤ W.1.euclideanDual := Iff.rfl

/-- Graph isomorphism identifying $\mathcal{O}_n^*$ (`nonzeroSubspaceOrthogGraph n`) with the
subgraph of $\mathcal{O}_n$ (`subspaceOrthogGraph n`) induced on `{U | U ≠ ⊥}`. -/
@[expose]
def nonzeroSubspaceOrthogGraphIsoInduce (n : ℕ) :
    nonzeroSubspaceOrthogGraph n ≃g (subspaceOrthogGraph n).induce {U | U ≠ ⊥} where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro U W
    simp [Subtype.ext_iff]

@[simp, grind =]
theorem nonzeroSubspaceOrthogGraphIsoInduce_apply (n : ℕ)
    (U : {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥}) :
    nonzeroSubspaceOrthogGraphIsoInduce n U = U := rfl

@[simp, grind =]
theorem nonzeroSubspaceOrthogGraphIsoInduce_symm_apply (n : ℕ)
    (U : {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ∈ ({U | U ≠ ⊥} : Set _)}) :
    (nonzeroSubspaceOrthogGraphIsoInduce n).symm U = U := rfl

/-- The vector orthogonality graph $\Gamma_n$ on nonzero vectors of $\mathbb{F}_2^n$, where two
distinct nonzero vectors $u, v$ are adjacent when $u \cdot v = 0$. -/
@[expose]
def vectorOrthogGraph (n : ℕ) : SimpleGraph {v : Fin n → ZMod 2 // v ≠ 0} where
  Adj u v := u ≠ v ∧ u.1 ⬝ᵥ v.1 = 0
  symm := ⟨fun u v h ↦ ⟨h.1.symm, dotProduct_comm u.1 v.1 ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit characterization of `vectorOrthogGraph`. -/
theorem vectorOrthogGraph_def (n : ℕ) :
    vectorOrthogGraph n =
      { Adj := fun u v ↦ u ≠ v ∧ u.1 ⬝ᵥ v.1 = 0
        symm := ⟨fun u v h ↦ ⟨h.1.symm, dotProduct_comm u.1 v.1 ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem vectorOrthogGraph_adj {n : ℕ} {u v : {v : Fin n → ZMod 2 // v ≠ 0}} :
    (vectorOrthogGraph n).Adj u v ↔ u ≠ v ∧ u.1 ⬝ᵥ v.1 = 0 := Iff.rfl

/-- Induced graph embedding $\Gamma_n \hookrightarrow \mathcal{O}_n^*$ sending each nonzero vector
$v \in \mathbb{F}_2^n$ to the one-dimensional subspace $\mathbb{F}_2 \cdot v$ it spans. -/
@[expose]
def vectorOrthogGraphEmbedding (n : ℕ) :
    vectorOrthogGraph n ↪g nonzeroSubspaceOrthogGraph n where
  toFun v := ⟨ZMod 2 ∙ v.1, mt Submodule.span_singleton_eq_bot.mp v.2⟩
  inj' u v h := by
    apply Subtype.ext
    exact span_singleton_eq_span_singleton_zmod_two u.2 (congrArg Subtype.val h)
  map_rel_iff' := by
    intro u v
    change (⟨ZMod 2 ∙ u.1, _⟩ : {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥}) ≠
        ⟨ZMod 2 ∙ v.1, _⟩ ∧ (ZMod 2 ∙ u.1) ≤ (ZMod 2 ∙ v.1).euclideanDual ↔
      u ≠ v ∧ u.1 ⬝ᵥ v.1 = 0
    refine and_congr ?_ ?_
    · exact ⟨fun h huv ↦ h (by subst huv; rfl),
        fun h hspan ↦ h (Subtype.ext
          (span_singleton_eq_span_singleton_zmod_two u.2 (congrArg Subtype.val hspan)))⟩
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_euclideanDual_span]
      simp [dotProduct_comm]

@[simp, grind =]
theorem vectorOrthogGraphEmbedding_apply_coe (n : ℕ) (v : {v : Fin n → ZMod 2 // v ≠ 0}) :
    (vectorOrthogGraphEmbedding n v).1 = (ZMod 2 ∙ v.1) := rfl

/-- Because $\Gamma_n$ embeds as an induced subgraph of $\mathcal{O}_n^*$, its chromatic number is
at most that of $\mathcal{O}_n^*$: $\chi(\Gamma_n) \le \chi(\mathcal{O}_n^*)$. -/
theorem chromaticNumber_vectorOrthogGraph_le (n : ℕ) :
    (vectorOrthogGraph n).chromaticNumber ≤ (nonzeroSubspaceOrthogGraph n).chromaticNumber :=
  chromaticNumber_mono_of_hom (vectorOrthogGraphEmbedding n).toHom

end OrthogonalityGraphs

/-! ### 2. Gaussian binomial vertex counts -/

section SubspaceCounts

/-- The total number of subspaces of $\mathbb{F}_2^n$ equals the sum of the Gaussian $2$-binomial
coefficients $\sum_{k=0}^n \binom{n}{k}_2$. -/
theorem natCard_submodule_f2 (n : ℕ) :
    Nat.card (Submodule (ZMod 2) (Fin n → ZMod 2)) =
      ∑ k ∈ Finset.range (n + 1), qBinom 2 n k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  have hpart :
      (Finset.univ : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))) =
        (Finset.range (n + 1)).biUnion
          (fun k ↦ Finset.univ.filter
            (fun U : Submodule (ZMod 2) (Fin n → ZMod 2) ↦ Module.finrank (ZMod 2) U = k)) := by
    ext U
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and,
      true_iff]
    refine ⟨Module.finrank (ZMod 2) U, ?_, rfl⟩
    have hle : Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) :=
      Submodule.finrank_le U
    rw [Module.finrank_fin_fun] at hle
    omega
  have hdisj :
      (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
        (fun k ↦ Finset.univ.filter
          (fun U : Submodule (ZMod 2) (Fin n → ZMod 2) ↦ Module.finrank (ZMod 2) U = k)) := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun U h₁ h₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Submodule.card_finrank_eq (F := ZMod 2) (V := Fin n → ZMod 2) k, ZMod.card,
    Module.finrank_fin_fun]

/-- The number of nonzero subspaces of a subspace $A \le \mathbb{F}_2^n$ equals
$\sum_{j=1}^{\dim A} \binom{\dim A}{j}_2$. -/
theorem natCard_nonzero_le_f2 {n : ℕ} (A : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Nat.card {W : Submodule (ZMod 2) (Fin n → ZMod 2) // W ≠ ⊥ ∧ W ≤ A} =
      ∑ j ∈ Finset.Icc 1 (Module.finrank (ZMod 2) A),
        qBinom 2 (Module.finrank (ZMod 2) A) j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpart :
      Finset.univ.filter
          (fun W : Submodule (ZMod 2) (Fin n → ZMod 2) ↦ W ≠ ⊥ ∧ W ≤ A) =
        (Finset.Icc 1 (Module.finrank (ZMod 2) A)).biUnion
          (fun j ↦ Finset.univ.filter
            (fun W : Submodule (ZMod 2) (Fin n → ZMod 2) ↦
              W ≤ A ∧ Module.finrank (ZMod 2) W = j)) := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hne, hle⟩
      have hpos : 1 ≤ Module.finrank (ZMod 2) W :=
        Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hne)
      have hle' : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) A :=
        Submodule.finrank_mono hle
      exact ⟨Module.finrank (ZMod 2) W, ⟨hpos, hle'⟩, hle, rfl⟩
    · rintro ⟨j, ⟨hj1, _⟩, hle, rfl⟩
      exact ⟨mt Submodule.finrank_eq_zero.mpr (by omega), hle⟩
  have hdisj :
      (↑(Finset.Icc 1 (Module.finrank (ZMod 2) A)) : Set ℕ).PairwiseDisjoint
        (fun j ↦ Finset.univ.filter
          (fun W : Submodule (ZMod 2) (Fin n → ZMod 2) ↦
            W ≤ A ∧ Module.finrank (ZMod 2) W = j)) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun W h₁ h₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Submodule.card_le_and_finrank_eq A j, ZMod.card]

/-- The number of nonzero subspaces of $\mathbb{F}_2^n$ (the vertex count $N_n$ of
$\mathcal{O}_n^*$) equals $\sum_{k=1}^n \binom{n}{k}_2$. -/
theorem natCard_nonzero_submodule_f2 (n : ℕ) :
    Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥} =
      ∑ k ∈ Finset.Icc 1 n, qBinom 2 n k := by
  have heq :
      Nat.card {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥} =
        Nat.card {W : Submodule (ZMod 2) (Fin n → ZMod 2) // W ≠ ⊥ ∧ W ≤ ⊤} :=
    Nat.card_congr
      { toFun := fun U ↦ ⟨U.1, U.2, le_top⟩
        invFun := fun W ↦ ⟨W.1, W.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, natCard_nonzero_le_f2 ⊤, finrank_top, Module.finrank_fin_fun]

private lemma card_filter_nonzero_subspace_le_f2 {n : ℕ}
    (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred fun W : {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥} ↦ W.1 ≤ A] :
    (Finset.univ.filter
        (fun W : {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥} ↦ W.1 ≤ A)).card =
      ∑ j ∈ Finset.Icc 1 (Module.finrank (ZMod 2) A),
        qBinom 2 (Module.finrank (ZMod 2) A) j := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have heq :
      Nat.card {W : {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥} // W.1 ≤ A} =
        Nat.card {W : Submodule (ZMod 2) (Fin n → ZMod 2) // W ≠ ⊥ ∧ W ≤ A} :=
    Nat.card_congr
      { toFun := fun W ↦ ⟨W.1.1, W.1.2, W.2⟩
        invFun := fun W ↦ ⟨⟨W.1, W.2.1⟩, W.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, natCard_nonzero_le_f2]

end SubspaceCounts

/-! ### 3. Characteristic-2 remarks and general clique lower bound -/

section LowerBounds

/-- When $n \ge 1$, the standard dot-product bilinear form on $\mathbb{F}_2^n$ is not alternating:
there exists $v \in \mathbb{F}_2^n$ with $B_n(v, v) = 1$. -/
theorem exists_dotProduct_self_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ v : Fin n → ZMod 2, dotProductBilin (ZMod 2) (ZMod 2) v v = 1 := by
  refine ⟨Pi.single ⟨0, hn⟩ 1, ?_⟩
  simp

/-- Every family of nonzero subspaces contained in a self-orthogonal (totally isotropic) subspace
$T \le \mathbb{F}_2^n$ forms a clique in $\mathcal{O}_n^*$. -/
theorem isClique_nonzero_le_of_isSelfOrthogonal {n : ℕ}
    {T : Submodule (ZMod 2) (Fin n → ZMod 2)} (hT : T.IsSelfOrthogonal) :
    (nonzeroSubspaceOrthogGraph n).IsClique
      {W : {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥} | W.1 ≤ T} := by
  intro U hU W hW hne
  exact ⟨hne, hU.trans (hT.le_euclideanDual.trans (Submodule.euclideanDual_antitone hW))⟩

/-- The explicit $\lfloor n/2 \rfloor$-dimensional totally isotropic subspace of $\mathbb{F}_2^n$
spanned by the disjoint coordinate pairs $e_{2j} + e_{2j+1}$ for $0 \le j < \lfloor n/2 \rfloor$. -/
@[expose]
def pairedIsotropicSubspace (n : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2)
    (Set.range fun j : Fin (n / 2) ↦
      Pi.single ⟨2 * j.1, by omega⟩ (1 : ZMod 2) +
        Pi.single ⟨2 * j.1 + 1, by omega⟩ (1 : ZMod 2))

/-- Explicit characterization of `pairedIsotropicSubspace`. -/
theorem pairedIsotropicSubspace_def (n : ℕ) :
    pairedIsotropicSubspace n =
      Submodule.span (ZMod 2)
        (Set.range fun j : Fin (n / 2) ↦
          Pi.single ⟨2 * j.1, by omega⟩ (1 : ZMod 2) +
            Pi.single ⟨2 * j.1 + 1, by omega⟩ (1 : ZMod 2)) := rfl

private abbrev pairedIsotropicGen (n : ℕ) (j : Fin (n / 2)) : Fin n → ZMod 2 :=
  Pi.single ⟨2 * j.1, by omega⟩ 1 + Pi.single ⟨2 * j.1 + 1, by omega⟩ 1

private lemma pairedIsotropicGen_apply_even (n : ℕ) (j k : Fin (n / 2)) :
    pairedIsotropicGen n j ⟨2 * k.1, by omega⟩ = if j = k then 1 else 0 := by
  simp only [pairedIsotropicGen, Pi.add_apply, Pi.single_apply, Fin.mk.injEq]
  have hodd : ¬ (2 * k.1 = 2 * j.1 + 1) := by omega
  simp only [hodd, ↓reduceIte, add_zero]
  by_cases hjk : j = k
  · subst hjk
    simp
  · have hne : ¬ (2 * k.1 = 2 * j.1) := fun h ↦ hjk (Fin.ext (by omega))
    simp [hne, hjk]

private lemma pairedIsotropicGen_dotProduct (n : ℕ) (i j : Fin (n / 2)) :
    pairedIsotropicGen n i ⬝ᵥ pairedIsotropicGen n j = 0 := by
  simp only [pairedIsotropicGen, add_dotProduct, dotProduct_add, single_dotProduct, one_mul,
    Pi.single_apply, Fin.mk.injEq]
  by_cases hij : i = j
  · subst hij
    have h1 : ¬ (2 * i.1 + 1 = 2 * i.1) := by omega
    have h2 : ¬ (2 * i.1 = 2 * i.1 + 1) := by omega
    simp only [↓reduceIte, h1, h2, add_zero, zero_add]
    decide
  · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have h1 : ¬ (2 * i.1 = 2 * j.1) := by omega
    have h2 : ¬ (2 * i.1 + 1 = 2 * j.1) := by omega
    have h3 : ¬ (2 * i.1 = 2 * j.1 + 1) := by omega
    simp [h1, h2, h3]

/-- The paired isotropic subspace `pairedIsotropicSubspace n` is self-orthogonal (totally
isotropic) in $\mathbb{F}_2^n$. -/
theorem isSelfOrthogonal_pairedIsotropicSubspace (n : ℕ) :
    (pairedIsotropicSubspace n).IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff_le, pairedIsotropicSubspace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]
  rintro _ ⟨j, rfl⟩
  exact pairedIsotropicGen_dotProduct n j i

private lemma linearIndependent_pairedIsotropicGen (n : ℕ) :
    LinearIndependent (ZMod 2) (pairedIsotropicGen n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hk := congrFun hg ⟨2 * k.1, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, pairedIsotropicGen_apply_even,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
  exact hk

/-- The paired isotropic subspace `pairedIsotropicSubspace n` has $\mathbb{F}_2$-dimension
$\lfloor n/2 \rfloor$. -/
theorem finrank_pairedIsotropicSubspace (n : ℕ) :
    Module.finrank (ZMod 2) (pairedIsotropicSubspace n) = n / 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [pairedIsotropicSubspace_def, finrank_span_eq_card (linearIndependent_pairedIsotropicGen n),
    Fintype.card_fin]

/-- General lower bound on the clique number of $\mathcal{O}_n^*$: both the $n$ coordinate lines
$\langle e_i \rangle$ and the $\sum_{k=1}^{\lfloor n/2 \rfloor} \binom{\lfloor n/2 \rfloor}{k}_2$
nonzero subspaces of an $\lfloor n/2 \rfloor$-dimensional totally isotropic subspace form cliques,
so $\max\bigl(n, \sum_{k=1}^{\lfloor n/2 \rfloor} \binom{\lfloor n/2 \rfloor}{k}_2\bigr) \le
\omega(\mathcal{O}_n^*)$. -/
theorem max_le_cliqueNum_nonzeroSubspaceOrthogGraph (n : ℕ) :
    max n (∑ k ∈ Finset.Icc 1 (n / 2), qBinom 2 (n / 2) k) ≤
      (nonzeroSubspaceOrthogGraph n).cliqueNum := by
  classical
  refine max_le ?_ ?_
  · have hsingle_ne : ∀ i : Fin n, (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) ≠ 0 := by
      intro i h
      have hi := congrFun h i
      simp at hi
    let coordEmb : Fin n ↪ {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥} :=
      { toFun := fun i ↦
          ⟨ZMod 2 ∙ (Pi.single i 1 : Fin n → ZMod 2),
            mt Submodule.span_singleton_eq_bot.mp (hsingle_ne i)⟩
        inj' := fun i j h ↦ by
          have heq : (Pi.single i 1 : Fin n → ZMod 2) = Pi.single j 1 :=
            span_singleton_eq_span_singleton_zmod_two (hsingle_ne i) (congrArg Subtype.val h)
          by_contra hij
          have hi := congrFun heq i
          simp [hij] at hi }
    let C₁ : Finset {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥} :=
      Finset.univ.map coordEmb
    have hC₁ : (nonzeroSubspaceOrthogGraph n).IsClique (C₁ : Set _) := by
      intro U hU W hW hne
      simp only [C₁, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range] at hU hW
      obtain ⟨i, rfl⟩ := hU
      obtain ⟨j, rfl⟩ := hW
      have hij : i ≠ j := fun h ↦ hne (congrArg coordEmb h)
      refine ⟨hne, ?_⟩
      change (ZMod 2 ∙ Pi.single i (1 : ZMod 2)) ≤
        (ZMod 2 ∙ Pi.single j (1 : ZMod 2)).euclideanDual
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_euclideanDual_span]
      simp [hij]
    calc n = C₁.card := by simp [C₁]
      _ ≤ (nonzeroSubspaceOrthogGraph n).cliqueNum := hC₁.card_le_cliqueNum
  · let C₂ : Finset {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥} :=
      Finset.univ.filter fun W ↦ W.1 ≤ pairedIsotropicSubspace n
    have hC₂ : (nonzeroSubspaceOrthogGraph n).IsClique (C₂ : Set _) := by
      refine (isClique_nonzero_le_of_isSelfOrthogonal
        (isSelfOrthogonal_pairedIsotropicSubspace n)).subset ?_
      intro W hW
      simp only [C₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hW
      exact hW
    have hcard : C₂.card = ∑ k ∈ Finset.Icc 1 (n / 2), qBinom 2 (n / 2) k := by
      rw [card_filter_nonzero_subspace_le_f2, finrank_pairedIsotropicSubspace]
    calc ∑ k ∈ Finset.Icc 1 (n / 2), qBinom 2 (n / 2) k
        = C₂.card := hcard.symm
      _ ≤ (nonzeroSubspaceOrthogGraph n).cliqueNum := hC₂.card_le_cliqueNum

end LowerBounds

/-! ### 4. Dual-subspace and radical-quotient clique upper bounds -/

section UpperBounds

/-- In any clique $\mathcal{C}$ of $\mathcal{O}_n^*$ containing $U$, every other member
$W \in \mathcal{C} \setminus \{U\}$ is contained in the Euclidean dual $U^\perp$. -/
theorem mem_clique_erase_le_euclideanDual {n : ℕ}
    {C : Finset {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥}}
    (hC : (nonzeroSubspaceOrthogGraph n).IsClique (C : Set _))
    {U : {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥}} (hU : U ∈ C) :
    ∀ W ∈ C.erase U, W.1 ≤ U.1.euclideanDual := by
  intro W hW
  rcases Finset.mem_erase.mp hW with ⟨hne, hWC⟩
  exact (hC hWC hU hne).2

/-- Single-vertex dimension upper bound on cliques in $\mathcal{O}_n^*$: if $U \in \mathcal{C}$ has
dimension $r = \dim U$, then $|\mathcal{C}| \le 1 + \sum_{j=1}^{n-r} \binom{n-r}{j}_2$. -/
theorem card_le_one_add_sum_qBinom_of_isClique_nonzeroSubspaceOrthogGraph {n : ℕ}
    {C : Finset {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥}}
    (hC : (nonzeroSubspaceOrthogGraph n).IsClique (C : Set _))
    {U : {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥}} (hU : U ∈ C) :
    C.card ≤
      1 + ∑ j ∈ Finset.Icc 1 (n - Module.finrank (ZMod 2) U.1),
        qBinom 2 (n - Module.finrank (ZMod 2) U.1) j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  have herase : C.card = (C.erase U).card + 1 := (Finset.card_erase_add_one hU).symm
  have hsub :
      C.erase U ⊆ Finset.univ.filter fun W ↦ W.1 ≤ U.1.euclideanDual := by
    intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_clique_erase_le_euclideanDual hC hU W hW
  have hdim : Module.finrank (ZMod 2) U.1.euclideanDual = n - Module.finrank (ZMod 2) U.1 := by
    have h := Submodule.finrank_add_finrank_euclideanDual U.1
    rw [Fintype.card_fin] at h
    omega
  have hle := Finset.card_le_card hsub
  rw [card_filter_nonzero_subspace_le_f2, hdim] at hle
  omega

private lemma mem_biSup_finset_exists {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {s : Finset ι} {p : ι → Submodule R M} {x : M}
    (hx : x ∈ ⨆ i ∈ s, p i) : ∃ f : ι → M, (∀ i ∈ s, f i ∈ p i) ∧ ∑ i ∈ s, f i = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
    exact ⟨fun _ ↦ 0, by simp, by simp [hx]⟩
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨g, hg, hsum⟩ := ih hz
    refine ⟨Function.update g a y, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simpa using hy
      · have hia : i ≠ a := fun h ↦ ha (h ▸ his)
        simpa [hia] using hg i his
    · rw [Finset.sum_insert ha, Function.update_self, ← hsum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      exact Function.update_of_ne hia y g

private lemma euclideanDual_finsetSup {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (s.sup f).euclideanDual = ⨅ i ∈ s, (f i).euclideanDual := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.sup_insert, Finset.iInf_insert, Submodule.euclideanDual_sup, ih]

/-- **Radical-Quotient Clique Upper Bound**: for every clique $\mathcal{C}$ in $\mathcal{O}_n^*$,
letting $T = S \sqcap S^\perp$ be the radical of $S = \bigsqcup_{U \in \mathcal{C}} U$ of dimension
$t \le \lfloor n/2 \rfloor$, the totally isotropic members of $\mathcal{C}$ lie in $T$ while the
non-totally-isotropic members project to nonzero linearly independent subspaces of $S / T$, giving
$|\mathcal{C}| \le (n - 2t) + \sum_{j=1}^t \binom{t}{j}_2$. -/
theorem exists_le_half_and_card_le_of_isClique_nonzeroSubspaceOrthogGraph {n : ℕ}
    {C : Finset {U : Submodule (ZMod 2) (Fin n → ZMod 2) // U ≠ ⊥}}
    (hC : (nonzeroSubspaceOrthogGraph n).IsClique (C : Set _)) :
    ∃ t ≤ n / 2, C.card ≤ (n - 2 * t) + ∑ j ∈ Finset.Icc 1 t, qBinom 2 t j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  let S : Submodule (ZMod 2) (Fin n → ZMod 2) := C.sup Subtype.val
  let T : Submodule (ZMod 2) (Fin n → ZMod 2) := S ⊓ S.euclideanDual
  have hT_iso : T.IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff_le]
    exact inf_le_right.trans (Submodule.euclideanDual_antitone inf_le_left)
  have ht_le_two : 2 * Module.finrank (ZMod 2) T ≤ n := by
    simpa [Fintype.card_fin] using hT_iso.two_mul_finrank_le_card
  refine ⟨Module.finrank (ZMod 2) T, by omega, ?_⟩
  let C_ti := C.filter fun U ↦ U.1.IsSelfOrthogonal
  let C_nonti := C.filter fun U ↦ ¬ U.1.IsSelfOrthogonal
  have hcard_split : C.card = C_nonti.card + C_ti.card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := C)
      (p := fun U ↦ U.1.IsSelfOrthogonal)).symm
  -- Bound totally isotropic members: each lies in T = S ⊓ S^⊥.
  have hti_le_T : ∀ U ∈ C_ti, U.1 ≤ T := by
    intro U hU
    rcases Finset.mem_filter.mp hU with ⟨hUC, hU_iso⟩
    refine le_inf (Finset.le_sup (f := Subtype.val) hUC) ?_
    rw [euclideanDual_finsetSup]
    refine le_iInf₂ fun W hWC ↦ ?_
    rcases eq_or_ne U W with rfl | hne
    · exact hU_iso.le_euclideanDual
    · exact (hC hUC hWC hne).2
  have hcard_ti :
      C_ti.card ≤ ∑ j ∈ Finset.Icc 1 (Module.finrank (ZMod 2) T),
        qBinom 2 (Module.finrank (ZMod 2) T) j := by
    have hsub : C_ti ⊆ Finset.univ.filter fun W ↦ W.1 ≤ T := by
      intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hti_le_T U hU
    exact (Finset.card_le_card hsub).trans_eq (card_filter_nonzero_subspace_le_f2 T)
  -- Bound non-totally-isotropic members in S / T via `iSupIndep`.
  let Q : C_nonti → Submodule (ZMod 2) (S.map T.mkQ) :=
    fun U ↦ (U.1.1.comap S.subtype).map (T.mkQ.submoduleMap S)
  have hQ_ne_bot : ∀ U : C_nonti, Q U ≠ ⊥ := by
    intro ⟨U, hU⟩
    rcases Finset.mem_filter.mp hU with ⟨hUC, hnot_iso⟩
    have hU_not_le_T : ¬ U.1 ≤ T := fun hle ↦ hnot_iso (hT_iso.mono hle)
    obtain ⟨u, huU, huT⟩ := IsConcreteLE.not_le_iff_exists.mp hU_not_le_T
    have huS : u ∈ S := Finset.le_sup (f := Subtype.val) hUC huU
    intro hbot
    have hmem : T.mkQ.submoduleMap S ⟨u, huS⟩ ∈ Q ⟨U, hU⟩ :=
      Submodule.mem_map_of_mem huU
    rw [hbot, Submodule.mem_bot, Subtype.ext_iff] at hmem
    change T.mkQ u = 0 at hmem
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hmem
    exact huT hmem
  have hQ_indep : iSupIndep Q := by
    rw [iSupIndep_def]
    intro ⟨U, hU⟩
    rcases Finset.mem_filter.mp hU with ⟨hUC, _⟩
    rw [Submodule.disjoint_def]
    intro y hyU hyOther
    obtain ⟨⟨x, hxS⟩, hxU : x ∈ U.1, rfl⟩ := Submodule.mem_map.mp hyU
    let s := Finset.univ.erase (⟨U, hU⟩ : C_nonti)
    have hy_sup : T.mkQ.submoduleMap S ⟨x, hxS⟩ ∈ ⨆ W ∈ s, Q W := by
      simpa [s, Finset.mem_erase] using hyOther
    obtain ⟨g, hg_mem, hg_sum⟩ := mem_biSup_finset_exists hy_sup
    have hg_lift :
        ∀ W : C_nonti,
          ∃ w : Fin n → ZMod 2, W ∈ s → w ∈ W.1.1 ∧ (g W).1 = T.mkQ w := by
      intro W
      by_cases hWs : W ∈ s
      · obtain ⟨⟨w, hwS⟩, hwW, hw_eq⟩ := Submodule.mem_map.mp (hg_mem W hWs)
        exact ⟨w, fun _ ↦ ⟨hwW, (congrArg Subtype.val hw_eq).symm⟩⟩
      · exact ⟨0, fun h ↦ absurd h hWs⟩
    choose w hw_spec using hg_lift
    have hdiff_ker : x - ∑ W ∈ s, w W ∈ T := by
      rw [← Submodule.ker_mkQ T, LinearMap.mem_ker, map_sub, map_sum, sub_eq_zero]
      have hval := congrArg (S.map T.mkQ).subtype hg_sum
      rw [map_sum] at hval
      exact (Finset.sum_congr rfl fun W hWs ↦ ((hw_spec W hWs).2).symm).trans hval |>.symm
    have hdiff_dual : x - ∑ W ∈ s, w W ∈ S.euclideanDual := hdiff_ker.2
    have hx_dual_U : x ∈ U.1.euclideanDual := by
      rw [Submodule.mem_euclideanDual]
      intro u' hu'
      have hu'S : u' ∈ S := Finset.le_sup (f := Subtype.val) hUC hu'
      have h1 : u' ⬝ᵥ (x - ∑ W ∈ s, w W) = 0 :=
        Submodule.mem_euclideanDual.mp hdiff_dual u' hu'S
      have h2 : u' ⬝ᵥ ∑ W ∈ s, w W = 0 := by
        rw [dotProduct_sum]
        refine Finset.sum_eq_zero fun W hWs ↦ ?_
        have hWU_ne : W.1 ≠ U := fun heq ↦ (Finset.mem_erase.mp hWs).1 (Subtype.ext heq)
        have hW_mem_C : W.1 ∈ C := (Finset.mem_filter.mp W.2).1
        have hadj : W.1.1 ≤ U.1.euclideanDual := (hC hW_mem_C hUC hWU_ne).2
        exact Submodule.mem_euclideanDual.mp (hadj (hw_spec W hWs).1) u' hu'
      rw [dotProduct_sub, h2, sub_zero] at h1
      exact h1
    have hx_dual_S : x ∈ S.euclideanDual := by
      rw [Submodule.mem_euclideanDual]
      intro y' hy'
      have hsup : S = ⨆ Z ∈ C, Z.1 := Finset.sup_eq_iSup C Subtype.val
      rw [hsup] at hy'
      obtain ⟨f_Z, hf_Z, rfl⟩ := mem_biSup_finset_exists hy'
      rw [sum_dotProduct]
      refine Finset.sum_eq_zero fun Z hZC ↦ ?_
      rcases eq_or_ne Z U with rfl | hZU
      · exact Submodule.mem_euclideanDual.mp hx_dual_U (f_Z Z) (hf_Z Z hZC)
      · have hadj : U.1 ≤ Z.1.euclideanDual := (hC hUC hZC hZU.symm).2
        simpa only [dotProduct_comm] using
          Submodule.mem_euclideanDual.mp (hadj hxU) (f_Z Z) (hf_Z Z hZC)
    have hxT : x ∈ T := ⟨hxS, hx_dual_S⟩
    ext1
    change T.mkQ x = 0
    rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hcard_nonti_le : C_nonti.card ≤ Module.finrank (ZMod 2) (S.map T.mkQ) := by
    have hcard_sub : Fintype.card {W : C_nonti // Q W ≠ ⊥} = C_nonti.card := by
      rw [Fintype.card_of_subtype (Finset.univ : Finset C_nonti) (fun W ↦ by simp [hQ_ne_bot W]),
        Finset.card_univ, Fintype.card_coe]
    rw [← hcard_sub]
    exact hQ_indep.subtype_ne_bot_le_finrank
  have hdim_map :
      Module.finrank (ZMod 2) (S.map T.mkQ) + Module.finrank (ZMod 2) T =
        Module.finrank (ZMod 2) S := by
    let g := T.mkQ.submoduleMap S
    have hsurj : Function.Surjective g := T.mkQ.submoduleMap_surjective S
    have hrange : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hker : LinearMap.ker g = T.comap S.subtype := by
      ext ⟨v, hvS⟩
      rw [LinearMap.mem_ker, Submodule.mem_comap, Subtype.ext_iff]
      change T.mkQ v = 0 ↔ v ∈ T
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    have hrn := g.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, hker,
      (Submodule.comapSubtypeEquivOfLe (inf_le_left : T ≤ S)).finrank_eq] at hrn
    exact hrn
  have hS_le : Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) T ≤ n := by
    have hle : Module.finrank (ZMod 2) S ≤ Module.finrank (ZMod 2) T.euclideanDual :=
      Submodule.finrank_mono
        (Submodule.le_euclideanDual_comm.mp (inf_le_right : T ≤ S.euclideanDual))
    have hdual := Submodule.finrank_add_finrank_euclideanDual T
    rw [Fintype.card_fin] at hdual
    omega
  omega

end UpperBounds

/-! ### 5. Four-dimensional orthogonality bounds and $\omega(\mathcal{O}_4^*) = 4$ -/

section FourDimClique

private lemma card_le_of_pairwise_dotProduct_eq_zero_general {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (h0 : ∀ v ∈ S, v ≠ 0)
    (horth : (S : Set (Fin n → ZMod 2)).Pairwise fun u v ↦ u ⬝ᵥ v = 0) :
    ∃ t ≤ n / 2, S.card ≤ (n - 2 * t) + (2 ^ t - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  let S_an := S.filter fun v ↦ v ⬝ᵥ v = 1
  let S_iso := S.filter fun v ↦ v ⬝ᵥ v = 0
  have hpart : S = S_an ∪ S_iso := by
    ext v
    simp only [S_an, S_iso, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hv ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases eq_or_ne (v ⬝ᵥ v) 0 with hv0 | hv0
    · exact Or.inr ⟨hv, hv0⟩
    · exact Or.inl ⟨hv, zmod_two_eq_one_of_ne_zero hv0⟩
  have hdisj : Disjoint S_an S_iso := by
    refine Finset.disjoint_left.mpr fun v h1 h2 ↦ ?_
    simp only [S_an, S_iso, Finset.mem_filter] at h1 h2
    exact one_ne_zero (h1.2.symm.trans h2.2)
  have hcard_S : S.card = S_an.card + S_iso.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hlin_an : LinearIndependent (ZMod 2) (Subtype.val : S_an → Fin n → ZMod 2) := by
    refine TauCeti.linearIndependent_of_dotProduct_diagonal (w := Subtype.val) (c := fun _ ↦ 1)
      (fun _ ↦ isRegular_one.right)
      (fun u ↦ (Finset.mem_filter.mp u.2).2) ?_
    intro u v huv
    exact horth (Finset.mem_filter.mp u.2).1 (Finset.mem_filter.mp v.2).1
      (Subtype.coe_ne_coe.mpr huv)
  have hdim_A :
      Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range (Subtype.val : S_an → Fin n → ZMod 2))) =
        S_an.card := by
    rw [finrank_span_eq_card hlin_an, Fintype.card_coe]
  let A : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range (Subtype.val : S_an → Fin n → ZMod 2))
  let T_iso : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (S_iso : Set _)
  have hT_iso_self : T_iso.IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff_le]
    refine Submodule.span_le.mpr fun v hv ↦ ?_
    rw [SetLike.mem_coe]
    exact Submodule.mem_euclideanDual_span.mpr fun u hu ↦ by
      rcases eq_or_ne u v with rfl | huv
      · exact (Finset.mem_filter.mp hv).2
      · exact horth (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 huv
  have hT_le_Adual : T_iso ≤ A.euclideanDual := by
    refine Submodule.span_le.mpr fun v hv ↦ ?_
    rw [SetLike.mem_coe]
    refine Submodule.mem_euclideanDual_span.mpr ?_
    rintro _ ⟨u, rfl⟩
    have huv : u.1 ≠ v := fun h ↦ by
      rw [← h] at hv
      exact Finset.disjoint_left.mp hdisj u.2 hv
    exact horth (Finset.mem_filter.mp u.2).1 (Finset.mem_filter.mp hv).1 huv
  have hA_nondeg : A ⊓ A.euclideanDual = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxA, hxDual⟩
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxA
    have hc0 : c = 0 := by
      ext u
      have hu_mem : u.1 ∈ A := Submodule.subset_span ⟨u, rfl⟩
      have hpair : (c.sum fun i a ↦ a • i.1) ⬝ᵥ u.1 = 0 :=
        dotProduct_comm u.1 _ ▸ Submodule.mem_euclideanDual.mp hxDual u.1 hu_mem
      rw [Finsupp.sum, sum_dotProduct] at hpair
      have hsum_eq : ∑ i ∈ c.support, (c i • i.1) ⬝ᵥ u.1 = c u := by
        by_cases hu_supp : u ∈ c.support
        · rw [Finset.sum_eq_single_of_mem u hu_supp]
          · rw [smul_dotProduct, smul_eq_mul, (Finset.mem_filter.mp u.2).2, mul_one]
          · intro i _ hiu
            rw [smul_dotProduct, smul_eq_mul,
              horth (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp u.2).1
                (Subtype.coe_ne_coe.mpr hiu),
              mul_zero]
        · rw [Finsupp.notMem_support_iff.mp hu_supp]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hiu : i ≠ u := fun h ↦ hu_supp (h ▸ hi)
          rw [smul_dotProduct, smul_eq_mul,
            horth (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp u.2).1
              (Subtype.coe_ne_coe.mpr hiu),
            mul_zero]
      exact hsum_eq.symm.trans hpair
    simp [hc0]
  have h2dim_T : S_an.card + 2 * Module.finrank (ZMod 2) T_iso ≤ n := by
    have hAT_inf : A ⊓ T_iso = ⊥ :=
      eq_bot_iff.mpr ((inf_le_inf_left A hT_le_Adual).trans hA_nondeg.le)
    have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq A T_iso
    rw [hAT_inf, finrank_bot, add_zero, hdim_A] at hsup_dim
    have hsup_le_Tdual : A ⊔ T_iso ≤ T_iso.euclideanDual :=
      sup_le (Submodule.le_euclideanDual_comm.mp hT_le_Adual) hT_iso_self.le_euclideanDual
    have hle_dual := Submodule.finrank_mono hsup_le_Tdual
    have hdual_T := Submodule.finrank_add_finrank_euclideanDual T_iso
    rw [Fintype.card_fin] at hdual_T
    omega
  have hcard_iso_le : S_iso.card ≤ 2 ^ Module.finrank (ZMod 2) T_iso - 1 := by
    have hsub : S_iso ⊆ (Finset.univ.filter (· ∈ T_iso)).erase 0 := by
      intro v hv
      rw [Finset.mem_erase, Finset.mem_filter]
      exact ⟨h0 v (Finset.mem_filter.mp hv).1, Finset.mem_univ v, Submodule.subset_span hv⟩
    have hcard_T : (Finset.univ.filter (· ∈ T_iso)).card = 2 ^ Module.finrank (ZMod 2) T_iso := by
      rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2) (V := T_iso), ZMod.card]
    have h0_mem : (0 : Fin n → ZMod 2) ∈ Finset.univ.filter (· ∈ T_iso) := by simp
    have herase := Finset.card_erase_of_mem h0_mem
    rw [hcard_T] at herase
    exact (Finset.card_le_card hsub).trans_eq herase
  exact ⟨Module.finrank (ZMod 2) T_iso, by omega, by omega⟩

/-- Over $\mathbb{F}_2^4$, any finite set of pairwise orthogonal nonzero vectors has cardinality at
most $4$. -/
theorem card_le_four_of_pairwise_dotProduct_eq_zero {S : Finset (Fin 4 → ZMod 2)}
    (h0 : ∀ v ∈ S, v ≠ 0)
    (horth : (S : Set (Fin 4 → ZMod 2)).Pairwise fun u v ↦ u ⬝ᵥ v = 0) :
    S.card ≤ 4 := by
  obtain ⟨t, ht, hcard⟩ := card_le_of_pairwise_dotProduct_eq_zero_general h0 horth
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases ht_cases with rfl | rfl | rfl <;> omega

/-- Over $\mathbb{F}_2^4$, any set of pairwise orthogonal nonzero vectors has `Set.ncard` at most
$4$. -/
theorem ncard_le_four_of_pairwise_dotProduct_eq_zero {S : Set (Fin 4 → ZMod 2)}
    (h0 : ∀ v ∈ S, v ≠ 0) (horth : S.Pairwise fun u v ↦ u ⬝ᵥ v = 0) :
    S.ncard ≤ 4 := by
  classical
  rw [← Set.coe_toFinset S] at horth
  have hcard := card_le_four_of_pairwise_dotProduct_eq_zero
    (S := S.toFinset) (fun v hv ↦ h0 v (Set.mem_toFinset.mp hv)) horth
  rwa [Set.ncard_eq_toFinset_card']

private lemma card_erase_le_two_of_isClique_of_finrank_two_of_not_isSelfOrthogonal
    {C : Finset {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥}}
    (hC : (nonzeroSubspaceOrthogGraph 4).IsClique (C : Set _))
    {U : {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥}} (hU : U ∈ C)
    (hdim : Module.finrank (ZMod 2) U.1 = 2) (hnot : ¬ U.1.IsSelfOrthogonal) :
    (C.erase U).card ≤ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  have hdim_dual : Module.finrank (ZMod 2) U.1.euclideanDual = 2 := by
    have h := Submodule.finrank_add_finrank_euclideanDual U.1
    rw [hdim, Fintype.card_fin] at h
    omega
  have hnot_dual : ¬ U.1.euclideanDual.IsSelfOrthogonal := by
    intro hdual_iso
    apply hnot
    have heq : U.1.euclideanDual = U.1 := by
      have hle : U.1.euclideanDual ≤ U.1 := by
        simpa only [Submodule.euclideanDual_euclideanDual] using hdual_iso.le_euclideanDual
      exact Submodule.eq_of_le_of_finrank_eq hle (hdim_dual.trans hdim.symm)
    rw [Submodule.isSelfOrthogonal_iff_le, heq]
  have hsub_dual : ∀ W ∈ C.erase U, W.1 ≤ U.1.euclideanDual :=
    mem_clique_erase_le_euclideanDual hC hU
  let Udual_vert : {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // W ≠ ⊥} :=
    ⟨U.1.euclideanDual, mt Submodule.finrank_eq_zero.mpr (by omega)⟩
  by_cases hmem_dual : Udual_vert ∈ C.erase U
  · -- Case 2b: U^⊥ ∈ C \ {U}; every other X ∈ (C \ {U}) \ {U^⊥} lies in U ⊓ U^⊥ of finrank ≤ 1.
    have hinf_dim : Module.finrank (ZMod 2) ↥(U.1 ⊓ U.1.euclideanDual) ≤ 1 := by
      by_contra hgt
      have _hge : 2 ≤ Module.finrank (ZMod 2) ↥(U.1 ⊓ U.1.euclideanDual) := by omega
      have hle : Module.finrank (ZMod 2) ↥(U.1 ⊓ U.1.euclideanDual) ≤ 2 :=
        (Submodule.finrank_mono inf_le_left).trans_eq hdim
      have heq_U : U.1 ⊓ U.1.euclideanDual = U.1 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
      have hu_le : U.1 ≤ U.1.euclideanDual :=
        heq_U.symm.le.trans (inf_le_right : U.1 ⊓ U.1.euclideanDual ≤ U.1.euclideanDual)
      exact hnot (Submodule.isSelfOrthogonal_iff_le.mpr hu_le)
    have herase2 : (C.erase U).card = ((C.erase U).erase Udual_vert).card + 1 :=
      (Finset.card_erase_add_one hmem_dual).symm
    have hsub_inf :
        (C.erase U).erase Udual_vert ⊆
          Finset.univ.filter fun X ↦ X.1 ≤ U.1 ⊓ U.1.euclideanDual := by
      intro X hX
      rcases Finset.mem_erase.mp hX with ⟨hX_ne_dual, hX_erase⟩
      have hX_C : X ∈ C := Finset.mem_of_mem_erase hX_erase
      have hdual_C : Udual_vert ∈ C := Finset.mem_of_mem_erase hmem_dual
      have hX_le_U : X.1 ≤ U.1 := by
        simpa [Udual_vert] using (hC hX_C hdual_C hX_ne_dual).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_inf hX_le_U (hsub_dual X hX_erase)
    have hcard_inf :
        (Finset.univ.filter
            (fun X : {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // W ≠ ⊥} ↦
              X.1 ≤ U.1 ⊓ U.1.euclideanDual)).card ≤ 1 := by
      rw [card_filter_nonzero_subspace_le_f2]
      have hcases :
          Module.finrank (ZMod 2) ↥(U.1 ⊓ U.1.euclideanDual) = 0 ∨
            Module.finrank (ZMod 2) ↥(U.1 ⊓ U.1.euclideanDual) = 1 := by omega
      rcases hcases with h0 | h1
      · rw [h0]
        decide
      · rw [h1]
        decide
    have hle2 := (Finset.card_le_card hsub_inf).trans hcard_inf
    omega
  · -- Case 2a: U^⊥ ∉ C \ {U}; every W ∈ C \ {U} is a line of U^⊥, and U^⊥ has 3 lines not all ⊥.
    let linesDual : Finset {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // W ≠ ⊥} :=
      Finset.univ.filter fun W ↦ W.1 ≤ U.1.euclideanDual ∧ Module.finrank (ZMod 2) W.1 = 1
    have hsub_lines : C.erase U ⊆ linesDual := by
      intro W hW
      have hle := hsub_dual W hW
      have hpos : 1 ≤ Module.finrank (ZMod 2) W.1 :=
        Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp W.2)
      have hle2 : Module.finrank (ZMod 2) W.1 ≤ 2 :=
        (Submodule.finrank_mono hle).trans_eq hdim_dual
      have hne2 : Module.finrank (ZMod 2) W.1 ≠ 2 := by
        intro h2
        have heq_dual : W = Udual_vert :=
          Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (h2.trans hdim_dual.symm))
        exact hmem_dual (heq_dual ▸ hW)
      simp only [linesDual, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hle, by omega⟩
    have hcard_lines : linesDual.card = 3 := by
      have hbij :
          linesDual.card =
            (Finset.univ.filter
              (fun W : Submodule (ZMod 2) (Fin 4 → ZMod 2) ↦
                W ≤ U.1.euclideanDual ∧ Module.finrank (ZMod 2) W = 1)).card := by
        refine Finset.card_bij' (fun W _ ↦ W.1)
          (fun W hW ↦ ⟨W, mt Submodule.finrank_eq_zero.mpr
            (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW; omega)⟩)
          ?_ ?_ (fun _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ rfl)
        · intro W hW
          simpa [linesDual] using hW
        · intro W hW
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
          simp [linesDual, hW]
      rw [hbij, Submodule.card_le_and_finrank_eq U.1.euclideanDual 1, ZMod.card, hdim_dual]
      decide
    by_contra hgt2
    have _hge3 : 3 ≤ (C.erase U).card := by omega
    have heq_lines : C.erase U = linesDual :=
      Finset.eq_of_subset_of_card_le hsub_lines (by omega)
    -- Every nonzero vector of U^⊥ spans a line in `linesDual = C.erase U`, forcing U^⊥ ⊥ U^⊥.
    apply hnot_dual
    rw [Submodule.isSelfOrthogonal_iff]
    intro x hx y hy
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    rcases eq_or_ne x y with rfl | hxy
    · -- Self dot product: pick z ∈ U^⊥ \ {0, x}, since |U^⊥| = 4.
      have hcard_Udual : Fintype.card U.1.euclideanDual = 4 := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := U.1.euclideanDual), ZMod.card, hdim_dual]
        decide
      have hex_z : ∃ z : U.1.euclideanDual, z.1 ≠ 0 ∧ z.1 ≠ x := by
        have hlt : ({⟨0, U.1.euclideanDual.zero_mem⟩, ⟨x, hx⟩} : Finset U.1.euclideanDual).card <
            (Finset.univ : Finset U.1.euclideanDual).card := by
          rw [Finset.card_univ, hcard_Udual]
          exact Nat.lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp)
        obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Subtype.ext_iff] at hz_not
        exact ⟨z, hz_not.1, hz_not.2⟩
      obtain ⟨⟨z, hz⟩, hz0, hzx⟩ := hex_z
      have hxz_ne0 : x + z ≠ 0 := by
        intro h0
        apply hzx
        have hchr : z + z = 0 := by
          ext i
          exact CharTwo.add_self_eq_zero (z i)
        calc z = 0 + z := (zero_add z).symm
          _ = (x + z) + z := by rw [h0]
          _ = x + (z + z) := add_assoc x z z
          _ = x := by rw [hchr, add_zero]
      have hxz_ne_x : x + z ≠ x := by
        intro h
        apply hz0
        simpa using congrArg (fun v ↦ -x + v) h
      let Lx : {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // W ≠ ⊥} :=
        ⟨ZMod 2 ∙ x, mt Submodule.span_singleton_eq_bot.mp hx0⟩
      let Lz : {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // W ≠ ⊥} :=
        ⟨ZMod 2 ∙ z, mt Submodule.span_singleton_eq_bot.mp hz0⟩
      let Lxz : {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // W ≠ ⊥} :=
        ⟨ZMod 2 ∙ (x + z), mt Submodule.span_singleton_eq_bot.mp hxz_ne0⟩
      have hLx_mem : Lx ∈ C.erase U := by
        rw [heq_lines]
        simp only [linesDual, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(Submodule.span_singleton_le_iff_mem x _).mpr hx, finrank_span_singleton hx0⟩
      have hLz_mem : Lz ∈ C.erase U := by
        rw [heq_lines]
        simp only [linesDual, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(Submodule.span_singleton_le_iff_mem z _).mpr hz, finrank_span_singleton hz0⟩
      have hLxz_mem : Lxz ∈ C.erase U := by
        rw [heq_lines]
        simp only [linesDual, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(Submodule.span_singleton_le_iff_mem (x + z) _).mpr (add_mem hx hz),
          finrank_span_singleton hxz_ne0⟩
      have hLx_Lz : Lx ≠ Lz := fun h ↦
        hzx.symm (span_singleton_eq_span_singleton_zmod_two hx0 (congrArg Subtype.val h))
      have hLx_Lxz : Lx ≠ Lxz := fun h ↦
        hxz_ne_x.symm (span_singleton_eq_span_singleton_zmod_two hx0 (congrArg Subtype.val h))
      have hadj1 := (hC (Finset.mem_of_mem_erase hLx_mem)
        (Finset.mem_of_mem_erase hLz_mem) hLx_Lz).2
      have hadj2 := (hC (Finset.mem_of_mem_erase hLx_mem)
        (Finset.mem_of_mem_erase hLxz_mem) hLx_Lxz).2
      have h1 : z ⬝ᵥ x = 0 :=
        Submodule.mem_euclideanDual.mp (hadj1 (Submodule.mem_span_singleton_self x)) z
          (Submodule.mem_span_singleton_self z)
      have h2 : (x + z) ⬝ᵥ x = 0 :=
        Submodule.mem_euclideanDual.mp (hadj2 (Submodule.mem_span_singleton_self x)) (x + z)
          (Submodule.mem_span_singleton_self (x + z))
      rw [add_dotProduct, h1, add_zero] at h2
      exact h2
    · -- Distinct nonzero x, y ∈ U^⊥: lines ⟨x⟩ and ⟨y⟩ are distinct members of C.erase U.
      let Lx : {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // W ≠ ⊥} :=
        ⟨ZMod 2 ∙ x, mt Submodule.span_singleton_eq_bot.mp hx0⟩
      let Ly : {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // W ≠ ⊥} :=
        ⟨ZMod 2 ∙ y, mt Submodule.span_singleton_eq_bot.mp hy0⟩
      have hLx_mem : Lx ∈ C.erase U := by
        rw [heq_lines]
        simp only [linesDual, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(Submodule.span_singleton_le_iff_mem x _).mpr hx, finrank_span_singleton hx0⟩
      have hLy_mem : Ly ∈ C.erase U := by
        rw [heq_lines]
        simp only [linesDual, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(Submodule.span_singleton_le_iff_mem y _).mpr hy, finrank_span_singleton hy0⟩
      have hLx_Ly : Lx ≠ Ly := fun h ↦
        hxy (span_singleton_eq_span_singleton_zmod_two hx0 (congrArg Subtype.val h))
      have hadj := (hC (Finset.mem_of_mem_erase hLx_mem)
        (Finset.mem_of_mem_erase hLy_mem) hLx_Ly).2
      simpa only [dotProduct_comm] using
        Submodule.mem_euclideanDual.mp (hadj (Submodule.mem_span_singleton_self x)) y
          (Submodule.mem_span_singleton_self y)

/-- Any clique $\mathcal{C}$ in $\mathcal{O}_4^*$ containing a two-dimensional subspace $U$ has
cardinality at most $4$. -/
theorem card_le_four_of_isClique_of_mem_finrank_two
    {C : Finset {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥}}
    (hC : (nonzeroSubspaceOrthogGraph 4).IsClique (C : Set _))
    {U : {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥}} (hU : U ∈ C)
    (hdim : Module.finrank (ZMod 2) U.1 = 2) :
    C.card ≤ 4 := by
  by_cases hiso : U.1.IsSelfOrthogonal
  · -- When U is self-orthogonal of dim 2 in F_2^4, U = U^⊥, so U ∉ C.erase U excludes U^⊥ itself!
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    classical
    have hself_dual : U.1.IsSelfDual :=
      hiso.isSelfDual_of_card_le_two_mul_finrank (by simp [hdim])
    have herase : C.card = (C.erase U).card + 1 := (Finset.card_erase_add_one hU).symm
    let properLines : Finset {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // W ≠ ⊥} :=
      (Finset.univ.filter fun W ↦ W.1 ≤ U.1).erase U
    have hsub : C.erase U ⊆ properLines := by
      intro W hW
      rcases Finset.mem_erase.mp hW with ⟨hne, hWC⟩
      simp only [properLines, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hne, hself_dual.euclideanDual_eq ▸ (hC hWC hU hne).2⟩
    have hU_in : U ∈ (Finset.univ.filter
        fun W : {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // W ≠ ⊥} ↦ W.1 ≤ U.1) := by simp
    have hcard_all :
        (Finset.univ.filter
            fun W : {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // W ≠ ⊥} ↦ W.1 ≤ U.1).card = 4 := by
      rw [card_filter_nonzero_subspace_le_f2, hdim]
      decide
    have hcard_proper : properLines.card = 3 := by
      simp only [properLines, Finset.card_erase_of_mem hU_in, hcard_all]
    have hle := (Finset.card_le_card hsub).trans_eq hcard_proper
    omega
  · have hle2 :=
      card_erase_le_two_of_isClique_of_finrank_two_of_not_isSelfOrthogonal hC hU hdim hiso
    have herase : C.card = (C.erase U).card + 1 := (Finset.card_erase_add_one hU).symm
    omega

/-- If a clique $\mathcal{C}$ in $\mathcal{O}_4^*$ containing a two-dimensional subspace $U$ has
cardinality $4$, then $U$ is necessarily totally isotropic (`Submodule.IsSelfOrthogonal`). -/
theorem isSelfOrthogonal_of_isClique_of_mem_finrank_two_of_card_eq_four
    {C : Finset {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥}}
    (hC : (nonzeroSubspaceOrthogGraph 4).IsClique (C : Set _))
    {U : {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥}} (hU : U ∈ C)
    (hdim : Module.finrank (ZMod 2) U.1 = 2) (hcard : C.card = 4) :
    U.1.IsSelfOrthogonal := by
  by_contra hnot
  have hle2 := card_erase_le_two_of_isClique_of_finrank_two_of_not_isSelfOrthogonal hC hU hdim hnot
  have herase : C.card = (C.erase U).card + 1 := (Finset.card_erase_add_one hU).symm
  omega

/-- Every totally isotropic two-dimensional subspace $U$ of $\mathbb{F}_2^4$ lies in a $4$-clique
of $\mathcal{O}_4^*$, formed by $U$ together with its three one-dimensional subspaces. -/
theorem exists_isNClique_four_of_finrank_two_of_isSelfOrthogonal
    {U : {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥}}
    (hdim : Module.finrank (ZMod 2) U.1 = 2) (hti : U.1.IsSelfOrthogonal) :
    ∃ C : Finset {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // W ≠ ⊥},
      U ∈ C ∧ (nonzeroSubspaceOrthogGraph 4).IsNClique 4 C := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  let C : Finset {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // W ≠ ⊥} :=
    Finset.univ.filter fun W ↦ W.1 ≤ U.1
  refine ⟨C, by simp [C], ⟨?_, ?_⟩⟩
  · refine (isClique_nonzero_le_of_isSelfOrthogonal hti).subset ?_
    intro W hW
    simpa [C] using hW
  · rw [card_filter_nonzero_subspace_le_f2, hdim]
    decide

/-- The reduced subspace orthogonality graph $\mathcal{O}_4^*$ over $\mathbb{F}_2^4$ has clique
number $4$. -/
theorem cliqueNum_nonzeroSubspaceOrthogGraph_four :
    (nonzeroSubspaceOrthogGraph 4).cliqueNum = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply le_antisymm
  · obtain ⟨C, hC⟩ := (nonzeroSubspaceOrthogGraph 4).exists_isNClique_cliqueNum
    rw [← hC.card_eq]
    by_cases hall1 : ∀ U ∈ C, Module.finrank (ZMod 2) U.1 = 1
    · -- All members of C are 1-dimensional: identify each with its unique nonzero vector.
      classical
      have hex_vec : ∀ U : C, ∃ v : Fin 4 → ZMod 2, v ≠ 0 ∧ U.1.1 = (ZMod 2 ∙ v) :=
        fun U ↦ exists_unique_ne_zero_of_finrank_eq_one_f2 (hall1 U.1 U.2)
      choose vec hvec using hex_vec
      have hvec_inj : Function.Injective vec := by
        intro U₁ U₂ heq
        apply Subtype.ext
        apply Subtype.ext
        rw [(hvec U₁).2, (hvec U₂).2, heq]
      let S : Finset (Fin 4 → ZMod 2) := Finset.univ.map ⟨vec, hvec_inj⟩
      have hS0 : ∀ v ∈ S, v ≠ 0 := by
        intro v hv
        simp only [S, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hv
        obtain ⟨U, rfl⟩ := hv
        exact (hvec U).1
      have hSorth : (S : Set (Fin 4 → ZMod 2)).Pairwise fun u v ↦ u ⬝ᵥ v = 0 := by
        intro u hu v hv huv
        simp only [S, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
          Function.Embedding.coeFn_mk] at hu hv
        obtain ⟨U₁, rfl⟩ := hu
        obtain ⟨U₂, rfl⟩ := hv
        have hne : U₁.1 ≠ U₂.1 := fun h ↦ huv (congrArg vec (Subtype.ext h))
        have hadj := (hC.isClique U₁.2 U₂.2 hne).2
        rw [(hvec U₁).2, (hvec U₂).2] at hadj
        simpa only [dotProduct_comm] using
          Submodule.mem_euclideanDual.mp
            (hadj (Submodule.mem_span_singleton_self (vec U₁)))
            (vec U₂) (Submodule.mem_span_singleton_self (vec U₂))
      have hcard_eq : C.card = S.card := by
        simp [S]
      rw [hcard_eq]
      exact card_le_four_of_pairwise_dotProduct_eq_zero hS0 hSorth
    · push Not at hall1
      obtain ⟨U, hU, hdim_ne1⟩ := hall1
      have hpos : 1 ≤ Module.finrank (ZMod 2) U.1 :=
        Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp U.2)
      have hle4 : Module.finrank (ZMod 2) U.1 ≤ 4 := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le U.1
      have hcases :
          Module.finrank (ZMod 2) U.1 = 2 ∨ Module.finrank (ZMod 2) U.1 = 3 ∨
            Module.finrank (ZMod 2) U.1 = 4 := by omega
      rcases hcases with h2 | h3 | h4
      · exact card_le_four_of_isClique_of_mem_finrank_two hC.isClique hU h2
      · have hb := card_le_one_add_sum_qBinom_of_isClique_nonzeroSubspaceOrthogGraph hC.isClique hU
        rw [h3] at hb
        have hval : (1 + ∑ j ∈ Finset.Icc 1 (4 - 3), qBinom 2 (4 - 3) j) = 2 := by decide
        omega
      · have hb := card_le_one_add_sum_qBinom_of_isClique_nonzeroSubspaceOrthogGraph hC.isClique hU
        rw [h4] at hb
        have hval : (1 + ∑ j ∈ Finset.Icc 1 (4 - 4), qBinom 2 (4 - 4) j) = 1 := by decide
        omega
  · have hlow := max_le_cliqueNum_nonzeroSubspaceOrthogGraph 4
    exact (le_max_left 4 _).trans hlow

end FourDimClique

end Papers.arxiv_2609_22769
