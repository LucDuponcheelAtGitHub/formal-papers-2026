module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Nikandish,
   "Annihilating-Ideal Graphs and Orthogonality Graphs over F_2", arXiv:2609.22769 (v2),
   https://arxiv.org/abs/2609.22769. Original paper copyright (c) 2026 R. Nikandish,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2609_22769.AnnihilatingIdealGraph
public import Papers.arxiv_2609_22769.NikandishRing
public import Papers.arxiv_2609_22769.OrthogonalityGraph

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Papers.arxiv_2609_22769.CounterexampleFour

/-!
# Small-Dimension Orthogonality and Annihilating-Ideal Graph Invariants

This module formalizes the small-dimension computations and structural constructions from
Section 4 (`lines 800–886`) of R. Nikandish, *Annihilating-Ideal Graphs and Orthogonality Graphs
over $\mathbb{F}_2$* (`arXiv:2609.22769v2`, proved in `namespace Papers.arxiv_2609_22769` under
standard Lean axioms), covering ring orders, Gaussian $2$-binomial vertex counts for
$n \in \{1, 2, 3, 5, 6, 7\}$, exact clique and chromatic numbers and weak perfection for
$n \in \{1, 2, 3\}$, and the totally isotropic / dual-augmented clique constructions determining
$\omega(\mathcal{O}_6^*) = 15$ and $\omega(\mathcal{O}_7^*) = 16$.

## Main declarations

- `NikandishRing.card_one`, `NikandishRing.card_two`, `NikandishRing.card_three`,
  `NikandishRing.card_five`, `NikandishRing.card_six`, `NikandishRing.card_seven`: ring orders
  $|R_n| = 2^{n+2} \in \{8, 16, 32, 128, 256, 512\}$.
- `natCard_nonzero_submodule_f2_one`, `natCard_nonzero_submodule_f2_two`,
  `natCard_nonzero_submodule_f2_three`, `natCard_nonzero_submodule_f2_five`,
  `natCard_nonzero_submodule_f2_six`, `natCard_nonzero_submodule_f2_seven`,
  `natCard_submodule_f2_one`, `natCard_submodule_f2_two`, `natCard_submodule_f2_three`,
  `natCard_submodule_f2_five`, `natCard_submodule_f2_six`, `natCard_submodule_f2_seven`,
  `NikandishRing.natCard_annihilatingIdeal_one`, `NikandishRing.natCard_annihilatingIdeal_two`,
  `NikandishRing.natCard_annihilatingIdeal_three`,
  `NikandishRing.natCard_annihilatingIdeal_five`, `NikandishRing.natCard_annihilatingIdeal_six`,
  `NikandishRing.natCard_annihilatingIdeal_seven`: vertex counts $N_n$ and
  $|V(\mathbb{AG}(R_n))|$ for $n \in \{1, 2, 3, 5, 6, 7\}$.
- `cliqueNum_nonzeroSubspaceOrthogGraph_one`, `cliqueNum_nonzeroSubspaceOrthogGraph_two`,
  `cliqueNum_nonzeroSubspaceOrthogGraph_three`, `chromaticNumber_nonzeroSubspaceOrthogGraph_one`,
  `chromaticNumber_nonzeroSubspaceOrthogGraph_two`,
  `chromaticNumber_nonzeroSubspaceOrthogGraph_three`,
  `isWeaklyPerfect_nonzeroSubspaceOrthogGraph_one`,
  `isWeaklyPerfect_nonzeroSubspaceOrthogGraph_two`,
  `isWeaklyPerfect_nonzeroSubspaceOrthogGraph_three`,
  `NikandishRing.cliqueNum_annihilatingIdealGraph_one`,
  `NikandishRing.cliqueNum_annihilatingIdealGraph_two`,
  `NikandishRing.cliqueNum_annihilatingIdealGraph_three`,
  `NikandishRing.chromaticNumber_annihilatingIdealGraph_one`,
  `NikandishRing.chromaticNumber_annihilatingIdealGraph_two`,
  `NikandishRing.chromaticNumber_annihilatingIdealGraph_three`,
  `NikandishRing.isWeaklyPerfect_annihilatingIdealGraph_one`,
  `NikandishRing.isWeaklyPerfect_annihilatingIdealGraph_two`,
  `NikandishRing.isWeaklyPerfect_annihilatingIdealGraph_three`: exact invariants and weak
  perfection for $n \in \{1, 2, 3\}$.
- `isSelfDual_pairedIsotropicSubspace_six`,
  `exists_isNClique_fifteen_nonzeroSubspaceOrthogGraph_six`,
  `cliqueNum_nonzeroSubspaceOrthogGraph_six`, `NikandishRing.cliqueNum_annihilatingIdealGraph_six`,
  `finrank_euclideanDual_pairedIsotropicSubspace_seven`,
  `exists_isNClique_sixteen_nonzeroSubspaceOrthogGraph_seven`,
  `cliqueNum_nonzeroSubspaceOrthogGraph_seven`,
  `NikandishRing.cliqueNum_annihilatingIdealGraph_seven`: exact clique constructions and values for
  $n = 6$ and $n = 7$.

## Source correspondence

- `counter_example.tex` (`arXiv:2609.22769v2`, Section 4):
  - Tables  and  (`lines 804–848`): ring orders, vertex
    counts, and exact invariants for $n \in \{1, 2, 3\}$ (`n = 5` invariants are formalized in
    `DimensionFive.lean`).
  - Six- and seven-dimensional clique constructions (`lines 821–822`, `842–843`, `863–886`):
    `isSelfDual_pairedIsotropicSubspace_six`, `cliqueNum_nonzeroSubspaceOrthogGraph_six`,
    `finrank_euclideanDual_pairedIsotropicSubspace_seven`,
    `cliqueNum_nonzeroSubspaceOrthogGraph_seven`.
-/

public section

namespace Papers.arxiv_2609_22769

/-! ### 1. Private Bridge and Gaussian Binomial Helpers -/

section PrivateHelpers

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide
private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

private lemma cliqueNum_nonzeroSubspaceOrthogGraph_le_of_bound {n B : ℕ}
    (hbound : ∀ t ≤ n / 2, (n - 2 * t) + ∑ j ∈ Finset.Icc 1 t, qBinom 2 t j ≤ B) :
    (nonzeroSubspaceOrthogGraph n).cliqueNum ≤ B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hC⟩ := (nonzeroSubspaceOrthogGraph n).exists_isNClique_cliqueNum
  obtain ⟨t, ht, hcard⟩ :=
    exists_le_half_and_card_le_of_isClique_nonzeroSubspaceOrthogGraph hC.isClique
  exact hC.card_eq ▸ hcard.trans (hbound t ht)

private lemma chromaticNumber_nonzeroSubspaceOrthogGraph_eq_of_colorable {n k : ℕ}
    (hclique : (nonzeroSubspaceOrthogGraph n).cliqueNum = k)
    (hcol : (nonzeroSubspaceOrthogGraph n).Colorable k) :
    (nonzeroSubspaceOrthogGraph n).chromaticNumber = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine le_antisymm hcol.chromaticNumber_le ?_
  have hle := (nonzeroSubspaceOrthogGraph n).cliqueNum_le_chromaticNumber
  rwa [hclique] at hle

private lemma sum_icc_qBinom_zero : ∑ j ∈ Finset.Icc 1 0, qBinom 2 0 j = 0 := by simp
private lemma sum_icc_qBinom_one : ∑ j ∈ Finset.Icc 1 1, qBinom 2 1 j = 1 := by
  have h : Finset.Icc 1 1 = {1} := rfl; rw [h, Finset.sum_singleton]; decide
private lemma sum_icc_qBinom_two : ∑ j ∈ Finset.Icc 1 2, qBinom 2 2 j = 4 := by
  have h : Finset.Icc 1 2 = {1, 2} := rfl
  rw [h]; simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]; decide
private lemma sum_icc_qBinom_three : ∑ j ∈ Finset.Icc 1 3, qBinom 2 3 j = 15 := by
  have h : Finset.Icc 1 3 = {1, 2, 3} := rfl
  rw [h]; simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]; decide
private lemma sum_icc_qBinom_five : ∑ j ∈ Finset.Icc 1 5, qBinom 2 5 j = 373 := by
  have h : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := rfl
  rw [h]; simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]; decide
private lemma sum_icc_qBinom_six : ∑ j ∈ Finset.Icc 1 6, qBinom 2 6 j = 2824 := by
  have h : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := rfl
  rw [h]; simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]; decide
private lemma sum_icc_qBinom_seven : ∑ j ∈ Finset.Icc 1 7, qBinom 2 7 j = 29211 := by
  have h : Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := rfl
  rw [h]; simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]; decide

private lemma sum_range_succ_qBinom (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), qBinom 2 n k = 1 + ∑ k ∈ Finset.Icc 1 n, qBinom 2 n k := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n), qBinom_zero_right]
  rfl

private lemma card_filter_nonzero_le_eq_sum {n : ℕ}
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

end PrivateHelpers

/-! ### 2. Ring Orders and Vertex Counts for $n \in \{1, 2, 3, 5, 6, 7\}$ -/

section SmallCounts

/-- The number of nonzero subspaces of $\mathbb{F}_2^1$ ($N_1$) is $1$. -/
theorem natCard_nonzero_submodule_f2_one :
    Nat.card {U : Submodule (ZMod 2) (Fin 1 → ZMod 2) // U ≠ ⊥} = 1 := by
  rw [natCard_nonzero_submodule_f2, sum_icc_qBinom_one]

/-- The number of nonzero subspaces of $\mathbb{F}_2^2$ ($N_2$) is $4$. -/
theorem natCard_nonzero_submodule_f2_two :
    Nat.card {U : Submodule (ZMod 2) (Fin 2 → ZMod 2) // U ≠ ⊥} = 4 := by
  rw [natCard_nonzero_submodule_f2, sum_icc_qBinom_two]

/-- The number of nonzero subspaces of $\mathbb{F}_2^3$ ($N_3$) is $15$. -/
theorem natCard_nonzero_submodule_f2_three :
    Nat.card {U : Submodule (ZMod 2) (Fin 3 → ZMod 2) // U ≠ ⊥} = 15 := by
  rw [natCard_nonzero_submodule_f2, sum_icc_qBinom_three]

/-- The number of nonzero subspaces of $\mathbb{F}_2^5$ ($N_5$) is $373$. -/
theorem natCard_nonzero_submodule_f2_five :
    Nat.card {U : Submodule (ZMod 2) (Fin 5 → ZMod 2) // U ≠ ⊥} = 373 := by
  rw [natCard_nonzero_submodule_f2, sum_icc_qBinom_five]

/-- The number of nonzero subspaces of $\mathbb{F}_2^6$ ($N_6$) is $2824$. -/
theorem natCard_nonzero_submodule_f2_six :
    Nat.card {U : Submodule (ZMod 2) (Fin 6 → ZMod 2) // U ≠ ⊥} = 2824 := by
  rw [natCard_nonzero_submodule_f2, sum_icc_qBinom_six]

/-- The number of nonzero subspaces of $\mathbb{F}_2^7$ ($N_7$) is $29211$. -/
theorem natCard_nonzero_submodule_f2_seven :
    Nat.card {U : Submodule (ZMod 2) (Fin 7 → ZMod 2) // U ≠ ⊥} = 29211 := by
  rw [natCard_nonzero_submodule_f2, sum_icc_qBinom_seven]

/-- The total number of subspaces of $\mathbb{F}_2^1$ is $2$. -/
theorem natCard_submodule_f2_one : Nat.card (Submodule (ZMod 2) (Fin 1 → ZMod 2)) = 2 := by
  rw [natCard_submodule_f2, sum_range_succ_qBinom, sum_icc_qBinom_one]

/-- The total number of subspaces of $\mathbb{F}_2^2$ is $5$. -/
theorem natCard_submodule_f2_two : Nat.card (Submodule (ZMod 2) (Fin 2 → ZMod 2)) = 5 := by
  rw [natCard_submodule_f2, sum_range_succ_qBinom, sum_icc_qBinom_two]

/-- The total number of subspaces of $\mathbb{F}_2^3$ is $16$. -/
theorem natCard_submodule_f2_three : Nat.card (Submodule (ZMod 2) (Fin 3 → ZMod 2)) = 16 := by
  rw [natCard_submodule_f2, sum_range_succ_qBinom, sum_icc_qBinom_three]

/-- The total number of subspaces of $\mathbb{F}_2^5$ is $374$. -/
theorem natCard_submodule_f2_five : Nat.card (Submodule (ZMod 2) (Fin 5 → ZMod 2)) = 374 := by
  rw [natCard_submodule_f2, sum_range_succ_qBinom, sum_icc_qBinom_five]

/-- The total number of subspaces of $\mathbb{F}_2^6$ is $2825$. -/
theorem natCard_submodule_f2_six : Nat.card (Submodule (ZMod 2) (Fin 6 → ZMod 2)) = 2825 := by
  rw [natCard_submodule_f2, sum_range_succ_qBinom, sum_icc_qBinom_six]

/-- The total number of subspaces of $\mathbb{F}_2^7$ is $29212$. -/
theorem natCard_submodule_f2_seven : Nat.card (Submodule (ZMod 2) (Fin 7 → ZMod 2)) = 29212 := by
  rw [natCard_submodule_f2, sum_range_succ_qBinom, sum_icc_qBinom_seven]

namespace NikandishRing

/-- The ring `NikandishRing 1` has order $8$. -/
theorem card_one : Fintype.card (NikandishRing 1) = 8 := by rw [card_eq]; rfl

/-- The ring `NikandishRing 2` has order $16$. -/
theorem card_two : Fintype.card (NikandishRing 2) = 16 := by rw [card_eq]; rfl

/-- The ring `NikandishRing 3` has order $32$. -/
theorem card_three : Fintype.card (NikandishRing 3) = 32 := by rw [card_eq]; rfl

/-- The ring `NikandishRing 5` has order $128$. -/
theorem card_five : Fintype.card (NikandishRing 5) = 128 := by rw [card_eq]; rfl

/-- The ring `NikandishRing 6` has order $256$. -/
theorem card_six : Fintype.card (NikandishRing 6) = 256 := by rw [card_eq]; rfl

/-- The ring `NikandishRing 7` has order $512$. -/
theorem card_seven : Fintype.card (NikandishRing 7) = 512 := by rw [card_eq]; rfl

/-- The annihilating-ideal graph $\mathbb{AG}(R_1)$ has $2$ vertices. -/
theorem natCard_annihilatingIdeal_one :
    Nat.card (CommRing.annihilatingNonzeroProperIdeals (NikandishRing 1)) = 2 := by
  rw [natCard_annihilatingIdeal_eq_sum_qBinom, sum_range_succ_qBinom, sum_icc_qBinom_one]

/-- The annihilating-ideal graph $\mathbb{AG}(R_2)$ has $5$ vertices. -/
theorem natCard_annihilatingIdeal_two :
    Nat.card (CommRing.annihilatingNonzeroProperIdeals (NikandishRing 2)) = 5 := by
  rw [natCard_annihilatingIdeal_eq_sum_qBinom, sum_range_succ_qBinom, sum_icc_qBinom_two]

/-- The annihilating-ideal graph $\mathbb{AG}(R_3)$ has $16$ vertices. -/
theorem natCard_annihilatingIdeal_three :
    Nat.card (CommRing.annihilatingNonzeroProperIdeals (NikandishRing 3)) = 16 := by
  rw [natCard_annihilatingIdeal_eq_sum_qBinom, sum_range_succ_qBinom, sum_icc_qBinom_three]

/-- The annihilating-ideal graph $\mathbb{AG}(R_5)$ has $374$ vertices. -/
theorem natCard_annihilatingIdeal_five :
    Nat.card (CommRing.annihilatingNonzeroProperIdeals (NikandishRing 5)) = 374 := by
  rw [natCard_annihilatingIdeal_eq_sum_qBinom, sum_range_succ_qBinom, sum_icc_qBinom_five]

/-- The annihilating-ideal graph $\mathbb{AG}(R_6)$ has $2825$ vertices. -/
theorem natCard_annihilatingIdeal_six :
    Nat.card (CommRing.annihilatingNonzeroProperIdeals (NikandishRing 6)) = 2825 := by
  rw [natCard_annihilatingIdeal_eq_sum_qBinom, sum_range_succ_qBinom, sum_icc_qBinom_six]

/-- The annihilating-ideal graph $\mathbb{AG}(R_7)$ has $29212$ vertices. -/
theorem natCard_annihilatingIdeal_seven :
    Nat.card (CommRing.annihilatingNonzeroProperIdeals (NikandishRing 7)) = 29212 := by
  rw [natCard_annihilatingIdeal_eq_sum_qBinom, sum_range_succ_qBinom, sum_icc_qBinom_seven]

end NikandishRing

end SmallCounts

/-! ### 3. Exact Invariants and Weak Perfection for $n \in \{1, 2, 3\}$ -/

section DimensionsOneToThree

/-- The reduced subspace orthogonality graph $\mathcal{O}_1^*$ has clique number $1$. -/
theorem cliqueNum_nonzeroSubspaceOrthogGraph_one :
    (nonzeroSubspaceOrthogGraph 1).cliqueNum = 1 := by
  apply le_antisymm
  · refine cliqueNum_nonzeroSubspaceOrthogGraph_le_of_bound fun t ht ↦ ?_
    obtain rfl : t = 0 := by omega
    rw [sum_icc_qBinom_zero]
  · exact (le_max_left 1 _).trans (max_le_cliqueNum_nonzeroSubspaceOrthogGraph 1)

/-- The reduced subspace orthogonality graph $\mathcal{O}_2^*$ has clique number $2$. -/
theorem cliqueNum_nonzeroSubspaceOrthogGraph_two :
    (nonzeroSubspaceOrthogGraph 2).cliqueNum = 2 := by
  apply le_antisymm
  · refine cliqueNum_nonzeroSubspaceOrthogGraph_le_of_bound fun t ht ↦ ?_
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · rw [sum_icc_qBinom_zero]
    · rw [sum_icc_qBinom_one]; omega
  · exact (le_max_left 2 _).trans (max_le_cliqueNum_nonzeroSubspaceOrthogGraph 2)

/-- The reduced subspace orthogonality graph $\mathcal{O}_3^*$ has clique number $3$. -/
theorem cliqueNum_nonzeroSubspaceOrthogGraph_three :
    (nonzeroSubspaceOrthogGraph 3).cliqueNum = 3 := by
  apply le_antisymm
  · refine cliqueNum_nonzeroSubspaceOrthogGraph_le_of_bound fun t ht ↦ ?_
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · rw [sum_icc_qBinom_zero]
    · rw [sum_icc_qBinom_one]; omega
  · exact (le_max_left 3 _).trans (max_le_cliqueNum_nonzeroSubspaceOrthogGraph 3)

private lemma colorable_one_nonzeroSubspaceOrthogGraph_one :
    (nonzeroSubspaceOrthogGraph 1).Colorable 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsub : Subsingleton {U : Submodule (ZMod 2) (Fin 1 → ZMod 2) // U ≠ ⊥} :=
    Finite.card_le_one_iff_subsingleton.mp natCard_nonzero_submodule_f2_one.le
  exact ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0)
    fun {U W} hadj ↦ False.elim (hadj.1 (Subsingleton.elim U W))⟩

private lemma not_orth2 {U W : Submodule (ZMod 2) (Fin 2 → ZMod 2)}
    (horth : U ≤ W.euclideanDual) {u w : Fin 2 → ZMod 2} (hu : u ∈ U) (hw : w ∈ W)
    (hdot : w 0 * u 0 + w 1 * u 1 = 1) : False := by
  have h0 := Submodule.mem_euclideanDual.mp (horth hu) w hw
  rw [dotProduct, Fin.sum_univ_two, hdot] at h0
  exact one_ne_zero h0

private lemma not_orth3 {U W : Submodule (ZMod 2) (Fin 3 → ZMod 2)}
    (horth : U ≤ W.euclideanDual) {u w : Fin 3 → ZMod 2} (hu : u ∈ U) (hw : w ∈ W)
    (hdot : w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 1) : False := by
  have h0 := Submodule.mem_euclideanDual.mp (horth hu) w hw
  rw [dotProduct, Fin.sum_univ_three, hdot] at h0
  exact one_ne_zero h0

private lemma eq_span_11_of_notMem_axes {U : Submodule (ZMod 2) (Fin 2 → ZMod 2)}
    (hne : U ≠ ⊥) (h10 : (![1, 0] : Fin 2 → ZMod 2) ∉ U)
    (h01 : (![0, 1] : Fin 2 → ZMod 2) ∉ U) :
    U = (ZMod 2 ∙ (![1, 1] : Fin 2 → ZMod 2)) := by
  have hle : U ≤ (ZMod 2 ∙ (![1, 1] : Fin 2 → ZMod 2)) := by
    intro v hv
    rw [Submodule.mem_span_singleton]
    rcases zmod2_cases (v 0) with hv0 | hv0 <;> rcases zmod2_cases (v 1) with hv1 | hv1
    · refine ⟨0, ?_⟩; ext i; rcases fin2_cases i with rfl | rfl <;> simp [hv0, hv1]
    · exact False.elim (h01 (by
        convert hv; ext i; rcases fin2_cases i with rfl | rfl <;> simp [hv0, hv1]))
    · exact False.elim (h10 (by
        convert hv; ext i; rcases fin2_cases i with rfl | rfl <;> simp [hv0, hv1]))
    · refine ⟨1, ?_⟩; ext i; rcases fin2_cases i with rfl | rfl <;> simp [hv0, hv1]
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hle huU)
  rcases zmod2_cases c with rfl | rfl
  · exact False.elim (hu0 (zero_smul _ _))
  · rw [one_smul] at huU
    exact le_antisymm hle ((Submodule.span_singleton_le_iff_mem _ _).mpr huU)

private lemma colorable_two_nonzeroSubspaceOrthogGraph_two :
    (nonzeroSubspaceOrthogGraph 2).Colorable 2 := by
  classical
  refine ⟨SimpleGraph.Coloring.mk
    (fun U ↦ if (![1, 0] : Fin 2 → ZMod 2) ∈ U.1 then 0 else 1) ?_⟩
  intro U W hadj
  rcases nonzeroSubspaceOrthogGraph_adj.mp hadj with ⟨hne, horth⟩
  by_cases hU : (![1, 0] : Fin 2 → ZMod 2) ∈ U.1 <;>
    by_cases hW : (![1, 0] : Fin 2 → ZMod 2) ∈ W.1
  · exact False.elim (not_orth2 horth hU hW rfl)
  · simp [hU, hW]
  · simp [hU, hW]
  · exfalso
    by_cases hU01 : (![0, 1] : Fin 2 → ZMod 2) ∈ U.1
    · by_cases hW01 : (![0, 1] : Fin 2 → ZMod 2) ∈ W.1
      · exact not_orth2 horth hU01 hW01 rfl
      · exact not_orth2 horth hU01
          (eq_span_11_of_notMem_axes W.2 hW hW01 ▸ Submodule.mem_span_singleton_self _) rfl
    · have hUeq := eq_span_11_of_notMem_axes U.2 hU hU01
      by_cases hW01 : (![0, 1] : Fin 2 → ZMod 2) ∈ W.1
      · exact not_orth2 horth (hUeq ▸ Submodule.mem_span_singleton_self _) hW01 rfl
      · exact hne (Subtype.ext (hUeq.trans (eq_span_11_of_notMem_axes W.2 hW hW01).symm))

private lemma vec3_cases (v : Fin 3 → ZMod 2) :
    v = 0 ∨ v = ![0, 0, 1] ∨ v = ![0, 1, 0] ∨ v = ![1, 0, 0] ∨ v = ![1, 1, 1] ∨
      v = ![0, 1, 1] ∨ v = ![1, 1, 0] ∨ v = ![1, 0, 1] := by
  rcases zmod2_cases (v 0) with h0 | h0 <;> rcases zmod2_cases (v 1) with h1 | h1 <;>
    rcases zmod2_cases (v 2) with h2 | h2
  · left; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
  · right; left; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
  · right; right; left; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
  · right; right; right; right; right; left
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
  · right; right; right; left; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
  · right; right; right; right; right; right; right
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
  · right; right; right; right; right; right; left
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption
  · right; right; right; right; left
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;> assumption

private noncomputable def colorThreeFun
    (U : {U : Submodule (ZMod 2) (Fin 3 → ZMod 2) // U ≠ ⊥}) : Fin 3 := by
  classical
  exact
    if (![0, 0, 1] : Fin 3 → ZMod 2) ∈ U.1 then 0
    else if (![0, 1, 0] : Fin 3 → ZMod 2) ∈ U.1 then 1
    else if (![1, 0, 0] : Fin 3 → ZMod 2) ∈ U.1 then 2
    else if (![1, 1, 1] : Fin 3 → ZMod 2) ∈ U.1 then 0
    else if (![0, 1, 1] : Fin 3 → ZMod 2) ∈ U.1 ∨ (![1, 1, 0] : Fin 3 → ZMod 2) ∈ U.1 then 1
    else 2

private lemma eq_span_of_even_unique3 {U : Submodule (ZMod 2) (Fin 3 → ZMod 2)}
    (h1 : (![0, 0, 1] : Fin 3 → ZMod 2) ∉ U) (h2 : (![0, 1, 0] : Fin 3 → ZMod 2) ∉ U)
    (h3 : (![1, 0, 0] : Fin 3 → ZMod 2) ∉ U) (h4 : (![1, 1, 1] : Fin 3 → ZMod 2) ∉ U)
    {w : Fin 3 → ZMod 2} (hw : w ∈ U)
    (h011 : (![0, 1, 1] : Fin 3 → ZMod 2) ≠ w → ![0, 1, 1] ∉ U)
    (h110 : (![1, 1, 0] : Fin 3 → ZMod 2) ≠ w → ![1, 1, 0] ∉ U)
    (h101 : (![1, 0, 1] : Fin 3 → ZMod 2) ≠ w → ![1, 0, 1] ∉ U) :
    U = (ZMod 2 ∙ w) := by
  classical
  refine le_antisymm (fun v hv ↦ Submodule.mem_span_singleton.mpr ?_)
    ((Submodule.span_singleton_le_iff_mem w U).mpr hw)
  rcases vec3_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, zero_smul _ _⟩
  · exact False.elim (h1 hv)
  · exact False.elim (h2 hv)
  · exact False.elim (h3 hv)
  · exact False.elim (h4 hv)
  · exact if heq : ![0, 1, 1] = w then ⟨1, (one_smul _ w).trans heq.symm⟩
      else False.elim (h011 heq hv)
  · exact if heq : ![1, 1, 0] = w then ⟨1, (one_smul _ w).trans heq.symm⟩
      else False.elim (h110 heq hv)
  · exact if heq : ![1, 0, 1] = w then ⟨1, (one_smul _ w).trans heq.symm⟩
      else False.elim (h101 heq hv)

private lemma colorThreeFun_spec (U : {U : Submodule (ZMod 2) (Fin 3 → ZMod 2) // U ≠ ⊥}) :
    (colorThreeFun U = 0 →
      (![0, 0, 1] : Fin 3 → ZMod 2) ∈ U.1 ∨ (![1, 1, 1] : Fin 3 → ZMod 2) ∈ U.1) ∧
    (colorThreeFun U = 1 →
      (![0, 1, 0] : Fin 3 → ZMod 2) ∈ U.1 ∨
        ((![0, 0, 1] : Fin 3 → ZMod 2) ∉ U.1 ∧ (![0, 1, 0] : Fin 3 → ZMod 2) ∉ U.1 ∧
          (![1, 0, 0] : Fin 3 → ZMod 2) ∉ U.1 ∧ (![1, 1, 1] : Fin 3 → ZMod 2) ∉ U.1 ∧
          ((![0, 1, 1] : Fin 3 → ZMod 2) ∈ U.1 ∨ (![1, 1, 0] : Fin 3 → ZMod 2) ∈ U.1))) ∧
    (colorThreeFun U = 2 →
      (![1, 0, 0] : Fin 3 → ZMod 2) ∈ U.1 ∨ U.1 = (ZMod 2 ∙ (![1, 0, 1] : Fin 3 → ZMod 2))) := by
  classical
  simp only [colorThreeFun]
  by_cases h1 : (![0, 0, 1] : Fin 3 → ZMod 2) ∈ U.1; · simp [h1]
  by_cases h2 : (![0, 1, 0] : Fin 3 → ZMod 2) ∈ U.1; · simp [h1, h2]
  by_cases h3 : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ U.1; · simp [h1, h2, h3]
  by_cases h4 : (![1, 1, 1] : Fin 3 → ZMod 2) ∈ U.1; · simp [h1, h2, h3, h4]
  by_cases h56 : (![0, 1, 1] : Fin 3 → ZMod 2) ∈ U.1 ∨ (![1, 1, 0] : Fin 3 → ZMod 2) ∈ U.1
  · simp [h1, h2, h3, h4, h56]
  · obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot U.2
    have hu101 : (![1, 0, 1] : Fin 3 → ZMod 2) ∈ U.1 := by
      rcases vec3_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hu0 rfl)
      · exact False.elim (h1 huU)
      · exact False.elim (h2 huU)
      · exact False.elim (h3 huU)
      · exact False.elim (h4 huU)
      · exact False.elim (h56 (Or.inl huU))
      · exact False.elim (h56 (Or.inr huU))
      · exact huU
    have heq := eq_span_of_even_unique3 h1 h2 h3 h4 hu101
      (fun _ h ↦ h56 (Or.inl h)) (fun _ h ↦ h56 (Or.inr h)) (fun hne ↦ False.elim (hne rfl))
    simp only [h1, h2, h3, h4, h56, ↓reduceIte]
    exact ⟨by decide, by decide, fun _ ↦ Or.inr heq⟩

private lemma colorable_three_nonzeroSubspaceOrthogGraph_three :
    (nonzeroSubspaceOrthogGraph 3).Colorable 3 := by
  refine ⟨SimpleGraph.Coloring.mk colorThreeFun ?_⟩
  intro U W hadj hc
  rcases nonzeroSubspaceOrthogGraph_adj.mp hadj with ⟨hne, horth⟩
  have hUs := colorThreeFun_spec U; have hWs := colorThreeFun_spec W
  rcases fin3_cases (colorThreeFun U) with hc0 | hc1 | hc2
  · rcases hUs.1 hc0 with hU0 | hU0 <;> rcases hWs.1 (hc ▸ hc0) with hW0 | hW0 <;>
      exact not_orth3 horth hU0 hW0 rfl
  · rcases hUs.2.1 hc1 with hU010 | ⟨hU1, hU2, hU3, hU4, hU56⟩ <;>
      rcases hWs.2.1 (hc ▸ hc1) with hW010 | ⟨hW1, hW2, hW3, hW4, hW56⟩
    · exact not_orth3 horth hU010 hW010 rfl
    · rcases hW56 with hW0 | hW0 <;> exact not_orth3 horth hU010 hW0 rfl
    · rcases hU56 with hU0 | hU0 <;> exact not_orth3 horth hU0 hW010 rfl
    · have hadd1 : (![0, 1, 1] : Fin 3 → ZMod 2) + ![1, 0, 1] = ![1, 1, 0] := by
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
      have hadd2 : (![1, 1, 0] : Fin 3 → ZMod 2) + ![1, 0, 1] = ![0, 1, 1] := by
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
      by_cases hU011 : (![0, 1, 1] : Fin 3 → ZMod 2) ∈ U.1 <;>
        by_cases hW110 : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ W.1
      · exact not_orth3 horth hU011 hW110 rfl
      · have hW011 := hW56.resolve_right hW110
        by_cases hU110 : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ U.1
        · exact not_orth3 horth hU110 hW011 rfl
        · have hUeq := eq_span_of_even_unique3 hU1 hU2 hU3 hU4 hU011 (fun h ↦ False.elim (h rfl))
            (fun _ ↦ hU110) (fun _ h ↦ hU110 (hadd1 ▸ U.1.add_mem hU011 h))
          have hWeq := eq_span_of_even_unique3 hW1 hW2 hW3 hW4 hW011 (fun h ↦ False.elim (h rfl))
            (fun _ ↦ hW110) (fun _ h ↦ hW110 (hadd1 ▸ W.1.add_mem hW011 h))
          exact hne (Subtype.ext (hUeq.trans hWeq.symm))
      · have hU110 := hU56.resolve_left hU011
        by_cases hW011 : (![0, 1, 1] : Fin 3 → ZMod 2) ∈ W.1
        · exact not_orth3 horth hU110 hW011 rfl
        · have hUeq := eq_span_of_even_unique3 hU1 hU2 hU3 hU4 hU110 (fun _ ↦ hU011)
            (fun h ↦ False.elim (h rfl)) (fun _ h ↦ hU011 (hadd2 ▸ U.1.add_mem hU110 h))
          have hWeq := eq_span_of_even_unique3 hW1 hW2 hW3 hW4 hW110 (fun _ ↦ hW011)
            (fun h ↦ False.elim (h rfl)) (fun _ h ↦ hW011 (hadd2 ▸ W.1.add_mem hW110 h))
          exact hne (Subtype.ext (hUeq.trans hWeq.symm))
      · exact not_orth3 horth (hU56.resolve_left hU011) (hW56.resolve_right hW110) rfl
  · rcases hUs.2.2 hc2 with hU100 | hUeq <;> rcases hWs.2.2 (hc ▸ hc2) with hW100 | hWeq
    · exact not_orth3 horth hU100 hW100 rfl
    · exact not_orth3 horth hU100 (hWeq ▸ Submodule.mem_span_singleton_self _) rfl
    · exact not_orth3 horth (hUeq ▸ Submodule.mem_span_singleton_self _) hW100 rfl
    · exact hne (Subtype.ext (hUeq.trans hWeq.symm))

/-- The reduced subspace orthogonality graph $\mathcal{O}_1^*$ has chromatic number $1$. -/
theorem chromaticNumber_nonzeroSubspaceOrthogGraph_one :
    (nonzeroSubspaceOrthogGraph 1).chromaticNumber = 1 :=
  chromaticNumber_nonzeroSubspaceOrthogGraph_eq_of_colorable
    cliqueNum_nonzeroSubspaceOrthogGraph_one colorable_one_nonzeroSubspaceOrthogGraph_one

/-- The reduced subspace orthogonality graph $\mathcal{O}_2^*$ has chromatic number $2$. -/
theorem chromaticNumber_nonzeroSubspaceOrthogGraph_two :
    (nonzeroSubspaceOrthogGraph 2).chromaticNumber = 2 :=
  chromaticNumber_nonzeroSubspaceOrthogGraph_eq_of_colorable
    cliqueNum_nonzeroSubspaceOrthogGraph_two colorable_two_nonzeroSubspaceOrthogGraph_two

/-- The reduced subspace orthogonality graph $\mathcal{O}_3^*$ has chromatic number $3$. -/
theorem chromaticNumber_nonzeroSubspaceOrthogGraph_three :
    (nonzeroSubspaceOrthogGraph 3).chromaticNumber = 3 :=
  chromaticNumber_nonzeroSubspaceOrthogGraph_eq_of_colorable
    cliqueNum_nonzeroSubspaceOrthogGraph_three colorable_three_nonzeroSubspaceOrthogGraph_three

/-- The reduced subspace orthogonality graph $\mathcal{O}_1^*$ is weakly perfect. -/
theorem isWeaklyPerfect_nonzeroSubspaceOrthogGraph_one :
    IsWeaklyPerfect (nonzeroSubspaceOrthogGraph 1) := by
  rw [isWeaklyPerfect_iff_eq_cliqueNum, chromaticNumber_nonzeroSubspaceOrthogGraph_one,
    cliqueNum_nonzeroSubspaceOrthogGraph_one, Nat.cast_one]

/-- The reduced subspace orthogonality graph $\mathcal{O}_2^*$ is weakly perfect. -/
theorem isWeaklyPerfect_nonzeroSubspaceOrthogGraph_two :
    IsWeaklyPerfect (nonzeroSubspaceOrthogGraph 2) := by
  rw [isWeaklyPerfect_iff_eq_cliqueNum, chromaticNumber_nonzeroSubspaceOrthogGraph_two,
    cliqueNum_nonzeroSubspaceOrthogGraph_two, Nat.cast_two]

/-- The reduced subspace orthogonality graph $\mathcal{O}_3^*$ is weakly perfect. -/
theorem isWeaklyPerfect_nonzeroSubspaceOrthogGraph_three :
    IsWeaklyPerfect (nonzeroSubspaceOrthogGraph 3) := by
  rw [isWeaklyPerfect_iff_eq_cliqueNum, chromaticNumber_nonzeroSubspaceOrthogGraph_three,
    cliqueNum_nonzeroSubspaceOrthogGraph_three]
  rfl

namespace NikandishRing

/-- The annihilating-ideal graph $\mathbb{AG}(R_1)$ has clique number $2$. -/
theorem cliqueNum_annihilatingIdealGraph_one :
    (annihilatingIdealGraph (NikandishRing 1)).cliqueNum = 2 := by
  rw [cliqueNum_annihilatingIdealGraph, cliqueNum_nonzeroSubspaceOrthogGraph_one]

/-- The annihilating-ideal graph $\mathbb{AG}(R_2)$ has clique number $3$. -/
theorem cliqueNum_annihilatingIdealGraph_two :
    (annihilatingIdealGraph (NikandishRing 2)).cliqueNum = 3 := by
  rw [cliqueNum_annihilatingIdealGraph, cliqueNum_nonzeroSubspaceOrthogGraph_two]

/-- The annihilating-ideal graph $\mathbb{AG}(R_3)$ has clique number $4$. -/
theorem cliqueNum_annihilatingIdealGraph_three :
    (annihilatingIdealGraph (NikandishRing 3)).cliqueNum = 4 := by
  rw [cliqueNum_annihilatingIdealGraph, cliqueNum_nonzeroSubspaceOrthogGraph_three]

/-- The annihilating-ideal graph $\mathbb{AG}(R_1)$ has chromatic number $2$. -/
theorem chromaticNumber_annihilatingIdealGraph_one :
    (annihilatingIdealGraph (NikandishRing 1)).chromaticNumber = 2 := by
  rw [chromaticNumber_annihilatingIdealGraph, chromaticNumber_nonzeroSubspaceOrthogGraph_one]
  rfl

/-- The annihilating-ideal graph $\mathbb{AG}(R_2)$ has chromatic number $3$. -/
theorem chromaticNumber_annihilatingIdealGraph_two :
    (annihilatingIdealGraph (NikandishRing 2)).chromaticNumber = 3 := by
  rw [chromaticNumber_annihilatingIdealGraph, chromaticNumber_nonzeroSubspaceOrthogGraph_two]
  rfl

/-- The annihilating-ideal graph $\mathbb{AG}(R_3)$ has chromatic number $4$. -/
theorem chromaticNumber_annihilatingIdealGraph_three :
    (annihilatingIdealGraph (NikandishRing 3)).chromaticNumber = 4 := by
  rw [chromaticNumber_annihilatingIdealGraph, chromaticNumber_nonzeroSubspaceOrthogGraph_three]
  rfl

/-- The annihilating-ideal graph $\mathbb{AG}(R_1)$ is weakly perfect. -/
theorem isWeaklyPerfect_annihilatingIdealGraph_one :
    IsWeaklyPerfect (annihilatingIdealGraph (NikandishRing 1)) :=
  (isWeaklyPerfect_annihilatingIdealGraph_iff 1).mpr isWeaklyPerfect_nonzeroSubspaceOrthogGraph_one

/-- The annihilating-ideal graph $\mathbb{AG}(R_2)$ is weakly perfect. -/
theorem isWeaklyPerfect_annihilatingIdealGraph_two :
    IsWeaklyPerfect (annihilatingIdealGraph (NikandishRing 2)) :=
  (isWeaklyPerfect_annihilatingIdealGraph_iff 2).mpr isWeaklyPerfect_nonzeroSubspaceOrthogGraph_two

/-- The annihilating-ideal graph $\mathbb{AG}(R_3)$ is weakly perfect. -/
theorem isWeaklyPerfect_annihilatingIdealGraph_three :
    IsWeaklyPerfect (annihilatingIdealGraph (NikandishRing 3)) :=
  (isWeaklyPerfect_annihilatingIdealGraph_iff 3).mpr
    isWeaklyPerfect_nonzeroSubspaceOrthogGraph_three

end NikandishRing

end DimensionsOneToThree

/-! ### 4. Clique Constructions and Exact Clique Numbers for $n = 6$ and $n = 7$ -/

section DimensionsSixAndSeven

/-- In $\mathbb{F}_2^6$, the $3$-dimensional paired isotropic subspace
`pairedIsotropicSubspace 6` ($\mathrm{span}\{e_0 + e_1, e_2 + e_3, e_4 + e_5\}$) is self-dual:
$T = T^\perp$. -/
theorem isSelfDual_pairedIsotropicSubspace_six :
    (pairedIsotropicSubspace 6).IsSelfDual := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (isSelfOrthogonal_pairedIsotropicSubspace 6).isSelfDual_of_card_le_two_mul_finrank ?_
  rw [finrank_pairedIsotropicSubspace, Fintype.card_fin]

/-- In $\mathbb{F}_2^7$, the Euclidean dual of the $3$-dimensional paired isotropic subspace
`pairedIsotropicSubspace 7` ($\mathrm{span}\{e_0 + e_1, e_2 + e_3, e_4 + e_5\}$) has dimension $4$.
-/
theorem finrank_euclideanDual_pairedIsotropicSubspace_seven :
    Module.finrank (ZMod 2) (pairedIsotropicSubspace 7).euclideanDual = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Submodule.finrank_add_finrank_euclideanDual (pairedIsotropicSubspace 7)
  rw [finrank_pairedIsotropicSubspace, Fintype.card_fin] at h
  omega

/-- The $15$ nonzero subspaces of the self-dual subspace `pairedIsotropicSubspace 6` form a
$15$-clique in $\mathcal{O}_6^*$. -/
theorem exists_isNClique_fifteen_nonzeroSubspaceOrthogGraph_six :
    ∃ C : Finset {U : Submodule (ZMod 2) (Fin 6 → ZMod 2) // U ≠ ⊥},
      (∀ W, W ∈ C ↔ W.1 ≤ pairedIsotropicSubspace 6) ∧
        (nonzeroSubspaceOrthogGraph 6).IsNClique 15 C := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  let C : Finset {U : Submodule (ZMod 2) (Fin 6 → ZMod 2) // U ≠ ⊥} :=
    Finset.univ.filter fun W ↦ W.1 ≤ pairedIsotropicSubspace 6
  refine ⟨C, fun W ↦ by simp [C], ⟨?_, ?_⟩⟩
  · refine (isClique_nonzero_le_of_isSelfOrthogonal
      (isSelfOrthogonal_pairedIsotropicSubspace 6)).subset fun W hW ↦ ?_
    simpa [C] using hW
  · rw [card_filter_nonzero_le_eq_sum, finrank_pairedIsotropicSubspace, sum_icc_qBinom_three]

/-- The reduced subspace orthogonality graph $\mathcal{O}_6^*$ has clique number $15$. -/
theorem cliqueNum_nonzeroSubspaceOrthogGraph_six :
    (nonzeroSubspaceOrthogGraph 6).cliqueNum = 15 := by
  apply le_antisymm
  · refine cliqueNum_nonzeroSubspaceOrthogGraph_le_of_bound fun t ht ↦ ?_
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · rw [sum_icc_qBinom_zero]; omega
    · rw [sum_icc_qBinom_one]; omega
    · rw [sum_icc_qBinom_two]; omega
    · rw [sum_icc_qBinom_three]
  · calc 15 = ∑ k ∈ Finset.Icc 1 (6 / 2), qBinom 2 (6 / 2) k := sum_icc_qBinom_three.symm
      _ ≤ max 6 (∑ k ∈ Finset.Icc 1 (6 / 2), qBinom 2 (6 / 2) k) := le_max_right _ _
      _ ≤ (nonzeroSubspaceOrthogGraph 6).cliqueNum := max_le_cliqueNum_nonzeroSubspaceOrthogGraph 6

/-- In $\mathcal{O}_7^*$, the $15$ nonzero subspaces of `pairedIsotropicSubspace 7` together with
its $4$-dimensional Euclidean dual `(pairedIsotropicSubspace 7).euclideanDual` form a $16$-clique.
-/
theorem exists_isNClique_sixteen_nonzeroSubspaceOrthogGraph_seven :
    ∃ C : Finset {U : Submodule (ZMod 2) (Fin 7 → ZMod 2) // U ≠ ⊥},
      (∀ W, W ∈ C ↔
        W.1 ≤ pairedIsotropicSubspace 7 ∨ W.1 = (pairedIsotropicSubspace 7).euclideanDual) ∧
        (nonzeroSubspaceOrthogGraph 7).IsNClique 16 C := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  let T := pairedIsotropicSubspace 7
  have hT_dim : Module.finrank (ZMod 2) T = 3 := finrank_pairedIsotropicSubspace 7
  have hdual_dim : Module.finrank (ZMod 2) T.euclideanDual = 4 :=
    finrank_euclideanDual_pairedIsotropicSubspace_seven
  let dualVert : {U : Submodule (ZMod 2) (Fin 7 → ZMod 2) // U ≠ ⊥} :=
    ⟨T.euclideanDual, mt Submodule.finrank_eq_zero.mpr (by omega)⟩
  let base : Finset {U : Submodule (ZMod 2) (Fin 7 → ZMod 2) // U ≠ ⊥} :=
    Finset.univ.filter fun W ↦ W.1 ≤ T
  have hdual_notMem : dualVert ∉ base := by
    simp only [base, Finset.mem_filter, Finset.mem_univ, true_and, dualVert]
    exact fun hle ↦ absurd (Submodule.finrank_mono hle) (by omega)
  let C := insert dualVert base
  refine ⟨C, fun W ↦ ?_, ⟨?_, ?_⟩⟩
  · simp only [C, base, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.ext_iff, dualVert]
    exact or_comm
  · intro U hU W hW hne
    rw [nonzeroSubspaceOrthogGraph_adj]
    refine ⟨hne, ?_⟩
    simp only [C, base, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and] at hU hW
    rcases hU with rfl | hU_le <;> rcases hW with rfl | hW_le
    · exact False.elim (hne rfl)
    · exact Submodule.le_euclideanDual_comm.mp
        (hW_le.trans (Submodule.euclideanDual_euclideanDual T).symm.le)
    · exact hU_le.trans (Submodule.euclideanDual_euclideanDual T).symm.le
    · exact hU_le.trans ((isSelfOrthogonal_pairedIsotropicSubspace 7).le_euclideanDual.trans
        (Submodule.euclideanDual_antitone hW_le))
  · rw [Finset.card_insert_of_notMem hdual_notMem, card_filter_nonzero_le_eq_sum, hT_dim,
      sum_icc_qBinom_three]

/-- The reduced subspace orthogonality graph $\mathcal{O}_7^*$ has clique number $16$. -/
theorem cliqueNum_nonzeroSubspaceOrthogGraph_seven :
    (nonzeroSubspaceOrthogGraph 7).cliqueNum = 16 := by
  apply le_antisymm
  · refine cliqueNum_nonzeroSubspaceOrthogGraph_le_of_bound fun t ht ↦ ?_
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · rw [sum_icc_qBinom_zero]; omega
    · rw [sum_icc_qBinom_one]; omega
    · rw [sum_icc_qBinom_two]; omega
    · rw [sum_icc_qBinom_three]
  · obtain ⟨C, _, hC⟩ := exists_isNClique_sixteen_nonzeroSubspaceOrthogGraph_seven
    exact hC.card_eq ▸ hC.isClique.card_le_cliqueNum

namespace NikandishRing

/-- The annihilating-ideal graph $\mathbb{AG}(R_6)$ has clique number $16$. -/
theorem cliqueNum_annihilatingIdealGraph_six :
    (annihilatingIdealGraph (NikandishRing 6)).cliqueNum = 16 := by
  rw [cliqueNum_annihilatingIdealGraph, cliqueNum_nonzeroSubspaceOrthogGraph_six]

/-- The annihilating-ideal graph $\mathbb{AG}(R_7)$ has clique number $17$. -/
theorem cliqueNum_annihilatingIdealGraph_seven :
    (annihilatingIdealGraph (NikandishRing 7)).cliqueNum = 17 := by
  rw [cliqueNum_annihilatingIdealGraph, cliqueNum_nonzeroSubspaceOrthogGraph_seven]

end NikandishRing

end DimensionsSixAndSeven

end Papers.arxiv_2609_22769
