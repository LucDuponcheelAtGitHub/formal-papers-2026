module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Tuzhilin, "A series of real
   networks invariants", arXiv:2601.02052 (v1), https://arxiv.org/abs/2601.02052. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02052.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Sequential Matrix Recurrence and Bipartite Analysis (`arXiv:2601.02052v2`)

Formalization of the sequential matrix algorithm in Section 2.2 of Mikhail Tuzhilin,
*"A series of real networks invariants"* (`arXiv:2601.02052v2`), together with an exact
correction and characterization of Step 2.

## Main declarations

- `Papers.arxiv_2601_02052.neighborhoodCharMatrix`: the $j$-neighborhood indicator matrix
  $\chi^j \in \mathbb{N}^{V \times V}$, together with symmetry (`neighborhoodCharMatrix_isSymm`),
  Step 1 initialization (`neighborhoodCharMatrix_zero`: $\chi^0 = I$,
  `neighborhoodCharMatrix_one`: $\chi^1 = A$), Step 3 row sums
  (`sum_neighborhoodCharMatrix_row`), and Laplacian product identities
  (`lapMatrix_mul_neighborhoodCharMatrix_apply`,
  `lapMatrix_mul_eq_degMatrix_mul_sub_adjMatrix_mul`).
- `Papers.arxiv_2601_02052.neighborhoodCharMatrix_succ_succ`: the exact 3-term matrix recurrence
  $\chi^{j+2}_{i,k} = \mathbf{1}_{(A \chi^{j+1})_{i,k} > 0 \;\wedge\; \chi^{j+1}_{i,k} = 0
  \;\wedge\; \chi^j_{i,k} = 0}$ valid for every simple graph $G$.
- `Papers.arxiv_2601_02052.boolXor`,
  `Papers.arxiv_2601_02052.boolXor_adjMatrix_mul_col_eq_neighborhoodCharMatrix_iff`,
  `Papers.arxiv_2601_02052.boolXor_adjMatrix_mul_eq_neighborhoodCharMatrix_iff`, and
  `Papers.arxiv_2601_02052.IsBipartite.boolXor_adjMatrix_mul_col_eq_neighborhoodCharMatrix_iff`:
  necessary and sufficient graph-theoretic conditions for the paper's `xor` update
  $\chi^{j+2} = \mathrm{xor}(A \chi^{j+1}, \chi^j)$ (equivalently $\chi^j = \mathrm{xor}(A
  \chi^{j-1},
  \chi^{j-2})$ for $j \ge 2$).
- `Papers.arxiv_2601_02052.not_boolXor_recurrence_completeGraph_fin_three` and
  `Papers.arxiv_2601_02052.not_boolXor_recurrence_completeGraph_fin_two`: explicit finite
  counterexamples on $K_3$ (intra-layer edge obstruction) and $K_2$ (bipartite terminal-layer
  re-activation obstruction).
- `Papers.arxiv_2601_02052.cycleGraph_four_xor_witness`: positive witness on the 4-cycle $C_4$
  showing that $\chi^2 = \mathrm{xor}(A \chi^1, \chi^0)$ holds across all entries.

## Source correspondence

- `main.tex` (Section 2.2, lines 161--171): Steps 1--3 of the
  sequential matrix algorithm for $\chi^j$ and $\xi^j_i$, and the remark on reusing
  $A \chi^{j-1}$ from $L \chi^{j-1} = D \chi^{j-1} - A \chi^{j-1}$.

## Formalization Notes

Step 2 in `main.tex` (line 166) writes
$\chi^j = \mathrm{xor}(A \chi^{j-1}, \chi^{j-2})$, which omits the condition $\chi^{j-1}_{i,k} = 0$.
Consequently it fails whenever $\mathcal{N}^{j-1}(i)$ contains an edge (e.g. $K_3$ at $j = 2$) or
when $\mathcal{N}^{j-1}(i) = \emptyset$ while $\mathcal{N}^{j-2}(i) \ne \emptyset$ (e.g. bipartite
$K_2$ at $j = 3$). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02052

open Matrix SimpleGraph

/-! ### 1. Neighborhood Indicator Matrices and Steps 1 and 3 -/

section IndicatorMatrices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The $j$-neighborhood indicator matrix $\chi^j \in \mathbb{N}^{V \times V}$ with $(i, k)$-entry
`1` if $k \in \mathcal{N}^j(i)$ and `0` otherwise (`main.tex`, Section 2.2, line 163). -/
noncomputable def neighborhoodCharMatrix (G : SimpleGraph V) (j : ℕ) : Matrix V V ℕ :=
  Matrix.of fun i k ↦ if k ∈ neighborhood G i j then 1 else 0

/-- Entrywise evaluation of `neighborhoodCharMatrix`. -/
@[simp, grind =] theorem neighborhoodCharMatrix_apply (G : SimpleGraph V) (j : ℕ) (i k : V) :
    neighborhoodCharMatrix G j i k = if k ∈ neighborhood G i j then 1 else 0 := by
  rw [neighborhoodCharMatrix]
  rfl

/-- The $j$-neighborhood indicator matrix $\chi^j$ is symmetric for every undirected graph `G` and
step `j`. -/
theorem neighborhoodCharMatrix_isSymm (G : SimpleGraph V) (j : ℕ) :
    (neighborhoodCharMatrix G j).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, neighborhoodCharMatrix_apply, mem_neighborhood_iff]
  rw [SimpleGraph.edist_comm]

/-- **Section 2.2 Step 1 (initialization)**: $\chi^0 = I$. -/
theorem neighborhoodCharMatrix_zero (G : SimpleGraph V) :
    neighborhoodCharMatrix G 0 = 1 := by
  ext i k
  simp [Matrix.one_apply, eq_comm]

/-- **Section 2.2 Step 1 (initialization)**: $\chi^1 = A$. -/
theorem neighborhoodCharMatrix_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    neighborhoodCharMatrix G 1 = G.adjMatrix ℕ := by
  ext i k
  simp [SimpleGraph.adjMatrix_apply]

/-- **Section 2.2 Step 3 (row sum)**: $\sum_k \chi^j_{i,k} = |\mathcal{N}^j(i)|$. -/
theorem sum_neighborhoodCharMatrix_row (G : SimpleGraph V) (j : ℕ) (i : V) :
    ∑ k : V, neighborhoodCharMatrix G j i k = (neighborhood G i j).card := by
  simp only [neighborhoodCharMatrix_apply, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext k
  simp

/-- Column `i` of $L \chi^j$ equals the matrix-vector product $L \chi^j_i$, since $\chi^j$ is
symmetric (`main.tex`, Section 2.2, lines 167 and 170). -/
theorem lapMatrix_mul_neighborhoodCharMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : ℕ) (i k : V) :
    (G.lapMatrix ℝ * (neighborhoodCharMatrix G j).map (Nat.cast : ℕ → ℝ)) k i =
      (G.lapMatrix ℝ *ᵥ neighborhoodChar G i j) k := by
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsymm : neighborhoodCharMatrix G j u i = neighborhoodCharMatrix G j i u :=
    (neighborhoodCharMatrix_isSymm G j).apply i u
  simp only [Matrix.map_apply, hsymm, neighborhoodCharMatrix_apply, neighborhoodChar_apply]
  split_ifs <;> simp

/-- Decomposition $L M = D M - A M$ for any matrix `M`, justifying the remark on `main.tex`
line 170 that $A \chi^{j-1}$ is already computed as part of $L \chi^{j-1}$. -/
theorem lapMatrix_mul_eq_degMatrix_mul_sub_adjMatrix_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Matrix V V ℝ) :
    G.lapMatrix ℝ * M = G.degMatrix ℝ * M - G.adjMatrix ℝ * M := by
  rw [SimpleGraph.lapMatrix, sub_mul]

end IndicatorMatrices

/-! ### 2. Matrix Multiplication and Exact 3-Term Recurrence (Corrected Step 2) -/

section ExactRecurrence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- By symmetry of `A` and $\chi^j$, the $(k, i)$-entry of the left product $A \chi^j$ equals
the $(i, k)$-entry of the right product $\chi^j A$. -/
theorem adjMatrix_mul_neighborhoodCharMatrix_apply_eq_mul_adjMatrix (G : SimpleGraph V)
    [DecidableRel G.Adj] (j : ℕ) (i k : V) :
    (G.adjMatrix ℕ * neighborhoodCharMatrix G j) k i =
      (neighborhoodCharMatrix G j * G.adjMatrix ℕ) i k := by
  calc (G.adjMatrix ℕ * neighborhoodCharMatrix G j) k i
      = ((G.adjMatrix ℕ * neighborhoodCharMatrix G j)ᵀ) i k := rfl
    _ = ((neighborhoodCharMatrix G j)ᵀ * (G.adjMatrix ℕ)ᵀ) i k := by
      rw [Matrix.transpose_mul]
    _ = (neighborhoodCharMatrix G j * G.adjMatrix ℕ) i k := by
      rw [(neighborhoodCharMatrix_isSymm G j).eq, G.isSymm_adjMatrix.eq]

/-- Positivity of the $(i, k)$ entry of $A \chi^j$ characterizes the existence of a neighbor `u`
of `i` at distance `j` from `k`. -/
theorem adjMatrix_mul_neighborhoodCharMatrix_pos_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : ℕ) (i k : V) :
    0 < (G.adjMatrix ℕ * neighborhoodCharMatrix G j) i k ↔
      ∃ u ∈ neighborhood G k j, G.Adj i u := by
  rw [Matrix.mul_apply]
  simp only [SimpleGraph.adjMatrix_apply, neighborhoodCharMatrix_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_pos_iff_of_nonneg (fun u _ ↦ by split_ifs <;> positivity)]
  constructor
  · rintro ⟨u, _, hu⟩
    split_ifs at hu with hadj hmem <;> simp at hu
    exact ⟨u, mem_neighborhood_iff.mpr
      ((SimpleGraph.edist_comm).trans (mem_neighborhood_iff.mp hmem)), hadj⟩
  · rintro ⟨u, hmem, hadj⟩
    refine ⟨u, Finset.mem_univ u, ?_⟩
    rw [mem_neighborhood_iff, SimpleGraph.edist_comm] at hmem
    simp [hadj, hmem]

/-- Positivity of the $(i, k)$ entry of $\chi^j A$ characterizes the existence of a neighbor `u`
of `k` in $\mathcal{N}^j(i)$. -/
theorem neighborhoodCharMatrix_mul_adjMatrix_pos_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : ℕ) (i k : V) :
    0 < (neighborhoodCharMatrix G j * G.adjMatrix ℕ) i k ↔
      ∃ u ∈ neighborhood G i j, G.Adj u k := by
  rw [← adjMatrix_mul_neighborhoodCharMatrix_apply_eq_mul_adjMatrix,
    adjMatrix_mul_neighborhoodCharMatrix_pos_iff]
  simp only [SimpleGraph.adj_comm]

/-- **Corrected Section 2.2 Step 2 (exact 3-term matrix recurrence)**: for every simple graph $G$
and every $j \in \mathbb{N}$,
$$\chi^{j+2}_{i,k} = \mathbf{1}_{(A \chi^{j+1})_{i,k} > 0 \;\wedge\; \chi^{j+1}_{i,k} = 0
\;\wedge\; \chi^j_{i,k} = 0}.$$ -/
theorem neighborhoodCharMatrix_succ_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : ℕ) (i k : V) :
    neighborhoodCharMatrix G (j + 2) i k =
      if 0 < (G.adjMatrix ℕ * neighborhoodCharMatrix G (j + 1)) i k ∧
          neighborhoodCharMatrix G (j + 1) i k = 0 ∧
          neighborhoodCharMatrix G j i k = 0 then 1 else 0 := by
  simp only [neighborhoodCharMatrix_apply, adjMatrix_mul_neighborhoodCharMatrix_pos_iff,
    ite_eq_right_iff, one_ne_zero, imp_false]
  by_cases hk2 : k ∈ neighborhood G i (j + 2)
  · have hi2 : i ∈ neighborhood G k (j + 2) := by
      rw [mem_neighborhood_iff, SimpleGraph.edist_comm]
      exact mem_neighborhood_iff.mp hk2
    obtain ⟨u, hu1, hadj⟩ := exists_adj_mem_neighborhood_succ hi2
    have h_not1 : k ∉ neighborhood G i (j + 1) := by
      intro hk1
      have hd := pairwise_disjoint_neighborhood G i (by trivial) (by trivial)
        (by omega : j + 2 ≠ j + 1)
      exact Finset.disjoint_left.mp hd hk2 hk1
    have h_not0 : k ∉ neighborhood G i j := by
      intro hk0
      have hd := pairwise_disjoint_neighborhood G i (by trivial) (by trivial)
        (by omega : j + 2 ≠ j)
      exact Finset.disjoint_left.mp hd hk2 hk0
    have hex : ∃ u ∈ neighborhood G k (j + 1), G.Adj i u := ⟨u, hu1, hadj.symm⟩
    simp only [hk2, ↓reduceIte, h_not1, not_false_eq_true, h_not0, and_true, hex]
  · simp only [hk2, ↓reduceIte, right_eq_ite_iff, zero_ne_one, imp_false, not_and]
    rintro ⟨u, hu1, hadj⟩ hnot1 hnot0
    have hmem := adj_mem_neighborhood_or hu1 hadj.symm
    simp only [Nat.add_sub_cancel, Finset.mem_union] at hmem
    rw [mem_neighborhood_iff, SimpleGraph.edist_comm] at hmem
    rcases hmem with (hk0 | hk1) | hk2'
    · exact hnot0 (mem_neighborhood_iff.mpr hk0)
    · rw [mem_neighborhood_iff, SimpleGraph.edist_comm] at hk1
      exact hnot1 (mem_neighborhood_iff.mpr hk1)
    · rw [mem_neighborhood_iff, SimpleGraph.edist_comm] at hk2'
      exact hk2 (mem_neighborhood_iff.mpr hk2')

end ExactRecurrence

/-! ### 3. Exact `xor` Characterization and Bipartite Sufficiency -/

section XorCharacterization

/-- Boolean `xor` on `{0, 1}`-indicators (`1` iff exactly one argument is strictly positive). -/
@[expose] def boolXor (a b : ℕ) : ℕ :=
  if (0 < a) ≠ (0 < b) then 1 else 0

section GraphCriteria

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem boolXor_mul_adjMatrix_row_eq_neighborhoodCharMatrix_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (j : ℕ) (i : V) :
    (∀ k : V,
        boolXor ((neighborhoodCharMatrix G (j + 1) * G.adjMatrix ℕ) i k)
          (neighborhoodCharMatrix G j i k) =
        neighborhoodCharMatrix G (j + 2) i k) ↔
      G.IsIndepSet (neighborhood G i (j + 1) : Set V) ∧
        ∀ k ∈ neighborhood G i j, ∃ u ∈ neighborhood G i (j + 1), G.Adj u k := by
  constructor
  · intro hxor
    refine ⟨?_, ?_⟩
    · intro u hu v hv _ hadj
      have hstep := hxor u
      clear hxor
      have hpos : 0 < (neighborhoodCharMatrix G (j + 1) * G.adjMatrix ℕ) i u :=
        (neighborhoodCharMatrix_mul_adjMatrix_pos_iff G (j + 1) i u).mpr ⟨v, hv, hadj.symm⟩
      have hu_not0 : u ∉ neighborhood G i j := by
        intro hu0
        have hd := pairwise_disjoint_neighborhood G i (by trivial) (by trivial)
          (by omega : j + 1 ≠ j)
        exact Finset.disjoint_left.mp hd hu hu0
      have hu_not2 : u ∉ neighborhood G i (j + 2) := by
        intro hu2
        have hd := pairwise_disjoint_neighborhood G i (by trivial) (by trivial)
          (by omega : j + 1 ≠ j + 2)
        exact Finset.disjoint_left.mp hd hu hu2
      simp only [boolXor, hpos, ↓reduceIte, neighborhoodCharMatrix_apply, hu_not0,
        lt_self_iff_false, hu_not2] at hstep
      simp at hstep
    · intro k hk0
      have hstep := hxor k
      have hk_not2 : k ∉ neighborhood G i (j + 2) := by
        intro hk2
        have hd := pairwise_disjoint_neighborhood G i (by trivial) (by trivial)
          (by omega : j ≠ j + 2)
        exact Finset.disjoint_left.mp hd hk0 hk2
      rw [← neighborhoodCharMatrix_mul_adjMatrix_pos_iff]
      by_contra hnot_pos
      have hzero : (neighborhoodCharMatrix G (j + 1) * G.adjMatrix ℕ) i k = 0 :=
        Nat.eq_zero_of_not_pos hnot_pos
      simp [boolXor, hzero, hk0, hk_not2] at hstep
  · rintro ⟨hindep, hnext⟩ k
    simp only [boolXor, neighborhoodCharMatrix_mul_adjMatrix_pos_iff,
      neighborhoodCharMatrix_apply]
    by_cases hk0 : k ∈ neighborhood G i j
    · obtain ⟨u, hu1, hadj⟩ := hnext k hk0
      have hk_not2 : k ∉ neighborhood G i (j + 2) := by
        intro hk2
        have hd := pairwise_disjoint_neighborhood G i (by trivial) (by trivial)
          (by omega : j ≠ j + 2)
        exact Finset.disjoint_left.mp hd hk0 hk2
      have hex : ∃ u ∈ neighborhood G i (j + 1), G.Adj u k := ⟨u, hu1, hadj⟩
      split_ifs <;> simp_all
    · by_cases hk1 : k ∈ neighborhood G i (j + 1)
      · have hnot_ex : ¬ ∃ u ∈ neighborhood G i (j + 1), G.Adj u k := by
          rintro ⟨u, hu1, hadj⟩
          exact hindep hu1 hk1 hadj.ne hadj
        have hk_not2 : k ∉ neighborhood G i (j + 2) := by
          intro hk2
          have hd := pairwise_disjoint_neighborhood G i (by trivial) (by trivial)
            (by omega : j + 1 ≠ j + 2)
          exact Finset.disjoint_left.mp hd hk1 hk2
        split_ifs <;> simp_all
      · by_cases hk2 : k ∈ neighborhood G i (j + 2)
        · have hex : ∃ u ∈ neighborhood G i (j + 1), G.Adj u k :=
            exists_adj_mem_neighborhood_succ hk2
          split_ifs <;> simp_all
        · have hnot_ex : ¬ ∃ u ∈ neighborhood G i (j + 1), G.Adj u k := by
            rintro ⟨u, hu1, hadj⟩
            have hmem := adj_mem_neighborhood_or hu1 hadj
            simp only [Nat.add_sub_cancel, Finset.mem_union] at hmem
            rcases hmem with (h0 | h1) | h2
            · exact hk0 h0
            · exact hk1 h1
            · exact hk2 h2
          split_ifs <;> simp_all

/-- **Exact column-wise characterization of the paper's `xor` update (`main.tex`, line 166)**:
for a given vertex `i` and step `j`, column `i` of $\chi^{j+2} = \mathrm{xor}(A \chi^{j+1}, \chi^j)$
holds for all $k \in V$ if and only if $\mathcal{N}^{j+1}(i)$ is an independent set of $G$ and every
vertex in $\mathcal{N}^j(i)$ has at least one neighbor in $\mathcal{N}^{j+1}(i)$. -/
theorem boolXor_adjMatrix_mul_col_eq_neighborhoodCharMatrix_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (j : ℕ) (i : V) :
    (∀ k : V,
        boolXor ((G.adjMatrix ℕ * neighborhoodCharMatrix G (j + 1)) k i)
          (neighborhoodCharMatrix G j k i) =
        neighborhoodCharMatrix G (j + 2) k i) ↔
      G.IsIndepSet (neighborhood G i (j + 1) : Set V) ∧
        ∀ k ∈ neighborhood G i j, ∃ u ∈ neighborhood G i (j + 1), G.Adj u k := by
  have hcol :
      (∀ k : V,
          boolXor ((G.adjMatrix ℕ * neighborhoodCharMatrix G (j + 1)) k i)
            (neighborhoodCharMatrix G j k i) =
          neighborhoodCharMatrix G (j + 2) k i) ↔
        (∀ k : V,
          boolXor ((neighborhoodCharMatrix G (j + 1) * G.adjMatrix ℕ) i k)
            (neighborhoodCharMatrix G j i k) =
          neighborhoodCharMatrix G (j + 2) i k) := by
    refine forall_congr' fun k ↦ ?_
    rw [adjMatrix_mul_neighborhoodCharMatrix_apply_eq_mul_adjMatrix,
      (neighborhoodCharMatrix_isSymm G j).apply i k,
      (neighborhoodCharMatrix_isSymm G (j + 2)).apply i k]
  exact hcol.trans (boolXor_mul_adjMatrix_row_eq_neighborhoodCharMatrix_iff G j i)

/-- **Whole-matrix characterization of Step 2 (`main.tex`, line 166)**: the full-matrix `xor`
update $\chi^{j+2} = \mathrm{xor}(A \chi^{j+1}, \chi^j)$ holds if and only if for every root
vertex $i \in V$, $\mathcal{N}^{j+1}(i)$ is independent and every vertex in $\mathcal{N}^j(i)$
has at least one neighbor in $\mathcal{N}^{j+1}(i)$. -/
theorem boolXor_adjMatrix_mul_eq_neighborhoodCharMatrix_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (j : ℕ) :
    (∀ i k : V,
        boolXor ((G.adjMatrix ℕ * neighborhoodCharMatrix G (j + 1)) i k)
          (neighborhoodCharMatrix G j i k) =
        neighborhoodCharMatrix G (j + 2) i k) ↔
      ∀ i : V,
        G.IsIndepSet (neighborhood G i (j + 1) : Set V) ∧
          ∀ k ∈ neighborhood G i j, ∃ u ∈ neighborhood G i (j + 1), G.Adj u k := by
  rw [forall_comm]
  exact forall_congr' fun i ↦ boolXor_adjMatrix_mul_col_eq_neighborhoodCharMatrix_iff G j i

end GraphCriteria

section BipartiteCriteria

/-- In a bipartite graph `G`, every distance layer $\mathcal{N}^d(i)$ is an independent set. -/
theorem IsBipartite.isIndepSet_neighborhood {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbi : G.IsBipartite) (i : V) (d : ℕ) :
    G.IsIndepSet (neighborhood G i d : Set V) := by
  obtain ⟨c⟩ := hbi
  have hlayer : ∀ d : ℕ, ∃ α : Fin 2, ∀ u ∈ neighborhood G i d, c u = α := by
    intro d
    induction d with
    | zero =>
      refine ⟨c i, fun u hu ↦ ?_⟩
      rw [neighborhood_zero, Finset.mem_singleton] at hu
      subst hu
      rfl
    | succ d ih =>
      obtain ⟨α, hα⟩ := ih
      refine ⟨1 - α, fun u hu ↦ ?_⟩
      obtain ⟨w, hw, hadj⟩ := exists_adj_mem_neighborhood_succ hu
      have hcw : c w = α := hα w hw
      have hne : c u ≠ c w := c.valid hadj.symm
      rw [hcw] at hne
      rcases α with ⟨_ | _ | _, hαlt⟩ <;> rcases hcu : c u with ⟨_ | _ | _, hcult⟩ <;>
        simp_all <;> omega
  obtain ⟨α, hα⟩ := hlayer d
  intro u hu v hv _ hadj
  exact c.valid hadj ((hα u hu).trans (hα v hv).symm)

/-- In a bipartite graph `G`, the intra-layer independence condition holds automatically, so
column `i` of $\chi^{j+2} = \mathrm{xor}(A \chi^{j+1}, \chi^j)$ holds if and only if every vertex
in $\mathcal{N}^j(i)$ has a neighbor in $\mathcal{N}^{j+1}(i)$. -/
theorem IsBipartite.boolXor_adjMatrix_mul_col_eq_neighborhoodCharMatrix_iff {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbi : G.IsBipartite) (j : ℕ) (i : V) :
    (∀ k : V,
        boolXor ((G.adjMatrix ℕ * neighborhoodCharMatrix G (j + 1)) k i)
          (neighborhoodCharMatrix G j k i) =
        neighborhoodCharMatrix G (j + 2) k i) ↔
      ∀ k ∈ neighborhood G i j, ∃ u ∈ neighborhood G i (j + 1), G.Adj u k := by
  rw [Papers.arxiv_2601_02052.boolXor_adjMatrix_mul_col_eq_neighborhoodCharMatrix_iff]
  exact and_iff_right (IsBipartite.isIndepSet_neighborhood hbi i (j + 1))

end BipartiteCriteria

end XorCharacterization

/-! ### 4. Counterexamples and Positive Witness -/

section CounterexamplesAndWitness

/-- **Counterexample 1 to Section 2.2 Step 2 (`main.tex`, line 166)**: on the triangle $K_3 = \top$
on `Fin 3` (simple, undirected, connected), at $j = 2$ (entry $(0, 1)$), the intra-layer edge
$\{1, 2\} \subseteq \mathcal{N}^1(0)$ causes $\mathrm{xor}((A \chi^1)_{0,1}, \chi^0_{0,1}) = 1
\ne 0 = \chi^2_{0,1}$. -/
theorem not_boolXor_recurrence_completeGraph_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    G.Connected ∧
      boolXor ((G.adjMatrix ℕ * neighborhoodCharMatrix G 1) 0 1)
        (neighborhoodCharMatrix G 0 0 1) = 1 ∧
      neighborhoodCharMatrix G 2 0 1 = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact SimpleGraph.connected_top
  · have hpos :
        0 < ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℕ *
          neighborhoodCharMatrix (⊤ : SimpleGraph (Fin 3)) 1) 0 1 := by
      rw [adjMatrix_mul_neighborhoodCharMatrix_pos_iff]
      refine ⟨2, ?_, by decide⟩
      rw [neighborhood_one]
      decide
    have h0 : neighborhoodCharMatrix (⊤ : SimpleGraph (Fin 3)) 0 0 1 = 0 := by
      simp [neighborhoodCharMatrix_apply]
    unfold boolXor
    split_ifs <;> simp_all
  · simp only [neighborhoodCharMatrix_apply, mem_neighborhood_iff, ite_eq_right_iff,
      one_ne_zero, imp_false]
    rw [SimpleGraph.edist_top_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    decide

/-- **Counterexample 2 to Section 2.2 Step 2 (`main.tex`, line 166)**: on the edge graph
$K_2 = \top$ on `Fin 2` (simple, undirected, connected, and bipartite), at $j = 3$ (entry $(0, 1)$),
terminal-layer re-activation ($\mathcal{N}^2(0) = \emptyset$ while $1 \in \mathcal{N}^1(0)$) causes
$\mathrm{xor}((A \chi^2)_{0,1}, \chi^1_{0,1}) = 1 \ne 0 = \chi^3_{0,1}$. -/
theorem not_boolXor_recurrence_completeGraph_fin_two :
    let G : SimpleGraph (Fin 2) := ⊤
    G.Connected ∧
      G.IsBipartite ∧
      boolXor ((G.adjMatrix ℕ * neighborhoodCharMatrix G 2) 0 1)
        (neighborhoodCharMatrix G 1 0 1) = 1 ∧
      neighborhoodCharMatrix G 3 0 1 = 0 := by
  dsimp only
  let G : SimpleGraph (Fin 2) := ⊤
  have hbi : G.IsBipartite := ⟨SimpleGraph.Coloring.mk id fun h ↦ h⟩
  have hzero : (G.adjMatrix ℕ * neighborhoodCharMatrix G 2) 0 1 = 0 := by
    by_contra hne
    have hpos : 0 < (G.adjMatrix ℕ * neighborhoodCharMatrix G 2) 0 1 := Nat.pos_of_ne_zero hne
    obtain ⟨u, hu2, _⟩ := (adjMatrix_mul_neighborhoodCharMatrix_pos_iff G 2 0 1).mp hpos
    rw [mem_neighborhood_iff] at hu2
    fin_cases u
    · have h10 : G.edist 1 0 = 1 := SimpleGraph.edist_top_of_ne (by decide : (1 : Fin 2) ≠ 0)
      change G.edist 1 0 = (2 : ℕ∞) at hu2
      rw [h10] at hu2
      norm_num at hu2
    · change G.edist 1 1 = (2 : ℕ∞) at hu2
      simp at hu2
  have h1 : neighborhoodCharMatrix G 1 0 1 = 1 := by
    simp only [neighborhoodCharMatrix_apply, neighborhood_one, ite_eq_left_iff, zero_ne_one,
      imp_false, Decidable.not_not]
    decide
  have h3 : neighborhoodCharMatrix G 3 0 1 = 0 := by
    simp only [neighborhoodCharMatrix_apply, mem_neighborhood_iff, ite_eq_right_iff,
      one_ne_zero, imp_false]
    rw [SimpleGraph.edist_top_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    decide
  refine ⟨?_, hbi, ?_, h3⟩
  · exact SimpleGraph.connected_top
  · unfold boolXor
    split_ifs <;> simp_all

/-- **Positive witness on $C_4$**: on the 4-cycle $C_4 = \mathrm{cycleGraph}\ 4$ (connected and
bipartite), at $j = 0$, the paper's full-matrix `xor` step $\chi^2 = \mathrm{xor}(A \chi^1, \chi^0)$
holds for all pairs $(i, k) \in \mathrm{Fin}\ 4 \times \mathrm{Fin}\ 4$. -/
theorem cycleGraph_four_xor_witness :
    let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
    G.Connected ∧
      G.IsBipartite ∧
      ∀ i k : Fin 4,
        boolXor ((G.adjMatrix ℕ * neighborhoodCharMatrix G 1) i k)
          (neighborhoodCharMatrix G 0 i k) =
        neighborhoodCharMatrix G 2 i k := by
  dsimp only
  let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact (by decide : G.Adj 0 1).reachable
    · exact ((by decide : G.Adj 0 1).reachable).trans (by decide : G.Adj 1 2).reachable
    · exact (by decide : G.Adj 0 3).reachable
  have hbi : G.IsBipartite :=
    ⟨SimpleGraph.Coloring.mk
      (fun x : Fin 4 ↦ (⟨x.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) (by decide)⟩
  refine ⟨hconn, hbi, ?_⟩
  rw [boolXor_adjMatrix_mul_eq_neighborhoodCharMatrix_iff]
  intro i
  refine ⟨IsBipartite.isIndepSet_neighborhood hbi i 1, ?_⟩
  intro k hk0
  rw [neighborhood_zero, Finset.mem_singleton] at hk0
  rw [hk0]
  simp only [neighborhood_one, zero_add]
  fin_cases i
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

end CounterexamplesAndWitness

end Papers.arxiv_2601_02052

end
