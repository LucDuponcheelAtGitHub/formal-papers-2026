module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. N. Mooij, M. Baudena, A. S. von der
   Heydt, L. Miele, I. Kryven, "A dynamic mechanism for prevalence of triangles in competitive
   networks", arXiv:2603.17584 (v2), https://arxiv.org/abs/2603.17584. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import PaperLib.Combinatorics.SimpleGraph.DegreeSequence
public import Papers.arxiv_2603_17584.LotkaVolterra

import Mathlib.Logic.Relation

/-!
# Clustering Optimization, Double-Edge-Swap Rewiring, and Null-Model Comparisons

This module formalizes the clustering optimization problem, degree-preserving perpendicular and
crosswise double-edge-swap rewiring operations (and their full switch-graph irreducibility), and
null-model excess statistics from Sections 2.2 and 2.3 of `arXiv:2603.17584v2`.

## Main declarations

- **Clustering coefficients and degree-constrained optimization (Equations (6)–(7))**:
  `vertexClusteringCoeff_eq_paper_formula`, `localClusteringCoeff_eq_avg`,
  `degreeConstrainedEnsemble`, `degreeConstrainedEnsemble_def`,
  `mem_degreeConstrainedEnsemble_iff`, `self_mem_degreeConstrainedEnsemble`,
  `finite_degreeConstrainedEnsemble`, `exists_min_localClusteringCoeff_degreeConstrained`,
  `exists_max_localClusteringCoeff_degreeConstrained`,
  `exists_min_criticalCoupling_degreeConstrained`,
  `exists_max_criticalCoupling_degreeConstrained`.
- **Perpendicular and crosswise double-edge-swap rewiring (`fig:rewire_method`)**:
  `IsValidPerpRewire`, `isValidPerpRewire_def`, `isValidPerpRewire_iff`,
  `IsValidCrossRewire`, `isValidCrossRewire_def`, `isValidCrossRewire_iff`,
  `perpRewire`, `perpRewire_def`, `perpRewire_adj`, `instDecidableRelPerpRewireAdj`,
  `crossRewire`, `crossRewire_def`, `instDecidableRelCrossRewireAdj`,
  `neighborFinset_perpRewire_of_mem`, `neighborFinset_perpRewire_of_notMem`, `degree_perpRewire`,
  `degree_crossRewire`, `card_edgeFinset_perpRewire`, `isValidPerpRewire_symm`,
  `perpRewire_perpRewire`.
- **Switch-graph irreducibility (Greenhill 2015 / Havel–Hakimi switch connectivity)**:
  `PerpRewireStep`, `PerpRewireReachable`, `perpRewireReachable_refl`,
  `perpRewireReachable_symm`, `perpRewireReachable_trans`,
  `degree_eq_of_perpRewireReachable`, `perpRewireReachable_of_degree_eq`.
- **Null-model excess statistics (Section 2.3)**: `ensembleMean`, `ensembleMean_def`,
  `clusteringExcess`, `clusteringExcess_def`, `criticalCouplingExcess`,
  `criticalCouplingExcess_def`, `clusteringExcess_pos_of_forall_lt`,
  `criticalCouplingExcess_pos_of_forall_lt`.

## Source correspondence

Formalizes Section 2.2 (`\label{sec:numerical}`, Equations (6)–(7), `fig:rewire_method`, and
Greenhill's switch-connectivity theorem) and the statistical comparison definitions of Section 2.3
(`\label{sec:real_world_networks}`) of M. N. Mooij, M. Baudena, A. S. von der Heydt, L. Miele,
and I. Kryven, "A dynamic mechanism for prevalence of triangles in competitive networks",
`arXiv:2603.17584v2`.
-/

@[expose] public section

namespace Papers.arxiv_2603_17584

/-! ### 1. Clustering Coefficients and Degree-Constrained Optimization -/

section ClusteringOptimization

variable {V : Type*} [Fintype V]

/-- Compatibility of `SimpleGraph.vertexClusteringCoeff` with Equation (6) of `arXiv:2603.17584v2`:
`C_i = 2 * T_i / (d_i * (d_i - 1))` for `d_i ≥ 2` and `0` for `d_i < 2`, where `T_i` is the number
of edges in the neighborhood of `i`. -/
theorem vertexClusteringCoeff_eq_paper_formula (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    G.vertexClusteringCoeff i =
      if 2 ≤ G.degree i then
        2 * ((G.induce (G.neighborSet i)).edgeFinset.card : ℝ) /
          ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1))
      else 0 := by
  split_ifs with hdeg
  · rw [SimpleGraph.vertexClusteringCoeff_def,
      G.triangleCountAt_eq_two_mul_card_edgeFinset_induce i]
    have h1 : 1 ≤ G.degree i := by omega
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_one]
  · exact G.vertexClusteringCoeff_eq_zero_of_degree_le_one (by omega)

/-- Compatibility of `SimpleGraph.localClusteringCoeff` with Equation (6) of `arXiv:2603.17584v2`:
`C(G) = (∑ i, C_i) / n`. -/
theorem localClusteringCoeff_eq_avg (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.localClusteringCoeff = (∑ i : V, G.vertexClusteringCoeff i) / (Fintype.card V : ℝ) :=
  SimpleGraph.localClusteringCoeff_def G

/-- The set of all simple graphs on `V` sharing the exact degree sequence of `G` (Equation (7)
in `arXiv:2603.17584v2`). -/
def degreeConstrainedEnsemble (G : SimpleGraph V) [DecidableRel G.Adj] : Set (SimpleGraph V) :=
  {G' : SimpleGraph V | ∀ v : V, (G'.neighborSet v).ncard = G.degree v}

/-- Definitional expansion of `degreeConstrainedEnsemble`. -/
theorem degreeConstrainedEnsemble_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeConstrainedEnsemble G =
      {G' : SimpleGraph V | ∀ v : V, (G'.neighborSet v).ncard = G.degree v} :=
  rfl

/-- Membership characterization for `degreeConstrainedEnsemble`. -/
@[simp, grind =]
theorem mem_degreeConstrainedEnsemble_iff (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] :
    G' ∈ degreeConstrainedEnsemble G ↔ ∀ v : V, G'.degree v = G.degree v := by
  simp [degreeConstrainedEnsemble, G'.ncard_neighborSet]

/-- Every finite simple graph belongs to its own `degreeConstrainedEnsemble`. -/
theorem self_mem_degreeConstrainedEnsemble (G : SimpleGraph V) [DecidableRel G.Adj] :
    G ∈ degreeConstrainedEnsemble G :=
  (mem_degreeConstrainedEnsemble_iff G G).mpr fun _ ↦ rfl

/-- The degree-constrained graph ensemble `degreeConstrainedEnsemble G` is finite. -/
theorem finite_degreeConstrainedEnsemble (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeConstrainedEnsemble G).Finite :=
  Set.toFinite _

/-- Existence of a minimizer `arg min_{G'} C(G')` in Equation (7) of `arXiv:2603.17584v2`. -/
theorem exists_min_localClusteringCoeff_degreeConstrained (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ G_min ∈ degreeConstrainedEnsemble G,
      ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj], G' ∈ degreeConstrainedEnsemble G →
        ∀ [DecidableRel G_min.Adj], G_min.localClusteringCoeff ≤ G'.localClusteringCoeff := by
  classical
  let S : Finset (SimpleGraph V) := (finite_degreeConstrainedEnsemble G).toFinset
  have hSne : S.Nonempty :=
    ⟨G, (finite_degreeConstrainedEnsemble G).mem_toFinset.mpr
      (self_mem_degreeConstrainedEnsemble G)⟩
  obtain ⟨G_min, hmin_mem, hmin_le⟩ :=
    Finset.exists_min_image S (fun H ↦ H.localClusteringCoeff) hSne
  refine ⟨G_min, (finite_degreeConstrainedEnsemble G).mem_toFinset.mp hmin_mem,
    fun G' instG' hG' instMin ↦ ?_⟩
  have h1 := hmin_le G' ((finite_degreeConstrainedEnsemble G).mem_toFinset.mpr hG')
  obtain ⟨rfl⟩ := Subsingleton.elim instMin (Classical.decRel G_min.Adj)
  obtain ⟨rfl⟩ := Subsingleton.elim instG' (Classical.decRel G'.Adj)
  exact h1

/-- Existence of a maximizer `arg max_{G'} C(G')` in Equation (7) of `arXiv:2603.17584v2`. -/
theorem exists_max_localClusteringCoeff_degreeConstrained (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ G_max ∈ degreeConstrainedEnsemble G,
      ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj], G' ∈ degreeConstrainedEnsemble G →
        ∀ [DecidableRel G_max.Adj], G'.localClusteringCoeff ≤ G_max.localClusteringCoeff := by
  classical
  let S : Finset (SimpleGraph V) := (finite_degreeConstrainedEnsemble G).toFinset
  have hSne : S.Nonempty :=
    ⟨G, (finite_degreeConstrainedEnsemble G).mem_toFinset.mpr
      (self_mem_degreeConstrainedEnsemble G)⟩
  obtain ⟨G_max, hmax_mem, hmax_le⟩ :=
    Finset.exists_max_image S (fun H ↦ H.localClusteringCoeff) hSne
  refine ⟨G_max, (finite_degreeConstrainedEnsemble G).mem_toFinset.mp hmax_mem,
    fun G' instG' hG' instMax ↦ ?_⟩
  have h1 := hmax_le G' ((finite_degreeConstrainedEnsemble G).mem_toFinset.mpr hG')
  obtain ⟨rfl⟩ := Subsingleton.elim instMax (Classical.decRel G_max.Adj)
  obtain ⟨rfl⟩ := Subsingleton.elim instG' (Classical.decRel G'.Adj)
  exact h1

/-- Existence of a minimizer for `criticalCoupling` over `degreeConstrainedEnsemble G`. -/
theorem exists_min_criticalCoupling_degreeConstrained [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ G_min ∈ degreeConstrainedEnsemble G,
      ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj], G' ∈ degreeConstrainedEnsemble G →
        ∀ [DecidableRel G_min.Adj], criticalCoupling G_min ≤ criticalCoupling G' := by
  classical
  let S : Finset (SimpleGraph V) := (finite_degreeConstrainedEnsemble G).toFinset
  have hSne : S.Nonempty :=
    ⟨G, (finite_degreeConstrainedEnsemble G).mem_toFinset.mpr
      (self_mem_degreeConstrainedEnsemble G)⟩
  obtain ⟨G_min, hmin_mem, hmin_le⟩ :=
    Finset.exists_min_image S (fun H ↦ criticalCoupling H) hSne
  refine ⟨G_min, (finite_degreeConstrainedEnsemble G).mem_toFinset.mp hmin_mem,
    fun G' instG' hG' instMin ↦ ?_⟩
  have h1 := hmin_le G' ((finite_degreeConstrainedEnsemble G).mem_toFinset.mpr hG')
  obtain ⟨rfl⟩ := Subsingleton.elim instMin (Classical.decRel G_min.Adj)
  obtain ⟨rfl⟩ := Subsingleton.elim instG' (Classical.decRel G'.Adj)
  exact h1

/-- Existence of a maximizer for `criticalCoupling` over `degreeConstrainedEnsemble G`. -/
theorem exists_max_criticalCoupling_degreeConstrained [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ G_max ∈ degreeConstrainedEnsemble G,
      ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj], G' ∈ degreeConstrainedEnsemble G →
        ∀ [DecidableRel G_max.Adj], criticalCoupling G' ≤ criticalCoupling G_max := by
  classical
  let S : Finset (SimpleGraph V) := (finite_degreeConstrainedEnsemble G).toFinset
  have hSne : S.Nonempty :=
    ⟨G, (finite_degreeConstrainedEnsemble G).mem_toFinset.mpr
      (self_mem_degreeConstrainedEnsemble G)⟩
  obtain ⟨G_max, hmax_mem, hmax_le⟩ :=
    Finset.exists_max_image S (fun H ↦ criticalCoupling H) hSne
  refine ⟨G_max, (finite_degreeConstrainedEnsemble G).mem_toFinset.mp hmax_mem,
    fun G' instG' hG' instMax ↦ ?_⟩
  have h1 := hmax_le G' ((finite_degreeConstrainedEnsemble G).mem_toFinset.mpr hG')
  obtain ⟨rfl⟩ := Subsingleton.elim instMax (Classical.decRel G_max.Adj)
  obtain ⟨rfl⟩ := Subsingleton.elim instG' (Classical.decRel G'.Adj)
  exact h1

end ClusteringOptimization

/-! ### 2. Double-Edge-Swap Rewiring (`fig:rewire_method`) -/

section Rewiring

variable {V : Type*}

/-- Validity condition for a perpendicular double-edge-swap rewiring replacing `{i, j}` and
`{k, l}` by `{i, k}` and `{j, l}` (`fig:rewire_method` in `arXiv:2603.17584v2`):
`i, j, k, l` are pairwise distinct, `{i, j}` and `{k, l}` are edges, and `{i, k}` and `{j, l}`
are non-edges. -/
def IsValidPerpRewire (G : SimpleGraph V) (i j k l : V) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    G.Adj i j ∧ G.Adj k l ∧ ¬ G.Adj i k ∧ ¬ G.Adj j l

/-- Definitional expansion of `IsValidPerpRewire`. -/
theorem isValidPerpRewire_def (G : SimpleGraph V) (i j k l : V) :
    IsValidPerpRewire G i j k l =
      (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        G.Adj i j ∧ G.Adj k l ∧ ¬ G.Adj i k ∧ ¬ G.Adj j l) :=
  rfl

/-- Characterization of `IsValidPerpRewire`. -/
@[simp, grind =]
theorem isValidPerpRewire_iff (G : SimpleGraph V) (i j k l : V) :
    IsValidPerpRewire G i j k l ↔
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        G.Adj i j ∧ G.Adj k l ∧ ¬ G.Adj i k ∧ ¬ G.Adj j l :=
  Iff.rfl

/-- Validity condition for a crosswise double-edge-swap rewiring replacing `{i, j}` and
`{k, l}` by `{i, l}` and `{j, k}` (`fig:rewire_method` in `arXiv:2603.17584v2`). -/
def IsValidCrossRewire (G : SimpleGraph V) (i j k l : V) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    G.Adj i j ∧ G.Adj k l ∧ ¬ G.Adj i l ∧ ¬ G.Adj j k

/-- Definitional expansion of `IsValidCrossRewire`. -/
theorem isValidCrossRewire_def (G : SimpleGraph V) (i j k l : V) :
    IsValidCrossRewire G i j k l =
      (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        G.Adj i j ∧ G.Adj k l ∧ ¬ G.Adj i l ∧ ¬ G.Adj j k) :=
  rfl

/-- Characterization of `IsValidCrossRewire`. -/
@[simp, grind =]
theorem isValidCrossRewire_iff (G : SimpleGraph V) (i j k l : V) :
    IsValidCrossRewire G i j k l ↔
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        G.Adj i j ∧ G.Adj k l ∧ ¬ G.Adj i l ∧ ¬ G.Adj j k :=
  Iff.rfl

/-- Crosswise validity `IsValidCrossRewire G i j k l` is equivalent to perpendicular validity with
`k` and `l` swapped (`IsValidPerpRewire G i j l k`). -/
theorem isValidCrossRewire_iff_perp (G : SimpleGraph V) (i j k l : V) :
    IsValidCrossRewire G i j k l ↔ IsValidPerpRewire G i j l k := by
  simp only [isValidCrossRewire_iff, isValidPerpRewire_iff, G.adj_comm k l]
  tauto

/-- Perpendicular double-edge-swap rewiring `perpRewire G i j k l`, removing `{s(i, j), s(k, l)}`
and inserting `{s(i, k), s(j, l)}`. -/
def perpRewire (G : SimpleGraph V) (i j k l : V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((G.edgeSet \ {s(i, j), s(k, l)}) ∪ {s(i, k), s(j, l)})

/-- Definitional expansion of `perpRewire`. -/
theorem perpRewire_def (G : SimpleGraph V) (i j k l : V) :
    perpRewire G i j k l =
      SimpleGraph.fromEdgeSet ((G.edgeSet \ {s(i, j), s(k, l)}) ∪ {s(i, k), s(j, l)}) :=
  rfl

/-- Crosswise double-edge-swap rewiring `crossRewire G i j k l`, removing `{s(i, j), s(k, l)}`
and inserting `{s(i, l), s(j, k)}`. -/
def crossRewire (G : SimpleGraph V) (i j k l : V) : SimpleGraph V :=
  perpRewire G i j l k

/-- Definitional expansion of `crossRewire`. -/
theorem crossRewire_def (G : SimpleGraph V) (i j k l : V) :
    crossRewire G i j k l = perpRewire G i j l k :=
  rfl

/-- Adjacency characterization for `perpRewire G i j k l`. -/
@[simp, grind =]
theorem perpRewire_adj (G : SimpleGraph V) (i j k l u v : V) :
    (perpRewire G i j k l).Adj u v ↔
      u ≠ v ∧ ((G.Adj u v ∧ s(u, v) ≠ s(i, j) ∧ s(u, v) ≠ s(k, l)) ∨
        s(u, v) = s(i, k) ∨ s(u, v) = s(j, l)) := by
  simp only [perpRewire_def, SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_sdiff,
    SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  tauto

/-- Decidable adjacency instance for `perpRewire G i j k l`. -/
instance instDecidableRelPerpRewireAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j k l : V) :
    DecidableRel (perpRewire G i j k l).Adj := fun u v ↦
  decidable_of_iff'
    (u ≠ v ∧ ((G.Adj u v ∧ s(u, v) ≠ s(i, j) ∧ s(u, v) ≠ s(k, l)) ∨
      s(u, v) = s(i, k) ∨ s(u, v) = s(j, l)))
    (perpRewire_adj G i j k l u v)

/-- Noncomputable fallback decidable adjacency instance for `perpRewire G i j k l` when
`DecidableEq V` is not in context. -/
noncomputable instance (priority := 100) instDecidableRelPerpRewireAdjClassical
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j k l : V) :
    DecidableRel (perpRewire G i j k l).Adj :=
  let _ := Classical.decEq V
  inferInstance

/-- Decidable adjacency instance for `crossRewire G i j k l`. -/
instance instDecidableRelCrossRewireAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j k l : V) :
    DecidableRel (crossRewire G i j k l).Adj :=
  inferInstanceAs (DecidableRel (perpRewire G i j l k).Adj)

/-- Noncomputable fallback decidable adjacency instance for `crossRewire G i j k l` when
`DecidableEq V` is not in context. -/
noncomputable instance (priority := 100) instDecidableRelCrossRewireAdjClassical
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j k l : V) :
    DecidableRel (crossRewire G i j k l).Adj :=
  inferInstanceAs (DecidableRel (perpRewire G i j l k).Adj)

/-- Symmetry of valid perpendicular rewiring: if `IsValidPerpRewire G i j k l`, then
`IsValidPerpRewire (perpRewire G i j k l) i k j l`. -/
theorem isValidPerpRewire_symm {G : SimpleGraph V} {i j k l : V}
    (h : IsValidPerpRewire G i j k l) :
    IsValidPerpRewire (perpRewire G i j k l) i k j l := by
  rcases h with ⟨hij, hik, hil, hjk, hjl, hkl, _, _, _, _⟩
  refine ⟨hik, hij, hil, hjk.symm, hkl, hjl, ?_, ?_, ?_, ?_⟩
  · simp [perpRewire_adj, hik]
  · simp [perpRewire_adj, hjl]
  · intro hadj
    rw [perpRewire_adj] at hadj
    rcases hadj with ⟨_, (⟨_, hne, _⟩ | heq | heq)⟩
    · exact hne rfl
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h1⟩ | ⟨h1, _⟩
      · exact hjk h1
      · exact hik h1
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hij h1
      · exact hil h1
  · intro hadj
    rw [perpRewire_adj] at hadj
    rcases hadj with ⟨_, (⟨_, _, hne⟩ | heq | heq)⟩
    · exact hne rfl
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h1⟩
      · exact hik h1.symm
      · exact hil h1.symm
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hjk h1.symm
      · exact hkl h1

/-- Perpendicular rewiring is an involution when valid:
`perpRewire (perpRewire G i j k l) i k j l = G`. -/
theorem perpRewire_perpRewire {G : SimpleGraph V} {i j k l : V}
    (h : IsValidPerpRewire G i j k l) :
    perpRewire (perpRewire G i j k l) i k j l = G := by
  rcases h with ⟨hij, hik, hil, hjk, hjl, hkl, hadj_ij, hadj_kl, hna_ik, hna_jl⟩
  ext u v
  simp only [perpRewire_adj]
  constructor
  · rintro ⟨huv, (⟨⟨_, (⟨h1, _, _⟩ | h1 | h2)⟩, h3, h4⟩ | h3 | h4)⟩
    · exact h1
    · exact absurd h1 h3
    · exact absurd h2 h4
    · rw [Sym2.eq_iff] at h3
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj_ij
      · exact hadj_ij.symm
    · rw [Sym2.eq_iff] at h4
      rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj_kl
      · exact hadj_kl.symm
  · intro huv
    refine ⟨huv.ne, ?_⟩
    by_cases hij_eq : s(u, v) = s(i, j)
    · exact Or.inr (Or.inl hij_eq)
    · by_cases hkl_eq : s(u, v) = s(k, l)
      · exact Or.inr (Or.inr hkl_eq)
      · refine Or.inl ⟨⟨huv.ne, Or.inl ⟨huv, hij_eq, hkl_eq⟩⟩, ?_, ?_⟩
        · intro hik_eq
          rw [Sym2.eq_iff] at hik_eq
          rcases hik_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hna_ik huv
          · exact hna_ik huv.symm
        · intro hjl_eq
          rw [Sym2.eq_iff] at hjl_eq
          rcases hjl_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hna_jl huv
          · exact hna_jl huv.symm

private lemma perpRewire_swap_12 (G : SimpleGraph V) (i j k l : V) :
    perpRewire G j i l k = perpRewire G i j k l := by
  simp only [perpRewire_def, Sym2.eq_swap (a := j) (b := i), Sym2.eq_swap (a := l) (b := k),
    Set.pair_comm s(j, l) s(i, k)]

private lemma perpRewire_swap_pairs (G : SimpleGraph V) (i j k l : V) :
    perpRewire G k l i j = perpRewire G i j k l := by
  simp only [perpRewire_def, Sym2.eq_swap (a := k) (b := i), Sym2.eq_swap (a := l) (b := j),
    Set.pair_comm s(k, l) s(i, j), Set.pair_comm s(i, k) s(j, l)]

private lemma perpRewire_swap_both (G : SimpleGraph V) (i j k l : V) :
    perpRewire G l k j i = perpRewire G i j k l := by
  rw [perpRewire_swap_12, perpRewire_swap_pairs]

section DegreePreservation

variable [Fintype V]

private lemma neighborFinset_perpRewire_fst [DecidableEq V] {G : SimpleGraph V} {i j k l : V}
    [DecidableRel G.Adj] [DecidableRel (perpRewire G i j k l).Adj]
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    (perpRewire G i j k l).neighborFinset i = insert k ((G.neighborFinset i).erase j) := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, perpRewire_adj, Finset.mem_insert,
    Finset.mem_erase, ne_eq, Sym2.eq_iff]
  constructor
  · rintro ⟨_, (⟨hadj, h1, _⟩ | (⟨_, rfl⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))⟩
    · exact Or.inr ⟨fun hvj ↦ h1 (Or.inl ⟨trivial, hvj⟩), hadj⟩
    · exact Or.inl rfl
    · exact absurd h1 hik
    · exact absurd h1 hij
    · exact absurd h1 hil
  · rintro (rfl | ⟨hvj, hadj⟩)
    · exact ⟨hik, Or.inr (Or.inl (Or.inl ⟨trivial, rfl⟩))⟩
    · refine ⟨hadj.ne, Or.inl ⟨hadj, ?_, ?_⟩⟩
      · rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
        · exact hvj rfl
        · exact hij h1
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hik h1
        · exact hil h1

/-- Exact neighborhood update under a valid perpendicular rewiring `perpRewire G i j k l`. -/
theorem neighborFinset_perpRewire_of_mem [DecidableEq V] {G : SimpleGraph V} {i j k l : V}
    [DecidableRel G.Adj] [DecidableRel (perpRewire G i j k l).Adj]
    (h : IsValidPerpRewire G i j k l) :
    ((perpRewire G i j k l).neighborFinset i = insert k ((G.neighborFinset i).erase j)) ∧
    ((perpRewire G i j k l).neighborFinset j = insert l ((G.neighborFinset j).erase i)) ∧
    ((perpRewire G i j k l).neighborFinset k = insert i ((G.neighborFinset k).erase l)) ∧
    ((perpRewire G i j k l).neighborFinset l = insert j ((G.neighborFinset l).erase k)) := by
  classical
  rcases h with ⟨hij, hik, hil, hjk, hjl, hkl, _, _, _, _⟩
  refine ⟨neighborFinset_perpRewire_fst hij hik hil, ?_, ?_, ?_⟩
  · ext v
    have h1 := Finset.ext_iff.mp (neighborFinset_perpRewire_fst (G := G) hij.symm hjl hjk) v
    simp only [SimpleGraph.mem_neighborFinset] at h1 ⊢
    rwa [perpRewire_swap_12]
  · ext v
    have h1 := Finset.ext_iff.mp (neighborFinset_perpRewire_fst (G := G) hkl hik.symm hjk.symm) v
    simp only [SimpleGraph.mem_neighborFinset] at h1 ⊢
    rwa [perpRewire_swap_pairs]
  · ext v
    have h1 :=
      Finset.ext_iff.mp (neighborFinset_perpRewire_fst (G := G) hkl.symm hjl.symm hil.symm) v
    simp only [SimpleGraph.mem_neighborFinset] at h1 ⊢
    rwa [perpRewire_swap_both]

/-- Vertices outside `{i, j, k, l}` have unchanged `neighborFinset` under `perpRewire G i j k l`.
-/
theorem neighborFinset_perpRewire_of_notMem {G : SimpleGraph V} {i j k l v : V}
    [DecidableRel G.Adj] [DecidableRel (perpRewire G i j k l).Adj]
    (hv : v ≠ i ∧ v ≠ j ∧ v ≠ k ∧ v ≠ l) :
    (perpRewire G i j k l).neighborFinset v = G.neighborFinset v := by
  ext u
  simp only [SimpleGraph.mem_neighborFinset, perpRewire_adj, ne_eq, Sym2.eq_iff,
    hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, false_and, or_self, or_false, and_true, not_false_eq_true]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.ne, h⟩⟩

/-- **Exact degree preservation** under valid perpendicular double-edge-swap rewiring
`perpRewire G i j k l`. -/
theorem degree_perpRewire {G : SimpleGraph V} {i j k l : V}
    [DecidableRel G.Adj] [DecidableRel (perpRewire G i j k l).Adj]
    (h : IsValidPerpRewire G i j k l) (v : V) :
    (perpRewire G i j k l).degree v = G.degree v := by
  classical
  have hnb := neighborFinset_perpRewire_of_mem h
  rcases h with ⟨hij, hik, hil, hjk, hjl, hkl, hadj_ij, hadj_kl, hna_ik, hna_jl⟩
  by_cases hvi : v = i
  · subst hvi
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb.1]
    have hk_not : k ∉ (G.neighborFinset v).erase j := fun hm ↦
      hna_ik ((G.mem_neighborFinset v k).mp (Finset.mem_erase.mp hm).2)
    have hj_mem : j ∈ G.neighborFinset v := (G.mem_neighborFinset v j).mpr hadj_ij
    rw [Finset.card_insert_of_notMem hk_not, Finset.card_erase_of_mem hj_mem,
      SimpleGraph.card_neighborFinset_eq_degree]
    have hpos : 0 < G.degree v := Finset.card_pos.mpr ⟨j, hj_mem⟩
    omega
  · by_cases hvj : v = j
    · subst hvj
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb.2.1]
      have hl_not : l ∉ (G.neighborFinset v).erase i := fun hm ↦
        hna_jl ((G.mem_neighborFinset v l).mp (Finset.mem_erase.mp hm).2)
      have hi_mem : i ∈ G.neighborFinset v := (G.mem_neighborFinset v i).mpr hadj_ij.symm
      rw [Finset.card_insert_of_notMem hl_not, Finset.card_erase_of_mem hi_mem,
        SimpleGraph.card_neighborFinset_eq_degree]
      have hpos : 0 < G.degree v := Finset.card_pos.mpr ⟨i, hi_mem⟩
      omega
    · by_cases hvk : v = k
      · subst hvk
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb.2.2.1]
        have hi_not : i ∉ (G.neighborFinset v).erase l := fun hm ↦
          hna_ik ((G.mem_neighborFinset v i).mp (Finset.mem_erase.mp hm).2).symm
        have hl_mem : l ∈ G.neighborFinset v := (G.mem_neighborFinset v l).mpr hadj_kl
        rw [Finset.card_insert_of_notMem hi_not, Finset.card_erase_of_mem hl_mem,
          SimpleGraph.card_neighborFinset_eq_degree]
        have hpos : 0 < G.degree v := Finset.card_pos.mpr ⟨l, hl_mem⟩
        omega
      · by_cases hvl : v = l
        · subst hvl
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb.2.2.2]
          have hj_not : j ∉ (G.neighborFinset v).erase k := fun hm ↦
            hna_jl ((G.mem_neighborFinset v j).mp (Finset.mem_erase.mp hm).2).symm
          have hk_mem : k ∈ G.neighborFinset v := (G.mem_neighborFinset v k).mpr hadj_kl.symm
          rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hk_mem,
            SimpleGraph.card_neighborFinset_eq_degree]
          have hpos : 0 < G.degree v := Finset.card_pos.mpr ⟨k, hk_mem⟩
          omega
        · rw [← SimpleGraph.card_neighborFinset_eq_degree,
            neighborFinset_perpRewire_of_notMem ⟨hvi, hvj, hvk, hvl⟩,
            SimpleGraph.card_neighborFinset_eq_degree]

/-- **Exact degree preservation** under valid crosswise double-edge-swap rewiring
`crossRewire G i j k l`. -/
theorem degree_crossRewire {G : SimpleGraph V} {i j k l : V}
    [instG : DecidableRel G.Adj] [instC : DecidableRel (crossRewire G i j k l).Adj]
    (h : IsValidCrossRewire G i j k l) (v : V) :
    (crossRewire G i j k l).degree v = G.degree v :=
  @degree_perpRewire V _ G i j l k instG instC ((isValidCrossRewire_iff_perp G i j k l).mp h) v

/-- Edge-count preservation under valid perpendicular double-edge-swap rewiring. -/
theorem card_edgeFinset_perpRewire {G : SimpleGraph V} {i j k l : V}
    [DecidableRel G.Adj] [DecidableRel (perpRewire G i j k l).Adj]
    (h : IsValidPerpRewire G i j k l) :
    (perpRewire G i j k l).edgeFinset.card = G.edgeFinset.card := by
  have h1 := (perpRewire G i j k l).sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  have hsum : (∑ v : V, (perpRewire G i j k l).degree v) = ∑ v : V, G.degree v :=
    Finset.sum_congr rfl fun v _ ↦ degree_perpRewire h v
  omega

end DegreePreservation

end Rewiring

/-! ### 3. Irreducibility of the Double-Edge-Swap Switch Graph (Greenhill 2015) -/

section SwitchConnectivity

/-- Single-step relation `PerpRewireStep G₁ G₂` asserting that `G₂` is obtained from `G₁` by one
valid perpendicular double-edge-swap rewiring. -/
def PerpRewireStep {V : Type*} (G₁ G₂ : SimpleGraph V) : Prop :=
  ∃ i j k l : V, IsValidPerpRewire G₁ i j k l ∧ G₂ = perpRewire G₁ i j k l

/-- Reachability `PerpRewireReachable G₁ G₂` via finite sequences of valid perpendicular
double-edge-swap rewirings. -/
def PerpRewireReachable {V : Type*} (G₁ G₂ : SimpleGraph V) : Prop :=
  Relation.ReflTransGen PerpRewireStep G₁ G₂

/-- Reflexivity of `PerpRewireReachable`. -/
theorem perpRewireReachable_refl {V : Type*} (G : SimpleGraph V) :
    PerpRewireReachable G G :=
  Relation.ReflTransGen.refl

/-- Transitivity of `PerpRewireReachable`. -/
theorem perpRewireReachable_trans {V : Type*} {G₁ G₂ G₃ : SimpleGraph V}
    (h12 : PerpRewireReachable G₁ G₂) (h23 : PerpRewireReachable G₂ G₃) :
    PerpRewireReachable G₁ G₃ :=
  Relation.ReflTransGen.trans h12 h23

/-- Symmetry of `PerpRewireStep`. -/
theorem perpRewireStep_symm {V : Type*} {G₁ G₂ : SimpleGraph V} (h : PerpRewireStep G₁ G₂) :
    PerpRewireStep G₂ G₁ := by
  rcases h with ⟨i, j, k, l, hval, rfl⟩
  exact ⟨i, k, j, l, isValidPerpRewire_symm hval, (perpRewire_perpRewire hval).symm⟩

/-- Symmetry of `PerpRewireReachable`. -/
theorem perpRewireReachable_symm {V : Type*} {G₁ G₂ : SimpleGraph V}
    (h : PerpRewireReachable G₁ G₂) :
    PerpRewireReachable G₂ G₁ := by
  induction h with
  | refl => exact perpRewireReachable_refl _
  | tail _ hstep ih => exact perpRewireReachable_trans (Relation.ReflTransGen.single
      (perpRewireStep_symm hstep)) ih

/-- Every graph reachable by double-edge swaps has the exact same degree sequence. -/
theorem degree_eq_of_perpRewireReachable {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : PerpRewireReachable G₁ G₂) (v : V) :
    G₁.degree v = G₂.degree v := by
  rw [← G₁.ncard_neighborSet v, ← G₂.ncard_neighborSet v]
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rfl
  | @head G_a G_b hstep _ ih =>
    rcases hstep with ⟨i, j, k, l, hval, rfl⟩
    let _ : DecidableRel G_a.Adj := Classical.decRel G_a.Adj
    let _ : DecidableRel (perpRewire G_a i j k l).Adj :=
      Classical.decRel (perpRewire G_a i j k l).Adj
    have h1 := G_a.ncard_neighborSet v
    have h2 := (perpRewire G_a i j k l).ncard_neighborSet v
    have h3 := degree_perpRewire hval v
    omega

private lemma isValidPerpRewire_map {V W : Type*} (e : V ≃ W) {G : SimpleGraph V}
    {i j k l : V} (h : IsValidPerpRewire G i j k l) :
    IsValidPerpRewire (G.map e.toEmbedding) (e i) (e j) (e k) (e l) := by
  rcases h with ⟨hij, hik, hil, hjk, hjl, hkl, hadj_ij, hadj_kl, hna_ik, hna_jl⟩
  simp only [isValidPerpRewire_iff, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
  refine ⟨e.injective.ne hij, e.injective.ne hik, e.injective.ne hil, e.injective.ne hjk,
    e.injective.ne hjl, e.injective.ne hkl, ⟨i, j, hadj_ij, rfl, rfl⟩,
    ⟨k, l, hadj_kl, rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    rw [e.injective.eq_iff] at ha hb
    subst ha hb
    exact hna_ik hab
  · rintro ⟨a, b, hab, ha, hb⟩
    rw [e.injective.eq_iff] at ha hb
    subst ha hb
    exact hna_jl hab

private lemma perpRewire_map {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) (i j k l : V) :
    (perpRewire G i j k l).map e.toEmbedding =
      perpRewire (G.map e.toEmbedding) (e i) (e j) (e k) (e l) := by
  ext u v
  simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply, perpRewire_adj]
  constructor
  · rintro ⟨a, b, ⟨hab, hcase⟩, rfl, rfl⟩
    refine ⟨e.injective.ne hab, ?_⟩
    rcases hcase with ⟨hadj, h1, h2⟩ | h1 | h2
    · refine Or.inl ⟨⟨a, b, hadj, rfl, rfl⟩, ?_, ?_⟩
      · intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          simp only [e.injective.eq_iff] at ha hb <;>
          exact h1 (by simp [ha, hb])
      · intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          simp only [e.injective.eq_iff] at ha hb <;>
          exact h2 (by simp [ha, hb])
    · rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro ⟨huv, hcase⟩
    refine ⟨e.symm u, e.symm v, ⟨e.symm.injective.ne huv, ?_⟩,
      e.apply_symm_apply u, e.apply_symm_apply v⟩
    rcases hcase with ⟨⟨a, b, hadj, ha, hb⟩, h1, h2⟩ | h1 | h2
    · have ha' : e.symm u = a := e.symm_apply_eq.mpr ha.symm
      have hb' : e.symm v = b := e.symm_apply_eq.mpr hb.symm
      subst ha' hb'
      refine Or.inl ⟨hadj, ?_, ?_⟩
      · intro heq
        apply h1
        rw [Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨h_1, h_2⟩ | ⟨h_1, h_2⟩
        · exact Or.inl ⟨e.symm_apply_eq.mp h_1, e.symm_apply_eq.mp h_2⟩
        · exact Or.inr ⟨e.symm_apply_eq.mp h_1, e.symm_apply_eq.mp h_2⟩
      · intro heq
        apply h2
        rw [Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨h_1, h_2⟩ | ⟨h_1, h_2⟩
        · exact Or.inl ⟨e.symm_apply_eq.mp h_1, e.symm_apply_eq.mp h_2⟩
        · exact Or.inr ⟨e.symm_apply_eq.mp h_1, e.symm_apply_eq.mp h_2⟩
    · rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma perpRewireReachable_map {V W : Type*} (e : V ≃ W) {G₁ G₂ : SimpleGraph V}
    (h : PerpRewireReachable G₁ G₂) :
    PerpRewireReachable (G₁.map e.toEmbedding) (G₂.map e.toEmbedding) := by
  induction h with
  | refl => exact perpRewireReachable_refl _
  | tail _ hstep ih =>
    rcases hstep with ⟨i, j, k, l, hval, rfl⟩
    exact perpRewireReachable_trans ih (Relation.ReflTransGen.single
      ⟨e i, e j, e k, e l, isValidPerpRewire_map e hval, perpRewire_map e _ i j k l⟩)

private lemma isValidPerpRewire_comap_succ {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {i j k l : Fin n} (h : IsValidPerpRewire (G.comap Fin.succ) i j k l) :
    IsValidPerpRewire G i.succ j.succ k.succ l.succ := by
  rcases h with ⟨hij, hik, hil, hjk, hjl, hkl, hadj_ij, hadj_kl, hna_ik, hna_jl⟩
  exact ⟨Fin.succ_injective _ |>.ne hij, Fin.succ_injective _ |>.ne hik,
    Fin.succ_injective _ |>.ne hil, Fin.succ_injective _ |>.ne hjk,
    Fin.succ_injective _ |>.ne hjl, Fin.succ_injective _ |>.ne hkl,
    hadj_ij, hadj_kl, hna_ik, hna_jl⟩

private lemma perpRewire_comap_succ {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (i j k l : Fin n) :
    (perpRewire G i.succ j.succ k.succ l.succ).comap Fin.succ =
      perpRewire (G.comap Fin.succ) i j k l := by
  ext u v
  simp only [SimpleGraph.comap_adj, perpRewire_adj, ne_eq,
    (Fin.succ_injective (n := n)).ne_iff, Sym2.eq_iff, Fin.succ_inj]

private lemma perpRewireReachable_lift_succ {n : ℕ} {G₁ G₂ : SimpleGraph (Fin (n + 1))}
    (h0 : ∀ x : Fin (n + 1), G₁.Adj 0 x ↔ G₂.Adj 0 x)
    (hsub : PerpRewireReachable (G₁.comap Fin.succ) (G₂.comap Fin.succ)) :
    PerpRewireReachable G₁ G₂ := by
  have hgen : ∀ H₁ H₂ : SimpleGraph (Fin n), PerpRewireReachable H₁ H₂ →
      ∀ G : SimpleGraph (Fin (n + 1)), G.comap Fin.succ = H₁ →
        ∃ G' : SimpleGraph (Fin (n + 1)), PerpRewireReachable G G' ∧
          (∀ x : Fin (n + 1), G.Adj 0 x ↔ G'.Adj 0 x) ∧ G'.comap Fin.succ = H₂ := by
    intro H₁ H₂ hr
    induction hr with
    | refl =>
      intro G hG
      exact ⟨G, perpRewireReachable_refl G, fun _ ↦ Iff.rfl, hG⟩
    | @tail B C _ hstep ih =>
      intro G hG
      obtain ⟨G_B, hGB_reach, hGB_0, hGB_comap⟩ := ih G hG
      rcases hstep with ⟨i, j, k, l, hval, rfl⟩
      have hval' : IsValidPerpRewire G_B i.succ j.succ k.succ l.succ :=
        isValidPerpRewire_comap_succ (hGB_comap ▸ hval)
      refine ⟨perpRewire G_B i.succ j.succ k.succ l.succ,
        perpRewireReachable_trans hGB_reach (Relation.ReflTransGen.single
          ⟨i.succ, j.succ, k.succ, l.succ, hval', rfl⟩),
        fun x ↦ ?_, ?_⟩
      · rw [hGB_0 x]
        simp only [perpRewire_adj, ne_eq, Sym2.eq_iff]
        constructor
        · intro hx
          refine ⟨hx.ne, Or.inl ⟨hx, ?_, ?_⟩⟩ <;>
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact Fin.succ_ne_zero _ h1.symm
            · exact Fin.succ_ne_zero _ h1.symm
        · rintro ⟨_, (⟨hx, _⟩ | ⟨⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨⟨h1, _⟩ | ⟨h1, _⟩⟩)⟩
          · exact hx
          · exact absurd h1.symm (Fin.succ_ne_zero _)
          · exact absurd h1.symm (Fin.succ_ne_zero _)
          · exact absurd h1.symm (Fin.succ_ne_zero _)
          · exact absurd h1.symm (Fin.succ_ne_zero _)
      · rw [perpRewire_comap_succ G_B i j k l, hGB_comap]
  obtain ⟨G', hreach, h0', hcomap'⟩ := hgen (G₁.comap Fin.succ) (G₂.comap Fin.succ) hsub G₁ rfl
  have heq : G' = G₂ := by
    ext u v
    induction u using Fin.cases with
    | zero =>
      rw [← h0' v, h0 v]
    | succ u' =>
      induction v using Fin.cases with
      | zero =>
        rw [G'.adj_comm, ← h0' u'.succ, h0 u'.succ, G₂.adj_comm]
      | succ v' =>
        have h1 := congrArg (fun H : SimpleGraph (Fin n) ↦ H.Adj u' v') hcomap'
        simpa using h1
  exact heq ▸ hreach

private lemma exists_perpRewire_to_initial_neighbors {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] (hant : Antitone (fun i : Fin (n + 1) ↦ G.degree i)) :
    ∃ G' : SimpleGraph (Fin (n + 1)), PerpRewireReachable G G' ∧
      ∀ a : Fin (n + 1), G'.Adj 0 a ↔ 0 < a.val ∧ a.val ≤ G.degree 0 := by
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun a : Fin (n + 1) ↦ 0 < a.val ∧ a.val ≤ G.degree 0
  have hScard : S.card = G.degree 0 := by
    have hlt : G.degree 0 < n + 1 := by simpa using G.degree_lt_card_verts 0
    let f : Fin (G.degree 0) ↪ Fin (n + 1) :=
      ⟨fun k ↦ ⟨k.1 + 1, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (by simpa using Fin.mk.inj h)⟩
    have hSim : S = Finset.univ.map f := by
      ext a
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨ha0, had⟩
        have ha_lt : a.1 < n + 1 := a.isLt
        refine ⟨⟨a.1 - 1, by omega⟩, Fin.ext (by change (a.1 - 1) + 1 = a.1; omega)⟩
      · rintro ⟨k, rfl⟩
        exact ⟨Nat.succ_pos k.1, k.2⟩
    rw [hSim, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hind : ∀ m : ℕ, ∀ H : SimpleGraph (Fin (n + 1)), [DecidableRel H.Adj] →
      (∀ v, H.degree v = G.degree v) → (S \ H.neighborFinset 0).card ≤ m →
      ∃ G' : SimpleGraph (Fin (n + 1)), PerpRewireReachable H G' ∧
        ∀ a : Fin (n + 1), G'.Adj 0 a ↔ 0 < a.val ∧ a.val ≤ G.degree 0 := by
    intro m
    induction m with
    | zero =>
      intro H _ hdeg hm
      have hdiff0 : S \ H.neighborFinset 0 = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
      have hsub : S ⊆ H.neighborFinset 0 := Finset.sdiff_eq_empty_iff_subset.mp hdiff0
      have heq : H.neighborFinset 0 = S := by
        refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg 0, hScard]
      refine ⟨H, perpRewireReachable_refl H, fun a ↦ ?_⟩
      have hm_iff := Finset.ext_iff.mp heq a
      simpa [S] using hm_iff
    | succ m ih =>
      intro H _ hdeg hm
      by_cases h0 : (S \ H.neighborFinset 0).card = 0
      · exact ih H hdeg (by omega)
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have haS : a ∈ S := (Finset.mem_sdiff.mp ha).1
        have haN : a ∉ H.neighborFinset 0 := (Finset.mem_sdiff.mp ha).2
        have hNcard : (H.neighborFinset 0).card = S.card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg 0, hScard]
        have hdiff_pos : 0 < (H.neighborFinset 0 \ S).card := by
          have h1 := Finset.card_sdiff_add_card_inter S (H.neighborFinset 0)
          have h2 := Finset.card_sdiff_add_card_inter (H.neighborFinset 0) S
          rw [Finset.inter_comm] at h2
          omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hdiff_pos
        have hbN : b ∈ H.neighborFinset 0 := (Finset.mem_sdiff.mp hb).1
        have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
        have ha_prop : 0 < a.val ∧ a.val ≤ G.degree 0 := (Finset.mem_filter.mp haS).2
        have hadj_0b : H.Adj 0 b := (H.mem_neighborFinset 0 b).mp hbN
        have hna_0a : ¬ H.Adj 0 a := fun h ↦ haN ((H.mem_neighborFinset 0 a).mpr h)
        have hb_ne0 : b ≠ 0 := hadj_0b.ne.symm
        have hb_pos : 0 < b.val := Fin.pos_iff_ne_zero.mpr hb_ne0
        have hab_lt : a.val < b.val := by
          by_contra! hle
          apply hbS
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_pos, hle.trans ha_prop.2⟩
        have hdeg_ab : H.degree b ≤ H.degree a := by
          rw [hdeg a, hdeg b]
          exact hant (Fin.le_def.mpr hab_lt.le)
        have ha_ne0 : a ≠ 0 := Fin.pos_iff_ne_zero.mp ha_prop.1
        have hab_ne : a ≠ b := Fin.ne_of_lt hab_lt
        have h0_mem_b : 0 ∈ H.neighborFinset b := (H.mem_neighborFinset b 0).mpr hadj_0b.symm
        have h0_not_a : 0 ∉ H.neighborFinset a := fun h ↦
          hna_0a ((H.mem_neighborFinset a 0).mp h).symm
        have hex_c : ∃ c : Fin (n + 1),
            c ∈ H.neighborFinset a ∧ c ∉ H.neighborFinset b ∧ c ≠ b := by
          by_contra! hemp
          by_cases hba : b ∈ H.neighborFinset a
          · have ha_mem_b : a ∈ (H.neighborFinset b).erase 0 :=
              Finset.mem_erase.mpr ⟨ha_ne0, (H.mem_neighborFinset b a).mpr
                ((H.mem_neighborFinset a b).mp hba).symm⟩
            have hsub : H.neighborFinset a ⊆ insert b (((H.neighborFinset b).erase 0).erase a) := by
              intro x hx
              rcases eq_or_ne x b with rfl | hxb
              · exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                  ⟨fun hxa ↦ H.notMem_neighborFinset_self a (hxa ▸ hx),
                    Finset.mem_erase.mpr ⟨fun hx0 ↦ h0_not_a (hx0 ▸ hx),
                      by_contra fun hxb_not ↦ hxb (hemp x hx hxb_not)⟩⟩)
            have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
            rw [Finset.card_erase_of_mem ha_mem_b, Finset.card_erase_of_mem h0_mem_b,
              SimpleGraph.card_neighborFinset_eq_degree,
              SimpleGraph.card_neighborFinset_eq_degree] at hcard_le
            have hpos_b0 : 0 < ((H.neighborFinset b).erase 0).card :=
              Finset.card_pos.mpr ⟨a, ha_mem_b⟩
            rw [Finset.card_erase_of_mem h0_mem_b,
              SimpleGraph.card_neighborFinset_eq_degree] at hpos_b0
            omega
          · have hsub : H.neighborFinset a ⊆ (H.neighborFinset b).erase 0 := by
              intro x hx
              refine Finset.mem_erase.mpr ⟨fun hx0 ↦ h0_not_a (hx0 ▸ hx), ?_⟩
              by_contra hxb_not
              exact hba (hemp x hx hxb_not ▸ hx)
            have hcard_le := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem h0_mem_b, SimpleGraph.card_neighborFinset_eq_degree,
              SimpleGraph.card_neighborFinset_eq_degree] at hcard_le
            have hpos_b : 0 < H.degree b := Finset.card_pos.mpr ⟨0, h0_mem_b⟩
            omega
        obtain ⟨c, hc_a, hc_b, hc_ne_b⟩ := hex_c
        have hadj_ac : H.Adj a c := (H.mem_neighborFinset a c).mp hc_a
        have hna_bc : ¬ H.Adj b c := fun h ↦ hc_b ((H.mem_neighborFinset b c).mpr h)
        have hc_ne0 : c ≠ 0 := fun h ↦ h0_not_a (h ▸ hc_a)
        have hval : IsValidPerpRewire H 0 b a c :=
          ⟨hb_ne0.symm, ha_ne0.symm, hc_ne0.symm, hab_ne.symm, hc_ne_b.symm, hadj_ac.ne,
            hadj_0b, hadj_ac, hna_0a, hna_bc⟩
        let H' := perpRewire H 0 b a c
        classical
        have hdeg' : ∀ v, H'.degree v = G.degree v := fun v ↦
          (degree_perpRewire hval v).trans (hdeg v)
        have hnb0 : H'.neighborFinset 0 = insert a ((H.neighborFinset 0).erase b) :=
          (neighborFinset_perpRewire_of_mem hval).1
        have hsub_sdiff : S \ H'.neighborFinset 0 = (S \ H.neighborFinset 0).erase a := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_erase, hnb0, Finset.mem_insert, not_or, not_and]
          constructor
          · rintro ⟨hxS, hxa, hxb⟩
            refine ⟨hxa, hxS, fun hxN ↦ ?_⟩
            rcases eq_or_ne x b with rfl | hxb'
            · exact hbS hxS
            · exact hxb hxb' hxN
          · rintro ⟨hxa, hxS, hxN⟩
            exact ⟨hxS, hxa, fun _ hxN' ↦ hxN hxN'⟩
        have hcard_lt : (S \ H'.neighborFinset 0).card ≤ m := by
          rw [hsub_sdiff, Finset.card_erase_of_mem ha]
          omega
        obtain ⟨G', hG'reach, hG'adj⟩ := ih H' hdeg' hcard_lt
        exact ⟨G', perpRewireReachable_trans (Relation.ReflTransGen.single
          ⟨0, b, a, c, hval, rfl⟩) hG'reach, hG'adj⟩
  exact hind (S \ G.neighborFinset 0).card G (fun _ ↦ rfl) le_rfl

private lemma exists_perm_antitone {α : Type*} [Fintype α] (f : α → ℕ) :
    ∃ e : Fin (Fintype.card α) ≃ α, Antitone (f ∘ e) := by
  classical
  let l : List α := (Finset.univ.toList).mergeSort (fun a b ↦ decide (f b ≤ f a))
  have hperm : l.Perm Finset.univ.toList := List.mergeSort_perm _ _
  have hnodup : l.Nodup := hperm.nodup_iff.mpr Finset.univ.nodup_toList
  have hlen : l.length = Fintype.card α := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  let toFun : Fin (Fintype.card α) → α := fun i ↦ l[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)
  have hinj : Function.Injective toFun := fun i j hij ↦
    Fin.ext (hnodup.getElem_inj_iff.mp hij)
  have hbij : Function.Bijective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, Fintype.card_fin _⟩
  let e : Fin (Fintype.card α) ≃ α := Equiv.ofBijective toFun hbij
  refine ⟨e, fun i j hij ↦ ?_⟩
  have hsorted : l.Pairwise (fun a b ↦ f b ≤ f a) := by
    simpa [decide_eq_true_eq] using
      List.pairwise_mergeSort (le := fun a b : α ↦ decide (f b ≤ f a))
        (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
        (fun a b ↦ by by_cases h : f b ≤ f a <;> simp [h]; omega) Finset.univ.toList
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsorted i.1 j.1
      (Nat.lt_of_lt_of_eq i.2 hlen.symm) (Nat.lt_of_lt_of_eq j.2 hlen.symm) hlt

private theorem perpRewireReachable_of_degree_eq_fin :
    ∀ (n : ℕ) (G₁ G₂ : SimpleGraph (Fin n)) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
      (∀ v : Fin n, G₁.degree v = G₂.degree v) → PerpRewireReachable G₁ G₂
  | 0, G₁, G₂, _, _, _ => by
    have heq : G₁ = G₂ := Subsingleton.elim G₁ G₂
    exact heq ▸ perpRewireReachable_refl G₁
  | n + 1, G₁, G₂, _, _, hdeg => by
    classical
    obtain ⟨π₀, hant₀⟩ := exists_perm_antitone (fun v : Fin (n + 1) ↦ G₁.degree v)
    let π : Fin (n + 1) ≃ Fin (n + 1) :=
      (finCongr (Fintype.card_fin (n + 1))).symm.trans π₀
    have hant : Antitone (fun i : Fin (n + 1) ↦ G₁.degree (π i)) := fun i j hij ↦
      hant₀ (Fin.le_def.mpr hij)
    let H₁ : SimpleGraph (Fin (n + 1)) := G₁.map π.symm.toEmbedding
    let H₂ : SimpleGraph (Fin (n + 1)) := G₂.map π.symm.toEmbedding
    have hdeg_H₁ : ∀ i : Fin (n + 1), H₁.degree i = G₁.degree (π i) := fun i ↦ by
      have h1 : H₁.degree (π.symm (π i)) = G₁.degree (π i) :=
        G₁.degree_map_apply π.symm.toEmbedding (π i)
      convert h1
      exact (π.symm_apply_apply i).symm
    have hdeg_H₂ : ∀ i : Fin (n + 1), H₂.degree i = G₂.degree (π i) := fun i ↦ by
      have h1 : H₂.degree (π.symm (π i)) = G₂.degree (π i) :=
        G₂.degree_map_apply π.symm.toEmbedding (π i)
      convert h1
      exact (π.symm_apply_apply i).symm
    have hant_H₁ : Antitone (fun i : Fin (n + 1) ↦ H₁.degree i) := fun i j hij ↦ by
      dsimp only
      rw [hdeg_H₁ i, hdeg_H₁ j]
      exact hant hij
    have hdeg_eq_H : ∀ i : Fin (n + 1), H₁.degree i = H₂.degree i := fun i ↦ by
      rw [hdeg_H₁ i, hdeg_H₂ i, hdeg (π i)]
    have hant_H₂ : Antitone (fun i : Fin (n + 1) ↦ H₂.degree i) := fun i j hij ↦ by
      dsimp only
      rw [← hdeg_eq_H i, ← hdeg_eq_H j]
      exact hant_H₁ hij
    obtain ⟨H₁', hreach₁, hadj₁⟩ := exists_perpRewire_to_initial_neighbors H₁ hant_H₁
    obtain ⟨H₂', hreach₂, hadj₂⟩ := exists_perpRewire_to_initial_neighbors H₂ hant_H₂
    have h0_eq : ∀ a : Fin (n + 1), H₁'.Adj 0 a ↔ H₂'.Adj 0 a := fun a ↦ by
      rw [hadj₁ a, hadj₂ a, hdeg_eq_H 0]
    have hdeg_H₁' : ∀ i : Fin (n + 1), H₁'.degree i = H₁.degree i := fun i ↦
      (degree_eq_of_perpRewireReachable hreach₁ i).symm
    have hdeg_H₂' : ∀ i : Fin (n + 1), H₂'.degree i = H₂.degree i := fun i ↦
      (degree_eq_of_perpRewireReachable hreach₂ i).symm
    have hdeg_sub : ∀ i : Fin n,
        (H₁'.comap Fin.succ).degree i = (H₂'.comap Fin.succ).degree i := by
      intro i
      have hcard1 : (H₁'.neighborFinset i.succ).card =
          ((H₁'.comap Fin.succ).neighborFinset i).card +
            if H₁'.Adj 0 i.succ then 1 else 0 := by
        have hpart : H₁'.neighborFinset i.succ =
            ((H₁'.comap Fin.succ).neighborFinset i).map (Fin.succEmb n) ∪
              if H₁'.Adj 0 i.succ then {0} else ∅ := by
          ext x
          induction x using Fin.cases with
          | zero =>
            rw [H₁'.adj_comm 0 i.succ]
            split_ifs with h <;> simp [SimpleGraph.mem_neighborFinset, h]
          | succ x' =>
            split_ifs <;> simp [SimpleGraph.mem_neighborFinset]
        have hdisj : Disjoint (((H₁'.comap Fin.succ).neighborFinset i).map (Fin.succEmb n))
            (if H₁'.Adj 0 i.succ then ({0} : Finset (Fin (n + 1))) else ∅) := by
          split_ifs
          · simp [Finset.disjoint_singleton_right]
          · exact Finset.disjoint_empty_right _
        rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map]
        split_ifs <;> simp
      have hcard2 : (H₂'.neighborFinset i.succ).card =
          ((H₂'.comap Fin.succ).neighborFinset i).card +
            if H₂'.Adj 0 i.succ then 1 else 0 := by
        have hpart : H₂'.neighborFinset i.succ =
            ((H₂'.comap Fin.succ).neighborFinset i).map (Fin.succEmb n) ∪
              if H₂'.Adj 0 i.succ then {0} else ∅ := by
          ext x
          induction x using Fin.cases with
          | zero =>
            rw [H₂'.adj_comm 0 i.succ]
            split_ifs with h <;> simp [SimpleGraph.mem_neighborFinset, h]
          | succ x' =>
            split_ifs <;> simp [SimpleGraph.mem_neighborFinset]
        have hdisj : Disjoint (((H₂'.comap Fin.succ).neighborFinset i).map (Fin.succEmb n))
            (if H₂'.Adj 0 i.succ then ({0} : Finset (Fin (n + 1))) else ∅) := by
          split_ifs
          · simp [Finset.disjoint_singleton_right]
          · exact Finset.disjoint_empty_right _
        rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map]
        split_ifs <;> simp
      simp only [SimpleGraph.card_neighborFinset_eq_degree] at hcard1 hcard2
      have hd12 : H₁'.degree i.succ = H₂'.degree i.succ :=
        (hdeg_H₁' i.succ).trans ((hdeg_eq_H i.succ).trans (hdeg_H₂' i.succ).symm)
      have hite : (if H₁'.Adj 0 i.succ then 1 else 0) = if H₂'.Adj 0 i.succ then 1 else 0 := by
        simp [h0_eq i.succ]
      omega
    have hreach_sub : PerpRewireReachable (H₁'.comap Fin.succ) (H₂'.comap Fin.succ) :=
      perpRewireReachable_of_degree_eq_fin n (H₁'.comap Fin.succ) (H₂'.comap Fin.succ) hdeg_sub
    have hreach_H : PerpRewireReachable H₁ H₂ :=
      perpRewireReachable_trans hreach₁
        (perpRewireReachable_trans (perpRewireReachable_lift_succ h0_eq hreach_sub)
          (perpRewireReachable_symm hreach₂))
    have hmap1 : H₁.map π.toEmbedding = G₁ := by
      ext u v
      simp [H₁]
    have hmap2 : H₂.map π.toEmbedding = G₂ := by
      ext u v
      simp [H₂]
    have hreach' := perpRewireReachable_map π hreach_H
    rwa [hmap1, hmap2] at hreach'

/-- **Irreducibility of the double-edge-swap switch graph** (Greenhill 2015, cited in Section 2.2
of `arXiv:2603.17584v2`): any two finite simple graphs on `V` with the same degree sequence are
reachable from one another by a finite sequence of valid perpendicular double-edge-swap rewirings.
-/
theorem perpRewireReachable_of_degree_eq {V : Type*} [Fintype V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdeg : ∀ v : V, G₁.degree v = G₂.degree v) :
    PerpRewireReachable G₁ G₂ := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let H₁ : SimpleGraph (Fin (Fintype.card V)) := G₁.map e.symm.toEmbedding
  let H₂ : SimpleGraph (Fin (Fintype.card V)) := G₂.map e.symm.toEmbedding
  have hdeg_H : ∀ i : Fin (Fintype.card V), H₁.degree i = H₂.degree i := fun i ↦ by
    have h1 : H₁.degree (e.symm (e i)) = G₁.degree (e i) :=
      G₁.degree_map_apply e.symm.toEmbedding (e i)
    have h1' : H₁.degree i = G₁.degree (e i) := by
      convert h1
      exact (e.symm_apply_apply i).symm
    have h2 : H₂.degree (e.symm (e i)) = G₂.degree (e i) :=
      G₂.degree_map_apply e.symm.toEmbedding (e i)
    have h2' : H₂.degree i = G₂.degree (e i) := by
      convert h2
      exact (e.symm_apply_apply i).symm
    rw [h1', h2', hdeg (e i)]
  have hreach := perpRewireReachable_of_degree_eq_fin (Fintype.card V) H₁ H₂ hdeg_H
  have hmap1 : H₁.map e.toEmbedding = G₁ := by
    ext u v
    simp [H₁]
  have hmap2 : H₂.map e.toEmbedding = G₂ := by
    ext u v
    simp [H₂]
  have hreach' := perpRewireReachable_map e hreach
  rwa [hmap1, hmap2] at hreach'

end SwitchConnectivity

/-! ### 4. Configuration-Model Null Ensemble Excess Statistics (Section 2.3) -/

section NullEnsemble

/-- Sample mean of a finite real ensemble of size `M`. -/
noncomputable def ensembleMean {M : ℕ} (f : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, f m) / (M : ℝ)

/-- Definitional expansion of `ensembleMean`. -/
theorem ensembleMean_def {M : ℕ} (f : Fin M → ℝ) :
    ensembleMean f = (∑ m : Fin M, f m) / (M : ℝ) :=
  rfl

/-- Clustering excess `ΔC = C_real - C_conf` relative to a degree-preserving configuration-model
ensemble (Section 2.3, `fig:real_world` in `arXiv:2603.17584v2`). -/
noncomputable def clusteringExcess {M : ℕ} (cReal : ℝ) (cConf : Fin M → ℝ) : ℝ :=
  cReal - ensembleMean cConf

/-- Definitional expansion of `clusteringExcess`. -/
theorem clusteringExcess_def {M : ℕ} (cReal : ℝ) (cConf : Fin M → ℝ) :
    clusteringExcess cReal cConf = cReal - ensembleMean cConf :=
  rfl

/-- Critical coupling excess `Δτ_c = τ_{c,real} - τ_{c,conf}` relative to a degree-preserving
configuration-model ensemble (Section 2.3, `fig:real_world` in `arXiv:2603.17584v2`). -/
noncomputable def criticalCouplingExcess {M : ℕ} (tauReal : ℝ) (tauConf : Fin M → ℝ) : ℝ :=
  tauReal - ensembleMean tauConf

/-- Definitional expansion of `criticalCouplingExcess`. -/
theorem criticalCouplingExcess_def {M : ℕ} (tauReal : ℝ) (tauConf : Fin M → ℝ) :
    criticalCouplingExcess tauReal tauConf = tauReal - ensembleMean tauConf :=
  rfl

private lemma ensembleMean_lt_of_forall_lt {M : ℕ} (hM : 0 < M) {x : ℝ} {f : Fin M → ℝ}
    (hf : ∀ m : Fin M, f m < x) :
    ensembleMean f < x := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hsum : (∑ m : Fin M, f m) < ∑ _m : Fin M, x :=
    Finset.sum_lt_sum_of_nonempty hne fun m _ ↦ hf m
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [ensembleMean_def, div_lt_iff₀ hMR]
  simpa [mul_comm] using hsum

/-- Positivity of `clusteringExcess` whenever the realized clustering exceeds every
configuration-model realization (`ΔC > 0` for all `M` realizations, Section 2.3). -/
theorem clusteringExcess_pos_of_forall_lt {M : ℕ} (hM : 0 < M) {cReal : ℝ}
    {cConf : Fin M → ℝ} (hc : ∀ m : Fin M, cConf m < cReal) :
    0 < clusteringExcess cReal cConf :=
  sub_pos.mpr (ensembleMean_lt_of_forall_lt hM hc)

/-- Positivity of `criticalCouplingExcess` whenever the realized critical coupling exceeds every
configuration-model realization (`Δτ_c > 0` for all `M` realizations, Section 2.3). -/
theorem criticalCouplingExcess_pos_of_forall_lt {M : ℕ} (hM : 0 < M) {tauReal : ℝ}
    {tauConf : Fin M → ℝ} (htau : ∀ m : Fin M, tauConf m < tauReal) :
    0 < criticalCouplingExcess tauReal tauConf :=
  sub_pos.mpr (ensembleMean_lt_of_forall_lt hM htau)

end NullEnsemble

end Papers.arxiv_2603_17584
