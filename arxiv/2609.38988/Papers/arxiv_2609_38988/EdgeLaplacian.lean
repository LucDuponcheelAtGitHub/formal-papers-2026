module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratibha Bhandari, Soumyendu Raha,
   "Community Detection using the Edge Laplacian Dynamics vis-a-vis Ricci Flow",
   arXiv:2609.38988v1, https://arxiv.org/abs/2609.38988v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Combinatorics.Graph.TreePacking
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Oriented Incidence Matrix and Weighted Edge Laplacian

This module formalizes the oriented edge--vertex incidence matrix, the symmetrically normalized
weighted edge Laplacian, and its algebraic and spectral-kernel foundations from Sections 4.2 and 4.3
of *Community Detection using the Edge Laplacian Dynamics vis-a-vis Ricci Flow*
(`arXiv:2609.38988v1`).

Given a finite simple graph `G : SimpleGraph V` and an orientation
`o : (Graph.ofSimpleGraph G).Orientation` of its underlying multigraph, we define:

- `edgeIncidenceMatrix G o : Matrix G.edgeSet V ℝ`, the oriented edge-by-vertex incidence matrix
  `M` with `+1` at `o.tail e` and `-1` at `o.head e`, satisfying the coboundary identity
  `(M *ᵥ f) e = f (o.tail e).1 - f (o.head e).1` and the vertex Laplacian factorization
  `Mᵀ * M = G.lapMatrix ℝ`;
- `edgeLaplacian G o wV wE` and `edgeLaplacianCLM G o wV wE`, the weighted edge Laplacian
  `L = D_e^{-1/2} M D_v Mᵀ D_e^{-1/2}` as a matrix and as a continuous linear operator on
  `EuclideanSpace ℝ G.edgeSet`;
- self-adjointness of `L` (`isSymm_edgeLaplacian`, `isSelfAdjoint_edgeLaplacianCLM`);
- positive semidefiniteness of `L` and dissipativity of `-L` (`posSemidef_edgeLaplacian`,
  `isDissipative_neg_edgeLaplacian`) via the quadratic form
  `⟪u, L u⟫_ℝ = ∑ v, wV v * (z v) ^ 2`;
- exact kernel characterization `ker(L) = D_e^{1/2} ker(Mᵀ)` (`ker_edgeLaplacianCLM_eq`), the
  first Betti dimension formula `dim ker(L) + |V| = |E| + c(G)`
  (`finrank_ker_edgeLaplacianCLM_add`), the acyclic trivial-kernel and positive-definiteness
  theorems (`ker_edgeLaplacianCLM_eq_bot_of_isAcyclic`, `posDef_edgeLaplacian_of_isAcyclic`),
  and the unit-weight lower Hodge 1-Laplacian identity `L = M * Mᵀ`
  (`edgeLaplacian_unitWeights`);
- concrete non-vacuity witnesses on the path `P₃` (trivial kernel) and triangle `K₃`
  (one-dimensional kernel spanned by a weighted cycle flow).

## Main declarations

- `Papers.arxiv_2609_38988.edgeIncidenceMatrix`,
  `Papers.arxiv_2609_38988.transpose_mul_self_edgeIncidenceMatrix_eq_lapMatrix`
- `Papers.arxiv_2609_38988.edgeLaplacian`, `Papers.arxiv_2609_38988.edgeLaplacianCLM`,
  `Papers.arxiv_2609_38988.edgeLaplacian_unitWeights`
- `Papers.arxiv_2609_38988.isSymm_edgeLaplacian`,
  `Papers.arxiv_2609_38988.isSelfAdjoint_edgeLaplacianCLM`
- `Papers.arxiv_2609_38988.inner_edgeLaplacianCLM_self_eq`,
  `Papers.arxiv_2609_38988.posSemidef_edgeLaplacian`,
  `Papers.arxiv_2609_38988.isDissipative_neg_edgeLaplacian`
- `Papers.arxiv_2609_38988.ker_edgeLaplacianCLM_eq`,
  `Papers.arxiv_2609_38988.finrank_ker_edgeLaplacianCLM_eq`,
  `Papers.arxiv_2609_38988.finrank_ker_edgeLaplacianCLM_add`,
  `Papers.arxiv_2609_38988.ker_edgeLaplacianCLM_eq_bot_of_isAcyclic`,
  `Papers.arxiv_2609_38988.posDef_edgeLaplacian_of_isAcyclic`
- `Papers.arxiv_2609_38988.exists_pathThree_trivial_ker`,
  `Papers.arxiv_2609_38988.exists_triangle_harmonic_ker`

## Source correspondence

Formalizes Sections 4.2 and 4.3 (`main.tex`, lines 345--467, and the lower Hodge 1-Laplacian
comparison at lines 329--342 and 495) of `arXiv:2609.38988v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2609_38988

/-! ### Oriented Edge--Vertex Incidence Matrix -/

section IncidenceMatrix

private lemma orientation_tail_ne_head {V : Type*} {G : SimpleGraph V}
    (o : (Graph.ofSimpleGraph G).Orientation) (e : (Graph.ofSimpleGraph G).edgeSet) :
    o.tail e ≠ o.head e := by
  intro h
  have hlink := o.isLink e
  rw [h] at hlink
  simp only [Graph.ofSimpleGraph_isLink] at hlink
  have hadj : G.Adj (o.head e).1 (o.head e).1 := by
    rw [← SimpleGraph.mem_edgeSet, ← hlink.1]
    exact hlink.2
  exact G.loopless.irrefl _ hadj

private lemma mem_edge_iff_eq_tail_or_head {V : Type*} {G : SimpleGraph V}
    (o : (Graph.ofSimpleGraph G).Orientation) (e : G.edgeSet) (v : V) :
    v ∈ (e : Sym2 V) ↔ v = (o.tail e).1 ∨ v = (o.head e).1 := by
  have he : (e : Sym2 V) = s((o.tail e).1, (o.head e).1) := (o.isLink e).1
  rw [he, Sym2.mem_iff]

/-- The oriented edge--vertex incidence matrix `M : Matrix G.edgeSet V ℝ` of an oriented simple
graph, with entry `+1` at `(e, (o.tail e).1)`, `-1` at `(e, (o.head e).1)`, and `0` elsewhere. -/
def edgeIncidenceMatrix {V : Type*} (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) : Matrix G.edgeSet V ℝ :=
  ((o.incidenceMatrix ℝ)ᵀ).submatrix
    (fun e : G.edgeSet ↦
      (⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm ▸ e.2⟩ : (Graph.ofSimpleGraph G).edgeSet))
    (fun v : V ↦
      (⟨v, (Graph.vertexSet_ofSimpleGraph G).symm ▸ Set.mem_univ v⟩ :
        (Graph.ofSimpleGraph G).vertexSet))

/-- Unfolding characterization of `edgeIncidenceMatrix`. -/
theorem edgeIncidenceMatrix_def {V : Type*} (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) :
    edgeIncidenceMatrix G o =
      ((o.incidenceMatrix ℝ)ᵀ).submatrix
        (fun e : G.edgeSet ↦
          (⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm ▸ e.2⟩ : (Graph.ofSimpleGraph G).edgeSet))
        (fun v : V ↦
          (⟨v, (Graph.vertexSet_ofSimpleGraph G).symm ▸ Set.mem_univ v⟩ :
            (Graph.ofSimpleGraph G).vertexSet)) := by
  rw [edgeIncidenceMatrix]

/-- Entrywise `if`-`then`-`else` evaluation of `edgeIncidenceMatrix`. -/
theorem edgeIncidenceMatrix_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (e : G.edgeSet) (v : V) :
    edgeIncidenceMatrix G o e v =
      (if (o.tail e).1 = v then (1 : ℝ) else 0) -
        (if (o.head e).1 = v then (1 : ℝ) else 0) := by
  rw [edgeIncidenceMatrix_def, Matrix.submatrix_apply, Matrix.transpose_apply,
    o.incidenceMatrix_apply]
  simp only [Subtype.ext_iff]
  rfl

/-- Entry `(e, (o.tail e).1)` of `edgeIncidenceMatrix` equals `1`. -/
@[simp, grind =]
theorem edgeIncidenceMatrix_apply_tail {V : Type*} (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (e : G.edgeSet) :
    edgeIncidenceMatrix G o e (o.tail e).1 = 1 := by
  rw [edgeIncidenceMatrix_def, Matrix.submatrix_apply, Matrix.transpose_apply]
  exact o.incidenceMatrix_apply_tail_of_ne (orientation_tail_ne_head o e)

/-- Entry `(e, (o.head e).1)` of `edgeIncidenceMatrix` equals `-1`. -/
@[simp, grind =]
theorem edgeIncidenceMatrix_apply_head {V : Type*} (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (e : G.edgeSet) :
    edgeIncidenceMatrix G o e (o.head e).1 = -1 := by
  rw [edgeIncidenceMatrix_def, Matrix.submatrix_apply, Matrix.transpose_apply]
  exact o.incidenceMatrix_apply_head_of_ne (orientation_tail_ne_head o e)

/-- If `v` is neither the tail nor the head of `e`, entry `(e, v)` of `edgeIncidenceMatrix`
is `0`. -/
theorem edgeIncidenceMatrix_apply_of_ne {V : Type*} (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) {v : V} {e : G.edgeSet}
    (ht : (o.tail e).1 ≠ v) (hh : (o.head e).1 ≠ v) :
    edgeIncidenceMatrix G o e v = 0 := by
  rw [edgeIncidenceMatrix_def, Matrix.submatrix_apply, Matrix.transpose_apply]
  exact o.incidenceMatrix_apply_of_ne
    (fun h ↦ ht (congrArg Subtype.val h)) (fun h ↦ hh (congrArg Subtype.val h))

/-- If `v` is not an endpoint of `e`, entry `(e, v)` of `edgeIncidenceMatrix` is `0`. -/
@[simp, grind =]
theorem edgeIncidenceMatrix_apply_of_not_mem {V : Type*} (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) {v : V} {e : G.edgeSet}
    (hv : v ∉ (e : Sym2 V)) :
    edgeIncidenceMatrix G o e v = 0 := by
  refine edgeIncidenceMatrix_apply_of_ne G o ?_ ?_
  · intro h
    exact hv ((mem_edge_iff_eq_tail_or_head o e v).mpr (Or.inl h.symm))
  · intro h
    exact hv ((mem_edge_iff_eq_tail_or_head o e v).mpr (Or.inr h.symm))

/-- Reversing the orientation negates `edgeIncidenceMatrix`. -/
@[simp]
theorem edgeIncidenceMatrix_reverse {V : Type*} (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) :
    edgeIncidenceMatrix G o.reverse = -edgeIncidenceMatrix G o := by
  ext e v
  rw [edgeIncidenceMatrix_def, Matrix.neg_apply, edgeIncidenceMatrix_def, Matrix.submatrix_apply,
    Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.transpose_apply,
    Graph.Orientation.incidenceMatrix_reverse, Matrix.neg_apply]

/-- Every row of `edgeIncidenceMatrix` sums to `0`. -/
@[simp]
theorem sum_edgeIncidenceMatrix_row {V : Type*} [Fintype V] (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (e : G.edgeSet) :
    ∑ v : V, edgeIncidenceMatrix G o e v = 0 := by
  classical
  simp_rw [edgeIncidenceMatrix_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, sub_self]

/-- Multiplying `edgeIncidenceMatrix` on the right by a vertex potential `f : V → ℝ` yields the
discrete coboundary `(M *ᵥ f) e = f (o.tail e).1 - f (o.head e).1`. -/
@[simp]
theorem edgeIncidenceMatrix_mulVec_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (f : V → ℝ) (e : G.edgeSet) :
    (edgeIncidenceMatrix G o *ᵥ f) e = f (o.tail e).1 - f (o.head e).1 := by
  classical
  simp only [mulVec, dotProduct, edgeIncidenceMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Multiplying `(edgeIncidenceMatrix G o)ᵀ` on the right by an edge flow `x : G.edgeSet → ℝ`
computes the net divergence (outflow minus inflow) at each vertex. -/
theorem transpose_mulVec_edgeIncidenceMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (o : (Graph.ofSimpleGraph G).Orientation)
    (x : G.edgeSet → ℝ) (v : V) :
    ((edgeIncidenceMatrix G o)ᵀ *ᵥ x) v =
      (∑ e : G.edgeSet with (o.tail e).1 = v, x e) -
        ∑ e : G.edgeSet with (o.head e).1 = v, x e := by
  simp only [mulVec, dotProduct, Matrix.transpose_apply, edgeIncidenceMatrix_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  congr 1 <;> exact (Finset.sum_filter _ _).symm

/-- For any finite simple graph `G` and orientation `o`, `(Mᵀ * M)` equals the combinatorial
graph Laplacian `G.lapMatrix ℝ`. -/
theorem transpose_mul_self_edgeIncidenceMatrix_eq_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (o : (Graph.ofSimpleGraph G).Orientation) :
    (edgeIncidenceMatrix G o)ᵀ * edgeIncidenceMatrix G o = G.lapMatrix ℝ := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  rcases eq_or_ne u v with rfl | huv
  · have hdiag : ∀ e : G.edgeSet,
        edgeIncidenceMatrix G o e u * edgeIncidenceMatrix G o e u =
          if u ∈ (e : Sym2 V) then (1 : ℝ) else 0 := fun e ↦ by
      by_cases ht : (o.tail e).1 = u
      · rw [← ht, edgeIncidenceMatrix_apply_tail, one_mul,
          ite_eq_left_iff.mpr fun h ↦ (h ((mem_edge_iff_eq_tail_or_head o e _).mpr
            (Or.inl rfl))).elim]
      · by_cases hh : (o.head e).1 = u
        · rw [← hh, edgeIncidenceMatrix_apply_head,
            ite_eq_left_iff.mpr fun h ↦ (h ((mem_edge_iff_eq_tail_or_head o e _).mpr
              (Or.inr rfl))).elim]
          norm_num
        · have hnot : u ∉ (e : Sym2 V) := by
            rw [mem_edge_iff_eq_tail_or_head]
            exact not_or.mpr ⟨Ne.symm ht, Ne.symm hh⟩
          rw [edgeIncidenceMatrix_apply_of_ne G o ht hh, mul_zero,
            ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
    simp_rw [hdiag, ite_true, G.loopless.irrefl u, ite_false, sub_zero, Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun e : G.edgeSet ↦ u ∈ (e : Sym2 V))).card =
        G.degree u := by
      rw [← G.card_incidenceSet_eq_degree, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨e, he⟩ ↦ ⟨e.1, e.2, (Finset.mem_filter.mp he).2⟩
          invFun := fun ⟨e, he1, he2⟩ ↦
            ⟨⟨e, he1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    exact congrArg Nat.cast hcard
  · rw [ite_eq_right_iff.mpr (fun h ↦ (huv h).elim), zero_sub]
    by_cases hadj : G.Adj u v
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hadj).elim]
      let e₀ : G.edgeSet := ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr hadj⟩
      rw [Finset.sum_eq_single e₀]
      · have hends : (o.tail e₀).1 = u ∧ (o.head e₀).1 = v ∨
            (o.tail e₀).1 = v ∧ (o.head e₀).1 = u :=
          Sym2.eq_iff.mp (o.isLink e₀).1.symm
        rcases hends with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · rw [← ht, ← hh, edgeIncidenceMatrix_apply_tail, edgeIncidenceMatrix_apply_head]
          ring
        · rw [← ht, ← hh, edgeIncidenceMatrix_apply_head, edgeIncidenceMatrix_apply_tail]
          ring
      · intro e _ he
        by_cases hu : u ∈ (e : Sym2 V)
        · by_cases hv : v ∈ (e : Sym2 V)
          · have hmk : (e : Sym2 V) = s(u, v) := (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩
            exact (he (Subtype.ext hmk)).elim
          · rw [edgeIncidenceMatrix_apply_of_not_mem G o hv, mul_zero]
        · rw [edgeIncidenceMatrix_apply_of_not_mem G o hu, zero_mul]
      · intro h; exact (h (Finset.mem_univ e₀)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hadj h).elim, neg_zero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hu : u ∈ (e : Sym2 V)
      · by_cases hv : v ∈ (e : Sym2 V)
        · have hmk : (e : Sym2 V) = s(u, v) := (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩
          have hadj' : G.Adj u v := by
            rw [← SimpleGraph.mem_edgeSet, ← hmk]
            exact e.2
          exact (hadj hadj').elim
        · rw [edgeIncidenceMatrix_apply_of_not_mem G o hv, mul_zero]
      · rw [edgeIncidenceMatrix_apply_of_not_mem G o hu, zero_mul]

/-- The matrix rank of `edgeIncidenceMatrix G o` equals the rank of `G.lapMatrix ℝ`. -/
theorem rank_edgeIncidenceMatrix_eq_rank_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (o : (Graph.ofSimpleGraph G).Orientation) :
    (edgeIncidenceMatrix G o).rank = (G.lapMatrix ℝ).rank := by
  rw [← transpose_mul_self_edgeIncidenceMatrix_eq_lapMatrix G o, Matrix.rank_transpose_mul_self]

/-- The matrix rank of `(edgeIncidenceMatrix G o)ᵀ` equals the rank of `G.lapMatrix ℝ`. -/
theorem rank_transpose_edgeIncidenceMatrix_eq_rank_lapMatrix {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : (Graph.ofSimpleGraph G).Orientation) :
    (edgeIncidenceMatrix G o)ᵀ.rank = (G.lapMatrix ℝ).rank := by
  rw [Matrix.rank_transpose, rank_edgeIncidenceMatrix_eq_rank_lapMatrix]

end IncidenceMatrix

/-! ### Weighted Edge Laplacian and Euclidean Operator -/

section EdgeLaplacianDef

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (o : (Graph.ofSimpleGraph G).Orientation)

/-- The weighted edge Laplacian
`L = diag(W_e)^{-1/2} M diag(W_v) Mᵀ diag(W_e)^{-1/2}`
acting on edge vectors of an oriented simple graph `G`. -/
def edgeLaplacian (wV : V → ℝ) (wE : G.edgeSet → ℝ) : Matrix G.edgeSet G.edgeSet ℝ :=
  diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹) * edgeIncidenceMatrix G o * diagonal wV *
    (edgeIncidenceMatrix G o)ᵀ * diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹)

/-- Unfolding characterization of `edgeLaplacian`. -/
theorem edgeLaplacian_def (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    edgeLaplacian G o wV wE =
      diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹) * edgeIncidenceMatrix G o * diagonal wV *
        (edgeIncidenceMatrix G o)ᵀ * diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹) := by
  rw [edgeLaplacian]

private lemma edgeLaplacian_eq_factor (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    edgeLaplacian G o wV wE =
      ((edgeIncidenceMatrix G o)ᵀ * diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹))ᵀ * diagonal wV *
        ((edgeIncidenceMatrix G o)ᵀ * diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹)) := by
  rw [edgeLaplacian_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Entrywise expansion of `edgeLaplacian`. -/
theorem edgeLaplacian_apply (wV : V → ℝ) (wE : G.edgeSet → ℝ) (e f : G.edgeSet) :
    edgeLaplacian G o wV wE e f =
      (Real.sqrt (wE e))⁻¹ *
        (∑ v : V, edgeIncidenceMatrix G o e v * wV v * edgeIncidenceMatrix G o f v) *
        (Real.sqrt (wE f))⁻¹ := by
  rw [edgeLaplacian_def]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

/-- Reversing the edge orientation leaves `edgeLaplacian` invariant. -/
@[simp]
theorem edgeLaplacian_reverse (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    edgeLaplacian G o.reverse wV wE = edgeLaplacian G o wV wE := by
  simp only [edgeLaplacian_def, edgeIncidenceMatrix_reverse, Matrix.transpose_neg,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg]

/-- With unit vertex and edge weights (`wV = 1`, `wE = 1`), `edgeLaplacian` reduces to the
unweighted lower Hodge 1-Laplacian `M * Mᵀ` (i.e. `B₁ᵀ * B₁` with `B₁ = Mᵀ`). -/
theorem edgeLaplacian_unitWeights :
    edgeLaplacian G o (fun _ ↦ 1) (fun _ ↦ 1) =
      edgeIncidenceMatrix G o * (edgeIncidenceMatrix G o)ᵀ := by
  simp only [edgeLaplacian_def, Real.sqrt_one, inv_one, Matrix.diagonal_one,
    Matrix.one_mul, Matrix.mul_one]

/-- With constant weights `cV` on vertices and `cE > 0` on edges, `edgeLaplacian` scales the
lower Hodge 1-Laplacian `M * Mᵀ` by `cV / cE`. -/
theorem edgeLaplacian_constWeights (cV : ℝ) {cE : ℝ} (hcE : 0 < cE) :
    edgeLaplacian G o (fun _ ↦ cV) (fun _ ↦ cE) =
      (cV / cE) • (edgeIncidenceMatrix G o * (edgeIncidenceMatrix G o)ᵀ) := by
  ext e f
  simp only [edgeLaplacian_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  calc
    (Real.sqrt cE)⁻¹ *
        (edgeIncidenceMatrix G o e v * cV * edgeIncidenceMatrix G o f v) *
        (Real.sqrt cE)⁻¹ =
      cV * ((Real.sqrt cE)⁻¹ * (Real.sqrt cE)⁻¹) *
        (edgeIncidenceMatrix G o e v * edgeIncidenceMatrix G o f v) := by ring
    _ = cV / cE * (edgeIncidenceMatrix G o e v * edgeIncidenceMatrix G o f v) := by
      rw [← mul_inv, Real.mul_self_sqrt hcE.le, div_eq_mul_inv]

/-- The weighted edge Laplacian as a continuous linear operator on `EuclideanSpace ℝ G.edgeSet`. -/
def edgeLaplacianCLM (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    EuclideanSpace ℝ G.edgeSet →L[ℝ] EuclideanSpace ℝ G.edgeSet :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (edgeLaplacian G o wV wE)

/-- Unfolding characterization of `edgeLaplacianCLM`. -/
theorem edgeLaplacianCLM_def (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    edgeLaplacianCLM G o wV wE = Matrix.toEuclideanCLM (𝕜 := ℝ) (edgeLaplacian G o wV wE) := by
  rw [edgeLaplacianCLM]

/-- Applying `edgeLaplacianCLM` agrees with `Matrix.toEuclideanLin`. -/
@[simp, grind =]
theorem edgeLaplacianCLM_apply (wV : V → ℝ) (wE : G.edgeSet → ℝ)
    (u : EuclideanSpace ℝ G.edgeSet) :
    edgeLaplacianCLM G o wV wE u = Matrix.toEuclideanLin (edgeLaplacian G o wV wE) u := by
  rw [edgeLaplacianCLM_def, Matrix.toEuclideanCLM_apply]

/-- Coordinate action of `edgeLaplacianCLM` via matrix--vector multiplication. -/
theorem ofLp_edgeLaplacianCLM (wV : V → ℝ) (wE : G.edgeSet → ℝ)
    (u : EuclideanSpace ℝ G.edgeSet) :
    (edgeLaplacianCLM G o wV wE u).ofLp = edgeLaplacian G o wV wE *ᵥ u.ofLp := by
  rw [edgeLaplacianCLM_def, Matrix.ofLp_toEuclideanCLM]

end EdgeLaplacianDef

/-! ### Self-Adjointness of the Edge Laplacian -/

section SelfAdjointness

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (o : (Graph.ofSimpleGraph G).Orientation)

/-- The weighted edge Laplacian matrix `edgeLaplacian G o wV wE` is symmetric. -/
theorem isSymm_edgeLaplacian (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    (edgeLaplacian G o wV wE).IsSymm := by
  rw [Matrix.IsSymm, edgeLaplacian_eq_factor]
  simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- The weighted edge Laplacian matrix is Hermitian over `ℝ`. -/
theorem isHermitian_edgeLaplacian (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    (edgeLaplacian G o wV wE).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_edgeLaplacian G o wV wE

/-- The adjoint of `edgeLaplacianCLM` equals `edgeLaplacianCLM`. -/
@[simp]
theorem adjoint_edgeLaplacianCLM (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    (edgeLaplacianCLM G o wV wE).adjoint = edgeLaplacianCLM G o wV wE := by
  rw [edgeLaplacianCLM_def, Matrix.adjoint_toEuclideanCLM,
    (isHermitian_edgeLaplacian G o wV wE).eq]

/-- The operator `edgeLaplacianCLM G o wV wE` is self-adjoint on `EuclideanSpace ℝ G.edgeSet`. -/
theorem isSelfAdjoint_edgeLaplacianCLM (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    IsSelfAdjoint (edgeLaplacianCLM G o wV wE) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_edgeLaplacianCLM]

/-- The underlying linear map of `edgeLaplacianCLM` is symmetric. -/
theorem isSymmetric_edgeLaplacianCLM (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    (edgeLaplacianCLM G o wV wE).toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_edgeLaplacianCLM G o wV wE)

/-- Direct inner-product symmetry `⟪L u, v⟫_ℝ = ⟪u, L v⟫_ℝ` for `edgeLaplacianCLM`. -/
theorem inner_edgeLaplacianCLM_symm (wV : V → ℝ) (wE : G.edgeSet → ℝ)
    (u v : EuclideanSpace ℝ G.edgeSet) :
    ⟪edgeLaplacianCLM G o wV wE u, v⟫_ℝ = ⟪u, edgeLaplacianCLM G o wV wE v⟫_ℝ :=
  isSymmetric_edgeLaplacianCLM G o wV wE u v

end SelfAdjointness

/-! ### Positive Semidefiniteness and Dissipativity -/

section PositiveSemidefinite

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (o : (Graph.ofSimpleGraph G).Orientation)

/-- Quadratic form identity for `edgeLaplacian`:
`u ⬝ᵥ L *ᵥ u = ∑ v : V, wV v * (z v) ^ 2` where `z = Mᵀ *ᵥ (diag(W_e)^{-1/2} *ᵥ u)`. -/
theorem dotProduct_mulVec_edgeLaplacian_eq (wV : V → ℝ) (wE : G.edgeSet → ℝ)
    (u : G.edgeSet → ℝ) :
    u ⬝ᵥ (edgeLaplacian G o wV wE *ᵥ u) =
      ∑ v : V, wV v *
        (((edgeIncidenceMatrix G o)ᵀ *ᵥ
          (diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹) *ᵥ u)) v) ^ 2 := by
  let B : Matrix V G.edgeSet ℝ :=
    (edgeIncidenceMatrix G o)ᵀ * diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹)
  have hfac : edgeLaplacian G o wV wE = Bᵀ * diagonal wV * B :=
    edgeLaplacian_eq_factor G o wV wE
  rw [hfac]
  calc
    u ⬝ᵥ ((Bᵀ * diagonal wV * B) *ᵥ u) =
        u ⬝ᵥ (Bᵀ *ᵥ (diagonal wV *ᵥ (B *ᵥ u))) := by
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = (B *ᵥ u) ⬝ᵥ (diagonal wV *ᵥ (B *ᵥ u)) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = ∑ v : V, wV v * (B *ᵥ u) v ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    _ = ∑ v : V, wV v *
          (((edgeIncidenceMatrix G o)ᵀ *ᵥ
            (diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹) *ᵥ u)) v) ^ 2 := by
      simp only [B, Matrix.mulVec_mulVec]

/-- Quadratic form identity for `edgeLaplacianCLM` on `EuclideanSpace ℝ G.edgeSet`. -/
theorem inner_edgeLaplacianCLM_self_eq (wV : V → ℝ) (wE : G.edgeSet → ℝ)
    (u : EuclideanSpace ℝ G.edgeSet) :
    ⟪u, edgeLaplacianCLM G o wV wE u⟫_ℝ =
      ∑ v : V, wV v *
        (((edgeIncidenceMatrix G o)ᵀ *ᵥ
          (diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹) *ᵥ u.ofLp)) v) ^ 2 := by
  rw [edgeLaplacianCLM_def, Matrix.inner_toEuclideanCLM, dotProduct_mulVec_edgeLaplacian_eq]

/-- For nonnegative vertex weights `wV`, `edgeLaplacian G o wV wE` is positive semidefinite. -/
theorem posSemidef_edgeLaplacian {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v) (wE : G.edgeSet → ℝ) :
    (edgeLaplacian G o wV wE).PosSemidef := by
  rw [edgeLaplacian_eq_factor]
  have hdiag : (diagonal wV).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hwV
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.conjTranspose_mul_mul_same
      ((edgeIncidenceMatrix G o)ᵀ * diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹))

/-- Nonnegativity of the quadratic form `⟪u, edgeLaplacianCLM G o wV wE u⟫_ℝ` when `0 ≤ wV`. -/
theorem inner_edgeLaplacianCLM_self_nonneg {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) (u : EuclideanSpace ℝ G.edgeSet) :
    0 ≤ ⟪u, edgeLaplacianCLM G o wV wE u⟫_ℝ := by
  rw [inner_edgeLaplacianCLM_self_eq]
  exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (hwV v) (sq_nonneg _)

/-- For nonnegative vertex weights, `edgeLaplacian G o wV wE` is accretive. -/
theorem isAccretive_edgeLaplacian {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v) (wE : G.edgeSet → ℝ) :
    (edgeLaplacian G o wV wE).IsAccretive := by
  rw [Matrix.isAccretive_iff]
  intro x
  rw [RCLike.re_to_real, ← edgeLaplacianCLM_apply]
  exact inner_edgeLaplacianCLM_self_nonneg G o hwV wE x

/-- For nonnegative vertex weights, `-edgeLaplacian G o wV wE` is dissipative. -/
theorem isDissipative_neg_edgeLaplacian {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) :
    (-edgeLaplacian G o wV wE).IsDissipative :=
  Matrix.isAccretive_iff_neg_isDissipative.mp (isAccretive_edgeLaplacian G o hwV wE)

end PositiveSemidefinite

/-! ### Kernel Characterization, Betti Formula, and Acyclic Graphs -/

section Kernel

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (o : (Graph.ofSimpleGraph G).Orientation)

private lemma diag_sqrt_mul_inv_eq_one {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) :
    diagonal (fun e ↦ Real.sqrt (wE e)) * diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext e f
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hwE e)).ne'
  · rfl

private lemma diag_inv_mul_sqrt_eq_one {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) :
    diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹) * diagonal (fun e ↦ Real.sqrt (wE e)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext e f
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hwE e)).ne'
  · rfl

/-- When all vertex weights are strictly positive, `u ⬝ᵥ L *ᵥ u = 0` holds if and only if
`Mᵀ *ᵥ (diag(W_e)^{-1/2} *ᵥ u) = 0`. -/
theorem dotProduct_mulVec_edgeLaplacian_eq_zero_iff {wV : V → ℝ} (hwV : ∀ v, 0 < wV v)
    (wE : G.edgeSet → ℝ) (u : G.edgeSet → ℝ) :
    u ⬝ᵥ (edgeLaplacian G o wV wE *ᵥ u) = 0 ↔
      (edgeIncidenceMatrix G o)ᵀ *ᵥ (diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹) *ᵥ u) = 0 := by
  rw [dotProduct_mulVec_edgeLaplacian_eq]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ mul_nonneg (hwV v).le (sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, pow_eq_zero_iff]
  constructor
  · intro h
    ext v
    exact (h v).resolve_left (hwV v).ne'
  · intro h v
    right
    exact congrFun h v

/-- When all vertex weights are strictly positive, `L *ᵥ u = 0` holds if and only if
`Mᵀ *ᵥ (diag(W_e)^{-1/2} *ᵥ u) = 0`. -/
theorem edgeLaplacian_mulVec_eq_zero_iff {wV : V → ℝ} (hwV : ∀ v, 0 < wV v)
    (wE : G.edgeSet → ℝ) (u : G.edgeSet → ℝ) :
    edgeLaplacian G o wV wE *ᵥ u = 0 ↔
      (edgeIncidenceMatrix G o)ᵀ *ᵥ (diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹) *ᵥ u) = 0 := by
  have hpsd := posSemidef_edgeLaplacian G o (fun v ↦ (hwV v).le) wE
  rw [← dotProduct_mulVec_edgeLaplacian_eq_zero_iff G o hwV, ← hpsd.dotProduct_mulVec_zero_iff]
  simp only [star_trivial]

/-- Membership characterization for `ker(edgeLaplacianCLM G o wV wE)`:
`u ∈ ker(L)` if and only if `Mᵀ *ᵥ (fun e ↦ (Real.sqrt (wE e))⁻¹ * u e) = 0`. -/
theorem mem_ker_edgeLaplacianCLM_iff {wV : V → ℝ} (hwV : ∀ v, 0 < wV v)
    (wE : G.edgeSet → ℝ) (u : EuclideanSpace ℝ G.edgeSet) :
    u ∈ LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap ↔
      (edgeIncidenceMatrix G o)ᵀ *ᵥ (fun e ↦ (Real.sqrt (wE e))⁻¹ * u e) = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← (WithLp.ofLp_injective 2).eq_iff,
    ofLp_edgeLaplacianCLM, WithLp.ofLp_zero, edgeLaplacian_mulVec_eq_zero_iff G o hwV]
  have hmul : diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹) *ᵥ u.ofLp =
      fun e ↦ (Real.sqrt (wE e))⁻¹ * u e := funext fun e ↦ Matrix.mulVec_diagonal _ _ e
  rw [hmul]

/-- Kernel characterization of the weighted edge Laplacian:
`ker(L) = diag(W_e)^{1/2} ker(Mᵀ)` when all vertex and edge weights are strictly positive. -/
theorem ker_edgeLaplacianCLM_eq {wV : V → ℝ} (hwV : ∀ v, 0 < wV v)
    {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) :
    LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap =
      Submodule.map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (fun e ↦ Real.sqrt (wE e)))).toLinearMap
        (LinearMap.ker (Matrix.toEuclideanLin (edgeIncidenceMatrix G o)ᵀ)) := by
  let Dpos : Matrix G.edgeSet G.edgeSet ℝ := diagonal (fun e ↦ Real.sqrt (wE e))
  let Dinv : Matrix G.edgeSet G.edgeSet ℝ := diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹)
  have hmul₁ : ∀ z : EuclideanSpace ℝ G.edgeSet,
      Matrix.toEuclideanCLM (𝕜 := ℝ) Dpos (Matrix.toEuclideanCLM (𝕜 := ℝ) Dinv z) = z := by
    intro z
    rw [← (WithLp.ofLp_injective 2).eq_iff, Matrix.ofLp_toEuclideanCLM,
      Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, diag_sqrt_mul_inv_eq_one G hwE,
      Matrix.one_mulVec]
  have hmul₂ : ∀ z : EuclideanSpace ℝ G.edgeSet,
      Matrix.toEuclideanCLM (𝕜 := ℝ) Dinv (Matrix.toEuclideanCLM (𝕜 := ℝ) Dpos z) = z := by
    intro z
    rw [← (WithLp.ofLp_injective 2).eq_iff, Matrix.ofLp_toEuclideanCLM,
      Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, diag_inv_mul_sqrt_eq_one G hwE,
      Matrix.one_mulVec]
  ext u
  rw [mem_ker_edgeLaplacianCLM_iff G o hwV, Submodule.mem_map]
  constructor
  · intro hu
    refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) Dinv u, ?_, hmul₁ u⟩
    rw [LinearMap.mem_ker, ← (WithLp.ofLp_injective 2).eq_iff, WithLp.ofLp_zero]
    change (edgeIncidenceMatrix G o)ᵀ *ᵥ (Matrix.toEuclideanCLM (𝕜 := ℝ) Dinv u).ofLp = 0
    rw [Matrix.ofLp_toEuclideanCLM]
    have hmul : Dinv *ᵥ u.ofLp = fun e ↦ (Real.sqrt (wE e))⁻¹ * u e :=
      funext fun e ↦ Matrix.mulVec_diagonal _ _ e
    rw [hmul]
    exact hu
  · rintro ⟨y, hy, rfl⟩
    rw [LinearMap.mem_ker, ← (WithLp.ofLp_injective 2).eq_iff, WithLp.ofLp_zero] at hy
    have hy' : (edgeIncidenceMatrix G o)ᵀ *ᵥ y.ofLp = 0 := hy
    have hD' : (fun e ↦ (Real.sqrt (wE e))⁻¹ *
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) Dpos).toLinearMap y) e) = y.ofLp := by
      have h2 := congrArg WithLp.ofLp (hmul₂ y)
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM] at h2
      ext e
      change (Real.sqrt (wE e))⁻¹ * ((Matrix.toEuclideanCLM (𝕜 := ℝ) Dpos) y).ofLp e = y.ofLp e
      rw [Matrix.ofLp_toEuclideanCLM]
      exact (Matrix.mulVec_diagonal _ _ e).symm.trans (congrFun h2 e)
    rw [hD']
    exact hy'

/-- Explicit linear isomorphism between `ker(L)` and `ker(Mᵀ)` induced by `diag(W_e)^{1/2}`. -/
def kerEdgeLaplacianEquivKerTranspose {wV : V → ℝ} (hwV : ∀ v, 0 < wV v)
    {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) :
    LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap ≃ₗ[ℝ]
      LinearMap.ker (Matrix.toEuclideanLin (edgeIncidenceMatrix G o)ᵀ) :=
  let Dpos := Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (fun e ↦ Real.sqrt (wE e)))
  let Dinv := Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹))
  have hinj : Function.Injective Dpos.toLinearMap := fun x y hxy ↦ by
    have h1 : (Dinv (Dpos x)).ofLp = (Dinv (Dpos y)).ofLp :=
      congrArg (fun z ↦ (Dinv z).ofLp) hxy
    simp only [Dpos, Dinv, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec,
      diag_inv_mul_sqrt_eq_one G hwE, Matrix.one_mulVec] at h1
    exact (WithLp.ofLp_injective 2) h1
  (LinearEquiv.ofEq _ _ (ker_edgeLaplacianCLM_eq G o hwV hwE)).trans
    (Submodule.equivMapOfInjective Dpos.toLinearMap hinj
      (LinearMap.ker (Matrix.toEuclideanLin (edgeIncidenceMatrix G o)ᵀ))).symm

/-- Evaluation of `kerEdgeLaplacianEquivKerTranspose`: multiplying by `diag(W_e)^{-1/2}`. -/
theorem kerEdgeLaplacianEquivKerTranspose_apply {wV : V → ℝ} (hwV : ∀ v, 0 < wV v)
    {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e)
    (u : LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap) (e : G.edgeSet) :
    ((kerEdgeLaplacianEquivKerTranspose G o hwV hwE u : EuclideanSpace ℝ G.edgeSet) e) =
      (Real.sqrt (wE e))⁻¹ * (u : EuclideanSpace ℝ G.edgeSet) e := by
  set Dpos := Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (fun e ↦ Real.sqrt (wE e)))
  set Dinv := Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (fun e ↦ (Real.sqrt (wE e))⁻¹))
  let z := kerEdgeLaplacianEquivKerTranspose G o hwV hwE u
  have hz : Dpos (z : EuclideanSpace ℝ G.edgeSet) = (u : EuclideanSpace ℝ G.edgeSet) := by
    have hinj : Function.Injective Dpos.toLinearMap := fun x y hxy ↦ by
      have h1 : (Dinv (Dpos x)).ofLp = (Dinv (Dpos y)).ofLp :=
        congrArg (fun w ↦ (Dinv w).ofLp) hxy
      simp only [Dpos, Dinv, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec,
        diag_inv_mul_sqrt_eq_one G hwE, Matrix.one_mulVec] at h1
      exact (WithLp.ofLp_injective 2) h1
    let eEq := LinearEquiv.ofEq
      (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap)
      (Submodule.map Dpos.toLinearMap
        (LinearMap.ker (Matrix.toEuclideanLin (edgeIncidenceMatrix G o)ᵀ)))
      (ker_edgeLaplacianCLM_eq G o hwV hwE)
    let eMap := Submodule.equivMapOfInjective Dpos.toLinearMap hinj
      (LinearMap.ker (Matrix.toEuclideanLin (edgeIncidenceMatrix G o)ᵀ))
    have hz_eq : z = eMap.symm (eEq u) := by
      dsimp only [z]; rw [kerEdgeLaplacianEquivKerTranspose]; rfl
    rw [hz_eq]
    exact congrArg Subtype.val (eMap.apply_symm_apply (eEq u))
  have h1 : (Dinv (Dpos (z : EuclideanSpace ℝ G.edgeSet))).ofLp e = (Dinv u.1).ofLp e :=
    congrArg (fun w ↦ (Dinv w).ofLp e) hz
  have hL :
      (Dinv (Dpos (z : EuclideanSpace ℝ G.edgeSet))).ofLp e =
        (z : EuclideanSpace ℝ G.edgeSet) e := by
    simp [Dpos, Dinv, Matrix.mulVec_mulVec, diag_inv_mul_sqrt_eq_one G hwE]
  have hR : (Dinv u.1).ofLp e = (Real.sqrt (wE e))⁻¹ * u.1 e := by
    simp [Dinv, Matrix.mulVec_diagonal]
  rw [← hL, h1, hR]

/-- `dim ker(L) = dim ker(Mᵀ)` for strictly positive vertex and edge weights. -/
theorem finrank_ker_edgeLaplacianCLM_eq {wV : V → ℝ} (hwV : ∀ v, 0 < wV v)
    {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) :
    Module.finrank ℝ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (edgeIncidenceMatrix G o)ᵀ)) :=
  (kerEdgeLaplacianEquivKerTranspose G o hwV hwE).finrank_eq

/-- Cycle-rank (first Betti number) identity for `Mᵀ`:
`dim ker(Mᵀ) + |V| = |E| + c(G)`. -/
theorem finrank_ker_transpose_edgeIncidenceMatrix_add :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (edgeIncidenceMatrix G o)ᵀ)) +
        Fintype.card V =
      Fintype.card G.edgeSet + Fintype.card G.ConnectedComponent := by
  have hMT := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toEuclideanLin (edgeIncidenceMatrix G o)ᵀ)
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace] at hMT
  have hL := LinearMap.finrank_range_add_finrank_ker (G.lapMatrix ℝ).toLin'
  have hLrange : Module.finrank ℝ (LinearMap.range (G.lapMatrix ℝ).toLin') =
      (G.lapMatrix ℝ).rank := rfl
  rw [hLrange, ← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix,
    Module.finrank_fintype_fun_eq_card,
    ← rank_transpose_edgeIncidenceMatrix_eq_rank_lapMatrix G o] at hL
  omega

/-- Cycle-rank (first Betti number) identity for the weighted edge Laplacian:
`dim ker(L) + |V| = |E| + c(G)`. -/
theorem finrank_ker_edgeLaplacianCLM_add {wV : V → ℝ} (hwV : ∀ v, 0 < wV v)
    {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) :
    Module.finrank ℝ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap) +
        Fintype.card V =
      Fintype.card G.edgeSet + Fintype.card G.ConnectedComponent := by
  rw [finrank_ker_edgeLaplacianCLM_eq G o hwV hwE]
  exact finrank_ker_transpose_edgeIncidenceMatrix_add G o

/-- On an acyclic simple graph (a forest), `ker(Mᵀ) = ⊥`. -/
theorem ker_transpose_edgeIncidenceMatrix_eq_bot_of_isAcyclic (hG : G.IsAcyclic) :
    LinearMap.ker (Matrix.toEuclideanLin (edgeIncidenceMatrix G o)ᵀ) = ⊥ := by
  have hbetti := finrank_ker_transpose_edgeIncidenceMatrix_add G o
  have hcard := hG.ncard_edgeSet_add_card_connectedComponent
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at hcard
  have hfin : Module.finrank ℝ
      (LinearMap.ker (Matrix.toEuclideanLin (edgeIncidenceMatrix G o)ᵀ)) = 0 := by omega
  exact Submodule.finrank_eq_zero.mp hfin

/-- On an acyclic simple graph (a forest) with strictly positive vertex and edge weights,
the weighted edge Laplacian has trivial kernel `ker(L) = ⊥`. -/
theorem ker_edgeLaplacianCLM_eq_bot_of_isAcyclic (hG : G.IsAcyclic)
    {wV : V → ℝ} (hwV : ∀ v, 0 < wV v) {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) :
    LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap = ⊥ := by
  rw [ker_edgeLaplacianCLM_eq G o hwV hwE,
    ker_transpose_edgeIncidenceMatrix_eq_bot_of_isAcyclic G o hG, Submodule.map_bot]

/-- On an acyclic simple graph with strictly positive weights, the weighted edge Laplacian matrix
is strictly positive definite. -/
theorem posDef_edgeLaplacian_of_isAcyclic (hG : G.IsAcyclic)
    {wV : V → ℝ} (hwV : ∀ v, 0 < wV v) {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) :
    (edgeLaplacian G o wV wE).PosDef := by
  have hpsd := posSemidef_edgeLaplacian G o (fun v ↦ (hwV v).le) wE
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  have hnonneg : 0 ≤ star x ⬝ᵥ edgeLaplacian G o wV wE *ᵥ x := hpsd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hmul : edgeLaplacian G o wV wE *ᵥ x = 0 := hpsd.dotProduct_mulVec_zero_iff.mp hzero.symm
  have hxker : WithLp.toLp 2 x ∈ LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← (WithLp.ofLp_injective 2).eq_iff,
      ofLp_edgeLaplacianCLM, WithLp.ofLp_zero]
    exact hmul
  rw [ker_edgeLaplacianCLM_eq_bot_of_isAcyclic G o hG hwV hwE, Submodule.mem_bot] at hxker
  exact hx (congrArg WithLp.ofLp hxker)

end Kernel

/-! ### Concrete Non-Vacuity Witnesses (`P₃` and `K₃`) -/

section Witnesses

private lemma pathThree_edge_mem_iff (e : (SimpleGraph.pathGraph 3).edgeSet) :
    e.1 = s(0, 1) ∨ e.1 = s(1, 2) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
    fin_cases u <;> fin_cases v <;> simp_all

/-- An explicit orientation `0 → 1`, `1 → 2` of the three-vertex path `P₃`. -/
def pathThreeOrientation : (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)).Orientation where
  tail e := if e.1 = s(0, 1) then ⟨0, Set.mem_univ _⟩ else ⟨1, Set.mem_univ _⟩
  head e := if e.1 = s(0, 1) then ⟨1, Set.mem_univ _⟩ else ⟨2, Set.mem_univ _⟩
  isLink e := by
    rw [Graph.ofSimpleGraph_isLink]
    split_ifs with h1
    · exact ⟨h1, e.2⟩
    · rcases pathThree_edge_mem_iff e with h01 | h12
      · exact (h1 h01).elim
      · exact ⟨h12, e.2⟩

/-- Tail endpoint of `pathThreeOrientation`. -/
theorem pathThreeOrientation_tail (e : (SimpleGraph.pathGraph 3).edgeSet) :
    pathThreeOrientation.tail e =
      if e.1 = s(0, 1) then ⟨0, Set.mem_univ _⟩ else ⟨1, Set.mem_univ _⟩ := by
  rw [pathThreeOrientation]

/-- Head endpoint of `pathThreeOrientation`. -/
theorem pathThreeOrientation_head (e : (SimpleGraph.pathGraph 3).edgeSet) :
    pathThreeOrientation.head e =
      if e.1 = s(0, 1) then ⟨1, Set.mem_univ _⟩ else ⟨2, Set.mem_univ _⟩ := by
  rw [pathThreeOrientation]

/-- Positive non-uniform vertex weights on `P₃`. -/
def pathThreeVertexWeights (v : Fin 3) : ℝ := (v : ℝ) + 1

/-- Definitional equation for `pathThreeVertexWeights`. -/
theorem pathThreeVertexWeights_def (v : Fin 3) :
    pathThreeVertexWeights v = (v : ℝ) + 1 := by rw [pathThreeVertexWeights]

/-- Positive non-uniform edge weights on `P₃`. -/
def pathThreeEdgeWeights (e : (SimpleGraph.pathGraph 3).edgeSet) : ℝ :=
  if e.1 = s(0, 1) then 2 else 3

/-- Definitional equation for `pathThreeEdgeWeights`. -/
theorem pathThreeEdgeWeights_def (e : (SimpleGraph.pathGraph 3).edgeSet) :
    pathThreeEdgeWeights e = if e.1 = s(0, 1) then 2 else 3 := by rw [pathThreeEdgeWeights]

private lemma pathThreeVertexWeights_pos (v : Fin 3) : 0 < pathThreeVertexWeights v := by
  dsimp [pathThreeVertexWeights]; positivity

private lemma pathThreeEdgeWeights_pos (e : (SimpleGraph.pathGraph 3).edgeSet) :
    0 < pathThreeEdgeWeights e := by
  dsimp [pathThreeEdgeWeights]
  split_ifs <;> positivity

/-- On `P₃`, the weighted edge Laplacian has trivial kernel. -/
theorem ker_edgeLaplacianCLM_pathThree_eq_bot :
    LinearMap.ker
      (edgeLaplacianCLM (SimpleGraph.pathGraph 3) pathThreeOrientation
        pathThreeVertexWeights pathThreeEdgeWeights).toLinearMap = ⊥ :=
  ker_edgeLaplacianCLM_eq_bot_of_isAcyclic (SimpleGraph.pathGraph 3) pathThreeOrientation
    (SimpleGraph.isAcyclic_pathGraph 3) pathThreeVertexWeights_pos pathThreeEdgeWeights_pos

/-- On `P₃`, the weighted edge Laplacian matrix is strictly positive definite. -/
theorem posDef_edgeLaplacian_pathThree :
    (edgeLaplacian (SimpleGraph.pathGraph 3) pathThreeOrientation
      pathThreeVertexWeights pathThreeEdgeWeights).PosDef :=
  posDef_edgeLaplacian_of_isAcyclic (SimpleGraph.pathGraph 3) pathThreeOrientation
    (SimpleGraph.isAcyclic_pathGraph 3) pathThreeVertexWeights_pos pathThreeEdgeWeights_pos

/-- Concrete acyclic witness on `P₃` (`Fin 3` path): `P₃` is connected and acyclic, has positive
weights, trivial edge-Laplacian kernel, and strictly positive definite `L`. -/
theorem exists_pathThree_trivial_ker :
    ∃ (o : (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)).Orientation)
      (wV : Fin 3 → ℝ) (wE : (SimpleGraph.pathGraph 3).edgeSet → ℝ),
      (SimpleGraph.pathGraph 3).Connected ∧ (SimpleGraph.pathGraph 3).IsAcyclic ∧
        (∀ v, 0 < wV v) ∧ (∀ e, 0 < wE e) ∧
        LinearMap.ker
          (edgeLaplacianCLM (SimpleGraph.pathGraph 3) o wV wE).toLinearMap = ⊥ ∧
        (edgeLaplacian (SimpleGraph.pathGraph 3) o wV wE).PosDef :=
  ⟨pathThreeOrientation, pathThreeVertexWeights, pathThreeEdgeWeights,
    SimpleGraph.connected_pathGraph_add_one 2, SimpleGraph.isAcyclic_pathGraph 3,
    pathThreeVertexWeights_pos, pathThreeEdgeWeights_pos,
    ker_edgeLaplacianCLM_pathThree_eq_bot, posDef_edgeLaplacian_pathThree⟩

private lemma triangle_edge_mem_iff (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    e.1 = s(0, 1) ∨ e.1 = s(1, 2) ∨ e.1 = s(2, 0) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
    fin_cases u <;> fin_cases v <;> simp_all

/-- An explicit cyclic orientation `0 → 1 → 2 → 0` of the triangle `K₃`. -/
def triangleOrientation :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).Orientation where
  tail e :=
    if e.1 = s(0, 1) then ⟨0, Set.mem_univ _⟩
    else if e.1 = s(1, 2) then ⟨1, Set.mem_univ _⟩
    else ⟨2, Set.mem_univ _⟩
  head e :=
    if e.1 = s(0, 1) then ⟨1, Set.mem_univ _⟩
    else if e.1 = s(1, 2) then ⟨2, Set.mem_univ _⟩
    else ⟨0, Set.mem_univ _⟩
  isLink e := by
    rw [Graph.ofSimpleGraph_isLink]
    split_ifs with h1 h2
    · exact ⟨h1, e.2⟩
    · exact ⟨h2, e.2⟩
    · rcases triangle_edge_mem_iff e with h01 | h12 | h20
      · exact (h1 h01).elim
      · exact (h2 h12).elim
      · exact ⟨h20, e.2⟩

/-- Tail endpoint of `triangleOrientation`. -/
theorem triangleOrientation_tail (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    triangleOrientation.tail e =
      if e.1 = s(0, 1) then ⟨0, Set.mem_univ _⟩
      else if e.1 = s(1, 2) then ⟨1, Set.mem_univ _⟩
      else ⟨2, Set.mem_univ _⟩ := by rw [triangleOrientation]

/-- Head endpoint of `triangleOrientation`. -/
theorem triangleOrientation_head (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    triangleOrientation.head e =
      if e.1 = s(0, 1) then ⟨1, Set.mem_univ _⟩
      else if e.1 = s(1, 2) then ⟨2, Set.mem_univ _⟩
      else ⟨0, Set.mem_univ _⟩ := by rw [triangleOrientation]

/-- Positive non-uniform vertex weights on `K₃`. -/
def triangleVertexWeights (v : Fin 3) : ℝ := (v : ℝ) + 1

/-- Definitional equation for `triangleVertexWeights`. -/
theorem triangleVertexWeights_def (v : Fin 3) :
    triangleVertexWeights v = (v : ℝ) + 1 := by rw [triangleVertexWeights]

/-- Positive non-uniform edge weights `1, 4, 9` on the three edges of `K₃`. -/
def triangleEdgeWeights (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) : ℝ :=
  if e.1 = s(0, 1) then 1 else if e.1 = s(1, 2) then 4 else 9

/-- Definitional equation for `triangleEdgeWeights`. -/
theorem triangleEdgeWeights_def (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    triangleEdgeWeights e = if e.1 = s(0, 1) then 1 else if e.1 = s(1, 2) then 4 else 9 := by
  rw [triangleEdgeWeights]

private lemma triangleVertexWeights_pos (v : Fin 3) : 0 < triangleVertexWeights v := by
  dsimp [triangleVertexWeights]; positivity

private lemma triangleEdgeWeights_pos (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    0 < triangleEdgeWeights e := by
  dsimp [triangleEdgeWeights]
  split_ifs <;> positivity

/-- Explicit harmonic cycle flow `e ↦ √(wE e)` in the kernel of the edge Laplacian on `K₃`. -/
def triangleHarmonicFlow : EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).edgeSet :=
  WithLp.toLp 2 (fun e ↦ Real.sqrt (triangleEdgeWeights e))

/-- Definitional equation for `triangleHarmonicFlow`. -/
theorem triangleHarmonicFlow_def :
    triangleHarmonicFlow = WithLp.toLp 2 (fun e ↦ Real.sqrt (triangleEdgeWeights e)) := by
  rw [triangleHarmonicFlow]

/-- The cycle flow `triangleHarmonicFlow` is nonzero. -/
theorem triangleHarmonicFlow_ne_zero : triangleHarmonicFlow ≠ 0 := by
  intro h
  have hval := congrFun (congrArg WithLp.ofLp h) ⟨s(0, 1), by decide⟩
  simp only [triangleHarmonicFlow, WithLp.ofLp_zero, Pi.zero_apply, triangleEdgeWeights,
    ite_true, Real.sqrt_one] at hval
  exact one_ne_zero hval

/-- The cycle flow `triangleHarmonicFlow` belongs to `ker(L)` on `K₃`. -/
theorem triangleHarmonicFlow_mem_ker :
    triangleHarmonicFlow ∈
      LinearMap.ker
        (edgeLaplacianCLM (⊤ : SimpleGraph (Fin 3)) triangleOrientation
          triangleVertexWeights triangleEdgeWeights).toLinearMap := by
  rw [mem_ker_edgeLaplacianCLM_iff _ _ triangleVertexWeights_pos]
  have hones : (fun e : (⊤ : SimpleGraph (Fin 3)).edgeSet ↦
      (Real.sqrt (triangleEdgeWeights e))⁻¹ * triangleHarmonicFlow e) = fun _ ↦ 1 := by
    ext e
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (triangleEdgeWeights_pos e)).ne'
  rw [hones]
  ext v
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, edgeIncidenceMatrix_apply,
    mul_one, Pi.zero_apply]
  let e01 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩
  let e12 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(1, 2), by decide⟩
  let e20 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(2, 0), by decide⟩
  have huniv : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 3)).edgeSet) = {e01, e12, e20} := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff]
    exact triangle_edge_mem_iff e
  have h01_12 : e01 ≠ e12 := by simp [e01, e12, Subtype.ext_iff]
  have h01_20 : e01 ≠ e20 := by simp [e01, e20, Subtype.ext_iff]
  have h12_20 : e12 ≠ e20 := by simp [e12, e20, Subtype.ext_iff]
  have ht01 : (triangleOrientation.tail e01).1 = 0 := by simp [triangleOrientation, e01]
  have hh01 : (triangleOrientation.head e01).1 = 1 := by simp [triangleOrientation, e01]
  have ht12 : (triangleOrientation.tail e12).1 = 1 := by
    have hne : e12.1 ≠ s(0, 1) := by dsimp [e12]; decide
    simp [triangleOrientation, e12, hne]
  have hh12 : (triangleOrientation.head e12).1 = 2 := by
    have hne : e12.1 ≠ s(0, 1) := by dsimp [e12]; decide
    simp [triangleOrientation, e12, hne]
  have ht20 : (triangleOrientation.tail e20).1 = 2 := by
    have h1 : e20.1 ≠ s(0, 1) := by dsimp [e20]; decide
    have h2 : e20.1 ≠ s(1, 2) := by dsimp [e20]; decide
    simp [triangleOrientation, e20, h1, h2]
  have hh20 : (triangleOrientation.head e20).1 = 0 := by
    have h1 : e20.1 ≠ s(0, 1) := by dsimp [e20]; decide
    have h2 : e20.1 ≠ s(1, 2) := by dsimp [e20]; decide
    simp [triangleOrientation, e20, h1, h2]
  rw [huniv, Finset.sum_insert (by simp [h01_12, h01_20]),
    Finset.sum_insert (by simp [h12_20]), Finset.sum_singleton]
  rw [ht01, hh01, ht12, hh12, ht20, hh20]
  fin_cases v <;> norm_num

/-- On `K₃`, the kernel of the weighted edge Laplacian has dimension `1`. -/
theorem finrank_ker_edgeLaplacianCLM_triangle :
    Module.finrank ℝ
      (LinearMap.ker
        (edgeLaplacianCLM (⊤ : SimpleGraph (Fin 3)) triangleOrientation
          triangleVertexWeights triangleEdgeWeights).toLinearMap) = 1 := by
  have hbetti := finrank_ker_edgeLaplacianCLM_add (⊤ : SimpleGraph (Fin 3)) triangleOrientation
    triangleVertexWeights_pos triangleEdgeWeights_pos
  have hV : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hE : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
    rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hV]
    norm_num
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.Connected.mk fun u v ↦ by
    by_cases huv : u = v
    · exact huv ▸ SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable huv
  have hC : Fintype.card (⊤ : SimpleGraph (Fin 3)).ConnectedComponent = 1 := by
    rw [← Nat.card_eq_fintype_card, SimpleGraph.card_connectedComponent_eq_one_iff]
    exact hconn
  omega

/-- On `K₃`, the kernel of the weighted edge Laplacian is nontrivial. -/
theorem ker_edgeLaplacianCLM_triangle_ne_bot :
    LinearMap.ker
      (edgeLaplacianCLM (⊤ : SimpleGraph (Fin 3)) triangleOrientation
        triangleVertexWeights triangleEdgeWeights).toLinearMap ≠ ⊥ := by
  intro hbot
  have h := finrank_ker_edgeLaplacianCLM_triangle
  rw [hbot, finrank_bot] at h
  omega

/-- Concrete cyclic witness on `K₃`: positive weights produce a one-dimensional kernel containing
the nonzero weighted harmonic cycle flow `triangleHarmonicFlow`. -/
theorem exists_triangle_harmonic_ker :
    ∃ (o : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).Orientation)
      (wV : Fin 3 → ℝ) (wE : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℝ)
      (u : EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).edgeSet),
      (∀ v, 0 < wV v) ∧ (∀ e, 0 < wE e) ∧ u ≠ 0 ∧
        u ∈ LinearMap.ker (edgeLaplacianCLM (⊤ : SimpleGraph (Fin 3)) o wV wE).toLinearMap ∧
        Module.finrank ℝ
          (LinearMap.ker (edgeLaplacianCLM (⊤ : SimpleGraph (Fin 3)) o wV wE).toLinearMap) = 1 :=
  ⟨triangleOrientation, triangleVertexWeights, triangleEdgeWeights, triangleHarmonicFlow,
    triangleVertexWeights_pos, triangleEdgeWeights_pos, triangleHarmonicFlow_ne_zero,
    triangleHarmonicFlow_mem_ker, finrank_ker_edgeLaplacianCLM_triangle⟩

end Witnesses

end Papers.arxiv_2609_38988
