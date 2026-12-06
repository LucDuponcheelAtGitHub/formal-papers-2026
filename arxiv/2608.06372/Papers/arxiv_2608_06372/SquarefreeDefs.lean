module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Jablonowski, "Squarefree Matrix
   Formulas for the CWR Invariant of Alternating Knots and Links", arXiv:2608.06372,
   https://arxiv.org/abs/2608.06372. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.PDCode.TaitGraph.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Weighted Graph Matrices, Vertex-Ordering Invariance, and Squarefree Extraction

This module formalizes the weighted adjacency matrix and simple-cycle weight definitions,
consolidated Tait-graph bridges, vertex-variable diagonal matrices, squarefree polynomial
filtering and extraction, and vertex-relabelling invariance under standard Lean axioms:

1. **Weighted adjacency matrices and simple-cycle weight sums**:
   Defines `weightedAdjMatrix G wg`, `cycleWeight wg γ`, and `cycleWeightSum G wg k`, proves
   symmetry, zero diagonal, unweighted specialization to `G.adjMatrix` and `G.cycleCount`,
   recovery of `G.adjMatrix` by replacing nonzero entries with `1`, and bridges to the
   consolidated Tait-graph matrices and $CB_k, CW_k$ polynomials of alternating diagrams.
2. **Squarefree polynomial part and squarefree extraction**:
   Defines `IsSquarefreeMonomial`, `squarefreePart` ($\mathrm{SF}(P)$), `squarefreeExtract`
   ($\mathrm{sq}(P)$), and `vertexVarMatrix` ($X = \mathrm{diag}(x_1, \dots, x_n)$), establishing
   linearity, scalar-map compatibility, injective variable-renaming invariance, homogeneity
   preservation, and subset-coefficient summation formulas.
3. **Invariance under vertex relabelling**:
   Establishes simultaneous permutation-similarity transport of `vertexVarMatrix * M.map C`, its
   matrix powers, traces, squarefree parts, squarefree extractions, and reverse characteristic
   polynomials `charpolyRev`.

## Main declarations

* `Papers.arxiv_2608_06372.weightedAdjMatrix`,
  `Papers.arxiv_2608_06372.map_ne_zero_weightedAdjMatrix_eq_adjMatrix`,
  `Papers.arxiv_2608_06372.cycleWeight`, `Papers.arxiv_2608_06372.cycleWeightSum`,
  `Papers.arxiv_2608_06372.blackWeightedAdjMatrix_eq_weightedAdjMatrix`,
  `Papers.arxiv_2608_06372.whiteWeightedAdjMatrix_eq_weightedAdjMatrix`,
  `Papers.arxiv_2608_06372.cbPoly_eq_cycleWeightSum_of_two_lt`,
  `Papers.arxiv_2608_06372.cwPoly_eq_cycleWeightSum_of_two_lt`.
* `Papers.arxiv_2608_06372.IsSquarefreeMonomial`,
  `Papers.arxiv_2608_06372.squarefreePart`, `Papers.arxiv_2608_06372.squarefreePartLinearMap`,
  `Papers.arxiv_2608_06372.squarefreeExtract`,
  `Papers.arxiv_2608_06372.squarefreeExtractLinearMap`,
  `Papers.arxiv_2608_06372.squarefreeExtract_eq_sum_powerset`,
  `Papers.arxiv_2608_06372.squarefreeExtract_eq_sum_powersetCard`,
  `Papers.arxiv_2608_06372.vertexVarMatrix`.
* `Papers.arxiv_2608_06372.trace_vertexVarMatrix_mul_submatrix_pow`,
  `Papers.arxiv_2608_06372.squarefreeExtract_trace_vertexVarMatrix_mul_submatrix_pow`,
  `Papers.arxiv_2608_06372.charpolyRev_vertexVarMatrix_mul_submatrix`.

## Source correspondence

Corresponds to `p19_grmat_17d.tex` (`arXiv:2608.06372`):
* Weighted adjacency matrix definition (`p19_grmat_17d.tex:633-656`) and cycle-weight notation
  (`p19_grmat_17d.tex:720-730`): `weightedAdjMatrix`, `cycleWeight`, `cycleWeightSum`,
  `map_ne_zero_weightedAdjMatrix_eq_adjMatrix`, `blackWeightedAdjMatrix_eq_weightedAdjMatrix`,
  `whiteWeightedAdjMatrix_eq_weightedAdjMatrix`, `cbPoly_eq_cycleWeightSum_of_two_lt`,
  `cwPoly_eq_cycleWeightSum_of_two_lt`.
* Remark `\label{rem:vertex-order}` (`p19_grmat_17d.tex:658-674`):
  `vertexVarMatrix_mul_submatrix_pow`, `trace_vertexVarMatrix_mul_submatrix_pow`,
  `squarefreeExtract_trace_vertexVarMatrix_mul_submatrix_pow`,
  `charpolyRev_vertexVarMatrix_mul_submatrix`.
* Definition `\label{def:sq}` (`p19_grmat_17d.tex:731-776`): `IsSquarefreeMonomial`,
  `squarefreePart`, `squarefreeExtract`, `squarefreeExtract_eq_sum_powerset`,
  `vertexVarMatrix`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_06372

open scoped Matrix
open TauCeti

/-! ### 1. Weighted Adjacency Matrices, Cycle Weights, and Consolidated Tait Bridges -/

section WeightedGraphs

/-- Weighted adjacency matrix $\overline{A}(G)$ of a simple graph `G` with symmetric edge weights
`wg : Sym2 V → R`, having entry `wg s(u, v)` when `G.Adj u v` and `0` otherwise. -/
def weightedAdjMatrix {V R : Type*} [Zero R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wg : Sym2 V → R) : Matrix V V R :=
  Matrix.of fun u v ↦ if G.Adj u v then wg s(u, v) else 0

/-- Definitional formula for `weightedAdjMatrix`. -/
theorem weightedAdjMatrix_def {V R : Type*} [Zero R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wg : Sym2 V → R) :
    weightedAdjMatrix G wg = Matrix.of fun u v ↦ if G.Adj u v then wg s(u, v) else 0 := by
  rfl

/-- Entrywise evaluation of `weightedAdjMatrix`. -/
@[simp, grind =]
theorem weightedAdjMatrix_apply {V R : Type*} [Zero R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wg : Sym2 V → R) (u v : V) :
    weightedAdjMatrix G wg u v = if G.Adj u v then wg s(u, v) else 0 := by
  rfl

/-- Entry of `weightedAdjMatrix` on adjacent vertices. -/
theorem weightedAdjMatrix_of_adj {V R : Type*} [Zero R] {G : SimpleGraph V} [DecidableRel G.Adj]
    (wg : Sym2 V → R) {u v : V} (h : G.Adj u v) :
    weightedAdjMatrix G wg u v = wg s(u, v) := by
  simp [h]

/-- Entry of `weightedAdjMatrix` on non-adjacent vertices. -/
theorem weightedAdjMatrix_eq_zero_of_not_adj {V R : Type*} [Zero R] {G : SimpleGraph V}
    [DecidableRel G.Adj] (wg : Sym2 V → R) {u v : V} (h : ¬ G.Adj u v) :
    weightedAdjMatrix G wg u v = 0 := by
  simp [h]

/-- `weightedAdjMatrix` is symmetric (`Mᵀ = M`). -/
@[simp]
theorem transpose_weightedAdjMatrix {V R : Type*} [Zero R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wg : Sym2 V → R) :
    (weightedAdjMatrix G wg)ᵀ = weightedAdjMatrix G wg := by
  ext u v
  simp only [Matrix.transpose_apply, weightedAdjMatrix_apply, Sym2.eq_swap]
  by_cases h : G.Adj v u
  · simp [h, h.symm]
  · have h' : ¬ G.Adj u v := fun huv ↦ h huv.symm
    simp [h, h']

/-- `Matrix.IsSymm` form of `transpose_weightedAdjMatrix`. -/
theorem isSymm_weightedAdjMatrix {V R : Type*} [Zero R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wg : Sym2 V → R) :
    (weightedAdjMatrix G wg).IsSymm :=
  transpose_weightedAdjMatrix G wg

/-- Entrywise symmetry of `weightedAdjMatrix`. -/
theorem weightedAdjMatrix_comm {V R : Type*} [Zero R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wg : Sym2 V → R) (u v : V) :
    weightedAdjMatrix G wg u v = weightedAdjMatrix G wg v u :=
  congrFun (congrFun (transpose_weightedAdjMatrix G wg) v) u

/-- `weightedAdjMatrix` has zero diagonal because `G` is loopless. -/
theorem weightedAdjMatrix_diag {V R : Type*} [Zero R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wg : Sym2 V → R) (u : V) :
    weightedAdjMatrix G wg u u = 0 := by
  simp

/-- Unit edge weights `wg = 1` recover the ordinary adjacency matrix `G.adjMatrix R`. -/
@[simp]
theorem weightedAdjMatrix_one_eq_adjMatrix {V R : Type*} [Zero R] [One R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    weightedAdjMatrix G (1 : Sym2 V → R) = G.adjMatrix R := by
  ext u v
  simp [SimpleGraph.adjMatrix_apply]

/-- Constant-`1` function form of `weightedAdjMatrix_one_eq_adjMatrix`. -/
@[simp]
theorem weightedAdjMatrix_const_one_eq_adjMatrix {V R : Type*} [Zero R] [One R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedAdjMatrix G (fun _ ↦ (1 : R)) = G.adjMatrix R :=
  weightedAdjMatrix_one_eq_adjMatrix G

/-- Applying any zero-preserving map `f` entrywise to `weightedAdjMatrix G wg` yields
`weightedAdjMatrix G (f ∘ wg)`. -/
theorem weightedAdjMatrix_map {V R S : Type*} [Zero R] [Zero S] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wg : Sym2 V → R) (f : R → S) (hf : f 0 = 0) :
    (weightedAdjMatrix G wg).map f = weightedAdjMatrix G (f ∘ wg) := by
  ext u v
  by_cases h : G.Adj u v <;> simp [h, hf]

/-- When all edge weights on `G.edgeSet` are nonzero, an entry `weightedAdjMatrix G wg u v` is
nonzero if and only if `G.Adj u v`. -/
theorem weightedAdjMatrix_ne_zero_iff {V R : Type*} [Zero R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {wg : Sym2 V → R} (hwg : ∀ e ∈ G.edgeSet, wg e ≠ 0) (u v : V) :
    weightedAdjMatrix G wg u v ≠ 0 ↔ G.Adj u v := by
  by_cases h : G.Adj u v
  · simp [h, hwg s(u, v) h]
  · simp [h]

/-- Replacing every nonzero entry of `weightedAdjMatrix G wg` by `1` recovers the ordinary
adjacency matrix `G.adjMatrix S` whenever every edge of `G` has nonzero weight. -/
theorem map_ne_zero_weightedAdjMatrix_eq_adjMatrix {V R S : Type*} [Zero R] [DecidableEq R]
    [Zero S] [One S] (G : SimpleGraph V) [DecidableRel G.Adj] {wg : Sym2 V → R}
    (hwg : ∀ e ∈ G.edgeSet, wg e ≠ 0) :
    (weightedAdjMatrix G wg).map (fun x ↦ if x ≠ 0 then (1 : S) else 0) = G.adjMatrix S := by
  ext u v
  simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj u v
  · have hne : wg s(u, v) ≠ 0 := hwg s(u, v) h
    simp [h, hne]
  · simp [h]

/-- Reindexing `weightedAdjMatrix` along a graph isomorphism `e : G₁ ≃g G₂` with compatible edge
weights. -/
theorem submatrix_weightedAdjMatrix_iso {V₁ V₂ R : Type*} [Zero R] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂)
    (wg₁ : Sym2 V₁ → R) (wg₂ : Sym2 V₂ → R) (hwg : ∀ ed, wg₂ (Sym2.map e ed) = wg₁ ed) :
    (weightedAdjMatrix G₂ wg₂).submatrix e e = weightedAdjMatrix G₁ wg₁ := by
  ext u v
  simp only [Matrix.submatrix_apply, weightedAdjMatrix_apply, e.map_rel_iff]
  by_cases h : G₁.Adj u v
  · simpa [h] using hwg s(u, v)
  · simp [h]

/-- Multiplicative weight $\mathrm{wg}(C) = \prod_{e \in E(C)} \mathrm{wg}(e)$ of an unoriented
simple cycle `γ` in `G`. -/
def cycleWeight {V R : Type*} [CommMonoid R] {G : SimpleGraph V} (wg : Sym2 V → R)
    (γ : SimpleGraph.SimpleCycle G) : R :=
  ∏ e ∈ γ.edges, wg e

/-- Definitional formula for `cycleWeight`. -/
theorem cycleWeight_def {V R : Type*} [CommMonoid R] {G : SimpleGraph V} (wg : Sym2 V → R)
    (γ : SimpleGraph.SimpleCycle G) :
    cycleWeight wg γ = ∏ e ∈ γ.edges, wg e := by
  rfl

/-- Unit edge weights give `cycleWeight = 1` on every simple cycle. -/
@[simp]
theorem cycleWeight_one {V R : Type*} [CommMonoid R] {G : SimpleGraph V}
    (γ : SimpleGraph.SimpleCycle G) :
    cycleWeight (1 : Sym2 V → R) γ = 1 := by
  simp [cycleWeight_def]

/-- Constant-`1` function form of `cycleWeight_one`. -/
@[simp]
theorem cycleWeight_const_one {V R : Type*} [CommMonoid R] {G : SimpleGraph V}
    (γ : SimpleGraph.SimpleCycle G) :
    cycleWeight (fun _ ↦ (1 : R)) γ = 1 := by
  simp [cycleWeight_def]

/-- Compatibility of `cycleWeight` with any monoid homomorphism. -/
theorem map_cycleWeight {V R S : Type*} [CommMonoid R] [CommMonoid S] {F : Type*}
    [FunLike F R S] [MonoidHomClass F R S] (f : F) {G : SimpleGraph V} (wg : Sym2 V → R)
    (γ : SimpleGraph.SimpleCycle G) :
    f (cycleWeight wg γ) = cycleWeight (f ∘ wg) γ := by
  simp [cycleWeight_def, map_prod]

/-- Total weight $C_k(M) = \sum_{C \in \mathcal{C}_k(G)} \mathrm{wg}(C)$ of all unoriented simple
cycles of length `k` in `G`. -/
noncomputable def cycleWeightSum {V R : Type*} [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    (wg : Sym2 V → R) (k : ℕ) : R :=
  ∑ γ ∈ G.cyclesOfLength k, cycleWeight wg γ

/-- Definitional formula for `cycleWeightSum`. -/
theorem cycleWeightSum_def {V R : Type*} [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    (wg : Sym2 V → R) (k : ℕ) :
    cycleWeightSum G wg k = ∑ γ ∈ G.cyclesOfLength k, cycleWeight wg γ := by
  rfl

/-- Unit edge weights specialize `cycleWeightSum` to `(G.cycleCount k : R)`. -/
@[simp]
theorem cycleWeightSum_one {V R : Type*} [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    (k : ℕ) :
    cycleWeightSum G (1 : Sym2 V → R) k = (G.cycleCount k : R) := by
  rw [cycleWeightSum_def, SimpleGraph.cycleCount_def]
  simp

/-- Constant-`1` function form of `cycleWeightSum_one`. -/
@[simp]
theorem cycleWeightSum_const_one {V R : Type*} [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    (k : ℕ) :
    cycleWeightSum G (fun _ ↦ (1 : R)) k = (G.cycleCount k : R) :=
  cycleWeightSum_one G k

/-- `cycleWeightSum G wg k` vanishes for `k < 3`. -/
theorem cycleWeightSum_eq_zero_of_lt_three {V R : Type*} [Fintype V] [CommSemiring R]
    (G : SimpleGraph V) (wg : Sym2 V → R) {k : ℕ} (hk : k < 3) :
    cycleWeightSum G wg k = 0 := by
  rw [cycleWeightSum_def, G.cyclesOfLength_eq_empty_of_lt_three hk, Finset.sum_empty]

/-- `cycleWeightSum G wg k` vanishes when `k` exceeds the vertex count `Fintype.card V`. -/
theorem cycleWeightSum_eq_zero_of_card_lt {V R : Type*} [Fintype V] [CommSemiring R]
    (G : SimpleGraph V) (wg : Sym2 V → R) {k : ℕ} (hk : Fintype.card V < k) :
    cycleWeightSum G wg k = 0 := by
  rw [cycleWeightSum_def, G.cyclesOfLength_eq_empty_of_card_lt hk, Finset.sum_empty]

/-- Compatibility of `cycleWeightSum` with any ring homomorphism. -/
theorem map_cycleWeightSum {V R S : Type*} [Fintype V] [CommSemiring R] [CommSemiring S]
    {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (G : SimpleGraph V)
    (wg : Sym2 V → R) (k : ℕ) :
    f (cycleWeightSum G wg k) = cycleWeightSum G (f ∘ wg) k := by
  simp [cycleWeightSum_def, map_sum, map_cycleWeight]

/-- Invariance of `cycleWeightSum` along a graph isomorphism `e : G₁ ≃g G₂` with compatible edge
weights. -/
theorem cycleWeightSum_iso {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂] [CommRing R]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (k : ℕ)
    (wg₁ : Sym2 V₁ → R) (wg₂ : Sym2 V₂ → R) (hwg : ∀ ed, wg₂ (Sym2.map e ed) = wg₁ ed) :
    cycleWeightSum G₂ wg₂ k = cycleWeightSum G₁ wg₁ k := by
  simp only [cycleWeightSum_def, cycleWeight_def]
  exact SimpleGraph.Iso.sum_cyclesOfLength e k wg₁ wg₂ hwg

/-- The consolidated black weighted adjacency matrix `D.blackWeightedAdjMatrix hAlt` equals
`weightedAdjMatrix (D.toPDCode.blackTaitGraph hAlt) (D.blackEdgeWeight hAlt)`. -/
theorem blackWeightedAdjMatrix_eq_weightedAdjMatrix {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    D.blackWeightedAdjMatrix hAlt =
      weightedAdjMatrix (D.toPDCode.blackTaitGraph hAlt) (D.blackEdgeWeight hAlt) := by
  rw [D.blackWeightedAdjMatrix_def, weightedAdjMatrix_def]

/-- The consolidated white weighted adjacency matrix `D.whiteWeightedAdjMatrix hAlt` equals
`weightedAdjMatrix (D.toPDCode.whiteTaitGraph hAlt) (D.whiteEdgeWeight hAlt)`. -/
theorem whiteWeightedAdjMatrix_eq_weightedAdjMatrix {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    D.whiteWeightedAdjMatrix hAlt =
      weightedAdjMatrix (D.toPDCode.whiteTaitGraph hAlt) (D.whiteEdgeWeight hAlt) := by
  rw [D.whiteWeightedAdjMatrix_def, weightedAdjMatrix_def]

/-- Every edge of the consolidated black Tait graph has nonzero weight `D.blackEdgeWeight hAlt`. -/
theorem blackEdgeWeight_ne_zero_of_mem_edgeSet {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {e : Sym2 (D.toPDCode.BlackFace hAlt)}
    (he : e ∈ (D.toPDCode.blackTaitGraph hAlt).edgeSet) :
    D.blackEdgeWeight hAlt e ≠ 0 :=
  D.blackEdgeWeight_ne_zero_of_not_isDiag hAlt
    ((D.toPDCode.blackTaitGraph hAlt).not_isDiag_of_mem_edgeSet he)

/-- Every edge of the consolidated white Tait graph has nonzero weight `D.whiteEdgeWeight hAlt`. -/
theorem whiteEdgeWeight_ne_zero_of_mem_edgeSet {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {e : Sym2 (D.toPDCode.WhiteFace hAlt)}
    (he : e ∈ (D.toPDCode.whiteTaitGraph hAlt).edgeSet) :
    D.whiteEdgeWeight hAlt e ≠ 0 :=
  D.whiteEdgeWeight_ne_zero_of_not_isDiag hAlt
    ((D.toPDCode.whiteTaitGraph hAlt).not_isDiag_of_mem_edgeSet he)

/-- Replacing nonzero entries of `D.blackWeightedAdjMatrix hAlt` by `1` recovers the ordinary
adjacency matrix of `D.toPDCode.blackTaitGraph hAlt`. -/
theorem map_ne_zero_blackWeightedAdjMatrix_eq_adjMatrix {n : ℕ} {S : Type*} [Zero S] [One S]
    (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    (D.blackWeightedAdjMatrix hAlt).map (fun x ↦ if x ≠ 0 then (1 : S) else 0) =
      (D.toPDCode.blackTaitGraph hAlt).adjMatrix S := by
  rw [blackWeightedAdjMatrix_eq_weightedAdjMatrix]
  exact map_ne_zero_weightedAdjMatrix_eq_adjMatrix _ fun e he ↦
    blackEdgeWeight_ne_zero_of_mem_edgeSet D hAlt he

/-- Replacing nonzero entries of `D.whiteWeightedAdjMatrix hAlt` by `1` recovers the ordinary
adjacency matrix of `D.toPDCode.whiteTaitGraph hAlt`. -/
theorem map_ne_zero_whiteWeightedAdjMatrix_eq_adjMatrix {n : ℕ} {S : Type*} [Zero S] [One S]
    (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    (D.whiteWeightedAdjMatrix hAlt).map (fun x ↦ if x ≠ 0 then (1 : S) else 0) =
      (D.toPDCode.whiteTaitGraph hAlt).adjMatrix S := by
  rw [whiteWeightedAdjMatrix_eq_weightedAdjMatrix]
  exact map_ne_zero_weightedAdjMatrix_eq_adjMatrix _ fun e he ↦
    whiteEdgeWeight_ne_zero_of_mem_edgeSet D hAlt he

/-- For `2 < k`, the black Tait polynomial `D.cbPoly hAlt k` equals `cycleWeightSum` on
`D.toPDCode.blackTaitGraph hAlt` with edge weights `D.blackEdgeWeight hAlt`. -/
theorem cbPoly_eq_cycleWeightSum_of_two_lt {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {k : ℕ} (hk : 2 < k) :
    D.cbPoly hAlt k =
      cycleWeightSum (D.toPDCode.blackTaitGraph hAlt) (D.blackEdgeWeight hAlt) k := by
  rw [D.cbPoly_of_two_lt hAlt hk, cycleWeightSum_def]
  rfl

/-- For `2 < k`, the white Tait polynomial `D.cwPoly hAlt k` equals `cycleWeightSum` on
`D.toPDCode.whiteTaitGraph hAlt` with edge weights `D.whiteEdgeWeight hAlt`. -/
theorem cwPoly_eq_cycleWeightSum_of_two_lt {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {k : ℕ} (hk : 2 < k) :
    D.cwPoly hAlt k =
      cycleWeightSum (D.toPDCode.whiteTaitGraph hAlt) (D.whiteEdgeWeight hAlt) k := by
  rw [D.cwPoly_of_two_lt hAlt hk, cycleWeightSum_def]
  rfl

end WeightedGraphs

/-! ### 2. Squarefree Monomials, `squarefreePart`, `squarefreeExtract`, and `vertexVarMatrix` -/

section SquarefreeMonomials

variable {σ τ : Type*}

/-- An exponent vector `d : σ →₀ ℕ` is squarefree (multilinear) if `d i ≤ 1` for every `i`. -/
def IsSquarefreeMonomial (d : σ →₀ ℕ) : Prop :=
  ∀ i : σ, d i ≤ 1

/-- Definitional formula for `IsSquarefreeMonomial`. -/
theorem isSquarefreeMonomial_def (d : σ →₀ ℕ) :
    IsSquarefreeMonomial d = (∀ i : σ, d i ≤ 1) := by
  rfl

/-- Characterization of `IsSquarefreeMonomial`. -/
@[simp, grind =]
theorem isSquarefreeMonomial_iff (d : σ →₀ ℕ) :
    IsSquarefreeMonomial d ↔ ∀ i : σ, d i ≤ 1 := by
  rfl

/-- `IsSquarefreeMonomial d` holds iff every active variable `i ∈ d.support` has `d i ≤ 1`. -/
theorem isSquarefreeMonomial_iff_mem_support (d : σ →₀ ℕ) :
    IsSquarefreeMonomial d ↔ ∀ i ∈ d.support, d i ≤ 1 := by
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i ∈ d.support
  · exact h i hi
  · exact (Finsupp.notMem_support_iff.mp hi).symm ▸ Nat.zero_le 1

/-- Decidability of `IsSquarefreeMonomial` via finite support inspection. -/
scoped instance instDecidablePredIsSquarefreeMonomial :
    DecidablePred (IsSquarefreeMonomial (σ := σ)) :=
  fun d ↦ decidable_of_iff (∀ i ∈ d.support, d i ≤ 1)
    (isSquarefreeMonomial_iff_mem_support d).symm

/-- The constant monomial exponent `0` is squarefree. -/
theorem isSquarefreeMonomial_zero : IsSquarefreeMonomial (0 : σ →₀ ℕ) := by
  exact fun _ ↦ Nat.zero_le 1

/-- `Finsupp.single i n` is squarefree iff `n ≤ 1`. -/
theorem isSquarefreeMonomial_single (i : σ) (n : ℕ) :
    IsSquarefreeMonomial (Finsupp.single i n) ↔ n ≤ 1 := by
  classical
  refine ⟨fun h ↦ by simpa using h i, fun hn j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj; simpa using hn
  · simp [hj]

/-- Every unit coordinate vector `Finsupp.single i 1` is squarefree. -/
theorem isSquarefreeMonomial_single_one (i : σ) :
    IsSquarefreeMonomial (Finsupp.single i 1) :=
  (isSquarefreeMonomial_single i 1).mpr le_rfl

/-- Downward closure of `IsSquarefreeMonomial` under coordinatewise inequality. -/
theorem isSquarefreeMonomial_of_le {d₁ d₂ : σ →₀ ℕ} (h : d₁ ≤ d₂)
    (hd₂ : IsSquarefreeMonomial d₂) : IsSquarefreeMonomial d₁ := by
  exact fun i ↦ (h i).trans (hd₂ i)

private lemma sum_single_one_apply [DecidableEq σ] (T : Finset σ) (j : σ) :
    (∑ i ∈ T, Finsupp.single i 1) j = if j ∈ T then 1 else 0 := by
  simp [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

/-- Support of the subset indicator exponent vector `∑ i ∈ T, Finsupp.single i 1`. -/
theorem support_sum_single_one (T : Finset σ) :
    (∑ i ∈ T, Finsupp.single i 1).support = T := by
  classical
  ext j
  rw [Finsupp.mem_support_iff, sum_single_one_apply]
  split_ifs with hj <;> simp [hj]

/-- Every subset indicator exponent vector `∑ i ∈ T, Finsupp.single i 1` is squarefree. -/
theorem isSquarefreeMonomial_sum_single_one (T : Finset σ) :
    IsSquarefreeMonomial (∑ i ∈ T, Finsupp.single i 1) := by
  classical
  intro j
  rw [sum_single_one_apply]
  split_ifs <;> omega

/-- Total degree of `∑ i ∈ T, Finsupp.single i 1` equals `T.card`. -/
theorem degree_sum_single_one (T : Finset σ) :
    (∑ i ∈ T, Finsupp.single i 1).degree = T.card := by
  classical
  rw [Finsupp.degree_apply, support_sum_single_one]
  calc ∑ i ∈ T, (∑ x ∈ T, Finsupp.single x 1) i
      = ∑ _i ∈ T, (1 : ℕ) := Finset.sum_congr rfl fun i hi ↦ by
          rw [sum_single_one_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    _ = T.card := by simp

/-- Every squarefree exponent vector equals the indicator sum over its support. -/
theorem eq_sum_single_one_of_isSquarefreeMonomial {d : σ →₀ ℕ} (hd : IsSquarefreeMonomial d) :
    d = ∑ i ∈ d.support, Finsupp.single i 1 := by
  classical
  ext j
  rw [sum_single_one_apply]
  by_cases hj : j ∈ d.support
  · have hpos : 0 < d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have hle : d j ≤ 1 := hd j
    simp only [hj, ↓reduceIte]
    omega
  · simp [hj, Finsupp.notMem_support_iff.mp hj]

/-- Injectivity of `T ↦ ∑ i ∈ T, Finsupp.single i 1`. -/
theorem sum_single_one_injective :
    Function.Injective (fun T : Finset σ ↦ ∑ i ∈ T, Finsupp.single i 1) :=
  fun _ _ h ↦ by simpa only [support_sum_single_one] using congrArg Finsupp.support h

/-- Injective `Finsupp.mapDomain` preserves and reflects `IsSquarefreeMonomial`. -/
theorem isSquarefreeMonomial_mapDomain_iff {f : σ → τ} (hf : Function.Injective f) (d : σ →₀ ℕ) :
    IsSquarefreeMonomial (d.mapDomain f) ↔ IsSquarefreeMonomial d := by
  refine ⟨fun h i ↦ by simpa only [Finsupp.mapDomain_apply_of_injective hf] using h (f i),
    fun h t ↦ ?_⟩
  by_cases ht : t ∈ Set.range f
  · obtain ⟨i, rfl⟩ := ht
    rw [Finsupp.mapDomain_apply_of_injective hf]
    exact h i
  · rw [Finsupp.mapDomain_of_notMem_range d t ht]
    exact Nat.zero_le 1

/-- Product of distinct variables `∏ i ∈ T, MvPolynomial.X i` as a monic monomial. -/
theorem prod_X_eq_monomial_sum_single_one {R : Type*} [CommSemiring R] (T : Finset σ) :
    (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial σ R)) =
      MvPolynomial.monomial (∑ i ∈ T, Finsupp.single i 1) 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

end SquarefreeMonomials

section SquarefreePartAndExtract

variable {σ τ R S : Type*} [CommSemiring R]

/-- The squarefree part $\mathrm{SF}(P)$ of `P : MvPolynomial σ R`, retaining only monomials
with squarefree exponent vectors. -/
noncomputable def squarefreePart (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ d ∈ P.support.filter IsSquarefreeMonomial, MvPolynomial.monomial d (P.coeff d)

/-- Definitional formula for `squarefreePart`. -/
theorem squarefreePart_def (P : MvPolynomial σ R) :
    squarefreePart P =
      ∑ d ∈ P.support.filter IsSquarefreeMonomial, MvPolynomial.monomial d (P.coeff d) := by
  rfl

/-- Coefficientwise characterization of `squarefreePart`. -/
@[simp, grind =]
theorem coeff_squarefreePart (P : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (squarefreePart P).coeff d = if IsSquarefreeMonomial d then P.coeff d else 0 := by
  classical
  rw [squarefreePart_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter,
    MvPolynomial.mem_support_iff]
  by_cases hd : IsSquarefreeMonomial d
  · by_cases hp : P.coeff d = 0
    · simp [hp]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp, hd⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hd h]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hd h.2).elim,
      ite_eq_right_iff.mpr fun h ↦ (hd h).elim]

/-- Support of `squarefreePart P`. -/
@[simp, grind =]
theorem support_squarefreePart (P : MvPolynomial σ R) :
    (squarefreePart P).support = P.support.filter IsSquarefreeMonomial := by
  ext d
  simp only [MvPolynomial.mem_support_iff, coeff_squarefreePart, Finset.mem_filter]
  by_cases hd : IsSquarefreeMonomial d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h]
    exact ⟨fun hp ↦ ⟨hp, hd⟩, fun h ↦ h.1⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ (hd h.2).elim⟩

@[simp]
theorem squarefreePart_zero : squarefreePart (0 : MvPolynomial σ R) = 0 := by
  ext d; simp

@[simp]
theorem squarefreePart_add (P Q : MvPolynomial σ R) :
    squarefreePart (P + Q) = squarefreePart P + squarefreePart Q := by
  ext d
  simp only [coeff_squarefreePart, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  split_ifs <;> simp

/-- `squarefreePart` commutes with finite sums. -/
theorem squarefreePart_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    squarefreePart (∑ i ∈ s, f i) = ∑ i ∈ s, squarefreePart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, squarefreePart_add, ih]

@[simp]
theorem squarefreePart_smul (r : R) (P : MvPolynomial σ R) :
    squarefreePart (r • P) = r • squarefreePart P := by
  ext d
  simp only [coeff_squarefreePart, MvPolynomial.coeff_smul, smul_eq_mul]
  split_ifs <;> simp

/-- `squarefreePart` commutes with `ℕ`-scalar multiplication. -/
theorem squarefreePart_nsmul (n : ℕ) (P : MvPolynomial σ R) :
    squarefreePart (n • P) = n • squarefreePart P := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, squarefreePart_add, ih]

@[simp]
theorem squarefreePart_C_mul (r : R) (P : MvPolynomial σ R) :
    squarefreePart (MvPolynomial.C r * P) = MvPolynomial.C r * squarefreePart P := by
  rw [← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul, squarefreePart_smul]

@[simp]
theorem squarefreePart_C (r : R) :
    squarefreePart (MvPolynomial.C r : MvPolynomial σ R) = MvPolynomial.C r := by
  classical
  ext d
  rw [coeff_squarefreePart]
  split_ifs with hd
  · rfl
  · rw [MvPolynomial.coeff_C]
    symm
    exact ite_eq_right_iff.mpr fun h ↦ (hd (h ▸ isSquarefreeMonomial_zero)).elim

@[simp]
theorem squarefreePart_one : squarefreePart (1 : MvPolynomial σ R) = 1 :=
  squarefreePart_C 1

@[simp]
theorem squarefreePart_X (i : σ) :
    squarefreePart (MvPolynomial.X i : MvPolynomial σ R) = MvPolynomial.X i := by
  classical
  ext d
  rw [coeff_squarefreePart]
  split_ifs with hd
  · rfl
  · rw [MvPolynomial.coeff_X]
    symm
    exact ite_eq_right_iff.mpr fun h ↦ (hd (h ▸ isSquarefreeMonomial_single_one i)).elim

/-- Action of `squarefreePart` on a single monomial. -/
theorem squarefreePart_monomial (d : σ →₀ ℕ) (r : R) :
    squarefreePart (MvPolynomial.monomial d r) =
      if IsSquarefreeMonomial d then MvPolynomial.monomial d r else 0 := by
  classical
  ext m
  rw [coeff_squarefreePart]
  by_cases hd : IsSquarefreeMonomial d <;> by_cases hm : IsSquarefreeMonomial m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, ite_eq_left_iff.mpr fun h ↦ absurd hd h]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim, ite_eq_left_iff.mpr fun h ↦ absurd hd h,
      MvPolynomial.coeff_monomial]
    symm
    exact ite_eq_right_iff.mpr fun h ↦ (hm (h ▸ hd)).elim
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, ite_eq_right_iff.mpr fun h ↦ (hd h).elim,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, MvPolynomial.coeff_monomial]
    exact ite_eq_right_iff.mpr fun h ↦ (hd (h ▸ hm)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim, ite_eq_right_iff.mpr fun h ↦ (hd h).elim,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

@[simp]
theorem squarefreePart_idem (P : MvPolynomial σ R) :
    squarefreePart (squarefreePart P) = squarefreePart P := by
  ext d
  simp only [coeff_squarefreePart]
  split_ifs <;> simp

/-- `squarefreePart` commutes with `MvPolynomial.map φ` for any ring homomorphism `φ`. -/
theorem squarefreePart_map [CommSemiring S] (φ : R →+* S) (P : MvPolynomial σ R) :
    squarefreePart (MvPolynomial.map φ P) = MvPolynomial.map φ (squarefreePart P) := by
  ext d
  simp only [coeff_squarefreePart, MvPolynomial.coeff_map]
  split_ifs <;> simp

/-- `squarefreePart` commutes with `MvPolynomial.rename f` for any injective map `f`. -/
theorem squarefreePart_rename {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ R) :
    squarefreePart (MvPolynomial.rename f P) = MvPolynomial.rename f (squarefreePart P) := by
  ext d
  by_cases hd : ∃ u : σ →₀ ℕ, u.mapDomain f = d
  · obtain ⟨u, rfl⟩ := hd
    simp only [coeff_squarefreePart, MvPolynomial.coeff_rename_mapDomain f hf,
      isSquarefreeMonomial_mapDomain_iff hf]
  · have hz₁ : (MvPolynomial.rename f P).coeff d = 0 :=
      MvPolynomial.coeff_rename_eq_zero f P d fun u hu ↦ (hd ⟨u, hu⟩).elim
    have hz₂ : (MvPolynomial.rename f (squarefreePart P)).coeff d = 0 :=
      MvPolynomial.coeff_rename_eq_zero f (squarefreePart P) d fun u hu ↦ (hd ⟨u, hu⟩).elim
    rw [coeff_squarefreePart, hz₁, hz₂, ite_self]

/-- `squarefreePart` preserves homogeneity of degree `k`. -/
theorem IsHomogeneous.squarefreePart {P : MvPolynomial σ R} {k : ℕ} (hP : P.IsHomogeneous k) :
    (squarefreePart P).IsHomogeneous k := by
  rw [squarefreePart_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have hd_deg : d.degree = k := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hd).1)
  exact MvPolynomial.isHomogeneous_monomial (P.coeff d) hd_deg

variable (σ R) in
/-- `squarefreePart` bundled as an `R`-linear endomorphism of `MvPolynomial σ R`. -/
noncomputable def squarefreePartLinearMap : MvPolynomial σ R →ₗ[R] MvPolynomial σ R where
  toFun := squarefreePart
  map_add' := squarefreePart_add
  map_smul' := squarefreePart_smul

/-- Definitional formula for `squarefreePartLinearMap`. -/
theorem squarefreePartLinearMap_def :
    (squarefreePartLinearMap σ R : MvPolynomial σ R → MvPolynomial σ R) = squarefreePart := by
  rfl

@[simp]
theorem squarefreePartLinearMap_apply (P : MvPolynomial σ R) :
    squarefreePartLinearMap σ R P = squarefreePart P := by
  rfl

@[simp]
theorem squarefreePart_neg {R' : Type*} [CommRing R'] (P : MvPolynomial σ R') :
    squarefreePart (-P) = -squarefreePart P := by
  exact (squarefreePartLinearMap σ R').map_neg P

@[simp]
theorem squarefreePart_sub {R' : Type*} [CommRing R'] (P Q : MvPolynomial σ R') :
    squarefreePart (P - Q) = squarefreePart P - squarefreePart Q := by
  exact (squarefreePartLinearMap σ R').map_sub P Q

/-- Squarefree extraction $\mathrm{sq}(P) = \mathrm{SF}(P)|_{x_i = 1}$, evaluating the squarefree
part of `P` at `1` in every vertex variable. -/
noncomputable def squarefreeExtract (P : MvPolynomial σ R) : R :=
  MvPolynomial.eval (fun _ ↦ (1 : R)) (squarefreePart P)

/-- Definitional formula for `squarefreeExtract`. -/
theorem squarefreeExtract_def (P : MvPolynomial σ R) :
    squarefreeExtract P = MvPolynomial.eval (fun _ ↦ (1 : R)) (squarefreePart P) := by
  rfl

/-- Explicit sum of squarefree monomial coefficients for `squarefreeExtract`. -/
theorem squarefreeExtract_eq_sum (P : MvPolynomial σ R) :
    squarefreeExtract P = ∑ d ∈ P.support.filter IsSquarefreeMonomial, P.coeff d := by
  rw [squarefreeExtract_def, squarefreePart_def, MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.eval_monomial]
  simp

@[simp]
theorem squarefreeExtract_squarefreePart (P : MvPolynomial σ R) :
    squarefreeExtract (squarefreePart P) = squarefreeExtract P := by
  rw [squarefreeExtract_def, squarefreePart_idem, ← squarefreeExtract_def]

@[simp]
theorem squarefreeExtract_zero : squarefreeExtract (0 : MvPolynomial σ R) = 0 := by
  simp [squarefreeExtract_def]

@[simp]
theorem squarefreeExtract_add (P Q : MvPolynomial σ R) :
    squarefreeExtract (P + Q) = squarefreeExtract P + squarefreeExtract Q := by
  simp [squarefreeExtract_def, MvPolynomial.eval_add]

/-- `squarefreeExtract` commutes with finite sums. -/
theorem squarefreeExtract_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    squarefreeExtract (∑ i ∈ s, f i) = ∑ i ∈ s, squarefreeExtract (f i) := by
  simp [squarefreeExtract_def, squarefreePart_sum]

@[simp]
theorem squarefreeExtract_smul (r : R) (P : MvPolynomial σ R) :
    squarefreeExtract (r • P) = r * squarefreeExtract P := by
  simp [squarefreeExtract_def]

/-- `squarefreeExtract` commutes with `ℕ`-scalar multiplication. -/
theorem squarefreeExtract_nsmul (n : ℕ) (P : MvPolynomial σ R) :
    squarefreeExtract (n • P) = n • squarefreeExtract P := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, squarefreeExtract_add, ih]

@[simp]
theorem squarefreeExtract_C_mul (r : R) (P : MvPolynomial σ R) :
    squarefreeExtract (MvPolynomial.C r * P) = r * squarefreeExtract P := by
  rw [← MvPolynomial.smul_eq_C_mul, squarefreeExtract_smul]

@[simp]
theorem squarefreeExtract_C (r : R) :
    squarefreeExtract (MvPolynomial.C r : MvPolynomial σ R) = r := by
  simp [squarefreeExtract_def]

@[simp]
theorem squarefreeExtract_one : squarefreeExtract (1 : MvPolynomial σ R) = 1 :=
  squarefreeExtract_C 1

@[simp]
theorem squarefreeExtract_X (i : σ) :
    squarefreeExtract (MvPolynomial.X i : MvPolynomial σ R) = 1 := by
  simp [squarefreeExtract_def]

/-- `squarefreeExtract` on a single monomial returns its coefficient if squarefree and `0`
otherwise. -/
theorem squarefreeExtract_monomial (d : σ →₀ ℕ) (r : R) :
    squarefreeExtract (MvPolynomial.monomial d r) = if IsSquarefreeMonomial d then r else 0 := by
  rw [squarefreeExtract_def, squarefreePart_monomial]
  split_ifs with hd
  · rw [MvPolynomial.eval_monomial]; simp
  · simp

/-- `squarefreeExtract` commutes with `MvPolynomial.map φ` for any ring homomorphism `φ`. -/
theorem squarefreeExtract_map [CommSemiring S] (φ : R →+* S) (P : MvPolynomial σ R) :
    squarefreeExtract (MvPolynomial.map φ P) = φ (squarefreeExtract P) := by
  rw [squarefreeExtract_def, squarefreePart_map, MvPolynomial.eval_map, squarefreeExtract_def]
  change MvPolynomial.eval₂ φ (fun _ ↦ (1 : S)) (squarefreePart P) =
    φ (MvPolynomial.eval (fun _ ↦ (1 : R)) (squarefreePart P))
  rw [MvPolynomial.eval_eq, MvPolynomial.eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [map_mul, map_prod]
  simp

/-- `squarefreeExtract` is invariant under `MvPolynomial.rename f` for any injective map `f`. -/
theorem squarefreeExtract_rename {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ R) :
    squarefreeExtract (MvPolynomial.rename f P) = squarefreeExtract P := by
  rw [squarefreeExtract_def, squarefreePart_rename hf, MvPolynomial.eval_rename,
    squarefreeExtract_def]
  rfl

variable (σ R) in
/-- `squarefreeExtract` bundled as an `R`-linear functional `MvPolynomial σ R →ₗ[R] R`. -/
noncomputable def squarefreeExtractLinearMap : MvPolynomial σ R →ₗ[R] R where
  toFun := squarefreeExtract
  map_add' := squarefreeExtract_add
  map_smul' := squarefreeExtract_smul

/-- Definitional formula for `squarefreeExtractLinearMap`. -/
theorem squarefreeExtractLinearMap_def :
    (squarefreeExtractLinearMap σ R : MvPolynomial σ R → R) = squarefreeExtract := by
  rfl

@[simp]
theorem squarefreeExtractLinearMap_apply (P : MvPolynomial σ R) :
    squarefreeExtractLinearMap σ R P = squarefreeExtract P := by
  rfl

@[simp]
theorem squarefreeExtract_neg {R' : Type*} [CommRing R'] (P : MvPolynomial σ R') :
    squarefreeExtract (-P) = -squarefreeExtract P := by
  exact (squarefreeExtractLinearMap σ R').map_neg P

@[simp]
theorem squarefreeExtract_sub {R' : Type*} [CommRing R'] (P Q : MvPolynomial σ R') :
    squarefreeExtract (P - Q) = squarefreeExtract P - squarefreeExtract Q := by
  exact (squarefreeExtractLinearMap σ R').map_sub P Q

/-- Over a finite variable set `σ`, `squarefreeExtract P` equals the sum over all subsets
`T : Finset σ` of the coefficient of $\prod_{i \in T} x_i$ in `P`. -/
theorem squarefreeExtract_eq_sum_powerset [Fintype σ] (P : MvPolynomial σ R) :
    squarefreeExtract P = ∑ T : Finset σ, P.coeff (∑ i ∈ T, Finsupp.single i 1) := by
  classical
  rw [squarefreeExtract_eq_sum]
  let g : Finset σ → σ →₀ ℕ := fun T ↦ ∑ i ∈ T, Finsupp.single i 1
  have hsub : P.support.filter IsSquarefreeMonomial ⊆ Finset.univ.image g := fun d hd ↦
    Finset.mem_image.mpr ⟨d.support, Finset.mem_univ _,
      (eq_sum_single_one_of_isSquarefreeMonomial (Finset.mem_filter.mp hd).2).symm⟩
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ sum_single_one_injective h]
  · intro d hd hn
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_filter, MvPolynomial.mem_support_iff, not_and] at hn
    by_contra hne
    exact hn hne (isSquarefreeMonomial_sum_single_one T)

/-- For a homogeneous polynomial `P` of degree `k` over a finite variable set `σ`,
`squarefreeExtract P` sums the coefficients of $\prod_{i \in T} x_i$ over `k`-subsets `T`. -/
theorem squarefreeExtract_eq_sum_powersetCard [Fintype σ] {P : MvPolynomial σ R} {k : ℕ}
    (hP : P.IsHomogeneous k) :
    squarefreeExtract P =
      ∑ T ∈ Finset.univ.powersetCard k, P.coeff (∑ i ∈ T, Finsupp.single i 1) := by
  classical
  rw [squarefreeExtract_eq_sum_powerset]
  have hsub : Finset.univ.powersetCard k ⊆ (Finset.univ : Finset (Finset σ)) :=
    Finset.subset_univ _
  refine (Finset.sum_subset hsub fun T _ hT ↦ ?_).symm
  rw [Finset.mem_powersetCard] at hT
  have hcard : T.card ≠ k := fun hc ↦ hT ⟨Finset.subset_univ T, hc⟩
  refine hP.coeff_eq_zero ?_
  rw [degree_sum_single_one]
  exact hcard

/-- A homogeneous polynomial of degree `k > Fintype.card σ` has zero squarefree extraction. -/
theorem squarefreeExtract_eq_zero_of_isHomogeneous_of_card_lt [Fintype σ] {P : MvPolynomial σ R}
    {k : ℕ} (hP : P.IsHomogeneous k) (hk : Fintype.card σ < k) :
    squarefreeExtract P = 0 := by
  classical
  rw [squarefreeExtract_eq_sum_powersetCard hP,
    Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

end SquarefreePartAndExtract

/-! ### 3. Vertex-Variable Diagonal Matrix and Vertex-Relabelling Invariance -/

section VertexVarMatrixAndOrderInvariance

/-- Diagonal matrix $X = \mathrm{diag}(x_i)_{i \in V}$ of vertex indeterminates over `R`. -/
noncomputable def vertexVarMatrix (V R : Type*) [DecidableEq V] [CommSemiring R] :
    Matrix V V (MvPolynomial V R) :=
  Matrix.diagonal MvPolynomial.X

/-- Definitional formula for `vertexVarMatrix`. -/
theorem vertexVarMatrix_def (V R : Type*) [DecidableEq V] [CommSemiring R] :
    vertexVarMatrix V R = Matrix.diagonal MvPolynomial.X := by
  rfl

/-- Entrywise evaluation of `vertexVarMatrix`. -/
@[simp, grind =]
theorem vertexVarMatrix_apply {V R : Type*} [DecidableEq V] [CommSemiring R] (i j : V) :
    vertexVarMatrix V R i j = if i = j then MvPolynomial.X i else 0 := by
  exact Matrix.diagonal_apply MvPolynomial.X i j

@[simp]
theorem transpose_vertexVarMatrix (V R : Type*) [DecidableEq V] [CommSemiring R] :
    (vertexVarMatrix V R)ᵀ = vertexVarMatrix V R := by
  rw [vertexVarMatrix_def, Matrix.diagonal_transpose]

/-- Entrywise formula $(X M)_{i j} = x_i m_{i j}$ for `vertexVarMatrix V R * M.map C`. -/
@[simp]
theorem vertexVarMatrix_mul_map_apply {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (M : Matrix V V R) (i j : V) :
    (vertexVarMatrix V R * M.map (MvPolynomial.C (σ := V))) i j =
      MvPolynomial.X i * MvPolynomial.C (M i j) := by
  rw [vertexVarMatrix_def]
  exact (Matrix.diagonal_mul (MvPolynomial.X : V → MvPolynomial V R)
    (M.map (MvPolynomial.C (σ := V))) i j).trans rfl

/-- Compatibility of `vertexVarMatrix` with `MvPolynomial.map φ` along a ring homomorphism `φ`. -/
theorem vertexVarMatrix_map {V R S : Type*} [DecidableEq V] [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) :
    (vertexVarMatrix V R).map (MvPolynomial.map φ) = vertexVarMatrix V S := by
  ext i j
  simp only [Matrix.map_apply, vertexVarMatrix_apply]
  split_ifs <;> simp

/-- Simultaneous relabelling of `M` and `vertexVarMatrix` under an equivalence `e : V₁ ≃ V₂`. -/
theorem vertexVarMatrix_mul_submatrix_map {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [CommSemiring R] (e : V₁ ≃ V₂) (M : Matrix V₁ V₁ R) :
    vertexVarMatrix V₂ R * (M.submatrix e.symm e.symm).map MvPolynomial.C =
      ((vertexVarMatrix V₁ R * M.map MvPolynomial.C).map (MvPolynomial.rename e)).submatrix
        e.symm e.symm := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.submatrix_apply, Matrix.map_apply, vertexVarMatrix_mul_map_apply, map_mul,
    MvPolynomial.rename_X, MvPolynomial.rename_C, Equiv.apply_symm_apply]

/-- Simultaneous relabelling identity $(X' M')^k = P (X M)^k P^{-1}$ in equivalence/submatrix
form under `e : V₁ ≃ V₂`. -/
theorem vertexVarMatrix_mul_submatrix_pow {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [CommSemiring R] (e : V₁ ≃ V₂) (M : Matrix V₁ V₁ R)
    (k : ℕ) :
    (vertexVarMatrix V₂ R * (M.submatrix e.symm e.symm).map MvPolynomial.C) ^ k =
      (((vertexVarMatrix V₁ R * M.map MvPolynomial.C) ^ k).map (MvPolynomial.rename e)).submatrix
        e.symm e.symm := by
  rw [vertexVarMatrix_mul_submatrix_map]
  induction k with
  | zero =>
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.one_apply, e.symm.injective.eq_iff]
  | succ k ih =>
    let φ : MvPolynomial V₁ R →+* MvPolynomial V₂ R := (MvPolynomial.rename e).toRingHom
    rw [pow_succ, ih, pow_succ, Matrix.submatrix_mul_equiv]
    congr 1
    exact ((RingHom.mapMatrix φ).map_mul _ _).symm

/-- Under vertex relabelling `e : V₁ ≃ V₂` and `M' = M.submatrix e.symm e.symm`, the trace of
$(X' M')^k$ equals `MvPolynomial.rename e` applied to the trace of $(X M)^k$. -/
theorem trace_vertexVarMatrix_mul_submatrix_pow {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [CommSemiring R] (e : V₁ ≃ V₂) (M : Matrix V₁ V₁ R)
    (k : ℕ) :
    ((vertexVarMatrix V₂ R * (M.submatrix e.symm e.symm).map MvPolynomial.C) ^ k).trace =
      MvPolynomial.rename e (((vertexVarMatrix V₁ R * M.map MvPolynomial.C) ^ k).trace) := by
  rw [vertexVarMatrix_mul_submatrix_pow, Matrix.trace, Matrix.trace, map_sum]
  simp only [Matrix.diag_apply, Matrix.submatrix_apply, Matrix.map_apply]
  exact e.symm.sum_comp fun i ↦
    MvPolynomial.rename e
      (((vertexVarMatrix V₁ R * M.map (MvPolynomial.C (σ := V₁))) ^ k) i i)

/-- Equivariance of `squarefreePart` of $\mathrm{tr}((X M)^k)$ under vertex relabelling
`e : V₁ ≃ V₂`. -/
theorem squarefreePart_trace_vertexVarMatrix_mul_submatrix_pow {V₁ V₂ R : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [CommSemiring R] (e : V₁ ≃ V₂)
    (M : Matrix V₁ V₁ R) (k : ℕ) :
    squarefreePart
        (((vertexVarMatrix V₂ R * (M.submatrix e.symm e.symm).map MvPolynomial.C) ^ k).trace) =
      MvPolynomial.rename e
        (squarefreePart (((vertexVarMatrix V₁ R * M.map MvPolynomial.C) ^ k).trace)) := by
  rw [trace_vertexVarMatrix_mul_submatrix_pow, squarefreePart_rename e.injective]

/-- Vertex-relabelling invariance of `squarefreeExtract` of $\mathrm{tr}((X M)^k)$ under
`e : V₁ ≃ V₂`. -/
theorem squarefreeExtract_trace_vertexVarMatrix_mul_submatrix_pow {V₁ V₂ R : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [CommSemiring R] (e : V₁ ≃ V₂)
    (M : Matrix V₁ V₁ R) (k : ℕ) :
    squarefreeExtract
        (((vertexVarMatrix V₂ R * (M.submatrix e.symm e.symm).map MvPolynomial.C) ^ k).trace) =
      squarefreeExtract (((vertexVarMatrix V₁ R * M.map MvPolynomial.C) ^ k).trace) := by
  rw [trace_vertexVarMatrix_mul_submatrix_pow, squarefreeExtract_rename e.injective]

/-- Under vertex relabelling `e : V₁ ≃ V₂` and `M' = M.submatrix e.symm e.symm`, the reverse
characteristic polynomial $\det(I - t X' M')$ (`charpolyRev`) equals `Polynomial.map` of
$\det(I - t X M)$ along `MvPolynomial.rename e`. -/
theorem charpolyRev_vertexVarMatrix_mul_submatrix {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [CommRing R] (e : V₁ ≃ V₂) (M : Matrix V₁ V₁ R) :
    (vertexVarMatrix V₂ R * (M.submatrix e.symm e.symm).map MvPolynomial.C).charpolyRev =
      ((vertexVarMatrix V₁ R * M.map MvPolynomial.C).charpolyRev).map
        (MvPolynomial.rename e).toRingHom := by
  rw [vertexVarMatrix_mul_submatrix_map]
  have hre :
      ((vertexVarMatrix V₁ R * M.map MvPolynomial.C).map (MvPolynomial.rename e)).submatrix
          e.symm e.symm =
        Matrix.reindex e e
          ((vertexVarMatrix V₁ R * M.map MvPolynomial.C).map
            (MvPolynomial.rename e).toRingHom) :=
    rfl
  rw [hre, Matrix.charpolyRev_reindex, Matrix.charpolyRev_map]

end VertexVarMatrixAndOrderInvariance

end Papers.arxiv_2608_06372
