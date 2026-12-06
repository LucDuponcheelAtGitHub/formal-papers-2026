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

public import PaperLib.LinearAlgebra.Matrix.LogDetTrace
public import Papers.arxiv_2608_06372.LowOrder

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-Order $CWR$ Evaluations on $K7a1$ and Alternating Link Benchmarks

This module formalizes the worked examples of Section 6 of Michał Jabłonowski, *Squarefree Matrix
Formulas for the CWR Invariant of Alternating Knots and Links* (`arXiv:2608.06372`,
`p19_grmat_17d.tex`, lines 1429–1470 and 1620–1657), together with
concrete `AlternatingLink` evaluations on the trefoil, Hopf link, and figure-eight knot:

1. **White Tait graph of $K7a1$ and $CWR_4$ verification**: constructs the $4$-vertex consolidated
   white graph `k7a1WhiteGraph : SimpleGraph (Fin 4)` and edge-weight map `k7a1WhiteWeight` in
   $\mathbb{Z}[w, r]$, verifies its $4 \times 4$ weighted adjacency matrix `k7a1WhiteMatrix`,
   computes $\mathrm{tr}(M^4)$, the principal-submatrix trace sums for $|S| = 3$, $|S| = 2$, and
   $|S| \le 1$, the alternating inclusion–exclusion sum $\gamma(\{1, 2, 3, 4\}) = 8 r^4 w^2$, the
   simple $4$-cycle weight sum $C_4(M) = r^4 w^2$, the squarefree log-determinant $t^4$
   coefficient $2 r^4 w^2$ over $\mathbb{Q}[w, r]$, and the Hadamard terms of $\Phi_4(M) = r^4 w^2$.
2. **Black Tait graph of $K7a1$ and $CWR_5$ verification**: constructs the $5$-vertex consolidated
   black graph `k7a1BlackGraph : SimpleGraph (Fin 5)` and edge-weight map `k7a1BlackWeight`,
   verifies its $5 \times 5$ weighted adjacency matrix `k7a1BlackMatrix`, computes the three trace
   terms $\mathrm{tr}(\overline{A}_B^5)$, $\mathrm{tr}(\Delta(\overline{A}_B) \overline{A}_B^3)$,
   and $\mathrm{tr}(\overline{A}_B^{\circ 3} \overline{A}_B^2)$, proves $\Phi_5(\overline{A}_B) =
   r^4 w$ and $C_5(\overline{A}_B) = r^4 w$ (realized by the unique Hamiltonian $5$-cycle
   $3 \to 1 \to 4 \to 2 \to 5 \to 3$), proves $\Phi_5(\overline{A}_W) = 0$ on the $4$-vertex white
   graph, and confirms both $CWR_4(K7a1) = (2 r^2 w^2, r^4 w^2)$ and $CWR_5(K7a1) = (r^4 w, 0)$.
3. **Concrete `AlternatingLink` checks**: evaluates `cwrRat trefoilLink 4 = (0, 0)` and
   `cwrRat trefoilLink 5 = (0, 0)` via `phiFour` and `phiFive` on `rightHandedTrefoilPDCode`,
   alongside non-vacuity and symmetry checks on `hopfAlternatingLink` and
   `figureEightAlternatingLink`.

All graph and matrix computations on $K7a1$ are proved unconditionally under standard Lean axioms;
link-level `AlternatingLink` theorems invoke
`PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_eq_of_reidemeisterEquiv` through `cbLink`, `cwLink`,
and `cwrRat`.

## Main declarations

* `Papers.arxiv_2608_06372.k7a1WhiteGraph`, `Papers.arxiv_2608_06372.k7a1WhiteWeight`,
  `Papers.arxiv_2608_06372.k7a1WhiteMatrix`,
  `Papers.arxiv_2608_06372.weightedAdjMatrix_k7a1WhiteGraph`.
* `Papers.arxiv_2608_06372.trace_k7a1WhiteMatrix_pow_four`,
  `Papers.arxiv_2608_06372.sum_powersetCard_three_trace_submatrix_k7a1WhiteMatrix`,
  `Papers.arxiv_2608_06372.sum_powersetCard_two_trace_submatrix_k7a1WhiteMatrix`,
  `Papers.arxiv_2608_06372.trace_submatrix_k7a1WhiteMatrix_of_card_le_one`,
  `Papers.arxiv_2608_06372.sum_alternating_trace_submatrix_k7a1WhiteMatrix`,
  `Papers.arxiv_2608_06372.cycleWeightSum_k7a1WhiteGraph_four`,
  `Papers.arxiv_2608_06372.squarefreeExtract_coeff_four_neg_logOf_k7a1WhiteMatrix`,
  `Papers.arxiv_2608_06372.vecSqSum_k7a1WhiteMatrix`,
  `Papers.arxiv_2608_06372.trace_hadamardSq_sq_k7a1WhiteMatrix`,
  `Papers.arxiv_2608_06372.eightPhiFour_k7a1WhiteMatrix`,
  `Papers.arxiv_2608_06372.phiFour_k7a1WhiteMatrix`.
* `Papers.arxiv_2608_06372.k7a1BlackGraph`, `Papers.arxiv_2608_06372.k7a1BlackWeight`,
  `Papers.arxiv_2608_06372.k7a1BlackMatrix`,
  `Papers.arxiv_2608_06372.weightedAdjMatrix_k7a1BlackGraph`,
  `Papers.arxiv_2608_06372.trace_k7a1BlackMatrix_pow_five`,
  `Papers.arxiv_2608_06372.trace_sqDegreeDiag_mul_cube_k7a1BlackMatrix`,
  `Papers.arxiv_2608_06372.trace_hadamardCube_mul_sq_k7a1BlackMatrix`,
  `Papers.arxiv_2608_06372.tenPhiFive_k7a1BlackMatrix`,
  `Papers.arxiv_2608_06372.phiFive_k7a1BlackMatrix`,
  `Papers.arxiv_2608_06372.cycleWeightSum_k7a1BlackGraph_five`,
  `Papers.arxiv_2608_06372.tenPhiFive_k7a1WhiteMatrix`,
  `Papers.arxiv_2608_06372.phiFive_k7a1WhiteMatrix`,
  `Papers.arxiv_2608_06372.cycleWeightSum_k7a1WhiteGraph_five`,
  `Papers.arxiv_2608_06372.eightPhiFour_k7a1BlackMatrix`,
  `Papers.arxiv_2608_06372.k7a1_cwr4_pair`,
  `Papers.arxiv_2608_06372.k7a1_cwr5_pair`.
* `Papers.arxiv_2608_06372.cwrRat_trefoilLink_four`,
  `Papers.arxiv_2608_06372.cwrRat_trefoilLink_five`,
  `Papers.arxiv_2608_06372.hopfAlternatingLink_cwr_two_nonvacuous`,
  `Papers.arxiv_2608_06372.figureEightAlternatingLink_cwr_nonvacuous`.

## Source correspondence

Corresponds to `p19_grmat_17d.tex` (`arXiv:2608.06372`),
Section 6 (`\label{sec:low-order}`):
* Example 6.4 (`\label{ex:k7a1-again}`, lines 1429–1470):
  `k7a1WhiteGraph`, `k7a1WhiteWeight`, `k7a1WhiteMatrix`, `weightedAdjMatrix_k7a1WhiteGraph`,
  `trace_k7a1WhiteMatrix_pow_four`,
  `sum_powersetCard_three_trace_submatrix_k7a1WhiteMatrix`,
  `sum_powersetCard_two_trace_submatrix_k7a1WhiteMatrix`,
  `trace_submatrix_k7a1WhiteMatrix_of_card_le_one`,
  `sum_alternating_trace_submatrix_k7a1WhiteMatrix`,
  `cycleWeightSum_k7a1WhiteGraph_four`,
  `squarefreeExtract_coeff_four_neg_logOf_k7a1WhiteMatrix`,
  `vecSqSum_k7a1WhiteMatrix`, `trace_hadamardSq_sq_k7a1WhiteMatrix`,
  `eightPhiFour_k7a1WhiteMatrix`, `phiFour_k7a1WhiteMatrix`.
* Example 6.7 (`\label{ex:k7a1-cwr5}`, lines 1620–1657):
  `k7a1BlackGraph`, `k7a1BlackWeight`, `k7a1BlackMatrix`, `weightedAdjMatrix_k7a1BlackGraph`,
  `trace_k7a1BlackMatrix_pow_five`, `trace_sqDegreeDiag_mul_cube_k7a1BlackMatrix`,
  `trace_hadamardCube_mul_sq_k7a1BlackMatrix`, `tenPhiFive_k7a1BlackMatrix`,
  `phiFive_k7a1BlackMatrix`, `cycleWeightSum_k7a1BlackGraph_five`,
  `degree_k7a1BlackGraph_zero`, `degree_k7a1BlackGraph_one`,
  `k7a1BlackGraph_hamiltonian_walk_weight`, `tenPhiFive_k7a1WhiteMatrix`,
  `phiFive_k7a1WhiteMatrix`, `cycleWeightSum_k7a1WhiteGraph_five`,
  `eightPhiFour_k7a1BlackMatrix`, `k7a1_cwr4_pair`, `k7a1_cwr5_pair`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_06372

open scoped Matrix
open SimpleGraph TauCeti KnotTheory

/-! ### 1. Principal-Submatrix Trace Helpers and Polynomial Cancellation -/

section Helpers

private def zeroOutside {V R : Type*} [Zero R] (A : Matrix V V R) [DecidableEq V]
    (S : Finset V) : Matrix V V R :=
  Matrix.of fun i j ↦ if i ∈ S ∧ j ∈ S then A i j else 0

private lemma submatrix_pow_apply_eq_zeroOutside {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (A : Matrix V V R) (S : Finset V) (m : ℕ) (i j : S) :
    ((A.submatrix (Subtype.val : S → V) Subtype.val) ^ (m + 1)) i j =
      ((zeroOutside A S) ^ (m + 1)) i.1 j.1 := by
  induction m generalizing i j with
  | zero =>
    simp [zeroOutside, i.2, j.2]
  | succ m ih =>
    rw [pow_succ (A.submatrix (Subtype.val : S → V) Subtype.val) (m + 1),
      pow_succ (zeroOutside A S) (m + 1), Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [ih]
    have hrhs :
        (∑ x : V, (zeroOutside A S ^ (m + 1)) i.1 x * zeroOutside A S x j.1) =
          ∑ x ∈ S, (zeroOutside A S ^ (m + 1)) i.1 x * A x j.1 := by
      trans ∑ x ∈ S, (zeroOutside A S ^ (m + 1)) i.1 x * zeroOutside A S x j.1
      · symm
        refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_
        simp [zeroOutside, hx]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [zeroOutside, hx, j.2]
    rw [hrhs, ← Finset.sum_coe_sort S]
    rfl

private lemma zeroOutside_pow_succ_notMem {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (A : Matrix V V R) (S : Finset V) (m : ℕ) {x : V} (hx : x ∉ S) :
    ((zeroOutside A S) ^ (m + 1)) x x = 0 := by
  rw [pow_succ', Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  simp [zeroOutside, hx]

private lemma trace_submatrix_pow_succ_eq_zeroOutside {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (A : Matrix V V R) (S : Finset V) (m : ℕ) :
    ((A.submatrix (Subtype.val : S → V) Subtype.val) ^ (m + 1)).trace =
      ((zeroOutside A S) ^ (m + 1)).trace := by
  rw [Matrix.trace, Matrix.trace]
  simp_rw [Matrix.diag_apply, submatrix_pow_apply_eq_zeroOutside]
  rw [Finset.sum_coe_sort S (fun x ↦ ((zeroOutside A S) ^ (m + 1)) x x)]
  refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_
  exact zeroOutside_pow_succ_notMem A S m hx

private lemma trace_submatrix_pow_four_eq_zeroOutside {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (A : Matrix V V R) (S : Finset V) :
    ((A.submatrix (Subtype.val : S → V) Subtype.val) ^ 4).trace =
      ((zeroOutside A S) ^ 4).trace :=
  trace_submatrix_pow_succ_eq_zeroOutside A S 3

private lemma trace_pow_four_eq_sum_sq_pow_two {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] {N : Matrix V V R} (hSymm : Nᵀ = N) :
    (N ^ 4).trace = ∑ i : V, ∑ j : V, ((N ^ 2) i j) ^ 2 := by
  have hN2 : (N ^ 2)ᵀ = N ^ 2 := by rw [Matrix.transpose_pow, hSymm]
  have hN2ij (i j : V) : (N ^ 2) j i = (N ^ 2) i j := congrFun (congrFun hN2 i) j
  rw [show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add], Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hN2ij i j]
  exact (sq ((N ^ 2) i j)).symm

private lemma polyInt_eq_of_nat_mul_eq {n : ℕ} (hn : n ≠ 0)
    {p q : MvPolynomial (Fin 2) ℤ}
    (h : (n : MvPolynomial (Fin 2) ℤ) * p = (n : MvPolynomial (Fin 2) ℤ) * q) :
    p = q := by
  apply polyIntToRat_injective
  have hrat := congrArg polyIntToRat h
  rw [map_mul, map_mul, map_natCast] at hrat
  have hcancel : ∀ f : MvPolynomial (Fin 2) ℚ,
      (1 / (n : ℚ) : ℚ) • ((n : MvPolynomial (Fin 2) ℚ) * f) = f := fun f ↦ by
    have hsm : (n : MvPolynomial (Fin 2) ℚ) * f = (n : ℚ) • f := by
      rw [MvPolynomial.smul_eq_C_mul, map_natCast]
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [hsm, ← mul_smul, one_div_mul_cancel hn0, one_smul]
  rw [← hcancel (polyIntToRat p), hrat, hcancel]

end Helpers

/-! ### 2. White Tait Graph of $K7a1$ and Verification of $CWR_4$ -/

section K7a1WhiteFour

/-- Boolean adjacency test on `Fin 4` for the consolidated white Tait graph of the knot `K7a1`,
with edges `{0, 1}`, `{0, 2}`, `{0, 3}`, `{1, 3}`, and `{2, 3}`. -/
def k7a1WhiteAdj (i j : Fin 4) : Bool :=
  (i == 0 && (j == 1 || j == 2 || j == 3)) ||
  (j == 0 && (i == 1 || i == 2 || i == 3)) ||
  (i == 3 && (j == 1 || j == 2)) ||
  (j == 3 && (i == 1 || i == 2))

/-- Definitional unfolding of `k7a1WhiteAdj`. -/
theorem k7a1WhiteAdj_def (i j : Fin 4) :
    k7a1WhiteAdj i j =
      ((i == 0 && (j == 1 || j == 2 || j == 3)) ||
       (j == 0 && (i == 1 || i == 2 || i == 3)) ||
       (i == 3 && (j == 1 || j == 2)) ||
       (j == 3 && (i == 1 || i == 2))) := by
  rfl

/-- Underlying `4`-vertex consolidated white Tait graph $G_W^*$ of the knot `K7a1`. -/
def k7a1WhiteGraph : SimpleGraph (Fin 4) where
  Adj i j := k7a1WhiteAdj i j = true
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

/-- Definitional unfolding of `k7a1WhiteGraph`. -/
theorem k7a1WhiteGraph_def :
    k7a1WhiteGraph =
      { Adj := fun i j ↦ k7a1WhiteAdj i j = true
        symm := ⟨fun i j h ↦ by revert i j h; decide⟩
        loopless := ⟨fun i h ↦ by revert i h; decide⟩ } := by
  rfl

/-- Adjacency characterization for `k7a1WhiteGraph`. -/
@[simp, grind =]
theorem k7a1WhiteGraph_adj (i j : Fin 4) :
    k7a1WhiteGraph.Adj i j ↔ k7a1WhiteAdj i j = true := by
  rfl

/-- Decidable adjacency instance for `k7a1WhiteGraph`. -/
scoped instance instDecidableRelK7a1WhiteGraphAdj : DecidableRel k7a1WhiteGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (k7a1WhiteAdj i j = true))

/-- Explicit edge set of `k7a1WhiteGraph`: `{0, 1}, {0, 2}, {0, 3}, {1, 3}, {2, 3}`. -/
theorem k7a1WhiteGraph_edgeFinset :
    k7a1WhiteGraph.edgeFinset = {s(0, 1), s(0, 2), s(0, 3), s(1, 3), s(2, 3)} := by
  decide

/-- Consolidated edge-weight function on `k7a1WhiteGraph` in $\mathbb{Z}[w, r]$ assigning
$r^2$ to `{0, 1}`, `{0, 2}` and $w$ to `{0, 3}`, `{1, 3}`, `{2, 3}`. -/
noncomputable def k7a1WhiteWeight (e : Sym2 (Fin 4)) : MvPolynomial (Fin 2) ℤ :=
  if e = s(0, 1) ∨ e = s(0, 2) then cwrR ^ 2
  else if e = s(0, 3) ∨ e = s(1, 3) ∨ e = s(2, 3) then cwrW
  else 0

/-- Definitional unfolding of `k7a1WhiteWeight`. -/
theorem k7a1WhiteWeight_def (e : Sym2 (Fin 4)) :
    k7a1WhiteWeight e =
      if e = s(0, 1) ∨ e = s(0, 2) then cwrR ^ 2
      else if e = s(0, 3) ∨ e = s(1, 3) ∨ e = s(2, 3) then cwrW
      else 0 := by
  rfl

/-- Weighted adjacency matrix $M = \overline{A}_W$ of `k7a1WhiteGraph` with weights
`k7a1WhiteWeight`. -/
noncomputable def k7a1WhiteMatrix : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 2) ℤ) :=
  weightedAdjMatrix k7a1WhiteGraph k7a1WhiteWeight

/-- Definitional unfolding of `k7a1WhiteMatrix`. -/
theorem k7a1WhiteMatrix_def :
    k7a1WhiteMatrix = weightedAdjMatrix k7a1WhiteGraph k7a1WhiteWeight := by
  rfl

/-- `weightedAdjMatrix k7a1WhiteGraph k7a1WhiteWeight` equals the explicit $4 \times 4$ matrix
$M = \overline{A}_W$ of $K7a1$. -/
theorem weightedAdjMatrix_k7a1WhiteGraph :
    weightedAdjMatrix k7a1WhiteGraph k7a1WhiteWeight =
      Matrix.of
        ![![0, cwrR ^ 2, cwrR ^ 2, cwrW],
          ![cwrR ^ 2, 0, 0, cwrW],
          ![cwrR ^ 2, 0, 0, cwrW],
          ![cwrW, cwrW, cwrW, 0]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [weightedAdjMatrix_apply, k7a1WhiteAdj, k7a1WhiteWeight_def]

private lemma k7a1WhiteMatrix_sq :
    k7a1WhiteMatrix ^ 2 =
      Matrix.of
        ![![2 * cwrR ^ 4 + cwrW ^ 2, cwrW ^ 2, cwrW ^ 2, 2 * cwrR ^ 2 * cwrW],
          ![cwrW ^ 2, cwrR ^ 4 + cwrW ^ 2, cwrR ^ 4 + cwrW ^ 2, cwrR ^ 2 * cwrW],
          ![cwrW ^ 2, cwrR ^ 4 + cwrW ^ 2, cwrR ^ 4 + cwrW ^ 2, cwrR ^ 2 * cwrW],
          ![2 * cwrR ^ 2 * cwrW, cwrR ^ 2 * cwrW, cwrR ^ 2 * cwrW, 3 * cwrW ^ 2]] := by
  rw [k7a1WhiteMatrix_def, weightedAdjMatrix_k7a1WhiteGraph]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Full fourth-power trace $\mathrm{tr}(M^4) = 8 r^8 + 24 r^4 w^2 + 18 w^4$ on $K7a1$'s white
graph. -/
theorem trace_k7a1WhiteMatrix_pow_four :
    (k7a1WhiteMatrix ^ 4).trace =
      8 * cwrR ^ 8 + 24 * cwrR ^ 4 * cwrW ^ 2 + 18 * cwrW ^ 4 := by
  rw [show k7a1WhiteMatrix ^ 4 = k7a1WhiteMatrix ^ 2 * k7a1WhiteMatrix ^ 2 by rw [← pow_add],
    k7a1WhiteMatrix_sq]
  simp [Matrix.trace, Fin.sum_univ_four]
  ring

/-- Sum of fourth-power principal-submatrix traces over $3$-vertex subsets of $K7a1$'s white graph:
$\sum_{|S| = 3} \mathrm{tr}(M[S]^4) = 12 r^8 + 16 r^4 w^2 + 24 w^4$. -/
theorem sum_powersetCard_three_trace_submatrix_k7a1WhiteMatrix :
    ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3,
        ((k7a1WhiteMatrix.submatrix (Subtype.val : S → Fin 4) Subtype.val) ^ 4).trace =
      12 * cwrR ^ 8 + 16 * cwrR ^ 4 * cwrW ^ 2 + 24 * cwrW ^ 4 := by
  have hcards : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by
    decide
  have hsymm : ∀ S : Finset (Fin 4), (zeroOutside k7a1WhiteMatrix S)ᵀ =
      zeroOutside k7a1WhiteMatrix S := fun S ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.transpose_apply, zeroOutside, Matrix.of_apply, and_comm,
      k7a1WhiteMatrix_def]
    rw [weightedAdjMatrix_comm]
  simp_rw [show (4 : ℕ) = 3 + 1 from rfl,
    trace_submatrix_pow_succ_eq_zeroOutside k7a1WhiteMatrix _ 3,
    show 3 + 1 = 4 from rfl]
  rw [hcards]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  rw [trace_pow_four_eq_sum_sq_pow_two (hsymm _),
    trace_pow_four_eq_sum_sq_pow_two (hsymm _),
    trace_pow_four_eq_sum_sq_pow_two (hsymm _),
    trace_pow_four_eq_sum_sq_pow_two (hsymm _)]
  simp only [sq, Matrix.mul_apply, zeroOutside, k7a1WhiteMatrix_def,
    weightedAdjMatrix_k7a1WhiteGraph, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finset.mem_insert,
    Finset.mem_singleton, true_or, or_true, and_self, ↓reduceIte, Fin.reduceEq, or_self,
    and_false, false_and]
  ring

/-- Sum of fourth-power principal-submatrix traces over $2$-vertex subsets of $K7a1$'s white graph:
$\sum_{|S| = 2} \mathrm{tr}(M[S]^4) = 4 r^8 + 6 w^4$. -/
theorem sum_powersetCard_two_trace_submatrix_k7a1WhiteMatrix :
    ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        ((k7a1WhiteMatrix.submatrix (Subtype.val : S → Fin 4) Subtype.val) ^ 4).trace =
      4 * cwrR ^ 8 + 6 * cwrW ^ 4 := by
  have hcards : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by
    decide
  have hsymm : ∀ S : Finset (Fin 4), (zeroOutside k7a1WhiteMatrix S)ᵀ =
      zeroOutside k7a1WhiteMatrix S := fun S ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.transpose_apply, zeroOutside, Matrix.of_apply, and_comm,
      k7a1WhiteMatrix_def]
    rw [weightedAdjMatrix_comm]
  simp_rw [show (4 : ℕ) = 3 + 1 from rfl,
    trace_submatrix_pow_succ_eq_zeroOutside k7a1WhiteMatrix _ 3,
    show 3 + 1 = 4 from rfl]
  rw [hcards]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  rw [trace_pow_four_eq_sum_sq_pow_two (hsymm _),
    trace_pow_four_eq_sum_sq_pow_two (hsymm _),
    trace_pow_four_eq_sum_sq_pow_two (hsymm _),
    trace_pow_four_eq_sum_sq_pow_two (hsymm _),
    trace_pow_four_eq_sum_sq_pow_two (hsymm _),
    trace_pow_four_eq_sum_sq_pow_two (hsymm _)]
  simp only [sq, Matrix.mul_apply, zeroOutside, k7a1WhiteMatrix_def,
    weightedAdjMatrix_k7a1WhiteGraph, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finset.mem_insert,
    Finset.mem_singleton, true_or, or_true, and_self, ↓reduceIte, Fin.reduceEq, or_self,
    and_false, false_and]
  ring

/-- Subsets `S` with `S.card ≤ 1` contribute `0` to the principal-submatrix fourth-power trace. -/
theorem trace_submatrix_k7a1WhiteMatrix_of_card_le_one {S : Finset (Fin 4)} (hS : S.card ≤ 1) :
    ((k7a1WhiteMatrix.submatrix (Subtype.val : S → Fin 4) Subtype.val) ^ 4).trace = 0 := by
  rw [trace_submatrix_pow_four_eq_zeroOutside k7a1WhiteMatrix S]
  have hz : zeroOutside k7a1WhiteMatrix S = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [zeroOutside, Matrix.of_apply, Matrix.zero_apply]
    split_ifs with h
    · obtain rfl : i = j := Finset.card_le_one.mp hS i h.1 j h.2
      simp [k7a1WhiteMatrix_def]
    · rfl
  rw [hz, zero_pow (by decide), Matrix.trace_zero]

/-- Alternating inclusion–exclusion trace sum $\gamma(\{1, 2, 3, 4\}) = 8 r^4 w^2$ on $K7a1$'s
white graph. -/
theorem sum_alternating_trace_submatrix_k7a1WhiteMatrix :
    ∑ S : Finset (Fin 4),
        (-1 : MvPolynomial (Fin 2) ℤ) ^ (4 - S.card) *
          ((k7a1WhiteMatrix.submatrix (Subtype.val : S → Fin 4) Subtype.val) ^ 4).trace =
      8 * cwrR ^ 4 * cwrW ^ 2 := by
  let f : Finset (Fin 4) → MvPolynomial (Fin 2) ℤ := fun S ↦
    (-1 : MvPolynomial (Fin 2) ℤ) ^ (4 - S.card) *
      ((k7a1WhiteMatrix.submatrix (Subtype.val : S → Fin 4) Subtype.val) ^ 4).trace
  have hpart : (∑ S : Finset (Fin 4), f S) =
      ∑ k ∈ Finset.range 5, ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard k, f S := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext S
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      exact ⟨S.card, Nat.lt_succ_of_le (S.card_le_univ.trans_eq (by simp)), rfl⟩
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro S hSi hSj
      exact hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans
        (Finset.mem_powersetCard.mp hSj).2)
  change (∑ S : Finset (Fin 4), f S) = 8 * cwrR ^ 4 * cwrW ^ 2
  rw [hpart]
  repeat rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero, zero_add]
  have h0 : ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 0, f S = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by
      have hc : S.card ≤ 1 := by rw [(Finset.mem_powersetCard.mp hS).2]; decide
      simp [f, trace_submatrix_k7a1WhiteMatrix_of_card_le_one hc]
  have h1 : ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 1, f S = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by
      have hc : S.card ≤ 1 := by rw [(Finset.mem_powersetCard.mp hS).2]
      simp [f, trace_submatrix_k7a1WhiteMatrix_of_card_le_one hc]
  have h2 : ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, f S =
      4 * cwrR ^ 8 + 6 * cwrW ^ 4 := by
    trans ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      ((k7a1WhiteMatrix.submatrix (Subtype.val : S → Fin 4) Subtype.val) ^ 4).trace
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      simp [f, (Finset.mem_powersetCard.mp hS).2]
    · exact sum_powersetCard_two_trace_submatrix_k7a1WhiteMatrix
  have h3 : ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3, f S =
      -(12 * cwrR ^ 8 + 16 * cwrR ^ 4 * cwrW ^ 2 + 24 * cwrW ^ 4) := by
    rw [← sum_powersetCard_three_trace_submatrix_k7a1WhiteMatrix, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    simp [f, (Finset.mem_powersetCard.mp hS).2]
  have h4 : ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 4, f S =
      8 * cwrR ^ 8 + 24 * cwrR ^ 4 * cwrW ^ 2 + 18 * cwrW ^ 4 := by
    have hp4 : (Finset.univ : Finset (Fin 4)).powersetCard 4 = {Finset.univ} := by decide
    rw [hp4, Finset.sum_singleton]
    simp only [f, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul]
    rw [trace_submatrix_pow_four_eq_zeroOutside k7a1WhiteMatrix Finset.univ]
    have huniv : zeroOutside k7a1WhiteMatrix Finset.univ = k7a1WhiteMatrix := by
      refine Matrix.ext fun i j ↦ ?_
      simp [zeroOutside]
    rw [huniv, trace_k7a1WhiteMatrix_pow_four]
  rw [h0, h1, h2, h3, h4]
  ring

/-- Hadamard row-square norm $S = \|M^{\circ 2} \mathbf{1}\|_2^2 = 6 r^8 + 8 r^4 w^2 + 12 w^4$ on
$K7a1$'s white graph. -/
theorem vecSqSum_k7a1WhiteMatrix :
    vecSqSum (hadamardSq k7a1WhiteMatrix *ᵥ onesVec (Fin 4) (MvPolynomial (Fin 2) ℤ)) =
      6 * cwrR ^ 8 + 8 * cwrR ^ 4 * cwrW ^ 2 + 12 * cwrW ^ 4 := by
  rw [k7a1WhiteMatrix_def, weightedAdjMatrix_k7a1WhiteGraph]
  simp [vecSqSum_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- Hadamard fourth-power sum $F = \mathrm{tr}((M^{\circ 2})^2) = 4 r^8 + 6 w^4$ on $K7a1$'s white
graph. -/
theorem trace_hadamardSq_sq_k7a1WhiteMatrix :
    (hadamardSq k7a1WhiteMatrix ^ 2).trace = 4 * cwrR ^ 8 + 6 * cwrW ^ 4 := by
  rw [k7a1WhiteMatrix_def, weightedAdjMatrix_k7a1WhiteGraph]
  simp [Matrix.trace, sq, Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- Integral $4$-cycle operator evaluation $8 \Phi_4(M) = 8 r^4 w^2$ on $K7a1$'s white graph. -/
theorem eightPhiFour_k7a1WhiteMatrix :
    eightPhiFour k7a1WhiteMatrix = 8 * cwrR ^ 4 * cwrW ^ 2 := by
  rw [eightPhiFour_def, trace_k7a1WhiteMatrix_pow_four, vecSqSum_k7a1WhiteMatrix,
    trace_hadamardSq_sq_k7a1WhiteMatrix]
  ring

/-- Rational $4$-cycle operator evaluation $\Phi_4(M) = r^4 w^2$ in $\mathbb{Q}[w, r]$ on $K7a1$'s
white graph. -/
theorem phiFour_k7a1WhiteMatrix :
    phiFour (k7a1WhiteMatrix.map polyIntToRat) = polyIntToRat (cwrR ^ 4 * cwrW ^ 2) := by
  refine phiFour_map_eq_of_eightPhiFour_eq ?_ polyIntToRat
  rw [eightPhiFour_k7a1WhiteMatrix]
  ring

/-- Simple $4$-cycle weight sum $C_4(M) = r^4 w^2$ on $K7a1$'s white graph. -/
theorem cycleWeightSum_k7a1WhiteGraph_four :
    cycleWeightSum k7a1WhiteGraph k7a1WhiteWeight 4 = cwrR ^ 4 * cwrW ^ 2 := by
  refine polyInt_eq_of_nat_mul_eq (n := 8) (by decide) ?_
  have h := eight_mul_cycleWeightSum_four_eq_eightPhiFour k7a1WhiteGraph k7a1WhiteWeight
  rw [← k7a1WhiteMatrix_def, eightPhiFour_k7a1WhiteMatrix] at h
  exact (by simpa using h : (8 : MvPolynomial (Fin 2) ℤ) * _ = _).trans (by push_cast; ring)

/-- `k7a1WhiteGraph` has a unique unoriented simple $4$-cycle (`cycleCount 4 = 1`). -/
theorem cycleCount_k7a1WhiteGraph_four : k7a1WhiteGraph.cycleCount 4 = 1 := by
  let ev1 : MvPolynomial (Fin 2) ℤ →+* ℤ := MvPolynomial.eval fun _ ↦ 1
  have hmap : k7a1WhiteMatrix.map ev1 = k7a1WhiteGraph.adjMatrix ℤ := by
    rw [k7a1WhiteMatrix_def, weightedAdjMatrix_k7a1WhiteGraph]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [ev1, SimpleGraph.adjMatrix_apply, k7a1WhiteAdj, cwrR_def, cwrW_def]
  have h8 : eightPhiFour (k7a1WhiteGraph.adjMatrix ℤ) = 8 := by
    rw [← hmap, map_eightPhiFour, eightPhiFour_k7a1WhiteMatrix]
    simp [ev1, cwrR_def, cwrW_def]
  have h := eight_mul_cycleCount_four_eq_eightPhiFour (R := ℤ) k7a1WhiteGraph
  rw [h8] at h
  omega

private lemma squarefreeExtract_coeff_four_neg_logOf_eq_two_mul_phiFour {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [Algebra ℚ R] (M : Matrix V V R) (hSymm : Mᵀ = M)
    (hdiag : ∀ i, M i i = 0) :
    squarefreeExtract
        (PowerSeries.coeff 4
          (-PowerSeries.logOf
            (((vertexVarMatrix V R * M.map MvPolynomial.C).charpolyRev :
                Polynomial (MvPolynomial V R)) :
              PowerSeries (MvPolynomial V R)))) =
      2 * phiFour M := by
  have h4 := Matrix.nat_mul_coeff_neg_logOf_charpolyRev
    (vertexVarMatrix V R * M.map MvPolynomial.C) (k := 4) (by decide)
  have h4sq := congrArg squarefreeExtract h4
  have hc4 : ((4 : ℕ) : MvPolynomial V R) = MvPolynomial.C (4 : R) := by
    rw [← MvPolynomial.C_eq_natCast, Nat.cast_ofNat]
  rw [hc4, squarefreeExtract_C_mul,
    squarefreeExtract_trace_vertexVarMatrix_mul_four_eq_eightPhiFour M hSymm hdiag] at h4sq
  have hcancel : ∀ x : R, algebraMap ℚ R (1 / 4) * ((4 : R) * x) = x := fun x ↦ by
    rw [← mul_assoc, ← map_ofNat (algebraMap ℚ R) 4, ← map_mul]
    norm_num
  rw [← hcancel (squarefreeExtract _), h4sq, phiFour_eq_algebraMap_eightPhiFour, ← mul_assoc,
    ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
  congr 2
  norm_num

/-- Squarefree $t^4$-coefficient of $-\log\det(I - t X M)$ over $\mathbb{Q}[w, r]$ on $K7a1$'s
white graph equals $2 r^4 w^2$. -/
theorem squarefreeExtract_coeff_four_neg_logOf_k7a1WhiteMatrix :
    squarefreeExtract
        (PowerSeries.coeff 4
          (-PowerSeries.logOf
            (((vertexVarMatrix (Fin 4) (MvPolynomial (Fin 2) ℚ) *
              (k7a1WhiteMatrix.map polyIntToRat).map MvPolynomial.C).charpolyRev :
                Polynomial (MvPolynomial (Fin 4) (MvPolynomial (Fin 2) ℚ))) :
              PowerSeries (MvPolynomial (Fin 4) (MvPolynomial (Fin 2) ℚ))))) =
      2 * polyIntToRat cwrR ^ 4 * polyIntToRat cwrW ^ 2 := by
  have hSymm : (k7a1WhiteMatrix.map polyIntToRat)ᵀ = k7a1WhiteMatrix.map polyIntToRat := by
    rw [← Matrix.transpose_map, k7a1WhiteMatrix_def, transpose_weightedAdjMatrix]
  have hdiag : ∀ i, (k7a1WhiteMatrix.map polyIntToRat) i i = 0 := fun i ↦ by
    simp [k7a1WhiteMatrix_def]
  rw [squarefreeExtract_coeff_four_neg_logOf_eq_two_mul_phiFour _ hSymm hdiag,
    phiFour_k7a1WhiteMatrix]
  simp only [map_mul, map_pow]
  ring

end K7a1WhiteFour

/-! ### 3. Black Tait Graph of $K7a1$ and Verification of $CWR_5$ -/

section K7a1BlackFive

/-- Boolean adjacency test on `Fin 5` for the consolidated black Tait graph of the knot `K7a1`,
with edges `{0, 2}`, `{0, 3}`, `{1, 3}`, `{1, 4}`, `{2, 3}`, `{2, 4}`, and `{3, 4}`. -/
def k7a1BlackAdj (i j : Fin 5) : Bool :=
  (i == 0 && (j == 2 || j == 3)) ||
  (j == 0 && (i == 2 || i == 3)) ||
  (i == 1 && (j == 3 || j == 4)) ||
  (j == 1 && (i == 3 || i == 4)) ||
  (i == 2 && (j == 3 || j == 4)) ||
  (j == 2 && (i == 3 || i == 4)) ||
  (i == 3 && j == 4) ||
  (j == 3 && i == 4)

/-- Definitional unfolding of `k7a1BlackAdj`. -/
theorem k7a1BlackAdj_def (i j : Fin 5) :
    k7a1BlackAdj i j =
      ((i == 0 && (j == 2 || j == 3)) ||
       (j == 0 && (i == 2 || i == 3)) ||
       (i == 1 && (j == 3 || j == 4)) ||
       (j == 1 && (i == 3 || i == 4)) ||
       (i == 2 && (j == 3 || j == 4)) ||
       (j == 2 && (i == 3 || i == 4)) ||
       (i == 3 && j == 4) ||
       (j == 3 && i == 4)) := by
  rfl

/-- Underlying `5`-vertex consolidated black Tait graph $G_B^*$ of the knot `K7a1`. -/
def k7a1BlackGraph : SimpleGraph (Fin 5) where
  Adj i j := k7a1BlackAdj i j = true
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

/-- Definitional unfolding of `k7a1BlackGraph`. -/
theorem k7a1BlackGraph_def :
    k7a1BlackGraph =
      { Adj := fun i j ↦ k7a1BlackAdj i j = true
        symm := ⟨fun i j h ↦ by revert i j h; decide⟩
        loopless := ⟨fun i h ↦ by revert i h; decide⟩ } := by
  rfl

/-- Adjacency characterization for `k7a1BlackGraph`. -/
@[simp, grind =]
theorem k7a1BlackGraph_adj (i j : Fin 5) :
    k7a1BlackGraph.Adj i j ↔ k7a1BlackAdj i j = true := by
  rfl

/-- Decidable adjacency instance for `k7a1BlackGraph`. -/
scoped instance instDecidableRelK7a1BlackGraphAdj : DecidableRel k7a1BlackGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (k7a1BlackAdj i j = true))

/-- Explicit edge set of `k7a1BlackGraph`. -/
theorem k7a1BlackGraph_edgeFinset :
    k7a1BlackGraph.edgeFinset =
      {s(0, 2), s(0, 3), s(1, 3), s(1, 4), s(2, 3), s(2, 4), s(3, 4)} := by
  decide

/-- Vertex `0` (first vertex of $G_B^*$) has degree `2`. -/
theorem degree_k7a1BlackGraph_zero : k7a1BlackGraph.degree 0 = 2 := by
  decide

/-- Vertex `1` (second vertex of $G_B^*$) has degree `2`. -/
theorem degree_k7a1BlackGraph_one : k7a1BlackGraph.degree 1 = 2 := by
  decide

/-- Consolidated edge-weight function on `k7a1BlackGraph` in $\mathbb{Z}[w, r]$ assigning $r$ to
`{0, 2}`, `{0, 3}`, `{1, 3}`, `{1, 4}` and $w$ to `{2, 3}`, `{2, 4}`, `{3, 4}`. -/
noncomputable def k7a1BlackWeight (e : Sym2 (Fin 5)) : MvPolynomial (Fin 2) ℤ :=
  if e = s(0, 2) ∨ e = s(0, 3) ∨ e = s(1, 3) ∨ e = s(1, 4) then cwrR
  else if e = s(2, 3) ∨ e = s(2, 4) ∨ e = s(3, 4) then cwrW
  else 0

/-- Definitional unfolding of `k7a1BlackWeight`. -/
theorem k7a1BlackWeight_def (e : Sym2 (Fin 5)) :
    k7a1BlackWeight e =
      if e = s(0, 2) ∨ e = s(0, 3) ∨ e = s(1, 3) ∨ e = s(1, 4) then cwrR
      else if e = s(2, 3) ∨ e = s(2, 4) ∨ e = s(3, 4) then cwrW
      else 0 := by
  rfl

/-- Weighted adjacency matrix $\overline{A}_B$ of `k7a1BlackGraph` with weights `k7a1BlackWeight`.
-/
noncomputable def k7a1BlackMatrix : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 2) ℤ) :=
  weightedAdjMatrix k7a1BlackGraph k7a1BlackWeight

/-- Definitional unfolding of `k7a1BlackMatrix`. -/
theorem k7a1BlackMatrix_def :
    k7a1BlackMatrix = weightedAdjMatrix k7a1BlackGraph k7a1BlackWeight := by
  rfl

/-- `weightedAdjMatrix k7a1BlackGraph k7a1BlackWeight` equals the explicit $5 \times 5$ matrix
$\overline{A}_B$ of $K7a1$. -/
theorem weightedAdjMatrix_k7a1BlackGraph :
    weightedAdjMatrix k7a1BlackGraph k7a1BlackWeight =
      Matrix.of
        ![![0, 0, cwrR, cwrR, 0],
          ![0, 0, 0, cwrR, cwrR],
          ![cwrR, 0, 0, cwrW, cwrW],
          ![cwrR, cwrR, cwrW, 0, cwrW],
          ![0, cwrR, cwrW, cwrW, 0]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [weightedAdjMatrix_apply, k7a1BlackAdj, k7a1BlackWeight_def]

private lemma k7a1BlackMatrix_sq :
    k7a1BlackMatrix ^ 2 =
      Matrix.of
        ![![2 * cwrR ^ 2, cwrR ^ 2, cwrR * cwrW, cwrR * cwrW, 2 * cwrR * cwrW],
          ![cwrR ^ 2, 2 * cwrR ^ 2, 2 * cwrR * cwrW, cwrR * cwrW, cwrR * cwrW],
          ![cwrR * cwrW, 2 * cwrR * cwrW, cwrR ^ 2 + 2 * cwrW ^ 2, cwrR ^ 2 + cwrW ^ 2,
            cwrW ^ 2],
          ![cwrR * cwrW, cwrR * cwrW, cwrR ^ 2 + cwrW ^ 2, 2 * cwrR ^ 2 + 2 * cwrW ^ 2,
            cwrR ^ 2 + cwrW ^ 2],
          ![2 * cwrR * cwrW, cwrR * cwrW, cwrW ^ 2, cwrR ^ 2 + cwrW ^ 2,
            cwrR ^ 2 + 2 * cwrW ^ 2]] := by
  rw [k7a1BlackMatrix_def, weightedAdjMatrix_k7a1BlackGraph]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

private lemma k7a1BlackMatrix_cube :
    k7a1BlackMatrix ^ 3 =
      Matrix.of
        ![![2 * cwrR ^ 2 * cwrW, 3 * cwrR ^ 2 * cwrW, 2 * cwrR ^ 3 + 3 * cwrR * cwrW ^ 2,
            3 * cwrR ^ 3 + 3 * cwrR * cwrW ^ 2, cwrR ^ 3 + 2 * cwrR * cwrW ^ 2],
          ![3 * cwrR ^ 2 * cwrW, 2 * cwrR ^ 2 * cwrW, cwrR ^ 3 + 2 * cwrR * cwrW ^ 2,
            3 * cwrR ^ 3 + 3 * cwrR * cwrW ^ 2, 2 * cwrR ^ 3 + 3 * cwrR * cwrW ^ 2],
          ![2 * cwrR ^ 3 + 3 * cwrR * cwrW ^ 2, cwrR ^ 3 + 2 * cwrR * cwrW ^ 2,
            2 * cwrR ^ 2 * cwrW + 2 * cwrW ^ 3, 4 * cwrR ^ 2 * cwrW + 3 * cwrW ^ 3,
            4 * cwrR ^ 2 * cwrW + 3 * cwrW ^ 3],
          ![3 * cwrR ^ 3 + 3 * cwrR * cwrW ^ 2, 3 * cwrR ^ 3 + 3 * cwrR * cwrW ^ 2,
            4 * cwrR ^ 2 * cwrW + 3 * cwrW ^ 3, 4 * cwrR ^ 2 * cwrW + 2 * cwrW ^ 3,
            4 * cwrR ^ 2 * cwrW + 3 * cwrW ^ 3],
          ![cwrR ^ 3 + 2 * cwrR * cwrW ^ 2, 2 * cwrR ^ 3 + 3 * cwrR * cwrW ^ 2,
            4 * cwrR ^ 2 * cwrW + 3 * cwrW ^ 3, 4 * cwrR ^ 2 * cwrW + 3 * cwrW ^ 3,
            2 * cwrR ^ 2 * cwrW + 2 * cwrW ^ 3]] := by
  rw [show k7a1BlackMatrix ^ 3 = k7a1BlackMatrix ^ 2 * k7a1BlackMatrix by rw [← pow_succ],
    k7a1BlackMatrix_sq, k7a1BlackMatrix_def, weightedAdjMatrix_k7a1BlackGraph]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five] <;> ring

/-- Fifth-power trace $\mathrm{tr}(\overline{A}_B^5) = 70 r^4 w + 100 r^2 w^3 + 30 w^5$ on
$K7a1$'s black graph. -/
theorem trace_k7a1BlackMatrix_pow_five :
    (k7a1BlackMatrix ^ 5).trace =
      70 * cwrR ^ 4 * cwrW + 100 * cwrR ^ 2 * cwrW ^ 3 + 30 * cwrW ^ 5 := by
  rw [show k7a1BlackMatrix ^ 5 = k7a1BlackMatrix ^ 3 * k7a1BlackMatrix ^ 2 by rw [← pow_add],
    k7a1BlackMatrix_cube, k7a1BlackMatrix_sq]
  simp [Matrix.trace, Fin.sum_univ_five]
  ring

/-- Weighted square-degree trace $\mathrm{tr}(\Delta(\overline{A}_B) \overline{A}_B^3) =
20 r^4 w + 24 r^2 w^3 + 12 w^5$ on $K7a1$'s black graph. -/
theorem trace_sqDegreeDiag_mul_cube_k7a1BlackMatrix :
    (sqDegreeDiag k7a1BlackMatrix * k7a1BlackMatrix ^ 3).trace =
      20 * cwrR ^ 4 * cwrW + 24 * cwrR ^ 2 * cwrW ^ 3 + 12 * cwrW ^ 5 := by
  have hdiag3 : ∀ i : Fin 5, (k7a1BlackMatrix ^ 3) i i =
      ![2 * cwrR ^ 2 * cwrW, 2 * cwrR ^ 2 * cwrW, 2 * cwrR ^ 2 * cwrW + 2 * cwrW ^ 3,
        4 * cwrR ^ 2 * cwrW + 2 * cwrW ^ 3, 2 * cwrR ^ 2 * cwrW + 2 * cwrW ^ 3] i := fun i ↦ by
    rw [k7a1BlackMatrix_cube]
    fin_cases i <;> rfl
  rw [sqDegreeDiag_def, Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.diagonal_mul, hdiag3]
  rw [k7a1BlackMatrix_def, weightedAdjMatrix_k7a1BlackGraph]
  simp only [Matrix.mulVec, dotProduct, hadamardSq_apply, onesVec_apply, mul_one,
    Fin.sum_univ_five, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Hadamard-cube trace $\mathrm{tr}(\overline{A}_B^{\circ 3} \overline{A}_B^2) =
8 r^4 w + 4 r^2 w^3 + 6 w^5$ on $K7a1$'s black graph. -/
theorem trace_hadamardCube_mul_sq_k7a1BlackMatrix :
    (hadamardCube k7a1BlackMatrix * k7a1BlackMatrix ^ 2).trace =
      8 * cwrR ^ 4 * cwrW + 4 * cwrR ^ 2 * cwrW ^ 3 + 6 * cwrW ^ 5 := by
  rw [k7a1BlackMatrix_sq, hadamardCube_def, k7a1BlackMatrix_def, weightedAdjMatrix_k7a1BlackGraph]
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_five]
  ring

/-- Integral $5$-cycle operator evaluation $10 \Phi_5(\overline{A}_B) = 10 r^4 w$ on $K7a1$'s
black graph. -/
theorem tenPhiFive_k7a1BlackMatrix :
    tenPhiFive k7a1BlackMatrix = 10 * cwrR ^ 4 * cwrW := by
  rw [tenPhiFive_def, trace_k7a1BlackMatrix_pow_five,
    trace_sqDegreeDiag_mul_cube_k7a1BlackMatrix, trace_hadamardCube_mul_sq_k7a1BlackMatrix]
  ring

/-- Rational $5$-cycle operator evaluation $\Phi_5(\overline{A}_B) = r^4 w$ in $\mathbb{Q}[w, r]$
on $K7a1$'s black graph. -/
theorem phiFive_k7a1BlackMatrix :
    phiFive (k7a1BlackMatrix.map polyIntToRat) = polyIntToRat (cwrR ^ 4 * cwrW) := by
  refine phiFive_map_eq_of_tenPhiFive_eq ?_ polyIntToRat
  rw [tenPhiFive_k7a1BlackMatrix]
  ring

/-- Simple $5$-cycle weight sum $C_5(\overline{A}_B) = r^4 w$ on $K7a1$'s black graph. -/
theorem cycleWeightSum_k7a1BlackGraph_five :
    cycleWeightSum k7a1BlackGraph k7a1BlackWeight 5 = cwrR ^ 4 * cwrW := by
  refine polyInt_eq_of_nat_mul_eq (n := 10) (by decide) ?_
  have h := ten_mul_cycleWeightSum_five_eq_tenPhiFive k7a1BlackGraph k7a1BlackWeight
  rw [← k7a1BlackMatrix_def, tenPhiFive_k7a1BlackMatrix] at h
  exact (by simpa using h : (10 : MvPolynomial (Fin 2) ℤ) * _ = _).trans (by push_cast; ring)

/-- `k7a1BlackGraph` has a unique unoriented simple $5$-cycle (`cycleCount 5 = 1`), realized by
the Hamiltonian traversal `2 → 0 → 3 → 1 → 4 → 2` ($3 \to 1 \to 4 \to 2 \to 5 \to 3$ in $1$-based
indexing) of weight $r^4 w$. -/
theorem k7a1BlackGraph_hamiltonian_walk_weight :
    let w : Fin 5 → Fin 5 := ![2, 0, 3, 1, 4]
    Function.Injective w ∧
      (∀ j : Fin 5, k7a1BlackGraph.Adj (w j) (w (j + 1))) ∧
      (∏ j : Fin 5, k7a1BlackMatrix (w j) (w (j + 1))) = cwrR ^ 4 * cwrW ∧
      k7a1BlackGraph.cycleCount 5 = 1 := by
  intro w
  have hinj : Function.Injective w := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [w] at hab ⊢
  have hadj : ∀ j : Fin 5, k7a1BlackGraph.Adj (w j) (w (j + 1)) := by
    intro j
    fin_cases j <;> decide
  have hwgt : (∏ j : Fin 5, k7a1BlackMatrix (w j) (w (j + 1))) = cwrR ^ 4 * cwrW := by
    rw [Fin.prod_univ_five,
      show w 0 = 2 from rfl, show w (0 + 1) = 0 from rfl,
      show w 1 = 0 from rfl, show w (1 + 1) = 3 from rfl,
      show w 2 = 3 from rfl, show w (2 + 1) = 1 from rfl,
      show w 3 = 1 from rfl, show w (3 + 1) = 4 from rfl,
      show w 4 = 4 from rfl, show w (4 + 1) = 2 from rfl,
      k7a1BlackMatrix_def, weightedAdjMatrix_k7a1BlackGraph]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hcnt : k7a1BlackGraph.cycleCount 5 = 1 := by
    let ev1 : MvPolynomial (Fin 2) ℤ →+* ℤ := MvPolynomial.eval fun _ ↦ 1
    have hmap : k7a1BlackMatrix.map ev1 = k7a1BlackGraph.adjMatrix ℤ := by
      rw [k7a1BlackMatrix_def, weightedAdjMatrix_k7a1BlackGraph]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [ev1, SimpleGraph.adjMatrix_apply, k7a1BlackAdj, cwrR_def, cwrW_def]
    have h10 : tenPhiFive (k7a1BlackGraph.adjMatrix ℤ) = 10 := by
      rw [← hmap, map_tenPhiFive, tenPhiFive_k7a1BlackMatrix]
      simp [ev1, cwrR_def, cwrW_def]
    have h := ten_mul_cycleWeightSum_five_eq_tenPhiFive k7a1BlackGraph (1 : Sym2 (Fin 5) → ℤ)
    simp only [cycleWeightSum_one, weightedAdjMatrix_one_eq_adjMatrix] at h
    rw [h10] at h
    omega
  exact ⟨hinj, hadj, hwgt, hcnt⟩

/-- On the $4$-vertex white graph `k7a1WhiteGraph`, `cycleWeightSum` at length `5` vanishes. -/
theorem cycleWeightSum_k7a1WhiteGraph_five :
    cycleWeightSum k7a1WhiteGraph k7a1WhiteWeight 5 = 0 :=
  cycleWeightSum_eq_zero_of_card_lt k7a1WhiteGraph k7a1WhiteWeight (by decide)

/-- On the $4$-vertex white matrix `k7a1WhiteMatrix`, `tenPhiFive` vanishes. -/
theorem tenPhiFive_k7a1WhiteMatrix :
    tenPhiFive k7a1WhiteMatrix = 0 := by
  rw [k7a1WhiteMatrix_def, ← ten_mul_cycleWeightSum_five_eq_tenPhiFive,
    cycleWeightSum_k7a1WhiteGraph_five, mul_zero]

/-- On the $4$-vertex white matrix `k7a1WhiteMatrix`, `phiFive` vanishes in $\mathbb{Q}[w, r]$. -/
theorem phiFive_k7a1WhiteMatrix :
    phiFive (k7a1WhiteMatrix.map polyIntToRat) = 0 := by
  rw [phiFive_def, map_tenPhiFive, tenPhiFive_k7a1WhiteMatrix, map_zero, smul_zero]

/-- Integral $4$-cycle operator on $K7a1$'s black graph:
$8 \Phi_4(\overline{A}_B) = 16 r^2 w^2$. -/
theorem eightPhiFour_k7a1BlackMatrix :
    eightPhiFour k7a1BlackMatrix = 16 * cwrR ^ 2 * cwrW ^ 2 := by
  have htr4 : (k7a1BlackMatrix ^ 4).trace =
      20 * cwrR ^ 4 + 48 * cwrR ^ 2 * cwrW ^ 2 + 18 * cwrW ^ 4 := by
    rw [show k7a1BlackMatrix ^ 4 = k7a1BlackMatrix ^ 2 * k7a1BlackMatrix ^ 2 by rw [← pow_add],
      k7a1BlackMatrix_sq]
    simp [Matrix.trace, Fin.sum_univ_five]
    ring
  have hSymm : k7a1BlackMatrixᵀ = k7a1BlackMatrix := by
    rw [k7a1BlackMatrix_def, transpose_weightedAdjMatrix]
  rw [eightPhiFour_eq_sum k7a1BlackMatrix hSymm, htr4]
  simp only [k7a1BlackMatrix_def, weightedAdjMatrix_k7a1BlackGraph, Fin.sum_univ_five, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Rational $4$-cycle operator on $K7a1$'s black graph:
$\Phi_4(\overline{A}_B) = 2 r^2 w^2$ in $\mathbb{Q}[w, r]$. -/
theorem phiFour_k7a1BlackMatrix :
    phiFour (k7a1BlackMatrix.map polyIntToRat) = polyIntToRat (2 * cwrR ^ 2 * cwrW ^ 2) := by
  refine phiFour_map_eq_of_eightPhiFour_eq ?_ polyIntToRat
  rw [eightPhiFour_k7a1BlackMatrix]
  ring

/-- Simple $4$-cycle weight sum $C_4(\overline{A}_B) = 2 r^2 w^2$ on $K7a1$'s black graph. -/
theorem cycleWeightSum_k7a1BlackGraph_four :
    cycleWeightSum k7a1BlackGraph k7a1BlackWeight 4 = 2 * cwrR ^ 2 * cwrW ^ 2 := by
  refine polyInt_eq_of_nat_mul_eq (n := 8) (by decide) ?_
  have h := eight_mul_cycleWeightSum_four_eq_eightPhiFour k7a1BlackGraph k7a1BlackWeight
  rw [← k7a1BlackMatrix_def, eightPhiFour_k7a1BlackMatrix] at h
  exact (by simpa using h : (8 : MvPolynomial (Fin 2) ℤ) * _ = _).trans (by push_cast; ring)

/-- Complete fourth component $(\Phi_4(\overline{A}_B), \Phi_4(\overline{A}_W)) =
(2 r^2 w^2, r^4 w^2)$ for the knot $K7a1$. -/
theorem k7a1_cwr4_pair :
    (phiFour (k7a1BlackMatrix.map polyIntToRat), phiFour (k7a1WhiteMatrix.map polyIntToRat)) =
      (polyIntToRat (2 * cwrR ^ 2 * cwrW ^ 2), polyIntToRat (cwrR ^ 4 * cwrW ^ 2)) := by
  rw [phiFour_k7a1BlackMatrix, phiFour_k7a1WhiteMatrix]

/-- Complete fifth component $(\Phi_5(\overline{A}_B), \Phi_5(\overline{A}_W)) =
(r^4 w, 0)$ for the knot $K7a1$. -/
theorem k7a1_cwr5_pair :
    (phiFive (k7a1BlackMatrix.map polyIntToRat), phiFive (k7a1WhiteMatrix.map polyIntToRat)) =
      (polyIntToRat (cwrR ^ 4 * cwrW), 0) := by
  rw [phiFive_k7a1BlackMatrix, phiFive_k7a1WhiteMatrix]

end K7a1BlackFive

/-! ### 4. Concrete Intended-Domain `AlternatingLink` Evaluations -/

section LinkBenchmarks

/-- Evaluation of `cwr trefoilLink 4 = (0, 0)` on the right-handed trefoil knot $K3a1$. -/
@[simp]
theorem cwr_trefoilLink_four : cwr trefoilLink 4 = (0, 0) := by
  simp only [trefoilLink_def, cwr_ofDiagram, OrientedPDCode.cwrPair_def,
    cbPoly_rightHandedTrefoilPDCode_of_three_lt (by decide : 3 < 4),
    cwPoly_rightHandedTrefoilPDCode_of_two_lt (by decide : 2 < 4)]

/-- Evaluation of `cwrRat trefoilLink 4 = (0, 0)` together with agreement with `phiFour` on the
presenting diagram `rightHandedTrefoilPDCode`. -/
theorem cwrRat_trefoilLink_four :
    cwrRat trefoilLink 4 = (0, 0) ∧
      (phiFour
          ((rightHandedTrefoilPDCode.blackWeightedAdjMatrix
            PDCode.isAlternating_rightHandedTrefoilPDCode).map polyIntToRat),
        phiFour
          ((rightHandedTrefoilPDCode.whiteWeightedAdjMatrix
            PDCode.isAlternating_rightHandedTrefoilPDCode).map polyIntToRat)) = (0, 0) := by
  have hcwr : cwrRat trefoilLink 4 = (0, 0) := by
    rw [cwrRat_def, cbLinkRat_def, cwLinkRat_def, ← cwr_fst, ← cwr_snd, cwr_trefoilLink_four,
      map_zero]
  refine ⟨hcwr, ?_⟩
  rw [← cwrRat_four_eq_phiFour_of_presents presents_rightHandedTrefoil
    PDCode.isAlternating_rightHandedTrefoilPDCode, hcwr]

/-- Evaluation of `cwr trefoilLink 5 = (0, 0)` on the right-handed trefoil knot $K3a1$. -/
@[simp]
theorem cwr_trefoilLink_five : cwr trefoilLink 5 = (0, 0) := by
  simp only [trefoilLink_def, cwr_ofDiagram, OrientedPDCode.cwrPair_def,
    cbPoly_rightHandedTrefoilPDCode_of_three_lt (by decide : 3 < 5),
    cwPoly_rightHandedTrefoilPDCode_of_two_lt (by decide : 2 < 5)]

/-- Evaluation of `cwrRat trefoilLink 5 = (0, 0)` together with agreement with `phiFive` on the
presenting diagram `rightHandedTrefoilPDCode`. -/
theorem cwrRat_trefoilLink_five :
    cwrRat trefoilLink 5 = (0, 0) ∧
      (phiFive
          ((rightHandedTrefoilPDCode.blackWeightedAdjMatrix
            PDCode.isAlternating_rightHandedTrefoilPDCode).map polyIntToRat),
        phiFive
          ((rightHandedTrefoilPDCode.whiteWeightedAdjMatrix
            PDCode.isAlternating_rightHandedTrefoilPDCode).map polyIntToRat)) = (0, 0) := by
  have hcwr : cwrRat trefoilLink 5 = (0, 0) := by
    rw [cwrRat_def, cbLinkRat_def, cwLinkRat_def, ← cwr_fst, ← cwr_snd, cwr_trefoilLink_five,
      map_zero]
  refine ⟨hcwr, ?_⟩
  rw [← cwrRat_five_eq_phiFive_of_presents presents_rightHandedTrefoil
    PDCode.isAlternating_rightHandedTrefoilPDCode, hcwr]

/-- Intended-domain non-vacuity and low-order vanishing check on the `2`-component Hopf link
`hopfAlternatingLink`: `crossingNumber = 2`, `writhe = 2`, both coordinates of
`cwr hopfAlternatingLink 2` are nonzero, and `cwrRat hopfAlternatingLink 5 = (0, 0)`. -/
theorem hopfAlternatingLink_cwr_two_nonvacuous :
    crossingNumber hopfAlternatingLink = 2 ∧
      writhe hopfAlternatingLink = 2 ∧
      cbLink hopfAlternatingLink 2 ≠ 0 ∧
      cwLink hopfAlternatingLink 2 ≠ 0 ∧
      cwr hopfAlternatingLink 2 ≠ (0, 0) ∧
      cwrRat hopfAlternatingLink 5 = (0, 0) := by
  have hcr : crossingNumber hopfAlternatingLink = 2 := by
    rw [hopfAlternatingLink_def, crossingNumber_ofDiagram]
  have hwr : writhe hopfAlternatingLink = 2 := by
    rw [hopfAlternatingLink_def, writhe_ofDiagram, OrientedPDCode.writhe_hopfLinkPDCode]
  have hcb : cbLink hopfAlternatingLink 2 ≠ 0 := by
    intro h0
    have hev := eval_pderiv_add_cbLink_two hopfAlternatingLink
    rw [h0, hcr] at hev
    simp at hev
  have hcw : cwLink hopfAlternatingLink 2 ≠ 0 := by
    intro h0
    have hev := eval_pderiv_add_cwLink_two hopfAlternatingLink
    rw [h0, hcr] at hev
    simp at hev
  have hcwr2 : cwr hopfAlternatingLink 2 ≠ (0, 0) := by
    rw [cwr_def]
    intro h
    exact hcb (congrArg Prod.fst h)
  have hcwr5 : cwrRat hopfAlternatingLink 5 = (0, 0) := by
    have hz : cwr hopfAlternatingLink 5 = (0, 0) :=
      cwr_eq_zero_of_crossingNumber_add_two_lt hopfAlternatingLink (by rw [hcr]; decide)
    rw [cwrRat_def, cbLinkRat_def, cwLinkRat_def, ← cwr_fst, ← cwr_snd, hz, map_zero]
  exact ⟨hcr, hwr, hcb, hcw, hcwr2, hcwr5⟩

/-- Intended-domain non-vacuity and amphicheirality check on the `4`-crossing figure-eight knot
`figureEightAlternatingLink`: `crossingNumber = 4`, `writhe = 0`, amphicheiral symmetry
`mirrorLink figureEightAlternatingLink = figureEightAlternatingLink`, and nonvanishing
`cwr figureEightAlternatingLink 2 ≠ (0, 0)`. -/
theorem figureEightAlternatingLink_cwr_nonvacuous :
    crossingNumber figureEightAlternatingLink = 4 ∧
      writhe figureEightAlternatingLink = 0 ∧
      mirrorLink figureEightAlternatingLink = figureEightAlternatingLink ∧
      cbLink figureEightAlternatingLink 2 ≠ 0 ∧
      cwLink figureEightAlternatingLink 2 ≠ 0 ∧
      cwr figureEightAlternatingLink 2 ≠ (0, 0) := by
  have hcr : crossingNumber figureEightAlternatingLink = 4 := by
    rw [figureEightAlternatingLink_def, crossingNumber_ofDiagram]
  have hwr : writhe figureEightAlternatingLink = 0 := by
    rw [figureEightAlternatingLink_def, writhe_ofDiagram,
      OrientedPDCode.writhe_figureEightPDCode]
  have hmir : mirrorLink figureEightAlternatingLink = figureEightAlternatingLink := by
    rw [figureEightAlternatingLink_def, mirrorLink_ofDiagram, AlternatingLink.ofDiagram_eq_iff]
    exact OrientedPDCode.reidemeisterEquiv_figureEightPDCode_mirror.symm
  have hcb : cbLink figureEightAlternatingLink 2 ≠ 0 := by
    intro h0
    have hev := eval_pderiv_add_cbLink_two figureEightAlternatingLink
    rw [h0, hcr] at hev
    simp at hev
  have hcw : cwLink figureEightAlternatingLink 2 ≠ 0 := by
    intro h0
    have hev := eval_pderiv_add_cwLink_two figureEightAlternatingLink
    rw [h0, hcr] at hev
    simp at hev
  have hcwr2 : cwr figureEightAlternatingLink 2 ≠ (0, 0) := by
    rw [cwr_def]
    intro h
    exact hcb (congrArg Prod.fst h)
  exact ⟨hcr, hwr, hmir, hcb, hcw, hcwr2⟩

end LinkBenchmarks

end Papers.arxiv_2608_06372
