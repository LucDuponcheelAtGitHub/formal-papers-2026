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

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2608_06372.CycleExtraction
public import Papers.arxiv_2608_06372.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Explicit Matrix Formulas for $CWR_3$, $CWR_4$, and $CWR_5$

This module formalizes Section 6 of Michał Jabłonowski, *Squarefree Matrix Formulas for the CWR
Invariant of Alternating Knots and Links* (`arXiv:2608.06372`,
`p19_grmat_17d.tex`, lines 1287–1618):

1. **Squarefree closed $3$-walks and $CWR_3$ recovery**: proves that on any zero-diagonal matrix
   `M`, every closed $3$-walk with nonzero weight is injective and has a squarefree vertex
   monomial, so $\mathrm{SF}(\mathrm{tr}((X M)^3)) = \mathrm{tr}((X M)^3)$ and
   $\mathrm{sq}(\mathrm{tr}((X M)^3)) = \mathrm{tr}(M^3)$, recovering the trace formula for
   $CWR_3(L)$ from squarefree simple-cycle extraction.
2. **Hadamard powers and low-order matrix operators**: defines `hadamardSq` ($M^{\circ 2}$),
   `hadamardCube` ($M^{\circ 3}$), `onesVec` ($\mathbf{1}$), `vecSqSum` ($\|y\|_2^2 = y^{\mathsf{T}}
   y$), `sqDegreeDiag` ($\Delta(M) = \mathrm{diag}(M^{\circ 2} \mathbf{1})$), the integral
   cleared-denominator operators `eightPhiFour` ($8 \Phi_4(M)$) and `tenPhiFive` ($10 \Phi_5(M)$),
   and the rational $\mathbb{Q}$-algebra operators `phiFour` ($\Phi_4(M)$) and `phiFive`
   ($\Phi_5(M)$), together with their entrywise expansions and ring-homomorphism transport laws.
3. **Explicit formulas for $C_4(M)$ and $CWR_4(L)$**: proves by closed-walk inclusion–exclusion on
   repeated vertices ($D_4 = 2 S - F$) that injective closed $4$-walks sum to `eightPhiFour M`,
   deduces $8 C_4(M) = 8 \Phi_4(M)$ over any commutative ring and $C_4(M) = \Phi_4(M)$ over any
   $\mathbb{Q}$-algebra, establishes the closed $4$-walk decomposition and unweighted Harary–Manvel
   $4$-cycle count, and proves both integral and rational formulas for $CWR_4(L)$ on
   `AlternatingLink`.
4. **Explicit formulas for $C_5(M)$ and $CWR_5(L)$**: proves by distance-$2$ cyclic independent-set
   inclusion–exclusion ($D_5 = 5 [\mathrm{tr}(\Delta(M) M^3) - \mathrm{tr}(M^{\circ 3} M^2)]$) that
   injective closed $5$-walks sum to `tenPhiFive M`, deduces $10 C_5(M) = 10 \Phi_5(M)$ and
   $C_5(M) = \Phi_5(M)$, establishes the unweighted Harary–Manvel $5$-cycle count, and proves both
   integral and rational formulas for $CWR_5(L)$ on `AlternatingLink`.

Well-definedness of link-level $CWR_k(L)$ invokes the published Reidemeister invariance megatheorem
`PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_eq_of_reidemeisterEquiv`; all matrix, graph, and
diagram identities are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_06372.injective_of_three_walk_weight_ne_zero`,
  `Papers.arxiv_2608_06372.squarefreePart_trace_vertexVarMatrix_mul_cube_eq`,
  `Papers.arxiv_2608_06372.squarefreeExtract_trace_vertexVarMatrix_mul_cube`,
  `Papers.arxiv_2608_06372.sixth_smul_squarefreeExtract_trace_vertexVarMatrix_mul_cube`,
  `Papers.arxiv_2608_06372.cwrRat_three_eq_sixth_trace_via_squarefreeExtract`.
* `Papers.arxiv_2608_06372.hadamardSq`, `Papers.arxiv_2608_06372.hadamardCube`,
  `Papers.arxiv_2608_06372.onesVec`, `Papers.arxiv_2608_06372.vecSqSum`,
  `Papers.arxiv_2608_06372.sqDegreeDiag`, `Papers.arxiv_2608_06372.eightPhiFour`,
  `Papers.arxiv_2608_06372.tenPhiFive`, `Papers.arxiv_2608_06372.phiFour`,
  `Papers.arxiv_2608_06372.phiFive`.
* `Papers.arxiv_2608_06372.eightPhiFour_eq_sum`, `Papers.arxiv_2608_06372.phiFour_eq_sum`,
  `Papers.arxiv_2608_06372.eight_mul_cycleWeightSum_four_eq_eightPhiFour`,
  `Papers.arxiv_2608_06372.cycleWeightSum_four_eq_phiFour`,
  `Papers.arxiv_2608_06372.trace_weightedAdjMatrix_pow_four_eq_sum`,
  `Papers.arxiv_2608_06372.eight_mul_cycleCount_four_eq_trace_sub_degree`,
  `Papers.arxiv_2608_06372.eight_mul_cwr_four_eq_eightPhiFour_of_presents`,
  `Papers.arxiv_2608_06372.cwrRat_four_eq_phiFour_of_presents`.
* `Papers.arxiv_2608_06372.tenPhiFive_eq_sum`, `Papers.arxiv_2608_06372.phiFive_eq_sum`,
  `Papers.arxiv_2608_06372.ten_mul_cycleWeightSum_five_eq_tenPhiFive`,
  `Papers.arxiv_2608_06372.cycleWeightSum_five_eq_phiFive`,
  `Papers.arxiv_2608_06372.ten_mul_cycleCount_five_eq`,
  `Papers.arxiv_2608_06372.ten_mul_cwr_five_eq_tenPhiFive_of_presents`,
  `Papers.arxiv_2608_06372.cwrRat_five_eq_phiFive_of_presents`.

## Source correspondence

Corresponds to `p19_grmat_17d.tex` (`arXiv:2608.06372`),
Section 6 (`\label{sec:low-order}`, lines 1287–1618):
* Proposition 6.1 (`\label{prop:k3}`, lines 1295–1311):
  `injective_of_three_walk_weight_ne_zero`,
  `isSquarefreeMonomial_three_walk_of_weight_ne_zero`,
  `squarefreePart_trace_vertexVarMatrix_mul_cube_eq`,
  `squarefreeExtract_trace_vertexVarMatrix_mul_cube`,
  `sixth_smul_squarefreeExtract_trace_vertexVarMatrix_mul_cube`,
  `six_mul_cwr_three_eq_trace_via_squarefreeExtract`,
  `cwrRat_three_eq_sixth_trace_via_squarefreeExtract`.
* Low-order matrix operators (lines 1316–1338, 1473–1488):
  `hadamardSq`, `hadamardCube`, `onesVec`, `vecSqSum`, `sqDegreeDiag`, `eightPhiFour`,
  `tenPhiFive`, `phiFour`, `phiFive`.
* Theorem 6.2 (`\label{thm:cwr4}`, lines 1340–1411):
  `eightPhiFour_eq_sum`, `phiFour_eq_sum`, `sum_injective_four_walks_eq_eightPhiFour`,
  `sum_noninjective_four_walks_eq`, `eight_mul_cycleWeightSum_four_eq_eightPhiFour`,
  `cycleWeightSum_four_eq_phiFour`, `eight_mul_cwr_four_eq_eightPhiFour_of_presents`,
  `cwrRat_four_eq_phiFour_of_presents`.
* Remark 6.3 (`\label{rem:cwr4-walks}`, lines 1413–1427):
  `trace_weightedAdjMatrix_pow_four_eq_sum`, `trace_weightedAdjMatrix_pow_four_eq`,
  `eight_mul_cycleCount_four_eq_eightPhiFour`, `eight_mul_cycleCount_four_eq_trace_sub_degree`,
  `cycleCount_four_eq_eighth_trace_sub_degree`.
* Theorem 6.5 (`\label{thm:cwr5}`, lines 1489–1607):
  `tenPhiFive_eq_sum`, `phiFive_eq_sum`, `sum_injective_five_walks_eq_tenPhiFive`,
  `sum_noninjective_five_walks_eq`, `ten_mul_cycleWeightSum_five_eq_tenPhiFive`,
  `cycleWeightSum_five_eq_phiFive`, `ten_mul_cwr_five_eq_tenPhiFive_of_presents`,
  `cwrRat_five_eq_phiFive_of_presents`.
* Remark 6.6 (`\label{rem:cwr5-unweighted}`, lines 1609–1618):
  `sqDegreeDiag_adjMatrix`, `hadamardCube_adjMatrix`, `ten_mul_cycleCount_five_eq`,
  `cycleCount_five_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_06372

open scoped Matrix
open SimpleGraph TauCeti KnotTheory

/-! ### 1. Closed-Walk Trace Expansion and Squarefree Closed $3$-Walks -/

section WalkTraceAndK3

private lemma prod_X_walk_eq_monomial {V R : Type*} [CommSemiring R] {k : ℕ} (w : Fin k → V) :
    (∏ j : Fin k, (MvPolynomial.X (w j) : MvPolynomial V R)) =
      MvPolynomial.monomial (∑ j : Fin k, Finsupp.single (w j) 1) 1 := by
  have hind : ∀ s : Finset (Fin k),
      (∏ j ∈ s, (MvPolynomial.X (w j) : MvPolynomial V R)) =
        MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (w j) 1) 1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  exact hind Finset.univ

private lemma isSquarefreeMonomial_walk_iff_injective {V : Type*} {k : ℕ}
    (w : Fin k → V) :
    IsSquarefreeMonomial (∑ j : Fin k, Finsupp.single (w j) 1) ↔ Function.Injective w := by
  classical
  let d : V →₀ ℕ := ∑ j : Fin k, Finsupp.single (w j) 1
  have hd_apply : ∀ v : V, d v = (Finset.univ.filter fun j : Fin k ↦ w j = v).card := fun v ↦ by
    simp [d, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, Finset.sum_boole]
  change IsSquarefreeMonomial d ↔ Function.Injective w
  rw [isSquarefreeMonomial_iff]
  constructor
  · intro hd j₁ j₂ heq
    by_contra hne
    have hsub :
        ({j₁, j₂} : Finset (Fin k)) ⊆ Finset.univ.filter fun j : Fin k ↦ w j = w j₁ := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
    have h2 : 2 ≤ d (w j₁) := by
      rw [hd_apply, ← Finset.card_pair hne]
      exact Finset.card_le_card hsub
    have h1 : d (w j₁) ≤ 1 := hd (w j₁)
    omega
  · intro hinj v
    rw [hd_apply]
    exact Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦
      hinj ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm)

/-- Closed-walk expansion of `(M ^ k).trace` for `k ≥ 1` (`[NeZero k]`) over cyclic vertex maps
`w : Fin k → V`. -/
theorem trace_pow_eq_sum_walks {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (M : Matrix V V R) {k : ℕ} [NeZero k] :
    (M ^ k).trace = ∑ w : Fin k → V, ∏ j : Fin k, M (w j) (w (j + 1)) := by
  rw [Matrix.trace_pow_eq_sum_prod M (NeZero.ne k)]
  simp only [finRotate_apply]

/-- Squarefree extraction of $\mathrm{tr}((X M)^k)$ (`k ≥ 1`) equals the sum of closed-walk
weights over all injective maps `w : Fin k → V`. -/
theorem squarefreeExtract_trace_vertexVarMatrix_mul_pow_eq_sum_injective {V R : Type*} [Fintype V]
    [DecidableEq V] [CommSemiring R] (M : Matrix V V R) {k : ℕ} [NeZero k] :
    squarefreeExtract (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ k).trace) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin k → V ↦ Function.Injective w),
        ∏ j : Fin k, M (w j) (w (j + 1)) := by
  classical
  rw [trace_vertexVarMatrix_mul_pow M, squarefreeExtract_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [prod_X_walk_eq_monomial w, mul_comm, MvPolynomial.C_mul_monomial, mul_one,
    squarefreeExtract_monomial]
  simp only [isSquarefreeMonomial_walk_iff_injective w]

private theorem walk_prod_eq_zero_of_adj_eq {V R : Type*} [CommSemiring R] {k : ℕ}
    (M : Matrix V V R) (hdiag : ∀ i, M i i = 0) {w : Fin (k + 1) → V} {j : Fin (k + 1)}
    (hwj : w j = w (j + 1)) :
    (∏ i : Fin (k + 1), M (w i) (w (i + 1))) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ j) (by rw [← hwj, hdiag])

/-- For any zero-diagonal matrix `M`, every closed `3`-walk `w : Fin 3 → V` with nonzero weight is
injective. -/
theorem injective_of_three_walk_weight_ne_zero {V R : Type*} [CommSemiring R] {M : Matrix V V R}
    (hdiag : ∀ i, M i i = 0) {w : Fin 3 → V}
    (hw : ∏ j : Fin 3, M (w j) (w (j + 1)) ≠ 0) :
    Function.Injective w := by
  by_contra hinj
  have hnot : ∃ j : Fin 3, w j = w (j + 1) := by
    by_contra h
    push Not at h
    refine hinj fun a b hab ↦ ?_
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd hab (h _)
      | exact absurd hab.symm (h _)
  obtain ⟨j, hj⟩ := hnot
  exact hw (walk_prod_eq_zero_of_adj_eq M hdiag hj)

/-- For any zero-diagonal matrix `M`, every closed `3`-walk `w : Fin 3 → V` with nonzero weight has
a squarefree vertex-monomial exponent vector. -/
theorem isSquarefreeMonomial_three_walk_of_weight_ne_zero {V R : Type*}
    [CommSemiring R] {M : Matrix V V R} (hdiag : ∀ i, M i i = 0) {w : Fin 3 → V}
    (hw : ∏ j : Fin 3, M (w j) (w (j + 1)) ≠ 0) :
    IsSquarefreeMonomial (∑ j : Fin 3, Finsupp.single (w j) 1) :=
  (isSquarefreeMonomial_walk_iff_injective w).mpr
    (injective_of_three_walk_weight_ne_zero hdiag hw)

/-- On any zero-diagonal matrix `M`, `squarefreePart` fixes every closed `3`-walk summand of
$\mathrm{tr}((X M)^3)$. -/
theorem squarefreePart_three_walk_monomial_eq {V R : Type*} [CommSemiring R]
    {M : Matrix V V R} (hdiag : ∀ i, M i i = 0) (w : Fin 3 → V) :
    squarefreePart
        ((∏ j : Fin 3, MvPolynomial.X (w j)) *
          MvPolynomial.C (∏ j : Fin 3, M (w j) (w (j + 1)))) =
      (∏ j : Fin 3, MvPolynomial.X (w j)) *
        MvPolynomial.C (∏ j : Fin 3, M (w j) (w (j + 1))) := by
  rw [prod_X_walk_eq_monomial w, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
  by_cases hw : (∏ j : Fin 3, M (w j) (w (j + 1))) = 0
  · rw [hw, MvPolynomial.monomial_zero, squarefreePart_zero]
  · have hsf : IsSquarefreeMonomial (∑ j : Fin 3, Finsupp.single (w j) 1) :=
      isSquarefreeMonomial_three_walk_of_weight_ne_zero hdiag hw
    rw [squarefreePart_monomial, ite_eq_left_iff.mpr fun h ↦ absurd hsf h]

/-- For any zero-diagonal matrix `M`, all nonzero closed `3`-walks are already squarefree, so
$\mathrm{SF}(\mathrm{tr}((X M)^3)) = \mathrm{tr}((X M)^3)$. -/
theorem squarefreePart_trace_vertexVarMatrix_mul_cube_eq {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] {M : Matrix V V R} (hdiag : ∀ i, M i i = 0) :
    squarefreePart (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ 3).trace) =
      ((vertexVarMatrix V R * M.map MvPolynomial.C) ^ 3).trace := by
  rw [trace_vertexVarMatrix_mul_pow M (k := 3), squarefreePart_sum]
  exact Finset.sum_congr rfl fun w _ ↦ squarefreePart_three_walk_monomial_eq hdiag w

/-- For any zero-diagonal matrix `M`, squarefree extraction on $\mathrm{tr}((X M)^3)$ acts by
evaluating $x_i = 1$, giving $\mathrm{sq}(\mathrm{tr}((X M)^3)) = \mathrm{tr}(M^3)$. -/
theorem squarefreeExtract_trace_vertexVarMatrix_mul_cube {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] {M : Matrix V V R} (hdiag : ∀ i, M i i = 0) :
    squarefreeExtract (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ 3).trace) =
      (M ^ 3).trace := by
  rw [squarefreeExtract_def, squarefreePart_trace_vertexVarMatrix_mul_cube_eq hdiag,
    eval_one_trace_vertexVarMatrix_mul_pow]

/-- For any zero-diagonal matrix `M`, the sum of weights of injective closed `3`-walks equals
`(M ^ 3).trace`. -/
theorem sum_injective_three_walks_eq_trace_cube {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (M : Matrix V V R) (hdiag : ∀ i, M i i = 0) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin 3 → V ↦ Function.Injective w),
        ∏ j : Fin 3, M (w j) (w (j + 1)) =
      (M ^ 3).trace := by
  rw [← squarefreeExtract_trace_vertexVarMatrix_mul_pow_eq_sum_injective M (k := 3),
    squarefreeExtract_trace_vertexVarMatrix_mul_cube hdiag]

/-- Over any $\mathbb{Q}$-algebra, $\frac{1}{6} \, \mathrm{sq}(\mathrm{tr}((X M)^3)) =
\frac{1}{6} \, \mathrm{tr}(M^3)$ for any zero-diagonal matrix `M`. -/
theorem sixth_smul_squarefreeExtract_trace_vertexVarMatrix_mul_cube {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [Algebra ℚ R] {M : Matrix V V R} (hdiag : ∀ i, M i i = 0) :
    (1 / 6 : ℚ) • squarefreeExtract (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ 3).trace) =
      (1 / 6 : ℚ) • (M ^ 3).trace := by
  rw [squarefreeExtract_trace_vertexVarMatrix_mul_cube hdiag]

/-- Integral recovery of the $CWR_3(L)$ trace formula from squarefree simple-cycle extraction at
$k = 3$ on any presenting diagram `D` of `L`. -/
theorem six_mul_cwr_three_eq_trace_via_squarefreeExtract {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L)
    (hAlt : D.toPDCode.IsAlternating) :
    (6 * cbLink L 3, 6 * cwLink L 3) =
        (squarefreeExtract
            (((vertexVarMatrix (D.toPDCode.BlackFace hAlt) (MvPolynomial (Fin 2) ℤ) *
              (D.blackWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ 3).trace),
          squarefreeExtract
            (((vertexVarMatrix (D.toPDCode.WhiteFace hAlt) (MvPolynomial (Fin 2) ℤ) *
              (D.whiteWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ 3).trace)) ∧
      (6 * cbLink L 3, 6 * cwLink L 3) =
        ((D.blackWeightedAdjMatrix hAlt ^ 3).trace,
          (D.whiteWeightedAdjMatrix hAlt ^ 3).trace) := by
  have hb := two_mul_cbPoly_eq_squarefreeExtract_trace D hAlt (by decide : 3 ≤ 3)
  have hw := two_mul_cwPoly_eq_squarefreeExtract_trace D hAlt (by decide : 3 ≤ 3)
  norm_num at hb hw
  rw [← cbLink_eq_cbPoly_of_presents hDL hAlt 3] at hb
  rw [← cwLink_eq_cwPoly_of_presents hDL hAlt 3] at hw
  refine ⟨Prod.ext hb hw, ?_⟩
  rw [hb, hw,
    squarefreeExtract_trace_vertexVarMatrix_mul_cube (D.blackWeightedAdjMatrix_diag hAlt),
    squarefreeExtract_trace_vertexVarMatrix_mul_cube (D.whiteWeightedAdjMatrix_diag hAlt)]

/-- Rational recovery of the $CWR_3(L)$ trace formula from squarefree simple-cycle extraction at
$k = 3$ in $\mathbb{Q}[w, r]$ on any presenting diagram `D` of `L`. -/
theorem cwrRat_three_eq_sixth_trace_via_squarefreeExtract {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L)
    (hAlt : D.toPDCode.IsAlternating) :
    cwrRat L 3 =
        ((1 / 6 : ℚ) • squarefreeExtract
            (((vertexVarMatrix (D.toPDCode.BlackFace hAlt) (MvPolynomial (Fin 2) ℚ) *
              ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat).map MvPolynomial.C) ^ 3).trace),
          (1 / 6 : ℚ) • squarefreeExtract
            (((vertexVarMatrix (D.toPDCode.WhiteFace hAlt) (MvPolynomial (Fin 2) ℚ) *
              ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat).map MvPolynomial.C) ^ 3).trace)) ∧
      cwrRat L 3 =
        ((1 / 6 : ℚ) • (((D.blackWeightedAdjMatrix hAlt).map polyIntToRat ^ 3).trace),
          (1 / 6 : ℚ) • (((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat ^ 3).trace)) := by
  have hdiagB : ∀ u, (D.blackWeightedAdjMatrix hAlt).map polyIntToRat u u = 0 := fun u ↦ by
    simp
  have hdiagW : ∀ u, (D.whiteWeightedAdjMatrix hAlt).map polyIntToRat u u = 0 := fun u ↦ by
    simp
  have hmapB : (D.blackWeightedAdjMatrix hAlt).map polyIntToRat =
      weightedAdjMatrix (D.toPDCode.blackTaitGraph hAlt)
        (polyIntToRat ∘ D.blackEdgeWeight hAlt) := by
    rw [blackWeightedAdjMatrix_eq_weightedAdjMatrix]
    exact weightedAdjMatrix_map _ _ polyIntToRat (map_zero _)
  have hmapW : (D.whiteWeightedAdjMatrix hAlt).map polyIntToRat =
      weightedAdjMatrix (D.toPDCode.whiteTaitGraph hAlt)
        (polyIntToRat ∘ D.whiteEdgeWeight hAlt) := by
    rw [whiteWeightedAdjMatrix_eq_weightedAdjMatrix]
    exact weightedAdjMatrix_map _ _ polyIntToRat (map_zero _)
  have hb : cbLinkRat L 3 =
      (1 / 6 : ℚ) • squarefreeExtract
        (((vertexVarMatrix (D.toPDCode.BlackFace hAlt) (MvPolynomial (Fin 2) ℚ) *
          ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat).map MvPolynomial.C) ^ 3).trace) := by
    rw [cbLinkRat_eq_of_presents hDL hAlt 3, cbPoly_eq_cycleWeightSum_of_two_lt D hAlt (by decide),
      map_cycleWeightSum, hmapB,
      cycleWeightSum_eq_div_two_mul_squarefreeExtract _ _ (by decide : 3 ≤ 3)]
    norm_num
  have hw : cwLinkRat L 3 =
      (1 / 6 : ℚ) • squarefreeExtract
        (((vertexVarMatrix (D.toPDCode.WhiteFace hAlt) (MvPolynomial (Fin 2) ℚ) *
          ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat).map MvPolynomial.C) ^ 3).trace) := by
    rw [cwLinkRat_eq_of_presents hDL hAlt 3, cwPoly_eq_cycleWeightSum_of_two_lt D hAlt (by decide),
      map_cycleWeightSum, hmapW,
      cycleWeightSum_eq_div_two_mul_squarefreeExtract _ _ (by decide : 3 ≤ 3)]
    norm_num
  refine ⟨by rw [cwrRat_def, hb, hw], ?_⟩
  rw [cwrRat_def, hb, hw,
    sixth_smul_squarefreeExtract_trace_vertexVarMatrix_mul_cube hdiagB,
    sixth_smul_squarefreeExtract_trace_vertexVarMatrix_mul_cube hdiagW]

end WalkTraceAndK3

/-! ### 2. Hadamard Powers and Low-Order Matrix Operators ($\Phi_4$ and $\Phi_5$) -/

section HadamardOperators

/-- Entrywise Hadamard square $M^{\circ 2} = M \odot M$ of a square matrix `M`. -/
def hadamardSq {V R : Type*} [Mul R] (M : Matrix V V R) : Matrix V V R :=
  M ⊙ M

/-- Definitional unfolding of `hadamardSq`. -/
theorem hadamardSq_def {V R : Type*} [Mul R] (M : Matrix V V R) :
    hadamardSq M = M ⊙ M := by
  rfl

/-- Entrywise evaluation of `hadamardSq`. -/
@[simp, grind =]
theorem hadamardSq_apply {V R : Type*} [Mul R] (M : Matrix V V R) (i j : V) :
    hadamardSq M i j = M i j * M i j := by
  rfl

/-- Power-`2` form of `hadamardSq_apply`. -/
theorem hadamardSq_apply_eq_sq {V R : Type*} [Monoid R] (M : Matrix V V R) (i j : V) :
    hadamardSq M i j = M i j ^ 2 :=
  (sq (M i j)).symm

/-- Entrywise Hadamard cube $M^{\circ 3} = M \odot M \odot M$ of a square matrix `M`. -/
def hadamardCube {V R : Type*} [Mul R] (M : Matrix V V R) : Matrix V V R :=
  M ⊙ M ⊙ M

/-- Definitional unfolding of `hadamardCube`. -/
theorem hadamardCube_def {V R : Type*} [Mul R] (M : Matrix V V R) :
    hadamardCube M = M ⊙ M ⊙ M := by
  rfl

/-- Entrywise evaluation of `hadamardCube`. -/
@[simp, grind =]
theorem hadamardCube_apply {V R : Type*} [Mul R] (M : Matrix V V R) (i j : V) :
    hadamardCube M i j = M i j * M i j * M i j := by
  rfl

/-- Power-`3` form of `hadamardCube_apply`. -/
theorem hadamardCube_apply_eq_pow_three {V R : Type*} [Monoid R] (M : Matrix V V R) (i j : V) :
    hadamardCube M i j = M i j ^ 3 := by
  simp [pow_succ]

/-- All-ones vector $\mathbf{1} : V \to R$. -/
def onesVec (V R : Type*) [One R] : V → R :=
  fun _ ↦ 1

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (V R : Type*) [One R] :
    onesVec V R = fun _ ↦ 1 := by
  rfl

/-- Coordinatewise evaluation of `onesVec`. -/
@[simp, grind =]
theorem onesVec_apply {V R : Type*} [One R] (i : V) :
    onesVec V R i = 1 := by
  rfl

/-- Algebraic quadratic form $\|y\|_2^2 := y^{\mathsf{T}} y = \sum_i y_i^2$ on vectors
`y : V → R`. -/
def vecSqSum {V R : Type*} [Fintype V] [CommSemiring R] (y : V → R) : R :=
  y ⬝ᵥ y

/-- Definitional unfolding of `vecSqSum`. -/
theorem vecSqSum_def {V R : Type*} [Fintype V] [CommSemiring R] (y : V → R) :
    vecSqSum y = y ⬝ᵥ y := by
  rfl

/-- Coordinate sum formula for `vecSqSum`. -/
@[simp, grind =]
theorem vecSqSum_apply {V R : Type*} [Fintype V] [CommSemiring R] (y : V → R) :
    vecSqSum y = ∑ i : V, y i ^ 2 := by
  simp [vecSqSum_def, dotProduct, sq]

/-- Weighted square-degree diagonal matrix $\Delta(M) = \mathrm{diag}(M^{\circ 2} \mathbf{1})$,
with diagonal entries $\Delta(M)_{i i} = \sum_k m_{i k}^2$. -/
def sqDegreeDiag {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R] (M : Matrix V V R) :
    Matrix V V R :=
  Matrix.diagonal (hadamardSq M *ᵥ onesVec V R)

/-- Definitional unfolding of `sqDegreeDiag`. -/
theorem sqDegreeDiag_def {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R]
    (M : Matrix V V R) :
    sqDegreeDiag M = Matrix.diagonal (hadamardSq M *ᵥ onesVec V R) := by
  rfl

/-- Entrywise evaluation of `sqDegreeDiag`. -/
@[simp, grind =]
theorem sqDegreeDiag_apply {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R]
    (M : Matrix V V R) (i j : V) :
    sqDegreeDiag M i j = if i = j then ∑ k : V, M i k ^ 2 else 0 := by
  simp [sqDegreeDiag_def, Matrix.diagonal_apply, Matrix.mulVec, dotProduct, sq]

/-- Diagonal entry of `sqDegreeDiag`. -/
theorem sqDegreeDiag_apply_self {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R]
    (M : Matrix V V R) (i : V) :
    sqDegreeDiag M i i = ∑ k : V, M i k ^ 2 := by
  simp

/-- Integral cleared-denominator $4$-cycle operator
$8 \Phi_4(M) = \mathrm{tr}(M^4) - 2 \|M^{\circ 2} \mathbf{1}\|_2^2 + \mathrm{tr}((M^{\circ 2})^2)$.
-/
def eightPhiFour {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] (M : Matrix V V R) : R :=
  (M ^ 4).trace - 2 * vecSqSum (hadamardSq M *ᵥ onesVec V R) + (hadamardSq M ^ 2).trace

/-- Definitional unfolding of `eightPhiFour`. -/
theorem eightPhiFour_def {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) :
    eightPhiFour M =
      (M ^ 4).trace - 2 * vecSqSum (hadamardSq M *ᵥ onesVec V R) + (hadamardSq M ^ 2).trace := by
  rfl

/-- Entrywise expansion of `eightPhiFour M` for a symmetric matrix `Mᵀ = M`. -/
theorem eightPhiFour_eq_sum {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (hSymm : Mᵀ = M) :
    eightPhiFour M =
      (M ^ 4).trace - 2 * ∑ i : V, (∑ j : V, M i j ^ 2) ^ 2 + ∑ i : V, ∑ j : V, M i j ^ 4 := by
  have hM (i j : V) : M j i = M i j := congrFun (congrFun hSymm i) j
  have hvec : vecSqSum (hadamardSq M *ᵥ onesVec V R) = ∑ i : V, (∑ j : V, M i j ^ 2) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, sq]
  have hhad : (hadamardSq M ^ 2).trace = ∑ i : V, ∑ j : V, M i j ^ 4 := by
    simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply, hadamardSq_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM i j]
    ring
  rw [eightPhiFour_def, hvec, hhad]

/-- Compatibility of `eightPhiFour` with ring homomorphisms. -/
theorem map_eightPhiFour {V R S : Type*} [Fintype V] [DecidableEq V] [CommRing R] [CommRing S]
    (M : Matrix V V R) (f : R →+* S) :
    eightPhiFour (M.map f) = f (eightPhiFour M) := by
  have h1 : hadamardSq (M.map f) = (hadamardSq M).map f := by
    ext i j
    simp
  have h2 : hadamardSq (M.map f) *ᵥ onesVec V S =
      fun i ↦ f ((hadamardSq M *ᵥ onesVec V R) i) := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  simp only [eightPhiFour_def, map_add, map_sub, map_mul, map_ofNat, ← Matrix.map_pow,
    ← AddMonoidHom.map_trace]
  rw [h2, h1]
  simp [← Matrix.map_pow, ← AddMonoidHom.map_trace]

/-- Integral cleared-denominator $5$-cycle operator
$10 \Phi_5(M) = \mathrm{tr}(M^5) - 5 \, \mathrm{tr}(\Delta(M) M^3) +
5 \, \mathrm{tr}(M^{\circ 3} M^2)$. -/
def tenPhiFive {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] (M : Matrix V V R) : R :=
  (M ^ 5).trace - 5 * (sqDegreeDiag M * M ^ 3).trace + 5 * (hadamardCube M * M ^ 2).trace

/-- Definitional unfolding of `tenPhiFive`. -/
theorem tenPhiFive_def {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) :
    tenPhiFive M =
      (M ^ 5).trace - 5 * (sqDegreeDiag M * M ^ 3).trace +
        5 * (hadamardCube M * M ^ 2).trace := by
  rfl

/-- Triple-index expansion $\mathrm{tr}(M^{\circ 3} M^2) = \sum_{i, j, k} m_{i j}^3 m_{j k}
m_{k i}$. -/
theorem trace_hadamardCube_mul_sq_eq_sum_triple {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (M : Matrix V V R) :
    (hadamardCube M * M ^ 2).trace =
      ∑ i : V, ∑ j : V, ∑ k : V, M i j ^ 3 * M j k * M k i := by
  simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply, hadamardCube_apply_eq_pow_three]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Entrywise expansion of `tenPhiFive M` for a symmetric matrix `Mᵀ = M`. -/
theorem tenPhiFive_eq_sum {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (hSymm : Mᵀ = M) :
    tenPhiFive M =
      (M ^ 5).trace - 5 * ∑ i : V, (∑ j : V, M i j ^ 2) * (M ^ 3) i i +
        5 * ∑ i : V, ∑ j : V, M i j ^ 3 * (M ^ 2) i j := by
  have hM2 : (M ^ 2)ᵀ = M ^ 2 := by rw [Matrix.transpose_pow, hSymm]
  have hM2ij (i j : V) : (M ^ 2) j i = (M ^ 2) i j := congrFun (congrFun hM2 i) j
  have ht1 : (sqDegreeDiag M * M ^ 3).trace =
      ∑ i : V, (∑ j : V, M i j ^ 2) * (M ^ 3) i i := by
    simp [Matrix.trace, Matrix.mul_apply]
  have ht2 : (hadamardCube M * M ^ 2).trace = ∑ i : V, ∑ j : V, M i j ^ 3 * (M ^ 2) i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hadamardCube_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM2ij i j]
    ring
  rw [tenPhiFive_def, ht1, ht2]

/-- Compatibility of `tenPhiFive` with ring homomorphisms. -/
theorem map_tenPhiFive {V R S : Type*} [Fintype V] [DecidableEq V] [CommRing R] [CommRing S]
    (M : Matrix V V R) (f : R →+* S) :
    tenPhiFive (M.map f) = f (tenPhiFive M) := by
  have hsq : sqDegreeDiag (M.map f) = (sqDegreeDiag M).map f := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hcube : hadamardCube (M.map f) = (hadamardCube M).map f := by
    ext i j
    simp
  simp only [tenPhiFive_def, map_add, map_sub, map_mul, map_ofNat, hsq, hcube,
    ← Matrix.map_pow, ← Matrix.map_mul, ← AddMonoidHom.map_trace]

/-- Exact $4$-cycle matrix operator $\Phi_4(M) = \frac{1}{8} (8 \Phi_4(M))$ over a
$\mathbb{Q}$-algebra. -/
def phiFour {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [Algebra ℚ R]
    (M : Matrix V V R) : R :=
  (1 / 8 : ℚ) • eightPhiFour M

/-- Definitional unfolding of `phiFour`. -/
theorem phiFour_def {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [Algebra ℚ R]
    (M : Matrix V V R) :
    phiFour M = (1 / 8 : ℚ) • eightPhiFour M := by
  rfl

/-- `algebraMap` form of `phiFour`. -/
theorem phiFour_eq_algebraMap_eightPhiFour {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [Algebra ℚ R] (M : Matrix V V R) :
    phiFour M = algebraMap ℚ R (1 / 8) * eightPhiFour M := by
  rw [phiFour_def, Algebra.smul_def]

/-- Clearing the denominator `8` in `phiFour M` recovers `eightPhiFour M`. -/
theorem eight_mul_phiFour {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [Algebra ℚ R]
    (M : Matrix V V R) :
    (8 : R) * phiFour M = eightPhiFour M := by
  rw [phiFour_eq_algebraMap_eightPhiFour, ← mul_assoc, ← map_ofNat (algebraMap ℚ R) 8, ← map_mul]
  norm_num

/-- Entrywise expansion of `phiFour M` for a symmetric matrix `Mᵀ = M`. -/
theorem phiFour_eq_sum {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [Algebra ℚ R]
    (M : Matrix V V R) (hSymm : Mᵀ = M) :
    phiFour M =
      (1 / 8 : ℚ) •
        ((M ^ 4).trace - 2 * ∑ i : V, (∑ j : V, M i j ^ 2) ^ 2 +
          ∑ i : V, ∑ j : V, M i j ^ 4) := by
  rw [phiFour_def, eightPhiFour_eq_sum M hSymm]

/-- Compatibility of `phiFour` with ring homomorphisms between $\mathbb{Q}$-algebras. -/
theorem map_phiFour {V R S : Type*} [Fintype V] [DecidableEq V] [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (M : Matrix V V R) (f : R →+* S) :
    phiFour (M.map f) = f (phiFour M) := by
  rw [phiFour_eq_algebraMap_eightPhiFour, phiFour_eq_algebraMap_eightPhiFour, map_mul,
    RingHom.map_rat_algebraMap, map_eightPhiFour]

/-- Evaluating `phiFour (M.map f)` from an integral identity `eightPhiFour M = 8 * p`. -/
theorem phiFour_map_eq_of_eightPhiFour_eq {V R S : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [CommRing S] [Algebra ℚ S] {M : Matrix V V R} {p : R} (h : eightPhiFour M = 8 * p)
    (f : R →+* S) :
    phiFour (M.map f) = f p := by
  rw [phiFour_eq_algebraMap_eightPhiFour, map_eightPhiFour, h, map_mul, map_ofNat, ← mul_assoc,
    ← map_ofNat (algebraMap ℚ S) 8, ← map_mul]
  norm_num

/-- Exact $5$-cycle matrix operator $\Phi_5(M) = \frac{1}{10} (10 \Phi_5(M))$ over a
$\mathbb{Q}$-algebra. -/
def phiFive {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [Algebra ℚ R]
    (M : Matrix V V R) : R :=
  (1 / 10 : ℚ) • tenPhiFive M

/-- Definitional unfolding of `phiFive`. -/
theorem phiFive_def {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [Algebra ℚ R]
    (M : Matrix V V R) :
    phiFive M = (1 / 10 : ℚ) • tenPhiFive M := by
  rfl

/-- `algebraMap` form of `phiFive`. -/
theorem phiFive_eq_algebraMap_tenPhiFive {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [Algebra ℚ R] (M : Matrix V V R) :
    phiFive M = algebraMap ℚ R (1 / 10) * tenPhiFive M := by
  rw [phiFive_def, Algebra.smul_def]

/-- Clearing the denominator `10` in `phiFive M` recovers `tenPhiFive M`. -/
theorem ten_mul_phiFive {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [Algebra ℚ R]
    (M : Matrix V V R) :
    (10 : R) * phiFive M = tenPhiFive M := by
  rw [phiFive_eq_algebraMap_tenPhiFive, ← mul_assoc, ← map_ofNat (algebraMap ℚ R) 10, ← map_mul]
  norm_num

/-- Entrywise expansion of `phiFive M` for a symmetric matrix `Mᵀ = M`. -/
theorem phiFive_eq_sum {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [Algebra ℚ R]
    (M : Matrix V V R) (hSymm : Mᵀ = M) :
    phiFive M =
      (1 / 10 : ℚ) •
        ((M ^ 5).trace - 5 * ∑ i : V, (∑ j : V, M i j ^ 2) * (M ^ 3) i i +
          5 * ∑ i : V, ∑ j : V, M i j ^ 3 * (M ^ 2) i j) := by
  rw [phiFive_def, tenPhiFive_eq_sum M hSymm]

/-- Compatibility of `phiFive` with ring homomorphisms between $\mathbb{Q}$-algebras. -/
theorem map_phiFive {V R S : Type*} [Fintype V] [DecidableEq V] [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (M : Matrix V V R) (f : R →+* S) :
    phiFive (M.map f) = f (phiFive M) := by
  rw [phiFive_eq_algebraMap_tenPhiFive, phiFive_eq_algebraMap_tenPhiFive, map_mul,
    RingHom.map_rat_algebraMap, map_tenPhiFive]

/-- Evaluating `phiFive (M.map f)` from an integral identity `tenPhiFive M = 10 * p`. -/
theorem phiFive_map_eq_of_tenPhiFive_eq {V R S : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [CommRing S] [Algebra ℚ S] {M : Matrix V V R} {p : R} (h : tenPhiFive M = 10 * p)
    (f : R →+* S) :
    phiFive (M.map f) = f p := by
  rw [phiFive_eq_algebraMap_tenPhiFive, map_tenPhiFive, h, map_mul, map_ofNat, ← mul_assoc,
    ← map_ofNat (algebraMap ℚ S) 10, ← map_mul]
  norm_num

end HadamardOperators

/-! ### 3. Explicit Formulas for $C_4(M)$ and $CWR_4(L)$ -/

section FourCycles

private def finFourEquiv (V : Type*) : (Fin 4 → V) ≃ V × V × V × V where
  toFun w := (w 0, w 1, w 2, w 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv w := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private theorem four_walk_indicator_eq {V R : Type*} [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (hdiag : ∀ i, M i i = 0) (w : Fin 4 → V) :
    (if Function.Injective w then ∏ j : Fin 4, M (w j) (w (j + 1)) else 0) =
      (∏ j : Fin 4, M (w j) (w (j + 1)))
        - (if w 0 = w 2 then ∏ j : Fin 4, M (w j) (w (j + 1)) else 0)
        - (if w 1 = w 3 then ∏ j : Fin 4, M (w j) (w (j + 1)) else 0)
        + (if w 0 = w 2 ∧ w 1 = w 3 then ∏ j : Fin 4, M (w j) (w (j + 1)) else 0) := by
  classical
  by_cases hadj : ∀ j : Fin 4, w j ≠ w (j + 1)
  · have hinj_iff : Function.Injective w ↔ w 0 ≠ w 2 ∧ w 1 ≠ w 3 := by
      refine ⟨fun h ↦ ⟨fun h02 ↦ ?_, fun h13 ↦ ?_⟩, ?_⟩
      · exact absurd (h h02) (by decide)
      · exact absurd (h h13) (by decide)
      intro ⟨h02, h13⟩ a b hab
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | exact absurd hab (hadj _)
        | exact absurd hab.symm (hadj _)
        | exact absurd hab h02
        | exact absurd hab.symm h02
        | exact absurd hab h13
        | exact absurd hab.symm h13
    by_cases h02 : w 0 = w 2 <;> by_cases h13 : w 1 = w 3
    · have hni : ¬ Function.Injective w := by rw [hinj_iff]; tauto
      simp [hni, h02, h13]
    · have hni : ¬ Function.Injective w := by rw [hinj_iff]; tauto
      simp [hni, h02, h13]
    · have hni : ¬ Function.Injective w := by rw [hinj_iff]; tauto
      simp [hni, h02, h13]
    · have hi : Function.Injective w := hinj_iff.mpr ⟨h02, h13⟩
      simp [hi, h02, h13]
  · push Not at hadj
    obtain ⟨j, hj⟩ := hadj
    have hni : ¬ Function.Injective w := fun h ↦ by
      have : j = j + 1 := h hj
      fin_cases j <;> simp at this
    have hp : (∏ i : Fin 4, M (w i) (w (i + 1))) = 0 :=
      walk_prod_eq_zero_of_adj_eq M hdiag hj
    simp [hni, hp]

/-- For any symmetric zero-diagonal matrix `M`, the sum of weights of injective closed `4`-walks
equals `eightPhiFour M`. -/
theorem sum_injective_four_walks_eq_eightPhiFour {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) (hSymm : Mᵀ = M) (hdiag : ∀ i, M i i = 0) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → V ↦ Function.Injective w),
        ∏ j : Fin 4, M (w j) (w (j + 1)) =
      eightPhiFour M := by
  classical
  have hM (i j : V) : M j i = M i j := congrFun (congrFun hSymm i) j
  rw [Finset.sum_filter]
  have hsum :
      (∑ w : Fin 4 → V,
          if Function.Injective w then ∏ j : Fin 4, M (w j) (w (j + 1)) else 0) =
        ∑ w : Fin 4 → V,
          ((∏ j : Fin 4, M (w j) (w (j + 1)))
            - (if w 0 = w 2 then ∏ j : Fin 4, M (w j) (w (j + 1)) else 0)
            - (if w 1 = w 3 then ∏ j : Fin 4, M (w j) (w (j + 1)) else 0)
            + (if w 0 = w 2 ∧ w 1 = w 3 then ∏ j : Fin 4, M (w j) (w (j + 1)) else 0)) :=
    Finset.sum_congr rfl fun w _ ↦ by convert four_walk_indicator_eq M hdiag w
  rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← trace_pow_eq_sum_walks M (k := 4)]
  have h02 : (∑ w : Fin 4 → V, if w 0 = w 2 then ∏ j : Fin 4, M (w j) (w (j + 1)) else 0) =
      ∑ i : V, (∑ j : V, M i j ^ 2) ^ 2 := by
    rw [Fintype.sum_equiv (finFourEquiv V) _
      (fun p : V × V × V × V ↦ if p.1 = p.2.2.1 then
        M p.1 p.2.1 * M p.2.1 p.2.2.1 * M p.2.2.1 p.2.2.2 * M p.2.2.2 p.1 else 0)
      (fun w ↦ by simp only [finFourEquiv, Equiv.coe_fn_mk, Fin.prod_univ_four]; rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc
      ∑ b : V, ∑ c : V, ∑ d : V, (if a = c then M a b * M b c * M c d * M d a else 0)
        = ∑ b : V, ∑ d : V, M a b * M b a * M a d * M d a := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          simp
      _ = ∑ b : V, ∑ d : V, M a b ^ 2 * M a d ^ 2 := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          rw [hM a b, hM a d]; ring
      _ = (∑ b : V, M a b ^ 2) ^ 2 := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have h13 : (∑ w : Fin 4 → V, if w 1 = w 3 then ∏ j : Fin 4, M (w j) (w (j + 1)) else 0) =
      ∑ i : V, (∑ j : V, M i j ^ 2) ^ 2 := by
    rw [Fintype.sum_equiv (finFourEquiv V) _
      (fun p : V × V × V × V ↦ if p.2.1 = p.2.2.2 then
        M p.1 p.2.1 * M p.2.1 p.2.2.1 * M p.2.2.1 p.2.2.2 * M p.2.2.2 p.1 else 0)
      (fun w ↦ by simp only [finFourEquiv, Equiv.coe_fn_mk, Fin.prod_univ_four]; rfl)]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    calc
      ∑ a : V, ∑ c : V, ∑ d : V, (if b = d then M a b * M b c * M c d * M d a else 0)
        = ∑ a : V, ∑ c : V, M a b * M b c * M c b * M b a := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          simp
      _ = ∑ a : V, ∑ c : V, M b a ^ 2 * M b c ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hM b a, hM b c]; ring
      _ = (∑ a : V, M b a ^ 2) ^ 2 := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have h0213 :
      (∑ w : Fin 4 → V,
          if w 0 = w 2 ∧ w 1 = w 3 then ∏ j : Fin 4, M (w j) (w (j + 1)) else 0) =
        ∑ i : V, ∑ j : V, M i j ^ 4 := by
    rw [Fintype.sum_equiv (finFourEquiv V) _
      (fun p : V × V × V × V ↦
        if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 then
          M p.1 p.2.1 * M p.2.1 p.2.2.1 * M p.2.2.1 p.2.2.2 * M p.2.2.2 p.1
        else 0)
      (fun w ↦ by simp only [finFourEquiv, Equiv.coe_fn_mk, Fin.prod_univ_four]; rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    calc
      ∑ c : V, ∑ d : V,
          (if a = c ∧ b = d then M a b * M b c * M c d * M d a else 0)
        = M a b * M b a * M a b * M b a := by simp [ite_and]
      _ = M a b ^ 4 := by rw [hM a b]; ring
  rw [h02, h13, h0213, eightPhiFour_eq_sum M hSymm]
  ring

/-- Degenerate closed `4`-walk weight identity $D_4 = 2 S - F$ for any symmetric zero-diagonal
matrix `M`. -/
theorem sum_noninjective_four_walks_eq {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (hSymm : Mᵀ = M) (hdiag : ∀ i, M i i = 0) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → V ↦ ¬ Function.Injective w),
        ∏ j : Fin 4, M (w j) (w (j + 1)) =
      2 * ∑ i : V, (∑ j : V, M i j ^ 2) ^ 2 - ∑ i : V, ∑ j : V, M i j ^ 4 := by
  classical
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 4 → V))
    (fun w : Fin 4 → V ↦ Function.Injective w) (fun w ↦ ∏ j : Fin 4, M (w j) (w (j + 1)))
  rw [← trace_pow_eq_sum_walks M (k := 4), sum_injective_four_walks_eq_eightPhiFour M hSymm hdiag,
    eightPhiFour_eq_sum M hSymm] at hpart
  linear_combination hpart

/-- For any symmetric zero-diagonal matrix `M`, $\mathrm{sq}(\mathrm{tr}((X M)^4)) =
8 \Phi_4(M)$. -/
theorem squarefreeExtract_trace_vertexVarMatrix_mul_four_eq_eightPhiFour {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (M : Matrix V V R) (hSymm : Mᵀ = M) (hdiag : ∀ i, M i i = 0) :
    squarefreeExtract (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ 4).trace) =
      eightPhiFour M := by
  rw [squarefreeExtract_trace_vertexVarMatrix_mul_pow_eq_sum_injective M (k := 4),
    sum_injective_four_walks_eq_eightPhiFour M hSymm hdiag]

/-- Integral $4$-cycle extraction identity $8 C_4(M) = 8 \Phi_4(M)$ for any finite simple graph `G`
and edge weights `wg` over a commutative ring `R`. -/
theorem eight_mul_cycleWeightSum_four_eq_eightPhiFour {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) :
    8 * cycleWeightSum G wg 4 = eightPhiFour (weightedAdjMatrix G wg) := by
  have h := two_mul_cycleWeightSum_eq_squarefreeExtract G wg (by decide : 3 ≤ 4)
  norm_num at h
  rw [h, squarefreeExtract_trace_vertexVarMatrix_mul_four_eq_eightPhiFour _
    (transpose_weightedAdjMatrix G wg) (weightedAdjMatrix_diag G wg)]

/-- Rational $\mathbb{Q}$-algebra $4$-cycle extraction identity $C_4(M) = \Phi_4(M)$. -/
theorem cycleWeightSum_four_eq_phiFour {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [Algebra ℚ R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) :
    cycleWeightSum G wg 4 = phiFour (weightedAdjMatrix G wg) := by
  rw [phiFour_eq_algebraMap_eightPhiFour, ← eight_mul_cycleWeightSum_four_eq_eightPhiFour,
    ← mul_assoc, ← map_ofNat (algebraMap ℚ R) 8, ← map_mul]
  norm_num

/-- Closed $4$-walk trace decomposition $\mathrm{tr}(M^4) = 8 C_4(M) + 2 S - F$ in entrywise form.
-/
theorem trace_weightedAdjMatrix_pow_four_eq_sum {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) :
    ((weightedAdjMatrix G wg) ^ 4).trace =
      8 * cycleWeightSum G wg 4 +
        2 * ∑ i : V, (∑ j : V, weightedAdjMatrix G wg i j ^ 2) ^ 2 -
        ∑ i : V, ∑ j : V, weightedAdjMatrix G wg i j ^ 4 := by
  have h := eight_mul_cycleWeightSum_four_eq_eightPhiFour G wg
  rw [eightPhiFour_eq_sum _ (transpose_weightedAdjMatrix G wg)] at h
  linear_combination -h

/-- Closed $4$-walk trace decomposition in Hadamard matrix-operator form. -/
theorem trace_weightedAdjMatrix_pow_four_eq {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) :
    ((weightedAdjMatrix G wg) ^ 4).trace =
      8 * cycleWeightSum G wg 4 +
        2 * vecSqSum (hadamardSq (weightedAdjMatrix G wg) *ᵥ onesVec V R) -
        (hadamardSq (weightedAdjMatrix G wg) ^ 2).trace := by
  have h := eight_mul_cycleWeightSum_four_eq_eightPhiFour G wg
  rw [eightPhiFour_def] at h
  linear_combination -h

/-- On an unweighted adjacency matrix `G.adjMatrix R`, `hadamardSq` is the identity. -/
@[simp]
theorem hadamardSq_adjMatrix {V R : Type*} [Semiring R] (G : SimpleGraph V) [DecidableRel G.Adj] :
    hadamardSq (G.adjMatrix R) = G.adjMatrix R := by
  ext i j
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]

/-- Multiplying `G.adjMatrix R` by `onesVec V R` produces the vertex degree vector. -/
@[simp]
theorem adjMatrix_mulVec_onesVec {V R : Type*} [Fintype V] [Semiring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjMatrix R *ᵥ onesVec V R = fun v ↦ (G.degree v : R) := by
  ext v
  simp [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, SimpleGraph.degree,
    SimpleGraph.neighborFinset_def]

/-- Integral unweighted $4$-cycle formula $8 \, c_4(G) = 8 \Phi_4(A)$. -/
theorem eight_mul_cycleCount_four_eq_eightPhiFour {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] :
    8 * (G.cycleCount 4 : R) = eightPhiFour (G.adjMatrix R) := by
  simpa using eight_mul_cycleWeightSum_four_eq_eightPhiFour G (1 : Sym2 V → R)

/-- Classical Harary–Manvel unweighted $4$-cycle formula in cleared-denominator form:
$8 \, c_4(G) = \mathrm{tr}(A^4) - 2 \sum_i d_i^2 + \sum_i d_i$. -/
theorem eight_mul_cycleCount_four_eq_trace_sub_degree {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] :
    8 * (G.cycleCount 4 : R) =
      ((G.adjMatrix R) ^ 4).trace - 2 * ∑ i : V, (G.degree i : R) ^ 2 +
        ∑ i : V, (G.degree i : R) := by
  rw [eight_mul_cycleCount_four_eq_eightPhiFour, eightPhiFour_def, hadamardSq_adjMatrix,
    adjMatrix_mulVec_onesVec, vecSqSum_apply]
  congr 1
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, sq, Matrix.mul_apply, ← congrFun (adjMatrix_mulVec_onesVec (R := R) G) i]
  simp only [Matrix.mulVec, dotProduct, onesVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : G.Adj i j
  · simp [SimpleGraph.adjMatrix_apply, hij, hij.symm]
  · simp [SimpleGraph.adjMatrix_apply, hij]

/-- Exact Harary–Manvel unweighted $4$-cycle formula over any $\mathbb{Q}$-algebra:
$c_4(G) = \frac{1}{8} [\mathrm{tr}(A^4) - 2 \sum_i d_i^2 + \sum_i d_i]$. -/
theorem cycleCount_four_eq_eighth_trace_sub_degree {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.cycleCount 4 : R) =
      (1 / 8 : ℚ) •
        (((G.adjMatrix R) ^ 4).trace - 2 * ∑ i : V, (G.degree i : R) ^ 2 +
          ∑ i : V, (G.degree i : R)) := by
  rw [← eight_mul_cycleCount_four_eq_trace_sub_degree, Algebra.smul_def, ← mul_assoc,
    ← map_ofNat (algebraMap ℚ R) 8, ← map_mul]
  norm_num

/-- Diagram-level integral formula $8 \, CB_4(D) = 8 \Phi_4(\overline{A}_B)$. -/
theorem eight_mul_cbPoly_four_eq_eightPhiFour {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    8 * D.cbPoly hAlt 4 = eightPhiFour (D.blackWeightedAdjMatrix hAlt) := by
  rw [cbPoly_eq_cycleWeightSum_of_two_lt D hAlt (by decide),
    blackWeightedAdjMatrix_eq_weightedAdjMatrix,
    eight_mul_cycleWeightSum_four_eq_eightPhiFour]

/-- Diagram-level integral formula $8 \, CW_4(D) = 8 \Phi_4(\overline{A}_W)$. -/
theorem eight_mul_cwPoly_four_eq_eightPhiFour {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    8 * D.cwPoly hAlt 4 = eightPhiFour (D.whiteWeightedAdjMatrix hAlt) := by
  rw [cwPoly_eq_cycleWeightSum_of_two_lt D hAlt (by decide),
    whiteWeightedAdjMatrix_eq_weightedAdjMatrix,
    eight_mul_cycleWeightSum_four_eq_eightPhiFour]

/-- Link-level integral formula for $CWR_4(L)$ in $\mathbb{Z}[w, r]$: for any diagram `D`
presenting `L`, $(8 \, CB_4(L), 8 \, CW_4(L)) = (8 \Phi_4(\overline{A}_B),
8 \Phi_4(\overline{A}_W))$. -/
theorem eight_mul_cwr_four_eq_eightPhiFour_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L)
    (hAlt : D.toPDCode.IsAlternating) :
    (8 * cbLink L 4, 8 * cwLink L 4) =
      (eightPhiFour (D.blackWeightedAdjMatrix hAlt),
        eightPhiFour (D.whiteWeightedAdjMatrix hAlt)) := by
  rw [cbLink_eq_cbPoly_of_presents hDL hAlt 4, cwLink_eq_cwPoly_of_presents hDL hAlt 4,
    eight_mul_cbPoly_four_eq_eightPhiFour, eight_mul_cwPoly_four_eq_eightPhiFour]

/-- Link-level exact rational formula for $CWR_4(L)$ in $\mathbb{Q}[w, r]$:
$CWR_4(L) = (\Phi_4(\overline{A}_B), \Phi_4(\overline{A}_W))$. -/
theorem cwrRat_four_eq_phiFour_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) :
    cwrRat L 4 =
      (phiFour ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat),
        phiFour ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat)) := by
  rw [cwrRat_def, cbLinkRat_eq_of_presents hDL hAlt 4, cwLinkRat_eq_of_presents hDL hAlt 4,
    phiFour_map_eq_of_eightPhiFour_eq (eight_mul_cbPoly_four_eq_eightPhiFour D hAlt).symm
      polyIntToRat,
    phiFour_map_eq_of_eightPhiFour_eq (eight_mul_cwPoly_four_eq_eightPhiFour D hAlt).symm
      polyIntToRat]

end FourCycles

/-! ### 4. Explicit Formulas for $C_5(M)$ and $CWR_5(L)$ -/

section FiveCycles

private def finFiveEquiv (V : Type*) : (Fin 5 → V) ≃ V × V × V × V × V where
  toFun w := (w 0, w 1, w 2, w 3, w 4)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  left_inv w := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

/-- Independent-set cardinality identity on the `5`-cycle of distance-`2` pairs in `Fin 5`. -/
private theorem finFive_independent_indicator (S : Finset (Fin 5))
    (hS : ∀ i ∈ S, i + 2 ∉ S ∧ i + 3 ∉ S) :
    (if S = ∅ then (1 : ℤ) else 0) =
      1 - S.card + (Finset.univ.filter fun i : Fin 5 ↦ i ∈ S ∧ i + 1 ∈ S).card := by
  revert S hS
  decide

private theorem five_walk_indicator_eq_of_adj_ne {V R : Type*} [DecidableEq V] [CommRing R]
    (w : Fin 5 → V) (hw : ∀ j : Fin 5, w j ≠ w (j + 1)) :
    (if Function.Injective w then (1 : R) else 0) =
      1 - (∑ i : Fin 5, if w i = w (i + 2) then (1 : R) else 0) +
        (∑ i : Fin 5, if w i = w (i + 2) ∧ w (i + 1) = w (i + 3) then (1 : R) else 0) := by
  classical
  let S : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ w i = w (i + 2)
  have hS : ∀ i ∈ S, i + 2 ∉ S ∧ i + 3 ∉ S := by
    intro i hi
    have hiw : w i = w (i + 2) := (Finset.mem_filter.mp hi).2
    refine ⟨?_, ?_⟩
    · intro hi2
      have hi2w : w (i + 2) = w (i + 4) := by
        simpa [add_assoc] using (Finset.mem_filter.mp hi2).2
      have h41 : (i + 4 : Fin 5) + 1 = i := by abel
      exact hw (i + 4) (by rw [h41, hiw, hi2w])
    · intro hi3
      have hi3w : w (i + 3) = w i := by
        have h32 : (i + 3 : Fin 5) + 2 = i := by abel
        have h := (Finset.mem_filter.mp hi3).2
        rwa [h32] at h
      have h21 : (i + 2 : Fin 5) + 1 = i + 3 := by abel
      exact hw (i + 2) (by rw [h21, ← hiw, hi3w])
  have hinj_iff : Function.Injective w ↔ S = ∅ := by
    constructor
    · intro hinj
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have h := hinj (Finset.mem_filter.mp hi).2
      fin_cases i <;> simp at h
    · intro hSe a b hab
      have hnot : ∀ i : Fin 5, w i ≠ w (i + 2) := fun i hi ↦ by
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hSe] at this
        exact Finset.notMem_empty i this
      have hsub : ∀ i j : Fin 5, w i = w j → i = j := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact absurd hij (hw _)
          | exact absurd hij.symm (hw _)
          | exact absurd hij (hnot _)
          | exact absurd hij.symm (hnot _)
      exact hsub a b hab
  have hZ := congrArg (Int.castRingHom R) (finFive_independent_indicator S hS)
  simp only [map_add, map_sub, map_one, map_natCast, apply_ite (Int.castRingHom R),
    map_zero] at hZ
  have hcard1 : (S.card : R) = ∑ i : Fin 5, if w i = w (i + 2) then (1 : R) else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hcard2 :
      ((Finset.univ.filter fun i : Fin 5 ↦ i ∈ S ∧ i + 1 ∈ S).card : R) =
        ∑ i : Fin 5, if w i = w (i + 2) ∧ w (i + 1) = w (i + 3) then (1 : R) else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, add_assoc,
      show (1 : Fin 5) + 2 = 3 from rfl]
    split_ifs <;> simp
  rw [hcard1, hcard2] at hZ
  by_cases hinj : Function.Injective w
  · have hSe : S = ∅ := hinj_iff.mp hinj
    simpa [hinj, hSe] using hZ
  · have hSne : S ≠ ∅ := mt hinj_iff.mpr hinj
    simpa [hinj, hSne] using hZ

private theorem five_walk_prod_indicator_eq {V R : Type*} [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (hdiag : ∀ i, M i i = 0) (w : Fin 5 → V) :
    (if Function.Injective w then ∏ j : Fin 5, M (w j) (w (j + 1)) else 0) =
      (∏ j : Fin 5, M (w j) (w (j + 1)))
        - (∑ i : Fin 5, if w i = w (i + 2) then ∏ j : Fin 5, M (w j) (w (j + 1)) else 0)
        + (∑ i : Fin 5,
            if w i = w (i + 2) ∧ w (i + 1) = w (i + 3) then
              ∏ j : Fin 5, M (w j) (w (j + 1))
            else 0) := by
  classical
  by_cases hadj : ∀ j : Fin 5, w j ≠ w (j + 1)
  · have h := congrArg (· * ∏ j : Fin 5, M (w j) (w (j + 1)))
      (five_walk_indicator_eq_of_adj_ne (R := R) w hadj)
    simp only [sub_mul, add_mul, Finset.sum_mul, ite_mul, zero_mul, one_mul] at h
    exact h
  · push Not at hadj
    obtain ⟨j, hj⟩ := hadj
    have hni : ¬ Function.Injective w := fun h ↦ by
      have : j = j + 1 := h hj
      fin_cases j <;> simp at this
    have hp : (∏ i : Fin 5, M (w i) (w (i + 1))) = 0 :=
      walk_prod_eq_zero_of_adj_eq M hdiag hj
    simp [hni, hp]

private theorem sum_five_walks_shift_one {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (i : Fin 5) :
    (∑ w : Fin 5 → V, if w i = w (i + 2) then ∏ j : Fin 5, M (w j) (w (j + 1)) else 0) =
      ∑ w : Fin 5 → V, if w 0 = w 2 then ∏ j : Fin 5, M (w j) (w (j + 1)) else 0 := by
  let e : (Fin 5 → V) ≃ (Fin 5 → V) :=
    { toFun := fun w j ↦ w (j + i)
      invFun := fun w j ↦ w (j - i)
      left_inv := fun w ↦ funext fun j ↦ by simp
      right_inv := fun w ↦ funext fun j ↦ by simp }
  refine Fintype.sum_equiv e _ _ fun w ↦ ?_
  have h0 : e w 0 = w i := by simp [e]
  have h2 : e w 2 = w (i + 2) := by simp [e, add_comm]
  have hprod : (∏ j : Fin 5, M (e w j) (e w (j + 1))) =
      ∏ j : Fin 5, M (w j) (w (j + 1)) := by
    refine Fintype.prod_equiv (Equiv.addRight i)
      (fun j ↦ M (e w j) (e w (j + 1))) (fun k ↦ M (w k) (w (k + 1))) fun j ↦ ?_
    change M (w (j + i)) (w (j + 1 + i)) = M (w (j + i)) (w (j + i + 1))
    rw [add_right_comm]
  simp only [h0, h2, hprod]

private theorem sum_five_walks_shift_two {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (i : Fin 5) :
    (∑ w : Fin 5 → V,
        if w i = w (i + 2) ∧ w (i + 1) = w (i + 3) then
          ∏ j : Fin 5, M (w j) (w (j + 1))
        else 0) =
      ∑ w : Fin 5 → V,
        if w 0 = w 2 ∧ w 1 = w 3 then ∏ j : Fin 5, M (w j) (w (j + 1)) else 0 := by
  let e : (Fin 5 → V) ≃ (Fin 5 → V) :=
    { toFun := fun w j ↦ w (j + i)
      invFun := fun w j ↦ w (j - i)
      left_inv := fun w ↦ funext fun j ↦ by simp
      right_inv := fun w ↦ funext fun j ↦ by simp }
  refine Fintype.sum_equiv e _ _ fun w ↦ ?_
  have h0 : e w 0 = w i := by simp [e]
  have h1 : e w 1 = w (i + 1) := by simp [e, add_comm]
  have h2 : e w 2 = w (i + 2) := by simp [e, add_comm]
  have h3 : e w 3 = w (i + 3) := by simp [e, add_comm]
  have hprod : (∏ j : Fin 5, M (e w j) (e w (j + 1))) =
      ∏ j : Fin 5, M (w j) (w (j + 1)) := by
    refine Fintype.prod_equiv (Equiv.addRight i)
      (fun j ↦ M (e w j) (e w (j + 1))) (fun k ↦ M (w k) (w (k + 1))) fun j ↦ ?_
    change M (w (j + i)) (w (j + 1 + i)) = M (w (j + i)) (w (j + i + 1))
    rw [add_right_comm]
  simp only [h0, h1, h2, h3, hprod]

/-- For any symmetric zero-diagonal matrix `M`, the sum of weights of injective closed `5`-walks
equals `tenPhiFive M`. -/
theorem sum_injective_five_walks_eq_tenPhiFive {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) (hSymm : Mᵀ = M) (hdiag : ∀ i, M i i = 0) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin 5 → V ↦ Function.Injective w),
        ∏ j : Fin 5, M (w j) (w (j + 1)) =
      tenPhiFive M := by
  classical
  have hM (i j : V) : M j i = M i j := congrFun (congrFun hSymm i) j
  have hM2 : (M ^ 2)ᵀ = M ^ 2 := by rw [Matrix.transpose_pow, hSymm]
  have hM2ij (i j : V) : (M ^ 2) j i = (M ^ 2) i j := congrFun (congrFun hM2 i) j
  rw [Finset.sum_filter]
  have hsum :
      (∑ w : Fin 5 → V,
          if Function.Injective w then ∏ j : Fin 5, M (w j) (w (j + 1)) else 0) =
        ∑ w : Fin 5 → V,
          ((∏ j : Fin 5, M (w j) (w (j + 1)))
            - (∑ i : Fin 5, if w i = w (i + 2) then ∏ j : Fin 5, M (w j) (w (j + 1)) else 0)
            + (∑ i : Fin 5,
                if w i = w (i + 2) ∧ w (i + 1) = w (i + 3) then
                  ∏ j : Fin 5, M (w j) (w (j + 1))
                else 0)) :=
    Finset.sum_congr rfl fun w _ ↦ by convert five_walk_prod_indicator_eq M hdiag w
  rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← trace_pow_eq_sum_walks M (k := 5)]
  have hterm1 :
      (∑ w : Fin 5 → V, ∑ i : Fin 5,
          if w i = w (i + 2) then ∏ j : Fin 5, M (w j) (w (j + 1)) else 0) =
        5 * ∑ a : V, (∑ d : V, M a d ^ 2) * (M ^ 3) a a := by
    rw [Finset.sum_comm]
    simp_rw [sum_five_walks_shift_one M]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    congr 1
    rw [Fintype.sum_equiv (finFiveEquiv V) _
      (fun p : V × V × V × V × V ↦ if p.1 = p.2.2.1 then
        M p.1 p.2.1 * M p.2.1 p.2.2.1 * M p.2.2.1 p.2.2.2.1 *
          M p.2.2.2.1 p.2.2.2.2 * M p.2.2.2.2 p.1 else 0)
      (fun w ↦ by simp only [finFiveEquiv, Equiv.coe_fn_mk, Fin.prod_univ_five]; rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc
      ∑ d : V, ∑ c : V, ∑ b : V, ∑ e : V,
          (if a = c then M a d * M d c * M c b * M b e * M e a else 0)
        = ∑ d : V, ∑ b : V, ∑ e : V, M a d * M d a * M a b * M b e * M e a := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp
      _ = ∑ d : V, ∑ b : V, ∑ e : V, M a d ^ 2 * (M a b * M b e * M e a) := by
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun e _ ↦ ?_
          rw [hM a d]; ring
      _ = (∑ d : V, M a d ^ 2) * ∑ b : V, ∑ e : V, M a b * M b e * M e a := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ d : V, M a d ^ 2) * (M ^ 3) a a := by
          congr 1
          rw [Finset.sum_comm]
          simp [pow_succ, Matrix.mul_apply, Finset.sum_mul]
  have hterm2 :
      (∑ w : Fin 5 → V, ∑ i : Fin 5,
          if w i = w (i + 2) ∧ w (i + 1) = w (i + 3) then
            ∏ j : Fin 5, M (w j) (w (j + 1))
          else 0) =
        5 * ∑ a : V, ∑ b : V, M a b ^ 3 * (M ^ 2) a b := by
    rw [Finset.sum_comm]
    simp_rw [sum_five_walks_shift_two M]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    congr 1
    rw [Fintype.sum_equiv (finFiveEquiv V) _
      (fun p : V × V × V × V × V ↦ if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2.1 then
        M p.1 p.2.1 * M p.2.1 p.2.2.1 * M p.2.2.1 p.2.2.2.1 *
          M p.2.2.2.1 p.2.2.2.2 * M p.2.2.2.2 p.1 else 0)
      (fun w ↦ by simp only [finFiveEquiv, Equiv.coe_fn_mk, Fin.prod_univ_five]; rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    calc
      ∑ c : V, ∑ d : V, ∑ e : V,
          (if a = c ∧ b = d then M a b * M b c * M c d * M d e * M e a else 0)
        = ∑ e : V, M a b * M b a * M a b * M b e * M e a := by simp [ite_and]
      _ = ∑ e : V, M a b ^ 3 * (M b e * M e a) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [hM a b]; ring
      _ = M a b ^ 3 * (M ^ 2) a b := by
          rw [← Finset.mul_sum, ← hM2ij a b]
          simp [sq, Matrix.mul_apply]
  rw [hterm1, hterm2, tenPhiFive_eq_sum M hSymm]

/-- Degenerate closed `5`-walk weight identity
$D_5 = 5 [\mathrm{tr}(\Delta(M) M^3) - \mathrm{tr}(M^{\circ 3} M^2)]$ for any symmetric
zero-diagonal matrix `M`. -/
theorem sum_noninjective_five_walks_eq {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (hSymm : Mᵀ = M) (hdiag : ∀ i, M i i = 0) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin 5 → V ↦ ¬ Function.Injective w),
        ∏ j : Fin 5, M (w j) (w (j + 1)) =
      5 * (sqDegreeDiag M * M ^ 3).trace - 5 * (hadamardCube M * M ^ 2).trace := by
  classical
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5 → V))
    (fun w : Fin 5 → V ↦ Function.Injective w) (fun w ↦ ∏ j : Fin 5, M (w j) (w (j + 1)))
  rw [← trace_pow_eq_sum_walks M (k := 5), sum_injective_five_walks_eq_tenPhiFive M hSymm hdiag,
    tenPhiFive_def] at hpart
  linear_combination hpart

/-- For any symmetric zero-diagonal matrix `M`, $\mathrm{sq}(\mathrm{tr}((X M)^5)) =
10 \Phi_5(M)$. -/
theorem squarefreeExtract_trace_vertexVarMatrix_mul_five_eq_tenPhiFive {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (M : Matrix V V R) (hSymm : Mᵀ = M) (hdiag : ∀ i, M i i = 0) :
    squarefreeExtract (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ 5).trace) =
      tenPhiFive M := by
  rw [squarefreeExtract_trace_vertexVarMatrix_mul_pow_eq_sum_injective M (k := 5),
    sum_injective_five_walks_eq_tenPhiFive M hSymm hdiag]

/-- Integral $5$-cycle extraction identity $10 C_5(M) = 10 \Phi_5(M)$ for any finite simple graph
`G` and edge weights `wg` over a commutative ring `R`. -/
theorem ten_mul_cycleWeightSum_five_eq_tenPhiFive {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) :
    10 * cycleWeightSum G wg 5 = tenPhiFive (weightedAdjMatrix G wg) := by
  have h := two_mul_cycleWeightSum_eq_squarefreeExtract G wg (by decide : 3 ≤ 5)
  norm_num at h
  rw [h, squarefreeExtract_trace_vertexVarMatrix_mul_five_eq_tenPhiFive _
    (transpose_weightedAdjMatrix G wg) (weightedAdjMatrix_diag G wg)]

/-- Rational $\mathbb{Q}$-algebra $5$-cycle extraction identity $C_5(M) = \Phi_5(M)$. -/
theorem cycleWeightSum_five_eq_phiFive {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [Algebra ℚ R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) :
    cycleWeightSum G wg 5 = phiFive (weightedAdjMatrix G wg) := by
  rw [phiFive_eq_algebraMap_tenPhiFive, ← ten_mul_cycleWeightSum_five_eq_tenPhiFive,
    ← mul_assoc, ← map_ofNat (algebraMap ℚ R) 10, ← map_mul]
  norm_num

/-- On an unweighted adjacency matrix `G.adjMatrix R`, `sqDegreeDiag` is the diagonal matrix of
vertex degrees. -/
@[simp]
theorem sqDegreeDiag_adjMatrix {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    sqDegreeDiag (G.adjMatrix R) = Matrix.diagonal fun v ↦ (G.degree v : R) := by
  rw [sqDegreeDiag_def, hadamardSq_adjMatrix, adjMatrix_mulVec_onesVec]

/-- On an unweighted adjacency matrix `G.adjMatrix R`, `hadamardCube` is the identity. -/
@[simp]
theorem hadamardCube_adjMatrix {V R : Type*} [Semiring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    hadamardCube (G.adjMatrix R) = G.adjMatrix R := by
  ext i j
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]

/-- Classical Harary–Manvel unweighted $5$-cycle formula in cleared-denominator form:
$10 \, c_5(G) = \mathrm{tr}(A^5) - 5 \sum_i d_i (A^3)_{i i} + 5 \, \mathrm{tr}(A^3)$. -/
theorem ten_mul_cycleCount_five_eq {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    10 * (G.cycleCount 5 : R) =
      ((G.adjMatrix R) ^ 5).trace - 5 * ∑ i : V, (G.degree i : R) * ((G.adjMatrix R) ^ 3) i i +
        5 * ((G.adjMatrix R) ^ 3).trace := by
  have h := ten_mul_cycleWeightSum_five_eq_tenPhiFive G (1 : Sym2 V → R)
  simp only [cycleWeightSum_one, weightedAdjMatrix_one_eq_adjMatrix] at h
  rw [h, tenPhiFive_def, sqDegreeDiag_adjMatrix, hadamardCube_adjMatrix,
    show G.adjMatrix R * (G.adjMatrix R) ^ 2 = (G.adjMatrix R) ^ 3 by rw [← pow_succ']]
  congr 2
  congr 1
  simp [Matrix.trace, Matrix.diagonal_mul]

/-- Exact Harary–Manvel unweighted $5$-cycle formula over any $\mathbb{Q}$-algebra:
$c_5(G) = \frac{1}{10} [\mathrm{tr}(A^5) - 5 \sum_i d_i (A^3)_{i i} + 5 \, \mathrm{tr}(A^3)]$. -/
theorem cycleCount_five_eq {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [Algebra ℚ R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.cycleCount 5 : R) =
      (1 / 10 : ℚ) •
        (((G.adjMatrix R) ^ 5).trace -
          5 * ∑ i : V, (G.degree i : R) * ((G.adjMatrix R) ^ 3) i i +
          5 * ((G.adjMatrix R) ^ 3).trace) := by
  rw [← ten_mul_cycleCount_five_eq, Algebra.smul_def, ← mul_assoc,
    ← map_ofNat (algebraMap ℚ R) 10, ← map_mul]
  norm_num

/-- Diagram-level integral formula $10 \, CB_5(D) = 10 \Phi_5(\overline{A}_B)$. -/
theorem ten_mul_cbPoly_five_eq_tenPhiFive {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    10 * D.cbPoly hAlt 5 = tenPhiFive (D.blackWeightedAdjMatrix hAlt) := by
  rw [cbPoly_eq_cycleWeightSum_of_two_lt D hAlt (by decide),
    blackWeightedAdjMatrix_eq_weightedAdjMatrix,
    ten_mul_cycleWeightSum_five_eq_tenPhiFive]

/-- Diagram-level integral formula $10 \, CW_5(D) = 10 \Phi_5(\overline{A}_W)$. -/
theorem ten_mul_cwPoly_five_eq_tenPhiFive {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    10 * D.cwPoly hAlt 5 = tenPhiFive (D.whiteWeightedAdjMatrix hAlt) := by
  rw [cwPoly_eq_cycleWeightSum_of_two_lt D hAlt (by decide),
    whiteWeightedAdjMatrix_eq_weightedAdjMatrix,
    ten_mul_cycleWeightSum_five_eq_tenPhiFive]

/-- Link-level integral formula for $CWR_5(L)$ in $\mathbb{Z}[w, r]$: for any diagram `D`
presenting `L`, $(10 \, CB_5(L), 10 \, CW_5(L)) = (10 \Phi_5(\overline{A}_B),
10 \Phi_5(\overline{A}_W))$. -/
theorem ten_mul_cwr_five_eq_tenPhiFive_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L)
    (hAlt : D.toPDCode.IsAlternating) :
    (10 * cbLink L 5, 10 * cwLink L 5) =
      (tenPhiFive (D.blackWeightedAdjMatrix hAlt),
        tenPhiFive (D.whiteWeightedAdjMatrix hAlt)) := by
  rw [cbLink_eq_cbPoly_of_presents hDL hAlt 5, cwLink_eq_cwPoly_of_presents hDL hAlt 5,
    ten_mul_cbPoly_five_eq_tenPhiFive, ten_mul_cwPoly_five_eq_tenPhiFive]

/-- Link-level exact rational formula for $CWR_5(L)$ in $\mathbb{Q}[w, r]$:
$CWR_5(L) = (\Phi_5(\overline{A}_B), \Phi_5(\overline{A}_W))$. -/
theorem cwrRat_five_eq_phiFive_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) :
    cwrRat L 5 =
      (phiFive ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat),
        phiFive ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat)) := by
  rw [cwrRat_def, cbLinkRat_eq_of_presents hDL hAlt 5, cwLinkRat_eq_of_presents hDL hAlt 5,
    phiFive_map_eq_of_tenPhiFive_eq (ten_mul_cbPoly_five_eq_tenPhiFive D hAlt).symm
      polyIntToRat,
    phiFive_map_eq_of_tenPhiFive_eq (ten_mul_cwPoly_five_eq_tenPhiFive D hAlt).symm
      polyIntToRat]

end FiveCycles

end Papers.arxiv_2608_06372
