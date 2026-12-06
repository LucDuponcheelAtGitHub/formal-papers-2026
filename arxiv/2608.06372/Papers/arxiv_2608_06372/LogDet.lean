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
public import Papers.arxiv_2608_06372.CycleExtraction
public import Papers.arxiv_2608_06372.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The Log-Determinant Generating Function for $CWR$ and $WRP$

This module formalizes the link-level squarefree matrix-power trace corollary at the end of
Section 3 and the entire Section 4 of Michał Jabłonowski, *Squarefree Matrix Formulas for the CWR
Invariant of Alternating Knots and Links* (`arXiv:2608.06372`,
`p19_grmat_17d.tex`, lines 897–1128):

1. **Link-level squarefree trace formula and vertex-ordering independence**:
   Connects the $CWR$ invariant on `AlternatingLink` with squarefree trace extraction on the
   consolidated black and white Tait weighted adjacency matrices for all $k \ge 3$ (both in
   cleared-denominator form over $\mathbb{Z}[w, r]$ and in exact fraction form over
   $\mathbb{Q}[w, r]$), and establishes independence of any `Fin nB` / `Fin nW` vertex ordering.
2. **Vertex-marked formal log-determinant series and trace expansion**:
   Defines $\Lambda_M(t, x) = -\log\det(I - t X M)$ (`logDetSeries M`) in
   `(MvPolynomial V R)⟦t⟧` over any $\mathbb{Q}$-algebra `R`, verifies that $\det(I - t X M)$
   has constant term $1$ in $t$ over any commutative ring, proves the formal trace expansion
   $\Lambda_M(t, x) = \sum_{k \ge 1} \frac{t^k}{k} \mathrm{tr}((X M)^k)$, and defines the
   coefficientwise linear squarefree extraction map `squarefreePowerSeries`.
3. **Squarefree log-determinant generating polynomial**:
   Defines `cycleGeneratingPoly G wg` in `Polynomial R` with unconditional degree bound
   `natDegree ≤ Fintype.card V` (valid for all finite vertex types including $|V| < 2$), and
   proves $\mathrm{sq}(\Lambda_M(t, x)) = (\sum_{e \in E(G)} \mathrm{wg}(e)^2) t^2 +
   2 \sum_{k \ge 3} C_k(M) t^k$ for $M = \mathrm{weightedAdjMatrix}\ G\ \mathrm{wg}$ under
   standard Lean axioms.
4. **Link-level $CWR$ determination, $WRP$ evaluation at $t = 1$, and $x_i = 1$ specialization**:
   Defines `blackLogDetPoly`, `whiteLogDetPoly`, `blackSquarefreeLogDetSeries`, and
   `whiteSquarefreeLogDetSeries`, proves exact $1/2$-coefficient recovery of $CWR_k(L)$ for
   $k \ge 3$, recovery of $CWR_2(L)$ via `evenExpHalf`, complete determination of `cwr` and
   `cwrTrimmed` by the pair of squarefree log-determinant series, recovery of $WRP(L)$ by
   evaluating at $t = 1$, specialization $x_i = 1$ before squarefree extraction to
   $-\log\det(I - t M) = \sum_{k \ge 1} \frac{t^k}{k} \mathrm{tr}(M^k)$, and explicit polynomial
   evaluations on the right-handed trefoil. Matrix, graph, and power-series identities hold under
   standard Lean axioms; link-level corollaries on `AlternatingLink` inherit the Reidemeister
   invariance megatheorem `PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_eq_of_reidemeisterEquiv`
   via `Defs.lean`.

## Main declarations

* `Papers.arxiv_2608_06372.two_mul_cwr_eq_squarefreeExtract_trace_of_presents`,
  `Papers.arxiv_2608_06372.cwrRat_eq_div_two_mul_squarefreeExtract_trace_of_presents`,
  `Papers.arxiv_2608_06372.cwrRat_eq_div_two_mul_squarefreeExtract_trace_fin_of_presents`.
* `Papers.arxiv_2608_06372.logDetSeries`,
  `Papers.arxiv_2608_06372.logDetSeries_eq_neg_logOf_det`,
  `Papers.arxiv_2608_06372.constantCoeff_det_one_sub_eq_one`,
  `Papers.arxiv_2608_06372.logDetSeries_eq_traceGeneratingSeries`,
  `Papers.arxiv_2608_06372.coeff_logDetSeries`,
  `Papers.arxiv_2608_06372.squarefreePowerSeries`.
* `Papers.arxiv_2608_06372.cycleGeneratingPoly`,
  `Papers.arxiv_2608_06372.cycleGeneratingPoly_natDegree_le`,
  `Papers.arxiv_2608_06372.squarefreePowerSeries_logDetSeries_eq_coe_cycleGeneratingPoly`,
  `Papers.arxiv_2608_06372.squarefreePowerSeries_logDetSeries_map_eq_coe_map_cycleGeneratingPoly`.
* `Papers.arxiv_2608_06372.blackLogDetPoly`, `Papers.arxiv_2608_06372.whiteLogDetPoly`,
  `Papers.arxiv_2608_06372.blackSquarefreeLogDetSeries`,
  `Papers.arxiv_2608_06372.whiteSquarefreeLogDetSeries`,
  `Papers.arxiv_2608_06372.cwrRat_eq_half_coeff_squarefree_logDet`,
  `Papers.arxiv_2608_06372.evenExpHalf_coeff_two_squarefree_logDet`,
  `Papers.arxiv_2608_06372.cwr_eq_of_squarefree_logDet_eq`,
  `Papers.arxiv_2608_06372.cwrTrimmed_eq_iff_squarefree_logDet_eq`.
* `Papers.arxiv_2608_06372.eval_one_blackLogDetPoly`,
  `Papers.arxiv_2608_06372.eval_one_whiteLogDetPoly`,
  `Papers.arxiv_2608_06372.wrp_eq_eval_one_logDetPoly_of_presents`,
  `Papers.arxiv_2608_06372.eval_one_logDetSeries_eq_neg_logOf_charpolyRev`,
  `Papers.arxiv_2608_06372.blackLogDetPoly_rightHandedTrefoilPDCode`,
  `Papers.arxiv_2608_06372.whiteLogDetPoly_rightHandedTrefoilPDCode`.

## Source correspondence

Corresponds to `p19_grmat_17d.tex` (`arXiv:2608.06372`):
* Corollary 3.5 (`\label{cor:cwrk-sq}`, lines 897–917) and Remark 2.9 (`\label{rem:vertex-order}`,
  lines 658–674): `two_mul_cbLink_eq_squarefreeExtract_trace_of_presents`,
  `two_mul_cwLink_eq_squarefreeExtract_trace_of_presents`,
  `two_mul_cwr_eq_squarefreeExtract_trace_of_presents`,
  `cwrRat_eq_div_two_mul_squarefreeExtract_trace_of_presents`,
  `cwrRat_eq_div_two_mul_squarefreeExtract_trace_map_of_presents`,
  `squarefreeExtract_trace_blackWeightedAdjMatrix_fin_eq`,
  `squarefreeExtract_trace_whiteWeightedAdjMatrix_fin_eq`,
  `two_mul_cwr_eq_squarefreeExtract_trace_fin_of_presents`,
  `cwrRat_eq_div_two_mul_squarefreeExtract_trace_fin_of_presents`.
* Definition 4.1 (`\label{def:lambda}`, lines 962–972): `logDetSeries`, `logDetSeries_def`,
  `logDetSeries_eq_neg_logOf_det`, `coeff_zero_det_one_sub_vertexVarMatrix_mul`,
  `constantCoeff_det_one_sub_eq_one`, `constantCoeff_logDetSeries`.
* Lemma 4.2 (`\label{lem:logdet-trace}`, lines 974–997): `logDetSeries_eq_traceGeneratingSeries`,
  `coeff_logDetSeries_zero`, `coeff_logDetSeries`, `coeff_logDetSeries_of_one_le`,
  `derivative_logDetSeries`.
* Coefficientwise power-series squarefree extraction (lines 999–1003): `squarefreePowerSeries`,
  `squarefreePowerSeries_def`, `coeff_squarefreePowerSeries`.
* Theorem 4.3 (`\label{thm:logdet-main}`, lines 1004–1034): `cycleGeneratingPoly`,
  `cycleGeneratingPoly_natDegree_le`,
  `squarefreePowerSeries_logDetSeries_eq_coe_cycleGeneratingPoly`,
  `squarefreePowerSeries_logDetSeries_map_eq_coe_map_cycleGeneratingPoly`,
  `coeff_squarefreePowerSeries_logDetSeries_zero`,
  `coeff_squarefreePowerSeries_logDetSeries_one`,
  `coeff_squarefreePowerSeries_logDetSeries_two`,
  `coeff_squarefreePowerSeries_logDetSeries_of_three_le`,
  `coeff_squarefreePowerSeries_logDetSeries_eq_zero_of_card_lt`.
* Corollary 4.5 (`\label{cor:cwr-logdet}`, lines 1056–1081): `blackLogDetPoly`, `whiteLogDetPoly`,
  `blackSquarefreeLogDetSeries`, `whiteSquarefreeLogDetSeries`,
  `cwrRat_eq_half_coeff_squarefree_logDet`, `evenExpHalf_coeff_two_squarefree_logDet`,
  `cwr_eq_of_squarefree_logDet_eq`, `cwrTrimmed_eq_of_squarefree_logDet_eq`,
  `cwrTrimmed_eq_iff_squarefree_logDet_eq`.
* Corollary 4.6 (`\label{cor:wrp}`, lines 1083–1106): `eval_one_blackLogDetPoly`,
  `eval_one_whiteLogDetPoly`, `wrpSet_eq_eval_one_logDetPoly`,
  `wrp_eq_eval_one_logDetPoly_of_presents`.
* Remark 4.7 (`\label{rem:role-of-x}`, lines 1108–1127):
  `eval_one_logDetSeries_eq_traceGeneratingSeries`,
  `eval_one_logDetSeries_eq_neg_logOf_charpolyRev`,
  `eval_one_logDetSeries_eq_neg_logOf_det`, `coeff_eval_one_logDetSeries`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_06372

open scoped Matrix PowerSeries
open SimpleGraph TauCeti KnotTheory

/-! ### 1. Link-Level Squarefree Trace Formula and Vertex-Ordering Independence -/

section LinkSquarefreeTrace

/-- Applying a ring homomorphism `φ : R →+* S` entrywise to `M` transports
`vertexVarMatrix * M.map C` via `MvPolynomial.map φ`. -/
theorem vertexVarMatrix_mul_map_ringHom {V R S : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] [CommSemiring S] (φ : R →+* S) (M : Matrix V V R) :
    vertexVarMatrix V S * (M.map φ).map MvPolynomial.C =
      (vertexVarMatrix V R * M.map MvPolynomial.C).map (MvPolynomial.map φ) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.map_apply, vertexVarMatrix_mul_map_apply, vertexVarMatrix_mul_map_apply,
    Matrix.map_apply, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]

/-- Applying `φ : R →+* S` entrywise to `M` transports the trace of `(X M)^k` via
`MvPolynomial.map φ`. -/
theorem trace_vertexVarMatrix_mul_map_pow {V R S : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] [CommSemiring S] (φ : R →+* S) (M : Matrix V V R) (k : ℕ) :
    ((vertexVarMatrix V S * (M.map φ).map MvPolynomial.C) ^ k).trace =
      MvPolynomial.map φ (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ k).trace) := by
  let ψ : MvPolynomial V R →+* MvPolynomial V S := MvPolynomial.map φ
  have hpow : ∀ m : ℕ,
      (vertexVarMatrix V S * (M.map φ).map MvPolynomial.C) ^ m =
        ((vertexVarMatrix V R * M.map MvPolynomial.C) ^ m).map ψ := by
    intro m
    rw [vertexVarMatrix_mul_map_ringHom φ M]
    induction m with
    | zero =>
      refine Matrix.ext fun i j ↦ ?_
      simp [Matrix.one_apply, ψ]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      exact ((RingHom.mapMatrix ψ).map_mul _ _).symm
  rw [hpow k, Matrix.trace, Matrix.trace, map_sum]
  rfl

/-- `squarefreeExtract` of $\mathrm{tr}((X M)^k)$ commutes with applying any ring homomorphism
`φ : R →+* S` to the entries of `M`. -/
theorem squarefreeExtract_trace_vertexVarMatrix_mul_map_pow {V R S : Type*} [Fintype V]
    [DecidableEq V] [CommSemiring R] [CommSemiring S] (φ : R →+* S) (M : Matrix V V R)
    (k : ℕ) :
    squarefreeExtract
        (((vertexVarMatrix V S * (M.map φ).map MvPolynomial.C) ^ k).trace) =
      φ (squarefreeExtract
        (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ k).trace)) := by
  rw [trace_vertexVarMatrix_mul_map_pow, squarefreeExtract_map]

/-- Integral squarefree trace formula for $2 k \, CB_k(L; w, r)$ on any diagram `D` presenting
`L` (`3 ≤ k`). -/
theorem two_mul_cbLink_eq_squarefreeExtract_trace_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    {k : ℕ} (hk : 3 ≤ k) :
    (2 * (k : MvPolynomial (Fin 2) ℤ)) * cbLink L k =
      squarefreeExtract
        (((vertexVarMatrix (D.toPDCode.BlackFace hAlt) (MvPolynomial (Fin 2) ℤ) *
          (D.blackWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ k).trace) := by
  rw [cbLink_eq_cbPoly_of_presents hDL hAlt k,
    two_mul_cbPoly_eq_squarefreeExtract_trace D hAlt hk]

/-- Integral squarefree trace formula for $2 k \, CW_k(L; w, r)$ on any diagram `D` presenting
`L` (`3 ≤ k`). -/
theorem two_mul_cwLink_eq_squarefreeExtract_trace_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    {k : ℕ} (hk : 3 ≤ k) :
    (2 * (k : MvPolynomial (Fin 2) ℤ)) * cwLink L k =
      squarefreeExtract
        (((vertexVarMatrix (D.toPDCode.WhiteFace hAlt) (MvPolynomial (Fin 2) ℤ) *
          (D.whiteWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ k).trace) := by
  rw [cwLink_eq_cwPoly_of_presents hDL hAlt k,
    two_mul_cwPoly_eq_squarefreeExtract_trace D hAlt hk]

/-- **Integral link-level squarefree matrix-power trace formula** in $\mathbb{Z}[w, r]$: for any
oriented non-split alternating link `L`, any presenting diagram `D`, and every `3 ≤ k`,
$(2 k \, CB_k(L), 2 k \, CW_k(L)) = (\mathrm{sq}(\mathrm{tr}((X_B \overline{A}_B)^k)),
\mathrm{sq}(\mathrm{tr}((X_W \overline{A}_W)^k)))$. -/
theorem two_mul_cwr_eq_squarefreeExtract_trace_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    {k : ℕ} (hk : 3 ≤ k) :
    ((2 * (k : MvPolynomial (Fin 2) ℤ)) * cbLink L k,
      (2 * (k : MvPolynomial (Fin 2) ℤ)) * cwLink L k) =
      (squarefreeExtract
          (((vertexVarMatrix (D.toPDCode.BlackFace hAlt) (MvPolynomial (Fin 2) ℤ) *
            (D.blackWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ k).trace),
        squarefreeExtract
          (((vertexVarMatrix (D.toPDCode.WhiteFace hAlt) (MvPolynomial (Fin 2) ℤ) *
            (D.whiteWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ k).trace)) := by
  rw [two_mul_cbLink_eq_squarefreeExtract_trace_of_presents hDL hAlt hk,
    two_mul_cwLink_eq_squarefreeExtract_trace_of_presents hDL hAlt hk]

/-- **Exact rational link-level squarefree matrix-power trace formula** in $\mathbb{Q}[w, r]$:
for any oriented non-split alternating link `L`, any presenting diagram `D`, and every `3 ≤ k`,
$CWR_k(L) = (\frac{1}{2k} \mathrm{sq}(\mathrm{tr}((X_B \overline{A}_B)^k)),
\frac{1}{2k} \mathrm{sq}(\mathrm{tr}((X_W \overline{A}_W)^k)))$. -/
theorem cwrRat_eq_div_two_mul_squarefreeExtract_trace_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    {k : ℕ} (hk : 3 ≤ k) :
    cwrRat L k =
      ((1 / (2 * (k : ℚ)) : ℚ) • polyIntToRat
          (squarefreeExtract
            (((vertexVarMatrix (D.toPDCode.BlackFace hAlt) (MvPolynomial (Fin 2) ℤ) *
              (D.blackWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ k).trace)),
        (1 / (2 * (k : ℚ)) : ℚ) • polyIntToRat
          (squarefreeExtract
            (((vertexVarMatrix (D.toPDCode.WhiteFace hAlt) (MvPolynomial (Fin 2) ℤ) *
              (D.whiteWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ k).trace))) := by
  rw [cwrRat_def, cbLinkRat_eq_of_presents hDL hAlt k, cwLinkRat_eq_of_presents hDL hAlt k,
    polyIntToRat_def, map_rat_cbPoly_eq_C_div_mul_squarefreeExtract_trace D hAlt hk,
    map_rat_cwPoly_eq_C_div_mul_squarefreeExtract_trace D hAlt hk,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]

/-- Rational-matrix form of `cwrRat_eq_div_two_mul_squarefreeExtract_trace_of_presents`, computing
`squarefreeExtract` directly over $\mathbb{Q}[w, r]$ on `(D.blackWeightedAdjMatrix hAlt).map
polyIntToRat` and `(D.whiteWeightedAdjMatrix hAlt).map polyIntToRat`. -/
theorem cwrRat_eq_div_two_mul_squarefreeExtract_trace_map_of_presents {n : ℕ}
    {D : OrientedPDCode n} {L : AlternatingLink} (hDL : AlternatingLink.Presents D L)
    (hAlt : D.toPDCode.IsAlternating) {k : ℕ} (hk : 3 ≤ k) :
    cwrRat L k =
      ((1 / (2 * (k : ℚ)) : ℚ) •
          squarefreeExtract
            (((vertexVarMatrix (D.toPDCode.BlackFace hAlt) (MvPolynomial (Fin 2) ℚ) *
              ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat).map MvPolynomial.C) ^ k).trace),
        (1 / (2 * (k : ℚ)) : ℚ) •
          squarefreeExtract
            (((vertexVarMatrix (D.toPDCode.WhiteFace hAlt) (MvPolynomial (Fin 2) ℚ) *
              ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat).map
                MvPolynomial.C) ^ k).trace)) := by
  rw [cwrRat_eq_div_two_mul_squarefreeExtract_trace_of_presents hDL hAlt hk,
    squarefreeExtract_trace_vertexVarMatrix_mul_map_pow polyIntToRat,
    squarefreeExtract_trace_vertexVarMatrix_mul_map_pow polyIntToRat]

/-- Vertex-ordering independence on `Fin nB` for the black Tait matrix: for any bijection
`eB : Fin nB ≃ D.toPDCode.BlackFace hAlt` and any `k : ℕ`, indexing rows, columns, and vertex
variables by `Fin nB` leaves `squarefreeExtract` of $\mathrm{tr}((X_B \overline{A}_B)^k)$
unchanged. -/
theorem squarefreeExtract_trace_blackWeightedAdjMatrix_fin_eq {n nB : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (eB : Fin nB ≃ D.toPDCode.BlackFace hAlt) (k : ℕ) :
    squarefreeExtract
        (((vertexVarMatrix (Fin nB) (MvPolynomial (Fin 2) ℤ) *
          ((D.blackWeightedAdjMatrix hAlt).submatrix eB eB).map MvPolynomial.C) ^ k).trace) =
      squarefreeExtract
        (((vertexVarMatrix (D.toPDCode.BlackFace hAlt) (MvPolynomial (Fin 2) ℤ) *
          (D.blackWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ k).trace) :=
  squarefreeExtract_trace_vertexVarMatrix_mul_submatrix_pow eB.symm
    (D.blackWeightedAdjMatrix hAlt) k

/-- Vertex-ordering independence on `Fin nW` for the white Tait matrix: for any bijection
`eW : Fin nW ≃ D.toPDCode.WhiteFace hAlt` and any `k : ℕ`, indexing rows, columns, and vertex
variables by `Fin nW` leaves `squarefreeExtract` of $\mathrm{tr}((X_W \overline{A}_W)^k)$
unchanged. -/
theorem squarefreeExtract_trace_whiteWeightedAdjMatrix_fin_eq {n nW : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) (eW : Fin nW ≃ D.toPDCode.WhiteFace hAlt) (k : ℕ) :
    squarefreeExtract
        (((vertexVarMatrix (Fin nW) (MvPolynomial (Fin 2) ℤ) *
          ((D.whiteWeightedAdjMatrix hAlt).submatrix eW eW).map MvPolynomial.C) ^ k).trace) =
      squarefreeExtract
        (((vertexVarMatrix (D.toPDCode.WhiteFace hAlt) (MvPolynomial (Fin 2) ℤ) *
          (D.whiteWeightedAdjMatrix hAlt).map MvPolynomial.C) ^ k).trace) :=
  squarefreeExtract_trace_vertexVarMatrix_mul_submatrix_pow eW.symm
    (D.whiteWeightedAdjMatrix hAlt) k

/-- `Fin nB` / `Fin nW`-indexed integral squarefree trace formula for $CWR_k(L)$ (`3 ≤ k`),
independent of the chosen vertex enumerations `eB` and `eW`. -/
theorem two_mul_cwr_eq_squarefreeExtract_trace_fin_of_presents {n nB nW : ℕ}
    {D : OrientedPDCode n} {L : AlternatingLink} (hDL : AlternatingLink.Presents D L)
    (hAlt : D.toPDCode.IsAlternating) (eB : Fin nB ≃ D.toPDCode.BlackFace hAlt)
    (eW : Fin nW ≃ D.toPDCode.WhiteFace hAlt) {k : ℕ} (hk : 3 ≤ k) :
    ((2 * (k : MvPolynomial (Fin 2) ℤ)) * cbLink L k,
      (2 * (k : MvPolynomial (Fin 2) ℤ)) * cwLink L k) =
      (squarefreeExtract
          (((vertexVarMatrix (Fin nB) (MvPolynomial (Fin 2) ℤ) *
            ((D.blackWeightedAdjMatrix hAlt).submatrix eB eB).map MvPolynomial.C) ^ k).trace),
        squarefreeExtract
          (((vertexVarMatrix (Fin nW) (MvPolynomial (Fin 2) ℤ) *
            ((D.whiteWeightedAdjMatrix hAlt).submatrix eW eW).map MvPolynomial.C) ^ k).trace)) := by
  rw [squarefreeExtract_trace_blackWeightedAdjMatrix_fin_eq D hAlt eB k,
    squarefreeExtract_trace_whiteWeightedAdjMatrix_fin_eq D hAlt eW k,
    two_mul_cwr_eq_squarefreeExtract_trace_of_presents hDL hAlt hk]

/-- `Fin nB` / `Fin nW`-indexed rational squarefree trace formula for $CWR_k(L)$ (`3 ≤ k`),
independent of the chosen vertex enumerations `eB` and `eW`. -/
theorem cwrRat_eq_div_two_mul_squarefreeExtract_trace_fin_of_presents {n nB nW : ℕ}
    {D : OrientedPDCode n} {L : AlternatingLink} (hDL : AlternatingLink.Presents D L)
    (hAlt : D.toPDCode.IsAlternating) (eB : Fin nB ≃ D.toPDCode.BlackFace hAlt)
    (eW : Fin nW ≃ D.toPDCode.WhiteFace hAlt) {k : ℕ} (hk : 3 ≤ k) :
    cwrRat L k =
      ((1 / (2 * (k : ℚ)) : ℚ) • polyIntToRat
          (squarefreeExtract
            (((vertexVarMatrix (Fin nB) (MvPolynomial (Fin 2) ℤ) *
              ((D.blackWeightedAdjMatrix hAlt).submatrix eB eB).map MvPolynomial.C) ^ k).trace)),
        (1 / (2 * (k : ℚ)) : ℚ) • polyIntToRat
          (squarefreeExtract
            (((vertexVarMatrix (Fin nW) (MvPolynomial (Fin 2) ℤ) *
              ((D.whiteWeightedAdjMatrix hAlt).submatrix eW eW).map
                MvPolynomial.C) ^ k).trace))) := by
  rw [squarefreeExtract_trace_blackWeightedAdjMatrix_fin_eq D hAlt eB k,
    squarefreeExtract_trace_whiteWeightedAdjMatrix_fin_eq D hAlt eW k,
    cwrRat_eq_div_two_mul_squarefreeExtract_trace_of_presents hDL hAlt hk]

end LinkSquarefreeTrace

/-! ### 2. Vertex-Marked Log-Determinant Series and Coefficientwise Squarefree Extraction -/

section LogDetAndSquarefreeSeries

/-- Over any commutative ring `R`, the polynomial $\det(I - t X M) \in R[x][t]$ has constant term
`1` at $t = 0$. -/
theorem coeff_zero_det_one_sub_vertexVarMatrix_mul {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) :
    ((1 : Matrix V V (Polynomial (MvPolynomial V R))) -
        (Polynomial.X : Polynomial (MvPolynomial V R)) •
          (vertexVarMatrix V R * M.map MvPolynomial.C).map Polynomial.C).det.coeff 0 = 1 := by
  rw [Matrix.det_one_sub_X_smul_map_C]
  exact (vertexVarMatrix V R * M.map MvPolynomial.C).coeff_charpolyRev_zero

/-- Coerced to a formal power series in $t$, $\det(I - t X M)$ has constant coefficient `1` over
any commutative ring `R` (ensuring `PowerSeries.logOf` acts on $1 + t R[x]⟦t⟧$). -/
theorem constantCoeff_det_one_sub_eq_one {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) :
    PowerSeries.constantCoeff
      ((((1 : Matrix V V (Polynomial (MvPolynomial V R))) -
          (Polynomial.X : Polynomial (MvPolynomial V R)) •
            (vertexVarMatrix V R * M.map MvPolynomial.C).map Polynomial.C).det :
        Polynomial (MvPolynomial V R)) : PowerSeries (MvPolynomial V R)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  exact coeff_zero_det_one_sub_vertexVarMatrix_mul M

/-- Vertex-marked formal log-determinant generating series
$\Lambda_M(t, x) = -\log\det(I - t X M) \in (R[x_v])⟦t⟧$ over any $\mathbb{Q}$-algebra `R`. -/
noncomputable def logDetSeries {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) : PowerSeries (MvPolynomial V R) :=
  -PowerSeries.logOf
    (((vertexVarMatrix V R * M.map MvPolynomial.C).charpolyRev :
      Polynomial (MvPolynomial V R)) : PowerSeries (MvPolynomial V R))

/-- Definitional formula for `logDetSeries`. -/
theorem logDetSeries_def {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) :
    logDetSeries M =
      -PowerSeries.logOf
        (((vertexVarMatrix V R * M.map MvPolynomial.C).charpolyRev :
          Polynomial (MvPolynomial V R)) : PowerSeries (MvPolynomial V R)) := by
  rfl

/-- Explicit determinant form $\Lambda_M(t, x) = -\log\det(I - t X M)$ of `logDetSeries`. -/
theorem logDetSeries_eq_neg_logOf_det {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) :
    logDetSeries M =
      -PowerSeries.logOf
        ((((1 : Matrix V V (Polynomial (MvPolynomial V R))) -
            (Polynomial.X : Polynomial (MvPolynomial V R)) •
              (vertexVarMatrix V R * M.map MvPolynomial.C).map Polynomial.C).det :
          Polynomial (MvPolynomial V R)) : PowerSeries (MvPolynomial V R)) := by
  rw [logDetSeries_def, Matrix.det_one_sub_X_smul_map_C]

/-- **Trace expansion of the log-determinant series**:
$\Lambda_M(t, x) = \sum_{k \ge 1} \frac{t^k}{k} \mathrm{tr}((X M)^k)$. -/
theorem logDetSeries_eq_traceGeneratingSeries {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) :
    logDetSeries M = (vertexVarMatrix V R * M.map MvPolynomial.C).traceGeneratingSeries := by
  rw [logDetSeries_def, Matrix.neg_logOf_charpolyRev]

/-- The formal power series `logDetSeries M` has zero constant coefficient in $t$. -/
@[simp]
theorem constantCoeff_logDetSeries {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) :
    PowerSeries.constantCoeff (logDetSeries M) = 0 := by
  rw [logDetSeries_eq_traceGeneratingSeries, Matrix.constantCoeff_traceGeneratingSeries]

/-- At $k = 0$, the coefficient of $t^0$ in `logDetSeries M` vanishes. -/
@[simp]
theorem coeff_logDetSeries_zero {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) :
    PowerSeries.coeff 0 (logDetSeries M) = 0 := by
  rw [logDetSeries_def, Matrix.coeff_neg_logOf_charpolyRev_zero]

/-- For `k ≠ 0` (`k ≥ 1`), the coefficient of $t^k$ in `logDetSeries M` equals
$\frac{1}{k} \mathrm{tr}((X M)^k)$. -/
theorem coeff_logDetSeries {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.coeff k (logDetSeries M) =
      (1 / (k : ℚ) : ℚ) • ((vertexVarMatrix V R * M.map MvPolynomial.C) ^ k).trace := by
  rw [logDetSeries_eq_traceGeneratingSeries,
    Matrix.coeff_traceGeneratingSeries_of_one_le _ (Nat.one_le_iff_ne_zero.mpr hk),
    Algebra.smul_def]

/-- `1 ≤ k` form of `coeff_logDetSeries`. -/
theorem coeff_logDetSeries_of_one_le {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k (logDetSeries M) =
      (1 / (k : ℚ) : ℚ) • ((vertexVarMatrix V R * M.map MvPolynomial.C) ^ k).trace :=
  coeff_logDetSeries M (Nat.ne_of_gt hk)

/-- Formal $t$-derivative of `logDetSeries M`:
$\frac{d}{dt} \Lambda_M(t, x) = \sum_{j \ge 0} t^j \mathrm{tr}((X M)^{j + 1})$. -/
theorem derivative_logDetSeries {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) :
    d⁄dX (logDetSeries M) =
      PowerSeries.mk fun j ↦
        ((vertexVarMatrix V R * M.map MvPolynomial.C) ^ (j + 1)).trace := by
  rw [logDetSeries_eq_traceGeneratingSeries, Matrix.derivative_traceGeneratingSeries]

/-- Under simultaneous vertex relabelling `e : V₁ ≃ V₂`, `logDetSeries` transports coefficientwise
along `MvPolynomial.rename e`. -/
theorem logDetSeries_submatrix {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [CommRing R] [Algebra ℚ R] (e : V₁ ≃ V₂)
    (M : Matrix V₁ V₁ R) :
    logDetSeries (M.submatrix e.symm e.symm) =
      PowerSeries.map (MvPolynomial.rename e).toRingHom (logDetSeries M) := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [PowerSeries.coeff_map]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [coeff_logDetSeries _ hk, coeff_logDetSeries _ hk, Algebra.smul_def, Algebra.smul_def,
      map_mul, trace_vertexVarMatrix_mul_submatrix_pow e M k]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    congr 1
    rw [IsScalarTower.algebraMap_apply ℚ R (MvPolynomial V₁ R),
      IsScalarTower.algebraMap_apply ℚ R (MvPolynomial V₂ R)]
    exact (MvPolynomial.rename_C e (algebraMap ℚ R (1 / (k : ℚ)))).symm

/-- Coefficientwise `R`-linear extension of `squarefreeExtract` from `MvPolynomial σ R` to formal
power series `PowerSeries (MvPolynomial σ R) →ₗ[R] PowerSeries R`. -/
noncomputable def squarefreePowerSeries {σ R : Type*} [CommSemiring R] :
    PowerSeries (MvPolynomial σ R) →ₗ[R] PowerSeries R where
  toFun f := PowerSeries.mk fun k ↦ squarefreeExtract (PowerSeries.coeff k f)
  map_add' f g := by
    ext k
    simp [PowerSeries.coeff_mk]
  map_smul' r f := by
    ext k
    simp [PowerSeries.coeff_mk]

/-- Definitional formula for `squarefreePowerSeries`. -/
theorem squarefreePowerSeries_def {σ R : Type*} [CommSemiring R]
    (f : PowerSeries (MvPolynomial σ R)) :
    squarefreePowerSeries f =
      PowerSeries.mk fun k ↦ squarefreeExtract (PowerSeries.coeff k f) := by
  rfl

/-- Coefficient extraction for `squarefreePowerSeries`:
`[t^k] (squarefreePowerSeries f) = squarefreeExtract ([t^k] f)`. -/
@[simp, grind =]
theorem coeff_squarefreePowerSeries {σ R : Type*} [CommSemiring R] (k : ℕ)
    (f : PowerSeries (MvPolynomial σ R)) :
    PowerSeries.coeff k (squarefreePowerSeries f) =
      squarefreeExtract (PowerSeries.coeff k f) := by
  rw [squarefreePowerSeries_def, PowerSeries.coeff_mk]

/-- Constant coefficient of `squarefreePowerSeries f`. -/
@[simp]
theorem constantCoeff_squarefreePowerSeries {σ R : Type*} [CommSemiring R]
    (f : PowerSeries (MvPolynomial σ R)) :
    PowerSeries.constantCoeff (squarefreePowerSeries f) =
      squarefreeExtract (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_squarefreePowerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- `squarefreePowerSeries` commutes with base-ring homomorphisms `φ : R →+* S`. -/
theorem map_squarefreePowerSeries {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : PowerSeries (MvPolynomial σ R)) :
    PowerSeries.map φ (squarefreePowerSeries f) =
      squarefreePowerSeries (PowerSeries.map (MvPolynomial.map φ) f) := by
  ext k
  rw [PowerSeries.coeff_map, coeff_squarefreePowerSeries, coeff_squarefreePowerSeries,
    PowerSeries.coeff_map, squarefreeExtract_map]

/-- `squarefreePowerSeries` is invariant under injective renaming of vertex variables. -/
theorem squarefreePowerSeries_map_rename {σ τ R : Type*} [CommSemiring R] {e : σ → τ}
    (he : Function.Injective e) (f : PowerSeries (MvPolynomial σ R)) :
    squarefreePowerSeries (PowerSeries.map (MvPolynomial.rename e).toRingHom f) =
      squarefreePowerSeries f := by
  ext k
  rw [coeff_squarefreePowerSeries, coeff_squarefreePowerSeries, PowerSeries.coeff_map]
  exact squarefreeExtract_rename he (PowerSeries.coeff k f)

/-- Vertex-relabelling invariance of `squarefreePowerSeries (logDetSeries M)` under any
bijection `e : V₁ ≃ V₂`. -/
theorem squarefreePowerSeries_logDetSeries_submatrix {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [CommRing R] [Algebra ℚ R] (e : V₁ ≃ V₂)
    (M : Matrix V₁ V₁ R) :
    squarefreePowerSeries (logDetSeries (M.submatrix e.symm e.symm)) =
      squarefreePowerSeries (logDetSeries M) := by
  rw [logDetSeries_submatrix e M, squarefreePowerSeries_map_rename e.injective]

end LogDetAndSquarefreeSeries

/-! ### 3. Squarefree Log-Determinant Generating Polynomial for Weighted Simple Graphs -/

section GraphLogDetGeneratingPoly

/-- Polynomial generating function
$(\sum_{e \in E(G)} \mathrm{wg}(e)^2) t^2 + 2 \sum_{k = 3}^{|V|} C_k(M) t^k \in R[t]$
of squared edge weights and twice the simple-cycle weights of a finite simple graph `G`. -/
noncomputable def cycleGeneratingPoly {V R : Type*} [Fintype V] [CommSemiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) : Polynomial R :=
  Polynomial.monomial 2 (∑ e ∈ G.edgeFinset, wg e ^ 2) +
    ∑ k ∈ Finset.Icc 3 (Fintype.card V), Polynomial.monomial k (2 * cycleWeightSum G wg k)

/-- Definitional formula for `cycleGeneratingPoly`. -/
theorem cycleGeneratingPoly_def {V R : Type*} [Fintype V] [CommSemiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) :
    cycleGeneratingPoly G wg =
      Polynomial.monomial 2 (∑ e ∈ G.edgeFinset, wg e ^ 2) +
        ∑ k ∈ Finset.Icc 3 (Fintype.card V),
          Polynomial.monomial k (2 * cycleWeightSum G wg k) := by
  rfl

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]

private lemma eval_finset_sum_poly {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom x) f s

private lemma edgeFinset_eq_empty_of_card_lt_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V < 2) :
    G.edgeFinset = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hcard : 2 ≤ Fintype.card V := by
      have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv.ne
      rw [← hpair]
      exact Finset.card_le_univ _
    omega

/-- When `Fintype.card V < 2`, a simple loopless graph has no edges or simple cycles, so
`cycleGeneratingPoly G wg = 0`. -/
theorem cycleGeneratingPoly_eq_zero_of_card_lt_two {V R : Type*} [Fintype V]
    [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R)
    (hV : Fintype.card V < 2) :
    cycleGeneratingPoly G wg = 0 := by
  have hIcc : Finset.Icc 3 (Fintype.card V) = ∅ :=
    Finset.Icc_eq_empty (by omega)
  rw [cycleGeneratingPoly_def, edgeFinset_eq_empty_of_card_lt_two G hV, hIcc, Finset.sum_empty,
    Polynomial.monomial_zero_right, Finset.sum_empty, add_zero]

/-- **Unconditional degree bound**: for every finite vertex type `V` (including $|V| = 0$ and
$|V| = 1$), `(cycleGeneratingPoly G wg).natDegree ≤ Fintype.card V`. -/
theorem cycleGeneratingPoly_natDegree_le {V R : Type*} [Fintype V]
    [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) :
    (cycleGeneratingPoly G wg).natDegree ≤ Fintype.card V := by
  by_cases hV : Fintype.card V < 2
  · rw [cycleGeneratingPoly_eq_zero_of_card_lt_two G wg hV, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · rw [cycleGeneratingPoly_def]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
      exact (Polynomial.natDegree_monomial_le _).trans (Finset.mem_Icc.mp hk).2

/-- At $k = 0$, `(cycleGeneratingPoly G wg).coeff 0 = 0`. -/
@[simp]
theorem coeff_cycleGeneratingPoly_zero {V R : Type*} [Fintype V]
    [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) :
    (cycleGeneratingPoly G wg).coeff 0 = 0 := by
  rw [cycleGeneratingPoly_def, Polynomial.coeff_add, Polynomial.coeff_monomial, coeff_finset_sum]
  simp only [Finsupp.single_apply, OfNat.ofNat_ne_zero, ↓reduceIte, zero_add]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Polynomial.coeff_monomial]
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  simp [hk0]

/-- At $k = 1$, `(cycleGeneratingPoly G wg).coeff 1 = 0`. -/
@[simp]
theorem coeff_cycleGeneratingPoly_one {V R : Type*} [Fintype V]
    [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) :
    (cycleGeneratingPoly G wg).coeff 1 = 0 := by
  rw [cycleGeneratingPoly_def, Polynomial.coeff_add, Polynomial.coeff_monomial, coeff_finset_sum]
  simp only [Finsupp.single_apply, Nat.AtLeastTwo.ne_one, ↓reduceIte, zero_add]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Polynomial.coeff_monomial]
  have hk1 : k ≠ 1 := by have := (Finset.mem_Icc.mp hk).1; omega
  simp [hk1]

/-- At $k = 2$, `(cycleGeneratingPoly G wg).coeff 2 = ∑ e ∈ G.edgeFinset, wg e ^ 2`. -/
@[simp]
theorem coeff_cycleGeneratingPoly_two {V R : Type*} [Fintype V]
    [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) :
    (cycleGeneratingPoly G wg).coeff 2 = ∑ e ∈ G.edgeFinset, wg e ^ 2 := by
  rw [cycleGeneratingPoly_def, Polynomial.coeff_add, Polynomial.coeff_monomial, coeff_finset_sum]
  simp only [Finsupp.single_eq_same]
  suffices h0 : (∑ x ∈ Finset.Icc 3 (Fintype.card V),
      (Polynomial.monomial x (2 * cycleWeightSum G wg x)).coeff 2) = 0 by
    rw [h0, add_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Polynomial.coeff_monomial]
  have hk2 : k ≠ 2 := by have := (Finset.mem_Icc.mp hk).1; omega
  simp [hk2]

/-- For `3 ≤ k`, `(cycleGeneratingPoly G wg).coeff k = 2 * cycleWeightSum G wg k`. -/
theorem coeff_cycleGeneratingPoly_of_three_le {V R : Type*} [Fintype V]
    [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R)
    {k : ℕ} (hk : 3 ≤ k) :
    (cycleGeneratingPoly G wg).coeff k = 2 * cycleWeightSum G wg k := by
  rw [cycleGeneratingPoly_def, Polynomial.coeff_add, Polynomial.coeff_monomial, coeff_finset_sum]
  have h2k : (2 : ℕ) ≠ k := by omega
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, h2k, ↓reduceIte, zero_add,
    Finset.sum_ite_eq']
  by_cases hle : k ≤ Fintype.card V
  · have hmem : k ∈ Finset.Icc 3 (Fintype.card V) := Finset.mem_Icc.mpr ⟨hk, hle⟩
    simp [hmem]
  · have hnot : k ∉ Finset.Icc 3 (Fintype.card V) := fun hm ↦ hle (Finset.mem_Icc.mp hm).2
    rw [ite_eq_right_iff.mpr fun hm ↦ (hnot hm).elim,
      cycleWeightSum_eq_zero_of_card_lt G wg (by omega), mul_zero]

/-- Beyond `Fintype.card V`, `(cycleGeneratingPoly G wg).coeff k = 0`. -/
theorem coeff_cycleGeneratingPoly_eq_zero_of_card_lt {V R : Type*} [Fintype V]
    [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R)
    {k : ℕ} (hk : Fintype.card V < k) :
    (cycleGeneratingPoly G wg).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((cycleGeneratingPoly_natDegree_le G wg).trans_lt hk)

/-- Base-ring homomorphism compatibility for `cycleGeneratingPoly`. -/
theorem map_cycleGeneratingPoly {V R₀ R : Type*} [Fintype V]
    [CommSemiring R₀] [CommSemiring R] (φ : R₀ →+* R) (G : SimpleGraph V)
    [DecidableRel G.Adj] (wg : Sym2 V → R₀) :
    (cycleGeneratingPoly G wg).map φ = cycleGeneratingPoly G (φ ∘ wg) := by
  ext k
  rw [Polynomial.coeff_map]
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp [map_sum, map_pow]
  · rw [coeff_cycleGeneratingPoly_of_three_le G wg (by omega),
      coeff_cycleGeneratingPoly_of_three_le G (φ ∘ wg) (by omega),
      map_mul, map_ofNat, map_cycleWeightSum]

/-- Because $\mathrm{tr}((X M)^k)$ is homogeneous of degree `k` in `Fintype.card V` vertex
variables while every squarefree monomial has degree at most `Fintype.card V`, its squarefree
extraction vanishes for all `k > Fintype.card V`. -/
theorem squarefreeExtract_trace_vertexVarMatrix_mul_pow_eq_zero_of_card_lt {V R : Type*}
    [Fintype V] [DecidableEq V] [CommSemiring R] (M : Matrix V V R) {k : ℕ}
    (hk : Fintype.card V < k) :
    squarefreeExtract (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ k).trace) = 0 :=
  squarefreeExtract_eq_zero_of_isHomogeneous_of_card_lt
    (isHomogeneous_trace_vertexVarMatrix_mul_pow M k) hk

private lemma squarefreeExtract_rat_smul {σ R : Type*} [CommRing R] [Algebra ℚ R] (q : ℚ)
    (P : MvPolynomial σ R) :
    squarefreeExtract (q • P) = q • squarefreeExtract P := by
  rw [Algebra.smul_def, Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℚ R (MvPolynomial σ R), MvPolynomial.algebraMap_eq,
    squarefreeExtract_C_mul]

/-- For any matrix `M` over a $\mathbb{Q}$-algebra and `Fintype.card V < k`, the `k`-th
coefficient of `squarefreePowerSeries (logDetSeries M)` vanishes. -/
theorem coeff_squarefreePowerSeries_logDetSeries_eq_zero_of_card_lt {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [Algebra ℚ R] (M : Matrix V V R) {k : ℕ}
    (hk : Fintype.card V < k) :
    PowerSeries.coeff k (squarefreePowerSeries (logDetSeries M)) = 0 := by
  have hk0 : k ≠ 0 := by omega
  rw [coeff_squarefreePowerSeries, coeff_logDetSeries M hk0, squarefreeExtract_rat_smul,
    squarefreeExtract_trace_vertexVarMatrix_mul_pow_eq_zero_of_card_lt M hk, smul_zero]

/-- At $k = 0$, `[t^0] (squarefreePowerSeries (logDetSeries M)) = 0`. -/
theorem coeff_squarefreePowerSeries_logDetSeries_zero {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) :
    PowerSeries.coeff 0 (squarefreePowerSeries (logDetSeries M)) = 0 := by
  simp

/-- At $k = 1$, `[t^1] (squarefreePowerSeries (logDetSeries (weightedAdjMatrix G wg))) = 0`. -/
theorem coeff_squarefreePowerSeries_logDetSeries_one {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) :
    PowerSeries.coeff 1 (squarefreePowerSeries (logDetSeries (weightedAdjMatrix G wg))) = 0 := by
  rw [coeff_squarefreePowerSeries, coeff_logDetSeries _ one_ne_zero, pow_one,
    trace_vertexVarMatrix_mul_weightedAdjMatrix_eq_zero, smul_zero, squarefreeExtract_zero]

/-- At $k = 2$, `[t^2] (squarefreePowerSeries (logDetSeries (weightedAdjMatrix G wg)))` equals
`∑ e ∈ G.edgeFinset, wg e ^ 2`. -/
theorem coeff_squarefreePowerSeries_logDetSeries_two {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) :
    PowerSeries.coeff 2 (squarefreePowerSeries (logDetSeries (weightedAdjMatrix G wg))) =
      ∑ e ∈ G.edgeFinset, wg e ^ 2 := by
  rw [coeff_squarefreePowerSeries, coeff_logDetSeries _ (by decide : (2 : ℕ) ≠ 0),
    squarefreeExtract_rat_smul,
    squarefreeExtract_trace_vertexVarMatrix_mul_two_weightedAdjMatrix, Algebra.smul_def,
    ← mul_assoc]
  have h2 : algebraMap ℚ R (1 / ((2 : ℕ) : ℚ)) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  rw [h2, one_mul]

/-- For `3 ≤ k`, `[t^k] (squarefreePowerSeries (logDetSeries (weightedAdjMatrix G wg)))` equals
`2 * cycleWeightSum G wg k`. -/
theorem coeff_squarefreePowerSeries_logDetSeries_of_three_le {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [Algebra ℚ R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wg : Sym2 V → R) {k : ℕ} (hk : 3 ≤ k) :
    PowerSeries.coeff k (squarefreePowerSeries (logDetSeries (weightedAdjMatrix G wg))) =
      2 * cycleWeightSum G wg k := by
  have hk0 : k ≠ 0 := by omega
  rw [coeff_squarefreePowerSeries, coeff_logDetSeries _ hk0, squarefreeExtract_rat_smul,
    ← two_mul_cycleWeightSum_eq_squarefreeExtract G wg hk, Algebra.smul_def, ← mul_assoc]
  have hcancel : algebraMap ℚ R (1 / (k : ℚ)) * (2 * (k : R)) = 2 := by
    rw [← map_natCast (algebraMap ℚ R) k, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul, ← map_mul]
    have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    have hq : (1 / (k : ℚ)) * (2 * (k : ℚ)) = 2 := by
      field_simp [hkq]
    rw [hq]
  rw [hcancel]

/-- **Main squarefree log-determinant generating function theorem**: for the weighted adjacency
matrix $M = \mathrm{weightedAdjMatrix}\ G\ \mathrm{wg}$ of any finite simple loopless graph `G`
over a $\mathbb{Q}$-algebra `R`,
$\mathrm{sq}(-\log\det(I - t X M)) = (\sum_{e \in E(G)} \mathrm{wg}(e)^2) t^2 +
2 \sum_{k = 3}^{|V|} C_k(M) t^k$. -/
theorem squarefreePowerSeries_logDetSeries_eq_coe_cycleGeneratingPoly {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [Algebra ℚ R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wg : Sym2 V → R) :
    squarefreePowerSeries (logDetSeries (weightedAdjMatrix G wg)) =
      ((cycleGeneratingPoly G wg : Polynomial R) : PowerSeries R) := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [Polynomial.coeff_coe]
  rcases k with _ | _ | _ | k
  · rw [coeff_squarefreePowerSeries_logDetSeries_zero, coeff_cycleGeneratingPoly_zero]
  · rw [coeff_squarefreePowerSeries_logDetSeries_one, coeff_cycleGeneratingPoly_one]
  · rw [coeff_squarefreePowerSeries_logDetSeries_two, coeff_cycleGeneratingPoly_two]
  · rw [coeff_squarefreePowerSeries_logDetSeries_of_three_le G wg (by omega),
      coeff_cycleGeneratingPoly_of_three_le G wg (by omega)]

/-- Integral-to-rational bridge for `squarefreePowerSeries (logDetSeries ...)`: when edge weights
`wg : Sym2 V → R₀` lie in an arbitrary commutative semiring `R₀` (such as $\mathbb{Z}[w, r]$)
mapped into a $\mathbb{Q}$-algebra `R` via `φ : R₀ →+* R`, the squarefree log-determinant series
equals the coercion of `(cycleGeneratingPoly G wg).map φ`, whose coefficients come from the
integral polynomial `cycleGeneratingPoly G wg ∈ R₀[t]`. -/
theorem squarefreePowerSeries_logDetSeries_map_eq_coe_map_cycleGeneratingPoly {V R₀ R : Type*}
    [Fintype V] [DecidableEq V] [CommSemiring R₀] [CommRing R] [Algebra ℚ R] (φ : R₀ →+* R)
    (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R₀) :
    squarefreePowerSeries (logDetSeries ((weightedAdjMatrix G wg).map φ)) =
      (((cycleGeneratingPoly G wg).map φ : Polynomial R) : PowerSeries R) := by
  rw [weightedAdjMatrix_map G wg φ (map_zero φ), map_cycleGeneratingPoly,
    squarefreePowerSeries_logDetSeries_eq_coe_cycleGeneratingPoly]

end GraphLogDetGeneratingPoly

/-! ### 4. Link-Level $CWR$ Determination, $WRP$ at $t = 1$, and $x_i = 1$ Specialization -/

section LinkLogDetAndWRP

/-- Integral black log-determinant squarefree generating polynomial in $\mathbb{Z}[w, r][t]$ of an
alternating link diagram `D`. -/
noncomputable def blackLogDetPoly {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) : Polynomial (MvPolynomial (Fin 2) ℤ) :=
  cycleGeneratingPoly (D.toPDCode.blackTaitGraph hAlt) (D.blackEdgeWeight hAlt)

/-- Definitional formula for `blackLogDetPoly`. -/
theorem blackLogDetPoly_def {n : ℕ} (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    blackLogDetPoly D hAlt =
      cycleGeneratingPoly (D.toPDCode.blackTaitGraph hAlt) (D.blackEdgeWeight hAlt) := by
  rfl

/-- Integral white log-determinant squarefree generating polynomial in $\mathbb{Z}[w, r][t]$ of an
alternating link diagram `D`. -/
noncomputable def whiteLogDetPoly {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) : Polynomial (MvPolynomial (Fin 2) ℤ) :=
  cycleGeneratingPoly (D.toPDCode.whiteTaitGraph hAlt) (D.whiteEdgeWeight hAlt)

/-- Definitional formula for `whiteLogDetPoly`. -/
theorem whiteLogDetPoly_def {n : ℕ} (D : OrientedPDCode n) (hAlt : D.toPDCode.IsAlternating) :
    whiteLogDetPoly D hAlt =
      cycleGeneratingPoly (D.toPDCode.whiteTaitGraph hAlt) (D.whiteEdgeWeight hAlt) := by
  rfl

/-- Degree bound for `blackLogDetPoly`: `natDegree ≤ Fintype.card (D.toPDCode.BlackFace hAlt)`. -/
theorem blackLogDetPoly_natDegree_le {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (blackLogDetPoly D hAlt).natDegree ≤ Fintype.card (D.toPDCode.BlackFace hAlt) := by
  rw [blackLogDetPoly_def]
  exact cycleGeneratingPoly_natDegree_le _ _

/-- Degree bound for `whiteLogDetPoly`: `natDegree ≤ Fintype.card (D.toPDCode.WhiteFace hAlt)`. -/
theorem whiteLogDetPoly_natDegree_le {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (whiteLogDetPoly D hAlt).natDegree ≤ Fintype.card (D.toPDCode.WhiteFace hAlt) := by
  rw [whiteLogDetPoly_def]
  exact cycleGeneratingPoly_natDegree_le _ _

/-- Rational black squarefree log-determinant series
$\mathrm{sq}(-\log\det(I - t X_B \overline{A}_B)) \in \mathbb{Q}[w, r]⟦t⟧$. -/
noncomputable def blackSquarefreeLogDetSeries {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) : PowerSeries (MvPolynomial (Fin 2) ℚ) :=
  squarefreePowerSeries (logDetSeries ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat))

/-- Definitional formula for `blackSquarefreeLogDetSeries`. -/
theorem blackSquarefreeLogDetSeries_def {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    blackSquarefreeLogDetSeries D hAlt =
      squarefreePowerSeries (logDetSeries ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat)) := by
  rfl

/-- Rational white squarefree log-determinant series
$\mathrm{sq}(-\log\det(I - t X_W \overline{A}_W)) \in \mathbb{Q}[w, r]⟦t⟧$. -/
noncomputable def whiteSquarefreeLogDetSeries {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) : PowerSeries (MvPolynomial (Fin 2) ℚ) :=
  squarefreePowerSeries (logDetSeries ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat))

/-- Definitional formula for `whiteSquarefreeLogDetSeries`. -/
theorem whiteSquarefreeLogDetSeries_def {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    whiteSquarefreeLogDetSeries D hAlt =
      squarefreePowerSeries (logDetSeries ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat)) := by
  rfl

/-- The rational power series `squarefreePowerSeries (logDetSeries ((D.blackWeightedAdjMatrix
hAlt).map polyIntToRat))` equals the coercion of `(blackLogDetPoly D hAlt).map polyIntToRat`. -/
theorem blackSquarefreeLogDetSeries_eq_coe_map_blackLogDetPoly {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    squarefreePowerSeries (logDetSeries ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat)) =
      (((blackLogDetPoly D hAlt).map polyIntToRat :
        Polynomial (MvPolynomial (Fin 2) ℚ)) : PowerSeries (MvPolynomial (Fin 2) ℚ)) := by
  rw [blackWeightedAdjMatrix_eq_weightedAdjMatrix, blackLogDetPoly_def,
    squarefreePowerSeries_logDetSeries_map_eq_coe_map_cycleGeneratingPoly]

/-- The rational power series `squarefreePowerSeries (logDetSeries ((D.whiteWeightedAdjMatrix
hAlt).map polyIntToRat))` equals the coercion of `(whiteLogDetPoly D hAlt).map polyIntToRat`. -/
theorem whiteSquarefreeLogDetSeries_eq_coe_map_whiteLogDetPoly {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    squarefreePowerSeries (logDetSeries ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat)) =
      (((whiteLogDetPoly D hAlt).map polyIntToRat :
        Polynomial (MvPolynomial (Fin 2) ℚ)) : PowerSeries (MvPolynomial (Fin 2) ℚ)) := by
  rw [whiteWeightedAdjMatrix_eq_weightedAdjMatrix, whiteLogDetPoly_def,
    squarefreePowerSeries_logDetSeries_map_eq_coe_map_cycleGeneratingPoly]

@[simp]
theorem coeff_blackLogDetPoly_zero {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (blackLogDetPoly D hAlt).coeff 0 = 0 := by
  rw [blackLogDetPoly_def, coeff_cycleGeneratingPoly_zero]

@[simp]
theorem coeff_blackLogDetPoly_one {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (blackLogDetPoly D hAlt).coeff 1 = 0 := by
  rw [blackLogDetPoly_def, coeff_cycleGeneratingPoly_one]

/-- At $k = 2$, `(blackLogDetPoly D hAlt).coeff 2` equals `KnotTheory.cwrSqSubst (D.cbPoly hAlt
2)` ($CB_2(D; w^2, r^2)$). -/
@[simp]
theorem coeff_blackLogDetPoly_two {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (blackLogDetPoly D hAlt).coeff 2 = KnotTheory.cwrSqSubst (D.cbPoly hAlt 2) := by
  rw [blackLogDetPoly_def, coeff_cycleGeneratingPoly_two, ← D.cwrSqSubst_cbPoly_two hAlt]

/-- For `3 ≤ k`, `(blackLogDetPoly D hAlt).coeff k = 2 * D.cbPoly hAlt k`. -/
theorem coeff_blackLogDetPoly_of_three_le {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {k : ℕ} (hk : 3 ≤ k) :
    (blackLogDetPoly D hAlt).coeff k = 2 * D.cbPoly hAlt k := by
  rw [blackLogDetPoly_def, coeff_cycleGeneratingPoly_of_three_le _ _ hk,
    ← cbPoly_eq_cycleWeightSum_of_two_lt D hAlt (by omega)]

@[simp]
theorem coeff_whiteLogDetPoly_zero {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (whiteLogDetPoly D hAlt).coeff 0 = 0 := by
  rw [whiteLogDetPoly_def, coeff_cycleGeneratingPoly_zero]

@[simp]
theorem coeff_whiteLogDetPoly_one {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (whiteLogDetPoly D hAlt).coeff 1 = 0 := by
  rw [whiteLogDetPoly_def, coeff_cycleGeneratingPoly_one]

/-- At $k = 2$, `(whiteLogDetPoly D hAlt).coeff 2` equals `KnotTheory.cwrSqSubst (D.cwPoly hAlt
2)` ($CW_2(D; w^2, r^2)$). -/
@[simp]
theorem coeff_whiteLogDetPoly_two {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (whiteLogDetPoly D hAlt).coeff 2 = KnotTheory.cwrSqSubst (D.cwPoly hAlt 2) := by
  rw [whiteLogDetPoly_def, coeff_cycleGeneratingPoly_two, ← D.cwrSqSubst_cwPoly_two hAlt]

/-- For `3 ≤ k`, `(whiteLogDetPoly D hAlt).coeff k = 2 * D.cwPoly hAlt k`. -/
theorem coeff_whiteLogDetPoly_of_three_le {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {k : ℕ} (hk : 3 ≤ k) :
    (whiteLogDetPoly D hAlt).coeff k = 2 * D.cwPoly hAlt k := by
  rw [whiteLogDetPoly_def, coeff_cycleGeneratingPoly_of_three_le _ _ hk,
    ← cwPoly_eq_cycleWeightSum_of_two_lt D hAlt (by omega)]

/-- Any two reduced alternating non-split diagrams presenting the same `AlternatingLink` have
identical `blackLogDetPoly` and `whiteLogDetPoly` polynomials. -/
theorem logDetPoly_eq_of_presents {n₁ n₂ : ℕ} {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    {L : AlternatingLink} (h₁ : AlternatingLink.Presents D₁ L)
    (h₂ : AlternatingLink.Presents D₂ L) (hAlt₁ : D₁.toPDCode.IsAlternating)
    (hAlt₂ : D₂.toPDCode.IsAlternating) :
    blackLogDetPoly D₁ hAlt₁ = blackLogDetPoly D₂ hAlt₂ ∧
      whiteLogDetPoly D₁ hAlt₁ = whiteLogDetPoly D₂ hAlt₂ := by
  constructor
  · ext k
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp [← cbLink_eq_cbPoly_of_presents h₁ hAlt₁ 2,
        ← cbLink_eq_cbPoly_of_presents h₂ hAlt₂ 2]
    · rw [coeff_blackLogDetPoly_of_three_le _ _ (by omega),
        coeff_blackLogDetPoly_of_three_le _ _ (by omega),
        ← cbLink_eq_cbPoly_of_presents h₁ hAlt₁ (k + 3),
        ← cbLink_eq_cbPoly_of_presents h₂ hAlt₂ (k + 3)]
  · ext k
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp [← cwLink_eq_cwPoly_of_presents h₁ hAlt₁ 2,
        ← cwLink_eq_cwPoly_of_presents h₂ hAlt₂ 2]
    · rw [coeff_whiteLogDetPoly_of_three_le _ _ (by omega),
        coeff_whiteLogDetPoly_of_three_le _ _ (by omega),
        ← cwLink_eq_cwPoly_of_presents h₁ hAlt₁ (k + 3),
        ← cwLink_eq_cwPoly_of_presents h₂ hAlt₂ (k + 3)]

/-- **Log-determinant formula for $CWR_k(L)$ (`3 ≤ k`)**: for any oriented non-split alternating
link `L`, any presenting diagram `D`, and every `3 ≤ k`,
$CWR_k(L) = \frac{1}{2} ([t^k] \mathrm{sq}(-\log\det(I - t X_B \overline{A}_B)),
[t^k] \mathrm{sq}(-\log\det(I - t X_W \overline{A}_W)))$. -/
theorem cwrRat_eq_half_coeff_squarefree_logDet {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    {k : ℕ} (hk : 3 ≤ k) :
    cwrRat L k =
      ((1 / 2 : ℚ) •
          PowerSeries.coeff k
            (squarefreePowerSeries
              (logDetSeries ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat))),
        (1 / 2 : ℚ) •
          PowerSeries.coeff k
            (squarefreePowerSeries
              (logDetSeries ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat)))) := by
  rw [blackSquarefreeLogDetSeries_eq_coe_map_blackLogDetPoly,
    whiteSquarefreeLogDetSeries_eq_coe_map_whiteLogDetPoly,
    Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map, Polynomial.coeff_map,
    coeff_blackLogDetPoly_of_three_le D hAlt hk, coeff_whiteLogDetPoly_of_three_le D hAlt hk,
    ← cbLink_eq_cbPoly_of_presents hDL hAlt k, ← cwLink_eq_cwPoly_of_presents hDL hAlt k,
    map_mul, map_mul, map_ofNat, cwrRat_def, cbLinkRat_def, cwLinkRat_def]
  have h2 : ∀ p : MvPolynomial (Fin 2) ℚ, (1 / 2 : ℚ) • (2 * p) = p := fun p ↦ by
    have hsm : (2 : MvPolynomial (Fin 2) ℚ) * p = (2 : ℚ) • p := by
      rw [MvPolynomial.smul_eq_C_mul, map_ofNat]
    rw [hsm, ← mul_smul]
    norm_num
  rw [h2, h2]

/-- `Fin nB` / `Fin nW`-indexed version of `cwrRat_eq_half_coeff_squarefree_logDet` (`3 ≤ k`). -/
theorem cwrRat_eq_half_coeff_squarefree_logDet_fin {n nB nW : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    (eB : Fin nB ≃ D.toPDCode.BlackFace hAlt) (eW : Fin nW ≃ D.toPDCode.WhiteFace hAlt)
    {k : ℕ} (hk : 3 ≤ k) :
    cwrRat L k =
      ((1 / 2 : ℚ) •
          PowerSeries.coeff k
            (squarefreePowerSeries
              (logDetSeries
                (((D.blackWeightedAdjMatrix hAlt).submatrix eB eB).map polyIntToRat))),
        (1 / 2 : ℚ) •
          PowerSeries.coeff k
            (squarefreePowerSeries
              (logDetSeries
                (((D.whiteWeightedAdjMatrix hAlt).submatrix eW eW).map polyIntToRat)))) := by
  have hB :
      squarefreePowerSeries
          (logDetSeries (((D.blackWeightedAdjMatrix hAlt).submatrix eB eB).map polyIntToRat)) =
        squarefreePowerSeries
          (logDetSeries ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat)) :=
    squarefreePowerSeries_logDetSeries_submatrix eB.symm
      ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat)
  have hW :
      squarefreePowerSeries
          (logDetSeries (((D.whiteWeightedAdjMatrix hAlt).submatrix eW eW).map polyIntToRat)) =
        squarefreePowerSeries
          (logDetSeries ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat)) :=
    squarefreePowerSeries_logDetSeries_submatrix eW.symm
      ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat)
  rw [hB, hW, cwrRat_eq_half_coeff_squarefree_logDet hDL hAlt hk]

/-- `evenExpHalf` commutes with `MvPolynomial.map φ` along any ring homomorphism `φ`. -/
theorem evenExpHalf_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (P : MvPolynomial (Fin 2) R) :
    evenExpHalf (MvPolynomial.map φ P) = MvPolynomial.map φ (evenExpHalf P) := by
  ext m
  simp [MvPolynomial.coeff_map]

/-- Recovery of $CWR_2(L)$ in $\mathbb{Q}[w, r]$ from the $t^2$ coefficients of the black and
white squarefree log-determinant series via `evenExpHalf` ($w^2 \mapsto w, r^2 \mapsto r$). -/
theorem evenExpHalf_coeff_two_squarefree_logDet {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L)
    (hAlt : D.toPDCode.IsAlternating) :
    (evenExpHalf
        (PowerSeries.coeff 2
          (squarefreePowerSeries
            (logDetSeries ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat)))),
      evenExpHalf
        (PowerSeries.coeff 2
          (squarefreePowerSeries
            (logDetSeries ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat))))) =
      cwrRat L 2 := by
  rw [blackSquarefreeLogDetSeries_eq_coe_map_blackLogDetPoly,
    whiteSquarefreeLogDetSeries_eq_coe_map_whiteLogDetPoly,
    Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map, Polynomial.coeff_map,
    coeff_blackLogDetPoly_two, coeff_whiteLogDetPoly_two,
    ← cbLink_eq_cbPoly_of_presents hDL hAlt 2, ← cwLink_eq_cwPoly_of_presents hDL hAlt 2,
    polyIntToRat_def, evenExpHalf_map, evenExpHalf_map,
    evenExpHalf_cwrSqSubst, evenExpHalf_cwrSqSubst, ← polyIntToRat_def,
    cwrRat_def, cbLinkRat_def, cwLinkRat_def]

/-- Integral recovery of $CWR_2(L)$ in $\mathbb{Z}[w, r]$ from `(blackLogDetPoly D hAlt).coeff 2`
and `(whiteLogDetPoly D hAlt).coeff 2` via `evenExpHalf`. -/
theorem evenExpHalf_coeff_two_logDetPoly_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L)
    (hAlt : D.toPDCode.IsAlternating) :
    (evenExpHalf ((blackLogDetPoly D hAlt).coeff 2),
      evenExpHalf ((whiteLogDetPoly D hAlt).coeff 2)) = cwr L 2 := by
  rw [coeff_blackLogDetPoly_two, coeff_whiteLogDetPoly_two,
    evenExpHalf_cwrSqSubst, evenExpHalf_cwrSqSubst,
    ← cbLink_eq_cbPoly_of_presents hDL hAlt 2, ← cwLink_eq_cwPoly_of_presents hDL hAlt 2,
    cwr_def]

/-- **Complete determination of $CWR(L)$ by the squarefree log-determinant series**: if two
oriented non-split alternating links `L₁, L₂` (presented by `D₁, D₂`) have equal black and white
squarefree log-determinant series, then `cwr L₁ k = cwr L₂ k` for every `k : ℕ`. -/
theorem cwr_eq_of_squarefree_logDet_eq {n₁ n₂ : ℕ} {D₁ : OrientedPDCode n₁}
    {D₂ : OrientedPDCode n₂} {L₁ L₂ : AlternatingLink}
    (hDL₁ : AlternatingLink.Presents D₁ L₁) (hDL₂ : AlternatingLink.Presents D₂ L₂)
    (hAlt₁ : D₁.toPDCode.IsAlternating) (hAlt₂ : D₂.toPDCode.IsAlternating)
    (hB :
      squarefreePowerSeries
          (logDetSeries ((D₁.blackWeightedAdjMatrix hAlt₁).map polyIntToRat)) =
        squarefreePowerSeries
          (logDetSeries ((D₂.blackWeightedAdjMatrix hAlt₂).map polyIntToRat)))
    (hW :
      squarefreePowerSeries
          (logDetSeries ((D₁.whiteWeightedAdjMatrix hAlt₁).map polyIntToRat)) =
        squarefreePowerSeries
          (logDetSeries ((D₂.whiteWeightedAdjMatrix hAlt₂).map polyIntToRat)))
    (k : ℕ) :
    cwr L₁ k = cwr L₂ k := by
  have hRat_inj : ∀ {k : ℕ}, cwrRat L₁ k = cwrRat L₂ k → cwr L₁ k = cwr L₂ k := by
    intro k hrat
    rw [cwrRat_def, cwrRat_def, cbLinkRat_def, cbLinkRat_def, cwLinkRat_def, cwLinkRat_def,
      Prod.mk.injEq] at hrat
    rw [cwr_def, cwr_def, polyIntToRat_injective hrat.1, polyIntToRat_injective hrat.2]
  rcases k with _ | _ | _ | k
  · rw [cwr_of_lt_two L₁ (by omega), cwr_of_lt_two L₂ (by omega)]
  · rw [cwr_of_lt_two L₁ (by omega), cwr_of_lt_two L₂ (by omega)]
  · apply hRat_inj
    rw [← evenExpHalf_coeff_two_squarefree_logDet hDL₁ hAlt₁,
      ← evenExpHalf_coeff_two_squarefree_logDet hDL₂ hAlt₂, hB, hW]
  · apply hRat_inj
    rw [cwrRat_eq_half_coeff_squarefree_logDet hDL₁ hAlt₁ (by omega),
      cwrRat_eq_half_coeff_squarefree_logDet hDL₂ hAlt₂ (by omega), hB, hW]

/-- Trimmed-sequence consequence of `cwr_eq_of_squarefree_logDet_eq`: equal black and white
squarefree log-determinant series imply `cwrTrimmed L₁ = cwrTrimmed L₂`. -/
theorem cwrTrimmed_eq_of_squarefree_logDet_eq {n₁ n₂ : ℕ} {D₁ : OrientedPDCode n₁}
    {D₂ : OrientedPDCode n₂} {L₁ L₂ : AlternatingLink}
    (hDL₁ : AlternatingLink.Presents D₁ L₁) (hDL₂ : AlternatingLink.Presents D₂ L₂)
    (hAlt₁ : D₁.toPDCode.IsAlternating) (hAlt₂ : D₂.toPDCode.IsAlternating)
    (hB :
      squarefreePowerSeries
          (logDetSeries ((D₁.blackWeightedAdjMatrix hAlt₁).map polyIntToRat)) =
        squarefreePowerSeries
          (logDetSeries ((D₂.blackWeightedAdjMatrix hAlt₂).map polyIntToRat)))
    (hW :
      squarefreePowerSeries
          (logDetSeries ((D₁.whiteWeightedAdjMatrix hAlt₁).map polyIntToRat)) =
        squarefreePowerSeries
          (logDetSeries ((D₂.whiteWeightedAdjMatrix hAlt₂).map polyIntToRat))) :
    cwrTrimmed L₁ = cwrTrimmed L₂ :=
  (cwrTrimmed_eq_iff L₁ L₂).mpr (cwr_eq_of_squarefree_logDet_eq hDL₁ hDL₂ hAlt₁ hAlt₂ hB hW)

/-- Exact equivalence: two alternating links `L₁, L₂` have equal trimmed invariants
`cwrTrimmed L₁ = cwrTrimmed L₂` if and only if their black and white squarefree log-determinant
series coincide. -/
theorem cwrTrimmed_eq_iff_squarefree_logDet_eq {n₁ n₂ : ℕ} {D₁ : OrientedPDCode n₁}
    {D₂ : OrientedPDCode n₂} {L₁ L₂ : AlternatingLink}
    (hDL₁ : AlternatingLink.Presents D₁ L₁) (hDL₂ : AlternatingLink.Presents D₂ L₂)
    (hAlt₁ : D₁.toPDCode.IsAlternating) (hAlt₂ : D₂.toPDCode.IsAlternating) :
    cwrTrimmed L₁ = cwrTrimmed L₂ ↔
      squarefreePowerSeries
          (logDetSeries ((D₁.blackWeightedAdjMatrix hAlt₁).map polyIntToRat)) =
        squarefreePowerSeries
          (logDetSeries ((D₂.blackWeightedAdjMatrix hAlt₂).map polyIntToRat)) ∧
      squarefreePowerSeries
          (logDetSeries ((D₁.whiteWeightedAdjMatrix hAlt₁).map polyIntToRat)) =
        squarefreePowerSeries
          (logDetSeries ((D₂.whiteWeightedAdjMatrix hAlt₂).map polyIntToRat)) := by
  refine ⟨fun htrim ↦ ?_, fun ⟨hB, hW⟩ ↦
    cwrTrimmed_eq_of_squarefree_logDet_eq hDL₁ hDL₂ hAlt₁ hAlt₂ hB hW⟩
  have hcwr := (cwrTrimmed_eq_iff L₁ L₂).mp htrim
  have hBpoly : blackLogDetPoly D₁ hAlt₁ = blackLogDetPoly D₂ hAlt₂ := by
    ext k
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · have h2 := congrArg Prod.fst (hcwr 2)
      simp only [cwr_fst, cbLink_eq_cbPoly_of_presents hDL₁ hAlt₁ 2,
        cbLink_eq_cbPoly_of_presents hDL₂ hAlt₂ 2] at h2
      simp [h2]
    · have hk := congrArg Prod.fst (hcwr (k + 3))
      simp only [cwr_fst, cbLink_eq_cbPoly_of_presents hDL₁ hAlt₁ (k + 3),
        cbLink_eq_cbPoly_of_presents hDL₂ hAlt₂ (k + 3)] at hk
      rw [coeff_blackLogDetPoly_of_three_le _ _ (by omega),
        coeff_blackLogDetPoly_of_three_le _ _ (by omega), hk]
  have hWpoly : whiteLogDetPoly D₁ hAlt₁ = whiteLogDetPoly D₂ hAlt₂ := by
    ext k
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · have h2 := congrArg Prod.snd (hcwr 2)
      simp only [cwr_snd, cwLink_eq_cwPoly_of_presents hDL₁ hAlt₁ 2,
        cwLink_eq_cwPoly_of_presents hDL₂ hAlt₂ 2] at h2
      simp [h2]
    · have hk := congrArg Prod.snd (hcwr (k + 3))
      simp only [cwr_snd, cwLink_eq_cwPoly_of_presents hDL₁ hAlt₁ (k + 3),
        cwLink_eq_cwPoly_of_presents hDL₂ hAlt₂ (k + 3)] at hk
      rw [coeff_whiteLogDetPoly_of_three_le _ _ (by omega),
        coeff_whiteLogDetPoly_of_three_le _ _ (by omega), hk]
  rw [blackSquarefreeLogDetSeries_eq_coe_map_blackLogDetPoly,
    blackSquarefreeLogDetSeries_eq_coe_map_blackLogDetPoly,
    whiteSquarefreeLogDetSeries_eq_coe_map_whiteLogDetPoly,
    whiteSquarefreeLogDetSeries_eq_coe_map_whiteLogDetPoly, hBpoly, hWpoly]
  exact ⟨rfl, rfl⟩

/-- Evaluating `cycleGeneratingPoly G wg` at $t = 1$ gives
$\sum_{e \in E(G)} \mathrm{wg}(e)^2 + 2 \sum_{k = 3}^{|V|} C_k(M)$. -/
theorem eval_one_cycleGeneratingPoly {V R : Type*} [Fintype V] [CommSemiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) :
    (cycleGeneratingPoly G wg).eval 1 =
      (∑ e ∈ G.edgeFinset, wg e ^ 2) +
        2 * ∑ k ∈ Finset.Icc 3 (Fintype.card V), cycleWeightSum G wg k := by
  rw [cycleGeneratingPoly_def, Polynomial.eval_add, Polynomial.eval_monomial,
    eval_finset_sum_poly, Finset.mul_sum]
  simp [Polynomial.eval_monomial]

private lemma card_blackFace_le_faceCount {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    Fintype.card (D.toPDCode.BlackFace hAlt) ≤ D.toPDCode.faceCount := by
  rw [← PDCode.card_face_eq_faceCount]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

private lemma card_whiteFace_le_faceCount {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    Fintype.card (D.toPDCode.WhiteFace hAlt) ≤ D.toPDCode.faceCount := by
  rw [← PDCode.card_face_eq_faceCount]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- **Evaluation of `blackLogDetPoly` at $t = 1$**:
$\mathrm{sq}(-\log\det(I - t X_B \overline{A}_B))\big|_{t = 1} =
CB_2(D; w^2, r^2) + 2 \sum_{i = 3}^{|F(D)|} CB_i(D; w, r)$. -/
theorem eval_one_blackLogDetPoly {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (blackLogDetPoly D hAlt).eval 1 =
      KnotTheory.cwrSqSubst (D.cbPoly hAlt 2) +
        2 * ∑ i ∈ Finset.Icc 3 D.toPDCode.faceCount, D.cbPoly hAlt i := by
  rw [blackLogDetPoly_def, eval_one_cycleGeneratingPoly, ← D.cwrSqSubst_cbPoly_two hAlt]
  congr 2
  have hsub : Finset.Icc 3 (Fintype.card (D.toPDCode.BlackFace hAlt)) ⊆
      Finset.Icc 3 D.toPDCode.faceCount :=
    Finset.Icc_subset_Icc_right (card_blackFace_le_faceCount D hAlt)
  have hcongr :
      (∑ k ∈ Finset.Icc 3 (Fintype.card (D.toPDCode.BlackFace hAlt)),
          cycleWeightSum (D.toPDCode.blackTaitGraph hAlt) (D.blackEdgeWeight hAlt) k) =
        ∑ k ∈ Finset.Icc 3 (Fintype.card (D.toPDCode.BlackFace hAlt)), D.cbPoly hAlt k :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk3 := (Finset.mem_Icc.mp hk).1
      exact (cbPoly_eq_cycleWeightSum_of_two_lt D hAlt (by omega)).symm
  rw [hcongr]
  refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
  have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
  have hgt : Fintype.card (D.toPDCode.BlackFace hAlt) < k := by
    by_contra hle
    exact hnot (Finset.mem_Icc.mpr ⟨hk3, Nat.le_of_not_lt hle⟩)
  exact D.cbPoly_eq_zero_of_card_lt hAlt hgt

/-- **Evaluation of `whiteLogDetPoly` at $t = 1$**:
$\mathrm{sq}(-\log\det(I - t X_W \overline{A}_W))\big|_{t = 1} =
CW_2(D; w^2, r^2) + 2 \sum_{i = 3}^{|F(D)|} CW_i(D; w, r)$. -/
theorem eval_one_whiteLogDetPoly {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (whiteLogDetPoly D hAlt).eval 1 =
      KnotTheory.cwrSqSubst (D.cwPoly hAlt 2) +
        2 * ∑ i ∈ Finset.Icc 3 D.toPDCode.faceCount, D.cwPoly hAlt i := by
  rw [whiteLogDetPoly_def, eval_one_cycleGeneratingPoly, ← D.cwrSqSubst_cwPoly_two hAlt]
  congr 2
  have hsub : Finset.Icc 3 (Fintype.card (D.toPDCode.WhiteFace hAlt)) ⊆
      Finset.Icc 3 D.toPDCode.faceCount :=
    Finset.Icc_subset_Icc_right (card_whiteFace_le_faceCount D hAlt)
  have hcongr :
      (∑ k ∈ Finset.Icc 3 (Fintype.card (D.toPDCode.WhiteFace hAlt)),
          cycleWeightSum (D.toPDCode.whiteTaitGraph hAlt) (D.whiteEdgeWeight hAlt) k) =
        ∑ k ∈ Finset.Icc 3 (Fintype.card (D.toPDCode.WhiteFace hAlt)), D.cwPoly hAlt k :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk3 := (Finset.mem_Icc.mp hk).1
      exact (cwPoly_eq_cycleWeightSum_of_two_lt D hAlt (by omega)).symm
  rw [hcongr]
  refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
  have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
  have hgt : Fintype.card (D.toPDCode.WhiteFace hAlt) < k := by
    by_contra hle
    exact hnot (Finset.mem_Icc.mpr ⟨hk3, Nat.le_of_not_lt hle⟩)
  exact D.cwPoly_eq_zero_of_card_lt hAlt hgt

/-- Diagram-level $WRP$ recovery at $t = 1$: the unordered pair of `(blackLogDetPoly D hAlt).eval
1` and `(whiteLogDetPoly D hAlt).eval 1` equals `D.wrpSet hAlt`. -/
theorem wrpSet_eq_eval_one_logDetPoly {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    D.wrpSet hAlt = s((blackLogDetPoly D hAlt).eval 1, (whiteLogDetPoly D hAlt).eval 1) := by
  rw [D.wrpSet_def hAlt, eval_one_blackLogDetPoly, eval_one_whiteLogDetPoly]

/-- **Link-level $WRP(L)$ recovery as the value at $t = 1$**: for any oriented non-split
alternating link `L` and any presenting diagram `D`, `wrp L` equals the unordered pair
`s((blackLogDetPoly D hAlt).eval 1, (whiteLogDetPoly D hAlt).eval 1)`. -/
theorem wrp_eq_eval_one_logDetPoly_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L)
    (hAlt : D.toPDCode.IsAlternating) :
    wrp L = s((blackLogDetPoly D hAlt).eval 1, (whiteLogDetPoly D hAlt).eval 1) := by
  rw [wrp_eq_wrpSet_of_presents hDL hAlt, wrpSet_eq_eval_one_logDetPoly]

/-- Rational $t = 1$ evaluation version of `wrp_eq_eval_one_logDetPoly_of_presents` on
`(blackLogDetPoly D hAlt).map polyIntToRat` and `(whiteLogDetPoly D hAlt).map polyIntToRat`. -/
theorem map_wrp_eq_eval_one_map_logDetPoly_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L)
    (hAlt : D.toPDCode.IsAlternating) :
    Sym2.map polyIntToRat (wrp L) =
      s(((blackLogDetPoly D hAlt).map polyIntToRat).eval 1,
        ((whiteLogDetPoly D hAlt).map polyIntToRat).eval 1) := by
  rw [wrp_eq_eval_one_logDetPoly_of_presents hDL hAlt]
  change s(polyIntToRat ((blackLogDetPoly D hAlt).eval 1),
      polyIntToRat ((whiteLogDetPoly D hAlt).eval 1)) = _
  rw [Polynomial.eval_map, Polynomial.eval_map, ← map_one polyIntToRat,
    Polynomial.eval₂_at_apply, Polynomial.eval₂_at_apply]

/-- Specializing all vertex variables $x_i = 1$ *before* extracting the squarefree part sends
`logDetSeries M` to the classical closed-walk trace generating series `M.traceGeneratingSeries`. -/
theorem eval_one_logDetSeries_eq_traceGeneratingSeries {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) :
    PowerSeries.map (MvPolynomial.eval (fun _ : V ↦ (1 : R))) (logDetSeries M) =
      M.traceGeneratingSeries := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [PowerSeries.coeff_map, Matrix.coeff_traceGeneratingSeries]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim, coeff_logDetSeries M hk, Algebra.smul_def,
      map_mul, eval_one_trace_vertexVarMatrix_mul_pow M k]
    congr 1
    rw [IsScalarTower.algebraMap_apply ℚ R (MvPolynomial V R), MvPolynomial.algebraMap_eq,
      MvPolynomial.eval_C]

/-- **Classical specialization at $x_i = 1$ before squarefree extraction**: evaluating all vertex
variables at `1` turns `logDetSeries M` into $-\log\det(I - t M)$ (`-PowerSeries.logOf
(M.charpolyRev : PowerSeries R)`). -/
theorem eval_one_logDetSeries_eq_neg_logOf_charpolyRev {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) :
    PowerSeries.map (MvPolynomial.eval (fun _ : V ↦ (1 : R))) (logDetSeries M) =
      -PowerSeries.logOf ((M.charpolyRev : Polynomial R) : PowerSeries R) := by
  rw [eval_one_logDetSeries_eq_traceGeneratingSeries, Matrix.neg_logOf_charpolyRev]

/-- Explicit determinant form of `eval_one_logDetSeries_eq_neg_logOf_charpolyRev`. -/
theorem eval_one_logDetSeries_eq_neg_logOf_det {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) :
    PowerSeries.map (MvPolynomial.eval (fun _ : V ↦ (1 : R))) (logDetSeries M) =
      -PowerSeries.logOf
        ((((1 : Matrix V V (Polynomial R)) -
          (Polynomial.X : Polynomial R) • M.map Polynomial.C).det :
          Polynomial R) : PowerSeries R) := by
  rw [eval_one_logDetSeries_eq_neg_logOf_charpolyRev, Matrix.det_one_sub_X_smul_map_C]

/-- Positive-degree coefficient formula for `logDetSeries M` after setting $x_i = 1$: for `k ≠ 0`,
`[t^k] (logDetSeries M)|_{x_i = 1} = (1 / k) • tr(M^k)`. -/
theorem coeff_eval_one_logDetSeries {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.coeff k
        (PowerSeries.map (MvPolynomial.eval (fun _ : V ↦ (1 : R))) (logDetSeries M)) =
      (1 / (k : ℚ) : ℚ) • (M ^ k).trace := by
  rw [eval_one_logDetSeries_eq_traceGeneratingSeries,
    Matrix.coeff_traceGeneratingSeries_of_one_le M (Nat.one_le_iff_ne_zero.mpr hk),
    Algebra.smul_def]

/-! ### 5. Explicit Evaluation on the Right-Handed Trefoil -/

/-- Explicit black log-determinant polynomial of `rightHandedTrefoilPDCode`:
$3 w^2 t^2 + 2 w^3 t^3 \in \mathbb{Z}[w, r][t]$. -/
theorem blackLogDetPoly_rightHandedTrefoilPDCode :
    blackLogDetPoly rightHandedTrefoilPDCode PDCode.isAlternating_rightHandedTrefoilPDCode =
      Polynomial.monomial 2 (3 * cwrW ^ 2) + Polynomial.monomial 3 (2 * cwrW ^ 3) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rcases k with _ | _ | _ | _ | k
  · simp
  · simp [Polynomial.coeff_monomial]
  · rw [coeff_blackLogDetPoly_two]
    simp only [cbPoly_rightHandedTrefoilPDCode_two, map_mul, map_ofNat, cwrSqSubst_cwrW]
    simp [Polynomial.coeff_monomial]
  · rw [coeff_blackLogDetPoly_of_three_le _ _ (by decide)]
    change 2 * rightHandedTrefoilPDCode.cbPoly PDCode.isAlternating_rightHandedTrefoilPDCode 3 =
      ((Polynomial.monomial 2) (3 * cwrW ^ 2) + (Polynomial.monomial 3) (2 * cwrW ^ 3)).coeff 3
    simp only [cbPoly_rightHandedTrefoilPDCode_three, Polynomial.coeff_add,
      Polynomial.coeff_monomial]
    simp
  · rw [coeff_blackLogDetPoly_of_three_le _ _ (by omega)]
    simp only [cbPoly_rightHandedTrefoilPDCode_of_three_lt (by omega : 3 < k + 1 + 1 + 1 + 1),
      Polynomial.coeff_add, Polynomial.coeff_monomial]
    simp

/-- Explicit white log-determinant polynomial of `rightHandedTrefoilPDCode`:
$w^6 t^2 \in \mathbb{Z}[w, r][t]$. -/
theorem whiteLogDetPoly_rightHandedTrefoilPDCode :
    whiteLogDetPoly rightHandedTrefoilPDCode PDCode.isAlternating_rightHandedTrefoilPDCode =
      Polynomial.monomial 2 (cwrW ^ 6) := by
  ext k
  rcases k with _ | _ | _ | k
  · simp
  · simp [Polynomial.coeff_monomial]
  · rw [coeff_whiteLogDetPoly_two]
    simp only [cwPoly_rightHandedTrefoilPDCode_two, map_pow, cwrSqSubst_cwrW, ← pow_mul]
    simp
  · rw [coeff_whiteLogDetPoly_of_three_le _ _ (by omega)]
    simp only [cwPoly_rightHandedTrefoilPDCode_of_two_lt (by omega : 2 < k + 1 + 1 + 1),
      Polynomial.coeff_monomial]
    simp

end LinkLogDetAndWRP

end Papers.arxiv_2608_06372
