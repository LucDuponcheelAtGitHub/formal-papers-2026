# Formalization of `arXiv:2610.13846` (*On diagonal sections of Markov products of copulas*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On diagonal sections of Markov products of copulas*
- **Author(s)**: Roman Drnovšek, Damjana Kokol Bukovšek, Nik Stopar
- **Copyright**: Copyright © 2026 Roman Drnovšek, Damjana Kokol Bukovšek, Nik Stopar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13846 (`arXiv:2610.13846v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the results of `arXiv:2610.13846v1` in Lean 4 (`Papers.arxiv_2610_13846`) on canonical shared copula and matrix carriers (`ProbabilityTheory.Copula`, `ProbabilityTheory.UnitPartition`, `Copula.ordinalSumTwo`, `Copula.markovProd`, `Copula.psi`, `Matrix.IsDoublyNonnegative`, `Matrix.IsCompletelyPositiveMatrix`, and `Matrix.isCompletelyPositiveMatrix_iff_isDoublyNonnegative_of_card_le_four`), with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers/arxiv_2610_13846.lean`: root umbrella exporting all ten formalization modules below.
- `Papers/arxiv_2610_13846/Prelims.lean`: strict partitions (`StrictUnitPartition`), cell coverage fractions (`StrictUnitPartition.cellCov`), discrete copulas (Definition 2.1, `IsDiscreteCopula`), and bilinear checkerboard extensions (`checkerboardExtend`, Equation (6), `IsCheckerboardOn`).
- `Papers/arxiv_2610_13846/OrdinalSum.lean`: general finite/countable ordinal sums (`ordinalSum`, Equation (5)), equivalence with binary `Copula.ordinalSumTwo`, and Proposition 4.2 (`psi_ordinalSum`, `psi_ordinalSumTwo`).
- `Papers/arxiv_2610_13846/Matrices.lean`: Definition 3.1 (the associated value matrix `valMatrix` $S_A$, mass matrix `massMatrix` $M_A$, and density matrix `densityMatrix` $G_A$), finite-difference and counter-diagonal operators (`JMat`, `JInvMat`, `counterDiagMat`), Proposition 3.2 (the matrix identities $M_A = J_m^T S_A J_n = D_{\delta_1} G_A D_{\delta_2}$ and their inverses), Lemma 3.3 (survival checkerboard matrices), and Proposition 3.4 (`isMassMatrix_iff`, `isDensityMatrix_iff`, `isValMatrix_iff`).
- `Papers/arxiv_2610_13846/Properties.lean`: Lemma 4.1 (`psi_survival`), Theorem 4.3 and Figure 1 `(P2)` (`checkerboard_matrices_posSemidef_of_eq_psi`), Theorem 4.4 and Equation (8) (`checkerboard_psi_isCompletelyPositive`), Theorem 4.5 and Figure 1 `(P1)` (`exists_checkerboard_psi_of_isCompletelyPositiveMatrix`, `isCheckerboardOn_eq_psi_any_checkerboard_iff_cp`), and Proposition 4.6 (`checkerboardExtend_mem_range_psi`).
- `Papers/arxiv_2610_13846/UpperBoundFunctions.lean`: transition points `upperStar` ($u^*$), `upperStarStar` ($u^{**}$), and branch functions `upperF` (Equation (12), Lemma 6.1) and `upperG` (Equation (13), Equation (14), Lemma 6.2), with $C^2$ smoothness, concavity, monotonicity, and derivative bounds.
- `Papers/arxiv_2610_13846/LowerBound.lean`: constrained diagonal lower bound `lowerDiagBound`, Propositions 5.1 (`diagSection_ge_of_mem_right`), 5.2 (`diagSection_ge_of_mem_left`), and 5.3 (`exists_checkerboard_psi_lower_right*`).
- `Papers/arxiv_2610_13846/LowerBoundMain.lean`: Proposition 5.4 (`exists_checkerboard_psi_lower_left*`), Theorem 5.5 (`diagSection_ge_sq_attained_indep`, `diagSection_ge_lowerDiagBound`, `main_lower_bound`), quadratic tangency uniqueness (Remark 5.6, `lowerRightQuad_unique_tangent`, `lowerLeftQuad_unique_tangent`), simultaneous and global attainment characterization (Remark 5.7, `exists_psi_eq_lowerDiagBound_iff`, `not_exists_psi_eq_lowerDiagBound`), and Example 5.8 / Figure 2 (`example_lower_bound`, `example_lower_copula_right`, `example_lower_copula_left`).
- `Papers/arxiv_2610_13846/UpperBound.lean`: constrained diagonal upper bound `upperDiagBound`, Propositions 6.3 (`diagSection_le_upperF`), 6.4 (`diagSection_le_upperG`), 6.5 (`exists_checkerboard_psi_upperF*`), and 6.6 (`exists_checkerboard_psi_upperG*`).
- `Papers/arxiv_2610_13846/UpperBoundMain.lean`: Proposition 6.7 (`exists_psi_upper_linear_left*`, `exists_psi_upper_linear_right`, `exists_psi_upper_linear`), Theorem 6.8 (`diagSection_le_upperDiagBound`, `exists_psi_attains_upperDiagBound`, `main_upper_bound`, `psi_le_upperDiagBound`), and Example 6.9 / Figure 3 (`example_upper_bound`, `example_upper_copula_left`, `example_upper_copula_right`).
- `Papers/arxiv_2610_13846/Remarks.lean`: `5 × 5` Horn matrix counterexample (`hornMatrix_isDoublyNonnegative`, `hornMatrix_not_isCompletelyPositiveMatrix`) and Figure 1 `(P3) ⇒ ¬(P4)` remark (`not_fig1_p3_and_p4`), plus Section 7 `4 × 4` submatrix-PSD counterexample (`exists_four_by_four_submatrices_posSemidef_not_posSemidef`) and two-point lower-bound strict-gap construction (`two_point_lowerDiagBound_strict_gap`).

Supporting domain infrastructure added to `PaperLib`:
- `PaperLib.Probability.Copula.MarkovProduct`: Darsow–Nguyen–Olsen Markov product `Copula.markovProd`, Fuglede's `Copula.psi`, diagonal dominance `Copula.sq_le_diagSection_psi`, and Spearman's footrule / Chatterjee's rank correlation identity `Copula.detteSiburgStoimenov_eq_spearmanFootrule_psi`.

## Formalization Notes

- In Theorem 5.5, the preprint prints $A(a,a)=a^2$ and $A(u,u)\ge u^2$ for the copula denoted $C$; `diagSection_ge_sq_attained_indep` formalizes the intended statement for `C`.
- Minor notation slips in intermediate proofs of the preprint (such as $\Psi(C_1)$ for $\Psi(C_i)$ in the proof of Proposition 4.2, swapped dimension indices $\mathbf{v}_{\delta_2}$/$\mathbf{1}_n$ in the proof of Proposition 3.4, and $n$ for $m$ in the proof of Theorem 4.4) are formalized accurately in their corresponding Lean proofs.
- Example 6.9 and Figure 3 display 3-decimal approximations (`3.618`, `0.461`, `1.382`, `1.206`, `1.111`, `-0.553`) of exact quadratic irrational values in $\mathbb{Q}(\sqrt{5})$; `example_upper_copula_left` proves the exact algebraic density matrix $G_A$ and exact diagonal spline formulas alongside `< 10⁻³` proximity bounds matching every printed decimal.
