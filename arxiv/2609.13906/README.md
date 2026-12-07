# Formalization of *Failure of Rockafellar's Sum Conjecture via an Explicit Non-(FPV) Operator*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Coefficient Typo in the Midpoint Formula (`Section 6`, `\eqref{eq:missing-midpoint}`)

- **Location**: `path_fpv_note20260912.tex` (`arXiv:2609.13906v1`), Section 6 (*Failure of (FPV) through the nonconvex domain closure*), display `\eqref{eq:missing-midpoint}` (line 468).
- **Published statement**: Given
  $$x^+ = 2e_{0,1} - \sum_{b \ge 1} \frac{1}{8^b} e_{b,1}, \qquad x^- = -2e_{0,1} - \sum_{b \ge 1} \frac{1}{8^b} e_{b,1}$$
  (in 1-based within-block indexing; `(b, 0)` in Lean's 0-based indexing), the paper writes
  $$\frac{x^+ + x^-}{2} = -\sum_{b \ge 1} \frac{1}{2^b} e_{b,1} \notin \overline{D}.$$
- **Note**: Because the $(b, 1)$-coefficients of $x^+$ and $x^-$ are both $-8^{-b}$ (whereas $2^{-b}$ are the $(b, 1)$-coefficients of $Ax^+$ and $Ax^-$), averaging $x^+$ and $x^-$ gives
  $$\frac{x^+ + x^-}{2} = -\sum_{b \ge 1} \frac{1}{8^b} e_{b,1}.$$
  In particular, the $(1, 1)$-coordinate (Lean index `(1, 0)`) of $\frac{x^+ + x^-}{2}$ is $-1/8$, not $-1/2$.
- **Impact & Formalization**: The conclusion $\frac{x^+ + x^-}{2} \notin \overline{D}$ and the proof of `Proposition \ref{prop:nonconvexclosure}` remain completely valid, because the corrected midpoint still has $(0, 1)$-coordinate equal to $0$, whereas every element of $\overline{D}$ has $|x_{0,1}| \ge 1$.
  - Counterexample verification: `Papers.arxiv_2609_13906.erratum_midpoint_counterexample` in [`Papers/arxiv_2609_13906/FPVAndSum.lean`](Papers/arxiv_2609_13906/FPVAndSum.lean).
  - Exact amended formula: `Papers.arxiv_2609_13906.midpoint_xPlus_xMinus_apply` and `Papers.arxiv_2609_13906.midpoint_xPlus_xMinus_notMem_closure` in [`Papers/arxiv_2609_13906/FPVAndSum.lean`](Papers/arxiv_2609_13906/FPVAndSum.lean).

## Source & Attribution

- **Title**: *Failure of Rockafellar's Sum Conjecture via an Explicit Non-(FPV) Operator*
- **Author(s)**: Radu Ioan Boț (listed in metadata as Radu Ioan Bot)
- **Copyright**: Copyright © 2026 Radu Ioan Boț (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13906 (`arXiv:2609.13906v1`, `path_fpv_note20260912.tex`, dated 12 September 2026); arXiv `math.FA` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, coordinate identities, operator constructions, lemmas, propositions, theorems, and corollaries of `arXiv:2609.13906v1` in `namespace Papers.arxiv_2609_13906` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`C₀(ℕ × ℕ, ℝ)`, `lp (fun _ : ℕ × ℕ ↦ ℝ) 1`, `ZeroAtInftyContinuousMap.dualEquiv`, `MonotoneOperator.IsDualMonotone`, `MonotoneOperator.IsMaximalDualMonotone`, `MonotoneOperator.IsTypeFPV`, `MonotoneOperator.HasRockafellarSumProperty`, and `VariationalAnalysis.dualNormalCone`).

All proofs are complete, `sorry`-free, and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In particular, both Rockafellar's normal-cone maximal monotonicity theorem (`MonotoneOperator.isMaximalDualMonotone_dualNormalCone`) and the failure of type `(FPV)` (`not_isTypeFPV_botOperator`) are proved unconditionally without external axioms.

## Module Map

- [`Papers/arxiv_2609_13906.lean`](Papers/arxiv_2609_13906/): root module re-exporting all submodules.
- [`Papers/arxiv_2609_13906/Defs.lean`](Papers/arxiv_2609_13906/Defs.lean): countable index set $I = \mathbb{N}_0 \times \mathbb{N}$ (`Index`, using 0-based within-block index `j : ℕ` corresponding to the paper's 1-based $j + 1 \ge 1$), Banach space $X = c_0(I)$ (`SpaceX`), dual space $\ell^1(I)$ (`DualL1`), coordinate formula (`botCoord`), operator domain $D$ (`botDomain`), set-valued operator $A$ (`botOperator`), explicit test family (`examplePoint`), and closed half-space $C = \{x \in X : x_{0,0} \ge -1\}$ (`halfSpaceC`).
- [`Papers/arxiv_2609_13906/Coordinates.lean`](Papers/arxiv_2609_13906/Coordinates.lean): starting and adjacent block recurrences, tail inversion formula, block-sum identity, and dual norm lower bound (`Lemma \ref{lem:coordinates}`); bounded upper-Toeplitz operator $T : \ell^1(\mathbb{N}) \to c_0(\mathbb{N})$ of norm $2$ and lower-triangular operator $H$ (`\eqref{eq:matrixrelation}`–`\eqref{eq:matrix}`); and explicit domain witnesses (`Lemma \ref{lem:examples}`).
- [`Papers/arxiv_2609_13906/Monotonicity.lean`](Papers/arxiv_2609_13906/Monotonicity.lean): quadratic tail-energy identities (`\eqref{eq:energy}`–`\eqref{eq:weightedenergy}`), pairwise duality pairing identity (`\eqref{eq:monopair}`), exact series sum $\sum_{b \ge 1} b^2 4^{-b} = 20/27$ and geometric-series bound (`\eqref{eq:lipschitz}`), same-sign and opposite-sign pairing estimates, and monotonicity of $A$ (`Section 4`).
- [`Papers/arxiv_2609_13906/MaximalMonotone.lean`](Papers/arxiv_2609_13906/MaximalMonotone.lean): linear coordinate variations (`\eqref{eq:free}`, `\eqref{eq:variation}`), candidate recurrence and tail formulas (`\eqref{eq:candidaterecurrence}`–`\eqref{eq:candidatetail}`), scalar inequality (`\eqref{eq:scalarineq}`), exterior first-coordinate bound $|z_{0,0}| > 1$ (`\eqref{eq:outside}`), coordinate recovery (`\eqref{eq:recoveredsums}`–`\eqref{eq:recoveredformula}`), and maximal monotonicity of $A$ (`Section 5`).
- [`Papers/arxiv_2609_13906/FPVAndSum.lean`](Papers/arxiv_2609_13906/FPVAndSum.lean): nonconvexity of $\overline{\dom A}$ and failure of type `(FPV)` (`Proposition \ref{prop:nonconvexclosure}`), maximal monotonicity of $N_C$, interior domain qualification, failure of maximal monotonicity of $A + N_C$, and failure of Rockafellar's sum property in $c_0(I)$ (`Corollary \ref{cor:sum}`), together with the main theorem (`Theorem \ref{thm:main}`).

## Paper-to-Lean Correspondence

| Paper Reference | Description | Lean Declaration (`Papers.arxiv_2609_13906.*`) |
|:--- |:--- |:--- |
| Section 2, `\eqref{eq:domain}`–`\eqref{eq:operator}` | Operator $A : c_0(I) \rightrightarrows \ell^1(I)$ and domain $D$ | `Index`, `SpaceX`, `DualL1`, `botCoord`, `botDomain`, `botL1`, `botFunctional`, `botOperator`, `effectiveDomain_botOperator` |
| Section 2, `Theorem \ref{thm:main}` | Main theorem ($A$ maximally monotone, not type `(FPV)`, exact first-coordinate range, nonconvex $\overline{\dom A}$) | `botOperator_main` |
| Section 3, `Lemma \ref{lem:coordinates}` | Starting identity, recurrence, tail formula, block sum, and $\|Ax\|_1 \ge 2$ | `botCoord_block_zero`, `botCoord_add_succ`, `x_eq_tail_botCoord`, `tsum_botCoord_block`, `norm_botFunctional_ge` |
| Section 3, `\eqref{eq:matrixrelation}`–`\eqref{eq:matrix}` | Upper-Toeplitz operator $T$ ($\|T\| = 2$) and lower-triangular operator $H$ | `upperToeplitzT`, `norm_upperToeplitzT_eq_two`, `lowerTriangularH`, `block_eq_neg_pow_upperToeplitzT`, `botCoord_block_eq_lowerTriangularH` |
| Section 3, `Lemma \ref{lem:examples}` | Explicit domain family $x(t)$ for $|t| > 1$ and outputs $Ax(t)$ | `examplePoint`, `botCoord_examplePoint`, `examplePoint_mem_botDomain`, `firstCoord_image_botDomain` |
| Section 4, `\eqref{eq:energy}`–`\eqref{eq:weightedenergy}` | Quadratic tail-energy identities | `energy_identity`, `weighted_energy_identity` |
| Section 4, `\eqref{eq:monopair}`–`\eqref{eq:lipschitz}` | Pairwise pairing formula, $\sum_{b \ge 1} b^2 4^{-b} = 20/27$, and monotonicity of $A$ | `pairing_botFunctional_sub`, `tsum_sq_mul_inv_four_pow`, `series_inv_pow_diff_sq_le`, `pairing_botFunctional_sub_same_sign`, `pairing_botFunctional_sub_opp_sign`, `botOperator_isDualMonotone` |
| Section 5, `\eqref{eq:free}`–`\eqref{eq:outside}` | Vanishing on $(0, j)$ ($j \ge 1$), candidate recurrence/tail, scalar inequality, and $|z_{0,0}| > 1$ | `pCoord_zero_of_ne_zero`, `pCoord_add_succ`, `z_eq_tail_pCoord`, `candidate_scalar_ineq`, `one_lt_abs_first_coord_of_related` |
| Section 5, `\eqref{eq:recoveredsums}`–`\eqref{eq:recoveredformula}` | Coordinate recovery $p = Az$ and maximal monotonicity of $A$ | `tsum_pCoord_block`, `pCoord_zero_zero_eq`, `pCoord_eq_botCoord`, `botOperator_isDualMaximalMonotone` |
| Section 6, `Proposition \ref{prop:nonconvexclosure}` | Nonconvexity of $\overline{\dom A}$ and failure of type `(FPV)` | `closure_effectiveDomain_subset`, `xPlus`, `xMinus`, `midpoint_xPlus_xMinus_notMem_closure`, `nonconvex_closure_effectiveDomain_botOperator`, `not_isTypeFPV_botOperator` |
| Section 7, `Corollary \ref{cor:sum}` | Failure of maximal monotonicity of $A + N_C$ and Rockafellar's sum property in $c_0(I)$ | `halfSpaceC`, `isDualMaximalMonotone_dualNormalCone_halfSpaceC`, `effectiveDomain_botOperator_inter_interior_nonempty`, `pairing_zero_negEval_sub_botFunctional`, `not_isDualMaximalMonotone_botOperator_add_dualNormalCone`, `botOperator_sum_conjecture_counterexample`, `not_hasRockafellarSumProperty_c0` |
