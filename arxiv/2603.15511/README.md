# Formalization of `arXiv:2603.15511v1` (*Some general results on risk budgeting portfolios*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record factual mathematical discrepancies observed when formalizing `fassino_uberti_manuscript.tex` (`arXiv:2603.15511v1`), together with compiling counterexamples on genuine carriers in [`Errata.lean`](Papers/arxiv_2603_15511/Errata.lean) and exact repairs in the main formalization modules.

1. **Reversed contraction inequality in Theorem 1 (line 221) and Remark 2 (line 262)**
   - **Compiled source**: Line 221 states the contraction condition as $\|\Delta(\mathbf{x}_n)\|_2 \ge L \|\Delta(\mathbf{x}_{n+1})\|_2$ with $0 < L < 1$ (and Remark 2 at line 262 writes $\|\Delta(\mathbf{x}_n)\|_2 \le L \|\Delta(\mathbf{x}_{n+1})\|_2$), whereas line 228 and Eq. `(4)` (line 230) in the proof apply $\|\Delta(\mathbf{x}_{n+1})\|_2 \le L \|\Delta(\mathbf{x}_n)\|_2$.
   - **Counterexample (`erratum_main_reversed_inequality_counterexample`, `erratum_remark_reversed_inequality_counterexample` in [`Errata.lean`](Papers/arxiv_2603_15511/Errata.lean))**: For $N = 2$, continuous $\mathrm{RC}(\mathbf{x}) = \mathbf{x}$, $\mathbf{x}^b = (1/2, 1/2) \in \mathring{S}$ (with unique risk budgeting portfolio $\mathbf{x}^b$), $\mathbf{x}_0 = (1, 0) \in S$, and $L = 1/2$:
     - With constant step $k(\mathbf{x}) = -2$, every iterate stays in $S$ (alternating $(1, 0)$ and $(0, 1)$), so $\|\Delta(\mathbf{x}_n)\|_2 \ge \frac{1}{2} \|\Delta(\mathbf{x}_{n+1})\|_2$ holds for all $n$, yet $\Delta(\mathbf{x}_n) \not\to \mathbf{0}$ and $\{\mathbf{x}_n\}$ is not Cauchy.
     - With $k(\mathbf{x}) = 1$, $\|\Delta(\mathbf{x}_n)\|_2 = \frac{1}{2} \|\Delta(\mathbf{x}_{n+1})\|_2$ holds (satisfying both line 221 and line 262), while $\Delta(\mathbf{x}_n)$ diverges and $\{\mathbf{x}_n\}$ is not Cauchy.
   - **Formalization**: Replace the reversed inequality by $\|\Delta(\mathbf{x}_{n+1})\|_2 \le L \|\Delta(\mathbf{x}_n)\|_2$ ($0 \le L < 1$), as formalized in `tendsto_riskDelta_zero_and_cauchySeq` and `tendsto_riskDelta_rbIterate_and_cauchySeq` in [`GeneralRiskBudgeting.lean`](Papers/arxiv_2603_15511/GeneralRiskBudgeting.lean).

2. **Quartic and cubic step-selection equivalences (preceding Theorem 4, line 451)**
   - **Compiled source**: Line 451 states that $Q(k_n) < 0$ is equivalent to $\|\Delta(\mathbf{x}_{n+1})\|_2^2 \le L^2 \|\Delta(\mathbf{x}_n)\|_2^2$ and that $C(k_n) < 0$ is equivalent to $\|\Delta(\mathbf{x}_{n+1})\|_2^2 \le \|\Delta(\mathbf{x}_n)\|_2^2$.
   - **Mathematical discrepancy & counterexamples ([`Errata.lean`](Papers/arxiv_2603_15511/Errata.lean))**: By lines 470–489, the exact identities are $\|\Delta(\mathbf{x}_{n+1})\|_2^2 - L^2 \|\Delta(\mathbf{x}_n)\|_2^2 = Q(k_n)$ and $\|\Delta(\mathbf{x}_{n+1})\|_2^2 - \|\Delta(\mathbf{x}_n)\|_2^2 = k_n C(k_n)$.
     - Missing factor $k_n$ in the cubic condition (`erratum_cubic_sign_counterexample`, `erratum_cubic_sign_no_quartic_roots_counterexample`): For $N = 2$, $V = I_2$, $\mathbf{x}^b = (1/2, 1/2)$, $\mathbf{x} = (3/4, 1/4) \in \mathring{S}$, $k_1 = -3$ gives $C(-3) < 0$ while $\|\Delta(\mathbf{x}_1)\|_2^2 > \|\Delta(\mathbf{x})\|_2^2$, and $k_2 = -1$ gives $C(-1) > 0$ while $\|\Delta(\mathbf{x}_2)\|_2^2 = 0 < \|\Delta(\mathbf{x})\|_2^2$. The same dual failure occurs in $N = 3$ on an instance where $Q(k)$ has no real roots.
     - Strict vs. non-strict boundary in the quartic condition (`erratum_quartic_strict_boundary_counterexample`): at $k = -1/2$ with $L = 1/2$, $Q(-1/2) = 0$ (so $\neg(Q(-1/2) < 0)$) while $\|\Delta(\mathbf{x}_{n+1})\|_2^2 = L^2 \|\Delta(\mathbf{x}_n)\|_2^2$.
   - **Formalization**: Use $Q(k_n) \le 0 \iff \|\Delta(\mathbf{x}_{n+1})\|_2 \le L \|\Delta(\mathbf{x}_n)\|_2$ (`stdDevQuartic_le_zero_iff`) and $k_n C(k_n) \le 0 \iff \|\Delta(\mathbf{x}_{n+1})\|_2 \le \|\Delta(\mathbf{x}_n)\|_2$ (`mul_stdDevCubic_le_zero_iff`) in [`StdDevRiskBudgeting.lean`](Papers/arxiv_2603_15511/StdDevRiskBudgeting.lean).

3. **Coordinate positivity of $\mathbf{x}^b$ in Theorem 7 (line 539) and Corollary 1 (line 548)**
   - **Compiled source**: Theorem 7 (line 539) states $\mathbf{x}^b \in \mathbb{R}^N$ without positivity, and Corollary 1 (line 548) states $\mathbf{x}^b \in S$ without strict positivity.
   - **Counterexamples (`erratum_oleary_boundary_and_negative_counterexamples` in [`Errata.lean`](Papers/arxiv_2603_15511/Errata.lean))**:
     - For $N = 1$, $V = [1] \succ 0$, and $\mathbf{x}^b = [-1] \in \mathbb{R}^1$, $\mathrm{diag}(\mathbf{y}) V \mathbf{y} = \mathbf{x}^b$ has zero solutions.
     - For $N = 2$, $V = I_2 \succ 0$, and $\mathbf{x}^b = (1, 0) \in S$, $\mathrm{diag}(\mathbf{y}) V \mathbf{y} = \mathbf{x}^b$ has exactly $2 \ne 2^2$ solutions $\{(\pm 1, 0)\}$.
     - For $N = 2$, $V = \left[\begin{smallmatrix} 1 & -2 \\ -2 & 5 \end{smallmatrix}\right] \succ 0$, and boundary budget $\mathbf{x}^b = (1, 0) \in S \setminus \mathring{S}$, both $\mathbf{x}_1 = (1, 0) \in S$ and $\mathbf{x}_2 = (5/7, 2/7) \in \mathring{S}$ are distinct fixed points of $G$ in $S$.
   - **Formalization**: Assume $\forall i,\, x^b_i > 0$ in Theorem 7 (`oleary_matrix_scaling`) and $\mathbf{x}^b \in \mathring{S}$ in Corollary 1 (`existsUnique_fixedPoint_stdDev_of_posDef`), matching O'Leary (2003, Theorem 1 and Corollary 1), formalized in [`OLearyScaling.lean`](Papers/arxiv_2603_15511/OLearyScaling.lean).

4. **Minor presentation note (Example 1, lines 394 and 402)**
   - The 4-decimal rounded portfolios printed in lines 394 and 402 sum to $1.0001$ rather than $1$. Both the literal printed vectors (`exampleOne_printed_negative_rc_and_decrease`) and the unit-sum interior simplex vectors obtained by replacing $0.3147$ with $0.3146$ (`exampleOne_simplex_negative_rc_and_decrease`) are verified in [`StdDevRiskBudgeting.lean`](Papers/arxiv_2603_15511/StdDevRiskBudgeting.lean), exhibiting the same negative marginal risk contribution and decrease property.

## Source & Attribution

- **Title**: *Some general results on risk budgeting portfolios*
- **Author(s)**: Claudia Fassino, Pierpaolo Uberti
- **Copyright**: Copyright © 2026 Claudia Fassino, Pierpaolo Uberti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.15511 (`arXiv:2603.15511v1`); arXiv q-fin.PM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every** compiled mathematical definition, construction, remark, numerical example, algorithm, lemma, proposition, theorem, and corollary in Sections 2 and 3 of `fassino_uberti_manuscript.tex` (`arXiv:2603.15511v1`), **strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)** with zero `sorry`s.

- **Conditional / sharpened boundaries**:
  - **Theorem 1 (line 221)** is formalized in repaired contraction form (`‖Δ(x_{n+1})‖ ≤ L * ‖Δ(x_n)‖`, `0 ≤ L < 1`, matching Eq. `(4)` of the proof) rather than the literal reversed inequality in line 221; see `## Formalization Notes`.
  - **Theorem 7 (lines 538–545)** and **Corollary 1 (lines 547–566)** are formalized under the sharp coordinate-positivity hypothesis `x_b > 0` (`x_b ∈ interiorPortfolioSimplex N` for Corollary 1), matching the positive-orthant matrix-scaling hypothesis of O'Leary (2003); see `## Formalization Notes`.
  - **Line 451** polynomial equivalences are formalized as exact norm-square identities (`stdDevQuartic_le_zero_iff`, `mul_stdDevCubic_le_zero_iff`) matching the proof body (lines 470–489).
  - **Empirical benchmarks (Section 4, Tables 1–2)**: MATLAB runtime/accuracy Monte Carlo benchmarks against `fmincon`/`lsqnonlin` are empirical timing experiments rather than mathematical theorems and are outside formal proof scope.

## Canonical Shared Carriers & Extracted Reusable Theory

All paper declarations live strictly inside `namespace Papers.arxiv_2603_15511` and build on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Portfolio simplex $S$ and interior $\mathring{S}$: `Convexity.StdSimplex ℝ (Fin N)` and `EuclideanSpace ℝ (Fin N)`.
- Relative boundary $S \setminus \mathring{S}$: `TauCeti.stdSimplexBoundary (Fin N)`.
- Covariance matrices and positivity: `Matrix (Fin N) (Fin N) ℝ`, `Matrix.PosDef`.
- Functional-analytic and spectral infrastructure: `IsCompactOperator`, `Module.End.HasEigenvalue`, `Dynamics.leraySchauderIndex`.

Two genuinely paper-independent general theorems cited by the paper were proved from scratch in `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `PaperLib.Dynamics.FixedPoints.KelloggUniqueness` (`Dynamics.existsUnique_fixedPoint_kellogg`, `Dynamics.existsUnique_fixedPoint_kellogg_finiteDimensional`): Kellogg's uniqueness theorem (1976) for compact $C^1$ self-maps on convex open domains in real Banach spaces and its finite-dimensional specialization, via the Granas–Leray–Schauder fixed-point index.
- `PaperLib.LinearAlgebra.Matrix.PosDefScaling` (`Matrix.PosDef.existsUnique_orthant_diag_mulVec_eq`, `Matrix.PosDef.ncard_diag_mulVec_eq`, `Matrix.PosDef.ncard_diagonal_rowSum_eq`): O'Leary's theorem (2003) on unique diagonal scaling of symmetric positive definite matrices to prescribed positive row sums across all $2^N$ open orthants.

## Module Map

| Module | Source Coverage | Key Lean Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2603_15511.GeneralRiskBudgeting`](Papers/arxiv_2603_15511/GeneralRiskBudgeting.lean) | Sec. 2.1, 2.2, 2.4 (Theorems 1–2, Algorithm 1, Remarks 1, 3, 4) | `portfolioSimplex`, `IsRiskBudgetingPortfolio`, `riskDelta`, `rbIterate`, `tendsto_riskDelta_zero_and_cauchySeq`, `riskDelta_limit_eq_zero`, `exists_riskBudgetingPortfolio_of_contraction`, `rbAlgoRun`, `exists_norm_riskDelta_rbAlgoRun_le_tol` |
| [`Papers.arxiv_2603_15511.KelloggUniqueness`](Papers/arxiv_2603_15511/KelloggUniqueness.lean) | Sec. 2.3 (Theorem 3, relative-interior simplex uniqueness & convergence) | `kellogg_fixedPoint_uniqueness`, `simplexTangentSubspace`, `simplexRelOpen`, `simplexChart`, `existsUnique_fixedPoint_portfolioSimplex_kellogg`, `tendsto_rbIterate_unique_riskBudgetingPortfolio_kellogg` |
| [`Papers.arxiv_2603_15511.StdDevRiskBudgeting`](Papers/arxiv_2603_15511/StdDevRiskBudgeting.lean) | Sec. 3.1 & Theorem 8 in Sec. 3.2 (Remark 5, Example 1, quartic/cubic steps, Theorems 4–6, Theorem 8) | `stdDevRiskContrib`, `portfolioVariance`, `portfolioStdDev`, `exampleOneCovMatrix_posDef`, `stdDevQuartic`, `stdDevCubic`, `tendsto_riskDelta_stdDev_zero`, `cauchySeq_stdDev_iterate`, `stdDevRiskContrib_limit_eq`, `mem_portfolioSimplex_step_stdDev_iff_le_inf'` |
| [`Papers.arxiv_2603_15511.OLearyScaling`](Papers/arxiv_2603_15511/OLearyScaling.lean) | Sec. 3.2 (Theorem 7, Corollary 1, end-to-end synthesis) | `oleary_matrix_scaling`, `existsUnique_riskDelta_stdDev_zero_of_posDef`, `existsUnique_fixedPoint_stdDev_of_posDef`, `existsUnique_riskBudgetingPortfolio_stdDev_of_posDef`, `tendsto_stdDev_iterate_unique_riskBudgetingPortfolio_of_normrest` |
| [`Papers.arxiv_2603_15511.Errata`](Papers/arxiv_2603_15511/Errata.lean) | Counterexamples to literal statements in `arXiv:2603.15511v1` | `erratum_main_reversed_inequality_counterexample`, `erratum_remark_reversed_inequality_counterexample`, `erratum_cubic_sign_counterexample`, `erratum_cubic_sign_no_quartic_roots_counterexample`, `erratum_quartic_strict_boundary_counterexample`, `erratum_oleary_boundary_and_negative_counterexamples` |
| [`Papers.arxiv_2603_15511`](Papers/arxiv_2603_15511/) | Root export module | Imports and re-exports all submodules above |
