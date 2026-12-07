# A Hybrid Relaxation-Heuristic Framework for Solving MIP with Binary Variables (`arXiv:2602.00429v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, relaxation bounds, heuristic operators, and solution gap metrics in Zayn Wang, *"A Hybrid Relaxation-Heuristic Framework for Solving MIP with Binary Variables"* (`arXiv:2602.00429v1`). All declarations reside in `namespace Papers.arxiv_2602_00429` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor mathematical discrepancies and typographical conventions encountered when formalizing Zayn Wang, *"A Hybrid Relaxation-Heuristic Framework for Solving MIP with Binary Variables"* (`paper.tex`, `arXiv:2602.00429v1`).

### 1. Closed-Form Surrogate vs. Exact Minimization in the Relaxed Augmented Model (Theorem 2.8, Eqs. (24) and (27))

- **Source location**: `paper.tex`, Section 2.4, Theorem 2.8, Eqs. (24)–(29).
- **Note**: Starting from the initial augmented Lagrangian (Definition 2.7),
  $$\mathcal{L}_{\mathrm{aug}}(\mathbf{x}, \mathbf{b}; \lambda, \lambda_g) = \mathbf{x}^\top Q \mathbf{x} + \mathbf{g}_x(\lambda)^\top \mathbf{x} + \mathbf{g}_b(\lambda)^\top \mathbf{b} - \lambda_a^\top \mathbf{c}_a - \lambda_b^\top \mathbf{c}_b + \lambda_g \|A\mathbf{x} - \mathbf{c}_a\|_2^2,$$
  replacing $Q$ by $\Phi = \mathrm{diagInvL1Matrix}(Q)$ yields a quadratic form in $\mathbf{x}$ with shifted Hessian $\Phi + \lambda_g A^\top A$ and linear term $\mathbf{g}_x(\lambda) - 2\lambda_g A^\top \mathbf{c}_a$. Theorem 2.8 instead substitutes the unaugmented $Q$-minimizer $\hat{\mathbf{x}} = -\frac{1}{2}Q^{-1}\mathbf{g}_x(\lambda)$ (Eq. (27)) into $-\hat{\mathbf{x}}^\top \Phi \hat{\mathbf{x}} + \dots + \lambda_g |A\mathbf{x} - c_a|^2$ (Eq. (24), also writing $\mathbf{x}$ rather than $\hat{\mathbf{x}}$ in the penalty term). When $\lambda_g > 0$ and $A\hat{\mathbf{x}} \neq \mathbf{c}_a$, evaluating Eq. (24) at $\hat{\mathbf{x}}$ does not preserve weak duality: the penalty term $\lambda_g \|A\hat{\mathbf{x}} - \mathbf{c}_a\|_2^2$ can push the surrogate objective strictly above the primal optimal value.
- **Formalization and counterexample (`Papers/arxiv_2602_00429/DualityAndAugmented.lean`)**:
  - `Papers.arxiv_2602_00429.augmHeuristicObj` formalizes the closed-form surrogate of Eq. (24) evaluated at $\hat{\mathbf{x}} = \mathrm{dualXHat}(Q, q, A, \lambda_a, \lambda_l, \lambda_u)$.
  - `Papers.arxiv_2602_00429.exists_augmHeuristicObj_gt_primOptimalVal` constructs an explicit `Fin 1` instance ($Q = [1]$, $q = [0]$, $A = [1]$, $c_a = [1]$, $L = [0]$, $U = [1]$, $B = [1]$, $c_b = [1]$, $\lambda = 0$, $\lambda_g = 2$) satisfying all standing hypotheses (`Q.PosDef`, primal feasibility, dual feasibility, `0 < lamG`), where the primal optimal value is $1$ (`x = [1], b = [1]`), $\hat{\mathbf{x}} = [0]$, and `augmHeuristicObj = 2 > 1`.
  - `Papers.arxiv_2602_00429.diagAugmDualObj` and `Papers.arxiv_2602_00429.diagAugmDualObj_le_primObj` formalize the exact minimization of the $\Phi$-replaced augmented Lagrangian with shifted Hessian $\Phi + \lambda_g A^\top A$, proving that weak duality $\mathrm{diagAugmDualObj} \le \mathrm{primObj}$ holds unconditionally for all $\lambda_g \ge 0$.

### 2. Omitted Unit-Box Constraints in the Linear Relaxation (Definition 2.3, Eq. (16))

- **Source location**: `paper.tex`, Section 2.2, Definition 2.3, Eq. (16).
- **Note**: In relaxing the binary domain $\mathbf{b} \in \mathbb{B}^n = \{0, 1\}^n$ to continuous variables $\mathbf{b}_\mathbb{R}$, Eq. (16) states $\mathbf{x}, \mathbf{b}_\mathbb{R} \in \mathbb{R}^n$ without explicitly listing the box constraints $\mathbf{0} \le \mathbf{b}_\mathbb{R} \le \mathbf{1}$.
- **Formalization (`Papers/arxiv_2602_00429/LinearRelaxation.lean`)**: Both variants are formalized—`Papers.arxiv_2602_00429.IsLineRelaxFeasible` (without explicit $[0,1]^n$ bounds) and `Papers.arxiv_2602_00429.IsLineBoxRelaxFeasible` (with $0 \le b_{\mathbb{R}, i} \le 1$)—and `Papers.arxiv_2602_00429.lineRelaxOptimalVal_le_lineBoxRelaxOptimalVal` together with `Papers.arxiv_2602_00429.lineBoxRelaxOptimalVal_le_primOptimalVal` establish the full relaxation inequality chain.

### 3. Subscript Typography in the Binary Gap Equation (Section 4.4.1, Eq. (30))

- **Source location**: `paper.tex`, Section 4.4.1, Eq. (30).
- **Note**: Eq. (30) typesets $\mathbf{g}^{\mathrm{Ours}} = \mathbf{b}^{\mathrm{Augm}} - \mathbf{b}^{\mathrm{Gurobi}}$ (repeating the superscript $\mathrm{Augm}$ from the preceding line) where $\mathbf{b}^{\mathrm{Ours}} - \mathbf{b}^{\mathrm{Gurobi}}$ is intended by the surrounding text.
- **Formalization (`Papers/arxiv_2602_00429/HeuristicAndGaps.lean`)**: `Papers.arxiv_2602_00429.binaryDiffVec` and `Papers.arxiv_2602_00429.binaryGap` are parameterized directly over arbitrary candidate and reference binary vectors `bRelax bRef : ι → ℝ`.

## Source & Attribution

- **Title**: *A Hybrid Relaxation-Heuristic Framework for Solving MIP with Binary Variables*
- **Author(s)**: Zayn Wang
- **Copyright**: Copyright © 2026 Zayn Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.00429 (`arXiv:2602.00429v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

### Formalized Content

1. **`Papers/arxiv_2602_00429/PrimalAndMV.lean`** — *Portfolio and Primal MIQP Models (Sections 1.2 & 2.1)*:
   - Binary indicator vectors (`IsBinaryVec`, `finsetIndicator`) and finiteness of binary configurations over finite index types (`finite_setOf_isBinaryVec`).
   - Cardinality-constrained Mean-Variance portfolio optimization model (`mvObj`, `IsMVFeasible`, `mvOptimalVal`, `IsMVOptimal`; Definition 1.1, Eqs. (1)–(6)).
   - General binary-constrained mixed-integer quadratic/linear programming model `(Prim)` (`primObj`, `IsPrimFeasible`, `primOptimalVal`, `IsPrimOptimal`; Theorem 2.1, Eqs. (7)–(11)), including MILP specialization (`primObj_zero_mat`) and lower-boundedness (`bddBelow_primObj`).
   - Fixed-binary continuous QP restriction (`IsPrimXFeasible`, `existsUnique_isMinOn_primX_of_posDef`) and global MIQP attainment under positive definiteness (`exists_isPrimOptimal_of_posDef`).
   - Exact embedding of `(MV)` into `(Prim)` (`mvPrimA`, `mvPrimCa`, `mvPrimL`, `mvPrimU`, `mvPrimB`, `mvPrimCb`, `isPrimFeasible_mv_iff`, `mvOptimalVal_eq_primOptimalVal`, `isMVOptimal_iff_isPrimOptimal`; Theorem 2.2), instantiated on a concrete non-diagonal `Fin 3` portfolio witness (`exists_mvWitness_optimal`).

2. **`Papers/arxiv_2602_00429/DiagonalBound.lean`** — *Diagonal Loewner Lower Bound (Section 2.3)*:
   - Construction of the inverse-$\ell_1$-row-sum diagonal matrix $\Phi_{i,i} = (\sum_k |Q^{-1}_{i,k}|)^{-1}$ (`diagInvL1Matrix`) for symmetric positive-definite $Q$ (Theorem 2.6, following Xu et al., 2024).
   - Proofs of strict positive definiteness $0 < \Phi$ (`posDef_diagInvL1Matrix`), Loewner domination $\Phi \le Q$ (`posSemidef_sub_diagInvL1Matrix`) via weak row diagonal dominance of $\Phi^{-1} - Q^{-1}$, quadratic-form inequalities (`dotProduct_mulVec_diagInvL1Matrix_le`, `dotProduct_mulVec_inv_le_diagInvL1Matrix_inv`), exactness on diagonal matrices (`diagInvL1Matrix_diagonal`), and concrete non-diagonal `Fin 2` and `Fin 3` witnesses.

3. **`Papers/arxiv_2602_00429/LinearRelaxation.lean`** — *Linear Relaxation and Top-$k$ Discretization (Section 2.2)*:
   - Continuous linear relaxation `(Line)` (`IsLineRelaxFeasible`, `lineRelaxOptimalVal`) and $[0,1]^n$ box-bounded relaxation (`IsLineBoxRelaxFeasible`, `lineBoxRelaxOptimalVal`; Definition 2.3, Eqs. (12)–(16)).
   - Relaxation lower-bound hierarchy (`lineRelaxOptimalVal_le_lineBoxRelaxOptimalVal`, `lineBoxRelaxOptimalVal_le_primOptimalVal`) and `(MV)` specialization (`isLineBoxRelaxFeasible_mv_iff`).
   - Top-$k$ subset selection and binary discretization (`IsTopKSelection`, `lineDiscretize`, `exists_isTopKSelection`, `sum_le_sum_of_isTopKSelection`; Eq. (17)), demonstrated on the `Fin 3` witness.

4. **`Papers/arxiv_2602_00429/DualityAndAugmented.lean`** — *Lagrangian Dual and Augmented Models (Sections 2.3–2.4)*:
   - Initial Lagrangian (`primLagrangian`, `primLagrangian_eq_grouped`, `primLagrangian_le_primObj`; Definition 2.4).
   - Closed-form dual objective for positive-definite $Q$ via unconstrained quadratic minimization and binary coordinate minimization (`dualXHat`, `dualBinaryOpt`, `IsDualFeasible`, `dualObj`, `dualOptimalVal`; Theorem 2.5, Eq. (22)), together with weak duality (`dualObj_le_primObj`, `dualOptimalVal_le_primOptimalVal`).
   - $\Phi$-diagonalized dual relaxation (`diagDualObj`, `diagDualOptimalVal`) and the lower-bound chain $\mathrm{Dual}_\Phi \le \mathrm{Dual} \le \mathrm{Prim}$ (`diagDualObj_le_dualObj`, `diagDualOptimalVal_le_dualOptimalVal`; Theorem 2.6).
   - Initial augmented Lagrangian (`augmLagrangian`; Definition 2.7), exact shifted-Hessian $\Phi$-augmented relaxation (`augmHessian`, `diagAugmDualObj`, `diagAugmDualObj_le_primObj`), and the paper's closed-form heuristic surrogate (`augmHeuristicObj`; Theorem 2.8, Eq. (24)).

5. **`Papers/arxiv_2602_00429/HeuristicAndGaps.lean`** — *Heuristic Operators and Gap Metrics (Sections 3 & 4.4)*:
   - Fixed-binary QP fitness function (`primXOptimalVal`, `primXOptimalVal_eq_of_posDef`, `primOptimalVal_le_primXOptimalVal`; Section 3.2).
   - Genetic algorithm stopping criterion (`gaFitnessSpreadRatio`, `SatisfiesGAStopCriterion`) and cardinality-preserving crossover (`gaCrossoverSet`, `gaCrossoverSet_card`; Section 3.2).
   - Swap mutation and 1-swap neighborhood search (`swapBinaryVec`, `IsOneSwapNeighbor`, `neighborhoodSearch_strictAnti`, `neighborhoodSearch_injective`; Sections 3.2–3.3).
   - Binary gap metric (`binaryDiffVec`, `binaryGap`, metric axioms, and integrality `(S \ T).card` for equal-cardinality subsets; Section 4.4.1) and relative objective gap (`objectiveGap`, `objectiveGap_primX_nonneg`; Section 4.4.2).

### Scope Exclusions and Statement Notes

- Empirical benchmarks, dataset tables (OR-Library Hang Seng, DAX 100, FTSE 100, S&P 100, Nikkei 225), and solver timing experiments (Sections 4.1–4.3) are computational evaluations rather than mathematical theorems and are omitted.
- Minor formula discrepancies in Definition 2.3, Theorem 2.8, and Section 4.4.1 are documented in `## Formalization Notes`.
