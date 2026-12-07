# First-Order Approximations of Multifunctions Defined Implicitly by Split Feasibility Problems (`arXiv:2608.28319`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Amos Uderzo, *"First-order approximations of multifunctions defined implicitly by 'split' feasibility problems with applications to optimization"*, `arXiv:2608.28319` (`Gian.tex`).

### 1. Closure Topology in the Dual Cone Preimage–Intersection Rule (Section 2, Equation `(1)`)

- **Compiled location**: `Gian.tex`, lines 417–419.
- **Note**: For a bounded linear operator $A \in \mathcal{L}(X, Y)$ between Banach spaces and closed convex cones $K \subseteq X$, $H \subseteq Y$, Equation `(1)` states
  $$(K \cap A^{-1}(H))^* = \operatorname{cl}[K^* + A^*(H^*)],$$
  where $\operatorname{cl}$ denotes closure in the dual norm topology on $X^*$ (introduced in the preceding paragraph on line 402; compare also the citation to Schirotzek, *Nonsmooth Analysis*, Lemma 2.4.1, which uses the weak-$*$ closure $\operatorname{cl}^{w^*}$). In non-reflexive Banach spaces, $K^* + A^*(H^*)$ is weak-$*$ dense in $(K \cap A^{-1}(H))^*$ without necessarily being norm-dense.
- **Counterexample**: Formalized in `Papers.arxiv_2608_28319.counterexample_dconecalrule_norm_closure` ([Optimality.lean](Papers/arxiv_2608_28319/Optimality.lean)). Take $X = Y = \ell^1(\mathbb{N}, \mathbb{R})$, $K = X$, $H = \{0\}$, and $(Ax)_n = 2^{-n} x_n$. Both $K$ and $H$ are closed convex cones containing $0$, and $(K \cap A^{-1}(H))^* = \{0\}^* = (\ell^1)^*$. However, $K^* = \{0\}$ and $A^*(H^*) = \operatorname{range}(A^*)$, so every element in the norm closure of $K^* + A^*(H^*)$ has coordinates decaying to $0$ as $n \to \infty$, excluding the continuous summation functional $x \mapsto \sum_{n=0}^{\infty} x_n$.
- **Resolution**: Replacing the norm closure by the weak-$*$ closure yields the valid identity
  $$(K \cap A^{-1}(H))^* = \operatorname{cl}^{w^*}(K^* + A^*(H^*)),$$
  proved in `VariationalAnalysis.polarCone_inter_preimage_eq_weakStarClosure` ([RobinsonUrsescu.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/VariationalAnalysis/RobinsonUrsescu.lean)). Moreover, in the applications within the paper (`thm:convspecase`, `pro:noptcond1`, `pro:noptcond2`), Robinson's interior qualification condition holds, under which the sum $K^* + A^*(H^*)$ is already closed without taking any closure (`VariationalAnalysis.polarCone_inter_eq_add_of_robinson` and `Papers.arxiv_2608_28319.graphicalOptCond_no_closure`).

### 2. Omitted Preimage Operator and Infimal Convolution Variable in the Componentwise Optimality Condition (Section 4, Proposition 4.3, Equation `(4.9)`)

- **Compiled location**: `Gian.tex`, lines 1510–1513 and lines 1559–1560.
- **Note**: In the proof of Proposition 4.3 (lines 1537–1539), the author correctly evaluates the support function of the intersection pointwise in $u \in P$ via dual-space infimal convolution in $v^* \in X^*$:
  $$\sigma_{v^*}(-DC(\bar p \mid \bar x)(u) \cap -A^{-1}(DQ(\bar p \mid A(\bar x))(u))) = \sigma_{v^*}(-DC(\bar p \mid \bar x)(u)) \mathbin{\Box} \sigma_{v^*}(-A^{-1}(DQ(\bar p \mid A(\bar x))(u))).$$
  When writing the functional expression without the argument $(u)$ in Equation `(4.9)` (lines 1511–1512) and in the penultimate display (lines 1559–1560), the preimage operator $A^{-1}$ was omitted from the second term and the infimal convolution symbol $\Box$ was placed between two functions of $u \in P$ rather than over $v^* \in X^*$ at each fixed $u \in P$:
  $$-u^* \in \partial\bigl(-[\sigma_{v^*}(-DC(\bar p \mid \bar x)) \mathbin{\Box} \sigma_{v^*}(-DQ(\bar p \mid A(\bar x)))]\bigr)(0).$$
- **Counterexample**: Formalized in `Papers.arxiv_2608_28319.counterexample_optcon2_primal_infconv` ([Optimality.lean](Papers/arxiv_2608_28319/Optimality.lean)). Take $P = X = Y = \mathbb{R}$, $A = \operatorname{id}_{\mathbb{R}}$, $C(p) = (-\infty, p]$, $Q(p) = (-\infty, 2p]$, and $\vartheta(p, x) = 2p - x$. At $(\bar p, \bar x) = (0, 0)$, all hypotheses of Proposition 4.3 hold and $w^* = (2, -1) \in \widehat{\partial}^+ \vartheta(0, 0)$ (so $u^* = 2$, $v^* = -1$). Evaluating the primal infimal convolution over $u \in \mathbb{R}$ at $0$ gives
  $$\inf_{u \in \mathbb{R}} \bigl(\sigma_{-1}(-(-\infty, -u]) + \sigma_{-1}(-(-\infty, 2u])\bigr) = \inf_{u \in \mathbb{R}} (-u + 2u) = -\infty,$$
  so the negated functional takes the value $+\infty$ at $0$ and its convex subdifferential at $0$ is empty, excluding $-u^*$.
- **Resolution**: Defining the dual-space infimal convolution functional pointwise in $u \in P$ by
  $$\psi_{v^*}(u) := \bigl(\sigma_{v^*}(-DC(\bar p \mid \bar x)(u)) \mathbin{\Box} \sigma_{v^*}(-A^{-1}(DQ(\bar p \mid A(\bar x))(u)))\bigr)(v^*)$$
  (`Papers.arxiv_2608_28319.dualSplitSupport`), the conclusion $-u^* \in \partial(-\psi_{v^*})(0)$ holds unconditionally under the hypotheses of Proposition 4.3 (`Papers.arxiv_2608_28319.componentwiseOptCond` in [Optimality.lean](Papers/arxiv_2608_28319/Optimality.lean)).

## Source & Attribution

- **Title**: *First-order approximations of multifunctions defined implicitly by "split" feasibility problems with applications to optimization*
- **Author(s)**: Amos Uderzo
- **Copyright**: Copyright © 2026 Amos Uderzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.28319 (`arXiv:2608.28319v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of all definitions, constructions, propositions, theorems, corollaries, and examples from Amos Uderzo's paper *"First-order approximations of multifunctions defined implicitly by 'split' feasibility problems with applications to optimization"* (`arXiv:2608.28319`, `Gian.tex`), together with general variational-analysis prerequisites in `PaperLib/`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

### Paper Modules (`Papers.arxiv_2608_28319`)

- [Papers/arxiv_2608_28319.lean](Papers/arxiv_2608_28319/): umbrella module exporting all paper declarations.
- [Papers/arxiv_2608_28319/SplitFeasibility.lean](Papers/arxiv_2608_28319/SplitFeasibility.lean):
  - Standing convexity, closedness, and nonemptiness assumptions `(a₁)` (`IsSplitFeasibleData`), parameterized split feasibility solution map `S(p) = C(p) ∩ A(p, ·)⁻¹(Q(p))` (`solutionMap`), and pointwise lower semicontinuity (`IsLowerSemicontinuousAtPt`).
  - Residual merit function `ν(p, x) = d(A(p, x), Q(p)) + d(x, C(p))` (`meritAQ`, `meritC`, `meritFun`), closed thickenings (`closedThickening`), dual regularity moduli `τ_{A,Q}`, `τ_C`, `τ` (`dualRegTauAQ`, `dualRegTauC`, `dualRegTau`), and the dual regularity condition `(DRC)` (`SatisfiesDRC`).
  - Solverbo-type error bound theorem (`errorBound_solutionMap`, Theorem 2.1 / `thm:Solverbo`), local solvability and lower semicontinuity corollary (`localSolvability_and_lsc_of_drc`), 2D rotation split feasibility examples (`rot2D`, `solutionMap_rot2D_spheres_eq_empty`, `solutionMap_rot2D_ray_sphere`, `solutionMap_rot2D_ray_quarterBall`, Example 2.1 / `ex:SFPpex1`), and the linear differential system example (`odeSplitOp`, `odeSolutionSet`, `mem_odeSolutionSet_iff`, `zero_mem_odeSolutionSet_zero`, Example 2.2 / `ex:SFPpex2`).
- [Papers/arxiv_2608_28319/Approximations.lean](Papers/arxiv_2608_28319/Approximations.lean):
  - Sublinearity of support functions and concavity / positive homogeneity of `u ↦ σ_{F(u)}(x*)` (`supportFun_sublinear`, `concave_supportFun_setValued`, `posHom_supportFun_setValued`, Remark 2.1 / `rem:concsupF`).
  - Preimage composition `A⁻¹ ∘ Q` (`preimageComp`, `isClosed_graph_preimageComp`, `convex_graph_preimageComp`) and graphical derivative chain rule (`graphicalDeriv_preimageComp_eq`, Lemma 3.1 / `lem:A-1Q`).
  - Value-wise Bouligand tangent cone formula (`posTangentConeAt_solutionMap_eq`, Proposition 3.1 / `pro:appval`).
  - Exact graphical derivative and protodifferentiability in the convex parameter-independent case (`isClosed_graph_solutionMap_const`, `convex_graph_solutionMap_const`, `graphicalDeriv_solutionMap_const_eq`, `isProtodifferentiableAt_solutionMap_of_convex`, Theorem 3.1 / `thm:convspecase`).
  - Outer graphical derivative inclusion (`graphicalDeriv_solutionMap_subset`, Theorem 3.2 / `thm:outapproxDSolv`), B-derivative specialization (`graphicalDeriv_solutionMap_subset_of_bDeriv`), and the 2D exactness-failure example (`solutionMap_exactnessFailure_eq`, `graphicalDeriv_solutionMap_exactnessFailure_ssubset`).
  - Inner graphical derivative inclusions via interior displacement cones (`graphicalDeriv_inter_interiorGraphicalDeriv_subset_solutionMap`, `interiorGraphicalDeriv_inter_graphicalDeriv_subset_solutionMap`, Theorem 3.3 / `thm:inapproxDSolv`) and closure refinements.
  - Stability of `(DRC)` (`satisfiesDRC_eventually_of_satisfiesDRC`), data-derivative modulus (`dataDerivBound`), and the Aubin Lipschitz modulus upper bound (`aubinBound_solutionMap_le`, `hasAubinPropertyAt_solutionMap_of_derivBound`, Corollary 3.1 / `Corollary 3.9`).
- [Papers/arxiv_2608_28319/Optimality.lean](Papers/arxiv_2608_28319/Optimality.lean):
  - Local solutions to mathematical programs with split feasibility constraints `(MPSFC)` (`IsLocalSolMPSFC`) and exact penalization necessary optimality condition (`exactPenalization_localMin`, `exactPenalization_localMin_of_lt_top`, Proposition 4.1 / `pro:noptcond0`).
  - Graphical necessary optimality condition via Fréchet upper subdifferentials (`prodLiftOp`, `graphicalOptCond_no_closure`, `graphicalOptCond`, Proposition 4.2 / `pro:noptcond1`).
  - Repaired componentwise necessary optimality condition (`dualSplitSupport`, `componentwiseOptCond`, Proposition 4.3 / `pro:noptcond2`).
  - Formal counterexamples for the two formalization notes (`counterexample_dconecalrule_norm_closure`, `counterexample_optcon2_primal_infconv`) and a joint non-vacuity witness (`nonvacuity_mpsfc_witness`).

### Reusable Variational Analysis Modules (`PaperLib/`)

- [PaperLib/Optimization/VariationalAnalysis/InteriorDisplacementCone.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/VariationalAnalysis/InteriorDisplacementCone.lean): interior displacement cone `I(S; x)`, interior graphical derivative `D_I F(p | x)(u)`, and asymptotic radial characterization.
- [PaperLib/Optimization/VariationalAnalysis/RobinsonUrsescu.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/VariationalAnalysis/RobinsonUrsescu.lean): Robinson–Ursescu open-image and metric-regularity theorems, Bouligand tangent cone calculus for preimages and intersections, weak-* polar cone calculus, support function of convex intersections, and Fréchet upper subdifferential smooth variational support.
- [PaperLib/Optimization/VariationalAnalysis/AubinPrimalCriterion.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/VariationalAnalysis/AubinPrimalCriterion.lean): inner radius norm `|F|⁻`, Aubin Lipschitz modulus `lip F(p̄ | x̄)`, and primal graphical derivative criterion for the Aubin property.

## Scope

- All formalizable statements in `arXiv:2608.28319` (`Gian.tex`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Two minor discrepancies in the compiled source text are documented in `## Formalization Notes`, accompanied by formal counterexamples and verified repairs in [Optimality.lean](Papers/arxiv_2608_28319/Optimality.lean) and [RobinsonUrsescu.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/VariationalAnalysis/RobinsonUrsescu.lean).
