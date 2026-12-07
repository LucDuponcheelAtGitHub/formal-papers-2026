# Formalization of arXiv:2601.12741v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An Introduction to Razborov's Flag Algebra as a Proof System for Extremal Graph Theory* (`arXiv:2601.12741v1`) by Gyeongwon Jeong, Seonghun Park, and Hongseok Yang.

## Source & Attribution

- **Title**: *An Introduction to Razborov's Flag Algebra as a Proof System for Extremal Graph Theory*
- **Author(s)**: Gyeongwon Jeong, Seonghun Park, Hongseok Yang
- **Copyright**: Copyright © 2026 Gyeongwon Jeong, Seonghun Park, Hongseok Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.12741 (`arXiv:2601.12741v1`); arXiv cs.PL (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, theorems, corollaries, and concrete examples in `arXiv:2601.12741v1` (`paper.tex`) are formalized in `Papers/arxiv_2601_12741/` strictly inside `namespace Papers.arxiv_2601_12741` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`.

The formalization also proves (under standard Lean axioms) the statements cited without full internal proofs in the survey:
- Exact equivalence between the finite-graph sequence (`limsup`/`liminf`) and limiting-graph (`sup`/`inf`) formulations of both $T(H, \mathcal{F})$ (under asymptotic admissibility) and $M(s, t)$.
- Turán's theorem $T(K_2, \{K_{r+1}\}) = 1 - 1 / r$ and optimality of Mantel's constant $1 / 2$ and Goodman's constant $1 / 4$.
- Extendibility of the downward measure map $\gamma_d$ to limiting graphs via weak compactness (Prokhorov's theorem) and Portmanteau characterization, completing the downward transfer proof (`Lemma 5.4` + extendibility in Section 5).
- Formalization notes on single-graph avoidance vs. limiting-graph admissibility in the Turán-type problem (see [Formalization Notes](#formalization-notes)).

## Formalization Notes

### Single-Graph Avoidance vs. Asymptotic Limiting-Graph Admissibility in Turán-Type Problems

- **Compiled location**: `paper.tex`, Section 2 (, line 315), Section 3 (, lines 370–374), and Section 4 (, lines 645–649, ) in `arXiv:2601.12741v1`.
- **Source statement**: In the formulation of the asymptotic induced-subgraph Turán-type problem $T(H, \mathcal{F})$ for a pattern graph $H$ and a finite set of forbidden graphs $\mathcal{F}$, the paper states the admissibility condition as *"such that there exists at least one graph avoiding every graph in $\mathcal{F}$"*, and equates $T(H, \mathcal{F})$ with the smallest $c \in \mathbb{R}$ such that $\left(\bigwedge_{F \in \mathcal{F}} F = 0\right) \implies H \leq c$ is valid over all limiting graphs $\phi \in \Phi$.
- **Clarification and counterexample**: Having a single finite graph $G \in \mathcal{G}$ (even one with $v(G) > \max_{F \in \mathcal{F}} v(F)$) avoid every $F \in \mathcal{F}$ does not ensure that an $\mathcal{F}$-free limiting graph $\phi \in \Phi$ exists, nor that $\mathcal{F}$-free finite graphs exist for arbitrarily large vertex counts $n$. By Ramsey's theorem, for $\mathcal{F} = \{K_3, I_3\}$ (`Papers.arxiv_2601_12741.kThreeIThreeSet`), no graph on $n \geq 6$ vertices avoids both $K_3$ and $I_3$. Specifically:
  1. The 5-cycle $C_5$ (`Papers.arxiv_2601_12741.cycleFiveGraph`, with $v(C_5) = 5 > 3 = \max\{v(K_3), v(I_3)\}$) avoids every graph in $\{K_3, I_3\}$ (`isAvoidedBy_kThree_iThree_cycleFiveGraph`, `exists_avoidedBy_kThree_iThree_gt_order`), so single-graph avoidance holds.
  2. However, Goodman's inequality (`valid_goodman_inequality`) forces $\phi(K_3) + \phi(I_3) \geq 1 / 4$ for every limiting graph $\phi \in \Phi$, so no limiting graph avoids $\{K_3, I_3\}$ (`not_exists_limitAvoidedBy_kThree_iThree`).
  3. Thus the antecedent $\bigwedge_{F \in \{K_3, I_3\}} F = 0$ is vacuously false on $\Phi$, making $\left(\bigwedge_{F \in \{K_3, I_3\}} F = 0\right) \implies H \leq c$ valid for every $c \in \mathbb{R}$ (`forall_valid_turanAssertion_kThree_iThree`), so no least valid constant $c$ exists (`not_exists_isLeast_valid_turanAssertion_kThree_iThree`).
- **Resolution and non-vacuity**: `turanSeq_eq_turanLimit` and `isLeast_valid_turanAssertion` (in [ExtremalCharacterizations.lean](Papers/arxiv_2601_12741/ExtremalCharacterizations.lean)) take the sharp asymptotic admissibility hypothesis (`∀ᶠ n in atTop, ∃ G, G.order = n ∧ IsAvoidedBy ℱ G` or equivalently `∃ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ`), and all asymptotic admissibility equivalences are proved in `exists_limitAvoidedBy_iff_forall_order`, `exists_limitAvoidedBy_iff_eventually`, and `exists_limitAvoidedBy_iff_frequently`. Non-vacuity of asymptotic admissibility is verified for $\mathcal{F} = \{K_3\}$ (`eventually_exists_avoidedBy_singleton_complete_three` and `exists_limitAvoidedBy_singleton_complete_three` in [ExtremalProblems.lean](Papers/arxiv_2601_12741/ExtremalProblems.lean)) and for $\mathcal{F} = \{K_{r+1}\}$ ($r \geq 1$, `isAvoidedBy_natTuranGraph` and `turanLimit_complete_two_clique` in [ExtremalCharacterizations.lean](Papers/arxiv_2601_12741/ExtremalCharacterizations.lean)). The counterexample theorems are proved under standard Lean axioms in [MantelGoodman.lean](Papers/arxiv_2601_12741/MantelGoodman.lean).

## Module Map

- [Defs.lean](Papers/arxiv_2601_12741/Defs.lean): Finite simple graphs on $\mathbb{N}$ (`NatGraph`), induced subgraph density `inducedDensity` (on `SimpleGraph.inducedSubgraphDensity`), increasing and convergent graph sequences, sequential compactness of $[0, 1]^{\mathcal{G}}$, and the space `LimitingGraph` ($\Phi$) with `edgelessLimitingGraph`.
- [ExtremalProblems.lean](Papers/arxiv_2601_12741/ExtremalProblems.lean): Balanced complete bipartite graphs $K_{m+1, m+1}$ and limiting graph $\phi_{\mathrm{bip}}$, finite-graph and limiting-graph formulations of $T(H, \mathcal{F})$ (`turanSeq`, `turanLimit`) and $M(s, t)$ (`ramseyMultiplicitySeq`, `ramseyMultiplicityLimit`), and equivalence `ramseyMultiplicitySeq_eq_ramseyMultiplicityLimit`.
- [SyntaxSemantics.lean](Papers/arxiv_2601_12741/SyntaxSemantics.lean): Syntax and semantics of unlabelled density expressions (`Expr`) and assertions (`Assn`), semantic quotient algebras (`ExprSemQuot`, `AssnSemQuot`), ordered commutative algebra and Boolean algebra rules (Lemma 4.1), isomorphism invariance (Lemma 4.2), $[0, 1]$ bounds (Lemma 4.3), complete graph sets and partition of unity (Lemma 4.4), upward decomposition (Lemma 4.5), multiplication elimination (Lemma 4.6), and symbolic extremal assertions (`turanAssertion`, `ramseyAssertion`).
- [LabelledVariant.lean](Papers/arxiv_2601_12741/LabelledVariant.lean): Types (`GraphType`), $\tau$-labelled graphs (`LabelledGraph`), $\tau$-homomorphisms and $\tau$-isomorphisms, induced $\tau$-labelled subgraph density `labelledDensity`, compactness and closedness of $\Phi^\tau$ (`LabelledLimitingGraph`), syntax/semantics of `LabelledExpr` and `LabelledAssn`, sum-of-squares validity (Corollary 5.1), and labelled multiplication elimination (Lemma 5.2).
- [AdjointDownward.lean](Papers/arxiv_2601_12741/AdjointDownward.lean): Measure-integrated densities (`measureDensity`, `labelledMeasureDensity`), adjoint pairs (`IsAdjointPair`), finite-support syntactic map `alphaDag` ($\alpha^\dagger$), extendibility to limiting graphs (`IsExtendibleToLimitingGraphs`), sound adjoint transfer (Lemma 5.3), unlabelling probability `unlabelProbNat` ($q_{G^\tau}$), the downward pair `(alphaDownward, gammaDownward)` ($\alpha_d, \gamma_d$), adjointness (Lemma 5.4), and extendibility of $\gamma_d$ to $\Phi^\tau$.
- [ThreeVertexFlags.lean](Papers/arxiv_2601_12741/ThreeVertexFlags.lean): Concrete 3-vertex graphs on $[3]$, size-1 type `singlePointType`, 2- and 3-vertex $\tau_1$-flags, completeness up to isomorphism, Mantel density decomposition of $K_2$, disjoint-pair product eliminations, and the $\tau_1$-labelled sum-of-squares derivation.
- [ExtremalCharacterizations.lean](Papers/arxiv_2601_12741/ExtremalCharacterizations.lean): Asymptotic admissibility equivalences for $\mathcal{F}$-free limiting graphs, exact equality `turanSeq_eq_turanLimit`, `IsLeast`/`IsGreatest` symbolic characterizations of optimal constants, Turán's theorem $T(K_2, \{K_{r+1}\}) = 1 - 1 / r$, and semantic quotient algebra instances (`LabelledExprSemQuot`, `LabelledAssnSemQuot`).
- [MantelGoodman.lean](Papers/arxiv_2601_12741/MantelGoodman.lean): Constructive innermost-outward linearization (`Expr.linearize`, `LabelledExpr.linearize`), unlabelling probabilities on the six 3-vertex $\tau_1$-flags, downward derivation of the key 3-vertex inequality, Mantel's theorem (`1 / 2`) and optimality, Goodman's bound (`1 / 4`) and optimality, and the 5-cycle counterexample (`cycleFiveGraph`).
- [Papers/arxiv_2601_12741.lean](Papers/arxiv_2601_12741/): Root module re-exporting all submodules.

## Verification

Verify the full formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2601_12741'
lake exe axioms --module 'Papers.arxiv_2601_12741'
```
