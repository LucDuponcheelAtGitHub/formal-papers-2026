# Weighted discrete tori and weighted trigonometric sums (`arXiv:2604.23302v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shuofeng Huang and Chengjie Yu, *Weighted discrete tori and weighted trigonometric sums* (`weighted-discrete-tori-2026-0425.tex`, `arXiv:2604.23302v1`).

## Source & Attribution

- **Title**: *Weighted discrete tori and weighted trigonometric sums*
- **Author(s)**: Shuofeng Huang, Chengjie Yu
- **Copyright**: Copyright © 2026 Shuofeng Huang, Chengjie Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23302 (`arXiv:2604.23302v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries of `weighted-discrete-tori-2026-0425.tex` (`arXiv:2604.23302v1`) are formalized in `Papers.arxiv_2604_23302` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and no custom axioms.

Two source discrepancies in Section 2 are documented in [Formalization Notes](#formalization-notes), proved via explicit counterexamples on $K_2$ and $K_{1,2}$ under standard Lean axioms, and repaired so that every Section 3 construction and Section 1 main result holds unconditionally for every $d \in \mathbb{N}$, nonsingular $A \in M_d(\mathbb{Z})$, $w \in \mathbb{R}^d$, $m \in \mathbb{N}^d$, and $n \ge 1$.

## Module Overview

- [`Papers/arxiv_2604_23302.lean`](Papers/arxiv_2604_23302/): root export umbrella for `Papers.arxiv_2604_23302`.
- [`WeightedGraph.lean`](Papers/arxiv_2604_23302/WeightedGraph.lean): `WeightedSimpleGraph`, `weightedInner`, `laplacian`, `realLaplacian`, `deltaMass`, `heatKernel`, spectral trace formula (`discrete_trace_formula`), `weightedDeg`, `IsNormalized`, `transitionProbOne`, `transitionProb`, and `markovOp`.
- [`LatticeTorusAlgebra.lean`](Papers/arxiv_2604_23302/LatticeTorusAlgebra.lean): `intAbsTuple`, `tupleFactorial`, `tuplePow`, `simplexTuple`, `DiscreteTorus` (built on `Matrix.intLatticeSubgroup` and `Combinatorics.Grid.intL1Norm`), `DualTorus`, `card_discreteTorus`, `card_dualTorus`, `cosTwoPi`, `torusChar`, character orthogonality, and `mvPolynomial_eq_of_eval_nat_add_one`.
- [`WeightedLattice.lean`](Papers/arxiv_2604_23302/WeightedLattice.lean): `sum_neighborFinset_intLatticeGraph`, `sigmaWeight`, `weightedLatticeGraph` (built on `SimpleGraph.intLatticeGraph`), translation/reflection invariances, and closed-form formulas for $p_n^{\mathbb{Z}^d}$ and $q_n^{\mathbb{Z}^d}$.
- [`WalksAndQuotients.lean`](Papers/arxiv_2604_23302/WalksAndQuotients.lean): `GenWalk`, walk sums for $p_n$, `WeightedGraphAut`, `quotientWeightedGraph`, repaired quotient identities (`quotient_weightedDeg_eq`, `quotient_laplacian_pullback`, `quotient_transitionProb_eq`, `quotient_heatKernel_eq`), Remark 2.1 $n = 0$ characterization (`quotient_transitionProb_zero_iff_free`), and $K_2$ / $K_{1,2}$ counterexamples (`counterexample_prop22_part1_free`, `counterexample_prop22_normalized_nonfree`, `counterexample_remark21_zero_nonfree`).
- [`DiscreteTorus.lean`](Papers/arxiv_2604_23302/DiscreteTorus.lean): `WeightedSimpleGraph.comapEquiv`, `torusAutSubgroup`, `weightedDiscreteTorus`, `heatKernel_weightedDiscreteTorus_eq`, `negLaplacianOp`, `charpoly_negLaplacianOp`, `hasEigenvalue_negLaplacianOp_iff`, and `trace_weightedDiscreteTorus`.
- [`MainTheorem.lean`](Papers/arxiv_2604_23302/MainTheorem.lean): `weightedTrigSumPoly_eq`, `weightedTrigSum_eq`, `weightedTrigSum_unweighted`, `weightedTrigSum_lhs_of_det_natAbs_eq_one`, `weightedTrigSum_rhs_of_det_natAbs_eq_one`, `multinomial_eq_simplexTuple`, `sum_cosTwoPi_pow_eq`, and 2D non-vacuity witnesses (`example_weightedTrigSum_2d`, `example_cosTwoPi_pow_2d`).

## Source-to-Lean Mapping

| Source item (`weighted-discrete-tori-2026-0425.tex`) | Lean declaration(s) in `Papers.arxiv_2604_23302` |
| :--- | :--- |
| Theorem 1.1 (Eq. (1.1), lines 147–161, 611–622) | `weightedTrigSumPoly_eq`, `weightedTrigSum_eq_nat`, `weightedTrigSum_eq`, `weightedTrigSum_eq_finset` |
| Unweighted GLY remark (line 162) | `weightedTrigSum_unweighted` |
| Unimodular / multinomial remark (lines 162–163) | `dualTorus_eq_zero_of_det_natAbs_eq_one`, `weightedTrigSum_lhs_of_det_natAbs_eq_one`, `weightedTrigSum_rhs_of_det_natAbs_eq_one`, `multinomial_eq_simplexTuple` |
| Corollary 1.1 (Eq. (1.2), lines 165–170) | `instFintypeAbsAddTwoEq`, `sum_cosTwoPi_pow_eq` |
| Definition 2.1, Proposition 2.1 (Eqs. (2.2)–(2.3)) & graph Laplacian / trace (lines 214–284) | `WeightedSimpleGraph`, `weightedInner`, `laplacian`, `weightedInner_laplacian_eq_symm`, `heatKernel`, `heatKernel_eq_sum_eigenfunctions`, `discrete_trace_formula` |
| Lemma 2.1 (lines 286–363) | `weightedDeg`, `IsNormalized`, `transitionProb`, `markovOp`, `heatKernel_eq_transitionProb_div`, `heatKernel_add`, `heatKernel_symm` |
| Corollary 2.1 (Eqs. (2.10) and (2.11), lines 365–381) | `transitionProb_eq_sum_genWalk_prod`, `transitionProb_eq_sum_walk_weight_prod_of_isNormalized` |
| Automorphisms & Lemma 2.2 (lines 385–425) | `WeightedGraphAut`, `weightedDeg_smul`, `transitionProb_smul`, `heatKernel_smul` |
| Definition 2.2, Proposition 2.2 & Remark 2.1 (lines 427–515) | `quotientWeightedGraph`, `quotient_weightedDeg_eq`, `quotient_laplacian_pullback`, `quotient_transitionProb_eq`, `quotient_heatKernel_eq`, `quotient_transitionProb_zero_iff_free`, `counterexample_prop22_part1_free`, `counterexample_prop22_normalized_nonfree`, `counterexample_remark21_zero_nonfree` |
| Lattice $(\mathbb{Z}^d, m, w)$ & Theorem 3.1 (lines 519–570) | `weightedLatticeGraph`, `transitionProb_weightedLatticeGraph_symm`, `transitionProb_weightedLatticeGraph_eq`, `heatKernel_weightedLatticeGraph_eq` |
| Weighted torus $T_A$ & Corollary 3.1 (Eqs. (3.2)–(3.3), lines 572–583) | `weightedDiscreteTorus`, `summable_heatKernel_weightedDiscreteTorus`, `heatKernel_weightedDiscreteTorus_eq`, `heatKernel_weightedDiscreteTorus_diag` |
| Proposition 3.1 & trace on $T_A$ (lines 585–619) | `torusEigenvalue`, `laplacian_torusChar`, `weightedInner_normTorusChar`, `charpoly_negLaplacianOp`, `eigenvalues_negLaplacianOp`, `hasEigenvalue_negLaplacianOp_iff`, `trace_weightedDiscreteTorus` |

## Formalization Notes

This document records statement discrepancies and typographical notes observed when formalizing Shuofeng Huang and Chengjie Yu, *Weighted discrete tori and weighted trigonometric sums* (`weighted-discrete-tori-2026-0425.tex`, `arXiv:2604.23302v1`), along with the verified counterexamples and sharpened statements formalized under standard Lean axioms in `Papers.arxiv_2604_23302.WalksAndQuotients`.

### Statement Discrepancies and Repaired Formulations

### 1. Definition 2.2 and Proposition 2.2 (lines 427–515): missing freeness and no-within-orbit-edge hypotheses

- **Source statement**:
  - Definition 2.2 (lines 427–439) defines the quotient weighted graph $Q = G / \Gamma$ on $V(G)/\Gamma$ with edge weight $w_Q([x],[y]) := \sum_{g \in \Gamma} w_G(x, g \cdot y)$ for an arbitrary subgroup $\Gamma \le \mathrm{Aut}(G, m, w)$, without requiring $\Gamma$ to act freely or noting the summability hypothesis needed when $\Gamma$ is infinite.
  - Proposition 2.2 (lines 447–460) asserts for any subgroup $\Gamma \le \mathrm{Aut}(G, m, w)$:
    1. $\mathrm{Deg}_Q([x]) = \mathrm{Deg}_G(x)$ unconditionally;
    2. $\pi^*(\Delta_Q f) = \Delta_G(\pi^* f)$ unconditionally;
    3. $p_n^Q([x],[y]) = \sum_{g \in \Gamma} p_n^G(x, g \cdot y)$ for $n \ge 1$ whenever "$G$ is a normalized weighted graph or $\Gamma$ acts on $G$ freely";
    4. $q_n^Q([x],[y]) = \sum_{g \in \Gamma} q_n^G(x, g \cdot y)$ for $n \ge 1$ whenever "$G$ is a normalized weighted graph or $\Gamma$ acts on $G$ freely".

- **Observed discrepancies**:
  1. **Part (1) fails even when $\Gamma$ acts freely if vertices have within-orbit neighbors**: because simple-graph quotients omit self-loops at $[x]$, any edge $x \sim g \cdot x$ collapses under the quotient map, reducing the quotient weighted degree $\mathrm{Deg}_Q([x])$ strictly below $\mathrm{Deg}_G(x)$.
  2. **All four parts (1)–(4) fail when $\Gamma$ does not act freely, even on normalized graphs with no within-orbit edges**: when a vertex $x$ has trivial stabilizer while a neighbor $y$ has a nontrivial stabilizer of order $k > 1$, the orbit sum in Definition 2.2 counts $x$-to-$g \cdot y$ edges with multiplicity rather than collapsing parallel quotient edges. Consequently $w_Q([x],[y])$ and $\mathrm{Deg}_Q([y])$ exceed their intended values, violating (1)–(4). (Line 490 of the source proof uses $\sum_{g \in \Gamma} \mathbf{1}_{[y]}([x]) w_Q$ implicitly overlooking the stabilizer multiplicity in Definition 2.2 and line 466 ignores self-orbit edges $\{[x],[x]\}$ omitted from $E(Q)$.)

- **Verified counterexamples (under standard Lean axioms)**:
  - `Papers.arxiv_2604_23302.counterexample_prop22_part1_free` (`WalksAndQuotients.lean`): on the normalized complete graph $K_2$ with unit vertex measures and unit edge weights under the free automorphism group $\Gamma = \mathrm{Aut}(K_2) \cong \mathbb{Z}/2\mathbb{Z}$, $Q = K_2 / \Gamma$ is a single isolated vertex, giving $\mathrm{Deg}_Q([0]) = 0 \neq 1 = \mathrm{Deg}_G(0)$.
  - `Papers.arxiv_2604_23302.counterexample_prop22_normalized_nonfree` (`WalksAndQuotients.lean`), together with individual disproofs `counterexample_prop22_part1_nonfree`, `counterexample_prop22_part2_nonfree`, `counterexample_prop22_part3_nonfree`, and `counterexample_prop22_part4_nonfree`: on the normalized weighted star graph $K_{1,2}$ with $V = \{0,1,2\}$, edges $\{0,1\},\{0,2\}$ of weight $1$, vertex measures $m(0)=2, m(1)=m(2)=1$, and non-free automorphism group $\Gamma = \{\mathrm{id}, (1\,2)\}$ (which has no within-orbit edges), $w_Q([0],[1]) = w_Q([1],[0]) = 2$, yielding:
    - $\mathrm{Deg}_Q([1]) = 2 \neq 1 = \mathrm{Deg}_G(1)$;
    - $\Delta_Q f([1]) = 2 \neq 1 = \Delta_G(\pi^* f)(1)$ for $f([0]) = 1, f([1]) = 0$;
    - $p_1^Q([1],[1]) = -1 \neq 0 = \sum_{g \in \Gamma} p_1^G(1, g \cdot 1)$ at $n = 1$;
    - $q_1^Q([1],[1]) = -1 \neq 0 = \sum_{g \in \Gamma} q_1^G(1, g \cdot 1)$ at $n = 1$.

- **Repaired formalization**:
  - `quotientWeightedGraph` requires `hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1` (while `finiteQuotientWeightedGraph` also defines the quotient for arbitrary finite subgroups $\Gamma$).
  - `quotient_weightedDeg_eq` requires both `hfree` and `hno : ∀ (x : V) (g : Γ), ¬G.graph.Adj x (g • x)`.
  - `quotient_laplacian_pullback`, `quotient_realLaplacian_pullback`, `quotient_transitionProb_eq`, and `quotient_heatKernel_eq` hold under `hfree` for all $n \ge 0$ (including $n = 0$).
  - Section 3 (`DiscreteTorus.lean`) and Section 1 (`MainTheorem.lean`) are unaffected because `torusAutSubgroup_free` verifies that $A\mathbb{Z}^d$ acts freely on $\mathbb{Z}^d$.

### Typographical Notes

1. **Line 296 (weighted degree display)**: displays $\mathrm{Deg}(x) = \frac{1}{m_x}\sum_{y \in V} \frac{w_{xy}}{m_x}$ with a duplicated factor of $1/m_x$, whereas Eq. (2.4) (line 293) and lines 300, 306–307, 401, and 465 all use $\mathrm{Deg}(x) = \frac{1}{m_x}\sum_{y \in V} w_{xy}$. Formalized as `Papers.arxiv_2604_23302.weightedDeg`.
2. **Line 386 ($\mathrm{Aut}(G,m,w)$ definition) and line 429 ($\mathrm{Aut}(G,m,\mu)$ typo)**: line 386 prints $w \circ (\varphi \times \varphi) = w \circ (\varphi \times \varphi)$ (intended $w \circ (\varphi \times \varphi) = w$), and line 429 prints $\mathrm{Aut}(G,m,\mu)$ (intended $\mathrm{Aut}(G,m,w)$). Formalized in `Papers.arxiv_2604_23302.WeightedGraphAut` via `map_weight : ∀ x y, G.weight (toPerm x) (toPerm y) = G.weight x y`.
