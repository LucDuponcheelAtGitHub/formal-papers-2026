# The Equivalence Problem for Generalized Airy Operators (`arXiv:2607.00359v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Yichuan Cao, Ruyong Feng, Yunfei Li, and Ruichen Qiu, *"The Equivalence
Problem for Generalized Airy Operators"* (`arXiv:2607.00359v1`).

## Scope & Main Results

All declarations are formalized inside `namespace Papers.arxiv_2607_00359` over an
algebraically closed field $k$ of characteristic zero (`[Field k] [IsAlgClosed k] [CharZero k]`):

- **Differential Operators, Equivalence, Generalized Airy Operators & Adjoints**
  ([`Operators.lean`](Papers/arxiv_2607_00359/Operators.lean)):
  - Rational-function derivation $\delta = d/dx$ (`derivation`), Ore-extension differential
    operator ring $R = k(x)[\partial]$ (`DiffOp`, `diffOpOrder`), and polynomial-coefficient
    subalgebra $k[x][\partial]$ (`polyDiffOpSubalgebra`).
  - Equivalence of nonzero differential operators over $k(x)$ (`TransformsInto`, `IsEquivalent`,
    Definition 1.1, Eq. (1)), identification with Ore module similarity
    (`isEquivalent_iff_isSimilar`), and order reduction of transformers (`exists_transformsInto_lt`).
  - Generalized Airy operators $\mathcal{L} = P(\partial) + Q(x)$ of type $(n, m)$ (`airyOp`,
    `IsGeneralizedAiryOfType`, `IsGeneralizedAiry`, Definition 1.2),
    uniqueness of $(P, Q)$ (`airyOp_eq_iff`), and type-$(0, 1)$ sharpness witness
    (`isGeneralizedAiryOfType_airyOp_one_X_and_two_smul_X`).
  - Monic-preserving formal adjoint $\mathcal{L}^* = \sum_{i=0}^n (-1)^{n-i} \partial^i a_i$
    (`adjointDiffOp`, `adjointPoly`, `adjointDiffOp_airyOp`), type preservation
    (`IsGeneralizedAiryOfType.adjointDiffOp`), and self-duality (`IsSelfDual`, Definition 4.5).
- **Puiseux Series at Infinity & Exponential Differential Extension**
  ([`PuiseuxExtension.lean`](Papers/arxiv_2607_00359/PuiseuxExtension.lean)):
  - Embedding $k(x) \hookrightarrow \bigcup_{r \ge 1} k((t^{1/r}))$ at $x = \infty$ ($t = 1/x$)
    (`toPuiseuxInf`), coordinate derivation $\delta = -t^2 d/dt$ (`dxDerivation`), and valuation
    formula $\mathrm{ord}_t(\eta) = -m/n$ for roots of $P(\eta) + Q(x) = 0$
    (`addVal_eq_neg_div_of_aeval_add_eq_zero`).
  - Formal exponential differential field extension `ExpDiffExt k` with constant field $k$,
    formal exponentials $\exp(\int \eta\,dx)$ (`ExpDiffExt.expInt`), and Gauss $t$-adic valuation
    (`ExpDiffExt.ordT`).
- **Puiseux Series Roots at Infinity**
  ([`PuiseuxSolutions.lean`](Papers/arxiv_2607_00359/PuiseuxSolutions.lean)):
  - Hensel-lemma existence, uniqueness, leading-term asymptotics, and complete $n$-root
    classification of $P(Y) + Q(x) = 0$ in $\bigcup_{r \ge 1} k((t^{1/r}))$
    (`existsUnique_puiseuxUnit_of_root`, `existsUnique_puiseuxUnit_of_isRoot`,
    `isRoot_airyCharPoly_iff`, `exists_fin_roots_airyCharPoly`,
    `exists_fin_roots_of_isGeneralizedAiryOfType`, Proposition 2.1).
- **Differential Module Action, Solution Spaces & Exponential Gauge Reduction**
  ([`DifferentialAction.lean`](Papers/arxiv_2607_00359/DifferentialAction.lean)):
  - Left $k(x)[\partial]$-module action on Puiseux series (`diffOpAct`) and `ExpDiffExt k`
    (`ExpDiffExt.act`), finite-dimensional solution spaces (`ExpDiffExt.solutionSubmodule`,
    `ExpDiffExt.finiteDimensional_solutionSubmodule`), transformer action on solutions, and
    exponential conjugation $E^{-1} \mathcal{L}(E h) = (P(\partial + \eta) + Q(x))(h)$
    (`ExpDiffExt.inv_mul_act_airyOp_mul`, `ExpDiffExt.act_airyOp_expInt_mul_eq_zero_iff`,
    Lemma 2.2).
- **Transport Recursion, Wronskian Independence & Solution Basis**
  ([`FormalSolutions.lean`](Papers/arxiv_2607_00359/FormalSolutions.lean)):
  - Recursive series construction of nonzero solutions $h \in k((t^{1/(2e)}))$ of valuation
    $\tau = (n - 1)m / (2n)$ to $(P(\partial + \eta) + Q(x))(h) = 0$
    (`exists_twistedAiryEnd_eq_zero`, Lemma 2.3).
  - Wronskian/Vandermonde proof of $k$-linear independence of
    $\exp(\int \eta_1\,dx)\,h_1, \dots, \exp(\int \eta_n\,dx)\,h_n$
    (`linearIndependent_expInt_mul_of_roots`, Lemma 2.4) and
    construction of an explicit $k$-basis of the solution space
    (`basisOfAiryRoots`, `exists_basis_solutionSubmodule_of_isGeneralizedAiryOfType`,
    Theorem 2.5).
- **Bell Differential Polynomials & Degree Obstructions**
  ([`DegreeObstructions.lean`](Papers/arxiv_2607_00359/DegreeObstructions.lean)):
  - Logarithmic derivative valuation bounds (`one_le_addVal_dxDerivation_div`,
    `addVal_dxDerivation_div_eq_one_iff`, Lemma 3.1), polynomial
    perturbation expansion (`exists_aeval_add_sub_eq`, Lemma 3.2),
    and logarithmic contact order (`contactOrder`, Definition 3.3).
  - Bell differential polynomials $B_j(u)$ and $C_j(u) = B_j(u) - u^j$ (`bellDiffPoly`,
    `bellDiffCorrection`), differential evaluation formula (`act_div_eq_sum_bellDiffPoly`,
    Lemma 3.4), valuation bounds (`mul_addVal_lt_addVal_bellDiffCorrection` for Lemma 3.5,
    `lt_addVal_bellDiffCorrection_sub` for Lemma 3.6), minimal-order decomposition
    (`minimalOrderInL2`, Lemma 3.7), and the degree obstruction theorem (`degree_obstruction`,
    Theorem 3.8).
- **Polynomial Coefficients of Reduced-Order Transformers**
  ([`TransformerCoefficients.lean`](Papers/arxiv_2607_00359/TransformerCoefficients.lean)):
  - Local Laurent expansion at $c \in k$ (`toLaurentAt`), Cauchy–Kowalevski regularity and
    invertible local Wronskian matrix (`isUnit_localWronskianMatrix`), and polynomiality of
    transformers of order $< n$ (`mem_polyDiffOpSubalgebra_of_transformsInto`,
    Lemma 4.3).
- **Non-Resonant Image Gap, Katz's Question & Self-Duality**
  ([`MainTheorems.lean`](Papers/arxiv_2607_00359/MainTheorems.lean)):
  - Newton polygon slopes at $t = 0$ (`IsNewtonPolygonSlope`), non-resonant image gap
    (`addVal_act_div_lt_zero_of_not_slope`, Lemma 4.1), and
    low-order non-resonance (`addVal_act_div_lt_zero_of_diffOpOrder_lt_den`,
    Corollary 4.2).
  - Affirmative answer to Katz's equivalence question (`eq_of_isGeneralizedAiryOfType_of_isEquivalent`,
    Theorem 4.4, answering Question 1.3) and
    characterization of self-dual generalized Airy operators
    (`isSelfDual_iff_even_and_exists_comp_X_sq`, Theorem 4.6).

## Source & Attribution

- **Title**: *The Equivalence Problem for Generalized Airy Operators*
- **Author(s)**: Yichuan Cao, Ruyong Feng, Yunfei Li, Ruichen Qiu
- **Copyright**: Copyright © 2026 Yichuan Cao, Ruyong Feng, Yunfei Li, Ruichen Qiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.00359 (`arXiv:2607.00359v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
