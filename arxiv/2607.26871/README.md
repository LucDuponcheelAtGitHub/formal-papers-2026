# Rigidity and Stability for Biased Cross-Intersecting Families

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yongjiang Wu and Lihua Feng, *Rigidity and stability for biased
cross-intersecting families*, `arXiv:2607.26871` (`arXiv:2607.26871v1`).

## Formalization Notes

- **Paper**: Yongjiang Wu, Lihua Feng, *Rigidity and stability for biased cross-intersecting families*, `arXiv:2607.26871` (`arXiv:2607.26871v1`).

None.

## Source & Attribution

- **Title**: *Rigidity and stability for biased cross-intersecting families*
- **Author(s)**: Yongjiang Wu, Lihua Feng
- **Copyright**: Copyright © 2026 Yongjiang Wu, Lihua Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.26871 (`arXiv:2607.26871v1`, `arXiv:2607.26871`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, construction, intermediate lemma, claim, proposition, main theorem, resolved
Suda–Tanaka–Tokushige conjecture, counterexample remark, and open-problem predicate in
`Rigidity_and_stability.tex` (`arXiv:2607.26871v1`) is formalized
inside `namespace Papers.arxiv_2607_26871` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero conditional
conjecture hypotheses:

1. **Sharp Biased Product Bound & Complete Rigidity**:
   For arbitrary finite ground sets $\iota$, probability vectors
   $\mathbf{p}, \mathbf{q} \in (0, 1/2]^\iota$, a coordinate $i_1 \in \iota$ maximizing $p_i q_i$,
   and cross-intersecting families $\mathcal{A}, \mathcal{B} \subseteq 2^\iota$,
   `main_product_theorem` proves
   $$\mu_{\mathbf{p}}(\mathcal{A}) \mu_{\mathbf{q}}(\mathcal{B}) \le p_{i_1} q_{i_1}$$
   together with both complete equality characterizations:
   - When $p_{i_1} q_{i_1} < 1/4$, equality holds if and only if
     $\mathcal{A} = \mathcal{B} = \mathcal{S}_j$ for some coordinate $j$ with
     $p_j q_j = p_{i_1} q_{i_1}$ (`biasedMeasure_mul_eq_iff_of_lt_quarter`).
   - When $p_{i_1} q_{i_1} = 1/4$, the maximizer locus $I = \{i : p_i q_i = 1/4\}$ equals
     $\{i : p_i = q_i = 1/2\} \neq \emptyset$, and equality holds if and only if there exists an
     increasing family $\mathcal{H} \subseteq 2^I$ of cardinality $2^{|I|-1}$ with
     $\mathcal{A} = \{A : A \cap I \in \mathcal{H}\}$ and
     $\mathcal{B} = \{B : B \cap I \in \mathcal{H}^*\}$
     (`biasedMeasure_mul_eq_iff_of_eq_quarter`), together with the $|I| \le 2$ star rigidity and
     $|I| \ge 3$ three-coordinate majority non-star extremizer dichotomy
     (`eq_starFamily_of_isUpperSet_ncard_le_two`, `exists_nonStar_extremizer_of_three_le_card`).
2. **Dimension-Free Linear Stability**:
   For $\mathbf{p}, \mathbf{q} \in (0, 1/2)^\iota$ with $p_{i_1} = \max_j p_j$,
   $q_{i_1} = \max_j q_j$, and $q_{i_1} \le p_{i_1}$, `exists_star_symmDiff_le_stabilityConst_mul`
   and `main_stability_theorem` prove that an explicit positive constant
   `stabilityConst (p i₁) (q i₁)` depending only on $(p_{i_1}, q_{i_1})$ satisfies: whenever
   $\mathcal{A}, \mathcal{B} \subseteq 2^\iota$ are cross-intersecting and
   $\mu_{\mathbf{p}}(\mathcal{A}) \mu_{\mathbf{q}}(\mathcal{B}) \ge (1 - \varepsilon) p_{i_1} q_{i_1}$,
   there exists $j \in \iota$ such that
   $$\max\bigl\{\mu_{\mathbf{p}}(\mathcal{A} \triangle \mathcal{S}_j),
     \mu_{\mathbf{q}}(\mathcal{B} \triangle \mathcal{S}_j)\bigr\} \le c(p_{i_1}, q_{i_1})\, \varepsilon.$$
   Symmetric linear stability without $q_{i_1} \le p_{i_1}$
   (`exists_star_symmDiff_le_symmStabilityConst_mul`) and the strict $c \sqrt{\varepsilon}$
   Suda–Tanaka–Tokushige stability conjecture (`suda_tanaka_tokushige_stability`) follow as
   unconditional corollaries.
3. **Concluding Characterization Problem (Section 4)**:
   The open problem asking which pairs $(\mathbf{p}, \mathbf{q}) \in (0, 1)^n \times (0, 1)^n$
   have product bound $\max_i p_i q_i$ across all cross-intersecting pairs is formalized as the
   predicate `IsProductMaximizerPair`, accompanied by star attainability
   (`exists_crossIntersecting_star_eq_max_prod`), sufficiency on $(0, 1/2]^\iota$
   (`isProductMaximizerPair_of_le_half`), and the `Fin 2` counterexample when a first coordinate
   exceeds $1/2$ (`rem1_counterexample`, `not_isProductMaximizerPair_rem1`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2607_26871/Defs.lean` | Inhomogeneous $\mathbf{p}$-biased weights and measures, bridges to `BooleanFunction.pBiasedMeasure` and `ProbabilityTheory.bernoulliProdMeasure`, stars, antistars, upsets, transversals, rational envelope $h_K$, and the `Fin 2` counterexample. |
| `Papers/arxiv_2607_26871/Sections.lean` | Absence/presence coordinate sections, single-coordinate conditioning, coordinatewise monotonicity, coordinate influences, subset projection/marginalization `restrictTo`, and `IsProductMaximizerPair`. |
| `Papers/arxiv_2607_26871/LogOddsComparison.lean` | Generalized Margulis–Russo formula, conditional-variance Efron–Stein inequality, biased total-influence bound, log-odds comparison, and parameter range bounds. |
| `Papers/arxiv_2607_26871/BellmanEnvelope.lean` | Properties of $h_K$, characteristic roots $0 < a \le b \le 1/2$ of $t h_K(t) = d_1$, boundary sign inequality $2 b(a + b) - 1 < 0$, and the piecewise decreasing involutive envelope $\phi(t)$. |
| `Papers/arxiv_2607_26871/BellmanInequality.lean` | Six-region critical-product analysis, second-derivative interior exclusion, sharp two-section inequality, and complete equality classification. |
| `Papers/arxiv_2607_26871/ProductBound.lean` | Inductive separation inequality and equality characterizations, sharp product theorem and boundary rigidity, and the $|I| \le 2$ vs. $|I| \ge 3$ dichotomy. |
| `Papers/arxiv_2607_26871/SemidefiniteMatrices.lean` | Single-coordinate $2 \times 2$ matrices, subset-indexed tensor-product operators $A_{ij}, D_{ij}, V_i, \Delta_i$, mode eigenvalues, and matrix intertwining/orthogonality identities. |
| `Papers/arxiv_2607_26871/SemidefiniteEstimate.lean` | Block semidefinite matrix $S$, $2 \times 2$ mode blocks $M_T$, uniform spectral gap, inhomogeneous biased Fourier basis/Parseval identity, and higher-degree Fourier weight bound. |
| `Papers/arxiv_2607_26871/TwoPointConcentration.lean` | Nearest-point rounding to $\{-2, 0, 2\}$, two-summand variance concentration bound, and one-large-summand inequality. |
| `Papers/arxiv_2607_26871/OneCoordApprox.lean` | Biased expectation and variance, `bernoulliProdMeasure` bridges, and the one-coordinate approximation theorem. |
| `Papers/arxiv_2607_26871/NearExtremalLemmas.lean` | Measure/variance pinching, antistar exclusion, two-coordinate conditioning slices, and explicit dimension-free stability constants. |
| `Papers/arxiv_2607_26871/Stability.lean` | Quantitative upset reduction, star alignment, linear and symmetric stability, Suda–Tanaka–Tokushige $\sqrt{\varepsilon}$-stability, and concrete `Fin 3` non-vacuity checks. |
| `Papers/arxiv_2607_26871.lean` | Top-level umbrella exporting the complete formalization. |
