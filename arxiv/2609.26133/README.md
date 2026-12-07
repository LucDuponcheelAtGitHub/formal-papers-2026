# Formalization of *A rate for the average vacancy of uniformly random matchings in linear hypergraphs* (`arXiv:2609.26133`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *A rate for the average vacancy of uniformly random matchings in linear hypergraphs*
- **Author(s)**: Anish Gupta
- **Copyright**: Copyright © 2026 Anish Gupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26133 (`arXiv:2609.26133v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers Sections 1–8 and Appendices A–B of `arXiv:2609.26133` (`main.tex`), exported through [`Papers.arxiv_2609_26133`](Papers/arxiv_2609_26133/), with all paper declarations isolated inside `namespace Papers.arxiv_2609_26133`.

All definitions, combinatorial identities, Shearer's entropy upper bound, multiplicative Chernoff and binomial size-bias bounds, aggregate degree trimming, the Molloy–Reed list-chromatic-index bound, Lovász Local Lemma degree concentration, sampling-to-counting transfer, the Alon–Kim–Spencer near-perfect-matching theorem and slope-cloning reduction from near-regular to strictly regular hypergraphs, parametric forms of the main theorems, the `k ≥ 3` quantitative nibble bound and high-vacancy density bound, the `a = L^4` regular bound, Appendix A transcendental enclosures, and Appendix B small-instance checks are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms.

Parametric counterparts (`prob_exists_matching_trimmed_ge_half_of_bound`, `engine_and_manylarge_of_bound`, `avgVacancy_le_appBFour_of_bound`, `nibble_avgVacancy_eventually_le_of_nearRegular`) are also provided alongside these unconditional bounds.

## Module Structure

| Module | Paper Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2609_26133/Defs.lean) | Sections 1, 2, 8 | Uniform law on `matchingsFinset`, `matchingCount` ($Z(H)$), `vacancyProb` ($q_H$), `avgVacancy` ($\overline{q}(H)$), `betaParam` ($\beta(H)$), `supRegularAvgVacancy` ($U_k(d)$), Fano plane ($Z = 8$, $\overline{q} = 5/8$), disjoint-union invariance (`sigmaUniformHypergraph`), and Section 8 uncovered-edge identity. |
| [`Shearer.lean`](Papers/arxiv_2609_26133/Shearer.lean) | Section 3 | Random-variable Shearer's lemma, vertex-star indicator inequality, and binary-entropy upper bound on $\log Z(H)$. |
| [`Trimming.lean`](Papers/arxiv_2609_26133/Trimming.lean) | Section 5 | Sparse sampling parameters, multiplicative Chernoff, binomial size-bias identity, shifted tail bound, and aggregate degree trimming. |
| [`ColoringMatching.lean`](Papers/arxiv_2609_26133/ColoringMatching.lean) | Section 6, Section 7 rates | Monotone Molloy–Reed bridge, loss functions `mrKappa` and `mrEta`, asymptotic decay and secondary logarithmic expansions (`\label{eq:loga}`–`\label{eq:etaL}`), and large-matching probability lower bound. |
| [`Nibble.lean`](Papers/arxiv_2609_26133/Nibble.lean) | Section 4, Lemma 7.1 | Sampling-to-counting transfer, Lovász Local Lemma concentration, and quantitative nibble bound on $U_k(d)$ and expected matching size via Alon–Kim–Spencer slope-cloning regularization. |
| [`Main.lean`](Papers/arxiv_2609_26133/Main.lean) | Sections 1, 7 | Engine enumeration bound, size-resolved count, general order-uniform vacancy rate, near-regular extension, and high-vacancy density bound. |
| [`AppendixBounds.lean`](Papers/arxiv_2609_26133/AppendixBounds.lean) | Appendix A helpers | Certified transcendental enclosures for $\log 2$, $\log(10^m)$, $\log\log(10^m)$, $(1+u)^{2/3}$, $x^{-1/3}$, and $\sqrt{\exp(-x)}$. |
| [`Appendix.lean`](Papers/arxiv_2609_26133/Appendix.lean) | Appendix A | Explicit formulas $B_\star$ and $B_4$ and analytic `a = L^4` regular vacancy bound. |
| [`AppendixChecks.lean`](Papers/arxiv_2609_26133/AppendixChecks.lean) | Appendices A, B | Rational grid and slow-asymptotic certifications for $L \in \{10^3, 10^4, 10^6, 10^{10}, 10^{20}, 10^{25}, 10^{30}\}$, and Appendix B small-instance checks. |

## Main Results and Theorems

- **Order-uniform enumeration**: `Papers.arxiv_2609_26133.log_matchingCount_ge_engine` and `log_matchingCount_ge_engine_regular` prove that for every $k \ge 2$ and sufficiently large $D$ (independent of $|V|$), every finite nonempty linear $k$-uniform hypergraph $H$ of maximum degree $D$ satisfies
  $$\frac{|E(H)|}{D}\bigl(\log D - C_D\bigr) \le \log Z(H), \qquad C_D = k \log\log D + 5 k \log\log\log D + 2 + \log 2 + o_D(1).$$
- **Size-resolved matching count**: `card_large_matchings_ge` and `card_large_matchings_ge_regular` establish at least $\frac{1}{2}(D/a)^{s_D}$ matchings of size at least $s_D = (1 - \eta_D)|E(H)|/D$.
- **Order-uniform average vacancy**: `avgVacancy_le_main` and `supRegularAvgVacancy_le_main` prove
  $$\overline{q}(H) \le 1 - \beta(H) + \bigl(\beta(H)\,k + o_D(1)\bigr)\frac{\log\log D}{\log D}, \qquad U_k(d) \le \bigl(k + o_d(1)\bigr)\frac{\log\log d}{\log d} \to 0.$$
- **Near-regular extension**: `avgVacancy_le_nearRegular` and `tendsto_avgVacancy_of_nearRegular` establish uniform control in $\gamma \in [0, 1/2]$ when all degrees lie in $[(1-\gamma)d, (1+\gamma)d]$.
- **Quantitative nibble comparison**: for every $k \ge 3$ and $\rho_k = \max\{3, k-1\}$, `supRegularAvgVacancy_le_nibble`, `avgVacancy_le_nibble`, and `expected_card_matching_ge_nibble` give (without conjecture or preprint assumptions, via Alon–Kim–Spencer 1997)
  $$U_k(d) \le \bigl(\rho_k + o_d(1)\bigr)\frac{\log\log d}{\log d}, \qquad \mathbb{E}|M| \ge \Bigl(1 - \bigl(\rho_k + o_d(1)\bigr)\frac{\log\log d}{\log d}\Bigr)\frac{|V|}{k}.$$
- **High-vacancy vertex density**: `card_filter_vacancyProb_ge_div_card_le_nibble`, `card_filter_vacancyProb_ge_div_card_le_two`, and `no_positive_density_high_vacancy` show that for every $c > 0$, the fraction of vertices with $q_H(v) \ge c$ tends to $0$ uniformly as $d \to \infty$.

## Intended-Domain Non-Vacuity

Joint satisfiability of all hypotheses and conclusions is verified across the paper's actual objects:
- Concrete small hypergraphs `fanoHypergraph` ($\mathrm{PG}(2,2)$) and `complete 2 (Fin 3)` ($K_3$).
- Infinite `d`-regular linear `k`-uniform affine-line families `affineLineHypergraph k d q` over `Fin k × ZMod q` (for prime $q \ge \max(k, d)$) in `exists_affineLineHypergraph_coloringMatching_witness`, `exists_affineLineHypergraph_nibble_witness`, `exists_affineLineHypergraph_lll_concentration_witness`, `exists_affineLineHypergraph_main_witness`, and `exists_affineLineHypergraph_appBFour_witness`.
