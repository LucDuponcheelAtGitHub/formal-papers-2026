# Formalization of *A Multi-Body Dobrushin-Sokal Criterion -- Part II* (`arXiv:2606.29404v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Jan Philipp Neumann,
*A Multi-Body Dobrushin-Sokal Criterion -- Part II* (`arXiv:2606.29404v1`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

## Scope and Results

All compiled mathematical results in `multibody-dobrushin-ii-submission.tex`
(Sections 2--5, including Proposition 5.2 / the Gruber-Kunz criterion, proved from scratch) are
formalized inside `namespace Papers.arxiv_2606_29404` and re-exported from
`Papers/arxiv-2606.29404.lean`:

| Paper result | Source location | Lean declaration(s) |
|---|---|---|
| Theorem 2.1 (`thm:dobrushin-sokal`) | Sec. 2.4, lines 241--255 | `dobrushin_sokal`, `dobrushin_sokal_iSup`, `dobrushin_sokal_summable` |
| Corollary 2.2 (`cor:Z-M-r-bounds`) | Sec. 2.4, lines 259--268 | `volPartitionFun_mayerSeries_bounds`, `volPartitionFun_eq_exp_volMayerSeries` |
| Corollary 2.3 (uniform $\alpha = C^{-1}$) | Sec. 2.5, lines 310--316 | `dobrushin_sokal_const_inv`, `dobrushin_sokal_const_inv_iSup` |
| Polymer factorization $Z_\Lambda = (1+z)^\Lambda \Xi_\Lambda$ | Sec. 2.7, line 378 | `volPartitionFun_finset_eq_prod_mul_polymerPartitionFun`, `volPartitionFun_eq_tprod_mul_polymerPartitionFun` |
| Connected-graph expansion of $\Omega_\Lambda(w)$ | Sec. 2.6, line 364 | `polymerMayerSeries_eq_tsum_nat`, `polymerMayerSeries_eq_tsum_pnat` |
| Theorem 2.4 (`thm:dobrushin-sokal-polymer`) | Sec. 2.7, lines 396--415 | `dobrushin_sokal_polymer`, `dobrushin_sokal_polymer_expanded` (repaired overlap indicator; see `## Formalization Notes`) |
| Corollary 2.5 (`cor:gallavotti-miracle-sole-robinson-refined`) | Sec. 2.8, lines 436--444 | `gallavotti_miracle_sole_robinson_refined`, `gallavotti_miracle_sole_robinson_refined_expanded` |
| Lemma 3.1 (`lem:pi-z-conv-g-generalised`) | Sec. 3.1 | `poissonEvalENNReal_genPoissonConv`, `summable_poissonEval_genPoissonConv`, `poissonEval_genPoissonConv` (plus `poissonEvalENNReal_poissonFinConv`, `poissonEval_poissonFinConv`, `poissonEvalENNReal_poissonConv`, `poissonEval_poissonConv`) |
| Lemma 3.2 (`lem:superposition-principle`) | Sec. 3.3 | `poissonShiftENNReal_add`, `poissonEvalENNReal_add`, `poissonShift_add`, `poissonEval_add`, `summable_poissonShift_add_left`, `summable_poissonShift_add_right`, `summable_poissonShift_add_inner` |
| Lemma 4.1 (`lem:spanning-hypergraph-partition-scheme`) | Sec. 4.4 | `exists_spanningHypergraph_partition_scheme`, `sum_condSpanningHypergraphs_prod_eq` |
| Lemma 5.1 (`lem:xi-KS-induction`) | Sec. 5.1 | `absCorrSeries_le_of_ks_bound` |
| Proposition 5.2 (`prop:gruber-kunz`) | Sec. 5.4, lines 1161--1175 | `gruber_kunz`, `gruber_kunz_of_finset`, `gruber_kunz_summable` |
| Lemma 5.3 (`lem:dobrushin-sokal-subsets`) | Sec. 5.4, lines 1181--1187 | `dobrushin_sokal_subsets`, `dobrushin_sokal_subsets_sdiff_singleton` |

Two local typographical discrepancies in the preprint (line 147 Boltzmann sign typo and line 405
negated overlap indicator in Theorem 2.4) are formally disproved and repaired; see
`## Formalization Notes` and `Papers/arxiv-2606.29404/ExamplesAndErrata.lean`.
Non-vacuity of the standing and theorem hypotheses on both finite (`Fin 3`) and countably infinite
(`ℕ`) 3-body lattice gases is verified in `witness_fin3_threeBody` and
`witness_nat_infiniteLattice_threeBody`.

## Module Map

- `Papers/arxiv-2606.29404.lean`: umbrella export of all 18 submodules.
- `Papers/arxiv-2606.29404/Defs.lean`: configurations (`X →₀ ℕ`), symmetrization, hypergraphs,
  graphs, and Poisson series.
- `Papers/arxiv-2606.29404/Potentials.lean`: extended potentials (`WithTop ℂ`), Boltzmann/Ursell
  functions, Dobrushin pairs/products, and subset polymer gas definitions.
- `Papers/arxiv-2606.29404/PoissonConvolution.lean`: multivariate convolution and Lemmas 3.1--3.2.
- `Papers/arxiv-2606.29404/HypergraphPartition.lean`: cluster hypergraphs and Lemma 4.1.
- `Papers/arxiv-2606.29404/WeightProducts.lean`: $r$-finiteness, infinite product bounds, and
  convexity inequalities for $\Gamma_A$.
- `Papers/arxiv-2606.29404/PolymerGraphs.lean`: polymer overlap graphs and alternating-sign
  connected-graph theorem via deletion-contraction.
- `Papers/arxiv-2606.29404/ConvolutionSeries.lean`: convolution exponential, logarithm, and inverse.
- `Papers/arxiv-2606.29404/ConditionalBoltzmann.lean`: conditional Boltzmann/Ursell functions and
  $\psi$-algebra.
- `Papers/arxiv-2606.29404/KirkwoodSalsburgKernel.lean`: Kirkwood-Salsburg kernel and conditional
  spanning-hypergraph expansion.
- `Papers/arxiv-2606.29404/CorrelationHierarchy.lean`: correlation hierarchy and single-site
  insertion identities.
- `Papers/arxiv-2606.29404/PolymerGas.lean`: finite-volume polymer representations and
  Proposition 5.2 (Gruber-Kunz).
- `Papers/arxiv-2606.29404/DobrushinSokal.lean`: Lemma 5.1, Theorem 2.1, and Corollary 2.3.
- `Papers/arxiv-2606.29404/PartitionMayerBounds.lean`: Corollary 2.2 on arbitrary $r$-finite volumes.
- `Papers/arxiv-2606.29404/SubsetUrsell.lean`: Lemma 5.3 subset Ursell bounds.
- `Papers/arxiv-2606.29404/PolymerFactorization.lean`: finite- and infinite-volume polymer
  factorization.
- `Papers/arxiv-2606.29404/PolymerConnectedGraphs.lean`: connected-graph tuple expansion of
  $\Omega_\Lambda(w)$.
- `Papers/arxiv-2606.29404/PolymerExpansion.lean`: Theorem 2.4 and Corollary 2.5.
- `Papers/arxiv-2606.29404/ExamplesAndErrata.lean`: formalization notes counterexamples and 3-body non-vacuity
  witnesses.

## Formalization Notes

This document records typographical discrepancies identified in the compiled LaTeX source
(`multibody-dobrushin-ii-submission.tex`, `arXiv:2606.29404v1`) of
Jan Philipp Neumann, *A Multi-Body Dobrushin-Sokal Criterion -- Part II*, together with formal
counterexamples and repairs proved under standard Lean axioms.

### 1. Negated overlap indicator in Theorem 2.4 (`multibody-dobrushin-ii-submission.tex:405`, `arXiv:2606.29404v1`)

- **Compiled statement**: In the displayed connected-graph formula for Theorem 2.4
  (Section 2.7, line 405), the edge factor inside the polymer Mayer series
  is printed as
  `-\1_{\{\bigcap_{j \in e} P_j = \varnothing\}}`
  (requiring edge-adjacent polymers to be disjoint) rather than
  `-\1_{\{\bigcap_{j \in e} P_j \neq \varnothing\}}`
  (requiring edge-adjacent polymers to overlap), whereas Subsection 2.6 (lines 334, 343, 359, 364)
  and the rest of Theorem 2.4 (line 407, `\Omega_\Lambda(w)`) use the overlap indicator
  `-\1_{\{\bigcap_{j \in e} P_j \neq \varnothing\}}`.
- **Counterexample**: Formalized in
  `Papers.arxiv_2606_29404.erratum_thm24_neg_commonSite_disproof`
  (`Papers/arxiv-2606.29404/ExamplesAndErrata.lean`). On $\mathbb X = \mathrm{Fin}\,2$ with the
  simple hard-core potential $V(\{0, 1\}) = +\infty$, $V(\delta_x) = 0$, activity $z \equiv 1/4$,
  $A = \alpha \equiv 1$, $r \equiv 1/2$, and $\Lambda = \mathbb X$, all hypotheses of Theorem 2.4
  hold. Because the only polymer of size $\ge 2$ is $P_0 = \{0, 1\}$ with weight $w(P_0) = -1/25$,
  all terms of order $n \ge 2$ vanish under the negated indicator `¬ HasCommonSite`, giving
  $\exp(-1/25)$ on the right-hand side, whereas $Z_\Lambda(z) / (1 + z)^\Lambda = 24/25 \ne e^{-1/25}$.
- **Formalization**: Replacing `=` by `\neq` (`HasCommonSite`) aligns line 405 with Subsection 2.6
  (line 364) and $\Omega_\Lambda(w)$ (line 407). The amended identity is proved in
  `Papers.arxiv_2606_29404.polymerMayerSeries_eq_tsum_pnat`,
  `Papers.arxiv_2606_29404.dobrushin_sokal_polymer_expanded`, and
  `Papers.arxiv_2606_29404.gallavotti_miracle_sole_robinson_refined_expanded`.

### 2. Missing minus sign in the Boltzmann factor display (`multibody-dobrushin-ii-submission.tex:147`, `arXiv:2606.29404v1`)

- **Compiled statement**: In the first equality of the defining display for the Boltzmann factor
  $\kappa(\mathbf x)$ (Subsection 2.2, line 147), the exponential is printed as
  `e^{\sum_{S \subset J : S \neq \varnothing} V(\mathbf x_S)}`
  without a leading minus sign, whereas the immediately following expressions
  `\prod_{S \subset J : S \neq \varnothing} (1 + f(\mathbf x_S))` with $f = e^{-V} - 1$ (lines
  144 and 147), line 175 (`\kappa(2 \delta_x) = e^{-2 V(x) - V(2\delta_x)}`), and Subsection 4.1
  (line 716) use the negative sign $-\sum V(\mathbf x_S)$.
- **Counterexample**: Formalized in
  `Papers.arxiv_2606_29404.erratum_boltzmann_pos_sign_disproof`
  (`Papers/arxiv-2606.29404/ExamplesAndErrata.lean`). On $\mathbb X = \mathrm{Unit}$ with the
  simple potential $V(\delta_{()}) = 1$ and $V(2 \delta_{()}) = +\infty$, the Boltzmann factor at
  the 1-tuple $()$ is $e^{-1} \ne e^{+1}$.
- **Formalization**: Using $\kappa(\mathbf x) = \prod_{S \subset J: S \neq \varnothing} e^{-V(\mathbf x_S)} =
  \prod_{S \subset J: S \neq \varnothing} (1 + f(\mathbf x_S))$ matches lines 144, 147 (second and
  third expressions), 175, and 716 throughout the paper.

## Source & Attribution

- **Title**: *A Multi-Body Dobrushin-Sokal Criterion -- Part II*
- **Author(s)**: Jan Philipp Neumann
- **Copyright**: Copyright © 2026 Jan Philipp Neumann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29404 (`arXiv:2606.29404v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
