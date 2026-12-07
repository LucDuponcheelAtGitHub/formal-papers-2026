# Asymmetric Homomorphism Thresholds for Graphs of Large Odd Girth

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Asymmetric Homomorphism Thresholds for Graphs of Large Odd Girth*
- **Author(s)**: Romain Bourneuf, Raphael Steiner, Stéphan Thomassé, Yuval Wigderson
- **Copyright**: Copyright © 2026 Romain Bourneuf, Raphael Steiner, Stéphan Thomassé, Yuval Wigderson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25390v1 (`arXiv:2609.25390v1`, version `v1`, 2026-09-21); arXiv `math.CO` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, lemmas, propositions, claims, and main theorems of `arXiv:2609.25390` (`v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2609_25390` and are stated directly on canonical `SimpleGraph`, `SimpleGraph.FamilyFree`, `SimpleGraph.oddCycleFamily`, `SimpleGraph.IsAsymHomAdmissible`, `SimpleGraph.asymHomThreshold`, and Euclidean unit-sphere (`AntipodalSphere`) carriers.

## Main Results

| Paper Reference | Lean Declaration | Statement |
|:--- |:--- |:--- |
| Theorem 1.1 (`thm:threshold-triangle`) | `asymHomThreshold_c3_c5_triangle_eq` | $\delta_{\hom}(\{C_3, C_5\}, \{C_3\}) = \frac{1}{9}$ |
| Theorem 1.2 (`thm:threshold-Kt`, Part 1) | `asymHomThreshold_c3_c5_clique_eq` | $\delta_{\hom}(\{C_3, C_5\}, \{K_t\}) = \frac{1}{3t}$ for all $t \ge 3$ |
| Theorem 1.2 (`thm:threshold-Kt`, Part 2) | `asymHomThreshold_c3_c5_single_pos` | $\delta_{\hom}(\{C_3, C_5\}, \{H\}) > 0$ for every nonempty finite graph $H$ |
| Theorem 1.3 (`thm:threshold-odd-girth`) | `asymHomThreshold_oddCycle_pattern_pos` | $\delta_{\hom}(\{C_3, \ldots, C_{2k+1}\}, \{C_3, \ldots, C_{2k-3}, H\}) > 0$ for $k \ge 2$, nonempty $H$, and $\mathrm{og}(H) \ge 2k - 1$ |
| Exact Mycielskian Threshold | `asymHomThreshold_iteratedGenMycielski_eq` | $\delta_{\hom}(\{C_3, \ldots, C_{2k+1}\}, \{C_3, \ldots, C_{2k-3}, \Gamma_{k-2}^t\}) = \frac{1}{3\lvert V(\Gamma_{k-2}^t)\rvert}$ for $k \ge 2, t \ge 3$ |
| Conjecture Refutation | `not_ghwAsymmetricOddCyclesConjecture` | $\neg \mathrm{GhwAsymmetricOddCyclesConjecture}$ (counterexample to $\delta_{\hom}(\mathcal{C}_{2t+3}; \mathcal{C}_{2t+1}) = 0$ for all $t \ge 1$) |

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2609.25390/Defs.lean` | Sections 1 & 2 | Finite pattern packing (`toFinPattern`), asymmetric threshold infimum helpers on `SimpleGraph.asymHomThreshold`, generalized Mycielskians $M_k(\Gamma)$ and $\Gamma_k^t$, Borsuk graphs $Bor(d, \theta)$ |
| `Papers/arxiv-2609.25390/GeneralizedMycielskian.lean` | Section 2.1 | Odd girth invariance (`lem:og-Myc`), universality (`lem:Myc-universal`), prescribed-length walks (`lem:exists-walk`), closed walks & cycles through vertex pairs (`lem:exists-closed-walk-Myc`, `obs:odd-walk-cycle`, `lem:Myc-2-vtces-odd-cycle`), and induced-subgraph rigidity (`lem:Myc-core`) |
| `Papers/arxiv-2609.25390/BorsukConstruction.lean` | Sections 2.2–2.4 | Chromatic number of $Bor(d, \theta)$ via Borsuk–Ulam, finite subgraph extraction via Tychonoff compactness, regular spherical-cap independent-set covers, high-odd-girth template blow-up (`prop:construction`), and threshold lower bound (`proof:lowerbound`) |
| `Papers/arxiv-2609.25390/RegularityPrep.lean` | Section 3 | Almost-dominating sets (`lem:almost-dom`), degree-form Szemerédi regularity lemma (`lem:deg-regularity`), and sparse-vertex bounds in regular pairs (`lem:regular-few-sparse`) |
| `Papers/arxiv-2609.25390/UpperBoundRefinement.lean` | Section 3 | Iterative neighborhood refinement partitions $\mathcal{R}^1, \ldots, \mathcal{R}^k$, quotient graph $G/\mathcal{R}^k$, and walk lifting (`cl:exists-walk-back`, `cl:exists-walk-between`) |
| `Papers/arxiv-2609.25390/UpperBound.lean` | Section 3 | Quantized degree profiles (`cl:sum-mu`, `cl:Q-stable`), disjoint support & second-support counting (`cl:disjoint-supports`, `cl:large-supports`, `cl:supp-edgeless`, `cl:supp2-disjoint`, `cl:size-supp2`, `cl:all-disjoint`), and threshold upper bound (`prop:proof-upper-bound`) |
| `Papers/arxiv-2609.25390/MainTheorems.lean` | Sections 1 & 4 | Exact threshold identity for $\Gamma_{k-2}^t$, proofs of Theorems `thm:threshold-triangle`, `thm:threshold-Kt`, and `thm:threshold-odd-girth`, and refutation of `SimpleGraph.GhwAsymmetricOddCyclesConjecture` |
| `Papers/arxiv-2609.25390.lean` | All | Public umbrella module re-exporting all formalization components |
