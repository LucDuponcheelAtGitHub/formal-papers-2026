# Paths Maximize the Expected Range of Graph-Indexed Random Walks (`arXiv:2609.19728`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Paths maximize the expected range of graph-indexed random walks*
- **Author(s)**: Yinfeng Zhu
- **Copyright**: Copyright © 2026 Yinfeng Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19728 (`arXiv:2609.19728v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the complete proof of the Benjamini–Häggström–Mossel (BHM) expectation theorem (`thm:bhm`) and the Loebl–Nešetřil–Reed (LNR) expectation theorem (`cor:lnr`) from `arXiv:2609.19728` inside `namespace Papers.arxiv_2609_19728`. All declarations are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All graph definitions, paths, bipartiteness, acyclicity, and block-cut decompositions are built directly on Mathlib and TauCeti's canonical `SimpleGraph` and `PMF` APIs (`SimpleGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.Connected`, `SimpleGraph.IsBipartite`, `SimpleGraph.IsAcyclic`, `SimpleGraph.IsTree`, `completeBipartiteGraph`, `completeGraph`, `PMF`), together with `TauCeti.Combinatorics.SimpleGraph.PathGraph`, `TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut`, `TauCeti.Analysis.SpecialFunctions.Beta`, and `TauCeti.Analysis.Fourier.ZMod`.

## Main Theorems

| Paper Result | Label | Lean 4 Declaration |
|:--- |:--- |:--- |
| BHM expectation conjecture | `thm:bhm`, `eq:bhm` | `Papers.arxiv_2609_19728.bhm_expectation_inequality` |
| LNR expectation conjecture (weak & strict) | `cor:lnr`, `eq:lnr` | `Papers.arxiv_2609_19728.lnr_expectation_inequality`, `lnr_expectation_strict_of_cyclic` |
| Zero-edge contraction comparison | `prop:lazy-contraction`, `eq:lazy-contraction` | `Papers.arxiv_2609_19728.lazy_contraction_comparison`, `lazy_contraction_comparison_eq_iff` |
| BHM implies LNR | `prop:implication`, `eq:implication` | `Papers.arxiv_2609_19728.bhm_implies_lnr` |
| Single-class comparison | `prop:single-class`, `eq:single-class` | `Papers.arxiv_2609_19728.single_class_comparison`, `single_class_comparison_strict` |
| Bipartition-size bound | `eq:partition-bound` | `Papers.arxiv_2609_19728.bhm_expectation_partition_bound` |

## Section-to-Module Mapping

| Source File / Section | Content | Lean 4 Module |
|:--- |:--- |:--- |
| `main.tex` (`sec:intro`, `eq:lazy-path`) | Standard & lazy height functions, ranges, path range expectations | [`HeightFunctions.lean`](Papers/arxiv_2609_19728/HeightFunctions.lean) |
| `main.tex` (`sec:decimation`), `bhm_proof.tex` (`lem:extend`), `lnr_corollary.tex` (`eq:block-ranks`) | Zero-edge sets, graphic rank, quotient graphs, local forest extension, one-point union additivity | [`GraphContraction.lean`](Papers/arxiv_2609_19728/GraphContraction.lean) |
| `main.tex` (`lem:fullzero`, `lem:marginal`, `prop:decimation`, `lem:reflection`) | Quotient conditioning, single-class marginal, range decomposition, common-neighbour reflection | [`Decimation.lean`](Papers/arxiv_2609_19728/Decimation.lean) |
| `bhm_proof.tex` (`eq:edge-model`, `lem:boundary`) | Weighted edge model and constant-boundary maximization via discrete Fourier transform | [`FourierBoundary.lean`](Papers/arxiv_2609_19728/FourierBoundary.lean) |
| `main.tex` (`lem:pgf`, `lem:envelope`, `prop:comparison`, `lem:budget`), `lnr_corollary.tex` (`lem:lazy-budget`) | Generating-function inequality, positive-kernel path envelope, range comparison, parity-error budgets | [`PathEnvelope.lean`](Papers/arxiv_2609_19728/PathEnvelope.lean) |
| `bhm_proof.tex` (`prop:bhm-surplus`) | Auxiliary-graph rank surplus when the auxiliary graph contains a cycle | [`BhmSurplus.lean`](Papers/arxiv_2609_19728/BhmSurplus.lean) |
| `lnr_corollary.tex` (`lem:lazy-forest`) | Switching forest bound (`p = 1/3` / `2/3`) in the uniform lazy model | [`LazyForest.lean`](Papers/arxiv_2609_19728/LazyForest.lean) |
| `lnr_corollary.tex` (`lem:lazy-surplus`) | Lazy zero-edge rank surplus (`Δ_G ≥ 2/(7d)`) via 2-connected blocks and ear decomposition | [`LazySurplus.lean`](Papers/arxiv_2609_19728/LazySurplus.lean) |
| `bhm_proof.tex` (`prop:single-class`) & `lnr_corollary.tex` (`prop:lazy-contraction`) | Tree edge-increment bijection and Poisson–Binomial dominance | [`TreeIncrements.lean`](Papers/arxiv_2609_19728/TreeIncrements.lean) |
| `bhm_proof.tex` (`prop:single-class`, `eq:balance`, `eq:path-decimation`, `eq:partition-bound`), `main.tex` (`thm:bhm`) | Single-class comparison, binomial-half concavity/balancing, path decimation, BHM induction | [`BhmTheorem.lean`](Papers/arxiv_2609_19728/BhmTheorem.lean) |
| `lnr_corollary.tex` (`prop:lazy-contraction`, `prop:implication`), `main.tex` (`cor:lnr`), `example_setup.tex`, `example_lnr.tex` | Contraction comparison, BHM ⇒ LNR, Corollary LNR, concrete checks on `K_{2,3}` and `K_3` | [`LnrCorollary.lean`](Papers/arxiv_2609_19728/LnrCorollary.lean) |
| Root export | Umbrella public re-export of the formalization | [`../arxiv-2609.19728.lean`](Papers/arxiv_2609_19728/) |

## Related formalizations

- **Companion Lean formalization (Yinfeng Zhu)** ([https://github.com/yinfengzhu7-oss/graph-indexed-random-walk-lean](https://github.com/yinfengzhu7-oss/graph-indexed-random-walk-lean)) — Original Lean formalization referenced in arXiv:2609.19728; this Lean 4 package is an independent AI-generated formalization from the paper.
