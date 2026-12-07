# A $G$-Invariant Erdős--Hanani Theorem with Applications to Optical Orthogonal and Constant-Weight Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All compiled definitions, intermediate bounds, propositions, lemmas, theorems, corollaries, and
examples in `G-invariant.tex` (`arXiv:2610.10973`) formalized
faithfully under the paper's stated assumptions.

## Source & Attribution

- **Title**: *A $G$-Invariant Erdős--Hanani Theorem with Applications to Optical Orthogonal and Constant-Weight Codes*
- **Author(s)**: Yeow Meng Chee
- **Copyright**: Copyright © 2026 Yeow Meng Chee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.10973 (`arXiv:2610.10973v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a faithful Lean 4 formalization of Yeow Meng Chee, *"A $G$-Invariant Erdős--Hanani Theorem with Applications to Optical Orthogonal and Constant-Weight Codes"* (`arXiv:2610.10973`, compiled source `G-invariant.tex`).

All proofs in the paper and all supporting combinatorial/coding-theoretic infrastructure are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with one peer-reviewed published external theorem stated as a `PaperLib` megatheorem:
- `MultiHypergraph.kahn_chromaticIndex` (`PaperLib.Combinatorics.Hypergraph.ChromaticIndex`): Kahn's asymptotic hypergraph chromatic index theorem (*J. Combin. Theory Ser. A* 73 (1996), 1–59; see also Kang–Kelly–Kühn–Methuku–Osthus 2023).

## Formalized Results & Module Map

- [`SeparationParameters.lean`](Papers/arxiv_2610_10973/SeparationParameters.lean): Semiregular non-free subset counting (`lem:nu`), free packing upper bound (`prop:pairs`), `t`-separated subsets (`IsTSeparated`, `lem:sep-basic`), excess pair counts (`sepExcessCount`), separation parameter `packingAlpha` (`lem:sep-count`, `\eqref{eq:alpha-nu}`, `\eqref{eq:alpha-sum}`), codegree parameter `packingBeta` (`\eqref{eq:codeg}`), and hypergeometric containment probability inequalities (`\eqref{eq:prob}`, `\eqref{eq:condprob}`).
- [`OrbitHypergraph.lean`](Papers/arxiv_2610_10973/OrbitHypergraph.lean): Orbit multi-hypergraphs `orbitHypergraph` and `fullOrbitHypergraph`, matching-to-packing lifting (`lem:matching-packing`), and the restricted packing lower bound (`prop:restricted`, via `MultiHypergraph.kahn_matching_card_ge`), plus a concrete Fano plane realization on `ZMod 7`.
- [`SemiregularBounds.lean`](Papers/arxiv_2610_10973/SemiregularBounds.lean): Directed path/cycle decomposition bounding `packingAlpha` and `packingBeta` for semiregular (`IsCancelSMul`) actions (`lem:semireg`).
- [`MainTheorems.lean`](Papers/arxiv_2610_10973/MainTheorems.lean): General $G$-invariant Erdős--Hanani theorem (`thm:general`), Rödl's theorem, semiregular Erdős--Hanani theorem (`thm:geh`) and asymptotic dichotomy, Corollary 13 (`cor:few`, semiregular groups with at most three involutions), and the elementary abelian `2`-group obstruction (`ex:elementary`).
- [`DihedralPackings.lean`](Papers/arxiv_2610_10973/DihedralPackings.lean): Non-semiregular `DihedralGroup v` packings on `ZMod v` (Section 6: `t ≥ 3` asymptotic optimality and `t = 2` vanishing).
- [`GroupDivisiblePackings.lean`](Papers/arxiv_2610_10973/GroupDivisiblePackings.lean): Transversal subsets, group divisible `t`-packings, the second-coordinate cyclic shift subgroup, and uniform asymptotic optimality of `gdPackingNum` (`thm:gd`, `\eqref{eq:gd-bound}`).
- [`AMOPPOOC.lean`](Papers/arxiv_2610_10973/AMOPPOOC.lean): 2-D and multidimensional OOCs with at most one pulse per wavelength (`IsAMOPPOOC`), autocorrelation-zero equivalence, and uniform asymptotic attainment of `amoppMaxCard` (`cor:amopp`).
- [`GroupOOC.lean`](Papers/arxiv_2610_10973/GroupOOC.lean): Nested-floor Johnson bounds (`johnsonPackingBound`, `johnsonOOCBound`), general `G`-OOCs, 1-D binary OOCs, and the orbit-packing equivalence (`lem:ooc-packing`).
- [`OpticalOrthogonal.lean`](Papers/arxiv_2610_10973/OpticalOrthogonal.lean): Asymptotic Johnson-bound attainment for 1-D OOCs (`cor:ooc`), arbitrary finite-group OOC asymptotics/obstructions (Section 5.1 remarks), and the Fano `(7, 3, 1)`-OOC realization.
- [`MultidimOOC.lean`](Papers/arxiv_2610_10973/MultidimOOC.lean): Multidimensional OOCs (`cor:nd`, `\eqref{eq:johnson-nd}`) and optical orthogonal signature pattern codes (`cor:oospc`), with concrete `(2 × 7, 3, 1)`, `(3, 3, 3, 1)`, and `(2, 4, 3, 1)` witnesses.
- [`QuasiCyclicCodes.lean`](Papers/arxiv_2610_10973/QuasiCyclicCodes.lean): Rödl asymptotic attainment for binary constant-weight codes $A(n, 2\delta, w)$, cyclic and index-`ℓ` quasi-cyclic binary constant-weight codes (`cor:cyclic`), `ℓ = 1` OOC and `ℓ = n` Rödl specializations, unrestricted maximum $Q$ asymptotics, and strict separation on `ZMod 6`.

## Scope & Verification Notes

- Formalization scope covers all mathematical definitions, lemmas, propositions, theorems, corollaries, examples, and concluding dihedral remarks of `arXiv:2610.10973` (`Table 1` summarizes parameters proven in the corresponding subsections; prior-work historical survey comparisons and funding acknowledgements are non-theorem prose).
- Verified with `lake build`, `lake exe runLinter`, and `lake exe module-system` against `Mathlib`, `TauCeti`, and `PaperLib`.
