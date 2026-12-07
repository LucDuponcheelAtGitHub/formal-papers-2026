# Discrete Dirac Equation on Quantum Graphs (`arXiv:2609.07539v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mashrab Akramov, Carsten Trunk, and Davron Matrasulov, *"Discrete Dirac equation on quantum graphs: A model of a Dirac particle in a branched lattice"*, `arXiv:2609.07539v1` (`main.tex`, compiled portion through `\end{document}`).

## Source & Attribution

- **Title**: *Discrete Dirac equation on quantum graphs: A model of a Dirac particle in a branched lattice*
- **Author(s)**: Mashrab Akramov, Carsten Trunk, Davron Matrasulov
- **Copyright**: Copyright © 2026 Mashrab Akramov, Carsten Trunk, Davron Matrasulov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07539 (`arXiv:2609.07539v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, exact analytical solutions, completeness and quantization theorems, secular matrix determinant factorizations, continuum limits, and concrete joint non-vacuity witnesses are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiom pillars.

- **Analytical scope**: Every compiled mathematical equation, boundary condition, eigenvalue characterization, secular determinant criterion, and continuum limit across Sections 2–5 (`\label{section1}` through `\label{sec_branched}`) is formalized on canonical shared types.
- **Numerical tables and figures**: Tables 1 and 2 report floating-point decimal approximations of the first five nonzero eigenvalues for concrete step sizes and star edge lengths `(1.2, 1.7, 2.1)`. While the exact secular quantization equations (`\sum_{j=2}^4 \tan(k L_{1,j}) = 0` in Eq. `(25)` and Eq. `(35)`), joint satisfiability of all hypotheses at `L = (1.2, 1.7, 2.1)`, `a = 0.1`, `N = (12, 17, 21)`, `m = 1`, `k = 1`, and genuine nontrivial continuous and discrete star-graph eigenmode existence for `k \in (0.8, 0.9)` (`exists_nontrivial_contStar_eigenmode`, `exists_nontrivial_discreteStar_eigenmode`) are proved formally, floating-point decimal approximations in the tables are numerical illustrations. Figures 1a–1b (`star_continuous.pdf`, `star_discrete.pdf`) illustrate the 4-vertex star topology and discrete edge subdivisions captured by `starGraph4`, `discreteGraphPhi`, and `discreteGraphChi`.

## Modules

- `Papers/arxiv_2609_07539.lean`: Umbrella export module `Papers.arxiv_2609_07539`.
- `Papers/arxiv_2609_07539/Defs.lean`: Relativistic dispersion (`diracEnergy`, `diracGamma`), lattice grid and discrete phase/wavenumber (`latticePoint`, `discreteShift`, `discreteWaveNumber`) with continuum limits `(12)`, classical and $H^1((0, L), \mathbb{C})$ interval Dirac predicates, discrete finite-chain predicates, edge-count identity `(15)` (`\label{E}`, `half_sum_adjMatrix_eq_card_edgeSet`), 4-vertex star graph (`starGraph4`), and metric-graph realization (`toDiracMetricGraph`).
- `Papers/arxiv_2609_07539/IntervalDirac.lean`: Sections 2–3 — continuous and discrete 1D interval spinor solutions, momentum and energy eigenvalues, classical and $H^1((0, L), \mathbb{C})$ completeness and momentum quantization, discrete completeness and quantization, continuum limits of eigenvalues and spinors, and concrete interval non-vacuity witnesses.
- `Papers/arxiv_2609_07539/ContinuousQuantumGraph.lean`: Section 4 — continuous quantum graphs `(14)`–`(22)` on `SimpleGraph V`, Sobolev $H^1((0, L_{i,j}), \mathbb{C})$ lifts, vertex continuity `(17)` and current conservation `(18)`, `MetricGraph.IncidHalfEdge` Kirchhoff compatibility, secular matrix `M(k)` `(22)` and determinant criterion `(21)`, star graph secular reduction `(23)`–`(25)`, joint non-vacuity witnesses on `starGraph4` and `K_3`, and nontrivial continuous star-graph eigenmode existence (`exists_nontrivial_contStar_eigenmode`).
- `Papers/arxiv_2609_07539/DiscreteQuantumGraph.lean`: Section 5.1 — discrete branched-lattice edge ansatz `(29)` solving `(26)` and `(27)`, discrete current conservation `(28)`, secular system `(31)`, discrete secular matrix `m(k)` and determinant criterion `(32)`, trigonometric identity underlying the star reduction, and edge-spinor continuum limits `(30)`.
- `Papers/arxiv_2609_07539/StarLattice.lean`: Section 5.2 — discrete star-graph topology `(33)` and vertex conditions `(34)`, unnumbered star secular system, exact determinant factorization and scalar secular equation `(35)`, continuum limits `m(k) -> M(k)` and `(35) -> (25)`, discrete star non-vacuity witness, and nontrivial discrete star-graph eigenmode existence (`exists_nontrivial_discreteStar_eigenmode`).

## Canonical Structures Used

- `SimpleGraph`, `SimpleGraph.adjMatrix`, `SimpleGraph.starGraph` (`Mathlib.Combinatorics.SimpleGraph`)
- `Matrix`, `Matrix.det`, `Matrix.IsSymm`, `Matrix.exists_mulVec_eq_zero_iff` (`Mathlib.LinearAlgebra.Matrix`)
- `MetricGraph`, `MetricGraph.IncidHalfEdge` (`PaperLib.Analysis.MetricGraph.Defs`)
- `TauCeti.W12Complex` (`PaperLib.Analysis.Sobolev.ComplexInterval.Basic`)
- `Real.arcsin`, `Real.sin_gt_sub_cube`, and trigonometric bounds (`Mathlib.Analysis.SpecialFunctions.Trigonometric`)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_07539'
lake exe axioms --module 'Papers.arxiv_2609_07539'
```
