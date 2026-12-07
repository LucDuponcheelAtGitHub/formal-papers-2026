# Formalization of *The Generalized Random Access Problem for Linear Codes* (`arXiv:2608.20152v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *The Generalized Random Access Problem for Linear Codes* by Anina Gruica, Antonio Petrillo, and Ferdinando Zullo (`arXiv:2608.20152v1`).

## Source & Attribution

- **Title**: *The Generalized Random Access Problem for Linear Codes*
- **Author(s)**: Anina Gruica, Antonio Petrillo, Ferdinando Zullo
- **Copyright**: Copyright © 2026 Anina Gruica, Antonio Petrillo, Ferdinando Zullo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.20152 (`arXiv:2608.20152v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2608_20152.lean` and `Papers/arxiv_2608_20152/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2608.20152v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

Every definition, lemma, proposition, theorem, corollary, example, remark, and Table 1 numerical comparison across Sections 2–8 of `generalized_random_access.tex` (`arXiv:2608.20152v1`) is formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open conjectures assumed.

General mathematical prerequisites on Gaussian $q$-binomial inversion, subspace-lattice Möbius inversion over finite division rings, and projective spanning-subset enumeration are formalized under standard Lean axioms in `PaperLib.LinearAlgebra.FiniteDimensional.QBinomialInversion`.

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Key Contents |
|:--- |:--- |:--- |
| Sections 2 & 2.1 | [`Model.lean`](Papers/arxiv_2608_20152/Model.lean) | Recovering sets (`IsRecoveringSet`), product sampling measure (`samplingMeasure`), random access variable (`recoveryTimeENat`, `expectedRecoveryTime`), `maxExpectedRecoveryTime`, `avgExpectedRecoveryTime`, extremal parameters (`prob:generalized-random-access`), `alphaCount`, `IsSystematic`, and projective system equivalence. |
| Sections 3.1 & 3.2 | [`ExpectationFormula.lean`](Papers/arxiv_2608_20152/ExpectationFormula.lean) | Zero-column replacement monotonicity, general expectation formula (`lem:general-expectation`), properties of `alphaCount` and upward closure (`prop:alpha-properties`), and interpolation monotonicity (`rem:interpolation-monotonicity`). |
| Section 3.3 | [`DualCode.lean`](Papers/arxiv_2608_20152/DualCode.lean) | Dual-code recovery characterizations (`lem:dual-recovery-single`, `cor:dual-recovery-I`), dual minimum-distance obstructions (`prop:dual-distance-alpha`), and dual-MDS specialization (`rem:dual-mds`). |
| Section 3.4 | [`AutomorphismGroup.lean`](Papers/arxiv_2608_20152/AutomorphismGroup.lean) | Information-preserving automorphisms (`InfoAut`), induced permutation group (`inducedInfoPermGroup`, `prop:automorphism-orbits`), orbit-reduction formulas (`cor:orbit-reduction`), and `m`-homogeneity (`cor:m-homogeneous`). |
| Section 3.5 | [`ElementaryExamples.lean`](Papers/arxiv_2608_20152/ElementaryExamples.lean) | Asymmetric encoder (`asymmetricGeneratorMatrix`, `ex:asymmetric`) and systematic single-parity-check encoder (`singleParityGeneratorMatrix`, `ex:single-parity`). |
| Section 4 | [`GeneralBounds.lean`](Papers/arxiv_2608_20152/GeneralBounds.lean) | Minimal recovering sets (`def:minimal-recovering-sets`), coupon-collector identities, pointwise bounds (`prop:pointwise-bounds`), universal rate-sensitive and combinatorial lower bounds (`thm:universal-lower-bounds`, `rem:bounds-extremes`), extremal bounds (`cor:extremal-general-bounds`), and disjoint recovering sets (`prop:disjoint-recovering-sets`). |
| Section 5 | [`SystematicMDS.lean`](Papers/arxiv_2608_20152/SystematicMDS.lean) | Systematic MDS expectation `mdsExpectedValue` (`thm:mds-general`), strict monotonicity (`prop:mds-monotone`), extreme values and `n → ∞` limit (`cor:mds-extremes`), dimension-three formulas (`\eqref{eq:mds-k3-m2}`, `\eqref{eq:mds-k3-m3}`), and concrete `[5, 3, 3]_5` MDS witness over `ZMod 5`. |
| Section 6 | [`SimplexEncoder.lean`](Papers/arxiv_2608_20152/SimplexEncoder.lean) | Simplex encoder `simplexGeneratorMatrix`, spanning-subset count `betaSimplex` (`lem:beta-simplex`), `alphaCount_simplexGeneratorMatrix` (`prop:alpha-simplex-general`), triple-sum formula (`thm:simplex-general-expectation`), extremal regimes (`rem:simplex-extremes`), state recursion (`prop:simplex-recursion`), and dimension-three evaluations (`ex:simplex-small-values`). |
| Section 7 (`\label{sec:dimension-three}`, combinatorics) | [`QuasiArc.lean`](Papers/arxiv_2608_20152/QuasiArc.lean) | Balanced quasi-arcs (`BalancedQuasiArc`), fundamental-triangle incidence geometry, and exact `alphaCount` formulas (`prop:quasi-alpha-single`, `prop:quasi-m2`, `prop:quasi-m3`). |
| Section 7 (`\label{sec:dimension-three}`, expectations & asymptotics) | [`QuasiArcExpectation.lean`](Papers/arxiv_2608_20152/QuasiArcExpectation.lean) | Closed expected recovery times (`\eqref{eq:quasi-m1}`–`\eqref{eq:quasi-m3}`), worst-case/average parameters, and `x → ∞` limits `(17 / 6, 3, 19 / 6)` (`cor:quasi-asymptotics`). |
| Section 7 (`\label{sec:dimension-three}`, prime-field construction) | [`QuasiArcExistence.lean`](Papers/arxiv_2608_20152/QuasiArcExistence.lean) | Explicit prime-field construction (`balancedQuasiArcOfPrime`) and existence for every weight (`exists_balancedQuasiArc_forall`, `exists_balancedQuasiArc_generatorMatrix`). |
| Section 8 (`\label{sec:discussion}`, Table 1 `\label{tab:numerics}`) | [`RegimeComparison.lean`](Papers/arxiv_2608_20152/RegimeComparison.lean) | Uniform dimension-three regime comparisons (`quasiArcExpectedValue_one_lt_three`, `mdsExpectedValue3_lt_quasiArcExpectedValue_three`), computable rational evaluation, and all nine rows of Table 1 (`q ∈ {4, 7, 13}`, `\|I\| ∈ {1, 2, 3}`). |
| Umbrella | [`Papers/arxiv_2608_20152.lean`](Papers/arxiv_2608_20152/) | Public re-export of all twelve section modules. |
