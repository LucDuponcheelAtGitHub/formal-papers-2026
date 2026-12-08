# Quantum uncertainty in a macroscopic domain (`arXiv:2608.09262v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Quantum uncertainty in a macroscopic domain* (`arXiv:2608.09262v1`) by
Othman Q. Malhas and Bacim Alali.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Quantum uncertainty in a macroscopic domain*
- **Author(s)**: Othman Q. Malhas, Bacim Alali
- **Copyright**: Copyright © 2026 Othman Q. Malhas, Bacim Alali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.09262 (`arXiv:2608.09262v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and concrete examples in the compiled
paper `arXiv:2608.09262v1` (Sections 2–16 and Appendices A–C) are formalized in Lean 4.

## Module Structure

### Shared Foundation Modules (`PaperLib`)

- `Papers/arxiv_2608_09262/Prerequisites/Logic/Propositional/Lindenbaum.lean`: Classical propositional formulas, Boolean
  valuations, models, consistency, semantic consequence, theories, and the Lindenbaum–Tarski
  Boolean algebra (`§§2, 2.1`).
- `Papers/arxiv_2608_09262/Prerequisites/Logic/NonClassical/PartialBooleanAlgebra.lean`: Partial Boolean algebras, local
  compatible operations, orthogonality, weak orthomodular law, isomorphisms, two-valued
  homomorphisms, and the Boolean-algebra embedding (`§4`, `§8.1`).
- `Papers/arxiv_2608_09262/Prerequisites/Logic/NonClassical/PartialBooleanAlgebra/Subspace.lean`: Partial Boolean algebra of
  subspaces of a finite-dimensional inner product space (`§8.1`, Examples 2–3).
- `PaperLib/Order/BooleanAlgebra/Atomic.lean`: Finite atomic Boolean algebra utilities used for
  finite-spectrum observables.
- `PaperLib/LinearAlgebra/QuantumInformation/ProjectiveMeasurement.lean`: Canonical density
  operators (`QuantumInformation.IsDensityOperator`) and Born trace functional (`bornTraceLinear`)
  used in Appendix A.

### Paper Modules (`Papers/arxiv-2608.09262`)

- `Papers/arxiv_2608_09262.lean`: Root umbrella module importing all twelve paper modules.
- `Papers/arxiv_2608_09262/CoreTheory.lean`: Core `ℂ(T)` of a theory, induced theory `𝒯_g`,
  clusters, model characterization, core representation theorem (`ℂ(𝒯_g) ≃ V`), and comparison with
  the Lindenbaum algebra (`§§3, 6, 7`).
- `Papers/arxiv_2608_09262/FiniteDimKS.lean`: Atomic and `n`-dimensional partial Boolean algebras,
  pure and support certainty models, maximal models, frames, pre-frames, and the model-theoretic
  Kochen–Specker criterion (`§§8, 9, 10`).
- `Papers/arxiv_2608_09262/ObservablesDynamics.lean`: Finite-spectrum observables, intrinsic vs.
  extrinsic formulæ, pointer sets, locally/globally admissible outcomes, measurement updates,
  repeatability, and the TFAE characterization of dispersion-free models (`§§11, 13, 14, 15.1`).
- `Papers/arxiv_2608_09262/V12.lean`: The 12-vertex partial Boolean algebra `V₁₂`, atoms and
  frames, `IsNDimPBA V12 3`, `IsNontrivialNDim V12 3`, induced theory `𝒯₁₂`, core witnesses, maximal
  model `v12M511`, pre-frame classification, and `HasKSProperty V12` (`§§5, 6.2, 7.1–7.2, 8.1, 9,
  10.1`).
- `Papers/arxiv_2608_09262/V12Applications.lean`: Finite-spectrum `Observable V12` realizations
  `P₀, Q₀`, `¬ AreCompatibleObs P₀ Q₀`, `IsSynonymous` lexicon, macroscopic axioms `(A1)`–`(A8)`,
  intrinsic outcome/pointer bridges, exact model counts (`53` models, `5` dispersion-free, `18` both
  sharp, `11` non-actualizable), simple uncertainty, back-action (`M₅ ↦ {9}*`), five
  `TwoValuedHom` extensions, `M₇ = {7}*`, and Boolean embedding `v12BoolEmbed : V12 → Set (Fin 5)`
  (`§§11.1, 11.3, 12–15`, `Appendix C`).
- `Papers/arxiv_2608_09262/QuantumStates.lean`: Density operators
  (`QuantumInformation.IsDensityOperator`), Born probabilities (`QuantumInformation.bornTraceLinear`),
  rank-one pure states, support projections, spectral decomposition, and identification of quantum
  probability-one sets with certainty models (`Appendix A`).
- `Papers/arxiv_2608_09262/SingleModule.lean`: The single-module 36-vertex partial Boolean algebra
  `V₃₆`, equivalence class count (`36`), and 4-dimensional PBA structure (`Appendix B`).
- `Papers/arxiv_2608_09262/V140Config.lean`: The 24-letter, 24-side `3 × 3` module configuration
  `Σ`, word congruence, incidence lemma, 140 congruence classes, and quotient operations (`§16`,
  `Appendix C`).
- `Papers/arxiv_2608_09262/V140Algebra.lean`: Partial Boolean algebra `(V₁₄₀, Π₁₄₀)`, atoms,
  frames, 4-dimensionality, 9-loop parity obstruction, intrinsic macroscopic uncertainty, empty-pointer
  upward-closed model, and permutation invariance (`§16`).
- `Papers/arxiv_2608_09262/V140PeresRays.lean`: Peres 24-ray configuration `peresSpecRays` in `ℝ⁴`,
  24 orthogonal four-ray bases `peresBases`, incidence counts, and the explicit bipartite incidence
  isomorphism `(Letter, Side) ↔ (peresSpecRays, peresBases)` (`rem:peres`, `Appendix C`).
- `Papers/arxiv_2608_09262/V140PeresMap.lean`: Exact integer projection matrices and faithful PBA
  embedding `peresMap : V₁₄₀ → Submodule ℝ (EuclideanSpace ℝ (Fin 4))` (`rem:peres`,
  `Appendix C`).
- `Papers/arxiv_2608_09262/V140Peres.lean`: Induced sub-PBA `PeresSub ⊆ Submodule ℝ ℝ⁴`, explicit
  isomorphism `peresPBAIso : V₁₄₀ ≃ PeresSub`, general realization `inducedPeresPBAIso` for any
  bipartite incidence isomorphism, Kochen–Specker obstruction in `ℝ⁴`, and macroscopic uncertainty on
  `PeresSub` (`rem:peres`, `Appendix C`).
