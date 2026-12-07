# Affine Filtering Measurements and Their Applications to Quantum Decoding (`arXiv:2606.07852v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Affine Filtering Measurements and Their Applications to Quantum Decoding*
- **Author(s)**: Avijit Mandal, Noah Shutty, Henry D. Pfister, Stephen P. Jordan
- **Copyright**: Copyright © 2026 Avijit Mandal, Noah Shutty, Henry D. Pfister, Stephen P. Jordan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.07852 (`arXiv:2606.07852v2`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, lemmas, propositions, theorems, corollaries, and algorithmic soundness guarantees across Sections 2, 3, and 4 of `arXiv:2606.07852v2` (compiled TeX files `quantum_main.tex`, `affine_povm_lp.tex`, and `affine_spc_decoder.tex`).
- **Outside scope**: Section 5 (*Numerical Results*, Table 1 and Figures 1–6) and Appendix A (*Computing Expected Linear Equations using LP for Non-SPC Codes*, Table 2) present empirical simulations and numerical LP evaluations rather than formal mathematical theorems.

## Module Structure

All declarations reside inside `namespace Papers.arxiv_2606_07852` and are exported via [arxiv_2606_07852.lean](Papers/arxiv_2606_07852/):

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| [Subspaces.lean](Papers/arxiv_2606_07852/Subspaces.lean) | Section 2.2 | Linear code subspaces `properCodeSubspaces`, parity-check maps `parityCheckMap`, cardinalities, and affine cosets `affineCoset` |
| [Characters.lean](Papers/arxiv_2606_07852/Characters.lean) | Section 2.2 (Lemma 2.7) | Dual character group `dualChars`, annihilator `charAnnihilator`, dual cosets `dualCosetFinset`, and character orthogonality identities |
| [QuditOperators.lean](Papers/arxiv_2606_07852/QuditOperators.lean) | Sections 2.1, 3 | Single-/multi-qudit `X^a`, `Z^a`, `QFT`, pure-state projectors `pureStateProjector`, codeword states `codewordState`, and `codewordGram` |
| [Defs.lean](Papers/arxiv_2606_07852/Defs.lean) | Sections 2.2, 3 | `CQChannel`, `PureStateChannel`, `USDPOVM`, `CodewordFilteringPOVM`, `AffineFilteringPOVM`, codeword spans, `gramEigenvalue`, `etaValue`, and SDP/LP definitions |
| [Channels.lean](Papers/arxiv_2606_07852/Channels.lean) | Section 2.2 | Pretty good measurement `CQChannel.pgmOperator`, `CQChannel.symmetricHolevoInfo`, optimal USD properties, and codeword-filtering embedding |
| [AffineSymmetry.lean](Papers/arxiv_2606_07852/AffineSymmetry.lean) | Sections 3.1–3.2 | Coset symmetrization `IsCosetSymmetric`, `X`-shift covariance, and subspace restriction to `W_{~V_s}^⊥ ∩ W` |
| [CharacterBasis.lean](Papers/arxiv_2606_07852/CharacterBasis.lean) | Section 3.3 | Gram eigenvectors `gramEigenvector`, positive definiteness vs positive `gramEigenvalue`, `charVec` basis, and subspace/erasure diagonalization |
| [ZetaBasis.lean](Papers/arxiv_2606_07852/ZetaBasis.lean) | Section 3.4 | Dual-coset basis `zetaVec`, orthonormality, basis completeness on `W_{~V_s}^⊥ ∩ W`, and zeta-basis POVM diagonalization |
| [SDPLPEquivalence.lean](Papers/arxiv_2606_07852/SDPLPEquivalence.lean) | Sections 3.5–3.6 | Constructive POVM `povmFromBeta`, SDP = `β`-LP = `θ`-LP = Dual LP strong duality, and compactness attainment |
| [SpectralAndPerturbation.lean](Papers/arxiv_2606_07852/SpectralAndPerturbation.lean) | Sections 3.7–3.8 | Two-level Gram spectrum optimum (`κ_min * dim(C)`), codeword-filtering optimality, `|ψ^ε⟩` perturbation convergence, and `[3, 2, 2]_2` witness |
| [SPCDecoder.lean](Papers/arxiv_2606_07852/SPCDecoder.lean) | Section 4 | i.i.d. PSC seed `iidSeedState`, `Matrix.piKronecker` product factorization, interior Gram positivity, SPC outcome probabilities, and Algorithm 1 linear-system soundness |
