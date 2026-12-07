# Formalization of *Geometry-Induced Hodge Stars on Rips and Dowker--Rips Complexes* (`arXiv:2607.18692`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Geometry-Induced Hodge Stars on Rips and Dowker--Rips Complexes*
- **Author(s)**: Jiahui Chen, Sebastian Wilcox
- **Copyright**: Copyright © 2026 Jiahui Chen, Sebastian Wilcox (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.18692v1 (`arXiv:2607.18692v1`); arXiv math.AT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes every definition, lemma, proposition, remark, and mathematical validation example in `paper_hodge_star.tex` (`arXiv:2607.18692`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2607_18692`.

The formalization builds on canonical shared carriers from Mathlib, TauCeti, and PaperLib (`PreAbstractSimplicialComplex`, `AbstractSimplicialComplex`, `SimpleGraph.cliqueComplex`, `AbstractSimplicialComplex.flagClosure`, `AbstractSimplicialComplex.hodgeLaplacian`, `Affine.Simplex`, `TauCeti.orderedSimplicialChainComplex`, and `Matrix.vonNeumannEntropy`). `Figure 1` (`example_2_hodge_weighted.pdf`) is a scatter plot illustrating the `L_0` and `L_1` spectra for Example 6.2; the mathematical point cloud, simplicial complex, Betti numbers, and exact/certified `L_0` spectra of Example 6.2 are proved directly in `ExampleEllipseStars.lean`.

## Module Structure

All modules are re-exported by `Papers/arxiv-2607.18692.lean` (`Papers.arxiv_2607_18692`):

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| `Complexes.lean` | Section 2 (Defs 2.1–2.3) | Witness sets, Dowker complexes `D_R(X, Y)`, metric Dowker complexes `D_ε(X, Y)`, Dowker--Rips complexes `DR_R(X, Y) = F(D_R(X, Y))`, closed Vietoris--Rips complexes `VR_ε(X)`, and `k`-flagification `F_k(K)`. |
| `WeightedHodge.lean` | Sections 3–4 (Defs 3.1, 3.3; Rem 3.4; Lem 4.3; Props 4.4–4.5; Rem 4.6) | Signed boundary/coboundary matrices, real simplicial cohomology `H^k(K; ℝ)`, weighted cochain inner products `αᵀ M_k β`, weighted adjoint `δ_{k+1}^M = M_k⁻¹ d_kᵀ M_{k+1}` and uniqueness, weighted self-adjointness and positivity of `Δ_k^M`, three-way weighted Hodge decomposition, and Betti-number preservation `dim ker Δ_k^W = dim H^k(K; ℝ) = β_k(K)`. |
| `WeightedChainHodge.lean` | Section 3 (Rem 3.2) | Weighted chain Laplacian `L_k^W`, symmetric representative `Δ̂_k^W = W_k^{1/2} L_k^W W_k^{-1/2}`, transposition relation `(L_k^W)ᵀ = Δ_k^{W⁻¹}`, characteristic-polynomial and spectral equality between `L_k^W` and `Δ̂_k^W`, and isometric identification with `AbstractSimplicialComplex.hodgeLaplacian`. |
| `GeometricStars.lean` | Sections 3–5 (Defs 3.5–3.9; Rems 3.10, 4.2, 5.1; Prop 4.1) | Identity, birth-scale, Euclidean simplex-volume (Heron and Cayley--Menger identities), measure/counting/relational witness-supported, and soft witness (including self-witness `Y = X`) Hodge stars; asymptotic decay rate `lim_{t → 0⁺} (-t log s_t(σ; Y)) = D*(σ)`, separation bounds `D*(σ) ≤ #σ ε²` on `D_ε` and `D*(σ) > ε²` on `DR_ε \ D_ε`, and concrete fixed-bandwidth reversal example. |
| `SpectralDescriptors.lean` | Section 5 | Ascending eigenvalues of `Δ̂_k^W`, zero-eigenvalue multiplicity equal to `β_k(K)`, spectral gaps, first nonzero eigenvalue, heat trace `Tr(e^{-s Δ̂_k^W})` with large-time limit `β_k(K)`, Gibbs density matrix, and spectral (von Neumann) entropy `S(ρ_k^W(s)) = -∑ p_j log p_j`. |
| `SpectralPersistence.lean` | Section 5 | Persistent spectral curves (`λ_j^{(k)}(ε)`, first nonzero eigenvalue, heat trace, spectral entropy) along simplicial filtrations, and weight-independence and functoriality of inclusion-induced persistent homology maps transported via harmonic representatives. |
| `SpectralExampleHelpers.lean` | Section 6 (shared infrastructure) | Planar/spatial Euclidean point helpers, simplex cell enumerations, explicit boundary-matrix formulas, connectivity and Euler--Poincaré Betti helpers, characteristic-polynomial-to-eigenvalue bridges, quadratic root localization, and Taylor exponential bounds. |
| `ExampleBaseline.lean` | Section 6 (Example 6.1) | Four-point path `X_path` vs. star `X_star` at `ε = 1.05`: identical `H_0` persistence barcodes across all scales `0 ≤ ε₁ ≤ ε₂`, exact `L_0` spectra `{0, 2 - √2, 2, 2 + √2}` (`≈ {0, 0.586, 2, 3.414}`) vs. `{0, 1, 1, 4}`, and spectral separation. |
| `ExampleEllipseStars.lean` | Section 6 (Example 6.2) | Six-point ellipse complex at `ε = 1.7` (16 simplices, `β_0 = β_1 = 1`, `β_2 = 0`), `ℤ/2 × ℤ/2` block-diagonalization of `L_0^W`, exact identity spectrum `{0, 1, 3, 3, 4, 5}`, and certified bounds for simplex-volume (`{0, 0.748, 2.687, 3.111, 3.696, 4.020}`) and self-witness soft (`{0, 3.590, 5.865, 8.797, 25.680, 32.201}`) spectra. |
| `ExampleWitnessSeparation.lean` | Section 6 (Example 6.3, Rem 6.4) | Equilateral triangle landmarks and edge-midpoint witnesses at `ε = 0.51`: incidence matrix, `D_ε` (`β_1 = 1`) vs. `DR_ε` (`β_1 = 0`), exact `D*` (`0.5` vs. `1.25`), certified Table 1 bounds (`t = 0.2`, `η = δ = 10⁻⁸`), and `L_1` spectra for binary (`{0, 6, 6}` vs. `{6, 6, 1.30 × 10⁸}`) and soft (`{18.73, 18.73, 21.43}`) witness stars. |
| `ExampleTetrahedron.lean` | Section 6 (Example 6.5) | Unit corner tetrahedron in `ℝ³` at `ε = 1.5` (all 15 simplices, `β_0 = 1`, `β_1 = β_2 = β_3 = 0`), Cayley--Menger volume `1/6`, `S_3`-symmetric diagonalization of `L_2^W` and `L_3^W`, and certified bounds for simplex-volume (`L_2 ≈ {7.727, 8.828, 8.828, 14.196}`, `L_3 ≈ {14.196}`) and self-witness soft (`L_2 ≈ {3.740, 5.806, 5.806, 8.064}`, `L_3 ≈ {3.740}`) spectra. |

## Verification

Build and audit the entire formalization via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_18692'
lake exe axioms --module 'Papers.arxiv_2607_18692'
```
