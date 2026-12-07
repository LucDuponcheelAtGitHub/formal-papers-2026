# Distribution of Neumann Eigenvalues on a Euclidean Convex Domain (`arXiv:2603.16135`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kei Funano, *A note on the distribution of Neumann eigenvalues of the Laplacian on a Euclidean convex domain* (`arXiv:2603.16135`).

## Formalization Notes

- **Paper**: Kei Funano, *A note on the distribution of Neumann eigenvalues of the Laplacian on a Euclidean convex domain*, `arXiv:2603.16135` (`main.tex`).

None.

## Source & Attribution

- **Title**: *A note on the distribution of Neumann eigenvalues of the Laplacian on a Euclidean convex domain*
- **Author(s)**: Kei Funano
- **Copyright**: Copyright © 2026 Kei Funano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.16135 (`arXiv:2603.16135v1`); arXiv math.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, intermediate lemmas, propositions, and theorems of `main.tex` (`arXiv:2603.16135`) are formalized inside `namespace Papers.arxiv_2603_16135` over canonical Euclidean open domains `TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))`, Sobolev spaces `TauCeti.W1p MeasureTheory.volume Ω 2`, Lipschitz boundaries `Set.IsLipschitzDomain`, and variational Neumann Laplacian eigenvalues `TauCeti.PDE.neumannEigenvalue`.

## Module Map

### Paper Modules (`Papers/arxiv_2603_16135/`)

- `Papers/arxiv_2603_16135.lean`: Top-level umbrella module re-exporting the formalization.
- `Papers/arxiv_2603_16135/Defs.lean`: Bounded, Lipschitz, and convex Euclidean open domains (`IsBoundedDomain`, `IsBoundedLipschitzDomain`, `IsBoundedConvexDomain`), Euclidean orthotopes and coordinate-axis sorting (`IsOrthotope`, `IsOrthotope.exists_sorted_orthotopeOpen`), finite measure and convex partitions (`IsDomainPartition`, `IsConvexPartition`), boundary-eroded sets (`erodedSet`), and Voronoi cells (`openVoronoiCell`, `closedVoronoiCell`).
- `Papers/arxiv_2603_16135/SpectralBounds.lean`: Section 1–2 spectral ordering and preliminary theorems: John-ellipsoid orthotope sandwich, Funano convex domain monotonicity, Payne–Weinberger diameter bound, Kröger volume upper bound, and Buser partition lower bound.
- `Papers/arxiv_2603_16135/VoronoiCover.lean`: Explicit universal constants (`kroegerPackingConst = 4`, `partitionDiamConst = 24`), dimensional inequalities, eroded-orthotope identity, maximal $2r$-separated packing, and open Voronoi partition construction.
- `Papers/arxiv_2603_16135/OrthotopePartition.lean`: Strict positivity of positive-index Neumann eigenvalues on orthotopes (`neumannEigenvalue_orthotopeOpen_pos`, `IsOrthotope.neumannEigenvalue_pos`), thin-axis product slicing, and dimension-inductive proofs of Section 3 Lemmas 3.1 and 3.2.
- `Papers/arxiv_2603_16135/EigenvalueDistribution.lean`: Orthotope eigenvalue ratio bounds (`orthotope_neumannEigenvalue_upper`, `orthotope_neumannEigenvalue_lower`), symmetric orthotope-sandwich transfer, the main universal Neumann eigenvalue distribution inequalities (`mainTheoremConst = 92^4 * 24^2`, `neumannEigenvalue_distribution_upper`, `neumannEigenvalue_distribution_lower`, `neumannEigenvalue_distribution_bounds`, `exists_universal_const_neumannEigenvalue_distribution`), and concrete three-dimensional domain witnesses (`anisotropicOrthotope3D_distribution_active`, `unitBall3D_distribution_active`).

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Geometry/Convex/OrthotopeSandwich.lean`: Symmetric open/closed orthotopes and rigid John-ellipsoid orthotope sandwich theorems in $\mathbb{R}^n$ under standard Lean axioms.
- `PaperLib/Analysis/Spectral/NeumannSpectrum/Kroeger.lean`: Compactness of $W^{1,2}(\Omega) \hookrightarrow L^2(\Omega)$ on bounded Lipschitz domains and Kröger's Fourier-averaging Riesz-1 and individual Neumann eigenvalue upper bounds under standard Lean axioms.
- `PaperLib/Analysis/Spectral/NeumannSpectrum/Partition.lean`: Measure-exhausting subdomain partitions, zero-mean Neumann Poincaré inequality, Buser's min-max partition lower bound, and product-domain Neumann eigenvalue monotonicity under standard Lean axioms.
- `PaperLib/Analysis/Spectral/NeumannSpectrum/PayneWeinberger.lean`: Payne–Weinberger theorem, spectral-gap and diameter corollaries, exact 1D open-interval Neumann spectrum $\mu_k((a, b)) = (k\pi / (b - a))^2$, and a non-convex counterexample under standard Lean axioms.
- `PaperLib/Analysis/Spectral/NeumannSpectrum/ConvexMonotonicity.lean`: Funano's convex domain monotonicity theorem (`megatheorem`), `@[megatheorem_corollary]` consequences, exact 1D convex domain anti-monotonicity, and a non-convex counterexample under standard Lean axioms.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2603_16135`) |
|:--- |:--- |
| Section 1, Neumann spectrum ordering (lines 125–128) | `IsBoundedDomain.neumannEigenvalue_zero`, `IsBoundedLipschitzDomain.monotone_neumannEigenvalue`, `IsBoundedLipschitzDomain.tendsto_neumannEigenvalue_atTop`, `IsBoundedConvexDomain.neumannEigenvalue_one_pos` |
| Theorem 1.1 (`\label{MTHM}`, lines 131–135; proof lines 210–227) | `neumannEigenvalue_distribution_lower`, `neumannEigenvalue_distribution_upper`, `neumannEigenvalue_distribution_bounds`, `exists_universal_const_neumannEigenvalue_distribution` |
| Proposition 2.1 (`\label{Hacher lem}`, lines 154–158) | `orthotope_axes_sandwich`, `orthotope_closure_axes_sandwich`, `exists_orthotope_scale_sandwich` |
| Theorem 2.2 (`\label{domain monotonicity}`, lines 162–167) | `neumannEigenvalue_domain_monotonicity`, `neumannEigenvalue_domain_monotonicity_div_le`, `exists_const_neumannEigenvalue_domain_monotonicity` |
| Theorem 2.3 (`\label{Diamthm}`, lines 170–171) | `payne_weinberger_inequality` |
| Theorem 2.4 (`\label{Kr ineq2}`, lines 175–179) | `kroeger_upper_bound`, `kroeger_upper_bound_of_convex`, `exists_const_kroeger_upper_bound` |
| Theorem 2.5 (`\label{Buserthm}`, lines 184–188) | `buser_partition_lower_bound`, `buser_convexPartition_lower_bound`, `buser_convexPartition_payne_weinberger` |
| Lemma 3.1 (`\label{Mlem1}`, lines 199–203; proof lines 228–276) | `orthotope_convexPartition_upper`, `exists_const_orthotope_convexPartition_upper` |
| Lemma 3.2 (`\label{Mlem2}`, lines 204–208; proof lines 278–308) | `orthotope_convexPartition_lower`, `exists_const_orthotope_convexPartition_lower` |
