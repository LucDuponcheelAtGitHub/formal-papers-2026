# Tolerance-Driven Close Evaluation of the Stokes Double Layer Potential on Axisymmetric Surfaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, error indicators, complex singularity analysis,
singularity-swap quadrature, adaptive polar quadrature, and target-classification workflow of
`arXiv:2609.11778v1`, proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Tolerance-driven close evaluation of the Stokes double layer potential on axisymmetric surfaces*
- **Author(s)**: David Krantz, Pritpal Matharu, Anna-Karin Tornberg
- **Copyright**: Copyright © 2026 David Krantz, Pritpal Matharu, Anna-Karin Tornberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.11778 (`arXiv:2609.11778v1`, `arXiv:2609.11778v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2609_11778` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms
and zero open-conjecture hypotheses.

The formalization covers all analytical definitions, PDE identities, integral representations,
asymptotic error indicators, complex root characterizations (Lemmas 1–3 of Appendix B and local
quadratic root formulas of Appendix A), singularity-swap quadrature rules, barycentric weight
interpolation identities, adaptive polar panel bisection guarantees, target-classification
optimality theorems, and discrete error metrics across Sections 2–5 and Appendices A–B of
`arXiv:2609.11778v1`. Floating-point numerical experiments, iterative GMRES solver convergence
histories, and empirical runtime tables in Sections 3.5 and 5 are computational benchmarks rather
than mathematical theorems; all benchmark surface geometries (spheres, Type 1 and Type 2 prolate
spheroids, and smooth capsules), analytical sphere double-layer values, meridian QBX weight-table
storage reduction, and shifted check-grid $L^2$/$L^\infty$ error metrics from those sections are
formalized.

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| §2.1, §5.3 | `Papers/arxiv_2609_11778/StressletKernel.lean` | 3D rigid-body velocity, Stokes stresslet velocity and pressure tensors, homogeneous Stokes PDE satisfaction off the diagonal, source divergence vanishing, and cubic stresslet numerator bound |
| §2.1 | `Papers/arxiv_2609_11778/CompletionFlow.lean` | Stokeslet and rotlet tensors, interior point-source completion flow and pressure, homogeneous Stokes PDE satisfaction on punctured domains, and decay at spatial infinity |
| §2.2, §3.3, §3.4 | `Papers/arxiv_2609_11778/AxisymmetricSurface.lean` | Axisymmetric surface and solid parametrizations, tangent vectors, unnormalized and unit outward normals, Jacobian area element, cylindrical target coordinates $(\rho, \alpha, \zeta)$, azimuthal rotation $B_\alpha$, and smooth stresslet factors $f_{ij}$ |
| §3.5, §5.1 | `Papers/arxiv_2609_11778/SurfaceGeometries.lean` | `IsSmoothAxisymmetricProfile`, `IsEquatorialSymmetric`, implicit surface and solid loci for spheres and spheroids, Type 1/2 prolate spheroids, and smooth capsule parametrization |
| §2.2, §4.1 | `Papers/arxiv_2609_11778/SurfaceDivergence.lean` | Parametric divergence theorem on axisymmetric solids in $\mathbb{R}^3$ and zero net flux of divergence-free vector fields across axisymmetric surfaces |
| §2.2, §3.3, §4.1 | `Papers/arxiv_2609_11778/DoubleLayerPotential.lean` | Parametric Stokes double layer potential, component-sum and unit-basis decompositions, azimuthal equivariance, exterior stresslet Gauss identity ($\mathcal{D}[C] = 0$), sphere center ($8\pi C$) and pole ($4\pi C$) identities, exterior density subtraction, and iterated close-evaluation integrals |
| §2.2, §2.3, §5.6 | `Papers/arxiv_2609_11778/DoubleLayerBIE.lean` | Multi-particle completed velocity representation, double-layer jump relations and two-sided QBX averaging, upsampled Gauss–Legendre/trapezoidal quadrature, $O(n_\theta N)$ meridian QBX weight-storage reduction, and shifted check-grid $L^2 \le L^\infty$ error bounds |
| §3.1 | `Papers/arxiv_2609_11778/LinePotentials.lean` | 1D line layer potentials, complexified squared-distance functions, simple-root curve geometry factors $G_{\gamma}(t_0, x)$, and Joukowsky/Bernstein ellipse radius characterization |
| §3.1 (Remark 1) | `Papers/arxiv_2609_11778/LineErrorIndicators.lean` | Periodic trapezoidal and Gauss–Legendre line quadrature rules, Bernstein ellipse spectral error bounds, root-pair error indicators, and dominant-pair exponential ratio decay |
| §3.4, Appendix B (Lemmas 1–3) | `Papers/arxiv_2609_11778/ComplexRoots.lean` | Complexified azimuthal and polar coordinate curves, equatorial root reflection, general axisymmetric azimuthal roots $\varphi_0^\pm(\vartheta)$ (Lemma 1), closed-form sphere polar roots (Lemma 2), and quartic spheroid polar root characterization (Lemma 3) |
| §3.2, §3.3, Appendix A | `Papers/arxiv_2609_11778/SurfaceIndicators.lean` | Scalar and stresslet directional error indicators, symmetric tensor-product quadrature error decomposition, $(\pi/2)^{1-p}$ polar indicator rescaling, density modifiers, output collapse, local quadratic polar roots, and Gauss–Laguerre half-line rescaling |
| §3.4, §3.5 (Algorithms 1–2) | `Papers/arxiv_2609_11778/TargetClassification.lean` | Meridional target reduction, real and complex stresslet rotational equivariance, floored base-10 logarithmic tabulation, bilinear cell interpolation, $|\zeta|$ reflection lookup, frame-rotated meridional density modifier, fast error indicator, and sorted target-classifier soundness, minimality, and monotonicity |
| §4.2, §4.3 (Remark 3) | `Papers/arxiv_2609_11778/AzimuthalTSSQ.lean` | General singularity swap quadrature (SSQ), standard Fourier azimuthal SSQ, stabilized modified-Fourier azimuthal quadrature (TSSQ) with exact $F(\alpha) = a_0$ constant mode and odd sine integral vanishing, and scaled Fourier basis integrals $\mu_k^p(\chi)$ |
| §4.3, §4.4 | `Papers/arxiv_2609_11778/AdaptivePolarGL.lean` | Adjoint SSQ weights, Trefethen's second barycentric Lagrange interpolation formula on general and Chebyshev nodes, affine panel Gauss–Legendre quadrature, minimum refinement depth $d_{\min}$, recursive adaptive polar panel bisection, length/integral conservation, and global tolerance bound |
| §3.3, §3.5, §4.1–§4.4, §5.1 | `Papers/arxiv_2609_11778/CloseEvaluationWorkflow.lean` | Cross-module potential and quadrature bridges, stabilized surface S3Q evaluator and density-subtracted panel error decomposition, tolerance-driven hybrid evaluation workflow, and joint intended-domain verification on Type 1 prolate spheroids and the smooth capsule |
