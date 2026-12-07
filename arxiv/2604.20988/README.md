# Verification of MPEC Hypotheses (`arXiv:2604.20988`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Optimization Workshop Notes for Mathematical Programming with Equilibrium Constraints (MPECs): Verification of MPEC Hypotheses*
- **Author(s)**: Jiguang Yu
- **Copyright**: Copyright © 2026 Jiguang Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20988 (`arXiv:2604.20988v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, structural hypotheses, numbered theorems and propositions, optimality and reduction results, and Section 4 workshop exercises of `arXiv:2604.20988` (`ch4.tex`), including complete proofs of all five headline Chapter 4 results (sourced from Luo–Pang–Ralph 1996):

1. **Theorem 1.10 (Existence of a $PC^1$ implicit solution map)** (`exists_pc1_implicitSolutionMap_of_mfcq_crcq_scoc`, `hasBasicImplicitFunctionProp_of_mfcq_crcq_scoc`): existence and local uniqueness of a piecewise $C^1$ implicit solution map $y : U \to V$ for $\mathrm{VI}(F(x, \cdot), C(x))$ with $C(x) = \{y : g(x, y) \le 0\}$ under MFCQ, CRCQ, and SCOC, implying the basic implicit function property (`BIF`).
2. **Theorem 1.11 (Directional derivative formula)** (`dirDeriv_isLinearizedAVISol_of_mfcq_crcq_scoc`): characterization of $y'(\bar x; dx)$ as a solution of the linearized affine variational inequality over the directional critical cone $\mathcal{K}(\bar x, \lambda; dx)$ for every critical multiplier $\lambda \in \mathcal{M}^c(\bar x; dx)$, with uniqueness when $\lambda$ is an extreme point of $\mathcal{M}(\bar x)$.
3. **Theorem 1.14 (Characterization of Fréchet differentiability)** (`differentiableAt_implicitSolutionMap_tfae_of_mfcq_crcq_scoc`): three-way equivalence between Fréchet differentiability of $y$ at $\bar x$, inclusion $y'(\bar x; dx) \in \mathscr{L}(\bar x, dx)$ for all $dx \in \mathbb{R}^n$, and reduction of the linearized AVI to a uniquely solvable linear orthogonality system on $\mathscr{L}(\bar x, dx)$.
4. **Proposition 2.1 (Geometric exactness in the AVI case)** (`posTangentConeAt_aviMpecFeasibleSet_eq_linearizedCone`): exact equality $\mathcal{T}(\bar z; \mathcal{F}) = \mathcal{L}(\bar z; \mathcal{F})$ of the Bouligand tangent cone and MPEC linearized cone for polyhedral affine variational inequality constrained MPECs.
5. **Proposition 2.2 (Sufficiency under pseudoconvexity)** (`isLocalMinOn_of_stationary_of_pseudoconvexOn_aviMpec`): local minimality of every stationary point of a polyhedral AVI-constrained MPEC when the objective $f$ is pseudoconvex on $\mathcal{F}$.

Supporting modules establish the full underlying analytical and geometric machinery from scratch on `Mathlib`, `TauCeti`, and `PaperLib` carriers: Fourier–Motzkin polyhedral projection, $PC^1$ calculus and Hadamard global homeomorphism theorems via Brouwer degree, Robinson's coherently oriented polyhedral normal-map homeomorphism theorem, Scholtes' $PC^1$ implicit function theorem, and parametric Euclidean projection regularity under MFCQ and CRCQ. Concrete non-vacuity witnesses are proved for `IsPseudoconvexOn`, `HasBasicImplicitFunctionProp`, Propositions 2.1–2.2, and Theorems 1.10, 1.11, and 1.14 (in both Fréchet-differentiable and active-switching kink regimes).

## Formalization Notes

None.

## Module Structure

- `Papers/arxiv_2604_20988.lean`: Public root module re-exporting all 14 formalization modules.
- `Papers/arxiv_2604_20988/Basic.lean`: MPEC feasible sets (`mpecFeasibleSet`), lower-level KKT multiplier sets (`lowerMultiplierSet`), Robinson's normal map (`normalMap`, `isVariationalInequalitySol_iff_normalMap_eq_zero`), directional, Bouligand (`B`-), and `PC¹` differentiability (`HasDirDerivAt`, `IsBDifferentiableAt`, `IsPC1On`, `IsPC1At`), structural regularity predicates (`IsBasicImplicitFunctionAt`, `HasBasicImplicitFunctionProp`, `HasLowerMFCQ`, `HasLowerCRCQ`, `HasSCOC`, `criticalCone`, `criticalMultiplierSet`, `IsLinearizedAVISol`, `equalityConsistentSubspace`), and polyhedral AVI-MPEC carriers (`IsPolyhedralSet`, `aviMpecFeasibleSet`, `aviMpecLinearizedCone`).
- `Papers/arxiv_2604_20988/OptimalityAndReduction.lean`: Pseudoconvexity (`IsPseudoconvexOn`, `IsPseudoconvexOn.of_convexOn_univ`, `exists_strictlyPseudoconvex_not_convexOn`), local single-valued reduction equivalences, BIF tangent-cone representation and stationarity equivalences (`posTangentConeAt_mpecFeasibleSet_of_bif`, `exists_posTangentConeAt_mpecFeasibleSet_of_hasBasicImplicitFunctionProp`, `mpec_stationary_iff_reduced_stationary_of_bif`, `mpec_grad_stationary_iff_reduced_stationary_of_bif`, `exists_witness_hasBasicImplicitFunctionProp`), directional chain rule, polyhedral AVI KKT sufficiency, finite-union Bouligand tangent cones, and local exact penalization.
- `Papers/arxiv_2604_20988/PolyhedralAVI.lean`: Fourier–Motzkin projection of polyhedral sets, KKT characterization for polyhedral AVIs and critical cones, piecewise-polyhedral decomposition of AVI-MPEC feasible sets, Proposition 2.1 (`posTangentConeAt_aviMpecFeasibleSet_eq_linearizedCone`), Proposition 2.2 (`isLocalMinOn_of_stationary_of_pseudoconvexOn_aviMpec`), and concrete witness (`exists_witness_polyhedral_aviMpec_props`).
- `Papers/arxiv_2604_20988/PiecewiseSmooth.lean`: `PC¹` Lipschitz continuity and `B`-differentiability, little-o expansions, Fréchet differentiability via linear `dirDeriv`, Brouwer degree sums over finite regular zeros, and Hadamard global homeomorphism theorems.
- `Papers/arxiv_2604_20988/PolyhedralProjection.lean`: Piecewise-affine structure of Euclidean projection onto polyhedral sets and cones and homogeneity/continuity of `linearNormalMap`.
- `Papers/arxiv_2604_20988/PlanarNormalMap.lean`: Local critical-cone reduction and coherently oriented normal-map homeomorphisms in 1D and on 2D pointed wedges.
- `Papers/arxiv_2604_20988/NormalMapHomeo.lean`: Robinson's coherently oriented global homeomorphism theorems (`normalMap_polyhedralCone_bijective_of_coherent`, `normalMap_polyhedral_bijective_of_coherent`).
- `Papers/arxiv_2604_20988/PC1ImplicitFunction.lean`: Scholtes' `PC¹` implicit function theorem (`exists_pc1_implicitFunction_of_coherentOrientation`).
- `Papers/arxiv_2604_20988/ParametricProjection.lean`: KKT equivalence under MFCQ, continuity and `PC¹` local selection representation of parametric Euclidean projection onto nonlinear convex constraint sets, and KKT orientation determinant positivity.
- `Papers/arxiv_2604_20988/NormalMapOrientation.lean`: `PC¹` structure and coherent orientation of the parametric normal map under MFCQ, CRCQ, and SCOC, CRCQ Hessian invariance, and conjugation of its partial directional derivative to a polyhedral-cone normal map.
- `Papers/arxiv_2604_20988/ImplicitProgram.lean`: Theorem 1.10 (`exists_pc1_implicitSolutionMap_of_mfcq_crcq_scoc`) and its BIF corollary (`hasBasicImplicitFunctionProp_of_mfcq_crcq_scoc`).
- `Papers/arxiv_2604_20988/ImplicitProgramSensitivity.lean`: Theorem 1.11 (`dirDeriv_isLinearizedAVISol_of_mfcq_crcq_scoc`).
- `Papers/arxiv_2604_20988/ImplicitProgramDiff.lean`: Theorem 1.14 (`differentiableAt_implicitSolutionMap_tfae_of_mfcq_crcq_scoc`) and concrete non-vacuity witnesses (`exists_witness_mfcq_crcq_scoc_implicitProgram`).
- `Papers/arxiv_2604_20988/Examples.lean`: Section 4 workshop exercises and concrete complementarity/AVI/sensitivity examples.
