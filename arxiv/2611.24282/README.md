# Formalization of arXiv:2611.24282v1 — *A complete classification of isometries of quasihyperbolic domains*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *A complete classification of isometries of quasihyperbolic domains*
- **Author / Creator**: Abhishek Pandey
- **Source**: [arXiv:2611.24282v1](https://arxiv.org/abs/2611.24282) (`https://arxiv.org/abs/2611.24282`, submitted 2026-11-18)
- **Copyright**: Copyright © 2026 Abhishek Pandey (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: This formalization is provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
- **Modification / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2611_24282/`, `Papers/arxiv_2611_24282.lean`, and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No author endorsement of this formalization or adaptation is implied.

## Scope

- **Root module**: `Papers/arxiv_2611_24282.lean` (`Papers.arxiv_2611_24282`)
- **Axioms and external pillar**:
  - Richard's inversion-cone theorem and its converse and cone-inradius lemmas (`richard_inversion_cone`, `isQuasihyperbolicIsometry_inversion_cone`, `inradius_eq_top_of_cone`), the converse direction of the higher-dimensional classification, the differential and vector identities (`lem:density`, `lem:nearest-segment`, `lem:identity`), all spiral-sector constructions and converse quasihyperbolic isometry proofs (`isQuasihyperbolicIsometry_of_planar_classification_cases`), the explicit spiral-sector counterexample (`ex:spiral`), and the equivalence between uniform and pointwise convergence of normalized boundary distances (`planar_tendstoUniformlyOn_iff_tendsto_pointwise`) are verified in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`.
  - The forward planar classification (`planar_quasihyperbolicIsometry_classification`), the forward higher-dimensional ($n \ge 3$) classification and finite-inradius rigidity theorems (`higher_dim_quasihyperbolicIsometry_classification`, `higher_dim_similarity_of_inradius_lt_top`, `similarity_of_inradius_lt_top_all_dim`), the planar rigidity corollaries (`cor:inradius`, `cor:connectivity`, `cor:c1`, `cor:similar-domains`, `cor:self-rigidity`), the basepoint-preserving similarity lemma (`lem:pointed-similarity`), and the metric pGH direction of `thm:planar-pgh` additionally use the external pillar `Metric.martinOsgood_conformal_of_quasihyperbolicIsometry` (formalizing the Martin–Osgood 1986 conformality theorem for surjective quasihyperbolic isometries between proper domains of dimension $\ge 2$).

## Overview

This formalization covers all definitions, theorems, lemmas, corollaries, remarks, and explicit examples in `arXiv:2611.24282v1`, resolving the quasihyperbolic isometry problem between proper domains $\Omega, \Omega' \subsetneq \mathbb{R}^n$ in every dimension $n \ge 2$:

1. **Geometric domains, spiral sectors, and converse isometries (`Domains.lean`)**: Formalizes planar conjugation reflection $D^*$, spiral strips $U_{\sigma,\theta,\alpha}$ and spiral sectors $D_{\sigma,\theta,\alpha} = \exp(U_{\sigma,\theta,\alpha})$, slit-plane boundaries, holomorphic logarithms $L_{\sigma,\theta,\alpha}$, complex-power maps $F(z) = \exp(\lambda_\sigma L_{\sigma,\theta,\alpha}(z))$, Euclidean similarities, Möbius/anti-Möbius restrictions, similarity and Möbius rigidity (`def:similarity-rigidity`), and all converse quasihyperbolic isometry proofs (`ex:main-example`).
2. **Differential and vector identities (`DifferentialIdentity.lean`)**: Establishes the boundary-distance scaling equivalence $\delta_{\Omega'}(f(z)) = |f'(z)| \delta_\Omega(z)$ (`lem:density`), nearest-boundary segment uniqueness and differentiability (`lem:nearest-segment`), and the gradient/vector identities $\langle \nabla \delta_\Omega, \nabla \log |f'| \rangle = -\frac{1}{2} \delta_\Omega \|\nabla \log |f'|\|^2$ and $\langle \nabla \delta_\Omega, -2 f'/f'' \rangle = \delta_\Omega$ (`lem:identity`).
3. **Planar classification (`Classification.lean`)**: Proves the global affine pre-Schwarzian reciprocal vector formula (`lem:affine-vector`), spiral flow invariance (`lem:flow`), classification of flow-invariant proper domains as $\mathbb{C} \setminus \{p\}$ or shifted spiral sectors $p + D_{\sigma,\theta,\alpha}$ (`lem:spiral-domains`), non-vanishing Schwarzian derivatives for $\sigma \neq 0$ (`rem:non-Mobius-remark`), and the forward/converse planar classification theorem (`thm:main`).
4. **Higher-dimensional classification ($n \ge 3$) (`HigherDim.lean`)**: Directly formalizes Richard's inversion-cone theorem on finite-dimensional real inner product spaces (`richard_inversion_cone`), proves the converse inversion-cone quasihyperbolic isometry property, establishes the classification of surjective quasihyperbolic isometries for $n \ge 3$ (`Thm:higher-dimension-classification`), and deduces finite-inradius similarity rigidity (`cor:inradius-all-dimensions`).
5. **Rigidity consequences and explicit spiral example (`Consequences.lean`, `Examples.lean`)**: Proves that quasihyperbolically isometric proper planar domains are Euclidean similar (`cor:similar-domains`), establishes similarity rigidity for finite-inradius/bounded domains (`cor:inradius`, `cor:inradius-all-dimensions`), multiply connected domains other than $\mathbb{C} \setminus \{p\}$ (`cor:connectivity`), and $C^1$ planar domains other than half-planes (`cor:c1`), proves self-rigidity equivalences (`cor:self-rigidity`) and the exact exceptional domain families, and verifies the explicit involutive non-Möbius spiral-sector example (`ex:spiral`).
6. **Pointed Gromov--Hausdorff convergence (`PointedGH.lean`)**: Proves the basepoint-preserving similarity lemma (`lem:pointed-similarity`), pointed orthogonal equivalence (`eq:pointed-orthogonal-equivalence`), and the three-way characterization of pointed Gromov--Hausdorff convergence of proper planar quasihyperbolic domains via normalizing similarities and uniform or pointwise boundary-distance convergence (`thm:planar-pgh`).

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2611.24282v1`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Spiral domains, maps, rigidity (`ex:main-example`, `def:similarity-rigidity`) | `Domains.lean` | `domainConj`, `spiralStrip`, `spiralDomain`, `spiralLog`, `spiralParam`, `spiralPower`, `IsEuclideanSimilarity`, `IsMobiusMapOn`, `IsQuasihyperbolicIsometry`, `HasSimilarityRigidity`, `HasMobiusRigidity`, `IsSelfSimilarRigid`, `IsSelfMobiusRigid` |
| Converse spiral/reciprocal/similarity isometries (`ex:main-example`) | `Domains.lean` | `isQuasihyperbolicIsometry_of_similarity`, `isQuasihyperbolicIsometry_inv_compl_singleton`, `isQuasihyperbolicIsometry_spiralPower`, `isQuasihyperbolicIsometry_reciprocal_sector` |
| Main planar classification (`thm:main`, `rem:non-Mobius-remark`) | `Classification.lean` | `IsPlanarSimilarityCase`, `IsPlanarReciprocalCase`, `IsPlanarSpiralSectorCase`, `planar_quasihyperbolicIsometry_classification`, `isQuasihyperbolicIsometry_of_planar_classification_cases`, `schwarzian_spiralPower`, `not_isMobiusMapOn_spiralPower` |
| Higher-dimensional classification (`Thm:higher-dimension-classification`, `sec:higher`) | `HigherDim.lean` | `richard_inversion_cone`, `isQuasihyperbolicIsometry_inversion_cone`, `higher_dim_quasihyperbolicIsometry_classification` |
| Finite-inradius & bounded rigidity (`cor:inradius`, `cor:inradius-all-dimensions`) | `HigherDim.lean`, `Consequences.lean` | `higher_dim_similarity_of_inradius_lt_top`, `similarity_of_inradius_lt_top`, `similarity_of_isBounded`, `similarity_of_inradius_lt_top_all_dim` |
| Connectivity & $C^1$ rigidity (`cor:connectivity`, `cor:c1`) | `Consequences.lean` | `isSimplyConnected_spiralDomain`, `similarity_of_not_isSimplyConnected_ne_compl_singleton`, `IsC1PlanarDomain`, `IsHalfPlane`, `similarity_of_isC1PlanarDomain_not_halfPlane` |
| Domain similarity & self-rigidity (`cor:similar-domains`, `cor:self-rigidity`) | `Consequences.lean` | `exists_similarity_image_eq_of_isQuasihyperbolicIsometry`, `hasSimilarityRigidity_iff_isSelfSimilarRigid`, `hasMobiusRigidity_iff_isSelfMobiusRigid`, `exceptionalSimilarityDomains`, `exceptionalMobiusDomains` |
| Planar pGH characterization (`thm:planar-pgh`, `lem:pointed-similarity`) | `PointedGH.lean` | `exists_similarity_map_basepoint`, `exists_linearIsometryEquiv_image_eq_of_pointed_quasihyperbolic_isometry`, `normalizingSimilarity`, `planar_tendstoPointedGH_iff_tendstoUniformlyOn`, `planar_tendstoUniformlyOn_iff_tendsto_pointwise`, `planar_tendstoPointedGH_iff_tendsto_pointwise` |
| Differential & vector identities (`lem:density`, `lem:nearest-segment`, `lem:identity`) | `DifferentialIdentity.lean` | `boundaryDist_eq_norm_deriv_mul_iff_isQuasihyperbolicIsometry`, `unique_nearest_boundary_on_segment`, `boundaryDist_and_gradient_on_segment`, `differential_identity`, `vector_identity` |
| Affine vector, flow invariance, spiral domains (`lem:affine-vector`, `lem:flow`, `lem:spiral-domains`) | `Classification.lean` | `affine_vector_of_preSchwarzian_ne_zero`, `spiralFlow`, `frontier_and_spiralFlow_invariance`, `eq_compl_singleton_or_spiralDomain_of_spiralFlow_invariant` |
| Explicit spiral-sector example (`ex:spiral`) | `Examples.lean` | `spiralExDomain`, `spiralExMap`, `spiralExSelfMap`, `isQuasihyperbolicIsometry_spiralExMap`, `schwarzian_spiralExMap`, `isQuasihyperbolicIsometry_spiralExSelfMap`, `spiralExSelfMap_involutive`, `not_isMobiusMapOn_spiralExSelfMap`, `inradius_spiralExDomain` |

## Module Structure

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2611_24282/Domains.lean` | Reflection, spiral strips/sectors, complex-power maps, similarity/Möbius/rigidity predicates, converse isometries |
| `Papers/arxiv_2611_24282/DifferentialIdentity.lean` | Boundary-distance scaling equivalence, nearest-boundary segment regularity, and differential/vector identities |
| `Papers/arxiv_2611_24282/HigherDim.lean` | Richard's inversion-cone theorem, higher-dimensional ($n \ge 3$) classification, and finite-inradius rigidity |
| `Papers/arxiv_2611_24282/Classification.lean` | Affine pre-Schwarzian vector, spiral flow invariance, domain classification, and planar classification |
| `Papers/arxiv_2611_24282/Consequences.lean` | Similarity, finite-inradius, connectivity, $C^1$, and self-rigidity corollaries, plus exceptional domain families |
| `Papers/arxiv_2611_24282/Examples.lean` | Explicit non-Möbius spiral-sector isometry and involutive anticonformal self-isometry example |
| `Papers/arxiv_2611_24282/PointedGH.lean` | Basepoint-preserving similarities, pointed orthogonal equivalence, and planar pointed Gromov--Hausdorff characterization |
| `Papers/arxiv_2611_24282.lean` | Root module re-exporting all seven paper modules |

## Building

```bash
lake build
```
