# Almost Positive Sectional Curvature with Bounded Geometry on $S^2 \times S^2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuhang Liu, *Almost Positive Sectional Curvature with Bounded Geometry on
$S^2\times S^2$* (`arXiv:2608.20888v1`, August 21, 2026).

## Source & Attribution

- **Title**: *Almost Positive Sectional Curvature with Bounded Geometry on $S^2\times S^2$*
- **Author(s)**: Yuhang Liu
- **Copyright**: Copyright © 2026 Yuhang Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.20888 (`arXiv:2608.20888v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all definitions, lemmas, propositions, and Theorem 1.1 (`thm:main`,
formalized as `Papers.arxiv_2608_20888.thm_main`) across Sections 1–6 of the paper under
standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). Section 7 of the paper is
purely expository commentary on the absence of $C^2$ precompactness in a fixed gauge and contains
no numbered claims.

All results are proved on canonical `Mathlib`, `TauCeti`, and `PaperLib` Riemannian geometry
carriers (`M := S2 × S2` with `g0 := hRound.prodTangentSpace hRound`, `TauCeti.WithMetric`,
`TauCeti.riemannianVolume`, `TauCeti.Manifold.injectivityRadius`, and
`Bundle.ContMDiffRiemannianMetric.sectionalCurvature`).

## Formalization Notes

None.

## Module Map

### Supporting `PaperLib` Modules

- `PaperLib.Geometry.Riemannian.NormalHessianExpansion`
  ([NormalHessianExpansion.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/NormalHessianExpansion.lean)):
  normal-coordinate Hessian expansions $\mathrm{Hess}_g(r^2/2) = g + O(r^2)$ and
  $\mathrm{Hess}_g r = r^{-1}(g - dr^2) + O(r)$.
- `PaperLib.Geometry.Riemannian.KlingenbergInjectivity`
  ([KlingenbergInjectivity.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/KlingenbergInjectivity.lean)):
  Rauch conjugate-radius lower bound under upper sectional curvature control, isometry invariance of
  cut time and injectivity radius, and Klingenberg's geodesic-loop criterion.

### Paper Modules (`Papers/arxiv-2608.20888/`)

- [Papers/arxiv-2608.20888.lean](Papers/arxiv_2608_20888/): umbrella export module for the paper.
- [Basic.lean](Papers/arxiv_2608_20888/Basic.lean): ambient manifold $M = S^2 \times S^2$, product round metric $g_0$,
  intrinsic `TauCeti.WithMetric` volume/diameter/injectivity wrappers, product curvature formula and
  bounds (Section 2), conformal sectional curvature identity, and product gradient/Hessian splitting.
- [AlmostConcave.lean](Papers/arxiv_2608_20888/AlmostConcave.lean): height function $z$ on $S^2$, mollified $|\cdot|$
  profile $\psi_\delta$ (Lemma 3.1), equatorial slabs $\Sigma_\delta$ and volume ratio, separated
  conformal factor $u_{a,\delta}$, and base conformal metric $\bar{g}_{a,\delta}$ (Proposition 3.2).
- [NeedleProfile.lean](Papers/arxiv_2608_20888/NeedleProfile.lean): smooth 1D radial profile $F_{\sigma,R}$ with strongly
  negative inner quadratic core and $O(\sigma)$ positive outer bump (Section 4).
- [Needle.lean](Papers/arxiv_2608_20888/Needle.lean): radial lifting on geodesic normal balls and proof of the local needle
  construction (Lemma 4.1) on closed Riemannian manifolds.
- [InjectivityBound.lean](Papers/arxiv_2608_20888/InjectivityBound.lean): bilipschitz distance, diameter, and volume
  comparisons, conformal Levi-Civita connection formula, and uniform injectivity-radius lower bound
  from first-order control (Lemma 6.1).
- [RadialCompression.lean](Papers/arxiv_2608_20888/RadialCompression.lean): diffeomorphism pullback invariance of sectional
  curvature, volume, diameter, and injectivity radius, fixed smooth open $4$-ball $U \subset M$,
  and radial compression diffeomorphisms $F_\tau$ (Section 6).
- [Construction.lean](Papers/arxiv_2608_20888/Construction.lean): parameter choices $\tau, \delta, a, \sigma, R_\tau$,
  pre-pullback metric $\widehat{g}_\tau = e^{2(u_{a,\delta} + w)} g_0$ and exceptional set
  $\widehat{S}_\tau$ (Section 5, Proposition 5.1), and uniform pre-pullback geometry bounds.
- [MainTheorem.lean](Papers/arxiv_2608_20888/MainTheorem.lean): final pullback metric $g_\varepsilon = F_\tau^* \widehat{g}_\tau$,
  exceptional set $S_\varepsilon = F_\tau^{-1}(\widehat{S}_\tau)$, and proof of Theorem 1.1
  (`Papers.arxiv_2608_20888.thm_main`).
