# Interior Gradient Estimates for Mean Curvature Equations on Riemannian Manifolds

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Interior gradient estimates for mean curvature equations on Riemannian
manifolds* by Weiyang Li and Fanheng Xu (`arXiv:2610.24745` / `arXiv:2610.24745v2`), formalized
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
custom axioms and zero `sorry`s.

## Source & Attribution

- **Title**: *Interior gradient estimates for mean curvature equations on Riemannian manifolds*
- **Author(s)**: Weiyang Li, Fanheng Xu
- **Copyright**: Copyright © 2026 Weiyang Li, Fanheng Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.24745 (`arXiv:2610.24745v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Overview & Scope

Let $(M, g)$ be a complete boundaryless smooth Riemannian manifold of dimension $n \ge 2$. The paper
studies the prescribed mean curvature equation

$$\operatorname{div}_M \left( \frac{\nabla u}{\sqrt{1 + |\nabla u|_g^2}} \right) = f(x, \nabla u)$$

on geodesic balls $B_R(p) \subset M$ under a Ricci lower bound $\operatorname{Ric}_g \ge -(n-1)\kappa^2 g$,
distance Hessian comparison (with Calabi smooth upper supports across $\operatorname{Cut}(p)$) of parameter
$\mu \ge 0$, and horizontal growth control $\langle \nabla^h f(x, \xi), \xi \rangle_g \ge -\sigma_h |\xi|_g |f(x, \xi)|$
on $TB_R(p) \setminus 0_M$.

Every formalizable result in `mean_curvature_equation.tex`
(`arXiv:2610.24745`, submitted 2026-10-22; initial version `arXiv:2610.24745v2`) is formalized under
standard Lean axioms:

- **Classical and weak solutions**: All main estimates (Theorem 1.4 parts (i)–(v), Corollary 1.5
  parts (i)–(v), and Corollary 1.6 parts (i)–(v)) are proved both for classical solutions
  $u \in C^1(B_R(p)) \cap C^3(B_R(p) \cap \{|\nabla u|_g > 0\})$ and for weak solutions
  (`IsWeakMeanCurvatureSol`) with $u \in C^1 \cap C^3(\{|\nabla u|_g > 0\})$, deriving the
  pointwise nondivergence PDE on $\{|\nabla u|_g > 0\}$ directly from the variational formulation.
- **Unconditional extended-real and bounded real bounds**: For oscillation-dependent regimes
  (iii)–(v), both bounded-oscillation real-valued bounds (`ℝ`) and unconditional extended-nonnegative
  bounds (`ℝ≥0∞`, via `eoscillationOn`, `‖·‖ₑ`, and `EReal.exp`) are proved.
- **Generalization in Corollary 1.6**: Since the sectional-curvature comparison and scale
  asymptotics $\Lambda(R/2, \rho, 0, 0) \to 0$ as $R \to \infty$ hold on every complete manifold,
  the Liouville theorems in `LiouvilleRigidity.lean` hold for all complete connected Riemannian
  manifolds without requiring noncompactness.
- **Literature citations in Remarks 1.10(1)–(2)**: Remark 1.10(1) (`O(·)` global gradient bounds for
  regimes (iii)–(v)) and Remark 1.10(3) ($f(x_0, 0_{x_0}) \neq 0$ nonexistence obstructions in regimes
  (i) and (iv), together with automatic $f(x_0, 0_{x_0}) = 0$ under $f \in C^0(TM)$ in regimes (ii)
  and (iii)) are formalized. Historical and comparison results from external papers cited in
  Remarks 1.10(1)–(2) (Moser, Bernstein, Almgren–De Giorgi–Fleming–Simons, Bombieri–De Giorgi–Giusti,
  Colombo et al., Ding) are background remarks and are not separately formalized.
- **Warped-product pole manifold (Remark 1.9)**: `WarpedPoleMetric.lean`,
  `WarpedPoleManifold.lean`, and `WarpedPoleCurvature.lean` construct the global smooth complete
  boundaryless warped manifold $(\mathbb{R}^{n+1}, \mathrm{d}r^2 + \psi(r)^2 g_{S^n})$ with
  $\psi(r) = r / (1 + r^2)$, prove empty pole cut locus, `DistanceHessianComparison` with $\mu = 0$,
  optimal radial, tangential, and global sectional curvature bounds
  ($K_{\mathrm{rad}} \ge -1/8$ sharp at $r = \sqrt{7}$ for $n \ge 1$; $K_{\mathrm{tan}} > 0$ for
  $n \ge 2$; $\operatorname{Sec}_g \ge -1/8$ on all tangent two-planes including the pole,
  giving `DistanceHessianComparison` with $\mu = 1 / (2\sqrt{2})$), the global Ricci bound
  $\operatorname{Ric}_g \ge -n (1 / (2\sqrt{2}))^2 g$, and both Corollary 1.5(i)
  ($\mu = \kappa = 1 / (2\sqrt{2})$) and strictly sharper Theorem 1.4(i) ($\mu = 0$,
  $\kappa = 1 / (2\sqrt{2})$) admissibility at the pole.
- **Intended-domain non-vacuity**: Concrete non-constant Euclidean witnesses on
  `EuclideanSpace ℝ (Fin 2)` (the affine minimal graph, cylindrical cap graphs, and a local ODE
  solution for `f(x, ξ) = log(1 + ‖ξ‖²)`, plus the IMCF-type and constant-mean-curvature
  nonexistence witnesses) jointly inhabit the hypotheses of Theorem 1.4 parts (i)–(v), Remark
  1.10(1), and Remark 1.10(3).

## Module Correspondence

All paper declarations live inside `namespace Papers.arxiv_2610_24745`, imported together by
[`Papers.arxiv_2610_24745`](Papers/arxiv_2610_24745/).

### Paper Modules (`Papers/arxiv_2610_24745/`)

| Module | Source correspondence (`mean_curvature_equation.tex`) | Key formalized items |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2610_24745/Defs.lean) | §1, Defs. 1.1, 1.3, §2.1–§2.3, Lemmas 2.1–2.2 | `comparisonCot`, `DistanceHessianComparison`, `gradNormSq`, `areaFactor`, `meanCurvatureFlux`, `principalForm`, `principalOp`, `IsWeakMeanCurvatureSol`, `oscillationOn`, `geomAnalyticScale` |
| [`WeightedBochner.lean`](Papers/arxiv_2610_24745/WeightedBochner.lean) | §2.4, Lemma 2.3 | `principalOp_gradNormSq_eq_at`, `hessianSqNorm_ge_of_principalOp`, `principalOp_gradNormSq_ge_at`, `two_inner_mgradient_rhs_eq`, `principalOp_gradNormSq_ge_of_meanCurvature` |
| [`StructuralRemarks.lean`](Papers/arxiv_2610_24745/StructuralRemarks.lean) | Remarks 1.7–1.9 | `principalOp_dist_eq`, `horizBound_zero_of_inner_nonneg`, `euclideanMixedRHS`, `radialTangentRHS` regimes `(A1)`–`(A4)`, `max_inv_sq_inv_lt_xu2026`, `warpedPoleProfile` |
| [`StructuralCalculus.lean`](Papers/arxiv_2610_24745/StructuralCalculus.lean) | §1 Theorem 1.4 setup, Remark 1.10(3), §3.3, §3 | Weak-to-classical regularity, `apply_zeroSection_eq_zero_of_const_*`, `(A3)` sign constancy & horizontal vanishing, `oscShiftProfile` calculus |
| [`DistanceCutoff.lean`](Papers/arxiv_2610_24745/DistanceCutoff.lean) | Remark 1.2, §2.5, Lemma 2.4 | `distanceCutoff`, `supportedDistanceCutoff`, `principalOp_log_distanceCutoff_ge_*`, `exists_supportedDistanceCutoff_of_mem_cutLocus` |
| [`EuclideanWitnesses.lean`](Papers/arxiv_2610_24745/EuclideanWitnesses.lean) | Remark 1.2, §4 (`Sec ≥ -ρ²`), §1 witnesses | `ricci_lower_bound_of_sectionalCurvature_ge`, `distanceHessianComparison_of_sectionalCurvature_ge`, `euclideanMinimalGraph`, `euclideanCapGraph`, `exists_euclidean_regimeA3_solution` |
| [`MasterInequality.lean`](Papers/arxiv_2610_24745/MasterInequality.lean) | §3.1, Lemmas 3.1–3.2 | `activeGradComponent`, `bernsteinTest`, `exists_max_activeGradComponent`, `masterCoeffP`, `masterCoeffQ`, `masterTerm1`–`masterTerm10`, `master_inequality` |
| [`MainTheoremPoly.lean`](Papers/arxiv_2610_24745/MainTheoremPoly.lean) | Theorem 1.4 parts (i)–(iii), §3.1–§3.3 | `norm_mgradient_le_part_i`, `gradNormSq_le_part_ii`, `norm_mgradient_le_part_iii`, `enorm_mgradient_le_part_iii`, and `_of_weak` variants |
| [`MainTheoremExp.lean`](Papers/arxiv_2610_24745/MainTheoremExp.lean) | Theorem 1.4 parts (iv)–(v), §3.4–§3.5 | `gradNormSq_le_part_iv`, `egradNormSq_le_part_iv`, `gradNormSq_le_part_v_minimal`, `egradNormSq_le_part_v_minimal`, `gradNormSq_le_part_v`, and `_of_weak` variants |
| [`SectionalCorollaries.lean`](Papers/arxiv_2610_24745/SectionalCorollaries.lean) | Corollary 1.5, Remark 1.8, §4 | `geomAnalyticScale_sectionalCurvature_eq`, `geomAnalyticScale_half_ball_le_*`, `*_of_sectionalCurvature_ge`, `*_euclideanSpace[_of_weak]` |
| [`LiouvilleRigidity.lean`](Papers/arxiv_2610_24745/LiouvilleRigidity.lean) | Corollary 1.6, §4 | `isConst_of_entire_part_{i,ii,iii,iv,v_minimal,v}` and `_of_weak` variants |
| [`GlobalBoundsAndWitnesses.lean`](Papers/arxiv_2610_24745/GlobalBoundsAndWitnesses.lean) | Remark 1.10(1), (3), §1 joint witnesses | `norm_mgradient_bounded_of_part_*_isBigO`, `not_exists_*_of_zeroSection_ne_zero_of_part_{i,iv}`, `zeroSection_eq_zero_of_continuous_of_part_{ii,iii}`, `euclidean_regimeA{1,2,3,4}_mainTheorem_witness`, `euclidean_minimalGraph_part_v_and_isBigO_witness`, `euclidean_{imcf,cmc}_nonexistence_witness` |
| [`WarpedPoleMetric.lean`](Papers/arxiv_2610_24745/WarpedPoleMetric.lean) | Remark 1.9 | `warpedPolePhi`, `warpedPoleMetric`, `WarpedPoleManifold`, `poleOrigin`, `dist_poleOrigin_eq_norm`, `isGeodesicCurveOnFrom_warpedPoleRay_Ici`, `cutLocus_warpedPole_eq_empty` |
| [`WarpedPoleManifold.lean`](Papers/arxiv_2610_24745/WarpedPoleManifold.lean) | Remark 1.9 | `isLocalRiemannianIsometry_warpedPolePolarMap`, `with_warpedPolePolarMap`, `mgradient_dist_poleOrigin_eq`, `hessian_dist_poleOrigin_eq`, `distanceHessianComparison_warpedPole_zero` |
| [`WarpedPoleCurvature.lean`](Papers/arxiv_2610_24745/WarpedPoleCurvature.lean) | Remark 1.9 | `sectionalCurvature_warpedPole_{radial,tangential,ge}`, `distanceHessianComparison_warpedPole_sectional`, `ricciTensor_warpedPole_ge`, `norm_mgradient_le_part_i_warpedPole`, `norm_mgradient_le_part_i_warpedPole_sectional` |

### Reusable Riemannian Infrastructure (`PaperLib/Geometry/Riemannian/`)

- `PaperLib.Geometry.Riemannian.TangentConnection`: slit tangent bundle `TM \ 0_M`, Levi-Civita
  horizontal and vertical lifts, Sasaki horizontal/vertical gradients $\nabla^h f, \nabla^v f$,
  and chain rule along vector fields and gradient fields.
- `PaperLib.Geometry.Riemannian.CutDomain`: openness and normal-domain structure of the
  tangent cut domain $\mathcal{D}_p$, closedness of $\operatorname{Cut}(p)$, smoothness and eikonal
  equations for $d_g(p, \cdot)$ outside $\{p\} \cup \operatorname{Cut}(p)$, and Hessian of $d_g(p, \cdot)^2$
  at $p$.
- `PaperLib.Geometry.Riemannian.CutLocusHessian`: lower-curvature Hessian comparison under
  $\operatorname{Sec}_g \ge k$, Calabi cut-locus avoidance along minimizing geodesics, smooth
  upper-support distance functions at $\operatorname{Cut}(p)$, and pointwise sectional-to-Ricci lower bounds.
