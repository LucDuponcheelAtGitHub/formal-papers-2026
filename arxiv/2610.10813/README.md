# Strong Legendre regularity and short-time analysis of abnormal curves

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of **arXiv:2610.10813** (*Strong Legendre regularity and short-time analysis of abnormal curves*, submitted 2026-10-07) by **Francesco Boarotto** (`https://arxiv.org/abs/2610.10813`).

## Source & Attribution

- **Title**: *Strong Legendre regularity and short-time analysis of abnormal curves*
- **Author(s)**: Francesco Boarotto
- **Copyright**: Copyright © 2026 Francesco Boarotto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.10813 (`arXiv:2610.10813v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Overview

In sub-Riemannian geometry (`2 ≤ d` smooth orthonormal vector fields $X_1, \dots, X_d$ on a smooth manifold $M$), an arclength-parametrized abnormal extremal $(q, \lambda)$ satisfying the **Goh condition** and the **strong generalized Legendre condition** with constant $c > 0$ enjoys:
1. **Theorem A (`theoremA_regularity`)**: $u$ admits a smooth ($C^\infty$) unit-speed representative $\bar u$ on $[0, 1]$, uniquely characterized at each time $t$ as the unit vector in $\ker B(z(t))$ where the Legendre form $T_{z(t)}(w, y, y) > 0$ on $w^\perp \setminus \{0\}$, depending smoothly on $(q(t), \lambda(t))$.
2. **Theorem B (`theoremB_separation`)**: via a local smooth $O(d)$-adapted frame $Y$ straightening $\bar u$ to $e_1$, a continuous extension of the reduced Hessian to $\mathcal K = \mathbb{R}^{d-1} \oplus L^2([0, t], \mathbb{R}^{d-1})$, coercivity in the $\mathcal H$-norm of the primitive $\mathbf{V}$, and a third-order Volterra expansion along the affine abnormal coordinate $a_t$, the endpoint image is quantitatively separated from $q(t)$ for $t \in (0, t_*]$.
3. **Theorem C (`theoremC_minimality`)**: for all $t \in (0, t_*]$, $q|_{[0, t]}$ is rigid among admissible variations (`rigidity_corollary`) and minimizes sub-Riemannian length among all controlled curves joining $q_0$ to $q(t)$ up to reparametrization, uniquely among constant-speed controls (`short_time_minimality`).

Non-vacuity of all standing hypotheses and all three headline theorems is unconditionally verified on an explicit rank-2 strictly singular Liu–Sussmann-type extremal on $\mathbb{R}^3$ (`StrictlySingularWitness.lean`).

## Module Structure

All declarations live in `namespace Papers.arxiv_2610_10813` and are publicly re-exported from [`Papers/arxiv_2610_10813.lean`](Papers/arxiv_2610_10813/):

- [`Defs.lean`](Papers/arxiv_2610_10813/Defs.lean): control splittings (`e1Vec`, `splitFirst`, `splitTail`, `joinSplit`), primitives, `controlLength`, `controlEnergy`, `hNormSq`/`hNorm`, `IsAdmissibleVariation`, `H1Space`/`KSpace`, `IsControlledCurve`, `endpointMap`, `IsAdjointLift`, `IsAbnormalLift`, `SatisfiesGoh`, `legendreFormAt`, `SatisfiesStrongLegendre`, `gohMap`, `legendreMatrix`, `borderedMatrix`, `essentialGraph`.
- [`Algebra.lean`](Papers/arxiv_2610_10813/Algebra.lean): essential infimum positivity (`proposition_essmin`), algebraic rank lemma (`gohMap_eq_zero_iff_span`), uniqueness and bordered invertibility (`unique_unit_gohMap_of_pos`, `isUnit_borderedMatrix`), and orthogonal frame-change invariance (`lam_mlieBracket_frameChange`, `legendreFormAt_frameChange`).
- [`QuantitativeIFT.lean`](Papers/arxiv_2610_10813/QuantitativeIFT.lean): quantitative $C^2$ implicit function theorem (`quantitative_implicit_function_unique_exists`).
- [`Completion.lean`](Papers/arxiv_2610_10813/Completion.lean): Hilbert completion $\overline{H^1} \simeq \mathcal K$ (`completionEquiv`) and admissible-cone norm estimates (`admissible_l2_norm_sq_le`, `admissible_l1_norm_le`, `admissible_integral_primitive_splitFirst_sq_le`).
- [`Regularity.lean`](Papers/arxiv_2610_10813/Regularity.lean): compactness of the essential graph (`isCompact_essentialGraph`), uniform bordered invertibility (`exists_uniform_bordered_inv_bound`), continuous control representative (`continuousControl_ae_eq`, `continuousOn_continuousControl`).
- [`Smoothness.lean`](Papers/arxiv_2610_10813/Smoothness.lean): $C^\infty$ smoothness of $\bar u$, local smooth graph dependence (`contDiffOn_continuousControl`, `theoremA_regularity`), and local smooth extension near $0$.
- [`Reparametrization.lean`](Papers/arxiv_2610_10813/Reparametrization.lean): constant-speed arclength reparametrization (`constant_speed_reparametrization`, `timeReparam_eq_id_of_const_speed`).
- [`Endpoint.lean`](Papers/arxiv_2610_10813/Endpoint.lean): short-length localization (`controlledCurve_mem_open_of_short_length`), orthogonal frame-change equivalence (`isControlledCurve_frameChange`, `controlLength_frameChange`), Hörmander condition (`SatisfiesHormander`), and strictly singular controls (`IsStrictlySingularControl`).
- [`Simplices.lean`](Papers/arxiv_2610_10813/Simplices.lean): simplex integrals `simplex2Integral`/`simplex3Integral`, Fubini swap (`simplex2Integral_swap`), and coordinate Volterra expansions (`volterra_expansion_zero`, `volterra_expansion_one`, `volterra_expansion_two`).
- [`ChronologicalDiff.lean`](Papers/arxiv_2610_10813/ChronologicalDiff.lean): second-order Lie-bracket integration by parts (`simplex2_lieBracket_ibp`, `lam₀_simplex2_lieBracket_ibp`).
- [`TransportedFlow.lean`](Papers/arxiv_2610_10813/TransportedFlow.lean): transported vector fields `transportedField` and variation endpoint factorization (`endpointMap_e1_add_eq_flowOf_transported`).
- [`AdaptedChart.lean`](Papers/arxiv_2610_10813/AdaptedChart.lean): base chart coordinates (`adaptedBaseChart`, `chartFieldCoord`) and local control straightening.
- [`AdaptedFrame.lean`](Papers/arxiv_2610_10813/AdaptedFrame.lean): adapted frame and chart structure (`AdaptedNormalization`), affine abnormal coordinate (`affineCoord`), joint smooth transported fields (`H_joint`), and existence (`exists_adaptedFrame`).
- [`CotangentTransport.lean`](Papers/arxiv_2610_10813/CotangentTransport.lean): transported bracket identities, vanishing of `V₁` brackets (`crucial_vanishing`), and transport of the Legendre form (`transport_legendreForm`).
- [`ReducedHessian.lean`](Papers/arxiv_2610_10813/ReducedHessian.lean): reduced and extended Hessians (`reducedHessian`, `extendedHessian`), kernel decomposition (`legKernel`, `crossKernel`, `iterKernel`), and uniform kernel bounds (`exists_kernel_bound`, `lam_extendedHessian_eq_split`).
- [`LocalizationDefect.lean`](Papers/arxiv_2610_10813/LocalizationDefect.lean): localization of admissible variations (`localization_admissible`) and quadratic defect estimate (`defect_estimate`).
- [`HessianExtension.lean`](Papers/arxiv_2610_10813/HessianExtension.lean): Legendre kernel transport (`hessianLegTerm_eq_integral_legendreForm`), Hessian reduction (`reducedHessian_eq_extendedHessian`), and continuous extension to $\mathcal K$ (`extendedHessian_bound`, `extendedHessianK`, `existsUnique_continuous_extension_hessian`).
- [`Coercivity.lean`](Papers/arxiv_2610_10813/Coercivity.lean): perturbed kernel boundary estimate (`perturbedKer_estimate`), $\mathcal H$-norm equivalence (`perturbedNorm_equiv`), and coercivity of the Hessian (`perturbed_coercivity`, `perturbed_coercivity_extended`).
- [`ThirdOrderTerms.lean`](Papers/arxiv_2610_10813/ThirdOrderTerms.lean): integrated chart perturbation field `perturbationVectorField`, `secondOrderChartTerm`, `cubicRemainderTerm`, and uniform $C^3$ derivative bounds.
- [`ThirdOrderExpansion.lean`](Papers/arxiv_2610_10813/ThirdOrderExpansion.lean): third-order abnormal expansion and cubic/second-order estimates (`cubic_remainder_expansion`).
- [`Separation.lean`](Papers/arxiv_2610_10813/Separation.lean): separation theorem (`separation_theorem`, `theoremB_separation`), rigidity (`rigidity_corollary`), and short-time local length minimality (`short_time_minimality`, `theoremC_minimality`).
- [`StrictlySingularWitness.lean`](Papers/arxiv_2610_10813/StrictlySingularWitness.lean): explicit rank-2 witness satisfying all standing hypotheses (`witness_joint_hypotheses`) and instantiating Theorems A, B, and C (`witness_theoremA`, `witness_theoremB`, `witness_theoremC`).

## Statement-to-Lean Correspondence

| Paper reference (`Legendre_paper.tex`) | Statement | Lean declaration |
| :--- | :--- | :--- |
| Theorem A (`232–241`) | Smoothness and graph characterization of $u$ | `Papers.arxiv_2610_10813.theoremA_regularity` |
| Theorem B (`243–258`) | Coercivity and endpoint separation | `Papers.arxiv_2610_10813.theoremB_separation` |
| Theorem C (`260–269`) | Rigidity and short-time length minimality | `Papers.arxiv_2610_10813.theoremC_minimality` |
| Definition `\label{eq:endp}` (`385–391`) | End-point map $F^t_{q_0}(u)$ | `Papers.arxiv_2610_10813.endpointMap` |
| Proposition `\label{prop:essmin}` (`563–569`) | Essential infimum positivity of $Q^t$ | `Papers.arxiv_2610_10813.proposition_essmin` |
| Lemma `\label{lem:rank}` (`661–669`) | Kernel characterization $\ker B(z) = \mathbb{R} w_0$ | `Papers.arxiv_2610_10813.gohMap_eq_zero_iff_span` |
| Lemma `\label{lem:sign}` (`696–707`) | Unique positive unit vector and bordered invertibility | `Papers.arxiv_2610_10813.unique_unit_gohMap_of_pos`, `isUnit_borderedMatrix` |
| Lemma `\label{lem:essential-graph}` (`740–745`) | Compactness and closedness of essential graph | `Papers.arxiv_2610_10813.isCompact_essentialGraph`, `mem_essentialGraph_properties` |
| Lemma `\label{lem:uniform-bordered-invertibility}` (`760–773`) | Uniform coercivity and bordered inverse bound | `Papers.arxiv_2610_10813.exists_uniform_bordered_inv_bound` |
| Proposition `\label{prop:ucont}` (`800–805`) | Continuous representative $\bar u$ of $u$ | `Papers.arxiv_2610_10813.continuousControl_ae_eq`, `continuousOn_continuousControl` |
| Lemma `\label{lem:quantitative-IFT}` (`851–863`) | Quantitative implicit function lemma | `Papers.arxiv_2610_10813.quantitative_implicit_function_unique_exists` |
| Proposition `\label{prop:smooth}` (`865–868`) | Smoothness of $\bar u$ and local manifold branch | `Papers.arxiv_2610_10813.contDiffOn_continuousControl` |
| Lemma `\label{lem:adapted}` (`935–977`) | Existence of adapted frame, coframe, and chart | `Papers.arxiv_2610_10813.exists_adaptedFrame` |
| Lemma `\label{lem:frameinv}` (`1022–1038`) | Orthogonal frame-change invariance of Goh/Legendre | `Papers.arxiv_2610_10813.lam_mlieBracket_frameChange`, `legendreFormAt_frameChange` |
| Lemma `\label{lem:reparam}` (`1149–1155`) | Constant-speed reparametrization | `Papers.arxiv_2610_10813.constant_speed_reparametrization` |
| Proposition `\label{prop:completion}` (`1287–1290`) | Isometric completion $\overline{H^1} \simeq \mathcal K$ | `Papers.arxiv_2610_10813.completionEquiv` |
| Lemma `\label{lem:boundedextension}` (`1333–1342`) | Boundedness and unique extension on $\mathcal K$ | `Papers.arxiv_2610_10813.extendedHessian_bound`, `existsUnique_continuous_extension_hessian` |
| Lemma `\label{lem:conenorm}` (`1361–1374`) | Admissible-set $L^2$ and $L^1$ control bounds | `Papers.arxiv_2610_10813.admissible_l2_norm_sq_le`, `admissible_l1_norm_le` |
| Lemma `\label{lem:localization}` (`1413–1422`) | Chart localization of perturbed trajectories | `Papers.arxiv_2610_10813.localization_admissible` |
| Lemma `\label{lem:defect}` (`1440–1446`) | Quadratic defect estimate for $G^t_{q(t)} - d_0G^t_{q(t)}$ | `Papers.arxiv_2610_10813.defect_estimate` |
| Proposition `\label{prop:perturbedKer}` (`1490–1499`) | Perturbed kernel boundary estimate on $V_i(t)$ | `Papers.arxiv_2610_10813.perturbedKer_estimate` |
| Proposition `\label{prop:perturbednorm}` (`1548–1556`) | Equivalence of $\mathcal H$-norm with $L^2(V)$ + endpoint | `Papers.arxiv_2610_10813.perturbedNorm_equiv` |
| Lemma `\label{lem:transport}` (`1581–1589`) | Transport of the Legendre form | `Papers.arxiv_2610_10813.legKernel_sum_eq_legendreFormAt`, `hessianLegTerm_eq_integral_legendreForm` |
| Theorem `\label{thm:perturbedcoercivity}` (`1599–1609`) | Coercivity of the reduced Hessian | `Papers.arxiv_2610_10813.perturbed_coercivity`, `perturbed_coercivity_extended` |
| Lemma `\label{lem:cubicremainder}` (`1694–1722`) | Third-order expansion and remainder bounds | `Papers.arxiv_2610_10813.cubic_remainder_expansion` |
| Theorem `\label{thm:separation}` (`1843–1859`) | Quantitative separation along $a_t$ | `Papers.arxiv_2610_10813.separation_theorem` |
| Corollary `\label{cor:rigidity}` (`1909–1912`) | Endpoint rigidity $G^t_{q(t)}(\mathbf v) = 0 \implies \mathbf v = 0$ | `Papers.arxiv_2610_10813.rigidity_corollary` |
| Theorem `\label{thm:minimality}` (`1950–1964`) | Short-time local length minimality up to reparametrization | `Papers.arxiv_2610_10813.short_time_minimality` |
| Witness (`StrictlySingularWitness.lean`) | Joint non-vacuity and Theorems A, B, C witness | `witness_joint_hypotheses`, `witness_theoremA`, `witness_theoremB`, `witness_theoremC` |
