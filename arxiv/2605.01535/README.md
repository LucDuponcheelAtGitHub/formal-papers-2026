# Bounded Continuous Weak Quasiregular Mappings That Fail to Be Quasiregular

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bounded continuous weak quasiregular mappings that fail to be quasiregular*
- **Author(s)**: Stanislav Hencl, Yi Ru-Ya Zhang
- **Copyright**: Copyright © 2026 Stanislav Hencl, Yi Ru-Ya Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01535 (`arXiv:2605.01535v1`); DOI: https://doi.org/10.1090/proc/17827; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `IwaniecMartinConjecture` and `IwaniecMartinWeakLpConjecture` (defined as `Prop` in `Papers/arxiv-2605.01535/Defs.lean`; no conjecture axioms are declared).

## Formalization Notes

None.

## Overview & Scope

This formalization covers all definitions, conjectures, lemmas, propositions, and theorems of Stanislav Hencl and Yi Ru-Ya Zhang's paper (`arXiv:2605.01535v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), stated inside `namespace Papers.arxiv_2605_01535` over an arbitrary finite-dimensional real inner product space $E$ (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]`) and nonempty open domain $\Omega \subseteq E$:

1. **Weakly quasiregular mappings and the Iwaniec–Martin conjectures** (`Section 1`): formalizes weakly $K$-quasiregular mappings in $W^{1, p}_{\mathrm{loc}}(\Omega; E)$, the distortion equivalence ($K \ge 1$), the singular set $S_f$, the distributional Jacobian $\mathcal{J}_f$, the Iwaniec–Martin regularity conjecture (`IwaniecMartinConjecture`), and its weak $L^{nK}$ variant (`IwaniecMartinWeakLpConjecture`, eq. `(1.1)`).
2. **Bounded continuous counterexamples in the critical regime** (`Theorem 1.2`, proved in `Section 2`): constructs, for every $n = \dim_{\mathbb{R}}(E) \ge 3$, $K \ge 1$, nonempty bounded open $\Omega \subseteq E$, and $p \in (1, nK/(K + 1))$, a weakly $K$-quasiregular mapping $f \in W^{1, p}(\Omega; E) \cap C(\Omega; E) \cap L^\infty(\Omega; E)$ that fails to belong to $W^{1, n}_{\mathrm{loc}}(\Omega; E)$ (and hence fails to be quasiregular for any $K'$), thereby also refuting the weak $L^{nK}$ Iwaniec–Martin conjecture (`not_iwaniecMartinWeakLpConjecture`).
3. **Hausdorff dimension of the singular set** (`Theorem 1.3`, proved in `Section 2`): proves the lower bounds $\dim_{\mathcal{H}}(S_f) \ge \min\{nK/(K + 1), n - 1\} - \epsilon$ for weakly $K$-quasiregular mappings in $W^{1, 1}_{\mathrm{loc}}(\Omega; E)$ (`theorem_dimension_first`) and, for every $1 < p < n$, the existence of $K_p = K(n, p) \ge 1$ depending only on $n$ and $p$ such that for every $\epsilon > 0$ and nonempty open $\Omega \subseteq E$ there exists a weakly $K_p$-quasiregular mapping $f \in W^{1, p}_{\mathrm{loc}}(\Omega; E)$ with $\dim_{\mathcal{H}}(S_f) \ge n - p - \epsilon$ (`theorem_dimension_second`, combined in `theorem_dimension`).
4. **Distributional degree and $W^{1, n}_{\mathrm{loc}}$ regularity** (`Proposition 1.4`, stated and proved in `Section 1`; self-contained Lean 4 proof): proves that any mapping $f \in W^{1, p}_{\mathrm{loc}}(\Omega; E) \cap L^\infty_{\mathrm{loc}}(\Omega; E)$ ($2 \le n$, $n - 1 < p$) satisfying $\|Df(x)\|^n \le K |\det Df(x)|$ a.e. ($K \ge 1$) whose ball distributional degree is nonnegative (`proposition_positive_part`) or nonpositive (`proposition_positive_part_nonpos`) satisfies $\det Df \ge 0$ a.e. (respectively $\det Df \le 0$ a.e.), belongs to $W^{1, n}_{\mathrm{loc}}(\Omega; E)$, and is $K$-quasiregular.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1: Definitions & Conjecture 1.1 | `Papers/arxiv-2605.01535/Defs.lean` | `IsWeaklyQuasiregular`, `IsQuasiregular`, `IsDistortionQuasiregular`, `IwaniecMartinConjecture`, `IwaniecMartinWeakLpConjecture`, `singularSet`, `distributionalJacobian`, `HasDistributionalDegreeOnBall`, `IsWeaklyOrientationPreservingOnBalls` |
| Section 2: Radial inversion building block | `Papers/arxiv-2605.01535/RadialInversion.lean` | `radialInversion`, `annularStepMap`, `lipschitzWith_annularStepMap`, `hasFDerivAt_radialInversion`, `opNorm_radialInversionDeriv_le`, `radialInversionDeriv_sphere_bound`, `det_radialInversionDeriv`, `setIntegral_opNorm_radialInversion_le`, `setIntegral_norm_annularStepMap_ge` |
| Section 2: Iterated Vitali packing construction | `Papers/arxiv-2605.01535/IteratedConstruction.lean` | `iteratedApprox`, `iteratedPointwiseLimit`, `iteratedDerivField`, `iteratedUniformLimit`, `lipschitzWith_iteratedApprox`, `tendstoUniformly_iteratedApprox`, `iteratedUniformLimit_eq_iteratedPointwiseLimit_on_annulus` |
| Section 2: Sobolev integrability & weak $K$-quasiregularity | `Papers/arxiv-2605.01535/IteratedSobolev.lean` | `partialAnnuli`, `weakFDeriv_iteratedApprox_ae_eq`, `memLp_iteratedDerivField_and_tendsto_weakFDeriv`, `memW1p_iteratedPointwiseLimit`, `isWeaklyQuasiregular_of_weakFDeriv_ae_eq_iteratedDerivField` |
| Section 1 & Section 2, Theorem 1.2: Breakdown of $W^{1, n}_{\mathrm{loc}}$ | `Papers/arxiv-2605.01535/MainTheorem.lean` | `not_memW1pLoc_critical_iteratedLimit`, `theorem_main`, `not_iwaniecMartinWeakLpConjecture` |
| Section 2: Cantor ball-tree Hausdorff dimension | `Papers/arxiv-2605.01535/CantorHausdorffDim.lean` | `branchPrefix`, `cantorBallSet`, `IsSeparatedBallCantorTree`, `isCompact_cantorBallSet`, `dimH_cantorBallSet_ge` |
| Section 2: Blow-up on the Cantor set | `Papers/arxiv-2605.01535/SingularSetBlowup.lean` | `exists_good_cantor_children`, `setIntegral_norm_iteratedPointwiseLimit_ball_ge`, `cantorBallSet_subset_singularSet` |
| Section 2: Inductive Cantor packing tower | `Papers/arxiv-2605.01535/SingularSetTower.lean` | `exists_cantor_packing_tower` |
| Section 1 & Section 2, Theorem 1.3: Singular set dimension bounds | `Papers/arxiv-2605.01535/SingularSetDimension.lean` | `exists_weaklyQuasiregular_cantor_singularSet`, `theorem_dimension_first`, `theorem_dimension_second`, `theorem_dimension` |
| Section 1, Proposition 1.4: Smooth trace extension & radial cutoffs | `Papers/arxiv-2605.01535/PositiveJacobian.lean` | `exists_contDiff_trace_fderiv_eq`, `radialCutoff`, `distributionalJacobian_radialCutoff_nonneg` |
| Section 1, Proposition 1.4: Distributional Jacobian positivity | `Papers/arxiv-2605.01535/DistributionalDegree.lean` | `distributionalJacobian_nonneg_of_isWeaklyOrientationPreservingOnBalls` |
| Section 1, Proposition 1.4: Spherical mollification & $C^1$ cofactor step | `Papers/arxiv-2605.01535/SphericalAsymptotics.lean` | `radialProfile`, `exists_smooth_approx_on_ball`, `ae_tendsto_setAverage_rpow_sub`, `sphere_step_bound_of_contDiff` |
| Section 1, Proposition 1.4: Radial-cutoff distributional Jacobian | `Papers/arxiv-2605.01535/RadialCutoffJacobian.lean` | `ae_sphere_tendsto_adjugate_apply`, `exists_smooth_seq_radialCutoff_half`, `distributionalJacobian_radialCutoff_half_eq` |
| Section 1, Proposition 1.4: Almost-everywhere determinant sign | `Papers/arxiv-2605.01535/DistributionalDeterminantSign.lean` | `exists_good_sphere_step`, `ae_det_weakFDeriv_nonneg_of_isWeaklyOrientationPreservingOnBalls` |
| Section 1, Proposition 1.4: Pointwise determinant & $W^{1, n}_{\mathrm{loc}}$ | `Papers/arxiv-2605.01535/DistributionalRegularity.lean` | `memW1pLoc_finrank_of_isWeaklyOrientationPreservingOnBalls`, `proposition_positive_part`, `proposition_positive_part_nonpos`, `proposition_positive_part_nonvacuous` |
| Umbrella export | `Papers/arxiv-2605.01535.lean` | Re-exports all modules in `Papers.arxiv_2605_01535` |
