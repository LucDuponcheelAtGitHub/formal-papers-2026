# MaxModShift: Model Privacy via Designed Shifts

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Nomaan A. Kherani and Urbashi Mitra**,
*"MaxModShift: Model Privacy via Designed Shifts"*, `arXiv:2608.09328v1` (2026).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *MaxModShift: Model Privacy via Designed Shifts*
- **Author(s)**: Nomaan A. Kherani, Urbashi Mitra
- **Copyright**: Copyright © 2026 Nomaan A. Kherani, Urbashi Mitra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.09328 (`arXiv:2608.09328v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, and theorems from Sections II–VI of
`arXiv:2608.09328v1` are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms or external assumptions:

- **Formalized analytical content**: the multi-agent federated learning empirical risk model and
  modified Federated Averaging update recursion (Section II, Algorithm 1); orthogonal flat-fading
  circularly symmetric complex Gaussian channels modeled via genuine Borel probability measures
  `TauCeti.Probability.properComplexGaussianMeasure` (Section II); rank-one uplink model shifts,
  secret-channel compensation at Bob, and Eve's cumulative model-shift trajectory (Section III);
  quadratic-mean score operators (`InformationTheory.HasLinearScoreOpAt`) and coordinate Fisher
  Information Matrices (`InformationTheory.fisherMatrix`), static-shift Fisher matrix evaluation and
  determinant singularity (`⟪γ, u⟫_ℝ = -1`), strong-convexity excess-loss lower bounds, and dynamic
  shift-map Fisher invariance under the radial Jacobian condition `δᵀ ∇ h(δ) = 0` (Section IV,
  Propositions 1–2); Euclidean spectral norm evaluation of singular rank-one shift matrices,
  power-constraint relaxation from `𝒫_1` to `𝒫`, closed-form unique global optimizers `gammaMax`
  and `gammaMin` of `𝒫_{k,n}^{max}` and `𝒫_{k,n}^{min}`, global multi-round optimality of choosing
  between all-`gammaMax` and all-`gammaMin` for `𝒫_1`, Fréchet differentiability and radial
  Jacobian orthogonality of `gammaMax` and `gammaMin`, and the exact zero-shift angle condition
  (Section V, Proposition 3); and federated mean-square error strong convexity, uniform average
  transmission power bounds `P_avg ≤ α` for MaxModShift, additive Gaussian noise power divergence as
  updates shrink, secret-channel dimension comparison (`1` vs `d`), and a concrete `d = 60`,
  `K = 100` federated linear-regression benchmark verifying all hypotheses jointly (Section VI).
- **Outside analytical scope**: numerical Monte Carlo simulation curves plotted in Figures 2–3 of
  Section VI, and convergence/tamper-testing properties mentioned in Section I as omitted from
  `arXiv:2608.09328v1` due to space constraints.

## Module Structure & Source Correspondence

All declarations reside in `namespace Papers.arxiv_2608_09328` and are re-exported by the top
umbrella `Papers/arxiv_2608_09328.lean`:

| Module | Source Sections (`arXiv:2608.09328v1`) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_09328/SystemModel.lean` | Section II, Section III | `globalLoss`, `localGradient`, `gradient_globalLoss`, `fedAvgStep`, `fedAvgTrajectory`, `receivedSignalLaw`, `shiftMatrix`, `shiftedDiff`, `det_shiftMatrix`, `map_bobCompensate_receivedSignalLaw`, `eveExpectedTrajectory_sub_bobExpectedTrajectory`, `jacobianMatrix` |
| `Papers/arxiv_2608_09328/FisherDesign.lean` | Section IV (`\label{shiftdes}`, Proposition 1 `\label{fimblock}`, strong-convexity loss gap, Proposition 2 `\label{h}` & `\label{pde}`) | `hasLinearScoreOpAt_receivedSignalLaw`, `fisherMatrix_receivedSignalLaw`, `modShiftFIM`, `fisherMatrix_eveStaticSignal_eq_modShiftFIM`, `modShiftFIM_singular_iff`, `strongConvex_eve_loss_gap_at_minimizer`, `hasLinearScoreOpAt_eveDynamicSignal`, `modShiftFIM_dynamic_eq_of_pde`, `dynamic_modShiftFIM_singular_iff_of_pde` |
| `Papers/arxiv_2608_09328/MaxModShift.lean` | Section V (`\label{maxmod}`, Problems `𝒫`, `𝒫_1`, `𝒫_{k,n}^{max}`, `𝒫_{k,n}^{min}`, Proposition 3 `\label{opt}`, zero-shift angle), Section VI | `norm_shiftLinearOp_sq_eq_max`, `power_constraint_of_isFeasibleP1`, `alphaPrime`, `chiScalar`, `gammaMax`, `gammaMin`, `inner_eq_gammaMax_iff`, `inner_eq_gammaMin_iff`, `maxModShiftObjective_le_max_allMax_allMin`, `vecMul_jacobianMatrix_gammaMax_eq_zero`, `vecMul_jacobianMatrix_gammaMin_eq_zero`, `gammaMax_or_gammaMin_shift_eq_zero_iff`, `strongConvexOn_globalLinearRegressionLoss`, `powerAvg_le_of_isFeasibleP`, `gaussianNoise_powerAvg_ge` |
| `Papers/arxiv_2608_09328/Synthesis.lean` | Sections II–VI end-to-end synthesis & Section VI `d = 60, K = 100` benchmark | `mseSampleLoss`, `strongConvexOn_globalLoss_mseSampleLoss`, `gammaMax_dynamic_fim_and_singularity`, `gammaMin_dynamic_fim_and_singularity`, `maxModShift_multiRound_guarantees`, `secretChannel_finrank_scalar_vs_vector`, `sectionVI_federated_benchmark_joint_nonvacuity`, `sectionVI_converged_excess_loss_nonvacuity` |
