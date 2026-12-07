# A Separable and Asymptotic-Preserving Dynamical Low-Rank Method for the Vlasov–Poisson–Fokker–Planck System

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Shiheng Zhang and Jingwei Hu, *A Separable and Asymptotic-Preserving Dynamical Low-Rank Method for the Vlasov--Poisson--Fokker--Planck System* (`arXiv:2601.11900v2`, DOI [`10.1051/m2an/2026047`](https://doi.org/10.1051/m2an/2026047)).

## Source & Attribution

- **Title**: *A separable and asymptotic-preserving dynamical low-rank method for the Vlasov–Poisson–Fokker–Planck system*
- **Author(s)**: Shiheng Zhang, Jingwei Hu
- **Copyright**: Copyright © 2026 Shiheng Zhang, Jingwei Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.11900 (`arXiv:2601.11900v2`); DOI: https://doi.org/10.1051/m2an/2026047
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

All modules compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s against `revised.tex` (`arXiv:2601.11900v2`):

- **Sections 1–5 (full theoretical & algorithmic formalization)**:
  - Continuous VPFP system, high-field drift absorption (`\eqref{eq:VPFP-original}` $\iff$ `\eqref{eq:VPFP}`), velocity moment balances (continuity, momentum, macroscopic drift closure), Dirac--Frenkel tangent-space projection, K--S--L evolution equations, continuous advection separability, and `unitInterval1D` continuous DLR witnesses (`ContinuousVPFP.lean`, `ContinuousWitness.lean`).
  - Staggered 1D1V uniform phase-space grid, discrete weighted inner products and norms, periodic 1D DFT Poisson solver with existence and field uniqueness under global neutrality, discrete local Maxwellian normalization, geometric-mean conservative 3-point Fokker--Planck stencil, exact $\alpha$/$\beta$ separable factorization, conservative periodic upwind advection, and low-rank K--S--L projection formulas (`DiscreteGrid.lean`, `DiscreteFokkerPlanck.lean`, `PeriodicPoisson.lean`, `UpwindAdvection.lean`).
  - First-order and second-order full-tensor and low-rank IMEX schemes (Algorithms 1 and 2), unconditional invertibility and unique solvability of implicit Fokker--Planck steps, decoupled K/S/L linear systems, thin spatial and velocity GQR factorizations, explicit stage tracking (`IsImex1Stages`), and concrete rank-2 non-vacuity checks (`TimeSchemes.lean`).
  - Micro--macro decomposition, discrete Neumann Poincaré coercivity estimate (`Proposition 5.1`, built on `PaperLib.NumericalAnalysis.FiniteDifference.DiscretePoincare`), spatial fluctuation-based projection bound (`Proposition 5.2`), and non-constant-field witnesses (`CoercivityAndFluctuation.lean`).
  - Small-fluctuation regime, main asymptotic-preserving residual and equilibrium-distance estimates (`Theorem 5.3`), $\mathcal{O}(\varepsilon)$ strong AP specialization for spatially constant fields, and end-to-end composition with the first-order low-rank IMEX step and its explicit stages (`AsymptoticPreserving.lean` and `ImexAsymptoticPreserving.lean`).
- **Section 6 (numerical benchmarks — exact specification & neutrality theorems)**:
  - Formalizes the discrete $L^1_v$ and $L^1_{x,v}$ error metrics (`\eqref{eq:dt_error_successive}`, `\eqref{eq:AP_error_global}`), Cauchy--Schwarz links to the $L^2$ AP bounds (`apErrorGlobalL1_le_of_ap_bound`), the exact initial profiles for Sections 6.1–6.3, and the modified Bessel function $I_0(1)$ neutrality proofs for Sections 6.1–6.2 (`AsymptoticPreserving.lean`).
  - Large-scale floating-point PDE simulations ($64 \times 64$ and $100 \times 128$ grids) and figures are not executed in Lean; instead, exact algebraic and analytic witnesses on `smallTestGrid` (`4 \times 4`) verify joint satisfiability of the schemes and AP bounds.

## Module Structure & Source Correspondence

| Module | Paper Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2601_11900/ContinuousVPFP.lean`](Papers/arxiv_2601_11900/ContinuousVPFP.lean) | Sections 1–2 | `localMaxwellian`, `velDiv`, `advectionOp`, `fokkerPlanckDriftDiffOp`, `fokkerPlanckMaxwellianOp`, `vpfp_eq_iff_original`, `continuity_eq_of_vpfp`, `momentum_eq_of_vpfp`, `macroDrift_eq_of_continuity_localMaxwellian`, `contTangentProj`, `contTangentProj_idem`, `integral_advectionOp_kForm_mul`, `IsProjectedDLR`, `IsContinuousKStep`, `IsContinuousSStep`, `IsContinuousLStep`, 1D1V rank-2 witnesses |
| [`Papers/arxiv_2601_11900/ContinuousWitness.lean`](Papers/arxiv_2601_11900/ContinuousWitness.lean) | Section 2 | `continuous_dlr_witness` (concrete `unitInterval1D` inhabitation of `IsProjectedDLR`, `IsContinuousKStep`, `IsContinuousSStep`, `IsContinuousLStep`) |
| [`Papers/arxiv_2601_11900/DiscreteGrid.lean`](Papers/arxiv_2601_11900/DiscreteGrid.lean) | Section 2 | `PhaseGrid1D1V`, `innerX`/`innerV`/`innerXV`, `IsXOrthonormal`/`IsVOrthonormal`, `projX`/`projV`/`tangentProj`, `finToZModEquiv`, `periodicNext`, `periodicPrev` |
| [`Papers/arxiv_2601_11900/PeriodicPoisson.lean`](Papers/arxiv_2601_11900/PeriodicPoisson.lean) | Sections 1–3 (`\eqref{eq:Poisson}`) | `periodicPoissonMatrix`, `periodicCentralGrad`, `exists_periodicPoisson_sol`, `periodicCentralGrad_eq_of_periodicPoisson_eq` |
| [`Papers/arxiv_2601_11900/DiscreteFokkerPlanck.lean`](Papers/arxiv_2601_11900/DiscreteFokkerPlanck.lean) | Section 3 | `discreteMaxwellian`, `alphaWeight`, `betaWeight`, `fpOp`, `fpOpOfProfile_eq_stencil`, `fpOpOfProfile_eq_zero_iff`, `fpOp_eq_separable`, `fpOp_velProj_K_step`, `fpOp_tensorProj_S_step`, `fpOp_spaceProj_L_step` |
| [`Papers/arxiv_2601_11900/UpwindAdvection.lean`](Papers/arxiv_2601_11900/UpwindAdvection.lean) | Sections 2–3 | `upwindAdvection1D1V`, `sum_x_upwindAdvection1D1V_eq_zero`, `upwindAdvection1D1V_velProj_K_step` |
| [`Papers/arxiv_2601_11900/TimeSchemes.lean`](Papers/arxiv_2601_11900/TimeSchemes.lean) | Section 4 (Algorithms 1–2) | `IsFullTensorImex1`, `existsUnique_fullTensorImex1_of_field`, `exists_fullTensorImex1_with_poisson`, `IsKStepImex1`, `sStepForward1`, `IsLStepImex1`, `projX_mul_fpOp_of_isLStepImex1`, `exists_gqr_spatial`, `exists_gqr_velocity`, `IsImex1Stages`, `IsImex1Step`, `projX_mul_fpOp_of_isImex1Stages`, `projX_mul_fpOp_of_isImex1Step`, `IsFullTensorImex2`, `existsUnique_fullTensorImex2_of_fields`, `IsImex2Step`, `imex_witness_smallTestGrid` |
| [`Papers/arxiv_2601_11900/CoercivityAndFluctuation.lean`](Papers/arxiv_2601_11900/CoercivityAndFluctuation.lean) | Section 5.1–5.2 | `maxwellianNodalMax`, `maxwellianHalfMin`, `halfMaxwellian_discreteMaxwellian_le_maxwellianNodalMax`, `microMacroFluct`, `relativeFluct`, `coercivityConst`, `neg_innerXV_fpOp_ge_coercivity`, `fluctuationBoundConst`, `normXV_one_sub_projX_fpOp_le`, `fluctuationBoundConst_eq_zero_of_const_field`, `smallTestGrid` witnesses |
| [`Papers/arxiv_2601_11900/AsymptoticPreserving.lean`](Papers/arxiv_2601_11900/AsymptoticPreserving.lean) | Section 5.3, Section 6 | `lStepResidual`, `SmallFluctRegime`, `apAmpFactor`, `ap_residual_and_distance_bounds`, `ap_strong_of_const_field`, `normL1V`, `normL1XV`, `timeDiscErrorL1`, `apErrorGlobalL1`, `apErrorGlobalL1_le_of_ap_bound`, `integral_neutrality_sec61`, `exists_neutrality_const_sec62`, `f0BumpOnTail`, `ap_witness_smallTestGrid_rank2_nonconst_field` |
| [`Papers/arxiv_2601_11900/ImexAsymptoticPreserving.lean`](Papers/arxiv_2601_11900/ImexAsymptoticPreserving.lean) | Section 4 + Section 5.3 | `imex1Stages_asymptotic_preserving`, `imex1_asymptotic_preserving`, `imex1Stages_strong_ap_of_const_field`, `imex1_strong_ap_of_const_field`, `imex1_step_witness` |
| [`Papers/arxiv_2601_11900.lean`](Papers/arxiv_2601_11900/) | Pure umbrella | Re-exports all ten submodules |
| [`PaperLib/NumericalAnalysis/FiniteDifference/DiscretePoincare.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteDifference/DiscretePoincare.lean) | General discrete Poincaré prerequisite | Sharp 1D discrete Neumann (`4 sin²(π/(2N)) / Δv²`) and periodic (`4 sin²(π/N)`) Poincaré inequalities via DCT-II and cyclic DFT |

## Building & Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
```
