# Neural Discovery of Memory and Nonlocal Kernels in Integro-Differential Equations with Constrained Kolmogorov--Arnold Networks (`arXiv:2607.11110v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, shape-preservation theorems, constrained reparameterizations, soft-penalty comparisons, and analytical benchmark kernels from `arXiv:2607.11110v1` (`main_arxiv_v1.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

See `## Formalization Notes`: `None.`

## Source & Attribution

- **Title**: *Neural Discovery of Memory and Nonlocal Kernels in Integro-Differential Equations with Constrained Kolmogorov--Arnold Networks*
- **Author(s)**: Aruzhan Tleubek, Salah A Faroughi
- **Copyright**: Copyright © 2026 Aruzhan Tleubek, Salah A Faroughi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11110 (`arXiv:2607.11110v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, lemmas, theorems, remarks, reparameterizations, baseline formulations, and analytical kernel results from `arXiv:2607.11110v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms or conjecture hypotheses.
- **Empirical experiments**: The numerical PDE/IDE forward-solver runs (forward Euler, Newmark-$\beta$, Fourier IMEX), Adam/L-BFGS optimization trajectories, PySR symbolic-regression searches, and empirical error tables/figures in Section 3 and Appendix C are computational experiments rather than mathematical theorems; the mathematical kernel formulas, symbolic parameter conversion identities, and log-space decompositions underlying those experiments are formalized in `ReferenceKernels.lean`.

## Module Map

| Module | Source Coverage (`main_arxiv_v1.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`BernsteinEdge.lean`](Papers/arxiv_2607_11110/BernsteinEdge.lean) | Bernstein edge parameterization, derivative formulas, sufficient coefficient conditions, and differentiable reparameterization (`\label{eq:edge-bernstein}`--`\label{eq:second-derivative}`) | `bernsteinEdge`, `deriv_bernsteinEdge`, `deriv2_bernsteinEdge`, `IsDecreasingConvexCoeff`, `IsIncreasingConvexCoeff`, `bernsteinEdge_mem_Ioo`, `antitoneOn_bernsteinEdge`, `monotoneOn_bernsteinEdge`, `convexOn_bernsteinEdge`, `reparamDecCoeff`, `reparamIncCoeff`, `isDecreasingConvexCoeff_reparamDecCoeff`, `isIncreasingConvexCoeff_reparamIncCoeff`, `log_bernsteinPolynomial_eval` |
| [`CompositionRules.lean`](Papers/arxiv_2607_11110/CompositionRules.lean) | Lag box domains, power-law coordinate normalization, node averaging, and univariate composition lemmas | `lagDomain`, `interiorLagDomain`, `powerLawNormalize`, `lagNormalize`, `concaveOn_powerLawNormalize`, `first_layer_composition`, `deep_layer_composition`, `deep_layer_composition_Icc`, `deep_layer_composition_deriv`, `deep_layer_composition_c2`, `nodeAverage` |
| [`MCKAN.lean`](Papers/arxiv_2607_11110/MCKAN.lean) | Multi-layer MC-KAN architecture, main inductive shape-preservation theorem, interior $C^2$ derivative signs, amplitude/modulus scaling, non-joint-convexity remark, and `[2, 4, 4, 1]` non-vacuity (`\label{eq:kernel-properties}`, Remark A.4) | `coordSlice`, `partialDerivLag`, `partialDeriv2Lag`, `partialDerivLag_eq_fderiv`, `IsAxiswiseMonotoneConvex`, `kanWidth`, `mckanLayer`, `mckanState`, `mckanKernel`, `IsAdmissibleMCKANCoeff`, `reparamMCKANCoeff`, `mckan_preserves_kernel_constraints`, `reparamMCKAN_preserves_kernel_constraints`, `reparamMCKAN_sigmoid_preserves_kernel_constraints`, `mckan_interior_deriv_constraints`, `normalizedMCKANKernel`, `axiswiseMonotoneConvex_not_imp_joint_convexOn`, `exists_admissible_mckan_exp3` |
| [`ChebyshevBaseline.lean`](Papers/arxiv_2607_11110/ChebyshevBaseline.lean) | Soft-constrained Cheb-KAN baseline, MSE and soft penalty losses, zero-penalty MC-KAN theorem, and unconstrained Cheb-KAN violation witness (`\label{eq:cheb-kernel}`--`\label{eq:cheb-recursion}`, `\label{eq:loss-method}`--`\label{eq:cheb-total-loss}`) | `chebScalarNormalize`, `chebNormalize`, `chebEdge`, `chebKANLayer`, `chebKANHiddenState`, `chebKANKernel`, `chebKANHiddenState_mem_Icc`, `contDiff_chebKANKernel`, `dataMSELoss`, `positivityPenalty`, `monotonicityPenalty`, `convexityPenalty`, `chebKANTotalLoss`, `mckan_soft_penalties_eq_zero`, `exists_chebKANKernel_positive_penalties` |
| [`ReferenceKernels.lean`](Papers/arxiv_2607_11110/ReferenceKernels.lean) | Benchmark memory and nonlocal spatial kernels, PySR parameter mapping, and log-space coupling residual | `expMemoryKernel`, `kwwKernel`, `convexOn_kwwKernel`, `kwwRelaxationTimeOfBase`, `rpow_eq_kwwKernel_of_base`, `anisoSpatialLagKernel`, `anisoSpatialDispKernel`, `anisoSpatialLagKernel_update_shape`, `anisoSpatialLagKernel_benchmark_shape`, `anisoCouplingResidual`, `log_anisoSpatialLagKernel_decomp` |
| [`../arxiv-2607.11110.lean`](Papers/arxiv_2607_11110/) | Root export umbrella | Exports all modules above under `Papers.arxiv_2607_11110` |

## Verification

Built and checked under Lean `v4.36.0`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_11110'
lake exe axioms --module 'Papers.arxiv_2607_11110'
```
