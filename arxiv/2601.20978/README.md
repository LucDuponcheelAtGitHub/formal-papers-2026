# Characteristic-Based Physics-Informed Neural Networks for Advection Equations (`arXiv:2601.20978v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, characteristic-based loss consistency
estimates, discontinuity-handling strategies, and exact benchmark initial-boundary value problems
from Omid Khosravi and Mehdi Tatari, *Characteristic-Based Physics-Informed Neural Networks for
Advection Equations with a Focus on Discontinuous Solutions* (`arXiv:2601.20978v2`).

## Source & Attribution

- **Title**: *Characteristic-Based Physics-Informed Neural Networks for Advection Equations with a
  Focus on Discontinuous Solutions*
- **Authors**: Omid Khosravi, Mehdi Tatari (Department of Mathematical Sciences, Isfahan University
  of Technology)
- **Source**: <https://arxiv.org/abs/2601.20978> (`arXiv:2601.20978v2`, submitted `2026-09-06`,
  updated `2026-09-09`; source manuscript `PINNs_en.tex`)
- **Copyright**: Copyright © 2026 Omid Khosravi and Mehdi Tatari (retained by the authors under the
  terms of the license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is
  without warranties of any kind (see Section 5 of the CC BY 4.0 legal code,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2601_20978.lean`,
  `Papers/arxiv_2601_20978/*.lean`, and `Papers/arxiv_2601_20978/README.md`) is an AI-generated
  mathematical adaptation and translation of the definitions, analytical estimates, and benchmark
  problem formulations from `PINNs_en.tex` (`arXiv:2601.20978v2`) into Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes all mathematical formulations, analytical consistency and accuracy estimates, exact
characteristic solutions, filtering theorems, and benchmark initial-boundary value problems across
Sections 1–4 of `PINNs_en.tex` (`arXiv:2601.20978v2`), together with a compiling counterexample
and sharp characterization for the introductory source-term remark documented under
`## Formalization Notes` below. Empirical GPU training experiments (PyTorch Adam / L-BFGS
wall-clock timings, multi-seed averages in Tables 1–3, and solution/error plots in Figures 1–10,
summarized in Section 5) are outside Lean execution and are represented via their governing loss
functionals, error bounds, exact solutions, and concrete non-vacuity witnesses.

## Formalization Notes

The single note below refers to the compiled LaTeX source
`PINNs_en.tex` (`arXiv:2601.20978v2`). It is a minor, locally
repaired introductory remark (Case 1): we commit both a compiling counterexample theorem under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and the sharp general identity
along with all downstream results.

1. **Characteristic constancy with a nonzero source term (`PINNs_en.tex:92-95`, `arXiv:2601.20978v2`)**:
   - **Source text**: Immediately after writing the general inhomogeneous advection equation
     $\partial_t u + \mathbf{a}(\mathbf{x}, t, u) \cdot \nabla u = f(\mathbf{x}, t)$
     (`\label{eq:advection}`, lines 92–94), line 95 states that *"The exact solution is constant
     along characteristic curves"*.
   - **Mathematical note**: Along a characteristic curve solving
     $d\mathbf{x}/dt = \mathbf{a}(\mathbf{x}, t, u(\mathbf{x}, t))$, the chain rule gives
     $du/dt = f(\mathbf{x}(t), t)$ (as stated explicitly in Section 2,
     line 112). Hence $u$ is constant along characteristics when the source term vanishes
     ($f \equiv 0$, as noted on line 124), whereas a nonzero source $f \neq 0$ produces
     non-constant evolution along characteristics (for example, $d = 1$, $\mathbf{a} \equiv 0$,
     $f \equiv 1$, $u(x, t) = t$ solves `\label{eq:advection}` everywhere on $\mathbb{R} \times \mathbb{R}$
     with characteristic $x(t) = 0$ yet $u(x(1), 1) = 1 \neq 0 = u(x(0), 0)$).
   - **Lean declarations ([`AdvectionProblem.lean`](Papers/arxiv_2601_20978/AdvectionProblem.lean))**: Counterexample
     `Papers.arxiv_2601_20978.advection_nonzero_source_not_const_along_characteristic`; sharp
     general characteristic ODE identity
     `Papers.arxiv_2601_20978.hasDerivAt_along_characteristicDim` ($du/dt = f(\mathbf{x}(t), t)$)
     and homogeneous constancy
     `Papers.arxiv_2601_20978.isClassicalAdvectionSolutionDim_const_along_characteristic`
     ($f \equiv 0$).

## Mathematical Summary & Section Mapping

| Paper Section (`PINNs_en.tex`, `v2`) | Lean Module | Key Formalized Results |
| :--- | :--- | :--- |
| Section 1: Introduction (lines 49–99) | [`AdvectionProblem.lean`](Papers/arxiv_2601_20978/AdvectionProblem.lean) | Multi-dimensional and 1D three-component PINN IBVP losses (`ibvpTotalLossOn`, `ibvpTotalLoss`, `isMinOn_ibvpTotalLoss_of_exact`), `d`-dimensional advection operator `advectionOpDim`, linearity criterion `IsLinearAdvectionVelocity`, characteristic ODE identity `hasDerivAt_along_characteristicDim`, homogeneous constancy & maximum principle with witness, Case-1 nonzero-source counterexample, discrete upwind CFL vs. Lax-Wendroff contrast, shared five-block IC `fivePlateauIC` |
| Section 2 (`\label{sec:char_loss}`, lines 101–169) & Section 3.1 (`\label{sec:adaptive_sampling}`, lines 175–192) | [`CharacteristicLoss.lean`](Papers/arxiv_2601_20978/CharacteristicLoss.lean) | Linear midpoint characteristic PDE loss (`linearCharPDELoss`), midpoint quadrature error `(M₃/24) h²`, `O(h²)` consistency (`linearCharResidual_error_le_sq`, `linearCharPDELoss_le_pow_four`), `f = 0` foot-error reduction, explicit Euler / RK2 / RK4 2D-rotation sharpness contrast (`linearCharResidual_rot2D_rk2_vs_euler_contrast`), nonlinear Euler characteristic PDE loss (`nonlinearCharPDELoss`) with `O(h)` consistency (`nonlinearCharResidual_error_le`), first-order Neumann forward-difference BC (`neumannForwardDiff_error_le`), jump & peak transport along characteristic homeomorphisms |
| Section 3.2 (`\label{sec:fourier}`, lines 193–212) | [`FourierTwoStage.lean`](Papers/arxiv_2601_20978/FourierTwoStage.lean) | General `d`-dimensional and 1D space-time Fourier feature maps (`spaceTimeFourierMap`, `advectionFourierMap`), Gaussian RBF unbiasedness (`integral_spaceTimeFourierKernel_gaussian`), spectral anti-monotonicity, `ContDiff` regularity, parametric two-stage Fourier-PINN models (`twoStageParamModelDim`, `twoStageParamModel`), canonical `NeuralNetwork.ANNChain.ZeroBias` & `IsGlorotUniformBoundedChain` + depth-2 `Real.tanh` witness, `twoStageIBVPLoss_descent`, coordinate-vs-global minimum witness |
| Section 3.2.2 (`\label{sec:adaptive_weighting}`, lines 213–219) & Section 4.2 (lines 320–355) | [`AdaptiveWeighting.lean`](Papers/arxiv_2601_20978/AdaptiveWeighting.lean) | Stage 1 adaptive IC and IC/BC loss weighting (`stage1AdaptiveLoss`, `stage1AdaptiveICBCLoss`, 20-fold `stage1AdaptiveICBCLoss_twenty_le`), Stage 2 gradient-norm (`gradientNormBalancedWeights`) and empirical NTK-trace (`empiricalNTK`, `ntkTraceBalancedWeights`) balancing with concrete witnesses, Section 4.2 1D multiblock exact solution (`multiblockInflowBC`, `multiblockExactSol` using five-block geometry from `proj_66b.png` and `PINNs_en.tex:326, 362-398` BC/snapshot times `t = 0.2, 0.5, 0.8`) |
| Section 3.3 (`\label{sec:median}`, lines 220–236; lines 252, 265, 330) | [`MedianFiltering.lean`](Papers/arxiv_2601_20978/MedianFiltering.lean) | `d`-dimensional odd-window `hypercubeMedian` and boundary-preserving `gridMedianFilter` with isolated-impulse removal, 1D `paperSpatialMedian`/`paperFinMedian` vs. `threePointMeanFilter` edge/impulse contrasts and `fivePlateauIC` spike MAE witness, 2D square-corner clipping theorem (`grid2DMedianFilter_clips_square_corner`), characteristic-masked `cornerPreserving2DMedianFilter` preserving corners while removing unmasked spikes, and `7 × 7` benchmark witness beating both raw and regular median in `L^∞` and `L^2` |
| Section 4.1 (lines 243–319), Section 4.3 (`\label{sec:gaussian_rotation}`, lines 404–441), Section 4.4 (lines 442–485) | [`Benchmarks2D3D.lean`](Papers/arxiv_2601_20978/Benchmarks2D3D.lean) | Section 4.1 2D rigid-body rotation (`rot2DFlow`, `rot2DExactSol`, exact homogeneous BC on `\partial([0, 2]²)`, classical interior/exterior PDE, tracked corner trajectories `rot2DCorners`), Section 4.3 3D oblique-axis Gaussian rotation (`rot3DFlow`, `gauss3DExactSol`, `ContDiff ℝ ⊤`, global PDE satisfaction, `≤ exp (-20)` boundary decay), Section 4.4 3D nonlinear manufactured solution (`nonlin3DExactSol`, verbatim source `nonlin3DSource`, `ContDiff ℝ ⊤`, global PDE satisfaction, `≤ exp (-36.1)` boundary decay) |

## Verification

From the repository root, the full formalization builds and passes all lint, module-system, axiom,
and static checks:

- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2601_20978'`
