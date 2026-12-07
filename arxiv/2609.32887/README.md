# Formalization of `arxiv-2609.32887`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Root module**: `Papers.arxiv_2609_32887` (`Papers/arxiv-2609.32887.lean`)
**Namespace**: `Papers.arxiv_2609_32887`

---

## Formalization Notes

### 1. Sign Discrepancy in the ReLU Slope-Limiter Decomposition (Theorem 3)

1. **Exact source location**:
   `main.tex` (`arXiv:2609.32887`), Section 2.2.2, Theorem 3 (lines 796–822, specifically line 800 `$s = s_1 - s_3 : \mathbb{R}^2 \to \mathbb{R}$`), together with its proof in Quadrant III (lines 898–904, specifically line 900 `$s_3(a,b) = -s_1(-a,-b) = -s(-a,-b) = -s(a,b)$` and line 903 `$s_1(a,b) - s_3(a,b) = s(a,b)$`).

2. **Mathematical explanation & concrete counterexample**:
   Theorem 3 defines the positive-quadrant ReLU subnetwork
   $$
   s_1(a, b) = m_0\,\mathrm{ReLU}(a) + \sum_{k=1}^{n-1} (m_k - m_{k-1})\,\mathrm{ReLU}\!\bigl((1 - x_k)\,\mathrm{ReLU}(a) - x_k\,\mathrm{ReLU}(b)\bigr)
   $$
   and the negative-quadrant ReLU subnetwork $s_3(a, b) = -s_1(-a, -b)$ (line 815). In the proof for Quadrant III ($a < 0$ and $b < 0$, lines 898–901), substituting $(-a, -b) \in (0, \infty)^2$ into $s_1(-a, -b) = s(-a, -b)$ is followed by writing $-s(-a, -b) = -s(a, b)$. However, the reconstructed slope
   $$
   s(a, b) = (a + b)\,\Phi\!\left(\frac{a}{a + b}\right)
   $$
   (Eq. (5), line 205) is **odd** rather than even (`reconstructedSlope_neg`):
   $$
   s(-a, -b) = (-a - b)\,\Phi\!\left(\frac{-a}{-a - b}\right) = -(a + b)\,\Phi\!\left(\frac{a}{a + b}\right) = -s(a, b).
   $$
   Consequently, for $a < 0$ and $b < 0$, one has $s_1(a, b) = 0$ and $s_3(a, b) = -s_1(-a, -b) = -(-s(a, b)) = s(a, b)$, so the stated difference $s_1(a, b) - s_3(a, b) = -s(a, b)$ has the opposite sign from $s(a, b)$ whenever $s(a, b) \ne 0$.

   Concretely, for the classical two-interval Minmod limiter (`minmodNodes2 = ![0, 1/2, 1]`, `minmodSlopes2 = ![1, -1]`, satisfying $0 = x_0 < x_1 < x_2 = 1$ and $\Phi(0) = \Phi(1) = 0$ with `Continuous (piecewiseLinearLimiter minmodNodes2 minmodSlopes2)`) evaluated at $(a, b) = (-1, -1) \in T_{-0}$:
   - $s(-1, -1) = (-2)\,\Phi(1/2) = (-2)\cdot(1/2) = -1$,
   - $s_1(-1, -1) = 0$ and $s_3(-1, -1) = -s_1(1, 1) = -1$,
   - hence $s_1(-1, -1) - s_3(-1, -1) = 0 - (-1) = +1 \ne -1 = s(-1, -1)$.

   Later in the paper — in the caption of Figure 5 (line 1008) and at the start of Section 2.3 (line 1013) — the paper uses the addition formula $s = s_1 + s_3$.

3. **Compiling Lean disproof satisfying all original hypotheses**:
   `Papers.arxiv_2609_32887.limiterSubNet_sub_counterexample` in `Papers/arxiv_2609_32887/PiecewiseLimiter.lean` verifies `minmodNodes2 0 = 0`, `minmodNodes2 (Fin.last 2) = 1`, `StrictMono minmodNodes2`, `Continuous (piecewiseLinearLimiter minmodNodes2 minmodSlopes2)`, and `((-1 : ℝ), (-1 : ℝ)) ∈ negLimiterCone minmodNodes2 0`, and proves:
   ```lean
   limiterSubNetPos minmodNodes2 minmodSlopes2 (-1) (-1) -
     limiterSubNetNeg minmodNodes2 minmodSlopes2 (-1) (-1) ≠
     reconstructedSlope (piecewiseLinearLimiter minmodNodes2 minmodSlopes2) (-1) (-1)
   ```

4. **Sharp amended Lean theorem**:
   `Papers.arxiv_2609_32887.limiterSubNetPos_add_limiterSubNetNeg_eq_reconstructedSlope` in `Papers/arxiv_2609_32887/PiecewiseLimiter.lean` proves that for every strictly increasing breakpoint partition $0 = x_0 < x_1 < \dots < x_{n+1} = 1$ with continuous piecewise-linear limiter $\Phi$, the sum $s_1(a, b) + s_3(a, b)$ equals $s(a, b)$ across all four quadrants of $\mathbb{R}^2$:
   ```lean
   theorem limiterSubNetPos_add_limiterSubNetNeg_eq_reconstructedSlope {n : ℕ}
       {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 0) (hxn : x (Fin.last (n + 1)) = 1) (hmono : StrictMono x)
       {m : Fin (n + 1) → ℝ} (hcont : Continuous (piecewiseLinearLimiter x m)) (a b : ℝ) :
       limiterSubNetPos x m a b + limiterSubNetNeg x m a b =
         reconstructedSlope (piecewiseLinearLimiter x m) a b
   ```

### 2. Generalizations of Convex Flux Assumptions (Propositions 1–2)

Assumptions `(A1)` and `(A2)` in the convex ReLU flux representations (`NeuralGodunovFlux.lean`) admit clean generalizations from strict convexity to `ConvexOn ℝ Set.univ f` and from `f(0) = 0` to arbitrary vertical offsets in the unsimplified `max` form, while `(A2)` is genuinely required for Quadrant II vanishing (`godunovFlux f uL uR = 0`).

## Source & Attribution

- **Title**: *Neural Network-Assisted Refinement of Traditional Schemes for One-Dimensional Scalar Conservation Laws*
- **Author(s)**: Imre Fekete, Ferenc Izsák, Vendel P. Kupás
- **Copyright**: Copyright © 2026 Imre Fekete, Ferenc Izsák, Vendel P. Kupás (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.32887v1 (`arXiv:2609.32887v1`, `main.tex`); DOI: https://doi.org/10.1007/s10444-026-10357-w (*Advances in Computational Mathematics*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Canonical Shared Carriers

Built on `Mathlib`, `TauCeti` (`TauCeti.PDE.burgersFlux`), and `PaperLib` (`PaperLib.Analysis.PDE.PeriodicBurgers`, `PaperLib.Analysis.PDE.ConservationLaw`, `PaperLib.NumericalAnalysis.FiniteVolume.GodunovFlux`, `PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter`, `PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs`, `PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting`, and `PaperLib.NumericalAnalysis.NeuralNetwork.Operations`).

---

## Module Overview

All declarations live in `namespace Papers.arxiv_2609_32887`:

1. **`GodunovClosedForm.lean`** (*Section 1.1.1, Eq. (3), and Section 2.2.1*):
   - Algebraic closed-form theorems for Osher's variational Godunov flux `NumericalAnalysis.FiniteVolume.godunovFlux` on `ℝ → ℝ`: compact attainment, orientation-negation duality `godunovFlux_neg_swap`, two-point monotonicity, $K$-Lipschitz continuity in both states, upwind reductions on monotone/antitone intervals, the exact convex closed form `godunovFlux_eq_max_of_convexOn_isMinOn` (and even specialization `godunovFlux_eq_max_of_convexOn_even`), the concave dual closed form `godunovFlux_eq_min_of_concaveOn_isMaxOn`, physical specializations to inviscid Burgers (`godunovFlux_burgers`) and Lighthill–Whitham–Richards (`godunovFlux_lwr`), and the smooth non-convex double-well sharpness witness `godunovFlux_doubleWell_counterexample`.

2. **`CharacteristicsNewton.lean`** (*Appendix A, Eq. (18), and Section 2.4 initial profiles*):
   - Implicit characteristic residual `conservationCharResidual` / `burgersCharResidual`, exact derivative, and Newton update `burgersNewtonStep` (`burgersNewtonStep_eq_sub_div_deriv`, `burgersNewtonStep_fixedPoint_iff`).
   - Pre-breaking characteristic bijectivity `bijective_charMap_prebreaking` and classical Burgers root equivalence `eq_burgersClassicalSol_iff_implicit` built on `PaperLib.Analysis.PDE.PeriodicBurgers`.
   - Trigonometric training family `trigInitProfile r₂ r₃ x = r₃ sin(π x + r₂)` with spatial period $2$, zero mean on $[-1, 1]$, minimum slope $-\pi r_3$, critical breaking time $1 / (\pi \cdot 0.62) \in (7 / 16, 11 / 16)$ separating smooth pre-breaking evolution at $t = 7 / 16$ from post-breaking characteristic crossing at $t = 11 / 16$, odd symmetry about `trigShockCenter`, and stationary Rankine–Hugoniot strict Lax shock structure `isStrictLaxShock_burgersFlux_stationary`.
   - Riemann (`riemannInitProfile`) and continuous piecewise-linear (`piecewiseLinearInitProfile`) training initial profiles.

3. **`PiecewiseLimiter.lean`** (*Sections 1.1.1, 2.2.2, and 2.4.5*):
   - General $(n+1)$-piece slope limiters `piecewiseLinearLimiter` on strictly increasing breakpoint partitions $0 = x_0 < x_1 < \dots < x_{n+1} = 1$, nodal accumulation `limiterNodeVal`, and the necessary and sufficient continuity criterion `continuous_piecewiseLinearLimiter_iff` ($\Phi(1) = 0$).
   - Reconstructed slope `reconstructedSlope` (Eq. (5)), quadrant cone partitions `posLimiterCone` ($T_k$) and `negLimiterCone` ($T_{-k}$), and cone-wise linearity `reconstructedSlope_piecewiseLinearLimiter_of_mem_cone`.
   - ReLU subnetworks `limiterSubNetPos` ($s_1$) and `limiterSubNetNeg` ($s_3$), the compiling disproof `limiterSubNet_sub_counterexample` of the unedited subtraction formula $s_1 - s_3 = s$, the sharp repaired four-quadrant theorem `limiterSubNetPos_add_limiterSubNetNeg_eq_reconstructedSlope` ($s_1 + s_3 = s$), and its exact realization `realize_limiterSlopeANN_eq_reconstructedSlope` by the depth-3 feedforward network `limiterSlopeANN : NeuralNetwork.ANN`.
   - Linear-algebraic dimension `finrank_ker_terminalNodeValLinearMap_paperLimiterNodes = 5` on the paper's 7-node grid `paperLimiterNodes = ![0, 1/4, 1/3, 1/2, 2/3, 3/4, 1]`, plus exact continuous realizations and symmetry identities $\Phi(1 - r) = \Phi(r)$ for Minmod (`paperMinmodSlopes`), Monotonized Central (`paperMCSlopes`), and Superbee (`paperSuperbeeSlopes`).

4. **`NeuralGodunovFlux.lean`** (*Sections 2.2.1, 2.4.1, 2.4.4, and 2.4.5*):
   - Proposition 1: `godunovFlux_eq_neuralGodunovFluxGen` for general convex fluxes attaining a global minimum at $u_{\min}$, realized by the 2-layer, 12-parameter network `godunovGenPreFluxANN` (`paramCount_godunovGenPreFluxANN`), plus sharpness of `(A11)` on `Real.exp` (`exp_strictConvex_no_minimizer_counterexample`).
   - Proposition 2 (Eq. (8)): `godunovFlux_eq_neuralMatrixFlux_godunovSignMatrix` for convex even fluxes via the 4-parameter matrix $A_{\mathrm{sign}} = \begin{psmallmatrix} 1 & 0 \\ 0 & -1 \end{psmallmatrix}$ on `Matrix (Fin 2) (Fin 2) ℝ`, all four quadrant reductions under $f(0) = 0$, and sharpness of evenness `(A3)` (`asymmetricQuadFlux_counterexample`).
   - Inviscid Burgers (`TauCeti.PDE.burgersFlux`) matrix identifiability: `neuralMatrixFlux_burgersFlux_eq_godunovFlux_iff` characterizes the exact global minimizers over all $A \in \mathbb{R}^{2 \times 2}$ as `{godunovSignMatrix, godunovSignMatrixSwap}` (collapsing uniquely to `godunovSignMatrix` under $A_{0,0} > 0$), while the paper's initial matrix `paperInitMatrixA₀` ($A_0 = \begin{psmallmatrix} 0.7 & 0.3 \\ -0.3 & -0.7 \end{psmallmatrix}$) satisfies `‖paperInitMatrixA₀ - godunovSignMatrix‖ = 3 / 5` under `Matrix.Norms.Frobenius`.
   - Concave dual representation `neuralGodunovFluxConcave` (`godunovFlux_eq_neuralGodunovFluxConcave`), 12-parameter `concavePreFluxANN`, `lwrSignMatrix`, and physical closed forms for `lwrFlux` ($u - u^2$, $u_{\max} = 1/2$) and `greenshieldsFlux` ($u - u^2 / 4$, $u_{\max} = 2$).

5. **`ConservativeSchemeLoss.lean`** (*Sections 1.1, 2.1, 2.2.2, 2.4.1–2.4.5*):
   - Non-uniform conservative step `nonuniformConservativeStep` (Eq. (2)) and uniform general-stencil step `generalFVStep` iterated via `fvDeepMarch`, with unconditional cell-sum and periodic discrete mass conservation (`sum_Icc_fvDeepMarch_periodic`).
   - MUSCL cell-edge reconstructions `limiterLeftEdge` and `limiterRightEdge` (Eq. (4)), complete four-quadrant closed forms for MC and Superbee, affine exactness ($\Phi(1/2) = 1/2$), and the Sweby TVD region `IsSwebyTVDLimiter` (`0 ≤ Φ_MM ≤ Φ_MC ≤ Φ_SB ≤ swebyUpperEnvelope`).
   - Sharp-CFL ($\lambda K \le 1$) local-Lipschitz Godunov 3-point monotonicity, $N$-step $[m, M]$ invariant-domain preservation, and $N$-step Harten TVD bound `discreteTotalVariation_iterate_conservativeFVStep_godunovFlux_le`.
   - Finite-grid total-variation `Seminorm` `finiteGridTVSeminorm` on `EuclideanSpace ℝ (Fin N)`, the TV-regularized Euclidean $L^2$ training loss `tvRegularizedLoss` (Eq. (16)), unique global-minimizer faithfulness `tvRegularizedLoss_eq_zero_iff`, the 5-epoch relative stopping rule `SatisfiesFiveEpochStop` / `firstStoppingEpoch`, and unrolled 64-step layer-depth identities (`godunovUnrolledLayerCount 64 = 384`, `reconstructionUnrolledLayerCount 64 = 832`).

6. **`MergedReconstructionNN.lean`** (*Section 2.3 and end-to-end benchmark synthesis*):
   - Single-cell (`cellEdgeReconANN`) and 4-cell interface (`interfaceReconANN`) reconstruction `ANN`s composed with the symmetric, general convex, and concave pre-flux blocks into `mergedReconMatrixPreFluxANN`, `mergedReconGenPreFluxANN`, and `mergedReconConcavePreFluxANN`.
   - Architectural periodic discrete mass conservation for arbitrary network weights and exact $N$-step `fvDeepMarch` equivalence to classical second-order MUSCL-Godunov (`musclGodunovInterfaceFlux`), with zero-slope ($m = 0$) collapse to first-order Godunov.
   - Zhang–Shu convex-decomposition theorem (`generalFVStep_musclGodunov_zhangShu_decomp` and `fvDeepMarch_musclGodunovInterfaceFlux_mem_Icc`) establishing $N$-step $[a, b]$ invariant-domain preservation for all Sweby TVD piecewise-linear limiters under the half-CFL bound $\lambda K \le 1 / 2$ (covering all experimental CFL ratios $\{0.5, 0.25, 0.125\}$).
   - Assumption-free end-to-end synthesis theorems `burgers_neural_conservation_end_to_end_synthesis` and `traffic_flow_neural_end_to_end_synthesis` jointly instantiating all PDE, neural representation, matrix identifiability, conservation, stability, and loss properties on the concrete 128-cell periodic Burgers and LWR / Greenshields benchmarks.

---
