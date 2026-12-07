# Formalization of *On the integro-differential equation arising in the ruin problem for annuity payment models*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the integro-differential equation arising in the ruin problem for annuity payment models*
- **Author(s)**: Platon Promyslov
- **Copyright**: Copyright © 2026 Platon Promyslov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.01447v1 (`arXiv:2601.01447v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete Lean 4 formalization (proved under standard Lean axioms: `propext`, `Classical.choice`, and `Quot.sound`) of Platon Promyslov's paper `arXiv:2601.01447v1` (`Promyslov_IDE_04-01-2025_arXiv.tex`, submitted 2026-01-04).

The paper studies an insurance or venture company whose capital reserve $X^u_t$ starts at $u \ge 0$, pays pensions at constant rate $c > 0$, receives positive lump-sum jumps $\xi_i$ at Poisson times of intensity $\lambda > 0$ with jump-size distribution $F$ ($F(0) = 0$, $\mathbb{E}[\xi] < \infty$), and invests a fixed fraction $\kappa \ne 0$ of its reserve in a geometric Brownian motion $(a, \sigma)$ and $1 - \kappa$ at risk-free rate $r$:
$$dX_t = \big((a - r)\kappa + r\big) X_t\,dt + \kappa\sigma X_t\,dW_t + dP_t, \qquad X_0 = u.$$
When $\gamma := \frac{2((a - r)\kappa + r)}{\kappa^2 \sigma^2} > 1$, the formalization proves that the infinite-horizon survival probability $\Phi(u) = \mathbb{P}(\tau^u = \infty)$ belongs to $C([0, \infty)) \cap C^2((0, \infty))$, satisfies the second-order ruin integro-differential equation
$$\frac{1}{2}\kappa^2\sigma^2 u^2 \Phi''(u) + \big((a - r)\kappa + r\big) u \Phi'(u) = c\Phi'(u) - \lambda \int_0^\infty (\Phi(u + y) - \Phi(u))\,dF(y)$$
with boundary conditions $\Phi(0) = 0$ and $\Phi(\infty) = 1$, and satisfies the exact power-law tail asymptotic
$$\lim_{u \to \infty} u^{\gamma - 1}\Psi(u) = C > 0, \qquad C = \left((\gamma - 1)\int_0^\infty \hat{g}(y)\,dy\right)^{-1}.$$

## Module Map

All declarations live in `namespace Papers.arxiv_2601_01447` and are re-exported by [`Papers/arxiv-2601.01447.lean`](Papers/arxiv_2601_01447/).

| Module | Role |
| :--- | :--- |
| [`Model.lean`](Papers/arxiv_2601_01447/Model.lean) | Model parameters `AnnuityParams`, admissibility `IsValidAnnuityParams` and `IsValidJumpMeasure`, tail CDF $\bar{F}$, IDE operators (`SatisfiesRuinsIDE`, `SatisfiesReducedIDE`, `ideOpA`), Fubini integration-by-parts equivalence, weighted supremum operator bound, and integrating-factor reduction. |
| [`TailIDE.lean`](Papers/arxiv_2601_01447/TailIDE.lean) | Contraction-mapping existence, positivity, regularity, asymptotics $u^\gamma g^*(u) \to 1$, uniqueness on $[u_0, \infty)$ for $u_0 > \mu\mathbb{E}[\xi]$ and $\gamma > 0$, domain consistency across $u_0 \le u_1$, and $\kappa = 1$ specialization. |
| [`InteriorVolterra.lean`](Papers/arxiv_2601_01447/InteriorVolterra.lean) | Interior source function $H(u)$, Volterra forcing $f(u)$, Volterra kernel $K(u, y)$, $u \downarrow 0$ limit analysis ($H(0+) = \mu\int_{u_0}^\infty g^*(y)\bar{F}(y-)\,dy$, $f(0+) = H(0)/\alpha$, $K(0+, y) = \frac{\mu}{\alpha}\bar{F}(y-)$), and uniform kernel bound on $(0, u_0]$. |
| [`InteriorIDE.lean`](Papers/arxiv_2601_01447/InteriorIDE.lean) | Exponentially weighted Volterra contraction on $[0, u_0]$ when $\gamma > 1$, existence and positivity of $g_* \in C([0, u_0]) \cap C^1((0, u_0))$, and uniqueness on $(0, u_0]$. |
| [`GlobalReducedIDE.lean`](Papers/arxiv_2601_01447/GlobalReducedIDE.lean) | Gluing $g_*$ and $g^*$ at $u_0$ into the global classical solution $\hat{g} \in C([0, \infty)) \cap C^1((0, \infty))$ of the reduced IDE, integrability $\hat{g} \in L^1((0, \infty))$, positivity $\int_0^\infty \hat{g}(y)\,dy > 0$, and global uniqueness. |
| [`SurvivalCandidate.lean`](Papers/arxiv_2601_01447/SurvivalCandidate.lean) | Normalized antiderivative candidate $G(u) = \big(\int_0^\infty \hat{g}(s)\,ds\big)^{-1} \int_0^u \hat{g}(s)\,ds$, proof that $G \in C([0, \infty)) \cap C^2((0, \infty))$ solves the second-order ruin IDE with $G(0) = 0$ and $G(\infty) = 1$, and exact L'Hôpital tail asymptotic $\lim_{u \to \infty} u^{\gamma - 1}(1 - G(u)) = C$. |
| [`ReserveModel.lean`](Papers/arxiv_2601_01447/ReserveModel.lean) | Filtered stochastic reserve model carrier `ReserveModel`, admissibility `IsValidReserveModel`, stochastic exponential `discountBase`, jump-free reserve `reserveHat`, Cramér–Lundberg business process, capital reserve process `reserveProcess`, and continuous Itô SDE realizations. |
| [`CanonicalReserve.lean`](Papers/arxiv_2601_01447/CanonicalReserve.lean) | Non-vacuity construction `canonicalReserveModel` realizing `IsValidReserveModel p ν` on a product sample space of a Brownian motion and an independent marked Poisson point process for every valid `(p, ν)`. |
| [`RuinProbability.lean`](Papers/arxiv_2601_01447/RuinProbability.lean) | Jump arrival times `jumpTime`, ruin stopping time `ruinTime`, null-measurability, finite- and infinite-horizon survival/ruin probabilities $\Phi(u)$ and $\Psi(u)$, monotonicity, and proof of $\Phi(0+) = \Phi(0) = 0$. |
| [`StoppedDiffusion.lean`](Papers/arxiv_2601_01447/StoppedDiffusion.lean) | Shifted jump-free diffusion $Y^{s_0, x_0}_r$, its Itô SDE, and first passage time $\tau^{s_0, x_0}$. |
| [`RenewalBalance.lean`](Papers/arxiv_2601_01447/RenewalBalance.lean) | Dynkin/Itô generator expectation identity and exponential-clock single-jump renewal balance identity for $G(Y^{s_0, x_0}_{r \wedge \tau^{s_0, x_0}})$. |
| [`IteratedRenewal.lean`](Papers/arxiv_2601_01447/IteratedRenewal.lean) | Joint measurability, $N$-jump iterated renewal expansion $\sum_{n < N} \mathrm{iteratedTerm}_n + \mathrm{iteratedRemainder}_N = G(x_0)$, and factorial remainder decay. |
| [`DiscountExplosion.lean`](Papers/arxiv_2601_01447/DiscountExplosion.lean) | Almost-sure divergence $Z_t \to \infty$ as $t \to \infty$ when $\gamma > 1$. |
| [`PathExplosion.lean`](Papers/arxiv_2601_01447/PathExplosion.lean) | Almost-sure convergence $G(X^u_{T \wedge \tau^u}) \to \mathbf{1}_{\{\tau^u = \infty\}}$ as $T \to \infty$ for $u > 0$ and $\gamma > 1$. |
| [`FiniteJumpExpansion.lean`](Papers/arxiv_2601_01447/FiniteJumpExpansion.lean) | Pathwise evaluation `evalJumpChain` of $G(X^u_{T \wedge \tau^u})$ on finite atomic jump measures `jumpChainMeasure` and Lebesgue almost-everywhere ruin-time avoidance `ae_chainAvoidsHitting`. |
| [`JumpChainMeasurability.lean`](Papers/arxiv_2601_01447/JumpChainMeasurability.lean) | Iterated chain expectation `chainExpectation`, `[0, 1]` bounds, `[0, T]` path-congruence invariance, and joint measurability of `evalJumpChain` and `chainExpectation`. |
| [`StrongMarkovFactorization.lean`](Papers/arxiv_2601_01447/StrongMarkovFactorization.lean) | Strong Markov Brownian increment factorization `integral_evalJumpChain_eq_chainExpectation` along a strict jump chain and identification `iteratedTerm_eq_simplex_integral` with the simplex integral. |
| [`OrderedJumpChain.lean`](Papers/arxiv_2601_01447/OrderedJumpChain.lean) | Rescaled unit-interval path evaluation `pathToReal`, measurable point-measure enumeration `jumpCard`/`goodJumpPt` on `GoodJumpMeasure`, and sorted jump-chain evaluators `evalOrderedChain` and `evalConfig`. |
| [`PoissonChainConfig.lean`](Papers/arxiv_2601_01447/PoissonChainConfig.lean) | Joint measurability and full `finitePoissonLaw` support of `GoodConfigSet`, and pathwise identification of $G(X^u_{T \wedge \tau^u})$ with `evalConfig` on good configurations. |
| [`MartingaleVerification.lean`](Papers/arxiv_2601_01447/MartingaleVerification.lean) | Multi-jump conditioning and strong Markov Brownian factorization proving $\mathbb{E}[G(X^u_{T \wedge \tau^u})] = G(u)$ and $\Phi(u) = G(u)$. |
| [`MainTheorem.lean`](Papers/arxiv_2601_01447/MainTheorem.lean) | Top-level assembly of Theorem 1.1 (`main_theorem`, `main_theorem_asymptotic_constant`), non-vacuity instantiation `main_theorem_canonical_witness`, and genuine-carrier counterexamples for the four compiled source discrepancies documented in [Formalization Notes](#formalization-notes). |

## Source Correspondence

| Compiled Source Location (`arXiv:2601.01447v1`) | Primary Lean Declaration(s) |
| :--- | :--- |
| Section 1, eqs. (1)–(2) (lines 98–117) | `ReserveModel`, `IsValidReserveModel`, `discountBase`, `reserveHat`, `businessProcess`, `reserveProcess`, `discountBase_isItoProcess`, `reserveHat_isItoProcess` |
| Section 1, eq. (3) (lines 126–130) | `SatisfiesRuinsIDE` |
| Section 1, Theorem 1.1 (lines 139–144) & Section 3 (line 379) | `main_theorem`, `main_theorem_asymptotic_constant`, `main_theorem_canonical_witness` |
| Section 2, eqs. (4)–(7) (lines 157–189) | `AnnuityParams.gamma`, `AnnuityParams.alpha`, `AnnuityParams.mu`, `ideOpA`, `SatisfiesRuinsIDEAlt`, `SatisfiesReducedIDE`, `integral_sub_eq_integral_deriv_mul_tailCdf`, `satisfiesRuinsIDE_of_reducedIDE`, `abs_ideOpA_le` |
| Section 2, Remark 1 (lines 192–194) & Remark 2 (lines 238–241) | `gamma_eq_of_kappa_one`, `gamma_eq_beta_add_one`, `tailSolution_eq_of_le` |
| Section 2, Lemma 1 (lines 196–236) | `tailWeightedOp`, `contractingWith_tailWeightedOp`, `tailSolution`, `tailSolution_pos`, `tailSolution_asymptotic`, `tailSolution_satisfiesReducedIDE`, `tailSolution_unique` |
| Section 2, Lemma 2 (lines 244–326) | `interiorSourceH`, `volterraForcing`, `volterraKernel`, `interiorSolution`, `globalReducedSolution`, `globalReducedSolution_pos`, `globalReducedSolution_satisfiesReducedIDE`, `globalReducedSolution_integrableOn_Ioi`, `globalReducedSolution_unique` |
| Section 3, eq. (13) (lines 331–335) & line 379 | `survivalCandidate`, `survivalCandidate_satisfiesRuinsIDE`, `tendsto_survivalCandidate_atTop`, `tendsto_one_sub_survivalCandidate_asymptotic` |
| Section 3, Lemma 3 (lines 337–359) | `min_ruinTime_jumpTime_zero_eq`, `tendsto_infSurvivalProb_nhdsGT` |
| Section 3, Lemma 4 (lines 363–377) | `evalJumpChain`, `chainExpectation`, `integral_evalJumpChain_eq_chainExpectation`, `evalConfig`, `ae_goodConfigSet_finitePoissonLaw`, `integral_survivalCandidate_stopped_eq`, `survivalCandidate_eq_infSurvivalProb`, `one_sub_survivalCandidate_eq_infRuinProb` |

## Formalization Notes

### Source Notes & Errata (`arXiv:2601.01447v1`)

This document records minor typographical and intermediate-bound discrepancies found in the compiled LaTeX source (`Promyslov_IDE_04-01-2025_arXiv.tex`, submitted 2026-01-04) of Platon Promyslov, *"On the integro-differential equation arising in the ruin problem for annuity payment models"* (`arXiv:2601.01447v1`), together with formal repairs and genuine-carrier counterexamples in [`MainTheorem.lean`](Papers/arxiv_2601_01447/MainTheorem.lean).

### 1. Missing Factor of $2$ in the Definition of $\gamma$ in Theorem 1.1

- **Compiled location**: Section 1, Theorem 1.1, line 142.
- **Printed statement**:
  $$\gamma := \frac{(a - r)\kappa + r}{\kappa^2 \sigma^2} > 1.$$
- **Discrepancy**: Dividing the second-order ruin integro-differential equation (3) by $\frac{1}{2}\kappa^2\sigma^2$ in Section 2 (line 166) yields
  $$\gamma := \frac{2((a - r)\kappa + r)}{\kappa^2 \sigma^2},$$
  which is used throughout Sections 2–3 (including Remark 1 at line 193, where $\gamma = 2a/\sigma^2 = \beta + 1$ for $\kappa = 1$, and the tail decay exponent $-\gamma + 1$). Without the factor of $2$, the exponent $-\gamma + 1$ in Theorem 1.1 does not match the actual power-law tail rate.
- **Formalization & counterexample**: `AnnuityParams.gamma` uses the Section 2 formula `2 * ((p.a - p.r) * p.κ + p.r) / (p.κ ^ 2 * p.σ ^ 2)`. Theorem `erratum_line142_gamma_factor_two` in [`MainTheorem.lean`](Papers/arxiv_2601_01447/MainTheorem.lean) verifies on `standardAnnuityParams` that the unscaled ratio equals $2 \ne 4 = p.\gamma$, and exhibits the valid parameter tuple $(c, \kappa, a, r, \sigma, \lambda) = (1, 1, 3/4, 0, 1, 1)$ where $p.\gamma = 3/2 > 1$ while the unscaled ratio is $3/4 \le 1$.

### 2. Strict Positivity Claim $H(0) > 0$ for Compactly Supported Jump Sizes

- **Compiled location**: Section 2, proof of Lemma 2, equation (11), line 268.
- **Printed statement**:
  $$H(0) = \mu \int_{u_0}^\infty g^*(y)\overline{F}(y-)\,dy > 0.$$
- **Discrepancy**: For any jump-size distribution supported inside $(0, u_0]$ (for example, the Dirac point mass $\nu = \delta_1$ at jump size $1$ with $u_0 = \mu \mathbb{E}[\xi] + 1 = 3$), we have $\overline{F}(y-) = \nu([y, \infty)) = 0$ for every $y > u_0$, hence $H(0) = 0$. The subsequent proof of Lemma 2 only uses $H(0) \ge 0$ (while the Volterra forcing term $f(u)$ remains strictly positive on $(0, u_0]$ because $g^*(u_0) > 0$).
- **Formalization & counterexample**: Lemma `interiorSourceH_zero_eq_tailCdfLeft` in [`InteriorVolterra.lean`](Papers/arxiv_2601_01447/InteriorVolterra.lean) proves the exact integral identity with nonnegativity $H(0) \ge 0$, and theorem `erratum_line268_interiorSourceH_zero` in [`MainTheorem.lean`](Papers/arxiv_2601_01447/MainTheorem.lean) proves $H(0) = 0$ for `standardAnnuityParams`, $\nu = \delta_1$, and $u_0 = \mathrm{tailThreshold}\;p\;\delta_1 = 3$.

### 3. Intermediate Upper Bound on the Volterra Kernel $K(u, y)$

- **Compiled location**: Section 2, proof of Lemma 2, line 304.
- **Printed statement**: For all $u \in (0, u_0)$ and $y \ge u$,
  $$K(u, y) \le \mu \frac{1}{M(u)} \int_u^y e^{\alpha/t} t^{\gamma - 2}\,dt \le \frac{\mu}{\gamma - 1} y^{\gamma - 1} := h(y),$$
  where $M(u) = u^\gamma e^{\alpha/u}$.
- **Discrepancy**: Because $t \mapsto e^{\alpha/t}$ is decreasing rather than increasing for $\alpha > 0$, pulling $e^{\alpha/t}$ outside the integral over $[u, y]$ produces $e^{\alpha/u}$ (which cancels $e^{\alpha/u}$ in $M(u)$), leaving a factor $u^{-\gamma}$ in front of $\int_u^y t^{\gamma - 2}\,dt = \frac{y^{\gamma - 1} - u^{\gamma - 1}}{\gamma - 1}$. Dropping $u^{-\gamma}$ in the bound on line 304 fails when $u < 1$.
- **Formalization & counterexample**: Theorem `erratum_line304_volterraKernel_bound` in [`MainTheorem.lean`](Papers/arxiv_2601_01447/MainTheorem.lean) proves that for `standardAnnuityParams` ($\gamma = 4$, $\alpha = 2$, $\mu = 2$), $\nu = \delta_1$, $u = 1/4$, and $y = 1/2 \le u_0 = 3$, the printed right-hand side equals $1/12$, whereas $K(1/4, 1/2) \ge 8 e^{-4} > 8/81 > 1/12$. In [`InteriorVolterra.lean`](Papers/arxiv_2601_01447/InteriorVolterra.lean) and [`InteriorIDE.lean`](Papers/arxiv_2601_01447/InteriorIDE.lean), the Volterra contraction and boundedness of $g_*$ on $(0, u_0]$ are proved directly using an exponential weight $e^{-\beta(u_0 - u)}$ without relying on the misprinted bound.

### 4. Omitted Risky Allocation Factor $\kappa$ in the Auxiliary SDE for $Z_t$

- **Compiled location**: Section 3, proof of Lemma 3, line 343.
- **Printed statement**:
  $$dZ_t = Z_t \big( ((a - r)\kappa + r)\,dt + \sigma\,dW_t \big), \qquad Z_0 = 1.$$
- **Discrepancy**: Comparing with the capital reserve SDE (2) at line 116, the diffusion coefficient of the homogeneous geometric Brownian motion $Z_t$ is $\kappa\sigma\,dW_t$ rather than $\sigma\,dW_t$ (the two coincide only when $\kappa = 1$).
- **Formalization & counterexample**: `discountBase` in [`ReserveModel.lean`](Papers/arxiv_2601_01447/ReserveModel.lean) uses `p.vol = p.κ * p.σ`, and theorem `erratum_line343_discountBase_vol` in [`MainTheorem.lean`](Papers/arxiv_2601_01447/MainTheorem.lean) exhibits the valid parameter tuple $(c, \kappa, a, r, \sigma, \lambda) = (1, 2, 2, 0, 1, 1)$ ($\gamma = 2 > 1$) where $p.\mathrm{vol} = 2 \ne 1 = p.\sigma$.
