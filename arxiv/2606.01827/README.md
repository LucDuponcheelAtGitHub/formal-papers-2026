# Adaptive Sharpness-Aware Minimization with a Polyak-type Step size: A Theory-Grounded Scheduler

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dimitris Oikonomou** and **Nicolas Loizou**, *"Adaptive Sharpness-Aware Minimization with a Polyak-type Step size: A Theory-Grounded Scheduler"* (`arXiv:2606.01827v1`).

## Formalization Notes

The notes below record statement discrepancies in compiled claims of `arXiv:2606.01827v1`, together with compiling counterexamples on `EuclideanSpace ℝ (Fin d)` satisfying the paper's standing assumptions and the corresponding amended statements in Lean.

### 1. Convexity Requirement in the Descent-Lemma Characterization of $L$-Smoothness

- **Source location**: Appendix B.1, Definition B.2 (*$L$-smoothness*, Eqs. (9)–(10)).
- **Compiled statement**: For a differentiable function $f : \mathbb{R}^d \to \mathbb{R}$ and $L > 0$, Lipschitz continuity of the gradient $\|\nabla f(x) - \nabla f(y)\| \le L \|x - y\|$ for all $x, y \in \mathbb{R}^d$ (Eq. (9)) holds *if and only if* the one-sided quadratic upper bound
  $$f(x) \le f(y) + \langle \nabla f(y), x - y \rangle + \frac{L}{2}\|x - y\|^2 \qquad \forall x, y \in \mathbb{R}^d$$
  (Eq. (10)) holds.
- **Note**: Without convexity of $f$, the one-sided quadratic upper bound Eq. (10) controls only the upper curvature of $f$ ($\nabla^2 f(x) \preceq L I$) and allows arbitrarily negative curvature, so it does not imply $L$-Lipschitz continuity of $\nabla f$ even when $f$ is smooth, bounded below, and attains its global minimum ($X^* \neq \emptyset$). For example, on $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`), $f(x) = (1 - \cos x_0)^2$ is differentiable, bounded below by $0$ with $0 \in \arg\min f$, and satisfies Eq. (10) with $L = 9 / 4$ everywhere (since $f''(t) = \frac{9}{4} - 4(\cos t - \frac{1}{4})^2 \le \frac{9}{4}$), whereas $f''(\pi) = -4$ and $\|\nabla f(2\pi / 3) - \nabla f(\pi)\| = \frac{3\sqrt{3}}{2} > \frac{9}{4} \cdot \frac{\pi}{3} = L \|2\pi / 3 - \pi\|$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2606_01827.counterexample_smooth_descent_not_lipschitzGrad` (`Papers/arxiv_2606_01827/Counterexamples.lean`).
  - Forward implication (unconditional) and repaired equivalence (under convexity, via the Baillon–Haddad theorem): `Papers.arxiv_2606_01827.hasLipschitzGrad_grad_descent` and `Papers.arxiv_2606_01827.hasLipschitzGrad_grad_iff_descent_of_convexOn` (`Papers/arxiv_2606_01827/Basic.lean`).

### 2. Strict Upper Radius Condition $\rho < 1 / L$ (and $\rho < 1 / L_{\max}$) When Dividing by $(1 - L\rho)^2$ or $\alpha$

- **Source locations**:
  1. Section 3.1, Theorem 3.2 (restated as Theorem D.2 in Appendix D.1).
  2. Section 3.2, Theorem 3.5 (restated as Theorem D.5 in Appendix D.2), Corollary 3.7, and Theorem 3.8 (restated as Theorem D.6 in Appendix D.2).
- **Compiled statements**: While Propositions 2.1 and 2.2, Theorem 3.1, Corollary 3.6 (*Interpolation*), and Proposition D.4 remain valid at the boundary $\rho = 1 / L$ (respectively $\rho = 1 / L_{\max}$), Theorems 3.2, 3.5, and 3.8 and Corollary 3.7 also write $\rho \le 1 / L$ (respectively $\rho \le 1 / L_{\max}$) while dividing in their proofs and rate bounds by $(1 - L\rho)^2$ or $\alpha = (1 - L_{\max}\rho)^2 \min\{1 / (2 L_{\max}), \gamma_b\}$ (consistent with Remark 3.3, which restricts to $\rho \in [0, 1 / L)$).
- **Discrepancy at the boundary**:
  - At $\rho = 1 / L$ on the strongly convex $1$-smooth objective $f(x) = \frac{1}{2}\|x\|^2$ ($L = 1$, $x^* = 0$) starting from $x^0 = e_0 \neq 0$, every iterate has non-vanishing perturbed gradient $\|\nabla f(e^t)\| = 2 > 0$, yet the Polyak numerator vanishes identically ($\gamma_t = 0$), so $x^t = x^0$ for all $t \ge 0$, $f(\overline{x}^T) - f^* = 1 / 2$ does not converge to $0$ as $T \to \infty$, and the denominator $T(1 - L\rho)^2$ in Theorem 3.2 vanishes.
  - In Corollary 3.7 at $\rho = 1 / L_{\max}$, the step-size cap condition $\gamma_b \le \frac{1 - L_{\max}\rho}{2 L_{\max}(1 + L_{\max}\rho)} = 0$ is incompatible with the standing positivity requirement $\gamma_b > 0$ (Section 2.3 and Appendix D.2), and the neighborhood denominator $\mu(1 - L_{\max}\rho)^2$ vanishes.
  - In Theorems 3.5 and 3.8 at $\rho = 1 / L_{\max}$, $\alpha = 0$; on a two-component strongly convex $1$-smooth finite-sum objective ($L_0 = 1 / 2$, $L_1 = 1$, $L_{\max} = 1$, $\ell_S^* = 0$, $\sigma^2 > 0$, $\gamma_b = 1$) initialized at $x^0 = x^*$, the proofs divide the strictly positive variance term $(2\gamma_b - \alpha)\sigma^2 > 0$ by $\alpha = 0$, while the iterates step away from $x^*$ on the $L_0$-smooth mini-batch so $\mathbb{E}\|x^1 - x^*\|^2 > 0$ and $\mathbb{E}[f(\overline{x}^2) - f^*] > 0$.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2606_01827.counterexample_det_convex_boundary_rho`, `Papers.arxiv_2606_01827.counterexample_cor_constant_boundary_rho`, and `Papers.arxiv_2606_01827.counterexample_stoch_boundary_rho` (`Papers/arxiv_2606_01827/Counterexamples.lean`).
  - Amended theorems requiring $\rho < 1 / L$ (respectively $\rho < 1 / L_{\max}$): `Papers.arxiv_2606_01827.usamDetPolyak_convex_rate` (`Papers/arxiv_2606_01827/DeterministicConvergence.lean`), `Papers.arxiv_2606_01827.usamStochPolyak_stronglyConvex_rate`, `Papers.arxiv_2606_01827.usamStochPolyak_constant_rate`, `Papers.arxiv_2606_01827.usamStochConst_rate` (`Papers/arxiv_2606_01827/StochasticStronglyConvex.lean`), and `Papers.arxiv_2606_01827.usamStochPolyak_convex_avg_gap_rate`, `Papers.arxiv_2606_01827.usamStochPolyak_convex_rate` (`Papers/arxiv_2606_01827/StochasticConvex.lean`).

## Source & Attribution

- **Title**: *Adaptive Sharpness-Aware Minimization with a Polyak-type Step size: A Theory-Grounded Scheduler*
- **Author(s)**: Dimitris Oikonomou, Nicolas Loizou
- **Copyright**: Copyright © 2026 Dimitris Oikonomou, Nicolas Loizou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.01827 (`arXiv:2606.01827v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical definitions, auxiliary lemmas, propositions, theorems, corollaries, and analytical remarks of `arXiv:2606.01827v1` are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, and `Quot.sound`), with no external megatheorems or unproved hypotheses:

- **Carriers**: Objectives and iterates are formalized on complete real inner product spaces `{E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]` (specializing directly to `EuclideanSpace ℝ (Fin d)`), using `ConvexOn ℝ Set.univ`, `StrongConvexOn Set.univ μ`, `TauCeti.HasLipschitzGrad L f (∇ f)`, `TauCeti.polyakStepsize`, `TauCeti.spsStepsize`, `ProbabilityTheory.miniBatchAvg`, and i.i.d. uniform without-replacement mini-batch sampling via `MeasureTheory.Measure.uniformOfFinset`, `ProbabilityTheory.iIndepFun`, and `MeasureTheory.Measure.infinitePi`.
- **Formalized results**:
  - Section 1 (Eq. (2), (SAM), (USAM)): finite-sum and mini-batch empirical risk objectives, normalized SAM (`SAM`) and unnormalized SAM (`USAM`) operators, first-order Taylor inner maximization on the closed $\rho$-ball, and full-batch / zero-radius reductions.
  - Section 2 ((GD-PS), (SPS$_{\max}$), (Polyak Scheduler), (Stochastic Polyak Scheduler), Propositions 2.1 and 2.2, Table 2) and Appendix C (Propositions C.1 and C.2): variational derivation of the ReLU-safeguarded USAM Polyak step size, redundancy of the ReLU safeguard and step-size lower bound for $0 \le \rho_t \le 1 / L$, deterministic one-step descent and iterate distance monotonicity, and two-sided step-size bounds for the capped Stochastic Polyak Scheduler via mini-batch smoothness $L_{S_t} \le L_{\max}$.
  - Section 3.1 (Theorems 3.1, 3.2, and 3.4; Remark 3.3) and Appendix D.1 (Theorems D.1–D.3): deterministic linear convergence for $\mu$-strongly convex $L$-smooth objectives, $\mathcal{O}(1 / T)$ Cesàro convergence for convex $L$-smooth objectives (for $0 \le \rho < 1 / L$), strict monotonicity of both rate bounds with respect to $\rho$, and summable optimality gaps and vanishing gradients under decreasing radii $\rho_t \downarrow 0$.
  - Section 3.2 (Eq. (6), Theorem 3.5, Corollaries 3.6 and 3.7, Theorem 3.8) and Appendix D.2 (Proposition D.4, Theorems D.5 and D.6): probabilistic mini-batch expectation and variance-measure identities, expected one-step stochastic descent, linear convergence to a $\sigma^2$-neighborhood under strong convexity, exact linear convergence under interpolation ($\sigma^2 = 0$, both with finite cap $\gamma_b \ge 1 / (2 L_{\max})$ and uncapped $\gamma_b = \infty$), constant-step-size USAM specialization, $\mathcal{O}(1 / T)$ expected Cesàro suboptimality bound in the general convex setting, and full-batch deterministic recovery.
  - Section 4.3 (Stochastic Polyak Scheduler for normalized SAM): deterministic and stochastic ReLU-safeguarded Polyak schedulers for normalized SAM, convex one-step squared-distance bounds, and an explicit convex $1$-smooth witness showing that the normalized SAM Polyak numerator can become strictly negative even when $\rho \le 1 / L$.
  - Appendix B (Definitions B.1 and B.2; Lemmas B.3, B.4, B.6, B.7, and B.8; Remark B.5): first-order characterizations of convexity, strong convexity, and $L$-smoothness, quadratic growth / Polyak–Łojasiewicz / error bounds, and auxiliary convex-smooth USAM perturbation bounds.
- **Empirical sections outside theorem scope**: Numerical synthetic Ridge regression plots and deep-learning benchmark tables on CIFAR-10/100 with ResNet-20/32 (Sections 4.1–4.3 and Appendix E) and related-work survey prose (Appendix A) are empirical or expository and outside theorem scope. Minor boundary and convexity refinements documented with compiling counterexamples are recorded in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_01827.lean` | Top-level umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv_2606_01827/Basic.lean` | Appendix B.1 convexity, strong convexity, and $L$-smoothness equivalences and inequalities (Definitions B.1–B.2, Lemmas B.3–B.4), plus finite-sum and mini-batch objective smoothness (Eq. (2)). |
| `Papers/arxiv_2606_01827/PerturbationBounds.lean` | Classical Polyak / $\mathrm{SPS}_{\max}$ rules ((GD-PS), (SPS$_{\max}$)), `SAM` and `USAM` perturbation and step operators ((SAM), (USAM)), squared-distance expansions, and Appendix B.2 auxiliary lemmas (Lemmas B.6–B.8). |
| `Papers/arxiv_2606_01827/DeterministicStepsize.lean` | Deterministic USAM Polyak Scheduler ((Polyak Scheduler)), ReLU variational optimality, Cesàro averaging, step-size lower bound (Proposition 2.1 / C.1), and deterministic descent (Proposition 2.2 / C.2). |
| `Papers/arxiv_2606_01827/DeterministicConvergence.lean` | Deterministic strongly convex linear convergence (Theorem 3.1 / D.1), convex $\mathcal{O}(1 / T)$ Cesàro rate (Theorem 3.2 / D.2), radius monotonicity (Remark 3.3), and decreasing-radius convergence (Theorem 3.4 / D.3). |
| `Papers/arxiv_2606_01827/NormalizedSAM.lean` | Deterministic and stochastic ReLU-safeguarded Polyak schedulers for normalized `SAM` (Section 4.3, normalized SAM Stochastic Polyak Scheduler), one-step bounds, and negative-numerator witness. |
| `Papers/arxiv_2606_01827/StochasticStepsize.lean` | Capped and uncapped Stochastic Polyak Schedulers ((Stochastic Polyak Scheduler)), step-size bounds (Section 2.3), `usamAlpha`, `usamVarianceMeasure` (Eq. (6)), and pointwise / combinatorial mini-batch descent (Appendix D.2). |
| `Papers/arxiv_2606_01827/StochasticDescent.lean` | Finite-history measurability and integrability of random mini-batch trajectories and expected one-step stochastic descent (Proposition D.4). |
| `Papers/arxiv_2606_01827/StochasticStronglyConvex.lean` | Stochastic strongly convex linear convergence to a neighborhood (Theorem 3.5 / D.5), interpolation corollaries (Corollary 3.6), and constant-step-size specialization (Corollary 3.7). |
| `Papers/arxiv_2606_01827/StochasticConvex.lean` | Stochastic convex $\mathcal{O}(1 / T)$ convergence (Theorem 3.8 / D.6), convex interpolation and constant-step specializations, and full-batch deterministic recovery. |
| `Papers/arxiv_2606_01827/Counterexamples.lean` | Canonical `Measure.infinitePi` i.i.d. uniform mini-batch probability space, compiling counterexamples for the boundary and smoothness-equivalence notes in `## Formalization Notes`, and multi-dimensional (`EuclideanSpace ℝ (Fin 2)`) joint non-vacuity instantiations. |
