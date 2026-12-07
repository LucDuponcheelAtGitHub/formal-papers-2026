# On the Complexity of Finding Stationary Points in Stochastic $(L_0, L_1)$-Smooth Nonconvex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yanpeng Liang and Luo Luo, *On the Complexity of Finding Stationary Points in Stochastic $(L_0, L_1)$-Smooth Nonconvex Optimization* (`arXiv:2610.21692v1`).

## Formalization Notes

- **Paper**: Yanpeng Liang and Luo Luo, *On the Complexity of Finding Stationary Points in Stochastic $(L_0, L_1)$-Smooth Nonconvex Optimization*, `arXiv:2610.21692v1` (`math.OC`, 2026), https://arxiv.org/abs/2610.21692.
- **Axiomatic Scope**: All definitions, lemmas, theorems, corollaries, adjusted formulations, and counterexamples in `Papers.arxiv_2610_21692` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Unlabelled Remark 3 Following Lemma 3.3 (`main.tex:369-372`)

#### Source Claim
In Section 3 (`main.tex:369-372`), immediately after Lemma 3.3, Remark 3 (unlabelled) states that the curvature inequality of Lemma 3.3,
$$\|\nabla^2 H_{U,\mu}(x)\| \le 240\left(\|\nabla H_{U,\mu}(x)\| + \mu \log \frac{1}{\mu}\right),$$
indicates that the compressed regularized objective
$$H_{U,\mu}(x) = \bar f_T\!\left(U^\top \rho_R(x)\right) + \frac{\mu}{2}\|x\|^2, \qquad R = \frac{1000\sqrt{T}}{\mu}, \quad \mu \in \left(0, \frac{1}{100}\right], \quad U \in \mathrm{St}(d, T),$$
defined in Section 3 (`main.tex:330-334`) is locally $(\mu \log(1 / \mu), 300)$-smooth.

#### Statement Discrepancy and Genuine-Carrier Counterexample
Every locally $(L_0, L_1)$-smooth function $f : \mathbb{R}^d \to \mathbb{R}$ that is twice differentiable at $x$ satisfies $\|\nabla^2 f(x)\| \le L_0 + L_1 \|\nabla f(x)\|$ (`Papers.arxiv_2610_21692.norm_fderiv_gradient_le_of_isLocalL0L1Smooth`), and in particular $\|\nabla^2 f(x_\star)\| \le L_0$ at any critical point $\nabla f(x_\star) = 0$ regardless of $L_1$.

Under the standing assumptions $d = T = 1$, $U = I_1 \in \mathrm{St}(1, 1)$, and $\mu = \mathrm{e}^{-6} \in (0, 10^{-2}]$, the smooth function $H_{I_1, \mathrm{e}^{-6}} : \mathbb{R}^1 \to \mathbb{R}$ admits a critical point $x_\star \in [3, 4]$ with $\nabla H_{I_1, \mathrm{e}^{-6}}(x_\star) = 0$ at which the contribution $-(\alpha(x_\star))^6 \phi''(\rho_R(x_\star)) + \mu$ exceeds $6 \mathrm{e}^{-6} = \mu \log(1 / \mu)$:
$$\|\nabla^2 H_{I_1, \mathrm{e}^{-6}}(x_\star)\| > \mu \log \frac{1}{\mu}.$$
Consequently, $H_{I_1, \mathrm{e}^{-6}}$ is not locally $(\mu \log(1 / \mu), L_1)$-smooth for any $L_1 \in \mathbb{R}$, and in particular not for $L_1 = 300$. This counterexample is formalized on the canonical Euclidean and Stiefel carriers in `Papers/arxiv_2610_21692/GlobalHard.lean`:
- `Papers.arxiv_2610_21692.exists_globalHard_not_isLocalL0L1Smooth_mu_log`
- `Papers.arxiv_2610_21692.not_isLocalL0L1Smooth_three_hundred_globalHard`

#### Adjusted formulation and Downstream Independence
Applying the Grönwall Hessian criterion (`Optimization.isLocalL0L1Smooth_of_norm_fderiv_gradient_le`) directly to the curvature inequality of Lemma 3.3 establishes that for all $1 \le T$, $d \ge T$, $U \in \mathrm{St}(d, T)$, and $\mu \in (0, 10^{-2}]$, the function $H_{U,\mu}$ is locally $(480 \mu \log(1 / \mu), 480)$-smooth (`Papers.arxiv_2610_21692.isLocalL0L1Smooth_globalHard`).

No numbered lemma, theorem, or corollary in `arXiv:2610.21692v1` is affected: the proof of Lemma 3.4 (Appendix A.6, `main.tex:1589-1661`) derives local $(L_0, L_1)$-smoothness of the scaled hard objective $f_U(x) = a H_{U,\mu}(x / b)$ directly from the curvature inequality of Lemma 3.3 using $b = 480 / L_1$ rather than invoking Remark 3.

## Source & Attribution

- **Title**: *On the Complexity of Finding Stationary Points in Stochastic $(L_0, L_1)$-Smooth Nonconvex Optimization*
- **Author(s)**: Yanpeng Liang, Luo Luo
- **Copyright**: Copyright © 2026 Yanpeng Liang, Luo Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21692 (`arXiv:2610.21692v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, algorithm, lemma, theorem, corollary, remark, and appendix argument of `arXiv:2610.21692v1`—including the $(L_0, 0)$-smooth heavy-tailed $p$-BCM lower complexity bound invoked in the proof of Corollary 4.6—is formalized in `namespace Papers.arxiv_2610_21692` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without external axioms or unproved conjecture hypotheses.

The formalization establishes the matching lower and upper distributional stochastic first-order oracle (SFO) complexity rate
$$\Theta\!\left(\left(\frac{\sigma^{\frac{p}{p-1}}}{\varepsilon^{\frac{p}{p-1}}} + 1\right)\left(\frac{L_0 \Delta}{\varepsilon^2} + \frac{L_1 \Delta}{\varepsilon}\right)\right)$$
for finding expected $\varepsilon$-stationary points ($\mathbb{E}[\|\nabla f(\hat{x})\|] \le \varepsilon$) of locally $(L_0, L_1)$-smooth nonconvex objectives with initial optimality gap $\Delta > 0$ under unbiased gradient estimators with $p$-th central moment bounded by $\sigma^p$ ($p \in (1, 2]$, $\sigma \ge 0$).

## Module Map

### Paper Modules (`Papers/arxiv_2610_21692/`)

- `Papers/arxiv_2610_21692/ProblemSetting.lean`: Section 2 — vector coordinate support `vecSupp`, $(L_0, L_1)$-smooth bounded-gap function class `funcClass`, distributional $(p, \sigma)$-BCM problem instances `DistributionalSFO`, finite-horizon rollout law `rolloutMeasure` and query evaluation `rolloutQuery`, extended-nonnegative Lebesgue-integral stationarity `AchievesStationarity`, per-instance complexity `algComplexity`, dimension-fixed complexity `distComplexityDim`, dimension-free distributional complexity `distComplexity`, monotonicity, and minimax hard-instance extraction.
- `Papers/arxiv_2610_21692/Components.lean`: Section 3 & Appendices A.1–A.2, A.7, B.1 — quintic spline `gateSpline`, shifted gate `gatePsi`, hyperbolic potential `gatePhi`, range/derivative/paired bounds (Lemmas 3.1 and A.1), flat-top cutoff `maskChi` (Lemma B.1), tail product `maskTheta` ($\|\nabla \Theta_i(y)\| \le 120$, Lemma B.2), and proof that the classical Gaussian cumulative component fails local $(0, L_1)$-smoothness for every $L_1 \in \mathbb{R}$ (Appendix A.7).
- `Papers/arxiv_2610_21692/HardChain.lean`: Section 3 & Appendix A.3 — deterministic zero-chain summands `hardChainTerm` ($A_i$) and objective `hardChain` ($\bar f_T$), exact optimality gap $2T - 1$, uniform bounds $\|\nabla \bar f_T(y)\| \le 9\sqrt{T}$ and $\|\nabla^2 \bar f_T(y)\| \le 58$, unfinished-coordinate gradient certificate $\ge 2/5$, self-bounding Hessian $\|\nabla^2 \bar f_T(y)\| \le 160\|\nabla \bar f_T(y)\|$, coordinate-progress bound (Lemma 3.2), and local $(0, 320)$-smoothness (Remark 2 following Lemma 3.2).
- `Papers/arxiv_2610_21692/GlobalHard.lean`: Section 3 & Appendices A.4–A.6 — soft radial compression bounds (Lemma A.2), compressed regularized objective `globalHard` ($H_{U,\mu}$) and its optimality-gap, gradient, and curvature bounds (Lemma 3.3), local $(480 \mu \log(1/\mu), 480)$-smoothness adjustment and critical-point counterexample for Remark 3 (unlabelled, `main.tex:369-372`, following Lemma 3.3), and calibrated $(L_0, L_1)$-smooth (`hardScaledObj`, Lemma 3.4) and $(L_0, 0)$-smooth (`smoothScaledObj`) rescalings.
- `Papers/arxiv_2610_21692/InformationHiding.lean`: Section 4 & Appendix B.1 — Bernoulli($q$) distribution `bernoulliMeasure` and multiplier `bernoulliFactor`, probabilistic zero-chain characterization (Definition 4.1), tail-masked sum `maskingQ` ($Q_T$) with $\|\nabla Q_T(y)\| \le 249$, stochastic zero-chain `stochChain` ($\bar F_T$) and `stochChainGrad`, one-step masking (Lemma B.3), and probability-$q$ zero-chain and unbiasedness properties (Lemma 4.2).
- `Papers/arxiv_2610_21692/RandomizedHardness.lean`: Section 4 & Appendices B.2–B.3 — scaled stochastic objective `scaledStochObj` and oracle `scaledStochOracle` (`hardStochObj`, `hardStochOracle`), calibrated Bernoulli revelation probability `revelationProb`, $(p, \sigma)$-BCM oracle validity (Lemma 4.3), Stiefel-uniform `DistributionalSFO` constructions (`hardDistSFO`, `smoothDistSFO`), and high-probability randomized trajectory hardness (Lemma 4.4).
- `Papers/arxiv_2610_21692/UpperBound.lean`: Section 5 & Appendix C — local quadratic descent (Lemma C.1), smoothed normalization alignment (Lemma C.2), heavy-tailed $p$-BCM mini-batch deviation bound (Lemma C.3), calibrated $\varepsilon$-stationarity of Smoothed Mini-Batch Normalized SGD (Algorithm 1 and Theorem 5.1), embedding into `RandFirstOrderAlg`, and minimax upper complexity bounds `distComplexityDim_le_nsgd` and `distComplexity_le_nsgd`.
- `Papers/arxiv_2610_21692/LowerBound.lean`: Section 4 & Appendices B.4–B.5 — $L_1$-dependent minimax lower bound `L1_distComplexity_lower_bound` (Theorem 4.5), standard $(L_0, 0)$-smooth $p$-BCM lower bound `smooth_distComplexity_lower_bound`, joint $(L_0, L_1)$-smooth lower bound `joint_distComplexity_lower_bound` (Corollary 4.6), deterministic $\sigma = 0$ specialization, two-sided minimax tightness `minimax_distComplexity_tight`, and intended-domain non-vacuity witness `exists_joint_minimax_witness`.
- `Papers/arxiv_2610_21692.lean`: top-level umbrella module re-exporting all eight paper modules.

### Shared Foundation Modules (`PaperLib/`)

- `PaperLib.Probability.Concentration.MiniBatch`: Hilbert-space Rademacher orthogonality, product-measure symmetrization, and $p$-BCM mini-batch concentration on real inner product spaces.
- `PaperLib.Optimization.FirstOrder.RelaxedSmoothness`: Hilbert-space local $(L_0, L_1)$-smoothness `Optimization.IsLocalL0L1Smooth`, regularity, geometric invariances, local quadratic descent `Optimization.IsLocalL0L1Smooth.apply_le_add_inner_add_div_norm_sq`, and finite-mean bounded-dissimilarity composition.
- `PaperLib.Optimization.FirstOrder.SmoothedNormalizedDescent`: radius/global specializations, uniform closed-ball boundedness, scaling invariance, Grönwall Hessian sufficient criteria, $\gamma$-smoothed normalization `Optimization.smoothedNormalize` with one-step descent, and hyperbolic/quartic separation witnesses.
- `PaperLib.Optimization.FirstOrder.NormalizedSGD`: $(p, \sigma)$-BCM oracles `Optimization.IsPBCMOracle`, Smoothed Mini-Batch Normalized SGD rollout `Optimization.smoothedMiniBatchNSGDIter`, ball confinement, Bochner integrability, and calibrated sample complexity.
- `PaperLib.MeasureTheory.Geometric.StiefelConcentration`: Stiefel manifold `Matrix.Stiefel` over `Matrix.stiefelMatrixSet`, uniform probability measure `Matrix.stiefelUniformMeasure` pushed forward from `MeasureTheory.orthogonalHaarProbMeasure`, sub-Gaussian MGF bounds, and conditional spherical cap concentration `Matrix.stiefelUniformMeasure_abs_inner_col_gt_le`.
- `PaperLib.Optimization.FirstOrder.ZeroChainExt`: coordinate progress `Optimization.coordProg`, prefix truncation `Optimization.coordTrunc`, soft radial compression `Optimization.radialCompression` and its first/second Fréchet derivative bounds, probabilistic zero-chains `Optimization.IsProbabilisticZeroChain`, universe-polymorphic randomized first-order algorithms `Optimization.RandFirstOrderAlg`, simulated zero-chain coupling, and Bernoulli Chernoff tail bounds.
