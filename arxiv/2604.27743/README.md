# Why Self-Supervised Encoders Want to Be Normal (`arXiv:2604.27743v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical definitions, propositions, theorems, corollaries, remarks,
analytical examples, and appendix derivations from Yuval Domb,
*"Why Self-Supervised Encoders Want to Be Normal"* (`arXiv:2604.27743v2`), proved in Lean under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: Why Self-Supervised Encoders Want to Be Normal
- **Author**: Yuval Domb
- **Copyright**: Copyright © 2026 Yuval Domb (retained under the Creative Commons Attribution 4.0
  International license).
- **Source**: `arXiv:2604.27743v2` (<https://arxiv.org/abs/2604.27743>).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original paper and this adaptation are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2604_27743/*.lean`)
  and its accompanying documentation (`README.md`) are an AI-generated formalization adapted from
  the source preprint, translating and formalizing the mathematical statements and proofs into
  Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Mathematical Overview

This formalization covers all mathematical sections (Sections 1–6) and all five appendices
(Appendices A–E) of `arXiv:2604.27743v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s. All declarations live strictly inside
`namespace Papers.arxiv_2604_27743`. Section 7 reports empirical neural-network training curves
(toy Dirichlet sweeps and FashionMNIST runs) rather than mathematical theorems.

1. **Information Bottleneck as Rate-Distortion on the Probability Simplex (Sections 2 & 3.1–3.2)**:
   - Under the Markov chain $Y - X - W - \hat{Y}$ (eq. (2)), the expected
     Kullback–Leibler predictive distortion $d(x, w) = D_{\mathrm{KL}}(p(Y \mid x) \| p(Y \mid w))$
     (extended-real valued `eklDivVec` bridged to `InformationTheory.klDiv` and
     `InformationTheory.discreteKLDiv`) satisfies
     $\mathbb{E}[d(X, W)] = H(Y \mid W) - H(Y \mid X) = I(X; Y \mid W)$
     (**Proposition 1**), identifying the Information Bottleneck optimization
     problem (eq. (4)) with a classical rate-distortion problem (eq. (9)).
   - The self-consistent marginal $p(w)$, decoder $p(y \mid w) = \sum_x p(x \mid w) p(y \mid x)$,
     and extended-KL Gibbs optimal encoder
     $p_\beta(w \mid x) = \frac{p(w)}{Z(x, \beta)} \exp(-\beta d(x, w))$
     (eq. (15)) are formalized along with the Blahut–Arimoto alternating
     variational descent inequality $\mathcal{L}(E_{\mathrm{Gibbs}}, \beta) \le \mathcal{L}(E, \beta)$.

2. **Minimal Sufficient Statistic, Soft Clustering Geometry & Invariances (Sections 3.3–3.5)**:
   - At zero distortion ($\varepsilon = 0$), the canonical predictive map $W^* = f^*(X) = p(Y \mid X)$
     taking values in $\mathcal{P}_K$ is a minimal sufficient statistic of $X$ for $Y$:
     $I(X; Y \mid W^*) = 0$, and any sufficient encoder $W$ with $I(X; Y \mid W) = 0$ satisfies
     $f^*(X) = g(W)$ almost surely on the joint support where $g(w) = p(Y \mid w)$ is the
     self-consistent decoder (**Theorem 1**).
   - $W^*$ achieves the minimum encoding rate $I(X; W^*) = H(W^*) = R(0)$ among all sufficient
     encoders, with explicit excess rate decomposition
     $I(X; W) = H(W^*) + I(X; W \mid W^*) \ge H(W^*)$ and equality if and only if
     $I(X; W \mid W^*) = 0$ (**Corollary 1**).
   - In the large-$\beta$ limit $\beta \to \infty$, the extended-KL Gibbs optimal encoder
     concentrates onto the partition cell $C_i$ of $x_i$:
     $\lim_{\beta \to \infty} p_\beta(w_j \mid x_i) = \delta_{ij}$, with no support-containment
     restriction (covering deterministic tasks where off-cell KL is $\infty$)
     (**Corollary 2**).
   - The probability simplex $\mathcal{P}_K \subset \mathbb{R}^K$ lies in an affine hyperplane whose
     direction subspace has dimension $\dim(W^*) \le K - 1$, with explicit bijection onto the
     $(K - 1)$-dimensional reduced simplex (**Corollary 3**, **Remark 3**).
   - Cluster centers $p(Y \mid w)$ lie in the convex hull of $\{p(Y \mid x)\}$, the IB objective is
     gauge-invariant under invertible latent reparameterizations $r : W \simeq W'$ while linearity
     of the decoder is specific to the canonical simplex (**Remark 4**),
     latent merging coarsens clusters while reducing rate and increasing distortion, and nuisance
     transformations $T : \mathcal{X} \to \mathcal{X}$ (and group actions $G \curvearrowright X$)
     preserving $p(Y \mid x)$ leave both $W^*$ and the Gibbs encoder invariant, factoring through
     the orbit quotient (**Proposition 2**, **Remark 5**).

3. **The Information Plane, Concavity of the IB Curve & Monotonicity in $\beta$
   (Section 4, Remark 1 & Appendices B, C, D)**:
   - Data processing inequalities confine every Markov encoder to the converse region
     $\mathcal{C} = \{(R, \Delta) : 0 \le \Delta \le \min(R, I(X; Y))\}$ (eq. (29)),
     spanning from $(0, 0)$ (trivial encoder $W \perp X$) to $(H(W^*), I(X; Y))$ with entropy gap
     $H(W^*) = I(X; Y) + H(W^* \mid Y)$ (eq. (30)) and time-sharing slope
     $I(X; Y) / H(W^*) \le 1$ (eq. (32)).
   - Explicit disjoint-sum time-sharing (`Encoder.timeShare` on $W_1 \oplus W_2$) establishes full
     convexity and antitonicity of the alphabet-free rate-distortion function $R(\varepsilon)$ and
     concavity and monotonicity of the IB curve $\Delta^*(R)$ (**Theorem 2**, Appendix B).
   - On the flat portion $R \ge R(0)$, $\Delta^*(R) = I(X; Y)$ identically and every encoder with
     $R > R(0)$ is strictly suboptimal for every $\beta > 0$ (Appendix C).
   - Supporting tangent lines of slope $1 / \beta$ to $\Delta^*(R)$ and $-\beta$ to $R(\varepsilon)$
     establish exact derivatives $\Delta^{*\prime}(R_0) = 1 / \beta$ and
     $R'(\varepsilon_0) = -\beta$ (**Remark 1**).
   - The origin slope $s_0 = \sup_{R > 0} \Delta^*(R) / R = \lim_{R \to 0^+} \Delta^*(R) / R \le 1$
     and critical threshold $\beta_c = 1 / s_0 \ge 1$ (eq. (39)) govern the sharp phase
     transition between subcritical trivial collapse ($\beta < \beta_c$) and supercritical
     non-trivial representations ($\beta > \beta_c$), with $\beta_c = 1$ on deterministic tasks.
   - As $\beta$ increases, optimal distortion $\varepsilon(\beta)$ is non-increasing and optimal
     rate $R(\beta)$ and predictive information $I(W_\beta; Y)$ are non-decreasing
     (**Proposition 3**, Appendix D).

4. **Dirichlet-to-Gaussian Distributional Chain, Table 1 Entropies, SIGReg & Effective Dimension
   (Section 5 & Appendix A)**:
   - Measure-theoretic pushforward theorems connect the isotropic Gaussian in $\mathbb{R}^{2K}$ to
     independent $\mathrm{Exp}(1/2) = \chi^2_2$ squared radii (eq. (43)) and
     coordinate normalization (eq. (42)) to the flat Dirichlet distribution on
     the simplex $\mathcal{P}_K$ (`TauCeti.Probability.dirichletMeasure`).
   - Table 1 differential entropies are proved directly on canonical
     `InformationTheory.diffEntropy` and `InformationTheory.relDiffEntropy` for
     `gaussianReal 0 1`, `expMeasure (1 / 2)`, `uniformMeasure 0 (2 * π)`, their products, and
     `stdGaussian`, proving phase overhead $K \log(2\pi)$ nats and grounding the scale overhead
     $\frac{1}{2}\log(2\pi e K)$ ($o(K)$ as $K \to \infty$) as `diffEntropy (gaussianReal K K)`,
     which upper-bounds the normalized scale entropy `diffEntropy (gammaMeasure K 1)` (with the
     exact $+\log 2$ shift for unnormalized `chiSquaredMeasure (2 * K)`).
   - The projection $\pi : \mathbb{R}^{2K} \to \mathcal{P}_K$ is invariant under componentwise
     $SO(2)^K$ phase rotations, Cramér–Wold characterizes the isotropic Gaussian via its 1D unit
     directional marginals (Section 5.4), and the phase DPI
     yields $I(\pi(W); Y) \le I(W; Y) \le I(X; Y)$.
   - In the continuous-$Y$ setting (Appendix A), `Metric.coveringNumber`
     yields $N(L\delta, f(S)) \le N(\delta, S)$ and Kolmogorov–Tikhomirov effective dimension bound
     $d_{\mathrm{eff}}(f^*(S)) \le d_{\mathrm{eff}}(S)$ (**Proposition 4**).
     For the scalar Gaussian channel (**Example 4**), actual `InformationTheory.hellingerAffinity`
     and `InformationTheory.ehellingerSq` on `ProbabilityTheory.gaussianReal` satisfy
     $d_H^2(\mathcal{N}(x_1, \sigma^2), \mathcal{N}(x_2, \sigma^2)) = 1 - \exp(-(x_1 - x_2)^2 / (8\sigma^2))$,
     yielding the Hellinger Lipschitz constant $1 / (2\sqrt{2}\sigma)$ and mean injectivity.

5. **Practical Learning Objectives & Worked Analytical Examples (Section 6, Appendix E & Examples 1–3)**:
   - Stage 2 decoder cross-entropy decomposes as expected decoder KL plus $H(Y \mid W)$, uniquely
     minimized at $q(y \mid w) = p(y \mid w)$.
   - By the chain-rule identity (Appendix E), the IB Lagrangian
     equals the Conditional Entropy Bottleneck (CEB) objective up to an encoder-independent constant,
     with exact two-sided variational KL gaps and unbiased empirical minibatch
     class-conditional marginals.
   - The Variational Information Bottleneck (VIB) upper bound decomposes with exact marginal KL gap,
     complemented by the exact diagonal-Gaussian-to-isotropic-Gaussian KL
     closed-form formula on `InformationTheory.klDiv` and `ProbabilityTheory.gaussianReal`.
   - Semi-supervised (Section 6.2) and two-view self-supervised (Section 6.3) objectives and
     cross-view DPI bounds are proved.
   - Worked analytical benchmarks **Example 1** (ternary simplex classification on
     $\{1,\dots,6\} \to \{1,2,3\}$), **Example 2** (noisy binary classification with positive gap
     $H(W^* \mid Y) = h_2(0.1) > 0$), and **Example 3** (deterministic binary task with zero gap,
     $\beta_c = 1$, and exact Gibbs hard assignment for all $\beta > 0$) are completely formalized.

## Module Mapping

| Source Section / Appendix | Lean Module |
|:--- |:--- |
| Section 2 (`Problem Statement`) & Section 3.1 (`Definitions`, extended KL, Gibbs weights) | `Papers/arxiv_2604_27743/Defs.lean` |
| Sections 3.1–3.2 (`Proposition 1`, Blahut–Arimoto Gibbs descent, gauge invariance) & Section 5.4 (`Phase DPI`) | `Papers/arxiv_2604_27743/RateDistortion.lean` |
| Sections 3.3–3.5 (`Theorem 1`, `Corollaries 1–3`, `Remark 3`, `Geometric Interpretation`, `Remark 4`, `Proposition 2`, `Remark 5`) | `Papers/arxiv_2604_27743/SufficientStatistic.lean` |
| Section 4 (`The Information Plane`, `Theorem 2`, `Proposition 3`, `Remark 1`, `criticalBeta`) & Appendices B, C, D | `Papers/arxiv_2604_27743/InformationPlane.lean` |
| Sections 5.1–5.4 (`Dirichlet-to-Gaussian Chain`, `Table 1`, `SO(2)^K Phase Invariance`, Cramér–Wold, `SIGReg`) | `Papers/arxiv_2604_27743/SimplexGaussian.lean` |
| Appendix A (`Effective Dimension`, `Proposition 4`, `Example 4` Gaussian Hellinger channel) | `Papers/arxiv_2604_27743/MetricCovering.lean` |
| Section 6 (`Decoder Cross-Entropy`, `CEB`, `VIB`, Gaussian VIB KL, `Semi-/Self-Supervised Losses`) & Appendix E | `Papers/arxiv_2604_27743/PracticalLearning.lean` |
| Worked Analytical Examples (`Example 1`, `Example 2`, `Example 3` + Gibbs hard-assignment witness) | `Papers/arxiv_2604_27743/Examples.lean` |
