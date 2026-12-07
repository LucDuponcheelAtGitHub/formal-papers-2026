# A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem (`arXiv:2608.30579v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem*
- **Author(s)**: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang
- **Copyright**: Copyright © 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.30579 (`arXiv:2608.30579v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every result, intermediate proposition, example, and proof in `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`), **verified entirely under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or unproved external dependencies. All declarations reside inside `namespace Papers.arxiv_2608_30579`.

Two minor inequalities in Appendix A of `arXiv:2608.30579v1` are not valid verbatim under the paper's standing assumptions; compiling counterexamples and the repaired Eq. (A.7) Chebyshev tail bound are recorded in [Formalization Notes](#formalization-notes) and [`AppendixCounterexamples.lean`](Papers/arxiv_2608_30579/AppendixCounterexamples.lean).

## Mapping of Paper Results

| Source item (`finite_entropy_cclt_arxiv.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| **Theorem 2.1** (Finite-entropy criterion for the entropic CCLT) | `tendsto_condDiffEntropyRV_iff_exists_bot_lt` | [`MainTheorem.lean`](Papers/arxiv_2608_30579/MainTheorem.lean) |
| **Remark 2.2** (Comparison with previous assumptions) | `tendsto_condDiffEntropyRV_of_bot_lt_first`, `memLp_two_implies_condVariance_integrable` | [`MainTheorem.lean`](Papers/arxiv_2608_30579/MainTheorem.lean) |
| **Remark 2.3** (Conditional relative entropy convergence) | `condGaussianKLDivRV_normSum_le_sub_toReal`, `tendsto_condGaussianKLDivRV_zero`, `tendsto_condSetDiff_sq_zero`, `tendsto_diffEntropy_and_klDiv_unconditional`, `tendsto_klDiv_gaussianReal_zero_of_mean_zero`, `tendsto_diffEntropy_and_klDiv_of_indepFun` | [`MainTheorem.lean`](Papers/arxiv_2608_30579/MainTheorem.lean) |
| **Example 2.4** (State-dependent non-Gaussian noise) | `stateNoiseProb`, `stateNoiseEta`, `stateNoiseXi`, `condVarianceRV_stateNoise`, `condDiffEntropyRV_stateNoise`, `tendsto_condDiffEntropyRV_stateNoise`, `tendsto_condGaussianKLDivRV_stateNoise_zero` | [`StateDependentExample.lean`](Papers/arxiv_2608_30579/StateDependentExample.lean), [`MainTheorem.lean`](Papers/arxiv_2608_30579/MainTheorem.lean) |
| **Theorem 3.1** (Fisher-information continuity) | `isCompact_closedSmoothedTailClass`, `continuousOn_l1FisherInfoReal_closedSmoothedTailClass`, `exists_klDiv_fisherInfo_modulus` | [`FisherContinuity.lean`](Papers/arxiv_2608_30579/FisherContinuity.lean) |
| **Proposition 3.2** (Conditional Fisher-information convergence) | `condLocationFisherInfo_tendsto_inv_variance_of_gaussianSmoothed`, `condLocationFisherInfoRV_tendsto_inv_variance` | [`ConditionalFisherConvergence.lean`](Papers/arxiv_2608_30579/ConditionalFisherConvergence.lean) |
| **Section 4** (de Bruijn, Fekete, smoothed CLT) | `diffEntropy_eq_conv_gaussianReal_sub_lintegral_fisherInfo`, `tendsto_ereal_eq_of_subseq`, `entropy_jump_inequality`, `exists_uniform_tailSecondMoment_normSum_add_gaussianReal`, `tendsto_condDiffEntropy_smoothedPiNormSumKernel`, `condDiffEntropy_piNormSumKernel_eq_smoothed_sub_lintegral`, `tendsto_condDiffEntropy_piNormSumKernel_dyadic` | [`ERealExpectFekete.lean`](Papers/arxiv_2608_30579/ERealExpectFekete.lean), [`EntropyInequalities.lean`](Papers/arxiv_2608_30579/EntropyInequalities.lean), [`NormSumTailMoment.lean`](Papers/arxiv_2608_30579/NormSumTailMoment.lean), [`GaussianSmoothCondCLT.lean`](Papers/arxiv_2608_30579/GaussianSmoothCondCLT.lean), [`SubsequenceDeBruijn.lean`](Papers/arxiv_2608_30579/SubsequenceDeBruijn.lean) |
| **Appendix A** (Proof of Theorem 3.1) | `tailSecondMoment_unconv_gaussianReal_le`, `not_gaussianReal_abs_le_sq_bound`, `counterexample_appendix_eq_A7`, `counterexample_appendix_tail_drop` | [`TailSecondMoment.lean`](Papers/arxiv_2608_30579/TailSecondMoment.lean), [`AppendixCounterexamples.lean`](Papers/arxiv_2608_30579/AppendixCounterexamples.lean) |

## Module Structure

- [`../arxiv-2608.30579.lean`](Papers/arxiv_2608_30579/): top-level entrypoint re-exporting all 15 modules.
- [`TailSecondMoment.lean`](Papers/arxiv_2608_30579/TailSecondMoment.lean): centered tail second moment $L_X(R)$, decay, translation invariance, and Chebyshev un-smoothing (`tailSecondMoment_unconv_gaussianReal_le`).
- [`FisherContinuity.lean`](Papers/arxiv_2608_30579/FisherContinuity.lean): weighted space $L^1_{1+x^2}$, smoothed tail-controlled class $\mathcal{I}_{a,l}$ and its closure, compactness, $L^1$-continuity of location Fisher information $J(p)$, and KL modulus of continuity (Theorem 3.1).
- [`ERealExpectFekete.lean`](Papers/arxiv_2608_30579/ERealExpectFekete.lean): extended-real expectation `erealExpect`, generalized Fekete superadditivity in `EReal`, integral de Bruijn identity in `EReal`, and convolution entropy monotonicity.
- [`EntropyInequalities.lean`](Papers/arxiv_2608_30579/EntropyInequalities.lean): scaled convolution, Barron's entropy jump inequality, Gaussian rigidity at equality, and dyadic location Fisher subadditivity.
- [`WeightedL1Entropy.lean`](Papers/arxiv_2608_30579/WeightedL1Entropy.lean): continuity of second moment, differential entropy, KL gap, and scaled-convolution differential entropy on compact subsets of $L^1_{1+x^2}$.
- [`ConditionalKernels.lean`](Papers/arxiv_2608_30579/ConditionalKernels.lean): regular conditional functionals (`condDiffEntropy`, `condVariance`, `condLocationFisherInfo`, `condTailSecondMoment`, `condGaussianKLDiv`, and random-variable versions), measurability, Gaussian entropy upper bound, and conditional Pinsker bound.
- [`ConditionalSmoothing.lean`](Papers/arxiv_2608_30579/ConditionalSmoothing.lean): regular conditional law identities under independent Gaussian smoothing and independent-copy scaled convolution.
- [`ConditionalFisherConvergence.lean`](Papers/arxiv_2608_30579/ConditionalFisherConvergence.lean): proof of conditional Fisher-information convergence (Proposition 3.2).
- [`StateDependentExample.lean`](Papers/arxiv_2608_30579/StateDependentExample.lean): explicit construction and moment/entropy computations for Example 2.4 (`Bernoulli(1/2)` state via `ProbabilityTheory.bernoulliMeasure` with `Unif(-1,1)` / `Unif(-2,2)` noise via `TauCeti.Probability.uniformMeasure`).
- [`NormSumKernels.lean`](Papers/arxiv_2608_30579/NormSumKernels.lean): normalized sums `normSum`, covariate prefix vectors `covarVec`, product conditional kernels `piNormSumKernel`, variance positivity under a.e. absolute continuity, conditional variance invariance, and entropy jump lower bounds.
- [`NormSumTailMoment.lean`](Papers/arxiv_2608_30579/NormSumTailMoment.lean): uniform tail second-moment envelope for Gaussian-smoothed normalized sums via truncation and fourth-moment bounds.
- [`GaussianSmoothCondCLT.lean`](Papers/arxiv_2608_30579/GaussianSmoothCondCLT.lean): smoothed conditional relative-entropy and conditional differential-entropy CLT (Eq. (4.20)).
- [`SubsequenceDeBruijn.lean`](Papers/arxiv_2608_30579/SubsequenceDeBruijn.lean): joint measurability of smoothed Fisher information, conditional de Bruijn–Tonelli decomposition, and convergence along dyadic subsequences $2^m n_0$.
- [`MainTheorem.lean`](Papers/arxiv_2608_30579/MainTheorem.lean): Theorem 2.1, Remarks 2.2–2.3 (including unconditional Barron CLT and independent-covariate specialization), and Example 2.4 convergence.
- [`AppendixCounterexamples.lean`](Papers/arxiv_2608_30579/AppendixCounterexamples.lean): compiling counterexamples for Appendix A Eq. (A.7) and line 764.

## Formalization Notes

- In Mathlib, `Var[X; μ]` is `ℝ`-valued (`evariance.toReal`) and returns `0` when the second moment is infinite. Accordingly, `Theorem 2.1`, `Remark 2.2`, `Remark 2.3`, and `Proposition 3.2` assume both `Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0))` and `∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y)` so that conditional variance integrability faithfully captures $\mathbb{E}\operatorname{Var}(\xi \mid \eta) < \infty$.
- In Remark 2.3, `tendsto_diffEntropy_and_klDiv_unconditional` states the unconditional Barron entropic CLT toward $\mathcal{N}(\sqrt{n}\,\mathbb{E}[\xi_0], \operatorname{Var}(\xi_0))$ without requiring $\mathbb{E}[\xi_0] = 0$, and `tendsto_klDiv_gaussianReal_zero_of_mean_zero` specializes it to centered variables $\mathcal{N}(0, \operatorname{Var}(\xi_0))$.

Source: Tong Ye, Liu-Quan Yao, Shuai Yuan, and Guanghui Wang, *A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem* (`finite_entropy_cclt_arxiv.tex`, `arXiv:2608.30579v1`).

Two local algebraic steps in the proof of Theorem 3.1 in Appendix A do not hold verbatim as written. Neither discrepancy affects the truth of Theorem 3.1 or Theorem 2.1, and both have straightforward fixes.

---

### 1. Appendix A, Eq. (A.7) (lines 728–731): variance factor `a / R^2` vs. `a^2 / R^2`

- **Source location**: Appendix A, lines 728–731 (including Eq. (A.7)) of `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`).
- **Source statement**: For $a \in (0, 1)$, $R > 0$, centered $X_0$, and independent $G_a \sim \mathcal{N}(0, a)$, lines 728–731 write
  $$L_{X_0}(2R)\,\mathbb{P}(|G_a| \le R) + 2\,\mathbb{E}\!\left[X_0^2 \mathbf{1}_{\{|X_0| \ge 2R\}}\right]\mathbb{E}\!\left[G_a \mathbf{1}_{\{|G_a| \le R\}}\right] \ge L_{X_0}(2R)\left(1 - \frac{a^2}{R^2}\right),$$
  invoking Chebyshev's inequality and Gaussian symmetry.
- **Discrepancy**:
  1. Because $G_a \sim \mathcal{N}(0, a)$ has variance $\operatorname{Var}(G_a) = a$ (rather than $a^2$), Chebyshev's inequality gives $\mathbb{P}(|G_a| \le R) = 1 - \mathbb{P}(|G_a| > R) \ge 1 - a / R^2$, not $1 - a^2 / R^2$. Since $a \in (0, 1)$, $a^2 / R^2 < a / R^2$, so $1 - a^2 / R^2 > 1 - a / R^2$ overstates the lower bound.
  2. On line 729, the cross-term factor coming from $2 X_0 G_a \mathbf{1}_\Gamma$ is written $X_0^2 \mathbf{1}_{\{|X_0| \ge 2R\}}$ rather than $X_0 \mathbf{1}_{\{|X_0| \ge 2R\}}$; since $\mathbb{E}[G_a \mathbf{1}_{\{|G_a| \le R\}}] = 0$ by symmetry, this product still vanishes.
- **Counterexample (`AppendixCounterexamples.lean`)**:
  - `Papers.arxiv_2608_30579.not_gaussianReal_abs_le_sq_bound` proves that for $a = 1/4$ and $R = 1/2$,
    $$\mathbb{P}(|G_{1/4}| \le 1/2) \le \frac{103}{150} < \frac{3}{4} = 1 - \frac{a^2}{R^2}.$$
  - `Papers.arxiv_2608_30579.counterexample_appendix_eq_A7` exhibits the centered square-integrable probability law $P_0 = \frac{1}{2}(\delta_{-1} + \delta_1)$, $a = 1/4 \in (0, 1)$, and $R = 1/2 > 0$, where $L_{P_0}(2R) = 1 > 0$ and
    $$L_{P_0}(2R)\,\mathbb{P}(|G_a| \le R) < L_{P_0}(2R)\left(1 - \frac{a^2}{R^2}\right).$$
- **Resolution (`TailSecondMoment.lean`)**: `Papers.arxiv_2608_30579.tailSecondMoment_unconv_gaussianReal_le` proves the corrected inequality
  $$L_{P_0}(2R)\left(1 - \frac{a}{R^2}\right) \le L_{P_0 * \mathcal{N}(0, a)}(R)$$
  for all centered square-integrable $P_0$, $a > 0$, and $R > 0$. For $R > \sqrt{a}$, this still yields $L_{X_0}(2R) \le l(R)/(1 - a/R^2) \to 0$ as $R \to \infty$, so all downstream compactness conclusions of Appendix A hold unchanged.

---

### 2. Appendix A, lines 764 and 785–788: omitted `+ 1` summand in the `L_Z(R)` tail envelope

- **Source location**: Appendix A, lines 764, 775–776, and 785–788 of `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`).
- **Source statement**: For $Z = e^t(X_0 + \widehat{G}_{a/2})$ with $a \in (0, 1)$, $t = -\frac{1}{2}\ln(1 - a/2)$, $r = R e^{-t}/2$, and $\widehat{G}_{a/2} \sim \mathcal{N}(0, a/2)$ independent of $X_0$, lines 756–764 deduce from
  $$L_Z(R) \le 2 e^{2t} L_{X_0}(r) + 2 e^{2t} L_{X_0}(0)\,\mathbb{P}(|\widehat{G}_{a/2}| \ge r) + a e^{2t}\,\mathbb{P}(|X_0| \ge r) + 2 e^{2t} L_{\widehat{G}_{a/2}}(r)$$
  the bound
  $$L_Z(R) \le e^{2t}(a + 2) L_{X_0}(r) + 2 e^{2t} L_{X_0}(0) L_{\widehat{G}_{a/2}}(r),$$
  which is then carried into $l_0'$ and $l'(R)$ for $R > 2 e^t$ (lines 775–788).
- **Discrepancy**: Passing from lines 757–763 to line 764 drops the standalone $2 e^{2t} L_{\widehat{G}_{a/2}}(r)$ term—equivalently, the coefficient of $2 e^{2t} L_{\widehat{G}_{a/2}}(r)$ should be $L_{X_0}(0) + 1$ (since $\mathbb{P}(|\widehat{G}_{a/2}| \ge r) \le L_{\widehat{G}_{a/2}}(r)$ holds for $r \ge 1$, giving $2 e^{2t} L_{X_0}(0) L_{\widehat{G}_{a/2}}(r)$ from the second term, leaving the fourth term $2 e^{2t} L_{\widehat{G}_{a/2}}(r)$ unabsorbed). When $X_0 \equiv 0$ almost surely, $L_{X_0}(0) = L_{X_0}(r) = 0$, making the right-hand side of line 764 identically $0$ whereas $Z = e^t \widehat{G}_{a/2}$ is non-degenerate Gaussian with $L_Z(R) > 0$. (For $r < 1$, Markov's inequality also requires dividing by $r^2$, though lines 785–789 restrict to $R > 2 e^t$, where $r > 1$.)
- **Counterexample (`AppendixCounterexamples.lean`)**: `Papers.arxiv_2608_30579.counterexample_appendix_tail_drop` takes $P_0 = \delta_0$, $a = 1/2$, and $R = 2 e^t + 1 > 2 e^t$ (so $r = R e^{-t}/2 > 1$), and proves
  $$0 < L_Z(R), \qquad 0 < 2 e^{2t} L_{\widehat{G}_{a/2}}(r), \qquad e^{2t}(a + 2) L_{P_0}(r) + 2 e^{2t} L_{P_0}(0) L_{\widehat{G}_{a/2}}(r) = 0.$$
- **Resolution**: Adding $2 e^{2t} L_{\widehat{G}_{a/2}}(r)$ to line 764 (replacing $L_{X_0}(0)$ by $L_{X_0}(0) + 1$ in lines 764, 776, and 787) yields a valid upper bound that still converges to $0$ as $R \to \infty$ since $\widehat{G}_{a/2}$ has finite variance. In `FisherContinuity.lean`, compactness and continuity on `closedSmoothedTailClass` are established directly via tight probability laws and $L^1_{1+x^2}$ convergence, bypassing this unscaled intermediate envelope.

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2608_30579'
```
