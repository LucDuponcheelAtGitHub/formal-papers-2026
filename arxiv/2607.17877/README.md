# Task-Oriented Precoding for Edge Inference over Large-Scale MIMO Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title:** *Task-Oriented Precoding for Edge Inference over Large-Scale MIMO Systems*
- **Authors:** Hongru Li, Zeyan Zhuang, Zixin Wang, Hengtao He, Shenghui Song, Jun Zhang, and Khaled B. Letaief
- **Source:** `arXiv:2607.17877v1` (<https://arxiv.org/abs/2607.17877>)

All compiled mathematical definitions, lemmas, propositions, theorems, algorithms, and remarks in `arXiv:2607.17877v1` are formalized in `namespace Papers.arxiv_2607_17877` with zero `sorry`s under standard Lean axioms, including a formal counterexample and sharp repair for a missing $N_{t,k}$ scaling factor in the display of Theorem 2 (`rmt_mcr_chapters/04-deterministic-equivalent.tex:140`).

## Reusable `PaperLib` Modules Added

Two paper-independent Gaussian random-matrix calculus modules were contributed to `PaperLib/`:

- `PaperLib.Probability.Gaussian.ComplexCalculus`: complex Gaussian integration by parts and the complex Nash–Poincaré variance inequality.
- `PaperLib.Probability.RandomMatrix.ComplexGaussianProduct`: product probability measure and Gaussian calculus for independent ensembles of complex Gaussian random matrices.

## Module Structure

| Module | Contents |
|---|---|
| `Papers.arxiv_2607_17877.Defs` | System model, Kronecker channel correlation, power-feasibility sets, and MCR² rate/utility definitions (`03-system-model.tex`). |
| `Papers.arxiv_2607_17877.ResolventDefs` | Resolvent `Q(z)`, deterministic equivalents `Θ(z)` / `Θ̃(z)`, Algorithm 1 iterates, repaired and literal MCR² deterministic equivalents, and concrete `K = 2` non-degeneracy witness (`exists_nondegenerate_witness`). |
| `Papers.arxiv_2607_17877.FixedPoint` | Thompson-cone contraction, existence/uniqueness of positive fixed points, Algorithm 1 convergence, and MCR² fixed-point equivalence (`04-deterministic-equivalent.tex`). |
| `Papers.arxiv_2607_17877.FixedPointSensitivity` | M-matrix invertibility, implicit-function `C^∞` regularity, and exact ODE derivatives of `δ(z)`, `δ̃(z)` (`appendix-de-proof.tex`). |
| `Papers.arxiv_2607_17877.ResolventStochastic` | Operator-norm bounds, `C^1` smoothness, and exact Wirtinger derivatives of `Q(z)`, `g_k`, `h_k`. |
| `Papers.arxiv_2607_17877.ResolventStochasticMoment` | Frobenius-norm bounds and `L^p` integrability of random matrix sums and Wirtinger derivatives. |
| `Papers.arxiv_2607_17877.ResolventStochasticBound` | Complex Gaussian IBP covariance identity for `Tr R (E[Q(z)] - Ψ(z))`. |
| `Papers.arxiv_2607_17877.ResolventStochasticPoincare` | Nash–Poincaré variance bounds and polynomial stochastic error estimate. |
| `Papers.arxiv_2607_17877.ResolventEquivalent` | Deterministic fixed-point perturbation step and non-asymptotic bound for `Tr R (E[Q(z)] - Θ(z))`. |
| `Papers.arxiv_2607_17877.ResolventAsymptotic` | Theorem 1 (`thm: convergence resolvent`) and Remark 1 integrability. |
| `Papers.arxiv_2607_17877.ResolventStieltjes` | Spectral measure trace/variance identities and Prokhorov existence of the deterministic-equivalent Stieltjes measure `F̄` (`exists_detEquiv_stieltjes_measure`). |
| `Papers.arxiv_2607_17877.ResolventSpectral` | Remark 2 almost-sure weak convergence of the empirical spectral distribution (`tendsto_stieltjes_empiricalSpectralMeasure_ae`) and `K = 2` joint-hypothesis witness (`exists_nondegenerate_resolventSpectral_witness`). |
| `Papers.arxiv_2607_17877.OptimizationSCA` | SCA quadratic surrogate, Lemma 1 (`lem: opt solution SCA`) KKT optimality/uniqueness/multiplier existence, and Algorithm 2 backtracking line search. |
| `Papers.arxiv_2607_17877.Optimization` | Smooth precoder-to-fixed-point map, Wirtinger envelope gradients, and full Algorithm 2 (`alg:statistical-rmt-mcr2`) monotonicity and convergence. |
| `Papers.arxiv_2607_17877.Mcr2ShannonIntegral` | Unnormalized-to-normalized MCR² cancellation, Kronecker channel reduction, and Shannon transform / envelope FTC identities (`appendix-de-proof.tex`). |
| `Papers.arxiv_2607_17877.Mcr2Equivalent` | Assumptions 1–3, repaired Theorem 2 (`thm: EMI approx`), MCR² utility approximation (`eq: de MI`), Remark 3 (`K = 1` specialization), `K = 2, J = 2` witness (`exists_nondegenerate_mcrAsymptoticRegime`), and counterexamples to the literal display at `04-deterministic-equivalent.tex:140`. |

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2607.17877v1`) | Lean Declaration(s) (`Papers.arxiv_2607_17877.*`) |
|---|---|
| Section 3: System model & MCR² utility (`03-system-model.tex:15-245`) | `aggChannel`, `precodedCov`, `mcrRateTerm`, `mcrUtility`, `isFeasiblePrecoder`, `unnormalizedMcrUtility_eq_mcrUtility` |
| Theorem 1 (`thm: convergence resolvent`, `04-deterministic-equivalent.tex:9-40`) | `theorem_convergence_resolvent`, `theorem_convergence_resolvent_uniform`, `existsUnique_isResolventFixedPoint` |
| Remark 1 (`04-deterministic-equivalent.tex:44-46`) | `integrableOn_Ioi_poly_div_pow_four`, `integrableOn_Ici_poly_div_pow_four` |
| Remark 2 (`04-deterministic-equivalent.tex:47-61`) | `exists_detEquiv_stieltjes_measure`, `re_trace_resolventMat_eq_card_mul_integral_spectralMeasure`, `log_det_one_add_eq_card_mul_integral_spectralMeasure`, `variance_inv_card_mul_trace_resolventMat_le`, `tendsto_stieltjes_empiricalSpectralMeasure_ae`, `exists_nondegenerate_resolventSpectral_witness` |
| Algorithm 1 (`alg:de fixed-point`, `04-deterministic-equivalent.tex:63-81`) | `alg1Step`, `alg1Iterate`, `tendsto_alg1Iterate_resolventFixedPoint`, `tendsto_alg1Iterate_mcrFixedPoint` |
| Assumptions 1–3 (`ass: dim`, `ass: sp norm`, `ass: trace`, `04-deterministic-equivalent.tex:102-126`) | `IsMcrAsymptoticRegime`, `isResolventAsymptoticRegime_of_isMcrAsymptoticRegime`, `exists_nondegenerate_mcrAsymptoticRegime` |
| Theorem 2 (`thm: EMI approx`, `04-deterministic-equivalent.tex:130-151`, repaired) | `theorem_emi_approx`, `existsUnique_isMcrFixedPoint`, `mcrDetEquivRateAt_eq_integral_Ioi` |
| MCR² utility approximation (`eq: de MI`, `04-deterministic-equivalent.tex:157-162`) | `theorem_mcr2_deterministic_equivalent`, `expectedMcrUtility_eq` |
| Remark 3 (`04-deterministic-equivalent.tex:163-165`) | `blockDeltaMat_k1_eq`, `isMcrFixedPoint_k1_iff`, `mcrDetEquivRateAt_k1_eq` |
| Section 5: Envelope & fixed-point Wirtinger gradients (`05-optimization.tex:268-348`) | `hasFDerivAt_detEquivRateAt`, `conjWirtingerGrad_detEquivRateAt_block`, `hasFDerivAt_detEquivUtilityAt`, `conjWirtingerGrad_detEquivUtilityAt_block` |
| Lemma 1 (`lem: opt solution SCA`, `05-optimization.tex:362-417`) | `scaBlockUpdate`, `existsUnique_sca_multiplier`, `scaOptimalMultiplier_eq_zero_of_feasible`, `scaOptimalMultiplier_pos_and_active_of_not_feasible`, `scaBlockUpdate_feasible`, `scaBlockUpdate_kkt`, `scaBlockUpdate_isMax`, `scaBlockUpdate_unique` |
| Algorithm 2 (`alg:statistical-rmt-mcr2`, `05-optimization.tex:455-484`) | `alg2Backtrack`, `mcrAlg2Sweep`, `mcrAlg2Iterate`, `mcrAlg2Iterate_isFeasiblePrecoder`, `mcrAlg2Iterate_monotone`, `mcrAlg2Iterate_tendsto_of_bddAbove`, `mcrAlg2Iterate_exists_stop_of_bddAbove` |

## Formalization Notes

- **Missing $N_{t,k}$ factor in Theorem 2 display (`rmt_mcr_chapters/04-deterministic-equivalent.tex:140`, `arXiv:2607.17877v1`):** In the displayed formula for $\overline{I}_{\mathbf{C}}(\mathbf{V}; \sigma^2)$ in Theorem 2 (`04-deterministic-equivalent.tex:140`), the subtracted trace term is printed as $-\sum_{k \in [K]} \sigma^2 \delta_{\mathbf{C},k}(-\sigma^2)\widetilde{\delta}_{\mathbf{C},k}(-\sigma^2)$ without the transmit-antenna dimension factor $N_{t,k}$. By contrast, the proof in Appendix B (the derivative identity for $\overline{I}_{\mathbf{C}}$ at `rmt_mcr_appendices/appendix-de-proof.tex:133-135`) correctly carries the factor $N_{t,k}$, yielding $-\sum_{k \in [K]} \sigma^2 N_{t,k} \delta_{\mathbf{C},k}(-\sigma^2)\widetilde{\delta}_{\mathbf{C},k}(-\sigma^2)$ as required for the envelope derivative cancellation with $\frac{1}{\sigma^2 N_{t,k}} \mathrm{Tr}(\cdots)$ in the fixed-point equations of Theorem 2 (`04-deterministic-equivalent.tex:146-147`).
  - **Counterexamples (standard Lean axioms):**
    - `Papers.arxiv_2607_17877.counterexample_literal_thm_emi_approx` constructs an explicit $K = 1$, $N_r = 1$, $N_{t,1} = 2$, $B_1 = I_1$, $T_1 = I_2$, $\Sigma = I_2$, $V_1 = I_2$, $\sigma^2 = 1$ instance where the literal formula `detEquivRateLiteral` differs from the repaired formula `detEquivRateRepaired` by a strictly positive quantity ($\delta_0 \widetilde{\delta}_0 > 0$).
    - `Papers.arxiv_2607_17877.counterexample_literal_thm_emi_approx_asymptotic` exhibits an asymptotic sequence (`K = 1`, `J = 1`) satisfying all of Assumptions 1–3 (`IsMcrAsymptoticRegime`) along which $\mathbb{E}[I_{\mathbf{C}}(\mathbf{V}; \sigma^2, \mathbf{H})] - \overline{I}^{\mathrm{lit}}_{\mathbf{C}}(\mathbf{V}; \sigma^2)$ diverges at rate $\Theta(N_r)$ (so it is not $O(N_r^{-1})$).
  - **Repair and downstream results:** All downstream theorems (`Papers.arxiv_2607_17877.theorem_emi_approx`, `Papers.arxiv_2607_17877.theorem_mcr2_deterministic_equivalent`, Remark 3 `Papers.arxiv_2607_17877.mcrDetEquivRateAt_k1_eq`, and the Section 5 Wirtinger envelope gradients and Algorithm 2 convergence theorems) are proved using the Appendix B formula `detEquivRateRepaired` / `mcrDetEquivRateAt` containing the $N_{t,k}$ factor.
- **Numerical experiments (`rmt_mcr_chapters/06-experiments.tex`):** Section 6 reports empirical Monte Carlo simulations and classification benchmarks; these experimental plots and empirical figures are outside the scope of formal mathematical proof.

## Source & Attribution

- **Original Work:** Hongru Li, Zeyan Zhuang, Zixin Wang, Hengtao He, Shenghui Song, Jun Zhang, and Khaled B. Letaief, *Task-Oriented Precoding for Edge Inference over Large-Scale MIMO Systems*, `arXiv:2607.17877v1` (<https://arxiv.org/abs/2607.17877>).
- **Copyright:** Original paper copyright (c) 2026 the author(s).
- **License:** Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties:** The original material and this adaptation are provided as-is without warranties of any kind (see CC BY 4.0 Section 5, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice:** This directory contains an AI-generated Lean 4 formalization adapting the mathematical definitions, statements, and proofs of the original work into machine-checked Lean 4 code. No endorsement by the original authors is implied.
