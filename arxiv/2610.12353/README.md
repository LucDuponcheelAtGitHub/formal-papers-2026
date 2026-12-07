# Asymptotically Vanishing Excitation Without Loss of Parameter Convergence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

* **Parham Oveissi and Ankit Goel**, *Asymptotically Vanishing Excitation Without Loss of Parameter Convergence*, `arXiv:2610.12353v1` (2026), https://arxiv.org/abs/2610.12353.

---

## Scope

Every definition, lemma, proposition, theorem, and mathematical benchmark claim from the compiled source preprint (`arXiv:2610.12353v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

One source discrepancy is documented in `## Formalization Notes`: Proposition 4.1 and Theorem 1 omit the transfer-function minimality (coprimality) hypothesis from their formal statements in Section IV while invoking *"For minimal $G(q)$"* in the proof of Proposition 4.1 (Appendix A.4, line 1922). Both a compiling second-order stable counterexample without minimality (`Papers.arxiv_2610_12353.exists_nonminimal_counterexample`) and the sharp amended statements assuming `SISOPlant.IsMinimal` are formalized.

---

## Mathematical Overview and Section-to-Module Mapping

The paper studies recursive least-squares (RLS) identification of an unknown $n$th-order asymptotically stable discrete-time SISO LTI system
$$y_k = G(q) u_k = \phi_k^\top \theta, \qquad G(q) = \frac{b_1 q^{n-1} + \cdots + b_n}{q^n + a_1 q^{n-1} + \cdots + a_n},$$
under additive probing $u_k = \bar u_k + \sigma_k w_k$ regulated online by the RLS covariance matrix $P_k$:
$$\sigma_k = \sigma_0 \left(\frac{p_k}{p_0}\right)^\beta, \qquad p_k = \lambda_{\max}(P_k), \qquad 0 < \beta < 1.$$

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| **Section II.A** — RLS recursion, persistent excitation, Fisher information (Eqs. (4)–(9)), `z_k → 0 ⇏ θ̂_k → θ` (Eq. (7)), **Lemma 2.1** | `Papers/arxiv-2610.12353/RLS.lean` | `fisherInfo`, `rlsCov`, `rlsEstimate`, `predictionError`, `IsPersistentlyExciting`, `fisherInfo_le_succ`, `fisherInfo_mono`, `minEigenvalue_fisherInfo_mono`, `rlsCov_posDef`, `rlsCov_inv_eq_add_fisherInfo`, `rlsEstimate_sub_eq`, `rlsCovMaxEig_antitone`, `exists_tendsto_rlsCovMaxEig`, `predictionError_zero_not_implies_param_convergence` |
| **Section II.A & Appendix A.4** — Discrete-time SISO LTI plant (Eqs. (1)–(3)), impulse response, BIBO stability, causal regressor split, minimal non-cancellation | `Papers/arxiv-2610.12353/LTI.lean` | `SISOPlant`, `SISOPlant.IsMinimal`, `SISOPlant.IsStable`, `SISOPlant.output`, `regressorVec`, `SISOPlant.output_eq_dotProduct_paramVec`, `SISOPlant.output_eq_sum_impulse`, `SISOPlant.regressor_norm_sq_le_of_isStable`, `SISOPlant.dotProduct_regressor_split`, `SISOPlant.eq_zero_of_forall_channelCoeff_eq_zero`, `SISOPlant.exists_pos_channelCoeff_sum_min` |
| **Section II.B & Appendix A.1** — Multisine basis ($s_k$), **Lemma 2.2**, **Proposition 2.1** | `Papers/arxiv-2610.12353/Multisine.lean` | `sinusoidBasis`, `sinusoidBasis_base_gram_posDef`, `sinusoidBasis_isPersistentlyExciting`, `isPersistentlyExciting_of_rank_eq`, `multisine_regressor_isPersistentlyExciting` |
| **Section II.C, Section IV & Appendices A.2–A.4** — Persistent excitation in expectation, **Proposition 2.2**, **Proposition 2.3** ($\lambda_{\max}(\bar P_k) = \mathcal{O}((k\sigma^2)^{-1})$), self-regulating law ($\sigma_k = \sigma_0 (p_k/p_0)^\beta$), **Proposition 4.1** | `Papers/arxiv-2610.12353/Stochastic.lean` | `IsPersistentlyExcitingInExpectation`, `isPersistentlyExcitingInExpectation_of_steadyState_cov`, `constant_sigma_pe_and_decay`, `selfRegulatingSigma`, `rlsCovMaxEig_window_lower_bound`, `selfRegulating_adapted`, `SISOPlant.selfRegulating_info_bound` |
| **Section IV, Section V & Appendix A.5** — **Theorem 1**, **Example 5.1** third-order closed-loop model, **Example 5.2** ratio reversal ($\beta > 1$), non-minimal counterexample | `Papers/arxiv-2610.12353/Convergence.lean` | `SISOPlant.selfRegulating_convergence`, `selfRegulatingSigma_div_tendsto_zero_of_one_lt`, `exampleThreeCasePlant`, `exampleThreeCasePlant_isStable`, `exampleThreeCasePlant_isMinimal`, `exists_exampleThreeCase_selfRegulating_model`, `exists_nonminimal_counterexample` |
| Umbrella re-export | `Papers/arxiv-2610.12353.lean` | Exports all modules above under `Papers.arxiv_2610_12353` |

---

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of:

* **Parham Oveissi and Ankit Goel**, *Asymptotically Vanishing Excitation Without Loss of Parameter Convergence*, `arXiv:2610.12353v1` (2026), https://arxiv.org/abs/2610.12353.

---

### 1. Omitted Minimality Hypothesis in Proposition 4.1 and Theorem 1

* **Compiled source location (`arXiv:2610.12353v1`)**:
  * Section IV, Proposition 4.1, `2026_09_13_main.tex`, lines 1210–1233 (and Theorem 1, lines 1243–1267, which states *"Under the hypotheses of Proposition 4.1..."*).
  * Compare Appendix A.4 (Proof of Proposition 4.1), `2026_09_13_main.tex`, line 1922: *"For minimal $G(q)$ and $N = 2n + 1$, no unit $v$ has $c_1(v) = \cdots = c_{2n}(v) = 0$, since this would give a pole-zero cancellation between the $v$-weighted regressor channels and $G(q)$."*
* **Note**:
  The standing assumptions in Section II.A (`2026_09_13_main.tex`, lines 497–533) introduce an $n$th-order asymptotically stable discrete-time SISO transfer function
  $$G(q) = \frac{b_1 q^{n-1} + \cdots + b_n}{q^n + a_1 q^{n-1} + \cdots + a_n}$$
  without assuming that the numerator and denominator polynomials are coprime (i.e., that the $n$th-order realization is minimal and free of pole-zero cancellations). Proposition 4.1 and Theorem 1 do not include minimality of $G(q)$ in their stated hypotheses, although the proof in Appendix A.4 (line 1922) explicitly invokes minimality of $G(q)$.

  When $G(q)$ has a pole-zero cancellation as an $n$th-order transfer function, the $2n$-dimensional regressor $\phi_k = (-y_{k-1}, \ldots, -y_{k-n}, u_{k-1}, \ldots, u_{k-n})^\top$ lies identically in a proper linear subspace $v^\top \phi_k = 0$ ($v \neq 0$) for every input sequence $\{u_k\}$. Consequently:
  1. For every $k \ge 1$, $v^\top \mathbb{E}[\mathcal{F}_{k+2n+1} - \mathcal{F}_k \mid \mathcal{H}_{k-1}] v = 0$, whereas $\sigma_{k-1} > 0$, so the conditional Fisher information lower bound of Proposition 4.1 cannot hold for any $c > 0$.
  2. On every sample path, $\lambda_{\min}(\mathcal{F}_k) = 0$ for all $k$ (failing $\lambda_{\min}(\mathcal{F}_k) \to \infty$), $p_k = \lambda_{\max}(P_k)$ remains bounded away from $0$ (failing $p_k \to 0$), $\sigma_k$ remains bounded away from $0$ (failing $\sigma_k \to 0$), and whenever the initial parameter error $\hat\theta_0 - \theta$ has a nonzero component along $v$, $\hat\theta_k$ fails to converge to $\theta$.
* **Compiling Lean counterexample**:
  `Papers.arxiv_2610_12353.exists_nonminimal_counterexample` in `Papers/arxiv-2610.12353/Convergence.lean` constructs the asymptotically stable second-order plant (`Papers.arxiv_2610_12353.nonMinimalStablePlant`, $n = 2$)
  $$G(q) = \frac{q - \frac{1}{2}}{\left(q - \frac{1}{2}\right)\left(q - \frac{1}{4}\right)} = \frac{q - \frac{1}{2}}{q^2 - \frac{3}{4} q + \frac{1}{8}},$$
  with distinct poles $1/2, 1/4 \in (-1, 1)$, nonzero numerator coefficients $b_1 = 1, b_2 = -1/2$, bounded nominal input $\bar u_k = 0$, i.i.d. Rademacher noise $w_k \in \{-1, +1\}$ (bounded by $\bar w = 1$, zero-mean, unit-variance, independent of $\mathcal{H}_{k-1}$), $P_0 = I_4 \succ 0$, $\hat\theta_0 = 0$, $\sigma_0 = 1$, and $\beta = 1/2 \in (0, 1)$, and proves that $v = (-1, 1/4, 0, -1)^\top \neq 0$ annihilates $\phi_k$ for all $k$, giving a counterexample to both Proposition 4.1 and Theorem 1 when `SISOPlant.IsMinimal` is omitted.
* **Formalized statement**:
  Adding the hypothesis `hG_minimal : G.IsMinimal` (`0 < n` and `IsCoprime G.denomPoly G.numerPoly`, matching line 1922 of Appendix A.4) makes both Proposition 4.1 (`Papers.arxiv_2610_12353.SISOPlant.selfRegulating_info_bound` in `Papers/arxiv-2610.12353/Stochastic.lean`) and Theorem 1 (`Papers.arxiv_2610_12353.SISOPlant.selfRegulating_convergence` in `Papers/arxiv-2610.12353/Convergence.lean`) hold in full generality.

## Source & Attribution

* **Title**: *Asymptotically Vanishing Excitation Without Loss of Parameter Convergence*
* **Authors / Creators**: Parham Oveissi and Ankit Goel (Department of Mechanical Engineering, University of Maryland, Baltimore County)
* **Copyright**: Copyright © 2026 Parham Oveissi, Ankit Goel (retained from the source distribution under the Creative Commons Attribution 4.0 International license)
* **Source Preprint**: https://arxiv.org/abs/2610.12353 (`arXiv:2610.12353v1`, posted October 8, 2026)
* **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary at https://creativecommons.org/licenses/by/4.0/ and full legal code at https://creativecommons.org/licenses/by/4.0/legalcode
* **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is" and "as-available", without representations or warranties of any kind.
* **Adaptation / Modification Notice**: The Lean 4 modules (`Papers/arxiv-2610.12353.lean` and `Papers/arxiv-2610.12353/*.lean`) together with `README.md` constitute an AI-generated machine-checked mathematical formalization adapted from the `arXiv:2610.12353v1` LaTeX preprint; definitions, theorem statements, proofs, and counterexamples have been translated into Lean 4.
* **Non-Endorsement Notice**: Nothing in this formalization implies that the original authors endorse this adaptation or any use made of it.
