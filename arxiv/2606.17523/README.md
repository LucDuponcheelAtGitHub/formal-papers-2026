# Beyond IGO-Flow: Toward Convergence Analysis of IGO in Continuous Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Beyond IGO-Flow: Toward Convergence Analysis of IGO in Continuous Spaces* by Ryosuke Kimura and Youhei Akimoto (`arXiv:2606.17523`).

## Formalization Notes

Paper: Ryosuke Kimura and Youhei Akimoto, *"Beyond IGO-Flow: Toward Convergence Analysis of IGO in Continuous Spaces"*, `arXiv:2606.17523` (https://arxiv.org/abs/2606.17523).

### 1. Upper-tail inequality direction in the displayed $q$-quantile set (`IGO.tex`, lines 40–48)

- **Source location**: `camera_ready/IGO.tex`, lines 40–48 (Section 3.2, Eq. (5) in `arXiv:2606.17523`):
  $$\kappa_t^q = \sup\Bigl\{ u \in \mathbb{R} : \Pr_{x \sim P_t}\!\bigl(f(x) \le u\bigr) \ge q \;\text{and}\; \Pr_{x \sim P_t}\!\bigl(f(x) \ge u\bigr) \le 1 - q \Bigr\}.$$
- **Note**: Under any atomless distribution — and in particular under every nondegenerate multivariate Gaussian search distribution $P_t = \mathcal{N}(m_t, C_t)$ ($C_t \succ 0$) on a strongly convex quadratic objective $f(x) = x^\top A x$ ($A \succ 0$) on $\mathbb{R}^d$ ($d \ge 1$) — singletons have measure zero, so $\Pr_{x \sim P_t}(f(x) \ge u) = 1 - \Pr_{x \sim P_t}(f(x) \le u)$. Consequently, the second condition $\Pr_{x \sim P_t}(f(x) \ge u) \le 1 - q$ is equivalent to the first condition $\Pr_{x \sim P_t}(f(x) \le u) \ge q$. Every $u \ge F_{P_t}^{-1}(q)$ therefore belongs to the displayed set, making it equal to $[F_{P_t}^{-1}(q), \infty)$ and unbounded above in $\mathbb{R}$, rather than defining the finite $q$-quantile threshold satisfying $\Pr_{x \sim P_t}(f(x) \le \kappa_t^q) = q$ in Eq. (7).
- **Counterexample in Lean**: `Papers.arxiv_2606_17523.not_bddAbove_literalQuantileSet` (in `Papers/arxiv_2606_17523/CovarianceConvergence.lean`) proves that for every nonempty finite index type $\iota$, positive definite matrices $A, C \succ 0$, mean vector $m$, and quantile level $q \in (0, 1)$, the literal set `literalQuantileSet (multivariateGaussian m C) (quadObj A) q` is not bounded above in $\mathbb{R}$; `Papers.arxiv_2606_17523.not_bddAbove_literalQuantileSet_fin_one` instantiates this on $\iota = \mathrm{Fin}\ 1$, $A = 1$, $m = 0$, $C = 1$, and $q = 1/2$.
- **Formalized statement**: Reversing the upper-tail inequality to the standard quantile condition $\Pr_{x \sim P_t}(f(x) \ge u) \ge 1 - q$ (`Papers.arxiv_2606_17523.quantileSet`) makes the set equal to the singleton pushforward quantile (`Papers.arxiv_2606_17523.quantileSet_eq_singleton`), so its supremum `Papers.arxiv_2606_17523.quantileThreshold` equals `((multivariateGaussian m C).map (quadObj A)).quantile q` (`Papers.arxiv_2606_17523.quantileThreshold_eq_quantile`) and satisfies all downstream identities used throughout Sections 3 and 4.

## Source & Attribution

- **Title**: *Beyond IGO-Flow: Toward Convergence Analysis of IGO in Continuous Spaces*
- **Author(s)**: Ryosuke Kimura, Youhei Akimoto
- **Copyright**: Copyright © 2026 Ryosuke Kimura, Youhei Akimoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.17523 (`arXiv:2606.17523v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, corollaries, and appendix proofs of `arXiv:2606.17523` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems:

- **Unconditional covariance convergence**: For every dimension $d \ge 1$, symmetric positive definite Hessian $A \succ 0$, initial mean $m_0 \in \mathbb{R}^d$, initial covariance $C_0 \succ 0$, quantile level $q \in (0, 1)$, and learning rate $\tau \in (0, 1]$, the discrete-time Gaussian IGO trajectory preserves $C_t \succ 0$, decreases the expected objective $V(P_t)$ monotonically, satisfies $\sum_{t=0}^\infty \sqrt{\mu_{t,(2)}} < \infty$ and $\mu_{t,(2)} \to 0$, and satisfies $A C_t \to 0$, $C_t \to 0$, and $\lim_{t \to \infty} V(P_t) = \lim_{t \to \infty} m_t^\top A m_t = V' \ge 0$. All cited moment and covariance inequalities used in the proofs (the fourth cumulant identity and universal bound $\mu_{(4)} \le 15 \mu_{(2)}^2$ for Gaussian quadratic forms, the improved Chebyshev sublevel covariance inequality, and the fourth-moment pairwise absolute-difference lower bound) are proved from first principles under standard Lean axioms.
- **Conditioned mean convergence and intended-domain witnesses**: Following Section 4.3 of the paper, convergence of the mean vector $m_t \to 0$ (and hence $(m_t, C_t) \to (0, 0)$) for $q \in (0, 1/2)$ and $\tau \in (0, \tau_{\mathrm{crit}}(q))$ is proved under the paper's explicit condition-number frequency hypothesis (`CondNumFreqAssumption`, corresponding to `\label{asup:cond_num_lemma_assumption}`). We additionally verify `CondNumFreqAssumption` unconditionally in Lean for (1) arbitrary initial means $m_0$ (including concrete $m_0 \ne 0$) in dimension $d = 1$, and (2) the exact $O(d)$-invariant scaled-inverse covariance manifold $\{(0, c A^{-1}) : c > 0\}$ in arbitrary dimension $d \ge 1$ for arbitrary anisotropic $A \succ 0$ (instantiated concretely on $d = 2$ with $A = \mathrm{diag}(1, 2)$). As noted in Section 5 of the paper, discharging Assumption 1 unconditionally for arbitrary nonzero initial means in dimensions $d \ge 2$ remains an open research problem, and Figure 1 presents illustrative numerical simulations rather than formal statements.
- **Quantile set upper-tail inequality repair**: In Section 3.2 (Eq. (5), `IGO.tex` lines 40–48), the displayed upper-tail condition writes $\Pr(f(x) \ge u) \le 1 - q$ instead of $\Pr(f(x) \ge u) \ge 1 - q$; see `## Formalization Notes` for the counterexample (`not_bddAbove_literalQuantileSet`) and singleton quantile characterization (`quantileSet_eq_singleton`, `quantileThreshold_eq_quantile`).

## Module Organization

| Module | Paper Sections & Appendices | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_17523/GaussianQuadratic.lean` | Section 4 intro, Section 4.2, Appendix A | Strongly convex quadratic objective `quadObj`, matrix-square-root sandwiches `scaledCov` and `whitenedObj`, spectral extrema `lambdaMax`, `lambdaMin`, and `condNum`, exact first/second/fourth Gaussian quadratic form moments, universal bound $\mu_{(4)} \le 15 \mu_{(2)}^2$, and atomlessness and strict monotonicity of the pushforward cumulative distribution function. |
| `Papers/arxiv_2606_17523/TruncatedGaussian.lean` | Section 4.1, Section 4.3, Appendix B | Pairwise sublevel indicator norm identity, improved Chebyshev covariance bound, fourth-moment pairwise absolute-difference lower bound, standard normal quantile parameters (`stdNormalPdf`, `stdNormalCdf`, `alphaQuantile`, `lambdaScore`, `tauCrit`, `betaCoeff`), exact half-space truncated Gaussian moments, and asymptotic linearization of quadratically perturbed half-spaces. |
| `Papers/arxiv_2606_17523/CovarianceConvergence.lean` | Section 3, Section 4.1, Section 4.2, Section 4.3 | Rank-based and quantile-based truncation weights, Eq. (5) discrepancy analysis and quantile threshold repair, expectation-parameter natural-gradient step, multivariate Gaussian IGO dynamics (`igoStep`, `igoIter`, `igoMean`, `igoCov`, `igoDist`), positive-definiteness preservation, monotone expected-objective progress bound, covariance convergence $A C_t \to 0$ and $C_t \to 0$, and common limit $V'$ of $V(P_t)$ and $m_t^\top A m_t$. |
| `Papers/arxiv_2606_17523/CovarianceIncrement.lean` | Section 4.3 (`\label{eq:beta}`, invariant manifold discussion) | One-step covariance increment `covDelta`, Loewner lower bound $-\tau C \preceq \Delta_C(\theta)$, worst-case trace factor `gammaFactor` ($1 - \tau \le \gamma < 1$), and invariance of $\{(0, c A^{-1}) : c > 0\}$ with $\mathrm{Cond}(A C_t) = 1$. |
| `Papers/arxiv_2606_17523/AsymptoticExpansion.lean` | Section 4.3, Appendix B | Standardized coordinates and truncated moments along the IGO trajectory, asymptotic covariance update $\sqrt{A} C_{t+1} \sqrt{A}$ with $o(\lambda_{\max}(A C_t))$ remainder under bounded condition number when $V' > 0$, and conditioned trace expansion factor `rhoFactor` ($\rho > 1$). |
| `Papers/arxiv_2606_17523/MeanConvergence.lean` | Section 4.3 | Condition-number frequency predicate `CondNumFreqAssumption`, mean convergence $m_t \to 0$, joint iterate convergence $(m_t, C_t) \to (0, 0)$, unconditional 1D convergence for arbitrary $m_0$, and concrete 1D ($m_0 \ne 0$) and 2D anisotropic ($A = \mathrm{diag}(1, 2)$) instantiations. |
| `Papers/arxiv_2606_17523.lean` | Full paper | Top-level umbrella re-exporting all modules of the formalization. |

## Correspondence of Principal Results

| Paper Result | Lean Declaration(s) (`namespace Papers.arxiv_2606_17523`) |
|:--- |:--- |
| Eq. (5) quantile threshold & repair (`IGO.tex:40-48`) | `quantileSet_eq_singleton`, `quantileThreshold_eq_quantile`, `not_bddAbove_literalQuantileSet` |
| Eqs. (7)–(8) no-ties & weight normalization | `measure_quadObj_eq_quantileThreshold`, `measureReal_quadObj_le_quantileThreshold`, `integral_truncWeight_eq_one`, `truncWeight_eq_rankWeight` |
| Eqs. (13a)–(13b), (15) expectation-parameter & Gaussian IGO updates | `igoEtaUpdate_eq`, `igoStep_secondMoment_eq`, `posDef_igoCov` |
| Proposition 1 | `expectedObj_igoDist_succ_le`, `expectedObj_igoDist_succ_le_self`, `antitone_expectedObj_igoDist` |
| Proposition 2 | `exists_moment_bound_igoDist`, `tendsto_centralObjMoment_two_of_moment_bound`, `tendsto_centralObjMoment_two_zero`, `tendsto_mul_igoCov_zero` |
| Lemma 1 | `exists_tendsto_expectedObj_and_quadObj_igoMean`, `tendsto_expectedObj_limitObjValue`, `tendsto_quadObj_igoMean_limitObjValue` |
| Assumption 1 | `CondNumFreqAssumption`, `condNumThreshold_mem_Ioo`, `liminf_condNumFreq_mem_Icc` |
| Lemma 2 (`\label{lem:asymptotic_updates}` & Appendix B) | `isLittleO_scaledCov_igoCov_succ`, `eventually_norm_scaledCov_igoCov_succ_le`, `tendsto_igoNormThreshold`, `tendsto_igoStdFirstMoment`, `tendsto_igoStdSecondMoment` |
| Lemma 3 | `eventually_trace_igoCov_succ_ge_rhoFactor`, `exists_rho_trace_igoCov_succ_ge`, `one_lt_rhoFactor` |
| Proposition 3 | `tendsto_igoMean_zero`, `limitObjValue_eq_zero` |
| Corollary 1 | `tendsto_igoCov_zero`, `tendsto_igoMean_and_igoCov_zero`, `tendsto_igoIter_zero` |
| Appendix A Lemma | `centralObjMoment_four_le_fifteen_sq`, `centralObjMoment_four_multivariateGaussian`, `centralObjMoment_two_multivariateGaussian` |
