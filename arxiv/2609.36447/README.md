# Derivation of the General Solution of the Black-Scholes Boundary-Value Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors:** ByoungSeon Choi, M. Y. Choi
- **Source:** `arXiv:2609.36447v1` (<https://arxiv.org/abs/2609.36447>)
- **Root Lean Module:** `Papers.arxiv_2609_36447` (`Papers/arxiv-2609.36447.lean`)
- **Namespace:** `Papers.arxiv_2609_36447`

## Scope

All mathematical definitions, lemmas, propositions, and theorems from Sections 1–3 and
Appendices A–E of `arXiv:2609.36447v1` are formalized and proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s. The
formalization covers finite Hermite expansions of arbitrary truncation order $M \in \mathbb{N}$
and arbitrary parameter vectors $\pmb{\eta}, \pmb{\zeta} \in \mathbb{R}^{M+1}$, built directly on
canonical `Mathlib` and `TauCeti` Gaussian, Hermite, and Black–Scholes carriers.

## Section-to-Module Mapping

| Paper Section / Appendix | Equations / Lemmas | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| **Section 1: Introduction** | Black–Scholes PDE `(1)`, terminal condition `(2)`, Black–Scholes formula `(3)`–`(5)` | [`Basic.lean`](Papers/arxiv_2609_36447/Basic.lean): `bsPdeResidual`, `IsBlackScholesSolution`, `HasCallTerminalCondition`, `HasAllSpotCallTerminalCondition`, `d1`, `d2`, `wBS`, `wBS_isBlackScholesSolution`, `wBS_hasAllSpotCallTerminalCondition` |
| **Section 2: General Solution (KFP Reduction)** | Parameter `k` `(6)`, variable change `(7)`–`(8)`, KFP PDE `(9)`, initial condition `(10)`, fundamental solution `(11)` | [`Basic.lean`](Papers/arxiv_2609_36447/Basic.lean): `kParam`, `yOfW`, `wOfY`, `kfpPdeResidual`, `IsHeatSolution`, `wOfY_isBlackScholesSolution_of_isHeatSolution`, `yOfW_isHeatSolution_of_isBlackScholesSolution`, `yInit`, `yFund` |
| **Section 2 & Appendix A: Hermite Kernel** | Perturbed kernel `q^{\pmb{\eta}}` `(12)`, unit mass `(13)`, heat modes `I_l` `(14)`, `y^{\pmb{\eta}}` `(15)`, Appendix A `(A.1)`–`(A.4)` | [`Hermite.lean`](Papers/arxiv_2609_36447/Hermite.lean): `He`, `kernelMode`, `kernelMode_heat_pde`; [`HeatKernelSolution.lean`](Papers/arxiv_2609_36447/HeatKernelSolution.lean): `qEta`, `integral_qEta_eq_one`, `qEta_isHeatSolution`, `integralI`, `yEta`, `yEta_isHeatSolution` |
| **Section 2 & Appendices B–C: Explicit Modes** | Lemma 1 `(B.1)`–`(B.10)`, Lemma 2 `(C.1)`–`(C.4)`, `J_l` `(16)`–`(17)`, `B_l` `(18)`, `J_0`–`J_4` `(19)`–`(23)`, `w^{\pmb{\eta}}` `(24)` | [`ExplicitFormulas.lean`](Papers/arxiv_2609_36447/ExplicitFormulas.lean): `integralI1_eq`, `integralI2_eq`, `lemma_canonical_a`, `lemma_canonical_b`, `lemma_canonical_c`, `homogTermB`, `modeJ`, `modeJ_eq`, `modeJ_zero_eq_wBS`, `modeJ_one_eq`–`modeJ_four_eq`, `wEta`, `wEta_isBlackScholesSolution` |
| **Section 2 & Appendix D: Canonical Form** | Canonical expansion `(25)`, coefficients `b_{l,i}` `(26)`, `w^{\pmb{\zeta}}` `(27)`, basis modes `c_m` `(28)`, Appendix D `(D.1)`–`(D.5)` | [`CanonicalForm.lean`](Papers/arxiv_2609_36447/CanonicalForm.lean): `canonicalCoeffB`, `He_neg_d1_eq`, `He_neg_d2_eq`, `homogTermB_eq_canonical`, `basisMode`, `wZeta`, `zetaOfEta`, `wEta_eq_wZeta`, `basisMode_isBlackScholesSolution`, `wZeta_isBlackScholesSolution` |
| **Section 2 & Appendix E: Terminal & Strike Analysis** | Terminal limits `(29)`–`(30)`, Appendix E `(E.1)`, odd modes at `x_t = K`, `c_0` blowup at `x_t = K` | [`TerminalAndPutCall.lean`](Papers/arxiv_2609_36447/TerminalAndPutCall.lean): `tendsto_basisMode_maturity_zero`, `tendsto_basisMode_tau_zero`, `wZeta_hasCallTerminalCondition`, `wEta_hasCallTerminalCondition`, `basisMode_at_strike_of_odd`, `wZeta_hasAllSpotCallTerminalCondition_of_even_zero`, `basisMode_zero_tendsto_top_at_strike` |
| **Section 3: Conclusions and Comments** | Non-uniqueness / Law of One Price, put–call parity `p^{\pmb{\zeta}}` `(31)`–`(32)` | [`TerminalAndPutCall.lean`](Papers/arxiv_2609_36447/TerminalAndPutCall.lean): `pZeta`, `wZeta_sub_pZeta`, `pZeta_eq`, `pZeta_isBlackScholesSolution`, `pZeta_hasPutTerminalCondition`, `exists_distinct_bs_call_solutions` |

## Formalization Notes

1. **Section 2, line 334 (`CC_SolutionDerivationMM.tex`, `arXiv:2609.36447v1`) — Joint continuity up to the terminal boundary `(K, T)` for odd-mode solutions:**
   - **Source statement:** After noting that $c_m(K, t) = 0$ for every odd $m$ and hence that setting $\zeta_0 = \zeta_2 = \zeta_4 = \cdots = 0$ yields $\lim_{\tau \downarrow 0} w^{\pmb{\zeta}}(x_t, t) = [x_t - K]^+$ even at $x_t = K$, the text states: *"Accordingly, we have the full solution $w^{\pmb{\zeta}}(x_t, t) = w^{BS}(x_t, t) + \sum_{l=1}^L \zeta_{2l-1} c_{2l-1}(x_t, t)$, which is continuous like the Black-Scholes option valuation formula."*
   - **Clarification:** On the open pricing domain $(0, \infty) \times (-\infty, T)$, every $w^{\pmb{\zeta}}(x_t, t)$ is indeed jointly continuous (`continuousOn_wZeta_interior` in [`TerminalAndPutCall.lean`](Papers/arxiv_2609_36447/TerminalAndPutCall.lean)), and for every fixed $x_t > 0$ (including $x_t = K$) the directional terminal limit $\lim_{t \uparrow T} w^{\pmb{\zeta}}(x_t, t) = [x_t - K]^+$ holds when all even coefficients vanish (`wZeta_hasAllSpotCallTerminalCondition_of_even_zero`). However, unlike the Black–Scholes call formula $w^{BS}$—whose extension to $(0, \infty) \times (-\infty, T]$ by $[x - K]^+$ at $t = T$ is jointly continuous everywhere including at $(K, T)$—the maturity-extended odd-mode solution $w^{BS}(x_t, t) + \sum_{l=1}^L \zeta_{2l-1} c_{2l-1}(x_t, t)$ is **not** jointly continuous at $(K, T)$ whenever any odd coefficient $\zeta_{2l-1}$ is nonzero. Along parabolic rays $x_t = K \exp(z_0 v \sqrt{T - t})$ with $He_{2l-1}(z_0) \neq 0$, one has $(x_t, t) \to (K, T)$ while $|c_{2l-1}(x_t, t)| \sim |He_{2l-1}(z_0)| n(z_0) / (v \sqrt{T - t})^{2l} \to \infty$.
   - **Lean counterexample and sharp characterization:** [`not_continuousAt_bs_plus_basisMode_one_at_strike_maturity`](Papers/arxiv_2609_36447/TerminalAndPutCall.lean) constructs an explicit proof for all $r \in \mathbb{R}$, $v > 0$, $K > 0$, $T \in \mathbb{R}$ that extending $w^{BS} + c_1$ to $t = T$ by $\max(x - K, 0)$ fails to be continuous at $(K, T)$ along $(x_n, t_n) = (K \exp(v / (n + 1)), T - 1 / (n + 1)^2) \to (K, T)$, while [`continuousOn_wZeta_interior`](Papers/arxiv_2609_36447/TerminalAndPutCall.lean) and [`wZeta_hasAllSpotCallTerminalCondition_of_even_zero`](Papers/arxiv_2609_36447/TerminalAndPutCall.lean) establish the exact interior continuity and pointwise all-spot terminal convergence.

## Source & Attribution

- **Title:** *Derivation of the General Solution of the Black-Scholes Boundary-Value Problem*
- **Authors:** ByoungSeon Choi, M. Y. Choi
- **Copyright Notice:** Copyright © 2026 ByoungSeon Choi, M. Y. Choi (retained under CC BY 4.0)
- **Source Hyperlink & Identifier:** <https://arxiv.org/abs/2609.36447> (`arXiv:2609.36447v1`)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical license text at <https://creativecommons.org/licenses/by/4.0/> and full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties:** As stated in Section 5 of the `CC BY 4.0` license (<https://creativecommons.org/licenses/by/4.0/legalcode>), the licensed material is offered as-is and as-available, without representations or warranties of any kind.
- **Adaptation Notice:** The Lean 4 source files (`Papers/arxiv-2609.36447.lean` and `Papers/arxiv-2609.36447/*.lean`) and accompanying documentation (`README.md`) in this directory constitute an AI-generated formalization adapted and translated from the source preprint `arXiv:2609.36447v1`.
- **Non-Endorsement Notice:** No endorsement of this formalization by the original authors or licensors is implied.
