# Counting Solutions to the Quadratic Determinant Equation (`arXiv:2605.15434v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonathan Chapman and Akshat Mudgal, *Counting solutions to the quadratic determinant equation* (`arXiv:2605.15434v1`, May 2026).

## Formalization Notes

During the Lean 4 formalization of `QuadraticDeterminantPaper_arXiv.tex` (`arXiv:2605.15434v1`, submitted 14 May 2026), several localized sign, integration-limit, and domain-bound discrepancies were identified in intermediate statements and closed-form density expressions. None of these affect the main asymptotic results (Theorem 1.1, Corollary 1.2, Theorem 1.3, and Corollary 1.4). Each item below records the compiled TeX location, the mathematical discrepancy, the compiling counterexample theorem in `namespace Papers.arxiv_2605_15434`, and the repaired Lean theorem.

1. **Truncated Fourier sign for the sawtooth function (Section 2, Lemma 2.2, `QuadraticDeterminantPaper_arXiv.tex:308–313`)**
   - *Source statement*: For $\psi(\theta) = \theta - \lfloor \theta \rfloor - 1/2$ (Eq. (2.1)) and $Q \ge 1$, Lemma 2.2 writes
     $$\psi(\theta) = \sum_{0 < |h| \le Q} \frac{e(\theta h)}{2\pi i h} + O\!\left(\min\!\left\{1, \frac{1}{Q\|\theta\|}\right\}\right).$$
   - *Discrepancy*: Because $\psi(\theta) = -\sum_{m=1}^\infty \frac{\sin(2\pi m \theta)}{\pi m} = -\sum_{h \ne 0} \frac{e(\theta h)}{2\pi i h}$ for $\theta \notin \mathbb{Z}$, the truncated Fourier series requires a leading minus sign. At $\theta = 1/4$ (where $\|\theta\| = 1/4$), $\psi(1/4) = -1/4$ whereas $\sum_{0 < |h| \le Q} \frac{e(h/4)}{2\pi i h}$ is nonnegative and converges to $+1/4$, so the difference is at least $1/4$ in absolute value for all $Q \ge 1$.
   - *Counterexample & repair*: Witnessed by `not_sawtooth_fourier_approx_pos_sign` and repaired with the minus sign in `sawtooth_fourier_approx` (`Preliminaries.lean`). All downstream applications in Sections 6 and 8 take absolute values of the exponential sum and are unaffected.

2. **Shifted endpoint sign in Section 4 (`QuadraticDeterminantPaper_arXiv.tex:611–613`)**
   - *Source statement*: Given coprime $u, v \in [N/d]$ with $b_0 v \equiv -h/d \pmod{u}$ and $a_0 = (h/d + b_0 v)/u$, line 612 writes
     $$V' = V + \frac{a_0}{v} = \min\!\left\{\frac{N}{v}, \frac{N}{u} - \frac{h/d}{uv}\right\}, \qquad U' = U + \frac{a_0}{v} = \max\!\left\{\frac{1}{v}, \frac{1}{u} - \frac{h/d}{uv}\right\}.$$
   - *Discrepancy*: Since $\frac{a_0}{v} - \frac{b_0}{u} = \frac{a_0 u - b_0 v}{uv} = +\frac{h/d}{uv}$, the second arguments in $V'$ and $U'$ carry $+\frac{h/d}{uv}$ rather than $-\frac{h/d}{uv}$ (matching the subsequent piecewise formula Eq. (4.3) on lines 619–626, which uses the $+\frac{h/d}{uv}$ sign).
   - *Counterexample & repair*: Witnessed at $(u, v, N, h/d) = (5, 3, 10, 2)$ by `not_diffUpperV_sub_diffLowerU_paper` and repaired in `diffUpperV_sub_diffLowerU` (`ProgressionSetup.lean`).

3. **Integration limit in Lemma 5.5 for $0 < \lambda < 1$ (`QuadraticDeterminantPaper_arXiv.tex:803–814, 831–833`)**
   - *Source statement*: For $0 < \lambda < 1$, Lemma 5.5 states $J(\lambda) = \lambda(\log^2 \lambda - 2\log\lambda + 2 - \mathrm{Li}_2(\lambda))$.
   - *Discrepancy*: On lines 831–832, substituting $\alpha = \lambda t$ into $-\int_0^\lambda \frac{(\lambda - \alpha)(\log\lambda - \log(\lambda - \alpha))}{\alpha}\,d\alpha$ maps the upper integration limit $\alpha = \lambda$ to $t = 1$ rather than $t = \lambda$, giving $I_3 = \lambda + \lambda \int_0^1 \frac{(1 - t)\log(1 - t)}{t}\,dt = \lambda(2 - \mathrm{Li}_2(1)) = \lambda(2 - \zeta(2))$ and hence
     $$J(\lambda) = \lambda(\log^2 \lambda - 2\log\lambda + 2 - \zeta(2)) \qquad (0 < \lambda < 1).$$
   - *Counterexample & repair*: Witnessed at $\lambda = 1/2$ by `not_addRealDensity_half_eq_paper` and repaired in `addRealDensity_eq_of_mem_Ioo` (`DilogarithmFormulae.lean`).

4. **Logarithmic integral and even symmetry in Lemma 5.6 (`QuadraticDeterminantPaper_arXiv.tex:866–872, 890–893`)**
   - *Source statement*: For $0 < |\lambda| < 1$, Lemma 5.6 states
     $$K(\lambda) = \lambda\bigl(\mathrm{Li}_2(\lambda) - \zeta(2) + \tfrac{1}{2}\log^2\lambda\bigr) + (1 - \lambda)\bigl(\lambda\log\lambda - \log(1 - \lambda) + 2\bigr).$$
   - *Discrepancy*: On lines 890–892, for $0 < \lambda < 1$, the substitution $\alpha = \lambda / t$ in $\int_\lambda^1 \frac{\log(\alpha - \lambda)}{\alpha}\,d\alpha$ gives $\int_\lambda^1 \frac{\log\lambda}{t}\,dt = -\log^2\lambda$ rather than $-\lambda\log\lambda$; combining $-\log^2\lambda + \frac{1}{2}\log^2\lambda = -\frac{1}{2}\log^2\lambda$ and extending to $-1 < \lambda < 0$ via the even symmetry $K(-\lambda) = K(\lambda)$ gives
     $$K(\lambda) = |\lambda|\bigl(\mathrm{Li}_2(|\lambda|) - \zeta(2) - \tfrac{1}{2}\log^2|\lambda|\bigr) + |\lambda|\log|\lambda| + (1 - |\lambda|)\bigl(-\log(1 - |\lambda|) + 2\bigr).$$
   - *Counterexample & repair*: Witnessed at $\lambda = 1/2 \in (0, 1)$ by `not_diffRealDensity_half_eq_paper` and repaired in `diffRealDensity_eq_of_abs_mem_Ioo` (`DilogarithmFormulae.lean`).

5. **Closed-form expression for $\sigma_\infty(\lambda)$ on $(0, 1)$ and negative-$\lambda$ orthant remark in Proposition 1.5 (`QuadraticDeterminantPaper_arXiv.tex:235–238, 908–910`)**
   - *Source statement*: For $\lambda \in (0, 1)$, lines 237–238 state $\sigma_\infty(\lambda) = 16 - 8(1-\lambda)\log(1-\lambda) + 4\lambda(\mathrm{Li}_2(\lambda) - 2(1+\zeta(2)) - 2\lambda\log\lambda + 2(1-\lambda)\log^2\lambda)$, and lines 908–910 write $\sigma_\infty(\lambda) = 4 J(\lambda) + 8 K(\lambda)$ for all $\lambda \in \mathbb{R}$.
   - *Discrepancy*: Substituting the repaired expressions for $J(\lambda)$ and $K(\lambda)$ into $\sigma_\infty(\lambda) = 4 J(\lambda) + 8 K(\lambda)$ for $\lambda \in (0, 1)$, all $\log\lambda$ and $\log^2\lambda$ terms cancel to give
     $$\sigma_\infty(\lambda) = 16 - 8\lambda - 8(1 - \lambda)\log(1 - \lambda) + 8\lambda\,\mathrm{Li}_2(\lambda) - 12\lambda\,\zeta(2) \qquad (\lambda \in (0, 1)).$$
     In addition, on $[-1, 1]^4$ the four orthants with $x_1 x_4 < 0 < x_2 x_3$ contribute $4 J(-\lambda)$, so $\sigma_\infty(\lambda) = 4 J(\lambda) + 4 J(-\lambda) + 8 K(\lambda)$ on $\mathbb{R}$, which reduces to $4 J(\lambda) + 8 K(\lambda)$ for $\lambda \ge 0$ (including all $\lambda > 0$ in the statement of Proposition 1.5). The values $\sigma_\infty(1) = 8 - 4\zeta(2)$ and $\sigma_\infty(\lambda)$ on $(1, 2)$ match the source verbatim.
   - *Counterexamples & repairs*: Witnessed at $\lambda = 1/2$ by `not_sigmaInf_half_eq_paper` (`DilogarithmFormulae.lean`) and at $\lambda = -1$ by `not_sigmaInf_neg_one_eq_four_add_eight` (`MainTheorems.lean`); repaired in `sigmaInf_eq_of_mem_Ioo` (`DilogarithmFormulae.lean`) and `sigmaInf_eq` / `sigmaInf_eq_four_add_eight` (`ArchimedeanDensity.lean`).

6. **Two-sided magnitude bound $|r_1|, |r_2| \le N^{10}$ in Lemmas 6.3 and 8.1 (`QuadraticDeterminantPaper_arXiv.tex:950–953, 1102–1105`)**
   - *Source statement*: Lemmas 6.3 and 8.1 write "Let $r_1, r_2 \le N^{10}$ be some non-zero integers."
   - *Discrepancy*: As noted in the proof of Lemma 6.2 (`QuadraticDeterminantPaper_arXiv.tex:982`, where $r, q \in [-N^{10}, N^{10}]$), the two-sided bound $|r_1|, |r_2| \le N^{10}$ is required so that $\gcd(|s r_2|, u)^\varepsilon$ and $\tau(|r_2|)$ are $O_\varepsilon(N^{O(\varepsilon)})$. Under one-sided bounds $r_1, r_2 \le N^{10}$, choosing $d = 1$, $I_u = [1, u]$, $r_1 = -1$, and $r_2 = -N!$ yields $r_2 \overline{v} \equiv 0 \pmod{u}$ for every $1 \le u \le N$, producing a sum of magnitude $\gg \sum_{u \le N} \varphi(u) \gg N^2$.
   - *Counterexample & repair*: Witnessed for both Lemma 6.3 and Lemma 8.1 by `not_sum_interval_sawtooth_inv_le_of_le_only` and repaired with `r₁.natAbs ≤ N ^ 10` and `r₂.natAbs ≤ N ^ 10` in `sum_interval_sawtooth_inv_le` and `sum_complete_interval_sawtooth_inv_le` (`SawtoothSums.lean`).

7. **Lower bound $N \ge 2$ in Lemma 7.1 (`QuadraticDeterminantPaper_arXiv.tex:1028–1033`)**
   - *Source statement*: Lemma 7.1 states for all $N \in \mathbb{N}$, $\lambda \in [0, 2)$, and $\Delta \in \mathbb{Z} \cap [-N^2, N^2]$ that $\sigma_\infty(\lambda + \Delta / N^2) = \sigma_\infty(\lambda) + O(|\Delta| \log^2(N) / N^2)$.
   - *Discrepancy*: At $N = 1$, $\log(1) = 0$ makes the right-hand side vanish while taking $\lambda = 0$ and $\Delta = 1$ gives $|\sigma_\infty(1) - \sigma_\infty(0)| = |(8 - 4\zeta(2)) - 16| = 8 + 4\zeta(2) > 0$. Requiring $N \ge 2$ (as in Lemma 3.1) restores the bound without affecting Corollary 1.2 or Theorem 1.3.
   - *Counterexample & repair*: Witnessed at $(N, \lambda, \Delta) = (1, 0, 1)$ by `not_sigmaInf_shift_bound_at_one` (`DilogarithmFormulae.lean`) and repaired with $2 \le N$ in `sigmaInf_shift_bound` (`ArchimedeanDensity.lean`).

## Source & Attribution

- **Title**: *Counting solutions to the quadratic determinant equation*
- **Author(s)**: Jonathan Chapman, Akshat Mudgal
- **Copyright**: Copyright © 2026 Jonathan Chapman, Akshat Mudgal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15434 (`arXiv:2605.15434`, version `arXiv:2605.15434v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries in `arXiv:2605.15434v1` are formalized inside `namespace Papers.arxiv_2605_15434` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional hypotheses. Minor statement discrepancies found during formalization — together with compiling counterexamples and amended statements — are documented in `## Formalization Notes`.

## Headline Declarations

| Paper item | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Counting functions $Q(\mathbf{x})$, $d'(n)$, $T(h, N)$ | `quadDet`, `restrictedDivisor`, `solCount`, `solCount_eq_sum_restrictedDivisor` | `Preliminaries.lean` |
| Local densities $\sigma_p(h)$, $\mathfrak{S}_h$, $\sigma_\infty(\lambda)$ & error $E(h, N)$ | `pAdicQuadDetCount`, `sigmaP`, `singularSeries`, `sigmaInf`, `realDilog`, `quadDetError` | `Defs.lean` |
| Theorem 1.1 | `solCount_asymptotic`, `abs_solCount_sub_mainTerm_le` | `MainTheorems.lean` |
| Corollary 1.2 | `solCount_shift_asymptotic`, `abs_solCount_sub_shifted_mainTerm_le` | `MainTheorems.lean` |
| Theorem 1.3 | `abs_solCount_near_sq_sub_le` | `MainTheorems.lean` |
| Corollary 1.4 | `abs_quadDetError_le` | `MainTheorems.lean` |
| Proposition 1.5 | `singularSeries_and_sigmaInf_eq`, `singularSeries_eq`, `sigmaInf_eq_of_mem_Ioo`, `sigmaInf_one`, `sigmaInf_eq_of_mem_Ioo_one_two`, `sigmaInf_pos_and_le` | `MainTheorems.lean`, `SingularSeries.lean`, `DilogarithmFormulae.lean` |
| Section 2 Preliminaries (Lemmas 2.1–2.4) | `sum_gcd_le`, `sawtooth_fourier_approx`, `norm_ramanujanSum_le`, `norm_kloostermanSum_le`, `norm_incompleteKloostermanSum_le` | `Preliminaries.lean` |
| Section 3 Additive main term (Lemmas 3.1–3.2, Prop. 3.3) | `sum_integral_abs_addKernelF_sub_le`, `abs_addIntegralS_sub_le`, `abs_addSolCount_sub_main_add_error_le` | `MainTermAsymptotics.lean` |
| Section 4 Difference main term (Prop. 4.1) | `mul_diffKernelF_eq`, `sum_integral_abs_diffKernelG_sub_le`, `abs_diffIntegralT_sub_le`, `abs_diffSolCount_sub_main_add_error_le` | `DifferenceMainTerm.lean` |
| Section 5 Singular series & real densities (Lemmas 5.1–5.6) | `pAdicSolCount_eq`, `tendsto_sigmaP`, `hyperbolaStripMeasure_le`, `abs_addRealDensityApprox_sub_le`, `abs_diffRealDensityApprox_sub_le`, `continuousOn_realDilog`, `realDilog_add_one_sub`, `addRealDensity_eq_of_mem_Ioo`, `addRealDensity_eq_of_mem_Ioo_one_two`, `diffRealDensity_eq_of_abs_mem_Ioo` | `SingularSeries.lean`, `LocalDensities.lean`, `DilogarithmFormulae.lean` |
| Section 6 General error bounds (Lemmas 6.1–6.3) | `addIntegerLowerBound_sum_le`, `diffIntegerLowerBound_sum_le`, `sum_interval_sawtooth_inv_le`, `addSawtoothUpper_sum_le`, `abs_addErrorTerm_le`, `abs_diffErrorTerm_le` | `SawtoothSums.lean`, `GeneralErrorBounds.lean` |
| Section 7 Sign decomposition & density shift (Eq. 7.1, Lemma 7.1) | `abs_solCount_sub_four_add_eight_diff_le`, `sigmaInf_shift_bound`, `abs_sigmaInf_sub_le_of_real` | `SignDecomposition.lean`, `ArchimedeanDensity.lean` |
| Section 8 Near-square bounds (Lemma 8.1, Eqs. 8.1–8.2) | `diffSolCount_near_sq_le`, `sum_complete_interval_sawtooth_inv_le`, `abs_addErrorTerm_near_sq_le` | `SignDecomposition.lean`, `SawtoothSums.lean`, `GeneralErrorBounds.lean` |

## Module Overview

- [`Preliminaries.lean`](Papers/arxiv_2605_15434/Preliminaries.lean): Counting definitions, restricted divisor-correlation identity, divisor-averaged $\gcd$ sum, sawtooth Fourier expansion, Ramanujan sum bounds, Estermann–Weil and Hooley incomplete Kloosterman bounds, and partial Möbius series tail.
- [`ProgressionSetup.lean`](Papers/arxiv_2605_15434/ProgressionSetup.lean): Modular arithmetic progression decompositions into main terms $\mathcal{M}(h, N)$ and error terms $\mathcal{E}(h, N)$ for additive-type ($a x + b y = h$) and difference-type ($a x - b y = h$) positive solutions.
- [`Defs.lean`](Papers/arxiv_2605_15434/Defs.lean): Local $p$-adic solution counts and densities $\sigma_p(h)$, singular series $\mathfrak{S}_h$, Archimedean densities $J(\lambda)$, $K(\lambda)$, $\sigma_\infty(\lambda)$, real dilogarithm `realDilog` (via `TauCeti.Polylog.polylog 2`), and near-square error `quadDetError`.
- [`MainTermAsymptotics.lean`](Papers/arxiv_2605_15434/MainTermAsymptotics.lean): Section 3 continuous progression kernel $F_N$, Möbius-inversion expansion, discrete-to-integral approximation, rescaling to $J(\lambda)$, and Proposition 3.3.
- [`DifferenceMainTerm.lean`](Papers/arxiv_2605_15434/DifferenceMainTerm.lean): Section 4 piecewise kernel $G_N$, integral $T_N$, and Proposition 4.1.
- [`SawtoothSums.lean`](Papers/arxiv_2605_15434/SawtoothSums.lean): Endpoint linear branch equivalences, Lemma 6.1 congruence sums, Lemma 6.3 incomplete Kloosterman sawtooth bound, and Lemma 8.1 near-complete Ramanujan sawtooth bound.
- [`GeneralErrorBounds.lean`](Papers/arxiv_2605_15434/GeneralErrorBounds.lean): Lemma 6.2 and $O_\varepsilon(N^{3/2 + \varepsilon})$ bounds for $\mathcal{E}(h, N)$ and $\mathcal{E}_-(h, N)$, together with the Section 8 near-square $O_\varepsilon(N^{1 + \varepsilon} + N^\varepsilon |h - N^2|)$ bound for $\mathcal{E}(h, N)$.
- [`SingularSeries.lean`](Papers/arxiv_2605_15434/SingularSeries.lean): Lemma 5.1 local $p$-adic counts modulo $p^k$ and Euler product evaluation $\mathfrak{S}_h = \zeta(2)^{-1} \sum_{d \mid h} d^{-1}$.
- [`LocalDensities.lean`](Papers/arxiv_2605_15434/LocalDensities.lean): Lemma 5.2 hyperbolic strip estimate and quantitative $O(\eta (\log(2/\eta))^2)$ convergence of $J_\eta(\lambda) \to J(\lambda)$ and $K_\eta(\lambda) \to K(\lambda)$.
- [`ArchimedeanDensity.lean`](Papers/arxiv_2605_15434/ArchimedeanDensity.lean): 16-orthant decomposition of $[-1, 1]^4$ for $\sigma_\infty(\lambda)$ and Lemma 7.1 Lipschitz shift estimates.
- [`DilogarithmFormulae.lean`](Papers/arxiv_2605_15434/DilogarithmFormulae.lean): Lemma 5.4 dilogarithm properties and closed-form evaluations of $J(\lambda)$, $K(\lambda)$, and $\sigma_\infty(\lambda)$ (Lemmas 5.5–5.6 and Proposition 1.5).
- [`SignDecomposition.lean`](Papers/arxiv_2605_15434/SignDecomposition.lean): Zero-coordinate divisor bound, 16-sign decomposition $T(h, N) = 4 T_+(h, N) + 8 T_-(h, N) + O_\varepsilon(N^{1 + \varepsilon})$, and Section 8 near-square bound on $T_-(h, N)$.
- [`MainTheorems.lean`](Papers/arxiv_2605_15434/MainTheorems.lean): Proofs of Theorem 1.1, Corollary 1.2, Theorem 1.3, Corollary 1.4, Proposition 1.5 (Eq. (1.4)), and non-vacuity checks.
