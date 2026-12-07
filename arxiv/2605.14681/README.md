# Mixing Time Lower Bound for $p$-Spin Glasses (`arXiv:2605.14681`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anouar Kouraich and Simone Warzel, *"Lower bound on the mixing time of $p$-spin glasses"* (`arXiv:2605.14681`, May 2026), constructed unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Every item below cites the compiled LaTeX source `main.tex` (`arXiv:2605.14681`), states the mathematical discrepancy, and identifies both the compiling Lean 4 counterexample (proved on canonical carriers satisfying all standing assumptions of the preprint) and the repaired formalized result.

1. **Covariance normalization factor in Eq. (`\label{eq:covariance}`, `main.tex:172`)**
   - **Printed statement**: With $H(\sigma) = -N^{-(p-1)/2} \sum_{j_1,\dots,j_p=1}^N g_{j_1,\dots,j_p} \sigma_{j_1}\cdots\sigma_{j_p}$ and $d(\sigma,\tau) = \sum_{j=1}^N |\sigma_j - \tau_j|/2$, Eq. `\eqref{eq:covariance}` prints $\mathbb{E}[H(\sigma)H(\tau)] = N(1 - d(\sigma,\tau)/(2N))^p =: N c_p(d(\sigma,\tau)/N)$.
   - **Note**: Because $\sigma_j \tau_j = 1 - 2 \cdot \mathbf{1}_{\sigma_j \neq \tau_j}$, one has $\sum_{j=1}^N \sigma_j \tau_j = N - 2 d(\sigma,\tau)$, so $\mathbb{E}[H(\sigma) H(\tau)] = N (1 - 2 d(\sigma,\tau)/N)^p$ (corresponding to $c_p(r) = (1 - 2r)^p$, which matches how $c_p(r)$ is used in Section 2). At $N = 2$ and $d(\sigma,\tau) = 1$, the actual covariance is $0$ for every $p \ge 1$, whereas $2(1 - 1/(2 \cdot 2))^p = 2(3/4)^p > 0$.
   - **Lean counterexample & repair** (`Papers/arxiv_2605_14681/Defs.lean`): `not_integral_pSpinHamiltonian_mul_eq_div_two` refutes the printed factor for all $p \ge 1$; `covarianceProfile` ($c_p(r) = (1 - 2r)^p$) and `integral_pSpinHamiltonian_mul` establish the exact covariance formula.

2. **Index ordering in the $t$-fold convolution display (`main.tex:183`)**
   - **Printed statement**: $(\mu P^t)(\tau) \coloneqq \sum_{\sigma_1 \dots \sigma_t} \mu(\sigma_t) P(\sigma_t,\tau) P(\sigma_{t-1},\sigma_t) \cdots P(\sigma_1,\sigma_2)$.
   - **Note**: The product weights by $\mu(\sigma_t)$ rather than $\mu(\sigma_1)$. Even at $t = 2$, summing over $\tau$ yields $\sum_{\sigma_1} P(\sigma_1, \sigma_0)$ (a column sum of $P$) rather than $1$, so for $N = 2$, $p = 2$, $\beta = 1$, $H(\sigma) = -2^{-1/2}\sigma_0\sigma_1$, standard Glauber chain $P$, and $\mu = \delta_{(+,+)}$, the printed sum over $\tau$ exceeds $1$ and therefore differs from $\mu P^2$ and fails to define a probability distribution.
   - **Lean counterexample & repair** (`Papers/arxiv_2605_14681/SpectralBounds.lean`): `not_vecMul_pow_two_eq_printed_formula` proves both inequalities for $t = 2$; `vecMul_pow_succ_eq_sum_paths` and `vecMul_pow_two_eq_sum` establish the exact forward path-product identity.

3. **Quantifier order for the exponential rate $c$ in Theorem 1.1 (`\label{thm:main}`, `main.tex:190-196`)**
   - **Printed statement**: "There are constants $c, C \in (0,\infty)$ and $p_0 \in \mathbb{N}$ such that for all $p \ge p_0$ and all $\beta > C \frac{\ln p}{p}$, $\lim_{N \to \infty} \mathbb{P}(t_{\mathrm{mix}} \ge e^{N c}) = 1$."
   - **Note**: Placing $\exists c > 0$ before $\forall p \ge p_0$ asserts an exponential growth rate $c$ independent of $p$. However, by the Holley–Stroock spectral-gap bound (`exp_neg_le_one_sub_secondEigenvalue_standardGlauberMatrix`) and the uniform high-probability bound $|H(\sigma)| \le 2N$ (`tendsto_measureReal_forall_abs_pSpinHamiltonian_le`), standard Glauber dynamics at $\beta = (C + 1)(\ln p)/p$ mixes in time at most $\exp(N \cdot O((\ln p)/p))$, which contradicts $t_{\mathrm{mix}} \ge e^{Nc}$ once $p$ is large enough that $O((\ln p)/p) < c$.
   - **Counterexample and formalization**: `not_thm_main_uniform_c` (`Papers/arxiv_2605_14681/SpectralBounds.lean`) refutes a $p$-uniform rate $c > 0$ for `standardGlauberMatrix`; `exists_mixingTime_ge_exp_of_gt` and `exists_mixingTime_standardGlauberMatrix_ge_exp_of_gt` (`Papers/arxiv_2605_14681/MainTheorems.lean`) establish the valid $p$-dependent statement $\exists C > 0,\, \exists p_0 \ge 1,\, \forall p \ge p_0,\, \exists c > 0,\, \forall \beta > C (\ln p)/p, \dots$ uniformly over all $\beta$, disorder realizations, and single-spin-flip chains.

4. **Sign of $\ln \min_\sigma \pi(\sigma)$ (`main.tex:204`)**
   - **Printed statement**: "Since $\ln \min_\sigma \pi(\sigma) \ge C N$, the above result shows that with asymptotically full probability, the spectral gap is exponentially small."
   - **Note**: Because $\sum_{\sigma \in \{-1,1\}^N} \pi(\sigma) = 1$, every positive probability distribution on $\{-1,1\}^N$ satisfies $\min_\sigma \pi(\sigma) \le 2^{-N}$, so $\ln \min_\sigma \pi(\sigma) \le -N \ln 2 < C N$ for every $N \ge 1$ and $C \ge 0$. The intended bound used in Eq. `\eqref{eq_spectral_gap_mixing_bound}` is the lower bound $\ln \min_\sigma \pi(\sigma) \ge -C N$ (equivalently $-\ln \min_\sigma \pi(\sigma) \le C N$), which holds with asymptotically full probability on $\{|H(\sigma)| \le 2N\}$ and bounds the numerator $\ln 4 - \ln \min_\sigma \pi(\sigma) = O(N)$.
   - **Counterexample and formalization**: `log_inf'_probDist_le` and `not_log_inf'_gibbsDist_ge_of_nonneg` (`Papers/arxiv_2605_14681/SpectralBounds.lean`) refute $\ln \min_\sigma \pi(\sigma) \ge C N$ for all $N \ge 1, C \ge 0$; `log_inf'_gibbsDist_ge` (`Papers/arxiv_2605_14681/Defs.lean`) and `tendsto_measureReal_one_sub_secondEigenvalue_le_exp` (`Papers/arxiv_2605_14681/SpectralBounds.lean`) prove the exponential spectral-gap upper bound.

5. **Missing integrality condition $r N \in \mathbb{N}$ in Definition `\label{def:G}` and Lemma `\label{lem:bottlesum}` (`main.tex:323-337`)**
   - **Printed statement**: Definition `\label{def:G}` and Lemma `\label{lem:bottlesum}` are stated for arbitrary $r \in [N^{-1}, 2^{-1})$ without requiring $r N \in \mathbb{N}$.
   - **Note**: When $r N \notin \mathbb{N}$, the Hamming sphere $S_r(\sigma_0) = \{\tau \mid d(\tau, \sigma_0) = r N\}$ is empty, so property (2) of Definition `\label{def:G}` holds vacuously regardless of the barrier height. For $N = 4$, $p = 2$, $r = 3/8$, $\varepsilon = \delta = 1/10$, $\beta = 10$, and the $2$-spin Hamiltonian $H(\sigma) = -4\beta_c$ (`g j = 2 \beta_c` on the diagonal), `inGoodEvent` holds while $4 t_{\mathrm{mix}}$ is strictly smaller than the printed exponential bound.
   - **Lean counterexample & repair** (`Papers/arxiv_2605_14681/Bottleneck.lean`): `not_four_mul_mixingTime_ge_without_nat_mul` gives the $N = 4, p = 2, r = 3/8$ counterexample; `four_mul_mixingTime_ge_of_inGoodEvent` adds `∃ k : ℕ, (k : ℝ) = r * (N : ℝ)` (and `MainTheorems.lean` aligns the radius as $r_N = \lfloor r_{\varepsilon,\delta}(p) N \rfloor / N$ to preserve the proof of Theorem `\label{thm:main}`).

6. **Non-attainment of $\inf C_{\varepsilon,\delta}$ and first-order expansion coefficient (`main.tex:480-490`)**
   - **Printed statement**: $\frac{1}{2\beta_c} \le \min_{0 < \varepsilon, \delta,\; x_{\varepsilon,\delta} < 1} C_{\varepsilon,\delta} \le \frac{1}{2\beta_c}\bigl(1 + \bigl(\frac{3}{4}\varepsilon\bigr)^{1/3} + O(\varepsilon^{2/3})\bigr)$ for $\delta = (6\varepsilon)^{1/3}$.
   - **Note**: Two issues appear in lines 480–490:
     1. For all $\varepsilon, \delta \in (0, 1)$ with $x_{\varepsilon,\delta} < 1$, one has $(2\beta_c)^{-1} < C_{\varepsilon,\delta}$ strictly (because $x < \operatorname{artanh}(x)$ and $(1-\varepsilon)(1-\delta) < 1$), so the infimum $(2\beta_c)^{-1}$ is never attained as a minimum on the open feasible domain.
     2. In $C_{\varepsilon,\delta} = \frac{\operatorname{artanh}(x_{\varepsilon,\delta})(1 + x_{\varepsilon,\delta})}{2\beta_c (1-\varepsilon)(1-\delta) x_{\varepsilon,\delta}}$ at $\delta = (6\varepsilon)^{1/3} = 2 ((3/4)\varepsilon)^{1/3}$, the factor $(1 + x_{\varepsilon,\delta})$ contributes $+ ((3/4)\varepsilon)^{1/3}$ while $(1 - \delta)^{-1}$ contributes $+ 2 ((3/4)\varepsilon)^{1/3}$, giving a true first-order coefficient of $3$ rather than $1$.
   - **Lean counterexample & repair** (`Papers/arxiv_2605_14681/CutoffAsymptotics.lean`): `inv_two_mul_criticalBeta_lt_cutoffConst`, `sInf_cutoffConst_eq`, and `not_exists_cutoffConst_eq_sInf` prove non-attainment of the infimum; `tendsto_cutoffConst_sub_div_rpow_third_nhdsWithin` proves the exact limit $3$; `not_cutoffConst_rpow_third_le_one_coeff` disproves coefficient $1$ for every $M \in \mathbb{R}$ and small $\varepsilon$; and `eventually_cutoffConst_rpow_third_le` establishes the sharp repaired upper bound with coefficient $3$.

## Source & Attribution

- **Title**: *Lower bound on the mixing time of $p$-spin glasses*
- **Author(s)**: Anouar Kouraich, Simone Warzel
- **Copyright**: Copyright © 2026 Anouar Kouraich, Simone Warzel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14681 (`arXiv:2605.14681v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formal definition, theorem, proposition, lemma, and corollary in Sections 1 and 2 of `main.tex` (`arXiv:2605.14681`) is formalized under standard Lean axioms, including a complete proof of the second-moment concentration proposition (`\label{prop_concentration}`, originally cited from Gamarnik–Jagannath–Kızıldağ) and all six amended statements documented in `## Formalization Notes`.

The qualitative phase diagram (`\label{fig:beta-phases}`, `main.tex:208-242`) and surrounding Section 1.2 remarks summarize conjectured phase transitions ($\beta_{\mathrm{sl}}(p) \le C(\ln p)/p < \beta_{\mathrm{sh}}(p) < \beta_{\mathrm{st}}(p)$, with $\beta_c = \sqrt{2 \ln 2}$) and open random-initialization problems; they are expository background rather than proved theorems of the paper. Likewise, the heuristic scaling remark $p(\varepsilon) > C \varepsilon^{-1}$ (`main.tex:369-371`) is reflected only qualitatively in `tendsto_sq_integral_card_largeFluctuationSet_div_integral_sq` via the existence of $p_0(\varepsilon) \in \mathbb{N}$.

## Module and Section Correspondence

| Source section / label | Primary Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Eq. `(1.1)` (`main.tex:155-157`), uniqueness | `gibbsPartition`, `gibbsDist`, `eq_gibbsDist_of_isStationaryMeasure_standardGlauberMatrix` | `Defs.lean`, `SpectralBounds.lean` |
| Eq. `\label{eq:walk}` (`main.tex:160-162`) | `IsSingleSpinFlipWalk`, `isSingleSpinFlipWalk_iff_sum_abs` | `Defs.lean` |
| Standard Glauber dynamics (`main.tex:165`) | `standardGlauberMatrix`, `standardGlauberMatrix_eq_heatBathScan`, `isPrimitive_standardGlauberMatrix` | `Defs.lean` |
| Eq. `\label{eq:pspin}` (`main.tex:166-168`) | `pSpinHamiltonian`, `hasLaw_pSpinHamiltonian` | `Defs.lean` |
| Eq. `\label{eq:covariance}` (`main.tex:171-175`), REM limit | `covarianceProfile`, `integral_pSpinHamiltonian_mul`, `not_integral_pSpinHamiltonian_mul_eq_div_two`, `tendsto_integral_pSpinHamiltonian_mul_atTop_zero` | `Defs.lean`, `SpectralBounds.lean` |
| Mixing time & convolution (`main.tex:178-184`) | `vecMul_pow_succ_eq_sum_paths`, `vecMul_pow_two_eq_sum`, `not_vecMul_pow_two_eq_printed_formula` | `SpectralBounds.lean` |
| Theorem `\label{thm:main}` (`main.tex:190-196`) | `exists_mixingTime_ge_exp_of_gt`, `exists_mixingTime_standardGlauberMatrix_ge_exp_of_gt`, `not_thm_main_uniform_c` | `MainTheorems.lean`, `SpectralBounds.lean` |
| Eq. `\label{eq_spectral_gap_mixing_bound}` (`main.tex:200-204`) | `mixingTime_standardGlauberMatrix_quarter_ge`, `mixingTime_standardGlauberMatrix_quarter_le`, `log_inf'_gibbsDist_ge`, `not_log_inf'_gibbsDist_ge_of_nonneg`, `tendsto_measureReal_one_sub_secondEigenvalue_le_exp` | `Defs.lean`, `SpectralBounds.lean` |
| Eq. `\label{eq:JSDS}` (`main.tex:293-295`) | `bottleneck_mixingTime_pos`, `inv_four_mul_mixingTime_le_cutRatio` | `Bottleneck.lean` |
| Eqs. `\label{eq:JSDS2}`, `\label{eq:Gdec}` (`main.tex:298-314`) | `hammingBall`, `hammingSphere`, `gaussianDecomp`, `choose_le_exp_mul_binEntropy`, `cutRatio_hammingBall_le_exp_gaussianDecomp` | `Defs.lean`, `Bottleneck.lean` |
| `\label{def:L}`, Lemma `\label{lem:bottlesum}` (`main.tex:318-346`) | `largeFluctuationSet`, `inGoodEvent`, `goodEvent`, `four_mul_mixingTime_ge_of_inGoodEvent`, `not_four_mul_mixingTime_ge_without_nat_mul` | `Defs.lean`, `Bottleneck.lean` |
| Eqs. `\label{eq:errorint}`, `\label{eq:Llower}` (`main.tex:350-360`) | `gaussianQ_eq_measureReal_neg_pSpinHamiltonian_gt`, `inv_sqrt_two_pi_mul_one_sub_le_gaussianQ`, `gaussianQ_le_inv_sqrt_two_pi_mul_exp`, `integral_card_largeFluctuationSet_ge` | `GaussianTails.lean` |
| Proposition `\label{prop_concentration}` (`main.tex:363-368`) | `tendsto_sq_integral_card_largeFluctuationSet_div_integral_sq` | `SecondMoment.lean` |
| Corollary `\label{cor:P1}` (`main.tex:373-400`) | `exists_hammingBallCard_div_integral_le_exp`, `measureReal_hammingBallCard_lt_card_largeFluctuationSet_ge`, `tendsto_measureReal_hammingBallCard_lt_card_largeFluctuationSet` | `MainTheorems.lean` |
| Lemma `\label{lem:P2}` (`main.tex:402-427`) | `indepFun_pSpinHamiltonian_gaussianDecomp`, `hasLaw_gaussianDecomp`, `measureReal_exists_gaussianDecomp_lt_le` | `Defs.lean`, `GaussianTails.lean` |
| Proof of `thm:main` (`main.tex:429-461`) | `paramX`, `paramRadius`, `goodEventCutoffBeta`, `tendsto_measureReal_goodEvent_atTop`, `exists_mixingTime_ge_exp_of_goodEventCutoffBeta` | `MainTheorems.lean` |
| Cutoff asymptotics (`main.tex:469-490`) | `cutoffConst`, `tendsto_goodEventCutoffBeta_div`, `sInf_cutoffConst_eq`, `not_exists_cutoffConst_eq_sInf`, `tendsto_cutoffConst_sub_div_rpow_third_nhdsWithin`, `not_cutoffConst_rpow_third_le_one_coeff`, `eventually_cutoffConst_rpow_third_le` | `MainTheorems.lean`, `CutoffAsymptotics.lean` |
