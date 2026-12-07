# Beta Distribution and Associated Stirling Numbers of the Second Kind

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jakub Gismatullin and Patrick Tardivel, *"Beta distribution and associated Stirling numbers of the second kind"* (`arXiv:2601.08453v1`). All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2601_08453`.

## Source & Attribution

- **Title**: *Beta distribution and associated Stirling numbers of the second kind*
- **Author(s)**: Jakub Gismatullin, Patrick Tardivel
- **Copyright**: Copyright © 2026 Jakub Gismatullin, Patrick Tardivel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.08453 (`arXiv:2601.08453v1`); DOI: https://doi.org/10.37190/0208-4147.00156; *Probability and Mathematical Statistics*, 2024, Vol. 44, Fasc. 1, 119–132
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Large-$r$ asymptotic equivalence exponent (Section 3.3, eq. (14), `arXiv:2601.08453v1`)**: In Section 3.3 (eq. (14), `HAL_article.tex:204–208`), when substituting Proposition 3.3 (i), $r^k \mathcal{M}_r(k, m) \le (\frac{r}{r - 1})^{2k} \frac{(m - 1 + k)!}{(m - 1)!}$ with $k = p - r m$, into Theorem 2.1, dividing by $r^{p - r m}$ yields the sharp numerator factor $r^{p - r m}$ rather than $r^{2(p - r m)}$. While the weaker inequality $S_r(p, m) \le \frac{p!\, r^{2(p - r m)} (m - 1 + p - r m)!}{m!\, (r!)^m (p - r m)!\, (r - 1)^{2(p - r m)} (m - 1)!}$ (`Papers.arxiv_2601_08453.associatedStirlingSecond_le_expo`) remains valid for $r \ge 2$, its ratio to $S_r(r m + d, m)$ tends to $0$ rather than $1$ as $r \to +\infty$ whenever $d = p - r m \ge 1$ (`Papers.arxiv_2601_08453.tendsto_associatedStirlingSecond_div_expo_eq_zero`, refuting the unadjusted equivalence claim in `Papers.arxiv_2601_08453.not_tendsto_associatedStirlingSecond_div_expo`). Both the sharp bound `Papers.arxiv_2601_08453.associatedStirlingSecond_le_expo_sharp` and the $r \to +\infty$ asymptotic equivalence `Papers.arxiv_2601_08453.tendsto_associatedStirlingSecond_div_expo_sharp` (with numerator factor $r^d$) are formalized and proved under standard Lean axioms.

## Scope & Mathematical Content

Every definition, lemma, proposition, theorem, and corollary in Sections 1–5 of `HAL_article.tex` (up to `\end{document}`) is formalized on canonical probability, measure-theoretic, and enumerative combinatorics structures:

- **Associated Stirling numbers of the second kind**: $S_r(p, m)$ counting partitions of $\{1, \dots, p\}$ into $m$ blocks of size $\ge r$ via `Nat.stirlingSecondAssoc`, specialization $S_1(p, m) = \genfrac{\{}{\}}{0pt}{}{p}{m}$ (`Nat.stirlingSecond`), vanishing for $p < r m$ or $m = 0$ ($p \ge 1$), positivity witness, and the multinomial decomposition (Lemma 5.1).
- **Closed-form probabilistic representation**: $\mathrm{Beta}(1, r)$ density (eq. (2)), raw $k$-th moments $\mathcal{M}_r(k, m) = \mathbb{E}(X_1 + \dots + X_m)^k$ (eq. (3)) for i.i.d. $X_i \sim \mathrm{Beta}(1, r)$ (`ProbabilityTheory.betaMeasure 1 r`), and the identity (Theorem 2.1, eq. (4))
  $$S_r(p, m) = \frac{p!}{m!\, (r!)^m (p - r m)!}\, \mathcal{M}_r(p - r m, m)$$
  together with the $r = 1$ Irwin–Hall specialization (`TauCeti.Probability.irwinHallMeasure`), moment generating function, and Stirling exponential generating function.
- **Large-$m$ Jensen and quadratic envelope bounds**: tangential lower bound and quadratic upper envelope on $[0, 1]$ (Lemma 5.2), moment bounds (Proposition 3.1, eqs. (5)–(8)), and asymptotically equivalent lower and upper bounds for $\mathcal{M}_r(k, m)$ and $S_r(p, m)$ (eq. (12)) as $m \to +\infty$.
- **Large-$p$ tail convolution bounds**: reflected $\mathrm{Beta}(r, 1)$ density (eq. (18)), $m$-fold convolution upper bound (Lemma 5.3, eqs. (19)–(20)), exact tail formula on $[m - 1, m]$ (Corollary 5.4, eq. (9)), explicit lower and upper bounds for $\mathcal{M}_r(k, m)$ (Proposition 3.2) with exponential error decay and asymptotic equivalence as $k \to +\infty$, and asymptotically equivalent bounds $S_r(p, m) \sim m^p / m!$ (eq. (13)) as $p \to +\infty$.
- **Large-$r$ exponential bounds**: Erlang/exponential convolution moments (`ProbabilityTheory.expMeasure 1`, `ProbabilityTheory.erlangMeasure`), upper bound and $r \to +\infty$ limit (Proposition 3.3 (i)–(ii), eqs. (10)–(11)), the sharp upper bound and $r \to +\infty$ equivalence for $S_r(p, m)$, and the disproof of the unadjusted $r^{2(p - r m)}$ equivalence in eq. (14).
- **Applications to Stirling numbers of the second kind and Bell numbers**: combined bounds $L(p, m) \le S_1(p, m) \le U(p, m)$ for all $m \in \mathbb{N}$ and $p \in \mathbb{N}_{>0}$, dominance $U(p, m) \le U_{\mathrm{rd}}(p, m)$ over Rennie and Dobson (1969) (eq. (15)) for $1 \le m < p$, explicit witness $31 = L_{\mathrm{rd}}(6, 2) > L(6, 2) = 28.5$ refuting uniform lower dominance, and the Bell number upper bound $B(p) \le U(p) \le e B(p)$ (eq. (16)) via Dobiński's formula.

*(Numerical plots in Figures 1–4 are illustrative visualizations; the mathematical inequalities plotted therein are formalized directly.)*

## Section-to-Module Mapping

| Source Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 1–2, Lemma 5.1 | `Papers/arxiv_2601_08453/AssociatedStirling.lean` | `associatedStirlingSecond`, `associatedStirlingSecond_one`, `factorial_mul_associatedStirlingSecond_eq_sum_multinomial`, `associatedStirlingSecond_eq_factorial_div_factorial_mul_sum`, `exists_associatedStirlingSecond_pos` |
| Section 2, Theorem 2.1, eqs. (2)–(4) | `Papers/arxiv_2601_08453/BetaMoments.lean` | `betaOneDensity`, `withDensity_betaOneDensity_eq_betaMeasure`, `betaSumMoment`, `betaSumMoment_eq_integral_sum`, `betaSumMoment_eq_moment_sum`, `associatedStirlingSecond_eq_factorial_div_mul_betaSumMoment`, `associatedStirlingSecond_eq_factorial_div_mul_moment_sum`, `stirlingSecond_eq_choose_mul_moment_irwinHall`, `mgf_irwinHall`, `exists_iid_betaMeasure_witness` |
| Sections 3.1 & 5.2, Lemma 5.2, Proposition 3.1, eq. (12) | `Papers/arxiv_2601_08453/JensenBounds.lean` | `pow_ge_tangent`, `jansenQuadraticCoeff`, `quadratic_upper_bound_pow`, `quadratic_upper_bound_pow_of_eq_one`, `betaSumMoment_ge_jensen`, `betaSumMoment_le_jensen`, `tendsto_betaSumMoment_jensen_ratio`, `associatedStirlingSecond_ge_jensen`, `associatedStirlingSecond_le_jensen`, `tendsto_associatedStirlingSecond_jensen_ratio` |
| Sections 3.2 & 5.3, Lemma 5.3, Corollary 5.4, Proposition 3.2, eqs. (13) & (18) | `Papers/arxiv_2601_08453/TailConvolution.lean` | `integral_sub_pow_mul_pow`, `betaReflDensity`, `betaReflConvDensity_le_on_nonneg`, `betaOneConvDensity_eq_on_tail`, `betaSumMoment_le_asym`, `betaSumMoment_ge_tail_integral`, `betaSumMoment_ge_asym`, `tendsto_tail_error_zero`, `tendsto_betaSumMoment_asym_ratio`, `associatedStirlingSecond_le_asym`, `associatedStirlingSecond_ge_asym`, `tendsto_associatedStirlingSecond_asym_ratio` |
| Sections 3.3 & 5.4, Proposition 3.3, eq. (14) | `Papers/arxiv_2601_08453/ExponentialBounds.lean` | `integral_pow_expMeasure_convolutionPower`, `moment_sum_expMeasure`, `r_pow_mul_betaSumMoment_le`, `tendsto_r_pow_mul_betaSumMoment`, `associatedStirlingSecond_le_expo_sharp`, `associatedStirlingSecond_le_expo`, `tendsto_associatedStirlingSecond_div_expo_sharp`, `tendsto_associatedStirlingSecond_div_expo_eq_zero`, `not_tendsto_associatedStirlingSecond_div_expo`, `exists_iid_expMeasure_witness` |
| Sections 4.1 & 4.2, eqs. (15)–(16), Rennie–Dobson & Dobiński bounds | `Papers/arxiv_2601_08453/StirlingAndBellBounds.lean` | `stirlingUpperBound`, `stirlingLowerBound`, `stirlingSecond_le_stirlingUpperBound`, `stirlingLowerBound_le_stirlingSecond`, `stirlingUpperBound_le_rennieDobsonUpper`, `rennieDobsonLower_six_two_gt`, `not_forall_rennieDobsonLower_le_stirlingLowerBound`, `bellUpperBound`, `bell_le_bellUpperBound`, `hasSum_pow_div_factorial_exp_mul_bell`, `bellUpperBound_le_exp_mul_bell` |
| Root re-export | `Papers/arxiv_2601_08453.lean` | Imports all modules in `Papers.arxiv_2601_08453` |
