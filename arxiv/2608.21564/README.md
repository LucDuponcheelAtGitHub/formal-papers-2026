# Average Finite-Blocklength Packet Error Rate over Nakagami-$m$ Fading via a Logistic--Lerch Approximation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Low-SNR limit of effective capacity under the logistic PER approximation**
   (`Section V, main.tex, line 136`, following Eq. (10)):
   - **Source statement**: After defining the effective capacity
     $R_E(\theta, N, R) = -\frac{1}{N\theta}\ln\bigl(\epsilon + (1 - \epsilon) e^{-\theta N R}\bigr)$
     with $\epsilon = \bar P_e(\bar\gamma; N, R, m)$, the text states that $R_E$ *"correctly
     satisfies $R_E \to 0$ as $\bar\gamma \to 0$ and $R_E \to R$ as $\bar\gamma \to \infty$."*
   - **Note**: For the normal-approximation PER $\epsilon = \bar P_e^{\mathrm{NA}}(\bar\gamma)$,
     $\acute P_e^{\mathrm{NA}}(\gamma) \to 1$ as $\gamma \to 0^+$, so $\epsilon \to 1$ and
     $R_E^{\mathrm{NA}} \to 0$ as $\bar\gamma \to 0^+$ (proved in
     `Papers.arxiv_2608_21564.tendsto_effectiveCapacityNA_nhdsGT_zero_snr`). However, when $\epsilon$
     is instantiated with the closed-form logistic surrogate
     $\bar P_e^{\mathrm{log}}(\bar\gamma; N, R, m)$ at finite blocklength $N > 0$ and rate $R > 0$,
     the logistic curve at zero SNR takes the value
     $\acute P_e^{\mathrm{log}}(0) = (1 + e^{-a(R)/b(R, N)})^{-1} < 1$, so
     $\bar P_e^{\mathrm{log}}(\bar\gamma) \to (1 + e^{-a(R)/b(R, N)})^{-1} < 1$ as
     $\bar\gamma \to 0^+$ (`tendsto_avgPerLogisticClosed_nhdsGT_zero_snr`). Consequently, the
     effective capacity evaluated at the logistic closed form converges as $\bar\gamma \to 0^+$ to
     the strictly positive residual
     $$
       \lim_{\bar\gamma \to 0^+} R_E^{\mathrm{log}}(\bar\gamma)
       = -\frac{1}{N\theta}\ln\!\Bigl(\acute P_e^{\mathrm{log}}(0) + \bigl(1 - \acute P_e^{\mathrm{log}}(0)\bigr)e^{-\theta N R}\Bigr) > 0
     $$
     rather than $0$ (`zero_lt_effectiveCapacityLogistic_limit_nhdsGT_zero`).
   - **Formal counterexample**: `Papers.arxiv_2608_21564.erratum_effectiveCapacityLogistic_nhdsGT_zero_pos`
     exhibits this strictly positive limit on genuine intended-domain parameters ($m = 1$,
     $\theta = 1$, $N = 128$, $R = 1$).
   - **Amended asymptotic behavior**: At fixed finite $(N, R)$, the exact low-SNR limit under the
     logistic closed form is given by `tendsto_effectiveCapacityLogistic_nhdsGT_zero_snr`; this
     residual vanishes exponentially fast in $\sqrt{N}$ as $N \to \infty$
     (`tendsto_effectiveCapacityLogistic_zero_snr_limit_atTop_blocklength`), recovering $0$ in the
     large-blocklength limit.

## Source & Attribution

- **Title**: *Average Finite-Blocklength Packet Error Rate over Nakagami-$m$ Fading via a Logistic--Lerch Approximation*
- **Author(s)**: Aamir Mahmood
- **Copyright**: Copyright © 2026 Aamir Mahmood (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21564 (`arXiv:2608.21564v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all analytical definitions, identities, asymptotic limits, derivative formulas, error bounds, and closed-form baseline comparisons from Sections II–VI of `arXiv:2608.21564v1` in Lean 4 (`v4.36.0`), verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

* **Covered analytical content**: AWGN capacity and channel dispersion, Polyanskiy--Poor--Verdú normal-approximation conditional PER, Nakagami-$m$ instantaneous SNR density and envelope expectation bridges, logistic and Gumbel surrogates, the single-term Lerch-transcendent closed-form average PER for arbitrary real $m > 0$ (including sub-Rayleigh $1/2 \le m < 1$), divergence of the Lerch Dirichlet series outside the unit disk, outage reduction as $b \to 0^+$ and $N \to \infty$, generalized Gauss--Laguerre quadrature rescaling, slope-matched logistic and Gumbel norming constants, probit scaling ($2\sqrt{2/\pi}$) and large-$N$ convergence, center symmetry vs. Gumbel right-shoulder skewness, cross-layer effective capacity $R_E$ and its closed-form Lerch rate derivative, first-order stationarity at interior optima, the pointwise-to-average supremum error bound, and the closed-form outage, piecewise-linear, and Chiani--Dardari--Simon (CDS) baselines.
* **Empirical simulations**: The numerical Monte Carlo / quadrature plots and tables in Section VI (Table I and Figs. 1–6) are represented via their analytical formulas, error bounds, and exact operating-point witnesses rather than floating-point numerical experiments.
* **Source note**: See `## Formalization Notes` for the low-SNR ($\bar\gamma \to 0^+$) effective-capacity residual under the logistic closed form at finite blocklength $N$.

## Module Structure

| Source Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Supporting theory | `PaperLib.Analysis.SpecialFunctions.LerchTranscendent` (`PaperLib/Analysis/SpecialFunctions/LerchTranscendent.lean`) | Real Lerch transcendent $\Phi(z, s, a)$ for $a > 0$, $z < 1$, $s > -1$; Laplace integral representation, order/parameter shifts, Dirichlet series on $\lvert z\rvert < 1$, Fréchet/partial/composite derivatives |
| Section II (`sec:model`, Eqs. (1)–(4)) | [`Papers.arxiv_2608_21564.Defs`](Papers/arxiv_2608_21564/Defs.lean) | `awgnCapacity`, `awgnDispersion`, `condPerNA`, `nakagamiSnrPDF`, `condPerLogistic`, `condPerGumbel`, `avgPer`, Gamma/Nakagami envelope bridges, unit-SNR rescaling |
| Section III (`sec:closed`, Prop. 1, Eqs. (5)–(8)) | [`Papers.arxiv_2608_21564.ClosedForm`](Papers/arxiv_2608_21564/ClosedForm.lean) | `avgPerLogisticClosed`, `avgPerLogistic_eq_closed`, `not_summable_lerchPhi_series_of_pos`, `avgPerLogisticClosed_eq_gaussLaguerre`, `tendsto_avgPerLogisticClosed_nhdsGT_zero`, high/low-SNR limits |
| Sections II & IV (`sec:constants`, Eq. (9)) | [`Papers.arxiv_2608_21564.NormingConstants`](Papers/arxiv_2608_21564/NormingConstants.lean) | `logisticLoc`, `logisticScale`, `logisticScale_eq_sqrt`, `hasDerivAt_logisticScale`, `condPerLogistic_norming_at_threshold`, `deriv_condPerLogistic_eq_deriv_condPerNA`, probit scaling & large-$N$ limit, `gumbelLoc`, `gumbelScale`, `condPerLogistic_symm`, `one_lt_condPerGumbel_symm_sum`, `waterfallRmsError` |
| Section V (`sec:opt`, Eqs. (10)–(11)) | [`Papers.arxiv_2608_21564.RateSelection`](Papers/arxiv_2608_21564/RateSelection.lean) | `effectiveCapacity`, `effectiveCapacityLogistic`, SNR asymptotics (`tendsto_effectiveCapacityNA_*`, `tendsto_effectiveCapacityLogistic_*`), `dAvgPerLogisticClosed`, `hasDerivAt_avgPerLogisticClosed_rate`, `stationary_of_isLocalMax_effectiveCapacityLogistic`, `exists_stationary_localMax_effectiveCapacityLogistic_fig2a` |
| Section VI (`sec:results`, Eqs. (12)–(13)) | [`Papers.arxiv_2608_21564.ErrorAndBaselines`](Papers/arxiv_2608_21564/ErrorAndBaselines.lean) | `abs_avgPer_sub_le_sup`, `abs_avgPerNA_sub_closed_le_sup`, `condPerOutage`, `avgPerOutage_eq_regularizedGamma`, `tendsto_avgPerLogisticClosed_atTop_blocklength`, `condPerLinear`, `avgPerLinear_eq_closed`, `condPerCDS`, `avgPerCDS_classical_eq`, operating-point witnesses |
| Root umbrella | [`Papers.arxiv_2608_21564`](Papers/arxiv_2608_21564/) | Re-exports all five formalization modules |
