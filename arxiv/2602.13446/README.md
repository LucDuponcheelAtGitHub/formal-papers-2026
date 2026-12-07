# End-to-End NOMA with Perfect and Quantized CSI Over Rayleigh Fading Channels (`arXiv:2602.13446v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, channel-distribution laws, training objectives, quantization optimality properties, and QPSK–QPSK NOMA symbol and bit error rate results from:

> Selma Benouadah, Mojtaba Vaezi, Ruizhan Shen, and Hamid Jafarkhani, *End-to-End NOMA with Perfect and Quantized CSI Over Rayleigh Fading Channels*, `arXiv:2602.13446v1` (2026).

All formalized declarations in `Papers/arxiv_2602_13446/` and the supporting library module `PaperLib/Probability/GaussianTail/CraigIntegral.lean` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Scope & Summary of Results

- **Downlink NOMA System Model & Rayleigh Fading (`SystemModel.lean`)**:
  - Power-domain NOMA superposition coding $x = \sqrt{\alpha P}\,x_1 + \sqrt{(1 - \alpha)P}\,x_2$ (Eq. (1)), peak amplitude and squared-norm bounds, and expected transmit power $\mathbb{E}[\|x\|^2] = P$ for uncorrelated zero-mean unit-energy symbols.
  - Flat complex Rayleigh fading channel $y_k = h_k x + n_k$ (Eq. (2)) with independent real and imaginary components $h_{r_k}, h_{i_k} \sim \mathcal{N}(0, \sigma_{h_k}^2)$, establishing $|h_k|^2 \sim \mathrm{Exp}((2\sigma_{h_k}^2)^{-1})$ with mean $2\sigma_{h_k}^2$, as well as the scaling law $a |h_k|^2 \sim \mathrm{Exp}((2 a \sigma_{h_k}^2)^{-1})$ with mean $2 a \sigma_{h_k}^2$ for any $a > 0$.
  - $M$-level scalar and componentwise I/Q CSI quantization (Section III-B), half-open cell partition measurability, mean squared quantization error (MSQE), the uniform quantizer granular error bound $|x - f_Q(x)| \le A / M$ on $[-A, A]$, and both Lloyd–Max optimality conditions (nearest-neighbor Voronoi boundary optimality and conditional cell-centroid optimality).
- **Training Objectives (`TrainingLoss.lean`)**:
  - Conditional user-fairness weighted loss $\mathcal{L}(\gamma) = w \max(\mathcal{L}_1, \mathcal{L}_2) + \min(\mathcal{L}_1, \mathcal{L}_2)$ (Eq. (3)), symmetry, reduction to $\mathcal{L}_1 + \mathcal{L}_2$ at $w = 1$, excess decomposition $(\mathcal{L}_1 + \mathcal{L}_2) + (w - 1)\max(\mathcal{L}_1, \mathcal{L}_2)$, monotonicity in $w \ge 0$, and strict marginal prioritization of the worse user for $w > 1$.
  - Multi-SNR floor-mitigation batch loss $\mathcal{L}_F = \sum_{i \in \mathcal{S}} \frac{\gamma_i}{\sum_{j \in \mathcal{S}} \gamma_j} \mathcal{L}(\gamma_i)$ (Eq. (4)), simplex and convex-hull bounds, strict weight monotonicity in SNR, and exact evaluation on the five-point representative SNR grid $\mathcal{S} = \{1, 5, 10, 15, 20\}$ with weights $(1/51, 5/51, 10/51, 15/51, 20/51)$.
- **QPSK–QPSK NOMA SER and BER Over Rayleigh Fading (`QpskNomaSer.lean`, `Errata.lean`)**:
  - Instantaneous AWGN QPSK–QPSK NOMA symbol error probabilities (Eqs. (6a)–(6c), Eqs. (7a)–(7d)) and Gray-coded BER $P_{b,k} = \frac{1}{2} P_{s,k}$.
  - Exact closed-form Rayleigh-faded in-phase average SERs $\bar{P}_{s,1}^I$ (Eq. (9a)) and $\bar{P}_{s,2}^I$ (Eq. (9b)) in Lemma 1, derived via Craig's integral representation (`PaperLib/Probability/GaussianTail/CraigIntegral.lean`).
  - Adjusted formulation of Eq. (8) in Lemma 1: under flat complex Rayleigh fading where the in-phase and quadrature branches share the common fading power $|h_k|^2$, the exact average SER is $\bar{P}_{s,k}^{\mathrm{exact}} = 2\bar{P}_{s,k}^I - \mathbb{E}[(P_{s,k}^I(|h_k|^2))^2]$ (evaluated in closed Craig double-integral form), whereas $1 - (1 - \bar{P}_{s,k}^I)^2$ holds when the in-phase and quadrature fading powers are independent; `Errata.lean` proves the universal strict gap $\bar{P}_{s,k}^{\mathrm{exact}} < 1 - (1 - \bar{P}_{s,k}^I)^2$ and constructs explicit Rayleigh fading counterexamples.
- **Empirical Simulation Figures (Section IV)**: Numerical training curves and empirical BER plots from neural-network Monte Carlo experiments (Section IV-A–Section IV-D) are empirical simulation figures rather than mathematical theorems and are outside the scope of formal proof.

## Module Map

| File | Namespace | Contents |
|:--- |:--- |:--- |
| `PaperLib/Probability/GaussianTail/CraigIntegral.lean` | `ProbabilityTheory` | Craig's finite-interval integral representation of `gaussianQ`, exponential Laplace transform, and exponential MGF averaging of $Q(\sqrt{a Y})$ and $Q(\sqrt{a Y}) Q(\sqrt{b Y})$. |
| `Papers/arxiv_2602_13446.lean` | `Papers.arxiv_2602_13446` | Root module importing all paper modules. |
| `Papers/arxiv_2602_13446/SystemModel.lean` | `Papers.arxiv_2602_13446` | NOMA superposition coding, complex Rayleigh fading channel laws, and $M$-level uniform / Lloyd–Max scalar CSI quantization. |
| `Papers/arxiv_2602_13446/TrainingLoss.lean` | `Papers.arxiv_2602_13446` | Conditional user-fairness weighted loss (Eq. (3)) and multi-SNR floor-mitigation batch loss (Eq. (4)). |
| `Papers/arxiv_2602_13446/QpskNomaSer.lean` | `Papers.arxiv_2602_13446` | Instantaneous AWGN and Rayleigh-faded QPSK–QPSK NOMA SER/BER formulas (Lemma 1, sharp flat-fading repair, and independent-I/Q characterization). |
| `Papers/arxiv_2602_13446/Errata.lean` | `Papers.arxiv_2602_13446` | Universal strict variance inequality and concrete Rayleigh fading counterexamples for Lemma 1, Eq. (8). |

## Formalization Notes

### 1. Two-Dimensional Rayleigh-Faded QPSK Symbol Error Probability (Appendix A, Lemma 1, Eq. (8))

- **Location**: `arXiv:2602.13446v1`, Appendix A, Lemma 1, Eq. (8) (`main.tex`, lines 347–365).
- **Statement in source**: Under the flat complex Rayleigh fading channel model $y_k = h_k x + n_k$ (Eq. (2), lines 110–114), Lemma 1 states that the average symbol error probability $\bar{P}_{s,k}$ of user $k \in \{1, 2\}$ employing QPSK is given by
  $$\bar{P}_{s,k} = 1 - \big(1 - \bar{P}_{s,k}^I\big)^2, \qquad k \in \{1, 2\},$$
  where $\bar{P}_{s,1}^I$ and $\bar{P}_{s,2}^I$ are the Rayleigh-averaged in-phase symbol error probabilities given in Eq. (9a) and Eq. (9b).
- **Note**: While Eq. (9a) and Eq. (9b) for the in-phase average SERs $\bar{P}_{s,1}^I$ and $\bar{P}_{s,2}^I$ are exact, passing the fading expectation inside the nonlinear function $p \mapsto 1 - (1 - p)^2 = 2p - p^2$ is valid only if the in-phase and quadrature-phase branches experience *independent* fading realizations. Under the flat Rayleigh fading channel $y_k = h_k x + n_k$ of Eq. (2), the same scalar channel coefficient $h_k$ multiplies both the in-phase and quadrature-phase components of the transmitted symbol $x$, so both branches share the common random channel power $|h_k|^2 \sim \mathrm{Exp}((2\sigma_{h_k}^2)^{-1})$. Conditioning on $|h_k|^2 = y$ gives the instantaneous AWGN SER $P_{s,k}(y) = 1 - (1 - P_{s,k}^I(y))^2 = 2 P_{s,k}^I(y) - (P_{s,k}^I(y))^2$, and averaging over $|h_k|^2$ yields
  $$\bar{P}_{s,k}^{\mathrm{exact}} = \mathbb{E}\!\left[P_{s,k}(|h_k|^2)\right] = 2\bar{P}_{s,k}^I - \mathbb{E}\!\left[\big(P_{s,k}^I(|h_k|^2)\big)^2\right] = 1 - \big(1 - \bar{P}_{s,k}^I\big)^2 - \mathrm{Var}\!\left(P_{s,k}^I(|h_k|^2)\right).$$
  Because $P_{s,k}^I(y)$ is continuous, bounded, and strictly decreasing in $y > 0$ for every non-degenerate parameter tuple ($\sigma_{h_k} > 0$, $0 < \alpha \le 1$, $P > 0$, $\sigma_k \ne 0$), its variance under $\mathrm{Exp}((2\sigma_{h_k}^2)^{-1})$ is strictly positive, so $\bar{P}_{s,k}^{\mathrm{exact}} < 1 - (1 - \bar{P}_{s,k}^I)^2$.
- **Formalized counterexample & adjusted formulation**:
  - `Papers.arxiv_2602_13446.exactAvgSer1_lt_qpskCompositeSer_avgInPhase` and `Papers.arxiv_2602_13446.exactAvgSer2_lt_qpskCompositeSer_avgInPhase` (`Papers/arxiv_2602_13446/Errata.lean`) establish the strict inequality $\bar{P}_{s,k}^{\mathrm{exact}} < 1 - (1 - \bar{P}_{s,k}^I)^2$ for all non-degenerate parameters.
  - `Papers.arxiv_2602_13446.counterexample_lemma1_eq_ps_avg_c_ue1` and `Papers.arxiv_2602_13446.counterexample_lemma1_eq_ps_avg_c_ue2` (`Papers/arxiv_2602_13446/Errata.lean`) verify the disproof on explicit complex Rayleigh fading channels over `(gaussianReal 0 1).prod (gaussianReal 0 1)` at the paper's benchmark parameters ($\sigma_{h_1} = 1$, $\sigma_{h_2} = 2$, $P = 2$, $\sigma_1 = \sigma_2 = 1$, $\alpha = 7/10$).
  - `Papers.arxiv_2602_13446.integral_awgnSer1_rayleigh` and `Papers.arxiv_2602_13446.integral_awgnSer2_rayleigh` (`Papers/arxiv_2602_13446/QpskNomaSer.lean`) prove the sharp closed-form Craig double-integral expressions for $\bar{P}_{s,k}^{\mathrm{exact}}$, while `Papers.arxiv_2602_13446.integral_indepIQ_awgnSer1_expMeasure` and `Papers.arxiv_2602_13446.integral_indepIQ_awgnSer2_expMeasure` confirm that Eq. (8) holds when the in-phase and quadrature fading powers are independent.

## Source & Attribution

- **Title**: *End-to-End NOMA with Perfect and Quantized CSI Over Rayleigh Fading Channels*
- **Author(s)**: Selma Benouadah, Mojtaba Vaezi, Ruizhan Shen, and Hamid Jafarkhani
- **Copyright**: Copyright © 2026 Selma Benouadah, Mojtaba Vaezi, Ruizhan Shen, and Hamid Jafarkhani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.13446 (`arXiv:2602.13446v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
