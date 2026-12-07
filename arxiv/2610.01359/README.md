# arXiv:2610.01359v1 — Joint Communication and Sensing in Aerial Corridors: A Novel Stochastic Geometry Framework

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Joint Communication and Sensing in Aerial Corridors: A Novel Stochastic Geometry Framework* (`arXiv:2610.01359v1`, compiled source `main_v2.tex`).

Every definition, lemma, proposition, theorem, remark, appendix derivation, and Section IV parameter witness in the compiled source is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms. One statement discrepancy in the conditional Laplace transform normalization of aggregate clutter interference $I_s$ is repaired and demonstrated by a concrete counterexample in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Joint Communication and Sensing in Aerial Corridors: A Novel Stochastic Geometry Framework*
- **Author(s)**: Harris K. Armeniakos, Petros S. Bithas, Athanasios G. Kanatas, Harpreet S. Dhillon
- **Copyright**: Copyright © 2026 Harris K. Armeniakos, Petros S. Bithas, Athanasios G. Kanatas, Harpreet S. Dhillon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.01359 (`arXiv:2610.01359v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical definitions, constructions, intermediate lemmas, propositions, theorems, appendices, and Section IV parameter consistency (`main_v2.tex:161-371`). Monte Carlo simulation figures (`Fig. 2`–`Fig. 4`, Section IV numerical discussions) and Section V concluding commentary are empirical/prose sections without additional theorem obligations.

## Module Map

- [`Papers/arxiv_2610_01359.lean`](Papers/arxiv_2610_01359/) — Umbrella module `Papers.arxiv_2610_01359` exporting all four submodules.
- [`Defs.lean`](Papers/arxiv_2610_01359/Defs.lean) — Corridor cylinder `corridorCylinder` and uniform measure, spherical maps `sphToCart`/`sphRadius`/`sphPolar`/`sphAzimuth`, radial upper bounds `cylinderMaxRadius`/`cylinderMaxRadiusRaw`, joint spherical PDF `corridorSphericalPDF`, 3GPP 3D antenna gain pattern (Eq. 1), path loss, Swerling I RCS PDF, sensing/communication powers and SIRs, Definition 1 `jcasCoverageProb`, and `JCASChannel` block-independence lemmas.
- [`CylinderSpherical.lean`](Papers/arxiv_2610_01359/CylinderSpherical.lean) — Cylinder volume $V = \pi R^2 L$, 3D spherical change-of-variables integrals, Lemma 1 and Appendix A spherical PDF normalization and `HasLaw`/`HasPDF` characterizations, and exchangeability/independence of uniform tracked-UE selection from a 3D BPP.
- [`InterferenceLaplace.lean`](Papers/arxiv_2610_01359/InterferenceLaplace.lean) — Nakagami-$m$ to $\mathrm{Gamma}(m, m)$ power-gain law, Lemma 2 and Appendix B (Eq. 5; Eq. 13), Lemma 3 (Eq. 7), conditional-expectation variants, unnormalized $I_s$ Laplace scaling identity, product probability measure `jcasProductMeasure`, and the $I_s$ normalization counterexample.
- [`CoverageProbability.lean`](Papers/arxiv_2610_01359/CoverageProbability.lean) — Proposition 1 (Eq. 6), Proposition 2 (Eq. 8), Theorem 1 (Eqs. 9–10), strict vs. non-strict threshold equivalences, the marginal coverage Remark (`main_v2.tex:299`), and the Section IV joint non-vacuity witness (`0 < P_cs < 1`).
- [Formalization Notes](#formalization-notes) — Statement discrepancy record and counterexample notes for the $I_s$ Laplace normalization factor.
- [`PaperLib/Probability/Distributions/GammaLaplaceTail.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/GammaLaplaceTail.lean) — Reusable library theory for Laplace-derivative Erlang/Gamma upper-tail identities $\mathbb{P}(c I < H) = \mathbb{P}(c I \le H) = \sum_{k=0}^{m-1} \frac{(-r c)^k}{k!} \frac{\mathrm{d}^k}{\mathrm{d}s^k}\big|_{s=rc} \mathbb{E}[e^{-s I}]$.

## Source Correspondence

| Source item (`main_v2.tex`) | Lean declaration(s) in `Papers.arxiv_2610_01359` |
| :--- | :--- |
| Sec. II.A (`163`, Fig. 1): cylinder $\mathcal{C}(L,R)$, volume $V$, uniform law | `corridorCylinder`, `corridorVolume`, `corridorUniformMeasure`, `volume_corridorCylinder` |
| Sec. II.B (`180-187`, Eq. 1): 3GPP 3D antenna pattern | `antennaGainVertDB`, `antennaGainHorizDB`, `antennaGain3dDB`, `antennaGain3GPP`, `gMaxLinear`, `antennaGain3GPP_le_gMaxLinear`, `antennaGain3GPP_self` |
| Sec. II.C (`191`): LoS path loss and Nakagami-$m$ fading power gains | `pathLoss`, `hasLaw_gamma_of_nakagami` |
| Sec. II.D.1 (`195`): uniform selection of tracked UE from BPP | `trackedPoint`, `remainingPoints`, `hasLaw_trackedPoint`, `hasLaw_remainingPoints`, `indepFun_trackedPoint_remainingPoints`, `tracked_and_remaining_of_uniform` |
| Sec. II.D.2 (`201-208`, Eqs. 2–3): radar/comm powers, RCS, $\mathrm{SIR}_s$, $\mathrm{SIR}_c$ | `radarScale`, `rcsPDF`, `sensingEchoPower`, `sensingClutterNorm`, `sensingClutterPower`, `sensingSIR`, `sensingSIR_eq_div_norm`, `commDesiredPower`, `commInterference`, `commSIR` |
| Sec. III Def. 1 (`215`): JCAS coverage probability $\mathcal{P}_{cs}(\theta_c, \theta_s)$ | `jcasCoverageProb` |
| Sec. III Lemma 1 & App. A (`221-225, 347-356`, Eqs. 4, 11–12): joint spherical PDF | `corridorSphericalPDF`, `cylinderMaxRadius`, `cylinderMaxRadiusRaw`, `corridorUniform_integral_eq_spherical`, `corridorUniform_integral_eq_spherical_raw`, `integral_corridorSphericalPDF_eq_one`, `integral_corridorSphericalPDF_raw_eq_one`, `corridorSphericalLaw`, `hasLaw_sphCoords_corridorUniform`, `hasPDF_sphCoords_corridorUniform` |
| Sec. III Lemma 2 & App. B (`234, 243, 358-371`, Eqs. 5, 13): $\mathcal{L}_{I_s}(s \mid \mathbf{p}_0)$ | `condLaplaceSensingFactor`, `condLaplaceSensingFormula`, `condLaplaceSensingFormula_eq_raw`, `condLaplace_sensing_given_eq`, `condExp_exp_neg_sensingClutterNorm_ae_eq`, `condLaplace_sensing_unnormalized_eq`, `exists_unnormalized_sensingClutter_laplace_ne` |
| Sec. III Prop. 1 (`248-255`, Eq. 6): conditional sensing CP | `condSensingCoverageIntegrand`, `condSensingCoverageFormula`, `prob_sensingSIRGiven_gt_eq`, `prob_sensingSIRGiven_ge_eq`, `prob_sensingSIRGiven_gt_eq_ge` |
| Sec. III Lemma 3 (`237, 263-266`, Eq. 7): $\mathcal{L}_{I_c}(s \mid \mathbf{p}_0)$ | `condLaplaceCommFactor`, `condLaplaceCommFormula`, `condLaplaceCommFormula_eq_raw`, `condLaplace_comm_given_eq`, `condExp_exp_neg_commInterference_ae_eq` |
| Sec. III Prop. 2 (`271-275`, Eq. 8): conditional communication CP | `condCommCoverageFormula`, `prob_commSIRGiven_gt_eq`, `prob_commSIRGiven_ge_eq`, `prob_commSIRGiven_gt_eq_ge` |
| Sec. III Thm. 1 (`280-295`, Eqs. 9–10): joint JCAS CP | `jcasCoverageProb_eq_expectation`, `jcasCoverageProb_eq_ge`, `jcasCoverageProb_eq_integral`, `jcasCoverageProb_eq_integral_raw` |
| Sec. III Remark (`299`): marginal sensing/communication CPs | `marginal_commCoverageProb_eq`, `marginal_sensingCoverageProb_eq` |
| Sec. IV (`304`): network parameter non-vacuity check | `exists_jcas_network_witness` |

## Formalization Notes

- **Normalization of $I_s$ (Lemma 2, Eq. 5; Appendix B, Eq. 13)**: Section II.D.2 (`main_v2.tex:203`) defines $I_s$ with the radar link constant $c_{\mathrm{rad}} = p_t \lambda^2 / (4\pi)^3$, whereas Lemma 2 (Eq. 5), Appendix B (Eq. 13), and Proposition 1 (Eq. 6) compute the Laplace transform of the normalized clutter interference $\tilde{I}_s = I_s / c_{\mathrm{rad}}$. Both are formalized: `condLaplace_sensing_given_eq` proves Eq. (5) for $\tilde{I}_s$, `condLaplace_sensing_unnormalized_eq` establishes the rescaled identity at $c_{\mathrm{rad}} s$ for unnormalized $I_s$, and `exists_unnormalized_sensingClutter_laplace_ne` demonstrates strict discrepancy for unnormalized $I_s$ when $c_{\mathrm{rad}} \ne 1$. Downstream SIR ratios and coverage probabilities (`Proposition 1`, `Theorem 1`) are invariant because $c_{\mathrm{rad}} > 0$ cancels (`sensingSIR_eq_div_norm`).
- **3GPP 3D antenna cap (`main_v2.tex:184`, Eq. 1)**: The source omits `, SLA` inside `\min\{-G_{3gpp}^V - G_{3gpp}^H\}`; `antennaGain3dDB` applies the standard 3GPP TR 38.900 cap `gMaxDB - min (-(G_V + G_H)) sla`.
- **Proposition 2 prose symbol (`main_v2.tex:271`)**: The prose line writes `\mathcal{P}_s(\theta_s|\mathbf{p}_0)` where Eq. (8) states `\mathcal{P}_c(\theta_c|\mathbf{p}_0)`.
- **Strict vs. non-strict coverage thresholds (`main_v2.tex:215, 290`)**: Definition 1 uses strict `>` thresholds while Eq. (10) uses `≥`; `prob_sensingSIRGiven_gt_eq_ge`, `prob_commSIRGiven_gt_eq_ge`, and `jcasCoverageProb_eq_ge` prove they coincide because the Gamma power gains are atomless.
- **Null-set angular guard in $r_{\max}(\theta, \phi)$ (`main_v2.tex:225`)**: The expression `min ((L/2) / |sin θ cos φ|) (R / √(1 - sin² θ cos² φ))` has vanishing denominators on a Lebesgue null set of angles. `cylinderMaxRadius` guards those boundary angles while `corridorUniform_integral_eq_spherical_raw`, `condLaplaceSensingFormula_eq_raw`, `condLaplaceCommFormula_eq_raw`, and `jcasCoverageProb_eq_integral_raw` prove equality with the raw expression (`cylinderMaxRadiusRaw`) via almost-everywhere equality.
- **Section IV parameters and standing hypotheses (`main_v2.tex:304`)**: Angular beamwidths $(45^\circ, 45^\circ) = (\pi/4, \pi/4)$ and decibel SIR thresholds $(-10, -10)\,\mathrm{dB} = (0.1, 0.1)$ are converted to radians and linear scale; theorems explicitly record non-degeneracy conditions (`0 < L, R, σBar, p_t, wl, θc, θs`, `1 ≤ m`, `2 ≤ N`, `w₀ ≠ 0`) implicitly assumed in the paper.

1. **Normalization of aggregate clutter interference $I_s$ in Lemma 2 and Appendix B (`main_v2.tex:203` vs. `main_v2.tex:234` (Eq. 5) and `main_v2.tex:366` (Eq. 13), `arXiv:2610.01359v1`)**
   - **Discrepancy**: Section II.D.2 (`main_v2.tex:203`) defines the sensing echo power and aggregate clutter interference with the radar link constant $c_{\mathrm{rad}} = p_t \lambda^2 / (4\pi)^3$:
     $$P_{\mathrm{echo}} = p_t g_{\max}^2 h_0^s \sigma_0 l(\|\mathbf{w}_0\|)^2 \frac{\lambda^2}{(4\pi)^3}, \qquad I_s = \sum_{i \in \Phi^!} p_t g_{3gpp}^{3D}(\theta_i, \theta_0, \phi_i, \phi_0)^2 h_i^s \sigma_i l(\|\mathbf{w}_i\|)^2 \frac{\lambda^2}{(4\pi)^3}.$$
     However, Lemma 2 (Eq. 5, `main_v2.tex:234`), Appendix B (Eq. 13, `main_v2.tex:366`), and Proposition 1 (`main_v2.tex:251`, Eq. 6) omit the factor $c_{\mathrm{rad}}$ and evaluate the conditional Laplace transform of the normalized clutter interference
     $$\tilde{I}_s = \frac{I_s}{c_{\mathrm{rad}}} = \sum_{i \in \Phi^!} g_{3gpp}^{3D}(\theta_i, \theta_0, \phi_i, \phi_0)^2 h_i^s \sigma_i l(\|\mathbf{w}_i\|)^2.$$
     For the unnormalized $I_s$, the true conditional Laplace transform is $\mathcal{L}_{I_s}(s \mid \mathbf{p}_0) = \mathcal{L}_{\tilde{I}_s}(c_{\mathrm{rad}} s \mid \mathbf{p}_0)$, which differs strictly from Eq. (5) whenever $s > 0$ and $c_{\mathrm{rad}} \ne 1$.
   - **Counterexample**: Verified under standard Lean axioms in `Papers.arxiv_2610_01359.exists_unnormalized_sensingClutter_laplace_ne` (`Papers/arxiv_2610_01359/InterferenceLaplace.lean`), using the Section IV parameter values ($L = 100$, $R = 5$, $\alpha = 2.2$, $m = 2$, $N = 10$, $\overline{\sigma} = 0.7$, $\theta_{3dB} = \phi_{3dB} = \pi/4$, $G_{\max} = 8$, $\mathrm{SLA} = 30$) together with $p_t = 1$, $\lambda = 1$, $s = 1$, and $\mathbf{w}_0 = (1, 0, 0)$, where $0 < c_{\mathrm{rad}} = 1/(4\pi)^3 < 1$ yields strict inequality ($\ne$, proved via $\mathbb{E}[e^{-s I_s} \mid \mathbf{w}_0] > \text{Eq. (5)}$).
   - **Repair and downstream consistency**: Because $c_{\mathrm{rad}} > 0$ cancels identically in the sensing SIR ratio $\mathrm{SIR}_s = P_{\mathrm{echo}} / I_s$ (`Papers.arxiv_2610_01359.sensingSIR_eq_div_norm` and `sensingSIRGiven_eq_div_norm`), the exact rescaled formula for unnormalized $I_s$ is proved in `Papers.arxiv_2610_01359.condLaplace_sensing_unnormalized_eq`, the exact normalized Lemma 2 (Eq. 5) holds for `sensingClutterNormGiven` in `Papers.arxiv_2610_01359.condLaplace_sensing_given_eq`, and Proposition 1, Theorem 1, and all downstream results hold verbatim.
