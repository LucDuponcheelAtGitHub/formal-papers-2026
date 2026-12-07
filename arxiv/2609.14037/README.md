# Beam Squint and Aperture--Bandwidth Limitations in Wideband RIS-Assisted THz Links

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, exact channel-power moments, closed-form Meijer-$G$ ergodic-rate identities, and aperture--bandwidth metrics from *Beam Squint and Aperture--Bandwidth Limitations in Wideband RIS-Assisted THz Links* (`arXiv:2609.14037v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Beam Squint and Aperture--Bandwidth Limitations in Wideband RIS-Assisted THz Links*
- **Author(s)**: Waqas Khalid, Chiew Foong Kwong, David Chieng, Qianyu Liu
- **Copyright**: Copyright © 2026 Waqas Khalid, Chiew Foong Kwong, David Chieng, Qianyu Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14037 (`arXiv:2609.14037v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Content**: Covers all analytical definitions, propositions, and lemmas in `conference_101719.tex` (`arXiv:2609.14037v1`):
  - **Section II (`SystemModel.lean`)**: OFDM subcarrier frequencies $f_k$ and center index $k_{\mathrm c}$, deterministic cascaded THz path gain $\beta_k$, beam-squint phase progression $\nu_k$, finite-aperture array factors $D_{\ell,k}$ (closed-form Dirichlet kernel, removable singularity at $\ell\nu_k = 2\pi m$, and first null at $|\nu_k| = 2\pi/N$), effective channel $H_k$, normalized channel power $Z_k$, pre-combining SNR $\rho_k$, wideband ergodic rate $\overline{R}$, and first-null aperture--bandwidth limit $W_{\mathrm{null}}$.
  - **Section III-A (`ElementaryMoments.lean`, `ChannelPowerMoments.lean`)**: Canonical $N$-element independent product probability measure (`Measure.pi` of proper complex Gaussians and uniform phase quantization errors on $[-\Delta_B, \Delta_B]$), double-Rayleigh amplitude moments $\mu_r$ ($r = 1, \dots, 4$), phase-quantization characteristic coefficients $q_\ell = \operatorname{sinc}(\ell \Delta_B)$ and continuous-phase limit $B \to \infty$, central mixed moments $(\alpha, \xi, \zeta, t, u)$, **Lemma 1** exact first and second channel-power moments $M_{1,k} = \mathbb{E}[Z_k]$ and $M_{2,k} = \mathbb{E}[Z_k^2]$, and strict variance positivity $M_{1,k}^2 < M_{2,k}$ for $N \ge 1$ and $\Omega_g, \Omega_h > 0$.
  - **Sections III-B & IV (`ErgodicRate.lean`)**: Gamma moment-matching shape and scale parameters $(\kappa_k, \theta_k)$ matching $M_{1,k}$ and $M_{2,k}$, Gamma PDF and regularized incomplete Gamma CDF $P(\kappa_k, z/\theta_k)$, **Proposition 1** exact Mellin--Barnes Meijer-$G$ representation of the Gamma-approximated per-subcarrier and wideband ergodic rates via `SpecialFunctions.meijerG`, normalized power CDF $F^\Gamma_{V_k}(v)$, Kolmogorov--Smirnov distance $D_{\mathrm{KS}}$, beam-squint-induced relative rate loss $L_R$ (including vanishing loss in the narrowband limit), and joint non-vacuity verification on the Section IV benchmark configuration.
- **Boundary**: Empirical Monte Carlo simulation curves and numerical plots in Section IV (Figures 2–4) are simulation illustrations rather than mathematical theorems and are not formalized as numeric data tables.

## Module Map

- [`Papers/arxiv_2609_14037.lean`](Papers/arxiv_2609_14037/) — root export module importing all paper components.
- [`Papers/arxiv_2609_14037/SystemModel.lean`](Papers/arxiv_2609_14037/SystemModel.lean) — deterministic system model, array factors, and first-null bandwidth.
- [`Papers/arxiv_2609_14037/ElementaryMoments.lean`](Papers/arxiv_2609_14037/ElementaryMoments.lean) — canonical product channel space, double-Rayleigh moments, phase-error characteristic coefficients, and central mixed moments.
- [`Papers/arxiv_2609_14037/ChannelPowerMoments.lean`](Papers/arxiv_2609_14037/ChannelPowerMoments.lean) — exact first and second channel-power moments (Lemma 1) and strict positive variance.
- [`Papers/arxiv_2609_14037/ErgodicRate.lean`](Papers/arxiv_2609_14037/ErgodicRate.lean) — Gamma moment matching, closed-form Meijer-$G$ ergodic rate (Proposition 1), Section IV metrics, and end-to-end assembly.
- [`PaperLib/Analysis/SpecialFunctions/MeijerG/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/MeijerG/Basic.lean) — reusable Mellin--Barnes contour integral definition of the Meijer $G$-function and Gamma--logarithm convolution identity.

## Building

```bash
lake build
```
