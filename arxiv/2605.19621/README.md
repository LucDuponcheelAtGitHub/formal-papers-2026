# Diffusion Graph Posterior Sampling for Nonlinear Inverse Problems with Application to Electrical Impedance Tomography (`arXiv:2605.19621v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Diffusion Graph Posterior Sampling for Nonlinear Inverse Problems with Application to Electrical Impedance Tomography*
- **Author(s)**: Giovanni S. Alberti, Damiana Lazzaro, Serena Morigi, Matteo Santacesaria, Shibo Wang
- **Copyright**: Copyright © 2026 Giovanni S. Alberti, Damiana Lazzaro, Serena Morigi, Matteo Santacesaria, Shibo Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19621 (`arXiv:2605.19621v1`); arXiv eess.IV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical results, algorithmic formulations, graph regularizers, graph U-Net architecture definitions, continuum Electrical Impedance Tomography (EIT) weak formulations, and evaluation metrics in `arXiv:2605.19621v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Diffusion Noise Schedules & Reverse Samplers (`DiffusionSchedule.lean`)**: Variance schedule $\{\beta_t\}_{t=1}^T \subset (0, 1)$, cumulative signal retention $\bar{\alpha}_t = \prod_{s=1}^t (1 - \beta_s)$, unconditional Tweedie formula and noise-prediction Tweedie estimator $\hat{x}_0(x_t)$, stochastic DDPM and deterministic DDIM reverse steps, their unified linear decomposition $x_{t-1} = A_t \hat{x}_0(x_t) + B_t x_t + C_t$, and the predicted-noise equivalence in Remark 1.
- **Conditional Tweedie Formula & Regularized Conditional Posterior Mean (`ConditionalTweedie.lean`)**: Isotropic Gaussian transition density $\mathcal{N}(x_t \mid \alpha_t x_0, \sigma_t^2 I)$ on `EuclideanSpace ℝ (Fin N)`, log-gradient identity $\nabla_{x_t} \log p_t(x_t \mid x_0) = \sigma_t^{-2}(\alpha_t x_0 - x_t)$, dominated differentiation under the integral sign establishing Appendix Lemma 1 (`Conditional Tweedie's formula`), regularized diffusion-space posterior score decomposition, and Section 4 Proposition 1 (`Regularized Conditional Posterior Mean`).
- **RDPS Guidance, Algorithm 1 (`DDIM-RDPS`), & Graph Regularizers (`RDPSAlgorithm.lean`)**: Guidance correction $\Delta_t$, linear step-size scaling $\eta_t = A_t (1 - \bar{\alpha}_t)/\sqrt{\bar{\alpha}_t}$, single-step and multi-step `DDIM-RDPS` updates (Algorithm 1) with adaptive step-size bounds and coordinatewise positivity projection invariance ($x_{t-1} \ge \epsilon > 0$), and explicit graph regularizers on `SimpleGraph V` (`Tik`, `GTik` with incidence-Laplacian identity, and anisotropic `TV` with triangle inequality, homogeneity, and smoothed differentiable surrogate).
- **Multi-Scale Graph Score Network (`GraphScoreNetwork.lean`)**: SELU activation, sinusoidal time positional encoding $t_{\mathrm{emb}}$, graph input embedding $\mathcal{E}_{\mathrm{in}}$, edge and node convolutional kernels $\sigma_{\mathrm{edge}}, \sigma_{\mathrm{node}}$ built on `NeuralNetwork.LayerNormAffine`, two-layer graph convolutional blocks $\mathcal{G}_k = \mathcal{C}_k^{(2)} \circ \mathcal{C}_k^{(1)}$, multi-scale GU-Net encoding/coarsest/decoding operators with skip connections, full network $\mathrm{DGN}_\theta$, and an explicit two-scale triangle-mesh instantiation.
- **Continuum EIT Model, Evaluation Metrics, & Adaptive Schedule (`EITInverseProblem.lean`)**: Admissible conductivities $0 < c_{\min} \le \sigma(x) \le c_{\max}$ on $\Omega \subset \mathbb{R}^d$, weighted elliptic conductivity bilinear form $a_\sigma(u, v) = \int_\Omega \sigma \langle \nabla u, \nabla v \rangle\,\mathrm{d}x$ on $W^{1,2}(\Omega)$, energy nonnegativity and coercivity bounds, Alessandrini's nonlinear energy identity, discrete reconstruction metrics (`MSE`, `RMSE`, `RelErr`, `SSIM` with exact recovery and Cauchy–Schwarz bound $|\mathrm{SSIM}_k| \le 1$), noise levels $\sigma_1, \sigma_2$, equal-variance Laplace scale $b = \sigma_y / \sqrt{2}$, and clipped adaptive regularization schedule $\lambda_t$.

## Module Map

- `Papers/arxiv_2605_19621.lean` — Root module exporting all formalized components.
- `Papers/arxiv_2605_19621/DiffusionSchedule.lean` — Section 3 diffusion variance schedules, Tweedie estimator, DDPM/DDIM/linear reverse transitions, and Remark 1.
- `Papers/arxiv_2605_19621/ConditionalTweedie.lean` — Appendix Lemma 1 (`Conditional Tweedie's formula`) and Section 4 Proposition 1 (`Regularized Conditional Posterior Mean`).
- `Papers/arxiv_2605_19621/RDPSAlgorithm.lean` — Section 4 guidance steps, Algorithm 1 (`DDIM-RDPS`), and Section 4.1.1 graph regularizers (`Tik`, `GTik`, `TV`).
- `Papers/arxiv_2605_19621/GraphScoreNetwork.lean` — Section 5 multi-scale Graph U-Net (`DGN_θ`) architecture and two-scale triangle-mesh instantiation.
- `Papers/arxiv_2605_19621/EITInverseProblem.lean` — Section 6 continuum EIT weak formulation, Section 7.2 reconstruction metrics, and Section 7.4 noise and adaptive regularization formulas.
- `## Formalization Notes` — Source correspondence notes.
