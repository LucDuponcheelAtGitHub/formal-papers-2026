# Bayesian 3D Steerable CNNs: Enabling Equivariance and Uncertainty Quantification Simultaneously

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Abhishek Keripale, Ponkrshnan Thiagarajan, and Susanta Ghosh, *Bayesian 3D Steerable CNNs: Enabling Equivariance and Uncertainty Quantification Simultaneously* (`arXiv:2606.15479v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Bayesian 3D Steerable CNNs: Enabling Equivariance and Uncertainty Quantification Simultaneously*
- **Author(s)**: Abhishek Keripale, Ponkrshnan Thiagarajan, Susanta Ghosh
- **Copyright**: Copyright © 2026 Abhishek Keripale, Ponkrshnan Thiagarajan, Susanta Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.15479 (`arXiv:2606.15479v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Map

The formalization covers every mathematical definition, proposition, and analytical identity in the compiled source (`main.tex` and `appendix.tex`, `arXiv:2606.15479v1`) under standard Lean axioms; the empirical ModelNet10 experiments, GPU training curves, and numerical plots in Sections 5–6 and Appendices A–B are experimental evaluations rather than mathematical theorems.

- [`Papers/arxiv_2606_15479.lean`](Papers/arxiv_2606_15479/): root module re-exporting all formalization submodules.
- [`Papers/arxiv_2606_15479/SteerableEquivariance.lean`](Papers/arxiv_2606_15479/SteerableEquivariance.lean):
  - Induced left action $[\pi_\rho(g, t) f](x) = \rho(g)\, f(g^{-1} \cdot (x - t))$ of $G \ltimes V$ on feature fields (`inducedFieldAction`), identity and semidirect product composition laws, and trivial-representation pullback (Section 3.1).
  - Steerability (intertwiner) constraint $K(g \cdot x) = \rho_{\mathrm{out}}(g)\, K(x)\, \rho_{\mathrm{in}}(g)^{-1}$ (`IsSteerableKernel`, Eq. (2)), equivalence with the vectorized Kronecker product form for orthogonal fiber representations (`isSteerableKernel_iff_kronecker`), Clebsch–Gordan conjugation (`clebschGordan_conjugation`, Eq. (3)), and $(G \ltimes V)$-equivariance of spatial convolution (`steerableConv_equivariant`, Eq. (1)).
  - **Proposition 1** (`prop_equivariance`, `prop_equivariance_prob`, `prop_equivariance_ae`, Section 4.1): preservation of the steerability constraint for any linear combination $K(x; \mathbf{w}) = \sum_{b=1}^B w_b \kappa_b(x)$ of $G$-steerable basis kernels for every $\mathbf{w} \in \mathbb{R}^B$ and with probability $1$ under any probability measure $q$ on $\mathbb{R}^B$.
  - Multi-layer equivariance composition (`equivariantLayer_comp`), invariance under $\ell = 0$ trivial-representation pooling (`trivial_rep_pooling_invariant`, Appendix C), and vanishing of the empirical equivariance error (`empiricalEquivarianceError_eq_zero`, Eq. (12)).
- [`Papers/arxiv_2606_15479/VariationalUQ.lean`](Papers/arxiv_2606_15479/VariationalUQ.lean):
  - Mean-field Gaussian variational posterior $q(\mathbf{w} \mid \boldsymbol{\mu}, \boldsymbol{\rho}) = \prod_{b} \mathcal{N}(w_b; \mu_b, \mathrm{softplus}(\rho_b)^2)$ (`meanFieldGaussianPosterior`, Eq. (6)) and isotropic Gaussian prior (`isotropicGaussianPrior`).
  - Closed-form Kullback–Leibler divergence (`toReal_klDiv_meanFieldGaussianPosterior`, Eq. (8)), reparameterization trick pushforward identity (`reparameterization_map_eq_posterior`, Eq. (9)), Evidence Lower Bound (`elboObjective`, Eq. (7)), and per-batch training objective (`batchTrainLoss`, Eq. (10)).
  - Decomposition of total categorical predictive covariance into positive semidefinite aleatoric and epistemic components (`aleatoric_add_epistemic_eq_total`, `aleatoricCovariance_posSemidef`, `epistemicCovariance_posSemidef`, Eq. (11)), additive scalar uncertainty traces (`totalScalarUncertainty_eq_add`), Expected Calibration Error bounds (`expectedCalibrationError_nonneg`, `expectedCalibrationError_le_one`, Section 4.2), and a 3D $\mathrm{O}(3)$-steerable radial basis instantiation (`radialVectorBasisKernel_isSteerable`, `bayesianIsotropicKernel_prob_steerable`).

## Formalization Notes

- **Orthogonal representation hypothesis for the vectorized Kronecker form**: In Section 3.1, the paper rewrites the steerability constraint (Eq. (2)) in vectorized Kronecker form $\mathrm{vec}(K(g \cdot x)) = (\rho_{\mathrm{in}}(g) \otimes \rho_{\mathrm{out}}(g))\, \mathrm{vec}(K(x))$, following the standard compact-group convention of orthogonal representations ($\rho_{\mathrm{in}}(g)^T = \rho_{\mathrm{in}}(g)^{-1}$). In `isSteerableKernel_iff_kronecker`, this orthogonality condition is stated explicitly as `hOrth : ∀ g, (ρIn g).valᵀ = (ρIn g⁻¹).val`, while the matrix-form steerability results (`prop_equivariance`, `steerableConv_equivariant`) hold for general $\mathrm{GL}$-representations without requiring orthogonality.
