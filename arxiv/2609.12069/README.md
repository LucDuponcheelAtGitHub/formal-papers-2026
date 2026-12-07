# Feedback Capacity of Stationary Gaussian Channels: An Optimal Schalkwijk–Kailath Scheme

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of David Fay and Oron Sabag, *"Feedback Capacity of Stationary Gaussian Channels: An Optimal Schalkwijk–Kailath Scheme"* (`arXiv:2609.12069v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Feedback Capacity of Stationary Gaussian Channels: An Optimal Schalkwijk–Kailath Scheme*
- **Author(s)**: David Fay, Oron Sabag
- **Copyright**: Copyright © 2026 David Fay, Oron Sabag (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12069 (`arXiv:2609.12069v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled definitions, assumptions, lemmas, propositions, theorems, algorithms, and examples in `arXiv:2609.12069v1` (`Main_TIT.tex`, Sections I–IV; rates and constellation sizes $\lceil \exp(n R_j) \rceil$ are expressed in natural logarithms consistent with $C_{\mathrm{FB}}(P) = \frac{1}{2}\log(\Psi_Y/\Psi)$, matching base-2 rates under the scaling $R_{j,\mathrm{nats}} = R_{j,\mathrm{bits}} \log 2$):

1. **State-Space Noise Model & Convex Capacity Optimization** (`Papers.arxiv_2609_12069.StateSpaceModel`):
   - Additive colored Gaussian noise channel $y_i = x_i + z_i$, linear state-space realization $(F, G, H, U, L, R)$, Schur stability of $F$ (Assumption 1), and non-white observer dynamics (Assumption 2).
   - Discrete algebraic Riccati equation (DARE) for the Kalman predictor covariance, steady-state observer form, finite-dimensional convex characterization of feedback capacity $C_{\mathrm{FB}}(P) = \frac{1}{2} \log(\Psi_Y / \Psi)$, generalized Schur-complement decompositions, stationary input law $x_i = \Gamma \widehat{\Sigma}^\dagger (\hat{s}_i - \hat{\hat{s}}_i) + m_i$, rational power spectral density realization, and the $\mathrm{ARMA}(1,1)$ example (Example 1).
2. **Optimal Input Law & Component Removal** (`Papers.arxiv_2609_12069.OptimalInputLaw`):
   - Maximal filtering DARE solution and closed-loop spectral radius bound $\rho(F - K_p H) \le 1$.
   - Equivalent $Q$-matrix formulation, discrete Lyapunov equation $\Xi = F \Xi F^\top + K_p K_p^\top$ with $H \Xi H^\top > 0$ (Lemma 3), kernel characterization $\ker(Q) = \{0\} \times \ker(\widehat{\Sigma})$ with $\Xi v = 0$ (Lemma 4), perturbation analysis at Riccati-tight solutions (Lemma 1), existence of Riccati-tight maximal solutions (Lemma 2), and Theorem 1 proving $M = P - \Gamma \widehat{\Sigma}^\dagger \Gamma^\top = 0$ for every optimizer.
3. **Active Modes & Modal Decomposition** (`Papers.arxiv_2609_12069.ActiveModes`):
   - Reduced eigendecomposition $\widehat{\Sigma} = U \Lambda U^\top$ ($\Lambda \succ 0$) and real modal/Jordan similarity $U^\top F_p U = T J T^{-1}$ with polynomial-exponential row decay bounds on $J^{-m}$.
   - Lemma 5 (`activeModes_properties`): $F_p W = W J$ with $J$ invertible, antistability of $J$ ($|\mu| > 1$ for every complex eigenvalue $\mu$ of $J$), Schur stability of $J_Y = W^\dagger (F - K_Y \tilde{H}) W$, and $C_{\mathrm{FB}}(P) = \log |\det J| = \sum_{j=1}^r \log \rho_j$.
4. **PAM Constellations, Rate Allocation & Message Embedding** (`Papers.arxiv_2609_12069.MessageEmbedding`):
   - PAM constellations, rate allocation across active modes, and nearest-neighbor decoding.
   - Message embedding $\Delta_{d+1} = W \mathbf{a}(\theta)$ via $x^d = -C^\dagger W \mathbf{a}(\theta)$ (Lemma 6).
5. **Refinement Dynamics & Effective Gaussian Channel** (`Papers.arxiv_2609_12069.RefinementChannel`):
   - Refinement-phase invariant $\mathbf{w}_i = \mathbf{a}(\theta) - J^{-(i-d-1)} W^\dagger \Delta_i$ and conditional Gaussian law $\mathbf{w}_{n+1} \sim \mathcal{N}(\mathbf{a}(\theta) - J^{-(n-d)} J_Y^{n-d} \mathbf{a}(\theta),\, J^{-(n-d)} \Xi_{n-d} J^{-(n-d)\top})$ with $0 \preceq \Xi_{n-d} \preceq W^\dagger \widehat{\Sigma} W^{\dagger\top}$ (Lemma 7).
6. **Generalized Schalkwijk–Kailath Coding Scheme** (`Papers.arxiv_2609_12069.CodingScheme`):
   - Blind output-driven decoder recursion, closed-loop execution (Algorithm 1), and capacity achievability for every $R < C_{\mathrm{FB}}(P)$ with doubly-exponential maximal error decay $P_{e,\max}^{(n)} \le a \exp(-b \, 2^{c n})$, total transmission energy $\le (n - d) P + K$, and average power $\le P$ under finite zero-padding (Proposition 1).
7. **Stochastic Corollary & ARMA(1,1) Verification** (`Papers.arxiv_2609_12069.NonVacuity`):
   - Almost-sure vanishing of $m_i$ for Gaussian laws at optimal pairs (Theorem 1 corollary), uniqueness and maximality of $\Sigma = 0$ for minimum-phase $\mathrm{ARMA}(1,1)$ models, and explicit verification of all hypotheses and coding-scheme guarantees on a nontrivial $\mathrm{ARMA}(1,1)$ channel ($\alpha = 1/2$, $\beta = 0$, $P = 81/400$, $C_{\mathrm{FB}}(P) = \log(5/4)$).

## Module Map

| Paper Section | Source Reference | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sections I, II-A–D | Eq. (1), Assumptions 1–2, Eq. (12), Example 1 | `Papers/arxiv_2609_12069/StateSpaceModel.lean` | `IsFilteringDARE`, `exists_isFilteringDARE`, `IsNonWhiteObserver`, `IsOptimalPair`, `capacityObj`, `stationaryInputLaw`, `spectralFactorTransfer_arma11` |
| Sections II-B, III, IV-A–B | Theorem 1, Lemmas 1–4 | `Papers/arxiv_2609_12069/OptimalInputLaw.lean` | `spectralRadius_le_one_of_isMaximalFilteringDARE`, `quad_lyapunovXi_pos`, `ker_decisionMatrix_iff`, `schurQ_eq_zero_of_isOptimalQ_of_schurLMI_eq_zero`, `exists_maximal_schurLMI_eq_zero`, `feedbackIndepVar_eq_zero_of_isOptimalPair`, `stationaryInputLaw_eq_of_isOptimalPair` |
| Section IV-C | Lemma 5 | `Papers/arxiv_2609_12069/ActiveModes.lean` | `exists_reduced_eigendecomp_of_posSemidef`, `exists_real_modal_decomp`, `activeModes_properties` |
| Sections III-A, IV-C | Lemma 6 | `Papers/arxiv_2609_12069/MessageEmbedding.lean` | `pamCard`, `nearestNeighborDecode_eq_of_lt`, `exists_rate_allocation`, `embeddingControlMatrix`, `embeddingInput`, `embedding_mismatch_eq` |
| Section IV-C | Lemma 7 | `Papers/arxiv_2609_12069/RefinementChannel.lean` | `skRefinementMismatch`, `skDecoderStat`, `refinementCovSeq`, `effective_channel_invariant`, `refinementCovSeq_loewner_sandwich`, `effective_channel_gaussian_law` |
| Sections III-A, IV-C | Algorithm 1, Proposition 1 | `Papers/arxiv_2609_12069/CodingScheme.lean` | `skAlgorithm1DecoderState`, `skAlgorithm1Decode`, `skClosedLoopOutputs`, `exists_doubly_exponential_sk_scheme` |
| Sections II-D, III, III-A | Theorem 1, Example 1, Proposition 1 | `Papers/arxiv_2609_12069/NonVacuity.lean` | `stationaryInputLaw_ae_eq_of_isOptimalPair`, `isMaximalFilteringDARE_zero_arma11`, `arma11_ex_isOptimalPair`, `arma11_joint_nonvacuity_and_sk_scheme` |
| Umbrella | All sections | `Papers/arxiv_2609_12069.lean` | Re-exports all seven paper modules |
