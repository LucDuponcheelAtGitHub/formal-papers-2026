# How Quantum Circuits Actually Learn: A Causal Identification of Genuine Quantum Contributions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and theoretical results of Cyrille Yetuyetu
Kesiku and Begonya Garcia-Zapirain (`arXiv:2603.16321v1`).

## Source & Attribution

- **Title**: *How Quantum Circuits Actually Learn: A Causal Identification of Genuine Quantum Contributions*
- **Author(s)**: Cyrille Yetuyetu Kesiku, Begonya Garcia-Zapirain
- **Copyright**: Copyright © 2026 Cyrille Yetuyetu Kesiku, Begonya Garcia-Zapirain (retained under CC-BY-4.0).
- **Source**: https://arxiv.org/abs/2603.16321 (`arXiv:2603.16321v1`; arXiv `quant-ph`, `math.QA`; 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`; https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Authors & License**: Google DeepMind; Lean 4 formalization licensed under `Apache-2.0` (see `formalization.yaml`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC-BY-4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. The original authors were not contacted (`author_endorsement: not-contacted`), and no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper-specific types, definitions, lemmas, and theorems live inside
  `namespace Papers.arxiv_2603_16321`.
- **Formalized mathematical scope**: Covers the multi-qubit state-space bipartition, gate set, and
  five parameterized quantum circuit topologies (`deep`, `full`, `linear`, `ring`, `pairwise`);
  Pauli-$Z_0$ readout probabilities, directional outcome transformation, binary cross-entropy loss,
  and the four bipartite quantum mediators $(S_A, \gamma_A, L_A, I(A{:}B))$ with pure-state
  identities and spectral bounds; exact bipartite disentanglement of four-qubit `pairwise`
  circuits; the Neyman--Rubin counterfactual mediation model, linear structural equations,
  identifying assumptions (Sequential Ignorability, No Treatment-Mediator Interaction, Consistency
  and SUTVA), design-satisfaction propositions, and Theorem 1 ($\mathrm{ATE} = \tau +
  \bm{\beta}^\top \bm{\alpha}$); Mean Absolute Mediated Contribution (MAMC), Relative Quantum
  Contribution (RQC), intra-sample threshold $\epsilon_{\mathrm{intra}} = c \cdot
  \mathrm{SD}(\Delta Y_s)$, and the Table 1 / nine-cell $(\mathrm{NIE}, \Delta Y)$ mediation
  regimes; pure-state mediator rank geometry and four-basis invariance of $\tau$ and
  $\mathrm{NIE}$; pooled OLS estimation, sample-clustered Eicker--Huber--White covariance and
  standard errors, paired nonparametric percentile bootstrap confidence intervals, model-validation
  identities, and asymptotic (almost-sure and in-probability) OLS consistency.
- **Empirical evaluations**: Numerical Adam training runs, PCA preprocessing, and empirical
  benchmark tables and diagnostic plots on the UCI Breast Cancer Wisconsin, Diabetes, and
  Ionosphere datasets (Figures 2--5, Supplementary Figures 12--17, Supplementary Tables I--III) are
  empirical evaluations rather than deductive mathematical statements and are not modeled as
  empirical lookup tables.

## Formalization Notes

Three statement clarifications encountered while formalizing `arXiv:2603.16321v1`
(`How_Quantum_Circuits_Actually_Learn__A_Causal_Identification_of_Genuine_Quantum_Contributions.tex`)
are accompanied by explicit counterexamples and sharp repaired statements proved in
`Papers/arxiv_2603_16321/`:

1. **Pure-State Mediator Matrix Rank (Appendix D.2, Lemma 2)**
   (`How_Quantum_Circuits_Actually_Learn__A_Causal_Identification_of_Genuine_Quantum_Contributions.tex:766-774`,
   `How_Quantum_Circuits_Actually_Learn__A_Causal_Identification_of_Genuine_Quantum_Contributions.tex:622`,
   `arXiv:2603.16321v1`):
   The paper writes $\mathrm{rank}(\bm{M}) = 2$ due to $I(A{:}B) = 2 S_A$ and $L_A = 1 - \gamma_A$.
   Because $I(A{:}B) = 2 S_A$ is homogeneous linear whereas $L_A = 1 - \gamma_A$ (i.e.,
   $\gamma_A + L_A = 1$) is affine, the uncentered $m \times 4$ mediator matrix $\bm{M}$ satisfies
   only the single homogeneous relation $M_{\cdot, 3} = 2 M_{\cdot, 0}$ and has sharp rank upper
   bound $3$ rather than $2$. Conversely, rank is an upper bound rather than an equality across
   all pure-state families: on four-qubit `pairwise` circuit states every row is $(0, 1, 0, 0)$, so
   the uncentered rank is $1$ and the centered rank is $0$. Column-centering ($\widetilde{\bm{M}}$),
   taking paired differences ($\Delta \bm{M}$), or prepending the intercept column
   ($[\mathbf{1}, \bm{M}]$) absorbs the affine offset and restores the intended two-dimensional
   mediator variation; similarly, Appendix B.1's strict $\bm{\Sigma}_M \succ 0$
   (`How_Quantum_Circuits_Actually_Learn__A_Causal_Identification_of_Genuine_Quantum_Contributions.tex:622`)
   holds on any two-mediator independent basis (`HasErrorStructure`),
   whereas the full four-mediator pure-state covariance is positive semidefinite of rank at most $2$
   (`HasSemidefErrorStructure`).
   - *Counterexamples*: `Papers.arxiv_2603_16321.pureStateMediatorMatrix_threeStateTwoQubitWitness_rank`,
     `Papers.arxiv_2603_16321.exists_pureStateMediatorMatrix_rank_three`,
     `Papers.arxiv_2603_16321.pureStateMediatorMatrix_pairwise_rank_eq_one`, and
     `Papers.arxiv_2603_16321.centeredMediatorMatrix_pairwise_rank_eq_zero`
     (`Papers/arxiv_2603_16321/PureStateIdentifiability.lean`).
   - *Repaired statements*: `Papers.arxiv_2603_16321.pureStateMediatorMatrix_rank_le_three`
     ($\mathrm{rank}(\bm{M}) \le 3$), `Papers.arxiv_2603_16321.centeredMediatorMatrix_rank_le_two`
     ($\mathrm{rank}(\widetilde{\bm{M}}) \le 2$),
     `Papers.arxiv_2603_16321.pairedMediatorDiffMatrix_rank_le_two`
     ($\mathrm{rank}(\Delta \bm{M}) \le 2$), and
     `Papers.arxiv_2603_16321.augmentedMediatorMatrix_rank_le_three`
     ($\mathrm{rank}([\mathbf{1}, \bm{M}]) \le 3$).

2. **Coordinatewise vs. Composite OLS Consistency under Pure States (Appendix E.1, Theorem 3)**
   (`How_Quantum_Circuits_Actually_Learn__A_Causal_Identification_of_Genuine_Quantum_Contributions.tex:820-829`,
   `arXiv:2603.16321v1`):
   Theorem 3 (*Consistency of OLS Estimators*) states $(\hat{\tau}, \hat{\bm{\beta}}, \hat{\bm{\alpha}})
   \xrightarrow{p} (\tau, \bm{\beta}, \bm{\alpha})$ as $N_{\mathrm{test}} \to \infty$. On general
   $K$-mediator designs with nonsingular population cluster Gram matrix $\mathbb{E}[\bm{X}_s^\top
   \bm{X}_s]$ (including any two-mediator pure-state basis from Proposition 1), full coordinatewise
   consistency holds both almost surely and in
   probability. When all four pure-state mediators $(S_A, \gamma_A, L_A, I(A{:}B))$ are included
   simultaneously in the 6-column pooled outcome design $\bm{X} = [\mathbf{1}, t, S_A, \gamma_A,
   L_A, I(A{:}B)]$, the pure-state relations force $\mathrm{rank}(\bm{X}) \le 4 < 6$ for every
   sample size $N$, giving $\bm{X}^\top \bm{X}$ a two-dimensional kernel spanned by
   $(-c_2, 0, -2 c_1, c_2, c_2, c_1)$. Hence individual $\tilde{\beta}_{N,k}$ are not uniquely
   identified and need not converge across global OLS minimizers, whereas $\hat{\bm{\alpha}}_N$,
   $\tilde{\tau}_N$, the composite slopes $(\tilde{\beta}_{N,0} + 2\tilde{\beta}_{N,3},
   \tilde{\beta}_{N,1} - \tilde{\beta}_{N,2})$, and the total indirect effect $\tilde{\bm{\beta}}_N^\top
   \hat{\bm{\alpha}}_N$ converge almost surely and in probability for every normal-equation
   solution whenever the reduced 4-column population Gram matrix on $(1, t, S_A, \gamma_A)$ is
   nonsingular.
   - *Counterexamples*: `Papers.arxiv_2603_16321.pureState_individual_beta_nonidentifiable`
     (`Papers/arxiv_2603_16321/PureStateIdentifiability.lean`),
     `Papers.arxiv_2603_16321.exists_pureState_olsMinimizer_not_consistent_beta`, and
     `Papers.arxiv_2603_16321.exists_consistent_pureState_quantum_ols`
     (`Papers/arxiv_2603_16321/OlsConsistency.lean`).
   - *Repaired statements*: `Papers.arxiv_2603_16321.consistency_of_ols_estimators_fullRank`,
     `Papers.arxiv_2603_16321.tendsto_ae_pooledOutcomeOlsEstimate`,
     `Papers.arxiv_2603_16321.tendsto_ae_pureState_ols_effects`, and
     `Papers.arxiv_2603_16321.tendstoInMeasure_pureState_ols_effects`
     (`Papers/arxiv_2603_16321/OlsConsistency.lean`).

3. **Algebraic Vanishing of the Relative Consistency Error (Section 4 & Appendix E.4, Proposition 2)**
   (`How_Quantum_Circuits_Actually_Learn__A_Causal_Identification_of_Genuine_Quantum_Contributions.tex:451-456`,
   `How_Quantum_Circuits_Actually_Learn__A_Causal_Identification_of_Genuine_Quantum_Contributions.tex:854-864`,
   `arXiv:2603.16321v1`):
   Section 4 and Appendix E.4 propose $\epsilon_{\mathrm{rel}} = |\widehat{\mathrm{ATE}} -
   (\hat{\tau} + \hat{\bm{\beta}}^\top \hat{\bm{\alpha}})| / (|\widehat{\mathrm{ATE}}| +
   10^{-12}) < 0.05$ as a goodness-of-fit criterion confirming the additive linear specification.
   For every paired dataset $(M, Y)$ of size $N > 0$ and every normal-equation solution
   $(\hat{\tau}_0, \hat{\tau}, \hat{\bm{\beta}})$ of the pooled OLS regression with intercept
   $\mathbf{1}$ and binary treatment column $t \in \{0, 1\}$, the first two normal equations imply
   $\widehat{\mathrm{ATE}} = \hat{\tau} + \hat{\bm{\beta}}^\top \hat{\bm{\alpha}}$ identically
   in exact arithmetic, so $\epsilon_{\mathrm{rel}} = 0 < 0.05$ holds automatically even when
   treatment-mediator interactions $\bm{\gamma}^\top (t \bm{M}_{s,t})$ violate
   `NoTreatmentMediatorInteraction` and bias $\hat{\tau}$ away from `empiricalNDE`. Empirical
   testing of Assumption 2 therefore relies on the augmented interaction specification
   (`augmentedInteractionDesign`) also specified in Section 4
   (`How_Quantum_Circuits_Actually_Learn__A_Causal_Identification_of_Genuine_Quantum_Contributions.tex:456`).
   - *Identity & counterexample*: `Papers.arxiv_2603_16321.pooledOls_empiricalATE_eq_decomp`,
     `Papers.arxiv_2603_16321.relativeConsistencyError_eq_zero_of_normalEq`,
     `Papers.arxiv_2603_16321.passesGoodnessOfFit_of_normalEq`,
     `Papers.arxiv_2603_16321.exists_interacting_dgp_passesGoodnessOfFit`, and
     `Papers.arxiv_2603_16321.augmentedInteractionDesign`
     (`Papers/arxiv_2603_16321/StatisticalInference.lean`).

## Module Map

| Module | Primary Mathematical Content |
| :--- | :--- |
| `Papers/arxiv_2603_16321/QuantumCircuits.lean` | Multi-qubit bipartition $A \mid B$ ($\lvert A \rvert = \lceil n/2 \rceil$), Pauli rotation gates $R_X, R_Y, R_Z$, $\mathrm{CNOT}$ unitaries (`QuantumInformation.cnotOp`), $R_Y$ angle encoding, and the five circuit topologies (`deep`, `full`, `linear`, `ring`, `pairwise`) with exact $\mathrm{CNOT}$ gate counts (Section 4 & Supplementary Fig. 11). |
| `Papers/arxiv_2603_16321/QuantumMediators.lean` | Pauli-$Z_0$ readout probability, directional outcome transformation, binary cross-entropy loss, reduced density matrix $\rho_A = \mathrm{Tr}_B(\lvert \psi \rangle \langle \psi \rvert)$, mediators $(S_A, \gamma_A, L_A, I(A{:}B))$, pure-state identities $S_{AB} = 0$, $S_B = S_A$, $I(A{:}B) = 2 S_A$, and $L_A = 1 - \gamma_A$, spectral bounds, and two-qubit $R_Y$--$\mathrm{CNOT}$ / Bell-state witnesses (Section 4 & Appendix A.2). |
| `Papers/arxiv_2603_16321/PairwiseTopology.lean` | Bipartite product-state invariance of four-qubit `pairwise` circuits across qubits $\{0,1\} \mid \{2,3\}$ ($S_A = 0$, $I(A{:}B) = 0$, $\gamma_A = 1$, $L_A = 0$), contrasted against all four connected topologies (`deep`, `full`, `linear`, `ring`) achieving $S_A = 1$ (`exists_pos_entanglementEntropy_iff_ne_pairwise`) and evaluated via `predictedProb`, `directionalOutcome`, and `binaryCrossEntropy` (Sections 2.4 & 4). |
| `Papers/arxiv_2603_16321/CausalDecomposition.lean` | Paired counterfactual potential outcomes, linear structural equations, multi-sample error structure (`HasErrorStructure`, `HasSemidefErrorStructure`), Assumptions 1--3 (`SequentialIgnorability`, `NoTreatmentMediatorInteraction`, `ConsistencyAndSUTVA`), design-satisfaction and nonparametric-to-parametric identification theorems (`sequentialIgnorability_identifies_linearCausalEquations`), Theorem 1 (`counterfactual_causal_decomposition`, `empirical_counterfactual_causal_decomposition`), and concrete joint witnesses (Sections 2.1--2.2 & Appendices A.3--D.1). |
| `Papers/arxiv_2603_16321/MediationRegimes.lean` | `mamc` ($\overline{\mathcal{E}}_{M_k}$), `rqc` ($\mathrm{RQC}_{M_k}$), `intraSampleThreshold` ($\epsilon_{\mathrm{intra}} = c \cdot \mathrm{SD}(\Delta Y_s)$), `MediationRegime` (Table 1 uniqueness and joint realizability), `PlaneMediationRegime` (nine-cell plane partition, joint realizability across all nine cells, and excluded `quantumIdle` / `architectureDeleterious` regimes), and `pairwise` zero-mediation regime trichotomy excluding `quantumAdvantage` (Sections 2.3--2.4 & 4). |
| `Papers/arxiv_2603_16321/PureStateIdentifiability.lean` | Sharp rank bounds and two-/four-qubit witnesses for `pureStateMediatorMatrix`, `centeredMediatorMatrix`, `pairedMediatorDiffMatrix`, and `augmentedMediatorMatrix` (Lemma 2), plus `pureStateReparamMatrix`, normal-equation identifiability, four-basis invariance (`PureStateMediatorBasis`), and individual-$\beta_k$ non-identifiability (Proposition 1, Appendix D.2). |
| `Papers/arxiv_2603_16321/StatisticalInference.lean` | Stacked $2N$ dataset, `pooledMediatorEstimate` ($\hat{\bm{\alpha}}$), `pooledOutcomeOlsEstimate` ($(\hat{\tau}_0, \hat{\tau}, \hat{\bm{\beta}})$), `clusterRobustCov` (with sandwich inverse identity) and `clusterRobustSE`, `percentileBootstrapCI` and `percentileBootstrapCI95`, algebraic normal-equation identity `pooledOls_empiricalATE_eq_decomp`, `augmentedInteractionDesign`, and end-to-end four-qubit circuit pipeline `fourQubit_deep_vs_pairwise_causal_pipeline` (Section 4 & Appendices E.1--E.4). |
| `Papers/arxiv_2603_16321/OlsConsistency.lean` | Almost-sure and in-probability consistency of full-rank pooled OLS estimators (`consistency_of_ols_estimators_fullRank`), pure-state rank-deficient consistency of $(\hat{\bm{\alpha}}_N, \tilde{\tau}_N, \tilde{\bm{\beta}}_N^\top \hat{\bm{\alpha}}_N)$ for arbitrary normal-equation solutions (`tendsto_ae_pureState_ols_effects`, `tendstoInMeasure_pureState_ols_effects`), pure-state bootstrap invariance, and an infinite-product two-qubit witness (Appendices E.1 & E.3). |

## Shared Upstream Foundations

This formalization builds directly on shared upstream definitions in `Mathlib`, `TauCeti`, and
`PaperLib`, including:

- `PaperLib/LinearAlgebra/QuantumInformation/{Basic,PauliGroup,QAOA,QuantumGates}.lean` and
  `PaperLib/InformationTheory/QuantumEntropy/{Gibbs,Bipartite}.lean` for multi-qubit Hilbert
  spaces, Pauli/rotation unitaries, controlled-NOT gates, partial traces, purity, linear entropy,
  base-2 von Neumann entropy, and quantum mutual information.
- `PaperLib/Statistics/Causal/{PotentialOutcome,Mediation}.lean` for potential-outcome treatment
  effects, natural direct and indirect effects, sequential ignorability, and linear structural
  equation mediation.
- `PaperLib/Statistics/LinearModel/{MultipleOLS,Consistency}.lean`,
  `PaperLib/Statistics/Nonparametric/HigherMoments.lean`, and
  `TauCeti/Data/Fin/Tuple/OrderStatistic.lean` for multivariate and cluster-pooled OLS normal
  equations, strong-law and in-probability consistency under rank-deficient reparameterizations,
  sample standard deviations, and empirical order statistics.
