# Formalization of `arXiv:2608.11321v1`: Spectral graph clustering with inhomogeneous latent geometry

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Konstantin Avrachenkov, Lucas S. Sibemberg, and Alexander Van Werde, *Spectral graph clustering with inhomogeneous latent geometry* (`arXiv:2608.11321v1`, 2026).

## Source & Attribution

- **Title**: *Spectral graph clustering with inhomogeneous latent geometry*
- **Author(s)**: Konstantin Avrachenkov, Lucas S. Sibemberg, Alexander Van Werde
- **Copyright**: Copyright © 2026 Konstantin Avrachenkov, Lucas S. Sibemberg, Alexander Van Werde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.11321 (`arXiv:2608.11321v1`); arXiv cs.SI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Appendix A erratum & repair**: Literal Assumption 4 (`ass: NontrivialApx`, `HasDistinctRows P`), Lemma `lem: discontinuity2`, and Theorem `thm: AlgGuarantee2` (`main.tex:1207-1354`) are false when two distinct rows of `P` are positive scalar multiples of each other. Both the literal disproofs (`disproof_lem_discontinuity2`, `disproof_thm_algGuarantee2`, `thm_algGuarantee2_literal_false`) and the repaired multi-cluster recovery guarantees under the sharp hypothesis `HasNonProportionalRows M.P` (`lem_discontinuity2_repaired`, `rem_admissibleRange2_repaired`, `thm_algGuarantee2_repaired`) are formalized in full; see [Formalization Notes](#formalization-notes).
- **Experimental / appendix calculations**: Empirical dataset statistics and simulation plots (`sec: RealWorld`, Appendix B, Appendix D) carry no theorem obligations, while their theoretical model constructions (`example: Geometric`, `fig:01`), real-data eigenvalue estimators (`eq: P_real`, `eq:GrumpySax`), and Appendix C non-simplicity Fourier identities (`eq:plus_cond`–`eq:plus_cond2`, `eq:AngryLeaf`, substituting `d = 2` on `𝕋²` in `main.tex:1449`) are formalized in `ExampleModels.lean` and `Examples.lean`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv-2608.11321.lean`](Papers/arxiv_2608_11321/) | Root export re-exporting all 27 formalization submodules |
| [`Defs.lean`](Papers/arxiv_2608_11321/Defs.lean) | `LatentSpaceModel`, `MultiClusterModel`, `TwoClusterModel`, `HasDistinctRows`, `HasNonProportionalRows`, `edgeKernel`, `BlockLatentSpaceSample`, `IsSuperLogSparsity`, `Aas`, `TendstoInProb` |
| [`DBSCAN.lean`](Papers/arxiv_2608_11321/DBSCAN.lean) | `DBSCAN` predicates (`IsCorePoint`, `DirectlyDensityReachable`, `DensityReachable`, `DensityConnected`), `IsDBSCANOutput`, `lem_dbscan_exists`, `IsSpectralEmbedding`, `IsDBSPECOutput` |
| [`KernelOperator.lean`](Papers/arxiv_2608_11321/KernelOperator.lean) | Compactness and self-adjointness of `𝕂`, Hilbert eigenbasis, `lem_continuity` (`lem: Continuity`), iterated squared kernels |
| [`TopEigenfunction.lean`](Papers/arxiv_2608_11321/TopEigenfunction.lean) | Leading eigenvalue `κ_*` simplicity (`topEigenvalue_simple`) and strict positivity of `φ_*` (`lem_strictPos`) |
| [`BlockOperator.lean`](Papers/arxiv_2608_11321/BlockOperator.lean) | Symmetrized block matrix, `Q`-orthonormal right eigenvectors of `P̃`, tensor Hilbert eigenbasis of `𝔸̃`, compact-ray separation under `HasNonProportionalRows` |
| [`SpectralMeasure.lean`](Papers/arxiv_2608_11321/SpectralMeasure.lean) | Limiting spectral counting measures `ν` and `ν̃`, `exists_spectral_gap`, two-cluster eigenvalue specialization |
| [`MatrixConcentration.lean`](Papers/arxiv_2608_11321/MatrixConcentration.lean) | Conditional and unconditional Matrix Bernstein bounds (`lem_matrixBernstein`, `lem_matrixBernstein_twoCluster`) |
| [`BlockEigenData.lean`](Papers/arxiv_2608_11321/BlockEigenData.lean) | General `Q`-orthonormal block eigenvector bundles (`BlockEigenData`) and `L²` Hilbert–Schmidt truncation identity |
| [`FrobeniusNorm.lean`](Papers/arxiv_2608_11321/FrobeniusNorm.lean) | Frobenius norm, orthogonal invariance, compactness of `O(m)`, subspace-span Procrustes alignment |
| [`SymmOrthogonalize.lean`](Papers/arxiv_2608_11321/SymmOrthogonalize.lean) | Symmetric Gram orthogonalization `Q = U (Uᵀ U)^{-1/2}`, stability bounds, and exact finite-rank `IsOrderedEigenframe` matching |
| [`GramApprox.lean`](Papers/arxiv_2608_11321/GramApprox.lean) | Sample kernel approximation `K_n` vs `U_n D_S U_nᵀ`, Gram matrix WLLN, and simultaneous spectral approximation event |
| [`SpectralEmbedding.lean`](Papers/arxiv_2608_11321/SpectralEmbedding.lean) | Scaled eigenvalue sets, `eigCountIn`, `hatPsiMat`, `procrustesDist`, `sampleEigenMat`, and `sampleEmbedding` |
| [`SpectralConvergence.lean`](Papers/arxiv_2608_11321/SpectralConvergence.lean) | `prop_eigenvaluesMatch`, `prop_eigenvaluesMatch2`, `prop_eigenvectorsMatch`, and `prop_eigenvectorsMatch2` (`eq:Procruste`, `eq:Procruste2`) |
| [`ClusteringLemmas.lean`](Papers/arxiv_2608_11321/ClusteringLemmas.lean) | Compact open covers, connectedness chains, `lem_continuity`, `lem_discontinuity`, and repaired `lem_discontinuity2_repaired` |
| [`ClusteringGoodIndices.lean`](Papers/arxiv_2608_11321/ClusteringGoodIndices.lean) | Orthogonal row mapping, good-index set `I_good`, empirical region bounds, and `lem_allgood` |
| [`ClusteringBridge.lean`](Papers/arxiv_2608_11321/ClusteringBridge.lean) | Deterministic DBSCAN core-point, density-connectedness, cluster-separation, and recovery lemmas |
| [`ClusteringConsistency.lean`](Papers/arxiv_2608_11321/ClusteringConsistency.lean) | Probabilistic `lem_goodCore`, `lem_denseConnected`, `lem_notDense`, and general `algGuarantee_admissibleRange` engine |
| [`ClusteringGuarantee.lean`](Papers/arxiv_2608_11321/ClusteringGuarantee.lean) | `thm_algGuarantee`, `rem_admissibleRange`, repaired `thm_algGuarantee2_repaired`, and `rem_admissibleRange2_repaired` |
| [`ExampleModels.lean`](Papers/arxiv_2608_11321/ExampleModels.lean) | Concrete SBM, DCSBM, and soft geometric block models (`fig01Model`, `nonvacuity_twoClusterModel`, `nonvacuity_multiClusterModel_repaired`) |
| [`Examples.lean`](Papers/arxiv_2608_11321/Examples.lean) | Section 6 estimator formulas (`eq: P_real`, `eq:GrumpySax`) and Appendix C torus Fourier integrals (`eq:plus_cond1`, `eq:plus_cond2`, `eq:AngryLeaf`) |
| [`CounterexampleSpectrum.lean`](Papers/arxiv_2608_11321/CounterexampleSpectrum.lean) | Proportional-rows countermodel `propRowsCounterModel`, exact rank-1 spectrum, `B_counter = (1/4, 1)`, proportional eigenfunctions |
| [`CounterexampleModel.lean`](Papers/arxiv_2608_11321/CounterexampleModel.lean) | Canonical population embedding `populationEmbedding`, `counterNormVec`, hitting lemma, and disproof `disproof_lem_discontinuity2` |
| [`CounterexampleMeasure.lean`](Papers/arxiv_2608_11321/CounterexampleMeasure.lean) | Second-moment normalization `α₀ = √(54/91)`, exact interval probabilities `rawIntervalMass`, empirical grid WLLN |
| [`CounterexampleProfile.lean`](Papers/arxiv_2608_11321/CounterexampleProfile.lean) | Piecewise-linear density lower bounds and superlevel diameter inequalities across all radii |
| [`CounterexampleDensity.lean`](Papers/arxiv_2608_11321/CounterexampleDensity.lean) | Measurable uniform grid/alignment event bridging `V_hat` to `counterRawCoord` |
| [`CounterexampleChaining.lean`](Papers/arxiv_2608_11321/CounterexampleChaining.lean) | Quantitative DBSCAN band-chaining lemmas forcing core-cluster collapse |
| [`Counterexample.lean`](Papers/arxiv_2608_11321/Counterexample.lean) | Standing-hypothesis non-vacuity (`nonvacuity_propRowsCounterModel_literal_hypotheses`) and full disproofs (`disproof_thm_algGuarantee2`, `thm_algGuarantee2_literal_false`) |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_11321'
lake exe axioms --module 'Papers.arxiv_2608_11321'
```

## Formalization Notes

This note records a mathematical discrepancy identified while formalizing Konstantin Avrachenkov,
Lucas S. Sibemberg, and Alexander Van Werde, *Spectral graph clustering with inhomogeneous latent
geometry* (`arXiv:2608.11321v1`, `main.tex`), together with the
formal counterexample disproofs and sharp repair proved under standard Lean axioms.

### 1. Appendix A: Proportional Rows of `P` in `ass: NontrivialApx`, `lem: discontinuity2`, and `thm: AlgGuarantee2`

- **Compiled source locations (`arXiv:2608.11321v1`)**:
  - Assumption `ass: NontrivialApx` (`main.tex:1207-1213`)
  - Theorem `thm: AlgGuarantee2` (`main.tex:1225-1240`)
  - Lemma `lem: discontinuity2` (`main.tex:1330-1350`) and proof of Theorem `thm: AlgGuarantee2` (`main.tex:1352-1354`)
- **Discrepancy**:
  Assumption `ass: NontrivialApx` requires only that the rows of the symmetric matrix $P \in [0, 1]^{k \times k}$ are pairwise distinct (`HasDistinctRows P`). However, when two distinct rows $P_s$ and $P_t$ are positive scalar multiples of each other ($P_s = c P_t$ for some $c > 0$, $c \neq 1$), every right eigenvector $\varrho_j$ of $\tilde{P} = P \operatorname{diag}(q_1, \dots, q_k)$ with nonzero eigenvalue $\tau_j \neq 0$ satisfies $(\varrho_j)_s = c (\varrho_j)_t$.
  In the proof of Lemma `lem: discontinuity2` (`main.tex:1346`), the lower bound
  $$
  \max_j \lvert (\psi_*^{(j)})_v - (\psi_*^{(j)})_w \rvert = \lvert \varphi_*(X_v) \rvert \max_j Z_j \lvert (\varrho_j)_{\sigma(v)} - (\varrho_j)_{\sigma(w)} \rvert
  $$
  evaluates $\varphi_*$ at a single point $X_v$ instead of matching $\varphi_*(X_v) (\varrho_j)_{\sigma(v)}$ against $\varphi_*(X_w) (\varrho_j)_{\sigma(w)}$. Because $X_v$ and $X_w$ vary independently over the latent space $\mathcal{X}$, pairs $(X_v, X_w)$ with $\varphi_*(X_v) / \varphi_*(X_w) \approx c^{-1}$ produce arbitrarily small cross-cluster embedding separation $\Vert V_v - V_w \Vert$, violating Lemma `lem: discontinuity2` for every $\varepsilon_0 > 0$ and merging the two communities under `DBSPEC` for every choice of parameters $(c_1, c_2)$ with $c_1, c_2 > 0$.

- **Explicit Counterexample and Standard-Axiom Disproofs**:
  Take $d = 1$, $k = 2$, $\mathcal{X} = [0, 1]$ with normalized Lebesgue measure $\mu$, symmetric rank-1 kernel $K(x, y) = (1 + x)(1 + y) / 4$, uniform cluster weights $q = (1/2, 1/2)$, and
  $$
  P = \begin{pmatrix} 1 & 2/3 \\ 2/3 & 4/9 \end{pmatrix}, \qquad B = \left(\frac{1}{4}, 1\right), \qquad \rho_n \equiv 1.
  $$
  All standing and local hypotheses of `thm: AlgGuarantee2` hold (`HasDistinctRows P`, compact connected full-support $\mathcal{X}$, continuous positive kernel $\int K(x, y)\,d\mu(y) \ge 3/8 > 0$, $\tilde{\nu}(\partial B) = 0$, $0 \notin \overline{B}$, single nonzero limiting eigenvalue $\tau_0 \kappa_* = 91/216 \in B$, and $\rho_n = \omega(\ln(n)/n)$), yet $P_0 = \frac{3}{2} P_1$. The resulting 1D population coordinate $(1 + X_v) \cdot (1 \text{ if } \sigma_v = 0 \text{ else } 2/3)$ maps $[0, 1] \times \{0\}$ onto $[1, 2]$ and $[0, 1] \times \{1\}$ onto $[2/3, 4/3]$, overlapping heavily on $[1, 4/3]$ so that `DBSPEC` cannot separate the two clusters for any $(c_1, c_2) \in (0, \infty)^2$.

  Formalized declarations (all under standard Lean axioms `[propext, Classical.choice, Quot.sound]`):
  - Model, hypotheses, and non-vacuity:
    - `Papers.arxiv_2608_11321.propRowsCounterModel` (`CounterexampleSpectrum.lean`)
    - `Papers.arxiv_2608_11321.propRowsCounterModel_hasDistinctRows` (`CounterexampleSpectrum.lean`)
    - `Papers.arxiv_2608_11321.propRowsCounterModel_not_hasNonProportionalRows` (`CounterexampleSpectrum.lean`)
    - `Papers.arxiv_2608_11321.nonvacuity_propRowsCounterModel_literal_hypotheses` (`Counterexample.lean`)
  - Disproof of literal Lemma `lem: discontinuity2` for all $\varepsilon_0 > 0$:
    - `Papers.arxiv_2608_11321.disproof_lem_discontinuity2` (`CounterexampleModel.lean`)
    - `Papers.arxiv_2608_11321.disproof_lem_discontinuity2_canonical` (`CounterexampleModel.lean`)
  - Disproof of literal Theorem `thm: AlgGuarantee2` for all $c_1, c_2 > 0$:
    - `Papers.arxiv_2608_11321.disproof_thm_algGuarantee2` (`Counterexample.lean`)
    - `Papers.arxiv_2608_11321.disproof_thm_algGuarantee2_canonical` (`Counterexample.lean`)
    - `Papers.arxiv_2608_11321.thm_algGuarantee2_literal_false` (`Counterexample.lean`)

- **Sharp Repair and Repaired Proofs**:
  Replace `HasDistinctRows M.P` in `ass: NontrivialApx` with `HasNonProportionalRows M.P`: for all $s \neq t$ and all $c > 0$, $P_s \neq c P_t$ (`Defs.lean`). When $P$ has equal cluster proportions and $a + b > 0, a - b \neq 0$ (`TwoClusterModel`), `HasNonProportionalRows` holds automatically (`TwoClusterModel.hasNonProportionalRows`). Under this hypothesis, compact-ray separation over the positive range $[c, \kappa_*^{-1}]$ of $\varphi_*$ gives uniform cross-cluster separation (`MultiClusterModel.exists_nonzero_blockEigenvalue_ray_sep` and `MultiClusterModel.exists_compact_ray_sep` in `BlockOperator.lean`), rescuing Lemma `lem: discontinuity2` and Theorem `thm: AlgGuarantee2`:
  - `Papers.arxiv_2608_11321.MultiClusterModel.lem_discontinuity2_repaired` (`ClusteringLemmas.lean`)
  - `Papers.arxiv_2608_11321.rem_admissibleRange2_repaired` (`ClusteringGuarantee.lean`)
  - `Papers.arxiv_2608_11321.thm_algGuarantee2_repaired` (`ClusteringGuarantee.lean`)
  - Non-vacuity witness: `Papers.arxiv_2608_11321.nonvacuity_multiClusterModel_repaired` (`ExampleModels.lean`)
