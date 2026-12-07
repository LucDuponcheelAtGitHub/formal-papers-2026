# An Epidemic Threshold Set for Networks (`arXiv:2607.14048v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Hoang Phi Dung, Nguyen Hong Phuc, *An Epidemic Threshold Set for Networks*, `arXiv:2607.14048v1` (`Dung-Phuc-Eidt2026.tex`).

None.

## Source & Attribution

- **Title**: *An Epidemic Threshold Set for Networks*
- **Author(s)**: Hoang Phi Dung, Nguyen Hong Phuc
- **Copyright**: Copyright © 2026 Hoang Phi Dung, Nguyen Hong Phuc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14048 (`arXiv:2607.14048v1`); arXiv cs.SI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization proves all mathematical definitions, propositions, theorems, corollaries, and dynamical properties in Hoang Phi Dung and Nguyen Hong Phuc, *An Epidemic Threshold Set for Networks* (`arXiv:2607.14048v1`), strictly inside `namespace Papers.arxiv_2607_14048` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Core Definitions & Evaluation APIs (`Defs.lean`)**:
  - Uninfected-neighborhood probabilities `uninfectedNeighborProb` and `uninfectedAdjMatrixProb`, discrete-time SIS update `sisStep` and trajectory `sisTrajectory`, Figure 1 `NodeState` and `nodalTransitionProb`, Wang et al. (2003) update `wangSisStep`, effective spreading rate `effectiveSpreadingRate`, global threshold `globalEpidemicThreshold`, `DiesOutExponentially`, `PersistsOverTime`, `IsEpidemicThreshold`, `localEpidemicThreshold`, `IsCommunityPartition`, `epidemicThresholdTuple`, `sortedEpidemicThresholdSet`, `communityRank`, `communityCard`, `communityInternalEdges`, `communityThresholdGap`, and `aggregateInfectionQuantity`.
- **Discrete-Time SIS Model, Figure 1 & Remark 1 (`SISModel.lean`)**:
  - Equivalence $\zeta_i(p) = \prod_{j \in N(i)} (1 - \beta p_j) = \prod_{j \in V} (1 - \beta A_{ij} p_j)$, $[0, 1]^V$ invariance, monotonicity, subhomogeneity, continuity, Weierstrass linear upper bound $1 - \zeta_i(p) \le \beta (A p)_i$, and quadratic Bonferroni upper bound on $\zeta_i(p)$.
  - Figure 1 nodal transition kernel, exact algebraic difference $\frac{1}{2}\delta p_i(t)(1 - \zeta_i(t+1))$ against Wang et al. (2003) (Remark 1(i)), and quantitative non-additivity/non-linearity on connected graphs with $|V| \ge 2$ (Remark 1(ii)).
- **Global Epidemic Threshold, Extinction & Persistence (`SISThreshold.lean`)**:
  - Positivity and bounds $0 < \tau = 1 / \lambda_1(A) \le 1$ on connected graphs with $|V| \ge 2$ (`[Nontrivial V]`, noting that on $|V| = 1$ connected graphs have $\lambda_1(A) = 0$).
  - Sub-threshold exponential extinction (`\label{eigen}`, $\beta / \delta < \tau \implies p_i(t) \le C r^t \to 0$), super-threshold Perron–Frobenius + Bonferroni lower-barrier subsolution and persistence (`\label{threshold}` (ii)), and `IsEpidemicThreshold G (globalEpidemicThreshold G)`.
- **Positive Endemic Equilibrium & Global Convergence (`SISEquilibrium.lean`)**:
  - Remark 2 graph-distance positivity propagation (`sisTrajectory_pos_at_dist`, `sisTrajectory_pos_of_dist_le`, `sisTrajectory_pos_of_connected`), strict subhomogeneity on $(0, 1]^V$ for $0 < \beta \le 1$ and $0 \le \delta < 1$, uniqueness of nonzero fixed points in $[0, 1]^V$, existence of `sisEndemicEquilibrium` $p^* \in (0, 1]^V$ for $\beta / \delta > \tau$ ($0 < \delta \le 1$), and global convergence $p(t) \to p^*$ from any nonzero seed $p_0 \in [0, 1]^V$ when $0 < \delta < 1$ (at $\delta = 1$ on bipartite graphs, seeded single-part initial states oscillate with period $2$ while $p^*$ remains the descending limit from $1$).
- **Community Threshold Set, Block Similarity & Corollaries 1–2 (`CommunityThreshold.lean`)**:
  - Local thresholds $\tau_g = 1 / \lambda_1(A_g) \in (0, 1]$, ascending sorted threshold set $\mathcal{T}_A = (\tau_{(1)}, \dots, \tau_{(K)})$, and 1-based ordinal rank consistency (`communityRank`).
  - Orthogonal permutation matrix $P$, block decomposition $P^T A P = \begin{pmatrix} A_g & R \\ R^T & A_{\bar g} \end{pmatrix}$, invariance of characteristic polynomial, spectrum, ordered eigenvalues, and spectral radius, Rayleigh-quotient variational formula, zero-padded eigenvector $\tilde{u}_g = [u_g, 0]^T$, **Theorem 1** (`\label{1vsall}`: $\tau \le \tau_g$ and $\tau \le \tau_{(1)} \le \cdots \le \tau_{(K)}$), **Corollary 1**, and **Corollary 2** derived directly from `G.Connected` and `IsCommunityPartition G C`.
- **Community Metrics, Regimes & Remark 2 (`CommunityDynamics.lean`)**:
  - Community cardinality $|C_g| \ge 2$, internal edge count $|E_g|$, nonnegative threshold gap $\tau_g - \tau \ge 0$, and `ℓ¹` norm identity $Q_g(p) = \|p|_{C_g}\|_1$.
  - **Case 1** ($\beta / \delta = 0.95\,\tau$): automatic derivation of $0 < \beta < \delta \le 1$ and exponential extinction $Q_g(t) \to 0$.
  - **Case 2** ($\beta / \delta = (\tau_{\min} + \tau_{\max}) / 2$): strict sandwiching $\tau \le \tau_{\min} < \beta / \delta < \tau_{\max}$, automatic derivation of $0 < \beta < \delta \le 1$, and positive endemic convergence $Q_g(t) \to Q_g(p^*) > 0$ for $0 < \delta < 1$.
  - **Remark 2**: inter-community boundary-edge existence on connected graphs and finite-time simultaneous positivity $Q_g(t) > 0$ across all communities.
- **Concrete Non-Vacuity Witness (`Witness.lean`)**:
  - Explicit 5-vertex two-community network ($K_3$ on $\{0, 1, 2\}$ bridged to $K_2$ on $\{3, 4\}$ via $\{2, 3\}$) verifying joint hypothesis satisfiability, exact local thresholds $\tau_0 = 1/2$ and $\tau_1 = 1$, ranks $1$ and $2$, strict threshold separation $\tau < \tau_0 < \tau_1$, explicit Case 1 and Case 2 realizations, and Remark 2 bridge crossing ($Q_1(0) = 0$, $Q_1(1) > 0$, simultaneous all-community positivity).
  - Section 4.1, Table 1, and Figures 2–3 report Monte Carlo numerical experiments on synthetic (`Network1`) and empirical (`Haslemere`) graphs rather than mathematical theorems.

## Module Map

- [`Papers/arxiv_2607_14048.lean`](Papers/arxiv_2607_14048/): Root module re-exporting all submodules.
- [`Papers/arxiv_2607_14048/Defs.lean`](Papers/arxiv_2607_14048/Defs.lean): Core paper definitions and `@[simp]`/`_def` evaluation APIs.
- [`Papers/arxiv_2607_14048/SISModel.lean`](Papers/arxiv_2607_14048/SISModel.lean): Discrete-time SIS model, unit-cube invariance, Figure 1 kernel, and Remark 1(i)–(ii).
- [`Papers/arxiv_2607_14048/SISThreshold.lean`](Papers/arxiv_2607_14048/SISThreshold.lean): Global epidemic threshold $\tau = 1 / \lambda_1(A)$, sub-threshold extinction, super-threshold persistence, and `IsEpidemicThreshold`.
- [`Papers/arxiv_2607_14048/SISEquilibrium.lean`](Papers/arxiv_2607_14048/SISEquilibrium.lean): Remark 2 graph-distance positivity, strict subhomogeneity, unique positive endemic equilibrium $p^*$, and global convergence.
- [`Papers/arxiv_2607_14048/CommunityThreshold.lean`](Papers/arxiv_2607_14048/CommunityThreshold.lean): Local thresholds $\tau_g$, sorted threshold set $\mathcal{T}_A$, block-matrix Rayleigh proof of Theorem 1, and Corollaries 1–2.
- [`Papers/arxiv_2607_14048/CommunityDynamics.lean`](Papers/arxiv_2607_14048/CommunityDynamics.lean): Community metrics, `ℓ¹` aggregate infection $Q_g(t)$, Cases 1–2, and Remark 2 boundary/simultaneous positivity.
- [`Papers/arxiv_2607_14048/Witness.lean`](Papers/arxiv_2607_14048/Witness.lean): Concrete 5-vertex two-community non-vacuity witness.
- `## Formalization Notes`: Record of mathematical discrepancies against `arXiv:2607.14048v1`.
