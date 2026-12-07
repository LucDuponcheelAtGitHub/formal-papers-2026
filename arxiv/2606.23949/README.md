# Variational Inference and Density Estimation with Non-Negative Hierarchical Tucker Format

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, identities, structural properties, and algorithmic guarantees in Xun Tang, Haoxuan Chen, and Lexing Ying, *Variational inference and density estimation with non-negative tensor of hierarchical tucker format* (`arXiv:2606.23949v1`, `main.tex`). All declarations are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and all declarations placed inside `namespace Papers.arxiv_2606_23949`.

## Formalization Notes

The notes below record two mathematical statement discrepancies identified while formalizing Xun Tang, Haoxuan Chen, and Lexing Ying, *Variational inference and density estimation with non-negative tensor of hierarchical tucker format* (`arXiv:2606.23949v1`, `main.tex`). Both have explicit Lean 4 counterexamples on genuine carriers under all standing assumptions of the paper, together with amended theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Global strong convexity of the single-component log-barrier objective

- **Compiled source location (`arXiv:2606.23949v1`)**: `main.tex`, Section 1.2 (line 123: *"When restricted to optimizing each tensor component, one can see that \Cref{eqn: NHT fitting variational form} is a strongly convex loss function in $G_q$."*) and Section 2.2 (line 245: *"One can see that $\ell_0$ is a convex quadratic in $G_q$ and the barrier $\phi_q$ is strictly convex, and so $\ell$ is strongly convex as a function of $G_q$."*).
- **Note**:
  For $\mu_q > 0$, the component objective
  $$\ell(G_q) = \lVert P_G - \tilde{P} \rVert_F^2 + \mu_q \phi_q(G_q)$$
  has Hessian $\nabla^2_{G_q} \ell = 2 (M_a \otimes M_b \otimes M_f) + \mu_q\,\mathrm{diag}(1 \oslash (G_q \odot G_q))$. On the unbounded positive orthant $\{G_q > 0\}$, the barrier term contributes $\mu_q / G_q(\alpha, \beta, \gamma)^2 \to 0$ as entries of $G_q$ tend to $+\infty$. Consequently, strict convexity of $\phi_q$ does not imply global $m$-strong convexity of $\ell$ on $\{G_q > 0\}$ unless the data quadratic $M_a \otimes M_b \otimes M_f$ is strictly positive definite (equivalently, every incident self-message Gram matrix $M_e$ is positive definite). Even when every tensor core is strictly positive and every bond rank is $\ge 2$, a component self-message $M_e$ can have rank $1$ and hence a nontrivial kernel $V \ne 0$, causing $\ell$ to fail $m$-strong convexity on $\{G_q > 0\}$ for every $m > 0$.
- **Lean counterexample (`Papers/arxiv_2606_23949/StageTwoFitting.lean`)**:
  - `rankOneLeafPosHT`: a depth-$1$ complete binary HT tensor (`CompleteBinaryHT 1 2 (fun _ ↦ 2) ℝ`) whose left leaf core is identically $1$ and whose remaining cores come from `posBinaryHTWitness 1`.
  - `rankOneLeafPosHT_core_and_eval_pos`: proves every core entry and every tensor entry of `rankOneLeafPosHT` is strictly positive.
  - `not_strongConvexOn_nhtComponentLoss_unbounded`: proves that at `binaryRoot 1` with `F = posBinaryHTWitness 1` and $\mu = 1 > 0$, the left self-message matrix is singular ($M_a = \begin{pmatrix} 2 & 2 \\ 2 & 2 \end{pmatrix}$), so `nhtComponentLoss` is **not** $m$-strongly convex on $\{X \mid \forall \mathrm{idx},\, 0 < X(\mathrm{idx})\}$ for any $m > 0$.
- **Amended theorems (`Papers/arxiv_2606_23949/StageTwoFitting.lean`)**:
  - `strictConvexOn_nhtComponentLoss`: unconditional strict convexity of `nhtComponentLoss` on $\{X > 0\}$ for any $\mu_q > 0$.
  - `subsingleton_critical_nhtComponentLoss`: unconditional uniqueness of positive critical points for $\mu_q > 0$.
  - `strongConvexOn_nhtComponentLoss_box`: unconditional $(\mu_q / C^2)$-strong convexity on every bounded positive box $\{X \mid \forall \mathrm{idx},\, 0 < X(\mathrm{idx}) \le C\}$ ($C > 0$, $\mu_q > 0$).
  - `strongConvexOn_nhtComponentLoss_of_posDef`: global strong convexity on $\{X > 0\}$ (for $\mu_q \ge 0$) when every incident self-message matrix $M_e$ is positive definite (`PosDef`).

### 2. Root-side SVD gauge transpose convention in Stage-One interpolation

- **Compiled source location (`arXiv:2606.23949v1`)**: `main.tex`, Section 2.1 (line 186: *"Its singular value decomposition $Z_{(q,v)} = U \Sigma W^{\top}$ fixes a gauge on the edge... When $v$ is the parent of $q$, we set $A_{q \to v} = U$ and $A_{v \to q} = \Sigma W^{\top}$, and vice versa."*), Algorithm 1 (line 210), and Appendix A (line 540: *"when $v$ is the parent of $q$, $A_{q \to v} = U$ and $A_{v \to q} = \Sigma W^{\top}$, and when $q$ is the parent of $v$, $A_{q \to v} = U \Sigma$ and $A_{v \to q} = W^{\top}$."*).
- **Note**:
  In the local Stage-1 linear system `(A_a \otimes A_b \otimes A_f) F_q = B_q` (`\label{eqn: stage one solve}`, line 194) and `A_q F_q = B_q` (`\label{eqn: ttns solve}`, line 554), each incoming edge matrix $A_{u \to w}$ contracts its second (column) axis against the bond index $\alpha_{(u, w)}$ of $F_w$ while indexing its first (row) axis by the $u$-side pivot $s$. Substituting $F_q$ into the global contraction matches $Z_{(q, v)}(s, t) = P(w_s^{(q \to v)}, w_t^{(v \to q)})$ only when $Z_{(q, v)} = A_{q \to v} A_{v \to q}^\top$. Because $Z_{(q, v)} = U \Sigma W^\top = U (W \Sigma)^\top = (U \Sigma) W^\top$, the root-side factor must be **transposed** to $(\text{pivot} \times \text{bond})$ orientation: when $v$ is the parent of $q$, $A_{q \to v} = U$ and $A_{v \to q} = W \Sigma$ (i.e. `svdRootFactor D = D.V * D.sigmaMatrixᵀ`), and when $q$ is the parent of $v$, $A_{q \to v} = U \Sigma$ and $A_{v \to q} = W$. Leaving $A_{v \to q} = \Sigma W^\top$ un-transposed contracts the wrong axis whenever $W \ne W^\top$ and can produce a sign-flipped or wrong tensor even on exact low-rank targets with orthogonal singular vectors.
- **Lean counterexample (`Papers/arxiv_2606_23949/StageOneWitnesses.lean`)**:
  - `skewTargetTwo`: the exact rank-$2$ skew-symmetric $2 \times 2$ matrix $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ on depth $L = 1$, $n = 2$, rank $r = 2$.
  - `literalStageOneBinaryHT`: Stage-1 assembly using the literal un-transposed `literalRootFactor D = D.sigmaMatrix * D.Vᵀ` with identity pivots (`idBinaryPivots`) and valid full SVDs (`skewSVD`, where $U_0 = I, V_0 = J$ and $U_1 = J, V_1 = I$ with $J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$).
  - `evalTensor_literalStageOneBinaryHT_skew_eq_neg`: proves `(literalStageOneBinaryHT ...).evalTensor = -skewTargetTwo` and `≠ skewTargetTwo`.
- **Amended definitions and recovery theorems (`Papers/arxiv_2606_23949/StageOneUnfolding.lean`, `StageOneInterpolation.lean`, `StageOneWitnesses.lean`)**:
  - `svdLeafFactor` and `svdRootFactor` (`svdRootFactor D = D.V * D.sigmaMatrixᵀ`) satisfy `svdLeafFactor_mul_transpose_svdRootFactor : svdLeafFactor D * (svdRootFactor D)ᵀ = D.eval`.
  - `evalTensor_stageOneBinaryHTOfSVD_skew_eq`: proves that `stageOneBinaryHTOfSVD` recovers `skewTargetTwo` identically under the exact same pivots and SVDs.
  - `eval_stageOneTTNOfEdgeFactors_eq`, `eval_stageOneTTN_eq`, `evalTensor_stageOneBinaryHTOfSVD_eq`, and `evalTensor_stageOneBinaryHT_eq`: prove exact tensor recovery for any general TTN or `CompleteBinaryHT` target whenever every edge pivot skeleton `pivotSkeleton` is nonsingular.

## Source & Attribution

- **Title**: *Variational inference and density estimation with non-negative tensor of hierarchical tucker format*
- **Author(s)**: Xun Tang, Haoxuan Chen, Lexing Ying
- **Copyright**: Copyright © 2026 Xun Tang, Haoxuan Chen, Lexing Ying (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23949 (`arXiv:2606.23949v1`, version `arXiv:2606.23949v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Covers the mathematical constructions, identities, convexity and optimization theorems, probability models, and witnesses across Sections 1–3 and Appendix A of `arXiv:2606.23949v1`:
  - Tensor-train contraction, partition chains, NMF/NTT positivity, and parameter storage bounds (`§1.1`, `§2.1`, `§3.3`).
  - Continuous and discrete 2D Ginzburg–Landau potentials, open and periodic torus lattice graphs, multivariate Cauchy, 2D Ising, 2D transverse-field Ising Pauli algebra and Born `PMF`, and empirical negative log-likelihood / Gibbs optimality (`§2`, `§3.1`, `§3.2`).
  - Complete binary hierarchical Tucker (`CompleteBinaryHT`) structure, dyadic variable partitions, forward and edge-unfolding factorizations, and concrete `d = 4` / `d = 8` rank-2 witnesses (`§2`, `§2.1`, Fig. 1).
  - Stage-1 CUR/SVD edge-gauge interpolation, uniqueness, exact recovery, seven-vertex TTN witness, negative-entry interpolation witness, and root-side SVD transpose counterexample (`§2.1`, Alg. 1, Appendix A, Fig. 2).
  - Stage-2 balanced unit-norm scaling, log-barrier variational objective, message-passing inner products, gradients, Hessians, damped Newton backtracking, sharp convexity dichotomy and unbounded-orthant counterexample, matrix-free Hessian matricization, adaptive barrier updates, diagonal preconditioning, floored Lee–Seung benchmark, and `PMF`/NLL bridge (`§1.2`, `§2.2`, Alg. 2, `§2.3`, `§3`, Alg. 3 in `§3`, `§3.2`, Appendix A).
  - Orthogonal gauge invariance, exact leave-one-out `M`-norm theorem, local warm objective and scalar rescaling, Cholesky-weighted Procrustes `Q` step and `M_f = I` SVD optimality, rotated-frame `G` step, safeguarded alternating sweeps, and signed-to-positive gauge separation witness (`§2.4`, Alg. 3, `§3`, Appendix A).
- **Non-theorem empirical content**: Empirical convergence plots (`Figure/*.pdf`), random Monte Carlo / DMRG sampling trajectories, and hardware runtime measurements reported in Section 3 are computational experiments rather than mathematical theorems; the formalization captures the exact mathematical target distributions, algorithmic updates, invariants, and parameter counts underlying those experiments.
- **Verified source discrepancies**: Two mathematical statements in `arXiv:2606.23949v1` require corrected hypotheses or factor conventions; both are documented with explicit Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

- Root export: [`Papers/arxiv_2606_23949.lean`](Papers/arxiv_2606_23949/)
- [`NonnegTensorTrain.lean`](Papers/arxiv_2606_23949/NonnegTensorTrain.lean) — §1.1 tensor-train contraction, `Z` chain, NMF/NTT positivity, storage bounds, §3.3 ablation parameter counts.
- [`ProbabilityModels.lean`](Papers/arxiv_2606_23949/ProbabilityModels.lean) — §2–§3 continuous/discrete 2D Ginzburg–Landau, Cauchy, Ising, 2D TFIM Born `PMF`, NLL & Gibbs inequality.
- [`BinaryTreeStructure.lean`](Papers/arxiv_2606_23949/BinaryTreeStructure.lean) — §2 complete binary tree graph, degrees, dyadic blocks, and split-side bridge (Fig. 1).
- [`BinaryTreeHT.lean`](Papers/arxiv_2606_23949/BinaryTreeHT.lean) — §2.1 `CompleteBinaryHT` ansatz, edge-unfolding and middle/root/leaf factorizations, storage consistency.
- [`BinaryTreeHTWitnesses.lean`](Papers/arxiv_2606_23949/BinaryTreeHTWitnesses.lean) — Concrete strictly positive rank-2 `d = 4` (`L = 2`) and `d = 8` (`L = 3`) HT witnesses and rank-1 impossibility.
- [`StageOneUnfolding.lean`](Papers/arxiv_2606_23949/StageOneUnfolding.lean) — §2.1 edge-cut unfolding rank bounds, Appendix A seven-vertex TTN witness (Fig. 2), rooted orientation, pivot skeletons, SVD gauges.
- [`StageOneInterpolation.lean`](Papers/arxiv_2606_23949/StageOneInterpolation.lean) — §2.1 & Appendix A Stage-1 pivot linear systems, uniqueness, and exact recovery.
- [`StageOneWitnesses.lean`](Papers/arxiv_2606_23949/StageOneWitnesses.lean) — Signed negative-entry Stage-1 witness (`posTargetThree`) and SVD transpose counterexample (`skewTargetTwo`).
- [`StageTwoFitting.lean`](Papers/arxiv_2606_23949/StageTwoFitting.lean) — §1.2, §2.2–§2.3, §3, Appendix A Stage-2 barrier fitting, messages, Newton backtracking, sharp convexity dichotomy, matrix-free acceleration, adaptive barrier, Lee–Seung benchmark, and NLL bridge.
- [`WarmInitialization.lean`](Papers/arxiv_2606_23949/WarmInitialization.lean) — §2.4 & Appendix A orthogonal edge gauges, leave-one-out `M`-norm theorem, Cholesky-weighted Procrustes `Q` step, rotated `G` step, safeguarded sweeps, and hard-thresholding separation witness.
- `## Formalization Notes` — Verified mathematical discrepancies, counterexamples, and amended statements.
