# Cyclic Limiting Behavior of the Restarted Arnoldi Algorithm ($s = 2$)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the cyclic limiting behavior of the restarted Arnoldi algorithm for
real symmetric matrices with restart length $s=2$* (`arXiv:2610.16492`, `arnoldi_s2_new.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the cyclic limiting behavior of the restarted Arnoldi algorithm for real symmetric matrices with restart length $s=2$*
- **Author(s)**: Vance Faber, Jarek Liesen, Jörg Liesen, Petr Tichý
- **Copyright**: Copyright © 2026 Vance Faber, Jarek Liesen, Jörg Liesen, Petr Tichý (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.16492 (`arXiv:2610.16492v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Main Results

Let $A = A^T \in \mathbb{R}^{I \times I}$ be a real symmetric matrix indexed by a finite type $I$, and let $v_0 \in \mathbb{R}^I$ be a unit vector ($\|v_0\|_2 = 1$) with Krylov grade $d(A, v_0) \ge 3$. For restart length $s = 2$, the restarted Arnoldi algorithm defines $v_{k+1} = T_A(v_k) = P_2(A; v_k) v_k / \|P_2(A; v_k) v_k\|_2$, where $P_2(z; v_k)$ is the monic degree-$2$ Arnoldi projection polynomial orthogonal to $\mathcal{K}_2(A, v_k)$.

The formalization proves the main theorem (Theorem 1.1, `Papers.arxiv_2610_16492.restartedArnoldi_two_converges`):

- Both the even-index subsequence $\{v_{2k}\}_{k \ge 0}$ and the odd-index subsequence $\{v_{2k+1}\}_{k \ge 0}$ converge in $\mathbb{R}^I$, resolving the $\mathrm{ACI}(2)$ conjecture for real symmetric matrices (and the $s = 2$ Forsythe conjecture for symmetric positive definite matrices) under standard Lean axioms.

## Module Structure

| Source section | Lean module | Summary of formalized results |
|:--- |:--- |:--- |
| Section 1 (Theorem 1.1) | `Papers/arxiv_2610_16492/RayleighConvergence.lean`, `Papers/arxiv_2610_16492.lean` | Main cyclic convergence theorem `restartedArnoldi_two_converges` combining the stationary case (`H_{k+1} = H_k`), the grade-$3$ case (`|S| = 3`), and the grade-$4$ case (`|S| = 4`). |
| Section 2 | `Papers/arxiv_2610_16492/PolynomialConvergence.lean` | Degree-$3$ polynomial norm `polyNorm3`, spectral upper bound, shift identities, uniform linear lower bound, residual polynomial orthogonality and energy identities, polynomial convergence $p_{2k} \to p_*$ and $p_{2k+1} \to q_*$ (Lemma 2.1), and cluster-point limit equation `(Q_*(A) - H I) v_* = 0`. |
| Section 3 | `Papers/arxiv_2610_16492/ActiveEigenvalues.lean` | Strict residual growth $H_k < H_{k+1} < H$, active eigenvalue stabilization at $S_{\mathrm{tail}}$, orthonormal eigenvector expansions, and limit active support $S = \{\mu \in S_{\mathrm{tail}} : Q_*(\mu) = H\}$ with $3 \le |S| \le 4$ (Lemma 3.1). |
| Section 4 | `Papers/arxiv_2610_16492/SequenceAnalysis.lean`, `Papers/arxiv_2610_16492/ActiveEigenvalues.lean` | Uniqueness of the $3 \times 3$ squared-coefficient system (`unique_eval_three_system`), finiteness of grade-$3$ even cluster points (`finite_even_clusterPts_krylovBreakdownIdx_eq_three`), and convergence when $|S| = 3$ (`tendsto_restartedArnoldiSeq_of_limitActive_card_eq_three`). |
| Section 5 | `Papers/arxiv_2610_16492/SequenceAnalysis.lean`, `Papers/arxiv_2610_16492/ExteriorDecay.lean`, `Papers/arxiv_2610_16492/LanczosCubic.lean`, `Papers/arxiv_2610_16492/RayleighConvergence.lean` | Four-factor nodal interpolation $p_* q_* = \Pi + H$, Lagrange weights and quadratic logarithm remainder bound (`abs_log_one_add_sub_le_sq`), exponential decay of exterior weights (Lemma 5.1), Lanczos cubic auxiliary bound (Lemma 5.2), Gram determinant identity and two-step Rayleigh quotient recurrence (Lemma 5.3), dichotomy and finite-total-variation convergence of $\{\rho_{2k}\}$ (Lemma 5.4), and $4 \times 4$ linear system uniqueness (`unique_eval_four_system`) yielding convergence when $|S| = 4$. |
| Section 6 | — | Historical background and commentary on related developments (no formal mathematical claims). |

### Supporting Library Modules

- `PaperLib.Topology.MetricSpace.ClusterLimit`: sequential cluster-point sets (`MapClusterPt`) in metric spaces, vanishing step-distance connectedness (`isConnected_setOf_mapClusterPt_of_tendsto_dist_zero`), and singleton convergence from finiteness (`exists_tendsto_atTop_of_setOf_mapClusterPt_finite`).
- `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Spectral`: Krylov breakdown index (grade), Krylov Gram matrix characterizations, polynomial inner product, and Hermitian/real-symmetric orthogonal spectral resolution.
- `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RestartedArnoldi`: monic Arnoldi projection polynomial $P_s(X; v)$, normalized Arnoldi map $T_A(v)$, continuity and grade preservation, and the Faber--Liesen--Tichý structural properties (F1)--(F3).
