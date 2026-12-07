# Controlling Quantum State Transfer in Rooted Products (`arXiv:2609.14537v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Controlling quantum state transfer in rooted products* by Addison Ballif,
Christino Tamon, and Gabriel Tucker (`arXiv:2609.14537v1`).

**Important scope notice**: Every sound theorem, lemma, corollary, and claim from Sections 2–5 of
the preprint (including the main PGST transference principle, Theorem 3, and all Section 4 results)
is formally proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with repairable local discrepancies in Lemmas 2, 3, and 6 accompanied by both
counterexamples and sharp repairs. In Section 5, **Claim 2** (`claim:matrix-inverse`) and the final
high-fidelity state transfer theorem (**Theorem 6**) are **mathematically false** as stated under
all standing and local hypotheses; both are formally **disproved** under standard Lean axioms
(together with a joint non-vacuity witness for all hypotheses), and the broken proof of Theorem 6
is not formalized. See [Formalization Notes](#formalization-notes) for exact details.

## Source & Attribution

- **Title**: *Controlling quantum state transfer in rooted products*
- **Author(s)**: Addison Ballif, Christino Tamon, Gabriel Tucker
- **Copyright**: Copyright © 2026 Addison Ballif, Christino Tamon, Gabriel Tucker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14537 (`arXiv:2609.14537v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2609_14537.lean` | Top-level export importing all seven paper modules |
| `Papers/arxiv_2609_14537/Defs.lean` | Hermitian spectral projections, continuous-time quantum walk `exp(-i t A)`, strong cospectrality, PGST/PST, rooted product matrix, walk-matrix controllability, `lambdaMin`/`lambdaMax`, pendant extension, and bridges to `SimpleGraph` carriers |
| `Papers/arxiv_2609_14537/KroneckerPGST.lean` | Continuous-time inhomogeneous Kronecker approximation (Theorem 1), PGST characterization (Theorem 2), scaling invariance, and `SimpleGraph` PGST/PST/strong-cospectrality equivalences |
| `Papers/arxiv_2609_14537/ControllableSpectrum.lean` | Godsil's Lemma 7.2, resolvent identity (eq. (22)), Godsil–McKay factorization (Lemma 1, eqs. (10)–(11)), Lemma 2 counterexample & `λ ≠ 0` repair, Lemma 3 counterexample & controllable tensor/quarrel repair |
| `Papers/arxiv_2609_14537/Transference.lean` | Field-trace proof of Theorem 3 (`thm:closure`), Lemma 4 (`lem:p2_controllable`), path-`1`-sum controllability (Lemma 5), Theorem 4, and Corollary 1 (`cor:upst_controllable`) with an oriented `C_3` universal-PST witness |
| `Papers/arxiv_2609_14537/ConditionNumber.lean` | Spectral norm identity, Claim 1 (`claim:bounded-norm`), Claim 2 valid upper bound, strict Cauchy interlacing, and sharp repair of Lemma 6 (`lambdaMin_rootedProduct_ge_min`) |
| `Papers/arxiv_2609_14537/TrexTransfer.lean` | Spectral Duhamel inequality and quantitative/asymptotic high-fidelity pendant state transfer (Theorem 5 / `thm:trex`, Kay and Tamon Theorem 4.1) with a non-vacuity witness on `SimpleGraph.pathGraph 2` |
| `Papers/arxiv_2609_14537/Refutations.lean` | Joint non-vacuity witness (`section5_hypotheses_inhabited`) and formal disproofs of literal Lemma 6, Claim 2, and Theorem 6 |

## Paper-to-Lean Correspondence

| Paper Item | Location (`main.tex`) | Lean Declaration (`Papers.arxiv_2609_14537.*`) | Status |
|---|---|---|---|
| Theorem 1 (`thm:kronecker`) | L400–415 | `kronecker_approximation_continuous`, `kronecker_approximation_continuous_real` | Proved |
| Theorem 2 (`thm:pgst`) | L419–431 | `hasPGST_iff_stronglyCospectral_and_kronecker` | Proved |
| Theorem 3 (`thm:closure`) | L443–449 | `pgst_rootedProduct_transference`, `pgst_rootedProduct_transference_simpleGraph`, `hasPGST_rootedProduct_of_transcendental` | Proved |
| Lemma 1 (`lemma:gm-decomposition`) | L479–493 | `charpoly_rootedProductMatrix_eq_prod`, `charpoly_rootedProductMatrix_eq_det_godsilMcKay`, `charpoly_rankOnePerturb` | Proved |
| Lemma 2 (`lemma:irreducible`) | L497–516 | `counterexample_lemma2_zero_eigenvalue`; `irreducible_phiLambda_of_ne_zero` | Counterexample + sharp repair (`λ ≠ 0`) |
| Lemma 3 (`lemma:chiral`) | L530–561 | `counterexample_lemma3_noncontrollable`; `spectralProj_rootedProductMatrix_eq_sum`, `spectralProj_rootedProductMatrix_of_controllable`, `hasQuarrel_rootedProduct_of_controllable` | Counterexample + sharp repair (controllable `(Y, r)`) |
| Lemma 4 (`lem:p2_controllable`) | L649–656 | `pgst_rootedProduct_pathTwo` | Proved |
| Lemma 5 (unlabelled; proof eq. (19) `eqn:induct`) | L765–832 | `isControllable_oneSumPathMatrix`, `isControllable_oneSumPathGraph` | Proved |
| Theorem 4 (unlabelled) | L896–903 | `pgst_rootedProduct_pathTwo_oneSum` | Proved |
| Corollary 1 (`cor:upst_controllable`) | L912–918 | `multiple_pgst_rootedProduct_of_universalPST`, `orientedC3_hasUniversalPST` | Proved (+ `C_3` witness) |
| Lemma 6 (`lemma:controllable-condition`) | L1011–1052 | `refutation_lemma_controllable_condition`, `not_lemma_controllable_condition`; `lambdaMin_rootedProduct_ge_min` | Counterexample + sharp repair |
| Theorem 5 (`thm:trex`) | L1060–1072 | `duhamel_quantumWalk_le`, `trex_high_fidelity_state_transfer`, `trex_high_fidelity_state_transfer_of_det_ne_zero`, `trex_high_fidelity_state_transfer_asymptotic`, `trex_hypotheses_inhabited` | Proved |
| Claim 1 (`claim:bounded-norm`) | L1078–1095 | `lambdaMax_rootedProductMatrix_le`, `l2_opNorm_rootedProductMatrix_le` | Proved |
| Claim 2 (`claim:matrix-inverse`) | L1097–1116 | `norm_inv_apply_le_inv_lambdaMin` (upper); `not_claim_matrix_inverse`, `refutation_claim_matrix_inverse_*` (lower) | Upper bound proved; lower bound refuted |
| Theorem 6 (unlabelled) | L1123–1149 | `section5_hypotheses_inhabited`, `refutation_theorem_high_fidelity_transfer`, `refutation_theorem_high_fidelity_transfer_forall_base` | Refuted |

## Formalization Notes

This document records mathematical discrepancies found during the formalization of Addison Ballif,
Christino Tamon, and Gabriel Tucker, *Controlling quantum state transfer in rooted products*
(`arXiv:2609.14537v1`), verified against the compiled LaTeX source
`main.tex`. Every counterexample and disproof below is formally
proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 5 Counterexamples and Disproofs

Two key Section 5 results in `arXiv:2609.14537v1` admit counterexamples under all standing and
local hypotheses and are formally negated under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with all Section 5 hypotheses jointly witnessed on a connected
6-vertex controllable simple graph `counterexampleGraphY` and positive-definite
`shiftedPathTwoMatrix` (`Papers.arxiv_2609_14537.section5_hypotheses_inhabited`).

### 1.1 Claim 2 (`claim:matrix-inverse`, `main.tex:1097-1116`, `arXiv:2609.14537v1`)

- **Compiled statement**: For a graph $X$ with nonsingular adjacency matrix $A(X)$ and two
  strongly cospectral vertices $a, b$,
  $$\frac{1}{\lambda_{\max}(X)} \le |e_b^T A(X)^{-1} e_a| \le \frac{1}{\lambda_{\min}(X)}.$$
- **Discrepancy**: The upper bound $|e_b^T A(X)^{-1} e_a| \le 1 / \lambda_{\min}(X)$ is valid
  (proved for arbitrary vertices of any nonsingular Hermitian matrix in
  `Papers.arxiv_2609_14537.norm_inv_apply_le_inv_lambdaMin`), but the lower bound
  $1 / \lambda_{\max}(X) \le |e_b^T A(X)^{-1} e_a|$ is false. In the paper's proof
  (`main.tex:1108-1111`), the sign/phase factor in $e_b^T E_r e_a = e^{i q_{a,b}(\theta_r)}
  e_a^T E_r e_a$ is omitted when applying Cauchy–Schwarz; for distinct vertices $a \neq b$,
  $\sum_r e_b^T E_r e_a = 0$, so the phases must cancel and can make
  $\sum_r \theta_r^{-1} e_b^T E_r e_a$ arbitrarily small or identically zero.
- **Formal disproofs**:
  1. `Papers.arxiv_2609_14537.refutation_claim_matrix_inverse_pathGraph_four`: On the unweighted
     connected simple path graph $P_4$ with strongly cospectral middle vertices $a = 1, b = 2$
     (0-indexed), $\det(A(P_4)) = 1 \neq 0$, yet $|e_2^T A(P_4)^{-1} e_1| = 0 < 1 / \lambda_{\max}(P_4)$.
  2. `Papers.arxiv_2609_14537.refutation_claim_matrix_inverse_posDef`: Even for the
     positive-definite symmetric matrix $M = \bigl(\begin{smallmatrix} 10 & 1 \\ 1 & 10 \end{smallmatrix}\bigr)$
     with strongly cospectral vertices $0, 1$, $|e_1^T M^{-1} e_0| = 1/99 < 1/11 = 1 / \lambda_{\max}(M)$.
  3. `Papers.arxiv_2609_14537.refutation_claim_matrix_inverse_rootedProduct`: On the rooted
     product $X^{(Y, 5)}$ of the positive-definite base $A(X) = \frac{1}{6}(2 I + A(P_2))$ with
     the connected 6-vertex controllable simple graph `counterexampleGraphY`, at $y = 1$ and
     $a = 0, b = 1$, $|e_{(1,1)}^T A(X^{(Y,5)})^{-1} e_{(1,0)}| = 0 < 1 / \lambda_{\max}(X^{(Y,5)})$.
  4. `Papers.arxiv_2609_14537.not_claim_matrix_inverse`: Direct negation of the universal lower
     bound.
- **Downstream results not formalized (depend on Claim 2)**: Theorem 6 (`main.tex:1123-1149`),
  which is itself directly disproved below.

### 1.2 Theorem 6 (unlabelled final theorem, `main.tex:1123-1149`, `arXiv:2609.14537v1`)

- **Compiled statement**: Let $X$ have positive-definite $A(X)$ with bounded norm, let $Y$ be
  controllable at $r$ with nonsingular bounded-norm $A(Y)$ and $A(Y \setminus r)$,
  $\lambda_{\min}(Y \setminus r) = \Omega(1)$, and $e_r^T A(Y)^{-1} e_r > 0$. For strongly
  cospectral $a, b \in V(X)$ and any $y \in V(Y)$, let $Z_{a,b}^y$ be obtained from $X^{(Y,r)}$ by
  attaching pendant edges $(y_a, z_a)$ and $(y_b, z_b)$ of weight $\delta \ll 1$. Then quantum state
  transfer occurs between $z_a$ and $z_b$ in $Z_{a,b}^y$ with fidelity $1 - O(\delta)$ at time
  $\tau = \frac{\pi}{2 \delta^2 \Delta}$ where $\Delta \asymp 1$.
- **Discrepancy**: The proof relies on Claim 2 to conclude $\Delta := |e_{y_b}^T A(X^Y)^{-1} e_{y_a}|
  \asymp 1$ (and on Lemma 6 for $\lambda_{\min}(X^Y)$). In fact, the theorem statement itself fails
  under all standing and local hypotheses. Take the connected unweighted 6-vertex simple graph
  `counterexampleGraphY` with edges $\{0,2\}, \{0,3\}, \{0,5\}, \{1,2\}, \{1,4\}, \{2,3\}$ rooted
  at $r = 5$, and $A(X) = \frac{1}{6}(2 I + A(P_2))$ (the remark construction at `main.tex:1024`).
  All hypotheses hold simultaneously (`section5_hypotheses_inhabited`): $A(X)$ is positive definite
  with spectral radius $1/2 \le 1$, $(Y, 5)$ is connected and controllable ($\det W_Y(e_5) = -1$),
  $\det A(Y) = -1$, $\det A(Y \setminus 5) = -2$, $e_5^T A(Y)^{-1} e_5 = 2 > 0$,
  $\lambda_{\min}(Y \setminus 5) > 1/2$, and $a = 0, b = 1$ are strongly cospectral in $X$.
  Because vertex $4 \neq 5$ is a leaf adjacent only to $y = 1$ in $Y$:
  1. $A(X^{(Y,5)}) e_{(4,a)} = e_{(1,a)}$, so $\Delta = |e_{(1,b)}^T A(X^{(Y,5)})^{-1} e_{(1,a)}| = 0$
     (contradicting $\Delta \asymp 1$ and leaving $\tau = \frac{\pi}{2 \delta^2 \Delta}$ undefined).
  2. The vectors $v^{(a)} = e_{z_a} - \delta e_{(4,a)}$ and $v^{(b)} = e_{z_b} - \delta e_{(4,b)}$
     are orthogonal exact $0$-eigenvectors of $A(Z_{a,b}^1)$, forcing the quantum-walk fidelity to
     satisfy
     $$|\langle e_{z_b}, e^{-i t A(Z_{a,b}^1)} e_{z_a} \rangle| \le \frac{\delta^2}{1 + \delta^2}$$
     for **all** $\delta \in \mathbb{R}$ and **all** times $t \in \mathbb{R}$ (approaching $0$
     rather than $1 - O(\delta)$ as $\delta \to 0$).
- **Formal disproofs & non-vacuity witness**:
  - `Papers.arxiv_2609_14537.section5_hypotheses_inhabited`: Joint non-vacuity witness verifying
    all standing and local hypotheses of Section 5.
  - `Papers.arxiv_2609_14537.refutation_theorem_high_fidelity_transfer`: Proves $\Delta = 0$,
    the uniform fidelity ceiling $\le \delta^2 / (1 + \delta^2)$ for all $\delta, t \in \mathbb{R}$,
    and the negation of $1 - O(\delta)$ transfer at any time $t$.
  - `Papers.arxiv_2609_14537.refutation_theorem_high_fidelity_transfer_forall_base`: Shows the
    same $\Delta = 0$ and fidelity ceiling $\le \delta^2 / (1 + \delta^2)$ hold for **every** base
    Hermitian matrix $A$ of any order with distinct $a \neq b$ when rooted with
    `counterexampleGraphY` at $r = 5$ and $y = 1$.
- **Downstream results not formalized (depend on Theorem 6)**: none.

---

### 2. Repairable Discrepancies (Counterexample + Sharp Repair Proved)

### 2.1 Lemma 2 (`lemma:irreducible`, `main.tex:497-516`, `arXiv:2609.14537v1`)

- **Compiled statement**: For each $\lambda \in \mathrm{Sp}(X_\alpha)$,
  $\phi_\lambda(t) = \phi(Y, t) - \lambda \phi(Y \setminus r, t)$ is irreducible over
  $F = F_0(\alpha)$.
- **Discrepancy**: When $\theta = 0 \in \mathrm{Sp}(X)$, $\lambda = \alpha \theta = 0$ is
  independent of $\alpha$, so $\phi_0(t) = \phi(Y, t)$ splits completely into linear factors over
  $F_0 \subseteq F$ (which by definition contains all eigenvalues of $Y$) and is reducible whenever
  $|V(Y)| \ge 2$.
- **Counterexample**: `Papers.arxiv_2609_14537.counterexample_lemma2_zero_eigenvalue`
  ($X = P_3$, which has eigenvalue $0$; $Y = P_2$ rooted at $0$; $\phi_0(t) = t^2 - 1 = (t - 1)(t + 1)$).
- **Sharp repair & downstream completion**:
  `Papers.arxiv_2609_14537.irreducible_phiLambda_of_ne_zero` proves irreducibility over
  $F = F_0(\alpha)$ for every nonzero $\theta \in \mathrm{Sp}(X)$ ($\lambda = \alpha \theta \neq 0$).
  In `Papers.arxiv_2609_14537.hasPGST_rootedProduct_of_transcendental`, the $\lambda = 0$ roots
  already lie in $F_0 \subseteq F$, so their trace contribution stays in $F_0$ while the
  $\alpha$-coefficient comes purely from $\theta \neq 0$; hence Theorem 3 (`thm:closure`) still
  holds unconditionally (including when $0 \in \mathrm{Sp}(X)$).

### 2.2 Lemma 3 (`lemma:chiral`, `main.tex:530-561`, `arXiv:2609.14537v1`)

- **Compiled statement**: For any graph $X$ and any rooted graph $(Y, r)$,
  $E_{\theta_j(\lambda)}(X^{(Y,r)}) = E_{\theta_j(\lambda)}(J_\lambda) \otimes E_\lambda(X)$ and
  $q_{(y,a),(y,b)}(\theta_j(\lambda)) = q_{a,b}(\lambda)$.
- **Discrepancy**: Without assuming that $(Y, r)$ is controllable (or that the spectra of
  $J_\lambda$ are pairwise disjoint across distinct $\lambda \in \mathrm{Sp}(X)$), two distinct
  eigenvalues $\lambda_1 \neq \lambda_2$ of $X$ can share an eigenvalue $\mu$ of $J_{\lambda_1}$
  and $J_{\lambda_2}$, in which case $E_\mu(X^{(Y,r)})$ is a sum over all such $\lambda$ and the
  single-term tensor formula and inherited quarrel both fail.
- **Counterexample**: `Papers.arxiv_2609_14537.counterexample_lemma3_noncontrollable`
  ($X = P_2$, $Y = P_3$ rooted at its non-controllable middle vertex $r = 1$: $\mu = 0$ is shared by
  $J_{+1}$ and $J_{-1}$, breaking both eq. (12) and strong cospectrality of $(0,0)$ and $(0,1)$).
- **Sharp repair & downstream completion**:
  `Papers.arxiv_2609_14537.spectralProj_rootedProductMatrix_eq_sum` proves the exact general sum
  formula $E_\mu(X^{(Y,r)}) = \sum_{\lambda \in \mathrm{Sp}(X)} E_\mu(J_\lambda) \otimes E_\lambda(X)$;
  when $(Y, r)$ is controllable, `Papers.arxiv_2609_14537.disjoint_spectrumFinset_rankOnePerturb`
  proves pairwise spectral disjointness, yielding both the exact single-term formula
  (`Papers.arxiv_2609_14537.spectralProj_rootedProductMatrix_of_controllable`) and the inherited quarrel
  (`Papers.arxiv_2609_14537.hasQuarrel_rootedProduct_of_controllable`), which suffices for all downstream applications.

### 2.3 Lemma 6 (`lemma:controllable-condition`, `main.tex:1011-1052`, `arXiv:2609.14537v1`)

- **Compiled statement**: If $(Y, r)$ is controllable with nonsingular $A(Y)$ and $A(Y \setminus r)$,
  $A(X)$ is positive semidefinite with bounded spectral radius, and $e_r^T A(Y)^{-1} e_r > 0$, then
  $\lambda_{\min}(X^{(Y, r)}) \ge \lambda_{\min}(Y \setminus r)$.
- **Discrepancy**: While positive rank-one perturbations move the largest negative eigenvalue of
  $Y$ rightward toward the interlacing negative eigenvalue of $Y \setminus r$ (keeping its modulus
  above $\lambda_{\min}(Y \setminus r)$), the smallest positive eigenvalue $\mu_{k+1} > 0$ of $Y$
  can itself be strictly smaller than $\lambda_{\min}(Y \setminus r)$, and for small $\lambda \ge 0$
  the perturbed eigenvalue $\tilde{\mu}_{k+1}(\lambda)$ remains strictly below
  $\lambda_{\min}(Y \setminus r)$.
- **Counterexample**: `Papers.arxiv_2609_14537.refutation_lemma_controllable_condition` and
  `Papers.arxiv_2609_14537.not_lemma_controllable_condition` (using `counterexampleGraphY` with $r = 5$ and
  `shiftedPathTwoMatrix`, where $\lambda_{\min}(X^{(Y,5)}) < 1/2 < \lambda_{\min}(Y \setminus 5)$).
- **Sharp repair**: `Papers.arxiv_2609_14537.lambdaMin_rootedProduct_ge_min` proves the sharp
  lower bound
  $$\lambda_{\min}(X^{(Y, r)}) \ge \min\bigl(\lambda_{\min}(Y),\; \lambda_{\min}(Y \setminus r)\bigr)$$
  for all positive semidefinite $A(X)$ (without needing any upper bound on the spectral radius of
  $X$, and in fact without even requiring controllability of $(Y, r)$).
