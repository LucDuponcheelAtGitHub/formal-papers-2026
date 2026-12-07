# Diagonal Multi-omics Integration of Heterogeneous Datasets (`arXiv:2608.16968v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maksim V. Kukushkin, Mikhail S. Arbatskiy, Dmitriy E. Balandin, and Alexey V. Churov, *Diagonal Multi-omics Integration of Heterogeneous Datasets* (`arXiv:2608.16968v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below document three statement discrepancies observed while formalizing `Kukushkin.tex` (`arXiv:2608.16968v2`). Every counterexample below is machine-checked in `Papers/arxiv_2608_16968/Witnesses.lean` on genuine coupled weight matrices satisfying all standing assumptions of the preprint ($W \in \mathbb{C}^{n \times n}$ symmetric, $\mathrm{Re}\, W_{sj} > 0$, $\mathrm{Im}\, W_{sj} > 0$, $D_{jj} = \sum_k W_{kj} \neq 0$, $\zeta_j \in (0, \pi / 2)$, $T_\zeta \succ 0$, and $1 \le m < n$). Note also that positivity $T_\zeta \succ 0$ (`(connectionMatrix W ζ).PosDef`) is passed explicitly as a theorem hypothesis in Lean—rather than inferred from $\zeta_j \in (0, \pi / 2)$ alone, which can fail when $\zeta_j + \arg D_{jj} \ge \pi / 2$—with `posDef_connectionMatrix_of_arg_add_lt` establishing the sufficient angle condition referenced via Remark 1 of `[KABaChu26]` (`Kukushkin.tex:267`).

### 1. Theorem 1 (Eq. (5), `Kukushkin.tex:401–405`)

**Source statement (`arXiv:2608.16968v2`)**: Any solution $X \in \mathfrak{M}_m^n$ of PI or PII satisfies $\exists \Lambda = \mathrm{diag}(\lambda_1, \dots, \lambda_m)$ ($\lambda_j \in \mathbb{R}$) such that $H(X) X - T_\zeta X \Lambda = 0$.

**Discrepancy**:
1. *Subspace projection for non-scalar $T_\zeta$*: Because $\mathfrak{M}_m^n = \{ X \in \mathrm{R}^m(L) : X^* T_\zeta X = I_m \}$ restricts every column of $X$ to $\mathrm{R}(L) = \mathbf{1}^\perp$, first-order stationarity yields the projected equation $P_{\mathrm{R}(L)}(H(X) X - T_\zeta X (X^* H(X) X)) = 0$ (where $P_{\mathrm{R}(L)} = V V^*$ is the orthogonal projection onto $\mathrm{R}(L)$). Since $\mathbf{1}^* H(X) X = 0$, the unprojected equation $H(X) X = T_\zeta X \Lambda$ forces $\mathbf{1}^* T_\zeta X \Lambda = 0$, which fails whenever $T_\zeta$ is not a scalar multiple of $I_n$.
2. *Right unitary diagonalization for $m \ge 2$*: Even when $T_\zeta = c I_n$, both $\mathfrak{M}_m^n$ and $|\psi(X)|$ are invariant under right multiplication $X \mapsto X Q$ for $Q \in U(m)$. Consequently, an arbitrary optimizer $X$ satisfies $H(X) X = T_\zeta X (X^* H(X) X)$ with $X^* H(X) X$ Hermitian (not necessarily diagonal); diagonal $\Lambda$ is obtained after replacing $X$ by an equivalent optimizer $X Q$ with $Q \in U(m)$.

**Counterexamples (`Papers/arxiv_2608_16968/Witnesses.lean`)**:
- `counterexample_theorem_one_unprojected`: for $n = 2$, $m = 1$, $W_{sj} = 2 + i$, and $\zeta = (\pi/6, \pi/3)$ (giving $T_\zeta = \mathrm{diag}(2\sqrt{3} - 1, 2 - \sqrt{3}) \succ 0$), both `problemPISet` and `problemPIISet` are nonempty, yet no solution satisfies $H(X) X - T_\zeta X \Lambda = 0$ for any real $\Lambda$.
- `counterexample_theorem_one_nondiagonal_m_two`: for $n = 3$, $m = 2$, scalar $T_\zeta = (2\sqrt{3} - 2) I_3$, and a symmetric coupled weight matrix $W_2$ with two distinct Laplacian eigenvalues on $\mathrm{R}(L)$, a rotated basis $X_0 \in \mathrm{problemPISet} \cap \mathrm{problemPIISet}$ has nonzero off-diagonal entry in $X_0^* H(X_0) X_0$ and therefore violates $H(X_0) X_0 - T_\zeta X_0 \Lambda = 0$ for every diagonal $\Lambda$.

**Amended statements (`Papers/arxiv_2608_16968/ExtremalTrace.lean`)**:
- `theorem_one_repaired`: establishes existence for PI and PII together with projected stationarity $P_{\mathrm{R}(L)}(H X_0 - T_\zeta X_0 (X_0^* H X_0)) = 0$ and existence of $Q \in U(m)$ and real $\Lambda$ with $P_{\mathrm{R}(L)}(H (X_0 Q) - T_\zeta (X_0 Q) \Lambda) = 0$.
- `theorem_one_scalar_connection`: establishes unprojected stationarity (and diagonalization after $Q \in U(m)$) when $T_\zeta = c I_n$.
- `ambient_stationarity_of_isLocalExtr`: establishes unprojected stationarity on the ambient weighted Stiefel manifold $X^* T_\zeta X = I_m$.

### 2. Lemma 2 (Eq. (9), `Kukushkin.tex:467–511`)

**Source statement (`arXiv:2608.16968v2`)**: The increasingly ordered eigenvector matrices $E_p(\theta)$ of the generalized eigenvalue problem Eq. (7) are analytic on $\mathbb{R}$, lie in $\mathfrak{M}_m^n$ (line 487), and satisfy a unique solution $\theta \in \mathbb{J}$ of $\arg \psi(E_p(\theta)) = \theta$.

**Discrepancy**:
1. *Feasibility for non-scalar $T_\zeta$*: Any eigenvector $\mathbf{e}$ of $\Psi(\theta)\mathbf{e} = \mu T_\zeta \mathbf{e}$ with $\mu > 0$ satisfies $\mathbf{1}^* T_\zeta \mathbf{e} = 0$, i.e., $T_\zeta \mathbf{e} \in \mathrm{R}(L)$, rather than $\mathbf{e} \in \mathrm{R}(L)$. For non-scalar $T_\zeta$, ambient eigenvectors need not belong to $\mathfrak{M}_m^n$.
2. *Discontinuity of ordered branches and non-uniqueness of Eq. (9) at eigenvalue crossings*: Although Rellich's perturbation theorem yields global real-analytic *unordered* eigenvalue branches of $T(\theta)$ across $\mathbb{R}$ and local real-analytic simple eigenpairs, keeping eigenvalues sorted in increasing order causes the ordered eigenframe $E_2(\theta)$ to jump discontinuously when two branches cross, and allows the top-ordered equation $\arg \psi(E_2(\theta)) = \theta$ to admit multiple solutions in $\mathbb{J}$.

**Counterexamples (`Papers/arxiv_2608_16968/Witnesses.lean`)**:
- `counterexample_ambient_eigenvector_notMem_range`: on the $n = 2$, $m = 1$ non-scalar $T_\zeta$ instance above, no positive-eigenvalue eigenvector of Eq. (7) lies in $\mathrm{R}(L)$, and the ambient Stiefel maximum of $|\psi(X)|$ strictly exceeds the constrained maximum on $\mathfrak{M}_1^2$.
- `counterexample_lemma_two_ordered_discontinuous_and_two_fixed_points`: for $n = 3$, $m = 1$, symmetric coupled weight matrix $W_3$ with off-diagonals $2 + 2i, 1 + 3i, 3 + i$ and diagonals $3 + i, 1 + 3i, 2 + 2i$ (giving $D = (6 + 6i) I_3$ and scalar $T_\zeta = (3\sqrt{3} - 3) I_3 \succ 0$ at $\zeta_j \equiv \pi/6$), the two positive eigenvalues of $T(\theta)$ cross at $\theta = \pi/4$. Every selection $E_2 : \mathbb{R} \to \mathbb{C}^{3 \times 1}$ of a $T_\zeta$-unit top eigenvector is discontinuous at $\pi/4$ (hence not analytic on $\mathbb{R}$) and has two distinct solutions $\theta_1 < \pi/4 < \theta_2$ of $\arg \psi(E_2(\theta)) = \theta$ in $\mathbb{J}$.

**Amended statements (`Papers/arxiv_2608_16968/ExtremalTrace.lean`)**:
- `lemma_two_global_analytic_eigenvalues` and `lemma_two_subspace_global_analytic_eigenvalues`: global real-analytic unordered eigenvalue branches on $\mathbb{R}$ via Rellich's theorem.
- `lemma_two_local_analytic_eigenvector` and `lemma_two_subspace_local_analytic_eigenvector`: local real-analytic continuation of simple generalized eigenpairs.
- `hasDerivAt_sectorial_trace_of_differentiable`, `deriv_sectorial_trace_eq_zero_iff_arg`, `exists_arg_coupledTrace_eq_on_interval`, and `subspace_antiSupport_strictConcave_unique_max`: trace derivative formula, fixed-point existence on $[0, \pi/2]$ for any continuous branch into $\mathfrak{M}_m^n$, and strict concavity with unique interior maximizer $\theta_1 \in (0, \pi/2)$ of the bottom-$m$ subspace envelope.

### 3. Theorem 2 (`Kukushkin.tex:624–642`)

**Source statement (`arXiv:2608.16968v2`)**: Problems PI and PII have solutions represented by $E_1(\theta_1)$ and $E_2(\theta_2)$ from Eq. (7), and both the minimum point and the maximum point are unique.

**Discrepancy**:
1. *Subspace compression for non-scalar $T_\zeta$*: As noted above, ambient eigenvectors from Eq. (7) need not lie in $\mathfrak{M}_m^n$ when $T_\zeta$ is non-scalar; the variational characterization holds for the $\mathrm{R}(L)$-compressed pencil $(V^* \Psi(\theta) V, V^* T_\zeta V)$ (reducing to the ambient pencil when $T_\zeta = c I_n$).
2. *Uniqueness for PI*: Because $|\psi(X Q)| = |\psi(X)|$ for all $Q \in U(m)$, optimizers can at best be unique modulo right multiplication by $U(m)$. Even modulo $U(m)$ and with scalar $T_\zeta = c I_n$, uniqueness of the PI minimizer fails when the bottom-$m$ eigenvalues of the compressed pencil at $\theta_1$ have no strict spectral gap.
3. *Uniqueness for PII*: The top-$m$ Ky Fan envelope is a pointwise maximum of concave branches and need not be concave; even modulo $U(m)$, with scalar $T_\zeta = c I_n$, and with strict spectral gaps at every optimal angle, the compact convex coupled numerical range can attain its maximum modulus at two distinct boundary points with different arguments $\theta_1 \neq \theta_2$.

**Counterexamples (`Papers/arxiv_2608_16968/Witnesses.lean`)**:
- `counterexample_theorem_two_pi_nonunique_without_gap`: on $(W_3, \zeta_3)$ ($n = 3$, $m = 1$, scalar $T_\zeta$), the two positive eigenvalues coincide at $\theta_1 = \pi/4$, yielding two orthogonal minimizers in `problemPISet` not related by any $Q \in U(1)$.
- `counterexample_theorem_two_pii_nonunique_with_gap`: on the same $(W_3, \zeta_3)$, `problemPIISet` admits two orthogonal maximizers at distinct angles $\theta_+ < \pi/4 < \theta_-$, each with a strict spectral gap, not related by any $Q \in U(1)$.

**Amended statements (`Papers/arxiv_2608_16968/MainTheorem.lean`)**:
- `theorem_two_repaired`: proves existence of PI and PII solutions, exact minimax and maximax modulus characterizations via the compressed subspace envelopes over $[0, \pi/2]$, uniqueness of the minimum-norm trace point $z_0$ and optimal PI angle $\theta_1 = \arg z_0 \in (0, \pi/2)$, and uniqueness modulo right $U(m)$ under a strict spectral gap (together with fixed optimal angle $\theta_2$ for PII).
- `theorem_two_pi_unique_of_gap` and `theorem_two_pii_unique_of_gap`: standalone spectral-gap uniqueness theorems modulo right `unitaryGroup (Fin m) ℂ`.
- `theorem_two_scalar_connection`: under $T_\zeta = c I_n$ ($c > 0$), proves that the compressed positive spectrum agrees with the ambient positive spectrum of `scaledSectorialPencil` and that every PI minimizer (resp. PII maximizer) rotates via $Q \in U(m)$ into a $T_\zeta$-orthonormal generalized eigenframe of Eq. (7) for the $m$ smallest positive (resp. $m$ largest) eigenvalues.

## Source & Attribution

- **Title**: *Diagonal Multi-omics Integration of Heterogeneous Datasets*
- **Author(s)**: Maksim V. Kukushkin, Mikhail S. Arbatskiy, Dmitriy E. Balandin, Alexey V. Churov
- **Copyright**: Copyright © 2026 Maksim V. Kukushkin, Mikhail S. Arbatskiy, Dmitriy E. Balandin, Alexey V. Churov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16968 (`arXiv:2608.16968v2`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Statement Notes

All five formalizable results of `Kukushkin.tex` (`arXiv:2608.16968v2`)—Lemmas 1–3, Theorem 1, and Theorem 2—together with the metric gap stability bound and all Section 2–3 matrix-analytic foundations are formalized under standard Lean axioms without external axiomatic assumptions.

Three statements in `arXiv:2608.16968v2` (Theorem 1, Lemma 2, and Theorem 2) require sharpened hypotheses as stated—specifically projection onto $\mathrm{R}(L)$ for non-scalar $T_\zeta$ and right unitary diagonalization for $m \ge 2$ in Theorem 1; unordered global real-analytic eigenvalue branches or simple-eigenvalue local continuation in Lemma 2; and the $\mathrm{R}(L)$-compressed pencil together with a spectral gap (and fixed optimal angle for PII) for uniqueness modulo $U(m)$ in Theorem 2. Each discrepancy is accompanied by a compiling Lean counterexample on genuine coupled weight matrices in `Papers/arxiv_2608_16968/Witnesses.lean` and a proved amended theorem; see `## Formalization Notes` for details.

## Section-to-Module Mapping

| Source section / item (`Kukushkin.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (`Preliminaries`), Eq. (1)–(2), Lemma 1 | `Papers/arxiv_2608_16968/Preliminaries.lean` | `IsCoupledWeight`, `degreeDiag`, `coupledLaplacian`, `connectionMatrix`, `coupledStiefelSet`, `coupledNumericalRange`, `trace_coupledLaplacian_eq_half_sum_sq`, `isCompl_ker_range_coupledLaplacian`, `isCompact_coupledStiefelSet`, `convex_coupledNumericalRange`, `ker_sectorialHermitian_eq_ker_coupledLaplacian_Ioo`, `exists_arg_image_coupledNumericalRange_eq_Icc` |
| Section 3, Eq. (3)–(9), Theorem 1, Lemma 2 | `Papers/arxiv_2608_16968/ExtremalTrace.lean` | `problemPISet`, `problemPIISet`, `metricGap`, `metricGap_le_two_mul_sqrt_div`, `exists_mem_problemPISet`, `exists_mem_problemPIISet`, `theorem_one_repaired`, `theorem_one_scalar_connection`, `ambient_stationarity_of_isLocalExtr`, `scaledSectorialPencil`, `finrank_range_scaledSectorialPencil`, `lemma_two_global_analytic_eigenvalues`, `lemma_two_local_analytic_eigenvector`, `hasDerivAt_sectorial_trace_of_differentiable`, `deriv_sectorial_trace_eq_zero_iff_arg`, `exists_arg_coupledTrace_eq_on_interval`, `subspace_antiSupport_strictConcave_unique_max` |
| Section 3.1, Lemma 3 (Eq. (10)–(11)) | `Papers/arxiv_2608_16968/MainTheorem.lean` | `lemma_three_ambient_kyFan`, `lemma_three_ambient_kyFan_sum_inner`, `scaledSectorialPencil_last_eigenvalue_eq_zero`, `subspace_kyFan_max_eq`, `subspace_kyFan_min_eq`, `subspaceTopEnvelope_eq_complexSupport` |
| Section 3.1, Theorem 2 | `Papers/arxiv_2608_16968/MainTheorem.lean` | `theorem_two_repaired`, `theorem_two_pi_unique_of_gap`, `theorem_two_pii_unique_of_gap`, `theorem_two_scalar_connection` |
| Intended-domain witnesses & `## Formalization Notes` counterexamples | `Papers/arxiv_2608_16968/Witnesses.lean` | `witness_intended_domain_strict_gap`, `counterexample_theorem_one_unprojected`, `counterexample_ambient_eigenvector_notMem_range`, `counterexample_theorem_one_nondiagonal_m_two`, `counterexample_theorem_two_pii_nonunique_with_gap`, `counterexample_theorem_two_pi_nonunique_without_gap`, `counterexample_lemma_two_ordered_discontinuous_and_two_fixed_points` |
