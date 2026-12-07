# Formalization of `arXiv:2604.26603v2`: *On main eigenvalues of zero-divisor graphs of reduced rings*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, propositions, theorems, corollaries, and illustrative examples of `arXiv:2604.26603v2` inside `namespace Papers.arxiv_2604_26603`, proved **100% under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or megatheorems.

## Formalization Notes

Source formalized: **Sakshi Jain, Y. M. Borse, R. Barabde**, *On main eigenvalues of zero-divisor graphs of reduced rings*, `arXiv:2604.26603v2` (`V2_Arxiv_Main_eigenvalues_of_ZDG_RR.tex`).

### 1. Boolean Zero-Eigenvalue Discrepancy in Theorem 1.1 (`\label{spectS}`, `arXiv:2604.26603v2` L141–144)

- **Location in `arXiv:2604.26603v2`**: Section 1, Theorem 1.1 (`\label{spectS}`, lines 141–143) and the immediately following remark (line 144).
- **Source statement**: Theorem 1.1 writes: *"Let $m \ge 2$ and $n \ge 2$. The eigenvalues of the graph $\Gamma(R_n)$ consist precisely of the eigenvalues of $P[m,n]$, together with those of $-Q[m,n]$ and $0$. Moreover, every eigenvalue of $P[m,n]$ is simple as an eigenvalue of $\Gamma(R_n)$, and each eigenvalue $\phi^i \xi^{\,n-i}$ of $-Q[m,n]$ occurs as an eigenvalue of $\Gamma(R_n)$ with multiplicity $\binom{n}{i}-1$, for $i \in \{1, 2, \dots, n-1\}$."* Immediately below on line 144, the paper notes that for the Boolean graph ($R_n$ with $m = 2$), the description remains valid except that $0$ does not occur as an eigenvalue.
- **Mathematical analysis**: In the characteristic polynomial factorization
  $$\chi_{\Gamma(\mathbb{F}_m^n)}(X) = \chi_{P[m, n]}(X) \cdot \left(\prod_{i=1}^{n-1} (X - \phi^i \xi^{n-i})^{\binom{n}{i} - 1}\right) \cdot X^{m^n - (m-1)^n - 1 - (2^n - 2)},$$
  both $\det(P[m, n]) \neq 0$ and $\phi^i \xi^{n-i} \neq 0$ hold for all $m, n \geq 2$. The exponent of $X$ equals $m^n - (m - 1)^n - 1 - (2^n - 2)$, which is strictly positive when $m \geq 3$ and $n \geq 2$, but vanishes identically when $m = 2$ ($2^n - 1^n - 1 - (2^n - 2) = 0$). For instance, when $m = 2$ and $n = 2$, $\Gamma(\mathbb{Z}_2^2) \cong K_2$ has eigenvalues $\pm 1$ and $0$ is not an eigenvalue.
- **Resolution in Lean**:
  - `charpoly_zeroDivisorGraph_eq` and `rootMultiplicity_charpoly_zeroDivisorGraph` (`Papers/arxiv_2604_26603/FullSpectrum.lean`) establish the exact characteristic polynomial factorization and root-multiplicity formula uniformly for all finite fields $F$ ($m = |F| \geq 2$) and $n \geq 2$.
  - `spectrum_zeroDivisorGraph_of_three_le` proves the full spectrum and positive zero-multiplicity statement in the exact $m \geq 3, n \geq 2$ regime.
  - `spectrum_zeroDivisorGraph_card_two` proves the exact spectrum in the Boolean $m = 2, n \geq 2$ regime (where $0$ is never a root), and `not_isRoot_zero_charpoly_zeroDivisorGraph_zmod2_fin2` witnesses the concrete counterexample on `Fin 2 → ZMod 2`.
  - Crucially, Corollary 5.6 (`\label{non-main}`, lines 859–861, formalized as `nonMainEigenvalues_zeroDivisorGraph_eq_neg_mainEigenvalues_bipartite` in `Papers/arxiv_2604_26603/MainSpectrumFamilies.lean`), which restricts to **nonzero** non-main eigenvalues of $\Gamma(R_n)$, holds unconditionally for all $m \geq 2$ and $n \geq 2$.

## Source & Attribution

- **Title**: *On main eigenvalues of zero-divisor graphs of reduced rings*
- **Author(s)**: Sakshi Jain, Y. M. Borse, R. Barabde
- **Copyright**: Copyright © 2026 Sakshi Jain, Y. M. Borse, R. Barabde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26603 (`arXiv:2604.26603v2`, version `arXiv:2604.26603v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Canonical Carriers

For a finite commutative reduced ring $R_n \cong \mathbb{F}_m^n$ (`Fin n → F` over a finite field `F` of cardinality $m \geq 2$, $n \geq 2$), the zero-divisor graph $\Gamma(R_n)$ has vertex set $Z(R_n)^* = \mathrm{Ring.nonZeroZeroDivisors}\,(\mathrm{Fin}\,n \to F)$ with $x \sim y \iff x \neq y \wedge xy = 0$. Using the canonical shared carriers:

- `SimpleGraph.zeroDivisorGraph (Fin n → F)` on `Ring.nonZeroZeroDivisors (Fin n → F)` (`PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph`),
- `SimpleGraph.IsMainEigenvalue` and `SimpleGraph.mainEigenvalues` (`PaperLib.Combinatorics.SpectralGraph.MainEigenvalue`),
- `Matrix.IsEquitablePartition` (`PaperLib.LinearAlgebra.Matrix.EquitablePartition`),
- `Matrix.blockEquitableMatrix` and `Matrix.charpoly_blockEquitableMatrix` (`PaperLib.Combinatorics.WeightedSpectrum.Equitable`),
- `GaloisField p k` (`Mathlib.FieldTheory.Finite.GaloisField`) and `ZMod p` (`Mathlib.Data.ZMod.Basic`),

this formalization proves:

1. **Equitable walk-matrix theory (Section 2)**: Cvetković's inclusion of main eigenvalues in quotient spectra (`isRoot_charpoly_of_isMainEigenvalue`), Huang–Huang–Lu's equality between the number of main eigenvalues and the rank of the quotient walk matrix $W(B)$ (`ncard_mainEigenvalues_eq_rank_walkMatrix`), full-rank quotient characterizations (`mainEigenvalues_eq_charpoly_roots_of_det_walkMatrix_ne_zero`), and the transpose Vandermonde determinant (`det_transpose_vandermonde`).
2. **Generalized Fibonacci polynomials (Section 3)**: Classical D'Ocagne identity (`fib_docagne`), companion-matrix powers, and the generalized D'Ocagne identity $F_{\alpha, l} F_{\alpha, r+1} - F_{\alpha, l+1} F_{\alpha, r} = (1 - \alpha)^{r+1} F_{\alpha, l-r-1}$ for $0 \le r < l$ (`genFib_docagne`), implying strict injectivity of the consecutive ratios $\gamma_{\alpha, k} = F_{\alpha, k+1} / F_{\alpha, k}$ for $\alpha > 1$ (`genFibRatio_injective`).
3. **Main eigenvalues of $\Gamma(R_n)$ (Section 4)**: Equitability of the zero-coordinate partition $\mathcal{D}$ with Pascal-type quotient $P[m, n]$ (Definition 4.1), closed walk-matrix entry expansion $[W(P)]_{i, k+1} = F_{m, k}^n \gamma_{m, k}^i - \sum_{j=0}^{k-1} h_j F_{m, k-j-1}^n \gamma_{m, k-j-1}^i$ (Lemma 4.2, `walkMatrix_quotientP_apply`), factorization $W(P) = V D U$ with $\det(W(P)) \neq 0$, and exact main-eigenvalue count $|\mathrm{mainEigenvalues}(\Gamma(\mathbb{F}_m^n))| = n - 1$ (Theorem 4.3).
4. **Induced bipartite subgraph $\Gamma'(R_n)$ (Section 5)**: Bipartiteness and vertex count $2(m - 1)m^{n - 2}$, equitability of the induced partition $\mathcal{D}'$ with quotient $Q[m, n]$ (Definition 5.1), closed walk-matrix entry formula $[W(Q)]_{i, k+1} = (m - 1)^k F_{m, k}^{n - 2} \gamma_{m, k}^{i - 1}$ (Lemma 5.2, `walkMatrix_quotientQ_apply`), factorization $W(Q) = V D$ with $\det(W(Q)) \neq 0$, and exact main-eigenvalue count $|\mathrm{mainEigenvalues}(\Gamma'(\mathbb{F}_m^n))| = n - 1$ (Theorem 5.3).
5. **Full adjacency spectrum of $\Gamma(R_n)$ & non-main duality (Sections 1 & 5)**: Complete proof from scratch (under standard Lean axioms) of Sonawane's characteristic polynomial and eigenvalue decomposition (Theorem 1.1 `\label{spectS}`) via support-subset equitable blow-up, tensor-product eigenbases, spectral disjointness of $P[m, n]$ and $-Q[m, n]$, and Corollary 5.6 (`\label{non-main}`, `nonMainEigenvalues_zeroDivisorGraph_eq_neg_mainEigenvalues_bipartite`), together with prime-power infinite families over `GaloisField p k` (Theorem 5.7) and the complete $\mathbb{Z}_2^4$ illustration (Figure 5.1).

## Module Architecture

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2604_26603.lean` | Top-level public umbrella re-exporting all modules |
| `Papers/arxiv_2604_26603/QuotientWalkRank.lean` | Section 2: `walkMatrix`, Cvetković's lemma, Huang–Huang–Lu walk-rank theorem, Vandermonde transpose determinant |
| `Papers/arxiv_2604_26603/GeneralizedFibonacci.lean` | Section 3: `fib_docagne`, `genFib`, `genFibMatrix`, `genFib_docagne`, `genFibRatio` injectivity |
| `Papers/arxiv_2604_26603/ZeroDivisorQuotient.lean` | Section 4: `zeroCoordPartition`, `quotientP`, $W(P)$ formula & $V D U$ determinant, $n - 1$ main eigenvalues of $\Gamma(\mathbb{F}_m^n)$ |
| `Papers/arxiv_2604_26603/BipartiteSubgraph.lean` | Section 5: `bipartiteZeroDivisorSubgraph`, `quotientQ`, $W(Q)$ formula & $V D$ determinant, $n - 1$ main eigenvalues of $\Gamma'(\mathbb{F}_m^n)$ |
| `Papers/arxiv_2604_26603/SupportBlowUp.lean` | Section 1 background: support-subset blow-up `subsetQuotient` and tensor-product eigenbasis `eigenProdVec` |
| `Papers/arxiv_2604_26603/QuotientSpectra.lean` | Section 1 background: characteristic polynomials of `subsetQuotientReal`, `-quotientQReal`, and `quotientQReal` |
| `Papers/arxiv_2604_26603/FullSpectrum.lean` | Section 1: disjointness of $P$ and $-Q$ spectra, eigenvalue simplicity, full spectrum for $m \geq 3$ and Boolean $m = 2$ |
| `Papers/arxiv_2604_26603/MainSpectrumFamilies.lean` | Sections 5–6: non-main eigenvalue duality, connectedness, `GaloisField` infinite families, $\mathbb{Z}_2^4$ illustration |

## Source-to-Lean Fidelity Table

| Paper Item (`arXiv:2604.26603v2`) | Lean Declaration (`namespace Papers.arxiv_2604_26603`) | File | Kind | Carrier / Faithfulness | Axioms | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Theorem 1.1 (`\label{spectS}`, L141–143, $m \ge 3$) | `charpoly_zeroDivisorGraph_eq`, `spectrum_zeroDivisorGraph_of_three_le` | `FullSpectrum.lean` | `theorem` | Exact on `SimpleGraph.zeroDivisorGraph (Fin n → F)` | Standard Lean axioms | Proved in full via support blow-up; see `## Formalization Notes` for $m = 2$ |
| Theorem 1.1 Boolean remark (L144, $m = 2$) | `spectrum_zeroDivisorGraph_card_two`, `not_isRoot_zero_charpoly_zeroDivisorGraph_zmod2_fin2` | `FullSpectrum.lean` | `theorem` | Exact on `SimpleGraph.zeroDivisorGraph (Fin n → F)` (`\|F\| = 2`) | Standard Lean axioms | Proves $0$ is never an eigenvalue for $m = 2$ |
| Lemma 2.1 (`\label{main eig of G is an eig of Quotient}`, L163–165) | `exists_eigenvector_of_isMainEigenvalue`, `isRoot_charpoly_of_isMainEigenvalue` | `QuotientWalkRank.lean` | `theorem` | Exact on `SimpleGraph V` & `Matrix.IsEquitablePartition` | Standard Lean axioms | Cvetković (1978) proved from scratch |
| Lemma 2.2 (`\label{lem: main eigen. = rank of W(B)}`, L171–173) | `ncard_mainEigenvalues_eq_rank_walkMatrix` | `QuotientWalkRank.lean` | `theorem` | Exact on `SimpleGraph.mainEigenvalues` & `Matrix.rank` | Standard Lean axioms | Huang–Huang–Lu (2015) proved via spectral projection |
| Definition 2.3 & Lemma 2.4 (`\label{lem: vandermonde determinant}`, L177–201) | `det_transpose_vandermonde`, `det_transpose_vandermonde_ne_zero_iff` | `QuotientWalkRank.lean` | `theorem` | Exact on `(Matrix.vandermonde x)ᵀ.det` | Standard Lean axioms | — |
| Section 3 sequence $F_{\alpha, k}$ & Definition 3.1 (L211–226) | `fib_docagne`, `genFib`, `genFibMatrix` | `GeneralizedFibonacci.lean` | `def` / `theorem` | Exact on `Nat.fib` over `ℤ` and `genFib` over `ℝ` | Standard Lean axioms | — |
| Lemma 3.2 (`\label{docagnes identity}`, L230–236) | `genFib_docagne`, `genFibRatio_injective` | `GeneralizedFibonacci.lean` | `theorem` | Exact over `CommRing R` (`r < l`) & `ℝ` (`α > 1`) | Standard Lean axioms | Companion-matrix determinant proof |
| Section 4 partition $\mathcal{D}$ & Definition 4.1 $P[m, n]$ (L347–376) | `zeroCoordCount`, `zeroCoordPartition`, `quotientP`, `isEquitablePartition_zeroCoordPartition` | `ZeroDivisorQuotient.lean` | `def` / `theorem` | Exact on `Ring.nonZeroZeroDivisors (Fin n → F)` | Standard Lean axioms | Includes `quotientP_two_four`, `quotientP_three_four` |
| Lemma 4.2 (`\label{lem: entry of WP}`, L383–398) | `walkPolyCoeff`, `walkMatrix_quotientP_apply`, `walkMatrix_quotientPReal_apply` | `ZeroDivisorQuotient.lean` | `theorem` | Exact 0-based translation of $(i, k)$-entry | Standard Lean axioms | — |
| Theorem 4.3 (`\label{thm:P-rank}`, L476–477) | `ncard_mainEigenvalues_zeroDivisorGraph` | `ZeroDivisorQuotient.lean` | `theorem` | Exact (`mainEigenvalues.ncard = n - 1`) | Standard Lean axioms | Via $W(P) = V D U$ factorization |
| Corollary 4.4 (Section 4, L665–673) | `det_walkMatrix_quotientP`, `det_walkMatrix_quotientP_ne_zero` | `ZeroDivisorQuotient.lean` | `theorem` | Exact product formula for $\det(W(P[m, n]))$ | Standard Lean axioms | — |
| Corollary 4.5 (`\label{cor:main eigenvalues of ZDG are eigenvalue of P}`, L678–680) | `mainEigenvalues_zeroDivisorGraph_eq_charpoly_roots`, `det_quotientP_ne_zero` | `ZeroDivisorQuotient.lean` | `theorem` | Exact set equality + non-vanishing | Standard Lean axioms | — |
| Section 5 $\Gamma'(R_n)$ & Definition 5.1 $Q[m, n]$ (L690–730) | `leftBipartiteSet`, `rightBipartiteSet`, `bipartiteZeroDivisorSubgraph`, `isBipartite_bipartiteZeroDivisorSubgraph`, `card_bipartiteVertexSet`, `quotientQ`, `isEquitablePartition_bipartiteZeroCoordPartition` | `BipartiteSubgraph.lean` | `def` / `theorem` | Exact induced subgraph on $X_{*0} \cup X_{0*}$ | Standard Lean axioms | Includes `quotientQ_two_four`, `quotientQ_three_four` |
| Lemma 5.2 (`\label{lem: entry of WQ}`, L743–749) | `walkMatrix_quotientQ_apply`, `walkMatrix_quotientQReal_apply` | `BipartiteSubgraph.lean` | `theorem` | Exact 0-based translation of $(i, k)$-entry | Standard Lean axioms | — |
| Theorem 5.3 (`\label{thm:Q-rank}`, L790–792) | `ncard_mainEigenvalues_bipartiteZeroDivisorSubgraph` | `BipartiteSubgraph.lean` | `theorem` | Exact (`mainEigenvalues.ncard = n - 1`) | Standard Lean axioms | Via $W(Q) = V D$ factorization |
| Corollary 5.4 (Section 5, L841–850) | `det_walkMatrix_quotientQ`, `det_walkMatrix_quotientQ_ne_zero` | `BipartiteSubgraph.lean` | `theorem` | Exact product formula for $\det(W(Q[m, n]))$ | Standard Lean axioms | — |
| Corollary 5.5 (`\label{mainQcor}`, L854–856) | `mainEigenvalues_bipartiteZeroDivisorSubgraph_eq_charpoly_roots`, `det_quotientQ_ne_zero` | `BipartiteSubgraph.lean` | `theorem` | Exact set equality + non-vanishing | Standard Lean axioms | — |
| Corollary 5.6 (`\label{non-main}`, L859–861) | `nonMainEigenvalues_zeroDivisorGraph_eq_neg_mainEigenvalues_bipartite` | `MainSpectrumFamilies.lean` | `theorem` | Exact set identity for all finite fields $F$, $n \ge 2$ | Standard Lean axioms | — |
| Theorem 5.7 & Infinite Family Remark (L101, L146, L865–868, L1072–1074) | `connected_zeroDivisorGraph_pi`, `connected_bipartiteZeroDivisorSubgraph`, `ncard_mainEigenvalues_prime_pow_family`, `infinite_family_mainEigenvalues` | `MainSpectrumFamilies.lean` | `theorem` | Exact on `GaloisField p k` and `ZMod p` for all $s \ge 1$ | Standard Lean axioms | Arbitrarily large connected graphs with $s$ main eigenvalues |
| Section 5 Illustration & Figure 5.1 (`\label{fig:Z24}`, L872–1068) | `walkMatrix_quotientP_two_four`, `walkMatrix_quotientQ_two_four`, `det_walkMatrix_quotientP_two_four`, `det_walkMatrix_quotientQ_two_four`, `card_vertices_zeroDivisorGraph_zmod2_fin4`, `card_edges_zeroDivisorGraph_zmod2_fin4`, `card_vertices_bipartite_zmod2_fin4`, `card_edges_bipartite_zmod2_fin4`, `mainEigenvalues_zeroDivisorGraph_zmod2_fin4`, `mainEigenvalues_bipartiteZeroDivisorSubgraph_zmod2_fin4` | `MainSpectrumFamilies.lean` | `theorem` | Exact on `Fin 4 → ZMod 2` | Standard Lean axioms | Vertex counts 14 & 8, edge counts 25 & 9, $\det W = -12, -1$, radical main spectra |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2604_26603'
lake exe axioms --module 'Papers.arxiv_2604_26603'
```
