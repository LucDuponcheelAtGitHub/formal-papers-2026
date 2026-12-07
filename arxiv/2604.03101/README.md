# Spectral Properties of Zero-Divisor Graphs of Truncated Polynomial Rings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bilal Ahmad Rather, *Spectral Properties of Zero-Divisor Graphs of
Truncated Polynomial Rings* (`arXiv:2604.03101v1`).

## Formalization Notes

The notes below record verified discrepancies in the compiled source
`Adjacency_spectra_of_zero_div_graphs_genral_case.tex`
(`arXiv:2604.03101v1`), together with machine-checked counterexamples on genuine carriers
satisfying all standing hypotheses of the paper (`Papers/arxiv_2604_03101/Errata.lean` and
`Papers/arxiv_2604_03101/EvenSpectra.lean`) and the corresponding sharp amended theorems.

### 1. Theorem 2.1 (`\label{even case}`, item 4, L160): Diameter and girth at $b = 1$

- **Compiled statement (`arXiv:2604.03101v1`, L154–162)**: For every prime $p$ and
  $b \in \mathbb{N}$ ($b \ge 1$), item 4 states that the diameter of
  $\Gamma(\mathbb{Z}_p[x]/\langle x^{2b}\rangle)$ is $2$ and its girth is $3$.
- **Note**: As noted in the paper's own proof (L266), when $b = 1$ ($c = 2$),
  $\Gamma(\mathbb{Z}_p[x]/\langle x^2\rangle) \cong K_{p - 1}$. Consequently:
  - for every prime $p$, the diameter is $0$ when $p = 2$ and $1$ when $p \ge 3$ (so diameter $2$
    holds if and only if $b \ge 2$);
  - for $p \in \{2, 3\}$, the graph $K_{p - 1}$ is acyclic (extended girth $\infty$, natural girth
    $0$ in Mathlib), so girth $3$ holds if and only if $b \ge 2$ or $p \ge 5$.
- **Lean counterexamples** (`Papers/arxiv_2604_03101/Errata.lean`):
  `erratum_even_diam_two_two`, `erratum_even_diam_three_two`, `erratum_even_diam_one_of_prime`,
  `erratum_even_girth_two_two`, `erratum_even_egirth_two_two`, `erratum_even_girth_three_two`,
  `erratum_even_egirth_three_two`.
- **Amended theorems** (`Papers/arxiv_2604_03101/EvenStructure.lean`):
  `diam_zeroDivisorGraph_even_le_two`, `diam_zeroDivisorGraph_even_eq_two_iff`,
  `egirth_zeroDivisorGraph_even_eq_three_iff`, `girth_zeroDivisorGraph_even_eq_three_iff`.

### 2. Proof of Theorem 2.2 (`\label{spectra thm even}`, L615–624): Top row of block $B^{(21)}$

- **Compiled display (`arXiv:2604.03101v1`, L615–624)**: In the $2 \times 2$ block decomposition
  of the $(2b - 1) \times (2b - 1)$ quotient matrix $B(\alpha)$, the $b \times (b - 1)$ lower-left
  block $B^{(21)}$ (rows $i = b, \dots, 2b - 1$, columns $j = 1, \dots, b - 1$) is displayed with
  first row $(0, \dots, 0, (1 - \alpha) n_{b - 1})$.
- **Note**: For row $i = b$ and every $1 \le j \le b - 1$, one has $i + j \le 2b - 1 < 2b$,
  so the entire top row ($i = b$) of $B^{(21)}$ is identically zero (matching both the entrywise
  formula in the statement of Theorem 2.2 and the explicit $5 \times 5$ matrix of Example 2.3 at
  L700). The printed last entry $(1 - \alpha) n_{b - 1}$ is nonzero whenever $b \ge 2$ and
  $\alpha \ne 1$.
- **Lean counterexamples** (`Papers/arxiv_2604_03101/Errata.lean`):
  `erratum_even_block21_top_row_ne`, `erratum_even_block21_top_row_two_three`.
- **Amended theorems** (`Papers/arxiv_2604_03101/EvenSpectra.lean`):
  `TruncatedPoly.convexAdjQuotientMatrix_even_block21_row_zero` and
  `TruncatedPoly.reindex_convexAdjQuotientMatrix_even_fromBlocks`.

### 3. Theorem 3.1 (`\label{odd case}`, item 4, L1136): Girth at $(p, b) = (2, 1)$

- **Compiled statement (`arXiv:2604.03101v1`, L1126–1138)**: For every prime $p$ and integer
  $b \ge 1$, item 4 states that the diameter of $\Gamma(\mathbb{Z}_p[x]/\langle x^{2b+1}\rangle)$
  is $2$ and its girth is $3$.
- **Note**: While diameter $2$ holds for all primes $p$ and all $b \ge 1$, the proof
  (L1235) notes that at $(p, b) = (2, 1)$ ($c = 3$),
  $\Gamma(\mathbb{Z}_2[x]/\langle x^3\rangle) \cong P_3$ is a tree (acyclic, extended girth
  $\infty$, natural girth $0$). Thus girth $3$ holds if and only if $\neg (b = 1 \wedge p = 2)$.
- **Lean counterexamples** (`Papers/arxiv_2604_03101/Errata.lean`):
  `erratum_odd_girth_two_three`, `erratum_odd_egirth_two_three` (via the explicit isomorphism
  `zeroDivisorGraphTwoThreeIsoPathGraphThree` in `OddStructure.lean`).
- **Amended theorems** (`Papers/arxiv_2604_03101/OddStructure.lean`):
  `isAcyclic_zeroDivisorGraph_odd_iff`, `egirth_zeroDivisorGraph_odd_eq_three_iff`,
  `girth_zeroDivisorGraph_odd_eq_three_iff`.

### 4. Section 3 $b = 2$ illustration (L1256): Independence number formula $p^4 - p$

- **Compiled display (`arXiv:2604.03101v1`, L1256)**: For $b = 2$ ($R = \mathbb{Z}_p[x]/\langle x^5\rangle$),
  with $|V_1| = p^4 - p^3$ and $|V_2| = p^3 - p^2$, the independence number $|V_1| + |V_2|$ is
  written as $p^4 - p$.
- **Note**: The telescoping sum $(p^4 - p^3) + (p^3 - p^2)$ equals $p^4 - p^2$ (matching
  the general formula $p^{2b} - p^b$ of Theorem 3.1 at $b = 2$), which differs from $p^4 - p$ for
  every prime $p$ (for example, $12 \ne 14$ at $p = 2$).
- **Lean counterexamples** (`Papers/arxiv_2604_03101/Errata.lean`):
  `erratum_odd_five_indepNum_ne`, `erratum_odd_five_indepNum_two`.
- **Amended theorem** (`Papers/arxiv_2604_03101/OddStructure.lean`):
  `indepNum_zeroDivisorGraph_five`.

### 5. Lemma 4.1 (`\label{ah lemma}`, L1769): Eigenspace index reversal

- **Compiled statement (`arXiv:2604.03101v1`, L1768–1770, citing Aouchiche–Hansen 2013)**: For a
  connected graph $G$ on $n$ vertices with diameter $\le 2$ and ordered Laplacian eigenvalues
  $\lambda_1^L \ge \dots \ge \lambda_{n - 1}^L > \lambda_n^L = 0$, the closing sentence states
  that for every $i \in \{1, \dots, n - 1\}$, the eigenspaces corresponding to $\lambda_i^L$ and
  to $2n - \lambda_{n - i}^L$ coincide.
- **Note**: On $\mathbf{1}^\perp$, $\mathcal{L}(G) = 2n I - L(G)$, so an eigenvector of
  $L(G)$ with eigenvalue $\lambda_i^L$ is an eigenvector of $\mathcal{L}(G)$ with eigenvalue
  $2n - \lambda_i^L$ (which is the $(n - i)$-th ordered distance Laplacian eigenvalue
  $\partial_{n - i}^L$), rather than $2n - \lambda_{n - i}^L$ ($\partial_i^L$). On the connected
  diameter-$2$ graph $P_3 \cong \Gamma(\mathbb{Z}_2[x]/\langle x^3\rangle)$ ($n = 3$,
  $\lambda_1^L = 3$, $\lambda_2^L = 1$), the $i = 1$ Laplacian eigenspace $\ker(L - 3I)$ is
  spanned by $(1, -2, 1)^\top$, whereas $\ker(\mathcal{L} - 5I) = \ker(L - I)$ is spanned by
  $(1, 0, -1)^\top$.
- **Lean counterexamples** (`Papers/arxiv_2604_03101/Errata.lean` and
  `PaperLib/Combinatorics/DistanceSpectrum/DiameterTwo.lean`):
  `erratum_ah_lemma_eigenspace_pathGraph_three` and
  `erratum_ah_lemma_eigenspace_zeroDivisorGraph_two_three`.
- **Amended theorems** (`PaperLib/Combinatorics/DistanceSpectrum/DiameterTwo.lean` and
  `Papers/arxiv_2604_03101/DistanceLaplacian.lean`):
  `SimpleGraph.Connected.lapEigenspace_eigenvalues₀_eq_distLapEigenspace_of_diam_le_two` and
  `aouchiche_hansen_diam_le_two`.

### 6. Section 4 even distance Laplacian displays (L1787–1807): Spurious $\{2p^{2b-1} - 2\}$ entry

- **Compiled displays (`arXiv:2604.03101v1`, L1787–1807)**: Applying Lemma 4.1 to the even-exponent
  Laplacian spectrum, the displayed multiset retains both $\{0\}$ and $\{2n - 0\} = \{2p^{2b-1} - 2\}$
  alongside the $n - 1$ eigenvalues $2p^{2b-1} - p^i - 1$ (counted with multiplicity).
- **Note**: For every prime $p$ and every $b \ge 1$, this printed multiset has cardinality
  $n + 1 = p^{2b-1}$ (one more than the number of vertices $n = p^{2b-1} - 1$), and $2n$ never
  lies in $\sigma(\mathcal{L}(\Gamma(R)))$ because every nonzero Laplacian eigenvalue is strictly
  positive.
- **Lean counterexamples** (`Papers/arxiv_2604_03101/Errata.lean`):
  `erratum_printedEvenDistLapSpectrum_card_ne`,
  `erratum_two_mul_pow_sub_two_not_mem_distLapSpectrum_even`,
  `erratum_printedEvenDistLapSpectrum_ne`,
  `erratum_printedEvenDistLapSpectrum_two_one`,
  `erratum_printedEvenDistLapSpectrum_two_two`.
- **Amended theorem** (`Papers/arxiv_2604_03101/DistanceLaplacian.lean`):
  `distLapSpectrum_zeroDivisorGraph_even`.

### 7. Section 4 odd distance Laplacian displays (L1820–1830): Omitted $\{0\}$ replaced by $\{2p^{2b} - 2\}$

- **Compiled displays (`arXiv:2604.03101v1`, L1820–1830)**: Applying Lemma 4.1 to the odd-exponent
  Laplacian spectrum, the displayed multiset lists $\{2n - 0\} = \{2p^{2b} - 2\}$ in place of
  $\{0\}$.
- **Note**: For every prime $p$ and every $b \ge 1$, the distance Laplacian always has $0$
  as an eigenvalue (with eigenvector $\mathbf{1}$) and never has $2n = 2p^{2b} - 2$ as an
  eigenvalue. At $(p, b) = (2, 1)$ ($R = \mathbb{Z}_2[x]/\langle x^3\rangle$, $\Gamma(R) \cong P_3$),
  the true distance Laplacian spectrum is $\{5, 3, 0\}$, whereas the printed formula gives
  $\{6, 5, 3\}$.
- **Lean counterexamples** (`Papers/arxiv_2604_03101/Errata.lean`):
  `erratum_zero_not_mem_printedOddDistLapSpectrum`,
  `erratum_printedOddDistLapSpectrum_ne`,
  `erratum_printedOddDistLapSpectrum_two_one`.
- **Amended theorem** (`Papers/arxiv_2604_03101/DistanceLaplacian.lean`):
  `distLapSpectrum_zeroDivisorGraph_odd`.

## Source & Attribution

- **Title**: *Spectral Properties of Zero-Divisor Graphs of Truncated Polynomial Rings*
- **Author(s)**: Bilal Ahmad Rather
- **Copyright**: Copyright © 2026 Bilal Ahmad Rather (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.03101 (`arXiv:2604.03101v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, structural theorem, $A_\alpha$-spectral theorem, adjacency and signless
Laplacian corollary, Laplacian integrality theorem, distance Laplacian theorem, and worked example
in `Adjacency_spectra_of_zero_div_graphs_genral_case.tex`
(`arXiv:2604.03101v1`) is formalized **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms and zero conditional conjecture assumptions.

All paper-specific declarations live inside `namespace Papers.arxiv_2604_03101` (with nested
`TruncatedPoly` namespace) and are stated directly on canonical carriers:
- the quotient ring `(ZMod p)[X] ⧸ Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}`
  (abbreviated `TruncatedPoly p c`);
- `SimpleGraph.zeroDivisorGraph` on `Ring.nonZeroZeroDivisors`;
- `SimpleGraph.adjMatrix`, `SimpleGraph.lapMatrix`, `SimpleGraph.signlessLapMatrix`,
  `SimpleGraph.convexAdjMatrix`, `SimpleGraph.convexAdjSpectrum`, `SimpleGraph.distanceMatrix`,
  `SimpleGraph.distLapMatrix`, `SimpleGraph.lapSpectrum`, `SimpleGraph.signlessLapSpectrum`,
  `SimpleGraph.distLapSpectrum`, `SimpleGraph.IsLaplacianIntegral`, and
  `SimpleGraph.IsDistLapIntegral`.

Shifted block-equitable characteristic-polynomial factorization is reused from
`PaperLib.LinearAlgebra.Matrix.EquitablePartition` (`Matrix.charpoly_shiftedBlockEquitableMatrix`),
and the Aouchiche–Hansen diameter-$\le 2$ distance Laplacian spectral theory (cited as Lemma 4.1)
is proved under standard Lean axioms in the reusable library module
`PaperLib.Combinatorics.DistanceSpectrum.DiameterTwo`.

Seven statement and display discrepancies in `arXiv:2604.03101v1` (boundary diameter/girth cases
at $b = 1$, the lower-left block $B^{(21)}$ proof display, the $b = 2$ independence-number sum,
the Aouchiche–Hansen eigenspace index reversal, and the zero-eigenvalue term in the Section 4
distance Laplacian displays) are documented with compiling counterexamples and sharp repaired
statements in `## Formalization Notes`.

## Section-to-Module Map

| Paper section / item | Module | Main declarations (`Papers.arxiv_2604_03101`) |
|:--- |:--- |:--- |
| §2 opening: local Artinian PIR $\mathbb{Z}_p[x]/\langle x^c\rangle$ & minimal-degree strata | `TruncatedPolyRing.lean` | `TruncatedPoly`, `truncatedPolyEquivPi`, `isLocalRing_truncatedPoly`, `isArtinianRing_truncatedPoly`, `isPrincipalIdealRing_truncatedPoly`, `maximalIdeal_truncatedPoly_eq_span_X`, `maximalIdeal_truncatedPoly_pow_eq_bot`, `truncatedPolyResidueFieldEquiv`, `not_isReduced_truncatedPoly`, `TruncatedPoly.minDeg`, `TruncatedPoly.minDegStratum`, `TruncatedPoly.zeroDivisorGraph_adj_iff_minDeg`, `TruncatedPoly.degree_of_mem_minDegStratum`, `zeroDivisorGraph_truncatedPoly_connected`, `zeroDivisorGraph_truncatedPoly_diam_le_two`, `zeroDivisorGraph_truncatedPoly_dominationNumber` |
| Theorem 2.1 & worked $b = 3$, $(p, b) = (2, 3)$ examples | `EvenStructure.lean` | `card_zeroDivisorGraph_even`, `TruncatedPoly.evenLowerSet`, `TruncatedPoly.evenUpperSet`, `cliqueNum_zeroDivisorGraph_even`, `zeroDivisorGraphEvenOneIsoTop`, `diam_zeroDivisorGraph_even_eq_two_iff`, `girth_zeroDivisorGraph_even_eq_three_iff`, `card_zeroDivisorGraph_two_six`, `cliqueNum_zeroDivisorGraph_two_six` |
| Theorem 3.1 & worked $b = 2$, $(p, b) = (2, 2)$ examples | `OddStructure.lean` | `card_zeroDivisorGraph_odd`, `TruncatedPoly.oddLowerSet`, `TruncatedPoly.oddUpperSet`, `cliqueNum_zeroDivisorGraph_odd`, `indepNum_zeroDivisorGraph_odd`, `dominationNumber_zeroDivisorGraph_odd`, `diam_zeroDivisorGraph_odd`, `zeroDivisorGraphTwoThreeIsoPathGraphThree`, `girth_zeroDivisorGraph_odd_eq_three_iff`, `card_zeroDivisorGraph_two_five` |
| Equitable quotient matrices $D^\ast, Q, B(\alpha), \overline{L}$ & explicit eigenvectors $v^{(k)}, w^{(k)}$ | `QuotientMatrices.lean` | `TruncatedPoly.degQuotientMatrix`, `TruncatedPoly.adjQuotientMatrix`, `TruncatedPoly.convexAdjQuotientMatrix`, `TruncatedPoly.signlessLapQuotientMatrix`, `TruncatedPoly.lapQuotientMatrix`, `TruncatedPoly.lapQuotientMatrix_mulVec_lowerEigvec`, `TruncatedPoly.lapQuotientMatrix_mulVec_upperEigvec`, `TruncatedPoly.charpoly_lapQuotientMatrix`, `TruncatedPoly.convexAdjQuotientMatrix_two_six`, `TruncatedPoly.convexAdjQuotientMatrix_two_five` |
| Unified $W_i \oplus U_0$ spectral decomposition & Laplacian integrality for all $c \in \mathbb{N}$ | `TruncatedSpectra.lean` | `TruncatedPoly.stratumZeroSumSubspace`, `TruncatedPoly.convexAdjMatrix_mulVec_of_mem_stratumZeroSumSubspace`, `TruncatedPoly.stratumConstSubspace`, `TruncatedPoly.convexAdjMatrix_mulVec_of_mem_stratumConstSubspace`, `convexAdjCharpoly_zeroDivisorGraph_truncatedPoly`, `convexAdjSpectrum_zeroDivisorGraph_truncatedPoly`, `spectrumMultiset_zeroDivisorGraph_truncatedPoly`, `signlessLapSpectrum_zeroDivisorGraph_truncatedPoly`, `lapSpectrum_zeroDivisorGraph_truncatedPoly`, `isLaplacianIntegral_zeroDivisorGraph_truncatedPoly` |
| Theorem 2.2, Example 2.3, Corollary 2.4, Corollary 2.5 | `EvenSpectra.lean` | `convexAdjCharpoly_zeroDivisorGraph_even`, `convexAdjSpectrum_zeroDivisorGraph_even`, `TruncatedPoly.reindex_convexAdjQuotientMatrix_even_fromBlocks`, `convexAdjSpectrum_zeroDivisorGraph_two_six`, `spectrumMultiset_zeroDivisorGraph_even`, `signlessLapSpectrum_zeroDivisorGraph_even`, `lapSpectrum_zeroDivisorGraph_even`, `isLaplacianIntegral_zeroDivisorGraph_even` |
| Theorem 3.2, Example 3.3, Corollary 3.4, Corollary 3.5 | `OddSpectra.lean` | `convexAdjCharpoly_zeroDivisorGraph_odd`, `convexAdjSpectrum_zeroDivisorGraph_odd`, `convexAdjSpectrum_zeroDivisorGraph_two_five`, `spectrumMultiset_zeroDivisorGraph_odd`, `signlessLapSpectrum_zeroDivisorGraph_odd`, `lapSpectrum_zeroDivisorGraph_odd`, `isLaplacianIntegral_zeroDivisorGraph_odd` |
| Section 4 (`Comments`): Lemma 4.1, even/odd distance Laplacian spectra, Corollary 4.2 | `DistanceLaplacian.lean` | `aouchiche_hansen_diam_le_two`, `distLapSpectrum_zeroDivisorGraph_truncatedPoly`, `distLapSpectrum_zeroDivisorGraph_even`, `distLapSpectrum_zeroDivisorGraph_odd`, `isDistLapIntegral_zeroDivisorGraph_truncatedPoly`, `isDistLapIntegral_zeroDivisorGraph_even`, `isDistLapIntegral_zeroDivisorGraph_odd` |
| Compiled-source discrepancy counterexamples | `Errata.lean` | `erratum_even_diam_two_two`, `erratum_even_diam_three_two`, `erratum_even_girth_two_two`, `erratum_even_girth_three_two`, `erratum_even_block21_top_row_ne`, `erratum_odd_girth_two_three`, `erratum_odd_five_indepNum_ne`, `erratum_ah_lemma_eigenspace_pathGraph_three`, `erratum_ah_lemma_eigenspace_zeroDivisorGraph_two_three`, `erratum_printedEvenDistLapSpectrum_ne`, `erratum_printedOddDistLapSpectrum_ne` |
