# The Inverse Reduction Map in the Quantum Littlewood-Richardson Bijection

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Olga Azenhas, *"The inverse reduction map in the quantum Littlewood-Richardson bijection"* (`arXiv:2606.24840v2`).

## Formalization Notes

### Source Statement Notes and Repairs (`arXiv:2606.24840v2`)

In `v2` (`azenhas_reduc-6-7-26v2-replace.tex`), Corollary 1 (a) (`\label{symplecticcolumn}`, line 279) was updated to $SpT_{2n}(\varpi_1) = SST_{2n}(\varpi_1)$, and is formalized directly via `symplecticcolumn_a_one` and `symplecticcolumn_a_one_set_eq` in `Papers/arxiv_2606_24840/SymplecticColumns.lean`.

This section documents the five remaining statement or worked-example discrepancies in the compiled LaTeX source `azenhas_reduc-6-7-26v2-replace.tex` (`arXiv:2606.24840v2`), together with the compiling counterexamples and sharp amended statements in `Papers/arxiv_2606_24840/Errata.lean` (`namespace Papers.arxiv_2606_24840`).

---

### 1. Corollary 5 (1) (`\label{empty0}`, `azenhas_reduc-6-7-26v2-replace.tex` line 883)

- **Compiled source statement**: For $l \in [0, 2n]$, part (1) writes
  $$l \text{ even} \implies \mathrm{rem}(1, 2, \dots, l) = (1, 2, \dots, l) = \mathrm{red}(1, 2, \dots, l) = \emptyset.$$
- **Note**: Chaining `$=$` instead of `$\text{ and }$` asserts $(1, 2, \dots, l) = \emptyset$, which fails for every positive even $l \in [2, 2n]$ (for example, at $n = 1, l = 2$, $(1, 2) \neq \emptyset$). The two separate identities $\mathrm{rem}(1, 2, \dots, l) = (1, 2, \dots, l)$ and $\mathrm{red}(1, 2, \dots, l) = \emptyset$ hold for all even $l \in [0, 2n]$.
- **Counterexample and formalization**:
  - `erratum_empty0_one_counterexample` and `erratum_empty0_one_counterexample_family` (`Errata.lean`).
  - `erratum_empty0_one_repair` / `empty0_one` / `empty0_one_tableau` (`T.rem = List.range' 1 l ∧ T.red.1.colList = []`).

---

### 2. Worked Example after Theorem `\label{thm:noconsecutive}`, Item (3) (`azenhas_reduc-6-7-26v2-replace.tex` lines 1290–1300)

- **Compiled source statement**: For $n = 15$, $l = 18$, $t' = 6$, and $\mathbf{a}' = (2, 6, 7, 9, 14, 16) \in SpT_{30}(\varpi_6)$ ($l - t' = 12$), lines 1295–1299 write
  $$W_{l - t'} = W_{12} = \{3, 4, 11, 12, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26\} = W_{10} \cup \{25, 26\},$$
  and intersect with $\bigsqcup_{i=1}^7 [a_{i-1}, a_i]$ to list $[3, 4] \sqcup [11, 12] \sqcup [17, 18, 19, 20, 21, 22, 23, 24, 25, 26]$.
- **Note**:
  1. The printed set $W_{\text{printed}}$ has $14$ elements rather than $l - t' = 12$.
  2. In item (1), $W_{10} = \{3, 4, 11, 12, 17, 18, 19, 20, 25, 26\}$ already contains $\{25, 26\}$ and omits $\{21, 22, 23, 24\}$, so $W_{\text{printed}} \neq W_{10} \cup \{25, 26\}$.
  3. Adjoining all $14$ elements of $W_{\text{printed}}$ to $\mathbf{a}'$ yields a column of height $6 + 14 = 20 \neq 18$.
  Taking the first $l - t' = 12$ elements of $W = \{3, 4, 11, 12, 17, 18, \dots, 30\}$ stops at $24$, giving $W_{12} = \{3, 4, 11, 12, 17, 18, 19, 20, 21, 22, 23, 24\}$ and the height-$18$ column $T = (2, 3, 4, 6, 7, 9, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24) \in SST_{30}(\varpi_{18})$ with $\mathrm{red}(T) = \mathbf{a}'$.
- **Counterexample and formalization**:
  - `erratum_example_L717_three_counterexample` (`Errata.lean`).
  - `erratum_example_L717_three_repair` (`Errata.lean`) and `example_L717_3` (`InverseNoConsecutive.lean`).

---

### 3. Worked Example after Theorem `\label{lem:reductionsurj2}`, Item (3) (`azenhas_reduc-6-7-26v2-replace.tex` lines 1724–1731)

- **Compiled source statement**: For $n = 12$, $l = 16$, $t = 6$ ($t_1 = 4, t_2 = 2$, $l - t = 10$), and $\mathbf{a} = (9, 10, 11, 12)(19, 20) \in SpT_{24}(\varpi_6)$, lines 1729–1731 compute $l_1 = 4$, $l_2 = 4$, and write $l_{t+1} = l - t - 8 = 0$ and
  $$T = (1234)(9, 10, 11, 12)(13, 14, 15, 16)(19, 20) \in SST_{24}(\varpi_{16}).$$
- **Note**: Since $l - t = 16 - 6 = 10$, the trailing width is $l_{t+1} = 10 - (4 + 4) = 2 \neq 0$, so the trailing segment $(a_2 + t_2, \dots, a_2 + t_2 - 1 + l_{t+1}) = (21, 22)$ is nonempty. Omitting $(21, 22)$ leaves a column of height $14 \neq 16$ (which inhabits $SST_{24}(\varpi_{14})$ with $|\mathrm{rem}| = 8 \neq 10$). Appending $(21, 22)$ gives $T = (1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22) \in SST_{24}(\varpi_{16})$ with $\mathrm{red}(T) = \mathbf{a}$.
- **Counterexample and formalization**:
  - `erratum_example_L1145_three_counterexample` (`Errata.lean`).
  - `erratum_example_L1145_three_repair` (`Errata.lean`) and `example_L1145_three` (`InverseBlockFactors.lean`).

---

### 4. Single-Block Theorems `\label{thm:xA}` and `\label{thm:xAy}` at `t₁ = 0` (`azenhas_reduc-6-7-26v2-replace.tex` lines 1350–1404 and 1488–1588)

- **Compiled source statement**: Theorem `\label{thm:xA}` on left-word plus single-block columns $\mathbf{a} = x_1 \cdots x_{p_0} \mathbf{A}_1 \in SpT_{2n}(\varpi_{t_1 + p_0})$ (lines 1350–1401; and its two-sided extension `\label{thm:xAy}`, $\mathbf{a} = x_1 \cdots x_{p_0} \mathbf{A}_1 y_1 \cdots y_{p_1} \in SpT_{2n}(\varpi_{t_1 + p_0 + p_1})$ on lines 1488–1588) assumes $t_1 \in 2\mathbb{Z}$ and $2 \le t_1 + p_0 \le \min\{l, 2n - l\}$ (respectively $2 \le t_1 + p_0 + p_1 \le \min\{l, 2n - l\}$) without requiring $t_1 \ge 2$, and notes on line 1404: *"For $t_1 = 0$, $\mathbf{A}_1$ is empty and we recover Theorem \ref{thm:noconsecutive} with $\tilde l_1 = l - p_0$."*
- **Note**: When $t_1 = 0$, the interval $\mathbf{A}_1 = (a_1, \dots, a_1 + t_1 - 1)$ is empty, so the odd parameter $a_1 \notin 2\mathbb{Z}$ does not appear in $\mathbf{a}$. Consequently, neither the lower bound $a_1 \ge t_1 + 2p_0 + 1$ nor the $a_1$-dependent formulas $\tilde l_1 = \min\{a_1 - t_1 - 2p_0 - 1, \dots\}$ and $y_0 = a_1 + t_1 - 1$ hold at $t_1 = 0$: for $n = 4, l = 4, t_1 = 0, p_0 = 2$ and $\mathbf{a} = (4, 6) \in SpT_8(\varpi_2)$, choosing $a_1 = 1$ violates $a_1 \ge 5$, while choosing $a_1 = 5$ gives $\tilde l_1 = 0 \neq 2 = l - p_0$ and unsorted $(4, 6, 5, 6) \notin SST_8(\varpi_4)$ (and similarly for $p_0 = 1, p_1 = 1, x_1 = 4, y_1 = 6$, where $a_1 = 1$ violates $a_1 \ge 3$ and $a_1 = 3$ gives unsorted $(4, 3, 4, 6)$). Restricting the block formulas to nonempty blocks $t_1 \ge 2$ (matching `\eqref{generalsymplecticdecompose}` in `\label{thm:symplecticdecomposition}`) and stating the $t_1 = 0$ case separately with $\tilde l_1 = l - p_0$ (respectively $l - (p_0 + p_1)$) resolves this boundary case cleanly.
- **Counterexample and formalization**:
  - `erratum_single_block_t_zero_left_counterexample` and `erratum_single_block_t_zero_two_sided_counterexample` (`Errata.lean`).
  - `erratum_single_block_t_zero_repair` (`Errata.lean`), together with `thm_left_word_single_block` / `thm_xA` + `cor_left_word_empty_block` and `thm_two_sided_single_block` / `thm_xAy` + `cor_two_sided_empty_block` (`InverseSingleBlock.lean`).

---

### 5. Post-Block Upper Endpoints in Theorem `\label{thm:intervals}` (`azenhas_reduc-6-7-26v2-replace.tex` lines 1964–1967)

- **Compiled source statement**: In the general $k$-block formula of Theorem `\label{thm:intervals}` (formerly `\label{thm:reductionfactos}`), lines 1964–1967 write the inserted segment of width $l_{j+1}$ immediately following $\mathbf{A}_j = (a_j, \dots, a_j + t_j - 1)$ as
  $$(a_j + 1 + t_j - 1, \dots, a_j + 1 + t_j - 1 + l_{j+1})$$
  for $j = 1, \dots, k - 1$, and $(a_k + 1 + t_k - 1, \dots, a_k + 1 + t_k - 1 + l_{t+1})$ for $j = k$.
- **Note**: Because $a_j + 1 + t_j - 1 = a_j + t_j$, the right endpoint $a_j + 1 + t_j - 1 + l_{j+1} = a_j + t_j + l_{j+1}$ exceeds the intended upper endpoint $a_j + t_j - 1 + l_{j+1}$ (used in Lemma `lem:reductionsurj` line 1314, Theorem `lem:reductionsurj2` line 1638, and Theorem `thm:reductiexp` lines 2255 and 2303) by $1$, producing $l_{j+1} + 1$ entries whenever $l_{j+1} > 0$. For example, on $\mathbf{a} = (9, 10)(17, 18, 19, 20) \in SpT_{24}(\varpi_6)$ at $n = 12, l = 16$ ($l_1 = 6, l_2 = 2, l_{t+1} = 2$), the literal intervals $[11, 13]$ and $[21, 23]$ give a column of height $18 \neq 16$ whose reduction is $(9, 10, 13, 17, 18, 23) \neq \mathbf{a}$. Using the inclusive upper endpoint $a_j + t_j + l_{j+1} - 1$ (`List.range' (a_j + t_j) l_{j+1}`) restores exact segment length $l_{j+1}$, total height $l$, and $\mathrm{red}(T) = \mathbf{a}$.
- **Counterexample and formalization**:
  - `erratum_thm_intervals_endpoint_counterexample` (`Errata.lean`).
  - `erratum_thm_intervals_endpoint_repair` (`Errata.lean`) and `expandBlockFactors` / `thm_intervals` (`InverseBlockFactors.lean`).

## Source & Attribution

- **Title**: *The inverse reduction map in the quantum Littlewood-Richardson bijection*
- **Author(s)**: Olga Azenhas
- **Copyright**: Copyright © 2026 Olga Azenhas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24840 (`arXiv:2606.24840v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2606_24840` compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), stated directly on canonical `TauCeti.BoundedSSYT` and `Young.SymplecticTableau` carriers.

- **Section 2 (Symplectic tableaux and symplectic columns, Subsections 2.1–2.2)**:
  - Subsection 2.1 (`SymplecticColumns`): parity involution `\label{def:s}`, King's symplectic definition `\label{def:symp}`, `\label{prop:symplectic1}` (including `v2` item (4) `prop_symplectic1_four`), and `\label{symplecticcolumn}` (including `SpT_{2n}(\varpi_1) = SST_{2n}(\varpi_1)` and `v2` item (d) `symplecticcolumn_d`).
  - Subsection 2.2 (`SwappingAndFreePool`, `BlockDecompositionDefs`, `BlockDecomposition`, `SymplecticDecomposition`): fixed intervals, parity-swapping equivalence (`\label{lem:swapping}`, `\eqref{numbers:u}`–`\eqref{numbers:v}`), fixed-interval symplectic criterion, maximal intervals, and the full bidirectional canonical decomposition and uniqueness theorem (`\label{thm:symplecticdecomposition}`, `\eqref{generalsymplecticdecompose}`).
- **Section 3 (The inverse of the reduction map, Subsections 3.1–3.2)**:
  - Subsection 3.1 (`SymplecticColumns`, `ExpandingGeneral`): Watanabe's removal subword, reduction map, and the general greedy-with-cap inverse reduction map `exp` (`\eqref{exp}`) and bijection `redSigmaEquiv` inverting `TauCeti.BoundedSSYT.redSigma` for arbitrary symplectic columns (`l ≤ 2 * n`).
  - Subsection 3.2 (`ExpandingDefs`, `ExpandingLength`, `ExpandingGeneral`, `InverseNoConsecutive`, `InverseSingleBlock`, `InverseBlockFactors`, `InverseGeneralBlocks`): every compiled theorem, lemma, and worked example (`\label{thm:noconsecutive}`, `\label{ex:discussion}` (1)–(3)).
  - Includes compiling counterexamples and sharp amended statements on genuine `TauCeti.BoundedSSYT` and `Young.SymplecticTableau` carriers for the five source statement notes in `v2` (documented in `## Formalization Notes` and `Errata.lean`), together with the standing bound `l ≤ 2 * n` made explicit on `\eqref{exp}` to match Section 3.1.
- **Section 4 (Final remarks)**:
  - Formalizes Watanabe's combinatorial $R$-matrix `columnRMatrix` (`columnRMatrixEquiv`), the column decomposition operators ($\bigvee, \bigwedge, K, K^{-1}, \pi, \pi^{-1}$), Theorem `\label{thm:composition}` (`thm_composition`, Watanabe 2025, Corollary 4.4.3), and the inverse composition identity (`thm_inv_composition`, lines 2381–2387, for $2 \le l \le 2n$). Section 1 is introductory motivation.

## Mathematical Architecture & Canonical Carriers

- **Tableaux and symplectic columns** (`PaperLib.Combinatorics.Young.SymplecticColumn`): single-column semistandard Young tableaux with entries in $\{1, \dots, 2n\}$ are represented by `TauCeti.BoundedSSYT (2 * n) (YoungDiagram.vertical l)` (whose 0-based entries correspond via `+ 1` to `BoundedSSYT.colList` and `Young.ofColList`), and symplectic tableaux by `Young.SymplecticTableau n μ` (`TauCeti.BoundedSSYT.IsKingSymplectic` / `Young.IsSymplecticCol`), together with Watanabe's parity-swapping involution `Int.paritySwap` and `Nat.paritySwap`.
- **Removal subword and reduction map** (`PaperLib.Combinatorics.Young.SymplecticRemoval`, `PaperLib.Combinatorics.Young.SymplecticColumnReduction`): Watanabe's recursive removal subword `Young.remCol` (`TauCeti.BoundedSSYT.rem`) and reduction map `Young.redCol` (`TauCeti.BoundedSSYT.red`, `TauCeti.BoundedSSYT.redSigma`), including symplecticness of `red`, fixed-point characterization, height bound `t ≤ min l (2 * n - l)` with `Even (l - t)`, and injectivity `Young.redSigma_injective`.
- **Canonical paired-block decomposition and general inverse reduction** (`Papers.arxiv_2606_24840`): every strictly increasing positive column `a` admits a unique canonical decomposition `decomposeCol a : SymplecticBlockDecomp` (`\eqref{generalsymplecticdecompose}`) into maximal odd-starting even-length paired intervals $A_j$ (`PairedBlock`) separated by unpaired words satisfying `NoOddEvenPair` (`SymplecticDecomposition`). Each paired block $A_j$ imposes an even upper capacity `blockCap j = start - 2 * prefixLen j - len - 1` on free pairs inserted to its left. Scanning `freePoolPairs n a` greedily under the cumulative cap `capAt a l` produces `expPoolPairs n l a`, `expPool n l a`, and `expCol n l a`, yielding the explicit inverse map `exp` and bijection `redSigmaEquiv` for all admissible symplectic columns, and coinciding directly with the explicit mixed-block recursive formula `reductiexpCol` of `\label{thm:reductiexp}` (`InverseGeneralBlocks`) and all specialized interval formulas of Section 3.2.
- **Combinatorial $R$-matrix and inductive composition** (`ColumnFinset`, `CombinatorialRMatrix`, `IntervalReduction`, `CompositionFinset`, `Composition`): 0-based column finset bridges, the Nakayashiki–Yamada combinatorial $R$-matrix `columnRMatrix` on single-column tableaux, interval reduction identities, and Watanabe's inductive factorization of $\mathrm{red}$ and $\mathrm{red}^{-1}$ (`thm_composition`, `thm_inv_composition`).

## Module Mapping

| Module | Source Coverage (`arXiv:2606.24840v2`) | Key Declarations (`Papers.arxiv_2606_24840`) |
|:--- |:--- |:--- |
| `SymplecticColumns.lean` | Subsections 2.1 & 3.1 (`\label{def:s}`, examples) | `def_s_int`, `isSymplectic_iff_one_based`, `prop_symplectic1_first_fail`, `prop_symplectic1_four`, `symplecticcolumn_a_one`, `symplecticcolumn_b`, `symplecticcolumn_c_suppress`, `symplecticcolumn_d`, `removal_rec_eq_full`, `minmax_parity_int`, `prop_rem_two`, `empty0_one`–`empty0_four`, `prop_redu_one`–`prop_redu_three` |
| `SwappingAndFreePool.lean` | Subsection 2.2 (`\label{lem:swapping}`, free complement pool $W = [2n] \setminus (\mathbf{a} \cup \s(\mathbf{a}))$) | `NoOddEvenPair`, `lem_swapping_tfae`, `lem_swapping_colList_tfae`, `freePool`, `freePoolPairs`, `length_freePool_eq_of_noOddEvenPair` |
| `BlockDecompositionDefs.lean` | Subsection 2.2 (`\eqref{generalsymplecticdecompose}` paired-block structures & scanner) | `pairedSet`, `PairedBlock`, `SymplecticBlockDecomp`, `decomposeCol`, `toList_decomposeCol`, `isCanonical_decomposeCol`, `noOddEvenPair_words_decomposeCol` |
| `BlockDecomposition.lean` | Subsection 2.2 (uniqueness of `\eqref{generalsymplecticdecompose}`, pool cardinalities & symplectic block bounds) | `decomposeCol_unique`, `length_freePool_eq_decomp_of_isSymplecticCol`, `block_start_ge_of_isSymplecticCol`, `block_start_ge_of_symplecticTableau` |
| `SymplecticDecomposition.lean` | Subsection 2.2 (`\label{interval}`, `\eqref{numbers:u}`–`\eqref{numbers:v}`) | `lem_interval`, `IsMaximalIntervalDecomp`, `lem_intervals`, `cor_withoutA`, `uSeq`, `vSeq`, `cor_cups`, `cor_maximalinterval_one`, `cor_maximalinterval_two`, `thm_symplecticdecomposition`, `thm_symplecticdecomposition_unique_and_partition` |
| `ExpandingDefs.lean` | Subsections 3.1 & 3.2 (block capacities `blockCap`, `capAt`, greedy pair selector & `expCol`) | `SymplecticBlockDecomp.blockCap`, `SymplecticBlockDecomp.blockCap_spec`, `capAt`, `greedyPickPairs`, `greedyPickPairs_mem_iff_lt_cap`, `expPoolPairs`, `expPool`, `expCol` |
| `ExpandingLength.lean` | Subsections 3.1 & 3.2 (interval counting on `freePool` & exact expansion length `l`) | `card_freePool_Ico_ge`, `card_freePool_Ico_block_ge`, `IsSatBlock`, `length_expPoolPairs_eq`, `length_expPool_eq`, `length_expCol_eq`, `isStrictBoundedColumn_expCol` |
| `ExpandingGeneral.lean` | Subsection 3.1 `\eqref{exp}` & general inverse reduction bijection | `remCol_expCol`, `redCol_expCol`, `expColTableau`, `exp`, `redSigma_exp`, `exp_redSigma`, `redSigma_surjective`, `redSigma_bijective`, `redSigmaEquiv`, `red_t_surjective`, `eq_expCol_of_redCol_eq` |
| `InverseNoConsecutive.lean` | Subsection 3.2 (`\label{thm:noconsecutive}`, `dropLast` transition $W'^{l-1}_{t-1}$, worked examples (1)–(3)) | `noConsecWidths`, `noConsecSegment`, `noConsecExpandCol`, `noConsecExpandTableau`, `thm_noconsecutive`, `noconsecutive_dropLast_transition`, `example_L717_1`–`example_L717_3` |
| `InverseSingleBlock.lean` | Subsection 3.2 (`\label{lem:reductionsurj}`, `\label{thm:xAy}` + `t₁ = 0` corollaries, `\label{ex:discussion}` (1)–(3), two-sided example) | `wordSegLens`, `wordExpand`, `lem_reductionsurj`, `thm_left_word_single_block`, `thm_xA`, `cor_left_word_empty_block`, `thm_two_sided_single_block`, `thm_xAy`, `cor_two_sided_empty_block`, `ex_discussion_1`–`ex_discussion_4`, `ex_1057_1` |
| `InverseBlockFactors.lean` | Subsection 3.2 (`\eqref{generalsymplecticdecompose}` realization, 2- and 3-block examples) | `decomposeCol_symplecticTableau_spec`, `general_symplectic_realization`, `factorWidth`, `expandBlockFactors`, `thm_intervals`, `lem_reductionsurj2`, `example_L1145_one`–`example_L1145_six`, `example_L1206_one`, `example_L1206_two` |
| `InverseGeneralBlocks.lean` | Subsection 3.2 (`\label{thm:reductiexp}`, `\eqref{i=0}`, `\eqref{i+1}`) | `mixedBlockCaps`, `mixedSuffixMinCap`, `mixedTildeL`, `mixedTildeL_eq_cumulative`, `mixedSegWidths`, `reductiexpPool`, `reductiexpCol`, `thm_reductiexp`, `thm_reductiexp_decomposeCol`, `example_reductiexp_mixed` |
| `ColumnFinset.lean` | Section 4 (0-based column finset bridge & Nakayashiki–Yamada greedy matchers) | `toColFinset`, `ofColFinset`, `colComplement`, `nyPickMin`, `nyRemainMin`, `nyPickMax`, `nyRemainMax`, `revFinset` |
| `CombinatorialRMatrix.lean` | Section 4 (combinatorial $R$-matrix $R$ on single-column tableaux, camel & complement identities) | `columnRMatrixFinset`, `columnRMatrixFinset_involutive`, `columnRMatrixFinset_camel`, `columnRMatrix`, `columnRMatrixEquiv`, `columnRMatrix_involutive` |
| `IntervalReduction.lean` | Section 4 (0-based parity swap, finset removal/reduction bridge & interval reduction laws) | `paritySwap0`, `remFinset`, `redFinset`, `redFinset_toColFinset`, `remFinset_union_Icc`, `redFinset_union_Icc` |
| `CompositionFinset.lean` | Section 4 (finset-level Watanabe inductive step) | `watanabePreStepFinset`, `watanabePreStepFinset_eq`, `watanabeStepFinset`, `watanabeStepFinset_eq` |
| `Composition.lean` | Section 4 (`\label{sec:final}`, `\label{thm:composition}` / Watanabe Cor. 4.4.3 & inverse composition identity) | `colSplitTop`, `colAppendTop`, `colK`, `colKInv`, `colPi`, `colPiInv`, `watanabeStep`, `thm_composition`, `watanabeInvStep`, `thm_inv_composition`, `witness_n2_l2_t0`, `witness_n2_l4_t0`, `witness_n2_l3_t1` |
| `Errata.lean` | Counterexamples and adjusted formulations for the five `v2` source statement notes | `erratum_empty0_one_counterexample`, `erratum_empty0_one_repair`, `erratum_example_L717_three_counterexample`, `erratum_example_L717_three_repair`, `erratum_example_L1145_three_counterexample`, `erratum_example_L1145_three_repair`, `erratum_single_block_t_zero_left_counterexample`, `erratum_single_block_t_zero_two_sided_counterexample`, `erratum_single_block_t_zero_repair`, `erratum_thm_intervals_endpoint_counterexample`, `erratum_thm_intervals_endpoint_repair` |
