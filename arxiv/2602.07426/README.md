# Formalization of *"Maximally probable tree topologies with $r$-furcation"* (`arXiv:2602.07426`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emily H. Dickey and Noah A. Rosenberg, *"Maximally probable tree
topologies with $r$-furcation"* (`arXiv:2602.07426`, `appendix_paper.tex`).

## Source & Attribution

- **Title**: *Maximally probable tree topologies with $r$-furcation*
- **Author(s)**: Emily H. Dickey, Noah A. Rosenberg
- **Copyright**: Copyright © 2026 Emily H. Dickey, Noah A. Rosenberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.07426 (`arXiv:2602.07426v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Axioms**: Every theorem and counterexample in `Papers.arxiv_2602_07426` builds with zero
  `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  Glassey–Karp's majorization lemma (`weighted_hu_majorization` / Lemma 18) and the
  Harding–Hammersley–Grimmett characterization (`thm_hammersley` / Theorem 1) are proved directly
  from first principles.
- **Compiled Results Formalized**:
  - Section 2–3 definitions, labeled history recursive formula (`Eq. 3.6`), Proposition 2
    (`prop_explicit_num_LH`), and log-sum minimization equivalence (`eq:min`).
  - Section 4 majorization foundations on canonical `TauCeti` / `PaperLib` carriers (`Definitions 3–7`,
    `Proposition 5`, repaired `Lemma 8`, and `Lemma 9`), including counterexamples to the omitted
    hypotheses of Lemma 8.
  - Section 5 $r$-merge operator, normal sequences (`Definition 10`, `Lemma 11`), base-$r$
    decomposition (`Lemma 12`, `Lemma 13`), Huffman trees (`IsHTree`, `Lemma 14`, `Corollary 15`,
    `Lemma 16`), and repaired recursive characterization (`Proposition 17`), plus Figures 1 and 2.
  - Section 6 weighted trees, real-weight Huffman equivalence, Glassey–Karp majorization (`Lemma 18`),
    and the main theorem for $r$-furcating maximally probable trees (`Theorem 19`, `thm_r_furcating_max_shape`),
    repaired using `Int.ceil` in `s`, together with the specialization to `r = 2` (`Theorem 1`,
    `thm_hammersley`, `thm_hammersley_labeled`, `n = 1, 2` base cases, and `n = 3..16` splits).
  - Section 7 tie-permitting labeled histories (`SimultaneityConjecturePart1`,
    `SimultaneityConjecturePart2`, `SimultaneityConjecture` for open `Conjecture 20`,
    `conj:max_r_sim`), unconditional proof that part `(ii)` implies part `(i)`
    (`simultaneity_part2_implies_part1`), non-uniqueness families `T₁(r, k)` and `T₂(r, k)` with
    Figure 3 (`fig3_nonUnique_23_3_witness`) and the $k \ge 4$ count correction, verified base
    values and totals of Table 1 (`table1_base_values_r3`), and arithmetic `Total`-row checks for
    `n = 19..29` (`table1_printed_totals_erratum`). Conjecture 20 itself is an open mathematical
    conjecture represented as `Prop` predicates rather than proved; computational rows of Table 1
    beyond `n = 9` are not individually enumerated by tactic brute force.

## Module Overview

- `Papers/arxiv-2602.07426.lean`: top-level module importing all submodules below.
- [`Trees.lean`](Papers/arxiv_2602_07426/Trees.lean): `PlanarLabeledTree`, `PlanarTree`, `SameTopology`, `UnlabeledTopology`,
  `LabeledTopology`, `leafCount`, `internalCount`, `fullySymmetricTree`, `internalLeafCounts`, `sumLogSubOne`.
- [`LabeledHistories.lean`](Papers/arxiv_2602_07426/LabeledHistories.lean): `LabeledHistory`, `numLabeledHistories`,
  `prop_explicit_num_LH`, `numLabeledHistories_lt_iff_sumLogSubOne_gt`, and concrete `r = 2, 3`
  labeled-history witnesses.
- [`Majorization.lean`](Papers/arxiv_2602_07426/Majorization.lean): `IsStrictSchurConvexOn`, `strictSchurConvexOn_sum`,
  `ListWeakSupermajorizedBy`, repaired Lemma 8 theorems, `sum_log_sub_one_lt_of_listWeakSupermajorizedBy`,
  and Lemma 8 counterexamples.
- [`MergeOperator.lean`](Papers/arxiv_2602_07426/MergeOperator.lean): `mergeStep`, `mergeIter`, `IsNormalSeq`,
  `normalSeq_replicate_one`, `IsNormalSeq.mergeStep`, `existsUnique_decomp`,
  `mergeStep_eq_pow_succ_imp`, and pointwise monotonicity lemmas.
- [`Huffman.lean`](Papers/arxiv_2602_07426/Huffman.lean): `HuffmanStep`, `HuffmanSteps`, `IsHTree`,
  `huffmanSteps_pow_eq_fullySymmetricTree`, `isHTree_pow_eq_fullySymmetricTree`,
  `isHTree_uniform_unique`, `hTreeShape`, `hTreeShape_recurrence`.
- [`WeightedTrees.lean`](Papers/arxiv_2602_07426/WeightedTrees.lean): `WeightedTopology`, `WeightedTopology.weightSeq`,
  `UnlabeledTopology.weightSeq`, `WeightedHuffmanStep`, `IsWeightedHTree`, `IsHTreeReal`,
  `isHTree_iff_isHTreeReal`, `exists_weightedHTree`.
- [`HuMajorizationForward.lean`](Papers/arxiv_2602_07426/HuMajorizationForward.lean): `PlanarLabeledTree.leafDepths`,
  `PlanarLabeledTree.weightedPathLength`, `weighted_hu_majorization_forward`.
- [`HuMajorization.lean`](Papers/arxiv_2602_07426/HuMajorization.lean): `weighted_hu_majorization_backward`,
  `weighted_hu_majorization`, `hu_majorization`, `hu_majorization_uniform`,
  `fig1_huffman_witness`, `fig2_distinct_htrees_witness`.
- [`Simultaneity.lean`](Papers/arxiv_2602_07426/Simultaneity.lean): `TieLabeledHistory`, `numTieLabeledHistoriesZ`,
  `numTotalTieLabeledHistories`, `SimultaneityConjecture`,
  `simultaneity_part2_implies_part1_of_strictMax`, `nonUniqueTree1`, `nonUniqueTree2`,
  `fig3_nonUnique_23_3_witness`, `erratum_nonUniqueTree_four_le_k`, `table1_base_values_r3`.
- [`MainTheorem.lean`](Papers/arxiv_2602_07426/MainTheorem.lean): `IsMaxProbableUnlabeled`,
  `hTreeShape_maximizes_numLabeledHistories`, `ceil_decomp_s_eq`, `thm_r_furcating_max_shape`,
  `floor_decomp_lt_s_of_b_pos`, `thm19_floor_formula_counterexample`, `hammersleySplit`,
  `thm_hammersley`, `thm_hammersley_labeled`, `hammersley_base_cases`,
  `hammersleySplit_values_3_to_16`, `simultaneity_part2_implies_part1`,
  `table1_printed_totals_erratum`, `witness_hTreeShape_max_examples`.

## Formalization Notes

Four mathematical statement discrepancies between `appendix_paper.tex` and the formal statements
are verified and resolved in this repository (see [Formalization Notes](#formalization-notes) for full details):

1. **Lemma 8 (`appendix_paper.tex:176-179`)**: omits convexity and symmetry of $\mathcal{A}$ (`←`)
   and permutation-invariance of $\phi$ (`→`); counterexamples in
   `Papers.arxiv_2602_07426.lemma8_backward_counterexample_nonconvex_nonsymmetric` and
   `Papers.arxiv_2602_07426.lemma8_forward_counterexample_nonperm_invariant`.
2. **Remark / Proposition 17 / Theorem 19 (`appendix_paper.tex:307, 376, 423`)**: prints
   `s = ⌊(r^{p+1}-n)/(r^p-r^{p-1})⌋` instead of ceiling `⌈·⌉`; discrepancy and counterexample at
   `r = 2, n = 5` proved in `Papers.arxiv_2602_07426.floor_decomp_lt_s_of_b_pos` and
   `Papers.arxiv_2602_07426.thm19_floor_formula_counterexample`, and repaired in
   `Papers.arxiv_2602_07426.thm_r_furcating_max_shape`.
3. **Section 7 non-uniqueness families `T₁, T₂` (`appendix_paper.tex:492-494`)**: the common
   tie-permitting history count equals `1` at `k = 3`, but exceeds `1` for every `r ≥ 3, k ≥ 4`
   (e.g. `4` at `r = 3, k = 4`), proved in `Papers.arxiv_2602_07426.erratum_nonUniqueTree_k4_r3`
   and `Papers.arxiv_2602_07426.erratum_nonUniqueTree_four_le_k`.
4. **Table 1 base entries and `Total` row (`appendix_paper.tex:505-520`)**: for `r = 3` and
   `n = 3, 5, 7, 9`, the true counts are `E(U₃*, 1) = 1`, `E(U₅*, 1) = 0, E(U₅*, 2) = 1`,
   `E(U₇*, 1) = 0`, `E(U₉*, 1) = 0, E(U₉*, 2) = 1`, with true `Total`s `1, 1, 3, 13` (vs printed
   `1, 1, 4, 19`), verified in `Papers.arxiv_2602_07426.table1_base_values_r3`; additionally,
   for `n ∈ {19, 21, 23, 25, 27, 29}`, the printed `Total` entries (`37,029`, `356,733`,
   `1,738,361`, `17,617,292`, `210,188,713`, `1,545,806,523`) disagree with the printed `z`-row
   sums (`33,339`, `323,093`, `2,244,361`, `23,773,563`, `308,682,013`, `2,160,961,243`), proved in
   `Papers.arxiv_2602_07426.table1_printed_totals_erratum`.

Source formalized: Emily H. Dickey and Noah A. Rosenberg, *"Maximally probable tree topologies with
$r$-furcation"*, `arXiv:2602.07426` (`appendix_paper.tex`).

This note records mathematical statement discrepancies identified between the compiled LaTeX
manuscript and the formal definitions, together with the verified Lean 4 counterexamples (all
proved under standard Lean axioms) and repaired formalizations in `Papers.arxiv_2602_07426`.

---

### 1. Missing Domain and Symmetry Hypotheses in Lemma 8 (`lemma:Schur_weakly_maj`)

- **Location**: Section 4 (`appendix_paper.tex:176-179`), citing Marshall et al. (2011), 3.A.8.a,
  p. 87.
- **Discrepancy**: Lemma 8 states that for an arbitrary subset $\mathcal{A} \subset \mathbb{R}^n$
  and an arbitrary function $\phi : \mathcal{A} \to \mathbb{R}$,
  $$\bigl(x \prec^w y \text{ on } \mathcal{A} \text{ and } x \text{ is not a permutation of } y \implies \phi(x) < \phi(y)\bigr)$$
  holds if and only if $\phi$ is strictly decreasing and strictly Schur-convex on $\mathcal{A}$.
  Two structural assumptions on $(\mathcal{A}, \phi)$ are omitted in the printed statement:
  1. The backward implication (`←`) requires $\mathcal{A}$ to be convex and permutation-symmetric.
     On a non-convex, non-symmetric two-point set $\mathcal{A} = \{(1, 2), (2, 0)\} \subset
     \mathbb{R}^2$ with $\phi(z_0, z_1) = 10$ if $z_0 = 1$ and $0$ otherwise, $\phi$ is strictly
     decreasing and (vacuously) strictly Schur-convex on $\mathcal{A}$ and $(1, 2) \prec^w (2, 0)$,
     yet $\phi(1, 2) = 10 \not< 0 = \phi(2, 0)$.
     Formal counterexample:
     `Papers.arxiv_2602_07426.lemma8_backward_counterexample_nonconvex_nonsymmetric`
     (`Papers/arxiv-2602.07426/Majorization.lean`).
  2. The forward implication (`→`) requires $\phi$ to be permutation-invariant on $\mathcal{A}$
     (since the condition $x \prec^w y$ with $x$ not a permutation of $y$ never tests pairs where
     $x$ is a permutation of $y$). Even on $\mathcal{A} = \mathbb{R}^2$, one can construct $\phi$
     satisfying strict weak-supermajorization monotonicity for all non-permutation pairs while
     violating $\phi(2, 1) \le \phi(1, 2)$ and hence failing Schur-convexity.
     Formal counterexample:
     `Papers.arxiv_2602_07426.lemma8_forward_counterexample_nonperm_invariant`
     (`Papers/arxiv-2602.07426/Majorization.lean`).
- **Repair**: The sharp formalizations
  `Papers.arxiv_2602_07426.lt_of_weaklySupermajorizedBy_of_strictAntiOn_of_isStrictSchurConvexOn`
  and `Papers.arxiv_2602_07426.weaklySupermajorizedBy_lt_iff_strictAntiOn_and_isStrictSchurConvexOn`
  explicitly add `Convex ℝ s`, `TauCeti.IsSymmetricSet s`, and `TauCeti.IsPermInvariantOn s φ`
  (all of which hold on $\mathcal{A} = \mathbb{R}_{>0}^n$ and $\phi(z) = -\sum_i \log z_i$ in Lemma 9,
  `Papers.arxiv_2602_07426.sum_log_lt_of_weaklySupermajorizedBy`).

---

### 2. Floor Instead of Ceiling for $s$ in Remark (Lemma 12), Proposition 17, and Theorem 19

- **Location**:
  - Remark following Lemma 12 (`appendix_paper.tex:307`),
  - Proposition 17 (`prop:h_tree_shape`, `appendix_paper.tex:376`),
  - Theorem 19 (`thm:r_furcating_max_shape`, `appendix_paper.tex:423`).
- **Discrepancy**: The manuscript prints
  $$s = \left\lfloor \frac{r^{p+1} - n}{r^p - r^{p-1}} \right\rfloor, \qquad b = n - [s r^{p-1} + (r - s) r^p],$$
  alongside the Lemma 12 bounds $0 \le b < r^p - r^{p-1}$. Since $n = s r^{p-1} + (r - s) r^p + b$
  implies
  $$\frac{r^{p+1} - n}{r^p - r^{p-1}} = s - \frac{b}{r^p - r^{p-1}} \in (s - 1, s],$$
  whenever $b > 0$ the floor evaluates to $s_{\mathrm{floor}} = s - 1$, yielding a strictly
  negative remainder $b_{\mathrm{floor}} = b - (r^p - r^{p-1}) < 0$.
- **Witnesses**:
  - General discrepancy lemma: `Papers.arxiv_2602_07426.floor_decomp_lt_s_of_b_pos`
    (`Papers/arxiv-2602.07426/MainTheorem.lean`).
  - Concrete counterexample ($r = 2, w = 4, n = 5, p = 2$): the floor formula produces
    $s_{\mathrm{floor}} = 1$ and remainder $-1$, whereas the unique decomposition has
    $s = \lceil (8 - 5)/(4 - 2) \rceil = 2$ and $b = 1$, giving $U_5^* = U_2^* \oplus U_3^*$ with
    $N(U_5^*) = 3 > 2 = N(U_1^* \oplus U_4^*)$. Verified in
    `Papers.arxiv_2602_07426.thm19_floor_formula_counterexample`
    (`Papers/arxiv-2602.07426/MainTheorem.lean`).
- **Repair**: Using the ceiling formula
  `Int.ceil (((r : ℝ) ^ (p + 1) - n) / ((r : ℝ) ^ p - (r : ℝ) ^ (p - 1)))`,
  `Papers.arxiv_2602_07426.ceil_decomp_s_eq`, `Papers.arxiv_2602_07426.hTreeShape_recurrence`,
  and `Papers.arxiv_2602_07426.thm_r_furcating_max_shape` establish the exact decomposition
  and recurrence across all $r \ge 2$ and $w \ge 1$.

---

### 3. Tie-Permitting History Count of $T_1(r, k)$ and $T_2(r, k)$ for $k \ge 4$

- **Location**: Section 7 (`appendix_paper.tex:492-494`).
- **Discrepancy**: Extending Figure 3 (`(r, n, z) = (3, 23, 3)`), the paper introduces two families
  of distinct $r$-furcating trees $T_1(r, k)$ and $T_2(r, k)$ ($r \ge 3, k \ge 3$) on
  $n = (r - 1) r^{k-1} + r^{k-2} + (r - 1)$ leaves at $z = k$ events, and writes that "$T_1$ and
  $T_2$ both produce 1 tie-permitting labeled history because all internal nodes lie on a
  length-$k$ path between leaves and the root."
  1. For $k = 3$ (all $r \ge 3$), the count indeed equals $1$ (`numTieLabeledHistoriesZ_nonUniqueTree_three`,
     `fig3_nonUnique_23_3_witness`).
  2. For every $r \ge 3$ and $k \ge 4$, $T_1(r, k) \neq T_2(r, k)$
     (`Papers.arxiv_2602_07426.nonUniqueTree1_ne_nonUniqueTree2`) still share the exact same
     count at $z = k$ (`Papers.arxiv_2602_07426.numTieLabeledHistoriesZ_nonUniqueTree1_eq_nonUniqueTree2`),
     but their common count strictly exceeds $1$: for example at $(r, k) = (3, 4)$ ($n = 65$ leaves,
     $z = 4$ events), both trees have $4$ tie-permitting labeled histories
     (`Papers.arxiv_2602_07426.erratum_nonUniqueTree_k4_r3`), and in general both have at least
     $2^{r - 1} > 1$ for all $r \ge 3, k \ge 4$
     (`Papers.arxiv_2602_07426.erratum_nonUniqueTree_four_le_k` in
     `Papers/arxiv-2602.07426/Simultaneity.lean`). While both trees have height $k$ (so each has a
     length-$k$ path forcing $z \ge k$), internal nodes in smaller subtrees at height $< k - 1$ are
     not locked to a unique event among $\{0, \dots, k - 2\}$.
  3. Notice also a minor typographical tuple-length slip in line 494: the displayed subtree-size
     vector for $T_2$ prints $r - 1$ copies of $r^{k-1}$ before $r^{k-1} - (r - 1)$ and
     $r^{k-2} + 2(r - 1)$ ($r + 1$ entries total), whereas $T_2$ has $r - 2$ copies of $r^{k-1}$
     together with those two subtrees (matching line 492 for $r = 3$ and summing to $n$).

---

### 4. Entries and `Total` Row in Table 1 (`tab:tri_opt`)

- **Location**: Table 1 (`appendix_paper.tex:505-520`, columns $n = 5, 7, 9$ and `Total` row at
  `appendix_paper.tex:520` for $n \in \{7, 9, 19, 21, 23, 25, 27, 29\}$).
- **Discrepancies**:
  1. **Base entries for $n = 5, 7, 9$**:
     - In row $z = 1$, Table 1 lists $1$ for $n = 5, 7, 9$. Any strictly $3$-furcating tree on
       $n \ge 5$ leaves has $w = (n - 1)/2 \ge 2$ internal nodes with the root strictly ancestral
       to every other internal node, so no tie-permitting labeled history can assign all internal
       nodes to a single event; hence $E(U_n^*, 1) = 0$ for all $n \ge 5$.
     - At $(n, z) = (5, 2)$, Table 1 lists $0$, whereas $E(U_5^*, 2) = 1$.
     - At $(n, z) = (9, 2)$, Table 1 lists $6$, whereas $U_9^*$ is the symmetric depth-$2$
       trifurcating tree whose three non-root internal nodes must all occupy event $0$ when only
       two events exist, so $E(U_9^*, 2) = 1$ (while $E(U_9^*, 3) = 6$ and $E(U_9^*, 4) = 6$).
  2. **`Total` row for $n = 7, 9$**: inheriting the erroneous $z = 1, 2$ entries, Table 1 prints
     `Total` values $4$ (at $n = 7$) and $19$ (at $n = 9$), whereas the true totals
     $\sum_{z=0}^w E(U_n^*, z)$ are $3$ and $13$ respectively (and $1$ for $n = 3, 5$).
  3. **`Total` row vs. printed `z`-row sums for $n \in \{19, 21, 23, 25, 27, 29\}$**: for each
     column $n \in \{19, 21, 23, 25, 27, 29\}$, the printed `Total` entry disagrees with the sum
     of the printed $z$-row entries above it:
     - $n = 19$: $z$-row sum $= 33{,}339 \neq 37{,}029$ (printed `Total`),
     - $n = 21$: $z$-row sum $= 323{,}093 \neq 356{,}733$ (printed `Total`),
     - $n = 23$: $z$-row sum $= 2{,}244{,}361 \neq 1{,}738{,}361$ (printed `Total`),
     - $n = 25$: $z$-row sum $= 23{,}773{,}563 \neq 17{,}617{,}292$ (printed `Total`),
     - $n = 27$: $z$-row sum $= 308{,}682{,}013 \neq 210{,}188{,}713$ (printed `Total`),
     - $n = 29$: $z$-row sum $= 2{,}160{,}961{,}243 \neq 1{,}545{,}806{,}523$ (printed `Total`).
- **Verification**:
  - Exact cell values and `numTotalTieLabeledHistories` for $r = 3$ and $n \in \{3, 5, 7, 9\}$
    ($1, 1, 3, 13$) are proved in `Papers.arxiv_2602_07426.table1_base_values_r3`
    (`Papers/arxiv-2602.07426/Simultaneity.lean`).
  - The arithmetic column-sum discrepancies for $n \in \{19, 21, 23, 25, 27, 29\}$ are proved in
    `Papers.arxiv_2602_07426.table1_printed_totals_erratum`
    (`Papers/arxiv-2602.07426/MainTheorem.lean`).

---

### 5. Minor Typographical Notes (Informational Only)

- **Definition 4 (`appendix_paper.tex:140`)**: writes "for all $x, y \in A$" after introducing
  "a set $\mathcal{A} \subset \mathbb{R}^n$".
- **Lemma 13 (`appendix_paper.tex:311`)**: writes $\sigma = M_r^i(\vec{1})$ and then states
  "if $M_r^i(\sigma)$ contains a term of the form $r^{k+1}$", intending $\sigma = M_r^i(\vec{1})$
  (since in the proof $\sigma$ is $M_r^i(\vec{1})$, obtained from earlier normal sequences by one
  or more merge steps). `Papers.arxiv_2602_07426.mergeStep_eq_pow_succ_imp` formalizes the
  single-step inverse statement on arbitrary normal sequences, and
  `Papers.arxiv_2602_07426.huffmanSteps_pow_eq_fullySymmetricTree` derives the resulting
  tree-structure consequence across iterated Huffman merge steps.
