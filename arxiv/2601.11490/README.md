# Sumset Size Races for Measurable Sets (`arXiv:2601.11490v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: Sumset size races for measurable sets
- **Author**: Melvyn B. Nathanson
- **Source**: `arXiv:2601.11490v1` (staged TeX source dated January 16, 2026:
  `Sumset_size_races_for_measurable_sets_.tex`, compiled text
  lines 1–968 through `\end{document}`)
- **Umbrella module**: `Papers.arxiv_2601_11490`
- **Namespace**: `Papers.arxiv_2601_11490`

## Source & Attribution

- **Title**: *Sumset size races for measurable sets*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2026 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.11490 (`arXiv:2601.11490v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, and solved problem in the compiled manuscript is formalized and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero extra axioms:

- All cited Section 1 background theorems—Péringuey–de Roton (Theorem 1), Kravitz (Theorem 2), and
  Fox–Kravitz–Zhang (Theorem 4)—are proved directly under standard Lean axioms (reusing
  `PaperLib.Combinatorics.Additive.SumsetRace`) alongside Nathanson's Theorem 3 (Haar measure in
  non-torsion locally compact Hausdorff abelian groups), Lemmas 1–5, and Theorem 5 (prescribed
  Lebesgue-measure differences on $\mathbb{R}$).
- Problem 2 (unlabeled in LaTeX) at the end of Section 1 (arbitrary real differences
  $\theta_{i, h} \in \mathbb{R}$) is stated via `Papers.arxiv_2601_11490.RealizesSumsetMeasureDiffs`,
  and its positive solution in the commensurable case $\theta_{i, h} = \theta_0 m_{i, h}$
  ($1 \le i \le n - 1$, $1 \le h \le H$) is proved unconditionally; the general non-commensurable
  case remains open as in the paper.
- Minor statement and proof-step discrepancies in Section 3 (notably the literal `X + Y_i` vs.
  `X ∪ Y_i` typographical slip in Lemma 4) are documented with compiling Lean counterexamples and
  repaired proofs under `## Formalization Notes` below.

## Formalization Notes

The following minor statement and proof-step discrepancies in the compiled source
`Sumset_size_races_for_measurable_sets_.tex` (`arXiv:2601.11490v1`,
lines 1–968 through `\end{document}`) were resolved with compiling standard-Lean-axioms
counterexamples and repaired proofs:

1. **Lemma 4 (`Sumset_size_races_for_measurable_sets_.tex:776–806`,
   `arXiv:2601.11490v1`) — `X + Y_i` vs. `X ∪ Y_i` and index bounds**:
   - Line 798 writes $A_i = [0, \delta] \cup (c + (X + Y_i))$ using Minkowski sum $X + Y_i$ rather
     than union $X \cup Y_i$ (whereas Lemma 2, line 540, uses $A_j = [0, \delta] \cup (c + (X \cup
     Y_j))$, and the proof of Lemma 4 on line 809 invokes Lemma 2). Under the literal $X + Y_i$
     definition, for $Y_i \subseteq [1 + \varepsilon, 2 - 2\varepsilon]$ with $\varepsilon = 1/4$,
     one has $\mathrm{diam}(Y_i) \le 1/4 < 1 - \varepsilon = 3/4$ and $\mathrm{diam}(2 Y_i) \le
     1/2 < 2 - 2\varepsilon = 3/2$. Hence $\mu(A_0) - \mu(A_1) = 2(d_0 - d_1)$ and
     $\mu(2 A_0) - \mu(2 A_1) = 8(d_0 - d_1) = 4(\mu(A_0) - \mu(A_1))$ where $d_i = \sup Y_i -
     \inf Y_i$, making it impossible for any nonempty Lebesgue-measurable sets $Y_0, Y_1 \subseteq
     [5/4, 3/2]$ to satisfy both $\mu(A_0) - \mu(A_1) = \delta$ and
     $\mu(2 A_0) - \mu(2 A_1) = \delta$.
   - Additionally, line 778 indexes $\ell_{i, j}$ for $i = 1, \dots, n - 1$, whereas line 803
     evaluates $\ell_{i+1, r} - \ell_{i, r}$ up to $i = n - 1$, requiring $\ell_{i, j}$ and
     $L_{i, H} > 0$ for all $i = 1, \dots, n$ (and line 789 takes $\delta <
     (1 - 3\varepsilon)/(2 H L_{i, H})$ for every $i = 1, \dots, n$, while line 796 writes $A_N$
     for $A_n$).
   - **Disproof & repair**: `Papers.arxiv_2601_11490.lemma4_literal_add_counterexample`
     ([ErrataCounterexamples.lean](Papers/arxiv_2601_11490/ErrataCounterexamples.lean)) instantiates $H = 2, n = 2,
     \ell_{0,1} = 1, \ell_{0,2} = 0, \ell_{1,1} = 0, \ell_{1,2} = 1, \varepsilon = 1/4,
     \delta = 1/32, c = 10$ (satisfying all standing and local hypotheses) and proves no nonempty
     Lebesgue-measurable $Y_0, Y_1 \subseteq [5/4, 3/2]$ satisfy the target formula at $h = 1, 2$
     under $A_i = [0, \delta] \cup (c + (X + Y_i))$.
     `Papers.arxiv_2601_11490.exists_measurable_sumset_diff_formula`
     ([RealMeasureRaces.lean](Papers/arxiv_2601_11490/RealMeasureRaces.lean)) repairs this by indexing $\ell$ over
     `Fin n` and defining $A_i = [0, \delta] \cup (c + (X \cup Y_i))$.

2. **Proof of Lemma 3 (`Sumset_size_races_for_measurable_sets_.tex:677`,
   `arXiv:2601.11490v1`) — endpoint placement of $I_{L_H}$**:
   - With $\delta \le (1 - 3\varepsilon)/(2 H L_H)$ (line 630) and $u_j = 1 + \varepsilon +
     2 H j \delta$ (line 655), defining $I_j = (u_j, u_j + r\delta)$ for $j = 1, \dots, L_H$ places
     $I_{L_H} = (u_{L_H}, u_{L_H} + r\delta)$ outside $[1 + \varepsilon, 2 - 2\varepsilon]$ at the
     boundary $\delta = (1 - 3\varepsilon)/(2 H L_H)$ where $u_{L_H} = 2 - 2\varepsilon$. Shifting
     to $I_j = (u_{j-1}, u_{j-1} + r\delta)$ for $j = 1, \dots, L_H$ preserves the exact statement
     of Lemma 3.
   - **Disproof & proof**: `Papers.arxiv_2601_11490.lemma3_proof_index_counterexample`
     ([ErrataCounterexamples.lean](Papers/arxiv_2601_11490/ErrataCounterexamples.lean)) verifies at $H = 2, L_H = 1, r = 1,
     \varepsilon = 1/6, \delta = 1/8$ that $(u_1, u_1 + \delta) = (5/3, 43/24) \not\subseteq
     [7/6, 5/3]$. `Papers.arxiv_2601_11490.exists_union_open_intervals_measureReal_sumsetNsmul`
     ([OpenIntervalCarving.lean](Papers/arxiv_2601_11490/OpenIntervalCarving.lean)) proves Lemma 3 unconditionally via
     $0$-indexed endpoints $u_j$.

3. **Proof of Lemma 5 (`Sumset_size_races_for_measurable_sets_.tex:882,887`,
   `arXiv:2601.11490v1`) and Proof of Theorem 5 (lines 895–896) — index bound and $L_{i, H} > 0$**:
   - Lines 882 and 887 take the maximum of $-\sum_{j=1}^{i-1} x_{j, r}$ over $i = 1, \dots, n - 1$
     rather than $i = 1, \dots, n$, omitting the full prefix sum $\sum_{j=1}^{n-1} x_{j, r}$ needed
     to ensure $\ell_{n, r} \ge 0$. Furthermore, lines 895–896 apply Lemma 5 directly before
     invoking Lemma 4, which requires $L_{i, H} = \sum_{r=1}^H \ell_{i, r} > 0$ for every $i$ (a
     minimal nonnegative solution can have $L_{i, H} = 0$, e.g., when $m_{i, h} = 0$). Adding $1$
     to each $\ell_{1, r}$ yields $\ell_{i, r} \ge 1$ and $L_{i, H} \ge H > 0$ while preserving all
     differences $\ell_{i+1, r} - \ell_{i, r}$.
   - **Disproof & proofs**: `Papers.arxiv_2601_11490.lemma5_proof_max_counterexample`
     ([ErrataCounterexamples.lean](Papers/arxiv_2601_11490/ErrataCounterexamples.lean)) exhibits $n = 2, H = 2, m_{1,1} = 0,
     m_{1,2} = -1$ producing $\ell_{1,2} = 0$ and $\ell_{2,2} = -1 < 0$ when maximizing only over
     $i = 1, \dots, n - 1$. `Papers.arxiv_2601_11490.exists_pos_upperTriangular_diff_solution`
     ([OpenIntervalCarving.lean](Papers/arxiv_2601_11490/OpenIntervalCarving.lean)) proves the existence of strictly
     positive solutions $\ell_{i, r} \ge 1$, and
     `Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_diff_eq`
     ([RealMeasureRaces.lean](Papers/arxiv_2601_11490/RealMeasureRaces.lean)) proves Theorem 5 unconditionally.

## Section-to-Module Map

All declarations below reside in `namespace Papers.arxiv_2601_11490`.

| Paper section | Source labels / lines | Lean module | Main declarations |
| :--- | :--- | :--- | :--- |
| Section 1 (normalization table, discrete theorems & Problem 1) | `races:theorem:roton`, `races:problem:1`, `races:theorem:kravitz`, `races:theorem:fox`, lines 261–264 | [HaarRaces.lean](Papers/arxiv_2601_11490/HaarRaces.lean) | `orderNorm_concrete_examples`, `peringuey_roton_oscillating_races`, `sumset_race_problem_realization`, `kravitz_sumset_races`, `fox_kravitz_zhang_sumset_diffs` |
| Section 2 (Haar measure sumset races) | `races:theorem:Haar` (lines 305–323, 387–445) | [HaarRaces.lean](Papers/arxiv_2601_11490/HaarRaces.lean) | `exists_open_nhds_zero_sumsetNsmul_subset`, `exists_measurable_orderNorm_sumsetNsmul_haar`, `exists_measurable_orderNorm_sumsetNsmul_haar_real`, `haar_sumset_race_problem_realization`, `exists_measurable_orderNorm_sumsetNsmul_haar_real_witness` |
| Section 3 (Lemmas 1 and 2) | `races:lemma:1`, `races:lemma:2` (lines 458–619) | [RealIntervalLemmas.lean](Papers/arxiv_2601_11490/RealIntervalLemmas.lean) | `middleGapSet`, `sumsetNsmul_middleGapSet_eq_Icc`, `two_sumsetNsmul_middleGapSet_union_eq_Icc`, `sumsetNsmul_middleGapSet_union_eq_Icc`, `measureReal_sumsetNsmul_sub_eq` |
| Section 3 (Lemmas 3 and 5) | `races:lemma:3`, `races:lemma:5` (lines 623–771, 825–891) | [OpenIntervalCarving.lean](Papers/arxiv_2601_11490/OpenIntervalCarving.lean) | `exists_union_open_intervals_measureReal_sumsetNsmul`, `exists_pos_upperTriangular_diff_solution`, `exists_nonneg_upperTriangular_diff_solution` |
| Section 3 (Lemma 4 & Theorem 5) & Section 1 Problem 2 | `races:lemma:4`, `races:theorem:nathanson-3`, lines 354–380, 776–818, 893–904 | [RealMeasureRaces.lean](Papers/arxiv_2601_11490/RealMeasureRaces.lean) | `exists_measurable_sumset_diff_formula`, `exists_measurable_sumset_measureReal_diff_eq`, `exists_measurable_sumset_measureReal_diff_eq_general`, `measureReal_sumsetNsmul_diff_telescope`, `exists_measurable_sumset_measureReal_pairwise_diff_eq`, `RealizesSumsetMeasureDiffs`, `realizesSumsetMeasureDiffs_of_mul_int`, `exists_measurable_sumset_measureReal_diff_eq_witness` |
| Source discrepancy counterexamples | Section 3 lines 677, 778, 796, 798, 882, 887, 895–896 | [ErrataCounterexamples.lean](Papers/arxiv_2601_11490/ErrataCounterexamples.lean) | `lemma4_literal_add_counterexample`, `lemma3_proof_index_counterexample`, `lemma5_proof_max_counterexample` |
