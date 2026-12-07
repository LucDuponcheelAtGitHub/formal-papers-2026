# Efficient Spectral Bounds on the Chromatic Number of Hamming, Johnson, and Kneser Graph Powers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2601.01962v1` (`math.CO`, 2026) by Finn A. Steinke and
Luis M. B. Varona.

## Source & Attribution

- **Title**: *Efficient spectral bounds on the chromatic number of Hamming, Johnson, and Kneser graph powers*
- **Author(s)**: Finn A. Steinke, Luis M. B. Varona
- **Copyright**: Copyright © 2026 Finn A. Steinke, Luis M. B. Varona (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.01962 (`arXiv:2601.01962v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All compiled definitions, propositions, lemmas, theorems, remarks, concrete examples, and dynamic
programming algorithms in `main.tex` are formalized and verified
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external
`megatheorem` axioms:

- **Canonical carriers**: built directly on `SimpleGraph`, `SimpleGraph.graphPower`,
  `SimpleGraph.chromaticNumber`, `SimpleGraph.adjMatrix`, `SimpleGraph.adjEigenvalues`,
  `SimpleGraph.uniformHammingGraph`, `SimpleGraph.hypercubeGraph`, `SimpleGraph.johnsonGraph`,
  `SimpleGraph.kneserGraph`, `IsRelAssociationScheme`, `IsSymmRelAssociationScheme`,
  `Ring.choose`, and `TauCeti.krawtchouk`.
- **Reusable library contribution**: `PaperLib.Combinatorics.SimpleGraph.KneserMetric`
  establishes the shortest-path distance and diameter formulas of Valencia-Pabon and Vera (2005)
  on general finite Kneser graphs `SimpleGraph.kneserGraph V r`.
- **Index-range refinement for `k < n < 2k`**: in Definition 10 (`main.tex:533-536`) and
  Lemma 4.2(i) (`main.tex:573-576`), when $k < n < 2k$ the Johnson graph $J(n, k) \cong J(n, n - k)$
  has diameter $\min\{k, n - k\} = n - k < k$ and $(n - k) + 1$ eigenspaces ($0 \le j \le
  \min\{k, n - k\}$) rather than $k + 1$ ($0 \le j \le k$), as witnessed at $(n, k, p) = (3, 2, 1)$
  by `Papers.arxiv_2601_01962.lemma_4_2_i_counterexample_three_two_one`. Both the sharp repaired
  spectrum (`johnson_power_spectrum`) and the $2k \le n$ literal form
  (`johnson_power_spectrum_of_two_mul_le`) are proved, and **Theorem 4.5(i)**
  (`johnson_power_hoffman_bound`) as well as **Algorithm 4.7**
  (`johnsonHoffmanDP_le_chromaticNumber`) hold unconditionally as stated in `main.tex` for all
  $1 \le k \le n$ because minimizing over $1 \le j \le k$ bounds the true minimum eigenvalue over
  $1 \le j \le \min\{k, n - k\}$ from below. See [Formalization Notes](#formalization-notes) below.

## Formalization Notes

One minor index-range refinement for $k < n < 2k$ applies to Section 4 of `arXiv:2601.01962v1`:

1. **Eigenvalue index bound in Lemma 4.2(i) and class count in Definition 10 when $k < n < 2k$**
   (`main.tex:533-536`, `573-576`, `arXiv:2601.01962v1`):
   Definition 10 indexes the Johnson association scheme relations by $0 \le i \le k$, and
   Lemma 4.2(i) writes the non-trivial eigenvalues of $A(J(n, k)^p)$ for $k \ge 1$, $n \ge k$, and
   $1 \le p \le \mathrm{diam}(J(n, k)) = \min\{k, n - k\}$ as
   $\bigl\{\sum_{i = 1}^p \mathcal{E}_i(j; n, k) \bigm| 1 \le j \le k\bigr\}$.
   - When $2k \le n$ (the standard Johnson-scheme regime, where $\min\{k, n - k\} = k$), all
     $k + 1$ relations $J_0^{(n)}, \dots, J_k^{(n)}$ are nonempty and all $k + 1$ harmonic
     eigenspaces $V_0, \dots, V_k$ are nonzero, so both statements hold verbatim
     (`Papers.arxiv_2601_01962.isNClassAssociationScheme_johnsonSchemeRel`,
     `Papers.arxiv_2601_01962.isSymmRelAssociationScheme_johnsonSchemeRel`, and
     `Papers.arxiv_2601_01962.johnson_power_spectrum_of_two_mul_le`).
   - When $k < n < 2k$, complementation induces $J(n, k) \cong J(n, n - k)$ with diameter
     $\min\{k, n - k\} = n - k < k$. For $n - k < i \le k$, no two $k$-subsets $A, B \subseteq [n]$
     satisfy $|A \cap B| = k - i$ (since $|A \cup B| = 2k - |A \cap B| = k + i > n$), so
     $J_i^{(n)} = \emptyset$, and $\mathbb{R}^{\binom{[n]}{k}}$ decomposes into $(n - k) + 1$
     nonzero harmonic eigenspaces ($0 \le j \le \min\{k, n - k\}$) rather than $k + 1$.
   - **Verified counterexample at $(n, k, p) = (3, 2, 1)$**: all standing hypotheses of
     Lemma 4.2(i) hold (`Papers.arxiv_2601_01962.lemma_4_2_i_counterexample_hypotheses`), and
     $J(3, 2)^1 \cong K_3$ has spectrum $\{2, -1\}$, whereas at $j = k = 2$ one has
     $\sum_{i = 1}^1 \mathcal{E}_i(2; 3, 2) = (2 - 2)(3 - 2 - 2) - 2 = -2 \notin \{2, -1\}$
     (`Papers.arxiv_2601_01962.lemma_4_2_i_counterexample_three_two_one`, proved under standard
     Lean axioms).
   - **Sharp repair and downstream soundness**: `Papers.arxiv_2601_01962.johnson_power_spectrum`
     proves the exact spectrum over $1 \le j \le \min\{k, n - k\}$ for all $1 \le k \le n$ and
     $1 \le p \le \min\{k, n - k\}$. Since $\{1, \dots, \min\{k, n - k\}\} \subseteq \{1, \dots, k\}$
     and the true minimum eigenvalue $\lambda_{\min} < 0$, minimizing over $1 \le j \le k$ satisfies
     $\min_{1 \le j \le k} \lambda_j \le \lambda_{\min} < 0$, so both the sharp bound
     (`Papers.arxiv_2601_01962.johnson_power_hoffman_bound_sharp`) and the paper's literal
     $1 \le j \le k$ bound (`Papers.arxiv_2601_01962.johnson_power_hoffman_bound` and Algorithm 4.7
     `Papers.arxiv_2601_01962.johnsonHoffmanDP_le_chromaticNumber`) hold unconditionally for all
     $1 \le k \le n$ and $1 \le p \le \min\{k, n - k\}$. Lemma 4.2(ii), Theorem 4.5(ii), and
     Algorithm 4.8 assume $n > 2k$, where $\min\{k, n - k\} = k$.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2601_01962` | Top-level umbrella re-exporting all formalization modules |
| `Papers.arxiv_2601_01962.Preliminaries` | Section 2: graph powers, Hamming/hypercube/Johnson/Kneser graphs & metrics, association schemes, Hoffman chromatic bound |
| `Papers.arxiv_2601_01962.HammingBound` | Section 3: Hamming scheme, Kravchuk polynomials, spectrum & Hoffman bound for $H(n, q)^p$, Kravchuk recurrences, $O(np)$ DP (`hammingHoffmanDP`) |
| `Papers.arxiv_2601_01962.JohnsonScheme` | Section 4 (Part 1): Johnson scheme, Eberlein polynomials, Kneser distance map $\delta_{n,k}$ & preimage $\delta_{n,k}^{-1}([p])$ |
| `Papers.arxiv_2601_01962.JohnsonEigenspaces` | Section 4 (Part 2): harmonic eigenspaces $V_j$ and simultaneous Eberlein diagonalization of $B_i^{(n)}$ |
| `Papers.arxiv_2601_01962.JohnsonKneserSpectra` | Section 4 (Part 3): spectra of $J(n, k)^p$ and $K(n, k)^p$, Lemma 4.2(i) `n < 2k` counterexample, Remark 4.3, Theorem 4.5 Hoffman bounds |
| `Papers.arxiv_2601_01962.JohnsonKneserDP` | Section 4 (Part 4): three-term Eberlein recurrence (Zeilberger certificate) and $O(kp)$ / $O(k^2)$ DP (`johnsonHoffmanDP`, `kneserHoffmanDP`) |
| `PaperLib.Combinatorics.SimpleGraph.KneserMetric` | Valencia-Pabon & Vera (2005) shortest-path distance and diameter of general finite Kneser graphs |

## Source-to-Lean Correspondence (`main.tex`)

| Paper Item | `main.tex` Lines | Lean Declarations (in `namespace Papers.arxiv_2601_01962`) |
| :--- | :--- | :--- |
| Definition 1 | `246-250` | `SimpleGraph.graphPower`, `graphPower_adj_iff_dist` |
| Remark 2.1 | `252-254` | `graphPower_eq_top_of_diam_le`, `chromaticNumber_graphPower_of_diam_le` |
| Definition 2 | `260-263` | `hammingDist_eq_card_filter_ne`, `hammingDist_le_length` |
| Definition 3 | `267-270`, `277` | `hammingGraphH`, `hammingGraphH_adj_iff`, `diam_hammingGraphH` |
| Definition 4 | `272-275` | `hypercubeQ`, `hypercubeQ_adj_iff`, `hypercubeQIso` |
| Definition 5 | `283-286` | `johnsonGraphJ`, `johnsonGraphJ_adj_iff` |
| Definition 6 | `288-291` | `kneserGraphK`, `kneserGraphK_adj_iff` |
| Remark 2.2 | `293-297` | `kneserGraphK_eq_bot_of_lt`, `kneserGraphK_two_mul_graphPower_eq`, `isRegularOfDegree_kneserGraphK_two_mul_graphPower`, `chromaticNumber_kneserGraphK_two_mul_graphPower`, `kneserGraphK_adj_iff_dist_johnsonGraphJ` |
| Proposition 2.3 | `301-310` | `dist_johnsonGraphJ`, `diam_johnsonGraphJ` |
| Proposition 2.4 | `314-323` | `dist_kneserGraphK`, `diam_kneserGraphK` |
| Definition 7 | `329-336` | `IsNClassAssociationScheme`, `isNClassAssociationScheme_iff`, `IsNClassAssociationScheme.isRelAssociationScheme` |
| Hoffman Bound (`[Hof03]`) | `223-226` | `maxAdjEigenvalue`, `minAdjEigenvalue`, `hoffmanRatio`, `hoffman_chromatic_bound` |
| Definition 8 | `368-377` | `hammingSchemeRel`, `hammingBasisMatrix`, `hammingBoseMesnerSpan`, `isNClassAssociationScheme_hammingSchemeRel`, `isSymmRelAssociationScheme_hammingSchemeRel`, `adjMatrix_hammingGraphH_graphPower` |
| Definition 9 | `380-383` | `kravchukPoly`, `kravchukPoly_def`, `kravchukPoly_zero`, `kravchukPoly_at_zero`, `kravchukPoly_natCast_eq_sum_choose`, `kravchukPoly_natCast_eq_krawtchouk` |
| Lemma 3.1 | `387-407` | `hammingPowerEigenvalue`, `hamming_power_spectrum` |
| Remark 3.2 | `409-411` | `hammingMode`, `hammingWeight`, `hammingBasisMatrix_mulVec_hammingMode` |
| Theorem 3.3 | `415-424` | `hamming_power_hoffman_bound` |
| Lemma 3.4 | `430-486` | `kravchukPoly_recurrence_zero`, `kravchukPoly_recurrence_pos` |
| Algorithm 3.5 | `498-525` | `HammingDPState`, `hammingDPStep`, `hammingDPRun`, `hammingHoffmanDP`, `hammingDPRun_invariant`, `hammingHoffmanDP_eq_closed_form`, `hammingHoffmanDP_le_chromaticNumber`, `hammingDPStepUpdates_eq`, `hammingDPStepUpdates_ten_three_five` |
| Definition 10 | `533-543` | `johnsonSchemeRel`, `johnsonBasisMatrix`, `johnsonBoseMesnerSpan`, `isNClassAssociationScheme_johnsonSchemeRel`, `isSymmRelAssociationScheme_johnsonSchemeRel`, `adjMatrix_johnsonGraphJ_graphPower` |
| Definition 11 | `547-550` | `eberleinPoly`, `eberleinPoly_def`, `eberleinPoly_zero`, `eberleinPoly_at_zero`, `eberleinPoly_one`, `eberleinPoly_symm`, `eberleinPoly_natCast_eq_sum_choose` |
| Lemma 4.1 | `556-566` | `kneserDistMap`, `dist_kneserGraphK_eq_kneserDistMap` |
| Lemma 4.2 | `570-598` | `johnson_power_spectrum`, `johnson_power_spectrum_of_two_mul_le`, `lemma_4_2_i_counterexample_hypotheses`, `lemma_4_2_i_counterexample_three_two_one`, `kneser_power_spectrum` |
| Remark 4.3 | `600-602` | `eberleinPoly_one`, `johnsonGraphJ_spectrum_one` |
| Remark 4.4 | `604-606` | `kneserDistMap_zero`, `kneserDistMap_self`, `kneserPreimage`, `kneserPreimage_eq_filter_Icc`, `kneserPreimage_nine_four_two`, `adjMatrix_kneserGraphK_graphPower` |
| Theorem 4.5 | `610-622` | `johnson_power_hoffman_bound`, `johnson_power_hoffman_bound_sharp`, `kneser_power_hoffman_bound` |
| Lemma 4.6 | `626-640` | `eberleinAlpha`, `eberleinBeta`, `eberleinPoly_one_eq_alpha_sub_beta`, `eberleinPoly_recurrence_zero`, `eberleinPoly_recurrence`, `eberleinPoly_recurrence_natCast` |
| Algorithm 4.7 | `644-682` | `JohnsonDPState`, `johnsonDPStep`, `johnsonDPRun`, `johnsonHoffmanDP`, `johnsonDPRun_invariant`, `johnsonHoffmanDP_eq_closed_form`, `johnsonHoffmanDP_le_chromaticNumber`, `johnsonDPStepUpdates_bound` |
| Algorithm 4.8 | `686-726` | `kneserDPStep`, `kneserDPRun`, `kneserHoffmanDP`, `kneserDPRun_invariant`, `kneserHoffmanDP_eq_closed_form`, `kneserHoffmanDP_le_chromaticNumber`, `kneserDPStepUpdates_bound` |
