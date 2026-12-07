# Decoding Universal Cycles for $t$-Subsets and $t$-Multisets (`arXiv:2603.11934v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Gabric, Wazed Imam, Lukas Janik Jones, and Joe Sawada,
*Decoding universal cycles for $t$-subsets and $t$-multisets by decoding bounded-weight de Bruijn
sequences* (`arXiv:2603.11934v1`), placed strictly inside `namespace Papers.arxiv_2603_11934`
across the 17 modules under `Papers/arxiv_2603_11934/`.

## Source & Attribution

- **Title**: *Decoding universal cycles for t-subsets and t-multisets by decoding bounded-weight de Bruijn sequences*
- **Author(s)**: Daniel Gabric, Wazed Imam, Lukas Janik Jones, Joe Sawada
- **Copyright**: Copyright © 2026 Daniel Gabric, Wazed Imam, Lukas Janik Jones, and Joe Sawada
- **Source**: https://arxiv.org/abs/2603.11934 (`arXiv:2603.11934v1`); arXiv cs.DM / math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled sections, properties, lemmas, theorems, corollaries, algorithms,
  dynamic programming complexity bounds (unit-cost RAM operation and space counts, proved against
  concrete recursive step and table-cell instrumentation), and worked examples in
  `subset.tex` (`arXiv:2603.11934v1`, lines 1–1006) are formalized,
  together with formal counterexample witnesses and sharp repairs for six minor compiled
  discrepancies logged below under `## Formalization Notes`. (Blocks enclosed in
  `\begin{comment}...\end{comment}` in `subset.tex` are excluded from the compiled preprint.)
- **Upstream carriers**: Reuses `PaperLib.Combinatorics.Words.Lyndon`, `Period`, `Unranking`,
  and `DeBruijnCycle` (`List.IsUniversalCycleFor`, `List.IsDeBruijnSequence`), together with
  `Mathlib` `Finset.powersetCard` and `Finset.sym` for $\mathbf{Subset}(n, t)$ and
  $\mathbf{Multiset}(n, t)$.

## Module Map

| Module | Contents & Source Correspondence (`subset.tex`, `arXiv:2603.11934v1`) |
| --- | --- |
| `Papers/arxiv_2603_11934/Defs.lean` | Sections 1–2.1 & 4: `weight`, `karyStrings`, `lowerWeightStrings`, `upperWeightStrings`, `wordPow`, `IsNecklace`, `neck`, `ap`, `IsAperiodic`, `IsPeriodic`, `necklaces`, `lowerWeightNecklaces`, `granddaddy`, `boundedGranddaddy`, `setT`, `countT`, `cyclicSubstring`, `IsUniversalCycleFor`, `IsUniversalCycle`. |
| `Papers/arxiv_2603_11934/NecklaceProperties.lean` | Section 2.2 (Properties 2.1–2.5: `isNecklace_increment_last_non_k`, `firstNecklace_spec`, `last_two_lowerWeightNecklaces`, `periodic_consecutive_prefix_and_aperiodic`, `necklace_lt_subword_append_of_lt`), boundary prefix/suffix lemmas, and counterexamples `not_isNecklace_literal_aj_witness`, `not_isAperiodic_first_lowerWeightNecklaces_four`, `weight_first_lowerWeightNecklaces_three_ne`, `boundedGranddaddy_ne_granddaddy_two_four`. |
| `Papers/arxiv_2603_11934/PrefixEnumeration.lean` | Section 4 Eq. (1) & Section 7.1: `dpTableS`, `dpCardLowerWeight`, instrumented `dpCardLowerWeightSteps_le`, `setB`, `countB`, `countB_rec`, `setP`, `countP`, `countP_rec`. |
| `Papers/arxiv_2603_11934/GranddaddyDecoding.lean` | Section 3 (Remark 3.1): `splitIdx`, `splitP`, `splitQ`, `beta1`, `beta2`, `beta3`, `existsUnique_granddaddy_triple`, `infix_ap_granddaddy_triple`, `granddaddyRank`, and wraparound boundary witness `not_infix_ap_granddaddy_2211`. |
| `Papers/arxiv_2603_11934/RankPartition.lean` | Section 7.2: partition `setA` / `countA` of $\mathbf{T}_k(n, w, \alpha)$ into Case 1 ($t + j \le n$) and Case 2 ($t + j > n$), sum formula for `countT`, and worked example $T_3(5, 10, \mathtt{12313}) = 40$. |
| `Papers/arxiv_2603_11934/BoundedWraparound.lean` | Section 4 wraparound strings `firstActualNecklace`, `boundedWraparound`, and degenerate regimes $w \ge kn$. |
| `Papers/arxiv_2603_11934/BoundedTriple.lean` | Section 4 bounded decoding triple `delta1`, `delta2`, `delta3`, Lemma 4.1 (`splitP_isSuffix_ap_delta1`), Lemma 4.2 (`splitQ_isPrefix_ap_delta2_append_ap_delta3`), and Corollary 4.3 (`infix_ap_bounded_triple`). |
| `Papers/arxiv_2603_11934/BoundedCycle.lean` | Section 4 ranking formula `boundedRank`, universal cycle theorems `isUniversalCycle_boundedGranddaddy`, `isUniversalCycle_granddaddy`, and bridges `list_isUniversalCycleFor_boundedGranddaddy`, `list_isUniversalCycleFor_granddaddy`, `isDeBruijnSequence_granddaddy`. |
| `Papers/arxiv_2603_11934/BoundedExamples.lean` | Section 4 concrete verifications ($\mathbf{N}_4(3, 9^\uparrow)$, $\mathcal{G}_4(3, 9^\uparrow)$, ranking $\mathtt{423}$) and boundary witness `not_exists_linear_delta1_firstActualNecklace`. |
| `Papers/arxiv_2603_11934/CountTDP.lean` | Section 4 Lemma 4.4 & Section 7.3: array-backed word indexing (`dpAlphaArr`), single-pass shared prefix weights (`dpTableBWithPrefW`, `dpTablePWithPrefW`), DP evaluator `dpCountT` (`dpCountT_eq_countT`), cell-count identities (`dpMatch_cells_eq_dpSpaceMatch`, `dpTableB_cells_eq_dpSpaceBP`, `dpTableP_cells_eq_dpSpaceBP`), space bound $\mathcal{O}(n^3 k)$ (`dpSpaceT_le`), instrumented step bound $\mathcal{O}(n^3 k^2)$ (`dpCountTSteps_le`, `dpStepsT_le`), and `dpCountT_example_sec7_2`. |
| `Papers/arxiv_2603_11934/BoundedUnranking.lean` | Section 4.1: monotonicity of `boundedRank` on necklaces, `smallestNeck`, binary-search Algorithm 1 (`smallestNeckAlgo_eq_smallestNeck`) with $\mathcal{O}(n \log k)$ queries, `boundedUnrank` correctness and two-sided inverse proofs, caption bound witness `not_algo1_caption_bound`, and worked example `boundedUnrank_example_four_three_nine`. |
| `Papers/arxiv_2603_11934/DuvalNecklace.lean` | Linear-time Duval prenecklace/necklace decision (`isNecklaceFast`, $\mathcal{O}(n)$ time) and quadratic-time `splitIdxFast` / `splitPFast` / `splitQFast`. |
| `Papers/arxiv_2603_11934/FastNecklace.lean` | FKM next-necklace successor (`fkmNext_eq_next_necklace`) and $\mathcal{O}(n^2)$-time computation of $\beta_2$ (`beta2FastOfIdx`, `beta2Fast_eq_beta2`). |
| `Papers/arxiv_2603_11934/DecodingComplexity.lean` | Section 4 Theorems 4.5 (`subset.tex:528`) and 4.6 (`subset.tex:603`): DP-backed `boundedRankDP` (computing `splitIdxFast` once and sharing it with `beta2FastOfIdx`) and `boundedUnrankDP`, instrumented operation/space bounds `boundedRank_complexity` ($\mathcal{O}(n^3 k^2)$ time, $\mathcal{O}(n^3 k)$ space), `boundedUnrank_complexity` ($\mathcal{O}(n^4 k^2 \log k)$ time, $\mathcal{O}(n^3 k)$ space), and `boundedUnrank_complexity_all`. |
| `Papers/arxiv_2603_11934/UpperWeightDecoding.lean` | Section 2.1 concrete examples ($\mathbf{N}_2(4, 6^\uparrow)$, $\mathcal{G}_2(4, 6^\uparrow)$, non-universal-cycle counterexample for $\mathbf{S}_2(4, 6_\downarrow)$) and Section 5: `compWord`, `upperGranddaddy`, `upperRank`, `upperUnrank`, and Corollary 5.1 (`upper_decoding_corollary`, `upper_decoding_corollary_all`). |
| `Papers/arxiv_2603_11934/SubsetMultisetDecoding.lean` | Section 1 difference representatives & Section 6: `tSubsets`, `diffRepSubset_bijOn`, `rankSubsetSorted` / `rankSubsetSortedSteps`, Theorem 6.1 (`subset_decoding_thm`, `subset.tex:661`), `subset_decoding_thm_all`, `tMultisets`, `diffRepMultisetAdj_bijOn`, `rankMultisetSorted` / `rankMultisetSortedSteps`, Theorem 6.2 (`multiset_decoding_thm`, `subset.tex:705`), and `multiset_decoding_thm_all`. |
| `Papers/arxiv_2603_11934/SubsetMultisetExamples.lean` | Section 6 worked 10-row decoding tables: `subset_example_five_three` ($\mathbf{Subset}(5, 3)$, `subset.tex:670–687`) and `multiset_example_three_three` ($\mathbf{Multiset}(3, 3)$, `subset.tex:717–735`). |

## Formalization Notes

Six minor repairable discrepancies in `subset.tex` (`arXiv:2603.11934v1`) are accompanied by formal counterexample witnesses under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and sharp repaired statements used throughout the downstream proofs:

1. **Property 2.1 (`subset.tex:260–261`, `arXiv:2603.11934v1`)**:
   - *Compiled statement*: For $\alpha = \mathtt{a}_1 \cdots \mathtt{a}_{j-1} \mathtt{x} \mathtt{k}^{n-j} \in \mathbf{N}_k(n)$ ($j \ge 1$, $\mathtt{x} < \mathtt{k}$), the source writes $\mathtt{a}_1 \cdots \mathtt{a}_j (\mathtt{x} + 1) \mathtt{k}^{n-j}$ in place of $\mathtt{a}_1 \cdots \mathtt{a}_{j-1} (\mathtt{x} + 1) \mathtt{k}^{n-j}$.
   - *Witness & repair*: `Papers.arxiv_2603_11934.not_isNecklace_literal_aj_witness` exhibits $\alpha = \mathtt{1313} \in \mathbf{N}_3(4)$ at $j = 3$, where $\mathtt{13123}$ has length $5 \ne 4$ and is not a necklace. Dropping the repeated $\mathtt{a}_j$ yields the intended length-$n$ necklace (`Papers.arxiv_2603_11934.isNecklace_increment_last_non_k`).

2. **Property 2.2 (`subset.tex:265–266`, `arXiv:2603.11934v1`)**:
   - *Compiled statement*: Assumes $k < w < kn$ rather than $n < w < kn$ when claiming that the first necklace in $\mathbf{N}_k(n, w^\uparrow)$ is $\mathtt{1}^{n-j-1} \mathtt{x} \mathtt{k}^j$ ($j = \lfloor (w - n)/(k - 1) \rfloor$, $\mathtt{x} = w - (n - j - 1) - kj$), aperiodic, and of weight $w$.
   - *Witnesses & repair*: At $k = 2, n = 4$, `Papers.arxiv_2603_11934.not_isAperiodic_first_lowerWeightNecklaces_four` ($w = 4$) and `Papers.arxiv_2603_11934.weight_first_lowerWeightNecklaces_three_ne` ($w = 3$) show that the first necklace $\mathtt{1111}$ is periodic and has weight $4 \ne 3$. Under $n < w < kn$, the formula holds and yields an aperiodic necklace of weight $w$ (`Papers.arxiv_2603_11934.firstNecklace_spec`).

3. **Remark 3.1 (`subset.tex:319–321`, `arXiv:2603.11934v1`)**:
   - *Compiled statement*: States unconditionally inside the remark body that every $\mathbf{s} = \mathbf{p}\mathbf{q} \in \mathbf{S}_k(n)$ is a substring of $\mathrm{ap}(\beta_1)\mathrm{ap}(\beta_2)\mathrm{ap}(\beta_3)$.
   - *Witness & repair*: While cyclic existence/uniqueness of $(\beta_1, \beta_2, \beta_3)$ and containment in $\beta_1 \beta_2$ hold unconditionally (`Papers.arxiv_2603_11934.existsUnique_granddaddy_triple`, `Papers.arxiv_2603_11934.isInfix_beta1_append_beta2`), containment in $\mathrm{ap}(\beta_1)\mathrm{ap}(\beta_2)\mathrm{ap}(\beta_3)$ fails for wraparound strings $\mathtt{k}^{n-j}\mathtt{1}^j$ ($1 \le j \le n - 2$), e.g., `Papers.arxiv_2603_11934.not_infix_ap_granddaddy_2211` ($\mathtt{2211} \in \mathbf{S}_2(4)$ is not a substring of $\mathtt{211112}$). Excluding wraparound strings (`subset.tex:308–310`) restores containment (`Papers.arxiv_2603_11934.infix_ap_granddaddy_triple`).

4. **Section 4 Degenerate-Weight Identity (`subset.tex:360`, `arXiv:2603.11934v1`)**:
   - *Compiled statement*: Claims $\mathcal{G}_k(n, w^\uparrow) = \mathcal{G}_k(n)$ when $w = k$.
   - *Witness & repair*: Since the minimum weight in $\mathbf{S}_k(n)$ is $n$, `Papers.arxiv_2603_11934.boundedGranddaddy_ne_granddaddy_two_four` shows $\mathcal{G}_4(2, 4^\uparrow) \ne \mathcal{G}_4(2)$ (length $13 \ne 16$). The equality holds for all $w \le n$ (`Papers.arxiv_2603_11934.boundedGranddaddy_eq_granddaddy_of_le`).

5. **Section 4 Linear Definition of $\delta_1$ (`subset.tex:405`, `arXiv:2603.11934v1`)**:
   - *Compiled statement*: Defines $\delta_1$ linearly as the largest necklace in $\mathbf{N}_k(n, w^\uparrow)$ less than or equal to $\beta_1$ for non-wraparound $\mathbf{s}$.
   - *Witness & repair*: `Papers.arxiv_2603_11934.not_exists_linear_delta1_firstActualNecklace` shows at $k = 4, n = 3, w = 9$ that $\mathbf{s} = \alpha_1 = \mathtt{144}$ is non-wraparound with $\beta_1 = \mathtt{143} < \alpha_1$, so no necklace in $\mathbf{N}_4(3, 9^\uparrow)$ is $\le \beta_1$. Defining $\delta_1$ as the cyclic predecessor of $\delta_2$ in $\mathbf{N}_k(n, w^\uparrow)$ preserves Lemmas 4.1–4.2 and the ranking formula.

6. **Section 4.1 Algorithm 1 Caption Bound (`subset.tex:570`, `arXiv:2603.11934v1`)**:
   - *Compiled statement*: Prints $1 \le r \le S_k(n, w^\uparrow) - r + 1$ in place of $1 \le r \le S_k(n, w^\uparrow) - n + 1$.
   - *Witness & repair*: `Papers.arxiv_2603_11934.not_algo1_caption_bound` verifies $k = 4, n = 3, w = 9, r = 12$, where $r = 12 \le 18$ yet $\neg(12 \le 9)$ while Algorithm 1 returns `[3, 3, 3]`. Under $1 \le r \le S_k(n, w^\uparrow) - n + 1$, `smallestNeckAlgo` and `smallestNeckDP` agree with `smallestNeck`.
