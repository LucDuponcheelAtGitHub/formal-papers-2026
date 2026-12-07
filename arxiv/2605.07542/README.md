# Brik's Sequence: A Strange Recursion (`arXiv:2605.07542v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jeffrey Shallit, *"Brik's sequence: a strange recursion"* (`arXiv:2605.07542v1`).

## Source & Attribution

- **Title**: Brik's sequence: a strange recursion
- **Author**: Jeffrey Shallit (School of Computer Science, University of Waterloo)
- **Copyright**: Copyright © 2026 Jeffrey Shallit (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2605.07542 (`arXiv:2605.07542v1`, submitted 8 May 2026, updated 11 May 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2605_07542.lean` and `Papers/arxiv_2605_07542/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2605.07542v1`, translating its definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope

Every definition, proposition, lemma, theorem, corollary, and numerical remark in `arXiv:2605.07542v1` is formalized and proved unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero unproved conditional hypotheses. In particular, both cited external pillars — the Ehrenfeucht–Lee–Rozenberg quadratic subword complexity bound for morphic words (1975) and the Adamczewski–Bugeaud stammering transcendence criterion (2007, deduced from the $S$-adic Schmidt Subspace Theorem) — are proved under standard Lean axioms in `PaperLib.Combinatorics.Words.Morphic` and `PaperLib.NumberTheory.Transcendental.Stammering`.

### Indexing Convention

The paper indexes finite and infinite words starting at position $1$ (`brik.tex`, line 104), whereas Lean lists (`List (Fin 2)`) and sequences (`ℕ → Fin 2`) are `0`-indexed:
- The $i$-th symbol $b_i$ ($i \ge 1$) of $\mathbf{b}$ corresponds to `Papers.arxiv_2605_07542.brikWord (i - 1)`, so $\sum_{i \ge 1} b_i 2^{-i}$ equals `∑' k : ℕ, ((Papers.arxiv_2605_07542.brikWord k : ℕ) : ℝ) / 2 ^ (k + 1)` (`Papers.arxiv_2605_07542.brikDyadicReal`, bridged to $1$-indexed summation by `Papers.arxiv_2605_07542.tsum_subtype_one_le_brikWord`).
- Both the `0`-based index (`Papers.arxiv_2605_07542.brikFirstOnesIdx`) and the paper's exact `1`-based starting position $r_n$ (`Papers.arxiv_2605_07542.brikFirstOnesPos`, satisfying `brikFirstOnesPos n = brikFirstOnesIdx n + 1`) are provided for the first occurrence of $1^n$ in $\mathbf{b}$.

## Paper-to-Lean Module Mapping

| Source Section / Item (`arXiv:2605.07542v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| **Section 1** — Iteration $B_1 = 101$, $B_{i+1} = B_i C_i$, examples $B_1..B_5$, $C_1..C_5$, unique prefix limit $\mathbf{b}$ | `Papers.arxiv_2605_07542.Defs` | `Papers.arxiv_2605_07542.brikBlock`, `Papers.arxiv_2605_07542.brikSuffix`, `Papers.arxiv_2605_07542.brikLen`, `Papers.arxiv_2605_07542.brikWord`, `Papers.arxiv_2605_07542.eq_brikWord_iff` |
| **Section 2, Proposition 1** — $\ell_i = 2^{i-1} + i + 1$ and $B_i$ ends in $01$ | `Papers.arxiv_2605_07542.Defs` | `Papers.arxiv_2605_07542.brikLen_eq`, `Papers.arxiv_2605_07542.brikBlock_suffix_zero_one`, `Papers.arxiv_2605_07542.brikWord_brikLen_sub_two`, `Papers.arxiv_2605_07542.brikWord_brikLen_sub_one` |
| **Section 2, Lemma 2 & Theorem 3** — Good indices closed under $i \mapsto \ell_i$; $\mathbf{b}$ is recurrent | `Papers.arxiv_2605_07542.Defs` | `Papers.arxiv_2605_07542.IsGoodBrikIndex`, `Papers.arxiv_2605_07542.isGoodBrikIndex_brikLen`, `Papers.arxiv_2605_07542.brikGoodTower`, `Papers.arxiv_2605_07542.isRecurrentOneSided_brikWord` |
| **Section 2, Non-uniform recurrence & Theorem 4** — $\mathbf{b}$ is not uniformly recurrent; $r_1 = 1$, $r_2 = 5$, $r_{n+1} = 2^{r_n - 2} + r_n$ ($n \ge 2$) | `Papers.arxiv_2605_07542.Factors` | `Papers.arxiv_2605_07542.not_isUniformlyRecurrentOneSided_brikWord`, `Papers.arxiv_2605_07542.brikFirstOnesPos`, `Papers.arxiv_2605_07542.brikFirstOnesPos_one`, `Papers.arxiv_2605_07542.brikFirstOnesPos_two`, `Papers.arxiv_2605_07542.brikFirstOnesPos_succ` |
| **Section 2, Corollary 5 & Remark 6** — Knuth tetration lower bound $r_n \ge 2 \uparrow\uparrow (n - 1) + 3$ ($n \ge 3$); $r_3 = 13$, $r_4 = 2061$, $r_5 = 2^{2059} + 2061$ | `Papers.arxiv_2605_07542.Factors` | `Papers.arxiv_2605_07542.knuthTetration`, `Papers.arxiv_2605_07542.knuthTetration_two_add_three_le_brikFirstOnesPos`, `Papers.arxiv_2605_07542.brikFirstOnesPos_three`, `Papers.arxiv_2605_07542.brikFirstOnesPos_four`, `Papers.arxiv_2605_07542.brikFirstOnesPos_five` |
| **Section 2, Theorem 7** — Factors of $\mathbf{b}$ are `[0, 0]`-avoiding words | `Papers.arxiv_2605_07542.Factors` | `Papers.arxiv_2605_07542.mem_oneSidedWordFactors_brikWord_iff_not_zero_zero`, `Papers.arxiv_2605_07542.isFactorOfInf_brikWord_iff_not_zero_zero` |
| **Section 2, Corollary 8** — Fibonacci factor complexity $p_{\mathbf{b}}(n) = F_{n+2}$ | `Papers.arxiv_2605_07542.Factors` | `Papers.arxiv_2605_07542.oneSidedComplexity_brikWord` |
| **Section 2, Corollary 9** — $\mathbf{b}$ is not morphic (via Ehrenfeucht–Lee–Rozenberg $O(n^2)$ complexity bound) | `Papers.arxiv_2605_07542.Transcendence` & `PaperLib.Combinatorics.Words.Morphic` | `InfiniteWord.IsMorphic`, `InfiniteWord.IsMorphic.exists_oneSidedComplexity_le_mul_sq`, `Papers.arxiv_2605_07542.not_isMorphic_brikWord`, `Papers.arxiv_2605_07542.not_isMorphic_brikWord_succ` |
| **Section 3, Theorem 10 & Remark 11** — Limiting density $\alpha = \lim_{n \to \infty} a(n)/n = 2 - 2\sum_{i \ge 1} b_i 2^{-i} \approx 0.64505878493452$ | `Papers.arxiv_2605_07542.Density` | `Papers.arxiv_2605_07542.brikOnesCount`, `Papers.arxiv_2605_07542.brikDyadicReal`, `Papers.arxiv_2605_07542.brikDensity`, `Papers.arxiv_2605_07542.tendsto_brikOnesCount_div`, `Papers.arxiv_2605_07542.tendsto_brikOnesCount_div_eq_two_sub`, `Papers.arxiv_2605_07542.abs_brikDensity_sub_approx_lt` |
| **Section 4, Theorem 12** — Transcendence of $\beta$ and $\alpha$ over $\mathbb{Q}$ | `Papers.arxiv_2605_07542.Transcendence` | `Papers.arxiv_2605_07542.transcendental_brikDyadicReal`, `Papers.arxiv_2605_07542.transcendental_brikDensity` |
| **Section 4, Lemma 13** — Adamczewski–Bugeaud stammering criterion and stammering factorization of $\mathbf{b}$ | `Papers.arxiv_2605_07542.Transcendence` & `PaperLib.NumberTheory.Transcendental.Stammering` | `List.fractionalPower`, `Real.exists_rat_or_transcendental_tsum_of_stammering`, `Real.exists_rat_or_transcendental_tsum_one_le_of_stammering`, `Papers.arxiv_2605_07542.brikStammerPrefix`, `Papers.arxiv_2605_07542.brikStammerRepeat` |
