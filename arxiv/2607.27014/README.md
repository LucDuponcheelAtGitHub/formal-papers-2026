# Upper Bounds for the Monotone Rank of the Unique Disjointness Matrix

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor S. Sergeev, *"Upper bounds for the monotone rank of the unique
disjointness matrix"* (`arXiv:2607.27014`; compiled Russian source `udisj2.tex`, *«Верхние оценки
монотонного ранга матрицы 1-непересечений»*, accompanied in the source archive by the author's
English translation `udisj2_eng.tex`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Upper bounds for the monotone rank of the unique disjointness matrix*
- **Author(s)**: Igor S. Sergeev
- **Copyright**: Copyright © 2026 Igor S. Sergeev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27014 (`arXiv:2607.27014v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Original Labels

All definitions, background inequalities, lemmas, displayed binomial-entropy bounds, and main
theorems of `arXiv:2607.27014` (`udisj2.tex`, Russian original labels `Лемма 1`, `Теорема 1`,
`Лемма 2`, `Теорема 2`; English labels `Lemma 1`, `Theorem 1`, `Lemma 2`, `Theorem 2` in
`udisj2_eng.tex`) are formalized in `namespace Papers.arxiv_2607_27014` on canonical `Mathlib`
and `CslibFrontier` carriers:

- **Section 1 (`udisj2.tex:39-115`) — Partial Boolean matrix `U_n`, monotone ranks, and completions**:
  - `Papers.arxiv_2607_27014.uniqueDisjointnessRel` (`udisj2.tex:41-45`): the `2^n × 2^n`
    partially defined unique disjointness matrix `U_n` (`1` when `a ∩ b = ∅`, `0` when
    `|a ∩ b| = 1`, and `*` when `|a ∩ b| > 1`), with characterizations
    `uniqueDisjointnessRel_one_iff`, `uniqueDisjointnessRel_zero_iff`, and
    `uniqueDisjointnessRel_star_iff`.
  - `Papers.arxiv_2607_27014.orRank`, `Papers.arxiv_2607_27014.nonnegRealRank`,
    `Papers.arxiv_2607_27014.sumRank` (`udisj2.tex:60-80`): the `OR`-rank `rk_∨` over
    `(𝔹, ∨, ∧)`, nonnegative real rank `rk_{ℝ+}` over `(ℝ_+, +, ·)`, and `SUM`-rank `rk_+` over
    `(ℕ, +, ·)`, together with the semiring-completion equivalences `orRank_eq_iInf_booleanRank`
    and `sumRank_eq_completionNonnegRank_nat` and the monotone rank chain
    `orRank_le_nonnegRealRank` and `nonnegRealRank_le_sumRank` (`rk_∨ A ≤ rk_{ℝ+} A ≤ rk_+ A`).
  - `Papers.arxiv_2607_27014.sierpinskiMatrix`, `Papers.arxiv_2607_27014.orRank_sierpinskiMatrix`
    (`udisj2.tex:90-95`): the Sierpiński (disjointness) completion `S_n` satisfies `rk_∨ S_n = 2^n`.
  - `Papers.arxiv_2607_27014.sylvesterComplementMatrix`,
    `Papers.arxiv_2607_27014.ecomplexity_sylvesterComplementMatrix_eq` (`udisj2.tex:92-95`):
    the Boolean Sylvester complement `H_n[a, b] = (|a ∩ b| + 1) mod 2` completes `U_n` and has
    full nondeterministic communication complexity `⌈log₂ (rk_∨ H_n)⌉ = n` (see
    *Formalization Notes* below for the exact `rk_∨ H_n` bounds when `n ≥ 2`).
  - `Papers.arxiv_2607_27014.weight_uniqueDisjointness_eq_three_pow`,
    `Papers.arxiv_2607_27014.rectangle_weight_uniqueDisjointness_le_two_pow`,
    `Papers.arxiv_2607_27014.three_div_two_pow_le_orRank_uniqueDisjointness`
    (`udisj2.tex:97-101`): the Kaibel–Weltge lower bound `rk_∨ U_n ≥ (3 / 2)^n`.
- **Section 2 (`udisj2.tex:116-178`) — Upper bound for the `SUM`-rank**:
  - **Лемма 1 / Lemma 1** (`udisj2.tex:121-123`, `udisj2_eng.tex:105-107`):
    `Papers.arxiv_2607_27014.lemma_1_cube_partition_three_codes` and
    `Papers.arxiv_2607_27014.lemma_1_cube_partition_three_codes_dist` — for `n ≥ 1`, the Boolean
    cube `𝔹^n` partitions into `2n` pairwise-disjoint `3`-codes.
  - **Equation (2)** (`udisj2.tex:138-143`, `udisj2_eng.tex:122-126`):
    `Papers.arxiv_2607_27014.two_rpow_binaryEntropyBits_div_le_choose`,
    `Papers.arxiv_2607_27014.choose_le_two_rpow_binaryEntropyBits`,
    `Papers.arxiv_2607_27014.binaryEntropyBits_third`, and
    `Papers.arxiv_2607_27014.two_rpow_mul_binaryEntropyBits_third` — non-asymptotic binary
    entropy bounds `2^{n H(k/n)} / (n + 1) ≤ C(n, k) ≤ 2^{n H(k/n)}` and
    `H(1 / 3) = log₂ 3 - 2 / 3`.
  - **Теорема 1 / Theorem 1** (`udisj2.tex:145-148`, `udisj2_eng.tex:128-131`):
    `Papers.arxiv_2607_27014.theorem_1_sumRank_le_choose_third`,
    `Papers.arxiv_2607_27014.theorem_1_sumRank_le_rpow`,
    `Papers.arxiv_2607_27014.theorem_1_sumRank_bigO`,
    `Papers.arxiv_2607_27014.theorem_1_sumRank_eventually_lt`, and
    `Papers.arxiv_2607_27014.theorem_1_sumRank_tendsto_zero` —
    `rk_+ U_n ≤ (n + 1)^3 (3 / 4^{1/3})^n` (`rk_+ U_n ≾ n^3 (3 / 4^{1/3})^n ≺ 1.89^n`), together
    with the consequence `Papers.arxiv_2607_27014.corollary_nonnegRealRank_uniqueDisjointness`
    for `rk_{ℝ+} U_n`.
- **Section 3 (`udisj2.tex:179-288`) — Tight upper bound for the `OR`-rank**:
  - **Лемма 2 / Lemma 2** (`udisj2.tex:186-195`, `udisj2_eng.tex:166-171`):
    `Papers.arxiv_2607_27014.lemma_2_greedy_uniform_cover` — the Sapozhenko–Lovász–Stein uniform
    set-covering bound `|G| ≤ (1 + ln |X|) |X| / s`.
  - **Теорема 2 / Theorem 2** (`udisj2.tex:200-202`, `udisj2_eng.tex:175-177`):
    `Papers.arxiv_2607_27014.theorem_2_orRank_le`,
    `Papers.arxiv_2607_27014.theorem_2_two_pow_mul_orRank_le`,
    `Papers.arxiv_2607_27014.theorem_2_orRank_poly_tight`, and
    `Papers.arxiv_2607_27014.theorem_2_orRank_pure_poly_upper` —
    `rk_∨ U_n ≤ 8 (n + 1)^7 (3 / 2)^n`, establishing `rk_∨ U_n = n^{O(1)} (3 / 2)^n` and tightness
    of the Kaibel–Weltge `(3 / 2)^n` lower bound up to a polynomial factor.

## Module Structure

- `Papers/arxiv_2607_27014/Defs.lean`: Section 1 definitions (`uniqueDisjointnessRel`, `orRank`,
  `nonnegRealRank`, `sumRank`, `sierpinskiMatrix`, `sylvesterComplementMatrix`,
  `binaryEntropyBits`), semiring-completion characterizations, the monotone rank chain
  `rk_∨ ≤ rk_{ℝ+} ≤ rk_+`, `S_n` and `H_n` cover-number theorems, and the Kaibel–Weltge lower
  bound.
- `Papers/arxiv_2607_27014/MainResults.lean`: Section 2 and Section 3 main results (Lemma 1,
  Equation (2), Theorem 1, Lemma 2, Theorem 2, the `rk_{ℝ+} U_n` corollary, and intended-domain
  non-vacuity witnesses `nonvacuity_uniqueDisjointness_fin_two` and `nonvacuity_lemma_2_fin_three`).
- `Papers/arxiv_2607_27014.lean`: Top-level umbrella re-exporting all modules of the package.

## Formalization Notes

- **Covering rank of the Boolean Sylvester complement `H_n` (`udisj2.tex:94-95`, `udisj2_eng.tex:82`, `arXiv:2607.27014`)**:
  In the introductory discussion of total completions of `U_n`, the text writes
  `rk_∨ S_n = rk_∨ H_n = 2^n` for the Sierpiński matrix `S_n[a, b] = (a ∩ b = ∅)` and the Boolean
  Sylvester complement `H_n[a, b] = (|a ∩ b| + 1) mod 2`. While `rk_∨ S_n = 2^n` holds for every
  `n ≥ 0` (`Papers.arxiv_2607_27014.orRank_sierpinskiMatrix`), and `rk_∨ H_n = 2^n` holds for
  `n = 0` and `n = 1` (`Papers.arxiv_2607_27014.orRank_sylvesterComplementMatrix_zero`,
  `Papers.arxiv_2607_27014.orRank_sylvesterComplementMatrix_one`), for every `n ≥ 2` the `2^n - 1`
  rectangles `{∅, a} × {b | |a ∩ b| even}` (`a ≠ ∅`) cover all `1`-entries of `H_n`, giving
  `2^{n - 1} < rk_∨ H_n ≤ 2^n - 1 < 2^n`
  (`Papers.arxiv_2607_27014.two_pow_pred_lt_orRank_sylvesterComplementMatrix` and
  `Papers.arxiv_2607_27014.orRank_sylvesterComplementMatrix_le_sub_one`), and in particular
  `rk_∨ H_2 = 3 ≠ 4` (`Papers.arxiv_2607_27014.orRank_sylvesterComplementMatrix_two_eq_three`).
  The corresponding nondeterministic communication complexity is nonetheless full for all `n ≥ 0`,
  `⌈log₂ (rk_∨ H_n)⌉ = n` (`Papers.arxiv_2607_27014.ecomplexity_sylvesterComplementMatrix_eq`),
  and none of the results of Sections 2 and 3 depend on `H_n`.
