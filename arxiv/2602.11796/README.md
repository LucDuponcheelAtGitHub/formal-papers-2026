# Frankl's Diversity Theorem for Permutations (`arXiv:2602.11796`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Frankl's diversity theorem for permutations*
- **Author(s)**: Eduard Inozemtsev, Andrey Kupavskii
- **Copyright**: Copyright © 2026 Eduard Inozemtsev, Andrey Kupavskii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.11796 (`arXiv:2602.11796v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, theorems, and proof arguments
in `diversity.tex` inside namespace `Papers.arxiv_2602_11796`,
verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) and zero external `megatheorem` axioms:

- **Main theorem (`Papers.arxiv_2602_11796.diversity`)**: Proved explicitly for all `n ≥ 2 ^ 1000`
  and `2 ≤ k ≤ n - 3`, giving `#ℱ ≤ #(EFamily n k)`, the exact formula for `#(EFamily n k)`,
  and the uniqueness characterization (`ℱ` isomorphic to `EFamily n k` for `k ≤ n - 4`, and to
  `EFamily n (n - 3)` or `EFamily n (n - 2)` for `k = n - 3`), together with the joint
  non-vacuity witness `Papers.arxiv_2602_11796.diversity_nonvacuous_witness`.
- **In-repo proofs of external ingredients**:
  - The Wang–Xiao diversity upper bound (`[WX]`, `arXiv:2501.06731`) is proved directly in
    `WangXiao.lean` (`wang_xiao_diversity_le` for `2 ^ 110 ≤ n`) using spread approximations.
  - The double-derangement lower bound is proved directly for `200 ≤ n`
    (`doubleder`) via a second-order Bonferroni reduction (`DoubleDerangementBonferroni.lean`)
    and explicit alternating-sum analytic estimates (`DoubleDerangementAnalytic.lean`), replacing
    the asymptotic ménage citation.
  - Stoeckl's Spread Lemma (`stoeckl_spread_lemma`), Frankl–Kupavskii–Zakharov set diversity
    (`thmfrdiv_card_le`), and homogeneous spread approximation (`homogeneous_spread_approx`)
    use the canonical upstream `PaperLib` modules under standard Lean axioms.
- **Clarifications and repaired minor discrepancies**: Seven minor issues in `diversity.tex`
  (derangement sum sign/index at line 134, equality clause of Theorem 1 on `Fin 7`,
  monotonicity/sign of `|E_k|` at line 145, small-`n` guard for Lemma 5, `1 < rδ` and
  `mδ ≤ 1` guards in Theorem 7, missing `(t - 1)` factor in Theorem 9 (iii),
  and `q₂ ≤ 0.75 n` in Lemma 10) are proved as explicit counterexamples under standard
  Lean axioms and sharply repaired; see [Formalization Notes](#formalization-notes).

## Module Map (`Papers/arxiv_2602_11796/`)

- [`Defs.lean`](Papers/arxiv_2602_11796/Defs.lean) — Permutation stars, degrees, diversity, family isomorphism, partial
  permutations, `HFamily`, `hittingPermFamily`, `EFamily`, cross-intersection, and normalization.
- [`SpreadLemma.lean`](Papers/arxiv_2602_11796/SpreadLemma.lean) — Stoeckl Spread Lemma (`stoeckl_spread_lemma`),
  `(𝒜, τ)`-homogeneity, `(r, q)`-spreadness of `perfectMatchingGraphs`, and the
  Frankl–Kupavskii–Zakharov bound (`thmfrdiv_card_le`) plus the `Fin 7` equality counterexample.
- [`ExactSize.lean`](Papers/arxiv_2602_11796/ExactSize.lean) — Inclusion-exclusion formula for `permWithAvoid`, exact size
  and monotonicity of `EFamily`, and asymptotic bounds on `𝒩(ℋ_k)`.
- [`DoubleDerangementBonferroni.lean`](Papers/arxiv_2602_11796/DoubleDerangementBonferroni.lean) — Graph reduction and
  second-order Bonferroni lower bound on avoiding two partial permutations.
- [`DoubleDerangementAnalytic.lean`](Papers/arxiv_2602_11796/DoubleDerangementAnalytic.lean) — Alternating-sum bounds for
  the double-derangement `(n - 2)! / e^2` main term.
- [`DoubleDerangement.lean`](Papers/arxiv_2602_11796/DoubleDerangement.lean) — `n = 5` counterexample
  (`doubleder_counterexample_fin_five`) and repaired double-derangement theorem (`doubleder`,
  `200 ≤ n`).
- [`WangXiao.lean`](Papers/arxiv_2602_11796/WangXiao.lean) — Proof of `wang_xiao_diversity_le` (`2 ^ 110 ≤ n`).
- [`SpreadApprox.lean`](Papers/arxiv_2602_11796/SpreadApprox.lean) — Asymmetric homogeneous spread approximation
  (`thmapprox`), cross-intersection lemma (`leminters`), remainder bounds (`rem₁_card_le`,
  `rem₂_card_le`), and the Theorem 9 (iii) counterexample.
- [`CaseTwo.lean`](Papers/arxiv_2602_11796/CaseTwo.lean) — Maximal normalized family (`exists_normalized_maximal_family`),
  `t = k` uniqueness (`eq_eFamily_of_t_eq_k`), minimal hitting-set bound (`hitsets_card_le`), and
  Case 2 (`case_two_card_lt`).
- [`CaseOne.lean`](Papers/arxiv_2602_11796/CaseOne.lean) — Hilton–Milner equivalence
  (`permFamilyIsomorphic_hiltonMilnerPermFamily_eFamily`), `franklFamily` `Fin 7` counterexample,
  and Case 1 (`case_one_card_lt`, `4k ≤ t`).
- [`CaseThree.lean`](Papers/arxiv_2602_11796/CaseThree.lean) — Diagonal avoidance counts (`avoidDiagCount`), Case 3a
  (`case_three_ge_35`, `k + 35 ≤ t`), and `q₂ ≤ 0.75 n` counterexample.
- [`Diversity.lean`](Papers/arxiv_2602_11796/Diversity.lean) — Case 3b (`case_three_lt_35`, `k < t < k + 35`), main
  theorem (`diversity`), joint non-vacuity witness (`diversity_nonvacuous_witness`), and literal
  counterexamples (`numDerangements_l134_literal_counterexample`,
  `spreadtheorem_unguarded_counterexample`).

## Formalization Notes

Every item below documents a minor discrepancy or omitted hypothesis in
Eduard Inozemtsev and Andrey Kupavskii, *Frankl's diversity theorem for permutations*
(`arXiv:2602.11796`, `diversity.tex`), together with a
machine-checked counterexample under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and the corresponding sharp repaired theorem used in the formalization. All
main claims of the paper (including Theorem 2 for `2 ^ 1000 ≤ n`) hold after
these repairs.

1. **Derangement inclusion-exclusion formula (`diversity.tex:134`)**
   - **Source text**: States
     `|\m{D}_n| = n! \sum_{i=1}^n (-1)^{i+1} / i!`.
   - **Discrepancy**: The sum omits the `i = 0` term and has the inverted sign `(-1)^{i+1}`
     instead of `(-1)^i`; at `n = 3`, the right-hand side evaluates to `4`, whereas
     `d_3 = 2`.
   - **Formalized counterexample**:
     `Papers.arxiv_2602_11796.numDerangements_l134_literal_counterexample` (`Diversity.lean`).
   - **Resolution**: Formalized via the standard formula `d_n = ∑_{i=0}^n (-1)^i n! / i!`
     (`abs_numDerangements_sub_div_exp_le` in `ExactSize.lean` using
     `PaperLib.Combinatorics.Derangements.Rencontre`).

2. **Equality characterization in Frankl–Kupavskii–Zakharov set diversity (Theorem 1, `diversity.tex:115-119`)**
   - **Source text**: States that equality in
     `|\FF| ≤ \binom{n-1}{m-1} + \binom{n-k-1}{m-k} - \binom{n-k-1}{m-1}`
     for `3 ≤ k ≤ m` and `n > 2m` is possible only if `\FF` is isomorphic to `\m A_k`.
   - **Discrepancy**: The upper bound holds unconditionally (`thmfrdiv_card_le`), but the
     stated equality characterization fails at `n = 7, m = 3, k = 3`: the `3`-uniform
     intersecting family `{F ∈ [7]^(3) : |F ∩ {0,1,2}| ≥ 2}` has size `13` and diversity
     `4 ≥ \binom{3}{0} = 1`, attaining equality (`\binom{6}{2} + \binom{3}{0} - \binom{3}{2} = 13`),
     yet has maximum `1`-degree `9 ≠ 12` and is not isomorphic to `franklFamily 7 3 3` (`\m A_3`).
   - **Formalized counterexamples**:
     `Papers.arxiv_2602_11796.thmfrdiv_equality_counterexample_fin_seven` (`SpreadLemma.lean`)
     and `Papers.arxiv_2602_11796.thmfrdiv_equality_literal_counterexample_fin_seven`
     (`CaseOne.lean`).
   - **Resolution**: The paper only applies the upper-bound inequality (`thmfrdiv_card_le`,
     `thmfrdiv_card_le_nat`), which is sound and proved under standard Lean axioms via
     `PaperLib.Combinatorics.SetFamily.KupavskiiZakharov`.

3. **Monotonicity of `|E_k|` and sign typo (`diversity.tex:145`)**
   - **Source text**: States `|\m{E}_k| - |\m{E}_{k-1}| ≥ d_{n-2}` for `3 ≤ k ≤ n - 3`.
   - **Discrepancy**:
     1. As literally ordered, the difference `|\m{E}_k| - |\m{E}_{k-1}|` has the wrong sign:
        `|\m{E}_k|` decreases as `k` increases (e.g., `|\m{E}_3| < |\m{E}_2|` at `n = 6`).
     2. Even with the intended order `|\m{E}_{k-1}| - |\m{E}_k|`, the gap `d_{n-2}` fails
        at `n = 6, k = 3`, where `#(EFamily 6 2) = 68` and `#(EFamily 6 3) = 60`, giving
        `|\m{E}_2| - |\m{E}_3| = 68 - 60 = 8 < d_4 = 9`.
   - **Formalized counterexamples**:
     `Papers.arxiv_2602_11796.card_eFamily_l145_literal_counterexample` and
     `Papers.arxiv_2602_11796.card_eFamily_pred_sub_counterexample_fin_six` (`ExactSize.lean`).
   - **Sharp repair**: For `7 ≤ n` and `3 ≤ k ≤ n - 3`, `d_{n-2} ≤ #(EFamily n (k - 1)) - #(EFamily n k)`
     (`card_eFamily_pred_sub_ge`), giving strict monotonicity `#(EFamily n (n - 3)) < #(EFamily n k)`
     for `6 ≤ n, 2 ≤ k ≤ n - 4` (`card_eFamily_n_sub_three_lt`) and `#(EFamily n (n - 3)) ≤ #(EFamily n k)`
     for `5 ≤ n, 2 ≤ k ≤ n - 3` (`card_eFamily_n_sub_three_le`).

4. **Double-derangement lower bound (Lemma 5, `diversity.tex:300-306`)**
   - **Source text**: States `|\Sigma_{\overline{\sigma}, \overline{\pi}}[(x_1, y_1), (x_2, y_2)]| ≥ (n-2)!/e^2 - 2(n-3)!/e^2`
     without a lower bound on `n`.
   - **Discrepancy**: At `n = 5`, taking `s₁ = (0 1)`, `s₂ = (0 1)(3 4)`, and `{p, q} = {(0,0), (1,1)}`
     yields zero permutations extending `{p, q}` while avoiding the graphs of `s₁` and `s₂`,
     whereas `(5 - 2)! / e^2 - 2 (5 - 3)! / e^2 = 2 / e^2 > 0`.
   - **Formalized counterexample**:
     `Papers.arxiv_2602_11796.doubleder_counterexample_fin_five` (`DoubleDerangement.lean`).
   - **Sharp repair**: `Papers.arxiv_2602_11796.doubleder` holds for all `200 ≤ n` (proved
     directly via a 2nd-order Bonferroni reduction in `DoubleDerangementBonferroni.lean` and
     alternating-sum estimates in `DoubleDerangementAnalytic.lean`, avoiding any unquantified
     asymptotic ménage citation).

5. **Spread Lemma (Theorem 7, `diversity.tex:433-438`)**
   - **Source text**: States Stoeckl's Spread Lemma for `n, k, r, m ≥ 1` and `δ > 0` without
     requiring `r δ > 1`.
   - **Discrepancy**: Without `1 < r δ`, the denominator `log₂(r δ)` can be non-positive; at
     `n = 1, k = 1, r = 1, m = 1, δ = 1/2` for `\FF = {{0}}`, `log₂(r δ) = -1` and
     `Pr[∃ F ∈ \FF : F ⊆ W] = 1/2 < 1 - (-2)^1 = 3`.
   - **Formalized counterexample**:
     `Papers.arxiv_2602_11796.spreadtheorem_unguarded_counterexample` (`Diversity.lean`).
   - **Sharp repair**: `Papers.arxiv_2602_11796.stoeckl_spread_lemma` (`SpreadLemma.lean`)
     adds the standard hypotheses `1 < r * δ` and `m * δ ≤ 1` (using `pBiasedMeasure` from
     `PaperLib.Combinatorics.BooleanFunction.SpreadThreshold`).

6. **Asymmetric spread approximation remainder bound (Theorem 9 (iii), `diversity.tex:467-468`)**
   - **Source text**: Item (iii) states `|\FF'_i| ≤ τ_i^{-q_i - 1} n_i!` for both `i ∈ {1, 2}`,
     where `n_2 = t - 1`, `|\Sigma_{n_1}| = (n - 1)!`, and `\FF_2` lives inside the family of
     `(t - 2)`-element partial permutations on `[2, t]`.
   - **Discrepancy**: The ambient family `partialPermsCard (t - 1) (t - 2)` has cardinality
     `(t - 1) * (t - 1)!`, not `(t - 1)!`. For every `n ≥ 2 ^ 1000`, taking `k = n / 2`,
     `t = k + 1` (`q₂ = 2`), and `\FF_2 = partialPermsCard (t - 1) (t - 2).starAt S` with `|S| = 3`
     gives `#\FF_2 = (k - 3) * (k - 3)! = (t - 4) * (t - 4)!`. If the literal remainder bound
     `|\FF'_2| ≤ τ_2^{-3} (t - 1)!` held, then since `τ_2^{-3} (t - 1)! ≤ (\log_{1.01} n)^6 (k - 3)! < #\FF_2`,
     `#\FF'_2 < #\FF_2`, forcing `\FF_2 \ \FF'_2` to be nonempty and yielding a covering core
     `B ∈ \m S_2` with `|B| ≤ q_2 = 2 < 3 = |S|`; its link `\FF_B(B)` then concentrates inside
     `T := S \ B ≠ ∅`, contradicting `τ_2`-homogeneity on `T`.
   - **Formalized counterexample**:
     `Papers.arxiv_2602_11796.thmapprox_literal_counterexample` (`SpreadApprox.lean`).
   - **Sharp repair**: `Papers.arxiv_2602_11796.thmapprox` (`SpreadApprox.lean`) uses the true
     ambient size `(t - 1) * (t - 1)!`, giving `(#\FF'_2 : ℝ) ≤ τ₂^{-(q₂ + 1)} * (t - 1) * (t - 1)!`;
     the downstream remainder bound `rem₂_card_le` still proves `#\FF'_2 ≤ (k - 1)!` cleanly.

7. **Parameter bound `q₂ ≤ 0.75 n` in Lemma 10 (`diversity.tex:499`)**
   - **Source text**: The proof of Lemma 10 claims
     `q₂ = \lceil 1.1(t - k) \rceil ≤ 0.75 n`.
   - **Discrepancy**: Inside Case 3 (`n ≤ 10000 k^2`, `k < t ≤ 4k`), for every `n ≥ 100` one
     can take `k = \lfloor (n + 3)/4 \rfloor` and `t = n`, giving `t ≤ 4k` while
     `q₂ = \lceil 1.1(n - k) \rceil > 0.75 n`.
   - **Formalized counterexample**:
     `Papers.arxiv_2602_11796.q2_literal_bound_counterexample` (`CaseThree.lean`).
   - **Sharp repair**: Since `t ≤ 4k` and `t ≤ n` give `t - k ≤ 3n/4`, the true bound
     `q₂ ≤ 0.83 n` (`|A₂| ≤ 0.83 n` for `n ≥ 2 ^ 1000`) still suffices in `leminters`
     (`SpreadApprox.lean`) because `1 - q₂ τ₁ / (n - q₁ - 1) ≥ 3/20`.
