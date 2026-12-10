# Formalization of `arXiv:2608.15558`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A counterexample to the Tang--Zhang Schatten norm conjecture and sharp positive results* (`arXiv:2608.15558`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2608_15558`.

## Source & Attribution

- **Title**: *A Counterexample to the Tang Zhang Schatten Norm Conjecture and Sharp Positive Results*
- **Author(s)**: Zijian Zeng, Houde Liu, Kurunathan Ratnavelu
- **Copyright**: Copyright © 2026 Zijian Zeng, Houde Liu, Kurunathan Ratnavelu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15558 (`arXiv:2608.15558v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

Every compiled definition, intermediate lemma, proposition, theorem, corollary, and remark in `paper.tex` (`arXiv:2608.15558`) is formalized faithfully on canonical `Matrix`, `CFC.abs`, `CFC.sqrt`, `unitaryGroup`, `EuclideanSpace`, and `Matrix.schattenNorm` carriers under standard Lean axioms:

1. **Definitions, Best Constants, and `p = 1` Benchmark (`§1`)**:
   - `tangZhangRoot`, `tangZhangConst`, and `tangZhangInner` (`\eqref{eq:root-general}`, `\eqref{eq:TZ}`), along with uniqueness of `x_{p,m} > 1` for `1 < p` and `1 ≤ m` and `1 < C^TZ_{p,m}` for `2 ≤ m`.
   - `schattenAbsConstFixed`, `schattenAbsConst`, `schattenAbsRankOneConstFixed`, `schattenAbsRankOneConst`, `opNormAbsConstFixed`, `opNormAbsConst`, `opNormAbsRankOneConstFixed`, `opNormAbsRankOneConst`, and `schattenAbsConst_one` (`c_1(m) = 1`).
   - `tangZhangConst_le_schattenAbsConst`: general lower bound `C^TZ_{p,m} ≤ c_p(m)` for all `1 < p` and `m ≥ 2` via equiangular rank-one families.
2. **Exact Counterexample (`thm:counterexample`, `§2`)**:
   - `exists_counterexample_fin_two_real`, `exists_counterexample_fin_two`, and `not_tangZhangConjecture`: explicit real `2 × 2` rank-one pair `(A₁, A₂)` at `p = 3 / 2` verified via the seven rational certificates `\eqref{eq:cert1}`–`\eqref{eq:cert7}` placing the attained ratio strictly above `207 / 200` and `C^TZ_{3/2,2}` strictly below `207 / 200`.
3. **Sharp Rank-One Bound and `p = ∞` Endpoint (`thm:rank-one`, `cor:rank-one-infinity`, `§3`)**:
   - `schattenNorm_rankOne_sum_le`, `schattenAbsRankOneConstFixed_eq_tangZhangConst`, `schattenAbsRankOneConst_eq_tangZhangConst`, `schattenNorm_rankOne_sum_eq_iff`, `schattenNorm_rankOne_sum_eq_iff_symm`, and `card_le_of_schattenNorm_rankOne_sum_eq`: sharp constant `C^TZ_{p,m}` for rank-at-most-one summands (`2 ≤ p < ∞`, `m ≥ 2`), complete equality classification (common input/output unitaries, positive scale, phase changes, equiangular frame with inner product `s_{p,m}`), and `n ≥ m` dimension necessity.
   - `l2_opNorm_rankOne_sum_le`, `opNormAbsRankOneConstFixed_eq_sqrt`, `opNormAbsRankOneConst_eq_sqrt`, `l2_opNorm_rankOne_sum_eq_iff`, `l2_opNorm_rankOne_sum_eq_iff_symm`, and `card_le_of_l2_opNorm_rankOne_sum_eq`: `p = ∞` operator-norm bound with sharp constant `√m`, orthonormal equality classification up to unitary/scale/phase symmetries, and `n ≥ m` necessity.
4. **Full General-Matrix Case `m = 2, p = 4` (`thm:p4`, `§4`)**:
   - `schattenNorm_add_pow_four_le_tangZhangConst`, `schattenNorm_add_pow_four_le_tangZhangRoot`, `schattenNorm_add_le_tangZhangConst`, `exists_p4_extremal`, `schattenAbsConstFixed_four_two`, `schattenAbsConst_four_two`, and `exists_p4_extremal_direct_sum`: full sharp bound for arbitrary complex square matrices `A, B` (`c_4(2) = C^TZ_{4,2}`), attainment for `n ≥ 2`, and orthogonal direct-sum equality families for any block count `k ≥ 1`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2608_15558.Defs` | Modulus positivity/Loewner monotonicity, universal bounds, `tangZhangRoot`, `tangZhangConst`, `tangZhangInner` |
| `Papers.arxiv_2608_15558.BestConstants` | Fixed/dimension-free best constants, supremum APIs, `c_1(m) = 1`, `TangZhangConjecture` |
| `Papers.arxiv_2608_15558.RankOneOuter` | Rank-one outer products `u v*`, factorization equivalence, `ℝ → ℂ` bridges, equiangular frames |
| `Papers.arxiv_2608_15558.Counterexample` | Section 2 `2 × 2` counterexample, rational certificates `\eqref{eq:cert1}`–`\eqref{eq:cert7}`, `not_tangZhangConjecture` |
| `Papers.arxiv_2608_15558.RankOneScalar` | Scalar profile `F_{p,m}(y)` maximization and convexity denominator bounds with equality |
| `Papers.arxiv_2608_15558.RankOneGram` | Column-weighted Gram factorization, Schatten trace reductions, trace-Rayleigh and spectral equality |
| `Papers.arxiv_2608_15558.RankOne` | Section 1 (`1 < p`) equiangular lower bounds, Section 3 `thm:rank-one`, and `cor:rank-one-infinity` |
| `Papers.arxiv_2608_15558.P4Scalar` | Section 4 rational optimization of `Φ(z, s)` and `f(s)` at `s₀`, links to `tangZhangRoot 4 2` |
| `Papers.arxiv_2608_15558.P4` | Unitary polar factorization, noncommutative trace bounds, `thm:p4`, sharpness, direct-sum extremals |
| `Papers.arxiv_2608_15558` | Root module re-exporting all formalization modules |

## Related formalizations

- [https://github.com/77ig/tang-zhang-schatten-disproof](https://github.com/77ig/tang-zhang-schatten-disproof) — Independent Lean 4 formalization (Disproof of the Tang-Zhang Schatten p = 3/2 Norm Conjecture) of arXiv:2608.15558.
