# On a Quadratic Relation Between Stanley–Wilf Limits and Füredi–Hajnal Limits

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohamed Omar, *On a Quadratic Relation Between Stanley-Wilf limits and Füredi-Hajnal limits* (`arXiv:2602.17401v2`). All definitions, intermediate estimates, cited combinatorics prerequisites, and main theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On a Quadratic Relation Between Stanley-Wilf Limits and Füredi-Hajnal Limits*
- **Author(s)**: Mohamed Omar
- **Copyright**: Copyright © 2026 Mohamed Omar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.17401 (`arXiv:2602.17401v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Scope

For a nonempty $k \times k$ permutation matrix $P$ ($k \ge 1$), let $S_P(n)$ denote the number of $n \times n$ permutation matrices avoiding $P$ and let $\mathrm{ex}(n, P)$ denote the maximum number of $1$-entries in an $n \times n$ $0$–$1$ matrix avoiding $P$. Their exponential and linear growth rates are the Stanley–Wilf limit and Füredi–Hajnal limit

$$
s_P = \lim_{n \to \infty} S_P(n)^{1/n}, \qquad c_P = \lim_{n \to \infty} \frac{\mathrm{ex}(n, P)}{n}.
$$

Cibulka established the universal quadratic bound $s_P \le 2.88\, c_P^2$. By contracting $t \times t$ blocks of $(tn) \times (tn)$ permutation matrices and optimizing over the block size $t \ge 1$, Omar defines for $c > 0$

$$
F(c) = \inf_{t \in \mathbb{N}_{\ge 1}} \frac{(t!)^{1/t}\, 15^{c/t}}{c}
$$

and proves $s_P \le F(c_P)\, c_P^2$, where $F(c) = \log 15 + o(1)$ as $c \to \infty$ and $F(c) < 2.88$ for every $c \ge 17$. In Table 1 (`main__8_.tex`, line 95), $F(100) \approx 2.7453134$ is printed rounded to four decimal places as $2.7453$; `contractionFactor_hundred_eq`, `contractionFactor_hundred_bounds`, and `contractionFactor_table_values` certify the exact minimizer $t = 274$, $2.7453 < F(100) < 2.74532$, and $\lvert F(c) - \text{table}\rvert < 5 \times 10^{-5}$ for every row of Table 1.

All declarations live in `namespace Papers.arxiv_2602_17401`:

| Source Section / Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1: Matrix & permutation pattern avoidance, canonical `PatternPerm` & `BoolMatrix` bridge, $S_P(n) = \lvert\mathrm{Av}_n(\pi)\rvert$, $\mathrm{ex}(n, P)$ | `Papers.arxiv_2602_17401.MatrixPattern` | `IsZeroOneMatrix`, `IsPermMatrix`, `toBoolMatrix`, `ofBoolMatrix`, `MatrixContains`, `MatrixAvoids`, `matrixContains_iff_submatrix_le`, `matrixContains_permMatrix_iff`, `matrixContains_permMatrix_iff_orderIso`, `stanleyWilfCount`, `stanleyWilfCount_permMatrix_eq_card_avoidsFinset`, `extremalOnes` |
| Section 1: Superadditivity & Marcus–Tardos linear bound $\mathrm{ex}(n, P) = O(n)$ | `Papers.arxiv_2602_17401.MarcusTardos` | `extremalOnes_add_le`, `card_avoidingZeroOneMatrices_mul_le`, `stanleyWilfCount_mul_le`, `nat_extremalOnes_le_furediHajnalConst_mul`, `exists_linear_bound_extremalOnes` |
| Section 1 & Section 3: Block-contraction constant $F(c)$, Robbins' Stirling bounds, & asymptotics | `Papers.arxiv_2602_17401.ContractionFactor` | `contractionFactor`, `log_fifteen_le_contractionFactor`, `log_factorial_div_le`, `factorial_rpow_inv_le`, `le_factorial_rpow_inv`, `tendsto_contractionFactor_atTop`, `contractionFactor_sub_log_isLittleO` |
| Section 1 & Section 3: Threshold bound $F(c) < 2.88$ for $c \ge 17$ via $H(c)$ on $[17, 18]$ and $q(u)$, $R(u)$ for $c \ge 18$ | `Papers.arxiv_2602_17401.ContractionFactorBounds` | `fortyEightBlockBound`, `contractionFactor_le_fortyEightBlockBound`, `fortyEightBlockBound_le_max_endpoints`, `fortyEightBlockBound_seventeen_bounds`, `fortyEightBlockBound_eighteen_bounds`, `contractionFactor_lt_two_point_eight_eight_of_le_eighteen`, `stirlingMainFactor`, `stirlingRemFactor`, `contractionFactor_le_stirlingMainFactor_mul_stirlingRemFactor`, `stirlingMainFactor_monotoneOn`, `stirlingRemFactor_antitoneOn`, `stirlingMainFactor_three_mul_stirlingRemFactor_fiftyFour_bounds`, `contractionFactor_lt_two_point_eight_eight_of_eighteen_le`, `contractionFactor_lt_two_point_eight_eight`, `contractionFactor_seventeen_lt` |
| Section 1: Table 1 exact minimizers & 4-decimal rounding bounds | `Papers.arxiv_2602_17401.ContractionFactorTable` | `contractionFactor_seventeen_eq`, `contractionFactor_hundred_eq`, `contractionFactor_hundred_bounds`, `contractionFactor_table_values` |
| Sections 2–3: Uniform $t$-block contraction & lift counting bound | `Papers.arxiv_2602_17401.MatrixPattern` | `blockInterval`, `blockContract`, `blockContract_apply_eq_one_iff_contractBlocks`, `toBoolMatrix_blockContract`, `matrixAvoids_blockContract`, `matrixContains_of_matrixContains_blockContract`, `permLifts`, `stanleyWilfCount_le_sum_card_permLifts`, `rowOnesFinset`, `card_permLifts_le_rowOnes_prod`, `card_permLifts_le` |
| Sections 1–3: Limits $c_P$ and $s_P$, Klazar's bound, quadratic bound, threshold corollary, & benchmarks | `Papers.arxiv_2602_17401.MainResults` | `furediHajnalLimit`, `tendsto_furediHajnalLimit`, `card_avoidingZeroOneMatrices_le`, `stanleyWilfLimit`, `tendsto_stanleyWilfLimit`, `stanleyWilfLimit_permMatrix_eq_patternPerm_stanleyWilfLimit`, `stanleyWilfCount_rpow_le`, `stanleyWilfLimit_le_contractionFactor_mul_sq`, `stanleyWilfLimit_le_sInf_contraction`, `quadratic_stanleyWilf_bound_and_asymptotics`, `stanleyWilfLimit_le_and_contractionFactor_lt_of_seventeen_le`, `stanleyWilfLimit_le_of_eighteen_le`, `furediHajnalLimit_permMatrix_one_two`, `stanleyWilfLimit_perm213`, `exists_nonmonotone_permMatrix_seventeen_le_witness`, `exists_nonmonotone_patternPerm_seventeen_le_witness` |
