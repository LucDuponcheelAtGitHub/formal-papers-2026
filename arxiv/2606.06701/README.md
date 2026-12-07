# Vanishing Coefficients in Products of Quintuple Products (`arXiv:2606.06701v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `0`-`sorry`, `0`-megatheorem Lean 4 formalization of *Vanishing Coefficients in Products
of Quintuple Products* by Taylor Daniels, Tim Huber, James McLaughlin, and Dongxi Ye
(`arXiv:2606.06701v1`, submitted `2026-06-04`).

## Source & Attribution

- **Source title:** *Vanishing Coefficients in Products of Quintuple Products*
- **Original authors:** Taylor Daniels, Tim Huber, James McLaughlin, Dongxi Ye
- **Original copyright:** Copyright (c) 2026 Taylor Daniels, Tim Huber, James McLaughlin, Dongxi Ye
- **Source identifier:** `arxiv:2606.06701v1` (`https://arxiv.org/abs/2606.06701v1`, year `2026`,
  submitted `2026-06-04`)
- **Source license:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`,
  `https://creativecommons.org/licenses/by/4.0/`; full legal code at
  `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Adapted work & modifications:** This directory and `Papers/arxiv_2606_06701.lean` constitute an
  adapted work (AI-generated Lean 4 formalization) translating and mechanically verifying the
  definitions, identities, theorems, corollary, examples, remarks, table, and repaired statements
  of the source article in Lean 4, released under `Apache-2.0` (`formalization.yaml`), using only
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No endorsement by the
  original authors is implied, and the original work is provided without warranties.

## Module Architecture

- `Papers/arxiv_2606_06701.lean`: Root umbrella module publicly importing all seven leaf modules.
- `Papers/arxiv_2606_06701/Defs.lean`: Bilateral $q$-Pochhammer bracket `bracketInf`, quintuple
  product `quintProd` (Eq. (1.2)), lattice exponent/sign maps (`F1`, `G1`, `vSub`,
  `subVec`, `F2`, `G2`, `fExpr`, `gExpr`), affine involution matrices and shift vectors
  (`A_case1`..`A_case4`, `b_case1`..`b_case4`), and genuine `LaurentSeries ℤ` / `PowerSeries ℤ`
  formal $q$-series carriers (`quintLaurent`, `quintProdLaurent`, `quintProdCoeff`,
  `qPochSelfPowerSeries`, `invQPochSelfPowerSeries`, `corProdLaurent`, `corProdCoeff`,
  `fourfoldLaurent`, `restrictedLaurent`).
- `Papers/arxiv_2606_06701/LatticeQuadratic.lean`: Rational symmetric $4 \times 4$ quadratic matrix
  representation `gExpr_eq_quadMatForm` (Eq. (2.1)), universal quadratic invariance
  reduction `gExpr_eq_of_quadMat_invariance`, full integrality and involution proofs for **Case 1**
  and **Case 2** (`case1_integrality`, `case1_involution_props`, `A_case2_eq_neg_A_case1`,
  `case2_integrality`, `case2_involution_props`), the numerical $p = 13$ display (`vSub_p13_tau9`),
  and all six rows of **Table 1** (`table1_p13`..`table1_p109`).
- `Papers/arxiv_2606_06701/LatticeInvolution.lean`: Full integrality and involution proofs for
  **Case 3** and **Case 4** (`case3_integrality`, `case3_involution_props`, `case4_integrality`,
  `case4_involution_props`), affine involution cancellation (`affine_involutive_of_props`,
  `restrictedLaurent_eq_zero_of_involution`), residue-class bijection
  (`G1_modEq_btau_iff_exists_subVec`, `coeff_fourfoldLaurent_ap_eq_coeff_restrictedLaurent`), and
  degenerate base-multiple vanishing (`quintLaurent_mul_eq_zero`).
- `Papers/arxiv_2606_06701/TripleAndQuintuple.lean`: **Theorem 1** (`jtpt_sq`, `jtpt_tri`, `jtpt`),
  **Theorem 2** (`quintProd_eq_tsum`, `quintProd_eq_bracketInf_trisection`, `qpt1`), repaired
  single-base and ten-factor product forms of Eq. (1.1) (`quintProd_mul_eq_ten_qPochhammerInf`,
  `quintProd_mul_eq_div_repaired`, `quintProd_mul_eq_div_repaired_real`), fourfold Jacobi sum
  (`quintProd_mul_qPochhammerInf_sq_eq_four_bracketInf`,
  `quintProd_mul_qPochhammerInf_sq_eq_tsum_G1`), and formal-to-analytic `HasSum` bridges
  (`hasSum_quintLaurent`, `hasSum_fourfoldLaurent`, `hasSum_laurentSeries_mul`,
  `hasSum_quintProdCoeff`, `eulerFunction_eq_qPochhammerInf`).
- `Papers/arxiv_2606_06701/FormalDissection.lean`: Formal `PowerSeries ℤ` stretching endomorphism
  (`stretchPowerSeries`), formal inverse $(q^d; q^d)_\infty^{-1}$ (`invQPochSelfPowerSeries`,
  nonnegativity `coeff_invQPochSelfPowerSeries_nonneg`, analytic convergence
  `hasSum_qPochSelfPowerSeries`, `hasSum_invQPochSelfPowerSeries`, `hasSum_corProdCoeff`), identity
  theorem for bounded-below Laurent series (`eq_zero_of_bddBelow_hasSum_zero_real`), formal fourfold
  product bridge (`quintProdLaurent_mul_qPochSq_eq_fourfoldLaurent`), $p$-dissection equivalences
  (`quintProdCoeff_ap_eq_zero_iff_fourfold`, `corProdCoeff_ap_eq_zero_iff_quintProdCoeff`), and the
  sharp non-negative Taylor criterion (`quintLaurent_coeff_eq_zero_of_neg`,
  `coeff_eq_zero_of_neg_of_two_mul_le`, `hasSum_nat_of_two_mul_le`).
- `Papers/arxiv_2606_06701/MainTheorem.lean`: **Theorem 3** (`mainthm_part1`, `mainthm_part2`,
  `eq_quintProdCoeff_of_hasSum_real`, `mainthm`, `mainthm_normedField`), **Example 1**
  (`exthem1_part1`, `exthem1_part2`), **Remark 3** (`quintLaurent_superlacunary`), **Corollary 1**
  (`maincor_part1`, `maincor_part2`, `maincor`, `maincor_normedField`), **Example 2**
  (`corProd_eq_eight_qPochhammerInf`, `excor1_part1`, `excor1_part2`), **Remark 4**
  (`remark4_excor1_nonvanishing`), and **Concluding Remarks** low-degree verifications
  (`concluding_triple_p31_t0`, `concluding_quadruple_p41_t0`).
- `Papers/arxiv_2606_06701/Counterexamples.lean`: Shared-carrier disproofs
  (`anqn_quotient_counterexample`, `mainthmeq1_taylor_pole_counterexample`,
  `maincoreq1_taylor_pole_counterexample`, `excor1_part1_q26_typo_counterexample`) witnessing the
  three printed source discrepancies documented in `## Formalization Notes` below.

## Paper-to-Lean Correspondence

| Paper item | TeX label / lines | Lean declaration(s) |
| :--- | :--- | :--- |
| Quintuple product $Q(z, q)$ | Eq. (1.2) (`qtpzqdef`, `:156`) | `Papers.arxiv_2606_06701.quintProd`, `quintProd_eq_div`, `quintProd_eq_bracketInf_mul` |
| Product expansion of $Q(q^{bm}, q^p) Q(q^{bn}, q^p)$ | Eq. (1.1) (`anqn`, `:159–161`) | `Papers.arxiv_2606_06701.quintProd_mul_eq_ten_qPochhammerInf`, `quintProd_mul_eq_div_repaired`, `quintProd_mul_eq_div_repaired_real` |
| **Theorem 1** (Jacobi triple product) | Theorem 1 (`jtpt`), Eqs. (1.3)–(1.4) (`6t1eq`, `eq:TripleProduct`, `:192–201`) | `Papers.arxiv_2606_06701.jtpt_sq`, `jtpt_tri`, `jtpt` |
| **Theorem 2** (Watson quintuple product) | Theorem 2 (`qpt1`), Eq. (1.5) (`qpideq`, `:205–210`) | `Papers.arxiv_2606_06701.quintProd_eq_tsum`, `quintProd_eq_bracketInf_trisection`, `qpt1` |
| **Theorem 3** (Main vanishing progressions) | Theorem 3 (`mainthm`), Eqs. (1.6)–(1.8) (`mainthmeq1`–`mainthmeq3`, `:213–231`, `:445–466`) | `Papers.arxiv_2606_06701.mainthm_part1`, `mainthm_part2`, `eq_quintProdCoeff_of_hasSum_real`, `mainthm`, `mainthm_normedField` |
| Fourfold Jacobi sum & residue dissection | Eqs. (1.9)–(1.11) (`vsubeq`–`F2gsum`, `:239–278`) | `Papers.arxiv_2606_06701.quintProd_mul_qPochhammerInf_sq_eq_tsum_G1`, `quintProdLaurent_mul_qPochSq_eq_fourfoldLaurent`, `G1_modEq_btau_iff_exists_subVec`, `coeff_fourfoldLaurent_ap_eq_coeff_restrictedLaurent` |
| Affine involution framework & quadratic matrix | Eqs. (1.12)–(1.16), Eq. (2.1) (`bfmap`–`eq:g(x)MatForm`, `:282–336`) | `Papers.arxiv_2606_06701.affine_involutive_of_props`, `restrictedLaurent_eq_zero_of_involution`, `gExpr_eq_quadMatForm`, `gExpr_eq_of_quadMat_invariance` |
| Numerical $p = 13$ substitution & **Table 1** | Table 1 (`tab1`, `:341–435`) | `Papers.arxiv_2606_06701.vSub_p13_tau9`, `table1_p13`, `table1_p29`, `table1_p37`, `table1_p53`, `table1_p61`, `table1_p109` |
| **Case 1** & **Case 2** + **Remark 1** | `:473–528` | `Papers.arxiv_2606_06701.case1_integrality`, `case1_involution_props`, `A_case2_eq_neg_A_case1`, `case2_integrality`, `case2_involution_props` |
| **Case 3** & **Case 4** + **Remark 2** | Eqs. (3.2)–(3.3) (`mainthmprf2case3`, `mainthmprf2case4`, `:537–604`) | `Papers.arxiv_2606_06701.case3_integrality`, `case3_involution_props`, `case4_integrality`, `case4_involution_props` |
| **Example 1** ($p = 37$ and $p = 29$) | Example 1 (`exthem1`, `:610–639`) | `Papers.arxiv_2606_06701.exthem1_part1`, `exthem1_part2` |
| **Remark 3** (Ono–Robins superlacunarity) | `:641–647` | `Papers.arxiv_2606_06701.quintLaurent_superlacunary` |
| **Corollary 1** (Quotient by $(q^p; q^p)_\infty^2$) | Corollary 1 (`maincor`), Eqs. (4.1)–(4.3) (`maincoreq1`–`maincoreq3`, `:653–674`) | `Papers.arxiv_2606_06701.maincor_part1`, `maincor_part2`, `maincor`, `maincor_normedField` |
| **Example 2** ($p = 37$ and $p = 29$, $b = 1$) | Example 2 (`excor1`, `:680–697`) | `Papers.arxiv_2606_06701.corProd_eq_eight_qPochhammerInf`, `excor1_part1`, `excor1_part2` |
| **Remark 4** (Nonvanishing coefficients in Example 2) | `:699–701` | `Papers.arxiv_2606_06701.remark4_excor1_nonvanishing` |
| **Concluding Remarks** ($p = 31$ triple & $p = 41$ quadruple) | `:711–726` | `Papers.arxiv_2606_06701.concluding_triple_p31_t0`, `concluding_quadruple_p41_t0` |

## Formalization Notes

### 1. Single-Base Quotient Formula in the Abstract and Equation (1.1)

In `quintupleprodvanish642026matrixproof.tex:131` (Abstract) and
`:159` (Eq. (1.1), `anqn`), the single-base $q$-Pochhammer quotient for
$Q(q^{bm}, q^p) Q(q^{bn}, q^p)$ is printed as
$$\frac{(q^{2bm}, q^{p-2bm}; q^{2bn}, q^{p-2bn}; q^p)_\infty}{(q^p, -q^{bm}, -q^{p-bm}, -q^{bn}, -q^{p-bn}; q^p)_\infty^2},$$
with a semicolon in place of a comma between $q^{p-2bm}$ and $q^{2bn}$, the factor
$(q^p; q^p)_\infty^2$ placed in the denominator instead of the numerator, and the four negative-sign
factors $(-q^{bm}, -q^{p-bm}, -q^{bn}, -q^{p-bn}; q^p)_\infty$ squared in the denominator instead
of appearing to the first power (from multiplying two instances of Eq. (1.2), `qtpzqdef`).

- **Shared-carrier disproof:** `Papers.arxiv_2606_06701.anqn_quotient_counterexample` (in
  `Papers/arxiv_2606_06701/Counterexamples.lean`) disproves the printed quotient at
  $p = 5$, $m = 2$, $n = 1$, $b = 1$, $q = 1/2 \in (0, 1)$.
- **Repaired theorems:** `Papers.arxiv_2606_06701.quintProd_mul_eq_div_repaired` and
  `Papers.arxiv_2606_06701.quintProd_mul_eq_div_repaired_real` (in
  `Papers/arxiv_2606_06701/TripleAndQuintuple.lean`) prove the exact identity
  $$Q(q^{bm}, q^p) Q(q^{bn}, q^p) = \frac{(q^{2bm}, q^{p-2bm}, q^{2bn}, q^{p-2bn}; q^p)_\infty (q^p; q^p)_\infty^2}{(-q^{bm}, -q^{p-bm}, -q^{bn}, -q^{p-bn}; q^p)_\infty}.$$

### 2. Bilateral Laurent Support vs. Non-Negative Taylor Summation for Large Scaling Parameter $b$

In `quintupleprodvanish642026matrixproof.tex:159` (Eq. (1.1), `anqn`),
`:215` and `:448` (Eq. (1.6), `mainthmeq1`), `:613` and `:625` (**Example 1**), and `:660`
(Eq. (4.1), `maincoreq1`), the generating functions for arbitrary integers $b > 0$ are written as
one-sided Taylor sums $\sum_{t = 0}^\infty a_t q^t$ and $\sum_{t = 0}^\infty c_t q^t$ (while the
conclusion quantifies over all integers $t \in \mathbb{Z}$). When $2 b m > p$ or $2 b n > p$ with
$p \nmid b$, the $k = -1$ term of Eq. (1.5) (`qpideq`) has exponent $p - 2 b m < 0$ (or
$p - 2 b n < 0$), producing nonzero negative powers of $q$ (a Laurent pole at $q = 0$).

- **Shared-carrier disproofs:** `Papers.arxiv_2606_06701.mainthmeq1_taylor_pole_counterexample`
  and `Papers.arxiv_2606_06701.maincoreq1_taylor_pole_counterexample` (in
  `Papers/arxiv_2606_06701/Counterexamples.lean`) prove at $p = 5 = 2^2 + 1^2$, $b = 2$ that the
  $q^{-3}$ Laurent coefficient equals $-1 \ne 0$ in both products and that no $\mathbb{N}$-indexed
  Taylor series $\sum_{t = 0}^\infty a_t q^t$ converges to either product across $q \in (0, 1)$.
- **Repaired theorems:** `Papers.arxiv_2606_06701.hasSum_quintProdCoeff`,
  `Papers.arxiv_2606_06701.hasSum_corProdCoeff`, `Papers.arxiv_2606_06701.mainthm`,
  `Papers.arxiv_2606_06701.mainthm_normedField`, `Papers.arxiv_2606_06701.maincor`, and
  `Papers.arxiv_2606_06701.maincor_normedField` establish the unconditional bilateral Laurent
  expansions and arithmetic-progression vanishing for all $b > 0$ and $t \in \mathbb{Z}$, while
  `Papers.arxiv_2606_06701.coeff_eq_zero_of_neg_of_two_mul_le` and
  `Papers.arxiv_2606_06701.hasSum_nat_of_two_mul_le` prove that the expansion reduces to a
  standard $\mathbb{N}$-indexed Taylor series whenever $2 b m \le p$ and $2 b n \le p$ (including
  $b = 1$, where $2 m < m^2 + n^2 = p$ and $2 n < p$ for all primes $p \equiv 1 \pmod 4$).

### 3. Exponent Typo $q^{26}$ for $q^{36}$ in Example 2, Part (1)

In `quintupleprodvanish642026matrixproof.tex:683` (**Example 2(1)**), the infinite product for
$Q(q, q^{37}) Q(q^6, q^{37}) / (q^{37}; q^{37})_\infty^2$
is written as $(q, q^6, q^{31}, q^{26}; q^{37})_\infty (q^{25}, q^{35}, q^{39}, q^{49}; q^{74})_\infty$,
with $q^{26}$ printed in place of $q^{37 - 1} = q^{36}$.

- **Shared-carrier disproof:** `Papers.arxiv_2606_06701.excor1_part1_q26_typo_counterexample` (in
  `Papers/arxiv_2606_06701/Counterexamples.lean`) disproves the printed $q^{26}$ product at
  $q = 1/2 \in (0, 1)$.
- **Repaired theorem:** `Papers.arxiv_2606_06701.excor1_part1` (in
  `Papers/arxiv_2606_06701/MainTheorem.lean`) proves the exact identity with $q^{36}$, together
  with its convergent $\mathbb{N}$-indexed Taylor expansion and the vanishing progressions
  $a_{37 t + 22} = a_{37 t + 19} = 0$ for all $t \in \mathbb{Z}$.
