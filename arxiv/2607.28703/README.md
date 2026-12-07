# Costs of Arbitrary Real Matrix Factorizations for Pure-DP Continual Counting

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of
**Awnon Bhowmik** and **Mahmudul Hasan**, *Costs of Arbitrary Real Matrix Factorizations for
Pure-DP Continual Counting* (`arXiv:2607.28703v2`).

## Source & Attribution

- **Title**: *Costs of Arbitrary Real Matrix Factorizations for Pure-DP Continual Counting*
- **Author(s)**: Awnon Bhowmik, Mahmudul Hasan
- **Copyright**: Copyright © 2026 Awnon Bhowmik, Mahmudul Hasan (retained under CC BY 4.0).
- **Source**: [`https://arxiv.org/abs/2607.28703`](https://arxiv.org/abs/2607.28703)
  (`arXiv:2607.28703v2`); arXiv cs.CR, cs.DS, math.FA (2026); source file
  `Paper.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules
  ([`Papers/arxiv_2607_28703.lean`](Papers/arxiv_2607_28703/) and the modules under
  `Papers/arxiv_2607_28703/`) and companion [`README.md`](README.md) are an AI-generated
  mathematical formalization adapted from the source preprint. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Scope

- **Scope**: Every formalizable definition, lemma, proposition, theorem, corollary, and
  mathematical remark in `Paper.tex` (`arXiv:2607.28703v2`) is formalized
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, and
  zero custom axioms.

## Section-to-Module Mapping

| Source location (`Paper.tex`, `arXiv:2607.28703v2`) | Topic / Statement | Lean module & main declaration(s) |
|:--- |:--- |:--- |
| Sec. 1, Eq. (1.1) | Lower-triangular prefix-sum matrix $T_n$, determinant $1$, rank $n$ | [`Prelims.lean`](Papers/arxiv_2607_28703/Prelims.lean): `Papers.arxiv_2607_28703.prefixMatrix`, `det_prefixMatrix`, `rank_prefixMatrix` |
| Sec. 1, Eqs. (1.2)–(1.3) | Pure-DP matrix factorization costs $c_{\mathrm{F}}(M)$ and $c_2(M)$ | [`Prelims.lean`](Papers/arxiv_2607_28703/Prelims.lean): `Papers.arxiv_2607_28703.cfrob`, `Papers.arxiv_2607_28703.ctwo` |
| Sec. 1.1, Thm. 1.1 (Eq. (1.4)) | $c_{\mathrm{F}}(T_n), c_2(T_n) = \Theta((\log(n + 1))^{3/2})$ for $n \ge 1$ | [`MainResults.lean`](Papers/arxiv_2607_28703/MainResults.lean): `Papers.arxiv_2607_28703.prefixMatrix_factorization_order` |
| Sec. 1.1, Cor. 1.2 & App. D, Cor. D.3 | Pure $\varepsilon$-DP and $\Theta(\log^3(n + 1) / \varepsilon^2)$ optimized $\mathrm{MaxSE}$ and $\mathrm{MeanSE}$ | [`MainResults.lean`](Papers/arxiv_2607_28703/MainResults.lean): `Papers.arxiv_2607_28703.optimized_squared_error_order` |
| Sec. 1.1, Thm. 1.3 & App. D, Thm. D.2 | Fixed-$p$ phase diagram for $\mathfrak{n}_p(T_n)$ across $0 < p < 1$ | [`FenwickUpperBound.lean`](Papers/arxiv_2607_28703/FenwickUpperBound.lean): `Papers.arxiv_2607_28703.nuclearPower_prefixMatrix_phase_diagram` |
| Sec. 1.2, Eqs. (1.8)–(1.9) | Euclidean factorization costs $\gamma_{\mathrm{F}}(M) \le c_{\mathrm{F}}(M)$ and $\gamma_2(M) \le c_2(M)$ | [`Prelims.lean`](Papers/arxiv_2607_28703/Prelims.lean): `Papers.arxiv_2607_28703.gammaFrob`, `gammaTwo`, `gammaFrob_le_cfrob`, `gammaTwo_le_ctwo` |
| Sec. 1.4 | Ordering $\inf \mathrm{MeanSE} \le \inf \mathrm{MaxSE}$ | [`MainResults.lean`](Papers/arxiv_2607_28703/MainResults.lean): `Papers.arxiv_2607_28703.inf_meanSE_le_inf_maxSE` |
| Sec. 3.1, Eqs. (3.1)–(3.2) | Matrix norms $\|M\|_{2 \to \infty}$, $\|M\|_{1 \to 1}$, $\|L\|_{\mathrm{F}}/\sqrt{n} \le \|L\|_{2 \to \infty}$, and $c_{\mathrm{F}} \le c_2$ | [`Prelims.lean`](Papers/arxiv_2607_28703/Prelims.lean): `Papers.arxiv_2607_28703.normTwoToInfty`, `normOneToOne`, `frobDivSqrt_le_normTwoToInfty`, `cfrob_le_ctwo` |
| Sec. 3.2, Def. 3.1 | Unit-$\ell_1$ stream adjacency and pure $\varepsilon$-differential privacy | [`PrivacyAndError.lean`](Papers/arxiv_2607_28703/PrivacyAndError.lean): `Papers.arxiv_2607_28703.AdjacentStreams`, `Papers.arxiv_2607_28703.IsPureStreamDP` |
| Sec. 3.2, Lem. 3.2 & Sec. 3.3, Rem. 3.4 | $\ell_1$-sensitivity $\|R\|_{1 \to 1}$ over $\mathbb{R}^n$ and over binary streams $\{0, 1\}^n$ | [`PrivacyAndError.lean`](Papers/arxiv_2607_28703/PrivacyAndError.lean): `l1Sensitivity_eq_normOneToOne`; [`MainResults.lean`](Papers/arxiv_2607_28703/MainResults.lean): `binary_adjacent_l1Sensitivity_eq_normOneToOne` |
| Sec. 3.2, Eq. (3.5) & Prop. 3.3 | Laplace matrix mechanism $\mathcal{M}_{L,R}$ is a pure $\varepsilon$-DP probability kernel | [`PrivacyAndError.lean`](Papers/arxiv_2607_28703/PrivacyAndError.lean): `Papers.arxiv_2607_28703.laplaceMatrixMechanism`, `isPureStreamDP_laplaceMatrixMechanism` |
| Sec. 3.3, Eqs. (3.6)–(3.7), Prop. 3.5, Rem. 3.6 | Exact $\mathrm{MaxSE}$, $\mathrm{MeanSE}$, and infimum formulas $2 c_2^2 / \varepsilon^2$, $2 c_{\mathrm{F}}^2 / \varepsilon^2$ | [`PrivacyAndError.lean`](Papers/arxiv_2607_28703/PrivacyAndError.lean): `maxSE_laplaceMatrixMechanism`, `meanSE_laplaceMatrixMechanism`, `inf_maxSE_laplaceMatrixMechanism`, `inf_meanSE_laplaceMatrixMechanism`, `laplaceMatrixMechanism_two_witness` |
| Sec. 3.4, Def. 3.8, Eq. (3.12), Prop. 3.9 | Finite and Grothendieck countable $p$-nuclear powers coincide for $0 < p < 1$ | [`Prelims.lean`](Papers/arxiv_2607_28703/Prelims.lean): `Papers.arxiv_2607_28703.finiteNuclearPower`, `grothendieckNuclearPower`, `finiteNuclearPower_eq_grothendieckNuclearPower` |
| Sec. 3.5, Def. 3.10 & App. B, Eqs. (B.1)–(B.2) | Aggregate column width $D_k(A)$ and nuclear-norm approximation identity | [`Prelims.lean`](Papers/arxiv_2607_28703/Prelims.lean): `Papers.arxiv_2607_28703.aggregateColumnWidth`, `nuclearOneNorm`, `aggregateColumnWidth_eq_inf_nuclearOneNorm_sub` |
| App. A, Lem. A.1, Lem. A.2, Rem. A.3 | Two-sided prefix width $D_k(T_n) \asymp n^{3/2}/\sqrt{k}$ ($1 \le k \le n/16$) and $\ell_1$/$\ell_2$ counterexample | [`PrefixWidth.lean`](Papers/arxiv_2607_28703/PrefixWidth.lean): `aggregateColumnWidth_prefixMatrix_ge`, `aggregateColumnWidth_prefixMatrix_le`; [`MainResults.lean`](Papers/arxiv_2607_28703/MainResults.lean): `not_sum_ge_sqrt_mul_sum_sq_unit` |
| App. B, Lem. B.2, Lem. B.3, Thm. B.4 | Rank-one tail width bound, discrete reverse Hardy inequality, and width obstruction | [`WidthObstruction.lean`](Papers/arxiv_2607_28703/WidthObstruction.lean): `aggregateColumnWidth_le_sum_tail`, `sum_Ico_rpow_neg_mul_sum_tail_le`, `sum_rpow_neg_mul_aggregateColumnWidth_le_nuclearPower` |
| App. C, Thm. C.1, Thm. C.2, Rem. C.4 | Critical lower bound $\mathfrak{n}_{2/3}(T_n) \ge c_{\mathrm{N}} n \log(n+1)$ and finite/countable factorization lower bounds | [`CriticalLowerBound.lean`](Papers/arxiv_2607_28703/CriticalLowerBound.lean): `nuclearPower_two_thirds_prefixMatrix_ge`, `cfrob_prefixMatrix_ge`, `ctwo_prefixMatrix_ge`, `countable_factorization_lower_bound` |
| App. D, Lem. D.1, Thm. D.2, Cor. D.3 | Dyadic Fenwick interval factorization upper bounds, three-regime phase diagram, and error orders | [`FenwickUpperBound.lean`](Papers/arxiv_2607_28703/FenwickUpperBound.lean): `fenwickL`, `fenwickR`, `fenwickL_mul_fenwickR`, `fenwick_upper_bounds`, `nuclearPower_prefixMatrix_phase_diagram`; [`MainResults.lean`](Papers/arxiv_2607_28703/MainResults.lean): `optimized_squared_error_order` |
| Umbrella | Combined public exports | [`Papers/arxiv_2607_28703.lean`](Papers/arxiv_2607_28703/) |

## Formalization Notes

All numbered definitions, lemmas, propositions, theorems, and corollaries in `Paper.tex` are
formalized faithfully without substantive mathematical adjustments. Matrix and vector indices use
standard Lean 0-based `Fin n` coordinates, and the finite-vector $\ell_1$ norm `vecL1Norm` is
defined locally in [`Prelims.lean`](Papers/arxiv_2607_28703/Prelims.lean).
