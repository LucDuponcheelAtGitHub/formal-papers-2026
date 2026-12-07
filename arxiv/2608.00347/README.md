# Ljunggren--Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients (`arXiv:2608.00347`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **all** compiled definitions, lemmas, propositions, theorems, corollaries, and conjecture implications in Kevin Calderon, *"Ljunggren--Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients"*, `arXiv:2608.00347` (`reccongruencestex.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Ljunggren--Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients*
- **Author(s)**: Kevin Calderon
- **Copyright**: Copyright © 2026 Kevin Calderon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00347 (`arXiv:2608.00347v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Open conjectures `conj:omega-moments` (`Papers.arxiv_2608_00347.OmegaMomentsConjecture`) and `conj:omega-ljunggren` (`Papers.arxiv_2608_00347.OmegaLjunggrenConjecture`) for arbitrary imaginary quadratic orders are defined as `Prop` predicates, and the paper's implication `conj:omega-moments` $\Rightarrow$ `conj:omega-ljunggren` is proved as `Papers.arxiv_2608_00347.omegaLjunggrenConjecture_of_omegaMomentsConjecture` taking `(hmom : OmegaMomentsConjecture a b p)` as an explicit hypothesis. (Conjecture `conj:omega-bailey` is proved unconditionally as `Papers.arxiv_2608_00347.conj_omega_bailey`.)

## Modules

- `Papers/arxiv_2608_00347.lean`: root module re-exporting all eight paper submodules.
- [Papers/arxiv_2608_00347/Defs.lean](Papers/arxiv_2608_00347/Defs.lean): rectangular factorials $\mathcal{P}(X, Y)$ (`rectFactorial`), rectangular Gaussian binomial coefficients $\mathcal{R}(A, B; C, D)$ (`rectBinom`), imaginary quadratic order extensions $\mathcal{P}_\omega(X, Y)$ (`orderRectFactorial`) and $\mathcal{R}_\omega(A, B; C, D)$ (`orderRectBinom`), auxiliary unit products (`rectUnitProd`, `baileyUnitProd`), boundary strip factors (`baileyStripX`, `baileyStripY`), and $p$-integrality (`rectBinom_isModIntegral`, `orderRectBinom_isModIntegral`).
- [Papers/arxiv_2608_00347/Kalinin.lean](Papers/arxiv_2608_00347/Kalinin.lean): Kalinin's Gaussian Wolstenholme theorem (`admissibleSquare`, `kalininPowerSum`, `kalininPowerSum_modEq`, `kalinin_rectangular_special_case`).
- [Papers/arxiv_2608_00347/PowerSums.lean](Papers/arxiv_2608_00347/PowerSums.lean): unit-block reciprocal power sums (`unitBlock`, `unitBlockProd`, `recipPowerSum`, `recipPowerSumPadic`), $p$-adic Taylor recursion (`recipPowerSum_tsum_recursion`), and power-sum valuations (`powerSums_modEq`).
- [Papers/arxiv_2608_00347/Ljunggren.lean](Papers/arxiv_2608_00347/Ljunggren.lean): translated square-block product invariance (`blockTranslation_modEq`), complete-rectangle congruence (`completeRectangles_modEq`), dilation ratio identity (`rectBinom_dilation_ratio`), and the Ljunggren--Jacobsthal supercongruence (`ljunggren_congruence`).
- [Papers/arxiv_2608_00347/Bailey.lean](Papers/arxiv_2608_00347/Bailey.lean): rectangular factorial splitting (`rectFactorial_splitting`, `orderRectFactorial_splitting`), finite-field boundary strip products (`strip_products_zmod`, `order_vertical_strip_zmod`, `order_horizontal_strip_zmod`), unit-product congruence modulo $p$ (`baileyUnitProd_mod_p`, `orderBaileyUnitProd_mod_p`), the rectangular Bailey-type congruence (`bailey_congruence`), and the unconditional quadratic-order Bailey-type congruence (`conj_omega_bailey`).
- [Papers/arxiv_2608_00347/QuadraticOrders.lean](Papers/arxiv_2608_00347/QuadraticOrders.lean): imaginary quadratic order unit blocks and reciprocal power sums (`orderUnitBlock`, `orderRecipPowerSum`, `orderRecipPowerSumPadic`), `Prop` definitions `OmegaMomentsConjecture` and `OmegaLjunggrenConjecture`, the implication `omegaLjunggrenConjecture_of_omegaMomentsConjecture`, $(T, N)$-coordinate bridges, and the Gaussian specialization witness.
- [Papers/arxiv_2608_00347/GammaRepresentations.lean](Papers/arxiv_2608_00347/GammaRepresentations.lean): horizontal and vertical Euler Gamma representations (`rectBinom_gamma_representations`), multiplicative recurrences in $C$ and $D$ (`rectBinom_C_recurrence`, `rectBinom_D_recurrence`), and joint non-vacuity witness.
- [Papers/arxiv_2608_00347/Consequences.lean](Papers/arxiv_2608_00347/Consequences.lean): characterization of primes satisfying the $k = 1$ Ljunggren--Jacobsthal congruence (`ljunggren_k1_iff_prime_gt_five_and_mod_four_eq_three`), $p$-adic Cauchy convergence (`ljunggren_padic_cauchySeq_and_tendsto`), and joint non-vacuity witness for the main theorems.
- Reusable library infrastructure extracted to `PaperLib/NumberTheory/Supercongruence/QuadraticPadic.lean`.

## Source Correspondence

| Source Label / Location | Description | Lean Declaration(s) |
|---|---|---|
| `def:rectangular-coefficient`, `eq:def-R`, `eq:def-R-rectangle` (`reccongruencestex.tex:181`) | Rectangular Gaussian binomial coefficient $\mathcal{R}(A,B;C,D)$ | [`Papers.arxiv_2608_00347.rectBinom`](Papers/arxiv_2608_00347/Defs.lean), `rectBinom_eq_rectangle` |
| `eq:def-P`, `eq:R-via-P` (`reccongruencestex.tex:301`) | Rectangular factorial $\mathcal{P}(X,Y)$ and five-factorial formula | [`Papers.arxiv_2608_00347.rectFactorial`](Papers/arxiv_2608_00347/Defs.lean), `rectBinom_eq_rectFactorial_div` |
| `lem:integrality` (`reccongruencestex.tex:312`) | Inert $p$-integrality of $\mathcal{R}(A,B;C,D)$ and $\mathcal{R}_\omega(A,B;C,D)$ | [`Papers.arxiv_2608_00347.rectBinom_isModIntegral`](Papers/arxiv_2608_00347/Defs.lean), `orderRectBinom_isModIntegral` |
| `eq:kalinin-valuations`, `eq:kalinin-rectangular-special-case` (`reccongruencestex.tex:128,222`) | Kalinin's Gaussian Wolstenholme congruences and $p^5$ special case | [`Papers.arxiv_2608_00347.kalininPowerSum_modEq`](Papers/arxiv_2608_00347/Kalinin.lean), `kalinin_rectangular_special_case` |
| `eq:H-recursion` (`reccongruencestex.tex:429`) | $p$-adic series recursion for unit-block reciprocal power sums $H_j(k)$ | [`Papers.arxiv_2608_00347.recipPowerSum_tsum_recursion`](Papers/arxiv_2608_00347/PowerSums.lean) |
| `lem:power-sums`, `eq:H-valuations` (`reccongruencestex.tex:351`) | Divisibility $H_1(k) \equiv 0 \pmod{p^{2k}}$ and $H_2(k) \equiv 0 \pmod{p^k}$ | [`Papers.arxiv_2608_00347.powerSums_modEq`](Papers/arxiv_2608_00347/PowerSums.lean) |
| `lem:block-translation` (`reccongruencestex.tex:451`) | Translated $p^k \times p^k$ unit-block invariance $\prod_{z \in \mathcal{U}_k}(z + p^k t) \equiv G_k \pmod{p^{3k}}$ | [`Papers.arxiv_2608_00347.blockTranslation_modEq`](Papers/arxiv_2608_00347/Ljunggren.lean) |
| `lem:complete-rectangles` (`reccongruencestex.tex:500`) | Complete-rectangle unit product $F_k(X,Y) \equiv G_k^{XY} \pmod{p^{3k}}$ | [`Papers.arxiv_2608_00347.completeRectangles_modEq`](Papers/arxiv_2608_00347/Ljunggren.lean) |
| `thm:ljunggren`, `eq:main-congruence` (`reccongruencestex.tex:239`) | Ljunggren--Jacobsthal supercongruence $\mathcal{R}(p^k A, p^k B; p^k C, p^k D) \equiv \mathcal{R}(p^{k-1} A, p^{k-1} B; p^{k-1} C, p^{k-1} D) \pmod{p^{3k}}$ | [`Papers.arxiv_2608_00347.ljunggren_congruence`](Papers/arxiv_2608_00347/Ljunggren.lean) |
| `eq:P-splitting`, `lem:unit-product-mod-p` (`reccongruencestex.tex:564,569`) | Rectangular factorial $p$-splitting and unit-product congruence modulo $p$ | [`Papers.arxiv_2608_00347.rectFactorial_splitting`](Papers/arxiv_2608_00347/Bailey.lean), `baileyUnitProd_mod_p` |
| `thm:bailey`, `eq:bailey-congruence` (`reccongruencestex.tex:259`) | Rectangular Bailey-type congruence modulo $p$ with two binomial strip powers | [`Papers.arxiv_2608_00347.bailey_congruence`](Papers/arxiv_2608_00347/Bailey.lean) |
| Section 6 Proposition (`reccongruencestex.tex:954`) | Universal $k = 1$ congruence modulo $p^3$ holds iff $p > 5$ and $p \equiv 3 \pmod 4$ | [`Papers.arxiv_2608_00347.ljunggren_k1_iff_prime_gt_five_and_mod_four_eq_three`](Papers/arxiv_2608_00347/Consequences.lean) |
| `cor:padic-limit` (`reccongruencestex.tex:965`) | Cauchy property and $p$-adic limit of $\{\mathcal{R}(p^k A, p^k B; p^k C, p^k D)\}_{k \ge 0}$ in $\mathcal{O}_p$ | [`Papers.arxiv_2608_00347.ljunggren_padic_cauchySeq_and_tendsto`](Papers/arxiv_2608_00347/Consequences.lean) |
| `conj:omega-moments`, `conj:omega-ljunggren` (`reccongruencestex.tex:1126,1143`) | Imaginary quadratic order moment and Ljunggren--Jacobsthal conjectures and their implication | [`Papers.arxiv_2608_00347.OmegaMomentsConjecture`](Papers/arxiv_2608_00347/QuadraticOrders.lean), `OmegaLjunggrenConjecture`, `omegaLjunggrenConjecture_of_omegaMomentsConjecture` |
| `conj:omega-bailey` (`reccongruencestex.tex:1187`) | Unconditional Bailey-type congruence over arbitrary imaginary quadratic orders | [`Papers.arxiv_2608_00347.conj_omega_bailey`](Papers/arxiv_2608_00347/Bailey.lean) |
| `prop:gamma-representations`, `eq:C-recurrence`, `eq:D-recurrence` (`reccongruencestex.tex:1260,1304`) | Horizontal and vertical Euler Gamma representations and parameter recurrences | [`Papers.arxiv_2608_00347.rectBinom_gamma_representations`](Papers/arxiv_2608_00347/GammaRepresentations.lean), `rectBinom_C_recurrence`, `rectBinom_D_recurrence` |
