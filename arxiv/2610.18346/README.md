# Waring Rank of Certain Complete Intersection Forms (`arXiv:2610.18346v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex`
of Meghana Bhat, Enrico Carlini, Shreedevi K. Masuti, and Ronnie Sebastian, *"Waring rank of
certain complete intersection forms"*, `arXiv:2610.18346v1` (staged from `arXiv:2610.18346` `v1`).

1. **`e`-computability notation (Theorem 2.2, `main.tex` lines 178–181)**:
   - *Source*: Writes $\mathbb{X} \in \mathbb{P}^n$ for a finite point set $\mathbb{X} \subset \mathbb{P}^n$, omits parentheses in $T / I(\mathbb{X}) : I + (t)$, and states "Let $I$ be an ideal in $T$ generated in degree $e > 0$, and $t \in I_e$."
   - *Formalization note*: Formalized in `Papers.arxiv_2610_18346.card_ge_sum_hilbertFun_of_e_computable` for any finite projective point set `X : Finset (Fin (n + 1) → K)`, any homogeneous ideal `I`, and any homogeneous element `t` of degree `e > 0` (regardless of whether `t ∈ I` or `I` is generated in degree `e`) that is a non-zerodivisor modulo `I(X) : I`.

2. **Edge-case hypotheses and internal cross-reference in Corollary 3.7 (`main.tex` lines 334–354)**:
   - *Source*: States $F^{\perp} = (X_0^{a_0} + G, X_1^{a_1}, \ldots, X_n^{a_n})$ with $\lambda = \min\{a_0, a_1\}$ without explicitly stating $n \ge 1$ (so $X_1^{a_1}$ exists), and Case (i) (line 345) cites "Theorem 3.6 with $k = 0$" where "Theorem 3.4 with $k = 0$" is intended.
   - *Formalization note*: Formalized in `Papers.arxiv_2610_18346.waringRank_quasiMonomial_completeIntersection` on `Fin (n + 2)` (so the ambient polynomial ring has $n + 2 \ge 2$ variables) using `waringRank_eq_prod_div_of_completeIntersection` (Theorem 3.4) at index $0$.

3. **Binomial coefficient normalization under partial-derivative apolarity (Theorem 4.1, `main.tex` lines 379–395)**:
   - *Source*: Defines apolarity via partial derivatives $X^\alpha \circ x^\beta = \partial^\alpha(x^\beta)$ (line 161), and writes the generators of $F^\perp$ for $F = x_0^{a_0} x_1^{a_1}(x_0^{b_0} - x_1^{b_0})$ without binomial coefficients: $M = \sum_{i=0}^v X_0^{ib_0} X_1^{a_1+1-ib_0}$, $P = \sum_{i=0}^v X_0^{ib_0} X_1^{(v-i)b_0}$, $Q = \sum_{i=0}^{v-1} X_0^{a_0+1-(v-1-i)b_0} X_1^{a_1+1-ib_0}$. Under partial-derivative apolarity, $X_0^{ib_0} X_1^{a_1+1-ib_0} \circ F$ multiplies the two monomials of $F$ by distinct factorials when $a_0 \ne a_1$, so the unrescaled polynomial does not annihilate $F$ (for instance, for $(a_0, a_1, b_0) = (0, 2, 1)$, $(X_1^3 + X_0 X_1^2 + X_0^2 X_1) \circ (x_0 x_1^2 - x_1^3) = -4 \ne 0$).
   - *Counterexample & amended theorem*: `Papers.arxiv_2610_18346.not_mem_apolarAnnihilator_unrescaled_shibataM_witness` exhibits $(a_0, a_1, b_0) = (0, 2, 1)$ over $\mathbb{C}$; `Papers.arxiv_2610_18346.apolarAnnihilator_binaryBinomial` proves the complete-intersection presentation with the exact partial-derivative weights $C_1^i C_0^{v-i}$ where $C_0 = \binom{a_0 + b_0}{b_0}$ and $C_1 = \binom{a_1 + b_0}{b_0}$, from which `Papers.arxiv_2610_18346.waringRank_binaryBinomial` establishes the exact rank table of Theorem 4.2.

4. **Wording, sign slip, and $a_2 \ge 1$ assumption for binary-times-monomial products (Lemma 4.3 and Theorem 4.4, `main.tex` lines 430, 452–484)**:
   - *Source*: Line 430 describes the larger-degree generator $g_1$ in Lemma 4.3 as "reduced" whereas the statement and proof show $g_1 = \ell^2 g$ is non-reduced. Lines 467 and 476 write $\deg g_1 = \deg F_1 + 2\operatorname{rk} F_1$ instead of $\deg g_1 = \deg F_1 + 2 - \operatorname{rk} F_1$ (as written in line 483). Theorem 4.4 (line 453) states $F_2 = x_2^{a_2} \cdots x_n^{a_n}$ with $a_2 \le \cdots \le a_n$ without explicitly requiring $a_2 \ge 1$; if $a_2 = 0$, $x_2$ does not appear in $F_2$ and the formula fails (for $F_1 = x_0^2 + x_1^2$ and $a_2 = a_3 = 0$, $\operatorname{rk}(F_1 \cdot 1) = 2 \ne 4$).
   - *Counterexample & amended theorem*: `Papers.arxiv_2610_18346.waringRank_sharpness_a2_eq_zero` proves the sharpness witness $(F_1, a) = (x_0^2 + x_1^2, (0, 0))$ over $\mathbb{C}$; `Papers.arxiv_2610_18346.waringRank_binary_mul_monomial` proves Theorem 4.4 for all $1 \le a_0 \le \cdots \le a_m$ (corresponding to $1 \le a_2 \le \cdots \le a_n$ in the paper's indexing).

5. **Multivariate binomial annihilator, $\lambda$ index, $a_{k+1} \ge 1$, and squarefree branch (Theorem 4.5 and Theorem 4.6, `main.tex` lines 488–533)**:
   - *Source*:
     - Line 491 writes $\sum_{i=1}^n b_i = b_0$ for $\sum_{i=1}^k b_i = b_0$.
     - Under partial-derivative apolarity (line 161), the generator $X_0^{a_0+1} + G$ in Theorem 4.5 (lines 493–496) sums $j$ from $1$ to $m + 1$ (where $m = \min_{1 \le i \le k} \lfloor a_i / b_i \rfloor$, noting that $(m+1)b_0 \le a_0 + 1$ holds because $a_i < q b_i$ for some $i$ gives $m + 1 \le q$) and carries the falling-factorial weights $(A_0 / A_1)^j$ where $A_0 = (a_0 + b_0)^{\underline{b_0}} = (a_0 + b_0)! / a_0!$ and $A_1 = \prod_{i=1}^k (a_i + b_i)^{\underline{b_i}} = \prod_{i=1}^k (a_i + b_i)! / a_i!$; the unrescaled sum up to $m$ does not lie in $F^\perp$.
     - In Theorem 4.6 (line 510), $\lambda = \min\{\{a_0 + 1, a_k + 1\} \cup \{a_i + b_i + 1 \mid 1 \le i \le k\}\}$ uses $a_k + 1$ (which is already dominated by $a_k + b_k + 1$ since $b_k \ge 1$) instead of $a_{k+1} + 1$ when $k < n$, requires $1 \le a_{k+1} \le \cdots \le a_n$ so the trailing variables actually divide $F$, and omits the case $a_0 + 1 - (m + 1)b_0 \le 1$ where $X_0^{a_0+1} + G$ can be squarefree.
   - *Counterexamples & amended theorems*:
     - `Papers.arxiv_2610_18346.not_mem_apolarAnnihilator_unrescaled_binomial_witness` shows that the unrescaled generator for $F = x_0^2 x_1 x_2 (x_0^2 - x_1 x_2)$ does not annihilate $F$; `Papers.arxiv_2610_18346.apolarAnnihilator_multivariateBinomial` proves the complete-intersection annihilator with the exact factorial-ratio coefficients.
     - `Papers.arxiv_2610_18346.counterexample_binomialRank_ak_index` ($F = x_0^5 x_1 x_2^2 x_3^5 (x_0^3 - x_1^2 x_2)$, $k = 2, n = 3$ over $\mathbb{C}$: true rank $144$, formula with $a_k + 1$ gives $192$), `Papers.arxiv_2610_18346.counterexample_binomialRank_squarefree_branch` ($F = x_0^4 x_1^2 x_2^5 (x_0^4 - x_1^3 x_2)$, $k = n = 2$ over $\mathbb{C}$: true rank $45$, formula without the squarefree branch gives $42$), and `Papers.arxiv_2610_18346.counterexample_binomialRank_aTail_zero` ($F = x_0^5 x_1 x_2^2 (x_0^3 - x_1^2 x_2)$, $k = 2, n = 3, a_3 = 0$ over $\mathbb{C}$: true rank $24$, formula with $a_3 = 0$ gives $96$) establish all three discrepancies in Theorem 4.6, while `Papers.arxiv_2610_18346.waringRank_binomial_completeIntersection`, `Papers.arxiv_2610_18346.waringRank_binomial_completeIntersection_of_squarefree`, and `Papers.arxiv_2610_18346.waringRank_binomial_completeIntersection_all` prove the sharp rank formulas across both the non-squarefree and squarefree branches (via Corollary 3.7).

6. **Non-applicability of Theorem 4.5 and rank bounds in Example 4.7 (`main.tex` lines 536–539)**:
   - *Source*: Example 4.7 considers $F = x_0^2 x_1^3 x_2^3 x_3^4 (x_0^6 - x_1^4 x_2 x_3)$ and claims $\operatorname{rk}(F) = 240$ by Theorem 4.6. However, $a_0 = 2$ and $b_0 = 6$ give $q = \lfloor (a_0 + 1)/b_0 \rfloor = \lfloor 3/6 \rfloor = 0$, so the hypothesis $a_i < q b_i$ of Theorem 4.5 is not satisfied: $X_0^3 \notin F^\perp$, $F^\perp$ cannot be generated by $4$ elements, and the true Waring rank satisfies $18 \le \operatorname{rk}(F) \le 420$.
   - *Counterexamples & bounds*: `Papers.arxiv_2610_18346.not_mem_apolarAnnihilator_example47Form_X0_cubed`, `Papers.arxiv_2610_18346.not_exists_four_generators_apolarAnnihilator_example47Form`, and `Papers.arxiv_2610_18346.waringRank_example47Form_bounds` verify $X_0^3 \notin F^\perp$, non-existence of a $4$-generator presentation of $F^\perp$, and $18 \le \operatorname{rk}(F) \le 420$ for Example 4.7.

## Source & Attribution

- **Title**: *Waring rank of certain complete intersection forms*
- **Author(s)**: Meghana Bhat, Enrico Carlini, Shreedevi K. Masuti, Ronnie Sebastian
- **Copyright**: Copyright © 2026 Meghana Bhat, Enrico Carlini, Shreedevi K. Masuti, Ronnie Sebastian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.18346 (`arXiv:2610.18346v1`, staged from `arXiv:2610.18346` `v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization proves all theorems, propositions, lemmas, corollaries, and examples of Meghana Bhat, Enrico Carlini, Shreedevi K. Masuti, and Ronnie Sebastian, *"Waring rank of certain complete intersection forms"* (`arXiv:2610.18346v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Every theorem is stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MvPolynomial`, `MvPolynomial.waringRank`, `MvPolynomial.apolarAnnihilator`, `MvPolynomial.hilbertFun`, `MvPolynomial.projPointsIdeal`, `RingTheory.Sequence.IsRegular`, `Squarefree`, `IsReduced (Proj.of ...)`), isolated inside `namespace Papers.arxiv_2610_18346`, and exported by [Papers/arxiv-2610.18346.lean](Papers/arxiv_2610_18346/).

Several compiled source statements carry subtle notation, index, or partial-derivative binomial-scaling discrepancies (detailed with compiling Lean counterexamples and amended statements in `## Formalization Notes`).

## Section-to-Module Mapping

| Compiled TeX (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Lemma 2.1, Theorem 2.2) & Section 3.1–3.2 (Lemma 3.1, Proposition 3.2) | [ApolarityAndBounds.lean](Papers/arxiv_2610_18346/ApolarityAndBounds.lean) | `IsApolarSet`, `apolarity_lemma_finset`, `card_ge_sum_hilbertFun_of_e_computable`, `colon_sup_span_mul_of_isRegular`, `prefixHomogIdeal`, `isReduced_proj_prefixHomogIdeal_iff_isRadical`, `waringRank_ge_prod_div_of_exists_not_squarefree` |
| Section 3.3 (Proposition 3.3, Theorem 3.4, Theorem 3.6, Corollary 3.7, Example 3.8) | [CompleteIntersectionRank.lean](Papers/arxiv_2610_18346/CompleteIntersectionRank.lean) | `waringRank_le_prod_div_of_isReduced_prefix`, `waringRank_eq_prod_div_of_completeIntersection`, `waringRank_eq_prod_init_of_isReduced_prefix`, `waringRank_quasiMonomial_completeIntersection`, `waringRank_example37Form` |
| Section 4 (Equation (4.1)) & Section 5 (product annihilators and rank submultiplicativity) | [BinaryFormsAndProducts.lean](Papers/arxiv_2610_18346/BinaryFormsAndProducts.lean) | `disjointProd`, `apolarAnnihilator_disjointProd`, `disjointProdFin`, `apolarAnnihilator_disjointProdFin`, `waringRank_disjointProdFin`, `isRegular_append_disjoint`, `isRadical_ofList_disjoint_of_squarefree` |
| Section 4 & Section 5 (two-generator complete-intersection binary annihilators and linear divisors) | [BinaryAnnihilatorGenerators.lean](Papers/arxiv_2610_18346/BinaryAnnihilatorGenerators.lean) | `isRegular_fin2_of_coprime`, `exists_generators_apolarAnnihilator_binary`, `linearForm_dvd_of_eval_eq_zero`, `exists_linearForm_dvd_fin2` |
| Section 4 (Lemma 4.3, Sylvester's algorithm) | [BinaryDivisibility.lean](Papers/arxiv_2610_18346/BinaryDivisibility.lean) | `exists_not_squarefree_generators_apolarAnnihilator_binary`, `waringRank_binary_eq_of_generators` |
| Section 4 (Theorem 4.4) & Section 5 (Theorem 5.1) | [BinaryFormProductsRank.lean](Papers/arxiv_2610_18346/BinaryFormProductsRank.lean) | `apolarAnnihilator_prod_X_pow`, `isRegular_list_X_pow`, `waringRank_binary_mul_monomial`, `waringRank_sharpness_a2_eq_zero`, `waringRank_disjointProd_binary`, `waringRank_disjointProdFin_binary` |
| Section 4 (Theorem 4.1, Theorem 4.2) | [BinaryBinomialWaringRank.lean](Papers/arxiv_2610_18346/BinaryBinomialWaringRank.lean) | `binaryBinomial`, `shibataV`, `shibataW`, `shibataM`, `shibataP`, `shibataQ`, `apolarAnnihilator_binaryBinomial`, `waringRank_binaryBinomial`, `not_mem_apolarAnnihilator_unrescaled_shibataM_witness` |
| Section 4 (Theorem 4.5, Theorem 4.6) | [BinomialWaringRank.lean](Papers/arxiv_2610_18346/BinomialWaringRank.lean) | `multivariateBinomial`, `binomialRankTailMin`, `apolarAnnihilator_multivariateBinomial`, `waringRank_binomial_completeIntersection`, `waringRank_binomial_completeIntersection_of_squarefree`, `waringRank_binomial_completeIntersection_all` |
| Section 4 (Section 4.3 counterexamples and Example 4.7) | [BinomialExamples.lean](Papers/arxiv_2610_18346/BinomialExamples.lean) | `counterexample_binomialRank_ak_index`, `counterexample_binomialRank_squarefree_branch`, `counterexample_binomialRank_aTail_zero`, `not_mem_apolarAnnihilator_example47Form_X0_cubed`, `not_exists_four_generators_apolarAnnihilator_example47Form`, `waringRank_example47Form_bounds` |
| Section 6 (Example 6.1) | [NonReducedExample.lean](Papers/arxiv_2610_18346/NonReducedExample.lean) | `nonReducedPrefixGens`, `nonReducedPrefixDualForm`, `not_isReduced_proj_nonReducedPrefix`, `apolarAnnihilator_nonReducedPrefixDualForm`, `waringRank_nonReducedPrefixDualForm_bounds`, `exists_completeIntersectionForm_nonReducedPrefix_rank_bounds` |
