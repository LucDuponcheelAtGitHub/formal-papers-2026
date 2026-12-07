# Counting permutations avoiding two flat partially ordered patterns

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Shiqi Cao, Huihua Gao, Sergey Kitaev, and Yitian Li, *"Counting permutations avoiding two flat partially ordered patterns"* (`arXiv:2603.03474v1`, dated `2026-03-03`).

## Formalization Notes

Compiled source: Shiqi Cao, Huihua Gao, Sergey Kitaev, and Yitian Li, *"Counting permutations avoiding two flat partially ordered patterns"*, `arXiv:2603.03474v1` (2026-03-03), `main.tex`.

### 1. Statement Discrepancies in Corollary 5.12 (Section 5.6, lines 2247–2255)

In Section 5.6 of `main.tex` (`arXiv:2603.03474v1`), the final corollary states:

> **Corollary 5.12** (lines 2247–2252). The g.f. $F_{4,5}(x)$ is given by
> $$\frac{1}{1-x-x^2-3x^3-11x^4-7x^5-x^6} = 1 + x + 2x^2 + 6x^3 + 22x^4 + 58x^5 + 137x^6 + 385x^7 + O(x^8).$$

Two discrepancies appear in this statement:

1. **Subscript index ($F_{4,5}(x)$ vs. $F_{5,5}(x)$)**: The statement writes $F_{4,5}(x)$ instead of $F_{5,5}(x)$, whereas the proof immediately following (lines 2253–2255) specializes Theorem 5.11 (which gives $F_{5,5}(x,p,q,u,v,s,t)$) at $p=q=u=v=s=t=1$. Indeed, $|S_4(2413,3142,P_4,\widetilde{P}_5)| = 16$ (`F_{4,5}(x)` has $x^4$-coefficient $16$, established in Corollary 5.10 / `sepFlatCountGF_four_five_coeffs`), whereas $|S_4(2413,3142,P_5,\widetilde{P}_5)| = 22$ (`card_sepFlatPred_four_five_four`, `card_sepFlatPred_five_five_four`).
2. **Taylor expansion coefficients at degrees $5, 6, 7$**: Even when read as the expansion of $F_{5,5}(x) = (1 - x - x^2 - 3x^3 - 11x^4 - 7x^5 - x^6)^{-1}$, the stated coefficients $58x^5 + 137x^6 + 385x^7$ differ from the true power-series expansion (satisfying $a_n = a_{n-1} + a_{n-2} + 3a_{n-3} + 11a_{n-4} + 7a_{n-5} + a_{n-6}$ for $n \ge 6$, with $a_5 = 22 + 6 + 3\cdot 2 + 11\cdot 1 + 7\cdot 1 = 52$, $a_6 = 122$, $a_7 = 321$):
   $$F_{5,5}(x) = 1 + x + 2x^2 + 6x^3 + 22x^4 + 52x^5 + 122x^6 + 321x^7 + O(x^8).$$
   In particular, $|S_5(2413, 3142, P_5, \widetilde{P}_5)| = 52 \ne 58$.

#### Lean Counterexamples and Repair

All counterexamples and amended statements are formalized on `Equiv.Perm (Fin n)` and `PowerSeries ℤ` in [GeneratingFunctionsLarge.lean](Papers/arxiv_2603_03474/GeneratingFunctionsLarge.lean):

- **Counterexamples for $F_{4,5}(x)$**: `card_sepFlatPred_four_five_four` ($|S_4(2413,3142,P_4,\widetilde{P}_5)| = 16$), `card_sepFlatPred_five_five_four` ($|S_4(2413,3142,P_5,\widetilde{P}_5)| = 22$), and `cor512_disproof_four_five` (`PowerSeries.coeff 4 (sepFlatCountGF 4 5) ≠ 22`, `sepFlatCountGF 4 5 ≠ invOfUnit (1 - X - X^2 - 3X^3 - 11X^4 - 7X^5 - X^6) 1`, and non-cancellation).
- **Counterexamples for the degree-$5,6,7$ coefficients**: `card_sepFlatPred_five_five_five` ($|S_5(2413,3142,P_5,\widetilde{P}_5)| = 52$), `cor512_disproof_five_five_coeffs`, and `cor512_disproof_invOfUnit_coeffs` (counterexample to $58, 137, 385$ directly against both `sepFlatCountGF 5 5` and `PowerSeries.invOfUnit (1 - X - X^2 - 3X^3 - 11X^4 - 7X^5 - X^6) 1`).
- **Formalized statement**: `sepFlatCountGF_five_five` establishes $(1 - x - x^2 - 3x^3 - 11x^4 - 7x^5 - x^6) F_{5,5}(x) = 1$ and $F_{5,5}(x) = (1 - x - x^2 - 3x^3 - 11x^4 - 7x^5 - x^6)^{-1}$, and `sepFlatCountGF_five_five_coeffs` proves the exact coefficients $1, 1, 2, 6, 22, 52, 122, 321$.

## Source & Attribution

- **Title**: *Counting permutations avoiding two flat partially ordered patterns*
- **Author(s)**: Shiqi Cao, Huihua Gao, Sergey Kitaev, Yitian Li
- **Copyright**: Copyright © 2026 Shiqi Cao, Huihua Gao, Sergey Kitaev, Yitian Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.03474 (`arXiv:2603.03474v1`, dated `2026-03-03`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formalizable definitions, equations, propositions, theorems, remarks, and corollaries in the compiled LaTeX source of `arXiv:2603.03474v1` (Sections 1–5; an uncompiled `comment`-environment draft block in the source is excluded) are formalized on `Equiv.Perm (Fin n)`, `PatternPerm`, `MvPolynomial (Fin 6) ℤ`, and `PowerSeries`. Section 6 (*Concluding remarks*) consists of discussion and an open question for general $j, \ell \ge 4$, with no formal theorem statement.
- **Formalization notes**: Corollary 5.12 (Section 5.6 of `arXiv:2603.03474v1`) contains a subscript typo ($F_{4,5}(x)$ in place of $F_{5,5}(x)$) and misstated degree-$5, 6, 7$ Taylor coefficients (`58, 137, 385` instead of `52, 122, 321`). Both discrepancies have counterexamples formalized in Lean and repaired in [GeneratingFunctionsLarge.lean](Papers/arxiv_2603_03474/GeneratingFunctionsLarge.lean); see `## Formalization Notes` for full details.
- **Proof-internal notes**: Several proof-internal display equations in the preprint contain minor typographical slips that do not affect any theorem statement (`F_2, F_3, F_4` for `G_2, G_3, G_4` in Remark 4.3; omitted squares in Eq. (35) in the proof of Theorem 5.3; specialization slips in intermediate lines of Theorems 5.5, 5.9, and 5.11; and an omitted minus sign in the `q^2 u s^3 t x^3` term of `E_1` in the proof of Theorem 5.11). The formalized theorem statements establish the exact identities.

## Module & Section Mapping

| Source section / result (`arXiv:2603.03474v1`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 1: POPs, $P_j$, $\widetilde{P}_\ell$ (Fig. 1), dihedral symmetry | [FlatPOP.lean](Papers/arxiv_2603_03474/FlatPOP.lean) | `ContainsPOP`, `AvoidsPOP`, `flatTopPOP`, `flatBotPOP`, `card_filter_avoidsPOP_flatTop_flatBot_symm` |
| Section 1: Six-statistic ring, Eqs. (2)–(3), rational solver | [PolyPowerSeries.lean](Papers/arxiv_2603_03474/PolyPowerSeries.lean), [FunctionalSystem.lean](Papers/arxiv_2603_03474/FunctionalSystem.lean) | `CoeffPoly`, `StatSeries`, `statWeight`, `permGF`, `sepFlatGF_symm`, `sepFlatGF_two_left_eq_one_add_mul_inv`, `sepFlatGF_two_right_eq_one_add_mul_inv` |
| Section 2, Theorem 2.1: $k$-Fibonacci enumeration | [FlatPOP.lean](Papers/arxiv_2603_03474/FlatPOP.lean) | `kFib`, `kFib_rec_Icc`, `card_avoid_flatTop_flatBot3`, `card_avoid_flatTop3_flatBot` |
| Section 3, Theorem 3.1: Restricted permutations | [FlatPOP.lean](Papers/arxiv_2603_03474/FlatPOP.lean) | `IsRestrictedPerm`, `avoidsPOP_flatTopPOP_iff_sub_le`, `avoidsPOP_flatBotPOP_iff_le_sub`, `avoidsPOP_flatTop_and_flatBot_iff_restricted` |
| Section 4, Proposition 4.1: Separability reduction | [FlatPOP.lean](Papers/arxiv_2603_03474/FlatPOP.lean), [GeneratingFunctionsSmall.lean](Papers/arxiv_2603_03474/GeneratingFunctionsSmall.lean) | `isSeparablePerm_of_avoidsPOP_flatBotPOP_three`, `isSeparablePerm_of_avoidsPOP_flatTopPOP_three`, `sepFlatPred_flatBot3_iff`, `sepFlatPred_flatTop3_iff` |
| Section 4, Theorem 4.2 & Remark 4.3: Functional system & low-degree terms | [FunctionalSystem.lean](Papers/arxiv_2603_03474/FunctionalSystem.lean), [StankovaTools.lean](Papers/arxiv_2603_03474/StankovaTools.lean), [StankovaDecomp.lean](Papers/arxiv_2603_03474/StankovaDecomp.lean), [StankovaSystem.lean](Papers/arxiv_2603_03474/StankovaSystem.lean) | `sepBotCoeff_two_init`..`sepCoeff_init`, `sepFlatGF_eq_one_add_sum`, `sepFlatLeftGF_eq`, `sepFlatRightGF_eq`, `sepFlatGF_rational_system`, `seriesEvalV1_sepFlatGF_eq` |
| Section 5 computational engine: Sparse 7-variable polynomials | [SparsePoly7.lean](Papers/arxiv_2603_03474/SparsePoly7.lean) | `SparsePoly7`, `SparsePoly7.toSeries`, `SparsePoly7.toSeries_eq_of_equiv`, `SparsePoly7.seriesEvalAllOne_eq_of_evalAllOne_equiv` |
| Sections 5.1–5.4: Theorems 5.1, 5.3, 5.5, 5.7 & Corollaries 5.2, 5.4, 5.6, 5.8 ($3 \le j,\ell \le 4$ and $(3,5)$) | [GeneratingFunctionsSmall.lean](Papers/arxiv_2603_03474/GeneratingFunctionsSmall.lean) | `sepFlatGF_three_three`, `sepFlatGF_three_four`, `sepFlatGF_four_three`, `sepFlatGF_three_five`, `sepFlatGF_five_three`, `sepFlatGF_four_four`, `sepFlatCountGF_three_three`..`sepFlatCountGF_four_four`, `countGF_avoid_three_three`..`countGF_avoid_three_five` |
| Sections 5.5–5.6: Theorems 5.9, 5.11, Corollary 5.10, amended Corollary 5.12 & formalization notes | [GeneratingFunctionsLarge.lean](Papers/arxiv_2603_03474/GeneratingFunctionsLarge.lean) | `sepFlatGF_four_five`, `sepFlatGF_five_four`, `sepFlatGF_five_five`, `sepFlatCountGF_four_five`, `sepFlatCountGF_five_four`, `sepFlatCountGF_four_five_coeffs`, `sepFlatCountGF_five_five`, `sepFlatCountGF_five_five_coeffs`, `cor512_disproof_four_five`, `cor512_disproof_five_five_coeffs`, `cor512_disproof_invOfUnit_coeffs` |
| Public umbrella entry point | [../arxiv_2603_03474.lean](Papers/arxiv_2603_03474/) | Re-exports all modules under `Papers.arxiv_2603_03474` |
