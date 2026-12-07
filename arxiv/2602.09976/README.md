# Corrigendum to "Higher Lorentzian polynomials, higher Hessians, and the Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras in codimension two"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of `arXiv:2602.09976v1` in Lean 4, proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or `sorry`s.

## Formalization Notes

All references below are to the compiled source `20260205LorentzianErratav12.tex` of `arXiv:2602.09976v1`. In each case, the formalization repairs the hypothesis or typographical sign/index in the Lean theorem and provides an explicit compiling counterexample showing that the printed text fails as stated.

1. **Missing upper Sperner bound in Lemma 2.4 (lines 287–300)**
   - **Note**: Lemma 2.4 states without hypotheses on $s = s(F)$ that $\phi^{s-1}_d(F)$ is totally positive if and only if $\phi^j_d(F)$ is $\mathrm{TP}_s$ and totally nonnegative for all $s \le j \le \lfloor d/2 \rfloor$. When $s(F) > \lfloor d/2 \rfloor$, the range $s \le j \le \lfloor d/2 \rfloor$ is empty, so the right-hand side holds vacuously regardless of whether $\phi^{s-1}_d(F)$ is totally positive.
   - **Counterexample (`Papers/arxiv_2602_09976/ToeplitzFundamentals.lean`: `counterexample_lem_TPs_unrestricted`)**: $F = X^2 - Y^2$ ($d = 2$) has $s(F) = 2 > \lfloor 2/2 \rfloor = 1$, so the right-hand condition is vacuously satisfied while $\phi^1_2(F) = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ is not totally positive.
   - **Formalization**: `isTotallyPositive_toeplitzMat_sperner_iff` adds the intended standing hypotheses $1 \le s(F)$ and $s(F) \le \lfloor d/2 \rfloor$.

2. **Sign discrepancy in the generalized Jacobi–Trudi identity (Fact 3.2, line 334)**
   - **Note**: Fact 3.2 prints $s_{\lambda/\mu} = \det\bigl((h_{\lambda_p - \mu_q + p - q})_{0 \le p,q \le r}\bigr)$ with index shift $+p - q$ instead of $-p + q$ (whereas line 382 applies the intended $-p + q$ shift).
   - **Counterexample (`Papers/arxiv_2602_09976/SchurMinors.lean`: `counterexample_fact_GJT_plus_p_sub_q`)**: For $\mu = (1, 0) \subset \lambda = (2, 1)$ in $2$ variables, the $+p - q$ matrix has identical columns and hence determinant $0$, whereas $s_{(2,1)/(1)}(x_1, x_2) = (x_1 + x_2)^2 = x_1^2 + 2 x_1 x_2 + x_2^2 \neq 0$.
   - **Formalization**: `generalized_jacobi_trudi` proves $s_{\lambda/\mu} = \det\bigl((h_{\lambda_p - \mu_q - p + q})_{0 \le p,q \le r}\bigr)$.

3. **Degree-5 typographical slip in Example 4.2 (line 724)**
   - **Note**: In row $K = \{1, 3, 4\}$ ($K + r = \{3, 5, 6\}$), the printed polynomial for $\Delta_{\{3,5,6\}}(W_2(X_1, X_2, Y_1, Y_2))$ is $X_1^3 X_2^2 Y_2 + X_1^2 X_2^2 Y_1$, whose second term has total degree $5$ instead of $6$.
   - **Counterexample (`Papers/arxiv_2602_09976/MixedHessians.lean`: `example_4_2_row9_printed_counterexample`)**: At $(X_1, X_2) = (1, 2)$ and $(Y_1, Y_2) = (1, 1)$, the true minor equals $12$ whereas the printed expression evaluates to $8$.
   - **Formalization**: `example_4_2` verifies all ten rows using the corrected homogeneous degree-$6$ formula $X_1^3 X_2^2 Y_2 + X_1^2 X_2^3 Y_1$.

4. **Cone inequality sign typo in Theorem 5.1 (line 816)**
   - **Note**: In the restatement of Theorem 1.1 in Section 5, item (3) prints $U = \{ ax + by \mid (a, b) \in \mathbb{R}^2_{<0} \}$ instead of $\mathbb{R}^2_{>0}$ (lines 132 and 854–895 use $\mathbb{R}^2_{>0}$).
   - **Counterexample (`Papers/arxiv_2602_09976/MainTheorems.lean`: `counterexample_thm_Lorentzian21_negCone`)**: For $F = X + Y$ ($d = 1, i = 0$), $F$ is $0$-Lorentzian and $\phi^0_1(F) = (1, 1)$ is strongly totally nonnegative, yet $A_F$ fails $\mathrm{HRR}_0$ on $\{ ax + by \mid a, b < 0 \}$ (witnessed by $\ell_0 = -x - y$ and $\alpha = 1 \in (A_F)_0$, giving trace $-2 < 0$).
   - **Formalization**: `theorem_1_1` states and proves Theorem 5.1 on the positive open cone `stdOpenCone` ($a, b > 0$).

5. **Perturbation entry location in Section 5 (lines 875–878)**
   - **Note**: For $H_{t,u} = G_t + (-1)^s u Y^d$, lines 875–878 write $\phi^j_d(H_{t,u}) = \phi^j_d(G_t) + (-1)^s u E_{0, d-2j}$ (described in prose as $E_{0, d-j}$ in the upper-right corner, branching on $0 \in A$ and $d - j \in B$). Under $\phi^j_d(F) = (c_{j + q - p})_{0 \le p \le j,\; 0 \le q \le d - j}$, where $Y^d$ has $c_0 = 1$ and $c_k = 0$ for $k \ge 1$, the single shifted entry is at $(j, 0)$ (the lower-left corner), rather than $(0, d - 2j)$ or $(0, d - j)$.
   - **Counterexample (`Papers/arxiv_2602_09976/Perturbations.lean`: `counterexample_toeplitzMat_spernerPerturb_upper_right`)**: At $d = 1, j = 0, s = 0, u = 1, G = 0$, entry $(0, 0)$ of $\phi^0_1(Y)$ is $1$ whereas entry $(0, 1)$ is $0 \neq 1$.
   - **Formalization**: `toeplitzMat_spernerPerturb_apply`, `minor_toeplitzMat_spernerPerturb_of_ne`, and `minor_toeplitzMat_spernerPerturb_of_eq` establish the shift at `(Fin.last j, 0)` with matching cofactor sign $(-1)^{s + k - 1}$ when `Fin.last j` is in the row set and `0` is in the column set.

**Additional formalization note**: In Section 6 (lines 927–930), the inductive step informally invokes $\mathrm{HRR}_i$ on $A_{x \circ F}$ and $A_{y \circ F}$, where $i > \lfloor (d - 1)/2 \rfloor$ when $d = 2i$ is even. The formalization (`theorem_1_2_ind` in `Papers/arxiv_2602_09976/MainTheorems.lean`) applies the induction hypothesis at order $i' = \min(i, \lfloor (d - 1)/2 \rfloor)$ for all $j < i$, while handling $j = i$ directly without passing to derivatives.

## Source & Attribution

- **Title**: *Corrigendum to "Higher Lorentzian polynomials,...in codimension two" [International Mathematics Research Notices, Volume 2025, Issue 13, July 2025, arXiv:2208.05653]*
- **Author(s)**: Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu
- **Copyright**: Copyright © 2025–2026 Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu (source TeX carries `\copyrightyear{2025}`)
- **Source**: https://arxiv.org/abs/2602.09976 (`arXiv:2602.09976v1`, compiled file `20260205LorentzianErratav12.tex`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every numbered theorem, lemma, fact, remark, and worked example in the compiled source `20260205LorentzianErratav12.tex` (up to `\end{document}`, excluding commented/post-`\end{document}` text) is formalized under standard Lean axioms inside `namespace Papers.arxiv_2602_09976`, using canonical upstream polynomial, differential-operator, apolarity, total-positivity, symmetric-function, Young-diagram, and Lindström–Gessel–Viennot carriers. All cited prerequisites—including the Littlewood–Richardson rule, the generalized Jacobi–Trudi identity, surjectivity of $(h_1, \dots, h_n)$ over $\mathbb{C}$, the Sperner-number Toeplitz rank formula, the mixed Hessian determinant criterion, and the characterizations of strictly $i$-Lorentzian forms—are proved unconditionally under standard Lean axioms. Two minor non-formal prose remarks are outside formal scope: Section 7 Item 1 (an editorial wording note replacing `"precise"` with `"explicit"` in `[MMS, Corollary 4.13]`) and the background equivalence to root non-positivity for normally stable forms cited from `[MMS, Theorem 4.30]` inside Remark 6.2(1) (the paper's own inclusion of normally stable forms in $L(\lfloor d/2 \rfloor)_d$ is proved in `isILorentzian_half_of_biInfToeplitz_nonneg`). Section 7 Items 3(a)–3(b) (counterexamples to `[MMS, Theorem 4.21]`) and five statement/calculation discrepancies found in `arXiv:2602.09976v1` have explicit compiling counterexamples documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2602_09976.lean` — Root export module for `Papers.arxiv_2602_09976`.
- `Papers/arxiv_2602_09976/Basic.lean` — Homogeneous bivariate forms, normalized coefficients (`normCoeffNat`, `normCoeff`, `ofNormCoeff`), finite and bi-infinite Toeplitz matrices (`toeplitzMat`, `biInfToeplitz`), strong total positivity/nonnegativity (`IsStronglyTotallyPositive`, `IsStronglyTotallyNonneg`), apolar Artinian Gorenstein algebra $A_F$ (`ApolarAlg`, `apolarMk`, `apolarPiece`, `apolarTrace`, `spernerNumber`), mixed Hessians (`mixedHessian`, `permutedMixedHessian`, `derivHessian`), `SatisfiesMixedSL`, `SatisfiesMixedHRR`, `IsStrictlyILorentzian`, `IsILorentzian`, and the $\alpha^i$-statistic (`alphaStat`, `alphaStatPart`).
- `Papers/arxiv_2602_09976/ToeplitzFundamentals.lean` — Section 2: consecutive/initial submatrix shift (Lemma 2.1), redundancy of strong total positivity (Lemma 2.2), Sperner-number Toeplitz rank identity (`[MMS, Lemma 4.5]`), order-bounded total positivity equivalence (Lemma 2.4) with counterexample `counterexample_lem_TPs_unrestricted`, and derivative Toeplitz submatrices.
- `Papers/arxiv_2602_09976/SchurMinors.lean` — Sections 3.1–3.2: Littlewood–Richardson rule (Fact 3.1), generalized Jacobi–Trudi identity (Fact 3.2) with counterexample `counterexample_fact_GJT_plus_p_sub_q`, complete homogeneous symmetric surjectivity (Fact 3.3), Toeplitz–Schur correspondence and Littlewood–Richardson minor expansion (Lemma 3.4), and Example 3.6 (`example_3_6`).
- `Papers/arxiv_2602_09976/AlphaExpansion.lean` — Section 3.2 (Lemma 3.7): reverse row/column index tuples (`revRowIdx`, `revColIdx`), unique canonical Littlewood–Richardson tableau (`natCard_lrTableau_rev_self`), strict $\alpha^i$-drop (`alphaStat_lt_of_lrTableau_ne`), and maximal-$\alpha^i$ minor isolation (`minor_eq_maxMinor_of_minimal_alpha`).
- `Papers/arxiv_2602_09976/MixedHessians.lean` — Section 4: mixed Hessian factorization (Equation (15), `[MMS, Lemma 4.19]`), acyclic NE lattice network and Lindström–Gessel–Viennot Plücker expansion (Lemma 4.1), cone positivity, univariate specialization (Lemma 4.3), and Example 4.2 (`example_4_2`) with counterexample `example_4_2_row9_printed_counterexample`.
- `Papers/arxiv_2602_09976/HodgeRiemann.lean` — Algebraic Hodge–Riemann theory for $A_F$: Poincaré nondegeneracy, monomial coordinates below $s(F)$, plateau primitive vanishing, permuted mixed Hessian determinant criteria (`[MMS, Lemma 3.13]`), and strictly $i$-Lorentzian equivalences (`[MMS, Propositions 4.8, 4.11; Theorem 1]`).
- `Papers/arxiv_2602_09976/Perturbations.lean` — Perturbation machinery for Section 5: limit closure of $i$-Lorentzian forms, linear cone contractions $G_t = F(X + tY, tX + Y)$ (`[MMS, Corollary 4.13]`), and two-parameter Sperner-raising perturbations $H_{t,u} = G_t + (-1)^s u Y^d$ with counterexample `counterexample_toeplitzMat_spernerPerturb_upper_right`.
- `Papers/arxiv_2602_09976/MainTheorems.lean` — Theorems 1.1 and 1.2 (restated as Theorems 5.1 and 6.1), Remark 2.3, Remark 6.2, Section 7 counterexamples (`counterexample_mms_thm421_p25_3a`, `counterexample_mms_thm421_p26_3b`), Theorem 5.1 counterexample (`counterexample_thm_Lorentzian21_negCone`), and non-degenerate degree-4 witnesses (`strictly_2_lorentzian_witness`, `boundary_2_lorentzian_witness`).

## Main Theorems

- `Papers.arxiv_2602_09976.theorem_1_1` (Theorem 1.1 / Theorem 5.1): For homogeneous $d$-forms $F$ and $0 \le i \le \lfloor d/2 \rfloor$, $i$-Lorentzianity, strong total nonnegativity of $\phi^i_d(F)$, and mixed $\mathrm{HRR}_i$ on $U$ are equivalent.
- `Papers.arxiv_2602_09976.theorem_1_2` (Theorem 1.2 / Theorem 6.1): Total nonnegativity of $\phi^i_d(F)$ implies mixed $\mathrm{HRR}_i$ on $U$, and coincides with strong total nonnegativity and $i$-Lorentzianity.
- `Papers.arxiv_2602_09976.isILorentzian_iff_exists_tendsto_isTotallyPositive_toeplitzMat`, `isTotallyNonnegRect_toeplitzMat_iff_exists_tendsto_isTotallyPositive_toeplitzMat` (Remark 2.3): Closure characterizations via entrywise limits of totally positive Toeplitz matrices.
- `Papers.arxiv_2602_09976.isILorentzian_of_le`, `isILorentzian_half_iff_forall`, `isILorentzian_half_of_biInfToeplitz_nonneg`, `isILorentzian_half_of_sperner_pred`, `isTotallyNonnegRect_half_of_sperner_pred` (Remark 6.2): Descending inclusions $L(i+1)_d \subseteq L(i)_d$, normally stable inclusion, and Sperner plateau propagation.
