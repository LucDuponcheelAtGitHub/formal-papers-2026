# Formalization of `arXiv:2603.10728`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file documents statement discrepancies identified while formalizing the compiled source of Mario DeFranco, *On the leading and penultimate leading coefficients for NRS(2) applied to a cubic polynomial* (`arXiv:2603.10728`, staged preprint dated 2026-03-11, `NRS_2_d3_pen.tex` prior to `\end{document}` at line 655). Text in `%`-comments, `\begin{comment}...\end{comment}` blocks (lines 263–298), and after `\end{document}` (lines 656–685) is uncompiled and excluded from consideration.

All counterexamples below compile under standard Lean axioms inside [`Errata.lean`](Papers/arxiv_2603_10728/Errata.lean) on the canonical `Papers.arxiv_2603_10728.ChebyshevShift ℤ` and `Multiset ℤ` carriers.

### 1. Missing Factor $\tilde{h}_1$ in the Definition of $W_1$

- **Source location**: `NRS_2_d3_pen.tex`, Section 2, Definition 2 of $W_0, W_1$ (line 149) vs. Theorem 1 (line 156), in `arXiv:2603.10728`.
- **Note**: Line 149 prints
  $$W_1(g_1, g_2, g_3) = S_{-1}(g_1) g_2 g_3 + g_1 g_2 S_{-1}(g_3) - S_{-1}(g_1) g_2 S_{-1}(g_3),$$
  omitting the factor $\tilde{h}_1$ (equivalently $h_1$) in the third term. Under this literal expression (`Papers.arxiv_2603_10728.ChebyshevShift.W₁Literal`), Theorem 1 ($W_1(g_1, g_2, g_3) = S_{-1}(W_0(g_1, g_2, g_3))$) does not hold. In contrast, the factor $\tilde{h}_1$ is present in Lemma 2 (Eq. (4), line 89), in the expansion inside the proof of Theorem 1 (line 174), and in the Section 4 recurrences (lines 440, 443, 548, 566).
- **Lean counterexamples**:
  - `Papers.arxiv_2603_10728.ChebyshevShift.erratum_W₁Literal_counterexample_one`: refutes `W₁Literal ℤ (ti ℤ 1) (ti ℤ 0) (ti ℤ 1) = shift ℤ (-1) (W₀ ℤ (ti ℤ 1) (ti ℤ 0) (ti ℤ 1))` (the left-hand side has coefficient `2` at $\tilde{h}_1$ and `-1` at $\tilde{h}_0$, whereas the right-hand side is $\tilde{h}_1$).
  - `Papers.arxiv_2603_10728.ChebyshevShift.erratum_W₁Literal_counterexample_two`: refutes the same identity at $(\tilde{h}_2, \tilde{h}_2, \tilde{h}_2)$.
- **Amended formalization**: `W₁` includes the factor `ti R 1` (`shift R (-1) g₁ * ti R 1 * g₂ * shift R (-1) g₃`), and `Papers.arxiv_2603_10728.ChebyshevShift.W₁_eq_shift_neg_one_W₀` proves Theorem 1 for all $g_1, g_2, g_3$ over any commutative ring.

### 2. Step-1 vs. Step-2 Multiplicity Inequality in Definition 5

- **Source location**: `NRS_2_d3_pen.tex`, Section 3, Definition 5 (line 305 vs. Eq. (10) on lines 308–311), Lemma 6 (lines 354–368), Theorem 2 (line 463), and Theorem 4 (line 590), in `arXiv:2603.10728`.
- **Note**: Line 305 states the left-side monotonicity condition for $R(c)$ with step `1`:
  $$\mathrm{mult}(c - i - 1, M) \le \mathrm{mult}(c - i, M) \le \mathrm{mult}(c + i, M) \qquad (i \ge 0)$$
  (`Papers.arxiv_2603_10728.LiteralPaperRc`), while lines 308–311 (Eq. (10)) immediately state that $M \in R(c)$ is a union of singletons $\{m_i\}$ ($m_i \ge c$) and step-2 intervals $[c - n_i, c + n_i]$ ($n_i \ge 1$). Because step-2 intervals skip intermediate integers of opposite parity, `LiteralPaperRc` disagrees with Eq. (10) and causes Lemma 6 ($[-i, i] \in R(0)$), Theorem 2 ($M_{1,0} \in R(4)$), and Theorem 4 ($M_{1,1} \in R(3)$) to fail under the literal inequality. Meanwhile, the proof of Lemma 7 (lines 384–395) uses only step-2 parity chains $\mathrm{mult}(c - i - 2, M) \le \mathrm{mult}(c - i, M)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2603_10728.ChebyshevShift.erratum_literalRc_interval_counterexample`: shows `[-1, 1] = {-1, 1}` fails `LiteralPaperRc 0` at `i = 0` (`count (-1) = 1 > 0 = count 0`).
  - `Papers.arxiv_2603_10728.ChebyshevShift.erratum_literalRc_left_mul_counterexample`: shows $\tilde{h}_1 \tilde{h}(\{0\}) = \tilde{h}([-1, 1])$ has no multiset representative in `LiteralPaperRc 0` (by injectivity of `tiMultiset`), giving a counterexample to Lemma 6 under `LiteralPaperRc` at `i = 1, c = 0, M = {0}`.
  - `Papers.arxiv_2603_10728.ChebyshevShift.erratum_literalRc_leadMultiset_one_counterexample`: computes `te 1 0 0 = ti ℤ 2 + ti ℤ 4 + ti ℤ 6` (`leadMultiset 1 = {2, 4, 6}`) and shows no multiset representative lies in `LiteralPaperRc 4` (since at `i = 1`, `count 2 = 1 > 0 = count 3`).
  - `Papers.arxiv_2603_10728.ChebyshevShift.erratum_literalRc_penMultiset_one_counterexample`: computes `te 1 0 1 = ti ℤ 1 + ti ℤ 3 + ti ℤ 5` (`penMultiset 1 = {1, 3, 5}`) and shows no multiset representative lies in `LiteralPaperRc 3` (at `i = 1`, `count 1 = 1 > 0 = count 2`).
- **Amended formalization**: `Papers.arxiv_2603_10728.ParityCone` uses the step-2 condition `M.count (c - i - 2) ≤ M.count (c - i) ∧ M.count (c - i) ≤ M.count (c + i)`, which is proved equivalent to Eq. (10) in `Papers.arxiv_2603_10728.mem_parityCone_iff_exists_union`, validating Lemmas 5–7 and Theorems 2 and 4.

### 3. Right-Hand Side Index `n + 1` and Omitted Base Case in Definition 7

- **Source location**: `NRS_2_d3_pen.tex`, Section 4.1, Definition 7 (lines 431–445) vs. proof of Theorem 2 (lines 474, 484–491), in `arXiv:2603.10728`.
- **Note**:
  1. In Eq. (13), Eq. (15), and the first three lines of $\tilde{e}(n+1, -1, 0)$ (lines 437–443), the right-hand sides write $\tilde{e}(n+1, 0, 0)$ and $\tilde{e}(n+1, 1, 0)$ in place of $\tilde{e}(n, 0, 0)$ and $\tilde{e}(n, 1, 0)$, turning the inductive definition into a self-referential fixed-point equation (`Papers.arxiv_2603_10728.ChebyshevShift.LiteralLeadStepEq`), even though line 444 uses $n$ on the right-hand side and lines 484–491 explicitly substitute $g_1 = g_2 = g_3 = \tilde{e}(n, 0, 0)$.
  2. Lines 432–434 define base values $\tilde{e}(0, 0, 0) = \tilde{h}_2$ and $\tilde{e}(0, 1, 0) = \tilde{h}_1$ without specifying $\tilde{e}(0, -1, 0)$, although line 444 depends on $\tilde{e}(n, -1, 0)$ and line 474 uses $\tilde{e}(0, -1, 0) = \tilde{e}(0, 1, 0) = \tilde{h}_1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2603_10728.ChebyshevShift.erratum_literalLeadStepEq_zero_spurious`: verifies `0` satisfies the literal fixed-point relation `LiteralLeadStepEq 0 (te 1 1 0)`.
  - `Papers.arxiv_2603_10728.ChebyshevShift.erratum_literalLeadStepEq_te_one_counterexample` (and `Papers.arxiv_2603_10728.ChebyshevShift.not_literalLeadStepEq_te_succ` for all `n`): verifies that the Theorem 2 element `te 1 0 0 = ti ℤ 2 + ti ℤ 4 + ti ℤ 6` does not satisfy `LiteralLeadStepEq (te 1 0 0) (te 1 1 0)`.
  - `Papers.arxiv_2603_10728.ChebyshevShift.erratum_te_zero_neg_one_zero_ne_zero`: verifies `te 0 (-1) 0 = ti ℤ 1 ≠ 0`.
- **Amended formalization**: `teLead` (exposed via `te n i 0`) uses index `n` on the right-hand sides of lines 437–443 and includes the base case `te 0 (-1) 0 = ti ℤ 1`, matching lines 474 and 484–491 and proving Theorem 2 and Corollary 1.

### Formalization Notes on Minor Typographical Slips

The following routine typographical slips appear in compiled prose/proofs or alignment punctuation without affecting mathematical statements, and are handled quietly in the Lean modules:
- Lemma 4 (line 218): relies on the standing parity assumption $a_i \equiv b_i \pmod 2$ from the preceding interval definition (line 205), made explicit in `Papers.arxiv_2603_10728.stepTwoInterval_minkowskiAdd_stepTwoInterval`.
- Proof of Theorem 1 (lines 174, 176): prints $W_0$ for $W_1$ on line 174 and cites Lemma 1 (Eq. (2)) instead of Lemma 2 (Eq. (4)) on line 176.
- Proof of Lemma 5 (lines 332, 337, 343): minor index/set typos inside the proof ($c+n_i$ vs. $c+n_i+1$, $j=1$ and $\in$ vs. $j=0$ and $=$, $c+1+c_2$ vs. $c_1+c_2$).
- Proof of Lemma 6 (lines 363, 367): index range printed as $j = -i$ to $i$ instead of $0$ to $i$, and $\tilde{h}([-i,i]+M) \in R(0+c)$ instead of $[-i,i]+M \in R(0+c)$.
- Section 4 prose/displays: `"sing"` for `"Using"` (line 417); $h_2$ for $\tilde{h}_2$ (line 476); omitted leading `+` signs at the start of Eq. (33) and Eq. (37) (lines 546, 550); missing closing parenthesis on line 555; $\tilde{e}(n,1,1)$ for $\tilde{e}(n+1,1,1)$ (line 568); repeated $\tilde{e}(n,0,1)$ arguments in lines 608–609 and omitted $[-i,i]$ shifts in line 628; truncated final sentence in Corollary 2's proof (line 640).

## Source & Attribution

- **Title**: On the leading and penultimate leading coefficients for NRS(2) applied to a cubic polynomial
- **Author**: Mario DeFranco
- **Copyright**: Copyright © 2026 Mario DeFranco (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2603.10728](https://arxiv.org/abs/2603.10728) (`arXiv:2603.10728v1`, staged preprint dated 2026-03-11; compiled source `NRS_2_d3_pen.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is offered as-is and without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2603_10728.lean`, `Papers/arxiv_2603_10728/*.lean`, and `README.md`) is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of `arXiv:2603.10728` into Lean 4, including explicit statement repairs recorded in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original author is implied.

## Scope

- **Compiled source coverage**: All definitions, lemmas, theorems, and corollaries compiled before `\end{document}` (line 655 of `NRS_2_d3_pen.tex`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), excluding `%`-commented passages, the `\begin{comment}...\end{comment}` block (lines 263–298), and draft notes after `\end{document}` (lines 656–685).
- **External context**: The introductory motivation from the NRS(2) iteration on $f(z) = \prod_{i=1}^3 (1 - u_i z)$ and the derivation of the coefficient recurrences from equations (5) and Definition 8 of the cited preprint (`arXiv:2602.12494`) are external to `arXiv:2603.10728` and are not formalized here. All self-contained algebraic identities, multiset cone combinatorics, recurrence formulas, $\mathrm{CH}_2^+$-positivity results (Sections 2–4), and a homogenization bridge verifying homogeneity, nonnegativity, and non-vanishing of the homogenized bivariate polynomials in $\mathbb{Z}[u_1, u_2]$ are fully proved.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Results |
|:--- |:--- |:--- |
| Carriers & Core Definitions | [`Defs.lean`](Papers/arxiv_2603_10728/Defs.lean) | `Papers.arxiv_2603_10728.ChebyshevShift` ($\tilde{\mathrm{CH}}_2$), `ti`, `shift`, `actX`, `IsCHPos`, `homogBivar`, `IsNonnegMultiset`, `minkowskiAdd`, `multisetShift`, `stepTwoInterval`, `ParityCone` ($R(c)$), `LiteralPaperRc`. |
| Section 2 (ring & projection) | [`ChebyshevShift.lean`](Papers/arxiv_2603_10728/ChebyshevShift.lean) | Clebsch–Gordan product closure of `IsCHPos` (`chebyshevS_mul_chebyshevS`, `IsCHPos.mul`), `proj` ($L$), `toLaurent`, non-unital ring structure `ChebyshevShift.instNonUnitalRing` (`mul_eq_proj_smul`, Lemma 3). |
| Section 2 (identities & Theorem 1) | [`ShiftIdentities.lean`](Papers/arxiv_2603_10728/ShiftIdentities.lean) | Lemmas 1–2 (`ti_mul_ti_sub_ti_pred_mul_ti_pred`, `ti_mul_ti_sub_ti_pred_mul_ti_succ`, `ti_mul_ti_mul_ti_sub`, `ti_mul_ti_mul_ti_pred_add`), `W₀`, `W₁`, `W₁Literal`, Theorem 1 (`W₁_eq_shift_neg_one_W₀`). |
| Bivariate Homogenization Bridge | [`Homogenization.lean`](Papers/arxiv_2603_10728/Homogenization.lean) | `homogBivar` linearity, action on `Polynomial.Chebyshev.S ℤ k` (`homogBivar_chebyshevS_self`, `homogBivar_chebyshevS`), homogeneity, and `IsCHPos` positivity/non-vanishing (`coeff_homogBivar_nonneg_of_mem_chPos`, `homogBivar_ne_zero_of_isCHPos_ne_zero`). |
| Section 3 (lines 183–233) | [`MultisetOps.lean`](Papers/arxiv_2603_10728/MultisetOps.lean) | `IsNonnegMultiset`, `minkowskiAdd`, `count_minkowskiAdd`, `multisetShift`, `stepTwoInterval`, Lemma 4 (`stepTwoInterval_minkowskiAdd_stepTwoInterval`). |
| Section 3 (lines 302–353) | [`ParityCone.lean`](Papers/arxiv_2603_10728/ParityCone.lean) | `ParityCone` ($R(c)$), union characterization (`mem_parityCone_iff_exists_union`, Eq. (10)), Lemma 5 (`parityCone_succ_subset`, `ParityCone.minkowskiAdd`, `ParityCone.multisetShift`). |
| Section 3 (lines 250–397) | [`MultisetCone.lean`](Papers/arxiv_2603_10728/MultisetCone.lean) | `tiMultiset`, `hMultiset`, `IsTildeCHPos`, `IsTildeCHCone`, `W₀_tiMultiset`, Lemma 6 (`ti_nat_mul_tiMultiset`, `ti_nat_mul_tiMultiset_mem_tildeCHCone`), Lemma 7 (`proj_tiMultiset_mem_chPos`, `IsTildeCHCone.proj_mem_chPos`), constructive `liftConeMul`. |
| Section 4 | [`LeadingCoefficients.lean`](Papers/arxiv_2603_10728/LeadingCoefficients.lean) | `teLead`, `tePen`, `te` (Definitions 7–8), `leadMultiset`, `penMultiset`, Theorem 2 (`te_one_zero_eq_shift`, `te_neg_one_zero_eq`, `te_zero_zero_eq_tiMultiset`, `leadMultiset_mem_parityCone`, `te_succ_zero_zero_eq`), Corollary 1 (`proj_te_zero_mem_chPos`), Theorem 3 (`te_one_one_eq_shift`, `te_neg_one_one_eq`), Theorem 4 (`te_zero_one_eq_tiMultiset`, `penMultiset_mem_parityCone`, `te_succ_zero_one_eq`), Corollary 2 (`proj_te_one_mem_chPos`). |
| Section 4 (Degrees, Parity & Positivity) | [`Positivity.lean`](Papers/arxiv_2603_10728/Positivity.lean) | Degree bounds (`natDegree_proj_te_zero_le`, `natDegree_proj_te_one_le`), parity purity (`even_of_mem_leadMultiset`, `odd_of_mem_penMultiset`), bivariate homogeneity, $\mathbb{Z}[u_1, u_2]$ nonnegativity and non-vanishing (`coeff_homogBivar_proj_te_zero_nonneg`, `coeff_homogBivar_proj_te_one_nonneg`, `homogBivar_proj_te_zero_ne_zero`, `homogBivar_proj_te_neg_one_one_ne_zero`, `homogBivar_proj_te_one_ne_zero_of_pos`), and `not_literalLeadStepEq_te_succ`. |
| Discrepancies & Benchmarks | [`Errata.lean`](Papers/arxiv_2603_10728/Errata.lean) | Compiling counterexamples for the literal definitions in [Formalization Notes](#formalization-notes) and explicit `n = 0, 1` evaluations (`proj_te_one_zero_zero_eq`, `proj_te_one_zero_one_eq`). |
| Umbrella | [`../arxiv_2603_10728.lean`](Papers/arxiv_2603_10728/) | Re-exports all modules of the formalization. |
