# Formalization of `arXiv:2604.21107`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A central limit theorem for the signatures of 2-bridge knots*
- **Author(s)**: Cody Baker, Moshe Cohen, Henry Dam, Rebecca Felber, Neal Madras, Ritvik Saha, Daisy Thackrah
- **Copyright**: Copyright © 2026 Cody Baker, Moshe Cohen, Henry Dam, Rebecca Felber, Neal Madras, Ritvik Saha, Daisy Thackrah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.21107 (`arXiv:2604.21107v1`); arXiv math.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Baker, Cohen, Dam, Felber, Madras, Saha, and Thackrah, *A central limit theorem for the signatures of 2-bridge knots* (`arXiv:2604.21107`, compiled source `arXivSubmission.tex`).

Every definition, cited background theorem (Ernst–Sumners counting formula, Cohen–Lowrance Jacobsthal count, CLMR signature recursion, symmetry, and consecutive-row binomial sum, and the De Moivre–Laplace central limit theorem), main theorem, exact Section 5 variance formula, asymptotic resolution of the Section 5 variance conjecture ($\operatorname{Var}_{T(c)} - (c - 5) \to 1/3$), and counterexample to each compiled erratum is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All paper declarations live inside `namespace Papers.arxiv_2604_21107` and are exported via `Papers/arxiv_2604_21107.lean`. Reusable 2-bridge knot Seifert-matrix and even continued-fraction theory is provided by `PaperLib.KnotTheory.SeifertMatrix.TwoBridge`.

## Module Map

- `PaperLib/KnotTheory/SeifertMatrix/TwoBridge.lean` — Reusable 2-bridge knot theory: even continued fractions, Schubert fractions, canonical Seifert matrix $V(b)$ and symmetrized matrix $V(b) + V(b)^T$, quadratic-form Sylvester inertia signature `Matrix.signature` over any linearly ordered field (via `TauCeti.LinearAlgebra.Matrix.Signature`) together with `TauCeti.KnotTheory.IsKnotSeifertMatrix` and `TauCeti.KnotTheory.knotDeterminant`, Murasugi–Shinohara sign-sum signature formula, crossing number, and palindromic/reversal involutions.
- `Papers/arxiv_2604_21107/BinomialCLT.lean` — Standard normal CDF $\Phi$ (`stdNormalCdf`), Lemma 4.3 (`tendsto_apply_of_tendsto_stdNormalCdf`), cumulative binomial sums `binCum`, standardized binomial CDF `stdBinomialCdf`, self-contained proof of the De Moivre–Laplace CLT (`tendsto_stdBinomialCdf`), and Jacobsthal numbers (`jacobsthal`) with closed-form and ratio limits.
- `Papers/arxiv_2604_21107/Defs.lean` — Finite crossing-number sets `twoBridgeSet` ($T(c)$), `twoBridgePalindromes` ($T_p(c)$), unoriented quotient `twoBridgeK` ($K(c)$), chiral quotient `twoBridgeChiralK`, signature invariants (`knotSig`, `chiralKnotSig`, `absKnotSig`), and signature counting/cumulative functions (`sigCount`, `palSigCount`, `cumSigCount`, `avgKnotSigCount`, `avgKnotCumSigCount`, `chiralKnotCumSigCount`, `absKnotCumSigCount`).
- `Papers/arxiv_2604_21107/PalindromesAndChiral.lean` — Exact palindrome counts `|T_p(c)| = J(⌊(c-1)/2⌋)`, even-crossing vanishing of palindromic signatures, and chiral/unoriented quotient cardinality and signature comparison bounds.
- `Papers/arxiv_2604_21107/SignatureRecursion.lean` — First-principles proofs of Proposition 2.2 (`card_twoBridgeSet_eq_jacobsthal`, `card_twoBridgeSet_closed_form`, `card_twoBridgeSet_rec`), Lemma 2.4 (`sigCount_rec_odd`, `sigCount_rec_even_ne`, `sigCount_rec_even_neg_two`), Proposition 2.5 (`sigCount_even_sym`, `sigCount_odd_two_eq_four_add_one`, `sigCount_odd_sym_of_ge_six_or_le_zero`), and Theorem 2.6 (`sigCount_odd_add_even_eq_choose`, `sigCount_even_add_odd_eq_choose`).
- `Papers/arxiv_2604_21107/ClosedFormulas.lean` — Example 3.1 (`example_ten_zero`, `example_ten_row`), Example 3.2 base cases, alternating parity induction steps (`sigCount_even_step_of_odd`, `sigCount_odd_step_of_even`), and Theorem 1.2 (`sigCount_even_formula`, `sigCount_odd_formula`, `sigCount_odd_formula_ne_one`, `sigCount_odd_formula_one`).
- `Papers/arxiv_2604_21107/CentralLimit.lean` — Theorem 2.1 (`card_twoBridgeK_ernst_sumners`), asymptotic ratios (`tendsto_two_pow_div_card_twoBridgeSet`, `tendsto_card_twoBridgeSet_div_two_mul_card_twoBridgeK`), even and odd subsequence CLTs, Theorem 4.2 (`clt_twoBridgeSet`), Theorem 1.1 in all three faithful forms (`clt_avgKnotSig`, `clt_chiralKnotSig`, `clt_absKnotSig`), and explicit non-vacuity verification (`nonvacuity_twoBridge_clt`).
- `Papers/arxiv_2604_21107/VarianceAndErrata.lean` — Section 5 exact means and variances (`sigVarT_even_eq`, `sigVarK_even_eq`, `sigVarT_odd_eq`), asymptotic resolution of the Section 5 variance conjecture (`tendsto_sigVarT_sub_linear`), exact rational Table 3 and Table 4 entries, and formal disproofs of all compiled errata.
- `Papers/arxiv_2604_21107.lean` — Top-level export module.

## Paper-to-Lean Correspondence

| Paper Item (`arXivSubmission.tex`) | Lean Declaration (`Papers.arxiv_2604_21107.*`) |
| --- | --- |
| Theorem 1.1 (`thm:CLT`, `eq.CLTk`) | `clt_avgKnotSig`, `clt_chiralKnotSig`, `clt_absKnotSig` |
| Theorem 1.2 (`thm:sums`, `eq:even`, `eq:odd`, `eq:odd2`) | `sigCount_even_formula`, `sigCount_odd_formula`, `sigCount_odd_formula_ne_one`, `sigCount_odd_formula_one` |
| Theorem 2.1 (`thm:ernstsumners`) | `three_mul_card_twoBridgeK_mod_four`, `card_twoBridgeK_ernst_sumners` |
| Proposition 2.2 (`prop:CohLowT`) | `card_twoBridgeSet_eq_jacobsthal`, `card_twoBridgeSet_closed_form`, `card_twoBridgeSet_rec` |
| Definition 2.3 (`def:palindrome`) | `twoBridgePalindromes`, `two_mul_card_twoBridgeK`, `knotSig_eq_zero_of_pal_of_even`, `palSigCount_of_even` |
| Lemma 2.4 (`lem:signaturerecursion2`, `eq:recursion2`) | `sigCount_rec_odd`, `sigCount_rec_even_int`, `sigCount_rec_even_ne`, `sigCount_rec_even_neg_two` |
| Proposition 2.5 (`prop:sym`) | `sigCount_even_sym`, `sigCount_odd_two_eq_four_add_one`, `sigCount_odd_sym_of_ge_six_or_le_zero` |
| Theorem 2.6 (`thm:binomials`) & alternative case | `sigCount_odd_add_even_eq_choose`, `sigCount_even_add_odd_eq_choose` |
| Example 3.1 (`ex:10`, `tab:pascal`) | `example_ten_zero`, `example_ten_row` |
| Example 3.2 (`ex:basecases`) | `sigCount_three_eq_oddSigSum`, `sigCount_four_eq_evenSigSum`, `sigCount_five_eq_oddSigSum` |
| Section 3.1 & 3.2 parity induction | `sigCount_even_step_of_odd`, `sigCount_odd_step_of_even` |
| Equation `eq.Tlim` & `eq.KTlim` | `tendsto_two_pow_div_card_twoBridgeSet`, `tendsto_card_twoBridgeSet_div_two_mul_card_twoBridgeK` |
| Theorem 4.2 (`thm-CLT`, `eq.CLT2m`) | `clt_twoBridgeSet` |
| Lemma 4.3 (`lem-unifcont`) | `tendsto_apply_of_tendsto_stdNormalCdf`, `tendsto_cdf_apply_of_tendsto_stdNormalCdf` |
| Equations `eq.ssumcum`, `eq.rhodef`, `eq.binCLT`, `eq.rhoconv` | `cumSigCount_even_eq_sum_binCum`, `rhoTerm`, `tendsto_stdBinomialCdf`, `tendsto_rhoTerm` |
| Section 5 variances & Conjecture | `sigVarT_even_eq`, `sigVarK_even_eq`, `sigVarT_odd_eq`, `tendsto_sigVarT_sub_linear` |

## Formalization Notes

Five mathematical and numerical discrepancies in `arXivSubmission.tex` (concerning $\operatorname{Var}_{K(2m)}$ vs. $\operatorname{Var}_{T(2m)}$, Table 3 entries for $c = 16, 18, 20$ and divisibility by $455$, Table 4 entries for $c = 7, 9, 11, 13, 15, 17, 19$, half-integrality of the Burnside average $k(c, \sigma)$ on $K(c)$, and a sign typo in the threshold of $A_m(t)$) are documented with formal counterexamples and repairs in [Formalization Notes](#formalization-notes).

Source: Cody Baker, Moshe Cohen, Henry Dam, Rebecca Felber, Neal Madras, Ritvik Saha, and Daisy Thackrah, *A central limit theorem for the signatures of 2-bridge knots*, `arXiv:2604.21107` (`arXivSubmission.tex`).

Five mathematical and numerical discrepancies were identified in the compiled LaTeX source. Each discrepancy has a formal counterexample or disproof proved under standard Lean axioms in `Papers/arxiv_2604_21107/VarianceAndErrata.lean` together with the corrected statement and full downstream formalization. None of these discrepancies invalidates the main closed formulas (Theorem 1.2) or the central limit theorems (Theorems 1.1 and 4.2).

### 1. Variance over `K(2m)` versus `T(2m)` (`arXivSubmission.tex:880, 884, 895`)

- **Compiled claim**: Section 5 (`arXivSubmission.tex:880`) states that for even crossing number $c = 2m$, the signature variance is the same over both $T(2m)$ and $K(2m)$ because all palindromic knots in $T_p(2m)$ have signature $0$ (repeated in the Table 3 header at `arXivSubmission.tex:884` and caption at `arXivSubmission.tex:895`).
- **Issue**: Because $2|K(2m)| = |T(2m)| + |T_p(2m)|$ with $|T_p(2m)| > 0$ for every $m \ge 3$, including the zero-signature palindromic knots leaves the numerator unchanged (in the double-counted Burnside average) while strictly increasing the denominator from $|T(2m)|$ to $2|K(2m)|$. Consequently,
  $$\operatorname{Var}_{K(2m)}(\sigma) = \frac{|T(2m)|}{2|K(2m)|}\operatorname{Var}_{T(2m)}(\sigma) < \operatorname{Var}_{T(2m)}(\sigma)$$
  for all $m \ge 3$.
- **Formal disproof and repair**:
  - `Papers.arxiv_2604_21107.sigVarK_even_eq` and `Papers.arxiv_2604_21107.sigVarK_even_eq_absKnotSig` establish the exact ratio $\operatorname{Var}_{K(2m)} = \frac{|T(2m)|}{2|K(2m)|}\operatorname{Var}_{T(2m)}$ (and show that it coincides with the second moment of $|\sigma|$ over the unoriented quotient $K(2m)$).
  - `Papers.arxiv_2604_21107.sigVarK_even_lt_sigVarT_even` proves $\operatorname{Var}_{K(2m)} < \operatorname{Var}_{T(2m)}$ for all $m \ge 3$.
  - `Papers.arxiv_2604_21107.sigVar_six_counterexample` gives the explicit witness at $c = 6$: $\operatorname{Var}_{T(6)} = 8/5 = 1.6$, whereas $\operatorname{Var}_{K(6)} = 4/3 \ne 8/5$.

### 2. Table 3 values for `c = 16, 18, 20`, divisibility by `455`, and the Section 5 conjecture (`arXivSubmission.tex:891–893, 898, 918–920`)

- **Compiled claims**:
  1. Table 3 (`arXivSubmission.tex:891–893`) lists the variances for $c = 16, 18, 20$ as $11.33626374$, $13.33626374$, and $15.33626374$.
  2. The remark at `arXivSubmission.tex:898` asserts that $455$ is a factor of $|T(c)|$ for $c = 16, 18, 20$.
  3. The Section 5 Conjecture (`arXivSubmission.tex:918–920`) proposes that the variance over $T(c)$ is approximately $c - 5 + 0.336$.
- **Issue**: From the exact closed form
  $$\operatorname{Var}_{T(2m)}(\sigma) = 2m - 5 + \frac{1}{3} + \frac{2(m - 1)}{4^{m - 1} - 1},$$
  the fractional part at $c = 14$ is indeed $153/455 \approx 0.336263736$ with $|T(14)| = 1365 = 3 \cdot 455$. However, for $c = 16, 18, 20$, the cardinalities are $|T(16)| = 5461$, $|T(18)| = 21845$, and $|T(20)| = 87381$, none of which is divisible by $455$, and the true variances are:
  - $\operatorname{Var}_{T(16)} = 61896/5461 \approx 11.334187878 < 11.335$,
  - $\operatorname{Var}_{T(18)} = 291272/21845 \approx 13.333577478 < 13.334$,
  - $\operatorname{Var}_{T(20)} = 148872/9709 \approx 15.333401998 < 15.334$.
  Asymptotically, $\operatorname{Var}_{T(c)}(\sigma) - (c - 5) \to 1/3$ as $c \to \infty$ (not $0.336$).
- **Formal disproof and repair**:
  - `Papers.arxiv_2604_21107.sigVarT_even_eq` proves the exact closed formula for $\operatorname{Var}_{T(2m)}$ ($m \ge 2$).
  - `Papers.arxiv_2604_21107.card_twoBridgeSet_not_dvd_455` proves $455 \mid |T(14)|$ while $455 \nmid |T(16)|$, $455 \nmid |T(18)|$, and $455 \nmid |T(20)|$.
  - `Papers.arxiv_2604_21107.sigVarT_sixteen`, `Papers.arxiv_2604_21107.sigVarT_eighteen`, `Papers.arxiv_2604_21107.sigVarT_twenty`, and `Papers.arxiv_2604_21107.sigVarT_table3_disproof` establish the exact rational values and strict upper bounds refuting the printed Table 3 entries for $c = 16, 18, 20$.
  - `Papers.arxiv_2604_21107.tendsto_sigVarT_sub_linear` resolves the Section 5 conjecture by proving $\operatorname{Var}_{T(c)} - (c - 5) \to 1/3$ as $c \to \infty$.

### 3. Table 4 variance entries for odd crossing numbers `c = 7, 9, 11, 13, 15, 17, 19` (`arXivSubmission.tex:906–912`)

- **Compiled claims**: Table 4 (`arXivSubmission.tex:906–912`) lists $\operatorname{Var}_{T(7)} = 2.454545455$, $\operatorname{Var}_{T(9)} = 4.348837209$, $\operatorname{Var}_{T(11)} = 6.333333333$, $\operatorname{Var}_{T(13)} = 8.332357247$, $\operatorname{Var}_{T(15)} = 10.33663004$, $\operatorname{Var}_{T(17)} = 12.33635531$, and $\operatorname{Var}_{T(19)} = 14.33628663$.
- **Issue**: Using the exact odd mean $\mu_{T(2m+1)} = 3 - 1/|T(2m+1)|$ (`Papers.arxiv_2604_21107.sigMeanT_odd_eq`) and exact odd population variance (`Papers.arxiv_2604_21107.sigVarT_odd_eq`), the Table 4 entries at $c = 7, 9, 11, 13$ are the second moments centered at $3$ ($27/11$, $187/43$, $19/3$, $5691/683$) rather than at the true mean $3 - 1/|T(c)|$, so each exceeds the true population variance by $1/|T(c)|^2$; at $c = 15, 17, 19$, the entries additionally carry the same $\approx +0.003$ offset seen in Table 3:
  - $\operatorname{Var}_{T(7)} = 296/121 = 27/11 - 1/121 \approx 2.446280992 < 2.447$ (true mean $32/11$),
  - $\operatorname{Var}_{T(9)} = 8040/1849 = 187/43 - 1/1849 \approx 4.348296376$ (vs. $187/43 \approx 4.348837209$),
  - $\operatorname{Var}_{T(11)} = 185192/29241 = 19/3 - 1/29241 \approx 6.333299135$ (vs. $19/3 \approx 6.333333333$),
  - $\operatorname{Var}_{T(13)} = 3886952/466489 = 5691/683 - 1/466489 \approx 8.332355104$ (vs. $5691/683 \approx 8.332357247$),
  - $\operatorname{Var}_{T(15)} = 77066088/7458361 \approx 10.332844978 < 10.333$,
  - $\operatorname{Var}_{T(17)} = 1471491944/119311929 \approx 12.333150225 < 12.334$,
  - $\operatorname{Var}_{T(19)} = 27360833384/1908903481 \approx 14.333272298 < 14.334$.
- **Formal disproof and repair**:
  - `Papers.arxiv_2604_21107.sigMeanT_odd_eq` and `Papers.arxiv_2604_21107.sigVarT_odd_eq` give the exact closed forms for all $m \ge 1$.
  - `Papers.arxiv_2604_21107.sigVarT_seven`, `Papers.arxiv_2604_21107.sigVarT_nine`, `Papers.arxiv_2604_21107.sigVarT_eleven`, `Papers.arxiv_2604_21107.sigVarT_thirteen`, `Papers.arxiv_2604_21107.sigVarT_fifteen`, `Papers.arxiv_2604_21107.sigVarT_seventeen`, `Papers.arxiv_2604_21107.sigVarT_nineteen`, and `Papers.arxiv_2604_21107.sigVarT_table4_disproof` establish the exact rational values for all seven rows of Table 4 and the strict upper bounds at $c = 7, 15, 17, 19$.

### 4. Half-integrality of `k(c, σ)` on the unoriented quotient `K(c)` (`arXivSubmission.tex:830–840`)

- **Compiled claim**: The definition at `arXivSubmission.tex:830–840` defines $k(c, \sigma)$ as the number of knots in $K(c)$ with signature $\sigma$ (where $K(c)$ identifies chiral pairs, as in Theorem 2.1 at `arXivSubmission.tex:344`), while stating $k(c, \sigma) = \frac{1}{2}(s(c, \sigma) + s_p(c, \sigma))$.
- **Issue**: Identifying a chiral knot with its mirror image negates its signature ($\sigma \mapsto -\sigma$), so signed signature is not well-defined as a function on $K(c)$ (only $|\sigma|$ is well-defined on $K(c)$, whereas signed $\sigma$ is well-defined on the chiral quotient $K_{\mathrm{chiral}}(c)$). Correspondingly, the Burnside average $\frac{1}{2}(s(c, \sigma) + s_p(c, \sigma))$ is not always an integer: at $c = 6$ and $\sigma = 2$, $s(6, 2) = 1$ and $s_p(6, 2) = 0$, so $k(6, 2) = 1/2$.
- **Formal disproof and repair**:
  - `Papers.arxiv_2604_21107.avgKnotSigCount_six_two_not_int` proves `avgKnotSigCount 6 2 = 1 / 2`.
  - Theorem 1.1 (`thm:CLT`) is formalized in all three faithful interpretations: `Papers.arxiv_2604_21107.clt_avgKnotSig` for the paper's Burnside-averaged `avgKnotCumSigCount`, `Papers.arxiv_2604_21107.clt_chiralKnotSig` for signed signatures on the chiral quotient `twoBridgeChiralK`, and `Papers.arxiv_2604_21107.clt_absKnotSig` for absolute signatures $|\sigma|$ on the unoriented quotient `twoBridgeK` (converging to the folded normal CDF $2\Phi(t) - 1$ for $t \ge 0$ and $0$ for $t < 0$).

### 5. Sign typo in the binomial threshold of `A_m(t)` (`arXivSubmission.tex:793`)

- **Compiled claim**: In the odd crossing-number proof of Theorem 4.2, `arXivSubmission.tex:793` writes
  $$A_m(t) = \frac{2^{2m-1}}{|T(2m+1)|}\frac{\operatorname{Bin}\!\left(2m-1,\, \le (t/2)\sqrt{2m+1} - m + 1\right)}{2^{2m-1}},$$
  with $-m + 1$ in place of $+m - 1$, conflicting with the summation bound $k \le (t/2)\sqrt{2m+1} + m - 1$ at `arXivSubmission.tex:785` and the centered probability at `arXivSubmission.tex:803`.
- **Formal disproof and repair**:
  - `Papers.arxiv_2604_21107.odd_binCum_threshold_counterexample` verifies that at $m = 2, t = 0$, the printed threshold $(0/2)\sqrt{5} - 2 + 1 = -1$ gives $\operatorname{Bin}(3, \le -1) = 0$, whereas the true threshold $(0/2)\sqrt{5} + 2 - 1 = 1$ gives $\operatorname{Bin}(3, \le 1) = 4 = s(5, \le 0) + s(6, \le 0)$.
  - `Papers.arxiv_2604_21107.oddTermA` uses the corrected threshold $+m - 1$ and completes the proof of `Papers.arxiv_2604_21107.tendsto_oddTermA`, `Papers.arxiv_2604_21107.tendsto_cumSigCount_odd`, and Theorem 4.2 (`Papers.arxiv_2604_21107.clt_twoBridgeSet`).
