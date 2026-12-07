# Tribonacci Numbers That Are Palindromic Concatenations of Two Distinct Repdigits

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint:

> Khady Faye and Bernadette Faye, *Tribonacci numbers that are palindromic concatenations of two
> distinct repdigits*, `arXiv:2610.15770v1` (compiled manuscript
> `tribonacci_palindrome_concatenation_v4.tex`).

## Formalization Notes

The notes below record two minor literal statement discrepancies encountered while formalizing
Khady Faye and Bernadette Faye, *Tribonacci numbers that are palindromic concatenations of two
distinct repdigits*, https://arxiv.org/abs/2610.15770 (`arXiv:2610.15770v1`, compiled manuscript
`tribonacci_palindrome_concatenation_v4.tex`). Neither affects the mathematical validity of the
paper's reduction pipeline or the main classification theorem (Theorem 1.1).

---

### 1. Boundary Case $x = 0$ in Lemma 2.4

- **Source location**: Section 2.3, Lemma 2.4 (`tribonacci_palindrome_concatenation_v4.tex`, lines 345–348 of `arXiv:2610.15770v1`):
  > If $x \in \mathbb{R}$ satisfies $|x| < \frac{1}{2}$, then $|\log(1 + x)| < \frac{3}{2}|x|$.
- **Note**: At $x = 0$, the hypothesis $|0| = 0 < \frac{1}{2}$ holds, whereas both
  sides of the conclusion equal $0$ ($|\log(1 + 0)| = 0 = \frac{3}{2}|0|$), so the strict
  inequality $<$ becomes equality at the single point $x = 0$.
- **Lean refutation on $\mathbb{R}$**:
  - `Papers.arxiv_2610_15770.not_forall_abs_log_one_add_lt_three_halves_mul_abs`
    (`Papers/arxiv_2610_15770/ReductionTools.lean`), proved under standard Lean axioms.
- **Amended statements and downstream impact**:
  - `Papers.arxiv_2610_15770.abs_log_one_add_lt_of_abs_lt_half` proves the strict inequality
    $|\log(1 + x)| < \frac{3}{2}|x|$ for all $x \in \mathbb{R}$ with $x \ne 0$ and
    $|x| < \frac{1}{2}$.
  - `Papers.arxiv_2610_15770.abs_log_one_add_le_of_abs_lt_half` proves the non-strict inequality
    $|\log(1 + x)| \le \frac{3}{2}|x|$ for all $x \in \mathbb{R}$ with $|x| < \frac{1}{2}$.
  - `Papers.arxiv_2610_15770.abs_sub_lt_two_mul_abs_exp_sub_one` derives the exponential
    corollary $|z| < 2 |e^z - 1|$ for $z \ne 0$ with $|e^z - 1| < \frac{1}{2}$. Because the paper
    independently proves $\Lambda_1 \ne 0$ and $\Gamma_2 \ne 0$ before invoking Lemma 2.4 in
    Section 3.2, $x \ne 0$ holds at every point of application.

---

### 2. Six-Decimal Truncation Direction in Lemma 3.1

- **Source location**: Section 3.1, Lemma 3.1 (`tribonacci_palindrome_concatenation_v4.tex`, lines 381–388 of `arXiv:2610.15770v1`):
  > Every solution of (8) with $\ell, m \ge 1$ satisfies $|n - 3.778583\, N| < 2$ with
  > $N = 2\ell + m$, where $\frac{\log 10}{\log \alpha} < 3.778583$.
- **Note**:
  1. For the dominant root $\alpha = 1.839286755214161\ldots$ of $x^3 - x^2 - x - 1$, one has
     $\log \alpha = 0.609377863436006\ldots$ and $\log 10 = 2.302585092994045\ldots$, so the ratio
     is $\frac{\log 10}{\log \alpha} = 3.778583422789\ldots$. Thus $3.778583$ is the downward
     six-decimal truncation rather than an upper bound:
     $$3.778583 < \frac{\log 10}{\log \alpha} < 3.778584.$$
  2. In the proof of Lemma 3.1 (lines 390–401), the authors deduce
     $-1.217 < n \log \alpha - N \log 10 < 1.091$ purely from the $N$-digit bounds
     $10^{N-1} \le T_n < 10^N$ ($N \ge 3$) and divide by $\log \alpha$. That argument establishes
     $\bigl|n - \frac{\log 10}{\log \alpha} N\bigr| < \frac{1.217}{0.6093} < 2$ unconditionally for
     every $N$-digit Tribonacci number $T_n$, whereas replacing $\frac{\log 10}{\log \alpha}$ by the
     rounded constant $3.778583$ accumulates a linear drift
     $\bigl(\frac{\log 10}{\log \alpha} - 3.778583\bigr) N \approx 4.228 \times 10^{-7} N$ that
     exceeds $4$ once $N \ge 10^7$ (prior to the subsequent Matveev and Baker–Davenport bounds on
     $N$).
- **Lean refutations on genuine carriers**:
  - `Papers.arxiv_2610_15770.three_point_778583_lt_log_ten_div_log_alpha` and
    `Papers.arxiv_2610_15770.not_log_ten_div_log_alpha_lt_3_778583`
    (`Papers/arxiv_2610_15770/AbsoluteBound.lean`), giving a counterexample to the subsidiary inequality
    $\frac{\log 10}{\log \alpha} < 3.778583$ on the Tribonacci constant `tribonacciAlpha`.
  - `Papers.arxiv_2610_15770.exists_ten_pow_bounds_and_not_abs_sub_3_778583_lt_two`
    (`Papers/arxiv_2610_15770/AbsoluteBound.lean`), exhibiting a genuine Tribonacci number
    `tribonacci n` ($n \ge 1$) of decimal length $N = 10^7 \ge 3$ ($10^{N-1} \le T_n < 10^N$) for
    which $|n - 3.778583\, N| \ge 2$, proved under standard Lean axioms.
- **Amended statements and downstream impact**:
  - `Papers.arxiv_2610_15770.log_ten_div_log_alpha_lt_3_778584` establishes the sharp upper bound
    $\frac{\log 10}{\log \alpha} < 3.778584$.
  - `Papers.arxiv_2610_15770.abs_sub_log_ten_div_log_alpha_mul_lt_two` and
    `Papers.arxiv_2610_15770.abs_sub_log_ten_div_log_alpha_lt_two_of_solution` prove the exact
    inequality $\bigl|n - \frac{\log 10}{\log \alpha} N\bigr| < 2$ unconditionally for all $n \ge 1$
    and $N \ge 3$ with $10^{N-1} \le T_n < 10^N$, and hence on all putative solutions.
  - `Papers.arxiv_2610_15770.abs_sub_3_778583_mul_lt_two_of_le_6000` proves the six-decimal form
    $|n - 3.778583\, N| < 2$ for all $3 \le N \le 6000$ (inhabited at $n = 11, N = 3$ with
    $T_{11} = 274$ in `abs_sub_3_778583_mul_lt_two_eleven_three`), and
    `Papers.arxiv_2610_15770.abs_sub_3_778583_mul_lt_two_of_solution` recovers it on solutions
    once $N \le 74$ is established in Lemma 3.6.
  - All downstream size estimates in Section 3 ($2\ell + m < n$, $\ell + m < n$, and
    $n < 7.5572\,(\ell + m) + 5.5$, since $2 \times 3.778584 = 7.557168 < 7.5572$) follow directly
    from the exact ratio without modification.

## Source & Attribution

- **Title**: *Tribonacci numbers that are palindromic concatenations of two distinct repdigits*
- **Author(s)**: Khady Faye, Bernadette Faye
- **Copyright**: Copyright © 2026 Khady Faye, Bernadette Faye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15770 (`arXiv:2610.15770`, version `arXiv:2610.15770v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

All definitions, intermediate lemmas, continued-fraction reductions, finite-range checks, and the
main non-existence theorem from `arXiv:2610.15770v1` are formalized in `namespace
Papers.arxiv_2610_15770`:

- **External Diophantine pillar**: Theorem 2.2 (Matveev's explicit lower bound for nonzero linear
  forms in logarithms of positive real algebraic numbers, Matveev 2000) is derived via
  `PaperLib.Real.matveev_linearForm_log` in
  `PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`, which is proved from the
  canonical `PaperLib` megatheorem `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` in
  `PaperLib.NumberTheory.DiophantineApproximation.Matveev`. Consequently, declarations in
  `AbsoluteBound.lean` and `MainTheorem.lean` that depend on the absolute upper bound
  $n < 1.3 \times 10^{32}$ depend on `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` in
  addition to Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Results proved under standard Lean axioms**: Every other component of the paper — decimal
  repdigit and palindrome algebra (`RepdigitPalindrome.lean`), the Tribonacci Binet formulas,
  Cardano roots, cubic field $\mathbb{Q}(\alpha)$, splitting-field degree $6$ and Galois group
  $\mathrm{Gal}(\mathbb{K}/\mathbb{Q}) \simeq S_3$, and absolute logarithmic Weil height
  $h(g(\alpha)) = \frac{\log 44}{3}$ (`Preliminaries.lean`), height inequalities, the
  Dujella–Pethő reduction lemma, high-precision `atanh` logarithm enclosures
  (`ReductionTools.lean`), the certified $75$-digit continued-fraction convergents of
  $\theta = \frac{\log \alpha}{\log 10}$ and all $9 + 2916$ Baker–Davenport elimination instances
  (`ThetaConvergents.lean`), and the exhaustive verification for $n < 295$ (`MainTheorem.lean`) —
  is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source statement discrepancies**: Two minor literal boundary/truncation points in Lemma 2.4
  (`x = 0`) and Lemma 3.1 ($\frac{\log 10}{\log \alpha} = 3.77858342\ldots > 3.778583$) are
  documented with compiling Lean counterexamples and amended statements in
  `## Formalization Notes`.

---

## Axioms

Kernel axiom auditing (`lake exe axioms --root Papers`) confirms that all declarations in this
formalization depend exclusively on Lean's foundational axioms and one `PaperLib` megatheorem:

- `propext`
- `Classical.choice`
- `Quot.sound`
- `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (Matveev 2000, Corollary 2.3,
  imported via `PaperLib.Real.matveev_linearForm_log` in
  `PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`)

---

## Main Results

Let $(T_n)_{n \ge 0}$ (`Papers.arxiv_2610_15770.tribonacci`) be the Tribonacci sequence defined by
$T_0 = 0$, $T_1 = T_2 = 1$, and $T_{n+3} = T_{n+2} + T_{n+1} + T_n$ (so $T_3 = 2$ and
$T_n = T_{n-1} + T_{n-2} + T_{n-3}$ for $n \ge 4$). A positive integer $X$ is a *palindromic
concatenation of two distinct repdigits* (`Papers.arxiv_2610_15770.IsPalindromicRepdigitConcat`)
if its base-$10$ expansion has the block form
$$\overline{\underbrace{d_1 \cdots d_1}_{\ell}\ \underbrace{d_2 \cdots d_2}_{m}\ \underbrace{d_1 \cdots d_1}_{\ell}},
\qquad 1 \le d_1 \le 9,\quad 0 \le d_2 \le 9,\quad d_1 \ne d_2,\quad \ell, m \ge 1,$$
equivalently $X = d_1 R_\ell (10^{\ell+m} + 1) + d_2 R_m 10^\ell$ with $R_j = (10^j - 1)/9$
(`Papers.arxiv_2610_15770.palindromicRepdigitConcat`).

The main theorem (Theorem 1.1) is formalized in three equivalent forms in
`Papers/arxiv_2610_15770/MainTheorem.lean`:

- `Papers.arxiv_2610_15770.not_isPalindromicRepdigitConcat_tribonacci`:
  `∀ n : ℕ, ¬ IsPalindromicRepdigitConcat (tribonacci n)`.
- `Papers.arxiv_2610_15770.not_exists_tribonacci_isPalindromicRepdigitConcat`:
  `¬ ∃ n ≥ 1, IsPalindromicRepdigitConcat (tribonacci n)`.
- `Papers.arxiv_2610_15770.tribonacci_ne_palindromicRepdigitConcat`:
  for all $n, d_1, d_2, \ell, m \in \mathbb{N}$ with $1 \le \ell$, $1 \le m$, $1 \le d_1 \le 9$,
  $d_2 \le 9$, and $d_1 \ne d_2$, `tribonacci n ≠ palindromicRepdigitConcat d₁ d₂ ℓ m`.

---

## Section-to-Module Mapping

| Paper section / item | Lean module | Key declarations (`Papers.arxiv_2610_15770.*`) |
|:--- |:--- |:--- |
| §1 Introduction (Eq. (1), Padovan examples $151, 616$), §3.1 (Eqs. (8)–(9)), Lemma 3.3 (Eq. (15)) | `Papers/arxiv_2610_15770/RepdigitPalindrome.lean` | `repunit`, `IsRepdigit`, `palindromicRepdigitConcat`, `IsPalindromicRepdigitConcat`, `isPalindromicRepdigitConcat_iff_exists_eq`, `nine_mul_palindromicRepdigitConcat_add_eq`, `tribonacciM`, `nine_mul_sub_add_eq_ten_pow_mul_tribonacciM`, `half_ten_pow_le_tribonacciM`, `isPalindromicRepdigitConcatBool`, `isPalindromicRepdigitConcat_151`, `isPalindromicRepdigitConcat_616` |
| §2.1 Tribonacci sequence (Eqs. (2)–(5)), Galois group $\mathrm{Gal}(\mathbb{K}/\mathbb{Q}) \simeq S_3$, Lemma 2.1 | `Papers/arxiv_2610_15770/Preliminaries.lean` | `tribonacci`, `tribonacciCharPoly`, `irreducible_tribonacciCharPoly`, `tribonacciAlpha`, `tribonacciBeta`, `tribonacciGamma`, `tribonacciGAlpha`, `tribonacciError`, `tribonacci_binet`, `tribonacci_dresden_binet`, `abs_tribonacci_sub_dresden_lt_half`, `tribonacci_pow_bounds`, `tribonacciField`, `tribonacciConjHom`, `finrank_splittingField_tribonacciCharPoly`, `nonempty_gal_tribonacciCharPoly_mulEquiv_perm_fin_three`, `minpoly_tribonacciGAlpha`, `absLogHeight₁_tribonacciGAlpha` |
| §2.2 Logarithmic heights (Eq. (6)) & Theorem 2.2 (Eq. (7)), §2.3 Lemma 2.3 & Lemma 2.4 | `Papers/arxiv_2610_15770/ReductionTools.lean` | `absLogHeight₁_rat_eq_log_max`, `absLogHeight₁_add_le`, `absLogHeight₁_mul_le`, `absLogHeight₁_zpow`, `matveev_linearForm_bound`, `dujella_petho`, `dujella_petho_of_convergent`, `abs_log_one_add_lt_of_abs_lt_half`, `abs_log_one_add_le_of_abs_lt_half`, `abs_sub_lt_two_mul_abs_exp_sub_one`, `atanhLbScaled_le_mul_log`, `mul_log_le_atanhUbScaled` |
| §3.1 Lemma 3.1, $\Lambda_1$ (Eqs. (10)–(14)) & Lemma 3.2, $\Gamma_2$ (Eqs. (16)–(19)) & Lemma 3.4 | `Papers/arxiv_2610_15770/AbsoluteBound.lean` | `abs_sub_log_ten_div_log_alpha_mul_lt_two`, `abs_sub_3_778583_mul_lt_two_of_le_6000`, `abs_sub_log_ten_div_log_alpha_lt_two_of_solution`, `digitLen_lt_index_of_solution`, `index_lt_7_5572_mul_add_5_5_of_solution`, `tribonacciLambda1`, `tribonacciLambda1_ne_zero`, `log_abs_tribonacciLambda1_ge`, `ell_lt_tribonacciBoundF_of_solution`, `tribonacciGamma2`, `tribonacciGamma2_ne_zero`, `log_abs_tribonacciGamma2_ge`, `ell_add_m_lt_tribonacciBoundG_of_solution`, `lt_1_3e32_of_lt_boundG`, `final_absolute_bounds_of_solution` |
| §3.2 Convergents of $\theta = \frac{\log \alpha}{\log 10}$ (Eqs. (20)–(21)) and Dujella–Pethő Step 1 & Step 2 eliminations | `Papers/arxiv_2610_15770/ThetaConvergents.lean` | `tribonacciTheta`, `irrational_tribonacciTheta`, `tribonacciTheta_scaled75_bounds`, `exists_tribonacciTheta_convergent_61`, `exists_tribonacciTheta_convergent_62`, `exists_tribonacciTheta_convergent_63`, `exists_tribonacciTheta_convergent_65`, `tribonacciMu1`, `tribonacciMu2`, `exists_dujella_petho_tribonacci_witness`, `not_step1_linear_form_of_ge_37`, `not_step1_log_form_of_ge_37`, `not_step2_linear_form_of_ge_39`, `not_step2_log_form_of_ge_39` |
| §3.2 Lemma 3.5, Lemma 3.6, $n < 295$, §3.3 Exhaustive search, Theorem 1.1 | `Papers/arxiv_2610_15770/MainTheorem.lean` | `not_abs_tribonacciLambda1_lt_of_ge_37`, `ell_le_36_of_solution`, `not_abs_tribonacciGamma2_lt_of_ge_39`, `ell_add_m_le_38_of_solution`, `abs_sub_3_778583_mul_lt_two_of_solution`, `index_lt_295_of_solution`, `tribonacciFast_eq_tribonacci`, `not_isPalindromicRepdigitConcat_tribonacci_of_lt_295`, `not_isPalindromicRepdigitConcat_tribonacci`, `not_exists_tribonacci_isPalindromicRepdigitConcat`, `tribonacci_ne_palindromicRepdigitConcat` |

All six modules reside under `Papers/arxiv_2610_15770/` and are built by the `Papers_arxiv_2610_15770` library target.
