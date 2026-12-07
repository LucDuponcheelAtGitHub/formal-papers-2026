# On the Magic Positivity of the Ehrhart Polynomials of Dilated Base Polytopes of Minimal Matroids

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiaxuan Chen, Chance Crigler, Shengtao Ding, Dana Paquin, and Julian Schennach, *On the magic positivity of the Ehrhart polynomials of dilated base polytope of minimal matroid*, `arXiv:2610.32050v1` (`arXiv:2610.32050`).

## Formalization Notes

Source: Jiaxuan Chen, Chance Crigler, Shengtao Ding, Dana Paquin, Julian Schennach, *On the magic positivity of the Ehrhart polynomials of dilated base polytope of minimal matroid*, `arXiv:2610.32050v1` (`arXiv:2610.32050`, compiled `Magic_Positivity.tex`).

The notes below record two minor statement discrepancies in the compiled source text encountered while constructing the Lean 4 formalization in [`Papers/arxiv_2610_32050/`](.). Neither discrepancy affects the paper's three main theorems (Theorem 1, Theorem 2, and Theorem 3), and each amended lemma is accompanied by a machine-checked counterexample to the literal printed expression on canonical carriers.

### 1. Constant Sign in Lemma 3 (`Magic_Positivity.tex` lines 415–416, 469)

- **Compiled source statement** (`Magic_Positivity.tex:415–416`, `arXiv:2610.32050v1`):
  > When $n$ is an integer and $1 \le n \le k$ we have $\alpha_{k-1} = (-1)^{n+1}(k - n - 1)$.
- **Observation**: At the end of the proof (`Magic_Positivity.tex:469`), the derivation obtains $(-1)^{k-1}(-1)^{\Delta}\binom{\Delta+1}{\Delta} = (-1)^{2k-n-1}(k - n + 1)$ for $\Delta = k - n$, and the final equality prints $(-1)^{n+1}(k - n - 1)$ instead of $(-1)^{n+1}(k - n + 1)$. Notice that the proof of Theorem 1 (`Magic_Positivity.tex:500`) uses the value $\alpha_{k-1}(k, 1) = k = (-1)^2 (k - 1 + 1)$ given by $(-1)^{n+1}(k - n + 1)$.
- **Counterexample**: For $k = 3$ and $n = 2$ (satisfying $1 \le n \le k$), direct expansion of $S_{3,2}((2 - 3 - 1)x) = S_{3,2}(-2x)$ gives $\alpha_2 = -2 = (-1)^{2+1}(3 - 2 + 1)$, whereas $(-1)^{2+1}(3 - 2 - 1) = 0 \neq -2$ (and similarly at $k = 1, n = 1$, $\alpha_0 = 1 \neq -1$).
- **Formalization**: [`Papers.arxiv_2610_32050.alphaCoeff_top_nat_le`](Papers/arxiv_2610_32050/DilateSubcritical.lean) proves $\alpha_{k-1}(k, n) = (-1)^{n+1}(k - n + 1)$ for all integers $1 \le n \le k$, and [`Papers.arxiv_2610_32050.alphaCoeff_top_source_formula_counterexample`](Papers/arxiv_2610_32050/DilateSubcritical.lean) machine-checks the counterexamples on canonical carriers.

### 2. Endpoint $s = n - k$ in Lemma 7 (`Magic_Positivity.tex` lines 649–661)

- **Compiled source statement** (`Magic_Positivity.tex:649–653`, `arXiv:2610.32050v1`):
  > As $n$ approaches infinity, we eventually have $\gamma_s > 0$ for $0 \le s \le n - k$.
- **Observation**: By Lemma 5, $\gamma_s = [x^s] A(x)$ where $A(x) = \prod_{p=1}^{n-k} \bigl(1 + (\frac{n-k}{p} - 1)x\bigr)$. Whenever $1 \le k < n$, the $p = n - k$ factor of $A(x)$ equals $1 + (1 - 1)x = 1$, so $\deg A \le n - k - 1$ and $\gamma_{n-k} = 0$ for every $n > k$ (while in `Magic_Positivity.tex:657`, $\sum_{p=1}^{n-k}(1 + \frac{n}{p}x)$ is written for $\prod_{p=1}^{n-k}$). For all $0 \le s \le n - k - 1$, every remaining factor $1 \le p \le n - k - 1$ has $\frac{n-k}{p} - 1 > 0$, so $\gamma_s > 0$ holds for every $n > k$. Because $\gamma_{n-k} = 0 \ge 0$ and $\gamma_s > 0$ for $0 \le s \le n - k - 1$, all coefficients of $A(x) B(x)$ up to degree $n - 2$ are eventually strictly positive and the degree-$(n - 1)$ magic-basis coordinate of $D_{k,n}((n - k)x)$ is $0 \ge 0$, leaving Theorem 2 unaffected.
- **Counterexample**: For every rank $k \ge 1$ and every $n > k$ (e.g., $k = 1, n = 3$, where $1 \le k \le \lfloor n / 2 \rfloor$), at the upper endpoint $s = n - k$ one has $\gamma_{n-k} = 0$, so strict inequality $\gamma_s > 0$ never holds at $s = n - k$ regardless of how large $n$ is taken.
- **Formalization**: [`Papers.arxiv_2610_32050.gammaCoeff_pos_of_lt`](Papers/arxiv_2610_32050/DilateCriticalAsymptotic.lean) proves $0 < \gamma_s$ for all $k < n$ and $0 \le s \le n - k - 1$, [`Papers.arxiv_2610_32050.gammaCoeff_top_eq_zero`](Papers/arxiv_2610_32050/DilateCriticalAsymptotic.lean) proves $\gamma_{n-k} = 0$ for all $k < n$, [`Papers.arxiv_2610_32050.gammaCoeff_nonneg`](Papers/arxiv_2610_32050/DilateCriticalAsymptotic.lean) proves $0 \le \gamma_s$ for all $s$, and [`Papers.arxiv_2610_32050.gammaCoeff_source_formula_counterexample`](Papers/arxiv_2610_32050/DilateCriticalAsymptotic.lean) refutes strict positivity at $s = n - k$ for arbitrarily large $n$.

## Source & Attribution

- **Title**: *On the magic positivity of the Ehrhart polynomials of dilated base polytope of minimal matroid*
- **Author(s)**: Jiaxuan Chen, Chance Crigler, Shengtao Ding, Dana Paquin, Julian Schennach
- **Copyright**: Copyright © 2026 Jiaxuan Chen, Chance Crigler, Shengtao Ding, Dana Paquin, Julian Schennach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.32050 (`arXiv:2610.32050v1` / `arXiv:2610.32050`, submitted 2026-10-23); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

Open Problem / Question 5.5 of Konoike (2025) — asking whether $m\text{-index}(B(T_{k,n})) = n - k$ holds for all $1 \le k \le \lfloor n / 2 \rfloor$ — is recorded as the canonical `Prop` predicate `Matroid.MinimalMatroidMIndexConjecture` in [`PaperLib/Combinatorics/Matroid/MinimalMatroid.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Matroid/MinimalMatroid.lean) and is not assumed as an axiom or hypothesis in any theorem of the paper.

## Mathematical Overview

For $1 \le k < n$, the minimal connected matroid $T_{k,n}$ of rank $k$ on $n$ elements has $(n - 1)$-dimensional base polytope $B(T_{k,n}) \subset \mathbb{R}^n$ whose Ehrhart polynomial is Ferroni's formula

$$D_{k,n}(x) = \frac{1}{\binom{n-1}{k-1}} Q_{k,n}(x) S_{k,n}(x), \qquad Q_{k,n}(x) = \frac{1}{(n-k)!}\prod_{j=1}^{n-k}(x + j), \qquad S_{k,n}(x) = \sum_{i=0}^{k-1} \binom{n - k + i - 1}{i} \frac{1}{i!}\prod_{j=1}^{i}(x + j).$$

A degree-$d$ polynomial $f(x) \in \mathbb{R}[x]$ is **magic positive** (`Polynomial.IsMagicPositive`) when all its coordinates in the magic basis $\{x^i (x + 1)^{d - i}\}_{0 \le i \le d}$ (`Polynomial.magicBasis`) are nonnegative; magic positivity of a lattice polytope's Ehrhart polynomial implies Ehrhart positivity as well as nonnegativity, real-rootedness, log-concavity, and unimodality of its $h^*$-polynomial. For a lattice polytope $P$, its **$m$-index** (`LatticePolytope.mIndex`, specialized to matroids as `Matroid.mIndex`) is the least dilation factor $m \ge 1$ for which the $m$-th dilate $mP$ has a magic-positive Ehrhart polynomial.

The paper establishes three main results toward Konoike's question $m\text{-index}(B(T_{k,n})) \stackrel{?}{=} n - k$ for $1 \le k \le \lfloor n / 2 \rfloor$:

1. **Subcritical $(n - k - 1)$-th dilate & lower bound (Section 2, Theorem 1)**: Whenever $1 \le k < \lfloor n / 2 \rfloor$ (and more generally whenever $2k + 1 \le n$), expanding $D_{k,n}((n - k - 1)x)$ in the degree-$(n - 1)$ magic basis shows that the $x^{n-2}(x + 1)$ coordinate equals a positive scalar multiple of the product of the negative $x^{n-k-1}(x + 1)$ coordinate of $Q_{k,n}((n - k - 1)x)$ and the leading coordinate $\alpha_{k-1}(k, n)$ of $S_{k,n}((n - k - 1)x)$. Using signed Stirling expansions, Chu–Vandermonde evaluation at integers $1 \le n \le k$, reflection symmetry about $n = k + 1$, and the Intermediate Value Theorem to account for all $2(k - 1)$ real roots of $\alpha_{k-1}(k, n)$ in $(1, 2k + 1)$, one obtains $\alpha_{k-1}(k, n) > 0$ for $n \ge 2k + 1$. Consequently $D_{k,n}((n - k - 1)x)$ is not magic positive and $m\text{-index}(B(T_{k,n})) \ge n - k$.
2. **Critical $(n - k)$-th dilate & asymptotic resolution (Section 3, Theorem 2)**: Expanding $Q_{k,n}((n - k)x)$ and $S_{k,n}((n - k)x)$ in the magic basis identifies the magic-basis coordinates of $D_{k,n}((n - k)x)$ up to a positive binomial factor with the coefficients of the product $A(x) B(x)$. Every coefficient $\gamma_s = [x^s]A(x)$ is strictly positive for $0 \le s \le n - k - 1$ (with $\gamma_{n-k} = 0$), while $\alpha_r = [x^r]B(x)$ satisfies $\lim_{n \to \infty} n^{-(k - 1 + r)} \alpha_r = ((k-1)!)^{-2} \genfrac{[}{]}{0pt}{}{k}{r+1} > 0$ for $0 \le r \le k - 1$. Hence for each fixed $k \ge 1$, $D_{k,n}((n - k)x)$ is eventually magic positive as $n \to \infty$, yielding $m\text{-index}(B(T_{k,n})) = n - k$ for all sufficiently large $n$.
3. **Middle-rank threshold sharpness for $3 \le n \le 20$ & $n = 3$ examples (Section 4, Theorem 3, Example 1)**: Exact symbolic expansion in the magic basis over $3 \le n \le 20$ proves that $D_{k,n}((n - k)x)$ is magic positive at $k = \lfloor n / 2 \rfloor$ and fails magic positivity immediately above the threshold at $k = \lfloor n / 2 \rfloor + 1$. Explicit expansions at $(k, n) = (2, 3)$ and $(1, 3)$ show $m\text{-index}(B(T_{2,3})) = 2 \neq 3 - 2$, demonstrating that the condition $k \le \lfloor n / 2 \rfloor$ in Konoike's question cannot be relaxed.

## Module & Declaration Map

### Shared `PaperLib` Foundations

- [`PaperLib/Combinatorics/LatticePolytope/MagicPositivity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/LatticePolytope/MagicPositivity.lean): Magic basis `Polynomial.magicBasis`, coordinate extraction `Polynomial.magicCoeff`, `Polynomial.IsMagicPositiveAt`, `Polynomial.IsMagicPositive`, product closure, dilation monotonicity for scalars $c \ge 1$ (`Polynomial.IsMagicPositive.comp_C_mul_X`), eventual dilation magic positivity, `LatticePolytope.IsMagicPositive`, `LatticePolytope.mIndex`, `Matroid.IsDilateMagicPositive`, and `Matroid.mIndex`.
- [`PaperLib/Combinatorics/Matroid/MinimalMatroid.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Matroid/MinimalMatroid.lean): Minimal connected matroid `Matroid.minimalMatroid`, explicit basis characterization, rank and connectivity, base polytope dimension $n - 1$, lattice-point enumeration, Ferroni's Ehrhart polynomial `Matroid.ferroniMinimalPoly` (`Matroid.isEhrhartPoly_ferroniMinimalPoly`, `Matroid.isEhrhartPositive_minimalMatroid`), and `Matroid.MinimalMatroidMIndexConjecture`.

### Paper Formalization (`namespace Papers.arxiv_2610_32050`)

| Source item (`Magic_Positivity.tex`) | Module | Primary Lean declarations |
|:--- |:--- |:--- |
| Intro $D_{k,n}$, $Q_{k,n}$ (Eq. 1), $S_{k,n}$ (Eq. 2), magic-basis coordinates | [`Defs.lean`](Papers/arxiv_2610_32050/Defs.lean) | `Qpoly`, `Spoly`, `SpolyReal`, `Dpoly`, `Dpoly_eq_mul`, `Dpoly_isEhrhartPoly`, `natDegree_Dpoly`, `minimalMatroid_isDilateMagicPositive_iff_Dpoly`, `Dpoly_comp_magicCoeff_eq_antidiagonal`, `alphaCoeff`, `alphaFormula`, `alphaFormulaFull`, `Apoly`, `gammaCoeff`, `Bpoly` |
| Section 2, Lemma 1 ($Q_{k,n}((n-k-1)x)$ top two magic coordinates) | [`DilateSubcritical.lean`](Papers/arxiv_2610_32050/DilateSubcritical.lean) | `Qpoly_subcritical_magicCoeff_top`, `Qpoly_subcritical_magicCoeff_sub_one_neg`, `Qpoly_subcritical_boundary_one_two` |
| Section 2, Lemma 2 (Eq. 3) | [`DilateSubcritical.lean`](Papers/arxiv_2610_32050/DilateSubcritical.lean) | `alphaCoeff_eq_alphaFormulaFull`, `alphaCoeff_eq_alphaFormula`, `SpolyReal_comp_eq_sum_alphaCoeff`, `Spoly_comp_eq_sum_alphaCoeff`, `Spoly_comp_natCast_eq_sum_alphaCoeff` |
| Section 2, Lemma 3 (repaired + counterexample) | [`DilateSubcritical.lean`](Papers/arxiv_2610_32050/DilateSubcritical.lean) | `alphaCoeff_top_eq`, `alphaCoeff_top_nat_le`, `alphaCoeff_top_source_formula_counterexample` |
| Section 2, Lemma 4 | [`DilateSubcritical.lean`](Papers/arxiv_2610_32050/DilateSubcritical.lean) | `alphaCoeff_top_centered_eq`, `alphaCoeff_top_symm`, `alphaCoeff_top_symm_sub` |
| Section 2, Theorem 1 | [`DilateSubcritical.lean`](Papers/arxiv_2610_32050/DilateSubcritical.lean) | `alphaCoeff_top_pos_of_two_mul_add_one_le_real`, `alphaCoeff_top_pos_of_subcritical`, `Dpoly_subcritical_magicCoeff_neg`, `Dpoly_subcritical_not_isMagicPositive`, `minimalMatroid_subcritical_not_isDilateMagicPositive`, `minimalMatroid_le_mIndex_of_two_mul_add_one_le`, `minimalMatroid_subcritical_le_mIndex` |
| Section 3, Lemma 5 | [`DilateCriticalAsymptotic.lean`](Papers/arxiv_2610_32050/DilateCriticalAsymptotic.lean) | `Apoly_eq_prod_Icc_sub_one`, `Apoly_natDegree_le`, `Qpoly_critical_eq_sum_gamma`, `Qpoly_critical_magicCoeff` |
| Section 3, Lemma 6 & convolution criterion | [`DilateCriticalAsymptotic.lean`](Papers/arxiv_2610_32050/DilateCriticalAsymptotic.lean) | `Bpoly_natDegree_le`, `Spoly_critical_eq_sum_Bpoly`, `Spoly_critical_magicCoeff`, `alphaCoeff_critical_eq_Bpoly_coeff`, `alphaFormulaFull_critical_eq_Bpoly_coeff`, `Dpoly_critical_magicCoeff_eq_mul_coeff`, `Dpoly_critical_isMagicPositive_iff`, `minimalMatroid_critical_isDilateMagicPositive_iff` |
| Section 3, Lemma 7 (repaired + counterexample) | [`DilateCriticalAsymptotic.lean`](Papers/arxiv_2610_32050/DilateCriticalAsymptotic.lean) | `gammaCoeff_pos_of_lt`, `gammaCoeff_top_eq_zero`, `gammaCoeff_nonneg`, `gammaCoeff_eventually_pos`, `gammaCoeff_eventually_atTop_pos`, `gammaCoeff_source_formula_counterexample` |
| Section 3, Lemma 8 | [`DilateCriticalAsymptotic.lean`](Papers/arxiv_2610_32050/DilateCriticalAsymptotic.lean) | `Bpoly_coeff_div_pow_tendsto`, `alphaCoeff_critical_div_pow_tendsto`, `Bpoly_coeff_eventually_pos`, `Bpoly_coeff_eventually_atTop_pos`, `alphaCoeff_critical_eventually_pos`, `alphaCoeff_critical_eventually_atTop_pos` |
| Section 3, Theorem 2 | [`DilateCriticalAsymptotic.lean`](Papers/arxiv_2610_32050/DilateCriticalAsymptotic.lean) | `Dpoly_critical_eventually_isMagicPositive`, `Dpoly_critical_eventually_atTop_isMagicPositive`, `minimalMatroid_critical_eventually_isDilateMagicPositive`, `minimalMatroid_critical_eventually_atTop_isDilateMagicPositive`, `minimalMatroid_eventually_mIndex_le`, `minimalMatroid_eventually_mIndex_eq`, `minimalMatroid_eventually_atTop_mIndex_eq` |
| Section 4, Theorem 3 ($3 \le n \le 20$) | [`SmallCases.lean`](Papers/arxiv_2610_32050/SmallCases.lean) | `Dpoly_sharp_half_isMagicPositive`, `Dpoly_sharp_half_succ_not_isMagicPositive`, `Dpoly_sharp_three_to_twenty`, `minimalMatroid_sharp_three_to_twenty`, `minimalMatroid_mIndex_sharp_three_to_twenty` |
| Section 4, Example 1 ($(k, n) = (2, 3), (1, 3)$ & sharpness) | [`SmallCases.lean`](Papers/arxiv_2610_32050/SmallCases.lean) | `Dpoly_two_three_dilate_one_eq`, `Dpoly_two_three_dilate_one`, `Dpoly_one_three_dilate_two_eq`, `Dpoly_one_three_dilate_two`, `not_forall_minimalMatroid_isDilateMagicPositive_sub`, `not_forall_minimalMatroid_mIndex_eq_sub` |
| Umbrella module & concrete regime witnesses | [`Umbrella.lean`](Papers/arxiv_2610_32050/Umbrella.lean) | `minimalMatroid_two_five_mIndex_eq`, `minimalMatroid_six_regime_witnesses` |
