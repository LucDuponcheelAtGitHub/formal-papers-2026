# Formalization of *Extremal densities for forbidden configurations in $S$-smooth numbers*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Nikola Veselinov
- **Title**: *Extremal densities for forbidden configurations in $S$-smooth numbers*
- **Source**: `arXiv:2604.15515v1` (https://arxiv.org/abs/2604.15515)
- **Namespace**: `Papers.arxiv_2604_15515`
- **Axiom profile**: All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This directory formalizes all mathematical definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2604.15515v1` (`main.tex`).

One source discrepancy was identified and resolved (see [Formalization Notes](#formalization-notes)):
- **Proposition 4.3 (`prop:tail-asymptotic`, `main.tex:710-744`)** claims an error term $O_S((\log X)^{r-2}/X)$ for the reciprocal tail $T_S(X)$. This stronger error bound fails for $r = 2$: we formally disprove it for every pair of distinct primes $S = \{p, q\}$ (`Papers.arxiv_2604_15515.not_isBigO_reciprocalTail_pair`) and explicitly for $S = \{2, 3\}$ (`Papers.arxiv_2604_15515.not_isBigO_reciprocalTail_two_three`, with non-vacuity witness `Papers.arxiv_2604_15515.two_three_satisfies_tail_hypotheses`), and we prove the sharp repaired asymptotic
  $$T_S(X) = \frac{(\log X)^{r-1}}{(r-1)!\,X \prod_{p \in S}\log p} + o_S\!\left(\frac{(\log X)^{r-1}}{X}\right)$$
  for all finite prime sets $S$ with $|S| \ge 2$ (`Papers.arxiv_2604_15515.reciprocalTail_isLittleO`). The sole downstream application in Corollary 1.2 (`cor:intro-full-density`) requires only $T_S(X) = O_S((\log X)^{r-1}/X)$ (`Papers.arxiv_2604_15515.reciprocalTail_isBigO`), so every downstream result in the paper holds as stated and is proved in full.

## Module Map

| Module | Paper Sections & Main Results |
| :--- | :--- |
| `Papers/arxiv_2604_15515.lean` | Umbrella module re-exporting all submodules below. |
| `Papers/arxiv_2604_15515/SimplexCounting.lean` | **Sections 1–2**: $\Psi_S(X)$ (`smoothCount`), $d^{(S)}_k$ (`smoothSeq`), $\Sigma_S(u)$ (`weightedSimplex`), $\kappa_S$ (`simplexConst`), forbidden configurations (`IsConfigFree`), unit corners (`IsCornerFree`), extremal functions $F_S(X), f_S(k), g_S(u)$ (`extremalSmoothReal`, `extremalSmoothSeq`, `extremalSimplex`), exponent bijection (`weightedSimplexEquivFactoredNumbersIcc`), and **Lemma 2.1** (`weightedSimplex_card_isBigO`, `weightedSimplex_card_isTheta`, `smoothCount_isBigO`). |
| `Papers/arxiv_2604_15515/SmoothExtremal.lean` | **Sections 1 & 3**: modular coloring $\chi$ (`simplexColor`), **Lemma 3.1** (`unitCorner_color_bijective`), **Proposition 3.2** (`extremalSimplex_ge_ratio_mul_card`, `colorClass_card_isBigO`, `extremalSimplex_lower_isBigO`), backward shift identity **Proposition 3.3** (`exact_shift_identity`, `exact_shift_identity_real`), **Corollary 3.4** (`extremalSimplex_le_face_bound`, `extremalSimplex_upper_isBigO`), and **Theorem 1.1** (`extremalSimplex_isBigO`, `extremalSmoothReal_isBigO`, `extremalSmoothReal_explicit_isBigO`, `extremalSmoothSeq_isBigO`). |
| `Papers/arxiv_2604_15515/ReciprocalTail.lean` | **Section 4**: Euler product $\sum_{d \in M(S)} 1/d = \prod_{p \in S}(1-1/p)^{-1}$ (`tsum_inv_factoredNumbers`, `tsum_inv_smoothSeq`), reciprocal tail $T_S(X)$ (`reciprocalTail`), **Proposition 4.2** (`reciprocalTail_recursion`, `reciprocalTail_singleton`), and the upper bound $T_S(X) = O_S((\log X)^{r-1}/X)$ (`reciprocalTail_isBigO`). |
| `Papers/arxiv_2604_15515/TailAsymptotic.lean` | **Section 4 (`prop:tail-asymptotic`)**: sharp repaired asymptotic **Proposition 4.3** (`reciprocalTail_isLittleO`) together with counterexamples disproving the preprint's literal $O_S((\log X)^{r-2}/X)$ error claim (`not_isBigO_reciprocalTail_pair`, `not_isBigO_reciprocalTail_two_three`, `two_three_satisfies_tail_hypotheses`). |
| `Papers/arxiv_2604_15515/FullInterval.lean` | **Sections 1 & 4**: $G_S(N)$ (`extremalFullInterval`), $P_S$ (`primeProd`), $c_S$ (`coprimeDensity`), $\Delta f_S(k)$ (`extremalSmoothDiff`), $\alpha_S$ (`densityConst`), **Proposition 4.1** (`extremalFullInterval_eq_sum_coprime`), **Corollary 1.2** (`extremalFullInterval_isBigO`, `exists_densityConst_extremalFullInterval_isBigO`), and **Corollary 1.3** (`densityLowerBound`, `densityUpperBound`, `densityBounds_nested`, `densityUpperBound_sub_lowerBound`, `densityUpperBound_sub_lowerBound_eq_reciprocalTail`). |
| `Papers/arxiv_2604_15515/NonPeriodicRational.lean` | **Sections 1 & 5**: irrationality of $\log_p q$ (`irrational_logb_prime`) and **Proposition 1.4** (`exists_nonperiodic_binary_rational_reciprocal_sum`). |
| `Papers/arxiv_2604_15515/ClassicalCase.lean` | **Section 6 ($S = \{2, 3\}$)**: classical specializations ($\alpha, d_k, f(k), L_N, U_N$), **Corollary 6.1** (`explicit_tail_two_three`, `reciprocalTail_two_three_eq`, `classicalUpperBound_sub_lowerBound`), **Proposition 6.2** (`no_nested_optimal_family`, `unique_optimal_classical_five`), and **Proposition 6.3** (`local_update_pow_two`, `local_update_unique_new_triple`, `local_update_mul_three_iff`). |

## Source & Attribution

- **Title**: *Extremal densities for forbidden configurations in $S$-smooth numbers*
- **Author(s)**: Nikola Veselinov
- **Copyright**: Copyright © 2026 Nikola Veselinov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15515 (`arXiv:2604.15515v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records mathematical discrepancies identified in `main.tex` (`arXiv:2604.15515v1`, Nikola Veselinov, *"Extremal densities for forbidden configurations in $S$-smooth numbers"*) during formalization in Lean 4.

### 1. Error term in Proposition 4.3 (`prop:tail-asymptotic`, `main.tex:710-744`)

### Claimed statement in `arXiv:2604.15515v1`
Proposition 4.3 (`main.tex:710-715`) asserts that for any finite set of distinct primes $S = \{p_1, \dots, p_r\}$ ($r \ge 2$), as $X \to \infty$,
$$T_S(X) = \frac{(\log X)^{r-1}}{(r-1)!\,X \prod_{p \in S}\log p} + O_S\!\left(\frac{(\log X)^{r-2}}{X}\right).$$

### Discrepancy
1. **Gap in the partial-summation proof (`main.tex:728-734`)**: Substituting $\Psi_S(t) = \kappa_S (\log t)^r + O_S((\log t)^{r-1})$ into
   $$T_S(X) = -\frac{\Psi_S(X)}{X} + \int_X^\infty \frac{\Psi_S(t)}{t^2}\,dt$$
   produces an error term of size $O_S((\log X)^{r-1}/X)$ — the same order as the leading term — rather than $O_S((\log X)^{r-2}/X)$.
2. **Falsity of the literal $O_S((\log X)^{r-2}/X)$ error bound for $|S| = 2$**: For any two distinct primes $S = \{p, q\}$ (in particular the classical case $S = \{2, 3\}$), the claimed error term is $O(1/X)$, i.e., $X \cdot T_{\{p,q\}}(X) - \frac{\log X}{\log p \log q} = O(1)$. Evaluating Proposition 4.2 (`prop:tail-recursion`) at $X = p^A$ yields
   $$p^A T_{\{p,q\}}(p^A) - \frac{\log(p^A)}{\log p \log q} = \sum_{k=0}^{A-1} \left(\frac{q^{\{k\gamma\}}}{q-1} - \frac{1}{\log q}\right) + O(1), \qquad \gamma = \frac{\log p}{\log q} \notin \mathbb{Q}.$$
   If these Birkhoff sums were uniformly bounded, then by Kronecker density of $\{m\gamma \bmod 1\}$, Parseval's inequality on $[0,1]$, and Cesàro averaging over $A$, the series $\sum_{n \ge 1} \left(((\log q)^2 + 4\pi^2 n^2)|e^{2\pi i n \gamma} - 1|^2\right)^{-1}$ would converge, contradicting Dirichlet's approximation theorem (which produces infinitely many $n \ge 1$ with $|e^{2\pi i n \gamma} - 1| < 2\pi / n$, so the terms do not tend to $0$).

### Formalized counterexample and sharp repair
All theorems below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2604_15515/TailAsymptotic.lean`:
- **Counterexamples**: `Papers.arxiv_2604_15515.not_isBigO_reciprocalTail_pair` (for any two distinct primes $p, q$) and `Papers.arxiv_2604_15515.not_isBigO_reciprocalTail_two_three` (explicitly for $S = \{2, 3\}$), together with the standing-hypothesis non-vacuity witness `Papers.arxiv_2604_15515.two_three_satisfies_tail_hypotheses`.
- **Sharp repair**: `Papers.arxiv_2604_15515.reciprocalTail_isLittleO` proves that for every finite set of distinct primes $S$ with $|S| \ge 2$,
  $$T_S(X) = \frac{(\log X)^{|S|-1}}{(|S|-1)!\,X \prod_{p \in S}\log p} + o_S\!\left(\frac{(\log X)^{|S|-1}}{X}\right) \qquad (X \to \infty),$$
  by uniform Weyl equidistribution on $\mathbb{R}/\mathbb{Z}$ for $|S| = 2$ and induction via Proposition 4.2 (`prop:tail-recursion`) for $|S| \ge 3$.

### Downstream impact
The sole downstream citation of Proposition 4.3 in `arXiv:2604.15515v1` is in the derivation of Corollary 1.2 (`cor:intro-full-density`, `main.tex:620-623`), which requires only the weaker upper bound $T_S(X) = O_S((\log X)^{r-1}/X)$. This bound holds for every nonempty finite set of primes (`Papers.arxiv_2604_15515.reciprocalTail_isBigO` in `Papers/arxiv_2604_15515/ReciprocalTail.lean`), so Corollary 1.2 and all remaining results in the paper hold unconditionally as stated.
