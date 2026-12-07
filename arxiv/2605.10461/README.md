# A Note on Banaszczyk's Inequality (`arXiv:2605.10461v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *"A Note on Banaszczyk's Inequality"* by
Hongyuan Qu, Chengliang Tian, and Guangwu Xu (`arXiv:2605.10461v1`).

## Formalization Notes

- **Title**: *A Note on Banaszczyk's Inequality*
- **Authors**: Hongyuan Qu, Chengliang Tian, and Guangwu Xu
- **Formalized Version**: `arXiv:2605.10461v1`

### 1. Corollary 1 (`\label{corollary_more_tight_bound}`, Section 3, line 178): Typographical Denominator $\rho_s(\bm{x})$ vs. $\rho_s(L)$

- **Source Location**: `Distinguishing_inequality.tex`, Section 3,
  Corollary 1 (`\label{corollary_more_tight_bound}`), lines 174–181 (`arXiv:2605.10461v1`).
- **Printed Statement**: For an $n$-dimensional lattice $L \subset \mathbb{R}^n$, $\bm{x} \in \mathbb{R}^n$,
  $\tau = s\sqrt{\frac{n}{2\pi}}$, and $r_{\bm{x}} = \mathrm{dist}(\bm{x}, L) \ge \tau$, the display
  on line 178 prints
  $$\rho_s(r_{\bm{x}}) \le \frac{\rho_s(L + \bm{x})}{\rho_s(\bm{x})}
    \le \left(\frac{r_{\bm{x}}}{\tau}\right)^n e^{\frac{n}{2}}\rho_s(r_{\bm{x}}).$$
- **Note**: In the middle quotient of line 178, the denominator is printed as $\rho_s(\bm{x})$
  rather than $\rho_s(L)$. In the proof immediately following (lines 189–190 and 194) as well as in
  Corollaries 2 and 3 (`\label{corollary_optimized_tight_bound}` on line 230 and
  `\label{corollary_optimized_tight_bound_specific}` on line 245) and Remark 1 (line 259), the
  denominator is written as $\rho_s(L)$. Because $\rho_s(L + \bm{x})$ depends only on the coset
  $L + \bm{x}$ while $\rho_s(\bm{x}) = e^{-\pi\|\bm{x}\|^2 / s^2}$ decays arbitrarily fast as the
  coset representative $\bm{x} \in L + \bm{x}_0$ is translated by large lattice vectors, the upper
  bound does not hold with denominator $\rho_s(\bm{x})$.
- **Formal Counterexample**:
  `Papers.arxiv_2605_10461.exists_counterexample_distinguishing_inequality_literal_denom` in
  `Papers/arxiv-2605.10461/BanaszczykInequality.lean` constructs the $1$-dimensional standard
  integer lattice $L = \mathbb{Z} \subset \mathbb{R}^1$ with $s = 1$ and $\bm{x} = (3/2) \in \mathbb{R}^1$,
  satisfying $s > 0$ and $r_{\bm{x}} = \mathrm{dist}(\bm{x}, \mathbb{Z}) = 1/2 \ge \tau = 1/\sqrt{2\pi}$,
  and proves that
  $$\left(\frac{r_{\bm{x}}}{\tau}\right)^1 e^{\frac{1}{2}}\rho_1(r_{\bm{x}}) \le 1
    < e^{2\pi} = \frac{\rho_1(1/2)}{\rho_1(3/2)} \le \frac{\rho_1(\mathbb{Z} + \bm{x})}{\rho_1(\bm{x})}.$$
- **Formalized statement**:
  `Papers.arxiv_2605_10461.distinguishing_inequality` (along with
  `distinguishing_inequality_lower`, `distinguishing_inequality_upper`, and
  `strictAntiOn_distinguishingUpperBound`) in `Papers/arxiv-2605.10461/BanaszczykInequality.lean`
  proves the intended two-sided inequality with denominator $\rho_s(L)$ matching lines 189–197 of
  the paper's proof:
  $$\rho_s(r_{\bm{x}}) \le \frac{\rho_s(L + \bm{x})}{\rho_s(L)}
    \le \left(\frac{r_{\bm{x}}}{\tau}\right)^n e^{\frac{n}{2}}\rho_s(r_{\bm{x}}).$$

## Source & Attribution

- **Title**: *A Note on Banaszczyk's Inequality*
- **Author(s)**: Hongyuan Qu, Chengliang Tian, Guangwu Xu
- **Copyright**: Copyright © 2026 Hongyuan Qu, Chengliang Tian, Guangwu Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10461 (`arXiv:2605.10461v1`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorem, corollaries, and remarks in `arXiv:2605.10461v1` are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers:

- Ambient Euclidean space $\mathbb{R}^n$: `EuclideanSpace ℝ (Fin n)`
- Full-rank discrete lattice $L \subset \mathbb{R}^n$: `L : Submodule ℤ (EuclideanSpace ℝ (Fin n))`
  with `[DiscreteTopology L] [IsZLattice ℝ L]`
- Dual lattice $L^*$: `ZLattice.dual L`
- Lattice determinant $\det(L)$: `ZLattice.covolume L`
- Euclidean successive minima $\lambda_i(L)$: `ZLattice.successiveMin L (ConvexBody.euclideanUnitBall n)`
  and `ZLattice.minNorm L`
- Distance to a lattice $\mathrm{dist}(\bm{x}, L)$: `Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n)))`
- Schwartz Gaussian and Poisson summation: `SchwartzMap.gaussian`, `SchwartzMap.tsum_eq_tsum_dual_fourier`

In Corollary 1 (`\label{corollary_more_tight_bound}`, Section 3, line 178), the displayed middle
quotient prints $\rho_s(L + \bm{x}) / \rho_s(\bm{x})$ whereas the proof on lines 189–197 and
Corollaries 2–3 on lines 230 and 245 divide by $\rho_s(L)$. Both the intended inequality with
denominator $\rho_s(L)$ (`distinguishing_inequality`) and a counterexample to the literal
denominator $\rho_s(\bm{x})$ (`exists_counterexample_distinguishing_inequality_literal_denom`) are
formalized in `Papers/arxiv-2605.10461/BanaszczykInequality.lean` and documented in `## Formalization Notes`.

## Module Structure

| Module | Paper Coverage |
|:--- |:--- |
| `Papers/arxiv-2605.10461/Preliminaries.lean` | Section 2: lattice discreteness equivalence, general rank-$r$ and full-rank $\mathbb{Z}$-basis characterizations, successive minima $\lambda_i(L)$, dual lattice $L^*$ and biduality $(L^*)^* = L$ (arbitrary rank and full rank), lattice distance $\mathrm{dist}(\bm{x}, L) = \min_{\bm{v} \in L} \|\bm{x} - \bm{v}\|$, Gaussian function $\rho_s$, discrete Gaussian sum $\rho_s(S)$, Fourier transform $\hat{\rho}_s = s^n \rho_{1/s}$, and Lemma 1 (Poisson summation formula for $\rho_s(L)$ and $\rho_s(L + \bm{t})$). |
| `Papers/arxiv-2605.10461/TransferenceTheorem.lean` | Section 1: Theorem 1 (Banaszczyk's transference theorem $\lambda_i(L)\lambda_{n-i+1}(L^*) \le n$ for $i = 1, \dots, n$) proved via second directional derivatives of the Schwartz Gaussian, second-moment Poisson summation duality, and orthogonal unit-vector selection, together with Mahler's lower bound $1 \le \lambda_i(L)\lambda_{n-i+1}(L^*)$ and $n = 1$ sharpness on $\mathbb{Z}$. |
| `Papers/arxiv-2605.10461/BanaszczykInequality.lean` | Section 3 (Part 1): Banaszczyk threshold radius $\tau = s\sqrt{n/(2\pi)}$, decay factor $c\sqrt{e}\,e^{-c^2/2}$ and its strict antitonicity on $[1, \infty)$, Lemma 2 (refined Banaszczyk inequality for cosets $L + \bm{t}$), and Corollary 1 (two-sided distinguishing inequality, strict antitonicity of the right-hand side in $r_{\bm{x}}$, and counterexample for the literal denominator $\rho_s(\bm{x})$). |
| `Papers/arxiv-2605.10461/ImprovedInequality.lean` | Section 3 (Part 2): Lemma 3 (improved Banaszczyk inequality under $\lambda_1(L) \ge k c s \sqrt{n/(2\pi)}$), Corollary 2 (general improved distinguishing inequality), Corollary 3 (specific bound $2(e^{1-c^2})^{n/2}$ for $k \ge 1.04$ and $n \ge 500$ via $\epsilon < 1/2$), Remark 1 (unified form with factor $\rho_s(r_{\bm{x}})$), exponential improvement ratio $c^n / 2$, and intended-domain $n \ge 500$ joint non-vacuity witness on $\mathbb{Z}^n$. |
| `Papers/arxiv-2605.10461.lean` | Top-level umbrella module re-exporting all submodules under `namespace Papers.arxiv_2605_10461`. |
