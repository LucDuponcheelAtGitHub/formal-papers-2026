# On Sharp Estimates of Derivatives of Even Order in Sobolev Spaces (`arXiv:2606.22646`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of T. A. Garmanova and I. A. Sheipak, *On Sharp Estimates of Derivatives
of Even Order in Sobolev Spaces* (`arXiv:2606.22646v1`, source file
`glob_max_1-ENG.tex`).

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from:

- **Title**: *On Sharp Estimates of Derivatives of Even Order* (LaTeX title: *On Sharp Estimates
  of Derivatives of Even Order in Sobolev Spaces*)
- **Authors**: T. A. Garmanova, I. A. Sheipak
- **Identifier**: `arXiv:2606.22646` (<https://arxiv.org/abs/2606.22646>)
- **Original copyright**: Copyright (c) 2026 T. A. Garmanova and I. A. Sheipak
- **Source license**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/>, provided without warranties (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications**: Mathematical statements and proofs translated and formalized in Lean 4;
  see [Formalization Notes](#formalization-notes) for one intermediate derivative coefficient corrected during
  formalization. No endorsement by the original authors is implied.

## Scope & Verification

All definitions, lemmas, theorems, corollaries, and remarks across Sections 1–7 of the paper are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and no additional axioms or external megatheorems. All paper declarations reside in
`namespace Papers.arxiv_2606_22646` and are built on canonical zero-boundary Sobolev spaces
`TauCeti.Wkp0` and Jacobi/Legendre polynomial carriers.

One intermediate arithmetic discrepancy in the proof of Theorem 4.1 (lines 817 and 821 of
`glob_max_1-ENG.tex`) is documented with compiling counterexamples and its repaired exact formula
in [Formalization Notes](#formalization-notes); Theorem 4.1 itself holds unchanged.

## Main Results Formalized

1. **Shifted Legendre antiderivatives (Section 2)** —
   [`LegendreAntiderivatives.lean`](Papers/arxiv_2606_22646/LegendreAntiderivatives.lean):
   - Rodrigues definition `P_n^{(-m)}(x) = (n!)⁻¹ ((x² - x)^n)^{(n - m)}`, reflection parity,
     boundary vanishing of order `m` at `0` and `1`, exact degrees.
   - Mixed shift recurrence (Lemma 2.1: `legendreUnitDeriv_succ_add_two`,
     `legendreUnitDeriv_succ_k`), second-order ODE (Lemma 2.2: `legendreUnitDeriv_ode`), and
     three-term difference identity (Lemma 2.3: `legendreUnitDeriv_antideriv_rec`,
     `legendreUnitDeriv_sub_k`).
2. **Jacobi–Rodrigues bridge, root interlacing, and central values (Sections 3–5)** —
   [`LegendreRootsAndCentral.lean`](Papers/arxiv_2606_22646/LegendreRootsAndCentral.lean):
   - Identification of `P_n^{(r - n)}` with shifted symmetric Jacobi polynomials, `L²[0, 1]`
     orthogonality and norm `∫₀¹ P_n(x)² dx = 1 / (2n + 1)`, exact root parameterization and
     sign alternation on `(0, 1)`, and central double-factorial evaluation on `[-1, 1]`
     (`\eqref{eq:P}`).
3. **Explicit extremal splines and Sobolev reproducing property (Sections 1 & 7)** —
   [`ExtremalSplines.lean`](Papers/arxiv_2606_22646/ExtremalSplines.lean):
   - Explicit piecewise-polynomial splines `g_{n,k}(x, a)` (`\eqref{eq:g}`), lift
     `extremalSobolev` into `W^{n,2}_0(0, 1)`, and the reproducing identity
     `∫₀¹ u^{(n)}(t) g_{n,k}^{(n)}(t, a) dt = u^{(k)}(a)`.
4. **Exact embedding constants, affine scaling, and spectral problem (Sections 1 & 6)** —
   [`EmbeddingConstants.lean`](Papers/arxiv_2606_22646/EmbeddingConstants.lean):
   - Pointwise constants `A_{n,k,[a,b]}(x)` (`\eqref{eq:ekstr}`), global constants
     `Λ_{n,k,[a,b]}` (`\eqref{eq:const_emb}`), sharp Sobolev inequalities, affine rescaling
     `A²_{n,k,[-1,1]}(2x - 1) = 2^{2n - 2k - 1} A²_{n,k,[0,1]}(x)`, reflection symmetry
     `A²_{n,k,[0,1]}(1 - x) = A²_{n,k,[0,1]}(x)`, and weak eigenpairs of `\eqref{eq:krzad}`.
5. **Fundamental recurrence `\eqref{eq:PA}` and explicit `k = 0, 1` formulas (Sections 3 & 5)** —
   [`LegendreRecurrence.lean`](Papers/arxiv_2606_22646/LegendreRecurrence.lean):
   - Direct evaluation `A²_{n,0,[0,1]}(x) = (x - x²)^{2n - 1} / (((n - 1)!)² (2n - 1))`,
     orthogonal-complement proof of
     `A²_{n+1,k+1,[0,1]}(x) = A²_{n,k,[0,1]}(x) - (2n + 1)(P_n^{(k - n)}(x))²`, its `[-1, 1]`
     counterpart, and the explicit `k = 1` formula.
6. **Derivative identity and characterization of local extrema (Section 3)** —
   [`LocalExtrema.lean`](Papers/arxiv_2606_22646/LocalExtrema.lean):
   - Polynomial representation of `A²_{n,k,[0,1]}` on `[0, 1]`, Lemma 3.1 (`\label{lem:APP}`:
     `(A²_{n,k})' = -P_{n-1}^{(k - n + 1)} P_n^{(k - n + 1)}`), Remark 3.1, and
     Lemma 3.2 (`\label{lem:zeroes}`: exact characterization of all interior local maxima and
     minima and midpoint parity).
7. **Monotonicity of extrema and global maximum location (Section 4)** —
   [`GlobalMax.lean`](Papers/arxiv_2606_22646/GlobalMax.lean):
   - Upper envelope `B_{n,k}` with exact derivative
     `B'_{n,k}(x) = (1 - 2x)((2n - k)/(k + 1))(P_n^{(k - n + 1)}(x))²`, strict monotonicity on
     `[0, 1/2]` and `[1/2, 1]` (Theorem 4.1), unified nearest-to-midpoint
     global maximum characterization for all `k < n`, unique midpoint maximizer for even `k`,
     symmetric pair nearest `1/2` for odd `k`, and Remark 4.1 (simultaneous max/min shift and
     lower envelope `C_{n,k}` for local minima).
8. **Exact even-order constants and extremal spline symmetry (Sections 5, 6, 7)** —
   [`ExactConstantsAndSymmetry.lean`](Papers/arxiv_2606_22646/ExactConstantsAndSymmetry.lean):
   - Theorem 5.1 on `[-1, 1]`:
     `Λ²_{n,k,[-1,1]} = ((k - 1)‼)² / (2^{2n - k - 1} ((n - k/2 - 1)!)² (2n - 2k - 1))`
     for all even `k < n` (plus Kalyabin's `k = 0, 2` formulas).
   - Section 6 exact `[0, 1]` constant
     `Λ²_{n,k,[0,1]} = ((k - 1)‼)² / (2^{4n - 3k - 2} ((n - k/2 - 1)!)² (2n - 2k - 1))`
     and minimal spectral eigenvalue.
   - Section 7 symmetry classification of `g_{n,k}(\cdot, a)` (even symmetry iff `a = 1/2` and
     `k` even; symmetry up to sign iff `a = 1/2`; global extremals are symmetric for even `k` and
     neither symmetric nor antisymmetric for odd `k`), plus explicit Sobolev witnesses at
     `(n, k) = (5, 4)` and `(2, 1)`.

## Module Structure

| Module | Sections covered |
| :--- | :--- |
| [`Papers/arxiv_2606_22646.lean`](Papers/arxiv_2606_22646/) | Top-level export |
| [`LegendreAntiderivatives.lean`](Papers/arxiv_2606_22646/LegendreAntiderivatives.lean) | Section 2 |
| [`LegendreRootsAndCentral.lean`](Papers/arxiv_2606_22646/LegendreRootsAndCentral.lean) | Sections 3–5 (Jacobi bridge, roots, central values) |
| [`ExtremalSplines.lean`](Papers/arxiv_2606_22646/ExtremalSplines.lean) | Sections 1 & 7 (explicit splines & Sobolev lift) |
| [`EmbeddingConstants.lean`](Papers/arxiv_2606_22646/EmbeddingConstants.lean) | Sections 1 & 6 (constants, scaling, weak spectral problem) |
| [`LegendreRecurrence.lean`](Papers/arxiv_2606_22646/LegendreRecurrence.lean) | Sections 3 & 5 (`k = 0`, `\eqref{eq:PA}`, `k = 1`) |
| [`LocalExtrema.lean`](Papers/arxiv_2606_22646/LocalExtrema.lean) | Section 3 (Lemma 3.1, Remark 3.1, Lemma 3.2) |
| [`GlobalMax.lean`](Papers/arxiv_2606_22646/GlobalMax.lean) | Section 4 (Theorem 4.1, global maxima, Remark 4.1) |
| [`ExactConstantsAndSymmetry.lean`](Papers/arxiv_2606_22646/ExactConstantsAndSymmetry.lean) | Sections 5, 6, 7 (Theorem 5.1, `[0, 1]` constants, symmetry, witnesses) |

Reusable background modules added under `PaperLib/`:

- `PaperLib/Analysis/OrthogonalPolynomials/JacobiBrandenInterlacing.lean` — ordered zeros,
  strict interlacing, symmetry, and sign alternation for classical and `[0, 1]`-shifted Jacobi
  polynomials.
- `PaperLib/Analysis/Sobolev/OneDimensionalZero/{Ladder,Constructor,Calculus}.lean` —
  higher-order 1D zero-boundary Sobolev spaces `W^{n,p}_0(a, b)` (`TauCeti.Wkp0`), continuous
  derivative representatives, construction from weak-derivative chains, Poincaré inequality,
  iterated integration by parts, polynomial orthogonality, and affine interval change of variables.

## Formalization Notes

This document records verified mathematical discrepancies found in the compiled LaTeX source
`glob_max_1-ENG.tex` (`arXiv:2606.22646`).

### 1. Intermediate derivative coefficient in the proof of Theorem 4.1

- **Location**: Section 4, proof of Theorem `\ref{thm:derAPP}`, lines 817 and 821 of
  `glob_max_1-ENG.tex` (`arXiv:2606.22646`).
- **Source claim**: Given the system (lines 810–814)
  $$f(x) + g(x) = \frac{x - x^2}{k + 1}, \qquad g'(x) = (2x - 1)\frac{2(n - k - 1)}{k + 1},$$
  line 817 writes
  $$f'(x) = (1 - 2x)\frac{2(n - k)}{k + 1},$$
  and line 821 concludes for $B_{n,k}(x) = A^2_{n,k}(x) + \frac{x - x^2}{k + 1}(P_n^{(k - n + 1)}(x))^2$ that
  $$B'_{n,k}(x) = (1 - 2x)\frac{2n - k + 1}{k + 1}(P_n^{(k - n + 1)}(x))^2.$$
- **Discrepancy**: Differentiating $f(x) + g(x) = (x - x^2)/(k + 1)$ gives
  $f'(x) + g'(x) = (1 - 2x)/(k + 1)$, hence
  $$f'(x) = (1 - 2x)\frac{1 + 2(n - k - 1)}{k + 1} = (1 - 2x)\frac{2n - 2k - 1}{k + 1},$$
  which differs by $(1 - 2x)/(k + 1)$ from line 817. Adding $(1 - 2x)(P_n^{(k - n + 1)}(x))^2$
  yields the exact derivative
  $$B'_{n,k}(x) = (1 - 2x)\frac{2n - k}{k + 1}(P_n^{(k - n + 1)}(x))^2,$$
  with numerator $2n - k$ rather than $2n - k + 1$.
- **Impact on Theorem 4.1**: None. Since $0 \le k < n$, the corrected factor $(2n - k)/(k + 1)$
  remains strictly positive, so $B_{n,k}$ is still strictly increasing on $[0, 1/2]$ and strictly
  decreasing on $[1/2, 1]$, and Theorem `\ref{thm:derAPP}` holds verbatim.
- **Lean verification**:
  - Counterexample to line 817 at $(n, k, x) = (1, 0, 1/4)$ ($f'(1/4) = 1/2 \ne 1$):
    `Papers.arxiv_2606_22646.deriv_auxF_ne_paper_L817` in
    [`GlobalMax.lean`](Papers/arxiv_2606_22646/GlobalMax.lean).
  - Counterexample to line 821 at $(n, k, x) = (1, 0, 1/4)$ ($B'_{1,0}(1/4) = 1/4 \ne 3/8$):
    `Papers.arxiv_2606_22646.deriv_auxMaxEnvelope_ne_paper_L821` in
    [`GlobalMax.lean`](Papers/arxiv_2606_22646/GlobalMax.lean).
  - Exact repaired derivative identity for all $0 \le k < n$ and $x \in (0, 1)$:
    `Papers.arxiv_2606_22646.hasDerivAt_auxMaxEnvelope` in
    [`GlobalMax.lean`](Papers/arxiv_2606_22646/GlobalMax.lean).
