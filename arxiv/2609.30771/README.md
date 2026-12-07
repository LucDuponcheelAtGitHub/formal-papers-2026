# Pinch's Conjecture on $a$-Convexity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John M. Campbell, *Pinch's conjecture on $a$-convexity* (`arXiv:2609.30771`, source file `aconvexityV94.tex`).

## Source & Attribution

- **Title**: *Pinch's conjecture on $a$-convexity*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2026 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30771 (`arXiv:2609.30771v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, supporting external theorems, and the main theorem of `aconvexityV94.tex` (Sections 1–2, through `\end{document}`), formalized unconditionally in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero extra axioms or `sorry`s:

- **Pinch's supporting results** (cited in the paper): the Bernstein-monomial characterization of $D_n(X)$ (`pinch_dPolySeq_eq`), the equivalence between $D(a)$ and the $a$-convex hull of $\{0, 1\}$ (`DSet_eq_aConvexHull`), and Pinch's non-sparsity criterion (`not_isSparse_of_exists_dPoly_eval_Ioo`) are all proved from first principles.
- **Transfinite diameter and Ferguson's theorem** (cited in the paper): Fekete–Chebyshev equality (`Real.tendsto_weightedChebyshevNorm_one_rpow_inv_eq_transfiniteDiameter`), the Hewitt–Zuckerman density lemma (`Polynomial.exists_intPoly_near_of_vanish_algebraicKernel`), and Ferguson's algebraic kernel theorem (`Polynomial.ferguson_algebraicKernel_eq_conjugateClosedIntegers`) are all proved from first principles in `PaperLib.Analysis.Approximation.TransfiniteDiameter.{Basic,HewittZuckerman,FergusonKernel}`.
- **Main theorem (`pinch_conjecture`)**: every nontrivial algebraic conjugate of a sparse, totally real algebraic integer $a \in \mathbb{R}$ lies in $(0, 1)$.

## Source-to-Module Mapping

| Source section / label | Description | Lean module & declarations |
|:--- |:--- |:--- |
| Sec. 1 (`\eqref{defineDa}`) | $a$-convexity, $a$-convex hull, totally real & nontrivial conjugates, $D_n(X)$, $D(X)$, $D(a)$, sparsity | `Preliminaries.lean`: `IsAConvex`, `aConvexHull`, `IsTotallyReal`, `IsNontrivialConjugate`, `DPolySeq`, `DPoly`, `DSet`, `DSet_eq_aConvexHull`, `IsSparse` |
| Sec. 2 | Characterization of $D_n(X)$ via $0 \le c_k \le \binom{n}{k}$ | `Preliminaries.lean`: `pinch_dPolySeq_eq` |
| Sec. 2 (`\eqref{displayBernstein}`) | Linear independence & degree-$m$ expansion in Bernstein basis | `BernsteinPositivity.lean`: `bernsteinPolynomial_linearIndependent_real`, `eq_sum_bernsteinPolynomial_of_natDegree_le` |
| Sec. 2 | Positivity of sufficiently large-degree Bernstein coefficients | `BernsteinPositivity.lean`: `exists_bernstein_nonneg_of_pos_on_Ioo`, `bernstein_coeff_nonneg_of_pos_on_Ioo` |
| Sec. 2 | Integer polynomials mapping $(0,1)$ into $(0,1)$ and $\{0,1\}$ into $\{0,1\}$ lie in $D(X)$ | `BernsteinPositivity.lean`: `mem_dPoly_of_eval_Ioo` |
| Sec. 2 | Criterion for non-sparsity from $P \in D(X)$ with $0 < P(a) < 1$ | `Preliminaries.lean`: `not_isSparse_of_exists_dPoly_eval_Ioo` |
| Sec. 2 (`\eqref{definetransfinite}`, `\eqref{rootlimit}`) | Transfinite diameter and Fekete–Chebyshev equality | `PaperLib.Analysis.Approximation.TransfiniteDiameter.Basic`: `Real.nthDiameter`, `Real.transfiniteDiameter`, `Real.tendsto_weightedChebyshevNorm_one_rpow_inv_eq_transfiniteDiameter` |
| Sec. 2 | Small integer polynomials, algebraic kernels, Hewitt–Zuckerman density, and Ferguson's theorem | `PaperLib.Analysis.Approximation.TransfiniteDiameter.{HewittZuckerman,FergusonKernel}`: `Polynomial.smallIntPolys`, `Polynomial.algebraicKernel`, `Polynomial.conjugateClosedIntegers`, `Polynomial.ferguson_algebraicKernel_eq_conjugateClosedIntegers` |
| Sec. 2 (`\label{dKless1}`, `\eqref{dKlimsup}`) | Transfinite diameter $d([0, 1] \cup \{a\}) = 1/4 < 1$ | `PinchConjecture.lean`: `transfiniteDiameter_Icc_zero_one_union_singleton`, `transfiniteDiameter_Icc_insert_lt_one` |
| Sec. 2 | Construction of $Q \in \mathbb{Z}[X]$ vanishing at $\{0, 1\}$ with $Q(K \setminus \{0, 1\}) \subseteq (0, 1)$ | `PinchConjecture.lean`: `exists_intPoly_eval_Ioo_on_compact_diff` |
| Sec. 2.1 (Main Theorem) | Pinch's conjecture on $a$-convexity | `PinchConjecture.lean`: `pinch_conjecture`, `pinch_conjecture_re` |
| Non-vacuity witnesses | Rational integers (`a = 2`) and quadratic irrational `a₀ = (3 + √5) / 2` | `PinchConjecture.lean`: `isSparse_intCast`, `two_witness`, `goldenSq_isIntegral`, `goldenSq_isTotallyReal`, `goldenSq_isSparse`, `goldenSq_isNontrivialConjugate`, `goldenSq_pinch_witness` |

## Verification

Build and verify the formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_30771'
```
