# On non-symmetric $t$-convexity (`arXiv:2608.00067v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No statement discrepancies or mathematical discrepancies were found in the compiled LaTeX source (`pales.tex`, `arXiv:2608.00067v1`). Every definition, proposition, theorem, question resolution, and remark formalized in `PaperLib/Analysis/Convex/NonSymmetricConvex.lean` and `Papers/arxiv_2608_00067/` matches the source text directly.

## Source & Attribution

- **Title**: *On non-symmetric $t$-convexity*
- **Author(s)**: Paolo Leonetti
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.00067 (`arXiv:2608.00067v1`); arXiv math.GM (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers **every** definition, lemma, proposition, theorem, question resolution, and remark in the compiled LaTeX source (`pales.tex`, `arXiv:2608.00067v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Given $t \in (0, 1)$, a function $f : \mathbb{R} \to \mathbb{R}$ is *non-symmetric $t$-convex* (`Real.NonSymmTConvex t f`) if
$$f(t x + (1 - t) y) \le t f(x) + (1 - t) f(y) \quad \text{for all } x \le y,$$
and *$t$-convex* (`Real.TConvex t f`) if the same inequality holds for all $x, y \in \mathbb{R}$. Let $\mathcal{T} \subseteq (0, 1)$ (`tConvexEquivSet`) denote the set of parameters $t \in (0, 1)$ for which every non-symmetric $t$-convex function on $\mathbb{R}$ is $t$-convex.

## Module Structure

- **`PaperLib/Analysis/Convex/NonSymmetricConvex.lean`**:
  Paper-independent definitions and foundational results: `Real.NonSymmTConvex`, `Real.TConvex`, `Real.NonSymmTAffine`, `Real.TAffine`, algebraic and affine-invariance lemmas, reflection symmetry around $t = \frac{1}{2}$, equivalences between $\frac{1}{2}$-convexity, non-symmetric $\frac{1}{2}$-convexity, $\frac{1}{3}$-convexity, and Jensen midconvexity (`Real.IsMidConvex`, Kuhn 1984 / Nikodem–Páles 2003/04), and Lewicki and Olbryś's transcendental counterexample theorem (`Real.exists_nonSymmTConvex_not_tConvex_of_transcendental`, 2014, Example 3.1).
- **`Papers/arxiv_2608_00067/Criterion.lean`**:
  Sections 1 and 2 of `arXiv:2608.00067v1`: the defect functional $J_{t, \varphi}$ (`jFunctional`), the equivalence set $\mathcal{T}$ (`tConvexEquivSet`), affine normalization (`exists_normalized_nonSymmTConvex_of_not_tConvex`), the general algebraic certificate criterion (`general_criterion`, ), the explicit three-term certificate at $t = \frac{1}{3}$ (`one_third_certificate`), the negative answer to Zsolt Páles's problem at $t = \frac{1}{3}$ (`nonSymmTConvex_one_third_imp_tConvex`, , and `no_nonSymmTConvex_not_tConvex_one_third`, ), and exclusion of transcendental numbers from $\mathcal{T}$ (`transcendental_not_mem_tConvexEquivSet`, ).
- **`Papers/arxiv_2608_00067/Denseness.lean`**:
  Section 3 of `arXiv:2608.00067v1`: $\frac{1}{2} \in \mathcal{T}$ (`half_mem_tConvexEquivSet`), reflection symmetry $t \in \mathcal{T} \implies 1 - t \in \mathcal{T}$ (`one_sub_mem_tConvexEquivSet`), recursive word polynomials $p_w \in \mathbb{Z}[X]$ (`wordPoly`) and root-defining functions $\Phi_w(x) = p_w(x) + x - 1$ (`phiEval`), contraction iterated function system covering (`exists_ifsMap_covering`), denseness of $\mathcal{T}$ in $(0, 1)$ (`tConvexEquivSet_dense` and `Ioo_subset_closure_tConvexEquivSet`, ), explicit membership of $\frac{\sqrt{5} - 1}{2}$ and $\frac{3 - \sqrt{5}}{2}$ in $\mathcal{T}$ (`goldenRatioConj_mem_tConvexEquivSet`, `one_sub_goldenRatioConj_mem_tConvexEquivSet`), and the concluding open question on algebraic parameters (`AlgebraicTConvexConjecture`).
- **`Papers/arxiv_2608_00067.lean`**:
  Root umbrella module re-exporting `Criterion` and `Denseness`.

## Building & Auditing

```bash
lake build PaperLib.Analysis.Convex.NonSymmetricConvex
lake exe runLinter --no-build PaperLib.Analysis.Convex.NonSymmetricConvex
lake exe axioms --module 'Papers.arxiv_2608_00067' PaperLib.Analysis.Convex.NonSymmetricConvex
```
