# Dedekind Poisson Algebras over Arbitrary Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. I. Plakosh and O. O. Pypka, *Dedekind Poisson Algebras over Arbitrary Fields* (`arXiv:2609.13767`, `dedekind_poisson_algebras.tex`).

## Source & Attribution

- **Title**: *Dedekind Poisson Algebras over Arbitrary Fields*
- **Author(s)**: A. I. Plakosh, O. O. Pypka
- **Copyright**: Copyright © 2026 A. I. Plakosh, O. O. Pypka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13767 (`arXiv:2609.13767v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Sections 2–8 of the compiled LaTeX source are formalized over arbitrary fields without finite-dimensionality assumptions and across all characteristics, using explicitly alternating non-unital Poisson brackets (`LinearMap.IsNonUnitalPoissonBracket`) so that characteristic $2$ is treated natively.
- **Context remark**: Section 3 includes a historical comparison remark noting consistency outside characteristic $2$ with Outcalt's classification of power-associative $H$-algebras; the bridge theorem `\label{prop:outcalt-bridge}` relating `(P, *)` and Dedekind Poisson algebras is formalized in `AssociativePart.lean`, while the direct two-operation proof of the classification theorem (`thm_main`) is completely self-contained and does not invoke Outcalt's theorem.

## Module Structure

- Umbrella export: `Papers/arxiv_2609_13767.lean` (`Papers.arxiv_2609_13767`).
- Reusable foundational infrastructure:
  - `PaperLib.Algebra.NonUnitalPoisson.Basic` and `PaperLib.Algebra.NonUnitalPoisson.Structure` (`PaperLib/Algebra/NonUnitalPoisson/{Basic,Structure}.lean`): alternating non-unital Poisson brackets, one-generated subalgebras, the cyclic Dedekind criterion, quotient Poisson algebras, associative lower powers, identity existence in finite-dimensional commutative associative algebras with $A^2 = A$, Lie-ideal abelianity, `[P, P] ≤ P^2`, and the characteristic $\neq 2$ Outcalt bridge.
  - `PaperLib.FieldTheory.PurelyInseparable.ImperfectionDegree`: intrinsic imperfection degree $[K : K^p] \in \mathbb{N}_\infty$ and explicit witness for $\mathbb{F}_2(t)$.
- Paper sections:
  - `Papers/arxiv_2609_13767/CyclicCriterion.lean` — Section 2: `P^2` and `Ann(P(+,\cdot))` as Poisson ideals, one-generated subalgebras, the cyclic criterion, quotients, `[P, P] ≤ P^2`, and the $P^2 = 0$ corollary.
  - `Papers/arxiv_2609_13767/AssociativePart.lean` — Section 3: associative subalgebras as ideals, the Outcalt $H$-algebra bridge, finite dimensionality of cyclic subalgebras, `A^2 = A` identity existence, non-nilpotent elements yielding idempotents, uniqueness of nonzero idempotents, and the idempotent–nil decomposition `P = E ⊕ N`.
  - `Papers/arxiv_2609_13767/NilPartAndLie.lean` — Sections 4–5: $x^3 = 0$, $\mathrm{Ann}(N) = \{x \in N : x^2 = 0\}$, $N^3 = 0$, $\dim_F N^2 \le 1$, the associative structure theorem, idempotent and annihilator Lie-centrality, $[P, P] = [N, N] \le N^2$, and the canonical decomposition $N = V \oplus Z \oplus F c$ with $(\beta, \omega)$.
  - `Papers/arxiv_2609_13767/CanonicalModels.lean` — Sections 5–6: `IsCanonicalTypeI`, `IsCanonicalTypeII`, concrete carriers `TypeIPoisson` and `TypeIISpace`, and `rem_no_compatibility`.
  - `Papers/arxiv_2609_13767/Classification.lean` — Section 6: main classification theorem (`thm_main`, `thm_main_converse`), concrete Type (I)/(II) realizations, disjointness up to isomorphism, `cor_derived_small`, and `cor_unital`.
  - `Papers/arxiv_2609_13767/SimultaneousSimilarity.lean` — Section 7: `SimultaneouslySimilar`, isomorphism invariance of `N`, `N^2`, and `Ann(N)`, and the Type (I) isomorphism theorem (`thm_isomorphism_typeI{,_sameUniverse,_finrank,_concrete}`).
  - `Papers/arxiv_2609_13767/Isomorphism.lean` — Section 7: the Type (II) isomorphism theorem (`thm_isomorphism_typeII{,_sameUniverse,_finrank,_concrete}`).
  - `Papers/arxiv_2609_13767/FieldCriteriaAndExamples.lean` — Section 8: characteristic-$2$ dimension bound $\dim_F V \le [F : F^2]$ (`prop_char2_*`), combined field criterion for mixed algebras (`thm_field_criterion*`), corollaries for algebraically closed, perfect characteristic-$2$, and finite fields, and explicit examples over $\mathbb{R}$, $\mathbb{Q}$, arbitrary-dimension $\bigoplus_{i \in I} F v_i$, odd finite fields ($\mathbb{F}_3$), $\mathbb{F}_2(t)$, and the pairwise non-isomorphic off-diagonal family $P_s$.
