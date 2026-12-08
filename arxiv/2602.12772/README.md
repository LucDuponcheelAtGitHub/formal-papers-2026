# Formalizing Gröbner Basis Theory in Lean (`arXiv:2602.12772`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Junyu Guo, Hao Shen, Junqi Liu, and Lihong Zhi, *Formalizing Gröbner Basis Theory in Lean* (`arXiv:2602.12772`, `math.AC`, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Formalizing Gröbner Basis Theory in Lean*
- **Author(s)**: Junyu Guo, Hao Shen, Junqi Liu, Lihong Zhi
- **Copyright**: Copyright © 2026 Junyu Guo, Hao Shen, Junqi Liu, Lihong Zhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.12772 (`arXiv:2602.12772v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All definitions, lemmas, propositions, theorems, and running examples from `main.tex` are formalized inside `namespace Papers.arxiv_2602_12772` over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with general monomial-order embedding and filter-limit infrastructure placed in `Papers.arxiv_2602_12772.Prerequisites.RingTheory.Groebner.Embedding`:

- [`Papers/arxiv_2602_12772.lean`](Papers/arxiv_2602_12772/) (`Papers.arxiv_2602_12772`): Top-level re-export module.
- [`Papers/arxiv_2602_12772/Core.lean`](Papers/arxiv_2602_12772/Core.lean) (`Papers.arxiv_2602_12772.Core`):
  - **Section 2 (Preliminaries)**: `MonomialOrder` (Def. 1), `lexOrder` (Def. 2), `leadingTerm` (Def. 3), `leadingCoeff` (Def. 4), and `leadingMonomial` (Def. 5) with algebraic and divisibility lemmas.
  - **Section 3.1 (Degree with Bottom Element)**: `withBotDegree` and its zero, nonzero-constant, strict-order, and multiplicative identities.
  - **Section 3.2 (Polynomial Division and Remainder)**: `IsRemainder` (Def. 6), `isRemainder_range`, `isRemainder_range_fin`, and remainder existence (`exists_isRemainder`, `exists_isRemainder_tuple`, `exists_isRemainder_tuple_field`, Thm. 1).
  - **Section 3.3 (Gröbner Bases)**: `IsGroebnerBasis` (Def. 7), finite Gröbner basis existence over fields with finitely many variables (`exists_isGroebnerBasis_finite`, Thm. 2), ideal membership via zero remainder (`isRemainder_zero_iff_mem_ideal`, Thm. 3), ideal span generation (`ideal_eq_span`, Prop. 4), leading-degree and leading-monomial divisibility characterizations (`isGroebnerBasis_iff_span_eq_and_degree_le`, `isGroebnerBasis_iff_span_eq_and_leadingMonomial_dvd`, Prop. 5), remainder characterization (`isGroebnerBasis_iff_subset_ideal_and_isRemainder_zero`, Prop. 6), and uniqueness of remainders (`existsUnique_isRemainder`, Thm. 7).
  - **Section 3.4 (Buchberger's Criterion)**: `sPolynomial` (Def. 8), `sPolynomial_field_scaling`, leading-term cancellation decomposition (`sPolynomial_decomposition_of_degree_sum_smul_le`), and Buchberger's criterion (`isGroebnerBasis_iff_isRemainder_sPolynomial_zero`, `isGroebnerBasis_iff_eq_span_and_sPolynomial_subtype`, Thm. 8).
  - **Section 3.5 (Minimal and Reduced Gröbner Bases)**: `IsMinimalGroebnerBasis` (Def. 9), `IsReducedGroebnerBasis` (Def. 10), and existence and uniqueness of reduced Gröbner bases over fields and commutative rings (`existsUnique_isReducedGroebnerBasis`, `existsUnique_monic_isRemainder_sdiff`, `existsUnique_isReducedGroebnerBasis_of_isGroebnerBasis`, `existsUnique_monic_isRemainder_sdiff_of_isGroebnerBasis`, Thm. 9).
- [`Papers/arxiv_2602_12772/CyclicThree.lean`](Papers/arxiv_2602_12772/CyclicThree.lean) (`Papers.arxiv_2602_12772.CyclicThree`):
  - **Running Example (Sections 3.4–3.5)**: Formal verification of the Cyclic–3 ideal `I = ⟨x₀ + x₁ + x₂, x₀ x₁ + x₁ x₂ + x₂ x₀, x₀ x₁ x₂ - 1⟩ ⊆ ℚ[x₀, x₁, x₂]` under lexicographic order `x₀ > x₁ > x₂`, proving that `G = {x₀ + x₁ + x₂, x₁² + x₁ x₂ + x₂², x₂³ - 1}` is a minimal and reduced Gröbner basis of `I` via explicit `S`-polynomial reduction, while `G' = {g₁ + g₂, g₂, g₃}` is minimal yet not reduced and reduces `g₁'` modulo `{g₂, g₃}` back to `g₁`.
- [`Papers/arxiv_2602_12772/Infinite.lean`](Papers/arxiv_2602_12772/Infinite.lean) (`Papers.arxiv_2602_12772.Infinite`):
  - **Section 4 (Finite Characterization of Infinite Gröbner Bases)**: `OrderEmbedding` (Def. 11), pullback monomial orders (`ofInjective`, `embeddingOfInjective`, `embeddingLex`), invariance of remainders (`isRemainder_killCompl_of_isRemainder_rename` as Lemma 1; `isRemainder_iff_isRemainder_rename` as Lemma 2), invariance of Gröbner and reduced Gröbner bases (`isGroebnerBasis_iff_isGroebnerBasis_rename` as Lemma 3; `isReducedGroebnerBasis_iff_isReducedGroebnerBasis_rename`), finite Gröbner bases for finitely generated ideals over arbitrary variable types (`exists_isGroebnerBasis_finite_of_exists_span_finite` as Lemma 4; `fg_iff_exists_finset_isGroebnerBasis`), filter `liminf` and `⋃_{s ∈ F} ⋂_{j ∈ s}` reduced Gröbner basis limit theorems (`isReduced_liminf`, `isReduced_iUnion_iInter_filter`, Thm. 10), countable Iima–Yoshino specialization (`iUnion_iInter_cofinite_eq_iUnion_iInter_ge`, `isReduced_iUnion_iInter_nat`, `isReduced_iUnion_iInter_Iic_nat`), and a joint non-Noetherian witness (`infiniteIdempotentBasis_joint_witness`) for `⟨xₙ² - xₙ : n ∈ ℕ⟩ ⊆ ℚ[xₙ : n ∈ ℕ]`.
- [`Papers/arxiv_2602_12772/Prerequisites/RingTheory/Groebner/Embedding.lean`](Papers/arxiv_2602_12772/Prerequisites/RingTheory/Groebner/Embedding.lean) (`MonomialOrder.Embedding`, `MonomialOrder.ofInjective`, `MonomialOrder.IsReducedGroebnerBasis.liminf`): Reusable paper-independent theory of monomial order embeddings, pullback monomial orders, Noetherian finite-basis existence over arbitrary variable types, and filter-limit characterizations of reduced Gröbner bases.

## Related formalizations

- **Companion Lean/Rocq/Coq formalization (Junyu Guo, Hao Shen, Junqi Liu et al.)** ([https://wuprover.github.io/groebner_proj/docs/find/](https://wuprover.github.io/groebner_proj/docs/find/)) — Original Lean/Rocq/Coq formalization referenced in arXiv:2602.12772; this Lean 4 package is an independent AI-generated formalization from the paper.
