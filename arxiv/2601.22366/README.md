# Hermitian indices and factorization of selfadjoint operators on a Kreĭn space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors:** Michael A. Dritschel, Alejandra Maestripieri, James Rovnyak
- **Source:** `arXiv:2601.22366v1` (<https://arxiv.org/abs/2601.22366>)
- **MSC 2020:** 46C20, 46B50
- **Axioms:** Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Source & Attribution

- **Title**: *Hermitian indices and factorization of selfadjoint operators on a Kreĭn space*
- **Author(s)**: Michael A. Dritschel, Alejandra Maestripieri, James Rovnyak
- **Copyright**: Copyright © 2026 Michael A. Dritschel, Alejandra Maestripieri, James Rovnyak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.22366 (`arXiv:2601.22366v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all formalizable mathematical definitions, lemmas, propositions, theorems, remarks, and corollaries in Sections 1–3 of `arXiv:2601.22366v1` under standard Lean axioms, in arbitrary (not necessarily separable) Kreĭn spaces:

1. **Hermitian indices and congruence invariance (Sections 1–2):** Defines the $C$-inner product $\langle f, g\rangle_C = \langle C f, g\rangle_{\mathcal{H}}$, $C$-strictly positive and negative subspaces, Kreĭn congruence $C_1 \sim C_2$, and the Hermitian indices $h_\pm(C)$ (Definition 2.3). Proves existence of Hilbert-space congruences (Lemma 2.1), preservation of closed $C$-strictly positive/negative subspaces and $C$-orthogonality under congruence (Lemma 2.2), and well-definedness, spectral attainment, and congruence invariance of $h_\pm(C)$ (Theorem 2.4, Corollary 2.5).
2. **Kreĭn–Sylvester theorem and $C$-fundamental decompositions (Section 2):** Proves Sylvester's congruence theorem characterizing congruence of selfadjoint operators on finite-dimensional Kreĭn spaces of equal dimension by equality of their Hermitian indices $h_\pm(A) = h_\pm(B)$ (Theorem 2.6), constructs $C$-fundamental decompositions $\mathcal{H} = \mathcal{M}_+ + \mathcal{M}_- + \mathcal{M}_0$ ($\mathcal{M}_0 = \ker C$) on general Kreĭn spaces by pulling back the spectral subspaces of a congruent Hilbert-space selfadjoint operator (Theorem 2.7) as well as $C$-invariant decompositions on Hilbert spaces (Remark 2.8), and establishes the converse result showing that conditions (i)–(iii) imply directness, bounded complementary projections, and $\dim \mathcal{M}_\pm = h_\pm(C)$ (Theorem 2.9).
3. **Signature index invariance and Bognár–Krámli factorization (Sections 2–3):** Proves $h_\pm(C) = h_\pm(J_A)$ when $C = T^* J_A T$ is a selfadjoint operator on a Hilbert space with $\ker C = \{0\}$, $J_A$ is a signature operator on a Hilbert space $\mathcal{K}$, and $T \in \mathcal{L}(\mathcal{H}, \mathcal{K})$ has zero kernel and dense range, using Phillips' theorem / Parrott's $2 \times 2$ block contraction completion (Theorem 2.10); characterizes Bognár–Krámli factorizations $C = A A^*$ with $\ker A = \{0\}$ via $\operatorname{ind}_\pm \mathcal{A} = h_\pm(C)$ without separability assumptions (Theorem 3.1); establishes the equivalent formulation for continuously contained Kreĭn spaces $\mathcal{A}$ with inclusion mapping $A$ ($\operatorname{ind}_\pm \mathcal{A} = h_\pm(A A^*)$), realizing every selfadjoint operator $C$ via $\operatorname{ran} A$ for a Bognár–Krámli factorization $C = A A^*$ (Theorem 3.2); and verifies joint non-vacuity on an explicit `(2, 1)` indefinite Kreĭn space.

## Module Map

| Source Reference (`arXiv:2601.22366v1`) | Lean Module | Key Declarations (`Papers.arxiv_2601_22366.*`) |
| --- | --- | --- |
| Entry point (all results) | `Papers/arxiv_2601_22366.lean` | Re-exports all modules below |
| Section 1, Lemma 2.1, Lemma 2.2, Definition 2.3, Theorem 2.4, Corollary 2.5 | `Papers/arxiv_2601_22366/HermitianIndices.lean` | `cInner`, `IsCStrictlyPos`, `IsCStrictlyNeg`, `IsCOrtho`, `IsKreinCongruent`, `exists_hilbert_congruent`, `congruent_closedStrictlyPosEquiv`, `congruent_closedStrictlyNegEquiv`, `posHermitianIndex`, `negHermitianIndex`, `posHermitianIndex_ofHilbertSpace_eq`, `negHermitianIndex_ofHilbertSpace_eq`, `IsKreinCongruent.posHermitianIndex_eq`, `IsKreinCongruent.negHermitianIndex_eq`, `exists_hilbert_congruent_same_indices` |
| Theorem 2.6, Theorem 2.7, Remark 2.8, Theorem 2.9 | `Papers/arxiv_2601_22366/SylvesterDecomposition.lean` | `krein_sylvester_theorem`, `exists_cFundamental_decomposition`, `exists_cFundamental_decomposition_invariant_of_hilbert`, `cFundamental_decomposition_converse` |
| Theorem 2.10 | `Papers/arxiv_2601_22366/SignatureTheorem.lean` | `posHermitianIndex_signatureOperator`, `negHermitianIndex_signatureOperator`, `hermitianIndices_eq_of_eq_adjoint_comp_signature`, `hermitianIndices_eq_of_eq_adjoint_comp_signature'` |
| Theorem 3.1, Theorem 3.2, non-vacuity witness | `Papers/arxiv_2601_22366/BognarKramli.lean` | `IsBognarKramliFactorization`, `exists_bognarKramliFactorization_of_index_eq`, `exists_bognarKramliFactorization_iff`, `IsContinuouslyContained`, `posIndex_eq_of_isContinuouslyContained`, `negIndex_eq_of_isContinuouslyContained`, `exists_isContinuouslyContained_factorization`, `indefiniteWitness_bognarKramli_nonvacuous` |

## Shared Mathematical Foundations

General prerequisite theory used by this formalization is housed in `PaperLib`:

- `PaperLib/Analysis/InnerProductSpace/HilbertDimension.lean`: Hilbert dimension invariance under topological linear isomorphisms and dimension comparison for injective / dense-range bounded linear maps.
- `PaperLib/Analysis/InnerProductSpace/ParrottCompletion.lean`: Parrott's $2 \times 2$ block contraction completion theorem.
- `PaperLib/Analysis/InnerProductSpace/FundamentalSymmetry.lean`: Signature operators, fundamental symmetries, associated Hilbert spaces, Kreĭn spaces, positive/negative indices $\operatorname{ind}_\pm \mathcal{H}$, and Kreĭn adjoints.
