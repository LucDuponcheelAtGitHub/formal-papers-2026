# The Strong Nonfinite Basis Property of $S_7$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The strong nonfinite basis property of $S_7$*
- **Author(s)**: Lili Wang, Qingrui Yin, Aifa Wang
- **Copyright**: Copyright © 2026 Lili Wang, Qingrui Yin, Aifa Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13980 (`arXiv:2610.13980v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Root module:** `Papers.arxiv_2610_13980` ([`Papers/arxiv_2610_13980.lean`](Papers/arxiv_2610_13980/))
- **Source TeX:** `S7-strong-nonfinite-basis.tex` (`arXiv:2610.13980`, `2026-09-22`)
- **Axioms and completeness:** Complete formalization of all definitions, lemmas, propositions, corollaries, and the main theorem in `arXiv:2610.13980`, proved inside `namespace Papers.arxiv_2610_13980` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and no additional axioms or conjecture hypotheses.

## Module Overview

- [`S7.lean`](Papers/arxiv_2610_13980/S7.lean): Strong nonfinite basability (`Papers.arxiv_2610_13980.IsStronglyNonfinitelyBased`), universe invariance and cross-universe elimination, the three-element constant-free ai-semiring `Papers.arxiv_2610_13980.S7` (`{1, a, ∞}`), its natural order `natLE`, multiset/finset/word/term evaluation on `{1, a}`-valued assignments, and variable-content equality for `S7`-identities (`S7.varFinset_eq_of_satisfiesEquation`).
- [`PrivatePoints.lean`](Papers/arxiv_2610_13980/PrivatePoints.lean): Private points (`privatePoints`), exact transversals (`IsExactTransversal`), context-avoiding transversal extension (`exists_isExactTransversal_mem_disjoint`), commutative monomial and squarefree family polynomial evaluation in `S7` (`S7.evalMonomial`, `S7.evalFamilyPoly`), and the private-points rigidity lemma (`S7.natLE_evalFamilyPoly_iff`).
- [`Stability.lean`](Papers/arxiv_2610_13980/Stability.lean): Term support by a family of variable sets (`IsSupportedBy`), bounded-variable identity truncations (`finEquationsVarCardLe`, `finEquationsLe`), single-step word-context preservation (`isSupportedBy_wrapList_of_satisfiesEquation`), stability under equational derivations from $\mathrm{Id}_n(S_7)$ together with the ai-semiring axioms (`S7.isSupportedBy_of_derives_varCardLe`, `S7.isSupportedBy_of_derives_idLe`), and `Fin 4` witnesses.
- [`SemilinearFiber.lean`](Papers/arxiv_2610_13980/SemilinearFiber.lean): Product fibers and Parikh vectors (`parikhVec`, `parikhImage`, `vecL1Norm`), bounded semilinear representations via state elimination and Parikh semilinearity (`exists_bounded_semilinear_parikhImage`, `semilinearBound`), full-product realization (`RealizesFullProduct`), and two-stage random subset sampling (`sampleSubsetPMF`).
- [`ProbabilityBound.lean`](Papers/arxiv_2610_13980/ProbabilityBound.lean): Explicit constants (`semilinearL`, `semilinearK`, `semilinearC`, `semilinearProbConst`) and the polynomial single-draw probability lower bound (`realizesFullProduct_prob_ge`).
- [`SparseProducts.lean`](Papers/arxiv_2610_13980/SparseProducts.lean): Independent product sampling (`iidPMF`), coverage and pairwise-intersection failure bounds, existence of sparse full-product-realizing families (`exists_sparse_realizing_family`), and `S7` non-vacuity witness.
- [`MainTheorem.lean`](Papers/arxiv_2610_13980/MainTheorem.lean): Symmetric word families and obstruction identities (`symWords`, `obstructionTerm`, `fullRangeWord`, `satisfiesEquation_obstruction_add_fullRangeWord`), bounded-variable separation (`exists_finEquation_not_derives_varCardLe_S7`, `exists_finEquation_not_derives_idLe_S7`), and the main theorem (`not_isFinitelyBased_of_ulift_S7_mem_variety`, `not_isFinitelyBased_of_S7_mem_variety`, `isStronglyNonfinitelyBased_S7`, `isStronglyNonfinitelyBased_ulift_S7`).
- [`PowerApplications.lean`](Papers/arxiv_2610_13980/PowerApplications.lean): Upward transfer (`isStronglyNonfinitelyBased_of_ulift_S7_mem_variety`, `isStronglyNonfinitelyBased_of_S7_mem_variety`), surjective evaluation sum and power semiring transfer (`sumHom_surjective_and_powers_isStronglyNonfinitelyBased`), power semirings of `S7`, `S7`-embeddings into `𝒫⁺(G)` and strong nonfinite basability for finite groups of order at least three (`groupNonemptyPowerEmbedding`, `isStronglyNonfinitelyBased_nonemptyPowerSemiring_of_group`, `isStronglyNonfinitelyBased_powerSemiring_of_group`), and non-vacuity/sharpness witnesses.

## Section-to-Module Mapping

All declarations below lie in `namespace Papers.arxiv_2610_13980`.

| Source Location | Statement / Topic | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1, Table 1 | Three-element ai-semiring $S_7 = \{1, a, \infty\}$ | `S7`, `S7.instAddIdempSemiring` (`S7.lean`) |
| Section 1 (`lines 140–142`) | Strong nonfinite basability | `IsStronglyNonfinitelyBased`, `isStronglyNonfinitelyBased_iff_forall_ulift` (`S7.lean`) |
| Theorem 1.1 | Finite $R$ with $S_7 \in \mathsf{V}(R)$ is nonfinitely based; $S_7$ is strongly nonfinitely based | `not_isFinitelyBased_of_ulift_S7_mem_variety`, `not_isFinitelyBased_of_S7_mem_variety`, `isStronglyNonfinitelyBased_S7`, `isStronglyNonfinitelyBased_ulift_S7` (`MainTheorem.lean`) |
| Section 2 | Expanded word supports, natural order, $\{1, a\}$-evaluation, same variable content, $\mathrm{Id}_n(A)$ | `S7.lift_eq_multiset_prod`, `S7.realize_eq_one_iff_forall_eq_one`, `S7.realize_eq_a_iff`, `S7.varFinset_eq_of_satisfiesEquation` (`S7.lean`); `finEquationsVarCardLe` (`Stability.lean`) |
| Section 3 | Private points and exact transversals | `privatePoints`, `IsExactTransversal` (`PrivatePoints.lean`) |
| Lemma 3.1 | Rigidity of $p_{\mathcal{E}}$ and exact-transversal membership | `S7.natLE_evalFamilyPoly_iff`, `S7.natLE_evalFamilyPoly_iff_of_ne_zero`, `exists_isExactTransversal_mem` (`PrivatePoints.lean`) |
| Lemma 3.2 | Preservation of $\mathcal{F}$-support under $\mathrm{Id}_n(S_7)$ derivations | `IsSupportedBy`, `S7.isSupportedBy_of_derives_varCardLe`, `S7.isSupportedBy_of_derives_idLe` (`Stability.lean`) |
| Lemma 4.1 | Semilinearity of product fiber Parikh images with uniform norm bound $B \ge 1$ | `isSemilinearSet_parikhImage`, `exists_bounded_semilinear_parikhImage`, `semilinearBound` (`SemilinearFiber.lean`) |
| Lemma 4.2 | Lower bound $c N^{-C}$ for realizing full product via two-stage random subset | `RealizesFullProduct`, `sampleSubsetPMF` (`SemilinearFiber.lean`); `realizesFullProduct_prob_ge` (`ProbabilityBound.lean`) |
| Lemma 4.3 | Existence of sparse full-product-realizing family $\mathcal{F} \subseteq \mathcal{P}([N])$ | `exists_sparse_realizing_family` (`SparseProducts.lean`) |
| Section 5 | Obstruction identity $P + w \approx P$ holding in $R$ | `symWords`, `obstructionTerm`, `fullRangeWord`, `satisfiesEquation_obstruction_add_fullRangeWord` (`MainTheorem.lean`) |
| Corollary 5.1 | Identity of finite $R$ not derivable from $\mathrm{Id}_n(S_7)$ and ai-axioms | `exists_finEquation_not_derives_varCardLe_S7`, `exists_finEquation_not_derives_idLe_S7` (`MainTheorem.lean`) |
| Proposition 5.2 | Upward transfer of strong nonfinite basability above $S_7$ | `isStronglyNonfinitelyBased_of_ulift_S7_mem_variety`, `isStronglyNonfinitelyBased_of_S7_mem_variety` (`PowerApplications.lean`) |
| Proposition 5.3 | Surjective sum map $\mathcal{P}^+(A, \cdot) \to A$ and strong nonfinite basability of $\mathcal{P}^+(A, \cdot)$ and $\mathcal{P}(A, \cdot)$ | `sumHom_surjective_and_powers_isStronglyNonfinitelyBased`, `isStronglyNonfinitelyBased_nonemptyPowerSemiring_of_S7_mem_variety`, `isStronglyNonfinitelyBased_powerSemiring_of_S7_mem_variety` (`PowerApplications.lean`) |
| Corollary 5.4 | Strong nonfinite basability of $\mathcal{P}^+(S_7, \cdot)$ and $\mathcal{P}(S_7, \cdot)$ | `isStronglyNonfinitelyBased_nonemptyPowerSemiring_S7`, `isStronglyNonfinitelyBased_powerSemiring_S7` (`PowerApplications.lean`) |
| Corollary 5.5 | Embedding of $S_7$ into $\mathcal{P}^+(G)$ and strong nonfinite basability of $\mathcal{P}^+(G)$ and $\mathcal{P}(G)$ for $\lvert G \rvert \ge 3$ | `groupNonemptyPowerEmbedding`, `isStronglyNonfinitelyBased_nonemptyPowerSemiring_of_group`, `isStronglyNonfinitelyBased_powerSemiring_of_group` (`PowerApplications.lean`) |
