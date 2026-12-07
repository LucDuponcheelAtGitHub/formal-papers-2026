# The Only Distributive Law Over the Powerset Monad Is the One You Know

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergey Goncharov, Dirk Hofmann, Pedro Nora, Lutz Schröder, and Paul Wild,
*The Only Distributive Law Over the Powerset Monad Is the One You Know* (`arXiv:2602.13144v1`).

## Source & Attribution

- **Title**: *The Only Distributive Law Over the Powerset Monad Is the One You Know*
- **Author(s)**: Sergey Goncharov, Dirk Hofmann, Pedro Nora, Lutz Schröder, Paul Wild
- **Copyright**: Copyright © 2026 Sergey Goncharov, Dirk Hofmann, Pedro Nora, Lutz Schröder, Paul Wild (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.13144 (`arXiv:2602.13144v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, theorems, propositions, lemmas, corollaries, remarks,
and concrete examples in Sections 2–4 of `arXiv:2602.13144v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside
`namespace Papers.arxiv_2602_13144` and are universe-polymorphic over `Type u`, built directly on
canonical Mathlib carriers (`CategoryTheory`, `CategoryTheory.Monad`, `CategoryTheory.Kleisli`,
`CategoryTheory.Functor.IsAccessible`, `SetRel`, `PMF`, `Finsupp`, `Filter`, `Ultrafilter`,
`Cardinal`).

The main results establish:

1. **Elementwise boundedness implies Barr uniqueness (Theorem 3.12)**: An elementwise
   bounded endofunctor `F : Type u ⥤ Type u` admits a relational extension (equivalently, a
   Kleisli distributive law over the powerset monad) if and only if `F` preserves weak pullbacks,
   and in that case the extension is unique and equals the Barr extension.
2. **Accessible, binary-coproduct-preserving, and monoid-valued functors (Corollaries 3.13–3.14)**:
   Every accessible functor and every functor preserving binary coproducts (such as the
   non-accessible ultrafilter functor `𝒰`) is elementwise bounded; a monoid-valued functor
   `M^{(-)}` admits an extension if and only if `M` is positive and refinable, in which case the
   Barr extension is unique (including a self-contained proof of the Gumm–Schröder weak-pullback
   characterization).
3. **Monad-morphism extensions and classification of powerset extensions (Propositions 4.1, 4.3)**:
   Every monad morphism `λ : S ⟶ T` induces a Kleisli distributive law `T S ⟶ S T`, yielding
   multiple extensions for `ℱ`, `ℳ`, and `𝒫`. For the full powerset functor `𝒫`, there are
   exact bijections `RelExtension powersetFunctor ≃ Fin 3` and
   `KleisliLaw powersetFunctor powersetMonad ≃ Fin 3` classifying the three extensions: the Barr
   extension, the relational image extension, and the restricted relational image extension.

## Module Structure

- `Papers/arxiv_2602_13144.lean`: Top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2602_13144/Defs.lean`: `RelCat`, `graphFunctor`, `RelExtension`, `KleisliLaw`,
  `powersetFunctor` / `powersetMonad`, `relCatEquivKleisli`, `relExtensionEquivKleisliLaw`,
  `PreservesWeakPullbacks`, `PreservesInverseImages`, `barrRel`, `barrExtension`,
  `IsElementwiseKBounded`, `IsElementwiseBounded`, and all concrete functors and monads.
- `Papers/arxiv_2602_13144/BarrUniqueness.lean`: Section 3 (Lemma 3.1 through Corollary 3.14,
  including Eq. (1) and the Gumm–Schröder characterization of weak-pullback-preserving
  monoid-valued functors).
- `Papers/arxiv_2602_13144/MonadExtensions.lean`: Proposition 4.1, Example 4.2, the three explicit
  extensions of `𝒫` with pairwise distinctness, and the `Fin 3` dichotomy lemma.
- `Papers/arxiv_2602_13144/PowersetExtensions.lean`: Proposition 4.3, completing the classification
  of all extensions and Kleisli distributive laws of `𝒫`.
- `Papers/arxiv_2602_13144/Examples.lean`: Examples 2.1–2.6, 3.7, and 3.9, Section 3–4
  consequences, and counterexamples with sharp repairs noted below.

## Main Results

| Source item | Lean declaration(s) in `Papers.arxiv_2602_13144` |
| :--- | :--- |
| Eq. (1) | `isCardinalAccessible_iff_memFunctorImage`, `cardinalPartFunctor_isCardinalAccessible`, `finitaryPartFunctor_isAccessible` |
| Example 2.1 | `polynomialFunctor_isAccessible`, `finPowersetFunctor_isCardinalAccessible_aleph0`, `restrictedPowersetFunctor_isCardinalAccessible_aleph0`, `distFunctor_isAccessible`, `monoidValuedFunctor_isCardinalAccessible_aleph0` |
| Example 2.2 | `powersetFunctor_not_isAccessible`, `neighbFunctor_not_isAccessible`, `monotoneNeighbFunctor_not_isAccessible`, `filterFunctor_not_isAccessible`, `ultrafilterFunctor_not_isAccessible` |
| Section 2 (Relations & Barr extension) | `relCatEquivKleisli`, `relExtensionEquivKleisliLaw`, `barrRel_eq_of_factorization`, `barrRel_comp_eq_iff_preservesWeakPullbacks` |
| Example 2.3 | `neighbMonad_η_apply`, `neighbMonad_μ_apply`, `monotoneNeighbMonad_η_apply`, `monotoneNeighbMonad_μ_apply`, `filterMonad_η_apply`, `filterMonad_μ_apply`, `ultrafilterMonad_η_apply`, `ultrafilterMonad_μ_apply` |
| Section 2 (Weak pullbacks & inverse images) | `injective_map_of_preservesWeakPullbacks`, `preservesInverseImages_of_preservesWeakPullbacks` |
| Example 2.4 | `polynomialFunctor_preservesWeakPullbacks`, `powersetFunctor_preservesWeakPullbacks`, `finPowersetFunctor_preservesWeakPullbacks`, `filterFunctor_preservesWeakPullbacks`, `ultrafilterFunctor_preservesWeakPullbacks`, `distFunctor_preservesWeakPullbacks`, `natValuedFunctor_preservesWeakPullbacks` |
| Example 2.5 | `tripleAtMostTwoFunctor_not_preservesWeakPullbacks`, `restrictedPowerset_two_preservesWeakPullbacks`, `restrictedPowerset_not_preservesWeakPullbacks`, `monotoneNeighbFunctor_not_preservesWeakPullbacks`, `finitaryMonotoneNeighb_not_preservesWeakPullbacks`, `neighbFunctor_not_preservesWeakPullbacks`, `finitaryNeighb_not_preservesWeakPullbacks`, `intValuedFunctor_not_preservesWeakPullbacks` |
| Example 2.6 | `barrRel_squareFunctor_iff`, `barrRel_powersetFunctor_iff`, `barrRel_distFunctor_iff` |
| Lemma 3.1 | `inv_graph_subset_mapRel_inv_of_injective`, `mapRel_inv_subset_inv_graph_of_surjective`, `RelExtension.ext_of_inj_surj_inv` |
| Lemma 3.2 | `RelExtension.isLocallyMonotone_tfae` |
| Theorem 3.3 | `exists_locallyMonotone_relExtension_iff`, `eq_barrExtension_of_isLocallyMonotone` |
| Corollary 3.4 | `eq_barrExtension_of_le_or_ge` |
| Remark 3.6 | `elementwiseKBounded_empty` |
| Example 3.7 | `constFunctor_isElementwiseKBounded_two`, `expFunctor_not_elementwiseKBounded_option_of_infinite`, `expFunctor_isElementwiseKBounded_option_of_finite`, `expFunctor_isElementwiseBounded`, `sumConstFunctor_isElementwiseKBounded_two`, `isElementwiseKBounded_two_of_preservesBinaryCoproducts`, `prodConstFunctor_preservesBinaryCoproducts`, `ultrafilterFunctor_preservesBinaryCoproducts`, `isElementwiseKBounded_of_isCardinalAccessible`, `isElementwiseBounded_of_isAccessible` |
| Proposition 3.8 | `exists_proper_subset_of_isElementwiseBounded`, `isElementwiseKBounded_of_preservesInverseImages`, `isElementwiseKBounded_of_preservesBinaryProducts` |
| Example 3.9 | `powersetFunctor_not_isElementwiseBounded`, `monotoneNeighbFunctor_not_isElementwiseBounded`, `neighbFunctor_not_isElementwiseBounded`, `filterFunctor_not_isElementwiseBounded` |
| Lemma 3.10 | `codiagFactorUnion_subset_graph` |
| Lemma 3.11 | `exists_surjection_codiagFactorUnion_eq_of_isElementwiseBounded`, `isElementwiseBounded_of_exists_surjection_codiagFactorUnion_eq` |
| Theorem 3.12 | `isLocallyMonotone_of_isElementwiseBounded`, `exists_relExtension_iff_of_isElementwiseBounded`, `eq_barrExtension_of_isElementwiseBounded`, `exists_kleisliLaw_iff_of_isElementwiseBounded`, `eq_powerLaw_of_isElementwiseBounded` |
| Corollary 3.13 | `exists_relExtension_iff_of_isAccessible_or_preservesBinaryCoproducts`, `eq_barrExtension_of_isAccessible_or_preservesBinaryCoproducts` |
| Corollary 3.14 | `monoidValuedFunctor_preservesWeakPullbacks_iff`, `monoidValuedFunctor_exists_relExtension_iff`, `monoidValuedFunctor_eq_barrExtension` |
| Proposition 4.1 | `kleisliLawOfMonadHom`, `relExtensionOfMonadHom`, `relExtensionOfMonadHom_mapRel` |
| Example 4.2 | `relExtensionOfMonadHom_terminal_eq_barr`, `powersetRelImageExtension_mapRel`, `filterBoxExtension_mapRel`, `monotoneNeighbBoxExtension_mapRel`, `monotoneNeighbDiamondExtension_mapRel`, `monotoneNeighbBoxExtension_ne_diamond`, `filterBoxExtension_ne_barrExtension` |
| Proposition 4.3 | `powerset_three_extensions_pairwise_ne`, `powerset_relExtension_classification`, `powerset_relExtension_equiv_fin3`, `powerset_kleisliLaw_classification`, `powerset_kleisliLaw_equiv_fin3` |

## Formalization Notes

Three minor boundary discrepancies in the examples and informal remarks of `arXiv:2602.13144v1` were
identified during formalization; in each case, the main theorems are unaffected, and both the
boundary counterexample and the sharp corrected statement are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Example 2.5(2) — restricted powerset functor $\mathcal{P}_2$**:
   The text states that $\mathcal{P}_n$ fails to preserve weak pullbacks for $1 < n < \omega$.
   For $n = 2$, however, $\mathcal{P}_2$ does preserve weak pullbacks, proved in
   `Papers.arxiv_2602_13144.restrictedPowerset_two_preservesWeakPullbacks`, and therefore admits
   a unique relational extension (`Papers.arxiv_2602_13144.restrictedPowerset_two_unique_relExtension`).
   The sharp threshold is $3 \le n$, proved in
   `Papers.arxiv_2602_13144.restrictedPowerset_not_preservesWeakPullbacks` and
   `Papers.arxiv_2602_13144.restrictedPowerset_no_relExtension`.
2. **Example 3.7(2) — exponentiable functor $(-)^S$ for infinite $S$**:
   The text states that for any nonempty set $S$, the functor $(-)^S$ is elementwise
   $(S + 1)$-bounded. When $S$ is infinite, $|S + 1| = |S|$, so a bijection $S \simeq S + 1$
   witnesses that $(-)^S$ is not elementwise $(S + 1)$-bounded; this is proved for $S = \mathbb{N}$
   in `Papers.arxiv_2602_13144.expFunctor_not_elementwiseKBounded_option_of_infinite`. The sharp
   finite statement ($S$ finite and nonempty implies $(-)^S$ is elementwise $(S + 1)$-bounded) is
   proved in `Papers.arxiv_2602_13144.expFunctor_isElementwiseKBounded_option_of_finite`, and
   unrestricted elementwise boundedness of $(-)^S$ for every set $S$ (using $\mathcal{P}(S) + 1$)
   is proved in `Papers.arxiv_2602_13144.expFunctor_isElementwiseBounded`.
3. **Informal summary remark following Corollary 3.14**:
   Following Corollary 3.14, the text remarks that all functors of Example 2.4 admit a unique
   extension while none of the finitary functors of Example 2.5 admits an extension. As Section 4
   clarifies, $\mathcal{P}$ and $\mathcal{F}$ from Example 2.4 are not elementwise bounded and
   admit multiple extensions (`Papers.arxiv_2602_13144.powerset_three_extensions_pairwise_ne`,
   `Papers.arxiv_2602_13144.filterBoxExtension_ne_barrExtension`), while the remaining functors
   of Example 2.4 (polynomial functors, $\mathcal{P}_\omega$, $\mathcal{U}$, $\mathcal{D}$, and
   $\mathbb{N}^{(-)}$) do admit a unique extension (`polynomialFunctor_unique_relExtension`,
   `finPowersetFunctor_unique_relExtension`, `ultrafilterFunctor_unique_relExtension`,
   `distFunctor_unique_relExtension`, `natValuedFunctor_unique_relExtension`). Likewise, among the
   finitary functors of Example 2.5, $\mathcal{P}_2$ admits a unique extension as noted in item 1
   above, while $(-)^3_2$, $\mathcal{P}_n$ ($n \ge 3$), $\mathcal{M}_\omega$, $\mathcal{N}_\omega$,
   and $\mathbb{Z}^{(-)}$ admit none (`tripleAtMostTwoFunctor_no_relExtension`,
   `restrictedPowerset_no_relExtension`, `finitaryMonotoneNeighb_no_relExtension`,
   `finitaryNeighb_no_relExtension`, `intValuedFunctor_no_relExtension`).
