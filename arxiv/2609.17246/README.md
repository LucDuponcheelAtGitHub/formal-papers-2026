# Improved Weighted Bounds for the Strong Maximal Function (`arXiv:2609.17246v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Improved weighted bounds for the strong maximal function*
- **Author(s)**: Sheldy Ombrosi, Guillermo Rey
- **Copyright**: Copyright © 2026 Sheldy Ombrosi, Guillermo Rey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17246 (`arXiv:2609.17246v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization covers all compiled definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2609.17246v1` (Sections 1–2) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2, Eq. `(P_2)` (Definition 1) | `Papers.arxiv_2609_17246.VariationalSelection` | `IsP2Family` |
| Section 2, Theorem 2.1 (Variational `(P_2)` selection) | `Papers.arxiv_2609_17246.VariationalSelection` | `p2_variational_selection` |
| Section 2, Corollary 2.2 (Weighted `(P_2)` selection) | `Papers.arxiv_2609_17246.WeightedSelection` | `p2_weighted_selection` |
| Section 2, Theorem 2.3, Eqs. (2.1)–(2.2) (Sparse pairwise intersections) | `Papers.arxiv_2609_17246.PairwiseIntersections` | `pairGoodPart_pairwiseDisjoint`, `biUnion_pairGoodPart_eq_rectShadow`, `volume_pairGoodPart_ge_quarter`, `inter_eq_biUnion_pairGoodPart`, `isEtaSparse_pairwiseIntersections` |
| Section 2, Lemma 2.4 (Interval mass lower bound) | `Papers.arxiv_2609_17246.IntervalMass` | `sum_intervalMass_rpow_ge`, `sum_chain_intervalMass_rpow_le` |
| Section 2, Dual sparse chain decomposition | `Papers.arxiv_2609_17246.DualSparseChain` | `orderInterval2`, `sum_orderInterval2_rpow_le`, `lintegral_rpow_sum_indicator_withDensity_dual_le` |
| Section 2, Theorem 2.5 (2D dyadic weak-type bound) | `Papers.arxiv_2609_17246.DyadicTwoDimWeak` | `rpow_mul_withDensity_rectShadow_le`, `rpow_mul_withDensity_lt_dyadicStrongMaximal_two_le`, `rpow_mul_withDensity_le_dyadicStrongMaximal_two_le`, `eLorentzNorm_dyadicStrongMaximal_two_le` |
| Section 2, Theorem 2.6 (2D dyadic strong-type bound) | `Papers.arxiv_2609_17246.DyadicTwoDimStrong` | `strongDyadicTwoDimExp`, `strongDyadicTwoDimConst`, `eLpNorm_dyadicStrongMaximal_two_le` |
| Section 2, Characteristic-independent 1D Buckley & iterated pair bounds | `Papers.arxiv_2609_17246.IteratedPairBounds` | `buckleyDyadicUpperBound1D`, `eLpNorm_dyadicMaximal1D_withDensity_le_const`, `iteratedPairStrongConst`, `eLpNorm_iteratedPairDyadicMaximal_withDensity_le` |
| Section 2, Corollary 2.7 (All-dimension dyadic strong-type bound) | `Papers.arxiv_2609_17246.AllDimsBounds` | `strongAllDimsExponent`, `eLpNorm_dyadicStrongMaximal_allDims_le` |
| Section 2, Corollary 2.8 (All-dimension dyadic weak-type bound) | `Papers.arxiv_2609_17246.AllDimsBounds` | `weakAllDimsExponent`, `rpow_mul_withDensity_lt_dyadicStrongMaximal_allDims_le`, `rpow_mul_withDensity_le_dyadicStrongMaximal_allDims_le`, `eLorentzNorm_dyadicStrongMaximal_allDims_le` |
| Section 1, Theorem 1.1 (Continuous strong-type bound) | `Papers.arxiv_2609_17246.MainTheorems` | `strongMainConst`, `eLpNorm_strongMaximal_withDensity_le` |
| Section 1, Theorem 1.2 (Continuous weak-type bound) | `Papers.arxiv_2609_17246.MainTheorems` | `weakMainConst`, `rpow_mul_withDensity_lt_strongMaximal_le`, `rpow_mul_withDensity_le_strongMaximal_le`, `eLorentzNorm_strongMaximal_withDensity_le` |
| Umbrella entrypoint | `Papers.arxiv_2609_17246` | Re-exports all paper modules |

## Supporting Mathematical Infrastructure

The shared foundational results used by this formalization reside in `PaperLib.Analysis.StrongMaximal`:

- `PaperLib.Analysis.StrongMaximal.DyadicGrid`: shifted dyadic grids, axis-parallel/dyadic rectangles, one-dimensional dyadic maximal function, dyadic and continuous strong maximal functions, and the $6^d$ shifted-grid domination theorem.
- `PaperLib.Analysis.StrongMaximal.Marcinkiewicz`: Marcinkiewicz $L^{p,\infty} \to L^p$ interpolation on $\sigma$-finite measure spaces.
- `PaperLib.Analysis.StrongMaximal.StrongWeight`: strong Muckenhoupt $A_p^*$ weights, dyadic $A_p^d$ weights, and Buckley's sharp one-dimensional weighted bound.
- `PaperLib.Analysis.StrongMaximal.SliceReverseHolder`: Fubini slice preservation of $A_p^d$ weights and left-open self-improvement ($A_p^d$ implies $A_r^d$ for $r < p$).
- `PaperLib.Analysis.StrongMaximal.BlockTransfer`: product coordinate splittings and domination of the $d$-dimensional dyadic strong maximal function by iterated two-dimensional coordinate-pair maximal functions.
- `PaperLib.Analysis.StrongMaximal.SliceTransfer`: weighted slice-transfer inequalities for coordinate-pair maximal functions and transference from dyadic to continuous strong maximal bounds.
