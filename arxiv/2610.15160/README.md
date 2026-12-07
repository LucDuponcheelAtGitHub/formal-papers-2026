# Zero-divisor graphs and zero-divisor real rank of $C^*$-algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ali Taghavi, *"Zero-divisor graphs and zero-divisor real rank of
$C^*$-algebras"* (`arXiv:2610.15160`), corresponding to
`Positive_Graph-ZDRR.tex`.

## Source & Attribution

- **Title**: *Zero-divisor graphs and zero-divisor real rank of $C^*$-algebras*
- **Author(s)**: Ali Taghavi
- **Copyright**: Copyright © 2026 Ali Taghavi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15160 (`arXiv:2610.15160v1`); arXiv math.OA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, theorems, and corollaries in
`Positive_Graph-ZDRR.tex` are formalized completely in
`namespace Papers.arxiv_2610_15160` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), including self-contained proofs of the auxiliary classification and topological
dimension results invoked in the paper (Type-I von Neumann factor classification
$M \simeq^* \mathcal{B}(K)$, the Brown--Pedersen identity $RR(C(X)) = \dim X$, Levy's compact
connected totally ordered almost-$P$-space $\beta\mathcal{L}$, and $\dim(L^n) = n$ for finite
powers of compact connected linearly ordered spaces).

## Module Map

- **`Papers/arxiv_2610_15160.lean`** — Umbrella module re-exporting all six leaf modules.
- **`Papers/arxiv_2610_15160/Defs.lean`** — Core definitions and basic properties from Sections 2
  and 3 (`IsZeroDivisor`, `IsPositiveZeroDivisor`, `PositiveZeroDivisor`, `posZeroDivisorGraph`,
  `posZeroDivisorGraphIso`, `IsNonZeroDivisor`, `HasZeroDivisorRealRankLE`, `zeroDivisorRealRank`,
  `HasRealRankLE`, `realRank`, `zeroDivisorRealRank_le_realRank`,
  `zeroDivisorRealRank_eq_zero_of_hasRealRankZero`,
  `zeroDivisorRealRank_vonNeumannAlgebra_eq_zero`,
  `isNonZeroDivisor_continuousMap_iff_interior_zeroSet_eq_empty`, Remark 3.3).
- **`Papers/arxiv_2610_15160/CalkinAndBounded.lean`** — Section 2 Hilbert-space and quotient
  lifting lemmas and the main diameter theorem:
  - Lemma 2.1: `exists_infiniteDimensional_orthogonal_closedSubspaces`
  - Lemma 2.2: `isPositiveZeroDivisor_calkinMk_starProjection`
  - Lemma 2.3: `quotient_posPart_negPart_lift`, `exists_nonneg_lift`,
    `exists_orthogonal_nonneg_lifts` (proved for arbitrary, possibly non-unital $C^*$-algebras)
  - Theorem 2.1: `ediam_posZeroDivisorGraph_calkinAlgebra`,
    `connected_posZeroDivisorGraph_calkinAlgebra`, `diam_posZeroDivisorGraph_calkinAlgebra`,
    `connected_posZeroDivisorGraph_clm_of_three_le_rank`,
    `diam_posZeroDivisorGraph_clm_of_three_le_rank`, `posZeroDivisorGraph_bounded_and_calkin`
- **`Papers/arxiv_2610_15160/MatTwoAndDiffuseFactors.lean`** — Section 2 results for
  $M_2(\mathbb{C})$ and diffuse (non-Type-I) von Neumann algebras:
  - Proposition 2.1: `exists_pos_smul_starProjection_of_posZeroDivisor_fin_two`,
    `posZeroDivisorGraph_clm_fin_two_adj_iff`, `posZeroDivisorGraph_clm_fin_two_reachable_iff`,
    `infinite_connectedComponent_posZeroDivisorGraph_clm_fin_two`,
    `not_connected_posZeroDivisorGraph_clm_fin_two`,
    `infinite_connectedComponent_posZeroDivisorGraph_cstarMatrix_two`,
    `not_connected_posZeroDivisorGraph_cstarMatrix_two`
  - Diffuse von Neumann algebras: `connected_posZeroDivisorGraph_of_isDiffuse`,
    `ediam_posZeroDivisorGraph_le_three_of_isDiffuse`,
    `diam_posZeroDivisorGraph_le_three_of_isDiffuse`
- **`Papers/arxiv_2610_15160/Factors.lean`** — Type-I factor classification and full
  Corollary 2.1 (, stated with both un-totalized extended diameter `ediam`
  and `ℕ`-valued `diam` bounds):
  - `exists_starAlgEquiv_clm_of_isFactor_typeI`
  - `connected_and_diam_le_three_of_no_minimal_projection`
  - `connected_and_diam_le_four_of_isFactor`
  - `posZeroDivisorGraph_factor`
  - `factor_hypotheses_nonvacuous_fin_three`
- **`Papers/arxiv_2610_15160/AlmostPAndRealRank.lean`** — Section 3 commutative $ZDRR$ results:
  - Proposition 3.1:
    `hasZeroDivisorRealRankLE_zero_continuousMap_of_separableSpace`,
    `zeroDivisorRealRank_continuousMap_eq_zero_of_separableSpace`
  - Brown--Pedersen formula (`[Nonempty X]` for `= \dim X`, since $\dim \emptyset = -1$):
    `hasRealRankLE_continuousMap_iff_hasCoveringDimLE`, `realRank_continuousMap_eq_coveringDim`
  - Theorem 3.1 (, with `ZDRR(C(X)) = RR(C(X))` unconditional and
    `= \dim X` for `[Nonempty X]`):
    `isNonZeroDivisor_continuousMap_iff_isUnit_of_isAlmostPSpace`,
    `zeroDivisorRealRank_continuousMap_eq_realRank_of_isAlmostPSpace`,
    `zeroDivisorRealRank_continuousMap_eq_coveringDim_of_isAlmostPSpace`,
    `zeroDivisorRealRank_eq_realRank_and_coveringDim_of_isAlmostPSpace`
  - Lemma 3.1: `isAlmostPSpace_prod`, `isAlmostPSpace_pi_fin`
- **`Papers/arxiv_2610_15160/LevyAndInterval.lean`** — Section 3.1 arbitrary finite values of
  $ZDRR$ and interval-product collapse:
  - Levy's space $X = \beta\mathcal{L}$: `LevySpace` with `CompactSpace`, `T2Space`,
    `ConnectedSpace`, `Nontrivial`, `Order.IsLinearContinuum`, and `TopologicalSpace.IsAlmostPSpace`
  - Finite powers of compact connected linearly ordered spaces: `coveringDim_pi_fin_eq`,
    `coveringDim_levySpace_pow`
  - Theorem 3.2 & Remark 3.1: `zeroDivisorRealRank_continuousMap_levySpace_pow`,
    `exists_commCStarAlgebra_zeroDivisorRealRank_eq`
  - Theorem 3.3:
    `hasZeroDivisorRealRankLE_zero_continuousMap_prod_unitInterval`,
    `zeroDivisorRealRank_continuousMap_prod_unitInterval_eq_zero`
  - Corollary 3.1:
    `zeroDivisorRealRank_and_realRank_levySpace_pow_prod_unitInterval`,
    `exists_compact_t2_zeroDivisorRealRank_eq_zero_and_le_realRank`

## Formalization Notes

None.
