# Miyazawa–Takagi (`arXiv:2605.30806v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sota Miyazawa and Taichiro Takagi, *"Novel energy preserving bijections between affine crystals for $U_q(\widehat{\mathfrak{sl}}_2)$ and integer partitions"* (`arXiv:2605.30806v1`).

## Source & Attribution

- **Title**: *Novel energy preserving bijections between affine crystals for $U_q(\widehat{\mathfrak{sl}}_2)$ and integer partitions*
- **Author(s)**: Sota Miyazawa, Taichiro Takagi
- **Copyright**: Copyright © 2026 Sota Miyazawa, Taichiro Takagi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.30806 (`arXiv:2605.30806v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Main Results

This package formalizes all sections, constructions, energy-preservation theorems, bijections, crystal component decompositions, and worked examples of `arXiv:2605.30806v1` inside `namespace Papers.arxiv_2605_30806`:

- **Section 1 (Introduction, branching functions, degree-4 components):**
  - Infinite Euler-product formal power series branching-function identities (`branchingSeries_zero_eq`, `branchingSeries_one_eq`, `branchingSeries_zero_mul_tprod_eq`, `branchingSeries_one_mul_tprod_eq`), generating series for `PSet`/`CSet`/`PSq`/`PRe` (`powerSeriesMk_card_PSet_zero`, `powerSeriesMk_card_PSet_one`, `powerSeriesMk_card_CSet_zero`, `powerSeriesMk_card_CSet_one`), and minimal excludant equinumerosities (`oddMex`, `evenMex`, `card_psq_eq_card_oddMex`, `card_pre_eq_card_evenMex`) in `Papers.arxiv_2605_30806`.
  - Complete verification of all five degree-4 $\mathfrak{sl}_2$ crystal components in $B(\Lambda_0)$ and their correspondence with partitions of $4$ (`witness_degree4_components`).
- **Section 2 (Kyoto path model, partition statistics, `sqrank` and `rerank`):**
  - Level-1 $U_q(\widehat{\mathfrak{sl}}_2)$ Kyoto path crystals `KyotoPath a` and `kyotoCrystal a` (`a ∈ {0, 1}`), affine crystal operators `f0`, `e0`, right energy $E_\to$ (`rightEnergy`), and left energy $E_\gets^{\Lambda_a}$ (`leftEnergy`), proved invariant along $\tilde{f}_1$-connected components (`leftEnergy_eq_of_connected`).
  - Durfee square/rectangle decomposition `durfeeRect`, `wing`, `legDiag`, `ofDurfeeRectDecomp`, rim-hook stripping bijection `psiEquiv`, partition decomposition `partitionDecompEquiv`, statistics `sqrank` ($f^{(0)}$) and `rerank` ($f^{(1)}$), partition sets `PSq n r` ($\mathscr{P}_{\mathrm{sq}}(n, r)$) and `PRe n r'` ($\mathscr{P}_{\mathrm{re}}(n, r')$), and Example 1 / Figure 2 (`witness_example_38`).
- **Section 3 (Restricted partitions $R_a(\lambda)$ and bit strings):**
  - Bijection `frobeniusBitEquiv` between `BoundedDiag` and `BalancedWord` preserving energy (`rightEnergy_diagToBitString`), relating path-walk minimum `pathWalkEps1` / $\varepsilon_1$ to `frobeniusRankGap` / $f^{(a)}(\lambda)$, and constructing $p'_{R_a}(\lambda)$ and $\tilde{f}_1$-highest strings $p_{R_a}(\lambda)$ (Figure 3 / `witness_example_R_a`).
- **Section 4 ($R_a(\lambda) \uplus D_a(\lambda)$ and the `01 ↦ 0011` embedding):**
  - Doubling map `doubleZeroOne` and crystal strict homomorphism `doubleZeroOneHom` satisfying $\tilde{e}_1(p_{R_a \uplus D_a}) = \cdots$, exact energy identity $E_\gets^{\Lambda_a} = E_\to + n(n+a)$ (`leftEnergy_ofWord_doubleZeroOne`), characterization `ZeroZeroOneOneProp`, and bijection `doubleZeroOneEquiv` via `collapseDoubleZeroOne` (Figure 4 / `witness_example_R_a_plus_D_a`).
- **Section 5 (Blocks, spots, strings, and insertion of blocks):**
  - Formalization of `01`-/`10`-spots (`isBlockSpot01`, `isBlockSpot10`, `spotsOfWord`), maximal strings (`IsString`, `stringsOfWord`), exact string left-energy formulas (`leftEnergyWord_zero_eq_sum_strings`, `leftEnergyWord_one_eq_sum_strings`), spot alternation and count (`spotsOfWord_alternates`, `spotsOfWord_length`).
  - Multi-spot block insertion `insertSpots` encoding $Q_a(\lambda)$ via `multOfQ` / `ofMultOfQ`, proved injective (`insertSpots_injective`), preserving $\tilde{f}_1$-highest property (`wordIsF1Highest_insertSpots`), and exactly preserving energy ($E_\gets^{\Lambda_a}(p(\lambda;\Lambda_a)) = |\lambda|$ via `leftEnergyWord_insertSpots` and `leftEnergy_encodePath`).
- **Section 6 (Inverse procedure and confluence of block removal):**
  - Classification of determinate, indeterminate, removable, and irremovable blocks (`isDeterminateBlock01`, `isIndeterminateBlock01`, `isRemovableBlock01`, `isDeterminateBlock10`, `isIndeterminateBlock10`, `isRemovableBlock10`), equivalence `noRemovable_iff_zeroZeroOneOneProp`, one-step insertion predecessor theorem `exists_insertSpots_add_one_of_removeBlockAt`, surjectivity `insertSpots_surj_on_canon`, uniqueness `insertSpots_unique`, leftmost removal `removeRemovableBlocks`, order-independence / confluence `eq_removeRemovableBlocks_of_isRemovableSeq`, and Figure 6 verification (`witness_example_removingBlocks`).
- **Section 7 (Summary bijections, component correspondence, alternative representatives, and spinons):**
  - Path bijections `partitionEquivF1Highest`, `psqEquivPSet : PSq n r ≃ PSet 0 n (2 * r + 1)`, `preEquivPSet : PRe n r' ≃ PSet 1 n (2 * r' + 2)`, connected-component bijections `psqEquivCSet` and `preEquivCSet`, and alternative-representative bijections `partitionEquivPWeightSet : YoungDiagram ≃ PWeightSet a` with `encodePath_eq_eIter_encodePathAlt` and Example 3 verification (`witness_example_lambda`).
  - Spinon representation (`§7.3`, both $a = 0$ and $a = 1$): spinon momenta and signs `spinonContent`, monotonicity and tie-breaking order `spinonContent_pairwise`, up/down spinon counts (`spinonContent_countP_true`, `spinonContent_countP_false`), spinon energy formulas `leftEnergy_eq_sum_spinons_zero` and `leftEnergy_eq_sum_spinons_one`, energy-preserving spinon bijection `spinonEquiv : PWeightSet a ≃ YoungDiagram` with `card_spinonEquiv`, and `witness_spinon_example`.

## Module Structure

- Umbrella export: `Papers.arxiv_2605_30806` (`Papers/arxiv-2605.30806.lean`)
- `Papers.arxiv_2605_30806.Energy` (`Papers/arxiv-2605.30806/Energy.lean`)
- `Papers.arxiv_2605_30806.PartitionStats` (`Papers/arxiv-2605.30806/PartitionStats.lean`)
- `Papers.arxiv_2605_30806.DoubleZeroOne` (`Papers/arxiv-2605.30806/DoubleZeroOne.lean`)
- `Papers.arxiv_2605_30806.FrobeniusBitString` (`Papers/arxiv-2605.30806/FrobeniusBitString.lean`)
- `Papers.arxiv_2605_30806.StringsAndSpotsBase` (`Papers/arxiv-2605.30806/StringsAndSpotsBase.lean`)
- `Papers.arxiv_2605_30806.StringsAndSpots` (`Papers/arxiv-2605.30806/StringsAndSpots.lean`)
- `Papers.arxiv_2605_30806.BlockInsertion` (`Papers/arxiv-2605.30806/BlockInsertion.lean`)
- `Papers.arxiv_2605_30806.BlockInsertionEnergy` (`Papers/arxiv-2605.30806/BlockInsertionEnergy.lean`)
- `Papers.arxiv_2605_30806.PathEncoding` (`Papers/arxiv-2605.30806/PathEncoding.lean`)
- `Papers.arxiv_2605_30806.BlockRemoval` (`Papers/arxiv-2605.30806/BlockRemoval.lean`)
- `Papers.arxiv_2605_30806.BlockRemovalConfluence` (`Papers/arxiv-2605.30806/BlockRemovalConfluence.lean`)
- `Papers.arxiv_2605_30806.BranchingSeries` (`Papers/arxiv-2605.30806/BranchingSeries.lean`)
- `Papers.arxiv_2605_30806.PathBijection` (`Papers/arxiv-2605.30806/PathBijection.lean`)
- `Papers.arxiv_2605_30806.SpinonBijection` (`Papers/arxiv-2605.30806/SpinonBijection.lean`)

## Formalization Notes

None.
