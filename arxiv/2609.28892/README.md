# Formalization of `arXiv:2609.28892v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Trident Tableaux for Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux** by Hexuan Liu (`arXiv:2609.28892v1`).

All definitions, lemmas, theorems, corollaries, examples, and figure verifications in the paper are formalized and verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Trident Tableaux for Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux*
- **Author(s)**: Hexuan Liu
- **Copyright**: Copyright © 2026 Hexuan Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28892 (`arXiv:2609.28892v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

### Reusable Combinatorics Foundation (`PaperLib`)

- `PaperLib/Combinatorics/LatticePath/BalancedPath.lean`: `DyckStep`, `dyckHeight`, `negDownCount`, `IsDyckList`, `IsNegDyckList`, and balanced step lists (`BalancedStepList`).
- `PaperLib/Combinatorics/LatticePath/ChungFeller.lean`: `MountainStepSlice`, Chen's cyclic block-exchange bijection (`chenUpList`/`chenDownList`/`chenMountainStepEquiv`), and the Chung–Feller theorem (`card_mountainStepSlice`).

### Paper Modules (`Papers.arxiv_2609_28892`)

- `Papers/arxiv_2609_28892.lean`: Root module re-exporting all submodules below.
- `Papers/arxiv_2609_28892/Tableaux.lean`: `RowSymbol`, trident-shape tableaux `TridentShapeTableau` ($\mathcal{Y}_n$), trident tableaux `TridentTableau` ($\mathcal{A}_n$), row-word characterization, `trident_decomposition` (`lem:trident-decomposition`), three-part partition `TridentSub`, base case `aCount_two`, two-wall tableaux `TwoWallTableau` ($\mathcal{B}_n$), decreasing wall columns, balanced-word encoding, three-part partition `TwoWallSub`, and 0-based step indexing `nthPos`.
- `Papers/arxiv_2609_28892/ChungFellerCode.lean`: Equivalence between `TwoWallTableau n` and `BalancedStepList n`, exact counts $b_n^{(0)} = \binom{n}{2} C_n$, $b_n^{(1)} = (n - 1) C_n$, $b_n^{(2)} = C_n$, $b_n = \binom{n+1}{2} C_n$, `ChungFellerCode n` ($\mathcal{E}_n$), subclass-preserving equivalence `twoWallToCodeEquiv`, and verification of Figure 4 (`fig4TwoWall_spec`).
- `Papers/arxiv_2609_28892/GeneratingFunction.lean`: Closed-form sequence `tridentFormula`, formal power series (`PowerSeries ℚ`) and real-analytic (`HasSum` for $|z| < 1/4$) ordinary generating function $\sum_{n \ge 2} \binom{n}{2} C_{n-1} z^n = z^2 / (1 - 4z)^{3/2}$, Dyck-word gap equivalence `tridentShapeEquivDyckGap`, and exact formula $2 |\mathcal{Y}_n| = (2n + 1)\binom{2n}{n} - 4^n$ (`two_mul_card_tridentShapeTableau`).
- `Papers/arxiv_2609_28892/Insertion.lean`: Gap-insertion map `codeToTrident` ($\mathcal{E}_n \to \mathcal{A}_{n+1}$), preservation of the three-part partition (`subclass_codeToTrident`), and structural properties of inserted symbols.
- `Papers/arxiv_2609_28892/Bijection.lean`: Inverse deletion map `tridentToCode`, mutual inverse proofs (`codeToTridentEquiv`, `codeSubToTridentEquiv`), Main Bijection `mainBijection` and `mainBijectionSub` (`thm:main-bijection`), exact formula `aCount_eq` ($a_n = \binom{n}{2} C_{n-1}$), and generating function identities (`aCountOGF_eq_tridentOGF`, `aCountOGF_sq_mul_one_sub_four_X_cube`, `hasSum_aCount`).
- `Papers/arxiv_2609_28892/Examples.lean`: Explicit verifications of Figures 1, 2, 3, and 5 and Appendix Examples A.1, A.2, and A.3 across all three subclasses.
- `Papers/arxiv_2609_28892/NetworkDefs.lean`: `BinaryPhylogeneticNetwork`, `IsLeaf`, `IsTreeNode`, `IsRetNode`, `IsTreeChild`, `NetworkIso`, `OneRetTreeChild`, isomorphism classes `OneRetTreeChildClass` (`tcCount`), `HasTrident` / `HasTridentClass` (`trCount`), `IsFreeTreeNode`, `freeTreeNodes` ($m - 2$), `FreeEdgeChoice` ($2^{m-2}$), and free-edge subdivision `subdivideNetwork` ($N'$).
- `Papers/arxiv_2609_28892/NetworkRigidity.lean`: Tree-child network rigidity (`Subsingleton (NetworkIso N₁ N₂)`), `OneRetTreeChildChoiceClass m` ($2^{m-2}\,\mathrm{TC}_{m,1}$ and $2^{m-2}\,\mathrm{TR}_{m,1}$), and small-$m$ vanishing checks (`tcCount_eq_zero_of_lt_two`, `trCount_eq_zero_of_lt_three`).
- `Papers/arxiv_2609_28892/NetworkPathComponents.lean`: Path-component decomposition (`IsPathCompStart`, `compStart`, `compDepth`, `nextNonRet`, `compLeaf`) and inductive wave indexing (`compIndexEquiv`).
- `Papers/arxiv_2609_28892/NetworkEncoding.lean`: Collapsed reading word, `encodeLeafPerm`, `ReadVertex`, `readPosEquiv`, `encodeTableau`, `NetworkIso`-invariance, and quotient descent `encodeChoiceClass`.
- `Papers/arxiv_2609_28892/TridentNetwork.lean`: Equivalence between network trident containment and the tableau trident condition (`hasTrident_iff_isTridentTableau`, `lem:trident-network`) and free-edge choice independence (`isTridentTableau_encodeTableau_iff`).
- `Papers/arxiv_2609_28892/NetworkDecoding.lean` and `Papers/arxiv_2609_28892/NetworkDecodingProps.lean`: Inverse decoding construction `decodeNet` and `decodeFreeChoice`, isomorphism invariance, and right-inverse proof `encodeChoiceClass_decodeChoiceClass`.
- `Papers/arxiv_2609_28892/NetworkBijection.lean`: Left-inverse proof `decodeChoiceClass_encodeChoiceClass`, full correspondence `networkTableauEquiv` (`sec:network-tableau`), trident restriction `networkTridentEquiv`, and $2^{m-2}\,\mathrm{TC}_{m,1} = m!\,|\mathcal{Y}_{m-1}|$, $2^{m-2}\,\mathrm{TR}_{m,1} = m!\,a_{m-1}$.
- `Papers/arxiv_2609_28892/Asymptotics.lean`: Cardona–Zhang formula (`tcCount_eq`), exact trident-network count `trCount_eq` ($\mathrm{TR}_{m,1} = 3 \binom{m}{3} (2m - 5)!!$), $O(m^{-1/2})$ and $O(m^{-1})$ estimates, and limiting ratio `tendsto_trCount_div_tcCount` / `network_count` (`cor:network-count`: $\mathrm{TR}_{m,1}/\mathrm{TC}_{m,1} \to 1/8$).

## Main Mathematical Correspondence

- **Definitions 1 & 2 (§1)**: `TridentShapeTableau`, `TridentTableau`, `TwoWallTableau`.
- **Ordinary generating function (§1)**: `aCountOGF_sq_mul_one_sub_four_X_cube`, `hasSum_aCount`.
- **Network–tableau correspondence (§2.1)**: `networkTableauEquiv`, `two_pow_mul_tcCount_eq_factorial_mul_card_tridentShape`.
- **Trident condition on networks (§2.2, Lemma `lem:trident-network`)**: `hasTrident_iff_isTridentTableau`, `isTridentTableau_encodeTableau_iff`, `networkTridentEquiv`, `two_pow_mul_trCount_eq_factorial_mul_aCount`.
- **Three-part decomposition (§3, Lemma `lem:trident-decomposition`)**: `trident_decomposition`, `TridentSub`, `aCount_eq_sum_aSubCount`, `aCount_two`.
- **Two-wall tableaux & Chung–Feller coding (§4)**: `twoWallToCodeEquiv`, `bSubCount_zero`, `bSubCount_one`, `bSubCount_two`, `bCount_eq`.
- **Main Bijection (§5.2, Theorem `thm:main-bijection`)**: `mainBijection`, `mainBijectionSub`, `aSubCount_zero`, `aSubCount_one`, `aSubCount_two`, `aCount_eq`.
- **Network Enumeration & Asymptotics (§5, Corollary `cor:network-count`)**: `tcCount_eq`, `trCount_eq`, `two_pow_mul_factorial_div_isBigO`, `tcCount_div_sub_one_isBigO`, `trCount_div_sub_one_div_eight_isBigO`, `trCount_div_tcCount_sub_one_div_eight_isBigO`, `tendsto_trCount_div_tcCount`, `network_count`.
- **Figures & Appendix Examples**: `fig1TridentOne`, `fig1TridentTwo`, `fig2TwoWallOne_bijection`, `fig2TwoWallTwo_bijection`, `fig3_spec`, `fig4TwoWall_spec`, `fig5_spec`, `appExample1_spec`, `appExample2_spec`, `appExample3_spec`.

## Formalization Notes

Formalization of *Trident Tableaux for Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux* by Hexuan Liu (`arXiv:2609.28892v1`).
