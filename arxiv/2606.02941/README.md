# Formalization of *On Local Finiteness of Modal K4 Algebras* (`arXiv:2606.02941`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers below refer to the compiled LaTeX source `main__3_.tex` of Gabriel Agnew, *On Local Finiteness of Modal K4 Algebras* (`arXiv:2606.02941`).

### 1. Proposition 3.6 omits the transitivity ($K4$) hypothesis

- **Source location**: `main__3_.tex`, Proposition 3.6 (line 342) and its proof (line 353).
- **Compiled source text**: Proposition 3.6 states:
  > *"The complex modal algebra of a Kripke frame with an infinite descending $\Diamond$-tower is not locally finite."*
  In the proof (line 353), letting $\mathcal{O}_1 = \bigcup_{j \text{ odd}} T_j$ and $\mathcal{E}_1 = \bigcup_{j \text{ even}} T_j$, the text writes:
  > *"By condition (ii) in the definition of $\Diamond$-towers, we see that $\Diamond \mathcal{E}_1 \cap \mathcal{O}_1 = \bigcup_{j \ge 3,\ j \text{ odd}} T_j$."*
- **Nature of the discrepancy**: Condition (ii) of Definition 3.3 (line 207) only guarantees $T_i \cap \Diamond T_{i+1} = \emptyset$ for all $i \ge 1$. On a general (non-transitive) Kripke frame, this does not rule out $T_1 \cap \Diamond T_{2m} \ne \emptyset$ for $m \ge 2$ (nor $T_{2k-1} \cap \Diamond T_{2m} \ne \emptyset$ for $m > k$), so $\Diamond \mathcal{E}_1 \cap \mathcal{O}_1$ need not peel away only $T_1$. Under transitivity of the accessibility relation (the $K4$ axiom $\Diamond\Diamond a \le \Diamond a$), Condition (ii) extends to $T_i \cap \Diamond T_j = \emptyset$ for all $i < j$ (`IsDiamondTower.disjoint_diamond_of_lt`), under which the peeling argument goes through verbatim (even in any $\sigma$-complete $K4$ modal algebra).
- **Compiling Lean counterexample** (`Papers/arxiv_2606_02941/ComplexClassification.lean`):
  Consider $(\mathbb{N}, R)$ with accessibility relation `skipPredRel x y := x + 1 ≠ y`.
  - `not_isTrans_skipPredRel`: shows `skipPredRel` is not transitive (`skipPredRel 0 2` and `skipPredRel 2 1`, while `¬ skipPredRel 0 1`).
  - `counterexample_prop_3_6_nonTransitive`: proves that `ComplexAlgebra skipPredRel` contains an infinite descending $\Diamond$-tower (the singletons $T_n = \{n\}$ satisfy $T_{n+1} \subseteq \Diamond T_n$ since $n + 2 \ne n$, and $T_n \cap \Diamond T_{n+1} = \emptyset$ since $\neg\,(n + 1 \ne n + 1)$), yet `(ℕ, skipPredRel)` is tunable (every cofinite subset of $\ge 2$ elements has $\Diamond B = \mathbb{N}$) and therefore `ComplexAlgebra skipPredRel` is locally finite.
- **Repaired formalization** (`Papers/arxiv_2606_02941/ComplexClassification.lean`):
  - `not_isLocallyFinite_of_isK4_of_hasInfiniteDiamondTower_of_isSigmaComplete`: proves non-local-finiteness for any $\sigma$-complete $K4$ modal algebra containing an infinite descending $\Diamond$-tower.
  - `not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower` (with `[IsTrans X R]`) and `not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower_of_isK4` (with `[IsK4 (ComplexAlgebra R)]`): establish Proposition 3.6 under the intended $K4$/transitivity assumption.
- **Impact on Corollary 3.7**: Corollary 3.7 (line 371) explicitly assumes a complex modal $K4$ algebra and holds as stated (`isLocallyFinite_complexAlgebra_iff_not_hasInfiniteDiamondTower`, `isLocallyFinite_complexAlgebra_iff_not_hasInfiniteDiamondTower_of_isK4`).

## Source & Attribution

- **Title**: *On Local Finiteness of Modal K4 Algebras*
- **Author(s)**: Gabriel Agnew
- **Copyright**: Copyright © 2026 Gabriel Agnew (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02941 (`arXiv:2606.02941v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers every definition, lemma, proposition, theorem, corollary, and remark in `main__3_.tex` (`arXiv:2606.02941`).

- **Discrepancy noted and repaired**: Proposition 3.6 in the preprint omits transitivity of the Kripke frame (the $K4$ axiom). The formalization provides a compiling counterexample on a non-transitive Kripke frame (`counterexample_prop_3_6_nonTransitive`) and proves the amended theorem for transitive Kripke frames and $\sigma$-complete $K4$ modal algebras (`not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower`, `not_isLocallyFinite_of_isK4_of_hasInfiniteDiamondTower_of_isSigmaComplete`). See `## Formalization Notes`.

## Module Overview & Source Mapping

General-frame and modal-subalgebra foundations live in [`Papers/arxiv_2606_02941/Prerequisites/Logic/NonClassical/GeneralFrame.lean`](Papers/arxiv_2606_02941/Prerequisites/Logic/NonClassical/GeneralFrame.lean); all paper-specific constructions and proofs live inside `namespace Papers.arxiv_2606_02941` and are re-exported by [`Papers/arxiv_2606_02941.lean`](Papers/arxiv_2606_02941/).

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 General frames, $R$-tuned partitions, Def. 2.1 | `Papers.arxiv_2606_02941.Prerequisites.Logic.NonClassical.GeneralFrame` | `KripkeFrame.GeneralFrame`, `ModalAlgebra.stoneGeneralFrameEquiv`, `KripkeFrame.IsSetPartition`, `KripkeFrame.IsRTuned`, `KripkeFrame.GeneralFrame.IsTunable`, `KripkeFrame.IsTunable` |
| §2 Prop. 2.2 & FMP quotient bridge | `Papers.arxiv_2606_02941.Prerequisites.Logic.NonClassical.GeneralFrame` | `KripkeFrame.GeneralFrame.isLocallyFinite_iff_isTunable`, `KripkeFrame.isLocallyFinite_complexAlgebra_iff_isTunable`, `KripkeFrame.exists_finite_quotient_refuting_of_isTunable`, `ModalAlgebra.exists_finite_modalAlgebra_refuting_of_isLocallyFinite` |
| §3 Prop. 3.1 (Splitting partitions) | `Splitting.lean` | `splitPartition`, `restrictSplitPartition`, `splitPartition_finite_isSetPartition_refinement`, `restrictSplitPartition_properties` |
| §3 Prop. 3.2 (Relative tuning) | `Splitting.lean` | `IsRTunedWrt`, `exists_refinement_isRTunedWrt` |
| §3 Def. 3.3 (Infinite descending $\Diamond$-towers) | `Splitting.lean` | `IsDiamondTower`, `HasInfiniteDiamondTower`, `IsDiamondTower.le_diamond_of_lt`, `IsDiamondTower.disjoint_diamond_of_lt` |
| §3 Thm. 3.4 & Step $1/(n+1)$ inner claims | `DiamondTower.lean` | `stepCell`, `stepTop`, `stepTop_claims`, `isTunable_of_not_hasInfiniteDiamondTower`, `isLocallyFinite_of_not_hasInfiniteDiamondTower` |
| §3 Remark 3.5 (Finite–cofinite counterexample) | `ComplexClassification.lean` | `revNatRel`, `finiteCofiniteRevNat`, `isK4_and_hasInfiniteDiamondTower_and_isLocallyFinite_finiteCofiniteRevNat` |
| §3 Prop. 3.6 (Counterexample & amended theorem) | `ComplexClassification.lean` | `skipPredRel`, `not_isTrans_skipPredRel`, `counterexample_prop_3_6_nonTransitive`, `not_isLocallyFinite_of_isK4_of_hasInfiniteDiamondTower_of_isSigmaComplete`, `not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower`, `not_isLocallyFinite_complexAlgebra_of_hasInfiniteDiamondTower_of_isK4` |
| §3 Cor. 3.7 (Complex $K4$ classification) | `ComplexClassification.lean` | `isLocallyFinite_complexAlgebra_iff_not_hasInfiniteDiamondTower`, `isLocallyFinite_complexAlgebra_iff_not_hasInfiniteDiamondTower_of_isK4` |
| §3 Frame $D$, Def. 3.8, Lemmas 3.10–3.12 | `PosetRankTower.lean` | `DisjointUnionRel`, `FrameDPoint`, `frameDRel`, `IsDFree`, `IsFrameWellFounded`, `IsFrameNoetherian`, `HasFiniteHeight`, `posetLayer_iff_rank_eq`, `infinite_tower_inter_posetLayer_nonempty`, `not_isFrameWellFounded_or_not_isDFree_of_hasInfiniteDiamondTower` |
| §3 Lemmas 3.13–3.15 & Thm. 3.16 | `TransitiveClassification.lean` | `frameDTowerLayer`, `not_isTunable_frameDRel`, `not_isTunable_revNatRel`, `isFrameWellFounded_and_isDFree_iff_not_hasInfiniteDiamondTower_of_isPreorder`, `hasInfiniteDiamondTower_complexAlgebra_reflGen_iff`, `isLocallyFinite_complexAlgebra_iff_isFrameWellFounded_and_isDFree`, `isTunable_iff_isFrameWellFounded_and_isDFree` |
| §3 Cor. 3.17 (FMP for no infinite antichains / WQOs) | `Applications.lean` | `isDFree_of_forall_finite_isAntichain`, `wellQuasiOrdered_iff_isFrameWellFounded_and_no_infinite_antichain`, `fmp_of_class_isFrameWellFounded_isTrans_no_infinite_antichain`, `fmp_of_class_wellQuasiOrdered` |
| §3 Prop. 3.9 (Finite height characterization) | `Applications.lean` | `maximalLayer`, `hasFiniteHeight_iff_isFrameWellFounded_and_isFrameNoetherian_and_isDFree` |
| §3 Shapirovsky direct-product counterexample | `Applications.lean` | `ProdRel`, `prodRel_eq_relIso_disjointUnionRel`, `not_isTunable_prodRel_eq_nat_le`, `shapirovsky_prodRel_counterexample_nat` |
| §3 Prop. 3.18 (Finite products of ordinals) | `Applications.lean` | `PiRel`, `isLocallyFinite_complexAlgebra_piRel_ordinal_le`, `isLocallyFinite_complexAlgebra_piRel_ordinal_lt`, `isLocallyFinite_complexAlgebra_piRel_finTwo_omega0` |

## Building

```bash
lake build
```
