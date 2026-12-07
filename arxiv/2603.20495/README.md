# Central Products of Cayley–Dickson Loops

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Central Products of Cayley-Dickson Loops*
- **Author(s)**: Adam Chapman, Ilan Levin
- **Copyright**: Copyright © 2026 Adam Chapman, Ilan Levin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.20495 (`arXiv:2603.20495v3`); DOI: https://doi.org/10.46298/jonas.17802; JoNAS - Journal of Non-Associative Structures, Volume 1 (2026), Issue 1 (June 29, 2026), No. 7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every compiled definition,
proposition, theorem, corollary, remark, and example in `jonas18583.tex`
(`arXiv:2603.20495v3`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

All declarations live in `namespace Papers.arxiv_2603_20495` and are built on the canonical
`TauCeti.CayleyDickson.Tower` / `PaperLib.Algebra.CayleyDickson.Basis` and
`PaperLib.Algebra.Loop.{Basic, InnerMapping, MoufangAssociativity}` (`Quasigroup`, `Loop`,
`Loop.center`, `Loop.innerMappingGroup`, `Loop.IsNormalSubloop`, `Loop.Quotient`, `Loop.IsSubloop`,
`Loop.subloopClosure`, `Loop.IsSubloop.groupOfMulAssoc`, `Loop.IsDiassociativeLoop`,
`Loop.IsMoufang`, `Loop.IsCommutative`) carriers.

## Module Map

- [`Papers/arxiv_2603_20495.lean`](Papers/arxiv_2603_20495/): top-level export module.
- [`Defs.lean`](Papers/arxiv_2603_20495/Defs.lean): loop center laws and normality (`mem_center_iff_laws`,
  `isSubloop_center`, `isNormalSubloop_iff_exists_ker`, `isNormalSubloop_iff_image_eq`,
  `isNormalSubloop_of_subset_center'`), loop commutants (`commutant`), loop commutators
  (`loopCommutator`, `existsUnique_loopCommutator`), commutativity degree (`commutativityDegree`),
  `n`-fold Cayley–Dickson loops (`CayleyDicksonLoop`), injective multiplicative embedding
  (`CayleyDicksonLoop.toTower`) into `TauCeti.CayleyDickson.Tower`, subloop generation by `Z` and
  `ℓ_1, …, ℓ_n` (`CayleyDicksonLoop.subloopClosure_scalars_union_generators`), and surjective
  homomorphism `D_i →* (ℤ/2ℤ)^n` sending `ℓ_k ↦ e_k` with kernel `Z`
  (`CayleyDicksonLoop.projBitVec`, `CayleyDicksonLoop.quotientZMulEquivBitVec`).
- [`LoopCentralProduct.lean`](Papers/arxiv_2603_20495/LoopCentralProduct.lean): general central product `L_1 ∗ L_2` of
  arbitrary loops sharing isomorphic central subloops (`LoopCentralProduct`), factor embeddings
  (`LoopCentralProduct.inl`, `LoopCentralProduct.inr`), and center identification
  `Z(L_1 ∗ L_2) = {(z, 1) | z ∈ Z}` (`LoopCentralProduct.center_loopCentralProduct_eq`).
- [`CentralProduct.lean`](Papers/arxiv_2603_20495/CentralProduct.lean): central products `D_1 ∗ ⋯ ∗ D_m` of `n`-fold
  Cayley–Dickson loops (`CentralProduct`), multiplicative isomorphism with the central quotient
  `(D_1 × ⋯ × D_m) / {(z_1, …, z_m) ∈ Z^m | ∏ z_r = 1}` (`CentralProduct.quotientMulEquiv`),
  factor embeddings (`CentralProduct.factorEmbed`), surjective homomorphism
  `A →* (ℤ/2ℤ)^{mn}` (`CentralProduct.projBitVec`) and quotient isomorphism
  `A / Z ≃* (ℤ/2ℤ)^{mn}` (`CentralProduct.quotientZMulEquivBitVec`), distinct-factor
  commutativity/associativity (`CentralProduct.factorEmbed_mul_comm_of_ne`,
  `CentralProduct.mul_assoc_of_disjoint_support`), and well-defined element rank
  (`CentralProduct.rank`, `CentralProduct.rank_unique_of_prod`,
  `CentralProduct.rank_eq_iff_exists_strictMono_prod`).
- [`Diassociativity.lean`](Papers/arxiv_2603_20495/Diassociativity.lean): basis commutator parity (`idxAnticomm`,
  `loopMulCoeff_comm_sign`), alternativity (`loopMulCoeff_assoc_of_two_gen`), and
  di-associativity (`diassociative_cayleyDicksonLoop`, `isDiassociativeLoop_cayleyDicksonLoop`,
  `diassociative_centralProduct`, `isDiassociativeLoop_centralProduct`).
- [`TensorEmbedding.lean`](Papers/arxiv_2603_20495/TensorEmbedding.lean): componentwise bilinear algebra multiplication
  on `A_1 ⊗_F ⋯ ⊗_F A_m` (`CentralProduct.tensorMulBilin`), injective multiplicative embedding
  `D_1 ∗ ⋯ ∗ D_m → A_1 ⊗_F ⋯ ⊗_F A_m` (`CentralProduct.toPiTensorProduct`,
  `CentralProduct.toPiTensorProduct_mul`, `CentralProduct.toPiTensorProduct_injective`), and
  subloop generation by `Z` and the factor generators
  (`CentralProduct.subloopClosure_center_union_generators`).
- [`Commutators.lean`](Papers/arxiv_2603_20495/Commutators.lean): commutator dichotomy `[x, y] ∈ {1, -1}`
  (`CentralProduct.loopCommutator_eq_one_or_negOne`), Proposition 3.1
  (`CentralProduct.card_commutantQuot_of_mem_factorSet_sdiff_centerSet`), Theorem 3.2
  (`CentralProduct.card_commutantQuot_div_eq_of_rank`), Equation `(♣)`
  (`CentralProduct.card_rank_eq`), general commutativity degree formula
  (`CentralProduct.commutativityDegree_centralProduct_eq`), Corollary 3.3
  (`CentralProduct.commutativityDegree_centralProduct_two`), Corollary 3.4
  (`isDiassociativeLoop_KLoop`, `not_isCommutative_KLoop`, `tendsto_commutativityDegree_KLoop_one`,
  `exists_noncommutative_loop_seq_tendsto_commutativityDegree_one`), and Remark 3.5
  (`CentralProduct.tendsto_commutativityDegree_centralProduct_atTop`).
- [`Isomorphism.lean`](Papers/arxiv_2603_20495/Isomorphism.lean): center identification
  (`CayleyDicksonLoop.center_eq_scalarSet`, `CentralProduct.center_eq_centerSet`), isomorphism
  between `CentralProduct F 2 n Z hneg γ` and `LoopCentralProduct`
  (`CentralProduct.centralProduct_two_mulEquiv_loopCentralProduct`), rank preservation under loop
  isomorphisms for `n ≥ 3` (`CentralProduct.rank_map_eq`), Theorem 3.6
  (`CentralProduct.exists_perm_factor_mulEquiv`), and concrete `O_16 ∗ O_16` witness
  (`nonvacuity_centralProduct_octonions`).
- [`QuaternionSharpness.lean`](Papers/arxiv_2603_20495/QuaternionSharpness.lean): `n = 2` sharpness witness showing
  `Q_8 ≇ (1, -1)_Z` (`isEmpty_quaternionLoop_mulEquiv_dihedral`) while
  `Q_8 ∗ Q_8 ≅ (1, -1)_Z ∗ (1, -1)_Z` (`nonempty_quaternion_centralProduct_mulEquiv_dihedral`).
- [`AssociativityDegree.lean`](Papers/arxiv_2603_20495/AssociativityDegree.lean): associativity degree (`IsAssocTriple`,
  `groupOfIsAssocTriple`, `isAssocTriple_iff_associates_of_isMoufang`, `associativityDegree`),
  Theorem 4.1 (`associativityDegree_cayleyDicksonLoop`, `associativityDegree_standardCDLoop`),
  evaluations for `n = 2, 3` (`associativityDegree_standardCDLoop_two`,
  `associativityDegree_standardCDLoop_three`), and concrete non-vacuity witnesses
  (`nonvacuity_quaternionLoop`, `nonvacuity_octonionLoop`).

## Main Results Correspondence

| Paper Reference (`jonas18583.tex`) | Lean Declaration (`Papers.arxiv_2603_20495`) |
| :--- | :--- |
| §2 (L41–45) Loops, center `Z(L)` subloop, normal subloops (`ker` vs `Inn(L)`), central subgroups | `mem_center_iff_laws`, `isSubloop_center`, `isNormalSubloop_iff_exists_ker`, `isNormalSubloop_iff_image_eq`, `isNormalSubloop_of_subset_center'` |
| §2 (L47) Cayley–Dickson loops, general & CD central product, center `{(z, 1)}`, tensor subloop, di-associativity | `CayleyDicksonLoop`, `CayleyDicksonLoop.toTower`, `LoopCentralProduct`, `LoopCentralProduct.center_loopCentralProduct_eq`, `CentralProduct`, `CentralProduct.quotientMulEquiv`, `CentralProduct.centralProduct_two_mulEquiv_loopCentralProduct`, `CentralProduct.toPiTensorProduct`, `CentralProduct.subloopClosure_center_union_generators`, `isDiassociativeLoop_cayleyDicksonLoop`, `isDiassociativeLoop_centralProduct` |
| §2 (L49) `n = 2` sharpness: `Q_8 ∗ Q_8 ≅ (1, -1)_Z ∗ (1, -1)_Z`, `Q_8 ≇ (1, -1)_Z` | `isEmpty_quaternionLoop_mulEquiv_dihedral`, `nonempty_quaternion_centralProduct_mulEquiv_dihedral` |
| §3 (L58–60) Commutant, commutator in `{±1}`, `D_i / Z ≃* (ℤ/2ℤ)^n`, `A / Z ≃* (ℤ/2ℤ)^{mn}` | `commutant`, `loopCommutator`, `existsUnique_loopCommutator`, `CentralProduct.loopCommutator_eq_one_or_negOne`, `CayleyDicksonLoop.quotientZMulEquivBitVec`, `CentralProduct.projBitVec`, `CentralProduct.quotientZMulEquivBitVec` |
| §3 (L64–70) Proposition 3.1 | `CentralProduct.card_commutantQuot_of_mem_factorSet_sdiff_centerSet` |
| §3 (L72–78) Rank definition, well-definedness, and factorization | `CentralProduct.rank`, `CentralProduct.rank_unique_of_prod`, `CentralProduct.rank_eq_zero_iff`, `CentralProduct.rank_eq_one_iff`, `CentralProduct.rank_eq_iff_exists_strictMono_prod` |
| §3 (L80–101) Theorem 3.2 | `CentralProduct.card_commutantQuot_div_eq_of_rank` |
| §3 (L103–106) Equation `(♣)` | `CentralProduct.card_rank_eq` |
| §3 (L108–127) Corollary 3.3 | `CentralProduct.commutativityDegree_centralProduct_two` |
| §3 (L129–135) Corollary 3.4 | `isDiassociativeLoop_KLoop`, `not_isCommutative_KLoop`, `tendsto_commutativityDegree_KLoop_one`, `exists_noncommutative_loop_seq_tendsto_commutativityDegree_one` |
| §3 (L139–141) Remark 3.5 (`n ≥ 2`) | `CentralProduct.tendsto_commutativityDegree_centralProduct_atTop` |
| §3 (L145–151) Theorem 3.6 (`n ≥ 3`) | `CentralProduct.exists_perm_factor_mulEquiv` |
| §4 (L155–168) Associativity degree, Moufang equivalence, Theorem 4.1 | `IsAssocTriple`, `groupOfIsAssocTriple`, `isAssocTriple_iff_associates_of_isMoufang`, `associativityDegree`, `associativityDegree_cayleyDicksonLoop`, `associativityDegree_standardCDLoop` |
| §4 (L170) Examples `n = 2, 3` | `associativityDegree_standardCDLoop_two`, `associativityDegree_standardCDLoop_three` |

## Formalization Notes

None.

Source: Adam Chapman and Ilan Levin, *Central Products of Cayley-Dickson Loops*
(*Journal of Non-Associative Structures* 1(1), 2026, No. 7, DOI: 10.46298/jonas.17802;
`arXiv:2603.20495v3`, `jonas18583.tex`).
