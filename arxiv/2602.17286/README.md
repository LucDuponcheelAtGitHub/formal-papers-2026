# Comparing Numbers of Diagonal Subsemigroups and Congruences for Semigroups

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Callum Barber and Nik Ruškuc, *Comparing Numbers of Diagonal Subsemigroups and Congruences for Semigroups* (`arXiv:2602.17286`).

## Formalization Notes

- **Paper**: Callum Barber, Nik Ruškuc, *Comparing Numbers of Diagonal Subsemigroups and Congruences for Semigroups* (`arXiv:2602.17286`)
- **Compiled source**: `Ratio.tex`

None.

## Source & Attribution

- **Title**: *Comparing Numbers of Diagonal Subsemigroups and Congruences for Semigroups*
- **Author(s)**: Callum Barber, Nik Ruškuc
- **Copyright**: Copyright © 2026 Callum Barber, Nik Ruškuc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.17286 (`arXiv:2602.17286v2`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

### Paper Modules (`Papers/arxiv_2602_17286/`)

- [`Papers/arxiv_2602_17286.lean`](Papers/arxiv_2602_17286/): top-level import module exporting all paper modules.
- [`Basic.lean`](Papers/arxiv_2602_17286/Basic.lean): `DiagSubsemigroup`, `IsDSC`, `dscCoeff`, periodic groups are DSC, `Multiplicative ℤ` is not DSC, and Theorem 1.1 (`isDSC_iff_isGroupSemigroup`, `dscCoeff_eq_one_iff_isGroupSemigroup`).
- [`ReesDiag.lean`](Papers/arxiv_2602_17286/ReesDiag.lean): `LinkedReflTriple`, inversion closure on $\mathcal{H}$-classes (`reesMatrix_inv_rel_of_diagSubsemigroup`), extraction and reconstruction of linked reflexive triples, and Theorem 2.7 (`diagSubsemigroupEquivLinkedReflTriple`).
- [`ReesCoeff.lean`](Papers/arxiv_2602_17286/ReesCoeff.lean): linked row/column factorizations, sum-of-products formula for $\chi(\mathcal{M}[G; I, \Lambda; P])$, rectangular band DSC coefficient and canonical projection, size-$1$ index-set remark, mediant and Bell-number ratio inequalities, and the bounds part of Theorem 3.4 (`reesMatrix_dscCoeff_bounds`).
- [`ReesRealize.lean`](Papers/arxiv_2602_17286/ReesRealize.lean): cyclic prime-power Rees matrix construction (`exists_reesMatrix_dscCoeff_eq_ratio`), rational realizability for fixed index sets of size $> 1$ (`exists_reesMatrix_dscCoeff_eq`, second part of Theorem 3.4), and Theorem 1.2 (`exists_finite_semigroup_dscCoeff_eq`).
- [`Clifford.lean`](Papers/arxiv_2602_17286/Clifford.lean): `CliffordDiagPair`, Lemma 4.1 (`CliffordDiagPair.toDiagSubsemigroup`, `CliffordDiagPair.toDiagSubsemigroup_injective`, `cliffordCongruencePair_toDiagSubsemigroup_injective`), cardinality bounds and Theorem 4.2 (`dscCoeff_strongSemilattice_bounds`), canonical projection onto `InfSemigroup Y`, and the $G^1$ construction witnessing diagonal subsemigroups outside the $\rho_{N,\tau}$ family and strict inequality $\chi(G^1) < \chi(Y)$ (`adjoinOneDiagSubsemigroup_ne_toDiagSubsemigroup`, `dscCoeff_adjoinOneBundle_lt`, `exists_finite_clifford_dscCoeff_lt`).

### Supporting `PaperLib` Modules

- `PaperLib.Combinatorics.Enumerative.SetoidBell`: cardinality of equivalence relations (`Setoid.card_eq_bell`), refined setoids (`Setoid.card_le_eq_prod_bell`), reflexive relations, and Bell-number bounds (`Nat.bell_le_two_pow_half`, `Nat.bell_lt_two_pow_sub`).
- `PaperLib.GroupTheory.Semigroup.ReesMatrixCongruence`: Rees matrix semigroups (`Semigroup.ReesMatrix`), $\mathcal{H}$-class group isomorphism, extracts and extract identities, linked equivalence triples, and Preston's congruence classification (`Semigroup.ReesMatrix.conEquivLinkedEquivTriple`).
- `PaperLib.GroupTheory.Semigroup.CliffordCongruence`: Clifford kernels, Clifford relations, congruence pairs, and the Scheiblich–Petrich–Howie classification of congruences on strong semilattices of groups (`Semigroup.StrongSemilattice.conEquivCliffordCongruencePair`).

## Source Correspondence

| Paper Item (`Ratio.tex`) | Lean Declaration (`Papers.arxiv_2602_17286` / `PaperLib`) |
| --- | --- |
| Theorem 1.1 | `isDSC_iff_isGroupSemigroup`, `dscCoeff_eq_one_iff_isGroupSemigroup` |
| Periodic groups DSC / $\mathbb{Z}$ not DSC | `isDSC_of_isPeriodic_group`, `not_isDSC_multiplicative_int` |
| Theorem 1.2 | `exists_finite_semigroup_dscCoeff_eq` |
| Theorem 2.1 | `Semigroup.ReesMatrix.conEquivLinkedEquivTriple` |
| Lemma 2.2 | `reesMatrix_inv_rel_of_diagSubsemigroup` |
| Lemma 2.3 (triple extraction) | `linkedReflTripleOfDiag` |
| Lemma 2.4 | `diagSubsemigroupOfLinkedReflTriple` |
| Lemmas 2.5–2.6 (roundtrip identities) | `linkedReflTripleOfDiag_diagSubsemigroupOfLinkedReflTriple`, `diagSubsemigroupOfLinkedReflTriple_linkedReflTripleOfDiag` |
| Theorem 2.7 | `diagSubsemigroupEquivLinkedReflTriple` |
| Lemma 3.1 | `Semigroup.ReesMatrix.extract_self_row`, `extract_self_col`, `extract_mem_normal_symm`, `extract_mem_normal_chain_row`, `extract_mem_normal_chain_col` |
| Lemma 3.2 | `isLinked_iff_left_and_right` |
| Lemma 3.3 | `isLinked_eqvGen_sSup_left`, `isLinked_eqvGen_sSup_right` |
| Theorem 3.4 | `reesMatrix_dscCoeff_bounds`, `exists_reesMatrix_dscCoeff_eq` |
| Remark 3.5 | `dscCoeff_reesMatrix_of_card_row_eq_one`, `dscCoeff_reesMatrix_of_card_col_eq_one` |
| Lemma 3.6 | `div_le_sum_div_sum` |
| Lemma 3.7 | `bell_ratio_le_prod` |
| Lemma 4.1 | `CliffordDiagPair.toDiagSubsemigroup`, `CliffordDiagPair.toDiagSubsemigroup_injective`, `cliffordCongruencePair_toDiagSubsemigroup_injective` |
| $G^1$ non-$\rho_{N,\tau}$ example & strictness | `adjoinOneDiagSubsemigroup_ne_toDiagSubsemigroup`, `dscCoeff_adjoinOneBundle_lt`, `exists_finite_clifford_dscCoeff_lt` |
| Theorem 4.2 | `dscCoeff_strongSemilattice_bounds` |
