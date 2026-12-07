# A Schur--Zassenhaus Theorem for Finite Skew Braces (`arXiv:2606.29295v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Damele, *A Schur--Zassenhaus Theorem for Finite Skew Braces* (`arXiv:2606.29295v2`, `2026-07-14`; compiled source `main__12_.tex`).

## Formalization Notes

Source: Marco Damele, *A Schur--Zassenhaus Theorem for Finite Skew Braces*, `arXiv:2606.29295v2` (`2026-07-14`), compiled file `main__12_.tex`.

None.

## Axioms

All proofs use standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the `PaperLib` megatheorem `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff` (the Classification of Finite Simple Groups order classification, from which `PaperLib` derives the Feit--Thompson Odd Order Theorem `Group.isSolvable_of_odd_natCard` explicitly cited in Section 2 of the source paper). The counterexample module (`Counterexample.lean`) uses only standard Lean axioms.

## Source & Attribution

- **Title**: *A Schur--Zassenhaus Theorem for Finite Skew Braces*
- **Author(s)**: Marco Damele
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.29295 (`arXiv:2606.29295v2`); arXiv math.GR (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`; see [`LICENSE`](LICENSE))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, Theorem A, the order-$12$ counterexample (Example 1), and Section 3 (supersoluble skew braces, Lemma 3.1, Definition 3.2, and Corollary 3.3) from `main__12_.tex` are formalized inside `namespace Papers.arxiv_2606_29295` on canonical `Mathlib` and `PaperLib` carriers (`SkewLeftBrace`, `PaperLib.SkewLeftBrace.Subbrace`, `PaperLib.SkewLeftBrace.Ideal`, `SkewLeftBrace.SemidirectGroup`, `Subgroup.IsHallPiSubgroup`, `Subgroup.IsTrifactorization`).

## Module Overview

| Module | Source Coverage | Key Declarations |
|---|---|---|
| [`GroupPiTheory.lean`](Papers/arxiv_2606_29295/GroupPiTheory.lean) | Section 2 (`lines 186–265`): $D_\pi$-property (Definition 2.1), Lemma 2.2, Theorem 2.3 | `HasDPiProperty`, `hasDPiProperty_iff_satisfiesPiSylow`, `hasDPiProperty_of_normal_isHallPiSubgroup_compl`, `exists_hallPiSubgroups_of_isTrifactorization`, `permFinThree_alternating_hasDPiProperty_witness` |
| [`Counterexample.lean`](Papers/arxiv_2606_29295/Counterexample.lean) | Section 2 Example 1 (`lines 378–445`): order-$12$ skew brace $S_3 \times C_2$ | `S3C2Brace`, `sylowTwoAddSubgroup`, `uniqueSylowTwoSubbrace`, `eq_uniqueSylowTwoSubbrace_of_isHallPiSubbrace`, `counterexampleSubbrace`, `exists_piSubbrace_not_le_hallPiSubbrace`, `exists_pSubbrace_not_le_sylowSubbrace` |
| [`MainTheorem.lean`](Papers/arxiv_2606_29295/MainTheorem.lean) | Section 1 (`lines 149–164`) & Section 2 (`lines 270–375`): ideal complements & Theorem A | `IdealIsComplement`, `idealIsComplement_iff_isComplement'`, `semidirectMap`, `semidirectQuotientHom`, `mainTheorem`, `s3C2Brace_alternatingIdeal_witness` |
| [`Supersoluble.lean`](Papers/arxiv_2606_29295/Supersoluble.lean) | Section 3 (`lines 447–534`): supersoluble skew braces, Lemma 3.1, Definition 3.2 (Lagrangian), Corollary 3.3 | `IsSupersoluble`, `IsSupersoluble.quotient`, `prime_natCard_of_isAtom`, `IsLagrangian`, `isLagrangian_of_isSupersoluble`, `s3C2Brace_supersoluble_lagrangian_witness` |
