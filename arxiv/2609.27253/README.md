# Bounded Joins of Biclosed Sets (`arXiv:2609.27253v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Bounded joins of biclosed sets* by Yibo Gao, Yulin Peng, and Hanlin Xu (`arXiv:2609.27253v2`), inside `namespace Papers.arxiv_2609_27253`.

## Formalization Notes

- **Paper**: *Bounded joins of biclosed sets*, Yibo Gao, Yulin Peng, Hanlin Xu (`arXiv:2609.27253v2`, https://arxiv.org/abs/2609.27253)

None.

## Source & Attribution

- **Title**: *Bounded joins of biclosed sets*
- **Author(s)**: Yibo Gao, Yulin Peng, Hanlin Xu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.27253 (`arXiv:2609.27253v2`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, conjecture, proposition, lemma, theorem, corollary, remark, example, and diagram in `main.tex` (`arXiv:2609.27253v2`) is formalized on canonical `CoxeterSystem M W` carriers without finiteness hypotheses on the generating set `B` or group `W` unless explicitly stated in the paper.

The entire formalization depends solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external axioms. All cited Coxeter-group prerequisites — including Dyer's Proposition 11.6 ($\mathrm{cl}_2(E_+(u)) = D(u)$ in arbitrary rank), Lemma 11.5 (polyhedrality of $\mathrm{span}_{\mathbb{R}_{\ge 0}}(D(u))$), and Theorem 1.8(ii) in `PaperLib.GroupTheory.Coxeter.DyerClosure`, Dyer's Lemma 1.7 ($\mathrm{cl}_2(E_-(u)) = I(u)$ in `PaperLib.GroupTheory.Coxeter.ShortInversionClosure`), Dyer's Lemma 4.1(iv) on finite `2`-biclosed sets (`PaperLib.GroupTheory.Coxeter.RootBiclosed`), finite-dimensional cone separation (`TauCeti.Geometry.Convex.Cone.FiniteDuality`), Matsumoto's theorem on braid connectivity (`TauCeti.GroupTheory.Coxeter.Matsumoto`), the strong exchange, lifting, subword, and chain properties of Bruhat order, and the equivalence $|\Phi^+| < \infty \iff |W| < \infty$ (`PaperLib.GroupTheory.Coxeter.TitsCone`) — are proved unconditionally under standard Lean axioms.

## Module Map and Source Correspondence

| Module | Main Lean Declarations | Source Correspondence (`arXiv:2609.27253v2`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_27253/Defs.lean` | `BiclosedSets`, `IsBounded`, `ReachableStep`, `reachableSet`, `bruhatPreclosure`, `DyerBruhatPreclosureJoinConjecture`, `antiCarriers`, `carriers`, `IsGreatestAntiCarrier`, `IsLeastCarrier`, `LeftWeakCovBy`, `mem_carriers_inv_mul_iff`, `isLeastCarrier_of_bruhatCovBy_mul_reflection`, `isLeastCarrier_of_mem_carriers`, `leftWeakCovBy_mul_reflection_of_isLeastCarrier`, `parabolicSystem_reachableSet`, `parabolicSystem_bruhatPreclosure` | Section 1 (`conj:dyer`), Section 2, Subsection 3.1, Subsection 3.2 (`eq:carrier-cover`, `eq:carrier-inherit`, `eq:minicover`) |
| `Papers/arxiv_2609_27253/Closure.lean` | `exists_finite_parabolic_reduction`, `existsUnique_twoClosure_eq_rootInversions`, `twoClosure_eq_rootInversions_rightWeakLE`, `twoClosure_insert_coRootInversions_eq_of_isGreatestAntiCarrier`, `mem_of_isGreatestAntiCarrier`, `neg_geometricRepresentation_mem_of_isLeastCarrier`, `mem_union_rootInversions_of_isGreatestAntiCarrier`, `reachableSet_rootInversions_subset`, `bruhatIic_mul_inv_subset_reachableSet`, `bruhatIic_mul_inv_subset_reachableSet_of_isLeastCarrier` | Subsection 3.1 (`prop:closure`), Subsection 3.2 (`lem:mandatory`, `eq:avoidance`, and Remark 3.4), Subsection 3.3 (`lem:IWsubsetew`, `lem:easyreduct`, `cor:rootreduct`) |
| `Papers/arxiv_2609_27253/Selection.lean` | `braid_internal_leastCarrier_length_lt`, `exists_bruhatCovBy_and_isLeastCarrier` | Subsection 3.4 (`lem:braid`, `prop:rootselect`) |
| `Papers/arxiv_2609_27253/Main.lean` | `main_theorem`, `existsUnique_main_theorem`, `main_theorem_of_isBounded`, `reachableSet_rootInversions_eq`, `bruhatPreclosure_rootInversions_eq`, `exists_isLUB_bruhatPreclosure_iUnion`, `exists_isLUB_bruhatPreclosure_iUnion_of_finite_posGeometricRoots`, `dyerBruhatPreclosureJoinConjecture_of_finite_posGeometricRoots`, `bruhatPreclosure_union_rootInversions_eq_rightWeakBddSup`, `nonVacuity_main_and_joins_permThree` | Section 1 (`thm:main`, `eq:main`, `cor:joins`, `conj:dyer`) and Subsection 3.5 |
| `Papers/arxiv_2609_27253/Examples.lean` | `example_typeA2_carriers`, `affineA2Matrix`, `affineA2System`, `braid_of_matrix_eq_three` | Subsection 3.2 (Example 3.2 & `fig:carriers-a2`) and Section 1 (`ex:affine-a2-counterexample` system) |
| `Papers/arxiv_2609_27253/AffineCounterexample.lean` | `example_affineA2_counterexample`, `not_dyerBruhatPreclosureJoinConjecture_affineA2` | Section 1 (`ex:affine-a2-counterexample`, `fig:affine-a2-counterexample`, and disproof of `conj:dyer` in affine type $\widetilde{A}_2$) |
| `Papers/arxiv_2609_27253/AffineJoinExample.lean` | `example_affineA2_join` | Subsection 2.3 (`ex:affine-a2-join` & `fig:affine-a2-join`) |

Supporting general Coxeter-group prerequisites introduced in `PaperLib/GroupTheory/Coxeter/`:

- `PaperLib.GroupTheory.Coxeter.RootBiclosed`: `coRootInversions`, `upperComplementInversions`, `rightRootInversions`, `IsTwoClosed`, `IsTwoCoclosed`, `IsTwoBiclosed`, `twoClosure`, `parabolicRootEmb` compatibility, `isGreatest_antiCarriers_rightWeakInf`, and `isTwoBiclosed_iff_exists_rootInversions_of_finite`.
- `PaperLib.GroupTheory.Coxeter.ShortInversionClosure`: Dyer's short-inversion closure theorem `twoClosure_shortInversions_eq`, `twoClosure_eq_rootInversions_iff`, finiteness and separation properties of `upperComplementInversions`, strong-exchange right-weak preservation, and dihedral parabolic suffix inversion formulas.
- `PaperLib.GroupTheory.Coxeter.DyerClosure`: Dyer's upper-complement closure `twoClosure_upperComplementInversions_eq` and consequences (`fg_span_coRootInversions`, `twoClosure_eq_coRootInversions_iff_upperComplement`, `twoClosure_eq_coRootInversions_iff_rootCone_eq`, `twoClosure_coRootInversions_insert_of_isGreatest`, `twoClosure_coRootInversions_insert_eq`).
