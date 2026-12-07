# Sums of Units in Finite Rings and Applications to Cayley Graphs (`arXiv:2607.00404`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Sums of units in finite rings and applications to Cayley graphs"* by Ján Mináč, Tung T. Nguyen, and Nguyen Duy Tân (`arXiv:2607.00404`).

## Formalization Notes

- **Title**: *Sums of units in finite rings and applications to Cayley graphs*
- **Authors**: Ján Mináč, Tung T. Nguyen, Nguyen Duy Tân
- **Source**: https://arxiv.org/abs/2607.00404 (`arXiv:2607.00404`)

None.

## Source & Attribution

- **Title**: *Sums of units in finite rings and applications to Cayley graphs*
- **Author(s)**: Ján Mináč, Tung T. Nguyen, Nguyen Duy Tân
- **Copyright**: Copyright © 2026 Ján Mináč, Tung T. Nguyen, Nguyen Duy Tân (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.00404v1 (`arXiv:2607.00404v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and mathematical remarks in Sections 2–4 of `arxiv.tex` (including the triangle-freeness property of the Cayley graph $\Gamma(\mathbb{F}_{16}, U_{\mathbb{F}_{16}/\mathbb{F}_4}^{\pm})$ illustrated in Figure 1) are formalized inside `namespace Papers.arxiv_2607_00404` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no conditional conjecture or preprint hypotheses.

## Module Map

- `Papers/arxiv-2607.00404.lean`: Umbrella module re-exporting all eight modules of the formalization.
- `Papers/arxiv-2607.00404/MatrixTwoSum.lean`: Foundational predicates (`HasNSumProperty`, `HasTwoSumProperty`, `IsGcdSet`) and Section 3.1 — rank-normal decomposition over arbitrary fields, the `2`-sum property of $M_n(F)$ with respect to $\pm \mathrm{SL}_n(F)$ for $n \ge 2$ (`matrix_hasNSumProperty_pmSL`, `matrix_hasTwoSumProperty`), and vanishing of $\sum_{u \in \mathrm{SL}_n(F)} u$ over finite fields (`sum_sl_eq_zero`).
- `Papers/arxiv-2607.00404/SumOfUnits.lean`: Section 2.1 and the first half of Section 2.2 — equivalent characterizations of the `2`-sum property for finite rings via Jacobson radicals, Artin–Wedderburn $\mathbb{F}_2$-quotients, exceptional units (`Ring.IsExceptionalUnit`), and non-bipartiteness of unitary Cayley graphs (`hasTwoSumProperty_tfae`); preservation under ring homomorphisms (`HasTwoSumProperty.of_ringHom`) and counterexamples to converses; group rings $S[G]$ and $F[G]$ (`monoidAlgebra_hasTwoSumProperty_iff`, `field_monoidAlgebra_hasTwoSumProperty_iff`); infinitesimal extensions (`hasTwoSumProperty_of_surjective_of_isNilpotent_ideal_ker`); vanishing of unit-stable sums (`sum_units_eq_zero_of_hasTwoSumProperty`); and the Artin–Wedderburn projection `zmodTwoFactorProj : R →+* (Fin r → ZMod 2)` whose kernel equals $R^\times + R^\times$ (`mem_ker_zmodTwoFactorProj_iff_exists_unit_add_unit`).
- `Papers/arxiv-2607.00404/GcdGraph.lean`: Second half of Section 2.2 — exact formulas and classification of finite rings with $\sum_{u \in R^\times} u \ne 0$ (`sum_units_ne_zero_iff`), $R^\times$-double cosets and their principal two-sided ideals (`doubleCoset`, `idealOfDoubleCoset`), connectedness criteria for gcd-graphs `SimpleGraph.addCayley S` (`addCayley_gcd_connected_iff`), and the total gcd-graph `totalGcdGraph` (`addCayley_connected_tfae_totalGcdGraph`).
- `Papers/arxiv-2607.00404/GroupRingSum.lean`: Proposition 3.2 (`hasNSumProperty_unitPreimageSet_iff`) and Section 3.2 — augmentation-preimage unit subgroups and sets (`augUnitSubgroup`, `augUnitSet`) in `MonoidAlgebra F G`, the $(n \lvert G \rvert)$-sum bound (`hasNSumProperty_mul_card_augUnitSet`), Jennings–Passman nilpotency of relative augmentation ideals for normal $p$-subgroups in characteristic $p$ (`isNilpotent_ker_quotientAugmentation_of_isPGroup`), central idempotent splitting when $\lvert H \rvert \in F^\times$ (`normalComplementSplitEquiv`, `hasNSumProperty_augUnitSet_of_normal_isUnit_card`), normal Sylow $p$-subgroups (`hasNSumProperty_augUnitSet_of_normal_sylow`), finite $p$-groups (`hasNSumProperty_augUnitSet_of_isPGroup`), finite abelian groups (`hasNSumProperty_augUnitSet_of_commGroup`), and finite dihedral groups (`hasNSumProperty_augUnitSet_dihedralGroup`).
- `Papers/arxiv-2607.00404/FiniteFieldNormCubic.lean`: Section 3.3 (first part) — norm-$1$ and $\pm 1$-norm subgroups/sets (`normOneSubgroup`, `pmNormOneSubgroup`, `normOneSet`, `pmNormOneSet`), subfield avoidance (`normOneSet_not_subset_subfield`), connectedness of $\Gamma(L, U_{L/F}^\pm)$ (`addCayley_pmNormOneSet_connected`), the Weil-bound `2`-sum theorem for $[L : F] \ge 4$ (`hasTwoSumProperty_pmNormOneSet_of_four_le`), and the cubic $[L : F] = 3$ `2`-sum theorem (`hasTwoSumProperty_pmNormOneSet_of_finrank_three`).
- `Papers/arxiv-2607.00404/FiniteFieldNormQuadratic.lean`: Section 3.3 (second part) — quadratic extensions $[L : F] = 2$, including the Artin–Schreier irreducibility/root criterion (`exists_root_artinSchreier_iff_trace_eq_zero`), solvability of $N_{L/F}(b - u) = d$ and membership in $U_{L/F} + U_{L/F}$ in odd and even characteristic (`mem_normOneSet_add_iff_odd`, `mem_normOneSet_add_iff_even`), the quadratic `2`-sum criterion (`hasTwoSumProperty_pmNormOneSet_quadratic_iff`), the $q \equiv 1 \pmod{6}$ zero-sum criterion (`exists_three_sum_eq_zero_pmNormOneSet_quadratic_iff`), and the Jacobsthal character-sum count (`card_quadratic_diff_nonsquare_eq`).
- `Papers/arxiv-2607.00404/FiniteFieldNormClassification.lean`: Section 3.3 (third part) — quadratic `3`-sum and `4`-sum theorems (`hasThreeSumProperty_pmNormOneSet_quadratic_iff`, `hasFourSumProperty_pmNormOneSet_quadratic`), triangle-freeness (`CliqueFree 3`) of $\Gamma(\mathbb{F}_{16}, U_{\mathbb{F}_{16}/\mathbb{F}_4}^{\pm})$ corresponding to Figure 1 (`cliqueFree_three_addCayley_pmNormOneSet_galoisField_two_four_over_four`), the minimal `n`-sum invariant `minimalNormUnitSum` ($m(L/F)$), and the classification theorem `thm_normalized_units_fields`.
- `Papers/arxiv-2607.00404/PerfectStateTransfer.lean`: Section 4 — $\mathbb{Z}/m$-symmetric Frobenius functionals (`LinearMap.IsSymmetricFrobeniusFunctional`) and concrete instances on cyclic rings, finite fields, matrix rings, and group algebras; additive characters and Cayley eigenvalues (`frobeniusChar`, `cayleyEigenvalue`); spectral characterization of perfect state transfer on `SimpleGraph.addCayley S` (`hasPerfectStateTransferAt_zero_iff`); $U$-unitary Cayley graphs and absence of perfect state transfer under `HasNSumProperty` (`not_hasPerfectStateTransfer_of_hasNSumProperty`); gcd-graph corollaries (`not_hasPerfectStateTransfer_gcd_of_hasTwoSumProperty`); and both proofs of absence of perfect state transfer on $\Gamma(L, U_{L/F}^\pm)$ (`not_hasPerfectStateTransfer_addCayley_pmNormOneSet_via_fourSum`, `not_hasPerfectStateTransfer_addCayley_pmNormOneSet`).
