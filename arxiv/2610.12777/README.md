# On the Isotropy Groups of Locally Finite Derivations of Laurent Polynomial Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anderson Porto and Marcelo Veloso, *"On the Isotropy Groups of Locally Finite Derivations of Laurent Polynomial Algebras"* (`arXiv:2610.12777v1`).

## Source & Attribution

- **Title**: *On the Isotropy Groups of Locally Finite Derivations of Laurent Polynomial Algebras*
- **Author(s)**: Anderson Porto, Marcelo Veloso
- **Copyright**: Copyright © 2026 Anderson Porto, Marcelo Veloso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.12777 (`arXiv:2610.12777v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, example, lemma, proposition, theorem, corollary, and remark in the compiled preprint (`Iso-LFD-Laurent.tex`, `arXiv:2610.12777v1`, Sections 1–4) is formalized and proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero open-conjecture hypotheses.

## Formalization Notes

None.

## Module Layout

- [`Papers/arxiv_2610_12777.lean`](Papers/arxiv_2610_12777/): top-level export module (`Papers.arxiv_2610_12777`).
- [`Papers/arxiv_2610_12777/Automorphisms.lean`](Papers/arxiv_2610_12777/Automorphisms.lean): Section 1 — units and exponent-lattice quotient `(A_n)ˣ / kˣ ≃ ℤ^n`, monomial–matrix classification of `Aut_k(A_n)`, two-dimensional example, Zhao's classification of locally finite derivations (`th:LFD-Laurent`), invariant support subspaces, and `μ = 0` full isotropy.
- [`Papers/arxiv_2610_12777/TwoDim.lean`](Papers/arxiv_2610_12777/TwoDim.lean): Section 2 — two-dimensional isotropy equations (`prop:isotropy-condition-A2`), diagonal isotropy in the `ℚ`-linearly independent case (`prop:independent-A2`), primitive coprime reduction and two-parameter unimodular family in the `ℚ`-dependent case (`prop:dependent-A2`), determinant-one subfamily (`rem:det-one-A2`), and the full two-dimensional classification (`th:isotropy-LFD-A2`).
- [`Papers/arxiv_2610_12777/GeneralCase.lean`](Papers/arxiv_2610_12777/GeneralCase.lean): Section 3 — general isotropy condition (`isotropy-condition-An`), adapted integral basis of `ℤ^n` and `rank_ℤ L_μ = n - r` (`lem:adapted-basis`), block-matrix characterization of `G_μ` (`prop:structure-Gmu`), classification of `Aut_{D_μ}(A_n)` (`th:isotropy-LFD-An`), `ℚ`-independent corollary (`cor:independent-An`), and abstract group structure (`rem:group-structure`), including the semidirect product decompositions `G_μ ≃ M_{(n-r) × r}(ℤ) ⋊ GL_{n-r}(ℤ)` and `Aut_{D_μ}(A_n) ≃ (kˣ)^n ⋊ G_μ`, the `n = 2, r = 1` infinite dihedral isomorphism `G_μ ≃ D_∞`, and the full-rank and zero-weight specializations.
- [`Papers/arxiv_2610_12777/TorusFlows.lean`](Papers/arxiv_2610_12777/TorusFlows.lean): Section 4 — evaluation on split algebraic tori, contravariant torus automorphisms `F_ρ` and covariant group isomorphism `ρ ↦ F_{ρ⁻¹}`, diagonal exponential flows `Φ_t` over `ℝ` and `ℂ` (ODE, analyticity, linear extension, pullback `Φ_t^*`), four-way isotropy–flow equivalence (`prop:flow-isotropy`), monomial first integrals, and the direct-sum and Laurent-algebra structure of the constant subalgebra `A_n^{D_μ}` (`prop:first-integrals`).

Reusable library prerequisites on multivariate Laurent polynomial algebras (`AddMonoidAlgebra R (ι → ℤ)`), monomial units, automorphism semidirect products, locally finite derivations, and Zhao's classification live in `PaperLib.Algebra.MonoidAlgebra.Laurent` and `PaperLib.RingTheory.Derivation.Laurent`.

## Result Correspondence

| Preprint item (`Iso-LFD-Laurent.tex`) | Lean declaration(s) (`Papers.arxiv_2610_12777`) |
| :--- | :--- |
| Section 1.1 (Units, quotient, `Aut_k(A_n)`) | `laurentAlgebra_isUnit_iff`, `laurentUnitsQuotientEquiv`, `laurentAut_quotient_action`, `existsUnique_laurentAlgebraAut`, `laurentAut_apply_monomial` |
| Section 1.1 Example (`n = 2`) | `laurentAutFinTwoMat`, `exists_params_laurentAut_finTwo`, `existsUnique_laurentAut_finTwo`, `exists_laurentAut_finTwo_iff` |
| Theorem `th:LFD-Laurent` & Section 1.2 | `laurentEulerDeriv_apply_monomial`, `thm_locallyFinite_laurentDeriv`, `existsUnique_weight_of_isLocallyFinite`, `supportMonomialSubspace`, `isotropySubgroup_zero_weight` |
| Proposition `prop:isotropy-condition-A2` | `laurentAut_finTwo_mem_isotropySubgroup_iff`, `mem_isotropySubgroup_finTwo_iff`, `mem_isotropySubgroup_finTwo_iff_vecMul` |
| Proposition `prop:independent-A2` | `prop_independent_finTwo`, `prop_independent_finTwo_matrix`, `prop_independent_finTwo_eq_laurentAut` |
| Proposition `prop:dependent-A2` | `exists_coprime_int_weights_of_not_linearIndependent`, `vecMul_scaled_int_eq_iff`, `dependentFinTwoMat`, `prop_dependent_finTwo` |
| Remark `rem:det-one-A2` | `dependentDetOneFinTwoMat`, `rem_det_one_finTwo_matrix`, `rem_det_one_finTwo` |
| Theorem `th:isotropy-LFD-A2` | `thm_isotropy_LFD_finTwo_weight`, `thm_isotropy_LFD_finTwo` |
| Proposition `isotropy-condition-An` | `prop_isotropy_condition_An`, `prop_isotropy_condition_An_vecMul`, `prop_isotropy_condition_An_col_sub_mem_kernel` |
| Lemma `lem:adapted-basis` | `lem_adapted_basis`, `adaptedBasisKernelBasis`, `finrank_laurentWeightKernel` |
| Proposition `prop:structure-Gmu` | `adaptedBlockMat`, `adaptedBasisMatrix`, `prop_structure_Gmu_matrix`, `prop_structure_Gmu`, `adaptedBlockMat_eq_one_of_zero` |
| Theorem `th:isotropy-LFD-An` | `thm_isotropy_LFD_An_kernel`, `thm_isotropy_LFD_An_block`, `thm_isotropy_LFD_An_block_eq` |
| Corollary `cor:independent-An` | `cor_independent_An`, `cor_independent_An_eq` |
| Remark `rem:group-structure` | `adaptedBlockMat_mul`, `isotropyMatrixSubgroupEquivSemidirect`, `isotropyMatrixProj`, `isotropyMatrixSplit`, `isotropyMatrixSplit_conj_torus`, `isotropySubgroupEquivSemidirect`, `isotropyMatrixSubgroupEquivDihedralZero`, `isotropySubgroupEquivTorusOfFullRank` |
| Proposition `prop:flow-isotropy` & Section 4.1–4.4 | `torusFlow`, `hasDerivAt_torusFlow`, `analyticAt_torusFlow`, `linearDiagonalFlow`, `torusMap_mul`, `torusMapInvMulEquiv`, `prop_flow_isotropy`, `prop_flow_isotropy_real`, `prop_flow_isotropy_complex` |
| Proposition `prop:first-integrals` | `monomial_constant_along_torusFlow_tfae`, `laurent_constant_along_torusFlow_iff`, `constantSubalgebraLinearEquivFinsupp`, `constantSubalgebra_eq_adjoin_basis`, `constantSubalgebraEquivLaurent`, `prop_first_integrals`, `constantSubalgebraEquivFieldOfKernelBot` |
