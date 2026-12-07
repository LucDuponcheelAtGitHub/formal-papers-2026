# Further results on modularity in evolution algebras (`arXiv:2604.01111`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Manuel Ladra and Andrés Pérez-Rodríguez, *Further results on modularity in evolution algebras* (`arXiv:2604.01111`). All definitions, intermediate results, examples, remarks, propositions, and theorems in Sections 2, 3, and 4 of `modularity_evolution.tex` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including direct proofs of the cited prerequisites from Anquela (`[An_94, Theorem 2.2]`), Ladra–Páez-Guillán–Pérez-Rodríguez (`[LPP_25]`), Ladra–Pérez-Rodríguez (`[LP_25_regular]`), Camacho–Khudoyberdiyev–Omirov (`[CKO_19]`), and García-Martínez–Pérez-Rodríguez (`[GP_25_complete]`).

## Source & Attribution

- **Title**: *Further results on modularity in evolution algebras*
- **Author(s)**: Manuel Ladra, Andrés Pérez-Rodríguez
- **Copyright**: Copyright © 2026 Manuel Ladra, Andrés Pérez-Rodríguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.01111 (`arXiv:2604.01111v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration lives inside `namespace Papers.arxiv_2604_01111` using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EvolutionAlgebra.IsNaturalBasis`, `EvolutionAlgebra.OfMatrix`, `EvolutionAlgebra.IsComplete`, `NonAssocAlgebra.IsNilpotent`, `NonAssocAlgebra.IsSolvable`, `NonAssocAlgebra.Ideal`, `NonUnitalSubalgebra`, and `IsModularLattice`), together with `IsQuadraticallyClosed` in `Defs.lean`.
- Every result is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.
- General-field formulations (`IsQuadraticallyClosed` with `NeZero (2 : K)` for the nilpotent equivalence in Section 3, `IsAlgClosed` with `NeZero (2 : K)` for the supersolvable regular classification in Section 4, and arbitrary fields where valid) generalize the complex statements as noted in Remarks 3.6 and 4.6, with explicit `ℂ` specializations and non-vacuity witnesses included.

## Module Map

| Module | Source Coverage | Key Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv-2604.01111.lean`](Papers/arxiv_2604_01111/) | Root export | Re-exports all four formalization modules |
| [`Defs.lean`](Papers/arxiv_2604_01111/Defs.lean) | Section 2, Section 4 setup | `IsQuasiIdeal`, `HasCompleteSubalgebraFlag`, `IsSupersolvable`, lattice invariance, `basicIdealQuotientBasis`, `RegSupersolvableAlg` |
| [`FlagModularity.lean`](Papers/arxiv_2604_01111/FlagModularity.lean) | Section 2 (`prop:equiv_mod_qi`, `rem:flag`), Section 3 (`prop:comp_imp_mod`, Example 3.2) | Jordan–Hölder quasi-ideal equivalence, completeness implies modularity, `Example32Alg` classification and non-completeness |
| [`NilpotentModularity.lean`](Papers/arxiv_2604_01111/NilpotentModularity.lean) | Section 3 (`prop:nec_mod`, Remark 3.4, `th:equiv_mod`, Remark 3.6) | Square-zero annihilator lemma, rank criterion, `Remark34Alg`, generalized path completeness, nilpotent TFAE equivalence |
| [`SupersolvableRegular.lean`](Papers/arxiv_2604_01111/SupersolvableRegular.lean) | Section 2 regular subalgebras, Section 4 (`prop:super_triangular`, `rem:qi_super`, `prop:cond_mod`, `th:char_mod`, `th:char_sup_reg`, Remark 4.6) | 1D/general regular subalgebras, triangular characterization, quadratic system, 3D and arbitrary-dimension classifications |

## Main Results

- **Complete-flag & solvable modularity (`prop:equiv_mod_qi`, `rem:flag`)**: `isModularLattice_iff_forall_isQuasiIdeal_of_hasCompleteSubalgebraFlag` and `isModularLattice_iff_forall_isQuasiIdeal_of_isSolvable`.
- **Completeness implies modularity (`prop:comp_imp_mod`)**: `isModularLattice_of_isComplete` (via ideal property of subalgebras in complete evolution algebras) and `hasCompleteSubalgebraFlag_of_isComplete` / `isModularLattice_of_isComplete_complex` (via the four complete families).
- **Necessary condition in the nilpotent case (`prop:nec_mod`) & `Remark 3.4`**: `not_exists_mul_self_mem_annihilator_of_isNilpotent_of_isModularLattice`, together with `remark34Alg_real_witness`, `remark34Alg_real_subalgebras_classification`, and `isModularLattice_remark34Alg_real`.
- **Nilpotent modularity characterization (`th:equiv_mod`, Remark 3.6)**: `nilpotent_modularity_tfae` and `nilpotent_modularity_tfae_complex` (equivalence of modularity, decomposition `Ẽ ⊕ K^{n-k}` with `Ẽ` nilpotent of maximal index or zero, and completeness).
- **Supersolvable regular characterization (`prop:super_triangular`, `prop:cond_mod`, `th:char_mod`, `th:char_sup_reg`, Remark 4.6)**: `isSupersolvable_iff_exists_lowerTriangular_ones`, `cond_mod_regSupersolvableAlg`, `regSupersolvableModel_oneDim_classification`, `regSupersolvableModel_twoDim_classification`, `isModularLattice_iff_nonempty_algEquiv_regSupersolvableAlg`, and `isModularLattice_iff_finrank_le_two_or_algEquiv_regSupersolvableAlg`.

## Formalization Notes

- **Proof of Proposition 4.3 (`prop:cond_mod`) (iii)**: In the proof of item (iii) in the source preprint, substituting $\beta = 2\alpha$ into the first equation of the system yields $4\alpha^2 = 2\alpha - \rho$ rather than $4\alpha^2 = \alpha - \rho$. The statement of Proposition 4.3 (iii) remains valid as stated, and the formalization (`cond_mod_regSupersolvableAlg` in `SupersolvableRegular.lean`) proves it directly using the second root $\alpha' = 1 - \beta / 2$.
