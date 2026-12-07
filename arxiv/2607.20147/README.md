# Lean 4 Formalization: *The Significance of Proposition II in Galois' Mémoire, The Origin of Galois Automorphisms*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Significance of Proposition II in Galois' Mémoire, The Origin of Galois Automorphisms*
- **Author(s)**: Math Dicker
- **Copyright**: Copyright © 2026 Math Dicker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.20147 (`arXiv:2607.20147v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**: Following the paper's remarks in Sections 4 and 6 (*"The general case is treated mutatis mutandis in exactly the same way"*), Sections 2–7, 9–10, and the general results of Section 11 are formalized for arbitrary group `G`, arbitrary degree `n : ℕ`, and arbitrary base field `K` (`CharZero K` or `Infinite K` for Lemma II), strictly generalizing the paper's `n = 4` / `ℚ` narrative while specializing immediately to it. The concrete examples in Section 8 (`X ^ 3 - 2`) and the end of Section 11 (`X ^ 4 - 2`) are formalized over `ℚ`.
- **Formalization notes**: See `## Formalization Notes` (`None.`).

## Module Map

| Module | Sections / Labels | Contents |
|:--- |:--- |:--- |
| [PermutationsAndSubstitutions.lean](Papers/arxiv_2607_20147/PermutationsAndSubstitutions.lean) | §§2–3 (`sec:ps`, `lem:een`, `lem:twee`, `lem:drie`) | Group substitutions `subst`, right-invariance, *groupes de permutations*, *groupes de substitutions*, left/right coset and subgroup characterizations |
| [PrimitiveElementAndTheta.lean](Papers/arxiv_2607_20147/PrimitiveElementAndTheta.lean) | §§4–5 (`sec:ct`) & §10 (`eq:theta`, `eq:product`) | Linear forms `V_σ`, Lemma II (`exists_int_coeffs_injective_linearForm`), Lagrange/Hurwitz `θ_s`, Vieta/`esymmAlgEquiv` descent, partial-derivative identity `pderiv_formalHCoeff`, primitivity `K⟮V₁⟯ = ⊤`, `reprPoly`, `permReprPoly`, `phiNumPoly`, Lemma I, `substLinearForm` |
| [PropositionII.lean](Papers/arxiv_2607_20147/PropositionII.lean) | §§6–7, 9 (`eq:kern`, `eq:kern2`, `eq:ge10`, `eq:ge11`, `prop:nuttig`, `prop:nut`, `eq:gel`) | Galois representation `galPermHom`, bivariate lifting (`exists_bivariate_kern_and_conj`, `root_invariance_of_conjugate`), `φ_μ(F(V)) = φ_ν(V)`, minimal polynomial factorizations via left/right cosets, normal-subgroup coincidence, and both closure proofs of Galois substitutions |
| [CubicExample.lean](Papers/arxiv_2607_20147/CubicExample.lean) | §8 (`sec:voorbeeld`, `X ^ 3 - 2` setup) | Splitting field `L` of `X ^ 3 - 2`, `Gal(L/ℚ) ≃* Perm (Fin 3)`, 6-row subgroup–fixed-field correspondence table, separating linear form `V₁ = x₁ + 3 x₂ + 5 x₃` |
| [CubicCosetFactorizations.lean](Papers/arxiv_2607_20147/CubicCosetFactorizations.lean) | §8 (`eq:tabel221`, `eq:tabel2222`, `eq:tabel2223`) | Left/right cosets of `⟨(23)⟩` and `A₃`, exact quadratic/cubic factors, `minpoly ℚ V₁ = X ^ 6 + 6912`, conjugate intermediate field descent, and splitting-field witness |
| [SubstitutionsAndAutomorphisms.lean](Papers/arxiv_2607_20147/SubstitutionsAndAutomorphisms.lean) | §11 (`sec:subaut`, `prop:auto`) | Constructive `Gal(L/K)` automorphisms (`substMap`, `substAlgHom`, `galSubstAlgEquiv`) via representation independence, add/mul preservation, and `p⁻¹` invertibility; equivalence of `IsAutomorphismSubst`, `PreservesPolyRelations`, and `galPermGroup` |
| [QuarticExample.lean](Papers/arxiv_2607_20147/QuarticExample.lean) | §11 end (`X ^ 4 - 2`) | Splitting field `L = ℚ(α, i)` of `X ^ 4 - 2`, `DihedralGroup 4 ≃* Gal(L/ℚ)`, 8-element Galois table, and non-automorphism right cosets `galPermGroup * ζ` (`2314`) and `galPermGroup * η` (`3214`) |

## Key Formalized Results

- **Characterization of *groupes de permutations* (`lem:een`, `lem:twee`, `lem:drie`)**: `Papers.arxiv_2607_20147.isGroupeDePermutations_iff_exists_rightCoset`, `isGroupeDePermutations_iff_exists_leftCoset`, `isGroupeDePermutations_iff_subgroup_of_one_mem`, and `substitutionSubgroup` (`PermutationsAndSubstitutions.lean`).
- **Lemma II & Lagrange/Hurwitz Rational Functions (`eq:theta`, `eq:product`)**: `exists_int_coeffs_injective_linearForm`, `theta_eval_eq`, `permRootBasePoly_map`, `thetaDenomBase_map`, `thetaNumBase_map`, `pderiv_formalHCoeff`, `formalThetaNum_eq_sum_fiber`, `rename_sum_permFiber`, `adjoin_baseLinearForm_eq_top`, and `permReprPoly_aeval_root_minpoly` (`PrimitiveElementAndTheta.lean`).
- **Proposition II & Coset Factorizations (`eq:kern`, `eq:kern2`, `prop:nuttig`, `prop:nut`)**: `exists_bivariate_kern_and_conj`, `root_invariance_of_conjugate`, `minpoly_adjoin_conjugate_eq`, `phiNumPoly_comp_div_eq`, `minpoly_map_conjField_eq_prod_leftCoset`, `minpoly_fixedField_map_eq_prod_of_isGroupeDePermutations`, `minpoly_fixedField_primitive_map_eq_prod`, `prod_rightCoset_minpoly_eq`, `prod_leftCoset_minpoly_eq`, and `leftCoset_eq_rightCoset_of_normal` (`PropositionII.lean`).
- **Closure of Galois Substitutions (`eq:gel`)**: `gel_two_sided_eq`, `galRootsPermFinset_mul_mem`, `galRootsPermSubgroup`, and `galRootsPermFinset_mul_mem_via_propII` (`PropositionII.lean`).
- **Concrete Cubic Example (`sec:voorbeeld`, `eq:tabel221`, `eq:tabel2222`, `eq:tabel2223`)**: `cubicGalPermEquiv`, the 6-row Galois correspondence theorems (`CubicExample.lean`), `minpoly_leftCosets_and_coeff_mem`, `minpoly_rightCosets_eq`, `minpoly_cubicBaseLinearForm`, `minpoly_coset_factorizations`, `minpoly_altCosets_and_factorization`, and `exists_cubic_splittingField_witness` (`CubicCosetFactorizations.lean`).
- **Galois Automorphisms from Substitutions (`prop:auto`) & Quartic Counterexamples**: `substMap_repr_independence`, `substMap_add`, `substMap_mul`, `substAlgHom`, `substMap_inv_left`, `substMap_inv_right`, `galSubstAlgEquiv`, `galSubstAlgEquiv_eq_galAutOfPerm`, `isAutomorphismSubst_iff_preservesPolyRelations`, `isAutomorphismSubst_iff_mem_galPermGroup`, `isAutomorphismSubst_iff_aeval_minpoly` (`SubstitutionsAndAutomorphisms.lean`), `quarticGalDihedralEquiv`, `quarticGal_table`, `rightCoset_permZeta_nonAutomorphism`, `rightCoset_permEta_nonAutomorphism`, `rightCosets_partition_perm_fin4`, and `exists_quartic_splittingField_witness` (`QuarticExample.lean`).

## Verification

All modules compile under `lake build` with zero `sorry`s, pass `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2607_20147'`, and `lake exe axioms --module 'Papers.arxiv_2607_20147'` using only `[propext, Classical.choice, Quot.sound]`.
