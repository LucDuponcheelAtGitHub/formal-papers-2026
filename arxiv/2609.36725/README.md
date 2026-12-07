# Arithmetic Nonexistence Conditions for Tight Spherical $5$-Designs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zili Xu, *Arithmetic Nonexistence Conditions for Tight Spherical $5$-Designs* (`arXiv:2609.36725`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Arithmetic Nonexistence Conditions for Tight Spherical $5$-Designs*
- **Author(s)**: Zili Xu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.36725 (`arXiv:2609.36725v2`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, and theorem in the compiled LaTeX source (`Tight_Spherical_5-Designs.tex`, Sections 1–5 and Appendix A) is formalized faithfully inside `namespace Papers.arxiv_2609_36725` on canonical carriers (`EuclideanSpace ℝ (Fin n)`, `Quadrature.UnitSphere`, `Quadrature.IsSphericalDesign`, `Submodule ℤ`, `ZLattice.dual`, `ZLattice.IsEven`, `ZLattice.DiscriminantGroup`, `padicValNat`, `padicValRat`, and `Matrix`), with all cited background steps proved unconditionally under standard Lean axioms.

## Section-to-Module Map

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Theorems 1.1 and 1.2) | `Papers.arxiv_2609_36725.FirstMainTheorem`, `Papers.arxiv_2609_36725.SecondMainTheorem` | `not_exists_tightSphericalFiveDesign_of_mod_three_eq_one`, `not_exists_tightSphericalFiveDesign_of_mod_three_eq_zero`, `not_exists_tightSphericalFiveDesign_sixteen`, `not_exists_tightSphericalFiveDesign_ninety_six` |
| Section 2 (Definition 2.3, Lemmas 2.1–2.4) | `Papers.arxiv_2609_36725.Preliminaries` | `sylowSubgroup`, `gaussSumSubgroup`, `inner_mem_int_of_mem_sylowSubgroup`, `card_eq_four_pow_of_nondegenerate_int_norm`, `gaussSumSubgroup_eq_prod_sylowSubgroup`, `gaussSumSubgroup_top_eq_exp`, `gaussSumSubgroup_im_eq_zero_of_prime_pow` |
| Section 3 (eqs. (3.1)–(3.4)) | `Papers.arxiv_2609_36725.DesignMoments` | `paramD`, `paramN`, `IsTightSphericalFiveDesign`, `IsScaledHalfDesign`, `integral_inner_sq_sphereProbMeasure`, `integral_inner_pow_four_sphereProbMeasure`, `exists_isScaledHalfDesign_of_isTightSphericalFiveDesign` |
| Section 3 (eq. (3.5), Lemmas 3.1–3.5) | `Papers.arxiv_2609_36725.DesignLattices` | `designLattice`, `evenDesignLattice`, `gammaLattice`, `middleSubgroup`, `twelve_dvd_quartic_norm_of_mem_dual`, `gaussSumSubgroup_top_gammaLattice_eq`, `gaussSumSubgroup_middleSubgroup_eq_neg_I`, `norm_sq_rat_of_mem_sylowSubgroup_middleSubgroup`, `two_mul_norm_sq_mem_int_of_padicValNat_two_le_five`, `sylowSubgroup_middleSubgroup_eq_bot_of_five_le_prime` |
| Section 4 (Lemma 4.1, Theorem 1.1) | `Papers.arxiv_2609_36725.FirstMainTheorem` | `sylowSubgroup_middleSubgroup_three_eq_bot`, `not_exists_tightSphericalFiveDesign_of_mod_three_eq_one`, `not_exists_tightSphericalFiveDesign_sixteen` |
| Section 5.1 & Appendix A (Lemmas 5.1–5.3) | `Papers.arxiv_2609_36725.MatrixModThree` | `exists_det_eq_neg_one_pow_mul_sq`, `exists_congruent_diagonal_three_coprime`, `rankModThree`, `rankModThree_eq_greatest_linearIndependent_cols`, `rankModThree_subRows_ge`, `sub_padicValNat_det_le_rankModThree` |
| Sections 5.2–5.3 (Lemmas 5.4–5.6, Theorem 1.2) | `Papers.arxiv_2609_36725.SecondMainTheorem` | `norm_sq_mod_one_of_mem_sylowSubgroup_three`, `card_sylowSubgroup_three_eq_three_and_padicValNat_det_eq_one`, `prod_tail_units_modEq_neg_one`, `det_div_three_modEq_two`, `not_exists_tightSphericalFiveDesign_of_mod_three_eq_zero`, `not_exists_tightSphericalFiveDesign_ninety_six` |
