# When Do Subset Sums in Finite Abelian Groups Support $2$-Designs? (`arXiv:2607.24426v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *When Do Subset Sums in Finite Abelian Groups Support $2$-Designs?*
- **Author(s)**: Hengfeng Liu, Chunming Tang, Cuiling Fan, Zhengchun Zhou
- **Copyright**: Copyright © 2026 Hengfeng Liu, Chunming Tang, Cuiling Fan, Zhengchun Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.24426 (`arXiv:2607.24426v1`, `2-design_final.tex`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries of `arXiv:2607.24426v1` are formalized inside `namespace Papers.arxiv_2607_24426`.

## Section-to-Module Mapping

| Source Section / Label (`2-design_final.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1 (`N(U, k, x)`, `\mathcal{B}_k^x`, `t`-designs) | `Papers.arxiv_2607_24426.Preliminaries` | `subsetSumCount`, `subsetSumBlocks`, `IsBlockDesign`, `IsNontrivialBlockDesign`, `isTDesign_iff_isBlockDesign_and_pos`, `isBIBD_iff_isBlockDesign_and_pos` |
| Section 2.1 (Eq. (1), Eq. (2), Fourier inversion) | `Papers.arxiv_2607_24426.Preliminaries` | `CharGroup`, `charVal`, `charAnnihilator`, `sum_charVal_group`, `sum_charVal_charGroup`, `sum_charVal_subgroup`, `fourierTransform`, `fourier_inversion`, `const_iff_fourierTransform_eq_zero` |
| Lemma 2.1, Lemma 2.2 | `Papers.arxiv_2607_24426.Preliminaries` | `prod_one_sub_charVal_X`, `prod_one_add_charVal_X`, `subsetSumCount_eq_sum_charVal`, `subsetSumCount_univ_eq_sum_charVal` |
| Section 2.3, Remark 2.3 | `Papers.arxiv_2607_24426.PosetAndRamanujan` | `cyclicGenerators`, `ramanujanSum`, `ramanujanSum_of_prime_card`, `norm_ramanujanSum_le_totient`, `norm_ramanujanSum_le_prime_pow`, `ramanujanSum_sup_of_coprime` |
| Section 2.4, Lemma 2.4, Lemma 2.5 | `Papers.arxiv_2607_24426.PosetAndRamanujan` | `upperZetaTransform`, `eq_zero_of_upperZetaTransform_eq_zero`, `one_step_zeta_identity` |
| Section 3.1, Lemma 3.1, Theorem 3.2 | `Papers.arxiv_2607_24426.OneDesign` | `replicationNumber`, `replicationNumber_eq_subsetSumCount_erase_zero`, `powCharFiber`, `one_design_criterion` |
| Section 3.1, Proposition 3.3, Remark 3.4 | `Papers.arxiv_2607_24426.OneDesign` | `one_lt_gcd_exponent_of_isBlockDesign_one`, `p_group_one_design_criterion` |
| Section 3.2, Proposition 3.5, Theorem 3.6, Proposition 3.7 | `Papers.arxiv_2607_24426.TwoDesignEnergy` | `charEnergy`, `charEnergy_eq_of_isBlockDesign_two`, `designCoeffA`, `GlobalEnergyConst`, `charEnergy_expansion`, `globalEnergyConst_of_isBlockDesign_two`, `exponent_dvd_of_isBlockDesign_two` |
| Section 4, Proposition 4.2, Lemma 4.3, Lemma 4.4 | `Papers.arxiv_2607_24426.SylowLocalization` | `charSylowSubgroup`, `charPrimeComplSubgroup`, `primaryPart`, `primeComplPart`, `sylow_localization`, `cyclicCoversPrimeMul`, `card_cyclicCoversPrimeMul`, `local_weight_identity` |
| Section 4, Proposition 4.5, Proposition 4.6, Lemma 4.7, Theorem 4.1 | `Papers.arxiv_2607_24426.SylowObstruction` | `top_order_annihilation`, `torsion_le_mulPowPrime_and_four_dvd_card`, `binomial_estimate`, `sylow_exponent_eq_prime` |
| Section 1 & Section 4, Lemma 4.8, Theorem 1.1, `t ≥ 2` corollary | `Papers.arxiv_2607_24426.MainTheorem` | `primeOrderSubgroups`, `mixed_maximal_products`, `exists_prime_addExponent_eq_of_isBlockDesign_two`, `exists_prime_addExponent_eq_of_isBIBD`, `exists_prime_addExponent_eq_of_isTDesign` |
