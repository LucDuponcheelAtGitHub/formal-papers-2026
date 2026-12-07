# On Kahn's flow conjecture (`arXiv:2609.23595`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Kahn's flow conjecture*
- **Author(s)**: Peter Keevash
- **Copyright**: Copyright © 2026 Peter Keevash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.23595 (`arXiv:2609.23595v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This directory contains a complete Lean 4 formalization of every compiled theorem, proposition,
lemma, and corollary in Peter Keevash's *On Kahn's flow conjecture* (`KahnFlow.tex`),
including the deductions of Chvátal's conjecture, Fishburn's flow formulation, and Kleitman's
conjecture. All results are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2609_23595/Defs.lean` | §§1–6 | `downsetStar`, `FlowsUpward`, `IsAntipodal`, `IsBoolValued`, `IsBoolAntipodal`, `posPart`, `expect`, `cov`, `chi`, `fourierCoeff`, `kahnLinear`, `inf`, `flipEnergy`, `energy`, `maxInfWeight`, `IsJunta`, `IsFamilyJunta`, `condExpectOn`, `compression`, `halmosRemainder`, `supportSubspace`, `fourierSubspace`, `hadamardMatrix` |
| `Papers/arxiv_2609_23595/Fourier.lean` | §§1, 3, 4 | `fourier_inversion`, `plancherel`, `parseval`, `monomial_expansion`, `hadamardMatrix_mul_self`, `condExpectOn_eq_fourier_sum`, `flipEnergy_ge_max`, `flipEnergy_two_eq_four_mul_sum_odd`, `cov_coordIndicator`, `flipEnergy_singleton_eq_inf` (Lemma 3.3) |
| `Papers/arxiv_2609_23595/Halmos.lean` | §2 | `compression_isSymmetric`, `eigenspace_compression_one`, `eigenspace_compression_zero`, `halmos_decomposition` (Proposition 2.1 & Eq. `eq:halmos-block`), `trace_compression_eq`, `trace_compression_sub_sq_eq` |
| `Papers/arxiv_2609_23595/Chvatal.lean` | §§1, 3 | `trace_compression_sub_sq_eq_energy` (Lemma 3.1), `endpoints_dimensions` (Proposition 3.2), `cov_ge_quarter_min_inf` (Corollary 3.4), `chvatal_conjecture` |
| `Papers/arxiv_2609_23595/SharpCorrelation.lean` | §4 | `cll_deficit_eq`, `maxInfWeight_le_harmonic_cov`, `maxInfWeight_eq_harmonic_cov_iff` (Proposition 4.1), `antipodal_deficit_eq`, `antipodal_equality_iff`, `antipodal_fourier_stability`, `antipodal_junta_stability`, `antipodal_dictator_stability` (Theorem 4.2), `chvatal_equality_junta`, `chvatal_equality_star_of_card_le_two` (Corollary 4.3) |
| `Papers/arxiv_2609_23595/WeightedCorrelation.lean` | §§5, 6 | `evenOrthoMatrix_transpose_mul`, `oddOrthoMatrix_transpose_mul`, `weightedKernel_eq_mul_diag_mul`, `weightedKernel_block_frobenius_diff` (Lemma 6.1), `weighted_deficit_eq`, `restrictedMonomial_mem_inter`, `linearIndependent_restrictedMonomial`, `finrank_commonFlagSubspace`, `mem_commonFlagSubspace_support` (Lemma 6.2), `common_flag_bound`, `weighted_corr_boolean` (Theorem 5.2) |
| `Papers/arxiv_2609_23595/KahnFlow.lean` | §§1, 5 | `flowsUpward_iff_downsets` (Lemma 5.1), `weighted_corr_real`, `kahn_flow_conjecture` (Theorem 1.1), `fishburn_flow_of_maximal_intersecting`, `kleitman_conjecture`, `kahn_flow_conjecture_witness_n3` |
| `Papers/arxiv_2609_23595.lean` | Umbrella | Re-exports all modules of the formalization |

## Statement Correspondence

- **Theorem 1.1** (`thm:kahn`, Kahn's flow conjecture): `Papers.arxiv_2609_23595.kahn_flow_conjecture`
- **Proposition 2.1** (`prop:halmos`, Eq. `eq:halmos-block`): `Papers.arxiv_2609_23595.halmos_decomposition`, `eigenspace_compression_one`, `eigenspace_compression_zero`
- **Lemma 3.1** (`lem:crossing-mass`): `Papers.arxiv_2609_23595.trace_compression_sub_sq_eq_energy`
- **Proposition 3.2** (`prop:endpoints`): `Papers.arxiv_2609_23595.endpoints_dimensions`, `finrank_support_inter_fourier_orthogonal`, `finrank_support_inter_fourier`
- **Lemma 3.3** (`lem:flip-energy`): `Papers.arxiv_2609_23595.flipEnergy_ge_max`, `flipEnergy_two_eq_four_mul_sum_odd`, `cov_coordIndicator`, `flipEnergy_singleton_eq_inf`
- **Corollary 3.4** (`cor:antipodal`): `Papers.arxiv_2609_23595.cov_ge_quarter_min_inf`
- **Proposition 4.1** (`prop:angles`, Eq. `eq:CLL-deficit`): `Papers.arxiv_2609_23595.cll_deficit_eq`, `maxInfWeight_le_harmonic_cov`, `maxInfWeight_eq_harmonic_cov_iff`
- **Theorem 4.2** (`thm:antipodal-stability`, Eq. `eq:fourier-stability`): `Papers.arxiv_2609_23595.antipodal_equality_iff`, `antipodal_fourier_stability`, `antipodal_junta_stability`, `antipodal_dictator_stability`
- **Corollary 4.3** (`cor:chvatal-equality`, Extremizers for Chvátal): `Papers.arxiv_2609_23595.chvatal_equality_junta`, `chvatal_equality_star_of_card_le_two`
- **Lemma 5.1** (`lem:flow-cut`): `Papers.arxiv_2609_23595.flowsUpward_iff_downsets`
- **Theorem 5.2** (`thm:weighted-corr-boolean`): `Papers.arxiv_2609_23595.weighted_corr_boolean`
- **Lemma 6.1** (`lem:weighted-matrix`): `Papers.arxiv_2609_23595.evenOrthoMatrix_transpose_mul`, `oddOrthoMatrix_transpose_mul`, `weightedKernel_eq_mul_diag_mul`, `weightedKernel_block_frobenius_diff`
- **Lemma 6.2** (`lem:common-monomial-flag`): `Papers.arxiv_2609_23595.restrictedMonomial_mem_inter`, `linearIndependent_restrictedMonomial`, `posPart_ge_of_restrictedMonomial_ne_zero`, `commonFlagSubspace_le_inter`, `finrank_commonFlagSubspace`, `mem_commonFlagSubspace_support`
- **Chvátal's & Kleitman's conjectures** (§1): `Papers.arxiv_2609_23595.chvatal_conjecture`, `fishburn_flow_of_maximal_intersecting`, `kleitman_conjecture`
