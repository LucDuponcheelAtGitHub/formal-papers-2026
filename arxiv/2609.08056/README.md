# Energy Estimation of the Hamming Slice and its Applications (`arXiv:2609.08056v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Energy Estimation of the Hamming Slice and its Applications* (`arXiv:2609.08056v1`, 2026-09-07), proved without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Energy Estimation of the Hamming Slice and its Applications*
- **Author(s)**: Aniruddha Biswas, Jihun Hwang, Hemanta K. Maji, Ilya D. Shkredov, Xiuyu Ye
- **Copyright**: Copyright © 2026 Aniruddha Biswas, Jihun Hwang, Hemanta K. Maji, Ilya D. Shkredov, Xiuyu Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.08056 (`arXiv:2609.08056v1`, submitted 2026-09-07; `formalization.yaml` `updated_date: 2026-09-09`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate propositions and claims, carry-automaton identities, spectral-gap bounds, asymptotic lower and upper estimates, additive-combinatorial applications, shifted-window generalizations, Mersenne-prime pointwise bounds, and multiplicative subgroup comparison estimates in the compiled source (`intro.tex`, `prelims.tex`, `uniform-rep.tex`, `full-supp.tex`, `gen.tex`, `fig-one-addition.tex`, `fig-two-addition.tex`, `trace-upper-bound-any-n.tex`, `energy.tex`, `lower.tex`) are formalized in namespace `Papers.arxiv_2609_08056` (plus reusable matrix-theory prerequisites in `PaperLib.LinearAlgebra.Matrix.FrobeniusWielandt` and Chang's spectrum lemma in `PaperLib.Analysis.Fourier.ChangSpectrum`).

## Module Architecture

| Module | Mathematical Content |
| :--- | :--- |
| `Papers.arxiv_2609_08056` | Top-level entry module re-exporting all nine paper modules |
| `Papers.arxiv_2609_08056.Defs` | Modulus `N = 2^n - 1`, `ResidueRing n := ZMod (2^n - 1)`, Hamming weight and slices, unit dilates, representation counts, normalized discrete Fourier analysis (`eq:fourier-inversion`, `eq:parseval`, `eq:representation-fourier`, `eq:energy-fourier`, `eq:dilation-fourier`), carry and collision generating matrices |
| `Papers.arxiv_2609_08056.CarryAutomaton` | Explicit `2 × 2` and `4 × 4` generating matrices (`prop:matrix-B-def`, `fig:adder-automaton`, `fig:collision-automaton`), cyclic carry runs (`sec:trace-upper-bound-for-any-n`), trace upper bound and odd-`n` equality (`prop:trace-upper-bound-any-n`), baseline polynomial (`eq:baseline`) |
| `Papers.arxiv_2609_08056.SpectralGap` | Analytic dominant eigenvalue `Λ(u)` via Rouché separation and analytic implicit function theorem, fourth-order cancellation (`clm:cent-behavior`, `eq:close-behav`), and uniform far-region spectral gap via Frobenius–Wielandt rigidity (`clm:small-faraway`) |
| `Papers.arxiv_2609_08056.LowerBound` | Shifted-central slice `w_n = ⌊n / 2 + √n⌋₊`, binomial estimate (`clm:binom-lower`), MSB truncation (`clm:first-u`), hypergeometric vs. i.i.d. coupling (`clm:iid-u`), Euler product bound (`clm:ideal-est`), expectation lower bound (`clm:hypergeom-lower`), and optimal energy lower bound (`thm:lower`) |
| `Papers.arxiv_2609_08056.EnergyEstimate` | Four-torus Cauchy/Fourier orthogonality, close-region Gaussian integral (`clm:int-close`), far-region exponential integral (`clm:int-far`), uniform energy estimate (`thm:energy`), and two-sided optimality (`thm:lower`) |
| `Papers.arxiv_2609_08056.CentralWindow` | Central-window binomial asymptotics `|S_w| ≍_C N n^{-1/2}`, unit-orbit Parseval bounds, additive dissociation of `{2^j : 0 ≤ j < n - 1}` and `t * {2^j}`, and max-coefficient `M_w` obstruction at `t = -1` |
| `Papers.arxiv_2609_08056.Applications` | Uniform ternary representation bounds and `o(1)` limit (`thm:uniform-rep`), binary mixed fourth moment and near-full support (`thm:full-supp`), central-window energy/ternary/binary corollaries (`intro.tex:163-177`), Chang's inequality on `t Λ` (`intro.tex:205-211`), and joint non-vacuity checks |
| `Papers.arxiv_2609_08056.ShiftedWindow` | General shifted-window energy optimality for `n / 2 + a √n ≤ w ≤ n / 2 + b √n` (`intro.tex:147-156`), Mersenne-prime pointwise Parseval/Chang bounds (`intro.tex:211-215`), and joint non-vacuity check at `n = 5`, `w = 4` |
| `Papers.arxiv_2609_08056.SubgroupComparison` | Multiplicative subgroup comparison in `𝔽_pˣ` (`intro.tex:229-240`, Alon–Bourgain 2014 Lemma 2.7) and joint non-vacuity check at `p = 7` |
| `PaperLib.LinearAlgebra.Matrix.FrobeniusWielandt` | Paper-independent Frobenius–Wielandt comparison theorem (`thm:frobenius-wielandt`), diagonal-unitary rigidity characterization, spectral-radius continuity on `Matrix ι ι ℂ`, and `Fin 2` sharpness/attainment witnesses |
| `PaperLib.Analysis.Fourier.ChangSpectrum` | Paper-independent Chang's spectrum lemma (`AddChar.card_le_of_subset_largeSpectrum_of_addDissociated`) bounding dissociated subsets of the large Fourier spectrum |

## Paper-to-Lean Correspondence

| Paper Result (`arXiv:2609.08056`) | Formalized Lean Declaration(s) |
| :--- | :--- |
| Theorem 1 (`thm:uniform-rep`, `intro.tex`, `uniform-rep.tex`) | `uniform_repCount_three_unitDilate`, `uniform_repCount_three_unitDilate_tendsto`, `repCount_three_unitDilate_sub_main`, `l3_norm_le_l2_l4`, `norm_repCount_three_unitDilate_sub_le_l3`, `norm_repCount_three_unitDilate_sub_le_moments` |
| Theorem 2 (`thm:full-supp`, `intro.tex`, `full-supp.tex`) | `card_sdiff_repSupport_two_unitDilate_upper`, `card_repSupport_two_unitDilate_tendsto`, `mixedFourthMoment_upper`, `sum_repCount_two_unitDilate`, `sum_repCount_sq_two_unitDilate`, `card_repSupport_mul_sum_sq_ge`, `card_repSupport_two_unitDilate_lower` |
| Theorem 3 (`thm:energy`, `intro.tex`, `energy.tex`) | `excess_addEnergy_upper`, `nonzero_fourth_moment_upper` |
| Theorem 4 (`thm:lower`, `intro.tex`, `lower.tex`) | `excess_addEnergy_lower`, `nonzero_fourth_moment_lower`, `excess_addEnergy_optimal_asymp`, `nonzero_fourth_moment_optimal_asymp` |
| Shifted-window generalization (`intro.tex:147-156`) | `nonzero_fourth_moment_shiftedWindow_asymp`, `excess_addEnergy_shiftedWindow_asymp`, `excess_addEnergy_shiftedWindow_large_n` |
| Theorem 5 (`thm:frobenius-wielandt`, `energy.tex`) | `Matrix.IsIrreducible.spectralRadius_le_of_norm_le`, `Matrix.IsIrreducible.exists_diagonal_unitary_of_norm_eq_perronRoot`, `Matrix.IsIrreducible.exists_diagonal_unitary_of_spectralRadius_eq` (in `PaperLib.LinearAlgebra.Matrix.FrobeniusWielandt`) |
| Proposition 5.1 (`prop:matrix-B-def`, `gen.tex`) & Figures 1–2 | `IsCarryStep`, `adderGenMatrix_zero`, `adderGenMatrix_one`, `collisionGenMatrix_eq_kronecker_add`, `collisionMatrixFin4_eq_explicit` |
| Proposition 5.2 (`prop:trace-upper-bound-any-n`, `gen.tex`, `trace-upper-bound-any-n.tex`) | `addEnergy_le_coeff_trace_pow`, `addEnergy_eq_coeff_trace_pow_iff`, `addEnergy_eq_coeff_trace_pow_of_odd`, `IsCarryRun`, `bitVecVal_add_carry_eq`, `exists_closed_isCarryRun_iff`, `coeff_trace_pow_eq_sum_admissibleCarryPairs` |
| Ideal baseline & squeeze (`eq:baseline`, `energy.tex:27-32`) | `coeff_baselinePoly_pow`, `energy_sub_two_pow_baseline_bounds`, `energy_sub_modulus_baseline_bounds` |
| Claims 6.2–6.5 (`clm:int-close`, `clm:int-far`, `clm:cent-behavior`, `clm:small-faraway`, `energy.tex`) | `integral_close_estimate`, `integral_far_estimate`, `central_behavior`, `small_faraway` |
| Claims 7.1–7.5 (`clm:binom-lower`, `clm:hypergeom-lower`, `clm:first-u`, `clm:iid-u`, `clm:ideal-est`, `lower.tex`) | `binom_optimalWeight_asymp`, `hypergeom_expectation_lower`, `first_u_approx`, `iid_u_approx`, `idealProduct_lower_bound` |
| Section 1.1 central-window bounds (`intro.tex:161-177`) | `card_hammingSlice_centralWindow_asymp`, `sliceDensity_centralWindow_asymp`, `addEnergy_centralWindow_asymp`, `uniform_repCount_three_unitDilate_centralWindow`, `repCount_three_unitDilate_pos_centralWindow`, `card_sdiff_repSupport_two_unitDilate_centralWindow` |
| Section 1.2 Parseval, dissociation, Chang, Mersenne-prime, and `M_w` obstruction (`intro.tex:182-227`) | `sliceFourier_mul_two`, `mul_norm_sliceFourier_sq_le_sliceDensity`, `norm_sliceFourier_le_sqrt_sliceDensity_div`, `norm_sliceFourier_le_centralWindow_parseval`, `norm_sliceFourier_le_sqrt_sliceDensity_div_of_prime`, `norm_sliceFourier_le_centralWindow_parseval_of_prime`, `IsDissociated`, `not_isDissociated_fullOrbit`, `isDissociated_twoPowRange`, `isDissociated_unit_mul_twoPowRange`, `mul_norm_sliceFourier_sq_le_chang`, `norm_sliceFourier_le_chang`, `norm_sliceFourier_le_centralWindow_chang`, `norm_sliceFourier_le_chang_of_prime`, `norm_sliceFourier_le_centralWindow_chang_of_prime`, `maxNonzeroSliceFourier`, `abs_repCount_sub_le_maxNonzeroSliceFourier`, `norm_sliceFourier_optimalWeight_neg_one_lower`, `maxNonzeroSliceFourier_optimalWeight_lower`, `maxNonzeroSliceFourier_mul_sliceDensity_optimalWeight_lower` |
| Section 1.2 multiplicative subgroup comparison (`intro.tex:229-240`, Alon–Bourgain 2014 Lemma 2.7) | `mulSubgroupFinset`, `zmodUnitDilate`, `zmodRepCount`, `zmodRepSupport`, `mulSubgroup_charSum_bound`, `mulSubgroup_ternary_repCount_sub_le`, `mulSubgroup_card_sdiff_repSupport_le`, `mulSubgroup_card_sdiff_add_le` |
| Section 2 Fourier preliminaries (`eq:fourier-inversion`, `eq:parseval`, `eq:representation-fourier`, `eq:energy-fourier`, `eq:dilation-fourier`, `prelims.tex`) | `fourier_inversion`, `parseval_identity`, `sum_norm_fourierTransform_sq`, `sum_norm_setFourier_sq`, `repCount_eq_fourier_sum`, `addEnergy_eq_fourier_fourth_moment`, `addEnergy_eq_baseline_add_nonzero_fourth_moment`, `setFourier_unitDilate`, `sum_nonzeroResidues_unitMul` |
| Joint non-vacuity checks (`n = 5, w = 2`; `n = 5, w = 4`; `p = 7`) | `nonvacuity_hammingSlice_five_two`, `nonvacuity_shiftedWindow`, `nonvacuity_mulSubgroup` |

## Formalization Notes

None.
