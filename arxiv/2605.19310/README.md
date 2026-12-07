# A Fourier-Free Density-Increment Proof of Roth's Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mark Lewko's paper *A Fourier-Free Density-Increment Proof of Roth's Theorem* (`arXiv:2605.19310v1`, `arXiv:2605.19310v1`, `main_3.tex`). All definitions, lemmas, propositions, theorems, corollaries, and the Fourier remarks are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Fourier-Free Density-Increment Proof of Roth's Theorem*
- **Author(s)**: Mark Lewko
- **Copyright**: Copyright © 2026 Mark Lewko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19310 (`arXiv:2605.19310v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical statements and proofs in `main_3.tex` (`arXiv:2605.19310v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with every declaration placed inside `namespace Papers.arxiv_2605_19310` and built on canonical `Mathlib` and `PaperLib` carriers (`ThreeAPFree`, `rothNumberNat`, `Finset.range`, `ZMod`, `Nat.bertrand`, `Finset.arithProg`, `ZMod.dft`, and `AddCommGroup.gowersNorm`):

- **Preliminaries (`Defs.lean`)**: Bertrand prime `4N < m < 8N` (`exists_prime_four_mul_lt_lt_eight_mul`), balanced function `balancedFn`, autocorrelation `corrFn`, correlation energy `corrEnergy`, non-negativity of dilated correlations (`sum_corrFn_mul_nonneg`, `lem:pos` / `eq:positivity`), trilinear counting operator `trilinearOp`, modular progression sums `progSum` and `progSecondMoment`, and 3-AP rescaling along `Finset.arithProg` (`threeAPFree_rescale`, `card_filter_rescale`).
- **Energy Bounds (`Energy.lean`)**: `abs_trilinearOp_pow_four_le_min_corrEnergy` (`lem:lambda-energy`), `abs_trilinearOp_cube_sub_pow_four_le` (`lem:trilinear-discrepancy`), and `corrEnergy_balancedFn_ge` (`lem:energy`).
- **Modular Progression Increment (`ModularIncrement.lean`)**: `progSecondMoment_eq_sum_corrFn`, `sum_progSecondMoment_le`, and `sum_nonzero_progSecondMoment_sq_ge` (`lem:v-identity`, equations `eq:v-identity`, `eq:v-first-moment`, `eq:v-second-moment-nonzero`), and `exists_large_progSum_mod` (`lem:modular`, `eq:modular-increment`).
- **Rectification (`Rectification.lean`)**: `exists_arithProg_of_large_progSum` (`lem:rect`), lifting a dense modular progression to a long integer arithmetic progression `Finset.arithProg a₀ r L ⊆ Finset.range N`.
- **Main Results (`Main.lean`)**: `exists_arithProg_density_increment` (`prop:increment`), `threeAPFree_card_le_div_log_log_rpow` and `rothNumberNat_le_div_log_log_rpow` (`cor:quantitative`), `roth_theorem_threeAPFree` and `roth_theorem` (`thm:roth`), and concrete non-vacuity witnesses `threeAPFree_witness_range_16`, `not_threeAPFree_zero_one_two`, `roth_witness_example`, and `exists_nonvacuous_density_increment_input`.
- **Further Remarks (`Remarks.lean`)**: isolated Fourier and `U^2`-norm interpretation (`dft_corrFn`, `corrEnergy_eq_sum_dft_norm_pow_four`, `corrEnergy_eq_card_pow_three_mul_gowersNorm_two_pow_four`, and `sum_corrFn_mul_eq_dft` for `eq:fourier-positivity`) via `ZMod.dft`, `ZMod.sum_inner_dft_eq`, and `AddCommGroup.gowersNorm 2`, not imported by `Main.lean`.

## Module Map

- [Papers/arxiv_2605_19310.lean](Papers/arxiv_2605_19310/) — Root umbrella export for `Papers.arxiv_2605_19310`
- [Papers/arxiv_2605_19310/Defs.lean](Papers/arxiv_2605_19310/Defs.lean) — Preliminaries, `balancedFn`, `corrFn`, `corrEnergy`, `lem:pos`, `trilinearOp`, `progSum`, `Finset.arithProg` rescaling
- [Papers/arxiv_2605_19310/Energy.lean](Papers/arxiv_2605_19310/Energy.lean) — Section 4 energy bounds (`lem:lambda-energy`, `lem:trilinear-discrepancy`, `lem:energy`)
- [Papers/arxiv_2605_19310/ModularIncrement.lean](Papers/arxiv_2605_19310/ModularIncrement.lean) — Section 5 progression moments and modular density increment (`lem:v-identity`, `lem:modular`)
- [Papers/arxiv_2605_19310/Rectification.lean](Papers/arxiv_2605_19310/Rectification.lean) — Section 6 rectification to an integer arithmetic progression (`lem:rect`)
- [Papers/arxiv_2605_19310/Main.lean](Papers/arxiv_2605_19310/Main.lean) — Section 6–7 density increment (`prop:increment`), Roth's theorem (`thm:roth`), and quantitative bound (`cor:quantitative`)
- [Papers/arxiv_2605_19310/Remarks.lean](Papers/arxiv_2605_19310/Remarks.lean) — Section 8 Fourier and `U^2`-norm remarks (`eq:fourier-positivity`)
- [Formalization Notes](#formalization-notes) — Statement discrepancies log (`None.`)
