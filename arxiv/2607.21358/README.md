# Formalization of *A Weighted Sum Formula for Double Eisenstein Series*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Henrik Bachmann's paper *A Weighted Sum Formula for Double Eisenstein Series* (`arXiv:2607.21358v1`).

## Source & Attribution

- **Title**: *A Weighted Sum Formula for Double Eisenstein Series*
- **Author(s)**: Henrik Bachmann
- **Copyright**: Copyright © 2026 Henrik Bachmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21358 (`arXiv:2607.21358v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, and theorems compile with zero `sorry`s and depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms.

- **Section 1 (Statements & Low-Weight Identities)**: Defines $\alpha_{a,b}$, states and proves Main Theorem A (`main_doubleEisenstein`) and Main Theorem B (`main_divisorSum`) for all $k \ge 6$, proves the multiple zeta value weighted sum formula (`weighted_sum_multipleZeta`), and verifies the explicit weight-$6, 7, 8, 9$ relations (`singleEisenstein_six` through `singleEisenstein_nine`).
- **Section 2 (Double-Shuffle Section & Proof of Main Theorem A)**: Formalizes the unnormalized weights $\mu_{i,k}$, the factorial normalization identities, the generating polynomial identity (`mu_generating_poly`), the restricted Gangl–Kaneko–Zagier coefficient criterion (`coefficient_criterion`), the Beta-integral evaluation (`integral_qPoly`), the double-shuffle span lemma (`weighted_ds_mem_span`), and the MZV weighted sum formula (`weighted_sum_multipleZeta`). Rather than introducing an axiom for the Bachmann–Tasaka shuffle-regularized double-shuffle relations $G^\shuffle(\mathrm{ds}(u,v)) = 0$, Main Theorem A (`main_doubleEisenstein`) is proved unconditionally under standard Lean axioms by combining the Gangl–Kaneko–Zagier Fourier expansions (`PaperLib.NumberTheory.MultipleEisenstein.FourierExpansion`), `weighted_sum_multipleZeta`, `main_divisorSum`, and polynomial cancellation of the depth-$1$ correction terms (`mu_fourier_cancellation_poly`), matching the equivalence noted in Section 1 of the paper.
- **Section 3 (Direct Proof of Main Theorem B)**: Formalizes the bivariate generating series differential operator $\mathcal{L} = \partial_X \partial_Y (\partial_X - \partial_Y)^2$ on $\mathbb{C}[[X,Y]]$, the transformed operator $\partial_U \partial_V^2 (\partial_U + \partial_V)$, annihilation of diagonal series (`diffOpL_eq_zero_of_choose_mul`), the substitution chain rules (`diffOpL_subst_XY_X`, `diffOpL_subst_XY_Y`), the relation $\mathcal{A} - \mathcal{B} = \frac{1}{2}\mathcal{D}$ (`calA_sub_calB_eq`), the quartic power-sum identity (`power_sum_weighted_identity`), and Main Theorem B (`main_divisorSum`).

## Module Inventory

| Source Section / Content | Module | Key Declarations |
| :--- | :--- | :--- |
| Supporting Carriers & Fourier Expansions | `PaperLib.NumberTheory.MultipleEisenstein.{Basic,DoubleShuffle,DivisorSeries,DivisorGeneratingSeries,FourierExpansion}` | `multipleEisensteinSeries`, `singleEisenstein`, `doubleEisenstein`, `hoffmanDescZ`, `hoffmanDescStuffle`, `hoffmanDescDs`, `gSeries`, `singleGSeries`, `doubleGSeries`, `singleEisenstein_eq_fourier`, `doubleEisenstein_eq_fourier` |
| Weights & Generating Polynomial ($\S 1$–$\S 2$) | [Weights.lean](Papers/arxiv_2607_21358/Weights.lean) | `mu`, `alpha`, `alpha_eq_mu_div`, `alpha_eq_factorial_mul_mu`, `mu_generating_poly`, `alpha_3_3`–`alpha_7_2` |
| Restricted Double Shuffle & MZV Weighted Sum ($\S 2$) | [DoubleShuffleSection.lean](Papers/arxiv_2607_21358/DoubleShuffleSection.lean) | `coeffPoly`, `pkMap`, `qPoly`, `cCoeff`, `pkMap_descZ_stuffle_pair`, `pkMap_descZ_shuffle`, `integral_pow_mul_one_sub_pow`, `integral_qPoly`, `coefficient_criterion`, `weighted_ds_mem_span`, `weighted_sum_multipleZeta` |
| Divisor-Sum Identity & Main Theorem B ($\S 3$) | [DivisorSumIdentity.lean](Papers/arxiv_2607_21358/DivisorSumIdentity.lean) | `diagCoeffSum`, `diffOpL`, `diffOpA`, `calA`, `calB`, `calD`, `diffOpL_eq_zero_of_choose_mul`, `calA_sub_calB_eq`, `calA_sub_calB_eq_sum_mu`, `power_sum_weighted_identity`, `half_calD_eq_gCoeffOne`, `main_divisorSum` |
| Double Eisenstein Weighted Sum & Main Theorem A ($\S 1$, $\S 2$) | [DoubleEisensteinIdentity.lean](Papers/arxiv_2607_21358/DoubleEisensteinIdentity.lean) | `mu_fourier_cancellation_poly`, `mu_fourier_cancellation_coeff`, `main_doubleEisenstein`, `singleEisenstein_six`, `singleEisenstein_seven`, `singleEisenstein_eight`, `singleEisenstein_nine` |
| Umbrella Import | [arxiv-2607.21358.lean](Papers/arxiv_2607_21358/) | Re-exports all paper modules under `Papers.arxiv_2607_21358` |
| Formalization Notes | [Formalization Notes](#formalization-notes) | `None.` |

## Formalization Notes

None.
