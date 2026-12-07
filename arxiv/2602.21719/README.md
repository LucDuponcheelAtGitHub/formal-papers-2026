# Prime-Weighted Interference Patterns Inspired by the Euler Product

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jouni J. Takalo, *Prime-Weighted Interference Patterns Inspired by the Euler Product* (`arXiv:2602.21719`).

## Source & Attribution

- **Title**: *Prime-Weighted Interference Patterns Inspired by the Euler Product*
- **Author(s)**: Jouni J. Takalo
- **Copyright**: Copyright © 2026 Jouni J. Takalo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.21719 (`arXiv:2602.21719v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, analytical propositions, asymptotic regime transitions, and explicit prime-cutoff counts in `arXiv:2602.21719` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no megatheorem axioms or open-conjecture hypotheses. Where the preprint invokes heuristic prime-density and quasi-random-phase arguments (Propositions 1–3), the formalization proves exact unconditional theorems via the Prime Number Theorem, Mertens' second theorem, Kronecker's simultaneous Diophantine approximation theorem, Bohr ergodic time averaging, and independent uniform-phase product integration.

All paper-specific declarations reside under `namespace Papers.arxiv_2602_21719` and are re-exported by `Papers/arxiv_2602_21719.lean`.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 2 (Definitions 1–3, Remark 1) | Raw prime cosine signal $S_{P,x}(t)$, phase-referenced signal $W_{N,x}(t)$, zero-like crossings, and strict local sign change | `Papers/arxiv_2602_21719/Basic.lean` | `rawPrimeCosSignal`, `phaseReferencedSignal`, `phaseReferencedSignal_zero_phase`, `IsZeroLikeCrossing`, `IsZeroLikeCrossing.exists_strict_sign_change`, `sqAmplitudeBudget`, `rmsSlopeSq`, `hasDerivAt_rawPrimeCosSignal` |
| Section 3 & Section 6.1 (Proposition 1, Figure 1) | Single-prime cosine minima, non-coincidence across distinct primes, subset phase-alignment bounds, Kronecker simultaneous alignment, non-degenerate well witness, and infinitely many zero-like crossings | `Papers/arxiv_2602_21719/Interference.lean` | `cos_mul_log_eq_neg_one_iff`, `ne_of_cos_mul_log_eq_neg_one`, `rawPrimeCosSignal_le_of_phase_alignment`, `phaseReferencedSignal_le_of_phase_alignment`, `exists_gt_simultaneous_phase_alignment`, `exists_nondegenerate_destructive_well_witness`, `infinite_isZeroLikeCrossing_rawPrimeCosSignal`, `isZeroLikeCrossing_rawPrimeCosSignal_two`, `exists_isZeroLikeCrossing_rawPrimeCosSignal_three_in_Ioo` |
| Section 4 (Integral heuristic) | Continuous prime-density integral $\int_2^P u^{-2x}/\log u\,\mathrm{d}u$, closed form at $x = 1/2$, high-energy asymptotics ($x < 1/2$), and Abel-summation remainder control | `Papers/arxiv_2602_21719/BalanceIntegral.lean` | `sqAmplitudeIntegral`, `sqAmplitudeIntegral_half`, `tendsto_sqAmplitudeIntegral_div_rpow_div_log`, `isEquivalent_sqAmplitudeIntegral_high_energy` |
| Section 4 (Proposition 2) | Squared-amplitude budget $B_P(x)$, asymptotic equivalence to `sqAmplitudeIntegral` for $x \le 1/2$, and the three regimes $x < 1/2$, $x = 1/2$, $x > 1/2$ | `Papers/arxiv_2602_21719/BalanceRegime.lean` | `isEquivalent_sqAmplitudeBudget_sqAmplitudeIntegral`, `isEquivalent_sqAmplitudeBudget_high_energy`, `eventually_rpow_le_sqAmplitudeBudget`, `isBigO_sqAmplitudeBudget_rpow`, `isEquivalent_sqAmplitudeBudget_half_log_log`, `abs_sqAmplitudeBudget_half_sub_log_log_le`, `tendsto_sqAmplitudeBudget_primeZeta`, `bddAbove_range_sqAmplitudeBudget_iff` |
| Section 5 (Mean-square slope expectations) | Unconditional Bohr ergodic time-averaged mean-square limits and exact independent uniform random-phase expectation | `Papers/arxiv_2602_21719/BohrExpectation.lean` | `tendsto_bohrMeanSq_deriv_rawPrimeCosSignal`, `tendsto_bohrMeanSq_rawPrimeCosSignal`, `integral_randomPhaseSlope_sq` |
| Section 5 (Proposition 3) | Continuous integral comparison $\frac{1}{2}\int_2^P u^{-2x}\log u\,\mathrm{d}u$ and three-regime RMS slope scaling ($x < 1/2$, $x = 1/2$, $x > 1/2$) | `Papers/arxiv_2602_21719/SlopeScaling.lean` | `rmsSlopeIntegral`, `rmsSlopeSqLimit`, `isEquivalent_rmsSlopeSq_rmsSlopeIntegral`, `isTheta_sqrt_rmsSlopeSq_of_lt_half`, `isTheta_sqrt_rmsSlopeSq_half`, `isTheta_sqrt_rmsSlopeSq_of_half_lt` |
| Section 6.2 (Remark 2, Figure 2) | Exact prime-cutoff counts $\pi(100) = 25$ and $\pi(10^6) = 78{,}498$ | `Papers/arxiv_2602_21719/PrimeCutoffs.lean` | `primeCounting_hundred`, `card_primesLE_hundred`, `primeCounting_million`, `card_primesLE_million` |

## Formalization Notes

None.
