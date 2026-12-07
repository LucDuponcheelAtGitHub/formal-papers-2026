# Rotated Semicircle Laws for Permanental Roots of Gaussian Random Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Rotated semicircle laws for permanental roots of Gaussian random matrices*
by Renjie Feng and Dong Yao (`arXiv:2608.26038v1`), formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title:** Rotated semicircle laws for permanental roots of Gaussian random matrices
- **Authors:** Renjie Feng, Dong Yao
- **Copyright:** Copyright © 2026 Renjie Feng, Dong Yao (retained under CC BY 4.0)
- **Source:** `arXiv:2608.26038` (`math.PR`, 2026-08-26), <https://arxiv.org/abs/2608.26038>
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties:** Pursuant to Section 5 of CC BY 4.0
  (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original work is provided on an
  "as-is" and "as-available" basis, without representations or warranties of any kind.
- **Modifications / Adaptation Notice:** The Lean 4 modules (`Papers/arxiv-2608.26038.lean` and
  `Papers/arxiv-2608.26038/*.lean`) and accompanying documentation (`README.md`, including
  `## Formalization Notes` below) constitute an AI-generated formalization adapted from the source
  preprint `arXiv:2608.26038`, translating its mathematical definitions, lemmas, propositions,
  theorems, and proofs into Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Overview

For `β ∈ {1, 2}` and `N ≥ 1`, let `H_N` be an `N × N` random matrix drawn from the standard
Gaussian orthogonal ensemble (`β = 1`, GOE) or Gaussian unitary ensemble (`β = 2`, GUE), and let
`P_N(z) = Per(z I_N - H_N)` be its permanental characteristic polynomial with normalized empirical
zero counting measure `ν_{P_N} = N⁻¹ ∑_{j=1}^N δ_{ζ_{j,N}}` on `ℂ`.

The main theorem establishes that almost surely, as `N → ∞`, `ν_{P_N}` converges weakly in the
space of Borel probability measures on `ℂ` to `(m_i)_# μ_sc`, the pushforward of the standard
Wigner semicircle law `μ_sc` on `[-2, 2]` under multiplication by `i` onto the imaginary segment
`[-2i, 2i]`. Equivalently, for every bounded continuous function `f : ℂ → ℂ`, the normalized sum
of `f` over the permanental roots of `H_N` converges almost surely to
`(2π)⁻¹ ∫_{-2}^2 f(i x) √(4 - x²) dx`.

## Structure & TeX Correspondence

All declarations live in `namespace Papers.arxiv_2608_26038` and are re-exported by the umbrella
module `Papers/arxiv-2608.26038.lean`.

| TeX Item (`PermanentalRoots.tex`, `arXiv:2608.26038`) | Submodule | Main Lean Declarations |
|---|---|---|
| Section 1–4 definitions (Eqs. (1.1), (2.2), (2.3), (3.1), (3.3), (4.2), (4.3), (4.8)) | `Defs.lean` | `permCharPoly`, `zeroCountingMeasure`, `normZeroCountingMeasure`, `stdSemicircle`, `rotI`, `rotatedSemicircle`, `gaussianEnsembleLaw`, `herm2Measure`, `complexGaussMeasure`, `ZAlpha`, `ZAlphaBase`, `gammaPairLaw`, `JAlpha`, `gaussL2Sq`, `rotatedPoly`, `hermiteN`, `kappaBeta`, `scaledMonicHermite`, `scaledHermiteNorm`, `orthonormalHermiteN`, `hermiteDiagKernel`, `weightedSupNorm`, `weightedChebyshevNum` |
| Theorem 1.1 & joint hypothesis realization | `MainTheorem.lean` | `tendsto_normZeroCountingMeasure_permCharPoly`, `tendsto_normZeroCountingMeasure_rotatedSemicircle_iff_boundedCont`, `ae_forall_boundedContinuous_tendsto_roots_sum_permCharPoly`, `tendsto_roots_sum_permCharPoly_of_boundedContinuous`, `integral_rotatedSemicircle_eq_intervalIntegral`, `exists_gaussianEnsemble_seq_hasLaw` |
| Lemma 2.1 (Eq. (2.1)) & Lemma 2.2, `2 × 2` permanent identities, root rotation | `PermanentAlgebra.lean` | `permCharPoly_eq_sum_powerset`, `monic_permCharPoly`, `natDegree_permCharPoly`, `im_coeff_permCharPoly_eq_zero_of_isHermitian`, `exists_real_poly_permCharPoly_of_isHermitian`, `normSq_eval_rotatedPoly_ofReal`, `roots_eq_map_rotI_of_rotatedPoly`, `tendsto_normZeroCountingMeasure_of_rotatedPoly` |
| Complex Gaussian Wick pairing identities for permanent moments | `GaussianWick.lean` | Gaussian pairing identities used in the GUE and GOE two-point duality proofs |
| Proposition 2.3 (Eq. (2.4)) | `FyodorovGUE.lean`, `ScalarPermanentDuality.lean` | `integral_permCharPoly_mul_gue`, `hasLaw_integral_permCharPoly_mul_gue` |
| Proposition 2.4 (Eq. (2.5)) | `FyodorovGOE.lean`, `ScalarPermanentDuality.lean` | `integral_permCharPoly_mul_goe`, `hasLaw_integral_permCharPoly_mul_goe` |
| Lemma 2.5 & GUE `2 × 2` spherical reduction | `ScalarDuality.lean` | `ZAlpha_eq`, `ZAlpha_two`, `ZAlpha_four`, `ZAlphaBase_eq`, `ZAlpha_eq_mul_ZAlphaBase`, `integral_herm2Measure_per_diag_ix` |
| Proposition 2.6 (Eqs. (2.6)–(2.7)) | `ScalarPermanentDuality.lean` | `integral_goe_aux_per_diag_ix`, `integral_permCharPoly_ix_neg_ix_gue`, `integral_permCharPoly_ix_neg_ix_goe`, `hasLaw_integral_permCharPoly_ix_neg_ix_gue`, `hasLaw_integral_permCharPoly_ix_neg_ix_goe`, `integral_permCharPoly_ix_neg_ix_gaussianEnsembleLaw` |
| Lemma 3.1 (Eqs. (3.4)–(3.5)) & Theorem 3.2 (Eq. (3.10)) | `GaussianL2Norms.lean` | `hasSum_JAlpha`, `JAlpha_eq`, `integrable_gaussL2Sq_rotatedPoly_gaussianEnsembleLaw`, `hasLaw_integrable_gaussL2Sq_rotatedPoly`, `integral_gaussL2Sq_rotatedPoly_gaussianEnsembleLaw`, `hasLaw_integral_gaussL2Sq_rotatedPoly` |
| Eq. (4.4) (Stirling root limit), Lemma 4.1, Lemma 4.2 (Eqs. (4.6)–(4.7)) | `HermiteBounds.lean`, `MainTheorem.lean` | `tendsto_hermiteN_rpow_inv_two_mul`, `hermiteN_le_gaussL2Sq_of_monic`, `gaussL2Sq_eq_hermiteN_iff`, `exists_const_hermiteDiagKernel_le`, `norm_eval_mul_exp_le_of_natDegree_le`, `exists_const_sSup_hermiteDiagKernel_and_weightedSupNorm_le` |
| Theorem 4.3(a) (Eq. (4.9)) & semicircle potential | `WeightedChebyshev.lean` | `tendsto_weightedChebyshevNum_rpow_inv`, `logPotential_stdSemicircle_of_mem_Icc`, `log_excess_projReal4`, `integral_normZeroCountingMeasure_eq`, `integral_log_norm_normZeroCountingMeasure` |
| Semicircle equilibrium identification via monotone clamped-kernel suprema | `EquilibriumIdentification.lean` | `eq_stdSemicircle_of_logPotential_ge_on_Icc` |
| Theorem 4.3(b) (Eq. (4.10)) | `ExtremalZeros.lean` | `tendsto_normZeroCountingMeasure_of_weighted_extremal` |
| Theorem 4.4 & `κ_{β, N}` bounds | `MainTheorem.lean` | `tendsto_normZeroCountingMeasure_of_second_moment_excess`, `kappaBeta_one`, `kappaBeta_two`, `kappaBeta_le_nine_mul_sq` |

## Formalization Notes

- **Unconditional realization of random matrix sequences:** `exists_gaussianEnsemble_seq_hasLaw`
  constructs an explicit product probability space on which `(H_N)_{N ≥ 1}` satisfies
  `HasLaw (H_N) (gaussianEnsembleLaw β N) P` for every `N ≥ 1`, witnessing non-vacuity of the
  hypotheses in Theorem 1.1.
- **Self-contained potential-theoretic proof of Theorem 4.3:** Both parts of the specialized
  Saff–Totik theorem for the Gaussian weight `w(x) = e^{-x^2/4}` are proved directly in Lean 4
  without axiomatizing external potential-theory results, via clamped logarithmic potentials,
  subharmonic maximum principles, and resolvent inversion.
- **Axioms:** All results are proved using only standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
