# A Non-Autonomous Model for Parabolic Implosion (`arXiv:2601.16311v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies and minor convention clarifications observed in the source preprint `arXiv:2601.16311v1` (*A Non-Autonomous Model for Parabolic Implosion*, by Katelynn Huneycutt, Samantha Sandberg-Clark, and Liz Vivas), together with formal counterexamples and amended theorems in `Papers/arxiv_2601_16311/`.

### 1. Introduction statement of Theorem C at `z = 0` (Section 1)

- **Compiled statement**: Item (3) of Theorem C in the Introduction writes that `f_N ∘ f_{N-1} ∘ ⋯ ∘ f_1(z)` "does not converge to `z` for any `z`", whereas the Section 5 statement of Theorem C writes "does not converge pointwise to `z` for any `z ≠ 0`".
- **Note**: Because every factor `f_k(z) = ρ_k z / (1 - z)` fixes `z = 0`, the composition satisfies `f_N ∘ ⋯ ∘ f_1(0) = 0` for all `N` and hence converges trivially to `0` at `z = 0`.
- **Formal counterexample and repair**: Proved in [`thmC_at_zero_tendsto_zero`](Papers/arxiv_2601_16311/AdditiveMultiplicativeDiff.lean) (`f_N ∘ ⋯ ∘ f_1(0) = 0` for all `N`) and repaired for all `z ≠ 0` in [`thmC_part3`](Papers/arxiv_2601_16311/AdditiveMultiplicativeDiff.lean) and [`thm_C`](Papers/arxiv_2601_16311/AdditiveMultiplicativeDiff.lean).

### 2. Shifted-index identity in Lemma 6 (Section 7)

- **Compiled statement**: Lemma 6 states `r_{k+1} = q_k - s_{k-1}` when `ρ_k ≡ 1`, where `r_0 = r_1 = 1`, `q_0 = s_0 = 0`, `q_1 = s_1 = 1`, and `s_{k+1} = (2 - ε_{k+1}^2) s_k - s_{k-1}`.
- **Note**: Evaluating at `k = 1` gives `r_2 = (2 - ε_1^2) - 1 = 1 - ε_1^2`, whereas `q_1 - s_0 = 1 - 0 = 1`. The specialized identity inherited from Lemma 5 (with `ρ = 1, b_1 = 0`) is `r_k = q_k - s_{k-1}` for all `k ≥ 1`. Notice that in the proof of Theorem D, `r_N → -1` and `r_{N+1} → -1` require `r_N = q_N - s_{N-1} ≈ 0 - 1 = -1` and `r_{N+1} = q_{N+1} - s_N ≈ -1 - 0 = -1`, which match `r_k = q_k - s_{k-1}` rather than `r_{k+1} = q_k - s_{k-1}`.
- **Formal counterexample and repair**: [`exists_realPertR_succ_ne_sub_shifted`](Papers/arxiv_2601_16311/ChebyshevRecurrence.lean) exhibits `k = 1` with `ε_1 = 1` where `r_2 = 0 ≠ 1 = q_1 - s_0`, and [`addPertR_eq_sub_shifted`](Papers/arxiv_2601_16311/ChebyshevRecurrence.lean) / [`realPertR_eq_sub_shifted`](Papers/arxiv_2601_16311/ChebyshevRecurrence.lean) prove `r_k = q_k - s_{k-1}` for all `k ≥ 1`.

### 3. Missing prefactor in Azuma–Hoeffding bound in Lemma 9 (Section 7)

- **Compiled statement**: Lemma 9 states `P(|δ_n| ≥ λ_n) ≤ exp(-λ_n^2 N^(2(1+δ)) / (2 M^2 n))` and `P(|q_n - U_n| ≥ λ_n / sin θ) ≤ exp(-λ_n^2 N^(2(1+δ)) / (2 M^2 n))` for `λ_n > 0`.
- **Note**: Even for real martingale differences bounded by `c`, the two-sided Azuma–Hoeffding inequality carries a factor of `2` in front of the exponential (`2 exp(-λ^2 / (2 ∑ c_k^2))`); moreover, `δ_n` is complex-valued, so decomposing into real and imaginary parts gives prefactor `4` and denominator `4 M^2 n` (unless bounding the real martingale `sin θ (q_n - U_n)` directly, which gives prefactor `2`).
- **Formal counterexample and repair**: [`exists_counterexample_applyAzuma_literal`](Papers/arxiv_2601_16311/RandomMartingaleBounds.lean) constructs symmetric Rademacher perturbations (`±1`) with `M = 1`, `N = 2`, `n = 2`, `δ = 1`, `θ = π / 2`, and `λ_2 = 1 / 8`, where `|δ_2| = |q_2 - U_2| = 1 / 8` identically, so both tail probabilities equal `1 > exp(-1 / 16)`. The amended inequalities are proved in [`measureReal_pertDelta_ge_le`](Papers/arxiv_2601_16311/RandomMartingaleBounds.lean) (prefactor `4`, denominator `4 M^2 n`) and [`measureReal_abs_realPertQ_sub_chebU_ge_le`](Papers/arxiv_2601_16311/RandomMartingaleBounds.lean) (prefactor `2`, denominator `2 M^2 n`).

### 4. Exponent scaling and `δ ≤ 1 / 2` breakdown in Proposition 5 and Theorem D (Sections 1 and 7)

- **Compiled statements**: Proposition 5 asserts `O(N^(-(1+δ)/2))` error bounds with probability at least `1 - exp(-N^δ)` for every `δ > 0`, and its proof sets `λ_n = √(2n) N^(-(3/2 + δ/2))`. Theorem D asserts almost-sure convergence `f_N ∘ ⋯ ∘ f_1 → Id` on compact subsets of `ℂ` for every `δ > 0`, setting `d_k = -2π η_k / N^(2+δ) - η_k^2 / N^(2+2δ) + O(1/N^4)` at `x = 2 cos(π/N)`.
- **Discrepancies**:
  1. In Proposition 5, substituting `λ_n = √(2n) N^(-(3/2 + δ/2))` into Lemma 9 gives `λ_n / sin(π/N) ~ N^(-δ/2)` rather than `N^(-(1+δ)/2)` and exponent `λ_n^2 N^(2+2δ) / n = 2 N^(δ - 1)` instead of `N^δ`, which vanishes rather than diverges for `0 < δ < 1`. In fact, even when `d_k = ξ_k / N^(2+δ)` is centered, the variance satisfies `E[q_N^2] = ∑_{j=1}^{N-1} (N^(-(2+δ)) U_{N-j})^2 E[q_j^2] ≳ N^(1 - 2δ)` for symmetric Rademacher variables `ξ_k = ±1`, so when `0 < δ ≤ 1 / 2`, `E[q_N^2]` does not decay to `0` and stretched-exponential concentration at scale `N^(-(1+δ)/2)` cannot hold.
  2. In Theorem D, the quadratic term `-η_k^2 / N^(2+2δ)` is non-centered: for symmetric Rademacher perturbations `η_k = ±1`, `η_k^2 = 1`, shifting the recurrence parameter to `2 cos(φ_N) = 2 - π^2/N^2 - 1/N^(2+2δ)`. The shifted Chebyshev polynomial satisfies `U_N(2 cos φ_N) ≤ -c_1 N^(1 - 2δ)`, while the martingale fluctuation has `L^2` norm `O(N^(1/2 - δ))`. Consequently, for every `0 < δ ≤ 1 / 2`, `q_N` does not converge to `0` almost surely and `f_N ∘ ⋯ ∘ f_1` does not converge uniformly on compacts to `Id` almost surely.
- **Formal counterexamples and repair**:
  - [`exists_counterexample_prop_randombigO_of_le_half`](Papers/arxiv_2601_16311/RandomCounterexamples.lean) establishes `E[q_N^2] ≥ c N^(1 - 2δ)` and refutes stretched-exponential concentration at scale `N^(-(1+δ)/2)` on `ℕ → Bool` for every `0 < δ ≤ 1 / 2`.
  - [`exists_counterexample_thm_random_of_le_half`](Papers/arxiv_2601_16311/RandomCounterexamples.lean) constructs symmetric Rademacher perturbations on `ℕ → Bool` for every `0 < δ ≤ 1 / 2` where both `q_N → 0` a.s. and compact uniform convergence `parabolicCompMap → id` a.s. fail.
  - Restricting to `δ > 1 / 2` and choosing `λ_N = N^(-(3/4 + δ/2))` gives Azuma exponent `~ N^(δ - 1/2)` and error scale `N^(-(δ - 1/2)/2)`, repairing Proposition 5 in [`prop_randombigO_repaired`](Papers/arxiv_2601_16311/RandomImplosion.lean) and Theorem D in [`thm_random_repaired`](Papers/arxiv_2601_16311/RandomImplosion.lean).

### 5. Minor convention clarifications and edge cases

- **Uniform boundedness in Theorem B(5) (and Section 4 restatements of Theorem A(2), Theorem B(2), and Theorem B(5))**: The Introduction explicitly requires `c_k` to be uniformly bounded in Theorem A(2) and Theorem B(2), while Theorem B(5) (and the Section 4 restatements) leaves this standing assumption implicit from `[Viv20]`. Our formalization makes uniform boundedness explicit in [`thm_A_2`](Papers/arxiv_2601_16311/NonAutonomousImplosion.lean), [`thm_B_2`](Papers/arxiv_2601_16311/NonAutonomousImplosion.lean), and [`thm_B_5`](Papers/arxiv_2601_16311/NonAutonomousImplosion.lean).
- **Corollary 3 at `N = 2`**: The exponential sum `∑_{k=1}^{N-1} (C e^{2πik/N} / N^2) T_k` vanishes identically for all `N ≥ 3` ([`sum_expsums_mul_unpertT_eq_zero`](Papers/arxiv_2601_16311/PerturbedPolyLimits.lean)). At `N = 2` (where `ρ = -1` and `ρ^2 = 1`), the sum evaluates to `-C / 4` rather than `0`, and still satisfies the uniform `O(1 / N)` bound `‖∑_{k=1}^{N-1} (C e^{2πik/N} / N^2) T_k‖ ≤ ‖C‖ / (2N)` for all `N ≥ 2` ([`norm_sum_expsums_mul_unpertT_le`](Papers/arxiv_2601_16311/PerturbedPolyLimits.lean)).
- **Positivity of `sin θ` in Lemma 7 (`[Viv20, Lemma 4]`)**: The implicit hypothesis `0 < sin θ` is stated explicitly in [`abs_realPertQ_sub_chebU_le_of_sum_le`](Papers/arxiv_2601_16311/ChebyshevRecurrence.lean) and [`abs_addPertQ_sub_chebUC_le_of_sum_le`](Papers/arxiv_2601_16311/ChebyshevRecurrence.lean).

## Source & Attribution

- **Title**: *A Non-Autonomous Model for Parabolic Implosion*
- **Author(s)**: Katelynn Huneycutt, Samantha Sandberg-Clark, Liz Vivas
- **Copyright**: Copyright © 2026 Katelynn Huneycutt, Samantha Sandberg-Clark, Liz Vivas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.16311 (`arXiv:2601.16311v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Katelynn Huneycutt, Samantha Sandberg-Clark, and Liz Vivas's paper *A Non-Autonomous Model for Parabolic Implosion* (`arXiv:2601.16311v1`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.

All mathematical objects live inside `namespace Papers.arxiv_2601_16311`, modeling Möbius transformations on the Riemann sphere `OnePoint ℂ` via `GL (Fin 2) ℂ` (`OnePoint.instGLAction` and `OnePoint.affineChart`), Chebyshev polynomials of the second kind via `Polynomial.Chebyshev.S`, and random perturbations via `MeasureTheory` / `ProbabilityTheory` (`iIndepFun`, `Martingale`, `Measure.infinitePi`, and Azuma–Hoeffding concentration).

## Scope and Repaired Results

Every original definition, lemma, proposition, theorem, corollary, and example (Examples 1–6) in `arXiv:2601.16311v1` is formalized under standard Lean axioms. Classical background Theorem 1 (Lavaurs, 1989), cited in the Introduction for general parabolic germs `f(z) = z + z^2 + O(z^3)` and unused in the paper's proofs, is intentionally omitted as prior art. As documented in `## Formalization Notes`, the literal statements of four items in Section 7 (Lemma 6, Lemma 9, Proposition 5, Theorem D) and the Introduction phrasing of Theorem C require mathematical corrections or regime restrictions: each literal discrepancy is shown not to hold as stated by a formal counterexample, and the sharp amended theorems (including the `δ > 1 / 2` random regime) are proved.

## Module Inventory

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2601_16311.lean](Papers/arxiv_2601_16311/) | Root export | Publicly imports all 11 modules below |
| [`MobiusComposition`](Papers/arxiv_2601_16311/MobiusComposition.lean) | Section 2 (Lemma 1, Lemma 2, Corollary 1) | `mobiusGL`, `parabolicPerturbGL`, `parabolicCompMap`, `generalFormComposition`, `pertRec`, `polyQ`, `polyR`, `unpertT`, `shiftedPoly`, `recursivePoly_composition`, `onlyRho_composition`, `tendstoUniformlyOn_id_of_polyQ_polyR` |
| [`ChebyshevRecurrence`](Papers/arxiv_2601_16311/ChebyshevRecurrence.lean) | Section 7 preliminaries (Lemma 6, Lemma 7 / `[Viv20, Lemma 4]`) | `chebU`, `chebUC`, `addPertQ`, `addPertR`, `realPertQ`, `realPertR`, `realPertR_eq_sub_shifted`, `exists_realPertR_succ_ne_sub_shifted`, `sin_mul_realPertQ_sub_chebU`, `abs_realPertQ_sub_chebU_le_of_sum_le`, `abs_realPertQ_le_N_of_rpow_bound` |
| [`AdditiveChebyshev`](Papers/arxiv_2601_16311/AdditiveChebyshev.lean) | Additive Taylor bounds & Theorem B(4)–(5) / Theorem C(2) helpers | `abs_two_sub_sq_sub_two_cos_le`, `abs_two_mul_sin_half_sub_le`, `tendsto_addPertQ_R_of_additive_cubic`, `tendsto_addPertQ_R_of_additive_paired` |
| [`ChebyshevPerturbations`](Papers/arxiv_2601_16311/ChebyshevPerturbations.lean) | Section 3 (Example 1, Lemma 3, Lemma 4, Proposition 1, Proposition 2) | `exmp_basic_parabolicCompMap`, `pertRec_sub_unpertT_eq_sum`, `pertRec_quadratic_diff_bound`, `polyQ_cubic_bound`, `polyQ_quadratic_summation_bound` |
| [`PerturbedPolyLimits`](Papers/arxiv_2601_16311/PerturbedPolyLimits.lean) | Section 3 (Corollary 2, Corollary 3, Proposition 3, Lemma 5, Proposition 4) | `sum_consecutive_mul_unpertT_le`, `sum_expsums_mul_unpertT_eq_zero`, `norm_sum_expsums_mul_unpertT_le`, `polyQ_limits_of_pert`, `polyR_eq_sub_shifted`, `polyR_limits_of_pert` |
| [`NonAutonomousImplosion`](Papers/arxiv_2601_16311/NonAutonomousImplosion.lean) | Section 4 (Theorem A, Theorem B) | `thm_A_1`, `thm_A_2`, `thm_A_3`, `thm_A`, `thm_B_1`–`thm_B_5`, `thm_B`, `thm_A_1_autonomous_witness`, `thm_B_4_critical_witness` |
| [`AdditiveMultiplicativeDiff`](Papers/arxiv_2601_16311/AdditiveMultiplicativeDiff.lean) | Section 5 (Theorem C) & Section 1 | `thmCTheta`, `thmCRho`, `thmCEps`, `thmCConjGL`, `thmC_part1`, `thmC_part2`, `thmC_part3`, `thmC_at_zero_tendsto_zero`, `thm_C` |
| [`SkewProductBifurcations`](Papers/arxiv_2601_16311/SkewProductBifurcations.lean) | Section 6 (Examples 2–6) | `parabolicSkewStep`, `skewExmp_const`, `skewExmp_alternating`, `skewExmp_rotating`, `skewExmp_const_add`, `skewExmp_alternating_add` |
| [`RandomMartingaleBounds`](Papers/arxiv_2601_16311/RandomMartingaleBounds.lean) | Section 7 (Lemma 8, Lemma 9) | `pertDelta`, `genFiltration`, `martingale_pertDelta_rpow`, `measureReal_pertDelta_ge_le`, `measureReal_abs_realPertQ_sub_chebU_ge_le`, `exists_counterexample_applyAzuma_literal` |
| [`RandomImplosion`](Papers/arxiv_2601_16311/RandomImplosion.lean) | Section 7 (Proposition 5, Theorem D for `δ > 1 / 2`) | `iIndepFun_extend_zero`, `summable_exp_neg_mul_rpow`, `prop_randombigO_repaired`, `thm_random_repaired` |
| [`RandomCounterexamples`](Papers/arxiv_2601_16311/RandomCounterexamples.lean) | Section 7 (Proposition 5, Theorem D for `0 < δ ≤ 1 / 2`) | `exists_counterexample_prop_randombigO_of_le_half`, `exists_counterexample_thm_random_of_le_half` |

## Verification

All modules compile cleanly and pass all axiom checks under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module`.
