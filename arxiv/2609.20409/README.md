# The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant Step-Sizes (`arXiv:2609.20409v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant Step-Sizes*
- **Author(s)**: Djamel Rassem Lamouri, Dorian Baudry, Nicolas Gast
- **Copyright**: Copyright © 2026 Djamel Rassem Lamouri, Dorian Baudry, Nicolas Gast (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20409 (`arXiv:2609.20409v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, assumptions (`A.1`–`A.4`, `B.1`), theorems
(Theorems 1–4), supporting lemmas (Lemmas 1–8), timescale-separation corollaries, lower-bound
constructions, illustrative TTSA models (Appendix F), and joint non-vacuity witnesses of
Lamouri, Baudry, and Gast (`arXiv:2609.20409v1`) in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`EuclideanSpace`, `Matrix`, `Matrix.IsHurwitzStable`, `Matrix.IsUnichain`,
`MeasureTheory.Filtration`, `MeasureTheory.condExp`, `ContDiff`, `fderiv`, `iteratedFDeriv`).
All declarations live inside `namespace Papers.arxiv_2609_20409`.

Numerical simulation figures in Section 6 (`Sections/experiments.tex`) and Appendix F
(`Sections/Appendix_Sections/illustrations.tex`) are empirical plots; the underlying mathematical
models (the smooth 4-state Markovian model in Appendix F.1, the deterministic ratio example in
Appendix F.2, and the 2D circle model in Appendix F.2) and their structural properties are
formalized in `Illustrations.lean` and `MSEDecayExamples.lean`.

## Module Structure & Theorem Map

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2609_20409.*`) | Module |
|---|---|---|---|
| TTSA update recursion, MSE & bias metrics, `A.1`–`A.4`, `B.1` | `Sections/settings_assumptions.tex`, `Sections/bias.tex` | `IsTTSARecursion`, `mseX`, `mseY`, `biasX`, `biasY`, `AssumptionA1`–`AssumptionA4`, `AssumptionB1` | `Defs.lean` |
| Lemma 5 (fast Lyapunov contraction) | `Sections/Appendix_Sections/lemmas.tex:451` (Appendix E) | `lyapunov_fast_contraction` | `LyapunovContraction.lean` |
| Lemma 6 (slow Lyapunov contraction) | `Sections/Appendix_Sections/lemmas.tex:524` (Appendix E) | `lyapunov_slow_contraction` | `LyapunovContraction.lean` |
| Lemma 3 (uniform Riccati bound) | `Sections/Appendix_Sections/lemmas.tex:322` (Appendix E) | `uniform_bound_riccati` | `RiccatiSylvester.lean` |
| Lemma 4 (uniform Sylvester bound) | `Sections/Appendix_Sections/lemmas.tex:399` (Appendix E) | `uniform_bound_sylvester`, `sylvesterEps2Paper_counterexample` | `RiccatiSylvester.lean` |
| Lemma 1 (trajectory and regularity bounds) | `Sections/Appendix_Sections/lemmas.tex:4` (Appendix E) | `lemma_bounds`, `erratum2_equilibrium_lipschitz_counterexample`, `erratum2_avgSlowField_lipschitz_counterexample` | `ProblemBounds.lean` |
| Lemma 2 (Markovian Poisson MSE bounds) | `Sections/Appendix_Sections/lemmas.tex:40` (Appendix E) | `lemma_poisson_mse_fast`, `lemma_poisson_mse_slow` | `PoissonMarkov.lean` |
| Theorem 1 (non-asymptotic fast and slow MSE bounds) | `Sections/mse.tex:7` (Section 4.1, Appendix B) | `thm_mse_fast`, `thm_mse_slow`, `thm_mse` | `MSE.lean` |
| MSE timescale-separation corollary (`β ≤ α^{3/2}`) | `Sections/mse.tex:86` (Section 4.2) | `corollary_mse_timescale_sep` | `MSEDecayExamples.lean` |
| Lemma 8 (exponentially weighted MSE sum) | `Sections/Appendix_Sections/lemmas.tex:784` (Appendix E) | `lemma_exp_sum_mse` | `MSEDecayExamples.lean` |
| Deterministic `Ω(β²/α²)` ratio example | `Sections/Appendix_Sections/illustrations.tex:91` (Appendix F.2) | `ratioExample*` | `MSEDecayExamples.lean` |
| Theorem 2 (MSE lower bound) & Theorem 4 (MSE and bias lower bounds) | `Sections/mse.tex:113`, `Sections/Appendix_Sections/lower_bound.tex:4` (Appendix C) | `thm_lower_bound_mse`, `thm_lower_bound` | `LowerBound.lean` |
| Bias thresholds `α*, β*, ω*` & uniform resolvent bounds | `Sections/appendix.tex:55`, `Sections/Appendix_Sections/lemmas.tex:598` (Appendices A & E) | `biasAlphaStar`, `biasBetaStar`, `biasOmegaStar`, `l2_opNorm_inv_one_sub_fast_perturbed_le` | `PoissonBias.lean`, `PoissonBiasSums.lean` |
| Lemma 7 (Markovian Poisson bias sums) | `Sections/Appendix_Sections/lemmas.tex:598` (Appendix E) | `lemma_bias_poisson` | `PoissonBiasConstants.lean` |
| `C²` Taylor remainders & Riccati/Sylvester bias recursions | `Sections/Appendix_Sections/proof_thm_bias.tex` (Appendix D) | `norm_taylorRemFast_le`, `norm_taylorRemSlow_le`, `sylvesterBiasFast`, `sylvesterBiasSlow` | `BiasRecursion.lean`, `BiasConstants.lean`, `BiasBounds.lean` |
| Theorem 3 (non-asymptotic bias bound) & `β ≤ α^{3/2}` corollary | `Sections/bias.tex:21`, `Sections/bias.tex:291` (Section 5, Appendix D) | `thm_bias_of_solutions`, `thm_bias`, `thm_bias_original_coords`, `corollary_bias_timescale_sep` | `Bias.lean` |
| Transient decay exponent counterexamples for Theorem 3 & Appendix D MSE-sum bound | `Sections/bias.tex:28`, `Sections/Appendix_Sections/proof_thm_bias.tex:1360` | `erratum3_bias_transient_counterexample`, `erratum3_sequence_sum_mse_counterexample` | `BiasCounterexample.lean` |
| Appendix F illustrative models (smooth 4-state model & 2D circle model) | `Sections/Appendix_Sections/illustrations.tex:20,130` (Appendix F) | `illus1*`, `illus2*`, `illus2_not_assumptionA4` | `Illustrations.lean` |
| Joint non-vacuity witnesses for Theorems 1 and 3 | `Sections/mse.tex:7`, `Sections/bias.tex:21` | `thm_mse_nonvacuity`, `thm_bias_nonvacuity` | `NonVacuity.lean` |

## Formalization Notes

Three minor, repairable discrepancies in `arXiv:2609.20409v1` were identified during formalization
(items 1–3 below); in each case we provide a concrete counterexample to the literal printed formula
under all standing hypotheses, prove the sharp repaired version, and establish all downstream
results on the repaired quantities. Three additional minor technical clarifications made during
formalization are documented in items 4–6:

1. **Factor of 2 in the Sylvester ball threshold `ε₂*` (Lemma 4, Appendix E)**:
   In `Sections/Appendix_Sections/lemmas.tex:402` (the Sylvester ball-invariance condition in
   Lemma 4, propagated to `ω*` in `Sections/appendix.tex:70`), the printed formula
   `ε₂* = (‖J_{yy}‖‖J_{xx}⁻¹‖ + 2(R_ric + ‖U₀‖)‖J_{yx}‖‖J_{xx}⁻¹‖)⁻¹` omits an overall factor of
   `2` in the denominator needed for the fixed-point map to preserve the closed ball of radius
   `ε R_syl`. In `RiccatiSylvester.lean`,
   `Papers.arxiv_2609_20409.sylvesterEps2Paper_counterexample` constructs a `1 × 1` Hurwitz
   system (`J_{xx} = 1`, `J_{xy} = 0`, `J_{yx} = 1`, `J_{yy} = 2`, `R_U = 1/2`, `U = 0`,
   `ε = 3/10`) satisfying all hypotheses of Lemma 4 with `ε < ε₂*` for which the unique Sylvester
   solution `X = -3/4` lies outside the ball of radius `ε R_syl = 3/5`. Adding the factor of `2`
   in the denominator (`Papers.arxiv_2609_20409.sylvesterEps2`) restores ball invariance and
   Lemma 4 (`Papers.arxiv_2609_20409.uniform_bound_sylvester`), and is used in `biasOmegaStar`.

2. **Stationary-distribution Lipschitz contribution in `h` and `ḡ` (Section 3 & Appendix B)**:
   In `Sections/settings_assumptions.tex:125-131` and
   `Sections/Appendix_Sections/proof_thm_mse.tex:415-421, 658-659` (Appendix B), the Lipschitz
   constants of the fast equilibrium map `h` and the averaged slow field `ḡ` are written as
   `L_h = L_f / μ_f` and `L_g`, omitting the contribution of the state-dependent stationary
   distribution `π_{(x,y)}` when the kernel Lipschitz constant `L_K > 0`. In
   `ProblemBounds.lean`,
   `Papers.arxiv_2609_20409.erratum2_equilibrium_lipschitz_counterexample` and
   `Papers.arxiv_2609_20409.erratum2_avgSlowField_lipschitz_counterexample` construct explicit
   two-state unichain systems satisfying `A.1`–`A.4` where `‖h(y₁) - h(y₂)‖ > (L_f / μ_f)‖y₁ - y₂‖`
   and `‖ḡ(x, y) - ḡ(h(y), y)‖ > L_g ‖x - h(y)‖`. Including the stationary-distribution drift term
   (`lipAvgFast`, `lipH = lipAvgFast / μ_f`, `lipAvgSlow`) recovers the exact printed constants
   whenever `L_K = 0` (`mseConstD1_eq_of_LK_zero`, `mseConstD2_eq_of_LK_zero`) and yields valid
   non-asymptotic MSE and bias bounds for all `L_K ≥ 0` (`thm_mse`, `thm_bias`).

3. **Slow vs. fast transient decay exponent on `MSE^x_0` in Theorem 3 (Section 5 & Appendix D)**:
   In `Sections/bias.tex:28` (Theorem 3's transformed bias bound) and
   `Sections/Appendix_Sections/proof_thm_bias.tex:1360` (Appendix D's exponentially weighted
   MSE-sum bound), the transient coupling term from the initial fast MSE `MSE^x_0` carries the
   fast exponent `exp(-α ĉ (k - 1))`. Because the slow MSE bound in Theorem 1 couples `MSE^x_0`
   into `MSE^y_j` with the slower rate `(1 - (α μ_f ∧ β μ_g))^j`, a fast exponent
   `exp(-α ĉ (k - 1))` cannot dominate the nonlinear Taylor remainder contribution uniformly over
   small `β ≪ α`. In `BiasCounterexample.lean`,
   `Papers.arxiv_2609_20409.erratum3_bias_transient_counterexample` and
   `Papers.arxiv_2609_20409.erratum3_sequence_sum_mse_counterexample` construct a smooth
   one-dimensional deterministic nonlinear TTSA system (`f(x, y) = x`,
   `g(x, y) = y - x² / (2(1 + x²))` on `[0, 1]²`) satisfying `A.1`–`A.4` and `B.1` for which
   both the printed Theorem 3 bias bound and the Appendix D MSE-sum bound fail for every choice of
   step-size-independent constants with `ĉ > 0`. Replacing `exp(-α ĉ (k - 1))` by the slow
   transient decay factor `exp(-β ĉ (k - 1))` (`biasTransientDecayRate`) repairs the bound without
   changing the asymptotic bias order `O(α + β² / α²)` (`thm_bias`, `thm_bias_original_coords`,
   `corollary_bias_timescale_sep`).

4. **Euclidean operator norm `‖J_{yx}‖` in Lemma 5 and `α*` (Appendices A & E)**:
   In Lemma 5 (fast Lyapunov contraction, `Sections/Appendix_Sections/lemmas.tex:451`) and the
   associated step-size threshold `α*` (`Sections/appendix.tex:40`), the source writes the
   Lyapunov-induced norm `‖J_{yx}‖_L²` for the rectangular `d_y × d_x` Jacobian block `J_{yx}`
   (whereas `L` is `d_x × d_x`). The formalization uses the well-typed Euclidean operator norm
   `‖J_{yx}‖²` in `Papers.arxiv_2609_20409.fastAlphaStar`, `Papers.arxiv_2609_20409.biasAlphaStar`,
   and `Papers.arxiv_2609_20409.lyapunov_fast_contraction`, which is what the perturbation proof
   uses.

5. **Compact domain `𝒳 × 𝒴` for Poisson-potential Lipschitzness in Lemma 1, item 8 (Appendix E)**:
   Lemma 1 item 8 (`Sections/Appendix_Sections/lemmas.tex:4`) informally states Lipschitz
   continuity of the Poisson-equation potentials on `ℝ^{d_x} × ℝ^{d_y}`. When the Markov kernel
   depends on the state (`L_K > 0`), uniform Lipschitzness of the Poisson potentials relies on the
   compactness of the invariant state space `𝒳 × 𝒴` from Assumption `A.1`. The formalization
   (`Papers.arxiv_2609_20409.poissonPotential_fast_lipschitz`,
   `Papers.arxiv_2609_20409.poissonPotential_slow_lipschitz`, and
   `Papers.arxiv_2609_20409.lemma_bounds`) states and proves item 8 on `𝒳 × 𝒴`, which is the
   exact domain used by all downstream MSE and bias proofs.

6. **Regularity, positive-dimension, and continuity clarifications (`Defs.lean`, `MSE.lean`, `Bias.lean`)**:
   - In Assumption `B.1` (`Sections/bias.tex:6`), *"at least two times differentiable and their
     second derivatives are bounded operators"* is formalized in `Papers.arxiv_2609_20409.AssumptionB1`
     as `ContDiff ℝ 2` with uniformly bounded `iteratedFDeriv ℝ 2`.
   - `Papers.arxiv_2609_20409.thm_bias_of_solutions`, `Papers.arxiv_2609_20409.thm_bias`,
     `Papers.arxiv_2609_20409.thm_bias_original_coords`, and
     `Papers.arxiv_2609_20409.corollary_bias_timescale_sep` carry `[Nonempty ι_x] [Nonempty ι_y]`,
     matching the positive ambient Euclidean dimensions `d_x, d_y ≥ 1` of `ℝ^{d_x}, ℝ^{d_y}`
     needed for positive Lyapunov matrix norms (`‖L‖ > 0`, `‖G‖ > 0`) and strictly positive
     step-size thresholds (`biasAlphaStar`, `biasBetaStar`, `biasOmegaStar`).
   - Consistent with `Sections/Appendix_Sections/lemmas.tex:52`,
     `Papers.arxiv_2609_20409.thm_mse_fast` assumes joint continuity of `g(·, ·, ξ)` in place of
     full Assumption `A.4` (whereas `thm_mse_slow` and `thm_mse` assume `A.4`).
