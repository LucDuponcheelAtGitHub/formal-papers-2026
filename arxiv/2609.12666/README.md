# Exact Calibration of Structural Models via Time-Change

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`sorry`-free, proved under standard Lean axioms) of Frédéric Vrins and Damiano Brigo, *Exact calibration of structural models via time-change* (`arXiv:2609.12666v2`).

## Source & Attribution

- **Title**: *Exact calibration of structural models via time-change*
- **Author(s)**: Frédéric Vrins, Damiano Brigo
- **Copyright**: Copyright © 2026 Frédéric Vrins, Damiano Brigo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12666 (`arXiv:2609.12666v2`); arXiv q-fin.MF (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers every mathematical definition, assumption, lemma, theorem, corollary, remark, and appendix proof in Sections 1–4 and Appendices A.1–A.3 of `arXiv:2609.12666v2` (compiled source `Note_arxiv_v2.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General Time-Change Calibration (`Papers/arxiv-2609.12666/Clock.lean`)**:
   - First-passage times below constant levels and deterministic time-dependent barriers (`firstPassageBelow`, `barrierFirstPassage`), running infima (`runningInf`), and survival curves (`fptSurvival`, `barrierSurvival`) linked to `ProbabilityTheory.processRunningMax` and `ProbabilityTheory.levelPassageTime`.
   - Deterministic clocks (`IsClock`, `IsClockWeak`, `IsClockRate`) and their characterization `isClock_iff_isClockWeak_and_ae_deriv_pos` via Lebesgue differentiation and the fundamental theorem of calculus for absolutely continuous functions.
   - Time-changed running-infimum identity (`runningInf_clockTimeChange_eq`, `fptSurvival_clockTimeChange_eq`).
   - Regular survival functions (`IsRegularSurvival`), hazard rates and exponential reconstruction (`hazardRate`, `cumHazard`, `IsRegularSurvival.eq_exp_neg_cumHazard`), precomposition invariance (`IsRegularSurvival.comp_isClock`), absolute continuity and differentiability of survival inverses (`survivalInv`) via pushforward measures, and existence, uniqueness, and almost-everywhere derivative of the implied clock (`impliedClock`, `exists_unique_impliedClock_isClock`).
2. **Brownian Motion Calibration & Natural-Timescale Diffusion (`Papers/arxiv-2609.12666/BrownianCalibration.lean`)**:
   - Reflection-principle survival law `bmSurvival k t = 2 Φ(-k / √t) - 1` (`fptSurvival_brownian_eq`) and its regularity (`isRegularSurvival_bmSurvival`).
   - Closed-form Brownian implied clock `bmImpliedClock G k t = (k / Φ⁻¹((1 + G(t)) / 2))²` (`bmImpliedClock_eq_impliedClock`, `isClock_bmImpliedClock`, `fptSurvival_clockTimeChange_bmImpliedClock`).
   - Deterministic time-change representation of Brownian Itô integrals via Paul Lévy's martingale characterization (`isBrownianReal_itoIntegral_timeChange`, `fptSurvival_itoIntegral_eq`), yielding exact natural-timescale calibration `fptSurvival_bmCalibratedDiffusion_eq` for `S_t = ∫_0^t σ(s) dB_s`.
   - Local square-integrability `∫_0^T σ²(t) dt = Θ_k^{G,W}(T) < ∞` (`integral_bmCalibratedVol_sq_eq_bmImpliedClock`, `memLp_bmCalibratedVol`) for every regular survival curve `G`, and short-end volatility explosion `σ²(t) → +∞` as `t → 0⁺` whenever `lim_{t ↓ 0} h(t) = h₀ > 0` (`tendsto_bmCalibratedVol_sq_nhdsGT_zero`).
3. **Drifted Brownian Latent Models (`Papers/arxiv-2609.12666/DriftedBrownian.lean`)**:
   - Running-infimum survival law `driftedBmSurvival μ k t` (`fptSurvival_driftedBrownian_eq`) via the inverse Gaussian hitting law.
   - Sign-of-drift regularity dichotomy: regularity for `μ ≤ 0` (`isRegularSurvival_driftedBmSurvival`) versus defective hitting probability `P(τ = ∞) = 1 - exp(2 μ k) > 0` for `μ > 0` (`tendsto_driftedBmSurvival_atTop_of_pos`, `not_isRegularSurvival_driftedBmSurvival_of_pos`, `prob_firstPassageBelow_driftedBrownian_eq_top_of_pos`).
   - Time-changed drifted Brownian calibration (`driftedBmImpliedClock`, `fptSurvival_clockTimeChange_driftedBmImpliedClock`), natural-timescale SDE representation (`fptSurvival_driftedDiffusion_eq`), and scaling invariance of `μ t + γ W_t` (`firstPassageBelow_scaledDriftedBrownian_eq`, `fptSurvival_scaledDriftedBrownian_eq`).
4. **AT1P Structural Model, SBTV Scenario Mixtures & Piecewise-Constant Volatility (`Papers/arxiv-2609.12666/AT1PCalibration.lean`)**:
   - Cancellation of risk-free rate `r` and payout ratio `p` in the AT1P firm-value/barrier inequality (`at1pFirmValue_le_at1pBarrier_iff`, `barrierFirstPassage_at1p_eq_firstPassageBelow`) and identification of `G^{AT1P}(t)` with `G_{\log(K_0/S_0)}^{\tilde{W}}(\Sigma^2(t))` (`at1pSurvival_eq_explicit`, `barrierSurvival_at1p_eq`).
   - Time-changed constant-volatility AT1P calibration (`barrierSurvival_clockTimeChange_at1pConstVol_eq`), exact continuous AT1P calibration via `Σ^2(t) = Θ_{\log(K_0/S_0)}^{G,\tilde{W}}(t)` (`at1pSurvival_calibrated_eq`), and short-end implied variance explosion (`tendsto_driftedBmImpliedClockRate_nhdsGT_zero`).
   - Regularity of scenario-averaged SBTV survival curves (`sbtvScenarioSurvival`, `isRegularSurvival_convex_comb`, `isRegularSurvival_sbtvMixture`).
   - Existence of a strictly positive piecewise-constant volatility schedule on any grid `0 = t_0 < t_1 < \dots < t_n` matching any regular survival curve `G` at every grid point `t_i` (`pwcGridClock`, `pwcGridVol`, `integral_pwcGridVol_sq_eq`, `pwcAT1P_grid_fit`).

Section 5 of the paper consists of Monte Carlo simulation illustrations and does not state additional mathematical theorems.

## Module Map

- `Papers/arxiv-2609.12666.lean` — Top-level umbrella module re-exporting all formalization modules.
- `Papers/arxiv-2609.12666/Clock.lean` — First-passage survival, deterministic clocks, regular survival curves, hazard reconstruction, and implied clock existence/uniqueness (Sections 1–2).
- `Papers/arxiv-2609.12666/BrownianCalibration.lean` — Brownian reflection survival law, closed-form implied clock, natural-timescale diffusion calibration, short-end volatility explosion, and local square-integrability (Section 3 & Appendix A.1).
- `Papers/arxiv-2609.12666/DriftedBrownian.lean` — Drifted Brownian survival curve, drift-sign regularity dichotomy, implied clock calibration, and scaling invariance (Section 4.1).
- `Papers/arxiv-2609.12666/AT1PCalibration.lean` — AT1P time-change equivalence, continuous and time-changed constant-volatility calibration, SBTV random-barrier scenario mixtures, and piecewise-constant grid calibration (Sections 4.2–4.3 & Appendices A.2–A.3).

## Source-to-Lean Correspondence

| Source Reference | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Eqs. (1)–(4) (First-passage time and survival curves) | `runningInf`, `firstPassageBelow`, `barrierFirstPassage`, `fptSurvival`, `barrierSurvival` |
| Section 2, Definition 1 (Deterministic clock) | `IsClockWeak`, `IsClockRate`, `IsClock`, `isClock_iff_isClockWeak_and_ae_deriv_pos` |
| Section 2, Lemma 1 (Eq. (5), Time-changed running infimum) | `clockTimeChange`, `runningInf_clockTimeChange_eq`, `fptSurvival_clockTimeChange_eq` |
| Section 2, Definition 2 (Implied clock) | `IsImpliedClock` |
| Section 2, Definition 3 (Regular survival function) & Eqs. (6)–(7) | `IsRegularSurvival`, `hazardRate`, `cumHazard`, `IsRegularSurvival.eq_exp_neg_cumHazard` |
| Section 2, Assumption 1 (Regularity of target and latent curves) | `AssumptionA1` |
| Section 2, Lemma 2 (Precomposition invariance) | `IsRegularSurvival.comp_isClock`, `isRegularSurvival_fptSurvival_clockTimeChange` |
| Section 2, Lemma 3 (Existence, uniqueness, and derivative of implied clock, Eq. (8)) | `survivalInv`, `impliedClock`, `impliedClock_isImpliedClock`, `impliedClock_unique`, `impliedClock_isClock`, `impliedClock_ae_deriv_eq` |
| Section 3, Eq. (9) (Brownian running-infimum survival) | `bmSurvival`, `fptSurvival_brownian_eq`, `isRegularSurvival_bmSurvival` |
| Section 3, Theorem 1 (Closed-form Brownian implied clock, Eq. (10)) | `bmImpliedClock`, `bmImpliedClock_eq_impliedClock`, `isClock_bmImpliedClock`, `fptSurvival_clockTimeChange_bmImpliedClock` |
| Section 3, Corollary 1 (Natural-timescale diffusion calibration, Eq. (11)) | `isBrownianReal_itoIntegral_timeChange`, `bmCalibratedVol`, `fptSurvival_bmCalibratedDiffusion_eq` |
| Section 3, Remark 1 (Short-end clock-rate explosion) | `tendsto_bmCalibratedVol_sq_nhdsGT_zero` |
| Section 4.1, Eq. (12) (Drifted Brownian survival) & Footnote 6 | `driftedBmSurvival`, `fptSurvival_driftedBrownian_eq`, `isRegularSurvival_driftedBmSurvival`, `tendsto_driftedBmSurvival_atTop_of_pos`, `not_isRegularSurvival_driftedBmSurvival_of_pos`, `prob_firstPassageBelow_driftedBrownian_eq_top_of_pos` |
| Section 4.1, Eq. (13) (Natural-timescale drifted diffusion) | `driftedBmImpliedClock`, `isClock_driftedBmImpliedClock`, `fptSurvival_clockTimeChange_driftedBmImpliedClock`, `fptSurvival_driftedDiffusion_eq` |
| Section 4.1, Remark 2 (Scaled drifted Brownian motion) | `firstPassageBelow_scaledDriftedBrownian_eq`, `fptSurvival_scaledDriftedBrownian_eq` |
| Section 4.2, Eqs. (14)–(17) (AT1P structural model and calibration) | `at1pFirmValue`, `at1pBarrier`, `at1pSurvival`, `at1pSurvival_eq_explicit`, `isRegularSurvival_at1pConstVolSurvival`, `at1pConstVolImpliedClock`, `barrierSurvival_clockTimeChange_at1pConstVol_eq`, `at1pImpliedCumVar`, `at1pSurvival_calibrated_eq`, `tendsto_driftedBmImpliedClockRate_nhdsGT_zero` |
| Section 4.3, Eq. (18) (SBTV random barrier) | `sbtvScenarioSurvival`, `isRegularSurvival_convex_comb`, `isRegularSurvival_sbtvMixture` |
| Appendix A.1, Theorem 2 (Local square-integrability of `σ`) | `ae_hasDerivAt_bmImpliedClock_eq_bmCalibratedVol_sq`, `integral_bmCalibratedVol_sq_eq_bmImpliedClock`, `memLp_bmCalibratedVol` |
| Appendix A.2 (AT1P as a time-changed drifted Brownian motion) | `at1pLogRatio`, `at1pFirmValue_le_at1pBarrier_iff`, `barrierFirstPassage_at1p_eq_firstPassageBelow`, `barrierSurvival_at1p_eq` |
| Appendix A.3, Lemma 4 (Piecewise-constant AT1P volatility grid fit) | `pwcGridClock`, `pwcGridVol`, `integral_pwcGridVol_sq_eq`, `pwcAT1P_grid_fit` |
