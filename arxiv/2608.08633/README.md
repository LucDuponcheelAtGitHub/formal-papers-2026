# Exact Finite-Horizon Memory, Conditioning, and Dissipative Decay in Coarse Upwind Finite-Volume Prediction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, propositions, lemmas,
theorems, corollaries, and analytical remarks in Antonis Polemitis, Nicholas Christakis, and
Dimitris Drikakis, *Exact Finite-Horizon Memory, Conditioning, and Dissipative Decay in Coarse
Upwind Finite-Volume Prediction* (`arXiv:2608.08633`, submitted 2026-08-09; compiled source:
`sn-article.tex`).

## Source & Attribution

- **Title**: *Exact Finite-Horizon Memory, Conditioning, and Dissipative Decay in Coarse Upwind Finite-Volume Prediction*
- **Author(s)**: Antonis Polemitis, Nicholas Christakis, Dimitris Drikakis
- **Copyright**: Copyright © 2026 Antonis Polemitis, Nicholas Christakis, Dimitris Drikakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08633 (`arXiv:2608.08633v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable mathematical statement and proof in Sections 2–6 and the analytical Gramian
  monotonicity identity in Section 7 of `sn-article.tex` is
  proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
  with zero `sorry`s and zero external axioms.
- Section 7 empirical double-precision experiments and plots (`fig:rank-effective`,
  `fig:singular-values-saturated`, `fig:queue-conditioning`, `fig:step-flattening`,
  `fig:delayed-collision`, `tab:effective-rank-saturation`, `tab:step-final-diagnostics`, and the
  NumPy PRNG check) are numerical benchmark runs and are outside the theorem scope, while the
  exact analytical identities underlying them (`effectiveRank`, Gramian Loewner monotonicity
  $W_{L+1} \succeq W_L$, and uniform one-step flux closure) are formalized.
- **Faithful scope notes and natural generalizations**:
  - In `thm:rank` (`obsMatrix_rank`, `centralized_encoder_lower_bound`,
    `productLocal_encoder_lower_bound`, `excessMemoryDim_eq`), the rank and encoder bounds extend
    naturally to all $\lambda > 0$ (and `anchoredQueue_attains` / `rawLocalQueue_attains` to all
    $\lambda \in \mathbb{R}$ and $P, r \ge 1$); open domains $\Omega$ and $\Omega_K$ are taken
    nonempty as used in the paper's proof.
  - In `thm:erasure`, the standing periodic hierarchy hypotheses $P \ge 2$ and $r \ge 2$ guarantee
    $N = Pr \ge 4 \ge 3$, yielding $0 < \rho_N < 1$ for all $0 < \lambda < 1$; the fine-grid
    bound `dissipative_erasure_fine` is also stated for general $N \ge 2$ (noting that at the
    degenerate grid $N = 2, \lambda = 1/2$, one has $\rho_2(1/2) = 0$).
  - In the step-function flattening corollary, the proof's explicit hypothesis that the computed
    initial state has mean $\alpha = m/N$ and zero-mean $L^2$ deviation bounded by
    $\sqrt{N\alpha(1-\alpha)}$ (in particular, $\tilde z^0 = z^0$) is carried explicitly, and
    `rem:erasure-time` carries the positivity guard $E_0 > 0$ (plus the separate $E_0 = 0$ case).

## Module Map

| Module | Source correspondence | Main formalized results |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_08633/Defs.lean` | Sections 3, 5, 6 | `parentAvg`, `fineShift`, `upwindOp`, `obsMatrix`, `obsMap`, `periodicDiff`, `anchorDrop`, `anchorLift`, `outflowFlux`, `parentShift`, `collarToQueueMatrix`, `spatialMean`, `meanProj`, `decayRate`, `obsGramian`, `effectiveRank`, one-step update `parentAvg_upwindOp_succ`, `parentAvg_comp_fineShift_pow_r` |
| `Papers/arxiv_2608_08633/FluxClosure.lean` | Section 2 (`prop:flux-closure`), Section 7.6 | `weightedParentAvg`, `weightedInterval_conservative_update`, `realized_flux_one_step_closure`, `uniform_upwind_flux_closure_eq` |
| `Papers/arxiv_2608_08633/EncoderAndRank.lean` | Section 4 (`lem:encoder`, `thm:rank`, $d_L^{\mathrm{cen}}$) | `excessMemoryDim`, `continuousEncoder_rank_le`, `obsMatrix_rank`, `centralized_encoder_lower_bound`, `excessMemoryDim_eq`, `productLocal_encoder_lower_bound`, `anchoredQueue_attains`, `rawLocalQueue_attains`, `saturated_parentAvg_recurrence` |
| `Papers/arxiv_2608_08633/AutonomousMemory.lean` | Section 4 (`cor:invisible-subspace`, `cor:sharp-delay`, `cor:gauge`, `cor:autonomous-state`, `cor:minimal-autonomous-dimension`) | `invisibleSubspace`, `ker_obsMap_eq_invisibleSubspace`, `sharp_finite_delay_separation`, `saturated_history_uniqueness`, `ker_periodicDiff_eq_span_constOne`, `saturated_collar_recovery_and_gauge`, `satState`, `autonomous_satState_update`, `minimal_autonomous_dimension`, `autonomous_satState_attains_minimal_dimension` |
| `Papers/arxiv_2608_08633/Conditioning.lean` | Section 5 (`thm:conditioning`, `prop:spatial-conditioning`, $\mathrm{rank}_\tau$), Section 7 ($W_{L+1} \succeq W_L$) | `collarToQueueInvMatrix`, `collarToQueueMatrix_det`, `collarToQueueMatrix_mul_inv`, `collarToQueueMatrix_linfty_opNorm`, `collarToQueueMatrix_inv_linfty_opNorm`, `collarToQueueMatrix_linftyCondNumber`, `collarToQueueMatrix_minSingularValue_bounds`, `periodicDiff_singularValues_penult`, `periodicDiff_spatial_conditioning`, `effectiveRank_le_rank`, `obsGramian_posSemidef_sub`, `numericalRank_obsMatrix_mono` |
| `Papers/arxiv_2608_08633/DissipativeErasure.lean` | Section 6 (`thm:erasure`, step-function flattening, `rem:erasure-time`, $\lambda = 1$ remark) | `norm_upwindOp_sq`, `norm_upwindOp_le_decayRate_mul`, `dissipative_erasure_fine`, `dissipative_erasure`, `stepInit_sub_mean_norm`, `stepFunction_flattening`, `erasure_time_bound`, `tendsto_one_sub_decayRate_div`, `stepInit_shift_invariant_at_one` |
| `Papers/arxiv_2608_08633.lean` | All sections | Umbrella re-export module |
| `## Formalization Notes` | — | Statement discrepancy log (`None.`) |
