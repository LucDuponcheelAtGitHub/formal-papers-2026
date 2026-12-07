# Fixed-Time ISS for Interconnected Discrete-Time Systems, Part I: Extinction-Based Lyapunov Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sumadhu Rubaiyat and Jorge I. Poveda, *Fixed-Time ISS for Interconnected Discrete-Time Systems, Part I: Extinction-Based Lyapunov Functions* (`arXiv:2610.00657`).

## Formalization Notes

Source: Sumadhu Rubaiyat, Jorge I. Poveda, *Fixed-Time ISS for Interconnected Discrete-Time Systems, Part I: Extinction-Based Lyapunov Functions*, `arXiv:2610.00657` (`ACC2026.tex`).

None.

## Source & Attribution

- **Title**: *Fixed-Time ISS for Interconnected Discrete-Time Systems, Part I: Extinction-Based Lyapunov Functions*
- **Author(s)**: Sumadhu Rubaiyat, Jorge I. Poveda
- **Copyright**: Copyright © 2026 Sumadhu Rubaiyat, Jorge I. Poveda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.00657 (`arXiv:2610.00657v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization covers every compiled definition, lemma, proposition, theorem, remark, Table I family, example, and application in `ACC2026.tex` (excluding `%`-commented draft blocks that do not appear in the compiled manuscript). All declarations live in `namespace Papers.arxiv_2610_00657`, are built on standard `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `WithLp 2`, `Metric.infDist`, `StrongConvexOn`, `HasGradientAt`, `Matrix.PosDef`, `ODE.IsClassK`, `ODE.IsClassKInf`, `Dynamics.invClassKInf`, `Dynamics.HybridInclusion.IsPosDefScalar`, and `TauCeti.IsConvexProj`), and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s.

## Section-to-Module Mapping

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. II.A (Notation), Def. 1 (`eq:general_h`), Def. 2 (`def:fxISS`), Def. 3 (`def:general_fxtiss_lyap`) | `Papers/arxiv_2610_00657/Defs.lean` | `IsClassKLFxT`, `posPartGap`, `monotoneEnvelope`, `MemFxTExtinction`, `HasFxTExtinction`, `discreteTraj`, `inputSupNorm`, `IsFxTISS`, `IsFxTISSLyapunov` |
| Sec. II.B, Lem. 1 (`lem:general_fxt_extinction`) & Sec. V.A | `Papers/arxiv_2610_00657/Extinction.lean` | `hasFxTExtinction_iff_deadZone_and_lowerBound`, `MemFxTExtinction.monotoneEnvelope_lt_self`, `memFxTExtinction_id`, `hasFxTExtinction_twoPower`, `hasFxTExtinction_sub_of_envelope` |
| Table I (`tab:extinction_functions`) & Sec. II.B families | `Papers/arxiv_2610_00657/ExtinctionTable.lean` | All 21 Table I extinction families, the exponential family $\kappa^{-1} e^{s^p} s^{1-p}$, and sharpness counterexamples (`not_hasFxTExtinction_half`, `not_hasFxTExtinction_sqrt`) |
| Sec. III.A: Prop. 1 (`prop:implication_to_dissipation`), Prop. 2 (`prop:implication_fxt_iss`), Thm. 1 (`thm:general_fxtiss`) & Sec. V.B, V.D, V.E | `Papers/arxiv_2610_00657/LyapunovSufficiency.lean` | `isFxTISSLyapunov_of_implication_compact`, `isFxTISSLyapunov_of_implication_subthreshold`, `isFxTISS_of_isFxTISSLyapunov` |
| Sec. III.A–B: Ex. 1 (`ex:disturbed_newton`), Lem. 2 (`prop:newton_implication_impossibility`), Rem. 1, Sec. III.B.1 (`ex:projected_gradient_fxt_iss`), Sec. III.B.2, Sec. III.B.3 & Sec. V.C | `Papers/arxiv_2610_00657/Examples.lean` | `perturbedNewton_isFxTISSLyapunov`, `perturbedNewton_isFxTISS`, `not_exists_implication_lyapunov_perturbedNewton`, `projGradMap_isFxTISS`, `grad_bijective_and_inv_lipschitz`, `inverseGrad_isFxTISS`, `inverseGrad_twoPower_isFxTISS`, `continuous_planarRadialMap`, `planarRadialMap_isFxTISSLyapunov`, `planarRadialMap_isFxTISS` |
| Sec. IV.A: Rem. 2 (`eq:sg_subsystem_max_form`), Rem. 3, Thm. 2 (`thm:gain_fxt_small_gain`) & Sec. V.F | `Papers/arxiv_2610_00657/SmallGain.lean` | `interconnectedMap`, `subsystem_gain_iff_max_form`, `scaledDecay`, `scaledGain`, `cyclic_smallGain_of_strict_contraction`, `compositeLyapunov_isFxTISSLyapunov`, `isFxTISS_interconnected_of_smallGain` |
| Sec. IV.B (`ex:fxt_feedback_optimization`) | `Papers/arxiv_2610_00657/FeedbackOptimization.lean` | `foGain`, `foGain_iterate_five`, `foGain_memFxTExtinction_five`, `foErrorDynamics_isFxTISS`, `foLoop_isFxTISS`, `foLoop_gradInv_isFxTISS`, `feedbackOptimization_quadratic_witness` |
| Public entrypoint | `Papers/arxiv_2610_00657.lean` | Re-exports all seven modules |
