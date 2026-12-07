# Formalization of *M-duality in fixed-point problems for general normed spaces* (`arXiv:2609.08151v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *M-duality in fixed-point problems for general normed spaces*
- **Author(s)**: Jongmin Lee, Sangyeop Woo, Ernest K. Ryu
- **Copyright**: Copyright © 2026 Jongmin Lee, Sangyeop Woo, Ernest K. Ryu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.08151 (`arXiv:2609.08151v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2609.08151v1` (`main.tex`).
- **Scope**: Complete formalization covering all compiled definitions, assumptions, facts, lemmas, propositions, theorems, and corollaries in Sections 1–4 of `arXiv:2609.08151v1` over general real normed spaces (`NormedAddCommGroup X`, `NormedSpace ℝ X`) and nonempty closed convex domains `B ⊆ X`.

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module | Key Declarations |
| --- | --- | --- |
| Public Umbrella | `Papers/arxiv_2609_08151.lean` | Re-exports all modules under `Papers.arxiv_2609_08151` |
| Section 1: Mann iterations, Assumptions 1 & 2, OT metric `d_{i, j}`, bound `R_N`, Facts 1, 3, 4 | `Papers/arxiv_2609_08151/TransportMetric.lean` | `IsMannCoeffs`, `IsMonotoneMann`, `IsSimpleOTMann`, `mannIter`, `mannOTDist`, `mannResidualBound`, `mannOTDist_eq_rec`, `mannResidualBound_bound` |
| Section 1: Fact 2 & universal worst-case tightness `R({m^n_i}, ℓ) = R_N` | `Papers/arxiv_2609_08151/Tightness.lean` | `worstCaseMannResidual`, `worstCaseMannResidualSubtype`, `worstCaseMannResidual_eq_mannResidualBound`, `worstCaseMannResidualSubtype_eq_mannResidualBound` |
| Section 2: Quadrangle differences `Δ^2 d_{i, j}` & explicit simple OT plan `z^{i, j}_{k, l}` (Fact 5, Proposition 1) | `Papers/arxiv_2609_08151/QuadranglePlan.lean` | `mannDeltaDist`, `mannDelta2Dist`, `simpleMannPlan`, `delta2SimplePlan`, `convexQuadrangle_iff_mannDelta2Dist_nonneg`, `mannOTDist_eq_simpleMannPlan`, `mannDelta2Dist_eq_sum` |
| Section 3: M-duality (Lemma 1, Lemma 2, Proposition 2, Theorem 1, Corollaries 1 & 2) | `Papers/arxiv_2609_08151/MDuality.lean` | `mDualCoeff`, `mannDualWeight`, `isMonotoneMann_and_isSimpleOTMann_mDualCoeff_iff`, `mannResidualBound_eq_firstOrder_sum`, `mul_mannDelta2Dist_eq_mannDualWeight`, `mannResidualBound_mDualCoeff`, `worstCaseMannResidual_mDualCoeff`, `mannResidualBound_kmMannCoeffs_rev`, `mannResidualBound_dualHalpernMannCoeffs` |
| Section 4: Minimax Halpern scalar recurrences, Lemma 3 (`g_N ≥ (1 - m^N)/8`), `δ₂` & `δ₁` | `Papers/arxiv_2609_08151/HalpernRecurrence.lean` | `minimaxHalpernSeq`, `minimaxHalpernStop`, `minimaxHalpernHorizon`, `halpernScaledSeq`, `halpernGain`, `halpernGain_ge`, `pdhDelta2`, `pdhDelta1` |
| Section 4: Perturbed Dual-Halpern (PDH) array, admissibility, Picard tail & `R_N(δ₂, 0)` | `Papers/arxiv_2609_08151/PerturbedDualHalpern.lean` | `pdhMannCoeffs`, `pdhPicardMannCoeffs`, `mannIter_pdhMannCoeffs_one`, `isMannCoeffs_pdhMannCoeffs`, `isMonotoneMann_pdhMannCoeffs`, `isSimpleOTMann_pdhMannCoeffs`, `mannResidualBound_pdhMannCoeffs_delta1_zero` |
| Section 4: Interior perturbation `d_{i, j}(0, δ₁)`, PDH worst-case rate (Theorem 2) & Dual PDH (Corollary 3) | `Papers/arxiv_2609_08151/PerturbedDuality.lean` | `pdhFirstOrderU`, `pdhQuadV`, `mannOTDist_pdhMannCoeffs_delta2_zero`, `mannResidualBound_pdhPicardMannCoeffs_le`, `worstCaseMannResidual_pdhPicardMannCoeffs_le`, `dualPdhMannCoeffs`, `mannResidualBound_dualPdhMannCoeffs` |
