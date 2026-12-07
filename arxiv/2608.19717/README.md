# Formalization of `arXiv:2608.19717`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jae-Hwan Choi & Ildoo Kim, *Well-Posedness for Cauchy Problems with Singular Time-Measurable Pseudo-Differential Operators in Quasi-decreasing Weighted $\mathrm{L}_2$-Spaces*, [`arXiv:2608.19717v1`](https://arxiv.org/abs/2608.19717) (submitted 2026-08-20; source file `main.tex`).

## Source & Attribution

- **Title**: *Well-Posedness for Cauchy Problems with Singular Time-Measurable Pseudo-Differential Operators in Quasi-decreasing Weighted $\mathrm{L}_2$-Spaces*
- **Author(s)**: Jae-Hwan Choi, Ildoo Kim
- **Copyright**: Copyright © 2026 Jae-Hwan Choi, Ildoo Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19717 (`arXiv:2608.19717v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, assumptions, lemmas, propositions, theorems, corollaries, Section 3 weight examples, and Section 4 model PDE applications in `main.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorem or external axioms.

Every declaration in `Papers/arxiv-2608.19717/` lives inside `namespace Papers.arxiv_2608_19717`, built atop the reusable harmonic analysis and mixed-norm test-function infrastructure in `PaperLib.MeasureTheory.Function.MixedLp`, `PaperLib.Analysis.Fourier.BochnerPlancherel`, and `PaperLib.Analysis.Fourier.TestSpace.{Basic,Slice,MixedDensity}` together with `TauCeti` and `Mathlib`.

## Formalization Notes

- **Corollary 0.49 Part 2 (`main.tex`, `arXiv:2608.19717v1`, lines 1918–2016)**: Part 1 of Corollary 0.49 asserts that the rescaled set $\frac{1}{\sqrt{w}}\mathcal{A}$ is dense in $\mathrm{L}_{2,\mathrm{loc}}((0,T)\times\mathbb{R}^d, w(t)\,\mathrm{d}t\,\mathrm{d}x)$ under Assumption 0.17. Part 2 (lines 1926–1930) then states that, assuming (6.1) holds, the subclass of functions $f \in \mathrm{L}_{2,\mathrm{loc}}((0,T)\times\mathbb{R}^d, w(t)\,\mathrm{d}t\,\mathrm{d}x) \cap \mathcal{F}^{-1}\mathrm{L}_{1,\mathrm{loc}}((0,T)\times\mathbb{R}^d)$ satisfying (6.7) is dense in $\mathrm{L}_{2,\mathrm{loc}}((0,T)\times\mathbb{R}^d, w(t)\,\mathrm{d}t\,\mathrm{d}x)$. Condition (6.1) requires only $\int_0^t \int_{B_R} |\psi(s,\xi)|\,\mathrm{d}\xi\,\mathrm{d}s < \infty$ for all $t \in (0,T), R > 0$ together with $\psi(s,\cdot) \in \mathrm{L}_{2,\mathrm{loc}}(\mathbb{R}^d)$ for a.e. $s \in (0,T)$, which does not control $\int_{a_*}^t \bigl(\int_K |\psi(\rho,\xi)|^2\,\mathrm{d}\xi\bigr)^{1/2}\,\mathrm{d}\rho$; the proof (lines 1991–2000) bounds this quantity via $\int_{a_*}^t \int_K |\psi(\rho,\xi)|^2 \frac{\rho^2}{w(\rho)}\,\mathrm{d}\xi\,\mathrm{d}\rho < \infty$ — the stronger hypothesis of Assumption 0.24 (as noted when applying this step in Theorem 0.28 on lines 2319–2322). Under (6.1) alone, Part 2 does not hold, as witnessed by `Papers.arxiv_2608_19717.erratum_dense_cor_part2_counterexample` in `Papers/arxiv-2608.19717/DenseCorCounterexample.lean` ($T = 2$, $d = 1$ ($E = \mathbb{R}$), constant weight $w \equiv 1$ ($N_w = 1$), typewriter-partition symbol `psiErratum` supported on $(1/2, 1) \times (-1, 1)$). Replacing (6.1) by Assumption 0.24 (`IsWeightCompatibleLocallyIntegrableSymbol`) yields the sharp repaired density statements in `Papers/arxiv-2608.19717/Density.lean` (`invSqrtWeightSpan_subset_strongSourceCompatible`, `exists_mem_strongSourceCompatible_sub_lt_loc`, `exists_seq_mem_strongSourceCompatible_tendstoWeightedMixedLpLoc`), and Theorem 0.28 (`Papers.arxiv_2608_19717.mainThm3` in `Papers/arxiv-2608.19717/MainStrongWellPosedness.lean`) explicitly assumes Assumption 0.24 and goes through intact.
- **Lemma 0.36 & Corollary 0.37 (`APrioriEstimates.lean`)**: `l2BoundedLemma1` and `l2BoundedCorollary1` omit the `IsInteriorTimeLocallyIntegrableSymbol` hypothesis (Assumption 0.21) present in Lemma 0.36 and Corollary 0.37, thereby generalizing both statements for `duhamelCandidate`: on any non-integrable time slice `(s, t)` where `∫ r in Ioo s t, ψ (r, ξ)` is undefined, Lean's Bochner integral convention `integral_undef = 0` yields `‖Complex.exp 0‖ₑ = 1`, so the pointwise bound `‖Complex.exp (∫ r in Ioo s t, ψ (r, ξ))‖ₑ ≤ 1` holds unconditionally under `IsEllipticSymbol`. (`mainThm` and `l2BoundedLemma` explicitly retain `IsInteriorTimeLocallyIntegrableSymbol`.)

## Section-to-Module Map

| Source section / label (`main.tex`) | Module | Main declarations |
| :--- | :--- | :--- |
| §2 Defs 0.2, 0.14; §3 (3.9) | `WeightedSpaces.lean`, `FourierSpaces.lean` | `weightedMixedELpNorm`, `MemWeightedMixedLpLoc`, `TendstoWeightedMixedLpLoc`, `MemFourierWeightedMixedLpLoc`, `MemPhiPotentialLoc`, `MemPsiOneTwoLoc`, `MemInvFourierLOneLoc`, `MemInvFourierPsiOneLoc` |
| §2 (2.1), Defs 0.4, 0.8, 0.11 | `Operators.lean`, `Solutions.lean` | `l2Pairing`, `pseudoDiffOp`, `symbolRatioENorm`, `truncatedSymbol`, `IsStrongSolution`, `IsSpatialFourierWeakSolution`, `IsSpectralLimitSolution` |
| §3 Assumption 0.17 & Weight Examples (lines 726–755) | `Weights.lean`, `ModelEquations.lean` | `IsQuasiDecreasingWeight`, `.exists_ae_ge_on_Ioo`, `.exists_ae_le_on_Ioo`, `.ae_le_mul_sub`, `.one_le`, `isQuasiDecreasingWeight_rpow_of_nonpos`, `isQuasiDecreasingWeight_oscillating_rpow`, `isQuasiDecreasingWeight_exp_inv_rpow`, `isQuasiDecreasingWeight_sin_inv_rpow_div_rpow`, `isQuasiDecreasingWeight_add_sin_inv_rpow`, `isQuasiDecreasingWeight_cos_log_div_rpow`, `isQuasiDecreasingWeight_step_oscillating_div_rpow`, `isQuasiDecreasingWeight_exp_log_cos_exp` |
| §3 Assumptions 0.20–0.27; §6 (6.1), (6.2), (6.3), (6.7); §5 (5.1) | `Assumptions.lean` | `IsEllipticSymbol`, `IsInteriorTimeLocallyIntegrableSymbol`, `IsWeightCompatibleLocallyIntegrableSymbol`, `IsSpectralEllipticSymbol`, `IsSpectralCompatibleSymbol`, `IsLocallyIntegrableL2Symbol`, `IsSourceCompatibleSymbol`, `IsSolutionSymbolIntegrable`, `IsStrongSourceCompatible`, `duhamelFourier`, `duhamelCandidate` |
| §3 & §8 Theorems 0.25, 0.22 | `MainTheorems.lean` | `mainThm2`, `mainThm` |
| §3 & §8 Theorem 0.28 | `MainStrongWellPosedness.lean` | `mainThm3` |
| §4 (4.1), Theorems 0.31–0.33, Advection-Diffusion Remark, joint non-vacuity | `ModelEquations.lean` | `modelSymbol`, `modelSpectralProfile`, `modelSymbol_isSpectralCompatible`, `mainAppl1`, `mainAppl2`, `mainAppl3`, `advectionDiffusionSymbol`, `advectionDiffusion_spectral_wellPosed`, `joint_hypotheses_nonvacuous` |
| §5 Lemma 0.36, Corollary 0.37, Lemma 0.39 | `APrioriEstimates.lean` | `l2BoundedLemma1`, `l2BoundedCorollary1`, `l2BoundedLemma` |
| §6 Theorems 0.41, 0.42, Corollary 0.44 | `WeakWellPosedness.lean` | `uniquenessTheorem`, `weakWell`, `weakWellWeight` |
| §6 Lemma 0.45, Theorem 0.46, Lemma 0.47; §8 Lemma 0.52 | `StrongRegularity.lean` | `strongUniqueLem`, `inclusionSolutionsLem`, `strongSolutionLem`, `strongSolutionThm` |
| §7 Theorem 0.48, Corollary 0.49 (Part 1 & repaired Part 2) | `Density.lean` | `memMixedLp_swap_of_mem_compactFourierSpan`, `exists_mem_compactFourierSpan_weightedMixedELpNorm_sub_lt`, `exists_seq_mem_compactFourierSpan_tendstoWeightedMixedLpLoc`, `exists_seq_mem_invSqrtWeightSpan_tendstoWeightedMixedLpLoc`, `invSqrtWeightSpan_subset_strongSourceCompatible`, `exists_mem_strongSourceCompatible_sub_lt_loc`, `exists_seq_mem_strongSourceCompatible_tendstoWeightedMixedLpLoc` |
| §7 Corollary 0.49 Part 2 under (6.1) (disproof) | `DenseCorCounterexample.lean` | `erratum_dense_cor_part2_counterexample` |
| §7 Theorem 0.50 | `OperatorContinuity.lean` | `continuity_pseudoDiffOp`, `memPhiPotentialLoc_memPsiOneTwoLoc`, `MemPhiPotentialLoc.weightedMixedELpNorm_pseudoDiffOp_le_of_spectral` |
| Umbrella export | `Papers/arxiv-2608.19717.lean` | Imports and re-exports all 15 paper modules |
