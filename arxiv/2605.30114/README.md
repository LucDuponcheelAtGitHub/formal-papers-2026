# Formalization of `arXiv:2605.30114v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of every definition, lemma, theorem, corollary,
proposition, and open problem in Thomas Ransford, *"On the coefficient formula for de
Branges--Rovnyak norms"* (`arXiv:2605.30114v3`, 4 September 2026), verified entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the coefficient formula for de Branges-Rovnyak norms*
- **Author(s)**: Thomas Ransford
- **Copyright**: Copyright © 2026 Thomas Ransford (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.30114 (`arXiv:2605.30114v3`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- Every theorem, lemma, corollary, and proposition in Sections 2–8 of `arXiv:2605.30114v3`
  (`arXiv_R2.tex`) is proved faithfully on canonical
  `TauCeti.HardySpace`, `DeBrangesRovnyak.DeBrangesRovnyakSpace`,
  `Complex.HInftyBanachAlg (Metric.ball 0 1)`, `Complex.IsPythagoreanPair`,
  `Complex.MemDiskHardySpace`, `Complex.MemDiskHardy`, `Complex.DiskHardySpace`,
  `Complex.IsDiskSmirnov`, `Fourier.SmoothTwoPiFun`, `Fourier.PeriodicDist`,
  `MeasureTheory.PeriodicSobolev`, `TauCeti.CircleSobolev`, and `LinearPMap` carriers.
- Problem `\label{Pb:open}` (`CoefficientFormulaProblem`, Section 8) is an open mathematical
  question in the source paper and is formalized as a `Prop` predicate together with proofs of its
  affirmative subclasses (`H^2` and rational symbols) and the outer-factor reduction criterion
  `\label{P:open}` (`proposition_open`).

## Formalization Notes

None.

## Module Map

### Paper Modules (`Papers.arxiv_2605_30114`)

| Module | Source Section / Labels | Main Declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2605_30114/Defs.lean) | §2 | `smirnovQuot`, `hardyCoeff`, `hardySpaceOfSummable`, `sarason_tb_ta_iff`, `sarason_tb_ta_unique_norm_sq`, `cgr_formula_of_differentiableOn_closedBall` |
| [H2Case.lean](Papers/arxiv_2605_30114/H2Case.lean) | §3 | `exists_hardySpace_smirnovQuot_of_memDiskHardySpace_two`, `fourierCoeff_conj_mul_hardySpace`, `h2_case_abs_summable`, `h2_case_mem_iff_and_norm_sq` |
| [HpCase.lean](Papers/arxiv_2605_30114/HpCase.lean) | §4 | `memDiskHardySpace_smirnovQuot_iff_defect_integrable`, `isBoundedHolomorphicOn_smirnovQuot_iff_defect_ae_le`, `isBoundedHolomorphicOn_smirnovQuot_iff_defect_memLp_top`, `memDiskHardy_smirnovQuot_iff_defect_memLp`, `lemma_hardy_sobolev`, `lemma_prod_repaired`, `lemma_prod_repaired_nonneg`, `hp_case_abs_summable`, `hp_case_mem_and_norm_sq` |
| [RationalCase.lean](Papers/arxiv_2605_30114/RationalCase.lean) | §5 (`\label{S:rational}`, `\eqref{E:rationalH(b)}`) | `isRationalHInfty_equivalences`, `mem_range_toHardy_iff_rational_poles`, `HasCoeffSeriesLimit`, `lemma_bdedcoeffs_simple_of_growth`, `lemma_bdedcoeffs_bounded_of_simple`, `HasSimpleCirclePoles`, `rational_case_mem_and_norm_sq`, `rational_case_simple_poles_converse`, `rational_case_multiple_pole_diverges` |
| [BlaschkeBridge.lean](Papers/arxiv_2605_30114/BlaschkeBridge.lean) | §6 (`\eqref{E:zerocond}`) | `isBlaschkeSeq_of_zeroCond`, `isDiskBlaschkeProductWithZeros_blaschkeSeqHInfty`, `lemma_blaschke_inf_pos`, `lemma_adjoint_analyticToeplitz_reproducingKernel`, `hardyRadDil`, `lemma_calc_radDil`, `theorem_negative_of_pythagoreanPair`, `theorem_negative` |
| [Counterexamples.lean](Papers/arxiv_2605_30114/Counterexamples.lean) | §6 | `corollary_p_lt_two`, `corollary_h1` |
| [LimitFormula.lean](Papers/arxiv_2605_30114/LimitFormula.lean) | §7 | `IsOuterTruncation`, `exists_isOuterTruncation`, `lemma_tapprox_wots_iff`, `tendsto_adjoint_analyticToeplitz_outerTruncation`, `limit_formula_mem_hB`, `limit_formula_not_mem_hB` |
| [UnboundedToeplitz.lean](Papers/arxiv_2605_30114/UnboundedToeplitz.lean) | §7 (`\label{C:Tapprox}`, `\eqref{E:Tphibar}`) | `coanalyticToeplitzDomain`, `coanalyticToeplitzDomain_eq_range`, `coanalyticToeplitzOp`, `corollary_tapprox` |
| [OpenProblem.lean](Papers/arxiv_2605_30114/OpenProblem.lean) | §8 | `CoefficientFormulaProblemAt`, `CoefficientFormulaProblem`, `coefficientFormulaProblemAt_of_memDiskHardySpace_two`, `coefficientFormulaProblemAt_of_isRationalHInfty`, `isOuterElement_iff_exists_outer_div`, `proposition_open`, `proposition_open_of_smirnovOuter`, `proposition_open_not_problem` |
| [../arxiv-2605.30114.lean](Papers/arxiv_2605_30114/) | Umbrella export | Exports all nine modules of `Papers.arxiv_2605_30114` |

### Supporting Library Modules (`PaperLib/`)

* `PaperLib.Analysis.Complex.DiskSpace.TaylorSobolev` — $0 < p < \infty$ quasinorm API on `Complex.DiskHardySpace` and Hardy $H^p \hookrightarrow W^{-(1/p - 1/2), 2}(\mathbb{T})$ Taylor--Sobolev coefficient bounds ($0 < p \le 2$).
* `PaperLib.Analysis.Fourier.Pseudomeasure.CircleDistOps` and `.SobolevDuality` — 1D circle test-function and `Fourier.PeriodicDist 1 ℂ` operations, $W^{s,2}(\mathbb{T})$ bridges to `MeasureTheory.PeriodicSobolev 1 s` and `TauCeti.CircleSobolev s ℂ`, distributional products `Fourier.prodSobolev`, and Hardy--Sobolev embeddings.
* `PaperLib.Analysis.DeBrangesRovnyak.SmirnovClass`, `.PythagoreanSmirnov`, `.RationalSymbol`, and `.RationalRange` — Smirnov class $N^+(\mathbb{D})$, Smirnov--Pythagorean bijection, $0 < p \le \infty$ boundary defect $L^p$ criteria, Fejér--Riesz rational Pythagorean pairs, and Costara--Ransford rational $\mathcal{H}(b)$ characterization.
