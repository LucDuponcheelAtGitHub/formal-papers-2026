# Topological Recursion and Quantum Path Signatures (`arXiv:2608.02861v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical divergences exist between this Lean 4 formalization and `arXiv:2608.02861v1`: all 11 theorem, proposition, lemma, and corollary targets (along with supporting definitions, remarks, and mathematical examples) are formalized faithfully in `Papers.arxiv_2608_02861` with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Topological Recursion and Quantum Path Signatures*
- **Author(s)**: Inês Aniceto, Thomas Cass, Samuel Crew
- **Copyright**: Copyright © 2026 Inês Aniceto, Thomas Cass, Samuel Crew (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02861 (`arXiv:2608.02861v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems,
corollaries, remarks, and mathematical examples of `arXiv:2608.02861v1` (`sig_laplace.tex`)
inside `namespace Papers.arxiv_2608_02861`, verified with zero `sorry`s under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Canonical carriers**: Built directly on `Mathlib`, `TauCeti`, and `PaperLib` carriers
  including `EuclideanSpace ℝ (Fin d)`, `eVariationOn`, `Matrix.unitaryGroup`,
  `MvPowerSeries (Fin d) ℂ`, `MeasureTheory.resolventTransform`, `circleIntegral`,
  `Complex.besselJ`, `ProbabilityTheory.gaussianReal`,
  `ProbabilityTheory.gaussianMatrixMeasure`, `TauCeti.WordSeries (Fin d) ℂ`,
  `TauCeti.PerfectMatching`, `TauCeti.dysonSeries`, `TauCeti.Probability.gaussianEnsemble`,
  `TauCeti.Probability.semicircleReal`, and `PaperLib.LinearAlgebra.TensorAlgebra.Shuffle`
  (`List.shufSum` / `List.shuffleWords`).
- **Numerical validation boundary**: The empirical Monte Carlo tables and plot in Section 5.2.2
  (`fig_volterra.pdf`) are computational experiments rather than theorems and are not formalized;
  the exact discrete Euler loop recurrences (`K_0`, `c_2`, `K_1`) governing that section are
  formalized in `GenusOneClosedSystem.lean`.

## Section-to-Module Mapping

| Paper Section / Labels | Lean Module | Key Formalized Declarations |
|:--- |:--- |:--- |
| §2.1 Path signature (`eq:sig`, `eq:sig-comp`, `eq:ODE-path-sig`) | `PathSignature.lean` | `pathSig`, `oneVar`, `abs_pathSig_le_factorial`, `pathSig_chen`, `pathSig_mul_eq_shufSum`, `smoothConcat`, `pathSig_smoothConcat` |
| §2.2 Unitary path development (`eq:dev`, `eq:U-expand`) & Volterra uniqueness | `UnitaryDevelopment.lean` | `pathDev`, `hasDerivAt_pathDev`, `pathDev_mem_unitaryGroup`, `hasSum_pathDev_signature`, `eq_of_linear_twoSimplex_volterra`, `eq_of_quadratic_twoSimplex_volterra` |
| §3.1 Non-commutative formal series (`eq:pairing`) | `NCSeries.lean` | `NCSeries`, `HasExpGrowth`, `NCSeriesExp`, `ncShuffle`, `wordPairing` |
| §3.1–3.2 Evaluation map & NC Laplace transform (`def:ev`, `prop:inversion`, `def:nc-laplace`, `eq:E-gamma`, `eq:inverse`) | `NCLaplaceTransform.lean` | `SmoothPath`, `evSeries`, `SigFunctional`, `evEquiv`, `bareLaplace`, `dirLaplace`, `sigSeries`, `wordPairing_sigSeries` |
| §3.1, §3.3 Path convolution, transform properties & classical Laplace reduction (`ex:classical`, `def:path-conv`, `prop:ev-props`, `ex:classical-reduction`) | `PathConvolution.lean` | `pathConv`, `ev_dirLaplace`, `ev_sum_dirLaplace_mul`, `ev_ncShuffle`, `integral_Ioi_exp_neg_mul_pow_div_factorial`, `dirLaplace_unitLinePath_basis`, `pathConv_unitLinePath_monomial` |
| §4.3, §5.1 Pair-partition genus & connected matchings (`def:genus-pp`, `eq:genus-def`) | `CombinatoricsGenus.lean` | `pairGenus`, `pairGenus_eq_zero_iff`, `bipartiteCycle`, `IsConnectedBipartite`, `bipartiteGenus`, `card_bipartiteGenus_le` |
| §2.2, §4, §5, App. A GUE tuple measure & finite-$N$ Schwinger--Dyson (`eq:GUE-average`, `eq:SD-full`, `lem:two-trace`) | `GUETraceMoments.lean` | `gueTupleMeasure`, `gueTraceExp`, `gueMomentFinN`, `gueConnMomentFinN`, `gueMomentFinN_sd`, `gueTwoTraceExp_sd` |
| §2.2, §4, §5.1 Ribbon Wick formula, genus moments & planar recursion (`eq:planar-moments`, `eq:SD`) | `GUEGenusMoments.lean` | `gueTraceExp_even_eq_sum_pairGenus`, `genusMoment`, `connGenusMoment`, `planarMoment`, `planarMoment_sd` |
| §5.1–5.2, App. A Higher-genus SD hierarchy & two-trace factorization (`eq:three-trace-factorisation`, `eq:two-trace-planar-recursion`) | `TwoTraceGenus.lean` | `genusMoment_sd`, `exists_norm_genusMoment_bound`, `exists_norm_connGenusMoment_bound`, `exists_norm_gueTwoTraceSplitConnExp_sub_le`, `tendsto_one_div_mul_gueTwoTraceSplitConnExp_sub`, `planarConnMoment`, `planarConnMoment_sd` |
| §4.1–4.3 Non-commutative spectral curve & pair-partition solution (`thm:nc-spectral`, `ex:picard`, `thm:nc2`, `thm:CT`, `thm:complete`) | `NCSpectralCurve.lean` | `ncPhi`, `ncSpectralSeries`, `existsUnique_ncSpectral`, `nc2Series`, `nc2Series_solves_ncSpectral`, `evSeries_nc2Series_solves_planar_eq`, `hasSum_evSeries_nc2Series_simplex` |
| §3.1, §4, §5, App. A Planar, genus-$g$, source, and two-point functionals (`eq:R-nc`, `eq:W02-signature-expansion`) | `GenusSeries.lean` | `planarMGF`, `directionalResolvent`, `planarWilsonLine`, `genusMGF`, `genusWilsonLine`, `connSourceSeries`, `planarTwoPoint` |
| §2.2, §5.1, §5.2.1 Finite-$N$ Wilson line, $1/N^2$ expansion & large-$N$ limits (`eq:wilson`, `thm:genus-g`, `eq:genus-g`, `eq:1overN-path-dev`, `eq:W2-def`) | `WilsonLineGenus.lean` | `finiteNWilsonLine`, `finiteNTwoPoint`, `tendsto_finiteNWilsonLine`, `finiteNWilsonLine_eq_tsum_genus`, `exists_norm_finiteNWilsonLine_sub_range_le`, `hasSum_genusWilsonLine_simplex`, `tendsto_finiteNTwoPoint` |
| §1, §3.2, §4.1–4.2 Abelianization, Gaussian spectral curve & semicircle contour (`eq:curve`, `ex:d1`, `eq:semicircle-res-eq`, `eq:Gaussian-spectral-curve`, `eq:contour-intro`) | `PlanarSpectralReduction.lean` | `abelianizeSeries`, `planarAbelianEval`, `semicircleResolvent`, `semicircleResolvent_quadratic`, `planarWilsonLine_unitLinePath_eq_semicircle`, `planarWilsonLine_unitLinePath_eq_circleIntegral` |
| §4.2–4.3 Straight-line Bessel formula, $d=2$ pairings & uniqueness (`cor:bessel`, `ex:d2`, `rem:pathspace-uniqueness`) | `BesselAndPathUniqueness.lean` | `linePath`, `planarWilsonLine_linePath_eq_besselJ`, `planarMoment_two_values`, `deg4_pairings_ne_on_parabolaPath2D`, `planarWilsonLine_unique_of_solves`, `evSeries_not_injective_on_fixed_path` |
| §5.2, §6 Finite-$N$ spectral equation, genus-$g$ loop equations & interacting models (`eq:nc-spectral-finN`, `eq:genus-exp-W-Delta`, `thm:genus-g-loop`, `ex:g01`, `eq:W1-int`, `eq:nc-int`, `eq:gen-CT`) | `GenusLoopHierarchy.lean` | `finiteNMGF_solves_sd`, `linPathConv`, `genusWilsonLine_solves_loop_eq`, `genusOneSource_eq_planarTwoPoint`, `genusWilsonLine_one_eq`, `deformedSpectral_eval_eq` |
| §5.2.2, App. A Planar two-point loop equation, closed genus-one uniqueness & discrete Euler recurrences (`prop:W2-loop`, `eq:beta0`, `eq:int-0-app`, `eq:int-2`, `eq:int-1-app`, `eq:euler-ct`, `eq:c2-disc`, `eq:K1-disc`) | `GenusOneClosedSystem.lean` | `concatThreePath`, `beta0`, `planarTwoPoint_solves_loop_eq`, `closed_genusOne_hierarchy_unique`, `discreteK0`, `discreteC2`, `discreteK1` |
