# Value Distributions for Read-Once Polynomials on Finite Fields (`arXiv:2608.00081v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Value distributions for read-once polynomials on finite fields* by Alexey Yashunsky and Dmitrii Tabalin (`arXiv:2608.00081v1`), inside `namespace Papers.arxiv_2608_00081` and exported via `Papers/arxiv-2608.00081.lean`.

## Formalization Notes

- **Title**: *Value distributions for read-once polynomials on finite fields*
- **Author(s)**: Alexey Yashunsky, Dmitrii Tabalin
- **Source**: https://arxiv.org/abs/2608.00081 (`arXiv:2608.00081v1`)

None.

## Source & Attribution

- **Title**: *Value distributions for read-once polynomials on finite fields*
- **Author(s)**: Alexey Yashunsky, Dmitrii Tabalin
- **Copyright**: Copyright © 2026 Alexey Yashunsky, Dmitrii Tabalin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00081 (`arXiv:2608.00081v1`, `arXiv:2608.00081`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, propositions, lemmas, theorems, corollaries, and mathematical remarks of `arXiv:2608.00081v1` (`all_q_standalone.tex`) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional or conjecture hypotheses.

Following the explicit note in Proposition E.1 (`prop:B-volume-exact`, `all_q_standalone.tex:2210-2219`), the saddle-point limits are proved in terms of the unique positive solution `c_*` of `IsVolumeSaddle` (enclosed in `(1, 2)`) and the exact rate functions `volumeLogRate c_*` and `volumeRootRate c_*`, rather than external floating-point decimal approximations. See `## Formalization Notes` for formalization notes (`None.`).

## Canonical Shared Carriers Reused

- **Probability simplex & coordinate simplex**: `Convexity.StdSimplex ℝ Q`, `TauCeti.coordinateSimplex`, `TauCeti.isClosed_coordinateSimplex`, `TauCeti.isCompact_coordinateSimplex`, `MvPolynomial.volume_real_stdSimplex_eq_inv_factorial`.
- **Rearrangement & sorting**: `Tuple.sortDesc`, `Tuple.antitone_sortDesc`, `Tuple.unique_antitone`, `Monovary.sum_mul_comp_perm_le_sum_mul`, `Antivary.sum_mul_le_sum_mul_comp_perm`.
- **Algebra & multivariate polynomials**: `Quasigroup`, `AddCommGroup`, `GroupWithZero`, `Field`, `ZMod`, `MvPolynomial`, `MvPolynomial.eval`, `MvPolynomial.vars`.
- **Irwin-Hall distribution & Stirling asymptotics**: `TauCeti.Probability.irwinHallMeasure`, `TauCeti.Probability.cdf_irwinHallMeasure_eq`, `Stirling.stirlingSeq`, `Stirling.tendsto_stirlingSeq_sqrt_pi`.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv-2608.00081/ScalarBasic.lean` | Scalar lower-bound profile `psi`, real-order extension `psiReal`, derivative `psiDeriv`, gap `delta`, sharp complement `sharpComp`, sharp boundary profile `sharpProfile`, cap root `capRoot` (`capRoot_le_branchEnd`, `monotoneOn_psi_capRoot`), `uniformSlack`, `fractionRadius`, `exactVolumeIntegral`, `IsVolumeSaddle`, `volumeLogRate`, `volumeRootRate` (Sections 1, 2.2–2.4, Appendix E). |
| `Papers/arxiv-2608.00081/Defs.lean` | `probSimplex`, `uniformLaw`, `sortedAtoms`, `largestAtom`, `secondLargestAtom`, `smallestAtom`, `body`, base-law membership `uniformLaw_mem_body` and `single_mem_body` (`prop:B-base-laws`), member cap `secondLargestAtom_le_capRoot` (`lem:member-cap`), `IsQuasigroupOp`, `IsAbsorbingZeroQuasigroupOp`, `opConv`, `addConv`, `mulConv`, `ReadOnceFormula`, `IsReadOncePoly`, `valueDist`, `completeLaw`, `coordinateBody`, `volumeFraction` (Sections 1–2). |
| `Papers/arxiv-2608.00081/SharpFamily.lean` | Uniform-ball inclusion `mem_body_of_norm_sub_uniformLaw_lt` and relative interior `uniformLaw_mem_interior_body_subtype` (`prop:B-interior`), extremal-atom spread bound `spread_le_pow_of_mem_body` and three-element equivalence `mem_body_iff_spread_of_card_eq_three`, sharp-family inequality `psi_sharpComp_le_psi` (`lem:sharp-family`). |
| `Papers/arxiv-2608.00081/AdditionBand.lean` | Polynomial-band inequality `polynomial_band_ineq_real` and `polynomial_band_ineq` (`lem:L1ss`), tangent line coefficients `tangentBottom`, `tangentCoeff`, `tangentCoeffSum`, and single-member inequality `singleMemberMargin_nonneg` (`lem:add-single`). |
| `Papers/arxiv-2608.00081/AdditionGate.lean` | Quasigroup rearrangement `add_rearrangement` (`lem:add-rearrangement`), pairing cap `addRunnerUp_le_capRoot` (`lem:add-pairing-cap`), tangent bounds `addAntiAligned_sub_psi_addRunnerUp_ge_left` and `addAntiAligned_sub_psi_addRunnerUp_ge_right` (`lem:add-tangent`), crossing bound `psi_addRunnerUp_le_addAntiAligned` (`lem:add-crossing`), ordinary quasigroup and addition gate closure `opConv_mem_body_of_isQuasigroupOp` and `addConv_mem_body` (`thm:addition`). |
| `Papers/arxiv-2608.00081/MulReduction.lean` | Nonzero/residual block decomposition, K/D dichotomy `IsKType` and `IsDType`, multiplicative rearrangement `mul_rearrangement` (`lem:mul-rearrangement`), multiplicative pairing cap `mulRunnerUp_le_capRoot` (`lem:mul-pairing-cap`), and D×D baseline bounds `dd_baseline_bounds` (Section 4). |
| `Papers/arxiv-2608.00081/KCoreRankEndpoints.lean` | Endpoint differential-calculus and polynomial envelope certificates proving `kRank_endpoint_lt` (Appendix B). |
| `Papers/arxiv-2608.00081/KCoreRank.lean` | Normalized gap `normGap`, ratio `psiRatio`, multiplicative `h` inequality `normGap_mul_ineq` (`lem:h-multiplicative`), K-rank inequality `kRank_ineq` (`lem:K-rank`), and scalar K×K core `kkCore_blocks` (`thm:KK-core`). |
| `Papers/arxiv-2608.00081/MixedSharpCap.lean` | Small cap-root brackets (`4 ≤ k ≤ 10`), asymptotic cap-complement bounds, integral representation `delta_eq_mul_integral`, moment-reserve reduction `direct_cap_of_one_le_mixedPhi`, `b`-monotonicity for `5 ≤ k`, and direct cap at `k = 4` `one_le_mixedPhi_four` (Appendix C). |
| `Papers/arxiv-2608.00081/MixedSharp.lean` | Cap-endpoint inequality for `5 ≤ k`, sharp mixed inequality `mixed_sharp_ineq` (`lem:mixed-sharp`), and scalar K×D, D×K, and combined K-core block bounds `kdCore_blocks`, `dkCore_blocks`, `kCore_blocks` (Sections 5.2–5.3, Appendix C). |
| `Papers/arxiv-2608.00081/DCoreReserve.lean` | D-reserve endpoint concavity bounds `delta_le_mul_psi_pi_of_five_le` (`5 ≤ k`) and four-element corner bounds `dReserve_four_pi_bound` (`k = 4`) (Appendix D). |
| `Papers/arxiv-2608.00081/DCore.lean` | Balanced path margin and transfer `dPath_transfer` (`lem:D-transfer`), boundary `τ' = 0` reduction (`dBaseH0_le_capRoot`, `psi_dBaseH0_le_dBaseC0`), stationary D-reserve `dReserve_at_floor_eq` (`lem:D-reserve`), actual-floor reserve `dReserve_actual_floors` (`rem:D-reserve-floors`), and scalar D-core `dCore_scalar` (Section 6). |
| `Papers/arxiv-2608.00081/VolumeFormula.lean` | Borel measurability `measurableSet_coordinateSimplex` and `measurableSet_coordinateBody`, homothetic volume lower bound `volumeFraction_lower_bound` and `volumeFraction_pos` (`eq:B-volume-lower`), Irwin-Hall clipped-cube volume `volume_real_clippedCube`, and exact relative volume formula `volumeFraction_eq_exactVolumeIntegral` (`prop:B-volume-exact`). |
| `Papers/arxiv-2608.00081/VolumeSaddle.lean` | Unique positive saddle root `existsUnique_isVolumeSaddle` (`c_* ∈ (1, 2)`), tilted exponential variational maximum `saddleObjective_le_at_saddle`, and Markov/Chebyshev box bounds (Appendix E). |
| `Papers/arxiv-2608.00081/VolumeAsymptotics.lean` | Stirling prefactor asymptotic and sharp logarithmic/root asymptotics `tendsto_log_exactVolumeIntegral_div` and `tendsto_rpow_exactVolumeIntegral` (`prop:B-volume-exact`). |
| `Papers/arxiv-2608.00081/ReadOnce.lean` | Disjoint-variable independence and convolution laws `valueDist_op_of_disjoint`, `valueDist_eval_mem_of_closed`, extremal-atom spread region `naiveSpreadRegion`, and five-element multiplicative counterexample `naiveSpreadRegion_not_mulConv_closed_zmod5` (`rem:obstruction`). |
| `Papers/arxiv-2608.00081/MainTheorems.lean` | Distribution-level `kk_core` (`thm:KK-core`), `k_core` (`thm:K-core`), `d_core` (`thm:D-core`), absorbing-zero quasigroup and field multiplication closure `opConv_mem_body_of_isAbsorbingZeroQuasigroupOp` and `mulConv_mem_body` (`thm:multiplication`), `quasigroup_gates_mem_body` (`thm:quasigroup`), `body_stable` (`thm:body`), read-once value distributions `IsReadOncePoly.valueDist_eval_mem_body` and `ReadOnceFormula.valueDist_eval_mem_body` (`cor:readonce`), `volumeFraction` asymptotics `exact_volume_exponential_asymptotics` and `exact_volume_root_asymptotics` (`prop:B-volume-exact`), and `ZMod 5` intended-domain checks. |
| `Papers/arxiv-2608.00081.lean` | Public umbrella module re-exporting all modules of the formalization. |

## Related formalizations

- **Iluvmagick/rronce (Lean 4 formalization by Alexey Yashunsky and Dmitrii Tabalin)** ([https://github.com/Iluvmagick/rronce](https://github.com/Iluvmagick/rronce)) — Authors' original Lean 4 formalization accompanying arXiv:2608.00081 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
