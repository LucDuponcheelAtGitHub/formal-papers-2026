# Formalization of `arXiv:2605.27237v2` — *Feasibility Determination for Subjective Probability Constraints*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical definitions,
procedures, statistical validity theorems, expected stopping-time analysis, and normal-approximation
tolerance conversions in Taehoon Kim, Sigrún Andradóttir, Seong-Hee Kim, and Yuwei Zhou,
*Feasibility Determination for Subjective Probability Constraints* (`arXiv:2605.27237v2`), built on
`Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2605_27237`.

## Formalization Notes

Statement discrepancies identified while formalizing
`BRFRecycleFeasibility_arXiv2.tex`
(*Feasibility Determination for Subjective Probability Constraints* by Taehoon Kim, Sigrún
Andradóttir, Seong-Hee Kim, and Yuwei Zhou, `arXiv:2605.27237v2`).

---

### 1. Sign inversion in the intermediate slippage expected stopping-time display (Section 5.1)

1. **Source location**: Section 5.1, `arXiv:2605.27237v2`
   (`BRFRecycleFeasibility_arXiv2.tex`), intermediate slippage-configuration display following
   Equation (10).
2. **Discrepancy and mathematical explanation**: Substituting the slippage configuration into
   Equation (10), the preceding line states that either $\frac{(1-p)h}{p(1-h)} = \theta$ (when
   $p < h$, desirable) or $\frac{p(1-h)}{(1-p)h} = \theta$ (when $p > h$, unacceptable). The
   intermediate display writes
   $$v_H = \frac{H}{p - h}\left[2\left(\frac{1 - \theta^H}{1 - \theta^{2H}}\right) - 1\right]$$
   before splitting into the piecewise right-hand expressions:
   $$\frac{H}{p - h}\cdot\frac{1 - \theta^H}{1 + \theta^H} \quad (p < h), \qquad
     \frac{H}{p - h}\cdot\frac{\theta^H - 1}{\theta^H + 1} \quad (p > h).$$
   Because $2\frac{1-\theta^H}{1-\theta^{2H}} - 1 = \frac{1-\theta^H}{1+\theta^H}$, the intermediate
   expression agrees with the first branch when $p < h$, whereas for $p > h$ and $\theta > 1$,
   the walk step-odds ratio is $\frac{(1-p)h}{p(1-h)} = \theta^{-1}$ rather than $\theta$, so the
   intermediate expression evaluates to $-v_H < 0$. At the Table 1 row 7 parameters
   ($\alpha = 0.05$, $\theta = 1.5$, $p = 0.5$, $h = f^L(0.5, 1.5) = 0.4$, $H = 8$), the expected
   stopping time is $504400 / 6817 \approx 73.991$, whereas the intermediate display evaluates to
   $-504400 / 6817 \approx -73.991$.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2605_27237.paperLiteralSlippageIntermediate`
   - `Papers.arxiv_2605_27237.erratum_slippage_intermediate_neg_of_gt` (all $0 < h < p < 1$,
     $\theta > 1$, $H > 0$)
   - `Papers.arxiv_2605_27237.erratum_table1_row7_stopping_witness` (explicit `Measure.infinitePi`
     probability-space realization satisfying Assumption 1 and all standing assumptions at the
     Table 1 row 7 parameters)
   in [`Papers/arxiv_2605_27237/StoppingAnalysis.lean`](Papers/arxiv_2605_27237/StoppingAnalysis.lean).
4. **Amended sharp theorems**:
   - `Papers.arxiv_2605_27237.berfExpectedStoppingFormula_slippage_lt`
   - `Papers.arxiv_2605_27237.berfExpectedStoppingFormula_slippage_gt`
   - `Papers.arxiv_2605_27237.berfExpectedStoppingFormula_slippage_piecewise`
   - `Papers.arxiv_2605_27237.berfExpectedStoppingFormula_slippage_abs`
   in [`Papers/arxiv_2605_27237/StoppingAnalysis.lean`](Papers/arxiv_2605_27237/StoppingAnalysis.lean).

---

### 2. Location of the maximum expected stopping time when $p \neq 1/2$ (Section 5.1)

1. **Source location**: Section 5.1, `arXiv:2605.27237v2`
   (`BRFRecycleFeasibility_arXiv2.tex`), paragraph following the slippage-configuration display.
2. **Discrepancy and mathematical explanation**: The text states unconditionally that *"The
   expected stopping time is longest when the probability $p$ and threshold $h$ coincide."* Using
   the continuous
   geometric-sum representation
   $$v_H(p, h) = \frac{H \sum_{j=0}^{H-1} \rho(h)^j}{p(1 - h)(1 + \rho(h)^H)}, \qquad
     \rho(h) = \frac{(1 - p)h}{p(1 - h)},$$
   differentiation with respect to $h$ at $h = p$ yields
   $$\left.\frac{\partial}{\partial h} v_H(p, h)\right|_{h = p}
     = \frac{H^2 (2p - 1)}{4 p^2 (1 - p)^2},$$
   which vanishes only at $p = 1/2$. Whenever $p \neq 1/2$, $h \mapsto v_H(p, h)$ is not maximized
   at $h = p$: for $0 < p < 1/2$, shifting $h$ slightly below $p$ increases the holding probability
   $1 - p(1-h) - (1-p)h$ and strictly increases $v_H$ (for example, at the Table 1 row 6 parameters
   $\alpha = 0.05, \theta = 1.5, p = 3/20, H = 8$, $v_8(3/20, 1/7) \approx 251.697 > 12800/51
   \approx 250.980 = v_8(3/20, 3/20)$, and at $p = 1/4, h = 1/5, H = 2$, $v_2(1/4, 1/5) = 56/5 >
   32/3 = v_2(1/4, 1/4)$); symmetrically, for $1/2 < p < 1$, shifting $h$ slightly above $p$
   increases $v_H$. At $p = 1/2$, $h = 1/2$ is the global maximum across all $h \in (0, 1)$ and
   $H \ge 1$.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2605_27237.erratum_worst_case_stopping_time_not_maximized_at_self` (exact
     rational witnesses at $p = 1/4, h = 1/5$ for $H = 2$ and $H = 1$)
   - `Papers.arxiv_2605_27237.erratum_table1_row6_worst_case_witness` (explicit
     `Measure.infinitePi` probability-space realization satisfying Assumption 1 and all standing
     assumptions at the Table 1 row 6 parameters $p = 3/20, \theta = 3/2, \alpha = 1/20, H = 8$
     comparing $h = 3/20$ against $h = 1/7$)
   in [`Papers/arxiv_2605_27237/StoppingAnalysis.lean`](Papers/arxiv_2605_27237/StoppingAnalysis.lean).
4. **Amended sharp theorem**:
   - `Papers.arxiv_2605_27237.berfExpectedStoppingFormula_half_le_self` (proving global maximality
     at $h = 1/2$ when $p = 1/2$ for every $H \ge 1$ and $h \in (0, 1)$)
   in [`Papers/arxiv_2605_27237/StoppingAnalysis.lean`](Papers/arxiv_2605_27237/StoppingAnalysis.lean).

## Source & Attribution

- **Title**: Feasibility Determination for Subjective Probability Constraints
- **Authors / Creators**: Taehoon Kim, Sigrún Andradóttir, Seong-Hee Kim, Yuwei Zhou
- **Copyright**: Copyright © 2026 Taehoon Kim, Sigrún Andradóttir, Seong-Hee Kim, and Yuwei Zhou
  (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2605.27237](https://arxiv.org/abs/2605.27237) (`arXiv:2605.27237v2`,
  arXiv `math.OC` (2026); TeX source
  `BRFRecycleFeasibility_arXiv2.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is and
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an
  AI-generated formalization adapted from the source preprint, translating and mechanically verifying
  the definitions, stochastic-process constructions, and statistical validity theorems in Lean 4
  (with Section 5.1 discrepancies documented in `## Formalization Notes`). No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Deductive vs. empirical scope**: All mathematical definitions, indifference-zone
  characterizations, stochastic random-walk / gambler's ruin derivations, single-system and
  multi-system statistical validity theorems (both independent sampling and common random numbers),
  multi-pass heuristic stopping-time dominance results, expected stopping-time identities, and `RF`
  tolerance/threshold conversions in `arXiv:2605.27237v2` are formalized. Empirical Monte Carlo
  simulation experiments in Section 5 (Tables 1–7) and Appendices A, C, and D are represented via
  their underlying exact analytical quantities (`berfExpectedStoppingFormula`,
  `berfLowerAbsorptionFormula`, `rfConstraintToleranceAdjusted`, `rfCalibrationFinite`), exact
  rational Table 1 benchmarks, and concrete probability-space realizations
  (`berfJointModel_indep_valid`, `berfJointModel_crn_valid`,
  `erratum_table1_row7_stopping_witness`, `erratum_table1_row6_worst_case_witness`).
- **Procedural modeling notes**: In `Procedures.lean`, `berfInitialHeuristicCheck` formalizes the
  four-way initial feasibility check of Algorithms 2–4 (returning `none` on the open uncrossed
  continuation interval `v^{LB} < target < v^{UB}` when neither bound has crossed `target`), and
  both the running-envelope continuation rule (`berfPassBStoppingTime`, matching Section 3.2 prose)
  and the instantaneous sample-mean continuation display of Algorithm 2 (`berfPassBAlgStoppingTime`)
  are formalized together with `berfPassBStoppingTime_le_passBAlg`. In `MultiPass.lean`, we define
  the mode-indexed stage-`r` continuation decision functions (`berfPassStepDecision` across
  `MPBHeuristicMode`) and later-pass decision events (`berfPassDeclaredFeasible` /
  `berfPassDeclaredInfeasible`), prove stopped-stage characterizations (both at `r = r₀` and
  `r > r₀`), disjointness, finite-exit partitions, and measurability, and formalize the sequential
  pass-by-pass execution state (`mpbPassSystemStoppingTime`, `mpbPassDeclaredFeasible`,
  `mpbPassDeclaredInfeasible`, where pass `0` executes `\mathcal{BRF}^{(1)}` and pass `k + 1`
  starts from the previous pass's system observation count). In `Validity.lean`, `mpbCumulativePCD`
  (`\widehat{PCD}`) is parameterized by `MPBHeuristicMode` and evaluates the intersection of the
  sequential pass correct-decision events `mpbPassSystemCDEvent`.

## Module Architecture

| Module | Scope & Highlights |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2605_27237/Defs.lean) | Odds-ratio selection threshold (`oddsRatioSelectionThreshold`), `D_ℓ` / `U_ℓ` / `A_ℓ` regimes and `Finset` partitions, acceptable endpoints `LB` / `UB`, slippage boundaries `f_ℓ^L` / `f_ℓ^U` with Remark 3 asymmetry, per-system `β` (`berfSystemBetaIndep`, `berfSystemBetaCRN`), per-constraint `β_ℓ`, minimal barrier height `H_ℓ` (`berfBarrierHeight`, Table 1 values `17` and `8`), `LastBoundUpdate`, and `MPBHeuristicMode` |
| [`GamblerRuin.lean`](Papers/arxiv_2605_27237/GamblerRuin.lean) | Shared uniform dummy Bernoulli indicator (`dummyBernoulli`), lazy trinomial walk kernel on `ℤ` (`trinomialWalkKernel`), bounded harmonic Dirichlet & signed Poisson uniqueness derivations of absorption probability `berfLowerAbsorptionFormula` and expected stopping time `berfExpectedStoppingFormula` (including boundary `p ∈ {0, 1}`), and path-law bridge (`hasLaw_partialSums_sub_dummyBernoulli`) |
| [`Procedures.lean`](Papers/arxiv_2605_27237/Procedures.lean) | Sequential walk `berfWalk`, Equations (4)–(5) sample-mean equivalence, disjoint decision events `berfDeclaredFeasible` / `berfDeclaredInfeasible`, pathwise threshold coupling (`berfDeclaredFeasible_mono_threshold`), running envelopes `(v^{LB}, v^{UB})` with `LastBoundUpdate` (`LAST`) crossing dichotomy, and later-pass heuristics `BRF_B`, `BRF_N`, `BRF_{BN}` stopping times with exact stopping-time dominance (`berfPassBNStoppingTime_eq_min`, `mpbSystemPassBNStoppingTime_le_min`) |
| [`MultiPass.lean`](Papers/arxiv_2605_27237/MultiPass.lean) | Stagewise continuation decision functions (`berfPassStepDecision` across `MPBHeuristicMode`), later-pass decision events (`berfPassDeclaredFeasible` / `berfPassDeclaredInfeasible`) with stopped-stage characterizations (`r = r₀` and `r > r₀`), disjointness, finite-exit partitions, measurability, and sequential multi-pass execution state (`mpbPassSystemStoppingTime`, `mpbPassDeclaredFeasible`, `mpbPassDeclaredInfeasible`) |
| [`Validity.lean`](Papers/arxiv_2605_27237/Validity.lean) | Correct-decision events `CD_{i,ℓ}(h)`, `PCD`, heuristic-parameterized multi-pass events `mpbPassSystemCDEvent` and `\widehat{PCD}` (`mpbCumulativePCD`), complete proofs of single-system single-threshold, multiple-threshold (`1 - β` vs `1 - 2 β`), multi-constraint (both split and effective rules under cross-correlated replications), and multi-system (`1 - α ≤ PCD`) statistical validity under both independent systems and CRN, plus explicit `Measure.infinitePi` realizations verifying cross-constraint and CRN correlation |
| [`StoppingAnalysis.lean`](Papers/arxiv_2605_27237/StoppingAnalysis.lean) | Sequential process expected stopping time (`berf_expected_stopping_time`), positivity, `H = 1` formula, continuity at `p = h`, repaired piecewise slippage stopping-time formulas, Table 1 exact rational benchmarks, and probability-space counterexample witnesses and repairs for the Section 5.1 intermediate slippage display and zero-drift maximality claim |
| [`ToleranceRF.lean`](Papers/arxiv_2605_27237/ToleranceRF.lean) | Normal-approximation `RF` conservative (`ε`) and midpoint (`\tilde{ε}`, `\tilde{h}`) tolerance conversions, rational identities, symmetry/comparison/global-maximum properties, strict monotonicity in `θ`, infeasibility preservation, batch means, sample variance, continuation-region half-width `R`, calibration functions `g(η)`, closed-form `c = 1` inverse, and sequential `RF` stage predicates |

## Source-to-Lean Correspondence

| Paper Item (`BRFRecycleFeasibility_arXiv2.tex`, `arXiv:2605.27237v2`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2605_27237`) |
|:--- |:--- |:--- |
| Sec. 2.1–2.2, Assumption 1, `D_ℓ`, `U_ℓ`, `A_ℓ`, `CD`, `PCD` | `Defs.lean`, `Validity.lean` | `IsOddsRatioDesirable`, `IsOddsRatioUnacceptable`, `IsOddsRatioAcceptable`, `desirableSystems`, `unacceptableSystems`, `acceptableSystems`, `berfCorrectDecisionEvent`, `berfPCD` |
| Sec. 3.1, Eqs. (1)–(5), Algorithm 1 | `Defs.lean`, `GamblerRuin.lean`, `Procedures.lean` | `berfSystemBetaIndep`, `berfSystemBetaCRN`, `berfConstraintBetaSplit`, `berfConstraintBetaEffective`, `berfBarrierHeight`, `dummyBernoulli`, `berfWalk`, `berfWalk_le_neg_iff_sampleMean`, `berfStoppingTime`, `berfRunningLB`, `berfRunningUB`, `berfLastUpdate` |
| Sec. 3.2, Algorithms 2–4 | `Defs.lean`, `Procedures.lean`, `MultiPass.lean` | `LastBoundUpdate`, `MPBHeuristicMode`, `berfInitialHeuristicCheck`, `berfPassStepDecision`, `berfPassDeclaredFeasible`, `berfPassDeclaredInfeasible`, `berfPassBStoppingTime`, `berfPassNStoppingTime`, `berfPassBNStoppingTime`, `berfPassBNStoppingTime_eq_min`, `mpbSystemPassBNStoppingTime_le_min`, `mpbPassSystemStoppingTime`, `mpbPassDeclaredFeasible`, `mpbPassDeclaredInfeasible` |
| Sec. 4.1, Lemma 1, Eq. (6) | `GamblerRuin.lean`, `Validity.lean` | `berfLowerAbsorptionFormula`, `hitBeforeProb_trinomialWalkKernel_lower`, `berf_single_system_single_threshold_ge_ratio`, `berf_single_system_single_threshold` |
| Sec. 4.1, Lemma 2, Remark 3, Eqs. (7)–(9) | `Defs.lean`, `Procedures.lean`, `Validity.lean` | `berfDeclaredFeasible_mono_threshold`, `slippageLowerThreshold`, `slippageUpperThreshold`, `berf_single_system_multiple_thresholds` |
| Sec. 4.1, Theorem 1 & Corollary 1 | `Validity.lean` | `berf_single_system_multiple_constraints_split`, `berf_single_system_multiple_constraints_effective`, `berf_single_pass_single_system_split`, `berf_single_pass_single_system_effective` |
| Sec. 4.2, Theorem 2 & Corollary 2 | `Validity.lean` | `berf_multi_system_valid_indep_split`, `berf_multi_system_valid_indep_effective`, `berf_multi_system_valid_crn_split`, `berf_multi_system_valid_crn_effective`, `berfJointModel_indep_valid`, `berfJointModel_crn_valid` |
| Sec. 5.1, Expected stopping time & Table 1, Eq. (10) | `GamblerRuin.lean`, `StoppingAnalysis.lean` | `berfExpectedStoppingFormula`, `berf_expected_stopping_time`, `berfExpectedStoppingFormula_slippage_piecewise`, `erratum_slippage_intermediate_neg_of_gt`, `erratum_table1_row7_stopping_witness`, `erratum_worst_case_stopping_time_not_maximized_at_self`, `erratum_table1_row6_worst_case_witness`, `berfExpectedStoppingFormula_half_le_self`, `table1_stopping_*` |
| Sec. 5.2.1 & App. B, `LB`/`UB`, `ε`/`\tilde{ε}`, `\tilde{h}`, Eqs. (11)–(18) | `Defs.lean`, `ToleranceRF.lean` | `acceptableLowerBound`, `acceptableUpperBound`, `rfToleranceConservative`, `rfAdjustedThreshold`, `rfToleranceAdjusted`, `rfConstraintTolerance`, `rfConstraintToleranceAdjusted`, `abs_rfAdjustedThreshold_sub_strictMono_theta` |
| Sec. 5.3.1 & App. C, `\widehat{PCD}`, Algorithm 5 (`RF`) | `Procedures.lean`, `MultiPass.lean`, `Validity.lean`, `ToleranceRF.lean` | `mpbPassSystemCDEvent`, `mpbCumulativePCD`, `mpbCumulativePCD_one`, `mpbCumulativePCD_le_berfPCD`, `rfBatchMean`, `rfCumBatchMean`, `rfSampleVariance`, `rfContinuationRadius`, `rfCalibrationFinite`, `rfCalibrationInf`, `rfCalibrationParamOne`, `rfStageFeasible`, `rfStageInfeasible` |
