# Weak-Type Bounds for Convolution on the Boolean Hypercube (`arXiv:2608.15515`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Weak-Type Bounds for Convolution on the Boolean Hypercube*
- **Author(s)**: Junwei Lu, Shengtao Guo, Ethan X. Fang
- **Copyright**: Copyright © 2026 Junwei Lu, Shengtao Guo, Ethan X. Fang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15515 (`arXiv:2608.15515v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, and theorems in the compiled paper source (`main.tex`) are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero unproved conjecture assumptions.

Main theorem (`weak_type_convolution_bound` / `weak_type_convolution_bound_explicit` / `exists_weak_type_convolution_bound`): for every $0 < a < 1$, $u > 1$, and $n \in \mathbb{N}$ (including $n \ge 1$),

$$\psi_{\mu_a}(u) \le C\,\kappa_a^2 \left(\frac{\log \kappa_a}{\kappa_a - 1}\right)^{1/2} \frac{1}{\sqrt{\log u}}, \qquad \kappa_a = \frac{1 + a}{1 - a},$$

proved with the explicit universal constant `mainWeakTypeConst = 620000`. All declarations reside inside `namespace Papers.arxiv_2608_15515`, and non-vacuity of the main theorem's hypotheses and positivity of $\psi_{\mu_a}(u)$ are verified on $(n, a, u) = (2, 1/2, 3/2)$ in `weak_type_convolution_nonvacuous_witness`.

## Source-to-Lean Correspondence

| Source result (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2608_15515`) | Module |
|:--- |:--- |:--- |
| Theorem `thm:main` (`eq:main-theorem`) | `weak_type_convolution_bound`, `weak_type_convolution_bound_explicit`, `exists_weak_type_convolution_bound` | `MainTheorem.lean` |
| Proposition `prop:fixed-band` (`eq:fixed-band`) | `logBandMass_fixed_band_le`, `logBandMass_fixed_band_explicit_le`, `exists_logBandMass_fixed_band_le` | `FixedBandEstimate.lean` |
| Lemma `lem:discrepancy-summary` (`eq:discrepancy-summary`) | `localTVDiscrepancy_le` | `LocalizedDiscrepancy.lean` |
| Lemma `lem:band-contraction-summary` (`eq:band-contraction-summary`) | `bandContraction_le` | `BandContraction.lean` |
| Lemma `lem:score-summary` (`eq:power-energy-summary`) | `condExp_stopped_score_energy_le`, `scoreEnergyOn_le` | `StoppingTimeScoreEnergy.lean`, `LocalizedScoreAndDuhamel.lean` |
| Lemma `lem:profile` | `timeSmoothed_logBandMass_integral_le` | `HeatSemigroup.lean` |
| Lemma `lem:bridge-identities` | `bridge_diff_plus`, `bridge_diff_minus`, `bridge_b_control`, `bridge_square_energy` | `BridgeCalculus.lean` |
| Lemma `lem:conditioned-power` | `condPerturbGen_def`, `condPerturbGen_bridgeVal`, `condPowerWeight_sq_le`, `condJointGen`, `optionalStopping_terminalLikelihood`, `condDynkin_coupledPairProcess`, `condDynkin_powerCoupledPairProcess`, `exists_dominatingRate_condDynkin_powerCoupledPairProcess` | `BridgeCalculus.lean`, `ConditionedGeneratorCalculus.lean`, `ConditionedPowerGenerator.lean` |
| Proposition `prop:power-supermartingale` | `stoppedPowerMultiplier_weighted_comparison`, `supermartingale_stoppedPowerMultiplier_mul_revTransitionOp`, `supermartingale_powerStoppedMultiplier_mul_revTransitionOp`, `powerStoppedMultiplier_weighted_comparison` | `PowerCoupling.lean`, `LocalizedScoreAndDuhamel.lean` |
| Lemma `lem:joint-filtration` | `condExp_reverseProcess_eq`, `condExp_terminalState_eq_terminalLikelihood`, `exists_dominatingRate_ge_kappa`, `terminalState_measure_pos` | `ReverseHeatProcess.lean` |
| Lemma `lem:power-delta-bound` | `powerSplitCoeff_le` | `BridgeCalculus.lean` |

## Module Overview

- `Papers/arxiv_2608_15515.lean`: root umbrella importing all 19 paper modules.
- `HeatSemigroup.lean`: bitwise XOR convolution `convOp`, weak-type $L^1$ functional `convWeakType`, continuous-time Boolean heat semigroup `heatFlow`, size-biased density measure `heatDensityMeasure`, logarithmic band mass `logBandMass`, bias constants (`kappa`, `lambdaConst`, `constK`), biased level-1 Parseval inequality, and the time-smoothed profile bound.
- `CalculusHelpers.lean`: elementary rational, logarithmic, weighted AM–GM, bridge ODE, harmonic sum, and future-band recurrence closure lemmas.
- `PoissonSpace.lean`: finite-dimensional product space `CubePoissonSpace n` of $n$ independent Poisson point configurations on $[0, T] \times [0, M]$, completed filtration `revFiltration`, distinctness of jump times, and future-window conditional expectation identities.
- `BridgeCalculus.lean`: reverse jump rates, power-split coefficients, synchronous/perturbation generators, Boolean bridge identities, conditioned power generator comparison, Duhamel functional, and square energy bounds.
- `JumpFold.lean`, `JumpFoldMeasurable.lean`, `JumpFoldDynkin.lean`: pathwise càdlàg Poisson jump-fold construction, filtration measurability via dyadic cell approximations, and Dynkin's formula on bounded intervals.
- `ReverseHeatProcess.lean`: unperturbed reverse heat jump process $V_t$, Markov transition operator `revTransitionOp`, marginal heat-density law `law_reverseProcess_eq_heatDensityMeasure`, reciprocal-density martingale bound, and diagonal bridge starting identity.
- `StoppingTimeScoreEnergy.lean`: exit-band stopping time $\tau$ (`revStoppingTime`) and stopped score energy estimate (`lem:score-summary`).
- `PowerCoupling.lean`: switched power coupling $(V_t, W_t)$, stopped power multiplier martingale/supermartingale on $[\theta, T_{\mathrm{o}}]$, and weighted terminal comparison (`prop:power-supermartingale`).
- `LocalizedScoreAndDuhamel.lean`: active event $\mathcal{E}_\theta$, localized score energy $\mathcal{S}_A$, random-exponent power supermartingale comparison, and localized Duhamel integration identity.
- `ConditionedGeneratorCalculus.lean`, `ConditionedPowerGenerator.lean`: Doob-transform conditioned generator `condJointGen`, likelihood optional stopping on $[\tau, T]$, and the conditioned Dynkin / predictable generator identity under $\mathbb{P}(\cdot \mid V_T = \zeta)$ (`lem:conditioned-power`).
- `BridgeEnergyBounds.lean`, `LocalizedDiscrepancy.lean`: second-moment Duhamel bridge energy bounds and localized total variation discrepancy bound (`lem:discrepancy-summary`).
- `BandContraction.lean`, `BandLayerBounds.lean`: band-contraction inequality (`lem:band-contraction-summary`), $\theta$-averaged active discrepancy layer decomposition, and inactive starting-band reciprocal-martingale tail bounds.
- `FixedBandEstimate.lean`: lower-order absorption for $\ell \ge 64 K_a^2$, recurrence closure, small-$\ell$ estimate, and Proposition `prop:fixed-band`.
- `MainTheorem.lean`: level-set band decomposition, $v \uparrow u$ and $\varepsilon \downarrow 0$ limit arguments, Theorem `thm:main`, and the $n = 2$ non-vacuity witness.

## Related formalizations

- [https://github.com/junwei-lu/TalagrandConvolutionConjecture](https://github.com/junwei-lu/TalagrandConvolutionConjecture) — Independent Lean 4 formalization referencing arXiv:2608.15515.
