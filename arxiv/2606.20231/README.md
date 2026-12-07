# Thermodynamic Measure of Intelligence (`arXiv:2606.20231v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, propositions, lemmas, corollaries,
and analytical derivations in *Thermodynamic Measure of Intelligence* by Ishanu Chattopadhyay
(`arXiv:2606.20231v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

1. **Appendix A.9 ("A sufficient condition for rare-set stability", `main.tex:1691-1697` and `main.tex:1722-1725`) — Strict vs. non-strict lower inequality in the boundary-margin band Eq. (A23)**:
   - **Compiled source statement**: For a finite measurable partition `\Pi_\eta`, rare-tail region `R_{\delta,\eta}`, cell validity score `s : \Pi_\eta \to \mathbb{R}`, and threshold `\tau`, Eq. (A23) defines the boundary-margin bound via the non-strict band
     `P_0(\bigcup_{C \subseteq R_{\delta,\eta} :\, 0 \le \tau - s(C) \le t} C) \le m_\delta(t)` with `m_\delta(t) \to 0` as `t \to 0`. Immediately afterward (`main.tex:1722-1725`), the positive-margin specialization states that if there exists `\gamma > 0` such that no cell in `R_{\delta,\eta}` satisfies `0 < |\tau - s(C)| \le \gamma`, then `m_\delta(t) = 0` for `t < \gamma` and hence `P_0(V_{\delta,\eta}^{(k)} \setminus V_{\delta,\eta}) = 0` whenever `c\,\varepsilon_k < \gamma`.
   - **Note**: When a rare-valid cell `C \subseteq R_{\delta,\eta}` lies exactly on the validity threshold (`s(C) = \tau`) with positive baseline mass `P_0(C) > 0`, it satisfies `|\tau - s(C)| = 0` (so the positive-margin hypothesis `¬ (0 < |\tau - s(C)| \le \gamma)` holds), yet `\tau - s(C) = 0` places `C` inside the non-strict band `0 \le \tau - s(C) \le t` for every `t \ge 0`. Consequently, the union in Eq. (A23) has `P_0`-mass at least `P_0(C) > 0` for all `0 < t < \gamma`, so `m_\delta(t) = 0` cannot satisfy Eq. (A23) (nor can any modulus `m_\delta(t) \to 0` as `t \to 0^+`). This is witnessed on a two-cell partition of `Bool` under the fair Bernoulli measure (`\delta = 1/2`, `\tau = 1`, `\gamma = 1/2`, `t = 1/4`) in `Papers.arxiv_2606_20231.exists_nonstrict_boundary_band_counterexample` (`Papers/arxiv_2606_20231/ImperfectIdentification.lean`).
   - **Resolution**: As noted in the paper's own proof (`main.tex:1708`), every false-positive cell satisfies `s_k(C) \ge \tau` and `s(C) < \tau`, which yields the strict inequality `0 < \tau - s(C) \le c\,\varepsilon_k`. Replacing `0 \le \tau - s(C) \le t` with the strict band `0 < \tau - s(C) \le t` (`strictBoundaryBand`) preserves Eq. (A24) (`partitionScoreSet_diff_measureReal_le_of_strict_margin`, which also implies the bound `partitionScoreSet_diff_measureReal_le` under the wider non-strict band) and makes both `P_0(\mathrm{strictBoundaryBand}) = 0` for `t < \gamma` (`strictBoundaryBand_measureReal_eq_zero_of_margin`) and `P_0(V_{\delta,\eta}^{(k)} \setminus V_{\delta,\eta}) = 0` for `c\,\varepsilon_k < \gamma` (`partitionScoreSet_diff_measureReal_eq_zero_of_margin`) hold unconditionally.

## Source & Attribution

- **Title**: *Thermodynamic Measure of Intelligence*
- **Author(s)**: Ishanu Chattopadhyay
- **Copyright**: Copyright © 2026 Ishanu Chattopadhyay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.20231 (`arXiv:2606.20231v1`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All numbered definitions, assumptions, hypotheses, lemmas,
  propositions, theorems, and corollaries of `arXiv:2606.20231v1` (Sections II–III and Appendix A,
  including the false-negative and controlled-erasure qualifications in Appendix A.8 and the
  finite-partition boundary-margin sufficient condition in Appendix A.9), together with the
  analytical Maxwell's demon, symbolic/operational, temperature negative-control, set-level
  log-lift, entropy-rate scaling, logarithmic/double-logarithmic scale, and prefix
  Kolmogorov-complexity identities of Section IV and Appendix C.
- **Empirical corpus statistics**: Empirical text preprocessing and probabilistic finite-state
  automaton corpus summary statistics on Project Gutenberg and GPT-5 prose (Appendix B) and
  decimal table roundings (Tables I–II) are empirical calibration inputs rather than mathematical
  theorems; their underlying exact symbolic and physical formulas are formalized in
  `Defs.lean`, `MaxwellDemon.lean`, and `SymbolicGeneration.lean`.

## Module Map

All declarations reside in `namespace Papers.arxiv_2606_20231` across the six leaf modules under
`Papers/arxiv_2606_20231/`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_20231/Defs.lean` | Finite-resolution rare-valid sets (`IsFiniteResolutionRareValidSet`, `IsSubNormalizedRareValidSet`), rare-valid lift (`rareValidLift`, `HasAsymptoticLift`), simulated policy potential (`intelligencePotential`), rare-valid simulation fidelity and error (`rvFidelity`, `rvError`), and logarithmic scales (`logLiftScale`, `compressedScale`). |
| `Papers/arxiv_2606_20231/SelfSimulationFidelity.lean` | Theorem 1 (necessity of rare-valid simulation fidelity under bounded Radon–Nikodym amplification), Theorem 2 (near-sufficiency under effective simulated actuation and asymptotic potential convergence), Lemma 1 (binary KL coarse-graining bridge via data processing), and joint continuous-measure non-vacuity witness. |
| `Papers/arxiv_2606_20231/PathThermodynamics.lean` | Trajectory-space entropy-bin log-ratio deviation (`entropyBinDeviation`), feedback information correction (`infoCorrection`), Assumption 1 (`NondegenerateEntropyBins`), Theorem 3 (coarse-grained path-deviation bound via total variation and Pinsker's inequality), Assumption 2 (`ModelToControlStability`), Proposition 1 (recursive signature convergence), and continuous-measure non-vacuity witness. |
| `Papers/arxiv_2606_20231/ImperfectIdentification.lean` | Constant-factor amplification (`HasConstAmplificationOn`, `constAmplifiedMeasure`), Assumption 3 (`IsErrorResolutionProtocol`, `landauerCost`), Theorem 4 (expected and local protocol-adjusted imperfect rare-set accounting), Appendix A.8 qualifications, Hypothesis 1 (`RareSetStability`), Corollary 1 (recursive self-modeling Landauer efficiency), and Appendix A.9 finite-partition score-margin stability and boundary-band analysis (`## Formalization Notes`). |
| `Papers/arxiv_2606_20231/MaxwellDemon.lean` | Fluctuation-theorem demon probability-measure order-one amplification and log-lift scaling (`fluctuation_demon_amplification`, `fluctuation_demon_logLiftScale`, `fluctuation_demon_partition_amplification`, and disjoint two-event non-vacuity witness); 3D Maxwell–Boltzmann kinetic-energy density on `ProbabilityTheory.gammaMeasure (3 / 2) 1`, exact upper-incomplete-Gamma and `erfc` tail probability identities (`demonTailProb`), conditional mean and excess kinetic energy (`demonExcessEnergy`), cutoff speed, excess heat, and linear particle-count scaling. |
| `Papers/arxiv_2606_20231/SymbolicGeneration.lean` | Discrete symbolic rare-valid lift (`symbolicLift`, `populationSymbolicLift`), graded validity-weighted and hard-threshold estimators (`validityWeightedLift`, `thresholdSymbolicLift`), Boltzmann temperature decoding (`exists_temperature_entropy_lift_divergence`), set-level vs. conditional pointwise log-lift (`setLogLift`, `condPointwiseLogLift`), structured bit-lift, sentence-scale cardinality and entropy-rate scaling, arbitrary finite-alphabet normalized semimeasure priors (`normalizedSemimeasurePrior`, `generalAlgorithmicLift`), Levin's coding theorem (`levin_coding_abs_prefixComplexity_add_logb_le`, `univPriorMeasure`), and binary prefix Kolmogorov-complexity specialization (`prefixPriorMeasure`, `algorithmicLift`). |
