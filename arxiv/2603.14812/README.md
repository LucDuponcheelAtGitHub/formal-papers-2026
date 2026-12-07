# Latency-Constrained Resource Synergization for Mission-Oriented 6G Non-Terrestrial Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Latency-Constrained Resource Synergization for Mission-Oriented 6G Non-Terrestrial Networks* (`arXiv:2603.14812v1`).

## Source & Attribution

- **Title**: *Latency-Constrained Resource Synergization for Mission-Oriented 6G Non-Terrestrial Networks*
- **Author(s)**: Yueshan Lin, Wei Feng, Yunfei Chen, Yongxu Zhu, Ning Ge, Shi Jin
- **Copyright**: Copyright © 2026 Yueshan Lin, Wei Feng, Yunfei Chen, Yongxu Zhu, Ning Ge, Shi Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.14812 (`arXiv:2603.14812v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every analytical theorem in the compiled source manuscript (`Theorems 1–6`, corresponding to LaTeX labels `theo 0`, `theo 1`, `theo 2`, `theorem B opt`, `theorem R^S F opt`, and `theo placement prob equiv`, together with Tables I–III, Problems `(P1)`–`(P9)` and `(P11)`, and the initialization and successive convex approximation inner-approximation soundness of Algorithm 1) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Numerical Monte Carlo simulations and brute-force benchmark plots in Section V (`Simulation Results`, Figs. 3–7) are empirical figures and outside the mathematical theorem scope, except that parameter regimes matching Section V are used as concrete joint-inhabitation checks. Additionally, the random-matrix ergodic-rate approximation replacing `(P6)` by `(P7)` (Section IV-C, Eqs. `(16b)` and `(17a)`–`(17d)`) is presented in the paper as a heuristic deterministic surrogate citing an external work rather than as a theorem, so `(P6)` and `(P7)` are modeled faithfully alongside one another.

## Module Structure

- [`Papers.arxiv_2603_14812.SystemModel`](Papers/arxiv_2603_14812/SystemModel.lean): 3D sensor-to-UAV distance `userDistance`, elevation angle `elevationAngle`, LoS probability `losProbability`, large-scale channel gain `largeScaleGain`, Rayleigh ergodic rate coefficient `rayleighErgodicCoeff` (with Lebesgue integrability and positivity), ergodic user rate `ergodicRate` / `userErgodicRate` and inverse `ergodicRateInv`, and the five-regime piecewise data-flow latency (`uploadLatency`) and storage (`minStorage`) expressions from Table I (`Section III`).
- [`Papers.arxiv_2603_14812.OptimalScheduling`](Papers/arxiv_2603_14812/OptimalScheduling.lean): closed-form optimal data scheduling ratio `optEta`, optimized latency `optUploadLatency` and storage `optMinStorage` across all six regimes of Table II, and **Theorem 1** (`optimal_data_scheduling`).
- [`Papers.arxiv_2603_14812.ResourceConfig`](Papers/arxiv_2603_14812/ResourceConfig.lean): nested resource configuration problems `(P1)`–`(P5)`, **Theorem 2** (`p2_optimal_to_p1_optimal`), the five-branch flow-balance projection `projectToP3` (Table III) and **Theorem 3** (`p3_optimal_to_p2_optimal`), closed-form bandwidth **Theorem 4** (`optimal_bandwidth_p4`), threshold-based satellite rate and CPU frequency **Theorem 5** (`optimal_rate_cpu_p5`), end-to-end global optimality `closed_form_optimal_p1`, and concrete ergodic-rate specialization `closed_form_optimal_p1_ergodic`.
- [`Papers.arxiv_2603_14812.LocationOptimization`](Papers/arxiv_2603_14812/LocationOptimization.lean): random-matrix placement formulation `(P7)`, slack relaxation `(P8)`, intermediate equality form `(P11)`, **Theorem 6** (`p7_p8_equivalence`), first-order Taylor majorization inequalities (`log_mul_sub_one_le_taylor`, `neg_log_taylor_le_neg_log`, `inv_taylor_le_inv`, `sin_le_taylor`, `inv_sqrt_taylor_le`), conservative inner-approximation soundness (`feasibleP9_imp_feasibleP8`, `anchor_feasibleP9`), and **Algorithm 1** initialization feasibility (`algo1Init_feasibleP11`).

## Theorem Mapping

| Source item | Compiled anchor | Lean declaration |
|:--- |:--- |:--- |
| System model & Table I | Section III, Eqs. `(3)`–`(6)`, Table `T_u V_u` | `userDistance`, `elevationAngle`, `losProbability`, `largeScaleGain`, `rayleighErgodicCoeff`, `ergodicRate`, `uploadLatency`, `minStorage` |
| Theorem 1 & Table II | Section IV-B, Appendix A | `optEta`, `optUploadLatency`, `optMinStorage`, `optimal_data_scheduling` |
| Theorem 2 | Section IV-B | `p2_optimal_to_p1_optimal` |
| Theorem 3 & Table III | Section IV-B (`\label{theo 2}`, Table `B R_S F 2`), Appendix B | `projectToP3`, `p3_optimal_to_p2_optimal` |
| Theorem 4 | Section IV-B, Appendix C | `optBandwidth`, `optTotalBandwidth`, `optimal_bandwidth_p4` |
| Theorem 5 | Section IV-B, Appendix D | `optSatRate`, `optTotalSatRate`, `optTotalCpuFreq`, `optimal_rate_cpu_p5` |
| End-to-end `(P1)` optimality | Section IV-B synthesis | `closed_form_optimal_p1`, `closed_form_optimal_p1_ergodic` |
| Theorem 6 | Section IV-C, Appendix E | `feasibleP7_iff_feasibleP11`, `p7_p8_equivalence` |
| SCA problem `(P9)` & Algorithm 1 | Section IV-C, Eqs. `(19)`–`(22)`, `\label{algorithm 1}` | `feasibleP9_imp_feasibleP8`, `anchor_feasibleP9`, `algo1InitCoords`, `algo1InitVars`, `algo1Init_feasibleP11` |
