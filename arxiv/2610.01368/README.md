# Communication and Sensing Coverage of UAV Corridor under Beam Misalignment Error

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Harris K. Armeniakos, Petros S. Bithas, Konstantinos Maliatsos, Christos Masouros, and Athanasios G. Kanatas, *Communication and Sensing Coverage of UAV Corridor under Beam Misalignment Error* (`arXiv:2610.01368v1`, `main_v2.tex`).

All definitions, intermediate derivations, coverage-probability identities, non-vacuity witnesses, and formal counterexamples to compiled typographical discrepancies are proved inside `namespace Papers.arxiv_2610_01368` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero extra axioms.

## Formalization Notes

The notes below record three compiled typographical discrepancies identified in `main_v2.tex` (`arXiv:2610.01368v1`) together with their formal Lean 4 counterexamples in `Papers/arxiv-2610.01368/Errata.lean` and the repairs used in the formalization.

All counterexamples below satisfy all standing parameter constraints of `JCASParams` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing `1 +` in the LoS Link Probability Formula (Section II-C)

- **Compiled location**: `main_v2.tex:189` (Section II-C, inline definition of $P_L(\mathbf{w}_i)$).
- **Printed statement**:
  $$P_L(\mathbf{w}_i) = \frac{1}{\alpha \exp\!\big[-b\big(\arctan(z_i / \sqrt{x_i^2 + y_i^2}) \tfrac{180}{\pi} - \alpha\big)\big]}, \qquad P_N(\mathbf{w}_i) = 1 - P_L(\mathbf{w}_i).$$
- **Note**: The denominator omits the leading `1 +` of the Al-Hourani modified sigmoid LoS probability model. Without `1 +`, $P_L(\mathbf{w}_i)$ grows unboundedly above $1$ at moderate elevation angles and $P_N(\mathbf{w}_i)$ becomes strictly negative, violating the requirement that $(P_L(\mathbf{w}_i), P_N(\mathbf{w}_i))$ form a probability distribution.
- **Formal counterexample**: `Papers.arxiv_2610_01368.paperRawLosProb_gt_one_default` (`Errata.lean`) proves that under the Section IV baseline parameters `defaultJCASParams` (`α = 6.7309`, `b = 0.4434`, `L = 100`, `R = 5`, `h = 100`), the point `w₀ = (1, 0, 100)` inside the corridor satisfies `1 < paperRawLosProb defaultJCASParams.α defaultJCASParams.b w₀` and `paperRawNlosProb defaultJCASParams.α defaultJCASParams.b w₀ < 0`.
- **Formalization**: `losProb` (`Defs.lean`) uses the standard denominator `1 + α * Real.exp (-b * (elevAngleDeg w - α))`, ensuring $0 < P_L(\mathbf{w}) < 1$ and $0 < P_N(\mathbf{w}) < 1$ everywhere (`losProb_pos`, `losProb_lt_one` in `CorridorGeometry.lean`).

### 2. Squared Antenna Gain and Path-Loss Exponents in Lemma 3 (Section III-B)

- **Compiled location**: `main_v2.tex:277-281` (Section III-B, Lemma 3).
- **Printed statement**:
  $$\mathcal{L}_{I_c}(s \mid \mathbf{w}_0, \boldsymbol{\epsilon}) = \left[\int_{\mathcal{C}} \sum_{t \in \{L, N\}} \left(1 + \frac{s\, g_{\mathrm{mis}}^{\boldsymbol{\epsilon}}(\mathbf{w}_i \mid \mathbf{w}_0)^2}{m_t l^{-2}(\mathbf{w}_i)}\right)^{-m_t} P_t(\mathbf{w}_i) f_{\mathbf{w}_i}(\mathbf{w}_i)\,\mathrm{d}\mathbf{w}_i\right]^{N-1}.$$
- **Note**: In eq. (4) (`main_v2.tex:218`), uplink communication interference is
  $$I_c = \sum_{i \in \Phi^{!!}} g_{\mathrm{mis}}^{\boldsymbol{\epsilon}}(\theta_i, \theta_0, \phi_i, \phi_0)\, h_i^c\, l(\mathbf{w}_i),$$
  with linear antenna gain and linear path loss (in contrast to two-way radar sensing clutter in eq. (3), which squares both factors). Lemma 3 inadvertently copies the squared factors `g_{mis}^2` and `l^{-2}` from Lemma 2 instead of `g_{mis}` and `l^{-1}`.
- **Formal counterexample**: `Papers.arxiv_2610_01368.lemma3_literal_ne_comm_laplace_default` (`Errata.lean`) proves that under `defaultJCASParams` at `w₀ = (0, 0, 100)`, `ε = (0, 0)`, and `s = 1`, `paperLemma3Laplace` differs strictly from the true conditional Laplace transform $\mathbb{E}[\exp(-s I_c) \mid \mathbf{w}_0, \boldsymbol{\epsilon}]$ of eq. (4).
- **Formalization**: `lemma3CommLaplace` (`LaplaceTransforms.lean`) replaces $g_{\mathrm{mis}}^{\boldsymbol{\epsilon}}(\mathbf{w}_i \mid \mathbf{w}_0)^2$ and $l_t(\mathbf{w}_i)^{-2}$ by $g_{\mathrm{mis}}^{\boldsymbol{\epsilon}}(\mathbf{w}_i \mid \mathbf{w}_0)$ and $l_t(\mathbf{w}_i)^{-1}$, proved in `lemma3_condCommLaplace`.

### 3. Squared Antenna Gain and Path-Loss Exponents in Proposition 2 (Section III-B)

- **Compiled location**: `main_v2.tex:287-294` (Section III-B, Proposition 2).
- **Printed statement**:
  $$\mathcal{P}_c(\theta_c \mid \mathbf{w}_0, \boldsymbol{\epsilon}, t) = \sum_{k=0}^{m_t - 1} \frac{(-s_0(\mathbf{w}_0, \boldsymbol{\epsilon}))^k}{k!} \left[\frac{\partial^k \mathcal{L}_{I_c}(s \mid \mathbf{w}_0, \boldsymbol{\epsilon})}{\partial s^k}\right]_{s = s_0(\mathbf{w}_0, \boldsymbol{\epsilon})}, \qquad s_0(\mathbf{w}_0, \boldsymbol{\epsilon}) = \frac{m_t \theta_c}{g_{\mathrm{mis}}^{\boldsymbol{\epsilon}}(\theta_0, \phi_0)^2 l^2(\mathbf{w}_0)}.$$
- **Note**: Consistent with eq. (4) (`main_v2.tex:218`), the desired uplink signal power is $S_0 = g_{\mathrm{mis}}^{\boldsymbol{\epsilon}}(\theta_0, \theta_0, \phi_0, \phi_0)\, h_0^c\, l(\mathbf{w}_0)$ (linear in $g_{\mathrm{mis}}^{\boldsymbol{\epsilon}}$ and $l$), so the Erlang threshold point is $s_0(\mathbf{w}_0, \boldsymbol{\epsilon}) = \frac{m_t \theta_c}{g_{\mathrm{mis}}^{\boldsymbol{\epsilon}}(\theta_0, \phi_0)\, l(\mathbf{w}_0)}$ and the Laplace transform $\mathcal{L}_{I_c}$ is the linear-exponent expression from amended Lemma 3.
- **Formal counterexample**: `Papers.arxiv_2610_01368.prop2_literal_ne_comm_cp` (`Errata.lean`) proves on the genuine parameter witness `errataProp2WitnessParams` (`L = 100`, `R = 5`, `h = 100`, `N = 2`, `m_L = m_N = 1`, `G_max = 0`, `α_L = α_N = 2`) at `w₀ = (0, 0, 95)`, `ε = (0, 0)`, `t = .LoS`, and `θ_c = 1` that `paperProp2CommCP` differs strictly from the true conditional probability $\mathbb{P}(\mathrm{SIR}_c > 1 \mid \mathbf{w}_0, \boldsymbol{\epsilon}, \mathrm{LoS})$.
- **Formalization**: `prop2CommS0` and `prop2CommCP` (`ConditionalCoverage.lean`) use the linear antenna gain and path loss in both $s_0$ and `lemma3CommLaplace`, proved in `proposition2_condCommCP`.

### Minor Formalization & Notational Notes

- **Sensing echo gain argument (`main_v2.tex:212`, eq. (3))**: Eq. (3) writes $g_{\mathrm{mis}}^{\boldsymbol{\epsilon}}(\theta, \theta_0, \phi, \phi_0)^2$ in the numerator for the tracked UAV-UE's echo power, whereas eq. (4) (`main_v2.tex:218`) and Proposition 1 (`main_v2.tex:267`) evaluate the tracked link's gain at $(\theta_0, \theta_0, \phi_0, \phi_0)$ (abbreviated $g_{\mathrm{mis}}^{\boldsymbol{\epsilon}}(\theta_0, \phi_0)$ in Propositions 1–2 and $g_{\mathrm{mis}}^{\boldsymbol{\epsilon}}(\theta_i, \phi_i)$ in Appendix A, `main_v2.tex:378-379`). The formalization evaluates both desired signals at `misalignedGainAt p ε w₀ w₀`.
- **Implicit link-state dependence of $s_0$ (`main_v2.tex:267, 294`)**: Both Propositions 1 and 2 write $s_0(\mathbf{w}_0, \boldsymbol{\epsilon})$ while its formula depends on the conditioned link state $t \in \{L, N\}$ through $m_t$ and $l_t(\mathbf{w}_0)$; `prop1SensingS0` and `prop2CommS0` pass `t` explicitly.
- **Angular units (`main_v2.tex:185, 189, 253, 330`)**: `elevAngleDeg` explicitly multiplies radians by `180 / Real.pi` as written in Section II-C, while the 3GPP antenna gains and bivariate misalignment errors are parameterized consistently in radians inside `JCASParams` (e.g., $45^\circ = \pi / 4$ in `defaultJCASParams`).
- **Standing regularity assumptions**: `JCASParams` makes explicit the positive geometry, beamwidth, scaling, path-loss, Nakagami shape (`m_L, m_N ≥ 1`), correlation (`|ρ| < 1`), non-trivial corridor (`R < h`), and multi-UAV (`N ≥ 2`) assumptions required for the integrals and ratios to be well-posed.

## Source & Attribution

- **Title**: *Communication and Sensing Coverage of UAV Corridor under Beam Misalignment Error*
- **Author(s)**: Harris K. Armeniakos, Petros S. Bithas, Konstantinos Maliatsos, Christos Masouros, Athanasios G. Kanatas
- **Copyright**: Copyright © 2026 Harris K. Armeniakos, Petros S. Bithas, Konstantinos Maliatsos, Christos Masouros, Athanasios G. Kanatas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.01368 (`arXiv:2610.01368v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Exact formalized source**: `arXiv:2610.01368v1` (`main_v2.tex`, Sections II–IV and Appendices A–B).
- **Mathematical scope**: Formalizes the complete stochastic-geometry model of a finite cylindrical 3D UAV corridor (`corridorSet`, `corridorMeasure`), 3GPP 3D antenna radiation gain (`antennaFactor3D`, `misalignedGainAt`), correlated bivariate normal 3D beam misalignment error (`misalignmentMeasure` via `bivariateStdNormal`), probabilistic LoS/NLoS blockage (`losProb`, `nlosProb`, `pathLoss`), integer Nakagami-`m` small-scale fading (`Gamma(m_t, m_t)`), Swerling I exponential target RCS (`Exp(1 / σ̄)`), sensing clutter and uplink communication SIRs (`sensingSIR`, `commSIR`), Definition 1 (`jcasCoverageProb`), Lemma 1, Lemma 2 (Appendix A), amended Lemma 3, Proposition 1, amended Proposition 2, and Theorem 1 (Appendix B).
- **Source discrepancies & repairs**: Three typographical/copy-paste discrepancies in `main_v2.tex` (a missing `1 +` in the LoS link probability formula in Section II-C, and squared sensing-style antenna/path-loss exponents copied into uplink communication Lemma 3 and Proposition 2 in Section III-B) are formally refuted on genuine parameter witnesses (`defaultJCASParams` and `errataProp2WitnessParams`) in `Errata.lean` and repaired consistently with eq. (4) in the main statements. See `## Formalization Notes` for details.
- **Non-theorem simulation boundary**: Section IV of `arXiv:2610.01368v1` presents Monte Carlo simulation plots (Figs. 2–4) comparing numerical evaluations against simulated JCAS coverage curves and illustrating an optimal corridor height `h*`. Those empirical plot curves are not mathematical theorems and are not formalized as numerical figures; the baseline analytical parameter tuple (`defaultJCASParams`) and strict non-degeneracy `0 < jcasCoverageProb defaultJCASParams 1 1 < 1` (`defaultJCASParams_coverageProb_nonvacuous`) are proved in Lean.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2610.01368.lean` | Top-level umbrella importing all paper submodules |
| `Papers/arxiv-2610.01368/Defs.lean` | System parameters (`JCASParams`, `defaultJCASParams`), 3GPP antenna pattern, corridor, channel, joint measure, SIRs, Definition 1 |
| `Papers/arxiv-2610.01368/CorridorGeometry.lean` | Lemma 1 (`corridorSet` bounds, volume, PDF normalization, uniform measure), geometric/channel bounds, measurability, MGFs |
| `Papers/arxiv-2610.01368/ErlangDifferentiation.lean` | General Erlang/Gamma survival identity and higher-derivative Laplace transform identities |
| `Papers/arxiv-2610.01368/Errata.lean` | Formal counterexamples (`paperRawLosProb_gt_one_default`, `lemma3_literal_ne_comm_laplace_default`, `prop2_literal_ne_comm_cp`) |
| `Papers/arxiv-2610.01368/LaplaceTransforms.lean` | Lemma 2 (Appendix A) and amended Lemma 3 for interference Laplace transforms |
| `Papers/arxiv-2610.01368/ConditionalCoverage.lean` | Proposition 1 and amended Proposition 2 for conditional sensing and communication coverage |
| `Papers/arxiv-2610.01368/CoverageAnalysis.lean` | Theorem 1 (Appendix B) for joint JCAS coverage probability and strict non-vacuity check |

## Formalized Results

| Paper Reference (`main_v2.tex`) | Lean Declaration (`Papers.arxiv_2610_01368`) | Status |
|:--- |:--- |:--- |
| Section II-A–D, eqs. (1)–(4) | `JCASParams`, `corridorSet`, `antennaFactor3D`, `misalignedGainAt`, `losProb`, `pathLoss`, `jcasMeasure`, `sensingSIR`, `commSIR` | Faithful (`losProb` repaired; see `## Formalization Notes`) |
| Definition 1 (`main_v2.tex:228`) | `jcasCoverageProb` | Faithful |
| Lemma 1 (`main_v2.tex:235-246`) | `mem_corridorSet_cartesian_iff`, `volume_corridorSet`, `integral_corridorPDF_eq_one`, `corridorMeasure_eq_withDensity`, `isProbabilityMeasure_corridorMeasure` | Faithful |
| Lemma 2 & Appendix A (`main_v2.tex:248-255, 372-385`) | `lemma2SensingLaplace`, `lemma2_condSensingLaplace_measure`, `lemma2_condSensingLaplace`, `iteratedDeriv_condSensingLaplace_eq_lemma2` | Faithful |
| Lemma 3 (`main_v2.tex:277-283`) | `lemma3CommLaplace`, `lemma3_condCommLaplace_measure`, `lemma3_condCommLaplace`, `iteratedDeriv_condCommLaplace_eq_lemma3` | Repaired (see `Errata.lean`, `## Formalization Notes`) |
| Proposition 1 (`main_v2.tex:260-269`) | `prop1SensingS0`, `prop1SensingCP`, `proposition1_condSensingCP` | Faithful |
| Proposition 2 (`main_v2.tex:287-297`) | `prop2CommS0`, `prop2CommCP`, `proposition2_condCommCP` | Repaired (see `Errata.lean`, `## Formalization Notes`) |
| Theorem 1 & Appendix B (`main_v2.tex:302-312, 387-439`) | `theorem1_jcasCoverageProb_measure`, `theorem1_jcasCoverageProb` | Faithful (inherits repaired `prop2CommCP`) |
| Section IV baseline (`main_v2.tex:330`) | `defaultJCASParams`, `defaultJCASParams_coverageProb_nonvacuous` | Non-vacuity verified (`0 < P_{cs}(1, 1) < 1`) |

## Verification

Verified under Lean 4 (`v4.36.0`) via `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2610_01368'`, and `lake exe axioms --module 'Papers.arxiv_2610_01368'`.
