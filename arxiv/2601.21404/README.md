# Formalization of *The full diapason of convergence rates of Birkhoff averages for ergodic flows*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The full diapason of convergence rates of Birkhoff averages for ergodic flows*
- **Author(s)**: I. V. Podvigin, V. V. Ryzhikov
- **Copyright**: Copyright © 2026 I. V. Podvigin, V. V. Ryzhikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.21404 (`arXiv:2601.21404v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes every compiled theorem (– in the English text and the parallel Russian text) and Section 2 convergence-rate bound from `BirkForArxiv.tex` (`arXiv:2601.21404v1`, submitted 2026-01-29). All declarations live strictly inside `namespace Papers.arxiv_2601_21404` and are verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

Section 6 (`Concluding remarks`) poses open problems (higher regularity thresholds via Kowada and optimal weight distributions) without new theorem statements, and is outside the formalization scope.

### Generalizations and Structural Hypotheses

- **Theorem 3.1 (, `odometerFlow_slow_convergence`)**: Generalizes the paper statement by omitting the hypothesis $2^{p_n - 2} < d_m 2^{p_m - 1}$ ($m > n$), since $|A(f_m, t_n, q)| \le a_m$ holds pointwise from $|f_m| \le a_m$, and by dropping the divergence condition $\sum_n a_n d_n 2^{p_n} = \infty$ as a hypothesis on the upper/lower rate theorem while realizing both conditions in the explicit witnesses `exists_odometerFlow_slow_witness`, `odometerFlow_slow_witness_instantiated`, and `exists_odometerFlow_slow_for_rates`.
- **Theorem 4.1 (, `exists_integrable_zeroMean_slow_birkhoffAverage`, `exists_integrable_zeroMean_slow_birkhoffAverage_of_flow`, and `_nhdsGT` forms)**: Assumes `[MeasurableSpace.CountablySeparated X]` (standard Borel / Lebesgue space regularity required by the continuous Rokhlin tower theorem `MeasureTheory.exists_continuous_rokhlin_tower`) and accepts any eventually positive rate $\varphi(t) \to 0$ (in particular `Tendsto φ atTop (𝓝[>] 0)`, formalizing $\varphi(t) \to +0$).
- **Theorem 5.1 (, `exists_continuous_zeroMean_torusWinding_slow_birkhoffAverage` and `_nhdsGT` form)**: Holds for every irrational slope $c \in \mathbb{R}$ and every eventually positive rate $\varphi(t) \to 0$ (`Tendsto φ atTop (𝓝[>] 0)`).

## Formalization Notes

All notes below refer to `BirkForArxiv.tex` (`arXiv:2601.21404v1`, submitted 2026-01-29). Three proof-step discrepancies in Sections 4 and 5 were identified during formalization, verified by compiling counterexamples under standard Lean axioms in `Papers/arxiv_2601_21404/Counterexamples.lean`, and repaired while proving the full target theorems ( and ):

1. **Section 4, set-intersection step $\mathcal{F} = \bigcap_{n=1}^\infty (\mathcal{E}_n \cup \mathcal{D}_n)$ (`BirkForArxiv.tex:312–324`, Ru. `718–731`, `arXiv:2601.21404v1`)**:
   - **Observation**: In the proof of Theorem 4.1, the text defines $\mathcal{F} = \bigcap_{n=1}^\infty (\mathcal{E}_n \cup \mathcal{D}_n)$ (`L312`; Ru. `L718`) and asserts for every $x \in \mathcal{F}$ that either $|A(f, t_n, x)| = a_n(1 + \alpha_n)$ or $|A(f, t_n, x)| = \alpha_n a_n$ (`L316`; Ru. `L722`), where $\alpha_n a_n = \sum_{m>n} a_m$ (`L273`; Ru. `L680`), concluding that $|A(f, t_n, x)| / \varphi(t_n) \to +\infty$ for all $x \in \mathcal{F}$ (`L320–324`; Ru. `L726–730`). However, the tail sum $\alpha_n a_n$ only bounds $|A(\sum_{m>n} f_m, t_n, x)|$ from above (and prefix averages need not vanish), and membership $x \in \bigcap_{n=1}^\infty (\mathcal{E}_n \cup \mathcal{D}_n)$ allows $x \in \mathcal{E}_n$ for all $n$, where $|A(f, t_n, x)| / \varphi(t_n)$ can tend to $0$.
   - **Counterexample**: `Papers.arxiv_2601_21404.sec4_birkhoff_cap_counterexample` (`Counterexamples.lean`) constructs an explicit Section 4 block series $f = \sum_{n=0}^\infty f_n$ on `UnitAddTorus (Fin 2)` under the aperiodic ergodic flow `torusWindingFlow (Real.sqrt 2)` and rate $\varphi(t) = 1 / \sqrt{\max(t, 1)}$ satisfying conditions `(I)`–`(III)` such that $\mathcal{F} = \bigcap_{n=0}^\infty (\mathcal{E}_n \cup \mathcal{D}_n)$ has positive measure and $0 \in \mathcal{F}$, yet $|A(f, t_0, 0)| = 0$ (differing from both $a_0(1 + \alpha_0)$ and $\alpha_0 a_0$) and $|A(f, t_n, 0)| / \varphi(t_n) \to 0$ as $n \to \infty$.
   - **Repair**: `Papers.arxiv_2601_21404.exists_integrable_zeroMean_slow_birkhoffAverage` (`GeneralFlowSlow.lean`) replaces $\bigcap_{n=1}^\infty (\mathcal{E}_n \cup \mathcal{D}_n)$ by the upper limit $F_{\lim} = \bigcap_{N=0}^\infty \bigcup_{n \ge N} \mathcal{D}_n$ (of measure $\ge 49/128 > 0$), along which $|A(f, t_n, x)| \ge a_n / 4$ infinitely often, and upgrades to almost every $x$ via the ergodic zero-one law `Papers.arxiv_2601_21404.ae_hasSlowBirkhoffRate_of_ergodic` (`MaximumRate.lean`).

2. **Section 5, rational approximation rate $o(1/q_n^2)$ for arbitrary irrational slopes (`BirkForArxiv.tex:330–334, 345–351, 389`, Ru. `736–740, 750–756, 795`, `arXiv:2601.21404v1`)**:
   - **Observation**: Theorem 5.1 is stated for an arbitrary ergodic linear torus winding $T_t(x, y) = (\{x + t\}, \{y + c t\})$ ($c$ irrational), yet the proof assumes $0 < c - p_n/q_n = \beta_n / q_n^2 = o(1/q_n^2)$ (`L333`; Ru. `L739`), giving $\mathrm{Area}(R_n) = 1 - \beta_n \to 1$ (`L347`; Ru. `L752`). For badly approximable irrationals such as $c = \sqrt{2}$, $|c - p/q| q^2$ is bounded away from $0$, so no sequence $p_n / q_n$ achieves $o(1/q_n^2)$ and $\mathrm{Area}(R_n)$ cannot approach $1$.
   - **Counterexample**: `Papers.arxiv_2601_21404.sqrt_two_badly_approximable` (`Counterexamples.lean`) proves that for every $p \in \mathbb{Z}$ and $q \in \mathbb{N}$ with $q \ge 1$, $|\sqrt{2} - p/q| q^2 > 1/4$, and whenever $p/q < \sqrt{2}$, $(\sqrt{2} - p/q) q^2 > 1/3$ and $1 - q^2(\sqrt{2} - p/q) < 2/3$.
   - **Repair**: `Papers.arxiv_2601_21404.exists_coprime_rat_approx_two_thirds` (`TorusWinding.lean`) and `Papers.arxiv_2601_21404.exists_continuous_zeroMean_torusWinding_slow_birkhoffAverage` (`TorusWindingSlow.lean`) use two-sided continued-fraction convergents of an arbitrary `Irrational c` satisfying $|c - p_n/q_n| q_n^2 \le 2/3$, giving embedded parallelograms of area $1 - \beta_n \ge 1/3$, core sets `coreParallelogramSet` of measure $\ge 1/144$, and almost-everywhere slow convergence via `ae_hasSlowBirkhoffRate_of_ergodic`.

3. **Section 5, parallelogram orientation (`OX` vs `OY`) and flow-time parametrization (`BirkForArxiv.tex:336, 345–360, 379–386`, Ru. `742, 750–766, 785–792`, `arXiv:2601.21404v1`)**:
   - **Observation**:
     1. In `L336` and `L350` (Ru. `L742`, `L755`), the prose spans $M_n$ by $(q_n, p_n)$ and a side of length $1/q_n$ parallel to the $OX$ axis (note that Fig. 3, `Obmotka.png`, draws the vertical axis labeled $x$ and the horizontal axis labeled $y$, swapped relative to $T_t(x,y) = (\{x+t\}, \{y+ct\})$). With the flow $T_t(x,y) = (\{x+t\}, \{y+ct\})$, taking the short side $(1/q_n, 0)$ parallel to $OX$ yields area $|p_n|/q_n \ne 1$ and fails to be injective on $[0,1)^2 \bmod \mathbb{Z}^2$; a unit-area fundamental parallelogram requires the transverse side $(0, 1/q_n)$ parallel to $OY$.
     2. In `L350`, `L355`, `L360`, and `L380–386` (Ru. `L755`, `L760`, `L766`, `L786–792`), the flow coordinate is parametrized by Euclidean arc length $y_n \in [0, q_n \sqrt{1+c^2}]$ and the flow-time integrals use upper limits $q_m \sqrt{1+c^2}$ and $t_n = \delta_n q_n \sqrt{1+c^2}$. Since $T_s(x, y) = (\{x+s\}, \{y+cs\})$ has Euclidean speed $\sqrt{1+c^2}$, traversing Euclidean length $q_m \sqrt{1+c^2}$ takes flow time $q_m$, not $q_m \sqrt{1+c^2}$.
   - **Counterexamples**:
     - `Papers.arxiv_2601_21404.ox_parallelogram_area_ne_one` and `Papers.arxiv_2601_21404.ox_parallelogram_not_injOn_torus` (`Counterexamples.lean`) prove $|\det \begin{pmatrix} q & 1/q \\ p & 0 \end{pmatrix}| = |p|/q$ ($7/5 \ne 1$ for $(7,5)$, $0$ for $(0,1)$) and exhibit distinct points $(3/7, 0) \ne (0, 5/7)$ in $[0,1)^2$ with equal image on `UnitAddTorus (Fin 2)`.
     - `Papers.arxiv_2601_21404.arc_length_time_not_return` and `Papers.arxiv_2601_21404.arc_length_integral_nonzero` (`Counterexamples.lean`) show `torusWindingFlow (√2) (q * √3) z 0 ≠ z 0` for all $q \ge 1$ and exhibit a continuous zero-mean parallelogram observable with zero `[0, 1]` fiber integrals and strictly positive integral over `[0, √3]`.
   - **Repair**: `Papers.arxiv_2601_21404.torusParallelogramMap`, `torusParallelogramMap_injOn`, `integral_torusParallelogramMap` (`TorusWinding.lean`), and `exists_continuous_zeroMean_torusWinding_slow_birkhoffAverage` (`TorusWindingSlow.lean`) use the `OY`-transverse embedding $\Phi_c(v, s) = (s, v + c s) \bmod \mathbb{Z}^2$ on $[0, W_n) \times [0, q_n)$ parametrized by flow time $s \in [0, q_n)$ with $t_n = q_n / 64$.

## Module Map

| File | Mathematical content |
| :--- | :--- |
| `Papers/arxiv_2601_21404.lean` | Root umbrella re-exporting all nine formalization modules |
| `Papers/arxiv_2601_21404/MaximumRate.lean` | Section 2 unit-circle rotation and bounded-period $O(1/t)$ bounds; `HasSlowBirkhoffRate`, ergodic zero-one law, and non-vacuity witnesses |
| `Papers/arxiv_2601_21404/Odometer.lean` | Dyadic 2-odometer `dyadicOdometer` on `[0, 1)`, measure preservation, and cyclic permutation of dyadic intervals |
| `Papers/arxiv_2601_21404/OdometerFlow.lean` | Suspension flow `odometerSpecialFlow`, level-$n$ rectangle coordinates, vertical-coordinate bound, and Theorem 2.1 |
| `Papers/arxiv_2601_21404/OdometerStep.lean` | Level-$p$ oscillating step observables `odometerSlowStepFn` on `M_p`, value-distribution regions, and strip measures |
| `Papers/arxiv_2601_21404/OdometerSlow.lean` | Theorem 3.1, small-value regions, arbitrary-growth sequence realization `exists_odometerFlow_slow_for_rates`, and witnesses |
| `Papers/arxiv_2601_21404/GeneralFlowSlow.lean` | Theorem 4.1 for general aperiodic ergodic flows (`∀ᶠ t, 0 < φ t` and `𝓝[>] 0` forms) and concrete witness on `(1, √2)` torus winding |
| `Papers/arxiv_2601_21404/TorusWinding.lean` | Irrational linear torus winding flow, ergodicity, two-thirds Diophantine approximations, and `OY`-transverse parallelogram embeddings |
| `Papers/arxiv_2601_21404/TorusWindingSlow.lean` | Continuous trapezoid observables and Theorem 5.1 (, `∀ᶠ t, 0 < φ t` and `𝓝[>] 0` forms) with concrete witness |
| `Papers/arxiv_2601_21404/Counterexamples.lean` | Compiling counterexamples for the Section 4 and Section 5 proof-step notes documented above |

## Correspondence with `BirkForArxiv.tex`

| Source location | Lean declaration(s) |
| :--- | :--- |
| Sec. 2 (L64–69; Ru. L474–479) | `circleTranslationFlow_orbitalIntegral_one_eq`, `circleTranslationFlow_birkhoffAverage_eq_zero_of_nat`, `circleTranslationFlow_birkhoffAverage_eq_zero_of_int`, `abs_circleTranslationFlow_birkhoffAverage_le`, `circleTranslationFlow_maximum_rate_witness` |
| Sec. 2 (L73–86; Ru. L483–496) | `flowPeriod`, `flowPeriod_eq_of_isMinimalPeriod`, `isPeriod_toReal_flowPeriod_of_continuous`, `periodic_flowBirkhoffAverage_sub_periodAverage_le`, `boundedPeriod_flowBirkhoffAverage_rate`, `boundedPeriod_flowBirkhoffAverage_rate_of_bdd`, `boundedPeriod_flowBirkhoffAverage_rate_of_continuous`, `ae_boundedPeriod_flowBirkhoffAverage_rate`, `boundedPeriod_flowBirkhoffAverage_rate_witness` |
| Sec. 2 (L91–96; Ru. L501–506) | `odometerSpecialFlow_eq_specialSemiflow`, `odometerSpecialFlow_measurePreserving`, `odometerSpecialFlow_birkhoffAverage_of_snd_le` |
| Sec. 2 (L98–108; Ru. L508–515) | `dyadicOdometer`, `dyadicOdometer_measurePreserving`, `dyadicOdometer_iterate_dyadicInterval`, `dyadicOdometer_iterate_two_pow_dyadicInterval` |
| Sec. 2, Thm. 2.1  (L130–132; Ru. L535–537) | `odometerFlow_uniform_maximum_rate`, `odometerFlow_uniform_maximum_rate_of_eqOn`, `odometerFlow_zeroMean_of_measurable`, `odometerFlowWitness_maximum_rate`, `odometerFlowWitness_zeroMean` |
| Sec. 3, Thm. 3.1  (L187–189, L211–231; Ru. L593–595, L617–637) | `odometerFlow_slow_convergence`, `odometerFlow_slow_small_region`, `exists_odometerFlow_slow_witness`, `odometerFlow_slow_witness_instantiated`, `exists_odometerFlow_slow_for_rates` |
| Sec. 4, Thm. 4.1  (L239–244; Ru. L646–651) | `exists_integrable_zeroMean_slow_birkhoffAverage`, `exists_integrable_zeroMean_slow_birkhoffAverage_nhdsGT`, `exists_integrable_zeroMean_slow_birkhoffAverage_of_flow`, `exists_integrable_zeroMean_slow_birkhoffAverage_of_flow_nhdsGT`, `exists_slow_birkhoffAverage_torusLinear_one_sqrt_two`, `exists_slow_birkhoffAverage_torusLinear_witness` |
| Sec. 5, Thm. 5.1  (L362–367; Ru. L768–773) | `isErgodicSemiflow_torusWindingFlow`, `exists_continuous_zeroMean_torusWinding_slow_birkhoffAverage`, `exists_continuous_zeroMean_torusWinding_slow_birkhoffAverage_nhdsGT`, `exists_continuous_zeroMean_torusWinding_slow_witness` |
| Sec. 4–5 notes (L312–389; Ru. L718–795) | `sec4_birkhoff_cap_counterexample`, `sqrt_two_badly_approximable`, `ox_parallelogram_area_ne_one`, `ox_parallelogram_not_injOn_torus`, `arc_length_time_not_return`, `arc_length_integral_nonzero` |

## Upstream Carriers Reused

Built directly on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- `PaperLib.Dynamics.Birkhoff.FlowErgodic.{Basic,ErgodicTheorem}` (`flowOrbitalIntegral`, `flowBirkhoffAverage`, `IsErgodicSemiflow`, `circleTranslationFlow`)
- `PaperLib.Dynamics.Flow.{SpecialSemiflow,SuspensionMeasure.Basic}` (`Dynamics.specialSemiflow`, `Dynamics.measurePreserving_specialSemiflow_restrict`)
- `PaperLib.Dynamics.Ergodic.RokhlinAlpern.{ContinuousFlow,ContinuousAperiodic}` (`exists_continuous_rokhlin_tower`, `IsAperiodicVAdd`, `torusLinearAddAction`, `measurableVAdd₂_torusLinear`, `vaddInvariantMeasure_torusLinear`, `isAperiodicVAdd_torusLinear_one_sqrt_two`)
- `TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus` and `TauCeti.Analysis.Fourier.Torus.Decay` (`UnitAddTorus.volume_eq_pi_haarAddCircle`, `UnitAddTorus.mFourierCoeff_eq_integral_volume`)
- `Mathlib` (`UnitAddTorus`, `UnitAddCircle`, `GenContFract.of`, `Irrational`, `Asymptotics.IsLittleO`)
