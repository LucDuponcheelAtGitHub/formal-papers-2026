# Age Dispersion and Higher-Order AoI in Status Update Systems (`arXiv:2608.01006v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
*Age Dispersion and Higher-Order AoI in Status Update Systems* by Mohammad Moltafet, Roy D. Yates,
Marian Codreanu, and Hamid R. Sadjadpour (`arXiv:2608.01006v1`).

## Source & Attribution

- **Title**: *Age Dispersion and Higher-Order AoI in Status Update Systems*
- **Author(s)**: Mohammad Moltafet, Roy D. Yates, Marian Codreanu, Hamid R. Sadjadpour
- **Copyright**: Copyright © 2026 Mohammad Moltafet, Roy D. Yates, Marian Codreanu, Hamid R. Sadjadpour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.01006 (`arXiv:2608.01006v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled definitions, equations, remarks, lemmas, theorems, and
analytical comparisons from Sections I–IV of `arXiv:2608.01006v1` inside
`namespace Papers.arxiv_2608_01006` across eight leaf modules and the umbrella
`Papers/arxiv_2608_01006/Umbrella.lean`, including a genuine first-principles stochastic
construction of the stationary ergodic M/G/1/1 queue with probabilistic preemption and zero bridge
hypotheses:

- **Section I & Section II-A (`Papers/arxiv_2608_01006/AgeDispersion.lean`)**:
  - Sample-path status update delivery index $N(\tau) = \max\{i : t'_i \le \tau\}$
    (`mostRecentIndex`), freshest received timestamp $U(\tau) = t_{N(\tau)}$
    (`mostRecentTimestamp`), Age of Information $\Delta(\tau) = \tau - t_{N(\tau)}$
    (`aoiProcess`), and age dispersion $D(\tau) = t_{N(\tau)} - t_{N(\tau)-1}$
    (`ageDispersion`), including the Figure 2 (`F_age_disp.pdf`) upper-envelope identity
    $\Delta(\tau) + D(\tau) = \tau - t_{N(\tau)-1}$ (`aoiProcess_add_ageDispersion`).
  - Interdeparture times $Y_i = t'_i - t'_{i-1}$ (`interdepartureTime`), interarrival times
    $X_i = t_i - t_{i-1}$ (`interarrivalTime`), parallelogram areas
    $Q_i = \int_{t'_i}^{t'_{i+1}} D(\tau)\,\mathrm{d}\tau = X_i Y_{i+1}$
    (`dispersionParallelogramArea`, `dispersionParallelogramArea_eq`), and finite-horizon
    time-average age dispersion
    $\overline{D}_n = \frac{1}{t'_n - t'_2} \int_{t'_2}^{t'_n} D(\tau)\,\mathrm{d}\tau = \frac{\sum_{i=2}^{n-1} X_i Y_{i+1}}{\sum_{i=2}^{n-1} Y_{i+1}}$
    (`timeAvgAgeDispersion`, `timeAvgAgeDispersion_eq_sum_integral`,
    `timeAvgAgeDispersion_eq_sum_area_div`, `timeAvgAgeDispersion_eq_sum_mul_div_sum`).
  - Stationary ergodic average age dispersion
    $\overline{D} = \lim_{n \to \infty} \overline{D}_n = \frac{\mathbb{E}[X_i Y_{i+1}]}{\mathbb{E}[Y_{i+1}]}$
    (`avgAgeDispersion`, `tendsto_timeAvgAgeDispersion_of_cesaro`,
    `ae_tendsto_timeAvgAgeDispersion_of_ergodic`), system time $T_i = t'_i - t_i$ (`systemTime`),
    interarrival decomposition $X_i = Y_i + T_{i-1} - T_i$
    (`interarrivalTime_eq_interdepartureTime_add_systemTime_sub`), and independence reduction
    $\overline{D} = \mathbb{E}[Y_i]$ (`avgAgeDispersion_eq_integral_of_indepFun`).
- **Section III (`Papers/arxiv_2608_01006/HigherOrderAoi.lean`)**:
  - $k$-th order age dispersion $D^{(k)}(\tau) = t_{N(\tau)} - t_{N(\tau)-k}$ (`kthAgeDispersion`),
    prior age dispersion $D_j(\tau) = t_{N(\tau)-j+1} - t_{N(\tau)-j}$ (`priorAgeDispersion`),
    telescoping sum $D^{(k)}(\tau) = \sum_{j=1}^k D_j(\tau)$
    (`kthAgeDispersion_eq_sum_priorAgeDispersion`), prior parallelogram area
    $Q_i^j = \int_{t'_i}^{t'_{i+1}} D_j(\tau)\,\mathrm{d}\tau = Y_{i+1} X_{i-j+1}$
    (`priorParallelogramArea`, `priorParallelogramArea_eq`), finite-horizon average
    $\overline{D}_n^{(k)}$ (`timeAvgKthAgeDispersion`,
    `timeAvgKthAgeDispersion_eq_sum_mul_div_sum`), and stationary ergodic average
    $\overline{D}^{(k)} = \frac{\mathbb{E}[Y_{i+1} \sum_{j=1}^k X_{i-j+1}]}{\mathbb{E}[Y_{i+1}]}$
    (`avgKthAgeDispersion`, `ae_tendsto_timeAvgKthAgeDispersion_of_ergodic`).
  - Definition 1 and Lemma 1: $k$-th order AoI $\Delta^{(k)}(\tau) = \tau - t_{N(\tau)-(k-1)}$
    (`kthAoiProcess`), Figure 3 (`H_AD_II.pdf`) identity
    $\Delta^{(k)}(\tau) = \Delta(\tau) + D^{(k-1)}(\tau)$
    (`kthAoiProcess_eq_aoiProcess_add_kthAgeDispersion`), finite-horizon decomposition
    (`timeAvgKthAoi_eq_timeAvgAoiFrom_add_timeAvgKthAgeDispersion`), stationary ensemble
    decomposition $\Delta^{(k)} = \Delta + \overline{D}^{(k-1)}$
    (`avgKthAoi_eq_avgAoi_add_avgKthAgeDispersion`), almost-sure ergodic convergence
    (`ae_tendsto_timeAvgAoiFrom_of_ergodic`, `ae_tendsto_timeAvgKthAoi_of_ergodic`), and
    higher-order dispersion collapse $\overline{D}^{(k-1)} = (k - 1)\mathbb{E}[Y]$
    (`avgKthAgeDispersion_eq_sub_one_mul_integral`).
- **Section II-B & Section III Closed-Form Formulas (`Papers/arxiv_2608_01006/MG11Preemption.lean`)**:
  - Service-time Laplace transform $L_S(s) = \mathbb{E}[e^{-s S}]$ (`serviceLaplace`) and weighted
    Laplace transform $L'_S(s) = \mathbb{E}[S e^{-s S}]$ (`serviceWeightedLaplace`) on any
    nonnegative probability measure $\nu$, mean interdeparture time
    $\mathbb{E}[Y] = \frac{L_S(\lambda\theta)(\theta - 1) + 1}{\lambda\theta L_S(\lambda\theta)}$
    (`mg11MeanInterdeparture`), Remark 1 specializations to preemptive ($\theta = 1$,
    $\overline{D}_{\mathrm{P}} = \frac{1}{\lambda L_S(\lambda)}$, `mg11PreemptiveDispersion`) and
    non-preemptive ($\theta \to 0^+$, $\overline{D}_{\mathrm{NP}} = \mathbb{E}[S] + \frac{1}{\lambda}$,
    `mg11NonPreemptiveDispersion`, `hasDerivWithinAt_serviceLaplace_Ici_zero`,
    `tendsto_mg11MeanInterdeparture_nhdsGT_zero`,
    `tendsto_mg11MeanInterdeparture_nhdsGT_zero_of_hasDerivWithinAt`,
    `tendsto_mg11MeanInterdeparture_nhdsNE_zero`) policies,
    average AoI $\Delta$ (`mg11MeanAoi`), $k$-th order AoI $\Delta^{(k)}$ (`mg11MeanKthAoi`),
    and weighted sum objective $\Delta + \alpha\overline{D}$ (`mg11WeightedObjective`).
- **First-Principles Stochastic M/G/1/1 Queue & Ergodic Process (`MG11Thinning.lean`, `MG11Cycle.lean`, `MG11CycleMoments.lean`, `MG11Process.lean`, `Papers/arxiv_2608_01006/Umbrella.lean`)**:
  - Poisson $\theta$-thinning of marked arrival streams (`mg11PreemptStreamLaw`,
    `mg11ThinnedClock`, `hasLaw_mg11ThinnedClock_expMeasure`).
  - Renewal cycle construction (`MG11Cycle`, `mg11CycleLaw`), raw-stream pushforward coupling
    (`map_mg11RawCycleLaw_eq_mg11CycleLaw`), exact first and second cycle moments of $T$, $B$, and
    $Y = I + B$ (`integral_mg11CycleSystemTime`, `integral_mg11CycleInterdeparture`,
    `integral_mg11CycleInterdeparture_sq`, `mg11Cycle_aoi_eq_mg11MeanAoi`).
  - Stationary ergodic infinite-product M/G/1/1 process (`mg11ProcessLaw`,
    `ergodic_shift_mg11ProcessLaw`) and non-preemptive ($\theta = 0$) process
    (`mg11NonPreemptiveProcessLaw`), proving zero-bridge-hypothesis headline theorems for Eq. (9)
    (`avgAgeDispersion_mg11_eq`), Eq. (23) (`avgKthAgeDispersion_mg11_eq`), Theorem 1 / Eqs. (21)–(22)
    (`avgKthAoi_mg11_eq`, `ae_tendsto_timeAvgKthAoi_mg11`), Remark 1
    (`avgAgeDispersion_mg11_nonPreemptive_eq`), and an unconditional Gamma stochastic witness
    (`exists_stationary_mg11_gamma_witness`).
- **Section IV (`Papers/arxiv_2608_01006/GammaAnalysis.lean`)**:
  - Gamma service-time distribution (`TauCeti.Probability.gammaMeasure κ β`): PDF, mean
    $\mathbb{E}[S] = \kappa/\beta$, service rate $\mu = \beta/\kappa$, variance $\kappa/\beta^2$,
    Laplace transform $L_S(s) = (\beta/(\beta + s))^\kappa$, and weighted Laplace transform
    $L'_S(s) = \frac{\kappa}{\beta + s}(\beta/(\beta + s))^\kappa$.
  - Hazard-rate trichotomy (`strictAntiOn_hazardRate_gammaMeasure_of_lt_one`,
    `hazardRate_gammaMeasure_one`, `strictMonoOn_hazardRate_gammaMeasure_of_one_lt`,
    `isDFR_gammaMeasure`, `isIFR_gammaMeasure`), preemptive vs. non-preemptive dispersion
    trichotomy for $\mathrm{Gamma}(\kappa, \kappa\mu)$, $\theta$-monotonicity, $\lambda$-monotonicity
    with sharp thresholds, and exact analytical benchmarks from Figures 4–6.

## Section-to-Module Mapping

| Paper Section (`arXiv:2608.01006v1`) | Lean Module(s) |
| :--- | :--- |
| Section I (Introduction) & Section II-A (Age Dispersion) | `Papers/arxiv_2608_01006/AgeDispersion.lean` |
| Section II-B (M/G/1/1 with Probabilistic Preemption) | `Papers/arxiv_2608_01006/AgeDispersion.lean`, `Papers/arxiv_2608_01006/MG11Preemption.lean`, `Papers/arxiv_2608_01006/MG11Thinning.lean`, `Papers/arxiv_2608_01006/MG11Cycle.lean`, `Papers/arxiv_2608_01006/MG11CycleMoments.lean`, `Papers/arxiv_2608_01006/MG11Process.lean`, `Papers/arxiv_2608_01006/Umbrella.lean` |
| Section III ($k$-th Order Age Dispersion & $k$-th Order AoI) | `Papers/arxiv_2608_01006/HigherOrderAoi.lean`, `Papers/arxiv_2608_01006/MG11Preemption.lean`, `Papers/arxiv_2608_01006/MG11Process.lean`, `Papers/arxiv_2608_01006/Umbrella.lean` |
| Section IV (Numerical Results & Gamma Service-Time Analysis) | `Papers/arxiv_2608_01006/GammaAnalysis.lean`, `Papers/arxiv_2608_01006/Umbrella.lean` |

## Formalization Notes

Clarifications, counterexamples with sharp threshold repairs, and technical Lean adaptations for
`Age_Dispersion.tex` (`arXiv:2608.01006v1`), all proved under standard Lean axioms:

1. **Arrival-rate monotonicity of $\overline{D}_{\mathrm{P}}(\lambda)$ for $\kappa > 1$**
   (`Age_Dispersion.tex:743-745`, `arXiv:2608.01006v1`, discussion of Figure 6): the prose states
   that $\overline{D}_{\mathrm{P}}(\lambda)$ is increasing in $\lambda$ when $\kappa > 1$. For
   $\mathrm{Gamma}(\kappa, \kappa\mu)$ service times with $\kappa > 1$ and $\mu > 0$,
   $\overline{D}_{\mathrm{P}}(\lambda)$ is not monotone increasing on all of $(0, \infty)$
   (`Papers.arxiv_2608_01006.not_monotoneOn_mg11PreemptiveDispersion_gammaMeasure_of_one_lt`;
   concrete instance at $\kappa = \beta = 2$ in
   `Papers.arxiv_2608_01006.mg11PreemptiveDispersion_gamma_two_two_counterexample`). Instead,
   $\overline{D}_{\mathrm{P}}(\lambda)$ is strictly decreasing on $(0, \kappa\mu/(\kappa - 1)]$
   (`Papers.arxiv_2608_01006.strictAntiOn_mg11PreemptiveDispersion_gammaMeasure_Ioc_of_one_lt`),
   attains its unique global minimum on $(0, \infty)$ at $\lambda^\star = \kappa\mu/(\kappa - 1)$
   (`Papers.arxiv_2608_01006.isMinOn_mg11PreemptiveDispersion_gammaMeasure_of_one_lt`), and is
   strictly increasing on $[\kappa\mu/(\kappa - 1), \infty)$
   (`Papers.arxiv_2608_01006.strictMonoOn_mg11PreemptiveDispersion_gammaMeasure_of_one_lt`).
2. **Preemption-probability monotonicity of $\Delta(\theta) + \alpha\overline{D}(\theta)$ for
   $\kappa > 1$** (`Age_Dispersion.tex:663`, `arXiv:2608.01006v1`, discussion of Figure 4(c)): the
   prose states that for $\kappa > 1$, increasing $\theta$ increases the average $(\alpha+1)$-th
   order AoI $\Delta(\theta) + \alpha\overline{D}(\theta)$. At $(\kappa, \beta) = (2, 2)$ and
   $\lambda = 2$, the $\alpha = 0$ curve $\Delta(\theta)$ is not monotone increasing on $(0, 1]$
   (`Papers.arxiv_2608_01006.not_monotoneOn_mg11WeightedObjective_gamma_two_two_zero`), and in
   fact non-monotonicity on $(0, 1]$ holds for every $0 \le \alpha < 1$
   (`Papers.arxiv_2608_01006.not_monotoneOn_mg11WeightedObjective_gamma_two_two_of_lt_one`),
   whereas the weighted objective is strictly increasing in $\theta$ on $(0, \infty)$ whenever
   $\alpha \ge 1$
   (`Papers.arxiv_2608_01006.strictMonoOn_mg11WeightedObjective_gamma_two_two_of_one_le`).
3. **Unconditional right-hand $\theta \to 0^+$ limit in Remark 1 (`Age_Dispersion.tex:295-303`)**:
   In `Papers/arxiv_2608_01006/MG11Preemption.lean`, `tendsto_mg11MeanInterdeparture_nhdsGT_zero`
   establishes the $\theta \to 0^+$ limit $\overline{D}_{\mathrm{NP}} = \mathbb{E}[S] + 1/\lambda$
   for any nonnegative probability measure $\nu$ with finite mean (`Integrable id ν`), using
   `hasDerivWithinAt_serviceLaplace_Ici_zero` on $[0, \infty)$ without assuming a finite left-hand
   moment-generating function or two-sided differentiability at $0$.
4. **Natural-number index guards on stationary $k$-th order identities**:
   In `HigherOrderAoi.lean`, `MG11Process.lean`, and `Umbrella.lean`, the stationary $k$-th order
   formulas carry explicit hypotheses `1 ≤ k` and `k - 1 ≤ i` so that expressions involving
   `k - 1` and `i - j + 1` do not clamp under Lean's truncating natural-number subtraction.
