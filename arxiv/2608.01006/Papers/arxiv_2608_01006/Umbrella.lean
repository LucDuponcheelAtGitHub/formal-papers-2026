module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Roy D. Yates, Marian
   Codreanu, Hamid R. Sadjadpour, "Age Dispersion and Higher-Order AoI in Status Update
   Systems", arXiv:2608.01006 (v1), https://arxiv.org/abs/2608.01006. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01006.AgeDispersion
public import Papers.arxiv_2608_01006.HigherOrderAoi
public import Papers.arxiv_2608_01006.MG11Preemption
public import Papers.arxiv_2608_01006.MG11Cycle
public import Papers.arxiv_2608_01006.MG11CycleMoments
public import Papers.arxiv_2608_01006.MG11Process
public import Papers.arxiv_2608_01006.GammaAnalysis

import Papers.arxiv_2608_01006.MG11Thinning

/-!
# Age Dispersion and Higher-Order AoI in Status Update Systems (`arXiv:2608.01006v1`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Mohammad Moltafet, Roy D. Yates, Marian Codreanu, and Hamid R. Sadjadpour, *"Age Dispersion and
Higher-Order AoI in Status Update Systems"*, `arXiv:2608.01006v1`
(https://arxiv.org/abs/2608.01006).

## Scope and Structure

Every definition, remark, lemma, theorem, and analytical comparison in `arXiv:2608.01006v1` is
formalized inside `namespace Papers.arxiv_2608_01006` across eight modules:

1. `Papers.arxiv_2608_01006.AgeDispersion` (Sections I, II-A, II-B): sample-path update index
   $N(\tau)$, AoI $\Delta(\tau)$, first-order age dispersion $D(\tau)$, parallelogram areas
   $Q_i = X_i Y_{i+1}$, finite-horizon averages $\overline{D}_n$, stationary ensemble average
   $\overline{D}$, almost-sure ergodic convergence, and system-time decomposition
   $X_i = Y_i + T_{i-1} - T_i$.
2. `Papers.arxiv_2608_01006.HigherOrderAoi` (Section III): $k$-th order age dispersion
   $D^{(k)}(\tau)$, prior age dispersions $D_j(\tau)$, telescoping sum, prior parallelogram areas
   $Q_i^j = Y_{i+1} X_{i-j+1}$, $k$-th order AoI $\Delta^{(k)}(\tau)$, fundamental decomposition
   $\Delta^{(k)} = \Delta + \overline{D}^{(k-1)}$, and almost-sure ergodic convergence.
3. `Papers.arxiv_2608_01006.MG11Preemption` (Sections II-B, III): service-time Laplace
   transforms $L_S(s)$ and $L'_S(s)$, closed-form M/G/1/1 formulas `mg11MeanInterdeparture`,
   `mg11PreemptiveDispersion`, `mg11NonPreemptiveDispersion`, `mg11MeanAoi`, `mg11MeanKthAoi`,
   and weighted sum objective `mg11WeightedObjective`.
4. `Papers.arxiv_2608_01006.MG11Thinning` (Section II-B): Poisson $\theta$-thinning of marked
   arrival streams (`mg11PreemptStreamLaw`, `mg11ThinnedClock`,
   `hasLaw_mg11ThinnedClock_expMeasure`).
5. `Papers.arxiv_2608_01006.MG11Cycle` (Sections II-B, III): single renewal cycle space
   `MG11Cycle`, raw-stream pushforward coupling `map_mg11RawCycleLaw_eq_mg11CycleLaw`,
   single-attempt moments, busy-period completion partition, and almost-sure cycle bounds.
6. `Papers.arxiv_2608_01006.MG11CycleMoments` (Sections II-B, III): exact first and second
   renewal-cycle moments of $T$, $B$, and $Y = I + B$ on `mg11CycleLaw`, and derivation of
   `mg11MeanAoi` (`mg11Cycle_aoi_eq_mg11MeanAoi`).
7. `Papers.arxiv_2608_01006.MG11Process` (Sections II-B, III): stationary ergodic M/G/1/1
   process `mg11ProcessLaw` on `ℕ → MG11Cycle`, almost-sure monotonicity and causality, zero-bridge
   ensemble identities, almost-sure ergodic time-average convergence, and the non-preemptive
   ($\theta = 0$) stationary ergodic process `mg11NonPreemptiveProcessLaw`.
8. `Papers.arxiv_2608_01006.GammaAnalysis` (Section IV): Gamma service-time specialization
   (`gammaMeasure κ β`), hazard-rate trichotomy (`IsDFR`/`IsIFR`), preemptive vs. non-preemptive
   trichotomy, $\theta$- and $\lambda$-monotonicity, sharp monotonicity thresholds, and exact
   numerical benchmarks from Figures 4–6.

## Main declarations

- `Papers.arxiv_2608_01006.avgAgeDispersion_mg11_eq`: zero-bridge-hypothesis stationary average
  age dispersion $\overline{D} = \mathrm{mg11MeanInterdeparture}\,\nu\,\lambda\,\theta$ on
  `mg11ProcessLaw ν lam theta`.
- `Papers.arxiv_2608_01006.avgKthAgeDispersion_mg11_eq`: zero-bridge-hypothesis stationary
  $(k-1)$-th order age dispersion
  $\overline{D}^{(k-1)} = (k - 1)\,\mathrm{mg11MeanInterdeparture}\,\nu\,\lambda\,\theta$.
- `Papers.arxiv_2608_01006.avgKthAoi_mg11_eq`: zero-bridge-hypothesis stationary average $k$-th
  order AoI $\Delta^{(k)} = \mathrm{mg11MeanKthAoi}\,\nu\,\lambda\,\theta\,k$.
- `Papers.arxiv_2608_01006.ae_tendsto_timeAvgKthAoi_mg11`: almost-sure ergodic convergence of
  $\overline{\Delta}_n^{(k)}(\omega)$ to `mg11MeanKthAoi ν lam theta k`.
- `Papers.arxiv_2608_01006.avgAgeDispersion_mg11_nonPreemptive_eq`: zero-bridge-hypothesis
  non-preemptive ($\theta = 0$) stationary average age dispersion
  $\overline{D} = \overline{D}_{\mathrm{NP}} = \mathbb{E}[S] + 1/\lambda$.
- `Papers.arxiv_2608_01006.exists_stationary_mg11_gamma_witness`: genuine stochastic stationary
  ergodic M/G/1/1 witness on `mg11ProcessLaw (gammaMeasure 1 1) 2 1` with almost-sure strict
  monotonicity, exact ensemble values $3/2$ and $9/2$, and almost-sure ergodic convergence to $9/2$.

## Source correspondence

- `Age_Dispersion.tex` (`arXiv:2608.01006v1`):
  Section II (`Age_Dispersion.tex:135-306`, Eqs. (1)–(10), Remark 1);
  Section III (`Age_Dispersion.tex:322-484`, Eqs. (11)–(23), Definition 1, Lemma 1, Remark 2,
  Theorem 1); Section IV (`Age_Dispersion.tex:498-760`, Figs. 4–6).

## Formalization notes

Two qualitative monotonicity remarks in Section IV of `Age_Dispersion.tex` (`arXiv:2608.01006v1`)
are clarified with sharp boundary thresholds in `Papers.arxiv_2608_01006.GammaAnalysis`:

1. For $\mathrm{Gamma}(\kappa, \kappa\mu)$ service times with $\kappa > 1$ and $\mu > 0$
   (`Age_Dispersion.tex:743-745`, discussion of Figure 6), the preemptive age dispersion
   $\overline{D}_{\mathrm{P}}(\lambda)$ is not monotone increasing on all of $(0, \infty)$
   (`not_monotoneOn_mg11PreemptiveDispersion_gammaMeasure_of_one_lt`,
   `mg11PreemptiveDispersion_gamma_two_two_counterexample`): it is strictly decreasing on
   $(0, \kappa\mu/(\kappa - 1)]$
   (`strictAntiOn_mg11PreemptiveDispersion_gammaMeasure_Ioc_of_one_lt`),
   attains its unique global minimum at $\lambda^\star = \kappa\mu/(\kappa - 1)$
   (`isMinOn_mg11PreemptiveDispersion_gammaMeasure_of_one_lt`), and is strictly increasing on
   $[\kappa\mu/(\kappa - 1), \infty)$
   (`strictMonoOn_mg11PreemptiveDispersion_gammaMeasure_of_one_lt`).
2. For $\mathrm{Gamma}(2, 2)$ service times at $\lambda = 2$ (`Age_Dispersion.tex:663`, discussion
   of Figure 4(c)), the weighted objective $\Delta(\theta) + \alpha\overline{D}(\theta)$ is not
   monotone increasing on $(0, 1]$ whenever $0 \le \alpha < 1$
   (`not_monotoneOn_mg11WeightedObjective_gamma_two_two_of_lt_one`,
   `not_monotoneOn_mg11WeightedObjective_gamma_two_two_zero`), and is strictly increasing on
   $(0, \infty)$ whenever $\alpha \ge 1$
   (`strictMonoOn_mg11WeightedObjective_gamma_two_two_of_one_le`).
-/

public section

namespace Papers.arxiv_2608_01006

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-! ### Zero-Bridge Headline Theorems for the Stationary Ergodic M/G/1/1 System -/

/-- **Headline M/G/1/1 average age dispersion (Eq. (9))**: on the canonical stationary ergodic
M/G/1/1 process `(ℕ → MG11Cycle, mg11ProcessLaw ν lam theta)`, for any service-time probability
measure $\nu$ supported on $[0, \infty)$, $\lambda, \theta > 0$, and $i \ge 1$,
$$\overline{D} = \frac{L_S(\lambda\theta)(\theta - 1) + 1}{\lambda\theta L_S(\lambda\theta)}.$$ -/
theorem avgAgeDispersion_mg11_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta)
    {i : ℕ} (hi : 1 ≤ i) :
    avgAgeDispersion (mg11ProcessLaw ν lam theta)
      (fun m ω ↦ mg11ProcessInterarrival ω m) (fun m ω ↦ mg11ProcessInterdeparture ω m) i =
      mg11MeanInterdeparture ν lam theta :=
  mg11Process_avgAgeDispersion_eq ν hν hlam htheta hi

/-- **Headline M/G/1/1 higher-order age dispersion (Eq. (23))**: on the canonical stationary
ergodic M/G/1/1 process `mg11ProcessLaw ν lam theta`, for $i \ge 1$, $k \ge 1$, and $k - 1 \le i$,
$$\overline{D}^{(k-1)} = (k - 1)\,\frac{L_S(\lambda\theta)(\theta - 1) + 1}
{\lambda\theta L_S(\lambda\theta)}.$$ -/
theorem avgKthAgeDispersion_mg11_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta)
    {i : ℕ} (hi : 1 ≤ i) (k : ℕ) (hk : 1 ≤ k) (hik : k - 1 ≤ i) :
    avgKthAgeDispersion (mg11ProcessLaw ν lam theta)
      (fun m ω ↦ mg11ProcessInterarrival ω m) (fun m ω ↦ mg11ProcessInterdeparture ω m) (k - 1) i =
      ((k : ℝ) - 1) * mg11MeanInterdeparture ν lam theta :=
  mg11Process_avgKthAgeDispersion_eq ν hν hlam htheta hi k hk hik

/-- **Headline M/G/1/1 average $k$-th order AoI (Theorem 1, Eqs. (21)–(22))**: on the canonical
stationary ergodic M/G/1/1 process `mg11ProcessLaw ν lam theta`, for $i \ge 1$, $k \ge 1$, and
$k - 1 \le i$,
$$\Delta^{(k)} = \Delta + (k - 1)\frac{L_S(\lambda\theta)(\theta - 1) + 1}
{\lambda\theta L_S(\lambda\theta)}.$$ -/
theorem avgKthAoi_mg11_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta)
    {i : ℕ} (hi : 1 ≤ i) (k : ℕ) (hk : 1 ≤ k) (hik : k - 1 ≤ i) :
    avgKthAoi (mg11ProcessLaw ν lam theta)
      (fun m ω ↦ mg11ProcessSystemTime ω m) (fun m ω ↦ mg11ProcessInterarrival ω m)
      (fun m ω ↦ mg11ProcessInterdeparture ω m) k i = mg11MeanKthAoi ν lam theta k :=
  mg11Process_avgKthAoi_eq ν hν hlam htheta hi k hk hik

/-- **Almost-sure ergodic convergence of time-average $k$-th order AoI in M/G/1/1**: for $k \ge 1$
and almost every sample path $\omega$ under `mg11ProcessLaw ν lam theta`,
$$\lim_{n \to \infty} \overline{\Delta}_n^{(k)}(\omega) =
  \mathrm{mg11MeanKthAoi}\,\nu\,\lambda\,\theta\,k.$$ -/
theorem ae_tendsto_timeAvgKthAoi_mg11 (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂mg11ProcessLaw ν lam theta,
      Tendsto (fun n ↦ timeAvgKthAoi (mg11ProcessGenTime ω) (mg11ProcessDelivTime ω) k n)
        atTop (𝓝 (mg11MeanKthAoi ν lam theta k)) :=
  mg11Process_ae_tendsto_timeAvgKthAoi ν hν hlam htheta hk

/-- **Headline non-preemptive ($\theta = 0$) M/G/1/1 average age dispersion (Remark 1)**: on the
canonical stationary ergodic non-preemptive process `mg11NonPreemptiveProcessLaw ν lam`, for any
integrable nonnegative service-time probability law $\nu$, $\lambda > 0$, and $i \ge 1$,
$$\overline{D} = \overline{D}_{\mathrm{NP}} = \mathbb{E}[S] + \frac{1}{\lambda}.$$ -/
theorem avgAgeDispersion_mg11_nonPreemptive_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hν_int : Integrable id ν) {lam : ℝ} (hlam : 0 < lam)
    {i : ℕ} (hi : 1 ≤ i) :
    avgAgeDispersion (mg11NonPreemptiveProcessLaw ν lam)
      (fun m ω ↦ interarrivalTime (mg11NonPreemptiveProcessGenTime ω) m)
      (fun m ω ↦ interdepartureTime (mg11NonPreemptiveProcessDelivTime ω) m) i =
      mg11NonPreemptiveDispersion ν lam :=
  mg11NonPreemptiveProcess_avgAgeDispersion_eq ν hν hν_int hlam hi

/-- **Joint intended-domain stochastic witness**: for the Gamma service distribution
$\nu = \mathrm{Gamma}(1, 1)$ ($\mu = 1$), arrival rate $\lambda = 2$, full preemption
$\theta = 1$, and order $k = 3$, the canonical stationary ergodic M/G/1/1 process
`mg11ProcessLaw (gammaMeasure 1 1) 2 1` is a probability measure ergodic under the left shift,
has almost surely strictly increasing delivery and generation timestamps, achieves exact ensemble
values $\overline{D} = 3/2$ and $\Delta^{(3)} = 9/2$, and satisfies almost-sure ergodic
time-average convergence $\overline{\Delta}_n^{(3)}(\omega) \to 9/2$. -/
theorem exists_stationary_mg11_gamma_witness :
    IsProbabilityMeasure (mg11ProcessLaw (gammaMeasure 1 1) 2 1) ∧
      Ergodic (TauCeti.Probability.shift MG11Cycle) (mg11ProcessLaw (gammaMeasure 1 1) 2 1) ∧
      (∀ᵐ ω ∂mg11ProcessLaw (gammaMeasure 1 1) 2 1,
        StrictMono (mg11ProcessDelivTime ω) ∧ StrictMono (mg11ProcessGenTime ω)) ∧
      avgAgeDispersion (mg11ProcessLaw (gammaMeasure 1 1) 2 1)
        (fun m ω ↦ mg11ProcessInterarrival ω m)
        (fun m ω ↦ mg11ProcessInterdeparture ω m) 3 = 3 / 2 ∧
      avgKthAoi (mg11ProcessLaw (gammaMeasure 1 1) 2 1)
        (fun m ω ↦ mg11ProcessSystemTime ω m)
        (fun m ω ↦ mg11ProcessInterarrival ω m)
        (fun m ω ↦ mg11ProcessInterdeparture ω m) 3 3 = 9 / 2 ∧
      (∀ᵐ ω ∂mg11ProcessLaw (gammaMeasure 1 1) 2 1,
        Tendsto (fun n ↦ timeAvgKthAoi (mg11ProcessGenTime ω) (mg11ProcessDelivTime ω) 3 n)
          atTop (𝓝 (9 / 2))) := by
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have hν : ∀ᵐ x ∂gammaMeasure 1 1, 0 ≤ x :=
    (TauCeti.Probability.ae_pos_gammaMeasure 1 1).mono fun _ hx ↦ hx.le
  have hbench := mg11WeightedObjective_benchmark_gamma_one_one 2
  have hk3 : mg11MeanKthAoi (gammaMeasure 1 1) 2 1 3 = 9 / 2 := by
    rw [← mg11WeightedObjective_natCast_sub_one,
      show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num, hbench.2.2.1]; norm_num
  refine ⟨isProbabilityMeasure_mg11ProcessLaw (gammaMeasure 1 1) two_pos one_pos,
    ergodic_shift_mg11ProcessLaw (gammaMeasure 1 1) two_pos one_pos,
    (ae_strictMono_mg11ProcessDelivTime (gammaMeasure 1 1) hν two_pos one_pos).and
      (ae_strictMono_mg11ProcessGenTime (gammaMeasure 1 1) hν two_pos one_pos),
    ?_, ?_, ?_⟩
  · rw [avgAgeDispersion_mg11_eq (gammaMeasure 1 1) hν two_pos one_pos (by decide), hbench.1]
  · rw [avgKthAoi_mg11_eq (gammaMeasure 1 1) hν two_pos one_pos (by decide) 3 (by decide)
      (by decide), hk3]
  · simpa only [hk3] using
      ae_tendsto_timeAvgKthAoi_mg11 (gammaMeasure 1 1) hν two_pos one_pos (k := 3) (by decide)

end Papers.arxiv_2608_01006
