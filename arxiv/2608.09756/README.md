# Two-Sided Estimates of Lyapunov Exponents for Milstein Schemes of Non-Autonomous SDEs (`arXiv:2608.09756v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, lemmas, theorems,
remarks, and analytical benchmarks of:

> Vu Thi Hue, Bao Quoc Tang, and Do Duc Thuan, *"Two-sided estimates of Lyapunov exponents for
> Milstein schemes of non-autonomous stochastic differential equations"*, `arXiv:2608.09756v1`
> (`arXiv math.NA (2026)`), https://arxiv.org/abs/2608.09756.

## Verification Scope

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2608_09756` and are
  re-exported by `Papers/arxiv_2608_09756.lean`.
- **Canonical Shared Carriers**: Stochastic processes and numerical schemes are stated on canonical
  `Mathlib`, `TauCeti`, and `PaperLib` probability carriers:
  `ProbabilityTheory.IsPreBrownianReal`, `ProbabilityTheory.IsBrownianReal`,
  `TauCeti.Probability.IsFilteredPreBrownianReal`, `ProbabilityTheory.milsteinGrid`,
  `TauCeti.Probability.geometricBrownianMotion`, and canonical countable-product Wiener space
  (`ProbabilityTheory.stdWienerInfinitePi`, `ProbabilityTheory.gluedWienerProcess`).
- **Numerical Figures in Section 5**: The figure environments in Section 5 of `HTT_ArXiv.tex`
  (`NonAut_Blo_multi.eps`, `NonAut_F1_multi.eps`, `Discontinuous_a.eps`, and `Nonlinear.eps`)
  are empirical sample-path simulation plots; every analytical drift/diffusion model, parameter
  verification, time-averaged drift limit, stability-region membership, and stabilization-by-noise
  dichotomy in Section 5 is formalized and proved in `LinearBenchmarks.lean` and
  `NonlinearBenchmarks.lean`.
- **Source Statement Discrepancies**: Three mathematical statement/proof discrepancies in
  `arXiv:2608.09756v1` (omitted weight monotonicity in Lemma 2.2, the infinite-exponent clauses of
  Theorems 1.1 and 1.2, and unconditional independence / product-moment steps on the state-dependent
  increments $\mathcal{N}_k$ in Section 4) are documented with compiling genuine-carrier
  counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_09756/Preliminaries.lean` | Extended-real `limsup`/`liminf` calculus, time grids, drift conditions (`HasFiniteDriftLyapunov`, `SatisfiesDriftBound`, `SatisfiesDriftLowerBound`), continuous linear non-autonomous SDE solution & stability region `\mathbb{V}_{\mathsf{nonaut}}`, Brownian increment moments (Lemma 2.1), Kolmogorov's SLLN (Lemma 2.2 + counterexample), and filtered grid martingale SLLN | `erealLimsup`, `erealLiminf`, `nonautStableRegion`, `linearNonautSolution`, `ae_erealLimsup_log_linearNonautSolution`, `ae_erealLimsup_log_linearNonautSolution_lt_zero`, `integral_brownianIncrement_pow_even`, `ae_erealLimsup_le_and_erealLiminf_ge_of_iIndepFun`, `exists_counterexample_kolmogorov_without_monotone`, `ae_erealLimsup_le_and_erealLiminf_ge_gridTime_of_condExp_bdd` |
| `Papers/arxiv_2608_09756/TaylorBounds.lean` | Two-sided modified Taylor polynomial bounds and cubic/quartic remainders $\xi_\rho$ and $\Psi_\eta$ for $(\eta + x)^r$ and $\log(\rho + x)$ (Lemma 2.3, Remark 2.1, sharpness counterexamples) | `powerTaylor_bounds`, `logTaylor_bounds`, `xiRemainder`, `psiRemainder`, `exists_logShifted_lt_logTaylorLow_of_neg`, `not_powerTaylorLow_le_powerShifted_without_cutoff` |
| `Papers/arxiv_2608_09756/LinearScheme.lean` | Linear non-autonomous Milstein scheme recursion and piecewise-linear interpolant, agreement with `ProbabilityTheory.milsteinGrid` for autonomous drift, exact polynomial moments of $Y_k$ and $N_k$ (Lemma 3.1), cutoff bound $N_k > -\frac{m-1}{m}(1+\Delta A_k)^2$ (Lemma 3.2), and remainder expectation bounds (Lemmas 3.3–3.4) | `linearMilsteinGrid`, `linearMilsteinInterp`, `linearMilsteinGrid_const_eq_milsteinGrid`, `integral_linearY_pow`, `integral_linearN`, `integral_linearN_sq`, `integral_linearN_cube`, `linearN_gt_neg_cutoff`, `abs_integral_xiRemainder_linearN_le`, `abs_integral_psiRemainder_linearN_le` |
| `Papers/arxiv_2608_09756/LinearLyapunov.lean` | Finite-drift two-sided almost-sure Lyapunov exponent bounds (Theorem 1.1 & Remark 1.1), autonomous continuum-limit recovery as $h \to 0^+$, and $p$-moment Lyapunov exponent bounds (Theorem 1.2) | `thm1_linear`, `thm1_linear_of_tendsto_inv_sq`, `linear_autonomous_continuum_limit`, `thm2_linear` |
| `Papers/arxiv_2608_09756/LinearBenchmarks.lean` | Infinite-exponent spike counterexample and sharp amended Theorems 1.1 & 1.2 under divergent discrete logarithmic drift, plus Section 5 rational and discontinuous unbounded drift benchmarks | `spikeUnboundedDrift`, `finite_lyapunov_spikeUnboundedDrift`, `thm1_linear_infinite_of_discrete_drift`, `thm2_linear_infinite_of_discrete_drift`, `ratDrift_milstein_stabilization_and_instability`, `discontinuousUnboundedDrift`, `tendsto_time_avg_discontinuousUnboundedDrift`, `ae_stabilization_discontinuousUnboundedDrift` |
| `Papers/arxiv_2608_09756/NonlinearScheme.lean` | Standing assumption `(F)`, nonlinear non-autonomous Milstein recursion, adaptedness, almost-sure nonvanishing, deterministic cutoff bound (Lemma 4.1), and conditional Gaussian disintegration along $\mathcal{G}_k = \mathcal{F}_{kh}$ | `SatisfiesAssumptionF`, `nonlinearMilsteinGrid`, `ae_nonlinearMilsteinGrid_ne_zero`, `lem4_1_nonlinearN_gt`, `condExp_comp_gammaPair_ae_eq_integral_gaussianReal`, `integral_nonlinearStepNoise_moments` |
| `Papers/arxiv_2608_09756/NonlinearMoments.lean` | Conditional and unconditional moment bounds for $\mathcal{N}_k^l$ ($l = 1, 2, 3, 4$; Lemma 4.2) and remainder bounds for $\xi_{(1+\Delta A_k)^2}(\mathcal{N}_k)$ (Lemma 4.3) and $\Psi_{1+\Delta A_k}(\mathcal{N}_k)$ (Lemma 4.4) | `condExp_and_lem4_2_nonlinearN_moments`, `lem4_2_nonlinearN_moment_bounds`, `condExp_and_lem4_3_xiRemainder_bounds`, `lem4_3_abs_integral_xiRemainder_le`, `condExp_and_lem4_4_psiRemainder_bounds`, `lem4_4_abs_integral_psiRemainder_le` |
| `Papers/arxiv_2608_09756/NonlinearLyapunov.lean` | Two-sided almost-sure Lyapunov exponent bounds for nonlinear non-autonomous Milstein schemes (Theorem 1.3) | `thm3_nonlinear_as_lyapunov_bounds` |
| `Papers/arxiv_2608_09756/NonlinearPMoment.lean` | Conditional tower $p$-moment factorization and two-sided $p$-moment Lyapunov exponent bounds for nonlinear non-autonomous Milstein schemes (Theorem 1.4) | `integrable_abs_nonlinearMilsteinGrid_rpow`, `condExp_abs_nonlinearMilsteinGrid_rpow_succ`, `integral_abs_nonlinearMilsteinGrid_rpow_tower_bounds`, `thm4_nonlinear_pmoment_lyapunov_bounds` |
| `Papers/arxiv_2608_09756/NonlinearBenchmarks.lean` | Filtered Wiener-space counterexample to unconditional step independence and product $p$-moment factorization, Section 5 nonlinear simulation benchmark and joint intended-domain non-vacuity witness, and nonlinear stabilization-by-noise benchmark | `counterexampleDiffusion`, `exists_nonlinearN_not_indep_and_integral_prod_ne`, `nonlinearSimDrift`, `nonlinearSimDiffusion`, `joint_intended_domain_nonvacuity_nonlinear`, `nonlinearStabilization_benchmark` |

## Formalization Notes

The notes below record mathematical statement and proof discrepancies encountered while formalizing
Vu Thi Hue, Bao Quoc Tang, and Do Duc Thuan, *"Two-sided estimates of Lyapunov exponents for
Milstein schemes of non-autonomous stochastic differential equations"*, `arXiv:2608.09756v1`
(`HTT_ArXiv.tex`). Each item pairs a compiling counterexample on
canonical probability carriers under the paper's standing assumptions with the repaired Lean
statement used in the formalization.

---

### 1. Omitted Monotonicity of $(b_n)$ in Lemma 2.2 (`\label{Lem:Kolmo}`, `HTT_ArXiv.tex`, lines 420–456)

- **Compiled statement**: Lemma 2.2 assumes that $(Y_i)_{i \ge 1}$ are independent random variables
  with finite variances $\mathbb{V}(Y_i)$, $(b_n)$ is a positive sequence with $\lim_{n \to \infty}
  b_n = \infty$, and $\sum_{i=1}^\infty b_i^{-2} \mathbb{V}(Y_i) < \infty$, and concludes via
  Kolmogorov's First Strong Law of Large Numbers that $\lim_{n \to \infty} b_n^{-1} \sum_{i=1}^n
  (Y_i - \mathbb{E}[Y_i]) = 0$ almost surely (and hence the `limsup`/`liminf` inequalities
  `\eqref{limsup}`–`\eqref{liminf}`).
- **Note**: Kolmogorov's First Strong Law of Large Numbers (proved via Kronecker's lemma)
  requires $(b_n)_{n \ge 1}$ to be nondecreasing (`MonotoneOn b (Set.Ici 1)`), not merely positive
  and divergent to $+\infty$. On the countable Rademacher product probability space
  $(\mathbb{R}^{\mathbb{N}}, \bigotimes_{i \in \mathbb{N}} \mu_{\mathrm{Rad}})$, setting for $i, n
  \ge 1$
  $$Y_i(\omega) = \begin{cases} 4^{i/2}\,\omega_i & \text{if } i \text{ is even}, \\ 0 & \text{if }
  i \text{ is odd}, \end{cases} \qquad b_n = \begin{cases} \frac{n}{2}\,4^{n/2} & \text{if } n
  \text{ is even}, \\ \lfloor n / 2 \rfloor + 1 & \text{if } n \text{ is odd}, \end{cases}$$
  yields independent centered $L^2$ variables with $b_n \ge \lfloor n / 2 \rfloor + 1 \to +\infty$
  and $\sum_{i=1}^\infty b_i^{-2}\mathrm{Var}(Y_i) = \sum_{r=1}^\infty r^{-2} < \infty$, yet along
  odd indices $n = 2r + 1$ the dominant term $4^r \omega_{2r}$ outweighs $\sum_{j=1}^{r-1} 4^j =
  (4^r - 4)/3$ so $\limsup_{n \to \infty} b_n^{-1} \sum_{i=1}^n Y_i = +\infty$ and
  $\liminf_{n \to \infty} b_n^{-1} \sum_{i=1}^n Y_i = -\infty$ almost surely.
- **Counterexample and formalization**:
  - Counterexample on the countable Rademacher product probability space:
    `Papers.arxiv_2608_09756.exists_counterexample_kolmogorov_without_monotone`
    (`Papers/arxiv_2608_09756/Preliminaries.lean`).
  - Amended statement adding `MonotoneOn b (Set.Ici 1)`:
    `Papers.arxiv_2608_09756.ae_erealLimsup_le_and_erealLiminf_ge_of_iIndepFun`
    (`Papers/arxiv_2608_09756/Preliminaries.lean`). In all applications in the paper,
    $b_n = t_n = n h$ ($h > 0$), which is strictly increasing.

---

### 2. Infinite-Exponent Clauses in Theorems 1.1 and 1.2 (`\label{Thm1}`, `HTT_ArXiv.tex`, lines 224–227; `\label{Thm2}`, `HTT_ArXiv.tex`, lines 280–283)

- **Compiled statements**: Both Theorem 1.1 and Theorem 1.2 assume the two-sided uniform
  drift-increment condition `\eqref{lowerbound_a}` (`\inf_{k \ge 0} \Delta A_k > -1/2` and
  `\sup_{k \ge 0} \Delta A_k < +\infty` for $0 < h < h_0$) and conclude that if the continuous-time
  drift finiteness condition `\eqref{finiteness_a}`
  ($-\infty < \limsup_{t \to \infty} \frac{1}{t}\int_0^t a(s)\,ds < +\infty$) fails, then
  $\liminf_{n \to \infty} \frac{1}{t_n}\log |X_h(t_n)| = +\infty$ almost surely (Theorem 1.1) and
  $\liminf_{n \to \infty} \frac{1}{t_n}\log \mathbb{E}|X_h(t_n)|^p = +\infty$ (Theorem 1.2).
- **Note**:
  1. Under the full two-sided condition `\eqref{lowerbound_a}` (`SatisfiesDriftBound`), the
     time-averaged integral $\frac{1}{t}\int_0^t a(s)\,ds$ is eventually bounded above and below, so
     `\eqref{finiteness_a}` (`HasFiniteDriftLyapunov`) holds automatically
     (`SatisfiesDriftBound.hasFiniteDriftLyapunov` in `Preliminaries.lean`), making the hypothesis
     that `\eqref{finiteness_a}` fails vacuous unless the upper bound in `\eqref{lowerbound_a}` is
     dropped to the one-sided lower bound `SatisfiesDriftLowerBound`.
  2. Even under the one-sided lower bound `SatisfiesDriftLowerBound` together with failure of
     `\eqref{finiteness_a}`, defining cubic tower epochs $T_0 = 2$, $T_{m+1} = (T_m + 1)^3$ and
     setting $a(t) = \lfloor t \rfloor^2$ on the unit intervals $[T_m, T_m + 1)$ ($m \in
     \mathbb{N}$) and $a(t) = 0$ elsewhere (`spikeUnboundedDrift`) gives $a(t) \ge 0$ everywhere
     and $\frac{1}{T_m + 1}\int_0^{T_m + 1} a(s)\,ds \ge \frac{T_m^2}{T_m + 1} \to +\infty$ as
     $m \to \infty$ (so `\eqref{finiteness_a}` fails), while at pre-spike grid horizons
     $n_m = \lfloor (T_{m+1} - 1) / h \rfloor$ ($t_{n_m} = n_m h$, $h \in (0, 1]$) the cumulative
     drift satisfies $\frac{1}{t_{n_m}} \sum_{k=0}^{n_m - 1} \Delta A_k \le 2$, keeping both
     $\liminf_{n \to \infty} \frac{1}{t_n}\log |X_h(t_n)| < +\infty$ almost surely and
     $\liminf_{n \to \infty} \frac{1}{t_n}\log \mathbb{E}|X_h(t_n)|^p < +\infty$ for every
     $h \in (0, 1]$ and $p \in (0, 1)$.
- **Counterexample and formalization**:
  - Counterexample on canonical filtered Wiener space:
    `Papers.arxiv_2608_09756.spikeUnboundedDrift`,
    `Papers.arxiv_2608_09756.satisfiesDriftLowerBound_spikeUnboundedDrift`,
    `Papers.arxiv_2608_09756.not_hasFiniteDriftLyapunov_spikeUnboundedDrift`, and
    `Papers.arxiv_2608_09756.finite_lyapunov_spikeUnboundedDrift`
    (`Papers/arxiv_2608_09756/LinearBenchmarks.lean`).
  - Sharp amended theorems under divergent Cesàro discrete logarithmic drift
    $\liminf_{n \to \infty} \frac{1}{n}\sum_{k=0}^{n-1} \frac{\log(1 + \Delta A_k)}{h} = +\infty$
    (together with the coercive sufficient condition $\lim_{t \to \infty} a(t) = +\infty$):
    `Papers.arxiv_2608_09756.thm1_linear_infinite_of_discrete_drift`,
    `Papers.arxiv_2608_09756.thm2_linear_infinite_of_discrete_drift`, and
    `Papers.arxiv_2608_09756.erealLiminf_discrete_log_eq_top_of_tendsto_atTop`
    (`Papers/arxiv_2608_09756/LinearBenchmarks.lean`).

---

### 3. Conditional Dependence of Nonlinear Step Perturbations $\mathcal{N}_k$ in Section 4 (`\label{Lem.Non.Nk}`, lines 1291–1408; `\label{Lem.Non.xiNk}`, lines 1456–1467; Proof of `\ref{Thm3}`, lines 1478, 1534, 1547; `\label{Lem.Non.PsiNk}`, lines 1596–1617; Proof of `\ref{Thm4}`, lines 1623–1627)

- **Compiled arguments**: In Section 4, the nonlinear Milstein scheme `\eqref{Nonl}` uses the
  state-dependent coefficients $\gamma_{1k} = f(t_k, X_h(t_k))/X_h(t_k)$ and
  $\gamma_{2k} = f(t_k, X_h(t_k))\partial_x f(t_k, X_h(t_k))/X_h(t_k)$. In Lemmas 4.2–4.4, expectations of
  $\mathcal{Y}_k^j$, $\mathcal{N}_k^l$, $\xi_\rho(\mathcal{N}_k)$, and $\Psi_\rho(\mathcal{N}_k)$
  are written as unconditional Gaussian integrals treating $(\gamma_{1k}, \gamma_{2k})$ as constants
  independent of $\Delta W_k$; in the proof of Theorem 1.3 (`\ref{Thm3}`, lines 1478, 1534, 1547),
  Lemma 2.2 (`\label{Lem:Kolmo}`, requiring mutually independent summands) is applied directly to
  weighted functions of $\mathcal{N}_k$; and in the proof of Theorem 1.4 (`\ref{Thm4}`, lines
  1624–1627), the $p$-moment is factored unconditionally as
  $$\mathbb{E}|X_h(t_n)|^p = |x_0|^p \prod_{k=0}^{n-1} \mathbb{E}\big[\big((1 + \Delta A_k)^2 +
  \mathcal{N}_k\big)^{p/2}\big].$$
- **Note**: For genuinely nonlinear $f(t, x)$ satisfying Assumption `(F)` — such as
  $f(t, x) = \frac{(1 + 2x^2)x}{1 + x^2}$ with $a \equiv 0$ and $x_0 = 1$ — the random variable
  $X_h(t_1)$ is a nontrivial function of $\Delta W_0$, so $(\gamma_{1,1}, \gamma_{2,1})$ and hence
  $\mathcal{N}_1$ depend stochastically on $\mathcal{N}_0$. In particular, for sufficiently small
  $h > 0$ and every $p \in (0, 1)$, $\mathrm{Cov}(\mathcal{N}_0, \mathcal{N}_1) > 0$ (so
  $\mathcal{N}_0$ and $\mathcal{N}_1$ are not independent) and the unconditional two-step product
  identity $\mathbb{E}|X_h(t_2)|^p = |x_0|^p \prod_{k=0}^1 \mathbb{E}[((1 + \Delta A_k)^2 +
  \mathcal{N}_k)^{p/2}]$ fails with strict inequality.
- **Counterexample and formalization**:
  - Counterexample on canonical filtered Wiener space (`ProbabilityTheory.stdWienerInfinitePi`,
    `ProbabilityTheory.gluedWienerProcess`) satisfying all standing assumptions
    (`HasFiniteDriftLyapunov`, `SatisfiesDriftBound`, `SatisfiesAssumptionF`, $x_0 = 1 \neq 0$):
    `Papers.arxiv_2608_09756.counterexampleDiffusion`,
    `Papers.arxiv_2608_09756.satisfiesAssumptionF_counterexampleDiffusion`, and
    `Papers.arxiv_2608_09756.exists_nonlinearN_not_indep_and_integral_prod_ne`
    (`Papers/arxiv_2608_09756/NonlinearBenchmarks.lean`).
  - Repaired proof conditioning at each step on the grid filtration $\mathcal{G}_k = \mathcal{F}_{kh}$:
    conditional Gaussian disintegration (`condExp_comp_gammaPair_ae_eq_integral_gaussianReal` in
    `NonlinearScheme.lean`) yields almost-sure conditional bounds on $\mathbb{E}[\mathcal{N}_k^l \mid
    \mathcal{G}_k]$, $\mathbb{E}[\xi_\rho(\mathcal{N}_k) \mid \mathcal{G}_k]$, and
    $\mathbb{E}[\Psi_\rho(\mathcal{N}_k) \mid \mathcal{G}_k]$ (`NonlinearMoments.lean`); the
    filtered martingale strong law (`ae_erealLimsup_le_and_erealLiminf_ge_gridTime_of_condExp_bdd`
    in `Preliminaries.lean`) replaces unconditional Lemma 2.2 in the proof of Theorem 1.3
    (`thm3_nonlinear_as_lyapunov_bounds` in `NonlinearLyapunov.lean`); and iterated tower
    conditioning (`condExp_abs_nonlinearMilsteinGrid_rpow_succ` and
    `integral_abs_nonlinearMilsteinGrid_rpow_tower_bounds` in `NonlinearPMoment.lean`) replaces the
    unconditional product identity in the proof of Theorem 1.4
    (`thm4_nonlinear_pmoment_lyapunov_bounds` in `NonlinearPMoment.lean`), establishing both main
    nonlinear theorems without altering their hypotheses or conclusions.

## Source & Attribution

- **Title**: *Two-sided estimates of Lyapunov exponents for Milstein schemes of non-autonomous stochastic differential equations*
- **Author(s)**: Vu Thi Hue, Bao Quoc Tang, Do Duc Thuan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.09756 (`arXiv:2608.09756v1`); arXiv math.NA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
