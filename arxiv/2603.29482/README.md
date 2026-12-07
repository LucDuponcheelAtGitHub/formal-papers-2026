# Thomas--Fermi equation revisited: A variation on a theme by Majorana

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Berthold-Georg Englert, *Thomas--Fermi equation revisited: A variation on a theme by Majorana*, `arXiv:2603.29482v2` (`TFM-arXiv-v2.tex`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Scope & Overview

This formalization covers all analytical results, three-dimensional Thomas--Fermi derivations, differential identities, scaling symmetries, Majorana first-order reductions, parametric reconstructions, asymptotic limits, formal power series recurrences and ODEs, quadrature conversions, and atomic energy formulas in `arXiv:2603.29482v2`:

- **Section 2**: Effective potential, semi-classical phase-space momentum integral, three-dimensional Poisson equation $-\Delta V(\vec{r}) = 4\pi e^2 n(\vec{r})$, inverse screening scale $\kappa \frac{\hbar^2}{me^2} = 8(6\pi)^{-2/3} Z^{1/3}$ with rational approximation $8(6\pi)^{-2/3} \approx 61/54$, isotropic equivalence to the radial Thomas--Fermi ODE, and positive-ion cutoff relation $x_{\mathrm{ch}} = q\kappa r_{\mathrm{ch}}$ (`\label{eq:so2}`, footnote 9).
- **Section 3 & Section 10**: Asymptotic exponents $\gamma = (\sqrt{73}-7)/2$ and $\sigma = (\sqrt{73}+7)/2$, the second-order Thomas--Fermi ODE, the three exact differential identities, neutral-atom and weakly-ionized boundary conditions, Emden--Fowler and Thomas--Fermi scaling symmetries, Sommerfeld's singular solution $144 x^{-3}$, and Majorana's scale-invariant variables $P, Q, R$ (`\label{eq:M1a}`--`\label{eq:M2}`, including $P(x) = 0$ and $R(x)^{-1} = 0$ for $f(x) \le 0$).
- **Section 4**: Case (i) first-order reduction $\mathrm{d}R/\mathrm{d}P$, Majorana's first-order ODE for $u(t)$, endpoint slope $u'(1) = -2(1-\gamma) = -(9-\sqrt{73})$, parametric reconstruction of $x(t), F(x(t)), F'(x(t))$ solving the second-order Thomas--Fermi ODE (`\label{eq:M5c}`--`\label{eq:M5d2}`), and the asymptotic coefficient $\beta = 6(12)^{2\gamma/3} e^{-2\gamma \overline{U}}$.
- **Section 5**: Case (ii) first-order reduction $\mathrm{d}Q/\mathrm{d}P$, the Majorana-type ODE for $v(s)$, endpoint slope $v'(1) = -\frac{2}{3}(\sigma-3) = -\frac{1}{3}(\sqrt{73}+1)$, parametric reconstruction of $x(s), \Phi(x(s)), \Phi'(x(s))$ solving the second-order Thomas--Fermi ODE (`\label{eq:M8c}`--`\label{eq:M8d2}`), and the asymptotic coefficient $\alpha = 2 e^{-(2\sigma/3)\overline{V}}$.
- **Section 6 & `\label{eq:OA4}`**: Case (i) Esposito power series recurrences for $a_n$, $\tilde{a}_n$, and $\overline{a}_n(\mu)$ (`\label{eq:SA1}`--`\label{eq:SA3b}`), membership of all coefficients in $\mathbb{Q}(\sqrt{73})$ (`Real.IsRatSqrt 73`), formal power series ODEs in `PowerSeries ℝ`, the analytic `\label{eq:OA4}` exponential identity on $(0, 1)$, and radial endpoint sum identities.
- **Section 7**: Case (ii) power series recurrences for $b_n$ and $\tilde{b}_n$ (`\label{eq:SB1}`--`\label{eq:SB3b}`), membership of all coefficients in $\mathbb{Q}(\sqrt{73})$ (`Real.IsRatSqrt 73`), formal power series ODEs in `PowerSeries ℝ`, and radial endpoint sum identities.
- **Section 8**: Locus, IVT existence, and value identities for the maximum of $x F(x)$, parametric conversion of $\int_0^\infty x^k F(x)^l\,\mathrm{d}x$, benchmark integral identities, and the Case (ii) improper $(0, 1)$ quadrature identity.
- **Section 9**: Nonrelativistic binding energy coefficients $c_7, c_5$, oscillatory shell term (`\label{eq:E3}`, `\label{eq:E4}` with the repaired prefactor $8/3$), relativistic expansion coefficients $c_0^{\mathrm{rel}}, c_1^{\mathrm{rel}}, c_2^{\mathrm{rel}}$, first ionization energy $I$, and solution-wired reductions.

Decimal approximations in Tables 1--4, numerical quadrature outputs in Sections 6--9, and solution/coefficient plots in Figures 1--4 are floating-point/graphical evaluations of the exact series and integral identities proved here. Four minor typographical discrepancies in the printed formulas of `TFM-arXiv-v2.tex` (`\label{eq:SA1''}`, and `\label{eq:E4}`) are documented with formal counterexamples and repairs in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2603_29482.lean`: Root umbrella module importing all submodules below.
- `Papers/arxiv_2603_29482/Basic.lean`: Constants, second-order Thomas--Fermi ODE, differential identities, boundary conditions, scaling symmetries, singular solution witness, $\mathbb{Q}(\sqrt{73})$ helpers over `PaperLib.NumberTheory.Real.QuadraticSubfield`, and scale-invariant variables $P, Q, R$ (`\label{eq:M1a}`--`\label{eq:M2}`).
- `Papers/arxiv_2603_29482/ThomasFermiDerivation.lean`: Three-dimensional effective potential, semi-classical momentum integral, Poisson equation, isotropic reduction, positive-ion cutoff relation (`\label{eq:so2}`, footnote 9), and concrete non-vacuity witnesses (`tfEffectivePotential_laplacian_bump_witness`, `tfMomentumDensity_witness`, `tfSingular_solves_tf_poisson`, `tfPositiveIon_cutoff_relation_witness`).
- `Papers/arxiv_2603_29482/MajoranaCase1.lean`: Case (i) Majorana ODE reduction, boundary slope at $t = 1$, parametric reconstruction, and asymptotic parameter $\beta$ (`\label{eq:M3}`--`\label{eq:M5f}`).
- `Papers/arxiv_2603_29482/MajoranaCase2.lean`: Case (ii) Majorana-type ODE reduction, boundary slope at $s = 1$, parametric reconstruction, and asymptotic parameter $\alpha$ (`\label{eq:M6}`--`\label{eq:M8f}`).
- `Papers/arxiv_2603_29482/SeriesCase1.lean`: Case (i) Esposito series recurrences, $\mathbb{Q}(\sqrt{73})$ rationality, formal power series ODEs, analytic `\label{eq:OA4}` identity, and boundary sums (`\label{eq:SA1}`--`\label{eq:SA3b}`).
- `Papers/arxiv_2603_29482/SeriesCase2.lean`: Case (ii) series recurrences, $\mathbb{Q}(\sqrt{73})$ rationality, formal power series ODEs, and boundary sums (`\label{eq:SB1}`--`\label{eq:SB3b}`).
- `Papers/arxiv_2603_29482/IntegralsAndEnergy.lean`: Case (i) extremum of $x F(x)$, parametric integral conversion, and benchmark integrals (`\label{eq:OA1}`--`\label{eq:OA6}`).
- `Papers/arxiv_2603_29482/IntegralsCase2.lean`: Case (ii) quadrature identity, automatic interval integrability via $5/\sigma < 1$, and the improper $(0, 1)$ `x`-integral identity.
- `Papers/arxiv_2603_29482/EnergyFormulas.lean`: Nonrelativistic, oscillatory (including repaired $c_4$ with prefactor $8/3$), relativistic, and ionization energy formulas (`\label{eq:E1}`--`\label{eq:E7}`) wired to Case (i)/(ii) solutions and `\label{eq:OB1}`.
- `Papers/arxiv_2603_29482/ErrataCounterexamples.lean`: Formal counterexample, second-derivative confirmation, and enclosure proofs for the four typographical discrepancies in `TFM-arXiv-v2.tex`.

## Formalization Notes

Compiled source: `TFM-arXiv-v2.tex` (`arXiv:2603.29482v2`).

Four minor typographical discrepancies occur in displayed equations of `TFM-arXiv-v2.tex` (unchanged from `v1`). Each is confirmed by the paper's own accompanying tables and numerical values, formally refuted in `Papers/arxiv_2603_29482/ErrataCounterexamples.lean`, and repaired in the main development.

### 1. Subscript in `\label{eq:SA1''}` (`TFM-arXiv-v2.tex:530--537`)

- **Compiled statement**: For $n > 1$, the third summation in `\label{eq:SA1''}` (`TFM-arXiv-v2.tex:536`) is written as
  $$\frac{1}{2}(n + 1) \sum_{m=2}^{n-1} a_m a_{n-1-m}\,.$$
- **Note**: Expanding $(1 - t^2 u(t)) u'(t) = -8 (1 - t u(t)^2)$ around $t = 1$ in powers of $\tau = 1 - t$ produces $\frac{1}{2}(n + 1) \sum_{m=2}^{n-1} a_m a_{n+1-m}$ (with subscript $n + 1 - m$ rather than $n - 1 - m$). For $n = 2$, the summation is empty and `\label{eq:SA1'}` holds; for $n = 3$, the printed subscript gives $a_2 a_0 = a_2$ instead of $a_2^2$, departing from the series ODE and from Table 1 (`TFM-arXiv-v2.tex:559`).
- **Counterexample and formalization**: `Papers.arxiv_2603_29482.erratum_SA1_double_prime_counterexample` (`espositoAPaper 3 ≠ espositoA 3`, with exact difference `erratum_SA1_double_prime_gap`); repaired recurrence `Papers.arxiv_2603_29482.espositoA` satisfying the formal power series ODE `Papers.arxiv_2603_29482.espositoSeries_ode`.

### 2. Omitted $+a_0 = +1$ Term in $a_1''$ (`TFM-arXiv-v2.tex:611`)

- **Compiled statement**: In the auxiliary definitions following `\label{eq:SA2}` (`TFM-arXiv-v2.tex:611`), $a_1''$ is written as
  $$a_1'' = \frac{a_2 - 2 a_1}{2\gamma}\,,$$
  whereas for $k > 1$ (`TFM-arXiv-v2.tex:616`) $a_k'' = (a_{k+1} - 2 a_k + a_{k-1})/(2\gamma)$.
- **Note**: Because $a_0 = 1$, matching the $k = 1$ coefficient of $1 - t^2 u(t) = 2\gamma(1-t)(1 - \sum_{k \ge 1} a_k''(1-t)^k)$ requires $+a_0 = +1$, i.e., $a_1'' = (a_2 - 2 a_1 + 1)/(2\gamma)$. Without $+1$, $1 \cdot \tilde{a}_1 = a_1' - a_1''$ fails to match $\tilde{a}_1 = 0.2898\,1876$ in Table 1 (`TFM-arXiv-v2.tex:557`).
- **Counterexample and formalization**: `Papers.arxiv_2603_29482.erratum_SA2_a1_double_prime_counterexample` and `Papers.arxiv_2603_29482.erratum_SA2_a1_tilde_counterexample`; amended definition `Papers.arxiv_2603_29482.espositoADoublePrime` satisfying `Papers.arxiv_2603_29482.espositoATilde_series_eq`.

### 3. Convolution Index in `\label{eq:OA4}` (`TFM-arXiv-v2.tex:773`)

- **Compiled statement**: For $n > 1$, the recurrence in `\label{eq:OA4}` (`TFM-arXiv-v2.tex:773`) is written as
  $$\overline{a}_n(\mu) = \mu \tilde{a}_n - \frac{1}{n} \sum_{m=1}^{n-1} \overline{a}_m(\mu) (n - m) \mu \tilde{a}_m\,.$$
- **Note**: Matching coefficients in the Cauchy product for $\frac{\mathrm{d}}{\mathrm{d}\tau} \exp(-2\kappa U(1-\tau))$ requires $\tilde{a}_{n-m}$ rather than $\tilde{a}_m$ inside the sum. For $n = 3$ and any $\mu > 0$ (such as $\kappa = 1$, $\mu = 1/\gamma$), the printed formula disagrees with the series differential equation and with Table 2 (`TFM-arXiv-v2.tex:807`).
- **Counterexample and formalization**: `Papers.arxiv_2603_29482.erratum_OA4_recurrence_counterexample` and `Papers.arxiv_2603_29482.erratum_OA4_kappa_one_counterexample`; repaired recurrence `Papers.arxiv_2603_29482.espositoABar` satisfying `Papers.arxiv_2603_29482.espositoABar_series_ode`.

### 4. Prefactor `4` vs. `8/3` in the Oscillatory Amplitude $c_4$ (`TFM-arXiv-v2.tex:921--922`)

- **Compiled statement**: Equation `\label{eq:E4}` (`TFM-arXiv-v2.tex:921--922`) writes
  $$c_4 = 4 (3\pi/4)^{-2/3} \frac{F(x_0)}{x_0} \biggl(1 - \frac{1}{2} x_0 \sqrt{x_0 F(x_0)}\biggr)^{-1/2} = 0.320\,593\,992\,.$$
- **Note**: At the extremum $(x_0, F(x_0)) \approx (2.104\,025\,2802, 0.231\,151\,4708)$, the second derivative satisfies $(x F(x))''|_{x_0} = -2 (F(x_0)/x_0)\bigl(1 - \frac{1}{2} x_0 \sqrt{x_0 F(x_0)}\bigr)$ (`Papers.arxiv_2603_29482.xF_second_deriv_at_extremum`), confirming that the square-root denominator factor $\bigl(1 - \frac{1}{2} x_0 \sqrt{x_0 F(x_0)}\bigr)^{-1/2}$ is algebraically exact, whereas the leading numerical factor was printed as `4` instead of $\frac{8}{3}$. With leading factor `4` (`energyC4Paper`), $c_4 > 0.45$ (specifically $\approx 0.48089$), incompatible with the stated value $0.320\,593\,992$; replacing `4` by $\frac{8}{3}$ (`energyC4Repaired`, so $c_{4,\mathrm{printed}} = \frac{3}{2} c_{4,\mathrm{repaired}}$) restores agreement ($0.320\,593\,9924 \in (0.3204, 0.3208)$).
- **Counterexample and formalization**: `Papers.arxiv_2603_29482.erratum_E4_c4_counterexample` and `Papers.arxiv_2603_29482.erratum_E4_c4_lower_bound` on `Papers.arxiv_2603_29482.energyC4Paper`, exact second-derivative confirmation `Papers.arxiv_2603_29482.xF_second_deriv_at_extremum`, and amended definition `Papers.arxiv_2603_29482.energyC4Repaired` (with `Papers.arxiv_2603_29482.energyC4Paper_eq_three_halves_repaired` and `Papers.arxiv_2603_29482.repaired_E4_c4_bounds`) in `Papers/arxiv_2603_29482/EnergyFormulas.lean` and `Papers/arxiv_2603_29482/ErrataCounterexamples.lean`.

## Source & Attribution

- **Title**: *Thomas--Fermi equation revisited: A variation on a theme by Majorana*
- **Author(s)**: Berthold-Georg Englert
- **Copyright**: Copyright © 2026 Berthold-Georg Englert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.29482 (`arXiv:2603.29482v2`); arXiv physics.atom-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
