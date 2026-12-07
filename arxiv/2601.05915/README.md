# The Lyapunov Spectrum for Schneider Map on $p\mathbb{Z}_p$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matias Alvarado and Nicolás Arévalo-Hurtado, *The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$* (`arXiv:2601.05915`, DOI `10.3934/dcds.2026169`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_2601_05915`.

## Formalization Notes

All section, theorem, and line citations below refer to `Lyapunov_scheinder.tex` (`arXiv:2601.05915`, DOI `10.3934/dcds.2026169`). Each item below identifies a mathematical discrepancy under the paper's standing assumptions, records its compiling Lean 4 counterexample on the genuine $p$-adic carriers, and points to the sharp amended theorem proved in `Papers.arxiv_2601_05915`.

### 1. Theorem 1.1 Boundary Behavior at $\alpha = \log p$ (and Closed Form on $[\log p, \infty)$)

- **Source location**: Section 1, Theorem 1.1 (lines 521–526; proof lines 857–858) and Theorem 1.2 (lines 528–533).
- **Source statement**: Theorem 1.1 states that $L_p$ is real analytic on $[\log p, \infty)$, and that for every $\alpha \ge \log p$ the infimum $\inf\{P(-t\log\psi) + t\alpha : t > 0\}$ is attained at a unique $t_\alpha > 0$ solving $\frac{d}{dt}P(-t\log\psi)|_{t=t_\alpha} = -\alpha$, with a unique equilibrium state $\mu_{t_\alpha}$ satisfying $\mu_{t_\alpha}(J_p(\alpha)) = 1$. Theorem 1.2 writes $\log(\alpha - \log p)$ and $\alpha \log_p(\alpha - \log p)$ for $\alpha \ge \log p$.
- **Note**: Because $\lim_{t \to \infty} -\frac{d}{dt}P(-t\log\psi) = \log p$ strictly from above and $t \mapsto P(-t\log\psi) + t\log p$ decreases strictly toward $\log(p - 1)$ as $t \to \infty$, at $\alpha = \log p$:
  1. no $t > 0$ (or $t \in \mathbb{R}$) solves $-\frac{d}{dt}P(-t\log\psi) = \log p$ or attains the infimum;
  2. no $t \in \mathbb{R}$ admits an equilibrium state giving $J_p(\log p)$ mass $1$ (every $\nu_t$ for $t > 0$ gives $J_p(\log p)$ measure `0`, since $\int \log\psi \, d\nu_t > \log p$);
  3. the right-hand difference quotient $\frac{L_p(\alpha) - L_p(\log p)}{\alpha - \log p}$ diverges to $+\infty$ as $\alpha \to (\log p)^+$, so $L_p$ is neither right-differentiable nor real analytic at $\log p$ (and Theorem 1.2's logarithmic terms in $\alpha - \log p$ have a removable boundary singularity at $\alpha = \log p$, with continuous extension $\log(p - 1)/\log p$).
- **Compiling Lean counterexamples** (`Papers/arxiv_2601_05915/MainSpectra.lean`):
  - `not_exists_pos_geomPressureReal_attains_at_log`
  - `not_exists_geomVariationalPressure_attains_at_log`
  - `not_exists_pos_neg_deriv_geomPressureReal_eq_log`
  - `geomAmbientEquilibrium_lyapunovLevelSet_log_eq_zero` / `not_exists_variationalEquilibrium_supported_at_log`
  - `tendsto_slope_lyapunovSpectrum_log_atTop`
  - `not_differentiableWithinAt_lyapunovSpectrum_Ici_log`
  - `not_exists_analyticAt_eqOn_lyapunovSpectrum_Ici` / `not_analyticAt_lyapunovSpectrum_log`
- **Amended theorems** (`MainSpectra.lean`): `continuousOn_lyapunovSpectrum` on $[\log p, \infty)$, `analyticOnNhd_lyapunovSpectrum` on $(\log p, \infty)$, `lyapunovSpectrum_log` ($L_p(\log p) = \log(p-1)/\log p$), `lyapunovSpectrum_eq_sInf_Ioi` across $[\log p, \infty)$, `principal_lyapunov_spectrum_variational` (full infimum on $[\log p, \infty)$, attainment and equilibrium support on $(\log p, \infty)$), `lyapunovSpectrum_eq_closed_form` on $(\log p, \infty)$, and `lyapunovSpectrum_eq_piecewise_of_ge_log` on $[\log p, \infty)$.

### 2. Corollary 1.3 Omitted Factor $\alpha$ in the Rational-Approximation Spectrum

- **Source location**: Section 1, Corollary 1.3 (line 556).
- **Source statement**: Displays the Hausdorff dimension numerator with $-\log_p(\alpha - \log p)$ instead of $-\alpha \log_p(\alpha - \log p)$ (compare Theorem 1.2, line 531).
- **Note**: Dropping the factor $\alpha$ alters the dimension for $\alpha \neq 1$; for every prime $p$ and $\alpha = \log p + p^2$, the literal formula (`paperApproxSpectrumExpr p (Real.log p + p ^ 2)`) strictly exceeds `1`, whereas every subset of $p\mathbb{Z}_p$ has Hausdorff dimension at most `1`.
- **Compiling Lean counterexamples** (`Papers/arxiv_2601_05915/MainSpectra.lean`):
  - `paperApproxSpectrumExpr_sub_toReal_dimH`
  - `one_lt_paperApproxSpectrumExpr_add_sq`
  - `paperApproxSpectrumExpr_ne_toReal_dimH_approxRateLevelSet`
- **Amended theorems** (`MainSpectra.lean`): `toReal_dimH_approxRateLevelSet_eq_closed_form`, `dimH_approxRateLevelSet_eq_ofReal_closed_form` ($\alpha > \log p$), and `toReal_dimH_approxRateLevelSet_log` ($\alpha = \log p$).

### 3. Lemma 3.1 Positivity of the Bowen Root at $p = 2, n = 1$

- **Source location**: Section 3, Lemma 3.1 (lines 653–659; proof lines 983–990).
- **Source statement**: Claims that for every $n \in \mathbb{N}$ ($n \ge 1$), $\dim_{\mathrm{H}}(p\mathbb{Z}_{p,n} \setminus F)$ is the unique *positive* real number $\tilde{s} > 0$ satisfying $\sum_{k=1}^n p^{-k\tilde{s}} = \frac{1}{p - 1}$.
- **Note**: At $p = 2$ and $n = 1$, the alphabet `BoundedSymbol 2 1` is a singleton, so $2\mathbb{Z}_{2,1} \setminus F = \{-2\}$ (`boundedValSet_two_one_sdiff_eq`) has Hausdorff dimension `0`, and $2^{-\tilde{s}} = 1$ has unique real root $\tilde{s} = 0$, not a strictly positive root.
- **Compiling Lean counterexamples** (`Papers/arxiv_2601_05915/SchneiderCoding.lean`, `MoranCover.lean`):
  - `boundedValSet_two_one_sdiff_eq` / `dimH_boundedValSet_two_one_eq_zero`
  - `not_exists_pos_bowen_root_two_one`
- **Amended theorems** (`MoranCover.lean`): `existsUnique_bowen_sum_eq`, `dimH_boundedValSet_sdiff_spec`, and `bowen_formula_boundedValSet`, establishing the unique real root $\tilde{s} \ge 0$ for all $n \ge 1$ and the sharp equivalence $\tilde{s} > 0 \iff 2 \le n(p - 1)$.

### 4. Theorem 3.2 Item 3 Range of $\alpha(q) = -\mathcal{T}'(q)$

- **Source location**: Section 3, Theorem 3.2 (Item 3, line 671).
- **Source statement**: States that for a general Hölder potential $\rho : p\mathbb{Z}_p \setminus F \to \mathbb{R}$, the function $\alpha(q) := -\mathcal{T}'(q)$ takes values in $[\log p, n \log p]$.
- **Note**: While the Lyapunov integral $\int \log(\psi \circ \pi_n)\,d\mu_q$ lies in $[\log p, n\log p]$, the multifractal slope $\alpha(q) = \left(-\int \log\vartheta\,d\mu_q\right) / \int \log(\psi \circ \pi_n)\,d\mu_q$ scales with $\rho$ and is not constrained to $[\log p, n\log p]$ for general Hölder $\rho$.
- **Compiling Lean counterexample** (`Papers/arxiv_2601_05915/BoundedPointwiseDim.lean`):
  - `clampedGeomPotential`, `isPadicHolder_clampedGeomPotential` ($p = 3, n = 2$, $1$-Hölder)
  - `boundedAlpha_clampedGeomPotential_notMem_Icc` (shows $\alpha(q) = \dim_{\mathrm{H}}(3\mathbb{Z}_{3,2} \setminus F) \le 1 < \log 3$ for every $q \in \mathbb{R}$)
- **Amended theorems** (`BoundedPointwiseDim.lean`, `BoundedMultifractal.lean`): `boundedAlpha_nonneg` and `principal_pesin_weiss_bounded` prove $0 \le \alpha(q)$ and $f_{\nu_\rho}(\alpha(q)) = \mathcal{T}(q) + q\alpha(q)$ for all $q \in \mathbb{R}$.

### 5. Theorems 3.4 and 5.3 Endpoint Attainment and $n = 1$ Uniqueness

- **Source location**: Section 3, Theorem 3.4 (lines 692–701 and 711) and Section 5, Theorem 5.3 (lines 955–963).
- **Source statement**: Both theorems claim that for every $n \ge 1$ and every $\alpha \in [\log p, n\log p]$, the Legendre infimum $\inf_{t \in \mathbb{R}}(P_n(-t\log\psi) + t\alpha)$ is attained at a unique real number $t_\alpha$ (denoted $t_{\alpha, n}$ in Theorem 5.3, where line 959 writes $P_n(-t_\alpha \log\psi) + t_{\alpha,n}$) satisfying $-\frac{d}{dt}P_n(-t\log\psi) = \alpha$, with a supported equilibrium measure $\nu_{t_\alpha}$.
- **Note**:
  1. For $n \ge 2$ at the endpoints $\alpha \in \{\log p, n\log p\}$, $-\frac{d}{dt}P_n(-t\log\psi)$ takes values strictly inside $(\log p, n\log p)$, so no finite $t \in \mathbb{R}$ solves the derivative equation or attains the infimum (which is approached only as $t \to \pm\infty$).
  2. For $n = 1$, $P_1(-t\log\psi) = \log(p - 1) - t\log p$ has constant derivative $-\log p$, so every $t \in \mathbb{R}$ solves $-\frac{d}{dt}P_1(-t\log\psi) = \log p$ (non-unique).
- **Compiling Lean counterexamples** (`BoundedGeomPressure.lean`, `BoundedLyapunovSpectrum.lean`):
  - `not_exists_neg_deriv_boundedGeomPressure_eq_log` / `not_exists_neg_deriv_boundedGeomPressure_eq_mul_log`
  - `not_exists_boundedGeomPressure_attains_at_log` / `not_exists_boundedGeomPressure_attains_at_mul_log`
  - `neg_deriv_boundedGeomPressure_one_eq_log` / `not_existsUnique_neg_deriv_boundedGeomPressure_one`
- **Amended theorems** (`BoundedLyapunovSpectrum.lean`): `boundedLyapunovSpectrum_eq_iInf` and `toReal_dimH_boundedApproxRateLevelSet_eq_iInf` across $[\log p, n\log p]$ ($n \ge 1$), `boundedLyapunovSpectrum_log` and `boundedLyapunovSpectrum_mul_log` at endpoints, and `boundedLyapunovSpectrum_eq_legendre` / `boundedLyapunovSpectrum_interior_equilibrium` / `toReal_dimH_boundedApproxRateLevelSet_eq_legendre` for unique $t_{\alpha,n}$ and supported equilibrium on $(\log p, n\log p)$ ($n \ge 2$).

### 6. Example 1 Displayed Maximizer Expression for $n = 2$

- **Source location**: Section 3, Example 1 (final displayed equation, line 739).
- **Source statement**: Displays the maximizer of $L_{p,2}$ as $\alpha = \log p \cdot \left(\frac{p - 1 + \sqrt{D}}{p - 3 + \sqrt{D}} - \frac{2}{D + (p - 1)\sqrt{D}}\right)$ where $D = p^2 + 2p - 3$.
- **Note**: Substituting $Y = p^{s} = \frac{p - 1 + \sqrt{D}}{2}$ into $\alpha = \log p \cdot \frac{Y + 2}{Y + 1} = \log p \cdot \left(1 + \frac{2}{p + 1 + \sqrt{D}}\right)$ yields `boundedTwoMaximizer p`, whereas the displayed expression on line 739 (`paperTwoMaximizerExpr p`) strictly exceeds $2 \log 2$ at $p = 2$, outside the support $[\log 2, 2\log 2]$ of $L_{2,2}$.
- **Compiling Lean counterexamples** (`BoundedLyapunovSpectrum.lean`):
  - `two_mul_log_two_lt_paperTwoMaximizerExpr`
  - `paperTwoMaximizerExpr_two_ne_boundedTwoMaximizer`
  - `boundedLyapunovSpectrum_two_paperTwoMaximizerExpr_eq_zero`
- **Amended theorems** (`BoundedLyapunovSpectrum.lean`): `boundedTwoMaxDim`, `boundedTwoMaximizer`, `boundedLyapunovSpectrum_two_le_max`, `boundedLyapunovSpectrum_two_at_maximizer`, and `boundedLyapunovSpectrum_two_eq_max_iff`.

### 7. Remark 3.6 Polynomial Sign Discrepancies

- **Source location**: Section 3, Remark 3.6 (lines 745 and 748).
- **Source statement**: Writes $X^n(K + 1) + X^{n-1} + \cdots + X + K - n = 0$ (line 745) and $X^{n+1} + p X^n + p - 1 = 0$ (line 748).
- **Note**: Both equations have sign discrepancies: line 745 omits parentheses around $-(K + n)$, writing $+ K - n$; line 748 writes $+ p X^n$ instead of $- p X^n$. With the literal signs, at $n = 2, K = -3/2$ the quadratic $X^2(K+1) + X + K - 2 = -\frac{1}{2}(X - 1)^2 - 2 < 0$ has no real root, and $X^{n+1} + p X^n + p - 1 > 0$ for all $X > 0$ has no positive root.
- **Compiling Lean counterexamples** (`BoundedGeomPressure.lean`):
  - `legendre_poly_plus_const_neg_two_midpoint`
  - `bowen_poly_plus_pos`
- **Amended theorems** (`BoundedGeomPressure.lean`): `legendre_poly_deg_n_eq_zero` and `bowen_poly_eq_zero_of_boundedGeomPressure_eq_zero`.

### 8. Proposition 6.3 Item 1 Subscript Typo ($\nu_q$ vs. $\nu_\rho$)

- **Source location**: Section 6.2, Proposition 6.3 (Item 1, line 1137).
- **Source statement**: Writes $d_{\nu_q}(x) = \alpha(q)$ for each $q \in \mathbb{R}$, $w \in \tilde{K}_{\alpha(q)}$, and $x = \pi_n(w)$ (while lines 1192–1194 evaluate the pointwise dimension of $\nu_\rho$ and Lemma 6.2 gives $d_{\nu_q}(x) = \mathcal{T}(q) + q\alpha(q)$).
- **Note**: The intended measure in Item 1 is $\nu_\rho$, not the auxiliary measure $\nu_q$. At $p = 3, n = 2, \rho = 0, q = 0$, $\mathcal{T}(0) < \alpha(0)$ and every $\omega \in \tilde{K}_{\alpha(0)}$ gives $d_{\nu_0}(\pi_2(\omega)) = \alpha(0)$ for $\nu_\rho = \nu_0$ while failing for $\nu_{q=0}$.
- **Compiling Lean counterexamples** (`BoundedPointwiseDim.lean`):
  - `boundedTemp_three_two_zero_lt_boundedAlpha`
  - `exists_mem_symbolicRatioLevelSet_not_hasPointwiseDim_multifractal`
- **Amended theorems** (`BoundedPointwiseDim.lean`): `mem_symbolicRatioLevelSet_iff_hasPointwiseDim` and `image_symbolicRatioLevelSet_eq_pointwiseDimLevelSet`.

## Source & Attribution

- **Title**: *The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$*
- **Author(s)**: Matias Alvarado, Nicolás Arévalo-Hurtado
- **Copyright**: Copyright © 2026 Matias Alvarado, Nicolás Arévalo-Hurtado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.05915 (`arXiv:2601.05915v1`); DOI: https://doi.org/10.3934/dcds.2026169; Discrete and Continuous Dynamical Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`Lyapunov_scheinder.tex`, `arXiv:2601.05915`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage & formalization notes**: Every formalizable definition, construction, lemma, proposition, theorem, corollary, example, and remark in `Lyapunov_scheinder.tex` (Sections 1–6) is formalized faithfully. Where the source preprint contains boundary, sign, missing-factor, or notation discrepancies (e.g., $\alpha = \log p$ boundary behavior in Theorem 1.1, a missing $\alpha$ factor in Corollary 1.3, $p = 2, n = 1$ in Lemma 3.1, general-potential $\alpha(q)$ range in Theorem 3.2(3), endpoint attainment / $n = 1$ uniqueness in Theorems 3.4 and 5.3, the $n = 2$ maximizer expression in Example 1, polynomial signs in Remark 3.6, and the $\nu_q$ vs. $\nu_\rho$ subscript in Proposition 6.3(1)), sharp amended statements are proved alongside compiling counterexamples on the genuine $p$-adic carriers; see `## Formalization Notes` for exact references.

## Canonical Shared Carriers Reused

- **$p$-adic integers & Haar measure**: `↥(IsLocalRing.maximalIdeal ℤ_[p])` (`TauCeti.NumberTheory.Padics.PadicIntegers`, `RingHoms`), normalized additive Haar probability measure `padicHaar p` (`Mathlib.MeasureTheory.Measure.Haar.Basic`), and Hausdorff dimension `dimH` (`Mathlib.Topology.MetricSpace.HausdorffDimension`).
- **Symbolic shifts & thermodynamic formalism**: `TauCeti.Probability.shift` (`TauCeti.Probability.Process.PathLaw.Shift`, `TauCeti.Probability.Ergodic.BernoulliShift`), `Dynamics.OneSidedMarkovSpace`, `Dynamics.FullRel`, `Dynamics.IsOneSidedHolder`, `Dynamics.sftTopologicalPressure`, `Dynamics.measureFreeEnergy`, `Dynamics.ruelle_perronFrobenius_gibbs_of_isPrimitive` (`PaperLib.Dynamics.HyperbolicMarkovCoding.{HolderPotential,RuelleGibbs,RuelleOperator}`), `PaperLib.Dynamics.ThermodynamicFormalism.LocalPressureDuality`, and `PaperLib.Dynamics.TopologicalEntropy.VariationalPrinciple`.
- **Ergodic theory & geometric measure theory**: `MeasureTheory.kolmogorovSinaiEntropy` (`PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli`), `Ergodic.ae_tendsto_birkhoffAverage_integral` (`PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic`), `birkhoffLevelSet` (`PaperLib.Dynamics.BirkhoffSum.{Basic,LevelSet}`), `MeasureTheory.lowerPointwiseDim`, `MeasureTheory.upperPointwiseDim` (`PaperLib.MeasureTheory.Geometric.PointwiseDimension`), `MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul` (`PaperLib.MeasureTheory.Geometric.PointwiseFrostman`), and `TauCeti.MeasureTheory.MeasurableSpace.Finpartition`.

## Module Dependency Map

- `Papers/arxiv_2601_05915.lean` — Root umbrella (`public import` of `BoundedMultifractal`, `EquilibriumConvergence`, and `MainSpectra`).
- `Papers/arxiv_2601_05915/SchneiderMap.lean` — Section 1–2 $p\mathbb{Z}_p$ geometry, normalized `padicHaar p`, `dimH Set.univ = 1`, digits `digitA` / `digitB`, Schneider map `schneiderMap`, inverse branches `invBranch`, cylinders `wordCylinder`, diameters, and Haar volumes.
- `Papers/arxiv_2601_05915/SchneiderCoding.lean` — Finite-expansion set `finiteExpansionSet`, full-shift homeomorphism `codingHomeomorph`, bounded subsystems `(T_{p,n}, p\mathbb{Z}_{p,n} \setminus F)` (`boundedValSet`, `boundedCodingHomeomorph`), geometric potential `geomPotential`, Lyapunov exponent/spectra (`HasLyapunovExp`, `lyapunovLevelSet`, `lyapunovSpectrum`, `boundedLyapunovLevelSet`, `boundedLyapunovSpectrum`), prefix-cylinder Hausdorff upper bound, and $p$-adic Hölder regularity (`IsPadicHolder`, `cylinderVar`).
- `Papers/arxiv_2601_05915/HolderTransferAlgebra.lean` — Full-shift bridges (`fullMarkovHomeomorph`), real Hölder Banach algebra `HolderAlg`, transfer operator CLMs `sftTransferCLM` / `holderIntCLM`, Gibbs cylinder bounds `exists_gibbs_cylinder_bounds`, ergodicity `ergodic_of_equilibrium_fullRel`, periodic-point pressure `tendsto_periodic_pressure_fullRel`, and level-1 Bernoulli equilibrium `bernoulliFullMeasure`.
- `Papers/arxiv_2601_05915/AnalyticPerturbation.lean` — Real-analyticity, convexity, and Ruelle equilibrium derivative of symbolic pressure (`analyticOnNhd_sftTopologicalPressure_add_smul`, `hasDerivAt_sftTopologicalPressure_add_smul`) and the Bowen–Pesin–Weiss temperature `symbolicTemp`.
- `Papers/arxiv_2601_05915/RationalApproximation.lean` — Euler–Wallis convergents `convNum` / `convDen` / `convergent`, error norm `‖x - p_n(x)/q_n(x)‖_p`, auxiliary potentials `psiTwo` and `approxPotential`, Lemma 5.1 (`hasApproxRate_iff_tendsto_birkhoffAverage`), Proposition 5.2 (`log_approxPotential_eq_on_wordCylinder_three`), and coincidence with Lyapunov exponents (`hasApproxRate_iff_hasLyapunovExp`).
- `Papers/arxiv_2601_05915/BoundedPressure.lean` — Canonical subsystem interface (`boundedPressure`, `boundedGeomPressure`, `boundedTemp`, `boundedEquilibrium`, `HasPointwiseDim`, `IsExactDimensional`, `pointwiseDimLevelSet`, `pointwiseDimSpectrum`).
- `Papers/arxiv_2601_05915/MoranCover.lean` — Ultrametric stopping times `moranStopTime`, Moran covers `moranCover` (`isMoranCover_moranCover`, Lemma 6.1), Gibbs pointwise-dimension criterion `hasPointwiseDim_gibbs_iff`, and Bowen's formula (`existsUnique_bowen_sum_eq`, `bowen_formula_boundedValSet`, Lemma 3.1 + $p = 2, n = 1$ boundary proofs).
- `Papers/arxiv_2601_05915/BoundedPointwiseDim.lean` — Multifractal Gibbs measures `boundedMultifractalAmbientMeasure`, slope `boundedAlpha`, Lemma 6.2 (`boundedMultifractalAmbientMeasure_image_symbolicRatioLevelSet`, `dimH_image_symbolicRatioLevelSet`), Proposition 6.3 (`mem_symbolicRatioLevelSet_iff_hasPointwiseDim`, `image_symbolicRatioLevelSet_eq_pointwiseDimLevelSet`), and Section 3/6 counterexamples (`clampedGeomPotential`, `exists_mem_symbolicRatioLevelSet_not_hasPointwiseDim_multifractal`).
- `Papers/arxiv_2601_05915/BoundedMultifractal.lean` — Theorem 3.2 (`principal_pesin_weiss_bounded`, `tendsto_ballCoverPartitionFn_boundedTemp`) and Theorem 3.3 (`ae_weiss_pointwiseDim_boundedEquilibrium`).
- `Papers/arxiv_2601_05915/BoundedGeomPressure.lean` — Closed-form `boundedGeomPressure`, topological entropy (`boundedGeomPressure_zero`, `akmEntropy_schneiderBoundedRestrict`, Remark 3.5), strict convexity, `boundedLegendreTemp`, polynomial characterizations (`legendre_poly_deg_n_eq_zero`, `bowen_poly_eq_zero_of_boundedGeomPressure_eq_zero`, Remark 3.6), and endpoint/polynomial counterexamples.
- `Papers/arxiv_2601_05915/BoundedLyapunovSpectrum.lean` — Theorem 3.4 (`boundedLyapunovSpectrum_eq_iInf`, `boundedLyapunovSpectrum_eq_legendre`, `boundedLyapunovSpectrum_interior_equilibrium`), bounded approximation spectrum Theorem 5.3 (`toReal_dimH_boundedApproxRateLevelSet_eq_iInf`), explicit $n = 2$ Example 1 (`boundedLyapunovSpectrum_two`, `boundedTwoMaxDim`, `boundedTwoMaximizer`, `boundedLyapunovSpectrum_two_eq_max_iff`), midpoint formula, and endpoint/maximizer counterexamples.
- `Papers/arxiv_2601_05915/CountableBernoulli.lean` — Countable Boltzmann–Bernoulli measures `geomCoordMeasure`, `geomEquilibriumMeasure`, `geomAmbientEquilibrium`, ergodicity, cylinder law, Birkhoff concentration, and Carathéodory cutoff Kolmogorov–Sinai entropy `kolmogorovSinaiEntropy_geomEquilibriumMeasure`.
- `Papers/arxiv_2601_05915/CountableThermodynamics.lean` — Variational pressure `variationalPressure` (Section 2, Eq. (2.3)), Carathéodory–Gibbs uniqueness (`geomVariationalPressure_eq`, `existsUnique_variationalEquilibrium_geomPotential`, Theorem 4.1 part 1), periodic pressure (`periodic_geomPressure_eq`), Sarig cutoff convergence (`tendsto_boundedGeomPressure_ereal`), and normalized Haar equilibrium at $t = 1$ (`geomAmbientEquilibrium_one`, `ergodic_schneiderMap_padicHaar`, Remark 4.2).
- `Papers/arxiv_2601_05915/UnboundedLegendre.lean` — Explicit Legendre inverse temperature `legendreTemp`, derivative-root uniqueness, strict Legendre minimization, and $\alpha \ge \log p$ infimum evaluation.
- `Papers/arxiv_2601_05915/EquilibriumConvergence.lean` — Temperature limits `tendsto_boundedLegendreTemp`, Markov tightness near `0`, weak-* convergence (`tendsto_boundedSubsystemEquilibriumProbSeq`), tightness (`isTightMeasureSet_range_boundedSubsystemEquilibriumSeq`), complete Theorem 4.1 (`topological_pressure_and_equilibrium_schneider`), and Wijsman infimal convergence (`ConvergesInfimally`, `convergesInfimally_boundedGeomPressure`, `sInf_Ioi_geomPressureReal_div_le_lyapunovSpectrum`).
- `Papers/arxiv_2601_05915/MainSpectra.lean` — Theorem 1.1 (`analyticOnNhd_lyapunovSpectrum`, `continuousOn_lyapunovSpectrum`, `lyapunovSpectrum_eq_sInf_Ioi`, `principal_lyapunov_spectrum_variational`), Theorem 1.2 (`lyapunovSpectrum_eq_closed_form`, `lyapunovSpectrum_eq_piecewise_of_ge_log`), digit-mean spectrum (`toReal_dimH_digitMeanLevelSet`), Corollary 1.3 (`toReal_dimH_approxRateLevelSet_eq_closed_form`), Example 2 (`hasLyapunovExp_of_isPeriodicPt`, `lyapunovSpectrum_mul_log_nat`), Remark 4.3 (`existsUnique_fixedPt_cylinder1`, `schneiderMap_eq_self_iff_quadratic`), and Section 1 counterexamples.
