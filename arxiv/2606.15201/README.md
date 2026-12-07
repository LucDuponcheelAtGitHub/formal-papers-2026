# A Koopman-PINN Framework for Epidemic Models (`arXiv:2606.15201v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical model, well-posedness theory, Koopman-PINN framework,
nonstandard finite difference (NSFD) scheme, and Extended Dynamic Mode Decomposition (EDMD) / error
metric results from `arXiv:2606.15201v1`.

## Formalization Notes

Source paper: Achraf Zinihi, Matthias Ehrhardt, and Moulay Rchid Sidi Ammi,
*"A Koopman-PINN Framework for Epidemic Models: Parameter Inference and Forecasting"*,
`arXiv:2606.15201v1` ([https://arxiv.org/abs/2606.15201](https://arxiv.org/abs/2606.15201)).

### 1. NSFD Deceased-Compartment Positivity Under Waning Immunity (α > 0)

- **Source location (`arXiv:2606.15201v1`)**: `paper.tex`,
  Section 4.1, Equations (7)–(8) (lines 571–582) and lines 592–593.
- **Note**: In Section 4.1, after updating $(s^{n+1}, e^{n+1}, i^{n+1}, r^{n+1})$ via the
  semi-implicit rational Equations (7) and defining
  $d^{n+1} = 1 - s^{n+1} - e^{n+1} - i^{n+1} - r^{n+1}$ in Equation (8), the paper states that
  *"The scheme is designed to preserve the nonnegativity of all compartments, keeping the solution
  inside the invariant simplex $\Delta$"*.
  Because the waning-immunity flux between $s$ and $r$ uses $+\alpha r^n$ explicitly in the
  $s^{n+1}$ equation of (7) while using $-\alpha r^{n+1}$ implicitly in the $r^{n+1}$ equation of
  (7), summing all four living-compartment updates leaves an unbalanced waning-immunity defect:
  $$d^{n+1} - d^n = \varphi(k) \mu i^{n+1} - \varphi(k) \alpha (r^n - r^{n+1})$$
  (proved formally in `Papers.arxiv_2606_15201.nsfdStep_four_sub` in
  [`Papers/arxiv_2606_15201/NSFD.lean`](Papers/arxiv_2606_15201/NSFD.lean)). Consequently, when $\alpha > 0$ and
  $d^n$ is near zero while $r^n$ exceeds $r^{n+1}$, the update (8) can produce
  $d^{n+1} < 0$ and exit $\Delta$.
- **Counterexample witness**: `Papers.arxiv_2606_15201.nsfdStep_deceased_neg_counterexample` in
  [`Papers/arxiv_2606_15201/NSFD.lean`](Papers/arxiv_2606_15201/NSFD.lean) constructs an admissible initial state
  $x_0 = (0.499998, 0.000001, 0.000001, 0.5, 0) \in \Delta$ satisfying `IsAdmissibleInitial x₀`
  under the paper's Mpox rates $(\beta, \sigma, \gamma, \mu) = (0.25, 0.13, 0.052, 0.005)$,
  waning rate $\alpha = 0.1$, and denominator $\varphi(k) = \mathrm{nsfdDenom}\ 0\ (1/100) = 0.01$,
  and verifies that `(nsfdStep ...) x₀ 4 < 0` and `(nsfdStep ...) x₀ ∉ simplexDelta`.
- **Formalization resolution**:
  - `Papers.arxiv_2606_15201.nsfdStep_living_nonneg` proves unconditional nonnegativity of the four
    living compartments $s^{n+1}, e^{n+1}, i^{n+1}, r^{n+1}$ on $\Delta$ for all $\alpha \ge 0$.
  - `Papers.arxiv_2606_15201.nsfdStep_mem_simplexDelta_iff` proves the sharp necessary and
    sufficient invariant condition $\varphi(k)\alpha(r^n - r^{n+1}) \le d^n + \varphi(k)\mu i^{n+1}$.
  - `Papers.arxiv_2606_15201.nsfdStep_mem_simplexDelta_of_alpha_zero` and
    `Papers.arxiv_2606_15201.nsfdTrajectory_mem_simplexDelta_of_alpha_zero` prove unconditional
    forward invariance of $\Delta$ for all $n \in \mathbb{N}$ and $\varphi(k) > 0$ when $\alpha = 0$
    (the permanent-immunity regime used throughout Section 5 of the paper).

## Source & Attribution

- **Title**: *A Koopman-PINN Framework for Epidemic Models: Parameter Inference and Forecasting*
- **Author(s)**: Achraf Zinihi, Matthias Ehrhardt, Moulay Rchid Sidi Ammi
- **Copyright**: Copyright © 2026 Achraf Zinihi, Matthias Ehrhardt, Moulay Rchid Sidi Ammi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.15201 (`arXiv:2606.15201v1`); arXiv stat.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers all mathematical models, analytical results, numerical
  discretizations, and matrix/metric formulations in Sections 2, 3, and 4 of `arXiv:2606.15201v1`:
  - Section 2: unnormalized SEIRSD system (Equations (1)–(2)), conservation (Equation (3),
    Remark 1), living-population monotonicity and exponential lower bounds, Corollary 1 global
    existence, uniqueness, positivity, and invariance on `Ω`, dimensionless normalization
    equivalence, and forward invariance of the simplex `Δ` (Equations (4)–(6)).
  - Section 3: 17-observable epidemiological dictionary (Section 3.1), exact linear readout of the
    nonlinear SEIRSD vector field, matrix-exponential latent Koopman propagator and ODE uniqueness
    (Section 3.2), decoder state reconstruction and Koopman conjugacy forecasting (Sections 3.3 and
    4.3), physics-informed residual operator (Section 3.4), composite training loss nonnegativity
    and zero-loss characterization (Section 3.5), and componentwise exponential parameter bijection
    (Section 3.6).
  - Section 4: NSFD denominator asymptotics `φ(k) > 0` and `φ(k) = k + O(k²)` (Section 4.1),
    semi-implicit/sequential update equivalence (Equations (7)–(8)), conservation,
    living-compartment positivity, unconditional `α = 0` invariance of `Δ` (together with the
    `α > 0` boundary discrepancy recorded in `## Formalization Notes`), closed-form Moore–Penrose
    EDMD Koopman optimality `K = Y' Y^+` (Section 4.2), discrete Koopman forecasting (Algorithm 1,
    Step 9), and Section 4.4 error metrics and inequalities (`RMSE`, `MAE`, `RelErr`, `E_{L²}`,
    `E_{L^∞}`).
- **Non-theorem empirical content**: PyTorch neural-network training runs (Adam/L-BFGS optimization
  trajectories), synthetic/COVID-19 dataset ingestion, and benchmark tables/plots in Section 5 and
  Appendices A–B are empirical numerical experiments rather than mathematical theorems and are not
  formalized.

## Module Map

| Module | Source Sections | Main Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2606_15201.Defs`](Papers/arxiv_2606_15201/Defs.lean) | Section 2 | Compartmental state constructors on `EuclideanSpace ℝ (Fin 5)`, `livingPop`, `totalPop`, `IsAdmissibleInitial`, `livingPosDomain`, `omegaSet`, `simplexDelta`, `seirsdField`, `normalizedField`. |
| [`Papers.arxiv_2606_15201.WellPosedness`](Papers/arxiv_2606_15201/WellPosedness.lean) | Section 2, Corollary 1 | Smoothness and local Lipschitz regularity, conservation, Grönwall living-population lower bound, barrier positivity, Corollary 1 global well-posedness, dimensionless scaling equivalence, `simplexDelta` invariance, Mpox witness. |
| [`Papers.arxiv_2606_15201.KoopmanPINN`](Papers/arxiv_2606_15201/KoopmanPINN.lean) | Sections 3.1–3.7, 4.3 | `epidemicDictionary`, `seirsdObservableReadout`, `koopmanPropagator` uniqueness, `reconstructState`, `koopman_conjugacy_forecast`, `physicsResidual`, `compositeLoss` characterization, `expParamEquiv`. |
| [`Papers.arxiv_2606_15201.NSFD`](Papers/arxiv_2606_15201/NSFD.lean) | Section 4.1 | `nsfdDenom` positivity and `O(k²)` consistency, `IsImplicitNSFDStep` equivalence to `nsfdStep`, conservation, living positivity, sharp `simplexDelta` criterion, `α = 0` invariance, `α > 0` counterexample. |
| [`Papers.arxiv_2606_15201.KoopmanEDMD`](Papers/arxiv_2606_15201/KoopmanEDMD.lean) | Sections 4.2–4.4 | Lifted snapshot matrices, `edmdKoopmanMatrix` Frobenius optimality, normal equation, minimum-norm uniqueness, `discreteKoopmanForecast`, `rmse`/`mae`/`relErrPct`/`stateErrorL2`/`stateErrorLInf` bounds. |
| [`Papers.arxiv_2606_15201`](Papers/arxiv_2606_15201/) | All | Top-level umbrella importing all five modules. |
