# Lean 4 Formalization of `arXiv:2609.05939`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records statement discrepancies and explicit regularity/boundedness formalizations identified during the Lean 4 formalization of Rahul Barthwal and Rahuldev Ghorai, *"A structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order PDEs"* (`arXiv:2609.05939`, `main.tex`). All referenced counterexamples and amended theorems are formalized and verified in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Non-strict positivity CFL and strict positivity in Lemma 3.6

- **Source location**: `main.tex` (`arXiv:2609.05939`), Lemma 3.6 (`main.tex:1324–1438`) and Eq. (3.51) (`main.tex:1327–1343`).
- **Note**: The lemma statement (`main.tex:1326`) claims strict positivity $u_{\mathbf{j}}^{n+1} > 0$ for all $\mathbf{j}$ assuming $u_{\mathbf{j}}^n > 0$ and the non-strict inequality
  $$\frac{\Delta t}{\Delta x} \max_\alpha \left( |\mathbf{q}_{\mathbf{j}}^{*,\alpha}| + |\mathbf{q}_{\mathbf{j}-\mathbf{e}_\alpha}^{*,\alpha}| + \sqrt{2|\Pi^*_{\mathbf{j}+\mathbf{e}_\alpha} - 2\Pi^*_{\mathbf{j}} + \Pi^*_{\mathbf{j}-\mathbf{e}_\alpha}|} \right) \le \frac{1}{d}\min\{1, u^*_{\mathbf{j}}\}.$$
  The proof in `main.tex:1427–1437` only establishes the non-strict lower bound $u_{\mathbf{j}}^{n+1} \ge 0$, and strict positivity fails when the inequality is achieved with equality.
- **Formal counterexample**: `Papers.arxiv_2609_05939.positivity_strict_counterexample` (`Papers/arxiv_2609_05939/ConcreteModels.lean`). Taking $d = 1$, $N = 2$, $\Delta x = 1$, $\Delta t = 1/16$, $\epsilon = 1$, $\gamma = 1$, quadratic potential ($\mathcal{M} \equiv 1$, $\Pi = \mathrm{id}$, $W(u) = u^2/2$, satisfying `AssumptionA P 2 2 (1/2)`), $u^n \equiv u^* \equiv 1/8 > 0$, $q^*_0 = 1$, $q^*_1 = -1$ (with $q^n_j = \frac{21}{16}q^*_j$ and $\psi^n = \psi^* = w^n = w^* = p^n = p^* = 0$), every hypothesis of Lemma 3.6 holds (with equality in Eq. (3.51)) together with `CflCondition` and `RepairedCflCondition` ($\theta = 1/2$), yet $u^{n+1}_0 = 0$.
- **Repairs formalized in `Papers/arxiv_2609_05939/Positivity.lean`**:
  1. `Papers.arxiv_2609_05939.scheme_u_nonneg` proves $0 \le u_{\mathbf{j}}^{n+1}$ verbatim under the stated non-strict `PositivityCfl` condition ($\le$).
  2. `Papers.arxiv_2609_05939.scheme_u_pos` proves strict positivity $0 < u_{\mathbf{j}}^{n+1}$ under the tightened strict inequality `StrictPositivityCfl` ($<$).

---

### 2. Missing $\sqrt{d}$ factor in the fifth CFL branch of Theorem 3.4 for $d \ge 2$

- **Source location**: `main.tex` (`arXiv:2609.05939`), Theorem 3.4 (`main.tex:1052–1078`), Eq. (3.22) (`main.tex:1056–1067`), Eq. (3.23) (`main.tex:1069–1076`), and proof lines `main.tex:1305–1316`.
- **Note**: In Eq. (3.22) (`main.tex:1063`), the fifth CFL branch reads
  $$4\sqrt{d\gamma}\,\frac{\Delta t}{\Delta x} \le 1 - \theta.$$
  In the proof (`main.tex:1308–1315`), substituting $r_3 = 2\epsilon d \gamma \Delta t$, the discrete inverse inequality $\|\Delta_h \mathbf{p}^*\|_{2,\Delta}^2 \le \frac{4d}{\Delta x^2}\|\nabla_h^+ \mathbf{p}^*\|_{2,\Delta}^2$, and $\|\nabla_h^- \cdot \mathbf{p}^*\|_{2,\Delta}^2 \le d\|\nabla_h^+ \mathbf{p}^*\|_{2,\Delta}^2$ gives
  $$R^{n+1}(\mathbf{p}) \le \epsilon d \gamma^2 \Delta t \left(\frac{16 d^2 \gamma \epsilon \Delta t^2}{\Delta x^2} - 1\right) \sum_{\mathbf{j}} |\nabla_h^+ \mathbf{p}^*|_{\mathbf{j}}^2$$
  (printed on `main.tex:1315` with coefficient $\gamma^2 \epsilon \Delta t$ and $16 d^3 \gamma \Delta t^2 / \Delta x^2 - 1$ instead of $\epsilon d \gamma^2 \Delta t$ and $16 d^2 \gamma \epsilon \Delta t^2 / \Delta x^2 - 1$). Bounding $16 d^2 \gamma \epsilon (\Delta t / \Delta x)^2 \le 1$ for general $\epsilon \le 1$ requires $4 d \sqrt{\gamma}\,(\Delta t/\Delta x) \le 1 - \theta$ rather than $4\sqrt{d\gamma}\,(\Delta t/\Delta x) \le 1 - \theta$; when $d \ge 2$, the printed bound leaves an extra factor of $d$ inside the parenthesized remainder coefficient.
- **Formal counterexample**: `Papers.arxiv_2609_05939.energy_stability_cfl_counterexample` (`Papers/arxiv_2609_05939/ConcreteModels.lean`). Taking $d = 3$, $N = 2$, $\Delta x = 1$, $\Delta t = 3/160$, $\epsilon = 1$, $\gamma = 48$, $\theta = 1/10$, and quadratic model ($\mathcal{M} \equiv 1$, $\Pi = \mathrm{id}$, $W(u) = u^2/2$, satisfying `AssumptionA P 2 2 (1/2)`), all hypotheses of Theorem 3.4 including `CflCondition` hold (with $4\sqrt{3 \cdot 48}\,\Delta t/\Delta x = 9/10 = 1 - \theta$), yet the left-hand side of Eq. (3.23) is strictly positive.
- **Repairs formalized in `Papers/arxiv_2609_05939/Defs.lean` and `EnergyStability.lean`**:
  1. `RepairedCflCondition` (`Defs.lean`) replaces the fifth branch by $4 d \sqrt{\gamma}\,(\Delta t / \Delta x) \le 1 - \theta$, and `Papers.arxiv_2609_05939.discrete_energy_stability_repaired` (plus `discrete_energy_stability_repaired_normSq` and `discrete_energy_stability_of_contDiff`) establishes Eq. (3.23) for every dimension $d \ge 1$.
  2. In dimension $d = 1$, `CflCondition` and `RepairedCflCondition` coincide, so `Papers.arxiv_2609_05939.discrete_energy_stability_1d` establishes the stated theorem verbatim under `CflCondition`.

---

### 3. Explicit hypotheses in Theorem 3.3 (AP property)

- **Source location**: `main.tex` (`arXiv:2609.05939`), Theorem 3.3 (`main.tex:936–1040`), Eq. (3.12) (`main.tex:938`), and `main.tex:1023`.
- **Note**: Theorem 3.3 assumes well-preparedness, the formal expansion Eq. (3.12) for $\mathbf{U}^n$, and (`main.tex:1023`) that higher discrete derivatives of the discrete unknowns remain $\mathcal{O}(1)$. In `Papers.arxiv_2609_05939.asymptotic_preserving_property` (`Papers/arxiv_2609_05939/AsymptoticPreserving.lean`), well-preparedness (`WellPreparedDiscreteFamily`) is assumed only at $n = 0$ (and propagated inductively), the intermediate-state expansion $\mathbf{U}^* = \mathbf{U}^{*,(0)} + \mathcal{O}(\epsilon)$ is derived rather than assumed (`asymptoticExpansion_star`), and the standing nonnegativity $0 \le u^{n,\epsilon}_{\mathbf{j}}$ (from `main.tex:525,528,1319` so $\mathcal{M}(u) > 1/m_0$ holds via Assumption 1) and the $\mathcal{O}(1)$ higher discrete derivative bounds on $\Delta_h \mathbf{q}^{*,n}$ and $\nabla_h^+ \Delta_h (\nabla_h^- \cdot \mathbf{q}^{*,n})$ (`main.tex:1023`) are stated explicitly.

## Source & Attribution

- **Title**: *A structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order PDEs*
- **Author(s)**: Rahul Barthwal, Rahuldev Ghorai
- **Copyright**: Copyright © 2026 Rahul Barthwal, Rahuldev Ghorai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05939 (`arXiv:2609.05939v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Formalization Scope

This directory formalizes the numerical analysis results of `arXiv:2609.05939` (`main.tex`) strictly inside `namespace Papers.arxiv_2609_05939`, built on `Mathlib` and the reusable periodic finite-difference foundation `PaperLib.NumericalAnalysis.FiniteDifference.PeriodicGridExt`. Every declaration is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, hypotheses for cited theorems, or `sorry`s.

Two source statement discrepancies were identified and verified with formal counterexamples in `Papers/arxiv_2609_05939/ConcreteModels.lean` alongside adjusted formulations (see `## Formalization Notes` for full details):
- **Positivity**: `Papers.arxiv_2609_05939.positivity_strict_counterexample` refutes strict positivity $u_{\mathbf{j}}^{n+1} > 0$ under the non-strict CFL inequality (`PositivityCfl`). We formalize nonnegativity verbatim (`scheme_u_nonneg`) and strict positivity under the strict inequality `StrictPositivityCfl` (`scheme_u_pos`).
- **Discrete energy stability**: `Papers.arxiv_2609_05939.energy_stability_cfl_counterexample` refutes Eq. (3.23) in $d = 3$ under the printed fifth CFL branch $4\sqrt{d\gamma}\,\Delta t/\Delta x \le 1 - \theta$ (`CflCondition`). We formalize the dimension-repaired CFL condition (`RepairedCflCondition`, $4 d \sqrt{\gamma}\,\Delta t/\Delta x \le 1 - \theta$) for all $d \ge 1$ (`discrete_energy_stability_repaired`), as well as the verbatim 1D theorem under `CflCondition` (`discrete_energy_stability_1d`).

In Section 4 (`main.tex:1561–1686`), the analytical regularized mobility (`regMobility`) and 1D test initial profiles (`u0First`–`u0Fourth`) are verified, while the empirical PDE simulation runs and comparison plots (`Figures/*.jpg`) are experimental benchmarks outside the theorem-proving scope.

---

## Module Structure

- `Papers/arxiv_2609_05939/Defs.lean` — `ModelParams`, `AssumptionA`, `GridState`, `SchemeParams`, `PredictorStep`, `CorrectorStep`, `ImexStep`, `localEnergy`, `discreteEnergy`, `CflCondition`, `RepairedCflCondition`, `WellPreparedDiscreteFamily`, and `WellPreparedFamily`.
- `Papers/arxiv_2609_05939/Existence.lean` — Lemma 3.2 (`main.tex:850–929`, homogeneous kernel triviality and unique predictor/corrector solvability).
- `Papers/arxiv_2609_05939/Solvability.lean` — Section 3.4 (`main.tex:1447–1557`, $w^*$ elimination via $L_w$, positive definiteness of $L_w, L_w^{-1}, A_{\psi^*}, A_{\mathbf{q}^*}$, and the reduced coupled $(\psi^*, \mathbf{q}^*)$ system).
- `Papers/arxiv_2609_05939/CombinedScheme.lean` — combined IMEX equations (Eq. (3.15a)–(3.15e) / combined form), finite-difference bounds, Lipschitz bounds from `AssumptionA`, `SchemeParams.withEps`, and `AsymptoticExpansion`.
- `Papers/arxiv_2609_05939/AsymptoticLimits.lean` — formal relaxation-limit equations (Eq. (3.15a)–(3.18), `main.tex:981–1020`) and $\psi^*, w^*$ eliminations.
- `Papers/arxiv_2609_05939/AsymptoticFlux.lean` — weighted SBP coercivity, invertibility (`apFluxEquiv`), and $\mathcal{O}(\Delta x) + \mathcal{O}(\epsilon)$ flux consistency.
- `Papers/arxiv_2609_05939/AsymptoticPreserving.lean` — intermediate-state expansion recovery (`apUstar0`, `asymptoticExpansion_star`), discrete gradient defect propagation, and Theorem 3.3 (`asymptotic_preserving_property`).
- `Papers/arxiv_2609_05939/LocalEnergy.lean` — Taylor remainder formula for $W$ and Lemma 3.5 (`local_energy_id`, `main.tex:1080–1190`).
- `Papers/arxiv_2609_05939/EnergyStability.lean` — five remainder non-positivity bounds (`remainderU`–`remainderP`) and Theorem 3.4 (`discrete_energy_stability_repaired`, `discrete_energy_stability_1d`).
- `Papers/arxiv_2609_05939/Positivity.lean` — Lemma 3.6 (`scheme_u_nonneg`, `scheme_u_pos`, `main.tex:1324–1438`).
- `Papers/arxiv_2609_05939/ConcreteModels.lean` — discrepancy counterexamples (`positivity_strict_counterexample`, `energy_stability_cfl_counterexample`), joint nonlinear and AP witnesses (`joint_stability_positivity_witness`, `asymptotic_preserving_witness`, `asymptotic_preserving_property_witness`), and Section 4 profile checks.
- Reusable foundation: `PaperLib/NumericalAnalysis/FiniteDifference/PeriodicGridExt.lean` (`PeriodicDiffGrid`, `gradFwd`, `divBwd`, `laplacian`, `vecLaplacian`, discrete inner products/norms, summation by parts, and inverse estimates).

---

## Mapping of Source Results

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2609_05939` / `NumericalAnalysis`) | Status |
|:--- |:--- |:--- |
| Assumption 1 (`main.tex:584–591`), Definition 3.1 (`main.tex:829–847`) | `AssumptionA`, `WellPreparedDiscreteFamily`, `WellPreparedFamily` | Formalized (`Defs.lean`) |
| Lemma 2.1 (`main.tex:684–710`) | `discreteInner_gradFwd_eq_neg_divBwd`, `discreteInner_divBwd_eq_neg_gradFwd`, `discreteInner_laplacian_self`, `discreteVecInner_laplacian_self` | Formalized (`PeriodicGridExt.lean`) |
| Lemma 2.2 (`main.tex:725–768`), Eq. (2.1) (`main.tex:712–716`) | `discreteNormSq_divBwd_le`, `discreteNormSq_laplacian_le`, `discreteVecNormSq_laplacian_le` | Formalized (`PeriodicGridExt.lean`) |
| Eq. (3.1a)–(3.2e) (`main.tex:778–821`), Eq. (3.21) (`main.tex:1044–1049`) | `PredictorStep`, `CorrectorStep`, `ImexStep`, `localEnergy`, `discreteEnergy` | Formalized (`Defs.lean`) |
| Lemma 3.2 (`main.tex:850–929`) | `HomogeneousPredictorStep`, `predictorStep_existsUnique`, `imexStep_existsUnique`, `imexStep_next_existsUnique` | Formalized (`Existence.lean`) |
| Theorem 3.3 (`main.tex:936–1040`) | `CombinedImexStep`, `AsymptoticExpansion`, `apUstar0`, `asymptoticExpansion_star`, `limit_scheme_*`, `apFluxEquiv`, `limit_flux_consistency_O_dx_eps`, `limit_p_sub_grad_u_*`, `asymptotic_preserving_property` | Formalized (`CombinedScheme`, `AsymptoticLimits`, `AsymptoticFlux`, `AsymptoticPreserving`) |
| Lemma 3.5 (`main.tex:1080–1190`) | `exists_potential_taylor_uMid`, `localRemainder`, `local_energy_id` | Formalized (`LocalEnergy.lean`) |
| Theorem 3.4 (`main.tex:1052–1078`) | `remainderU`–`remainderP`, `discrete_energy_stability_repaired`, `discrete_energy_stability_1d`, `energy_stability_cfl_counterexample` | Repaired for $d \ge 1$; verbatim for $d = 1$; $d = 3$ counterexample in `## Formalization Notes` |
| Lemma 3.6 (`main.tex:1324–1438`) | `PositivityCfl`, `StrictPositivityCfl`, `scheme_u_nonneg`, `scheme_u_pos`, `positivity_strict_counterexample` | Repaired (`≥ 0` under `PositivityCfl`; `> 0` under `StrictPositivityCfl`); counterexample in `## Formalization Notes` |
| Section 3.4 (`main.tex:1447–1557`) | `L_w_posDef`, `L_w_inv_posDef`, `wstar_recovery`, `A_psi_posDef`, `A_q_posDef`, `predictorStep_iff_coupledSystem`, `coupledSystem_existsUnique` | Formalized (`Solvability.lean`) |
| Section 4 (`main.tex:1561–1686`) initial profiles & mobility | `regMobility_pos`, `regMobility_le`, `u0First_*`–`u0Fourth_*` | Analytic profiles verified (`ConcreteModels.lean`) |
