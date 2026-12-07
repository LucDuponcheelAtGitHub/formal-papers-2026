# Continuous Data Assimilation in Steady Navier–Stokes Equations with Unknown Viscosity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Leo G. Rebholz, Jorge Reyes, and Jared P. Whitehead, *Continuous data assimilation in steady Navier-Stokes equations with unknown viscosity: robust and efficient solvers and fast parameter recovery* (`arXiv:2609.02862`, `main2.tex`).

## Source & Attribution

- **Title**: *Continuous data assimilation in steady Navier-Stokes equations with unknown viscosity: robust and efficient solvers and fast parameter recovery*
- **Author(s)**: Leo G. Rebholz, Jorge Reyes, Jared P. Whitehead
- **Copyright**: Copyright © 2026 Leo G. Rebholz, Jorge Reyes, Jared P. Whitehead (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.02862 (`arXiv:2609.02862v1`, v1); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized results**: Covers all analytical definitions, lemmas, theorems, and algorithmic recurrences in Sections 2–5 as well as the conforming divergence-free finite-element subspace inheritance (`V_h ⊂ V`) in Section 6 (`main2.tex:720`), together with an explicit non-degenerate 3-dimensional domain instantiation (`concrete_instantiation_jointly_valid`) confirming joint satisfiability of all hypotheses. All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Scope boundary**: The empirical finite-element simulation tables and streamline figures in Section 6 (2D driven cavity, 3D driven cavity, 2D channel expansion, ADAM parameter sweep, and noisy-data tables) are numerical benchmarks rather than mathematical theorems and are not formalized.
- **Formalization notes**: Minor constant and exponent discrepancies identified in `main2.tex` during formalization—together with compiling counterexamples and sharp repaired theorems—are documented in [Formalization Notes](#formalization-notes).

## Module Map

| File | Namespace | Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2609_02862.lean`](Papers/arxiv_2609_02862/) | `Papers.arxiv_2609_02862` | Root umbrella module re-exporting all submodules |
| [`Framework.lean`](Papers/arxiv_2609_02862/Framework.lean) | `Papers.arxiv_2609_02862` | Section 2 functional setting (`HasPoincareEmbedding`, `IsNavierStokesConvection`, `IsCdaInterpolant`), sharp CDA coercivity (`cdaCoercivityConst`, `cda_coercivity_lower_bound`), weighted `H^1` norm (`cdaStarNorm`), Lemma 2.2 (`nse_apriori_bound`, `nse_unique_of_small_data`, `nse_exists_weak_solution`), and Section 6 conforming subspace inheritance (`Submodule.*`) |
| [`CdaWellPosedness.lean`](Papers/arxiv_2609_02862/CdaWellPosedness.lean) | `Papers.arxiv_2609_02862` | Section 3 CDA-NSE formulation (`IsCdaNavierStokesSolution`), Lemma 3.1 (`cda_nse_energy_bound`, `cda_nse_stability`), Theorem 3.1 (`cda_nse_existence`, `cda_nse_uniqueness`, `cda_nse_perturbation_bound`, `cda_nse_continuous_dependence`, `cda_nse_lipschitz_viscosity`), and Theorem 3.2 (`cda_nse_consistency_error`, `cda_nse_consistency_rel_error`, `cda_nse_consistency_error_of_three_halves`) |
| [`PicardNewtonSolver.lean`](Papers/arxiv_2609_02862/PicardNewtonSolver.lean) | `Papers.arxiv_2609_02862` | Section 4 CDA-Picard and CDA-Newton iterations (`IsCdaPicardStep`, `IsCdaNewtonStep`), Lax–Milgram unique solvability (`existsUnique_cdaPicardStep`, `existsUnique_cdaNewtonStep`), Lemma 4.1 (`cda_picard_stability`, `norm_le_cdaPicardBound`), Lemma 4.2 (`cda_newton_picard_diff`), and Theorem 4.1 (`cda_picard_newton_convergence`, `cda_picard_newton_quadratic_decay`) |
| [`ParameterRecovery.lean`](Papers/arxiv_2609_02862/ParameterRecovery.lean) | `Papers.arxiv_2609_02862` | Section 5 recovery objective (`cdaObjective`), linear sensitivity equation (`IsCdaSensitivitySolution`, `existsUnique_cdaSensitivitySolution`), branch and objective differentiability (`hasDerivAt_cdaSolution_and_objective`), double-root quadratic expansion (`cdaObjective_double_root_expansion`), Algorithm 5.1 (`modifiedNewtonViscosityStep`, `modifiedNewtonIterate`, `modifiedNewton_quadratic_convergence`), and 3D joint satisfiability (`concrete_instantiation_jointly_valid`) |

## Formalization Notes

During the formalization of Leo G. Rebholz, Jorge Reyes, and Jared P. Whitehead, *Continuous data assimilation in steady Navier-Stokes equations with unknown viscosity: robust and efficient solvers and fast parameter recovery* (`arXiv:2609.02862`, `main2.tex`), the following minor constant and exponent discrepancies were identified and resolved:

1. **Factor of `1/2` in the CDA coercivity constant (`main2.tex:200-204`, equation (2.11))**
   - **Preprint statement**: States $\frac{\nu}{2} \|\nabla \phi\|^2 + \lambda \|\phi\|^2 \le \nu \|\nabla \phi\|^2 + \mu \|I_H \phi\|^2$ with $\lambda = \min\{\mu, \frac{\nu}{2 C_I^2 H^2}\}$.
   - **Discrepancy**: Expanding $\|\phi\|^2 = \|(\phi - I_H \phi) + I_H \phi\|^2 \le 2 \|\phi - I_H \phi\|^2 + 2 \|I_H \phi\|^2 \le 2 C_I^2 H^2 \|\nabla \phi\|^2 + 2 \|I_H \phi\|^2$ introduces a factor of $2$, requiring $2 \lambda C_I^2 H^2 \le \frac{\nu}{2}$ and $2 \lambda \le \mu$, i.e., $\lambda = \min\{\frac{\mu}{2}, \frac{\nu}{4 C_I^2 H^2}\}$.
   - **Formal verification**: [`cda_coercivity_unhalved_false`](Papers/arxiv_2609_02862/Framework.lean#L237) gives an explicit counterexample (`V = H = ℝ`, `ι φ = 2 φ`, `I_H x = x / 2`, `C_I = H = 1`, `ν = 2`, `μ = 1`, `φ = 1/2`), and [`cda_coercivity_lower_bound`](Papers/arxiv_2609_02862/Framework.lean#L192) proves the sharp bound using [`cdaCoercivityConst`](Papers/arxiv_2609_02862/Framework.lean#L162).

2. **Spurious `√2` factor in the CDA-NSE uniqueness resolution bound (`main2.tex:257`, Theorem 3.1)**
   - **Preprint statement**: States $H \le \frac{\sqrt{2}\hat{\nu}^2}{\sqrt{27} C_I M^2 C_v^2}$ and $\mu \ge \frac{\hat{\nu}}{2 C_I^2 H^2}$.
   - **Discrepancy**: Using the sharp coercivity constant $\lambda = \frac{\hat{\nu}}{4 C_I^2 H^2}$ (for $\mu \ge \frac{\hat{\nu}}{2 C_I^2 H^2}$) in $\frac{27}{4} M^4 C_v^4 \hat{\nu}^{-3} \le \lambda$ yields $H \le \frac{\hat{\nu}^2}{\sqrt{27} C_I M^2 C_v^2}$ without the $\sqrt{2}$ factor.
   - **Formal verification**: [`cda_nse_uniqueness_threshold_unhalved_false`](Papers/arxiv_2609_02862/CdaWellPosedness.lean#L1065) exhibits parameters satisfying the preprint's $H$ bound where $\lambda < \frac{27}{4} M^4 C_v^4 \hat{\nu}^{-3}$, and [`cda_nse_uniqueness`](Papers/arxiv_2609_02862/CdaWellPosedness.lean#L614) proves uniqueness under the sharp threshold.

3. **Viscosity-ratio exponent and `L^2` constant in consistency error (`main2.tex:294, 299`, Theorem 3.2)**
   - **Preprint statement**: States $H < (46 C_I \nu^{3/2} \hat{\nu}^{-3/2} \alpha_0^2)^{-1}$ and $\|u - v\| \le \sqrt{2} C_I H \frac{|\hat{\nu} - \nu|}{\hat{\nu}\nu} \|f\|_{-1}$.
   - **Discrepancy**: In the proof (`main2.tex:321-325`), absorbing $54 \hat{\nu}^{-3} \nu^4 \alpha_0^4$ into $\lambda / 2 = \frac{\hat{\nu}}{8 C_I^2 H^2}$ requires $432 C_I^2 \nu^4 \hat{\nu}^{-4} \alpha_0^4 H^2 \le 1$, which scales as $\nu^2 \hat{\nu}^{-2}$ (with $12\sqrt{3} < 46$) rather than $\nu^{3/2} \hat{\nu}^{-3/2}$ when $\nu > \hat{\nu}$. Moreover, $\lambda / 2 = \frac{\hat{\nu}}{8 C_I^2 H^2}$ yields the `L^2` constant $2\sqrt{2}$ rather than $\sqrt{2}$.
   - **Formal verification**: [`cda_nse_consistency_exponent_counterexample`](Papers/arxiv_2609_02862/CdaWellPosedness.lean#L1092) witnesses the exponent gap for $\nu > \hat{\nu}$; [`cda_nse_consistency_error`](Papers/arxiv_2609_02862/CdaWellPosedness.lean#L862) establishes the corrected bounds, and [`cda_nse_consistency_error_of_three_halves`](Papers/arxiv_2609_02862/CdaWellPosedness.lean#L1026) recovers the $\nu^{3/2}\hat{\nu}^{-3/2}$ hypothesis when $\nu \le \hat{\nu}$.

4. **Viscosity scaling, missing `M` factor, and standing nudging condition in CDA-Picard + CDA-Newton convergence (`main2.tex:461, 557, 568, 603, 618, 623-626`, Theorem 4.1)**
   - **Preprint statement**: Assumes $H < \frac{\hat{\nu}^{1/2}}{16 \alpha^2 C_I}$ and writes $\le 32 M^2 C_I H \alpha^2 \hat{\nu}^{-2} \|e_k\|_*^2 (4 \alpha^2 \|\nabla e_k\|^2 + 128 C_I H \hat{\nu}^{-2} \alpha^4 \|e_k\|_*^4) \le 512 M^2 C_I H \alpha^4 \hat{\nu}^{-3} \|e_k\|_*^4 + 4096 M^2 C_I^2 H^2 \alpha^6 \hat{\nu}^{-4} \|e_k\|_*^6$.
   - **Discrepancy**:
     1. In equation (4.25) (`main2.tex:557`), applying Young's inequality to $2\alpha^2 \hat{\nu} \|\nabla e_{k+1}\| \|e_{k+1}\|$ with $\frac{\lambda}{2}\|e_{k+1}\|^2$ gives $2\alpha^4 \lambda^{-1} \hat{\nu}^2 \|\nabla e_{k+1}\|^2$ (one extra factor of $\hat{\nu}$), yielding $8\alpha^4 C_I^2 H^2 \hat{\nu}$ in `main2.tex:568`; when $\hat{\nu} > 1$, absorbing this into $\frac{\hat{\nu}}{8}\|\nabla e_{k+1}\|^2$ requires $H < \frac{1}{16\alpha^2 C_I}$.
     2. Absorbing $(\frac{\hat{\nu}}{16} \|\nabla e_{k+1}\|^2 + \frac{\lambda}{2} \|e_{k+1}\|^2)$ into $\|e_{k+1}\|_*^2 = \frac{\hat{\nu}}{4}\|\nabla e_{k+1}\|^2 + \lambda\|e_{k+1}\|^2$ scales the right-hand side by $4$ instead of $2$ (leading constant $64$ instead of $32$, and $1024$ instead of $512$).
     3. In equation (4.30) (`main2.tex:603`), the trilinear continuity constant $M$ from Lemma 2.1 is omitted and factors of $\hat{\nu}^{-1}$ are dropped when converting between $\|\nabla \cdot\|^2$ and $\hat{\nu}^{-1}\|\cdot\|_*^2$, giving $512 M^2 C_I H \hat{\nu}^{-4} \alpha^4 \|e_k\|_*^4$ in place of `main2.tex:618` and $1024 M^2 C_I H \alpha^4 \hat{\nu}^{-3} \|e_k\|_*^4 + 32768 M^4 C_I^2 H^2 \alpha^6 \hat{\nu}^{-6} \|e_k\|_*^6$ in equation (4.14).
     4. In addition, `cda_picard_newton_convergence` makes explicit the standing nudging condition $\mu \ge \frac{\hat{\nu}}{2 C_I^2 H^2}$ used in the paper's proof to identify $\lambda$ with the mesh-dependent branch.
   - **Formal verification**: [`cda_picard_newton_unscaled_mesh_counterexample`](Papers/arxiv_2609_02862/PicardNewtonSolver.lean#L1138) witnesses the $\hat{\nu} > 1$ mesh threshold discrepancy, and [`cda_picard_newton_convergence`](Papers/arxiv_2609_02862/PicardNewtonSolver.lean#L938) proves the corrected quadratic recurrence.

5. **Factor of `1/2` and sign in the double-root coefficient of `E(\hat{\nu})` (`main2.tex:656-665`, equation (5.1))**
   - **Preprint statement**: Writes $\|I_H e\|^2 = C (\hat{\nu} - \nu)^2$ with $C = \mu^{-1}(\hat{\nu} \|\nabla w\|^2 - (\nabla u, \nabla w) + b(w, u, w))$ and then states $E(\hat{\nu}) := \frac{1}{2} \|I_H e(\hat{\nu})\|^2 = C (\hat{\nu} - \nu)^2$.
   - **Discrepancy**: Moving the first three terms of `main2.tex:656` to the right-hand side flips their signs and multiplying $\|I_H e\|^2$ by $\frac{1}{2}$ halves the coefficient to $(2\mu)^{-1}(-\hat{\nu}\|\nabla w\|^2 + (\nabla u, \nabla w) - b(w, u, w))$.
   - **Formal verification**: [`cdaObjective_half_factor_counterexample`](Papers/arxiv_2609_02862/ParameterRecovery.lean#L1190) exhibits a genuine 3D steady NSE / CDA-NSE solution witness on `ConcreteVelocity` (`ν = 1`, `ν_hat = 1 / 2`, `μ = 64`, `u = e₀ / 32`, `v = (65 / 2064) • e₀`, `w = (1 / 2064) • e₀`, `f = toDual u`, satisfying both `IsWeakNavierStokesSolution` and `IsCdaNavierStokesSolution` as well as `u - v = (ν_hat - ν) • w`) on which [`cdaObjective_double_root_expansion`](Papers/arxiv_2609_02862/ParameterRecovery.lean#L546) holds while both the preprint formula and the sign-corrected unhalved expression fail.
