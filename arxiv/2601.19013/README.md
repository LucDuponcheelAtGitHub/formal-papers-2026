# Adaptive Accelerated Gradient Descent Methods for Convex Optimization (`arXiv:2601.19013v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zeyi Xu and Long Chen, *Adaptive Accelerated Gradient Descent Methods for
Convex Optimization* (`arXiv:2601.19013v2`, 2026-02-08, updated 2026-02-10).

## Formalization Notes

The notes below record statement discrepancies and formalization safeguards identified in the
compiled LaTeX source of Zeyi Xu and Long Chen, *Adaptive Accelerated Gradient Descent Methods for
Convex Optimization* (`arXiv:2601.19013v2`, `A2GDiclr_2026.tex`). Each statement discrepancy is
accompanied by a compiling counterexample on a genuine `EuclideanSpace ℝ (Fin 1)` objective
satisfying all standing hypotheses of the paper, together with the amended statement proved under
standard Lean axioms.

### 1. Coefficient of `D_f(x^*, x_{k+1})` in Lemma 3.1

- **Compiled location**: `section_HNAG.tex`, lines 37–48 (Lemma 3.1, term `(III)` at line 45) vs.
  `appendix_AGD_identity.tex`, lines 45–57 (Lemma 4.3, term `(III)` at line 54).
- **Note**: In `section_HNAG.tex:45`, term `(III)` is stated as
  `(\alpha_k \mu_k / 2)(\|x_{k+1} - x^*\|^2 - (1/\mu_k) D_f(x^*, x_{k+1}) - (1 + \alpha_k)\|x_{k+1} - y_{k+1}\|^2)`,
  which expands the Bregman term to `-(\alpha_k / 2) D_f(x^*, x_{k+1})`. The Appendix B restatement
  and derivation (`appendix_AGD_identity.tex:54,69`) instead have `-(2/\mu_k) D_f(x^*, x_{k+1})`,
  expanding to `-\alpha_k D_f(x^*, x_{k+1})`.
- **Counterexample witness**: `Papers.arxiv_2601_19013.lemma31_missing_two_counterexample`
  (`Papers/arxiv_2601_19013/AcceleratedIdentity.lean`). On `EuclideanSpace ℝ (Fin 1)` with
  `f(x) = (1/2)‖x‖^2`, `x^* = 0`, `\alpha_k = L_k = \mu_k = 1`, and `x_0 = y_0 = e_0`, `f` is
  `1`-strongly convex, `1`-smooth, and minimized at `0`, yet omitting the factor of `2` produces a
  nonzero discrepancy `rhsMissingTwo - lhs = 1/16`.
- **Formalized statement**: `hnag_discrete_lyapunov_identity` and
  `hnag_discrete_lyapunov_identity_sqrt` (`AcceleratedIdentity.lean`) prove the Appendix B identity
  (Lemma 4.3) with `-(2/\mu_k) D_f(x^*, x_{k+1})`.

### 2. Initial Lyapunov parameter in Lemma 4.4 (Appendix B single-inner-stage lemma)

- **Compiled location**: `appendix_AGD_identity.tex`, lines 108–122 (Lemma 4.4).
- **Note**: The lemma states
  `\mathcal{E}(z_k; \varepsilon) \le (1 + \sqrt{\varepsilon / (r L)})^{-k} \mathcal{E}(z_0; \varepsilon) + (\varepsilon / 2) R^2`
  for iterates of Algorithm 1 within an inner stage at floor `\varepsilon`. However, Algorithm 1
  allows initial parameter `\mu_0 > \varepsilon` (reducing `\mu_k` monotonically toward `\varepsilon`),
  so the Lyapunov recursion begins at `\mathcal{E}(z_0; \mu_0)` rather than
  `\mathcal{E}(z_0; \varepsilon)`.
- **Counterexample witness**:
  `Papers.arxiv_2601_19013.lem_single_inner_iter_mu0_gt_eps_counterexample`
  (`Papers/arxiv_2601_19013/ErrataWitnesses.lean`). On `EuclideanSpace ℝ (Fin 1)` with
  `f(x) = (1/2)‖x‖^2`, `x^* = 0`, `L = L_0 = 100`, `r = 3`, `l = 50`, `\varepsilon = 1/10000`,
  `\mu_0 = 1`, `R = 1`, `x_0 = 0`, and `y_0 = 10 e_0`, all standing hypotheses hold (including
  `\|x_k - x^*\| \le R`, `l \in (\varepsilon, L)`, `l \le L_0 \le r L`, and `p_0 \le 0` for both
  `R_0^2 = (1 - \varepsilon/\mu_0) R^2` and `R_0^2 = R^2`), yet
  `\mathcal{E}(z_1; \varepsilon) = 101/242` strictly exceeds
  `(1 + \sqrt{\varepsilon / (r L)})^{-1} \mathcal{E}(z_0; \varepsilon) + (\varepsilon / 2) R^2 \le 101/20000`.
- **Formalized statement**: `a2gd_single_inner_iter_conv` (`SmoothA2GD.lean`) and
  `compA2gd_single_inner_iter_conv` (`CompositeA2GD.lean`) prove the bound with
  `\mathcal{E}(z_0; \mu_0)` on the right-hand side (without needing an auxiliary lower bound
  `l \in (\varepsilon, L)`), while `a2gd_single_inner_iter_conv_fixed_mu` and
  `compA2gd_single_inner_iter_conv_fixed_mu` recover the exact `\mathcal{E}(z_0; \varepsilon)` bound
  when `\mu_0 = \varepsilon`.

### 3. Unclamped negative effective squared radius `R_k^2` when `0 < \mu_k < \mu`

- **Compiled location**: `section_HNAG.tex`, lines 163–167, and `appendix_AGD_identity.tex`,
  lines 183–187.
- **Note**: The effective squared radius is defined as `R_k^2 := (1 - \mu / \mu_k) R^2` to
  combine `D_f(x^*, x_{k+1}) \ge (\mu/2)\|x_{k+1} - x^*\|^2` with `\|x_{k+1} - x^*\|^2 \le R^2`.
  When `0 < \mu_k < \mu`, the coefficient `1 - \mu/\mu_k` is strictly negative, so the upper bound
  `\|x_{k+1} - x^*\|^2 \le R^2` reverses sign and no longer implies
  `(1 - \mu/\mu_k)\|x_{k+1} - x^*\|^2 \le (1 - \mu/\mu_k) R^2`. (In `appendix_AGD_identity.tex:187`,
  the sign of `\mu_k \ge \mu` for `R_k^2 \le 0` is also inverted relative to `\mu_k \le \mu`.)
- **Counterexample witness**:
  `Papers.arxiv_2601_19013.unclamped_effective_radius_counterexample`
  (`Papers/arxiv_2601_19013/ErrataWitnesses.lean`). On `EuclideanSpace ℝ (Fin 1)` with
  `f(x) = (1/2)‖x‖^2`, `\mu = L = R = L_k = 1`, `\mu_k = 1/2 < \mu`, and `x_0 = y_0 = 0`, the
  iterates remain stationary (`x_1 = y_1 = 0`), giving
  `(1 + \alpha_k)\mathcal{E}(z_1; \mu_k) - \mathcal{E}(z_0; \mu_k) = 0`, whereas the unclamped
  perturbation sum satisfies `b_k^{(1)} + b_k^{(2)} = -\alpha_k / 4 < 0`, strictly violating the
  one-step perturbed Lyapunov inequality.
- **Formalized statement**: The strongly convex one-step bounds `hnagLyapunov_step_strongConvex_le`
  (`SmoothA2GD.lean`) and `compositeLyapunov_step_strongConvex_le` (`CompositeA2GD.lean`) clamp the
  effective squared radius to `max (1 - \mu / \mu_k) 0 * R^2` (`a2gdRadiusSqPos`,
  `compA2gdRadiusSqPos`), while `hnagLyapunov_step_strongConvex_of_eps_le` and
  `compositeLyapunov_step_strongConvex_of_eps_le` show that the floor-based radius
  `(1 - \varepsilon / \mu_k) R^2` is valid once `\varepsilon \le \mu` and `\varepsilon \le \mu_k`.

### 4. Normalization, stage budgets, and initial floor in Theorem 3.2 and Theorem 4.7

- **Compiled location**: `section_HNAG.tex`, lines 288–300 (Theorem 3.2) and
  `appendix_AGD_identity.tex`, lines 356–376 (Theorem 4.7).
- **Note**: Both part-1 theorems assert
  `\mathcal{E}_{k_s} / \mathcal{E}_0 \le (R^2 + 1) / (C k_s + \varepsilon_0^{-1/2})^2`
  without requiring `s \ge 1`, a normalization `\mathcal{E}_0 \ge 1` (or the scale-invariant ratio
  `R^2 / \mathcal{E}_0 + 1`), or a lower bound on the initial stage budget `m_0` (Algorithm 1 and
  Algorithm 3 allow any `m \ge 1`, `R > 0`, `\varepsilon_0 > 0`). In part 2 (strongly convex
  multi-stage complexity), the pre-terminal halving argument (`appendix_AGD_identity.tex:187–190`)
  assumes `0 < \mu \le \varepsilon_0` so that the final halved tolerance satisfies
  `\mu/2 < 2^{-s^*} \varepsilon_0 \le \mu`, together with `m_0 \ge (1 + \sqrt{r L / \varepsilon_0})\ln 4`
  for `1/4` contraction across each full-budget pre-terminal stage.
- **Counterexample witnesses** (`Papers/arxiv_2601_19013/ErrataWitnesses.lean`):
  - `Papers.arxiv_2601_19013.thm_conv_convex_s0_counterexample`: for `s = 0` (`k_0 = 0`) on
    `EuclideanSpace ℝ (Fin 1)` with `f(x) = (1/2)‖x‖^2`, `R = 1`, `\varepsilon_0 = 1/4`,
    `\mu_0 = \varepsilon_0`, and `x_0 = y_0 = e_0`, every `C > 0` gives
    `(R^2 + 1) / (C \cdot 0 + \varepsilon_0^{-1/2})^2 = 1/2 < 1 = \mathcal{E}_0 / \mathcal{E}_0`.
  - `Papers.arxiv_2601_19013.thm_conv_convex_small_E0_counterexample`: for `s = 1` (`k_1 = 1`,
    `m_0 = 1`) on `EuclideanSpace ℝ (Fin 1)` with `f(x) = (1/20000)‖x‖^2`,
    `L = R = \varepsilon_0 = L_0 = \mu_0 = 1`, `x_0 = e_0`, and `y_0 = 0`, all standing hypotheses
    hold (including `b_1 \le 0`, `b_2 \le 0`, `p_0 \le 0`), yet both
    `\mathcal{E}(z_1; \mu_0) / \mathcal{E}(z_0; \mu_0)` and
    `\mathcal{E}(z_1; \varepsilon_0 / 2) / \mathcal{E}(z_0; \mu_0)` strictly exceed
    `(R^2 + 1) / (C \cdot 1 + \varepsilon_0^{-1/2})^2` for every `C > 0`.
- **Formalized statement**:
  - `a2gd_convex_sublinear_rate` (`SmoothA2GD.lean`) and `compA2gd_convex_sublinear_rate`
    (`CompositeA2GD.lean`) prove the exact `(R^2 + 1)` bound under `1 \le s`, `1 \le \mathcal{E}_0`,
    and the explicit initial stage-budget condition `m_0 \ge (1 + \sqrt{r L / \varepsilon_0}) \ln(1/q)`.
  - `a2gd_convex_sublinear_rate_general` (`SmoothA2GD.lean`, numerator `R^2 / \mathcal{E}_0 + 1` for
    all `s \ge 1` and `0 < \mathcal{E}_0`) and `compA2gd_convex_sublinear_rate_general` (`CompositeA2GD.lean`,
    numerator `2 R^2 + \mathcal{E}_0 / \varepsilon_0` for all `s \ge 0` and `\mathcal{E}_0 \ge 0`)
    provide scale-invariant bounds without requiring `1 \le \mathcal{E}_0`.
  - `a2gd_strongly_convex_multistage_complexity` (`SmoothA2GD.lean`) and
    `compA2gd_strongly_convex_multistage_complexity` (`CompositeA2GD.lean`) prove the multi-stage
    `O(\sqrt{L/\mu}\ln(M/\mathrm{tol}))` complexity under `0 < \mu \le \varepsilon_0` and
    `m_0 \ge (1 + \sqrt{r L / \varepsilon_0})\ln 4`.

### 5. Executable inner-stage backtracking termination and totalization guards

- **Compiled location**: `section_HNAG.tex`, lines 224–259 (Algorithm 1) and
  `appendix_AGD_identity.tex`, lines 314–354 (Algorithm 3).
- **Formalized helpers**: `a2gdBacktrackIter` / `a2gdInnerStep` (`SmoothA2GD.lean`) and
  `compA2gdBacktrackStep` / `compA2gdInnerStep` (`CompositeA2GD.lean`).
- **Note**: None of the main convergence theorems depend on these executable helpers; they are
  instantiated in the 2D benchmark witnesses. To ensure finite backtracking termination and guard
  Lean's totalized division and fractional power operations:
  - `a2gdBacktrackIter` caps the `b_k^{(2)} > 0` update by `min (cur.2 / 2) (a2gdMuCandidate ...)`
    so `μ_k` cannot converge asymptotically to a fixed point strictly above `ε` in infinitely many
    steps, and `a2gdInnerStep` guards `secantCurvature` (`0 < D_f(s.x, xN) ∧ g xN ≠ g s.x`) and
    `a2gdMuCandidate` (`0 < Rsq - (1 + α)‖xN - yN‖^2`) against zero or nonpositive denominators.
  - `compA2gdBacktrackStep` uses the floor-clamped squared radius
    `compA2gdRadiusSq ε cur.2 R = (1 - ε / cur.2) R^2` (matching Lemma 4.4 so stationary iterates
    at `μ_k = ε` satisfy `b_k^{(2)} ≤ 0` and terminate) together with geometric halving
    `max ε (cur.2 / 2)` when `b_k^{(2)} > 0`, while `compA2gdInnerStep` keeps `(used.1, used.2)`.

## Source & Attribution

- **Title**: *Adaptive Accelerated Gradient Descent Methods for Convex Optimization*
- **Author(s)**: Zeyi Xu, Long Chen
- **Copyright**: Copyright © 2026 Zeyi Xu, Long Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.19013 (`arXiv:2601.19013v2`, dated 2026-02-08, updated 2026-02-10); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all compiled mathematical definitions, lemmas, propositions, algorithms, and theorems from Sections 1–3 and Appendices A–C of `A2GDiclr_2026.tex`:
  - Section 1 Bregman divergence, cocoercivity (Eq. (5)), and Polyak–Łojasiewicz inequalities (Eq. (6)) on real inner product spaces;
  - Section 2 and Appendix A gradient descent Lyapunov analysis (Eq. (13)), Cavalcanti adaptive backtracking (Eq. (14)), Gautschi Lemma 2.1, Theorem 2.2, Remark 2.1 (`section_GD.tex:188–201`), adaptive gradient descent (`Ad-GD`, Algorithm 2) + Proposition 4.1 (Eq. (22)), secant curvature estimates, and Nesterov's quadratic-majorant stopping equivalence;
  - Section 3 and Appendix B continuous-time and discrete-time IMEX Hessian-based Nesterov accelerated gradient (HNAG) Lyapunov identities (Eq. (15), Eq. (16), Eq. (25), Lemma 3.1, Lemma 4.2, Lemma 4.3), single-inner-stage convergence (Lemma 4.4), smooth `A²GD` (Algorithm 1), and multi-stage `O(1/k_s^2)`, `O(\sqrt{1/\mathrm{tol}})`, and `O(\sqrt{L/\mu} \ln(1/\mathrm{tol}))` complexity (Theorem 3.2);
  - Appendix C continuous-time, discrete-time, and Hilbert-space proximal-HNAG composite Lyapunov inequalities (Lemma 4.5 and Lemma 4.6), composite `A²GD` (Algorithm 3), and multi-stage composite convergence (Theorem 4.7);
  - Non-degenerate 2D benchmarks on `EuclideanSpace ℝ (Fin 2)` instantiating the executable `Ad-GD`, smooth strongly convex `A²GD`, smooth purely convex (`μ = 0`) `A²GD`, and nonsmooth composite (`anisoQuad + ‖·‖`) `A²GD` trajectories, plus compiling counterexamples for the statement discrepancies cataloged in `## Formalization Notes`.
- **Non-theorem content outside formal scope**: Section 4 and Appendices D–E consist of empirical numerical experiments, wall-clock execution plots, and ablation studies (no mathematical theorems). Practical monitoring heuristics explicitly omitted from Algorithms 1 and 3—such as accept/reject restarts and warm-up phases—are not formalized as convergence theorems.

## Module Map

All declarations live strictly inside `namespace Papers.arxiv_2601_19013` across seven standalone modules.

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2601_19013/PerturbedDescent.lean` | Section 1 Bregman/PL inequalities (Eq. (5)–(6)), Section 2 GD Lyapunov identity (Eq. (13)), Cavalcanti adaptive backtracking (Eq. (14)), Gautschi Lemma 2.1, Theorem 2.2, Remark 2.1 (`section_GD.tex:188–201`), Appendix A `Ad-GD` (Algorithm 2) + Proposition 4.1 (Eq. (22)), and 2D anisotropic quadratic benchmark `anisoQuad_adGdRun_witness`. |
| `Papers/arxiv_2601_19013/AcceleratedIdentity.lean` | Continuous and discrete IMEX HNAG Lyapunov identities (Eq. (15), Eq. (16), Eq. (25), Lemma 4.2, Lemma 4.3), `lemma31_missing_two_counterexample` for Lemma 3.1, and Appendix C composite continuous, discrete, and proximal HNAG Lyapunov inequalities (Lemma 4.5 and Lemma 4.6). |
| `Papers/arxiv_2601_19013/OuterSchedule.lean` | Carried cumulative perturbation recurrence `cumPerturbFrom`, shifted perturbation-compensated contraction, outer `ε`-halving and `m ← ⌊√2 · m⌋ + 1` stage budgets, `O(1/k_s^2)` and `O(√(1/tol))` sublinear complexity, and `O(√(L/μ) ln(1/tol))` linear complexity. |
| `Papers/arxiv_2601_19013/SmoothA2GD.lean` | Smooth `A²GD` perturbations and adaptive `μ_k` scaling, Appendix B single-inner-stage lemma (Lemma 4.4), Theorem 3.2, executable inner-stage solver `a2gdInnerRun` with provably terminating backtracking, and 2D benchmarks (`anisoQuad_a2gd_witness`, `anisoQuad_a2gd_multistage_witness`, `semiQuad_a2gd_witness`). |
| `Papers/arxiv_2601_19013/CompositeA2GD.lean` | Strong-convexity composite subgradient Bregman bound, composite `A²GD` (Appendix C Algorithm 3), single-stage and multi-stage composite convergence (Theorem 4.7), and executable proximal solver `compA2gdInnerRun`. |
| `Papers/arxiv_2601_19013/CompositeBenchmark.lean` | Non-degenerate 2D nonsmooth composite benchmarks (`compA2gd_nonsmooth_witness`, `compA2gd_nonsmooth_multistage_witness`) on `anisoQuad + ‖·‖` instantiating `compA2gdInnerRun`, linear convergence, and multi-stage complexity. |
| `Papers/arxiv_2601_19013/ErrataWitnesses.lean` | Compiling `EuclideanSpace ℝ (Fin 1)` counterexamples for the statement discrepancies documented in `## Formalization Notes`. |

## Verification

```bash
lake build
lake exe module-system \
  Papers.arxiv_2601_19013.PerturbedDescent \
  Papers.arxiv_2601_19013.AcceleratedIdentity \
  Papers.arxiv_2601_19013.OuterSchedule \
  Papers.arxiv_2601_19013.SmoothA2GD \
  Papers.arxiv_2601_19013.CompositeA2GD \
  Papers.arxiv_2601_19013.CompositeBenchmark \
  Papers.arxiv_2601_19013.ErrataWitnesses
lake exe axioms \
  --module Papers.arxiv_2601_19013.PerturbedDescent \
  --module Papers.arxiv_2601_19013.AcceleratedIdentity \
  --module Papers.arxiv_2601_19013.OuterSchedule \
  --module Papers.arxiv_2601_19013.SmoothA2GD \
  --module Papers.arxiv_2601_19013.CompositeA2GD \
  --module Papers.arxiv_2601_19013.CompositeBenchmark \
  --module Papers.arxiv_2601_19013.ErrataWitnesses
```
