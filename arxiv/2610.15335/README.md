# Formalization of `arXiv:2610.15335v2`: *Convergence of Cyclic Steepest Descent for Quadratics with Two Distinct Eigenvalues*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Convergence of Cyclic Steepest Descent for Quadratics with Two Distinct Eigenvalues*
- **Author(s)**: Yu Li, Qihang Wang
- **Copyright**: Copyright © 2026 Yu Li, Qihang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15335 (`arXiv:2610.15335v2`, submitted 2026-10-15, updated 2026-10-19; `arXiv math.OC (2026)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2610_15335.lean` and `Papers/arxiv_2610_15335/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

This directory formalizes the compiled content of `arXiv:2610.15335v2` (`main.tex` and `sharp-rates.tex`) in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses.

All declarations live under `namespace Papers.arxiv_2610_15335` and operate on genuine finite-dimensional Euclidean $\ell_2$ spaces `EuclideanSpace ℝ ι` (`[Fintype ι] [DecidableEq ι]`), directly reusing the strictly convex quadratic objective (`Optimization.quadSteepestObj`), gradient (`Optimization.quadGrad`), unique minimizer (`Optimization.quadMinimizer`), error (`Optimization.quadError`), exact Cauchy stepsize (`Optimization.quadExactStepsize`), cyclic steepest descent trajectory (`Optimization.cyclicSteepestDescent`, `Optimization.csdGrad`, `Optimization.csdError`, `Optimization.csdStepsize`), Ortega–Rheinboldt root-convergence rate predicates (`Optimization.rootConvergenceFactor`, `Optimization.ConvergesRSuperlinearlyTo`, `Optimization.ConvergesRLinearlyWithFactor`, `Optimization.ConvergesStrictlyRLinearlyTo`), $Q$-superlinear convergence (`Optimization.ConvergesQSuperlinearlyTo`), and Euclidean Lebesgue measure (`MeasureTheory.volume`):

- **Section 2 — Spectral Block Decomposition & Ratio Dynamics (`SpectralBlocks.lean`)**:
  Orthogonal projector matrices (`IsOrthogonalProjMatrix`), Hilbert-space `Submodule.starProjection` equivalence, two-spectrum Hessian decomposition $A = a P + b Q$ with $0 < a < b$ and nonzero-rank orthogonal projectors (`IsTwoSpectrumDecomp`), equivalence with the spectral characterization $\{ \mu \in \mathbb{R} : \mathrm{HasEigenvalue}(A, \mu) \} = \{a, b\}$ via Lagrange spectral projectors (`lagrangeProjLow`, `lagrangeProjHigh`, `isTwoSpectrumDecomp_of_two_eigenvalues`), cycle-boundary ratio $r_\ell = \|P g_{m\ell}\|_2 / \|Q g_{m\ell}\|_2$ and Rayleigh parameter $\mu_\ell$ (`csdCycleRatio`, `csdCycleRayleigh`), intra-cycle and full-cycle block update laws (`lem_block_update`, Lemma 2.1), persistence of nonzero spectral blocks across all iterations, the exact power-map recurrence $r_{\ell+1} = r_\ell^{1 - 2m}$ (`csdCycleRatio_succ`), and a concrete non-diagonal four-dimensional multiplicity-$(2, 2)$ benchmark (`bench4Hessian`).
- **Section 3 — Exact Convergence Classification & Exceptional Cone (`Classification.lean`)**:
  Exhaustive four-way initial-condition classification for integer cycle lengths $m \ge 2$ (`thm_two_spectrum_classification` and `thm_two_spectrum_classification_of_eigenvalues`, Theorem 3.1): stationarity at $g_0 = 0$, one-step exact termination when $P g_0 = 0$ or $Q g_0 = 0$, constant-stepsize ($\alpha = 2 / (a + b)$) constant-ratio contraction $\|e_{k+1}\|_2 = \frac{b - a}{b + a} \|e_k\|_2$ with strict $R$-linear convergence when $\|P g_0\|_2 = \|Q g_0\|_2 > 0$, and doubly exponential cycle decay together with full-sequence $R$-superlinear convergence when $\|P g_0\|_2 \ne \|Q g_0\|_2$ are both positive; exact identification of nonterminating non-$R$-superlinear initial gradients with the cone $\mathcal{E} = \{ g : \|P g\|_2 = \|Q g\|_2 > 0 \}$ (`exceptionalGradCone`) and proof that $\mathcal{E}$ as well as the corresponding sets of exceptional initial errors and initial points have Lebesgue measure zero (`volume_exceptionalGradCone_eq_zero`, `volume_exceptionalErrorSet_eq_zero`, `volume_nonRSuperlinearInitSet_eq_zero`, `ae_convergesRSuperlinearlyTo`); the $m = 1$ ordinary exact-line-search steepest-descent contrast (Remark 3.2, `convergesRLinearlyWithFactor_one_of_mixed`, `not_convergesRSuperlinearlyTo_one_of_mixed`); and concrete four-dimensional multiplicity-$(2, 2)$ non-diagonal verification across all regimes (`bench4_classification_witness`).
- **Section 4 — Sharp Fixed-Cycle Phase Asymptotics (`SharpRates.lean`)**:
  Exact intra-cycle maximum-block logarithmic identity (`log_max_proj_csdGrad_cycle_offset`) and telescoping cycle sum (`csdMaxBlockLog_eq_sum`), phase-dependent logarithmic error decay $\lim_{\ell \to \infty} (-\log \|e_{m\ell + i}\|_2) / (2m - 1)^\ell$ for $i = 0$ and $1 \le i < m$ (`tendsto_phase_neg_log_csdError_div`), exact per-update doubly exponential exponent $\lim_{k \to \infty} \log(-\log \|e_k\|_2) / k = \log(2m - 1) / m$ (`tendsto_log_neg_log_csdError_div`), subsequence error-ratio limit $\|e_{m\ell + 2}\|_2 / \|e_{m\ell + 1}\|_2 \to (b - a) / a > 0$ along alternating cycle parities (`exists_parity_tendsto_csdError_ratio`) and consequent failure of $Q$-superlinear convergence (`not_convergesQSuperlinearlyTo_csdError`, `not_convergesQSuperlinearlyTo_cyclicSteepestDescent`, `prop_sharp_phase_decay`, Proposition 4.1), attainment and unimprovability of the critical doubly exponential exponent $\log(2m - 1)$ (`eventually_norm_csdError_le_doublyExp`, `eventually_doublyExp_lt_norm_csdError`, Remark 4.2), strict decrease of $t \mapsto \log(2t - 1) / t$ on $[3, \infty)$ and unique maximization among integers $m \ge 2$ at $m = 2$ (Remark 4.3, `strictAntiOn_csdPerUpdateExponent`, `csdPerUpdateExponent_lt_two_of_ge_three`), and four-dimensional multiplicity-$(2, 2)$ benchmark instantiation (`bench4_sharp_phase_asymptotics`).

## Module Mapping

| Source Section (`arXiv:2610.15335v2`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| `main.tex` §1–§2 (Eqs. (1)–(7), Lemma 2.1) and §3 (Eqs. (9)–(10)) | Orthogonal projectors, two-spectrum decomposition & spectral theorem bridge, Rayleigh stepsize, Lemma 2.1 block update, persistence of nonzero blocks, $r_{\ell+1} = r_\ell^{1-2m}$ recurrence, 4D non-diagonal carrier | [`SpectralBlocks.lean`](Papers/arxiv_2610_15335/SpectralBlocks.lean) |
| `main.tex` §3 (Theorem 3.1, Eqs. (8), (11)–(13), Remark 3.2) | Theorem 3.1 exhaustive four-regime classification, doubly exponential cycle bound, exceptional cone $\mathcal{E}$ & Lebesgue measure zero, $m = 1$ exact two-step $R$-linear rate, 4D benchmark | [`Classification.lean`](Papers/arxiv_2610_15335/Classification.lean) |
| `sharp-rates.tex` §4 (Proposition 4.1, Eqs. (14)–(17), Remarks 4.2–4.3) | Proposition 4.1 phase-dependent logarithmic decay, per-update exponent $\log(2m - 1) / m$, subsequence ratio $(b - a) / a$ & failure of $Q$-superlinear convergence, Gu critical exponent attainment, $m = 2$ optimality, 4D benchmark | [`SharpRates.lean`](Papers/arxiv_2610_15335/SharpRates.lean) |
| Umbrella re-export | Re-exports `SpectralBlocks`, `Classification`, and `SharpRates` under `namespace Papers.arxiv_2610_15335` | [`Papers/arxiv_2610_15335.lean`](Papers/arxiv_2610_15335/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2610_15335'
lake exe module-system 'Papers.arxiv_2610_15335'
```
