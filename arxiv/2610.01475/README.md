# Dirichlet--Neumann Waveform Relaxation for Heterogeneous Heat Equations: Fully Discrete $\ell^2$ Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following minor sign, indexing, and typographic discrepancies in Philipp Birken and Niklas Kotarsky, *Dirichlet--Neumann waveform relaxation for heterogeneous heat equations: fully discrete $l^2$ analysis* (`arXiv:2610.01475`), were identified and resolved during formalization:

1. **Interface heat-flux sign in `modelProblem.tex` line 81 ((DNWR-FD))**:
   - **Source statement**: The coupled interface flux condition is printed as
     $$-\lambda_2 \frac{u_{2, n_2 + 1}^{n+1, k+1} - u_{2, n_2 - 1}^{n+1, k+1}}{2 \Delta x_2} + \lambda_1 \frac{u_{1, n_1 + 1}^{n+1, k+1} - u_{1, n_1 - 1, j}^{n+1, k+1}}{2 \Delta x_1} = 0.$$
   - **Mathematical analysis**: In `modelProblem.tex` line 67, the Domain 2 spatial index $i_2 = 0, \ldots, n_2$ runs inward from the outer boundary $x = b$ ($i_2 = 0$) to the interface $x = 0$ ($i_2 = n_2$), so $x_{2, i_2} = b - i_2 \Delta x_2$ and the centered difference $(u_{2, n_2 + 1} - u_{2, n_2 - 1}) / (2 \Delta x_2)$ approximates $-\partial_x u_2(0, t)$. Consequently, physical heat-flux continuity $-\lambda_1 \partial_x u_1(0, t) = -\lambda_2 \partial_x u_2(0, t)$ discretizes with $+\lambda_2$ on the first term, which is the sign actually used in `fullyDiscreteEstimates.tex` lines 62 and 78.
   - **Formalization and counterexample**: `Papers.arxiv_2610_01475.IsSubproblem2StepSol`, `IsInhomDNWRSol`, and `dnwrFDErrorIter` implement the physical $+\lambda_2$ interface condition. In `Papers/arxiv_2610_01475/EnergyStability.lean`, `dnwrFDErrorIterLiteralSign` formalizes the literal $-\lambda_2$ variant, and `dnwrFDErrorIterLiteralSign_unit_one` vs. `dnwrFDErrorIter_unit_one` proves that on the symmetric unit benchmark ($\alpha_m = \lambda_m = a = b = \Delta t = 1$, $n_m = 1$, $N = 1$, $\theta = 1/2$, $h^0 = (1)$) the literal $-\lambda_2$ iteration stagnates at $\|\mathbf{h}^1\|_2 = 1$ whereas the physical $+\lambda_2$ iteration converges to $\|\mathbf{h}^1\|_2 = 0$ in one step.

2. **Numerator indices in the continuous optimal relaxation parameter (`modelProblem.tex` line 44)**:
   - **Source statement**: The optimal relaxation parameter for superlinear convergence is printed as $\theta^* = \sqrt{\alpha_1 \lambda_1} / (\sqrt{\alpha_1 \lambda_1} + \sqrt{\alpha_2 \lambda_2})$.
   - **Mathematical analysis**: As $s \to +\infty$, $\coth(\sqrt{\alpha_1 s / \lambda_1}\, a) \to 1$ and $\tanh(\sqrt{\alpha_2 s / \lambda_2}\, b) \to 1$, so $\hat{\rho}(s) \to 1 - \theta - \theta \sqrt{(\alpha_1 \lambda_1)/(\alpha_2 \lambda_2)}$. This limit vanishes if and only if $\theta = \theta^* := \sqrt{\alpha_2 \lambda_2} / (\sqrt{\alpha_1 \lambda_1} + \sqrt{\alpha_2 \lambda_2})$ (note that Section 5, `experiments.tex` line 9, uses $\theta^* = 1/3$ for $\alpha_1 = 4, \alpha_2 = \lambda_1 = \lambda_2 = 1$, which matches $\sqrt{\alpha_2 \lambda_2} / (\sqrt{\alpha_1 \lambda_1} + \sqrt{\alpha_2 \lambda_2}) = 1/(2 + 1) = 1/3$).
   - **Formalization and counterexample**: `Papers.arxiv_2610_01475.optimalRelaxationParam` uses the exact numerator $\sqrt{\alpha_2 \lambda_2}$ (`tendsto_contConvFactor_optimalRelaxationParam_atTop`), while `printedOptimalRelaxationParam` records the printed formula and `contConvFactor_erratum_printedOptimalRelaxationParam_simple` proves that on the `Simple` test case the printed formula evaluates to $2/3 \neq 1/3$ and gives $\lim_{s \to +\infty} \hat{\rho}(s) = -1 \neq 0$.

3. **Additional minor formula and typographical notes**:
   - **`fullyDiscreteEstimates.tex` line 38**: The transformed relaxation step is printed with a minus sign as $\hat{h}^k = (1 - \theta)\hat{h}^{k-1} - \theta \hat{u}_{2, n_2}^k$; `hatH_succ_rec` uses $+\theta \hat{u}_{2, n_2}^k$ matching the discrete relaxation update (`modelProblem.tex` line 82) and the formula for $\hat{\rho}_{FD}^{IE}$ (`fullyDiscreteEstimates.tex` line 78).
   - **`fullyDiscreteEstimates.tex` line 98**: The proof of Theorem 1 cites Equation (10) instead of Equation (11) (`norm_dnwrFDErrorIter_le_sInf`).
   - **`fullyDiscreteEstimates.tex` line 110 (Equation (13))**: The frequency-supremum function $F_{FD}^{IE}(r)$ is written with $\hat{\rho}_{FD}^{IE}((1 - e^{-r\Delta t - i\omega})/\Delta t)$ instead of $\hat{\rho}_{FD}^{IE}(r\Delta t + i\omega)$; `supFreqConvFactor` evaluates $\hat{\rho}_{FD}^{IE}(r\Delta t + i\omega)$ matching Theorem 1.
   - **`analysisOfFullyDiscEst.tex` lines 20--31 and 39--56**: The asymptotic proof writes $r_{m, \pm} = 1 + s_m/2 \pm \sqrt{s_m}\sqrt{1 + s_m/4}$ (substituting $s_m$ for $2 s_m$ relative to Equations (8) and (14)). In the $|s_m| \gg 1$ branch (lines 20--31), the factor of $2$ cancels in the ratio $f_2 / f_1$; in the $|s_m| \ll 1$ branch (lines 39--56), replacing $2 s_m$ by $s_m$ leaves an uncanceled factor of $1/\sqrt{2}$ inside $\tanh(n_m \sqrt{s_m})$ (whereas using $2 s_m$ gives $\tanh(n_m \sqrt{2 s_m})$, matching $\hat{\rho}^{IE}$). Our formalization in `Asymptotics.lean` proves both asymptotic regimes directly from the exact $2 s_m$ definition.
   - **`experiments.tex` lines 11 and 19**: Line 11 rounds $\theta^* \approx 0.999569$ to $0.9996$ (`airSteel_optimalRelaxationParam_mem`), while Table 1 rows 1 and 4 ($6 \times 10^{-5}$) reflect the unrounded $\theta^*$ (`airSteel_smallCFL_table_bounds`); line 19 reverses $(\alpha_1/\lambda_1, \alpha_2/\lambda_2) = (4, 1)$ for the `Simple` test case as $(1, 1/4)$.
   - **Minor notation typos**: `modelProblem.tex` writes $N_1$ for $N - 1$ (line 73), a stray subscript `,j` in $u_{1, n_1 - 1, j}^{n+1, k+1}$ (line 81), and $h^{n+1, k+1}(t)$ (line 82); `fullyDiscreteEstimates.tex` repeats $u_{1,i}^{n,0}$ for $u_{2,i}^{n,0}$ (line 26).

## Source & Attribution

- **Title**: *Dirichlet--Neumann waveform relaxation for heterogeneous heat equations: fully discrete $l^2$ analysis*
- **Author(s)**: Philipp Birken, Niklas Kotarsky
- **Copyright**: Copyright © 2026 Philipp Birken, Niklas Kotarsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.01475v1 (`arXiv:2610.01475v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, lemmas, theorems, corollaries, remarks, and benchmark parameter analyses in Philipp Birken and Niklas Kotarsky (`arXiv:2610.01475`), proved completely in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside the namespace `Papers.arxiv_2610_01475`:

1. **Exponentially weighted discrete-time Fourier transform (`WeightedDTFT.lean`)**:
   - Definition of the exponentially weighted DTFT $\widehat{\phi}(r\Delta t + i\omega) = \sum_{n \in \mathbb{Z}} \phi^n e^{-n(r\Delta t + i\omega)}$ (`expWeightedDTFT`, `expWeightedDTFTReal`), absolute summability and frequency continuity for causal $\ell^2(\mathbb{Z})$ sequences (`summable_norm_mul_exp_of_causal_l2`, `continuous_expWeightedDTFT`), linearity, backward-difference transform (`expWeightedDTFTReal_backwardDiff`), frequency differentiation (`hasDerivAt_expWeightedDTFT`), weighted Parseval identity on $[-\pi, \pi]$ (`integral_norm_sq_expWeightedDTFT_eq`), causal $\ell^2$ Parseval upper bound (`integral_norm_sq_expWeightedDTFTReal_le`, corresponding to Lemma 1), and finite-horizon zero-extension weight bound (`extendZeroFin`, `norm_sq_le_exp_two_mul_tsum_weighted_sq`).
2. **Fully discrete model problem, causal sequences, and $\ell^2(\mathbb{Z})$ stability (`ModelProblem.lean`, `CausalSequence.lean`, `EnergyStability.lean`)**:
   - Ghost-point elimination (`ghostPointValue`, `centeredImplicitEuler_eq_zero_iff_eq_ghostPointValue`), reduction of the inhomogeneous fully discrete DNWR iteration to the homogeneous error system (`isInhomDNWRSol_sub_fixedPoint`), and unique solvability of the Domain 1 Dirichlet--Dirichlet and Domain 2 Dirichlet--Neumann implicit Euler subproblems (`existsUnique_isSubproblem1StepSol`, `existsUnique_isSubproblem2StepSol`).
   - Finite-horizon iterates on `EuclideanSpace ℝ (Fin N)` (`dnwrFDErrorIter`), causal zero-extensions to $\mathbb{Z}$ (`dnwrFDErrorSeq`, `dnwrSub1Seq`, `dnwrSub2Seq`), exact PDE/boundary/interface/relaxation recurrences on all of $\mathbb{Z}$, finite-horizon agreement (`dnwrFDErrorSeq_coe_succ_eq_dnwrFDErrorIter`), and unconditional $\ell^2(\mathbb{Z})$ square-summability at every iteration $k \in \mathbb{N}$ via discrete summation by parts and discrete Poincaré inequalities (`summable_sq_dnwrFDErrorSeq`, `summable_sq_dnwrSub1Seq`, `summable_sq_dnwrSub2Seq`).
3. **Continuous, time-discrete, and fully discrete convergence factors (`ConvergenceFactor.lean`, `Asymptotics.lean`)**:
   - Continuous $\hat{\rho}(s)$ (`contConvFactor`), implicit Euler $\hat{\rho}^{IE}(z)$ (`timeDiscConvFactor`), optimal relaxation parameter $\theta^*$ (`optimalRelaxationParam`), characteristic roots $r_{m,\pm}$, shifted Chebyshev polynomials (`chebSecondShift`, `chebFirstShift`), exact closed-form solutions of the transformed spatial BVPs (`complexSubproblem1_solution`, `complexSubproblem2_solution`), and fully discrete convergence factor $\hat{\rho}_{FD}^{IE}(z)$ (`dnwrFDConvFactor`) with continuity on $\Re(z) \ge 0$.
   - Small-CFL ($|s_m| \gg 1$) and large-CFL ($|s_m| \ll 1$) asymptotics (`tendsto_dnwrFDConvFactor_of_spatialFreqParam_atTop`, `tendsto_dnwrFDConvFactor_dt_nhdsGT_zero`, `tendstoUniformlyOn_dnwrFDConvFactor_mesh_atTop`, Theorem 2), large-$\Delta t$ consistency limit (`tendstoUniformlyOn_dnwrFDConvFactor_dt_atTop`), constant-rate minimax infimum identity (`sInf_exp_mul_sSup_smallCFL_eq`, Remark 3), and exact verification of the `Simple` and `Air-Steel` parameter benchmarks (`simpleCase_smallCFLRate`, `simpleCase_cfl_values`, `airSteel_optimalRelaxationParam_mem`, `airSteel_smallCFL_table_bounds`).
4. **Finite-horizon and $T$-independent $\ell^2$ error estimates (`ErrorEstimates.lean`)**:
   - Transformed DNWR system (`hatU1_stencil`, `hatU1_interface`, `hatU2_stencil`, `hatU2_flux`, `hatH_succ_rec`), modal recurrence $\hat{h}^k = (\hat{\rho}_{FD}^{IE})^k \hat{h}^0$ (`hatH_eq_pow_mul`), finite-horizon $\ell^2$ error estimate (`norm_dnwrFDErrorIter_le_sInf`, Theorem 1), $T$-independent $r = 0$ estimate (`norm_dnwrFDErrorIter_le_r_zero`, Corollary 1), large-$T$ / small-$T$ weight behavior (`exp_mul_supFreqConvFactor_gt_zero_of_large_T`, Remark 1), small-CFL Nyquist lower bound (`eventually_sInf_exp_mul_supConvFactorPow_gt_sub`, Remark 3), and joint intended-domain non-vacuity (`joint_intended_domain_nonvacuity`).

Numerical plots in Section 3.2 and Section 4 relying on external floating-point Nelder--Mead optimization are scoped to exact algebraic, asymptotic, and interval-bound verification of the paper's analytical formulas on the `Simple` and `Air-Steel` test cases.

## Module Map

- `Papers/arxiv_2610_01475.lean` — Root export module re-exporting all seven formalization modules.
- `Papers/arxiv_2610_01475/WeightedDTFT.lean` — Exponentially weighted DTFT, Parseval identity, and Lemma 1.
- `Papers/arxiv_2610_01475/ModelProblem.lean` — Ghost-point elimination, error reduction, and single-step subproblem solvability.
- `Papers/arxiv_2610_01475/CausalSequence.lean` — Finite-horizon DNWR iterates and causal $\mathbb{Z}$-indexed extensions.
- `Papers/arxiv_2610_01475/EnergyStability.lean` — Unconditional $\ell^2(\mathbb{Z})$ stability and interface flux-sign witness.
- `Papers/arxiv_2610_01475/ConvergenceFactor.lean` — Continuous, time-discrete, and fully discrete convergence factors via shifted Chebyshev polynomials.
- `Papers/arxiv_2610_01475/Asymptotics.lean` — Theorem 2 asymptotics, large-$\Delta t$ consistency, Remark 3 infimum identity, and `Simple`/`Air-Steel` benchmarks.
- `Papers/arxiv_2610_01475/ErrorEstimates.lean` — Transformed DNWR equations, Theorem 1, Corollary 1, Remarks 1 and 3, and intended-domain witness.
