# Analysis of an inexact Schwarz domain decomposition method in 3D (`arXiv:2610.13793`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nibedita Ghosh's preprint *Analysis of an inexact Schwarz domain decomposition method in 3D* (`arXiv:2610.13793`).

## Formalization Notes

Formalization notes for Nibedita Ghosh, *Analysis of an inexact Schwarz domain decomposition method in 3D* (`arXiv:2610.13793`, publication date `2026-10-09`), referring strictly to the compiled LaTeX source `main.tex` (lines 1–602, prior to `\end{document}`).

The main positivity theorem (`\label{thm:main}`, `main.tex` lines 416–424) **holds as stated**, and is proved unconditionally for all degrees `N ≥ 4` and all `t ∈ [-1, 1]` in `Papers.arxiv_2610_13793.truncatedPoissonKernel_pos_of_le_theoreticalRadius` (`Papers/arxiv_2610_13793/KernelPositivity.lean`) via Bonnet's three-term recurrence and the Legendre generating-series tail bound. However, the intermediate antipodal-minimum argument in the proof of `\label{thm:main}` (`main.tex` lines 456–482) contains four mathematical discrepancies, each verified with an explicit compiling counterexample on the paper's exact kernel and standing assumptions in `Papers/arxiv_2610_13793/Errata.lean`.

### 1. Non-necessity of pairwise ratio monotonicity (`main.tex`, Section 5.1, line 475)

- **Compiled statement**: In the proof of `\label{thm:main}`, writing
  $$\restr{\frac{\partial^2 \tilde{K}_N}{\partial \psi^2}}{\psi=\pi} = \frac{1}{2}\left[(a_1 - a_2) + (a_3 - a_4) + \dots + (a_{N-2} - a_{N-1}) + a_N\right]$$
  with $a_n = n(n+1)(2n+1)r^n$, `main.tex` line 475 asserts that $\partial_\psi^2 \tilde{K}_N(r, \pi) \ge 0$ holds *if and only if* $a_{n+1}/a_n \le 1$ for all $1 \le n \le N$.
- **Note**: Ratio monotonicity is sufficient for odd $N$, because each bracketed difference $a_{2k-1} - a_{2k}$ and the trailing term $a_N$ are nonnegative, but it is not necessary. Positive terms of lower or higher index can outweigh a negative pair $a_{n} - a_{n+1}$.
- **Counterexample (`Papers/arxiv_2610_13793/Errata.lean`)**: `Papers.arxiv_2610_13793.erratum_secondDeriv_antipodal_iff_counterexample` and `Papers.arxiv_2610_13793.erratum_secondDeriv_antipodal_not_iff` instantiate odd degree $N = 5 \ge 4$ and $r = 1/4 \in [0, 1)$, proving
  $$\frac{\partial^2 \tilde{K}_5}{\partial\psi^2}(1/4, \pi) = \frac{285}{1024} > 0 \quad\text{while}\quad \frac{a_2(1/4)}{a_1(1/4)} = \frac{5}{4} > 1.$$

### 2. Uniform ratio threshold vs. theoretical radius $r_N$ (`main.tex`, Section 5.1, lines 477–482)

- **Compiled statement**: After deriving $a_{n+1}/a_n \le 1 \iff r \le \frac{n(2n+1)}{(2n+3)(n+2)}$, `main.tex` lines 479–482 introduce $r(N) = \frac{n(2n+1)}{(2n+3)(n+2)}$ and treat the antipodal minimum claim as covering the radius interval up to $r_N = 1 - \frac{2\ln(2(N+1))}{N+1}$.
- **Note**: Because $n \mapsto \frac{n(2n+1)}{(2n+3)(n+2)}$ is increasing for $n \ge 1$, its uniform lower bound across $1 \le n \le N$ is attained at $n = 1$ with value $\frac{1 \cdot 3}{5 \cdot 3} = \frac{1}{5}$, which is strictly smaller than $r_N$ as soon as $N \ge 7$ (so the pairwise ratio condition fails at $n = 1$ on $[1/5, r_N]$).
- **Counterexample (`Papers/arxiv_2610_13793/Errata.lean`)**: `Papers.arxiv_2610_13793.ratioBound_one_eq`, `Papers.arxiv_2610_13793.ratioBound_one_le`, and `Papers.arxiv_2610_13793.erratum_ratioBound_lt_theoreticalRadius` prove that `ratioBound 1 = 1 / 5 ≤ ratioBound n` for all $n \ge 1$ and `1 / 5 < theoreticalRadius N` for every $N \ge 7$.

### 3. Local minimality at $\psi = \pi$ vs. global minimality on $[0, \pi]$ (`main.tex`, Section 5.1, lines 456–482)

- **Compiled statement**: From $\partial_\psi \tilde{K}_N(r, \pi) = 0$ and $\partial_\psi^2 \tilde{K}_N(r, \pi) \ge 0$, `main.tex` lines 479–481 conclude that $\tilde{K}_N(r, \cdot)$ attains its global minimum on $[0, \pi]$ at $\psi = \pi$.
- **Note**: Having a nondegenerate local minimum at the endpoint $\psi = \pi$ does not exclude lower interior minima on $(0, \pi)$, because $\tilde{K}_N(r, \cdot)$ is oscillatory of degree $N$ in $\cos\psi$.
- **Counterexample (`Papers/arxiv_2610_13793/Errata.lean`)**: `Papers.arxiv_2610_13793.erratum_globalMin_not_antipodal` proves at odd degree $N = 7 \ge 4$ and $r = 19/20 \in (0, 1)$ that $\psi = \pi$ is a strict local minimum,
  $$\frac{\partial \tilde{K}_7}{\partial\psi}(19/20, \pi) = 0, \qquad \frac{\partial^2 \tilde{K}_7}{\partial\psi^2}(19/20, \pi) > 0,$$
  yet $\psi = \arccos(4/5) \in [0, \pi]$ satisfies
  $$\tilde{K}_7\bigl(19/20, \arccos(4/5)\bigr) = -\frac{27635647720177}{5000000000000} < -\frac{11139121}{2048000} = \tilde{K}_7(19/20, \pi).$$

### 4. Interior critical points where individual $P_n'(\cos\psi) \ne 0$ (`main.tex`, Section 5.1, line 466)

- **Compiled statement**: Writing $\partial_\psi \tilde{K}_N(r, \psi) = -\sum_{n=0}^N r^n (2n+1) \sin\psi\, P_n'(\cos\psi)$, `main.tex` line 466 asserts that $\partial_\psi \tilde{K}_N(r, \psi) = 0$ yields $\psi = 0$, $\psi = \pi$, or $P_n'(\cos\psi) = 0$.
- **Note**: Cancellation among different degree terms $P_n'(\cos\psi)$ produces interior critical points $\psi \in (0, \pi)$ where $\partial_\psi \tilde{K}_N(r, \psi) = 0$ even though $P_1'(\cos\psi) = 1 \ne 0$ (so individual summand derivatives $P_n'(\cos\psi)$ need not vanish).
- **Counterexample (`Papers/arxiv_2610_13793/Errata.lean`)**: `Papers.arxiv_2610_13793.erratum_interior_critical_point_legendre_deriv` proves at odd degree $N = 5 \ge 4$ and $r = 3/4 \in (0, 1)$ that there exists $\psi \in (0, \pi)$ satisfying $\partial_\psi \tilde{K}_5(3/4, \psi) = 0$ while $P_1'(\cos\psi) = 1 \ne 0$.

### Alternative Proof of Theorem `\label{thm:main}`

In `Papers/arxiv_2610_13793/KernelPositivity.lean`, `\label{thm:main}` is proved directly without using the antipodal-minimum characterization: `Papers.arxiv_2610_13793.one_sub_two_mul_add_sq_mul_truncatedPoissonKernel` multiplies $K_N(r, t)$ by $(1 - 2rt + r^2)$ via Bonnet's three-term recurrence, and `Papers.arxiv_2610_13793.truncatedPoissonKernel_pos_of_le_theoreticalRadius` compares the resulting boundary remainder against the positive exact Poisson numerator $(1 - r^2)$ using $|P_k(t)| \le 1$, proving $K_N(r, t) > 0$ for all $N \ge 4$, $0 \le r \le r_N$, and $t \in [-1, 1]$ (with `Papers.arxiv_2610_13793.truncatedPoissonKernelAngle_nonneg_of_odd` specializing to `\label{thm:main}`).

## Source & Attribution

- **Title**: Analysis of an inexact Schwarz domain decomposition method in 3D
- **Author**: Nibedita Ghosh (Institute for Geometry and Practical Mathematics, RWTH Aachen University)
- **Original Copyright**: Copyright © 2026 Nibedita Ghosh (the author, retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2610.13793](https://arxiv.org/abs/2610.13793) (`arXiv:2610.13793v1`, journal tag `arXiv math.NA (2026)`, publication date `2026-10-09`; note the arXiv source metadata records `arXiv:2610.13793` without a separate `vN` revision tag or DOI)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint and adapted material are provided "as-is" and without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2610_13793.lean`, `Papers/arxiv_2610_13793/*.lean`), and `README.md` are an AI-generated formalization adapted from Nibedita Ghosh's preprint `arXiv:2610.13793`, translating and formalizing the mathematical definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Compiled source scope**: Covers the compiled LaTeX source `main.tex` strictly up to `\end{document}` (Sections 1–5.1, lines 1–602; post-`\end{document}` and commented lines are excluded).
- **Theorem generalizations**:
  - `thm:main` (truncated 3D Poisson kernel positivity on `[0, r_N]`) is proved unconditionally for **all** `N ≥ 4` and all `t ∈ [-1, 1]` (`Papers.arxiv_2610_13793.truncatedPoissonKernel_pos_of_le_theoreticalRadius`) via Bonnet's three-term recurrence and the Legendre generating-series tail bound, with the paper's odd-`N` angular form deduced as a specialization (`Papers.arxiv_2610_13793.truncatedPoissonKernelAngle_nonneg_of_odd`).
  - `thm:nmp` (the subball maximum and comparison principles on `B_1^+(N)`) likewise holds unconditionally for **all** `N ≥ 4` without requiring `N` to be odd (`Papers.arxiv_2610_13793.inexactUnitBallSol_mem_Icc_of_isPiecewiseContOnSphere`).
- **Out-of-scope items in `main.tex`**:
  - The informal separation-of-variables ODE heuristics (`main.tex` lines 123–173) used as motivation for the spherical harmonic expansion (`eqn:sh`–`eqn:pk`); harmonicity of the Poisson integral, the Legendre/Fourier–Laplace expansions, and radial boundary limits are proved directly.
  - The unnumbered pointwise Gibbs-jump convergence remark for piecewise-continuous data (`main.tex` lines 196–198).
  - Empirical numerical experiments, the `r_{num}` table, and Figures 1–5 for `N ≤ 100` (`main.tex` lines 516–545).
  - The compiled manuscript terminates at `main.tex` line 602 after writing the Fourier–Laplace coefficients of `P_N^1 \chi_{\Gamma_1}`; a bound on the boundary layer `\overline{\Gamma}_2 \setminus \Gamma_2^{(N)}` or an overall contraction factor `< 1` is not present in the source and is accordingly not claimed.
- **Statement and proof discrepancies**: Four discrepancies in the antipodal-minimum argument (`main.tex` lines 456–482) are verified with compiling counterexamples in `Papers/arxiv_2610_13793/Errata.lean` and documented in `## Formalization Notes`.
- **Routine notation normalizations**: Minor typographical slips in the source—`a_{lm}`/`d^l` (`main.tex:163, 173`), `(1-2rt+t^2)^{3/2}` (`main.tex:241`), `w(r\eta, \xi)` (`main.tex:260`), `\partial B` for `\partial\Omega` (`main.tex:278`), `w_2^{(k-1)}|_{\Gamma_2}` (`main.tex:299`) for `w_2^{(k-1)}|_{\Gamma_1}`, `(f_1, w_2^{(k-1)})` on `\partial B_1` (`main.tex:329`), and `\Delta^{-1} P_N^1 \chi_{\Gamma_1}(\xi)` (`main.tex:596`) for `(r\eta)`—are normalized cleanly to their mathematically intended carriers and indices in the Lean statements.

## Module Architecture

| Module | Source Coverage (`main.tex`) | Key Declarations (`Papers.arxiv_2610_13793.*`) |
|:--- |:--- |:--- |
| [Papers/arxiv_2610_13793.lean](Papers/arxiv_2610_13793/) | Umbrella (`arXiv:2610.13793`) | Re-exports all eight submodules |
| [SphericalHarmonics3D.lean](Papers/arxiv_2610_13793/SphericalHarmonics3D.lean) | Sec. 2 (lines 114–204): `eqn:le`, `eqn:sh`, `eqn:bdata` | `E3`, `unitBall3`, `UnitSphere3`, `sphereMeasure3`, `sphericalDir`, `IsPiecewiseContOnSphere`, `sphericalHarmonicSphere`, `fourierLaplaceCoeff`, `sphericalHarmonicHilbertBasis3`, `tendsto_fourierLaplacePartialSum_lp`, `legendre_inner_eq_sum_sphericalHarmonicSphere` |
| [PoissonSphere.lean](Papers/arxiv_2610_13793/PoissonSphere.lean) | Secs. 2–3 (lines 178–270): `eqn:cs`, `eqn:sts`, `eqn:pk`, `eqn:mp`–`eqn:ave` | `poissonKernel3DFormula`, `four_pi_mul_ballPoissonKernel_eq`, `ballPoissonIntegral_eq_tsum_legendre`, `ballPoissonIntegral_eq_tsum_fourierLaplace`, `harmonicOnNhd_ballPoissonIntegral_unitBall3`, `integral_ballPoissonKernel_fin_three_eq_one`, `ballPoissonIntegral_mem_Icc_of_isPiecewiseContOnSphere`, `ballPoissonIntegral_le_of_piecewise_le_compl` |
| [KernelPositivity.lean](Papers/arxiv_2610_13793/KernelPositivity.lean) | Sec. 5.1 (lines 396–513): `thm:main`, `eqn:eqtk`, `eqn:mrs`, `eqn:ey` | `truncatedPoissonKernel`, `truncatedPoissonKernelAngle`, `theoreticalWidth`, `theoreticalRadius`, `one_sub_two_mul_add_sq_mul_truncatedPoissonKernel`, `truncatedPoissonKernel_pos_of_le_theoreticalRadius`, `truncatedPoissonKernelAngle_nonneg_of_odd`, `antipodalClosedForm`, `lambertW_four_sq_threshold` |
| [Errata.lean](Papers/arxiv_2610_13793/Errata.lean) | Sec. 5.1 (lines 456–482) | `antipodalDerivTerm`, `ratioBound`, `deriv_truncatedPoissonKernelAngle`, `iteratedDeriv_two_truncatedPoissonKernelAngle_pi`, `erratum_secondDeriv_antipodal_not_iff`, `erratum_ratioBound_lt_theoreticalRadius`, `erratum_globalMin_not_antipodal`, `erratum_interior_critical_point_legendre_deriv` |
| [TruncatedKernel.lean](Papers/arxiv_2610_13793/TruncatedKernel.lean) | Secs. 5 & 5.1 (lines 319–395, 546–575): `eqn:bsp`, `lemma:fmv`, `thm:nmp`, `eqn:ptk`–`eqn:ulbtk` | `sphericalHarmonicProjLp`, `sphericalHarmonicProjFun`, `inexactUnitBallSol`, `inexactUnitBallSolExt`, `truncatedPoissonIntegral`, `harmonic_iff_eq_truncatedPoissonIntegral`, `positiveKernelSubball`, `inexactUnitBallSol_mem_Icc_of_isPiecewiseContOnSphere`, `inexactUnitBallSol_le_of_ae_le_of_mem_positiveKernelSubball`, `inexactUnitBallSol_five_spike_witness` |
| [OverlapGeometry.lean](Papers/arxiv_2610_13793/OverlapGeometry.lean) | Sec. 4 (lines 272–278): `eqn:led` | `eastUnit3`, `ball2Center`, `ball2`, `sphere2`, `domainUnion`, `IsOverlappingBalls`, `interiorBdry1`, `closedInteriorBdry1`, `extBdry1`, `sphere2Equiv`, `interiorBdry2`, `closedInteriorBdry2`, `sphereMeasure3_frontier_interiorBdry1` |
| [ClassicalSchwarz.lean](Papers/arxiv_2610_13793/ClassicalSchwarz.lean) | Sec. 4 (lines 272–316): `eqn:exsch`, `eqn:ive`, `eqn:ime` | `zeroExtendClosed1Cont`, `spliceBoundary1`, `spliceBoundary2`, `exactUnitBallSol`, `ball2PoissonIntegral`, `exactBall2Sol`, `exactD2D1`, `exactD2D2`, `exactD2D1_one_mem_Ioo_of_mem_unitBall3`, `exactSchwarzIter1`, `exactSchwarzIter2`, `tendsto_exactSchwarzIter1_bdry`, `exactSchwarzIter1_trace_eq`, `exactSchwarzBlockOp`, `exactSchwarzIter_matrix_eq` |
| [SchwarzMethod.lean](Papers/arxiv_2610_13793/SchwarzMethod.lean) | Secs. 5 & 5.1 (lines 319–371, 576–602): `eqn:inexsch` | `sphericalHarmonicProjFun2`, `inexactBall2Sol`, `inexactSchwarzIter1`, `inexactSchwarzIter2`, `inexactSchwarz_error_split`, `inexactD2D1Op`, `inexactD2D2Op`, `inexactSchwarzBlockOp`, `inexactSchwarzIter_matrix_eq`, `inexactSchwarzIter_error_matrix_eq`, `gamma2Subball`, `norm_inexactD2D1Op_eq_max_subball`, `abs_inexactD2D1Op_le_indicator_of_mem_gamma2Subball`, `sSup_gamma2Subball_inexactD2D1Op_le`, `fourierLaplaceCoeff_indicator_interiorBdry1_eq_sphericalIntegral`, `inexactSchwarz_nonvacuity_witness` |
