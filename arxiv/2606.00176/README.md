# Formalization of `arXiv:2606.00176v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Eigenvalue formulation of Stochastic Inflation and application to large perturbation generating inflationary features* by Swagat S. Mishra, Edmund J. Copeland, and Anne M. Green (`arXiv:2606.00176v3`).

## Source & Attribution

- **Title**: *Eigenvalue formulation of Stochastic Inflation and application to large perturbation generating inflationary features*
- **Author(s)**: Swagat S. Mishra, Edmund J. Copeland, Anne M. Green
- **Copyright**: Copyright © 2026 Swagat S. Mishra, Edmund J. Copeland, Anne M. Green (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.00176 (`arXiv:2606.00176v3`); arXiv astro-ph.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Structure

All paper declarations live in `namespace Papers.arxiv_2606_00176` and are re-exported by `Papers/arxiv-2606.00176.lean`. Reusable trigonometric summation theorems (Dirichlet's convergence criterion, sawtooth and odd-harmonic sine series, higher-order Bernoulli polynomial sums, and hyperbolic-sine resolvent Fourier series) are proved in `PaperLib.Analysis.Fourier.TrigonometricSeries`.

| Module | Paper Sections / Appendices | Main Formalized Content |
| :--- | :--- | :--- |
| `Papers.arxiv_2606_00176.ClassicalAndFokkerPlanck` | Sec. 2.1, Sec. 2.2, Sec. 3, App. A.1 | Constant-$\eta_H$ classical kinematics ($\epsilon_H, \eta_H, H(N), \phi_{\mathrm{cl}}, \pi_{\mathrm{cl}}$); 2D/1D adjoint Fokker–Planck operators via `ProbabilityTheory.diffusionGenerator`; Sturm–Liouville weight via `ProbabilityTheory.speedDensity`, Wronskian IBP, self-adjointness, orthogonality, eigenvalue positivity; repaired $H(\Phi)$ / $H(f)$ evolution (`eq:H_Dphi_f` counterexample and repair). |
| `Papers.arxiv_2606_00176.SpectralFormalism` | Sec. 3, App. A.2, Sec. 4.1 | Spectral modes, operator-ODE equivalence, weighted orthonormality, Fourier's trick for $c_n$, factorial moments $\langle \mathcal{N}^m \rangle$, total probability integral, normalization $\mathcal{B}$, and dimensionless coordinate $f = (\Phi - \phi_A)/\Delta\phi_{\mathrm{well}}$ reduction. |
| `Papers.arxiv_2606_00176.DriftFreeDiffusion` | Sec. 4.2, App. C | Appendix C odd-harmonic and hyperbolic-sine sums (including counterexample refuting `eq:Sum_sin_odd_1` at $f = 0$ and sharp proof on $(0, 2)$); drift-free spectrum $\Lambda_n$, orthonormal eigenfunctions $\Psi_n$, $\mathcal{B} = \Delta\phi_{\mathrm{well}}^2/(2\varepsilon)$, exact/rescaled PDFs, unit total integral, exponential tail, first moment $\langle \mathcal{N} \rangle = 2\varepsilon f(1 - f/2)$, and $\delta\mathcal{N}$ shift. |
| `Papers.arxiv_2606_00176.DriftFreeJacobiAndLevy` | Sec. 4.2 | Elliptic DLMF $\vartheta_2$ closed form of the drift-free PDF via `jacobiTheta₂`, exact Poisson image expansion, small-$\mathcal{N}/\varepsilon$ Lévy distribution limit (interior and reflecting boundary), weak $-\delta_D'(f)$ initial limit, and intermediate $\mathcal{N}^{-3/2}$ power-law regime. |
| `Papers.arxiv_2606_00176.ConstantDriftSpectrum` | Sec. 4.3, App. D.1–D.2 | Nonexistence of nontrivial drift-dominated eigenfunctions ($\beta \le \alpha^2/4$), unique oscillatory roots $\xi_n \in (0, \pi/2)$ and $\mathcal{Z}_n$ solving $\tan \mathcal{Z}_n = -(2/\alpha)\mathcal{Z}_n$, strict monotonicity of $\Lambda_n$, exact orthonormal amplitudes $A_n$, exact constant-drift PDF, classical e-folds $N_{\mathrm{cl}}$, and closed-form mean e-folds. |
| `Papers.arxiv_2606_00176.NarrowWellSpectrum`, `NarrowWellEigenfunctions`, `NarrowWellNormalization`, `NarrowWell` | Sec. 4.3.1, App. D.2 | Narrow-well ($\alpha \ll 1$) phase-shift and spectrum expansions ($\delta_n, \mathcal{Z}_n, \Lambda_n$) with explicit $\mathcal{O}(\alpha^2)$ error bounds, narrow-well amplitudes $A_n^{\mathrm{NW}}$ and eigenfunctions $\Psi_n^{\mathrm{NW}}$, normalization $\mathcal{B}^{\mathrm{NW}}$ via the Appendix D.2 linearized boundary sum, narrow-well PDF `cdPDFNW` with termwise prefactor bounds, Fourier derivation of $\langle \mathcal{N} \rangle^{\mathrm{NW}}$, and strict inequality $\langle \mathcal{N} \rangle^{\mathrm{NW}} < N_{\mathrm{cl}}$. |
| `Papers.arxiv_2606_00176.BroadWell` | Sec. 4.3.2 | Broad-well ($\alpha \gg 1$) spectrum ($\xi_n^{\mathrm{BW}}, \mathcal{Z}_n^{\mathrm{BW}}, \Lambda_n^{\mathrm{BW}}$) with explicit bounds, piecewise mode cutoff $n_c$ and verified fractional-error benchmarks ($< 10\%$ at $\alpha = 10, n_c = 1$; $< 1\%$ at $\alpha = 50, n_c = 7$), amplitudes $A_n^{\mathrm{BW}}$, normalization $\mathcal{B}^{\mathrm{BW}}$, Jacobi $\vartheta_3'$ elliptic PDF, exponential tail suppression relative to drift-free diffusion, and broad-well mean e-folds converging to $2\varepsilon f/\alpha = N_{\mathrm{cl}}$. |

### Figures and Numerical Plots

The two schematic mathematical figures — `fig:inf_SI_feature` (well domain $[\phi_A, \phi_R]$ with absorbing left and reflecting right boundaries) and `fig:CD_transc` (graphical intersections of $\tan \mathcal{Z}_n = -(2/\alpha)\mathcal{Z}_n$ in the narrow- and broad-well limits) — are captured directly in the boundary-condition definitions and root-bracketing theorems. The remaining nine figures in `FiguresarXiv/` are numerical/analytical plots of the exact and approximate PDFs, mean e-folds, and fractional errors whose underlying formulas and error bounds are formalized above.

## Formalization Notes

Two minor repairable mathematical discrepancies (`eq:H_Dphi_f` / `eq:H_Dphi_f_CD` factor of $2$ in Appendix A.1, and the $f = 0$ endpoint of `eq:Sum_sin_odd_1` in Appendix C) together with an omitted outer bracket in the display of `eq:CD_diff_dom_PDF_NW_red_final` are documented with verified counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

Reference source: `SI_EigenTech_arXiv3.tex` (`arXiv:2606.00176v3`, Swagat S. Mishra, Edmund J. Copeland, Anne M. Green, *Eigenvalue formulation of Stochastic Inflation and application to large perturbation generating inflationary features*).

During formalization, two minor repairable mathematical discrepancies and one display-bracket omission were identified in `SI_EigenTech_arXiv3.tex`. Both mathematical items are proved false as written under the paper's standing hypotheses (under standard Lean axioms) and repaired sharply without affecting any downstream results.

### 1. Factor-of-2 typo in $H(\Phi)$ / $H(f)$ consistency equations (`eq:H_Dphi_f`, `eq:Constant_Sigma`, `eq:H_Dphi_f_CD`, `eq:Constant_Sigma_CD`)

- **Location:** `SI_EigenTech_arXiv3.tex` (Appendix A.1, `arXiv:2606.00176v3`).
- **Source statement:** Starting from `eq:H_Dphi`,
  $$H(\Phi) = H(\phi_A)\exp\left(-\frac{1}{2 m_p^2}\int_{\phi_A}^{\Phi} \mathrm{d}\Phi'\, D_\phi(\Phi')\right),$$
  and substituting $f = (\Phi - \phi_A)/\Delta\phi_{\mathrm{well}}$ (`eq:def_f`) together with $\alpha(f) = -2 D_\phi(\Phi)\Delta\phi_{\mathrm{well}} / \Sigma_{\phi\phi}$ (`eq:def_alpha_f`), the source writes `eq:H_Dphi_f` as
  $$H(\Phi) = H(\phi_A)\exp\left[\left(\frac{\Sigma_{\phi\phi}}{2 m_p^2}\right)\int_0^f \mathrm{d}u\,\alpha(u)\right],$$
  and the constant-drift specialization `eq:H_Dphi_f_CD` with $\Sigma_{\phi\phi}/(2 m_p^2)$ (carrying the same factor of $2$ into the consistency bounds `eq:Constant_Sigma` and `eq:Constant_Sigma_CD`).
- **Mathematical discrepancy:** Since $-D_\phi \Delta\phi_{\mathrm{well}} = \frac{\Sigma_{\phi\phi}}{2}\alpha$, multiplying by $\frac{1}{2 m_p^2}$ gives the exponent coefficient $\frac{\Sigma_{\phi\phi}}{4 m_p^2}$ rather than $\frac{\Sigma_{\phi\phi}}{2 m_p^2}$.
- **Counterexample & repair:**
  - Disproof under all standing hypotheses ($m_p > 0$, $\Sigma_0 > 0$, $\Delta\phi_{\mathrm{well}} > 0$, $H_0 > 0$, $\alpha_0 > 0$, $f > 0$): `Papers.arxiv_2606_00176.hubbleFieldSol_const_drift_factor_two_counterexample` (`Papers/arxiv-2606.00176/ClassicalAndFokkerPlanck.lean`).
  - Repaired general and constant-drift identities: `Papers.arxiv_2606_00176.hubbleFieldSol_eq_alpha_repaired` and `Papers.arxiv_2606_00176.hubbleFieldSol_const_drift_repaired`. The order-of-magnitude quasi-de Sitter consistency conclusion remains unchanged.

### 2. Boundary endpoint $f = 0$ in the odd-harmonic sine sum (`eq:Sum_sin_odd_1`)

- **Location:** `SI_EigenTech_arXiv3.tex` (Appendix C, `arXiv:2606.00176v3`).
- **Source statement:**
  $$\sum_{n=0}^{\infty} \frac{\sin\bigl[(2n+1)\frac{\pi}{2} f\bigr]}{2n+1} = \frac{\pi}{4}; \quad \text{for } 0 \le f < 2.$$
- **Mathematical discrepancy:** At the left endpoint $f = 0$, every summand vanishes ($\sin 0 = 0$), so every finite partial sum and the infinite sum equal $0 \neq \pi/4$. The equality holds strictly on the open interval $0 < f < 2$ (and in the normalization limit $f \to 0^+$).
- **Counterexample & repair:**
  - Disproof at $f = 0$: `Papers.arxiv_2606_00176.sum_sin_odd_one_zero_counterexample` (`Papers/arxiv-2606.00176/DriftFreeDiffusion.lean`).
  - Sharp convergence on $0 < f < 2$: `Papers.arxiv_2606_00176.tendsto_sum_sin_odd_one` (backed by `Fourier.tendsto_sum_sin_odd_div_pi_half` in `PaperLib/Analysis/Fourier/TrigonometricSeries.lean`). All downstream normalization evaluations in Sections 4.2 and 4.3.1 take the right-hand limit $f \to 0^+$ on $(0, 2)$ and are unaffected.

### 3. Typesetting note: omitted outer square brackets in `eq:CD_diff_dom_PDF_NW_red_final`

- **Location:** `SI_EigenTech_arXiv3.tex` (Section 4.3.1, `arXiv:2606.00176v3`).
- **Note:** In the multi-line display of the narrow-well PDF `eq:CD_diff_dom_PDF_NW_red_final`, the outer brackets grouping the leading $(2n+1)\sin\bigl[(2n+1)\frac{\pi}{2}f\bigr]$ term together with the $\frac{\alpha f}{2}\{\cdots\}$ correction inside the sum and in front of the exponential decay factor are omitted in the LaTeX alignment. The intended expression — which follows directly from substituting the linearized eigenfunctions and eigenvalues into `eq:PDF_N_f` and reduces to `eq:FPE_free_PDF_final` at $\alpha = 0$ — is formalized in `Papers.arxiv_2606_00176.cdPDFNW` (`Papers/arxiv-2606.00176/NarrowWell.lean`).
