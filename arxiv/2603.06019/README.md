# Characterization of Maximizers for Sums of the First Two Eigenvalues of Sturm-Liouville Operators (`arXiv:2603.06019v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Characterization of Maximizers for Sums of the First Two Eigenvalues of Sturm-Liouville Operators"* (`arXiv:2603.06019v1`, `sum-max-v1.tex`) by Gang Meng, Yuzhou Tian, Bing Xie, and Meirong Zhang.

## Source & Attribution

- **Title**: *Characterization of Maximizers for Sums of the First Two Eigenvalues of Sturm-Liouville Operators*
- **Author(s)**: Gang Meng, Yuzhou Tian, Bing Xie, Meirong Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2603.06019 (`arXiv:2603.06019v1`); version `arXiv:2603.06019v1`; DOI: https://doi.org/10.1016/j.jde.2026.114651; arXiv math.DS
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For an integrable potential $q \in L^1([0, 1], \mathbb{R})$, consider the Dirichlet Sturm–Liouville eigenvalue problem on $I = [0, 1]$:
$$y'' + (\lambda + q(t)) y = 0, \qquad y(0) = y(1) = 0,$$
with eigenvalues $\lambda_1(q) < \lambda_2(q) < \cdots \to +\infty$, and the maximization problem over the $L^1$ sphere $S_1[r] = \{q \in L^1([0, 1]) : \|q\|_1 = r\}$ and ball $B_1[r] = \{q \in L^1([0, 1]) : \|q\|_1 \le r\}$ ($r > 0$):
$$\check{\mathbf{M}}(r) := \sup_{q \in S_1[r]} (\lambda_1(q) + \lambda_2(q)) = \sup_{q \in B_1[r]} (\lambda_1(q) + \lambda_2(q)).$$

Because $L^1([0, 1])$ is non-reflexive and lacks weak/weak$^*$ compactness on bounded balls, direct variational methods do not directly yield an $L^1$ maximizer. The paper embeds $L^1([0, 1])$ into the space of signed Radon measures $\mathcal{M}_0([0, 1])$ on $[0, 1]$, analyzes the smooth Euler–Lagrange critical systems for the $L^p$ problems ($p > 1$, $p^* = p / (p - 1)$) as $p \to 1^+$, rules out singular continuous and Dirac point-mass components in the weak$^*$ limit via Ambrosetti-type equations, Rolle/MVT partition arguments on $I_0 = \{y^2 + z^2 < 1\}$, and cubic nonlinear Schrödinger ODEs on $I_1 = \{y^2 + z^2 = 1\}$, and characterizes the unique maximizer $\check{q}_r \in S_1[r]$ (**Theorem 1.1**) as non-positive, symmetric about $t = 1/2$, piecewise $C^\infty$, and given on its nonzero intervals by
$$\check{q}_r(t) = \check{c} + \ell \cos \theta(t), \qquad \ell := \lambda_2(\check{q}_r) - \lambda_1(\check{q}_r) > 0, \qquad \theta'' + \ell \sin \theta = 0, \quad \theta(t) \in (-\pi, \pi).$$
By contrast, the corresponding minimization problem $\inf_{q \in S_1[r]} (\lambda_1(q) + \lambda_2(q))$ is strictly unattained on $S_1[r]$ for every $r > 0$.

## Module Architecture

### Reusable Measure Differential Equation Foundation (`PaperLib/Analysis/ODE/MeasureDifferential/`)

| Module | Contents |
| :--- | :--- |
| `MeasureSpace.lean` | Signed Radon measures `RadonSignedMeasure (Icc a b)` (`C([a, b])^*`), Stieltjes cumulative functions `ODE.stieltjesCumul`, weak$^*$ pairing `ODE.toWeakDualIcc`, Banach–Alaoglu sequential compactness, and $L^1$ / Dirac embeddings. |
| `Basic.lean` | Second-order linear measure differential equations `ODE.IsMeasureDiffEqSol`, existence/uniqueness `ODE.mdeSol_spec`, and right-derivatives and jump relations across atoms. |
| `VariationalForm.lean` | $H_0^1(a, b)$ representatives `ODE.h10RepL`, 1D Agmon inequality, Rellich–Kondrachov compactness, Sturm bilinear form `ODE.sturmForm`, Gårding coercivity, and weak-to-MDE equivalence. |
| `WeakStarContinuity.lean` | Uniform convergence of MDE IVP solutions and Rayleigh/Courant–Fischer eigenvalues under weak$^*$ convergence of measures (`ODE.tendstoUniformlyOn_mdeSol_of_tendsto_weakDualIcc`, `ODE.tendsto_courantFischer_sturmForm_of_tendsto_weakDualIcc`). |
| `Spectrum.lean` | Dirichlet eigenvalues `ODE.mdeEigenvalue`, orthonormal eigenbasis `ODE.exists_mdeEigenbasis`, 1D simplicity `ODE.mde_eigenspace_le_span`, and Ky Fan 2-sum variational characterization with 2D span rigidity (`ODE.mdeEigenvalue_zero_add_one_le`, `ODE.mdeEigenvalue_zero_add_one_eq_iff_span_eq`). |
| `NodalStructure.lean` | Strict spectral gap $\lambda_0(\mu) < \lambda_1(\mu)$, ground-state strict interior sign (`ODE.mde_groundState_pos_or_neg_on_Ioo`), and unique interior node with sign change for the second eigenfunction (`ODE.mde_second_eigenfunction_unique_zero`). |

### Paper Formalization (`Papers/arxiv_2603_06019/` and `Papers/arxiv_2603_06019.lean`)

| Module | Contents |
| :--- | :--- |
| `BallVariational.lean` | $L^p$ and measure spheres/balls (`lpSphere`, `lpBall`, `measureSphere`, `measureBall`), eigenvalue sums `mdeEigSum` / `potEigSum`, monotonicity, upper bounds, and ball–sphere suprema identities (`maxEigSumBallLp_eq_maxEigSumLp`, `maxEigSumBallL1_eq_maxEigSumL1`). |
| `Defs.lean` | Conjugate exponent `conjExp`, exponent sequence `seqExp`, `minEigSumL1`, and structured carriers `LpCriticalMaximizer`, `LimitingEigenpair`, and `LimitingMaximizer`. |
| `LpLinfLimit.lean` | Convergence $\|f_k\|_{L^{\gamma_k}([0, 1])} \to \|f\|_\infty$ under uniform convergence as $\gamma_k \to +\infty$. |
| `AmbrosettiEquation.lean` | Hamiltonian identity, inhomogeneous ODE for $u_p = y_p^2 + z_p^2$, and 1-periodic $C^2$ Ambrosetti-type extension on $\mathbb{R}$ (`periodicExtension_ambrosetti_of_criticalSystem`). |
| `PendulumPhase.lean` | Global $C^\infty(\mathbb{R})$ pendulum extension (`exists_global_pendulum_sol_extending`) and unit-circle phase reduction $\theta = 2 \arctan(z/y)$ (`unitCirclePhase_reduction`). |
| `CriticalPartition.lean` | Rolle/MVT gap-exclusion on $I_0$, finiteness of connected components of $I_1$, and finite $I_0$/$I_1$ partition (`piecewise_contDiffOn_partition_of_criticalLimit`). |
| `LpL1Continuity.lean` | Continuity $\lim_{p \to 1^+} \check{\mathbf{M}}_p(r) = \check{\mathbf{M}}(r)$ via smooth cutoffs and Hölder bounds (`tendsto_maxEigSumLp_ofReal_nhdsGT_one`). |
| `EigenvalueDerivative.lean` | Directional derivatives of simple Sturm–Liouville MDE eigenvalues on $L^p([0, 1])$ (`hasDerivAt_mdeEigenvalue_zero`, `hasDerivAt_mdeEigenvalue_one`, `exists_lagrangeMultiplier_of_isMaxOn_lpSphere`). |
| `EulerLagrange.lean` | Weak compactness attainment of $\check{\mathbf{M}}_p(r)$ for $1 < p < \infty$, Lagrange multiplier rule on $S_p[r]$, bootstrap to $C^2$, construction of `LpCriticalMaximizer p r` (`exists_lpCriticalMaximizer`), and periodic Ambrosetti ODE instantiation (`lpCriticalMaximizer_periodic_ambrosetti`). |
| `WeakStarLimit.lean` | Weak$^*$ compactness along $p_k \to 1^+$, uniform eigenfunction and $u_k, h_k$ convergence (`limitingEigenpair_tendstoUniformlyOn_u`, `limitingEigenpair_tendstoUniformlyOn_h`), nodal structure, limiting normalizations $\|y^2 + z^2\|_\infty = 1$ and $\|\mu\|_{\mathbf{V}} = r$, and inhomogeneous MDE for $u = y^2 + z^2$ (`exists_limitingEigenpair`). |
| `SubintervalSmoothness.lean` | Vanishing of $\mu$ and $C^\infty$ linear ODEs on open subintervals of $I_0$, and $C^\infty$ density $q(t)$ with cubic NLS ODE for $y$ on open subintervals of $I_1$ (`limitingEigenpair_smooth_ode_on_Ioo_lt_one`, `limitingEigenpair_smooth_nls_on_Ioo_eq_one`). |
| `LimitingAnalysis.lean` | Absence of Dirac atoms, $C^1([0, 1])$ regularity and Hamiltonian energy conservation for $(y, z)$, elimination of $\mu_{\mathrm{sc}}$, and unconditional construction of `LimitingMaximizer r` (`exists_limitingMaximizer`, `limitingMaximizer_qCont_nonpos`). |
| `SpanRigidity.lean` | 2D eigenpair span rigidity and uniqueness of $L^1$ maximizers (`exists_orthoEigenpair_mde`, `mdeIntegral_radonMeasureOfLp_Icc`, `ae_eq_sub_const_of_span_eigenpair_eq`, `eq_of_span_eigenpair_eq_of_potEigSum_eq`, `eq_of_maximizer_eigSumL1`). |
| `ReflectionSymmetry.lean` | Measure-preserving reflection $t \mapsto 1 - t$ on $L^1([0, 1])$ (`measurePreserving_reflect_Icc`, `reflectLp1`, `potEigSum_reflectLp1`) and reflection symmetry of the unique maximizer (`maximizer_symmetric`, `limitingMaximizer_qCont_symmetric`). |
| `MainTheorem.lean` | Pendulum characterization on active components (`limitingMaximizer_pendulum_on_active_Ioo`), minimization unattainability (`not_exists_isMinOn_potEigSum_lpSphere_one`, `not_exists_minimizer_eigSumL1`), and **Theorem 1.1** (`existsUnique_maximizer_eigSumL1`, `existsUnique_maximizer_eigSumL1_one`). |

## Source-to-Lean Correspondence

| Paper Item (`sum-max-v1.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Eq. `\label{Mr1}` (ball–sphere supremum equality on $L^1$) | `maxEigSumBallL1_eq_maxEigSumL1` |
| **Theorem 1.1** (`\label{M21}`, `\label{chqr}`–`\label{pen}`) | `existsUnique_maximizer_eigSumL1`, `existsUnique_maximizer_eigSumL1_one`, `eq_of_maximizer_eigSumL1`, `maximizer_symmetric`, `limitingMaximizer_qCont_symmetric`, `limitingMaximizer_pendulum_on_active_Ioo` |
| Section 1 Remark (line 353, unattainability of $\inf_{q \in S_1[r]} (\lambda_1 + \lambda_2)$) | `bddBelow_potEigSum_lpSphere`, `not_exists_isMinOn_potEigSum_lpSphere_one`, `not_exists_minimizer_eigSumL1` |
| Section 2.1 MDE preliminaries (`\label{mde}`, `\label{sd1}`–`\label{sd2}`) | `ODE.mdeSol_spec`, `ODE.tendstoUniformlyOn_mdeSol_of_tendsto_weakDualIcc`, `ODE.mde_groundState_pos_or_neg_on_Ioo`, `ODE.mde_second_eigenfunction_unique_zero` |
| Lemma 2.2 (`\label{dc}`, weak$^*$ continuity of $\lambda_m(\mu)$) | `tendsto_mdeEigenvalue_unitInterval_of_tendsto_weakDualIcc` |
| Section 2.2 $L^p$ attainment & critical system `(E)` (`\label{Mrp}`, `\label{se3p}`–`\label{H}`) | `exists_maximizer_potEigSum_lpSphere`, `exists_lagrangeMultiplier_of_isMaxOn_lpSphere`, `exists_lpCriticalMaximizer`, `LpCriticalMaximizer` |
| Lemma 2.3 (`\label{inner}`, continuity $\lim_{p \to 1^+} \check{\mathbf{M}}_p(r) = \check{\mathbf{M}}(r)$) | `tendsto_maxEigSumLp_ofReal_nhdsGT_one` |
| Lemma 2.4 & Remark 2.5 (`\label{ux}`–`\label{up1}`, Ambrosetti-type periodic ODE) | `inhomogeneous_ode_of_criticalSystem`, `periodicExtension_ambrosetti_of_criticalSystem`, `lpCriticalMaximizer_periodic_ambrosetti` |
| Lemma 3.1 (`\label{l-ii}`, $\|f_k\|_{L^{\gamma_k}([0, 1])} \to \|f\|_\infty$) | `tendsto_lpNorm_Icc_of_tendstoUniformlyOn`, `tendsto_measureTheory_lpNorm_Icc_of_tendstoUniformlyOn`, `tendsto_norm_toLp_Icc_of_tendstoUniformlyOn` |
| Lemma 3.2 & Remark 3.3 | `exists_weakStar_subseq_of_lpCriticalMaximizer`, `exists_limitingEigenpair` |
| Lemma 3.4 (`\label{nm1}`, limiting normalizations & $\|\mu\|_{\mathbf{V}} = r$) | `LimitingEigenpair.hl2_eq`, `LimitingEigenpair.hu_le`, `LimitingEigenpair.hsup_u`, `LimitingEigenpair.hmde_u`, `LimitingEigenpair.hμ_norm` |
| Lemma 3.5 (`\label{umu}`, inhomogeneous MDE $d u' + u\,d(2\mu) = h\,dt$) | `limitingEigenpair_tendstoUniformlyOn_u`, `limitingEigenpair_tendstoUniformlyOn_h`, `LimitingEigenpair.hu_mde` |
| Lemma 3.6 (`\label{cst}`, $\mu = 0$ and $C^\infty$ linear ODEs on $I_0$) | `limitingEigenpair_measure_Ioo_eq_zero_of_lt_one`, `limitingEigenpair_smooth_ode_on_Ioo_lt_one` |
| Lemma 3.7 (`\label{smty}`, $C^\infty$ density & cubic NLS ODE on $\operatorname{int} I_1$) | `limitingEigenpair_smooth_nls_on_Ioo_eq_one` |
| Lemma 3.8 (`\label{mu}`, $\mu = \mu_{\mathrm{ac}} + \mu_{\mathrm{cs}}$, finite $I_0$/$I_1$ partition & $\mu_{\mathrm{sc}} = 0$) | `exists_limitingMaximizer_of_limitingEigenpair` (`LimitingMaximizer.hpart`, `LimitingMaximizer.hμ_eq`) |
| Lemma 3.9 (`\label{max1}`, $\mu_{\mathrm{cs}} = 0$ and attainment on $S_1[r]$) | `no_atoms_of_isMeasureDiffEqSol_sum_sq_le_one`, `limitingEigenpair_no_atoms`, `exists_limitingMaximizer`, `limitingMaximizer_qCont_nonpos` |

### Non-Theorem Content Note

The concluding Remark at the end of Section 3 (`sum-max-v1.tex`, lines 1028–1059, Figures 2–4) presents numerical simulations for $r = 5$, $r = 20$, and an open numerical conjecture that there exists a threshold $r^* \approx 15.5292$ separating two-component and one-component active sets $I_1$; as an open numerical observation rather than a proved theorem, it is documented here rather than asserted in Lean.

## Formalization Notes

None.
