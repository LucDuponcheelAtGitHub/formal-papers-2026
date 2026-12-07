# The $L^2$-Norm of the Cauchy Transform on Circular Annuli (`arXiv:2602.13734v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 formalization of David Kalaj, *"The $L^2$-Norm of the Cauchy transform on circular annuli"* (`arXiv:2602.13734v1`, *Mathematika*, DOI `10.1112/mtk.70114`).

All sound definitions, lemmas, remarks, and main theorems of Sections 1–2 (Introduction spectral lower bound Proposition, Anderson–Hinkkanen unit-disk theorem, Theorem `thm:intro-main`, Lemmas `lem:mode-action`, `lem:hardy-m`, `lem:bessel-m`, `lem:monotone`, Theorem `thm:norm-annulus`, Remarks `rem:extremizer-annulus` and `rem:graph-scaling`) are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. In Section 3, the literal formula $\|\mathcal{C}_A\|_{L^2(A)\to L^2(A)} = \frac{2}{k_1}$ in Theorem `thm:KalajNorm` (`eq:KalajNorm`, `main.tex:582–587`) under $-\Delta u = g$ and $\mathcal{C}_A[g] = \partial_z u$ is **refuted** (`Papers.arxiv_2602_13734.norm_dirichletCauchyOp_annulus_ne_two_div`) and replaced by the sharp norm $\frac{1}{2 k_1}$ (`Papers.arxiv_2602_13734.norm_dirichletCauchyOp_annulus`) and the rescaled $-4\mathcal{C}_A$ norm $\frac{2}{k_1}$ (`Papers.arxiv_2602_13734.norm_normalizedDirichletCauchyOp_annulus`).

## Formalization Notes

1. **Normalization constant in Theorem `thm:KalajNorm` (`eq:KalajNorm`, `main.tex:582–587`, `arXiv:2602.13734v1`)**:
   In Section 3 (`eq:PoissonDirichlet`, `main.tex:556–561`, and `eq:DirichletCauchy`, `main.tex:563–565`), for $g \in L^2(A)$ and $u \in H^1_0(A)$ solving $-\Delta u = g$ in $A$ with $u = 0$ on $\partial A$, the operator is defined as $\mathcal{C}_A[g] := \partial_z u = \frac{1}{2}(\partial_x - i\partial_y) u$. For any real-valued $u \in H^1_0(A)$,
   $$\lvert \partial_z u \rvert^2 = \frac{1}{4}\bigl((\partial_x u)^2 + (\partial_y u)^2\bigr) = \frac{1}{4}\lvert \nabla u \rvert^2,$$
   and for complex-valued $u = u_1 + i u_2 \in H^1_0(A)$, the Jacobian cross-integral $\int_A (\partial_x u_1 \partial_y u_2 - \partial_y u_1 \partial_x u_2)\,dA$ vanishes identically by integration by parts (`Papers.arxiv_2602_13734.integral_cross_gradient_eq_zero`), giving
   $$\|\partial_z u\|_{L^2(A)}^2 = \frac{1}{4}\bigl(\|\nabla u_1\|_{L^2(A)}^2 + \|\nabla u_2\|_{L^2(A)}^2\bigr) = \frac{1}{4}\bigl(\langle g_1, u_1\rangle + \langle g_2, u_2\rangle\bigr) \le \frac{1}{4\lambda_1(A)}\|g\|_{L^2(A)}^2,$$
   with equality attained when $g$ is a first Dirichlet eigenfunction of $-\Delta$ on $A$. Consequently, under the literal definitions `eq:PoissonDirichlet` and `eq:DirichletCauchy`, the exact sharp operator norm is $\frac{1}{2 k_1}$ (`Papers.arxiv_2602_13734.norm_dirichletCauchyOp_annulus`, and `Papers.arxiv_2602_13734.norm_dirichletCauchyOp` on any nonempty bounded open domain $\Omega \subset \mathbb{C}$), rather than $\frac{2}{k_1}$ (refuted for all $0 < r < R$ in `Papers.arxiv_2602_13734.norm_dirichletCauchyOp_annulus_ne_two_div`, for all nonempty bounded open $\Omega \subset \mathbb{C}$ in `Papers.arxiv_2602_13734.norm_dirichletCauchyOp_ne_two_div_sqrt`, and witnessed on $A(1/2, 2)$ in `Papers.arxiv_2602_13734.nonvacuity_annulus_half_two`). The $\frac{2}{k_1}$ norm holds for the rescaled operator $-4\mathcal{C}_A$ satisfying $\partial_{\bar z}(-4\partial_z u) = -\Delta u = g$ (`Papers.arxiv_2602_13734.norm_normalizedDirichletCauchyOp_annulus`), and all rescaling conventions from Remark `rem:Normalization` ($1/(2k_1)$, $1/(\sqrt{2}\,k_1)$, $1/k_1$, and $2/k_1$) are formalized in `Papers.arxiv_2602_13734.norm_smul_dirichletCauchyOp` and its corollaries. No downstream results depend on the literal constant (`thm:KalajNorm` is the final theorem of Section 3; both the sharp $1/(2k_1)$ norm, the normalized $-4\mathcal{C}_A$ rescaling, Remark `rem:Normalization`, and Figure 2 are proved in full).

2. **Sign in the proof display of Theorem `thm:norm-annulus` (`main.tex:449`, `arXiv:2602.13734v1`)**:
   In the proof of Theorem `thm:norm-annulus` (`main.tex:446–451`), for the positive first Sturm–Liouville eigenfunction $F > 0$ at $m = 1$ with $F(R) = 0$ and $f(\rho e^{i\theta}) = -F'(\rho) e^{i\theta}$, substituting $m = 1$ and $g(\rho) = -F'(\rho)$ into Lemma `lem:mode-action` (`main.tex:195`) yields
   $$(C_A f)(\rho_0 e^{i\theta}) = -2 \int_{\rho_0}^R (-F'(\rho))\,d\rho = 2\bigl(F(R) - F(\rho_0)\bigr) = -2 F(\rho_0),$$
   rather than $+2 F(\rho_0)$. Norm attainment of the extremizer is unaffected because $\lvert -2 F(\rho_0)\rvert = 2\lvert F(\rho_0)\rvert$. `Papers.arxiv_2602_13734.annulusCauchyOp_extremizer_eq` proves $(C_A f)(\rho e^{i\theta}) = -2 F(\rho)$ in $L^2(A(r, R))$, and `Papers.arxiv_2602_13734.annulusCauchyOp_extremizer_attains_norm` proves $\|C_A f\| = \|C_A\|\|f\|$.

## Source & Attribution

- **Title**: *The $L^2$-Norm of the Cauchy transform on circular annuli*
- **Author**: David Kalaj
- **Source**: `arXiv:2602.13734v1` (https://arxiv.org/abs/2602.13734), *Mathematika*, DOI: https://doi.org/10.1112/mtk.70114
- **Original copyright & license**: Copyright (c) 2026 the author(s), licensed under **CC BY 4.0** (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications**: Mathematical definitions, statements, and proofs have been translated and formalized in Lean 4 as an AI-generated adapted work. No endorsement by the original author is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2602_13734` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Complex.openAnnulus`, `Complex.closedAnnulus`, `TauCeti.openAnnulus`, `TauCeti.cauchyTransform`, `TauCeti.wirtingerDeriv`, `TauCeti.conjWirtingerDeriv`, `Real.besselJ`, `Real.besselJNatZero`, `Real.besselYInt`, `ODE.IsSturmLiouvilleSolOn`, `ODE.IsPruferSolOn`, `TauCeti.PDE.weakSolutionDirichlet`, `TauCeti.PDE.firstDirichletEigenvalue`, `TauCeti.W12Complex`, `TauCeti.mixedSubmodule`).

| Module | Role |
| :--- | :--- |
| `Papers/arxiv-2602.13734/Defs.lean` | Planar/radial $L^2$ spaces, bounded Cauchy transform `cauchyTransformL2` / `annulusCauchyOp`, Sturm–Liouville & mixed ND eigenvalue predicates, Bessel determinants and smallest positive roots `kappaFirst` and `dirichletBesselRoot`, Euclidean Dirichlet eigenvalue bridge `domainFirstDirichletEigenvalue`. |
| `Papers/arxiv-2602.13734/HardyOps.lean` | Bounded weighted radial Hardy integral operators $T_m$ (`hardyOpPos`, $m \ge 1$) and $S_m$ (`hardyOpNonpos`, $m \le 0$). |
| `Papers/arxiv-2602.13734/CauchyLowerBound.lean` | Introduction spectral lower bound Proposition (`cauchyTransformL2_norm_sq_div_four_ge`, `cauchyTransformL2_adjoint_comp_norm_ge`), Section 3 `dirichletCauchyOp`, exact norm $1/(2\sqrt{\lambda_1})$, normalized $2/\sqrt{\lambda_1}$, disproof of $2/\sqrt{\lambda_1}$, and Remark `rem:Normalization`. |
| `Papers/arxiv-2602.13734/FourierModes.lean` | Polar Fubini on `Complex.openAnnulus`, Lemma `lem:mode-action` (`annulusCauchyOp_modeProfile`), isometric angular Fourier mode embeddings, Parseval completeness, block-diagonal norm reduction, and adjoint duality $S_m^* = -T_{1-m}$. |
| `Papers/arxiv-2602.13734/BesselPrufer.lean` | Prüfer polar reconstruction from `ODE.IsSturmLiouvilleSolOn`, strict phase monotonicity, Bessel–Sturm–Liouville characterization, ground-state positivity, dilation scaling, disk comparison $j_{0,1} < \kappa_1(r, 1)$, and $r \to 0^+$ limits $\kappa_1(r, 1) \to j_{0,1}$ and $k_1(r, 1) \to j_{0,1}$. |
| `Papers/arxiv-2602.13734/HardySturmLiouville.lean` | Lemma `lem:hardy-m` (Rayleigh quotient, Euler–Lagrange first variation, 1D Picone inequality, $\|T_m\| = 2/\sqrt{\mu_m}$), Lemma `lem:bessel-m`, Lemma `lem:monotone` ($\mu_1 \le \mu_m$), and $\|C_{A(r, R)}\| = 2/\kappa_1$. |
| `Papers/arxiv-2602.13734/AnnulusEigenvalues.lean` | 2D radial/polar Laplacian, classical and weak (`TauCeti.mixedSubmodule`) mixed Neumann–Dirichlet eigenvalue $\mu_1^{ND}(r, R) = \kappa_1^2$, 2D Dirichlet eigenvalue $\lambda_1(A(r, R)) = k_1^2$, and Section 3 annular Dirichlet–Cauchy norms. |
| `Papers/arxiv-2602.13734/MainResults.lean` | Theorems `thm:norm-annulus` and `thm:intro-main`, Remark `rem:extremizer-annulus`, Remark `rem:graph-scaling`, Anderson–Hinkkanen unit-disk theorem $\|C_{\mathbb{D}}\| = 2/j_{0,1}$, Figure 2 $r \to 0^+$ limit, and concrete joint non-vacuity witness `nonvacuity_annulus_half_two` on $A(1/2, 2)$. |
| `Papers/arxiv-2602.13734.lean` | Top-level entrypoint re-exporting all modules of the paper. |

## Paper-to-Lean Map

| Paper item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2602_13734.*`) | Status |
| :--- | :--- | :--- |
| Intro Proposition (`main.tex:105–114`) | `cauchyTransformL2_adjoint_comp_norm_eq`, `cauchyTransformL2_norm_sq_div_four_ge`, `cauchyTransformL2_adjoint_comp_norm_ge`, `cauchyTransformL2_norm_ge_two_div_sqrt` | Proved (generalized to any nonempty bounded open $\Omega \subset \mathbb{C}$) |
| Anderson–Hinkkanen unit-disk norm & equality (`main.tex:116–128, 536–540`) | `norm_unitDiskCauchyOp`, `unitDiskCauchyOp_norm_sq_div_four`, `unitDiskFirstDirichletEigenvalue_eq`, `unitDisk_cauchyLowerBound_equality` | Proved |
| Theorem `thm:intro-main` (`main.tex:141–154`) | `thm_intro_main`, `firstMixedNDEigenvalue_eq_kappaFirst_sq`, `isMixedNDEigenvalue_kappaFirst_sq`, `isWeakMixedNDEigenvalue_kappaFirst_sq` | Proved (classical + weak Sobolev) |
| Lemma `lem:mode-action` (`main.tex:180–218`) | `cauchyTransform_modeFun_eq_pos`, `cauchyTransform_modeFun_eq_nonpos`, `annulusCauchyOp_modeProfile`, `annulusCauchyOp_modeProfile_pos`, `annulusCauchyOp_modeProfile_nonpos` | Proved |
| Lemma `lem:hardy-m` (`main.tex:220–311`) | `norm_annulusCauchyOp_comp_modeEmbed_pos`, `hardy_rayleigh_quotient_eq`, `hasDerivAt_slEnergy_variation`, `isSLEigenfunction_of_first_variation_zero`, `norm_hardyOpPos_eq_two_div_sqrt_firstSLEigenvalue` | Proved |
| Lemma `lem:bessel-m` (`main.tex:332–361`) | `isSLEigenvalue_sq_iff_besselMixedDet_eq_zero`, `firstSLEigenvalue_eq_kappaFirst_sq`, `norm_hardyOpPos_eq_two_div_kappaFirst` | Proved |
| Lemma `lem:monotone` (`main.tex:363–403`) | `radial_weighted_energy_transform`, `firstSLEigenvalue_one_le`, `kappaFirst_one_le`, `norm_hardyOpPos_le_one`, `iSup_norm_hardyOpPos_eq_one` | Proved |
| Theorem `thm:norm-annulus` (`main.tex:406–452`) | `thm_norm_annulus`, `norm_annulusCauchyOp_characterization`, `annulusCauchyOp_extremizer_eq` | Proved (see Formalization Notes) |
| Remark `rem:extremizer-annulus` (`main.tex:453–484`) | `extremizerProfile`, `hasDerivAt_extremizerProfile`, `hasDerivAt_extremizerProfile_left`, `exists_extremizerProfile_pos`, `annulusCauchyOp_extremizer_attains_norm` | Proved |
| Remark `rem:graph-scaling` (`main.tex:495–541`) | `norm_annulusCauchyOp_scale`, `tendsto_norm_annulusCauchyOp_nhdsGT_zero`, `norm_annulusCauchyOp_lt_unitDisk` | Proved |
| Section 3 Dirichlet eigenvalue `eq:k1def`–`eq:kEqGeneral` & Figure 2 (`main.tex:573–580, 601–612`) | `annulusFirstDirichletEigenvalue_eq_dirichletBesselRoot_sq`, `sqrt_annulusFirstDirichletEigenvalue`, `dirichletBesselRoot_scale`, `tendsto_dirichletBesselRoot_nhdsGT_zero`, `tendsto_norm_normalizedDirichletCauchyOp_nhdsGT_zero`, `tendsto_norm_dirichletCauchyOp_nhdsGT_zero` | Proved |
| Theorem `thm:KalajNorm` (`main.tex:582–587`) | `norm_dirichletCauchyOp_annulus_ne_two_div` (disproof), `norm_dirichletCauchyOp_annulus` (sharp $1/(2 k_1)$), `norm_normalizedDirichletCauchyOp_annulus` ($2/k_1$ for $-4\mathcal{C}_A$) | Refuted & repaired (see Formalization Notes) |
| Remark `rem:Normalization` (`main.tex:589–599`) | `norm_smul_dirichletCauchyOp`, `norm_two_smul_dirichletCauchyOp`, `norm_sqrt_two_smul_dirichletCauchyOp`, `norm_neg_four_smul_dirichletCauchyOp` | Proved |

## Verification

Build, lint, and audit from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2602_13734'
```
