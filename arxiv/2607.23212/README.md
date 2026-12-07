# Parametric Sensitivity of POD Reduced-Order Models for Semilinear Evolution Equations (`arXiv:2607.23212`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical results in `arXiv:2607.23212`,
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom
axioms or megatheorems.

## Formalization Notes

None. Every mathematical definition, lemma, theorem, and Appendix A PDE verification in
`arXiv:2607.23212` holds as stated under standard Lean axioms.

## Source & Attribution

- **Title**: *Parametric Sensitivity of POD Reduced-Order Models for Semilinear Evolution Equations with Applications to G-Equations*
- **Author(s)**: Shengbo Ma, Luhao Xue, Zhiwen Zhang
- **Copyright**: Copyright © 2026 Shengbo Ma, Luhao Xue, Zhiwen Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23212 (`arXiv:2607.23212v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Formalized version**: `arXiv:2607.23212` (`ex_article_V5_26pages.tex`).
- **Axiomatic foundation**: Proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external megatheorems.
- **Namespace**: Every declaration in `Papers/arxiv_2607_23212/` is isolated inside `namespace Papers.arxiv_2607_23212` and re-exported through `Papers/arxiv_2607_23212.lean`.
- **Mathematical coverage**:
  1. **Abstract Gelfand-triple formulation and regularity bridges (`ProblemSettings.lean`)**: uniform time grids and discrete backward differences, continuity moduli and combined parameter modulus $\rho_{\mathcal{P}}$, bilinear assumptions (A1)–(A3) and cross-space nonlinear assumptions (F1)–(F2), uniform compactness bounds ($\underline{\kappa}_{\mathcal{P}} > 0$, $\overline{L}_{F,\mathcal{P}}$, $M_{\mathcal{P}}$, $E_{\mathcal{P}}$, $\Lambda_{\mathcal{P}}$), weak evolution solutions in $W(0, T; V)$ (`TauCeti.EvolutionSpace`), regular solutions in $W^{2,2}(0, T; H) \cap C([0, T]; V)$, continuous energy identities, and integral-remainder Taylor bounds for discrete backward time differences.
  2. **POD basis construction, Ritz projection bounds, and Backward Euler–Galerkin scheme (`PodDiscretization.lean`)**: augmented $2m + 1$ snapshot ensembles, Sirovich correlation eigenvalue-rank correspondence and empirical projection optimality, Ritz projections and Lemma 3.4 (`pod_ritz_solution_error`, `pod_ritz_derivative_error`), Backward Euler–Galerkin scheme (`IsPodGalerkinScheme`), coordinate mass/stiffness/nonlinear matrix equivalence, and step existence/uniqueness via Zarantonello's theorem (`existsUnique_podGalerkinStep`, `podGalerkinSol`).
  3. **Parametric sensitivity analysis (`Sensitivity.lean`)**: time-step stability conditions (`IsSensitivityStepStable`, `IsPodErrorStepStable`, `IsTimeStepStable`), Lemma 3.1 (`exact_solution_sensitivity`), Lemma 3.2 (`pod_solution_sensitivity`), dimension- and step-independent uniform $L^2(0, T; V)$ bounds (`exact_solution_uniform_L2V_bound`, `pod_solution_uniform_L2V_bound`), and Theorem 3.3 (`pod_parametric_sensitivity_explicit`, `pod_parametric_sensitivity`).
  4. **Reference POD error and main parametric error bound (`MainError.lean`)**: Theorem 3.5 (`pod_reference_error_explicit`, `pod_reference_error`) with $\widetilde{C}$ independent of $\ell$ and $m$, Theorem 3.6 (`pod_parametric_error_explicit`, `pod_parametric_error`), and a concrete non-degenerate joint PDE instantiation (`exists_joint_main_theorem_witness`) on $\dot{H}^1_{\mathrm{per}}([0, 1]^2) \hookrightarrow L_0^2([0, 1]^2)$.
  5. **Verification of theoretical assumptions for PDE models (`DirichletConvectionDiffusion.lean`, `ViscousGEquation.lean`, `StrainGEquation.lean`)**:
     - Example 1 (`DirichletConvectionDiffusion.lean`): homogeneous Dirichlet convection–diffusion equation on $\Omega = (0, 1)^2$ modeled on `TauCeti.W1p0 volume cdDomain 2`, verifying divergence-free skew-symmetry, Poincaré coercivity ($\kappa(\mu) = \mu / 2$), and conditions (A1)–(A3) and (F1)–(F2).
     - Example 2 (`ViscousGEquation.lean`): mean-free viscous G-equation on $\dot{H}^1_{\mathrm{per}}([0, 1]^2) \hookrightarrow L_0^2([0, 1]^2)$ with cellular flow $\vec{V}_0(x, y) = (-\sin 2\pi x \cos 2\pi y, \cos 2\pi x \sin 2\pi y)^\top$, verifying (A1)–(A3) and (F1)–(F2) for both the Markstein-number perturbation ($\rho_{\mathcal{P}}(\delta) = O(\delta)$) and the nonlinear Hölder flow-amplitude parameterization $A(\mu) = A_0 + c_A |\mu - \mu_0|^\gamma$, $0 < \gamma < 1$ ($\rho_{\mathcal{P}}(\delta) = O(\delta^\gamma)$).
     - Example 3 (`StrainGEquation.lean`): global Lipschitz bound $|q_M(p) - q_M(q)| \le 3 \|M\| \|p - q\|$ for the normalized quadratic strain quotient $q_M(p) = \langle p, M p \rangle / \|p\|$, periodic strain cellular flow $\vec{V}(x, y) = A(-\cos 2\pi x \sin 2\pi y, \sin 2\pi x \cos 2\pi y)^\top$ with sharp Jacobian bound $\|D\vec{V}\|_{L^\infty} = 2\pi |A|$, and verification of (A1)–(A3) and (F1)–(F2) for the mean-free viscous strain G-equation.
  - Empirical finite-difference / WENO5 timing tables and numerical plots in Section 4 are computational illustrations rather than mathematical theorems; the structural PDE verifications and benchmark parameter configurations from Section 4 and Appendix A are formalized in the three application modules above.
