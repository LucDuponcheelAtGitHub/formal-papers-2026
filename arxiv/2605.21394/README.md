# Similarity Solutions for the Flux-limited Keller--Segel System with Time-Varying Chemical Decay Rate (`arXiv:2605.21394v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Lie symmetry analysis, equivalence-group classification, group classification of time-varying decay rates, optimal systems of one-dimensional subalgebras, and invariant similarity reductions for the `(1+1)`-dimensional flux-limited Keller--Segel (FLKS) chemotaxis system with logistic cell growth.

## Formalization Notes

The notes below record the mathematical discrepancies identified between the compiled LaTeX source (`Flux-limited_KS_3.tex`, `arXiv:2605.21394v2`) and the verified Lean 4 theorems, together with compiling counterexamples and amended formulations. All claims below concern the compiled LaTeX body strictly before `\end{document}`.

---

### 1. Typographical Discrepancies in the Unsimplified Determining System (Section 3.4)

- **Compiled location**: `Flux-limited_KS_3.tex`, Section 3.4, Equation (9) (lines 375--387).
- **Note**: For a projectable smooth generator with affine fiber components $\eta = A(x,t) u + B(x,t)$ and $\phi = C(x,t) v + E(x,t)$, four lines in the intermediate unsimplified list (9) contain sign or missing-term misprints compared with the exact second-prolongation expansion of Equations (5) and (6) on $\{\Delta_1 = 0, \Delta_2 = 0\}$:
  1. Line 2 prints $\zeta_t - 2 D A_x = 0$, whereas the exact coefficient of $u_x$ in the first invariance equation is $\zeta_t + 2 D A_x - D \zeta_{xx} = 0$ (which reduces to $\zeta_t + 2 D A_x = 0$ once $\zeta_{xx} = 0$).
  2. Line 4 prints $A_t - r \xi_t + r A = 0$, whereas the exact coefficient of $u$ (using $A + \xi_t = 0$ from the $u^2$-coefficient) is $A_t - D A_{xx} - r \xi_t + E_{xx} = 0$.
  3. Line 7 prints $C_{xx} - \tau C_t - \xi \kappa_t(t) = 0$, omitting the term $-\kappa(t)\xi_t$ arising from substituting $v_t = (v_{xx} - \kappa(t)v + u)/\tau$ into $\tau \phi^t$; the exact coefficient of $-v$ is $C_{xx} - \tau C_t - \kappa(t)\xi_t - \xi \kappa_t(t) = 0$.
  4. Line 8 prints $A - C + \tau C_t + \kappa(t)\xi_t = 0$, whereas the exact coefficient of $-u$ in the second invariance equation is simply $A - C + \xi_t = 0$.
- **Downstream impact & scope of counterexamples**: None of these intermediate misprints propagate to Section 3.5 or Section 4, because Equation (10) ($C - \zeta_x = 0$, $\xi_t - \zeta_x = 0$) and $2\zeta_x - \xi_t = 0$ independently force $\zeta_x = \xi_t = C = 0$ and hence $A = B = 0$, after which all reduced equations match the paper. Note also that lines 2 and 4 come from Equation (5) (which alone already forces $\zeta_x = \xi_t = A = 0$ on genuine solutions, so lines 2 and 4 are polynomial extraction discrepancies in the unsimplified coefficients of $u_x$ and $u$), whereas lines 7 and 8 come from Equation (6) and admit explicit counterexamples on $\{\Delta_2 = 0\}$ below.
- **Compiling counterexamples** (`Papers/arxiv_2605_21394/DeterminingEquations.lean`):
  - `Papers.arxiv_2605_21394.errata_det_remaining_counterexample` (using `errataRemainingCounterexampleVF`, $X = t\partial_t + \frac{1}{2}x\partial_x - u\partial_u$, with $D = \tau = r = K = 1$ and $\kappa \equiv 0$): proves that $X$ annihilates the second invariance equation on every solution $2$-jet $\{\Delta_2 = 0\}$ while the printed line 8 expression evaluates to $-1 \ne 0$.
  - `Papers.arxiv_2605_21394.errata_det_remaining_pos_decay_counterexample` (using `errataPosDecayCounterexampleVF`, $X = t\partial_t + \frac{1}{2}x\partial_x - (t+1)u\partial_u - tv\partial_v$, with $D = \tau = r = K = 1$ and strictly positive $\kappa \equiv 1$): proves that $X$ annihilates the second invariance equation identically on $\{\Delta_2 = 0\}$ while the printed line 7 and line 8 expressions evaluate to $1 \ne 0$ and $-1 \ne 0$.
- **Formalized statement**: `Papers.arxiv_2605_21394.affine_determining_system_of_flks_symmetry` proves the exact unsimplified system for every smooth projectable point symmetry.

---

### 2. Literal Kernel-Extension Criterion in Theorem 2 (Section 4.6)

- **Compiled location**: `Flux-limited_KS_3.tex`, Section 4.6, Theorem 2 (lines 682--698).
- **Note**: Theorem 2 literally states that the maximal Lie invariance algebra $\mathcal{A}^{\max}(\kappa)$ is larger than the ordinary kernel algebra $\mathcal{A}^{\ker}$ if and only if $\kappa(t) = \kappa_0$ is constant. However, as established earlier in Section 4.2 (Theorem 1), the ordinary kernel algebra is $1$-dimensional, $\mathcal{A}^{\ker} = \langle \partial_x \rangle$ (`kernelSymmetryAlgebra_eq_span_spaceTransGen` and `posKernelSymmetryAlgebra_eq_span_spaceTransGen`), whereas every fixed smooth member already admits the $2$-dimensional Abelian generic algebra $\mathfrak{g}^{\mathrm{gen}}_\kappa = \langle \partial_x, G_\kappa \rangle$ (`genericSymmetrySubalgebra_le_maximalSymmetryAlgebra`), where $G_\kappa = \Theta_\kappa(t)\partial_v$. Consequently, $\mathcal{A}^{\ker} < \mathcal{A}^{\max}(\kappa)$ holds strictly for every smooth $\kappa$, including strictly positive nonconstant decay rates.
- **Compiling counterexample** (`Papers/arxiv_2605_21394/GroupClassification.lean`):
  - `Papers.arxiv_2605_21394.errata_thm2_literal_kernel_false`: for $D = \tau = r = K = 1$ and the strictly positive nonconstant smooth decay rate $\kappa(t) = e^t$, proves $\forall t,\; 0 < e^t$, $\neg\exists \kappa_0,\; \exp = (\lambda \_ \mapsto \kappa_0)$, $G_{\exp} \in \mathcal{A}^{\max}(\exp)$, $G_{\exp} \notin \mathcal{A}^{\ker}$, $G_{\exp} \notin \mathcal{A}^{\ker}_+$, and hence both $\mathcal{A}^{\ker} < \mathcal{A}^{\max}(\exp)$ and $\mathcal{A}^{\ker}_+ < \mathcal{A}^{\max}(\exp)$.
- **Amended theorems**:
  - `Papers.arxiv_2605_21394.genericSymmetrySubalgebra_lt_maximalSymmetryAlgebra_iff`: $\mathfrak{g}^{\mathrm{gen}}_\kappa < \mathcal{A}^{\max}(\kappa) \iff \exists \kappa_0,\; \kappa = (\lambda \_ \mapsto \kappa_0)$.
  - `Papers.arxiv_2605_21394.finrank_maximalSymmetryAlgebra_eq_three_iff`: $\dim_{\mathbb{R}} \mathcal{A}^{\max}(\kappa) = 3 \iff \exists \kappa_0,\; \kappa = (\lambda \_ \mapsto \kappa_0)$.
  - `Papers.arxiv_2605_21394.flks_group_classification_dichotomy`: full three-case classification dichotomy (nonconstant $2$D Abelian, nonzero constant $3$D non-Abelian solvable, zero constant $3$D Abelian).

## Source & Attribution

- **Title**: *Similarity Solutions for the Flux limited Keller Segel System with Time Varying Chemical Decay Rate*
- **Author(s)**: Ahmed Abbas Jaber Al Furaiji, Ghorbanali Haghighatdoost, Mustafa Bazghandi
- **Copyright**: Copyright © 2026 Ahmed Abbas Jaber Al Furaiji, Ghorbanali Haghighatdoost, Mustafa Bazghandi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21394 (`arXiv:2605.21394`, formalized revision `arXiv:2605.21394v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes Sections 1--6 of `Flux-limited_KS_3.tex` (`arXiv:2605.21394v2`) for smooth point transformations and smooth decay rates `κ : ℝ → ℝ` on `ℝ × ℝ` with fixed positive parameters `D, τ, r, K > 0`, as in the paper's fixed-parameter class `K`. Section 7 (conclusion/prose summary) contains no new mathematical claims beyond Sections 1--6.
- **Discrepancies noted**: Two source-paper discrepancies in intermediate Section 3.4 equations and the literal wording of Section 4.6 Theorem 2 are documented with compiling counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2605_21394.lean](Papers/arxiv_2605_21394/) — Root re-export of all paper modules.
- [Defs.lean](Papers/arxiv_2605_21394/Defs.lean) — Algebraic flux limiter `fluxLimiter` (`F(p) = p / √(1 + p²)`), exact first and second derivatives, Pythagorean independence (`flux_three_term_indep`, `flux_linear_indep`, `flux_even_three_term_indep`), 2-jet PDE operator `flksJet2`, classical divergence-form predicate `IsClassicalFlksSolution`, `C²` equivalence `flksJet2_sysJet2Ext_pairField_eq_zero_iff`, integrating factor `decayFactor`, canonical smooth generators (`spaceTransGen`, `timeTransGen`, `depVTransGen`, `gaugeGen`, `constGaugeGen`), Lie brackets, and model Lie subalgebras `genericSymmetrySubalgebra` (`genericBasis`) and `constDecaySymmetrySubalgebra` (`constDecayBasis`).
- [EquivalenceGroup.lean](Papers/arxiv_2605_21394/EquivalenceGroup.lean) — Group `EquivTransform` (`(ε x + δ, t + β, u, v)` with `ε² = 1`), covariance of `flksJet2` and `IsClassicalFlksSolution`, flux-limiter scaling rigidity (`fluxLimiter_scaling_rigidity`), classification of projectable and diagonal equivalence transformations (`isFlksEquivalenceTransform_iff_exists_equivTransform`, `isFlksDiagonalEquivalence_iff_exists_equivTransform`), uniqueness of `transformedKappa`, and inequivalence of distinct constant decay rates (`not_exists_equivTransform_const_ne`).
- [DeterminingEquations.lean](Papers/arxiv_2605_21394/DeterminingEquations.lean) — Second-prolongation formulas (`prolong2Action_flksJet2_zero`, `prolong2Action_flksJet2_one`), symmetric 2-jet elimination `mkSolutionSymmJet2`, projectability (`isProjectable_of_flks_symmetry`), uncoupling and affine fiber form (`uncoupling_and_second_dep_partials_of_flks_symmetry`, `exists_affine_eta_of_flks_symmetry`), corrected determining equations (`affine_determining_system_of_flks_symmetry`), classifying relation `c₁ κ'(t) = 0` (`determining_equations_solution`, `isSystemPde2SymmetryOn_of_determining`), and counterexamples to Section 3.4 (`errata_det_remaining_counterexample`, `errata_det_remaining_pos_decay_counterexample`).
- [GroupClassification.lean](Papers/arxiv_2605_21394/GroupClassification.lean) — ODE uniqueness `eq_const_mul_decayFactor_iff_ode`, full characterization `isSystemPde2SymmetryOn_flksJet2_iff`, maximal Lie invariance algebra `maximalSymmetryAlgebra`, ordinary kernels `kernelSymmetryAlgebra` and `posKernelSymmetryAlgebra` (both equal to `⟨∂_x⟩`), solvable non-Abelian structure for `κ₀ ≠ 0` (`derivedSeries_constDecaySymmetrySubalgebra_one`, `derivedSeries_constDecaySymmetrySubalgebra_two`, `center_constDecaySymmetrySubalgebra_eq`), amended Theorem 2 (`genericSymmetrySubalgebra_lt_maximalSymmetryAlgebra_iff`, `finrank_maximalSymmetryAlgebra_eq_three_iff`), full three-case dichotomy `flks_group_classification_dichotomy`, counterexample `errata_thm2_literal_kernel_false`, and equivalence-group conjugation isomorphism (`equivTransformLieEquiv`, `EquivTransform.maximalSymmetryAlgebraEquiv`).
- [OptimalSystems.lean](Papers/arxiv_2605_21394/OptimalSystems.lean) — Connected and reflection-extended 1D optimal subalgebra systems for generic 2D Abelian algebras (`isOptimalOneDimSystem_genericConnected`, `isOptimalOneDimSystem_genericExtended`), constant nonzero decay (`isOptimalOneDimSystem_constConnected`, `isOptimalOneDimSystem_constExtended`), zero decay (`isOptimalOneDimSystem_zeroDecayConnected`, `isOptimalOneDimSystem_zeroDecayExtended`), and conjugacy separation/merging (`not_areConjugateUnder_constConnected_add_sub`, `areConjugateUnder_constExtended_add_sub`, `not_areConjugateUnder_constConnected_timeSpace_of_ne`, `areConjugateUnder_constExtended_timeSpace_neg`, `not_isOptimalOneDimSystem_constConnected_zero`).
- [SymmetryReductions.lean](Papers/arxiv_2605_21394/SymmetryReductions.lean) — Invariant-surface characterizations, spatially homogeneous solutions (`homogeneousLogisticU`, `homogeneousChemoV`, `isClassicalFlksSolution_homogeneous`), spatially affine mixed solutions (`mixedChemoV`, `isClassicalFlksSolution_mixed`), pure gauge nonexistence of invariant graph solutions and finite gauge shifts (`not_isInvariantSurface_gaugeGen`, `isClassicalFlksSolution_add_gauge`), stationary and traveling-wave ODE reductions (`IsStationaryFlksOdeSolution`, `IsTravelingWaveFlksOdeSolution`), nonlocal reaction integral (`travelingWaveFluxExpr_sub_eq_neg_integral`, `travelingWaveFluxExpr_lt_of_logistic`), and positivity/carrying-capacity bounds.

## Supporting Shared Carriers

- `PaperLib.Geometry.Manifold.JetBundle.SystemVectorField` (`Manifold.SystemPdeVectorField`, `Manifold.SmoothSystemPdeVectorField`, `Manifold.SystemJet2`, `Manifold.sysJet2Ext`, `Manifold.IsSymmSysJet2`)
- `PaperLib.Geometry.Manifold.JetBundle.SystemPdeSymmetry` (`Manifold.IsSystemPde2SymmetryOn`, `Manifold.smoothSystemSymmetrySubmodule`, `Manifold.SystemPdeVectorField.IsInvariantSurface`)
- `PaperLib.Algebra.Lie.OptimalSubalgebra` (`LieSubalgebra.IsAutSubgroup`, `LieSubalgebra.AreConjugateUnder`, `LieSubalgebra.IsOptimalSubalgebraSystem`, `LieAlgebra.oneDimSubalgebra`, `LieAlgebra.IsOptimalOneDimSystem`)
- `PaperLib.Algebra.Lie.ProjectiveOptimalSystem` (`LieAlgebra.schubertOneDimSet`, `LieAlgebra.twoDimProjectiveVecSet`)
