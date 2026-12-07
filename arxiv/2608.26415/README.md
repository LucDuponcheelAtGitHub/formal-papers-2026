# Stability of Equilibria of an Aggregation-Diffusion Energy on the Sphere

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Stability of equilibria of an aggregation-diffusion energy on sphere*
(`arXiv:2608.26415v1`) under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The items below document mathematical inaccuracies identified in the compiled LaTeX source
`main.tex` (`arXiv:2608.26415v1`) during formalization in
Lean 4, together with explicit counterexample witnesses and verified proofs of the sharp statements
in `Papers/arxiv_2608_26415/`.

1. **Proposition 2.1 (`\label{prop:stab-unif}`, `main.tex` lines 322–330; citing Fetecau–Park–Vaidya
   2025, Proposition 3.1): instability of the uniform distribution at `κ = κ₁` when `2 < m < 3`.**
   - **Original claim**: Proposition 2.1 states that the uniform distribution $\rho_u$ is stable
     for $\kappa \le \kappa_1$ and unstable for $\kappa > \kappa_1$, across all $m > 1$.
   - **Note**: At the threshold $\kappa = \kappa_1$, the quadratic second variation vanishes
     along first-harmonic perturbations $\psi(x) = \langle w, x \rangle$ ($w \neq 0$) and the
     cubic third variation vanishes by antipodal symmetry. Expanding the symmetric Bregman term
     to fourth order yields
     $$\frac{1}{2(m - 1)} \Big((u + \varepsilon s)^m + (u - \varepsilon s)^m - 2u^m - m(m - 1)u^{m - 2}\varepsilon^2 s^2\Big) = \frac{m(m - 2)(m - 3)}{24}\, u^{m - 4}\varepsilon^4 s^4 + o(\varepsilon^4),$$
     whose sign is strictly negative whenever $2 < m < 3$. Consequently, $\rho_u$ is
     directionally unstable at $\kappa = \kappa_1$ for all $2 < m < 3$ and $d \ge 1$.
   - **Counterexample & sharp characterization**: On `UnitSphere 2` with $m = 5 / 2$ and
     $\kappa = \kappa_1$, `erratum1_uniform_kappa1_unstable_witness` in
     `EquilibriumStability.lean` (via `uniformDensity_isUnstable_at_kappa1_of_two_lt_lt_three` in
     `UniformStability.lean`) exhibits the explicit first-harmonic perturbation
     $x \mapsto \langle x_0, x \rangle$ strictly decreasing the free energy for all small
     $\varepsilon > 0$. The exact directional stability and instability characterizations across all
     $m > 1$ and $\kappa > 0$ are proved in `uniformDensity_isStable_iff` and
     `uniformDensity_isUnstable_iff`.

2. **Theorem 5.1(c) (`\label{thm:minF}`, `main.tex` line 1768): attainment of the infimum of
   $\mathcal{F}$ over the admissible cone $\mathcal{A}$ for strictly supported equilibria.**
   - **Original proof step**: In the proof of Theorem 5.1(c) (`main.tex` line 1768), the paper
     states that when $\rho$ is strictly supported, $\psi_{x_0}, \psi_{x_1} \in \tilde{\mathcal{A}}
     \setminus \mathcal{A}$ implies the minimum of $\mathcal{F}$ over $\mathcal{A}$ is never
     achieved in $\mathcal{A}$, and hence $\mathcal{F}[\psi] > \kappa / m$ for every
     $\psi \in \mathcal{A}$.
   - **Note**: For any consistent strictly cap-supported equilibrium $\rho$ on a closed cap
     of colatitude $\varphi \in (0, \pi)$, the boundary value satisfies
     $\cos\varphi < B(\rho) / A(\rho)$ (`cos_lt_momentB_div_momentA_of_strictSupport`). Hence
     the antipodal axial perturbation $-\psi_{x_0}(x) \propto \rho(x)^{2 - m}(B(\rho)/A(\rho) -
     \langle x_0, x \rangle)$ is bounded below by $c\,\rho(x)^{2 - m}$ on the support, so small
     positive multiples $\alpha\,\psi_{-x_0}$ belong to $\mathcal{A}$ and satisfy
     $\mathcal{F}[\alpha\,\psi_{-x_0}] = \mathcal{F}[\psi_{x_0}]$. Whenever
     $\mathcal{F}[\psi_{x_0}] \le \mathcal{F}[\psi_{x_1}]$ (in particular at the saddle-node
     point $\kappa = \kappa_3$, where $\mathcal{F}[\psi_{x_0}] = \mathcal{F}[\psi_{x_1}] = \kappa_3 / m$),
     the minimum of $\mathcal{F}$ over $\mathcal{A}$ **is** achieved in $\mathcal{A}$ by
     $\alpha\,\psi_{-x_0}$.
   - **Counterexample & valid proof of Theorem 5.1(c)**: On `UnitSphere 2` with $m = 5 / 2$ and
     $\kappa = \kappa_3$, `erratum2_strictSupport_antipodal_attainment_witness` in
     `EquilibriumStability.lean` (via `exists_smul_psiDir_neg_axis_mem_admissibleSet` in
     `SecondOrderApproximation.lean`) exhibits $\alpha\,\psi_{-x_0} \in \mathcal{A}$ attaining
     $\mathcal{F} = \kappa_3 / m$. Theorem 5.1(c) itself remains true as stated and is proved
     unconditionally in `isStable_of_min_calF_eq_of_strictSupport` (and
     `isStrictlyStable_of_min_calF_eq_of_strictSupport_of_ne_two` for $m \neq 2$):
     - when $1 < m < 2$ or $\mathcal{F}[\psi_{x_1}] < \mathcal{F}[\psi_{x_0}]$, any
       $\mathcal{A}$-minimizer must have axial coefficient $a < 0$
       (`neg_coeff_of_mem_admissibleSet_calF_eq_min`), contradicting $a = 0$ and proving strict
       non-attainment in $\mathcal{A}$ (`calF_gt_of_mem_admissibleSet_of_ortho_lt_axis`);
     - when $m = 2$, the second-order expansion is exact;
     - when $2 < m$ and $\mathcal{F}[\psi_{x_0}] = \mathcal{F}[\psi_{x_1}] = \kappa / m$, the
       negative axial coefficient $a < 0$ makes $\varepsilon\,\psi_1 \ge \rho$ on half of a thin
       anisotropically reflected shell near the cap boundary $\partial\,\mathrm{supp}(\rho)$,
       producing a positive $O(\varepsilon^{(2m - 1)/(m - 1)})$ fractional energy contribution that
       dominates the $O(\varepsilon^3)$ negative third-order remainder in the interior.

## Source & Attribution

- **Title**: *Stability of equilibria of an aggregation-diffusion energy on sphere*
- **Author(s)**: Razvan C. Fetecau, Hansol Park
- **Copyright**: Copyright © 2026 Razvan C. Fetecau, Hansol Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.26415 (`arXiv:2608.26415v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Formalization Scope & Architecture

- **Namespace**: Every declaration in `Papers/arxiv_2608_26415/` resides strictly inside
  `namespace Papers.arxiv_2608_26415`.
- **Canonical carriers**: Built directly over Mathlib, `TauCeti`, and `PaperLib` spherical
  geometry (`AmbientSpace d := EuclideanSpace ℝ (Fin (d + 1))`,
  `UnitSphere d := Metric.sphere (0 : AmbientSpace d) 1`,
  `sphereMeasure d := (volume : Measure (AmbientSpace d)).toSphere`, `TauCeti.roundSphereVolume`,
  `TauCeti.Probability.uniformSphereMeasure`, `TauCeti.Analysis.SpecialFunctions.Beta`, and
  `PaperLib.Geometry.Sphere.{CapVolume,LinearIsometry}`).
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero
  megatheorems and zero external assumptions are introduced.
- **Faithful mathematical corrections**: Two mathematical oversights in `arXiv:2608.26415v1` are
  documented in `## Formalization Notes`, accompanied by explicit counterexample
  witnesses and verified complete proofs of the sharp statements (see
  `uniformDensity_isUnstable_at_kappa1_of_two_lt_lt_three` and
  `isStrictlyStable_of_min_calF_eq_of_strictSupport_of_ne_two`).
- **Non-theorem figures**: Three illustrative numerical plots in the source archive
  (`fig:m12-srho`, `fig:HF-mg2`, `fig:m35-splot`, whose figure PDFs are not bundled with the
  LaTeX source) illustrate the proven analytical curves and have no independent mathematical
  theorems.

## Module Map

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| `SphereMeasure.lean` | §§1–2, Appendices A–B | `AmbientSpace`, `UnitSphere`, `sphereMeasure`, `reflectOrthogonal`, `closedCap`, `integral_sphereMeasure_zonal`, `setIntegral_closedCap_zonal` |
| `Defs.lean` | §§1–2, §4 | `IsProbDensity`, `IsFiniteEnergyDensity`, `energy`, `firstVarExpr`, `uniformDensity`, `kappa1`, `IsCanonicalEquilibrium`, `IsStable`, `IsStrictlyStable`, `IsUnstable`, `IsGlobalEnergyMinimizer` |
| `AxialProfiles.lean` | §§2.1–2.2 | `fullSupportProfile`, `strictSupportProfile`, `isCanonicalEquilibrium_fullSupportProfile`, `isCanonicalEquilibrium_strictSupportProfile` |
| `Moments.lean` | §2.2, §§5–6, Appendices A–B | `bifurcationH`, `bifurcationF`, `bifurcationG`, `kappa2`, `momentA`, `momentB`, `momentC`, `lemma_ABC_fullSupport_system`, `lemma_ABC_strictSupport` |
| `FirstOrderStability.lean` | §4 (Lemmas 4.1–4.2, Prop. 4.1) | `IsGeneralEquilibrium`, `lemma_constant_lambda`, `lemma_support_condition`, `prop_firstOrder_stability`, `lemma_constant_lambda_nonvacuity_witness`, `lemma_support_condition_nonvacuity_witness` |
| `UniformStability.lean` | §2.2 (Prop. 2.1) | `integral_sub_firstHarmonic_sq`, `norm_firstMoment_sq_le_integral_sq`, `uniformDensity_isStrictlyStable_of_lt_kappa1`, `uniformDensity_isStable_iff`, `uniformDensity_isUnstable_iff` |
| `FullSupportMonotonicity.lean` | §2.2 (Lemma 2.1, Rmk. 2.1), §6.1 | `hasDerivAt_bifurcationH`, `tendsto_bifurcationH_atBot`, `bifurcationH_strictAntiOn_of_lt_two`, `bifurcationH_strictMonoOn_of_two_lt`, `fullSupport_stability_poly_neg`, `kappa1_lt_kappa2_of_lt_two`, `kappa2_lt_kappa1_of_two_lt` |
| `CapMonotonicity.lean` | §2.2, §3 (Lemma 2.2, Prop. 3.1), Appendix C | `criticalAngle`, `kappa3`, `lemma_capCMNorm_strictAntiOn`, `prop_bifurcationF_sign_deriv`, `strictMonoOn_bifurcationF_Icc_criticalAngle`, `strictAntiOn_bifurcationF_Icc_criticalAngle_pi`, `strictMonoOn_bifurcationF_of_lt_two` |
| `SecondOrderFunctional.lean` | §§5.1–5.2 (Lemmas 5.1–5.3, Props. 5.1–5.3) | `tildeAdmissibleSet`, `admissibleSet`, `calF`, `psiDir`, `lemma_psiDir_mem_unitMomentCriticalSet`, `lemma_calF_psiDir_eq_of_inner_eq`, `lemma_weighted_average_max`, `prop_min_calF_psiDir`, `prop_min_calF_tildeAdmissibleSet`, `prop_calF_inv_psiDir_moments`, `eq_of_calF_eq_min` |
| `SecondOrderApproximation.lean` | §5.3 (Lemma 5.4, Rmk. 5.3) | `truncPsiDir`, `approxPsiSeq`, `lemma_approx_admissibleSet`, `csInf_calF_admissibleSet_eq_min`, `exists_smul_psiDir_mem_admissibleSet_of_fullSupport`, `exists_smul_psiDir_neg_axis_mem_admissibleSet`, `neg_coeff_of_mem_admissibleSet_calF_eq_min` |
| `SubcriticalBranches.lean` | §2.2 (Prop. 2.2, Rmk. 2.1) | `canonicalEquilibrium_params_iff`, `etaSubcrit`, `phiSubcrit`, `equilSubcrit`, `lamSubcrit`, `unique_canonicalEquilibrium_subcrit_of_kappa1_lt` |
| `SubcriticalMinimizers.lean` | §2.2 (Prop. 2.2, Rmk. 2.2) | `isGlobalEnergyMinimizer_uniformDensity_of_lt_two`, `isGlobalEnergyMinimizer_equilSubcrit`, `isStable_equilSubcrit`, `prop_bifurcation_of_lt_two` |
| `SupercriticalBranches.lean` | §2.2 (Prop. 2.3), §3 (Thm. 3.1) | `phiSuperBranch1`, `equilSuper1`, `phiSuperBranch2`, `etaSuperBranch2`, `equilSuper2`, `thm_equilibria_general_dim`, `prop_bifurcation_dim_two` |
| `SecondOrderStability.lean` | §5.3 (Thm. 5.1) | `isUnstable_of_min_calF_lt`, `isStrictlyStable_of_lt_min_calF`, `isStrictlyStable_of_min_calF_eq_of_strictSupport_of_ne_two`, `isStable_of_min_calF_eq_of_strictSupport`, `thm_stability_criteria` |
| `EquilibriumRayleigh.lean` | §§6.1–6.2 | `sign_calF_inv_psiDir_axis_sub_fullSupport`, `min_calF_lt_of_fullSupport_two_lt`, `deriv_bifurcationF_pos_iff_lt_calF`, `min_calF_equilSuper1_eq`, `min_calF_equilSuper2_lt_of_mem_Ioo_kappa3_kappa2` |
| `EquilibriumStability.lean` | §§6.1–6.2 (Thms. 6.1–6.2, Rmk. 6.1) | `thm_fullSupport_equilibrium_unstable`, `thm_strictSupport_equilibria_stability`, `rmk_supercritical_bifurcation_summary`, `erratum1_uniform_kappa1_unstable_witness`, `erratum2_strictSupport_antipodal_attainment_witness` |
