# Weighted Least Action Principle for Maxwell Equations (`arXiv:2606.10745v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jacob Rubinstein and Gershon Wolansky, *Weighted least action principle for Maxwell equations* (`arXiv:2606.10745v1`, `monge_maxwell_k.tex`), verified strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero project axioms or external theorem postulates.

## Formalization Notes

Notes on two minor statement discrepancies in Jacob Rubinstein and Gershon Wolansky, *Weighted least action principle for Maxwell equations* (`arXiv:2606.10745v1`, `monge_maxwell_k.tex`), together with machine-checked counterexamples and verified repairs under standard Lean axioms.

### 1. Missing $h$ and $1/h$ Scaling in Homogeneous Monge Equation `(25)`

- **Source location**: `monge_maxwell_k.tex`, Section 3 (*Phase from intensity*), lines 241–249, Eq. `(24)` and Eq. `(25)`.
- **Preprint statement**: Using $\mathbf{v} = (\bar{\mathbf{T}}(\mathbf{x}) - \mathbf{x}) / h$ from Eq. `(24)`, Eq. `(25)` writes the homogeneous Monge objective as
  $$M(\mathbf{T}) = \int_{\Omega_1} I_1(\mathbf{x})\, D^*(\mathbf{T}(\mathbf{x}) - \mathbf{x})\, d\mathbf{x}.$$
- **Note**: For a $z$-independent (homogeneous) medium $D^*(\mathbf{v}, \mathbf{x}) = D^*_0(\mathbf{v})$ that is convex on $\mathbb{R}^2$, Jensen's inequality on the variational orbit integral `(18)` over $z \in [0, h]$ yields
  $$Q(\mathbf{x}_1, \mathbf{x}_2) = \min_{\mathbf{x}(0)=\mathbf{x}_1,\,\mathbf{x}(h)=\mathbf{x}_2} \int_0^h D^*_0(\mathbf{x}_z(z))\, dz = h\, D^*_0\!\left(\frac{\mathbf{x}_2 - \mathbf{x}_1}{h}\right),$$
  so the homogeneous weighted least action functional `(19)` is
  $$M(\mathbf{T}) = h \int_{\Omega_1} I_1(\mathbf{x})\, D^*_0\!\left(\frac{\mathbf{T}(\mathbf{x}) - \mathbf{x}}{h}\right) d\mathbf{x}.$$
  Because $D^*_0$ is inhomogeneous (for instance $D^*_0(\mathbf{v}) = n\sqrt{1 + \|\mathbf{v}\|^2}$ or $n\sqrt{1 + \lambda\|\mathbf{v}\|^2}$), omitting the $1/h$ argument scaling changes the preference order between competing transport maps for $h \neq 1$.
- **Machine-checked counterexample**: `Papers.arxiv_2606_10745.erratum_eq25_unscaled_monge_counterexample` in [`ExamplesAndErrata.lean`](Papers/arxiv_2606_10745/ExamplesAndErrata.lean) exhibits an isotropic $n = 1$ medium with $h = 10$, uniform unit intensities $I_1 = I_2 \equiv 1$ on $\Omega_1 = \overline{B}((0,0), \tfrac{1}{10}) \cup \overline{B}((5,0), \tfrac{1}{10})$ and $\Omega_2 = \overline{B}((0,0), \tfrac{1}{10}) \cup \overline{B}((-3,4), \tfrac{1}{10})$, and two admissible pushforward maps $T_1, T_2 \in \mathcal{C}$ satisfying
  $$M_{(25)}(T_1) = 10\,m < 2\sqrt{26}\,m = M_{(25)}(T_2), \qquad M_{\mathrm{true}}(T_2) = 10\sqrt{5}\,m < 10\!\left(1 + \sqrt{\tfrac{9}{5}}\right) m = M_{\mathrm{true}}(T_1),$$
  where $m = \mathrm{vol}(\overline{B}(0, \tfrac{1}{10})) > 0$.
- **Verified repair**: Proved as `leastActionCost_homogeneous_eq` and `exists_unique_homogeneous_monge_minimizer` in [`LeastAction.lean`](Papers/arxiv_2606_10745/LeastAction.lean) and specialized in `leastActionCost_isotropic_eq`, `leastActionCost_helmholtz_unit_eq` ($h = 1$), `leastActionCost_uniaxial_eq`, and `exists_unique_uniaxial_monge_minimizer` in [`MediaModels.lean`](Papers/arxiv_2606_10745/MediaModels.lean).

### 2. Exponent Typo on the Ordinary Uniaxial Ray-Surface Sheet

- **Source location**: `monge_maxwell_k.tex`, Section 4 (*Explicit expression for the action $Q$*), line 299.
- **Preprint statement**: For a uniaxial medium $\varepsilon_1 = \varepsilon_2 \neq \varepsilon_3$ (with $\varepsilon_1 = n^2$), the text writes: *"Here one sheet of the Fresnel ray surface is $q^2 = \varepsilon^{-2}$ and $Q$ is as in equation (34)."*
- **Note**: Substituting $\varepsilon = (n^2, n^2, \varepsilon_3)$ into the dual Fresnel quartic $P^*(\varepsilon, q) = 1 - 2\Phi^*(\varepsilon, q) + \Psi^*(\varepsilon, q)$ gives
  $$P^*(\varepsilon, q) = (n^2 \|q\|^2 - 1)\bigl(\varepsilon_3 (q_1^2 + q_2^2) + n^2 q_3^2 - 1\bigr)$$
  (`fresnelPolyStar_uniaxial`), so the ordinary spherical sheet satisfies
  $$\|q\|^2 = n^{-2} = \varepsilon_1^{-1}$$
  rather than $\|q\|^2 = \varepsilon_1^{-2}$ (consistent with $\|p\|^2 = \varepsilon_1$ and $p \cdot q = 1$ for parallel ordinary vectors $p, q$, which gives $\|q\| = \varepsilon_1^{-1/2}$ and $\int_0^h q_3^{-1}\,dz = \int_0^h n\sqrt{1 + \|\mathbf{x}_z\|^2}\,dz$).
- **Machine-checked counterexample**: `Papers.arxiv_2606_10745.erratum_uniaxial_ray_normSq_counterexample` in [`ExamplesAndErrata.lean`](Papers/arxiv_2606_10745/ExamplesAndErrata.lean) exhibits the uniaxial medium $\varepsilon = (4, 4, 9)$ ($n = 2$, $\varepsilon_1 = \varepsilon_2 = 4 \neq 9 = \varepsilon_3$), verifying that $q_{\mathrm{true}} = (0, 0, \tfrac{1}{2})$ lies on the ordinary ray sheet ($H^*_-(\varepsilon, q_{\mathrm{true}}) = 0$, $P^*(\varepsilon, q_{\mathrm{true}}) = 0$, $(q_{\mathrm{true}})_3^{-1} = 2 = n\sqrt{1 + \|\mathbf{v}\|^2}$) with $\|q_{\mathrm{true}}\|^2 = \varepsilon_1^{-1}$, whereas $q_{\mathrm{paper}} = (0, 0, \tfrac{1}{4})$ having $\|q_{\mathrm{paper}}\|^2 = \varepsilon_1^{-2}$ satisfies $P^*(\varepsilon, q_{\mathrm{paper}}) \neq 0$, $H^*_+(\varepsilon, q_{\mathrm{paper}}) \neq 0$, and $H^*_-(\varepsilon, q_{\mathrm{paper}}) \neq 0$.
- **Verified repair**: Proved as `fresnelPolyStar_uniaxial`, `inv_coord3_uniaxial_ordinary_of_ge`, `inv_coord3_uniaxial_ordinary_of_le`, and `norm_sq_eq_inv_of_uniaxial_ordinary_sheet` in [`MediaModels.lean`](Papers/arxiv_2606_10745/MediaModels.lean).

## Source & Attribution

- **Title**: *Weighted least action principle for Maxwell equations*
- **Author(s)**: Jacob Rubinstein, Gershon Wolansky
- **Copyright**: Copyright © 2026 Jacob Rubinstein, Gershon Wolansky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.10745 (`arXiv:2606.10745v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Status

All formalizable mathematical definitions, derivations, theorems, and examples across Sections 1–5 of `monge_maxwell_k.tex` (`arXiv:2606.10745v1`) are proved inside `namespace Papers.arxiv_2606_10745` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Exact carriers & upstream reuse**: Transverse vectors `Vec2 := EuclideanSpace ℝ (Fin 2)` and 3D coordinates `Vec3 := EuclideanSpace ℝ (Fin 3)` use Mathlib `PiLp 2`, transport pushforwards bridge to `ProbabilityTheory.HasLaw` and `TauCeti.IsMongeMinimizer` (`TauCeti.MeasureTheory.OptimalTransport.Monge`), Legendre–Fenchel duality uses `TauCeti.fenchelConjugate` (`TauCeti.Analysis.Convex.Conjugate`), continuity-equation flow equivalence uses `TauCeti.IsContinuityEquation` and `MeasureTheory.eq_map_flow_of_isContinuityEquation` (`PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource`), and strict-convexity Monge existence/uniqueness uses `PaperLib.MeasureTheory.OptimalTransport.StrictlyConvexCost`.
- **Explicit regularity assumptions & non-theorem prose**: Implicit analytical regularity hypotheses in the preprint (compact support, integrability, $C^1$ / $C^2$ regularity for PDE/ODE/divergence operations, $p \cdot \nabla_p H \neq 0$, non-conical locus $0 < \Phi^2 - \Psi$, and domain strict convexity of $D^*_0$) are stated explicitly in Lean theorem binders. Qualitative historical and numerical remarks (numerical solvers in Santambrogio Ch. 6, scalar paraxial $C(\mathbf{x},\mathbf{y}) = |\mathbf{y}-\mathbf{x}|^2$ background, and non-uniqueness across critical points or sheets) are background prose rather than theorems, while the Helmholtz specialization ($h = 1$) and Dupin linear-norm non-strict-convexity remark are formally proved.
- **Discrepancies documented and repaired**: Two minor statement discrepancies in `arXiv:2606.10745v1`—the missing $h$ and $1/h$ scaling factors in homogeneous Monge equation `(25)` (`\label{p46}`, line 247) and the exponent in the uniaxial ordinary ray-surface equation $q^2 = \varepsilon^{-2}$ on line 299 (repaired to $\|q\|^2 = \varepsilon_1^{-1}$)—are proved not holding as written by machine-checked counterexamples and proved in corrected form; see `## Formalization Notes`.

## Module Map

### Supporting `PaperLib` Module

- [`PaperLib/MeasureTheory/OptimalTransport/StrictlyConvexCost.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/OptimalTransport/StrictlyConvexCost.lean): Paper-independent theorem proving existence and $\mu$-a.e. uniqueness of measurable Monge minimizers (`MeasureTheory.exists_isKantorovichOptimalTransportMap_of_strictConvexOn`, `exists_unique_isMongeMinimizer_of_strictConvexOn`, and `exists_unique_real_monge_minimizer_of_strictConvexOn`) for strictly convex displacement costs $h(x - y)$ between compactly supported equal-mass finite Borel measures with $\mu \ll \rho$ on a finite-dimensional real normed space, together with a unit-disk shift witness.

### Paper Modules (`Papers.arxiv_2606_10745`)

- [`Papers/arxiv_2606_10745.lean`](Papers/arxiv_2606_10745/): Root module importing all six paper modules.
- [`Papers/arxiv_2606_10745/Defs.lean`](Papers/arxiv_2606_10745/Defs.lean): Section 1 carriers (`Vec2`, `Vec3`, `pack3`, `proj2`, `coord3`), Fréchet divergences (`div2`, `div3`), `intensityMeasure`, transport class `TransformClass`, equivalence with `ProbabilityTheory.HasLaw`, the Jacobian density equation `(2)`, and `mongeFunctional` (`(3)`).
- [`Papers/arxiv_2606_10745/GeometricOptics.lean`](Papers/arxiv_2606_10745/GeometricOptics.lean): Sections 2–3 geometric optics: `rayFromHamiltonian` (`(6)`), `normalFromDual` (`(7)`), $p \cdot q = 1$, characteristic ODEs `(8)` and straight-line homogeneous rays (`homogeneous_characteristic_const_p_straight_line`), 3D-to-(2D+z) continuity reduction `div3_smul_eq_zero_iff_continuity` (`(4)`, `(9)`–`(11)`), `transverseVel_eq_neg_gradient_D` (`(12)`–`(13)`), and `mem_transformClass_rayOrbitMap` (`(14)`–`(15)`).
- [`Papers/arxiv_2606_10745/LeastAction.lean`](Papers/arxiv_2606_10745/LeastAction.lean): Section 3 Legendre dual `legendreDual` (`(16)`–`(17)` via `TauCeti.fenchelConjugate`), variational action `leastActionCost` (`(18)`), the Weighted Least Action Main Theorem `rayOrbit_leastAction_minimizer` (`(20)`–`(23)`), homogeneous Jensen reduction `leastActionCost_homogeneous_eq`, Monge existence and a.e. uniqueness `exists_unique_homogeneous_monge_minimizer` (repaired `(25)`), and phase gradient recovery `phaseGradient_unique_of_ray_dual` / `phase_unique_up_to_const_of_ray_dual`.
- [`Papers/arxiv_2606_10745/FresnelSurface.lean`](Papers/arxiv_2606_10745/FresnelSurface.lean): Section 4 triaxial Fresnel wave-normal forms `fresnelPhi`, `fresnelPsi`, `fresnelHPlus`, `fresnelHMinus` (`(26)`–`(28)`), cyclic sum-of-squares discriminant nonnegativity, Euler homogeneity identity $p \cdot \nabla_p H_\pm = 2$, Legendre identity $D^* = 1/q_3$ (`(29)`–`(30)`), dual ray surface `rayAlpha`, `rayBeta` (`(31)`–`(33)`), and full triaxial reciprocity (`fresnelReciprocity_poly`, `fresnelReciprocity_sheet_plus`, `fresnelReciprocity_sheet_minus`).
- [`Papers/arxiv_2606_10745/MediaModels.lean`](Papers/arxiv_2606_10745/MediaModels.lean): Section 4 isotropic and uniaxial examples (`isotropicEps`, `uniaxialEps`, `isotropicRayCost`, `uniaxialRayCost`), explicit ordinary/extraordinary sheet equations (`(34)`–`(35)`), amended identity `norm_sq_eq_inv_of_uniaxial_ordinary_sheet` ($\|q\|^2 = \varepsilon_1^{-1}$), strict convexity of optical ray costs (`strictConvexOn_uniaxialRayCost`, `strictConvexOn_isotropicRayCost`), Helmholtz specialization, uniaxial Monge uniqueness, and Dupin norm non-strict-convexity (`not_strictConvexOn_norm_vec2`).
- [`Papers/arxiv_2606_10745/ExamplesAndErrata.lean`](Papers/arxiv_2606_10745/ExamplesAndErrata.lean): Phase-evaluated least action `rayOrbit_leastAction_minimizer_on_phase`, exact uniaxial Fenchel conjugate `fenchelConjugate_uniaxialPhaseBranch`, coupled non-vacuity witness `uniaxial_extraordinary_joint_witness` on an anisotropic uniaxial medium $\varepsilon = (1, 1, 4)$, and machine-checked counterexamples `erratum_eq25_unscaled_monge_counterexample` and `erratum_uniaxial_ray_normSq_counterexample`.
- `## Formalization Notes`: Notes and counterexamples for the two discrepancies in `arXiv:2606.10745v1`.

## Verification

Verified on frozen `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

- `lake build PaperLib.MeasureTheory.OptimalTransport.StrictlyConvexCost`
- `lake exe runLinter --no-build PaperLib.MeasureTheory.OptimalTransport.StrictlyConvexCost`
- `lake exe module-system 'Papers.arxiv_2606_10745' PaperLib.MeasureTheory.OptimalTransport.StrictlyConvexCost`
- `lake exe axioms --module 'Papers.arxiv_2606_10745'` and `--module PaperLib.MeasureTheory.OptimalTransport.StrictlyConvexCost`
