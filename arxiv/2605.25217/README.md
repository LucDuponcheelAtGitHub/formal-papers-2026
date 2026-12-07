# Backstepping Control of First-Order Hyperbolic Equations in Arbitrary Dimensions with Non-Trapping Characteristics

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohamed Camil Belhadjoudja, *"Backstepping Control of First-Order Hyperbolic Equations in Arbitrary Dimensions with Non-Trapping Characteristics"* (`arXiv:2605.25217v3`).

## Formalization Notes

Reference source: `Paper_1.tex` (`arXiv:2605.25217v3`, Mohamed Camil Belhadjoudja, *"Backstepping Control of First-Order Hyperbolic Equations in Arbitrary Dimensions with Non-Trapping Characteristics"*).

### 1. Missing First-Order Boundary Compatibility Condition on $v_o$ in Theorem 2 (`thm_main`)

- **Compiled location**: Section 4, Theorem 2 (`thm_main`, lines 849–854 of `Paper_1.tex`).
- **Statement in source**: Theorem 2 assumes standing Assumptions 1–4 (`ass1`, `ass2`, `ass4`, `ass5`; note `ass3` is commented out in `Paper_1.tex`), leafwise regularity $\sigma \mapsto v_o(\phi(\sigma; \rho)) \in \mathcal{C}([0, T(\rho)]) \cap \mathcal{C}^1(0, T(\rho))$ for each $\rho \in \Gamma^-$, and the zero-order boundary compatibility condition $v_o(z) = U(v_o, z)$ on $\Gamma^+$, and asserts that the closed-loop system admits a unique characteristic solution starting from $v_o$ that vanishes for $t \ge T_{\max}$.
- **Mathematical obstruction**: Along each characteristic leaf $\rho \in \Gamma^-$, Definition 2 (`def1`, line 610 of `Paper_1.tex`) requires $u(\cdot, \rho, \cdot) \in \mathcal{C}([0, T(\rho)] \times [0, +\infty)) \cap \mathcal{C}^1((0, T(\rho)) \times (0, +\infty))$ with $u(\sigma, \rho, 0) = v_o(\phi(\sigma; \rho))$ and $u(T(\rho), \rho, t) = U(v(\cdot, t), \phi(T(\rho); \rho))$. While zero-order compatibility $v_o(z) = U(v_o, z)$ on $\Gamma^+$ ensures continuity at the corner $(\sigma, t) = (T(\rho), 0)$, interior $\mathcal{C}^1$ differentiability across the characteristic diagonal $\sigma + t = T(\rho)$ also requires first-order compatibility $(\mathcal{T}_{k(\cdot,\cdot;\rho)} w_0(\cdot; \rho))'(1^-) = 0$ (where $w_0(\bar{\sigma}; \rho) = e^{\Lambda(\bar{\sigma}, \rho)} v_o(\phi(T(\rho)\bar{\sigma}; \rho))$).
- **Counterexample**: In [UnitDiskExample.lean](Papers/arxiv_2605_25217/UnitDiskExample.lean), on the 1D non-trapping domain `unitInterval1D` ($\Omega = (0, 1)$, $a(x) = 1$, $T_{\max} = 1$) with $\lambda = g = f = 0$ and zero control $U = 0$, the smooth initial datum $v_o(x) = 1 - x_1$ satisfies Assumptions 1–4 as well as zero-order boundary compatibility $v_o(1) = 0 = U(v_o, 1)$ at $\Gamma^+ = \{1\}$, yet propagates a derivative jump across $\sigma + t = 1$ in target coordinates and admits neither a characteristic solution (`Papers.arxiv_2605_25217.compat_erratum_unitInterval`) nor a classical solution (`Papers.arxiv_2605_25217.compat_erratum_unitInterval_classical`).
- **Formalization**: Uniqueness and finite-time stabilization of any existing characteristic solution hold under the stated hypotheses (`Papers.arxiv_2605_25217.theorem_2_stabilization_and_uniqueness`), while closed-loop existence holds when $v_o$ satisfies `Papers.arxiv_2605_25217.CompatibleInitialData`—which combines leafwise $C^1([0, T(\rho)])$ regularity with zero-order and first-order boundary compatibility (`Papers.arxiv_2605_25217.theorem_2_main`).

### 2. Missing $C^1$ Regularity of Coefficients and Velocity Along Characteristics for Kernel Differentiability (Section 4, Eq. (40)–Eq. (41))

- **Compiled location**: Section 4, kernel equations Eq. (40)–Eq. (41) and following paragraph (lines 774–787), and Theorem 2 (`thm_main`, line 850) of `Paper_1.tex`.
- **Statement in source**: Under Assumption 2 (line 258: $a$ is Lipschitz) and Assumption 4 (`ass5`, which assumes only continuity of $\lambda, g, f$ along characteristics), the text states that the Volterra integral equation admits a unique $\mathcal{C}^1$ kernel $k(\cdot, \cdot; \rho)$ solving Eq. (40)–Eq. (41) and uses this $\mathcal{C}^1$ kernel to invert the backstepping transformation in Theorem 2.
- **Mathematical obstruction**: Even when $a \equiv 1$ and $\lambda = f = 0$, the kernel boundary trace $k(\bar{\sigma}, 0; \rho) = \int_0^{\bar{\sigma}} k(\bar{\sigma}, \bar{y}; \rho)\,G(\bar{y}, \rho)\,d\bar{y} - G(\bar{\sigma}, \rho)$ inherits the regularity of $G(\bar{\sigma}, \rho) = T(\rho)\,\hat{g}(T(\rho)\bar{\sigma}, \rho)\,e^{\Lambda(\bar{\sigma}, \rho)}$. When $g$ is merely continuous along characteristics, $k(\cdot, \cdot; \rho)$ is continuous on $\mathcal{T}$ but need not be differentiable.
- **Counterexample**: In [UnitDiskExample.lean](Papers/arxiv_2605_25217/UnitDiskExample.lean), `Papers.arxiv_2605_25217.coeff_c1_erratum` proves that for $G(\bar{\sigma}) = |\bar{\sigma} - 1/2|$ and $F = 0$, `BacksteppingKernel.backsteppingKernel G 0` is not $C^1$ on `BacksteppingKernel.backsteppingTriangle` (its boundary trace fails to be differentiable at $\bar{\sigma} = 1/2$), and `Papers.arxiv_2605_25217.coeff_c1_erratum_unitInterval_ass5` verifies that $g(x) = |x_1 - 1/2|$, $\lambda = f = 0$ satisfies Assumption 4 (`ass5`) on `unitInterval1D`.
- **Formalization**: Adding leafwise $C^1$ regularity of $\lambda$, $g$, $f$, and $a$ along characteristics (`Papers.arxiv_2605_25217.C1CoefficientsAlongCharacteristics`) yields $k(\cdot, \cdot; \rho) \in C^1(\mathcal{T})$ (`Papers.arxiv_2605_25217.contDiffOn_leafBacksteppingKernel`) and classical closed-loop solvability (`Papers.arxiv_2605_25217.theorem_2_main`).

### 3. Implicit Foliation and Interior-Segment Properties in Non-Trapping Assumption 3 (`ass4`)

- **Compiled location**: Section 2.1, Assumption 3 (`ass4`, lines 308–314 of `Paper_1.tex`).
- **Formalization**: In addition to finiteness of $\tau^+(x)$ and $\tau^-(x)$ for all $x \in \bar{\Omega} \setminus \Gamma^o$ and the uniform bound $T_{\max} < +\infty$, `NonTrappingDomain.hNonTrapping` records that the hitting-time sets are nonempty, $\phi(\tau^+(x); x) \in \Gamma^+$, $\phi(\tau^-(x); x) \in \Gamma^-$, and $\phi(s; x) \in \Omega$ for all $s \in (\tau^-(x), \tau^+(x))$. These properties are used implicitly by `Paper_1.tex` for $\rho(x) \in \Gamma^-$, bijectivity of $\Psi$, and Theorem 1, and are verified unconditionally on `unitDiskNonTrapping2D` and `unitInterval1D`.

## Source & Attribution

- **Title**: *Backstepping Control of First-Order Hyperbolic Equations in Arbitrary Dimensions with Non-Trapping Characteristics*
- **Author(s)**: Mohamed Camil Belhadjoudja
- **Copyright**: Copyright © 2026 Mohamed Camil Belhadjoudja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25217 (`arXiv:2605.25217v3`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

All definitions, intermediate propositions, theorems, and examples from `Paper_1.tex` (`arXiv:2605.25217v3`) are formalized in `Papers/arxiv_2605_25217/` with zero `sorry`s and verified purely under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two implicit regularity and compatibility hypotheses omitted in Section 4 (Theorem 2, `thm_main`, and kernel differentiability for Eq. (40)–Eq. (41)) of `arXiv:2605.25217v3` are documented with explicit counterexamples and sharp amended formulations in [Formalization Notes](#formalization-notes):
- `Papers.arxiv_2605_25217.theorem_2_stabilization_and_uniqueness` proves uniqueness and finite-time stabilization in $T_{\max} = \sup_{x \in \bar{\Omega} \setminus \Gamma^o} T(x)$ for arbitrary characteristic solutions under the paper's stated continuity assumption (`ContinuityAlongCharacteristics`, Assumption 4 / `ass5`).
- `Papers.arxiv_2605_25217.theorem_2_main` proves existence, uniqueness, and finite-time stabilization of closed-loop characteristic solutions under leafwise $C^1$ coefficients along characteristics (`C1CoefficientsAlongCharacteristics`) and first-order boundary-compatible initial data (`CompatibleInitialData`).

## Module Map

### Paper Formalization (`Papers/arxiv_2605_25217/`)

- [Characteristics.lean](Papers/arxiv_2605_25217/Characteristics.lean): Section 2 boundary decomposition ($\Gamma^+$, $\Gamma^-$, $\Gamma^o$), global characteristic flow $\phi(\cdot; x)$, entry/exit/transit times $\tau^+$, $\tau^-$, $T$, recirculation map $\rho(x)$, downstream/upstream curves $D(x)$ and $C(z)$, non-trapping domain structure (`NonTrappingDomain`), maximal transit time $T_{\max}$ (`maxTransitTime`), characteristic coordinate bijection $\Psi : \bar{\Omega} \setminus \Gamma^o \to \hat{\Omega}$ (`charCoordEquiv`, matching line 418 of `Paper_1.tex`), and Assumption 4 (`ass5`, `ContinuityAlongCharacteristics`).
- [CharacteristicReduction.lean](Papers/arxiv_2605_25217/CharacteristicReduction.lean): Section 3 classical solution predicate (`IsClassicalSolution`, Definition 1 / `def_classical`), reduced 1D continuum system (`SatisfiesReducedSystem`), Theorem 1 (`thm1`) forward and converse reductions (`classical_to_characteristic_reduction` and `characteristic_to_classical_reduction`), Definition 2 (`def1`) characteristic solutions (`IsCharacteristicSolution`), compatibility with classical solutions (`isCharacteristicSolution_of_isClassicalSolution`, `isClassicalSolution_of_isCharacteristicSolution`), and existence of non-classical characteristic solutions (`exists_nonclassical_characteristicSolution`).
- [BacksteppingControl.lean](Papers/arxiv_2605_25217/BacksteppingControl.lean): Section 4 leaf normalization to $[0, 1]$ (`normalizedCharState`, `rescaledCharState_pde_and_bc`), integrating-factor reaction absorption (`reactionExponent`, `absorbedCharState`, `isNormalizedHyperbolicSol_absorbedCharState`, `satisfiesReducedSystem_of_normalizedHyperbolicSol`), leafwise Goursat backstepping kernel (`leafBacksteppingKernel`, `contDiffOn_leafBacksteppingKernel`, `leafBacksteppingKernel_goursat_pde`, `leafBacksteppingKernel_zero_snd`), physical-space arc-length feedback law (`physicalFeedbackKernel`, `backsteppingFeedbackLaw`, `backsteppingFeedbackLaw_eq_arcLength`), and boundary feedback equivalence (`backsteppingFeedbackLaw_iff_normalizedFeedback`).
- [MainTheorem.lean](Papers/arxiv_2605_25217/MainTheorem.lean): Section 4 Theorem 2 (`thm_main`): leafwise compatible initial data (`CompatibleInitialData`, non-vacuity witness `compatibleInitialData_zeroCoeffs_quadratic`), uniqueness and finite-time stabilization under Assumption 4 (`ass5`, `theorem_2_stabilization_and_uniqueness`), and closed-loop existence, uniqueness, and finite-time stabilization (`theorem_2_main`).
- [UnitDiskExample.lean](Papers/arxiv_2605_25217/UnitDiskExample.lean): Section 5 2D unit-disk verification (`unitDisk2D`, `diagVel2D`, `unitDiskNonTrapping2D`, `unitDisk_maxTransitTime`, `unitDisk_recirculationPoint`, `unitDisk_upstreamCurve`, `unitDisk_backsteppingKernel_exp`, `unitDiskFeedbackKernel_exp`), uniform finite-time compatibility modifier (`compatModifier`, `uniform_finite_time_compat`), and explicit counterexamples (`compat_erratum_unitInterval`, `compat_erratum_unitInterval_classical`, `coeff_c1_erratum`, `coeff_c1_erratum_unitInterval_ass5`).

### Reusable Mathematical Infrastructure (`PaperLib/`)

- `PaperLib.Analysis.ODE.GlobalLipschitzFlow`: Global Picard–Lindelöf flow $\phi(t, x)$ for globally Lipschitz vector fields on Banach spaces, flow semigroup laws, and $C^1$ regularity.
- `PaperLib.Geometry.SmoothBoundary.C1Domains` & `PaperLib.Geometry.SmoothBoundary.C1Normals`: Connected bounded open domains in $\mathbb{R}^n$ with $C^1$ boundary, outward unit normal $\nu$, and explicit evaluation on Euclidean balls.
- `PaperLib.Analysis.PDE.BacksteppingKernel.{Existence,Stabilization,Regularity,Resolvent,WellPosedness}`: 1D normalized hyperbolic Volterra–Goursat backstepping kernel existence on $\mathcal{T} = \{0 \le y \le \sigma \le 1\}$, finite-time stabilization in $\bar{t} \ge 1$, $C^1(\mathcal{T})$ kernel regularity for $C^1$ coefficients, Volterra resolvent kernel inversion, and classical closed-loop well-posedness on $[0, 1] \times [0, +\infty)$.
