# Timelike Meridian Surfaces of Hyperbolic Type in the Minkowski 4-Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Victoria Bencheva and Velichka Milousheva, *"Timelike meridian surfaces of hyperbolic type in the Minkowski 4-space"* (`arXiv:2605.29037v1`).

## Source & Attribution

- **Title**: *Timelike meridian surfaces of hyperbolic type in the Minkowski 4-space*
- **Author(s)**: Victoria Bencheva, Velichka Milousheva
- **Copyright**: Copyright © 2026 Victoria Bencheva, Velichka Milousheva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.29037 (`arXiv:2605.29037v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, remarks, theorems, and corollaries in Sections 2–9 of `arXiv:2605.29037v1` (with mathematical discrepancies in Sections 4.2 and 6–9 repaired and witnessed by explicit counterexamples; see [Formalization Notes](#formalization-notes)).

- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2605_29037`, exported via [`Papers/arxiv_2605_29037.lean`](Papers/arxiv_2605_29037/).
- **Canonical carriers**: Ambient Minkowski spaces `R^4_1` and `E^3_1`, bilinear forms, pseudo-orthonormal moving frames, second fundamental forms, and Gauss curvature are built on `PseudoEuclidean` carriers in `PaperLib.Geometry.PseudoRiemannian.{MovingFrame,MinkowskiSpace,CurveBitension}`, and constant-coefficient second-order ODE solution spaces use `ODE.{constCoeffSolSpaceOn,sinusoidalBasisOn,expMonomialBasisOn}` from `PaperLib.Analysis.ConstCoeffODE.ExponentialBasis`.

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2605_29037/Defs.lean) | Sections 2–4 | `r41Inner`, `e31Inner`, `e31Cross`, `deSitter2`, `hyperbolic2`, `FirstKindMeridianSurface`, `SecondKindMeridianSurface`, `adaptedFrame`, `secondFF`, `gaussCurv`, `meanCurvVec`, `normMeanCurvVec`, `normCurv`, `IsFlat`, `HasConstGaussCurv`, `IsMinimal`, `HasConstMeanCurvNorm`, `HasParallelMeanCurv`, `HasParallelNormMeanCurv`, `LiesInHyperplane` |
| [`Helpers.lean`](Papers/arxiv_2605_29037/Helpers.lean) | Sections 3–4 | Bilinear/derivative helpers, `raw_meridian_metric`, concrete unit-speed curves `constCurvSphereCurve`, `geodesicSphereCurve`, `geodesicHypCurve`, `horocycleHypCurve` |
| [`Invariants.lean`](Papers/arxiv_2605_29037/Invariants.lean) | Section 4.1 | Frenet equations, `isPseudoOrthonormalFrame_adapted`, derivative formulas (`covDerivX_*`, `covDerivY_*`), `gaussCurv_eq`, `surfaceGaussianCurvature_eq`, `meanCurvVec_eq`, `meanCurvVec_eq_paper`, `hasFlatNormalConnection` (Prop. 4.1), invariant dependence (Remark 4.2), `liesInHyperplane_of_kappa_eq_zero` and `isFlat_of_kappaM_eq_zero` (Remark 4.3) |
| [`SecondKindInvariants.lean`](Papers/arxiv_2605_29037/SecondKindInvariants.lean) | Section 4.2 | Frenet equations on `H^2(-1)`, corrected Eq. `(4.10)` derivative formulas (`covDerivY_Y_eq`, `covDerivX_N2_eq`), `gaussCurv_eq`, `surfaceGaussianCurvature_eq`, `meanCurvVec_eq`, `hasFlatNormalConnection` (Prop. 4.4), invariant dependence (Remark 4.5), Remark 4.6 |
| [`Witnesses.lean`](Papers/arxiv_2605_29037/Witnesses.lean) | Sections 4–9 | Surface builders (`mkFirstKindOfConstSphere`, `mkSecondKindOfGeodesic`, `mkSecondKindOfHorocycle`, linear surfaces) and concrete witnesses (`firstKindCylinderWitness`, `firstKindCircleWitness`, `secondKindSinhCoshWitness`, `secondKind_derivative_signs_counterexample`, `remark43_remark46_covDerivX_N2_counterexample`, zero-discriminant and Section 9 witnesses, `thm91_paper_case2_not_unitSpeed`) |
| [`ConstGaussCurvature.lean`](Papers/arxiv_2605_29037/ConstGaussCurvature.lean) | Section 5 | `firstKind_isFlat_iff` (Thm. 5.1), `secondKind_isFlat_iff` (Thm. 5.2), `firstKind_hasConstGaussCurv_iff` (Thm. 5.3), `secondKind_hasConstGaussCurv_iff` (Thm. 5.4), `firstKind_constGaussCurv_witnesses`, `secondKind_constGaussCurv_witnesses` |
| [`Minimal.lean`](Papers/arxiv_2605_29037/Minimal.lean) | Section 6 | `firstKind_meridian_minimal_ode_iff`, `secondKind_meridian_minimal_ode_iff`, `firstKind_isMinimal_iff` (Thm. 6.1, repaired), `secondKind_isMinimal_iff` (Thm. 6.2, repaired), `firstKind_minimal_liesInHyperplane` & `secondKind_minimal_liesInHyperplane` (Cor. 6.3), zero-discriminant counterexamples, non-flat minimal witnesses |
| [`ConstantMeanCurvature.lean`](Papers/arxiv_2605_29037/ConstantMeanCurvature.lean) | Section 7 | `hasDerivAt_cmcPrimitive`, `firstKind_hasConstMeanCurvNorm_iff` & `firstKind_hasConstMeanCurvNorm_on_nondegenerate_iff` (Thm. 7.1, repaired), `secondKind_hasConstMeanCurvNorm_iff` (Thm. 7.2, repaired), `κ ≡ 0` and constant-`f` counterexamples |
| [`ParallelMeanCurvature.lean`](Papers/arxiv_2605_29037/ParallelMeanCurvature.lean) | Section 8 | `normConnX_meanCurvVec_eq`, `normConnY_meanCurvVec_eq`, `firstKind_hasParallelMeanCurv_iff` (Thm. 8.1, repaired), `secondKind_pmc_case2_impossible`, `secondKind_hasParallelMeanCurv_iff` (Thm. 8.2, repaired), `firstKind_pmc_isCMC_and_liesInHyperplane` & `secondKind_pmc_isCMC_and_liesInHyperplane` (Cor. 8.3), `firstKind_pmc_case1_flat_counterexample`, `firstKind_pmc_case2_nbar_sign_counterexample` |
| [`ParallelNormMeanCurvature.lean`](Papers/arxiv_2605_29037/ParallelNormMeanCurvature.lean) | Section 9 | `firstKind_hasParallelNormMeanCurv_iff`, `secondKind_hasParallelNormMeanCurv_iff`, `firstKind_hasParallelNormMeanCurv_not_pmc_iff` (Thm. 9.1, repaired 3-case iff), `secondKind_hasParallelNormMeanCurv_not_pmc_iff` (Thm. 9.2, repaired 3-case iff), `thm91_thm92_errata_witnesses`, `firstKindThm91CorrectedWitness_not_pnm`, `secondKindThm92PaperCase2Witness_not_pnm`, `firstKindPNMCase1Witness_props` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2605_29037'
lake exe axioms --module 'Papers.arxiv_2605_29037'
```

## Formalization Notes

This document records mathematical discrepancies identified during the formalization of Victoria Bencheva and Velichka Milousheva, *"Timelike meridian surfaces of hyperbolic type in the Minkowski 4-space"* (`arXiv:2605.29037v1`, compiled source `Timelike_hyperbolic_meridian_surfaces_ArXiv.tex`). Each entry cites the exact location in `arXiv:2605.29037v1`, gives the compiling counterexample or verification in Lean 4, and summarizes the repaired statement.

### 1. Section 4, Eq. `(4.10)` (`\eqref{E:Eq-mer-derivative-2}`, lines 514–525) and Remarks 4.3(i) / 4.6(i) (lines 406, 560): Sign and derivative typos

- **Printed statements**:
  1. Equation `(4.10)` (`\eqref{E:Eq-mer-derivative-2}`, lines 514–525) prints
     $$\widetilde{\nabla}_Y Y = -\frac{\dot{f}}{f} X + \frac{\varkappa}{f} N_1 - \frac{\dot{g}}{f} N_2, \qquad \widetilde{\nabla}_X N_2 = -\varkappa_m X.$$
     (Separately, Section 4, line 252 refers in prose to the generating curve $\mathbf{c}$ on $\mathbb{H}^2(-1)$ as "timelike", whereas Section 4.2, line 428 correctly specifies $\langle t, t \rangle = 1$, i.e. spacelike.)
  2. Remark 4.3(i) (line 406) and Remark 4.6(i) (line 560) state that $\varkappa = 0$ implies $\widetilde{\nabla}_X N_1 = \widetilde{\nabla}_X N_2 = 0$.
- **Mathematical discrepancies**:
  1. For $\mathcal{M}^{II}_m$, the adapted frame satisfies $\langle X, X \rangle = -1$, $\langle Y, Y \rangle = 1$, $\langle N_2, N_2 \rangle = 1$, $\widetilde{\nabla}_Y X = \frac{\dot{f}}{f} Y$, and $\widetilde{\nabla}_X X = \varkappa_m N_2$. Metric compatibility yields
     $$\langle \widetilde{\nabla}_Y Y, X \rangle = -\langle Y, \widetilde{\nabla}_Y X \rangle = -\frac{\dot{f}}{f} \implies \widetilde{\nabla}_Y Y \text{ has } X\text{-component } +\frac{\dot{f}}{f} X,$$
     $$\langle \widetilde{\nabla}_X N_2, X \rangle = -\langle N_2, \widetilde{\nabla}_X X \rangle = -\varkappa_m \implies \widetilde{\nabla}_X N_2 = +\varkappa_m X.$$
  2. When $\varkappa = 0$, the vanishing ambient derivatives of $N_1$ are $\widetilde{\nabla}_X N_1 = \widetilde{\nabla}_Y N_1 = 0$ (yielding constant $N_1$ and hyperplane containment), whereas $\widetilde{\nabla}_X N_2 = \varkappa_m X \neq 0$ whenever $\varkappa_m \neq 0$.
- **Compiling counterexamples**:
  - `secondKind_derivative_signs_counterexample` in [`Witnesses.lean`](Papers/arxiv_2605_29037/Witnesses.lean) evaluates `secondKindSinhCoshWitness` ($f = \sinh$, $g = \cosh$, $\varkappa \equiv 0$) at $(u, v) = (1, 0)$ and proves that both printed minus signs in Eq. `(4.10)` fail and that $\langle l'(0), l'(0) \rangle = 1 \neq -1$.
  - `remark43_remark46_covDerivX_N2_counterexample` in [`Witnesses.lean`](Papers/arxiv_2605_29037/Witnesses.lean) proves that `firstKindCircleWitness` and `secondKindSinhCoshWitness` both have $\varkappa \equiv 0$ yet $\widetilde{\nabla}_X N_2 \neq 0$.
- **Formalized repairs**: `SecondKindMeridianSurface.covDerivY_Y_eq` and `SecondKindMeridianSurface.covDerivX_N2_eq` in [`SecondKindInvariants.lean`](Papers/arxiv_2605_29037/SecondKindInvariants.lean) establish the corrected Eq. `(4.10)` identities, and `FirstKindMeridianSurface.liesInHyperplane_of_kappa_eq_zero` / `SecondKindMeridianSurface.liesInHyperplane_of_kappa_eq_zero` prove hyperplane containment directly from $\widetilde{\nabla}_X N_1 = \widetilde{\nabla}_Y N_1 = 0$.

### 2. Section 6, Theorems 6.1 and 6.2 (`\ref{Th:meridSurfMin-1}`, `\ref{Th:meridSurfMin-2}`, lines 677–721): Sign of $f$ and omitted zero-discriminant planar boundary

- **Printed statements**: Both theorems write $f(u) = \pm\sqrt{u^2 + 2 a u + b}$ and require strict discriminant inequalities $b - a^2 > 0$ (Theorem 6.1) and $a^2 - b > 0$ (Theorem 6.2).
- **Mathematical discrepancy**:
  1. Under the standing assumption $f(u) > 0$ (Section 3, line 198), only the positive branch $f(u) = +\sqrt{u^2 + 2 a u + b}$ is valid.
  2. Requiring $b - a^2 > 0$ (resp. $a^2 - b > 0$) excludes minimal surfaces whose meridian has $b - a^2 = 0$ (resp. $a^2 - b = 0$), where $\dot{g} \equiv 0$, $g(u) = c$, and $f(u) = |u + a|$.
- **Compiling counterexamples**: `firstKind_minimal_zero_disc_counterexample` (`firstKindMinimalZeroDiscWitness`: $f(u) = u$, $g(u) = 0$, $\varkappa \equiv 0$ on $(0, \infty)$) and `secondKind_minimal_zero_disc_counterexample` (`secondKindMinimalZeroDiscWitness`) in [`Minimal.lean`](Papers/arxiv_2605_29037/Minimal.lean) prove that both surfaces are minimal yet admit no constants $a, b, c$ with $b - a^2 > 0$ (resp. $a^2 - b > 0$).
- **Formalized repair**: `firstKind_isMinimal_iff` and `secondKind_isMinimal_iff` in [`Minimal.lean`](Papers/arxiv_2605_29037/Minimal.lean) relax the discriminant condition to $b - a^2 \ge 0$ (resp. $a^2 - b \ge 0$), branching to $g(u) = c$ on the zero-discriminant boundary.

### 3. Section 7, Theorems 7.1 and 7.2 (`\ref{Th:meridSurfConstH}`, `\ref{Th:meridSurfConstH2}`, lines 750–800): Omitted $\varkappa \equiv 0$ case, sign of $a$, and failure of the Theorem 7.1 converse for constant $f$

- **Printed statements**: Theorems 7.1 and 7.2 state that $\|H\| = a = \mathrm{const}$ ($a \neq 0$) iff $\varkappa = b = \mathrm{const}$ with $b \neq 0$ and $\dot{f} = \varphi(f)$ given by the integral primitive, with $\dot{g} = \pm\sqrt{1 - \dot{f}^2}$ (Theorem 7.1) or $\dot{g} = \pm\sqrt{\dot{f}^2 - 1}$ (Theorem 7.2). (In addition, the proof of Theorem 7.1 at line 780 prints $1 + \varphi^2 + \frac{t}{2}(\varphi^2)' = \pm\sqrt{\varphi^2 + 1}\sqrt{4a^2 t^2 - b^2}$ in place of $\varphi^2 - 1 + \frac{t}{2}(\varphi^2)' = \pm\sqrt{1 - \varphi^2}\sqrt{4a^2 t^2 - b^2}$.)
- **Mathematical discrepancies**:
  1. **Omitted $b = 0$ ($\varkappa \equiv 0$) case**: Non-minimal CMC surfaces of both kinds occur with $\varkappa \equiv 0$.
  2. **Sign of $a$**: Since $\|H\| = \sqrt{\langle H, H \rangle} \ge 0$, nonzero constant mean curvature norm requires $a > 0$, not arbitrary $a \neq 0$.
  3. **Failure of the Theorem 7.1 converse when $\dot{f} \equiv 0$**: Differentiating $f \dot{g} = c \pm F_{a,b}(f)$ multiplies both sides by $\dot{f}$, which vanishes identically when $f$ is constant and places no restriction on $a$.
- **Compiling counterexamples**:
  - `firstKind_cmc_kappa_zero_counterexample` (`firstKindCircleWitness`: $f = \sin$, $g = \cos$, $\varkappa \equiv 0$ on $(0, \pi/2)$ has $\|H\| = 1$) in [`ConstantMeanCurvature.lean`](Papers/arxiv_2605_29037/ConstantMeanCurvature.lean).
  - `secondKind_cmc_kappa_zero_counterexample` (`secondKindSinhCoshWitness`: $f = \sinh$, $g = \cosh$, $\varkappa \equiv 0$ on $(0, \infty)$ has $\|H\| = 1$) in [`ConstantMeanCurvature.lean`](Papers/arxiv_2605_29037/ConstantMeanCurvature.lean).
  - `firstKind_cmc_constant_f_converse_counterexample` (`firstKindCylinderWitness 2 1`: $f \equiv 2$, $g(u) = u$, $\varkappa \equiv 1$ satisfies the printed integral-primitive equations for $a = 1$, $b = 1$, $c = 2 + F_{1,1}(2)$, yet has $\|H\| = \sqrt{2}/4 \neq 1$) in [`ConstantMeanCurvature.lean`](Papers/arxiv_2605_29037/ConstantMeanCurvature.lean).
- **Formalized repairs**: `firstKind_hasConstMeanCurvNorm_iff` (global algebraic equivalence allowing $b = 0$ and constant $f$), `firstKind_hasConstMeanCurvNorm_on_nondegenerate_iff` (integral-primitive equivalence under $\dot{f} \neq 0$ and $a > 0$, allowing $b = 0$), and `secondKind_hasConstMeanCurvNorm_iff` (global equivalence allowing $b = 0$, since $\dot{f} \neq 0$ holds automatically for $\mathcal{M}^{II}_m$) in [`ConstantMeanCurvature.lean`](Papers/arxiv_2605_29037/ConstantMeanCurvature.lean).

### 4. Section 8, Theorems 8.1 and 8.2 (lines 825–929): Flat Case (i) cylinders in Theorem 8.1, normal-vector sign in proof of Theorem 8.1(ii), and emptiness of Theorem 8.2(ii)

- **Printed statements**:
  1. Theorem 8.1(i) (line 834) asserts that every first kind meridian surface in Case (i) ($\varkappa \equiv 0$, $DH = 0$, $H \neq 0$) is a "non-flat CMC-surface".
  2. In the proof of Theorem 8.1(ii) (line 887), the constant normal vector is printed as $\bar{N}_1 = \frac{1}{\sqrt{\varkappa^2 + 1}}(N_1 \pm \varkappa N_2)$ for $g(u) = \pm u + b$.
  3. Theorem 8.2(ii) (lines 925–928) lists a second branch of $\mathcal{M}^{II}_m$ with $\varkappa = \mathrm{const} \neq 0$, $f(u) = a$, $g(u) = \pm u + b$.
- **Mathematical discrepancies**:
  1. A flat cylinder with $\varkappa \equiv 0$, $f \equiv r > 0$, $g(u) = u$ satisfies Case (i) of Theorem 8.1, $H \neq 0$, and $DH = 0$, yet is flat ($K \equiv 0$).
  2. In Theorem 8.1(ii), $\widetilde{\nabla}_Y N_1 = \frac{\varkappa}{a} Y$ and $\widetilde{\nabla}_Y N_2 = \frac{\mathrm{sg}}{a} Y$ ($\dot{g} = \mathrm{sg} \in \{1, -1\}$), so the parallel ambient normal vector is proportional to $\mathrm{sg}\, N_1 - \varkappa N_2$ (i.e. $N_1 \mp \varkappa N_2$ when $g(u) = \pm u + b$, opposite to the printed sign).
  3. For any second kind surface $\mathcal{M}^{II}_m$, the unit-speed relation $\dot{f}^2 - \dot{g}^2 = 1$ forces $\dot{f}(u)^2 \ge 1$, so $\dot{f} \neq 0$ everywhere. Hence no $\mathcal{M}^{II}_m$ has constant $f(u) = a$, and $D_X H = 0$ forces $\varkappa \equiv 0$, making Case (ii) of Theorem 8.2 empty.
- **Compiling counterexamples**:
  - `firstKind_pmc_case1_flat_counterexample` (`firstKindCylinderWitness 1 0`: satisfies `IsFlat`, `HasParallelMeanCurv`, $H \neq 0$, $\varkappa \equiv 0$, and Case (i) with $a = -1/2$, $c = 1/2$) in [`ParallelMeanCurvature.lean`](Papers/arxiv_2605_29037/ParallelMeanCurvature.lean).
  - `firstKind_pmc_case2_nbar_sign_counterexample` (`firstKindCylinderWitness 1 1`: proves $\widetilde{\nabla}_Y(N_1 + \varkappa N_2) \neq 0$ while $\widetilde{\nabla}_Y(N_1 - \varkappa N_2) = 0$) in [`ParallelMeanCurvature.lean`](Papers/arxiv_2605_29037/ParallelMeanCurvature.lean).
  - `secondKind_pmc_case2_impossible` (proving both that no non-minimal `SecondKindMeridianSurface` with `HasParallelMeanCurv` has $\varkappa \neq 0$, and that no `SecondKindMeridianSurface` has constant $f$) in [`ParallelMeanCurvature.lean`](Papers/arxiv_2605_29037/ParallelMeanCurvature.lean).
- **Formalized repairs**: `firstKind_hasParallelMeanCurv_iff`, `firstKind_pmc_case2_props` (using the constant normal $\mathrm{sg}\, N_1 - k_0 N_2$), and `secondKind_hasParallelMeanCurv_iff` (single-branch classification, together with `secondKind_pmc_case1_props` proving non-flatness for $\mathcal{M}^{II}_m$) in [`ParallelMeanCurvature.lean`](Papers/arxiv_2605_29037/ParallelMeanCurvature.lean).

### 5. Section 9, Theorems 9.1 and 9.2 (`\ref{Th:meridSurfParallelNorm}`, `\ref{Th:meridSurfParallelNorm-2}`, lines 971–1120): Omitted $\varkappa \equiv 0$ family, zero-discriminant boundary, spurious $c^2 \neq \varkappa^2$, and Case (ii) ODE/integration errors

- **Printed statements**: Both theorems assert a two-case classification for $DH_0 = 0$, $DH \neq 0$: Case (i) with $\varkappa \neq 0$, $f = \pm\sqrt{u^2 + 2au + b}$, and strict $b - a^2 > 0$ (resp. $a^2 - b > 0$); and Case (ii) with $\varkappa = \mathrm{const} \neq 0$, $c \neq 0$, $c^2 \neq \varkappa^2$, and explicit curves
  $$g(t) = \frac{a t^2}{2} - c t + b, \quad f(t) = \pm\left[\frac{\sqrt{1 - (a t - c)^2}(2 a t - c)}{4 a} + \frac{1}{2 a}\arcsin(a t - c)\right] \quad \text{(Theorem 9.1(ii))},$$
  $$g(t) = a \ln t + c t + b, \quad \dot{f}(t) = \pm\sqrt{\left(\frac{a}{t} + c\right)^2 + 1} \quad \text{(Theorem 9.2(ii))}.$$
- **Mathematical discrepancies**:
  1. **Omitted $\varkappa \equiv 0$ branch**: Whenever $\varkappa \equiv 0$, $f \varkappa_m + \dot{g} \neq 0$ on $I$, and $(f \varkappa_m + \dot{g})/(2 f)$ is non-constant, the normalized mean curvature vector $H_0 = \pm N_2$ is parallel while $H$ is not. This entire family is missed because the proof at line 1013 assumes $\alpha \neq 0$ and $\beta \neq 0$.
  2. **Omitted zero-discriminant boundary in Case (i)** and **$f > 0$**: As in Section 6, $b - a^2 = 0$ (resp. $a^2 - b = 0$) with $g(u) = c$ is omitted, and $f > 0$ excludes the minus sign.
  3. **Spurious condition $c^2 \neq \varkappa^2$**: Since $\langle H, H \rangle = \frac{\varkappa^2 + c^2}{4 f^2} > 0$ (line 1023) is a sum of squares, $c^2 = \varkappa^2$ is non-degenerate and produces valid surfaces.
  4. **ODE sign, variable-substitution, and integration errors in Case (ii)**: In the proof of Theorem 9.1(ii) (lines 1034–1049), substituting $z(t) = \sqrt{1 - \varphi^2(t)}$ with $t = f(u)$ into $\frac{t}{2}(\varphi^2)' + \varphi^2 - 1 = c\sqrt{1 - \varphi^2}$ gives $z' + \frac{1}{t} z = -\frac{c}{t}$ (not $z' - \frac{1}{t} z = \frac{c}{t}$), whose general solution is $z(t) = \frac{d_0}{t} + c_1$, i.e. $f \dot{g} = d_0 + c_1 f$, rather than $z(t) = a t - c$. In addition, lines 1043–1048 integrate with respect to $t$ as though $t$ were the arc-length parameter $u$ rather than $f(u)$, and miscompute $\int \sqrt{1 - (a t - c)^2}\,dt$ with factor $(2 a t - c)/(4 a)$ instead of $(a t - c)/(2 a)$, so the printed Theorem 9.1(ii) curve is not unit-speed. Even after correcting the antiderivative to make it unit-speed, neither the corrected Theorem 9.1(ii) curve nor the unit-speed printed Theorem 9.2(ii) curve has parallel normalized mean curvature vector field.
- **Compiling counterexamples** (all collected in [`Witnesses.lean`](Papers/arxiv_2605_29037/Witnesses.lean) and [`ParallelNormMeanCurvature.lean`](Papers/arxiv_2605_29037/ParallelNormMeanCurvature.lean)):
  - Omitted $\varkappa \equiv 0$ branch: `firstKindPNMKappaZeroWitness_props`, `secondKindPNMKappaZeroWitness_props`.
  - Zero-discriminant Case (i) boundary: `firstKindPNMZeroDiscWitness_props`, `secondKindPNMZeroDiscWitness_props`.
  - Equal-square $c^2 = \varkappa^2$: `firstKindPNMEqualSqWitness_props`, `secondKindPNMEqualSqWitness_props`.
  - Unit-speed failure of printed Theorem 9.1(ii): `thm91_paper_case2_not_unitSpeed` (evaluated at $t = 1$ for $a = 1, b = 0, c = 1/2$).
  - Failure of $DH_0 = 0$ on unit-speed corrected Theorem 9.1(ii): `firstKindThm91CorrectedWitness_not_pnm` ($a = 1, b = 0, c = 1/2, \varkappa \equiv 1$ on $(0, 1)$, where $(f \varkappa_m + \dot{g})'(1/2) = 2 \neq 0$).
  - Failure of $DH_0 = 0$ on printed Theorem 9.2(ii): `secondKindThm92PaperCase2Witness_not_pnm` ($a = 1, b = 0, c = 2, \varkappa \equiv 1$ on $(1, \infty)$, satisfying $c^2 = 4 \neq 1 = \varkappa^2$ yet failing `HasParallelNormMeanCurv`).
- **Formalized repairs**: `firstKind_hasParallelNormMeanCurv_not_pmc_iff` and `secondKind_hasParallelNormMeanCurv_not_pmc_iff` in [`ParallelNormMeanCurvature.lean`](Papers/arxiv_2605_29037/ParallelNormMeanCurvature.lean) prove the exact three-case classifications (Case (i) with $b - a^2 \ge 0$ / $a^2 - b \ge 0$; Case (ii) the $\varkappa \equiv 0$ family; Case (iii) $\varkappa \equiv k_0 \neq 0$, non-constant $f$, and $f \dot{g} = d_0 + c_1 f$ with $c_1 \neq 0$).
