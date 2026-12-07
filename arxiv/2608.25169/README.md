# Formalization of `arXiv:2608.25169`: *ChatGPT solved the dynamic construction problem of Malfatti circles*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- In Sections 2.1, 2.2, and 3.3 (`malfatti_2026.tex`, lines 287, 318, 487, 656, 850), the preprint writes $\nabla^2 T_q(X_{\mathrm{Mal}}) = I - \nabla^2 E_q(X_{\mathrm{Mal}}) = I - (1 - q) M$ for the first-order linearization (Fréchet derivative / Jacobian) of the vector-valued update map $T_q(X) = X - \nabla E_q(X)$; in Lean this is formalized directly as `HasFDerivAt (malfattiUpdate T q) (ContinuousLinearMap.id ℝ _ - (1 - q) • (malfattiMatrixM T).toEuclideanLin.toContinuousLinearMap) (malfattiConfig T)`.
- In Section 3.4.2 (`malfatti_2026.tex`, lines 880–910), the letter $H$ is reused to refer to the contact-error energy functional ($E_q$ / $F$, writing $\nabla H = 0$), whereas Eq. `(2.1.2)` denotes the $9 \times 9$ Hessian matrix at $X_{\mathrm{Mal}}$ by $H$; `NonStableCritical.lean` proves vanishing of both `gradient (malfattiEnergyF aharaTriangle)` and `gradient (malfattiEnergyEq aharaTriangle (9 / 10))` at the explicit non-Malfatti critical configurations.

## Source & Attribution

- **Title**: *ChatGPT solved the dynamic construction problem of Malfatti circles*
- **Author(s)**: Kazushi Ahara
- **Copyright**: Copyright © 2026 Kazushi Ahara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.25169 (`arXiv:2608.25169v1`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2608_25169.lean` and `Papers/arxiv_2608_25169/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical definitions, geometric constructions, discrete dynamical stability theorems, eigenvalue bounds, and explicit initial-value case studies of `arXiv:2608.25169` in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero `megatheorem` axioms, inside `namespace Papers.arxiv_2608_25169`:

- **Proved under standard Lean axioms**:
  - **Primitive PointLine construction modules (Sections 1.4 & 1.5)**: Orthogonal planar affine-line normal projection and point-to-line distance via `Submodule.starProjection`, the Line–Circle (LC) module (`lcStep`) bridged to `EuclideanGeometry.Sphere.IsTangent`, the Circle–Circle-circumscribed (CC) module (`ccStep`) bridged to `EuclideanGeometry.Sphere.IsExtTangent`, single-step contact-error contraction $d' = q d$, forward invariance, closed-form iterates $d_n = q^n d_0$, and asymptotic convergence to tangent circles for $|q| < 1$.
  - **Euclidean Malfatti geometry and Jacobian nonsingularity (Sections 1.3 & 2.1)**: Segment-tangency formulation `IsMalfattiCircles` on arbitrary nondegenerate planar triangles `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`, unconditional existence (`isMalfattiCircles_malfattiSphere`) via the Lob–Richmond quarter-angle formulas and unconditional uniqueness (`eq_malfattiSphere_of_isMalfattiCircles`), the side-projection contact system Eqs. `(2.1.3)`–`(2.1.5)` (`malfatti_sideAB_eq`, `malfatti_sideBC_eq`, `malfatti_sideCA_eq`), Fréchet differentiability and strictly positive determinant of the $3 \times 3$ radius Jacobian (`det_malfattiRadiusJacobian_pos`), and full linear independence of the nine linearized tangency constraints (`eq_zero_of_malfatti_linearized_constraints`).
  - **Nine-module Malfatti Markov process and Theorems 1 & 2 (Sections 1.6, 2.1 & 2.2)**: Simultaneous update `malfattiUpdate T q` on `EuclideanSpace ℝ (Fin 9)`, exact gradient-descent representation $T_q(X) = X - (1 - q)\nabla F(X) = X - \nabla E_q(X)$, positive definiteness of the $9 \times 9$ constraint Gram matrix $M$ and $q = 0.9$ Hessian $H = \frac{1}{10} M$, sharp Rayleigh bounds $2 \le \lambda_{\max}(M) \le 4$, local geometric convergence and local asymptotic stability for $q = 9 / 10$ (**Theorem 1**), local geometric convergence and local asymptotic stability throughout the exact triangle-dependent interval $1 - 2 / \lambda_{\max}(M) < q < 1$ together with nonlinear Lyapunov instability for $q < 1 - 2 / \lambda_{\max}(M)$ (**Theorem 2 (1)**), and the triangle-independent uniform stability criterion $1 / 2 < q < 1$ (**Theorem 2 (2)**).
  - **Equilateral spectrum, general $N$-circle LC–CC systems, and initial-value analysis (Sections 2.2, 3.3 & 3.4)**: Closed-form largest eigenvalue $\lambda_{\max}(M) = \frac{3 + \sqrt{5 - 2\sqrt{3}}}{2} \in (2.119, 2.120)$ and critical threshold $1 - \frac{2}{\lambda_{\max}(M)} = \frac{-1 + \sqrt{5 - 2\sqrt{3}}}{3 + \sqrt{5 - 2\sqrt{3}}} \in (0.056, 0.057)$ for every equilateral triangle; general $N$-circle simultaneous LC–CC gradient-descent systems on `EuclideanSpace ℝ (Fin (3 * N))` and positive-definite local stability (Section 3.3); failure of forward invariance for pairwise disjoint disks contained in the triangle arbitrarily close to $X_{\mathrm{Mal}}$ (Section 3.4.1); and full regular second-order linearization (`malfattiFullHessian`) establishing criticality ($\nabla F = 0$), overlap errors $c_{12} = c_{23} = c_{13} = -3 / 4$, mirror symmetry, and nonlinear Lyapunov instability for all $q < 1$ of the explicit non-Malfatti critical configuration on $A = (0, 2)$, $B = (-\sqrt{3}, -1)$, $C = (\sqrt{3}, -1)$ (Section 3.4.2).
- **Open global-basin conjecture (Section 3.4.3)**: In Section 3.4.3, the preprint reports a `10,000`-trial numerical experiment and states as an unproved conjecture that positive initial contact errors ($l_k > 0$ and $c_{ij} > 0$) imply global convergence $X_n \to X_{\mathrm{Mal}}$. That open question is formalized as `MalfattiPositiveErrorBasinQuestion : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ → Prop` (never assumed as an axiom), accompanied by unconditional proofs of its geometric disk-separation characterization (`isPositiveErrorConfig_geom`) and local geometric convergence on a nonempty open positive-error cone at `malfattiConfig T` (`exists_local_positiveError_geometricConvergence`).

## Module Mapping

| Source Section (`malfatti_2026.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §1.4 & §1.5, §§2.1–2.2 & §3.4.2 spectral tools | Planar line normal/distance, LC and CC modules, single-step $d' = q d$ contraction, closed-form iterates, `C¹` local geometric convergence, Rayleigh quotients, and symmetric nonlinear Lyapunov instability | [`Modules.lean`](Papers/arxiv_2608_25169/Modules.lean) |
| §§1.3 & 2.1 planar triangle preliminaries | Side lengths, affine side lines, interior angles, half-angle cotangents, orthonormal side frames, inward unit normals, and incenter/inradius projections | [`TriangleFrame.lean`](Papers/arxiv_2608_25169/TriangleFrame.lean) |
| §1.3 & §2.1 Eqs. `(2.1.3)`–`(2.1.5)` | `IsMalfattiCircles`, Lob–Richmond construction, unconditional existence and uniqueness, side-projection equations, $3 \times 3$ radius Jacobian determinant, and 9-constraint linearized independence | [`MalfattiCircles.lean`](Papers/arxiv_2608_25169/MalfattiCircles.lean) |
| §3.3 & §§1.6, 2.1–2.2 general framework | General $N$-circle simultaneous LC–CC update on `EuclideanSpace ℝ (Fin (3 * N))`, energies $F$ and $E_q$, gradient-descent identity, Gram matrix $M$, and positive-definite local stability & sharpness | [`MalfattiLike.lean`](Papers/arxiv_2608_25169/MalfattiLike.lean) |
| §1.6, §2.1 Eqs. `(2.1.1)`–`(2.1.2)` (**Theorem 1**), & §2.2 (**Theorem 2**) | Nine-module Malfatti Markov process on `EuclideanSpace ℝ (Fin 9)`, positive definiteness of $M$ and $H$, bounds $2 \le \lambda_{\max}(M) \le 4$, Theorem 1 ($q = 9 / 10$), and Theorem 2 ($1 - 2 / \lambda_{\max}(M) < q < 1$ and $1 / 2 < q < 1$) | [`MalfattiSystem.lean`](Papers/arxiv_2608_25169/MalfattiSystem.lean) |
| §2.2 (lines 707–709), §3.4.1, & §3.4.3 | Exact equilateral eigenvalue $\frac{3 + \sqrt{5 - 2\sqrt{3}}}{2}$ and critical $q$, one-step overlap of disjoint disks inside the triangle near $X_{\mathrm{Mal}}$, positive-error orthant geometry, local positive-error convergence, and `MalfattiPositiveErrorBasinQuestion` | [`EquilateralAndBasin.lean`](Papers/arxiv_2608_25169/EquilateralAndBasin.lean) |
| §2.1 full Hessian & §3.4.2 | Full regular Hessian `malfattiFullHessian`, concrete equilateral triangle $A=(0,2), B=(-\sqrt{3},-1), C=(\sqrt{3},-1)$, explicit non-Malfatti critical configuration and mirror image ($c_{ij} = -3/4$, $\nabla F = 0$), and nonlinear Lyapunov instability | [`NonStableCritical.lean`](Papers/arxiv_2608_25169/NonStableCritical.lean) |
| Umbrella re-export | Re-exports all seven modules under `namespace Papers.arxiv_2608_25169` | [`Papers/arxiv_2608_25169.lean`](Papers/arxiv_2608_25169/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2608_25169'
lake exe module-system 'Papers.arxiv_2608_25169'
```
