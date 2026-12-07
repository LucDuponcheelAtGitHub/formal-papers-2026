# Lyapunov Unstable Motion Bifurcating from a Circular Vortex Filament (`arXiv:2604.15655v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Masashi Aiki and Mitsuo Higaki, *Lyapunov Unstable Motion Bifurcating from a Circular Vortex Filament* (`arXiv:2604.15655v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Lyapunov Unstable Motion Bifurcating from a Circular Vortex Filament*
- **Author(s)**: Masashi Aiki, Mitsuo Higaki
- **Copyright**: Copyright © 2026 Masashi Aiki, Mitsuo Higaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15655 (`arXiv:2604.15655v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Overview

The paper studies the periodic Localized Induction Equation (LIE)
$$\bm{x}_t = \bm{x}_s \times \bm{x}_{ss} \qquad \text{in } \mathbb{T} \times (0, \infty), \quad \mathbb{T} = \mathbb{R} / (2\pi R\mathbb{Z}),$$
modeling the motion of a closed vortex filament of circumference $L = 2\pi R$ in $\mathbb{R}^3$. While the translating circular vortex filament
$$\bm{x}^R(s, t) = R\cos\Bigl(\frac{s}{R}\Bigr)\bm{e}_1 + R\sin\Bigl(\frac{s}{R}\Bigr)\bm{e}_2 + \frac{t}{R}\bm{e}_3$$
is orbitally stable modulo axial rotations $Q_z^\alpha$ and translations in $\mathbb{R}^3$, Aiki and Higaki construct for every integer wavenumber $k \ge 2$ a smooth one-parameter family $\{\bm{x}^{(\lambda)}\}_{\lambda \in (-\varepsilon_k, \varepsilon_k)}$ of non-circular axial screw motions bifurcating from $\bm{x}^R$ at critical angular velocity $\Omega_k = \sqrt{k^2 - 1}/R^2$ that remain $O(|\lambda|)$-close in $H^2(\mathbb{T})^3$ to the symmetry orbit manifold $\Sigma$ for all $t \ge 0$, yet drift linearly in time away from $\bm{x}^R(s, t)$ for every $\lambda \ne 0$ because their axial translation speed satisfies
$$V^\lambda = \frac{1}{R} - \frac{k^2(k^2 - 1)}{2R^3}\lambda^2 + o(\lambda^2) \qquad (\lambda \to 0).$$

All definitions, intermediate reductions, spectral calculations, and Theorem 1.5 are formalized in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

All paper declarations live inside `namespace Papers.arxiv_2604_15655.VortexFilament` and are re-exported by `Papers.arxiv_2604_15655` (`Papers/arxiv_2604_15655.lean`):

- **`Papers/arxiv_2604_15655/AxialGeometry.lean`**: Canonical basis of $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), cross-product calculus, axial rotation group $Q_z^\alpha$ (`axialRot`), circular profile $\bm{x}_0^R$, Frenet–Serret frame $\{\bm{t}, \bm{n}, \bm{b}\}$, pointwise equivalence between the screw profile equation and the unified second-order equation, and pointwise Frenet–Serret perturbation identities (equations (3.3), (3.4), (3.7), (3.8), and (3.9)).
- **`Papers/arxiv_2604_15655/Defs.lean`**: Periodic filament Sobolev spaces $H^m(\mathbb{T})^3$ (`FilamentSobolev`), spatial calculus, circle-shift and axial-rotation isometries, bilinear Sobolev cross and dot products, the Localized Induction Equation (`IsLIESolution`, equation `(LIE)`), the symmetry orbit manifold $\Sigma$ (`orbitManifold`, equation (1.1)) and orbital distance (`distToOrbit`, equation (1.2)), axial screw motions (`screwMotion`, `IsAxialScrewMotion`, Definition 1.1, equation (1.3), and Remark 1.2), critical angular velocities (`criticalAngVel`, equation (1.4)), and Sobolev Frenet–Serret perturbation operators (`frenetPertProfile`, `pertQuadSobolev`, `pertArcDefectSobolev`, `pertTangentialSobolev`, `pertNormalSobolev`, `pertBinormalSobolev`).
- **`Papers/arxiv_2604_15655/AxialScrewMotion.lean`**: Section 2 and Section 3.1:
  - **Lemma 2.1**: `distToOrbit_screwMotion` and `IsAxialScrewMotion.distToOrbit_eq` (time-invariance of $\operatorname{dist}(\bm{x}(t), \Sigma)$ along axial screw motions).
  - **Lemma 2.2**: `isLIESolution_screwMotion_iff` (equivalence of `(LIE)` with the stationary screw profile equation (2.1)).
  - **Proposition 2.3**: `isUnifiedProfile_of_isScrewProfile`, `screwSlipFn`, `screwSlipFn_eq_and_isScrewProfile_of_isUnifiedProfile`, and `isAxialScrewMotion_screwMotion_of_isUnifiedProfile` (equivalence with the unified second-order system (2.2) and recovery of the constant tangential slip velocity $c$).
  - **Perturbation synthesis (equations (3.9) and (3.10))**: `pertTangential_normal_binormal_arc_sobolev_id`, `pertTangentialSobolev_eq_zero_of_nbc`, and `isAxialScrewMotion_frenetPertProfile_of_nbc` (a posteriori recovery of $\mathcal{T} = 0$ and synthesis of unit-speed axial screw motions from $\mathcal{N} = \mathcal{B} = \mathcal{C} = 0$ under positive tangential stretch).
- **`Papers/arxiv_2604_15655/Reduction.lean`**: Section 3.2 and Section 3.3:
  - Parity and zero-mean Sobolev subspaces $X_{\mathrm{odd}}, Y_{\mathrm{odd}}, Z_{\mathrm{odd}}, \dot{X}_{\mathrm{even}}, \dot{Y}_{\mathrm{even}}, \dot{Z}_{\mathrm{even}}$, elimination operator $\mathcal{F}$ (`elimMap`, equations (3.11)–(3.13)), and smoothness (`contDiff_elimMap`).
  - **Proposition 3.1 (equation (3.14))**: `exists_elimImplicit`, `elimImplicitFn`, `contDiffOn_elimImplicitFn`, and `fderiv_elimImplicitFn_base_apply` (Implicit Function Theorem elimination of $(\delta V, u, v_0)$ as smooth functions of $(\Omega, v^\perp, w)$ and exact Fréchet derivative at $(\Omega, 0, 0)$).
  - Reduced operator $\mathcal{G}$ (`reducedOp`, equations (3.15)–(3.16)), linearized operator $\mathcal{L}_\Omega$ (`linearizedOp`, equation (3.17)), Fourier mode matrix $M_l(\Omega)$ (`modeMatrix`), null-space generator $\Phi_k$ (`nullModeGenerator`, equation (3.18)), and exact kernel characterization `ker_linearizedOp_criticalAngVel` ($\ker \mathcal{L}_{\Omega_k} = \operatorname{span}\{\Phi_k\}$).
- **`Papers/arxiv_2604_15655/Bifurcation.lean`**: Section 3.4 and Main Theorem 1.5:
  - **Lemma 3.2 (equation (3.19))**: `range_linearizedOp_criticalAngVel`, `isFredholm_linearizedOp_criticalAngVel`, `isClosed_range_linearizedOp_criticalAngVel`, `rank_quotient_range_linearizedOp_criticalAngVel`, `inner_linearizedOpDeriv_nullModeGenerator`, `linearizedOpDeriv_nullModeGenerator_not_mem_range`, and `isCrandallRabinowitzAt_reducedOp` (Fredholmness, closed codimension-one range $\mathrm{range}(\mathcal{L}_{\Omega_k}) = \ker\langle \cdot, \Phi_k \rangle_{H^2}$, and spectral transversality $\mathcal{L}'_{\Omega_k}\Phi_k \notin \mathrm{range}(\mathcal{L}_{\Omega_k})$).
  - **Theorem 1.5 (parts (1) and (2))**: `lyapunov_unstable_axial_screw_bifurcation` (existence of smooth bifurcation branches of axial screw motions at every critical angular velocity $\Omega_k$, $k \ge 2$, uniform $O(|\lambda|)$ orbital closeness to $\Sigma$, quadratic axial velocity slowdown $V^\lambda = \frac{1}{R} - \frac{k^2(k^2-1)}{2R^3}\lambda^2 + o(\lambda^2)$, and linear-in-time secular drift $\|\bm{x}^{(\lambda)}(s, t) - \bm{x}^R(s, t)\| \ge \gamma t$).

### Supporting Periodic Sobolev Modules

Re-usable integer-order periodic Sobolev infrastructure on `AddCircle T` (`T > 0`) resides in `PaperLib/Analysis/Sobolev/AddCircle/`:
- `PaperLib.Analysis.Sobolev.AddCircle.Basic`
- `PaperLib.Analysis.Sobolev.AddCircle.Algebra`
- `PaperLib.Analysis.Sobolev.AddCircle.Parity`
- `PaperLib.Analysis.Sobolev.AddCircle.Witnesses`
