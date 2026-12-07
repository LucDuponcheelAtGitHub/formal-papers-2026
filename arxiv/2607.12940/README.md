# The symplectic Hadamard question (`arXiv:2607.12940`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 formalization of Dan Cristofaro-Gardiner's *The symplectic Hadamard question* (`arXiv:2607.12940v1`, single staged version, 2026-07-14), proving the affirmative answer to McDuff–Salamon's Symplectic Hadamard Question entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero external assumptions.

## Formalization Notes

**Formalized source version**: `arXiv:2607.12940` (single staged version, 2026-07-14; `hadamard_arxiv.tex`, lines 1–773).

No formalization notes were found in the compiled text of `arXiv:2607.12940`. Every theorem, proposition, lemma, equation, and appendix derivation in the paper formalized faithfully as stated without requiring any statement repairs or extra hypotheses.

## Source & Attribution

- **Title**: *The symplectic Hadamard question*
- **Author**: Dan Cristofaro-Gardiner
- **Identifier**: `arXiv:2607.12940` (single staged version, dated 2026-07-14), https://arxiv.org/abs/2607.12940
- **Copyright**: Copyright © 2026 Dan Cristofaro-Gardiner. Original source paper distributed under the Creative Commons Attribution 4.0 International License (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation & Non-Endorsement Notice**: This Lean 4 formalization (including `Papers/arxiv_2607_12940.lean`, all Lean 4 modules in `Papers/arxiv_2607_12940/`, this `README.md`) is an AI-generated adapted work translating and formalizing the paper's mathematical statements and proofs in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.
- **Errata**: None discovered; see `## Formalization Notes`.

## Scope & Main Theorem

Theorem `thm:main` ([`symplectic_hadamard`](Papers/arxiv_2607_12940/Main.lean) and [`symplectic_hadamard_exists_dim`](Papers/arxiv_2607_12940/Main.lean)) establishes:

> Let $(M, \omega, J, g)$ be a simply connected symplectic manifold with compatible almost complex structure $J$ inducing a complete Riemannian metric $g(u, v) = \omega(u, J v)$ whose sectional curvatures are everywhere nonpositive. Then $(M, \omega)$ is globally symplectomorphic to $(\mathbb{R}^{2n}, \omega_{\mathrm{std}})$.

Every compiled definition, equation, lemma, proposition, theorem, and appendix computation in `hadamard_arxiv.tex` is formalized directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Smooth boundaryless finite-dimensional Riemannian manifolds (`IsManifold I ∞ M`, `IsContMDiffRiemannianBundle I ∞ E`, `IsRiemannianManifold I M`, `CompleteSpace M`, `SimplyConnectedSpace M`) with Levi-Civita sectional curvature (`CovariantDerivative.leviCivitaConnection`, `sectionalCurvature`).
- Smooth symplectic forms (`TauCeti.SmoothTwoForm`, `IsSymplectic`) and smooth almost complex structures (`TauCeti.SmoothAlmostComplexStructure`), with the standard symplectic model `(EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), TauCeti.stdSymplecticForm.constSmooth)`.
- Joint intended-domain non-vacuity is certified by [`symplectic_hadamard_euclStd_witness`](Papers/arxiv_2607_12940/Main.lean), instantiating `symplectic_hadamard` on the flat Euclidean almost Kähler space `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))` for every `n : ℕ`.

## Module Structure

All paper declarations live strictly inside `namespace Papers.arxiv_2607_12940` and are re-exported by [`Papers/arxiv_2607_12940.lean`](Papers/arxiv_2607_12940/):

| Module | Paper correspondence | Key declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2607_12940/Defs.lean) | Introduction (L472), §2.1 (L498–508), §2.1.1 (L548–551) | `compatible_of_inner_eq_eval₂`, `inner_J_J`, `norm_J`, `eval₂_eq_inner_J_left`, `abs_eval₂_le_norm_mul_norm`, `twistOneForm`, `leviTwoForm`, `leviForm`, `IsStrictlyPlurisubharmonic`, `harveyLawsonRealForm`, `distSq` |
| [`LeviHessian.lean`](Papers/arxiv_2607_12940/LeviHessian.lean) | Appendix `sec:AI` (L665–688, `\eqref{eqn:bracketed}`, `\eqref{eqn:levi}`), §2.1.1 (`\eqref{eqn:language}`, L542–562) | `twistOneForm_eq_interior_mgradient`, `leviTwoForm_eq_lieDeriv_mgradient`, `inner_leviCivitaConnection_J_eq`, `lieDeriv_eval₂_J_eq_bracketed_add_hessian`, `leviForm_self_eq_hessian_add`, `harveyLawsonRealForm_eq_leviForm` |
| [`KeyEstimate.lean`](Papers/arxiv_2607_12940/KeyEstimate.lean) | §2.1 (L502–539), Lemma `lem:key` (`\eqref{eqn:keyestimate}`), §2.2.1 (L583, L600, L603), §2.3 (L649) | `contMDiff_distSq`, `distSqPrimitive`, `distSqLeviTwoForm`, `distSqLeviTwoForm_eval₂_J_eq_hessian_add`, `harveyLawsonRealForm_distSq_eq`, `distSqLeviTwoForm_ge_four_mul_norm_sq`, `isStrictlyPlurisubharmonic_distSq`, `tames_distSqLeviTwoForm`, `isSymplectic_distSqLeviTwoForm`, `norm_mgradient_distSq`, `abs_distSqPrimitive_le`, `mvfderiv_distSq_eq_zero_iff` |
| [`WeinsteinLiouville.lean`](Papers/arxiv_2607_12940/WeinsteinLiouville.lean) | §2.2.1 (`prop:weinstein`, L592–601) | `liouvilleVectorField`, `interior_distSqLeviTwoForm_liouvilleVectorField`, `isLiouvilleVectorField_liouvilleVectorField`, `distSqLeviTwoForm_liouvilleVectorField_J`, `mvfderiv_distSq_liouvilleVectorField`, `four_mul_norm_sq_liouvilleVectorField_le`, `norm_liouvilleVectorField_le`, `isCompleteVectorField_liouvilleVectorField`, `liouvilleVectorField_eq_zero_iff`, `mvfderiv_distSq_liouvilleVectorField_pos` |
| [`WeinsteinLocal.lean`](Papers/arxiv_2607_12940/WeinsteinLocal.lean) | §2.2.1 (`prop:weinstein`, L603) | `euclNormSq`, `exists_smooth_log_radial_cutoff`, `exists_poincare_primitive_with_quad_bound`, `exists_radial_coercivity_for_norm_sq_comp`, `exists_symplectomorphism_of_finrank_eq_zero` |
| [`WeinsteinGlobal.lean`](Papers/arxiv_2607_12940/WeinsteinGlobal.lean) | §2.2.1 (`prop:weinstein`, L603) | `exists_symplectomorphism_of_modified_liouville` |
| [`Weinstein.lean`](Papers/arxiv_2607_12940/Weinstein.lean) | §2.2.1, Proposition `prop:weinstein` (L585–605) | `exists_symplectomorphism_distSqLeviTwoForm_std` |
| [`MoserPrimitive.lean`](Papers/arxiv_2607_12940/MoserPrimitive.lean) | §2.3 (`prop:moser`, L629–649, `\eqref{eqn:jacobi}`, `\eqref{eqn:formbound}`) | `radialContraction`, `contMDiff_radialContraction`, `moserPrimitive`, `mextDerivₗ_moserPrimitive`, `norm_mfderiv_riemannianExp_smul_le`, `abs_moserPrimitive_le`, `abs_moserPrimitive_sub_distSqPrimitive_le` |
| [`Moser.lean`](Papers/arxiv_2607_12940/Moser.lean) | §2.3, Proposition `prop:moser` (L611–651) | `moserForm`, `moserForm_eval₂_J_ge_norm_sq`, `isSymplectic_moserForm`, `moserVectorField`, `norm_moserVectorField_le`, `exists_symplectomorphism_distSqLeviTwoForm` |
| [`Main.lean`](Papers/arxiv_2607_12940/Main.lean) | Theorem `thm:main` (L467–470, L655–657) | `symplectic_hadamard`, `symplectic_hadamard_exists_dim`, `symplectic_hadamard_euclStd_witness` |

## Shared Reusable Foundations Added

Two general textbook Riemannian-geometry leaf modules were contributed to `PaperLib/` and proved completely under standard Lean axioms:
- `PaperLib/Geometry/Riemannian/CartanHadamardExt.lean`: covering property of local Riemannian isometries from geodesically complete manifolds, the Cartan–Hadamard diffeomorphism `RiemannianGeometry.cartanHadamardDiffeomorph`, global normal domains, smoothness and gradient norm of `dist p · ^ 2`, and the global Hessian comparison lower bound `2 * ‖v‖ ^ 2 ≤ Hess (dist p · ^ 2) x v v`.
- `PaperLib/Geometry/Riemannian/LinearGrowthFlow.lean`: completeness of `C¹` autonomous and time-dependent vector fields with linear Riemannian distance growth on complete Riemannian manifolds via integral Grönwall bounds.

## Proof Notes

- **Identity `\eqref{eqn:levi}`**: The paper gives two proofs of `Ω(v, J v) = Hess_g(r²)(v, v) + Hess_g(r²)(J v, J v)`—a direct tensorial proof in the Appendix (`sec:AI`, L665–688) and a geometric reduction to Harvey–Lawson's Theorem 9.1 via embedded $J$-holomorphic curves and minimal surfaces (§2.1.1, L566–571). Our formalization proves the full identity `\eqref{eqn:levi}` via the self-contained tensorial calculation in [`LeviHessian.lean`](Papers/arxiv_2607_12940/LeviHessian.lean) and also formalizes the Harvey–Lawson complex Hessian dictionary `\eqref{eqn:language}` (`harveyLawsonRealForm_eq_leviForm`, `harveyLawsonRealForm_distSq_eq`).
- **Weinstein classification (`prop:weinstein`)**: The paper invokes Cieliebak–Eliashberg (`Cor. 11.21`, `Cor. 11.27`) to conclude from the single-critical-point Weinstein structure `(M, Ω, r², Z)` that `(M, Ω)` is symplectomorphic to `(ℝ^{2n}, ω_std)`. To remain 100% under standard Lean axioms with zero external axioms, [`WeinsteinLocal.lean`](Papers/arxiv_2607_12940/WeinsteinLocal.lean), [`WeinsteinGlobal.lean`](Papers/arxiv_2607_12940/WeinsteinGlobal.lean), and [`Weinstein.lean`](Papers/arxiv_2607_12940/Weinstein.lean) prove this conclusion directly by interpolating `θ` to the standard radial Darboux primitive near `p` using a logarithmic radial cutoff (preserving strict positivity of `dr²(Z̃)` away from `p` and global completeness of `Z̃`) and globalizing the Darboux chart via the flow of `Z̃`.

## Verification

All modules build cleanly with zero `sorry`s and zero linter errors, and every declaration depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2607_12940'
```
