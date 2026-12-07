# Formalization of `arXiv:2606.24572v1` (M. S. Shikakhwa)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Vector and Canonical Components of the Momentum Operator in 3D Euclidean Space Spanned by General Curvilinear Coordinates*
- **Author(s)**: M. S. Shikakhwa
- **Copyright**: Copyright © 2026 M. S. Shikakhwa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24572 (`arXiv:2606.24572v1`); DOI: https://doi.org/10.1088/1361-6404/ae68c4; European Journal of Physics 47 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This project formalizes all mathematical definitions, derivations, identities, commutation relations, and coordinate specializations in Sections 1–3 and Appendices A.1–A.3 of `arXiv:2606.24572v1` (`pedagogical_momentum_GCC_arxiv.tex`), built on `EuclideanSpace ℝ (Fin D)`, `EuclideanSpace ℂ (Fin D)`, `TauCeti.coordinateDeriv`, `PaperLib.Analysis.CurvilinearCoordinate.Jacobian`, and `PaperLib.Analysis.CurvilinearCoordinate.MetricFrame`.

All declarations in this formalization are proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero conjecture hypotheses. Nine local statement discrepancies in the compiled source are formally refuted by explicit counterexamples on genuine coordinate systems and repaired in the corresponding general theorems; see [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2606_24572.lean](Papers/arxiv_2606_24572/): root export module re-exporting all six formalization modules.
- [Operators.lean](Papers/arxiv_2606_24572/Operators.lean): complex vector algebra and calculus on `EuclideanSpace ℂ (Fin D)`, volume-weighted $L^2(\sqrt{g}\,\mathrm{d}q)$ scalar and vector pairings, quantum momentum operators (`momVec`, `naiveMomVecComp`, `hermitianMomVecComp`, `symDeriv`, `canonMom`, `naiveScalarMom`), `laplaceBeltramiCoord`, `hamiltonian`, symmetrized vector-scalar product `symVecScalarOp`, symmetrized covariant projection `symDotProj`, and operator commutators.
- [PolarCoordinates.lean](Papers/arxiv_2606_24572/PolarCoordinates.lean): Section 2 and Appendix A.1 (2D polar frame, metric, integration-by-parts proofs of non-Hermiticity of naive components and `-i ħ ∂_r`, Hermiticity of `-i ħ ∂_φ`, `momVec`, `hermitianMomVecComp`, and `canonMom`, polar Laplacian, Heisenberg commutator decomposition `A + B + C`, symmetrized forms, projections, and polar canonical commutation relations).
- [GeneralCurvilinear.lean](Papers/arxiv_2606_24572/GeneralCurvilinear.lean): Sections 3.1–3.3 and Appendix A.2 (position vector expansion, curvilinear integration by parts, Christoffel divergence identity, Hermiticity of `momVec`, `hermitianMomVecComp`, and `canonMom`, general Heisenberg equation of motion with mass factor included, Christoffel expansions, symmetrized representations, and fixed-index / summed covariant projections).
- [SphericalCoordinates.lean](Papers/arxiv_2606_24572/SphericalCoordinates.lean): Appendix A.3 (3D spherical unit frame, covariant/contravariant bases, metric and inverse metric, volume element $\sqrt{g} = |r^2 \sin\theta|$, spherical Laplacian, vanishing divergence sum, Heisenberg velocity identity, Hermitian vector components, canonical scalar momenta, and symmetrized projections).
- [GeneralCurvilinearCommutators.lean](Papers/arxiv_2606_24572/GeneralCurvilinearCommutators.lean): Section 1 Jacobian determinant modulus representation of `canonMom`, Section 3 inverse Jacobian Kronecker delta contractions, Section 3.4 commutation relations (`[q^a, p_b^H]`, `[p_a^H, p_b^H] = 0`, `[p_a^H, vec_p]`, and repaired `[p_a^H, vec_p_b^H]`), and a concrete check on `sphericalMap` at $(1, \pi/2, \pi)$.
- [ErrataCounterexamples.lean](Papers/arxiv_2606_24572/ErrataCounterexamples.lean): standing-hypothesis non-vacuity witnesses in spherical and polar coordinates, 3D non-Hermiticity witnesses for naive radial momenta, and explicit counterexamples refuting all nine compiled source discrepancies.
- [PaperLib/Analysis/CurvilinearCoordinate/MetricFrame.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Calculus/CurvilinearCoordinate/MetricFrame.lean): reusable paper-independent differential-geometric frame infrastructure (covariant/contravariant bases, metric tensor, Christoffel symbols of the second kind, Koszul formula, Voss–Weyl identity, vanishing frame divergence, compact-support coordinate integration by parts, and `nonlinearShearMap` non-vacuity witness).

## Verification

Verified on Lean `v4.36.0` via:
- `lake build --no-ansi -q PaperLib.Analysis.CurvilinearCoordinate.MetricFrame Papers.arxiv_2606_24572`
- `lake exe runLinter --no-build PaperLib.Analysis.CurvilinearCoordinate.MetricFrame Papers.arxiv_2606_24572`
- `lake exe module-system PaperLib.Analysis.CurvilinearCoordinate.MetricFrame Papers.arxiv_2606_24572`
- `lake exe axioms --module PaperLib.Analysis.CurvilinearCoordinate.MetricFrame` and `lake exe axioms --module Papers.arxiv_2606_24572`

## Formalization Notes

This document records statement discrepancies identified in the compiled LaTeX source `pedagogical_momentum_GCC_arxiv.tex` (`arXiv:2606.24572v1`, M. S. Shikakhwa). Each discrepancy below is accompanied by a formal counterexample proved in `Papers/arxiv_2606_24572/ErrataCounterexamples.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine curvilinear coordinate systems satisfying all standing assumptions, together with the repaired theorem in the formalization.

1. **Contravariant vs. covariant projection in Eq. (2) (`pedagogical_momentum_GCC_arxiv.tex:50-52`)**
   - *Source text*: Writes $p_n = \frac{1}{2}(\vec{p}_n \cdot \vec{u}^{\,n} + \vec{u}^{\,n} \cdot \vec{p}_n)$ using the contravariant basis vector $\vec{u}^{\,n}$, whereas extracting the canonical scalar component from the vector momentum requires contracting with the covariant basis vector $\vec{u}_n$ as in Eq. (28) and Eq. (42).
   - *Counterexample*: `Papers.arxiv_2606_24572.erratum_leaf_definition_contravariant_false` exhibits a polar admissible $C^\infty$ wavefunction `polarWavefn₁` at $q = (3/2, \pi/2)$ in `polarDomain` where contracting either `hermitianMomVecComp` or `naiveMomVecComp` along $\vec{u}^{\,\phi} = r^{-1}\hat{\bm{e}}_\phi$ fails to equal `canonMom`.
   - *Repair*: `canonMom_polar_phi_eq_symDotProj`, `canonMom_eq_symDotProj_hermitianMomVecComp`, `canonMom_eq_symDotProj_momVec`.

2. **Diagonal Christoffel symbols $\Gamma^i_{ii}$ (`pedagogical_momentum_GCC_arxiv.tex:386`)**
   - *Source text*: States that Christoffel symbols of the second kind "vanish when all indices are the same" ($\Gamma^i_{ii} = 0$). While $\Gamma^i_{ii} = 0$ holds in Cartesian, polar, and spherical coordinates, it fails for general curvilinear coordinate systems. (Note that Eq. (39) itself remains valid unconditionally even when $\Gamma^1_{11} \ne 0$, because the $k = 1$ terms $+\frac{1}{2}\Gamma^1_{11}\vec{u}^{\,1}$ and $-\frac{1}{2}\Gamma^1_{11}\vec{u}^{\,1}$ cancel identically, as proved in `hermitianMomVecComp_christoffel_three_zero`.)
   - *Counterexample*: `Papers.arxiv_2606_24572.erratum_christoffel_diag_nonzero` constructs the global $C^\infty$ diffeomorphism `cubicWarpMap` ($q_0 \mapsto q_0 + q_0^3$, $q_1 \mapsto q_1$, $q_2 \mapsto q_2$, with Jacobian determinant $1 + 3 q_0^2 \ge 1$ everywhere) and proves $\Gamma^0_{00}(1, 0, 0) = 3/2 \ne 0$.
   - *Repair*: `Curvilinear.sum_partialDeriv_volumeFactor_smul_contravariantBasis_eq_zero`, `div_volumeFactor_contravariantBasis_christoffel`, `hermitianMomVecComp_christoffel`, and `hermitianMomVecComp_christoffel_three_zero` hold for arbitrary $C^2$ nondegenerate coordinate maps without assuming $\Gamma^i_{ii} = 0$.

3. **Omitted mass factor in Eq. (36) (`pedagogical_momentum_GCC_arxiv.tex:394`; minor notation typo on line `404`)**
   - *Source text*: Writes $m \frac{d\vec{r}}{dt} = \frac{1}{i\hbar}[\vec{r}, H]$ on line `394`, omitting the mass factor $m$ on the right-hand side (compare the polar Heisenberg equation on line `217`, which includes $m$). Note also a minor typographical misprint on line `404` writing $\tilde{u}^i$ for $\vec{u}^i$.
   - *Counterexample*: `Papers.arxiv_2606_24572.erratum_heisenberg_missing_mass_false` shows that `(i ħ)⁻¹ [vec_r, H] ψ ≠ momVec` on `sphericalMap` at $(1, \pi/2, \pi)$ for every $m \notin \{0, 1\}$.
   - *Repair*: `heisenberg_eq_motion_general` proves the exact identity with `(m / (i ħ)) • [vec_r, H] ψ`.

4. **Omitted $-i\hbar$ factor in scalar canonical component display (`pedagogical_momentum_GCC_arxiv.tex:436`)**
   - *Source text*: Writes $p_1^H =: (\partial_1 + \frac{\Gamma_{1k}^k}{2}) = \frac{1}{2}(\vec{u}_1 \cdot \vec{p}_1^{\,H} + \vec{p}_1^{\,H} \cdot \vec{u}_1)$, omitting the $-i\hbar$ factor in the first displayed expression.
   - *Counterexample*: `Papers.arxiv_2606_24572.erratum_canonMom_missing_neg_i_hbar` proves that neither `symDeriv` nor $\partial_0 + \frac{1}{2}\sum_k \Gamma^k_{0k}$ equals `canonMom` in spherical coordinates for any $\hbar \ne 0$.
   - *Repair*: `canonMom_eq_christoffel`.

5. **Missing summation or Kronecker delta in Eq. (44) and Appendix A.2 (`pedagogical_momentum_GCC_arxiv.tex:463, 577-599`)**
   - *Source text*: States $p_a^H = \frac{1}{2}(\vec{u}_a \cdot \vec{p}_b + \vec{p}_b \cdot \vec{u}_a)$ on line `463` (and with $\vec{p}_b^{\,H}$ in Appendix A.2, lines `577-599`) for fixed free indices $a, b$ without summing over $b$ or retaining the Kronecker delta $\delta_a^b$ in lines `590-599`. When $a \ne b$, the fixed-index symmetrized contraction evaluates to $0$ (for `hermitianMomVecComp`) rather than $p_a^H$.
   - *Counterexample*: `Papers.arxiv_2606_24572.erratum_appendixA2_unsummed_false` proves for $a = 0$, $b = 1$ on `sphericalMap` at $(1, \pi/2, \pi)$ that the unsummed-index projection fails to recover `canonMom` (for both `hermitianMomVecComp` and `naiveMomVecComp`).
   - *Repair*: `symDotProj_covariant_hermitianMomVecComp` evaluates to `if a = b then canonMom else 0`, and `canonMom_eq_sum_symDotProj_hermitianMomVecComp` / `canonMom_eq_sum_symDotProj_naiveMomVecComp` recover `canonMom` upon summing over $b$.

6. **Omitted factor $1/2$ on $(\partial_b \vec{u}^b)\Psi$ in Eq. (45) (`pedagogical_momentum_GCC_arxiv.tex:472`)**
   - *Source text*: Expands $\vec{p}_b^{\,H}\Psi = -i\hbar(\vec{u}^b(\partial_b\Psi) + \frac{1}{2\sqrt{g}}(\partial_b\sqrt{g})\vec{u}^b\Psi + (\partial_b\vec{u}^b)\Psi)$, dropping the coefficient $1/2$ in front of $(\partial_b \vec{u}^b)\Psi$.
   - *Counterexample*: `Papers.arxiv_2606_24572.erratum_p_on_psi_missing_half_false` refutes the coefficient-1 expression for $b = 1$ ($\theta$) on `sphericalMap` at $(1, \pi/2, \pi)$.
   - *Repair*: `hermitianMomVecComp_expanded_action`.

7. **Unsymmetrized contraction $\vec{u}_a \cdot \vec{p}_b^{\,H}\Psi$ in Eq. (46) (`pedagogical_momentum_GCC_arxiv.tex:477`)**
   - *Source text*: Claims $p_a^H \Psi = \vec{u}_a \cdot \vec{p}_b^{\,H}\Psi = \vec{p}_b^{\,H}\Psi \cdot \vec{u}_a$ without symmetrizing the differential operator across $\vec{u}_a$ (and with unsummed $b$). Because $\vec{u}_a$ depends on coordinates and $\vec{p}_b^{\,H}$ contains $\partial_b\vec{u}^b$, the unsymmetrized dot product fails to reproduce $p_a^H \Psi$ both for fixed $a \ne b$ and after summing over $b$ (where $\vec{u}_a \cdot \vec{p}\Psi = -i\hbar\partial_a\Psi$).
   - *Counterexample*: `Papers.arxiv_2606_24572.erratum_unsymmetrized_dot_false`.
   - *Repair*: `complexDot_covariant_hermitianMomVecComp`, `complexDot_covariant_momVec`, and `canonMom_eq_symDotProj_momVec`.

8. **Omitted derivative term $(\hbar^2/2)\sum_k (\partial_b\Gamma^b_{ak})\vec{u}^k$ in Eq. (49) (`pedagogical_momentum_GCC_arxiv.tex:494`)**
   - *Source text*: Writes $[p_a^H, \vec{p}_b^{\,H}] = \frac{i\hbar}{2}\Gamma_{ak}^b(\vec{u}^{\,k} p_b^H + p_b^H \vec{u}^{\,k})$, pulling the coordinate-dependent Christoffel symbol $\Gamma_{ak}^b$ outside the anticommutator with $p_b^H$. Because $p_b^H$ differentiates $\Gamma_{ak}^b$, factoring $\Gamma_{ak}^b$ outside drops the additive term $\frac{\hbar^2}{2}\sum_k (\partial_b\Gamma_{ak}^b)\vec{u}^{\,k}$.
   - *Counterexample*: `Papers.arxiv_2606_24572.erratum_cr2_missing_christoffel_deriv_false` verifies directly on `sphericalMap` at $(1, \pi/2, \pi)$ with $a = 1$ ($\theta$) and $b = 0$ ($r$), where $\partial_r\Gamma^r_{\theta\theta} = -1$, that the two sides differ in the vertical component by $\hbar^2 / 2$.
   - *Repair*: `canonMom_hermitianMomVecComp_comm_sym` places $\Gamma_{ak}^b \vec{u}^{\,k}$ inside the anticommutator, and `canonMom_hermitianMomVecComp_comm` proves the expanded form with the explicit $(\hbar^2/2)\sum_k(\partial_b\Gamma^b_{ak})\vec{u}^k$ term.

9. **Extra factor $1/r$ before $\vec{u}^\phi\partial_\phi$ in Appendix A.1 (`pedagogical_momentum_GCC_arxiv.tex:566`)**
   - *Source text*: Writes $\frac{m}{i\hbar}[\vec{r}, H] = -i\hbar\bigl[\vec{u}^r\partial_r + \frac{1}{r}\vec{u}^\phi\partial_\phi + \frac{1}{2r}(\partial_r(r\vec{u}^r) + \partial_\phi(r\vec{u}^\phi))\bigr]$, whereas $\vec{u}^\phi = \frac{1}{r}\hat{\bm{e}}_\phi$ already incorporates the factor $1/r$, so the middle term is $\vec{u}^\phi\partial_\phi$ rather than $\frac{1}{r}\vec{u}^\phi\partial_\phi$.
   - *Counterexample*: `Papers.arxiv_2606_24572.erratum_appendixA1_extra_inv_r_false` witnesses the discrepancy on `polarMap` at $(2, \pi/2) \in \mathrm{polarDomain}$.
   - *Repair*: `heisenberg_comm_polar_eq_mv`.
