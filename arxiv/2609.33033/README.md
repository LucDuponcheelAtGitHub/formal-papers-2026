# Formalization of the Galerkin Construction for the Two-Dimensional Navier--Stokes Equations in Lean (`arXiv:2609.33033`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Formalization of the Galerkin Construction for the Two-Dimensional Navier--Stokes Equations in Lean*
- **Author(s)**: Weinan Wang
- **Copyright**: Copyright © 2026 Weinan Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.33033 (`arXiv:2609.33033v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) all 21 mathematical theorems and propositions (6 theorems and 15 propositions) from `main.tex` (`arXiv:2609.33033`). All declarations reside strictly inside `namespace Papers.arxiv_2609_33033`.

### Formalization Scope Notes

- **Axiom footprint**: Every theorem and lemma relies solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external `megatheorem` declarations.
- **Remarks in the source text**:
  - Remark 1.1 (*Independent contemporaneous formalization*) is historical prose comparing independent formalizations and contains no formal claim.
  - Remark 2.4 (`rem:standard-spaces`, *Identification with classical spaces*) gives informal expository context identifying the closed core spaces $V_Q$ and $H_Q$ with $H^1_{0,\sigma}(Q^\circ)$ and $L^2_\sigma(Q^\circ)$ via mollification and classical trace theory; `TransportClosures.lean` formalizes the weak partial derivative identity (`integral_boxGradProj_mul_add_boxVelocityProj_fderiv_eq_zero`) and weak divergence-free condition (`integral_sum_boxVelocityProj_fderiv_eq_zero`) directly on $V_Q$.
- **Non-vacuity checks**: In addition to the paper's numbered results, `RectangleLerayHopf.lean` and `BoundedDomainGlobal.lean` include explicit intended-domain inhabitation theorems establishing nontrivial solutions (`u₀ ≠ 0`) on the unit square $Q = [0, 1]^2$ with nonzero forcing (`exists_nonzero_unitSquare_forced_box_leray_hopf`) and on the open unit disc $\Omega = B(0, 1) \subset \mathbb{R}^2$ (`exists_openUnitDisc_nontrivial_global_leray_hopf`).

## Module Map

- [Papers/arxiv_2609_33033.lean](Papers/arxiv_2609_33033/) — Umbrella module publicly exporting all 14 leaf modules below.
- [TransportIBP.lean](Papers/arxiv_2609_33033/TransportIBP.lean) — Rectangular domain geometry, Jacobian/divergence operators, scalar/vector transport integration by parts, and abstract finite-dimensional variational Galerkin cancellation (Propositions 5.1–5.2).
- [TransportClosures.lean](Papers/arxiv_2609_33033/TransportClosures.lean) — Solenoidal core $\mathcal{D}_\sigma(Q)$, Hilbert closures $H_Q, V_Q$, coordinate maps $J_Q, G_Q$, weak divergence-free identity, diffusion form $A_Q$, pivot map $\iota_Q$, and core Galerkin lifts (Proposition 5.3).
- [SpectralBases.lean](Papers/arxiv_2609_33033/SpectralBases.lean) — Finite-rank orthogonal projectors on Hilbert bases, singular-value paired bases for compact embeddings, dual $L^2$ derivative $1/2$-Hölder bounds, spectral compactness in $L^2(I; H)$, weak sequential compactness, weakly continuous representatives, and direct-sum energy weak lower semicontinuity (Propositions 5.10, 6.4, 7.1; Theorem 7.2).
- [VariationalODE.lean](Papers/arxiv_2609_33033/VariationalODE.lean) — Finite-dimensional variational Galerkin ODE local/global existence, exact energy identity, forcing work absorption, dual derivative estimates, uniqueness, horizon restriction, and time-test integration by parts (Theorem 6.1).
- [LadyzhenskayaPoincare.lean](Papers/arxiv_2609_33033/LadyzhenskayaPoincare.lean) — Two-dimensional Ladyzhenskaya inequality via Mathlib Sobolev embeddings, space--time $L^2(I; L^4(Q))$ interpolation, bounded skew trilinear convection form $b_Q$, Poincaré inequality on $V_Q$, and smooth stream-function solenoidal core construction (Propositions 5.4–5.5).
- [RellichGalerkin.lean](Papers/arxiv_2609_33033/RellichGalerkin.lean) — Reduction from $\widetilde{V}_Q$ and scalar $W_Q$ to $V_Q$, and multivariate Fourier Rellich compactness on the unit cube $[0, 1]^d$ (Propositions 5.6–5.7 and unit-cube case of Proposition 5.8).
- [RellichGalerkinSpaces.lean](Papers/arxiv_2609_33033/RellichGalerkinSpaces.lean) — General-rectangle Rellich compactness via affine rescaling, compact Gelfand triple, and singular-value spectral Galerkin spaces $H_m$, lifts $E_m$, and test projections $Q_m$ (Propositions 5.8, 5.9, 5.11).
- [RectangleGalerkin.lean](Papers/arxiv_2609_33033/RectangleGalerkin.lean) — Dual $L^2$ bounds on spectral Galerkin trajectories, admissible forcing, and unforced/forced spectral Galerkin solution families on rectangles (Propositions 6.2–6.3; Theorem 9.1).
- [RectangleLerayHopf.lean](Papers/arxiv_2609_33033/RectangleLerayHopf.lean) — Finite-horizon unforced and forced 2D Leray--Hopf weak solutions on rectangles and unit-square nontrivial forcing verification (Theorems 2.2 and 2.3).
- [BoundedDomainSpaces.lean](Papers/arxiv_2609_33033/BoundedDomainSpaces.lean) — Enclosing-rectangle construction, zero-extended solenoidal core $\mathcal{D}_\sigma(\Omega)$, spaces $H_\Omega, V_\Omega$, compact Gelfand triple, convection/diffusion forms, and almost-everywhere vanishing off $\Omega$.
- [BoundedDomainGalerkin.lean](Papers/arxiv_2609_33033/BoundedDomainGalerkin.lean) — Singular-value spectral Galerkin spaces and global-horizon-consistent ODE solutions on $\Omega \subset Q^\circ$.
- [BoundedDomainHorizon.lean](Papers/arxiv_2609_33033/BoundedDomainHorizon.lean) — Uniform energy and dual time-derivative $L^2$ bounds and diagonal subsequence extraction across all integer horizons $[0, N]$.
- [BoundedDomainLimits.lean](Papers/arxiv_2609_33033/BoundedDomainLimits.lean) — Space--time $L^2([0, N]; L^4(Q))$ Ladyzhenskaya convergence and finite-horizon weak-limit passage lemmas for convection, diffusion, and time derivatives.
- [BoundedDomainGlobal.lean](Papers/arxiv_2609_33033/BoundedDomainGlobal.lean) — Global-in-time Leray--Hopf weak solutions on arbitrary bounded open planar domains via overlap identification and open unit disc non-vacuity (Theorem 2.1).

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2609_33033`) | Module |
|:--- |:--- |:--- |
| Theorem 2.1 (`thm:open-domain-global`) | `exists_openDomain_global_leray_hopf`, `exists_openDomain_global_leray_hopf_of_isBounded` | `BoundedDomainGlobal` |
| Theorem 2.2 (`thm:box-energy-weak-limit`) | `exists_unforced_box_leray_hopf` | `RectangleLerayHopf` |
| Theorem 2.3 (`thm:forced-leray-hopf`) | `exists_forced_box_leray_hopf` | `RectangleLerayHopf` |
| Remark 2.4 (`rem:standard-spaces`) | Informal expository remark; weak derivative/divergence identities in `integral_boxGradProj_mul_add_boxVelocityProj_fderiv_eq_zero`, `integral_sum_boxVelocityProj_fderiv_eq_zero` | `TransportClosures` |
| Proposition 5.1 (`prop:box-transport-ibp`) | `integral_fderiv_apply_eq_neg_integral_mul_divergence`, `integral_inner_fderiv_eq_neg_of_face_zero`, `integral_inner_fderiv_self_eq_zero` | `TransportIBP` |
| Proposition 5.2 (`prop:box-variational-cancellation`) | `trilinear_skew_of_box_transport`, `trilinear_self_eq_zero_of_box_transport`, `isVariationalGalerkin_of_box_transport` | `TransportIBP` |
| Proposition 5.3 (`prop:box-energy-closures`) | `boxVelocitySpace`, `boxEnergySpace`, `boxVelocityProj`, `boxGradProj`, `denseRange_boxVelocityProj`, `injective_boxVelocityProj`, `boxDiffusionForm`, `boxPivotMap`, `injective_boxPivotMap`, `isVariationalGalerkin_of_boxSolenoidalCoreLift` | `TransportClosures` |
| Proposition 5.4 (`prop:box-ladyzhenskaya-convection`) | `norm_boxL4Map_sq_le`, `boxConvectionForm`, `abs_boxConvectionForm_le`, `boxConvectionForm_skew`, `norm_boxConvectionForm_diag_le`, `exists_box_ladyzhenskaya_convection` | `LadyzhenskayaPoincare` |
| Proposition 5.5 (`prop:box-poincare`) | `norm_boxVelocityProj_le_poincare`, `norm_boxEnergySpace_le_of_poincare`, `two_mul_dual_apply_le_of_poincare`, `exists_box_poincare` | `LadyzhenskayaPoincare` |
| Proposition 5.6 (`prop:box-rellich-reduction`) | `isCompactOperator_boxVelocityProj_of_full` | `RellichGalerkin` |
| Proposition 5.7 (`prop:box-scalar-rellich-reduction`) | `isCompactOperator_full_and_solenoidal_of_scalar` | `RellichGalerkin` |
| Proposition 5.8 (`prop:box-scalar-rellich`) | `isCompactOperator_boxScalarProj_cube`, `isCompactOperator_boxScalarProj`, `isCompactOperator_boxVelocityProj` | `RellichGalerkin`, `RellichGalerkinSpaces` |
| Proposition 5.9 (`prop:box-gelfand-leray-bound`) | `norm_compLp_boxEnergySpace_sq`, `norm_toLp_boxGalerkinLift_le`, `boxGelfandTriple_and_leray_bound` | `RellichGalerkinSpaces` |
| Proposition 5.10 (`prop:compact-embedding-singular-bases`) | `exists_singularValue_hilbertBases` | `SpectralBases` |
| Proposition 5.11 (`prop:box-spectral-galerkin-spaces`) | `boxGalerkinSpace`, `boxGalerkinLift`, `boxGalerkinTestProj`, `isVariationalGalerkin_boxGalerkin` | `RellichGalerkinSpaces` |
| Theorem 6.1 (`thm:variational-finite-dimensional`) | `exists_variationalSolution_local`, `variationalSolution_energy_identity`, `variationalSolution_apriori_estimate`, `exists_variationalSolution_global`, `norm_variationalDualDeriv_sq_le` | `VariationalODE` |
| Proposition 6.2 (`prop:box-spectral-dual-l2`) | `norm_boxSpectralDualDeriv_le`, `memLp_and_integral_norm_boxSpectralDualDeriv_sq_le` | `RectangleGalerkin` |
| Proposition 6.3 (`prop:box-zero-forcing-spectral-family`) | `exists_unforced_boxSpectralGalerkin_family` | `RectangleGalerkin` |
| Proposition 6.4 (`prop:dual-l2-holder`) | `hasDerivWithinAt_hilbertBasisProj_comp`, `integral_norm_derivWithin_hilbertBasisProj_sq_le`, `norm_hilbertBasisProj_sub_le_of_dual_l2` | `SpectralBases` |
| Proposition 7.1 (`prop:hilbert-projectors`) | `hilbertBasisSubspace`, `hilbertBasisProj`, `tendsto_hilbertBasisProj`, `tendsto_opNorm_sub_hilbertBasisProj_comp_of_isCompactOperator` | `SpectralBases` |
| Theorem 7.2 (`thm:spectral-l2-compactness`) | `exists_subseq_tendsto_Lp_and_uniform_proj`, `spectral_l2_compactness` | `SpectralBases` |
| Theorem 9.1 (`thm:forced-galerkin`) | `exists_forced_boxSpectralGalerkin_family` | `RectangleGalerkin` |

## Related formalizations

- **Companion Lean/Rocq/Coq formalization (Weinan Wang)** ([https://github.com/wwang-math/FluidGalerkinLean](https://github.com/wwang-math/FluidGalerkinLean)) — Original Lean/Rocq/Coq formalization referenced in arXiv:2609.33033; this Lean 4 package is an independent AI-generated formalization from the paper.
