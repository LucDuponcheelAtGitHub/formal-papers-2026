# Stokes' Theorem for Smooth Singular Cubes in Lean 4 (`arXiv:2605.01028v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Stokes' Theorem for Smooth Singular Cubes in Lean 4: True Pullback, Bridges to mathlib4, and Chain-Level $\partial^2 = 0$* (`arXiv:2605.01028v1`).

## Source & Attribution

- **Title**: *Stokes' Theorem for Smooth Singular Cubes in Lean 4: True Pullback, Bridges to mathlib4, and Chain-Level d^2=0*
- **Author(s)**: David B. Hulak, Arthur F. Ramos, Ruy J. G. B. de Queiroz
- **Copyright**: Copyright © 2026 David B. Hulak, Arthur F. Ramos, Ruy J. G. B. de Queiroz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01028 (`arXiv:2605.01028v1`); arXiv cs.LO / math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This development formalizes every theorem, proposition, lemma, corollary, and construction of `arXiv:2605.01028v1` inside `namespace Papers.arxiv_2605_01028`, verified with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Smooth singular cubes & true pullback**: Globally $C^\infty$ maps $\sigma : \mathbb{R}^{n+1} \to \mathbb{R}^m$ (`SmoothSingularCube`, bridged to `TauCeti.SingularCube` via `toTauCetiSingularCube`), face inclusions $\iota_{i,\varepsilon}$ and singular faces (`singularFace`), Fréchet-derivative differential-form pullback (`pullbackForm`), integration over $[0, 1]^{n+1}$ (`integrateForm`), naturality $\mathrm{d}(\sigma^*\omega) = \sigma^*(\mathrm{d}\omega)$ via `extDeriv_pullback` (`pullback_extDeriv`), the chain-rule face matching identity (`face_matching`), and the main singular cubical Stokes theorem (`singularStokes`).
- **Box Stokes & bridge to `mathlib4`**: Coordinate $n$-forms (`CoordNForm`), signed coefficients (`signedCoeff`), coordinate exterior derivative (`extDerivCoord`), general and $C^\infty$ box Stokes theorems (`stokes_on_box`, `stokes_smooth`) reduced to `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`, coefficient extraction `toCoordNForm`, the bridge theorem `extDeriv_topCoeff_eq_extDerivCoord`, unified `extDeriv` box Stokes `stokes_extDeriv_smooth`, and nilpotency $d^2 = 0$ (`dd_zero_abstract`, `stokes_dd_zero`).
- **Dimensional specializations & algebraic laws**: Fundamental Theorem of Calculus (`ftc_stokes`), rectangular Green's theorem (`green_stokes`, `green_four_edges`), arbitrary-dimensional divergence theorem consistency (`divergence_stokes`) and 3D Gauss (`gauss_3d`), integration by parts (`integration_by_parts`), the 1D agreement check (`ftc_paths_agree`), linearity (`extDerivCoord_add`, `extDerivCoord_smul`, `extDerivCoord_neg`, `extDerivCoord_zero`), graded Leibniz rule (`extDerivCoord_smulFun`), concrete coordinate checks, and functorial coefficient precomposition (`coeffPrecomp_*`).
- **Cubical & singular chains, $\partial^2 = 0$, and instantiations**: Formal $\mathbb{Z}$-linear combinations of boxes (`CubicalChain`, `stokes_cubicalChain`, `subdivision_stokes_equiv`, `Adjacent`, `shared_face_cancel`, `adjacent_boundary_simplifies`, `bdry_sq_sign_cancel`, `double_boundary_same_face`, `bdry_sq_geometric`), formal $\mathbb{Z}$-linear combinations of smooth singular cubes (`SingularChain`, `singularBoundary`, `stokes_singular_boundary`, `stokes_singular_chain`, `stokes_singular_chains`), chain-level $\partial(\partial\sigma) = 0$ and $\partial(\partial c) = 0$ via a sign-reversing involution (`bdry_bdry_chain_zero`, `bdry_bdry_chain_zero_general`, `bdry_bdry_integral_zero`), the non-axis-aligned polar annulus parametrization with exact area $3\pi$ (`annulusCube`, `annulus_singularStokes`, `annulus_integral_eq`), and 4D/5D/10D Stokes instantiations.

Consistent with the scope of `arXiv:2605.01028v1`, integration domains are unit parameter cubes $[0, 1]^{n+1}$ (via smooth singular cubes) and axis-aligned boxes $[a, b]$ rather than general smooth manifolds with boundary, atlases, or partitions of unity.

## Module & Section Map

| Source Section | Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1–2.4 | [`SingularCubes.lean`](Papers/arxiv_2605_01028/SingularCubes.lean) | `SmoothSingularCube`, `faceInclusion`, `singularFace`, `pullbackForm`, `integrateForm`, `pullback_extDeriv`, `face_matching`, `singularStokes` |
| §2.5 & §10.2 | [`SingularChains.lean`](Papers/arxiv_2605_01028/SingularChains.lean) | `SingularChain`, `singularBoundarySingle`, `singularBoundary`, `integrateChain`, `stokes_singular_boundary`, `stokes_singular_chain`, `stokes_singular_chains`, `bdry_bdry_chain_zero`, `bdry_bdry_chain_zero_general` |
| §3, §4, §8, §9 | [`BoxForms.lean`](Papers/arxiv_2605_01028/BoxForms.lean) | `CoordNForm`, `signedCoeff`, `extDerivCoord`, `boxIntegral`, `bdryIntegral`, `stokes_on_box`, `IsSmooth`, `stokes_smooth`, `extDerivCoord_add`, `extDerivCoord_smulFun`, `coeffPrecomp` |
| §5 & §10 | [`Bridge.lean`](Papers/arxiv_2605_01028/Bridge.lean) | `toCoordNForm`, `toCoordNForm_isSmooth`, `extDeriv_topCoeff_eq_extDerivCoord`, `stokes_extDeriv_smooth`, `dd_zero_abstract`, `stokes_dd_zero` |
| §6 & §6.1 | [`Specializations.lean`](Papers/arxiv_2605_01028/Specializations.lean) | `ftc_stokes`, `green_stokes`, `green_four_edges`, `divergence_stokes`, `gauss_3d`, `integration_by_parts`, `ftc_intervalIntegral`, `ftc_paths_agree` |
| §7 & §10.1 | [`CubicalChains.lean`](Papers/arxiv_2605_01028/CubicalChains.lean) | `CubicalBox`, `CubicalChain`, `stokes_cubicalChain`, `subdivision_stokes_equiv`, `Adjacent`, `shared_face_cancel`, `adjacent_boundary_simplifies`, `bdry_sq_sign_cancel`, `double_boundary_same_face`, `bdry_sq_geometric` |
| §2.4 & §11 (`Demo`) | [`Examples.lean`](Papers/arxiv_2605_01028/Examples.lean) | `annulusCube`, `annulusOneForm`, `annulus_singularStokes`, `annulus_integral_eq`, `unitSplit_adjacent`, `boxStokes_4d`, `boxStokes_5d`, `boxStokes_10d`, `singularStokes_4d`, `singularStokes_10d` |
| Root export | [`../arxiv-2605.01028.lean`](Papers/arxiv_2605_01028/) | Re-exports all seven modules |

## Related formalizations

- **Companion Lean/Rocq/Coq formalization (David B. Hulak, Arthur F. Ramos, Ruy J. G. B. de Queiroz)** ([https://github.com/d0d1/lean-stokes-theorem](https://github.com/d0d1/lean-stokes-theorem)) — Original Lean/Rocq/Coq formalization referenced in arXiv:2605.01028; this Lean 4 package is an independent AI-generated formalization from the paper.
