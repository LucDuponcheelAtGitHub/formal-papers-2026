# Global small data radial symmetric solutions of 3D semilinear Euler-Poisson-Darboux equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Qianqian Li, Qiao Xin, Huicheng Yin,
*Global small data radial symmetric solutions of 3D semilinear Euler-Poisson-Darboux equations*
(`arXiv:2608.29258v1`).

## Source & Attribution

- **Title**: *Global small data radial symmetric solutions of 3D semilinear Euler-Poisson-Darboux equations*
- **Author(s)**: Qianqian Li, Qiao Xin, Huicheng Yin
- **Copyright**: Copyright © 2026 Qianqian Li, Qiao Xin, Huicheng Yin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29258 (`arXiv:2608.29258v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in `Papers.arxiv_2608_29258` are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin 3)`, `Function.IsRadial`,
Laplacian `Δ`, Gauss hypergeometric function `₂F₁`, and moving-boundary Leibniz differentiation).
All declarations live strictly inside `namespace Papers.arxiv_2608_29258`.

## Module Map

- [Papers/arxiv_2608_29258.lean](Papers/arxiv_2608_29258/): top-level umbrella export.
- [Defs.lean](Papers/arxiv_2608_29258/Defs.lean): critical exponents, Liouville/Riemann parameters, classical EPD solution
  predicate `IsEPDSol`, Gauss hypergeometric Riemann kernel `epdKernel`, linear/nonlinear operators
  `wLin`, `nonlinOp`, `fixedPtOp`.
- [WeightedSpace.lean](Papers/arxiv_2608_29258/WeightedSpace.lean): complete weighted radial Banach space
  `WeightedRadialSpace κ` (`X_κ`) and nonzero compactly supported witness
  `weightedRadialSpace_nonzero_witness`.
- [KernelEstimates.lean](Papers/arxiv_2608_29258/KernelEstimates.lean): pointwise bounds on `epdAuxF`, `epdKernel`, `epdK0`,
  `epdK1`, and compactly supported radial initial data estimates.
- [LinearEstimates.lean](Papers/arxiv_2608_29258/LinearEstimates.lean): weighted `X_κ` linear estimate
  `linear_weighted_estimate` (`wLinSpace`).
- [LinearPDE.lean](Papers/arxiv_2608_29258/LinearPDE.lean): `C²` regularity, initial conditions, PDE satisfaction, and
  radial origin behavior of `psiLin` and `wLin`.
- [LiouvilleKernel.lean](Papers/arxiv_2608_29258/LiouvilleKernel.lean): hypergeometric ODE, kernel wave PDEs, characteristic
  identities, and forward Liouville equivalence (`IsLiouvilleWSol`, `IsLiouvillePsiSol`).
- [LiouvilleEquiv.lean](Papers/arxiv_2608_29258/LiouvilleEquiv.lean): forward Liouville transformation theorem
  `liouville_forward_w` from `IsEPDSol` to `IsLiouvilleWSol`.
- [LiouvilleInverse.lean](Papers/arxiv_2608_29258/LiouvilleInverse.lean): converse Liouville equivalence
  `isEPDSol_of_isLiouvillePsiSol` and `C¹` boundary regularity
  `liouvillePsi_contDiffOn_one_of_isEPDSol`.
- [RepresentationFormula.lean](Papers/arxiv_2608_29258/RepresentationFormula.lean): Riemann identity and representation
  formulae (`homogeneous_representation`, `inhomogeneous_representation`, `full_representation`,
  `full_representation_nonlinear`).
- [NonlinearKernel.lean](Papers/arxiv_2608_29258/NonlinearKernel.lean): odd inhomogeneous representation, nonlinear
  representation (`nonlinear_representation_formula`), characteristic kernel bounds, and
  `characteristic_integral_bound`.
- [NonlinearCharBounds.lean](Papers/arxiv_2608_29258/NonlinearCharBounds.lean): outer and inner characteristic kernel
  estimates for the `X_κ` operator.
- [NonlinearEstimates.lean](Papers/arxiv_2608_29258/NonlinearEstimates.lean): `nonlinOpSpace` well-definedness and
  nonlinear weighted estimates `nonlinear_weighted_estimates`.
- [NonlinearPDE.lean](Papers/arxiv_2608_29258/NonlinearPDE.lean): `C²` regularity, PDE satisfaction, and radial origin
  behavior of `psiNonlin` and `nonlinOp`.
- [MainTheorem.lean](Papers/arxiv_2608_29258/MainTheorem.lean): Banach contraction fixed point `existsUnique_fixedPtOpSpace`,
  PDE upgrade `isEPDSol_of_fixedPt`, Volterra light-cone uniqueness `epdSol_unique_on_Ici`,
  main theorem `global_small_data_radial_solution`, and concrete nonzero witness
  `global_small_data_radial_solution_witness`.

## Source-to-Lean Declaration Map

| Source reference | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| `\eqref{qq:1}`, `\eqref{YHC-02}`, `\eqref{YHC-03}` | `straussExponent`, `fujitaExponent`, `critExponent`, `max_five_thirds_one_add_two_div_of_ge_three`, `IsEPDSol` | `Defs.lean` |
| `\label{re1}` (`(A1)` regime split) | `regime_dichotomy_of_gt_critExponent` | `Defs.lean` |
| `\eqref{eq:kappa-range}`, `\eqref{eq:Xkappa}` | `IsAdmissibleKappa`, `exists_admissible_kappa`, `WeightedRadialSpace` | `Defs.lean`, `WeightedSpace.lean` |
| `\label{lem:hypergeometric}` | `hypergeometric_ode_and_zero` | `LiouvilleKernel.lean` |
| `\label{lem:kernel-equation}` | `epdKernel_pde_t`, `epdKernel_pde_s`, `epdKernel_characteristic` | `LiouvilleKernel.lean` |
| `\label{lem:homogeneous-representation}` | `homogeneous_representation` | `RepresentationFormula.lean` |
| `\label{lem:inhomogeneous-representation}` | `inhomogeneous_representation` | `RepresentationFormula.lean` |
| `\label{prop:full-representation}` | `full_representation`, `full_representation_nonlinear` | `RepresentationFormula.lean` |
| `\label{lem:Phi}` | `epdAuxF_deriv_bounds` | `KernelEstimates.lean` |
| `\label{lem:kernel-pointwise}` | `epdKernel_bound`, `epdKernel_deriv_bound`, `epdK0_epdK1_bounds` | `KernelEstimates.lean` |
| `\label{prop:linear}` | `wLinSpace`, `linear_weighted_estimate` | `LinearEstimates.lean` |
| `\label{lem:nonlinear-representation}` | `nonlinear_representation_formula`, `nonlinear_deriv_representation_formula`, `nonlinear_sub_representation_formula`, `nonlinear_sub_deriv_representation_formula` | `NonlinearKernel.lean` |
| `\label{lem:characteristic-kernel}` | `characteristic_kernel_outer_bounds`, `characteristic_kernel_inner_bounds` | `NonlinearKernel.lean` |
| `\label{lem:characteristic-integral}` | `charIntegral`, `characteristic_integral_bound` | `NonlinearKernel.lean` |
| `\label{prop:nonlinear}` | `nonlinOpSpace`, `nonlinear_weighted_estimates` | `NonlinearEstimates.lean` |
| `\label{thm:main}` | `global_small_data_radial_solution`, `epdSol_unique_on_Ici`, `global_small_data_radial_solution_witness` | `MainTheorem.lean` |
