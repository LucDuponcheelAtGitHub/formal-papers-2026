# Formalization of *On the Banach--Mazur radius of $\ell_\infty^n$* (`arXiv:2608.21112`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the paper:

> **Omer Friedland, Assaf Naor, and Pierre Youssef**,
> *On the Banach--Mazur radius of $\ell_\infty^n$*, `arXiv:2608.21112` (2026).

All definitions, lemmas, propositions, theorems, and remarks from the compiled source (`Rinfinity.tex`) are proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or unproved conjecture assumptions.

## Main Results Formalized

| Paper item (`Rinfinity.tex`) | Lean declaration (`Papers.arxiv_2608_21112.*`) | Statement summary |
|:--- |:--- |:--- |
| Introduction (lines 251, 265) | `banachMazurRadius`, `banachMazurRadius_strongDual_eq`, `banachMazurRadius_piLp_top_eq_piLp_one` | Definition of $\mathscr{R}_{\mathrm{BM}}(\mathbf{Z})$, duality $\mathscr{R}_{\mathrm{BM}}(\mathbf{Z}) = \mathscr{R}_{\mathrm{BM}}(\mathbf{Z}^*)$, and $\mathscr{R}_{\mathrm{BM}}(\ell_\infty^n) = \mathscr{R}_{\mathrm{BM}}(\ell_1^n)$ |
| Introduction (line 267) | `sqrt_le_banachMazurDist_euclideanSpace_piLp_top`, `banachMazurRadius_euclideanSpace` | $\mathscr{R}_{\mathrm{BM}}(\ell_2^n) = \sqrt{n}$ for every $n \in \mathbb{N}$ |
| Eq. (1) (line 282) | `ogParam`, `ogParam_eq_sInf_subset` | Equivalence of the ellipsoid-containment and operator-norm definitions of $\gamma_{\mathbf{X}}$ |
| Eq. (2) (line 286) | `banachMazurDist_piLp_one_le_ogParam_mul_sqrt` | $d_{\mathrm{BM}}(\ell_1^n, \mathbf{X}) \le \gamma_{\mathbf{X}} \sqrt{n}$ |
| Eqs. (3)–(5) (lines 311–324) | `tauParam`, `sigmaSet`, `lambdaSet`, `feasibleSet`, `kappaParam`, `ogParam_mul_sqrt_eq_kappaParam_zero` | Matrix factorization parameter $\tau_{\mathbf{X}}$, compactness of $\Sigma_{\mathbf{X}}, \Lambda_{\mathbf{X}}, \Lambda_{\mathbf{X}} + t\,\mathrm{conv}\,\Sigma_{\mathbf{X}}$, and $\gamma_{\mathbf{X}} \sqrt{n} = \kappa_{\mathbf{X}}(0)$ |
| Lemma 2 (`lem:relate the two optimizations`, lines 328–330; Section 2, lines 355–419) | `ogParam_mul_sqrt_le_kappaParam`, `isLeast_relate_optimizations`, `lemma_relate_optimizations` | $\gamma_{\mathbf{X}} \sqrt{n} = \min\{\kappa_{\mathbf{X}}(t) + t \kappa_{\mathbf{X}}(t)^2 : t \ge 0\}$ |
| Eqs. (6)–(8) & Section 3 Eqs. (16)–(21) (lines 334–351, 424–506) | `exists_det_maximizer_feasibleSet`, `detMaximizer_optimality_identities`, `invSqrtOpNorm_detMaximizer_le`, `invSqrtOpNorm_detMaximizer_le_rpow`, `kappaParam_le_of_pos`, `banachMazurDist_piLp_one_le_of_detMaximizer`, `banachMazurDist_piLp_one_le_of_pos` | Determinant maximizer $A_t$, first-order optimality and trace identity $\alpha^2 = n - t \|A_t^{-1/2}\|_{\mathbf{X} \to \ell_2^n}^2$, rank-one swap and Sherman–Morrison bound $\|A_t^{-1/2}\|_{\mathbf{X} \to \ell_2^n} \le \sqrt{2n}/\sqrt{\sqrt{4t+t^2}+t} \le \sqrt{n}/t^{1/4}$, and parametric bound $\sqrt{n}/t^{1/4} + n\sqrt{t}$ |
| **Theorem 1** (`thm:main`, lines 262–263) | `banachMazurDist_piLp_one_le`, `banachMazurDist_piLp_top_le`, `banachMazurRadius_piLp_one_le`, `banachMazurRadius_piLp_top_le`, `theorem_main` | Explicit bound $\mathscr{R}_{\mathrm{BM}}(\ell_\infty^n) \le 2 n^{2/3}$ and asymptotic form $\mathscr{R}_{\mathrm{BM}}(\ell_\infty^n) \lesssim n^{2/3}$ for all $n \in \mathbb{N}$ |
| Introduction parallelepiped form (lines 251, 265) | `unitCube`, `exists_parallelepiped_sandwich` | Every origin-symmetric convex body $K \subset \mathbb{R}^n$ ($n \ge 1$, `Convex.IsCenteredSymmetricConvexBody K`) admits an origin-symmetric parallelepiped $\mathcal{P} = T([-1, 1]^n)$ with $\mathcal{P} \subseteq K \subseteq (2 n^{2/3}) \mathcal{P}$ |
| **Remark 3** (`rem:gluskin`, lines 511–516) | `remark_gluskin_interpolation` | Deterministic ellipsoid-intersection interpolation $\mathbf{G}_\alpha$ ($B_{\mathbf{G}_\alpha} = B_{\mathbf{G}} \cap \alpha \mathcal{E}$) for $1 \le \alpha \le \sqrt{n}$, proving all displayed Banach–Mazur distance and radius bounds |

## Module Structure

- `Papers/arxiv_2608_21112.lean`: Umbrella module re-exporting all submodules below.
- `Papers/arxiv_2608_21112/Defs.lean`: Core definitions (`banachMazurRadius`, duality $\mathscr{R}_{\mathrm{BM}}(\mathbf{Z}) = \mathscr{R}_{\mathrm{BM}}(\mathbf{Z}^*)$ and $\mathscr{R}_{\mathrm{BM}}(\ell_\infty^n) = \mathscr{R}_{\mathrm{BM}}(\ell_1^n)$, `coordUnitBall`, `opNormToL2`, `invSqrtOpNorm`, `ogParam`, `tauParam`, `sigmaSet`, `lambdaSet`, `feasibleSet`, `kappaParam`).
- `Papers/arxiv_2608_21112/MatrixNorms.lean`: Rank-one matrix identities, operator-norm characterizations for $\|A^{-1/2}\|_{\mathbf{X} \to \ell_2^n}$, continuity of `invSqrtOpNorm`, Eq. (1) equivalence, and Eq. (2) ($d_{\mathrm{BM}}(\ell_1^n, \mathbf{X}) \le \gamma_{\mathbf{X}} \sqrt{n}$).
- `Papers/arxiv_2608_21112/Compactness.lean`: Compactness of $B_{\mathbf{X}}$, $\Sigma_{\mathbf{X}}$, $\mathrm{conv}\,\Sigma_{\mathbf{X}}$, $\Lambda_{\mathbf{X}}$, and $\Lambda_{\mathbf{X}} + t\,\mathrm{conv}\,\Sigma_{\mathbf{X}}$, attainment of $\tau_{\mathbf{X}}$, positive definiteness, and $\gamma_{\mathbf{X}} \sqrt{n} = \kappa_{\mathbf{X}}(0)$.
- `Papers/arxiv_2608_21112/OptimizationLemma.lean`: Section 2 proof of Lemma 2 (Eqs. (9)–(15)) via perturbation to invertible matrices, the explicit matrix $M = S(I_n + t S^{-1} C (S^*)^{-1})^{1/2}$, PSD ordering, and the Cauchy–Schwarz/Minkowski estimate.
- `Papers/arxiv_2608_21112/DetMaximizer.lean`: Section 3 analysis of the determinant maximizer $A_t$ (Eqs. (6), (8), and (16)–(21)), positive-weight normalization, first-order directional derivatives of $\det$, the trace identity $\alpha^2 = n - t \|A_t^{-1/2}\|_{\mathbf{X} \to \ell_2^n}^2$, rank-one swap, Sherman–Morrison inverse identity, and the resulting quadratic inequality.
- `Papers/arxiv_2608_21112/MainTheorem.lean`: Equation (7), the parametric bound $\sqrt{n}/t^{1/4} + n\sqrt{t}$, choice $t = n^{-2/3}$ yielding Theorem 1 ($\mathscr{R}_{\mathrm{BM}}(\ell_\infty^n) \le 2 n^{2/3}$), and the geometric parallelepiped squeezing theorem via `Convex.IsCenteredSymmetricConvexBody` and `Convex.MinkowskiNormedSpace`.
- `Papers/arxiv_2608_21112/GluskinRemark.lean`: Exact computation $\mathscr{R}_{\mathrm{BM}}(\ell_2^n) = \sqrt{n}$, Remark 3 (`rem:gluskin`), and a concrete $n = 2$ joint non-vacuity witness (`exists_joint_nonvacuity_witness`).

## Upstream Libraries Reused

The formalization builds directly on canonical shared carriers and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:
- `TauCeti.banachMazurDist`, `TauCeti.banachMazurDist_triangle`, `TauCeti.exists_norm_mul_norm_symm_eq_banachMazurDist` (`TauCeti.Analysis.Normed.Module.BanachMazur`)
- `TauCeti.banachMazurDist_strongDual_eq` (`PaperLib.Analysis.BanachLocalTheory.BanachMazur`)
- `TauCeti.banachMazurDist_euclideanSpace_le_sqrt_finrank` (`TauCeti.Analysis.InnerProductSpace.JohnEllipsoid`)
- `Convex.IsCenteredSymmetricConvexBody`, `Convex.MinkowskiNormedSpace` (`PaperLib.Geometry.Convex.MinkowskiNorm`)
- `Matrix.PosDef.invSqrt` (`PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix`, `TauCeti.Analysis.Matrix.Sqrt`)
- `Matrix.det_add_vecMulVec`, `Matrix.sherman_morrison_inv_add_smul_vecMulVec` (`PaperLib.LinearAlgebra.Matrix.Woodbury`)
- `Matrix.hasDerivAt_det_one_add_smul` (`TauCeti.Analysis.Calculus.FDeriv.Det.Basic`)
- `PiLp`, `EuclideanSpace`, `Matrix.PosDef`, `Matrix.PosSemidef`, `convexHull` (`Mathlib`)

## Source & Attribution

- **Title**: *On the Banach--Mazur radius of $\ell_\infty^n$*
- **Author(s)**: Omer Friedland, Assaf Naor, Pierre Youssef
- **Copyright**: Copyright © 2026 Omer Friedland, Assaf Naor, Pierre Youssef (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21112 (`arXiv:2608.21112v2`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
