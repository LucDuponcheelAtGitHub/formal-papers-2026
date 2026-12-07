# Formalization of `arXiv:2604.20343`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yong Luo, *New inequalities for eigenvalues of the Dirichlet Laplacian on
the hyperbolic space* (`arXiv:2604.20343v1`, source `Luo-2026_V2.tex`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- **Scope**: Formalizes every original mathematical identity, proposition, theorem, and corollary
  of `arXiv:2604.20343v1` (`Luo-2026_V2.tex`), namely the conformal metric formulas (Eqs. (2.1)–(2.2)),
  Proposition 3.1 (Cheng–Yang's inequality, Eq. (3.1)), Theorem 1.2, Corollary 1.3, and Theorem 1.4,
  together with the prerequisite Poincaré, McKean/Barta, Rellich–Kondrachov, and discrete Dirichlet
  eigenbasis theory on bounded open domains in `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))`
  (`n = m + 1`).
- **Cited background literature**: Theorem 1.1 in Section 1 is a cited prior result of Luo and Zheng
  (`[LuoZ]`, 2026) quoted for comparison rather than proved in the paper; it is not separately
  declared in this formalization and is strictly implied by Theorem 1.2 since
  `(n - 1)² > n² - 2n - 4`.
- **Indexing convention**: Variational Dirichlet eigenvalues `dirichletEigenvalue Jm Ω k` are
  `0`-indexed (`k = 0, 1, ...` corresponds to `λ_{k+1}` in the paper), and `m : ℕ`
  parameterizes the horizontal hyperplane dimension so the ambient hyperbolic dimension is
  `n = m + 1`.
- **Non-vacuity**: Concrete bounded Euclidean ball witnesses inside `TauCeti.UpperHalfSpace` are
  verified in `witness_theorem1`, `witness_corollary1`, `witness_theorem2_dim2`, and
  `witness_theorem2_dim3`.

## Source & Attribution

- **Title**: *New inequalities for eigenvalues of the Dirichlet Laplacian on the hyperbolic space*
- **Author**: Yong Luo
- **Copyright**: Original paper copyright (c) 2026 Yong Luo
- **Identifier & Source**: [`arXiv:2604.20343v1`](https://arxiv.org/abs/2604.20343)
  (`Luo-2026_V2.tex`, publication date `2026-04-22`)
- **License**: Creative Commons Attribution 4.0 International
  ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/),
  [legal code](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties
- **Adaptation Notice**: Adapted in Lean 4 by translating and formalizing the mathematical
  definitions, statements, and proofs from the original LaTeX source; no endorsement by the
  original author is implied.

## Module Map

| Source section | Module | Main formalized contents |
| :--- | :--- | :--- |
| Section 2 (Eqs. (2.1)–(2.2)) & Section 3 calculations | `Papers.arxiv_2604_20343.Conformal` | `inner_mgradient_exp_rescale`, `laplaceBeltrami_exp_rescale`, `uhsFrame`, upper-half-space gradient/Laplacian/volume formulas for `coordFun`, `logHeightFun`, `arsinhRatioFun`, `bartaHeightFun`, `stripBarrierFun` |
| Regularity & domain support bridge | `Papers.arxiv_2604_20343.C1Approximation` | `ofC1Compact`, `toLp_ae_eq_zero_of_notMem`, smooth compact approximation on `SobolevH10` |
| Weak `L²` Sobolev multipliers & gradients | `Papers.arxiv_2604_20343.SobolevOperators` | `lpMulByBoundedCLM`, `gradNormMulLp`, `gradDotLp`, `laplaceMulLp`, `chengYangDivOp` |
| Integration by parts on `SobolevH10` | `Papers.arxiv_2604_20343.WeakIntegrationByParts` | Weak divergence identities and norm-squared identity `norm_sq_chengYangDivOp_of_bounded_grad_laplace` without `H²` regularity |
| Section 3, Proposition 3.1 (Eq. (3.1)) | `Papers.arxiv_2604_20343.ChengYang` | `gradNormMul`, `chengYangDiv`, and `chengYang_ineq` (Proposition 3.1 / Eq. (3.1)) |
| Hyperbolic Poincaré & Barta bounds | `Papers.arxiv_2604_20343.HyperbolicPoincare` | `isCompact_closure_of_isBounded_uhs`, `tMin`/`tMax`/`rhoMin`/`rhoMax`, `poincare_smoothCompactSupport_uhs`, `barta_massForm_le_dirichletForm`, `barta_dirichletEigenvalue_zero_ge` |
| Upper-half-space frame operators | `Papers.arxiv_2604_20343.UHSFrameOperators` | `uhsFrameHorizLp`, `uhsFrameVertLp`, `dirichletForm_eq_sum_norm_sq_uhsFrame`, exact `gradNormMul`/`chengYangDiv` formulas for `coordFun`, `logHeightFun`, `arsinhRatioFun` |
| Compact embedding & spectral eigenbasis | `Papers.arxiv_2604_20343.HyperbolicSpectrum` | `isCompactOperator_toLp_uhs`, `not_finiteDimensional_rangeClosure_toLp_uhs`, `exists_hyperbolic_dirichlet_eigenbasis` |
| Sections 1 & 3, Theorem 1.2, Corollary 1.3, Theorem 1.4 | `Papers.arxiv_2604_20343.MainTheorems` | `theorem1_hyperbolic_eigenvalue_ineq`, `corollary1_hyperbolic_eigenvalue_ineq`, `theorem2_hyperbolic_eigenvalue_ineq`, and concrete ball witnesses `witness_theorem1`, `witness_corollary1`, `witness_theorem2_dim2`, `witness_theorem2_dim3` |
| Top-level import | `Papers.arxiv_2604_20343` | Aggregates all nine submodules publicly |
