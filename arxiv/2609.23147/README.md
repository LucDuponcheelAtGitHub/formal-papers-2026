# A Gaussian Chain-Rule Proof of the Banach-Space Hanson–Wright Bound (`arXiv:2609.23147`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Witold Bednorz, Rafal Martynek, and Rafal Meller,
*A Gaussian Chain-Rule Proof of the Banach-Space Hanson–Wright Bound* (`arXiv:2609.23147v1`,
`math.PR`, 2026), proving Theorem 1.1 (the matrix-family Gaussian width bound for finite, compact,
and bounded matrix families), Lemma 2.1 (linear Gaussian chain rule), Proposition 3.1 (correlated
quadratic comparison), Lemma 4.2 (Gaussian concentration $L^p$ moment estimate), Theorem 4.1
(Conjecture 2 of Adamczak, Latała, and Meller for Banach-space-valued Gaussian quadratic forms),
Conjecture 24 of Adamczak, Latała, and Meller, and the direct majorizing-measure chaining proof in
Appendix A.

## Source & Attribution

- **Title**: *A Gaussian Chain Rule Proof of the Banach Space Hanson Wright Bound*
- **Author(s)**: Witold Bednorz, Rafal Martynek, Rafal Meller
- **Copyright**: Copyright © 2026 Witold Bednorz, Rafal Martynek, Rafal Meller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.23147 (`arXiv:2609.23147v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Standard Gaussian measures `stdGaussian (EuclideanSpace ℝ (Fin m))`,
  matrix Hilbert–Schmidt and operator radii `ProbabilityTheory.matrixFrobRadius` and
  `ProbabilityTheory.matrixOpRadius`, finite-dimensional coefficient-span Hahn–Banach dual balls
  `StrongDual ℝ (coeffSpan a)`, and arbitrary real normed spaces `F : Type u`.
- **Formalization notes**: All numbered results are formalized faithfully without substantive
  deviations (see `## Formalization Notes`).

## Module Architecture

- [`Papers/arxiv_2609_23147.lean`](Papers/arxiv_2609_23147/): Top-level umbrella re-exporting all
  modules in `namespace Papers.arxiv_2609_23147`.
- [`Papers/arxiv_2609_23147/Defs.lean`](Papers/arxiv_2609_23147/Defs.lean): Euclidean set Gaussian width `w(T)` and
  radius `rad(T)`, matrix-family Gaussian parameters `W(𝒜)`, `S(𝒜)`, `B(𝒜)`, `Q(𝒜)` (paired with
  `ProbabilityTheory.matrixFrobRadius` for `H(𝒜)` and `ProbabilityTheory.matrixOpRadius` for
  `D(𝒜)`), ellipsoid-union Gaussian width identity `W(𝒜) = w(⋃_{A ∈ 𝒜} A B_2^d)`, and operator
  lower bound `√(2/π) D(𝒜) ≤ B(𝒜)`.
- [`Papers/arxiv_2609_23147/AdmissibleChaining.lean`](Papers/arxiv_2609_23147/AdmissibleChaining.lean): Appendix A
  zero-anchored admissible chaining approximations (Eq. (A.1)), dyadic-error retained
  step pruning, unweighted and weighted length budgets (Eqs. (A.2)–(A.3)), matrix seminorm
  Gaussian concentration (Eq. (A.4)), and simultaneous multi-scale edge concentration (Eq. (A.5)).
- [`Papers/arxiv_2609_23147/ChainRule.lean`](Papers/arxiv_2609_23147/ChainRule.lean): Maurer's Gaussian chain rule
  (Eq. (2.2)) and Lemma 2.1 (Eq. (2.1), linear Gaussian chain rule).
- [`Papers/arxiv_2609_23147/MatrixFamily.lean`](Papers/arxiv_2609_23147/MatrixFamily.lean): Proposition 3.1 (Eq. (3.2),
  correlated quadratic comparison `Q ≲ D S + B W`) and Theorem 1.1 (Eqs. (1.3)–(1.4)) for nonempty
  finite matrix families.
- [`Papers/arxiv_2609_23147/CompactMatrixFamily.lean`](Papers/arxiv_2609_23147/CompactMatrixFamily.lean): Remark 3.3
  (extension of Theorem 1.1 to nonempty compact and bounded matrix families in finite dimensions)
  and Conjecture 24 of `[ALM]` for finite and bounded parameter sets.
- [`Papers/arxiv_2609_23147/QuadraticMoment.lean`](Papers/arxiv_2609_23147/QuadraticMoment.lean): Banach-space quadratic
  chaos `X(g)`, parameters `M`, `H_F`, `D_F`, `B_0`, `W_F`, `B_F`, `S_F`, and Lemma 4.2
  (Eq. (4.2), Gaussian concentration `L^p` moment estimate).
- [`Papers/arxiv_2609_23147/QuadraticDuality.lean`](Papers/arxiv_2609_23147/QuadraticDuality.lean): Finite-dimensional
  coefficient-span Hahn–Banach matrix-family duality (`W = W_F`, `S = S_F`, `B = B_F`, `H = H_F`,
  `D = D_F`), orthogonal Gaussian decoupling `S_F ≤ M` (Eq. (4.4)), and diagonal splitting
  `B_F ≤ B_0 + H_F` (Eq. (4.5)).
- [`Papers/arxiv_2609_23147/BanachHansonWright.lean`](Papers/arxiv_2609_23147/BanachHansonWright.lean): Theorem 4.1
  (Conjecture 2 of `[ALM]`, Eq. (4.1)) for all `p ≥ 1` and all real normed spaces `F : Type u`,
  plus concrete non-vacuity witnesses including `ℓ^∞(ℕ)`.

## Source-to-Lean Correspondence

| Paper Result (`arXiv:2609.23147v1`) | Lean Declaration (`Papers.arxiv_2609_23147.*`) | Module |
|:--- |:--- |:--- |
| Section 1, Eqs. (1.1)–(1.2) (`W, S, B, H, D`) | `matrixGaussianWidth`, `decoupledChaosSup`, `fixedInputWidth`, `ProbabilityTheory.matrixFrobRadius`, `ProbabilityTheory.matrixOpRadius` | `Defs.lean` |
| Section 1, `W = w(⋃_{A ∈ 𝒜} A B_2^d)` & `√(2/π) D ≤ B` | `matrixGaussianWidth_eq_setGaussianWidth_iUnion_ellipsoid`, `sqrt_two_div_pi_mul_matrixOpRadius_le_fixedInputWidth` | `Defs.lean` |
| Theorem 1.1, Eq. (1.3) | `matrix_family_main_bound_finset`, `exists_matrix_family_main_bound_finset` | `MatrixFamily.lean` |
| Theorem 1.1, Eq. (1.4) | `matrix_family_p_bound_finset` | `MatrixFamily.lean` |
| Lemma 2.1, Eq. (2.1) | `linear_gaussian_chain_rule_sSup`, `linear_gaussian_chain_rule`, `exists_linear_gaussian_chain_rule` | `ChainRule.lean` |
| Section 2, Maurer's chain rule, Eq. (2.2) | `maurer_gaussian_chain_rule` | `ChainRule.lean` |
| Section 3, Eq. (3.1) & Proposition 3.1, Eq. (3.2) | `correlatedQuadSup`, `correlated_quad_comparison` | `Defs.lean`, `MatrixFamily.lean` |
| Section 3, Remark 3.3 (compact & bounded families) | `matrix_family_main_bound_isCompact`, `matrix_family_p_bound_isCompact`, `matrix_family_main_bound_isBounded`, `matrix_family_p_bound_isBounded` | `CompactMatrixFamily.lean` |
| Section 4, definitions `X(g), M, H_F, D_F, B_0, W_F, B_F, S_F` | `banachQuadChaos`, `banachChaosMean`, `banachFrobNorm`, `banachOpNorm`, `banachOffDiagWidth`, `banachGaussianWidth`, `banachFixedWidth`, `banachDecoupledSup` | `QuadraticMoment.lean` |
| Theorem 4.1, Eq. (4.1) (Conjecture 2 of `[ALM]`) | `banach_hanson_wright_moment`, `exists_banach_hanson_wright_moment` | `BanachHansonWright.lean` |
| Lemma 4.2, Eq. (4.2) | `banachQuadChaos_lp_le_moment`, `exists_banachQuadChaos_lp_le_moment` | `QuadraticMoment.lean` |
| Section 4, Eqs. (4.3)–(4.5) | `banachGaussianWidth_le_frob_add_offDiag_add_sqrt`, `banachDecoupledSup_le_banachChaosMean`, `banachFixedWidth_le_offDiag_add_frob` | `BanachHansonWright.lean`, `QuadraticDuality.lean` |
| Section 4, Conjecture 24 of `[ALM]` | `paramMatrix`, `paramMatrixFamily`, `alm_conjecture_24_finset`, `alm_conjecture_24_isBounded` | `CompactMatrixFamily.lean` |
| Appendix A, Eqs. (A.1)–(A.5) | `exists_admissible_approx_zero`, `tsum_norm_retainedDiff_le`, `tsum_two_rpow_mul_norm_retainedDiff_le`, `measureReal_matrixSeminorm_gt_le`, `measureReal_exists_edgeSet_matrixSeminorm_gt_le` | `AdmissibleChaining.lean` |

## Formalization Notes

All five numbered statements (Theorem 1.1, Lemma 2.1, Proposition 3.1, Theorem 4.1, and Lemma 4.2),
Remark 3.3, Conjecture 24 of `[ALM]`, and the direct chaining argument in Appendix A are formalized
faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s. In `linear_gaussian_chain_rule_sSup`, the symmetry hypothesis on `T` is retained
faithfully from Lemma 2.1 of the source preprint.
