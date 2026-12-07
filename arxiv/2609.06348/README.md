# A High-Rank Gap Theorem for Type-I Bounded Symmetric Domains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yun Gao, *A High-Rank Gap Theorem for Type-I Bounded Symmetric Domains*
(`arXiv:2609.06348`).

## Source & Attribution

- **Title**: *A High-Rank Gap Theorem for Type-I Bounded Symmetric Domains*
- **Author(s)**: Yun Gao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.06348 (`arXiv:2609.06348v1`); arXiv math.CV (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, analytic and geometric lemmas, propositions, theorems,
corollaries, and optimality examples in the compiled preprint (`highrankgaporthogonal828.tex`,
Sections 1–6), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and no additional axioms.

Notes on exact formalization statements:
- `gap_block_decomposition` (Theorem 1.1) and `not_mapsTo_typeIDomain_of_gap` (Corollary after
  Theorem 1.1) hold under `r < s` without requiring `2 ≤ r` (as noted in Section 1 of the preprint,
  the proof works identically for `r = 1`).
- The target inequality `r' < s'` from Theorem 1.1 is derived automatically from `r < s`, `1 ≤ k`,
  and `k * (s - r) ≤ s' - r'`.

## Module Map

### Reusable Domain Theory (`PaperLib`)

- `PaperLib.Geometry.BoundedSymmetricDomain.ShilovBoundary`: Type-I rectangular matrix domains
  `Matrix.typeIDomain r s`, compact closures `closure (Matrix.typeIDomain r s)`, row-coisometric
  Shilov boundaries `Matrix.shilovBoundary r s`, standard basepoint `Matrix.shilovBasepoint`,
  right-unitary transitivity `Matrix.exists_mul_unitary_eq_shilovBasepoint`, holomorphic extension of
  Potapov–Hua fractional-linear automorphisms `Matrix.typeIMobius`, and the vector-valued Shilov
  boundary maximum modulus principle `Matrix.norm_le_of_forall_mem_shilovBoundary_of_differentiableOn`.

### Paper Formalization (`Papers/arxiv-2609.06348`)

All paper-specific declarations live under `namespace Papers.arxiv_2609_06348` and are
re-exported by `Papers/arxiv_2609_06348.lean`.

| Paper section & labels | Module | Key declarations |
|:--- |:--- |:--- |
| Sec. 2 (Real IFT, Real-locus identity, Sec. 5 Hopf lemma) | `BoundaryCalculus.lean` | `exists_submersion_chart`, `eq_zero_on_ball_of_real_locus`, `eq_zero_or_tendsto_pos_div_one_sub_of_laplacian_nonpos`, `eq_on_closedBall_of_tendsto_norm_sq_deficit_zero` |
| Sec. 1–2 (`\label{def:orthogonal-points}`, $I_{r,s}$, $V_Z$) | `OrthogonalGrassmannian.lean` | `indefiniteSignature`, `indefinitePairing`, `rowGraphSubspace`, `IsGrassmannRep`, `IsRepOrthogonal`, `IsRepPositive`, `IsRepSemiPositive`, `IsRepNull`, `IsNullSubspace`, `IsPositiveSubspace`, `affineChartRep` |
| Sec. 2 ($\rho$, $T_{Z_0}^{1,0} S_{r,s}$, `\eqref{eq:source-Levi}`) | `ShilovLevi.lean` | `shilovDefiningFn`, `splitColsEquiv`, `sourceLeviForm`, `hermitianSubmodule`, `surjective_fderiv_shilovDefiningHermitian`, `exists_shilovBoundary_submanifold_chart` |
| Sec. 2 (`\label{prop:polarized-factorization}`, `\eqref{eq:polarized-factor}`) | `PolarizedFactorization.lean` | `exists_polarized_factorization` |
| Sec. 2 (`L_{Z_0}`, `\eqref{eq:Levi-natural}`) | `LeviIntertwining.lean` | `exists_complexTangentDiff`, `levi_intertwining` |
| Sec. 3, Sec. 5 (`\eqref{eq:disc-defect}`) | `PositiveImage.lean` | `mapsTo_closure_typeIDomain_of_mapsTo_shilovBoundary`, `mapsTo_typeIDomain_closure_of_mapsTo_shilovBoundary`, `shilovAnalyticDisc`, `shilovDiscDefect`, `tendsto_one_sub_shilovAnalyticDisc_div` |
| Sec. 4 (`\label{lem:capacity}`, `\eqref{eq:matrix-factorization}`, `\eqref{eq:capacity}`) | `DimensionEstimate.lean` | `colTangentMatrix`, `leviBlockGram`, `stackedColDiff`, `colImageSubspace`, `posSemidef_leviBlockGram`, `exists_levi_factorization_and_capacity` |
| Sec. 5 | `FixedSubspace.lean` | `leftKernel`, `fixedNullSubspace`, `annihilate_of_mem_leftKernel`, `null_kernel_subspace`, `tendsto_one_sub_image_shilovAnalyticDisc_div`, `fixedNullSubspace_le_rowGraphSubspace` |
| Sec. 1 & 6 (`\label{thm:main}`, Cor.) | `GapTheorem.lean` | `gap_block_decomposition`, `not_mapsTo_typeIDomain_of_gap`, `sharpnessMap`, `differentiable_sharpnessMap`, `mapsTo_shilovBoundary_sharpnessMap`, `mapsTo_closure_typeIDomain_sharpnessMap`, `iInf_rowGraphSubspace_sharpnessMap_eq`, `finrank_iInf_rowGraphSubspace_sharpnessMap`, `gap_block_decomposition_nonvacuous_witness` |

## Verification

Build, lint, module-system compliance, and axiom checks can be run via:

```bash
lake build
lake exe runLinter --no-build PaperLib.Geometry.BoundedSymmetricDomain.ShilovBoundary
lake exe module-system 'Papers.arxiv_2609_06348' PaperLib.Geometry.BoundedSymmetricDomain.ShilovBoundary
lake exe axioms --module 'Papers.arxiv_2609_06348'
```
