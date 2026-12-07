# Extremal Problem of Area Approximation (`arXiv:2607.24828v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Extremal problem of area approximation* by O. O. Pokutnyi, R. R. Salimov,
and M. V. Stefanchuk (`arXiv:2607.24828v2`).

## Formalization Notes

All proposition, lemma, theorem, corollary, and remark **statements** in O. O. Pokutnyi,
R. R. Salimov, and M. V. Stefanchuk, *Extremal problem of area approximation* (`arXiv:2607.24828v2`,
compiled from `arxivPSS.tex`) hold mathematically as stated without modification. We record one
minor proof-step observation encountered when formalizing Section 4:

### 1. Proof of Theorem 4.1 (Section 4, `arxivPSS.tex`, line 647, `arXiv:2607.24828v2`)

- **Source passage**: After proving that `(x₁*, x₂*)` is the unique critical point of
  `S(x₁, x₂) = (1 / 2) (x₁³ x₂ - x₂³ x₁ + x₂³ b - b³ x₂) + (1 / 4) b⁴` on the open two-node
  partition domain `Ω = {(x₁, x₂) ∈ ℝ² : 0 < x₁ < x₂ < b}` (`b > 0`) and that its Hessian at
  `(x₁*, x₂*)` is positive definite, line 647 concludes global optimality by writing:
  *"The system (4.2) has the unique solution (4.3), and on the boundary `S → +∞`, therefore, it is
  a global minimum."*
- **Observation**: Because `b > 0` is fixed, the open partition simplex
  `Ω = {(x₁, x₂) ∈ ℝ² : 0 < x₁ < x₂ < b}` is bounded, and the cubic-parabola enclosed-area
  polynomial `S(x₁, x₂)` extends continuously to the compact triangle
  `Ω̄ = {(x₁, x₂) ∈ ℝ² : 0 ≤ x₁ ≤ x₂ ≤ b}` where it satisfies `0 < S(x₁, x₂) < b⁴ / 4` throughout
  `Ω` and `S(x₁, x₂) ≤ b⁴ / 4` throughout `Ω̄`. Consequently, `S(x₁, x₂)` remains bounded above as
  `(x₁, x₂)` approaches `∂Ω` rather than tending to `+∞` (on `∂Ω`, two-node partitions degenerate
  to at-most-one-node partitions on `[0, b]`, whose minimum area by Corollary 5.1 is
  `((9 - 4 √3) / 36) b⁴ > S(x₁*, x₂*)`).
- **Lean boundedness witness & global-optimality proof**
  (`Papers/arxiv_2607_24828/CubicTwoNodes.lean`):
  - `Papers.arxiv_2607_24828.PiecewiseLinear.interiorPolygonalArea_cubic_two_lt_quarter_pow_four`,
    `Papers.arxiv_2607_24828.PiecewiseLinear.powerAreaSum_three_zero_two_le_quarter_pow_four`, and
    `Papers.arxiv_2607_24828.PiecewiseLinear.bddAbove_image_interiorPolygonalArea_cubic_two` prove
    directly on the enclosed area functional for `f(x) = x³` (`b > 0`) that `S(x₁, x₂) < b⁴ / 4`
    on `openPartitionDomain 2 0 b` and `S(x₁, x₂) ≤ b⁴ / 4` on `{u | 0 ≤ u₀ ≤ u₁ ≤ b}`.
  - `Papers.arxiv_2607_24828.PiecewiseLinear.isUniqueGlobalMinOn_interiorPolygonalArea_cubic_two`
    and `Papers.arxiv_2607_24828.PiecewiseLinear.polygonalArea_cubic_eq_cubicTwoNodeMinArea_iff`
    establish the unmodified statement of Theorem 4.1 directly across `0 < x₁ < x₂ < b` via an
    exact positive sum-of-squares decomposition of `S(x₁, x₂) - S(x₁*, x₂*)`.

## Source & Attribution

- **Title**: *Extremal problem of area approximation*
- **Authors**: O. O. Pokutnyi, R. R. Salimov, M. V. Stefanchuk
- **Source**: https://arxiv.org/abs/2607.24828v2 (`arXiv:2607.24828v2`; submitted 2026-07-30, updated 2026-07-31)
- **Copyright**: Copyright © 2026 O. O. Pokutnyi, R. R. Salimov, M. V. Stefanchuk (retained under
  CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source preprint is licensed without warranties of any kind
  pursuant to Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2607_24828/` and
  `Papers/arxiv_2607_24828.lean`, together with `README.md`, constitute an
  AI-generated formalization adapted from the `arXiv:2607.24828v2` preprint.
- **Non-Endorsement**: Nothing in this formalization implies endorsement by the original authors or
  licensors.

## Mathematical Scope

Every proposition, lemma, theorem, corollary, and quantitative mathematical remark in
`arXiv:2607.24828v2` (Sections 1–5; Section 6 consists solely of concluding prose) is formalized
and proved using only **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no `sorry` and no custom axioms:

- **Planar enclosed area & inscribed polylines**: The deviation area between `f : ℝ → ℝ` and an
  interpolant `g : ℝ → ℝ` over `[p, q]` is formalized as the Lebesgue integral
  `Papers.arxiv_2607_24828.PiecewiseLinear.enclosedArea f g p q = ∫ x in Set.Icc p q, |f x - g x|`
  and bridged to the two-dimensional planar Lebesgue measure of `regionBetween`
  (`Papers.arxiv_2607_24828.PiecewiseLinear.volume_real_regionBetween_min_max_eq_enclosedArea`).
  Inscribed polygonal lines are formalized as
  `Papers.arxiv_2607_24828.PiecewiseLinear.polygonalInterpolant` and verified to satisfy
  `TauCeti.IsPolygonalOnInterval`.
- **Multivariable differential calculus**: Critical points and Hessian matrices on the `n`-node
  open partition simplex
  `Papers.arxiv_2607_24828.PiecewiseLinear.openPartitionDomain n a b ⊆ EuclideanSpace ℝ (Fin n)`
  are modeled via Mathlib's Riesz gradient `∇` and Fréchet derivatives `fderiv ℝ`, with matrix
  positive definiteness expressed via `Matrix.PosDef`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2607.24828v2`) | Source Items | Lean Module | Main Declarations |
|:--- |:--- |:--- |:--- |
| **§1 Introduction** (`arxivPSS.tex:96–120`) | Proposition 1.1, standing partition/secant/polyline/area definitions | `Papers/arxiv_2607_24828/Preliminaries.lean` | `Papers.arxiv_2607_24828.EuclideanSpace.partialDeriv`, `Papers.arxiv_2607_24828.EuclideanSpace.hessianMatrix`, `Papers.arxiv_2607_24828.EuclideanSpace.strictConvexOn_of_posDef_hessianMatrix`, `Papers.arxiv_2607_24828.EuclideanSpace.isUniqueGlobalMinOn_of_gradient_eq_zero_of_posDef_hessianMatrix`, `Papers.arxiv_2607_24828.PiecewiseLinear.secantLine`, `Papers.arxiv_2607_24828.PiecewiseLinear.polygonalInterpolant`, `Papers.arxiv_2607_24828.PiecewiseLinear.enclosedArea`, `Papers.arxiv_2607_24828.PiecewiseLinear.polygonalArea`, `Papers.arxiv_2607_24828.PiecewiseLinear.interiorPolygonalArea` |
| **§2 The case of a quadratic parabola** (`arxivPSS.tex:122–392`) | Lemmas 2.1–2.5, Theorem 2.1 | `Papers/arxiv_2607_24828/QuadraticParabola.lean` | `Papers.arxiv_2607_24828.PiecewiseLinear.secantLine_quadParabola`, `Papers.arxiv_2607_24828.PiecewiseLinear.secantArea_quadParabola`, `Papers.arxiv_2607_24828.PiecewiseLinear.polygonalArea_quadParabola`, `Papers.arxiv_2607_24828.PiecewiseLinear.hessianMatrix_quadCubicSum`, `Papers.arxiv_2607_24828.PiecewiseLinear.hessianMatrix_interiorPolygonalArea_quadParabola`, `Papers.arxiv_2607_24828.PiecewiseLinear.posDef_quadTridiagMatrix`, `Papers.arxiv_2607_24828.PiecewiseLinear.isUniqueGlobalMinOn_interiorPolygonalArea_quadParabola`, `Papers.arxiv_2607_24828.PiecewiseLinear.polygonalArea_quadParabola_eq_quadMinArea_iff` |
| **§3 The case $x^m$** (`arxivPSS.tex:393–576`) | Lemmas 3.1–3.3, Theorem 3.1 | `Papers/arxiv_2607_24828/PowerFunction.lean` | `Papers.arxiv_2607_24828.PiecewiseLinear.secantLine_pow`, `Papers.arxiv_2607_24828.PiecewiseLinear.secantArea_pow`, `Papers.arxiv_2607_24828.PiecewiseLinear.secantArea_pow_piecewise`, `Papers.arxiv_2607_24828.PiecewiseLinear.polygonalArea_pow`, `Papers.arxiv_2607_24828.PiecewiseLinear.interiorPolygonalArea_pow`, `Papers.arxiv_2607_24828.PiecewiseLinear.gradient_interiorPolygonalArea_pow_eq_zero_iff` |
| **§4 Optimal piecewise linear approximation of a cubic parabola** (`arxivPSS.tex:577–672`) | Theorem 4.1, Remark 4.1, §1 comparison of $x^2$ vs $x^3$ on $[0, 1]$ | `Papers/arxiv_2607_24828/CubicTwoNodes.lean` | `Papers.arxiv_2607_24828.PiecewiseLinear.cubicOptNode1`, `Papers.arxiv_2607_24828.PiecewiseLinear.cubicOptNode2`, `Papers.arxiv_2607_24828.PiecewiseLinear.cubicTwoNodeMinArea`, `Papers.arxiv_2607_24828.PiecewiseLinear.isUniqueGlobalMinOn_interiorPolygonalArea_cubic_two`, `Papers.arxiv_2607_24828.PiecewiseLinear.polygonalArea_cubic_eq_cubicTwoNodeMinArea_iff`, `Papers.arxiv_2607_24828.PiecewiseLinear.cubicTwoNode_relative_reduction_gt`, `Papers.arxiv_2607_24828.PiecewiseLinear.not_exists_common_minOn_sq_and_cube_unit` |
| **§5 Optimal approximation of a power function with one interior node** (`arxivPSS.tex:674–760`) | Theorem 5.1, Corollary 5.1, Remark 5.1 (inequality (5.3)) | `Papers/arxiv_2607_24828/SingleInteriorNode.lean` | `Papers.arxiv_2607_24828.PiecewiseLinear.powerOneNodeOpt`, `Papers.arxiv_2607_24828.PiecewiseLinear.powerOneNodeMinArea`, `Papers.arxiv_2607_24828.PiecewiseLinear.isUniqueGlobalMinOn_interiorPolygonalArea_pow_one`, `Papers.arxiv_2607_24828.PiecewiseLinear.polygonalArea_pow_eq_powerOneNodeMinArea_iff`, `Papers.arxiv_2607_24828.PiecewiseLinear.powerOneNodeOpt_three_zero`, `Papers.arxiv_2607_24828.PiecewiseLinear.powerOneNodeMinArea_three_zero`, `Papers.arxiv_2607_24828.PiecewiseLinear.midpoint_pow_lt_mean_pow`, `Papers.arxiv_2607_24828.PiecewiseLinear.midpoint_lt_powerOneNodeOpt` |
