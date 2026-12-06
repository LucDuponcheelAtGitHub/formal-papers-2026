module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Levit, "No regular icosahedron has
   a rational point on every face: a proof checked in Lean", arXiv:2611.11577 (v1),
   https://arxiv.org/abs/2611.11577v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11577.Defs
public import Papers.arxiv_2611_11577.Reduction
public import Papers.arxiv_2611_11577.Separation

/-!
# Main Theorem: No Regular Icosahedron Has a Rational Point on Every Face

Combines the algebraic reduction (`orthogonal_reduction_nonseparating`) with the separation theorem
(`complex_orthogonal_separates`) to conclude Theorem `thm:main`: no image `t + s • (R *ᵥ I₀)`
of the canonical regular icosahedron under translation, positive scaling, and an orthogonal
transformation contains a rational point on each of its twenty closed triangular faces.

## Main declarations

- `Papers.arxiv_2611_11577.no_rational_point_on_every_face`: Theorem `thm:main`.

## Source correspondence

- `icosahedron-rational-faces-en.tex`, Theorem `thm:main`
  (`arXiv:2611.11577v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_11577

open Matrix

/-- Main theorem (`thm:main`): no regular icosahedron `t + s • (R *ᵥ I₀)` (with `s > 0` and
`R ∈ O(3, ℝ)`) has a rational point on every one of its twenty closed triangular faces. -/
theorem no_rational_point_on_every_face (t : Fin 3 → ℝ) (s : ℝ) (hs : 0 < s)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ¬ ∀ j : Fin 20, HasRatPoint t s R j := by
  intro hall
  obtain ⟨T, hT, hdet, hnonsep⟩ := orthogonal_reduction_nonseparating t s hs R hR hall
  obtain ⟨α, β, hsep⟩ := complex_orthogonal_separates hT hdet
  exact hnonsep α β hsep

end Papers.arxiv_2611_11577
