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
public import Papers.arxiv_2611_11577.Frames
public import Papers.arxiv_2611_11577.KGeom

/-!
# Separation Theorem for Complex Orthogonal Matrices

Combines the real and non-real frame reductions (`real_case_decomposition`, `nonreal_case_span`)
with the kernel-verified certificate theorems (`certificates_R`, `certificates_C`) to prove
Theorem `thm:sep`: for every `T ∈ SO(3, ℂ)`, some real linear combination `α • re T + β • im T`
separates the ten face intervals.

## Main declarations

- `Papers.arxiv_2611_11577.complex_orthogonal_separates`: Theorem `thm:sep`.

## Source correspondence

- `icosahedron-rational-faces-en.tex`, Theorem `thm:sep`
  (`arXiv:2611.11577v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_11577

open Matrix

/-- Separation theorem (`thm:sep`): for every `T : Matrix (Fin 3) (Fin 3) ℂ` with `Tᵀ * T = 1`
and `T.det = 1`, there exist `α, β : ℝ` such that `α • re T + β • im T` separates the ten
face intervals. -/
theorem complex_orthogonal_separates {T : Matrix (Fin 3) (Fin 3) ℂ}
    (hT : Tᵀ * T = 1) (hdet : T.det = 1) :
    ∃ α β : ℝ, Separates (α • T.map Complex.re + β • T.map Complex.im) := by
  by_cases him : T.map Complex.im = 0
  · obtain ⟨γ, hγ, c, sig, u, v, t, hu, hv, ht, hre⟩ := real_case_decomposition hT hdet him
    refine ⟨1, 0, ?_⟩
    rw [one_smul, zero_smul, add_zero, hre]
    exact separates_smul hγ (certificates_R c sig u v t hu hv ht)
  · obtain ⟨c₁, c₂, u, v, u', v', hu, hv, hu', hv', hspan⟩ := nonreal_case_span hT hdet him
    obtain ⟨X₀, Y₀, D, hD, hXYD, hsep⟩ := certificates_C c₁ c₂ u v u' v' hu hv hu' hv'
    obtain ⟨α, β, γ, z, hγ, hz, hlin⟩ := hspan X₀ Y₀ D hD hXYD
    refine ⟨α, β, ?_⟩
    rw [hlin]
    exact separates_smul hγ (hsep z hz)

end Papers.arxiv_2611_11577
