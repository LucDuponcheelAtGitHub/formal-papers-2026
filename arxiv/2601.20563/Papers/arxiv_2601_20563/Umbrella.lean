module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar, "Sustainable and Optimal
   Harvesting in a Seasonally Harvested Fishery with a Marine Protected Area: A Two-Patch Model
   with Bang-Bang and Singular Control", arXiv:2601.20563, https://arxiv.org/abs/2601.20563.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20563.Errata
public import Papers.arxiv_2601_20563.Model
public import Papers.arxiv_2601_20563.OptimalControl
public import Papers.arxiv_2601_20563.Persistence

/-!
# Two-Patch Fishery Model with Bang-Bang and Singular Control (`arXiv:2601.20563`)

Top-level export module for the Lean 4 formalization of Dinesh Kumar, *Sustainable and Optimal
Harvesting in a Seasonally Harvested Fishery with a Marine Protected Area: A Two-Patch Model with
Bang-Bang and Singular Control* (`arXiv:2601.20563`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_20563.Model`: two-patch within-season linear ODE system, matrix
  exponential diagonalization, closed-form survival factor `F(c, q, E, m, R, T)`, and
  non-harvested baseline (`E = 0`) comparison (`0 < F < exp(-c * T)`).
- `Papers.arxiv_2601_20563.Persistence`: discrete-time Beverton–Holt inter-seasonal
  recurrence, closed-form iterates, necessary and sufficient persistence criterion `F * r > 1`,
  and extreme-parameter limits (`R → 0⁺`, `R → 1⁻`, `E → 0⁺`, `E → +∞`).
- `Papers.arxiv_2601_20563.OptimalControl`: discounted infinite-horizon objective convergence,
  Pontryagin Hamiltonian, bang-bang maximization, Proposition 1 Lie-bracket time derivative,
  explicit nested Lie brackets, strict Generalized Legendre–Clebsch condition, exact
  state-feedback singular control, and composite bang–singular–bang control.
- `Papers.arxiv_2601_20563.Errata`: formal verification and counterexamples for the singular
  control algebraic simplification in Sections 4.2 and 6.
- `twoPatch_persistence_and_singular_optimality`: integrated summary theorem combining
  within-season survival comparison, asymptotic persistence `F * r > 1`, and strict GLC singular
  optimality.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2601_20563

/-- Integrated summary theorem combining Sections 2–4 of `arXiv:2601.20563`: for positive
parameters `q, E, m, r, β, C, T, x₀ > 0` with reserve fraction `0 < R < 1`,
(1) `0 < F < exp(-c * T)` and the seasonal Beverton–Holt trajectory converges to a strictly
positive equilibrium if and only if `F * r > 1`, and (2) along any singular arc (`Φ = Φ₁ = 0`)
in the positive orthant `x₁, x₂ > 0`, the strict Generalized Legendre–Clebsch condition holds and
`Φ'' = 0` uniquely determines `E = singularControl P C c m q R x₁ x₂`. -/
theorem twoPatch_persistence_and_singular_optimality
    {c q E m r β P C R T x₀ : ℝ}
    (hq : 0 < q) (hE : 0 < E) (hm : 0 < m) (hr : 0 < r) (hβ : 0 < β)
    (hC : 0 < C) (hR0 : 0 < R) (hR1 : R < 1) (hT : 0 < T) (hx₀ : 0 < x₀)
    {x p : EuclideanSpace ℝ (Fin 2)} (hx0_pos : 0 < x 0) (hx1_pos : 0 < x 1)
    (hPhi : switchingFunction P q C x p = 0)
    (hPhi1 : switchingFirstDeriv P q c m R x p = 0) :
    (0 < survivalFactor c q E m R T ∧
      survivalFactor c q E m R T < Real.exp (-c * T)) ∧
    ((∃ L > 0, Tendsto (seasonalPopulation (survivalFactor c q E m R T * r) β x₀)
        atTop (nhds L)) ↔ 1 < survivalFactor c q E m R T * r) ∧
      (-(singularControlCoeff P q c m R x p) < 0 ∧
        (switchingSecondDeriv P q c m R x p E = 0 ↔
          E = singularControl P C c m q R (x 0) (x 1))) := by
  have hδ : 0 < discriminant q E m R :=
    discriminant_pos hm hq.le hE.le hR0.le (Or.inl ⟨hR0, mul_pos hq hE⟩)
  have hF : 0 < survivalFactor c q E m R T :=
    survivalFactor_pos hq.le hE.le hm hR0.le hR1.le hδ
  have hF_lt : survivalFactor c q E m R T < Real.exp (-c * T) :=
    survivalFactor_lt_nonHarvested hq hE hm hR0.le hR1 hT hδ
  exact ⟨⟨hF, hF_lt⟩, persistence_iff_survivalFactor_mul_gt_one hF hr hβ hx₀,
    ⟨glc_condition_strict hC hq hm hR1 hx0_pos hx1_pos hPhi hPhi1,
      singularControl_iff_secondDeriv_zero hC.ne' hq.ne' hm.ne' hR0.ne'
        (sub_ne_zero.mpr hR1.ne') hx0_pos.ne' hx1_pos.ne' hPhi hPhi1 E⟩⟩

end Papers.arxiv_2601_20563
