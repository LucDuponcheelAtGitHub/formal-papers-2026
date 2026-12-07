module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motahareh Sohrabi, Jianxin You, Simon
   Lacoste-Julien, Eduard Gorbunov, Gauthier Gidel, "Accelerated and Stable Convergence with
   Anchored Generalized Optimistic Method", arXiv:2606.21528v2, https://arxiv.org/abs/2606.21528.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21528.Deterministic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Simplified Single-Query GOMA ($\gamma_k = 0$) and Deterministic Reference Analysis

Formalization of the simplified single-query GOMA variant (`\gamma_k = 0`) from Section 5.2, its
deterministic $\mathcal{O}(1/(k+1))$ last-iterate convergence rate (Appendix B.5,
`thm:goma_gamma0_det`), and the deterministic reference trajectory bounds under $\kappa$-scaled
stochastic step sizes (Lemma 3 / Appendix B.2) from Sohrabi, You, Lacoste-Julien, Gorbunov, and
Gidel (`arXiv:2606.21528v2`).

## Main declarations

- `Papers.arxiv_2606_21528.simplifiedGomaX`, `Papers.arxiv_2606_21528.simplifiedGomaY`,
  `Papers.arxiv_2606_21528.simplifiedGomaYPrev`: simplified GOMA (`\gamma_k = 0`) iterates,
  momentum equivalence (`eq:goma_momentum`), and reduction from general `goma` (`eq:goma_gamma0`).
- `Papers.arxiv_2606_21528.simplifiedGomaPotential`,
  `Papers.arxiv_2606_21528.simplifiedGoma_potential_decrease`,
  `Papers.arxiv_2606_21528.simplifiedGoma_twoTermPotential_decrease`: two-term and three-term
  anchored potential functions and one-step decrease inequalities.
- `Papers.arxiv_2606_21528.simplifiedGoma_det_potential_decrease`,
  `Papers.arxiv_2606_21528.simplifiedGoma_det_last_iterate_bound`,
  `Papers.arxiv_2606_21528.simplifiedGoma_det_edge_bound`: deterministic $\mathcal{O}(1/(k+1))$
  last-iterate convergence rate for simplified GOMA (`thm:goma_gamma0_det`).
- `Papers.arxiv_2606_21528.simplifiedGoma_ref_x_bound`,
  `Papers.arxiv_2606_21528.simplifiedGoma_ref_iterates_bounded`,
  `Papers.arxiv_2606_21528.simplifiedGoma_ref_y_bound`,
  `Papers.arxiv_2606_21528.simplifiedGoma_det_reference_bounds`: deterministic reference
  trajectory bounds along both `xBar_N` and `yBar_k` (`lem:det-reference`, `eq:lemA_xbound`,
  `eq:lemA_ybound`).

## Source correspondence

Anchored to the compiled LaTeX source of `arXiv:2606.21528v2`:

- Section 5.2.
- Lemma 3 (`\label{lem:det-reference}`,
  Appendix B.2 `\label{appx:lem_det_reference}`).
- Appendix B.5.

## Formalization Notes

None in Section 5.2 or Appendix B.2/B.5.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2606_21528

/-! ### Simplified GOMA ($\gamma_k = 0$) Iterates and Two-Term Potential -/

section SimplifiedGOMA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Primary iterate `x_k` of the simplified GOMA (`\gamma_k = 0`) scheme. -/
noncomputable def simplifiedGomaX (G : E → E) (x₀ : E) (β η : ℕ → ℝ) : ℕ → E
  | 0 => x₀
  | k + 1 =>
    let yk := β k • x₀ + (1 - β k) • simplifiedGomaX G x₀ β η k
    yk - η k • G yk

/-- Anchored interpolation iterate `y_k = \beta_k x_0 + (1 - \beta_k) x_k` of simplified GOMA. -/
noncomputable def simplifiedGomaY (G : E → E) (x₀ : E) (β η : ℕ → ℝ) (k : ℕ) : E :=
  β k • x₀ + (1 - β k) • simplifiedGomaX G x₀ β η k

/-- Lagged query iterate `y_{k-1}` for simplified GOMA, with `y_{-1} = x_0`. -/
noncomputable def simplifiedGomaYPrev (G : E → E) (x₀ : E) (β η : ℕ → ℝ) : ℕ → E
  | 0 => x₀
  | k + 1 => simplifiedGomaY G x₀ β η k

/-- Definitional unfolding of `simplifiedGomaX`. -/
theorem simplifiedGomaX_def (G : E → E) (x₀ : E) (β η : ℕ → ℝ) (k : ℕ) :
    simplifiedGomaX G x₀ β η k = (gomaPair G x₀ β (fun _ ↦ 0) η k).1 := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [simplifiedGomaX, gomaPair_succ, zero_smul, sub_zero, ih]

/-- Definitional unfolding of `simplifiedGomaY`. -/
theorem simplifiedGomaY_def (G : E → E) (x₀ : E) (β η : ℕ → ℝ) (k : ℕ) :
    simplifiedGomaY G x₀ β η k = β k • x₀ + (1 - β k) • simplifiedGomaX G x₀ β η k :=
  rfl

/-- Definitional unfolding of `simplifiedGomaYPrev`. -/
theorem simplifiedGomaYPrev_def (G : E → E) (x₀ : E) (β η : ℕ → ℝ) (k : ℕ) :
    simplifiedGomaYPrev G x₀ β η k = (gomaPair G x₀ β (fun _ ↦ 0) η k).2 := by
  cases k with
  | zero => rfl
  | succ j =>
    simp only [simplifiedGomaYPrev, gomaPair_succ, zero_smul, sub_zero, simplifiedGomaY_def,
      simplifiedGomaX_def]

@[simp]
theorem simplifiedGomaX_zero (G : E → E) (x₀ : E) (β η : ℕ → ℝ) :
    simplifiedGomaX G x₀ β η 0 = x₀ :=
  rfl

@[simp]
theorem simplifiedGomaX_succ (G : E → E) (x₀ : E) (β η : ℕ → ℝ) (k : ℕ) :
    simplifiedGomaX G x₀ β η (k + 1) =
      simplifiedGomaY G x₀ β η k - η k • G (simplifiedGomaY G x₀ β η k) :=
  rfl

@[simp]
theorem simplifiedGomaYPrev_zero (G : E → E) (x₀ : E) (β η : ℕ → ℝ) :
    simplifiedGomaYPrev G x₀ β η 0 = x₀ :=
  rfl

@[simp]
theorem simplifiedGomaYPrev_succ (G : E → E) (x₀ : E) (β η : ℕ → ℝ) (k : ℕ) :
    simplifiedGomaYPrev G x₀ β η (k + 1) = simplifiedGomaY G x₀ β η k :=
  rfl

/-- Momentum-like equivalent form of simplified GOMA:
`x_{k+1} = x_k + \beta_k (x_0 - x_k) - \eta_k G(x_k + \beta_k (x_0 - x_k))`. -/
theorem simplifiedGoma_momentum_eq (G : E → E) (x₀ : E) (β η : ℕ → ℝ) (k : ℕ) :
    simplifiedGomaY G x₀ β η k =
        simplifiedGomaX G x₀ β η k + β k • (x₀ - simplifiedGomaX G x₀ β η k) ∧
      simplifiedGomaX G x₀ β η (k + 1) =
        simplifiedGomaX G x₀ β η k + β k • (x₀ - simplifiedGomaX G x₀ β η k) -
          η k • G (simplifiedGomaX G x₀ β η k + β k • (x₀ - simplifiedGomaX G x₀ β η k)) := by
  have hy : simplifiedGomaY G x₀ β η k =
      simplifiedGomaX G x₀ β η k + β k • (x₀ - simplifiedGomaX G x₀ β η k) := by
    rw [simplifiedGomaY_def]
    module
  refine ⟨hy, ?_⟩
  rw [simplifiedGomaX_succ, hy]

/-- Simplified GOMA coincides with general GOMA when `\gamma_k = 0`. -/
theorem simplifiedGoma_eq_goma_gamma_zero (G : E → E) (x₀ : E) (β η : ℕ → ℝ) (k : ℕ) :
    simplifiedGomaX G x₀ β η k = gomaX G x₀ β (fun _ ↦ 0) η k ∧
      simplifiedGomaY G x₀ β η k = gomaY G x₀ β (fun _ ↦ 0) η k ∧
      simplifiedGomaYPrev G x₀ β η k = gomaYPrev G x₀ β (fun _ ↦ 0) η k := by
  refine ⟨simplifiedGomaX_def G x₀ β η k, ?_, simplifiedGomaYPrev_def G x₀ β η k⟩
  simp [simplifiedGomaY_def, gomaY_def, gomaX_def, simplifiedGomaX_def]

/-- Two-term anchored Lyapunov potential for simplified GOMA:
`H_k = a_k ‖G(x_k)‖^2 + b_k ⟪G(x_k), x_k - x_0⟫`. -/
noncomputable def simplifiedGomaPotential (G : E → E) (x₀ : E) (a b : ℕ → ℝ)
    (x : ℕ → E) (k : ℕ) : ℝ :=
  a k * ‖G (x k)‖ ^ 2 + b k * ⟪G (x k), x k - x₀⟫_ℝ

/-- Definitional unfolding of `simplifiedGomaPotential`. -/
theorem simplifiedGomaPotential_def (G : E → E) (x₀ : E) (a b : ℕ → ℝ)
    (x : ℕ → E) (k : ℕ) :
    simplifiedGomaPotential G x₀ a b x k =
      a k * ‖G (x k)‖ ^ 2 + b k * ⟪G (x k), x k - x₀⟫_ℝ :=
  rfl

end SimplifiedGOMA

/-! ### Unified One-Step Potential Decrease for Simplified GOMA -/

section SimplifiedPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unified one-step potential decrease for simplified GOMA (`\gamma_k = 0`), covering both the
three-term potential `V_k` (`M = 2 L^2`) and the two-term potential `H_k` (`c = 0`, `M = L^2`). -/
theorem simplifiedGoma_potential_decrease {G : E → E} {L θ M : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (_hL : 0 < L) (_hθ : 0 ≤ θ) (hM : M = L ^ 2 * (1 + θ))
    {x₀ : E} {β η a b c : ℕ → ℝ} (k : ℕ)
    (hβ_pos : 0 < β k) (hβ_lt : β k < 1) (hη_pos : 0 < η k)
    (hbk : 0 ≤ b k) (hak : 0 ≤ a k)
    (hb_succ : b (k + 1) = b k / (1 - β k))
    (ha_succ : a (k + 1) = b k * η k / (2 * β k * (1 - β k)))
    (h1mM : 0 ≤ 1 - M * η k ^ 2)
    (hquad : a (k + 1) ^ 2 * (1 - β k) ^ 2 ≤ a k * a (k + 1) * (1 - M * η k ^ 2)) :
    let x := simplifiedGomaX G x₀ β η
    let y := simplifiedGomaY G x₀ β η
    let yPrev := simplifiedGomaYPrev G x₀ β η
    gomaPotential G L x₀ a b c x yPrev k - gomaPotential G L x₀ a b c x yPrev (k + 1) ≥
      L ^ 2 * (c k * ‖x k - yPrev k‖ ^ 2 +
        (θ * a (k + 1) - c (k + 1)) * ‖x (k + 1) - y k‖ ^ 2) := by
  intro x y yPrev
  have h1mβ : 0 < 1 - β k := sub_pos.mpr hβ_lt
  have hak1_nonneg : 0 ≤ a (k + 1) := by rw [ha_succ]; positivity
  have hx_succ : x (k + 1) = β k • x₀ + (1 - β k) • x k - η k • G (y k) := by
    dsimp only [x, y]
    rw [simplifiedGomaX_succ, simplifiedGomaY_def]
  have hmono_cross := goma_monotone_cross_bound hmono hβ_pos hβ_lt hbk hx_succ hb_succ
  have hxy_diff : x (k + 1) - y k = -η k • G (y k) := by
    dsimp only [x, y]
    rw [simplifiedGomaX_succ, neg_smul]
    abel
  have hLip_step : ‖G (x (k + 1)) - G (y k)‖ ^ 2 + θ * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 ≤
      M * η k ^ 2 * ‖G (y k)‖ ^ 2 := by
    have hsq : ‖G (x (k + 1)) - G (y k)‖ ^ 2 ≤ L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by
      calc ‖G (x (k + 1)) - G (y k)‖ ^ 2
          ≤ (L * ‖x (k + 1) - y k‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hLip (x (k + 1)) (y k)) 2
        _ = L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by ring
    have hnorm_xy : ‖x (k + 1) - y k‖ ^ 2 = η k ^ 2 * ‖G (y k)‖ ^ 2 := by
      rw [hxy_diff, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    calc ‖G (x (k + 1)) - G (y k)‖ ^ 2 + θ * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2
        ≤ (1 + θ) * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by linarith
      _ = M * η k ^ 2 * ‖G (y k)‖ ^ 2 := by rw [hnorm_xy, hM]; ring
  rw [norm_sub_sq_real] at hLip_step
  have hLip_scaled : 0 ≤ a (k + 1) * (-‖G (x (k + 1))‖ ^ 2 +
      2 * ⟪G (x (k + 1)), G (y k)⟫_ℝ - (1 - M * η k ^ 2) * ‖G (y k)‖ ^ 2 -
      θ * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2) := by
    refine mul_nonneg hak1_nonneg ?_
    linarith
  set s11 := a k
  set s12 := -(a (k + 1) * (1 - β k))
  set s22 := a (k + 1) * (1 - M * η k ^ 2)
  have hs22 : 0 ≤ s22 := mul_nonneg hak1_nonneg h1mM
  have hsdet : s12 ^ 2 ≤ s11 * s22 := by
    dsimp only [s11, s12, s22]
    nlinarith
  have hquad_form := inner_quadratic_nonneg hak hs22 hsdet (G (x k)) (G (y k))
  have hcross_id : b (k + 1) * η k * ⟪G (x (k + 1)), G (y k)⟫_ℝ +
      (b k * η k / β k) * ⟪G (x (k + 1)) - G (x k), G (y k)⟫_ℝ =
      2 * a (k + 1) * ⟪G (x (k + 1)), G (y k)⟫_ℝ +
        2 * s12 * ⟪G (x k), G (y k)⟫_ℝ := by
    dsimp only [s12]
    rw [inner_sub_left, hb_succ, ha_succ]
    field_simp
    ring
  have hmul_id : a (k + 1) * (-‖G (x (k + 1))‖ ^ 2 +
        2 * ⟪G (x (k + 1)), G (y k)⟫_ℝ - (1 - M * η k ^ 2) * ‖G (y k)‖ ^ 2 -
        θ * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2) =
      -a (k + 1) * ‖G (x (k + 1))‖ ^ 2 + 2 * a (k + 1) * ⟪G (x (k + 1)), G (y k)⟫_ℝ -
        s22 * ‖G (y k)‖ ^ 2 - θ * a (k + 1) * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by
    dsimp only [s22]
    ring
  have hyPrev_succ : yPrev (k + 1) = y k := simplifiedGomaYPrev_succ G x₀ β η k
  simp only [gomaPotential_def, hyPrev_succ]
  linarith

/-- One-step decrease of the two-term potential `H_k` for simplified GOMA. -/
theorem simplifiedGoma_twoTermPotential_decrease {G : E → E} {L : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G) (hL : 0 < L)
    {x₀ : E} {β η a b : ℕ → ℝ} (k : ℕ)
    (hβ_pos : 0 < β k) (hβ_lt : β k < 1) (hη_pos : 0 < η k)
    (hbk : 0 ≤ b k) (hak : 0 ≤ a k)
    (hb_succ : b (k + 1) = b k / (1 - β k))
    (ha_succ : a (k + 1) = b k * η k / (2 * β k * (1 - β k)))
    (h1mL : 0 ≤ 1 - L ^ 2 * η k ^ 2)
    (hquad : a (k + 1) ^ 2 * (1 - β k) ^ 2 ≤ a k * a (k + 1) * (1 - L ^ 2 * η k ^ 2)) :
    let x := simplifiedGomaX G x₀ β η
    simplifiedGomaPotential G x₀ a b x (k + 1) ≤
      simplifiedGomaPotential G x₀ a b x k := by
  intro x
  have h := simplifiedGoma_potential_decrease (x₀ := x₀) (c := fun _ ↦ 0)
    hmono hLip hL le_rfl (by ring) k hβ_pos hβ_lt hη_pos hbk hak hb_succ ha_succ h1mL hquad
  simp only [gomaPotential_def, simplifiedGomaPotential_def, zero_mul, add_zero] at h ⊢
  linarith

end SimplifiedPotential

/-! ### Deterministic Rate of Simplified GOMA (Appendix B.5) -/

section DeterministicSimplifiedRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sequence `b_k = b_0 (k + 1)` for simplified GOMA with `\beta_k = 1 / (k + 2)`. -/
def simplifiedGomaDetB (b₀ : ℝ) (k : ℕ) : ℝ :=
  b₀ * ((k : ℝ) + 1)

/-- Sequence `a_k` for deterministic simplified GOMA, with `a_0 = 0` and
`a_{k+1} = b_k \eta_k / (2 \beta_k (1 - \beta_k))`. -/
noncomputable def simplifiedGomaDetA (b₀ c L : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    b₀ * ((k : ℝ) + 1) * ((c / L) * Real.sqrt ((1 / ((k : ℝ) + 2)) / 2)) /
      (2 * (1 / ((k : ℝ) + 2)) * (1 - 1 / ((k : ℝ) + 2)))

private lemma simplifiedGomaDetB_succ (b₀ : ℝ) (k : ℕ) :
    simplifiedGomaDetB b₀ (k + 1) =
      simplifiedGomaDetB b₀ k / (1 - 1 / ((k : ℝ) + 2)) := by
  dsimp only [simplifiedGomaDetB]
  push_cast
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hden : 1 - 1 / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    field_simp
    ring
  rw [hden]
  field_simp
  ring

private lemma simplifiedGomaDetA_succ {b₀ c L : ℝ} (_hb₀ : 0 ≤ b₀) (_hc : 0 ≤ c) (_hL : 0 < L)
    (k : ℕ) :
    simplifiedGomaDetA b₀ c L (k + 1) =
      (b₀ * c / (2 * Real.sqrt 2 * L)) * (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2)) := by
  dsimp only [simplifiedGomaDetA]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : 0 < (k : ℝ) + 2 := by positivity
  have hsqrt_eq : Real.sqrt ((1 / ((k : ℝ) + 2)) / 2) =
      1 / (Real.sqrt 2 * Real.sqrt ((k : ℝ) + 2)) := by
    rw [div_div, mul_comm ((k : ℝ) + 2) 2, Real.sqrt_div (by positivity), Real.sqrt_one,
      Real.sqrt_mul (by norm_num)]
  have h1m : 1 - 1 / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    have hne : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  have hsq : Real.sqrt ((k : ℝ) + 2) ^ 2 = (k : ℝ) + 2 :=
    Real.sq_sqrt hk2.le
  rw [hsqrt_eq, h1m]
  have hne2 : Real.sqrt ((k : ℝ) + 2) ≠ 0 := by positivity
  have hne3 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [hsq]

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  have h32 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
  rw [h32, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

/-- **One-step potential decrease for deterministic simplified GOMA**:
With `\beta_k = 1/(k+2)`, `\eta_k = (c/L)\sqrt{\beta_k/2}`, `c \in (0, 1/\sqrt{2}]`,
`b_k = b_0 (k + 1)`, `a_0 = 0`, `a_{k+1} = b_k \eta_k / (2 \beta_k (1 - \beta_k))`, and
`c_k = a_k`, for every `k \ge 1` the residual coefficient vanishes
(`1 * b_k \eta_k / (2 \beta_k (1 - \beta_k)) - a_{k+1} = 0`) and `V_{k+1} \le V_k`. -/
theorem simplifiedGoma_det_potential_decrease {G : E → E} {L c b₀ : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hc_pos : 0 < c) (hc_le : c ≤ 1 / Real.sqrt 2) (hb₀ : 0 < b₀)
    (x₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℕ → ℝ := fun j ↦ (c / L) * Real.sqrt (β j / 2)
    let b := simplifiedGomaDetB b₀
    let a := simplifiedGomaDetA b₀ c L
    let x := simplifiedGomaX G x₀ β η
    let yPrev := simplifiedGomaYPrev G x₀ β η
    1 * b k * η k / (2 * β k * (1 - β k)) - a (k + 1) = 0 ∧
      gomaPotential G L x₀ a b a x yPrev (k + 1) ≤
        gomaPotential G L x₀ a b a x yPrev k := by
  intro β η b a x yPrev
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc_sq : c ^ 2 ≤ 1 / 2 := by
    have hsq := pow_le_pow_left₀ hc_pos.le hc_le 2
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hid : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [one_div, inv_pow, hs2, one_div]
    linarith
  have hβ_pos : 0 < β (m + 1) := by dsimp only [β]; positivity
  have hβ_lt : β (m + 1) < 1 := by
    dsimp only [β]
    rw [div_lt_one (by positivity)]
    push_cast
    linarith
  have hη_pos : 0 < η (m + 1) := by dsimp only [η, β]; positivity
  have hbk : 0 ≤ b (m + 1) := by dsimp only [b, simplifiedGomaDetB]; positivity
  have ha_k : a (m + 1) =
      (b₀ * c / (2 * Real.sqrt 2 * L)) * (((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2)) := by
    simpa [a] using simplifiedGomaDetA_succ hb₀.le hc_pos.le hL m
  have hak : 0 ≤ a (m + 1) := by rw [ha_k]; positivity
  have hb_succ : b (m + 1 + 1) = b (m + 1) / (1 - β (m + 1)) := by
    simpa [b, β] using simplifiedGomaDetB_succ b₀ (m + 1)
  have ha_succ : a (m + 1 + 1) = b (m + 1) * η (m + 1) / (2 * β (m + 1) * (1 - β (m + 1))) :=
    rfl
  set M : ℝ := 2 * L ^ 2
  have hM : M = L ^ 2 * (1 + 1) := by ring
  have hMη_eq : M * η (m + 1) ^ 2 = c ^ 2 * β (m + 1) := by
    dsimp only [M, η, β]
    have hpos : 0 ≤ (1 / (((m + 1 : ℕ) : ℝ) + 2)) / 2 := by positivity
    rw [mul_pow, div_pow, Real.sq_sqrt hpos]
    field_simp
  have h1mM : 0 ≤ 1 - M * η (m + 1) ^ 2 := by
    rw [hMη_eq]
    have hle : c ^ 2 * β (m + 1) ≤ (1 / 2) * 1 :=
      mul_le_mul hc_sq hβ_lt.le hβ_pos.le (by norm_num)
    linarith
  have hquad : a (m + 1 + 1) ^ 2 * (1 - β (m + 1)) ^ 2 ≤
      a (m + 1) * a (m + 1 + 1) * (1 - M * η (m + 1) ^ 2) := by
    have ha_k1 : a (m + 1 + 1) =
        (b₀ * c / (2 * Real.sqrt 2 * L)) * (((m : ℝ) + 3) * Real.sqrt ((m : ℝ) + 3)) := by
      have h := simplifiedGomaDetA_succ hb₀.le hc_pos.le hL (m + 1)
      have hm23 : (((m + 1 : ℕ) : ℝ) + 2) = (m : ℝ) + 3 := by push_cast; ring
      rw [hm23] at h
      exact h
    have h1mβ : 1 - β (m + 1) = ((m : ℝ) + 2) / ((m : ℝ) + 3) := by
      dsimp only [β]
      push_cast
      field_simp
      ring
    have h1mM_ge : 1 - M * η (m + 1) ^ 2 ≥ ((m : ℝ) + 5 / 2) / ((m : ℝ) + 3) := by
      rw [hMη_eq]
      have hβ_eq : β (m + 1) = 1 / ((m : ℝ) + 3) := by
        dsimp only [β]; push_cast; ring
      rw [hβ_eq]
      have h1 : c ^ 2 * (1 / ((m : ℝ) + 3)) ≤ (1 / 2) * (1 / ((m : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_right hc_sq (by positivity)
      have h2 : 1 - (1 / 2) * (1 / ((m : ℝ) + 3)) = ((m : ℝ) + 5 / 2) / ((m : ℝ) + 3) := by
        field_simp; ring
      linarith
    have hsqrt_ineq : ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3) ≤
        ((m : ℝ) + 5 / 2) * Real.sqrt ((m : ℝ) + 2) := by
      have hsq_le : (((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3)) ^ 2 ≤
          (((m : ℝ) + 5 / 2) * Real.sqrt ((m : ℝ) + 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith
      exact le_of_pow_le_pow_left₀ (by positivity) (by positivity) hsq_le
    have ha_k1_pos : 0 < a (m + 1 + 1) := by rw [ha_k1]; positivity
    have hsub : a (m + 1) * (1 - M * η (m + 1) ^ 2) - a (m + 1 + 1) * (1 - β (m + 1)) ^ 2 ≥
        (b₀ * c / (2 * Real.sqrt 2 * L)) * (((m : ℝ) + 2) / ((m : ℝ) + 3)) *
          (((m : ℝ) + 5 / 2) * Real.sqrt ((m : ℝ) + 2) -
            ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3)) := by
      have h1 : a (m + 1) * (1 - M * η (m + 1) ^ 2) ≥
          a (m + 1) * (((m : ℝ) + 5 / 2) / ((m : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_left h1mM_ge hak
      rw [ha_k] at h1 ⊢
      rw [ha_k1, h1mβ]
      have hid : (b₀ * c / (2 * Real.sqrt 2 * L)) * (((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2)) *
            (((m : ℝ) + 5 / 2) / ((m : ℝ) + 3)) -
          (b₀ * c / (2 * Real.sqrt 2 * L)) * (((m : ℝ) + 3) * Real.sqrt ((m : ℝ) + 3)) *
            (((m : ℝ) + 2) / ((m : ℝ) + 3)) ^ 2 =
          (b₀ * c / (2 * Real.sqrt 2 * L)) * (((m : ℝ) + 2) / ((m : ℝ) + 3)) *
            (((m : ℝ) + 5 / 2) * Real.sqrt ((m : ℝ) + 2) -
              ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3)) := by
        field_simp
      linarith
    have hdiff_nonneg : 0 ≤ a (m + 1) * (1 - M * η (m + 1) ^ 2) -
        a (m + 1 + 1) * (1 - β (m + 1)) ^ 2 := by
      have hpos : 0 ≤ (b₀ * c / (2 * Real.sqrt 2 * L)) * (((m : ℝ) + 2) / ((m : ℝ) + 3)) *
          (((m : ℝ) + 5 / 2) * Real.sqrt ((m : ℝ) + 2) -
            ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3)) := by
        refine mul_nonneg (by positivity) (sub_nonneg.mpr hsqrt_ineq)
      linarith
    nlinarith
  have hpot := simplifiedGoma_potential_decrease (x₀ := x₀) (c := a) hmono hLip hL zero_le_one hM
    (m + 1) hβ_pos hβ_lt hη_pos hbk hak hb_succ ha_succ h1mM hquad
  have hck : 0 ≤ L ^ 2 * (a (m + 1) * ‖x (m + 1) - yPrev (m + 1)‖ ^ 2) := by positivity
  refine ⟨by rw [one_mul, ← ha_succ, sub_self], ?_⟩
  simp only [one_mul, sub_self, zero_mul, add_zero] at hpot
  linarith

private lemma simplifiedGoma_det_potential_le_one {G : E → E} {L c b₀ : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hc_pos : 0 < c) (hc_le : c ≤ 1 / Real.sqrt 2) (hb₀ : 0 < b₀)
    (x₀ : E) (m : ℕ) :
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℕ → ℝ := fun j ↦ (c / L) * Real.sqrt (β j / 2)
    let b := simplifiedGomaDetB b₀
    let a := simplifiedGomaDetA b₀ c L
    let x := simplifiedGomaX G x₀ β η
    let yPrev := simplifiedGomaYPrev G x₀ β η
    gomaPotential G L x₀ a b a x yPrev (m + 1) ≤
      gomaPotential G L x₀ a b a x yPrev 1 := by
  intro β η b a x yPrev
  induction m with
  | zero => exact le_rfl
  | succ j ih =>
    exact (simplifiedGoma_det_potential_decrease hmono hLip hL hc_pos hc_le
      hb₀ x₀ (by omega : 1 ≤ j + 1)).2.trans ih

/-- **Deterministic last-iterate bound for simplified GOMA**:
For monotone $L$-Lipschitz $G$ with $G(x^\star) = 0$ and simplified GOMA (`\gamma_k = 0`) with
$\beta_k = \frac{1}{k+2}$ and $\eta_k = \frac{c}{L}\sqrt{\frac{\beta_k}{2}}$ for
$c \in (0, \frac{1}{\sqrt{2}}]$, for every $k \ge 1$,
$$\|G(x_k)\|^2 \le \frac{16\sqrt{2}\,L^2}{(k+1)^{3/2}}\|x_0 - x^\star\|^2
  + \frac{16\,L^2}{c^2(k+1)}\|x_0 - x^\star\|^2.$$ -/
theorem simplifiedGoma_det_last_iterate_bound {G : E → E} {L c : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hc_pos : 0 < c) (hc_le : c ≤ 1 / Real.sqrt 2)
    (x₀ xStar : E) (hxStar : G xStar = 0) {k : ℕ} (hk : 1 ≤ k) :
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℕ → ℝ := fun j ↦ (c / L) * Real.sqrt (β j / 2)
    let x := simplifiedGomaX G x₀ β η
    ‖G (x k)‖ ^ 2 ≤
      (16 * Real.sqrt 2 * L ^ 2 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) +
        16 * L ^ 2 / (c ^ 2 * ((k : ℝ) + 1))) * ‖x₀ - xStar‖ ^ 2 := by
  intro β η x
  let b := simplifiedGomaDetB 1
  let a := simplifiedGomaDetA 1 c L
  let yPrev := simplifiedGomaYPrev G x₀ β η
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hV_le : gomaPotential G L x₀ a b a x yPrev (m + 1) ≤
      gomaPotential G L x₀ a b a x yPrev 1 :=
    simplifiedGoma_det_potential_le_one hmono hLip hL hc_pos hc_le zero_lt_one x₀ m
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hak_eq : a (m + 1) =
      (c / (2 * Real.sqrt 2 * L)) * (((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2)) := by
    simpa [a] using simplifiedGomaDetA_succ zero_le_one hc_pos.le hL m
  have ha1_eq : a 1 = c / L := by
    have h := simplifiedGomaDetA_succ zero_le_one hc_pos.le hL 0
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp only [a, Nat.cast_zero, zero_add, one_mul] at h ⊢
    rw [h]
    field_simp
  have hak_pos : 0 < a (m + 1) := by rw [hak_eq]; positivity
  have hbk_nonneg : 0 ≤ b (m + 1) := by dsimp only [b, simplifiedGomaDetB]; positivity
  have hlower := potential_anchor_lower_bound hmono hxStar hak_pos hbk_nonneg (x (m + 1)) x₀
  have hpot_k : a (m + 1) * ‖G (x (m + 1))‖ ^ 2 + b (m + 1) * ⟪G (x (m + 1)), x (m + 1) - x₀⟫_ℝ ≤
      gomaPotential G L x₀ a b a x yPrev (m + 1) := by
    rw [gomaPotential_def]
    have hc_nonneg : 0 ≤ a (m + 1) * L ^ 2 * ‖x (m + 1) - yPrev (m + 1)‖ ^ 2 := by positivity
    linarith
  have hc_le1 : c ≤ 1 := by
    have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hinv : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ hs2 (by positivity)
    linarith
  have hGx0 : ‖G x₀‖ ≤ L * ‖x₀ - xStar‖ := by
    simpa [hxStar, sub_zero] using hLip x₀ xStar
  have hV1_le : gomaPotential G L x₀ a b a x yPrev 1 ≤
      4 * a 1 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
    have hy0 : simplifiedGomaY G x₀ β η 0 = x₀ := by
      rw [simplifiedGomaY_def, simplifiedGomaX_zero]
      have hβ0 : β 0 = 1 / 2 := by dsimp only [β]; norm_num
      rw [hβ0]
      module
    have hx1 : x 1 = x₀ - η 0 • G x₀ := by
      dsimp only [x]
      rw [simplifiedGomaX_succ, hy0]
    have hyPrev1 : yPrev 1 = x₀ := by
      dsimp only [yPrev]
      rw [simplifiedGomaYPrev_succ, hy0]
    have hη0_eq : η 0 = c / (2 * L) := by
      dsimp only [η, β]
      have h02 : ((0 : ℕ) : ℝ) + 2 = 2 := by norm_num
      rw [h02]
      have h14 : (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 := by norm_num
      rw [h14, Real.sqrt_sq (by norm_num)]
      ring
    have hLη0_le : L * η 0 ≤ 1 := by
      rw [hη0_eq]
      have h1 : L * (c / (2 * L)) = c / 2 := by field_simp
      linarith
    have hGx1 : ‖G (x 1)‖ ≤ (1 + c / 2) * L * ‖x₀ - xStar‖ := by
      have htri : ‖G (x 1)‖ ≤ ‖G (x 1) - G x₀‖ + ‖G x₀‖ := by
        have h := norm_add_le (G (x 1) - G x₀) (G x₀)
        simpa [sub_add_cancel] using h
      have hdiff : ‖G (x 1) - G x₀‖ ≤ (c / 2) * L * ‖x₀ - xStar‖ := by
        have h1 := hLip (x 1) x₀
        have hx1_sub : x 1 - x₀ = -(c / (2 * L)) • G x₀ := by
          rw [hx1, hη0_eq, neg_smul]
          abel
        rw [hx1_sub, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity)] at h1
        have h2 : L * ((c / (2 * L)) * ‖G x₀‖) = (c / 2) * ‖G x₀‖ := by field_simp
        rw [h2] at h1
        nlinarith
      linarith
    have hinner1 : ⟪G (x 1), x 1 - x₀⟫_ℝ ≤ (1 + c / 2) * (c / 2) * L * ‖x₀ - xStar‖ ^ 2 := by
      have hx1_sub : x 1 - x₀ = -(c / (2 * L)) • G x₀ := by
        rw [hx1, hη0_eq, neg_smul]
        abel
      rw [hx1_sub, neg_smul, inner_neg_right, inner_smul_right]
      have hcs : -⟪G (x 1), G x₀⟫_ℝ ≤ ‖G (x 1)‖ * ‖G x₀‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hmul : (c / (2 * L)) * (-⟪G (x 1), G x₀⟫_ℝ) ≤
          (c / (2 * L)) * ((1 + c / 2) * L * ‖x₀ - xStar‖ * (L * ‖x₀ - xStar‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hcs.trans (mul_le_mul hGx1 hGx0 (norm_nonneg _) (by positivity))
      have hid : (c / (2 * L)) * ((1 + c / 2) * L * ‖x₀ - xStar‖ * (L * ‖x₀ - xStar‖)) =
          (1 + c / 2) * (c / 2) * L * ‖x₀ - xStar‖ ^ 2 := by
        field_simp
      linarith
    have hb1_eq : b 1 = 2 := by dsimp only [b, simplifiedGomaDetB]; norm_num
    have hb1L : b 1 * ((1 + c / 2) * (c / 2) * L) = a 1 * (1 + c / 2) * L ^ 2 := by
      rw [hb1_eq, ha1_eq]
      field_simp
    have hx1_norm : ‖x 1 - yPrev 1‖ ^ 2 = (c ^ 2 / (4 * L ^ 2)) * ‖G x₀‖ ^ 2 := by
      rw [hyPrev1, hx1, hη0_eq]
      have hsub : x₀ - (c / (2 * L)) • G x₀ - x₀ = -(c / (2 * L)) • G x₀ := by
        rw [neg_smul]; abel
      rw [hsub, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [gomaPotential_def]
    have ht1 : a 1 * ‖G (x 1)‖ ^ 2 ≤ a 1 * (1 + c / 2) ^ 2 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have ha1_pos : 0 < a 1 := by rw [ha1_eq]; positivity
      have hsq : ‖G (x 1)‖ ^ 2 ≤ ((1 + c / 2) * L * ‖x₀ - xStar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hGx1 2
      nlinarith
    have ht2 : b 1 * ⟪G (x 1), x 1 - x₀⟫_ℝ ≤ a 1 * (1 + c / 2) * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hinner1 (by rw [hb1_eq]; norm_num : (0 : ℝ) ≤ b 1)
      have heq : b 1 * ((1 + c / 2) * (c / 2) * L * ‖x₀ - xStar‖ ^ 2) =
          a 1 * (1 + c / 2) * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
        calc b 1 * ((1 + c / 2) * (c / 2) * L * ‖x₀ - xStar‖ ^ 2)
            = (b 1 * ((1 + c / 2) * (c / 2) * L)) * ‖x₀ - xStar‖ ^ 2 := by ring
          _ = (a 1 * (1 + c / 2) * L ^ 2) * ‖x₀ - xStar‖ ^ 2 := by rw [hb1L]
          _ = a 1 * (1 + c / 2) * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring
      linarith
    have ht3 :
        a 1 * L ^ 2 * ‖x 1 - yPrev 1‖ ^ 2 ≤ a 1 * (c ^ 2 / 4) * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      rw [hx1_norm]
      have ha1_pos : 0 < a 1 := by rw [ha1_eq]; positivity
      have hsq : ‖G x₀‖ ^ 2 ≤ (L * ‖x₀ - xStar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hGx0 2
      have hid : a 1 * L ^ 2 * (c ^ 2 / (4 * L ^ 2)) = a 1 * (c ^ 2 / 4) := by field_simp
      calc a 1 * L ^ 2 * ((c ^ 2 / (4 * L ^ 2)) * ‖G x₀‖ ^ 2)
          = (a 1 * L ^ 2 * (c ^ 2 / (4 * L ^ 2))) * ‖G x₀‖ ^ 2 := by ring
        _ = (a 1 * (c ^ 2 / 4)) * ‖G x₀‖ ^ 2 := by rw [hid]
        _ ≤ (a 1 * (c ^ 2 / 4)) * (L * ‖x₀ - xStar‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = a 1 * (c ^ 2 / 4) * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring
    have hpoly_c : (1 + c / 2) ^ 2 + (1 + c / 2) + c ^ 2 / 4 ≤ 4 := by nlinarith
    have ha1_pos : 0 < a 1 := by rw [ha1_eq]; positivity
    calc a 1 * ‖G (x 1)‖ ^ 2 + b 1 * ⟪G (x 1), x 1 - x₀⟫_ℝ + a 1 * L ^ 2 * ‖x 1 - yPrev 1‖ ^ 2
        ≤ a 1 * ((1 + c / 2) ^ 2 + (1 + c / 2) + c ^ 2 / 4) * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
          linarith
      _ ≤ a 1 * 4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by gcongr
      _ = 4 * a 1 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring
  have hcomb : (a (m + 1) / 2) * ‖G (x (m + 1))‖ ^ 2 ≤
      (4 * a 1 * L ^ 2 + b (m + 1) ^ 2 / (2 * a (m + 1))) * ‖x₀ - xStar‖ ^ 2 := by
    linarith
  have hrpow : (((m + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) =
      ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2) := by
    push_cast
    have h2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [h2]
    exact rpow_three_halves_eq (by positivity)
  have hscale : ‖G (x (m + 1))‖ ^ 2 ≤
      (16 * Real.sqrt 2 * L ^ 2 / (((m + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) +
        16 * L ^ 2 / (c ^ 2 * (((m + 1 : ℕ) : ℝ) + 1))) * ‖x₀ - xStar‖ ^ 2 := by
    have hmul : 0 ≤ 2 / a (m + 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hcomb hmul
    have hlhs : (2 / a (m + 1)) * ((a (m + 1) / 2) * ‖G (x (m + 1))‖ ^ 2) =
        ‖G (x (m + 1))‖ ^ 2 := by
      field_simp
    have hrhs : (2 / a (m + 1)) * (4 * a 1 * L ^ 2 + b (m + 1) ^ 2 / (2 * a (m + 1))) =
        16 * Real.sqrt 2 * L ^ 2 / (((m + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) +
          8 * L ^ 2 / (c ^ 2 * (((m + 1 : ℕ) : ℝ) + 1)) := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqm2 : Real.sqrt ((m : ℝ) + 2) ^ 2 = (m : ℝ) + 2 :=
        Real.sq_sqrt (by positivity)
      have ht1_id : (2 / a (m + 1)) * (4 * a 1 * L ^ 2) =
          16 * Real.sqrt 2 * L ^ 2 / (((m + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
        rw [hrpow, hak_eq, ha1_eq]
        field_simp
        norm_num
      have ht2_id : (2 / a (m + 1)) * (b (m + 1) ^ 2 / (2 * a (m + 1))) =
          8 * L ^ 2 / (c ^ 2 * (((m + 1 : ℕ) : ℝ) + 1)) := by
        rw [hak_eq]
        dsimp only [b, simplifiedGomaDetB]
        push_cast
        have hm12 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
        rw [hm12]
        field_simp
        rw [hsq2, hsqm2]
        ring
      rw [mul_add, ht1_id, ht2_id]
    have ht2_le : 8 * L ^ 2 / (c ^ 2 * (((m + 1 : ℕ) : ℝ) + 1)) ≤
        16 * L ^ 2 / (c ^ 2 * (((m + 1 : ℕ) : ℝ) + 1)) := by
      gcongr
      norm_num
    rw [hlhs, ← mul_assoc, hrhs] at h1
    have h2 : (16 * Real.sqrt 2 * L ^ 2 / (((m + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) +
          8 * L ^ 2 / (c ^ 2 * (((m + 1 : ℕ) : ℝ) + 1))) * ‖x₀ - xStar‖ ^ 2 ≤
        (16 * Real.sqrt 2 * L ^ 2 / (((m + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) +
          16 * L ^ 2 / (c ^ 2 * (((m + 1 : ℕ) : ℝ) + 1))) * ‖x₀ - xStar‖ ^ 2 := by
      gcongr
    exact h1.trans h2
  exact hscale

/-- **Largest-step specialization for deterministic simplified GOMA**:
At `c = 1/\sqrt{2}`, simplified GOMA attains
$$\|G(x_k)\|^2 \le \frac{16\sqrt{2}\,L^2}{(k+1)^{3/2}}\|x_0 - x^\star\|^2
  + \frac{32\,L^2}{k+1}\|x_0 - x^\star\|^2$$
for all $k \ge 1$. -/
theorem simplifiedGoma_det_edge_bound {G : E → E} {L : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G) (hL : 0 < L)
    (x₀ xStar : E) (hxStar : G xStar = 0) {k : ℕ} (hk : 1 ≤ k) :
    let c : ℝ := 1 / Real.sqrt 2
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℕ → ℝ := fun j ↦ (c / L) * Real.sqrt (β j / 2)
    let x := simplifiedGomaX G x₀ β η
    ‖G (x k)‖ ^ 2 ≤
      (16 * Real.sqrt 2 * L ^ 2 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) +
        32 * L ^ 2 / ((k : ℝ) + 1)) * ‖x₀ - xStar‖ ^ 2 := by
  intro c β η x
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hbound := simplifiedGoma_det_last_iterate_bound hmono hLip hL hc_pos le_rfl
    x₀ xStar hxStar hk
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hid : 16 * L ^ 2 / (c ^ 2 * ((k : ℝ) + 1)) = 32 * L ^ 2 / ((k : ℝ) + 1) := by
    dsimp only [c]
    rw [one_div, inv_pow, hs2]
    field_simp
    ring
  simpa [β, η, x, hid] using hbound

end DeterministicSimplifiedRate

/-! ### Deterministic Reference Trajectory Bounds (Lemma 3 / Appendix B.2) -/

section DeterministicReference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Potential coefficient `a_k = (k + 1)^{5/4} / (2 L \sqrt{\kappa})` for `k \ge 1` (`a_0 = 0`)
along the deterministic reference trajectory. -/
noncomputable def simplifiedGomaRefA (L κ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (((k : ℝ) + 2) ^ ((5 : ℝ) / 4)) / (2 * L * Real.sqrt κ)

private lemma quarter_root_pows {x : ℝ} (hx : 0 ≤ x) :
    let q := x ^ ((1 : ℝ) / 4)
    q ^ 2 = Real.sqrt x ∧ q ^ 3 = x ^ ((3 : ℝ) / 4) ∧ q ^ 4 = x ∧ q ^ 5 = x ^ ((5 : ℝ) / 4) := by
  intro q
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]
    norm_num
  · dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  · dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  · dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num

private lemma two_rpow_five_fourths_le : (2 : ℝ) ^ ((5 : ℝ) / 4) ≤ 12 / 5 := by
  have hpow : ((2 : ℝ) ^ ((5 : ℝ) / 4)) ^ 4 = 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hle : ((2 : ℝ) ^ ((5 : ℝ) / 4)) ^ 4 ≤ (12 / 5 : ℝ) ^ 4 := by
    rw [hpow]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hle

private lemma telescoping_inv_three_halves_sum (k : ℕ) :
    ∑ j ∈ Finset.range k, 1 / (((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2)) ≤ 2 := by
  have hterm : ∀ j : ℕ, 1 / (((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2)) ≤
      2 / Real.sqrt ((j : ℝ) + 1) - 2 / Real.sqrt ((j : ℝ) + 2) := by
    intro j
    have hm1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hsm1 : 0 < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr hm1
    have hsm2 : 0 < Real.sqrt ((j : ℝ) + 2) := Real.sqrt_pos.mpr hm2
    have hsq1 : Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) = (j : ℝ) + 1 :=
      Real.mul_self_sqrt hm1.le
    have hsq2 : Real.sqrt ((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2) = (j : ℝ) + 2 :=
      Real.mul_self_sqrt hm2.le
    have hdiff_id : 2 / Real.sqrt ((j : ℝ) + 1) - 2 / Real.sqrt ((j : ℝ) + 2) =
        2 / (Real.sqrt ((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 1) *
          (Real.sqrt ((j : ℝ) + 2) + Real.sqrt ((j : ℝ) + 1))) := by
      field_simp
      nlinarith [hsq1, hsq2]
    have hle_sm : Real.sqrt ((j : ℝ) + 1) ≤ Real.sqrt ((j : ℝ) + 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hden_le : Real.sqrt ((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 1) *
        (Real.sqrt ((j : ℝ) + 2) + Real.sqrt ((j : ℝ) + 1)) ≤
        2 * (((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2)) := by
      calc Real.sqrt ((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 1) *
            (Real.sqrt ((j : ℝ) + 2) + Real.sqrt ((j : ℝ) + 1))
          ≤ Real.sqrt ((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2) *
              (Real.sqrt ((j : ℝ) + 2) + Real.sqrt ((j : ℝ) + 2)) := by gcongr
        _ = 2 * ((Real.sqrt ((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2)) *
              Real.sqrt ((j : ℝ) + 2)) := by ring
        _ = 2 * (((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2)) := by rw [hsq2]
    rw [hdiff_id, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc ∑ j ∈ Finset.range k, 1 / (((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2))
      ≤ ∑ j ∈ Finset.range k, (2 / Real.sqrt ((j : ℝ) + 1) - 2 / Real.sqrt ((j : ℝ) + 2)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ∑ j ∈ Finset.range k,
          (2 / Real.sqrt (((j : ℕ) : ℝ) + 1) - 2 / Real.sqrt (((j + 1 : ℕ) : ℝ) + 1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring_nf
    _ = 2 / Real.sqrt (((0 : ℕ) : ℝ) + 1) - 2 / Real.sqrt (((k : ℕ) : ℝ) + 1) :=
        Finset.sum_range_sub' (fun j : ℕ ↦ 2 / Real.sqrt (((j : ℕ) : ℝ) + 1)) k
    _ ≤ 2 := by
        simp only [Nat.cast_zero, zero_add, Real.sqrt_one, div_one]
        have hpos : 0 ≤ 2 / Real.sqrt ((k : ℝ) + 1) := by positivity
        linarith

private lemma simplifiedGoma_ref_potential_le_one {G : E → E} {L κ : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hκ : 1 ≤ κ) (x₀ : E) (m : ℕ) :
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℕ → ℝ := fun j ↦ 1 / (L * Real.sqrt κ * ((j : ℝ) + 2) ^ ((3 : ℝ) / 4))
    let b := simplifiedGomaDetB 1
    let a := simplifiedGomaRefA L κ
    let xBar := simplifiedGomaX G x₀ β η
    simplifiedGomaPotential G x₀ a b xBar (m + 1) ≤
      simplifiedGomaPotential G x₀ a b xBar 1 := by
  intro β η b a xBar
  induction m with
  | zero => exact le_rfl
  | succ j ih =>
    set m1 : ℝ := (j : ℝ) + 2
    set m2 : ℝ := (j : ℝ) + 3
    have hm1_ge : 2 ≤ m1 := by dsimp only [m1]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hm2_eq : m2 = m1 + 1 := by dsimp only [m1, m2]; ring
    obtain ⟨hq12, hq13, hq14, hq15⟩ := quarter_root_pows (by positivity : 0 ≤ m1)
    obtain ⟨hq22, hq23, hq24, hq25⟩ := quarter_root_pows (by positivity : 0 ≤ m2)
    set q1 := m1 ^ ((1 : ℝ) / 4)
    set q2 := m2 ^ ((1 : ℝ) / 4)
    have hq1_pos : 0 < q1 := Real.rpow_pos_of_pos (by positivity) _
    have hq2_pos : 0 < q2 := Real.rpow_pos_of_pos (by positivity) _
    have hβ_pos : 0 < β (j + 1) := by dsimp only [β]; positivity
    have hβ_lt : β (j + 1) < 1 := by
      dsimp only [β]; rw [div_lt_one (by positivity)]; push_cast; linarith
    have hη_pos : 0 < η (j + 1) := by dsimp only [η, β]; positivity
    have hbk : 0 ≤ b (j + 1) := by dsimp only [b, simplifiedGomaDetB]; positivity
    have hak : 0 ≤ a (j + 1) := by
      dsimp only [a, simplifiedGomaRefA]
      exact div_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
    have hb_succ : b (j + 1 + 1) = b (j + 1) / (1 - β (j + 1)) := by
      simpa [b, β] using simplifiedGomaDetB_succ 1 (j + 1)
    have ha_succ : a (j + 1 + 1) =
        b (j + 1) * η (j + 1) / (2 * β (j + 1) * (1 - β (j + 1))) := by
      have h1 : (((j + 1 : ℕ) : ℝ) + 2) = m2 := by dsimp only [m2]; push_cast; ring
      have h2 : (((j + 1 : ℕ) : ℝ) + 1) = m1 := by dsimp only [m1]; push_cast; ring
      have h1m_inv : 1 - 1 / m2 = m1 / m2 := by rw [hm2_eq]; field_simp; ring
      dsimp only [a, simplifiedGomaRefA, b, simplifiedGomaDetB, η, β]
      rw [h1, h2, ← hq25, ← hq23, h1m_inv, ← hq24]
      field_simp
    have hLη_eq : L ^ 2 * η (j + 1) ^ 2 = 1 / (κ * q2 ^ 6) := by
      have h1 : (((j + 1 : ℕ) : ℝ) + 2) = m2 := by dsimp only [m2]; push_cast; ring
      dsimp only [η]
      rw [h1, ← hq23]
      have hsk : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (by positivity)
      field_simp
      rw [hsk]
    have hLη_le : L ^ 2 * η (j + 1) ^ 2 ≤ 1 / q2 ^ 6 := by
      rw [hLη_eq]
      exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hκ)
    have h1mL : 0 ≤ 1 - L ^ 2 * η (j + 1) ^ 2 := by
      have hle : 1 / q2 ^ 6 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [hq24]
      linarith
    have hpow_bound : (q1 / q2) ^ 3 ≤ 1 - 3 / (4 * m2) := by
      have hm2_ge : 3 ≤ m2 := by dsimp only [m2]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have h1m3_nonneg : 0 ≤ 1 - 3 / (4 * m2) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have hpow4 : ((q1 / q2) ^ 3) ^ 4 ≤ (1 - 3 / (4 * m2)) ^ 4 := by
        have hid1 : ((q1 / q2) ^ 3) ^ 4 = m1 ^ 3 / m2 ^ 3 := by
          rw [← hq14, ← hq24]; ring
        have hid2 : (1 - 3 / (4 * m2)) ^ 4 - m1 ^ 3 / m2 ^ 3 =
            ((8 * m2 - 7) ^ 2 + 32 * m1 ^ 2) / (256 * m2 ^ 4) := by
          rw [hm2_eq]; field_simp; ring
        have hnonneg : 0 ≤ ((8 * m2 - 7) ^ 2 + 32 * m1 ^ 2) / (256 * m2 ^ 4) := by positivity
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) h1m3_nonneg hpow4
    have hinv_bound : 1 / q2 ^ 6 ≤ 3 / (4 * m2) := by
      have h16 : (4 : ℝ) ^ 2 ≤ (3 * q2 ^ 2) ^ 2 := by
        have hq4 : (q2 ^ 2) ^ 2 = m2 := by rw [← hq24]; ring
        nlinarith
      have h4 : 4 ≤ 3 * q2 ^ 2 := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h16
      rw [div_le_div_iff₀ (by positivity) (by positivity), ← hq24]
      nlinarith
    have hquad : a (j + 1 + 1) ^ 2 * (1 - β (j + 1)) ^ 2 ≤
        a (j + 1) * a (j + 1 + 1) * (1 - L ^ 2 * η (j + 1) ^ 2) := by
      have hak_eq : a (j + 1) = q1 ^ 5 / (2 * L * Real.sqrt κ) := by
        have h1 : ((j : ℝ) + 2) = m1 := rfl
        dsimp only [a, simplifiedGomaRefA]
        rw [h1, hq15]
      have hak1_eq : a (j + 1 + 1) = q2 ^ 5 / (2 * L * Real.sqrt κ) := by
        have h1 : (((j + 1 : ℕ) : ℝ) + 2) = m2 := by dsimp only [m2]; push_cast; ring
        dsimp only [a, simplifiedGomaRefA]
        rw [h1, hq25]
      have h1mβ : 1 - β (j + 1) = m1 / m2 := by
        have h1 : (((j + 1 : ℕ) : ℝ) + 2) = m2 := by dsimp only [m2]; push_cast; ring
        dsimp only [β]
        rw [h1, hm2_eq]
        field_simp
        ring
      have hratio : a (j + 1 + 1) * (1 - β (j + 1)) ^ 2 = a (j + 1) * (q1 / q2) ^ 3 := by
        rw [hak_eq, hak1_eq, h1mβ, ← hq14, ← hq24]
        field_simp
      have hak1_nonneg : 0 ≤ a (j + 1 + 1) := by rw [hak1_eq]; positivity
      calc a (j + 1 + 1) ^ 2 * (1 - β (j + 1)) ^ 2
          = a (j + 1 + 1) * (a (j + 1 + 1) * (1 - β (j + 1)) ^ 2) := by ring
        _ = a (j + 1 + 1) * (a (j + 1) * (q1 / q2) ^ 3) := by rw [hratio]
        _ ≤ a (j + 1 + 1) * (a (j + 1) * (1 - L ^ 2 * η (j + 1) ^ 2)) := by
            gcongr; linarith
        _ = a (j + 1) * a (j + 1 + 1) * (1 - L ^ 2 * η (j + 1) ^ 2) := by ring
    have hstep := simplifiedGoma_twoTermPotential_decrease (x₀ := x₀) hmono hLip hL (j + 1)
      hβ_pos hβ_lt hη_pos hbk hak hb_succ ha_succ h1mL hquad
    exact hstep.trans ih

/-- **Primary-iterate residual bound for the deterministic reference trajectory**:
For monotone $L$-Lipschitz $G$ with $G(x^\star) = 0$, $\beta_k = \frac{1}{k+2}$,
$\eta_k = \frac{1}{L\sqrt{\kappa}(k+2)^{3/4}}$, and $\kappa \ge 1$, for all $N \ge 1$,
$$\|G(\bar{x}_N)\|^2 \le \frac{33\,L^2 \kappa\,\|x_0 - x^\star\|^2}{\sqrt{N + 1}}.$$ -/
theorem simplifiedGoma_ref_x_bound {G : E → E} {L κ : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hκ : 1 ≤ κ) (x₀ xStar : E) (hxStar : G xStar = 0)
    {N : ℕ} (hN : 1 ≤ N) :
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℕ → ℝ := fun j ↦ 1 / (L * Real.sqrt κ * ((j : ℝ) + 2) ^ ((3 : ℝ) / 4))
    let xBar := simplifiedGomaX G x₀ β η
    ‖G (xBar N)‖ ^ 2 ≤ 33 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt ((N : ℝ) + 1) := by
  intro β η xBar
  let b := simplifiedGomaDetB 1
  let a := simplifiedGomaRefA L κ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hH_le : simplifiedGomaPotential G x₀ a b xBar (m + 1) ≤
      simplifiedGomaPotential G x₀ a b xBar 1 :=
    simplifiedGoma_ref_potential_le_one hmono hLip hL hκ x₀ m
  have hak_pos : 0 < a (m + 1) := by dsimp only [a, simplifiedGomaRefA]; positivity
  have hbk_nonneg : 0 ≤ b (m + 1) := by dsimp only [b, simplifiedGomaDetB]; positivity
  have hlower := potential_anchor_lower_bound hmono hxStar hak_pos hbk_nonneg (xBar (m + 1)) x₀
  have hGx0 : ‖G x₀‖ ≤ L * ‖x₀ - xStar‖ := by
    simpa [hxStar, sub_zero] using hLip x₀ xStar
  have hb1η0 : b 1 * η 0 = a 1 := by
    obtain ⟨_, hq3, hq4, hq5⟩ := quarter_root_pows (by norm_num : (0 : ℝ) ≤ 2)
    set q := (2 : ℝ) ^ ((1 : ℝ) / 4)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hb1 : b 1 = 2 := by dsimp only [b, simplifiedGomaDetB]; norm_num
    have hη0 : η 0 = 1 / (L * Real.sqrt κ * (2 : ℝ) ^ ((3 : ℝ) / 4)) := by
      dsimp only [η]; norm_num
    have ha1 : a 1 = (2 : ℝ) ^ ((5 : ℝ) / 4) / (2 * L * Real.sqrt κ) := by
      dsimp only [a, simplifiedGomaRefA]; norm_num
    calc b 1 * η 0
        = 2 * (1 / (L * Real.sqrt κ * (2 : ℝ) ^ ((3 : ℝ) / 4))) := by rw [hb1, hη0]
      _ = q ^ 4 * (1 / (L * Real.sqrt κ * q ^ 3)) := by rw [hq4, hq3]
      _ = q ^ 5 / (2 * L * Real.sqrt κ) := by field_simp; rw [hq4]
      _ = a 1 := by rw [hq5, ha1]
  have hH1_le : simplifiedGomaPotential G x₀ a b xBar 1 ≤ 6 * a 1 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
    have hy0 : simplifiedGomaY G x₀ β η 0 = x₀ := by
      rw [simplifiedGomaY_def, simplifiedGomaX_zero]
      have hβ0 : β 0 = 1 / 2 := by dsimp only [β]; norm_num
      rw [hβ0]
      module
    have hx1 : xBar 1 = x₀ - η 0 • G x₀ := by
      dsimp only [xBar]
      rw [simplifiedGomaX_succ, hy0]
    have hη0_pos : 0 < η 0 := by dsimp only [η]; positivity
    have hLη0_le : L * η 0 ≤ 1 := by
      dsimp only [η]
      have h02 : ((0 : ℕ) : ℝ) + 2 = 2 := by norm_num
      rw [h02]
      have h1 : L * (1 / (L * Real.sqrt κ * (2 : ℝ) ^ ((3 : ℝ) / 4))) =
          1 / (Real.sqrt κ * (2 : ℝ) ^ ((3 : ℝ) / 4)) := by field_simp
      rw [h1, div_le_one (by positivity)]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hκ)
        (Real.one_le_rpow (by norm_num) (by norm_num))
    have hGx1 : ‖G (xBar 1)‖ ≤ 2 * L * ‖x₀ - xStar‖ := by
      have htri : ‖G (xBar 1)‖ ≤ ‖G (xBar 1) - G x₀‖ + ‖G x₀‖ := by
        have h := norm_add_le (G (xBar 1) - G x₀) (G x₀)
        simpa [sub_add_cancel] using h
      have hdiff : ‖G (xBar 1) - G x₀‖ ≤ L * ‖x₀ - xStar‖ := by
        have h1 := hLip (xBar 1) x₀
        have hx1_sub : xBar 1 - x₀ = -η 0 • G x₀ := by rw [hx1, neg_smul]; abel
        rw [hx1_sub, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη0_pos] at h1
        calc ‖G (xBar 1) - G x₀‖
            ≤ L * (η 0 * ‖G x₀‖) := h1
          _ = (L * η 0) * ‖G x₀‖ := by ring
          _ ≤ 1 * (L * ‖x₀ - xStar‖) :=
              mul_le_mul hLη0_le hGx0 (norm_nonneg _) zero_le_one
          _ = L * ‖x₀ - xStar‖ := one_mul _
      linarith
    have hinner1 : ⟪G (xBar 1), xBar 1 - x₀⟫_ℝ ≤ 2 * η 0 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have hx1_sub : xBar 1 - x₀ = -η 0 • G x₀ := by rw [hx1, neg_smul]; abel
      rw [hx1_sub, neg_smul, inner_neg_right, inner_smul_right]
      have hcs : -⟪G (xBar 1), G x₀⟫_ℝ ≤ ‖G (xBar 1)‖ * ‖G x₀‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hmul : η 0 * (-⟪G (xBar 1), G x₀⟫_ℝ) ≤
          η 0 * (2 * L * ‖x₀ - xStar‖ * (L * ‖x₀ - xStar‖)) :=
        mul_le_mul_of_nonneg_left
          (hcs.trans (mul_le_mul hGx1 hGx0 (norm_nonneg _) (by positivity))) hη0_pos.le
      linarith
    have ha1_pos : 0 < a 1 := by dsimp only [a, simplifiedGomaRefA]; positivity
    have hb1_pos : 0 < b 1 := by dsimp only [b, simplifiedGomaDetB]; positivity
    rw [simplifiedGomaPotential_def]
    have ht1 : a 1 * ‖G (xBar 1)‖ ^ 2 ≤ 4 * a 1 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have hsq : ‖G (xBar 1)‖ ^ 2 ≤ (2 * L * ‖x₀ - xStar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hGx1 2
      nlinarith
    have ht2 : b 1 * ⟪G (xBar 1), xBar 1 - x₀⟫_ℝ ≤ 2 * a 1 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hinner1 hb1_pos.le
      calc b 1 * ⟪G (xBar 1), xBar 1 - x₀⟫_ℝ
          ≤ b 1 * (2 * η 0 * L ^ 2 * ‖x₀ - xStar‖ ^ 2) := hmul
        _ = 2 * (b 1 * η 0) * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring
        _ = 2 * a 1 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by rw [hb1η0]
    linarith
  have hcomb : (a (m + 1) / 2) * ‖G (xBar (m + 1))‖ ^ 2 ≤
      (6 * a 1 * L ^ 2 + b (m + 1) ^ 2 / (2 * a (m + 1))) * ‖x₀ - xStar‖ ^ 2 := by
    have h1 := hlower.trans (hH_le.trans hH1_le)
    linarith
  set N' : ℝ := ((m + 1 : ℕ) : ℝ) + 1
  have hN'_ge : 1 ≤ N' := by
    dsimp only [N']
    exact le_add_of_nonneg_left (Nat.cast_nonneg (m + 1))
  obtain ⟨hqN2, _, hqN4, hqN5⟩ := quarter_root_pows (by positivity : 0 ≤ N')
  set qN := N' ^ ((1 : ℝ) / 4)
  have hqN_pos : 0 < qN := Real.rpow_pos_of_pos (by positivity) _
  have ha1_val : a 1 = (2 : ℝ) ^ ((5 : ℝ) / 4) / (2 * L * Real.sqrt κ) := by
    dsimp only [a, simplifiedGomaRefA]; norm_num
  have haN_val : a (m + 1) = qN ^ 5 / (2 * L * Real.sqrt κ) := by
    have h1 : (((m : ℝ) + 2)) = N' := by dsimp only [N']; push_cast; ring
    dsimp only [a, simplifiedGomaRefA]
    rw [h1, hqN5]
  have hbN_val : b (m + 1) = qN ^ 4 := by
    have h1 : (((m + 1 : ℕ) : ℝ) + 1) = N' := rfl
    dsimp only [b, simplifiedGomaDetB]
    rw [one_mul, h1, hqN4]
  have hscale : ‖G (xBar (m + 1))‖ ^ 2 ≤
      (12 * (2 : ℝ) ^ ((5 : ℝ) / 4) * L ^ 2 / N' ^ ((5 : ℝ) / 4) +
        4 * L ^ 2 * κ / Real.sqrt N') * ‖x₀ - xStar‖ ^ 2 := by
    have hmul : 0 ≤ 2 / a (m + 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hcomb hmul
    have hlhs : (2 / a (m + 1)) * ((a (m + 1) / 2) * ‖G (xBar (m + 1))‖ ^ 2) =
        ‖G (xBar (m + 1))‖ ^ 2 := by
      field_simp
    have hrhs : (2 / a (m + 1)) * (6 * a 1 * L ^ 2 + b (m + 1) ^ 2 / (2 * a (m + 1))) =
        12 * (2 : ℝ) ^ ((5 : ℝ) / 4) * L ^ 2 / N' ^ ((5 : ℝ) / 4) +
          4 * L ^ 2 * κ / Real.sqrt N' := by
      have hsk : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (by positivity)
      have ht1_id : (2 / a (m + 1)) * (6 * a 1 * L ^ 2) =
          12 * (2 : ℝ) ^ ((5 : ℝ) / 4) * L ^ 2 / N' ^ ((5 : ℝ) / 4) := by
        rw [ha1_val, haN_val, ← hqN5]
        field_simp
        norm_num
      have ht2_id : (2 / a (m + 1)) * (b (m + 1) ^ 2 / (2 * a (m + 1))) =
          4 * L ^ 2 * κ / Real.sqrt N' := by
        rw [haN_val, hbN_val, ← hqN2]
        field_simp
        rw [hsk]
        norm_num
      rw [mul_add, ht1_id, ht2_id]
    rw [hlhs, ← mul_assoc, hrhs] at h1
    exact h1
  have hrpow_le : Real.sqrt N' ≤ N' ^ ((5 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN'_ge (by norm_num)
  have hterm1 : 12 * (2 : ℝ) ^ ((5 : ℝ) / 4) * L ^ 2 / N' ^ ((5 : ℝ) / 4) ≤
      29 * L ^ 2 * κ / Real.sqrt N' := by
    have h25 : 12 * (2 : ℝ) ^ ((5 : ℝ) / 4) ≤ 29 := by linarith [two_rpow_five_fourths_le]
    have hnum : 12 * (2 : ℝ) ^ ((5 : ℝ) / 4) * L ^ 2 ≤ 29 * L ^ 2 * κ := by
      have h1 : 12 * (2 : ℝ) ^ ((5 : ℝ) / 4) * L ^ 2 ≤ 29 * L ^ 2 :=
        mul_le_mul_of_nonneg_right h25 (by positivity)
      have h2 : 29 * L ^ 2 ≤ 29 * L ^ 2 * κ := le_mul_of_one_le_right (by positivity) hκ
      linarith
    exact div_le_div₀ (by positivity) hnum (by positivity) hrpow_le
  have hconst : 12 * (2 : ℝ) ^ ((5 : ℝ) / 4) * L ^ 2 / N' ^ ((5 : ℝ) / 4) +
      4 * L ^ 2 * κ / Real.sqrt N' ≤ 33 * L ^ 2 * κ / Real.sqrt N' := by
    have hadd : 29 * L ^ 2 * κ / Real.sqrt N' + 4 * L ^ 2 * κ / Real.sqrt N' =
        33 * L ^ 2 * κ / Real.sqrt N' := by
      ring
    linarith
  have hfinal : ‖G (xBar (m + 1))‖ ^ 2 ≤ (33 * L ^ 2 * κ / Real.sqrt N') * ‖x₀ - xStar‖ ^ 2 :=
    hscale.trans (mul_le_mul_of_nonneg_right hconst (sq_nonneg _))
  change ‖G (xBar (m + 1))‖ ^ 2 ≤ 33 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt N'
  calc ‖G (xBar (m + 1))‖ ^ 2
      ≤ (33 * L ^ 2 * κ / Real.sqrt N') * ‖x₀ - xStar‖ ^ 2 := hfinal
    _ = 33 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt N' := by ring

/-- **Boundedness of deterministic reference iterates**:
Along the deterministic reference trajectory, `‖xBar k - xStar‖ ≤ e ‖x₀ - xStar‖`,
`‖yBar k - xStar‖ ≤ e ‖x₀ - xStar‖`, and `‖yBar k - xBar k‖ ≤ (1 + e) β_k ‖x₀ - xStar‖` for all
`k : ℕ`. -/
theorem simplifiedGoma_ref_iterates_bounded {G : E → E} {L κ : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hκ : 1 ≤ κ) (x₀ xStar : E) (hxStar : G xStar = 0) (k : ℕ) :
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℕ → ℝ := fun j ↦ 1 / (L * Real.sqrt κ * ((j : ℝ) + 2) ^ ((3 : ℝ) / 4))
    let xBar := simplifiedGomaX G x₀ β η
    let yBar := simplifiedGomaY G x₀ β η
    ‖xBar k - xStar‖ ≤ Real.exp 1 * ‖x₀ - xStar‖ ∧
      ‖yBar k - xStar‖ ≤ Real.exp 1 * ‖x₀ - xStar‖ ∧
      ‖yBar k - xBar k‖ ≤ (1 + Real.exp 1) * β k * ‖x₀ - xStar‖ := by
  intro β η xBar yBar
  have hLη_bound : ∀ j : ℕ, L ^ 2 * η j ^ 2 ≤
      1 / (((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2)) := by
    intro j
    obtain ⟨hq2, hq3, hq4, _⟩ := quarter_root_pows (by positivity : 0 ≤ (j : ℝ) + 2)
    have hsk : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (by positivity)
    have heq : L ^ 2 * η j ^ 2 =
        1 / (κ * (((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2))) := by
      dsimp only [η]
      set q := ((j : ℝ) + 2) ^ ((1 : ℝ) / 4)
      have hsq_q : (q ^ 3) ^ 2 = ((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2) := by
        calc (q ^ 3) ^ 2 = q ^ 4 * q ^ 2 := by ring
          _ = ((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2) := by rw [hq4, hq2]
      have hpow_eq : (((j : ℝ) + 2) ^ ((3 : ℝ) / 4)) ^ 2 =
          ((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2) := by
        rw [← hq3, hsq_q]
      have hL2 : L ^ 2 ≠ 0 := by positivity
      calc L ^ 2 * (1 / (L * Real.sqrt κ * ((j : ℝ) + 2) ^ ((3 : ℝ) / 4))) ^ 2
          = (L ^ 2 * 1) / (L ^ 2 * (Real.sqrt κ ^ 2 * (((j : ℝ) + 2) ^ ((3 : ℝ) / 4)) ^ 2)) := by
              ring
        _ = 1 / (Real.sqrt κ ^ 2 * (((j : ℝ) + 2) ^ ((3 : ℝ) / 4)) ^ 2) :=
              mul_div_mul_left 1 _ hL2
        _ = 1 / (κ * (((j : ℝ) + 2) * Real.sqrt ((j : ℝ) + 2))) := by
              rw [hsk, hpow_eq]
    rw [heq]
    exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hκ)
  have hx_sq_ind : ∀ j : ℕ, ‖xBar j - xStar‖ ^ 2 ≤
      Real.exp (∑ i ∈ Finset.range j, L ^ 2 * η i ^ 2) * ‖x₀ - xStar‖ ^ 2 := by
    intro j
    induction j with
    | zero =>
      simp [xBar]
    | succ i ih =>
      set S := ∑ m ∈ Finset.range i, L ^ 2 * η m ^ 2
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun m _ ↦ by positivity
      have hexp_ge : 1 ≤ Real.exp S := Real.one_le_exp hS_nonneg
      have hβ_pos : 0 < β i := by dsimp only [β]; positivity
      have hβ_lt : β i < 1 := by dsimp only [β]; rw [div_lt_one (by positivity)]; linarith
      have hy_dist : ‖yBar i - xStar‖ ≤ β i * ‖x₀ - xStar‖ + (1 - β i) * ‖xBar i - xStar‖ := by
        have hsplit : yBar i - xStar = β i • (x₀ - xStar) + (1 - β i) • (xBar i - xStar) := by
          dsimp only [yBar]
          rw [simplifiedGomaY_def]
          module
        rw [hsplit]
        calc ‖β i • (x₀ - xStar) + (1 - β i) • (xBar i - xStar)‖
            ≤ ‖β i • (x₀ - xStar)‖ + ‖(1 - β i) • (xBar i - xStar)‖ := norm_add_le _ _
          _ = β i * ‖x₀ - xStar‖ + (1 - β i) * ‖xBar i - xStar‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hβ_pos, abs_of_pos (sub_pos.mpr hβ_lt)]
      have hy_sq : ‖yBar i - xStar‖ ^ 2 ≤ Real.exp S * ‖x₀ - xStar‖ ^ 2 := by
        have hmax : β i * ‖x₀ - xStar‖ + (1 - β i) * ‖xBar i - xStar‖ ≤
            max ‖x₀ - xStar‖ ‖xBar i - xStar‖ := by
          have h1 : β i * ‖x₀ - xStar‖ ≤ β i * max ‖x₀ - xStar‖ ‖xBar i - xStar‖ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hβ_pos.le
          have h2 : (1 - β i) * ‖xBar i - xStar‖ ≤
              (1 - β i) * max ‖x₀ - xStar‖ ‖xBar i - xStar‖ :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_pos.mpr hβ_lt).le
          linarith
        have hsq_max : ‖yBar i - xStar‖ ^ 2 ≤ max (‖x₀ - xStar‖ ^ 2) (‖xBar i - xStar‖ ^ 2) := by
          rcases le_total ‖x₀ - xStar‖ ‖xBar i - xStar‖ with hle | hle
          · rw [max_eq_right hle] at hmax
            exact (pow_le_pow_left₀ (norm_nonneg _) (hy_dist.trans hmax) 2).trans
              (le_max_right _ _)
          · rw [max_eq_left hle] at hmax
            exact (pow_le_pow_left₀ (norm_nonneg _) (hy_dist.trans hmax) 2).trans
              (le_max_left _ _)
        have h1 : ‖x₀ - xStar‖ ^ 2 ≤ Real.exp S * ‖x₀ - xStar‖ ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) hexp_ge
        exact hsq_max.trans (max_le h1 ih)
      have hx_step :
          ‖xBar (i + 1) - xStar‖ ^ 2 ≤ (1 + L ^ 2 * η i ^ 2) * ‖yBar i - xStar‖ ^ 2 := by
        have hsplit : xBar (i + 1) - xStar = (yBar i - xStar) - η i • G (yBar i) := by
          dsimp only [xBar, yBar]
          rw [simplifiedGomaX_succ]
          abel
        rw [hsplit, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right]
        have hmono_y : 0 ≤ ⟪G (yBar i), yBar i - xStar⟫_ℝ := by
          have h := hmono (yBar i) xStar
          rwa [hxStar, sub_zero] at h
        have hη_nonneg : 0 ≤ η i := by dsimp only [η]; positivity
        have hcross : 0 ≤ η i * ⟪yBar i - xStar, G (yBar i)⟫_ℝ := by
          rw [real_inner_comm]
          exact mul_nonneg hη_nonneg hmono_y
        have hGy : ‖G (yBar i)‖ ^ 2 ≤ L ^ 2 * ‖yBar i - xStar‖ ^ 2 := by
          have h := hLip (yBar i) xStar
          rw [hxStar, sub_zero] at h
          calc ‖G (yBar i)‖ ^ 2 ≤ (L * ‖yBar i - xStar‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h 2
            _ = L ^ 2 * ‖yBar i - xStar‖ ^ 2 := by ring
        nlinarith [sq_nonneg (η i)]
      have hexp_step : 1 + L ^ 2 * η i ^ 2 ≤ Real.exp (L ^ 2 * η i ^ 2) := by
        linarith [Real.add_one_le_exp (L ^ 2 * η i ^ 2)]
      calc ‖xBar (i + 1) - xStar‖ ^ 2
          ≤ (1 + L ^ 2 * η i ^ 2) * ‖yBar i - xStar‖ ^ 2 := hx_step
        _ ≤ Real.exp (L ^ 2 * η i ^ 2) * (Real.exp S * ‖x₀ - xStar‖ ^ 2) :=
            mul_le_mul hexp_step hy_sq (sq_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (S + L ^ 2 * η i ^ 2) * ‖x₀ - xStar‖ ^ 2 := by
            rw [Real.exp_add]; ring
        _ = Real.exp (∑ m ∈ Finset.range (i + 1), L ^ 2 * η m ^ 2) * ‖x₀ - xStar‖ ^ 2 := by
            rw [Finset.sum_range_succ]
  have hx_bound : ‖xBar k - xStar‖ ≤ Real.exp 1 * ‖x₀ - xStar‖ := by
    have hsum : ∑ i ∈ Finset.range k, L ^ 2 * η i ^ 2 ≤ 2 :=
      (Finset.sum_le_sum fun i _ ↦ hLη_bound i).trans (telescoping_inv_three_halves_sum k)
    have hsq : ‖xBar k - xStar‖ ^ 2 ≤ (Real.exp 1 * ‖x₀ - xStar‖) ^ 2 := by
      have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        have h11 : (2 : ℝ) = 1 + 1 := by norm_num
        rw [h11, Real.exp_add, sq]
      calc ‖xBar k - xStar‖ ^ 2
          ≤ Real.exp (∑ i ∈ Finset.range k, L ^ 2 * η i ^ 2) * ‖x₀ - xStar‖ ^ 2 := hx_sq_ind k
        _ ≤ Real.exp 2 * ‖x₀ - xStar‖ ^ 2 := by gcongr
        _ = (Real.exp 1 * ‖x₀ - xStar‖) ^ 2 := by rw [hexp2]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
  have hy_bound : ‖yBar k - xStar‖ ≤ Real.exp 1 * ‖x₀ - xStar‖ := by
    have hβ_pos : 0 < β k := by dsimp only [β]; positivity
    have hβ_lt : β k < 1 := by dsimp only [β]; rw [div_lt_one (by positivity)]; linarith
    have hsplit : yBar k - xStar = β k • (x₀ - xStar) + (1 - β k) • (xBar k - xStar) := by
      dsimp only [yBar]
      rw [simplifiedGomaY_def]
      module
    have h1 : ‖yBar k - xStar‖ ≤ β k * ‖x₀ - xStar‖ + (1 - β k) * ‖xBar k - xStar‖ := by
      rw [hsplit]
      calc ‖β k • (x₀ - xStar) + (1 - β k) • (xBar k - xStar)‖
          ≤ ‖β k • (x₀ - xStar)‖ + ‖(1 - β k) • (xBar k - xStar)‖ := norm_add_le _ _
        _ = β k * ‖x₀ - xStar‖ + (1 - β k) * ‖xBar k - xStar‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos hβ_pos, abs_of_pos (sub_pos.mpr hβ_lt)]
    have hexp_ge : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h0_le : ‖x₀ - xStar‖ ≤ Real.exp 1 * ‖x₀ - xStar‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hexp_ge
    calc ‖yBar k - xStar‖
        ≤ β k * ‖x₀ - xStar‖ + (1 - β k) * ‖xBar k - xStar‖ := h1
      _ ≤ β k * (Real.exp 1 * ‖x₀ - xStar‖) +
            (1 - β k) * (Real.exp 1 * ‖x₀ - xStar‖) := by gcongr
      _ = Real.exp 1 * ‖x₀ - xStar‖ := by ring
  have hyx_bound : ‖yBar k - xBar k‖ ≤ (1 + Real.exp 1) * β k * ‖x₀ - xStar‖ := by
    have hβ_pos : 0 < β k := by dsimp only [β]; positivity
    have hsplit : yBar k - xBar k = β k • ((x₀ - xStar) - (xBar k - xStar)) := by
      dsimp only [yBar]
      rw [simplifiedGomaY_def]
      module
    rw [hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos hβ_pos]
    have htri : ‖(x₀ - xStar) - (xBar k - xStar)‖ ≤ ‖x₀ - xStar‖ + ‖xBar k - xStar‖ :=
      norm_sub_le _ _
    nlinarith
  exact ⟨hx_bound, hy_bound, hyx_bound⟩

/-- **Query-iterate residual bound for the deterministic reference trajectory**:
For monotone $L$-Lipschitz $G$ with $G(x^\star) = 0$, $\beta_k = \frac{1}{k+2}$,
$\eta_k = \frac{1}{L\sqrt{\kappa}(k+2)^{3/4}}$, and $\kappa \ge 1$, for all $k \ge 0$,
$$\|G(\bar{y}_k)\|^2 \le \frac{94\,L^2 \kappa\,\|x_0 - x^\star\|^2}{\sqrt{k + 1}}.$$ -/
theorem simplifiedGoma_ref_y_bound {G : E → E} {L κ : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hκ : 1 ≤ κ) (x₀ xStar : E) (hxStar : G xStar = 0) (k : ℕ) :
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℕ → ℝ := fun j ↦ 1 / (L * Real.sqrt κ * ((j : ℝ) + 2) ^ ((3 : ℝ) / 4))
    let yBar := simplifiedGomaY G x₀ β η
    ‖G (yBar k)‖ ^ 2 ≤ 94 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt ((k : ℝ) + 1) := by
  intro β η yBar
  cases k with
  | zero =>
    have hy0 : yBar 0 = x₀ := by
      dsimp only [yBar]
      rw [simplifiedGomaY_def, simplifiedGomaX_zero]
      have hβ0 : β 0 = 1 / 2 := by dsimp only [β]; norm_num
      rw [hβ0]
      module
    rw [hy0]
    have hGx0 : ‖G x₀‖ ^ 2 ≤ L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have h := hLip x₀ xStar
      rw [hxStar, sub_zero] at h
      calc ‖G x₀‖ ^ 2 ≤ (L * ‖x₀ - xStar‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, div_one]
    have h1 : L ^ 2 * ‖x₀ - xStar‖ ^ 2 ≤ 94 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 := by
      have h94 : 1 ≤ 94 * κ := by linarith
      calc L ^ 2 * ‖x₀ - xStar‖ ^ 2
          = 1 * (L ^ 2 * ‖x₀ - xStar‖ ^ 2) := (one_mul _).symm
        _ ≤ (94 * κ) * (L ^ 2 * ‖x₀ - xStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h94 (by positivity)
        _ = 94 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 := by ring
    exact hGx0.trans h1
  | succ m =>
    let xBar := simplifiedGomaX G x₀ β η
    have hx_bound := simplifiedGoma_ref_x_bound hmono hLip hL hκ x₀ xStar hxStar
      (by omega : 1 ≤ m + 1)
    have hyx_bound := (simplifiedGoma_ref_iterates_bounded hmono hLip hL hκ x₀ xStar hxStar
      (m + 1)).2.2
    have hsplit : ‖G (yBar (m + 1))‖ ^ 2 ≤
        2 * ‖G (xBar (m + 1))‖ ^ 2 + 2 * L ^ 2 * ‖yBar (m + 1) - xBar (m + 1)‖ ^ 2 := by
      have h0 : G (yBar (m + 1)) = G (xBar (m + 1)) + (G (yBar (m + 1)) - G (xBar (m + 1))) := by
        abel
      have h1 := norm_add_sq_le_two_mul_sq (G (xBar (m + 1)))
        (G (yBar (m + 1)) - G (xBar (m + 1)))
      rw [← h0] at h1
      have h2 : ‖G (yBar (m + 1)) - G (xBar (m + 1))‖ ^ 2 ≤
          L ^ 2 * ‖yBar (m + 1) - xBar (m + 1)‖ ^ 2 := by
        calc ‖G (yBar (m + 1)) - G (xBar (m + 1))‖ ^ 2
            ≤ (L * ‖yBar (m + 1) - xBar (m + 1)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hLip (yBar (m + 1)) (xBar (m + 1))) 2
          _ = L ^ 2 * ‖yBar (m + 1) - xBar (m + 1)‖ ^ 2 := by ring
      linarith
    have hyx_sq : 2 * L ^ 2 * ‖yBar (m + 1) - xBar (m + 1)‖ ^ 2 ≤
        2 * (1 + Real.exp 1) ^ 2 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 /
          Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by
      have hsq : ‖yBar (m + 1) - xBar (m + 1)‖ ^ 2 ≤
          ((1 + Real.exp 1) * β (m + 1) * ‖x₀ - xStar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hyx_bound 2
      have hβ_sq : β (m + 1) ^ 2 ≤ 1 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by
        dsimp only [β]
        set k' : ℝ := ((m + 1 : ℕ) : ℝ)
        have hm : 0 ≤ k' := Nat.cast_nonneg (m + 1)
        have hpos : 0 < Real.sqrt (k' + 1) := by positivity
        have hle1 : k' + 1 ≤ (k' + 2) ^ 2 := by nlinarith
        have hle2 : 1 ≤ (k' + 2) ^ 2 := by nlinarith
        have hle : Real.sqrt (k' + 1) ≤ (k' + 2) ^ 2 := by
          have hsq4 : k' + 1 ≤ ((k' + 2) ^ 2) ^ 2 := by nlinarith
          calc Real.sqrt (k' + 1)
              ≤ Real.sqrt (((k' + 2) ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq4
            _ = (k' + 2) ^ 2 := Real.sqrt_sq (by positivity)
        rw [one_div, inv_pow, one_div]
        exact inv_anti₀ hpos hle
      have h1 : 2 * L ^ 2 * ‖yBar (m + 1) - xBar (m + 1)‖ ^ 2 ≤
          2 * (1 + Real.exp 1) ^ 2 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * β (m + 1) ^ 2 := by
        calc 2 * L ^ 2 * ‖yBar (m + 1) - xBar (m + 1)‖ ^ 2
            ≤ 2 * L ^ 2 * ((1 + Real.exp 1) * β (m + 1) * ‖x₀ - xStar‖) ^ 2 := by gcongr
          _ = 2 * (1 + Real.exp 1) ^ 2 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * β (m + 1) ^ 2 := by ring
      have h2 : 2 * (1 + Real.exp 1) ^ 2 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * β (m + 1) ^ 2 ≤
          2 * (1 + Real.exp 1) ^ 2 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 *
            (1 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hβ_sq (by positivity)
      have h3 : 2 * (1 + Real.exp 1) ^ 2 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 *
            (1 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) ≤
          2 * (1 + Real.exp 1) ^ 2 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 /
            Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by
        have hk1 : 1 ≤ κ := hκ
        rw [mul_one_div, div_le_div_iff_of_pos_right (by positivity)]
        calc 2 * (1 + Real.exp 1) ^ 2 * L ^ 2 * ‖x₀ - xStar‖ ^ 2
            = (2 * (1 + Real.exp 1) ^ 2 * L ^ 2 * ‖x₀ - xStar‖ ^ 2) * 1 := (mul_one _).symm
          _ ≤ (2 * (1 + Real.exp 1) ^ 2 * L ^ 2 * ‖x₀ - xStar‖ ^ 2) * κ :=
              mul_le_mul_of_nonneg_left hk1 (by positivity)
          _ = 2 * (1 + Real.exp 1) ^ 2 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 := by ring
      exact h1.trans (h2.trans h3)
    have hexp_const : 66 + 2 * (1 + Real.exp 1) ^ 2 ≤ 94 := by
      have hexp_lt := Real.exp_one_lt_d9
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith
    have hsum : 2 * ‖G (xBar (m + 1))‖ ^ 2 + 2 * L ^ 2 * ‖yBar (m + 1) - xBar (m + 1)‖ ^ 2 ≤
        (66 + 2 * (1 + Real.exp 1) ^ 2) * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 /
          Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by
      have hx2 : 2 * ‖G (xBar (m + 1))‖ ^ 2 ≤
          66 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by
        calc 2 * ‖G (xBar (m + 1))‖ ^ 2
            ≤ 2 * (33 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) := by
                gcongr
          _ = 66 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by ring
      have hid : 66 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) +
            2 * (1 + Real.exp 1) ^ 2 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 /
              Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) =
          (66 + 2 * (1 + Real.exp 1) ^ 2) * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 /
            Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by
        ring
      linarith
    have hfinal : (66 + 2 * (1 + Real.exp 1) ^ 2) * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 /
          Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) ≤
        94 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by
      gcongr
    exact hsplit.trans (hsum.trans hfinal)

/-- **Combined residual bounds for the deterministic reference trajectory**:
For monotone $L$-Lipschitz $G$ with $G(x^\star) = 0$, $\beta_k = \frac{1}{k+2}$,
$\eta_k = \frac{1}{L\sqrt{\kappa}(k+2)^{3/4}}$, and $\kappa \ge 1$, both
`\|G(xBar N)\|^2 ≤ 33 L^2 \kappa \|x_0 - x^\star\|^2 / \sqrt{N + 1}` (`N ≥ 1`) and
`\|G(yBar k)\|^2 ≤ 94 L^2 \kappa \|x_0 - x^\star\|^2 / \sqrt{k + 1}` (`k ≥ 0`) hold. -/
theorem simplifiedGoma_det_reference_bounds {G : E → E} {L κ : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hκ : 1 ≤ κ) (x₀ xStar : E) (hxStar : G xStar = 0) :
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℕ → ℝ := fun j ↦ 1 / (L * Real.sqrt κ * ((j : ℝ) + 2) ^ ((3 : ℝ) / 4))
    let xBar := simplifiedGomaX G x₀ β η
    let yBar := simplifiedGomaY G x₀ β η
    (∀ N : ℕ, 1 ≤ N →
      ‖G (xBar N)‖ ^ 2 ≤ 33 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt ((N : ℝ) + 1)) ∧
    (∀ k : ℕ,
      ‖G (yBar k)‖ ^ 2 ≤ 94 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt ((k : ℝ) + 1)) :=
  ⟨fun _ hN ↦ simplifiedGoma_ref_x_bound hmono hLip hL hκ x₀ xStar hxStar hN,
   fun k ↦ simplifiedGoma_ref_y_bound hmono hLip hL hκ x₀ xStar hxStar k⟩

end DeterministicReference

end Papers.arxiv_2606_21528
