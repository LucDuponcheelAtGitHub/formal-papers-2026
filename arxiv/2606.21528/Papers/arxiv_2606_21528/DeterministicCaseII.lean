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

/-!
# Deterministic Generalized Optimistic Method with Anchoring (GOMA): Case II

Formalization of Case II ($\eta_k = (1 - \beta_k)\gamma_\ast$, larger exploration step schedule)
of the Generalized Optimistic Method with Anchoring (GOMA) from Sohrabi, You, Lacoste-Julien,
Gorbunov, and Gidel (`arXiv:2606.21528v2`).

## Main declarations

- `Papers.arxiv_2606_21528.gomaSquareCond1`, `Papers.arxiv_2606_21528.gomaSquareCond2`,
  `Papers.arxiv_2606_21528.gomaSquareCond3`,
  `Papers.arxiv_2606_21528.gomaSquareResidualCoeff`: step-size conditions and residual
  coefficient for Case II.
- `Papers.arxiv_2606_21528.potential_decrease_gamma_of_conds`,
  `Papers.arxiv_2606_21528.gomaSquare_conds_and_nonneg_of_const_step`: one-step potential
  decrease for general and constant exploration step schedules.
- `Papers.arxiv_2606_21528.gomaSquare_last_iterate_bound`,
  `Papers.arxiv_2606_21528.gomaSquare_last_iterate_edge_bound`,
  `Papers.arxiv_2606_21528.tendsto_gomaSquare_bound_edge`: $\mathcal{O}(1/k^2)$ last-iterate
  squared residual bound and largest admissible step specialization.

## Source correspondence

Anchored to the compiled LaTeX source of `arXiv:2606.21528v2`:

- Lemma 2 (`\label{lemma:potential_gamma}`, Appendix A.3 `\label{appx:potential_gamma}`).
- Theorem 2 (`\label{thm:main_gamma}`,
  Appendix A.4 `\label{appx:main_gamma}`).

## Formalization Notes

None in Section 4 Case II.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2606_21528

/-! ### Case II: Larger Exploration Step Schedule ($\eta_k = (1 - \beta_k)\gamma_k$) -/

section CaseII

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First step-size condition for Case II GOMA:
`γ (k + 1) ≤ (β (k + 1) / (2 * M * β k * γ k)) * ((1 - β k) ^ 2 / (1 - β (k + 1)))`. -/
def gomaSquareCond1 (M : ℝ) (β γ : ℕ → ℝ) (k : ℕ) : Prop :=
  γ (k + 1) ≤ (β (k + 1) / (2 * M * β k * γ k)) * ((1 - β k) ^ 2 / (1 - β (k + 1)))

/-- Second step-size condition for Case II GOMA:
`0 ≤ 1 - 2 * M * γ k ^ 2 - M * β k ^ 2 * γ k ^ 2`. -/
def gomaSquareCond2 (M : ℝ) (β γ : ℕ → ℝ) (k : ℕ) : Prop :=
  0 ≤ 1 - 2 * M * γ k ^ 2 - M * β k ^ 2 * γ k ^ 2

/-- Third step-size condition for Case II GOMA:
`γ (k + 1) / γ k ≤ (β (k + 1) / (2 * β k * (1 - β (k + 1)))) *`
`((4 * M * γ k ^ 2 + β k ^ 4 - 2 * β k ^ 3 + 3 * β k ^ 2 - 2) /`
`(M * (β k ^ 2 + 2) * γ k ^ 2 - 1))`. -/
def gomaSquareCond3 (M : ℝ) (β γ : ℕ → ℝ) (k : ℕ) : Prop :=
  γ (k + 1) / γ k ≤ (β (k + 1) / (2 * β k * (1 - β (k + 1)))) *
    ((4 * M * γ k ^ 2 + β k ^ 4 - 2 * β k ^ 3 + 3 * β k ^ 2 - 2) /
      (M * (β k ^ 2 + 2) * γ k ^ 2 - 1))

/-- One-step potential residual coefficient $\widetilde{c}_{k+1}$ for Case II GOMA. -/
noncomputable def gomaSquareResidualCoeff (θ M : ℝ) (γ a c : ℕ → ℝ) (k : ℕ) : ℝ :=
  a k * θ / (2 * M * γ k ^ 2) - c (k + 1)

/-- **One-step potential decrease for Case II GOMA (general condition form)**:
For monotone $L$-Lipschitz $G$ (`L > 0`) and Case II updates `η k = (1 - β k) * γ k`, if
`M = 2 * L ^ 2 * (1 + θ)` (`θ ≥ 0`) and `γ` satisfies `gomaSquareCond1`, `gomaSquareCond2`, and
`gomaSquareCond3` at step `k`, then
`V k - V (k + 1) ≥ gomaSquareResidualCoeff θ M γ a c k * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2`. -/
theorem potential_decrease_gamma_of_conds {G : E → E} {L θ M : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hθ : 0 ≤ θ) (hM : M = 2 * L ^ 2 * (1 + θ))
    {x₀ : E} {β γ a b c : ℕ → ℝ} (k : ℕ)
    (hβ_pos : 0 < β k) (hβ_lt : β k < 1)
    (hβ_succ_pos : 0 < β (k + 1)) (hβ_succ_lt : β (k + 1) < 1)
    (hγ_pos : 0 < γ k) (hγ_succ : 0 < γ (k + 1)) (hbk : 0 < b k)
    (hb_succ : b (k + 1) = b k / (1 - β k))
    (ha_k : a k = b k * ((1 - β k) * γ k) / (2 * β k))
    (ha_succ : a (k + 1) = b (k + 1) * ((1 - β (k + 1)) * γ (k + 1)) / (2 * β (k + 1)))
    (hc_k : c k = a k)
    (hc1 : gomaSquareCond1 M β γ k)
    (hc2 : gomaSquareCond2 M β γ k)
    (hc3 : gomaSquareCond3 M β γ k) :
    let η : ℕ → ℝ := fun j ↦ (1 - β j) * γ j
    let x := gomaX G x₀ β γ η
    let y := gomaY G x₀ β γ η
    let yPrev := gomaYPrev G x₀ β γ η
    gomaPotential G L x₀ a b c x yPrev k - gomaPotential G L x₀ a b c x yPrev (k + 1) ≥
      gomaSquareResidualCoeff θ M γ a c k * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by
  intro η x y yPrev
  have h1mβ : 0 < 1 - β k := sub_pos.mpr hβ_lt
  have h1mβ_succ : 0 < 1 - β (k + 1) := sub_pos.mpr hβ_succ_lt
  have hM_pos : 0 < M := by rw [hM]; positivity
  have hak_pos : 0 < a k := by rw [ha_k]; positivity
  -- Step 1: Monotonicity cross bound (eq:inter-v_diff_alt)
  have hx_succ : x (k + 1) = β k • x₀ + (1 - β k) • x k - η k • G (y k) :=
    gomaX_succ G x₀ β γ η k
  have hmono_cross := goma_monotone_cross_bound hmono hβ_pos hβ_lt hbk.le hx_succ hb_succ
  -- Step 2: Difference x_{k+1} - y_k (eq:h3_alt) and Lipschitz bound (eq:h4_alt_restate)
  have hxy_diff : x (k + 1) - y k =
      -γ k • ((1 - β k) • G (y k) - G (yPrev k)) := by
    dsimp only [x, y, yPrev]
    rw [gomaX_succ, gomaY_def]
    have hηk : η k = γ k * (1 - β k) := by dsimp only [η]; ring
    rw [hηk, mul_smul, neg_smul, smul_sub]
    abel
  have hLip_step : ‖G (x (k + 1)) - G (y k)‖ ^ 2 + θ * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 ≤
      (1 + θ) * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by
    have hsq : ‖G (x (k + 1)) - G (y k)‖ ^ 2 ≤ L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by
      calc ‖G (x (k + 1)) - G (y k)‖ ^ 2
          ≤ (L * ‖x (k + 1) - y k‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hLip (x (k + 1)) (y k)) 2
        _ = L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by ring
    linarith
  have hnorm_xy : ‖x (k + 1) - y k‖ ^ 2 =
      γ k ^ 2 * ‖(G (y k) - G (yPrev k)) - β k • G (y k)‖ ^ 2 := by
    rw [hxy_diff, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hvec : (1 - β k) • G (y k) - G (yPrev k) =
        (G (y k) - G (yPrev k)) - β k • G (y k) := by
      module
    rw [hvec]
  have hsplit_gy : ‖(G (y k) - G (yPrev k)) - β k • G (y k)‖ ^ 2 ≤
      2 * ‖G (y k) - G (yPrev k)‖ ^ 2 + 2 * β k ^ 2 * ‖G (y k)‖ ^ 2 := by
    have h := norm_sub_sq_le_two_mul_sq (G (y k) - G (yPrev k)) (β k • G (y k))
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
    linarith
  have hgy_diff : ‖G (y k) - G (yPrev k)‖ ^ 2 ≤
      2 * (‖G (x k)‖ ^ 2 - 2 * ⟪G (x k), G (y k)⟫_ℝ + ‖G (y k)‖ ^ 2) +
        2 * L ^ 2 * ‖x k - yPrev k‖ ^ 2 := by
    have h0 : G (y k) - G (yPrev k) = (G (x k) - G (yPrev k)) - (G (x k) - G (y k)) := by abel
    have h1 := norm_sub_sq_le_two_mul_sq (G (x k) - G (yPrev k)) (G (x k) - G (y k))
    rw [← h0] at h1
    have h2 : ‖G (x k) - G (yPrev k)‖ ^ 2 ≤ L ^ 2 * ‖x k - yPrev k‖ ^ 2 := by
      calc ‖G (x k) - G (yPrev k)‖ ^ 2
          ≤ (L * ‖x k - yPrev k‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hLip (x k) (yPrev k)) 2
        _ = L ^ 2 * ‖x k - yPrev k‖ ^ 2 := by ring
    rw [norm_sub_sq_real (G (x k)) (G (y k))] at h1
    linarith
  have hquad_raw : ‖G (x (k + 1)) - G (y k)‖ ^ 2 + θ * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 ≤
      2 * M * γ k ^ 2 * (‖G (x k)‖ ^ 2 - 2 * ⟪G (x k), G (y k)⟫_ℝ + ‖G (y k)‖ ^ 2) +
        2 * L ^ 2 * M * γ k ^ 2 * ‖x k - yPrev k‖ ^ 2 +
        M * γ k ^ 2 * β k ^ 2 * ‖G (y k)‖ ^ 2 := by
    have hnonneg : 0 ≤ (1 + θ) * L ^ 2 * γ k ^ 2 := by positivity
    calc ‖G (x (k + 1)) - G (y k)‖ ^ 2 + θ * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2
        ≤ (1 + θ) * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := hLip_step
      _ = (1 + θ) * L ^ 2 * γ k ^ 2 * ‖(G (y k) - G (yPrev k)) - β k • G (y k)‖ ^ 2 := by
          rw [hnorm_xy]; ring
      _ ≤ (1 + θ) * L ^ 2 * γ k ^ 2 *
            (2 * ‖G (y k) - G (yPrev k)‖ ^ 2 + 2 * β k ^ 2 * ‖G (y k)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsplit_gy hnonneg
      _ ≤ (1 + θ) * L ^ 2 * γ k ^ 2 *
            (2 * (2 * (‖G (x k)‖ ^ 2 - 2 * ⟪G (x k), G (y k)⟫_ℝ + ‖G (y k)‖ ^ 2) +
              2 * L ^ 2 * ‖x k - yPrev k‖ ^ 2) + 2 * β k ^ 2 * ‖G (y k)‖ ^ 2) := by
          gcongr
      _ = _ := by rw [hM]; ring
  rw [norm_sub_sq_real] at hquad_raw
  -- Step 3: Scale by α := a k / (2 * M * γ k ^ 2)
  set den := 2 * M * γ k ^ 2
  have hden_pos : 0 < den := by positivity
  set α := a k / den
  have hα_pos : 0 < α := div_pos hak_pos hden_pos
  have hquad_scaled : 0 ≤ α * (
      -‖G (x (k + 1))‖ ^ 2 +
        2 * (1 - 2 * M * γ k ^ 2) * ⟪G (x (k + 1)), G (y k)⟫_ℝ +
        2 * M * γ k ^ 2 * ‖G (x k)‖ ^ 2 +
        4 * M * γ k ^ 2 * ⟪G (x (k + 1)) - G (x k), G (y k)⟫_ℝ -
        (1 - 2 * M * γ k ^ 2 - M * γ k ^ 2 * β k ^ 2) * ‖G (y k)‖ ^ 2 -
        θ * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 +
        2 * L ^ 2 * M * γ k ^ 2 * ‖x k - yPrev k‖ ^ 2) := by
    refine mul_nonneg hα_pos.le ?_
    rw [inner_sub_left]
    linarith
  -- Step 4: Verify PSD of S_k
  set s11 := a k / den - a (k + 1)
  set s12 := -(a k * (1 - 2 * M * γ k ^ 2)) / den + b (k + 1) * η k / 2
  set s22 := a k / den * (1 - 2 * M * γ k ^ 2 - M * γ k ^ 2 * β k ^ 2)
  have hs11 : 0 ≤ s11 := by
    dsimp only [s11, den]
    rw [ha_k, ha_succ, hb_succ]
    rw [gomaSquareCond1] at hc1
    have hdiff : b k * ((1 - β k) * γ k) / (2 * β k) / (2 * M * γ k ^ 2) -
        b k / (1 - β k) * ((1 - β (k + 1)) * γ (k + 1)) / (2 * β (k + 1)) =
        (b k * (1 - β (k + 1)) / (2 * β (k + 1) * (1 - β k))) *
          ((β (k + 1) / (2 * M * β k * γ k)) * ((1 - β k) ^ 2 / (1 - β (k + 1))) -
            γ (k + 1)) := by
      field_simp
    rw [hdiff]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hc1)
  have hs22 : 0 ≤ s22 := by
    dsimp only [s22]
    rw [gomaSquareCond2] at hc2
    have hcomm : 1 - 2 * M * γ k ^ 2 - M * γ k ^ 2 * β k ^ 2 =
        1 - 2 * M * γ k ^ 2 - M * β k ^ 2 * γ k ^ 2 := by ring
    rw [hcomm]
    exact mul_nonneg (div_nonneg hak_pos.le hden_pos.le) hc2
  have hsdet : s12 ^ 2 ≤ s11 * s22 := by
    set D := 1 - 2 * M * γ k ^ 2 - M * β k ^ 2 * γ k ^ 2
    have hD_pos : 0 < D := by
      rcases eq_or_lt_of_le hc2 with hD0 | hDpos
      · have hden0 : M * (β k ^ 2 + 2) * γ k ^ 2 - 1 = 0 := by linarith
        rw [gomaSquareCond3, hden0, div_zero, mul_zero] at hc3
        have hpos : 0 < γ (k + 1) / γ k := div_pos hγ_succ hγ_pos
        linarith
      · exact hDpos
    have hs11_eq : s11 =
        (b k * (1 - β k) / (4 * M * β k * γ k)) *
          (1 - (2 * M * β k * (1 - β (k + 1)) * γ k / (β (k + 1) * (1 - β k) ^ 2)) *
            γ (k + 1)) := by
      dsimp only [s11, den]
      rw [ha_k, ha_succ, hb_succ]
      field_simp
      ring
    have hs12_eq : s12 =
        -(b k / (4 * M * β k * γ k)) *
          ((1 - β k) - 2 * M * γ k ^ 2) := by
      dsimp only [s12, den, η]
      rw [ha_k, hb_succ]
      field_simp
      ring
    have hs22_eq : s22 = (b k * (1 - β k) / (4 * M * β k * γ k)) * D := by
      dsimp only [s22, D, den]
      rw [ha_k]
      field_simp
      ring
    rw [hs11_eq, hs12_eq, hs22_eq]
    set Q := b k / (4 * M * β k * γ k)
    have hQ_pos : 0 < Q := by positivity
    have hdenom_negD : M * (β k ^ 2 + 2) * γ k ^ 2 - 1 = -D := by dsimp only [D]; ring
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have h1mβ_ne : 1 - β k ≠ 0 := h1mβ.ne'
    have hdet_factor :
        (Q * (1 - β k)) * (1 - (2 * M * β k * (1 - β (k + 1)) * γ k /
            (β (k + 1) * (1 - β k) ^ 2)) * γ (k + 1)) * ((Q * (1 - β k)) * D) -
          (-Q * ((1 - β k) - 2 * M * γ k ^ 2)) ^ 2 =
        Q ^ 2 * D * (2 * M * β k * (1 - β (k + 1)) * γ k ^ 2 / β (k + 1)) *
          ((β (k + 1) / (2 * β k * (1 - β (k + 1)))) *
            ((4 * M * γ k ^ 2 + β k ^ 4 - 2 * β k ^ 3 + 3 * β k ^ 2 - 2) /
              (M * (β k ^ 2 + 2) * γ k ^ 2 - 1)) - γ (k + 1) / γ k) := by
      rw [hdenom_negD]
      field_simp
      ring
    have hge : 0 ≤ Q ^ 2 * D * (2 * M * β k * (1 - β (k + 1)) * γ k ^ 2 / β (k + 1)) *
        ((β (k + 1) / (2 * β k * (1 - β (k + 1)))) *
          ((4 * M * γ k ^ 2 + β k ^ 4 - 2 * β k ^ 3 + 3 * β k ^ 2 - 2) /
            (M * (β k ^ 2 + 2) * γ k ^ 2 - 1)) - γ (k + 1) / γ k) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hc3)
    have hQ_mul : b k * (1 - β k) / (4 * M * β k * γ k) = Q * (1 - β k) := by
      dsimp only [Q]
      ring
    rw [hQ_mul]
    linarith
  have hquad_form := inner_quadratic_nonneg hs11 hs22 hsdet (G (x (k + 1))) (G (y k))
  -- Step 5: Combine everything into V_k - V_{k+1}
  have hyPrev_succ : yPrev (k + 1) = y k := gomaYPrev_succ G x₀ β γ η k
  have hα_mul : α * (-‖G (x (k + 1))‖ ^ 2 +
        2 * (1 - 2 * M * γ k ^ 2) * ⟪G (x (k + 1)), G (y k)⟫_ℝ +
        2 * M * γ k ^ 2 * ‖G (x k)‖ ^ 2 +
        4 * M * γ k ^ 2 * ⟪G (x (k + 1)) - G (x k), G (y k)⟫_ℝ -
        (1 - 2 * M * γ k ^ 2 - M * γ k ^ 2 * β k ^ 2) * ‖G (y k)‖ ^ 2 -
        θ * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 +
        2 * L ^ 2 * M * γ k ^ 2 * ‖x k - yPrev k‖ ^ 2) =
      -α * ‖G (x (k + 1))‖ ^ 2 +
        2 * α * (1 - 2 * M * γ k ^ 2) * ⟪G (x (k + 1)), G (y k)⟫_ℝ +
        a k * ‖G (x k)‖ ^ 2 +
        (b k * η k / β k) * ⟪G (x (k + 1)) - G (x k), G (y k)⟫_ℝ -
        s22 * ‖G (y k)‖ ^ 2 -
        (a k * θ / den) * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 +
        a k * L ^ 2 * ‖x k - yPrev k‖ ^ 2 := by
    dsimp only [α, s22, den, η]
    rw [ha_k]
    field_simp
    ring
  have hs12_mul : 2 * s12 * ⟪G (x (k + 1)), G (y k)⟫_ℝ +
      2 * α * (1 - 2 * M * γ k ^ 2) * ⟪G (x (k + 1)), G (y k)⟫_ℝ =
      b (k + 1) * η k * ⟪G (x (k + 1)), G (y k)⟫_ℝ := by
    dsimp only [s12, α, den]
    field_simp
    ring
  have hs11_mul : s11 * ‖G (x (k + 1))‖ ^ 2 - α * ‖G (x (k + 1))‖ ^ 2 =
      -a (k + 1) * ‖G (x (k + 1))‖ ^ 2 := by
    dsimp only [s11, α]
    ring
  simp only [gomaPotential_def, gomaSquareResidualCoeff, hyPrev_succ]
  rw [hc_k]
  change a k * ‖G (x k)‖ ^ 2 + b k * ⟪G (x k), x k - x₀⟫_ℝ + a k * L ^ 2 * ‖x k - yPrev k‖ ^ 2 -
      (a (k + 1) * ‖G (x (k + 1))‖ ^ 2 + b (k + 1) * ⟪G (x (k + 1)), x (k + 1) - x₀⟫_ℝ +
        c (k + 1) * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2) ≥
    (a k * θ / den - c (k + 1)) * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2
  linarith

/-- **Constant step-size verification for Case II GOMA**:
For `θ = 2`, `M = 6 * L ^ 2`, `β_k = 2 / (k + 6)`, `b_k = b₀ * (k + 4) * (k + 5) / 20`,
`a_k = c_k = b₀ * γ * (k + 4) ^ 2 * (k + 5) / 80`, and constant exploration step
`0 < γ ≤ (1 / (3 * L)) * √(5 / 26)` (`0 < L`, `0 < b₀`), all three step-size conditions and
`0 ≤ gomaSquareResidualCoeff` hold for every `k : ℕ`, so the potential is non-increasing
(`V (k + 1) ≤ V k`). -/
theorem gomaSquare_conds_and_nonneg_of_const_step {G : E → E} {L γ b₀ : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_le : γ ≤ (1 / (3 * L)) * Real.sqrt (5 / 26))
    (hb₀ : 0 < b₀) (x₀ : E) (k : ℕ) :
    let β : ℕ → ℝ := fun j ↦ 2 / ((j : ℝ) + 6)
    let γSeq : ℕ → ℝ := fun _ ↦ γ
    let ηSeq : ℕ → ℝ := fun j ↦ (1 - β j) * γSeq j
    let M : ℝ := 6 * L ^ 2
    let b : ℕ → ℝ := fun j ↦ b₀ * ((j : ℝ) + 4) * ((j : ℝ) + 5) / 20
    let a : ℕ → ℝ := fun j ↦ b₀ * γ * ((j : ℝ) + 4) ^ 2 * ((j : ℝ) + 5) / 80
    let x := gomaX G x₀ β γSeq ηSeq
    let yPrev := gomaYPrev G x₀ β γSeq ηSeq
    gomaSquareCond1 M β γSeq k ∧
      gomaSquareCond2 M β γSeq k ∧
      gomaSquareCond3 M β γSeq k ∧
      0 ≤ gomaSquareResidualCoeff 2 M γSeq a a k ∧
      gomaPotential G L x₀ a b a x yPrev (k + 1) ≤
        gomaPotential G L x₀ a b a x yPrev k := by
  intro β γSeq ηSeq M b a x yPrev
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1mβk : 1 - 2 / ((k : ℝ) + 6) = ((k : ℝ) + 4) / ((k : ℝ) + 6) := by
    field_simp; ring
  have hβk1 : (2 : ℝ) / (((k + 1 : ℕ) : ℝ) + 6) = 2 / ((k : ℝ) + 7) := by
    push_cast; ring
  have h1mβk1 : 1 - (2 : ℝ) / ((k : ℝ) + 7) = ((k : ℝ) + 5) / ((k : ℝ) + 7) := by
    field_simp; ring
  have ht_le : 6 * L ^ 2 * γ ^ 2 ≤ 5 / 39 := by
    have hsq : γ ^ 2 ≤ ((1 / (3 * L)) * Real.sqrt (5 / 26)) ^ 2 :=
      pow_le_pow_left₀ hγ_pos.le hγ_le 2
    have hsqrt : Real.sqrt (5 / 26) ^ 2 = 5 / 26 := Real.sq_sqrt (by norm_num)
    have hbound : 6 * L ^ 2 * γ ^ 2 ≤ 6 * L ^ 2 * ((1 / (3 * L)) * Real.sqrt (5 / 26)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hid : 6 * L ^ 2 * ((1 / (3 * L)) * Real.sqrt (5 / 26)) ^ 2 = 5 / 39 := by
      field_simp
      rw [hsqrt]
      norm_num
    linarith
  have hc1 : gomaSquareCond1 M β γSeq k := by
    rw [gomaSquareCond1]
    dsimp only [β, γSeq, M]
    rw [hβk1, h1mβk, h1mβk1]
    have hdiff : (2 / ((k : ℝ) + 7) / (2 * (6 * L ^ 2) * (2 / ((k : ℝ) + 6)) * γ)) *
        ((((k : ℝ) + 4) / ((k : ℝ) + 6)) ^ 2 / (((k : ℝ) + 5) / ((k : ℝ) + 7))) - γ =
        (((k : ℝ) + 4) ^ 2 - 2 * (6 * L ^ 2 * γ ^ 2) * (((k : ℝ) + 5) * ((k : ℝ) + 6))) /
          (2 * (6 * L ^ 2) * γ * ((k : ℝ) + 5) * ((k : ℝ) + 6)) := by
      field_simp
    have hnum : 0 ≤ ((k : ℝ) + 4) ^ 2 -
        2 * (6 * L ^ 2 * γ ^ 2) * (((k : ℝ) + 5) * ((k : ℝ) + 6)) := by
      have h1 : 2 * (6 * L ^ 2 * γ ^ 2) * (((k : ℝ) + 5) * ((k : ℝ) + 6)) ≤
          (10 / 39) * (((k : ℝ) + 5) * ((k : ℝ) + 6)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    have hden : 0 < 2 * (6 * L ^ 2) * γ * ((k : ℝ) + 5) * ((k : ℝ) + 6) := by positivity
    linarith [div_nonneg hnum hden.le]
  have hc2 : gomaSquareCond2 M β γSeq k := by
    rw [gomaSquareCond2]
    dsimp only [β, γSeq, M]
    have hid : 1 - 2 * (6 * L ^ 2) * γ ^ 2 - (6 * L ^ 2) * (2 / ((k : ℝ) + 6)) ^ 2 * γ ^ 2 =
        (((k : ℝ) + 6) ^ 2 - (6 * L ^ 2 * γ ^ 2) * (2 * ((k : ℝ) + 6) ^ 2 + 4)) /
          ((k : ℝ) + 6) ^ 2 := by
      field_simp
      ring
    have hnum : 0 ≤ ((k : ℝ) + 6) ^ 2 -
        (6 * L ^ 2 * γ ^ 2) * (2 * ((k : ℝ) + 6) ^ 2 + 4) := by
      have h1 : (6 * L ^ 2 * γ ^ 2) * (2 * ((k : ℝ) + 6) ^ 2 + 4) ≤
          (5 / 39) * (2 * ((k : ℝ) + 6) ^ 2 + 4) :=
        mul_le_mul_of_nonneg_right ht_le (by positivity)
      nlinarith
    rw [hid]
    exact div_nonneg hnum (by positivity)
  have hc3 : gomaSquareCond3 M β γSeq k := by
    rw [gomaSquareCond3]
    dsimp only [β, γSeq, M]
    rw [hβk1, h1mβk1]
    set t := 6 * L ^ 2 * γ ^ 2
    set N_D := ((k : ℝ) + 6) ^ 2 - t * (2 * ((k : ℝ) + 6) ^ 2 + 4)
    have hND_pos : 0 < N_D := by
      have h1 : t * (2 * ((k : ℝ) + 6) ^ 2 + 4) ≤ (5 / 39) * (2 * ((k : ℝ) + 6) ^ 2 + 4) :=
        mul_le_mul_of_nonneg_right ht_le (by positivity)
      dsimp only [N_D]
      nlinarith
    have hD_eq : (6 * L ^ 2) * ((2 / ((k : ℝ) + 6)) ^ 2 + 2) * γ ^ 2 - 1 =
        -(N_D / ((k : ℝ) + 6) ^ 2) := by
      dsimp only [N_D, t]
      field_simp
      ring
    have hND_ne : N_D ≠ 0 := hND_pos.ne'
    have hdiff :
        (2 / ((k : ℝ) + 7) / (2 * (2 / ((k : ℝ) + 6)) * (((k : ℝ) + 5) / ((k : ℝ) + 7)))) *
        ((4 * (6 * L ^ 2) * γ ^ 2 + (2 / ((k : ℝ) + 6)) ^ 4 - 2 * (2 / ((k : ℝ) + 6)) ^ 3 +
          3 * (2 / ((k : ℝ) + 6)) ^ 2 - 2) / (-(N_D / ((k : ℝ) + 6) ^ 2))) - γ / γ =
        (58 * (k : ℝ) ^ 4 + 964 * (k : ℝ) ^ 3 + 5408 * (k : ℝ) ^ 2 + 10272 * (k : ℝ) +
          (5 - 39 * t) * (4 * (k : ℝ) ^ 4 + 88 * (k : ℝ) ^ 3 + 728 * (k : ℝ) ^ 2 +
            2688 * (k : ℝ) + 3744)) /
          (78 * ((k : ℝ) + 5) * ((k : ℝ) + 6) ^ 2 * N_D) := by
      have hND_def : N_D = ((k : ℝ) + 6) ^ 2 -
          (6 * L ^ 2 * γ ^ 2) * (2 * ((k : ℝ) + 6) ^ 2 + 4) := rfl
      have ht_def : t = 6 * L ^ 2 * γ ^ 2 := rfl
      rw [ht_def]
      field_simp
      rw [hND_def]
      ring
    have h5m39t : 0 ≤ 5 - 39 * t := by dsimp only [t]; linarith
    have hnum : 0 ≤ 58 * (k : ℝ) ^ 4 + 964 * (k : ℝ) ^ 3 + 5408 * (k : ℝ) ^ 2 + 10272 * (k : ℝ) +
        (5 - 39 * t) * (4 * (k : ℝ) ^ 4 + 88 * (k : ℝ) ^ 3 + 728 * (k : ℝ) ^ 2 +
          2688 * (k : ℝ) + 3744) := by
      positivity
    have hden : 0 < 78 * ((k : ℝ) + 5) * ((k : ℝ) + 6) ^ 2 * N_D := by positivity
    rw [hD_eq]
    linarith [div_nonneg hnum hden.le]
  have hres : 0 ≤ gomaSquareResidualCoeff 2 M γSeq a a k := by
    rw [gomaSquareResidualCoeff]
    dsimp only [γSeq, M, a]
    have hk1_4 : (((k + 1 : ℕ) : ℝ) + 4) = (k : ℝ) + 5 := by push_cast; ring
    have hk1_5 : (((k + 1 : ℕ) : ℝ) + 5) = (k : ℝ) + 6 := by push_cast; ring
    rw [hk1_4, hk1_5]
    have hid : (b₀ * γ * ((k : ℝ) + 4) ^ 2 * ((k : ℝ) + 5) / 80) * 2 /
        (2 * (6 * L ^ 2) * γ ^ 2) -
        b₀ * γ * ((k : ℝ) + 5) ^ 2 * ((k : ℝ) + 6) / 80 =
        (b₀ * ((k : ℝ) + 5) / (80 * (6 * L ^ 2) * γ)) *
          (((k : ℝ) + 4) ^ 2 - (6 * L ^ 2 * γ ^ 2) * (((k : ℝ) + 5) * ((k : ℝ) + 6))) := by
      field_simp
    have hnum : 0 ≤ ((k : ℝ) + 4) ^ 2 -
        (6 * L ^ 2 * γ ^ 2) * (((k : ℝ) + 5) * ((k : ℝ) + 6)) := by
      have h1 : (6 * L ^ 2 * γ ^ 2) * (((k : ℝ) + 5) * ((k : ℝ) + 6)) ≤
          (5 / 39) * (((k : ℝ) + 5) * ((k : ℝ) + 6)) :=
        mul_le_mul_of_nonneg_right ht_le (by positivity)
      nlinarith
    rw [hid]
    exact mul_nonneg (by positivity) hnum
  have hβ_pos : 0 < β k := by dsimp only [β]; positivity
  have hβ_lt : β k < 1 := by
    dsimp only [β]
    rw [div_lt_one (by positivity)]
    linarith
  have hβ_succ_pos : 0 < β (k + 1) := by dsimp only [β]; positivity
  have hβ_succ_lt : β (k + 1) < 1 := by
    dsimp only [β]
    rw [div_lt_one (by positivity)]
    push_cast
    linarith
  have hbk_pos : 0 < b k := by dsimp only [b]; positivity
  have hb_succ : b (k + 1) = b k / (1 - β k) := by
    dsimp only [b, β]
    push_cast
    rw [h1mβk]
    field_simp
    ring
  have ha_k : a k = b k * ((1 - β k) * γSeq k) / (2 * β k) := by
    dsimp only [a, b, β, γSeq]
    rw [h1mβk]
    field_simp
    ring
  have ha_succ : a (k + 1) = b (k + 1) * ((1 - β (k + 1)) * γSeq (k + 1)) / (2 * β (k + 1)) := by
    dsimp only [a, b, β, γSeq]
    rw [hβk1, h1mβk1]
    push_cast
    field_simp
    ring
  have hpot := potential_decrease_gamma_of_conds (x₀ := x₀) (a := a) (b := b) (c := a)
    hmono hLip hL (by norm_num : (0 : ℝ) ≤ 2) (by dsimp only [M]; ring) k
    hβ_pos hβ_lt hβ_succ_pos hβ_succ_lt hγ_pos hγ_pos hbk_pos hb_succ ha_k ha_succ rfl
    hc1 hc2 hc3
  have hrhs : 0 ≤ gomaSquareResidualCoeff 2 M γSeq a a k * L ^ 2 *
      ‖x (k + 1) - gomaY G x₀ β γSeq ηSeq k‖ ^ 2 := by
    positivity
  refine ⟨hc1, hc2, hc3, hres, ?_⟩
  linarith

/-- **Last-iterate convergence bound for Case II GOMA**:
For monotone $L$-Lipschitz $G$ with $G(x^\star) = 0$ and Case II GOMA with
$\beta_k = \frac{2}{k+6}$ and $\gamma_\ast \in (0, \frac{1}{3L}\sqrt{\frac{5}{26}}]$, for every
$k \ge 0$,
$$\|G(x_k)\|^2 \le \frac{16/\gamma_\ast^2 + 32L^2}{(k+4)^2}\|x_0 - x^\star\|^2.$$ -/
theorem gomaSquare_last_iterate_bound {G : E → E} {L γ : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_le : γ ≤ (1 / (3 * L)) * Real.sqrt (5 / 26))
    (x₀ xStar : E) (hxStar : G xStar = 0) (k : ℕ) :
    let β : ℕ → ℝ := fun j ↦ 2 / ((j : ℝ) + 6)
    let η : ℕ → ℝ := fun j ↦ (1 - β j) * γ
    let x := gomaX G x₀ β (fun _ ↦ γ) η
    ‖G (x k)‖ ^ 2 ≤
      (16 / γ ^ 2 + 32 * L ^ 2) / ((k : ℝ) + 4) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
  intro β η x
  let b : ℕ → ℝ := fun j ↦ ((j : ℝ) + 4) * ((j : ℝ) + 5) / 20
  let a : ℕ → ℝ := fun j ↦ γ * ((j : ℝ) + 4) ^ 2 * ((j : ℝ) + 5) / 80
  let yPrev := gomaYPrev G x₀ β (fun _ ↦ γ) η
  have hV_le : gomaPotential G L x₀ a b a x yPrev k ≤
      gomaPotential G L x₀ a b a x yPrev 0 := by
    induction k with
    | zero => exact le_rfl
    | succ j ih =>
      have hstep := (gomaSquare_conds_and_nonneg_of_const_step hmono hLip hL hγ_pos hγ_le
        zero_lt_one x₀ j).2.2.2.2
      have hstep' : gomaPotential G L x₀ a b a x yPrev (j + 1) ≤
          gomaPotential G L x₀ a b a x yPrev j := by
        simpa [b, a, x, yPrev, β, η] using hstep
      exact hstep'.trans ih
  have hak_pos : 0 < a k := by dsimp only [a]; positivity
  have hbk_nonneg : 0 ≤ b k := by dsimp only [b]; positivity
  have hlower := potential_anchor_lower_bound hmono hxStar hak_pos hbk_nonneg (x k) x₀
  have hpot_k : a k * ‖G (x k)‖ ^ 2 + b k * ⟪G (x k), x k - x₀⟫_ℝ ≤
      gomaPotential G L x₀ a b a x yPrev k := by
    rw [gomaPotential_def]
    have hc_nonneg : 0 ≤ a k * L ^ 2 * ‖x k - yPrev k‖ ^ 2 := by positivity
    linarith
  have hpot_0 : gomaPotential G L x₀ a b a x yPrev 0 ≤ γ * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
    rw [gomaPotential_zero_of_eq G L x₀ a b a x yPrev rfl rfl]
    have ha0 : a 0 = γ := by dsimp only [a]; ring
    have hGx0 : ‖G x₀‖ ^ 2 ≤ L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have h := hLip x₀ xStar
      rw [hxStar, sub_zero] at h
      calc ‖G x₀‖ ^ 2 ≤ (L * ‖x₀ - xStar‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring
    rw [ha0]
    calc γ * ‖G x₀‖ ^ 2 ≤ γ * (L ^ 2 * ‖x₀ - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hGx0 hγ_pos.le
      _ = γ * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring
  have hcomb : (a k / 2) * ‖G (x k)‖ ^ 2 ≤
      (γ * L ^ 2 + b k ^ 2 / (2 * a k)) * ‖x₀ - xStar‖ ^ 2 := by
    linarith
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hscale : ‖G (x k)‖ ^ 2 ≤
      (160 * L ^ 2 / (((k : ℝ) + 4) ^ 2 * ((k : ℝ) + 5)) +
        16 / (γ ^ 2 * ((k : ℝ) + 4) ^ 2)) * ‖x₀ - xStar‖ ^ 2 := by
    have hmul : 0 ≤ 2 / a k := by positivity
    have h1 := mul_le_mul_of_nonneg_left hcomb hmul
    have hlhs : (2 / a k) * ((a k / 2) * ‖G (x k)‖ ^ 2) = ‖G (x k)‖ ^ 2 := by
      field_simp
    have hrhs : (2 / a k) * (γ * L ^ 2 + b k ^ 2 / (2 * a k)) =
        160 * L ^ 2 / (((k : ℝ) + 4) ^ 2 * ((k : ℝ) + 5)) +
          16 / (γ ^ 2 * ((k : ℝ) + 4) ^ 2) := by
      dsimp only [a, b]
      field_simp
      ring
    rw [hlhs, ← mul_assoc, hrhs] at h1
    exact h1
  have hpoly : 160 * L ^ 2 / (((k : ℝ) + 4) ^ 2 * ((k : ℝ) + 5)) ≤
      32 * L ^ 2 / ((k : ℝ) + 4) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : (5 : ℝ) ≤ (k : ℝ) + 5 := by linarith
    calc 160 * L ^ 2 * ((k : ℝ) + 4) ^ 2
        = (32 * L ^ 2 * ((k : ℝ) + 4) ^ 2) * 5 := by ring
      _ ≤ (32 * L ^ 2 * ((k : ℝ) + 4) ^ 2) * ((k : ℝ) + 5) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 32 * L ^ 2 * (((k : ℝ) + 4) ^ 2 * ((k : ℝ) + 5)) := by ring
  have hconst : 160 * L ^ 2 / (((k : ℝ) + 4) ^ 2 * ((k : ℝ) + 5)) +
      16 / (γ ^ 2 * ((k : ℝ) + 4) ^ 2) ≤ (16 / γ ^ 2 + 32 * L ^ 2) / ((k : ℝ) + 4) ^ 2 := by
    have heq : 16 / (γ ^ 2 * ((k : ℝ) + 4) ^ 2) + 32 * L ^ 2 / ((k : ℝ) + 4) ^ 2 =
        (16 / γ ^ 2 + 32 * L ^ 2) / ((k : ℝ) + 4) ^ 2 := by
      field_simp
    linarith
  exact hscale.trans (mul_le_mul_of_nonneg_right hconst (sq_nonneg _))

/-- **Largest-step specialization for Case II GOMA**:
At the largest admissible step size $\gamma_\ast = \frac{1}{3L}\sqrt{\frac{5}{26}}$, Case II GOMA
attains
$$\|G(x_k)\|^2 \le \frac{780.8\,L^2}{(k+4)^2}\|x_0 - x^\star\|^2.$$ -/
theorem gomaSquare_last_iterate_edge_bound {G : E → E} {L : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G) (hL : 0 < L)
    (x₀ xStar : E) (hxStar : G xStar = 0) (k : ℕ) :
    let γ : ℝ := (1 / (3 * L)) * Real.sqrt (5 / 26)
    let β : ℕ → ℝ := fun j ↦ 2 / ((j : ℝ) + 6)
    let η : ℕ → ℝ := fun j ↦ (1 - β j) * γ
    let x := gomaX G x₀ β (fun _ ↦ γ) η
    ‖G (x k)‖ ^ 2 ≤ (780.8 : ℝ) * L ^ 2 / ((k : ℝ) + 4) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
  intro γ β η x
  have hγ_pos : 0 < γ := by positivity
  have hbound := gomaSquare_last_iterate_bound hmono hLip hL hγ_pos le_rfl x₀ xStar hxStar k
  have hsqrt : Real.sqrt (5 / 26) ^ 2 = 5 / 26 := Real.sq_sqrt (by norm_num)
  have hid : 16 / γ ^ 2 + 32 * L ^ 2 = (780.8 : ℝ) * L ^ 2 := by
    dsimp only [γ]
    calc 16 / ((1 / (3 * L)) * Real.sqrt (5 / 26)) ^ 2 + 32 * L ^ 2
        = 144 * L ^ 2 / Real.sqrt (5 / 26) ^ 2 + 32 * L ^ 2 := by field_simp; ring
      _ = 144 * L ^ 2 / (5 / 26) + 32 * L ^ 2 := by rw [hsqrt]
      _ = (780.8 : ℝ) * L ^ 2 := by ring
  simpa [β, η, x, hid] using hbound

/-- **Limiting rate constant for Case II GOMA as
$\gamma_\ast \to \frac{1}{3L}\sqrt{\frac{5}{26}}$**:
As $\gamma_\ast \to \frac{1}{3L}\sqrt{\frac{5}{26}}$, the rate constant
$\frac{16/\gamma_\ast^2 + 32L^2}{(k+4)^2}$ converges to $\frac{780.8\,L^2}{(k+4)^2}$. -/
theorem tendsto_gomaSquare_bound_edge {L : ℝ} (hL : 0 < L) (k : ℕ) :
    Tendsto (fun γ : ℝ ↦ (16 / γ ^ 2 + 32 * L ^ 2) / ((k : ℝ) + 4) ^ 2)
      (𝓝 ((1 / (3 * L)) * Real.sqrt (5 / 26)))
      (𝓝 ((780.8 : ℝ) * L ^ 2 / ((k : ℝ) + 4) ^ 2)) := by
  set γ₀ := (1 / (3 * L)) * Real.sqrt (5 / 26)
  have hγ₀_ne : γ₀ ≠ 0 := by positivity
  have hk_ne : (k : ℝ) + 4 ≠ 0 := by positivity
  have hcont : ContinuousAt (fun γ : ℝ ↦ (16 / γ ^ 2 + 32 * L ^ 2) / ((k : ℝ) + 4) ^ 2) γ₀ := by
    fun_prop (disch := first | exact pow_ne_zero 2 hγ₀_ne | exact pow_ne_zero 2 hk_ne)
  have hval : (16 / γ₀ ^ 2 + 32 * L ^ 2) / ((k : ℝ) + 4) ^ 2 =
      (780.8 : ℝ) * L ^ 2 / ((k : ℝ) + 4) ^ 2 := by
    have hsqrt : Real.sqrt (5 / 26) ^ 2 = 5 / 26 := Real.sq_sqrt (by norm_num)
    dsimp only [γ₀]
    calc (16 / ((1 / (3 * L)) * Real.sqrt (5 / 26)) ^ 2 + 32 * L ^ 2) / ((k : ℝ) + 4) ^ 2
        = (144 * L ^ 2 / Real.sqrt (5 / 26) ^ 2 + 32 * L ^ 2) / ((k : ℝ) + 4) ^ 2 := by
          field_simp; ring
      _ = (144 * L ^ 2 / (5 / 26) + 32 * L ^ 2) / ((k : ℝ) + 4) ^ 2 := by rw [hsqrt]
      _ = (780.8 : ℝ) * L ^ 2 / ((k : ℝ) + 4) ^ 2 := by ring
  simpa [hval] using hcont.tendsto

end CaseII

end Papers.arxiv_2606_21528
