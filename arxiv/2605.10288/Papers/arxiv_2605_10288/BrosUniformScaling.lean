module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_10288.Convergence
public import Papers.arxiv_2605_10288.MomentPreservation

import Mathlib.Tactic.Positivity

/-!
# Projection-Ratio Monotonicity, Uniform Rate Ceilings, and Theorem 1 Coupling Helpers

Auxiliary monotonicity, upper-ratio stepsize-ceiling, and rate-constant comparison lemmas used by
`BrosConvergence.lean` to lift Theorem 1 uniformly over subspace ranks and onto `BrosExecution` for
*BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop Bilevel Optimization*
(`arXiv:2605.10288v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
  Papers.arxiv_2605_10288

namespace Papers.arxiv_2605_10288

/-! ### 1. Projection-Ratio Uniform Bounds and Monotonicity Helpers -/

section UniformHelpers

theorem inv_sqrt_rate_le_eps_bc {A ε : ℝ} {K : ℕ} (hA : 0 ≤ A) (hε : 0 < ε)
    (hK : 4 * A ^ 2 / ε ^ 2 ≤ (K : ℝ)) : 2 * A / Real.sqrt (K : ℝ) ≤ ε := by
  have hsqrt_ge : 2 * A / ε ≤ Real.sqrt (K : ℝ) := by
    have hsq := Real.sqrt_le_sqrt hK
    rwa [show 4 * A ^ 2 / ε ^ 2 = (2 * A / ε) ^ 2 by ring, Real.sqrt_sq (by positivity)] at hsq
  rcases hA.eq_or_lt with rfl | hA_pos
  · simp [hε.le]
  · have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := lt_of_lt_of_le (by positivity) hsqrt_ge
    rw [div_le_iff₀ hsqrt_pos]; linarith [(div_le_iff₀ hε).1 hsqrt_ge]

theorem maxProjRatio_le_two_of_two_le {L : ℕ} [NeZero L] {m r : Fin L → ℕ}
    (hr2 : ∀ ℓ, 2 ≤ r ℓ) : maxProjRatio m r ≤ maxProjRatio m (fun _ ↦ 2) := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun ℓ _ ↦ ?_
  have hdiv : (m ℓ : ℝ) / (r ℓ : ℝ) ≤ (m ℓ : ℝ) / (2 : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hr2 ℓ)
  exact hdiv.trans (Finset.le_sup' (fun i : Fin L ↦ (m i : ℝ) / (2 : ℝ)) (Finset.mem_univ ℓ))

theorem LambdaSBase_mono_sigma_g2 {L : ℕ} [NeZero L] {m n : Fin L → ℕ} (L_g1 : ℝ)
    {σ₁ σ₂ : ℝ} (hσ₀ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) :
    LambdaSBase L m n σ₁ L_g1 ≤ LambdaSBase L m n σ₂ L_g1 := by
  rw [LambdaSBase_def, LambdaSBase_def]
  have := dimMaxRN_nonneg m n; have := dimSumRN_nonneg m n
  gcongr

end UniformHelpers

namespace BilevelSmoothModel

section UniformModelHelpers

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (M : BilevelSmoothModel X Y)

theorem brosBaseBarAlpha_anti_sigma_Lambda {σ₁ σ₂ K Λ₁ Λ₂ : ℝ}
    (hσ₀ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) (hΛ : Λ₁ ≤ Λ₂) :
    M.brosBaseBarAlpha σ₂ K Λ₂ ≤ M.brosBaseBarAlpha σ₁ K Λ₁ := by
  rw [brosBaseBarAlpha_def, brosBaseBarAlpha_def]
  dsimp only
  have hμ := M.μ_g_pos; have hLg1 := M.L_g1_pos; have hLΦ := M.LNablaPhi_pos
  have hLZ := M.LZStar_pos; have hc2 := M.brosBaseC2_pos; have hc3 := M.brosBaseC3_pos
  have hc1 := M.brosBaseC1Factor_pos K
  have hCYx_pos : 0 < M.CYx (M.brosBaseC1Factor K) := M.CYx_pos hc1
  have hczxB_pos : 0 < 16 * M.LZStar ^ 2 / (M.brosBaseC2 ^ 2 * M.μ_g ^ 2) +
      2 * (9 * M.BZY ^ 2 + max K 0) / M.μ_g ^ 2 * M.CYx (M.brosBaseC1Factor K) := by
    have : 0 ≤ max K 0 := le_max_right _ _
    positivity
  have hC : M.μ_g / (32 * (max Λ₂ 0 + 1) * M.brosBaseC2) ≤
      M.μ_g / (32 * (max Λ₁ 0 + 1) * M.brosBaseC2) := by
    have : max Λ₁ 0 ≤ max Λ₂ 0 := max_le_max hΛ le_rfl
    have : 0 ≤ max Λ₁ 0 := le_max_right _ _
    gcongr
  have hD : 1 / (8 * M.brosBaseC3 * (2 * (σ₂ ^ 2 + M.L_g1 ^ 2) + 1) *
      (16 * M.LZStar ^ 2 / (M.brosBaseC2 ^ 2 * M.μ_g ^ 2) +
        2 * (9 * M.BZY ^ 2 + max K 0) / M.μ_g ^ 2 * M.CYx (M.brosBaseC1Factor K))) ≤
      1 / (8 * M.brosBaseC3 * (2 * (σ₁ ^ 2 + M.L_g1 ^ 2) + 1) *
        (16 * M.LZStar ^ 2 / (M.brosBaseC2 ^ 2 * M.μ_g ^ 2) +
          2 * (9 * M.BZY ^ 2 + max K 0) / M.μ_g ^ 2 * M.CYx (M.brosBaseC1Factor K))) := by
    have hσ2 : σ₁ ^ 2 ≤ σ₂ ^ 2 := pow_le_pow_left₀ hσ₀ hσ 2
    have : 0 ≤ 2 * (σ₁ ^ 2 + M.L_g1 ^ 2) + 1 := by positivity
    gcongr
  exact min_le_min le_rfl (min_le_min (min_le_min hC le_rfl) hD)

theorem brosBaseC0_mono {σ₁ σ₂ K eY₁ eY₂ eZ₁ eZ₂ eH₁ eH₂ d₁ d₂ : ℝ}
    (hσ₀ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) (heY : eY₁ ≤ eY₂) (heZ : eZ₁ ≤ eZ₂)
    (heH : eH₁ ≤ eH₂) (hd : d₁ ≤ d₂) :
    M.brosBaseC0 σ₁ K eY₁ eZ₁ eH₁ d₁ ≤ M.brosBaseC0 σ₂ K eY₂ eZ₂ eH₂ d₂ := by
  rw [brosBaseC0_def, brosBaseC0_def]
  dsimp only
  have hμ := M.μ_g_pos; have hCxY := M.CxY_pos; have hCxZ := M.CxZ_pos
  have hc1 := M.brosBaseC1Factor_pos K
  have hc2 := M.brosBaseC2_pos; have hc3 := M.brosBaseC3_pos
  have hCY0 : M.CY0 (M.brosBaseC1Factor K) (max eY₁ 0) ≤
      M.CY0 (M.brosBaseC1Factor K) (max eY₂ 0) := by
    rw [CY0_def, CY0_def]
    have : max eY₁ 0 ≤ max eY₂ 0 := max_le_max heY le_rfl
    gcongr
  have hCY0_nn : 0 ≤ M.CY0 (M.brosBaseC1Factor K) (max eY₁ 0) := by
    rw [CY0_def]; have : 0 ≤ max eY₁ 0 := le_max_right _ _; positivity
  have hCZ0_nn : 0 ≤ 4 / (M.brosBaseC2 * M.μ_g) * max eZ₁ 0 +
      2 * (9 * M.BZY ^ 2 + max K 0) / M.μ_g ^ 2 *
        M.CY0 (M.brosBaseC1Factor K) (max eY₁ 0) := by
    have : 0 ≤ max eZ₁ 0 := le_max_right _ _; have : 0 ≤ max K 0 := le_max_right _ _
    positivity
  have hCZ0 : 4 / (M.brosBaseC2 * M.μ_g) * max eZ₁ 0 +
      2 * (9 * M.BZY ^ 2 + max K 0) / M.μ_g ^ 2 *
        M.CY0 (M.brosBaseC1Factor K) (max eY₁ 0) ≤
      4 / (M.brosBaseC2 * M.μ_g) * max eZ₂ 0 +
        2 * (9 * M.BZY ^ 2 + max K 0) / M.μ_g ^ 2 *
          M.CY0 (M.brosBaseC1Factor K) (max eY₂ 0) := by
    have : max eZ₁ 0 ≤ max eZ₂ 0 := max_le_max heZ le_rfl
    have : 0 ≤ max K 0 := le_max_right _ _
    gcongr
  have hAh0 : (1 / M.brosBaseC3) * max eH₁ 0 + 2 * (M.CxY * M.CY0 (M.brosBaseC1Factor K)
        (max eY₁ 0) + M.CxZ * (4 / (M.brosBaseC2 * M.μ_g) * max eZ₁ 0 +
          2 * (9 * M.BZY ^ 2 + max K 0) / M.μ_g ^ 2 *
            M.CY0 (M.brosBaseC1Factor K) (max eY₁ 0))) ≤
      (1 / M.brosBaseC3) * max eH₂ 0 + 2 * (M.CxY * M.CY0 (M.brosBaseC1Factor K)
        (max eY₂ 0) + M.CxZ * (4 / (M.brosBaseC2 * M.μ_g) * max eZ₂ 0 +
          2 * (9 * M.BZY ^ 2 + max K 0) / M.μ_g ^ 2 *
            M.CY0 (M.brosBaseC1Factor K) (max eY₂ 0))) := by
    have : max eH₁ 0 ≤ max eH₂ 0 := max_le_max heH le_rfl
    gcongr
  have hAh2 : M.brosBaseC3 * (2 * (σ₁ ^ 2 + M.L_g1 ^ 2)) *
      (4 / (M.brosBaseC2 * M.μ_g) * max eZ₁ 0 +
        2 * (9 * M.BZY ^ 2 + max K 0) / M.μ_g ^ 2 *
          M.CY0 (M.brosBaseC1Factor K) (max eY₁ 0)) ≤
      M.brosBaseC3 * (2 * (σ₂ ^ 2 + M.L_g1 ^ 2)) *
      (4 / (M.brosBaseC2 * M.μ_g) * max eZ₂ 0 +
        2 * (9 * M.BZY ^ 2 + max K 0) / M.μ_g ^ 2 *
          M.CY0 (M.brosBaseC1Factor K) (max eY₂ 0)) := by
    have : 0 ≤ 2 * (σ₁ ^ 2 + M.L_g1 ^ 2) := by positivity
    gcongr
  have hd' : max d₁ 0 ≤ max d₂ 0 := max_le_max hd le_rfl
  linarith only [hAh0, hAh2, hd']

theorem brosBaseC1_mono {σf₁ σf₂ σg1₁ σg1₂ σg2₁ σg2₂ KS0₁ KS0₂ K Λ₁ Λ₂ : ℝ}
    (hf₀ : 0 ≤ σf₁) (hf : σf₁ ≤ σf₂) (hg1₀ : 0 ≤ σg1₁) (hg1 : σg1₁ ≤ σg1₂)
    (hg2₀ : 0 ≤ σg2₁) (hg2 : σg2₁ ≤ σg2₂) (hS0 : KS0₁ ≤ KS0₂) (hΛ : Λ₁ ≤ Λ₂) :
    M.brosBaseC1 σf₁ σg1₁ σg2₁ KS0₁ K Λ₁ ≤ M.brosBaseC1 σf₂ σg1₂ σg2₂ KS0₂ K Λ₂ := by
  rw [brosBaseC1_def, brosBaseC1_def]
  dsimp only
  have hμ := M.μ_g_pos; have hCxY := M.CxY_pos; have hCxZ := M.CxZ_pos
  have hc1 := M.brosBaseC1Factor_pos K; have hc2 := M.brosBaseC2_pos; have hc3 := M.brosBaseC3_pos
  have hS0' : max KS0₁ 0 ≤ max KS0₂ 0 := max_le_max hS0 le_rfl
  have hΛ' : max Λ₁ 0 ≤ max Λ₂ 0 := max_le_max hΛ le_rfl
  have hK' : 0 ≤ max K 0 := le_max_right _ _
  have hS0nn : 0 ≤ max KS0₁ 0 := le_max_right _ _
  have hΛnn : 0 ≤ max Λ₁ 0 := le_max_right _ _
  have hcy1_nn : 0 ≤ 8 * M.brosBaseC1Factor K / M.μ_g * σg1₁ ^ 2 := by positivity
  have hcy1 : 8 * M.brosBaseC1Factor K / M.μ_g * σg1₁ ^ 2 ≤
      8 * M.brosBaseC1Factor K / M.μ_g * σg1₂ ^ 2 := by gcongr
  have hbarS0_nn : 0 ≤ max KS0₁ 0 + 4 * max Λ₁ 0 * M.L_f0 ^ 2 / M.μ_g ^ 2 := by positivity
  have hbarS0 : max KS0₁ 0 + 4 * max Λ₁ 0 * M.L_f0 ^ 2 / M.μ_g ^ 2 ≤
      max KS0₂ 0 + 4 * max Λ₂ 0 * M.L_f0 ^ 2 / M.μ_g ^ 2 := by gcongr
  have hcz1_nn : 0 ≤ 8 * M.brosBaseC2 / M.μ_g *
      (max KS0₁ 0 + 4 * max Λ₁ 0 * M.L_f0 ^ 2 / M.μ_g ^ 2) +
      2 * (9 * M.BZY ^ 2 + max K 0) / M.μ_g ^ 2 *
        (8 * M.brosBaseC1Factor K / M.μ_g * σg1₁ ^ 2) := by positivity
  have hcz1 : 8 * M.brosBaseC2 / M.μ_g *
      (max KS0₁ 0 + 4 * max Λ₁ 0 * M.L_f0 ^ 2 / M.μ_g ^ 2) +
      2 * (9 * M.BZY ^ 2 + max K 0) / M.μ_g ^ 2 *
        (8 * M.brosBaseC1Factor K / M.μ_g * σg1₁ ^ 2) ≤
      8 * M.brosBaseC2 / M.μ_g *
        (max KS0₂ 0 + 4 * max Λ₂ 0 * M.L_f0 ^ 2 / M.μ_g ^ 2) +
        2 * (9 * M.BZY ^ 2 + max K 0) / M.μ_g ^ 2 *
          (8 * M.brosBaseC1Factor K / M.μ_g * σg1₂ ^ 2) := by gcongr
  have hcwz_nn : 0 ≤ 2 * (σg2₁ ^ 2 + M.L_g1 ^ 2) := by positivity
  have hcwz : 2 * (σg2₁ ^ 2 + M.L_g1 ^ 2) ≤ 2 * (σg2₂ ^ 2 + M.L_g1 ^ 2) := by gcongr
  have hsw : σf₁ ^ 2 + 2 * (σg2₁ ^ 2 + M.L_g1 ^ 2) * (M.L_f0 ^ 2 / M.μ_g ^ 2) ≤
      σf₂ ^ 2 + 2 * (σg2₂ ^ 2 + M.L_g1 ^ 2) * (M.L_f0 ^ 2 / M.μ_g ^ 2) := by gcongr
  gcongr

theorem rho0_brosBase_upper_le_one_eighth {ω_P ω_upper σ_S2 K_S2 : ℝ}
    (hω : 1 ≤ ω_P) (hω_up : ω_P ≤ ω_upper) (hKS2 : σ_S2 ^ 2 ≤ K_S2 * ω_P) :
    M.rho0 (M.brosBaseC1Factor K_S2 * Real.sqrt ω_upper) M.brosBaseC2 M.brosBaseC3 σ_S2 ≤
      1 / 8 := by
  have hc1_pos : 0 < M.brosBaseC1Factor K_S2 * Real.sqrt ω_P :=
    mul_pos (M.brosBaseC1Factor_pos K_S2) (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hω))
  have hc1_le : M.brosBaseC1Factor K_S2 * Real.sqrt ω_P ≤
      M.brosBaseC1Factor K_S2 * Real.sqrt ω_upper :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hω_up) (M.brosBaseC1Factor_pos K_S2).le
  have hmono : M.rho0 (M.brosBaseC1Factor K_S2 * Real.sqrt ω_upper) M.brosBaseC2 M.brosBaseC3 σ_S2 ≤
      M.rho0 (M.brosBaseC1Factor K_S2 * Real.sqrt ω_P) M.brosBaseC2 M.brosBaseC3 σ_S2 := by
    rw [rho0_def, rho0_def, CZx_def, CZx_def, CYx_def, CYx_def]
    have := M.CxY_pos; have := M.CxZ_pos; have := M.LYStar_pos; have := M.μ_g_pos
    gcongr
  exact hmono.trans (M.rho0_brosBase_le_one_eighth hω hKS2)

theorem brosBaseBarAlpha_div_upper_le_barAlpha
    {ω_P ω_upper σ_g2 σ_S2 Λ_S K_S2 K_ΛS : ℝ}
    (hω : 1 ≤ ω_P) (hω_up : ω_P ≤ ω_upper)
    (hKS2 : σ_S2 ^ 2 ≤ K_S2 * ω_P) (hKΛ : Λ_S ≤ K_ΛS * (1 + ω_P ^ 3)) :
    M.brosBaseBarAlpha σ_g2 K_S2 K_ΛS / (1 + ω_upper ^ 3) ≤
      M.barAlpha (M.brosBaseC1Factor K_S2 * Real.sqrt ω_upper) M.brosBaseC2 M.brosBaseC3
        ω_P σ_g2 σ_S2 Λ_S := by
  let c1b := M.brosBaseC1Factor K_S2
  let c1 := c1b * Real.sqrt ω_upper
  let c2 := M.brosBaseC2; let c3 := M.brosBaseC3
  let KΛ := max K_ΛS 0; let KS2 := max K_S2 0
  let czxB := 16 * M.LZStar ^ 2 / (c2 ^ 2 * M.μ_g ^ 2) +
    2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * M.CYx c1b
  let cwzB := 2 * (σ_g2 ^ 2 + M.L_g1 ^ 2); let αb := M.brosBaseBarAlpha σ_g2 K_S2 K_ΛS
  have hμ := M.μ_g_pos; have hLg1 := M.L_g1_pos; have hLΦ := M.LNablaPhi_pos
  have hLZ := M.LZStar_pos; have hc1b := M.brosBaseC1Factor_pos K_S2
  have hc2 := M.brosBaseC2_pos; have hc3 := M.brosBaseC3_pos
  have hω_pos : 0 < ω_P := lt_of_lt_of_le zero_lt_one hω
  have hωu : 1 ≤ ω_upper := hω.trans hω_up
  have hωu_pos : 0 < ω_upper := lt_of_lt_of_le zero_lt_one hωu
  have hsqrt_ge1 : 1 ≤ Real.sqrt ω_upper := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hωu
  have hsqrt_pos : 0 < Real.sqrt ω_upper := lt_of_lt_of_le zero_lt_one hsqrt_ge1
  have hsqrt_le : Real.sqrt ω_upper ≤ ω_upper := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hωu_pos.le ?_
    rw [Real.sq_sqrt hωu_pos.le]; nlinarith only [hωu]
  have hc1_pos : 0 < c1 := mul_pos hc1b hsqrt_pos
  have hDu_ge1 : 1 ≤ 1 + ω_upper ^ 3 := by linarith only [pow_nonneg hωu_pos.le 3]
  have hDu_pos : 0 < 1 + ω_upper ^ 3 := by positivity
  have hDP_le_Du : 1 + ω_P ^ 3 ≤ 1 + ω_upper ^ 3 := by
    have : ω_P ^ 3 ≤ ω_upper ^ 3 := pow_le_pow_left₀ hω_pos.le hω_up 3
    linarith only [this]
  have hωu_le_Du : ω_upper ≤ 1 + ω_upper ^ 3 := by
    nlinarith only [hωu, sq_nonneg (ω_upper - 1)]
  have hω_le_Du : ω_P ≤ 1 + ω_upper ^ 3 := hω_up.trans hωu_le_Du
  have hαb_pos : 0 < αb := M.brosBaseBarAlpha_pos σ_g2 K_S2 K_ΛS
  have hKΛ_nn : 0 ≤ KΛ := le_max_right _ _; have hKS2_nn : 0 ≤ KS2 := le_max_right _ _
  have hCYx_pos := M.CYx_pos hc1b
  have hczxB_pos : 0 < czxB := by dsimp only [czxB]; positivity
  have hcwzB_pos : 0 < cwzB + 1 := by dsimp only [cwzB]; positivity
  have hαb_def : αb = min (min (min (1 / (2 * M.LNablaPhi))
      (min (2 / (M.μ_g + M.L_g1)) (1 / (4 * M.μ_g)) / c1b))
      (min (M.μ_g / (8 * M.L_g1 ^ 2 * c1b)) (min (1 / (4 * M.μ_g)) (1 / M.L_g1) / c2)))
    (min (min (M.μ_g / (32 * (KΛ + 1) * c2)) (min 1 (1 / c3)))
      (1 / (8 * c3 * (cwzB + 1) * czxB))) := by
    dsimp only [αb, cwzB, czxB, KΛ, KS2, c1b, c2, c3]
    exact M.brosBaseBarAlpha_def σ_g2 K_S2 K_ΛS
  have h1 : αb ≤ 1 / (2 * M.LNablaPhi) := by
    rw [hαb_def]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have h2 : αb ≤ min (2 / (M.μ_g + M.L_g1)) (1 / (4 * M.μ_g)) / c1b := by
    rw [hαb_def]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have h3 : αb ≤ M.μ_g / (8 * M.L_g1 ^ 2 * c1b) := by
    rw [hαb_def]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h4 : αb ≤ min (1 / (4 * M.μ_g)) (1 / M.L_g1) / c2 := by
    rw [hαb_def]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have h5 : αb ≤ M.μ_g / (32 * (KΛ + 1) * c2) := by
    rw [hαb_def]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have h6 : αb ≤ 1 := by
    rw [hαb_def]
    exact (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans
      (min_le_left _ _)
  have h7 : αb ≤ 1 / c3 := by
    rw [hαb_def]
    exact (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)
  have h8 : αb ≤ 1 / (8 * c3 * (cwzB + 1) * czxB) := by
    rw [hαb_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  rw [barAlpha_def]
  refine le_min (le_min (le_min ?_ ?_) ?_) (le_min (le_min ?_ ?_) ?_)
  · exact (div_le_self hαb_pos.le hDu_ge1).trans h1
  · rw [le_div_iff₀ hc1_pos, barBeta_def]
    have h2' := (le_div_iff₀ hc1b).1 h2
    have hαc1 : αb / (1 + ω_upper ^ 3) * c1 ≤ αb * c1b := by
      rw [show αb / (1 + ω_upper ^ 3) * c1 =
          (αb * c1b) * (Real.sqrt ω_upper / (1 + ω_upper ^ 3)) by dsimp only [c1]; ring]
      exact mul_le_of_le_one_right (mul_nonneg hαb_pos.le hc1b.le)
        ((div_le_one hDu_pos).2 (hsqrt_le.trans hωu_le_Du))
    refine le_min (hαc1.trans h2') ?_
    split_ifs with hlam
    · exact hαc1.trans (h2'.trans (min_le_right _ _))
    · have : 0 < M.lambdaY ω_P := lt_of_not_ge hlam
      rw [le_div_iff₀ (by positivity : 0 < 8 * M.lambdaY ω_P)]
      have h3' := (le_div_iff₀ (by positivity : 0 < 8 * M.L_g1 ^ 2 * c1b)).1 h3
      have hlam_le : M.lambdaY ω_P ≤ ω_upper * M.L_g1 ^ 2 := by
        rw [lambdaY_def]
        have := mul_le_mul_of_nonneg_right hω_up (sq_nonneg M.L_g1)
        linarith only [this, sq_nonneg M.L_g1]
      have hfac : Real.sqrt ω_upper * ω_upper ≤ 1 + ω_upper ^ 3 := by
        have h1' := (mul_le_mul_of_nonneg_right hsqrt_le hωu_pos.le).trans_eq (sq ω_upper).symm
        have h2'' : ω_upper ^ 2 ≤ 1 + ω_upper ^ 3 := by
          nlinarith only [hωu, sq_nonneg (ω_upper - 1)]
        exact h1'.trans h2''
      have hstep : αb / (1 + ω_upper ^ 3) * c1 * (8 * M.lambdaY ω_P) ≤
          αb * (8 * M.L_g1 ^ 2 * c1b) * (Real.sqrt ω_upper * ω_upper / (1 + ω_upper ^ 3)) := by
        have hmul := mul_le_mul_of_nonneg_left hlam_le
          (by positivity : 0 ≤ αb / (1 + ω_upper ^ 3) * c1 * 8)
        exact hmul.trans_eq' (by dsimp only [c1]; ring) |>.trans_eq (by dsimp only [c1]; ring)
      exact hstep.trans ((mul_le_of_le_one_right (by positivity)
        ((div_le_one hDu_pos).2 hfac)).trans h3')
  · rw [le_div_iff₀ hc2, barGamma_def]
    have h4' := (le_div_iff₀ hc2).1 h4
    have hαc2 : αb / (1 + ω_upper ^ 3) * c2 ≤ αb * c2 := by
      rw [show αb / (1 + ω_upper ^ 3) * c2 = (αb * c2) / (1 + ω_upper ^ 3) by ring]
      exact div_le_self (mul_nonneg hαb_pos.le hc2.le) hDu_ge1
    refine le_min (hαc2.trans h4') ?_
    split_ifs with hlamZ
    · exact hαc2.trans (h4'.trans (min_le_left _ _))
    · have : 0 < lambdaZ Λ_S := lt_of_not_ge hlamZ
      rw [le_div_iff₀ (by positivity : 0 < 16 * lambdaZ Λ_S)]
      have h5' := (le_div_iff₀ (by positivity : 0 < 32 * (KΛ + 1) * c2)).1 h5
      have hΛ_le : lambdaZ Λ_S ≤ 2 * (KΛ + 1) * (1 + ω_upper ^ 3) := by
        rw [lambdaZ_def]
        have hΛ1 : Λ_S ≤ KΛ * (1 + ω_P ^ 3) :=
          hKΛ.trans (mul_le_mul_of_nonneg_right (le_max_left K_ΛS 0) (by positivity))
        have hΛ2 : KΛ * (1 + ω_P ^ 3) ≤ KΛ * (1 + ω_upper ^ 3) :=
          mul_le_mul_of_nonneg_left hDP_le_Du hKΛ_nn
        have h1du := hDu_ge1
        nlinarith only [hΛ1, hΛ2, hKΛ_nn, h1du]
      have hstep : αb / (1 + ω_upper ^ 3) * c2 * (16 * lambdaZ Λ_S) ≤
          αb * (32 * (KΛ + 1) * c2) := by
        have hmul := mul_le_mul_of_nonneg_left hΛ_le
          (by positivity : 0 ≤ αb / (1 + ω_upper ^ 3) * c2 * 16)
        refine hmul.trans_eq' (by ring) |>.trans_eq ?_
        rw [show αb / (1 + ω_upper ^ 3) * c2 * 16 * (2 * (KΛ + 1) * (1 + ω_upper ^ 3)) =
            αb * (32 * (KΛ + 1) * c2) * ((1 + ω_upper ^ 3) / (1 + ω_upper ^ 3)) by ring,
          div_self hDu_pos.ne', mul_one]
      exact hstep.trans h5'
  · exact (div_le_self hαb_pos.le hDu_ge1).trans h6
  · exact (div_le_self hαb_pos.le hDu_ge1).trans h7
  · split_ifs with hcwz
    · exact (div_le_self hαb_pos.le hDu_ge1).trans h6
    · have : 0 < M.cwZ ω_P σ_g2 := lt_of_not_ge hcwz
      have hCZx_pos := M.CZx_pos hc1_pos hc2 σ_S2
      rw [le_div_iff₀ (by positivity : 0 < 8 * c3 * M.cwZ ω_P σ_g2 * M.CZx c1 c2 σ_S2)]
      have h8' := (le_div_iff₀ (by positivity : 0 < 8 * c3 * (cwzB + 1) * czxB)).1 h8
      have hcwz_le : M.cwZ ω_P σ_g2 ≤ (cwzB + 1) * ω_P := by
        rw [cwZ_def, lambdaY_def]
        dsimp only [cwzB]
        nlinarith only [hω, sq_nonneg σ_g2, sq_nonneg M.L_g1]
      have hCYx_eq : M.CYx c1 = M.CYx c1b / ω_upper := by
        rw [CYx_def, CYx_def]; dsimp only [c1]
        rw [mul_pow, Real.sq_sqrt hωu_pos.le]
        field_simp [hc1b.ne', hμ.ne', hωu_pos.ne']
      have hCYx_le_P : M.CYx c1 ≤ M.CYx c1b / ω_P := by
        rw [hCYx_eq]; exact div_le_div_of_nonneg_left hCYx_pos.le hω_pos hω_up
      have hCZx_le : M.CZx c1 c2 σ_S2 ≤ czxB := by
        rw [CZx_def]; dsimp only [czxB]
        have hσ_le : σ_S2 ^ 2 ≤ KS2 * ω_P :=
          hKS2.trans (mul_le_mul_of_nonneg_right (le_max_left K_S2 0) hω_pos.le)
        have h9 : 9 * M.BZY ^ 2 + σ_S2 ^ 2 ≤ (9 * M.BZY ^ 2 + KS2) * ω_P := by
          have : 9 * M.BZY ^ 2 ≤ 9 * M.BZY ^ 2 * ω_P :=
            le_mul_of_one_le_right (by positivity) hω
          linarith only [this, hσ_le]
        have hterm1 : 2 * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 * M.CYx c1 ≤
            2 * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 * (M.CYx c1b / ω_P) :=
          mul_le_mul_of_nonneg_left hCYx_le_P (by positivity)
        have hterm2 : 2 * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 * (M.CYx c1b / ω_P) ≤
            2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * M.CYx c1b :=
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h9 zero_le_two) (sq_nonneg _))
            (by positivity : 0 ≤ M.CYx c1b / ω_P)).trans_eq
            (by rw [show 2 * ((9 * M.BZY ^ 2 + KS2) * ω_P) / M.μ_g ^ 2 * (M.CYx c1b / ω_P) =
                2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * M.CYx c1b * (ω_P / ω_P) by ring,
              div_self hω_pos.ne', mul_one])
        exact add_le_add le_rfl (hterm1.trans hterm2)
      have hprod : M.cwZ ω_P σ_g2 * M.CZx c1 c2 σ_S2 ≤
          (cwzB + 1) * czxB * (1 + ω_upper ^ 3) :=
        (mul_le_mul hcwz_le hCZx_le hCZx_pos.le (by positivity)).trans
          (by rw [show (cwzB + 1) * ω_P * czxB = (cwzB + 1) * czxB * ω_P by ring]
              exact mul_le_mul_of_nonneg_left hω_le_Du (by positivity))
      have hstep : αb / (1 + ω_upper ^ 3) * (8 * c3 * M.cwZ ω_P σ_g2 * M.CZx c1 c2 σ_S2) ≤
          αb * (8 * c3 * (cwzB + 1) * czxB) := by
        have hmul := mul_le_mul_of_nonneg_left hprod
          (by positivity : 0 ≤ αb / (1 + ω_upper ^ 3) * (8 * c3))
        refine hmul.trans_eq' (by ring) |>.trans_eq ?_
        rw [show αb / (1 + ω_upper ^ 3) * (8 * c3) * ((cwzB + 1) * czxB * (1 + ω_upper ^ 3)) =
            αb * (8 * c3 * (cwzB + 1) * czxB) * ((1 + ω_upper ^ 3) / (1 + ω_upper ^ 3)) by ring,
          div_self hDu_pos.ne', mul_one]
      exact hstep.trans h8'

theorem rateC1_le_brosBaseC1_upper {σ_f1 σ_f1Max σ_g1 σ_g1Max σ_g2 σ_g2Max ω_P ω_upper
    σ_S0 σ_S2 Λ_S K_S0 K_S2 K_ΛS : ℝ}
    (hω : 1 ≤ ω_P) (hω_up : ω_P ≤ ω_upper) (hΛ_nn : 0 ≤ Λ_S)
    (hf1_nn : 0 ≤ σ_f1) (hf1_le : σ_f1 ≤ σ_f1Max)
    (hg1_nn : 0 ≤ σ_g1) (hg1_le : σ_g1 ≤ σ_g1Max)
    (hg2_nn : 0 ≤ σ_g2) (hg2_le : σ_g2 ≤ σ_g2Max)
    (hKS0 : σ_S0 ^ 2 ≤ K_S0 * ω_P) (hKS2 : σ_S2 ^ 2 ≤ K_S2 * ω_P)
    (hKΛ : Λ_S ≤ K_ΛS * (1 + ω_P ^ 3)) :
    M.rateC1 (M.brosBaseC1Factor K_S2 * Real.sqrt ω_upper) M.brosBaseC2 M.brosBaseC3
        ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S ≤
      M.brosBaseC1 σ_f1Max σ_g1Max σ_g2Max K_S0 K_S2 K_ΛS * (1 + ω_upper) * (1 + ω_P ^ 4) := by
  let c1b := M.brosBaseC1Factor K_S2; let c1 := c1b * Real.sqrt ω_upper
  let c2 := M.brosBaseC2; let c3 := M.brosBaseC3
  let KS0 := max K_S0 0; let KS2 := max K_S2 0; let KΛ := max K_ΛS 0
  let cy1B := 8 * c1b / M.μ_g * σ_g1Max ^ 2
  let barS0B := KS0 + 4 * KΛ * M.L_f0 ^ 2 / M.μ_g ^ 2
  let cz1B := 8 * c2 / M.μ_g * barS0B + 2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * cy1B
  let cwzB := 2 * (σ_g2Max ^ 2 + M.L_g1 ^ 2)
  let swB := σ_f1Max ^ 2 + cwzB * (M.L_f0 ^ 2 / M.μ_g ^ 2)
  have hμ := M.μ_g_pos; have hCxY := M.CxY_pos; have hCxZ := M.CxZ_pos
  have hc1b := M.brosBaseC1Factor_pos K_S2; have hc2 := M.brosBaseC2_pos
  have hc3 := M.brosBaseC3_pos
  have hω_pos : 0 < ω_P := lt_of_lt_of_le zero_lt_one hω
  have hωu : 1 ≤ ω_upper := hω.trans hω_up
  have hωu_pos : 0 < ω_upper := lt_of_lt_of_le zero_lt_one hωu
  have hsqrt_pos : 0 < Real.sqrt ω_upper := Real.sqrt_pos.2 hωu_pos
  have hsqrt_le : Real.sqrt ω_upper ≤ ω_upper := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hωu_pos.le ?_
    rw [Real.sq_sqrt hωu_pos.le]; nlinarith only [hωu]
  have hc1_pos : 0 < c1 := mul_pos hc1b hsqrt_pos
  have hKS0_nn : 0 ≤ KS0 := le_max_right _ _; have hKS2_nn : 0 ≤ KS2 := le_max_right _ _
  have hKΛ_nn : 0 ≤ KΛ := le_max_right _ _
  have hω_le_ω3 : ω_P ≤ ω_P ^ 3 := by nlinarith only [hω, sq_nonneg (ω_P - 1)]
  have hω2_le_ω3 : ω_P ^ 2 ≤ ω_P ^ 3 := by nlinarith only [hω, sq_nonneg (ω_P - 1)]
  have hω3_le_P4 : ω_P ^ 3 ≤ 1 + ω_P ^ 4 := by nlinarith only [hω, sq_nonneg (ω_P - 1)]
  have hω2_le_P4 := hω2_le_ω3.trans hω3_le_P4
  have hω_le_P4 := hω_le_ω3.trans hω3_le_P4
  have hP4_ge1 : 1 ≤ 1 + ω_P ^ 4 := by linarith only [pow_nonneg hω_pos.le 4]
  have hU1_ge1 : 1 ≤ 1 + ω_upper := by linarith only [hωu_pos]
  have hωu_le_U1 : ω_upper ≤ 1 + ω_upper := by linarith only
  have hPU_ge1 : 1 ≤ (1 + ω_upper) * (1 + ω_P ^ 4) := by nlinarith only [hU1_ge1, hP4_ge1]
  have hcy1B_nn : 0 ≤ cy1B := by dsimp only [cy1B]; positivity
  have hbarS0B_nn : 0 ≤ barS0B := by dsimp only [barS0B]; positivity
  have hcz1B_nn : 0 ≤ cz1B := by dsimp only [cz1B]; positivity
  have hcwzB_nn : 0 ≤ cwzB := by dsimp only [cwzB]; positivity
  have hswB_nn : 0 ≤ swB := by dsimp only [swB]; positivity
  have hf1_sq : σ_f1 ^ 2 ≤ σ_f1Max ^ 2 := pow_le_pow_left₀ hf1_nn hf1_le 2
  have hg1_sq : σ_g1 ^ 2 ≤ σ_g1Max ^ 2 := pow_le_pow_left₀ hg1_nn hg1_le 2
  have hg2_sq : σ_g2 ^ 2 ≤ σ_g2Max ^ 2 := pow_le_pow_left₀ hg2_nn hg2_le 2
  have hCY1_le : M.CY1 c1 ω_P σ_g1 ≤ cy1B * (1 + ω_upper) * ω_P ^ 2 := by
    rw [CY1_def, sigmaYSq_def]; dsimp only [cy1B, c1]
    have hω_le_sq : ω_P ≤ ω_P ^ 2 := by nlinarith only [hω]
    have h1 : Real.sqrt ω_upper * σ_g1 ^ 2 * ω_P ≤ (1 + ω_upper) * σ_g1Max ^ 2 * ω_P ^ 2 :=
      mul_le_mul (mul_le_mul (hsqrt_le.trans hωu_le_U1) hg1_sq (sq_nonneg _) (by positivity))
        hω_le_sq hω_pos.le (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * c1b / M.μ_g)
    exact (h2.trans_eq (by ring)).trans_eq' (by ring)
  have hbarS0_le : M.barSigmaS0Sq σ_S0 Λ_S ≤ barS0B * ω_P ^ 3 := by
    rw [barSigmaS0Sq_def]; dsimp only [barS0B]
    have h1 := (hKS0.trans (mul_le_mul_of_nonneg_right (le_max_left K_S0 0) hω_pos.le)).trans
      (mul_le_mul_of_nonneg_left hω_le_ω3 hKS0_nn)
    have h2 : Λ_S ≤ 2 * KΛ * ω_P ^ 3 :=
      (hKΛ.trans (mul_le_mul_of_nonneg_right (le_max_left K_ΛS 0) (by positivity))).trans
        ((mul_le_mul_of_nonneg_left (by linarith only [one_le_pow₀ hω (n := 3)] :
          1 + ω_P ^ 3 ≤ 2 * ω_P ^ 3) hKΛ_nn).trans_eq (by ring))
    have h3 : 2 * Λ_S * M.L_f0 ^ 2 / M.μ_g ^ 2 ≤ 4 * KΛ * M.L_f0 ^ 2 / M.μ_g ^ 2 * ω_P ^ 3 := by
      have hm := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * M.L_f0 ^ 2 / M.μ_g ^ 2)
      exact (hm.trans_eq (by ring)).trans_eq' (by ring)
    linarith only [h1, h3, show (KS0 + 4 * KΛ * M.L_f0 ^ 2 / M.μ_g ^ 2) * ω_P ^ 3 =
      KS0 * ω_P ^ 3 + 4 * KΛ * M.L_f0 ^ 2 / M.μ_g ^ 2 * ω_P ^ 3 by ring]
  have hCZ1_le : M.CZ1 c1 c2 ω_P σ_g1 σ_S0 σ_S2 Λ_S ≤ cz1B * (1 + ω_upper) * ω_P ^ 3 := by
    rw [CZ1_def]; dsimp only [cz1B]
    have hσ_le : σ_S2 ^ 2 ≤ KS2 * ω_P :=
      hKS2.trans (mul_le_mul_of_nonneg_right (le_max_left K_S2 0) hω_pos.le)
    have h9 : 9 * M.BZY ^ 2 + σ_S2 ^ 2 ≤ (9 * M.BZY ^ 2 + KS2) * ω_P := by
      have : 9 * M.BZY ^ 2 ≤ 9 * M.BZY ^ 2 * ω_P := le_mul_of_one_le_right (by positivity) hω
      linarith only [this, hσ_le]
    have hCY1_nn : 0 ≤ M.CY1 c1 ω_P σ_g1 := by rw [CY1_def, sigmaYSq_def]; positivity
    have ht1 : 8 * c2 / M.μ_g * M.barSigmaS0Sq σ_S0 Λ_S ≤
        8 * c2 / M.μ_g * barS0B * (1 + ω_upper) * ω_P ^ 3 := by
      have h0 : 8 * c2 / M.μ_g * M.barSigmaS0Sq σ_S0 Λ_S ≤ 8 * c2 / M.μ_g * barS0B * ω_P ^ 3 :=
        (mul_le_mul_of_nonneg_left hbarS0_le (by positivity : 0 ≤ 8 * c2 / M.μ_g)).trans_eq
          (by ring)
      exact h0.trans (by
        rw [show 8 * c2 / M.μ_g * barS0B * (1 + ω_upper) * ω_P ^ 3 =
            (8 * c2 / M.μ_g * barS0B * ω_P ^ 3) * (1 + ω_upper) by ring]
        exact le_mul_of_one_le_right (by positivity) hU1_ge1)
    have ht2 : 2 * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 * M.CY1 c1 ω_P σ_g1 ≤
        2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * cy1B * (1 + ω_upper) * ω_P ^ 3 :=
      (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h9 zero_le_two)
        (sq_nonneg M.μ_g)) hCY1_le hCY1_nn (by positivity)).trans_eq (by ring)
    linarith only [ht1, ht2,
      show (8 * c2 / M.μ_g * barS0B + 2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * cy1B) *
          (1 + ω_upper) * ω_P ^ 3 =
        8 * c2 / M.μ_g * barS0B * (1 + ω_upper) * ω_P ^ 3 +
          2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * cy1B * (1 + ω_upper) * ω_P ^ 3 by ring]
  have hcwz_le : M.cwZ ω_P σ_g2 ≤ cwzB * ω_P := by
    rw [cwZ_def, lambdaY_def]; dsimp only [cwzB]
    nlinarith only [hω, hg2_sq, sq_nonneg M.L_g1]
  have hsw_le : M.sigmaWSq ω_P σ_f1 σ_g2 ≤ swB * ω_P := by
    rw [sigmaWSq_def]; dsimp only [swB]
    have h1 := hf1_sq.trans (le_mul_of_one_le_right (sq_nonneg _) hω)
    have h2 := mul_le_mul_of_nonneg_right hcwz_le (by positivity : 0 ≤ M.L_f0 ^ 2 / M.μ_g ^ 2)
    linarith only [h1, h2, show (σ_f1Max ^ 2 + cwzB * (M.L_f0 ^ 2 / M.μ_g ^ 2)) * ω_P =
      σ_f1Max ^ 2 * ω_P + cwzB * ω_P * (M.L_f0 ^ 2 / M.μ_g ^ 2) by ring]
  have hCZ1_nn : 0 ≤ M.CZ1 c1 c2 ω_P σ_g1 σ_S0 σ_S2 Λ_S := by
    rw [CZ1_def, CY1_def]
    have := sigmaYSq_nonneg (zero_le_one.trans hω) σ_g1
    have := M.barSigmaS0Sq_nonneg σ_S0 hΛ_nn; positivity
  let core := 2 * (M.CxY * cy1B + M.CxZ * cz1B) + c3 * cwzB * cz1B + c3 * swB
  have hAh1_le : M.Ah1 c1 c2 c3 ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S ≤
      core * (1 + ω_upper) * (1 + ω_P ^ 4) := by
    rw [Ah1_def, B1_def]; dsimp only [core]
    have ht1 : M.CxY * M.CY1 c1 ω_P σ_g1 ≤ M.CxY * cy1B * (1 + ω_upper) * (1 + ω_P ^ 4) :=
      (mul_le_mul_of_nonneg_left hCY1_le hCxY.le).trans
        (by rw [show M.CxY * (cy1B * (1 + ω_upper) * ω_P ^ 2) =
                M.CxY * cy1B * (1 + ω_upper) * ω_P ^ 2 by ring]
            exact mul_le_mul_of_nonneg_left hω2_le_P4 (by positivity))
    have ht2 : M.CxZ * M.CZ1 c1 c2 ω_P σ_g1 σ_S0 σ_S2 Λ_S ≤
        M.CxZ * cz1B * (1 + ω_upper) * (1 + ω_P ^ 4) :=
      (mul_le_mul_of_nonneg_left hCZ1_le hCxZ.le).trans
        (by rw [show M.CxZ * (cz1B * (1 + ω_upper) * ω_P ^ 3) =
                M.CxZ * cz1B * (1 + ω_upper) * ω_P ^ 3 by ring]
            exact mul_le_mul_of_nonneg_left hω3_le_P4 (by positivity))
    have ht3 : c3 * M.cwZ ω_P σ_g2 * M.CZ1 c1 c2 ω_P σ_g1 σ_S0 σ_S2 Λ_S ≤
        c3 * cwzB * cz1B * (1 + ω_upper) * (1 + ω_P ^ 4) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hcwz_le hc3.le) hCZ1_le hCZ1_nn
        (by positivity)).trans
        (by rw [show c3 * (cwzB * ω_P) * (cz1B * (1 + ω_upper) * ω_P ^ 3) =
                c3 * cwzB * cz1B * (1 + ω_upper) * ω_P ^ 4 by ring]
            exact mul_le_mul_of_nonneg_left (by linarith only [hP4_ge1]) (by positivity))
    have ht4 : c3 * M.sigmaWSq ω_P σ_f1 σ_g2 ≤ c3 * swB * (1 + ω_upper) * (1 + ω_P ^ 4) :=
      (mul_le_mul_of_nonneg_left hsw_le hc3.le).trans
        (by rw [show c3 * (swB * ω_P) = (c3 * swB * ω_P) * 1 by ring]
            have h0 : (c3 * swB * ω_P) * 1 ≤ (c3 * swB * ω_P) * (1 + ω_upper) :=
              mul_le_mul_of_nonneg_left hU1_ge1 (by positivity)
            have h1 : (c3 * swB * ω_P) * (1 + ω_upper) =
                c3 * swB * (1 + ω_upper) * ω_P := by ring
            rw [h1] at h0
            exact h0.trans (mul_le_mul_of_nonneg_left hω_le_P4 (by positivity)))
    linarith only [ht1, ht2, ht3, ht4,
      show (2 * (M.CxY * cy1B + M.CxZ * cz1B) + c3 * cwzB * cz1B + c3 * swB) *
          (1 + ω_upper) * (1 + ω_P ^ 4) =
        2 * (M.CxY * cy1B * (1 + ω_upper) * (1 + ω_P ^ 4) +
          M.CxZ * cz1B * (1 + ω_upper) * (1 + ω_P ^ 4)) +
          c3 * cwzB * cz1B * (1 + ω_upper) * (1 + ω_P ^ 4) +
          c3 * swB * (1 + ω_upper) * (1 + ω_P ^ 4) by ring]
  rw [rateC1_def, brosBaseC1_def]; dsimp only
  have hcore_nn : 0 ≤ core := by dsimp only [core]; positivity
  rw [mul_assoc (6 * core + 1)]
  refine max_le ?_ ?_
  · exact (mul_le_mul_of_nonneg_left hAh1_le (by norm_num : (0 : ℝ) ≤ 6)).trans (by
      rw [show 6 * (core * (1 + ω_upper) * (1 + ω_P ^ 4)) =
          (6 * core) * ((1 + ω_upper) * (1 + ω_P ^ 4)) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hcore_nn]) (by positivity))
  · exact hPU_ge1.trans (le_mul_of_one_le_left (by positivity : 0 ≤ (1 + ω_upper) * (1 + ω_P ^ 4))
      (by linarith only [hcore_nn] : (1 : ℝ) ≤ 6 * core + 1))

theorem rateC0_le_brosBaseC0_upper {σ_g2 σ_g2Max ω_P ω_upper σ_S2 K_S2 errY0 errZ0 errH0 Δ₀
    eY eZ eH d0 : ℝ} (hω : 1 ≤ ω_P) (hω_up : ω_P ≤ ω_upper)
    (hg2_nn : 0 ≤ σ_g2) (hg2_le : σ_g2 ≤ σ_g2Max) (hKS2 : σ_S2 ^ 2 ≤ K_S2 * ω_P)
    (heY₀ : 0 ≤ eY) (heY : eY ≤ errY0) (heZ₀ : 0 ≤ eZ) (heZ : eZ ≤ errZ0)
    (heH : eH ≤ errH0) (hd0 : d0 ≤ Δ₀) :
    M.rateC0 (M.brosBaseC1Factor K_S2 * Real.sqrt ω_upper) M.brosBaseC2 M.brosBaseC3
        ω_P σ_g2 σ_S2 eY eZ eH d0 ≤
      M.brosBaseC0 σ_g2Max K_S2 errY0 errZ0 errH0 Δ₀ * (1 + ω_upper ^ 2) * (1 + ω_P ^ 2) := by
  let c1b := M.brosBaseC1Factor K_S2; let c1 := c1b * Real.sqrt ω_upper
  let c2 := M.brosBaseC2; let c3 := M.brosBaseC3
  let KS2 := max K_S2 0; let eYB := max errY0 0; let eZB := max errZ0 0
  let eHB := max errH0 0; let d0B := max Δ₀ 0
  let cy0B := M.CY0 c1b eYB
  let cz0B := 4 / (c2 * M.μ_g) * eZB + 2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * cy0B
  let ah0B := (1 / c3) * eHB + 2 * (M.CxY * cy0B + M.CxZ * cz0B)
  let ah2B := c3 * (2 * (σ_g2Max ^ 2 + M.L_g1 ^ 2)) * cz0B
  have hμ := M.μ_g_pos; have hCxY := M.CxY_pos; have hCxZ := M.CxZ_pos
  have hc1b := M.brosBaseC1Factor_pos K_S2; have hc2 := M.brosBaseC2_pos
  have hc3 := M.brosBaseC3_pos
  have hω_pos : 0 < ω_P := lt_of_lt_of_le zero_lt_one hω
  have hsqrt_ge1 : 1 ≤ Real.sqrt ω_upper := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hω.trans hω_up)
  have hc1_pos : 0 < c1 := mul_pos hc1b (lt_of_lt_of_le zero_lt_one hsqrt_ge1)
  have hKS2_nn : 0 ≤ KS2 := le_max_right _ _; have heYB_nn : 0 ≤ eYB := le_max_right _ _
  have heZB_nn : 0 ≤ eZB := le_max_right _ _; have heHB_nn : 0 ≤ eHB := le_max_right _ _
  have hd0B_nn : 0 ≤ d0B := le_max_right _ _
  have hP2_ge1 : 1 ≤ 1 + ω_P ^ 2 := by nlinarith only [hω_pos]
  have hω_le_P2 : ω_P ≤ 1 + ω_P ^ 2 := by nlinarith only [sq_nonneg (ω_P - 1)]
  have hcy0B_nn : 0 ≤ cy0B := by dsimp only [cy0B]; rw [CY0_def]; positivity
  have hcz0B_nn : 0 ≤ cz0B := by dsimp only [cz0B]; positivity
  have hah0B_nn : 0 ≤ ah0B := by dsimp only [ah0B]; positivity
  have hah2B_nn : 0 ≤ ah2B := by dsimp only [ah2B]; positivity
  have hCY0_le : M.CY0 c1 eY ≤ cy0B := by
    rw [CY0_def]; dsimp only [cy0B]; rw [CY0_def]
    have hinv : 4 / (c1 * M.μ_g) ≤ 4 / (c1b * M.μ_g) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc1b.le hsqrt_ge1) hμ.le)
    exact mul_le_mul hinv (heY.trans (le_max_left _ _)) heY₀ (by positivity)
  have hCZ0_le : M.CZ0 c1 c2 σ_S2 eY eZ ≤ cz0B * ω_P := by
    rw [CZ0_def]; dsimp only [cz0B]
    have hσ_le : σ_S2 ^ 2 ≤ KS2 * ω_P :=
      hKS2.trans (mul_le_mul_of_nonneg_right (le_max_left K_S2 0) hω_pos.le)
    have h9 : 9 * M.BZY ^ 2 + σ_S2 ^ 2 ≤ (9 * M.BZY ^ 2 + KS2) * ω_P := by
      have : 9 * M.BZY ^ 2 ≤ 9 * M.BZY ^ 2 * ω_P := le_mul_of_one_le_right (by positivity) hω
      linarith only [this, hσ_le]
    have ht1 : 4 / (c2 * M.μ_g) * eZ ≤ 4 / (c2 * M.μ_g) * eZB * ω_P :=
      (mul_le_mul_of_nonneg_left (heZ.trans (le_max_left _ _)) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hω)
    have hCY0_nn : 0 ≤ M.CY0 c1 eY := by rw [CY0_def]; positivity
    have ht2 : 2 * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 * M.CY0 c1 eY ≤
        2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * cy0B * ω_P :=
      (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h9 zero_le_two)
        (sq_nonneg M.μ_g)) hCY0_le hCY0_nn (by positivity)).trans_eq (by ring)
    linarith only [ht1, ht2,
      show (4 / (c2 * M.μ_g) * eZB + 2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * cy0B) * ω_P =
        4 / (c2 * M.μ_g) * eZB * ω_P +
          2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * cy0B * ω_P by ring]
  have hAh0_le : M.Ah0 c1 c2 c3 σ_S2 eY eZ eH ≤ ah0B * (1 + ω_P ^ 2) := by
    rw [Ah0_def, B0_def]; dsimp only [ah0B]
    have ht1 : (1 / c3) * eH ≤ (1 / c3) * eHB * (1 + ω_P ^ 2) :=
      (mul_le_mul_of_nonneg_left (heH.trans (le_max_left _ _)) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hP2_ge1)
    have ht2 : M.CxY * M.CY0 c1 eY ≤ M.CxY * cy0B * (1 + ω_P ^ 2) :=
      (mul_le_mul_of_nonneg_left hCY0_le hCxY.le).trans
        (le_mul_of_one_le_right (by positivity) hP2_ge1)
    have ht3 : M.CxZ * M.CZ0 c1 c2 σ_S2 eY eZ ≤ M.CxZ * cz0B * (1 + ω_P ^ 2) :=
      (mul_le_mul_of_nonneg_left hCZ0_le hCxZ.le).trans
        (by rw [show M.CxZ * (cz0B * ω_P) = M.CxZ * cz0B * ω_P by ring]
            exact mul_le_mul_of_nonneg_left hω_le_P2 (by positivity))
    linarith only [ht1, ht2, ht3,
      show ((1 / c3) * eHB + 2 * (M.CxY * cy0B + M.CxZ * cz0B)) * (1 + ω_P ^ 2) =
        (1 / c3) * eHB * (1 + ω_P ^ 2) +
          2 * (M.CxY * cy0B * (1 + ω_P ^ 2) + M.CxZ * cz0B * (1 + ω_P ^ 2)) by ring]
  have hAh2_le : M.Ah2 c1 c2 c3 ω_P σ_g2 σ_S2 eY eZ ≤ ah2B * (1 + ω_P ^ 2) := by
    rw [Ah2_def]; dsimp only [ah2B]
    have hg2_sq : σ_g2 ^ 2 ≤ σ_g2Max ^ 2 := pow_le_pow_left₀ hg2_nn hg2_le 2
    have hcwz_le : M.cwZ ω_P σ_g2 ≤ 2 * (σ_g2Max ^ 2 + M.L_g1 ^ 2) * ω_P := by
      rw [cwZ_def, lambdaY_def]; nlinarith only [hω, hg2_sq, sq_nonneg M.L_g1]
    have hCZ0_nn : 0 ≤ M.CZ0 c1 c2 σ_S2 eY eZ := by rw [CZ0_def, CY0_def]; positivity
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hcwz_le hc3.le) hCZ0_le hCZ0_nn
      (by positivity)
    exact hprod.trans
      (by rw [show c3 * (2 * (σ_g2Max ^ 2 + M.L_g1 ^ 2) * ω_P) * (cz0B * ω_P) =
              c3 * (2 * (σ_g2Max ^ 2 + M.L_g1 ^ 2)) * cz0B * ω_P ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left (by linarith only [hP2_ge1]) (by positivity))
  have hle1 : M.rateC0 c1 c2 c3 ω_P σ_g2 σ_S2 eY eZ eH d0 ≤
      M.brosBaseC0 σ_g2Max K_S2 errY0 errZ0 errH0 Δ₀ * (1 + ω_P ^ 2) := by
    rw [rateC0_def, brosBaseC0_def]; dsimp only
    refine max_le ?_ ?_
    · have hd_le := (hd0.trans (le_max_left _ _)).trans (le_mul_of_one_le_right hd0B_nn hP2_ge1)
      linarith only [mul_le_mul_of_nonneg_left hd_le (by norm_num : (0 : ℝ) ≤ 10),
        mul_le_mul_of_nonneg_left hAh0_le (by norm_num : (0 : ℝ) ≤ 6),
        mul_le_mul_of_nonneg_left hAh2_le (by norm_num : (0 : ℝ) ≤ 6),
        show (10 * d0B + 6 * ah0B + 6 * ah2B + 1) * (1 + ω_P ^ 2) =
          10 * (d0B * (1 + ω_P ^ 2)) + 6 * (ah0B * (1 + ω_P ^ 2)) +
            6 * (ah2B * (1 + ω_P ^ 2)) + (1 + ω_P ^ 2) by ring, hP2_ge1]
    · have hsum_nn : 0 ≤ 10 * d0B + 6 * ah0B + 6 * ah2B := by positivity
      nlinarith only [hsum_nn, hP2_ge1]
  refine hle1.trans ?_
  rw [mul_right_comm]
  exact le_mul_of_one_le_right (mul_nonneg (M.brosBaseC0_pos _ _ _ _ _ _).le (by positivity))
    (by have := sq_nonneg ω_upper; linarith only [this])

end UniformModelHelpers

end BilevelSmoothModel

end Papers.arxiv_2605_10288

end
