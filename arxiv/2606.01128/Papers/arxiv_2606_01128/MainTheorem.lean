module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tehila Dahan, Bassel Hamoud, Roie Reshef,
   Martin Jaggi, Kfir Y. Levy, "Local MixVR: Breaking the Communication-Sample Dependence in
   Distributed Learning", arXiv:2606.01128v1, https://arxiv.org/abs/2606.01128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01128.Defs
public import Papers.arxiv_2606_01128.ErrorBound
public import Papers.arxiv_2606_01128.ExpectationBounds
import Papers.arxiv_2606_01128.Smoothness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main convergence theorem for Local MixVR (`arXiv:2606.01128v1`, Theorem 3.2)

This module proves the unmodified headline **Theorem 3.2 (`thm:final`,
`main.tex:649-656,1263-1283`)** with the exact step size `theoremFinalEta` (`main.tex:651`),
both in the exact explicit constant form of `main.tex:1281` (`theorem_final_explicit`) and in
the uniform-constant `O(·)` form of `main.tex:653` (`theorem_final`).
-/

public section

open MeasureTheory Finset InnerProductSpace Cslib.MachineLearning
open scoped RealInnerProductSpace NNReal Gradient

namespace Papers.arxiv_2606_01128

/-! ### Main Theorem 3.2 (`thm:final`, `main.tex:649-656,1263-1283`) -/

section MainTheorem

/-- Exact step size `η` prescribed in **Theorem 3.2 (`thm:final`, `main.tex:651`)**. -/
@[expose] noncomputable def theoremFinalEta (L σ σ_L D₁ : ℝ) (M R K : ℕ) : ℝ :=
  let K_loc := kLoc (1 / 2 : ℝ) K
  let T := R * (K_loc + 1)
  min (1 / (8 * L * (T : ℝ)))
    (D₁ / (Real.sqrt 6 * (T : ℝ) * Real.sqrt (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2) *
      Real.sqrt (2 * (K_loc : ℝ) + 3 * (T : ℝ) / (M : ℝ))))

/-- Helper: when `η = 0`, every iterate of Algorithm 3 remains at `x₀`. -/
private theorem bxAvg_eq_x0_of_eta_zero {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (t : ℕ) :
    bxAvg g K_loc hKavg (etaSched 0) β_fn γ_fn x₀ S t = x₀ := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hrun : ∀ n : ℕ,
      (∀ i : Fin M, (localMixVRRun g K_loc hKavg (etaSched 0) β_fn γ_fn x₀ S n).x i = x₀) ∧
      (∀ i : Fin M, (localMixVRRun g K_loc hKavg (etaSched 0) β_fn γ_fn x₀ S n).bx i = x₀) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ m ih =>
      by_cases hmT : m < T
      · by_cases hsync : isSync K_loc (m + 1)
        · have havg_x : (M : ℝ)⁻¹ • ∑ j : Fin M,
              (localMixVRRun g K_loc hKavg (etaSched 0) β_fn γ_fn x₀ S m).x j = x₀ := by
            simp only [ih.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul ℝ M x₀, smul_smul, inv_mul_cancel₀ hMr, one_smul]
          have havg_bx : (M : ℝ)⁻¹ • ∑ j : Fin M,
              (localMixVRRun g K_loc hKavg (etaSched 0) β_fn γ_fn x₀ S m).bx j = x₀ := by
            simp only [ih.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul ℝ M x₀, smul_smul, inv_mul_cancel₀ hMr, one_smul]
          have hx_m1 : ∀ i : Fin M,
              (localMixVRRun g K_loc hKavg (etaSched 0) β_fn γ_fn x₀ S (m + 1)).x i = x₀ :=
            fun i => by
              rw [localMixVRRun_succ_of_lt _ _ _ _ _ _ _ _ hmT,
                localMixVRStep_x_of_isSync _ _ _ _ _ _ hsync, etaSched_zero, zero_smul, sub_zero,
                havg_x]
          refine ⟨hx_m1, fun i => ?_⟩
          rw [localMixVRRun_succ_of_lt _ _ _ _ _ _ _ _ hmT,
            localMixVRStep_bx_of_isSync _ _ _ _ _ _ hsync,
            ← localMixVRRun_succ_of_lt _ _ _ _ _ _ _ _ hmT, hx_m1 i, havg_bx, ← add_smul,
            add_sub_cancel, one_smul]
        · refine ⟨fun i => ?_, fun i => ?_⟩
          · rw [localMixVRRun_succ_of_lt _ _ _ _ _ _ _ _ hmT,
              localMixVRStep_x_of_not_isSync _ _ _ _ _ _ hsync, mu2SgdStep_snd_fst,
              etaSched_zero, zero_smul, sub_zero, ih.1 i]
          · rw [localMixVRRun_succ_of_lt _ _ _ _ _ _ _ _ hmT,
              localMixVRStep_bx_of_not_isSync _ _ _ _ _ _ hsync, mu2SgdStep_fst,
              etaSched_zero, zero_smul, sub_zero, ih.1 i, ih.2 i, ← add_smul, add_sub_cancel,
              one_smul]
      · simp_rw [localMixVRRun_succ_of_not_lt _ _ _ _ _ _ _ _ hmT]
        exact ih
  rw [bxAvg_eq_avg]
  simp only [bxIter_eq_run, (hrun (t - 1)).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ M x₀, smul_smul, inv_mul_cancel₀ hMr, one_smul]

/-- Pure real-algebra final step for `theorem_final_explicit`: substitutes `η = theoremFinalEta`
into `4 D₁² / (η T²) + 24 η (σ² + 16 σ_L² D₁²) W` and bounds it by the exact explicit expression
of `main.tex:1281`. -/
private theorem theorem_final_algebra_aux {M R K : ℕ} (hM : 0 < M) (hR : 1 ≤ R) (hK : 1 ≤ K)
    {L σ σ_L D₁ : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hσL : 0 ≤ σ_L) (hD1_pos : 0 < D₁) :
    let K_loc := kLoc (1 / 2 : ℝ) K
    let T := R * (K_loc + 1)
    let W : ℝ := 2 * (K_loc : ℝ) + 3 * (T : ℝ) / (M : ℝ)
    let η := theoremFinalEta L σ σ_L D₁ M R K
    4 * D₁ ^ 2 / (η * (T : ℝ) ^ 2) + 24 * η * (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2) * W ≤
      64 * L * D₁ ^ 2 / ((K : ℝ) * (R : ℝ)) +
        8 * D₁ * (σ + 4 * σ_L * D₁) *
          (5 / (Real.sqrt (K : ℝ) * (R : ℝ)) + 6 / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) := by
  intro K_loc T W η
  have hT : 1 ≤ T := Nat.mul_pos hR (Nat.succ_pos K_loc)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  set Ssig : ℝ := Real.sqrt (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2)
  have hSsig_pos : 0 < Ssig := Real.sqrt_pos.2 (by positivity)
  have hW_pos : 0 < W := by positivity
  have hsqrtW_pos : 0 < Real.sqrt W := Real.sqrt_pos.2 hW_pos
  have hsqrt6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  set η₁ : ℝ := 1 / (8 * L * (T : ℝ))
  set η₂ : ℝ := D₁ / (Real.sqrt 6 * (T : ℝ) * Ssig * Real.sqrt W)
  have hη_eq : η = min η₁ η₂ := rfl
  have hη₁_pos : 0 < η₁ := by positivity
  have hη₂_pos : 0 < η₂ := by positivity
  have hη_le2 : η ≤ η₂ := min_le_right _ _
  have hinv_min : 1 / η ≤ 1 / η₁ + 1 / η₂ := by
    rcases le_total η₁ η₂ with hle | hle
    · rw [hη_eq, min_eq_left hle]; linarith [show 0 ≤ 1 / η₂ by positivity]
    · rw [hη_eq, min_eq_right hle]; linarith [show 0 ≤ 1 / η₁ by positivity]
  have hterm1 :
      4 * D₁ ^ 2 / (η * (T : ℝ) ^ 2) ≤
        32 * L * D₁ ^ 2 / (T : ℝ) + 4 * Real.sqrt 6 * D₁ * Ssig * Real.sqrt W / (T : ℝ) := by
    have hre : 4 * D₁ ^ 2 / (η * (T : ℝ) ^ 2) = (4 * D₁ ^ 2 / (T : ℝ) ^ 2) * (1 / η) := by ring
    rw [hre]
    have hmul := mul_le_mul_of_nonneg_left hinv_min (by positivity : 0 ≤ 4 * D₁ ^ 2 / (T : ℝ) ^ 2)
    have hsimp : (4 * D₁ ^ 2 / (T : ℝ) ^ 2) * (1 / η₁ + 1 / η₂) =
        32 * L * D₁ ^ 2 / (T : ℝ) + 4 * Real.sqrt 6 * D₁ * Ssig * Real.sqrt W / (T : ℝ) := by
      simp only [η₁, η₂]; field_simp; ring
    linarith only [hmul, hsimp]
  have hterm2 :
      24 * η * (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2) * W ≤
        4 * Real.sqrt 6 * D₁ * Ssig * Real.sqrt W / (T : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hη_le2
      (by positivity : 0 ≤ 24 * (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2) * W)
    have hSsq : σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2 = Ssig ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have h6 : (24 : ℝ) / Real.sqrt 6 = 4 * Real.sqrt 6 := by
      rw [div_eq_iff hsqrt6_pos.ne']
      have hsq6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
      linarith [show 4 * Real.sqrt 6 * Real.sqrt 6 = 4 * (Real.sqrt 6 * Real.sqrt 6) by ring]
    have hsimp : η₂ * (24 * (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2) * W) =
        4 * Real.sqrt 6 * D₁ * Ssig * Real.sqrt W / (T : ℝ) := by
      have hlhs : η₂ * (24 * (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2) * W) =
          D₁ / (Real.sqrt 6 * (T : ℝ) * Ssig * Real.sqrt W) *
            (24 * Ssig ^ 2 * Real.sqrt W ^ 2) := by
        simp only [η₂]; rw [hSsq, Real.sq_sqrt hW_pos.le]
      rw [hlhs]
      have hstep : D₁ / (Real.sqrt 6 * (T : ℝ) * Ssig * Real.sqrt W) *
          (24 * Ssig ^ 2 * Real.sqrt W ^ 2) =
          (24 / Real.sqrt 6) * D₁ * Ssig * Real.sqrt W / (T : ℝ) := by field_simp
      rw [hstep, h6]
    have hre_lhs : 24 * η * (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2) * W =
        η * (24 * (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2) * W) := by ring
    linarith only [hmul, hsimp, hre_lhs]
  have hSsig_le : Ssig ≤ σ + 4 * σ_L * D₁ := by
    have hcross : 0 ≤ σ * σ_L * D₁ := by positivity
    have hsq : σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2 ≤ (σ + 4 * σ_L * D₁) ^ 2 := by nlinarith
    calc Ssig ≤ Real.sqrt ((σ + 4 * σ_L * D₁) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = σ + 4 * σ_L * D₁ := Real.sqrt_sq (by positivity)
  have hsqrt6W : Real.sqrt 6 * Real.sqrt W ≤
      2 * Real.sqrt (3 * (K_loc : ℝ)) + 3 * Real.sqrt (2 * (T : ℝ) / (M : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    have hsplit : 6 * W = 12 * (K_loc : ℝ) + 18 * (T : ℝ) / (M : ℝ) := by simp only [W]; ring
    rw [hsplit]
    have hsubadd : Real.sqrt (12 * (K_loc : ℝ) + 18 * (T : ℝ) / (M : ℝ)) ≤
        Real.sqrt (12 * (K_loc : ℝ)) + Real.sqrt (18 * (T : ℝ) / (M : ℝ)) := by
      have h1 : 0 ≤ Real.sqrt (12 * (K_loc : ℝ)) := Real.sqrt_nonneg _
      have h2 : 0 ≤ Real.sqrt (18 * (T : ℝ) / (M : ℝ)) := Real.sqrt_nonneg _
      rw [← Real.sqrt_sq (add_nonneg h1 h2)]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    have h12 : Real.sqrt (12 * (K_loc : ℝ)) = 2 * Real.sqrt (3 * (K_loc : ℝ)) := by
      rw [show 12 * (K_loc : ℝ) = 2 ^ 2 * (3 * (K_loc : ℝ)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h18 : Real.sqrt (18 * (T : ℝ) / (M : ℝ)) = 3 * Real.sqrt (2 * (T : ℝ) / (M : ℝ)) := by
      rw [show 18 * (T : ℝ) / (M : ℝ) = 3 ^ 2 * (2 * (T : ℝ) / (M : ℝ)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    linarith only [hsubadd, h12, h18]
  have hT_ge : (K : ℝ) * (R : ℝ) / 2 ≤ (T : ℝ) := by
    have hKR := mul_le_mul_of_nonneg_left (kLoc_half_add_one_ge K) hRpos.le
    have hTcast : (T : ℝ) = (R : ℝ) * ((K_loc : ℝ) + 1) := by simp only [T]; push_cast; rfl
    linarith only [hKR, hTcast]
  have hKloc_le : (K_loc : ℝ) ≤ (K : ℝ) / 2 := kLoc_half_le_half K
  have hopt_le : 32 * L * D₁ ^ 2 / (T : ℝ) ≤ 64 * L * D₁ ^ 2 / ((K : ℝ) * (R : ℝ)) := by
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 32 * L * D₁ ^ 2)
      (by positivity : 0 < (K : ℝ) * (R : ℝ) / 2) hT_ge
    have h2 : 32 * L * D₁ ^ 2 / ((K : ℝ) * (R : ℝ) / 2) =
        64 * L * D₁ ^ 2 / ((K : ℝ) * (R : ℝ)) := by field_simp; ring
    linarith only [h1, h2]
  have hloc_term : 2 * Real.sqrt (3 * (K_loc : ℝ)) / (T : ℝ) ≤
      5 / (Real.sqrt (K : ℝ) * (R : ℝ)) := by
    have hsqrt_le : Real.sqrt (3 * (K_loc : ℝ)) ≤ Real.sqrt (3 * (K : ℝ) / 2) :=
      Real.sqrt_le_sqrt (by linarith only [hKloc_le])
    have hnum : 2 * Real.sqrt (3 * (K_loc : ℝ)) / (T : ℝ) ≤
        2 * Real.sqrt (3 * (K : ℝ) / 2) / ((K : ℝ) * (R : ℝ) / 2) :=
      (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hTpos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hT_ge)
    refine hnum.trans ?_
    have h6_le : Real.sqrt 6 ≤ 5 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hre : 2 * Real.sqrt (3 * (K : ℝ) / 2) / ((K : ℝ) * (R : ℝ) / 2) =
        2 * Real.sqrt 6 / (Real.sqrt (K : ℝ) * (R : ℝ)) := by
      have h1 : Real.sqrt (3 * (K : ℝ) / 2) = Real.sqrt 6 * Real.sqrt (K : ℝ) / 2 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 6 * Real.sqrt (K : ℝ) / 2)]
        congr 1
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hKpos.le]
        ring
      rw [h1, div_eq_div_iff (by positivity) (by positivity)]
      calc 2 * (Real.sqrt 6 * Real.sqrt (K : ℝ) / 2) * (Real.sqrt (K : ℝ) * (R : ℝ))
          = Real.sqrt 6 * (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) * (R : ℝ) := by ring
        _ = Real.sqrt 6 * (K : ℝ) * (R : ℝ) := by rw [Real.mul_self_sqrt hKpos.le]
        _ = 2 * Real.sqrt 6 * ((K : ℝ) * (R : ℝ) / 2) := by ring
    rw [hre]
    exact div_le_div_of_nonneg_right (by linarith only [h6_le]) (by positivity)
  have hstat_term : 3 * Real.sqrt (2 * (T : ℝ) / (M : ℝ)) / (T : ℝ) ≤
      6 / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)) := by
    have hre : 3 * Real.sqrt (2 * (T : ℝ) / (M : ℝ)) / (T : ℝ) =
        3 * Real.sqrt 2 / Real.sqrt ((M : ℝ) * (T : ℝ)) := by
      have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hMpos
      have h1 : Real.sqrt (2 * (T : ℝ) / (M : ℝ)) =
          Real.sqrt 2 * Real.sqrt (T : ℝ) / Real.sqrt (M : ℝ) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
      have h2 : Real.sqrt ((M : ℝ) * (T : ℝ)) = Real.sqrt (M : ℝ) * Real.sqrt (T : ℝ) :=
        Real.sqrt_mul hMpos.le (T : ℝ)
      rw [h1, h2, div_eq_div_iff (by positivity) (by positivity)]
      calc 3 * (Real.sqrt 2 * Real.sqrt (T : ℝ) / Real.sqrt (M : ℝ)) *
              (Real.sqrt (M : ℝ) * Real.sqrt (T : ℝ))
          = 3 * Real.sqrt 2 * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) *
              (Real.sqrt (M : ℝ) / Real.sqrt (M : ℝ)) := by ring
        _ = 3 * Real.sqrt 2 * (T : ℝ) := by
            rw [Real.mul_self_sqrt hTpos.le, div_self hsqrtM_pos.ne', mul_one]
    rw [hre]
    have hMT_ge : (M : ℝ) * (K : ℝ) * (R : ℝ) / 2 ≤ (M : ℝ) * (T : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hT_ge hMpos.le
      linarith only [h, show (M : ℝ) * ((K : ℝ) * (R : ℝ) / 2) = (M : ℝ) * (K : ℝ) * (R : ℝ) / 2
        by ring]
    have hsqrt_MT : Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)) / Real.sqrt 2 ≤
        Real.sqrt ((M : ℝ) * (T : ℝ)) := by
      rw [← Real.sqrt_div (by positivity)]
      exact Real.sqrt_le_sqrt hMT_ge
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * Real.sqrt 2)
      (by positivity : 0 < Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)) / Real.sqrt 2) hsqrt_MT
    have h2 : 3 * Real.sqrt 2 / (Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)) / Real.sqrt 2) =
        6 / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)) := by
      rw [div_div_eq_mul_div, show 3 * Real.sqrt 2 * Real.sqrt 2 =
          3 * (Real.sqrt 2 * Real.sqrt 2) by ring, Real.mul_self_sqrt (by norm_num)]
      norm_num
    linarith only [h1, h2]
  have hstat_comb :
      8 * D₁ * Ssig * (Real.sqrt 6 * Real.sqrt W) / (T : ℝ) ≤
        8 * D₁ * (σ + 4 * σ_L * D₁) *
          (5 / (Real.sqrt (K : ℝ) * (R : ℝ)) +
            6 / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) := by
    have h1 : 8 * D₁ * Ssig * (Real.sqrt 6 * Real.sqrt W) / (T : ℝ) =
        8 * D₁ * Ssig * ((Real.sqrt 6 * Real.sqrt W) / (T : ℝ)) := by ring
    rw [h1]
    have h2 : (Real.sqrt 6 * Real.sqrt W) / (T : ℝ) ≤
        5 / (Real.sqrt (K : ℝ) * (R : ℝ)) +
          6 / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)) := by
      have ha := div_le_div_of_nonneg_right hsqrt6W hTpos.le
      rw [add_div] at ha
      linarith only [ha, hloc_term, hstat_term]
    calc 8 * D₁ * Ssig * ((Real.sqrt 6 * Real.sqrt W) / (T : ℝ))
        ≤ 8 * D₁ * (σ + 4 * σ_L * D₁) * ((Real.sqrt 6 * Real.sqrt W) / (T : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSsig_le (by positivity))
            (by positivity)
      _ ≤ 8 * D₁ * (σ + 4 * σ_L * D₁) *
            (5 / (Real.sqrt (K : ℝ) * (R : ℝ)) +
              6 / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hcomb_terms :
      4 * Real.sqrt 6 * D₁ * Ssig * Real.sqrt W / (T : ℝ) +
        4 * Real.sqrt 6 * D₁ * Ssig * Real.sqrt W / (T : ℝ) =
      8 * D₁ * Ssig * (Real.sqrt 6 * Real.sqrt W) / (T : ℝ) := by ring
  linarith only [hterm1, hterm2, hopt_le, hstat_comb, hcomb_terms]

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Z]

/-- **Theorem 3.2 (`thm:final`, `main.tex:649-656 & 1281`) — explicit constants**:
Let `f(x) = E_{z ∼ D}[f(x; z)]` be convex with global minimizer `xStar`, satisfying
`eq:bounded-variance` (`σ > 0`) and `eq:Main` (`L > 0`, implying `eq:sigmal` with `σ_L ∈ [0, L]`).
Running Local MixVR (Algorithm 3) for `R ≥ 1` communication rounds with `M ≥ 1` workers,
`K ≥ 1` steps per round, `α = 1/2` (`K_loc = ⌊K/2⌋`, `K_avg = ⌈K/2⌉`, `T = R (K_loc + 1)`),
`β_t = 1/t`, `γ_t = 2/(t+2)`, and `η_t = t · η` with the **exact** `η` of `main.tex:651` yields:
`E[f(x̄_T)] - f(xStar) ≤ 64 L D_1² / (K R) + 8 D_1 (σ + 4 σ_L D_1) (5 / (√K R) + 6 / √(M K R))`. -/
theorem theorem_final_explicit {M R K : ℕ} (hM : 0 < M) (hR : 1 ≤ R) (hK : 1 ≤ K)
    {D : Measure Z} [IsProbabilityMeasure D] {f_stoch : E → Z → ℝ} {L : ℝ≥0} {x₀ xStar : E}
    {σ σ_L : ℝ} (hL : 0 < (L : ℝ)) (hσ : 0 < σ) (hσL : 0 ≤ σ_L)
    (hf_meas : Measurable (Function.uncurry f_stoch))
    (hg_meas : Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x))
    (hdiff : ∀ z, Differentiable ℝ (fun u => f_stoch u z))
    (hLip : ∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x))
    (hf0 : Integrable (fun z => f_stoch x₀ z) D)
    (hg0 : MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D)
    (hconv : ConvexOn ℝ Set.univ (trueRisk f_stoch D))
    (hmin : ∀ y, trueRisk f_stoch D xStar ≤ trueRisk f_stoch D y)
    (hvar : ∀ x, ∫ z, ‖∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hsigL : ∀ x y, ∫ z, ‖(∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x) -
        (∇ (fun u => f_stoch u z) y - ∇ (trueRisk f_stoch D) y)‖ ^ 2 ∂D ≤
      σ_L ^ 2 * ‖x - y‖ ^ 2) :
    let K_loc := kLoc (1 / 2 : ℝ) K
    let K_avg := kAvg (1 / 2 : ℝ) K
    let T := R * (K_loc + 1)
    let D₁ := ‖x₀ - xStar‖
    let η := theoremFinalEta (L : ℝ) σ σ_L D₁ M R K
    ∫ S, deltaGlobal (fun x z => ∇ (fun u => f_stoch u z) x) (trueRisk f_stoch D) xStar
          K_loc (kLoc_half_pos_kAvg hK) (etaSched η) betaSched gammaSched x₀ S T
        ∂sampleMeasure T M K_avg D ≤
      64 * (L : ℝ) * D₁ ^ 2 / ((K : ℝ) * (R : ℝ)) +
        8 * D₁ * (σ + 4 * σ_L * D₁) *
          (5 / (Real.sqrt (K : ℝ) * (R : ℝ)) + 6 / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) := by
  intro K_loc K_avg T D₁ η
  have hKavg : 0 < K_avg := kLoc_half_pos_kAvg hK
  have hT : 1 ≤ T := Nat.mul_pos hR (Nat.succ_pos K_loc)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set g : E → Z → E := fun x z => ∇ (fun u => f_stoch u z) x
  set f : E → ℝ := trueRisk f_stoch D
  -- Handle degenerate initial condition `D₁ = 0` (`x₀ = xStar`, so `η = 0` and `Δ_T = 0`)
  by_cases hD0 : D₁ = 0
  · have hx0 : x₀ = xStar := sub_eq_zero.1 (norm_eq_zero.1 hD0)
    have hη0 : η = 0 := by
      simp only [η, theoremFinalEta, hD0, zero_div]
      exact min_eq_right (by positivity)
    have hzero : ∀ S : SampleSpace T M K_avg Z,
        deltaGlobal g f xStar K_loc hKavg (etaSched η) betaSched gammaSched x₀ S T = 0 :=
          fun S => by
      rw [deltaGlobal_eq_sub, hη0, bxAvg_eq_x0_of_eta_zero hM, hx0, sub_self]
    simp_rw [hzero, integral_zero, hD0]
    norm_num
  · -- Non-degenerate case `D₁ > 0`
    have hD1_pos : 0 < D₁ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hD0)
    set Ssig : ℝ := Real.sqrt (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2)
    set W : ℝ := 2 * (K_loc : ℝ) + 3 * (T : ℝ) / (M : ℝ)
    have hSsig_pos : 0 < Ssig := Real.sqrt_pos.2 (by positivity)
    have hW_pos : 0 < W := by positivity
    set η₁ : ℝ := 1 / (8 * (L : ℝ) * (T : ℝ))
    set η₂ : ℝ := D₁ / (Real.sqrt 6 * (T : ℝ) * Ssig * Real.sqrt W)
    have hη₁_pos : 0 < η₁ := by positivity
    have hη₂_pos : 0 < η₂ := by positivity
    have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
    have hη_le1 : η ≤ η₁ := min_le_left _ _
    have hη_le2 : η ≤ η₂ := min_le_right _ _
    have hη2L : η ≤ 1 / (2 * (L : ℝ) * (T : ℝ)) :=
      hη_le1.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
    have hηk : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)) := by
      intro k hk1 hkT
      refine hη2L.trans ?_
      have hkT_R : (k : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 hkT.le
      gcongr
    have hf_diff : Differentiable ℝ f := differentiable_trueRisk hf_meas hg_meas hdiff hLip hf0 hg0
    have hLipF : LipschitzWith L (∇ f) :=
      lipschitzWith_gradient_trueRisk hf_meas hg_meas hdiff hLip hf0 hg0
    -- Step 1: apply tight Lemma F.1 (`lemma_regret_bound_tight`)
    have hreg := lemma_regret_bound_tight hT hM hL hconv hf_diff hLipF hmin hg_meas hLip hg0
      K_loc hKavg hη_pos hη2L betaSched
    -- Step 2: bound each `τ ∈ Icc 1 T` error term via `lemma_error_bound_for_main`
    have herr_step : ∀ τ ∈ Finset.Icc 1 T,
        (M : ℝ)⁻¹ * ∑ i : Fin M,
            (τ : ℝ) ^ 2 *
              ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2
                ∂sampleMeasure T M K_avg D ≤
          4 * (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2) * W := by
      intro τ hτ
      have hτ1 := (Finset.mem_Icc.1 hτ).1
      have hτT := (Finset.mem_Icc.1 hτ).2
      have hτT_R : (τ : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 hτT
      set Wτ : ℝ := 2 * (K_loc : ℝ) + 3 * (τ : ℝ) / (M : ℝ)
      have hWτ_le : Wτ ≤ W := by
        simp only [Wτ, W]
        have : 3 * (τ : ℝ) / (M : ℝ) ≤ 3 * (T : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hMpos.le
        linarith
      have hWτ_nn : 0 ≤ Wτ := by positivity
      -- Verify `σ_L² η² τ² Wτ ≤ 1 / 96` from `η ≤ η₂`
      have hcond : σ_L ^ 2 * η ^ 2 * (τ : ℝ) ^ 2 * Wτ ≤ 1 / 96 := by
        have hSsq : 16 * σ_L ^ 2 * D₁ ^ 2 ≤ Ssig ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg σ]
        have hηsq : η ^ 2 ≤ D₁ ^ 2 / (6 * (T : ℝ) ^ 2 * Ssig ^ 2 * W) := by
          have h1 := pow_le_pow_left₀ hη_pos.le hη_le2 2
          rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
            Real.sq_sqrt hW_pos.le] at h1
          exact h1
        have hτsq : (τ : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg τ) hτT_R 2
        have h1 : σ_L ^ 2 * η ^ 2 * (τ : ℝ) ^ 2 * Wτ ≤
            σ_L ^ 2 * (D₁ ^ 2 / (6 * (T : ℝ) ^ 2 * Ssig ^ 2 * W)) * (T : ℝ) ^ 2 * W := by
          gcongr
        refine h1.trans ?_
        have hdenom_pos : 0 < 6 * (T : ℝ) ^ 2 * Ssig ^ 2 * W := by positivity
        have hre : σ_L ^ 2 * (D₁ ^ 2 / (6 * (T : ℝ) ^ 2 * Ssig ^ 2 * W)) * (T : ℝ) ^ 2 * W =
            (σ_L ^ 2 * D₁ ^ 2) / (6 * Ssig ^ 2) := by field_simp
        rw [hre, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hbd := lemma_error_bound_for_main hM hK hL hf_meas hg_meas hdiff hLip hf0 hg0
        hconv hmin hvar hsigL hη_pos hηk hτ1 hτT hcond
      exact hbd.trans (mul_le_mul_of_nonneg_left hWτ_le (by positivity))
    -- Step 3: combine Step 1 and Step 2 into `Δ_T ≤ 2 D₁² / (η T²) + 24 η (σ² + 16 σ_L² D₁²) W`
    have hstep3 :
        ∫ S, deltaGlobal g f xStar K_loc hKavg (etaSched η) betaSched gammaSched x₀ S T
            ∂sampleMeasure T M K_avg D ≤
          4 * D₁ ^ 2 / (η * (T : ℝ) ^ 2) + 24 * η * (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2) * W := by
      have hsum_err :
          ∑ τ ∈ Finset.Icc 1 T, (M : ℝ)⁻¹ * ∑ i : Fin M,
              (τ : ℝ) ^ 2 *
                ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2
                  ∂sampleMeasure T M K_avg D ≤
            (T : ℝ) * (4 * (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2) * W) := by
        have h := Finset.sum_le_sum herr_step
        simpa only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using h
      have hswap :
          6 * η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
              (τ : ℝ) ^ 2 *
                ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2
                  ∂sampleMeasure T M K_avg D =
            (6 * η / (T : ℝ)) * ∑ τ ∈ Finset.Icc 1 T, (M : ℝ)⁻¹ * ∑ i : Fin M,
              (τ : ℝ) ^ 2 *
                ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2
                  ∂sampleMeasure T M K_avg D := by
        rw [Finset.sum_comm, ← Finset.mul_sum]; ring
      have hmul_err := mul_le_mul_of_nonneg_left hsum_err (by positivity : 0 ≤ 6 * η / (T : ℝ))
      have hsimp_err : (6 * η / (T : ℝ)) * ((T : ℝ) * (4 * (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2) * W)) =
          24 * η * (σ ^ 2 + 16 * σ_L ^ 2 * D₁ ^ 2) * W := by field_simp; ring
      have hD_le : 2 * D₁ ^ 2 / (η * (T : ℝ) ^ 2) ≤ 4 * D₁ ^ 2 / (η * (T : ℝ) ^ 2) := by
        have : 0 ≤ D₁ ^ 2 / (η * (T : ℝ) ^ 2) := by positivity
        linarith [show 2 * D₁ ^ 2 / (η * (T : ℝ) ^ 2) = 2 * (D₁ ^ 2 / (η * (T : ℝ) ^ 2)) by ring,
          show 4 * D₁ ^ 2 / (η * (T : ℝ) ^ 2) = 4 * (D₁ ^ 2 / (η * (T : ℝ) ^ 2)) by ring]
      linarith [hreg.1, hreg.2]
    -- Step 4: substitute `η = theoremFinalEta` via `theorem_final_algebra_aux`
    exact hstep3.trans (theorem_final_algebra_aux hM hR hK hL hσ hσL hD1_pos)

/-- **Theorem 3.2 (`thm:final`, `main.tex:649-656`) — uniform constant `O(·)` form**:
with `σ̃ = σ + 4 σ_L D_1 = Θ(σ + σ_L D_1)` and universal constant `C = 64`,
`Δ_T ≤ 64 (L D_1² / (K R) + σ̃ D_1 / (K^{1/2} R) + σ̃ D_1 / √(M K R))`. -/
theorem theorem_final {M R K : ℕ} (hM : 0 < M) (hR : 1 ≤ R) (hK : 1 ≤ K)
    {D : Measure Z} [IsProbabilityMeasure D] {f_stoch : E → Z → ℝ} {L : ℝ≥0} {x₀ xStar : E}
    {σ σ_L : ℝ} (hL : 0 < (L : ℝ)) (hσ : 0 < σ) (hσL : 0 ≤ σ_L)
    (hf_meas : Measurable (Function.uncurry f_stoch))
    (hg_meas : Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x))
    (hdiff : ∀ z, Differentiable ℝ (fun u => f_stoch u z))
    (hLip : ∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x))
    (hf0 : Integrable (fun z => f_stoch x₀ z) D)
    (hg0 : MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D)
    (hconv : ConvexOn ℝ Set.univ (trueRisk f_stoch D))
    (hmin : ∀ y, trueRisk f_stoch D xStar ≤ trueRisk f_stoch D y)
    (hvar : ∀ x, ∫ z, ‖∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hsigL : ∀ x y, ∫ z, ‖(∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x) -
        (∇ (fun u => f_stoch u z) y - ∇ (trueRisk f_stoch D) y)‖ ^ 2 ∂D ≤
      σ_L ^ 2 * ‖x - y‖ ^ 2) :
    let K_loc := kLoc (1 / 2 : ℝ) K
    let K_avg := kAvg (1 / 2 : ℝ) K
    let T := R * (K_loc + 1)
    let D₁ := ‖x₀ - xStar‖
    let σ_tilde := σ + 4 * σ_L * D₁
    let η := theoremFinalEta (L : ℝ) σ σ_L D₁ M R K
    ∫ S, deltaGlobal (fun x z => ∇ (fun u => f_stoch u z) x) (trueRisk f_stoch D) xStar
          K_loc (kLoc_half_pos_kAvg hK) (etaSched η) betaSched gammaSched x₀ S T
        ∂sampleMeasure T M K_avg D ≤
      64 * ((L : ℝ) * D₁ ^ 2 / ((K : ℝ) * (R : ℝ)) +
        σ_tilde * D₁ / (Real.sqrt (K : ℝ) * (R : ℝ)) +
        σ_tilde * D₁ / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) := by
  intro K_loc K_avg T D₁ σ_tilde η
  have h := theorem_final_explicit hM hR hK hL hσ hσL hf_meas hg_meas hdiff hLip hf0 hg0
    hconv hmin hvar hsigL
  dsimp only at h
  refine h.trans ?_
  have ht1 : 0 ≤ σ_tilde * D₁ / (Real.sqrt (K : ℝ) * (R : ℝ)) := by positivity
  have ht2 : 0 ≤ σ_tilde * D₁ / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)) := by positivity
  have hre : 8 * D₁ * σ_tilde *
      (5 / (Real.sqrt (K : ℝ) * (R : ℝ)) + 6 / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) =
      40 * (σ_tilde * D₁ / (Real.sqrt (K : ℝ) * (R : ℝ))) +
        48 * (σ_tilde * D₁ / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) := by ring
  dsimp only [D₁, σ_tilde] at ht1 ht2 hre ⊢
  linarith only [ht1, ht2, hre, show 64 * ((L : ℝ) * ‖x₀ - xStar‖ ^ 2 / ((K : ℝ) * (R : ℝ))) =
    64 * (L : ℝ) * ‖x₀ - xStar‖ ^ 2 / ((K : ℝ) * (R : ℝ)) by ring]

end MainTheorem

end Papers.arxiv_2606_01128
