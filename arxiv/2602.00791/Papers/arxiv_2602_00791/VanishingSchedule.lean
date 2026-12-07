module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahryar Zehtabi, Dong-Jun Han, Seyyedali
   Hosseinalipour, Christopher Brinton, "Sporadic Gradient Tracking over Directed Graphs: A
   Theoretical Perspective on Decentralized Federated Learning", arXiv:2602.00791 (v1),
   https://arxiv.org/abs/2602.00791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00791.Convergence
public import Papers.arxiv_2602_00791.ScheduleCaps

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Horizon-Indexed Vanishing Convergence (`Corollary 4.11`) for `Spod-GT`

Explicit finite-horizon `O(1 / √(K + 1))` convergence rate bound and asymptotic vanishing
stationarity gap as the horizon `K → ∞` (`Corollary 4.11`) under `η_i^(0) = Θ(1 / √(K + 1))`,
`p_i ≥ 1 - c_p / √(K + 1)`, and `B_i ≥ D_i / (1 + D_i c_B / √(K + 1))` for `arXiv:2602.00791v1`.

## Main declarations

* `corollary_vanishing_schedule`: `Corollary 4.11` finite-horizon `O(1 / √(K + 1))` bound
  (`Eq. (19)`) and zero stationarity-gap limit (`Eq. (20)`).

## Source correspondence

Corresponds to `example_paper.tex` (`Corollary 4.11`,
`Eqs. (19)–(20)`).

## Formalization Notes

* Uses repaired `Theorem 4.10` (`convergence_constantLR`), `LossDescentConstraints`
  (`lossDescent_constraints_sharp`), and `consensusErrVec_zero_one_le`, retaining the explicit
  `O(ρ̂_{0,A} ς_0^(0) / √(K + 1)) + O(ς_0^(0) / (K + 1))` initial model-consensus transient from
  repaired `Lemma C.3` (`psi01Sharp`). See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section Corollary411

/-- `Corollary 4.11`: under horizon-indexed schedules `η_i^(0) ∈ [c_lo / √(K+1), c_hi / √(K+1)]`,
`p_i ≥ 1 - c_p / √(K+1)`, `B_i ≥ D_i / (1 + D_i c_B / √(K+1))`, and valid communication
probabilities `p̂`, for all `K ≥ K₀` the Cesàro optimality error obeys the explicit
`O(1 / √(K + 1))` finite-horizon bound (`Eq. (19)`) and vanishes as `K → ∞` (`Eq. (20)`). -/
theorem corollary_vanishing_schedule {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P)
    {M : MixingGraph m} (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)
    (hbdd : BddBelow (Set.range (globalF P)))
    (Ω : ℕ → Type*) [∀ K, MeasurableSpace (Ω K)] (μ : ∀ K, Measure (Ω K))
    (S : ∀ K, SpodGTProcess P M (μ K))
    (hD : ∀ K i, (S K).D i = (S 0).D i)
    (hσ₀ : ∀ K i, (S K).σ₀ i = (S 0).σ₀ i)
    (hσ₁ : ∀ K i, (S K).σ₁ i = (S 0).σ₁ i)
    (hpHat_eq : ∀ K i j, (S K).pHat i j = (S 0).pHat i j)
    (hx₀ : ∀ K, (S K).x₀ = (S 0).x₀)
    (hA : rhoTildeA (S 0) R_A < 1) (hB : rhoTildeB (S 0) R_B < 1)
    {Γ₂ : ℝ} (hΓ₂ : 1 < Γ₂) {c_lo c_hi c_p c_B : ℝ}
    (hc_lo : 0 < c_lo) (hc_hi : c_lo ≤ c_hi) (hc_p : 0 ≤ c_p) (hc_B : 0 ≤ c_B)
    (hconst : ∀ K k i, (S K).η k i = (S K).η 0 i)
    (hη_lo : ∀ (K : ℕ) i, c_lo / Real.sqrt ((K : ℝ) + 1) ≤ (S K).η 0 i)
    (hη_hi : ∀ (K : ℕ) i, (S K).η 0 i ≤ c_hi / Real.sqrt ((K : ℝ) + 1))
    (hp_sched : ∀ (K : ℕ) i, 1 - c_p / Real.sqrt ((K : ℝ) + 1) ≤ (S K).p i)
    (hB_sched : ∀ (K : ℕ) i,
      ((S 0).D i : ℝ) / (1 + ((S 0).D i : ℝ) * c_B / Real.sqrt ((K : ℝ) + 1)) ≤ (S K).B i)
    (hpHat : ∀ K i j,
      rHatSharpB G (S K) (lossGamma1 (S K) R_B Γ₂) (max 2 (c_hi / c_lo + 1)) ≤ (S K).pHat i j) :
    ∃ (K₀ : ℕ) (C_opt C_model C_model_sp C_init C_1 C_2 : ℝ),
      0 < C_opt ∧ 0 < C_model ∧ 0 < C_model_sp ∧ 0 < C_init ∧ 0 ≤ C_1 ∧ 0 ≤ C_2 ∧
      (∀ K ≥ K₀, ((K : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (K + 1),
          ∫ ω, ‖globalGrad P (xBar (S K) r ω)‖ ^ 2 ∂(μ K) ≤
        C_opt * (globalF P (weightedAvg (phiHat (S 0)) (S 0).x₀) - FStar P) /
            Real.sqrt ((K : ℝ) + 1) +
          C_model * consensusErrVec (S K) 0 0 / ((K : ℝ) + 1) +
          C_model_sp * rho0A (S 0) * consensusErrVec (S K) 0 0 / Real.sqrt ((K : ℝ) + 1) +
          C_init * consensusErrVec (S K) 0 1 / ((K : ℝ) + 1) +
          C_1 * (avgFin (fun i ↦ (S 0).σ₀ i ^ 2 * (S K).p i) + 5 * avgFin (fun i ↦ G.δ₀ i ^ 2)) /
            Real.sqrt ((K : ℝ) + 1) +
          C_2 * (avgFin (fun i ↦ (S 0).σ₀ i ^ 2 * (S K).p i) + 5 * avgFin (fun i ↦ G.δ₀ i ^ 2)) /
            ((K : ℝ) + 1) ^ ((3 : ℝ) / 2)) ∧
      Tendsto (fun K : ℕ ↦ ((K : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (K + 1),
        ∫ ω, ‖globalGrad P (xBar (S K) r ω)‖ ^ 2 ∂(μ K)) atTop (𝓝 0) := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hL_pos : 0 < globalLip P := globalLip_pos (by have hm := M.hm; omega) P
  set Γ₃ : ℝ := max 2 (c_hi / c_lo + 1)
  have hΓ₂_pos : 0 < Γ₂ := zero_lt_one.trans hΓ₂
  have hΓ₃ : 1 < Γ₃ := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  have hΓ₃_pos : 0 < Γ₃ := zero_lt_one.trans hΓ₃
  have hΓ₃_ge : c_hi / c_lo ≤ Γ₃ := by linarith only [le_max_right (2 : ℝ) (c_hi / c_lo + 1)]
  obtain ⟨_, hlrMin_pos, _, _, _⟩ :=
    sched_lrBound_pos_and_le G (S 0) (S 0) R_A R_B hA hB (hpHat_eq 0) (hσ₁ 0)
  obtain ⟨hquadMax_pos, hmodMax_pos, hinitMax_pos, hsqMax_nn, hconstMax_nn, _⟩ :=
    sched_coeffs_pos_and_le G (S 0) (S 0) R_A R_B hA hB (hpHat_eq 0) (hσ₁ 0)
  have hq0_pos : 0 < qSharp (S 0) R_B Γ₂ Γ₃ := qSharp_pos (S 0) R_B hB hΓ₂ hΓ₃
  have hrem0_pos : 0 < remCoeff (S 0) R_B Γ₂ Γ₃ := remCoeff_pos (S 0) R_B hB hΓ₂ hΓ₃
  set lrLossMin : ℝ := min (schedLrBoundSharpMin (S 0) R_A R_B / Real.sqrt 2)
    (remCoeff (S 0) R_B Γ₂ Γ₃ / (4 * Γ₂ * schedQuadMax G (S 0) R_A R_B))
  have hlrLossMin_pos : 0 < lrLossMin := lt_min
    (div_pos hlrMin_pos (Real.sqrt_pos.mpr zero_lt_two))
    (div_pos hrem0_pos (mul_pos (mul_pos (by norm_num) hΓ₂_pos) hquadMax_pos))
  set phiMax0 := Matrix.maxVecEntry (phiHat (S 0))
  set wMin0 := Matrix.minVecEntry fun j ↦ phiHat (S 0) j * piHat (S 0) j
  set Γ₁_0 := lossGamma1 (S 0) R_B Γ₂
  have hΓ₁_0 : 1 < Γ₁_0 := one_lt_lossGamma1 (S 0) R_B hB hΓ₂
  have hphi0 := Matrix.maxVecEntry_pos_of_pos (phiHat_pos (S 0))
  have hwMin0_pos : 0 < wMin0 :=
    Matrix.minVecEntry_pos_of_pos fun j ↦ mul_pos (phiHat_pos (S 0) j) (piHat_pos (S 0) j)
  set cMin := min (min (1 / 2 : ℝ)
      (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        (m : ℝ) * wMin0 / (9 * Γ₁_0 * Γ₃ * phiMax0 * G.δ₁ i ^ 2)))
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      (m : ℝ) * wMin0 / (6 * Γ₁_0 * Γ₃ * phiMax0 * (S 0).σ₁ i ^ 2))
  have hcMin_pos : 0 < cMin := by
    refine lt_min (lt_min (by norm_num) ?_) ?_
    · rw [Finset.lt_inf'_iff]; intro i _; have := G.δ₁_pos i; positivity
    · rw [Finset.lt_inf'_iff]; intro i _; have := (S 0).σ₁_pos i; positivity
  set R_thresh : ℝ := max (c_p / cMin) (max (c_B / cMin) (2 * c_hi / lrLossMin)) + 1
  have hR_pos : 0 < R_thresh := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (R_thresh ^ 2)
  have hsqrt_ge : ∀ K ≥ K₀, R_thresh < Real.sqrt ((K : ℝ) + 1) := fun K hK ↦
    Real.lt_sqrt_of_sq_lt (hK₀.trans_le (by exact_mod_cast (by omega : K₀ ≤ K + 1)))
  have hrA0_pos : 0 < 1 - rhoTildeA (S 0) R_A := sub_pos.mpr hA
  set C_opt : ℝ := 1 / (qSharp (S 0) R_B Γ₂ Γ₃ * c_lo)
  set C_model : ℝ := schedConvInitModelLinNumMax (S 0) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃
  set C_model_sp : ℝ := ((globalLip P / 2) * (8 / (1 - rhoTildeA (S 0) R_A))) /
    (qSharp (S 0) R_B Γ₂ Γ₃ * c_lo)
  set C_init : ℝ := schedConvInitGTNumMax (S 0) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃
  set C_1 : ℝ := (schedConvConstNumMax (S 0) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃) * max c_B c_p
  set C_2 : ℝ := (schedConvSqNumMax (S 0) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃) *
    c_hi ^ 2 * max c_B c_p
  have hc_hi_pos : 0 < c_hi := hc_lo.trans_le hc_hi
  have hC_opt_pos : 0 < C_opt := by positivity
  have hC_model_pos : 0 < C_model := div_pos hmodMax_pos hq0_pos
  have hC_model_sp_pos : 0 < C_model_sp := by positivity
  have hC_init_pos : 0 < C_init := div_pos hinitMax_pos hq0_pos
  have hC_1_nn : 0 ≤ C_1 := mul_nonneg (div_nonneg hconstMax_nn hq0_pos.le) (by positivity)
  have hC_2_nn : 0 ≤ C_2 :=
    mul_nonneg (mul_nonneg (div_nonneg hsqMax_nn hq0_pos.le) (sq_nonneg _)) (by positivity)
  have hbound : ∀ K ≥ K₀, ((K : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (K + 1),
        ∫ ω, ‖globalGrad P (xBar (S K) r ω)‖ ^ 2 ∂(μ K) ≤
      C_opt * (globalF P (weightedAvg (phiHat (S 0)) (S 0).x₀) - FStar P) /
          Real.sqrt ((K : ℝ) + 1) +
        C_model * consensusErrVec (S K) 0 0 / ((K : ℝ) + 1) +
        C_model_sp * rho0A (S 0) * consensusErrVec (S K) 0 0 / Real.sqrt ((K : ℝ) + 1) +
        C_init * consensusErrVec (S K) 0 1 / ((K : ℝ) + 1) +
        C_1 * (avgFin (fun i ↦ (S 0).σ₀ i ^ 2 * (S K).p i) + 5 * avgFin (fun i ↦ G.δ₀ i ^ 2)) /
          Real.sqrt ((K : ℝ) + 1) +
        C_2 * (avgFin (fun i ↦ (S 0).σ₀ i ^ 2 * (S K).p i) + 5 * avgFin (fun i ↦ G.δ₀ i ^ 2)) /
          ((K : ℝ) + 1) ^ ((3 : ℝ) / 2) := fun K hK ↦ by
    have hRs := hsqrt_ge K hK
    have hs_pos : 0 < Real.sqrt ((K : ℝ) + 1) := hR_pos.trans hRs
    have hcp_le : c_p / Real.sqrt ((K : ℝ) + 1) ≤ cMin := by
      have h1 : c_p / cMin < Real.sqrt ((K : ℝ) + 1) :=
        lt_of_le_of_lt (le_max_left _ _) (by linarith only [hRs])
      exact (div_le_iff₀ hs_pos).mpr ((div_le_iff₀ hcMin_pos).mp h1.le |>.trans_eq (mul_comm _ _))
    have hcB_le : c_B / Real.sqrt ((K : ℝ) + 1) ≤ cMin := by
      have h1 : c_B / cMin < Real.sqrt ((K : ℝ) + 1) :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (by linarith only [hRs])
      exact (div_le_iff₀ hs_pos).mpr ((div_le_iff₀ hcMin_pos).mp h1.le |>.trans_eq (mul_comm _ _))
    have hchi_lt : c_hi / Real.sqrt ((K : ℝ) + 1) < lrLossMin := by
      have h1 : 2 * c_hi / lrLossMin < Real.sqrt ((K : ℝ) + 1) :=
        lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (by linarith only [hRs])
      have h2 : c_hi / lrLossMin < Real.sqrt ((K : ℝ) + 1) := by
        have hnn : 0 ≤ c_hi / lrLossMin := by positivity
        linarith only [h1, hnn, show 2 * c_hi / lrLossMin = 2 * (c_hi / lrLossMin) by ring]
      exact (div_lt_iff₀ hs_pos).mpr ((div_lt_iff₀ hlrLossMin_pos).mp h2 |>.trans_eq (mul_comm _ _))
    have hp_half : ∀ i, (1 / 2 : ℝ) ≤ (S K).p i := fun i ↦ by
      have hcm : cMin ≤ (1 / 2 : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
      linarith only [hp_sched K i, hcp_le, hcm]
    obtain ⟨⟨hphi_eq, hpi_eq⟩, hr0A_eq, _, _, _, hrTA_eq, hrTB_eq, _, _, _, _, hΓ₁_eq, hrem_eq,
        hq_eq⟩ := pHat_invariant_scalars R_A R_B (S K) (S 0) (hpHat_eq K) Γ₂ Γ₃
    have hlrMin_K := (sched_lrBound_pos_and_le G (S 0) (S K) R_A R_B hA hB
      (hpHat_eq K) (hσ₁ K)).2.2.2.1
    obtain ⟨hquad_K, hmod_le, hinit_le, hsq_le, hconst_le⟩ :=
      (sched_coeffs_pos_and_le G (S 0) (S K) R_A R_B hA hB
        (hpHat_eq K) (hσ₁ K)).2.2.2.2.2 hp_half
    have hhet_K : ∀ i, 1 / Γ₃ ≤ avgFin ((S K).η 0) / (S K).η 0 i := fun i ↦ by
      have havg_lo : c_lo / Real.sqrt ((K : ℝ) + 1) ≤ avgFin ((S K).η 0) := by
        rw [avgFin_def]
        calc c_lo / Real.sqrt ((K : ℝ) + 1)
            = (m : ℝ)⁻¹ * ((m : ℝ) * (c_lo / Real.sqrt ((K : ℝ) + 1))) := by
              field_simp [hm0.ne']
          _ = (m : ℝ)⁻¹ * ∑ _ : Fin m, c_lo / Real.sqrt ((K : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (m : ℝ)⁻¹ * ∑ j, (S K).η 0 j :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hη_lo K j)
                (inv_nonneg.mpr hm0.le)
      have hηi_pos : 0 < (S K).η 0 i := lt_of_lt_of_le (div_pos hc_lo hs_pos) (hη_lo K i)
      have hdiv_ge : c_lo / c_hi ≤ avgFin ((S K).η 0) / (S K).η 0 i :=
        calc c_lo / c_hi
            = (c_lo / Real.sqrt ((K : ℝ) + 1)) / (c_hi / Real.sqrt ((K : ℝ) + 1)) := by
              field_simp [hs_pos.ne']
          _ ≤ avgFin ((S K).η 0) / (S K).η 0 i :=
              div_le_div₀ ((div_pos hc_lo hs_pos).le.trans havg_lo) havg_lo hηi_pos (hη_hi K i)
      have hinv_le : 1 / Γ₃ ≤ c_lo / c_hi := by
        rw [div_le_div_iff₀ hΓ₃_pos hc_hi_pos, one_mul]
        calc c_hi = c_lo * (c_hi / c_lo) := by field_simp [hc_lo.ne']
          _ ≤ c_lo * Γ₃ := mul_le_mul_of_nonneg_left hΓ₃_ge hc_lo.le
      exact hinv_le.trans hdiv_ge
    have hp_K : ∀ i, 1 - (m : ℝ) * (@Matrix.minVecEntry (Fin m) _
          ⟨⟨0, by have hm := M.hm; omega⟩⟩ fun j ↦ phiHat (S K) j * piHat (S K) j) /
        (9 * lossGamma1 (S K) R_B Γ₂ * Γ₃ * (@Matrix.maxVecEntry (Fin m) _
          ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat (S K))) * G.δ₁ i ^ 2) ≤ (S K).p i :=
      fun i ↦ by
        rw [hphi_eq, hpi_eq, hΓ₁_eq]
        have hcm : cMin ≤ (m : ℝ) * wMin0 / (9 * Γ₁_0 * Γ₃ * phiMax0 * G.δ₁ i ^ 2) :=
          ((min_le_left _ _).trans (min_le_right _ _)).trans
            (Finset.inf'_le _ (Finset.mem_univ i))
        have h1 : c_p / Real.sqrt ((K : ℝ) + 1) ≤
            (m : ℝ) * wMin0 / (9 * Γ₁_0 * Γ₃ * phiMax0 * G.δ₁ i ^ 2) := hcp_le.trans hcm
        linarith only [hp_sched K i, h1]
    have hB_K : ∀ i, ((S K).D i : ℝ) / (1 + (m : ℝ) * (@Matrix.minVecEntry (Fin m) _
          ⟨⟨0, by have hm := M.hm; omega⟩⟩ fun j ↦ phiHat (S K) j * piHat (S K) j) /
        (6 * lossGamma1 (S K) R_B Γ₂ * Γ₃ * (@Matrix.maxVecEntry (Fin m) _
          ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat (S K))) * (S K).σ₁ i ^ 2) * (S K).D i) ≤
        (S K).B i := fun i ↦ by
      rw [hD K i, hσ₁ K i, hphi_eq, hpi_eq, hΓ₁_eq]
      have hcm : cMin ≤ (m : ℝ) * wMin0 / (6 * Γ₁_0 * Γ₃ * phiMax0 * (S 0).σ₁ i ^ 2) :=
        (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
      have h1 : c_B / Real.sqrt ((K : ℝ) + 1) ≤
          (m : ℝ) * wMin0 / (6 * Γ₁_0 * Γ₃ * phiMax0 * (S 0).σ₁ i ^ 2) := hcB_le.trans hcm
      have hden_le : 1 + ((S 0).D i : ℝ) * (m : ℝ) * wMin0 /
          (6 * Γ₁_0 * Γ₃ * phiMax0 * (S 0).σ₁ i ^ 2) ≥
          1 + ((S 0).D i : ℝ) * c_B / Real.sqrt ((K : ℝ) + 1) := by
        have h2 : ((S 0).D i : ℝ) * (c_B / Real.sqrt ((K : ℝ) + 1)) ≤
            ((S 0).D i : ℝ) * ((m : ℝ) * wMin0 / (6 * Γ₁_0 * Γ₃ * phiMax0 * (S 0).σ₁ i ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        linarith only [h2, show ((S 0).D i : ℝ) * c_B / Real.sqrt ((K : ℝ) + 1) =
            ((S 0).D i : ℝ) * (c_B / Real.sqrt ((K : ℝ) + 1)) by ring,
          show ((S 0).D i : ℝ) * ((m : ℝ) * wMin0 / (6 * Γ₁_0 * Γ₃ * phiMax0 * (S 0).σ₁ i ^ 2)) =
            ((S 0).D i : ℝ) * (m : ℝ) * wMin0 / (6 * Γ₁_0 * Γ₃ * phiMax0 * (S 0).σ₁ i ^ 2) by ring]
      have hdiv_le : ((S 0).D i : ℝ) / (1 + (m : ℝ) * wMin0 /
            (6 * Γ₁_0 * Γ₃ * phiMax0 * (S 0).σ₁ i ^ 2) * (S 0).D i) ≤
          ((S 0).D i : ℝ) / (1 + ((S 0).D i : ℝ) * c_B / Real.sqrt ((K : ℝ) + 1)) := by
        refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
        linarith only [hden_le, show (m : ℝ) * wMin0 /
            (6 * Γ₁_0 * Γ₃ * phiMax0 * (S 0).σ₁ i ^ 2) * ((S 0).D i : ℝ) =
          ((S 0).D i : ℝ) * (m : ℝ) * wMin0 / (6 * Γ₁_0 * Γ₃ * phiMax0 * (S 0).σ₁ i ^ 2) by ring]
      exact hdiv_le.trans (hB_sched K i)
    have hlrLoss_K : lrLossMin ≤ lrBoundLossSharp G (S K) R_A R_B Γ₂ Γ₃ := by
      rw [lrBoundLossSharp_def]
      refine le_min ((min_le_left _ _).trans (div_le_div_of_nonneg_right hlrMin_K
        (Real.sqrt_nonneg _))) ((min_le_right _ _).trans ?_)
      rw [hrem_eq]
      exact div_le_div_of_nonneg_left hrem0_pos.le
        (mul_pos (mul_pos (by norm_num) hΓ₂_pos)
          (quadLossCoeffSharp_pos G (S K) R_A R_B (by rw [hrTA_eq]; exact hA)
            (by rw [hrTB_eq]; exact hB)))
        (by gcongr)
    have hη_K : ∀ i, (S K).η 0 i < lrBoundLossSharp G (S K) R_A R_B Γ₂ Γ₃ := fun i ↦
      (hη_hi K i).trans_lt (hchi_lt.trans_le hlrLoss_K)
    have hconv := convergence_constantLR G (S K) R_A R_B hbdd
      (by rw [hrTA_eq]; exact hA) (by rw [hrTB_eq]; exact hB) hΓ₂ hΓ₃ (hconst K) hhet_K
      hp_K hB_K (hpHat K) hη_K K
    have hF_nn : 0 ≤ globalF P (weightedAvg (phiHat (S 0)) (S 0).x₀) - FStar P :=
      sub_nonneg.mpr (FStar_le P hbdd (weightedAvg (phiHat (S 0)) (S 0).x₀))
    have hmax_lo : c_lo / Real.sqrt ((K : ℝ) + 1) ≤ maxEta (S K) 0 :=
      (hη_lo K 0).trans (le_maxEta (S K) 0 0)
    have hmax_hi : maxEta (S K) 0 ≤ c_hi / Real.sqrt ((K : ℝ) + 1) := by
      rw [maxEta_def, Matrix.maxVecEntry_def]
      exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hη_hi K i
    have hk1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hs_pos : 0 < Real.sqrt ((K : ℝ) + 1) := hR_pos.trans hRs
    have hme_pos : 0 < maxEta (S K) 0 := lt_of_lt_of_le (div_pos hc_lo hs_pos) hmax_lo
    have hden_sqrt : qSharp (S 0) R_B Γ₂ Γ₃ * (c_lo * Real.sqrt ((K : ℝ) + 1)) ≤
        qSharp (S 0) R_B Γ₂ Γ₃ * maxEta (S K) 0 * ((K : ℝ) + 1) := by
      have h1 : c_lo * Real.sqrt ((K : ℝ) + 1) ≤ maxEta (S K) 0 * ((K : ℝ) + 1) := by
        calc c_lo * Real.sqrt ((K : ℝ) + 1)
            = (c_lo / Real.sqrt ((K : ℝ) + 1)) *
                (Real.sqrt ((K : ℝ) + 1) * Real.sqrt ((K : ℝ) + 1)) := by
              field_simp [hs_pos.ne']
          _ = (c_lo / Real.sqrt ((K : ℝ) + 1)) * ((K : ℝ) + 1) := by
              rw [Real.mul_self_sqrt hk1_pos.le]
          _ ≤ maxEta (S K) 0 * ((K : ℝ) + 1) := mul_le_mul_of_nonneg_right hmax_lo hk1_pos.le
      calc qSharp (S 0) R_B Γ₂ Γ₃ * (c_lo * Real.sqrt ((K : ℝ) + 1))
          ≤ qSharp (S 0) R_B Γ₂ Γ₃ * (maxEta (S K) 0 * ((K : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h1 hq0_pos.le
        _ = _ := by ring
    have hterm_opt : (globalF P (weightedAvg (phiHat (S K)) (S K).x₀) - FStar P) /
          (qSharp (S K) R_B Γ₂ Γ₃ * maxEta (S K) 0 * ((K : ℝ) + 1)) ≤
        C_opt * (globalF P (weightedAvg (phiHat (S 0)) (S 0).x₀) - FStar P) /
          Real.sqrt ((K : ℝ) + 1) := by
      rw [hphi_eq, hx₀ K, hq_eq]
      calc (globalF P (weightedAvg (phiHat (S 0)) (S 0).x₀) - FStar P) /
            (qSharp (S 0) R_B Γ₂ Γ₃ * maxEta (S K) 0 * ((K : ℝ) + 1))
          ≤ (globalF P (weightedAvg (phiHat (S 0)) (S 0).x₀) - FStar P) /
              (qSharp (S 0) R_B Γ₂ Γ₃ * (c_lo * Real.sqrt ((K : ℝ) + 1))) :=
            div_le_div_of_nonneg_left hF_nn (by positivity) hden_sqrt
        _ = C_opt * (globalF P (weightedAvg (phiHat (S 0)) (S 0).x₀) - FStar P) /
              Real.sqrt ((K : ℝ) + 1) := by
            dsimp only [C_opt]; field_simp [hq0_pos.ne', hc_lo.ne', hs_pos.ne']
    have hterm_model : convInitModelCoeff (S K) R_A R_B Γ₂ Γ₃ * consensusErrVec (S K) 0 0 /
          ((K : ℝ) + 1) ≤
        C_model * consensusErrVec (S K) 0 0 / ((K : ℝ) + 1) +
          C_model_sp * rho0A (S 0) * consensusErrVec (S K) 0 0 / Real.sqrt ((K : ℝ) + 1) := by
      rw [convInitModelCoeff_def, convInitModelSpNum_def, hr0A_eq, hrTA_eq, hq_eq]
      have hce0_nn := consensusErrVec_nonneg (S K) 0 0
      have hr0A_nn := rho0A_nonneg (S 0)
      have hsplit : (convInitModelLinNum (S K) R_A R_B +
            globalLip P / 2 * rho0A (S 0) * (8 / (1 - rhoTildeA (S 0) R_A)) / maxEta (S K) 0) /
            qSharp (S 0) R_B Γ₂ Γ₃ * consensusErrVec (S K) 0 0 / ((K : ℝ) + 1) =
          (convInitModelLinNum (S K) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃) *
              consensusErrVec (S K) 0 0 / ((K : ℝ) + 1) +
            ((globalLip P / 2) * (8 / (1 - rhoTildeA (S 0) R_A)) * rho0A (S 0) *
              consensusErrVec (S K) 0 0) /
              (qSharp (S 0) R_B Γ₂ Γ₃ * maxEta (S K) 0 * ((K : ℝ) + 1)) := by
        field_simp [hq0_pos.ne', hme_pos.ne', hk1_pos.ne']
      have hm_lin : (convInitModelLinNum (S K) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃) *
            consensusErrVec (S K) 0 0 / ((K : ℝ) + 1) ≤
          C_model * consensusErrVec (S K) 0 0 / ((K : ℝ) + 1) := by
        dsimp only [C_model]; gcongr
      have hm_sp : ((globalLip P / 2) * (8 / (1 - rhoTildeA (S 0) R_A)) * rho0A (S 0) *
            consensusErrVec (S K) 0 0) /
            (qSharp (S 0) R_B Γ₂ Γ₃ * maxEta (S K) 0 * ((K : ℝ) + 1)) ≤
          C_model_sp * rho0A (S 0) * consensusErrVec (S K) 0 0 / Real.sqrt ((K : ℝ) + 1) := by
        calc ((globalLip P / 2) * (8 / (1 - rhoTildeA (S 0) R_A)) * rho0A (S 0) *
              consensusErrVec (S K) 0 0) /
              (qSharp (S 0) R_B Γ₂ Γ₃ * maxEta (S K) 0 * ((K : ℝ) + 1))
            ≤ ((globalLip P / 2) * (8 / (1 - rhoTildeA (S 0) R_A)) * rho0A (S 0) *
                consensusErrVec (S K) 0 0) /
                (qSharp (S 0) R_B Γ₂ Γ₃ * (c_lo * Real.sqrt ((K : ℝ) + 1))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_sqrt
          _ = C_model_sp * rho0A (S 0) * consensusErrVec (S K) 0 0 /
                Real.sqrt ((K : ℝ) + 1) := by
              dsimp only [C_model_sp]; field_simp [hq0_pos.ne', hc_lo.ne', hs_pos.ne']
      rw [hsplit]
      exact add_le_add hm_lin hm_sp
    have hterm_init : convInitGTCoeff (S K) R_A R_B Γ₂ Γ₃ * consensusErrVec (S K) 0 1 /
          ((K : ℝ) + 1) ≤ C_init * consensusErrVec (S K) 0 1 / ((K : ℝ) + 1) := by
      rw [convInitGTCoeff_def, hq_eq]
      have hce_nn := consensusErrVec_nonneg (S K) 0 1
      dsimp only [C_init]; gcongr
    set avgNoise := avgFin (fun i ↦ (S 0).σ₀ i ^ 2 * (S K).p i) + 5 * avgFin (fun i ↦ G.δ₀ i ^ 2)
    have havgNoise_nn : 0 ≤ avgNoise := by
      dsimp only [avgNoise]
      exact add_nonneg (avgFin_nonneg fun i ↦ mul_nonneg (sq_nonneg _) ((S K).p_pos i).le)
        (mul_nonneg (by norm_num) (avgFin_nonneg fun i ↦ sq_nonneg _))
    have hnoise_sum : avgSigma0Sq (S K) + 5 * avgDelta0Sq G (S K) ≤
        max c_B c_p * avgNoise / Real.sqrt ((K : ℝ) + 1) := by
      have hs : avgSigma0Sq (S K) ≤ c_B * avgFin (fun i ↦ (S 0).σ₀ i ^ 2 * (S K).p i) /
          Real.sqrt ((K : ℝ) + 1) := by
        rw [avgSigma0Sq_def, avgFin_def, avgFin_def]
        calc (m : ℝ)⁻¹ * ∑ i, (S K).σ₀ i ^ 2 * (S K).p i * ((S K).B i : ℝ)⁻¹ *
              (1 - ((S K).B i : ℝ) / (S K).D i)
            ≤ (m : ℝ)⁻¹ * ∑ i, ((S 0).σ₀ i ^ 2 * (S K).p i) * (c_B / Real.sqrt ((K : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
                (inv_nonneg.mpr hm0.le)
              have hBi_pos : (0 : ℝ) < (S K).B i := by exact_mod_cast (S K).B_pos i
              have hDi_pos : (0 : ℝ) < (S 0).D i := by exact_mod_cast (S 0).D_pos i
              have h1c : 0 < 1 + ((S 0).D i : ℝ) * c_B / Real.sqrt ((K : ℝ) + 1) := by positivity
              have hmul : ((S 0).D i : ℝ) ≤ ((S K).B i : ℝ) *
                  (1 + ((S 0).D i : ℝ) * c_B / Real.sqrt ((K : ℝ) + 1)) :=
                (div_le_iff₀ h1c).mp (hB_sched K i)
              have hinv : ((S K).B i : ℝ)⁻¹ * (1 - ((S K).B i : ℝ) / (S K).D i) ≤
                  c_B / Real.sqrt ((K : ℝ) + 1) := by
                rw [hD K i]
                have hsub : ((S 0).D i : ℝ) - (S K).B i ≤
                    (S K).B i * ((S 0).D i : ℝ) * (c_B / Real.sqrt ((K : ℝ) + 1)) := by
                  linarith only [hmul, show ((S K).B i : ℝ) * (((S 0).D i : ℝ) * c_B /
                      Real.sqrt ((K : ℝ) + 1)) =
                    (S K).B i * ((S 0).D i : ℝ) * (c_B / Real.sqrt ((K : ℝ) + 1)) by ring]
                calc ((S K).B i : ℝ)⁻¹ * (1 - ((S K).B i : ℝ) / (S 0).D i)
                    = ((S 0).D i - (S K).B i) / ((S K).B i * (S 0).D i) := by
                      field_simp [hBi_pos.ne', hDi_pos.ne']
                  _ ≤ c_B / Real.sqrt ((K : ℝ) + 1) := (div_le_iff₀ (mul_pos hBi_pos hDi_pos)).mpr
                      (hsub.trans_eq (mul_comm _ _))
              calc (S K).σ₀ i ^ 2 * (S K).p i * ((S K).B i : ℝ)⁻¹ *
                    (1 - ((S K).B i : ℝ) / (S K).D i)
                  = ((S 0).σ₀ i ^ 2 * (S K).p i) *
                      (((S K).B i : ℝ)⁻¹ * (1 - ((S K).B i : ℝ) / (S K).D i)) := by
                    rw [hσ₀ K i]; ring
                _ ≤ ((S 0).σ₀ i ^ 2 * (S K).p i) * (c_B / Real.sqrt ((K : ℝ) + 1)) :=
                    mul_le_mul_of_nonneg_left hinv (mul_nonneg (sq_nonneg _) ((S K).p_pos i).le)
          _ = c_B * ((m : ℝ)⁻¹ * ∑ i, (S 0).σ₀ i ^ 2 * (S K).p i) /
                Real.sqrt ((K : ℝ) + 1) := by
              rw [← Finset.sum_mul]; ring
      have hd : avgDelta0Sq G (S K) ≤
          c_p * avgFin (fun i ↦ G.δ₀ i ^ 2) / Real.sqrt ((K : ℝ) + 1) := by
        rw [avgDelta0Sq_def, avgFin_def, avgFin_def]
        calc (m : ℝ)⁻¹ * ∑ i, (1 - (S K).p i) * G.δ₀ i ^ 2
            ≤ (m : ℝ)⁻¹ * ∑ i, G.δ₀ i ^ 2 * (c_p / Real.sqrt ((K : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
                (inv_nonneg.mpr hm0.le)
              have h1p : 1 - (S K).p i ≤ c_p / Real.sqrt ((K : ℝ) + 1) := by
                linarith only [hp_sched K i]
              rw [mul_comm (G.δ₀ i ^ 2)]
              exact mul_le_mul_of_nonneg_right h1p (sq_nonneg _)
          _ = c_p * ((m : ℝ)⁻¹ * ∑ i, G.δ₀ i ^ 2) / Real.sqrt ((K : ℝ) + 1) := by
              rw [← Finset.sum_mul]; ring
      have h1 : avgSigma0Sq (S K) ≤
          max c_B c_p * avgFin (fun i ↦ (S 0).σ₀ i ^ 2 * (S K).p i) / Real.sqrt ((K : ℝ) + 1) :=
        hs.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (avgFin_nonneg fun i ↦ mul_nonneg (sq_nonneg _) ((S K).p_pos i).le)) hs_pos.le)
      have h2 : avgDelta0Sq G (S K) ≤
          max c_B c_p * avgFin (fun i ↦ G.δ₀ i ^ 2) / Real.sqrt ((K : ℝ) + 1) :=
        hd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (avgFin_nonneg fun i ↦ sq_nonneg _)) hs_pos.le)
      calc avgSigma0Sq (S K) + 5 * avgDelta0Sq G (S K)
          ≤ max c_B c_p * avgFin (fun i ↦ (S 0).σ₀ i ^ 2 * (S K).p i) / Real.sqrt ((K : ℝ) + 1) +
              5 * (max c_B c_p * avgFin (fun i ↦ G.δ₀ i ^ 2) / Real.sqrt ((K : ℝ) + 1)) := by
            gcongr
        _ = max c_B c_p * avgNoise / Real.sqrt ((K : ℝ) + 1) := by
            dsimp only [avgNoise]; ring
    have hnoise_0_le : avgSigma0Sq (S K) + 3 * avgDelta0Sq G (S K) ≤
        max c_B c_p * avgNoise / Real.sqrt ((K : ℝ) + 1) := by
      have := avgDelta0Sq_nonneg G (S K)
      linarith only [hnoise_sum, this]
    have hsq_term : convSqCoeff (S K) R_A R_B Γ₂ Γ₃ *
          (avgSigma0Sq (S K) + 3 * avgDelta0Sq G (S K)) * maxEta (S K) 0 ^ 2 ≤
        C_2 * avgNoise / ((K : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
      rw [convSqCoeff_def, hq_eq]
      have hrpow : ((K : ℝ) + 1) ^ ((3 : ℝ) / 2) =
          Real.sqrt ((K : ℝ) + 1) * ((K : ℝ) + 1) := by
        rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hk1_pos,
          ← Real.sqrt_eq_rpow, Real.rpow_one]
      have hsq_eta : maxEta (S K) 0 ^ 2 ≤ c_hi ^ 2 / ((K : ℝ) + 1) :=
        (pow_le_pow_left₀ (maxEta_nonneg (S K) 0) hmax_hi 2).trans_eq
          (by rw [div_pow, Real.sq_sqrt hk1_pos.le])
      have hsq_nn : 0 ≤ avgSigma0Sq (S K) + 3 * avgDelta0Sq G (S K) :=
        add_nonneg (avgSigma0Sq_nonneg _) (mul_nonneg (by norm_num) (avgDelta0Sq_nonneg _ _))
      have hdiv_sq : convSqNum (S K) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃ ≤
          schedConvSqNumMax (S 0) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃ :=
        div_le_div_of_nonneg_right hsq_le hq0_pos.le
      have hconv_nn : 0 ≤ convSqNum (S K) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃ :=
        (convSqCoeff_pos (S K) R_A R_B (by rw [hrTA_eq]; exact hA)
          (by rw [hrTB_eq]; exact hB) hΓ₂ hΓ₃).le.trans_eq (by rw [convSqCoeff_def, hq_eq])
      calc convSqNum (S K) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃ *
            (avgSigma0Sq (S K) + 3 * avgDelta0Sq G (S K)) * maxEta (S K) 0 ^ 2
          ≤ schedConvSqNumMax (S 0) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃ *
              (max c_B c_p * avgNoise / Real.sqrt ((K : ℝ) + 1)) *
              (c_hi ^ 2 / ((K : ℝ) + 1)) :=
            mul_le_mul (mul_le_mul hdiv_sq hnoise_0_le hsq_nn (by positivity))
              hsq_eta (sq_nonneg _) (by positivity)
        _ = C_2 * avgNoise / ((K : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
            rw [hrpow]; dsimp only [C_2]; field_simp [hq0_pos.ne', hs_pos.ne', hk1_pos.ne']
    have hconst_term : convConstCoeff (S K) R_A R_B Γ₂ Γ₃ *
          (avgSigma0Sq (S K) + 5 * avgDelta0Sq G (S K)) ≤
        C_1 * avgNoise / Real.sqrt ((K : ℝ) + 1) := by
      rw [convConstCoeff_def, hq_eq]
      have hsum_nn : 0 ≤ avgSigma0Sq (S K) + 5 * avgDelta0Sq G (S K) :=
        add_nonneg (avgSigma0Sq_nonneg _) (mul_nonneg (by norm_num) (avgDelta0Sq_nonneg _ _))
      have hdiv_c : convConstNum (S K) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃ ≤
          schedConvConstNumMax (S 0) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃ :=
        div_le_div_of_nonneg_right hconst_le hq0_pos.le
      have hconv_nn : 0 ≤ convConstNum (S K) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃ :=
        (convConstCoeff_pos (S K) R_A R_B (by rw [hrTA_eq]; exact hA)
          (by rw [hrTB_eq]; exact hB) hΓ₂ hΓ₃).le.trans_eq (by rw [convConstCoeff_def, hq_eq])
      calc convConstNum (S K) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃ *
            (avgSigma0Sq (S K) + 5 * avgDelta0Sq G (S K))
          ≤ schedConvConstNumMax (S 0) R_A R_B / qSharp (S 0) R_B Γ₂ Γ₃ *
              (max c_B c_p * avgNoise / Real.sqrt ((K : ℝ) + 1)) :=
            mul_le_mul hdiv_c hnoise_sum hsum_nn (by positivity)
        _ = C_1 * avgNoise / Real.sqrt ((K : ℝ) + 1) := by dsimp only [C_1]; ring
    rw [asymptoticGap_def] at hconv
    linarith only [hconv, hterm_opt, hterm_model, hterm_init, hsq_term, hconst_term]
  set initModel0 : ℝ := consensusErrVec (S 0) 0 0
  set initGTMax : ℝ := ∑ i, (piHat (S 0) i)⁻¹ *
    (2 * ((S 0).σ₀ i ^ 2 + (S 0).σ₁ i ^ 2 * ‖globalGrad P ((S 0).x₀ i)‖ ^ 2) +
      2 * ‖P.gradF i ((S 0).x₀ i)‖ ^ 2)
  set noiseMax : ℝ := avgFin (fun i ↦ (S 0).σ₀ i ^ 2) + 5 * avgFin (fun i ↦ G.δ₀ i ^ 2)
  have hnoiseMax_nn : 0 ≤ noiseMax :=
    add_nonneg (avgFin_nonneg fun i ↦ sq_nonneg _)
      (mul_nonneg (by norm_num) (avgFin_nonneg fun i ↦ sq_nonneg _))
  have hgtMax_nn : 0 ≤ initGTMax := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (inv_nonneg.mpr (piHat_pos (S 0) i).le) (by positivity)
  have h_env_le : ∀ᶠ (K : ℕ) in atTop,
      ((K : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (K + 1),
          ∫ ω, ‖globalGrad P (xBar (S K) r ω)‖ ^ 2 ∂(μ K) ≤
        (C_opt * (globalF P (weightedAvg (phiHat (S 0)) (S 0).x₀) - FStar P) +
            C_model_sp * rho0A (S 0) * initModel0 + C_1 * noiseMax) /
            Real.sqrt ((K : ℝ) + 1) +
          (C_model * initModel0 + C_init * initGTMax + C_2 * noiseMax) / ((K : ℝ) + 1) := by
    refine Filter.eventually_atTop.mpr ⟨K₀, fun K hK ↦ ?_⟩
    have hK_bound := hbound K hK
    have hstatK := statVecs_eq_of_pHat_eq (S K) (S 0) (hpHat_eq K)
    have hce0_eq : consensusErrVec (S K) 0 0 = initModel0 := by
      simp only [initModel0, consensusErrVec_zero_zero_eq, hstatK.1, hx₀ K]
    have hce_le : consensusErrVec (S K) 0 1 ≤ initGTMax := by
      refine (consensusErrVec_zero_one_le (S K)).trans_eq ?_
      simp only [initGTMax, hstatK.2, hσ₀ K, hσ₁ K, hx₀ K]
    have havg_le : avgFin (fun i ↦ (S 0).σ₀ i ^ 2 * (S K).p i) + 5 * avgFin (fun i ↦ G.δ₀ i ^ 2) ≤
        noiseMax := by
      have hp1 : avgFin (fun i ↦ (S 0).σ₀ i ^ 2 * (S K).p i) ≤ avgFin (fun i ↦ (S 0).σ₀ i ^ 2) :=
        avgFin_le_of_le fun i ↦ mul_le_of_le_one_right (sq_nonneg _) ((S K).p_le_one i)
      dsimp only [noiseMax]; linarith only [hp1]
    have hk1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hs_ge1 : (1 : ℝ) ≤ Real.sqrt ((K : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) K])
    have hrpow_ge : (K : ℝ) + 1 ≤ ((K : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hk1_pos, ← Real.sqrt_eq_rpow,
        Real.rpow_one]
      exact le_mul_of_one_le_left hk1_pos.le hs_ge1
    have ht4 : C_2 * (avgFin (fun i ↦ (S 0).σ₀ i ^ 2 * (S K).p i) +
          5 * avgFin (fun i ↦ G.δ₀ i ^ 2)) / ((K : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤
        C_2 * noiseMax / ((K : ℝ) + 1) := by
      calc _ ≤ C_2 * noiseMax / ((K : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left havg_le hC_2_nn) (by positivity)
        _ ≤ C_2 * noiseMax / ((K : ℝ) + 1) :=
            div_le_div_of_nonneg_left (mul_nonneg hC_2_nn hnoiseMax_nn) hk1_pos hrpow_ge
    have ht2 : C_init * consensusErrVec (S K) 0 1 / ((K : ℝ) + 1) ≤
        C_init * initGTMax / ((K : ℝ) + 1) := by gcongr
    have ht3 : C_1 * (avgFin (fun i ↦ (S 0).σ₀ i ^ 2 * (S K).p i) +
          5 * avgFin (fun i ↦ G.δ₀ i ^ 2)) / Real.sqrt ((K : ℝ) + 1) ≤
        C_1 * noiseMax / Real.sqrt ((K : ℝ) + 1) := by gcongr
    rw [hce0_eq] at hK_bound
    linarith only [hK_bound, ht2, ht3, ht4,
      show (C_opt * (globalF P (weightedAvg (phiHat (S 0)) (S 0).x₀) - FStar P) +
            C_model_sp * rho0A (S 0) * initModel0 + C_1 * noiseMax) /
            Real.sqrt ((K : ℝ) + 1) +
          (C_model * initModel0 + C_init * initGTMax + C_2 * noiseMax) / ((K : ℝ) + 1) =
        C_opt * (globalF P (weightedAvg (phiHat (S 0)) (S 0).x₀) - FStar P) /
            Real.sqrt ((K : ℝ) + 1) +
          C_model * initModel0 / ((K : ℝ) + 1) +
          C_model_sp * rho0A (S 0) * initModel0 / Real.sqrt ((K : ℝ) + 1) +
          C_init * initGTMax / ((K : ℝ) + 1) +
          C_1 * noiseMax / Real.sqrt ((K : ℝ) + 1) +
          C_2 * noiseMax / ((K : ℝ) + 1) by ring]
  have hnonneg : ∀ K : ℕ, 0 ≤ ((K : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (K + 1),
      ∫ ω, ‖globalGrad P (xBar (S K) r ω)‖ ^ 2 ∂(μ K) := fun K ↦
    mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have ht1 : Tendsto (fun K : ℕ ↦
      (C_opt * (globalF P (weightedAvg (phiHat (S 0)) (S 0).x₀) - FStar P) +
        C_model_sp * rho0A (S 0) * initModel0 + C_1 * noiseMax) / Real.sqrt ((K : ℝ) + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have ht2 : Tendsto (fun K : ℕ ↦
      (C_model * initModel0 + C_init * initGTMax + C_2 * noiseMax) / ((K : ℝ) + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_tend : Tendsto (fun K : ℕ ↦ ((K : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (K + 1),
        ∫ ω, ‖globalGrad P (xBar (S K) r ω)‖ ^ 2 ∂(μ K)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using ht1.add ht2)
      (Eventually.of_forall hnonneg) h_env_le
  exact ⟨K₀, C_opt, C_model, C_model_sp, C_init, C_1, C_2, hC_opt_pos, hC_model_pos,
    hC_model_sp_pos, hC_init_pos, hC_1_nn, hC_2_nn, hbound, h_tend⟩

end Corollary411

end

end Papers.arxiv_2602_00791
