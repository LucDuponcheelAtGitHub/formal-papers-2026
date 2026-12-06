module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar E. Ortiz, Javier Peraza, "Periodic
   Analogs of Multiple Black Holes Solutions", arXiv:2602.22501 (v1),
   https://arxiv.org/abs/2602.22501v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22501.PeriodicRodSeries

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Weyl Rod Series: Periodicity, Boundary Limits, and Asymptotics

Establishes the $z$-periodicity, axial $z$-reflection symmetries, quantitative radial derivative
bounds near horizons and axis gaps, boundary limits as $\rho \to 0^+$, and the uniform
large-$\rho$ logarithmic asymptotic `-(4m/L) log ρ + O(1)` of `periodicRod`.

## Main declarations

* `Papers.arxiv_2602_22501.periodicRod_neg_z`, `periodicRod_add_period`,
  `periodicRod_add_int_period`, `periodicRod_reflect_half`: axial reflection and periodicity.
* `Papers.arxiv_2602_22501.horizon_periodicRod_bounds`,
  `tendsto_horizon_mul_partialRho_periodicRod`:
  horizon regularity and $\rho\partial_\rho\sigma \to -2$.
* `Papers.arxiv_2602_22501.axis_periodicRod_bounds`,
  `tendsto_axis_partialRho_periodicRod`: axis boundary regularity and $\partial_\rho\sigma \to 0$.
* `Papers.arxiv_2602_22501.periodicRod_asymp_log`: uniform asymptotic
  `|(periodicRod L m (ρ, z)) - (-4 * m / L * Real.log ρ)| ≤ C` for `ρ ≥ 1`.

## Source correspondence

* `double_periodic_Kerr.tex:225-251`: static periodic Weyl rod boundary behavior.
* `double_periodic_Kerr.tex:502-516`: $\frac{8M}{L}\ln\rho + O(1)$ asymptotic
  of the periodic Schwarzschild building blocks.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_22501

open Filter MeasureTheory Set TauCeti.PDE
open scoped Interval Topology

/-! ### 1. Axial Reflection Symmetry and Periodicity -/

section PeriodicityAndSymmetry

theorem periodicRod_neg_z {L m ρ z : ℝ} (hρ : 0 < ρ) :
    periodicRod L m (ρ, -z) = periodicRod L m (ρ, z) := by
  rw [periodicRod_def, periodicRod_def, rodPot_neg_z hρ]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [periodicRodTerm_def, periodicRodTerm_def]
  have h1 : rodPot m (ρ, -z - (n + 1 : ℝ) * L) = rodPot m (ρ, z + (n + 1 : ℝ) * L) := by
    rw [← rodPot_neg_z hρ]; congr 1; ext <;> simp; ring
  have h2 : rodPot m (ρ, -z + (n + 1 : ℝ) * L) = rodPot m (ρ, z - (n + 1 : ℝ) * L) := by
    rw [← rodPot_neg_z hρ]; congr 1; ext <;> simp; ring
  rw [h1, h2]
  ring

theorem periodicRod_add_period {L m ρ z : ℝ} (hL : 0 < L) (hm : 0 < m) (hρ : 0 < ρ) :
    periodicRod L m (ρ, z + L) = periodicRod L m (ρ, z) := by
  have hs1 : Summable (fun n : ℕ ↦ periodicRodTerm L m n (ρ, z + L)) :=
    summable_periodicRodTerm hL hm hρ
  have hs2 : Summable (fun n : ℕ ↦ periodicRodTerm L m n (ρ, z)) :=
    summable_periodicRodTerm hL hm hρ
  have hpart : ∀ N : ℕ,
      (rodPot m (ρ, z + L) + ∑ n ∈ Finset.range N, periodicRodTerm L m n (ρ, z + L)) -
      (rodPot m (ρ, z) + ∑ n ∈ Finset.range N, periodicRodTerm L m n (ρ, z)) =
      rodPot m (ρ, z + ((N : ℝ) + 1) * L) - rodPot m (ρ, z - (N : ℝ) * L) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hdiff : (rodPot m (ρ, z + L) + (∑ n ∈ Finset.range N, periodicRodTerm L m n (ρ, z + L) +
          periodicRodTerm L m N (ρ, z + L))) -
        (rodPot m (ρ, z) + (∑ n ∈ Finset.range N, periodicRodTerm L m n (ρ, z) +
          periodicRodTerm L m N (ρ, z))) =
        ((rodPot m (ρ, z + L) + ∑ n ∈ Finset.range N, periodicRodTerm L m n (ρ, z + L)) -
          (rodPot m (ρ, z) + ∑ n ∈ Finset.range N, periodicRodTerm L m n (ρ, z))) +
        (periodicRodTerm L m N (ρ, z + L) - periodicRodTerm L m N (ρ, z)) := by ring
      rw [hdiff, ih, periodicRodTerm_def, periodicRodTerm_def]
      dsimp only
      have ha1 : rodPot m (ρ, z + L - ((N : ℝ) + 1) * L) = rodPot m (ρ, z - (N : ℝ) * L) := by
        congr 1; ext <;> simp; ring
      have ha2 : rodPot m (ρ, z + L + ((N : ℝ) + 1) * L) =
          rodPot m (ρ, z + ((↑(N + 1) : ℝ) + 1) * L) := by
        congr 1; ext <;> simp; ring
      have ha3 : rodPot m (ρ, z - ((N : ℝ) + 1) * L) = rodPot m (ρ, z - (↑(N + 1) : ℝ) * L) := by
        congr 1; ext <;> simp
      rw [ha1, ha2, ha3]
      ring
  have hlim_lhs : Tendsto (fun N : ℕ ↦
      (rodPot m (ρ, z + L) + ∑ n ∈ Finset.range N, periodicRodTerm L m n (ρ, z + L)) -
      (rodPot m (ρ, z) + ∑ n ∈ Finset.range N, periodicRodTerm L m n (ρ, z)))
      atTop (𝓝 (periodicRod L m (ρ, z + L) - periodicRod L m (ρ, z))) := by
    have h1 := (tendsto_const_nhds (x := rodPot m (ρ, z + L))).add hs1.hasSum.tendsto_sum_nat
    have h2 := (tendsto_const_nhds (x := rodPot m (ρ, z))).add hs2.hasSum.tendsto_sum_nat
    simpa [periodicRod_def] using h1.sub h2
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      rodPot m (ρ, z + ((N : ℝ) + 1) * L) - rodPot m (ρ, z - (N : ℝ) * L))
      atTop (𝓝 0) := by
    have hzero := rodPot_tendsto_zero_atTop (m := m) (ρ := ρ) (z := z) hm hρ hL
    have h1 : Tendsto (fun N : ℕ ↦ rodPot m (ρ, z + ((N : ℝ) + 1) * L)) atTop (𝓝 0) := by
      have heq : (fun N : ℕ ↦ rodPot m (ρ, z + ((N : ℝ) + 1) * L)) =
          fun N ↦ rodPot m (ρ, z + ((N + 1 : ℕ) : ℝ) * L) := by ext N; push_cast; rfl
      rw [heq]
      exact hzero.1.comp (tendsto_add_atTop_nat 1)
    simpa using h1.sub hzero.2
  have hcongr := (tendsto_congr hpart).mpr hlim_rhs
  have heq0 := tendsto_nhds_unique hlim_lhs hcongr
  linarith

theorem periodicRod_add_int_period {L m ρ : ℝ} (hL : 0 < L) (hm : 0 < m) (hρ : 0 < ρ)
    (k : ℤ) (z : ℝ) :
    periodicRod L m (ρ, z + (k : ℝ) * L) = periodicRod L m (ρ, z) := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show z + ((k : ℝ) + 1) * L = (z + L) + (k : ℝ) * L by ring, ih (z + L),
      periodicRod_add_period hL hm hρ]
  | pred k ih =>
    push_cast at ih ⊢
    have hstep : periodicRod L m (ρ, z + (-(k : ℝ) - 1) * L) =
        periodicRod L m (ρ, (z - L) + (-(k : ℝ)) * L) := by
      congr 1; ext <;> simp; ring
    rw [hstep, ih (z - L)]
    simpa [sub_add_cancel] using (periodicRod_add_period hL hm hρ (z := z - L)).symm

theorem periodicRod_reflect_half {L m ρ z : ℝ} (hL : 0 < L) (hm : 0 < m) (hρ : 0 < ρ) :
    periodicRod L m (ρ, L - z) = periodicRod L m (ρ, z) := by
  have heq : (ρ, L - z) = (ρ, (-z) + L) := by ext <;> simp; ring
  rw [heq, periodicRod_add_period hL hm hρ, periodicRod_neg_z hρ]

end PeriodicityAndSymmetry

/-! ### 2. Quantitative Boundary Bounds and Limits on Horizons and Axis Gaps -/

section BoundaryBoundsAndLimits

theorem horizon_periodicRod_bounds {L m z : ℝ} (hL : 0 < L) (hm : 0 < m) (hmL : 2 * m < L)
    (hz : z ∈ Ioo (-m) m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ∈ Ioc (0 : ℝ) 1,
      |partialRho (periodicRod L m) (ρ, z) + 2 / ρ| ≤ C * ρ ∧
      |partialZ (periodicRod L m) (ρ, z)| ≤ C := by
  have hmz_p : 0 < m + z := by linarith [hz.1]
  have hmz_m : 0 < m - z := by linarith [hz.2]
  have hη_bd : ∀ ρ ∈ Ioc (0 : ℝ) 1,
      |partialRho (rodPot m) (ρ, z) + 2 / ρ| ≤
        ((m + z)⁻¹ ^ 2 / 2 + (m - z)⁻¹ ^ 2 / 2) * ρ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hρ.1
    have hRp_pos : 0 < rodRPlus m (ρ, z) := rodRPlus_pos hρ0
    have hRm_pos : 0 < rodRMinus m (ρ, z) := rodRMinus_pos hρ0
    have hRp_ge : m + z ≤ rodRPlus m (ρ, z) := by
      rw [rodRPlus_def]
      exact Real.le_sqrt_of_sq_le
        (by change (m + z) ^ 2 ≤ ρ ^ 2 + (z + m) ^ 2; linarith [sq_nonneg ρ])
    have hRm_ge : m - z ≤ rodRMinus m (ρ, z) := by
      rw [rodRMinus_def]
      exact Real.le_sqrt_of_sq_le
        (by change (m - z) ^ 2 ≤ ρ ^ 2 + (z - m) ^ 2; linarith [sq_nonneg ρ])
    have hRp_id : 1 - (z + m) / rodRPlus m (ρ, z) =
        ρ ^ 2 / (rodRPlus m (ρ, z) * (rodRPlus m (ρ, z) + (m + z))) := by
      have hsq : rodRPlus m (ρ, z) ^ 2 = ρ ^ 2 + (z + m) ^ 2 := rodRPlus_sq m (ρ, z)
      field_simp [hRp_pos.ne', (by linarith : rodRPlus m (ρ, z) + (m + z) ≠ 0)]
      linarith
    have hRm_id : 1 + (z - m) / rodRMinus m (ρ, z) =
        ρ ^ 2 / (rodRMinus m (ρ, z) * (rodRMinus m (ρ, z) + (m - z))) := by
      have hsq : rodRMinus m (ρ, z) ^ 2 = ρ ^ 2 + (z - m) ^ 2 := rodRMinus_sq m (ρ, z)
      field_simp [hRm_pos.ne', (by linarith : rodRMinus m (ρ, z) + (m - z) ≠ 0)]
      linarith
    have hform : partialRho (rodPot m) (ρ, z) + 2 / ρ =
        ρ / (rodRPlus m (ρ, z) * (rodRPlus m (ρ, z) + (m + z))) +
          ρ / (rodRMinus m (ρ, z) * (rodRMinus m (ρ, z) + (m - z))) := by
      rw [partialRho_rodPot m hρ0]; dsimp only
      have hsplit : ((z - m) / rodRMinus m (ρ, z) - (z + m) / rodRPlus m (ρ, z)) / ρ + 2 / ρ =
          ((1 - (z + m) / rodRPlus m (ρ, z)) + (1 + (z - m) / rodRMinus m (ρ, z))) / ρ := by ring
      rw [hsplit, hRp_id, hRm_id]
      have dp : rodRPlus m (ρ, z) * (rodRPlus m (ρ, z) + (m + z)) ≠ 0 := by positivity
      have dm : rodRMinus m (ρ, z) * (rodRMinus m (ρ, z) + (m - z)) ≠ 0 := by positivity
      field_simp [hρ0.ne', dp, dm]
    have ht1 : ρ / (rodRPlus m (ρ, z) * (rodRPlus m (ρ, z) + (m + z))) ≤
        ((m + z)⁻¹ ^ 2 / 2) * ρ := by
      have hden : 2 * (m + z) ^ 2 ≤ rodRPlus m (ρ, z) * (rodRPlus m (ρ, z) + (m + z)) := by
        have := mul_le_mul hRp_ge (by linarith : 2 * (m + z) ≤ rodRPlus m (ρ, z) + (m + z))
          (by positivity) hRp_pos.le
        linarith
      calc ρ / (rodRPlus m (ρ, z) * (rodRPlus m (ρ, z) + (m + z)))
          ≤ ρ / (2 * (m + z) ^ 2) := div_le_div_of_nonneg_left hρ0.le (by positivity) hden
        _ = ((m + z)⁻¹ ^ 2 / 2) * ρ := by field_simp [hmz_p.ne']
    have ht2 : ρ / (rodRMinus m (ρ, z) * (rodRMinus m (ρ, z) + (m - z))) ≤
        ((m - z)⁻¹ ^ 2 / 2) * ρ := by
      have hden : 2 * (m - z) ^ 2 ≤ rodRMinus m (ρ, z) * (rodRMinus m (ρ, z) + (m - z)) := by
        have := mul_le_mul hRm_ge (by linarith : 2 * (m - z) ≤ rodRMinus m (ρ, z) + (m - z))
          (by positivity) hRm_pos.le
        linarith
      calc ρ / (rodRMinus m (ρ, z) * (rodRMinus m (ρ, z) + (m - z)))
          ≤ ρ / (2 * (m - z) ^ 2) := div_le_div_of_nonneg_left hρ0.le (by positivity) hden
        _ = ((m - z)⁻¹ ^ 2 / 2) * ρ := by field_simp [hmz_m.ne']
    rw [hform, abs_of_pos (by positivity)]
    linarith [ht1, ht2]
  set c_gap : ℝ := (L - 2 * m) / L
  have hc_pos : 0 < c_gap := div_pos (by linarith) hL
  have hterm_all : ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ n : ℕ,
      |partialRho (periodicRodTerm L m n) (ρ, z)| ≤
          (8 / (c_gap * L) ^ 2) * ρ / ((n : ℝ) + 1) ^ 2 ∧
        |partialZ (periodicRodTerm L m n) (ρ, z)| ≤
          (16 * m / (c_gap * L) ^ 2) / ((n : ℝ) + 1) ^ 2 := by
    intro ρ hρ n
    have hρ0 : 0 < ρ := hρ.1
    set s : ℝ := ((n : ℝ) + 1) * L
    have hs_geL : L ≤ s := by
      have : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      simpa [s] using mul_le_mul_of_nonneg_right this hL.le
    have hshift : c_gap * s ≤ s - z - m ∧ c_gap * s ≤ s + z - m := by
      have hcL : c_gap * s = s - (2 * m / L) * s := by dsimp [c_gap]; field_simp [hL.ne']
      have h2m : 2 * m ≤ (2 * m / L) * s := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hL]
        nlinarith [hs_geL]
      exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hcg_s0 : 0 < 2 * (c_gap * s) := by positivity
    have hρ1 := abs_partialRho_rodPot_pos_le (w := s - z) hm hρ0 hcg_s0 (by linarith [hshift.1])
    have hρ2 := abs_partialRho_rodPot_pos_le (w := s + z) hm hρ0 hcg_s0 (by linarith [hshift.2])
    have hz1 := abs_partialZ_rodPot_pos_le (w := s - z) hm hρ0 hcg_s0 (by linarith [hshift.1])
    have hz2 := abs_partialZ_rodPot_pos_le (w := s + z) hm hρ0 hcg_s0 (by linarith [hshift.2])
    have hneg : partialRho (rodPot m) (ρ, z - s) = partialRho (rodPot m) (ρ, s - z) := by
      rw [← partialRho_rodPot_neg_z hρ0]; congr 1; ext <;> simp
    have hnegz : partialZ (rodPot m) (ρ, z - s) = -partialZ (rodPot m) (ρ, s - z) := by
      rw [← partialZ_rodPot_neg_z hρ0]; congr 1; ext <;> simp
    have hsq_eq : (2 * (c_gap * s)) ^ 2 = 4 * (c_gap * L) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
      dsimp [s]; ring
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    refine ⟨?_, ?_⟩
    · rw [partialRho_periodicRodTerm n hρ0, hneg]
      calc |partialRho (rodPot m) (ρ, s - z) + partialRho (rodPot m) (ρ, z + s)|
          ≤ |partialRho (rodPot m) (ρ, s - z)| + |partialRho (rodPot m) (ρ, z + s)| :=
            abs_add_le _ _
        _ ≤ 4 * ρ / (2 * (c_gap * s)) ^ 2 + 4 * ρ / (2 * (c_gap * s)) ^ 2 :=
            add_le_add hρ1 (by simpa [add_comm z s] using hρ2)
        _ = (2 / (c_gap * L) ^ 2) * ρ / ((n : ℝ) + 1) ^ 2 := by
            rw [hsq_eq]; field_simp [hc_pos.ne', hL.ne', hn1_ne]; ring
        _ ≤ (8 / (c_gap * L) ^ 2) * ρ / ((n : ℝ) + 1) ^ 2 := by gcongr; norm_num
    · rw [partialZ_periodicRodTerm n hρ0, hnegz]
      calc |-partialZ (rodPot m) (ρ, s - z) + partialZ (rodPot m) (ρ, z + s)|
          ≤ |-partialZ (rodPot m) (ρ, s - z)| + |partialZ (rodPot m) (ρ, z + s)| :=
            abs_add_le _ _
        _ = |partialZ (rodPot m) (ρ, s - z)| + |partialZ (rodPot m) (ρ, z + s)| := by
            rw [abs_neg]
        _ ≤ 8 * m / (2 * (c_gap * s)) ^ 2 + 8 * m / (2 * (c_gap * s)) ^ 2 :=
            add_le_add hz1 (by simpa [add_comm z s] using hz2)
        _ = (4 * m / (c_gap * L) ^ 2) / ((n : ℝ) + 1) ^ 2 := by
            rw [hsq_eq]; field_simp [hc_pos.ne', hL.ne', hn1_ne]; ring
        _ ≤ (16 * m / (c_gap * L) ^ 2) / ((n : ℝ) + 1) ^ 2 := by
            gcongr; linarith [hm.le]
  set S_ρ : ℝ := ∑' n : ℕ, (8 / (c_gap * L) ^ 2) / ((n : ℝ) + 1) ^ 2
  set S_z : ℝ := ∑' n : ℕ, (16 * m / (c_gap * L) ^ 2) / ((n : ℝ) + 1) ^ 2
  set C0 : ℝ := ((m + z)⁻¹ ^ 2 / 2 + (m - z)⁻¹ ^ 2 / 2) + S_ρ + (m + z)⁻¹ + (m - z)⁻¹ + S_z
  have hS_ρ0 : 0 ≤ S_ρ := tsum_nonneg fun _ ↦ by positivity
  have hS_z0 : 0 ≤ S_z := tsum_nonneg fun _ ↦ by positivity
  refine ⟨C0, by positivity, fun ρ hρ ↦ ?_⟩
  have hρ0 : 0 < ρ := hρ.1
  have hsum_ρ : Summable fun n : ℕ ↦ partialRho (periodicRodTerm L m n) (ρ, z) :=
    Summable.of_norm_bounded (summable_inv_nat_add_one_sq ((8 / (c_gap * L) ^ 2) * ρ))
      fun n ↦ by rw [Real.norm_eq_abs]; exact (hterm_all ρ hρ n).1
  have hsum_z : Summable fun n : ℕ ↦ partialZ (periodicRodTerm L m n) (ρ, z) :=
    Summable.of_norm_bounded (summable_inv_nat_add_one_sq (16 * m / (c_gap * L) ^ 2))
      fun n ↦ by rw [Real.norm_eq_abs]; exact (hterm_all ρ hρ n).2
  have hbd_tail_ρ : |∑' n : ℕ, partialRho (periodicRodTerm L m n) (ρ, z)| ≤ S_ρ * ρ := by
    have hle := hsum_ρ.norm.tsum_le_tsum
      (fun n ↦ by rw [Real.norm_eq_abs]; exact (hterm_all ρ hρ n).1)
      (summable_inv_nat_add_one_sq ((8 / (c_gap * L) ^ 2) * ρ))
    have hts : (∑' n : ℕ, (8 / (c_gap * L) ^ 2) * ρ / ((n : ℝ) + 1) ^ 2) = S_ρ * ρ := by
      dsimp [S_ρ]; rw [← tsum_mul_right]; refine tsum_congr fun n ↦ ?_; ring
    exact (norm_tsum_le_tsum_norm hsum_ρ.norm).trans (by simpa [Real.norm_eq_abs, hts] using hle)
  have hbd_tail_z : |∑' n : ℕ, partialZ (periodicRodTerm L m n) (ρ, z)| ≤ S_z := by
    have hle := hsum_z.norm.tsum_le_tsum
      (fun n ↦ by rw [Real.norm_eq_abs]; exact (hterm_all ρ hρ n).2)
      (summable_inv_nat_add_one_sq (16 * m / (c_gap * L) ^ 2))
    exact (norm_tsum_le_tsum_norm hsum_z.norm).trans (by simpa [Real.norm_eq_abs, S_z] using hle)
  have hRp_ge0 : m + z ≤ rodRPlus m (ρ, z) := by
    rw [rodRPlus_def]
    exact Real.le_sqrt_of_sq_le
      (by change (m + z) ^ 2 ≤ ρ ^ 2 + (z + m) ^ 2; linarith [sq_nonneg ρ])
  have hRm_ge0 : m - z ≤ rodRMinus m (ρ, z) := by
    rw [rodRMinus_def]
    exact Real.le_sqrt_of_sq_le
      (by change (m - z) ^ 2 ≤ ρ ^ 2 + (z - m) ^ 2; linarith [sq_nonneg ρ])
  have hz0_bd : |partialZ (rodPot m) (ρ, z)| ≤ (m + z)⁻¹ + (m - z)⁻¹ := by
    rw [partialZ_rodPot m hρ0]
    calc |(rodRPlus m (ρ, z))⁻¹ - (rodRMinus m (ρ, z))⁻¹|
        ≤ |(rodRPlus m (ρ, z))⁻¹| + |(rodRMinus m (ρ, z))⁻¹| := abs_sub _ _
      _ = (rodRPlus m (ρ, z))⁻¹ + (rodRMinus m (ρ, z))⁻¹ := by
          rw [abs_of_pos (inv_pos.mpr (rodRPlus_pos hρ0)),
            abs_of_pos (inv_pos.mpr (rodRMinus_pos hρ0))]
      _ ≤ (m + z)⁻¹ + (m - z)⁻¹ :=
          add_le_add ((inv_le_inv₀ (rodRPlus_pos hρ0) hmz_p).mpr hRp_ge0)
            ((inv_le_inv₀ (rodRMinus_pos hρ0) hmz_m).mpr hRm_ge0)
  refine ⟨?_, ?_⟩
  · rw [partialRho_periodicRod hL hm hρ0]
    calc |partialRho (rodPot m) (ρ, z) + ∑' n : ℕ, partialRho (periodicRodTerm L m n) (ρ, z) +
            2 / ρ|
        = |(partialRho (rodPot m) (ρ, z) + 2 / ρ) +
            ∑' n : ℕ, partialRho (periodicRodTerm L m n) (ρ, z)| := by ring_nf
      _ ≤ |partialRho (rodPot m) (ρ, z) + 2 / ρ| +
            |∑' n : ℕ, partialRho (periodicRodTerm L m n) (ρ, z)| := abs_add_le _ _
      _ ≤ ((m + z)⁻¹ ^ 2 / 2 + (m - z)⁻¹ ^ 2 / 2) * ρ + S_ρ * ρ :=
            add_le_add (hη_bd ρ hρ) hbd_tail_ρ
      _ = (((m + z)⁻¹ ^ 2 / 2 + (m - z)⁻¹ ^ 2 / 2) + S_ρ) * ρ := by ring
      _ ≤ C0 * ρ := by
          have : ((m + z)⁻¹ ^ 2 / 2 + (m - z)⁻¹ ^ 2 / 2) + S_ρ ≤ C0 := by
            dsimp [C0]; linarith [inv_pos.mpr hmz_p, inv_pos.mpr hmz_m, hS_z0]
          exact mul_le_mul_of_nonneg_right this hρ0.le
  · rw [partialZ_periodicRod hL hm hρ0]
    calc |partialZ (rodPot m) (ρ, z) + ∑' n : ℕ, partialZ (periodicRodTerm L m n) (ρ, z)|
        ≤ |partialZ (rodPot m) (ρ, z)| + |∑' n : ℕ, partialZ (periodicRodTerm L m n) (ρ, z)| :=
          abs_add_le _ _
      _ ≤ ((m + z)⁻¹ + (m - z)⁻¹) + S_z := add_le_add hz0_bd hbd_tail_z
      _ ≤ C0 := by
          dsimp [C0]
          linarith [sq_nonneg (m + z)⁻¹, sq_nonneg (m - z)⁻¹, hS_ρ0]

theorem tendsto_horizon_mul_partialRho_periodicRod {L m z : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hmL : 2 * m < L) (hz : z ∈ Ioo (-m) m) :
    Tendsto (fun ρ ↦ ρ * partialRho (periodicRod L m) (ρ, z)) (𝓝[>] 0) (𝓝 (-2)) := by
  obtain ⟨C, _, hbd⟩ := horizon_periodicRod_bounds hL hm hmL hz
  have h0 : Tendsto (fun ρ : ℝ ↦ -2 + C * ρ ^ 2) (𝓝[>] 0) (𝓝 (-2 + C * 0 ^ 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.add (continuous_const.mul
      (continuous_pow 2))).tendsto 0)
  have h1 : Tendsto (fun ρ : ℝ ↦ -2 - C * ρ ^ 2) (𝓝[>] 0) (𝓝 (-2 - C * 0 ^ 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.sub (continuous_const.mul
      (continuous_pow 2))).tendsto 0)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    sub_zero] at h0 h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h0 ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ρ hρ
    have hρ0 : 0 < ρ := hρ.1
    have hle := (abs_le.mp (hbd ρ hρ).1).1
    have hmul := mul_le_mul_of_nonneg_left hle hρ0.le
    have hid : ρ * (2 / ρ) = 2 := by field_simp [hρ0.ne']
    linarith
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ρ hρ
    have hρ0 : 0 < ρ := hρ.1
    have hle := (abs_le.mp (hbd ρ hρ).1).2
    have hmul := mul_le_mul_of_nonneg_left hle hρ0.le
    have hid : ρ * (2 / ρ) = 2 := by field_simp [hρ0.ne']
    linarith

theorem axis_periodicRod_bounds {L m a b : ℝ} (hL : 0 < L) (hm : 0 < m)
    (ha : m < a) (hab : a ≤ b) (hb : b < L - m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Icc a b,
      |partialRho (periodicRod L m) (ρ, z)| ≤ C * ρ ∧
      |partialZ (periodicRod L m) (ρ, z)| ≤ C := by
  set s_c : ℝ := 2 * (a - m)
  set s₀₁ : ℝ := 2 * (L - b - m)
  set s₀₂ : ℝ := 2 * (L + a - m)
  have hs_c : 0 < s_c := by linarith
  have hs₀₁ : 0 < s₀₁ := by linarith
  have hs₀₂ : 0 < s₀₂ := by linarith
  set S_ρ : ℝ := ∑' k : ℕ, (8 / L ^ 2) / ((k : ℝ) + 1) ^ 2
  set S_z : ℝ := ∑' k : ℕ, (16 * m / L ^ 2) / ((k : ℝ) + 1) ^ 2
  have hS_ρ0 : 0 ≤ S_ρ := tsum_nonneg fun _ ↦ by positivity
  have hS_z0 : 0 ≤ S_z := tsum_nonneg fun _ ↦ by positivity
  set C_ρ : ℝ := 4 / s_c ^ 2 + 4 / s₀₁ ^ 2 + 4 / s₀₂ ^ 2 + S_ρ
  set C_z : ℝ := 8 * m / s_c ^ 2 + 8 * m / s₀₁ ^ 2 + 8 * m / s₀₂ ^ 2 + S_z
  refine ⟨max C_ρ C_z, le_trans (by positivity) (le_max_left C_ρ C_z), fun ρ hρ z hz ↦ ?_⟩
  have hρ0 : 0 < ρ := hρ.1
  have hza : a ≤ z := hz.1
  have hzb : z ≤ b := hz.2
  have htail_bd : ∀ k : ℕ,
      |partialRho (periodicRodTerm L m (k + 1)) (ρ, z)| ≤ (8 / L ^ 2) * ρ / ((k : ℝ) + 1) ^ 2 ∧
      |partialZ (periodicRodTerm L m (k + 1)) (ρ, z)| ≤ (16 * m / L ^ 2) / ((k : ℝ) + 1) ^ 2 := by
    intro k
    set s : ℝ := (((k + 1 : ℕ) : ℝ) + 1) * L
    have hs0 : 0 < s := by positivity
    have hk_eq : s = ((k : ℝ) + 2) * L := by dsimp [s]; push_cast; ring
    have hw1 : s / 2 ≤ s - z - m := by
      have : ((k : ℝ) + 2) * L / 2 ≤ ((k : ℝ) + 1) * L := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k, hL]
      linarith [hk_eq]
    have hw2 : s / 2 ≤ s + z - m := by
      have : ((k : ℝ) + 2) * L / 2 ≤ ((k : ℝ) + 2) * L := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k, hL]
      linarith [hk_eq]
    have hρ1 := abs_partialRho_rodPot_pos_le hm hρ0 hs0 hw1
    have hρ2 := abs_partialRho_rodPot_pos_le hm hρ0 hs0 hw2
    have hz1 := abs_partialZ_rodPot_pos_le hm hρ0 hs0 hw1
    have hz2 := abs_partialZ_rodPot_pos_le hm hρ0 hs0 hw2
    have hneg : partialRho (rodPot m) (ρ, z - s) = partialRho (rodPot m) (ρ, s - z) := by
      rw [← partialRho_rodPot_neg_z hρ0]; congr 1; ext <;> simp
    have hnegz : partialZ (rodPot m) (ρ, z - s) = -partialZ (rodPot m) (ρ, s - z) := by
      rw [← partialZ_rodPot_neg_z hρ0]; congr 1; ext <;> simp
    have hs_ge : ((k : ℝ) + 1) * L ≤ s := by
      rw [hk_eq]; nlinarith [hL.le]
    have hs2_ge : L ^ 2 * ((k : ℝ) + 1) ^ 2 ≤ s ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hs_ge 2
      linarith [show (((k : ℝ) + 1) * L) ^ 2 = L ^ 2 * ((k : ℝ) + 1) ^ 2 by ring]
    refine ⟨?_, ?_⟩
    · rw [partialRho_periodicRodTerm (k + 1) hρ0]
      change |partialRho (rodPot m) (ρ, z - s) + partialRho (rodPot m) (ρ, z + s)| ≤ _
      rw [hneg]
      calc |partialRho (rodPot m) (ρ, s - z) + partialRho (rodPot m) (ρ, z + s)|
          ≤ |partialRho (rodPot m) (ρ, s - z)| + |partialRho (rodPot m) (ρ, z + s)| :=
            abs_add_le _ _
        _ ≤ 4 * ρ / s ^ 2 + 4 * ρ / s ^ 2 :=
            add_le_add hρ1 (by simpa [add_comm z s] using hρ2)
        _ = 8 * ρ / s ^ 2 := by ring
        _ ≤ 8 * ρ / (L ^ 2 * ((k : ℝ) + 1) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hs2_ge
        _ = (8 / L ^ 2) * ρ / ((k : ℝ) + 1) ^ 2 := by
            field_simp [hL.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
    · rw [partialZ_periodicRodTerm (k + 1) hρ0]
      change |partialZ (rodPot m) (ρ, z - s) + partialZ (rodPot m) (ρ, z + s)| ≤ _
      rw [hnegz]
      calc |-partialZ (rodPot m) (ρ, s - z) + partialZ (rodPot m) (ρ, z + s)|
          ≤ |-partialZ (rodPot m) (ρ, s - z)| + |partialZ (rodPot m) (ρ, z + s)| :=
            abs_add_le _ _
        _ = |partialZ (rodPot m) (ρ, s - z)| + |partialZ (rodPot m) (ρ, z + s)| := by rw [abs_neg]
        _ ≤ 8 * m / s ^ 2 + 8 * m / s ^ 2 :=
            add_le_add hz1 (by simpa [add_comm z s] using hz2)
        _ = 16 * m / s ^ 2 := by ring
        _ ≤ 16 * m / (L ^ 2 * ((k : ℝ) + 1) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hs2_ge
        _ = (16 * m / L ^ 2) / ((k : ℝ) + 1) ^ 2 := by
            field_simp [hL.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
  have hsum_ρ : Summable (fun n : ℕ ↦ partialRho (periodicRodTerm L m n) (ρ, z)) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_norm_bounded (summable_inv_nat_add_one_sq ((8 / L ^ 2) * ρ)) fun k ↦ by
      rw [Real.norm_eq_abs]; exact (htail_bd k).1
  have hsum_z : Summable (fun n : ℕ ↦ partialZ (periodicRodTerm L m n) (ρ, z)) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_norm_bounded (summable_inv_nat_add_one_sq (16 * m / L ^ 2)) fun k ↦ by
      rw [Real.norm_eq_abs]; exact (htail_bd k).2
  have hc_ρ := abs_partialRho_rodPot_pos_le hm hρ0 hs_c (by linarith : s_c / 2 ≤ z - m)
  have hc_z := abs_partialZ_rodPot_pos_le hm hρ0 hs_c (by linarith : s_c / 2 ≤ z - m)
  have h01_ρ : |partialRho (rodPot m) (ρ, z - 1 * L)| ≤ 4 * ρ / s₀₁ ^ 2 := by
    rw [show (ρ, z - 1 * L) = (ρ, -(L - z)) by ext <;> simp, partialRho_rodPot_neg_z hρ0]
    exact abs_partialRho_rodPot_pos_le hm hρ0 hs₀₁ (by linarith : s₀₁ / 2 ≤ L - z - m)
  have h02_ρ : |partialRho (rodPot m) (ρ, z + 1 * L)| ≤ 4 * ρ / s₀₂ ^ 2 := by
    rw [show z + 1 * L = L + z by ring]
    exact abs_partialRho_rodPot_pos_le hm hρ0 hs₀₂ (by linarith : s₀₂ / 2 ≤ L + z - m)
  have h01_z : |partialZ (rodPot m) (ρ, z - 1 * L)| ≤ 8 * m / s₀₁ ^ 2 := by
    rw [show (ρ, z - 1 * L) = (ρ, -(L - z)) by ext <;> simp, partialZ_rodPot_neg_z hρ0,
      abs_neg]
    exact abs_partialZ_rodPot_pos_le hm hρ0 hs₀₁ (by linarith : s₀₁ / 2 ≤ L - z - m)
  have h02_z : |partialZ (rodPot m) (ρ, z + 1 * L)| ≤ 8 * m / s₀₂ ^ 2 := by
    rw [show z + 1 * L = L + z by ring]
    exact abs_partialZ_rodPot_pos_le hm hρ0 hs₀₂ (by linarith : s₀₂ / 2 ≤ L + z - m)
  have h0_ρ : |partialRho (periodicRodTerm L m 0) (ρ, z)| ≤ (4 / s₀₁ ^ 2 + 4 / s₀₂ ^ 2) * ρ := by
    rw [partialRho_periodicRodTerm 0 hρ0]
    simp only [Nat.cast_zero, zero_add, one_mul]
    calc |partialRho (rodPot m) (ρ, z - L) + partialRho (rodPot m) (ρ, z + L)|
        ≤ |partialRho (rodPot m) (ρ, z - L)| + |partialRho (rodPot m) (ρ, z + L)| :=
          abs_add_le _ _
      _ ≤ 4 * ρ / s₀₁ ^ 2 + 4 * ρ / s₀₂ ^ 2 := by
          simpa using add_le_add h01_ρ h02_ρ
      _ = (4 / s₀₁ ^ 2 + 4 / s₀₂ ^ 2) * ρ := by ring
  have h0_z : |partialZ (periodicRodTerm L m 0) (ρ, z)| ≤ 8 * m / s₀₁ ^ 2 + 8 * m / s₀₂ ^ 2 := by
    rw [partialZ_periodicRodTerm 0 hρ0]
    simp only [Nat.cast_zero, zero_add, one_mul]
    calc |partialZ (rodPot m) (ρ, z - L) + partialZ (rodPot m) (ρ, z + L)|
        ≤ |partialZ (rodPot m) (ρ, z - L)| + |partialZ (rodPot m) (ρ, z + L)| := abs_add_le _ _
      _ ≤ 8 * m / s₀₁ ^ 2 + 8 * m / s₀₂ ^ 2 := by simpa using add_le_add h01_z h02_z
  have htail_ρ_sum : |∑' k : ℕ, partialRho (periodicRodTerm L m (k + 1)) (ρ, z)| ≤ S_ρ * ρ := by
    have hs1 := (summable_nat_add_iff 1).mpr hsum_ρ
    have hle := hs1.norm.tsum_le_tsum (fun k ↦ by rw [Real.norm_eq_abs]; exact (htail_bd k).1)
      (summable_inv_nat_add_one_sq ((8 / L ^ 2) * ρ))
    have hts : (∑' k : ℕ, (8 / L ^ 2) * ρ / ((k : ℝ) + 1) ^ 2) = S_ρ * ρ := by
      dsimp [S_ρ]; rw [← tsum_mul_right]; refine tsum_congr fun k ↦ ?_; ring
    exact (norm_tsum_le_tsum_norm hs1.norm).trans (by simpa [Real.norm_eq_abs, hts] using hle)
  have htail_z_sum : |∑' k : ℕ, partialZ (periodicRodTerm L m (k + 1)) (ρ, z)| ≤ S_z := by
    have hs1 := (summable_nat_add_iff 1).mpr hsum_z
    have hle := hs1.norm.tsum_le_tsum (fun k ↦ by rw [Real.norm_eq_abs]; exact (htail_bd k).2)
      (summable_inv_nat_add_one_sq (16 * m / L ^ 2))
    exact (norm_tsum_le_tsum_norm hs1.norm).trans (by simpa [Real.norm_eq_abs, S_z] using hle)
  refine ⟨?_, ?_⟩
  · rw [partialRho_periodicRod hL hm hρ0, ← hsum_ρ.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    calc |partialRho (rodPot m) (ρ, z) + (partialRho (periodicRodTerm L m 0) (ρ, z) +
            ∑' k : ℕ, partialRho (periodicRodTerm L m (k + 1)) (ρ, z))|
        ≤ |partialRho (rodPot m) (ρ, z)| +
            (|partialRho (periodicRodTerm L m 0) (ρ, z)| +
              |∑' k : ℕ, partialRho (periodicRodTerm L m (k + 1)) (ρ, z)|) := by
          calc _ ≤ |partialRho (rodPot m) (ρ, z)| +
                |partialRho (periodicRodTerm L m 0) (ρ, z) +
                  ∑' k : ℕ, partialRho (periodicRodTerm L m (k + 1)) (ρ, z)| := abs_add_le _ _
            _ ≤ _ := add_le_add_right (abs_add_le _ _) _
      _ ≤ 4 * ρ / s_c ^ 2 + ((4 / s₀₁ ^ 2 + 4 / s₀₂ ^ 2) * ρ + S_ρ * ρ) :=
          add_le_add hc_ρ (add_le_add h0_ρ htail_ρ_sum)
      _ = C_ρ * ρ := by dsimp [C_ρ]; ring
      _ ≤ max C_ρ C_z * ρ := mul_le_mul_of_nonneg_right (le_max_left C_ρ C_z) hρ0.le
  · rw [partialZ_periodicRod hL hm hρ0, ← hsum_z.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    calc |partialZ (rodPot m) (ρ, z) + (partialZ (periodicRodTerm L m 0) (ρ, z) +
            ∑' k : ℕ, partialZ (periodicRodTerm L m (k + 1)) (ρ, z))|
        ≤ |partialZ (rodPot m) (ρ, z)| +
            (|partialZ (periodicRodTerm L m 0) (ρ, z)| +
              |∑' k : ℕ, partialZ (periodicRodTerm L m (k + 1)) (ρ, z)|) := by
          calc _ ≤ |partialZ (rodPot m) (ρ, z)| +
                |partialZ (periodicRodTerm L m 0) (ρ, z) +
                  ∑' k : ℕ, partialZ (periodicRodTerm L m (k + 1)) (ρ, z)| := abs_add_le _ _
            _ ≤ _ := add_le_add_right (abs_add_le _ _) _
      _ ≤ 8 * m / s_c ^ 2 + ((8 * m / s₀₁ ^ 2 + 8 * m / s₀₂ ^ 2) + S_z) :=
          add_le_add hc_z (add_le_add h0_z htail_z_sum)
      _ = C_z := by dsimp [C_z]; ring
      _ ≤ max C_ρ C_z := le_max_right C_ρ C_z

theorem tendsto_axis_partialRho_periodicRod {L m z : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hz : z ∈ Ioo m (L - m)) :
    Tendsto (fun ρ ↦ partialRho (periodicRod L m) (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := axis_periodicRod_bounds hL hm hz.1 le_rfl hz.2
  have h0 : Tendsto (fun ρ : ℝ ↦ C * ρ) (𝓝[>] 0) (𝓝 (C * 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.mul continuous_id).tendsto 0)
  have h1 : Tendsto (fun ρ : ℝ ↦ -C * ρ) (𝓝[>] 0) (𝓝 (-C * 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.mul continuous_id).tendsto 0)
  simp only [mul_zero] at h0 h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h0 ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ρ hρ
    linarith [(abs_le.mp (hbd ρ hρ z ⟨le_rfl, le_rfl⟩).1).1]
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ρ hρ
    exact (abs_le.mp (hbd ρ hρ z ⟨le_rfl, le_rfl⟩).1).2

end BoundaryBoundsAndLimits

/-! ### 3. Uniform Large-$\rho$ Logarithmic Asymptotic -/

section LargeRhoAsymptotic

private lemma abs_sqrt_add_sq_sub_le {ρ s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.sqrt (ρ ^ 2 + s ^ 2) - Real.sqrt (ρ ^ 2 + t ^ 2)| ≤ |s - t| := by
  by_cases hst : s = t
  · subst hst; simp
  set Rs : ℝ := Real.sqrt (ρ ^ 2 + s ^ 2)
  set Rt : ℝ := Real.sqrt (ρ ^ 2 + t ^ 2)
  have hs_le : s ≤ Rs := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ρ])
  have ht_le : t ≤ Rt := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ρ])
  have hst_pos : 0 < s + t := lt_of_le_of_ne (add_nonneg hs ht) fun h ↦
    hst (by linarith)
  have hR_pos : 0 < Rs + Rt := lt_of_lt_of_le hst_pos (add_le_add hs_le ht_le)
  have hdiff : (Rs - Rt) * (Rs + Rt) = (s - t) * (s + t) := by
    have h1 : Rs ^ 2 = ρ ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : Rt ^ 2 = ρ ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have habs_eq : |Rs - Rt| * (Rs + Rt) = |s - t| * (s + t) := by
    calc |Rs - Rt| * (Rs + Rt) = |Rs - Rt| * |Rs + Rt| := by rw [abs_of_pos hR_pos]
      _ = |(Rs - Rt) * (Rs + Rt)| := (abs_mul _ _).symm
      _ = |(s - t) * (s + t)| := by rw [hdiff]
      _ = |s - t| * |s + t| := abs_mul _ _
      _ = |s - t| * (s + t) := by rw [abs_of_pos hst_pos]
  have hle : |Rs - Rt| * (Rs + Rt) ≤ |s - t| * (Rs + Rt) := by
    rw [habs_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add hs_le ht_le) (abs_nonneg _)
  exact le_of_mul_le_mul_right hle hR_pos

private lemma rodPot_le_two_mul {m ρ w : ℝ} (hm : 0 < m) (hρ : 1 ≤ ρ) :
    0 ≤ rodPot m (ρ, w) ∧ rodPot m (ρ, w) ≤ 2 * m := by
  have hρ0 : 0 < ρ := by linarith
  refine ⟨rodPot_nonneg hm.le hρ0, ?_⟩
  rw [rodPot_eq_intervalIntegral hρ0]
  have hpt : ∀ t ∈ uIoc (w - m) (w + m),
      ‖(Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹‖ ≤ (1 : ℝ) := fun t _ ↦ by
    have hge1 : 1 ≤ Real.sqrt (ρ ^ 2 + t ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hge1
  have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := w - m) (b := w + m) hpt
  rw [Real.norm_eq_abs, show w + m - (w - m) = 2 * m by ring,
    abs_of_pos (by linarith : 0 < 2 * m), one_mul] at hni
  exact le_trans (le_abs_self _) hni

private lemma rodPot_uniform_dipole {m L ρ w s : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hρ : 0 < ρ) (hs : 0 < s) (hw : s / 2 ≤ w - m) (hws : |w - s| ≤ L) :
    |rodPot m (ρ, w) - 2 * m / Real.sqrt (ρ ^ 2 + s ^ 2)| ≤ 8 * m * (L + m) / s ^ 2 := by
  have hRs_pos : 0 < Real.sqrt (ρ ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hRs_ge : s ≤ Real.sqrt (ρ ^ 2 + s ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ρ])
  have hle : w - m ≤ w + m := by linarith
  rw [rodPot_eq_intervalIntegral hρ]
  have hconst : 2 * m / Real.sqrt (ρ ^ 2 + s ^ 2) =
      ∫ _t in (w - m)..(w + m), (Real.sqrt (ρ ^ 2 + s ^ 2))⁻¹ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hRs_pos.ne']
    ring
  have hint_R : IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹)
      volume (w - m) (w + m) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact Continuous.inv₀ (Continuous.sqrt (by fun_prop)) fun t ↦
      (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hconst, ← intervalIntegral.integral_sub hint_R intervalIntegrable_const]
  have hpt : ∀ t ∈ uIoc (w - m) (w + m),
      ‖(Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹ - (Real.sqrt (ρ ^ 2 + s ^ 2))⁻¹‖ ≤
        4 * (L + m) / s ^ 2 := by
    intro t ht
    rw [uIoc_of_le hle, mem_Ioc] at ht
    have ht0 : s / 2 ≤ t := by linarith [ht.1]
    have ht_pos : 0 < t := by linarith
    have hRt_pos : 0 < Real.sqrt (ρ ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hRt_ge : t ≤ Real.sqrt (ρ ^ 2 + t ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ρ])
    have hts_abs : |t - s| ≤ L + m := by
      have htw : |t - w| ≤ m := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc |t - s| = |(t - w) + (w - s)| := by ring_nf
        _ ≤ |t - w| + |w - s| := abs_add_le _ _
        _ ≤ m + L := add_le_add htw hws
        _ = L + m := by ring
    have hRdiff : |Real.sqrt (ρ ^ 2 + s ^ 2) - Real.sqrt (ρ ^ 2 + t ^ 2)| ≤ L + m :=
      (abs_sqrt_add_sq_sub_le hs.le ht_pos.le).trans
        (by simpa [abs_sub_comm] using hts_abs)
    have hprod_den : s ^ 2 / 4 ≤ Real.sqrt (ρ ^ 2 + t ^ 2) * Real.sqrt (ρ ^ 2 + s ^ 2) := by
      have h1 : s / 2 ≤ Real.sqrt (ρ ^ 2 + t ^ 2) := ht0.trans hRt_ge
      have h2 : s / 2 ≤ Real.sqrt (ρ ^ 2 + s ^ 2) := by linarith
      have := mul_le_mul h1 h2 (by positivity) hRt_pos.le
      linarith
    have heq : (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹ - (Real.sqrt (ρ ^ 2 + s ^ 2))⁻¹ =
        (Real.sqrt (ρ ^ 2 + s ^ 2) - Real.sqrt (ρ ^ 2 + t ^ 2)) /
          (Real.sqrt (ρ ^ 2 + t ^ 2) * Real.sqrt (ρ ^ 2 + s ^ 2)) := by
      field_simp [hRt_pos.ne', hRs_pos.ne']
    rw [Real.norm_eq_abs, heq, abs_div,
      abs_of_pos (mul_pos hRt_pos hRs_pos),
      div_le_div_iff₀ (mul_pos hRt_pos hRs_pos) (sq_pos_of_pos hs)]
    calc |Real.sqrt (ρ ^ 2 + s ^ 2) - Real.sqrt (ρ ^ 2 + t ^ 2)| * s ^ 2
        ≤ (L + m) * s ^ 2 := mul_le_mul_of_nonneg_right hRdiff (sq_nonneg s)
      _ = (4 * (L + m)) * (s ^ 2 / 4) := by ring
      _ ≤ (4 * (L + m)) * (Real.sqrt (ρ ^ 2 + t ^ 2) * Real.sqrt (ρ ^ 2 + s ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod_den (by positivity)
  have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, show w + m - (w - m) = 2 * m by ring,
    abs_of_pos (by linarith : 0 < 2 * m)] at hni
  calc |∫ t in (w - m)..(w + m), ((Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹ -
          (Real.sqrt (ρ ^ 2 + s ^ 2))⁻¹)|
      ≤ (4 * (L + m) / s ^ 2) * (2 * m) := hni
    _ = 8 * m * (L + m) / s ^ 2 := by ring

private lemma hasDerivAt_log_sqrt_add_scaled {L ρ x : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hx : 0 < x) :
    HasDerivAt
      (fun t : ℝ ↦ L⁻¹ * (Real.log (Real.sqrt (ρ ^ 2 + (t * L) ^ 2) + t * L) -
        Real.log (t * L)))
      ((Real.sqrt (ρ ^ 2 + (x * L) ^ 2))⁻¹ - (x * L)⁻¹) x := by
  set u : ℝ := x * L
  have hu : 0 < u := mul_pos hx hL
  have hRu : 0 < Real.sqrt (ρ ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have harg_pos : 0 < Real.sqrt (ρ ^ 2 + u ^ 2) + u := by positivity
  have hmul : HasDerivAt (fun t : ℝ ↦ t * L) L x := by
    simpa using (hasDerivAt_id x).mul_const L
  have hsq : HasDerivAt (fun t : ℝ ↦ ρ ^ 2 + (t * L) ^ 2) (2 * u * L) x := by
    have hp := hmul.pow 2
    simpa [u, mul_assoc] using (hasDerivAt_const x (ρ ^ 2)).fun_add hp
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (ρ ^ 2 + (t * L) ^ 2))
      ((u * L) / Real.sqrt (ρ ^ 2 + u ^ 2)) x := by
    refine ((Real.hasDerivAt_sqrt (by positivity : ρ ^ 2 + u ^ 2 ≠ 0)).comp x hsq).congr_deriv ?_
    field_simp [hRu.ne']
  have hlog1 : HasDerivAt
      (fun t : ℝ ↦ Real.log (Real.sqrt (ρ ^ 2 + (t * L) ^ 2) + t * L))
      (L / Real.sqrt (ρ ^ 2 + u ^ 2)) x := by
    refine ((hsqrt.fun_add hmul).log harg_pos.ne').congr_deriv ?_
    dsimp [u]
    field_simp [hRu.ne', harg_pos.ne']; ring
  have hlog2 : HasDerivAt (fun t : ℝ ↦ Real.log (t * L)) (L / u) x :=
    hmul.log hu.ne'
  refine ((hlog1.fun_sub hlog2).const_mul L⁻¹).congr_deriv ?_
  field_simp [hL.ne', hRu.ne', hu.ne']

private lemma periodicRod_tail_log_asymp {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (N₀ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ≥ (1 : ℝ),
      |∑' k : ℕ, (4 * m / Real.sqrt (ρ ^ 2 + (((k + N₀ : ℕ) + 1 : ℝ) * L) ^ 2) -
          4 * m / (((k + N₀ : ℕ) + 1 : ℝ) * L)) -
        (-(4 * m / L) * Real.log ρ)| ≤ C := by
  set u₁ : ℝ := ((N₀ : ℝ) + 1) * L
  have hu₁ : 0 < u₁ := by positivity
  set C₀ : ℝ := L⁻¹ * Real.log 2 + u₁⁻¹ +
    L⁻¹ * (|Real.log u₁| + |Real.log (1 + 2 * u₁)|)
  refine ⟨4 * m * C₀, by positivity, fun ρ hρ ↦ ?_⟩
  have hρ0 : 0 < ρ := by linarith
  let g : ℝ → ℝ := fun x ↦ (Real.sqrt (ρ ^ 2 + (x * L) ^ 2))⁻¹ - (x * L)⁻¹
  let F : ℝ → ℝ := fun x ↦
    L⁻¹ * (Real.log (Real.sqrt (ρ ^ 2 + (x * L) ^ 2) + x * L) - Real.log (x * L))
  have hg_sum : Summable (fun k : ℕ ↦ g ((k + N₀ : ℕ) + 1 : ℝ)) := by
    refine Summable.of_norm_bounded (summable_inv_nat_add_one_sq (ρ ^ 2 / L ^ 3)) fun k ↦ ?_
    set x : ℝ := ((k + N₀ : ℕ) + 1 : ℝ)
    have hx1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) (k + N₀)]
    have hx0 : 0 < x := by linarith
    have hk1 : ((k : ℝ) + 1) ≤ x := by
      dsimp [x]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N₀]
    have hxL : 0 < x * L := mul_pos hx0 hL
    have hR : 0 < Real.sqrt (ρ ^ 2 + (x * L) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hR_ge : x * L ≤ Real.sqrt (ρ ^ 2 + (x * L) ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ρ])
    have heq : g x = -(ρ ^ 2 / (x * L * Real.sqrt (ρ ^ 2 + (x * L) ^ 2) *
        (Real.sqrt (ρ ^ 2 + (x * L) ^ 2) + x * L))) := by
      have hsq : (Real.sqrt (ρ ^ 2 + (x * L) ^ 2) - x * L) *
          (Real.sqrt (ρ ^ 2 + (x * L) ^ 2) + x * L) = ρ ^ 2 := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ ρ ^ 2 + (x * L) ^ 2)]
      dsimp [g]
      field_simp [hR.ne', hxL.ne', (by positivity : Real.sqrt (ρ ^ 2 + (x * L) ^ 2) + x * L ≠ 0)]
      ring_nf at hsq ⊢
      linarith
    have hden : (x * L) ^ 3 ≤ x * L * Real.sqrt (ρ ^ 2 + (x * L) ^ 2) *
        (Real.sqrt (ρ ^ 2 + (x * L) ^ 2) + x * L) := by
      have h1 : (x * L) * (x * L) ≤ x * L * Real.sqrt (ρ ^ 2 + (x * L) ^ 2) :=
        mul_le_mul_of_nonneg_left hR_ge hxL.le
      have h2 : x * L ≤ Real.sqrt (ρ ^ 2 + (x * L) ^ 2) + x * L := by linarith
      nlinarith [mul_le_mul h1 h2 hxL.le (by positivity)]
    have hk_cub : ((k : ℝ) + 1) ^ 2 * L ^ 3 ≤ (x * L) ^ 3 := by
      have hk23 : ((k : ℝ) + 1) ^ 2 ≤ x ^ 3 := by
        have hk2 : ((k : ℝ) + 1) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hk1 2
        nlinarith [sq_nonneg x]
      calc ((k : ℝ) + 1) ^ 2 * L ^ 3 ≤ x ^ 3 * L ^ 3 :=
            mul_le_mul_of_nonneg_right hk23 (pow_nonneg hL.le 3)
        _ = (x * L) ^ 3 := by ring
    rw [Real.norm_eq_abs, heq, abs_neg, abs_of_nonneg (by positivity)]
    calc ρ ^ 2 / (x * L * Real.sqrt (ρ ^ 2 + (x * L) ^ 2) *
            (Real.sqrt (ρ ^ 2 + (x * L) ^ 2) + x * L))
        ≤ ρ ^ 2 / (x * L) ^ 3 := div_le_div_of_nonneg_left (sq_nonneg ρ) (by positivity) hden
      _ ≤ ρ ^ 2 / (((k : ℝ) + 1) ^ 2 * L ^ 3) :=
          div_le_div_of_nonneg_left (sq_nonneg ρ) (by positivity) hk_cub
      _ = (ρ ^ 2 / L ^ 3) / ((k : ℝ) + 1) ^ 2 := by
          field_simp [hL.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
  have hg_mono : MonotoneOn g (Ici (1 : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
    have hform : ∀ z : ℝ, 0 < z →
        g z = -(ρ ^ 2 / (z * L * Real.sqrt (ρ ^ 2 + (z * L) ^ 2) *
          (Real.sqrt (ρ ^ 2 + (z * L) ^ 2) + z * L))) := fun z hz ↦ by
      have hzL : 0 < z * L := mul_pos hz hL
      have hR : 0 < Real.sqrt (ρ ^ 2 + (z * L) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hsq : (Real.sqrt (ρ ^ 2 + (z * L) ^ 2) - z * L) *
          (Real.sqrt (ρ ^ 2 + (z * L) ^ 2) + z * L) = ρ ^ 2 := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ ρ ^ 2 + (z * L) ^ 2)]
      dsimp [g]
      field_simp [hR.ne', hzL.ne', (by positivity : Real.sqrt (ρ ^ 2 + (z * L) ^ 2) + z * L ≠ 0)]
      ring_nf at hsq ⊢
      linarith
    rw [hform x hx0, hform y hy0]
    have h1 : x * L ≤ y * L := mul_le_mul_of_nonneg_right hxy hL.le
    have h2 : Real.sqrt (ρ ^ 2 + (x * L) ^ 2) ≤ Real.sqrt (ρ ^ 2 + (y * L) ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hxL0 : 0 ≤ x * L := mul_nonneg hx0.le hL.le
      nlinarith [hxL0, h1]
    have hden_le : x * L * Real.sqrt (ρ ^ 2 + (x * L) ^ 2) *
          (Real.sqrt (ρ ^ 2 + (x * L) ^ 2) + x * L) ≤
        y * L * Real.sqrt (ρ ^ 2 + (y * L) ^ 2) *
          (Real.sqrt (ρ ^ 2 + (y * L) ^ 2) + y * L) := by
      have hm1 := mul_le_mul h1 h2 (by positivity) (by positivity)
      exact mul_le_mul hm1 (add_le_add h2 h1) (by positivity) (by positivity)
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg ρ)
      (by positivity : 0 < x * L * Real.sqrt (ρ ^ 2 + (x * L) ^ 2) *
        (Real.sqrt (ρ ^ 2 + (x * L) ^ 2) + x * L)) hden_le
    linarith
  have hg_cont : ContinuousOn g (Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ (Real.sqrt (ρ ^ 2 + (x * L) ^ 2))⁻¹) (Ioi 0) :=
      (Continuous.inv₀ (Continuous.sqrt (by fun_prop)) fun x ↦
        (Real.sqrt_pos.mpr (by positivity)).ne').continuousOn
    have h2 : ContinuousOn (fun x : ℝ ↦ (x * L)⁻¹) (Ioi 0) :=
      (continuous_id.mul continuous_const).continuousOn.inv₀ fun x hx ↦
        (mul_pos hx hL).ne'
    exact h1.sub h2
  have hstep_int : ∀ k : ℕ,
      let a : ℝ := ((k + N₀ : ℕ) + 1 : ℝ)
      g a ≤ F (a + 1) - F a ∧ F (a + 1) - F a ≤ g (a + 1) := fun k ↦ by
    intro a
    have ha1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) (k + N₀)]
    have ha0 : 0 < a := by linarith
    have hint : IntervalIntegrable g volume a (a + 1) :=
      (hg_cont.mono (fun x hx ↦ by
        rw [uIcc_of_le (by linarith : a ≤ a + 1)] at hx
        exact lt_of_lt_of_le ha0 hx.1)).intervalIntegrable
    have hftc : ∫ x in a..(a + 1), g x = F (a + 1) - F a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ by
          rw [uIcc_of_le (by linarith : a ≤ a + 1)] at hx
          exact hasDerivAt_log_sqrt_add_scaled hL hρ0 (lt_of_lt_of_le ha0 hx.1))
        hint
    have hlo : g a ≤ ∫ x in a..(a + 1), g x := by
      have hc : g a = ∫ _x in a..(a + 1), g a := by simp
      rw [hc]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint
        fun x hx ↦ ?_
      exact hg_mono ha1 (le_trans ha1 hx.1) hx.1
    have hhi : ∫ x in a..(a + 1), g x ≤ g (a + 1) := by
      have hc : g (a + 1) = ∫ _x in a..(a + 1), g (a + 1) := by simp
      rw [hc]
      refine intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
        fun x hx ↦ ?_
      exact @hg_mono x (le_trans ha1 hx.1) (a + 1) (show (1 : ℝ) ≤ a + 1 by linarith) hx.2
    exact ⟨hlo.trans_eq hftc, hftc.symm.trans_le hhi⟩
  have hshift_sum : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, g ((k + N₀ : ℕ) + 1 : ℝ)) + g (((K + N₀ : ℕ) + 1 : ℝ)) =
      g ((N₀ : ℝ) + 1) + ∑ k ∈ Finset.range K, g (((k + 1 + N₀ : ℕ) + 1 : ℝ)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have heq1 : (((K + 1 + N₀ : ℕ) + 1 : ℝ)) = (((K + N₀ : ℕ) + 1 : ℝ) + 1) := by
        push_cast; ring
      have heq2 : (∑ x ∈ Finset.range K, g ((x + N₀ : ℕ) + 1 : ℝ)) +
          g (((K + N₀ : ℕ) + 1 : ℝ)) =
          g ((N₀ : ℝ) + 1) + ∑ x ∈ Finset.range K, g (((x + 1 + N₀ : ℕ) + 1 : ℝ)) := ih
      linarith
  have hsum_bounds : ∀ K : ℕ,
      F (((K + N₀ : ℕ) + 1 : ℝ)) - F ((N₀ : ℝ) + 1) - g (((K + N₀ : ℕ) + 1 : ℝ)) +
          g ((N₀ : ℝ) + 1) ≤
        ∑ k ∈ Finset.range K, g ((k + N₀ : ℕ) + 1 : ℝ) ∧
      ∑ k ∈ Finset.range K, g ((k + N₀ : ℕ) + 1 : ℝ) ≤
        F (((K + N₀ : ℕ) + 1 : ℝ)) - F ((N₀ : ℝ) + 1) := fun K ↦ by
    have htel : ∑ k ∈ Finset.range K,
        (F (((k + 1 + N₀ : ℕ) + 1 : ℝ)) - F (((k + N₀ : ℕ) + 1 : ℝ))) =
        F (((K + N₀ : ℕ) + 1 : ℝ)) - F ((N₀ : ℝ) + 1) := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        have heq1 : (((K + 1 + N₀ : ℕ) + 1 : ℝ)) = ((K + N₀ : ℕ) + 1 : ℝ) + 1 := by
          push_cast; ring
        rw [heq1]; ring
    have hupper : ∑ k ∈ Finset.range K, g ((k + N₀ : ℕ) + 1 : ℝ) ≤
        F (((K + N₀ : ℕ) + 1 : ℝ)) - F ((N₀ : ℝ) + 1) := by
      rw [← htel]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have heq : (((k + 1 + N₀ : ℕ) + 1 : ℝ)) = ((k + N₀ : ℕ) + 1 : ℝ) + 1 := by
        push_cast; ring
      rw [heq]
      exact (hstep_int k).1
    have hlower : F (((K + N₀ : ℕ) + 1 : ℝ)) - F ((N₀ : ℝ) + 1) ≤
        ∑ k ∈ Finset.range K, g (((k + 1 + N₀ : ℕ) + 1 : ℝ)) := by
      rw [← htel]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have heq : (((k + 1 + N₀ : ℕ) + 1 : ℝ)) = ((k + N₀ : ℕ) + 1 : ℝ) + 1 := by
        push_cast; ring
      rw [heq]
      exact (hstep_int k).2
    exact ⟨by linarith [hshift_sum K], hupper⟩
  have hF_lim : Tendsto (fun K : ℕ ↦ F (((K + N₀ : ℕ) + 1 : ℝ)))
      atTop (𝓝 (L⁻¹ * Real.log 2)) := by
    have hF_rw : ∀ K : ℕ, F (((K + N₀ : ℕ) + 1 : ℝ)) =
        L⁻¹ * Real.log (Real.sqrt ((ρ / (((K + N₀ : ℕ) + 1 : ℝ) * L)) ^ 2 + 1) + 1) :=
      fun K ↦ by
        set u : ℝ := ((K + N₀ : ℕ) + 1 : ℝ) * L
        have hu : 0 < u := by positivity
        have hR : 0 < Real.sqrt (ρ ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hdiv : (Real.sqrt (ρ ^ 2 + u ^ 2) + u) / u =
            Real.sqrt ((ρ / u) ^ 2 + 1) + 1 := by
          have hs : Real.sqrt (ρ ^ 2 + u ^ 2) / u = Real.sqrt ((ρ / u) ^ 2 + 1) := by
            rw [← Real.sqrt_sq hu.le, ← Real.sqrt_div (by positivity), Real.sqrt_sq hu.le]
            congr 1; field_simp [hu.ne']
          rw [add_div, div_self hu.ne', hs]
        dsimp [F]
        change L⁻¹ * (Real.log (Real.sqrt (ρ ^ 2 + u ^ 2) + u) - Real.log u) = _
        rw [← Real.log_div (by positivity) hu.ne', hdiv]
    have hu_top : Tendsto (fun K : ℕ ↦ (((K + N₀ : ℕ) + 1 : ℝ) * L)) atTop atTop := by
      have hk : Tendsto (fun K : ℕ ↦ ((K + N₀ : ℕ) + 1 : ℝ)) atTop atTop := by
        have h1 : Tendsto (fun K : ℕ ↦ ((K : ℝ) + (N₀ : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
        simpa [Nat.cast_add, add_assoc] using h1
      exact hk.atTop_mul_const hL
    have hquot : Tendsto (fun K : ℕ ↦ ρ / (((K + N₀ : ℕ) + 1 : ℝ) * L)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hu_top
    have hlog_in : Tendsto
        (fun K : ℕ ↦ Real.sqrt ((ρ / (((K + N₀ : ℕ) + 1 : ℝ) * L)) ^ 2 + 1) + 1)
        atTop (𝓝 (Real.sqrt ((0 : ℝ) ^ 2 + 1) + 1)) :=
      ((hquot.pow 2).add tendsto_const_nhds).sqrt.add tendsto_const_nhds
    have h2 : Real.sqrt ((0 : ℝ) ^ 2 + 1) + 1 = 2 := by norm_num
    rw [h2] at hlog_in
    have hres : Tendsto
        (fun K : ℕ ↦
          L⁻¹ * Real.log (Real.sqrt ((ρ / (((K + N₀ : ℕ) + 1 : ℝ) * L)) ^ 2 + 1) + 1))
        atTop (𝓝 (L⁻¹ * Real.log 2)) :=
      tendsto_const_nhds.mul ((Real.continuousAt_log (by norm_num)).tendsto.comp hlog_in)
    exact hres.congr fun K ↦ (hF_rw K).symm
  have hts_lim : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, g ((k + N₀ : ℕ) + 1 : ℝ))
      atTop (𝓝 (∑' k : ℕ, g ((k + N₀ : ℕ) + 1 : ℝ))) :=
    hg_sum.hasSum.tendsto_sum_nat
  have hg_tail0 : Tendsto (fun K : ℕ ↦ g (((K + N₀ : ℕ) + 1 : ℝ))) atTop (𝓝 0) :=
    hg_sum.tendsto_atTop_zero
  have hsum_up : ∑' k : ℕ, g ((k + N₀ : ℕ) + 1 : ℝ) ≤ L⁻¹ * Real.log 2 - F ((N₀ : ℝ) + 1) :=
    le_of_tendsto_of_tendsto hts_lim (hF_lim.sub (tendsto_const_nhds (x := F ((N₀ : ℝ) + 1))))
      (Eventually.of_forall fun K ↦ (hsum_bounds K).2)
  have hsum_lo : L⁻¹ * Real.log 2 - F ((N₀ : ℝ) + 1) + g ((N₀ : ℝ) + 1) ≤
      ∑' k : ℕ, g ((k + N₀ : ℕ) + 1 : ℝ) := by
    have hlim_lo : Tendsto (fun K : ℕ ↦
          F (((K + N₀ : ℕ) + 1 : ℝ)) - F ((N₀ : ℝ) + 1) - g (((K + N₀ : ℕ) + 1 : ℝ)) +
            g ((N₀ : ℝ) + 1))
        atTop (𝓝 (L⁻¹ * Real.log 2 - F ((N₀ : ℝ) + 1) + g ((N₀ : ℝ) + 1))) := by
      simpa using ((hF_lim.sub (tendsto_const_nhds (x := F ((N₀ : ℝ) + 1)))).sub hg_tail0).add
        (tendsto_const_nhds (x := g ((N₀ : ℝ) + 1)))
    exact le_of_tendsto_of_tendsto hlim_lo hts_lim
      (Eventually.of_forall fun K ↦ (hsum_bounds K).1)
  have hg_u1_bd : |g ((N₀ : ℝ) + 1)| ≤ u₁⁻¹ := by
    have hR1 : u₁ < Real.sqrt (ρ ^ 2 + u₁ ^ 2) := by
      have hsq : u₁ ^ 2 < Real.sqrt (ρ ^ 2 + u₁ ^ 2) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; linarith [sq_pos_of_pos hρ0]
      nlinarith [Real.sqrt_nonneg (ρ ^ 2 + u₁ ^ 2)]
    have hinv : (Real.sqrt (ρ ^ 2 + u₁ ^ 2))⁻¹ ≤ u₁⁻¹ :=
      (inv_le_inv₀ (by positivity) hu₁).mpr hR1.le
    have hg0 : g ((N₀ : ℝ) + 1) ≤ 0 := by dsimp [g]; linarith
    have hg_lo : -u₁⁻¹ ≤ g ((N₀ : ℝ) + 1) := by
      dsimp [g]
      have hpos : 0 ≤ (Real.sqrt (ρ ^ 2 + u₁ ^ 2))⁻¹ := by positivity
      change -u₁⁻¹ ≤ (Real.sqrt (ρ ^ 2 + u₁ ^ 2))⁻¹ - u₁⁻¹
      linarith
    exact abs_le.mpr ⟨hg_lo, by linarith [inv_pos.mpr hu₁]⟩
  have hF_u1_bd : |F ((N₀ : ℝ) + 1) - L⁻¹ * Real.log ρ| ≤
      L⁻¹ * (|Real.log u₁| + |Real.log (1 + 2 * u₁)|) := by
    have hR_ge : ρ ≤ Real.sqrt (ρ ^ 2 + u₁ ^ 2) + u₁ := by
      have h1 : ρ ≤ Real.sqrt (ρ ^ 2 + u₁ ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith [sq_nonneg u₁])
      linarith
    have hR_le : Real.sqrt (ρ ^ 2 + u₁ ^ 2) + u₁ ≤ (1 + 2 * u₁) * ρ := by
      have h1 : Real.sqrt (ρ ^ 2 + u₁ ^ 2) ≤ ρ + u₁ :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have h2 : u₁ ≤ u₁ * ρ := by nlinarith [hu₁.le]
      linarith
    have hlog_lo : Real.log ρ ≤ Real.log (Real.sqrt (ρ ^ 2 + u₁ ^ 2) + u₁) :=
      Real.log_le_log hρ0 hR_ge
    have hlog_hi : Real.log (Real.sqrt (ρ ^ 2 + u₁ ^ 2) + u₁) ≤
        Real.log ((1 + 2 * u₁) * ρ) :=
      Real.log_le_log (by positivity) hR_le
    rw [Real.log_mul (by positivity) hρ0.ne'] at hlog_hi
    have hdif_abs : |Real.log (Real.sqrt (ρ ^ 2 + u₁ ^ 2) + u₁) - Real.log u₁ - Real.log ρ| ≤
        |Real.log u₁| + |Real.log (1 + 2 * u₁)| := by
      have hlo : -(|Real.log u₁| + |Real.log (1 + 2 * u₁)|) ≤
          Real.log (Real.sqrt (ρ ^ 2 + u₁ ^ 2) + u₁) - Real.log u₁ - Real.log ρ := by
        linarith [hlog_lo, le_abs_self (Real.log u₁), abs_nonneg (Real.log (1 + 2 * u₁))]
      have hhi : Real.log (Real.sqrt (ρ ^ 2 + u₁ ^ 2) + u₁) - Real.log u₁ - Real.log ρ ≤
          |Real.log u₁| + |Real.log (1 + 2 * u₁)| := by
        linarith [hlog_hi, le_abs_self (Real.log (1 + 2 * u₁)), neg_abs_le (Real.log u₁)]
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hFeq : F ((N₀ : ℝ) + 1) - L⁻¹ * Real.log ρ =
        L⁻¹ * (Real.log (Real.sqrt (ρ ^ 2 + u₁ ^ 2) + u₁) - Real.log u₁ - Real.log ρ) := by
      dsimp [F]; change L⁻¹ * (Real.log (Real.sqrt (ρ ^ 2 + u₁ ^ 2) + u₁) - Real.log u₁) - _ = _
      ring
    rw [hFeq, abs_mul, abs_of_pos (inv_pos.mpr hL)]
    exact mul_le_mul_of_nonneg_left hdif_abs (inv_pos.mpr hL).le
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsum_asymp : |∑' k : ℕ, g ((k + N₀ : ℕ) + 1 : ℝ) - (-(L⁻¹ * Real.log ρ))| ≤ C₀ := by
    have htri : |∑' k : ℕ, g ((k + N₀ : ℕ) + 1 : ℝ) + F ((N₀ : ℝ) + 1)| ≤
        L⁻¹ * Real.log 2 + u₁⁻¹ := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [(abs_le.mp hg_u1_bd).1, mul_nonneg (inv_pos.mpr hL).le hlog2_pos]
      · linarith [(inv_pos.mpr hu₁).le]
    calc |∑' k : ℕ, g ((k + N₀ : ℕ) + 1 : ℝ) - (-(L⁻¹ * Real.log ρ))|
        = |(∑' k : ℕ, g ((k + N₀ : ℕ) + 1 : ℝ) + F ((N₀ : ℝ) + 1)) -
            (F ((N₀ : ℝ) + 1) - L⁻¹ * Real.log ρ)| := by congr 1; ring
      _ ≤ |∑' k : ℕ, g ((k + N₀ : ℕ) + 1 : ℝ) + F ((N₀ : ℝ) + 1)| +
            |F ((N₀ : ℝ) + 1) - L⁻¹ * Real.log ρ| := abs_sub _ _
      _ ≤ (L⁻¹ * Real.log 2 + u₁⁻¹) + L⁻¹ * (|Real.log u₁| + |Real.log (1 + 2 * u₁)|) :=
          add_le_add htri hF_u1_bd
      _ = C₀ := by dsimp [C₀]
  have hscale : ∑' k : ℕ, (4 * m / Real.sqrt (ρ ^ 2 + (((k + N₀ : ℕ) + 1 : ℝ) * L) ^ 2) -
        4 * m / (((k + N₀ : ℕ) + 1 : ℝ) * L)) =
      (4 * m) * ∑' k : ℕ, g ((k + N₀ : ℕ) + 1 : ℝ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp [g]; ring
  rw [hscale, show -(4 * m / L) * Real.log ρ = (4 * m) * (-(L⁻¹ * Real.log ρ)) by ring,
    ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4 * m)]
  exact mul_le_mul_of_nonneg_left hsum_asymp (by positivity)

/-- **Uniform large-$\rho$ asymptotic (Eq. (38), `:514-516`)**: there is a constant
`C ≥ 0` (independent of `ρ` and `z`) such that for all `ρ ≥ 1` and `z ∈ ℝ`,
`|periodicRod L m (ρ, z) - (-(4 * m / L) * Real.log ρ)| ≤ C`. -/
theorem periodicRod_asymp_log {L m : ℝ} (hL : 0 < L) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ≥ (1 : ℝ), ∀ z : ℝ,
      |periodicRod L m (ρ, z) - (-(4 * m / L) * Real.log ρ)| ≤ C := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * L + 2 * m + 2) / L)
  have hN₀_ge : 2 * L + 2 * m + 2 < (N₀ : ℝ) * L := (div_lt_iff₀ hL).mp hN₀
  obtain ⟨C_log, hC_log0, hlog_bd⟩ := periodicRod_tail_log_asymp hL hm N₀
  set S_err : ℝ := ∑' k : ℕ, (16 * m * (L + m) / L ^ 2) / ((k : ℝ) + 1) ^ 2
  have hS_err0 : 0 ≤ S_err := tsum_nonneg fun _ ↦ by positivity
  set C_head : ℝ := 2 * m + ∑ n ∈ Finset.range N₀, (4 * m + 4 * m / (((n : ℝ) + 1) * L))
  have hC_head0 : 0 ≤ C_head := by positivity
  refine ⟨C_head + S_err + C_log, by positivity, fun ρ hρ z ↦ ?_⟩
  have hρ0 : 0 < ρ := by linarith
  let k_fl : ℤ := Int.floor (z / L)
  set z' : ℝ := z + (-k_fl : ℤ) * L
  have hz'_per : periodicRod L m (ρ, z') = periodicRod L m (ρ, z) :=
    periodicRod_add_int_period hL hm hρ0 (-k_fl) z
  have hz'_mem : 0 ≤ z' ∧ z' ≤ L := by
    have hfl1 := Int.floor_le (z / L)
    have hfl2 := Int.lt_floor_add_one (z / L)
    have hmul1 : (k_fl : ℝ) * L ≤ (z / L) * L := mul_le_mul_of_nonneg_right hfl1 hL.le
    have hmul2 : (z / L) * L < ((k_fl : ℝ) + 1) * L := mul_lt_mul_of_pos_right hfl2 hL
    have hzL : (z / L) * L = z := div_mul_cancel₀ z hL.ne'
    dsimp [z']
    push_cast
    exact ⟨by linarith, by linarith⟩
  rw [← hz'_per, periodicRod_def]
  have hsum : Summable (fun n : ℕ ↦ periodicRodTerm L m n (ρ, z')) :=
    summable_periodicRodTerm hL hm hρ0
  rw [← hsum.sum_add_tsum_nat_add N₀]
  have hhead_bd : |rodPot m (ρ, z') + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n (ρ, z')| ≤
      C_head := by
    have h0 := rodPot_le_two_mul (w := z') hm hρ
    have hterm_bd : ∀ n : ℕ, |periodicRodTerm L m n (ρ, z')| ≤
        4 * m + 4 * m / (((n : ℝ) + 1) * L) := fun n ↦ by
      have ha := rodPot_le_two_mul (w := z' - ((n : ℝ) + 1) * L) hm hρ
      have hb := rodPot_le_two_mul (w := z' + ((n : ℝ) + 1) * L) hm hρ
      rw [periodicRodTerm_def]
      calc |rodPot m (ρ, z' - ((n : ℝ) + 1) * L) +
              rodPot m (ρ, z' + ((n : ℝ) + 1) * L) - 4 * m / (((n : ℝ) + 1) * L)|
          ≤ |rodPot m (ρ, z' - ((n : ℝ) + 1) * L) +
                rodPot m (ρ, z' + ((n : ℝ) + 1) * L)| +
              |4 * m / (((n : ℝ) + 1) * L)| := abs_sub _ _
        _ ≤ |rodPot m (ρ, z' - ((n : ℝ) + 1) * L)| +
              |rodPot m (ρ, z' + ((n : ℝ) + 1) * L)| +
              4 * m / (((n : ℝ) + 1) * L) := by
            rw [abs_of_pos (show 0 < 4 * m / (((n : ℝ) + 1) * L) by positivity)]
            gcongr; exact abs_add_le _ _
        _ ≤ 2 * m + 2 * m + 4 * m / (((n : ℝ) + 1) * L) := by
            rw [abs_of_nonneg ha.1, abs_of_nonneg hb.1]
            linarith [ha.2, hb.2]
        _ = 4 * m + 4 * m / (((n : ℝ) + 1) * L) := by ring
    calc |rodPot m (ρ, z') + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n (ρ, z')|
        ≤ |rodPot m (ρ, z')| + |∑ n ∈ Finset.range N₀, periodicRodTerm L m n (ρ, z')| :=
          abs_add_le _ _
      _ ≤ 2 * m + ∑ n ∈ Finset.range N₀, |periodicRodTerm L m n (ρ, z')| := by
          rw [abs_of_nonneg h0.1]
          exact add_le_add h0.2 (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ 2 * m + ∑ n ∈ Finset.range N₀, (4 * m + 4 * m / (((n : ℝ) + 1) * L)) := by
          gcongr
          exact hterm_bd _
  let tailApprox : ℕ → ℝ := fun k ↦
    4 * m / Real.sqrt (ρ ^ 2 + (((k + N₀ : ℕ) + 1 : ℝ) * L) ^ 2) -
      4 * m / (((k + N₀ : ℕ) + 1 : ℝ) * L)
  have htail_diff : ∀ k : ℕ, |periodicRodTerm L m (k + N₀) (ρ, z') - tailApprox k| ≤
      (16 * m * (L + m) / L ^ 2) / ((k : ℝ) + 1) ^ 2 := fun k ↦ by
    set s : ℝ := ((k + N₀ : ℕ) + 1 : ℝ) * L
    have hs_ge_N0 : (N₀ : ℝ) * L ≤ s := by
      have hk : (N₀ : ℝ) ≤ ((k + N₀ : ℕ) + 1 : ℝ) := by
        exact_mod_cast (Nat.le_add_left N₀ k).trans (Nat.le_succ _)
      exact mul_le_mul_of_nonneg_right hk hL.le
    have hs_big : 2 * L + 2 * m + 2 < s := lt_of_lt_of_le hN₀_ge hs_ge_N0
    have hs0 : 0 < s := by positivity
    have hw1 : s / 2 ≤ s - z' - m := by linarith [hz'_mem.1, hz'_mem.2]
    have hw2 : s / 2 ≤ s + z' - m := by linarith [hz'_mem.1, hz'_mem.2]
    have hws1 : |(s - z') - s| ≤ L := by
      rw [show (s - z') - s = -z' by ring, abs_neg, abs_of_nonneg hz'_mem.1]
      exact hz'_mem.2
    have hws2 : |(s + z') - s| ≤ L := by
      rw [show (s + z') - s = z' by ring, abs_of_nonneg hz'_mem.1]
      exact hz'_mem.2
    have hb1 := rodPot_uniform_dipole hm hL hρ0 hs0 hw1 hws1
    have hb2 := rodPot_uniform_dipole hm hL hρ0 hs0 hw2 hws2
    have hneg : rodPot m (ρ, z' - s) = rodPot m (ρ, s - z') := by
      rw [← rodPot_neg_z hρ0]; congr 1; ext <;> simp
    have hdiff_eq : periodicRodTerm L m (k + N₀) (ρ, z') - tailApprox k =
        (rodPot m (ρ, s - z') - 2 * m / Real.sqrt (ρ ^ 2 + s ^ 2)) +
          (rodPot m (ρ, s + z') - 2 * m / Real.sqrt (ρ ^ 2 + s ^ 2)) := by
      rw [periodicRodTerm_def]
      dsimp [tailApprox, s]
      push_cast
      rw [show ((k : ℝ) + (N₀ : ℝ) + 1) * L = s by dsimp [s]; push_cast; ring]
      rw [hneg, add_comm z' s]; ring
    have hs_sq_ge : ((k : ℝ) + 1) ^ 2 * L ^ 2 ≤ s ^ 2 := by
      have hk1 : (k : ℝ) + 1 ≤ ((k + N₀ : ℕ) + 1 : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.le_add_right k N₀) 1
      have hmul : ((k : ℝ) + 1) * L ≤ s := mul_le_mul_of_nonneg_right hk1 hL.le
      calc ((k : ℝ) + 1) ^ 2 * L ^ 2 = (((k : ℝ) + 1) * L) ^ 2 := by ring
        _ ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
    rw [hdiff_eq]
    calc |(rodPot m (ρ, s - z') - 2 * m / Real.sqrt (ρ ^ 2 + s ^ 2)) +
            (rodPot m (ρ, s + z') - 2 * m / Real.sqrt (ρ ^ 2 + s ^ 2))|
        ≤ |rodPot m (ρ, s - z') - 2 * m / Real.sqrt (ρ ^ 2 + s ^ 2)| +
            |rodPot m (ρ, s + z') - 2 * m / Real.sqrt (ρ ^ 2 + s ^ 2)| := abs_add_le _ _
      _ ≤ 8 * m * (L + m) / s ^ 2 + 8 * m * (L + m) / s ^ 2 := add_le_add hb1 hb2
      _ = 16 * m * (L + m) / s ^ 2 := by ring
      _ ≤ 16 * m * (L + m) / (((k : ℝ) + 1) ^ 2 * L ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hs_sq_ge
      _ = (16 * m * (L + m) / L ^ 2) / ((k : ℝ) + 1) ^ 2 := by
          field_simp [hL.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
  have hsum_tail : Summable (fun k : ℕ ↦ periodicRodTerm L m (k + N₀) (ρ, z')) :=
    (summable_nat_add_iff N₀).mpr hsum
  have hsum_approx : Summable tailApprox := by
    refine Summable.of_norm_bounded (summable_inv_nat_add_one_sq (16 * m * (L + m) / L ^ 2 +
        (4 * m * ρ ^ 2 / L ^ 3))) fun k ↦ ?_
    set s : ℝ := ((k + N₀ : ℕ) + 1 : ℝ) * L
    have hs0 : 0 < s := by positivity
    have hRs : 0 < Real.sqrt (ρ ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hRs_ge : s ≤ Real.sqrt (ρ ^ 2 + s ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ρ])
    have heq : tailApprox k = -(4 * m * ρ ^ 2 /
        (s * Real.sqrt (ρ ^ 2 + s ^ 2) * (Real.sqrt (ρ ^ 2 + s ^ 2) + s))) := by
      have hsq : (Real.sqrt (ρ ^ 2 + s ^ 2) - s) * (Real.sqrt (ρ ^ 2 + s ^ 2) + s) = ρ ^ 2 := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ ρ ^ 2 + s ^ 2)]
      dsimp [tailApprox, s] at hsq ⊢
      field_simp [hs0.ne', hRs.ne', (by positivity : Real.sqrt (ρ ^ 2 + s ^ 2) + s ≠ 0)]
      ring_nf at hsq ⊢
      linarith
    have hden : s ^ 3 ≤ s * Real.sqrt (ρ ^ 2 + s ^ 2) * (Real.sqrt (ρ ^ 2 + s ^ 2) + s) := by
      have h1 : s * s ≤ s * Real.sqrt (ρ ^ 2 + s ^ 2) := mul_le_mul_of_nonneg_left hRs_ge hs0.le
      nlinarith [mul_le_mul h1 (by linarith : s ≤ Real.sqrt (ρ ^ 2 + s ^ 2) + s) hs0.le
        (by positivity)]
    have hk_cub : ((k : ℝ) + 1) ^ 2 * L ^ 3 ≤ s ^ 3 := by
      have hk1 : (k : ℝ) + 1 ≤ ((k + N₀ : ℕ) + 1 : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.le_add_right k N₀) 1
      have hmul : ((k : ℝ) + 1) * L ≤ s := mul_le_mul_of_nonneg_right hk1 hL.le
      have hk23 : ((k : ℝ) + 1) ^ 2 ≤ ((k + N₀ : ℕ) + 1 : ℝ) ^ 3 := by
        have hsq : ((k : ℝ) + 1) ^ 2 ≤ ((k + N₀ : ℕ) + 1 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hk1 2
        have hge1 : 1 ≤ ((k + N₀ : ℕ) + 1 : ℝ) := by linarith
        nlinarith [sq_nonneg ((k + N₀ : ℕ) + 1 : ℝ)]
      calc ((k : ℝ) + 1) ^ 2 * L ^ 3 ≤ ((k + N₀ : ℕ) + 1 : ℝ) ^ 3 * L ^ 3 :=
            mul_le_mul_of_nonneg_right hk23 (pow_nonneg hL.le 3)
        _ = s ^ 3 := by dsimp [s]; ring
    rw [Real.norm_eq_abs, heq, abs_neg, abs_of_nonneg (by positivity)]
    calc 4 * m * ρ ^ 2 / (s * Real.sqrt (ρ ^ 2 + s ^ 2) * (Real.sqrt (ρ ^ 2 + s ^ 2) + s))
        ≤ 4 * m * ρ ^ 2 / s ^ 3 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ 4 * m * ρ ^ 2 / (((k : ℝ) + 1) ^ 2 * L ^ 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hk_cub
      _ = (4 * m * ρ ^ 2 / L ^ 3) / ((k : ℝ) + 1) ^ 2 := by
          field_simp [hL.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
      _ ≤ (16 * m * (L + m) / L ^ 2 + 4 * m * ρ ^ 2 / L ^ 3) / ((k : ℝ) + 1) ^ 2 := by
          gcongr; linarith [show 0 ≤ 16 * m * (L + m) / L ^ 2 by positivity]
  have hsum_diff : Summable (fun k : ℕ ↦ periodicRodTerm L m (k + N₀) (ρ, z') - tailApprox k) :=
    hsum_tail.sub hsum_approx
  have hdiff_bd : |∑' k : ℕ, periodicRodTerm L m (k + N₀) (ρ, z') - ∑' k : ℕ, tailApprox k| ≤
      S_err := by
    rw [← hsum_tail.tsum_sub hsum_approx]
    have hle := hsum_diff.norm.tsum_le_tsum
      (fun k ↦ by rw [Real.norm_eq_abs]; exact htail_diff k)
      (summable_inv_nat_add_one_sq (16 * m * (L + m) / L ^ 2))
    exact (norm_tsum_le_tsum_norm hsum_diff.norm).trans
      (by simpa [Real.norm_eq_abs, S_err] using hle)
  have hlog_bd' : |∑' k : ℕ, tailApprox k - (-(4 * m / L) * Real.log ρ)| ≤ C_log :=
    hlog_bd ρ hρ
  rw [← add_assoc]
  calc |(rodPot m (ρ, z') + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n (ρ, z') +
          ∑' k : ℕ, periodicRodTerm L m (k + N₀) (ρ, z')) -
        (-(4 * m / L) * Real.log ρ)|
      = |(rodPot m (ρ, z') + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n (ρ, z')) +
          (∑' k : ℕ, periodicRodTerm L m (k + N₀) (ρ, z') - ∑' k : ℕ, tailApprox k) +
          (∑' k : ℕ, tailApprox k - (-(4 * m / L) * Real.log ρ))| := by congr 1; ring
    _ ≤ |(rodPot m (ρ, z') + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n (ρ, z')) +
            (∑' k : ℕ, periodicRodTerm L m (k + N₀) (ρ, z') - ∑' k : ℕ, tailApprox k)| +
          |∑' k : ℕ, tailApprox k - (-(4 * m / L) * Real.log ρ)| := abs_add_le _ _
    _ ≤ |rodPot m (ρ, z') + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n (ρ, z')| +
          |∑' k : ℕ, periodicRodTerm L m (k + N₀) (ρ, z') - ∑' k : ℕ, tailApprox k| +
          |∑' k : ℕ, tailApprox k - (-(4 * m / L) * Real.log ρ)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ C_head + S_err + C_log := add_le_add (add_le_add hhead_bd hdiff_bd) hlog_bd'

end LargeRhoAsymptotic

end Papers.arxiv_2602_22501

end
