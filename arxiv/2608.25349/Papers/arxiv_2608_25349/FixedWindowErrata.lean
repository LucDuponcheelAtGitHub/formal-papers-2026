module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, David Simmons, "Well and
   badly approximable sets, and rapid winning", arXiv:2608.25349v2,
   https://arxiv.org/abs/2608.25349v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25349.MainErrata

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sharpness Counterexample for Theorem 1.9: Fixed Denominator Window Across All Small $\beta$

Formalization of the fixed-window sharpness counterexample for Theorem 1.9 (`\label{thm:main}`)
of Mumtaz Hussain and David Simmons, *Well and badly approximable sets, and rapid winning*
(`arXiv:2608.25349`): for fixed window constants $(a, b, c_*)$,
`not_theorem_main_fixed_window_all_beta` constructs `lacunaryPsi a b : ℕ → (0, ∞)` with
`lacunaryPsi a b q → 0` such that Bob wins the strong $(\Psi_{\psi, a, b, c_*}, \alpha,
\beta)$-rapid game for arbitrarily small $\beta > 0$ against every legal Alice strategy on
$[a_0, b_0]$, so $\mathcal{W}(\psi) \cap \mathbf{Bad}^\gamma$ is not eventually strong
$\Psi_{\psi, a, b, c_*}$-rapid winning.

## Main declarations

- `not_theorem_main_fixed_window_all_beta`

## Source correspondence

- Section 1 (`arXiv:2608.25349`): sharpness of Theorem 1.9 (`\label{thm:main}`).

## Formalization notes

- Theorem 1.4 (`\label{thm:main}`): cannot hold for general $\psi \to 0$ with denominator-window
  constants $(a, b, c_*)$ fixed independently of $\beta$ across all sufficiently small $\beta > 0$
  (see `not_theorem_main_fixed_window_all_beta`).
-/

public section

open Filter Metric Set Topology
open scoped MatrixGroups Pointwise

namespace Papers.arxiv_2608_25349

/-! ### Counterexample 2: Fixed $(a, b, c_*)$ Across All Small $\beta > 0$ -/

section FixedWindowCounterexample

private def fwJumpCond (a b β ζ_Bob R_min : ℝ) (am : AliceMove ℝ) (k : ℕ) : Prop :=
  am.radius ≤ β⁻¹ * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) ∧
  ballHomState am.center am.radius ∈ InHomCompact ζ_Bob ∧
  R_min * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) ≤ am.radius

private noncomputable def fwBobStep (a b cStar α β ζ_Bob c₀ C₀ R_min : ℝ)
    (hc₀ : 0 < c₀) (hR_min_pos : 0 < R_min)
    (hmin : ∀ Λ ∈ InHomCompact ζ_Bob, ∃ v : Fin 2 → ℝ,
      IsPrimitiveLatticeVec Λ v ∧ c₀ ≤ |v 1| ∧ |v 1| ≤ C₀ ∧ |v 0 / v 1| ≤ 1 / 2)
    (_ : ℕ) (am : AliceMove ℝ) (k : ℕ) : BobMove ℝ × ℕ :=
  @dite (BobMove ℝ × ℕ) (fwJumpCond a b β ζ_Bob R_min am k) (Classical.propDecidable _)
    (fun hj ↦
      let hQ_pos : (0 : ℝ) < (lacunaryQ a b k : ℝ) := Nat.cast_pos.mpr (lacunaryQ_pos a b k)
      let hR_pos : 0 < am.radius :=
        lt_of_lt_of_le (mul_pos hR_min_pos (Real.rpow_pos_of_pos hQ_pos _)) hj.2.2
      let hrat := exists_rational_approx_of_inHomCompact hc₀ hR_pos hmin hj.2.1
      (⟨⟨(hrat.choose : ℝ) / (hrat.choose_spec.choose : ℝ) +
            10 * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)),
          (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ))⟩,
        min (α / 2) (cStar / (((k : ℝ) + 1) ^ 2))⟩, k + 1))
    (fun _ ↦
      (⟨⟨am.center + am.radius * homDefaultShift (1 / 8) (ballHomState am.center am.radius),
          (1 / 8) * am.radius⟩, α / 2⟩, k))

private lemma fw_exists_k0 {a b a₀ b₀ α β ζ_Bob c_α c_jump : ℝ}
    (hI : a₀ < b₀) (hα0 : 0 < α) (hβ0 : 0 < β) (hζ_pos : 0 < ζ_Bob)
    (hc_α_pos : 0 < c_α) (hc_jump_pos : 0 < c_jump) :
    let ρ_lo : ℝ := (α / 4) * (b₀ - a₀)
    let ρ_hi : ℝ := (b₀ - a₀) / 2
    let δ_init : ℝ := min (ρ_hi ^ (-(1 / 2 : ℝ))) (ρ_lo ^ (1 / 2 : ℝ))
    ∃ (N_init k₀ : ℕ) (N_rec : ℕ → ℕ),
      ζ_Bob ≤ growthFactor (1 / 8) ^ N_init * δ_init ∧
      (∀ k : ℕ, ζ_Bob ≤ (2 : ℝ) ^ N_rec k * (c_jump / ((k : ℝ) + 1))) ∧
      β⁻¹ * (lacunaryQ a b k₀ : ℝ) ^ (-(2 : ℝ)) ≤ ρ_lo * (α / 16) ^ N_init ∧
      (∀ k ≥ k₀, β⁻¹ * (lacunaryQ a b (k + 1) : ℝ) ^ (-(2 : ℝ)) ≤
        (c_α / ((k : ℝ) + 1) ^ 2) * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) *
          (α / 16) ^ N_rec k) := by
  intro ρ_lo ρ_hi δ_init
  let C_rec : ℝ := max 1 (ζ_Bob / c_jump)
  have hC_rec_pos : 0 < C_rec := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let N_rec : ℕ → ℕ := fun k ↦ Nat.log 2 (Nat.ceil (C_rec * ((k : ℝ) + 1)) + 1) + 1
  have hN_rec_lo : ∀ k : ℕ, ζ_Bob ≤ (2 : ℝ) ^ N_rec k * (c_jump / ((k : ℝ) + 1)) := by
    intro k
    have hlt : Nat.ceil (C_rec * ((k : ℝ) + 1)) + 1 < 2 ^ N_rec k :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have hge : C_rec * ((k : ℝ) + 1) ≤ (2 : ℝ) ^ N_rec k := by
      have h2 : (Nat.ceil (C_rec * ((k : ℝ) + 1)) : ℝ) + 1 < (2 : ℝ) ^ N_rec k := by
        exact_mod_cast hlt
      linarith [Nat.le_ceil (C_rec * ((k : ℝ) + 1))]
    have hmul : ζ_Bob / c_jump * ((k : ℝ) + 1) ≤ (2 : ℝ) ^ N_rec k :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hge
    calc ζ_Bob = (ζ_Bob / c_jump * ((k : ℝ) + 1)) * (c_jump / ((k : ℝ) + 1)) := by
          field_simp [hc_jump_pos.ne']
      _ ≤ (2 : ℝ) ^ N_rec k * (c_jump / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
  have hN_rec_hi : ∀ k : ℕ, (2 : ℝ) ^ N_rec k ≤ 2 * (C_rec + 2) * ((k : ℝ) + 1) := by
    intro k
    set m := Nat.ceil (C_rec * ((k : ℝ) + 1)) + 1
    have hpowR : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
    have h2pow : (2 : ℝ) ^ N_rec k ≤ 2 * (m : ℝ) := by
      calc (2 : ℝ) ^ N_rec k = 2 * (2 : ℝ) ^ Nat.log 2 m := by dsimp [N_rec, m]; rw [pow_succ']
        _ ≤ 2 * (m : ℝ) := mul_le_mul_of_nonneg_left hpowR zero_le_two
    have hm_le : (m : ℝ) ≤ (C_rec + 2) * ((k : ℝ) + 1) := by
      have hceil := Nat.ceil_lt_add_one (show 0 ≤ C_rec * ((k : ℝ) + 1) by positivity)
      have hcast : (m : ℝ) = (Nat.ceil (C_rec * ((k : ℝ) + 1)) : ℝ) + 1 := by simp [m]
      nlinarith
    linarith
  have hρ_lo_pos : 0 < ρ_lo := mul_pos (by linarith) (sub_pos.mpr hI)
  have hρ_hi_pos : 0 < ρ_hi := half_pos (sub_pos.mpr hI)
  have hδ_init_pos : 0 < δ_init :=
    lt_min (Real.rpow_pos_of_pos hρ_hi_pos _) (Real.rpow_pos_of_pos hρ_lo_pos _)
  have hgf_gt1 : 1 < growthFactor (1 / 8) := lt_trans one_lt_two two_lt_growthFactor_one_eighth
  obtain ⟨N_init, hN_init⟩ :=
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hgf_gt1) (ζ_Bob / δ_init)).exists
  have hN_init_mul : ζ_Bob ≤ growthFactor (1 / 8) ^ N_init * δ_init :=
    (div_le_iff₀ hδ_init_pos).mp hN_init
  obtain ⟨K_init, hK_init⟩ : ∃ K : ℕ,
      β⁻¹ * (lacunaryQ a b K : ℝ) ^ (-(2 : ℝ)) ≤ ρ_lo * (α / 16) ^ N_init := by
    have htarget_pos : 0 < ρ_lo * (α / 16) ^ N_init := by positivity
    obtain ⟨K, hK⟩ := (Filter.tendsto_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      (Real.sqrt (β⁻¹ / (ρ_lo * (α / 16) ^ N_init)) + 1)).exists
    refine ⟨K, ?_⟩
    have hQ_ge : (2 : ℝ) ^ K ≤ (lacunaryQ a b K : ℝ) := by
      exact_mod_cast le_trans
        (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by norm_num) (two_le_lacunaryM0 a b)))
        (lacunaryM0_mul_two_pow_le_lacunaryQ a b K)
    have hQ_pos : (0 : ℝ) < (lacunaryQ a b K : ℝ) := Nat.cast_pos.mpr (lacunaryQ_pos a b K)
    have hsq_le : β⁻¹ / (ρ_lo * (α / 16) ^ N_init) ≤ (lacunaryQ a b K : ℝ) ^ 2 := by
      have hroot : Real.sqrt (β⁻¹ / (ρ_lo * (α / 16) ^ N_init)) ≤ (lacunaryQ a b K : ℝ) := by
        linarith
      calc β⁻¹ / (ρ_lo * (α / 16) ^ N_init)
          = Real.sqrt (β⁻¹ / (ρ_lo * (α / 16) ^ N_init)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ (lacunaryQ a b K : ℝ) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (β⁻¹ / (ρ_lo * (α / 16) ^ N_init))]
    rw [Real.rpow_neg hQ_pos.le, Real.rpow_two, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hQ_pos 2),
      mul_comm]
    exact (div_le_iff₀ htarget_pos).mp hsq_le
  let D : ℕ := Nat.ceil (16 / α)
  have h16α_le : 16 / α ≤ (2 : ℝ) ^ D :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := D)))
  let C_poly : ℝ := β⁻¹ / (c_α * (lacunaryM0 a b : ℝ) ^ 2) * (2 * (C_rec + 2)) ^ D
  obtain ⟨K_step, hK_step⟩ :=
    exists_const_mul_pow_le_const_pow (C := C_poly) (r := 4) (by norm_num) (D + 2)
  let k₀ : ℕ := max K_init K_step
  refine ⟨N_init, k₀, N_rec, hN_init_mul, hN_rec_lo, ?_, ?_⟩
  · have hmono : (lacunaryQ a b K_init : ℝ) ≤ (lacunaryQ a b k₀ : ℝ) :=
      Nat.cast_le.mpr ((lacunaryQ_strictMono a b).monotone (le_max_left _ _))
    have hpow := Real.rpow_le_rpow_of_nonpos (z := -(2 : ℝ))
      (Nat.cast_pos.mpr (lacunaryQ_pos a b K_init)) hmono (by norm_num)
    exact (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hβ0.le)).trans hK_init
  · intro k hk
    have hM_pos : (0 : ℝ) < (lacunaryM0 a b : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_lacunaryM0 a b)
    have hQk_pos : (0 : ℝ) < (lacunaryQ a b k : ℝ) := Nat.cast_pos.mpr (lacunaryQ_pos a b k)
    have hQk1_pos : (0 : ℝ) < (lacunaryQ a b (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (lacunaryQ_pos a b (k + 1))
    have h4 : C_poly * ((k : ℝ) + 1) ^ (D + 2) ≤ (4 : ℝ) ^ (k + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        hK_step (k + 1) (le_trans (le_max_right _ _) (Nat.le_succ_of_le hk))
    have hN_pow : (16 / α) ^ N_rec k ≤ (2 * (C_rec + 2)) ^ D * ((k : ℝ) + 1) ^ D := by
      calc (16 / α) ^ N_rec k ≤ ((2 : ℝ) ^ D) ^ N_rec k :=
            pow_le_pow_left₀ (by positivity) h16α_le _
        _ = ((2 : ℝ) ^ N_rec k) ^ D := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (2 * (C_rec + 2) * ((k : ℝ) + 1)) ^ D :=
            pow_le_pow_left₀ (by positivity) (hN_rec_hi k) _
        _ = (2 * (C_rec + 2)) ^ D * ((k : ℝ) + 1) ^ D := mul_pow _ _ _
    have hpoly_bd : β⁻¹ * ((k : ℝ) + 1) ^ 2 * (16 / α) ^ N_rec k ≤
        c_α * (lacunaryM0 a b : ℝ) ^ 2 * (4 : ℝ) ^ (k + 1) := by
      have h4' : β⁻¹ * (2 * (C_rec + 2)) ^ D * ((k : ℝ) + 1) ^ (D + 2) ≤
          c_α * (lacunaryM0 a b : ℝ) ^ 2 * (4 : ℝ) ^ (k + 1) := by
        have hmul := mul_le_mul_of_nonneg_left h4
          (by positivity : 0 ≤ c_α * (lacunaryM0 a b : ℝ) ^ 2)
        have hcancel : c_α * (lacunaryM0 a b : ℝ) ^ 2 * (C_poly * ((k : ℝ) + 1) ^ (D + 2)) =
            β⁻¹ * (2 * (C_rec + 2)) ^ D * ((k : ℝ) + 1) ^ (D + 2) := by
          dsimp [C_poly]; field_simp [hc_α_pos.ne', hM_pos.ne']
        rwa [hcancel] at hmul
      calc β⁻¹ * ((k : ℝ) + 1) ^ 2 * (16 / α) ^ N_rec k
          ≤ β⁻¹ * ((k : ℝ) + 1) ^ 2 * ((2 * (C_rec + 2)) ^ D * ((k : ℝ) + 1) ^ D) :=
            mul_le_mul_of_nonneg_left hN_pow (by positivity)
        _ = β⁻¹ * (2 * (C_rec + 2)) ^ D * ((k : ℝ) + 1) ^ (D + 2) := by rw [pow_add]; ring
        _ ≤ c_α * (lacunaryM0 a b : ℝ) ^ 2 * (4 : ℝ) ^ (k + 1) := h4'
    have hQ1_sq : ((lacunaryQ a b (k + 1) : ℝ)) ^ 2 =
        (lacunaryM0 a b : ℝ) ^ 2 * (4 : ℝ) ^ (k + 1) * (lacunaryQ a b k : ℝ) ^ 2 := by
      rw [lacunaryQ_succ]; push_cast
      have h24 : ((2 : ℝ) ^ (k + 1)) ^ 2 = (4 : ℝ) ^ (k + 1) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc ((lacunaryM0 a b : ℝ) * (2 : ℝ) ^ (k + 1) * (lacunaryQ a b k : ℝ)) ^ 2
          = (lacunaryM0 a b : ℝ) ^ 2 * ((2 : ℝ) ^ (k + 1)) ^ 2 *
              (lacunaryQ a b k : ℝ) ^ 2 := by ring
        _ = _ := by rw [h24]
    rw [Real.rpow_neg hQk1_pos.le, Real.rpow_two, Real.rpow_neg hQk_pos.le, Real.rpow_two]
    have hinv_pow : ((α / 16) ^ N_rec k)⁻¹ = (16 / α) ^ N_rec k := by rw [← inv_pow, inv_div]
    rw [show β⁻¹ * ((lacunaryQ a b (k + 1) : ℝ) ^ 2)⁻¹ =
        β⁻¹ / ((lacunaryM0 a b : ℝ) ^ 2 * (4 : ℝ) ^ (k + 1) * (lacunaryQ a b k : ℝ) ^ 2) by
        rw [hQ1_sq, div_eq_mul_inv], div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hpoly_bd
      (by positivity : 0 ≤ (α / 16) ^ N_rec k /
        (((k : ℝ) + 1) ^ 2 * (lacunaryQ a b k : ℝ) ^ 2))
    have hlhs : β⁻¹ * ((k : ℝ) + 1) ^ 2 * (16 / α) ^ N_rec k *
        ((α / 16) ^ N_rec k / (((k : ℝ) + 1) ^ 2 * (lacunaryQ a b k : ℝ) ^ 2)) =
        β⁻¹ / (lacunaryQ a b k : ℝ) ^ 2 := by
      have hpow_ne : ((α / 16) ^ N_rec k) ≠ 0 := by positivity
      rw [← hinv_pow]; field_simp [hpow_ne, hQk_pos.ne']
    have hrhs : c_α * (lacunaryM0 a b : ℝ) ^ 2 * (4 : ℝ) ^ (k + 1) *
        ((α / 16) ^ N_rec k / (((k : ℝ) + 1) ^ 2 * (lacunaryQ a b k : ℝ) ^ 2)) *
        (lacunaryQ a b k : ℝ) ^ 2 =
        c_α / ((k : ℝ) + 1) ^ 2 * ((lacunaryQ a b k : ℝ) ^ 2)⁻¹ * (α / 16) ^ N_rec k *
        ((lacunaryM0 a b : ℝ) ^ 2 * (4 : ℝ) ^ (k + 1) * (lacunaryQ a b k : ℝ) ^ 2) := by
      field_simp [hQk_pos.ne']
    have h2 := mul_le_mul_of_nonneg_right (hlhs ▸ h1) (pow_pos hQk_pos 2).le
    rwa [div_mul_cancel₀ _ (pow_pos hQk_pos 2).ne', hrhs] at h2

private lemma fwBobStep_legal {a b cStar α β ζ_Bob c₀ C₀ R_min : ℝ}
    (hc : 0 < cStar) (hα0 : 0 < α) (hβ0 : 0 < β) (hβ_le8 : β ≤ 1 / 8)
    (hc₀ : 0 < c₀) (hR_min_ge25 : 25 ≤ R_min) (hR_min_pos : 0 < R_min)
    (hmin : ∀ Λ ∈ InHomCompact ζ_Bob, ∃ v : Fin 2 → ℝ,
      IsPrimitiveLatticeVec Λ v ∧ c₀ ≤ |v 1| ∧ |v 1| ≤ C₀ ∧ |v 0 / v 1| ≤ 1 / 2)
    (n : ℕ) (bm : BobMove ℝ) (k : ℕ) (am : AliceMove ℝ) (hA : IsLegalAliceStep bm am) :
    IsLegalBobNext α β am
      (fwBobStep a b cStar α β ζ_Bob c₀ C₀ R_min hc₀ hR_min_pos hmin n am k).1 := by
  rw [isLegalAliceStep_iff] at hA
  dsimp only [fwBobStep]
  split_ifs with hj
  · have hQ_pos : (0 : ℝ) < (lacunaryQ a b k : ℝ) := Nat.cast_pos.mpr (lacunaryQ_pos a b k)
    have hQ_rpow : 0 < (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hQ_pos _
    set hrat := exists_rational_approx_of_inHomCompact hc₀
      (lt_of_lt_of_le (mul_pos hR_min_pos hQ_rpow) hj.2.2) hmin hj.2.1
    have hrat_dist : |(hrat.choose : ℝ) / (hrat.choose_spec.choose : ℝ) - am.center| ≤
        (1 / 2) * am.radius := hrat.choose_spec.choose_spec.2.2
    rw [isLegalBobNext_iff]
    refine ⟨?_, ?_, hQ_rpow, lt_min (half_pos hα0) (by positivity),
      (min_le_left _ _).trans_lt (half_lt_self hα0)⟩
    · intro y hy
      rw [BobMove.mem_toSet_iff, Real.dist_eq] at hy
      rw [AliceMove.mem_toSet_iff, Real.dist_eq]
      let r := (hrat.choose : ℝ) / (hrat.choose_spec.choose : ℝ)
      let δ := (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ))
      have h1 := abs_add_le (y - (r + 10 * δ)) (10 * δ + (r - am.center))
      have h2 := abs_add_le (10 * δ) (r - am.center)
      rw [abs_of_pos (by positivity : 0 < 10 * δ)] at h2
      have heq : y - am.center = (y - (r + 10 * δ)) + (10 * δ + (r - am.center)) := by ring
      have h11 : 11 * δ ≤ (1 / 2) * am.radius := by have := hj.2.2; nlinarith
      rw [heq]; linarith
    · have := mul_le_mul_of_nonneg_left hj.1 hβ0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hβ0.ne', one_mul] at this
  · rw [isLegalBobNext_iff]
    refine ⟨?_, mul_le_mul_of_nonneg_right hβ_le8 hA.2.2.le,
      mul_pos (by norm_num) hA.2.2, half_pos hα0, half_lt_self hα0⟩
    simpa [BobMove.toSet_def, AliceMove.toSet_def, RapidBall.toSet_def] using
      (closedBall_shift_subset_iff hA.2.2 (by norm_num : (0 : ℝ) < 1 / 8)).mpr
        (abs_homDefaultShift_add_le (by norm_num : (1 / 8 : ℝ) < 1) _)

private lemma fwBobStep_radius_le_eighth {a b cStar α β ζ_Bob c₀ C₀ R_min : ℝ}
    (hc₀ : 0 < c₀) (hR_min_ge25 : 25 ≤ R_min) (hR_min_pos : 0 < R_min)
    (hmin : ∀ Λ ∈ InHomCompact ζ_Bob, ∃ v : Fin 2 → ℝ,
      IsPrimitiveLatticeVec Λ v ∧ c₀ ≤ |v 1| ∧ |v 1| ≤ C₀ ∧ |v 0 / v 1| ≤ 1 / 2)
    (n : ℕ) (am : AliceMove ℝ) (k : ℕ) :
    (fwBobStep a b cStar α β ζ_Bob c₀ C₀ R_min hc₀ hR_min_pos hmin n am k).1.radius ≤
      (1 / 8) * am.radius := by
  dsimp only [fwBobStep]
  split_ifs with hj
  · have hQ_rpow : 0 ≤ (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) := by positivity
    have h2 := hj.2.2
    change (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) ≤ (1 / 8) * am.radius
    nlinarith
  · exact le_rfl

private lemma fwPlay_ord_step {a b cStar α β ζ_Bob c₀ C₀ R_min : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc₀ : 0 < c₀) (hR_min_pos : 0 < R_min)
    (hζ_eq : ζ_Bob = homZeta (1 / 8) (α / 2))
    (hmin : ∀ Λ ∈ InHomCompact ζ_Bob, ∃ v : Fin 2 → ℝ,
      IsPrimitiveLatticeVec Λ v ∧ c₀ ≤ |v 1| ∧ |v 1| ≤ C₀ ∧ |v 0 / v 1| ≤ 1 / 2)
    {B₁ : BobMove ℝ} {A₀ A₁ : AliceMove ℝ} {k₀ k₁ : ℕ}
    (hstep : (B₁, k₁) = fwBobStep a b cStar α β ζ_Bob c₀ C₀ R_min hc₀ hR_min_pos hmin 0 A₀ k₀)
    (hA0_pos : 0 < A₀.radius) (hA1_pos : 0 < A₁.radius)
    (hA1 : IsLegalAliceStep B₁ A₁) (hnj : ¬ fwJumpCond a b β ζ_Bob R_min A₀ k₀) :
    k₁ = k₀ ∧
    (α / 16) * A₀.radius ≤ A₁.radius ∧
    (∀ r, ballHomState A₀.center A₀.radius ∈ InHomCompact r →
      ballHomState A₁.center A₁.radius ∈ InHomCompact (min ζ_Bob (growthFactor (1 / 8) * r))) := by
  dsimp only [fwBobStep] at hstep
  rw [dite_eq_right_of_eq_false (eq_false hnj)] at hstep
  have hB1 : B₁ = ⟨⟨A₀.center + A₀.radius *
      homDefaultShift (1 / 8) (ballHomState A₀.center A₀.radius),
      (1 / 8) * A₀.radius⟩, α / 2⟩ := congrArg Prod.fst hstep
  have hk1 : k₁ = k₀ := congrArg Prod.snd hstep
  rw [isLegalAliceStep_iff, hB1] at hA1
  have hrad1 : (α / 16) * A₀.radius ≤ A₁.radius := by
    have : (α / 2) * ((1 / 8) * A₀.radius) ≤ A₁.radius := hA1.2.1; linarith
  refine ⟨hk1, hrad1, fun r hr ↦ ?_⟩
  let bm : BobMove ℝ := ⟨A₀.ball, 0⟩
  let bm' : BobMove ℝ := ⟨A₁.ball, 0⟩
  have hsub' : bm'.toSet ⊆ (AliceMove.mk ⟨bm.center + bm.radius *
      homDefaultShift (1 / 8) (ballHomState bm.center bm.radius), (1 / 8) * bm.radius⟩).toSet := by
    simpa [bm, bm', BobMove.toSet_def, AliceMove.toSet_def] using hA1.1
  have hrad' : (α / 2) * ((1 / 8) * bm.radius) ≤ bm'.radius := by dsimp [bm, bm']; linarith
  obtain ⟨s, y, hs0, hs1, hy, hhom, _⟩ :=
    exists_oneStep_matrix_of_bobNext (by norm_num : (0 : ℝ) < 1 / 8) (half_pos hα0)
      hA0_pos hsub' hrad' hA1_pos
  change ballHomState bm'.center bm'.radius ∈ _
  rw [hhom, hζ_eq]
  exact homDefault_oneStep (by norm_num) (by norm_num) (half_pos hα0) (by linarith) hs0 hs1 hy hr

private lemma fwPlay_jump_step {a b cStar α β ζ_Bob c₀ C₀ R_min c_α c_jump : ℝ}
    (hb : 0 < b) (hβ0 : 0 < β) (hβ1 : β < 1) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hR_min_pos : 0 < R_min) (hR_min_sq : (2000 * C₀ * (b + 1)) ^ 2 ≤ R_min)
    (hc_α_pos : 0 < c_α) (hc_α_lt1 : c_α < 1) (hc_α_le_α : c_α ≤ α / 2) (hc_α_le_c : c_α ≤ cStar)
    (hc_jump_eq : c_jump = ζ_Bob * Real.sqrt (β * c_α) / 2)
    (hmin : ∀ Λ ∈ InHomCompact ζ_Bob, ∃ v : Fin 2 → ℝ,
      IsPrimitiveLatticeVec Λ v ∧ c₀ ≤ |v 1| ∧ |v 1| ≤ C₀ ∧ |v 0 / v 1| ≤ 1 / 2)
    {B₁ : BobMove ℝ} {A₀ A₁ : AliceMove ℝ} {k₀ k₁ : ℕ}
    (hstep : (B₁, k₁) = fwBobStep a b cStar α β ζ_Bob c₀ C₀ R_min hc₀ hR_min_pos hmin 0 A₀ k₀)
    (hA0_pos : 0 < A₀.radius) (hA1_pos : 0 < A₁.radius)
    (hA1 : IsLegalAliceStep B₁ A₁) (hB1_sub : B₁.toSet ⊆ A₀.toSet)
    (hj : fwJumpCond a b β ζ_Bob R_min A₀ k₀) :
    k₁ = k₀ + 1 ∧
    B₁.radius = (lacunaryQ a b k₀ : ℝ) ^ (-(2 : ℝ)) ∧
    B₁.alpha = min (α / 2) (cStar / (((k₀ : ℝ) + 1) ^ 2)) ∧
    (c_α / (((k₀ : ℝ) + 1) ^ 2)) * (lacunaryQ a b k₀ : ℝ) ^ (-(2 : ℝ)) ≤ A₁.radius ∧
    ballHomState A₁.center A₁.radius ∈ InHomCompact (c_jump / ((k₀ : ℝ) + 1)) ∧
    (∃ (p : ℤ) (q₀ : ℕ), 1 ≤ q₀ ∧
      (q₀ : ℝ) ≤ (lacunaryQ a b k₀ : ℝ) / (2000 * (b + 1)) ∧
      B₁.center = (p : ℝ) / (q₀ : ℝ) + 10 * (lacunaryQ a b k₀ : ℝ) ^ (-(2 : ℝ))) := by
  dsimp only [fwBobStep] at hstep
  rw [dite_eq_left_of_eq_true (eq_true hj)] at hstep
  have hQ_pos : (0 : ℝ) < (lacunaryQ a b k₀ : ℝ) := Nat.cast_pos.mpr (lacunaryQ_pos a b k₀)
  have hQ_rpow : 0 < (lacunaryQ a b k₀ : ℝ) ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hQ_pos _
  set hrat := exists_rational_approx_of_inHomCompact hc₀
    (lt_of_lt_of_le (mul_pos hR_min_pos hQ_rpow) hj.2.2) hmin hj.2.1
  have hB1_eq : B₁ = ⟨⟨(hrat.choose : ℝ) / (hrat.choose_spec.choose : ℝ) +
      10 * (lacunaryQ a b k₀ : ℝ) ^ (-(2 : ℝ)), (lacunaryQ a b k₀ : ℝ) ^ (-(2 : ℝ))⟩,
      min (α / 2) (cStar / (((k₀ : ℝ) + 1) ^ 2))⟩ := congrArg Prod.fst hstep
  have hk1 : k₁ = k₀ + 1 := congrArg Prod.snd hstep
  rw [isLegalAliceStep_iff] at hA1
  have hc_α_le_αB : c_α / (((k₀ : ℝ) + 1) ^ 2) ≤ B₁.alpha := by
    rw [hB1_eq]; dsimp [BobMove.alpha]
    exact le_min ((div_le_self hc_α_pos.le (by nlinarith [Nat.cast_nonneg (α := ℝ) k₀])).trans
      hc_α_le_α) (div_le_div_of_nonneg_right hc_α_le_c (by positivity))
  have hA1_rad : c_α / (((k₀ : ℝ) + 1) ^ 2) * (lacunaryQ a b k₀ : ℝ) ^ (-(2 : ℝ)) ≤ A₁.radius := by
    have := hA1.2.1; rw [hB1_eq] at this
    exact (mul_le_mul_of_nonneg_right (by simpa [hB1_eq] using hc_α_le_αB) hQ_rpow.le).trans this
  have hA1_hom : ballHomState A₁.center A₁.radius ∈ InHomCompact (c_jump / ((k₀ : ℝ) + 1)) := by
    let bm : BobMove ℝ := ⟨A₀.ball, 0⟩
    let bm' : BobMove ℝ := ⟨A₁.ball, 0⟩
    have hsub' : bm'.toSet ⊆ bm.toSet := by
      simpa [bm, bm', BobMove.toSet_def, AliceMove.toSet_def] using hA1.1.trans hB1_sub
    have hβ_rad : β * A₀.radius ≤ (lacunaryQ a b k₀ : ℝ) ^ (-(2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hj.1 hβ0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hβ0.ne', one_mul] at this
    have hc2_lt1 : c_α / (((k₀ : ℝ) + 1) ^ 2) < 1 :=
      (div_le_self hc_α_pos.le (by nlinarith [Nat.cast_nonneg (α := ℝ) k₀])).trans_lt hc_α_lt1
    have hrad' : (c_α / (((k₀ : ℝ) + 1) ^ 2)) * β * bm.radius ≤ bm'.radius := by
      dsimp [bm, bm']
      calc c_α / (((k₀ : ℝ) + 1) ^ 2) * β * A₀.radius
          = c_α / (((k₀ : ℝ) + 1) ^ 2) * (β * A₀.radius) := by ring
        _ ≤ c_α / (((k₀ : ℝ) + 1) ^ 2) * (lacunaryQ a b k₀ : ℝ) ^ (-(2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hβ_rad (by positivity)
        _ ≤ A₁.radius := hA1_rad
    have hmem := ballHomState_inHomCompact_of_subset hβ0 hβ1 (by positivity) hc2_lt1
      hA0_pos hA1_pos hsub' hrad' hj.2.1
    have hsq_eq : ζ_Bob * Real.sqrt (c_α / (((k₀ : ℝ) + 1) ^ 2) * β) / 2 =
        c_jump / ((k₀ : ℝ) + 1) := by
      have h1 : c_α / (((k₀ : ℝ) + 1) ^ 2) * β = (β * c_α) / (((k₀ : ℝ) + 1) ^ 2) := by ring
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), hc_jump_eq]; ring
    rwa [hsq_eq] at hmem
  have hq₀_bd : (hrat.choose_spec.choose : ℝ) ≤ (lacunaryQ a b k₀ : ℝ) / (2000 * (b + 1)) := by
    have hR_inv : A₀.radius ^ (-(1 / 2 : ℝ)) ≤ R_min ^ (-(1 / 2 : ℝ)) * (lacunaryQ a b k₀ : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (z := -(1 / 2 : ℝ))
        (mul_pos hR_min_pos hQ_rpow) hj.2.2 (by norm_num)
      rw [Real.mul_rpow hR_min_pos.le hQ_rpow.le, ← Real.rpow_mul hQ_pos.le] at h1
      norm_num at h1; exact h1
    have hC_R : C₀ * R_min ^ (-(1 / 2 : ℝ)) ≤ 1 / (2000 * (b + 1)) := by
      have hroot : 2000 * C₀ * (b + 1) ≤ R_min ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hR_min_sq)
      rw [Real.rpow_neg hR_min_pos.le, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hR_min_pos _) (by positivity)]
      linarith
    calc (hrat.choose_spec.choose : ℝ) ≤ C₀ * A₀.radius ^ (-(1 / 2 : ℝ)) :=
          hrat.choose_spec.choose_spec.2.1
      _ ≤ C₀ * (R_min ^ (-(1 / 2 : ℝ)) * (lacunaryQ a b k₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hR_inv hC₀.le
      _ = (C₀ * R_min ^ (-(1 / 2 : ℝ))) * (lacunaryQ a b k₀ : ℝ) := by ring
      _ ≤ (1 / (2000 * (b + 1))) * (lacunaryQ a b k₀ : ℝ) :=
          mul_le_mul_of_nonneg_right hC_R hQ_pos.le
      _ = (lacunaryQ a b k₀ : ℝ) / (2000 * (b + 1)) := by ring
  exact ⟨hk1, by rw [hB1_eq], by rw [hB1_eq], hA1_rad, hA1_hom,
    ⟨hrat.choose, hrat.choose_spec.choose, hrat.choose_spec.choose_spec.1, hq₀_bd,
      by rw [hB1_eq]⟩⟩

private lemma fwPlay_exists_jump {a b α β ζ_Bob R_min : ℝ}
    {A : ℕ → AliceMove ℝ} {ep : ℕ → ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hζ_pos : 0 < ζ_Bob)
    (hR_min_pos : 0 < R_min) (hR_min_le_inv : 2 * R_min ≤ (α / 16) * β⁻¹)
    (hA_pos : ∀ n, 0 < (A n).radius)
    (hA_pow : ∀ n, (A n).radius ≤ (1 / 8) ^ n * (A 0).radius)
    (hord_step : ∀ m, ¬ fwJumpCond a b β ζ_Bob R_min (A m) (ep m) →
      ep (m + 1) = ep m ∧ (α / 16) * (A m).radius ≤ (A (m + 1)).radius ∧
      (∀ r, ballHomState (A m).center (A m).radius ∈ InHomCompact r →
        ballHomState (A (m + 1)).center (A (m + 1)).radius ∈
          InHomCompact (min ζ_Bob (growthFactor (1 / 8) * r))))
    (m₀ k N : ℕ) (δs : ℝ) (hδs : 0 < δs) (hep0 : ep m₀ = k)
    (hhom0 : ballHomState (A m₀).center (A m₀).radius ∈ InHomCompact δs)
    (hrecN : ζ_Bob ≤ growthFactor (1 / 8) ^ N * δs)
    (hradN : β⁻¹ * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) ≤ (A m₀).radius * (α / 16) ^ N) :
    ∃ n ≥ m₀, ep n = k ∧ fwJumpCond a b β ζ_Bob R_min (A n) k := by
  by_contra hno
  push Not at hno
  have hgf1 : 1 < growthFactor (1 / 8) := lt_trans one_lt_two two_lt_growthFactor_one_eighth
  have hall : ∀ j : ℕ, ep (m₀ + j) = k ∧
      (α / 16) ^ j * (A m₀).radius ≤ (A (m₀ + j)).radius ∧
      ballHomState (A (m₀ + j)).center (A (m₀ + j)).radius ∈
        InHomCompact (min ζ_Bob (growthFactor (1 / 8) ^ j * δs)) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simpa using hep0, by simp, ?_⟩
      simpa using inHomCompact_anti (min_le_right ζ_Bob δs) hhom0
    | succ j ih =>
      obtain ⟨hepj, hradj, hhomj⟩ := ih
      have hnj : ¬ fwJumpCond a b β ζ_Bob R_min (A (m₀ + j)) (ep (m₀ + j)) := by
        rw [hepj]; exact hno (m₀ + j) (Nat.le_add_right m₀ j) hepj
      obtain ⟨hep_next, hrad_next, hhom_next⟩ := hord_step (m₀ + j) hnj
      rw [show m₀ + (j + 1) = (m₀ + j) + 1 by omega]
      refine ⟨hep_next.trans hepj, ?_, ?_⟩
      · rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left hradj (by positivity)).trans hrad_next
      · have hstep := hhom_next _ hhomj
        have hmin_eq : min ζ_Bob (growthFactor (1 / 8) *
            min ζ_Bob (growthFactor (1 / 8) ^ j * δs)) =
            min ζ_Bob (growthFactor (1 / 8) ^ (j + 1) * δs) := by
          rw [mul_min_of_nonneg _ _ (by positivity), ← min_assoc,
            min_eq_left (by nlinarith : ζ_Bob ≤ growthFactor (1 / 8) * ζ_Bob), pow_succ',
            mul_assoc]
        rwa [hmin_eq] at hstep
  have hex_le : ∃ j : ℕ, N ≤ j ∧
      (A (m₀ + j)).radius ≤ β⁻¹ * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) := by
    have hQ_pos : (0 : ℝ) < (lacunaryQ a b k : ℝ) := Nat.cast_pos.mpr (lacunaryQ_pos a b k)
    have htarget : 0 < β⁻¹ * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) := by positivity
    have hAtend : Tendsto (fun j ↦ (A (m₀ + j)).radius) atTop (𝓝 0) :=
      squeeze_zero (fun j ↦ (hA_pos _).le) (fun j ↦ hA_pow (m₀ + j))
        (by
          have hpow0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
            (by norm_num : (1 / 8 : ℝ) < 1)).comp (tendsto_add_atTop_nat m₀)
          simpa [Nat.add_comm] using hpow0.mul_const (A 0).radius)
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hAtend _ htarget
    refine ⟨max N J, le_max_left _ _, ?_⟩
    have hd := hJ (max N J) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hA_pos _)] at hd
    exact hd.le
  classical
  let jstar := Nat.find hex_le
  have hjstar : N ≤ jstar ∧
      (A (m₀ + jstar)).radius ≤ β⁻¹ * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) :=
    Nat.find_spec hex_le
  have hhom_star : ballHomState (A (m₀ + jstar)).center (A (m₀ + jstar)).radius ∈
      InHomCompact ζ_Bob :=
    inHomCompact_anti (le_min le_rfl (hrecN.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hgf1.le hjstar.1) hδs.le))) (hall jstar).2.2
  have hRmin_star :
      R_min * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) ≤ (A (m₀ + jstar)).radius := by
    have hQ_rpow : 0 < (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lacunaryQ_pos a b k)) _
    rcases eq_or_lt_of_le hjstar.1 with hEq | hLt
    · have hge := (hall jstar).2.1; rw [← hEq] at hge
      have hRle : R_min ≤ β⁻¹ := by
        have : (α / 16) * β⁻¹ ≤ β⁻¹ := by nlinarith [inv_pos.mpr hβ0]
        linarith
      calc R_min * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ))
          ≤ β⁻¹ * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hRle hQ_rpow.le
        _ ≤ (A m₀).radius * (α / 16) ^ N := hradN
        _ = (α / 16) ^ N * (A m₀).radius := mul_comm _ _
        _ ≤ (A (m₀ + N)).radius := hge
        _ = (A (m₀ + jstar)).radius := by rw [hEq]
    · obtain ⟨j', hj'⟩ : ∃ j', jstar = j' + 1 := ⟨jstar - 1, by omega⟩
      have hgt' : β⁻¹ * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) < (A (m₀ + j')).radius := by
        by_contra hle'; push Not at hle'
        exact Nat.find_min hex_le (show j' < jstar by omega) ⟨by omega, hle'⟩
      have hnj' : ¬ fwJumpCond a b β ζ_Bob R_min (A (m₀ + j')) (ep (m₀ + j')) := by
        rw [(hall j').1]; exact hno (m₀ + j') (Nat.le_add_right m₀ j') (hall j').1
      rw [show m₀ + jstar = (m₀ + j') + 1 by omega]
      calc R_min * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ))
          ≤ ((α / 16) * β⁻¹) * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) hQ_rpow.le
        _ = (α / 16) * (β⁻¹ * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ))) := by ring
        _ ≤ (α / 16) * (A (m₀ + j')).radius := mul_le_mul_of_nonneg_left hgt'.le (by positivity)
        _ ≤ (A ((m₀ + j') + 1)).radius := (hord_step (m₀ + j') hnj').2.1
  exact hno (m₀ + jstar) (Nat.le_add_right m₀ jstar) (hall jstar).1
    ⟨hjstar.2, hhom_star, hRmin_star⟩

private lemma fwPlay_corridor_flow {a b α β ζ_Bob R_min c_α c_jump c_cont xInf : ℝ}
    {A : ℕ → AliceMove ℝ} {ep nJump : ℕ → ℕ} {k₀ : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hζ_pos : 0 < ζ_Bob)
    (hc_α_pos : 0 < c_α) (hc_α_lt1 : c_α < 1) (hc_jump_pos : 0 < c_jump)
    (hc_jump_eq : c_jump = ζ_Bob * Real.sqrt (β * c_α) / 2)
    (hc_cont_pos : 0 < c_cont)
    (hc_cont_1 : c_cont ≤ c_jump * Real.sqrt (α / 16) / 2)
    (hc_cont_2 : c_cont ≤ ζ_Bob * Real.sqrt (α / 16) / 2)
    (hc_cont_3 : c_cont ≤ c_jump)
    (hA_pos : ∀ n, 0 < (A n).radius) (hxInf_A : ∀ n, xInf ∈ (A n).toSet)
    (hep_mono : Monotone ep)
    (hnJump_ep : ∀ d, ep (nJump d) = k₀ + d)
    (hnJump_cond : ∀ d, fwJumpCond a b β ζ_Bob R_min (A (nJump d)) (k₀ + d))
    (hnJump_lt : ∀ d, nJump d + 1 ≤ nJump (d + 1))
    (hord_step : ∀ m, ¬ fwJumpCond a b β ζ_Bob R_min (A m) (ep m) →
      ep (m + 1) = ep m ∧ (α / 16) * (A m).radius ≤ (A (m + 1)).radius ∧
      (∀ r, ballHomState (A m).center (A m).radius ∈ InHomCompact r →
        ballHomState (A (m + 1)).center (A (m + 1)).radius ∈
          InHomCompact (min ζ_Bob (growthFactor (1 / 8) * r))))
    (hjump_step : ∀ n, fwJumpCond a b β ζ_Bob R_min (A n) (ep n) →
      ep (n + 1) = ep n + 1 ∧
      (c_α / (((ep n : ℝ) + 1) ^ 2)) * (lacunaryQ a b (ep n) : ℝ) ^ (-(2 : ℝ)) ≤
        (A (n + 1)).radius ∧
      ballHomState (A (n + 1)).center (A (n + 1)).radius ∈
        InHomCompact (c_jump / ((ep n : ℝ) + 1)))
    (d : ℕ) (t : ℝ) (ht0 : ballFlowTime (A (nJump d)).radius ≤ t)
    (ht1 : t ≤ ballFlowTime (A (nJump (d + 2))).radius) :
    diagFlow t • homLattice xInf ∈ InHomCompact (c_cont / (((k₀ + d : ℕ) : ℝ) + 2)) := by
  have hcorridor : ∀ d' m, nJump d' + 1 ≤ m → m ≤ nJump (d' + 1) →
      ballHomState (A m).center (A m).radius ∈
        InHomCompact (min ζ_Bob (c_jump / (((k₀ + d' : ℕ) : ℝ) + 1))) := by
    intro d' m hm1 hm2
    have hno_mid : ∀ j, nJump d' + 1 ≤ j → j < nJump (d' + 1) →
        ¬ fwJumpCond a b β ζ_Bob R_min (A j) (ep j) := by
      intro j hj1 hj2 hjj
      have hep_j : ep j = k₀ + d' + 1 := by
        have hj_d : fwJumpCond a b β ζ_Bob R_min (A (nJump d')) (ep (nJump d')) := by
          rw [hnJump_ep d']; exact hnJump_cond d'
        have h1 := (hjump_step (nJump d') hj_d).1; rw [hnJump_ep d'] at h1
        have hlo : k₀ + d' + 1 ≤ ep j := h1 ▸ hep_mono hj1
        have hhi : ep j ≤ k₀ + d' + 1 := by
          have := hep_mono hj2.le; rw [hnJump_ep (d' + 1)] at this; omega
        omega
      have h1 := (hjump_step j hjj).1
      have h2 := hep_mono (Nat.succ_le_of_lt hj2)
      rw [h1, hep_j, hnJump_ep (d' + 1)] at h2; omega
    obtain ⟨s, rfl⟩ : ∃ s, m = nJump d' + 1 + s := ⟨m - (nJump d' + 1), by omega⟩
    induction s with
    | zero =>
      have hj_d : fwJumpCond a b β ζ_Bob R_min (A (nJump d')) (ep (nJump d')) := by
        rw [hnJump_ep d']; exact hnJump_cond d'
      have hhom1 := (hjump_step (nJump d') hj_d).2.2
      rw [hnJump_ep d'] at hhom1
      simpa using inHomCompact_anti (min_le_right ζ_Bob _) hhom1
    | succ s ih =>
      have hstep := (hord_step (nJump d' + 1 + s)
        (hno_mid (nJump d' + 1 + s) (by omega) (by omega))).2.2 _ (ih (by omega) (by omega))
      have hgf1 : 1 ≤ growthFactor (1 / 8) :=
        le_trans (by norm_num) two_lt_growthFactor_one_eighth.le
      refine inHomCompact_anti (le_min (min_le_left _ _) ?_) hstep
      have : 0 ≤ min ζ_Bob (c_jump / (((k₀ + d' : ℕ) : ℝ) + 1)) := by positivity
      nlinarith
  have hlt_jump : nJump d < nJump (d + 2) := by
    have h1 := hnJump_lt d
    have h2 : nJump (d + 1) + 1 ≤ nJump (d + 2) := hnJump_lt (d + 1)
    omega
  obtain ⟨m, hm1, hm2, htm0, htm1⟩ :=
    exists_intermediate_step (r := fun n ↦ ballFlowTime (A n).radius)
      hlt_jump.le ht0 ht1 hlt_jump
  let bm : BobMove ℝ := ⟨(A m).ball, 0⟩
  let bm' : BobMove ℝ := ⟨(A (m + 1)).ball, 0⟩
  have hx_bm : xInf ∈ bm.toSet := by
    simpa [bm, BobMove.toSet_def, AliceMove.toSet_def] using hxInf_A m
  have hj_branch : ∀ d' : ℕ, d' ≤ d + 1 → m = nJump d' →
      diagFlow t • homLattice xInf ∈ InHomCompact (c_cont / (((k₀ + d : ℕ) : ℝ) + 2)) := by
    intro d' hd' hmeq; subst hmeq
    have hj : fwJumpCond a b β ζ_Bob R_min (A (nJump d')) (ep (nJump d')) := by
      rw [hnJump_ep d']; exact hnJump_cond d'
    have hA1_rad := (hjump_step (nJump d') hj).2.1; rw [hnJump_ep d'] at hA1_rad
    have hβ_rad : β * (A (nJump d')).radius ≤ (lacunaryQ a b (k₀ + d') : ℝ) ^ (-(2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (hnJump_cond d').1 hβ0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hβ0.ne', one_mul] at this
    have hc2_lt1 : c_α / (((k₀ + d' : ℕ) : ℝ) + 1) ^ 2 < 1 :=
      (div_le_self hc_α_pos.le
        (by nlinarith [Nat.cast_nonneg (α := ℝ) (k₀ + d')])).trans_lt hc_α_lt1
    have hrad' : c_α / (((k₀ + d' : ℕ) : ℝ) + 1) ^ 2 * β * bm.radius ≤ bm'.radius := by
      dsimp [bm, bm']
      calc c_α / (((k₀ + d' : ℕ) : ℝ) + 1) ^ 2 * β * (A (nJump d')).radius
          = c_α / (((k₀ + d' : ℕ) : ℝ) + 1) ^ 2 * (β * (A (nJump d')).radius) := by ring
        _ ≤ c_α / (((k₀ + d' : ℕ) : ℝ) + 1) ^ 2 * (lacunaryQ a b (k₀ + d') : ℝ) ^ (-(2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hβ_rad (by positivity)
        _ ≤ (A (nJump d' + 1)).radius := hA1_rad
    have hmem := intermediate_inHomCompact_of_mem_ball hβ0 hβ1 (by positivity) hc2_lt1
      (hA_pos _) hx_bm hrad' htm0 htm1 (hnJump_cond d').2.1
    have heq : ζ_Bob * Real.sqrt (c_α / (((k₀ + d' : ℕ) : ℝ) + 1) ^ 2 * β) / 2 =
        c_jump / (((k₀ + d' : ℕ) : ℝ) + 1) := by
      have h1 : c_α / (((k₀ + d' : ℕ) : ℝ) + 1) ^ 2 * β =
          (β * c_α) / (((k₀ + d' : ℕ) : ℝ) + 1) ^ 2 := by ring
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), hc_jump_eq]; ring
    rw [heq] at hmem
    refine inHomCompact_anti ?_ hmem
    have hd'_le : ((k₀ + d' : ℕ) : ℝ) + 1 ≤ ((k₀ + d : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show k₀ + d' + 1 ≤ k₀ + d + 2 by omega)
    calc c_cont / (((k₀ + d : ℕ) : ℝ) + 2)
        ≤ c_jump / (((k₀ + d : ℕ) : ℝ) + 2) := div_le_div_of_nonneg_right hc_cont_3 (by positivity)
      _ ≤ c_jump / (((k₀ + d' : ℕ) : ℝ) + 1) :=
          div_le_div_of_nonneg_left hc_jump_pos.le (by positivity) hd'_le
  by_cases hmj : m = nJump d ∨ m = nJump (d + 1)
  · rcases hmj with hm_eq | hm_eq
    · exact hj_branch d (Nat.le_succ d) hm_eq
    · exact hj_branch (d + 1) le_rfl hm_eq
  · push Not at hmj
    have hnj : ¬ fwJumpCond a b β ζ_Bob R_min (A m) (ep m) := by
      intro hjm
      rcases lt_or_gt_of_ne hmj.2 with hlt | hgt
      · have hep_m : ep m = k₀ + d + 1 := by
          have hj_d : fwJumpCond a b β ζ_Bob R_min (A (nJump d)) (ep (nJump d)) := by
            rw [hnJump_ep d]; exact hnJump_cond d
          have h1 := (hjump_step (nJump d) hj_d).1; rw [hnJump_ep d] at h1
          have hlo := hep_mono (show nJump d + 1 ≤ m by omega)
          have hhi := hep_mono hlt.le; rw [hnJump_ep (d + 1)] at hhi; omega
        have h1 := (hjump_step m hjm).1
        have h2 := hep_mono (Nat.succ_le_of_lt hlt)
        rw [h1, hep_m, hnJump_ep (d + 1)] at h2; omega
      · have hep_m : ep m = k₀ + (d + 1) + 1 := by
          have hj_d1 : fwJumpCond a b β ζ_Bob R_min (A (nJump (d + 1))) (ep (nJump (d + 1))) := by
            rw [hnJump_ep (d + 1)]; exact hnJump_cond (d + 1)
          have h1 := (hjump_step (nJump (d + 1)) hj_d1).1; rw [hnJump_ep (d + 1)] at h1
          have hlo := hep_mono (show nJump (d + 1) + 1 ≤ m by omega)
          have hhi := hep_mono hm2.le; rw [hnJump_ep (d + 2)] at hhi; omega
        have h1 := (hjump_step m hjm).1
        have h2 := hep_mono (Nat.succ_le_of_lt hm2)
        rw [h1, hep_m, hnJump_ep (d + 2)] at h2; omega
    have hrad' : (α / 2) * (1 / 8 : ℝ) * bm.radius ≤ bm'.radius := by
      have := (hord_step m hnj).2.1; dsimp [bm, bm']; linarith
    have hhom_m : ballHomState (A m).center (A m).radius ∈
        InHomCompact (min ζ_Bob (c_jump / (((k₀ + d : ℕ) : ℝ) + 2))) := by
      rcases lt_or_gt_of_ne hmj.2 with hlt | hgt
      · exact inHomCompact_anti (min_le_min_left ζ_Bob
          (div_le_div_of_nonneg_left hc_jump_pos.le (by positivity) (by linarith)))
          (hcorridor d m (by omega) hlt.le)
      · have hc := hcorridor (d + 1) m (by omega) hm2.le
        have hcast : ((k₀ + (d + 1) : ℕ) : ℝ) + 1 = ((k₀ + d : ℕ) : ℝ) + 2 := by push_cast; ring
        rwa [hcast] at hc
    have hmem := intermediate_inHomCompact_of_mem_ball (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num) (half_pos hα0) (by linarith) (hA_pos m) hx_bm hrad' htm0 htm1 hhom_m
    rw [show (α / 2) * (1 / 8 : ℝ) = α / 16 by ring] at hmem
    refine inHomCompact_anti ?_ hmem
    rw [min_mul_of_nonneg _ _ (Real.sqrt_nonneg _), le_div_iff₀ zero_lt_two]
    refine le_min ?_ ?_
    · have h1 : c_cont / (((k₀ + d : ℕ) : ℝ) + 2) ≤ c_cont :=
        div_le_self hc_cont_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) (k₀ + d)])
      linarith
    · have h1 : c_cont / (((k₀ + d : ℕ) : ℝ) + 2) ≤
          (c_jump * Real.sqrt (α / 16) / 2) / (((k₀ + d : ℕ) : ℝ) + 2) :=
        div_le_div_of_nonneg_right hc_cont_1 (by positivity)
      linarith [show (c_jump * Real.sqrt (α / 16) / 2) / (((k₀ + d : ℕ) : ℝ) + 2) * 2 =
        c_jump / (((k₀ + d : ℕ) : ℝ) + 2) * Real.sqrt (α / 16) by ring]

private lemma fwPlay_not_wellApprox {a b β ζ_Bob R_min c_cont xInf : ℝ}
    {B : ℕ → BobMove ℝ} {A : ℕ → AliceMove ℝ} {nJump : ℕ → ℕ} {k₀ : ℕ}
    (ha : 0 < a) (hab : a < b) (hβ0 : 0 < β) (hR_min_pos : 0 < R_min)
    (hc_cont_pos : 0 < c_cont)
    (hA_pos : ∀ n, 0 < (A n).radius) (hxInf_B : ∀ n, xInf ∈ (B n).toSet)
    (hnJump_cond : ∀ d, fwJumpCond a b β ζ_Bob R_min (A (nJump d)) (k₀ + d))
    (hjump_ball : ∀ d, (B (nJump d + 1)).radius = (lacunaryQ a b (k₀ + d) : ℝ) ^ (-(2 : ℝ)) ∧
      ∃ (p : ℤ) (q₀ : ℕ), 1 ≤ q₀ ∧
        (q₀ : ℝ) ≤ (lacunaryQ a b (k₀ + d) : ℝ) / (2000 * (b + 1)) ∧
        (B (nJump d + 1)).center =
          (p : ℝ) / (q₀ : ℝ) + 10 * (lacunaryQ a b (k₀ + d) : ℝ) ^ (-(2 : ℝ)))
    (hflow_seg : ∀ d t, ballFlowTime (A (nJump d)).radius ≤ t →
      t ≤ ballFlowTime (A (nJump (d + 2))).radius →
      diagFlow t • homLattice xInf ∈ InHomCompact (c_cont / (((k₀ + d : ℕ) : ℝ) + 2))) :
    xInf ∉ wellApproxSet (lacunaryPsi a b) := by
  have hb : 0 < b := lt_trans ha hab
  obtain ⟨K_lin, hK_lin⟩ := exists_const_mul_pow_le_const_pow
    (C := 2 * a / (c_cont * Real.sqrt β * (lacunaryM0 a b : ℝ))) (r := 2) (by norm_num) 1
  obtain ⟨Q_exp, hQ_exp⟩ :=
    exists_const_mul_pow_le_const_pow (C := 2 / c_cont ^ 2) (r := 2) (by norm_num) 3
  let d₁ : ℕ := max (Nat.ceil (22 * b))
    (max (Nat.ceil (1 / (9 * a ^ 2)))
      (max (Nat.ceil (1 / (1989 * a * b)))
        (max (Nat.ceil (c_cont * R_min ^ (-(1 / 2 : ℝ)) / (2 * b)))
          (max K_lin (Nat.ceil ((Q_exp : ℝ) / b) + 1)))))
  have hQ_ge_self : ∀ m : ℕ, m ≤ lacunaryQ a b m := fun m ↦
    le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (le_trans
      (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by norm_num) (two_le_lacunaryM0 a b)))
      (lacunaryM0_mul_two_pow_le_lacunaryQ a b m))
  rw [mem_wellApproxSet, Filter.not_frequently, Filter.eventually_atTop]
  refine ⟨Nat.ceil (a * (lacunaryQ a b (k₀ + d₁) : ℝ)), fun q hq ↦ ?_⟩
  push Not
  intro _
  have hqa_start : a * (lacunaryQ a b (k₀ + d₁) : ℝ) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hq)
  have hex_upper : ∃ d : ℕ, (q : ℝ) < a * (lacunaryQ a b (k₀ + d) : ℝ) := by
    refine ⟨Nat.ceil ((q : ℝ) / a) + 1, ?_⟩
    have h1 : (q : ℝ) / a < (k₀ + (Nat.ceil ((q : ℝ) / a) + 1) : ℝ) := by
      linarith [Nat.le_ceil ((q : ℝ) / a), Nat.cast_nonneg (α := ℝ) k₀]
    have h2 : (k₀ + (Nat.ceil ((q : ℝ) / a) + 1) : ℝ) ≤
        (lacunaryQ a b (k₀ + (Nat.ceil ((q : ℝ) / a) + 1)) : ℝ) := by
      exact_mod_cast hQ_ge_self (k₀ + (Nat.ceil ((q : ℝ) / a) + 1))
    linarith [(div_lt_iff₀ ha).mp (lt_of_lt_of_le h1 h2)]
  classical
  let d_hi := Nat.find hex_upper
  have hd_hi_gt : d₁ < d_hi := by
    by_contra hle; push Not at hle
    have hspec := Nat.find_spec hex_upper
    have hmono : (lacunaryQ a b (k₀ + d_hi) : ℝ) ≤ (lacunaryQ a b (k₀ + d₁) : ℝ) :=
      Nat.cast_le.mpr ((lacunaryQ_strictMono a b).monotone (by omega))
    nlinarith
  let d := d_hi - 1
  have hd_ge : d₁ ≤ d := by omega
  have hqa : a * (lacunaryQ a b (k₀ + d) : ℝ) ≤ (q : ℝ) := by
    by_contra hlt; push Not at hlt
    exact Nat.find_min hex_upper (show d < d_hi by omega) hlt
  have hq_lt_next : (q : ℝ) < a * (lacunaryQ a b (k₀ + d + 1) : ℝ) := by
    rw [show k₀ + d + 1 = k₀ + d_hi by omega]; exact Nat.find_spec hex_upper
  by_cases hwin_q : (q : ℝ) ≤ b * (lacunaryQ a b (k₀ + d) : ℝ)
  · obtain ⟨hBrad, p, q₀, hq₀1, hq₀_le, hBcent⟩ := hjump_ball d
    have hx_ball : |xInf - ((p : ℝ) / (q₀ : ℝ) +
        10 * (lacunaryQ a b (k₀ + d) : ℝ) ^ (-(2 : ℝ)))| ≤
        (lacunaryQ a b (k₀ + d) : ℝ) ^ (-(2 : ℝ)) := by
      have hmem := hxInf_B (nJump d + 1)
      rwa [BobMove.mem_toSet_iff, Real.dist_eq, hBcent, hBrad] at hmem
    have hQ_big : 22 * b ≤ (lacunaryQ a b (k₀ + d) : ℝ) := by
      have h1 : 22 * b ≤ (d₁ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
      have h2 : (d₁ : ℝ) ≤ (lacunaryQ a b (k₀ + d) : ℝ) := by
        exact_mod_cast le_trans (show d₁ ≤ k₀ + d by omega) (hQ_ge_self (k₀ + d))
      linarith
    have hk1 : 1 ≤ 9 * a ^ 2 * (((k₀ + d : ℕ) : ℝ) + 1) := by
      have h1 : 1 / (9 * a ^ 2) ≤ (d₁ : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
      have h2 : (d₁ : ℝ) ≤ ((k₀ + d : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show d₁ ≤ k₀ + d + 1 by omega)
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 9 * a ^ 2)).mp (h1.trans h2)]
    have hk2 : 1 ≤ 1989 * a * b * (((k₀ + d : ℕ) : ℝ) + 1) := by
      have h1 : 1 / (1989 * a * b) ≤ (d₁ : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      have h2 : (d₁ : ℝ) ≤ ((k₀ + d : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show d₁ ≤ k₀ + d + 1 by omega)
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 1989 * a * b)).mp (h1.trans h2)]
    exact counterexample_case1_window ha hab hq₀1 hqa hwin_q hq₀_le hx_ball hQ_big hk1 hk2
  · push Not at hwin_q
    have hQ_pos : (0 : ℝ) < (lacunaryQ a b (k₀ + d) : ℝ) :=
      Nat.cast_pos.mpr (lacunaryQ_pos a b (k₀ + d))
    have hQ2_pos : (0 : ℝ) < (lacunaryQ a b (k₀ + (d + 2)) : ℝ) :=
      Nat.cast_pos.mpr (lacunaryQ_pos a b (k₀ + (d + 2)))
    have ht_lo : (A (nJump d)).radius ^ (-(1 / 2 : ℝ)) ≤
        2 * (((k₀ + d : ℕ) : ℝ) + 2) * (q : ℝ) / c_cont := by
      have h1 : (A (nJump d)).radius ^ (-(1 / 2 : ℝ)) ≤
          R_min ^ (-(1 / 2 : ℝ)) * (lacunaryQ a b (k₀ + d) : ℝ) := by
        have h := Real.rpow_le_rpow_of_nonpos (z := -(1 / 2 : ℝ))
          (mul_pos hR_min_pos (Real.rpow_pos_of_pos hQ_pos _)) (hnJump_cond d).2.2 (by norm_num)
        rw [Real.mul_rpow hR_min_pos.le (Real.rpow_pos_of_pos hQ_pos _).le,
          ← Real.rpow_mul hQ_pos.le] at h
        norm_num at h; exact h
      have hd_lo : c_cont * R_min ^ (-(1 / 2 : ℝ)) / (2 * b) ≤ ((k₀ + d : ℕ) : ℝ) + 2 := by
        have hce : c_cont * R_min ^ (-(1 / 2 : ℝ)) / (2 * b) ≤ (d₁ : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr
            ((le_max_left _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))))
        exact hce.trans (by exact_mod_cast (show d₁ ≤ k₀ + d + 2 by omega))
      have hcoeff : R_min ^ (-(1 / 2 : ℝ)) ≤ 2 * b * (((k₀ + d : ℕ) : ℝ) + 2) / c_cont := by
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * b)).mp hd_lo
        rw [le_div_iff₀ hc_cont_pos]; linarith
      calc (A (nJump d)).radius ^ (-(1 / 2 : ℝ))
          ≤ R_min ^ (-(1 / 2 : ℝ)) * (lacunaryQ a b (k₀ + d) : ℝ) := h1
        _ ≤ (2 * b * (((k₀ + d : ℕ) : ℝ) + 2) / c_cont) * (lacunaryQ a b (k₀ + d) : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff hQ_pos.le
        _ = 2 * (((k₀ + d : ℕ) : ℝ) + 2) * (b * (lacunaryQ a b (k₀ + d) : ℝ)) / c_cont := by ring
        _ ≤ 2 * (((k₀ + d : ℕ) : ℝ) + 2) * (q : ℝ) / c_cont :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hwin_q.le (by positivity)) hc_cont_pos.le
    have ht_hi : 2 * (((k₀ + d : ℕ) : ℝ) + 2) * (q : ℝ) / c_cont ≤
        (A (nJump (d + 2))).radius ^ (-(1 / 2 : ℝ)) := by
      have h1 : Real.sqrt β * (lacunaryQ a b (k₀ + (d + 2)) : ℝ) ≤
          (A (nJump (d + 2))).radius ^ (-(1 / 2 : ℝ)) := by
        have h := Real.rpow_le_rpow_of_nonpos (z := -(1 / 2 : ℝ)) (hA_pos (nJump (d + 2)))
          (hnJump_cond (d + 2)).1 (by norm_num)
        rw [Real.mul_rpow (inv_nonneg.mpr hβ0.le) (Real.rpow_pos_of_pos hQ2_pos _).le,
          ← Real.rpow_mul hQ2_pos.le, Real.inv_rpow hβ0.le, Real.rpow_neg hβ0.le, inv_inv,
          ← Real.sqrt_eq_rpow] at h
        norm_num at h; exact h
      have hM_pos : (0 : ℝ) < (lacunaryM0 a b : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_lacunaryM0 a b)
      have hK_ge : K_lin ≤ k₀ + d + 2 := by
        have h1' : K_lin ≤ d₁ :=
          (le_max_left _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
        omega
      have hlin := hK_lin (k₀ + d + 2) hK_ge
      rw [pow_one, show ((k₀ + d + 2 : ℕ) : ℝ) = ((k₀ + d : ℕ) : ℝ) + 2 by push_cast; ring] at hlin
      have hcoeff : 2 * a * (((k₀ + d : ℕ) : ℝ) + 2) / c_cont ≤
          Real.sqrt β * (lacunaryM0 a b : ℝ) * (2 : ℝ) ^ (k₀ + d + 2) := by
        have hden : 0 < c_cont * Real.sqrt β * (lacunaryM0 a b : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hlin hden.le
        have hcanc : c_cont * Real.sqrt β * (lacunaryM0 a b : ℝ) *
            (2 * a / (c_cont * Real.sqrt β * (lacunaryM0 a b : ℝ)) *
              (((k₀ + d : ℕ) : ℝ) + 2)) = 2 * a * (((k₀ + d : ℕ) : ℝ) + 2) := by
          field_simp [hc_cont_pos.ne', (Real.sqrt_pos.mpr hβ0).ne', hM_pos.ne']
        rw [hcanc] at hmul; rw [div_le_iff₀ hc_cont_pos]; linarith
      have hQ2_eq : (lacunaryQ a b (k₀ + (d + 2)) : ℝ) =
          (lacunaryM0 a b : ℝ) * (2 : ℝ) ^ (k₀ + d + 2) * (lacunaryQ a b (k₀ + d + 1) : ℝ) := by
        rw [show k₀ + (d + 2) = (k₀ + d + 1) + 1 by omega, lacunaryQ_succ]; push_cast; ring
      calc 2 * (((k₀ + d : ℕ) : ℝ) + 2) * (q : ℝ) / c_cont
          ≤ 2 * (((k₀ + d : ℕ) : ℝ) + 2) * (a * (lacunaryQ a b (k₀ + d + 1) : ℝ)) / c_cont :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hq_lt_next.le (by positivity)) hc_cont_pos.le
        _ = (2 * a * (((k₀ + d : ℕ) : ℝ) + 2) / c_cont) *
              (lacunaryQ a b (k₀ + d + 1) : ℝ) := by ring
        _ ≤ (Real.sqrt β * (lacunaryM0 a b : ℝ) * (2 : ℝ) ^ (k₀ + d + 2)) *
              (lacunaryQ a b (k₀ + d + 1) : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg (lacunaryQ a b (k₀ + d + 1)))
        _ = Real.sqrt β * (lacunaryQ a b (k₀ + (d + 2)) : ℝ) := by rw [hQ2_eq]; ring
        _ ≤ (A (nJump (d + 2))).radius ^ (-(1 / 2 : ℝ)) := h1
    have hq_exp : (2 / c_cont ^ 2) * (q : ℝ) ^ 3 ≤ (2 : ℝ) ^ q := by
      refine hQ_exp q ?_
      have h1 : (Q_exp : ℝ) / b ≤ (d₁ : ℝ) := by
        have h2 : Nat.ceil ((Q_exp : ℝ) / b) + 1 ≤ d₁ :=
          (le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
        have h3 : (Nat.ceil ((Q_exp : ℝ) / b) : ℝ) + 1 ≤ (d₁ : ℝ) := by exact_mod_cast h2
        linarith [Nat.le_ceil ((Q_exp : ℝ) / b)]
      have h2 : (d₁ : ℝ) ≤ (lacunaryQ a b (k₀ + d) : ℝ) := by
        exact_mod_cast le_trans (show d₁ ≤ k₀ + d by omega) (hQ_ge_self (k₀ + d))
      have hQ_gt : (Q_exp : ℝ) < (q : ℝ) := by linarith [(div_le_iff₀ hb).mp (h1.trans h2)]
      exact Nat.le_of_lt (Nat.cast_lt.mp hQ_gt)
    exact counterexample_case2_gap ha hab hc_cont_pos hwin_q hq_lt_next
      (hA_pos (nJump d)) (hA_pos (nJump (d + 2))) (hflow_seg d) ht_lo ht_hi hq_exp

/-- Sharpness counterexample for Theorem 1.9 (`\label{thm:main}`): for any fixed window constants
$0 < a < b$, scale factor $c_* > 0$, nonempty closed interval $[a_0, b_0]$ ($a_0 < b_0$), and
shift $\gamma \in \mathbb{R}/\mathbb{Z}$, there exists an approximation function
$\psi : \mathbb{N} \to (0, \infty)$ with $\psi(q) \to 0$ such that
$\mathcal{W}(\psi) \cap \mathbf{Bad}^\gamma$ is not strong $\Psi_{\psi, a, b, c_*}$-rapid winning
on $[a_0, b_0]$. -/
theorem not_theorem_main_fixed_window_all_beta {a b cStar a₀ b₀ : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < cStar) (hI : a₀ < b₀) (γ : UnitAddCircle) :
    ∃ ψ : ℕ → ℝ,
      (∀ q : ℕ, 1 ≤ q → 0 < ψ q) ∧
      Tendsto ψ atTop (𝓝 0) ∧
      ¬ IsEventuallyStrongPsiRapidWinningOn
          (rapidGaugeOfApprox ψ a b cStar) (Set.Icc a₀ b₀)
          (wellApproxSet ψ ∩ inhomBadCircleSet γ) := by
  refine ⟨lacunaryPsi a b, fun _ hq ↦ lacunaryPsi_pos a b hq, lacunaryPsi_tendsto_zero a b, ?_⟩
  rw [isEventuallyStrongPsiRapidWinningOn_iff]
  rintro ⟨α, hα0, hα1, β₀, hβ₀, hfor⟩
  have hb : 0 < b := lt_trans ha hab
  let ζ_Bob : ℝ := homZeta (1 / 8) (α / 2)
  have hζ_pos : 0 < ζ_Bob := homZeta_pos (by norm_num) (half_pos hα0)
  obtain ⟨c₀, C₀, hc₀, hcC, hmin⟩ := lemma_lattice_minimum hζ_pos
  have hC₀ : 0 < C₀ := lt_trans hc₀ hcC
  let R_min : ℝ := max 25 ((2000 * C₀ * (b + 1)) ^ 2)
  have hR_min_ge25 : 25 ≤ R_min := le_max_left _ _
  have hR_min_pos : 0 < R_min := lt_of_lt_of_le (by norm_num) hR_min_ge25
  have hR_min_sq : (2000 * C₀ * (b + 1)) ^ 2 ≤ R_min := le_max_right _ _
  let β : ℝ := min (β₀ / 2) (min (1 / 8) ((α / 32) / R_min))
  have hβ0 : 0 < β :=
    lt_min (half_pos hβ₀) (lt_min (by norm_num) (div_pos (by linarith) hR_min_pos))
  have hβ_lt : β < β₀ := (min_le_left _ _).trans_lt (half_lt_self hβ₀)
  have hβ_le8 : β ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hβ1 : β < 1 := lt_of_le_of_lt hβ_le8 (by norm_num)
  have hR_min_le_inv : 2 * R_min ≤ (α / 16) * β⁻¹ := by
    have hmul : β * R_min ≤ α / 32 :=
      (le_div_iff₀ hR_min_pos).mp ((min_le_right _ _).trans (min_le_right _ _))
    rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hβ0]; linarith
  obtain ⟨σ, hσ, hwin⟩ := isStrongPsiRapidWinningOn_iff.mp (hfor β hβ0 hβ_lt)
  let c_α : ℝ := min (α / 2) cStar
  have hc_α_pos : 0 < c_α := lt_min (half_pos hα0) hc
  have hc_α_lt1 : c_α < 1 := (min_le_left _ _).trans_lt (by linarith)
  let c_jump : ℝ := ζ_Bob * Real.sqrt (β * c_α) / 2
  have hc_jump_pos : 0 < c_jump := by positivity
  obtain ⟨N_init, k₀, N_rec, hN_init_mul, hN_rec_lo, hk₀_init, hk₀_step⟩ :=
    fw_exists_k0 (a := a) (b := b) hI hα0 hβ0 hζ_pos hc_α_pos hc_jump_pos
  let ρ_lo : ℝ := (α / 4) * (b₀ - a₀)
  let ρ_hi : ℝ := (b₀ - a₀) / 2
  let δ_init : ℝ := min (ρ_hi ^ (-(1 / 2 : ℝ))) (ρ_lo ^ (1 / 2 : ℝ))
  have hρ_lo_pos : 0 < ρ_lo := mul_pos (by linarith) (sub_pos.mpr hI)
  have hρ_hi_pos : 0 < ρ_hi := half_pos (sub_pos.mpr hI)
  have hδ_init_pos : 0 < δ_init :=
    lt_min (Real.rpow_pos_of_pos hρ_hi_pos _) (Real.rpow_pos_of_pos hρ_lo_pos _)
  let bm₀ : BobMove ℝ := ⟨⟨(a₀ + b₀) / 2, (b₀ - a₀) / 2⟩, α / 2⟩
  let bobStep := fwBobStep a b cStar α β ζ_Bob c₀ C₀ R_min hc₀ hR_min_pos hmin
  have hinit_B : IsLegalBobInit α (Set.Icc a₀ b₀) bm₀ := by
    rw [isLegalBobInit_iff]
    refine ⟨?_, by change 0 < (b₀ - a₀) / 2; linarith, half_pos hα0, half_lt_self hα0⟩
    intro y hy
    rw [BobMove.mem_toSet_iff, Real.dist_eq] at hy
    have habs := abs_le.mp hy
    change -((b₀ - a₀) / 2) ≤ y - (a₀ + b₀) / 2 ∧ y - (a₀ + b₀) / 2 ≤ (b₀ - a₀) / 2 at habs
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hplay, _⟩ := playWithState_legal (P := fun _ _ _ ↦ True) hσ (bm₀, k₀) hinit_B trivial
    (fun n bm k am _ hA ↦ ⟨fwBobStep_legal (a := a) (b := b) hc hα0 hβ0 hβ_le8 hc₀ hR_min_ge25
      hR_min_pos hmin n bm k am hA, trivial⟩)
  set B := fun n ↦ (playWithState σ (bm₀, k₀) bobStep n).1
  set ep := fun n ↦ (playWithState σ (bm₀, k₀) bobStep n).2.1
  set A := aliceMovesOfSeq σ B
  have hplay' := isLegalPlay_iff.mp hplay
  have hA_play : ∀ n, (playWithState σ (bm₀, k₀) bobStep n).2.2 = A n :=
    playWithState_aliceMovesOfSeq σ (bm₀, k₀) bobStep
  have hA_pos : ∀ n, 0 < (A n).radius := fun n ↦ (isLegalAliceStep_iff.mp (hplay'.2.1 n)).2.2
  have hA_le_B : ∀ n, (A n).radius ≤ (B n).radius := fun n ↦
    radius_le_of_closedBall_subset (hA_pos n).le
      (by simpa [AliceMove.toSet_def, BobMove.toSet_def, RapidBall.toSet_def] using
        (isLegalAliceStep_iff.mp (hplay'.2.1 n)).1)
  have hstep_eq : ∀ n, (B (n + 1), ep (n + 1)) = bobStep n (A n) (ep n) := fun n ↦ by
    have h := playWithState_succ_fst_snd σ (bm₀, k₀) bobStep n
    rw [hA_play n] at h; exact h
  have hB_le_eighth : ∀ n, (B (n + 1)).radius ≤ (1 / 8) * (A n).radius := fun n ↦ by
    rw [congrArg (fun p : BobMove ℝ × ℕ ↦ p.1.radius) (hstep_eq n)]
    exact fwBobStep_radius_le_eighth hc₀ hR_min_ge25 hR_min_pos hmin n (A n) (ep n)
  have hA_pow : ∀ n, (A n).radius ≤ (1 / 8) ^ n * (A 0).radius := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc]
      exact ((hA_le_B (m + 1)).trans (hB_le_eighth m)).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hB_tendsto : Tendsto (fun n ↦ (B n).radius) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (fun n ↦ (isLegalBobNext_iff.mp (hplay'.2.2 n)).2.2.1.le)
      (fun n ↦ (hB_le_eighth n).trans (mul_le_mul_of_nonneg_left (hA_pow n) (by norm_num))) ?_
    simpa [pow_succ', mul_assoc] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (by norm_num : (1 / 8 : ℝ) < 1)).const_mul (1 / 8 : ℝ)).mul_const (A 0).radius
  have hord_step : ∀ m, ¬ fwJumpCond a b β ζ_Bob R_min (A m) (ep m) →
      ep (m + 1) = ep m ∧ (α / 16) * (A m).radius ≤ (A (m + 1)).radius ∧
      (∀ r, ballHomState (A m).center (A m).radius ∈ InHomCompact r →
        ballHomState (A (m + 1)).center (A (m + 1)).radius ∈
          InHomCompact (min ζ_Bob (growthFactor (1 / 8) * r))) := fun m hnj ↦
    fwPlay_ord_step hα0 hα1 hc₀ hR_min_pos rfl hmin (hstep_eq m)
      (hA_pos m) (hA_pos (m + 1)) (hplay'.2.1 (m + 1)) hnj
  have hjump_step : ∀ n, fwJumpCond a b β ζ_Bob R_min (A n) (ep n) →
      ep (n + 1) = ep n + 1 ∧
      (B (n + 1)).radius = (lacunaryQ a b (ep n) : ℝ) ^ (-(2 : ℝ)) ∧
      (B (n + 1)).alpha = min (α / 2) (cStar / (((ep n : ℝ) + 1) ^ 2)) ∧
      (c_α / (((ep n : ℝ) + 1) ^ 2)) * (lacunaryQ a b (ep n) : ℝ) ^ (-(2 : ℝ)) ≤
        (A (n + 1)).radius ∧
      ballHomState (A (n + 1)).center (A (n + 1)).radius ∈
        InHomCompact (c_jump / ((ep n : ℝ) + 1)) ∧
      (∃ (p : ℤ) (q₀ : ℕ), 1 ≤ q₀ ∧
        (q₀ : ℝ) ≤ (lacunaryQ a b (ep n) : ℝ) / (2000 * (b + 1)) ∧
        (B (n + 1)).center =
          (p : ℝ) / (q₀ : ℝ) + 10 * (lacunaryQ a b (ep n) : ℝ) ^ (-(2 : ℝ))) := fun n hj ↦
    fwPlay_jump_step hb hβ0 hβ1 hc₀ hC₀ hR_min_pos hR_min_sq hc_α_pos hc_α_lt1
      (min_le_left _ _) (min_le_right _ _) rfl hmin (hstep_eq n) (hA_pos n) (hA_pos (n + 1))
      (hplay'.2.1 (n + 1)) (isLegalBobNext_iff.mp (hplay'.2.2 n)).1 hj
  have hB0_eq : B 0 = bm₀ := congrArg Prod.fst (playWithState_zero σ (bm₀, k₀) bobStep)
  have hep0_eq : ep 0 = k₀ := congrArg (fun p ↦ p.2.1) (playWithState_zero σ (bm₀, k₀) bobStep)
  have hepoch_exists : ∀ d : ℕ, ∃ n : ℕ, ep n = k₀ + d ∧
      fwJumpCond a b β ζ_Bob R_min (A n) (k₀ + d) := by
    intro d
    induction d with
    | zero =>
      have hA0_lo : ρ_lo ≤ (A 0).radius := by
        have h0 := (isLegalAliceStep_iff.mp (hplay'.2.1 0)).2.1
        rw [hB0_eq] at h0
        change (α / 2) * ((b₀ - a₀) / 2) ≤ (A 0).radius at h0
        change (α / 4) * (b₀ - a₀) ≤ (A 0).radius; linarith
      have hA0_hi : (A 0).radius ≤ ρ_hi := by
        have hle := hA_le_B 0; rw [hB0_eq] at hle; exact hle
      have hA0_hom : ballHomState (A 0).center (A 0).radius ∈ InHomCompact δ_init := by
        have h1 := homLattice_flow_mem_inHomCompact (A 0).center (ballFlowTime (A 0).radius)
        rw [← ballHomState_def, exp_ballFlowTime (hA_pos 0),
          exp_neg_ballFlowTime (hA_pos 0)] at h1
        exact inHomCompact_anti (min_le_min
          (Real.rpow_le_rpow_of_nonpos (hA_pos 0) hA0_hi (by norm_num))
          (Real.rpow_le_rpow hρ_lo_pos.le hA0_lo (by norm_num))) h1
      obtain ⟨n, _, hep_n, hj_n⟩ := fwPlay_exists_jump hα0 hα1 hβ0 hζ_pos hR_min_pos hR_min_le_inv
        hA_pos hA_pow hord_step 0 k₀ N_init δ_init hδ_init_pos hep0_eq hA0_hom
        hN_init_mul (hk₀_init.trans (mul_le_mul_of_nonneg_right hA0_lo (by positivity)))
      exact ⟨n, by simpa using hep_n, by simpa using hj_n⟩
    | succ d ih =>
      obtain ⟨n, hep_n, hj_n⟩ := ih
      have hj_n' : fwJumpCond a b β ζ_Bob R_min (A n) (ep n) := by rwa [hep_n]
      obtain ⟨hep1, _, _, hA1_rad, hA1_hom, _⟩ := hjump_step n hj_n'
      rw [hep_n] at hep1 hA1_rad hA1_hom
      have hrec : ζ_Bob ≤
          growthFactor (1 / 8) ^ N_rec (k₀ + d) * (c_jump / (((k₀ + d : ℕ) : ℝ) + 1)) :=
        (hN_rec_lo (k₀ + d)).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ zero_le_two two_lt_growthFactor_one_eighth.le _) (by positivity))
      have hrad : β⁻¹ * (lacunaryQ a b (k₀ + d + 1) : ℝ) ^ (-(2 : ℝ)) ≤
          (A (n + 1)).radius * (α / 16) ^ N_rec (k₀ + d) :=
        (hk₀_step (k₀ + d) (Nat.le_add_right k₀ d)).trans
          (mul_le_mul_of_nonneg_right hA1_rad (by positivity))
      obtain ⟨n', _, hep', hj'⟩ := fwPlay_exists_jump hα0 hα1 hβ0 hζ_pos hR_min_pos hR_min_le_inv
        hA_pos hA_pow hord_step (n + 1) (k₀ + d + 1) (N_rec (k₀ + d))
        (c_jump / (((k₀ + d : ℕ) : ℝ) + 1)) (by positivity) hep1 hA1_hom hrec hrad
      exact ⟨n', by simpa [Nat.add_assoc] using hep', by simpa [Nat.add_assoc] using hj'⟩
  have hep_mono : Monotone ep := monotone_nat_of_le_succ fun n ↦ by
    by_cases hj : fwJumpCond a b β ζ_Bob R_min (A n) (ep n)
    · rw [(hjump_step n hj).1]; omega
    · rw [(hord_step n hj).1]
  have hep_le_add : ∀ n, ep n ≤ k₀ + n := by
    intro n; induction n with
    | zero => rw [hep0_eq]; omega
    | succ m ih =>
      by_cases hj : fwJumpCond a b β ζ_Bob R_min (A m) (ep m)
      · rw [(hjump_step m hj).1]; omega
      · rw [(hord_step m hj).1]; omega
  let nJump : ℕ → ℕ := fun d ↦ (hepoch_exists d).choose
  have hnJump_ep : ∀ d, ep (nJump d) = k₀ + d := fun d ↦ (hepoch_exists d).choose_spec.1
  have hnJump_cond : ∀ d, fwJumpCond a b β ζ_Bob R_min (A (nJump d)) (k₀ + d) :=
    fun d ↦ (hepoch_exists d).choose_spec.2
  have hnJump_lt : ∀ d, nJump d + 1 ≤ nJump (d + 1) := by
    intro d; by_contra hlt; push Not at hlt
    have := hep_mono (show nJump (d + 1) ≤ nJump d by omega)
    rw [hnJump_ep d, hnJump_ep (d + 1)] at this; omega
  have hnJump_ge : ∀ d, d ≤ nJump d := fun d ↦ by
    have := hep_le_add (nJump d); rw [hnJump_ep d] at this; omega
  have hrapid : IsPsiRapidPlay (rapidGaugeOfApprox (lacunaryPsi a b) a b cStar) B := by
    have hnn : ∀ᶠ n : ℕ in atTop,
        0 ≤ (B n).alpha / rapidGaugeOfApprox (lacunaryPsi a b) a b cStar (B n).radius :=
      Filter.Eventually.of_forall fun n ↦ by
        have hBα : 0 < (B n).alpha := by
          rcases n with _ | m
          · exact (isLegalBobInit_iff.mp hplay'.1).2.2.1
          · exact (isLegalBobNext_iff.mp (hplay'.2.2 m)).2.2.2.1
        have hΨ_nn : 0 ≤ rapidGaugeOfApprox (lacunaryPsi a b) a b cStar (B n).radius := by
          rw [rapidGaugeOfApprox_def, denomWindowInf_def]
          refine mul_nonneg hc.le (Real.sInf_nonneg ?_)
          rintro _ ⟨q, hq1, _, _, rfl⟩
          exact mul_nonneg (Nat.cast_nonneg q) (lacunaryPsi_pos a b hq1).le
        exact div_nonneg hBα.le hΨ_nn
    rw [isPsiRapidPlay_iff_of_eventually_nonneg hnn]
    intro ε hε; rw [Filter.frequently_atTop]; intro N
    let d := max N (Nat.ceil (1 / ε))
    refine ⟨nJump d + 1, le_trans (le_max_left _ _) (Nat.le_succ_of_le (hnJump_ge d)), ?_⟩
    have hj : fwJumpCond a b β ζ_Bob R_min (A (nJump d)) (ep (nJump d)) := by
      rw [hnJump_ep d]; exact hnJump_cond d
    obtain ⟨_, hBrad, hBα, _, _, _⟩ := hjump_step (nJump d) hj
    rw [hnJump_ep d] at hBrad hBα
    rw [hBrad, hBα, rapidGaugeOfApprox_lacunaryPsi ha hab (k₀ + d)]
    have hle1 : min (α / 2) (cStar / (((k₀ + d : ℕ) : ℝ) + 1) ^ 2) /
        (cStar / (((k₀ + d : ℕ) : ℝ) + 1)) ≤ 1 / (((k₀ + d : ℕ) : ℝ) + 1) := by
      rw [div_le_iff₀ (by positivity)]
      calc min (α / 2) (cStar / (((k₀ + d : ℕ) : ℝ) + 1) ^ 2)
          ≤ cStar / (((k₀ + d : ℕ) : ℝ) + 1) ^ 2 := min_le_right _ _
        _ = 1 / (((k₀ + d : ℕ) : ℝ) + 1) * (cStar / (((k₀ + d : ℕ) : ℝ) + 1)) := by
            field_simp
    refine hle1.trans ?_
    have hd_gt : 1 / ε < ((k₀ + d : ℕ) : ℝ) + 1 := by
      have h2 : (Nat.ceil (1 / ε) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      push_cast; linarith [Nat.le_ceil (1 / ε), Nat.cast_nonneg (α := ℝ) k₀]
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hε).mp hd_gt]
  rcases (aliceWinsPlay_iff.mp (hwin B hplay)) with h1 | h2 | ⟨xInf, hxInf_inter, hxInf_mem⟩
  · exact h1 hB_tendsto
  · exact h2 hrapid
  have hxInf_B : ∀ n, xInf ∈ (B n).toSet := fun n ↦ mem_iInter.mp hxInf_inter n
  have hxInf_A : ∀ n, xInf ∈ (A n).toSet := fun n ↦
    (isLegalBobNext_iff.mp (hplay'.2.2 n)).1 (hxInf_B (n + 1))
  let c_cont : ℝ :=
    min (c_jump * Real.sqrt (α / 16) / 2) (min (ζ_Bob * Real.sqrt (α / 16) / 2) c_jump)
  have hc_cont_pos : 0 < c_cont := by positivity
  have hflow_seg : ∀ d t, ballFlowTime (A (nJump d)).radius ≤ t →
      t ≤ ballFlowTime (A (nJump (d + 2))).radius →
      diagFlow t • homLattice xInf ∈ InHomCompact (c_cont / (((k₀ + d : ℕ) : ℝ) + 2)) :=
    fwPlay_corridor_flow hα0 hα1 hβ0 hβ1 hζ_pos hc_α_pos hc_α_lt1 hc_jump_pos rfl
      hc_cont_pos (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) hA_pos hxInf_A hep_mono hnJump_ep
      hnJump_cond hnJump_lt hord_step (fun n hj ↦
        let h := hjump_step n hj; ⟨h.1, h.2.2.2.1, h.2.2.2.2.1⟩)
  have hjump_ball : ∀ d,
      (B (nJump d + 1)).radius = (lacunaryQ a b (k₀ + d) : ℝ) ^ (-(2 : ℝ)) ∧
      ∃ (p : ℤ) (q₀ : ℕ), 1 ≤ q₀ ∧
        (q₀ : ℝ) ≤ (lacunaryQ a b (k₀ + d) : ℝ) / (2000 * (b + 1)) ∧
        (B (nJump d + 1)).center =
          (p : ℝ) / (q₀ : ℝ) + 10 * (lacunaryQ a b (k₀ + d) : ℝ) ^ (-(2 : ℝ)) := fun d ↦ by
    have hj : fwJumpCond a b β ζ_Bob R_min (A (nJump d)) (ep (nJump d)) := by
      rw [hnJump_ep d]; exact hnJump_cond d
    have h := hjump_step (nJump d) hj
    rw [hnJump_ep d] at h
    exact ⟨h.2.1, h.2.2.2.2.2⟩
  exact fwPlay_not_wellApprox ha hab hβ0 hR_min_pos hc_cont_pos hA_pos hxInf_B
    hnJump_cond hjump_ball hflow_seg hxInf_mem.1

end FixedWindowCounterexample

end Papers.arxiv_2608_25349
