module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Betteti, Giacomo Baggio, Sandro
   Zampieri, "A Dynamical Theory of Sequential Retrieval in Input-Driven Hopfield Networks",
   arXiv:2603.03201 (v2), https://arxiv.org/abs/2603.03201v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2603_03201.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Discrete-Time Saliency Map Dynamics and Sequential Escape Thresholds

Formalization of the one-dimensional discrete-time saliency dynamics
`Z_{t+1} = F_κ(Z_t) = κ (1 - 1 / Z_t)` from *A Dynamical Theory of Sequential Retrieval in
Input-Driven Hopfield Networks* (`arXiv:2603.03201v2`, Section 3.1 and Appendix 5.2).

## Main declarations

* `saliencyStep_eq_self_iff`, `saliencyFixed_bounds`,
  `exists_saliencyStep_fixed_gt_one_iff`, `saliencyStep_eq_self_gt_one_iff`:
  characterization of fixed points `Z > 1`, the critical gain threshold `κ = 4`, and the two
  fixed-point branches `Z_- ≤ Z_+`.
* `saliencyStep_sub_self_factor`, `saliencyStep_four_sub_self`,
  `saliencyStep_strictMonoOn`: factorization of the increment `F_κ(Z) - Z` and strict
  monotonicity of `F_κ` on `(0, ∞)`.
* `saliencyStep_lt_self_of_lt_fixedMinus`, `self_lt_saliencyStep_of_between`,
  `saliencyStep_lt_self_of_fixedPlus_lt`, `saliencyStep_four_lt_self_of_ne`,
  `saliencyStep_lt_self_of_lt_four`: complete sign analysis across `κ > 4`, `κ = 4`, and
  `0 < κ < 4`.
* `saliencyOrbit_strictMono_tendsto_of_between`, `saliencyOrbit_eq_of_eq_fixedPlus`,
  `saliencyOrbit_strictAnti_tendsto_of_fixedPlus_lt`, `saliencyOrbit_tendsto_fixedPlus`:
  monotone convergence to `Z_+` whenever `κ ≥ 4` and `Z₀ > Z_-`, with asymptotic escape
  period `τ_z * Real.log (saliencyFixedPlus κ)`.
* `saliencyOrbit_collapse_of_lt_four`, `saliencyOrbit_collapse_of_lt_fixedMinus`,
  `not_tendsto_one_of_lt_fixedMinus`: finite-time collapse to `≤ 1` whenever `0 < κ < 4` or
  `1 < Z₀ < Z_-`, clarifying that trajectories reach `≤ 1` in finite time rather than
  converging asymptotically to `1`.

## Source correspondence

* Source file (`arXiv:2603.03201`):
  `A_dynamical_theory_of_sequential_retrieval_in_input-driven_Hopfield_networks.tex`
  (Section 3.1, and Appendix 5.2).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_03201

/-! ### 1. Fixed Points, Factorization, and Critical Threshold -/

section FixedPoints

/-- Value of the discrete saliency map at the stability threshold `Z = 1`. -/
theorem saliencyStep_one (κ : ℝ) : saliencyStep κ 1 = 0 := by
  simp [saliencyStep_apply]

/-- Fixed-point characterization of `saliencyStep κ` away from `Z = 0`. -/
theorem saliencyStep_eq_self_iff {κ Z : ℝ} (hZ : Z ≠ 0) :
    saliencyStep κ Z = Z ↔ Z ^ 2 - κ * Z + κ = 0 := by
  rw [saliencyStep_apply]
  have h1 : κ * (1 - 1 / Z) = Z ↔ κ * (Z - 1) = Z * Z := by
    constructor
    · intro h
      have hmul := congrArg (· * Z) h
      field_simp [hZ] at hmul
      linarith
    · intro h
      field_simp [hZ]
      linarith
  rw [h1]
  constructor <;> intro h <;> linarith

/-- Rational identity for the increment `saliencyStep κ Z - Z`. -/
theorem saliencyStep_sub_self_eq {κ Z : ℝ} (hZ : Z ≠ 0) :
    saliencyStep κ Z - Z = -(Z ^ 2 - κ * Z + κ) / Z := by
  rw [saliencyStep_apply]; field_simp [hZ]; ring

/-- At the critical gain `κ = 4`, the lower fixed-point branch equals `2`. -/
theorem saliencyFixedMinus_four : saliencyFixedMinus 4 = 2 := by
  rw [saliencyFixedMinus_apply]; norm_num

/-- At the critical gain `κ = 4`, the upper fixed-point branch equals `2`. -/
theorem saliencyFixedPlus_four : saliencyFixedPlus 4 = 2 := by
  rw [saliencyFixedPlus_apply]; norm_num

/-- For `4 ≤ κ`, the lower fixed point satisfies `1 < Z_-`. -/
theorem one_lt_saliencyFixedMinus {κ : ℝ} (hκ : 4 ≤ κ) :
    1 < saliencyFixedMinus κ := by
  rw [saliencyFixedMinus_apply]
  have hsqrt : Real.sqrt (κ ^ 2 - 4 * κ) < κ - 2 := by rw [Real.sqrt_lt' (by linarith)]; linarith
  linarith

/-- Lower fixed-point branch never exceeds upper branch: `Z_- ≤ Z_+`. -/
theorem saliencyFixedMinus_le_saliencyFixedPlus (κ : ℝ) :
    saliencyFixedMinus κ ≤ saliencyFixedPlus κ := by
  rw [saliencyFixedMinus_apply, saliencyFixedPlus_apply]
  linarith [Real.sqrt_nonneg (κ ^ 2 - 4 * κ)]

/-- For strictly supercritical gain `4 < κ`, the two fixed points are distinct: `Z_- < Z_+`. -/
theorem saliencyFixedMinus_lt_saliencyFixedPlus {κ : ℝ} (hκ : 4 < κ) :
    saliencyFixedMinus κ < saliencyFixedPlus κ := by
  rw [saliencyFixedMinus_apply, saliencyFixedPlus_apply]
  have hsqrt : 0 < Real.sqrt (κ ^ 2 - 4 * κ) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

/-- Sum of the two fixed-point branches: `Z_- + Z_+ = κ`. -/
theorem saliencyFixedMinus_add_saliencyFixedPlus (κ : ℝ) :
    saliencyFixedMinus κ + saliencyFixedPlus κ = κ := by
  rw [saliencyFixedMinus_apply, saliencyFixedPlus_apply]; ring

/-- Product of the two fixed-point branches for `4 ≤ κ`: `Z_- * Z_+ = κ`. -/
theorem saliencyFixedMinus_mul_saliencyFixedPlus {κ : ℝ} (hκ : 4 ≤ κ) :
    saliencyFixedMinus κ * saliencyFixedPlus κ = κ := by
  rw [saliencyFixedMinus_apply, saliencyFixedPlus_apply]
  have hsq : Real.sqrt (κ ^ 2 - 4 * κ) ^ 2 = κ ^ 2 - 4 * κ := Real.sq_sqrt (by nlinarith)
  linarith [show ((κ - Real.sqrt (κ ^ 2 - 4 * κ)) / 2) *
      ((κ + Real.sqrt (κ ^ 2 - 4 * κ)) / 2) =
      (κ ^ 2 - Real.sqrt (κ ^ 2 - 4 * κ) ^ 2) / 4 by ring]

private theorem quad_eq_factor {κ Z : ℝ} (hκ : 4 ≤ κ) :
    Z ^ 2 - κ * Z + κ = (Z - saliencyFixedMinus κ) * (Z - saliencyFixedPlus κ) := by
  have hsum := saliencyFixedMinus_add_saliencyFixedPlus κ
  have hmul := saliencyFixedMinus_mul_saliencyFixedPlus hκ
  calc Z ^ 2 - κ * Z + κ
      = Z ^ 2 - (saliencyFixedMinus κ + saliencyFixedPlus κ) * Z +
          saliencyFixedMinus κ * saliencyFixedPlus κ := by rw [hsum, hmul]
    _ = (Z - saliencyFixedMinus κ) * (Z - saliencyFixedPlus κ) := by ring

/-- For `4 ≤ κ`, `Z_-` is a fixed point of `saliencyStep κ`. -/
theorem saliencyStep_saliencyFixedMinus {κ : ℝ} (hκ : 4 ≤ κ) :
    saliencyStep κ (saliencyFixedMinus κ) = saliencyFixedMinus κ := by
  have hgt := one_lt_saliencyFixedMinus hκ
  rw [saliencyStep_eq_self_iff (by linarith), quad_eq_factor hκ]; simp

/-- For `4 ≤ κ`, `Z_+` is a fixed point of `saliencyStep κ`. -/
theorem saliencyStep_saliencyFixedPlus {κ : ℝ} (hκ : 4 ≤ κ) :
    saliencyStep κ (saliencyFixedPlus κ) = saliencyFixedPlus κ := by
  have hgt : 1 < saliencyFixedPlus κ :=
    lt_of_lt_of_le (one_lt_saliencyFixedMinus hκ) (saliencyFixedMinus_le_saliencyFixedPlus κ)
  rw [saliencyStep_eq_self_iff (by linarith), quad_eq_factor hκ]; simp

/-- Summary of fixed-point bounds, Vieta identities, and fixed-point equations for `4 ≤ κ`. -/
theorem saliencyFixed_bounds {κ : ℝ} (hκ : 4 ≤ κ) :
    1 < saliencyFixedMinus κ ∧
      saliencyFixedMinus κ ≤ saliencyFixedPlus κ ∧
      (4 < κ → saliencyFixedMinus κ < saliencyFixedPlus κ) ∧
      (κ = 4 → saliencyFixedMinus 4 = 2 ∧ saliencyFixedPlus 4 = 2) ∧
      saliencyFixedMinus κ + saliencyFixedPlus κ = κ ∧
      saliencyFixedMinus κ * saliencyFixedPlus κ = κ ∧
      saliencyStep κ (saliencyFixedMinus κ) = saliencyFixedMinus κ ∧
      saliencyStep κ (saliencyFixedPlus κ) = saliencyFixedPlus κ :=
  ⟨one_lt_saliencyFixedMinus hκ, saliencyFixedMinus_le_saliencyFixedPlus κ,
    saliencyFixedMinus_lt_saliencyFixedPlus,
    fun _ ↦ ⟨saliencyFixedMinus_four, saliencyFixedPlus_four⟩,
    saliencyFixedMinus_add_saliencyFixedPlus κ, saliencyFixedMinus_mul_saliencyFixedPlus hκ,
    saliencyStep_saliencyFixedMinus hκ, saliencyStep_saliencyFixedPlus hκ⟩

/-- Critical threshold `κ_critical = 4`: fixed points `Z > 1` exist iff `4 ≤ κ`. -/
theorem exists_saliencyStep_fixed_gt_one_iff {κ : ℝ} (_hκ : 0 < κ) :
    (∃ Z > 1, saliencyStep κ Z = Z) ↔ 4 ≤ κ := by
  constructor
  · rintro ⟨Z, hZ, hfix⟩
    rw [saliencyStep_eq_self_iff (by linarith)] at hfix
    have hprod : (κ - 4) * (Z - 1) = (Z - 2) ^ 2 := by linarith
    have hnn : 0 ≤ (κ - 4) * (Z - 1) := hprod ▸ sq_nonneg (Z - 2)
    have hpos : 0 < Z - 1 := by linarith
    nlinarith
  · intro hκ4
    exact ⟨saliencyFixedPlus κ, lt_of_lt_of_le (one_lt_saliencyFixedMinus hκ4)
      (saliencyFixedMinus_le_saliencyFixedPlus κ), saliencyStep_saliencyFixedPlus hκ4⟩

/-- For subcritical gains `0 < κ < 4`, there is no fixed point in `(1, ∞)`. -/
theorem not_exists_saliencyStep_fixed_gt_one {κ : ℝ} (hκ₀ : 0 < κ) (hκ₄ : κ < 4) :
    ¬ ∃ Z > 1, saliencyStep κ Z = Z := by
  rw [exists_saliencyStep_fixed_gt_one_iff hκ₀]; linarith

/-- For `4 ≤ κ`, the only fixed points in `(1, ∞)` are `Z_-` and `Z_+`. -/
theorem saliencyStep_eq_self_gt_one_iff {κ Z : ℝ} (hκ : 4 ≤ κ) (hZ : 1 < Z) :
    saliencyStep κ Z = Z ↔ Z = saliencyFixedMinus κ ∨ Z = saliencyFixedPlus κ := by
  rw [saliencyStep_eq_self_iff (by linarith), quad_eq_factor hκ, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

/-- Increment factorization `F_κ(Z) - Z = -(Z - Z_-)(Z - Z_+) / Z` for `4 ≤ κ` and `Z ≠ 0`. -/
theorem saliencyStep_sub_self_factor {κ Z : ℝ} (hκ : 4 ≤ κ) (hZ : Z ≠ 0) :
    saliencyStep κ Z - Z =
      -((Z - saliencyFixedMinus κ) * (Z - saliencyFixedPlus κ)) / Z := by
  rw [saliencyStep_sub_self_eq hZ, quad_eq_factor hκ]

/-- Critical increment formula `F_4(Z) - Z = -(Z - 2)^2 / Z` for `Z ≠ 0`. -/
theorem saliencyStep_four_sub_self {Z : ℝ} (hZ : Z ≠ 0) :
    saliencyStep 4 Z - Z = -((Z - 2) ^ 2) / Z := by
  rw [saliencyStep_sub_self_eq hZ]; ring_nf

end FixedPoints

/-! ### 2. Monotonicity and Increment Sign Analysis -/

section SignAndMonotonicity

/-- For `0 < κ`, `saliencyStep κ` is strictly increasing on `(0, ∞)`. -/
theorem saliencyStep_strictMonoOn {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (saliencyStep κ) (Set.Ioi 0) := by
  intro x hx y _ hxy
  simp only [Set.mem_Ioi] at hx
  simp only [saliencyStep_apply]
  have hdiv : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx hxy
  exact mul_lt_mul_of_pos_left (by linarith) hκ

/-- For `4 ≤ κ`, `F_κ(Z) < Z` whenever `0 < Z < Z_-`. -/
theorem saliencyStep_lt_self_of_pos_lt_fixedMinus {κ Z : ℝ} (hκ : 4 ≤ κ)
    (hZ₀ : 0 < Z) (hZ : Z < saliencyFixedMinus κ) : saliencyStep κ Z < Z := by
  have hsub := saliencyStep_sub_self_factor hκ (ne_of_gt hZ₀)
  have hle := saliencyFixedMinus_le_saliencyFixedPlus κ
  have hprod : 0 < (Z - saliencyFixedMinus κ) * (Z - saliencyFixedPlus κ) :=
    mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hneg : -((Z - saliencyFixedMinus κ) * (Z - saliencyFixedPlus κ)) / Z < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hprod) hZ₀
  linarith

/-- For `4 < κ` and `1 < Z < Z_-`, the increment is negative: `F_κ(Z) < Z`. -/
theorem saliencyStep_lt_self_of_lt_fixedMinus {κ Z : ℝ} (hκ : 4 < κ)
    (hZ₁ : 1 < Z) (hZ : Z < saliencyFixedMinus κ) : saliencyStep κ Z < Z :=
  saliencyStep_lt_self_of_pos_lt_fixedMinus (le_of_lt hκ) (by linarith) hZ

/-- For `4 < κ` and `Z_- < Z < Z_+`, the iterate strictly increases while staying below `Z_+`. -/
theorem self_lt_saliencyStep_of_between {κ Z : ℝ} (hκ : 4 < κ)
    (hZ₁ : saliencyFixedMinus κ < Z) (hZ₂ : Z < saliencyFixedPlus κ) :
    Z < saliencyStep κ Z ∧ saliencyStep κ Z < saliencyFixedPlus κ := by
  have hZ₀ : 0 < Z := by linarith [one_lt_saliencyFixedMinus (le_of_lt hκ)]
  have hsub := saliencyStep_sub_self_factor (le_of_lt hκ) (ne_of_gt hZ₀)
  have hprod : (Z - saliencyFixedMinus κ) * (Z - saliencyFixedPlus κ) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hinc : 0 < -((Z - saliencyFixedMinus κ) * (Z - saliencyFixedPlus κ)) / Z :=
    div_pos (neg_pos.mpr hprod) hZ₀
  have hZp : 0 < saliencyFixedPlus κ := by
    linarith [one_lt_saliencyFixedMinus (le_of_lt hκ), saliencyFixedMinus_le_saliencyFixedPlus κ]
  have hupper : saliencyStep κ Z < saliencyFixedPlus κ := by
    have hlt := saliencyStep_strictMonoOn (by linarith : 0 < κ) hZ₀ hZp hZ₂
    rwa [saliencyStep_saliencyFixedPlus (le_of_lt hκ)] at hlt
  exact ⟨by linarith, hupper⟩

/-- For `4 ≤ κ` and `Z_+ < Z`, the iterate strictly decreases while remaining above `Z_+`. -/
theorem saliencyStep_lt_self_of_fixedPlus_lt_of_le {κ Z : ℝ} (hκ : 4 ≤ κ)
    (hZ : saliencyFixedPlus κ < Z) :
    saliencyFixedPlus κ < saliencyStep κ Z ∧ saliencyStep κ Z < Z := by
  have hZp : 0 < saliencyFixedPlus κ := by
    linarith [one_lt_saliencyFixedMinus hκ, saliencyFixedMinus_le_saliencyFixedPlus κ]
  have hZ₀ : 0 < Z := lt_trans hZp hZ
  have hlower : saliencyFixedPlus κ < saliencyStep κ Z := by
    have hlt := saliencyStep_strictMonoOn (by linarith : 0 < κ) hZp hZ₀ hZ
    rwa [saliencyStep_saliencyFixedPlus hκ] at hlt
  have hsub := saliencyStep_sub_self_factor hκ (ne_of_gt hZ₀)
  have hprod : 0 < (Z - saliencyFixedMinus κ) * (Z - saliencyFixedPlus κ) :=
    mul_pos (by linarith [saliencyFixedMinus_le_saliencyFixedPlus κ]) (by linarith)
  have hneg : -((Z - saliencyFixedMinus κ) * (Z - saliencyFixedPlus κ)) / Z < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hprod) hZ₀
  exact ⟨hlower, by linarith⟩

/-- For `4 < κ` and `Z_+ < Z`, we have `Z_+ < F_κ(Z) < Z`. -/
theorem saliencyStep_lt_self_of_fixedPlus_lt {κ Z : ℝ} (hκ : 4 < κ)
    (hZ : saliencyFixedPlus κ < Z) :
    saliencyFixedPlus κ < saliencyStep κ Z ∧ saliencyStep κ Z < Z :=
  saliencyStep_lt_self_of_fixedPlus_lt_of_le (le_of_lt hκ) hZ

/-- At the critical gain `κ = 4`, `F_4(Z) < Z` for every `Z > 0` with `Z ≠ 2`. -/
theorem saliencyStep_four_lt_self_of_ne {Z : ℝ} (hZ : 0 < Z) (hne : Z ≠ 2) :
    saliencyStep 4 Z < Z := by
  have hsub := saliencyStep_four_sub_self (ne_of_gt hZ)
  have hsq : 0 < (Z - 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hneg : -((Z - 2) ^ 2) / Z < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hsq) hZ
  linarith

/-- At `κ = 4`, for `2 < Z`, we have `2 < F_4(Z) < Z`. -/
theorem saliencyStep_four_between_of_two_lt {Z : ℝ} (hZ : 2 < Z) :
    2 < saliencyStep 4 Z ∧ saliencyStep 4 Z < Z := by
  have h := saliencyStep_lt_self_of_fixedPlus_lt_of_le (le_refl 4)
    (by rw [saliencyFixedPlus_four]; exact hZ)
  rwa [saliencyFixedPlus_four] at h

/-- For subcritical gains `0 < κ < 4`, `F_κ(Z) < Z` for all `Z > 0`. -/
theorem saliencyStep_lt_self_of_lt_four {κ Z : ℝ} (hκ₀ : 0 < κ) (hκ₄ : κ < 4)
    (hZ : 0 < Z) : saliencyStep κ Z < Z := by
  have hsub := saliencyStep_sub_self_eq (κ := κ) (ne_of_gt hZ)
  have hquad : 0 < Z ^ 2 - κ * Z + κ := by
    have hcomp : Z ^ 2 - κ * Z + κ = (Z - κ / 2) ^ 2 + κ * (4 - κ) / 4 := by ring
    have hterm : 0 < κ * (4 - κ) / 4 := div_pos (mul_pos hκ₀ (by linarith)) (by norm_num)
    linarith [sq_nonneg (Z - κ / 2)]
  have hneg : -(Z ^ 2 - κ * Z + κ) / Z < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hquad) hZ
  linarith

/-- For `κ > 0` and `1 < Z`, the next iterate is strictly positive. -/
theorem saliencyStep_pos_of_one_lt {κ Z : ℝ} (hκ : 0 < κ) (hZ : 1 < Z) :
    0 < saliencyStep κ Z := by
  rw [saliencyStep_apply]
  exact mul_pos hκ (by linarith [(div_lt_one (by linarith)).mpr hZ])

/-- Once an iterate drops into `(0, 1]`, the following step is nonpositive. -/
theorem saliencyStep_nonpos_of_pos_le_one {κ Z : ℝ} (hκ : 0 < κ) (hZ₀ : 0 < Z)
    (hZ₁ : Z ≤ 1) : saliencyStep κ Z ≤ 0 := by
  rw [saliencyStep_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hκ) (by linarith [(one_le_div hZ₀).mpr hZ₁])

end SignAndMonotonicity

/-! ### 3. Sustained Sequential Transitions and Asymptotic Escape Period -/

section Convergence

private theorem saliencyStep_continuousAt {κ Z : ℝ} (hZ : Z ≠ 0) :
    ContinuousAt (saliencyStep κ) Z := by
  rw [saliencyStep_def]
  exact continuousAt_const.mul
    (continuousAt_const.sub (continuousAt_const.div₀ continuousAt_id hZ))

private theorem saliencyOrbit_limit_fixed {κ Z₀ L : ℝ} (hL : L ≠ 0)
    (htend : Filter.Tendsto (saliencyOrbit κ Z₀) Filter.atTop (nhds L)) :
    saliencyStep κ L = L := by
  have hstep := (saliencyStep_continuousAt (κ := κ) hL).tendsto.comp htend
  have hshift : Filter.Tendsto (fun t ↦ saliencyStep κ (saliencyOrbit κ Z₀ t))
      Filter.atTop (nhds L) := by
    simpa [saliencyOrbit_succ] using (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  exact tendsto_nhds_unique hstep hshift

/-- For `4 < κ` and `Z_- < Z₀ < Z_+`, the orbit stays trapped in `(Z_-, Z_+)` and increases
strictly to `Z_+`. -/
theorem saliencyOrbit_strictMono_tendsto_of_between {κ Z₀ : ℝ} (hκ : 4 < κ)
    (hZ₁ : saliencyFixedMinus κ < Z₀) (hZ₂ : Z₀ < saliencyFixedPlus κ) :
    StrictMono (saliencyOrbit κ Z₀) ∧
      (∀ t, saliencyFixedMinus κ < saliencyOrbit κ Z₀ t ∧
        saliencyOrbit κ Z₀ t < saliencyFixedPlus κ) ∧
      Filter.Tendsto (saliencyOrbit κ Z₀) Filter.atTop (nhds (saliencyFixedPlus κ)) := by
  have htrap : ∀ t, saliencyFixedMinus κ < saliencyOrbit κ Z₀ t ∧
      saliencyOrbit κ Z₀ t < saliencyFixedPlus κ := by
    intro t
    induction t with
    | zero => rw [saliencyOrbit_zero]; exact ⟨hZ₁, hZ₂⟩
    | succ t ih =>
      have hbet := self_lt_saliencyStep_of_between hκ ih.1 ih.2
      rw [saliencyOrbit_succ]
      exact ⟨lt_trans ih.1 hbet.1, hbet.2⟩
  have hmono : StrictMono (saliencyOrbit κ Z₀) := strictMono_nat_of_lt_succ fun t ↦ by
    rw [saliencyOrbit_succ]; exact (self_lt_saliencyStep_of_between hκ (htrap t).1 (htrap t).2).1
  have hbdd : BddAbove (Set.range (saliencyOrbit κ Z₀)) :=
    ⟨saliencyFixedPlus κ, by rintro _ ⟨t, rfl⟩; exact le_of_lt (htrap t).2⟩
  have hlim := tendsto_atTop_ciSup hmono.monotone hbdd
  have hL_gt : saliencyFixedMinus κ < ⨆ t, saliencyOrbit κ Z₀ t :=
    lt_of_lt_of_le hZ₁ (by simpa using le_ciSup hbdd 0)
  have hL_gt_one : 1 < ⨆ t, saliencyOrbit κ Z₀ t :=
    lt_trans (one_lt_saliencyFixedMinus (le_of_lt hκ)) hL_gt
  have hfix := saliencyOrbit_limit_fixed (by linarith) hlim
  rw [saliencyStep_eq_self_gt_one_iff (le_of_lt hκ) hL_gt_one] at hfix
  have hLeq : (⨆ t, saliencyOrbit κ Z₀ t) = saliencyFixedPlus κ :=
    hfix.resolve_left (by linarith)
  rw [hLeq] at hlim
  exact ⟨hmono, htrap, hlim⟩

/-- Starting at the upper fixed point `Z₀ = Z_+`, the orbit is constant for all `t`. -/
theorem saliencyOrbit_eq_of_eq_fixedPlus {κ Z₀ : ℝ} (hκ : 4 ≤ κ)
    (hZ₀ : Z₀ = saliencyFixedPlus κ) :
    ∀ t, saliencyOrbit κ Z₀ t = saliencyFixedPlus κ := by
  intro t
  induction t with
  | zero => simp [hZ₀]
  | succ t ih => rw [saliencyOrbit_succ, ih, saliencyStep_saliencyFixedPlus hκ]

/-- For `4 ≤ κ` and `Z_+ < Z₀`, the orbit stays above `Z_+` and decreases strictly to `Z_+`. -/
theorem saliencyOrbit_strictAnti_tendsto_of_fixedPlus_lt {κ Z₀ : ℝ} (hκ : 4 ≤ κ)
    (hZ₀ : saliencyFixedPlus κ < Z₀) :
    StrictAnti (saliencyOrbit κ Z₀) ∧
      (∀ t, saliencyFixedPlus κ < saliencyOrbit κ Z₀ t) ∧
      Filter.Tendsto (saliencyOrbit κ Z₀) Filter.atTop (nhds (saliencyFixedPlus κ)) := by
  have habove : ∀ t, saliencyFixedPlus κ < saliencyOrbit κ Z₀ t := by
    intro t
    induction t with
    | zero => rw [saliencyOrbit_zero]; exact hZ₀
    | succ t ih =>
      rw [saliencyOrbit_succ]; exact (saliencyStep_lt_self_of_fixedPlus_lt_of_le hκ ih).1
  have hanti : StrictAnti (saliencyOrbit κ Z₀) := strictAnti_nat_of_succ_lt fun t ↦ by
    rw [saliencyOrbit_succ]; exact (saliencyStep_lt_self_of_fixedPlus_lt_of_le hκ (habove t)).2
  have hbdd : BddBelow (Set.range (saliencyOrbit κ Z₀)) :=
    ⟨saliencyFixedPlus κ, by rintro _ ⟨t, rfl⟩; exact le_of_lt (habove t)⟩
  have hlim := tendsto_atTop_ciInf hanti.antitone hbdd
  have hL_ge : saliencyFixedPlus κ ≤ ⨅ t, saliencyOrbit κ Z₀ t :=
    le_ciInf fun t ↦ le_of_lt (habove t)
  have hL_gt_one : 1 < ⨅ t, saliencyOrbit κ Z₀ t := by
    linarith [one_lt_saliencyFixedMinus hκ, saliencyFixedMinus_le_saliencyFixedPlus κ]
  have hfix := saliencyOrbit_limit_fixed (by linarith) hlim
  rw [saliencyStep_eq_self_gt_one_iff hκ hL_gt_one] at hfix
  have hLeq : (⨅ t, saliencyOrbit κ Z₀ t) = saliencyFixedPlus κ := by
    rcases hfix with h | h
    · rw [h] at hL_ge; linarith [saliencyFixedMinus_le_saliencyFixedPlus κ]
    · exact h
  rw [hLeq] at hlim
  exact ⟨hanti, habove, hlim⟩

/-- Unified sustained-transition theorem: for `4 ≤ κ` and `Z_- < Z₀`, every iterate remains in
`(1, ∞)`, the orbit converges to `Z_+`, and the escape times converge to `τ_z * log Z_+`. -/
theorem saliencyOrbit_tendsto_fixedPlus {κ Z₀ : ℝ} (τ_z : ℝ) (hκ : 4 ≤ κ)
    (hZ₀ : saliencyFixedMinus κ < Z₀) :
    (∀ t, 1 < saliencyOrbit κ Z₀ t) ∧
      Filter.Tendsto (saliencyOrbit κ Z₀) Filter.atTop (nhds (saliencyFixedPlus κ)) ∧
      Filter.Tendsto (fun t ↦ τ_z * Real.log (saliencyOrbit κ Z₀ t)) Filter.atTop
        (nhds (τ_z * Real.log (saliencyFixedPlus κ))) := by
  have h1p : 1 < saliencyFixedPlus κ :=
    lt_of_lt_of_le (one_lt_saliencyFixedMinus hκ) (saliencyFixedMinus_le_saliencyFixedPlus κ)
  have hbase : (∀ t, 1 < saliencyOrbit κ Z₀ t) ∧
      Filter.Tendsto (saliencyOrbit κ Z₀) Filter.atTop (nhds (saliencyFixedPlus κ)) := by
    rcases lt_trichotomy Z₀ (saliencyFixedPlus κ) with hlt | heq | hgt
    · have hκ4 : 4 < κ := lt_of_le_of_ne hκ fun h ↦ by
        subst h; rw [saliencyFixedMinus_four] at hZ₀; rw [saliencyFixedPlus_four] at hlt; linarith
      obtain ⟨_, htrap, hlim⟩ := saliencyOrbit_strictMono_tendsto_of_between hκ4 hZ₀ hlt
      exact ⟨fun t ↦ lt_trans (one_lt_saliencyFixedMinus hκ) (htrap t).1, hlim⟩
    · have hfun : saliencyOrbit κ Z₀ = fun _ ↦ saliencyFixedPlus κ :=
        funext (saliencyOrbit_eq_of_eq_fixedPlus hκ heq)
      rw [hfun]; exact ⟨fun _ ↦ h1p, tendsto_const_nhds⟩
    · obtain ⟨_, habove, hlim⟩ := saliencyOrbit_strictAnti_tendsto_of_fixedPlus_lt hκ hgt
      exact ⟨fun t ↦ lt_trans h1p (habove t), hlim⟩
  exact ⟨hbase.1, hbase.2, (hbase.2.log (by linarith)).const_mul τ_z⟩

/-- Normalized (`τ_z = 1`) asymptotic escape period `T_escape^∞ = log Z_+`. -/
theorem saliencyOrbit_tendsto_log_fixedPlus {κ Z₀ : ℝ} (hκ : 4 ≤ κ)
    (hZ₀ : saliencyFixedMinus κ < Z₀) :
    Filter.Tendsto (fun t ↦ Real.log (saliencyOrbit κ Z₀ t)) Filter.atTop
      (nhds (Real.log (saliencyFixedPlus κ))) := by
  simpa using (saliencyOrbit_tendsto_fixedPlus (1 : ℝ) hκ hZ₀).2.2

end Convergence

/-! ### 4. Finite-Time Collapse Regimes and Asymptotic Behavior Clarification -/

section Collapse

private theorem collapse_of_step_and_no_fixed {κ Z₀ : ℝ} (hZ₀ : 1 < Z₀)
    (hstep : ∀ t, (∀ s ≤ t, 1 < saliencyOrbit κ Z₀ s) →
      saliencyOrbit κ Z₀ (t + 1) < saliencyOrbit κ Z₀ t)
    (hnofix : ∀ L, 1 < L → L ≤ Z₀ → saliencyStep κ L ≠ L) :
    ∃ T ≥ 1, saliencyOrbit κ Z₀ T ≤ 1 ∧
      ∀ t < T, 1 < saliencyOrbit κ Z₀ t ∧
        saliencyOrbit κ Z₀ (t + 1) < saliencyOrbit κ Z₀ t := by
  classical
  have hex : ∃ t, saliencyOrbit κ Z₀ t ≤ 1 := by
    by_contra hnone
    have hgt : ∀ t, 1 < saliencyOrbit κ Z₀ t := fun t ↦ lt_of_not_ge fun hle ↦ hnone ⟨t, hle⟩
    have hanti : StrictAnti (saliencyOrbit κ Z₀) :=
      strictAnti_nat_of_succ_lt fun t ↦ hstep t fun s _ ↦ hgt s
    have hbdd : BddBelow (Set.range (saliencyOrbit κ Z₀)) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; exact le_of_lt (hgt t)⟩
    have hlim := tendsto_atTop_ciInf hanti.antitone hbdd
    have hL_ge : 1 ≤ ⨅ t, saliencyOrbit κ Z₀ t := le_ciInf fun t ↦ le_of_lt (hgt t)
    have hL_le : (⨅ t, saliencyOrbit κ Z₀ t) ≤ Z₀ := by simpa using ciInf_le hbdd 0
    have hfix := saliencyOrbit_limit_fixed (by linarith) hlim
    rcases eq_or_lt_of_le hL_ge with h1 | hgt1
    · rw [← h1, saliencyStep_one] at hfix; linarith
    · exact hnofix _ hgt1 hL_le hfix
  let T := Nat.find hex
  have hT_spec : saliencyOrbit κ Z₀ T ≤ 1 := Nat.find_spec hex
  have hT_ne : T ≠ 0 := by
    intro h0
    have h0' : saliencyOrbit κ Z₀ 0 ≤ 1 := h0 ▸ hT_spec
    simp only [saliencyOrbit_zero] at h0'
    linarith
  refine ⟨T, Nat.one_le_iff_ne_zero.mpr hT_ne, hT_spec, fun t ht ↦ ?_⟩
  have hgt : ∀ s ≤ t, 1 < saliencyOrbit κ Z₀ s := fun s hs ↦
    lt_of_not_ge (Nat.find_min hex (lt_of_le_of_lt hs ht))
  exact ⟨hgt t le_rfl, hstep t hgt⟩

/-- For subcritical gains `0 < κ < 4` and `1 < Z₀`, the orbit strictly decreases and drops to
`≤ 1` in finite time `T ≥ 1`. -/
theorem saliencyOrbit_collapse_of_lt_four {κ Z₀ : ℝ} (hκ₀ : 0 < κ) (hκ₄ : κ < 4)
    (hZ₀ : 1 < Z₀) :
    ∃ T ≥ 1, saliencyOrbit κ Z₀ T ≤ 1 ∧
      ∀ t < T, 1 < saliencyOrbit κ Z₀ t ∧
        saliencyOrbit κ Z₀ (t + 1) < saliencyOrbit κ Z₀ t := by
  refine collapse_of_step_and_no_fixed hZ₀ (fun t hgt ↦ ?_) (fun L hL _ hfix ↦ ?_)
  · rw [saliencyOrbit_succ]
    exact saliencyStep_lt_self_of_lt_four hκ₀ hκ₄ (by linarith [hgt t le_rfl])
  · exact not_exists_saliencyStep_fixed_gt_one hκ₀ hκ₄ ⟨L, hL, hfix⟩

/-- For `4 ≤ κ` and `1 < Z₀ < Z_-`, the orbit strictly decreases and drops to `≤ 1` in finite
time `T ≥ 1`. -/
theorem saliencyOrbit_collapse_of_lt_fixedMinus {κ Z₀ : ℝ} (hκ : 4 ≤ κ) (hZ₁ : 1 < Z₀)
    (hZ₂ : Z₀ < saliencyFixedMinus κ) :
    ∃ T ≥ 1, saliencyOrbit κ Z₀ T ≤ 1 ∧
      ∀ t < T, 1 < saliencyOrbit κ Z₀ t ∧
        saliencyOrbit κ Z₀ (t + 1) < saliencyOrbit κ Z₀ t := by
  refine collapse_of_step_and_no_fixed hZ₁ (fun t hgt ↦ ?_) (fun L hL hLZ hfix ↦ ?_)
  · have hbelow : ∀ s ≤ t, saliencyOrbit κ Z₀ s < saliencyFixedMinus κ := by
      intro s hs
      induction s with
      | zero => rw [saliencyOrbit_zero]; exact hZ₂
      | succ s ih =>
        have hlt := ih (Nat.le_of_succ_le hs)
        rw [saliencyOrbit_succ]
        exact lt_trans (saliencyStep_lt_self_of_pos_lt_fixedMinus hκ
          (by linarith [hgt s (Nat.le_of_succ_le hs)]) hlt) hlt
    rw [saliencyOrbit_succ]
    exact saliencyStep_lt_self_of_pos_lt_fixedMinus hκ
      (by linarith [hgt t le_rfl]) (hbelow t le_rfl)
  · rw [saliencyStep_eq_self_gt_one_iff hκ hL] at hfix
    have hmp := saliencyFixedMinus_le_saliencyFixedPlus κ
    rcases hfix with h | h <;> linarith

private theorem not_tendsto_one_of_collapse {κ Z₀ : ℝ}
    (hcol : ∃ T ≥ 1, saliencyOrbit κ Z₀ T ≤ 1 ∧
      ∀ t < T, 1 < saliencyOrbit κ Z₀ t ∧
        saliencyOrbit κ Z₀ (t + 1) < saliencyOrbit κ Z₀ t) :
    ¬ (∀ t, 1 < saliencyOrbit κ Z₀ t) ∧
      ¬ Filter.Tendsto (saliencyOrbit κ Z₀) Filter.atTop (nhds 1) := by
  refine ⟨fun hall ↦ ?_, fun htend ↦ ?_⟩
  · obtain ⟨T, _, hT, _⟩ := hcol; linarith [hall T]
  · have hfix := saliencyOrbit_limit_fixed one_ne_zero htend
    rw [saliencyStep_one] at hfix; linarith

/-- For subcritical gains `0 < κ < 4` and `1 < Z₀`, the orbit neither stays above `1` nor
converges to `1`. -/
theorem not_tendsto_one_of_lt_four {κ Z₀ : ℝ} (hκ₀ : 0 < κ) (hκ₄ : κ < 4) (hZ₀ : 1 < Z₀) :
    ¬ (∀ t, 1 < saliencyOrbit κ Z₀ t) ∧
      ¬ Filter.Tendsto (saliencyOrbit κ Z₀) Filter.atTop (nhds 1) :=
  not_tendsto_one_of_collapse (saliencyOrbit_collapse_of_lt_four hκ₀ hκ₄ hZ₀)

/-- Clarification for the collapse branch `1 < Z₀ < Z_-` when `4 ≤ κ`: the orbit neither
remains strictly above `1` nor converges asymptotically to `1` (instead it reaches `≤ 1` in
finite time). -/
theorem not_tendsto_one_of_lt_fixedMinus {κ Z₀ : ℝ} (hκ : 4 ≤ κ) (hZ₁ : 1 < Z₀)
    (hZ₂ : Z₀ < saliencyFixedMinus κ) :
    ¬ (∀ t, 1 < saliencyOrbit κ Z₀ t) ∧
      ¬ Filter.Tendsto (saliencyOrbit κ Z₀) Filter.atTop (nhds 1) :=
  not_tendsto_one_of_collapse (saliencyOrbit_collapse_of_lt_fixedMinus hκ hZ₁ hZ₂)

end Collapse

/-! ### 5. Concrete Regime Witnesses -/

section Witnesses

/-- Subcritical witness (`κ = 3`, `Z₀ = 2`): reaches `1` at `T = 2` and `0` at step `3`. -/
theorem subcritical_witness_three_two :
    saliencyOrbit 3 2 1 = 3 / 2 ∧
      saliencyOrbit 3 2 2 = 1 ∧
      saliencyOrbit 3 2 3 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [saliencyOrbit_succ, saliencyStep_apply] <;> norm_num

/-- Critical supercritical witness (`κ = 4`, `Z₀ = 3`): decreases strictly to `Z_+ = 2`. -/
theorem critical_witness_four_three :
    StrictAnti (saliencyOrbit 4 3) ∧
      Filter.Tendsto (saliencyOrbit 4 3) Filter.atTop (nhds 2) := by
  have hlt : saliencyFixedPlus 4 < 3 := by rw [saliencyFixedPlus_four]; norm_num
  have h := saliencyOrbit_strictAnti_tendsto_of_fixedPlus_lt (le_refl 4) hlt
  rw [saliencyFixedPlus_four] at h
  exact ⟨h.1, h.2.2⟩

/-- Supercritical sustained witness (`κ = 5`, `Z₀ = 2`): `Z_- < 2 < Z_+`, so the orbit
increases strictly to `Z_+ = (5 + √5) / 2`. -/
theorem supercritical_witness_five_two :
    saliencyFixedMinus 5 < 2 ∧ 2 < saliencyFixedPlus 5 ∧
      StrictMono (saliencyOrbit 5 2) ∧
      Filter.Tendsto (saliencyOrbit 5 2) Filter.atTop (nhds (saliencyFixedPlus 5)) := by
  have hdisc : (5 : ℝ) ^ 2 - 4 * 5 = 5 := by norm_num
  have hsqrt : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hm : saliencyFixedMinus 5 < 2 := by rw [saliencyFixedMinus_apply, hdisc]; linarith
  have hp : 2 < saliencyFixedPlus 5 := by rw [saliencyFixedPlus_apply, hdisc]; linarith
  obtain ⟨hmono, _, hlim⟩ := saliencyOrbit_strictMono_tendsto_of_between (by norm_num) hm hp
  exact ⟨hm, hp, hmono, hlim⟩

/-- Supercritical collapse witness (`κ = 5`, `Z₀ = 5 / 4 < Z_-`): hits `1` at `T = 1`, `0` at
`T = 2`, demonstrating finite-time collapse rather than convergence to `1`. -/
theorem supercritical_witness_five_collapse :
    1 < (5 / 4 : ℝ) ∧ (5 / 4 : ℝ) < saliencyFixedMinus 5 ∧
      saliencyOrbit 5 (5 / 4) 1 = 1 ∧
      saliencyOrbit 5 (5 / 4) 2 = 0 ∧
      ¬ Filter.Tendsto (saliencyOrbit 5 (5 / 4)) Filter.atTop (nhds 1) := by
  have hdisc : (5 : ℝ) ^ 2 - 4 * 5 = 5 := by norm_num
  have hsqrt : Real.sqrt 5 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlt : (5 / 4 : ℝ) < saliencyFixedMinus 5 := by
    rw [saliencyFixedMinus_apply, hdisc]; linarith
  have hnot := not_tendsto_one_of_lt_fixedMinus (by norm_num) (by norm_num) hlt
  refine ⟨by norm_num, hlt, ?_, ?_, hnot.2⟩ <;>
    simp [saliencyOrbit_succ, saliencyStep_apply] <;> norm_num

end Witnesses

end Papers.arxiv_2603_03201
