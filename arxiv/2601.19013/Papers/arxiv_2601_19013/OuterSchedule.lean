module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zeyi Xu and Long Chen, "Adaptive Accelerated Gradient Descent Methods for Convex Optimization",
arXiv:2601.19013v2 (2026-02-08), https://arxiv.org/abs/2601.19013. Original paper copyright (c) 2026
Zeyi Xu and Long Chen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_19013.PerturbedDescent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Perturbation-Compensated Lyapunov Stability and Outer Halving Schedule

This module develops the discrete perturbed contraction algebra and outer-stage parameter-halving
complexity bounds shared by smooth and composite adaptive accelerated gradient descent (`A²GD`) in
Section 3 and Appendices B–C of Zeyi Xu and Long Chen, *Adaptive Accelerated Gradient Descent
Methods for Convex Optimization* (`arXiv:2601.19013v2`).

## Main declarations

- **Carried perturbation recurrence and shifted Lyapunov contraction**:
  `cumPerturbFrom`, `cumPerturbFrom_zero`, `cumPerturbFrom_succ`,
  `cumPerturbFrom_zero_eq_cumPerturb`, `sub_cumPerturbFrom_sub_const_le`,
  `le_prod_mul_add_const_of_cumPerturbFrom_nonpos`,
  `le_pow_mul_add_const_of_cumPerturbFrom_nonpos`,
  `le_prod_mul_of_cumPerturbFrom_nonpos`, `le_pow_mul_of_cumPerturbFrom_nonpos`.
- **Outer `ε`-halving and `m ← ⌊√2 · m⌋ + 1` stage budget schedule**:
  `stageEps`, `stageEps_def`, `stageEps_zero`, `stageEps_succ`, `stageEps_pos`,
  `stageBudget`, `stageBudget_zero`, `stageBudget_succ`,
  `mul_sqrt_two_pow_le_stageBudget`, `stageBudget_le_mul_sqrt_two_pow`,
  `sum_stageBudget_le`, `stageRate`, `stageRate_def`, `stageRate_pos`, `stageRate_lt_one`,
  `stageRate_pow_stageBudget_le`, `stageConst`, `stageConst_def`, `stageConst_pos`,
  `stageEps_le_inv_sq_of_sum_le`.
- **Multi-stage `O(1 / k_s^2)` and `O(√(1 / tol))` sublinear complexity**:
  `multistage_energy_bound_all`, `multistage_energy_bound_normalized`,
  `multistage_energy_bound_unit_normalized`, `multistage_energy_bound_paper_trigger`,
  `exists_stage_le_tol_and_steps_le_sqrt`.
- **Strongly convex `O(√(L / μ) ln(1 / tol))` linear complexity and terminal halving**:
  `inv_one_add_sqrt_pow_le_tol`, `exists_terminal_stage_of_pos`.

## Source correspondence

- `section_HNAG.tex` lines 183–186, Algorithm 1 (lines 255–257),
  and Theorem 3.2 (lines 288–300): `stageEps`, `stageBudget`,
  `stageConst`, `stageEps_le_inv_sq_of_sum_le`, `multistage_energy_bound_normalized`,
  `multistage_energy_bound_unit_normalized`, `multistage_energy_bound_paper_trigger`,
  `exists_stage_le_tol_and_steps_le_sqrt`, `inv_one_add_sqrt_pow_le_tol`.
- `appendix_AGD_identity.tex` Appendix B single-inner-stage lemma
  (Lemma 4.4, lines 108–175) and Proof of Theorem 3.2 (lines 178–214):
  `cumPerturbFrom`, `le_pow_mul_add_const_of_cumPerturbFrom_nonpos`,
  `le_pow_mul_of_cumPerturbFrom_nonpos`, `exists_terminal_stage_of_pos`,
  `inv_one_add_sqrt_pow_le_tol`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19013

/-! ### 1. Carried cumulative perturbation and shifted Lyapunov contraction -/

section ShiftedPerturbation

/-- Cumulative weighted perturbation sequence starting from an initial carried value `p₀`,
evolving via `p_{k+1} = δ k * (p_k + b k)`. -/
def cumPerturbFrom (δ b : ℕ → ℝ) (p₀ : ℝ) : ℕ → ℝ
  | 0 => p₀
  | k + 1 => δ k * (cumPerturbFrom δ b p₀ k + b k)

/-- Definitional unfolding of `cumPerturbFrom` at `0`. -/
@[simp, grind =]
theorem cumPerturbFrom_zero (δ b : ℕ → ℝ) (p₀ : ℝ) : cumPerturbFrom δ b p₀ 0 = p₀ := by rfl

/-- Definitional unfolding of `cumPerturbFrom` at `k + 1`. -/
@[simp, grind =]
theorem cumPerturbFrom_succ (δ b : ℕ → ℝ) (p₀ : ℝ) (k : ℕ) :
    cumPerturbFrom δ b p₀ (k + 1) = δ k * (cumPerturbFrom δ b p₀ k + b k) := by rfl

/-- When `p₀ = 0`, `cumPerturbFrom δ b 0 (k + 1)` coincides with `cumPerturb δ b k`. -/
theorem cumPerturbFrom_zero_eq_cumPerturb (δ b : ℕ → ℝ) (k : ℕ) :
    cumPerturbFrom δ b 0 (k + 1) = cumPerturb δ b k := by
  induction k with
  | zero => simp [cumPerturb_zero]
  | succ k ih => rw [cumPerturbFrom_succ, ih, cumPerturb_succ]

/-- Shifted perturbation-compensated contraction: if `0 ≤ δ i` and
`E_seq (i + 1) ≤ δ i * (E_seq i + b i) + (1 - δ i) * C` for every `i < k`, then the compensated
shifted energy `E_seq k - cumPerturbFrom δ b p₀ k - C` contracts multiplicatively by
`∏_{i < k} δ i`. -/
theorem sub_cumPerturbFrom_sub_const_le {E_seq δ b : ℕ → ℝ} {p₀ C : ℝ} {k : ℕ}
    (hδ : ∀ i < k, 0 ≤ δ i)
    (hstep : ∀ i < k, E_seq (i + 1) ≤ δ i * (E_seq i + b i) + (1 - δ i) * C) :
    E_seq k - cumPerturbFrom δ b p₀ k - C ≤
      (∏ i ∈ Finset.range k, δ i) * (E_seq 0 - p₀ - C) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun i hi ↦ hδ i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi))
    have hδk : 0 ≤ δ k := hδ k (Nat.lt_succ_self k)
    have hmul := mul_le_mul_of_nonneg_left hprev hδk
    have hk := hstep k (Nat.lt_succ_self k)
    rw [Finset.prod_range_succ, cumPerturbFrom_succ]
    linarith

/-- If `0 ≤ δ i`, `0 ≤ C`, `E_seq (i + 1) ≤ δ i * (E_seq i + b i) + (1 - δ i) * C` for
`i < k`, and the carried perturbation is nonpositive at step `k`, then
`E_seq k ≤ (∏_{i < k} δ i) * (E_seq 0 - p₀) + C`. -/
theorem le_prod_mul_add_const_of_cumPerturbFrom_nonpos {E_seq δ b : ℕ → ℝ} {p₀ C : ℝ} {k : ℕ}
    (hδ : ∀ i < k, 0 ≤ δ i) (hC : 0 ≤ C)
    (hstep : ∀ i < k, E_seq (i + 1) ≤ δ i * (E_seq i + b i) + (1 - δ i) * C)
    (hp : cumPerturbFrom δ b p₀ k ≤ 0) :
    E_seq k ≤ (∏ i ∈ Finset.range k, δ i) * (E_seq 0 - p₀) + C := by
  have hshift := sub_cumPerturbFrom_sub_const_le (p₀ := p₀) hδ hstep
  have hprod : 0 ≤ ∏ i ∈ Finset.range k, δ i :=
    Finset.prod_nonneg fun i hi ↦ hδ i (Finset.mem_range.mp hi)
  have hmulC : 0 ≤ (∏ i ∈ Finset.range k, δ i) * C := mul_nonneg hprod hC
  linarith

/-- Uniform geometric contraction up to an additive constant `C ≥ 0` when `0 ≤ δ i ≤ ρ` for all
`i < k`, `0 ≤ E_seq 0 - p₀`, and `cumPerturbFrom δ b p₀ k ≤ 0`. -/
theorem le_pow_mul_add_const_of_cumPerturbFrom_nonpos {E_seq δ b : ℕ → ℝ} {p₀ C ρ : ℝ} {k : ℕ}
    (hδ_nn : ∀ i < k, 0 ≤ δ i) (hδ_le : ∀ i < k, δ i ≤ ρ) (hE₀ : 0 ≤ E_seq 0 - p₀) (hC : 0 ≤ C)
    (hstep : ∀ i < k, E_seq (i + 1) ≤ δ i * (E_seq i + b i) + (1 - δ i) * C)
    (hp : cumPerturbFrom δ b p₀ k ≤ 0) :
    E_seq k ≤ ρ ^ k * (E_seq 0 - p₀) + C := by
  have hbase := le_prod_mul_add_const_of_cumPerturbFrom_nonpos hδ_nn hC hstep hp
  have hprod : ∏ i ∈ Finset.range k, δ i ≤ ∏ _i ∈ Finset.range k, ρ :=
    Finset.prod_le_prod₀ (fun i hi ↦ hδ_nn i (Finset.mem_range.mp hi))
      (fun i hi ↦ hδ_le i (Finset.mem_range.mp hi))
  rw [Finset.prod_const, Finset.card_range] at hprod
  linarith [mul_le_mul_of_nonneg_right hprod hE₀]

/-- Pure multiplicative contraction (case `C = 0`) for carried cumulative perturbations. -/
theorem le_prod_mul_of_cumPerturbFrom_nonpos {E_seq δ b : ℕ → ℝ} {p₀ : ℝ} {k : ℕ}
    (hδ : ∀ i < k, 0 ≤ δ i)
    (hstep : ∀ i < k, E_seq (i + 1) ≤ δ i * (E_seq i + b i))
    (hp : cumPerturbFrom δ b p₀ k ≤ 0) :
    E_seq k ≤ (∏ i ∈ Finset.range k, δ i) * (E_seq 0 - p₀) := by
  have h := le_prod_mul_add_const_of_cumPerturbFrom_nonpos (C := 0) hδ le_rfl
    (fun i hi ↦ by simpa only [mul_zero, add_zero] using hstep i hi) hp
  linarith

/-- Uniform geometric contraction (case `C = 0`) when `0 ≤ δ i ≤ ρ`, `0 ≤ E_seq 0 - p₀`, and
`cumPerturbFrom δ b p₀ k ≤ 0`. -/
theorem le_pow_mul_of_cumPerturbFrom_nonpos {E_seq δ b : ℕ → ℝ} {p₀ ρ : ℝ} {k : ℕ}
    (hδ_nn : ∀ i < k, 0 ≤ δ i) (hδ_le : ∀ i < k, δ i ≤ ρ) (hE₀ : 0 ≤ E_seq 0 - p₀)
    (hstep : ∀ i < k, E_seq (i + 1) ≤ δ i * (E_seq i + b i))
    (hp : cumPerturbFrom δ b p₀ k ≤ 0) :
    E_seq k ≤ ρ ^ k * (E_seq 0 - p₀) := by
  have h := le_pow_mul_add_const_of_cumPerturbFrom_nonpos (C := 0) hδ_nn hδ_le hE₀ le_rfl
    (fun i hi ↦ by simpa only [mul_zero, add_zero] using hstep i hi) hp
  linarith

end ShiftedPerturbation

/-! ### 2. Outer `ε`-halving and `⌊√2 · m⌋ + 1` stage budget schedule -/

section OuterHalvingSchedule

/-- Outer-stage floor parameter `ε_j = 2^(-j) * ε₀` after `j` halvings. -/
noncomputable def stageEps (ε₀ : ℝ) (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j * ε₀

/-- Definitional unfolding of `stageEps`. -/
theorem stageEps_def (ε₀ : ℝ) (j : ℕ) : stageEps ε₀ j = (2 : ℝ)⁻¹ ^ j * ε₀ := by rfl

@[simp, grind =]
theorem stageEps_zero (ε₀ : ℝ) : stageEps ε₀ 0 = ε₀ := by
  rw [stageEps_def, pow_zero, one_mul]

@[simp, grind =]
theorem stageEps_succ (ε₀ : ℝ) (j : ℕ) : stageEps ε₀ (j + 1) = stageEps ε₀ j / 2 := by
  rw [stageEps_def, stageEps_def, pow_succ]; ring

/-- Positivity of `stageEps ε₀ j` when `0 < ε₀`. -/
theorem stageEps_pos {ε₀ : ℝ} (hε₀ : 0 < ε₀) (j : ℕ) : 0 < stageEps ε₀ j := by
  rw [stageEps_def]; positivity

/-- Stage iteration cap recurrence `m_{j+1} = ⌊√2 · m_j⌋ + 1` starting from `m₀`. -/
noncomputable def stageBudget (m₀ : ℕ) : ℕ → ℕ
  | 0 => m₀
  | j + 1 => Nat.floor (Real.sqrt 2 * (stageBudget m₀ j : ℝ)) + 1

/-- Definitional unfolding of `stageBudget` at `0`. -/
@[simp, grind =]
theorem stageBudget_zero (m₀ : ℕ) : stageBudget m₀ 0 = m₀ := by rfl

/-- Definitional unfolding of `stageBudget` at `j + 1`. -/
@[simp, grind =]
theorem stageBudget_succ (m₀ j : ℕ) :
    stageBudget m₀ (j + 1) = Nat.floor (Real.sqrt 2 * (stageBudget m₀ j : ℝ)) + 1 := by rfl

/-- Geometric lower bound `m₀ * (√2)^j ≤ stageBudget m₀ j` guaranteed by the `+ 1` ceiling shift. -/
theorem mul_sqrt_two_pow_le_stageBudget (m₀ j : ℕ) :
    (m₀ : ℝ) * (Real.sqrt 2) ^ j ≤ (stageBudget m₀ j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [stageBudget_succ, Nat.cast_add, Nat.cast_one, pow_succ]
    have hlt : Real.sqrt 2 * (stageBudget m₀ j : ℝ) <
        (Nat.floor (Real.sqrt 2 * (stageBudget m₀ j : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hmul : (m₀ : ℝ) * (Real.sqrt 2) ^ j * Real.sqrt 2 ≤
        Real.sqrt 2 * (stageBudget m₀ j : ℝ) := by
      have hsq : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith
    linarith

/-- Sharp geometric upper bound
`stageBudget m₀ j ≤ (m₀ + √2 + 1) * (√2)^j - (√2 + 1)`. -/
theorem stageBudget_le_mul_sqrt_two_pow (m₀ j : ℕ) :
    (stageBudget m₀ j : ℝ) ≤
      ((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2) ^ j - (Real.sqrt 2 + 1) := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [stageBudget_succ, Nat.cast_add, Nat.cast_one, pow_succ]
    have hfl : (Nat.floor (Real.sqrt 2 * (stageBudget m₀ j : ℝ)) : ℝ) ≤
        Real.sqrt 2 * (stageBudget m₀ j : ℝ) :=
      Nat.floor_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg 2)
    nlinarith

/-- Cumulative stage budget sum bound over `s` stages:
`∑_{j < s} stageBudget m₀ j ≤ (m₀ + √2 + 1) * (√2 + 1) * ((√2)^s - 1)`. -/
theorem sum_stageBudget_le (m₀ s : ℕ) :
    ∑ j ∈ Finset.range s, (stageBudget m₀ j : ℝ) ≤
      ((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ s - 1) := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsum_le : ∑ j ∈ Finset.range s, (stageBudget m₀ j : ℝ) ≤
      ∑ j ∈ Finset.range s, (((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2) ^ j) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h := stageBudget_le_mul_sqrt_two_pow m₀ j
    have hpos : 0 ≤ Real.sqrt 2 + 1 := by positivity
    linarith
  have hgeom : ∑ j ∈ Finset.range s, (Real.sqrt 2) ^ j =
      (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ s - 1) := by
    have hne : Real.sqrt 2 - 1 ≠ 0 := by
      intro heq
      have h1 : Real.sqrt 2 = 1 := sub_eq_zero.mp heq
      nlinarith
    have hmul : (Real.sqrt 2 - 1) * (∑ j ∈ Finset.range s, (Real.sqrt 2) ^ j) =
        (Real.sqrt 2) ^ s - 1 := by
      have h := geom_sum_mul (Real.sqrt 2) s
      linarith
    have hconj : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by nlinarith
    calc ∑ j ∈ Finset.range s, (Real.sqrt 2) ^ j
        = (Real.sqrt 2 + 1) * ((Real.sqrt 2 - 1) * ∑ j ∈ Finset.range s, (Real.sqrt 2) ^ j) := by
            rw [← mul_assoc, hconj, one_mul]
      _ = (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ s - 1) := by rw [hmul]
  calc ∑ j ∈ Finset.range s, (stageBudget m₀ j : ℝ)
      ≤ ∑ j ∈ Finset.range s, (((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2) ^ j) := hsum_le
    _ = ((m₀ : ℝ) + Real.sqrt 2 + 1) * ∑ j ∈ Finset.range s, (Real.sqrt 2) ^ j := by
        rw [← Finset.mul_sum]
    _ = ((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ s - 1) := by
        rw [hgeom, mul_assoc]

/-- Inner-stage contraction factor `(1 + √(ε_j / (r * L)))⁻¹` during outer stage `j`. -/
noncomputable def stageRate (r L ε₀ : ℝ) (j : ℕ) : ℝ :=
  (1 + Real.sqrt (stageEps ε₀ j / (r * L)))⁻¹

/-- Definitional unfolding of `stageRate`. -/
theorem stageRate_def (r L ε₀ : ℝ) (j : ℕ) :
    stageRate r L ε₀ j = (1 + Real.sqrt (stageEps ε₀ j / (r * L)))⁻¹ := by rfl

/-- Positivity of `stageRate r L ε₀ j`. -/
theorem stageRate_pos (r L ε₀ : ℝ) (j : ℕ) : 0 < stageRate r L ε₀ j := by
  rw [stageRate_def]; positivity

/-- Strict contractivity `stageRate r L ε₀ j < 1` when `0 < r`, `0 < L`, `0 < ε₀`. -/
theorem stageRate_lt_one {r L ε₀ : ℝ} (hr : 0 < r) (hL : 0 < L) (hε₀ : 0 < ε₀) (j : ℕ) :
    stageRate r L ε₀ j < 1 := by
  rw [stageRate_def]
  have hsq : 0 < Real.sqrt (stageEps ε₀ j / (r * L)) :=
    Real.sqrt_pos.mpr (div_pos (stageEps_pos hε₀ j) (mul_pos hr hL))
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Uniform per-stage geometric contraction: if
`(1 + √(r * L / ε₀)) * log(1 / q) ≤ m₀` for `0 < q`, then every outer stage `j` achieves
`(stageRate r L ε₀ j) ^ (stageBudget m₀ j) ≤ q`. -/
theorem stageRate_pow_stageBudget_le {r L ε₀ q : ℝ} {m₀ : ℕ}
    (hr : 0 < r) (hL : 0 < L) (hε₀ : 0 < ε₀) (hq : 0 < q)
    (hm₀ : (1 + Real.sqrt (r * L / ε₀)) * Real.log (1 / q) ≤ (m₀ : ℝ)) (j : ℕ) :
    (stageRate r L ε₀ j) ^ (stageBudget m₀ j) ≤ q := by
  set t₀ : ℝ := Real.sqrt (ε₀ / (r * L))
  set tj : ℝ := Real.sqrt (stageEps ε₀ j / (r * L))
  have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr (div_pos hε₀ (mul_pos hr hL))
  have htj_pos : 0 < tj := Real.sqrt_pos.mpr (div_pos (stageEps_pos hε₀ j) (mul_pos hr hL))
  have htj_eq : tj = ((Real.sqrt 2) ^ j)⁻¹ * t₀ := by
    have hsq_inv : Real.sqrt ((2 : ℝ)⁻¹ ^ j) = ((Real.sqrt 2) ^ j)⁻¹ := by
      have hsq : (((Real.sqrt 2) ^ j)⁻¹) ^ 2 = (2 : ℝ)⁻¹ ^ j := by
        rw [inv_pow, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num), inv_pow]
      rw [← hsq, Real.sqrt_sq (by positivity)]
    dsimp only [tj, t₀]
    rw [stageEps_def, mul_div_assoc, Real.sqrt_mul (by positivity), hsq_inv]
  have hpow_ge : (1 : ℝ) ≤ (Real.sqrt 2) ^ j :=
    one_le_pow₀ (by
      have h1 : (1 : ℝ) ≤ 2 := by norm_num
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_one] at h2)
  have htj_le : tj ≤ t₀ := by
    rw [htj_eq]
    have hinv : ((Real.sqrt 2) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_ge
    nlinarith
  have hlog_lb : tj / (1 + tj) ≤ Real.log (1 + tj) := by
    have h := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + tj)
    have hident : 1 - (1 + tj)⁻¹ = tj / (1 + tj) := by
      have hne : (1 + tj : ℝ) ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith
  have hfrac_lb : tj / (1 + t₀) ≤ tj / (1 + tj) :=
    div_le_div_of_nonneg_left htj_pos.le (by linarith) (by linarith)
  have hlog_ge : tj / (1 + t₀) ≤ Real.log (1 + tj) := hfrac_lb.trans hlog_lb
  have hbud := mul_sqrt_two_pow_le_stageBudget m₀ j
  have hinv_t₀ : 1 / t₀ = Real.sqrt (r * L / ε₀) := by
    dsimp only [t₀]
    rw [one_div, ← Real.sqrt_inv, inv_div]
  have hprod_t₀ : (1 + Real.sqrt (r * L / ε₀)) * (t₀ / (1 + t₀)) = 1 := by
    rw [← hinv_t₀]
    have hne1 : t₀ ≠ 0 := ht₀_pos.ne'
    have hne2 : (1 + t₀ : ℝ) ≠ 0 := by linarith
    field_simp [hne1, hne2]; ring
  have hlog_q_le : Real.log (1 / q) ≤ (stageBudget m₀ j : ℝ) * Real.log (1 + tj) := by
    have hstep1 : Real.log (1 / q) ≤ (m₀ : ℝ) * (t₀ / (1 + t₀)) := by
      have hmul := mul_le_mul_of_nonneg_right hm₀ (by positivity : 0 ≤ t₀ / (1 + t₀))
      have hcancel : (1 + Real.sqrt (r * L / ε₀)) * Real.log (1 / q) * (t₀ / (1 + t₀)) =
          Real.log (1 / q) := by
        calc (1 + Real.sqrt (r * L / ε₀)) * Real.log (1 / q) * (t₀ / (1 + t₀))
            = (1 + Real.sqrt (r * L / ε₀)) * (t₀ / (1 + t₀)) * Real.log (1 / q) := by ring
          _ = 1 * Real.log (1 / q) := by rw [hprod_t₀]
          _ = Real.log (1 / q) := one_mul _
      linarith
    have hstep2 : (m₀ : ℝ) * (t₀ / (1 + t₀)) =
        ((m₀ : ℝ) * (Real.sqrt 2) ^ j) * (tj / (1 + t₀)) := by
      rw [htj_eq]
      have hpow_ne : ((Real.sqrt 2) ^ j : ℝ) ≠ 0 := by positivity
      field_simp [hpow_ne]
    have hstep3 : ((m₀ : ℝ) * (Real.sqrt 2) ^ j) * (tj / (1 + t₀)) ≤
        (stageBudget m₀ j : ℝ) * (tj / (1 + t₀)) :=
      mul_le_mul_of_nonneg_right hbud (by positivity)
    have hstep4 : (stageBudget m₀ j : ℝ) * (tj / (1 + t₀)) ≤
        (stageBudget m₀ j : ℝ) * Real.log (1 + tj) :=
      mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _)
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_q_le
  rw [Real.exp_log (div_pos one_pos hq), ← Real.log_pow,
    Real.exp_log (pow_pos (by linarith : 0 < 1 + tj) _)] at hexp
  have hinv := inv_anti₀ (div_pos one_pos hq) hexp
  rw [one_div, inv_inv, ← inv_pow] at hinv
  rw [stageRate_def]
  exact hinv

/-- Explicit positive constant `C = ε₀^(-1/2) / ((m₀ + √2 + 1)(√2 + 1))` appearing in the
`O(1 / k_s^2)` sublinear rate `(C * k_s + ε₀^(-1/2))⁻¹ ^ 2`. -/
noncomputable def stageConst (m₀ : ℕ) (ε₀ : ℝ) : ℝ :=
  (Real.sqrt ε₀)⁻¹ / (((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2 + 1))

/-- Definitional unfolding of `stageConst`. -/
theorem stageConst_def (m₀ : ℕ) (ε₀ : ℝ) :
    stageConst m₀ ε₀ =
      (Real.sqrt ε₀)⁻¹ / (((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2 + 1)) := by rfl

/-- Strict positivity of `stageConst m₀ ε₀` whenever `0 < ε₀`. -/
theorem stageConst_pos (m₀ : ℕ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) : 0 < stageConst m₀ ε₀ := by
  rw [stageConst_def]; positivity

/-- Fundamental `O(1 / k_s^2)` rate bound converting `s` halvings with cumulative step count
`k_s ≤ ∑_{j < s} stageBudget m₀ j` into
`stageEps ε₀ s ≤ 1 / (stageConst m₀ ε₀ * k_s + (√ε₀)⁻¹)^2`. -/
theorem stageEps_le_inv_sq_of_sum_le {m₀ s k_s : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hk : (k_s : ℝ) ≤ ∑ j ∈ Finset.range s, (stageBudget m₀ j : ℝ)) :
    stageEps ε₀ s ≤ 1 / (stageConst m₀ ε₀ * (k_s : ℝ) + (Real.sqrt ε₀)⁻¹) ^ 2 := by
  set D : ℝ := ((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2 + 1)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hsum := hk.trans (sum_stageBudget_le m₀ s)
  have hC : 0 < stageConst m₀ ε₀ := stageConst_pos m₀ hε₀
  have hlin : stageConst m₀ ε₀ * (k_s : ℝ) + (Real.sqrt ε₀)⁻¹ ≤
      (Real.sqrt ε₀)⁻¹ * (Real.sqrt 2) ^ s := by
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (Real.sqrt ε₀)⁻¹ / D)
    have hcancel : (Real.sqrt ε₀)⁻¹ / D * (D * ((Real.sqrt 2) ^ s - 1)) =
        (Real.sqrt ε₀)⁻¹ * ((Real.sqrt 2) ^ s - 1) := by
      field_simp [hD_pos.ne']
    rw [stageConst_def]
    dsimp only [D] at hmul hcancel ⊢
    linarith
  have hlhs_pos : 0 < stageConst m₀ ε₀ * (k_s : ℝ) + (Real.sqrt ε₀)⁻¹ := by positivity
  have hsq : (stageConst m₀ ε₀ * (k_s : ℝ) + (Real.sqrt ε₀)⁻¹) ^ 2 ≤
      ((Real.sqrt ε₀)⁻¹ * (Real.sqrt 2) ^ s) ^ 2 :=
    pow_le_pow_left₀ hlhs_pos.le hlin 2
  have hrhs_eq : ((Real.sqrt ε₀)⁻¹ * (Real.sqrt 2) ^ s) ^ 2 = (stageEps ε₀ s)⁻¹ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hε₀.le, ← pow_mul, mul_comm s 2, pow_mul,
      Real.sq_sqrt (by norm_num), stageEps_def, mul_inv, inv_pow, inv_inv, mul_comm]
  rw [hrhs_eq] at hsq
  have hinv := inv_anti₀ (pow_pos hlhs_pos 2) hsq
  rwa [inv_inv, ← one_div] at hinv

end OuterHalvingSchedule

/-! ### 3. Multi-stage energy bounds and explicit iteration complexity -/

section MultiStageComplexity

/-- Scale-invariant multi-stage energy bound valid for all `s ≥ 0`, `0 ≤ E₀`, and `0 < ε₀`:
setting `A = 2 * R^2 + E₀ / ε₀`, if each stage `j < s` satisfies either early decay
`E_stage (j + 1) ≤ A * stageEps ε₀ (j + 1)` or full-budget contraction
`E_stage (j + 1) ≤ (1 / 4) * E_stage j + (stageEps ε₀ j / 2) * R^2`, then
`E_stage s ≤ (2 * R^2 + E₀ / ε₀) * stageEps ε₀ s`. -/
theorem multistage_energy_bound_all {E_stage : ℕ → ℝ} {E₀ R ε₀ : ℝ} {s : ℕ}
    (hE₀_eq : E_stage 0 = E₀) (hE₀ : 0 ≤ E₀) (hε₀ : 0 < ε₀)
    (hstage : ∀ j < s,
      E_stage (j + 1) ≤ (2 * R ^ 2 + E₀ / ε₀) * stageEps ε₀ (j + 1) ∨
        E_stage (j + 1) ≤ (1 / 4) * E_stage j + (stageEps ε₀ j / 2) * R ^ 2) :
    E_stage s ≤ (2 * R ^ 2 + E₀ / ε₀) * stageEps ε₀ s := by
  induction s with
  | zero =>
    rw [hE₀_eq, stageEps_zero]
    have hmul : (2 * R ^ 2 + E₀ / ε₀) * ε₀ = 2 * R ^ 2 * ε₀ + E₀ := by
      field_simp [hε₀.ne']
    have hnn : 0 ≤ 2 * R ^ 2 * ε₀ := by positivity
    linarith
  | succ s ih =>
    have hprev := ih (fun j hj ↦ hstage j (Nat.lt_succ_of_lt hj))
    rcases hstage s (Nat.lt_succ_self s) with hearly | hfull
    · exact hearly
    · rw [stageEps_succ]
      have hnn : 0 ≤ (E₀ / ε₀) * stageEps ε₀ s :=
        mul_nonneg (div_nonneg hE₀ hε₀.le) (stageEps_pos hε₀ s).le
      linarith

/-- Normalized multi-stage energy bound for all `s ≥ 1`, `0 < E₀`, and `0 < ε₀`:
if `q ≤ ε₀ / 2` and `q ≤ E₀ / (2 * (R^2 + E₀))`, and every stage `j < s` satisfies either early
decay `E_stage (j + 1) ≤ (R^2 + E₀) * stageEps ε₀ (j + 1)` or full-budget contraction
`E_stage (j + 1) ≤ q * E_stage j + (stageEps ε₀ j / 2) * R^2`, then for every `s ≥ 1`,
`E_stage s ≤ (R^2 + E₀) * stageEps ε₀ s`. -/
theorem multistage_energy_bound_normalized {E_stage : ℕ → ℝ} {E₀ R ε₀ q : ℝ} {s : ℕ}
    (hs : 1 ≤ s) (hE₀_eq : E_stage 0 = E₀) (hE₀ : 0 < E₀) (hε₀ : 0 < ε₀)
    (hq0 : 0 ≤ q) (hq1 : q ≤ ε₀ / 2) (hq2 : q ≤ E₀ / (2 * (R ^ 2 + E₀)))
    (hstage : ∀ j < s,
      E_stage (j + 1) ≤ (R ^ 2 + E₀) * stageEps ε₀ (j + 1) ∨
        E_stage (j + 1) ≤ q * E_stage j + (stageEps ε₀ j / 2) * R ^ 2) :
    E_stage s ≤ (R ^ 2 + E₀) * stageEps ε₀ s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  induction m with
  | zero =>
    rcases hstage 0 (by omega) with hearly | hfull
    · exact hearly
    · rw [hE₀_eq, stageEps_zero] at hfull
      rw [stageEps_succ, stageEps_zero]
      have hmul : q * E₀ ≤ (ε₀ / 2) * E₀ := mul_le_mul_of_nonneg_right hq1 hE₀.le
      linarith
  | succ m ih =>
    have hprev := ih (by omega) (fun j hj ↦ hstage j (by omega))
    rcases hstage (m + 1) (by omega) with hearly | hfull
    · exact hearly
    · have hRE : 0 < R ^ 2 + E₀ := by positivity
      have hq_mul : q * (R ^ 2 + E₀) ≤ E₀ / 2 := by
        have h := (le_div_iff₀ (by positivity : 0 < 2 * (R ^ 2 + E₀))).mp hq2
        linarith
      have heps : 0 < stageEps ε₀ (m + 1) := stageEps_pos hε₀ (m + 1)
      have h1 : q * E_stage (m + 1) ≤ q * ((R ^ 2 + E₀) * stageEps ε₀ (m + 1)) :=
        mul_le_mul_of_nonneg_left hprev hq0
      have h2 : q * ((R ^ 2 + E₀) * stageEps ε₀ (m + 1)) ≤ (E₀ / 2) * stageEps ε₀ (m + 1) := by
        calc q * ((R ^ 2 + E₀) * stageEps ε₀ (m + 1))
            = (q * (R ^ 2 + E₀)) * stageEps ε₀ (m + 1) := by ring
          _ ≤ (E₀ / 2) * stageEps ε₀ (m + 1) := mul_le_mul_of_nonneg_right hq_mul heps.le
      rw [stageEps_succ]
      linarith

/-- Paper-normalized multi-stage energy bound for all `s ≥ 1`, `1 ≤ E₀`, and `0 < ε₀`:
if `q ≤ ε₀ / 2` and `q ≤ 1 / (2 * (R ^ 2 + 1))`, and every stage `j < s` satisfies either the
exact early-decay trigger `E_stage (j + 1) ≤ (R ^ 2 + 1) * E₀ * stageEps ε₀ (j + 1)` or
full-budget contraction `E_stage (j + 1) ≤ q * E_stage j + (stageEps ε₀ j / 2) * R ^ 2`, then
`E_stage s ≤ (R ^ 2 + 1) * E₀ * stageEps ε₀ s`. -/
theorem multistage_energy_bound_unit_normalized {E_stage : ℕ → ℝ} {E₀ R ε₀ q : ℝ} {s : ℕ}
    (hs : 1 ≤ s) (hE₀_eq : E_stage 0 = E₀) (hE₀ : 1 ≤ E₀) (hε₀ : 0 < ε₀)
    (hq0 : 0 ≤ q) (hq1 : q ≤ ε₀ / 2) (hq2 : q ≤ 1 / (2 * (R ^ 2 + 1)))
    (hstage : ∀ j < s,
      E_stage (j + 1) ≤ (R ^ 2 + 1) * E₀ * stageEps ε₀ (j + 1) ∨
        E_stage (j + 1) ≤ q * E_stage j + (stageEps ε₀ j / 2) * R ^ 2) :
    E_stage s ≤ (R ^ 2 + 1) * E₀ * stageEps ε₀ s := by
  have hE₀_pos : 0 < E₀ := zero_lt_one.trans_le hE₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  induction m with
  | zero =>
    rcases hstage 0 (by omega) with hearly | hfull
    · exact hearly
    · rw [hE₀_eq, stageEps_zero] at hfull
      rw [stageEps_succ, stageEps_zero]
      have hmul1 : q * E₀ ≤ (ε₀ / 2) * E₀ := mul_le_mul_of_nonneg_right hq1 hE₀_pos.le
      have hmul2 : (ε₀ / 2) * R ^ 2 ≤ (ε₀ / 2) * R ^ 2 * E₀ :=
        le_mul_of_one_le_right (by positivity) hE₀
      linarith
  | succ m ih =>
    have hprev := ih (by omega) (fun j hj ↦ hstage j (by omega))
    rcases hstage (m + 1) (by omega) with hearly | hfull
    · exact hearly
    · have hq_mul : q * (R ^ 2 + 1) ≤ 1 / 2 := by
        have h := (le_div_iff₀ (by positivity : 0 < 2 * (R ^ 2 + 1))).mp hq2
        linarith
      have heps : 0 < stageEps ε₀ (m + 1) := stageEps_pos hε₀ (m + 1)
      have h1 : q * E_stage (m + 1) ≤ q * ((R ^ 2 + 1) * E₀ * stageEps ε₀ (m + 1)) :=
        mul_le_mul_of_nonneg_left hprev hq0
      have h2 : q * ((R ^ 2 + 1) * E₀ * stageEps ε₀ (m + 1)) ≤
          (1 / 2) * E₀ * stageEps ε₀ (m + 1) := by
        calc q * ((R ^ 2 + 1) * E₀ * stageEps ε₀ (m + 1))
            = (q * (R ^ 2 + 1)) * (E₀ * stageEps ε₀ (m + 1)) := by ring
          _ ≤ (1 / 2) * (E₀ * stageEps ε₀ (m + 1)) :=
              mul_le_mul_of_nonneg_right hq_mul (by positivity)
          _ = (1 / 2) * E₀ * stageEps ε₀ (m + 1) := by ring
      have h3 : (stageEps ε₀ (m + 1) / 2) * R ^ 2 ≤ (stageEps ε₀ (m + 1) / 2) * R ^ 2 * E₀ :=
        le_mul_of_one_le_right (by positivity) hE₀
      rw [stageEps_succ]
      linarith

/-- Multi-stage energy bound valid for all `s ≥ 0`, `0 ≤ E₀`, and `0 < ε₀` under the exact
early-decay trigger `E_stage (j + 1) ≤ (R ^ 2 + 1) * E₀ * stageEps ε₀ (j + 1)` or full-budget
quarter-contraction `E_stage (j + 1) ≤ (1 / 4) * E_stage j + (stageEps ε₀ j / 2) * R ^ 2`. -/
theorem multistage_energy_bound_paper_trigger {E_stage : ℕ → ℝ} {E₀ R ε₀ : ℝ} {s : ℕ}
    (hE₀_eq : E_stage 0 = E₀) (hE₀ : 0 ≤ E₀) (hε₀ : 0 < ε₀)
    (hstage : ∀ j < s,
      E_stage (j + 1) ≤ (R ^ 2 + 1) * E₀ * stageEps ε₀ (j + 1) ∨
        E_stage (j + 1) ≤ (1 / 4) * E_stage j + (stageEps ε₀ j / 2) * R ^ 2) :
    E_stage s ≤ max ((R ^ 2 + 1) * E₀) (2 * R ^ 2 + E₀ / ε₀) * stageEps ε₀ s := by
  set A : ℝ := max ((R ^ 2 + 1) * E₀) (2 * R ^ 2 + E₀ / ε₀)
  have hA1 : (R ^ 2 + 1) * E₀ ≤ A := le_max_left _ _
  have hA2 : 2 * R ^ 2 + E₀ / ε₀ ≤ A := le_max_right _ _
  have hR2 : 2 * R ^ 2 ≤ A := by linarith [div_nonneg hE₀ hε₀.le]
  induction s with
  | zero =>
    rw [hE₀_eq, stageEps_zero]
    have hmul : (2 * R ^ 2 + E₀ / ε₀) * ε₀ = 2 * R ^ 2 * ε₀ + E₀ := by field_simp [hε₀.ne']
    have hle := mul_le_mul_of_nonneg_right hA2 hε₀.le
    have hnn : 0 ≤ 2 * R ^ 2 * ε₀ := by positivity
    linarith
  | succ s ih =>
    have hprev := ih (fun j hj ↦ hstage j (Nat.lt_succ_of_lt hj))
    have heps := (stageEps_pos hε₀ s).le
    rcases hstage s (Nat.lt_succ_self s) with hearly | hfull
    · exact hearly.trans (mul_le_mul_of_nonneg_right hA1 (stageEps_pos hε₀ (s + 1)).le)
    · rw [stageEps_succ]
      have h1 : (1 / 4) * E_stage s ≤ (1 / 4) * (A * stageEps ε₀ s) := by linarith
      have h2 : (1 / 4 * A + 1 / 2 * R ^ 2) * stageEps ε₀ s ≤ A * (stageEps ε₀ s / 2) := by
        nlinarith
      linarith

/-- Explicit `O(√(1 / tol))` stage-count and cumulative-iteration complexity: for any `A > 0`,
`ε₀ > 0`, `tol > 0`, and initial budget `m₀`, there exists a stage index `s` such that
`A * stageEps ε₀ s ≤ tol` and
`∑_{j < s} stageBudget m₀ j ≤ (m₀ + √2 + 1) * (√2 + 1) * √(2 * A * ε₀ / tol)`. -/
theorem exists_stage_le_tol_and_steps_le_sqrt (m₀ : ℕ) {A ε₀ tol : ℝ}
    (hA : 0 < A) (hε₀ : 0 < ε₀) (htol : 0 < tol) :
    ∃ s : ℕ, A * stageEps ε₀ s ≤ tol ∧
      ∑ j ∈ Finset.range s, (stageBudget m₀ j : ℝ) ≤
        ((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2 + 1) * Real.sqrt (2 * A * ε₀ / tol) := by
  classical
  have hex : ∃ s : ℕ, A * stageEps ε₀ s ≤ tol := by
    obtain ⟨s, hs⟩ := exists_nat_gt (A * ε₀ / tol)
    refine ⟨s, ?_⟩
    have hpow : (s : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self
    have hlt : A * ε₀ / tol < (2 : ℝ) ^ s := hs.trans hpow
    have hmul := (div_lt_iff₀ htol).mp hlt
    rw [stageEps_def]
    have hmul2 : A * ((2 : ℝ)⁻¹ ^ s * ε₀) = A * ε₀ / (2 : ℝ) ^ s := by
      rw [inv_pow, div_eq_mul_inv]; ring
    rw [hmul2, div_le_iff₀ (by positivity)]
    linarith
  set s : ℕ := Nat.find hex with hs_def
  refine ⟨s, Nat.find_spec hex, ?_⟩
  have hsum := sum_stageBudget_le m₀ s
  have hD_nn : 0 ≤ ((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2 + 1) := by positivity
  suffices hpow_le : (Real.sqrt 2) ^ s - 1 ≤ Real.sqrt (2 * A * ε₀ / tol) by
    exact hsum.trans (mul_le_mul_of_nonneg_left hpow_le hD_nn)
  cases hs : s with
  | zero =>
    simp only [pow_zero, sub_self]
    exact Real.sqrt_nonneg _
  | succ s' =>
    have hlt_find : s' < Nat.find hex := by omega
    have hnot : ¬ A * stageEps ε₀ s' ≤ tol := Nat.find_min hex hlt_find
    have hgt : tol < A * stageEps ε₀ s' := not_le.mp hnot
    have h2pow : (2 : ℝ) ^ (s' + 1) < 2 * A * ε₀ / tol := by
      rw [stageEps_def, inv_pow] at hgt
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ s' := by positivity
      have h1 : tol * (2 : ℝ) ^ s' < A * ε₀ := by
        have hm := mul_lt_mul_of_pos_right hgt hpos2
        have hcancel : A * (((2 : ℝ) ^ s')⁻¹ * ε₀) * (2 : ℝ) ^ s' = A * ε₀ := by
          field_simp [hpos2.ne']
        linarith
      rw [lt_div_iff₀ htol, pow_succ]
      linarith
    have hsq_eq : ((Real.sqrt 2) ^ (s' + 1)) ^ 2 = (2 : ℝ) ^ (s' + 1) := by
      rw [← pow_mul, mul_comm (s' + 1) 2, pow_mul, Real.sq_sqrt (by norm_num)]
    have hsq_le : (Real.sqrt 2) ^ (s' + 1) ≤ Real.sqrt (2 * A * ε₀ / tol) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt 2) ^ (s' + 1)), hsq_eq]
      exact Real.sqrt_le_sqrt h2pow.le
    linarith

/-- Explicit strongly convex iteration complexity `O(√(L / μ) ln(1 / tol))`:
for `0 < μ`, `0 < L`, `1 ≤ r`, and `0 < tol < 1`, setting
`K = ⌈log(1 / tol) / log(1 + √(μ / (2 * r * L)))⌉₊` gives
`((1 + √(μ / (2 * r * L)))⁻¹) ^ K ≤ tol` and
`K ≤ (1 + √(2 * r * L / μ)) * log(1 / tol) + 1`. -/
theorem inv_one_add_sqrt_pow_le_tol {μ L r tol : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hr : 1 ≤ r) (htol : 0 < tol) (htol1 : tol < 1) :
    let t := Real.sqrt (μ / (2 * r * L))
    let K := Nat.ceil (Real.log (1 / tol) / Real.log (1 + t))
    ((1 + t)⁻¹) ^ K ≤ tol ∧
      (K : ℝ) ≤ (1 + Real.sqrt (2 * r * L / μ)) * Real.log (1 / tol) + 1 := by
  intro t K
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hμ (by positivity))
  have hlog_t_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
  have hlog_tol_pos : 0 < Real.log (1 / tol) := Real.log_pos ((one_lt_div htol).mpr htol1)
  have hK_ge : Real.log (1 / tol) / Real.log (1 + t) ≤ (K : ℝ) := Nat.le_ceil _
  refine ⟨?_, ?_⟩
  · have hlog_le : Real.log (1 / tol) ≤ (K : ℝ) * Real.log (1 + t) :=
      (div_le_iff₀ hlog_t_pos).mp hK_ge
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos one_pos htol), ← Real.log_pow,
      Real.exp_log (pow_pos (by linarith : 0 < 1 + t) K)] at hexp
    have hinv := inv_anti₀ (div_pos one_pos htol) hexp
    rwa [one_div, inv_inv, ← inv_pow] at hinv
  · have hK_lt : (K : ℝ) < Real.log (1 / tol) / Real.log (1 + t) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlog_tol_pos.le hlog_t_pos.le)
    have hlog_lb : t / (1 + t) ≤ Real.log (1 + t) := by
      have h := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + t)
      have hident : 1 - (1 + t)⁻¹ = t / (1 + t) := by
        have hne : (1 + t : ℝ) ≠ 0 := by linarith
        field_simp [hne]; ring
      linarith
    have hinv_t : 1 / t = Real.sqrt (2 * r * L / μ) := by
      dsimp only [t]; rw [one_div, ← Real.sqrt_inv, inv_div]
    have hdiv_le : Real.log (1 / tol) / Real.log (1 + t) ≤
        (1 + Real.sqrt (2 * r * L / μ)) * Real.log (1 / tol) := by
      have hstep := div_le_div_of_nonneg_left hlog_tol_pos.le (by positivity : 0 < t / (1 + t))
        hlog_lb
      have heq : Real.log (1 / tol) / (t / (1 + t)) =
          (1 + Real.sqrt (2 * r * L / μ)) * Real.log (1 / tol) := by
        rw [← hinv_t]
        have hne1 : t ≠ 0 := ht_pos.ne'
        have hne2 : (1 + t : ℝ) ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring
      linarith
    linarith

/-- Terminal halving stage when `0 < μ ≤ ε₀`: there exists a first stage index `sStar` such that
`μ / 2 < stageEps ε₀ sStar ≤ μ`, every pre-terminal stage `j < sStar` satisfies
`μ < stageEps ε₀ j`, and the cumulative pre-terminal budget satisfies
`∑_{j < sStar} stageBudget m₀ j ≤ (m₀ + √2 + 1) * (√2 + 1) * √(2 * ε₀ / μ)`. -/
theorem exists_terminal_stage_of_pos (m₀ : ℕ) {μ ε₀ : ℝ} (hμ : 0 < μ) (hμε : μ ≤ ε₀) :
    ∃ sStar : ℕ, μ / 2 < stageEps ε₀ sStar ∧ stageEps ε₀ sStar ≤ μ ∧
      (∀ j < sStar, μ < stageEps ε₀ j) ∧
      ∑ j ∈ Finset.range sStar, (stageBudget m₀ j : ℝ) ≤
        ((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2 + 1) * Real.sqrt (2 * ε₀ / μ) := by
  classical
  have hε₀ : 0 < ε₀ := hμ.trans_le hμε
  have hex : ∃ s : ℕ, stageEps ε₀ s ≤ μ := by
    obtain ⟨s, hs⟩ := exists_nat_gt (ε₀ / μ)
    refine ⟨s, ?_⟩
    have hpow : (s : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self
    have hlt : ε₀ / μ < (2 : ℝ) ^ s := hs.trans hpow
    have hmul := (div_lt_iff₀ hμ).mp hlt
    rw [stageEps_def, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    linarith
  set sStar : ℕ := Nat.find hex with hsStar_def
  have hs_le : stageEps ε₀ sStar ≤ μ := Nat.find_spec hex
  have hs_pre : ∀ j < sStar, μ < stageEps ε₀ j := fun j hj ↦ not_le.mp (Nat.find_min hex hj)
  have hs_gt : μ / 2 < stageEps ε₀ sStar := by
    cases hs : sStar with
    | zero =>
      rw [stageEps_zero]; linarith
    | succ s' =>
      have hgt : μ < stageEps ε₀ s' := hs_pre s' (by omega)
      rw [stageEps_succ]; linarith
  refine ⟨sStar, hs_gt, hs_le, hs_pre, ?_⟩
  have hsum := sum_stageBudget_le m₀ sStar
  have hD_nn : 0 ≤ ((m₀ : ℝ) + Real.sqrt 2 + 1) * (Real.sqrt 2 + 1) := by positivity
  suffices hpow_le : (Real.sqrt 2) ^ sStar - 1 ≤ Real.sqrt (2 * ε₀ / μ) by
    exact hsum.trans (mul_le_mul_of_nonneg_left hpow_le hD_nn)
  have h2pow : (2 : ℝ) ^ sStar < 2 * ε₀ / μ := by
    rw [stageEps_def, inv_pow, ← div_eq_inv_mul] at hs_gt
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ sStar)).mp hs_gt
    rw [lt_div_iff₀ hμ]; linarith
  have hsq_eq : ((Real.sqrt 2) ^ sStar) ^ 2 = (2 : ℝ) ^ sStar := by
    rw [← pow_mul, mul_comm sStar 2, pow_mul, Real.sq_sqrt (by norm_num)]
  have hsq_le : (Real.sqrt 2) ^ sStar ≤ Real.sqrt (2 * ε₀ / μ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt 2) ^ sStar), hsq_eq]
    exact Real.sqrt_le_sqrt h2pow.le
  linarith

end MultiStageComplexity

end Papers.arxiv_2601_19013
