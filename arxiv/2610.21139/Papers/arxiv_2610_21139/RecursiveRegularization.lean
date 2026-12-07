module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2610_21139.MixedFidelityOracle
public import Papers.arxiv_2610_21139.ProjectedGradient
public import Papers.arxiv_2610_21139.SmoothConvex

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Recursive Regularization, Shifted Oracles, and Projected-Gradient Reduction

Recursive-regularization framework on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Source correspondence

Anchored to Swati Gupta and Tianjiao Li, *When is a better LLM worth paying for? Stochastic
Optimization with Switching Mixed-Fidelity Oracles*, `arXiv:2610.21139v1`
(`main_arXiv.tex`):
- Section 5.2 (Algorithm 4 setup): `rrLevelCount`, `rrRho`, `rrObj`, `rrOptPoint`, `rrOptVal`.
- Section 5.2, Lemma 4 & Appendix B.2: `rrEffVarSq`, `rrOracle`,
  `rrOracle_isMixedFidelityOracle`, `rrEffVarSq_expectation_le`.
- Section 5.2, Proposition 3 (`Eq. (5.21)`) & Appendix B.3:
  `rrDrift`, `rrDrift_sub_le`, `rr_pg_transfer_pointwise`, `rr_final_pg_sq_le`,
  `rrDrift_expectation_le`, `rr_pg_reduction`.

## Proof notes

In Appendix B.3, `L + ∑_{j=1}^{S-1} ρ_j = L + ρ_S - μ ∈ [2 L - μ, 3 L - μ)` rather than `≤ 2 L`
when `ρ_S > L + μ`; `(1 / (4 ρ_S)) ‖PG^{ϕ_{S-1}}(x̂_S)‖² ≤ ϕ_{S-1}(x̂_S) - ϕ_{S-1}^*` and constant
`6` in Proposition 3 still hold via `(3 L - ρ_S) ρ_S - 2 L² = (ρ_S - L)(2 L - ρ_S) ≥ 0`.
-/

public section

namespace Papers.arxiv_2610_21139

open MeasureTheory Set
open scoped ENNReal

private lemma icc_one_succ (k : ℕ) : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
private lemma succ_notMem_icc_one (k : ℕ) : k + 1 ∉ Finset.Icc 1 k := by
  simp only [Finset.mem_Icc]; omega
private lemma integrable_add_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun ω ↦ f ω + g ω) P := hf.add hg
private lemma integrable_sub_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun ω ↦ f ω - g ω) P := hf.sub hg
private lemma memLp_add_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    {f g : Ω → ℝ} (hf : MemLp f p P) (hg : MemLp g p P) : MemLp (fun ω ↦ f ω + g ω) p P :=
  hf.add hg
private lemma integrable_and_integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P ∧ ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    obtain ⟨hs_i, hs_e⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have ha_i := hg a (Finset.mem_insert_self a s); simp_rw [Finset.sum_insert ha]
    exact ⟨integrable_add_fun ha_i hs_i, by rw [integral_add ha_i hs_i, hs_e]⟩
private lemma memLp_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, MemLp (g i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, g i ω) p P := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact memLp_add_fun (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
private lemma mul_sqrt_div_eq {a b : ℝ} (ha : 0 < a) : a * Real.sqrt (b / a) = Real.sqrt (a * b) :=
  calc a * Real.sqrt (b / a) = Real.sqrt (a ^ 2) * Real.sqrt (b / a) := by rw [Real.sqrt_sq ha.le]
    _ = Real.sqrt (a ^ 2 * (b / a)) := (Real.sqrt_mul (sq_nonneg a) _).symm
    _ = Real.sqrt (a * b) := by congr 1; field_simp

/-! ### 1. Recursive-regularization parameters, objectives, and minimizers -/

section Parameters

/-- Number of recursive-regularization levels `S = 1 + ⌈log₂(L / μ)⌉`. -/
noncomputable def rrLevelCount (μ L : ℝ) : ℕ := 1 + Nat.ceil (Real.logb 2 (L / μ))
/-- Definitional unfolding of `rrLevelCount`. -/
theorem rrLevelCount_def (μ L : ℝ) : rrLevelCount μ L = 1 + Nat.ceil (Real.logb 2 (L / μ)) := by rfl
/-- `rrLevelCount μ L` is always at least `1`. -/
theorem one_le_rrLevelCount (μ L : ℝ) : 1 ≤ rrLevelCount μ L :=
  rrLevelCount_def μ L ▸ Nat.le_add_right 1 _

/-- Doubling regularization weight `ρ_j = 2 ^ (j - 1) * μ`. -/
def rrRho (μ : ℝ) (j : ℕ) : ℝ := (2 : ℝ) ^ (j - 1) * μ
/-- Definitional unfolding of `rrRho`. -/
theorem rrRho_def (μ : ℝ) (j : ℕ) : rrRho μ j = (2 : ℝ) ^ (j - 1) * μ := by rfl
/-- At level `1`, the regularization weight equals `μ`. -/
theorem rrRho_one (μ : ℝ) : rrRho μ 1 = μ := by rw [rrRho_def]; simp
/-- At successor level `j + 1`, the regularization weight equals `2 ^ j * μ`. -/
@[simp] theorem rrRho_succ (μ : ℝ) (j : ℕ) : rrRho μ (j + 1) = (2 : ℝ) ^ j * μ := by
  rw [rrRho_def, Nat.add_sub_cancel]
/-- For `0 < μ`, every regularization weight `rrRho μ j` is strictly positive. -/
theorem rrRho_pos {μ : ℝ} (hμ : 0 < μ) (j : ℕ) : 0 < rrRho μ j := by rw [rrRho_def]; positivity
/-- For `0 ≤ μ`, every regularization weight `rrRho μ j` is nonnegative. -/
theorem rrRho_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (j : ℕ) : 0 ≤ rrRho μ j := by rw [rrRho_def]; positivity
/-- Doubling relation `rrRho μ (j + 1) = 2 * rrRho μ j` for `1 ≤ j`. -/
theorem rrRho_two_mul (μ : ℝ) {j : ℕ} (hj : 1 ≤ j) : rrRho μ (j + 1) = 2 * rrRho μ j := by
  cases j with | zero => omega | succ k => rw [rrRho_succ, rrRho_succ, pow_succ']; ring
/-- Geometric sum `∑ i ∈ Icc 1 j, rrRho μ i = (2 ^ j - 1) * μ`. -/
theorem sum_rrRho_Icc (μ : ℝ) (j : ℕ) :
    ∑ i ∈ Finset.Icc 1 j, rrRho μ i = ((2 : ℝ) ^ j - 1) * μ := by
  induction j with | zero => simp | succ k ih =>
    rw [icc_one_succ, Finset.sum_insert (succ_notMem_icc_one k), ih, rrRho_succ, pow_succ']; ring
/-- Accumulated strong convexity modulus: `μ + ∑ i ∈ Icc 1 j, rrRho μ i = rrRho μ (j + 1)`. -/
theorem mu_add_sum_rrRho (μ : ℝ) (j : ℕ) :
    μ + ∑ i ∈ Finset.Icc 1 j, rrRho μ i = rrRho μ (j + 1) := by rw [sum_rrRho_Icc, rrRho_succ]; ring
/-- Lower bound `L ≤ rrRho μ (rrLevelCount μ L)` for `0 < μ ≤ L`. -/
theorem rrRho_rrLevelCount_ge {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    L ≤ rrRho μ (rrLevelCount μ L) := by
  rw [rrRho_def, rrLevelCount_def, Nat.add_sub_cancel_left]
  have hp := (Real.rpow_le_rpow_left_iff one_lt_two).mpr (Nat.le_ceil (Real.logb 2 (L / μ)))
  rw [Real.rpow_logb zero_lt_two (by norm_num) (div_pos (lt_of_lt_of_le hμ hμL) hμ),
    Real.rpow_natCast] at hp
  exact (div_le_iff₀ hμ).mp hp
/-- Upper bound `rrRho μ (rrLevelCount μ L) < 2 * L` for `0 < μ ≤ L`. -/
theorem rrRho_rrLevelCount_lt {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    rrRho μ (rrLevelCount μ L) < 2 * L := by
  rw [rrRho_def, rrLevelCount_def, Nat.add_sub_cancel_left]
  cases hk : Nat.ceil (Real.logb 2 (L / μ)) with
  | zero => simp only [pow_zero, one_mul]; linarith
  | succ n =>
    have hp := (Real.rpow_lt_rpow_left_iff one_lt_two).mpr
      (Nat.lt_ceil.mp (show n < Nat.ceil (Real.logb 2 (L / μ)) by omega))
    rw [Real.rpow_logb zero_lt_two (by norm_num) (div_pos (lt_of_lt_of_le hμ hμL) hμ),
      Real.rpow_natCast] at hp
    rw [pow_succ']; linarith [(lt_div_iff₀ hμ).mp hp]
/-- Smoothness upper bound `L + (2 ^ j - 1) * μ < 3 * L` for `j < rrLevelCount μ L`. -/
theorem rrObj_smoothness_lt_three_mul {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) {j : ℕ}
    (hj : j < rrLevelCount μ L) : L + ((2 : ℝ) ^ j - 1) * μ < 3 * L := by
  have hρ : (2 : ℝ) ^ j * μ ≤ rrRho μ (rrLevelCount μ L) := rrRho_def μ _ ▸
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_sub_one_of_lt hj)) hμ.le
  linarith [rrRho_rrLevelCount_lt hμ hμL]
/-- Smoothness upper bound `L + (2 ^ j - 1) * μ < 2 * L` for `j + 1 < rrLevelCount μ L`. -/
theorem rrObj_smoothness_lt_two_mul {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) {j : ℕ}
    (hj : j + 1 < rrLevelCount μ L) : L + ((2 : ℝ) ^ j - 1) * μ < 2 * L := by
  have hρ : (2 : ℝ) ^ (j + 1) * μ ≤ rrRho μ (rrLevelCount μ L) := rrRho_def μ _ ▸
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_sub_one_of_lt hj)) hμ.le
  rw [pow_succ'] at hρ; linarith [rrRho_rrLevelCount_lt hμ hμL]

end Parameters

section Objectives

variable {d : ℕ}

/-- Recursively regularized objective `ϕ_j` with `ϕ_0 = f` and
`ϕ_{j + 1}(x) = ϕ_j(x) + (rrRho μ (j + 1) / 2) * ‖x - xHat (j + 1)‖ ^ 2`. -/
noncomputable def rrObj (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (xHat : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d) → ℝ
  | 0 => f
  | j + 1 => fun x ↦ rrObj f μ xHat j x + rrRho μ (j + 1) / 2 * ‖x - xHat (j + 1)‖ ^ 2
/-- At level `0`, `rrObj` reduces to `f`. -/
@[simp] theorem rrObj_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (xHat : ℕ → EuclideanSpace ℝ (Fin d)) : rrObj f μ xHat 0 = f := by rfl
/-- One-step recursion equation for `rrObj`. -/
@[simp] theorem rrObj_succ (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rrObj f μ xHat (j + 1) x = rrObj f μ xHat j x + rrRho μ (j + 1) / 2 * ‖x - xHat (j + 1)‖ ^ 2 :=
  by rfl
/-- Evaluating `rrObj ... (j + 1)` at `xHat (j + 1)` drops the newest quadratic term. -/
theorem rrObj_succ_apply_center (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    rrObj f μ xHat (j + 1) (xHat (j + 1)) = rrObj f μ xHat j (xHat (j + 1)) := by simp
/-- Closed-form sum expansion of `rrObj`. -/
theorem rrObj_eq_add_sum (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rrObj f μ xHat j x = f x + ∑ i ∈ Finset.Icc 1 j, rrRho μ i / 2 * ‖x - xHat i‖ ^ 2 := by
  induction j with | zero => simp | succ k ih =>
    rw [rrObj_succ, ih, icc_one_succ, Finset.sum_insert (succ_notMem_icc_one k)]; ring
/-- Global differentiability of `rrObj f μ xHat j` when `f` is differentiable. -/
theorem differentiable_rrObj {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) (μ : ℝ)
    (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) : Differentiable ℝ (rrObj f μ xHat j) := by
  induction j with | zero => exact hf | succ k ih =>
    exact fun x ↦ (ih x).add ((((hasFDerivAt_id (𝕜 := ℝ) x).sub_const
      (xHat (k + 1))).norm_sq).const_mul (rrRho μ (k + 1) / 2)).differentiableAt
/-- Closed-form gradient of `rrObj f μ xHat j` for differentiable `f`. -/
theorem gradient_rrObj {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) (μ : ℝ)
    (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (rrObj f μ xHat j) x =
      gradient f x + ∑ i ∈ Finset.Icc 1 j, rrRho μ i • (x - xHat i) := by
  induction j with | zero => simp | succ k ih =>
    rw [show rrObj f μ xHat (k + 1) = fun z ↦ rrObj f μ xHat k z +
          rrRho μ (k + 1) / 2 * ‖z - xHat (k + 1)‖ ^ 2 from funext (rrObj_succ f μ xHat k),
      gradient_add_half_norm_sub_sq (differentiable_rrObj hf μ xHat k)
        (rrRho μ (k + 1)) (xHat (k + 1)) x, ih, icc_one_succ,
      Finset.sum_insert (succ_notMem_icc_one k)]; abel

/-- Exact strong convexity `rrRho μ (j + 1)` and smoothness `L + (2 ^ j - 1) * μ` of `rrObj`. -/
theorem rrObj_isSmoothStronglyConvex {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex μ L f) (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    IsSmoothStronglyConvex (rrRho μ (j + 1)) (L + ((2 : ℝ) ^ j - 1) * μ) (rrObj f μ xHat j) := by
  induction j with | zero => rw [rrObj_zero, Nat.zero_add, rrRho_one]; simpa using hf | succ k ih =>
    have h := ih.add_half_norm_sub_sq (rrRho_pos hf.mu_pos (k + 1)).le (xHat (k + 1))
    rwa [show rrRho μ (k + 1) + rrRho μ (k + 1) = rrRho μ (k + 2) by
        rw [rrRho_succ, rrRho_succ, pow_succ']; ring,
      show L + ((2 : ℝ) ^ k - 1) * μ + rrRho μ (k + 1) = L + ((2 : ℝ) ^ (k + 1) - 1) * μ by
        rw [rrRho_succ, pow_succ']; ring,
      show (fun x ↦ rrObj f μ xHat k x + rrRho μ (k + 1) / 2 * ‖x - xHat (k + 1)‖ ^ 2) =
        rrObj f μ xHat (k + 1) from funext fun x ↦ (rrObj_succ f μ xHat k x).symm] at h
/-- For `j < rrLevelCount μ L`, `rrObj f μ xHat j` is `(3 * L)`-smooth. -/
theorem rrObj_isSmoothStronglyConvex_of_lt_levelCount {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex μ L f) (xHat : ℕ → EuclideanSpace ℝ (Fin d)) {j : ℕ}
    (hj : j < rrLevelCount μ L) :
    IsSmoothStronglyConvex (rrRho μ (j + 1)) (3 * L) (rrObj f μ xHat j) :=
  (rrObj_isSmoothStronglyConvex hf xHat j).mono (rrRho_pos hf.mu_pos _) le_rfl
    (rrObj_smoothness_lt_three_mul hf.mu_pos hf.mu_le_L hj).le
/-- For `j + 1 < rrLevelCount μ L`, `rrObj f μ xHat j` is `(2 * L)`-smooth. -/
theorem rrObj_isSmoothStronglyConvex_of_succ_lt_levelCount {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    (xHat : ℕ → EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : j + 1 < rrLevelCount μ L) :
    IsSmoothStronglyConvex (rrRho μ (j + 1)) (2 * L) (rrObj f μ xHat j) :=
  (rrObj_isSmoothStronglyConvex hf xHat j).mono (rrRho_pos hf.mu_pos _) le_rfl
    (rrObj_smoothness_lt_two_mul hf.mu_pos hf.mu_le_L hj).le

/-- Optimal value `ϕ_j^* = inf_{x ∈ X} ϕ_j(x)`. -/
noncomputable def rrOptVal (X : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ) (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) : ℝ := optVal X (rrObj f μ xHat j)
/-- Definitional unfolding of `rrOptVal`. -/
theorem rrOptVal_def (X : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ) (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    rrOptVal X f μ xHat j = optVal X (rrObj f μ xHat j) := by rfl
/-- At level `0`, `rrOptVal` coincides with `optVal X f`. -/
@[simp] theorem rrOptVal_zero (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ) (xHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    rrOptVal X f μ xHat 0 = optVal X f := by rfl

end Objectives

section Minimizers

variable {d : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  (X : Set (EuclideanSpace ℝ (Fin d))) (hXne : X.Nonempty) (hXclosed : IsClosed X)
  (hXconv : Convex ℝ X) (hf : IsSmoothStronglyConvex μ L f)
include hXne hXclosed hXconv hf

/-- Unique constrained minimizer `x_j^* = argmin_{x ∈ X} ϕ_j(x)`. -/
noncomputable def rrOptPoint (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  optPoint X hXne hXclosed hXconv (rrObj_isSmoothStronglyConvex hf xHat j)
/-- Definitional unfolding of `rrOptPoint`. -/
theorem rrOptPoint_def (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    rrOptPoint X hXne hXclosed hXconv hf xHat j =
      optPoint X hXne hXclosed hXconv (rrObj_isSmoothStronglyConvex hf xHat j) := by rfl
/-- `rrOptPoint` lies in `X`. -/
theorem rrOptPoint_mem (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    rrOptPoint X hXne hXclosed hXconv hf xHat j ∈ X :=
  optPoint_mem X hXne hXclosed hXconv (rrObj_isSmoothStronglyConvex hf xHat j)
/-- `rrOptPoint` minimizes `rrObj f μ xHat j` over `X`. -/
theorem rrOptPoint_isMinOn (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    IsMinOn (rrObj f μ xHat j) X (rrOptPoint X hXne hXclosed hXconv hf xHat j) :=
  optPoint_isMinOn X hXne hXclosed hXconv (rrObj_isSmoothStronglyConvex hf xHat j)
/-- At level `0`, `rrOptPoint` coincides with `optPoint` of `f`. -/
@[simp] theorem rrOptPoint_zero (xHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    rrOptPoint X hXne hXclosed hXconv hf xHat 0 = optPoint X hXne hXclosed hXconv hf :=
  eq_optPoint_of_isMinOn hXne hXclosed hXconv hf (rrOptPoint_mem X hXne hXclosed hXconv hf xHat 0)
    (rrOptPoint_isMinOn X hXne hXclosed hXconv hf xHat 0)
/-- `rrOptVal` equals `rrObj` evaluated at `rrOptPoint`. -/
theorem rrOptVal_eq_apply_rrOptPoint (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    rrOptVal X f μ xHat j = rrObj f μ xHat j (rrOptPoint X hXne hXclosed hXconv hf xHat j) :=
  optVal_eq_apply_optPoint X hXne hXclosed hXconv (rrObj_isSmoothStronglyConvex hf xHat j)

/-- Lipschitz stability of `rrOptPoint` in the regularization centers `(xHat 1, ..., xHat j)`. -/
theorem rrOptPoint_norm_sub_le (xHat xHat' : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    ‖rrOptPoint X hXne hXclosed hXconv hf xHat j -
        rrOptPoint X hXne hXclosed hXconv hf xHat' j‖ ≤
      (1 / rrRho μ (j + 1)) * ∑ i ∈ Finset.Icc 1 j, rrRho μ i * ‖xHat i - xHat' i‖ := by
  let opt := rrOptPoint X hXne hXclosed hXconv hf; set xS := opt xHat j; set yS := opt xHat' j
  have hm₁ := rrOptPoint_mem X hXne hXclosed hXconv hf xHat j
  have hm₂ := rrOptPoint_mem X hXne hXclosed hXconv hf xHat' j
  have hϕ := rrObj_isSmoothStronglyConvex hf xHat j
  have hvi₁ := variational_ineq_of_isMinOn hXconv hϕ.differentiable hm₁
    (rrOptPoint_isMinOn X hXne hXclosed hXconv hf xHat j) yS hm₂
  have hvi₂ := variational_ineq_of_isMinOn hXconv
    (rrObj_isSmoothStronglyConvex hf xHat' j).differentiable hm₂
    (rrOptPoint_isMinOn X hXne hXclosed hXconv hf xHat' j) xS hm₁
  have hq₁ := hϕ.quad_lower xS yS; have hq₂ := hϕ.quad_lower yS xS
  rw [norm_sub_rev yS xS, show yS - xS = -(xS - yS) by abel, inner_neg_right] at hq₂
  rw [show yS - xS = -(xS - yS) by abel, inner_neg_right] at hvi₁
  have hgd : gradient (rrObj f μ xHat' j) yS - gradient (rrObj f μ xHat j) yS =
      ∑ i ∈ Finset.Icc 1 j, rrRho μ i • (xHat i - xHat' i) := by
    rw [gradient_rrObj hf.differentiable μ xHat' j yS, gradient_rrObj hf.differentiable μ xHat j yS,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_sub]; congr 1; abel
  have hcs : rrRho μ (j + 1) * ‖xS - yS‖ ^ 2 ≤
      (∑ i ∈ Finset.Icc 1 j, rrRho μ i * ‖xHat i - xHat' i‖) * ‖xS - yS‖ :=
    (show rrRho μ (j + 1) * ‖xS - yS‖ ^ 2 ≤ inner ℝ (gradient (rrObj f μ xHat' j) yS -
      gradient (rrObj f μ xHat j) yS) (xS - yS) by rw [inner_sub_left]; linarith).trans
        ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hgd ▸ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (rrRho_nonneg hf.mu_pos.le i)])) (norm_nonneg _)))
  have hρ : 0 < rrRho μ (j + 1) := rrRho_pos hf.mu_pos _
  rcases eq_or_lt_of_le (norm_nonneg (xS - yS)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (one_div_nonneg.mpr hρ.le)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (rrRho_nonneg hf.mu_pos.le i) (norm_nonneg _))
  · rw [sq, ← mul_assoc] at hcs
    have hdiv := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right hcs hpos)
      (one_div_nonneg.mpr hρ.le)
    rwa [← mul_assoc, one_div_mul_cancel hρ.ne', one_mul] at hdiv
/-- `rrOptPoint` depends only on `xHat i` for `i ∈ Icc 1 j`. -/
theorem rrOptPoint_congr {xHat xHat' : ℕ → EuclideanSpace ℝ (Fin d)} {j : ℕ}
    (h : ∀ i ∈ Finset.Icc 1 j, xHat i = xHat' i) :
    rrOptPoint X hXne hXclosed hXconv hf xHat j = rrOptPoint X hXne hXclosed hXconv hf xHat' j := by
  have hle := rrOptPoint_norm_sub_le X hXne hXclosed hXconv hf xHat xHat' j
  rw [Finset.sum_eq_zero fun i hi ↦ by rw [h i hi, sub_self, norm_zero, mul_zero], mul_zero] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

private noncomputable def rrOptPointVec (j : ℕ) (v : Fin j → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := rrOptPoint X hXne hXclosed hXconv hf
  (fun i ↦ if h : 1 ≤ i ∧ i ≤ j then v ⟨i - 1, by omega⟩ else 0) j
private lemma rrOptPointVec_apply_seq (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    rrOptPointVec X hXne hXclosed hXconv hf j (fun k : Fin j ↦ xHat (k.1 + 1)) =
      rrOptPoint X hXne hXclosed hXconv hf xHat j :=
  rrOptPoint_congr X hXne hXclosed hXconv hf fun i hi ↦ by
    have hb : 1 ≤ i ∧ i ≤ j := Finset.mem_Icc.mp hi
    simp only [hb, and_self, ↓reduceDIte]; congr 1; omega
private lemma lipschitzWith_one_rrOptPointVec (j : ℕ) :
    LipschitzWith 1 (rrOptPointVec X hXne hXclosed hXconv hf j) := by
  refine LipschitzWith.of_dist_le_mul fun v v' ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hρ : 0 < rrRho μ (j + 1) := rrRho_pos hf.mu_pos _
  refine (rrOptPoint_norm_sub_le X hXne hXclosed hXconv hf _ _ j).trans
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ by
      have hb : 1 ≤ i ∧ i ≤ j := Finset.mem_Icc.mp hi; simp only [hb, and_self, ↓reduceDIte]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (v - v') ⟨i - 1, by omega⟩)
        (rrRho_nonneg hf.mu_pos.le i)) (one_div_nonneg.mpr hρ.le)).trans ?_)
  rw [← Finset.sum_mul, ← mul_assoc, one_div_mul_eq_div]
  exact (mul_le_mul_of_nonneg_right ((div_le_one hρ).mpr
    (by linarith [mu_add_sum_rrRho μ j, hf.mu_pos])) (norm_nonneg _)).trans_eq (one_mul _)

/-- Borel measurability of `ω ↦ rrOptPoint ... (fun i ↦ xHat i ω) j` for measurable centers. -/
theorem measurable_rrOptPoint {Ω : Type*} [MeasurableSpace Ω]
    {xHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {j : ℕ}
    (hxHat : ∀ i ∈ Finset.Icc 1 j, Measurable (xHat i)) :
    Measurable (fun ω ↦ rrOptPoint X hXne hXclosed hXconv hf (fun i ↦ xHat i ω) j) := by
  rw [show (fun ω ↦ rrOptPoint X hXne hXclosed hXconv hf (fun i ↦ xHat i ω) j) =
      (rrOptPointVec X hXne hXclosed hXconv hf j) ∘ (fun ω (k : Fin j) ↦ xHat (k.1 + 1) ω) from
    funext fun ω ↦ (rrOptPointVec_apply_seq X hXne hXclosed hXconv hf _ j).symm]
  exact (lipschitzWith_one_rrOptPointVec X hXne hXclosed hXconv hf j).continuous.measurable.comp
    (Measurable.of_eval fun k : Fin j ↦ hxHat (k.1 + 1) (by simp only [Finset.mem_Icc]; omega))
/-- Borel measurability of `ω ↦ rrOptVal X f μ (fun i ↦ xHat i ω) j` for measurable centers. -/
theorem measurable_rrOptVal {Ω : Type*} [MeasurableSpace Ω]
    {xHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {j : ℕ}
    (hxHat : ∀ i ∈ Finset.Icc 1 j, Measurable (xHat i)) :
    Measurable (fun ω ↦ rrOptVal X f μ (fun i ↦ xHat i ω) j) := by
  have hxS := measurable_rrOptPoint X hXne hXclosed hXconv hf hxHat
  simp_rw [rrOptVal_eq_apply_rrOptPoint X hXne hXclosed hXconv hf, rrObj_eq_add_sum]
  exact (hf.differentiable.continuous.measurable.comp hxS).add (Finset.measurable_sum _
    fun i hi ↦ ((hxS.sub (hxHat i hi)).norm.pow_const 2).const_mul (rrRho μ i / 2))
/-- `L²` membership of `ω ↦ rrOptPoint ... (fun i ↦ xHat i ω) j` under any finite measure `P`. -/
theorem memLp_rrOptPoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {xHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {j : ℕ}
    (hxHat : ∀ i ∈ Finset.Icc 1 j, MemLp (xHat i) 2 P) :
    MemLp (fun ω ↦ rrOptPoint X hXne hXclosed hXconv hf (fun i ↦ xHat i ω) j) 2 P := by
  let opt := rrOptPoint X hXne hXclosed hXconv hf
  have haesm : AEStronglyMeasurable (fun ω ↦ opt (fun i ↦ xHat i ω) j) P := by
    rw [show (fun ω ↦ opt (fun i ↦ xHat i ω) j) = (rrOptPointVec X hXne hXclosed hXconv hf j) ∘
        (fun ω (k : Fin j) ↦ xHat (k.1 + 1) ω) from
      funext fun ω ↦ (rrOptPointVec_apply_seq X hXne hXclosed hXconv hf _ j).symm]
    exact ((lipschitzWith_one_rrOptPointVec X hXne hXclosed hXconv hf j).continuous.measurable
      |>.comp_aemeasurable (AEMeasurable.of_eval fun k ↦
        (hxHat (k.1 + 1) (by simp only [Finset.mem_Icc]; omega)).aestronglyMeasurable.aemeasurable)
      ).aestronglyMeasurable
  refine (memLp_add_fun (memLp_const ‖opt (fun _ ↦ 0) j‖) ((memLp_finset_sum_real (Finset.Icc 1 j)
    fun i hi ↦ (hxHat i hi).norm.const_mul (rrRho μ i)).const_mul (1 / rrRho μ (j + 1)))).mono'
      haesm (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlip := rrOptPoint_norm_sub_le X hXne hXclosed hXconv hf (fun i ↦ xHat i ω) (fun _ ↦ 0) j
  simp only [sub_zero] at hlip
  have htri := norm_add_le (opt (fun _ ↦ 0) j) (opt (fun i ↦ xHat i ω) j - opt (fun _ ↦ 0) j)
  rw [add_sub_cancel] at htri; linarith

/-- Monotonicity of optimal values: `rrOptVal X f μ xHat j ≤ rrOptVal X f μ xHat (j + 1)`. -/
theorem rrOptVal_mono (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    rrOptVal X f μ xHat j ≤ rrOptVal X f μ xHat (j + 1) := by
  rw [rrOptVal_eq_apply_rrOptPoint X hXne hXclosed hXconv hf xHat j,
    rrOptVal_eq_apply_rrOptPoint X hXne hXclosed hXconv hf xHat (j + 1), rrObj_succ]
  linarith [show rrObj f μ xHat j (rrOptPoint X hXne hXclosed hXconv hf xHat j) ≤
      rrObj f μ xHat j (rrOptPoint X hXne hXclosed hXconv hf xHat (j + 1)) from
    rrOptPoint_isMinOn X hXne hXclosed hXconv hf xHat j
      (rrOptPoint_mem X hXne hXclosed hXconv hf xHat (j + 1)),
    mul_nonneg (div_nonneg (rrRho_nonneg hf.mu_pos.le (j + 1)) zero_le_two)
      (sq_nonneg ‖rrOptPoint X hXne hXclosed hXconv hf xHat (j + 1) - xHat (j + 1)‖)]
/-- Suboptimality gap does not increase when stepping from `ϕ_j` to `ϕ_{j + 1}` at `xHat (j + 1)`.
-/
theorem rrObj_gap_succ_le (xHat : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    rrObj f μ xHat (j + 1) (xHat (j + 1)) - rrOptVal X f μ xHat (j + 1) ≤
      rrObj f μ xHat j (xHat (j + 1)) - rrOptVal X f μ xHat j := by
  rw [rrObj_succ_apply_center]; linarith [rrOptVal_mono X hXne hXclosed hXconv hf xHat j]

end Minimizers

section GrowthBounds

variable {d : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {X : Set (EuclideanSpace ℝ (Fin d))} (hXne : X.Nonempty) (hXclosed : IsClosed X)
  (hXconv : Convex ℝ X) (hf : IsSmoothStronglyConvex μ L f)

/-- Pointwise quadratic growth bound relative to `x_{j - 1}^*` for `1 ≤ j` and `xHat j ∈ X`. -/
theorem half_rrRho_norm_sub_prev_sq_le (xHat : ℕ → EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : 1 ≤ j)
    (hx : xHat j ∈ X) :
    rrRho μ j / 2 * ‖xHat j - rrOptPoint X hXne hXclosed hXconv hf xHat (j - 1)‖ ^ 2 ≤
      rrObj f μ xHat (j - 1) (xHat j) - rrOptVal X f μ xHat (j - 1) := by
  cases j with | zero => omega | succ k =>
    rw [Nat.add_sub_cancel, rrOptVal_eq_apply_rrOptPoint X hXne hXclosed hXconv hf xHat k]
    exact half_mu_norm_sub_sq_le_sub_of_isMinOn hXconv (rrObj_isSmoothStronglyConvex hf xHat k)
      (rrOptPoint_mem X hXne hXclosed hXconv hf xHat k)
      (rrOptPoint_isMinOn X hXne hXclosed hXconv hf xHat k) hx
/-- Pointwise quadratic growth bound relative to `x_j^*` in terms of the level-`j` gap. -/
theorem rrRho_norm_sub_curr_sq_le_curr (xHat : ℕ → EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : 1 ≤ j)
    (hx : xHat j ∈ X) :
    rrRho μ j * ‖xHat j - rrOptPoint X hXne hXclosed hXconv hf xHat j‖ ^ 2 ≤
      rrObj f μ xHat j (xHat j) - rrOptVal X f μ xHat j := by
  have hq := half_mu_norm_sub_sq_le_sub_of_isMinOn hXconv (rrObj_isSmoothStronglyConvex hf xHat j)
    (rrOptPoint_mem X hXne hXclosed hXconv hf xHat j)
    (rrOptPoint_isMinOn X hXne hXclosed hXconv hf xHat j) hx
  rwa [rrRho_two_mul μ hj, mul_div_cancel_left₀ _ two_ne_zero,
    ← rrOptVal_eq_apply_rrOptPoint X hXne hXclosed hXconv hf xHat j] at hq
/-- Pointwise quadratic growth bound relative to `x_j^*` in terms of the level-`(j - 1)` gap. -/
theorem rrRho_norm_sub_curr_sq_le (xHat : ℕ → EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : 1 ≤ j)
    (hx : xHat j ∈ X) :
    rrRho μ j * ‖xHat j - rrOptPoint X hXne hXclosed hXconv hf xHat j‖ ^ 2 ≤
      rrObj f μ xHat (j - 1) (xHat j) - rrOptVal X f μ xHat (j - 1) := by
  cases j with | zero => omega | succ k =>
    rw [Nat.add_sub_cancel]
    exact (rrRho_norm_sub_curr_sq_le_curr hXne hXclosed hXconv hf xHat
      (Nat.succ_pos k) hx).trans (rrObj_gap_succ_le X hXne hXclosed hXconv hf xHat k)

end GrowthBounds

/-! ### 2. Shifted mixed-fidelity oracles and noise preservation -/

section ShiftedOracle

variable {d : ℕ} {Ξ : Type*} (so : StochasticOracle d Ξ) (μ : ℝ)
  (xHat xStar : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ)

/-- Effective residual variance `σ_*² + L_var * ∑_{i=1}^j (ρ_i / 2) ‖x_{i-1}^* - x̂_i‖²`. -/
noncomputable def rrEffVarSq : ℝ := so.residualVarSq +
  so.stateModulus * ∑ i ∈ Finset.Icc 1 j, (rrRho μ i / 2) * ‖xStar (i - 1) - xHat i‖ ^ 2
/-- Definitional unfolding of `rrEffVarSq`. -/
theorem rrEffVarSq_def : rrEffVarSq so μ xHat xStar j = so.residualVarSq +
    so.stateModulus * ∑ i ∈ Finset.Icc 1 j, (rrRho μ i / 2) * ‖xStar (i - 1) - xHat i‖ ^ 2 := by rfl
/-- At level `0`, `rrEffVarSq` equals `so.residualVarSq`. -/
@[simp] theorem rrEffVarSq_zero : rrEffVarSq so μ xHat xStar 0 = so.residualVarSq := by
  rw [rrEffVarSq_def]; simp
/-- Nonnegativity of `rrEffVarSq`. -/
theorem rrEffVarSq_nonneg {so : StochasticOracle d Ξ} {μ : ℝ} (hres : 0 ≤ so.residualVarSq)
    (hmod : 0 ≤ so.stateModulus) (hμ : 0 ≤ μ) : 0 ≤ rrEffVarSq so μ xHat xStar j :=
  rrEffVarSq_def so μ xHat xStar j ▸ add_nonneg hres (mul_nonneg hmod (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (div_nonneg (rrRho_nonneg hμ i) zero_le_two) (sq_nonneg _)))

/-- Shifted stochastic oracle `G_j(x, ξ) = G(x, ξ) + ∑_{i=1}^j ρ_i (x - x̂_i)` for `ϕ_j`. -/
noncomputable def rrOracle : StochasticOracle d Ξ where
  query := fun x ξ ↦ so.query x ξ + ∑ i ∈ Finset.Icc 1 j, rrRho μ i • (x - xHat i)
  cost := so.cost; bias := so.bias; stateModulus := so.stateModulus
  residualVarSq := rrEffVarSq so μ xHat xStar j
/-- Definitional unfolding of `rrOracle`. -/
theorem rrOracle_def : rrOracle so μ xHat xStar j =
    { query := fun x ξ ↦ so.query x ξ + ∑ i ∈ Finset.Icc 1 j, rrRho μ i • (x - xHat i)
      cost := so.cost, bias := so.bias, stateModulus := so.stateModulus
      residualVarSq := rrEffVarSq so μ xHat xStar j } := by rfl
/-- Query evaluation of `rrOracle`. -/
@[simp] theorem rrOracle_query (x : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) :
    (rrOracle so μ xHat xStar j).query x ξ =
      so.query x ξ + ∑ i ∈ Finset.Icc 1 j, rrRho μ i • (x - xHat i) := by rfl
/-- Cost projection of `rrOracle`. -/
@[simp] theorem rrOracle_cost : (rrOracle so μ xHat xStar j).cost = so.cost := by rfl
/-- Bias projection of `rrOracle`. -/
@[simp] theorem rrOracle_bias : (rrOracle so μ xHat xStar j).bias = so.bias := by rfl
/-- State-dependent variance modulus projection of `rrOracle`. -/
@[simp] theorem rrOracle_stateModulus :
    (rrOracle so μ xHat xStar j).stateModulus = so.stateModulus := by rfl
/-- Residual variance projection of `rrOracle`. -/
@[simp] theorem rrOracle_residualVarSq :
    (rrOracle so μ xHat xStar j).residualVarSq = rrEffVarSq so μ xHat xStar j := by rfl

/-- Mean gradient of `rrOracle` under a probability measure `ν`. -/
theorem rrOracle_meanGrad [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    {x : EuclideanSpace ℝ (Fin d)} (hint : Integrable (so.query x) ν) :
    (rrOracle so μ xHat xStar j).meanGrad ν x =
      so.meanGrad ν x + ∑ i ∈ Finset.Icc 1 j, rrRho μ i • (x - xHat i) := by
  rw [StochasticOracle.meanGrad_def, StochasticOracle.meanGrad_def]; simp only [rrOracle_query]
  rw [integral_add hint (integrable_const _), integral_const, probReal_univ, one_smul]
/-- Exact bias preservation: `g_j(x) - ∇ϕ_j(x) = g(x) - ∇f(x)`. -/
theorem rrOracle_bias_eq [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    {x : EuclideanSpace ℝ (Fin d)} (hint : Integrable (so.query x) ν) :
    (rrOracle so μ xHat xStar j).meanGrad ν x - gradient (rrObj f μ xHat j) x =
      so.meanGrad ν x - gradient f x := by
  rw [rrOracle_meanGrad so μ xHat xStar j ν hint, gradient_rrObj hf μ xHat j x,
    add_sub_add_right_eq_sub]

/-- Objective-gap telescoping bound across recursive-regularization levels. -/
theorem rrObj_gap_telescoping {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hXconv : Convex ℝ X) (hf : IsSmoothStronglyConvex μ L f) (x : EuclideanSpace ℝ (Fin d)) :
    f x - optVal X f ≤ rrObj f μ xHat j x - rrOptVal X f μ xHat j +
      ∑ i ∈ Finset.Icc 1 j, (rrRho μ i / 2) *
        ‖rrOptPoint X hXne hXclosed hXconv hf xHat (i - 1) - xHat i‖ ^ 2 := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hopt : rrOptVal X f μ xHat (k + 1) ≤ rrOptVal X f μ xHat k + rrRho μ (k + 1) / 2 *
        ‖rrOptPoint X hXne hXclosed hXconv hf xHat k - xHat (k + 1)‖ ^ 2 := by
      rw [rrOptVal_eq_apply_rrOptPoint X hXne hXclosed hXconv hf xHat (k + 1),
        rrOptVal_eq_apply_rrOptPoint X hXne hXclosed hXconv hf xHat k, ← rrObj_succ]
      exact rrOptPoint_isMinOn X hXne hXclosed hXconv hf xHat (k + 1)
        (rrOptPoint_mem X hXne hXclosed hXconv hf xHat k)
    rw [icc_one_succ, Finset.sum_insert (succ_notMem_icc_one k), Nat.add_sub_cancel, rrObj_succ]
    linarith [mul_nonneg (div_nonneg (rrRho_nonneg hf.mu_pos.le (k + 1)) zero_le_two)
      (sq_nonneg ‖x - xHat (k + 1)‖)]

/-- For fixed centers `xHat`, `rrOracle` satisfies `IsMixedFidelityOracle` for `rrObj f μ xHat j`.
-/
theorem rrOracle_isMixedFidelityOracle [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    (hf : IsSmoothStronglyConvex μ L f) {so : StochasticOracle d Ξ}
    (hso : IsMixedFidelityOracle ν X f (optVal X f) so) :
    IsMixedFidelityOracle ν X (rrObj f μ xHat j) (rrOptVal X f μ xHat j)
      (rrOracle so μ xHat (rrOptPoint X hXne hXclosed hXconv hf xHat) j) := by
  refine ⟨hso.cost_nonneg, hso.bias_nonneg, hso.stateModulus_nonneg,
    rrEffVarSq_nonneg _ _ j hso.residualVarSq_nonneg hso.stateModulus_nonneg hf.mu_pos.le,
    ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [show Function.uncurry (rrOracle so μ xHat _ j).query = fun p : _ × Ξ ↦
        so.query p.1 p.2 + ∑ i ∈ Finset.Icc 1 j, rrRho μ i • (p.1 - xHat i) from funext fun _ ↦ rfl]
    exact hso.measurable_uncurry_query.add (Finset.measurable_sum _ fun i _ ↦
      (measurable_fst.sub measurable_const).const_smul (rrRho μ i))
  · exact (hso.memLp_query hx).add (memLp_const _)
  · rw [rrOracle_bias, rrOracle_bias_eq so μ xHat _ j ν hf.differentiable (hso.integrable_query hx)]
    exact hso.norm_meanGrad_sub_gradient_le hx
  · rw [rrOracle_stateModulus, rrOracle_residualVarSq, rrEffVarSq_def,
      show (fun ξ ↦ ‖(rrOracle so μ xHat _ j).query x ξ -
          (rrOracle so μ xHat _ j).meanGrad ν x‖ ^ 2) =
        fun ξ ↦ ‖so.query x ξ - so.meanGrad ν x‖ ^ 2 from funext fun ξ ↦ by
        rw [rrOracle_query, rrOracle_meanGrad so μ xHat _ j ν (hso.integrable_query hx),
          add_sub_add_right_eq_sub]]
    linarith [hso.variance_le hx, mul_le_mul_of_nonneg_left
      (rrObj_gap_telescoping xHat j X hXne hXclosed hXconv hf x) hso.stateModulus_nonneg]

end ShiftedOracle

/-! ### 3. Weighted drift and projected-gradient reduction -/

section DriftAndPointwise

variable {d : ℕ}

/-- Weighted minimizer drift `P_t = ∑_{j=1}^t ρ_j ‖x_t^* - x̂_j‖`. -/
noncomputable def rrDrift (μ : ℝ) (xHat xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 t, rrRho μ j * ‖xStar t - xHat j‖
/-- Definitional unfolding of `rrDrift`. -/
theorem rrDrift_def (μ : ℝ) (xHat xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    rrDrift μ xHat xStar t = ∑ j ∈ Finset.Icc 1 t, rrRho μ j * ‖xStar t - xHat j‖ := by rfl
/-- At level `0`, `rrDrift` vanishes. -/
@[simp] theorem rrDrift_zero (μ : ℝ) (xHat xStar : ℕ → EuclideanSpace ℝ (Fin d)) :
    rrDrift μ xHat xStar 0 = 0 := by rw [rrDrift_def]; simp
/-- Nonnegativity of `rrDrift` for `0 ≤ μ`. -/
theorem rrDrift_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (xHat xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    0 ≤ rrDrift μ xHat xStar t :=
  rrDrift_def μ xHat xStar t ▸ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (rrRho_nonneg hμ j) (norm_nonneg _)

/-- Pointwise one-step increment bound for `rrDrift` (`1 ≤ t`, `0 ≤ μ`). -/
theorem rrDrift_sub_le {μ : ℝ} (hμ : 0 ≤ μ) (xHat xStar : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 1 ≤ t) :
    rrDrift μ xHat xStar t - rrDrift μ xHat xStar (t - 1) ≤
      2 * rrRho μ t * ‖xStar t - xHat t‖ + rrRho μ t * ‖xHat t - xStar (t - 1)‖ := by
  cases t with | zero => omega | succ k =>
    rw [Nat.add_sub_cancel, rrDrift_def, rrDrift_def, icc_one_succ,
      Finset.sum_insert (succ_notMem_icc_one k)]
    have htri : ∑ j ∈ Finset.Icc 1 k, rrRho μ j * ‖xStar (k + 1) - xHat j‖ ≤
        (∑ j ∈ Finset.Icc 1 k, rrRho μ j) * ‖xStar (k + 1) - xStar k‖ +
          ∑ j ∈ Finset.Icc 1 k, rrRho μ j * ‖xStar k - xHat j‖ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [← mul_add]
        have htri_j : ‖xStar (k + 1) - xHat j‖ ≤
            ‖xStar (k + 1) - xStar k‖ + ‖xStar k - xHat j‖ := by
          simpa only [sub_add_sub_cancel] using
            norm_add_le (xStar (k + 1) - xStar k) (xStar k - xHat j)
        exact mul_le_mul_of_nonneg_left htri_j (rrRho_nonneg hμ j)
    have hopt : ‖xStar (k + 1) - xStar k‖ ≤
        ‖xStar (k + 1) - xHat (k + 1)‖ + ‖xHat (k + 1) - xStar k‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (xStar (k + 1) - xHat (k + 1)) (xHat (k + 1) - xStar k)
    have hstep := (mul_le_mul_of_nonneg_right (show ∑ j ∈ Finset.Icc 1 k, rrRho μ j ≤
      rrRho μ (k + 1) by linarith [mu_add_sum_rrRho μ k]) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hopt (rrRho_nonneg hμ _))
    linarith

variable {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  (hf : IsSmoothStronglyConvex μ L f)
include hXne hXclosed hXconv hf

/-- Pointwise difference between the original and regularized canonical projected-gradient
mappings at `xHat (rrLevelCount μ L)`. -/
theorem rr_pg_diff_le (xHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    let S := rrLevelCount μ L
    let xStar := rrOptPoint X hXne hXclosed hXconv hf xHat
    ‖projGradMapCanonical X hXne hXclosed hXconv L f (xHat S) -
        projGradMapCanonical X hXne hXclosed hXconv L (rrObj f μ xHat (S - 1)) (xHat S)‖ ≤
      rrDrift μ xHat xStar (S - 1) + rrRho μ S * ‖xHat S - xStar (S - 1)‖ := by
  intro S xStar; have hL : 0 < L := hf.L_pos
  have hpg := norm_projGradMap_sub_le hXne hXclosed hXconv f (rrObj f μ xHat (S - 1))
    (show 0 < 1 / (2 * L) by positivity) (xHat S)
  rw [← projGradMapCanonical_def, ← projGradMapCanonical_def] at hpg
  have hsum : ∑ j ∈ Finset.Icc 1 (S - 1), rrRho μ j ≤ rrRho μ S := by
    have h := mu_add_sum_rrRho μ (S - 1)
    rw [Nat.sub_add_cancel (one_le_rrLevelCount μ L)] at h; linarith [hf.mu_pos]
  refine hpg.trans ?_
  rw [show gradient f (xHat S) - gradient (rrObj f μ xHat (S - 1)) (xHat S) =
      -(∑ j ∈ Finset.Icc 1 (S - 1), rrRho μ j • (xHat S - xHat j)) by
        rw [gradient_rrObj hf.differentiable μ xHat (S - 1) (xHat S)]; abel, norm_neg]
  calc
    ‖∑ j ∈ Finset.Icc 1 (S - 1), rrRho μ j • (xHat S - xHat j)‖
        ≤ ∑ j ∈ Finset.Icc 1 (S - 1), ‖rrRho μ j • (xHat S - xHat j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 (S - 1),
          rrRho μ j * (‖xStar (S - 1) - xHat j‖ + ‖xHat S - xStar (S - 1)‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (rrRho_nonneg hf.mu_pos.le j)]
        have htri_j : ‖xHat S - xHat j‖ ≤
            ‖xStar (S - 1) - xHat j‖ + ‖xHat S - xStar (S - 1)‖ := by
          simpa only [sub_add_sub_cancel, add_comm] using
            norm_add_le (xHat S - xStar (S - 1)) (xStar (S - 1) - xHat j)
        exact mul_le_mul_of_nonneg_left htri_j (rrRho_nonneg hf.mu_pos.le j)
    _ ≤ rrDrift μ xHat xStar (S - 1) + rrRho μ S * ‖xHat S - xStar (S - 1)‖ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← rrDrift_def]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))

/-- Pointwise projected-gradient transfer: `‖PG^f(x̂_S)‖ ≤ P_{S-1} + 3 * ‖PG^{ϕ_{S-1}}(x̂_S)‖`. -/
theorem rr_pg_transfer_pointwise (xHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    let S := rrLevelCount μ L
    let xStar := rrOptPoint X hXne hXclosed hXconv hf xHat
    ‖projGradMapCanonical X hXne hXclosed hXconv L f (xHat S)‖ ≤
      rrDrift μ xHat xStar (S - 1) +
        3 * ‖projGradMapCanonical X hXne hXclosed hXconv L (rrObj f μ xHat (S - 1)) (xHat S)‖ := by
  intro S xStar; let pg := projGradMapCanonical X hXne hXclosed hXconv L
  have hϕ := rrObj_isSmoothStronglyConvex hf xHat (S - 1)
  rw [Nat.sub_add_cancel (one_le_rrLevelCount μ L)] at hϕ
  have hL : 0 < L := hf.L_pos; have hρ : 0 < rrRho μ S := rrRho_pos hf.mu_pos S
  have hdist := norm_sub_opt_le_projGradMap hXne hXclosed hXconv hϕ
    (rrOptPoint_mem X hXne hXclosed hXconv hf xHat (S - 1))
    (rrOptPoint_isMinOn X hXne hXclosed hXconv hf xHat (S - 1))
    (show 0 < 1 / (2 * L) by positivity)
    (by rw [div_le_div_iff₀ (by positivity) hϕ.L_pos]
        linarith [rrObj_smoothness_lt_three_mul hf.mu_pos hf.mu_le_L
          (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_rrLevelCount μ L))
            Nat.zero_lt_one)]) (xHat S)
  rw [← projGradMapCanonical_def] at hdist
  have hρd := mul_le_mul_of_nonneg_left hdist hρ.le
  rw [← mul_assoc, mul_div_cancel₀ _ hρ.ne'] at hρd
  have hdiff := rr_pg_diff_le hXne hXclosed hXconv hf xHat; dsimp only at hdiff
  have htri := norm_add_le (pg f (xHat S) - pg (rrObj f μ xHat (S - 1)) (xHat S))
    (pg (rrObj f μ xHat (S - 1)) (xHat S))
  rw [sub_add_cancel] at htri; linarith

/-- Sharp terminal-stage descent inequality:
`(1 / (4 * ρ_S)) * ‖PG^{ϕ_{S-1}}(x̂_S)‖ ^ 2 ≤ ϕ_{S-1}(x̂_S) - ϕ_{S-1}^*`. -/
theorem rr_final_pg_sq_le (xHat : ℕ → EuclideanSpace ℝ (Fin d))
    (hx : xHat (rrLevelCount μ L) ∈ X) :
    let S := rrLevelCount μ L
    (1 / (4 * rrRho μ S)) *
        ‖projGradMapCanonical X hXne hXclosed hXconv L (rrObj f μ xHat (S - 1)) (xHat S)‖ ^ 2 ≤
      rrObj f μ xHat (S - 1) (xHat S) - rrOptVal X f μ xHat (S - 1) := by
  intro S; have hϕ := rrObj_isSmoothStronglyConvex hf xHat (S - 1)
  rw [Nat.sub_add_cancel (one_le_rrLevelCount μ L)] at hϕ
  set Lϕ := L + ((2 : ℝ) ^ (S - 1) - 1) * μ
  have hL : 0 < L := hf.L_pos; have hρ : 0 < rrRho μ S := rrRho_pos hf.mu_pos S
  have hdesc := projGradMap_descent_le hXne hXclosed hXconv hϕ
    (show 0 < 1 / (2 * L) by positivity) hx
  rw [← projGradMapCanonical_def] at hdesc
  have hmin : rrOptVal X f μ xHat (S - 1) ≤ rrObj f μ xHat (S - 1)
      (projGradStep X hXne hXclosed hXconv (rrObj f μ xHat (S - 1)) (1 / (2 * L)) (xHat S)) := by
    rw [rrOptVal_eq_apply_rrOptPoint X hXne hXclosed hXconv hf xHat (S - 1)]
    exact rrOptPoint_isMinOn X hXne hXclosed hXconv hf xHat (S - 1)
      (projGradStep_mem X hXne hXclosed hXconv _ _ _)
  have hnum : 0 ≤ (4 * L - Lϕ) * rrRho μ S - 2 * L ^ 2 := by
    rw [show (4 * L - Lϕ) * rrRho μ S - 2 * L ^ 2 = (rrRho μ S - L) * (2 * L - rrRho μ S) +
      μ * rrRho μ S by dsimp only [Lϕ]; rw [rrRho_def]; ring]
    linarith [mul_nonneg (sub_nonneg.mpr (rrRho_rrLevelCount_ge hf.mu_pos hf.mu_le_L))
      (sub_nonneg.mpr (rrRho_rrLevelCount_lt hf.mu_pos hf.mu_le_L).le),
      mul_nonneg hf.mu_pos.le hρ.le]
  have hcoef : 1 / (4 * rrRho μ S) ≤ 1 / (2 * L) - (1 / (2 * L)) ^ 2 * Lϕ / 2 := by
    have hdeq : (1 / (2 * L) - (1 / (2 * L)) ^ 2 * Lϕ / 2) - 1 / (4 * rrRho μ S) =
        ((4 * L - Lϕ) * rrRho μ S - 2 * L ^ 2) / (8 * L ^ 2 * rrRho μ S) := by
      have hL0 : L ≠ 0 := hL.ne'; have hρ0 : rrRho μ S ≠ 0 := hρ.ne'; field_simp; ring
    linarith [hdeq ▸ div_nonneg hnum (show 0 ≤ 8 * L ^ 2 * rrRho μ S by positivity)]
  linarith [(mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans hdesc]

end DriftAndPointwise

section ExpectationBounds

private lemma mem_icc_mono {a b i : ℕ} (hab : a ≤ b) (hi : i ∈ Finset.Icc 1 a) :
    i ∈ Finset.Icc 1 b := by simp only [Finset.mem_Icc] at hi ⊢; omega

private lemma bound_of_scaled_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g gap : Ω → ℝ} {c δ : ℝ} (hc : 0 < c) (hg_m : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hgi : Integrable gap P) (hgl : ∫ ω, gap ω ∂P ≤ δ) (hpt : ∀ ω, c * g ω ≤ gap ω) :
    Integrable g P ∧ ∫ ω, g ω ∂P ≤ δ / c := by
  have hpt' : ∀ ω, g ω ≤ (1 / c) * gap ω := fun ω ↦ by
    have h := mul_le_mul_of_nonneg_left (hpt ω) (one_div_nonneg.mpr hc.le)
    rwa [← mul_assoc, one_div_mul_cancel hc.ne', one_mul] at h
  have hgi' : Integrable g P := (hgi.const_mul (1 / c)).mono' hg_m.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hg_nn ω)]; exact hpt' ω)
  refine ⟨hgi', (integral_mono hgi' (hgi.const_mul (1 / c)) hpt').trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hgl (one_div_nonneg.mpr hc.le)).trans_eq (one_div_mul_eq_div _ _)

private lemma norm_bound_of_scaled_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g gap : Ω → ℝ} {c δ : ℝ} (hc : 0 < c) (hg_m : Measurable g)
    (hg_nn : ∀ ω, 0 ≤ g ω) (hgi : Integrable gap P) (hgl : ∫ ω, gap ω ∂P ≤ δ)
    (hpt : ∀ ω, c * (g ω) ^ 2 ≤ gap ω) : Integrable g P ∧ ∫ ω, g ω ∂P ≤ Real.sqrt (δ / c) := by
  obtain ⟨hsq_i, hsq_l⟩ := bound_of_scaled_le hc (hg_m.pow_const 2) (fun _ ↦ sq_nonneg _)
    hgi hgl hpt
  have hg_i : Integrable g P := (integrable_add_fun (integrable_const (1 : ℝ)) hsq_i).mono'
    hg_m.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hg_nn ω)]; nlinarith [sq_nonneg (g ω - 1), hg_nn ω])
  refine ⟨hg_i, ?_⟩; set m := ∫ ω, g ω ∂P
  have hvar : 0 ≤ ∫ ω, ((g ω) ^ 2 - 2 * m * g ω + m ^ 2) ∂P := integral_nonneg fun ω ↦ by
    rw [show (g ω) ^ 2 - 2 * m * g ω + m ^ 2 = (g ω - m) ^ 2 by ring]; exact sq_nonneg _
  rw [integral_add (integrable_sub_fun hsq_i (hg_i.const_mul (2 * m))) (integrable_const (m ^ 2)),
    integral_sub hsq_i (hg_i.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hvar
  exact (Real.sqrt_sq (integral_nonneg hg_nn)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ L : ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  (hf : IsSmoothStronglyConvex μ L f) {xHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
include hXne hXclosed hXconv hf

/-- Expected squared distance from `xHat j` to `x_{j - 1}^*`: `≤ 2 * δ / rrRho μ j`. -/
theorem integral_norm_sub_prev_sq_le {δ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hx_mem : ∀ ω, xHat j ω ∈ X)
    (hx_meas : ∀ i ∈ Finset.Icc 1 j, Measurable (xHat i))
    (hgap_int : Integrable (fun ω ↦ rrObj f μ (fun k ↦ xHat k ω) (j - 1) (xHat j ω) -
      rrOptVal X f μ (fun k ↦ xHat k ω) (j - 1)) P)
    (hgap_le : ∫ ω, (rrObj f μ (fun k ↦ xHat k ω) (j - 1) (xHat j ω) -
      rrOptVal X f μ (fun k ↦ xHat k ω) (j - 1)) ∂P ≤ δ) :
    ∫ ω, ‖xHat j ω - rrOptPoint X hXne hXclosed hXconv hf (fun k ↦ xHat k ω) (j - 1)‖ ^ 2 ∂P ≤
      2 * δ / rrRho μ j := by
  have hxS := measurable_rrOptPoint X hXne hXclosed hXconv hf (j := j - 1) fun i hi ↦
    hx_meas i (mem_icc_mono (Nat.sub_le j 1) hi)
  have h := (bound_of_scaled_le (g := fun ω ↦ ‖xHat j ω -
      rrOptPoint X hXne hXclosed hXconv hf (fun k ↦ xHat k ω) (j - 1)‖ ^ 2)
    (div_pos (rrRho_pos hf.mu_pos j) zero_lt_two)
    (((hx_meas j (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩)).sub hxS).norm.pow_const 2)
    (fun _ ↦ sq_nonneg _) hgap_int hgap_le fun ω ↦
      half_rrRho_norm_sub_prev_sq_le hXne hXclosed hXconv hf (fun k ↦ xHat k ω) hj (hx_mem ω)).2
  rwa [div_div_eq_mul_div, mul_comm] at h

/-- Expected squared distance from `xHat j` to `x_j^*`: `≤ δ / rrRho μ j`. -/
theorem integral_norm_sub_curr_sq_le {δ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hx_mem : ∀ ω, xHat j ω ∈ X)
    (hx_meas : ∀ i ∈ Finset.Icc 1 j, Measurable (xHat i))
    (hgap_int : Integrable (fun ω ↦ rrObj f μ (fun k ↦ xHat k ω) (j - 1) (xHat j ω) -
      rrOptVal X f μ (fun k ↦ xHat k ω) (j - 1)) P)
    (hgap_le : ∫ ω, (rrObj f μ (fun k ↦ xHat k ω) (j - 1) (xHat j ω) -
      rrOptVal X f μ (fun k ↦ xHat k ω) (j - 1)) ∂P ≤ δ) :
    ∫ ω, ‖xHat j ω - rrOptPoint X hXne hXclosed hXconv hf (fun k ↦ xHat k ω) j‖ ^ 2 ∂P ≤
      δ / rrRho μ j :=
  (bound_of_scaled_le (g := fun ω ↦ ‖xHat j ω -
      rrOptPoint X hXne hXclosed hXconv hf (fun k ↦ xHat k ω) j‖ ^ 2) (rrRho_pos hf.mu_pos j)
    (((hx_meas j (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩)).sub
      (measurable_rrOptPoint X hXne hXclosed hXconv hf hx_meas)).norm.pow_const 2)
    (fun _ ↦ sq_nonneg _) hgap_int hgap_le fun ω ↦
      rrRho_norm_sub_curr_sq_le hXne hXclosed hXconv hf (fun k ↦ xHat k ω) hj (hx_mem ω)).2

/-- Expected effective residual variance bound for random recursive-regularization iterates. -/
theorem rrEffVarSq_expectation_le {Ξ : Type*} [IsProbabilityMeasure P] {so : StochasticOracle d Ξ}
    (hmod : 0 ≤ so.stateModulus) {δ : ℕ → ℝ} {j : ℕ}
    (hxHat_mem : ∀ i ∈ Finset.Icc 1 j, ∀ ω, xHat i ω ∈ X)
    (hxHat_meas : ∀ i ∈ Finset.Icc 1 j, Measurable (xHat i))
    (hgap_int : ∀ i ∈ Finset.Icc 1 j, Integrable (fun ω ↦
      rrObj f μ (fun k ↦ xHat k ω) (i - 1) (xHat i ω) -
        rrOptVal X f μ (fun k ↦ xHat k ω) (i - 1)) P)
    (hgap_le : ∀ i ∈ Finset.Icc 1 j, ∫ ω, (rrObj f μ (fun k ↦ xHat k ω) (i - 1) (xHat i ω) -
      rrOptVal X f μ (fun k ↦ xHat k ω) (i - 1)) ∂P ≤ δ i) :
    ∫ ω, rrEffVarSq so μ (fun i ↦ xHat i ω)
        (fun i ↦ rrOptPoint X hXne hXclosed hXconv hf (fun k ↦ xHat k ω) i) j ∂P ≤
      so.residualVarSq + so.stateModulus * ∑ i ∈ Finset.Icc 1 j, δ i := by
  let opt := rrOptPoint X hXne hXclosed hXconv hf
  have hterm : ∀ i ∈ Finset.Icc 1 j, Integrable (fun ω ↦ (rrRho μ i / 2) *
      ‖opt (fun k ↦ xHat k ω) (i - 1) - xHat i ω‖ ^ 2) P ∧
      ∫ ω, (rrRho μ i / 2) * ‖opt (fun k ↦ xHat k ω) (i - 1) - xHat i ω‖ ^ 2 ∂P ≤ δ i :=
    fun i hi ↦ by
      have hxS := measurable_rrOptPoint X hXne hXclosed hXconv hf (j := i - 1) fun r hr ↦
        hxHat_meas r (mem_icc_mono (le_trans (Nat.sub_le i 1) (Finset.mem_Icc.mp hi).2) hr)
      simpa only [div_one] using bound_of_scaled_le (g := fun ω ↦ (rrRho μ i / 2) *
          ‖opt (fun k ↦ xHat k ω) (i - 1) - xHat i ω‖ ^ 2) zero_lt_one
        (((hxS.sub (hxHat_meas i hi)).norm.pow_const 2).const_mul (rrRho μ i / 2))
        (fun _ ↦ mul_nonneg (div_nonneg (rrRho_nonneg hf.mu_pos.le i) zero_le_two) (sq_nonneg _))
        (hgap_int i hi) (hgap_le i hi) fun ω ↦ by
          rw [one_mul, norm_sub_rev]
          exact half_rrRho_norm_sub_prev_sq_le hXne hXclosed hXconv hf (fun k ↦ xHat k ω)
            (Finset.mem_Icc.mp hi).1 (hxHat_mem i hi ω)
  obtain ⟨hs_i, hs_e⟩ := integrable_and_integral_finset_sum_real (Finset.Icc 1 j)
    fun i hi ↦ (hterm i hi).1
  simp_rw [rrEffVarSq_def]
  rw [integral_add (integrable_const so.residualVarSq) (hs_i.const_mul so.stateModulus),
    integral_const, probReal_univ, one_smul, integral_const_mul, hs_e]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i hi ↦ (hterm i hi).2) hmod) _

private lemma integrable_and_rrDrift_expectation_le [IsProbabilityMeasure P] {δ : ℕ → ℝ} (t : ℕ)
    (h : ∀ i ∈ Finset.Icc 1 t, (∀ ω, xHat i ω ∈ X) ∧ Measurable (xHat i) ∧
      Integrable (fun ω ↦ rrObj f μ (fun k ↦ xHat k ω) (i - 1) (xHat i ω) -
        rrOptVal X f μ (fun k ↦ xHat k ω) (i - 1)) P ∧
      ∫ ω, (rrObj f μ (fun k ↦ xHat k ω) (i - 1) (xHat i ω) -
        rrOptVal X f μ (fun k ↦ xHat k ω) (i - 1)) ∂P ≤ δ i) :
    Integrable (fun ω ↦ rrDrift μ (fun i ↦ xHat i ω)
        (fun i ↦ rrOptPoint X hXne hXclosed hXconv hf (fun k ↦ xHat k ω) i) t) P ∧
      ∫ ω, rrDrift μ (fun i ↦ xHat i ω)
          (fun i ↦ rrOptPoint X hXne hXclosed hXconv hf (fun k ↦ xHat k ω) i) t ∂P ≤
        (2 + Real.sqrt 2) * ∑ j ∈ Finset.Icc 1 t, Real.sqrt (rrRho μ j * δ j) := by
  let opt := rrOptPoint X hXne hXclosed hXconv hf
  induction t with | zero => simp | succ k ih =>
    obtain ⟨ih_i, ih_le⟩ := ih fun i hi ↦ h i (mem_icc_mono (Nat.le_succ k) hi)
    have hk1 : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩
    obtain ⟨hmem, hmeas, hgi, hgl⟩ := h (k + 1) hk1
    have hρ : 0 < rrRho μ (k + 1) := rrRho_pos hf.mu_pos (k + 1)
    have hxS_c := measurable_rrOptPoint X hXne hXclosed hXconv hf fun i hi ↦ (h i hi).2.1
    have hxS_p := measurable_rrOptPoint X hXne hXclosed hXconv hf
      fun i hi ↦ (h i (mem_icc_mono (Nat.le_succ k) hi)).2.1
    let D : ℕ → Ω → ℝ := fun r ω ↦ rrDrift μ (fun i ↦ xHat i ω) (fun i ↦ opt (fun s ↦ xHat s ω) i) r
    let nC : Ω → ℝ := fun ω ↦ ‖xHat (k + 1) ω - opt (fun s ↦ xHat s ω) (k + 1)‖
    let nP : Ω → ℝ := fun ω ↦ ‖xHat (k + 1) ω - opt (fun s ↦ xHat s ω) k‖
    obtain ⟨hnC_i, hnC_cs⟩ := norm_bound_of_scaled_sq_le (g := nC) hρ (hmeas.sub hxS_c).norm
      (fun _ ↦ norm_nonneg _) hgi hgl fun ω ↦ rrRho_norm_sub_curr_sq_le hXne hXclosed hXconv hf
        (fun s ↦ xHat s ω) (Nat.succ_pos k) (hmem ω)
    obtain ⟨hnP_i, hnP_cs⟩ := norm_bound_of_scaled_sq_le (g := nP) (div_pos hρ zero_lt_two)
      (hmeas.sub hxS_p).norm (fun _ ↦ norm_nonneg _) hgi hgl fun ω ↦ by
        have hp := half_rrRho_norm_sub_prev_sq_le hXne hXclosed hXconv hf (fun s ↦ xHat s ω)
          (j := k + 1) (Nat.succ_pos k) (hmem ω); rwa [Nat.add_sub_cancel] at hp
    rw [div_div_eq_mul_div, mul_comm] at hnP_cs
    have hD_m : Measurable (D (k + 1)) := by
      simp_rw [D, rrDrift_def]
      exact Finset.measurable_sum _ fun j hj ↦ ((hxS_c.sub (h j hj).2.1).norm).const_mul _
    have hmid_i := integrable_add_fun ih_i (hnC_i.const_mul (2 * rrRho μ (k + 1)))
    have hrhs_i := integrable_add_fun hmid_i (hnP_i.const_mul (rrRho μ (k + 1)))
    have hpt : ∀ ω, D (k + 1) ω ≤ D k ω + 2 * rrRho μ (k + 1) * nC ω + rrRho μ (k + 1) * nP ω :=
      fun ω ↦ by
        have hd := rrDrift_sub_le hf.mu_pos.le (fun i ↦ xHat i ω) (fun i ↦ opt (fun r ↦ xHat r ω) i)
          (t := k + 1) (Nat.succ_pos k)
        rw [Nat.add_sub_cancel, norm_sub_rev (opt _ (k + 1))] at hd; linarith
    have hD_i : Integrable (D (k + 1)) P := hrhs_i.mono' hD_m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (rrDrift_nonneg hf.mu_pos.le _ _ _)]; exact hpt ω)
    refine ⟨hD_i, ?_⟩
    have hmono := integral_mono hD_i hrhs_i hpt
    rw [integral_add hmid_i (hnP_i.const_mul _), integral_add ih_i (hnC_i.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    have h1 : rrRho μ (k + 1) * ∫ ω, nC ω ∂P ≤ Real.sqrt (rrRho μ (k + 1) * δ (k + 1)) := by
      simpa only [mul_sqrt_div_eq hρ] using mul_le_mul_of_nonneg_left hnC_cs hρ.le
    have h2 : rrRho μ (k + 1) * ∫ ω, nP ω ∂P ≤
        Real.sqrt 2 * Real.sqrt (rrRho μ (k + 1) * δ (k + 1)) := by
      have hm := mul_le_mul_of_nonneg_left hnP_cs hρ.le
      rwa [mul_sqrt_div_eq hρ,
        show rrRho μ (k + 1) * (2 * δ (k + 1)) = 2 * (rrRho μ (k + 1) * δ (k + 1)) by ring,
        Real.sqrt_mul zero_le_two] at hm
    rw [icc_one_succ, Finset.sum_insert (succ_notMem_icc_one k)]; linarith

/-- Expected weighted-drift bound `E[P_t] ≤ (2 + √2) * ∑ j ∈ Icc 1 t, √(ρ_j δ_j)`. -/
theorem rrDrift_expectation_le [IsProbabilityMeasure P] {δ : ℕ → ℝ} (t : ℕ)
    (hxHat_mem : ∀ i ∈ Finset.Icc 1 t, ∀ ω, xHat i ω ∈ X)
    (hxHat_meas : ∀ i ∈ Finset.Icc 1 t, Measurable (xHat i))
    (hgap_int : ∀ i ∈ Finset.Icc 1 t, Integrable (fun ω ↦
      rrObj f μ (fun k ↦ xHat k ω) (i - 1) (xHat i ω) -
        rrOptVal X f μ (fun k ↦ xHat k ω) (i - 1)) P)
    (hgap_le : ∀ i ∈ Finset.Icc 1 t, ∫ ω, (rrObj f μ (fun k ↦ xHat k ω) (i - 1) (xHat i ω) -
      rrOptVal X f μ (fun k ↦ xHat k ω) (i - 1)) ∂P ≤ δ i) :
    ∫ ω, rrDrift μ (fun i ↦ xHat i ω)
        (fun i ↦ rrOptPoint X hXne hXclosed hXconv hf (fun k ↦ xHat k ω) i) t ∂P ≤
      (2 + Real.sqrt 2) * ∑ j ∈ Finset.Icc 1 t, Real.sqrt (rrRho μ j * δ j) :=
  (integrable_and_rrDrift_expectation_le hXne hXclosed hXconv hf t
    fun i hi ↦ ⟨hxHat_mem i hi, hxHat_meas i hi, hgap_int i hi, hgap_le i hi⟩).2

/-- Recursive-regularization projected-gradient reduction:
`E[‖PG_X(x̂_S)‖] ≤ (2 + √2) * ∑_{j=1}^{S-1} √(ρ_j δ_j) + 6 * √(ρ_S δ_S)`
with `S = rrLevelCount μ L`. -/
theorem rr_pg_reduction [IsProbabilityMeasure P] {δ : ℕ → ℝ}
    (hxHat_mem : ∀ i ∈ Finset.Icc 1 (rrLevelCount μ L), ∀ ω, xHat i ω ∈ X)
    (hxHat_meas : ∀ i ∈ Finset.Icc 1 (rrLevelCount μ L), Measurable (xHat i))
    (hgap_int : ∀ i ∈ Finset.Icc 1 (rrLevelCount μ L), Integrable (fun ω ↦
      rrObj f μ (fun k ↦ xHat k ω) (i - 1) (xHat i ω) -
        rrOptVal X f μ (fun k ↦ xHat k ω) (i - 1)) P)
    (hgap_le : ∀ i ∈ Finset.Icc 1 (rrLevelCount μ L), ∫ ω,
      (rrObj f μ (fun k ↦ xHat k ω) (i - 1) (xHat i ω) -
        rrOptVal X f μ (fun k ↦ xHat k ω) (i - 1)) ∂P ≤ δ i) :
    ∫ ω, ‖projGradMapCanonical X hXne hXclosed hXconv L f (xHat (rrLevelCount μ L) ω)‖ ∂P ≤
      (2 + Real.sqrt 2) * ∑ j ∈ Finset.Icc 1 (rrLevelCount μ L - 1),
        Real.sqrt (rrRho μ j * δ j) +
      6 * Real.sqrt (rrRho μ (rrLevelCount μ L) * δ (rrLevelCount μ L)) := by
  set S := rrLevelCount μ L
  have hS : S ∈ Finset.Icc 1 S := Finset.mem_Icc.mpr ⟨one_le_rrLevelCount μ L, le_rfl⟩
  obtain ⟨hd_i, hd_le⟩ := integrable_and_rrDrift_expectation_le hXne hXclosed hXconv hf (S - 1)
    fun i hi ↦ ⟨hxHat_mem i (mem_icc_mono (Nat.sub_le S 1) hi),
      hxHat_meas i (mem_icc_mono (Nat.sub_le S 1) hi),
      hgap_int i (mem_icc_mono (Nat.sub_le S 1) hi), hgap_le i (mem_icc_mono (Nat.sub_le S 1) hi)⟩
  set gPhi : Ω → ℝ := fun ω ↦ ‖projGradMapCanonical X hXne hXclosed hXconv L
    (rrObj f μ (fun k ↦ xHat k ω) (S - 1)) (xHat S ω)‖
  set gF : Ω → ℝ := fun ω ↦ ‖projGradMapCanonical X hXne hXclosed hXconv L f (xHat S ω)‖
  have hgPhi_m : Measurable gPhi := by
    have hgrad : Measurable (fun ω ↦
        gradient (rrObj f μ (fun k ↦ xHat k ω) (S - 1)) (xHat S ω)) := by
      simp_rw [gradient_rrObj hf.differentiable μ _ (S - 1)]
      exact (hf.hasLipschitzGrad.continuous_grad.measurable.comp (hxHat_meas S hS)).add
        (Finset.measurable_sum _ fun i hi ↦ ((hxHat_meas S hS).sub
          (hxHat_meas i (mem_icc_mono (Nat.sub_le S 1) hi))).const_smul (rrRho μ i))
    simp_rw [gPhi, projGradMapCanonical_def, projGradMap_def, projGradStep_def]
    exact (((hxHat_meas S hS).sub ((measurable_euclidProj X hXne hXclosed hXconv).comp
      ((hxHat_meas S hS).sub (hgrad.const_smul (1 / (2 * L)))))).const_smul
        (1 / (1 / (2 * L)))).norm
  have hρ : 0 < rrRho μ S := rrRho_pos hf.mu_pos S
  obtain ⟨hgPhi_i, hgPhi_le⟩ := norm_bound_of_scaled_sq_le (g := gPhi)
    (show 0 < 1 / (4 * rrRho μ S) by positivity) hgPhi_m (fun _ ↦ norm_nonneg _)
    (hgap_int S hS) (hgap_le S hS) fun ω ↦
      rr_final_pg_sq_le hXne hXclosed hXconv hf (fun k ↦ xHat k ω) (hxHat_mem S hS ω)
  rw [show δ S / (1 / (4 * rrRho μ S)) = 2 ^ 2 * (rrRho μ S * δ S) by
      rw [div_eq_mul_inv, one_div, inv_inv]; ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two] at hgPhi_le
  have hpt : ∀ ω, gF ω ≤ rrDrift μ (fun i ↦ xHat i ω) (fun i ↦
      rrOptPoint X hXne hXclosed hXconv hf (fun k ↦ xHat k ω) i) (S - 1) + 3 * gPhi ω :=
    fun ω ↦ rr_pg_transfer_pointwise hXne hXclosed hXconv hf (fun k ↦ xHat k ω)
  have hrhs_i := integrable_add_fun hd_i (hgPhi_i.const_mul 3)
  have hgF_i : Integrable gF P := hrhs_i.mono'
    (((measurable_projGradMap X hXne hXclosed hXconv hf (1 / (2 * L))).comp
      (hxHat_meas S hS)).norm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω)
  have hfin := integral_mono hgF_i hrhs_i hpt
  rw [integral_add hd_i (hgPhi_i.const_mul 3), integral_const_mul] at hfin; linarith

end ExpectationBounds

end Papers.arxiv_2610_21139
