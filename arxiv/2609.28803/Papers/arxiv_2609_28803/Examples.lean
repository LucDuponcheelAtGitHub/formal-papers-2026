module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Shahsavand and M. Abolghasemi,
   "New Generalized Dual Banach Frames", arXiv:2609.28803 (v1),
   https://arxiv.org/abs/2609.28803.
   Original paper copyright (c) 2026 S. Shahsavand and M. Abolghasemi, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2609_28803.Defs

import Mathlib.Analysis.PSeries

/-!
# Concrete Sequence-Space and Hilbert-Space Examples

This module formalizes the concrete examples and boundary counterexamples from Sections 1–3 of
S. Shahsavand and M. Abolghasemi, *New Generalized Dual Banach Frames* (`arXiv:2609.28803v1`),
using 0-indexed natural numbers `ℕ`:

* **Example 1.2**: The damped reconstruction operator `S_l : ℓ^∞ →L[𝕜] ℓ^1` sending
  `c ↦ (i ↦ c i / (i + 1)^2)` is bounded with `‖S_l c‖ ≤ (∑' i, 1 / (i + 1 : ℝ)^2) * ‖c‖`,
  satisfies the damping estimate `(1 / C) * ‖S_l (U x)‖ ≤ ‖U x‖ ≤ ‖x‖` and scaled identity
  `S_l (U x) i = x i / (i + 1)^2`, and does not yield exact identity reconstruction
  (`erratum_example1_2_not_exact_reconstruct`, failing at `e_1`).
* **Example 1.4**: On `c₀ = C₀(ℕ, 𝕜)`, the unit vectors `{e_i}` do not form a Banach frame for
  `c₀*` with respect to `ℓ^∞` because no uniform lower frame bound holds on partial coordinate
  sums (`erratum_example1_4_no_lower_bound_lp_infty`), whereas taking `X_a = ℓ^1` with the
  isometric duality map `S_r c = ∑' i, c i • evalCLM i` yields a Banach frame for `c₀*` with
  optimal frame bounds `A = B = 1` (`example1_4_dualSpaceBanachFrame_lp_one`).
* **Example 2.2**: The canonical unit basis `{e_i}` of `ℓ^1` and coordinate functionals `{f_i}`
  form a dual Banach frame with respect to `ℓ^1`, expand every `x ∈ ℓ^1` in norm, expand every
  `φ ∈ (ℓ^1)*` in the weak* topology, and expand `φ ∈ (ℓ^1)*` in norm whenever `φ(e_i) → 0`.
* **Examples 2.4 & 2.5**: Duplicated-basis Hilbert-space dual Banach frames `(f_1, x)` and
  `(f_2, x)` over `X_a = ℓ^2`, together with their rescaled `g`-dual Banach frames
  `(4 • f_1, x)` and `(4 • f_2, x)` associated with `A = (1 / 4) • id_H`.
* **Example 2.14**: Diagonal invertible operator `A(x)_i = α_i x_i` (`0 < c₁ ≤ ‖α_i‖ ≤ c₂`) on
  `ℓ^2` yielding a `g`-dual Banach frame `(e_i^*, A⁻¹ e_i)`.
* **Examples 3.2 & 3.3**: Scalar multiples `f_i = λ e_i^*` on `ℓ^2` separating pseudo-duality
  (`λ ≠ 0`) from approximate duality (`‖1 - λ‖ < 1`) at `λ = 1 / 2` and `λ = 2`.
* **Example 3.6**: Rank-one reflection `A = id - 2 R` (`R^2 = R`, `R x = (∑' i, x_i / (i + 1)) e_0`)
  on `ℓ^2(ℕ, ℝ)` giving a `g`-dual Banach frame that is not approximately dual (`‖id - V U‖ ≥ 2`),
  alongside `(id - 2 R) ∘ (id + R) ≠ id` (`erratum_example3_6_inverse_formula`).
* **Additional source counterexamples**: Sharpness of `1 / B ≤ ‖S_I‖` (`erratum_sec1_opNorm_bound`),
  the necessity of `S_Λ⁻¹` in linear combinations (`erratum_thm2_15_arbitrary_invertible_fails`),
  the conjugated operator `ψ⁻¹ A ψ⁻¹` vs `ψ A ψ⁻¹` (`erratum_thm2_18_conj_operator`), and the
  operator-norm bound in perturbation stability (`erratum_thm3_8_norm_inv_bound`).
-/

public section

namespace Papers.arxiv_2609_28803

open Filter Function Set Topology
open SequenceSpace NormedSpace ContinuousLinearMap
open scoped ENNReal ZeroAtInfty InnerProductSpace

/-! ### Private summability and sequence helpers -/

private theorem summable_one_div_succ_sq :
    Summable fun i : ℕ ↦ 1 / ((i + 1 : ℝ) ^ 2) := by
  have h0 : Summable fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 one_lt_two
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h0

private theorem tsum_one_div_succ_sq_pos :
    0 < ∑' i : ℕ, 1 / ((i + 1 : ℝ) ^ 2) :=
  summable_one_div_succ_sq.tsum_pos (fun _ ↦ by positivity) 0 (by norm_num)

private theorem summable_norm_lp_one {𝕜 : Type*} [RCLike 𝕜]
    (x : lp (fun _ : ℕ ↦ 𝕜) 1) : Summable fun i : ℕ ↦ ‖x i‖ := by
  have h := (lp.memℓp x).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  simpa using h

private theorem summable_norm_sq_lp_two {𝕜 : Type*} [RCLike 𝕜]
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) : Summable fun i : ℕ ↦ ‖x i‖ ^ 2 := by
  have h := (lp.memℓp x).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa using h

private theorem lp_two_norm_sq {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖x‖ ^ 2 = ∑' i : ℕ, ‖x i‖ ^ 2 := by
  rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have h0 : 0 ≤ ∑' i : ℕ, ‖x i‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.rpow_two ((∑' i : ℕ, ‖x i‖ ^ 2) ^ (1 / 2 : ℝ)), ← Real.rpow_mul h0]
  norm_num

private theorem tendsto_norm_lp_two_zero {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    Tendsto (fun k : ℕ ↦ ‖x k‖) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    (summable_norm_sq_lp_two x).tendsto_atTop_zero (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  have hlt : ‖x k‖ ^ 2 < ε ^ 2 := by
    simpa [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)] using hN k hk
  nlinarith [norm_nonneg (x k)]

private noncomputable def lpOneToLpInfty (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  LinearMap.mkContinuous
    { toFun x := ⟨(x : ℕ → 𝕜), memℓp_infty ⟨‖x‖, Set.forall_mem_range.2 fun i ↦
        lp.norm_apply_le_norm one_ne_zero x i⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1
    fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg x) fun i ↦
        lp.norm_apply_le_norm one_ne_zero x i

private theorem lpOneToLpInfty_apply {𝕜 : Type*} [RCLike 𝕜]
    (x : lp (fun _ : ℕ ↦ 𝕜) 1) (i : ℕ) :
    lpOneToLpInfty 𝕜 x i = x i := (rfl)

/-- Canonical coordinate embedding `r ↦ Pi.single 0 r` of `ℝ` into `ℕ → ℝ`. -/
def realSeqLM : ℝ →ₗ[ℝ] (ℕ → ℝ) where
  toFun r := Pi.single 0 r
  map_add' r s := by ext i; by_cases hi : i = 0 <;> simp [hi]
  map_smul' a r := by ext i; by_cases hi : i = 0 <;> simp [hi]

@[simp] theorem realSeqLM_apply_zero (r : ℝ) : realSeqLM r 0 = r := by
  simp [realSeqLM]

@[simp] theorem realSeqLM_apply_ne {i : ℕ} (hi : i ≠ 0) (r : ℝ) : realSeqLM r i = 0 := by
  simp [realSeqLM, hi]

/-! ### Section 1: Example 1.2 and Example 1.4 -/

section Example1_2

variable (𝕜 : Type*) [RCLike 𝕜]

private theorem norm_succ_sq (i : ℕ) : ‖((i + 1 : 𝕜) ^ 2)‖ = ((i + 1 : ℝ) ^ 2) := by
  rw [norm_pow, ← Nat.cast_one, ← Nat.cast_add, RCLike.norm_natCast, Nat.cast_add, Nat.cast_one]

private theorem example1_2_memℓp (c : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    Memℓp (fun i : ℕ ↦ c i / ((i + 1 : 𝕜) ^ 2)) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (summable_one_div_succ_sq.mul_left ‖c‖)
  have hden_pos : (0 : ℝ) < (i + 1 : ℝ) ^ 2 := by positivity
  rw [norm_div, norm_succ_sq 𝕜 i, div_eq_inv_mul, ← one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero c i) (by positivity)

/-- The damped reconstruction operator `S_l : ℓ^∞ →L[𝕜] ℓ^1` from Example 1.2 of
`arXiv:2609.28803`, defined by `S_l c i = c i / (i + 1)^2` (0-indexed). -/
noncomputable def example12ReconstructCLM :
    lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
  LinearMap.mkContinuous
    { toFun c := ⟨fun i ↦ c i / ((i + 1 : 𝕜) ^ 2), example1_2_memℓp 𝕜 c⟩
      map_add' c d := by ext i; exact add_div (c i) (d i) (((i + 1 : 𝕜)) ^ 2)
      map_smul' r c := by ext i; exact mul_div_assoc r (c i) (((i + 1 : 𝕜)) ^ 2) }
    (∑' i : ℕ, 1 / ((i + 1 : ℝ) ^ 2))
    fun c ↦ by
      rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero]
      have hterm (i : ℕ) :
          ‖c i / ((i + 1 : 𝕜) ^ 2)‖ ≤ (1 / ((i + 1 : ℝ) ^ 2)) * ‖c‖ := by
        have hden_pos : (0 : ℝ) < (i + 1 : ℝ) ^ 2 := by positivity
        rw [norm_div, norm_succ_sq 𝕜 i, div_eq_inv_mul, ← one_div]
        exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero c i)
          (by positivity)
      have hsum_norm : Summable fun i : ℕ ↦ ‖c i / ((i + 1 : 𝕜) ^ 2)‖ :=
        summable_norm_lp_one ⟨fun i ↦ c i / ((i + 1 : 𝕜) ^ 2), example1_2_memℓp 𝕜 c⟩
      exact (Summable.tsum_le_tsum hterm hsum_norm
        (summable_one_div_succ_sq.mul_right ‖c‖)).trans_eq
        (summable_one_div_succ_sq.tsum_mul_right ‖c‖)

/-- Coordinate evaluation of `example12ReconstructCLM`. -/
@[simp] theorem example1_2_reconstructCLM_apply (c : lp (fun _ : ℕ ↦ 𝕜) ∞) (i : ℕ) :
    example12ReconstructCLM 𝕜 c i = c i / ((i + 1 : 𝕜) ^ 2) := (rfl)

/-- Norm bound `‖S_l c‖ ≤ (∑' i, 1 / (i + 1)^2) * ‖c‖` for Example 1.2. -/
theorem example1_2_norm_reconstructCLM_le (c : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    ‖example12ReconstructCLM 𝕜 c‖ ≤ (∑' i : ℕ, 1 / ((i + 1 : ℝ) ^ 2)) * ‖c‖ :=
  ((example12ReconstructCLM 𝕜).le_opNorm c).trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ tsum_one_div_succ_sq_pos.le _) (norm_nonneg c))

/-- The coordinate functionals on `ℓ^1` satisfy `IsAnalysisBessel` with respect to `ℓ^∞`. -/
theorem example1_2_isAnalysisBessel :
    IsAnalysisBessel (lpToSeqLM 𝕜 ∞) (fun i ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 i) := by
  rw [isAnalysisBessel_def]
  exact ⟨lpOneToLpInfty 𝕜, fun _ ↦ by ext i; simp [lpOneToLpInfty_apply]⟩

/-- Scaled reconstruction and damping bounds in Example 1.2: for every `x ∈ ℓ^1`,
`S_l (U x) i = x i / (i + 1)^2` and `(1 / C) * ‖S_l (U x)‖ ≤ ‖U x‖ ≤ ‖x‖` where
`C = ∑' i, 1 / (i + 1)^2`. -/
theorem example1_2_damping_and_scaled_reconstruct (x : lp (fun _ : ℕ ↦ 𝕜) 1) :
    let U := analysisCLM (example1_2_isAnalysisBessel 𝕜)
    let C := ∑' i : ℕ, 1 / ((i + 1 : ℝ) ^ 2)
    (∀ i : ℕ, example12ReconstructCLM 𝕜 (U x) i = x i / ((i + 1 : 𝕜) ^ 2)) ∧
      (1 / C) * ‖example12ReconstructCLM 𝕜 (U x)‖ ≤ ‖U x‖ ∧ ‖U x‖ ≤ 1 * ‖x‖ := by
  have hU : analysisCLM (example1_2_isAnalysisBessel 𝕜) = lpOneToLpInfty 𝕜 :=
    analysisCLM_eq_of_apply (isBKSpace_lp_infty 𝕜) (example1_2_isAnalysisBessel 𝕜)
      fun _ ↦ by ext i; simp [lpOneToLpInfty_apply]
  dsimp only
  rw [hU]
  refine ⟨fun _ ↦ rfl, ?_, ?_⟩
  · rw [one_div, inv_mul_le_iff₀ tsum_one_div_succ_sq_pos]
    exact example1_2_norm_reconstructCLM_le 𝕜 (lpOneToLpInfty 𝕜 x)
  · rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg x) fun i ↦
      lp.norm_apply_le_norm one_ne_zero x i

/-- **Source Erratum (Example 1.2)**: With `S_l c i = c i / (i + 1)^2`, the pair
`({f_i}, S_l)` does not reconstruct `x = e_1` identically (`S_l (U e_1) 1 = 1 / 4 ≠ 1`), so it is
not a Banach frame in the sense of Definition 1.1. -/
theorem erratum_example1_2_not_exact_reconstruct :
    ¬ IsBanachFrame (lpToSeqLM 𝕜 ∞) (fun i ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 i)
        (example12ReconstructCLM 𝕜) := by
  intro h
  rw [isBanachFrame_def] at h
  let x : lp (fun _ : ℕ ↦ 𝕜) 1 := lp.single (E := fun _ : ℕ ↦ 𝕜) 1 1 1
  have hrec := h.2.2 x (lpOneToLpInfty 𝕜 x) (by ext i; simp [lpOneToLpInfty_apply])
  have h1 := congrArg (fun z : lp (fun _ : ℕ ↦ 𝕜) 1 ↦ z 1) hrec
  simp only [example1_2_reconstructCLM_apply, lpOneToLpInfty_apply, x, lp.single_apply,
    Pi.single_eq_same] at h1
  norm_num at h1

end Example1_2

section Example1_4

variable (𝕜 : Type*) [RCLike 𝕜]

/-- **Source Erratum (Example 1.4)**: On `X = C₀(ℕ, 𝕜)`, the canonical unit vectors
`x_i = single i 1` do not form a Banach frame for `StrongDual 𝕜 C₀(ℕ, 𝕜)` with respect to
`X_a = ℓ^∞`: the finite sums `φ_N = ∑_{i < N} evalCLM i` satisfy `‖φ_N‖ ≥ N` while
`‖{φ_N(x_i)}‖_{ℓ^∞} ≤ 1`. -/
theorem erratum_example1_4_no_lower_bound_lp_infty :
    ¬ ∃ S_r : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜),
      IsDualSpaceBanachFrame (lpToSeqLM 𝕜 ∞)
        (fun i : ℕ ↦ ZeroAtInftyContinuousMap.single i (1 : 𝕜)) S_r := by
  rintro ⟨S_r, h⟩
  rw [isDualSpaceBanachFrame_def] at h
  obtain ⟨A, hA, B, -, hbounds⟩ := h.2.1
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / A)
  let φ : StrongDual 𝕜 C₀(ℕ, 𝕜) := ∑ i ∈ Finset.range N, ZeroAtInftyContinuousMap.evalCLM 𝕜 i
  let c : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    ⟨fun j ↦ if j < N then (1 : 𝕜) else 0,
      memℓp_infty ⟨1, Set.forall_mem_range.2 fun j ↦ by split_ifs <;> simp⟩⟩
  have hc_eq : lpToSeqLM 𝕜 ∞ c = fun j ↦ φ (ZeroAtInftyContinuousMap.single j (1 : 𝕜)) := by
    ext j
    simp only [lpToSeqLM_apply, c, φ, sum_apply,
      ZeroAtInftyContinuousMap.evalCLM_apply, ZeroAtInftyContinuousMap.single_apply]
    by_cases hj : j < N
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hmem; exact (hmem (Finset.mem_range.2 hj)).elim
    · simp only [hj, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hij : i ≠ j := by have := Finset.mem_range.1 hi; omega
      simp [hij]
  have hc_norm : ‖c‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun j ↦ by
    change ‖if j < N then (1 : 𝕜) else 0‖ ≤ 1
    split_ifs <;> simp
  let u : C₀(ℕ, 𝕜) := ∑ j ∈ Finset.range N, ZeroAtInftyContinuousMap.single j (1 : 𝕜)
  have hu_norm : ‖u‖ ≤ 1 := (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun k ↦ by
    simp only [u, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
      ZeroAtInftyContinuousMap.single_apply]
    by_cases hk : k < N
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk.symm]
      · intro hmem; exact (hmem (Finset.mem_range.2 hk)).elim
    · rw [Finset.sum_eq_zero]
      · simp
      · intro j hj
        have hjk : k ≠ j := by have := Finset.mem_range.1 hj; omega
        simp [hjk]
  have hφu : φ u = (N : 𝕜) := by
    simp only [φ, u, sum_apply, map_sum,
      ZeroAtInftyContinuousMap.evalCLM_apply, ZeroAtInftyContinuousMap.single_apply]
    have hrow (j : ℕ) (hj : j ∈ Finset.range N) :
        (∑ i ∈ Finset.range N, if i = j then (1 : 𝕜) else 0) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hmem; exact (hmem hj).elim
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hN_le : (N : ℝ) ≤ ‖φ‖ := by
    calc (N : ℝ) = ‖(N : 𝕜)‖ := (RCLike.norm_natCast N).symm
      _ = ‖φ u‖ := by rw [hφu]
      _ ≤ ‖φ‖ * ‖u‖ := φ.le_opNorm u
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg φ)
      _ = ‖φ‖ := mul_one ‖φ‖
  have hA_le : A * (N : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hN_le hA.le).trans ((hbounds φ c hc_eq).1.trans hc_norm)
  have h1_lt : 1 < A * (N : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hA).1 hN
  linarith

/-- The dual reconstruction operator `S_r : ℓ^1 →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)` for `c₀*`, given by
`ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ`. -/
noncomputable def example14ReconstructCLM :
    lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜) :=
  (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).toContinuousLinearEquiv.toContinuousLinearMap

/-- Series expansion `S_r c = ∑' i, c i • evalCLM 𝕜 i` for `example14ReconstructCLM`. -/
theorem example1_4_reconstructCLM_eq_tsum (c : lp (fun _ : ℕ ↦ 𝕜) 1) :
    example14ReconstructCLM 𝕜 c = ∑' i : ℕ, c i • ZeroAtInftyContinuousMap.evalCLM 𝕜 i := by
  have heval_le (i : ℕ) : ‖ZeroAtInftyContinuousMap.evalCLM (α := ℕ) 𝕜 i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun (g : C₀(ℕ, 𝕜)) ↦ by
      rw [one_mul, ZeroAtInftyContinuousMap.evalCLM_apply]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm g i
  have hsum : Summable fun i : ℕ ↦ c i • ZeroAtInftyContinuousMap.evalCLM 𝕜 i :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦
      (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left
        (heval_le i) (norm_nonneg _)).trans_eq (mul_one _)))
      (summable_norm_lp_one c)).of_norm
  ext f
  have happly :
      (∑' i : ℕ, c i • ZeroAtInftyContinuousMap.evalCLM 𝕜 i) f =
        ∑' i : ℕ, c i * f i := by
    simpa [smul_apply, ZeroAtInftyContinuousMap.evalCLM_apply, smul_eq_mul] using
      (hsum.hasSum.map (ContinuousLinearMap.apply 𝕜 𝕜 f)
        (ContinuousLinearMap.continuous _)).tsum_eq.symm
  simp only [example14ReconstructCLM, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, ZeroAtInftyContinuousMap.dualEquiv_apply, happly]

/-- **Positive Repaired Example 1.4**: Taking `X_a = ℓ^1` instead of `ℓ^∞`, the canonical unit
vectors `x_i = single i 1` in `C₀(ℕ, 𝕜)` together with `example14ReconstructCLM` form a Banach
frame for `StrongDual 𝕜 C₀(ℕ, 𝕜)` with optimal frame bounds `A = 1` and `B = 1`. -/
theorem example1_4_dualSpaceBanachFrame_lp_one :
    IsDualSpaceBanachFrame (lpToSeqLM 𝕜 1)
      (fun i : ℕ ↦ ZeroAtInftyContinuousMap.single i (1 : 𝕜))
      (example14ReconstructCLM 𝕜) := by
  rw [isDualSpaceBanachFrame_def]
  refine ⟨fun φ ↦ ⟨(ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm φ, ?_⟩,
    ⟨1, zero_lt_one, 1, zero_lt_one, fun φ c hc ↦ ?_⟩, fun φ c hc ↦ ?_⟩
  · ext i
    simp
  · have hc_eq : c = (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm φ :=
      lpToSeqLM_injective 𝕜 1 (by ext i; simpa using congrFun hc i)
    rw [hc_eq, LinearIsometryEquiv.norm_map, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · have hc_eq : c = (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm φ :=
      lpToSeqLM_injective 𝕜 1 (by ext i; simpa using congrFun hc i)
    rw [hc_eq]
    exact (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).apply_symm_apply φ

end Example1_4

/-! ### Section 2: Example 2.2, Examples 2.4 & 2.5, and Example 2.14 -/

section Example2_2

variable (𝕜 : Type*) [RCLike 𝕜]

/-- **Example 2.2 (Norm expansion in `ℓ^1` and dual Banach frame over `ℓ^1`)**:
With `X = X_a = ℓ^1`, `x_i = lp.single 1 i 1`, and `f_i = lp.evalCLM 𝕜 _ 1 i`, `(f, x)` is a
dual Banach frame in `ℓ^1`, and `∑_{i < n} f_i(v) x_i → v` in norm for every `v ∈ ℓ^1`. -/
theorem example2_2_isDualBanachFrame :
    IsDualBanachFrame (lpToSeqLM 𝕜 1)
      (fun i ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 i)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i 1) := by
  rw [isDualBanachFrame_def, isAnalysisBessel_def, isSynthesisBessel_def]
  refine ⟨⟨ContinuousLinearMap.id 𝕜 _, fun _ ↦ by ext i; simp⟩,
    ⟨ContinuousLinearMap.id 𝕜 _, fun c ↦ ?_⟩, fun v ↦ ?_⟩
  · simpa using
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top).toSchauderBasis.tendsto_proj c
  · simpa using
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top).toSchauderBasis.tendsto_proj v

/-- **Example 2.2 (Weak* and `c₀`-norm dual expansion in `(ℓ^1)*`)**:
For every `φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)`, the partial sums
`∑_{i < n} φ(e_i) f_i` converge weak* to `φ` on `ℓ^1`, and converge in operator norm to `φ`
whenever `φ(e_i) → 0`. -/
theorem example2_2_dual_weakStar_and_c0_norm (φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) :
    let x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i 1
    let f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
      fun i ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 i
    (∀ v : lp (fun _ : ℕ ↦ 𝕜) 1,
      Tendsto (fun n ↦ (∑ i ∈ Finset.range n, φ (x i) • f i) v) atTop (𝓝 (φ v))) ∧
    (Tendsto (fun i ↦ φ (x i)) atTop (𝓝 0) →
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, φ (x i) • f i) atTop (𝓝 φ)) := by
  dsimp only
  have hnorm_v (v : lp (fun _ : ℕ ↦ 𝕜) 1) :
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n,
        lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 i v • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i 1)
        atTop (𝓝 v) := by
    simpa using
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top).toSchauderBasis.tendsto_proj v
  refine ⟨fun v ↦ ?_, fun h0 ↦ ?_⟩
  · have hEq (n : ℕ) :
        (∑ i ∈ Finset.range n,
          φ (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i 1) • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 i) v =
        φ (∑ i ∈ Finset.range n,
          lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 i v • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i 1) := by
      simp [map_sum, mul_comm]
    simp_rw [hEq]
    exact (φ.continuous.tendsto v).comp (hnorm_v v)
  · rw [Metric.tendsto_atTop] at h0 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h0 (ε / 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hop : ‖(∑ i ∈ Finset.range n,
        φ (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i 1) • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 i) - φ‖ ≤
        ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      let tail : lp (fun _ : ℕ ↦ 𝕜) 1 :=
        v - ∑ i ∈ Finset.range n,
          lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 i v • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i 1
      have hval :
          ((∑ i ∈ Finset.range n,
              φ (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i 1) • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 i) -
            φ) v = -φ tail := by
        simp [tail, map_sub, map_sum, mul_comm]
      have htail_coord (k : ℕ) : tail k = if n ≤ k then v k else 0 := by
        have hproj :=
          lp.unconditionalBasis_proj_apply (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top
            (Finset.range n) v k
        simp only [GeneralSchauderBasis.proj_apply, lp.unconditionalBasis_coord,
          lp.unconditionalBasis_apply, Finset.mem_range] at hproj
        simp only [tail, lp.coeFn_sub, Pi.sub_apply]
        rw [hproj]
        split_ifs with hk hnk
        · omega
        · exact sub_self (v k)
        · exact sub_zero (v k)
        · omega
      have ht_lim :
          Tendsto (fun m ↦ ∑ i ∈ Finset.range m,
            φ (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i 1) * tail i) atTop (𝓝 (φ tail)) := by
        have ht := (φ.continuous.tendsto tail).comp (hnorm_v tail)
        refine ht.congr fun m ↦ ?_
        simp [map_sum, mul_comm]
      have hbdd (m : ℕ) :
          ‖∑ i ∈ Finset.range m, φ (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i 1) * tail i‖ ≤
            (ε / 2) * ‖v‖ := by
        calc ‖∑ i ∈ Finset.range m, φ (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i 1) * tail i‖
            ≤ ∑ i ∈ Finset.range m, ‖φ (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i 1) * tail i‖ :=
              norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range m, (ε / 2) * ‖v i‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_mul, htail_coord i]
              split_ifs with hni
              · have hiN : N ≤ i := hn.trans hni
                have hφi : ‖φ (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i 1)‖ ≤ ε / 2 := by
                  simpa [dist_zero_right] using (hN i hiN).le
                exact mul_le_mul_of_nonneg_right hφi (norm_nonneg _)
              · simp only [norm_zero, mul_zero]
                positivity
          _ = (ε / 2) * ∑ i ∈ Finset.range m, ‖v i‖ := by rw [← Finset.mul_sum]
          _ ≤ (ε / 2) * ‖v‖ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
              simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero]
              exact (summable_norm_lp_one v).sum_le_tsum (Finset.range m)
                fun _ _ ↦ norm_nonneg _
      rw [hval, norm_neg]
      exact le_of_tendsto ht_lim.norm (Eventually.of_forall hbdd)
    linarith

end Example2_2

section Examples2_4And2_5

/-- Scalar multiplication `x ↦ c • x` as a continuous linear equivalence for `c ≠ 0`. -/
noncomputable def smulCLE {𝕜 H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (c : 𝕜) (hc : c ≠ 0) : H ≃L[𝕜] H :=
  ContinuousLinearEquiv.equivOfInverse
    (c • ContinuousLinearMap.id 𝕜 H)
    (c⁻¹ • ContinuousLinearMap.id 𝕜 H)
    (fun x ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
        inv_mul_cancel₀ hc, one_smul])
    (fun x ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
        mul_inv_cancel₀ hc, one_smul])

@[simp] theorem smulCLE_apply {𝕜 H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (c : 𝕜) (hc : c ≠ 0) (x : H) :
    smulCLE c hc x = c • x := (rfl)

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Duplicated orthonormal basis sequence `x_{2k} = x_{2k+1} = b_k` from Examples 2.4 and 2.5. -/
noncomputable def example24Vec (b : HilbertBasis ℕ 𝕜 H) (i : ℕ) : H :=
  b (i / 2)

omit [CompleteSpace H] in
@[simp] theorem example2_4_vec_two_mul (b : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example24Vec b (2 * k) = b k := by
  simp [example24Vec]

omit [CompleteSpace H] in
@[simp] theorem example2_4_vec_two_mul_add_one (b : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example24Vec b (2 * k + 1) = b k := by
  have hk : (2 * k + 1) / 2 = k := by omega
  simp [example24Vec, hk]

/-- Functional sequence `f_1` from Example 2.4:
`f_1 (2 k) = ⟪b_k + b_{k+1}, ·⟫` and `f_1 (2 k + 1) = ⟪-b_{k+1}, ·⟫`. -/
noncomputable def example24Func (b : HilbertBasis ℕ 𝕜 H) (i : ℕ) : StrongDual 𝕜 H :=
  if i % 2 = 0 then
    (InnerProductSpace.toDual 𝕜 H) (b (i / 2) + b (i / 2 + 1))
  else
    (InnerProductSpace.toDual 𝕜 H) (-b (i / 2 + 1))

@[simp] theorem example2_4_func_two_mul (b : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example24Func b (2 * k) = (InnerProductSpace.toDual 𝕜 H) (b k + b (k + 1)) := by
  simp [example24Func]

@[simp] theorem example2_4_func_two_mul_add_one (b : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example24Func b (2 * k + 1) = (InnerProductSpace.toDual 𝕜 H) (-b (k + 1)) := by
  have hk : (2 * k + 1) / 2 = k := by omega
  simp [example24Func, hk]

/-- Functional sequence `f_2` from Example 2.5:
`f_2 (2 k) = f_2 (2 k + 1) = ⟪(1 / 2) • b_k, ·⟫`. -/
noncomputable def example25Func (b : HilbertBasis ℕ 𝕜 H) (i : ℕ) : StrongDual 𝕜 H :=
  (InnerProductSpace.toDual 𝕜 H) ((1 / 2 : 𝕜) • b (i / 2))

@[simp] theorem example2_5_func_two_mul (b : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example25Func b (2 * k) = (InnerProductSpace.toDual 𝕜 H) ((1 / 2 : 𝕜) • b k) := by
  simp [example25Func]

@[simp] theorem example2_5_func_two_mul_add_one (b : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    example25Func b (2 * k + 1) = (InnerProductSpace.toDual 𝕜 H) ((1 / 2 : 𝕜) • b k) := by
  have hk : (2 * k + 1) / 2 = k := by omega
  simp [example25Func, hk]

private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), g i = ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private theorem norm_add_sq_le {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h2 : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]

private theorem summable_even_odd_of_summable {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun k : ℕ ↦ f (2 * k)) ∧ Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
  ⟨hf.comp_injective fun _ _ h ↦ by omega, hf.comp_injective fun _ _ h ↦ by omega⟩

private theorem summable_of_even_odd {f : ℕ → ℝ} (hf0 : ∀ n : ℕ, 0 ≤ f n)
    (heven : Summable fun k : ℕ ↦ f (2 * k)) (hodd : Summable fun k : ℕ ↦ f (2 * k + 1)) :
    Summable f := by
  refine summable_of_sum_range_le hf0 (c := (∑' k, f (2 * k)) + ∑' k, f (2 * k + 1)) fun n ↦ ?_
  have hsub : ∑ i ∈ Finset.range n, f i ≤ ∑ i ∈ Finset.range (2 * n), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ hf0 _
  rw [sum_range_two_mul, Finset.sum_add_distrib] at hsub
  exact hsub.trans (add_le_add
    (heven.sum_le_tsum (Finset.range n) fun _ _ ↦ hf0 _)
    (hodd.sum_le_tsum (Finset.range n) fun _ _ ↦ hf0 _))

private theorem summable_even_odd_of_pair {f : ℕ → ℝ} (hf0 : ∀ n : ℕ, 0 ≤ f n)
    (hpair : Summable fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) :
    Summable (fun k : ℕ ↦ f (2 * k)) ∧ Summable (fun k : ℕ ↦ f (2 * k + 1)) ∧ Summable f := by
  have hev := Summable.of_nonneg_of_le (fun _ ↦ hf0 _)
    (fun k ↦ le_add_of_nonneg_right (hf0 _)) hpair
  have hodd := Summable.of_nonneg_of_le (fun _ ↦ hf0 _)
    (fun k ↦ le_add_of_nonneg_left (hf0 _)) hpair
  exact ⟨hev, hodd, summable_of_even_odd hf0 hev hodd⟩

private theorem tsum_eq_tsum_even_add_odd {f : ℕ → ℝ} (hall : Summable f)
    (heven : Summable fun k : ℕ ↦ f (2 * k)) (hodd : Summable fun k : ℕ ↦ f (2 * k + 1)) :
    (∑' i : ℕ, f i) = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
  have h2mul : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have h1 : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range (2 * m), f i) atTop (𝓝 (∑' i : ℕ, f i)) :=
    hall.hasSum.tendsto_sum_nat.comp h2mul
  have h2 : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)))
      atTop (𝓝 ((∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1))) := by
    simpa only [heven.tsum_add hodd] using (heven.add hodd).hasSum.tendsto_sum_nat
  simp_rw [sum_range_two_mul] at h1
  exact tendsto_nhds_unique h1 h2

private theorem tendsto_even_odd_nat {X : Type*} [TopologicalSpace X] {u : ℕ → X} {l : X}
    (heven : Tendsto (fun k : ℕ ↦ u (2 * k)) atTop (𝓝 l))
    (hodd : Tendsto (fun k : ℕ ↦ u (2 * k + 1)) atTop (𝓝 l)) :
    Tendsto u atTop (𝓝 l) := by
  rw [tendsto_atTop_nhds] at heven hodd ⊢
  intro U hU hl
  obtain ⟨N₁, hN₁⟩ := heven U hU hl
  obtain ⟨N₂, hN₂⟩ := hodd U hU hl
  refine ⟨2 * max N₁ N₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : n = 2 * k := by omega
    rw [h2k]
    exact hN₁ k (by omega)
  · rw [hk]
    exact hN₂ k (by omega)

omit [CompleteSpace H] in
private theorem example2_4_vec_isSynthesisBessel (b : HilbertBasis ℕ 𝕜 H) :
    IsSynthesisBessel (lpToSeqLM 𝕜 2) (example24Vec b) := by
  rw [isSynthesisBessel_iff_forall_tendsto (isBKSpace_lp 𝕜 2)]
  intro c
  obtain ⟨heven, hodd⟩ := summable_even_odd_of_summable (summable_norm_sq_lp_two c)
  have hd_mem : Memℓp (fun k : ℕ ↦ c (2 * k) + c (2 * k + 1)) 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ norm_add_sq_le (c (2 * k)) (c (2 * k + 1)))
      ((heven.add hodd).mul_left 2)
  let d : lp (fun _ : ℕ ↦ 𝕜) 2 := ⟨fun k ↦ c (2 * k) + c (2 * k + 1), hd_mem⟩
  refine ⟨b.repr.symm d, ?_⟩
  have hmain : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, d k • b k) atTop (𝓝 (b.repr.symm d)) :=
    (b.hasSum_repr_symm d).tendsto_sum_nat
  have hterm0 : Tendsto (fun m : ℕ ↦ c (2 * m) • b m) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2mul : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    refine ((tendsto_norm_lp_two_zero c).comp h2mul).congr fun m ↦ ?_
    simp [norm_smul, b.orthonormal.1 m]
  refine tendsto_even_odd_nat ?_ ?_
  · refine hmain.congr fun m ↦ ?_
    rw [sum_range_two_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [d, add_smul]
  · have hodd_lim :
        Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, d k • b k) + c (2 * m) • b m)
          atTop (𝓝 (b.repr.symm d + 0)) := hmain.add hterm0
    rw [add_zero] at hodd_lim
    refine hodd_lim.congr fun m ↦ ?_
    rw [Finset.sum_range_succ, sum_range_two_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [d, add_smul]
    · simp

private theorem example2_4_func_isAnalysisBessel (b : HilbertBasis ℕ 𝕜 H) :
    IsAnalysisBessel (lpToSeqLM 𝕜 2) (example24Func b) := by
  rw [isAnalysisBessel_iff_exists_bound (isBKSpace_lp 𝕜 2)]
  refine ⟨3, by norm_num, fun v ↦ ?_⟩
  have hv2 : Summable fun k : ℕ ↦ ‖b.repr v k‖ ^ 2 := summable_norm_sq_lp_two (b.repr v)
  have hv2_shift : Summable fun k : ℕ ↦ ‖b.repr v (k + 1)‖ ^ 2 :=
    (summable_nat_add_iff 1).2 hv2
  have hterm (k : ℕ) :
      ‖example24Func b (2 * k) v‖ ^ 2 + ‖example24Func b (2 * k + 1) v‖ ^ 2 ≤
        2 * ‖b.repr v k‖ ^ 2 + 3 * ‖b.repr v (k + 1)‖ ^ 2 := by
    simp only [example2_4_func_two_mul, example2_4_func_two_mul_add_one,
      InnerProductSpace.toDual_apply_apply, inner_add_left, inner_neg_left, norm_neg,
      ← b.repr_apply_apply]
    have hsq := norm_add_sq_le (b.repr v k) (b.repr v (k + 1))
    linarith
  have hpair : Summable fun k : ℕ ↦
      ‖example24Func b (2 * k) v‖ ^ 2 + ‖example24Func b (2 * k + 1) v‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm
      ((hv2.mul_left 2).add (hv2_shift.mul_left 3))
  obtain ⟨hev_all, hodd_all, hall⟩ :=
    summable_even_odd_of_pair (f := fun i : ℕ ↦ ‖example24Func b i v‖ ^ 2)
      (fun _ ↦ sq_nonneg _) hpair
  let c : lp (fun _ : ℕ ↦ 𝕜) 2 := ⟨fun i ↦ example24Func b i v, memℓp_gen (by
    simpa [ENNReal.toReal_ofNat] using hall)⟩
  refine ⟨c, by ext i; simp [c], ?_⟩
  have hcsq : ‖c‖ ^ 2 ≤ 9 * ‖v‖ ^ 2 := by
    rw [lp_two_norm_sq]
    have htsum_split :
        (∑' i : ℕ, ‖example24Func b i v‖ ^ 2) =
          (∑' k : ℕ, ‖example24Func b (2 * k) v‖ ^ 2) +
            ∑' k : ℕ, ‖example24Func b (2 * k + 1) v‖ ^ 2 :=
      tsum_eq_tsum_even_add_odd hall hev_all hodd_all
    have hv_norm : (∑' k : ℕ, ‖b.repr v k‖ ^ 2) = ‖v‖ ^ 2 := by
      rw [← lp_two_norm_sq, b.repr.norm_map]
    have hv_shift_le : (∑' k : ℕ, ‖b.repr v (k + 1)‖ ^ 2) ≤ ‖v‖ ^ 2 := by
      rw [← hv_norm]
      have h1 := hv2.sum_add_tsum_nat_add 1
      have h0 : 0 ≤ ∑ i ∈ Finset.range 1, ‖b.repr v i‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    calc ∑' i : ℕ, ‖example24Func b i v‖ ^ 2
        = ∑' k : ℕ, (‖example24Func b (2 * k) v‖ ^ 2 +
            ‖example24Func b (2 * k + 1) v‖ ^ 2) := by
          rw [htsum_split, hev_all.tsum_add hodd_all]
      _ ≤ ∑' k : ℕ, (2 * ‖b.repr v k‖ ^ 2 + 3 * ‖b.repr v (k + 1)‖ ^ 2) :=
          Summable.tsum_le_tsum hterm hpair ((hv2.mul_left 2).add (hv2_shift.mul_left 3))
      _ = 2 * (∑' k : ℕ, ‖b.repr v k‖ ^ 2) + 3 * (∑' k : ℕ, ‖b.repr v (k + 1)‖ ^ 2) := by
          rw [(hv2.mul_left 2).tsum_add (hv2_shift.mul_left 3), hv2.tsum_mul_left,
            hv2_shift.tsum_mul_left]
      _ ≤ 2 * ‖v‖ ^ 2 + 3 * ‖v‖ ^ 2 := by linarith
      _ ≤ 9 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  nlinarith [norm_nonneg c, norm_nonneg v]

private theorem example2_5_func_isAnalysisBessel (b : HilbertBasis ℕ 𝕜 H) :
    IsAnalysisBessel (lpToSeqLM 𝕜 2) (example25Func b) := by
  rw [isAnalysisBessel_iff_exists_bound (isBKSpace_lp 𝕜 2)]
  refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
  have hv2 : Summable fun k : ℕ ↦ ‖b.repr v k‖ ^ 2 := summable_norm_sq_lp_two (b.repr v)
  have hterm (k : ℕ) :
      ‖example25Func b (2 * k) v‖ ^ 2 + ‖example25Func b (2 * k + 1) v‖ ^ 2 =
        (1 / 2 : ℝ) * ‖b.repr v k‖ ^ 2 := by
    simp only [example2_5_func_two_mul, example2_5_func_two_mul_add_one,
      InnerProductSpace.toDual_apply_apply, inner_smul_left, ← b.repr_apply_apply, norm_mul,
      RCLike.norm_conj]
    have hhalf : ‖(1 / 2 : 𝕜)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    ring
  have hpair : Summable fun k : ℕ ↦
      ‖example25Func b (2 * k) v‖ ^ 2 + ‖example25Func b (2 * k + 1) v‖ ^ 2 := by
    simpa only [hterm] using hv2.mul_left (1 / 2 : ℝ)
  obtain ⟨hev_all, hodd_all, hall⟩ :=
    summable_even_odd_of_pair (f := fun i : ℕ ↦ ‖example25Func b i v‖ ^ 2)
      (fun _ ↦ sq_nonneg _) hpair
  let c : lp (fun _ : ℕ ↦ 𝕜) 2 := ⟨fun i ↦ example25Func b i v, memℓp_gen (by
    simpa [ENNReal.toReal_ofNat] using hall)⟩
  refine ⟨c, by ext i; simp [c], ?_⟩
  rw [one_mul]
  have hcsq : ‖c‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [lp_two_norm_sq]
    have hv_norm : (∑' k : ℕ, ‖b.repr v k‖ ^ 2) = ‖v‖ ^ 2 := by
      rw [← lp_two_norm_sq, b.repr.norm_map]
    have hpair_sum :
        (∑' k : ℕ, ‖example25Func b (2 * k) v‖ ^ 2) +
          ∑' k : ℕ, ‖example25Func b (2 * k + 1) v‖ ^ 2 =
        ∑' k : ℕ, (1 / 2 : ℝ) * ‖b.repr v k‖ ^ 2 := by
      rw [← hev_all.tsum_add hodd_all]
      exact tsum_congr hterm
    rw [tsum_eq_tsum_even_add_odd hall hev_all hodd_all, hpair_sum, hv2.tsum_mul_left, hv_norm]
    nlinarith [sq_nonneg ‖v‖]
  nlinarith [norm_nonneg c, norm_nonneg v]

/-- **Example 2.4 (Dual Banach frame)**: `(example24Func b, example24Vec b)` is a dual
Banach frame in `H` with respect to `ℓ^2`. -/
theorem example2_4_isDualBanachFrame (b : HilbertBasis ℕ 𝕜 H) :
    IsDualBanachFrame (lpToSeqLM 𝕜 2) (example24Func b) (example24Vec b) := by
  rw [isDualBanachFrame_def]
  refine ⟨example2_4_func_isAnalysisBessel b, example2_4_vec_isSynthesisBessel b, fun v ↦ ?_⟩
  have hmain : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, b.repr v k • b k) atTop (𝓝 v) :=
    (b.hasSum_repr v).tendsto_sum_nat
  have hterm0 : Tendsto (fun m : ℕ ↦ example24Func b (2 * m) v • b m) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hv0 := tendsto_norm_lp_two_zero (b.repr v)
    have hsum0 : Tendsto (fun m : ℕ ↦ ‖b.repr v m‖ + ‖b.repr v (m + 1)‖) atTop (𝓝 (0 + 0)) :=
      hv0.add (hv0.comp (tendsto_add_atTop_nat 1))
    rw [add_zero] at hsum0
    have hcoeff0 : Tendsto (fun m : ℕ ↦ ‖example24Func b (2 * m) v‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum0
      simp only [example2_4_func_two_mul, InnerProductSpace.toDual_apply_apply, inner_add_left,
        ← b.repr_apply_apply]
      exact norm_add_le _ _
    refine hcoeff0.congr fun m ↦ ?_
    rw [norm_smul, b.orthonormal.1 m, mul_one]
  have hpair_eq (k : ℕ) :
      example24Func b (2 * k) v • example24Vec b (2 * k) +
        example24Func b (2 * k + 1) v • example24Vec b (2 * k + 1) =
      b.repr v k • b k := by
    simp only [example2_4_vec_two_mul, example2_4_vec_two_mul_add_one,
      example2_4_func_two_mul, example2_4_func_two_mul_add_one,
      InnerProductSpace.toDual_apply_apply, inner_add_left, inner_neg_left, ← add_smul,
      ← b.repr_apply_apply]
    ring_nf
  refine tendsto_even_odd_nat ?_ ?_
  · refine hmain.congr fun m ↦ ?_
    rw [sum_range_two_mul]
    exact Finset.sum_congr rfl fun k _ ↦ (hpair_eq k).symm
  · have hodd_lim :
        Tendsto (fun m : ℕ ↦
          (∑ k ∈ Finset.range m, b.repr v k • b k) + example24Func b (2 * m) v • b m)
          atTop (𝓝 (v + 0)) := hmain.add hterm0
    rw [add_zero] at hodd_lim
    refine hodd_lim.congr fun m ↦ ?_
    rw [Finset.sum_range_succ, sum_range_two_mul]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ (hpair_eq k).symm
    · simp

/-- **Example 2.4 (`g`-dual Banach frame)**: `(4 • example24Func b, example24Vec b)` is a
`g`-dual Banach frame in `H` associated with `A = (1 / 4) • id_H`. -/
theorem example2_4_isGDualBanachFrameWith (b : HilbertBasis ℕ 𝕜 H) :
    IsGDualBanachFrameWith (lpToSeqLM 𝕜 2)
      (fun i ↦ (4 : 𝕜) • example24Func b i) (example24Vec b)
      (smulCLE (1 / 4 : 𝕜) (by norm_num)) := by
  have hdual := example2_4_isDualBanachFrame b
  rw [isDualBanachFrame_def] at hdual
  rw [isGDualBanachFrameWith_def]
  refine ⟨hdual.1.smul (4 : 𝕜), hdual.2.1, fun v ↦ ?_⟩
  refine (hdual.2.2 v).congr fun n ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smulCLE_apply, smul_apply, map_smul, smul_eq_mul]
  ring_nf

/-- **Example 2.5 (Dual Banach frame)**: `(example25Func b, example24Vec b)` is a dual
Banach frame in `H` with respect to `ℓ^2`. -/
theorem example2_5_isDualBanachFrame (b : HilbertBasis ℕ 𝕜 H) :
    IsDualBanachFrame (lpToSeqLM 𝕜 2) (example25Func b) (example24Vec b) := by
  rw [isDualBanachFrame_def]
  refine ⟨example2_5_func_isAnalysisBessel b, example2_4_vec_isSynthesisBessel b, fun v ↦ ?_⟩
  have hmain : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, b.repr v k • b k) atTop (𝓝 v) :=
    (b.hasSum_repr v).tendsto_sum_nat
  have hterm0 : Tendsto (fun m : ℕ ↦ example25Func b (2 * m) v • b m) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcoeff0 : Tendsto (fun m : ℕ ↦ ‖example25Func b (2 * m) v‖) atTop (𝓝 0) := by
      simpa [example2_5_func_two_mul, InnerProductSpace.toDual_apply_apply, inner_smul_left,
        ← b.repr_apply_apply, norm_mul, RCLike.norm_conj] using
        (tendsto_norm_lp_two_zero (b.repr v)).const_mul ‖(1 / 2 : 𝕜)‖
    refine hcoeff0.congr fun m ↦ ?_
    rw [norm_smul, b.orthonormal.1 m, mul_one]
  have hpair_eq (k : ℕ) :
      example25Func b (2 * k) v • example24Vec b (2 * k) +
        example25Func b (2 * k + 1) v • example24Vec b (2 * k + 1) =
      b.repr v k • b k := by
    simp only [example2_4_vec_two_mul, example2_4_vec_two_mul_add_one,
      example2_5_func_two_mul, example2_5_func_two_mul_add_one,
      InnerProductSpace.toDual_apply_apply, inner_smul_left, ← b.repr_apply_apply, ← add_smul]
    have hconj : starRingEnd 𝕜 (1 / 2 : 𝕜) = 1 / 2 := by simp [map_ofNat]
    rw [hconj]
    ring_nf
  refine tendsto_even_odd_nat ?_ ?_
  · refine hmain.congr fun m ↦ ?_
    rw [sum_range_two_mul]
    exact Finset.sum_congr rfl fun k _ ↦ (hpair_eq k).symm
  · have hodd_lim :
        Tendsto (fun m : ℕ ↦
          (∑ k ∈ Finset.range m, b.repr v k • b k) + example25Func b (2 * m) v • b m)
          atTop (𝓝 (v + 0)) := hmain.add hterm0
    rw [add_zero] at hodd_lim
    refine hodd_lim.congr fun m ↦ ?_
    rw [Finset.sum_range_succ, sum_range_two_mul]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ (hpair_eq k).symm
    · simp

/-- **Example 2.5 (`g`-dual Banach frame)**: `(4 • example25Func b, example24Vec b)` is a
`g`-dual Banach frame in `H` associated with `A = (1 / 4) • id_H`. -/
theorem example2_5_isGDualBanachFrameWith (b : HilbertBasis ℕ 𝕜 H) :
    IsGDualBanachFrameWith (lpToSeqLM 𝕜 2)
      (fun i ↦ (4 : 𝕜) • example25Func b i) (example24Vec b)
      (smulCLE (1 / 4 : 𝕜) (by norm_num)) := by
  have hdual := example2_5_isDualBanachFrame b
  rw [isDualBanachFrame_def] at hdual
  rw [isGDualBanachFrameWith_def]
  refine ⟨hdual.1.smul (4 : 𝕜), hdual.2.1, fun v ↦ ?_⟩
  refine (hdual.2.2 v).congr fun n ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smulCLE_apply, smul_apply, map_smul, smul_eq_mul]
  ring_nf

end Examples2_4And2_5

section Example2_14

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem example2_14_memℓp_mul {α : ℕ → 𝕜} {c₂ : ℝ}
    (hhi : ∀ i : ℕ, ‖α i‖ ≤ c₂) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    Memℓp (fun i : ℕ ↦ α i * x i) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
    ((summable_norm_sq_lp_two x).mul_left (c₂ ^ 2))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hhi i) 2) (sq_nonneg _)

private noncomputable def example214DiagCLM {α : ℕ → 𝕜} {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hhi : ∀ i : ℕ, ‖α i‖ ≤ c₂) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun i ↦ α i * x i, example2_14_memℓp_mul hhi x⟩
      map_add' x y := by ext i; exact mul_add (α i) (x i) (y i)
      map_smul' r x := by
        ext i
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact mul_left_comm (α i) r (x i) }
    c₂
    fun x ↦ by
      have hsq : ‖(⟨fun i ↦ α i * x i, example2_14_memℓp_mul hhi x⟩ :
          lp (fun _ : ℕ ↦ 𝕜) 2)‖ ^ 2 ≤ (c₂ * ‖x‖) ^ 2 := by
        rw [lp_two_norm_sq, mul_pow, lp_two_norm_sq]
        have hx2 : Summable fun i : ℕ ↦ ‖x i‖ ^ 2 := summable_norm_sq_lp_two x
        have hmul2 : Summable fun i : ℕ ↦ ‖α i * x i‖ ^ 2 :=
          summable_norm_sq_lp_two ⟨fun i ↦ α i * x i, example2_14_memℓp_mul hhi x⟩
        calc ∑' i : ℕ, ‖α i * x i‖ ^ 2
            ≤ ∑' i : ℕ, c₂ ^ 2 * ‖x i‖ ^ 2 :=
              Summable.tsum_le_tsum (f := fun i ↦ ‖α i * x i‖ ^ 2)
                (g := fun i ↦ c₂ ^ 2 * ‖x i‖ ^ 2)
                (fun i ↦ by
                  rw [norm_mul, mul_pow]
                  exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (norm_nonneg _) (hhi i) 2) (sq_nonneg _))
                hmul2 (hx2.mul_left (c₂ ^ 2))
          _ = c₂ ^ 2 * ∑' i : ℕ, ‖x i‖ ^ 2 := hx2.tsum_mul_left (c₂ ^ 2)
      have hle : ‖(⟨fun i ↦ α i * x i, example2_14_memℓp_mul hhi x⟩ :
          lp (fun _ : ℕ ↦ 𝕜) 2)‖ ≤ c₂ * ‖x‖ := by
        nlinarith [norm_nonneg (⟨fun i ↦ α i * x i, example2_14_memℓp_mul hhi x⟩ :
          lp (fun _ : ℕ ↦ 𝕜) 2), norm_nonneg x, mul_nonneg hc₂ (norm_nonneg x)]
      exact hle

/-- Invertible diagonal operator `A(x)_i = α_i x_i` on `ℓ^2` (`0 < c₁ ≤ ‖α_i‖ ≤ c₂`) from
Example 2.14. -/
noncomputable def example214DiagCLE {α : ℕ → 𝕜} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ i : ℕ, c₁ ≤ ‖α i‖) (hhi : ∀ i : ℕ, ‖α i‖ ≤ c₂) :
    lp (fun _ : ℕ ↦ 𝕜) 2 ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans ((hlo 0).trans (hhi 0))
  have hinv_hi (i : ℕ) : ‖(α i)⁻¹‖ ≤ c₁⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hc₁ (hlo i)
  have hne (i : ℕ) : α i ≠ 0 := norm_pos_iff.1 (hc₁.trans_le (hlo i))
  ContinuousLinearEquiv.equivOfInverse
    (example214DiagCLM hc₂ hhi)
    (example214DiagCLM (inv_nonneg.2 hc₁.le) hinv_hi)
    (fun x ↦ by ext i; exact inv_mul_cancel_left₀ (hne i) (x i))
    (fun y ↦ by ext i; exact mul_inv_cancel_left₀ (hne i) (y i))

@[simp] theorem example2_14_diagCLE_apply {α : ℕ → 𝕜} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ i : ℕ, c₁ ≤ ‖α i‖) (hhi : ∀ i : ℕ, ‖α i‖ ≤ c₂)
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) :
    example214DiagCLE hc₁ hlo hhi x i = α i * x i := (rfl)

@[simp] theorem example2_14_diagCLE_symm_apply {α : ℕ → 𝕜} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ i : ℕ, c₁ ≤ ‖α i‖) (hhi : ∀ i : ℕ, ‖α i‖ ≤ c₂)
    (y : lp (fun _ : ℕ ↦ 𝕜) 2) (i : ℕ) :
    (example214DiagCLE hc₁ hlo hhi).symm y i = (α i)⁻¹ * y i := (rfl)

/-- **Example 2.14**: On `X = X_a = ℓ^2`, the coordinate functionals `f_i(x) = x_i` form a
`g`-dual Banach frame for `x_i = A⁻¹ e_i` associated with the diagonal operator `A`. -/
theorem example2_14_isGDualBanachFrameWith {α : ℕ → 𝕜} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ i : ℕ, c₁ ≤ ‖α i‖) (hhi : ∀ i : ℕ, ‖α i‖ ≤ c₂) :
    let A := example214DiagCLE hc₁ hlo hhi
    IsGDualBanachFrameWith (lpToSeqLM 𝕜 2)
      (fun i ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i)
      (fun i ↦ A.symm (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1)) A := by
  intro A
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hAK := isAKSpace_lp 𝕜 2 h2
  have hunit (i : ℕ) : hAK.unitVec i = lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1 := by
    apply (isBKSpace_lp 𝕜 2).injective
    ext j
    have h1 := congrFun (hAK.apply_unitVec i) j
    simpa [lp.single_apply, Pi.single_apply, unitSeq_apply] using h1
  have hx_eq :
      (fun i ↦ A.symm (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1)) =
        fun i ↦ A.symm.toContinuousLinearMap (hAK.unitVec i) :=
    funext fun i ↦ by rw [hunit i]; rfl
  have hf_eq :
      (fun i ↦ ((isBKSpace_lp 𝕜 2).coordCLM i).comp
        (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))) =
        fun i ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i :=
    funext fun i ↦ by ext x; simp
  rw [isGDualBanachFrameWith_def]
  refine ⟨hf_eq ▸ isAnalysisBessel_of_isBKSpace_map (isBKSpace_lp 𝕜 2) (ContinuousLinearMap.id 𝕜 _),
    hx_eq ▸ isSynthesisBessel_of_isAKSpace_map hAK A.symm.toContinuousLinearMap, fun v ↦ ?_⟩
  have hbasis := (lp.hasSum_single h2 (A v)).tendsto_sum_nat
  have hmap := (A.symm.continuous.tendsto (A v)).comp hbasis
  rw [A.symm_apply_apply] at hmap
  refine hmap.congr fun n ↦ ?_
  simp only [Function.comp_apply, map_sum, lp.evalCLM_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i ((A v) i) =
      (A v) i • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1 := by
    simpa using lp.single_smul (E := fun _ : ℕ ↦ 𝕜) 2 i ((A v) i) (1 : 𝕜)
  rw [hsmul, map_smul]

end Example2_14

/-! ### Section 3: Examples 3.2, 3.3, and 3.6 -/

section Examples3_2And3_3

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem lp_two_nontrivial : Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  ⟨⟨lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 1, 0, fun h ↦ by
    have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ z 0) h
    simp at h0⟩⟩

private theorem example3_2_analysis_synthesis (lam : 𝕜) :
    ∃ (hf : IsAnalysisBessel (lpToSeqLM 𝕜 2)
        (fun i ↦ lam • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i))
      (hx : IsSynthesisBessel (lpToSeqLM 𝕜 2)
        (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1)),
      (synthesisCLM hx).comp (analysisCLM hf) =
        lam • ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hf_eq :
      (fun i ↦ ((isBKSpace_lp 𝕜 2).coordCLM i).comp
        (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))) =
        fun i ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i :=
    funext fun i ↦ by ext x; simp
  let hf0 : IsAnalysisBessel (lpToSeqLM 𝕜 2)
      (fun i ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i) :=
    hf_eq ▸ isAnalysisBessel_of_isBKSpace_map (isBKSpace_lp 𝕜 2) (ContinuousLinearMap.id 𝕜 _)
  have hAK := isAKSpace_lp 𝕜 2 h2
  have hunit (i : ℕ) : hAK.unitVec i = lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1 := by
    apply (isBKSpace_lp 𝕜 2).injective
    ext j
    have h1 := congrFun (hAK.apply_unitVec i) j
    simpa [lp.single_apply, Pi.single_apply, unitSeq_apply] using h1
  have hx_eq :
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1) =
        fun i ↦ (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) (hAK.unitVec i) :=
    funext fun i ↦ by rw [hunit i]; rfl
  have hx : IsSynthesisBessel (lpToSeqLM 𝕜 2)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1) :=
    hx_eq ▸ isSynthesisBessel_of_isAKSpace_map hAK (ContinuousLinearMap.id 𝕜 _)
  have hU0 : analysisCLM hf0 = ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    analysisCLM_eq_of_apply (isBKSpace_lp 𝕜 2) hf0 fun _ ↦ by ext i; simp
  refine ⟨hf0.smul lam, hx, ?_⟩
  rw [analysisCLM_smul (isBKSpace_lp 𝕜 2) hf0 lam, hU0]
  have hsyn : synthesisCLM hx = ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
    refine synthesisCLM_eq_of_tendsto hx fun c ↦ ?_
    refine (lp.hasSum_single h2 c).tendsto_sum_nat.congr fun n ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [lpToSeqLM_apply] using lp.single_smul (E := fun _ : ℕ ↦ 𝕜) 2 i (c i) (1 : 𝕜)
  rw [hsyn, ContinuousLinearMap.id_comp]

/-- **Examples 3.2 & 3.3 (Pseudo-duality for `λ ≠ 0`)**: On `ℓ^2`, `(λ e_i^*, e_i)` is a
pseudo-dual Banach frame whenever `λ ≠ 0`. -/
theorem example3_2_isPseudoDualBanachFrame {lam : 𝕜} (hlam : lam ≠ 0) :
    IsPseudoDualBanachFrame (lpToSeqLM 𝕜 2)
      (fun i ↦ lam • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1) := by
  obtain ⟨hf, hx, hcomp⟩ := example3_2_analysis_synthesis lam
  rw [isPseudoDualBanachFrame_def]
  refine ⟨hf, hx, ?_⟩
  rw [hcomp]
  refine ⟨⟨lam • ContinuousLinearMap.id 𝕜 _, lam⁻¹ • ContinuousLinearMap.id 𝕜 _, ?_, ?_⟩, rfl⟩
  · ext v
    simp [inv_mul_cancel_left₀ hlam]
  · ext v
    simp [mul_inv_cancel_left₀ hlam]

/-- **Examples 3.2 & 3.3 (Approximate duality for `‖1 - λ‖ < 1`)**: On `ℓ^2`, `(λ e_i^*, e_i)` is
an approximately dual Banach frame whenever `‖1 - λ‖ < 1`. -/
theorem example3_2_isApproxDualBanachFrame {lam : 𝕜} (hlam : ‖1 - lam‖ < 1) :
    IsApproxDualBanachFrame (lpToSeqLM 𝕜 2)
      (fun i ↦ lam • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1) := by
  have := lp_two_nontrivial (𝕜 := 𝕜)
  obtain ⟨hf, hx, hcomp⟩ := example3_2_analysis_synthesis lam
  rw [isApproxDualBanachFrame_def]
  refine ⟨hf, hx, ?_⟩
  have hsub :
      ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) -
        lam • ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) =
      (1 - lam) • ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
    ext v
    simp [sub_smul]
  rw [hcomp, hsub, norm_smul, ContinuousLinearMap.norm_id, mul_one]
  exact hlam

/-- **Examples 3.2 & 3.3 (`λ = 1 / 2`)**: At `λ = 1 / 2`, `(λ e_i^*, e_i)` is simultaneously a
pseudo-dual and an approximately dual Banach frame. -/
theorem example3_2_half :
    IsPseudoDualBanachFrame (lpToSeqLM 𝕜 2)
      (fun i ↦ (1 / 2 : 𝕜) • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1) ∧
    IsApproxDualBanachFrame (lpToSeqLM 𝕜 2)
      (fun i ↦ (1 / 2 : 𝕜) • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1) := by
  refine ⟨example3_2_isPseudoDualBanachFrame (by norm_num),
    example3_2_isApproxDualBanachFrame ?_⟩
  have h1 : (1 : 𝕜) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1]
  norm_num

/-- **Examples 3.2 & 3.3 (`λ = 2`)**: At `λ = 2`, `(2 e_i^*, e_i)` is a pseudo-dual Banach frame
that is NOT an approximately dual Banach frame (`‖id - V U‖ = 1`). -/
theorem example3_2_two :
    IsPseudoDualBanachFrame (lpToSeqLM 𝕜 2)
      (fun i ↦ (2 : 𝕜) • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1) ∧
    ¬ IsApproxDualBanachFrame (lpToSeqLM 𝕜 2)
      (fun i ↦ (2 : 𝕜) • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 i)
      (fun i ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i 1) := by
  have := lp_two_nontrivial (𝕜 := 𝕜)
  refine ⟨example3_2_isPseudoDualBanachFrame (by norm_num), ?_⟩
  intro happrox
  rw [isApproxDualBanachFrame_def] at happrox
  obtain ⟨hf', hx', hlt⟩ := happrox
  obtain ⟨hf, hx, hcomp⟩ := example3_2_analysis_synthesis (2 : 𝕜)
  have hU : analysisCLM hf' = analysisCLM hf :=
    analysisCLM_congr (isBKSpace_lp 𝕜 2) hf' hf rfl
  have hV : synthesisCLM hx' = synthesisCLM hx :=
    synthesisCLM_congr hx' hx rfl
  have hsub :
      ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) -
        (2 : 𝕜) • ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) =
      ((1 : 𝕜) - 2) • ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
    ext v
    simp [sub_smul]
  rw [hU, hV, hcomp, hsub, norm_smul, ContinuousLinearMap.norm_id, mul_one] at hlt
  have h1 : (1 : 𝕜) - 2 = -1 := by norm_num
  rw [h1, norm_neg, norm_one] at hlt
  linarith

end Examples3_2And3_3

section Example3_6

private noncomputable def example36Weight : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun i : ℕ ↦ 1 / (i + 1 : ℝ), memℓp_gen (by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, one_div, inv_pow] using summable_one_div_succ_sq)⟩

/-- Bounded linear functional `φ(x) = ∑' i, (1 / (i + 1)) * x i` on `ℓ^2(ℕ, ℝ)` from
Example 3.6. -/
noncomputable def example36Func : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) example36Weight

theorem example3_6_func_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    example36Func x = ∑' i : ℕ, (1 / (i + 1 : ℝ)) * x i := by
  rw [example36Func, InnerProductSpace.toDual_apply_apply, lp.inner_eq_tsum]
  simp [example36Weight, mul_comm]

@[simp] theorem example3_6_func_single_zero :
    example36Func (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1) = 1 := by
  rw [example36Func, InnerProductSpace.toDual_apply_apply, lp.inner_single_right]
  simp [example36Weight]

/-- Rank-one projection `R x = φ(x) • e_0` (`R^2 = R`) on `ℓ^2(ℕ, ℝ)` from Example 3.6. -/
noncomputable def example36ProjCLM :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  example36Func.smulRight (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1)

@[simp] theorem example3_6_projCLM_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    example36ProjCLM x = example36Func x • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1 := (rfl)

theorem example3_6_projCLM_single_zero :
    example36ProjCLM (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1) =
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1 := by
  simp

theorem example3_6_projCLM_comp_self :
    example36ProjCLM.comp example36ProjCLM = example36ProjCLM := by
  ext x i
  simp

/-- Involutive reflection `A = id - 2 R` (`A⁻¹ = id - 2 R`) on `ℓ^2(ℕ, ℝ)` from Example 3.6. -/
noncomputable def example36OpCLE :
    lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  let A_map : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    ContinuousLinearMap.id ℝ _ - (2 : ℝ) • example36ProjCLM
  have hinv (x : lp (fun _ : ℕ ↦ ℝ) 2) : A_map (A_map x) = x := by
    have hcomp : A_map.comp A_map = ContinuousLinearMap.id ℝ _ := by
      ext y i
      simp only [A_map, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply, smul_apply, example3_6_projCLM_apply,
        map_sub, map_smul, example3_6_func_single_zero, smul_eq_mul, lp.coeFn_sub,
        lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply]
      ring
    exact DFunLike.congr_fun hcomp x
  ContinuousLinearEquiv.equivOfInverse A_map A_map hinv hinv

@[simp] theorem example3_6_opCLE_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    example36OpCLE x = x - (2 : ℝ) • example36ProjCLM x := (rfl)

@[simp] theorem example3_6_opCLE_symm :
    example36OpCLE.symm = example36OpCLE := (rfl)

/-- **Example 3.6 (`g`-duality without approximate duality)**: On `ℓ^2(ℕ, ℝ)`, `(e_i^*, A⁻¹ e_i)`
with `A = id - 2 R` is a `g`-dual Banach frame that is NOT an approximately dual Banach frame
(`‖id - V U‖ ≥ 2 > 1`). -/
theorem example3_6_gDual_and_not_approxDual :
    let f : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      fun i ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i
    let x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 :=
      fun i ↦ example36OpCLE.symm (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)
    IsGDualBanachFrameWith (lpToSeqLM ℝ 2) f x example36OpCLE ∧
      ¬ IsApproxDualBanachFrame (lpToSeqLM ℝ 2) f x := by
  dsimp only
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hAK := isAKSpace_lp ℝ 2 h2
  have hunit (i : ℕ) : hAK.unitVec i = lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 := by
    apply (isBKSpace_lp ℝ 2).injective
    ext j
    have h1 := congrFun (hAK.apply_unitVec i) j
    simpa [lp.single_apply, Pi.single_apply, unitSeq_apply] using h1
  have hx_eq :
      (fun i ↦ example36OpCLE.symm (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) =
        fun i ↦ example36OpCLE.symm.toContinuousLinearMap (hAK.unitVec i) :=
    funext fun i ↦ by rw [hunit i]; rfl
  have hf_eq :
      (fun i ↦ ((isBKSpace_lp ℝ 2).coordCLM i).comp
        (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) =
        fun i ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i :=
    funext fun i ↦ by ext x; simp
  have hf : IsAnalysisBessel (lpToSeqLM ℝ 2) (fun i ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i) :=
    hf_eq ▸ isAnalysisBessel_of_isBKSpace_map (isBKSpace_lp ℝ 2) (ContinuousLinearMap.id ℝ _)
  have hx : IsSynthesisBessel (lpToSeqLM ℝ 2)
      (fun i ↦ example36OpCLE.symm (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1)) :=
    hx_eq ▸ isSynthesisBessel_of_isAKSpace_map hAK example36OpCLE.symm.toContinuousLinearMap
  refine ⟨?_, ?_⟩
  · rw [isGDualBanachFrameWith_def]
    refine ⟨hf, hx, fun v ↦ ?_⟩
    have hbasis := (lp.hasSum_single h2 (example36OpCLE v)).tendsto_sum_nat
    have hmap := (example36OpCLE.symm.continuous.tendsto (example36OpCLE v)).comp hbasis
    rw [example36OpCLE.symm_apply_apply] at hmap
    refine hmap.congr fun n ↦ ?_
    simp only [Function.comp_apply, map_sum, lp.evalCLM_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsmul : lp.single (E := fun _ : ℕ ↦ ℝ) 2 i ((example36OpCLE v) i) =
        (example36OpCLE v) i • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 := by
      simpa using lp.single_smul (E := fun _ : ℕ ↦ ℝ) 2 i ((example36OpCLE v) i) (1 : ℝ)
    rw [hsmul, map_smul]
  · intro happrox
    rw [isApproxDualBanachFrame_def] at happrox
    obtain ⟨hf', hx', hlt⟩ := happrox
    have hU : analysisCLM hf' = ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      analysisCLM_eq_of_apply (isBKSpace_lp ℝ 2) hf' fun _ ↦ by ext i; simp
    have hV : synthesisCLM hx' = example36OpCLE.symm.toContinuousLinearMap := by
      refine synthesisCLM_eq_of_tendsto hx' fun c ↦ ?_
      have hbasis := (lp.hasSum_single h2 c).tendsto_sum_nat
      have hmap := (example36OpCLE.symm.continuous.tendsto c).comp hbasis
      refine hmap.congr fun n ↦ ?_
      simp only [Function.comp_apply, map_sum, lpToSeqLM_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsmul : lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (c i) =
          c i • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 := by
        simpa using lp.single_smul (E := fun _ : ℕ ↦ ℝ) 2 i (c i) (1 : ℝ)
      rw [hsmul, map_smul]
    let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have heval :
        (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) -
          (synthesisCLM hx').comp (analysisCLM hf')) e0 = (2 : ℝ) • e0 := by
      rw [hU, hV]
      ext i
      simp [e0]
    have hge :
        (2 : ℝ) ≤
          ‖ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) -
            (synthesisCLM hx').comp (analysisCLM hf')‖ := by
      calc (2 : ℝ) = ‖(2 : ℝ) • e0‖ := by rw [norm_smul, he0_norm, mul_one]; norm_num
        _ = ‖(ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) -
              (synthesisCLM hx').comp (analysisCLM hf')) e0‖ := by rw [heval]
        _ ≤ ‖ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) -
              (synthesisCLM hx').comp (analysisCLM hf')‖ * ‖e0‖ :=
            ContinuousLinearMap.le_opNorm _ e0
        _ = ‖ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) -
              (synthesisCLM hx').comp (analysisCLM hf')‖ := by rw [he0_norm, mul_one]
    linarith

/-- **Source Erratum (Example 3.6)**: For `R^2 = R` and `A = id - 2 R`, the inverse is
`A⁻¹ = id - 2 R` rather than `id + R`: `(id - 2 R) ∘ (id + R) ≠ id`. -/
theorem erratum_example3_6_inverse_formula :
    (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) - (2 : ℝ) • example36ProjCLM).comp
      (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + example36ProjCLM) ≠
      ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro h
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1
  have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) (DFunLike.congr_fun h e0)
  simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, ContinuousLinearMap.id_apply,
    smul_apply, map_add, e0, example3_6_projCLM_single_zero, lp.coeFn_sub, lp.coeFn_add,
    lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, lp.single_apply, Pi.single_eq_same,
    smul_eq_mul] at h0
  linarith

end Example3_6

/-! ### Additional Source Discrepancy Counterexamples -/

section AdditionalErrata

/-- **Source Erratum (Section 1 inline bound)**: On `X = X_a = ℝ`, `U = 10 • id`,
`S_I = (1 / 10) • id`, `A = 5`, `B = 20` satisfies the Banach frame inequalities with bounds
`A, B` and `S_I ∘ U = id`, yet `‖S_I‖ = 1 / 10 < 1 / 5 = 1 / A` (the sharp bound is
`1 / B ≤ ‖S_I‖`). -/
theorem erratum_sec1_opNorm_bound :
    let f : ℕ → StrongDual ℝ ℝ :=
      fun i ↦ if i = 0 then (10 : ℝ) • ContinuousLinearMap.id ℝ ℝ else 0
    let S_I : ℝ →L[ℝ] ℝ := (1 / 10 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    IsBanachFrame realSeqLM f S_I ∧
      (∀ x c : ℝ, realSeqLM c = (fun i ↦ f i x) → 5 * ‖x‖ ≤ ‖c‖ ∧ ‖c‖ ≤ 20 * ‖x‖) ∧
      ‖S_I‖ < 1 / 5 := by
  dsimp only
  have hbounds (x c : ℝ) (hc : realSeqLM c = fun i ↦
      (if i = 0 then (10 : ℝ) • ContinuousLinearMap.id ℝ ℝ else 0) x) :
      5 * ‖x‖ ≤ ‖c‖ ∧ ‖c‖ ≤ 20 * ‖x‖ := by
    have hc0 : c = 10 * x := by
      have h0 := congrFun hc 0
      simpa using h0
    rw [hc0, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
    constructor <;> linarith [norm_nonneg x]
  refine ⟨?_, hbounds, ?_⟩
  · rw [isBanachFrame_def]
    refine ⟨fun x ↦ ⟨10 * x, ?_⟩, ⟨5, by norm_num, 20, by norm_num, hbounds⟩, fun x c hc ↦ ?_⟩
    · ext i
      by_cases hi : i = 0 <;> simp [hi]
    · have hc0 : c = 10 * x := by
        have h0 := congrFun hc 0
        simpa using h0
      simp [hc0]
  · rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num

/-- **Source Erratum (Theorem 2.15)**: On `X = X_a = ℝ` with the canonical normalized duality
map `φ_Xa r = r • id` (`J : ℝ ≃L[ℝ] ℝ*`) and `A = id`, `f_0 = 2 • id` and `x_0 = 1 / 2` form a
`g`-dual Banach frame with analysis operator `U = 2 • id` and genuine associated `X_a`-frame
operator `S_Γ = U* ∘ φ_Xa ∘ U = J ∘ (4 • id)` (so `S_Γ⁻¹(x_0) = (1 / 8) • id`). Taking
`α = -1 / 15` and `β = 16 / 15` (`α + β = 1`), the affine combination
`g_i = α f_i + β (A⁻¹)* S_Γ⁻¹(x_i)` vanishes identically (`g = 0`), refuting
`IsGDualBanachFrame realSeqLM g x` for every invertible operator `A'`. -/
theorem erratum_thm2_15_arbitrary_invertible_fails :
    let f : ℕ → StrongDual ℝ ℝ :=
      fun i ↦ if i = 0 then (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ else 0
    let x : ℕ → ℝ := fun i ↦ if i = 0 then (1 / 2 : ℝ) else 0
    let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
    let J : ℝ ≃L[ℝ] StrongDual ℝ ℝ :=
      ContinuousLinearEquiv.equivOfInverse
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ))
        (ContinuousLinearMap.apply ℝ ℝ 1)
        (fun r ↦ by simp)
        (fun ψ ↦ by ext; simp)
    let U : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let S_Γ_op : ℝ ≃L[ℝ] ℝ := smulCLE (4 : ℝ) (by norm_num)
    let S_Γ_inv : ℝ →L[ℝ] StrongDual ℝ ℝ :=
      J.toContinuousLinearMap.comp S_Γ_op.symm.toContinuousLinearMap
    let α : ℝ := -1 / 15
    let β : ℝ := 16 / 15
    let g : ℕ → StrongDual ℝ ℝ :=
      fun i ↦ α • f i + β • dualMap A.symm (S_Γ_inv (x i))
    IsNormalizedDualityMap (fun r : ℝ ↦ J r) ∧
      (∀ r : ℝ, realSeqLM (U r) = fun i ↦ f i r) ∧
      xaFrameOperator U J.toContinuousLinearMap =
        J.toContinuousLinearMap.comp S_Γ_op.toContinuousLinearMap ∧
      α + β = 1 ∧
      IsGDualBanachFrameWith realSeqLM f x A ∧
      ¬ IsGDualBanachFrame realSeqLM g x := by
  intro f x A J U S_Γ_op S_Γ_inv α β g
  have hJ (r t : ℝ) : J r t = r * t := by simp [J]
  refine ⟨?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · rw [isNormalizedDualityMap_def]
    intro r
    refine ⟨?_, ?_⟩
    · have hJr : J r = r • ContinuousLinearMap.id ℝ ℝ := by ext; simp [hJ]
      rw [hJr, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
    · simp [hJ, sq]
  · intro r; ext i; by_cases hi : i = 0 <;> simp [U, f, hi]
  · ext; simp [xaFrameOperator_apply, hJ, U, S_Γ_op]; ring
  · rw [isGDualBanachFrameWith_def, isAnalysisBessel_def, isSynthesisBessel_def]
    refine ⟨⟨U, fun r ↦ by ext i; by_cases hi : i = 0 <;> simp [U, f, hi]⟩,
      ⟨(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ, fun c ↦ ?_⟩, fun v ↦ ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Finset.sum_eq_single 0]
      · simp [x, mul_comm]
      · intro i _ hi; simp [x, hi]
      · intro h0; exact (h0 (Finset.mem_range.2 hn)).elim
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Finset.sum_eq_single 0]
      · simp [f, x, A]; ring
      · intro i _ hi; simp [f, x, hi]
      · intro h0; exact (h0 (Finset.mem_range.2 hn)).elim
  · rw [isGDualBanachFrame_def]
    rintro ⟨A', hA'⟩
    have hg_zero (i : ℕ) : g i = 0 := by
      ext
      by_cases hi : i = 0
      · subst hi
        have hS : S_Γ_inv (1 / 2) 1 = 1 / 8 := by
          simp [S_Γ_inv, hJ, S_Γ_op, smulCLE]
          norm_num
        simp only [g, α, β, f, x, A, dualMap_apply, ContinuousLinearEquiv.refl_symm,
          ContinuousLinearEquiv.refl_apply, ↓reduceIte, add_apply, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, hS, zero_apply]
        norm_num
      · simp [g, f, x, hi]
    have ht0 : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, g i (A' 1) • x i) atTop (𝓝 (0 : ℝ)) := by
      simp_rw [hg_zero, zero_apply, zero_smul, Finset.sum_const_zero]
      exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique (hA'.tendsto_sum 1) ht0)

/-- **Source Erratum (Theorem 2.18)**: With `g_i = ψ^* f_i` and `y_i = ψ(x_i)` for `ψ = 2 • id`
on `ℝ` (`A = id`), the conjugated operator `ψ A ψ⁻¹ = id` fails (`∑ g_i(ψ A ψ⁻¹ 1) y_i = 4 ≠ 1`),
whereas `ψ⁻¹ A ψ⁻¹ = (1 / 4) • id` restores the `g`-dual reconstruction identity. -/
theorem erratum_thm2_18_conj_operator :
    let f : ℕ → StrongDual ℝ ℝ := fun i ↦ if i = 0 then ContinuousLinearMap.id ℝ ℝ else 0
    let x : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 0
    let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
    let ψ : ℝ ≃L[ℝ] ℝ := smulCLE (2 : ℝ) (by norm_num)
    let g : ℕ → StrongDual ℝ ℝ := fun i ↦ dualMap ψ (f i)
    let y : ℕ → ℝ := fun i ↦ ψ (x i)
    ¬ IsGDualBanachFrameWith realSeqLM g y (ψ.symm.trans (A.trans ψ)) ∧
      IsGDualBanachFrameWith realSeqLM g y (ψ.symm.trans (A.trans ψ.symm)) := by
  intro f x A ψ g y
  have hψ_apply (r : ℝ) : ψ r = 2 * r := rfl
  have hψ_symm (r : ℝ) : ψ.symm r = (2 : ℝ)⁻¹ * r := rfl
  refine ⟨?_, ?_⟩
  · intro hbad
    rw [isGDualBanachFrameWith_def] at hbad
    have ht4 : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
        g i ((ψ.symm.trans (A.trans ψ)) 1) • y i) atTop (𝓝 (4 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Finset.sum_eq_single 0]
      · simp [g, f, y, x, A, hψ_apply, hψ_symm]; norm_num
      · intro i _ hi; simp [g, f, y, x, hi]
      · intro h0; exact (h0 (Finset.mem_range.2 hn)).elim
    have h14 : (1 : ℝ) = 4 := tendsto_nhds_unique (hbad.2.2 1) ht4
    norm_num at h14
  · rw [isGDualBanachFrameWith_def, isAnalysisBessel_def, isSynthesisBessel_def]
    refine ⟨⟨(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ, fun v ↦ ?_⟩,
      ⟨(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ, fun c ↦ ?_⟩, fun v ↦ ?_⟩
    · ext i; by_cases hi : i = 0 <;> simp [g, f, hψ_apply, hi]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Finset.sum_eq_single 0]
      · simp [y, x, hψ_apply, mul_comm]
      · intro i _ hi; simp [y, x, hi]
      · intro h0; exact (h0 (Finset.mem_range.2 hn)).elim
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Finset.sum_eq_single 0]
      · simp only [g, f, y, x, A, dualMap_apply, ContinuousLinearEquiv.trans_apply,
          ContinuousLinearEquiv.refl_apply, hψ_apply, hψ_symm, ↓reduceIte,
          ContinuousLinearMap.id_apply, smul_eq_mul]
        ring
      · intro i _ hi; simp [g, f, y, x, hi]
      · intro h0; exact (h0 (Finset.mem_range.2 hn)).elim

/-- **Source Erratum (Theorem 3.8)**: On `X = X_a = ℝ`, with `f_0 = id`, `x_0 = 1 / 10`,
`A = 10 • id`, `B = 1`, `y = 0`, and `λ = 1, μ = 0`, the condition
`λ ‖A⁻¹‖ + μ B ‖A‖ = 1 / 10 < 1` holds yet `y = 0` is NOT a `g`-dual Banach frame for `f`. -/
theorem erratum_thm3_8_norm_inv_bound :
    let f : ℕ → StrongDual ℝ ℝ := fun i ↦ if i = 0 then ContinuousLinearMap.id ℝ ℝ else 0
    let x : ℕ → ℝ := fun i ↦ if i = 0 then (1 / 10 : ℝ) else 0
    let A : ℝ ≃L[ℝ] ℝ :=
      { toFun r := 10 * r
        invFun r := r / 10
        left_inv r := by ring
        right_inv r := by ring
        map_add' r s := by ring
        map_smul' a r := by simp; ring
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_id.div_const 10 }
    let y : ℕ → ℝ := 0
    IsGDualBanachFrameWith realSeqLM f x A ∧
      (∀ (c : ℝ) (n : ℕ),
        ‖∑ i ∈ Finset.range n, realSeqLM c i • (x i - y i)‖ ≤
          1 * ‖∑ i ∈ Finset.range n, realSeqLM c i • x i‖ + 0 * ‖c‖) ∧
      1 * ‖A.symm.toContinuousLinearMap‖ + 0 * 1 * ‖A.toContinuousLinearMap‖ < 1 ∧
      ¬ IsGDualBanachFrame realSeqLM f y := by
  dsimp only
  refine ⟨?_, fun c n ↦ by simp, ?_, ?_⟩
  · rw [isGDualBanachFrameWith_def, isAnalysisBessel_def, isSynthesisBessel_def]
    refine ⟨⟨ContinuousLinearMap.id ℝ ℝ, fun v ↦ ?_⟩,
      ⟨(1 / 10 : ℝ) • ContinuousLinearMap.id ℝ ℝ, fun c ↦ ?_⟩, fun v ↦ ?_⟩
    · ext i; by_cases hi : i = 0 <;> simp [hi]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Finset.sum_eq_single 0]
      · simp [mul_comm]
      · intro i _ hi; simp [hi]
      · intro h0; exact (h0 (Finset.mem_range.2 hn)).elim
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Finset.sum_eq_single 0]
      · simp; ring
      · intro i _ hi; simp [hi]
      · intro h0; exact (h0 (Finset.mem_range.2 hn)).elim
  · have hsymm :
        ‖({ toFun := fun r : ℝ ↦ 10 * r
            invFun := fun r : ℝ ↦ r / 10
            left_inv := fun r ↦ by ring
            right_inv := fun r ↦ by ring
            map_add' := fun r s ↦ by ring
            map_smul' := fun a r ↦ by simp; ring
            continuous_toFun := continuous_const.mul continuous_id
            continuous_invFun := continuous_id.div_const 10 } :
            ℝ ≃L[ℝ] ℝ).symm.toContinuousLinearMap‖ ≤ 1 / 10 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun r ↦ ?_
      change ‖r / 10‖ ≤ 1 / 10 * ‖r‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, Nat.abs_ofNat]
      linarith [abs_nonneg r]
    linarith
  · rw [isGDualBanachFrame_def]
    rintro ⟨A_y, hAy⟩
    rw [isGDualBanachFrameWith_def] at hAy
    have ht1 := hAy.2.2 1
    have ht0 : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
        (if i = 0 then ContinuousLinearMap.id ℝ ℝ else 0) (A_y 1) • (0 : ℕ → ℝ) i)
        atTop (𝓝 0) := by
      simp
    exact one_ne_zero (tendsto_nhds_unique ht1 ht0)

end AdditionalErrata

end Papers.arxiv_2609_28803
