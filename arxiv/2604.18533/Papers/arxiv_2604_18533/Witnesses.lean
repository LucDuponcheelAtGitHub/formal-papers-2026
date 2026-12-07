module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, Daniel Stilck França,
   "Hamiltonian dynamics from pure dissipation", arXiv:2604.18533,
   https://arxiv.org/abs/2604.18533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18533.LowerBound
public import Papers.arxiv_2604_18533.Rigidity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Counterexample for Literal `δ = ε / t` and Joint Non-Vacuity Witnesses

Provides:
- `Papers.arxiv_2604_18533.theorem_1_literal_delta_counterexample`: a compiling counterexample
  showing that the literal choice `δ = ε / t` stated in the main text of Theorem 1 (`main.tex:87`)
  fails to simulate `H = 10 σ_z` for any evolution time `T ≥ 0`, whereas Appendix A's choice
  `δ = ε / (2 ‖H‖² t)` succeeds in `theorem_1`.
- `Papers.arxiv_2604_18533.theorem_1_nonvacuous`, `theorem_1_general_jump_order_two_nonvacuous`,
  `theorem_2_nonvacuous`, and `prop_rigidity_nonvacuous`: concrete non-degenerate witnesses
  simultaneously inhabiting all main theorems on non-scalar qubit Hamiltonians.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_18533

open Matrix Complex Filter Topology
open scoped Matrix.Norms.L2Operator

/-- **Counterexample for literal `δ = ε / t` (`main.tex:87`)**:
for `H = 10 σ_z` (`‖H‖_∞ = 10`), `t = 1`, `ε = 1 / 100`, setting the literal main-text step size
`δ = ε / t = 1 / 100` yields the single jump operator `F = I - i δ H = I - (i / 10) σ_z`, whose
purely dissipative semigroup `e^{((T/t) s) 𝒟_F}` fails to uniformly approximate `𝒰_s` within
diamond distance `ε` for **every** evolution time `T ≥ 0` (contradicting Step 3 vs. Step 5:
`1 / 25 = -Tr S ≤ 6 ε / T` forces `T ≤ 3 / 2`, whereas `1 / 5 = |ω| ≥ 20 / (8 T)` forces
`T ≥ 25 / 2`). In contrast, `theorem_1` succeeds using Appendix A's step size
`δ = ε / (2 ‖H‖_∞² t)` (`main.tex:277`). -/
theorem theorem_1_literal_delta_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℂ := (10 : ℂ) • sigmaZ
    let t : ℝ := 1
    let ε : ℝ := 1 / 100
    let δ : ℝ := ε / t
    let F : Matrix (Fin 2) (Fin 2) ℂ := 1 - ((δ : ℂ) * I) • H
    H.IsHermitian ∧ 0 < t ∧ 0 < ε ∧
      ∀ T : ℝ, 0 ≤ T →
        ¬ ∀ s ∈ Set.Icc (0 : ℝ) t,
          diamondNorm
            (NormedSpace.exp (((T / t) * s) • dissipator F) - unitaryChannel H s) ≤ ε := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := (10 : ℂ) • sigmaZ
  let t : ℝ := 1
  let ε : ℝ := 1 / 100
  let δ : ℝ := ε / t
  let F : Matrix (Fin 2) (Fin 2) ℂ := 1 - ((δ : ℂ) * I) • H
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofNat,
      isHermitian_sigmaZ.eq]
  refine ⟨hH, by norm_num, by norm_num, fun T hT hUniform ↦ ?_⟩
  let Ffam : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ F
  have hH_nu : H = (((20 : ℝ) / 2 : ℝ) : ℂ) • sigmaZ := by
    simp only [H]; congr 1; norm_num
  have hUniform' : ∀ s ∈ Set.Icc (0 : ℝ) t,
      diamondNorm
        (NormedSpace.exp (((T / t) * s) • pureDissipativeLindbladian Finset.univ Ffam) -
          unitaryChannel (((20 / 2 : ℝ) : ℂ) • sigmaZ) s) ≤ ε := fun s hs ↦ by
    rw [pureDissipativeLindbladian_eq_sum, Fin.sum_univ_one, ← hH_nu]
    exact hUniform s hs
  have hε_le : ε ≤ (1 / 100 : ℝ) * min 1 (|(20 : ℝ)| * t) := by
    simp only [ε, t]; norm_num
  obtain ⟨ht_pos, hT_pos⟩ := pos_time_of_uniform_qubit Finset.univ Ffam
    (by norm_num) hT (by norm_num) hε_le hUniform'
  have hclose_bloch : ∀ τ ∈ Set.Icc (0 : ℝ) T,
      ‖NormedSpace.exp (τ • blochB Finset.univ Ffam) - rotZ ((20 * t / T) * τ)‖ ≤ ε := fun τ hτ ↦ by
    let s : ℝ := (t / T) * τ
    have hs_mem : s ∈ Set.Icc (0 : ℝ) t := by
      refine ⟨mul_nonneg (div_nonneg ht_pos.le hT_pos.le) hτ.1, ?_⟩
      have h1 : (t / T) * τ ≤ (t / T) * T := mul_le_mul_of_nonneg_left hτ.2 (by positivity)
      rwa [div_mul_cancel₀ _ hT_pos.ne'] at h1
    have hscale : (T / t) * s = τ := by simp only [s]; field_simp [ht_pos.ne', hT_pos.ne']
    have hangle : (20 : ℝ) * s = (20 * t / T) * τ := by simp only [s]; ring
    have hu := hUniform' s hs_mem
    rw [hscale] at hu
    have hmat := l2OpNorm_exp_blochB_sub_rotZ_le Finset.univ Ffam (by norm_num) hu
    rwa [hangle] at hmat
  have hTclose : ‖NormedSpace.exp (T • blochB Finset.univ Ffam) - rotZ (20 * t)‖ ≤ ε := by
    have h := hclose_bloch T ⟨hT_pos.le, le_rfl⟩
    rwa [div_mul_cancel₀ _ hT_pos.ne'] at h
  have htr_ub : -(blochS Finset.univ Ffam).trace ≤ 6 * ε / T :=
    (neg_trace_blochS_le_of_uniform Finset.univ Ffam hT_pos (by norm_num) (by norm_num) hTclose).1
  have hω_lb : (|(20 : ℝ)| * t) / (8 * T) ≤ ‖WithLp.toLp 2 (blochOmega Finset.univ Ffam)‖ :=
    eucNorm_blochOmega_ge_of_uniform Finset.univ Ffam ht_pos hT_pos (by norm_num) hε_le
      hclose_bloch
  have hpauli_a : pauliScalar F = 1 := by
    rw [pauliScalar_eq_half_trace]
    simp only [F, H, δ, ε, t, sigmaZ_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte, smul_eq_mul]
    push_cast; ring
  have hpauli_u : pauliVec F = ![0, 0, -(1 / 10 : ℂ) * I] := by
    ext k
    rw [pauliVec_eq_half_trace_mul_pauli]
    fin_cases k <;>
      simp [F, H, δ, ε, t, sigmaZ_apply, TauCeti.pauli_apply, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have htr_val : -(blochS Finset.univ Ffam).trace = 1 / 25 := by
    rw [neg_trace_blochS_eq, Fin.sum_univ_one]
    simp only [Ffam, hpauli_u, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_zero,
      zero_pow two_ne_zero, zero_add, norm_mul, norm_neg, Complex.norm_I, mul_one]
    norm_num
  have hω_val : ‖WithLp.toLp 2 (blochOmega Finset.univ Ffam)‖ = 1 / 5 := by
    have hω_eq : blochOmega Finset.univ Ffam = ![0, 0, 1 / 5] := by
      ext k
      rw [blochOmega_apply, Fin.sum_univ_one]
      fin_cases k <;>
        simp [Ffam, hpauli_a, hpauli_u, Complex.mul_im]
      norm_num
    rw [hω_eq, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs,
      zero_pow two_ne_zero, zero_add, sq_abs]
    rw [Real.sqrt_sq (by norm_num)]
  rw [htr_val] at htr_ub
  rw [hω_val] at hω_lb
  have hT_le : T ≤ 3 / 2 := by
    rw [le_div_iff₀ hT_pos] at htr_ub
    simp only [ε] at htr_ub
    linarith
  have hT_ge : 25 / 2 ≤ T := by
    rw [div_le_iff₀ (by positivity)] at hω_lb
    simp only [t] at hω_lb
    norm_num at hω_lb
    linarith
  linarith

/-- Non-degenerate joint witness for **Theorem 1** (`theorem_1`) on the non-scalar qubit
Hamiltonian `H = (1 / 2) σ_z` at `t = 1`, `ε = 1 / 200`. -/
theorem theorem_1_nonvacuous :
    let H : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • sigmaZ
    H.IsHermitian ∧ (¬ ∃ c : ℂ, H = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ∃ (δ T : ℝ), 0 < δ ∧ 0 ≤ T ∧ T ≤ 100 ∧
        sSup { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1,
          r = diamondNorm
            (NormedSpace.exp (((T / 1) * s) • dissipator (1 - ((δ : ℂ) * I) • H)) -
              unitaryChannel H s) } ≤ 1 / 200 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • sigmaZ
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      isHermitian_sigmaZ.eq]
  have hnonsc : ¬ ∃ c : ℂ, H = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rintro ⟨c, hc⟩
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    simp [H, sigmaZ_apply] at h00 h11
    have h1 : (2⁻¹ : ℂ) = -2⁻¹ := h00.trans h11.symm
    norm_num at h1
  obtain ⟨δ, hδ, T, hT, hT_le, hunif⟩ := theorem_1 hH zero_lt_one (by norm_num : (0 : ℝ) < 1 / 200)
  have hnorm : ‖H‖ = 1 / 2 := by
    rw [show H = ((1 / 2 : ℝ) : ℂ) • sigmaZ from rfl, l2OpNorm_half_smul_sigmaZ 1, abs_one]
  rw [hnorm] at hT_le
  refine ⟨hH, hnonsc, δ, T, hδ, hT, by linarith, hunif⟩

/-- Joint non-degenerate witness simultaneously inhabiting **Theorem 1** (`theorem_1`),
**Theorem 3** (`theorem_uniform_qubit_lb`), and **Theorem 2** (`theorem_2`) on the same concrete
non-scalar qubit Hamiltonian `H = (1 / 2) σ_z` (`ν = 1`, `t = 1`, `ε = 1 / 200`, `m = 1`,
`C = 2`), yielding matching two-sided bounds `25 / 192 ≤ T ≤ 100`. -/
theorem theorem_2_nonvacuous :
    let H : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • sigmaZ
    ∃ (F : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) (T : ℝ),
      (∀ j : Fin 1, ‖F j‖ ≤ 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        diamondNorm (NormedSpace.exp (((T / 1) * s) • pureDissipativeLindbladian Finset.univ F) -
          unitaryChannel H s) ≤ 1 / 200) ∧
      (25 / 192 : ℝ) ≤ T ∧ T ≤ 100 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • sigmaZ
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      isHermitian_sigmaZ.eq]
  have hnorm : ‖H‖ = 1 / 2 := by
    rw [show H = ((1 / 2 : ℝ) : ℂ) • sigmaZ from rfl, l2OpNorm_half_smul_sigmaZ 1, abs_one]
  let δ : ℝ := 1 / 100
  let T : ℝ := 100
  let F : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1 - ((δ : ℂ) * I) • H
  have hF_bd : ∀ j : Fin 1, ‖F j‖ ≤ 2 := fun _ ↦ by
    calc ‖1 - ((δ : ℂ) * I) • H‖ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ + ‖((δ : ℂ) * I) • H‖ :=
          norm_sub_le _ _
      _ ≤ 1 + (δ * 1) * (1 / 2) := by
          rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Complex.norm_I, hnorm]
          gcongr
          exact Matrix.l2_opNorm_one_le
      _ ≤ 2 := by simp only [δ]; norm_num
  have hanti : ((2 * I : ℂ)⁻¹) • (I • H - (I • H)ᴴ) = H := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hH.eq, neg_smul,
      sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul]
    have hcoeff : (2 * I : ℂ)⁻¹ * 2 * I = 1 := by
      rw [mul_assoc]
      exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero)
    rw [hcoeff, one_smul]
  have hunif : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      diamondNorm (NormedSpace.exp (((T / 1) * s) • pureDissipativeLindbladian Finset.univ F) -
        unitaryChannel H s) ≤ 1 / 200 := fun s hs ↦ by
    rw [pureDissipativeLindbladian_eq_sum, Fin.sum_univ_one]
    have htime : (T / 1) * s = s / δ := by simp only [T, δ]; ring
    rw [htime, ← exp_hamiltonianSuperop_eq_unitaryChannel]
    have hF0 : F 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) - (δ : ℂ) • (I • H) := by
      simp only [F, mul_smul]
    rw [hF0]
    have hpt := general_jump_error_le (I • H) (by positivity : 0 < δ) hs.1
    rw [hanti] at hpt
    have hD_bd : diamondNorm (dissipator (I • H)) ≤ 2 * (1 / 2 : ℝ) ^ 2 := by
      calc diamondNorm (dissipator (I • H)) ≤ 2 * ‖I • H‖ ^ 2 := diamondNorm_dissipator_le _
        _ = 2 * ‖H‖ ^ 2 := by rw [norm_smul, Complex.norm_I, one_mul]
        _ = 2 * (1 / 2 : ℝ) ^ 2 := by rw [hnorm]
    calc diamondNorm (NormedSpace.exp ((s / δ) • dissipator (1 - (δ : ℂ) • (I • H))) -
            NormedSpace.exp (s • hamiltonianSuperop H))
        ≤ s * δ * diamondNorm (dissipator (I • H)) := hpt
      _ ≤ 1 * (1 / 100) * (2 * (1 / 2 : ℝ) ^ 2) := by
          have hs_le : s * δ ≤ 1 * (1 / 100) := by
            simp only [δ]; exact mul_le_mul_of_nonneg_right hs.2 (by positivity)
          exact mul_le_mul hs_le hD_bd (diamondNorm_nonneg _) (by positivity)
      _ = 1 / 200 := by norm_num
  have hlb := (theorem_uniform_qubit_lb F (ν := 1) (t := 1) (T := T) (C := 2) (ε := 1 / 200)
    zero_le_one (by norm_num) hF_bd (by norm_num) (by norm_num) hunif).2.2.2.1
  have hlb' : (25 / 192 : ℝ) ≤ T := by
    have hval : (|(1 : ℝ)| * 1) ^ 2 / (384 * ((1 : ℕ) : ℝ) * 2 ^ 2 * (1 / 200)) = 25 / 192 := by
      norm_num
    rwa [hval] at hlb
  exact ⟨F, T, hF_bd, hunif, hlb', le_rfl⟩

/-- Joint non-degenerate witness for **Propositions 1 and 2** (`prop_rigidity_generator` and
`prop_rigidity_jumps`) on the non-scalar qubit Hamiltonian `H = σ_z` with `F_δ = I - i δ σ_z`. -/
theorem prop_rigidity_nonvacuous :
    let F : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ δ ↦ 1 - ((δ : ℂ) * I) • sigmaZ
    sigmaZ.IsHermitian ∧ (¬ ∃ c : ℂ, sigmaZ = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ContDiffOn ℝ 2
        (fun δ : ℝ ↦ pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) (Set.Ico 0 1) ∧
      Tendsto
        (fun δ : ℝ ↦ sSup { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1,
          r = diamondNorm
            (NormedSpace.exp
                ((s / δ) • pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) -
              NormedSpace.exp (s • hamiltonianSuperop sigmaZ)) })
        (𝓝[>] 0) (𝓝 0) := by
  let F : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ δ ↦ 1 - ((δ : ℂ) * I) • sigmaZ
  have hnonsc : ¬ ∃ c : ℂ, sigmaZ = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rintro ⟨c, hc⟩
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    simp [sigmaZ_apply] at h00 h11
    have h1 : (1 : ℂ) = -1 := h00.trans h11.symm
    norm_num at h1
  have hL_eq : ∀ δ : ℝ, pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ) =
      δ • hamiltonianSuperop sigmaZ + (δ ^ 2) • dissipator sigmaZ := fun δ ↦ by
    rw [pureDissipativeLindbladian_eq_sum, Fin.sum_univ_one]
    exact dissipator_one_sub_I_smul isHermitian_sigmaZ δ
  have hSmooth : ContDiffOn ℝ 2
      (fun δ : ℝ ↦ pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) (Set.Ico 0 1) := by
    let LH0 : Superop (Fin 2) := hamiltonianSuperop sigmaZ
    let D0 : Superop (Fin 2) := dissipator sigmaZ
    have hfun : (fun δ : ℝ ↦ pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) =
        fun δ : ℝ ↦ δ • LH0 + (δ ^ 2) • D0 := funext hL_eq
    rw [hfun]
    have h1 : ContDiff ℝ (2 : ℕ) (fun δ : ℝ ↦ δ • LH0) := contDiff_id.smul contDiff_const
    have hsq : ContDiff ℝ (2 : ℕ) (fun δ : ℝ ↦ δ ^ 2) := contDiff_id.pow 2
    have h2 : ContDiff ℝ (2 : ℕ) (fun δ : ℝ ↦ (δ ^ 2) • D0) := hsq.smul contDiff_const
    exact (h1.add h2).contDiffOn
  have hanti : ((2 * I : ℂ)⁻¹) • (I • sigmaZ - (I • sigmaZ)ᴴ) = sigmaZ := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, isHermitian_sigmaZ.eq,
      neg_smul, sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul]
    have hcoeff : (2 * I : ℂ)⁻¹ * 2 * I = 1 := by
      rw [mul_assoc]
      exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero)
    rw [hcoeff, one_smul]
  have hD_bd : diamondNorm (dissipator (I • sigmaZ)) ≤ 2 := by
    calc diamondNorm (dissipator (I • sigmaZ)) ≤ 2 * ‖I • sigmaZ‖ ^ 2 :=
          diamondNorm_dissipator_le _
      _ = 2 * ‖sigmaZ‖ ^ 2 := by rw [norm_smul, Complex.norm_I, one_mul]
      _ = 2 := by rw [l2OpNorm_sigmaZ]; norm_num
  have hApprox : Tendsto
      (fun δ : ℝ ↦ sSup { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1,
        r = diamondNorm
          (NormedSpace.exp
              ((s / δ) • pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) -
            NormedSpace.exp (s • hamiltonianSuperop sigmaZ)) })
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun δ : ℝ ↦ 2 * δ) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ_pos : 0 < δ := hδ
      have hub : ∀ r ∈ { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1,
          r = diamondNorm
            (NormedSpace.exp
                ((s / δ) • pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) -
              NormedSpace.exp (s • hamiltonianSuperop sigmaZ)) }, r ≤ 2 * δ := by
        rintro r ⟨s, hs, rfl⟩
        rw [pureDissipativeLindbladian_eq_sum, Fin.sum_univ_one]
        have hF0 : F 0 δ = (1 : Matrix (Fin 2) (Fin 2) ℂ) - (δ : ℂ) • (I • sigmaZ) := by
          simp only [F, mul_smul]
        rw [hF0]
        have hpt := general_jump_error_le (I • sigmaZ) hδ_pos hs.1
        rw [hanti] at hpt
        calc diamondNorm (NormedSpace.exp ((s / δ) • dissipator (1 - (δ : ℂ) • (I • sigmaZ))) -
                NormedSpace.exp (s • hamiltonianSuperop sigmaZ))
            ≤ s * δ * diamondNorm (dissipator (I • sigmaZ)) := hpt
          _ ≤ (1 * δ) * 2 := by
              have hs_le : s * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hs.2 hδ_pos.le
              exact mul_le_mul hs_le hD_bd (diamondNorm_nonneg _) (by positivity)
          _ = 2 * δ := by ring
      have hbdd : BddAbove { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1,
          r = diamondNorm
            (NormedSpace.exp
                ((s / δ) • pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) -
              NormedSpace.exp (s • hamiltonianSuperop sigmaZ)) } := ⟨2 * δ, hub⟩
      have hnonneg : 0 ≤ sSup { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1,
          r = diamondNorm
            (NormedSpace.exp
                ((s / δ) • pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) -
              NormedSpace.exp (s • hamiltonianSuperop sigmaZ)) } :=
        le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [diamondNorm_zero]⟩
      rw [Real.norm_of_nonneg hnonneg]
      exact csSup_le ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [diamondNorm_zero]⟩⟩ hub
    · have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using tendsto_const_nhds.mul hid
  exact ⟨isHermitian_sigmaZ, hnonsc, hSmooth, hApprox⟩

/-- Non-degenerate joint witness for `theorem_1_general_jump_order_two` (`main.tex:94-97`) on
`H = (1 / 2) σ_z`, `A = i H`, and `F δ = I - i δ H + δ² σ_z` (`‖F δ - (I - δ A)‖ = δ²`) at
`t = 1`, `ε = 1 / 200`. -/
theorem theorem_1_general_jump_order_two_nonvacuous :
    let H : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • sigmaZ
    let A : Matrix (Fin 2) (Fin 2) ℂ := I • H
    let F : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun δ ↦
      (1 : Matrix (Fin 2) (Fin 2) ℂ) - (δ : ℂ) • A + ((δ ^ 2 : ℝ) : ℂ) • sigmaZ
    H.IsHermitian ∧ (¬ ∃ c : ℂ, H = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ δ ∈ Set.Ico (0 : ℝ) 1,
        ‖F δ - ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (δ : ℂ) • A)‖ ≤ 1 * δ ^ 2) ∧
      ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ T : ℝ, 0 ≤ T ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          diamondNorm (NormedSpace.exp (((T / 1) * s) • dissipator (F δ)) - unitaryChannel H s) ≤
            1 / 200) := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • sigmaZ
  let A : Matrix (Fin 2) (Fin 2) ℂ := I • H
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun δ ↦
    (1 : Matrix (Fin 2) (Fin 2) ℂ) - (δ : ℂ) • A + ((δ ^ 2 : ℝ) : ℂ) • sigmaZ
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      isHermitian_sigmaZ.eq]
  have hnonsc : ¬ ∃ c : ℂ, H = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rintro ⟨c, hc⟩
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    simp [H, sigmaZ_apply] at h00 h11
    have h1 : (2⁻¹ : ℂ) = -2⁻¹ := h00.trans h11.symm
    norm_num at h1
  have hF : ∀ δ ∈ Set.Ico (0 : ℝ) 1,
      ‖F δ - ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (δ : ℂ) • A)‖ ≤ 1 * δ ^ 2 := fun δ _ ↦ by
    have hsub : F δ - ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (δ : ℂ) • A) =
        ((δ ^ 2 : ℝ) : ℂ) • sigmaZ := by
      simp only [F]; abel
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg δ), l2OpNorm_sigmaZ,
      mul_one, one_mul]
  have hanti : ((2 * I : ℂ)⁻¹) • (A - Aᴴ) = H := by
    rw [show A = I • H from rfl, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      hH.eq, neg_smul, sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul]
    have hcoeff : (2 * I : ℂ)⁻¹ * 2 * I = 1 := by
      rw [mul_assoc]
      exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero)
    rw [hcoeff, one_smul]
  obtain ⟨δ, hδ, T, hT, _, hunif⟩ :=
    theorem_1_general_jump_order_two F A zero_lt_one zero_le_one hF zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 200)
  rw [hanti] at hunif
  exact ⟨hH, hnonsc, hF, δ, hδ, T, hT, hunif⟩

end Papers.arxiv_2604_18533

