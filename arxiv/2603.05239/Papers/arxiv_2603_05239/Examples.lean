module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talitha Nauta, Richard Pates, "Computing
   Scaled Relative Graphs of Discrete-time LTI Systems from Data", arXiv:2603.05239 (v2),
   https://arxiv.org/abs/2603.05239, DOI: https://doi.org/10.1109/LCSYS.2026.3700680. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05239.BehavioralHankel
public import Papers.arxiv_2603_05239.StateSpaceSRG

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Concrete State-Space Examples: Unstable MIMO, Low-Pass, and High-Pass Filters

Formalizes the three benchmark discrete-time linear time-invariant state-space realizations and
their structural and Scaled Relative Graph properties from Section V of Talitha Nauta and Richard
Pates, *Computing Scaled Relative Graphs of Discrete-time LTI Systems from Data*,
`arXiv:2603.05239v2`, under standard Lean axioms:

1. **Unstable MIMO system (`unstableMIMOSystem : StateSpaceSystem 4 2`)**:
   - Minimality (`isMinimal_unstableMIMOSystem`) and exact system lag `2`
     (`isLagUpperBound_unstableMIMOSystem_two`, `isLagUpperBound_unstableMIMOSystem`,
     `systemLag_unstableMIMOSystem`).
   - Unbounded truncated maximum gain across all real shifts and membership of the point at
     infinity in `setLimit (fun τ ↦ linearSRG (truncL2Op unstableMIMOSystem (τ + 1)))`
     (`iSup_maxGain_truncL2Op_unstableMIMOSystem_eq_top`,
     `infty_mem_setLimit_linearSRG_unstableMIMOSystem`).
   - Contrasting finite $\ell_2$ gain `maxGain (l2Op unstableMIMOSystem) < ⊤` via an indefinite
     symmetric storage matrix, proving `OnePoint.infty ∉ closure (linearSRG (l2Op ...))` and
     strict separation between the $\ell_2$ SRG closure and the truncated SRG limit.
2. **Low-pass and high-pass filter systems (`lowPassFilterSystem`, `highPassFilterSystem`)**:
   - Minimality and exact system lag `2` (`isMinimal_lowPassFilterSystem`,
     `systemLag_lowPassFilterSystem`, `isMinimal_highPassFilterSystem`,
     `systemLag_highPassFilterSystem`).
   - Explicit positive-definite Stein/Lyapunov certificate `P ≻ 0` with `P - Aᵀ P A ≻ 0`,
     proving `Matrix.IsSchurStable` (`isSchurStable_lowPassFilterSystem`,
     `isSchurStable_highPassFilterSystem`) and yielding finite truncated and $\ell_2$ maximum
     gains and boundedness away from `∞` for both filter SRGs.

## Source correspondence

Corresponds to Section V (the unstable MIMO system, low-pass filter, and high-pass filter
state-space examples) of Talitha Nauta and Richard Pates, *Computing Scaled Relative Graphs of
Discrete-time LTI Systems from Data*, `arXiv:2603.05239v2`.
-/

public section

open Filter Matrix Metric Set Submodule Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2603_05239

/-! ### Section 1: Unstable Four-State Two-Channel MIMO System -/

section UnstableMIMO

/-- Four-state, two-input, two-output unstable discrete-time MIMO realization with diagonal state
matrix `diag(1/2, 21/20, -3/10, -9/10)` and zero feedthrough. -/
noncomputable def unstableMIMOSystem : StateSpaceSystem 4 2 where
  A := !![(1 / 2 : ℝ), 0, 0, 0;
          0, 21 / 20, 0, 0;
          0, 0, -3 / 10, 0;
          0, 0, 0, -9 / 10]
  B := !![(-2 : ℝ), 0;
          1, 0;
          1, -2;
          -1, 0]
  C := !![(1 / 5 : ℝ), -3 / 10, 2 / 5, 0;
          0, 1 / 10, -3 / 10, 1 / 2]
  D := 0

/-- Definitional unfolding of `unstableMIMOSystem`. -/
theorem unstableMIMOSystem_def :
    unstableMIMOSystem =
      { A := !![(1 / 2 : ℝ), 0, 0, 0;
                0, 21 / 20, 0, 0;
                0, 0, -3 / 10, 0;
                0, 0, 0, -9 / 10]
        B := !![(-2 : ℝ), 0;
                1, 0;
                1, -2;
                -1, 0]
        C := !![(1 / 5 : ℝ), -3 / 10, 2 / 5, 0;
                0, 1 / 10, -3 / 10, 1 / 2]
        D := 0 } := by rfl

@[simp, grind =]
lemma unstableMIMOSystem_A :
    unstableMIMOSystem.A =
      !![(1 / 2 : ℝ), 0, 0, 0;
         0, 21 / 20, 0, 0;
         0, 0, -3 / 10, 0;
         0, 0, 0, -9 / 10] := by rfl

@[simp, grind =]
lemma unstableMIMOSystem_B :
    unstableMIMOSystem.B =
      !![(-2 : ℝ), 0;
         1, 0;
         1, -2;
         -1, 0] := by rfl

@[simp, grind =]
lemma unstableMIMOSystem_C :
    unstableMIMOSystem.C =
      !![(1 / 5 : ℝ), -3 / 10, 2 / 5, 0;
         0, 1 / 10, -3 / 10, 1 / 2] := by rfl

@[simp, grind =]
lemma unstableMIMOSystem_D :
    unstableMIMOSystem.D = 0 := by rfl

/-- Horizon `2` is a valid observability lag upper bound for `unstableMIMOSystem`. -/
theorem isLagUpperBound_unstableMIMOSystem_two :
    IsLagUpperBound unstableMIMOSystem.A unstableMIMOSystem.C 2 := by
  rw [isLagUpperBound_iff]
  refine ⟨by decide, ?_⟩
  suffices hrank :
      (observabilityBlockMat unstableMIMOSystem.A unstableMIMOSystem.C 2).rank =
        Fintype.card (Fin 4) by
    simpa using hrank
  rw [Matrix.rank_eq_card_iff_mulVec_injective, ← Matrix.coe_mulVecLin,
    ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hrow : ∀ (i c : Fin 2),
      ((unstableMIMOSystem.C * unstableMIMOSystem.A ^ i.1) *ᵥ x) c = 0 := fun i c ↦ by
    have h := congrFun hx (i, c)
    rwa [Matrix.mulVecLin_apply, observabilityBlockMat_mulVec_apply] at h
  have h00 := hrow 0 0
  have h01 := hrow 0 1
  have h10 := hrow 1 0
  have h11 := hrow 1 1
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, unstableMIMOSystem_A,
    unstableMIMOSystem_C, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h00 h01 h10 h11
  norm_num at h00 h01 h10 h11
  ext j
  fin_cases j <;> simp <;> linarith

/-- Horizon `3` is also a valid observability lag upper bound for `unstableMIMOSystem`. -/
theorem isLagUpperBound_unstableMIMOSystem :
    IsLagUpperBound unstableMIMOSystem.A unstableMIMOSystem.C 3 :=
  isLagUpperBound_mono isLagUpperBound_unstableMIMOSystem_two (by decide)

private lemma isControllable_unstableMIMOSystem :
    Matrix.IsControllable unstableMIMOSystem.A unstableMIMOSystem.B := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
  intro z
  rw [Fintype.card_fin, Matrix.mem_reachableSubmoduleUpTo_iff_exists_control]
  let w₀ : ℝ := (-100 / 77 : ℝ) * (-z 0 / 2)
  let w₁ : ℝ := (400 / 429 : ℝ) * z 1
  let w₃ : ℝ := (100 / 273 : ℝ) * (-z 3)
  let c₁ : ℝ := w₀ + w₁ + w₃
  let c₂ : ℝ := (-3 / 20 : ℝ) * w₀ + (2 / 5 : ℝ) * w₁ + (-31 / 20 : ℝ) * w₃
  let c₃ : ℝ := (-189 / 200 : ℝ) * w₀ + (-9 / 20 : ℝ) * w₁ + (21 / 40 : ℝ) * w₃
  let d₃ : ℝ := ((9 / 100 : ℝ) * c₁ - (3 / 10 : ℝ) * c₂ + c₃ - z 2) / 2
  let u : ℕ → Fin 2 → ℝ := fun k ↦
    if k = 1 then ![c₁, 0]
    else if k = 2 then ![c₂, 0]
    else if k = 3 then ![c₃, d₃]
    else 0
  refine ⟨u, ?_⟩
  have hstep : ∀ (x : Fin 4 → ℝ) (v : Fin 2 → ℝ),
      unstableMIMOSystem.A *ᵥ x + unstableMIMOSystem.B *ᵥ v =
        ![(1 / 2 : ℝ) * x 0 - 2 * v 0,
          (21 / 20 : ℝ) * x 1 + v 0,
          (-3 / 10 : ℝ) * x 2 + v 0 - 2 * v 1,
          (-9 / 10 : ℝ) * x 3 - v 0] := fun x v ↦ by
    ext i
    fin_cases i <;>
      simp [unstableMIMOSystem_A, unstableMIMOSystem_B, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_two] <;>
      ring
  rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ,
    Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
    hstep, hstep, hstep, hstep]
  ext i
  fin_cases i <;>
    simp [u, c₁, c₂, c₃, d₃, w₀, w₁, w₃] <;>
    ring

/-- `unstableMIMOSystem` is minimal (both Kalman controllable and Kalman observable). -/
theorem isMinimal_unstableMIMOSystem : unstableMIMOSystem.IsMinimal :=
  (StateSpaceSystem.isMinimal_iff unstableMIMOSystem).mpr
    ⟨isControllable_unstableMIMOSystem,
      isObservable_of_isLagUpperBound isLagUpperBound_unstableMIMOSystem_two⟩

/-- The exact observability lag of `unstableMIMOSystem` is `2`. -/
theorem systemLag_unstableMIMOSystem :
    systemLag unstableMIMOSystem.A unstableMIMOSystem.C = 2 := by
  have hObs : Matrix.IsObservable unstableMIMOSystem.A unstableMIMOSystem.C :=
    ((StateSpaceSystem.isMinimal_iff unstableMIMOSystem).mp isMinimal_unstableMIMOSystem).2
  have hle : systemLag unstableMIMOSystem.A unstableMIMOSystem.C ≤ 2 :=
    systemLag_le_of_isLagUpperBound isLagUpperBound_unstableMIMOSystem_two
  have hge : 1 ≤ systemLag unstableMIMOSystem.A unstableMIMOSystem.C :=
    pos_systemLag_of_isObservable hObs
  have hne1 : systemLag unstableMIMOSystem.A unstableMIMOSystem.C ≠ 1 := by
    intro h1
    have hlag1 := isLagUpperBound_systemLag hObs
    rw [h1] at hlag1
    have hrank_le :
        (observabilityBlockMat unstableMIMOSystem.A unstableMIMOSystem.C 1).rank ≤ 2 := by
      simpa using
        (observabilityBlockMat unstableMIMOSystem.A unstableMIMOSystem.C 1).rank_le_card_height
    rw [isLagUpperBound_iff] at hlag1
    omega
  omega

private lemma stateSeq_unstableMIMOSystem_impulse (k : ℕ) :
    let u : ℕ → Fin 2 → ℝ := fun j i ↦ if j = 0 ∧ i = 0 then 1 else 0
    stateSeq unstableMIMOSystem 0 u (k + 1) =
      ![(-2 : ℝ) * (1 / 2 : ℝ) ^ k,
        (21 / 20 : ℝ) ^ k,
        (-3 / 10 : ℝ) ^ k,
        -((-(9 / 10 : ℝ)) ^ k)] := by
  intro u
  induction k with
  | zero =>
    rw [zero_add, stateSeq_succ, stateSeq_zero, Matrix.mulVec_zero, zero_add]
    ext i
    fin_cases i <;>
      simp [u, unstableMIMOSystem_B, Matrix.mulVec, dotProduct]
  | succ k ih =>
    rw [stateSeq_succ, ih]
    have hu_zero : u (k + 1) = 0 := by ext i; simp [u]
    rw [hu_zero, Matrix.mulVec_zero, add_zero]
    ext i
    fin_cases i <;>
      simp [unstableMIMOSystem_A, Matrix.mulVec, dotProduct, Fin.sum_univ_four, pow_succ] <;>
      ring

/-- For every real output shift `α`, the truncated operators of `unstableMIMOSystem.shiftOutput α`
have unbounded maximum gain as `τ → ∞`. -/
theorem iSup_maxGain_truncL2Op_shiftOutput_unstableMIMOSystem_eq_top (α : ℝ) :
    (⨆ τ : ℕ, maxGain (truncL2Op (unstableMIMOSystem.shiftOutput α) (τ + 1))) = ⊤ := by
  cases hsup : (⨆ τ : ℕ, maxGain (truncL2Op (unstableMIMOSystem.shiftOutput α) (τ + 1))) with
  | top => rfl
  | coe γ =>
    exfalso
    let u : ℕ → Fin 2 → ℝ := fun j i ↦ if j = 0 ∧ i = 0 then 1 else 0
    have hbound := (maxGain_truncL2Op_iSup_le_iff
      (unstableMIMOSystem.shiftOutput α) γ).mp hsup.le
    obtain ⟨m, hm⟩ := exists_nat_gt (((γ : ℝ) + 1) * (4000 / 123))
    have hN := hbound (2 * m + 2) u
    have hu_sum : (∑ j ∈ Finset.range (2 * m + 2), (u j ⬝ᵥ u j)) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [u, dotProduct]
      · intro j _ hj0
        have huj : u j = 0 := by ext i; simp [u, hj0]
        simp [huj]
      · simp
    have hsingle :
        outputSeq (unstableMIMOSystem.shiftOutput α) 0 u (2 * m + 1) ⬝ᵥ
          outputSeq (unstableMIMOSystem.shiftOutput α) 0 u (2 * m + 1) ≤
        ∑ j ∈ Finset.range (2 * m + 2),
          (outputSeq (unstableMIMOSystem.shiftOutput α) 0 u j ⬝ᵥ
            outputSeq (unstableMIMOSystem.shiftOutput α) 0 u j) :=
      Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have hy_sq_le :
        (outputSeq (unstableMIMOSystem.shiftOutput α) 0 u (2 * m + 1) 0) ^ 2 ≤ (γ : ℝ) ^ 2 := by
      have hcoord :
          (outputSeq (unstableMIMOSystem.shiftOutput α) 0 u (2 * m + 1) 0) ^ 2 ≤
            outputSeq (unstableMIMOSystem.shiftOutput α) 0 u (2 * m + 1) ⬝ᵥ
              outputSeq (unstableMIMOSystem.shiftOutput α) 0 u (2 * m + 1) := by
        simp only [dotProduct, Fin.sum_univ_two]
        nlinarith [sq_nonneg (outputSeq (unstableMIMOSystem.shiftOutput α) 0 u (2 * m + 1) 1)]
      rw [hu_sum, mul_one] at hN
      exact hcoord.trans (hsingle.trans hN)
    have hy_val :
        outputSeq (unstableMIMOSystem.shiftOutput α) 0 u (2 * m + 1) 0 =
          -(2 / 5 : ℝ) * (1 / 4 : ℝ) ^ m - (3 / 10 : ℝ) * (441 / 400 : ℝ) ^ m +
            (2 / 5 : ℝ) * (9 / 100 : ℝ) ^ m := by
      have hst : stateSeq (unstableMIMOSystem.shiftOutput α) 0 u (2 * m + 1) =
          stateSeq unstableMIMOSystem 0 u (2 * m + 1) := by
        generalize 2 * m + 1 = k
        induction k with
        | zero => simp [stateSeq_zero]
        | succ k ih => simp [stateSeq_succ, ih]
      have hu_zero : u (2 * m + 1) = 0 := by ext i; simp [u]
      rw [outputSeq_apply, hst, hu_zero, Matrix.mulVec_zero, add_zero,
        StateSpaceSystem.shiftOutput_C, stateSeq_unstableMIMOSystem_impulse (2 * m)]
      simp only [unstableMIMOSystem_C, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, pow_mul]
      norm_num
      ring
    have hpow1 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := pow_nonneg (by norm_num) m
    have hpow2 : (9 / 100 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hbern : 1 + (m : ℝ) * (41 / 400 : ℝ) ≤ (441 / 400 : ℝ) ^ m := by
      have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 41 / 400) m
      norm_num at hb ⊢
      exact hb
    have hy_neg : outputSeq (unstableMIMOSystem.shiftOutput α) 0 u (2 * m + 1) 0 < -(γ : ℝ) := by
      rw [hy_val]
      linarith
    have hγ_nn : (0 : ℝ) ≤ (γ : ℝ) := γ.coe_nonneg
    nlinarith

/-- The truncated maximum gains of `unstableMIMOSystem` diverge to `⊤` as `τ → ∞`. -/
theorem iSup_maxGain_truncL2Op_unstableMIMOSystem_eq_top :
    (⨆ τ : ℕ, maxGain (truncL2Op unstableMIMOSystem (τ + 1))) = ⊤ := by
  have hshift0 : unstableMIMOSystem.shiftOutput 0 = unstableMIMOSystem := by
    ext <;> simp
  simpa [hshift0] using iSup_maxGain_truncL2Op_shiftOutput_unstableMIMOSystem_eq_top 0

/-- The sequential limit `lim_{τ → ∞} SRG(T^{τ+1})` of `unstableMIMOSystem` contains the point at
infinity. -/
theorem infty_mem_setLimit_linearSRG_unstableMIMOSystem :
    OnePoint.infty ∈ setLimit (fun τ ↦ linearSRG (truncL2Op unstableMIMOSystem (τ + 1))) := by
  rw [setLimit_linearSRG_truncL2Op unstableMIMOSystem, mem_iInter]
  intro α
  rw [infty_mem_srgAnnulus_iff]
  simp_rw [← truncL2Op_shiftOutput unstableMIMOSystem _ α]
  exact iSup_maxGain_truncL2Op_shiftOutput_unstableMIMOSystem_eq_top α

/-- Despite its unstable eigenvalue `21/20 > 1`, the infinite-horizon $\ell_2$ operator
`l2Op unstableMIMOSystem` has finite maximum gain (`< ⊤`). -/
theorem maxGain_l2Op_unstableMIMOSystem_lt_top :
    maxGain (l2Op unstableMIMOSystem) < ⊤ := by
  rw [maxGain_l2Op_eq unstableMIMOSystem isMinimal_unstableMIMOSystem]
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![4, -400, 100, 100]
  have hPsymm : P.IsSymm := Matrix.isSymm_diagonal _
  have hLMI : (-maxGainLMI unstableMIMOSystem P (100 : ℝ≥0)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(maxGainLMI_isSymm hPsymm _).neg, fun v ↦ ?_⟩
    rw [← Sum.elim_comp_inl_inr v]
    set x : Fin 4 → ℝ := v ∘ Sum.inl
    set u : Fin 2 → ℝ := v ∘ Sum.inr
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg,
      quadForm_maxGainLMI_eq, NNReal.coe_ofNat]
    have hexp :
        (unstableMIMOSystem.A *ᵥ x + unstableMIMOSystem.B *ᵥ u) ⬝ᵥ
          (P *ᵥ (unstableMIMOSystem.A *ᵥ x + unstableMIMOSystem.B *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) +
          (unstableMIMOSystem.C *ᵥ x + unstableMIMOSystem.D *ᵥ u) ⬝ᵥ
            (unstableMIMOSystem.C *ᵥ x + unstableMIMOSystem.D *ᵥ u) -
          (100 : ℝ) ^ 2 * (u ⬝ᵥ u) =
        (-3 * x 0 ^ 2 - 8 * x 0 * u 0 + 16 * u 0 ^ 2) +
        (-41 * x 1 ^ 2 - 840 * x 1 * u 0 - 400 * u 0 ^ 2) +
        (-91 * x 2 ^ 2 - 60 * x 2 * u 0 + 120 * x 2 * u 1 +
          100 * u 0 ^ 2 - 400 * u 0 * u 1 + 400 * u 1 ^ 2) +
        (-19 * x 3 ^ 2 + 180 * x 3 * u 0 + 100 * u 0 ^ 2) +
        ((1 / 5 : ℝ) * x 0 - (3 / 10 : ℝ) * x 1 + (2 / 5 : ℝ) * x 2) ^ 2 +
        ((1 / 10 : ℝ) * x 1 - (3 / 10 : ℝ) * x 2 + (1 / 2 : ℝ) * x 3) ^ 2 -
        10000 * (u 0 ^ 2 + u 1 ^ 2) := by
      simp [P, unstableMIMOSystem_A, unstableMIMOSystem_B, unstableMIMOSystem_C,
        unstableMIMOSystem_D, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.diagonal_apply]
      ring
    rw [hexp]
    have hc0 : ((1 / 5 : ℝ) * x 0 - (3 / 10 : ℝ) * x 1 + (2 / 5 : ℝ) * x 2) ^ 2 ≤
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 + x 2)]
    have hc1 : ((1 / 10 : ℝ) * x 1 - (3 / 10 : ℝ) * x 2 + (1 / 2 : ℝ) * x 3) ^ 2 ≤
        x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      nlinarith [sq_nonneg (x 1 + x 2), sq_nonneg (x 1 - x 3), sq_nonneg (x 2 + x 3)]
    have h0 : -3 * x 0 ^ 2 - 8 * x 0 * u 0 + 16 * u 0 ^ 2 + x 0 ^ 2 ≤ 24 * u 0 ^ 2 := by
      nlinarith [sq_nonneg (x 0 + 2 * u 0)]
    have h1 : -41 * x 1 ^ 2 - 840 * x 1 * u 0 - 400 * u 0 ^ 2 + 2 * x 1 ^ 2 ≤
        5480 * u 0 ^ 2 := by
      nlinarith [sq_nonneg (x 1 + 14 * u 0)]
    have h2 : -91 * x 2 ^ 2 - 60 * x 2 * u 0 + 120 * x 2 * u 1 +
        100 * u 0 ^ 2 - 400 * u 0 * u 1 + 400 * u 1 ^ 2 + 2 * x 2 ^ 2 ≤
        400 * u 0 ^ 2 + 800 * u 1 ^ 2 := by
      nlinarith [sq_nonneg (2 * x 2 + u 0 - 2 * u 1), sq_nonneg (u 0 + u 1),
        sq_nonneg (u 0 - 2 * u 1)]
    have h3 : -19 * x 3 ^ 2 + 180 * x 3 * u 0 + 100 * u 0 ^ 2 + x 3 ^ 2 ≤ 550 * u 0 ^ 2 := by
      nlinarith [sq_nonneg (x 3 - 5 * u 0)]
    have hu0 : 0 ≤ u 0 ^ 2 := sq_nonneg (u 0)
    have hu1 : 0 ≤ u 1 ^ 2 := sq_nonneg (u 1)
    linarith
  exact lt_of_le_of_lt
    (iInf₂_le (f := fun (γ : ℝ≥0)
      (_ : ∃ P : Matrix (Fin 4) (Fin 4) ℝ,
        P.IsSymm ∧ (-maxGainLMI unstableMIMOSystem P γ).PosSemidef) ↦ (γ : ℝ≥0∞))
      (100 : ℝ≥0) ⟨P, hPsymm, hLMI⟩)
    ENNReal.coe_lt_top

/-- The point at infinity does not belong to `closure (linearSRG (l2Op unstableMIMOSystem))`. -/
theorem infty_notMem_closure_linearSRG_l2Op_unstableMIMOSystem :
    OnePoint.infty ∉ closure (linearSRG (l2Op unstableMIMOSystem)) := by
  rw [closure_linearSRG_l2Op unstableMIMOSystem, mem_iInter]
  intro hall
  have h0 := hall 0
  rw [infty_mem_srgAnnulus_iff, ← l2Op_shiftOutput unstableMIMOSystem 0] at h0
  have hshift0 : unstableMIMOSystem.shiftOutput 0 = unstableMIMOSystem := by
    ext <;> simp
  rw [hshift0] at h0
  exact maxGain_l2Op_unstableMIMOSystem_lt_top.ne h0

/-- For `unstableMIMOSystem`, the $\ell_2$ SRG closure strictly differs from the sequential limit
of truncated SRGs. -/
theorem closure_linearSRG_l2Op_ne_setLimit_truncL2Op_unstableMIMOSystem :
    closure (linearSRG (l2Op unstableMIMOSystem)) ≠
      setLimit (fun τ ↦ linearSRG (truncL2Op unstableMIMOSystem (τ + 1))) := by
  intro heq
  apply infty_notMem_closure_linearSRG_l2Op_unstableMIMOSystem
  rw [heq]
  exact infty_mem_setLimit_linearSRG_unstableMIMOSystem

end UnstableMIMO

/-! ### Section 2: Second-Order Low-Pass and High-Pass Filter Systems -/

section Filters

/-- Second-order discrete-time SISO low-pass filter realization. -/
noncomputable def lowPassFilterSystem : StateSpaceSystem 2 1 where
  A := !![(94 / 100 : ℝ), -33 / 100;
          1, 0]
  B := !![(1 : ℝ); 0]
  C := !![(29 / 100 : ℝ), 7 / 100]
  D := !![(10 / 100 : ℝ)]

/-- Definitional unfolding of `lowPassFilterSystem`. -/
theorem lowPassFilterSystem_def :
    lowPassFilterSystem =
      { A := !![(94 / 100 : ℝ), -33 / 100;
                1, 0]
        B := !![(1 : ℝ); 0]
        C := !![(29 / 100 : ℝ), 7 / 100]
        D := !![(10 / 100 : ℝ)] } := by rfl

@[simp, grind =]
lemma lowPassFilterSystem_A :
    lowPassFilterSystem.A = !![(94 / 100 : ℝ), -33 / 100; 1, 0] := by rfl

@[simp, grind =]
lemma lowPassFilterSystem_B :
    lowPassFilterSystem.B = !![(1 : ℝ); 0] := by rfl

@[simp, grind =]
lemma lowPassFilterSystem_C :
    lowPassFilterSystem.C = !![(29 / 100 : ℝ), 7 / 100] := by rfl

@[simp, grind =]
lemma lowPassFilterSystem_D :
    lowPassFilterSystem.D = !![(10 / 100 : ℝ)] := by rfl

/-- Second-order discrete-time SISO high-pass filter realization sharing the dynamics `(A, B)` of
`lowPassFilterSystem`. -/
noncomputable def highPassFilterSystem : StateSpaceSystem 2 1 where
  A := !![(94 / 100 : ℝ), -33 / 100;
          1, 0]
  B := !![(1 : ℝ); 0]
  C := !![(-60 / 100 : ℝ), 38 / 100]
  D := !![(57 / 100 : ℝ)]

/-- Definitional unfolding of `highPassFilterSystem`. -/
theorem highPassFilterSystem_def :
    highPassFilterSystem =
      { A := !![(94 / 100 : ℝ), -33 / 100;
                1, 0]
        B := !![(1 : ℝ); 0]
        C := !![(-60 / 100 : ℝ), 38 / 100]
        D := !![(57 / 100 : ℝ)] } := by rfl

@[simp, grind =]
lemma highPassFilterSystem_A :
    highPassFilterSystem.A = !![(94 / 100 : ℝ), -33 / 100; 1, 0] := by rfl

@[simp, grind =]
lemma highPassFilterSystem_B :
    highPassFilterSystem.B = !![(1 : ℝ); 0] := by rfl

@[simp, grind =]
lemma highPassFilterSystem_C :
    highPassFilterSystem.C = !![(-60 / 100 : ℝ), 38 / 100] := by rfl

@[simp, grind =]
lemma highPassFilterSystem_D :
    highPassFilterSystem.D = !![(57 / 100 : ℝ)] := by rfl

private lemma isControllable_filterAB :
    Matrix.IsControllable lowPassFilterSystem.A lowPassFilterSystem.B := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
  intro z
  rw [Fintype.card_fin, Matrix.mem_reachableSubmoduleUpTo_iff_exists_control]
  refine ⟨fun k _ ↦ if k = 0 then z 1 else z 0 - (94 / 100 : ℝ) * z 1, ?_⟩
  rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]
  ext i
  fin_cases i
  · simp [lowPassFilterSystem_A, lowPassFilterSystem_B, dotProduct]; ring
  · simp [lowPassFilterSystem_A, lowPassFilterSystem_B, dotProduct]

/-- Horizon `2` is a valid observability lag upper bound for `lowPassFilterSystem`. -/
theorem isLagUpperBound_lowPassFilterSystem :
    IsLagUpperBound lowPassFilterSystem.A lowPassFilterSystem.C 2 := by
  rw [isLagUpperBound_iff]
  refine ⟨by decide, ?_⟩
  suffices hrank :
      (observabilityBlockMat lowPassFilterSystem.A lowPassFilterSystem.C 2).rank =
        Fintype.card (Fin 2) by
    simpa using hrank
  rw [Matrix.rank_eq_card_iff_mulVec_injective, ← Matrix.coe_mulVecLin,
    ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h0 : ((lowPassFilterSystem.C * lowPassFilterSystem.A ^ 0) *ᵥ x) 0 = 0 := by
    have h := congrFun hx (0, 0)
    simpa [Matrix.mulVecLin_apply, observabilityBlockMat_mulVec_apply] using h
  have h1 : ((lowPassFilterSystem.C * lowPassFilterSystem.A ^ 1) *ᵥ x) 0 = 0 := by
    have h := congrFun hx (1, 0)
    simpa [Matrix.mulVecLin_apply, observabilityBlockMat_mulVec_apply] using h
  simp only [pow_zero, pow_one, lowPassFilterSystem_A, lowPassFilterSystem_C,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  norm_num at h0 h1
  ext j
  fin_cases j <;> simp <;> linarith

/-- `lowPassFilterSystem` is minimal (Kalman controllable and Kalman observable). -/
theorem isMinimal_lowPassFilterSystem : lowPassFilterSystem.IsMinimal :=
  (StateSpaceSystem.isMinimal_iff lowPassFilterSystem).mpr
    ⟨isControllable_filterAB, isObservable_of_isLagUpperBound isLagUpperBound_lowPassFilterSystem⟩

/-- The exact observability lag of `lowPassFilterSystem` is `2`. -/
theorem systemLag_lowPassFilterSystem :
    systemLag lowPassFilterSystem.A lowPassFilterSystem.C = 2 := by
  have hObs :=
    ((StateSpaceSystem.isMinimal_iff lowPassFilterSystem).mp isMinimal_lowPassFilterSystem).2
  have hle : systemLag lowPassFilterSystem.A lowPassFilterSystem.C ≤ 2 :=
    systemLag_le_of_isLagUpperBound isLagUpperBound_lowPassFilterSystem
  have hge : 1 ≤ systemLag lowPassFilterSystem.A lowPassFilterSystem.C :=
    pos_systemLag_of_isObservable hObs
  have hne1 : systemLag lowPassFilterSystem.A lowPassFilterSystem.C ≠ 1 := by
    intro h1
    have hlag1 := isLagUpperBound_systemLag hObs
    rw [h1] at hlag1
    have hrank_le :
        (observabilityBlockMat lowPassFilterSystem.A lowPassFilterSystem.C 1).rank ≤ 1 := by
      simpa using
        (observabilityBlockMat lowPassFilterSystem.A lowPassFilterSystem.C 1).rank_le_card_height
    rw [isLagUpperBound_iff] at hlag1
    omega
  omega

/-- Horizon `2` is a valid observability lag upper bound for `highPassFilterSystem`. -/
theorem isLagUpperBound_highPassFilterSystem :
    IsLagUpperBound highPassFilterSystem.A highPassFilterSystem.C 2 := by
  rw [isLagUpperBound_iff]
  refine ⟨by decide, ?_⟩
  suffices hrank :
      (observabilityBlockMat highPassFilterSystem.A highPassFilterSystem.C 2).rank =
        Fintype.card (Fin 2) by
    simpa using hrank
  rw [Matrix.rank_eq_card_iff_mulVec_injective, ← Matrix.coe_mulVecLin,
    ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h0 : ((highPassFilterSystem.C * highPassFilterSystem.A ^ 0) *ᵥ x) 0 = 0 := by
    have h := congrFun hx (0, 0)
    simpa [Matrix.mulVecLin_apply, observabilityBlockMat_mulVec_apply] using h
  have h1 : ((highPassFilterSystem.C * highPassFilterSystem.A ^ 1) *ᵥ x) 0 = 0 := by
    have h := congrFun hx (1, 0)
    simpa [Matrix.mulVecLin_apply, observabilityBlockMat_mulVec_apply] using h
  simp only [pow_zero, pow_one, highPassFilterSystem_A, highPassFilterSystem_C,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  norm_num at h0 h1
  ext j
  fin_cases j <;> simp <;> linarith

/-- `highPassFilterSystem` is minimal (Kalman controllable and Kalman observable). -/
theorem isMinimal_highPassFilterSystem : highPassFilterSystem.IsMinimal :=
  (StateSpaceSystem.isMinimal_iff highPassFilterSystem).mpr
    ⟨isControllable_filterAB, isObservable_of_isLagUpperBound isLagUpperBound_highPassFilterSystem⟩

/-- The exact observability lag of `highPassFilterSystem` is `2`. -/
theorem systemLag_highPassFilterSystem :
    systemLag highPassFilterSystem.A highPassFilterSystem.C = 2 := by
  have hObs :=
    ((StateSpaceSystem.isMinimal_iff highPassFilterSystem).mp isMinimal_highPassFilterSystem).2
  have hle : systemLag highPassFilterSystem.A highPassFilterSystem.C ≤ 2 :=
    systemLag_le_of_isLagUpperBound isLagUpperBound_highPassFilterSystem
  have hge : 1 ≤ systemLag highPassFilterSystem.A highPassFilterSystem.C :=
    pos_systemLag_of_isObservable hObs
  have hne1 : systemLag highPassFilterSystem.A highPassFilterSystem.C ≠ 1 := by
    intro h1
    have hlag1 := isLagUpperBound_systemLag hObs
    rw [h1] at hlag1
    have hrank_le :
        (observabilityBlockMat highPassFilterSystem.A highPassFilterSystem.C 1).rank ≤ 1 := by
      simpa using
        (observabilityBlockMat highPassFilterSystem.A highPassFilterSystem.C 1).rank_le_card_height
    rw [isLagUpperBound_iff] at hlag1
    omega
  omega

private def filterLyapunovP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(400 : ℝ), -90; -90, 60]

private lemma filterLyapunovP_def :
    filterLyapunovP = !![(400 : ℝ), -90; -90, 60] := rfl

private lemma posDef_filterLyapunovP : filterLyapunovP.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [filterLyapunovP_def]
  · have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i; fin_cases i <;> simp [h.1, h.2]
    have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hnz with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]
    have hexp : star x ⬝ᵥ (filterLyapunovP *ᵥ x) =
        400 * x 0 ^ 2 - 180 * x 0 * x 1 + 60 * x 1 ^ 2 := by
      simp [filterLyapunovP_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hexp]
    nlinarith [sq_nonneg (4 * x 0 - x 1)]

/-- `lowPassFilterSystem.A` is Schur stable, certified by an explicit positive-definite discrete
Lyapunov matrix `P ≻ 0` satisfying `P - Aᵀ P A ≻ 0`. -/
theorem exists_posDef_stein_lowPassFilterSystem :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosDef ∧
        (P - lowPassFilterSystem.Aᵀ * P * lowPassFilterSystem.A).PosDef := by
  refine ⟨filterLyapunovP, posDef_filterLyapunovP, ?_⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [filterLyapunovP_def, lowPassFilterSystem_A, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  · have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i; fin_cases i <;> simp [h.1, h.2]
    have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hnz with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]
    have hexp :
        star x ⬝ᵥ ((filterLyapunovP -
          lowPassFilterSystem.Aᵀ * filterLyapunovP * lowPassFilterSystem.A) *ᵥ x) =
        (3894 / 25 : ℝ) * x 0 ^ 2 + (219 / 25 : ℝ) * x 0 * x 1 + (411 / 25 : ℝ) * x 1 ^ 2 := by
      simp [filterLyapunovP_def, lowPassFilterSystem_A, Matrix.mul_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
      ring
    rw [hexp]
    nlinarith [sq_nonneg (x 0 + x 1)]

/-- `highPassFilterSystem.A` is Schur stable, certified by an explicit positive-definite discrete
Lyapunov matrix `P ≻ 0` satisfying `P - Aᵀ P A ≻ 0`. -/
theorem exists_posDef_stein_highPassFilterSystem :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosDef ∧
        (P - highPassFilterSystem.Aᵀ * P * highPassFilterSystem.A).PosDef :=
  exists_posDef_stein_lowPassFilterSystem

private lemma neg_maxGainLMI_lowPassFilterSystem_posSemidef :
    (-maxGainLMI lowPassFilterSystem filterLyapunovP (100 : ℝ≥0)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(maxGainLMI_isSymm posDef_filterLyapunovP.isHermitian _).neg, fun v ↦ ?_⟩
  rw [← Sum.elim_comp_inl_inr v]
  set x : Fin 2 → ℝ := v ∘ Sum.inl
  set u : Fin 1 → ℝ := v ∘ Sum.inr
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg,
    quadForm_maxGainLMI_eq, NNReal.coe_ofNat]
  have hexp :
      (lowPassFilterSystem.A *ᵥ x + lowPassFilterSystem.B *ᵥ u) ⬝ᵥ
        (filterLyapunovP *ᵥ (lowPassFilterSystem.A *ᵥ x + lowPassFilterSystem.B *ᵥ u)) -
        x ⬝ᵥ (filterLyapunovP *ᵥ x) +
        (lowPassFilterSystem.C *ᵥ x + lowPassFilterSystem.D *ᵥ u) ⬝ᵥ
          (lowPassFilterSystem.C *ᵥ x + lowPassFilterSystem.D *ᵥ u) -
        (100 : ℝ) ^ 2 * (u ⬝ᵥ u) =
      -(3894 / 25 : ℝ) * x 0 ^ 2 - (219 / 25 : ℝ) * x 0 * x 1 - (411 / 25 : ℝ) * x 1 ^ 2 +
        572 * x 0 * u 0 - 264 * x 1 * u 0 + 400 * u 0 ^ 2 +
        ((29 / 100 : ℝ) * x 0 + (7 / 100 : ℝ) * x 1 + (10 / 100 : ℝ) * u 0) ^ 2 -
        10000 * u 0 ^ 2 := by
    simp [filterLyapunovP_def, lowPassFilterSystem_A, lowPassFilterSystem_B, lowPassFilterSystem_C,
      lowPassFilterSystem_D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hexp]
  nlinarith [sq_nonneg (x 0 - 3 * u 0), sq_nonneg (x 1 + 12 * u 0),
    sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - u 0), sq_nonneg (x 1 - u 0), sq_nonneg (u 0)]

private lemma neg_maxGainLMI_highPassFilterSystem_posSemidef :
    (-maxGainLMI highPassFilterSystem filterLyapunovP (100 : ℝ≥0)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(maxGainLMI_isSymm posDef_filterLyapunovP.isHermitian _).neg, fun v ↦ ?_⟩
  rw [← Sum.elim_comp_inl_inr v]
  set x : Fin 2 → ℝ := v ∘ Sum.inl
  set u : Fin 1 → ℝ := v ∘ Sum.inr
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg,
    quadForm_maxGainLMI_eq, NNReal.coe_ofNat]
  have hexp :
      (highPassFilterSystem.A *ᵥ x + highPassFilterSystem.B *ᵥ u) ⬝ᵥ
        (filterLyapunovP *ᵥ (highPassFilterSystem.A *ᵥ x + highPassFilterSystem.B *ᵥ u)) -
        x ⬝ᵥ (filterLyapunovP *ᵥ x) +
        (highPassFilterSystem.C *ᵥ x + highPassFilterSystem.D *ᵥ u) ⬝ᵥ
          (highPassFilterSystem.C *ᵥ x + highPassFilterSystem.D *ᵥ u) -
        (100 : ℝ) ^ 2 * (u ⬝ᵥ u) =
      -(3894 / 25 : ℝ) * x 0 ^ 2 - (219 / 25 : ℝ) * x 0 * x 1 - (411 / 25 : ℝ) * x 1 ^ 2 +
        572 * x 0 * u 0 - 264 * x 1 * u 0 + 400 * u 0 ^ 2 +
        ((-60 / 100 : ℝ) * x 0 + (38 / 100 : ℝ) * x 1 + (57 / 100 : ℝ) * u 0) ^ 2 -
        10000 * u 0 ^ 2 := by
    simp [filterLyapunovP_def, highPassFilterSystem_A, highPassFilterSystem_B,
      highPassFilterSystem_C, highPassFilterSystem_D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hexp]
  nlinarith [sq_nonneg (x 0 - 3 * u 0), sq_nonneg (x 1 + 12 * u 0),
    sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + u 0), sq_nonneg (x 1 - u 0), sq_nonneg (u 0)]

/-- The truncated maximum gains of `lowPassFilterSystem` remain uniformly bounded (`< ⊤`). -/
theorem iSup_maxGain_truncL2Op_lowPassFilterSystem_lt_top :
    (⨆ τ : ℕ, maxGain (truncL2Op lowPassFilterSystem (τ + 1))) < ⊤ := by
  rw [iSup_maxGain_truncL2Op_eq lowPassFilterSystem isMinimal_lowPassFilterSystem]
  exact lt_of_le_of_lt
    (iInf₂_le (f := fun (γ : ℝ≥0)
      (_ : ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        P.PosSemidef ∧ (-maxGainLMI lowPassFilterSystem P γ).PosSemidef) ↦ (γ : ℝ≥0∞))
      (100 : ℝ≥0)
      ⟨filterLyapunovP, posDef_filterLyapunovP.posSemidef,
        neg_maxGainLMI_lowPassFilterSystem_posSemidef⟩)
    ENNReal.coe_lt_top

/-- The infinite-horizon $\ell_2$ operator of `lowPassFilterSystem` has finite maximum gain. -/
theorem maxGain_l2Op_lowPassFilterSystem_lt_top :
    maxGain (l2Op lowPassFilterSystem) < ⊤ := by
  rw [maxGain_l2Op_eq lowPassFilterSystem isMinimal_lowPassFilterSystem]
  exact lt_of_le_of_lt
    (iInf₂_le (f := fun (γ : ℝ≥0)
      (_ : ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        P.IsSymm ∧ (-maxGainLMI lowPassFilterSystem P γ).PosSemidef) ↦ (γ : ℝ≥0∞))
      (100 : ℝ≥0)
      ⟨filterLyapunovP, posDef_filterLyapunovP.isHermitian,
        neg_maxGainLMI_lowPassFilterSystem_posSemidef⟩)
    ENNReal.coe_lt_top

/-- The truncated SRG limit of `lowPassFilterSystem` is bounded (excludes `OnePoint.infty`). -/
theorem infty_notMem_setLimit_linearSRG_lowPassFilterSystem :
    OnePoint.infty ∉ setLimit (fun τ ↦ linearSRG (truncL2Op lowPassFilterSystem (τ + 1))) := by
  rw [setLimit_linearSRG_truncL2Op lowPassFilterSystem, mem_iInter]
  intro hall
  have h0 := hall 0
  rw [infty_mem_srgAnnulus_iff] at h0
  simp_rw [← truncL2Op_shiftOutput lowPassFilterSystem _ 0] at h0
  have hshift0 : lowPassFilterSystem.shiftOutput 0 = lowPassFilterSystem := by
    ext <;> simp
  rw [hshift0] at h0
  exact iSup_maxGain_truncL2Op_lowPassFilterSystem_lt_top.ne h0

/-- The $\ell_2$ SRG closure of `lowPassFilterSystem` is bounded (excludes `OnePoint.infty`). -/
theorem infty_notMem_closure_linearSRG_l2Op_lowPassFilterSystem :
    OnePoint.infty ∉ closure (linearSRG (l2Op lowPassFilterSystem)) := by
  rw [closure_linearSRG_l2Op lowPassFilterSystem, mem_iInter]
  intro hall
  have h0 := hall 0
  rw [infty_mem_srgAnnulus_iff, ← l2Op_shiftOutput lowPassFilterSystem 0] at h0
  have hshift0 : lowPassFilterSystem.shiftOutput 0 = lowPassFilterSystem := by
    ext <;> simp
  rw [hshift0] at h0
  exact maxGain_l2Op_lowPassFilterSystem_lt_top.ne h0

/-- The truncated maximum gains of `highPassFilterSystem` remain uniformly bounded (`< ⊤`). -/
theorem iSup_maxGain_truncL2Op_highPassFilterSystem_lt_top :
    (⨆ τ : ℕ, maxGain (truncL2Op highPassFilterSystem (τ + 1))) < ⊤ := by
  rw [iSup_maxGain_truncL2Op_eq highPassFilterSystem isMinimal_highPassFilterSystem]
  exact lt_of_le_of_lt
    (iInf₂_le (f := fun (γ : ℝ≥0)
      (_ : ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        P.PosSemidef ∧ (-maxGainLMI highPassFilterSystem P γ).PosSemidef) ↦ (γ : ℝ≥0∞))
      (100 : ℝ≥0)
      ⟨filterLyapunovP, posDef_filterLyapunovP.posSemidef,
        neg_maxGainLMI_highPassFilterSystem_posSemidef⟩)
    ENNReal.coe_lt_top

/-- The infinite-horizon $\ell_2$ operator of `highPassFilterSystem` has finite maximum gain. -/
theorem maxGain_l2Op_highPassFilterSystem_lt_top :
    maxGain (l2Op highPassFilterSystem) < ⊤ := by
  rw [maxGain_l2Op_eq highPassFilterSystem isMinimal_highPassFilterSystem]
  exact lt_of_le_of_lt
    (iInf₂_le (f := fun (γ : ℝ≥0)
      (_ : ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        P.IsSymm ∧ (-maxGainLMI highPassFilterSystem P γ).PosSemidef) ↦ (γ : ℝ≥0∞))
      (100 : ℝ≥0)
      ⟨filterLyapunovP, posDef_filterLyapunovP.isHermitian,
        neg_maxGainLMI_highPassFilterSystem_posSemidef⟩)
    ENNReal.coe_lt_top

/-- The truncated SRG limit of `highPassFilterSystem` is bounded (excludes `OnePoint.infty`). -/
theorem infty_notMem_setLimit_linearSRG_highPassFilterSystem :
    OnePoint.infty ∉ setLimit (fun τ ↦ linearSRG (truncL2Op highPassFilterSystem (τ + 1))) := by
  rw [setLimit_linearSRG_truncL2Op highPassFilterSystem, mem_iInter]
  intro hall
  have h0 := hall 0
  rw [infty_mem_srgAnnulus_iff] at h0
  simp_rw [← truncL2Op_shiftOutput highPassFilterSystem _ 0] at h0
  have hshift0 : highPassFilterSystem.shiftOutput 0 = highPassFilterSystem := by
    ext <;> simp
  rw [hshift0] at h0
  exact iSup_maxGain_truncL2Op_highPassFilterSystem_lt_top.ne h0

/-- The $\ell_2$ SRG closure of `highPassFilterSystem` is bounded (excludes `OnePoint.infty`). -/
theorem infty_notMem_closure_linearSRG_l2Op_highPassFilterSystem :
    OnePoint.infty ∉ closure (linearSRG (l2Op highPassFilterSystem)) := by
  rw [closure_linearSRG_l2Op highPassFilterSystem, mem_iInter]
  intro hall
  have h0 := hall 0
  rw [infty_mem_srgAnnulus_iff, ← l2Op_shiftOutput highPassFilterSystem 0] at h0
  have hshift0 : highPassFilterSystem.shiftOutput 0 = highPassFilterSystem := by
    ext <;> simp
  rw [hshift0] at h0
  exact maxGain_l2Op_highPassFilterSystem_lt_top.ne h0

end Filters

end Papers.arxiv_2603_05239
