module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aashutosh Sharma, Andreas Bartel, Manuel
   Schaller, "Goal-Oriented Time Adaptivity for Linear Port-Hamiltonian Differential-Algebraic
   Equations of Index 1", arXiv:2605.14082, https://arxiv.org/abs/2605.14082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14082.Defs
public import Papers.arxiv_2605_14082.ContinuousSystem
public import Papers.arxiv_2605_14082.ContinuousAdjoint
public import Papers.arxiv_2605_14082.DiscretePrimal
public import Papers.arxiv_2605_14082.DiscreteAdjoint
public import Papers.arxiv_2605_14082.DWRAnalysis
public import Papers.arxiv_2605_14082.DWREstimator
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section 6.1 Academic Benchmark and Joint Non-Vacuity Witnesses

This module formalizes the linear index-1 port-Hamiltonian DAE academic benchmark from
Section 6.1 (`eq:academic-example`) of Sharma, Bartel, and Schaller (`arXiv:2605.14082`),
verifies that its Schur-complement reduced system satisfies all standing, coercivity (`α > 0`),
and Hurwitz stability hypotheses jointly across Sections 2–5, and provides the primal dG(0)
witness `discreteAdjointSource_last_ne_zero_witness` for Erratum 3.

## Main definitions
* `academicSys`: the `3`-state, `1`-input, rank-`2` linear pH-DAE (`eq:academic-example`).
* `academicKS`: canonical kernel-splitting pair `(V, W)` for `academicSys`.
* `academicInput`, `academicX₀`, `academicGrid`: the piecewise-sinusoidal input, initial
  condition, and uniform temporal grid on `[0, 1]`.

## Main results
* `academicKS_E₁₁`, `academicKS_S`, `academicKS_symPart_S`, `academicKS_B_red`: exact
  closed-form Schur-complement matrices (`E₁₁ = I₂`, `S = !![21/2, -1; 1, 1/2]`).
* `academicKS_alpha_pos` and `academicKS_hurwitz`: strict coercivity (`α ≥ 1/2 > 0`) and
  Hurwitz stability of `-(E₁₁⁻¹ S)`.
* `academicInput_memLp`: `L²(0, 1)` integrability of `academicInput`.
* `academic_joint_witness`: joint non-vacuity witness instantiating the main continuous,
  discrete primal/adjoint, end-to-end DWR (`theorem_dwr_error_rep_of_sol`,
  `cubic_remainder_bound`), Dörfler-marking, and Block-Jacobi theorems simultaneously on
  `academicSys` with `academicInput`.
* `discreteAdjointSource_last_ne_zero_witness`: Erratum 3 witness exhibiting a primal dG(0)
  solution with `discreteAdjointSource` nonzero at the terminal interval.
-/

namespace Papers.arxiv_2605_14082

open Matrix MeasureTheory
open scoped InnerProductSpace BigOperators

public section

/-- Descriptor mass matrix `E = diag(1, 1, 0)` of the Section 6.1 academic benchmark. -/
def academicE : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 0]

/-- Skew-symmetric interconnection matrix `J` of the Section 6.1 academic benchmark. -/
def academicJ : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, -1; -1, 0, 0; 1, 0, 0]

/-- Dissipation matrix `R = diag(1/2, 1/2, 1/10)` of the Section 6.1 academic benchmark. -/
noncomputable def academicR : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 0, 0; 0, 1 / 2, 0; 0, 0, 1 / 10]

/-- Input matrix `B = (1, 0, 0)ᵀ` of the Section 6.1 academic benchmark. -/
def academicB : Matrix (Fin 3) (Fin 1) ℝ :=
  !![1; 0; 0]

/-- Differential-subspace basis `V ∈ ℝ^{3 × 2}` for `academicE`. -/
def academicV : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; 0, 1; 0, 0]

/-- Kernel-subspace basis `W ∈ ℝ^{3 × 1}` for `academicE`. -/
def academicW : Matrix (Fin 3) (Fin 1) ℝ :=
  !![0; 0; 1]

theorem academicE_def : academicE = !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by rfl
theorem academicJ_def : academicJ = !![0, 1, -1; -1, 0, 0; 1, 0, 0] := by rfl
theorem academicR_def : academicR = !![1 / 2, 0, 0; 0, 1 / 2, 0; 0, 0, 1 / 10] := by rfl
theorem academicB_def : academicB = !![1; 0; 0] := by rfl
theorem academicV_def : academicV = !![1, 0; 0, 1; 0, 0] := by rfl
theorem academicW_def : academicW = !![0; 0; 1] := by rfl

private lemma academicE_rank : academicE.rank = 2 := by
  have hker : LinearMap.ker academicE.mulVecLin =
      Submodule.span ℝ {(fun i : Fin 3 => if i = 2 then (1 : ℝ) else 0)} := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨x 2, ?_⟩
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      simp [academicE_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
      ext i
      fin_cases i <;> simp [h0, h1]
    · rintro ⟨c, rfl⟩
      ext i
      fin_cases i <;> simp [academicE_def, Matrix.mulVec, dotProduct]
  have hne : (fun i : Fin 3 => if i = 2 then (1 : ℝ) else 0) ≠ 0 := by
    intro h0
    have := congrFun h0 2
    norm_num at this
  have hfin_ker : Module.finrank ℝ (LinearMap.ker academicE.mulVecLin) = 1 := by
    rw [hker, finrank_span_singleton hne]
  have hrt := LinearMap.finrank_range_add_finrank_ker academicE.mulVecLin
  have hfin_dom : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  change Module.finrank ℝ (LinearMap.range academicE.mulVecLin) = 2
  omega

private lemma academicE_posSemidef : (academicEᵀ * (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
  rw [Matrix.mul_one, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [academicE_def]
  · simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, academicE_def]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma academicR_posSemidef : academicR.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [academicR_def]
  · simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, academicR_def]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- The Section 6.1 academic benchmark pH-DAE (`n = 3, m = 1, r = 2`, Eq. (53)). -/
noncomputable def academicSys : LinearPHDAE 3 1 2 where
  E := academicE
  J := academicJ
  R := academicR
  Q := 1
  B := academicB
  rank_E := academicE_rank
  hr_lt := by decide
  isUnit_Q := isUnit_one
  posSemidef_EQ := academicE_posSemidef
  skew_J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [academicJ_def]
  posSemidef_R := academicR_posSemidef

@[simp] theorem academicSys_E : academicSys.E = academicE := by rfl
@[simp] theorem academicSys_J : academicSys.J = academicJ := by rfl
@[simp] theorem academicSys_R : academicSys.R = academicR := by rfl
@[simp] theorem academicSys_Q : academicSys.Q = 1 := by rfl
@[simp] theorem academicSys_B : academicSys.B = academicB := by rfl

/-- Canonical kernel-splitting pair `(academicV, academicW)` for `academicSys`. -/
noncomputable def academicKS : KernelSplitting academicSys where
  V := academicV
  W := academicW
  EW_zero := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [academicE_def, academicW_def, Matrix.mul_apply, Fin.sum_univ_three]
  VW_inj := fun v₁ v₂ h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [academicV_def, academicW_def, dotProduct, Fin.sum_univ_two] at h0 h1 h2
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;> simp [h0, h1]
    · ext i; fin_cases i; simp [h2]
  isUnit_A₂₂ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hA22 : academicWᵀ * academicSys.Qᵀ * (academicSys.J - academicSys.R) * academicSys.Q *
        academicW = !![-(1 / 10 : ℝ)] := by
      ext i j
      fin_cases i; fin_cases j
      simp [academicW_def, academicJ_def, academicR_def, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hA22, Matrix.det_fin_one]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, isUnit_iff_ne_zero]
    norm_num

@[simp] theorem academicKS_V : academicKS.V = academicV := by rfl
@[simp] theorem academicKS_W : academicKS.W = academicW := by rfl

/-- Exact reduced mass matrix `E₁₁ = I₂` for the Section 6.1 benchmark. -/
theorem academicKS_E₁₁ : academicKS.E₁₁ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [KernelSplitting.E₁₁_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [academicV_def, academicE_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Exact `A₂₂` block `(-1/10)` for the Section 6.1 benchmark. -/
theorem academicKS_A₂₂ : academicKS.A₂₂ = !![-(1 / 10 : ℝ)] := by
  rw [KernelSplitting.A₂₂_def]
  ext i j
  fin_cases i; fin_cases j
  simp [academicW_def, academicJ_def, academicR_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Exact inverse `A₂₂⁻¹ = (-10)` for the Section 6.1 benchmark. -/
theorem academicKS_A₂₂_inv : academicKS.A₂₂⁻¹ = !![-(10 : ℝ)] := by
  have hunit : IsUnit academicKS.A₂₂ := by
    rw [KernelSplitting.A₂₂_def]
    exact academicKS.isUnit_A₂₂
  have hdet : IsUnit academicKS.A₂₂.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : academicKS.A₂₂ * !![-(10 : ℝ)] = 1 := by
    rw [academicKS_A₂₂]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  calc academicKS.A₂₂⁻¹ = academicKS.A₂₂⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = academicKS.A₂₂⁻¹ * (academicKS.A₂₂ * !![-(10 : ℝ)]) := by rw [hmul]
    _ = (academicKS.A₂₂⁻¹ * academicKS.A₂₂) * !![-(10 : ℝ)] := (Matrix.mul_assoc _ _ _).symm
    _ = !![-(10 : ℝ)] := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Exact Schur complement `S = !![21/2, -1; 1, 1/2]` for the Section 6.1 benchmark. -/
theorem academicKS_S : academicKS.S = !![21 / 2, -1; 1, 1 / 2] := by
  rw [KernelSplitting.S_def, academicKS_A₂₂_inv, KernelSplitting.A₁₁_def,
    KernelSplitting.A₁₂_def, KernelSplitting.A₂₁_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [academicV_def, academicW_def, academicJ_def, academicR_def, Matrix.mul_apply,
      Fin.sum_univ_three]
  norm_num

/-- Exact symmetric part `S̃ = diag(21/2, 1/2)` for the Section 6.1 benchmark. -/
theorem academicKS_symPart_S : symPart academicKS.S = !![21 / 2, 0; 0, 1 / 2] := by
  rw [symPart_def, academicKS_S]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Exact reduced input matrix `B_red = (1, 0)ᵀ` for the Section 6.1 benchmark. -/
theorem academicKS_B_red : academicKS.B_red = !![1; 0] := by
  rw [KernelSplitting.B_red_def, academicKS_A₂₂_inv, KernelSplitting.B₁_def,
    KernelSplitting.B₂_def, KernelSplitting.A₁₂_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [academicV_def, academicW_def, academicB_def, academicJ_def, academicR_def,
      Matrix.mul_apply, Fin.sum_univ_three]

/-- Strict coercivity of the Section 6.1 benchmark: `α = λ_min(S̃) ≥ 1/2 > 0`. -/
theorem academicKS_alpha_ge : (1 / 2 : ℝ) ≤ academicKS.toReduced.alpha := by
  refine academicKS.toReduced.le_alpha (by decide) fun v => ?_
  rw [← inner_matApply_symPart, KernelSplitting.toReduced_S, academicKS_symPart_S,
    real_inner_comm, inner_matApply_eq_dotProduct, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  change (1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) ≤
    v 0 * (21 / 2 * v 0 + 0 * v 1) + v 1 * (0 * v 0 + 1 / 2 * v 1)
  nlinarith [sq_nonneg (v 0)]

theorem academicKS_alpha_pos : 0 < academicKS.toReduced.alpha :=
  lt_of_lt_of_le (by norm_num) academicKS_alpha_ge

/-- Hurwitz stability of the Section 6.1 reduced ODE matrix `A = -(E₁₁⁻¹ S)`:
`trace(A) = -11 < 0` and `det(A) = 25/4 > 0`. -/
theorem academicKS_hurwitz : academicKS.toReduced.reducedMatrix.IsHurwitzStable := by
  have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := by
    have hdet : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
    calc (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * 1 :=
          (Matrix.mul_one _).symm
      _ = 1 := Matrix.nonsing_inv_mul 1 hdet
  have hA : academicKS.toReduced.reducedMatrix = !![-(21 / 2 : ℝ), 1; -1, -(1 / 2 : ℝ)] := by
    rw [ReducedPHSystem.reducedMatrix_def, KernelSplitting.toReduced_E₁₁,
      KernelSplitting.toReduced_S, academicKS_E₁₁, academicKS_S, h1inv, Matrix.one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hA, Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  norm_num

/-- Piecewise-sinusoidal input `u(t) = sin(2πt)` for `t < 1/2` and `0` for `t ≥ 1/2`
from Eq. (53) (`eq:academic-example`). -/
noncomputable def academicInput (t : ℝ) : StateVec 1 :=
  WithLp.toLp 2 fun _ => if t < 1 / 2 then Real.sin (2 * Real.pi * t) else 0

theorem academicInput_def (t : ℝ) :
    academicInput t = WithLp.toLp 2 fun _ =>
      if t < 1 / 2 then Real.sin (2 * Real.pi * t) else 0 := by rfl

/-- The piecewise-sinusoidal input `academicInput` from Section 6.1 (`eq:academic-example`)
lies in `L²(0, 1; ℝ)`. -/
theorem academicInput_memLp : MemLp academicInput 2 (volume.restrict (Set.Ioc 0 1)) := by
  let e0 : StateVec 1 := EuclideanSpace.single 0 (1 : ℝ)
  let f : ℝ → StateVec 1 := fun t => Real.sin (2 * Real.pi * t) • e0
  have hf_cont : Continuous f :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul continuous_const
  have heq : academicInput = Set.indicator (Set.Iio (1 / 2 : ℝ)) f := by
    ext t i; fin_cases i
    simp only [academicInput_def, PiLp.toLp_apply, Set.indicator_apply, Set.mem_Iio, f, e0]
    split_ifs <;> simp
  have hmeas : AEStronglyMeasurable academicInput (volume.restrict (Set.Ioc 0 1)) := by
    rw [heq]; exact hf_cont.aestronglyMeasurable.indicator measurableSet_Iio
  refine MemLp.of_bound hmeas 1 (Filter.Eventually.of_forall fun t => ?_)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [academicInput_def, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  split_ifs
  · exact Real.abs_sin_le_one _
  · norm_num

/-- Reduced initial condition `x₁(0) = (1, 0)ᵀ` corresponding to `x(0) = (1, 0, 0)ᵀ`
in Section 6.1. -/
noncomputable def academicX₀ : StateVec 2 :=
  WithLp.toLp 2 ![1, 0]

/-- Uniform 2-interval temporal grid `0 < 1/2 < 1` on `[0, 1]`. -/
noncomputable def academicGrid : TimeGrid 2 1 where
  nodes := ![0, 1 / 2, 1]
  node_zero := by simp
  node_last := by simp
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    norm_num

@[simp]
theorem academicGrid_step (i : Fin 2) : academicGrid.step i = 1 / 2 := by
  rw [TimeGrid.step_def]
  fin_cases i <;> simp [academicGrid]
  norm_num

/-- **Joint non-vacuity witness** on the Section 6.1 academic benchmark:
all major continuous, discrete primal/adjoint, end-to-end DWR (`theorem_dwr_error_rep_of_sol`,
`cubic_remainder_bound`), Dörfler-marking, and Block-Jacobi theorems of the paper hold jointly
on the non-degenerate 3-state rank-2 index-1 pH-DAE `academicSys` with `α ≥ 1/2 > 0`,
Hurwitz-stable `-(E₁₁⁻¹ S)`, piecewise-sinusoidal input `academicInput`, uniform grid
`academicGrid`, and initial datum `x₁(0) = (1, 0)ᵀ`. -/
theorem academic_joint_witness :
    let red := academicKS.toReduced
    let u := academicInput
    let F : ℝ → StateVec 2 := fun t => matApply academicKS.B_red (u t)
    (red.IsWeakSol 1 academicX₀ F (red.varConstSol academicX₀ F)
      (red.varConstDeriv academicX₀ F)) ∧
    (∃ c : ℝ, 0 ≤ c ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖red.varConstSol academicX₀ F t‖ ^ 2 +
            ∫ s in (0 : ℝ)..1, ‖red.varConstSol academicX₀ F s‖ ^ 2 ≤
          c * ((∫ s in (0 : ℝ)..1, ‖F s‖ ^ 2) + energyNormSq red.E₁₁ academicX₀)) ∧
    (∃! xk : DiscreteSpace 2 2, IsPrimalDG0Sol red academicGrid academicX₀ F xk) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (x₁ x₁' : ℝ → StateVec 2), IsH1On 0 1 x₁ x₁' →
        (∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
          matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t) = F t) →
        ∀ (xk : DiscreteSpace 2 2), IsPrimalDG0Sol red academicGrid (x₁ 0) F xk →
          Real.sqrt (∫ t in (0 : ℝ)..1, ‖discreteEval academicGrid xk t - x₁ t‖ ^ 2) ≤
            C * academicGrid.maxStep * Real.sqrt (∫ t in (0 : ℝ)..1, ‖x₁' t‖ ^ 2)) ∧
    (∃ (hx₁_h1 : IsH1On 0 1 (red.varConstSol academicX₀ F) (red.varConstDeriv academicX₀ F))
      (z : BrokenH1 academicGrid 2) (xk zk : DiscreteSpace 2 2) (C : ℝ),
      IsStrongAdjointSol academicKS academicGrid (by decide) u
        (red.varConstSol academicX₀ F) z ∧
      IsPrimalDG0Sol red academicGrid academicX₀ F xk ∧
      IsDiscreteAdjointSol red academicGrid
        (discreteAdjointSource academicKS academicGrid academicX₀ u xk) zk ∧
      primalDiscreteNormSq academicGrid (by decide) xk ≤
        (1 / min red.alpha red.lambdaMinE) *
          ((1 / red.alpha) * (∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2) +
            energyNormSq red.E₁₁ academicX₀) ∧
      adjointDiscreteNormSq academicGrid (by decide) zk ≤
        (1 / min (red.alpha / 2) red.lambdaMinE) * (1 / red.alpha) *
          ∑ i : Fin 2, ‖discreteAdjointSource academicKS academicGrid academicX₀ u xk i‖ ^ 2 /
            academicGrid.step i ∧
      0 ≤ C ∧
      ∀ φk ψk : DiscreteSpace 2 2,
        let e := (BrokenH1.ofH1 academicGrid hx₁_h1).sub (BrokenH1.ofDiscrete academicGrid xk)
        academicKS.reducedQoI academicGrid u (red.varConstSol academicX₀ F) -
          brokenReducedQoI academicKS academicGrid academicX₀ u
            (BrokenH1.ofDiscrete academicGrid xk) =
          (1 / 2 : ℝ) * primalResidual red academicGrid academicX₀ F xk
            (z.sub (BrokenH1.ofDiscrete academicGrid φk)) +
          (1 / 2 : ℝ) * dualResidual academicKS academicGrid academicX₀ u xk zk
            ((BrokenH1.ofH1 academicGrid hx₁_h1).sub (BrokenH1.ofDiscrete academicGrid ψk)) +
          (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
            d3BrokenQoI academicKS academicGrid u
              ((BrokenH1.ofDiscrete academicGrid xk).add (e.smul s)) e * (s * (s - 1)) ∧
        |(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
            d3BrokenQoI academicKS academicGrid u
              ((BrokenH1.ofDiscrete academicGrid xk).add (e.smul s)) e * (s * (s - 1))| ≤
          C * (Real.sqrt (∫ t in (0 : ℝ)..1, ‖u t‖ ^ 2) +
            brokenNorm academicGrid (BrokenH1.ofDiscrete academicGrid xk) +
            brokenNorm academicGrid e) * (brokenNorm academicGrid e) ^ 3) ∧
    (∀ (v : StateVec 2), v ≠ 0 →
      energyNorm red.E₁₁ (matApply (gammaMat red (1 / 2)) v) < energyNorm red.E₁₁ v) ∧
    (∀ (xk zk : DiscreteSpace 2 2),
      let η : Fin 2 → ℝ := localIndicator red academicGrid academicX₀ F xk zk
      ∃ M : Finset (Fin 2), IsMinimalDoerflerL1 (1 / 2) η M) := by
  intro red u F
  have hu_lp : MemLp u 2 (volume.restrict (Set.Ioc 0 1)) := academicInput_memLp
  let L := academicKS.B_red.toEuclideanLin.toContinuousLinearMap
  have hF_eq : F = L ∘ u := by
    ext t i; dsimp only [F, Function.comp_apply]; rw [matApply_def]; rfl
  have hF_lp : MemLp F 2 (volume.restrict (Set.Ioc 0 1)) := by
    rw [hF_eq]; exact L.comp_memLp' hu_lp
  have hHur : (-(red.E₁₁⁻¹ * red.S)).IsHurwitzStable := by
    simpa only [ReducedPHSystem.reducedMatrix_def] using academicKS_hurwitz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact red.varConstSol_isWeakSol (by norm_num) academicX₀ hF_lp
  · obtain ⟨c, hc, hstab⟩ :=
      red.prop_existence_stability_uniform_of_hurwitz (by decide) academicKS_hurwitz
    exact ⟨c, hc, fun t ht => hstab 1 (by norm_num) academicX₀ F hF_lp t ht⟩
  · exact existsUnique_primalDG0Sol red academicGrid academicX₀ F
  · obtain ⟨C, hC, herr⟩ := lemma_apriori_error_uniform_of_hurwitz (by decide) red hHur
    exact ⟨C, hC, fun x₁ x₁' hx₁ hode xk hxk => herr (by norm_num) academicGrid hx₁ hode xk hxk⟩
  · have hsol := red.varConstSol_isWeakSol (by norm_num) academicX₀ hF_lp
    have hx₁_h1 : IsH1On 0 1 (red.varConstSol academicX₀ F) (red.varConstDeriv academicX₀ F) :=
      (ReducedPHSystem.isWeakSol_iff.mp hsol).1
    obtain ⟨⟨z, hz⟩, _⟩ := existsUnique_strongAdjointSol academicKS academicGrid (by decide) hu_lp
      (hx₁_h1.memLp (by norm_num))
    obtain ⟨xk, hxk, _⟩ := existsUnique_primalDG0Sol red academicGrid academicX₀ F
    obtain ⟨zk, hzk, _⟩ := existsUnique_discreteAdjointSol red academicGrid
      (discreteAdjointSource academicKS academicGrid academicX₀ u xk)
    obtain ⟨C, hC, hrem⟩ := cubic_remainder_bound academicKS
    refine ⟨hx₁_h1, z, xk, zk, C, hz, hxk, hzk,
      lemma_primal_stability_uniform_of_alpha_pos (by decide) (by decide) academicKS_alpha_pos
        academicGrid academicX₀ hF_lp xk hxk,
      lemma_adjoint_stability_uniform_of_alpha_pos (by decide) (by decide) red academicKS_alpha_pos
        academicGrid _ zk hzk, hC, fun φk ψk => ⟨?_, ?_⟩⟩
    · exact theorem_dwr_error_rep_of_sol academicKS academicGrid (by decide) academicX₀ hu_lp hF_lp
        hsol hz hxk hzk φk ψk
    · exact hrem academicGrid hu_lp xk _
  · intro v hv
    exact prop_contraction red academicKS_alpha_pos (by norm_num) hv
  · intro xk zk
    exact exists_isMinimalDoerflerL1 (by norm_num) _

/-- **Erratum 3 primal-solution witness (`def:adjoint-scheme`, `eq:discrete-source`)**:
exhibits a non-degenerate `1`-interval pH-DAE (`n = 2, m = 1, r = 1`, `E = diag(1, 0)`,
`R = I₂`), `u ≡ 0 ∈ L²(0, 1)`, `x₁₀ = e₀`, and its exact primal dG(0) solution
`x_k^0 = (1/2) • e₀` for which `discreteAdjointSource ks G x₁₀ u xk ⟨0, _⟩ = (-3/8) • e₀ ≠ 0`.
Combined with `adjoint_scheme_literal_inconsistent`, this rules out setting `z_k^{N-1} = 0`
simultaneously with the terminal backward step equation on genuine primal dG(0) solutions. -/
theorem discreteAdjointSource_last_ne_zero_witness :
    ∃ (sys : LinearPHDAE 2 1 1) (ks : KernelSplitting sys) (G : TimeGrid 1 1)
      (hN : 0 < 1) (x₁₀ : StateVec 1) (u : ℝ → StateVec 1) (xk : DiscreteSpace 1 1),
      MemLp u 2 (volume.restrict (Set.Ioc 0 1)) ∧
      IsPrimalDG0Sol ks.toReduced G x₁₀ (fun t => matApply ks.B_red (u t)) xk ∧
      discreteAdjointSource ks G x₁₀ u xk ⟨1 - 1, Nat.sub_lt hN Nat.one_pos⟩ ≠ 0 ∧
      (∀ zk : DiscreteSpace 1 1,
        zk ⟨1 - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 →
        matApply (ks.toReduced.E₁₁ +
            G.step ⟨1 - 1, Nat.sub_lt hN Nat.one_pos⟩ • ks.toReduced.Sᵀ)
          (zk ⟨1 - 1, Nat.sub_lt hN Nat.one_pos⟩) =
          matApply ks.toReduced.E₁₁ (0 : StateVec 1) +
            discreteAdjointSource ks G x₁₀ u xk ⟨1 - 1, Nat.sub_lt hN Nat.one_pos⟩ → False) := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  have hE_rank : E.rank = 1 := by
    have hrange : LinearMap.range E.mulVecLin = Submodule.span ℝ {![(1 : ℝ), 0]} := by
      refine le_antisymm (fun _ ⟨v, hv⟩ => ?_) (by
        rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨![1, 0], by ext i; fin_cases i <;> simp [E, Matrix.mulVec, dotProduct]⟩)
      rw [← hv, Submodule.mem_span_singleton]
      exact ⟨v 0, by ext i; fin_cases i <;> simp [E, Matrix.mulVec, dotProduct]⟩
    rw [Matrix.rank, hrange, finrank_span_singleton]
    intro h0; have := congrFun h0 0; simp at this
  have hEQ_psd : (Eᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [Matrix.mul_one, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [E], fun v => ?_⟩
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.transpose_apply,
      E, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero,
      one_mul]
    exact mul_self_nonneg (v 0)
  have hR_psd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨Matrix.isHermitian_one, fun v => ?_⟩
    simp only [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  let sys : LinearPHDAE 2 1 1 :=
    { E := E, J := 0, R := 1, Q := 1, B := 0, rank_E := hE_rank, hr_lt := by omega
      isUnit_Q := isUnit_one, posSemidef_EQ := hEQ_psd, skew_J := by simp, posSemidef_R := hR_psd }
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let ks : KernelSplitting sys :=
    { V := V, W := W
      EW_zero := by ext i j; fin_cases i <;> fin_cases j <;> simp [sys, E, W, Matrix.mul_apply]
      VW_inj := fun v₁ v₂ h =>
        ⟨funext fun i => by fin_cases i; simpa [V, W, dotProduct] using congrFun h 0,
         funext fun i => by fin_cases i; simpa [V, W, dotProduct] using congrFun h 1⟩
      isUnit_A₂₂ := by
        rw [show Wᵀ * sys.Qᵀ * (sys.J - sys.R) * sys.Q * W = -(1 : Matrix (Fin 1) (Fin 1) ℝ) by
          ext i j; fin_cases i; fin_cases j; simp [sys, W, Matrix.mul_apply, Fin.sum_univ_two]]
        exact isUnit_one.neg }
  let G : TimeGrid 1 1 :=
    { nodes := ![0, 1], node_zero := rfl, node_last := rfl
      strictMono := Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; norm_num }
  let e0 : StateVec 1 := EuclideanSpace.single 0 (1 : ℝ)
  let u : ℝ → StateVec 1 := fun _ => 0
  let xk : DiscreteSpace 1 1 := fun _ => (1 / 2 : ℝ) • e0
  have hE11 : ks.E₁₁ = 1 := by
    rw [ks.E₁₁_def]; ext i j; fin_cases i; fin_cases j
    simp [ks, sys, E, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hA21 : ks.A₂₁ = 0 := by
    rw [ks.A₂₁_def]; ext i j; fin_cases i; fin_cases j
    simp [ks, sys, V, W, Matrix.mul_apply, Fin.sum_univ_two]
  have hB1 : ks.B₁ = 0 := by rw [ks.B₁_def]; ext i j; fin_cases i; fin_cases j; simp [sys]
  have hB2 : ks.B₂ = 0 := by rw [ks.B₂_def]; ext i j; fin_cases i; fin_cases j; simp [sys]
  have hBred : ks.B_red = 0 := by rw [ks.B_red_def, hB1, hB2]; simp
  have hS : ks.S = 1 := by
    rw [ks.S_def, show ks.A₁₁ = -(1 : Matrix (Fin 1) (Fin 1) ℝ) by
        rw [ks.A₁₁_def]; ext i j; fin_cases i; fin_cases j
        simp [ks, sys, V, Matrix.mul_apply, Fin.sum_univ_two],
      show ks.A₁₂ = 0 by
        rw [ks.A₁₂_def]; ext i j; fin_cases i; fin_cases j
        simp [ks, sys, V, W, Matrix.mul_apply, Fin.sum_univ_two]]; simp
  have hprimal : IsPrimalDG0Sol ks.toReduced G e0 (fun t => matApply ks.B_red (u t)) xk := by
    rw [isPrimalDG0Sol_iff]; intro i; obtain rfl := Subsingleton.elim i 0
    rw [ks.toReduced_E₁₁, ks.toReduced_S, hE11, hS, TimeGrid.step_def,
      show G.nodes (0 : Fin 1).succ - G.nodes (0 : Fin 1).castSucc = 1 by simp [G],
      show (fun t => matApply ks.B_red (u t)) = fun _ => 0 by ext t j; simp [hBred]]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, intervalIntegral.integral_zero,
      add_zero, one_smul, xk]
    ext j; fin_cases j
    simp [matApply_one, matApply_smul, e0]; norm_num
  have hq : matApply sys.Q (matApply ks.V ((1 / 2 : ℝ) • e0) +
      matApply ks.W (ks.x₂Hat ((1 / 2 : ℝ) • e0) 0)) = (1 / 2 : ℝ) • matApply V e0 := by
    have hx2 : ks.x₂Hat ((1 / 2 : ℝ) • e0) 0 = 0 := by
      rw [ks.x₂Hat_def, hA21, hB2]; simp
    rw [hx2, matApply_zero, add_zero, matApply_one, matApply_smul]
  have hg0 : brokenLocalResidual ks G e0 u (BrokenH1.ofDiscrete G xk) 0 = -(1 / 8 : ℝ) := by
    have hpow : ks.powerImbalance 0 ((1 / 2 : ℝ) • e0) = 1 / 4 := by
      rw [ks.powerImbalance_def, inner_zero_right, neg_zero, zero_add,
        ks.reducedDissipation_def, hq, show sys.R = 1 from rfl, matApply_one,
        inner_smul_left, inner_smul_right, conj_trivial, PiLp.inner_apply, Fin.sum_univ_two]
      simp [matApply_apply, V, e0, EuclideanSpace.single, Matrix.mulVec, dotProduct]; norm_num
    have hH_half : ks.toReduced.reducedH ((1 / 2 : ℝ) • e0) = 1 / 8 := by
      rw [ReducedPHSystem.reducedH_def, ks.toReduced_E₁₁, hE11, energyNormSq_def, matApply_one,
        inner_smul_left, inner_smul_right, conj_trivial, show ⟪e0, e0⟫_ℝ = 1 by simp [e0]]
      norm_num
    have hH_one : ks.toReduced.reducedH e0 = 1 / 2 := by
      rw [ReducedPHSystem.reducedH_def, ks.toReduced_E₁₁, hE11, energyNormSq_def, matApply_one,
        show ⟪e0, e0⟫_ℝ = 1 by simp [e0]]; norm_num
    rw [brokenLocalResidual_def, prevLim_ofDiscrete, prevDiscrete_def]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, BrokenH1.ofDiscrete_piece,
      BrokenH1.ofDiscrete_leftLim, xk, u, hpow, intervalIntegral.integral_const,
      show G.nodes (0 : Fin 1).succ - G.nodes (0 : Fin 1).castSucc = 1 by simp [G],
      smul_eq_mul, one_mul, hH_half, hH_one]
    norm_num
  have hgrad : ks.gradPowerImbalance 0 ((1 / 2 : ℝ) • e0) = e0 := by
    rw [ks.gradPowerImbalance_def, matApply_zero, neg_zero, zero_add, hq,
      show ks.qSensitivity = V by
        rw [ks.qSensitivity_def, hA21, Matrix.mul_zero, sub_zero]; exact Matrix.one_mul V,
      show sys.R = 1 from rfl, Matrix.mul_one, matApply_smul, ← matApply_mul,
      show Vᵀ * V = 1 by
        ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply, Fin.sum_univ_two],
      matApply_one, smul_smul]
    norm_num
  have hR_val : discreteAdjointSource ks G e0 u xk ⟨1 - 1, Nat.sub_lt Nat.one_pos Nat.one_pos⟩ =
      -(3 / 8 : ℝ) • e0 := by
    rw [show (⟨1 - 1, Nat.sub_lt Nat.one_pos Nat.one_pos⟩ : Fin 1) = 0 from rfl,
      discreteAdjointSource_def]
    simp only [Fin.val_zero, Nat.zero_add, lt_self_iff_false, ↓reduceDIte, sub_zero,
      xk, u, hg0, hgrad, intervalIntegral.integral_const,
      show G.nodes (0 : Fin 1).succ - G.nodes (0 : Fin 1).castSucc = 1 by simp [G],
      one_smul, hE11, matApply_one, smul_smul]
    ext j; fin_cases j; simp [e0]; norm_num
  have hR_ne : discreteAdjointSource ks G e0 u xk ⟨1 - 1, Nat.sub_lt Nat.one_pos Nat.one_pos⟩ ≠
      0 := by
    intro h0
    have h0' := congrArg (fun v : StateVec 1 => v 0) h0
    rw [hR_val] at h0'
    simp [e0] at h0'
  exact ⟨sys, ks, G, Nat.one_pos, e0, u, xk, memLp_const 0, hprimal, hR_ne, fun zk hz0 heq =>
    adjoint_scheme_literal_inconsistent ks.toReduced G Nat.one_pos _ zk hz0 heq hR_ne⟩

end

end Papers.arxiv_2605_14082
