module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Upadhyay, Siddhartha Ganguly,
   Debasish Chatterjee, "Exact Solutions to a Class of Constrained Optimal Control Problems via
   Lossless Convexification for Digital Control", arXiv:2607.12109v1,
   https://arxiv.org/abs/2607.12109, DOI: https://doi.org/10.1016/j.automatica.2026.113169.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12109.CSIPFormulation
public import Papers.arxiv_2607_12109.LosslessFeedback
public import Papers.arxiv_2607_12109.LosslessUnified
public import Papers.arxiv_2607_12109.ProblemSetup

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Non-Vacuity Witnesses for Unified and Feedback-Friend Lossless Recovery

Provides unconditional concrete witnesses for the two main lossless recovery theorems in
`LosslessFeedback.lean`:

1. `mainResults_lossless_feedback_friend_witness_fin_three`: concrete `Fin 3` witness with
   `∃ x ∈ P.stateSubspace, WithLp.toLp 2 (P.A *ᵥ x.ofLp) ∉ P.stateSubspace` (so `F = 0` fails
   invariance and `F ≠ 0` is mathematically necessary), proper `P.stateSubspace ≠ ⊤`, nonzero
   polyhedral matrix `P.C ≠ 0`, nontrivial affine terminal constraint `P.rF ≠ 0` (`cF = 0`), and
   nonlinear cost `c(s) = s²`, certifying `-p'(t) = Aᵀ p(t) + μ(t)` with nonzero
   `μ(t) ∈ P.stateSubspace^⊥`, transversality `p(t)|_𝕏 ≠ 0`, and
   `isOptimalControl_paramControlFun_of_feedback_friend_transversality`.
2. `mainResults_lossless_pontryagin_derived_witness_fin_two`: concrete `Fin 2` nonlinear-cost
   fixed-endpoint witness (`rF ≠ 0`, `cF = 0`, `c(s) = s²`, non-constant optimal slack
   `s_star t = (2 + t) / 2`) instantiating `lossless_convexification_of_friend_isRelaxedOptimal`
   directly without assuming Pontryagin multipliers a priori.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_12109

section LocalHelpers

private lemma continuous_matrix_mulVec_pair_w {p q : ℕ} :
    Continuous fun z : Matrix (Fin p) (Fin q) ℝ × (Fin q → ℝ) ↦ z.1 *ᵥ z.2 := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun z : Matrix (Fin p) (Fin q) ℝ × (Fin q → ℝ) ↦ ∑ j : Fin q, z.1 i j * z.2 j
  fun_prop

private lemma locallyLipschitzOn_sq_w : LocallyLipschitzOn (Set.Ici 0) (fun x : ℝ ↦ x ^ 2) := by
  intro x _
  refine ⟨⟨2 * (|x| + 1), by positivity⟩, Metric.ball x 1,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x one_pos),
    lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy hz
  rw [Real.dist_eq, Real.dist_eq, sq_sub_sq, abs_mul]
  have h1 : |y| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub y x]
  have h2 : |z| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub z x]
  have hsum : |y + z| ≤ 2 * (|x| + 1) := (abs_add_le y z).trans (by linarith)
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

end LocalHelpers

section Witnesses

private def fbWitnessA : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, 1], ![1, -1, 0], ![0, 0, 0]]
private def fbWitnessB : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, 0], ![0, 1, 0], ![1, 0, 0]]
private def fbWitnessF : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, 0], ![-1, 1, 1], ![0, 0, 0]]
private def fbWitnessG : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
private def fbWitnessC : Matrix (Fin 1) (Fin 3) ℝ := ![![0, 0, 1]]

private def fbWitnessSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := { x : EuclideanSpace ℝ (Fin 3) | x.ofLp 0 = x.ofLp 1 }
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change (x + y).ofLp 0 = (x + y).ofLp 1
    simp only [PiLp.add_apply]
    exact congrArg₂ (· + ·) hx hy
  smul_mem' c {x} hx := by
    change (c • x).ofLp 0 = (c • x).ofLp 1
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact congrArg (c * ·) hx

private noncomputable def fbWitnessRF :
    EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  AffineMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 ![3 / 2, 3 / 2, 3 / 2])

private noncomputable def fbWitnessOCP : AnnularLinearOCP 3 3 3 1 where
  T := 1
  A := fbWitnessA
  B := fbWitnessB
  v := 0
  rF := fbWitnessRF
  stateSubspace := fbWitnessSubspace
  kappa := norm
  rho1 := 1
  rho2 := 2
  C := fbWitnessC
  d := fun _ ↦ 1
  c := fun s ↦ s ^ 2
  cF := 0

private lemma fbWitnessOCP_isRegular : fbWitnessOCP.IsRegular := by
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, zero_lt_one,
    fun R ↦ ⟨R, fun u hu ↦ hu⟩, ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩,
    convexOn_norm convex_univ, norm_nonneg, fun _ hu ↦ norm_pos_iff.mpr hu,
    ⟨one_pos, one_lt_two⟩, ?_, convexOn_pow 2, fun _ _ ↦ sq_nonneg _,
    fun _ hs ↦ sq_pos_of_pos hs, locallyLipschitzOn_sq_w⟩
  · change |‖x‖ - ‖y‖| ≤ (1 : ℝ) * dist x y; rw [one_mul, dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  · refine ⟨WithLp.toLp 2 ![0, 1, 0], ?_⟩
    rw [AnnularLinearOCP.mem_controlConstraintSet_iff]
    have hnorm : ‖(WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    refine ⟨by simp [fbWitnessOCP, hnorm], by simp [fbWitnessOCP, hnorm], fun j ↦ ?_⟩
    fin_cases j
    simp [fbWitnessOCP, fbWitnessC, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Concrete `Fin 3` witness with **essential nonzero feedback friend `F ≠ 0`** (`P.A` fails
`P.stateSubspace`-invariance, so `F = 0` fails `HasFriendSubspace` invariance), **proper state
subspace `P.stateSubspace ≠ ⊤`**, **nonzero polyhedral matrix `P.C ≠ 0`**, **nontrivial affine
terminal constraint `P.rF ≠ 0` (`cF = 0`)**, and **nonlinear cost `c(s) = s²`**: certifies
`P.HasFriendSubspace`, `feedback_invariance_and_reachable_of_friend`, `P.IsRelaxedOptimal`,
state-constrained adjoint equations `-p'(t) = Aᵀ p(t) + μ(t)` with nonzero
`μ(t) ∈ P.stateSubspace^⊥`, transversality `p(t)|_𝕏 ≠ 0`, and
`P.IsOptimalControl x0 (paramControlFun 1 1 w.1)` via
`isOptimalControl_paramControlFun_of_feedback_friend_transversality`. -/
theorem mainResults_lossless_feedback_friend_witness_fin_three :
    ∃ (P : AnnularLinearOCP 3 3 3 1)
      (F G : Matrix (Fin 3) (Fin 3) ℝ)
      (x0 : EuclideanSpace ℝ (Fin 3)) (w : ParamSpace 3 1)
      (p₀ : ℝ) (p μ : ℝ → (Fin 3 → ℝ)),
      P.IsRegular ∧ P.stateSubspace ≠ ⊤ ∧ P.C ≠ 0 ∧ P.rF ≠ 0 ∧ P.cF = 0 ∧
      (∃ x ∈ P.stateSubspace, WithLp.toLp 2 (P.A *ᵥ x.ofLp) ∉ P.stateSubspace) ∧
      F ≠ 0 ∧ P.C * F = 0 ∧ P.C * G = 0 ∧ P.HasFriendSubspace ∧
      Matrix.stronglyControllableSubspaceEuclidean
        (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G) = P.stateSubspace ∧
      (∀ x ∈ P.stateSubspace, WithLp.toLp 2 ((P.A + P.B * F) *ᵥ x.ofLp) ∈ P.stateSubspace) ∧
      (∃ s ∈ Ioo P.rho1 P.rho2, P.c s ≠ s) ∧
      P.IsRelaxedOptimal x0 (paramControlFun P.T 1 w.1) (paramSlackFun P.T 1 w.2) ∧
      0 < p₀ ∧
      (∀ t : ℝ, HasDerivAt p (-P.Aᵀ *ᵥ p t - μ t) t ∧
        μ t ≠ 0 ∧ ∀ x ∈ P.stateSubspace, inner ℝ x (WithLp.toLp 2 (μ t)) = 0) ∧
      (∀ t ∈ Ioo 0 P.T, ∃ x ∈ P.stateSubspace, x.ofLp ⬝ᵥ p t ≠ 0) ∧
      (∀ t₀ ∈ Ioo 0 P.T,
        ContinuousAt (paramControlFun P.T 1 w.1) t₀ →
        ContinuousAt (paramSlackFun P.T 1 w.2) t₀ →
        IsMinOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            inner ℝ (WithLp.toLp 2 (P.Bᵀ *ᵥ p t₀)) q.1 + p₀ * P.c q.2)
          { q : EuclideanSpace ℝ (Fin 3) × ℝ |
            P.kappa q.1 ≤ q.2 ∧ P.rho1 ≤ q.2 ∧ q.2 ≤ P.rho2 ∧
              ∀ j : Fin 1, (P.C *ᵥ q.1.ofLp) j ≤ P.d j }
          (paramControlFun P.T 1 w.1 t₀, paramSlackFun P.T 1 w.2 t₀)) ∧
      (∀ k : Fin 1, P.kappa (w.1 k) = w.2 k) ∧
      (∀ t ∈ Icc 0 P.T, P.kappa (paramControlFun P.T 1 w.1 t) = paramSlackFun P.T 1 w.2 t) ∧
      P.IsOptimalControl x0 (paramControlFun P.T 1 w.1) := by
  have hsub_ne : fbWitnessOCP.stateSubspace ≠ ⊤ := by
    intro htop
    have hmem : WithLp.toLp 2 ![1, 0, 0] ∈ fbWitnessOCP.stateSubspace := htop ▸ Submodule.mem_top
    change (1 : ℝ) = 0 at hmem
    norm_num at hmem
  have hC_ne : fbWitnessOCP.C ≠ 0 := by
    intro h0
    have hval := congrArg (fun M : Matrix (Fin 1) (Fin 3) ℝ ↦ M 0 2) h0
    simp [fbWitnessOCP, fbWitnessC] at hval
  have hrF_ne : fbWitnessOCP.rF ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      (f (WithLp.toLp 2 ![0, 0, 0])).ofLp 0) h0
    simp [fbWitnessOCP, fbWitnessRF] at hval
  have hA_not_inv : ∃ x ∈ fbWitnessOCP.stateSubspace,
      WithLp.toLp 2 (fbWitnessOCP.A *ᵥ x.ofLp) ∉ fbWitnessOCP.stateSubspace := by
    refine ⟨WithLp.toLp 2 ![0, 0, 1], rfl, ?_⟩
    change (fbWitnessA *ᵥ ![0, 0, 1]) 0 ≠ (fbWitnessA *ᵥ ![0, 0, 1]) 1
    norm_num [fbWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hF_ne : fbWitnessF ≠ 0 := by
    intro h0
    have hval := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 0) h0
    simp [fbWitnessF] at hval
  have hCF : fbWitnessOCP.C * fbWitnessF = 0 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i; fin_cases j <;> norm_num [fbWitnessOCP, fbWitnessC, fbWitnessF]
  have hCG : fbWitnessOCP.C * fbWitnessG = 0 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i; fin_cases j <;> norm_num [fbWitnessOCP, fbWitnessC, fbWitnessG]
  have hfriend : Matrix.stronglyControllableSubspaceEuclidean
      (fbWitnessOCP.A + fbWitnessOCP.B * fbWitnessF) (fbWitnessOCP.B * fbWitnessG)
      (fbWitnessOCP.C * fbWitnessF) (fbWitnessOCP.C * fbWitnessG) =
      fbWitnessOCP.stateSubspace := by
    have hBG : fbWitnessOCP.B * fbWitnessG = ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]] := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [fbWitnessOCP, fbWitnessB, fbWitnessG]
    have hABF : fbWitnessOCP.A + fbWitnessOCP.B * fbWitnessF =
        ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0]] := by
      ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        norm_num [fbWitnessOCP, fbWitnessA, fbWitnessB, fbWitnessF]
    let T : Submodule ℝ (Fin 3 → ℝ) :=
      { carrier := { x : Fin 3 → ℝ | x 0 = x 1 }
        zero_mem' := rfl
        add_mem' := fun {x y} hx hy ↦ congrArg₂ (· + ·) hx hy
        smul_mem' := fun c {x} hx ↦ congrArg (c * ·) hx }
    have hreach_eq : Matrix.reachableSubmodule
        (fbWitnessOCP.A + fbWitnessOCP.B * fbWitnessF) (fbWitnessOCP.B * fbWitnessG) = T := by
      apply le_antisymm
      · rw [Matrix.reachableSubmodule_def]
        refine iSup_le fun k ↦ ?_
        rintro _ ⟨u, rfl⟩
        change ((fbWitnessOCP.A + fbWitnessOCP.B * fbWitnessF) ^ k *
          (fbWitnessOCP.B * fbWitnessG)) *ᵥ u ∈ T
        induction k with
        | zero =>
            rw [pow_zero, Matrix.one_mul, hBG]
            change ((![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) 0 =
              ((![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) 1
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        | succ k _ =>
            rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
            change ((fbWitnessOCP.A + fbWitnessOCP.B * fbWitnessF) *ᵥ _) 0 =
              ((fbWitnessOCP.A + fbWitnessOCP.B * fbWitnessF) *ᵥ _) 1
            rw [hABF]
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · intro x hx
        let v0 : Fin 3 → ℝ := ![x 2, 0, 0]
        let v1 : Fin 3 → ℝ := ![x 0, 0, 0]
        have hABG : (fbWitnessOCP.A + fbWitnessOCP.B * fbWitnessF) *
            (fbWitnessOCP.B * fbWitnessG) = ![![1, 0, 0], ![1, 0, 0], ![0, 0, 0]] := by
          ext i j; rw [Matrix.mul_apply, hABF, hBG, Fin.sum_univ_three]
          fin_cases i <;> fin_cases j <;> norm_num
        have hx_split : x =
            ((fbWitnessOCP.A + fbWitnessOCP.B * fbWitnessF) ^ 0 *
              (fbWitnessOCP.B * fbWitnessG)) *ᵥ v0 +
            ((fbWitnessOCP.A + fbWitnessOCP.B * fbWitnessF) ^ 1 *
              (fbWitnessOCP.B * fbWitnessG)) *ᵥ v1 := by
          rw [pow_zero, pow_one, Matrix.one_mul, hABG, hBG]
          ext i; fin_cases i <;>
            simp [v0, v1, Matrix.mulVec, dotProduct, Fin.sum_univ_three, show x 0 = x 1 from hx]
        rw [hx_split]
        exact Submodule.add_mem _
          (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 v0)
          (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 1 v1)
    ext x
    rw [Matrix.mem_stronglyControllableSubspaceEuclidean_iff, hCF, hCG,
      Matrix.stronglyControllableSubspace_zero_output, hreach_eq]
    rfl
  have hinv := (feedback_invariance_and_reachable_of_friend fbWitnessOCP fbWitnessF fbWitnessG
    hCF hCG hfriend).1
  have hc_nl : ∃ s ∈ Ioo fbWitnessOCP.rho1 fbWitnessOCP.rho2, fbWitnessOCP.c s ≠ s :=
    ⟨3 / 2, ⟨by norm_num [fbWitnessOCP], by norm_num [fbWitnessOCP]⟩, by
      norm_num [fbWitnessOCP]⟩
  let x0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 3 / 2]
  let w : ParamSpace 3 1 := (fun _ ↦ WithLp.toLp 2 ![0, 3 / 2, 0], fun _ ↦ 3 / 2)
  have hnorm_w : ‖WithLp.toLp 2 (![0, 3 / 2, 0] : Fin 3 → ℝ)‖ = 3 / 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
    norm_num [Fin.sum_univ_three]
  have hu_pc : IsPiecewiseContinuousOn (paramControlFun 1 1 w.1) 0 1 := by
    rw [show paramControlFun 1 1 w.1 = fun _ ↦ w.1 0 from funext fun s ↦
      paramControlFun_one 1 w.1 s]
    exact isPiecewiseContinuousOn_const _ 0 1
  have hs_pc : IsPiecewiseContinuousOn (paramSlackFun 1 1 w.2) 0 1 := by
    rw [show paramSlackFun 1 1 w.2 = fun _ ↦ w.2 0 from funext fun s ↦ by
      simp [paramSlackFun_def, Dynamics.clampedPiecewiseConstFun_apply]]
    exact isPiecewiseContinuousOn_const _ 0 1
  have htraj_star : ∀ t ∈ Icc (0 : ℝ) 1,
      fbWitnessOCP.stateTrajectory x0 (paramControlFun 1 1 w.1) t =
        WithLp.toLp 2 ![(3 / 2 : ℝ) * t, (3 / 2 : ℝ) * t, 3 / 2] := by
    let y : ℝ → (Fin 3 → ℝ) := fun t ↦ ![(3 / 2 : ℝ) * t, (3 / 2 : ℝ) * t, 3 / 2]
    have hy_cont : Continuous y := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_const.mul continuous_id
      · exact continuous_const.mul continuous_id
      · exact continuous_const
    have hy_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt y (fbWitnessA *ᵥ y t +
          (fbWitnessOCP.B *ᵥ (paramControlFun 1 1 w.1 t).ofLp + fbWitnessOCP.v.ofLp)) t := by
      intro t _
      have hy_fun : y = fun s : ℝ ↦ s • (![3 / 2, 3 / 2, 0] : Fin 3 → ℝ) + ![0, 0, 3 / 2] := by
        ext s i; fin_cases i <;> simp [y] <;> ring
      have hderiv_vec : HasDerivAt y ![3 / 2, 3 / 2, 0] t := by
        rw [hy_fun]
        simpa using ((hasDerivAt_id t).smul_const (![3 / 2, 3 / 2, 0] : Fin 3 → ℝ)).add_const
          (![0, 0, 3 / 2] : Fin 3 → ℝ)
      have hrhs : fbWitnessA *ᵥ y t +
          (fbWitnessOCP.B *ᵥ (paramControlFun 1 1 w.1 t).ofLp + fbWitnessOCP.v.ofLp) =
          ![3 / 2, 3 / 2, 0] := by
        rw [paramControlFun_one]
        ext i; fin_cases i <;>
          simp [y, fbWitnessOCP, fbWitnessA, fbWitnessB, w, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three]
      rwa [hrhs]
    have hf_int : IntervalIntegrable
        (fun τ ↦ fbWitnessOCP.B *ᵥ (paramControlFun 1 1 w.1 τ).ofLp + fbWitnessOCP.v.ofLp)
        volume 0 1 := by
      have hcongr : (fun τ ↦
          fbWitnessOCP.B *ᵥ (paramControlFun 1 1 w.1 τ).ofLp + fbWitnessOCP.v.ofLp) =
          fun _ ↦ ![0, 3 / 2, 0] := by
        ext τ i; rw [paramControlFun_one]; fin_cases i <;>
          simp [fbWitnessOCP, fbWitnessB, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hcongr]
      exact intervalIntegrable_const
    have huniq := Matrix.eq_linearVariationOfConstants_of_hasDerivAt zero_le_one
      hy_cont.continuousOn hf_int hy_deriv
    have hy0 : y 0 = x0.ofLp := by ext i; fin_cases i <;> simp [y, x0]
    rw [hy0] at huniq
    intro t ht
    change WithLp.toLp 2 (fbWitnessA.linearVariationOfConstants _ 0 x0.ofLp t) = _
    rw [← huniq t ht]
  have hfeas_w : fbWitnessOCP.IsRelaxedFeasible x0
      (paramControlFun 1 1 w.1) (paramSlackFun 1 1 w.2) := by
    rw [AnnularLinearOCP.isRelaxedFeasible_iff]
    refine ⟨hu_pc, hs_pc, ?_, ?_, fun t _ ↦ ?_⟩
    · change fbWitnessOCP.rF (fbWitnessOCP.stateTrajectory x0 (paramControlFun 1 1 w.1) 1) = 0
      rw [htraj_star 1 (right_mem_Icc.mpr zero_le_one)]
      simp [fbWitnessOCP, fbWitnessRF]
    · intro t ht
      rw [htraj_star t ht]
      rfl
    · have hslack : paramSlackFun 1 1 w.2 t = 3 / 2 := by
        simp [paramSlackFun_def, Dynamics.clampedPiecewiseConstFun_apply, w]
      refine ⟨⟨?_, ?_⟩, fun j ↦ ?_, ?_⟩
      · change 1 ≤ paramSlackFun 1 1 w.2 t; rw [hslack]; norm_num
      · change paramSlackFun 1 1 w.2 t ≤ 2; rw [hslack]; norm_num
      · fin_cases j
        simp [fbWitnessOCP, fbWitnessC, paramControlFun_one, w, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
      · simp [fbWitnessOCP, paramControlFun_one, hslack, w, hnorm_w]
  have hopt_w : fbWitnessOCP.IsRelaxedOptimal x0
      (paramControlFun 1 1 w.1) (paramSlackFun 1 1 w.2) := by
    refine ⟨hfeas_w, fun u s hus ↦ ?_⟩
    have hT_le : (0 : ℝ) ≤ fbWitnessOCP.T := zero_le_one
    have hint_eq := fbWitnessOCP.integralEq_stateTrajectory x0 hT_le hus.1
      fbWitnessOCP.T (right_mem_Icc.mpr hT_le)
    have hrF0 : fbWitnessOCP.stateTrajectory x0 u 1 = WithLp.toLp 2 ![3 / 2, 3 / 2, 3 / 2] := by
      have h0 := hus.2.2.1
      change fbWitnessOCP.stateTrajectory x0 u 1 - WithLp.toLp 2 ![3 / 2, 3 / 2, 3 / 2] = 0 at h0
      exact sub_eq_zero.mp h0
    have hB_int : IntervalIntegrable (fun t ↦ (u t).ofLp) volume 0 1 :=
      (hus.1.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
        (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousOn).intervalIntegrable zero_le_one
    let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
    have hu1_int : IntervalIntegrable (fun t ↦ (u t).ofLp 1) volume 0 1 :=
      ⟨p1.integrable_comp hB_int.1, p1.integrable_comp hB_int.2⟩
    have hu1_val : ∫ t in (0 : ℝ)..1, (u t).ofLp 1 = 3 / 2 := by
      have hAx1 : ∀ t ∈ Icc (0 : ℝ) 1,
          (fbWitnessOCP.A *ᵥ (fbWitnessOCP.stateTrajectory x0 u t).ofLp +
            fbWitnessOCP.B *ᵥ (u t).ofLp + fbWitnessOCP.v.ofLp) 1 = (u t).ofLp 1 := fun t ht ↦ by
        have hmem : fbWitnessOCP.stateTrajectory x0 u t ∈ fbWitnessSubspace := hus.2.2.2.1 t ht
        change (fbWitnessOCP.stateTrajectory x0 u t).ofLp 0 =
          (fbWitnessOCP.stateTrajectory x0 u t).ofLp 1 at hmem
        change (fbWitnessA *ᵥ (fbWitnessOCP.stateTrajectory x0 u t).ofLp) 1 +
          (fbWitnessB *ᵥ (u t).ofLp) 1 + 0 = (u t).ofLp 1
        simp [fbWitnessA, fbWitnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hmem]
      have htraj_int : IntervalIntegrable
          (fun t ↦ fbWitnessOCP.A *ᵥ (fbWitnessOCP.stateTrajectory x0 u t).ofLp +
            fbWitnessOCP.B *ᵥ (u t).ofLp + fbWitnessOCP.v.ofLp) volume 0 1 := by
        have hx_cont := fbWitnessOCP.continuousOn_stateTrajectory x0 hT_le hus.1
        have hAx_pc : IsPiecewiseContinuousOn
            (fun t ↦ fbWitnessOCP.A *ᵥ (fbWitnessOCP.stateTrajectory x0 u t).ofLp) 0 1 :=
          .of_continuousOn ((continuous_matrix_mulVec_pair_w.comp
            (continuous_const.prodMk (PiLp.continuous_ofLp 2 _))).comp_continuousOn hx_cont)
        have hBu_pc : IsPiecewiseContinuousOn (fun t ↦ fbWitnessOCP.B *ᵥ (u t).ofLp) 0 1 :=
          hus.1.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
            (continuous_matrix_mulVec_pair_w.comp
              (continuous_const.prodMk (PiLp.continuous_ofLp 2 _))).continuousOn
        exact ((hAx_pc.add hBu_pc).add (isPiecewiseContinuousOn_const 0 0 1)).intervalIntegrable
          zero_le_one
      have h1 : (fbWitnessOCP.stateTrajectory x0 u 1).ofLp 1 = 3 / 2 := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 1) hrF0
      have hint_1 := congrArg (fun v : Fin 3 → ℝ ↦ v 1) hint_eq
      change (fbWitnessOCP.stateTrajectory x0 u 1).ofLp 1 = x0.ofLp 1 +
        p1 (∫ s in (0 : ℝ)..1,
          (fbWitnessOCP.A *ᵥ (fbWitnessOCP.stateTrajectory x0 u s).ofLp +
            fbWitnessOCP.B *ᵥ (u s).ofLp + fbWitnessOCP.v.ofLp)) at hint_1
      rw [h1, show x0.ofLp 1 = 0 from rfl, zero_add,
        ← p1.intervalIntegral_comp_comm htraj_int] at hint_1
      simp only [p1, ContinuousLinearMap.proj_apply] at hint_1
      have hcongr : ∫ s in (0 : ℝ)..1,
          (fbWitnessOCP.A *ᵥ (fbWitnessOCP.stateTrajectory x0 u s).ofLp +
            fbWitnessOCP.B *ᵥ (u s).ofLp + fbWitnessOCP.v.ofLp) 1 =
          ∫ s in (0 : ℝ)..1, (u s).ofLp 1 := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le zero_le_one] at hs
        exact hAx1 s hs
      rw [← hcongr, ← hint_1]
    have hs_sq_int : IntervalIntegrable (fun t ↦ s t ^ 2) volume 0 1 :=
      (hus.2.1.comp_continuousOn (fun _ _ ↦ mem_univ _) isClosed_univ
        (continuous_pow 2).continuousOn).intervalIntegrable zero_le_one
    have hlin_int : IntervalIntegrable (fun t ↦ 3 * (u t).ofLp 1 - 9 / 4) volume 0 1 :=
      (hu1_int.const_mul 3).sub intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on zero_le_one hlin_int hs_sq_int fun t ht ↦ by
      have hpt := hus.2.2.2.2 t ht
      have hle_s : (u t).ofLp 1 ^ 2 ≤ s t ^ 2 := by
        have hs_nn : 0 ≤ s t := by linarith [hpt.1.1, fbWitnessOCP_isRegular.rho1_pos]
        have hle : ‖u t‖ ^ 2 ≤ s t ^ 2 := by
          rw [sq_le_sq₀ (norm_nonneg _) hs_nn]
          exact hpt.2.2
        rw [EuclideanSpace.norm_sq_eq] at hle
        have hsq_le : (u t).ofLp 1 ^ 2 ≤ ∑ i : Fin 3, ‖(u t).ofLp i‖ ^ 2 := by
          have := Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖(u t).ofLp i‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 3))
          simpa using this
        exact hsq_le.trans hle
      nlinarith [sq_nonneg ((u t).ofLp 1 - 3 / 2)]
    rw [intervalIntegral.integral_sub (hu1_int.const_mul 3) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hu1_val, intervalIntegral.integral_const,
      smul_eq_mul] at hmono
    have hstar_cost : fbWitnessOCP.relaxedCost x0
        (paramControlFun 1 1 w.1) (paramSlackFun 1 1 w.2) = 9 / 4 := by
      rw [AnnularLinearOCP.relaxedCost_def]
      change fbWitnessOCP.cF (fbWitnessOCP.stateTrajectory x0 (paramControlFun 1 1 w.1) 1) +
        ∫ t in (0 : ℝ)..1, fbWitnessOCP.c (paramSlackFun 1 1 w.2 t) = 9 / 4
      have hcongr : ∫ t in (0 : ℝ)..1, fbWitnessOCP.c (paramSlackFun 1 1 w.2 t) =
          ∫ _ in (0 : ℝ)..1, (9 / 4 : ℝ) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp [fbWitnessOCP, paramSlackFun_def, Dynamics.clampedPiecewiseConstFun_apply, w]
        norm_num
      rw [hcongr, intervalIntegral.integral_const]
      dsimp [fbWitnessOCP]
      norm_num
    rw [hstar_cost, AnnularLinearOCP.relaxedCost_def]
    change _ ≤ fbWitnessOCP.cF (fbWitnessOCP.stateTrajectory x0 u 1) +
      ∫ t in (0 : ℝ)..1, fbWitnessOCP.c (s t)
    rw [show fbWitnessOCP.cF (fbWitnessOCP.stateTrajectory x0 u 1) = 0 from rfl, zero_add]
    change _ ≤ ∫ t in (0 : ℝ)..1, s t ^ 2
    linarith
  let p : ℝ → (Fin 3 → ℝ) := fun _ ↦ ![0, -3, 0]
  let μ : ℝ → (Fin 3 → ℝ) := fun _ ↦ ![3, -3, 0]
  have hadj : ∀ t : ℝ, HasDerivAt p (-fbWitnessOCP.Aᵀ *ᵥ p t - μ t) t ∧
      μ t ≠ 0 ∧ ∀ x ∈ fbWitnessOCP.stateSubspace, inner ℝ x (WithLp.toLp 2 (μ t)) = 0 :=
    fun t ↦ by
    refine ⟨?_, ?_, fun x hx ↦ ?_⟩
    · have h0 : (-fbWitnessOCP.Aᵀ *ᵥ p t - μ t) = 0 := by
        rw [Matrix.neg_mulVec]
        ext i
        simp only [Pi.sub_apply, Pi.neg_apply, p, μ, fbWitnessOCP]
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        simp only [Matrix.transpose_apply]
        fin_cases i <;> norm_num [fbWitnessA]
      rw [h0]
      exact hasDerivAt_const t _
    · intro h0
      have := congrFun h0 0
      norm_num [μ] at this
    · change x.ofLp 0 = x.ofLp 1 at hx
      simp [μ, PiLp.inner_apply, Fin.sum_univ_three]
      linarith
  have htrans : ∀ t ∈ Ioo 0 fbWitnessOCP.T,
      ∃ x ∈ fbWitnessOCP.stateSubspace, x.ofLp ⬝ᵥ p t ≠ 0 := fun t _ ↦ by
    refine ⟨WithLp.toLp 2 ![1, 1, 0], rfl, ?_⟩
    norm_num [p, dotProduct, Fin.sum_univ_three]
  have hmin : ∀ t₀ ∈ Ioo 0 fbWitnessOCP.T,
      ContinuousAt (paramControlFun fbWitnessOCP.T 1 w.1) t₀ →
      ContinuousAt (paramSlackFun fbWitnessOCP.T 1 w.2) t₀ →
      IsMinOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          inner ℝ (WithLp.toLp 2 (fbWitnessOCP.Bᵀ *ᵥ p t₀)) q.1 + (1 : ℝ) * fbWitnessOCP.c q.2)
        { q : EuclideanSpace ℝ (Fin 3) × ℝ |
          fbWitnessOCP.kappa q.1 ≤ q.2 ∧ fbWitnessOCP.rho1 ≤ q.2 ∧ q.2 ≤ fbWitnessOCP.rho2 ∧
            ∀ j : Fin 1, (fbWitnessOCP.C *ᵥ q.1.ofLp) j ≤ fbWitnessOCP.d j }
        (paramControlFun fbWitnessOCP.T 1 w.1 t₀, paramSlackFun fbWitnessOCP.T 1 w.2 t₀) := by
    intro t₀ _ _ _ q hq
    have hq_norm : q.1.ofLp 1 ^ 2 ≤ q.2 ^ 2 := by
      have hq_nn : 0 ≤ q.2 := (norm_nonneg _).trans hq.1
      have h1 : ‖q.1‖ ^ 2 ≤ q.2 ^ 2 := by rw [sq_le_sq₀ (norm_nonneg _) hq_nn]; exact hq.1
      rw [EuclideanSpace.norm_sq_eq] at h1
      have hsq_le : q.1.ofLp 1 ^ 2 ≤ ∑ i : Fin 3, ‖q.1.ofLp i‖ ^ 2 := by
        have := Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖q.1.ofLp i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 3))
        simpa using this
      exact hsq_le.trans h1
    have hq1_le : q.1.ofLp 1 ≤ q.2 := by
      have hq_nn : 0 ≤ q.2 := (norm_nonneg _).trans hq.1
      nlinarith [sq_nonneg (q.2 - q.1.ofLp 1)]
    have hbound : -(9 / 4 : ℝ) ≤ -3 * q.1.ofLp 1 + q.2 ^ 2 := by
      nlinarith [sq_nonneg (q.2 - 3 / 2)]
    have hB_p : fbWitnessOCP.Bᵀ *ᵥ p t₀ = ![0, -3, 0] := by
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [Matrix.transpose_apply]
      fin_cases i <;> norm_num [fbWitnessOCP, fbWitnessB, p]
    have hstar_val : inner ℝ (WithLp.toLp 2 (fbWitnessOCP.Bᵀ *ᵥ p t₀))
        (paramControlFun fbWitnessOCP.T 1 w.1 t₀) +
        (1 : ℝ) * fbWitnessOCP.c (paramSlackFun fbWitnessOCP.T 1 w.2 t₀) = -(9 / 4) := by
      rw [hB_p]
      simp [fbWitnessOCP, paramControlFun_one, paramSlackFun_def,
        Dynamics.clampedPiecewiseConstFun_apply, w, PiLp.inner_apply, Fin.sum_univ_three]
      norm_num
    have hq_val : inner ℝ (WithLp.toLp 2 (fbWitnessOCP.Bᵀ *ᵥ p t₀)) q.1 +
        (1 : ℝ) * fbWitnessOCP.c q.2 = -3 * q.1.ofLp 1 + q.2 ^ 2 := by
      rw [hB_p]
      simp [fbWitnessOCP, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    change inner ℝ (WithLp.toLp 2 (fbWitnessOCP.Bᵀ *ᵥ p t₀))
        (paramControlFun fbWitnessOCP.T 1 w.1 t₀) +
        (1 : ℝ) * fbWitnessOCP.c (paramSlackFun fbWitnessOCP.T 1 w.2 t₀) ≤
      inner ℝ (WithLp.toLp 2 (fbWitnessOCP.Bᵀ *ᵥ p t₀)) q.1 +
        (1 : ℝ) * fbWitnessOCP.c q.2
    rw [hstar_val, hq_val]
    exact hbound
  obtain ⟨hk_eq, hall_eq, hopt_ctrl⟩ :=
    isOptimalControl_paramControlFun_of_feedback_friend_transversality
      fbWitnessOCP_isRegular fbWitnessF fbWitnessG hCF hCG hfriend one_pos hopt_w
      1 p μ (fun t _ ↦ ⟨(hadj t).1, (hadj t).2.2⟩) htrans hmin
  refine ⟨fbWitnessOCP, fbWitnessF, fbWitnessG, x0, w, 1, p, μ,
    fbWitnessOCP_isRegular, hsub_ne, hC_ne, hrF_ne, rfl, hA_not_inv, hF_ne, hCF, hCG,
    ⟨fbWitnessF, fbWitnessG, hfriend⟩, hfriend, hinv, hc_nl, hopt_w, one_pos, hadj, htrans,
    hmin, hk_eq, hall_eq, hopt_ctrl⟩

private def pontDerivedA : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 0]]
private def pontDerivedB : Matrix (Fin 2) (Fin 1) ℝ := ![![0], ![1]]

private noncomputable def pontDerivedRF :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  AffineMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![7 / 12, 5 / 4])

private noncomputable def pontDerivedOCP : AnnularLinearOCP 2 1 2 1 where
  T := 1
  A := pontDerivedA
  B := pontDerivedB
  v := 0
  rF := pontDerivedRF
  stateSubspace := ⊤
  kappa := norm
  rho1 := 1
  rho2 := 2
  C := 0
  d := fun _ ↦ 1
  c := fun s ↦ s ^ 2
  cF := 0

private lemma pontDerivedA_sq : pontDerivedA ^ 2 = 0 := by
  rw [pow_two]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [pontDerivedA]

private lemma pontDerived_exp (τ : ℝ) :
    NormedSpace.exp (τ • pontDerivedA) = 1 + τ • pontDerivedA := by
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk; have hk2 : 2 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    rw [smul_pow, ← Nat.sub_add_cancel hk2, pow_add pontDerivedA, pontDerivedA_sq, mul_zero,
      smul_zero, smul_zero]

private lemma pontDerivedOCP_isRegular : pontDerivedOCP.IsRegular := by
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, zero_lt_one,
    fun R ↦ ⟨R, fun u hu ↦ hu⟩, ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩,
    convexOn_norm convex_univ, norm_nonneg, fun _ hu ↦ norm_pos_iff.mpr hu,
    ⟨one_pos, one_lt_two⟩, ?_, convexOn_pow 2, fun _ _ ↦ sq_nonneg _,
    fun _ hs ↦ sq_pos_of_pos hs, locallyLipschitzOn_sq_w⟩
  · change |‖x‖ - ‖y‖| ≤ (1 : ℝ) * dist x y; rw [one_mul, dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  · refine ⟨WithLp.toLp 2 ![1], ?_⟩
    rw [AnnularLinearOCP.mem_controlConstraintSet_iff]
    have hnorm : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]; simp
    exact ⟨by simp [pontDerivedOCP, hnorm], by simp [pontDerivedOCP, hnorm], fun _ ↦ by
      simp [pontDerivedOCP]⟩

/-- Concrete `Fin 2` nonlinear-cost fixed-endpoint witness (`rF ≠ 0`, `cF = 0`, `c(s) = s²`,
non-constant optimal slack `s_star t = (2 + t) / 2`) proving `P.IsRelaxedOptimal x0 u_star s_star`
and instantiating `lossless_convexification_of_friend_isRelaxedOptimal` directly without assuming
Pontryagin multipliers a priori. -/
theorem mainResults_lossless_pontryagin_derived_witness_fin_two :
    ∃ (P : AnnularLinearOCP 2 1 2 1) (x0 : EuclideanSpace ℝ (Fin 2))
      (u_star : ℝ → EuclideanSpace ℝ (Fin 1)) (s_star : ℝ → ℝ) (p₀ : ℝ) (η : Fin 2 → ℝ),
      P.IsRegular ∧ P.rF ≠ 0 ∧ P.cF = 0 ∧ (∃ s ∈ Ioo P.rho1 P.rho2, P.c s ≠ s) ∧
      Matrix.IsControllable P.A P.B ∧ P.IsRelaxedOptimal x0 u_star s_star ∧ 0 ≤ p₀ ∧ η ≠ 0 ∧
      ({t ∈ Icc 0 P.T | P.Bᵀ *ᵥ (NormedSpace.exp ((P.T - t) • P.Aᵀ) *ᵥ η) = 0}).Finite ∧
      (∀ t ∈ Icc 0 P.T, P.kappa (u_star t) = s_star t) ∧
      P.IsOptimalControl x0 u_star := by
  have hrF_ne : pontDerivedOCP.rF ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (f (WithLp.toLp 2 ![0, 0])).ofLp 1) h0
    simp [pontDerivedOCP, pontDerivedRF] at hval
  have hc_nl : ∃ s ∈ Ioo pontDerivedOCP.rho1 pontDerivedOCP.rho2, pontDerivedOCP.c s ≠ s :=
    ⟨3 / 2, ⟨by norm_num [pontDerivedOCP], by norm_num [pontDerivedOCP]⟩, by
      norm_num [pontDerivedOCP]⟩
  have hctrl : Matrix.IsControllable pontDerivedOCP.A pontDerivedOCP.B := by
    rw [Matrix.isControllable_iff, eq_top_iff]
    intro y _
    have hy : y = y 0 • ((pontDerivedA ^ 1 * pontDerivedB) *ᵥ fun _ : Fin 1 ↦ 1) +
        y 1 • ((pontDerivedA ^ 0 * pontDerivedB) *ᵥ fun _ : Fin 1 ↦ 1) := by
      rw [pow_one, pow_zero, Matrix.one_mul, ← Matrix.mulVec_mulVec]
      ext i; fin_cases i <;>
        simp [pontDerivedA, pontDerivedB, Matrix.mulVec, dotProduct]
    rw [hy]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 1 _))
      (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 _))
  let u_star : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![(2 + t) / 2]
  let s_star : ℝ → ℝ := fun t ↦ (2 + t) / 2
  have hu_cont : Continuous u_star :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i; exact (continuous_const.add continuous_id).div_const 2)
  have hs_cont : Continuous s_star := (continuous_const.add continuous_id).div_const 2
  have hexp_mulVec : ∀ {u : ℝ → EuclideanSpace ℝ (Fin 1)}, IsPiecewiseContinuousOn u 0 1 →
      IntervalIntegrable
        (fun s ↦ NormedSpace.exp ((1 - s) • pontDerivedA) *ᵥ (pontDerivedB *ᵥ (u s).ofLp))
        volume 0 1 := fun {u} hu ↦ by
    have hpc : IsPiecewiseContinuousOn (fun s ↦ pontDerivedB *ᵥ (u s).ofLp) 0 1 :=
      hu.comp_continuousOn (mapsTo_univ _ _) isClosed_univ (continuous_matrix_mulVec_pair_w.comp
        (continuous_const.prodMk (PiLp.continuous_ofLp 2 _))).continuousOn
    have hAB : IsPiecewiseContinuousOn
        (fun s ↦ pontDerivedA *ᵥ (pontDerivedB *ᵥ (u s).ofLp)) 0 1 :=
      hpc.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
        (continuous_matrix_mulVec_pair_w.comp (continuous_const.prodMk continuous_id)).continuousOn
    rw [show (fun s ↦ NormedSpace.exp ((1 - s) • pontDerivedA) *ᵥ
        (pontDerivedB *ᵥ (u s).ofLp)) = fun s ↦ (pontDerivedB *ᵥ (u s).ofLp) +
          (1 - s) • (pontDerivedA *ᵥ (pontDerivedB *ᵥ (u s).ofLp)) by
      funext s; rw [pontDerived_exp (1 - s), Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec]]
    exact (hpc.intervalIntegrable zero_le_one).add
      ((hAB.intervalIntegrable zero_le_one).continuousOn_smul
        (continuous_const.sub continuous_id).continuousOn)
  have htraj_comp : ∀ {u : ℝ → EuclideanSpace ℝ (Fin 1)}, IsPiecewiseContinuousOn u 0 1 →
      (pontDerivedOCP.stateTrajectory 0 u 1).ofLp 0 = ∫ s in (0 : ℝ)..1, (1 - s) * (u s).ofLp 0 ∧
      (pontDerivedOCP.stateTrajectory 0 u 1).ofLp 1 = ∫ s in (0 : ℝ)..1, (u s).ofLp 0 := by
    intro u hu
    have hfor := hexp_mulVec hu
    rw [AnnularLinearOCP.stateTrajectory_ofLp, Matrix.linearVariationOfConstants_def]
    simp only [pontDerivedOCP, sub_zero, WithLp.ofLp_zero, zero_add, add_zero, Matrix.mulVec_zero]
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
    refine ⟨?_, ?_⟩
    · have hc0 := (p0.intervalIntegral_comp_comm hfor).symm
      change (∫ s in (0 : ℝ)..1,
          NormedSpace.exp ((1 - s) • pontDerivedA) *ᵥ (pontDerivedB *ᵥ (u s).ofLp)) 0 =
        ∫ s in (0 : ℝ)..1, (NormedSpace.exp ((1 - s) • pontDerivedA) *ᵥ
          (pontDerivedB *ᵥ (u s).ofLp)) 0 at hc0
      rw [hc0]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [pontDerived_exp (1 - s), Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp [pontDerivedA, pontDerivedB, Matrix.mulVec, dotProduct]
    · have hc1 := (p1.intervalIntegral_comp_comm hfor).symm
      change (∫ s in (0 : ℝ)..1,
          NormedSpace.exp ((1 - s) • pontDerivedA) *ᵥ (pontDerivedB *ᵥ (u s).ofLp)) 1 =
        ∫ s in (0 : ℝ)..1, (NormedSpace.exp ((1 - s) • pontDerivedA) *ᵥ
          (pontDerivedB *ᵥ (u s).ofLp)) 1 at hc1
      rw [hc1]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [pontDerived_exp (1 - s), Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp [pontDerivedA, pontDerivedB, Matrix.mulVec, dotProduct]
  have htraj_star : pontDerivedOCP.stateTrajectory 0 u_star 1 = WithLp.toLp 2 ![7 / 12, 5 / 4] := by
    have hcomp := htraj_comp (IsPiecewiseContinuousOn.of_continuousOn hu_cont.continuousOn)
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext i; fin_cases i
    · dsimp
      rw [WithLp.equiv_apply, hcomp.1]
      have hfn : (fun s : ℝ ↦ (1 - s) * (u_star s).ofLp 0) = fun s ↦ 1 - s / 2 - s ^ 2 / 2 := by
        ext s; simp [u_star]; ring
      rw [hfn]
      have h1 : IntervalIntegrable (fun s : ℝ ↦ 1 - s / 2) volume 0 1 :=
        (continuous_const.sub (continuous_id.div_const 2)).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 / 2) volume 0 1 :=
        ((continuous_pow 2).div_const 2).intervalIntegrable 0 1
      have hdiv : IntervalIntegrable (fun s : ℝ ↦ s / 2) volume 0 1 :=
        (continuous_id.div_const 2).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_sub intervalIntegrable_const hdiv,
        intervalIntegral.integral_const, intervalIntegral.integral_div,
        intervalIntegral.integral_div, integral_id, integral_pow]
      norm_num
    · dsimp
      rw [WithLp.equiv_apply, hcomp.2]
      have hfn : (fun s : ℝ ↦ (u_star s).ofLp 0) = fun s ↦ 1 + s / 2 := by
        ext s; simp [u_star]; ring
      have hdiv : IntervalIntegrable (fun s : ℝ ↦ s / 2) volume 0 1 :=
        (continuous_id.div_const 2).intervalIntegrable 0 1
      rw [hfn, intervalIntegral.integral_add intervalIntegrable_const hdiv,
        intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
      norm_num
  have hfeas : pontDerivedOCP.IsRelaxedFeasible 0 u_star s_star := by
    rw [AnnularLinearOCP.isRelaxedFeasible_iff]
    refine ⟨.of_continuousOn hu_cont.continuousOn, .of_continuousOn hs_cont.continuousOn, ?_,
      fun _ _ ↦ Submodule.mem_top, fun t ht ↦ ?_⟩
    · change pontDerivedOCP.rF (pontDerivedOCP.stateTrajectory 0 u_star 1) = 0
      rw [htraj_star]; simp [pontDerivedOCP, pontDerivedRF]
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      have hs_nn : 0 ≤ s_star t := by dsimp [s_star]; linarith [ht'.1]
      refine ⟨⟨by dsimp [pontDerivedOCP, s_star]; linarith [ht'.1], ?_⟩,
        fun _ ↦ by simp [pontDerivedOCP], ?_⟩
      · change (2 + t) / 2 ≤ 2; linarith [ht'.2]
      · change ‖u_star t‖ ≤ s_star t
        rw [← sq_le_sq₀ (norm_nonneg _) hs_nn, EuclideanSpace.norm_sq_eq]
        simp [u_star, s_star, abs_of_nonneg (by linarith [ht'.1] : 0 ≤ 2 + t)]
  have hopt : pontDerivedOCP.IsRelaxedOptimal 0 u_star s_star := by
    refine ⟨hfeas, fun u s hus ↦ ?_⟩
    have hcomp_u := htraj_comp hus.1
    have hrF0 : pontDerivedOCP.stateTrajectory 0 u 1 = WithLp.toLp 2 ![7 / 12, 5 / 4] := by
      have h0 := hus.2.2.1
      change pontDerivedOCP.stateTrajectory 0 u 1 - WithLp.toLp 2 ![7 / 12, 5 / 4] = 0 at h0
      exact sub_eq_zero.mp h0
    have h0_eq : ∫ t in (0 : ℝ)..1, (1 - t) * (u t).ofLp 0 = 7 / 12 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hrF0
      simpa [hcomp_u.1] using this
    have h1_eq : ∫ t in (0 : ℝ)..1, (u t).ofLp 0 = 5 / 4 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hrF0
      simpa [hcomp_u.2] using this
    have hu0_int : IntervalIntegrable (fun t ↦ (u t).ofLp 0) volume 0 1 :=
      (hus.1.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
        ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).continuousOn).intervalIntegrable
          zero_le_one
    have hu1t_int : IntervalIntegrable (fun t ↦ (1 - t) * (u t).ofLp 0) volume 0 1 :=
      hu0_int.continuousOn_smul (continuous_const.sub continuous_id).continuousOn
    have hu_lin_int : IntervalIntegrable (fun t ↦ (2 + t) * (u t).ofLp 0) volume 0 1 :=
      hu0_int.continuousOn_smul (continuous_const.add continuous_id).continuousOn
    have hu_lin_val : ∫ t in (0 : ℝ)..1, (2 + t) * (u t).ofLp 0 = 19 / 6 := by
      have hfun : (fun t : ℝ ↦ (2 + t) * (u t).ofLp 0) =
          fun t ↦ 3 * (u t).ofLp 0 - (1 - t) * (u t).ofLp 0 := by ext t; ring
      rw [hfun, intervalIntegral.integral_sub (hu0_int.const_mul 3) hu1t_int,
        intervalIntegral.integral_const_mul, h1_eq, h0_eq]
      norm_num
    have hs_sq_int : IntervalIntegrable (fun t ↦ s t ^ 2) volume 0 1 :=
      (hus.2.1.comp_continuousOn (fun _ _ ↦ mem_univ _) isClosed_univ
        (continuous_pow 2).continuousOn).intervalIntegrable zero_le_one
    have hstar_sq_int : IntervalIntegrable (fun t ↦ s_star t ^ 2) volume 0 1 :=
      (hs_cont.pow 2).intervalIntegrable 0 1
    have hlow_int : IntervalIntegrable (fun t ↦ (2 + t) * (u t).ofLp 0 - s_star t ^ 2)
        volume 0 1 := hu_lin_int.sub hstar_sq_int
    have hmono := intervalIntegral.integral_mono_on zero_le_one hlow_int hs_sq_int fun t ht ↦ by
      have hpt := hus.2.2.2.2 t ht
      have hle_s : (u t).ofLp 0 ≤ s t := by
        have hs_nn : 0 ≤ s t := by linarith [hpt.1.1, pontDerivedOCP_isRegular.rho1_pos]
        have hn : ‖u t‖ ≤ s t := hpt.2.2
        rw [← sq_le_sq₀ (norm_nonneg _) hs_nn, EuclideanSpace.norm_sq_eq] at hn
        simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hn
        nlinarith [sq_nonneg (s t - (u t).ofLp 0)]
      have h2t_nn : 0 ≤ 2 + t := by linarith [ht.1]
      dsimp [s_star]
      nlinarith [sq_nonneg (s t - (2 + t) / 2), mul_le_mul_of_nonneg_left hle_s h2t_nn]
    have hstar_val : ∫ t in (0 : ℝ)..1, s_star t ^ 2 = 19 / 12 := by
      have hfun : (fun t : ℝ ↦ s_star t ^ 2) = fun t ↦ (1 + t) + t ^ 2 / 4 := by
        ext t; dsimp [s_star]; ring
      have h1t : IntervalIntegrable (fun t : ℝ ↦ 1 + t) volume 0 1 :=
        (continuous_const.add continuous_id).intervalIntegrable 0 1
      have hid : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
        continuous_id.intervalIntegrable 0 1
      have hdiv : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 / 4) volume 0 1 :=
        ((continuous_pow 2).div_const 4).intervalIntegrable 0 1
      rw [hfun, intervalIntegral.integral_add h1t hdiv,
        intervalIntegral.integral_add intervalIntegrable_const hid,
        intervalIntegral.integral_const, integral_id, intervalIntegral.integral_div, integral_pow]
      norm_num
    rw [intervalIntegral.integral_sub hu_lin_int hstar_sq_int, hu_lin_val, hstar_val] at hmono
    rw [AnnularLinearOCP.relaxedCost_def, AnnularLinearOCP.relaxedCost_def]
    change (0 : ℝ) + ∫ t in (0 : ℝ)..1, s_star t ^ 2 ≤
      (0 : ℝ) + ∫ t in (0 : ℝ)..1, s t ^ 2
    rw [hstar_val, zero_add, zero_add]
    linarith
  have hsub : Submodule.map (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
      (Matrix.reachableSubmodule pontDerivedOCP.A
        (pontDerivedOCP.B * (1 : Matrix (Fin 1) (Fin 1) ℝ))) ≤
      pontDerivedOCP.stateSubspace := by
    simp [pontDerivedOCP]
  have htrans : ∀ (p₀ : ℝ) (ν : EuclideanSpace ℝ (Fin 2)), 0 ≤ p₀ →
      ν ∈ Submodule.map pontDerivedOCP.rF.linear
        (Submodule.map (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
          (Matrix.reachableSubmodule pontDerivedOCP.A
            (pontDerivedOCP.B * (1 : Matrix (Fin 1) (Fin 1) ℝ)))) →
      (ν ≠ 0 ∨ 0 < p₀) →
      (let η_vec : Fin 2 → ℝ := fun i ↦
         inner ℝ ν (pontDerivedOCP.rF.linear (EuclideanSpace.single i 1)) +
           p₀ * pontDerivedOCP.cF.linear (EuclideanSpace.single i 1)
       let adj : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
         WithLp.toLp 2 (pontDerivedOCP.Bᵀ *ᵥ
           (NormedSpace.exp ((pontDerivedOCP.T - t) • pontDerivedOCP.Aᵀ) *ᵥ η_vec))
       (∀ u s, IsFriendControlSlackPair pontDerivedOCP 1 u_star u s →
         0 ≤ ∫ t in (0 : ℝ)..pontDerivedOCP.T,
           (inner ℝ (adj t) (u t - u_star t) +
             p₀ * (pontDerivedOCP.c (s t) - pontDerivedOCP.c (s_star t)))) →
       (∀ t₀ ∈ Ioo 0 pontDerivedOCP.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
         (Function.Surjective (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec ∨
           u_star =ᶠ[𝓝 t₀] fun _ ↦ u_star t₀) →
         IsMinOn (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦
             inner ℝ (adj t₀) q.1 + p₀ * pontDerivedOCP.c q.2)
           { q : EuclideanSpace ℝ (Fin 1) × ℝ |
             (∃ v : Fin 1 → ℝ, q.1 = u_star t₀ +
               WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v)) ∧
               pontDerivedOCP.kappa q.1 ≤ q.2 ∧ pontDerivedOCP.rho1 ≤ q.2 ∧
               q.2 ≤ pontDerivedOCP.rho2 ∧
               ∀ j : Fin 1, (pontDerivedOCP.C *ᵥ q.1.ofLp) j ≤ pontDerivedOCP.d j }
           (u_star t₀, s_star t₀)) →
       (∀ t₀ ∈ Ioo 0 pontDerivedOCP.T, ContinuousAt u_star t₀ → ContinuousAt s_star t₀ →
         pontDerivedOCP.kappa (u_star t₀) < s_star t₀ →
         (pontDerivedOCP.C * (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 ∨
           ∀ j : Fin 1, (pontDerivedOCP.C *ᵥ (u_star t₀).ofLp) j < pontDerivedOCP.d j) →
         (pontDerivedOCP.B * (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ *ᵥ
           (NormedSpace.exp ((pontDerivedOCP.T - t₀) • pontDerivedOCP.Aᵀ) *ᵥ η_vec) = 0) →
       ∃ z ∈ Matrix.reachableSubmodule pontDerivedOCP.A
          (pontDerivedOCP.B * (1 : Matrix (Fin 1) (Fin 1) ℝ)),
         η_vec ⬝ᵥ z ≠ 0) := by
    intro p₀ ν hp₀ _ hntriv η_vec adj _ hmin _
    have hη_eq : η_vec = ν.ofLp := by
      ext i; simp [η_vec, pontDerivedOCP, pontDerivedRF, PiLp.inner_apply, EuclideanSpace.single]
    have hν_ne : ν ≠ 0 := by
      intro hν0
      have hp_pos : 0 < p₀ := hntriv.resolve_left (not_not.mpr hν0)
      have hη0 : η_vec = 0 := by rw [hη_eq, hν0]; rfl
      have hmin_half := hmin (1 / 2) ⟨by norm_num [pontDerivedOCP], by norm_num [pontDerivedOCP]⟩
        hu_cont.continuousAt hs_cont.continuousAt (Or.inl (by simp [Function.Surjective]))
      have hq_mem : ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) ∈
          { q : EuclideanSpace ℝ (Fin 1) × ℝ |
            (∃ v : Fin 1 → ℝ, q.1 = u_star (1 / 2) +
              WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v)) ∧
              pontDerivedOCP.kappa q.1 ≤ q.2 ∧ pontDerivedOCP.rho1 ≤ q.2 ∧
              q.2 ≤ pontDerivedOCP.rho2 ∧
              ∀ j : Fin 1, (pontDerivedOCP.C *ᵥ q.1.ofLp) j ≤ pontDerivedOCP.d j } := by
        refine ⟨⟨-(u_star (1 / 2)).ofLp, by ext i; simp⟩, ?_, by norm_num [pontDerivedOCP],
          by norm_num [pontDerivedOCP], fun _ ↦ by simp [pontDerivedOCP]⟩
        simp [pontDerivedOCP]
      have hle := hmin_half hq_mem
      have hadj0 : adj (1 / 2) = 0 := by
        simp [adj, hη0]
      change inner ℝ (adj (1 / 2)) (u_star (1 / 2)) + p₀ * pontDerivedOCP.c (s_star (1 / 2)) ≤
        inner ℝ (adj (1 / 2)) 0 + p₀ * pontDerivedOCP.c 1 at hle
      rw [hadj0, inner_zero_left, inner_zero_left, zero_add, zero_add] at hle
      have hlt : p₀ * pontDerivedOCP.c 1 < p₀ * pontDerivedOCP.c (s_star (1 / 2)) := by
        dsimp [pontDerivedOCP, s_star]
        nlinarith [hp_pos]
      linarith
    refine ⟨ν.ofLp, ?_, ?_⟩
    · rw [Matrix.mul_one, hctrl]; exact Submodule.mem_top
    · rw [hη_eq]
      intro h0
      apply hν_ne
      have hnorm : ‖ν‖ ^ 2 = 0 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  obtain ⟨p₀, ν, hp₀, _, _, hη_trans, hZ_fin, _, _⟩ :=
    lossless_convexification_of_friend_isRelaxedOptimal pontDerivedOCP_isRegular 1 hsub hopt htrans
  have hη_ne : (fun i ↦ inner ℝ ν (pontDerivedOCP.rF.linear (EuclideanSpace.single i 1)) +
      p₀ * pontDerivedOCP.cF.linear (EuclideanSpace.single i 1)) ≠ 0 := by
    obtain ⟨z, _, hne⟩ := hη_trans
    intro h0; exact hne (by simp [h0])
  have hsat_all : ∀ t ∈ Icc 0 pontDerivedOCP.T,
      pontDerivedOCP.kappa (u_star t) = s_star t := fun t ht ↦ by
    change ‖u_star t‖ = s_star t
    have hs_nn : 0 ≤ s_star t := by dsimp [s_star]; linarith [ht.1]
    rw [← sq_eq_sq₀ (norm_nonneg _) hs_nn, EuclideanSpace.norm_sq_eq]
    simp [u_star, s_star, abs_of_nonneg (by linarith [ht.1] : 0 ≤ 2 + t)]
  have hopt_u : pontDerivedOCP.IsOptimalControl 0 u_star :=
    pontDerivedOCP.isOptimalControl_of_isRelaxedOptimal_of_ae_eq pontDerivedOCP_isRegular hopt
      (fun t ht ↦ by rw [hsat_all t ht]; exact (hfeas.2.2.2.2 t ht).1.1)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        hsat_all t (Ioc_subset_Icc_self ht))
  exact ⟨pontDerivedOCP, 0, u_star, s_star, p₀, _, pontDerivedOCP_isRegular, hrF_ne, rfl,
    hc_nl, hctrl, hopt, hp₀, hη_ne, by simpa using hZ_fin, hsat_all, hopt_u⟩

end Witnesses

end Papers.arxiv_2607_12109
