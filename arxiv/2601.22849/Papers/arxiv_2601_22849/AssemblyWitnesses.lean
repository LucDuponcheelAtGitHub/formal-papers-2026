module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dietz, Sebastian Albrecht,
   Gianluca Frison, Moritz Diehl, Armin Nurkanović, "Robust Rigid Body Assembly via
   Contact-Implicit Optimal Control with Exact Second-Order Derivatives", arXiv:2601.22849 (v1),
   https://arxiv.org/abs/2601.22849. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22849.DynamicsAndControl

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Positivity
import Papers.arxiv_2601_22849.BoxContactSymmetry

/-!
# Non-Degenerate Assembly Contact and OCP Feasibility Witnesses

Constructs concrete non-degenerate joint-hypothesis witnesses for the contact-dynamics and
multi-scenario optimal control predicates of Dietz, Albrecht, Frison, Diehl, and Nurkanović
(`arXiv:2601.22849v1`, CC BY 4.0) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- `exists_isContinuousContactTraj_witness`: non-degenerate trajectory for `\eqref{cls}`.
- `exists_isDiscreteContactStep_witness`: non-degenerate discrete time-step `\eqref{ts}`.
- `exists_assembly_ocp_relaxation_witness`: 2-scenario Scholtes-relaxed OCP
  `\eqref{discretizedOCP}`.
- `exists_assembly_ocp_smoothing_witness`: 2-scenario Scholtes-smoothed OCP
  `\eqref{discretizedOCP}` with strictly positive contact forces `λ_n > 0`.
-/

public section

namespace Papers.arxiv_2601_22849

open Matrix
open scoped Matrix

private lemma posDef_one_fin6 : (1 : Matrix (Fin 6) (Fin 6) ℝ).PosDef := by
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  exact Matrix.PosDef.one

@[reducible]
private noncomputable def witnessBoxSystem : AssemblySystem where
  nAct := 2
  nEnv := 2
  nPairs := 2
  actuated i := if i = 0 then mkBoxPolytope (fun _ ↦ 1) (![0, 0, 0], idQuat) else
    mkBoxPolytope (fun _ ↦ 1 / 2) (![1 / 2, 0, 0], idQuat)
  env j := if j = 0 then mkBoxPolytope (fun _ ↦ 1) (![4, 0, 0], idQuat) else
    mkBoxPolytope (fun _ ↦ 1) (![6, 0, 0], idQuat)
  pairs r := if r = 0 then (0, 0) else (1, 1)

private lemma witnessBoxSystem_actuated0 :
    witnessBoxSystem.actuated 0 = mkBoxPolytope (fun _ ↦ 1) (![0, 0, 0], idQuat) := rfl

private lemma witnessBoxSystem_actuated1 :
    witnessBoxSystem.actuated 1 = mkBoxPolytope (fun _ ↦ 1 / 2) (![1 / 2, 0, 0], idQuat) := rfl

private lemma witnessBoxSystem_env0 :
    witnessBoxSystem.env 0 = mkBoxPolytope (fun _ ↦ 1) (![4, 0, 0], idQuat) := rfl

private lemma witnessBoxSystem_env1 :
    witnessBoxSystem.env 1 = mkBoxPolytope (fun _ ↦ 1) (![6, 0, 0], idQuat) := rfl

private lemma witnessBoxSystem_pairs0 : witnessBoxSystem.pairs 0 = (0, 0) := rfl
private lemma witnessBoxSystem_pairs1 : witnessBoxSystem.pairs 1 = (1, 1) := rfl

private lemma isRegular_witnessBoxSystem : witnessBoxSystem.IsRegular := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · change (witnessBoxSystem.actuated 0).IsRegular
      rw [witnessBoxSystem_actuated0]
      exact isRegular_mkBoxPolytope (fun _ ↦ by norm_num) isUnitQuat_idQuat
    · change (witnessBoxSystem.actuated 1).IsRegular
      rw [witnessBoxSystem_actuated1]
      exact isRegular_mkBoxPolytope (fun _ ↦ by norm_num) isUnitQuat_idQuat
  · fin_cases j
    · change (witnessBoxSystem.env 0).IsRegular
      rw [witnessBoxSystem_env0]
      exact isRegular_mkBoxPolytope (fun _ ↦ by norm_num) isUnitQuat_idQuat
    · change (witnessBoxSystem.env 1).IsRegular
      rw [witnessBoxSystem_env1]
      exact isRegular_mkBoxPolytope (fun _ ↦ by norm_num) isUnitQuat_idQuat

private lemma one_le_witnessBoxSystem_pairSmoothSDF {τ : ℝ} (hτ : 0 < τ)
    (r : Fin witnessBoxSystem.nPairs) {ρ : Fin 3 → ℝ} (hρ : ρ 0 ≤ 1) :
    1 ≤ witnessBoxSystem.pairSmoothSDF τ r (ρ, idQuat) := by
  rw [AssemblySystem.pairSmoothSDF_def]
  fin_cases r
  · have hle := exactSDF_le_smoothSDF (isRegular_witnessBoxSystem.1 (witnessBoxSystem.pairs 0).1)
      (isRegular_witnessBoxSystem.2 (witnessBoxSystem.pairs 0).2) hτ (ρ, idQuat)
    have h := box_x_gap_le_exactSDF (fun _ ↦ 1) (fun _ ↦ 1) 0 4
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) ρ
    change (1 : ℝ) ≤ _ at *
    change _ ≤ smoothSDF (witnessBoxSystem.actuated (witnessBoxSystem.pairs 0).1)
      (witnessBoxSystem.env (witnessBoxSystem.pairs 0).2) τ (ρ, idQuat)
    rw [witnessBoxSystem_pairs0, witnessBoxSystem_actuated0, witnessBoxSystem_env0] at hle ⊢
    exact (by linarith : (1 : ℝ) ≤ exactSDF _ _ (ρ, idQuat)).trans hle
  · have hle := exactSDF_le_smoothSDF (isRegular_witnessBoxSystem.1 (witnessBoxSystem.pairs 1).1)
      (isRegular_witnessBoxSystem.2 (witnessBoxSystem.pairs 1).2) hτ (ρ, idQuat)
    have h := box_x_gap_le_exactSDF (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 2) 6
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) ρ
    change (1 : ℝ) ≤ _ at *
    change _ ≤ smoothSDF (witnessBoxSystem.actuated (witnessBoxSystem.pairs 1).1)
      (witnessBoxSystem.env (witnessBoxSystem.pairs 1).2) τ (ρ, idQuat)
    rw [witnessBoxSystem_pairs1, witnessBoxSystem_actuated1, witnessBoxSystem_env1] at hle ⊢
    exact (by linarith : (1 : ℝ) ≤ exactSDF _ _ (ρ, idQuat)).trans hle

/-- Non-vacuity witness for continuous-time contact dynamics `\eqref{cls}` on a 2-actuated,
2-environment, 2-pair regular box assembly moving smoothly along `+x` with `q 0 ≠ q 1`. -/
theorem exists_isContinuousContactTraj_witness :
    ∃ (sys : AssemblySystem) (M : Matrix (Fin 6) (Fin 6) ℝ) (τ : ℝ) (I : Set ℝ)
      (q : ℝ → Pose) (v : ℝ → Velocity) (U : ℝ → Fin 6 → ℝ) (lam : ℝ → Fin sys.nPairs → ℝ),
      2 ≤ sys.nAct ∧ 2 ≤ sys.nEnv ∧ 2 ≤ sys.nPairs ∧ sys.IsRegular ∧ 0 < τ ∧ Convex ℝ I ∧
      IsContinuousContactTraj sys M τ I q v U lam ∧ (∀ t ∈ I, IsUnitQuat (q t).2) ∧ q 0 ≠ q 1 := by
  let q : ℝ → Pose := fun t ↦ (![t, 0, 0], idQuat)
  let v : ℝ → Velocity := fun _ ↦ (![1, 0, 0], 0)
  refine ⟨witnessBoxSystem, 1, 1, Set.Icc 0 1, q, v, fun _ ↦ 0, fun _ _ ↦ 0,
    by decide, by decide, by decide, isRegular_witnessBoxSystem, zero_lt_one, convex_Icc 0 1,
    ⟨posDef_one_fin6, ?_, ?_, ?_⟩, fun _ _ ↦ isUnitQuat_idQuat, ?_⟩
  · intro t _
    have hq_map : kinematicMap (q t) *ᵥ velEquiv (v t) = poseEquiv (![1, 0, 0], 0) := by
      apply poseEquiv.symm.injective
      rw [poseEquiv.symm_apply_apply, poseEquiv_symm_kinematicMap_mulVec]
      simp [v, Matrix.mulVec_zero]
    rw [hq_map]
    have hq_fun : (fun s ↦ poseEquiv (q s)) = fun s ↦ poseEquiv (0, idQuat) +
        s • poseEquiv (![1, 0, 0], 0) := by
      refine funext fun s ↦ ?_
      rw [← map_smul, ← map_add]
      apply congrArg poseEquiv
      refine Prod.ext (funext fun j ↦ ?_) (by simp [q])
      fin_cases j <;> simp [q]
    rw [hq_fun]
    have hsmul : HasDerivAt (fun s : ℝ ↦ s • poseEquiv (![1, 0, 0], 0))
        (poseEquiv (![1, 0, 0], 0)) t := by
      simpa only [id_eq, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one, one_smul] using
        ((hasDerivAt_id t).hasFDerivAt.smul_const (poseEquiv (![1, 0, 0], 0))).hasDerivAt
    exact hsmul.const_add (poseEquiv (0, idQuat))
  · intro t _
    refine ⟨0, hasDerivAt_const t (velEquiv (![1, 0, 0], 0)), ?_⟩
    rw [Matrix.mulVec_zero, zero_add, show (fun _ : Fin witnessBoxSystem.nPairs ↦ (0 : ℝ)) = 0
      from rfl, Matrix.mulVec_zero]
  · intro t ht
    rw [Complementarity.isNCPSolution_iff]
    refine ⟨fun _ ↦ le_rfl, fun l ↦ ?_, fun _ ↦ zero_mul _⟩
    exact le_trans zero_le_one (one_le_witnessBoxSystem_pairSmoothSDF zero_lt_one l ht.2)
  · intro h; exact absurd (congrArg (fun p : Pose ↦ p.1 0) h) (by norm_num [q])

/-- Non-vacuity witness for discrete-time semi-implicit Euler contact step `\eqref{ts}` with
nonzero initial velocity `v₀ ≠ 0` and nonzero control wrench `U ≠ 0`. -/
theorem exists_isDiscreteContactStep_witness :
    ∃ (sys : AssemblySystem) (M : Matrix (Fin 6) (Fin 6) ℝ) (τ Δt : ℝ)
      (q₀ : Pose) (v₀ : Velocity) (U : Fin 6 → ℝ) (q₁ : Pose) (v₁ : Velocity)
      (lam₁ : Fin sys.nPairs → ℝ),
      2 ≤ sys.nAct ∧ 2 ≤ sys.nEnv ∧ 2 ≤ sys.nPairs ∧ sys.IsRegular ∧ M.PosDef ∧
      0 < τ ∧ 0 < Δt ∧ v₀ ≠ 0 ∧ U ≠ 0 ∧
      IsDiscreteContactStep sys M τ Δt q₀ v₀ U q₁ v₁ lam₁ := by
  let q₀ : Pose := (0, idQuat)
  let v₀ : Velocity := (![-1, 0, 0], 0)
  let U : Fin 6 → ℝ := velEquiv (![25, 0, 0], 0)
  refine ⟨witnessBoxSystem, 1, 1, 1 / 25, q₀, v₀, U, q₀, 0, 0,
    by decide, by decide, by decide, isRegular_witnessBoxSystem, posDef_one_fin6,
    zero_lt_one, by norm_num,
    fun h ↦ absurd (congrArg (fun p : Velocity ↦ p.1 0) h) (by norm_num [v₀]),
    fun h ↦ absurd (congrFun h 0) (by
      rw [show U = velEquiv (![25, 0, 0], 0) from rfl,
        show (0 : Fin 6) = Fin.castAdd 3 0 from rfl, velEquiv_castAdd]; norm_num),
    ⟨by simp [velEquiv.map_zero], ?_, ?_⟩⟩
  · simp only [Matrix.one_mulVec, velEquiv.map_zero, zero_sub, Matrix.mulVec_zero, add_zero]
    ext i
    rw [show (-velEquiv v₀) i = (-velEquiv v₀) i from rfl, ← map_neg]
    have hneg : (-v₀ : Velocity) = (![1, 0, 0], 0) :=
      Prod.ext (funext fun d ↦ by fin_cases d <;> simp [v₀]) (funext fun _ ↦ neg_zero)
    rw [hneg, velEquiv_xAxis_apply, show U = velEquiv (![25, 0, 0], 0) from rfl,
      Pi.smul_apply, smul_eq_mul, velEquiv_xAxis_apply]
    split_ifs <;> simp
  · rw [Complementarity.isNCPSolution_iff]
    refine ⟨fun _ ↦ le_rfl, fun l ↦ ?_, fun _ ↦ zero_mul _⟩
    have hn : poseNormalize q₀ = (0, idQuat) := by
      rw [poseNormalize_def, quatNormalize_of_isUnitQuat isUnitQuat_idQuat]
    rw [hn, velEquiv.map_zero, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero]
    exact le_trans zero_le_one (one_le_witnessBoxSystem_pairSmoothSDF zero_lt_one l (by simp))

@[reducible]
private noncomputable def witnessOCP (mode : ComplementarityMode)
    (imp : IsotropicImpedanceParams) (dt : ℝ) (qHat : Fin 2 → Pose) (xInit : RigidPhase) :
    ScenarioOCP where
  sys := witnessBoxSystem; mass := 1; imp := imp
  weights := ⟨1, 1 / 10, 10000, 1000, 1, 1 / 10, 100, 10⟩
  horizon := 2; nScen := 2; qHat := qHat; xInit := xInit
  xGoal := ((![2, 0, 0], idQuat), (0, 0)); dt := dt; mode := mode

private lemma isValid_witnessOCP (mode : ComplementarityMode) {imp : IsotropicImpedanceParams}
    (himp : imp.IsValid) {dt : ℝ} (hdt : 0 < dt) {qHat : Fin 2 → Pose}
    (hqHat : ∀ l, IsUnitQuat (qHat l).2) {xInit : RigidPhase} (hxInit : IsUnitQuat xInit.1.2) :
    (witnessOCP mode imp dt qHat xInit).IsValid := by
  rw [ScenarioOCP.isValid_def, OCPCostWeights.isNonneg_iff]
  refine ⟨isRegular_witnessBoxSystem, posDef_one_fin6, himp, ?_, hdt, Nat.zero_lt_succ 1,
    Nat.zero_lt_succ 1, hqHat, hxInit, isUnitQuat_idQuat⟩
  change 0 ≤ (1 : ℝ) ∧ 0 ≤ (1 / 10 : ℝ) ∧ 0 ≤ (10000 : ℝ) ∧ 0 ≤ (1000 : ℝ) ∧
    0 ≤ (1 : ℝ) ∧ 0 ≤ (1 / 10 : ℝ) ∧ 0 ≤ (100 : ℝ) ∧ 0 ≤ (10 : ℝ)
  norm_num

private noncomputable def pairNormal0 (r : Fin witnessBoxSystem.nPairs) (ρ₀ : ℝ) : ℝ :=
  mappedContactNormal (witnessBoxSystem.actuated (witnessBoxSystem.pairs r).1)
    (witnessBoxSystem.env (witnessBoxSystem.pairs r).2) 1 (![ρ₀, 0, 0], idQuat) 0

private lemma witness_pairNormal_props (ρ₀ : ℝ) :
    (∀ r j, j ≠ 0 → mappedContactNormal (witnessBoxSystem.actuated (witnessBoxSystem.pairs r).1)
      (witnessBoxSystem.env (witnessBoxSystem.pairs r).2) 1 (![ρ₀, 0, 0], idQuat) j = 0) ∧
    (∀ r, |pairNormal0 r ρ₀| ≤ 2) := by
  refine ⟨fun r j hj ↦ ?_, fun r ↦ ?_⟩
  · fin_cases r
    · change mappedContactNormal (witnessBoxSystem.actuated (witnessBoxSystem.pairs 0).1)
        (witnessBoxSystem.env (witnessBoxSystem.pairs 0).2) 1 (![ρ₀, 0, 0], idQuat) j = 0
      rw [witnessBoxSystem_pairs0, witnessBoxSystem_actuated0, witnessBoxSystem_env0]
      exact box_xAxis_normal_eq_zero (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 0 4 ρ₀
        zero_lt_one hj
    · change mappedContactNormal (witnessBoxSystem.actuated (witnessBoxSystem.pairs 1).1)
        (witnessBoxSystem.env (witnessBoxSystem.pairs 1).2) 1 (![ρ₀, 0, 0], idQuat) j = 0
      rw [witnessBoxSystem_pairs1, witnessBoxSystem_actuated1, witnessBoxSystem_env1]
      exact box_xAxis_normal_eq_zero (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (1 / 2) 6 ρ₀
        zero_lt_one hj
  · fin_cases r
    · change |pairNormal0 0 ρ₀| ≤ 2
      rw [pairNormal0, witnessBoxSystem_pairs0, witnessBoxSystem_actuated0, witnessBoxSystem_env0]
      change |((kinematicMap (![ρ₀, 0, 0], idQuat))ᵀ *ᵥ contactNormalApprox
        (mkBoxPolytope (fun _ ↦ 1) (![0, 0, 0], idQuat))
        (mkBoxPolytope (fun _ ↦ 1) (![4, 0, 0], idQuat)) 1 (![ρ₀, 0, 0], idQuat))
        (Fin.castAdd 3 0)| ≤ 2
      rw [box_xAxis_normal_castAdd]
      exact abs_boxContactNormal_zero_le_two (fun _ ↦ 1) 0 (fun _ ↦ by norm_num)
        (isRegular_mkBoxPolytope (fun _ ↦ by norm_num) isUnitQuat_idQuat) zero_lt_one _
    · change |pairNormal0 1 ρ₀| ≤ 2
      rw [pairNormal0, witnessBoxSystem_pairs1, witnessBoxSystem_actuated1, witnessBoxSystem_env1]
      change |((kinematicMap (![ρ₀, 0, 0], idQuat))ᵀ *ᵥ contactNormalApprox
        (mkBoxPolytope (fun _ ↦ 1 / 2) (![1 / 2, 0, 0], idQuat))
        (mkBoxPolytope (fun _ ↦ 1) (![6, 0, 0], idQuat)) 1 (![ρ₀, 0, 0], idQuat))
        (Fin.castAdd 3 0)| ≤ 2
      rw [box_xAxis_normal_castAdd]
      exact abs_boxContactNormal_zero_le_two (fun _ ↦ 1 / 2) (1 / 2) (fun _ ↦ by norm_num)
        (isRegular_mkBoxPolytope (fun _ ↦ by norm_num) isUnitQuat_idQuat) zero_lt_one _

private lemma abs_witness_mappedNormal_zero_le_two (r : Fin witnessBoxSystem.nPairs)
    (ρ : Fin 3 → ℝ) :
    |mappedContactNormal (witnessBoxSystem.actuated (witnessBoxSystem.pairs r).1)
      (witnessBoxSystem.env (witnessBoxSystem.pairs r).2) 1 (ρ, idQuat) 0| ≤ 2 := by
  fin_cases r
  · change |mappedContactNormal (witnessBoxSystem.actuated (witnessBoxSystem.pairs 0).1)
      (witnessBoxSystem.env (witnessBoxSystem.pairs 0).2) 1 (ρ, idQuat) 0| ≤ 2
    rw [witnessBoxSystem_pairs0, witnessBoxSystem_actuated0, witnessBoxSystem_env0,
      mappedContactNormal_def, show (0 : Fin 6) = Fin.castAdd 3 0 from rfl,
      box_xAxis_normal_castAdd]
    exact abs_boxContactNormal_zero_le_two (fun _ ↦ 1) 0 (fun _ ↦ by norm_num)
      (isRegular_mkBoxPolytope (fun _ ↦ by norm_num) isUnitQuat_idQuat) zero_lt_one ρ
  · change |mappedContactNormal (witnessBoxSystem.actuated (witnessBoxSystem.pairs 1).1)
      (witnessBoxSystem.env (witnessBoxSystem.pairs 1).2) 1 (ρ, idQuat) 0| ≤ 2
    rw [witnessBoxSystem_pairs1, witnessBoxSystem_actuated1, witnessBoxSystem_env1,
      mappedContactNormal_def, show (0 : Fin 6) = Fin.castAdd 3 0 from rfl,
      box_xAxis_normal_castAdd]
    exact abs_boxContactNormal_zero_le_two (fun _ ↦ 1 / 2) (1 / 2) (fun _ ↦ by norm_num)
      (isRegular_mkBoxPolytope (fun _ ↦ by norm_num) isUnitQuat_idQuat) zero_lt_one ρ

private lemma statePerturbInv_transOffset_smul (ρ : Fin 3 → ℝ) (v₀ : Velocity)
    (c : ℝ) (v : Fin 3 → ℝ) :
    statePerturbInv ((ρ, idQuat), v₀) (transOffsetPose c v) = ((ρ - c • v, idQuat), v₀) := by
  rw [statePerturbInv_def, posePerturbInv_def, transOffsetPose_def, quatInv_idQuat,
    quatMul_idQuat, quatRot_idQuat, Matrix.one_mulVec]

/-- Non-vacuity witness for Scholtes-relaxed multi-scenario OCP `\eqref{discretizedOCP}` on a
2-actuated, 2-environment, 2-pair regular box assembly with `horizon = 2`, `nScen = 2`, distinct
scenario offsets, and non-constant trajectories. -/
theorem exists_assembly_ocp_relaxation_witness :
    ∃ (ocp : ScenarioOCP) (σ τ : ℝ) (traj : OCPTrajectory ocp),
      ocp.mode = .relaxation ∧ ocp.IsValid ∧ 0 < σ ∧ 0 < τ ∧
      2 ≤ ocp.sys.nAct ∧ 2 ≤ ocp.sys.nEnv ∧ 2 ≤ ocp.sys.nPairs ∧
      2 ≤ ocp.horizon ∧ 2 ≤ ocp.nScen ∧ traj.xRef 0 ≠ traj.xRef 1 ∧
      (∃ l₀ l₁ : Fin ocp.nScen, l₀ ≠ l₁ ∧ ocp.qHat l₀ ≠ ocp.qHat l₁ ∧
        traj.xComp l₀ 0 ≠ traj.xComp l₁ 0) ∧
      IsFeasibleOCP ocp σ τ traj ∧
      ∀ l k r, 0 < ocp.sys.pairSmoothSDF τ r (poseNormalize (traj.xComp l k).1) := by
  let qHat : Fin 2 → Pose := ![transOffsetPose (1 / 50) ![1, 0, 0],
    transOffsetPose (1 / 50) ![0, 1, 0]]
  let vC : Velocity := (![1, 0, 0], 0)
  let ocp := witnessOCP .relaxation ⟨50, 5, 1, 1⟩ (1 / 25) qHat (idPose, vC)
  have hvalid : ocp.IsValid := isValid_witnessOCP .relaxation
    ((IsotropicImpedanceParams.isValid_iff _).mpr ⟨by norm_num, by norm_num⟩) (by norm_num)
    (fun l ↦ by fin_cases l <;> exact isUnitQuat_transOffsetPose _ _) isUnitQuat_idQuat
  let xRef : Fin 3 → RigidPhase := fun k ↦ ((![(k.1 : ℝ) * (1 / 25), 0, 0], idQuat), vC)
  let xComp : Fin 2 → Fin 3 → RigidPhase := fun l k ↦ statePerturbInv (xRef k) (qHat l)
  let traj : OCPTrajectory ocp := { xComp := xComp, xRef := xRef, lam := fun _ _ _ ↦ 0 }
  have hxcomp_eq : ∀ (l : Fin 2) (k : Fin 3),
      xComp l k = (((xRef k).1.1 - (qHat l).1, idQuat), vC) := fun l k ↦ by
    fin_cases l
    · exact statePerturbInv_transOffset_smul _ vC (1 / 50) ![1, 0, 0]
    · exact statePerturbInv_transOffset_smul _ vC (1 / 50) ![0, 1, 0]
  have hx0_le : ∀ (l : Fin 2) (k : Fin 3), (xComp l k).1.1 0 ≤ 1 := fun l k ↦ by
    have hk2 : (k.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
    rw [hxcomp_eq]
    fin_cases l <;> norm_num [xRef, qHat, transOffsetPose_def] <;> linarith
  have hnorm_eq : ∀ (l : Fin 2) (k : Fin 3),
      poseNormalize (xComp l k).1 = ((xComp l k).1.1, idQuat) := fun l k ↦ by
    rw [poseNormalize_def, show (xComp l k).1.2 = idQuat by rw [hxcomp_eq],
      quatNormalize_of_isUnitQuat isUnitQuat_idQuat]
  have hgap : ∀ (l : Fin 2) (k : Fin 3) (r : Fin 2),
      0 < witnessBoxSystem.pairSmoothSDF 1 r (poseNormalize (xComp l k).1) := fun l k r ↦ by
    rw [hnorm_eq]
    exact lt_of_lt_of_le zero_lt_one
      (one_le_witnessBoxSystem_pairSmoothSDF zero_lt_one r (hx0_le l k))
  have hkin_ref : ∀ k : Fin 2, poseEquiv (xRef k.succ).1 =
      poseEquiv (xRef k.castSucc).1 + (1 / 25 : ℝ) • (kinematicMap (xRef k.castSucc).1 *ᵥ
        velEquiv (xRef k.succ).2) := fun k ↦ by
    fin_cases k
    · exact xAxis_pose_step _ _ _ 1 (1 / 25) (by norm_num)
    · exact xAxis_pose_step _ _ _ 1 (1 / 25) (by norm_num)
  have hx0 : xRef 0 = ocp.xInit := by
    ext i <;> fin_cases i <;> simp [xRef, ocp, idPose_def, idPos_def]
  have hfeas : IsFeasibleOCP ocp 1 1 traj := by
    refine ⟨hx0, hkin_ref, fun l ↦ by
        change statePerturbInv (xRef 0) (qHat l) = statePerturbInv ocp.xInit (ocp.qHat l)
        rw [hx0],
      fun l k ↦ ?_⟩
    have hqHat_nz : (qHat l).2 ≠ 0 := by
      fin_cases l <;> exact ne_zero_of_isUnitQuat (isUnitQuat_transOffsetPose _ _)
    have hU : scenarioImpedanceInput ocp traj l k = 0 := by
      change impedanceWrench ocp.imp (xRef k.succ)
        (statePerturb (statePerturbInv (xRef k.succ) (qHat l)) (qHat l)) = 0
      rw [statePerturb_statePerturbInv _ hqHat_nz]
      exact impedanceWrench_self ocp.imp (by simp [xRef, ne_zero_of_isUnitQuat isUnitQuat_idQuat])
    have hstep : poseEquiv (xComp l k.succ).1 = poseEquiv (xComp l k.castSucc).1 +
        (1 / 25 : ℝ) • (kinematicMap (xComp l k.succ).1 *ᵥ velEquiv (xComp l k.succ).2) := by
      apply poseEquiv.symm.injective
      rw [poseEquiv.symm_apply_apply, map_add, map_smul, poseEquiv.symm_apply_apply,
        poseEquiv_symm_kinematicMap_mulVec, hxcomp_eq, hxcomp_eq]
      refine Prod.ext (funext fun i ↦ ?_) (by simp [vC, Matrix.mulVec_zero])
      fin_cases i
      · change (![((k.succ : ℕ) : ℝ) * (1 / 25), 0, 0] - (qHat l).1) 0 =
          ((![(k.castSucc : ℝ) * (1 / 25), 0, 0] - (qHat l).1) +
            (1 / 25 : ℝ) • (![1, 0, 0] : Fin 3 → ℝ)) 0
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_castSucc]
        ring
      · change (![((k.succ : ℕ) : ℝ) * (1 / 25), 0, 0] - (qHat l).1) 1 =
          ((![(k.castSucc : ℝ) * (1 / 25), 0, 0] - (qHat l).1) +
            (1 / 25 : ℝ) • (![1, 0, 0] : Fin 3 → ℝ)) 1
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, add_zero]
      · change (![((k.succ : ℕ) : ℝ) * (1 / 25), 0, 0] - (qHat l).1) 2 =
          ((![(k.castSucc : ℝ) * (1 / 25), 0, 0] - (qHat l).1) +
            (1 / 25 : ℝ) • (![1, 0, 0] : Fin 3 → ℝ)) 2
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          show (![1, 0, 0] : Fin 3 → ℝ) 2 = 0 from rfl, mul_zero, add_zero]
        rfl
    constructor
    · ext (i | j | r)
      · change (poseEquiv (xComp l k.succ).1 - (poseEquiv (xComp l k.castSucc).1 +
          (1 / 25 : ℝ) • (kinematicMap (xComp l k.succ).1 *ᵥ velEquiv (xComp l k.succ).2))) i = 0
        rw [hstep, sub_self, Pi.zero_apply]
      · change ((1 : Matrix (Fin 6) (Fin 6) ℝ) *ᵥ
            (velEquiv (xComp l k.succ).2 - velEquiv (xComp l k.castSucc).2) -
          (1 / 25 : ℝ) • (scenarioImpedanceInput ocp traj l k +
            (mappedNormalMatrix witnessBoxSystem 1
              (poseNormalize (xComp l k.castSucc).1))ᵀ *ᵥ (0 : Fin 2 → ℝ))) j = 0
        simp [hxcomp_eq, hU]
      · change contactDynEqMap ocp.sys ocp.mass .relaxation 1 1 ocp.dt
            (traj.xComp l k.castSucc) (traj.xComp l k.succ) (scenarioImpedanceInput ocp traj l k)
            (traj.lam l k) (Sum.inr (Sum.inr r)) = 0
        rw [contactDynEqMap_inr_inr]
    · rintro (r | r | r)
      · change -discreteContactGap witnessBoxSystem 1 (1 / 25) (xComp l k.castSucc).1
          (xComp l k.succ).2 r ≤ 0
        rw [discreteContactGap_def, neg_nonpos]
        have hdot : (mappedNormalMatrix witnessBoxSystem 1
            (poseNormalize (xComp l k.castSucc).1) *ᵥ velEquiv (xComp l k.succ).2) r =
            mappedContactNormal (witnessBoxSystem.actuated (witnessBoxSystem.pairs r).1)
              (witnessBoxSystem.env (witnessBoxSystem.pairs r).2) 1
              ((xComp l k.castSucc).1.1, idQuat) 0 := by
          rw [mappedNormalMatrix_mulVec_apply, show (xComp l k.succ).2 = vC by rw [hxcomp_eq],
            hnorm_eq, show vC = (![1, 0, 0], 0) from rfl, velEquiv_xAxis_dot, mul_one]
        rw [hdot, hnorm_eq]
        have h1 := one_le_witnessBoxSystem_pairSmoothSDF zero_lt_one r (hx0_le l k.castSucc)
        have h2 := (abs_le.mp (abs_witness_mappedNormal_zero_le_two r (xComp l k.castSucc).1.1)).1
        change 0 ≤ witnessBoxSystem.pairSmoothSDF 1 r ((xComp l k.castSucc).1.1, idQuat) +
          (1 / 25 : ℝ) * mappedContactNormal
            (witnessBoxSystem.actuated (witnessBoxSystem.pairs r).1)
            (witnessBoxSystem.env (witnessBoxSystem.pairs r).2) 1
            ((xComp l k.castSucc).1.1, idQuat) 0
        linarith
      · simp [contactDynIneqMap_inr_inl, traj]
      · change discreteContactGap _ _ _ _ _ _ * (0 : ℝ) - 1 ≤ 0
        norm_num
  refine ⟨ocp, 1, 1, traj, rfl, hvalid, zero_lt_one, zero_lt_one, le_rfl, le_rfl, le_rfl,
    le_rfl, le_rfl,
    fun h ↦ absurd (congrArg (fun x : RigidPhase ↦ x.1.1 0) h) (by norm_num [traj, xRef]),
    ⟨(0 : Fin 2), (1 : Fin 2), by decide,
      fun h ↦ absurd (congrArg (fun p : Pose ↦ p.1 0) h) (by
        simp [ocp, qHat, transOffsetPose_def]),
      fun h ↦ by
        have hx := congrArg (fun x : RigidPhase ↦ x.1.1 0) h
        change (xComp 0 0).1.1 0 = (xComp 1 0).1.1 0 at hx
        rw [hxcomp_eq 0 0, hxcomp_eq 1 0] at hx
        norm_num [qHat, transOffsetPose_def] at hx⟩,
    hfeas, fun l k r ↦ hgap l k r⟩

/-- Non-vacuity witness for Scholtes-smoothed multi-scenario OCP `\eqref{discretizedOCP}` on a
2-actuated, 2-environment, 2-pair regular box assembly with `horizon = 2`, `nScen = 2`, distinct
scenario offsets, and strictly positive contact forces `λ_n > 0`. -/
theorem exists_assembly_ocp_smoothing_witness :
    ∃ (ocp : ScenarioOCP) (σ τ : ℝ) (traj : OCPTrajectory ocp),
      ocp.mode = .smoothing ∧ ocp.IsValid ∧ 0 < σ ∧ 0 < τ ∧
      2 ≤ ocp.sys.nAct ∧ 2 ≤ ocp.sys.nEnv ∧ 2 ≤ ocp.sys.nPairs ∧
      2 ≤ ocp.horizon ∧ 2 ≤ ocp.nScen ∧ (∃ l₀ l₁ : Fin ocp.nScen, l₀ ≠ l₁ ∧
        ocp.qHat l₀ ≠ ocp.qHat l₁) ∧
      IsFeasibleOCP ocp σ τ traj ∧ ∀ l k r, 0 < traj.lam l k r := by
  let qHat : Fin 2 → Pose := ![transOffsetPose (1 / 50) ![1, 0, 0],
    transOffsetPose (-1 / 50) ![1, 0, 0]]
  let ocp := witnessOCP .smoothing ⟨50, 5, 0, 0⟩ (1 / 100) qHat (idPose, (0, 0))
  have hvalid : ocp.IsValid := isValid_witnessOCP .smoothing
    ((IsotropicImpedanceParams.isValid_iff _).mpr ⟨by norm_num, by norm_num⟩) (by norm_num)
    (fun l ↦ by fin_cases l <;> exact isUnitQuat_transOffsetPose _ _) isUnitQuat_idQuat
  let σ : ℝ := 1 / 100
  let g₀ : Fin 2 → ℝ := fun r ↦ witnessBoxSystem.pairSmoothSDF 1 r (![-1 / 50, 0, 0], idQuat)
  have hg₀ : ∀ r, 1 ≤ g₀ r := fun r ↦
    one_le_witnessBoxSystem_pairSmoothSDF zero_lt_one r (by norm_num)
  let F0x : ℝ := -∑ r : Fin 2, (σ / g₀ r) * pairNormal0 r (-1 / 50)
  have hF0x : |F0x| ≤ 1 / 25 := by
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ r : Fin 2, |(σ / g₀ r) * pairNormal0 r (-1 / 50)| ≤ 1 / 50 := fun r ↦ by
      have hgpos : 0 < g₀ r := by linarith [hg₀ r]
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < σ), abs_of_pos hgpos]
      have hdiv : σ / g₀ r ≤ 1 / 100 := by rw [div_le_iff₀ hgpos]; nlinarith [hg₀ r]
      nlinarith [(witness_pairNormal_props (-1 / 50)).2 r, abs_nonneg (pairNormal0 r (-1 / 50))]
    have hs := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hterm r
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have hg₁₀ : ∀ r, 1 ≤ witnessBoxSystem.pairSmoothSDF 1 r (![1 / 50, 0, 0], idQuat) := fun r ↦
    one_le_witnessBoxSystem_pairSmoothSDF zero_lt_one r (by norm_num)
  obtain ⟨u₀, hu₀, hgap₁₀_pos, hvel₁₀⟩ := exists_smooth_x_step (by norm_num : |(0 : ℝ)| ≤ 1)
    hF0x hg₁₀ (witness_pairNormal_props (1 / 50)).2
  let ρ₁₁ : ℝ := 1 / 50 + (1 / 100) * u₀
  have hρ₁₁_le : (![ρ₁₁, 0, 0] : Fin 3 → ℝ) 0 ≤ 1 := by
    simp only [Matrix.cons_val_zero]; dsimp [ρ₁₁]; linarith [hu₀.2]
  have hg₁₁ : ∀ r, 1 ≤ witnessBoxSystem.pairSmoothSDF 1 r (![ρ₁₁, 0, 0], idQuat) := fun r ↦
    one_le_witnessBoxSystem_pairSmoothSDF zero_lt_one r hρ₁₁_le
  obtain ⟨u₁, hu₁, hgap₁₁_pos, hvel₁₁⟩ := exists_smooth_x_step
    (abs_le.mpr hu₀) hF0x hg₁₁ (witness_pairNormal_props ρ₁₁).2
  let ρ₁₂ : ℝ := ρ₁₁ + (1 / 100) * u₁
  let xRef : Fin 3 → RigidPhase := ![(idPose, (0, 0)),
    ((![F0x / 50, 0, 0], idQuat), (![2 * F0x, 0, 0], 0)),
    ((![F0x / 50, 0, 0], idQuat), (0, 0))]
  let xComp0 : RigidPhase := ((![-1 / 50, 0, 0], idQuat), (0, 0))
  let xComp1 : Fin 3 → RigidPhase := ![((![1 / 50, 0, 0], idQuat), (0, 0)),
    ((![ρ₁₁, 0, 0], idQuat), (![u₀, 0, 0], 0)), ((![ρ₁₂, 0, 0], idQuat), (![u₁, 0, 0], 0))]
  let lam0 : Fin 2 → ℝ := fun r ↦ σ / g₀ r
  let lam1 : Fin 2 → Fin 2 → ℝ := fun k r ↦
    σ / (witnessBoxSystem.pairSmoothSDF 1 r (![if k = 0 then 1 / 50 else ρ₁₁, 0, 0], idQuat) +
      (1 / 100) * (if k = 0 then u₀ else u₁) *
      pairNormal0 r (if k = 0 then 1 / 50 else ρ₁₁))
  let xComp : Fin 2 → Fin 3 → RigidPhase := fun l k ↦ if l = 0 then xComp0 else xComp1 k
  let lam : Fin 2 → Fin 2 → Fin 2 → ℝ := fun l k ↦ if l = 0 then lam0 else lam1 k
  let traj : OCPTrajectory ocp := { xComp := xComp, xRef := xRef, lam := lam }
  have hlam_pos : ∀ (l : Fin 2) (k : Fin 2) (r : Fin 2), 0 < lam l k r := fun l k r ↦ by
    fin_cases l
    · exact div_pos (by norm_num [σ]) (by linarith [hg₀ r])
    · fin_cases k
      · exact div_pos (by norm_num [σ]) (hgap₁₀_pos r)
      · exact div_pos (by norm_num [σ]) (hgap₁₁_pos r)
  have hkin_ref : ∀ k : Fin 2, poseEquiv (xRef k.succ).1 =
      poseEquiv (xRef k.castSucc).1 + (1 / 100 : ℝ) • (kinematicMap (xRef k.castSucc).1 *ᵥ
        velEquiv (xRef k.succ).2) := fun k ↦ by
    fin_cases k
    · change poseEquiv (![F0x / 50, 0, 0], idQuat) = poseEquiv idPose +
        (1 / 100 : ℝ) • (kinematicMap idPose *ᵥ velEquiv (![2 * F0x, 0, 0], 0))
      rw [idPose_def, idPos_def, show (0 : Fin 3 → ℝ) = ![0, 0, 0] from funext fun d ↦ by
        fin_cases d <;> rfl]
      exact xAxis_pose_step 0 (F0x / 50) 0 (2 * F0x) (1 / 100) (by ring)
    · change poseEquiv (![F0x / 50, 0, 0], idQuat) = poseEquiv (![F0x / 50, 0, 0], idQuat) +
        (1 / 100 : ℝ) • (kinematicMap (![F0x / 50, 0, 0], idQuat) *ᵥ velEquiv (0, 0))
      rw [show ((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) = (0 : Velocity) from rfl,
        velEquiv.map_zero, Matrix.mulVec_zero, smul_zero, add_zero]
  have hfeas : IsFeasibleOCP ocp σ 1 traj := by
    refine ⟨rfl, hkin_ref, fun l ↦ ?_, fun l k ↦ ?_⟩
    · fin_cases l
      · change xComp0 = statePerturbInv (idPose, (0, 0)) (qHat 0)
        rw [idPose_def, show qHat 0 = transOffsetPose (1 / 50) ![1, 0, 0] from rfl,
          statePerturbInv_transOffset_smul _ (0, 0)]
        ext i <;> fin_cases i
        · simp [xComp0, idPos_def]; norm_num
        all_goals simp [xComp0, idPos_def]
      · change xComp1 0 = statePerturbInv (idPose, (0, 0)) (qHat 1)
        rw [idPose_def, show qHat 1 = transOffsetPose (-1 / 50) ![1, 0, 0] from rfl,
          statePerturbInv_transOffset_smul _ (0, 0)]
        ext i <;> fin_cases i
        · simp [xComp1, idPos_def]; norm_num
        all_goals simp [xComp1, idPos_def]
    · have hnorm_x : ∀ ρ₀ : ℝ, poseNormalize (![ρ₀, 0, 0], idQuat) = (![ρ₀, 0, 0], idQuat) :=
        fun ρ₀ ↦ by rw [poseNormalize_def, quatNormalize_of_isUnitQuat isUnitQuat_idQuat]
      have hN_sum : ∀ ρ₀ : ℝ, ∀ f : Fin 2 → ℝ, ∀ j : Fin 6,
          ((mappedNormalMatrix witnessBoxSystem 1 (![ρ₀, 0, 0], idQuat))ᵀ *ᵥ f) j =
            if j = 0 then ∑ r : Fin 2, f r * pairNormal0 r ρ₀ else 0 := fun ρ₀ f j ↦ by
        rw [mappedNormalMatrix_transpose_mulVec]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs with hj
        · subst hj; rfl
        · exact Finset.sum_eq_zero fun r _ ↦ by
            rw [(witness_pairNormal_props ρ₀).1 r j hj, mul_zero]
      have himp_x : ∀ (xr xc : ℝ) (vr vc : Velocity),
          impedanceWrench ocp.imp ((![xr, 0, 0], idQuat), vr)
            ((![xc, 0, 0], idQuat), vc) = ![50 * (xr - xc), 0, 0, 0, 0, 0] := fun xr xc vr vc ↦ by
        ext j; fin_cases j
        · change (impedanceWrench ocp.imp _ _) (Fin.castAdd 3 (0 : Fin 3)) = 50 * (xr - xc)
          rw [impedanceWrench_castAdd]; simp [ocp]
        · change (impedanceWrench ocp.imp _ _) (Fin.castAdd 3 (1 : Fin 3)) = 0
          rw [impedanceWrench_castAdd]; simp [ocp]
        · change (impedanceWrench ocp.imp _ _) (Fin.castAdd 3 (2 : Fin 3)) = 0
          rw [impedanceWrench_castAdd]; simp [ocp]
        · change (impedanceWrench ocp.imp _ _) (Fin.natAdd 3 (0 : Fin 3)) = 0
          rw [Fin.natAdd_eq_addNat, impedanceWrench_natAdd]; simp [ocp, idQuat_def]
        · change (impedanceWrench ocp.imp _ _) (Fin.natAdd 3 (1 : Fin 3)) = 0
          rw [Fin.natAdd_eq_addNat, impedanceWrench_natAdd]; simp [ocp, idQuat_def]
        · change (impedanceWrench ocp.imp _ _) (Fin.natAdd 3 (2 : Fin 3)) = 0
          rw [Fin.natAdd_eq_addNat, impedanceWrench_natAdd]; simp [ocp, idQuat_def]
      fin_cases l
      · have hU0 : scenarioImpedanceInput ocp traj 0 k = ![F0x, 0, 0, 0, 0, 0] := by
          have hx1 : (traj.xRef k.succ).1 = (![F0x / 50, 0, 0], idQuat) := by fin_cases k <;> rfl
          have hp0 : (statePerturb xComp0 (qHat 0)).1 = (![0, 0, 0], idQuat) := by
            ext i
            · fin_cases i
              · simp [xComp0, statePerturb_def, posePerturb_def, qHat, transOffsetPose_def]
                norm_num
              all_goals simp [xComp0, statePerturb_def, posePerturb_def, qHat, transOffsetPose_def]
            · simp [xComp0, statePerturb_def, posePerturb_def, qHat, transOffsetPose_def]
          change impedanceWrench ocp.imp (traj.xRef k.succ)
            (statePerturb xComp0 (qHat 0)) = _
          rw [show traj.xRef k.succ = ((traj.xRef k.succ).1, (traj.xRef k.succ).2) from rfl,
            show statePerturb xComp0 (qHat 0) =
              ((statePerturb xComp0 (qHat 0)).1, (statePerturb xComp0 (qHat 0)).2) from rfl,
            hx1, hp0, himp_x]
          ext j; fin_cases j <;> simp; ring
        have hgap0 : ∀ r, discreteContactGap witnessBoxSystem 1 (1 / 100) xComp0.1 (0, 0) r =
            g₀ r := fun r ↦ by
          rw [discreteContactGap_def, show xComp0.1 = (![-1 / 50, 0, 0], idQuat) from rfl, hnorm_x,
            show velEquiv ((0, 0) : Velocity) = 0 from velEquiv.map_zero, Matrix.mulVec_zero,
            Pi.zero_apply, mul_zero, add_zero]
        constructor
        · ext (i | j | r)
          · change (poseEquiv xComp0.1 - (poseEquiv xComp0.1 +
              (1 / 100 : ℝ) • (kinematicMap xComp0.1 *ᵥ velEquiv xComp0.2))) i = 0
            simp [xComp0, show velEquiv ((0, 0) : Velocity) = 0 from velEquiv.map_zero,
              Matrix.mulVec_zero]
          · change ((1 : Matrix (Fin 6) (Fin 6) ℝ) *ᵥ
                (velEquiv xComp0.2 - velEquiv xComp0.2) -
              (1 / 100 : ℝ) • (scenarioImpedanceInput ocp traj 0 k +
                (mappedNormalMatrix witnessBoxSystem 1 (poseNormalize xComp0.1))ᵀ *ᵥ lam0)) j = 0
            rw [show velEquiv xComp0.2 = 0 from velEquiv.map_zero, sub_self, Matrix.mulVec_zero,
              hU0, show xComp0.1 = (![-1 / 50, 0, 0], idQuat) from rfl, hnorm_x]
            simp only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
            rw [hN_sum (-1 / 50) lam0 j]
            fin_cases j <;> simp [F0x, lam0]
          · change discreteContactGap witnessBoxSystem 1 (1 / 100) xComp0.1 (0, 0) r *
              lam0 r - σ = 0
            rw [hgap0 r]; have hg0_ne : g₀ r ≠ 0 := by linarith [hg₀ r]
            dsimp [lam0]; field_simp [hg0_ne]; ring
        · rintro (r | r | r)
          · change -discreteContactGap witnessBoxSystem 1 (1 / 100) xComp0.1 (0, 0) r ≤ 0
            rw [hgap0 r, neg_nonpos]; linarith [hg₀ r]
          · change -lam0 r ≤ 0
            rw [neg_nonpos]; exact (div_pos (by norm_num [σ]) (by linarith [hg₀ r])).le
          · change contactDynIneqMap ocp.sys .smoothing σ 1 ocp.dt
                (traj.xComp 0 k.castSucc) (traj.xComp 0 k.succ) (traj.lam 0 k)
                (Sum.inr (Sum.inr r)) ≤ 0
            rw [contactDynIneqMap_inr_inr]
      · have hgap1_0 : ∀ r : Fin 2, discreteContactGap witnessBoxSystem 1 (1 / 100)
            (xComp1 (Fin.castSucc 0)).1 (xComp1 (Fin.succ 0)).2 r =
            witnessBoxSystem.pairSmoothSDF 1 r (![1 / 50, 0, 0], idQuat) +
              (1 / 100) * u₀ * pairNormal0 r (1 / 50) := fun r ↦ by
          rw [discreteContactGap_def, show (xComp1 (Fin.castSucc 0)).1 = (![1 / 50, 0, 0], idQuat)
              from rfl,
            hnorm_x, mappedNormalMatrix_mulVec_apply,
            show (xComp1 (Fin.succ 0)).2 = (![u₀, 0, 0], 0) from rfl,
            velEquiv_xAxis_dot, pairNormal0]
          ring
        have hgap1_1 : ∀ r : Fin 2, discreteContactGap witnessBoxSystem 1 (1 / 100)
            (xComp1 (Fin.castSucc 1)).1 (xComp1 (Fin.succ 1)).2 r =
            witnessBoxSystem.pairSmoothSDF 1 r (![ρ₁₁, 0, 0], idQuat) +
              (1 / 100) * u₁ * pairNormal0 r ρ₁₁ := fun r ↦ by
          rw [discreteContactGap_def, show (xComp1 (Fin.castSucc 1)).1 = (![ρ₁₁, 0, 0], idQuat)
              from rfl,
            hnorm_x, mappedNormalMatrix_mulVec_apply,
            show (xComp1 (Fin.succ 1)).2 = (![u₁, 0, 0], 0) from rfl,
            velEquiv_xAxis_dot, pairNormal0]
          ring
        have hU1 : ∀ k' : Fin 2, scenarioImpedanceInput ocp traj 1 k' =
            ![F0x - (if k' = 0 then u₀ else u₀ + u₁) / 2, 0, 0, 0, 0, 0] := fun k' ↦ by
          by_cases hk' : k' = 0
          · subst hk'
            have hx1 : (traj.xRef (0 : Fin 2).succ).1 = (![F0x / 50, 0, 0], idQuat) := rfl
            have hpert1 : (statePerturb (xComp1 (0 : Fin 2).succ) (qHat 1)).1 =
                (![u₀ / 100, 0, 0], idQuat) := by
              ext i
              · fin_cases i
                · simp [xComp1, ρ₁₁, statePerturb_def, posePerturb_def, qHat, transOffsetPose_def]
                  ring
                · simp [xComp1, ρ₁₁, statePerturb_def, posePerturb_def, qHat, transOffsetPose_def]
                · simp [xComp1, ρ₁₁, statePerturb_def, posePerturb_def, qHat, transOffsetPose_def]
              · simp [xComp1, ρ₁₁, statePerturb_def, posePerturb_def, qHat, transOffsetPose_def]
            change impedanceWrench ocp.imp (traj.xRef (0 : Fin 2).succ)
              (statePerturb (xComp1 (0 : Fin 2).succ) (qHat 1)) = _
            rw [show traj.xRef (0 : Fin 2).succ =
                ((traj.xRef (0 : Fin 2).succ).1, (traj.xRef (0 : Fin 2).succ).2) from rfl,
              show statePerturb (xComp1 (0 : Fin 2).succ) (qHat 1) =
                ((statePerturb (xComp1 (0 : Fin 2).succ) (qHat 1)).1,
                  (statePerturb (xComp1 (0 : Fin 2).succ) (qHat 1)).2) from rfl,
              hx1, hpert1, himp_x]
            ext j; fin_cases j <;> simp
            ring
          · have hk'1 : k' = 1 := Fin.ext (by have := k'.isLt; omega)
            subst hk'1
            have hx1 : (traj.xRef (1 : Fin 2).succ).1 = (![F0x / 50, 0, 0], idQuat) := rfl
            have hpert1 : (statePerturb (xComp1 (1 : Fin 2).succ) (qHat 1)).1 =
                (![(u₀ + u₁) / 100, 0, 0], idQuat) := by
              ext i
              · fin_cases i
                · simp [xComp1, ρ₁₁, ρ₁₂, statePerturb_def, posePerturb_def, qHat,
                    transOffsetPose_def]; ring
                · simp [xComp1, ρ₁₁, ρ₁₂, statePerturb_def, posePerturb_def, qHat,
                    transOffsetPose_def]
                · simp [xComp1, ρ₁₁, ρ₁₂, statePerturb_def, posePerturb_def, qHat,
                    transOffsetPose_def]
              · simp [xComp1, ρ₁₁, ρ₁₂, statePerturb_def, posePerturb_def, qHat,
                  transOffsetPose_def]
            change impedanceWrench ocp.imp (traj.xRef (1 : Fin 2).succ)
              (statePerturb (xComp1 (1 : Fin 2).succ) (qHat 1)) = _
            rw [show traj.xRef (1 : Fin 2).succ =
                ((traj.xRef (1 : Fin 2).succ).1, (traj.xRef (1 : Fin 2).succ).2) from rfl,
              show statePerturb (xComp1 (1 : Fin 2).succ) (qHat 1) =
                ((statePerturb (xComp1 (1 : Fin 2).succ) (qHat 1)).1,
                  (statePerturb (xComp1 (1 : Fin 2).succ) (qHat 1)).2) from rfl,
              hx1, hpert1, himp_x]
            ext j; fin_cases j <;> simp
            ring
        have hstep1 : poseEquiv (xComp1 k.succ).1 = poseEquiv (xComp1 k.castSucc).1 +
            (1 / 100 : ℝ) • (kinematicMap (xComp1 k.succ).1 *ᵥ velEquiv (xComp1 k.succ).2) := by
          fin_cases k
          · exact xAxis_pose_step (1 / 50) ρ₁₁ ρ₁₁ u₀ (1 / 100) rfl
          · exact xAxis_pose_step ρ₁₁ ρ₁₂ ρ₁₂ u₁ (1 / 100) rfl
        have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        constructor
        · ext (i | j | r)
          · change (poseEquiv (xComp1 k.succ).1 - (poseEquiv (xComp1 k.castSucc).1 +
              (1 / 100 : ℝ) • (kinematicMap (xComp1 k.succ).1 *ᵥ
                velEquiv (xComp1 k.succ).2))) i = 0
            rw [hstep1, sub_self, Pi.zero_apply]
          · have hU1' := hU1 k
            change ((1 : Matrix (Fin 6) (Fin 6) ℝ) *ᵥ
                  (velEquiv (xComp1 k.succ).2 - velEquiv (xComp1 k.castSucc).2) -
              (1 / 100 : ℝ) • (scenarioImpedanceInput ocp traj 1 k +
                (mappedNormalMatrix witnessBoxSystem 1
                  (poseNormalize (xComp1 k.castSucc).1))ᵀ *ᵥ lam1 k)) j = 0
            rw [hU1', Matrix.one_mulVec, Pi.sub_apply]
            rcases hk01 with rfl | rfl
            · dsimp [xComp1]
              rw [hnorm_x, hN_sum (1 / 50) (lam1 0) j,
                show velEquiv ((0, 0) : Velocity) = 0 from velEquiv.map_zero, Pi.zero_apply,
                velEquiv_xAxis_apply]
              fin_cases j
              · change (u₀ - 0) - 1 / 100 *
                  ((F0x - (if (0 : Fin 2) = 0 then u₀ else u₀ + u₁) / 2) +
                    ∑ r, lam1 0 r * pairNormal0 r (1 / 50)) = 0
                simp only [lam1, σ, ↓reduceIte]
                linarith
              all_goals simp
            · dsimp [xComp1]
              rw [hnorm_x, hN_sum ρ₁₁ (lam1 1) j, velEquiv_xAxis_apply, velEquiv_xAxis_apply]
              fin_cases j
              · change (u₁ - u₀) - 1 / 100 *
                  ((F0x - (if (1 : Fin 2) = 0 then u₀ else u₀ + u₁) / 2) +
                    ∑ r, lam1 1 r * pairNormal0 r ρ₁₁) = 0
                simp only [lam1, σ, one_ne_zero, ↓reduceIte]
                linarith
              all_goals simp
          · change discreteContactGap witnessBoxSystem 1 (1 / 100) (xComp1 k.castSucc).1
              (xComp1 k.succ).2 r * lam1 k r - σ = 0
            rcases hk01 with rfl | rfl
            · rw [hgap1_0 r]
              have hgpos := (hgap₁₀_pos r).ne'
              simp only [lam1, ↓reduceIte]
              rw [mul_div_cancel₀ _ hgpos, sub_self]
            · rw [hgap1_1 r]
              have hgpos := (hgap₁₁_pos r).ne'
              simp only [lam1, one_ne_zero, ↓reduceIte]
              rw [mul_div_cancel₀ _ hgpos, sub_self]
        · rintro (r | r | r)
          · change -discreteContactGap witnessBoxSystem 1 (1 / 100) (xComp1 k.castSucc).1
              (xComp1 k.succ).2 r ≤ 0
            rw [neg_nonpos]
            rcases hk01 with rfl | rfl
            · rw [hgap1_0 r]; exact (hgap₁₀_pos r).le
            · rw [hgap1_1 r]; exact (hgap₁₁_pos r).le
          · change -lam1 k r ≤ 0
            rw [neg_nonpos]
            rcases hk01 with rfl | rfl
            · simp only [lam1, ↓reduceIte]
              exact (div_pos (by norm_num [σ]) (hgap₁₀_pos r)).le
            · simp only [lam1, one_ne_zero, ↓reduceIte]
              exact (div_pos (by norm_num [σ]) (hgap₁₁_pos r)).le
          · change contactDynIneqMap ocp.sys .smoothing σ 1 ocp.dt
                (traj.xComp 1 k.castSucc) (traj.xComp 1 k.succ) (traj.lam 1 k)
                (Sum.inr (Sum.inr r)) ≤ 0
            rw [contactDynIneqMap_inr_inr]
  refine ⟨ocp, σ, 1, traj, rfl, hvalid, by norm_num [σ], zero_lt_one, le_rfl, le_rfl, le_rfl,
    le_rfl, le_rfl, ⟨(0 : Fin 2), (1 : Fin 2), by decide, fun h ↦ by
      have hx := congrArg (fun p : Pose ↦ p.1 0) h
      simp [ocp, qHat, transOffsetPose_def] at hx; norm_num at hx⟩,
    hfeas, fun l k r ↦ hlam_pos l k r⟩

end Papers.arxiv_2601_22849
