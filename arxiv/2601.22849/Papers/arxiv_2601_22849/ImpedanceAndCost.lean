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

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2601_22849.Defs
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# Cartesian Impedance Control, Perturbation Operators, OCP Cost, and Homotopy

Formalizes Sections 5.A–5.D of Dietz, Albrecht, Frison, Diehl, and Nurkanović
(arXiv:2601.22849v1, CC BY 4.0) using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Cartesian impedance law (Section 5.A, `\eqref{impedancewrench}`)**:
   `IsotropicImpedanceParams`, `quatMismatch`, `rotStiffnessDeltaFull`, `rotStiffnessDelta`,
   `rotStiffnessDeltaFull_eq_isotropic`, `impedanceWrench`, and `contDiff_impedanceWrench`.
2. **Perturbation operators (Section 5.B, `main.tex:548–591`)**:
   `posePerturb`, `posePerturbInv`, inverse identities `posePerturb_posePerturbInv` and
   `posePerturbInv_posePerturb`, `statePerturb`, `statePerturbInv`, and `transOffsetPose`.
3. **OCP cost functions (Section 5.C, `main.tex:609–638`)**:
   `runningTransCost`, `runningRotCost`, `terminalTransCost`, `terminalRotCost`,
   `terminalRotCost_eq_zero_iff`, `OCPCostWeights`, `runningCostCompliant`, `runningCostRef`,
   `terminalCostCompliant`, `terminalCostRef`, `totalOCPCost`, `totalOCPCost_nonneg`, and
   `contDiffOn_totalOCPCost`.
4. **Homotopy schedule (Section 5.D, `main.tex:641–648`)**:
   `HomotopyParams`, `homotopyUpdate`, `homotopyParam`, positivity, monotonicity, convergence to
   `0`, and the Table 2 parameter witness `exists_impedance_cost_homotopy_witness`.
-/

public section

namespace Papers.arxiv_2601_22849

open Filter Set Topology
open scoped ContDiff Matrix Quaternion

/-! ### 1. Section 5.A: Cartesian Impedance Feedback Law -/

section ImpedanceLaw

/-- Parameters of the isotropic Cartesian impedance controller (`main.tex:523–540`). -/
@[ext]
structure IsotropicImpedanceParams where
  /-- Translational stiffness parameter `k_t > 0`. -/
  kTrans : ℝ
  /-- Rotational stiffness parameter `k_r > 0`. -/
  kRot : ℝ
  /-- Translational damping matrix `D_t ∈ ℝ^{3 × 3}`. -/
  dTrans : Matrix (Fin 3) (Fin 3) ℝ
  /-- Rotational damping matrix `D_r ∈ ℝ^{3 × 3}`. -/
  dRot : Matrix (Fin 3) (Fin 3) ℝ

namespace IsotropicImpedanceParams

/-- Strict positivity of the isotropic translational and rotational stiffness gains. -/
@[expose] def IsValid (p : IsotropicImpedanceParams) : Prop := 0 < p.kTrans ∧ 0 < p.kRot

lemma isValid_def (p : IsotropicImpedanceParams) : p.IsValid = (0 < p.kTrans ∧ 0 < p.kRot) := rfl

@[simp, grind =] lemma isValid_iff (p : IsotropicImpedanceParams) :
    p.IsValid ↔ 0 < p.kTrans ∧ 0 < p.kRot := Iff.rfl

end IsotropicImpedanceParams

/-- Quaternion orientation mismatch `(η_cr, ε_cr) = ξ_c⁻¹ ⊗ ξ_r` (`main.tex:532`). -/
@[expose] noncomputable def quatMismatch (ξ_r ξ_c : Fin 4 → ℝ) : Fin 4 → ℝ :=
  quatMul (quatInv ξ_c) ξ_r

lemma quatMismatch_def (ξ_r ξ_c : Fin 4 → ℝ) :
    quatMismatch ξ_r ξ_c = quatMul (quatInv ξ_c) ξ_r := rfl

@[simp, grind =] lemma quatOfVec_quatMismatch (ξ_r ξ_c : Fin 4 → ℝ) :
    quatOfVec (quatMismatch ξ_r ξ_c) = (quatOfVec ξ_c)⁻¹ * quatOfVec ξ_r := by
  rw [quatMismatch_def, quatOfVec_quatMul, quatOfVec_quatInv]

theorem isUnitQuat_quatMismatch {ξ_r ξ_c : Fin 4 → ℝ}
    (hr : IsUnitQuat ξ_r) (hc : IsUnitQuat ξ_c) : IsUnitQuat (quatMismatch ξ_r ξ_c) := by
  rw [isUnitQuat_iff_normSq, quatOfVec_quatMismatch, map_mul Quaternion.normSq,
    Quaternion.normSq_inv, isUnitQuat_iff_normSq.mp hr, isUnitQuat_iff_normSq.mp hc,
    inv_one, one_mul]

@[simp] theorem quatMismatch_self {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0) :
    quatMismatch ξ ξ = idQuat := quatInv_quatMul hξ

/-- Full rotational stiffness torque `2 (η_cr I_3 + [ε_cr]_×) (k_r I_3) ε_cr` (`main.tex:536`). -/
@[expose] noncomputable def rotStiffnessDeltaFull (kRot : ℝ) (ξ_r ξ_c : Fin 4 → ℝ) :
    Fin 3 → ℝ :=
  let η := quatMismatch ξ_r ξ_c 0
  let ε : Fin 3 → ℝ := fun i ↦ quatMismatch ξ_r ξ_c i.succ
  (2 : ℝ) • ((η • (1 : Matrix (Fin 3) (Fin 3) ℝ) + TauCeti.crossProductMatrix ℝ ε) *ᵥ
    ((kRot • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ε))

lemma rotStiffnessDeltaFull_def (kRot : ℝ) (ξ_r ξ_c : Fin 4 → ℝ) :
    rotStiffnessDeltaFull kRot ξ_r ξ_c =
      let η := quatMismatch ξ_r ξ_c 0
      let ε : Fin 3 → ℝ := fun i ↦ quatMismatch ξ_r ξ_c i.succ
      (2 : ℝ) • ((η • (1 : Matrix (Fin 3) (Fin 3) ℝ) + TauCeti.crossProductMatrix ℝ ε) *ᵥ
        ((kRot • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ε)) := rfl

/-- Simplified rotational stiffness torque `Δ(ξ_r, ξ_c) = 2 η_cr k_r ε_cr` (`main.tex:537`). -/
@[expose] noncomputable def rotStiffnessDelta (kRot : ℝ) (ξ_r ξ_c : Fin 4 → ℝ) : Fin 3 → ℝ :=
  let η := quatMismatch ξ_r ξ_c 0
  let ε : Fin 3 → ℝ := fun i ↦ quatMismatch ξ_r ξ_c i.succ
  (2 * η * kRot) • ε

lemma rotStiffnessDelta_def (kRot : ℝ) (ξ_r ξ_c : Fin 4 → ℝ) :
    rotStiffnessDelta kRot ξ_r ξ_c =
      (2 * quatMismatch ξ_r ξ_c 0 * kRot) • fun i : Fin 3 ↦ quatMismatch ξ_r ξ_c i.succ := rfl

@[simp, grind =] lemma rotStiffnessDelta_apply (kRot : ℝ) (ξ_r ξ_c : Fin 4 → ℝ) (i : Fin 3) :
    rotStiffnessDelta kRot ξ_r ξ_c i =
      2 * quatMismatch ξ_r ξ_c 0 * kRot * quatMismatch ξ_r ξ_c i.succ := by
  simp [rotStiffnessDelta_def, mul_assoc]

/-- Under isotropic rotational stiffness `K_r = k_r I_3`, the cross-product term vanishes via
`ε_cr × ε_cr = 0` (`main.tex:536–537`). -/
theorem rotStiffnessDeltaFull_eq_isotropic (kRot : ℝ) (ξ_r ξ_c : Fin 4 → ℝ) :
    rotStiffnessDeltaFull kRot ξ_r ξ_c = rotStiffnessDelta kRot ξ_r ξ_c := by
  rw [rotStiffnessDeltaFull_def, rotStiffnessDelta_def]
  dsimp only
  set ε : Fin 3 → ℝ := fun i ↦ quatMismatch ξ_r ξ_c i.succ
  have hk : (kRot • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ε = kRot • ε := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hk, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
    TauCeti.crossProductMatrix_mulVec, cross_self, smul_zero, add_zero, smul_smul, smul_smul]

@[simp] theorem rotStiffnessDelta_self (kRot : ℝ) {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0) :
    rotStiffnessDelta kRot ξ ξ = 0 := by
  ext i; rw [rotStiffnessDelta_apply, quatMismatch_self hξ]; fin_cases i <;> simp [idQuat_def]

/-- Six-dimensional Cartesian impedance wrench `J(x_r, x_c) ∈ ℝ⁶` (`\eqref{impedancewrench}`,
`main.tex:525–528`). -/
@[expose] noncomputable def impedanceWrench (p : IsotropicImpedanceParams)
    (x_r x_c : RigidPhase) : Fin 6 → ℝ :=
  Fin.append
    (p.kTrans • (x_r.1.1 - x_c.1.1) + p.dTrans *ᵥ (x_r.2.1 - x_c.2.1))
    (rotStiffnessDelta p.kRot x_r.1.2 x_c.1.2 + p.dRot *ᵥ (x_r.2.2 - x_c.2.2))

lemma impedanceWrench_def (p : IsotropicImpedanceParams) (x_r x_c : RigidPhase) :
    impedanceWrench p x_r x_c =
      Fin.append
        (p.kTrans • (x_r.1.1 - x_c.1.1) + p.dTrans *ᵥ (x_r.2.1 - x_c.2.1))
        (rotStiffnessDelta p.kRot x_r.1.2 x_c.1.2 + p.dRot *ᵥ (x_r.2.2 - x_c.2.2)) := rfl

@[simp, grind =] lemma impedanceWrench_castAdd (p : IsotropicImpedanceParams)
    (x_r x_c : RigidPhase) (i : Fin 3) :
    impedanceWrench p x_r x_c (Fin.castAdd 3 i) =
      (p.kTrans • (x_r.1.1 - x_c.1.1) + p.dTrans *ᵥ (x_r.2.1 - x_c.2.1)) i :=
  Fin.append_left _ _ i

@[simp, grind =] lemma impedanceWrench_natAdd (p : IsotropicImpedanceParams)
    (x_r x_c : RigidPhase) (i : Fin 3) :
    impedanceWrench p x_r x_c (i.addNat 3) =
      (rotStiffnessDelta p.kRot x_r.1.2 x_c.1.2 + p.dRot *ᵥ (x_r.2.2 - x_c.2.2)) i := by
  rw [← Fin.natAdd_eq_addNat]
  exact Fin.append_right _ _ i

theorem impedanceWrench_eq_full (p : IsotropicImpedanceParams) (x_r x_c : RigidPhase) :
    impedanceWrench p x_r x_c =
      Fin.append
        ((p.kTrans • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ (x_r.1.1 - x_c.1.1) +
          p.dTrans *ᵥ (x_r.2.1 - x_c.2.1))
        (rotStiffnessDeltaFull p.kRot x_r.1.2 x_c.1.2 + p.dRot *ᵥ (x_r.2.2 - x_c.2.2)) := by
  rw [impedanceWrench_def, rotStiffnessDeltaFull_eq_isotropic, Matrix.smul_mulVec,
    Matrix.one_mulVec]

theorem impedanceWrench_self (p : IsotropicImpedanceParams) {x : RigidPhase}
    (hx : x.1.2 ≠ 0) : impedanceWrench p x x = 0 := by
  ext i
  by_cases hi : i.1 < 3
  · rw [show i = Fin.castAdd 3 ⟨i.1, hi⟩ from Fin.ext rfl, impedanceWrench_castAdd]; simp
  · rw [show i = (⟨i.1 - 3, by omega⟩ : Fin 3).addNat 3 from Fin.ext (by simp; omega),
      impedanceWrench_natAdd, rotStiffnessDelta_self p.kRot hx]; simp

/-- Coordinate formula `ξ⁻¹ = (1 / (ξ · ξ)) • ξ*` on `Fin 4 → ℝ`. -/
theorem quatInv_eq_div_normSq_smul_quatConj (ξ : Fin 4 → ℝ) :
    quatInv ξ = (1 / (ξ ⬝ᵥ ξ)) • quatConj ξ := by
  apply quatOfVec.injective
  rw [quatOfVec_quatInv, Quaternion.inv_def, map_smul, quatOfVec_quatConj,
    quatOfVec_def, Quaternion.dotProduct_self_eq_normSq, one_div]

private lemma quatConj_apply (ξ : Fin 4 → ℝ) (i : Fin 4) :
    quatConj ξ i = if i = 0 then ξ 0 else -ξ i := by
  fin_cases i <;> simp [quatConj_def, quatOfVec_apply]

/-- Quaternion inversion `quatInv` is $C^\infty$ on `{ξ : Fin 4 → ℝ | ξ ≠ 0}`. -/
theorem contDiffOn_quatInv {k : ℕ∞ω} :
    ContDiffOn ℝ k quatInv {ξ : Fin 4 → ℝ | ξ ≠ 0} := by
  rw [show quatInv = fun ξ : Fin 4 → ℝ ↦ (1 / (ξ ⬝ᵥ ξ)) • quatConj ξ from
    funext quatInv_eq_div_normSq_smul_quatConj, contDiffOn_pi]
  intro i
  have hcoord : ∀ r : Fin 4, ContDiff ℝ k (fun ξ : Fin 4 → ℝ ↦ ξ r) := fun r ↦
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) r
  have hdot : ContDiff ℝ k (fun ξ : Fin 4 → ℝ ↦ ξ ⬝ᵥ ξ) := by
    simpa only [dotProduct] using ContDiff.sum fun r _ ↦ (hcoord r).mul (hcoord r)
  have hinv : ContDiffOn ℝ k (fun ξ : Fin 4 → ℝ ↦ 1 / (ξ ⬝ᵥ ξ)) {ξ : Fin 4 → ℝ | ξ ≠ 0} :=
    contDiffOn_const.div hdot.contDiffOn fun ξ hξ ↦ (dotProduct_self_pos_of_ne_zero hξ).ne'
  have hconj : ContDiff ℝ k (fun ξ : Fin 4 → ℝ ↦ quatConj ξ i) := by
    rw [show (fun ξ : Fin 4 → ℝ ↦ quatConj ξ i) =
        fun ξ : Fin 4 → ℝ ↦ if i = 0 then ξ 0 else -ξ i from funext fun ξ ↦ quatConj_apply ξ i]
    split_ifs <;> [exact hcoord 0; exact (hcoord i).neg]
  simpa only [Pi.smul_apply, smul_eq_mul] using hinv.mul hconj.contDiffOn

private lemma contDiff_phaseFstPos {k : ℕ∞ω} :
    ContDiff ℝ k (fun x : RigidPhase ↦ x.1.1) := contDiff_fst.comp contDiff_fst

private lemma contDiff_phaseFstQuat {k : ℕ∞ω} :
    ContDiff ℝ k (fun x : RigidPhase ↦ x.1.2) := contDiff_snd.comp contDiff_fst

private lemma contDiff_phaseSndVel {k : ℕ∞ω} :
    ContDiff ℝ k (fun x : RigidPhase ↦ x.2.1) := contDiff_fst.comp contDiff_snd

private lemma contDiff_phaseSndOmega {k : ℕ∞ω} :
    ContDiff ℝ k (fun x : RigidPhase ↦ x.2.2) := contDiff_snd.comp contDiff_snd

private lemma contDiff_matMulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun v : Fin n → ℝ ↦ M *ᵥ v) :=
  M.mulVecLin.toContinuousLinearMap.contDiff

/-- The Cartesian impedance wrench `impedanceWrench p x_r` is $C^\infty$ wrt the compliant state
`x_c` on `{x_c : RigidPhase | x_c.1.2 ≠ 0}` (`main.tex:525–537`). -/
theorem contDiff_impedanceWrench (p : IsotropicImpedanceParams) (x_r : RigidPhase) {k : ℕ∞ω} :
    ContDiffOn ℝ k (impedanceWrench p x_r) {x_c : RigidPhase | x_c.1.2 ≠ 0} := by
  let s : Set RigidPhase := {x_c : RigidPhase | x_c.1.2 ≠ 0}
  have hmismatch : ContDiffOn ℝ k (fun x_c : RigidPhase ↦ quatMismatch x_r.1.2 x_c.1.2) s := by
    have hinv : ContDiffOn ℝ k (fun x_c : RigidPhase ↦ quatInv x_c.1.2) s :=
      contDiffOn_quatInv.comp contDiff_phaseFstQuat.contDiffOn fun _ hx ↦ hx
    simpa only [quatMismatch_def] using contDiff_quatMul hinv contDiffOn_const
  have hdelta : ContDiffOn ℝ k
      (fun x_c : RigidPhase ↦ rotStiffnessDelta p.kRot x_r.1.2 x_c.1.2) s := by
    rw [contDiffOn_pi]; intro i
    have hη := (contDiffOn_pi.mp hmismatch) 0
    have hε := (contDiffOn_pi.mp hmismatch) i.succ
    simpa only [rotStiffnessDelta_apply] using
      (((contDiffOn_const.mul hη).mul contDiffOn_const).mul hε)
  have hf1 : ContDiff ℝ k
      (fun x_c : RigidPhase ↦ p.kTrans • (x_r.1.1 - x_c.1.1) +
        p.dTrans *ᵥ (x_r.2.1 - x_c.2.1)) :=
    ((contDiff_const.sub contDiff_phaseFstPos).const_smul p.kTrans).add
      ((contDiff_matMulVec p.dTrans).comp (contDiff_const.sub contDiff_phaseSndVel))
  have hf2 : ContDiffOn ℝ k
      (fun x_c : RigidPhase ↦ rotStiffnessDelta p.kRot x_r.1.2 x_c.1.2 +
        p.dRot *ᵥ (x_r.2.2 - x_c.2.2)) s :=
    hdelta.add
      ((contDiff_matMulVec p.dRot).comp (contDiff_const.sub contDiff_phaseSndOmega)).contDiffOn
  rw [contDiffOn_pi]; intro i
  by_cases hi : i.1 < 3
  · rw [show (fun x_c : RigidPhase ↦ impedanceWrench p x_r x_c i) =
        fun x_c : RigidPhase ↦ (p.kTrans • (x_r.1.1 - x_c.1.1) +
          p.dTrans *ᵥ (x_r.2.1 - x_c.2.1)) ⟨i.1, hi⟩ from funext fun x_c ↦ by
      conv_lhs => rw [show i = Fin.castAdd 3 ⟨i.1, hi⟩ from Fin.ext rfl]
      exact impedanceWrench_castAdd p x_r x_c ⟨i.1, hi⟩]
    exact ((contDiff_pi.mp hf1) ⟨i.1, hi⟩).contDiffOn
  · rw [show (fun x_c : RigidPhase ↦ impedanceWrench p x_r x_c i) =
        fun x_c : RigidPhase ↦ (rotStiffnessDelta p.kRot x_r.1.2 x_c.1.2 +
          p.dRot *ᵥ (x_r.2.2 - x_c.2.2)) ⟨i.1 - 3, by omega⟩ from funext fun x_c ↦ by
      conv_lhs => rw [show i = (⟨i.1 - 3, by omega⟩ : Fin 3).addNat 3 from
        Fin.ext (by simp; omega)]
      exact impedanceWrench_natAdd p x_r x_c ⟨i.1 - 3, by omega⟩]
    exact (contDiffOn_pi.mp hf2) ⟨i.1 - 3, by omega⟩

end ImpedanceLaw

/-! ### 2. Section 5.B: Pose and State Perturbation Operators -/

section PerturbationOperators

/-- Pose perturbation operator `P_q(q, q̂) = (ρ + R(ξ) ρ̂, ξ ⊗ ξ̂)` (`main.tex:550–553`). -/
@[expose] def posePerturb (q qHat : Pose) : Pose :=
  (q.1 + quatRot q.2 *ᵥ qHat.1, quatMul q.2 qHat.2)

lemma posePerturb_def (q qHat : Pose) :
    posePerturb q qHat = (q.1 + quatRot q.2 *ᵥ qHat.1, quatMul q.2 qHat.2) := rfl

@[simp, grind =] lemma posePerturb_fst (q qHat : Pose) :
    (posePerturb q qHat).1 = q.1 + quatRot q.2 *ᵥ qHat.1 := rfl

@[simp, grind =] lemma posePerturb_snd (q qHat : Pose) :
    (posePerturb q qHat).2 = quatMul q.2 qHat.2 := rfl

theorem isUnitQuat_posePerturb {q qHat : Pose}
    (hq : IsUnitQuat q.2) (hqHat : IsUnitQuat qHat.2) : IsUnitQuat (posePerturb q qHat).2 := by
  rw [posePerturb_snd, isUnitQuat_iff_normSq, quatOfVec_quatMul, map_mul Quaternion.normSq,
    isUnitQuat_iff_normSq.mp hq, isUnitQuat_iff_normSq.mp hqHat, mul_one]

@[simp] theorem posePerturb_idPose (q : Pose) : posePerturb q idPose = q :=
  Prod.ext (by simp [posePerturb_fst, idPos_def]) (quatMul_idQuat q.2)

/-- Inverse pose perturbation `P_q⁻¹(q, q̂) = (ρ - R(ξ ⊗ ξ̂⁻¹) ρ̂, ξ ⊗ ξ̂⁻¹)`
(`main.tex:557–560`). -/
@[expose] noncomputable def posePerturbInv (q qHat : Pose) : Pose :=
  (q.1 - quatRot (quatMul q.2 (quatInv qHat.2)) *ᵥ qHat.1, quatMul q.2 (quatInv qHat.2))

lemma posePerturbInv_def (q qHat : Pose) :
    posePerturbInv q qHat =
      (q.1 - quatRot (quatMul q.2 (quatInv qHat.2)) *ᵥ qHat.1,
        quatMul q.2 (quatInv qHat.2)) := rfl

@[simp, grind =] lemma posePerturbInv_fst (q qHat : Pose) :
    (posePerturbInv q qHat).1 = q.1 - quatRot (quatMul q.2 (quatInv qHat.2)) *ᵥ qHat.1 := rfl

@[simp, grind =] lemma posePerturbInv_snd (q qHat : Pose) :
    (posePerturbInv q qHat).2 = quatMul q.2 (quatInv qHat.2) := rfl

theorem isUnitQuat_posePerturbInv {q qHat : Pose}
    (hq : IsUnitQuat q.2) (hqHat : IsUnitQuat qHat.2) :
    IsUnitQuat (posePerturbInv q qHat).2 := by
  rw [posePerturbInv_snd, isUnitQuat_iff_normSq, quatOfVec_quatMul, quatOfVec_quatInv,
    map_mul Quaternion.normSq, Quaternion.normSq_inv, isUnitQuat_iff_normSq.mp hq,
    isUnitQuat_iff_normSq.mp hqHat, inv_one, mul_one]

private lemma quatInv_idQuat : quatInv idQuat = idQuat := by
  apply quatOfVec.injective; rw [quatOfVec_quatInv, quatOfVec_idQuat, inv_one]

@[simp] theorem posePerturbInv_idPose (q : Pose) : posePerturbInv q idPose = q := by
  refine Prod.ext ?_ ?_ <;> simp [posePerturbInv_fst, posePerturbInv_snd, quatInv_idQuat, idPos_def]

/-- Right-inverse identity `P_q(P_q⁻¹(q, q̂), q̂) = q` (`main.tex:564`). -/
theorem posePerturb_posePerturbInv (q : Pose) {qHat : Pose} (hqHat : qHat.2 ≠ 0) :
    posePerturb (posePerturbInv q qHat) qHat = q := by
  have hquat : quatMul (quatMul q.2 (quatInv qHat.2)) qHat.2 = q.2 := by
    rw [quatMul_assoc, quatInv_quatMul hqHat, quatMul_idQuat]
  refine Prod.ext ?_ hquat
  simp only [posePerturb_fst, posePerturbInv_fst, posePerturbInv_snd]
  exact sub_add_cancel _ _

/-- Left-inverse identity `P_q⁻¹(P_q(q, q̂), q̂) = q`. -/
theorem posePerturbInv_posePerturb (q : Pose) {qHat : Pose} (hqHat : qHat.2 ≠ 0) :
    posePerturbInv (posePerturb q qHat) qHat = q := by
  have hquat : quatMul (quatMul q.2 qHat.2) (quatInv qHat.2) = q.2 := by
    rw [quatMul_assoc, quatMul_quatInv hqHat, quatMul_idQuat]
  refine Prod.ext ?_ hquat
  simp only [posePerturbInv_fst, posePerturb_fst, posePerturb_snd, hquat]
  exact add_sub_cancel_right _ _

/-- State perturbation operator `P_x(x, q̂) = (P_q(q, q̂), v)` (`main.tex:568–571`). -/
@[expose] def statePerturb (x : RigidPhase) (qHat : Pose) : RigidPhase :=
  (posePerturb x.1 qHat, x.2)

lemma statePerturb_def (x : RigidPhase) (qHat : Pose) :
    statePerturb x qHat = (posePerturb x.1 qHat, x.2) := rfl

@[simp, grind =] lemma statePerturb_fst (x : RigidPhase) (qHat : Pose) :
    (statePerturb x qHat).1 = posePerturb x.1 qHat := rfl

@[simp, grind =] lemma statePerturb_snd (x : RigidPhase) (qHat : Pose) :
    (statePerturb x qHat).2 = x.2 := rfl

/-- Inverse state perturbation operator `P_x⁻¹(x, q̂) = (P_q⁻¹(q, q̂), v)` (`main.tex:575–578`). -/
@[expose] noncomputable def statePerturbInv (x : RigidPhase) (qHat : Pose) : RigidPhase :=
  (posePerturbInv x.1 qHat, x.2)

lemma statePerturbInv_def (x : RigidPhase) (qHat : Pose) :
    statePerturbInv x qHat = (posePerturbInv x.1 qHat, x.2) := rfl

@[simp, grind =] lemma statePerturbInv_fst (x : RigidPhase) (qHat : Pose) :
    (statePerturbInv x qHat).1 = posePerturbInv x.1 qHat := rfl

@[simp, grind =] lemma statePerturbInv_snd (x : RigidPhase) (qHat : Pose) :
    (statePerturbInv x qHat).2 = x.2 := rfl

theorem statePerturb_statePerturbInv (x : RigidPhase) {qHat : Pose} (hqHat : qHat.2 ≠ 0) :
    statePerturb (statePerturbInv x qHat) qHat = x :=
  Prod.ext (posePerturb_posePerturbInv x.1 hqHat) rfl

theorem statePerturbInv_statePerturb (x : RigidPhase) {qHat : Pose} (hqHat : qHat.2 ≠ 0) :
    statePerturbInv (statePerturb x qHat) qHat = x :=
  Prod.ext (posePerturbInv_posePerturb x.1 hqHat) rfl

/-- Pure translational scenario offset pose `q̂^(l) = (δ̂ ρ̂_dir^(l), ξ̄_id)`
(`main.tex:585–589`). -/
@[expose] def transOffsetPose (δ : ℝ) (ρDir : Fin 3 → ℝ) : Pose := (δ • ρDir, idQuat)

lemma transOffsetPose_def (δ : ℝ) (ρDir : Fin 3 → ℝ) :
    transOffsetPose δ ρDir = (δ • ρDir, idQuat) := rfl

@[simp, grind =] lemma transOffsetPose_fst (δ : ℝ) (ρDir : Fin 3 → ℝ) :
    (transOffsetPose δ ρDir).1 = δ • ρDir := rfl

@[simp, grind =] lemma transOffsetPose_snd (δ : ℝ) (ρDir : Fin 3 → ℝ) :
    (transOffsetPose δ ρDir).2 = idQuat := rfl

theorem isUnitQuat_transOffsetPose (δ : ℝ) (ρDir : Fin 3 → ℝ) :
    IsUnitQuat (transOffsetPose δ ρDir).2 := isUnitQuat_idQuat

theorem posePerturb_transOffsetPose (q : Pose) (δ : ℝ) (ρDir : Fin 3 → ℝ) :
    posePerturb q (transOffsetPose δ ρDir) = (q.1 + δ • (quatRot q.2 *ᵥ ρDir), q.2) := by
  simp only [posePerturb_def, transOffsetPose_fst, transOffsetPose_snd, Matrix.mulVec_smul,
    quatMul_idQuat]

theorem posePerturbInv_transOffsetPose (q : Pose) (δ : ℝ) (ρDir : Fin 3 → ℝ) :
    posePerturbInv q (transOffsetPose δ ρDir) = (q.1 - δ • (quatRot q.2 *ᵥ ρDir), q.2) := by
  simp only [posePerturbInv_def, transOffsetPose_fst, transOffsetPose_snd, quatInv_idQuat,
    quatMul_idQuat, Matrix.mulVec_smul]

theorem statePerturb_transOffsetPose (x : RigidPhase) (δ : ℝ) (ρDir : Fin 3 → ℝ) :
    statePerturb x (transOffsetPose δ ρDir) =
      ((x.1.1 + δ • (quatRot x.1.2 *ᵥ ρDir), x.1.2), x.2) := by
  rw [statePerturb_def, posePerturb_transOffsetPose]

theorem statePerturbInv_transOffsetPose (x : RigidPhase) (δ : ℝ) (ρDir : Fin 3 → ℝ) :
    statePerturbInv x (transOffsetPose δ ρDir) =
      ((x.1.1 - δ • (quatRot x.1.2 *ᵥ ρDir), x.1.2), x.2) := by
  rw [statePerturbInv_def, posePerturbInv_transOffsetPose]

end PerturbationOperators

/-! ### 3. Section 5.C: Running, Terminal, and Total OCP Cost Functions -/

section CostFunction

private lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dotProduct_zero _⟩
  by_contra hv; exact (dotProduct_self_pos_of_ne_zero hv).ne' h

/-- Running translational velocity cost `L̄_{run,1}(x) = ‖ν‖₂²` (`main.tex:612`). -/
@[expose] def runningTransCost (x : RigidPhase) : ℝ := x.2.1 ⬝ᵥ x.2.1

lemma runningTransCost_def (x : RigidPhase) : runningTransCost x = x.2.1 ⬝ᵥ x.2.1 := rfl

theorem runningTransCost_nonneg (x : RigidPhase) : 0 ≤ runningTransCost x :=
  dotProduct_self_nonneg x.2.1

theorem runningTransCost_eq_zero_iff (x : RigidPhase) :
    runningTransCost x = 0 ↔ x.2.1 = 0 := dotProduct_self_eq_zero_iff x.2.1

/-- Running rotational velocity cost `L̄_{run,2}(x) = ‖ω‖₂²` (`main.tex:613`). -/
@[expose] def runningRotCost (x : RigidPhase) : ℝ := x.2.2 ⬝ᵥ x.2.2

lemma runningRotCost_def (x : RigidPhase) : runningRotCost x = x.2.2 ⬝ᵥ x.2.2 := rfl

theorem runningRotCost_nonneg (x : RigidPhase) : 0 ≤ runningRotCost x :=
  dotProduct_self_nonneg x.2.2

theorem runningRotCost_eq_zero_iff (x : RigidPhase) :
    runningRotCost x = 0 ↔ x.2.2 = 0 := dotProduct_self_eq_zero_iff x.2.2

/-- Terminal translational cost `L̄_{trm,1}(x, x̄_goal) = ‖ρ - ρ̄_goal‖₂²` (`main.tex:617`). -/
@[expose] def terminalTransCost (x xGoal : RigidPhase) : ℝ :=
  (x.1.1 - xGoal.1.1) ⬝ᵥ (x.1.1 - xGoal.1.1)

lemma terminalTransCost_def (x xGoal : RigidPhase) :
    terminalTransCost x xGoal = (x.1.1 - xGoal.1.1) ⬝ᵥ (x.1.1 - xGoal.1.1) := rfl

theorem terminalTransCost_nonneg (x xGoal : RigidPhase) : 0 ≤ terminalTransCost x xGoal :=
  dotProduct_self_nonneg _

theorem terminalTransCost_eq_zero_iff (x xGoal : RigidPhase) :
    terminalTransCost x xGoal = 0 ↔ x.1.1 = xGoal.1.1 := by
  rw [terminalTransCost_def, dotProduct_self_eq_zero_iff, sub_eq_zero]

/-- Terminal rotational orientation cost `‖R(ξ / ‖ξ‖₂) - R(ξ̄_goal)‖_F²` (`main.tex:618`). -/
@[expose] noncomputable def terminalRotCost (x xGoal : RigidPhase) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (quatRot (quatNormalize x.1.2) i j - quatRot xGoal.1.2 i j) ^ 2

lemma terminalRotCost_def (x xGoal : RigidPhase) :
    terminalRotCost x xGoal =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (quatRot (quatNormalize x.1.2) i j - quatRot xGoal.1.2 i j) ^ 2 := rfl

theorem terminalRotCost_nonneg (x xGoal : RigidPhase) : 0 ≤ terminalRotCost x xGoal :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Agreement of `terminalRotCost` with the squared Mathlib Frobenius norm. -/
theorem terminalRotCost_eq_frobenius_norm_sq (x xGoal : RigidPhase) :
    let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin 3) (n := Fin 3) (α := ℝ)
    terminalRotCost x xGoal = ‖quatRot (quatNormalize x.1.2) - quatRot xGoal.1.2‖ ^ 2 := by
  intro inst
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  norm_num [terminalRotCost_def, Real.norm_eq_abs, sq_abs]

/-- For nonzero `ξ = x.1.2` and unit `ξ̄_goal = xGoal.1.2`, `terminalRotCost x xGoal = 0` holds iff
`ξ / ‖ξ‖₂ = ±ξ̄_goal` (`SO(3)` double cover). -/
theorem terminalRotCost_eq_zero_iff {x xGoal : RigidPhase}
    (hx : x.1.2 ≠ 0) (hGoal : IsUnitQuat xGoal.1.2) :
    terminalRotCost x xGoal = 0 ↔
      quatNormalize x.1.2 = xGoal.1.2 ∨ quatNormalize x.1.2 = -xGoal.1.2 := by
  have hrot : terminalRotCost x xGoal = 0 ↔ quatRot (quatNormalize x.1.2) = quatRot xGoal.1.2 := by
    rw [terminalRotCost_def, Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Finset.mem_univ, forall_true_left,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), sq_eq_zero_iff, sub_eq_zero,
      ← Matrix.ext_iff]
  rw [hrot]
  let u1 : unitary ℍ[ℝ] := ⟨quatOfVec (quatNormalize x.1.2),
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr
      (isUnitQuat_iff_normSq.mp (isUnitQuat_quatNormalize hx))⟩
  let u2 : unitary ℍ[ℝ] := ⟨quatOfVec xGoal.1.2,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (isUnitQuat_iff_normSq.mp hGoal)⟩
  have hso3 : quatRot (quatNormalize x.1.2) = quatRot xGoal.1.2 ↔
      Quaternion.toSO3Hom u1 = Quaternion.toSO3Hom u2 := by
    rw [Subtype.ext_iff, Quaternion.toSO3Hom_val, Quaternion.toSO3Hom_val, quatRot_def, quatRot_def]
  rw [hso3, Quaternion.toSO3Hom_eq_iff]
  constructor
  · rintro (heq | hneg)
    · left; exact quatOfVec.injective (congrArg Subtype.val heq)
    · right; apply quatOfVec.injective; rw [map_neg]
      exact (congrArg Subtype.val hneg).trans (Unitary.coe_neg u2)
  · rintro (heq | hneg)
    · left; exact Subtype.ext (congrArg quatOfVec heq)
    · right; exact Subtype.ext <| by
        change quatOfVec (quatNormalize x.1.2) = -(quatOfVec xGoal.1.2); rw [hneg, map_neg]

@[simp] theorem terminalRotCost_self {x : RigidPhase} (hx : IsUnitQuat x.1.2) :
    terminalRotCost x x = 0 := by
  rw [terminalRotCost_eq_zero_iff (ne_zero_of_isUnitQuat hx) hx]
  exact Or.inl (quatNormalize_of_isUnitQuat hx)

/-- Nonnegative scalar cost weights `β_{c,1..4}, β_{r,1..4} ≥ 0` (`main.tex:624–631`). -/
@[ext]
structure OCPCostWeights where
  /-- Compliant running translational velocity weight `β_{c,1} ≥ 0`. -/
  βc1 : ℝ
  /-- Compliant running rotational velocity weight `β_{c,2} ≥ 0`. -/
  βc2 : ℝ
  /-- Compliant terminal translational error weight `β_{c,3} ≥ 0`. -/
  βc3 : ℝ
  /-- Compliant terminal rotational error weight `β_{c,4} ≥ 0`. -/
  βc4 : ℝ
  /-- Reference running translational velocity weight `β_{r,1} ≥ 0`. -/
  βr1 : ℝ
  /-- Reference running rotational velocity weight `β_{r,2} ≥ 0`. -/
  βr2 : ℝ
  /-- Reference terminal translational error weight `β_{r,3} ≥ 0`. -/
  βr3 : ℝ
  /-- Reference terminal rotational error weight `β_{r,4} ≥ 0`. -/
  βr4 : ℝ

namespace OCPCostWeights

/-- Nonnegativity of all eight running and terminal OCP cost weights (`main.tex:627, 632`). -/
@[expose] def IsNonneg (w : OCPCostWeights) : Prop :=
  0 ≤ w.βc1 ∧ 0 ≤ w.βc2 ∧ 0 ≤ w.βc3 ∧ 0 ≤ w.βc4 ∧
    0 ≤ w.βr1 ∧ 0 ≤ w.βr2 ∧ 0 ≤ w.βr3 ∧ 0 ≤ w.βr4

lemma isNonneg_def (w : OCPCostWeights) :
    w.IsNonneg = (0 ≤ w.βc1 ∧ 0 ≤ w.βc2 ∧ 0 ≤ w.βc3 ∧ 0 ≤ w.βc4 ∧
      0 ≤ w.βr1 ∧ 0 ≤ w.βr2 ∧ 0 ≤ w.βr3 ∧ 0 ≤ w.βr4) := rfl

@[simp, grind =] lemma isNonneg_iff (w : OCPCostWeights) :
    w.IsNonneg ↔ 0 ≤ w.βc1 ∧ 0 ≤ w.βc2 ∧ 0 ≤ w.βc3 ∧ 0 ≤ w.βc4 ∧
      0 ≤ w.βr1 ∧ 0 ≤ w.βr2 ∧ 0 ≤ w.βr3 ∧ 0 ≤ w.βr4 := Iff.rfl

end OCPCostWeights

/-- Compliant trajectory stage running cost `L_{run,c}(x)` (`main.tex:624`). -/
@[expose] def runningCostCompliant (w : OCPCostWeights) (x : RigidPhase) : ℝ :=
  w.βc1 * runningTransCost x + w.βc2 * runningRotCost x

lemma runningCostCompliant_def (w : OCPCostWeights) (x : RigidPhase) :
    runningCostCompliant w x = w.βc1 * runningTransCost x + w.βc2 * runningRotCost x := rfl

/-- Reference trajectory stage running cost `L_{run,r}(x)` (`main.tex:625`). -/
@[expose] def runningCostRef (w : OCPCostWeights) (x : RigidPhase) : ℝ :=
  w.βr1 * runningTransCost x + w.βr2 * runningRotCost x

lemma runningCostRef_def (w : OCPCostWeights) (x : RigidPhase) :
    runningCostRef w x = w.βr1 * runningTransCost x + w.βr2 * runningRotCost x := rfl

/-- Compliant trajectory terminal cost `L_{trm,c}(x, x̄_goal)` (`main.tex:629`). -/
@[expose] noncomputable def terminalCostCompliant (w : OCPCostWeights)
    (x xGoal : RigidPhase) : ℝ :=
  w.βc3 * terminalTransCost x xGoal + w.βc4 * terminalRotCost x xGoal

lemma terminalCostCompliant_def (w : OCPCostWeights) (x xGoal : RigidPhase) :
    terminalCostCompliant w x xGoal =
      w.βc3 * terminalTransCost x xGoal + w.βc4 * terminalRotCost x xGoal := rfl

/-- Reference trajectory terminal cost `L_{trm,r}(x, x̄_goal)` (`main.tex:630`). -/
@[expose] noncomputable def terminalCostRef (w : OCPCostWeights) (x xGoal : RigidPhase) : ℝ :=
  w.βr3 * terminalTransCost x xGoal + w.βr4 * terminalRotCost x xGoal

lemma terminalCostRef_def (w : OCPCostWeights) (x xGoal : RigidPhase) :
    terminalCostRef w x xGoal =
      w.βr3 * terminalTransCost x xGoal + w.βr4 * terminalRotCost x xGoal := rfl

theorem runningCostCompliant_nonneg {w : OCPCostWeights} (hw : w.IsNonneg) (x : RigidPhase) :
    0 ≤ runningCostCompliant w x :=
  add_nonneg (mul_nonneg hw.1 (runningTransCost_nonneg x))
    (mul_nonneg hw.2.1 (runningRotCost_nonneg x))

theorem runningCostRef_nonneg {w : OCPCostWeights} (hw : w.IsNonneg) (x : RigidPhase) :
    0 ≤ runningCostRef w x :=
  add_nonneg (mul_nonneg hw.2.2.2.2.1 (runningTransCost_nonneg x))
    (mul_nonneg hw.2.2.2.2.2.1 (runningRotCost_nonneg x))

theorem terminalCostCompliant_nonneg {w : OCPCostWeights} (hw : w.IsNonneg)
    (x xGoal : RigidPhase) : 0 ≤ terminalCostCompliant w x xGoal :=
  add_nonneg (mul_nonneg hw.2.2.1 (terminalTransCost_nonneg x xGoal))
    (mul_nonneg hw.2.2.2.1 (terminalRotCost_nonneg x xGoal))

theorem terminalCostRef_nonneg {w : OCPCostWeights} (hw : w.IsNonneg)
    (x xGoal : RigidPhase) : 0 ≤ terminalCostRef w x xGoal :=
  add_nonneg (mul_nonneg hw.2.2.2.2.2.2.1 (terminalTransCost_nonneg x xGoal))
    (mul_nonneg hw.2.2.2.2.2.2.2 (terminalRotCost_nonneg x xGoal))

/-- Multi-scenario total OCP objective `C(x, x̄_goal)` (`main.tex:634–637`). -/
@[expose] noncomputable def totalOCPCost (w : OCPCostWeights) {nScen N : ℕ}
    (xComp : Fin nScen → Fin (N + 1) → RigidPhase)
    (xRef : Fin (N + 1) → RigidPhase) (xGoal : RigidPhase) : ℝ :=
  (∑ k : Fin N, ∑ l : Fin nScen, runningCostCompliant w (xComp l k.succ)) +
    (∑ l : Fin nScen, terminalCostCompliant w (xComp l (Fin.last N)) xGoal) +
    (∑ k : Fin N, runningCostRef w (xRef k.succ)) +
    terminalCostRef w (xRef (Fin.last N)) xGoal

lemma totalOCPCost_def (w : OCPCostWeights) {nScen N : ℕ}
    (xComp : Fin nScen → Fin (N + 1) → RigidPhase)
    (xRef : Fin (N + 1) → RigidPhase) (xGoal : RigidPhase) :
    totalOCPCost w xComp xRef xGoal =
      (∑ k : Fin N, ∑ l : Fin nScen, runningCostCompliant w (xComp l k.succ)) +
        (∑ l : Fin nScen, terminalCostCompliant w (xComp l (Fin.last N)) xGoal) +
        (∑ k : Fin N, runningCostRef w (xRef k.succ)) +
        terminalCostRef w (xRef (Fin.last N)) xGoal := rfl

theorem totalOCPCost_nonneg {w : OCPCostWeights} (hw : w.IsNonneg) {nScen N : ℕ}
    (xComp : Fin nScen → Fin (N + 1) → RigidPhase)
    (xRef : Fin (N + 1) → RigidPhase) (xGoal : RigidPhase) :
    0 ≤ totalOCPCost w xComp xRef xGoal := by
  rw [totalOCPCost_def]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) (terminalCostRef_nonneg hw _ xGoal)
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ runningCostCompliant_nonneg hw _
  · exact Finset.sum_nonneg fun _ _ ↦ terminalCostCompliant_nonneg hw _ xGoal
  · exact Finset.sum_nonneg fun _ _ ↦ runningCostRef_nonneg hw _

/-- Quaternion normalization `quatNormalize` is $C^\infty$ on `{ξ : Fin 4 → ℝ | ξ ≠ 0}`. -/
theorem contDiffOn_quatNormalize {k : ℕ∞ω} :
    ContDiffOn ℝ k quatNormalize {ξ : Fin 4 → ℝ | ξ ≠ 0} := by
  rw [contDiffOn_pi]; intro i
  have hcoord : ∀ r : Fin 4, ContDiff ℝ k (fun ξ : Fin 4 → ℝ ↦ ξ r) := fun r ↦
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) r
  have hdot : ContDiff ℝ k (fun ξ : Fin 4 → ℝ ↦ ξ ⬝ᵥ ξ) := by
    simpa only [dotProduct] using ContDiff.sum fun r _ ↦ (hcoord r).mul (hcoord r)
  have hsqrt : ContDiffOn ℝ k (fun ξ : Fin 4 → ℝ ↦ Real.sqrt (ξ ⬝ᵥ ξ))
      {ξ : Fin 4 → ℝ | ξ ≠ 0} := by
    rw [show (fun ξ : Fin 4 → ℝ ↦ Real.sqrt (ξ ⬝ᵥ ξ)) =
        fun ξ : Fin 4 → ℝ ↦ (ξ ⬝ᵥ ξ) ^ (1 / 2 : ℝ) from funext fun ξ ↦ Real.sqrt_eq_rpow _]
    intro ξ hξ
    exact (ContDiffAt.comp (f := fun ξ : Fin 4 → ℝ ↦ ξ ⬝ᵥ ξ) ξ
      (Real.contDiffAt_rpow_const_of_ne (dotProduct_self_pos_of_ne_zero hξ).ne')
      hdot.contDiffAt).contDiffWithinAt
  have hdiv : ContDiffOn ℝ k (fun ξ : Fin 4 → ℝ ↦ ξ i / Real.sqrt (ξ ⬝ᵥ ξ))
      {ξ : Fin 4 → ℝ | ξ ≠ 0} :=
    (hcoord i).contDiffOn.div hsqrt fun ξ hξ ↦
      (Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero hξ)).ne'
  simpa only [quatNormalize_apply] using hdiv

private lemma contDiff_dotProduct_self {n : ℕ} {k : ℕ∞ω} :
    ContDiff ℝ k (fun v : Fin n → ℝ ↦ v ⬝ᵥ v) := by
  have hcoord : ∀ r : Fin n, ContDiff ℝ k (fun v : Fin n → ℝ ↦ v r) := fun r ↦
    contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) r
  simpa only [dotProduct] using ContDiff.sum fun r _ ↦ (hcoord r).mul (hcoord r)

theorem contDiff_runningTransCost {k : ℕ∞ω} : ContDiff ℝ k runningTransCost := by
  rw [show runningTransCost = fun x : RigidPhase ↦ x.2.1 ⬝ᵥ x.2.1 from
    funext runningTransCost_def]
  exact contDiff_dotProduct_self.comp contDiff_phaseSndVel

theorem contDiff_runningRotCost {k : ℕ∞ω} : ContDiff ℝ k runningRotCost := by
  rw [show runningRotCost = fun x : RigidPhase ↦ x.2.2 ⬝ᵥ x.2.2 from funext runningRotCost_def]
  exact contDiff_dotProduct_self.comp contDiff_phaseSndOmega

theorem contDiff_terminalTransCost (xGoal : RigidPhase) {k : ℕ∞ω} :
    ContDiff ℝ k (fun x : RigidPhase ↦ terminalTransCost x xGoal) := by
  rw [show (fun x : RigidPhase ↦ terminalTransCost x xGoal) =
      fun x : RigidPhase ↦ (x.1.1 - xGoal.1.1) ⬝ᵥ (x.1.1 - xGoal.1.1) from
    funext fun x ↦ terminalTransCost_def x xGoal]
  exact contDiff_dotProduct_self.comp (contDiff_phaseFstPos.sub contDiff_const)

theorem contDiffOn_terminalRotCost (xGoal : RigidPhase) {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun x : RigidPhase ↦ terminalRotCost x xGoal)
      {x : RigidPhase | x.1.2 ≠ 0} := by
  let s : Set RigidPhase := {x : RigidPhase | x.1.2 ≠ 0}
  have hnorm : ContDiffOn ℝ k (fun x : RigidPhase ↦ quatNormalize x.1.2) s :=
    contDiffOn_quatNormalize.comp contDiff_phaseFstQuat.contDiffOn fun _ hx ↦ hx
  have hrot := contDiff_quatRot.comp_contDiffOn hnorm
  rw [show (fun x : RigidPhase ↦ terminalRotCost x xGoal) =
      fun x : RigidPhase ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        (quatRot (quatNormalize x.1.2) i j - quatRot xGoal.1.2 i j) ^ 2 from
    funext fun x ↦ terminalRotCost_def x xGoal]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (((contDiffOn_pi.mp ((contDiffOn_pi.mp hrot) i)) j).sub contDiffOn_const).pow 2

private lemma contDiffOn_linearTerm {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {k : ℕ∞ω} (c₁ c₂ : ℝ) {f : Q → RigidPhase} (hf : ContDiff ℝ k f)
    (hc1 : ContDiff ℝ k runningTransCost) (hc2 : ContDiff ℝ k runningRotCost) (s : Set Q) :
    ContDiffOn ℝ k (fun x ↦ c₁ * runningTransCost (f x) + c₂ * runningRotCost (f x)) s :=
  ((contDiff_const.mul (hc1.comp hf)).add (contDiff_const.mul (hc2.comp hf))).contDiffOn

/-- The total OCP objective `totalOCPCost` is $C^\infty$ on the open set of trajectories whose
terminal quaternion orientations are nonzero (`main.tex:612–637`). -/
theorem contDiffOn_totalOCPCost (w : OCPCostWeights) {nScen N : ℕ} (xGoal : RigidPhase)
    {k : ℕ∞ω} :
    ContDiffOn ℝ k
      (fun x : (Fin nScen → Fin (N + 1) → RigidPhase) × (Fin (N + 1) → RigidPhase) ↦
        totalOCPCost w x.1 x.2 xGoal)
      {x | (∀ l : Fin nScen, (x.1 l (Fin.last N)).1.2 ≠ 0) ∧
        (x.2 (Fin.last N)).1.2 ≠ 0} := by
  let Traj := (Fin nScen → Fin (N + 1) → RigidPhase) × (Fin (N + 1) → RigidPhase)
  let s : Set Traj :=
    {x | (∀ l : Fin nScen, (x.1 l (Fin.last N)).1.2 ≠ 0) ∧ (x.2 (Fin.last N)).1.2 ≠ 0}
  have hcomp_eval : ∀ (l : Fin nScen) (j : Fin (N + 1)), ContDiff ℝ k (fun x : Traj ↦ x.1 l j) :=
    fun l j ↦ ((contDiff_apply ℝ (fun _ : Fin (N + 1) ↦ RigidPhase) j).comp
      (contDiff_apply ℝ (fun _ : Fin nScen ↦ Fin (N + 1) → RigidPhase) l)).comp contDiff_fst
  have href_eval : ∀ j : Fin (N + 1), ContDiff ℝ k (fun x : Traj ↦ x.2 j) := fun j ↦
    (contDiff_apply ℝ (fun _ : Fin (N + 1) ↦ RigidPhase) j).comp contDiff_snd
  have hrunC : ∀ (l : Fin nScen) (m : Fin N),
      ContDiffOn ℝ k (fun x : Traj ↦ runningCostCompliant w (x.1 l m.succ)) s := fun l m ↦ by
    rw [show (fun x : Traj ↦ runningCostCompliant w (x.1 l m.succ)) =
        fun x : Traj ↦ w.βc1 * runningTransCost (x.1 l m.succ) +
          w.βc2 * runningRotCost (x.1 l m.succ) from
      funext fun x ↦ runningCostCompliant_def w (x.1 l m.succ)]
    exact contDiffOn_linearTerm w.βc1 w.βc2 (hcomp_eval l m.succ)
      contDiff_runningTransCost contDiff_runningRotCost s
  have htrmC : ∀ l : Fin nScen,
      ContDiffOn ℝ k (fun x : Traj ↦ terminalCostCompliant w (x.1 l (Fin.last N)) xGoal) s :=
    fun l ↦ by
      rw [show (fun x : Traj ↦ terminalCostCompliant w (x.1 l (Fin.last N)) xGoal) =
          fun x : Traj ↦ w.βc3 * terminalTransCost (x.1 l (Fin.last N)) xGoal +
            w.βc4 * terminalRotCost (x.1 l (Fin.last N)) xGoal from
        funext fun x ↦ terminalCostCompliant_def w (x.1 l (Fin.last N)) xGoal]
      exact (contDiffOn_const.mul ((contDiff_terminalTransCost xGoal).comp_contDiffOn
        (hcomp_eval l (Fin.last N)).contDiffOn)).add (contDiffOn_const.mul
          ((contDiffOn_terminalRotCost xGoal).comp (hcomp_eval l (Fin.last N)).contDiffOn
            fun x hx ↦ hx.1 l))
  have hrunR : ∀ m : Fin N,
      ContDiffOn ℝ k (fun x : Traj ↦ runningCostRef w (x.2 m.succ)) s := fun m ↦ by
    rw [show (fun x : Traj ↦ runningCostRef w (x.2 m.succ)) =
        fun x : Traj ↦ w.βr1 * runningTransCost (x.2 m.succ) +
          w.βr2 * runningRotCost (x.2 m.succ) from
      funext fun x ↦ runningCostRef_def w (x.2 m.succ)]
    exact contDiffOn_linearTerm w.βr1 w.βr2 (href_eval m.succ)
      contDiff_runningTransCost contDiff_runningRotCost s
  have htrmR : ContDiffOn ℝ k (fun x : Traj ↦ terminalCostRef w (x.2 (Fin.last N)) xGoal) s := by
    rw [show (fun x : Traj ↦ terminalCostRef w (x.2 (Fin.last N)) xGoal) =
        fun x : Traj ↦ w.βr3 * terminalTransCost (x.2 (Fin.last N)) xGoal +
          w.βr4 * terminalRotCost (x.2 (Fin.last N)) xGoal from
      funext fun x ↦ terminalCostRef_def w (x.2 (Fin.last N)) xGoal]
    exact (contDiffOn_const.mul ((contDiff_terminalTransCost xGoal).comp_contDiffOn
      (href_eval (Fin.last N)).contDiffOn)).add (contDiffOn_const.mul
        ((contDiffOn_terminalRotCost xGoal).comp (href_eval (Fin.last N)).contDiffOn
          fun x hx ↦ hx.2))
  rw [show (fun x : Traj ↦ totalOCPCost w x.1 x.2 xGoal) =
      fun x : Traj ↦ (∑ m : Fin N, ∑ l : Fin nScen, runningCostCompliant w (x.1 l m.succ)) +
        (∑ l : Fin nScen, terminalCostCompliant w (x.1 l (Fin.last N)) xGoal) +
        (∑ m : Fin N, runningCostRef w (x.2 m.succ)) +
        terminalCostRef w (x.2 (Fin.last N)) xGoal from
    funext fun x ↦ totalOCPCost_def w x.1 x.2 xGoal]
  exact (((ContDiffOn.sum fun m _ ↦ ContDiffOn.sum fun l _ ↦ hrunC l m).add
    (ContDiffOn.sum fun l _ ↦ htrmC l)).add
    (ContDiffOn.sum fun m _ ↦ hrunR m)).add htrmR

theorem contDiffOn_totalOCPCost_of_all_nonzero (w : OCPCostWeights) {nScen N : ℕ}
    (xGoal : RigidPhase) {k : ℕ∞ω} :
    ContDiffOn ℝ k
      (fun x : (Fin nScen → Fin (N + 1) → RigidPhase) × (Fin (N + 1) → RigidPhase) ↦
        totalOCPCost w x.1 x.2 xGoal)
      {x | (∀ (l : Fin nScen) (j : Fin (N + 1)), (x.1 l j).1.2 ≠ 0) ∧
        ∀ j : Fin (N + 1), (x.2 j).1.2 ≠ 0} :=
  (contDiffOn_totalOCPCost w xGoal).mono fun _ hx ↦
    ⟨fun l ↦ hx.1 l (Fin.last N), hx.2 (Fin.last N)⟩

end CostFunction

/-! ### 4. Section 5.D: Homotopy Schedule and Convergence -/

section HomotopyProcedure

/-- Parameters of the homotopy continuation schedule (`main.tex:641–648`). -/
@[ext]
structure HomotopyParams where
  /-- Initial collision-detection smoothing parameter `τ₁ > 0`. -/
  τ₁ : ℝ
  /-- Initial contact-resolution smoothing/relaxation parameter `σ₁ > 0`. -/
  σ₁ : ℝ
  /-- Initial IPOPT barrier parameter `μ_{init,1} > 0`. -/
  μ₁ : ℝ
  /-- Collision smoothing contraction rate `κ_τ ∈ (0, 1)`. -/
  κτ : ℝ
  /-- Contact smoothing contraction rate `κ_σ ∈ (0, 1)`. -/
  κσ : ℝ
  /-- Barrier parameter contraction rate `κ_μ ∈ (0, 1)`. -/
  κμ : ℝ
  /-- Number of homotopy iterations `n_hom ∈ ℕ`. -/
  nHom : ℕ

namespace HomotopyParams

/-- Validity predicate for the homotopy schedule (`main.tex:642–648`). -/
@[expose] def IsValid (p : HomotopyParams) : Prop :=
  0 < p.τ₁ ∧ 0 < p.σ₁ ∧ 0 < p.μ₁ ∧
    p.κτ ∈ Set.Ioo 0 1 ∧ p.κσ ∈ Set.Ioo 0 1 ∧ p.κμ ∈ Set.Ioo 0 1 ∧ 0 < p.nHom

lemma isValid_def (p : HomotopyParams) :
    p.IsValid = (0 < p.τ₁ ∧ 0 < p.σ₁ ∧ 0 < p.μ₁ ∧
      p.κτ ∈ Set.Ioo 0 1 ∧ p.κσ ∈ Set.Ioo 0 1 ∧ p.κμ ∈ Set.Ioo 0 1 ∧ 0 < p.nHom) := rfl

@[simp, grind =] lemma isValid_iff (p : HomotopyParams) :
    p.IsValid ↔ 0 < p.τ₁ ∧ 0 < p.σ₁ ∧ 0 < p.μ₁ ∧
      p.κτ ∈ Set.Ioo 0 1 ∧ p.κσ ∈ Set.Ioo 0 1 ∧ p.κμ ∈ Set.Ioo 0 1 ∧ 0 < p.nHom := Iff.rfl

end HomotopyParams

/-- Geometric homotopy parameter sequence `x_n = κ ^ n * x₀` (`main.tex:644–646`). -/
@[expose] def homotopyUpdate (κ x₀ : ℝ) (n : ℕ) : ℝ := κ ^ n * x₀

lemma homotopyUpdate_def (κ x₀ : ℝ) (n : ℕ) : homotopyUpdate κ x₀ n = κ ^ n * x₀ := rfl

@[simp, grind =] theorem homotopyUpdate_zero (κ x₀ : ℝ) :
    homotopyUpdate κ x₀ 0 = x₀ := by simp [homotopyUpdate_def]

@[simp, grind =] theorem homotopyUpdate_succ (κ x₀ : ℝ) (n : ℕ) :
    homotopyUpdate κ x₀ (n + 1) = κ * homotopyUpdate κ x₀ n := by
  rw [homotopyUpdate_def, homotopyUpdate_def, pow_succ']; ring

theorem homotopyUpdate_pos {κ x₀ : ℝ} (hκ : 0 < κ) (hx₀ : 0 < x₀) (n : ℕ) :
    0 < homotopyUpdate κ x₀ n := mul_pos (pow_pos hκ n) hx₀

theorem homotopyUpdate_strictAnti {κ x₀ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) (hx₀ : 0 < x₀) :
    StrictAnti (homotopyUpdate κ x₀) := fun _ _ hmn ↦ by
  rw [homotopyUpdate_def, homotopyUpdate_def]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hκ.1 hκ.2 hmn) hx₀

theorem tendsto_homotopyUpdate {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) (x₀ : ℝ) :
    Tendsto (homotopyUpdate κ x₀) atTop (𝓝 0) := by
  rw [show homotopyUpdate κ x₀ = fun n : ℕ ↦ κ ^ n * x₀ from
    funext (homotopyUpdate_def κ x₀)]
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ.1.le hκ.2).mul_const x₀

/-- One-indexed homotopy parameter `x_n` for `n = 1, ..., n_hom` (`main.tex:644–648`). -/
@[expose] def homotopyParam (κ x₁ : ℝ) (n : ℕ) : ℝ := homotopyUpdate κ x₁ (n - 1)

lemma homotopyParam_def (κ x₁ : ℝ) (n : ℕ) :
    homotopyParam κ x₁ n = homotopyUpdate κ x₁ (n - 1) := rfl

@[simp, grind =] theorem homotopyParam_one (κ x₁ : ℝ) :
    homotopyParam κ x₁ 1 = x₁ := by simp [homotopyParam_def]

theorem homotopyParam_succ_of_pos (κ x₁ : ℝ) {n : ℕ} (hn : 0 < n) :
    homotopyParam κ x₁ (n + 1) = κ * homotopyParam κ x₁ n := by
  rw [homotopyParam_def, homotopyParam_def, Nat.add_sub_cancel]
  have hsub : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  conv_lhs => rw [← hsub]
  exact homotopyUpdate_succ κ x₁ (n - 1)

theorem homotopyParam_pos {κ x₁ : ℝ} (hκ : 0 < κ) (hx₁ : 0 < x₁) (n : ℕ) :
    0 < homotopyParam κ x₁ n := homotopyUpdate_pos hκ hx₁ (n - 1)

theorem tendsto_homotopyParam {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) (x₁ : ℝ) :
    Tendsto (homotopyParam κ x₁) atTop (𝓝 0) :=
  (tendsto_homotopyUpdate hκ x₁).comp (tendsto_sub_atTop_nat 1)

end HomotopyProcedure

/-! ### 5. Non-Vacuity Witness (Table 2 Peg-in-Hole Parameters) -/

section Witness

/-- Concrete joint non-vacuity witness instantiating the peg-in-hole impedance, OCP cost,
scenario offset, and homotopy parameters from Table 2 (`main.tex:906–925`). -/
theorem exists_impedance_cost_homotopy_witness :
    ∃ (imp : IsotropicImpedanceParams) (cost : OCPCostWeights) (hom : HomotopyParams)
      (qHat : Pose) (xRef xComp xGoal : RigidPhase),
      imp.IsValid ∧ cost.IsNonneg ∧ hom.IsValid ∧
      IsUnitQuat qHat.2 ∧ IsUnitQuat xRef.1.2 ∧ IsUnitQuat xComp.1.2 ∧ IsUnitQuat xGoal.1.2 ∧
      imp.kTrans = 50 ∧ imp.kRot = 5 ∧
      cost.βc1 = 1 ∧ cost.βc2 = 0.1 ∧ cost.βc3 = 10000 ∧ cost.βc4 = 1000 ∧
      cost.βr1 = 1 ∧ cost.βr2 = 0.1 ∧ cost.βr3 = 100 ∧ cost.βr4 = 10 ∧
      hom.τ₁ = 0.0025 ∧ hom.σ₁ = 0.00125 ∧ hom.μ₁ = 1 ∧
      hom.κτ = 0.5 ∧ hom.κσ = 0.5 ∧ hom.κμ = 0.1 ∧ hom.nHom = 5 ∧
      impedanceWrench imp xRef (statePerturb xComp qHat) = 0 ∧
      0 ≤ totalOCPCost cost (fun (_ : Fin 3) (_ : Fin 101) ↦ xComp)
        (fun (_ : Fin 101) ↦ xRef) xGoal := by
  let imp : IsotropicImpedanceParams :=
    { kTrans := 50, kRot := 5, dTrans := (10 : ℝ) • 1, dRot := (2 : ℝ) • 1 }
  let cost : OCPCostWeights :=
    { βc1 := 1, βc2 := 0.1, βc3 := 10000, βc4 := 1000
      βr1 := 1, βr2 := 0.1, βr3 := 100, βr4 := 10 }
  let hom : HomotopyParams :=
    { τ₁ := 0.0025, σ₁ := 0.00125, μ₁ := 1, κτ := 0.5, κσ := 0.5, κμ := 0.1, nHom := 5 }
  let qHat : Pose := transOffsetPose 0.02 ![0, 1, 0]
  let xRef : RigidPhase := (idPose, (0, 0))
  let xComp : RigidPhase := (posePerturbInv idPose qHat, (0, 0))
  let xGoal : RigidPhase := ((![0.1, 0, 0], idQuat), (0, 0))
  have himp : imp.IsValid := by norm_num [IsotropicImpedanceParams.isValid_iff, imp]
  have hcost : cost.IsNonneg := by norm_num [OCPCostWeights.isNonneg_iff, cost]
  have hhom : hom.IsValid := by norm_num [HomotopyParams.isValid_iff, hom]
  have hqHat : IsUnitQuat qHat.2 := isUnitQuat_transOffsetPose 0.02 ![0, 1, 0]
  have hxComp : IsUnitQuat xComp.1.2 := isUnitQuat_posePerturbInv isUnitQuat_idQuat hqHat
  have hwrench : impedanceWrench imp xRef (statePerturb xComp qHat) = 0 := by
    change impedanceWrench imp xRef (statePerturb (statePerturbInv xRef qHat) qHat) = 0
    rw [statePerturb_statePerturbInv xRef (ne_zero_of_isUnitQuat hqHat)]
    exact impedanceWrench_self imp (ne_zero_of_isUnitQuat isUnitQuat_idQuat)
  exact ⟨imp, cost, hom, qHat, xRef, xComp, xGoal, himp, hcost, hhom, hqHat, isUnitQuat_idQuat,
    hxComp, isUnitQuat_idQuat, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, hwrench, totalOCPCost_nonneg hcost _ _ _⟩

end Witness

end Papers.arxiv_2601_22849
