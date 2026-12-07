module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Enwerem, John S. Baras, Calin
   Belta, "FIRMGrasp: A Friction-Informed Risk Margin for Robust Grasp Synthesis",
   arXiv:2607.25049 (v2), https://arxiv.org/abs/2607.25049. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PolytopeInscribedRadius
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup

import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Grasp Parameterization, Coordinate Frames, 6D Wrench Map, and Friction Cones

This module formalizes the coordinate-frame kinematics, parametric hard-finger grasp model,
6D wrench space equivalence, and polyhedral Coulomb friction cones from Section 3 of
Enwerem–Baras–Belta (`arXiv:2607.25049v2`).

## Main declarations

* `SE3Pose`, `ContactFrame`, `ContactFrame.ofRotOC`, `ContactFrame.toObjectForce`,
  `HandKinematics`, `HandKinematics.Realizes`, `HardFingerGrasp`: rigid poses in $SE(3)$,
  local contact frames, hand forward kinematics, and hard-finger grasps.
* `IsGraspQuality`: signed grasp quality criterion (`0 < Q g ↔ IsClosed g`).
* `cross3`, `wrenchVec`, `inner_wrenchVec`, `norm_sq_wrenchVec`: 3D cross product on
  `EuclideanSpace ℝ (Fin 3)` and 6D force–torque wrench concatenation.
* `primitiveForce`, `polyhedralFrictionCone`, `coulomb_ineq_of_mem_polyhedralFrictionCone`:
  Coulomb friction cone generators and cone inequality.

## Source correspondence

Corresponds to `preprint.tex` (`arXiv:2607.25049v2`):

* `\label{fig:grspframes}` (`preprint.tex:186-248`): `SE3Pose`, `ContactFrame`,
  `ContactFrame.ofRotOC`, `ContactFrame.toObjectForce`, `HandKinematics`,
  `HandKinematics.Realizes`.
* `\label{def:graspparam}` (`preprint.tex:268-273`): `HardFingerGrasp`.
* `\label{def:graspqual}` (`preprint.tex:280-284`): `IsGraspQuality`.
* `\label{def:ctcforce}`, `\label{eq:coufcone}`
  (`preprint.tex:286-308`): `primitiveForce`, `polyhedralFrictionCone`,
  `coulomb_ineq_of_mem_polyhedralFrictionCone`.
-/

public section

open Metric Set
open scoped BigOperators Matrix NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2607_25049

/-! ### Coordinate frames, SE(3) poses, kinematics, and grasp parameterization -/

/-- Rigid-body pose in $SE(3) = SO(3) \ltimes \mathbb{R}^3$. -/
@[ext]
structure SE3Pose where
  /-- Orientation matrix $R \in SO(3)$. -/
  rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ
  /-- Translation vector $p \in \mathbb{R}^3$. -/
  trans : EuclideanSpace ℝ (Fin 3)

/-- The identity rigid-body pose in $SE(3)$. -/
noncomputable def SE3Pose.id : SE3Pose := ⟨1, 0⟩

/-- Definitional unfolding of `SE3Pose.id`. -/
theorem SE3Pose.id_def : SE3Pose.id = ⟨1, 0⟩ := by rfl

/-- Rigid transformation of a 3D point $p \in \mathbb{R}^3$ by a pose $X \in SE(3)$. -/
noncomputable def SE3Pose.act (X : SE3Pose) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (X.rot.1 *ᵥ EuclideanSpace.equiv (Fin 3) ℝ p) + X.trans

/-- Definitional unfolding of `SE3Pose.act`. -/
theorem SE3Pose.act_def (X : SE3Pose) (p : EuclideanSpace ℝ (Fin 3)) :
    X.act p =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm (X.rot.1 *ᵥ EuclideanSpace.equiv (Fin 3) ℝ p) +
        X.trans := by rfl

/-- Rotation of a free 3D vector $v \in \mathbb{R}^3$ by the rotational part of $X \in SE(3)$. -/
noncomputable def SE3Pose.rotVec (X : SE3Pose) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (X.rot.1 *ᵥ EuclideanSpace.equiv (Fin 3) ℝ v)

/-- Definitional unfolding of `SE3Pose.rotVec`. -/
theorem SE3Pose.rotVec_def (X : SE3Pose) (v : EuclideanSpace ℝ (Fin 3)) :
    X.rotVec v =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm (X.rot.1 *ᵥ EuclideanSpace.equiv (Fin 3) ℝ v) := by
  rfl

/-- Composition of two $SE(3)$ rigid poses. -/
noncomputable def SE3Pose.comp (X Y : SE3Pose) : SE3Pose :=
  ⟨X.rot * Y.rot, X.act Y.trans⟩

/-- Definitional unfolding of `SE3Pose.comp`. -/
theorem SE3Pose.comp_def (X Y : SE3Pose) : X.comp Y = ⟨X.rot * Y.rot, X.act Y.trans⟩ := by rfl

/-- `SE3Pose.id` acts as the identity map on $\mathbb{R}^3$. -/
@[simp, grind =]
theorem SE3Pose.id_act (p : EuclideanSpace ℝ (Fin 3)) : SE3Pose.id.act p = p := by
  simp [SE3Pose.act_def, SE3Pose.id_def]

/-- `SE3Pose.comp` acts by function composition on $\mathbb{R}^3$. -/
@[simp, grind =]
theorem SE3Pose.comp_act (X Y : SE3Pose) (p : EuclideanSpace ℝ (Fin 3)) :
    (X.comp Y).act p = X.act (Y.act p) := by
  simp only [SE3Pose.comp_def, SE3Pose.act_def, Submonoid.coe_mul, map_add,
    ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  abel

/-- Rotational action of $SE(3)$ preserves inner products. -/
@[simp, grind =]
theorem SE3Pose.inner_rotVec (X : SE3Pose) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (X.rotVec u) (X.rotVec v) = inner ℝ u v := by
  have hO : X.rot.1ᵀ * X.rot.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp X.rot.2.1
  change (EuclideanSpace.equiv (Fin 3) ℝ (X.rotVec v)) ⬝ᵥ
      (EuclideanSpace.equiv (Fin 3) ℝ (X.rotVec u)) =
    (EuclideanSpace.equiv (Fin 3) ℝ v) ⬝ᵥ (EuclideanSpace.equiv (Fin 3) ℝ u)
  rw [SE3Pose.rotVec_def, SE3Pose.rotVec_def, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]

/-- Rotational action of $SE(3)$ preserves Euclidean norms. -/
@[simp, grind =]
theorem SE3Pose.norm_rotVec (X : SE3Pose) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖X.rotVec v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, X.inner_rotVec]

/-- Rigid pose action preserves Euclidean distances. -/
@[simp, grind =]
theorem SE3Pose.dist_act (X : SE3Pose) (p q : EuclideanSpace ℝ (Fin 3)) :
    dist (X.act p) (X.act q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : X.act p - X.act q = X.rotVec (p - q) := by
    rw [SE3Pose.act_def, SE3Pose.act_def, SE3Pose.rotVec_def, add_sub_add_right_eq_sub,
      ← ContinuousLinearEquiv.map_sub, ← Matrix.mulVec_sub]
    simp only [map_sub]
  rw [hsub, X.norm_rotVec]

/-- Local contact frame $\{\mathcal{F}^{C_i}\} = (p^{(i)}, \{t_x^{(i)}, t_y^{(i)}, n^{(i)}\})$
at contact point $p^{(i)} \in \mathbb{R}^3$. -/
@[ext]
structure ContactFrame where
  /-- Contact point $p^{(i)} \in \mathbb{R}^3$ in the object frame. -/
  point : EuclideanSpace ℝ (Fin 3)
  /-- First unit tangent axis $t_x^{(i)}$. -/
  tangentX : EuclideanSpace ℝ (Fin 3)
  /-- Second unit tangent axis $t_y^{(i)}$. -/
  tangentY : EuclideanSpace ℝ (Fin 3)
  /-- Unit inward surface normal $n^{(i)}$. -/
  normal : EuclideanSpace ℝ (Fin 3)
  /-- Orthonormality of $\{t_x^{(i)}, t_y^{(i)}, n^{(i)}\}$. -/
  orthonormal : Orthonormal ℝ ![tangentX, tangentY, normal]

/-- Norm of the first tangent axis of a `ContactFrame` is `1`. -/
@[simp, grind =]
theorem ContactFrame.norm_tangentX (c : ContactFrame) : ‖c.tangentX‖ = 1 :=
  c.orthonormal.norm_eq_one 0

/-- Norm of the second tangent axis of a `ContactFrame` is `1`. -/
@[simp, grind =]
theorem ContactFrame.norm_tangentY (c : ContactFrame) : ‖c.tangentY‖ = 1 :=
  c.orthonormal.norm_eq_one 1

/-- Norm of the inward normal of a `ContactFrame` is `1`. -/
@[simp, grind =]
theorem ContactFrame.norm_normal (c : ContactFrame) : ‖c.normal‖ = 1 :=
  c.orthonormal.norm_eq_one 2

/-- Orthogonality between `tangentX` and `normal`. -/
@[simp, grind =]
theorem ContactFrame.inner_tangentX_normal (c : ContactFrame) :
    inner ℝ c.tangentX c.normal = 0 :=
  c.orthonormal.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2)

/-- Orthogonality between `tangentY` and `normal`. -/
@[simp, grind =]
theorem ContactFrame.inner_tangentY_normal (c : ContactFrame) :
    inner ℝ c.tangentY c.normal = 0 :=
  c.orthonormal.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2)

/-- Orthogonality between `tangentX` and `tangentY`. -/
@[simp, grind =]
theorem ContactFrame.inner_tangentX_tangentY (c : ContactFrame) :
    inner ℝ c.tangentX c.tangentY = 0 :=
  c.orthonormal.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)

/-- Construct a `ContactFrame` from a contact position and the contact-to-object rotation matrix
$R_{OC} \in SO(3)$ whose columns define $t_x$, $t_y$, and $n$. -/
noncomputable def ContactFrame.ofRotOC (point : EuclideanSpace ℝ (Fin 3))
    (rotOC : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ContactFrame where
  point := point
  tangentX := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun k ↦ rotOC.1 k 0)
  tangentY := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun k ↦ rotOC.1 k 1)
  normal := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun k ↦ rotOC.1 k 2)
  orthonormal := by
    have hO : rotOC.1ᵀ * rotOC.1 = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp rotOC.2.1
    rw [orthonormal_iff_ite]
    intro i j
    have hij : ∑ k : Fin 3, rotOC.1 k j * rotOC.1 k i = if i = j then 1 else 0 := by
      have h := congrFun (congrFun hO j) i
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, eq_comm] using h
    have hcol (m : Fin 3) :
        (EuclideanSpace.equiv (Fin 3) ℝ)
          (![(EuclideanSpace.equiv (Fin 3) ℝ).symm (fun k ↦ rotOC.1 k 0),
             (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun k ↦ rotOC.1 k 1),
             (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun k ↦ rotOC.1 k 2)] m) =
        fun k ↦ rotOC.1 k m := by
      fin_cases m <;> rfl
    change (EuclideanSpace.equiv (Fin 3) ℝ _) ⬝ᵥ (EuclideanSpace.equiv (Fin 3) ℝ _) = _
    rw [hcol j, hcol i]
    simpa only [dotProduct] using hij

/-- The contact point of `ContactFrame.ofRotOC point rotOC` equals `point`. -/
@[simp, grind =]
theorem ContactFrame.ofRotOC_point (point : EuclideanSpace ℝ (Fin 3))
    (rotOC : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (ContactFrame.ofRotOC point rotOC).point = point := by rfl

/-- Map a contact-frame force `fLocal` into the object frame using the frame basis
`{tangentX, tangentY, normal}` (`fig:grspframes`). -/
def ContactFrame.toObjectForce (c : ContactFrame) (fLocal : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  fLocal 0 • c.tangentX + fLocal 1 • c.tangentY + fLocal 2 • c.normal

/-- Definitional unfolding of `ContactFrame.toObjectForce`. -/
theorem ContactFrame.toObjectForce_def (c : ContactFrame) (fLocal : EuclideanSpace ℝ (Fin 3)) :
    c.toObjectForce fLocal =
      fLocal 0 • c.tangentX + fLocal 1 • c.tangentY + fLocal 2 • c.normal := by rfl

/-- For a contact frame built from $R_{OC} \in SO(3)$, `toObjectForce` coincides with left
multiplication by $R_{OC}$. -/
@[simp, grind =]
theorem ContactFrame.toObjectForce_ofRotOC (point : EuclideanSpace ℝ (Fin 3))
    (rotOC : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (fLocal : EuclideanSpace ℝ (Fin 3)) :
    (ContactFrame.ofRotOC point rotOC).toObjectForce fLocal =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (rotOC.1 *ᵥ EuclideanSpace.equiv (Fin 3) ℝ fLocal) := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  ext k
  rw [ContactFrame.toObjectForce_def, ContactFrame.ofRotOC]
  simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  change fLocal 0 * rotOC.1 k 0 + fLocal 1 * rotOC.1 k 1 + fLocal 2 * rotOC.1 k 2 =
    rotOC.1 k 0 * fLocal 0 + rotOC.1 k 1 * fLocal 1 + rotOC.1 k 2 * fLocal 2
  ring

/-- Forward-kinematics map $\mathrm{FK}(q_h, X^o)$ mapping a hand configuration
$q_h \in \mathbb{R}^{n_h}$ and object pose $X^o \in SE(3)$ to up to $N_{\max}$ contact frames. -/
structure HandKinematics (nh nMax : ℕ) where
  /-- Forward kinematics returning active contact count $n_c \le N_{\max}$ and contact frames. -/
  fk : EuclideanSpace ℝ (Fin nh) → SE3Pose → (nc : ℕ) × (Fin nc → ContactFrame)
  /-- Active contact count never exceeds fingertip budget $N_{\max}$. -/
  card_le : ∀ q X, (fk q X).1 ≤ nMax

/-- Parametric hard-finger grasp $g = (\mathcal{C}, q_h, X^o)$ with active contact count
`nc ≥ 1`, cone edge count `ns ≥ 1`, linearized polyhedral friction cones whose tangent generators
come in opposing pairs (`preprint.tex`, Definitions 1 & 3). -/
structure HardFingerGrasp (nh : ℕ) where
  /-- Number of active contacts $n_c \ge 1$. -/
  nc : ℕ
  /-- Positivity of active contact count $0 < n_c$. -/
  nc_pos : 0 < nc
  /-- Number of linearized friction-cone tangent generators $n_s \ge 1$ per contact. -/
  ns : ℕ
  /-- Positivity of friction-cone generator count $0 < n_s$. -/
  ns_pos : 0 < ns
  /-- Contact frames $(p^{(i)}, \{\mathcal{F}^{C_i}\})$ for $i = 1, \dots, n_c$. -/
  contacts : Fin nc → ContactFrame
  /-- Robotic hand joint configuration $q_h \in \mathbb{R}^{n_h}$. -/
  handConfig : EuclideanSpace ℝ (Fin nh)
  /-- Rigid object pose $X^o \in SE(3)$ in the hand frame. -/
  objectPose : SE3Pose
  /-- Object center of mass $o \in \mathbb{R}^3$. -/
  com : EuclideanSpace ℝ (Fin 3)
  /-- Unit tangent cone edge directions $\hat{t}_{ij} \in \mathrm{span}\{t_x^{(i)},
  t_y^{(i)}\}$. -/
  unitTangent : Fin nc → Fin ns → EuclideanSpace ℝ (Fin 3)
  /-- Each tangent generator lies in the local contact tangent plane. -/
  unitTangent_mem_span : ∀ i j,
    unitTangent i j ∈ Submodule.span ℝ {(contacts i).tangentX, (contacts i).tangentY}
  /-- Each tangent generator has unit Euclidean norm. -/
  norm_unitTangent : ∀ i j, ‖unitTangent i j‖ = 1
  /-- Opposing-generator pairing index $j \mapsto j'$. -/
  opp : Fin nc → Fin ns → Fin ns
  /-- Each tangent generator is paired with its negative $\hat{t}_{i, \mathrm{opp}(i,j)} =
  -\hat{t}_{ij}$. -/
  unitTangent_opp : ∀ i j, unitTangent i (opp i j) = -unitTangent i j

/-- Active contact count of a `HardFingerGrasp` is nonzero. -/
scoped instance instNeZeroNc {nh : ℕ} (g : HardFingerGrasp nh) : NeZero g.nc := ⟨g.nc_pos.ne'⟩

/-- Friction-cone generator count of a `HardFingerGrasp` is nonzero. -/
scoped instance instNeZeroNs {nh : ℕ} (g : HardFingerGrasp nh) : NeZero g.ns := ⟨g.ns_pos.ne'⟩

/-- Feasibility of a `HardFingerGrasp` relative to a hand kinematics model `kin`: the contact
count is within `nMax` and `g.contacts` equals the forward-kinematics contact set. -/
def HandKinematics.Realizes {nh nMax : ℕ} (kin : HandKinematics nh nMax)
    (g : HardFingerGrasp nh) : Prop :=
  g.nc ≤ nMax ∧ ∃ h : (kin.fk g.handConfig g.objectPose).1 = g.nc,
    ∀ i : Fin g.nc, g.contacts i = (kin.fk g.handConfig g.objectPose).2 (Fin.cast h.symm i)

/-- Definitional unfolding of `HandKinematics.Realizes`. -/
theorem HandKinematics.realizes_def {nh nMax : ℕ} (kin : HandKinematics nh nMax)
    (g : HardFingerGrasp nh) :
    kin.Realizes g =
      (g.nc ≤ nMax ∧ ∃ h : (kin.fk g.handConfig g.objectPose).1 = g.nc,
        ∀ i : Fin g.nc,
          g.contacts i = (kin.fk g.handConfig g.objectPose).2 (Fin.cast h.symm i)) := by rfl

/-- Characterization of `HandKinematics.Realizes`. -/
@[simp, grind =]
theorem HandKinematics.realizes_iff {nh nMax : ℕ} {kin : HandKinematics nh nMax}
    {g : HardFingerGrasp nh} :
    kin.Realizes g ↔
      g.nc ≤ nMax ∧ ∃ h : (kin.fk g.handConfig g.objectPose).1 = g.nc,
        ∀ i : Fin g.nc,
          g.contacts i = (kin.fk g.handConfig g.objectPose).2 (Fin.cast h.symm i) := Iff.rfl

/-- Every tangent generator $\hat{t}_{ij}$ is orthogonal to the contact normal $n^{(i)}$. -/
@[simp, grind =]
theorem HardFingerGrasp.inner_normal_unitTangent {nh : ℕ}
    (g : HardFingerGrasp nh) (i : Fin g.nc) (j : Fin g.ns) :
    inner ℝ (g.contacts i).normal (g.unitTangent i j) = 0 := by
  have hmem := g.unitTangent_mem_span i j
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  rw [← hab, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [real_inner_comm (g.contacts i).tangentX (g.contacts i).normal,
    (g.contacts i).inner_tangentX_normal,
    real_inner_comm (g.contacts i).tangentY (g.contacts i).normal,
    (g.contacts i).inner_tangentY_normal]
  ring

/-- Orthogonality of $\hat{t}_{ij}$ and $n^{(i)}$ with tangent on the left. -/
@[simp, grind =]
theorem HardFingerGrasp.inner_unitTangent_normal {nh : ℕ}
    (g : HardFingerGrasp nh) (i : Fin g.nc) (j : Fin g.ns) :
    inner ℝ (g.unitTangent i j) (g.contacts i).normal = 0 := by
  rw [real_inner_comm, g.inner_normal_unitTangent]

/-- Signed grasp quality criterion (`def:graspqual`): a quality function $Q : \mathcal{G} \to
\mathbb{R}$ is strictly positive if and only if the grasp attains `IsClosed`. -/
def IsGraspQuality {G : Type*} (IsClosed : G → Prop) (Q : G → ℝ) : Prop :=
  ∀ g, 0 < Q g ↔ IsClosed g

/-- Definitional unfolding of `IsGraspQuality`. -/
theorem isGraspQuality_def {G : Type*} (IsClosed : G → Prop) (Q : G → ℝ) :
    IsGraspQuality IsClosed Q = ∀ g, 0 < Q g ↔ IsClosed g := by rfl

/-- Characterization of `IsGraspQuality`. -/
@[simp, grind =]
theorem isGraspQuality_iff {G : Type*} {IsClosed : G → Prop} {Q : G → ℝ} :
    IsGraspQuality IsClosed Q ↔ ∀ g, 0 < Q g ↔ IsClosed g := Iff.rfl

/-- Contrapositive characterization: for any grasp quality function `Q`, `Q g ≤ 0` if and only if
`¬ IsClosed g`. -/
theorem IsGraspQuality.nonpos_iff_not {G : Type*} {IsClosed : G → Prop} {Q : G → ℝ}
    (hQ : IsGraspQuality IsClosed Q) (g : G) : Q g ≤ 0 ↔ ¬ IsClosed g := by
  rw [← not_lt, (hQ g).not]

/-! ### 3D cross product, 6D wrench space, and polyhedral friction cones -/

/-- Bilinear 3D cross product on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cross3 :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u :=
    { toFun := fun v ↦
        (EuclideanSpace.equiv (Fin 3) ℝ).symm
          (EuclideanSpace.equiv (Fin 3) ℝ u ⨯₃ EuclideanSpace.equiv (Fin 3) ℝ v)
      map_add' := fun v₁ v₂ ↦ by simp only [map_add]
      map_smul' := fun c v ↦ by simp only [map_smul, RingHom.id_apply] }
  map_add' u₁ u₂ := by
    ext v k
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, PiLp.add_apply, map_add]
  map_smul' c u := by
    ext v k
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, PiLp.smul_apply,
      smul_eq_mul, RingHom.id_apply, map_smul]

/-- Definitional unfolding of `cross3`. -/
theorem cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (EuclideanSpace.equiv (Fin 3) ℝ u ⨯₃ EuclideanSpace.equiv (Fin 3) ℝ v) := by rfl

/-- Coordinate-wise evaluation of `cross3`. -/
@[simp, grind =]
theorem cross3_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace.equiv (Fin 3) ℝ (cross3 u v) =
      EuclideanSpace.equiv (Fin 3) ℝ u ⨯₃ EuclideanSpace.equiv (Fin 3) ℝ v := by
  rw [cross3_def, ContinuousLinearEquiv.apply_symm_apply]

/-- Self cross product vanishes. -/
@[simp, grind =]
theorem cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  simp only [cross3_apply, cross_self, map_zero]

/-- Antisymmetry of `cross3`. -/
theorem cross3_antisymm (u v : EuclideanSpace ℝ (Fin 3)) : cross3 u v = -cross3 v u := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  rw [cross3_apply, map_neg, cross3_apply, ← cross_anticomm]

/-- Rotation covariance of `cross3` under $SE(3)$ orientation matrices. -/
theorem SE3Pose.rotVec_cross3 (X : SE3Pose) (u v : EuclideanSpace ℝ (Fin 3)) :
    X.rotVec (cross3 u v) = cross3 (X.rotVec u) (X.rotVec v) := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  simp only [SE3Pose.rotVec_def, cross3_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact (Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup X.rot.2
    (EuclideanSpace.equiv (Fin 3) ℝ u) (EuclideanSpace.equiv (Fin 3) ℝ v)).symm

private lemma fin_addNat_three (i : Fin 3) : i.addNat 3 = Fin.natAdd 3 i :=
  Fin.ext (Nat.add_comm _ _)

private lemma fin_append_addNat_three (a b : Fin 3 → ℝ) (i : Fin 3) :
    Fin.append a b (i.addNat 3) = b i := by
  rw [fin_addNat_three, Fin.append_right]

private noncomputable def wrenchVecLinear :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun ft :=
    (EuclideanSpace.equiv (Fin 6) ℝ).symm
      (Fin.append (EuclideanSpace.equiv (Fin 3) ℝ ft.1) (EuclideanSpace.equiv (Fin 3) ℝ ft.2))
  invFun w :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ EuclideanSpace.equiv (Fin 6) ℝ w (i.castAdd 3),
     (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ EuclideanSpace.equiv (Fin 6) ℝ w (i.natAdd 3))
  map_add' x y := by
    apply (EuclideanSpace.equiv (Fin 6) ℝ).injective
    ext k
    simp only [Prod.fst_add, Prod.snd_add, map_add, ContinuousLinearEquiv.apply_symm_apply,
      Pi.add_apply]
    refine Fin.addCases (m := 3) (n := 3) (fun i ↦ ?_) (fun i ↦ ?_) k
    · simp [Fin.append_left]
    · simp [fin_append_addNat_three]
  map_smul' c x := by
    apply (EuclideanSpace.equiv (Fin 6) ℝ).injective
    ext k
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
      ContinuousLinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
    refine Fin.addCases (m := 3) (n := 3) (fun i ↦ ?_) (fun i ↦ ?_) k
    · simp [Fin.append_left]
    · simp [fin_append_addNat_three]
  left_inv x := by
    ext i
    · change (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i ↦ Fin.append (EuclideanSpace.equiv (Fin 3) ℝ x.1)
          (EuclideanSpace.equiv (Fin 3) ℝ x.2) (i.castAdd 3)) i = x.1 i
      simp [Fin.append_left]
    · change (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i ↦ Fin.append (EuclideanSpace.equiv (Fin 3) ℝ x.1)
          (EuclideanSpace.equiv (Fin 3) ℝ x.2) (i.natAdd 3)) i = x.2 i
      simp [fin_append_addNat_three]
  right_inv w := by
    apply (EuclideanSpace.equiv (Fin 6) ℝ).injective
    ext k
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    refine Fin.addCases (m := 3) (n := 3) (fun i ↦ ?_) (fun i ↦ ?_) k
    · simp [Fin.append_left]
    · simp [fin_append_addNat_three]

/-- Continuous linear equivalence concatenating force $f \in \mathbb{R}^3$ and torque
$\tau \in \mathbb{R}^3$ into 6D wrench space $\mathbb{R}^6$. -/
noncomputable def wrenchVec :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  wrenchVecLinear.toContinuousLinearEquiv

/-- Force coordinates (`0..2`) of `wrenchVec (f, τ)`. -/
@[simp, grind =]
theorem wrenchVec_apply_castAdd (f τ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    wrenchVec (f, τ) (Fin.castAdd 3 i) = f i := by
  change (EuclideanSpace.equiv (Fin 6) ℝ (wrenchVecLinear (f, τ))) (Fin.castAdd 3 i) = f i
  dsimp [wrenchVecLinear]
  rw [ContinuousLinearEquiv.apply_symm_apply, Fin.append_left]
  rfl

/-- Torque coordinates (`3..5`) of `wrenchVec (f, τ)`. -/
@[simp, grind =]
theorem wrenchVec_apply_natAdd (f τ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    wrenchVec (f, τ) (Fin.natAdd 3 i) = τ i := by
  change (EuclideanSpace.equiv (Fin 6) ℝ (wrenchVecLinear (f, τ))) (Fin.natAdd 3 i) = τ i
  dsimp [wrenchVecLinear]
  rw [ContinuousLinearEquiv.apply_symm_apply, Fin.append_right]
  rfl

/-- Inner product on 6D wrenches splits orthogonally into force and torque inner products. -/
@[simp, grind =]
theorem inner_wrenchVec (f₁ τ₁ f₂ τ₂ : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (wrenchVec (f₁, τ₁)) (wrenchVec (f₂, τ₂)) = inner ℝ f₁ f₂ + inner ℝ τ₁ τ₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change ∑ i : Fin (3 + 3), (wrenchVec (f₂, τ₂)) i * (wrenchVec (f₁, τ₁)) i = _
  rw [Fin.sum_univ_add]
  simp only [wrenchVec_apply_castAdd, wrenchVec_apply_natAdd]

/-- Squared Euclidean norm of `wrenchVec (f, τ)` is `‖f‖ ^ 2 + ‖τ‖ ^ 2`. -/
@[simp, grind =]
theorem norm_sq_wrenchVec (f τ : EuclideanSpace ℝ (Fin 3)) :
    ‖wrenchVec (f, τ)‖ ^ 2 = ‖f‖ ^ 2 + ‖τ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_wrenchVec, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Primitive contact force $\phi_{ij}(\mu) = n^{(i)} + \mu \hat{t}_{ij}$ (`eq:coufcone`, unit
normal force $f^{(i)}_{n,j} = 1$). -/
def primitiveForce {nh : ℕ} (g : HardFingerGrasp nh) (μ : ℝ)
    (i : Fin g.nc) (j : Fin g.ns) : EuclideanSpace ℝ (Fin 3) :=
  (g.contacts i).normal + μ • g.unitTangent i j

/-- Definitional unfolding of `primitiveForce`. -/
theorem primitiveForce_def {nh : ℕ} (g : HardFingerGrasp nh) (μ : ℝ)
    (i : Fin g.nc) (j : Fin g.ns) :
    primitiveForce g μ i j = (g.contacts i).normal + μ • g.unitTangent i j := by rfl

/-- Normal projection of every primitive contact force equals `1`. -/
@[simp, grind =]
theorem inner_normal_primitiveForce {nh : ℕ} (g : HardFingerGrasp nh) (μ : ℝ)
    (i : Fin g.nc) (j : Fin g.ns) :
    inner ℝ (g.contacts i).normal (primitiveForce g μ i j) = 1 := by
  rw [primitiveForce_def, inner_add_right, real_inner_smul_right, g.inner_normal_unitTangent,
    mul_zero, add_zero, real_inner_self_eq_norm_sq, (g.contacts i).norm_normal, one_pow]

/-- Euclidean norm of `primitiveForce g μ i j` equals $\sqrt{1 + \mu^2}$ (`ssec:baselines`). -/
@[simp, grind =]
theorem norm_primitiveForce {nh : ℕ} (g : HardFingerGrasp nh) (μ : ℝ)
    (i : Fin g.nc) (j : Fin g.ns) :
    ‖primitiveForce g μ i j‖ = Real.sqrt (1 + μ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [← real_inner_self_eq_norm_sq, primitiveForce_def, inner_add_left, inner_add_right,
    inner_add_right]
  simp_rw [real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, (g.contacts i).norm_normal,
    g.inner_normal_unitTangent, g.inner_unitTangent_normal, real_inner_self_eq_norm_sq,
    g.norm_unitTangent]
  ring

/-- Linearized polyhedral friction cone $\mathfrak{C}^{(i)}(\mu)$ (`eq:polyfriccone`). -/
def polyhedralFrictionCone {nh : ℕ} (g : HardFingerGrasp nh) (μ : ℝ)
    (i : Fin g.nc) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {F | ∃ α : Fin g.ns → ℝ, (∀ j, 0 ≤ α j) ∧ F = ∑ j, α j • primitiveForce g μ i j}

/-- Membership characterization for `polyhedralFrictionCone`. -/
@[simp, grind =]
theorem mem_polyhedralFrictionCone {nh : ℕ} {g : HardFingerGrasp nh} {μ : ℝ}
    {i : Fin g.nc} {F : EuclideanSpace ℝ (Fin 3)} :
    F ∈ polyhedralFrictionCone g μ i ↔
      ∃ α : Fin g.ns → ℝ, (∀ j, 0 ≤ α j) ∧ F = ∑ j, α j • primitiveForce g μ i j := Iff.rfl

/-- `polyhedralFrictionCone` is a convex cone containing `0` and all primitive forces. -/
theorem convex_polyhedralFrictionCone {nh : ℕ} (g : HardFingerGrasp nh) (μ : ℝ)
    (i : Fin g.nc) : Convex ℝ (polyhedralFrictionCone g μ i) := by
  rintro x ⟨α, hα, rfl⟩ y ⟨β, hβ, rfl⟩ a b ha hb _
  refine ⟨fun j ↦ a * α j + b * β j, fun j ↦ by positivity [hα j, hβ j], ?_⟩
  simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- Every force in the polyhedral friction cone satisfies nonnegative normal component and
Coulomb's tangential bound $\|F_t\| \le \mu F_n$ whenever $0 \le \mu$. -/
theorem coulomb_ineq_of_mem_polyhedralFrictionCone {nh : ℕ} {g : HardFingerGrasp nh}
    {μ : ℝ} (hμ : 0 ≤ μ) {i : Fin g.nc} {F : EuclideanSpace ℝ (Fin 3)}
    (hF : F ∈ polyhedralFrictionCone g μ i) :
    0 ≤ inner ℝ (g.contacts i).normal F ∧
      ‖F - inner ℝ (g.contacts i).normal F • (g.contacts i).normal‖ ≤
        μ * inner ℝ (g.contacts i).normal F := by
  obtain ⟨α, hα, rfl⟩ := hF
  have hfn : inner ℝ (g.contacts i).normal (∑ j, α j • primitiveForce g μ i j) = ∑ j, α j := by
    simp_rw [inner_sum, real_inner_smul_right, inner_normal_primitiveForce, mul_one]
  have hsum_nn : 0 ≤ ∑ j, α j := Finset.sum_nonneg fun j _ ↦ hα j
  refine ⟨hfn ▸ hsum_nn, ?_⟩
  have hft : (∑ j, α j • primitiveForce g μ i j) -
      inner ℝ (g.contacts i).normal (∑ j, α j • primitiveForce g μ i j) • (g.contacts i).normal =
      μ • ∑ j, α j • g.unitTangent i j := by
    rw [hfn, Finset.sum_smul]
    simp_rw [primitiveForce_def, smul_add, Finset.sum_add_distrib, add_sub_cancel_left,
      smul_comm _ μ, ← Finset.smul_sum]
  rw [hft, hfn, norm_smul, Real.norm_of_nonneg hμ]
  refine mul_le_mul_of_nonneg_left ?_ hμ
  calc ‖∑ j, α j • g.unitTangent i j‖
      ≤ ∑ j, ‖α j • g.unitTangent i j‖ := norm_sum_le _ _
    _ = ∑ j, α j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (hα j), g.norm_unitTangent, mul_one]

end Papers.arxiv_2607_25049

end
