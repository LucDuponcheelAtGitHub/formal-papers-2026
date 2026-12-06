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
public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.BarrierCentralPath
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Block
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Core Rigid-Body Coordinates, Quaternion Kinematics, and Polytopic Objects

Shared canonical definitions and API for Dietz, Albrecht, Frison, Diehl, and Nurkanović
(arXiv:2601.22849v1, CC BY 4.0):

1. **Rigid-body configuration coordinates**: `Pose`, `Velocity`, `RigidPhase`, bundled linear
   equivalences `poseEquiv`, `velEquiv`, `phaseEquiv`, identity pose `idPose`, and the $7 \times 6$
   quaternion kinematic map `kinematicMap`.
2. **Hamilton quaternion algebra & $\mathrm{SO}(3)$ rotations**: `quatOfVec`, `quatMul`,
   `quatConj`, `quatInv`, `quatRot`, unit-norm predicate `IsUnitQuat`, normalization
   `quatNormalize` / `poseNormalize`, smoothness, and continuous-time norm preservation.
3. **Halfspace polytopes and assembly frames**: `PlacedPolytope` over
   `Matrix.halfspacePolyhedron` and `TauCeti.IsConvexPolyhedron`, regularity (`IsRegular`),
   actuated world-frame transforms (`actuatedWorldPos`, `actuatedWorldQuat`), CoM centering
   (`IsComCentered`), and non-degenerate concrete 3D box polytopes (`mkBoxPolytope`).
4. **Pair-LP collision detection core**: `pairObjCost`, `pairLPMatrix`, `pairLPRHS`,
   `pairConstraintResidual`, `pairKKTMap`, `pairPrimalCentral`, `pairDualCentral`,
   `pairCentralSol`, `exactSDF`, `smoothSDF`, `pairGradQ`, `contactNormalVec`,
   `contactNormalApprox`, and shared $C^\infty$ smoothness lemmas.

## Main declarations

- `Papers.arxiv_2601_22849.Pose`, `Papers.arxiv_2601_22849.Velocity`,
  `Papers.arxiv_2601_22849.RigidPhase`, `Papers.arxiv_2601_22849.poseEquiv`,
  `Papers.arxiv_2601_22849.velEquiv`, `Papers.arxiv_2601_22849.phaseEquiv`.
- `Papers.arxiv_2601_22849.quatMul`, `Papers.arxiv_2601_22849.quatInv`,
  `Papers.arxiv_2601_22849.quatRot`, `Papers.arxiv_2601_22849.kinematicMap`,
  `Papers.arxiv_2601_22849.poseNormalize`.
- `Papers.arxiv_2601_22849.PlacedPolytope`, `Papers.arxiv_2601_22849.PlacedPolytope.IsRegular`,
  `Papers.arxiv_2601_22849.IsComCentered`, `Papers.arxiv_2601_22849.mkBoxPolytope`.
- `Papers.arxiv_2601_22849.pairLPMatrix`, `Papers.arxiv_2601_22849.pairLPRHS`,
  `Papers.arxiv_2601_22849.pairKKTMap`, `Papers.arxiv_2601_22849.exactSDF`,
  `Papers.arxiv_2601_22849.smoothSDF`, `Papers.arxiv_2601_22849.contactNormalApprox`.

## Source correspondence

- `main.tex`:
  - Section 1.2 (Notation, lines 116–132, Table 1): `Pose`, `Velocity`, `RigidPhase`, `idPos`,
    `idQuat`, `idPose`.
  - Section 3.A (`\label{assumption_1}`, `\eqref{sdfopt}`,
    `\eqref{KKTsystem}`, `\eqref{smoothdistfunc}`, lines 224–310): `PlacedPolytope`,
    `PlacedPolytope.IsRegular`, `IsComCentered`, `actuatedWorldPos`, `actuatedWorldQuat`,
    `actuatedWorldPose`, `pairLPMatrix`, `pairLPRHS`, `pairKKTMap`, `exactSDF`, `smoothSDF`.
  - Section 3.B (`\eqref{contactvectordef}`, lines 323–332): `pairConstraintResidual`,
    `pairGradQ`, `contactNormalVec`, `contactNormalApprox`.
  - Section 4.A–4.B (`\eqref{cls:a}`, lines 465–493): `kinematicMap`, `quatNormalize`,
    `poseNormalize`.

## Formalization notes

See `Papers/arxiv_2601_22849/README.md` (`## Formalization Notes`): `smoothSDF` uses the repaired
objective value `2 * α_τ(q)` (`pairObjCost ⬝ᵥ z_τ`) matching `\eqref{sdfopt}` rather than the
literal `\eqref{smoothdistfunc}` expression `α_τ(q)`, and `pairLPMatrix` has column dimension `4`
rather than `3` at `main.tex:279`.
-/

public section

namespace Papers.arxiv_2601_22849

open scoped ContDiff Matrix Quaternion

/-! ### 1. Rigid-Body Coordinates and Coordinate Equivalences -/

section Coordinates

/-- Rigid-body pose `q = (ρ, ξ) ∈ ℝ³ × ℝ⁴`. -/
abbrev Pose : Type := (Fin 3 → ℝ) × (Fin 4 → ℝ)

/-- Rigid-body velocity `v = (ν, ω) ∈ ℝ³ × ℝ³`. -/
abbrev Velocity : Type := (Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- Rigid-body state `x = (q, v) ∈ ℝ⁷ × ℝ⁶`. -/
abbrev RigidPhase : Type := Pose × Velocity

/-- Linear equivalence between `Pose` and `Fin 7 → ℝ`. -/
@[expose] def poseEquiv : Pose ≃ₗ[ℝ] (Fin 7 → ℝ) where
  toFun q := Fin.append q.1 q.2
  invFun v := (fun i ↦ v (Fin.castAdd 4 i), fun j ↦ v (Fin.natAdd 3 j))
  left_inv q := by
    ext i
    · exact Fin.append_left q.1 q.2 i
    · exact Fin.append_right q.1 q.2 i
  right_inv v := by
    ext i
    by_cases hi : i.1 < 3
    · rw [show i = Fin.castAdd 4 ⟨i.1, hi⟩ from Fin.ext rfl]
      exact Fin.append_left _ _ _
    · rw [show i = Fin.natAdd 3 ⟨i.1 - 3, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact Fin.append_right _ _ _
  map_add' q₁ q₂ := by
    ext i
    by_cases hi : i.1 < 3
    · rw [show i = Fin.castAdd 4 ⟨i.1, hi⟩ from Fin.ext rfl]
      simp only [Prod.fst_add, Prod.snd_add, Fin.append_left, Pi.add_apply]
    · rw [show i = Fin.natAdd 3 ⟨i.1 - 3, by omega⟩ from Fin.ext (by dsimp; omega)]
      simp only [Prod.fst_add, Prod.snd_add, Fin.append_right, Pi.add_apply]
  map_smul' c q := by
    ext i
    by_cases hi : i.1 < 3
    · rw [show i = Fin.castAdd 4 ⟨i.1, hi⟩ from Fin.ext rfl]
      simp only [Prod.smul_fst, Prod.smul_snd, Fin.append_left, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
    · rw [show i = Fin.natAdd 3 ⟨i.1 - 3, by omega⟩ from Fin.ext (by dsimp; omega)]
      simp only [Prod.smul_fst, Prod.smul_snd, Fin.append_right, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]

@[simp, grind =] lemma poseEquiv_castAdd (q : Pose) (i : Fin 3) :
    poseEquiv q (Fin.castAdd 4 i) = q.1 i :=
  Fin.append_left q.1 q.2 i

@[simp, grind =] lemma poseEquiv_natAdd (q : Pose) (j : Fin 4) :
    poseEquiv q (Fin.natAdd 3 j) = q.2 j :=
  Fin.append_right q.1 q.2 j

@[simp, grind =] lemma poseEquiv_symm_fst (v : Fin 7 → ℝ) (i : Fin 3) :
    (poseEquiv.symm v).1 i = v (Fin.castAdd 4 i) := rfl

@[simp, grind =] lemma poseEquiv_symm_snd (v : Fin 7 → ℝ) (j : Fin 4) :
    (poseEquiv.symm v).2 j = v (Fin.natAdd 3 j) := rfl

/-- Linear equivalence between `Velocity` and `Fin 6 → ℝ`. -/
@[expose] def velEquiv : Velocity ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun v := Fin.append v.1 v.2
  invFun w := (fun i ↦ w (Fin.castAdd 3 i), fun j ↦ w (Fin.natAdd 3 j))
  left_inv v := by
    ext i
    · exact Fin.append_left v.1 v.2 i
    · exact Fin.append_right v.1 v.2 i
  right_inv w := by
    ext i
    by_cases hi : i.1 < 3
    · rw [show i = Fin.castAdd 3 ⟨i.1, hi⟩ from Fin.ext rfl]
      exact Fin.append_left _ _ _
    · rw [show i = Fin.natAdd 3 ⟨i.1 - 3, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact Fin.append_right _ _ _
  map_add' v₁ v₂ := by
    ext i
    by_cases hi : i.1 < 3
    · rw [show i = Fin.castAdd 3 ⟨i.1, hi⟩ from Fin.ext rfl]
      simp only [Prod.fst_add, Prod.snd_add, Fin.append_left, Pi.add_apply]
    · rw [show i = Fin.natAdd 3 ⟨i.1 - 3, by omega⟩ from Fin.ext (by dsimp; omega)]
      simp only [Prod.fst_add, Prod.snd_add, Fin.append_right, Pi.add_apply]
  map_smul' c v := by
    ext i
    by_cases hi : i.1 < 3
    · rw [show i = Fin.castAdd 3 ⟨i.1, hi⟩ from Fin.ext rfl]
      simp only [Prod.smul_fst, Prod.smul_snd, Fin.append_left, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
    · rw [show i = Fin.natAdd 3 ⟨i.1 - 3, by omega⟩ from Fin.ext (by dsimp; omega)]
      simp only [Prod.smul_fst, Prod.smul_snd, Fin.append_right, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]

@[simp, grind =] lemma velEquiv_castAdd (v : Velocity) (i : Fin 3) :
    velEquiv v (Fin.castAdd 3 i) = v.1 i :=
  Fin.append_left v.1 v.2 i

@[grind =] lemma velEquiv_natAdd (v : Velocity) (j : Fin 3) :
    velEquiv v (Fin.natAdd 3 j) = v.2 j :=
  Fin.append_right v.1 v.2 j

@[simp, grind =] lemma velEquiv_symm_fst (w : Fin 6 → ℝ) (i : Fin 3) :
    (velEquiv.symm w).1 i = w (Fin.castAdd 3 i) := rfl

@[simp, grind =] lemma velEquiv_symm_snd (w : Fin 6 → ℝ) (j : Fin 3) :
    (velEquiv.symm w).2 j = w (Fin.natAdd 3 j) := rfl

/-- Linear equivalence between `RigidPhase` and `Fin 13 → ℝ`. -/
@[expose] def phaseEquiv : RigidPhase ≃ₗ[ℝ] (Fin 13 → ℝ) where
  toFun x := Fin.append (poseEquiv x.1) (velEquiv x.2)
  invFun z :=
    (poseEquiv.symm (fun i ↦ z (Fin.castAdd 6 i)),
      velEquiv.symm (fun j ↦ z (Fin.natAdd 7 j)))
  left_inv x := by
    apply Prod.ext
    · dsimp
      simp only [Fin.append_left]
      exact poseEquiv.symm_apply_apply x.1
    · dsimp
      simp only [Fin.append_right]
      exact velEquiv.symm_apply_apply x.2
  right_inv z := by
    ext i
    by_cases hi : i.1 < 7
    · rw [show i = Fin.castAdd 6 ⟨i.1, hi⟩ from Fin.ext rfl]
      exact (Fin.append_left _ _ _).trans (congrFun (poseEquiv.apply_symm_apply _) _)
    · rw [show i = Fin.natAdd 7 ⟨i.1 - 7, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact (Fin.append_right _ _ _).trans (congrFun (velEquiv.apply_symm_apply _) _)
  map_add' x₁ x₂ := by
    ext i
    by_cases hi : i.1 < 7
    · rw [show i = Fin.castAdd 6 ⟨i.1, hi⟩ from Fin.ext rfl]
      simp only [Prod.fst_add, Prod.snd_add, Fin.append_left, map_add, Pi.add_apply]
    · rw [show i = Fin.natAdd 7 ⟨i.1 - 7, by omega⟩ from Fin.ext (by dsimp; omega)]
      simp only [Prod.fst_add, Prod.snd_add, Fin.append_right, map_add, Pi.add_apply]
  map_smul' c x := by
    ext i
    by_cases hi : i.1 < 7
    · rw [show i = Fin.castAdd 6 ⟨i.1, hi⟩ from Fin.ext rfl]
      simp only [Prod.smul_fst, Prod.smul_snd, Fin.append_left, map_smul, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]
    · rw [show i = Fin.natAdd 7 ⟨i.1 - 7, by omega⟩ from Fin.ext (by dsimp; omega)]
      simp only [Prod.smul_fst, Prod.smul_snd, Fin.append_right, map_smul, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]

@[simp, grind =] lemma phaseEquiv_castAdd (x : RigidPhase) (i : Fin 7) :
    phaseEquiv x (Fin.castAdd 6 i) = poseEquiv x.1 i :=
  Fin.append_left (poseEquiv x.1) (velEquiv x.2) i

@[simp, grind =] lemma phaseEquiv_natAdd (x : RigidPhase) (j : Fin 6) :
    phaseEquiv x (Fin.natAdd 7 j) = velEquiv x.2 j :=
  Fin.append_right (poseEquiv x.1) (velEquiv x.2) j

@[simp, grind =] lemma phaseEquiv_symm_fst (z : Fin 13 → ℝ) :
    (phaseEquiv.symm z).1 = poseEquiv.symm (fun i ↦ z (Fin.castAdd 6 i)) := rfl

@[simp, grind =] lemma phaseEquiv_symm_snd (z : Fin 13 → ℝ) :
    (phaseEquiv.symm z).2 = velEquiv.symm (fun j ↦ z (Fin.natAdd 7 j)) := rfl

theorem continuous_poseEquiv : Continuous (poseEquiv : Pose → (Fin 7 → ℝ)) :=
  poseEquiv.toLinearMap.continuous_of_finiteDimensional

theorem continuous_poseEquiv_symm : Continuous (poseEquiv.symm : (Fin 7 → ℝ) → Pose) :=
  poseEquiv.symm.toLinearMap.continuous_of_finiteDimensional

theorem contDiff_poseEquiv {k : ℕ∞ω} : ContDiff ℝ k (poseEquiv : Pose → (Fin 7 → ℝ)) :=
  poseEquiv.toContinuousLinearEquiv.contDiff

theorem contDiff_poseEquiv_symm {k : ℕ∞ω} : ContDiff ℝ k (poseEquiv.symm : (Fin 7 → ℝ) → Pose) :=
  poseEquiv.symm.toContinuousLinearEquiv.contDiff

end Coordinates

/-! ### 2. Hamilton Quaternions, Rotations, and Kinematic Map -/

section Quaternions

/-- Linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] ℍ[ℝ]`. -/
@[expose] def quatOfVec : (Fin 4 → ℝ) ≃ₗ[ℝ] ℍ[ℝ] :=
  Quaternion.finFourLinearEquiv

lemma quatOfVec_def : quatOfVec = Quaternion.finFourLinearEquiv := rfl

@[grind =] lemma quatOfVec_apply (ξ : Fin 4 → ℝ) :
    quatOfVec ξ = ⟨ξ 0, ξ 1, ξ 2, ξ 3⟩ :=
  Quaternion.finFourLinearEquiv_apply ξ

@[simp, grind =] lemma quatOfVec_symm_apply (q : ℍ[ℝ]) :
    quatOfVec.symm q = ![q.re, q.imI, q.imJ, q.imK] :=
  Quaternion.finFourLinearEquiv_symm_apply q

/-- Hamilton quaternion product `ξ ⊗ ζ` on `Fin 4 → ℝ`. -/
@[expose] def quatMul (ξ ζ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  quatOfVec.symm (quatOfVec ξ * quatOfVec ζ)

lemma quatMul_def (ξ ζ : Fin 4 → ℝ) :
    quatMul ξ ζ = quatOfVec.symm (quatOfVec ξ * quatOfVec ζ) := rfl

@[simp, grind =] lemma quatOfVec_quatMul (ξ ζ : Fin 4 → ℝ) :
    quatOfVec (quatMul ξ ζ) = quatOfVec ξ * quatOfVec ζ :=
  quatOfVec.apply_symm_apply _

/-- Quaternion conjugate on `Fin 4 → ℝ`. -/
@[expose] def quatConj (ξ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  quatOfVec.symm (star (quatOfVec ξ))

lemma quatConj_def (ξ : Fin 4 → ℝ) :
    quatConj ξ = quatOfVec.symm (star (quatOfVec ξ)) := rfl

@[simp, grind =] lemma quatOfVec_quatConj (ξ : Fin 4 → ℝ) :
    quatOfVec (quatConj ξ) = star (quatOfVec ξ) :=
  quatOfVec.apply_symm_apply _

/-- Quaternion inverse `ξ⁻¹` on `Fin 4 → ℝ`. -/
@[expose] noncomputable def quatInv (ξ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  quatOfVec.symm ((quatOfVec ξ)⁻¹)

lemma quatInv_def (ξ : Fin 4 → ℝ) :
    quatInv ξ = quatOfVec.symm ((quatOfVec ξ)⁻¹) := rfl

@[simp, grind =] lemma quatOfVec_quatInv (ξ : Fin 4 → ℝ) :
    quatOfVec (quatInv ξ) = (quatOfVec ξ)⁻¹ :=
  quatOfVec.apply_symm_apply _

/-- $3 \times 3$ rotation matrix `R(ξ)` associated with `ξ : Fin 4 → ℝ`. -/
@[expose] def quatRot (ξ : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Quaternion.rotMatrix (quatOfVec ξ)

lemma quatRot_def (ξ : Fin 4 → ℝ) :
    quatRot ξ = Quaternion.rotMatrix (quatOfVec ξ) := rfl

/-- Unit-norm condition `ξ ⬝ᵥ ξ = 1` on `Fin 4 → ℝ`. -/
@[expose] def IsUnitQuat (ξ : Fin 4 → ℝ) : Prop :=
  ξ ⬝ᵥ ξ = 1

lemma isUnitQuat_def (ξ : Fin 4 → ℝ) : IsUnitQuat ξ = (ξ ⬝ᵥ ξ = 1) := rfl

@[grind =] lemma isUnitQuat_iff (ξ : Fin 4 → ℝ) :
    IsUnitQuat ξ ↔ ξ ⬝ᵥ ξ = 1 := Iff.rfl

theorem isUnitQuat_iff_normSq {ξ : Fin 4 → ℝ} :
    IsUnitQuat ξ ↔ Quaternion.normSq (quatOfVec ξ) = 1 := by
  rw [isUnitQuat_iff, quatOfVec_def, Quaternion.dotProduct_self_eq_normSq]

/-- Identity position `\bar{ρ}_{id} = (0, 0, 0)`. -/
@[expose] def idPos : Fin 3 → ℝ := 0

lemma idPos_def : idPos = (0 : Fin 3 → ℝ) := rfl

@[simp, grind =] lemma idPos_apply (i : Fin 3) : idPos i = 0 := rfl

/-- Identity quaternion `\bar{ξ}_{id} = (1, 0, 0, 0)`. -/
@[expose] def idQuat : Fin 4 → ℝ := ![1, 0, 0, 0]

lemma idQuat_def : idQuat = (![1, 0, 0, 0] : Fin 4 → ℝ) := rfl

@[simp, grind =] lemma quatOfVec_idQuat : quatOfVec idQuat = 1 := by
  ext <;> simp [quatOfVec_apply, idQuat_def]

@[simp] lemma isUnitQuat_idQuat : IsUnitQuat idQuat := by
  simp [IsUnitQuat, idQuat_def, dotProduct, Fin.sum_univ_four]

/-- Identity pose `\bar{q}_{id} = (\bar{ρ}_{id}, \bar{ξ}_{id})`. -/
@[expose] def idPose : Pose := (idPos, idQuat)

lemma idPose_def : idPose = (idPos, idQuat) := rfl

@[simp, grind =] lemma idPose_fst : idPose.1 = idPos := rfl

@[simp, grind =] lemma idPose_snd : idPose.2 = idQuat := rfl

@[simp, grind =] lemma quatMul_idQuat (ξ : Fin 4 → ℝ) : quatMul ξ idQuat = ξ := by
  apply quatOfVec.injective
  rw [quatOfVec_quatMul, quatOfVec_idQuat, mul_one]

@[simp, grind =] lemma idQuat_quatMul (ξ : Fin 4 → ℝ) : quatMul idQuat ξ = ξ := by
  apply quatOfVec.injective
  rw [quatOfVec_quatMul, quatOfVec_idQuat, one_mul]

theorem quatMul_assoc (ξ₁ ξ₂ ξ₃ : Fin 4 → ℝ) :
    quatMul (quatMul ξ₁ ξ₂) ξ₃ = quatMul ξ₁ (quatMul ξ₂ ξ₃) := by
  apply quatOfVec.injective
  rw [quatOfVec_quatMul, quatOfVec_quatMul, quatOfVec_quatMul, quatOfVec_quatMul, mul_assoc]

@[simp, grind =] lemma quatRot_idQuat : quatRot idQuat = 1 := by
  rw [quatRot_def, quatOfVec_idQuat, Quaternion.rotMatrix_one]

theorem quatRot_mul (ξ ζ : Fin 4 → ℝ) :
    quatRot (quatMul ξ ζ) = quatRot ξ * quatRot ζ := by
  rw [quatRot_def, quatOfVec_quatMul, Quaternion.rotMatrix_mul, quatRot_def, quatRot_def]

theorem quatRot_conj (ξ : Fin 4 → ℝ) :
    quatRot (quatConj ξ) = (quatRot ξ)ᵀ := by
  rw [quatRot_def, quatOfVec_quatConj, Quaternion.rotMatrix_star, quatRot_def]

theorem quatRot_mem_specialOrthogonalGroup {ξ : Fin 4 → ℝ} (hξ : IsUnitQuat ξ) :
    quatRot ξ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Quaternion.rotMatrix_mem_specialOrthogonalGroup (isUnitQuat_iff_normSq.mp hξ)

theorem quatInv_eq_quatConj {ξ : Fin 4 → ℝ} (hξ : IsUnitQuat ξ) :
    quatInv ξ = quatConj ξ := by
  apply quatOfVec.injective
  rw [quatOfVec_quatInv, quatOfVec_quatConj]
  have hnorm := isUnitQuat_iff_normSq.mp hξ
  have hq0 : quatOfVec ξ ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hnorm
    exact zero_ne_one hnorm
  have hmul : quatOfVec ξ * star (quatOfVec ξ) = 1 := by
    have hn : (quatOfVec ξ).re ^ 2 + (quatOfVec ξ).imI ^ 2 +
        (quatOfVec ξ).imJ ^ 2 + (quatOfVec ξ).imK ^ 2 = 1 := by
      simpa [Quaternion.normSq_def'] using hnorm
    ext
    · simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
        QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
        QuaternionAlgebra.imK_star, Quaternion.re_one]
      linarith [hn]
    · simp; ring
    · simp; ring
    · simp; ring
  calc
    (quatOfVec ξ)⁻¹ = (quatOfVec ξ)⁻¹ * 1 := (mul_one _).symm
    _ = (quatOfVec ξ)⁻¹ * (quatOfVec ξ * star (quatOfVec ξ)) := by rw [hmul]
    _ = ((quatOfVec ξ)⁻¹ * quatOfVec ξ) * star (quatOfVec ξ) := (mul_assoc _ _ _).symm
    _ = star (quatOfVec ξ) := by rw [inv_mul_cancel₀ hq0, one_mul]

theorem quatMul_quatInv {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0) :
    quatMul ξ (quatInv ξ) = idQuat := by
  apply quatOfVec.injective
  have hq : quatOfVec ξ ≠ 0 := by
    intro hzero
    exact hξ (quatOfVec.map_eq_zero_iff.mp hzero)
  rw [quatOfVec_quatMul, quatOfVec_quatInv, quatOfVec_idQuat, mul_inv_cancel₀ hq]

theorem quatInv_quatMul {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0) :
    quatMul (quatInv ξ) ξ = idQuat := by
  apply quatOfVec.injective
  have hq : quatOfVec ξ ≠ 0 := by
    intro hzero
    exact hξ (quatOfVec.map_eq_zero_iff.mp hzero)
  rw [quatOfVec_quatMul, quatOfVec_quatInv, quatOfVec_idQuat, inv_mul_cancel₀ hq]

theorem ne_zero_of_isUnitQuat {ξ : Fin 4 → ℝ} (hξ : IsUnitQuat ξ) : ξ ≠ 0 := by
  intro hzero
  rw [isUnitQuat_iff, hzero, dotProduct_zero] at hξ
  exact zero_ne_one hξ

/-- Euclidean normalization `ξ / ‖ξ‖₂` on `Fin 4 → ℝ`. -/
@[expose] noncomputable def quatNormalize (ξ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (1 / Real.sqrt (ξ ⬝ᵥ ξ)) • ξ

lemma quatNormalize_def (ξ : Fin 4 → ℝ) :
    quatNormalize ξ = (1 / Real.sqrt (ξ ⬝ᵥ ξ)) • ξ := rfl

@[simp, grind =] lemma quatNormalize_apply (ξ : Fin 4 → ℝ) (i : Fin 4) :
    quatNormalize ξ i = ξ i / Real.sqrt (ξ ⬝ᵥ ξ) := by
  simp [quatNormalize_def, div_eq_mul_inv, mul_comm]

theorem dotProduct_self_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  have hnonneg : 0 ≤ v ⬝ᵥ v :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  apply hv
  ext i
  have hsq : v i * v i = 0 := by
    have hle : v i * v i ≤ ∑ j : Fin n, v j * v j :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
    linarith [mul_self_nonneg (v i), show (∑ j : Fin n, v j * v j) = 0 from hzero.symm]
  exact mul_self_eq_zero.mp hsq

theorem isUnitQuat_quatNormalize {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0) :
    IsUnitQuat (quatNormalize ξ) := by
  have hpos : 0 < ξ ⬝ᵥ ξ := dotProduct_self_pos_of_ne_zero hξ
  rw [isUnitQuat_iff, quatNormalize_def, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul]
  calc
    (1 / Real.sqrt (ξ ⬝ᵥ ξ)) * ((1 / Real.sqrt (ξ ⬝ᵥ ξ)) * (ξ ⬝ᵥ ξ))
      = (ξ ⬝ᵥ ξ) / (Real.sqrt (ξ ⬝ᵥ ξ) * Real.sqrt (ξ ⬝ᵥ ξ)) := by ring
    _ = (ξ ⬝ᵥ ξ) / (ξ ⬝ᵥ ξ) := by rw [Real.mul_self_sqrt hpos.le]
    _ = 1 := div_self hpos.ne'

@[simp] theorem quatNormalize_of_isUnitQuat {ξ : Fin 4 → ℝ} (hξ : IsUnitQuat ξ) :
    quatNormalize ξ = ξ := by
  rw [quatNormalize_def, (isUnitQuat_iff ξ).mp hξ, Real.sqrt_one, div_one, one_smul]

/-- Pose normalization `\tilde{q} = (ρ, ξ / ‖ξ‖₂)`. -/
@[expose] noncomputable def poseNormalize (q : Pose) : Pose :=
  (q.1, quatNormalize q.2)

lemma poseNormalize_def (q : Pose) : poseNormalize q = (q.1, quatNormalize q.2) := rfl

@[simp, grind =] lemma poseNormalize_fst (q : Pose) : (poseNormalize q).1 = q.1 := rfl

@[simp, grind =] lemma poseNormalize_snd (q : Pose) :
    (poseNormalize q).2 = quatNormalize q.2 := rfl

theorem contDiff_quatRot_entry {k : ℕ∞ω} (i j : Fin 3) :
    ContDiff ℝ k (fun ξ : Fin 4 → ℝ ↦ quatRot ξ i j) := by
  have hi : ∀ r : Fin 4, ContDiff ℝ k (fun ξ : Fin 4 → ℝ ↦ ξ r) := fun r ↦
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) r
  match i, j with
  | 0, 0 =>
    simp only [quatRot_def, Quaternion.rotMatrix_zero_zero, quatOfVec_apply]
    exact ((((hi 0).pow 2).add ((hi 1).pow 2)).sub ((hi 2).pow 2)).sub ((hi 3).pow 2)
  | 0, 1 =>
    simp only [quatRot_def, Quaternion.rotMatrix_zero_one, quatOfVec_apply]
    exact ContDiff.mul contDiff_const (((hi 1).mul (hi 2)).sub ((hi 0).mul (hi 3)))
  | 0, 2 =>
    simp only [quatRot_def, Quaternion.rotMatrix_zero_two, quatOfVec_apply]
    exact ContDiff.mul contDiff_const (((hi 1).mul (hi 3)).add ((hi 0).mul (hi 2)))
  | 1, 0 =>
    simp only [quatRot_def, Quaternion.rotMatrix_one_zero, quatOfVec_apply]
    exact ContDiff.mul contDiff_const (((hi 1).mul (hi 2)).add ((hi 0).mul (hi 3)))
  | 1, 1 =>
    simp only [quatRot_def, Quaternion.rotMatrix_one_one, quatOfVec_apply]
    exact ((((hi 0).pow 2).sub ((hi 1).pow 2)).add ((hi 2).pow 2)).sub ((hi 3).pow 2)
  | 1, 2 =>
    simp only [quatRot_def, Quaternion.rotMatrix_one_two, quatOfVec_apply]
    exact ContDiff.mul contDiff_const (((hi 2).mul (hi 3)).sub ((hi 0).mul (hi 1)))
  | 2, 0 =>
    simp only [quatRot_def, Quaternion.rotMatrix_two_zero, quatOfVec_apply]
    exact ContDiff.mul contDiff_const (((hi 1).mul (hi 3)).sub ((hi 0).mul (hi 2)))
  | 2, 1 =>
    simp only [quatRot_def, Quaternion.rotMatrix_two_one, quatOfVec_apply]
    exact ContDiff.mul contDiff_const (((hi 2).mul (hi 3)).add ((hi 0).mul (hi 1)))
  | 2, 2 =>
    simp only [quatRot_def, Quaternion.rotMatrix_two_two, quatOfVec_apply]
    exact ((((hi 0).pow 2).sub ((hi 1).pow 2)).sub ((hi 2).pow 2)).add ((hi 3).pow 2)

theorem contDiff_quatRot {k : ℕ∞ω} :
    ContDiff ℝ k (fun ξ : Fin 4 → ℝ ↦ fun i j : Fin 3 ↦ quatRot ξ i j) :=
  contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_quatRot_entry i j

/-- $7 \times 6$ kinematic matrix `Q(q)` mapping `v = (ν, ω)` to `q̇ = (ν, ½ W(ξ) ω)`. -/
@[expose] noncomputable def kinematicMap (q : Pose) : Matrix (Fin 7) (Fin 6) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0
      ((1 / 2 : ℝ) • Quaternion.kinematicMatrix (quatOfVec q.2)))

lemma kinematicMap_def (q : Pose) :
    kinematicMap q =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0
          ((1 / 2 : ℝ) • Quaternion.kinematicMatrix (quatOfVec q.2))) := rfl

@[simp, grind =] theorem poseEquiv_symm_kinematicMap_mulVec (q : Pose) (v : Velocity) :
    poseEquiv.symm (kinematicMap q *ᵥ velEquiv v) =
      (v.1, (1 / 2 : ℝ) • (Quaternion.kinematicMatrix (quatOfVec q.2) *ᵥ v.2)) := by
  ext i
  · have hsum : (∑ x : Fin 6, kinematicMap q (Fin.castAdd 4 i) x * velEquiv v x) =
        ∑ s : Fin 3 ⊕ Fin 3,
          kinematicMap q (Fin.castAdd 4 i) ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) s) *
            velEquiv v ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) s) :=
      (Equiv.sum_comp (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6)
        (fun x : Fin 6 ↦ kinematicMap q (Fin.castAdd 4 i) x * velEquiv v x)).symm
    change (∑ x : Fin 6, kinematicMap q (Fin.castAdd 4 i) x * velEquiv v x) = v.1 i
    refine hsum.trans ?_
    rw [Fintype.sum_sum_type]
    have hl : ∀ a : Fin 3,
        kinematicMap q (Fin.castAdd 4 i) ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Sum.inl a)) *
          velEquiv v ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Sum.inl a)) =
          (if i = a then 1 else 0) * v.1 a := by
      intro a
      have ha : (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Sum.inl a) = Fin.castAdd 3 a :=
        (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).eq_symm_apply.mp
          (finSumFinEquiv_symm_apply_castAdd a).symm
      rw [kinematicMap_def, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, Equiv.symm_apply_apply, ha,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply, velEquiv_castAdd]
    have hr : ∀ b : Fin 3,
        kinematicMap q (Fin.castAdd 4 i) ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Sum.inr b)) *
          velEquiv v ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Sum.inr b)) = 0 := fun b ↦ by
      rw [kinematicMap_def, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul]
    simp only [hl, hr, Finset.sum_const_zero, add_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · have hsum : (∑ x : Fin 6, kinematicMap q (Fin.natAdd 3 i) x * velEquiv v x) =
        ∑ s : Fin 3 ⊕ Fin 3,
          kinematicMap q (Fin.natAdd 3 i) ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) s) *
            velEquiv v ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) s) :=
      (Equiv.sum_comp (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6)
        (fun x : Fin 6 ↦ kinematicMap q (Fin.natAdd 3 i) x * velEquiv v x)).symm
    change (∑ x : Fin 6, kinematicMap q (Fin.natAdd 3 i) x * velEquiv v x) =
      ((1 / 2 : ℝ) • (Quaternion.kinematicMatrix (quatOfVec q.2) *ᵥ v.2)) i
    refine hsum.trans ?_
    rw [Fintype.sum_sum_type]
    have hl : ∀ a : Fin 3,
        kinematicMap q (Fin.natAdd 3 i) ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Sum.inl a)) *
          velEquiv v ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Sum.inl a)) = 0 := fun a ↦ by
      rw [kinematicMap_def, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul]
    have hr : ∀ b : Fin 3,
        kinematicMap q (Fin.natAdd 3 i) ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Sum.inr b)) *
          velEquiv v ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Sum.inr b)) =
          (1 / 2 : ℝ) * (Quaternion.kinematicMatrix (quatOfVec q.2) i b * v.2 b) := by
      intro b
      have hb : (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Sum.inr b) = Fin.natAdd 3 b :=
        (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).eq_symm_apply.mp
          (finSumFinEquiv_symm_apply_natAdd b).symm
      rw [kinematicMap_def, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, Equiv.symm_apply_apply, hb,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, velEquiv_natAdd]
      ring
    simp only [hl, hr, Finset.sum_const_zero, zero_add, ← Finset.mul_sum, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct]

theorem contDiff_kinematicMap_entry {k : ℕ∞ω} (i : Fin 7) (j : Fin 6) :
    ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ kinematicMap (poseEquiv.symm q) i j) := by
  change ContDiff ℝ k
    (fun q : Fin 7 → ℝ ↦
      Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0
        ((1 / 2 : ℝ) • Quaternion.kinematicMatrix (quatOfVec (poseEquiv.symm q).2))
        ((finSumFinEquiv : Fin 3 ⊕ Fin 4 ≃ Fin (3 + 4)).symm i)
        ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin (3 + 3)).symm j))
  rcases ((finSumFinEquiv : Fin 3 ⊕ Fin 4 ≃ Fin (3 + 4)).symm i) with r | r <;>
    rcases ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin (3 + 3)).symm j) with c | c
  · simp only [Matrix.fromBlocks_apply₁₁]
    exact contDiff_const
  · simp only [Matrix.fromBlocks_apply₁₂]
    exact contDiff_const
  · simp only [Matrix.fromBlocks_apply₂₁]
    exact contDiff_const
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
    refine ContDiff.mul contDiff_const ?_
    have hk : ∀ s : Fin 4, ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ (poseEquiv.symm q).2 s) :=
      fun s ↦ by
        simpa only [poseEquiv_symm_snd] using
          (contDiff_apply ℝ (fun _ : Fin 7 ↦ ℝ) (Fin.natAdd 3 s) :
            ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ q (Fin.natAdd 3 s)))
    match r, c with
    | 0, 0 => simpa [quatOfVec_apply] using (hk 1).neg
    | 0, 1 => simpa [quatOfVec_apply] using (hk 2).neg
    | 0, 2 => simpa [quatOfVec_apply] using (hk 3).neg
    | 1, 0 => simpa [quatOfVec_apply] using hk 0
    | 1, 1 => simpa [quatOfVec_apply] using (hk 3).neg
    | 1, 2 => simpa [quatOfVec_apply] using hk 2
    | 2, 0 => simpa [quatOfVec_apply] using hk 3
    | 2, 1 => simpa [quatOfVec_apply] using hk 0
    | 2, 2 => simpa [quatOfVec_apply] using (hk 1).neg
    | 3, 0 => simpa [quatOfVec_apply] using (hk 2).neg
    | 3, 1 => simpa [quatOfVec_apply] using hk 1
    | 3, 2 => simpa [quatOfVec_apply] using hk 0

theorem contDiff_kinematicMap {k : ℕ∞ω} :
    ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ fun i : Fin 7 ↦ fun j : Fin 6 ↦
      kinematicMap (poseEquiv.symm q) i j) :=
  contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_kinematicMap_entry i j

/-- Quaternion norm-square `ξ(t) · ξ(t)` stays constant along `q̇ = Q(q) v`. -/
theorem hasDerivAt_quatNorm_of_kinematics {q : ℝ → Pose} {v : Velocity} {t : ℝ}
    (hq : HasDerivAt q (poseEquiv.symm (kinematicMap (q t) *ᵥ velEquiv v)) t) :
    HasDerivAt (fun s ↦ (q s).2 ⬝ᵥ (q s).2) 0 t := by
  have hsnd := (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 4 → ℝ)).hasFDerivAt.comp_hasDerivAt
    t hq
  change HasDerivAt (fun s ↦ (q s).2)
    (poseEquiv.symm (kinematicMap (q t) *ᵥ velEquiv v)).2 t at hsnd
  rw [poseEquiv_symm_kinematicMap_mulVec] at hsnd
  exact Quaternion.hasDerivAt_dotProduct_self_of_kinematics hsnd

end Quaternions

/-! ### 3. Halfspace Polytopes, World-Frame Placement, and Regularity -/

section Polytopes

/-- Three-dimensional halfspace polytope `{p ∈ ℝ³ | G p ≤ h}` equipped with local parent-frame
pose `offset = (ρ, ξ)`. -/
@[ext]
structure PlacedPolytope where
  /-- Number of halfspace inequalities `n_{h,i}`. -/
  numHalfspaces : ℕ
  /-- Halfspace normal matrix `G_i ∈ ℝ^{n_{h,i} × 3}`. -/
  halfspaceMat : Matrix (Fin numHalfspaces) (Fin 3) ℝ
  /-- Halfspace right-hand side vector `h_i ∈ ℝ^{n_{h,i}}`. -/
  halfspaceVec : Fin numHalfspaces → ℝ
  /-- Parent-frame offset pose `(ρ_i, ξ_i)`. -/
  offset : Pose

namespace PlacedPolytope

/-- Local halfspace polytope `{p ∈ ℝ³ | G p ≤ h}` in the canonical `Matrix.halfspacePolyhedron`
carrier. -/
@[expose] def localSet (P : PlacedPolytope) : Set (Fin 3 → ℝ) :=
  Matrix.halfspacePolyhedron P.halfspaceMat P.halfspaceVec

lemma localSet_def (P : PlacedPolytope) :
    P.localSet = Matrix.halfspacePolyhedron P.halfspaceMat P.halfspaceVec := rfl

@[simp, grind =] lemma mem_localSet_iff (P : PlacedPolytope) (p : Fin 3 → ℝ) :
    p ∈ P.localSet ↔ ∀ r : Fin P.numHalfspaces, (P.halfspaceMat *ᵥ p) r ≤ P.halfspaceVec r :=
  Matrix.mem_halfspacePolyhedron_iff

theorem isConvexPolyhedron_localSet (P : PlacedPolytope) :
    TauCeti.IsConvexPolyhedron P.localSet := by
  have heq : P.localSet = {p : Fin 3 → ℝ | ∀ r : Fin P.numHalfspaces,
      ({ toFun := fun x ↦ (P.halfspaceMat *ᵥ x) r - P.halfspaceVec r
         linear := LinearMap.proj r ∘ₗ P.halfspaceMat.mulVecLin
         map_vadd' := fun x v ↦ by
           simp [vadd_eq_add, Matrix.mulVec_add]; ring
         cont := by fun_prop } : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ) p ≤ 0} := by
    ext p
    simp [P.mem_localSet_iff]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

theorem convex_localSet (P : PlacedPolytope) : Convex ℝ P.localSet :=
  Matrix.convex_halfspacePolyhedron P.halfspaceMat P.halfspaceVec

theorem isClosed_localSet (P : PlacedPolytope) : IsClosed P.localSet :=
  Matrix.isClosed_halfspacePolyhedron P.halfspaceMat P.halfspaceVec

/-- Assumption 1 together with unit quaternion offset: boundedness, nonempty interior,
unit-norm rows of `G`, strict positivity `h > 0`, and unit offset quaternion. -/
@[expose] def IsRegular (P : PlacedPolytope) : Prop :=
  Bornology.IsBounded P.localSet ∧
    (interior P.localSet).Nonempty ∧
    (∀ r : Fin P.numHalfspaces, (P.halfspaceMat r) ⬝ᵥ (P.halfspaceMat r) = 1) ∧
    (∀ r : Fin P.numHalfspaces, 0 < P.halfspaceVec r) ∧
    IsUnitQuat P.offset.2

lemma isRegular_def (P : PlacedPolytope) :
    P.IsRegular =
      (Bornology.IsBounded P.localSet ∧
        (interior P.localSet).Nonempty ∧
        (∀ r : Fin P.numHalfspaces, (P.halfspaceMat r) ⬝ᵥ (P.halfspaceMat r) = 1) ∧
        (∀ r : Fin P.numHalfspaces, 0 < P.halfspaceVec r) ∧
        IsUnitQuat P.offset.2) := rfl

@[simp, grind =] lemma isRegular_iff (P : PlacedPolytope) :
    P.IsRegular ↔
      Bornology.IsBounded P.localSet ∧
        (interior P.localSet).Nonempty ∧
        (∀ r : Fin P.numHalfspaces, (P.halfspaceMat r) ⬝ᵥ (P.halfspaceMat r) = 1) ∧
        (∀ r : Fin P.numHalfspaces, 0 < P.halfspaceVec r) ∧
        IsUnitQuat P.offset.2 := Iff.rfl

theorem zero_mem_interior_localSet {P : PlacedPolytope}
    (hh : ∀ r : Fin P.numHalfspaces, 0 < P.halfspaceVec r) :
    (0 : Fin 3 → ℝ) ∈ interior P.localSet := by
  let U : Set (Fin 3 → ℝ) :=
    {p | ∀ r : Fin P.numHalfspaces, (P.halfspaceMat *ᵥ p) r < P.halfspaceVec r}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ r : Fin P.numHalfspaces,
        (fun p : Fin 3 → ℝ ↦ (P.halfspaceMat *ᵥ p) r) ⁻¹' Set.Iio (P.halfspaceVec r) := by
      ext p; simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun r ↦
      isOpen_Iio.preimage
        ((LinearMap.proj r ∘ₗ P.halfspaceMat.mulVecLin).continuous_of_finiteDimensional)
  have hU_sub : U ⊆ P.localSet := fun p hp ↦ (P.mem_localSet_iff p).mpr fun r ↦ (hp r).le
  have h0U : (0 : Fin 3 → ℝ) ∈ U := fun r ↦ by simpa using hh r
  exact interior_maximal hU_sub hU_open h0U

theorem numHalfspaces_pos_of_bounded {P : PlacedPolytope}
    (hbdd : Bornology.IsBounded P.localSet) : 0 < P.numHalfspaces := by
  by_contra hle
  have hz : P.numHalfspaces = 0 := Nat.eq_zero_of_not_pos hle
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Fin 3 → ℝ)
  have hmem : (fun _ : Fin 3 ↦ max R 0 + 1) ∈ P.localSet := by
    rw [P.mem_localSet_iff]
    intro r
    exact Fin.elim0 (hz ▸ r)
  have hnorm : ‖(fun _ : Fin 3 ↦ max R 0 + 1)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have h0 : |max R 0 + 1| ≤ R := (norm_le_pi_norm (fun _ : Fin 3 ↦ max R 0 + 1) 0).trans hnorm
  linarith [le_abs_self (max R 0 + 1), le_max_left R 0]

/-- World-frame position `\bar{ρ}_{a,i}(q) = ρ_d + R(ξ_d) ρ_i` of an actuated polytope. -/
@[expose] def actuatedWorldPos (P : PlacedPolytope) (q : Pose) : Fin 3 → ℝ :=
  q.1 + quatRot q.2 *ᵥ P.offset.1

lemma actuatedWorldPos_def (P : PlacedPolytope) (q : Pose) :
    P.actuatedWorldPos q = q.1 + quatRot q.2 *ᵥ P.offset.1 := rfl

@[simp, grind =] lemma actuatedWorldPos_apply (P : PlacedPolytope) (q : Pose) (d : Fin 3) :
    P.actuatedWorldPos q d = q.1 d + (quatRot q.2 *ᵥ P.offset.1) d := rfl

/-- World-frame orientation `\bar{ξ}_{a,i}(q) = ξ_d ⊗ ξ_i` of an actuated polytope. -/
@[expose] def actuatedWorldQuat (P : PlacedPolytope) (q : Pose) : Fin 4 → ℝ :=
  quatMul q.2 P.offset.2

lemma actuatedWorldQuat_def (P : PlacedPolytope) (q : Pose) :
    P.actuatedWorldQuat q = quatMul q.2 P.offset.2 := rfl

@[simp, grind =] lemma quatOfVec_actuatedWorldQuat (P : PlacedPolytope) (q : Pose) :
    quatOfVec (P.actuatedWorldQuat q) = quatOfVec q.2 * quatOfVec P.offset.2 := by
  rw [actuatedWorldQuat_def, quatOfVec_quatMul]

theorem isUnitQuat_actuatedWorldQuat {P : PlacedPolytope} (hP : IsUnitQuat P.offset.2)
    {q : Pose} (hq : IsUnitQuat q.2) : IsUnitQuat (P.actuatedWorldQuat q) := by
  rw [isUnitQuat_iff_normSq, quatOfVec_actuatedWorldQuat, map_mul Quaternion.normSq,
    isUnitQuat_iff_normSq.mp hq, isUnitQuat_iff_normSq.mp hP, mul_one]

/-- Combined world-frame pose `(\bar{ρ}_{a,i}(q), \bar{ξ}_{a,i}(q))` of an actuated polytope. -/
@[expose] def actuatedWorldPose (P : PlacedPolytope) (q : Pose) : Pose :=
  (P.actuatedWorldPos q, P.actuatedWorldQuat q)

lemma actuatedWorldPose_def (P : PlacedPolytope) (q : Pose) :
    P.actuatedWorldPose q = (P.actuatedWorldPos q, P.actuatedWorldQuat q) := rfl

/-- World-frame set of an actuated polytope at configuration `q`. -/
@[expose] def actuatedWorldSet (P : PlacedPolytope) (q : Pose) : Set (Fin 3 → ℝ) :=
  (fun p ↦ P.actuatedWorldPos q + quatRot (P.actuatedWorldQuat q) *ᵥ p) '' P.localSet

lemma actuatedWorldSet_def (P : PlacedPolytope) (q : Pose) :
    P.actuatedWorldSet q =
      (fun p ↦ P.actuatedWorldPos q + quatRot (P.actuatedWorldQuat q) *ᵥ p) '' P.localSet := rfl

/-- World-frame set of a static environment polytope. -/
@[expose] def envWorldSet (P : PlacedPolytope) : Set (Fin 3 → ℝ) :=
  (fun p ↦ P.offset.1 + quatRot P.offset.2 *ᵥ p) '' P.localSet

lemma envWorldSet_def (P : PlacedPolytope) :
    P.envWorldSet = (fun p ↦ P.offset.1 + quatRot P.offset.2 *ᵥ p) '' P.localSet := rfl

end PlacedPolytope

/-- Assumption 2 (center-of-mass body frame): positive component masses and zero mass-weighted
sum of local positional offsets. -/
@[expose] def IsComCentered {nAct : ℕ} (act : Fin nAct → PlacedPolytope)
    (mass : Fin nAct → ℝ) : Prop :=
  (∀ i, 0 < mass i) ∧ (∑ i : Fin nAct, mass i • (act i).offset.1) = 0

lemma isComCentered_def {nAct : ℕ} (act : Fin nAct → PlacedPolytope) (mass : Fin nAct → ℝ) :
    IsComCentered act mass =
      ((∀ i, 0 < mass i) ∧ (∑ i : Fin nAct, mass i • (act i).offset.1) = 0) := rfl

@[simp, grind =] lemma isComCentered_iff {nAct : ℕ} (act : Fin nAct → PlacedPolytope)
    (mass : Fin nAct → ℝ) :
    IsComCentered act mass ↔
      (∀ i, 0 < mass i) ∧ (∑ i : Fin nAct, mass i • (act i).offset.1) = 0 := Iff.rfl

theorem sum_smul_actuatedWorldPos_eq {nAct : ℕ} {act : Fin nAct → PlacedPolytope}
    {mass : Fin nAct → ℝ} (hcom : IsComCentered act mass) (q : Pose) :
    (∑ i : Fin nAct, mass i • (act i).actuatedWorldPos q) = (∑ i : Fin nAct, mass i) • q.1 := by
  have hsum : (∑ i : Fin nAct, mass i • (act i).actuatedWorldPos q) =
      (∑ i : Fin nAct, mass i • q.1) +
        (∑ i : Fin nAct, (quatRot q.2 *ᵥ (mass i • (act i).offset.1))) := by
    simp only [PlacedPolytope.actuatedWorldPos_def, smul_add, Finset.sum_add_distrib,
      Matrix.mulVec_smul]
  rw [hsum, ← Finset.sum_smul, ← Matrix.mulVec_sum, hcom.2, Matrix.mulVec_zero, add_zero]

/-- Non-vacuity witness for Assumption 2 (`IsComCentered`) with `nAct ≥ 2`, positive masses, and
nonzero opposite local offsets summing to zero. -/
theorem exists_isComCentered_witness :
    ∃ (nAct : ℕ) (act : Fin nAct → PlacedPolytope) (mass : Fin nAct → ℝ),
      2 ≤ nAct ∧ (∀ i, 0 < (act i).numHalfspaces) ∧ (∀ i, (act i).offset.1 ≠ 0) ∧
      IsComCentered act mass := by
  let a : Fin 3 → ℝ := fun _ ↦ 1
  let off₀ : Pose := (![1, 0, 0], idQuat)
  let off₁ : Pose := (![-2, 0, 0], idQuat)
  let act : Fin 2 → PlacedPolytope := ![
    { numHalfspaces := 6
      halfspaceMat := Matrix.of fun r c ↦
        if r.1 < 3 then (if r.1 = c.1 then 1 else 0) else (if r.1 - 3 = c.1 then -1 else 0)
      halfspaceVec := fun r ↦ if h : r.1 < 3 then a ⟨r.1, h⟩ else a ⟨r.1 - 3, by omega⟩
      offset := off₀ },
    { numHalfspaces := 6
      halfspaceMat := Matrix.of fun r c ↦
        if r.1 < 3 then (if r.1 = c.1 then 1 else 0) else (if r.1 - 3 = c.1 then -1 else 0)
      halfspaceVec := fun r ↦ if h : r.1 < 3 then a ⟨r.1, h⟩ else a ⟨r.1 - 3, by omega⟩
      offset := off₁ }]
  let mass : Fin 2 → ℝ := ![2, 1]
  refine ⟨2, act, mass, le_rfl, fun i ↦ by fin_cases i <;> decide, fun i h ↦ ?_, ?_⟩
  · fin_cases i
    · have h0 := congrFun h 0; norm_num [act, off₀] at h0
    · have h0 := congrFun h 0; norm_num [act, off₁] at h0
  · refine ⟨fun i ↦ by fin_cases i <;> norm_num [mass], ?_⟩
    ext k
    rw [Fin.sum_univ_two]
    fin_cases k <;> norm_num [act, mass, off₀, off₁]

/-! ### 4. Concrete Non-Degenerate 3D Box Polytopes -/

/-- Concrete axis-aligned 3D box polytope `∏_{d=1}^3 [-a_d, a_d]` at parent offset `offset`. -/
@[expose] def mkBoxPolytope (a : Fin 3 → ℝ) (offset : Pose) : PlacedPolytope where
  numHalfspaces := 6
  halfspaceMat := Matrix.of fun r c ↦
    if r.1 < 3 then (if r.1 = c.1 then 1 else 0) else (if r.1 - 3 = c.1 then -1 else 0)
  halfspaceVec := fun r ↦ if h : r.1 < 3 then a ⟨r.1, h⟩ else a ⟨r.1 - 3, by omega⟩
  offset := offset

@[simp] lemma mkBoxPolytope_numHalfspaces (a : Fin 3 → ℝ) (offset : Pose) :
    (mkBoxPolytope a offset).numHalfspaces = 6 := rfl

@[simp] lemma mkBoxPolytope_offset (a : Fin 3 → ℝ) (offset : Pose) :
    (mkBoxPolytope a offset).offset = offset := rfl

@[grind =] lemma mem_localSet_mkBoxPolytope_iff (a : Fin 3 → ℝ) (offset : Pose)
    (p : Fin 3 → ℝ) :
    p ∈ (mkBoxPolytope a offset).localSet ↔ ∀ d : Fin 3, |p d| ≤ a d := by
  rw [PlacedPolytope.mem_localSet_iff]
  constructor
  · intro hp d
    match d with
    | 0 =>
      have h0 := hp (0 : Fin 6); have h1 := hp (3 : Fin 6)
      simp only [mkBoxPolytope, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
        at h0 h1
      norm_num at h0 h1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | 1 =>
      have h0 := hp (1 : Fin 6); have h1 := hp (4 : Fin 6)
      simp only [mkBoxPolytope, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
        at h0 h1
      norm_num at h0 h1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | 2 =>
      have h0 := hp (2 : Fin 6); have h1 := hp (5 : Fin 6)
      simp only [mkBoxPolytope, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
        at h0 h1
      norm_num at h0 h1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hp r
    fin_cases r <;>
      · simp only [mkBoxPolytope, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
        norm_num
        first
        | exact (abs_le.mp (hp 0)).2
        | exact (abs_le.mp (hp 1)).2
        | exact (abs_le.mp (hp 2)).2
        | linarith [(abs_le.mp (hp 0)).1]
        | linarith [(abs_le.mp (hp 1)).1]
        | linarith [(abs_le.mp (hp 2)).1]

theorem isRegular_mkBoxPolytope {a : Fin 3 → ℝ} (ha : ∀ d : Fin 3, 0 < a d)
    {offset : Pose} (hξ : IsUnitQuat offset.2) :
    (mkBoxPolytope a offset).IsRegular := by
  rw [PlacedPolytope.isRegular_iff]
  have hh : ∀ r : Fin 6, 0 < (mkBoxPolytope a offset).halfspaceVec r := by
    intro r
    dsimp [mkBoxPolytope]
    split_ifs <;> exact ha _
  refine ⟨?_, ⟨0, PlacedPolytope.zero_mem_interior_localSet hh⟩, ?_, hh, hξ⟩
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ)]
    refine ⟨max (a 0) (max (a 1) (a 2)), fun p hp ↦ ?_⟩
    rw [mem_localSet_mkBoxPolytope_iff] at hp
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
      (le_trans (ha 0).le (le_max_left _ _))]
    intro d
    fin_cases d
    · exact (hp 0).trans (le_max_left _ _)
    · exact (hp 1).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hp 2).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro r
    fin_cases r <;>
      simp [mkBoxPolytope, dotProduct, Fin.sum_univ_three]

end Polytopes

/-! ### 5. Pair-LP Collision Detection Core, Barrier Central Path, and SDFs -/

section PairLP

/-- Cost vector `c = (0, 0, 0, 2) ∈ ℝ⁴` for the pair-LP SDF `\eqref{sdfopt}` (`main.tex:299`). -/
@[expose] def pairObjCost : Fin 4 → ℝ := ![0, 0, 0, 2]

lemma pairObjCost_def : pairObjCost = (![0, 0, 0, 2] : Fin 4 → ℝ) := rfl

@[simp, grind =] lemma pairObjCost_apply (i : Fin 4) :
    pairObjCost i = (![0, 0, 0, 2] : Fin 4 → ℝ) i := rfl

@[simp, grind =] lemma pairObjCost_dotProduct (z : Fin 4 → ℝ) :
    pairObjCost ⬝ᵥ z = 2 * z 3 := by
  simp [pairObjCost_def, dotProduct, Fin.sum_univ_four]

/-- Single-polytope constraint block `[(G * R(ξ)ᵀ) | -1]` at world pose `wPose`. -/
@[expose] def polytopeLPBlock (P : PlacedPolytope) (wPose : Pose) :
    Matrix (Fin P.numHalfspaces) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    if h : c.1 < 3 then (P.halfspaceMat * (quatRot wPose.2)ᵀ) r ⟨c.1, h⟩ else -1

lemma polytopeLPBlock_def (P : PlacedPolytope) (wPose : Pose) :
    polytopeLPBlock P wPose = Matrix.of fun r c ↦
      if h : c.1 < 3 then (P.halfspaceMat * (quatRot wPose.2)ᵀ) r ⟨c.1, h⟩ else -1 := rfl

@[simp, grind =] lemma polytopeLPBlock_apply_castSucc (P : PlacedPolytope) (wPose : Pose)
    (r : Fin P.numHalfspaces) (k : Fin 3) :
    polytopeLPBlock P wPose r k.castSucc = (P.halfspaceMat * (quatRot wPose.2)ᵀ) r k := by
  simp [polytopeLPBlock_def, k.isLt]

@[simp, grind =] lemma polytopeLPBlock_apply_last (P : PlacedPolytope) (wPose : Pose)
    (r : Fin P.numHalfspaces) :
    polytopeLPBlock P wPose r 3 = -1 := by
  simp [polytopeLPBlock_def]

theorem polytopeLPBlock_mulVec (P : PlacedPolytope) (wPose : Pose) (z : Fin 4 → ℝ) :
    polytopeLPBlock P wPose *ᵥ z =
      (P.halfspaceMat * (quatRot wPose.2)ᵀ) *ᵥ (fun k : Fin 3 ↦ z k.castSucc) - fun _ ↦ z 3 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.sub_apply]
  change polytopeLPBlock P wPose r (0 : Fin 3).castSucc * z 0 +
      polytopeLPBlock P wPose r (1 : Fin 3).castSucc * z 1 +
      polytopeLPBlock P wPose r (2 : Fin 3).castSucc * z 2 +
      polytopeLPBlock P wPose r 3 * z 3 =
    ∑ k : Fin 3, (P.halfspaceMat * (quatRot wPose.2)ᵀ) r k * z k.castSucc - z 3
  rw [polytopeLPBlock_apply_castSucc, polytopeLPBlock_apply_castSucc,
    polytopeLPBlock_apply_castSucc, polytopeLPBlock_apply_last, Fin.sum_univ_three]
  change (P.halfspaceMat * (quatRot wPose.2)ᵀ) r 0 * z 0 +
      (P.halfspaceMat * (quatRot wPose.2)ᵀ) r 1 * z 1 +
      (P.halfspaceMat * (quatRot wPose.2)ᵀ) r 2 * z 2 + -1 * z 3 =
    (P.halfspaceMat * (quatRot wPose.2)ᵀ) r 0 * z (0 : Fin 3).castSucc +
      (P.halfspaceMat * (quatRot wPose.2)ᵀ) r 1 * z (1 : Fin 3).castSucc +
      (P.halfspaceMat * (quatRot wPose.2)ᵀ) r 2 * z (2 : Fin 3).castSucc - z 3
  have h0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
  have h1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
  have h2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  rw [h0, h1, h2]
  ring

/-- Pair-LP constraint matrix `A(q) ∈ ℝ^{(n₁ + n₂) × 4}` of `\eqref{sdfopt}` (`main.tex:276`). -/
@[expose] def pairLPMatrix (P₁ P₂ : PlacedPolytope) (q : Pose) :
    Matrix (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) (Fin 4) ℝ :=
  Matrix.fromRows
    (polytopeLPBlock P₁ (P₁.actuatedWorldPose q))
    (polytopeLPBlock P₂ P₂.offset)

lemma pairLPMatrix_def (P₁ P₂ : PlacedPolytope) (q : Pose) :
    pairLPMatrix P₁ P₂ q = Matrix.fromRows
      (polytopeLPBlock P₁ (P₁.actuatedWorldPose q))
      (polytopeLPBlock P₂ P₂.offset) := rfl

@[simp, grind =] lemma pairLPMatrix_inl (P₁ P₂ : PlacedPolytope) (q : Pose)
    (r : Fin P₁.numHalfspaces) (c : Fin 4) :
    pairLPMatrix P₁ P₂ q (Sum.inl r) c = polytopeLPBlock P₁ (P₁.actuatedWorldPose q) r c := rfl

@[simp, grind =] lemma pairLPMatrix_inr (P₁ P₂ : PlacedPolytope) (q : Pose)
    (r : Fin P₂.numHalfspaces) (c : Fin 4) :
    pairLPMatrix P₁ P₂ q (Sum.inr r) c = polytopeLPBlock P₂ P₂.offset r c := rfl

@[simp, grind =] lemma pairLPMatrix_mulVec_inl (P₁ P₂ : PlacedPolytope) (q : Pose) (z : Fin 4 → ℝ)
    (r : Fin P₁.numHalfspaces) :
    (pairLPMatrix P₁ P₂ q *ᵥ z) (Sum.inl r) =
      (polytopeLPBlock P₁ (P₁.actuatedWorldPose q) *ᵥ z) r := rfl

@[simp, grind =] lemma pairLPMatrix_mulVec_inr (P₁ P₂ : PlacedPolytope) (q : Pose) (z : Fin 4 → ℝ)
    (r : Fin P₂.numHalfspaces) :
    (pairLPMatrix P₁ P₂ q *ᵥ z) (Sum.inr r) = (polytopeLPBlock P₂ P₂.offset *ᵥ z) r := rfl

/-- Single-polytope right-hand side `h + G R(ξ)ᵀ ρ` at world pose `wPose`. -/
@[expose] def polytopeLPRHS (P : PlacedPolytope) (wPose : Pose) : Fin P.numHalfspaces → ℝ :=
  P.halfspaceVec + (P.halfspaceMat * (quatRot wPose.2)ᵀ) *ᵥ wPose.1

lemma polytopeLPRHS_def (P : PlacedPolytope) (wPose : Pose) :
    polytopeLPRHS P wPose =
      P.halfspaceVec + (P.halfspaceMat * (quatRot wPose.2)ᵀ) *ᵥ wPose.1 := rfl

@[simp, grind =] lemma polytopeLPRHS_apply (P : PlacedPolytope) (wPose : Pose)
    (r : Fin P.numHalfspaces) :
    polytopeLPRHS P wPose r =
      P.halfspaceVec r + ((P.halfspaceMat * (quatRot wPose.2)ᵀ) *ᵥ wPose.1) r := rfl

/-- Pair-LP right-hand side `b(q) ∈ ℝ^{n₁ + n₂}` of `\eqref{sdfopt}` (`main.tex:283`). -/
@[expose] def pairLPRHS (P₁ P₂ : PlacedPolytope) (q : Pose) :
    Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ :=
  Sum.elim (polytopeLPRHS P₁ (P₁.actuatedWorldPose q)) (polytopeLPRHS P₂ P₂.offset)

lemma pairLPRHS_def (P₁ P₂ : PlacedPolytope) (q : Pose) :
    pairLPRHS P₁ P₂ q =
      Sum.elim (polytopeLPRHS P₁ (P₁.actuatedWorldPose q)) (polytopeLPRHS P₂ P₂.offset) := rfl

@[simp, grind =] lemma pairLPRHS_inl (P₁ P₂ : PlacedPolytope) (q : Pose)
    (r : Fin P₁.numHalfspaces) :
    pairLPRHS P₁ P₂ q (Sum.inl r) = polytopeLPRHS P₁ (P₁.actuatedWorldPose q) r := rfl

@[simp, grind =] lemma pairLPRHS_inr (P₁ P₂ : PlacedPolytope) (q : Pose)
    (r : Fin P₂.numHalfspaces) :
    pairLPRHS P₁ P₂ q (Sum.inr r) = polytopeLPRHS P₂ P₂.offset r := rfl

/-- Inequality residual `g(z, q) = A(q) z - b(q)` (`main.tex:323`). -/
@[expose] def pairConstraintResidual (P₁ P₂ : PlacedPolytope) (z : Fin 4 → ℝ) (q : Pose) :
    Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ :=
  pairLPMatrix P₁ P₂ q *ᵥ z - pairLPRHS P₁ P₂ q

lemma pairConstraintResidual_def (P₁ P₂ : PlacedPolytope) (z : Fin 4 → ℝ) (q : Pose) :
    pairConstraintResidual P₁ P₂ z q = pairLPMatrix P₁ P₂ q *ᵥ z - pairLPRHS P₁ P₂ q := rfl

@[simp, grind =] lemma pairConstraintResidual_apply (P₁ P₂ : PlacedPolytope) (z : Fin 4 → ℝ)
    (q : Pose) (r : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) :
    pairConstraintResidual P₁ P₂ z q r =
      (pairLPMatrix P₁ P₂ q *ᵥ z) r - pairLPRHS P₁ P₂ q r := rfl

/-- Central-path KKT residual map `F_τ(γ, q)` (`\eqref{KKTsystem}`, `main.tex:290–293`). -/
@[expose] def pairKKTMap (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) :
    Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ :=
  LinearProgramming.centralPathKKTMap
    (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q) pairObjCost τ γ

lemma pairKKTMap_def (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) :
    pairKKTMap P₁ P₂ τ γ q =
      LinearProgramming.centralPathKKTMap
        (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q) pairObjCost τ γ := rfl

@[simp, grind =] lemma pairKKTMap_inl (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) (j : Fin 4) :
    pairKKTMap P₁ P₂ τ γ q (Sum.inl j) =
      pairObjCost j + ((pairLPMatrix P₁ P₂ q)ᵀ *ᵥ fun i ↦ γ (Sum.inr i)) j :=
  LinearProgramming.centralPathKKTMap_inl _ _ _ _ _ _

@[simp, grind =] lemma pairKKTMap_inr (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose)
    (i : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) :
    pairKKTMap P₁ P₂ τ γ q (Sum.inr i) =
      γ (Sum.inr i) * (pairLPRHS P₁ P₂ q i - (pairLPMatrix P₁ P₂ q *ᵥ fun j ↦ γ (Sum.inl j)) i)
        - τ :=
  LinearProgramming.centralPathKKTMap_inr _ _ _ _ _ _

/-- Unique central-path primal solution `z_τ(q) = (p_τ(q), α_τ(q))` (`main.tex:307`). -/
@[expose] noncomputable def pairPrimalCentral (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    Fin 4 → ℝ :=
  LinearProgramming.centralPathPrimal (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q) pairObjCost τ

lemma pairPrimalCentral_def (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    pairPrimalCentral P₁ P₂ τ q =
      LinearProgramming.centralPathPrimal
        (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q) pairObjCost τ := rfl

/-- Unique central-path dual multiplier `λ_τ(q)` (`main.tex:307`). -/
@[expose] noncomputable def pairDualCentral (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ :=
  LinearProgramming.centralPathDual (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q) pairObjCost τ

lemma pairDualCentral_def (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    pairDualCentral P₁ P₂ τ q =
      LinearProgramming.centralPathDual
        (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q) pairObjCost τ := rfl

/-- Combined central-path primal-dual solution `γ_τ(q) = (z_τ(q), λ_τ(q))` (`main.tex:307`). -/
@[expose] noncomputable def pairCentralSol (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ :=
  Sum.elim (pairPrimalCentral P₁ P₂ τ q) (pairDualCentral P₁ P₂ τ q)

lemma pairCentralSol_def (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    pairCentralSol P₁ P₂ τ q =
      Sum.elim (pairPrimalCentral P₁ P₂ τ q) (pairDualCentral P₁ P₂ τ q) := rfl

@[simp, grind =] lemma pairCentralSol_inl (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose)
    (j : Fin 4) :
    pairCentralSol P₁ P₂ τ q (Sum.inl j) = pairPrimalCentral P₁ P₂ τ q j := rfl

@[simp, grind =] lemma pairCentralSol_inr (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose)
    (i : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) :
    pairCentralSol P₁ P₂ τ q (Sum.inr i) = pairDualCentral P₁ P₂ τ q i := rfl

/-- Exact signed distance `Φ₀(q)` defined as the LP optimal value of `\eqref{sdfopt}`. -/
@[expose] noncomputable def exactSDF (P₁ P₂ : PlacedPolytope) (q : Pose) : ℝ :=
  sInf ((fun z : Fin 4 → ℝ ↦ pairObjCost ⬝ᵥ z) ''
    {z | ∀ r, (pairLPMatrix P₁ P₂ q *ᵥ z) r ≤ pairLPRHS P₁ P₂ q r})

lemma exactSDF_def (P₁ P₂ : PlacedPolytope) (q : Pose) :
    exactSDF P₁ P₂ q = sInf ((fun z : Fin 4 → ℝ ↦ pairObjCost ⬝ᵥ z) ''
      {z | ∀ r, (pairLPMatrix P₁ P₂ q *ᵥ z) r ≤ pairLPRHS P₁ P₂ q r}) := rfl

/-- Repaired smooth signed distance `Φ_τ(q) = 2 * α_τ(q) = c ⬝ᵥ z_τ(q)` matching `\eqref{sdfopt}`
(see `Papers/arxiv_2601_22849/README.md` for the missing factor of `2` in `\eqref{smoothdistfunc}`).
-/
@[expose] noncomputable def smoothSDF (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) : ℝ :=
  pairObjCost ⬝ᵥ pairPrimalCentral P₁ P₂ τ q

lemma smoothSDF_def (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    smoothSDF P₁ P₂ τ q = pairObjCost ⬝ᵥ pairPrimalCentral P₁ P₂ τ q := rfl

@[simp, grind =] lemma smoothSDF_eq_two_mul (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    smoothSDF P₁ P₂ τ q = 2 * pairPrimalCentral P₁ P₂ τ q 3 := by
  rw [smoothSDF_def, pairObjCost_dotProduct]

/-- Partial Jacobian `∂_q g(z, q) ∈ ℝ^{(n₁ + n₂) × 7}` of the inequality constraints wrt `q`. -/
@[expose] noncomputable def pairGradQ (P₁ P₂ : PlacedPolytope) (z : Fin 4 → ℝ) (q : Pose) :
    Matrix (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) (Fin 7) ℝ :=
  AdjointSensitivity.coordJacobian
    (fun q' : Fin 7 → ℝ ↦ pairConstraintResidual P₁ P₂ z (poseEquiv.symm q')) (poseEquiv q)

lemma pairGradQ_def (P₁ P₂ : PlacedPolytope) (z : Fin 4 → ℝ) (q : Pose) :
    pairGradQ P₁ P₂ z q = AdjointSensitivity.coordJacobian
      (fun q' : Fin 7 → ℝ ↦ pairConstraintResidual P₁ P₂ z (poseEquiv.symm q'))
      (poseEquiv q) := rfl

/-- Contact normal map `n_τ(γ, q) = ∂_q g(z, q)ᵀ λ ∈ ℝ⁷` (`\eqref{contactvectordef}`). -/
@[expose] noncomputable def contactNormalVec (P₁ P₂ : PlacedPolytope)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) : Fin 7 → ℝ :=
  (pairGradQ P₁ P₂ (fun j ↦ γ (Sum.inl j)) q)ᵀ *ᵥ fun i ↦ γ (Sum.inr i)

lemma contactNormalVec_def (P₁ P₂ : PlacedPolytope)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) :
    contactNormalVec P₁ P₂ γ q =
      (pairGradQ P₁ P₂ (fun j ↦ γ (Sum.inl j)) q)ᵀ *ᵥ fun i ↦ γ (Sum.inr i) := rfl

/-- Contact normal approximation `n_τ(q) := n_τ(γ_τ(q), q)` (`\eqref{contactvectordef}`). -/
@[expose] noncomputable def contactNormalApprox (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    Fin 7 → ℝ :=
  contactNormalVec P₁ P₂ (pairCentralSol P₁ P₂ τ q) q

lemma contactNormalApprox_def (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    contactNormalApprox P₁ P₂ τ q = contactNormalVec P₁ P₂ (pairCentralSol P₁ P₂ τ q) q := rfl

private lemma quatMul_apply_zero (ξ ζ : Fin 4 → ℝ) :
    quatMul ξ ζ 0 = ξ 0 * ζ 0 - ξ 1 * ζ 1 - ξ 2 * ζ 2 - ξ 3 * ζ 3 := by
  have h : quatMul ξ ζ 0 = (quatOfVec ξ * quatOfVec ζ).re := by
    have hq := congrArg QuaternionAlgebra.re (quatOfVec_quatMul ξ ζ)
    simpa [quatOfVec_apply] using hq
  rw [h]
  simp [quatOfVec_apply]
  ring

private lemma quatMul_apply_one (ξ ζ : Fin 4 → ℝ) :
    quatMul ξ ζ 1 = ξ 0 * ζ 1 + ξ 1 * ζ 0 + ξ 2 * ζ 3 - ξ 3 * ζ 2 := by
  have h : quatMul ξ ζ 1 = (quatOfVec ξ * quatOfVec ζ).imI := by
    have hq := congrArg QuaternionAlgebra.imI (quatOfVec_quatMul ξ ζ)
    simpa [quatOfVec_apply] using hq
  rw [h]
  simp [quatOfVec_apply]
  ring

private lemma quatMul_apply_two (ξ ζ : Fin 4 → ℝ) :
    quatMul ξ ζ 2 = ξ 0 * ζ 2 - ξ 1 * ζ 3 + ξ 2 * ζ 0 + ξ 3 * ζ 1 := by
  have h : quatMul ξ ζ 2 = (quatOfVec ξ * quatOfVec ζ).imJ := by
    have hq := congrArg QuaternionAlgebra.imJ (quatOfVec_quatMul ξ ζ)
    simpa [quatOfVec_apply] using hq
  rw [h]
  simp [quatOfVec_apply]
  ring

private lemma quatMul_apply_three (ξ ζ : Fin 4 → ℝ) :
    quatMul ξ ζ 3 = ξ 0 * ζ 3 + ξ 1 * ζ 2 - ξ 2 * ζ 1 + ξ 3 * ζ 0 := by
  have h : quatMul ξ ζ 3 = (quatOfVec ξ * quatOfVec ζ).imK := by
    have hq := congrArg QuaternionAlgebra.imK (quatOfVec_quatMul ξ ζ)
    simpa [quatOfVec_apply] using hq
  rw [h]
  simp [quatOfVec_apply]

theorem contDiff_quatMul {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {k : ℕ∞ω}
    {s : Set Q} {f g : Q → Fin 4 → ℝ} (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) :
    ContDiffOn ℝ k (fun x ↦ quatMul (f x) (g x)) s := by
  rw [contDiffOn_pi]
  intro i
  have hf' : ∀ r : Fin 4, ContDiffOn ℝ k (fun x ↦ f x r) s := fun r ↦
    (contDiffOn_pi.mp hf) r
  have hg' : ∀ r : Fin 4, ContDiffOn ℝ k (fun x ↦ g x r) s := fun r ↦
    (contDiffOn_pi.mp hg) r
  match i with
  | 0 =>
    have heq : (fun x ↦ quatMul (f x) (g x) 0) = fun x ↦
        f x 0 * g x 0 - f x 1 * g x 1 - f x 2 * g x 2 - f x 3 * g x 3 :=
      funext fun x ↦ quatMul_apply_zero (f x) (g x)
    rw [heq]
    exact ((((hf' 0).mul (hg' 0)).sub ((hf' 1).mul (hg' 1))).sub
      ((hf' 2).mul (hg' 2))).sub ((hf' 3).mul (hg' 3))
  | 1 =>
    have heq : (fun x ↦ quatMul (f x) (g x) 1) = fun x ↦
        f x 0 * g x 1 + f x 1 * g x 0 + f x 2 * g x 3 - f x 3 * g x 2 :=
      funext fun x ↦ quatMul_apply_one (f x) (g x)
    rw [heq]
    exact ((((hf' 0).mul (hg' 1)).add ((hf' 1).mul (hg' 0))).add
      ((hf' 2).mul (hg' 3))).sub ((hf' 3).mul (hg' 2))
  | 2 =>
    have heq : (fun x ↦ quatMul (f x) (g x) 2) = fun x ↦
        f x 0 * g x 2 - f x 1 * g x 3 + f x 2 * g x 0 + f x 3 * g x 1 :=
      funext fun x ↦ quatMul_apply_two (f x) (g x)
    rw [heq]
    exact ((((hf' 0).mul (hg' 2)).sub ((hf' 1).mul (hg' 3))).add
      ((hf' 2).mul (hg' 0))).add ((hf' 3).mul (hg' 1))
  | 3 =>
    have heq : (fun x ↦ quatMul (f x) (g x) 3) = fun x ↦
        f x 0 * g x 3 + f x 1 * g x 2 - f x 2 * g x 1 + f x 3 * g x 0 :=
      funext fun x ↦ quatMul_apply_three (f x) (g x)
    rw [heq]
    exact ((((hf' 0).mul (hg' 3)).add ((hf' 1).mul (hg' 2))).sub
      ((hf' 2).mul (hg' 1))).add ((hf' 3).mul (hg' 0))

theorem contDiff_actuatedWorldPos (P : PlacedPolytope) {k : ℕ∞ω} :
    ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ P.actuatedWorldPos (poseEquiv.symm q)) := by
  rw [contDiff_pi]
  intro i
  have h1 : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ (poseEquiv.symm q).1 i) := by
    simpa only [poseEquiv_symm_fst] using
      (contDiff_apply ℝ (fun _ : Fin 7 ↦ ℝ) (Fin.castAdd 4 i) :
        ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ q (Fin.castAdd 4 i)))
  have h2 : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦
      ∑ j : Fin 3, quatRot (poseEquiv.symm q).2 i j * P.offset.1 j) := by
    refine ContDiff.sum fun j _ ↦ ContDiff.mul ?_ contDiff_const
    have hq2 : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ (poseEquiv.symm q).2) :=
      contDiff_pi.mpr fun r ↦ by
        simpa only [poseEquiv_symm_snd] using
          (contDiff_apply ℝ (fun _ : Fin 7 ↦ ℝ) (Fin.natAdd 3 r) :
            ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ q (Fin.natAdd 3 r)))
    have hrot : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦
        fun r c : Fin 3 ↦ quatRot (poseEquiv.symm q).2 r c) :=
      contDiff_quatRot.comp hq2
    exact (contDiff_pi.mp ((contDiff_pi.mp hrot) i)) j
  simpa only [PlacedPolytope.actuatedWorldPos_apply, Matrix.mulVec, dotProduct] using h1.add h2

theorem contDiff_actuatedWorldQuat (P : PlacedPolytope) {k : ℕ∞ω} :
    ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ P.actuatedWorldQuat (poseEquiv.symm q)) := by
  rw [← contDiffOn_univ]
  have hq : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ (poseEquiv.symm q).2) :=
    contDiff_pi.mpr fun r ↦ by
      simpa only [poseEquiv_symm_snd] using
        (contDiff_apply ℝ (fun _ : Fin 7 ↦ ℝ) (Fin.natAdd 3 r) :
          ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ q (Fin.natAdd 3 r)))
  simpa only [PlacedPolytope.actuatedWorldQuat_def] using
    contDiff_quatMul hq.contDiffOn contDiffOn_const

theorem contDiff_pairLPMatrix (P₁ P₂ : PlacedPolytope) {k : ℕ∞ω}
    (r : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) (c : Fin 4) :
    ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ pairLPMatrix P₁ P₂ (poseEquiv.symm q) r c) := by
  rcases r with r₁ | r₂
  · simp only [pairLPMatrix_inl, polytopeLPBlock_def, Matrix.of_apply]
    split_ifs with hc
    · have hrot : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦
          fun a b : Fin 3 ↦ quatRot (P₁.actuatedWorldPose (poseEquiv.symm q)).2 a b) :=
        contDiff_quatRot.comp (contDiff_actuatedWorldQuat P₁)
      have hent : ∀ m : Fin 3, ContDiff ℝ k (fun q : Fin 7 → ℝ ↦
          P₁.halfspaceMat r₁ m *
            quatRot (P₁.actuatedWorldPose (poseEquiv.symm q)).2 ⟨c.1, hc⟩ m) := fun m ↦
        contDiff_const.mul ((contDiff_pi.mp ((contDiff_pi.mp hrot) ⟨c.1, hc⟩)) m)
      simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
        ContDiff.sum fun m _ ↦ hent m
    · exact contDiff_const
  · exact contDiff_const

theorem contDiff_pairLPRHS (P₁ P₂ : PlacedPolytope) {k : ℕ∞ω}
    (r : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) :
    ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ pairLPRHS P₁ P₂ (poseEquiv.symm q) r) := by
  rcases r with r₁ | r₂
  · have hrot : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦
        fun a b : Fin 3 ↦ quatRot (P₁.actuatedWorldPose (poseEquiv.symm q)).2 a b) :=
      contDiff_quatRot.comp (contDiff_actuatedWorldQuat P₁)
    have hpos : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦
        (P₁.actuatedWorldPose (poseEquiv.symm q)).1) :=
      contDiff_actuatedWorldPos P₁
    have hmul : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦
        ∑ j : Fin 3, (P₁.halfspaceMat *
          (quatRot (P₁.actuatedWorldPose (poseEquiv.symm q)).2)ᵀ) r₁ j *
            (P₁.actuatedWorldPose (poseEquiv.symm q)).1 j) := by
      refine ContDiff.sum fun j _ ↦ ContDiff.mul ?_ ((contDiff_pi.mp hpos) j)
      have hrow : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦
          ∑ m : Fin 3, P₁.halfspaceMat r₁ m *
            quatRot (P₁.actuatedWorldPose (poseEquiv.symm q)).2 j m) :=
        ContDiff.sum fun m _ ↦
          contDiff_const.mul ((contDiff_pi.mp ((contDiff_pi.mp hrot) j)) m)
      simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hrow
    simpa only [pairLPRHS_inl, polytopeLPRHS_apply, Matrix.mulVec, dotProduct] using
      contDiff_const.add hmul
  · exact contDiff_const

theorem contDiff_pairConstraintResidual (P₁ P₂ : PlacedPolytope) (z : Fin 4 → ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun q : Fin 7 → ℝ ↦ pairConstraintResidual P₁ P₂ z (poseEquiv.symm q)) := by
  rw [contDiff_pi]
  intro r
  have h1 : ContDiff ℝ k (fun q : Fin 7 → ℝ ↦
      ∑ c : Fin 4, pairLPMatrix P₁ P₂ (poseEquiv.symm q) r c * z c) :=
    ContDiff.sum fun c _ ↦ (contDiff_pairLPMatrix P₁ P₂ r c).mul contDiff_const
  simpa only [pairConstraintResidual_apply, Matrix.mulVec, dotProduct] using
    h1.sub (contDiff_pairLPRHS P₁ P₂ r)

end PairLP

end Papers.arxiv_2601_22849
