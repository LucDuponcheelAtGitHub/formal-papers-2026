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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2601_22849.Defs

import PaperLib.Optimization.LinearProgramming.MotzkinAlternative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth Differentiable Collision Detection (Section 3.A)

Formalizes Section 3.A of Dietz, Albrecht, Frison, Diehl, and Nurkanović
(arXiv:2601.22849v1, CC BY 4.0) using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Pair-LP constraint equivalence and world-frame geometry**: equivalence
   between `pairLPMatrix P₁ P₂ q *ᵥ z ≤ pairLPRHS P₁ P₂ q` and the two world-frame halfspace
   blocks, and equivalence of `α ≤ 0` feasibility with world-frame polytope intersection.
2. **Example 1 and Figure 2 (`pointPolytope2DSDF`)**: 2D point-polytope LP equivalence and
   exact `{1, 0, -0.4}` level-set verification on `[-1.5, 1.5] × [-0.5, 0.5]`.
3. **Assumption 1, Stiemke's theorem, strict feasibility, and rank 4**: Stiemke dual certificate
   for regular polytopes, strict primal and dual feasibility, and full column rank `4`.
4. **Proposition 1**: $C^\infty$ smoothness, upper-bound property, convergence as $\tau \to 0^+$,
   and feasible-region over-approximation for `smoothSDF` ($2\alpha_\tau(q) = c^\top z_\tau(q)$).

Sections 3.B and 3.D (barrier interpretation, primal/dual compactness, saddle bounds, and
row-rescaling) live in `Papers/arxiv_2601_22849/CollisionBarrier.lean`; directional derivatives,
contact-normal convergence, and accompanying counterexamples live in
`Papers/arxiv_2601_22849/HoganDerivative.lean`. See `Papers/arxiv_2601_22849/README.md` for
additional formalization notes.
-/

public section

namespace Papers.arxiv_2601_22849

open Filter Topology
open scoped ContDiff Matrix

/-! ### 1. Constraint Equivalence and World-Frame Geometry -/

section Geometry

private lemma snoc_primal (z : Fin 4 → ℝ) :
    Fin.snoc (fun k : Fin 3 ↦ z k.castSucc) (z 3) = z := by
  ext i; fin_cases i <;> rfl

private lemma quatRot_transpose_mul_self_of_isUnitQuat {ξ : Fin 4 → ℝ} (hξ : IsUnitQuat ξ) :
    (quatRot ξ)ᵀ * quatRot ξ = 1 := by
  rw [quatRot_def, Quaternion.rotMatrix_transpose_mul_self, isUnitQuat_iff_normSq.mp hξ]; simp

private lemma quatRot_mul_transpose_self_of_isUnitQuat {ξ : Fin 4 → ℝ} (hξ : IsUnitQuat ξ) :
    quatRot ξ * (quatRot ξ)ᵀ = 1 := by
  rw [quatRot_def, Quaternion.rotMatrix_mul_transpose_self, isUnitQuat_iff_normSq.mp hξ]; simp

private lemma polytopeLPBlock_mulVec_sub_rhs (P : PlacedPolytope) (wPose : Pose)
    (z : Fin 4 → ℝ) (r : Fin P.numHalfspaces) :
    (polytopeLPBlock P wPose *ᵥ z) r - polytopeLPRHS P wPose r =
      (P.halfspaceMat *ᵥ ((quatRot wPose.2)ᵀ *ᵥ
        ((fun k : Fin 3 ↦ z k.castSucc) - wPose.1))) r - (P.halfspaceVec r + z 3) := by
  rw [polytopeLPBlock_mulVec, polytopeLPRHS_apply, Pi.sub_apply, Matrix.mulVec_sub,
    Matrix.mulVec_sub, Pi.sub_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  ring

theorem polytopeLPBlock_mulVec_le_rhs_iff (P : PlacedPolytope) (wPose : Pose) (z : Fin 4 → ℝ) :
    (∀ r, (polytopeLPBlock P wPose *ᵥ z) r ≤ polytopeLPRHS P wPose r) ↔
      ∀ r, (P.halfspaceMat *ᵥ ((quatRot wPose.2)ᵀ *ᵥ
        ((fun k : Fin 3 ↦ z k.castSucc) - wPose.1))) r ≤ P.halfspaceVec r + z 3 :=
  forall_congr' fun r ↦ by
    have h := polytopeLPBlock_mulVec_sub_rhs P wPose z r
    constructor <;> intro hr <;> linarith

theorem pairLPMatrix_mulVec_le_pairLPRHS_iff (P₁ P₂ : PlacedPolytope) (q : Pose)
    (z : Fin 4 → ℝ) :
    (∀ r, (pairLPMatrix P₁ P₂ q *ᵥ z) r ≤ pairLPRHS P₁ P₂ q r) ↔
      (∀ r₁, (P₁.halfspaceMat *ᵥ ((quatRot (P₁.actuatedWorldQuat q))ᵀ *ᵥ
        ((fun k : Fin 3 ↦ z k.castSucc) - P₁.actuatedWorldPos q))) r₁ ≤
          P₁.halfspaceVec r₁ + z 3) ∧
      (∀ r₂, (P₂.halfspaceMat *ᵥ ((quatRot P₂.offset.2)ᵀ *ᵥ
        ((fun k : Fin 3 ↦ z k.castSucc) - P₂.offset.1))) r₂ ≤
          P₂.halfspaceVec r₂ + z 3) := by
  rw [Sum.forall]
  simp only [pairLPMatrix_mulVec_inl, pairLPMatrix_mulVec_inr, pairLPRHS_inl, pairLPRHS_inr]
  rw [polytopeLPBlock_mulVec_le_rhs_iff, polytopeLPBlock_mulVec_le_rhs_iff]
  rfl

theorem mem_actuatedWorldSet_iff_mem_localSet {P : PlacedPolytope} {q : Pose}
    (hP : IsUnitQuat P.offset.2) (hq : IsUnitQuat q.2) (p : Fin 3 → ℝ) :
    p ∈ P.actuatedWorldSet q ↔
      (quatRot (P.actuatedWorldQuat q))ᵀ *ᵥ (p - P.actuatedWorldPos q) ∈ P.localSet := by
  have hu := PlacedPolytope.isUnitQuat_actuatedWorldQuat hP hq
  constructor
  · rintro ⟨p₀, hp₀, rfl⟩
    rw [add_sub_cancel_left, Matrix.mulVec_mulVec,
      quatRot_transpose_mul_self_of_isUnitQuat hu, Matrix.one_mulVec]
    exact hp₀
  · intro hp
    refine ⟨(quatRot (P.actuatedWorldQuat q))ᵀ *ᵥ (p - P.actuatedWorldPos q), hp, ?_⟩
    dsimp only
    rw [Matrix.mulVec_mulVec, quatRot_mul_transpose_self_of_isUnitQuat hu,
      Matrix.one_mulVec, add_sub_cancel]

theorem mem_envWorldSet_iff_mem_localSet {P : PlacedPolytope}
    (hP : IsUnitQuat P.offset.2) (p : Fin 3 → ℝ) :
    p ∈ P.envWorldSet ↔
      (quatRot P.offset.2)ᵀ *ᵥ (p - P.offset.1) ∈ P.localSet := by
  constructor
  · rintro ⟨p₀, hp₀, rfl⟩
    rw [add_sub_cancel_left, Matrix.mulVec_mulVec,
      quatRot_transpose_mul_self_of_isUnitQuat hP, Matrix.one_mulVec]
    exact hp₀
  · intro hp
    refine ⟨(quatRot P.offset.2)ᵀ *ᵥ (p - P.offset.1), hp, ?_⟩
    dsimp only
    rw [Matrix.mulVec_mulVec, quatRot_mul_transpose_self_of_isUnitQuat hP,
      Matrix.one_mulVec, add_sub_cancel]

theorem pairLP_feasible_nonpos_iff_worldSet_inter_nonempty {P₁ P₂ : PlacedPolytope} {q : Pose}
    (hP₁ : IsUnitQuat P₁.offset.2) (hP₂ : IsUnitQuat P₂.offset.2) (hq : IsUnitQuat q.2) :
    (∃ z : Fin 4 → ℝ, (∀ r, (pairLPMatrix P₁ P₂ q *ᵥ z) r ≤ pairLPRHS P₁ P₂ q r) ∧
        z 3 ≤ 0) ↔
      (P₁.actuatedWorldSet q ∩ P₂.envWorldSet).Nonempty := by
  constructor
  · rintro ⟨z, hz, hα⟩
    rw [pairLPMatrix_mulVec_le_pairLPRHS_iff] at hz
    refine ⟨fun k : Fin 3 ↦ z k.castSucc, ?_, ?_⟩
    · rw [mem_actuatedWorldSet_iff_mem_localSet hP₁ hq, PlacedPolytope.mem_localSet_iff]
      intro r₁; linarith [hz.1 r₁]
    · rw [mem_envWorldSet_iff_mem_localSet hP₂, PlacedPolytope.mem_localSet_iff]
      intro r₂; linarith [hz.2 r₂]
  · rintro ⟨p, hp₁, hp₂⟩
    rw [mem_actuatedWorldSet_iff_mem_localSet hP₁ hq, PlacedPolytope.mem_localSet_iff] at hp₁
    rw [mem_envWorldSet_iff_mem_localSet hP₂, PlacedPolytope.mem_localSet_iff] at hp₂
    have hsnoc : (fun k : Fin 3 ↦ (Fin.snoc p (0 : ℝ) : Fin 4 → ℝ) k.castSucc) = p :=
      funext fun k ↦ by simp
    have hlast : (Fin.snoc p (0 : ℝ) : Fin 4 → ℝ) 3 = 0 := by simp [Fin.snoc]
    refine ⟨Fin.snoc p (0 : ℝ), ?_, hlast.le⟩
    rw [pairLPMatrix_mulVec_le_pairLPRHS_iff]
    refine ⟨fun r₁ ↦ ?_, fun r₂ ↦ ?_⟩
    · rw [hsnoc, hlast, add_zero]; exact hp₁ r₁
    · rw [hsnoc, hlast, add_zero]; exact hp₂ r₂

end Geometry

/-! ### 2. Example 1 and Figure 2 Point-Polytope 2D SDF -/

section Example2D

/-- Two-dimensional point-polytope signed distance `Φ^{2d}_0(ρ^{2d})` from Example 1
(`main.tex:262–270`). -/
@[expose] noncomputable def pointPolytope2DSDF {nh : ℕ}
    (G2d : Matrix (Fin nh) (Fin 2) ℝ) (h2d : Fin nh → ℝ) (ρ2d : Fin 2 → ℝ) : ℝ :=
  sInf {α : ℝ | ∃ p2d : Fin 2 → ℝ, p2d = ρ2d ∧ ∀ i : Fin nh, (G2d *ᵥ p2d) i ≤ h2d i + α}

lemma pointPolytope2DSDF_def {nh : ℕ} (G2d : Matrix (Fin nh) (Fin 2) ℝ)
    (h2d : Fin nh → ℝ) (ρ2d : Fin 2 → ℝ) :
    pointPolytope2DSDF G2d h2d ρ2d =
      sInf {α : ℝ | ∃ p2d : Fin 2 → ℝ, p2d = ρ2d ∧ ∀ i : Fin nh, (G2d *ᵥ p2d) i ≤ h2d i + α} :=
  rfl

theorem pointPolytope2DSDF_eq_sup' {nh : ℕ} (hnh : 0 < nh)
    (G2d : Matrix (Fin nh) (Fin 2) ℝ) (h2d : Fin nh → ℝ) (ρ2d : Fin 2 → ℝ) :
    pointPolytope2DSDF G2d h2d ρ2d =
      Finset.univ.sup' ⟨⟨0, hnh⟩, Finset.mem_univ _⟩ fun i ↦ (G2d *ᵥ ρ2d) i - h2d i := by
  let _ : Nonempty (Fin nh) := ⟨⟨0, hnh⟩⟩
  refine IsLeast.csInf_eq ⟨⟨ρ2d, rfl, fun i ↦ ?_⟩, ?_⟩
  · linarith [Finset.le_sup' (fun j : Fin nh ↦ (G2d *ᵥ ρ2d) j - h2d j) (Finset.mem_univ i)]
  · rintro α ⟨p2d, rfl, hp⟩
    exact Finset.sup'_le _ _ fun i _ ↦ by linarith [hp i]

/-- Inequality constraint matrix for the 2D Example 1 LP in `(p^{2d}, α) ∈ ℝ³`. -/
@[expose] def pointPolytope2DLPMat {nh : ℕ} (G2d : Matrix (Fin nh) (Fin 2) ℝ) :
    Matrix (Fin 2 ⊕ Fin 2 ⊕ Fin nh) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ match r with
    | .inl i => if c.1 < 2 then (if c.1 = i.1 then 1 else 0) else 0
    | .inr (.inl i) => if c.1 < 2 then (if c.1 = i.1 then -1 else 0) else 0
    | .inr (.inr i) => if h : c.1 < 2 then G2d i ⟨c.1, h⟩ else -1

/-- Right-hand side vector for the 2D Example 1 LP. -/
@[expose] def pointPolytope2DLPRHS {nh : ℕ} (h2d : Fin nh → ℝ) (ρ2d : Fin 2 → ℝ) :
    Fin 2 ⊕ Fin 2 ⊕ Fin nh → ℝ :=
  Sum.elim ρ2d (Sum.elim (-ρ2d) h2d)

/-- Objective vector `(0, 0, 1)` for the 2D Example 1 LP (no factor of `2`). -/
@[expose] def pointPolytope2DCost : Fin 3 → ℝ := ![0, 0, 1]

theorem pointPolytope2DSDF_eq_lpOpt {nh : ℕ} (hnh : 0 < nh)
    (G2d : Matrix (Fin nh) (Fin 2) ℝ) (h2d : Fin nh → ℝ) (ρ2d : Fin 2 → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalOptimal
      (-pointPolytope2DLPMat G2d) (-pointPolytope2DLPRHS h2d ρ2d) pointPolytope2DCost
      (Fin.snoc ρ2d (pointPolytope2DSDF G2d h2d ρ2d)) ∧
    pointPolytope2DSDF G2d h2d ρ2d =
      sInf ((pointPolytope2DCost ⬝ᵥ ·) ''
        {z : Fin 3 → ℝ |
          ∀ r, (pointPolytope2DLPMat G2d *ᵥ z) r ≤ pointPolytope2DLPRHS h2d ρ2d r}) := by
  have hfeas_iff : ∀ z : Fin 3 → ℝ,
      (∀ r, (pointPolytope2DLPMat G2d *ᵥ z) r ≤ pointPolytope2DLPRHS h2d ρ2d r) ↔
        (fun k : Fin 2 ↦ z k.castSucc) = ρ2d ∧
          ∀ i : Fin nh, (G2d *ᵥ (fun k : Fin 2 ↦ z k.castSucc)) i ≤ h2d i + z 2 := by
    intro z
    rw [Sum.forall, Sum.forall]
    have hl : ∀ i : Fin 2, (pointPolytope2DLPMat G2d *ᵥ z) (.inl i) = z i.castSucc := fun i ↦ by
      fin_cases i <;> simp [pointPolytope2DLPMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hr : ∀ i : Fin 2,
        (pointPolytope2DLPMat G2d *ᵥ z) (.inr (.inl i)) = -z i.castSucc := fun i ↦ by
      fin_cases i <;> simp [pointPolytope2DLPMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hg : ∀ i : Fin nh, (pointPolytope2DLPMat G2d *ᵥ z) (.inr (.inr i)) =
        (G2d *ᵥ (fun k : Fin 2 ↦ z k.castSucc)) i - z 2 := fun i ↦ by
      simp [pointPolytope2DLPMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
      ring
    simp only [pointPolytope2DLPRHS, Sum.elim_inl, Sum.elim_inr, hl, hr, hg, Pi.neg_apply,
      neg_le_neg_iff, sub_le_iff_le_add]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨funext fun i ↦ le_antisymm (h1 i) (h2 i), h3⟩,
      fun ⟨rfl, h3⟩ ↦ ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, h3⟩⟩
  let α₀ := pointPolytope2DSDF G2d h2d ρ2d
  let z₀ : Fin 3 → ℝ := Fin.snoc ρ2d α₀
  have hsup := pointPolytope2DSDF_eq_sup' hnh G2d h2d ρ2d
  let _ : Nonempty (Fin nh) := ⟨⟨0, hnh⟩⟩
  have hcost : ∀ z : Fin 3 → ℝ, pointPolytope2DCost ⬝ᵥ z = z 2 := fun z ↦ by
    simp [pointPolytope2DCost, dotProduct, Fin.sum_univ_three]
  have hz₀_feas : ∀ r, (pointPolytope2DLPMat G2d *ᵥ z₀) r ≤ pointPolytope2DLPRHS h2d ρ2d r := by
    rw [hfeas_iff]
    have hp : (fun k : Fin 2 ↦ z₀ k.castSucc) = ρ2d := funext fun k ↦ by simp [z₀]
    have ha : z₀ 2 = α₀ := by simp [z₀, Fin.snoc]
    refine ⟨hp, fun i ↦ ?_⟩
    have hle : (G2d *ᵥ ρ2d) i - h2d i ≤ α₀ :=
      (Finset.le_sup' (fun j : Fin nh ↦ (G2d *ᵥ ρ2d) j - h2d j) (Finset.mem_univ i)).trans_eq
        hsup.symm
    rw [hp, ha]; linarith
  have hopt : LinearProgramming.IsUnrestrictedIneqPrimalOptimal
      (-pointPolytope2DLPMat G2d) (-pointPolytope2DLPRHS h2d ρ2d) pointPolytope2DCost z₀ := by
    refine ⟨fun r ↦ ?_, fun z hz ↦ ?_⟩
    · simpa [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hz₀_feas r
    · have hz' : ∀ r, (pointPolytope2DLPMat G2d *ᵥ z) r ≤ pointPolytope2DLPRHS h2d ρ2d r :=
        fun r ↦ by simpa [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hz r
      obtain ⟨hp, hg⟩ := (hfeas_iff z).mp hz'
      rw [hcost, hcost]
      change α₀ ≤ z 2
      rw [show α₀ = pointPolytope2DSDF G2d h2d ρ2d from rfl, hsup]
      exact Finset.sup'_le _ _ fun i _ ↦ by rw [← hp]; linarith [hg i]
  refine ⟨hopt, ?_⟩
  have hval := hopt.dotProduct_eq_sInf
  have hset : {x' : Fin 3 → ℝ | LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (-pointPolytope2DLPMat G2d) (-pointPolytope2DLPRHS h2d ρ2d) x'} =
      {z : Fin 3 → ℝ |
        ∀ r, (pointPolytope2DLPMat G2d *ᵥ z) r ≤ pointPolytope2DLPRHS h2d ρ2d r} := by
    ext z; simp only [Set.mem_ofPred_eq, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
      Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]
  rw [hset] at hval
  have hz₀_val : pointPolytope2DCost ⬝ᵥ z₀ = α₀ := by rw [hcost]; simp [z₀, Fin.snoc]
  exact hz₀_val.symm.trans hval

/-- Halfspace matrix for the Figure 2 cuboid `[-1.5, 1.5] × [-0.5, 0.5]`. -/
@[expose] def fig2CuboidMat : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

/-- Halfspace vector `(1.5, 1.5, 0.5, 0.5)` for the Figure 2 cuboid `[-1.5, 1.5] × [-0.5, 0.5]`. -/
@[expose] noncomputable def fig2CuboidVec : Fin 4 → ℝ := ![3 / 2, 3 / 2, 1 / 2, 1 / 2]

theorem pointPolytope2DSDF_fig2Cuboid (ρ : Fin 2 → ℝ) :
    pointPolytope2DSDF fig2CuboidMat fig2CuboidVec ρ =
      max (|ρ 0| - 3 / 2) (|ρ 1| - 1 / 2) := by
  have h0 : (fig2CuboidMat *ᵥ ρ) 0 - fig2CuboidVec 0 = ρ 0 - 3 / 2 := by
    simp [fig2CuboidMat, fig2CuboidVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (fig2CuboidMat *ᵥ ρ) 1 - fig2CuboidVec 1 = -ρ 0 - 3 / 2 := by
    simp [fig2CuboidMat, fig2CuboidVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : (fig2CuboidMat *ᵥ ρ) 2 - fig2CuboidVec 2 = ρ 1 - 1 / 2 := by
    simp [fig2CuboidMat, fig2CuboidVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h3 : (fig2CuboidMat *ᵥ ρ) 3 - fig2CuboidVec 3 = -ρ 1 - 1 / 2 := by
    simp [fig2CuboidMat, fig2CuboidVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [pointPolytope2DSDF_eq_sup' (by norm_num)]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    match i with
    | 0 => linarith [h0, le_abs_self (ρ 0), le_max_left (|ρ 0| - 3 / 2) (|ρ 1| - 1 / 2)]
    | 1 => linarith [h1, neg_le_abs (ρ 0), le_max_left (|ρ 0| - 3 / 2) (|ρ 1| - 1 / 2)]
    | 2 => linarith [h2, le_abs_self (ρ 1), le_max_right (|ρ 0| - 3 / 2) (|ρ 1| - 1 / 2)]
    | 3 => linarith [h3, neg_le_abs (ρ 1), le_max_right (|ρ 0| - 3 / 2) (|ρ 1| - 1 / 2)]
  · refine max_le ?_ ?_
    · rcases le_total 0 (ρ 0) with h | h
      · have hm := Finset.le_sup' (fun i : Fin 4 ↦ (fig2CuboidMat *ᵥ ρ) i - fig2CuboidVec i)
          (Finset.mem_univ (0 : Fin 4))
        rw [abs_of_nonneg h]; linarith
      · have hm := Finset.le_sup' (fun i : Fin 4 ↦ (fig2CuboidMat *ᵥ ρ) i - fig2CuboidVec i)
          (Finset.mem_univ (1 : Fin 4))
        rw [abs_of_nonpos h]; linarith
    · rcases le_total 0 (ρ 1) with h | h
      · have hm := Finset.le_sup' (fun i : Fin 4 ↦ (fig2CuboidMat *ᵥ ρ) i - fig2CuboidVec i)
          (Finset.mem_univ (2 : Fin 4))
        rw [abs_of_nonneg h]; linarith
      · have hm := Finset.le_sup' (fun i : Fin 4 ↦ (fig2CuboidMat *ᵥ ρ) i - fig2CuboidVec i)
          (Finset.mem_univ (3 : Fin 4))
        rw [abs_of_nonpos h]; linarith

private lemma max_sub_eq_iff (a b c d ℓ : ℝ) :
    max (a - c) (b - d) = ℓ ↔ (a ≤ c + ℓ ∧ b ≤ d + ℓ) ∧ (a = c + ℓ ∨ b = d + ℓ) := by
  constructor
  · intro h
    refine ⟨⟨by linarith [le_max_left (a - c) (b - d)],
        by linarith [le_max_right (a - c) (b - d)]⟩, ?_⟩
    rcases max_choice (a - c) (b - d) with hm | hm
    · left; linarith
    · right; linarith
  · rintro ⟨⟨h1, h2⟩, rfl | rfl⟩ <;> simp <;> linarith

theorem fig2Cuboid_level_sets (ρ : Fin 2 → ℝ) :
    (pointPolytope2DSDF fig2CuboidMat fig2CuboidVec ρ = 1 ↔
      (|ρ 0| ≤ 5 / 2 ∧ |ρ 1| ≤ 3 / 2) ∧ (|ρ 0| = 5 / 2 ∨ |ρ 1| = 3 / 2)) ∧
    (pointPolytope2DSDF fig2CuboidMat fig2CuboidVec ρ = 0 ↔
      (|ρ 0| ≤ 3 / 2 ∧ |ρ 1| ≤ 1 / 2) ∧ (|ρ 0| = 3 / 2 ∨ |ρ 1| = 1 / 2)) ∧
    (pointPolytope2DSDF fig2CuboidMat fig2CuboidVec ρ = -(2 / 5 : ℝ) ↔
      (|ρ 0| ≤ 11 / 10 ∧ |ρ 1| ≤ 1 / 10) ∧ (|ρ 0| = 11 / 10 ∨ |ρ 1| = 1 / 10)) ∧
    pointPolytope2DSDF fig2CuboidMat fig2CuboidVec ![5 / 2, 0] = 1 ∧
    pointPolytope2DSDF fig2CuboidMat fig2CuboidVec ![3 / 2, 0] = 0 ∧
    pointPolytope2DSDF fig2CuboidMat fig2CuboidVec ![11 / 10, 0] = -(2 / 5 : ℝ) := by
  simp only [pointPolytope2DSDF_fig2Cuboid, max_sub_eq_iff]
  norm_num

end Example2D

/-! ### 3. Assumption 1, Stiemke's Theorem, Strict Feasibility, and Rank 4 -/

section RankAndFeasibility

theorem eq_zero_of_halfspaceMat_mulVec_le_zero {P : PlacedPolytope}
    (hbdd : Bornology.IsBounded P.localSet) (hh : ∀ r, 0 < P.halfspaceVec r)
    {v : Fin 3 → ℝ} (hv : ∀ r, (P.halfspaceMat *ᵥ v) r ≤ 0) : v = 0 := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Fin 3 → ℝ)
  by_contra hv0
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := (max R 0 + 1) / ‖v‖
  have ht_nn : 0 ≤ t := by positivity
  have hmem : (t • v) ∈ P.localSet := by
    rw [PlacedPolytope.mem_localSet_iff]
    intro r
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact (mul_nonpos_of_nonneg_of_nonpos ht_nn (hv r)).trans (hh r).le
  have hball : ‖t • v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  rw [norm_smul, Real.norm_of_nonneg ht_nn, div_mul_cancel₀ _ hnorm_pos.ne'] at hball
  linarith [le_max_left R 0]

theorem stiemke_of_isRegular {P : PlacedPolytope} (hP : P.IsRegular) :
    ∃ μ : Fin P.numHalfspaces → ℝ, (∀ r, 0 < μ r) ∧ P.halfspaceMatᵀ *ᵥ μ = 0 := by
  classical
  have hrec : ∀ r₀ : Fin P.numHalfspaces, ∃ ν : Fin P.numHalfspaces → ℝ,
      (∀ r, 0 ≤ ν r) ∧ 0 < ν r₀ ∧ P.halfspaceMatᵀ *ᵥ ν = 0 := by
    intro r₀
    let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ P.halfspaceMat r₀ j
    have hno : ¬ ∃ v : Fin 3 → ℝ,
        (∀ l : Fin 1, (A *ᵥ v) l < 0) ∧ (∀ r, (P.halfspaceMat *ᵥ v) r ≤ 0) := by
      rintro ⟨v, hvA, hvP⟩
      have hv0 := eq_zero_of_halfspaceMat_mulVec_le_zero hP.1 hP.2.2.2.1 hvP
      have hlt := hvA 0
      rw [hv0, Matrix.mulVec_zero, Pi.zero_apply] at hlt
      exact lt_irrefl 0 hlt
    obtain ⟨lam, μ, hlam_nn, hlam_ne, hμ_nn, hsum⟩ :=
      LinearProgramming.exists_dual_of_not_exists_lt_zero_and_le_zero hno
    have hlam0 : 0 < lam 0 := by
      refine lt_of_le_of_ne (hlam_nn 0) fun h0 ↦ hlam_ne ?_
      ext i; fin_cases i; exact h0.symm
    let e : Fin P.numHalfspaces → ℝ := Pi.single (M := fun _ ↦ ℝ) r₀ (lam 0)
    refine ⟨e + μ, fun r ↦ ?_, ?_, ?_⟩
    · have hp : 0 ≤ e r := by
        dsimp [e]; rw [Pi.single_apply]; split_ifs with h <;> [exact hlam0.le; exact le_rfl]
      exact add_nonneg hp (hμ_nn r)
    · have hp : e r₀ = lam 0 := Pi.single_eq_same (M := fun _ ↦ ℝ) r₀ (lam 0)
      change e r₀ + μ r₀ > 0
      linarith [hμ_nn r₀]
    · have hsingle : P.halfspaceMatᵀ *ᵥ e = Aᵀ *ᵥ lam := by
        ext j
        simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_one]
        rw [Finset.sum_eq_single r₀]
        · rw [show e r₀ = lam 0 from Pi.single_eq_same (M := fun _ ↦ ℝ) r₀ (lam 0), mul_comm]
        · intro r _ hr; rw [show e r = 0 from Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hr _, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
      rw [Matrix.mulVec_add, hsingle, hsum]
  choose ν hν_nn hν_pos hν_eq using hrec
  refine ⟨∑ r₀ : Fin P.numHalfspaces, ν r₀, fun r ↦ ?_, ?_⟩
  · have hsum_ge : ν r r ≤ ∑ r₀ : Fin P.numHalfspaces, ν r₀ r :=
      Finset.single_le_sum (fun r₀ _ ↦ hν_nn r₀ r) (Finset.mem_univ r)
    simpa only [Finset.sum_apply] using lt_of_lt_of_le (hν_pos r) hsum_ge
  · rw [Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun r₀ _ ↦ hν_eq r₀

private lemma polytopeLPBlock_transpose_mulVec_castSucc (P : PlacedPolytope) (wPose : Pose)
    (μ : Fin P.numHalfspaces → ℝ) (k : Fin 3) :
    ((polytopeLPBlock P wPose)ᵀ *ᵥ μ) k.castSucc =
      (quatRot wPose.2 *ᵥ (P.halfspaceMatᵀ *ᵥ μ)) k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, polytopeLPBlock_apply_castSucc,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private lemma polytopeLPBlock_transpose_mulVec_last (P : PlacedPolytope) (wPose : Pose)
    (μ : Fin P.numHalfspaces → ℝ) :
    ((polytopeLPBlock P wPose)ᵀ *ᵥ μ) 3 = -∑ r : Fin P.numHalfspaces, μ r := by
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, polytopeLPBlock_apply_last]

theorem exists_strictDualFeasible_pairLP {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) :
    ∃ lam₀ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ,
      (∀ i, 0 < lam₀ i) ∧ ∀ q : Pose, pairObjCost + (pairLPMatrix P₁ P₂ q)ᵀ *ᵥ lam₀ = 0 := by
  obtain ⟨μ₁, hμ₁_pos, hμ₁_eq⟩ := stiemke_of_isRegular hP₁
  obtain ⟨μ₂, hμ₂_pos, hμ₂_eq⟩ := stiemke_of_isRegular hP₂
  have hn₁ := PlacedPolytope.numHalfspaces_pos_of_bounded hP₁.1
  have hn₂ := PlacedPolytope.numHalfspaces_pos_of_bounded hP₂.1
  let S₁ : ℝ := ∑ r, μ₁ r
  let S₂ : ℝ := ∑ r, μ₂ r
  have hS₁ : 0 < S₁ := Finset.sum_pos (fun r _ ↦ hμ₁_pos r) ⟨⟨0, hn₁⟩, Finset.mem_univ _⟩
  have hS₂ : 0 < S₂ := Finset.sum_pos (fun r _ ↦ hμ₂_pos r) ⟨⟨0, hn₂⟩, Finset.mem_univ _⟩
  let lam₀ := Sum.elim (fun r ↦ μ₁ r / S₁) (fun r ↦ μ₂ r / S₂)
  refine ⟨lam₀, ?_, fun q ↦ ?_⟩
  · rintro (r₁ | r₂) <;> [exact div_pos (hμ₁_pos r₁) hS₁; exact div_pos (hμ₂_pos r₂) hS₂]
  · rw [pairLPMatrix_def, LinearProgramming.fromRows_transpose_mulVec]
    have hsum₁ : ∑ r, μ₁ r / S₁ = 1 := by rw [← Finset.sum_div]; exact div_self hS₁.ne'
    have hsum₂ : ∑ r, μ₂ r / S₂ = 1 := by rw [← Finset.sum_div]; exact div_self hS₂.ne'
    have hk₁ : P₁.halfspaceMatᵀ *ᵥ (fun r ↦ μ₁ r / S₁) = 0 := by
      have hsc : (fun r ↦ μ₁ r / S₁) = (1 / S₁) • μ₁ := by ext r; simp [div_eq_mul_inv, mul_comm]
      rw [hsc, Matrix.mulVec_smul, hμ₁_eq, smul_zero]
    have hk₂ : P₂.halfspaceMatᵀ *ᵥ (fun r ↦ μ₂ r / S₂) = 0 := by
      have hsc : (fun r ↦ μ₂ r / S₂) = (1 / S₂) • μ₂ := by ext r; simp [div_eq_mul_inv, mul_comm]
      rw [hsc, Matrix.mulVec_smul, hμ₂_eq, smul_zero]
    have hcast : ∀ k : Fin 3,
        (pairObjCost + ((polytopeLPBlock P₁ (P₁.actuatedWorldPose q))ᵀ *ᵥ (fun r ↦ μ₁ r / S₁) +
          (polytopeLPBlock P₂ P₂.offset)ᵀ *ᵥ (fun r ↦ μ₂ r / S₂))) k.castSucc = 0 := fun k ↦ by
      rw [Pi.add_apply, Pi.add_apply, polytopeLPBlock_transpose_mulVec_castSucc,
        polytopeLPBlock_transpose_mulVec_castSucc, hk₁, hk₂, Matrix.mulVec_zero,
        Matrix.mulVec_zero, Pi.zero_apply, zero_add, add_zero]
      fin_cases k <;> simp only [pairObjCost_apply] <;> norm_num
    ext j
    match j with
    | 0 => exact hcast 0
    | 1 => exact hcast 1
    | 2 => exact hcast 2
    | 3 =>
      rw [Pi.add_apply, Pi.add_apply, polytopeLPBlock_transpose_mulVec_last,
        polytopeLPBlock_transpose_mulVec_last, hsum₁, hsum₂, pairObjCost_apply]
      norm_num

theorem exists_strictPrimalFeasible_pairLP (P₁ P₂ : PlacedPolytope) (q : Pose) :
    ∃ z₀ : Fin 4 → ℝ,
      z₀ ∈ LinearProgramming.IneqPrimalStrictSet (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q) ∧
        ∀ i, 1 ≤ pairLPRHS P₁ P₂ q i - (pairLPMatrix P₁ P₂ q *ᵥ z₀) i := by
  let α₀ : ℝ := 1 + ∑ r, |pairLPRHS P₁ P₂ q r|
  let z₀ : Fin 4 → ℝ := Fin.snoc (0 : Fin 3 → ℝ) α₀
  have h0 : (fun k : Fin 3 ↦ z₀ k.castSucc) = 0 := funext fun k ↦ by simp [z₀]
  have h3 : z₀ 3 = α₀ := by simp [z₀, Fin.snoc]
  have hmul : ∀ i, (pairLPMatrix P₁ P₂ q *ᵥ z₀) i = -α₀ := by
    rintro (r₁ | r₂)
    · rw [pairLPMatrix_mulVec_inl, polytopeLPBlock_mulVec, Pi.sub_apply, h0, Matrix.mulVec_zero,
        Pi.zero_apply, h3, zero_sub]
    · rw [pairLPMatrix_mulVec_inr, polytopeLPBlock_mulVec, Pi.sub_apply, h0, Matrix.mulVec_zero,
        Pi.zero_apply, h3, zero_sub]
  have hgap : ∀ i, 1 ≤ pairLPRHS P₁ P₂ q i - (pairLPMatrix P₁ P₂ q *ᵥ z₀) i := by
    intro i
    rw [hmul i]
    have hle : |pairLPRHS P₁ P₂ q i| ≤ ∑ r, |pairLPRHS P₁ P₂ q r| :=
      Finset.single_le_sum (fun r _ ↦ abs_nonneg (pairLPRHS P₁ P₂ q r)) (Finset.mem_univ i)
    linarith [neg_abs_le (pairLPRHS P₁ P₂ q i)]
  exact ⟨z₀, fun i ↦ by linarith [hgap i], hgap⟩

theorem polytopeLPBlock_mulVec_injective {P : PlacedPolytope} (hP : P.IsRegular) :
    Function.Injective (polytopeLPBlock P P.offset *ᵥ ·) := by
  intro z₁ z₂ hz12
  dsimp only at hz12
  let z : Fin 4 → ℝ := z₁ - z₂
  have hz : polytopeLPBlock P P.offset *ᵥ z = 0 := by rw [Matrix.mulVec_sub, hz12, sub_self]
  obtain ⟨μ, hμ_pos, hμ_eq⟩ := stiemke_of_isRegular hP
  have hn := PlacedPolytope.numHalfspaces_pos_of_bounded hP.1
  let p : Fin 3 → ℝ := fun k ↦ z k.castSucc
  let α : ℝ := z 3
  have hrow : P.halfspaceMat *ᵥ ((quatRot P.offset.2)ᵀ *ᵥ p) = fun _ ↦ α := by
    ext r
    have hr := congr_fun hz r
    rw [polytopeLPBlock_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec, Pi.zero_apply] at hr
    exact sub_eq_zero.mp hr
  have hdot : (∑ r, μ r) * α = 0 := by
    have h1 : μ ⬝ᵥ (P.halfspaceMat *ᵥ ((quatRot P.offset.2)ᵀ *ᵥ p)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hμ_eq, zero_dotProduct]
    rw [hrow] at h1
    simpa [dotProduct, Finset.sum_mul] using h1
  have hsum_pos : 0 < ∑ r, μ r :=
    Finset.sum_pos (fun r _ ↦ hμ_pos r) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hα : α = 0 := (mul_eq_zero.mp hdot).resolve_left hsum_pos.ne'
  have hv : (quatRot P.offset.2)ᵀ *ᵥ p = 0 :=
    eq_zero_of_halfspaceMat_mulVec_le_zero hP.1 hP.2.2.2.1 fun r ↦ by rw [hrow, hα]
  have hp : p = 0 := by
    calc p = (quatRot P.offset.2 * (quatRot P.offset.2)ᵀ) *ᵥ p := by
          rw [quatRot_mul_transpose_self_of_isUnitQuat hP.2.2.2.2, Matrix.one_mulVec]
      _ = quatRot P.offset.2 *ᵥ ((quatRot P.offset.2)ᵀ *ᵥ p) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hv, Matrix.mulVec_zero]
  have hz0 : z = 0 := by
    rw [← snoc_primal z]; change (Fin.snoc p α : Fin 4 → ℝ) = 0; rw [hp, hα]
    ext i; fin_cases i <;> rfl
  exact sub_eq_zero.mp hz0

theorem pairLPMatrix_mulVec_injective {P₁ P₂ : PlacedPolytope}
    (hP₂ : P₂.IsRegular) (q : Pose) :
    Function.Injective (pairLPMatrix P₁ P₂ q *ᵥ ·) := by
  intro z₁ z₂ hz
  apply polytopeLPBlock_mulVec_injective hP₂
  ext r₂
  exact congr_fun hz (Sum.inr r₂)

theorem pairLPMatrix_rank_eq_four {P₁ P₂ : PlacedPolytope}
    (hP₂ : P₂.IsRegular) (q : Pose) :
    (pairLPMatrix P₁ P₂ q).rank = 4 := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (pairLPMatrix_mulVec_injective hP₂ q),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem pairLP_exists_optimal {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) (q : Pose) :
    ∃ zStar lamStar,
      LinearProgramming.IsUnrestrictedIneqPrimalOptimal
        (-pairLPMatrix P₁ P₂ q) (-pairLPRHS P₁ P₂ q) pairObjCost zStar ∧
      LinearProgramming.IsUnrestrictedIneqDualOptimal
        (-pairLPMatrix P₁ P₂ q) (-pairLPRHS P₁ P₂ q) pairObjCost lamStar ∧
      pairObjCost ⬝ᵥ zStar = (-pairLPRHS P₁ P₂ q) ⬝ᵥ lamStar := by
  obtain ⟨z₀, hz₀, -⟩ := exists_strictPrimalFeasible_pairLP P₁ P₂ q
  obtain ⟨lam₀, hlam₀_pos, hlam₀_st⟩ := exists_strictDualFeasible_pairLP hP₁ hP₂
  exact LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_strictFeas
    ⟨z₀, hz₀⟩ ⟨lam₀, hlam₀_pos, hlam₀_st q⟩

theorem exactSDF_eq_dotProduct_of_isOptimal {P₁ P₂ : PlacedPolytope} {q : Pose} {zStar : Fin 4 → ℝ}
    (hzStar : LinearProgramming.IsUnrestrictedIneqPrimalOptimal
      (-pairLPMatrix P₁ P₂ q) (-pairLPRHS P₁ P₂ q) pairObjCost zStar) :
    exactSDF P₁ P₂ q = pairObjCost ⬝ᵥ zStar := by
  rw [exactSDF_def, hzStar.dotProduct_eq_sInf]
  congr 2
  ext z
  simp only [Set.mem_ofPred_eq, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
    Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]

theorem exactSDF_nonpos_iff_worldSet_inter_nonempty {P₁ P₂ : PlacedPolytope} {q : Pose}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) (hq : IsUnitQuat q.2) :
    exactSDF P₁ P₂ q ≤ 0 ↔ (P₁.actuatedWorldSet q ∩ P₂.envWorldSet).Nonempty := by
  obtain ⟨zStar, _, hzStar, _, _⟩ := pairLP_exists_optimal hP₁ hP₂ q
  rw [← pairLP_feasible_nonpos_iff_worldSet_inter_nonempty hP₁.2.2.2.2 hP₂.2.2.2.2 hq,
    exactSDF_eq_dotProduct_of_isOptimal hzStar]
  constructor
  · intro hle
    refine ⟨zStar, fun r ↦ ?_, by linarith [pairObjCost_dotProduct zStar]⟩
    simpa [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hzStar.1 r
  · rintro ⟨z, hz, hα⟩
    have hz_feas : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (-pairLPMatrix P₁ P₂ q) (-pairLPRHS P₁ P₂ q) z := fun r ↦ by
      simpa [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hz r
    have h2 : pairObjCost ⬝ᵥ z ≤ 0 := by rw [pairObjCost_dotProduct]; linarith
    exact (hzStar.le_dotProduct hz_feas).trans h2

end RankAndFeasibility

/-! ### 4. Proposition 1: Smoothness, Upper Bound, Convergence, and Inclusion -/

section Proposition1

theorem contDiff_pairPrimalDualCentral {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ)
    {k : ℕ∞ω} (hk : 1 ≤ k) :
    ContDiff ℝ k (fun q : Fin 7 → ℝ ↦
      (pairPrimalCentral P₁ P₂ τ (poseEquiv.symm q),
        pairDualCentral P₁ P₂ τ (poseEquiv.symm q))) := by
  rw [← contDiffOn_univ]
  obtain ⟨lam₀, hlam₀_pos, hlam₀_st⟩ := exists_strictDualFeasible_pairLP hP₁ hP₂
  exact LinearProgramming.contDiffOn_centralPath isOpen_univ hk pairObjCost
    (fun r c ↦ (contDiff_pairLPMatrix P₁ P₂ r c).contDiffOn)
    (fun r ↦ (contDiff_pairLPRHS P₁ P₂ r).contDiffOn)
    (fun q _ ↦ pairLPMatrix_mulVec_injective hP₂ (poseEquiv.symm q))
    (fun q _ ↦ ⟨(exists_strictPrimalFeasible_pairLP P₁ P₂ (poseEquiv.symm q)).choose,
      (exists_strictPrimalFeasible_pairLP P₁ P₂ (poseEquiv.symm q)).choose_spec.1⟩)
    (fun q _ ↦ ⟨lam₀, hlam₀_pos, hlam₀_st (poseEquiv.symm q)⟩) hτ

theorem contDiff_smoothSDF {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ ⊤ (fun q : Fin 7 → ℝ ↦ smoothSDF P₁ P₂ τ (poseEquiv.symm q)) := by
  have hpr : ContDiff ℝ ⊤ (fun q : Fin 7 → ℝ ↦ pairPrimalCentral P₁ P₂ τ (poseEquiv.symm q)) :=
    contDiff_fst.comp (contDiff_pairPrimalDualCentral hP₁ hP₂ hτ le_top)
  have h3 : ContDiff ℝ ⊤ (fun q : Fin 7 → ℝ ↦ pairPrimalCentral P₁ P₂ τ (poseEquiv.symm q) 3) :=
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3).comp hpr
  simpa only [smoothSDF_eq_two_mul] using contDiff_const.mul h3

theorem exactSDF_le_smoothSDF {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Pose) :
    exactSDF P₁ P₂ q ≤ smoothSDF P₁ P₂ τ q := by
  obtain ⟨zStar, _, hzStar, _, _⟩ := pairLP_exists_optimal hP₁ hP₂ q
  obtain ⟨z₀, hz₀, -⟩ := exists_strictPrimalFeasible_pairLP P₁ P₂ q
  obtain ⟨lam₀, hlam₀_pos, hlam₀_st⟩ := exists_strictDualFeasible_pairLP hP₁ hP₂
  rw [exactSDF_eq_dotProduct_of_isOptimal hzStar, smoothSDF_def, pairPrimalCentral_def]
  exact LinearProgramming.optVal_le_dotProduct_centralPathPrimal
    (pairLPMatrix_mulVec_injective hP₂ q) ⟨z₀, hz₀⟩ ⟨lam₀, hlam₀_pos, hlam₀_st q⟩ hτ hzStar

theorem tendsto_smoothSDF {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) (q : Pose) :
    Tendsto (fun τ ↦ smoothSDF P₁ P₂ τ q) (𝓝[>] 0) (𝓝 (exactSDF P₁ P₂ q)) := by
  obtain ⟨zStar, _, hzStar, _, _⟩ := pairLP_exists_optimal hP₁ hP₂ q
  obtain ⟨z₀, hz₀, -⟩ := exists_strictPrimalFeasible_pairLP P₁ P₂ q
  obtain ⟨lam₀, hlam₀_pos, hlam₀_st⟩ := exists_strictDualFeasible_pairLP hP₁ hP₂
  rw [exactSDF_eq_dotProduct_of_isOptimal hzStar]
  simp_rw [smoothSDF_def, pairPrimalCentral_def]
  exact LinearProgramming.tendsto_dotProduct_centralPathPrimal
    (pairLPMatrix_mulVec_injective hP₂ q) ⟨z₀, hz₀⟩ ⟨lam₀, hlam₀_pos, hlam₀_st q⟩ hzStar

theorem exactSDF_nonneg_subset_smoothSDF_nonneg {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) :
    {q : Pose | 0 ≤ exactSDF P₁ P₂ q} ⊆ {q : Pose | 0 ≤ smoothSDF P₁ P₂ τ q} :=
  fun _ hq ↦ le_trans hq (exactSDF_le_smoothSDF hP₁ hP₂ hτ _)

end Proposition1

end Papers.arxiv_2601_22849
