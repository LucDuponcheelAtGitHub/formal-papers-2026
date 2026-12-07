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

public import Papers.arxiv_2607_25049.WrenchSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Concrete Hard-Finger Grasp Witnesses and Counterexamples

This module constructs concrete `HardFingerGrasp` instances verifying force-closure margins,
friction sensitivity, convexity/piecewise-linearity failure, and CVaR-gradient atom
counterexamples for `Papers.arxiv_2607_25049`.

## Main declarations

* `cubeGrasp6`, `cubeKinematics`, `cubeKinematics_realizes_cubeGrasp6`,
  `isForceClosed_cubeGrasp6`: 6-contact antipodal cube grasp failing closure at $\mu = 0$ and
  force-closed for all $\mu > 0$.
* `tiltedGrasp4`, `not_isForceClosed_tiltedGrasp4_of_lt`, `isForceClosed_tiltedGrasp4_of_gt`:
  4-contact tilted grasp with exact critical friction $\mu^* = 1 / \sqrt{3}$.
* `twoContactSegmentGrasp`, `diam_gwsBody_twoContactSegmentGrasp_zero`,
  `gwsBody_twoContactSegmentGrasp_one_ne`: counterexample to naive diameter linearity and
  Minkowski-affinity of the GWS.
* `nonlinearMarginGrasp`, `ferrariCannyMargin_nonlinearMarginGrasp`,
  `nonlinearMarginGrasp_strict_concave`, `nonlinearMarginGrasp_not_affineOn`: witness showing
  $\mu \mapsto \varepsilon(g, \mu)$ can be strictly concave and nowhere affine on $[0, 1/2]$.
* `elbowGrasp`, `ferrariCannyMargin_elbowGrasp_le`, `ferrariCannyMargin_elbowGrasp_one_gt`:
  witness exhibiting a flat plateau on $[0, 1/3]$ followed by a strict increase by $\mu = 1$.
* `atomCounterexampleGrasp`, `ferrariCannyMargin_atomCounterexampleGrasp_zero`,
  `ferrariCannyMargin_atomCounterexampleGrasp_one`,
  `hasDerivAt_ferrariCannyMargin_atomCounterexampleGrasp_one`: parameterized grasp family whose
  margin is $\theta$-independent at $\mu = 0$ and strictly $\theta$-sensitive at $\mu = 1$.
-/

public section

open Metric Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2607_25049

/-! ### Private vector and convex-hull helpers -/

private noncomputable def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

private lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
private lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
private lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

private lemma vec3_neg (x y z : ℝ) : -vec3 x y z = vec3 (-x) (-y) (-z) := by
  ext i; fin_cases i <;> simp [vec3_zero, vec3_one, vec3_two]

private lemma cross3_vec3 (a b c d e f : ℝ) :
    cross3 (vec3 a b c) (vec3 d e f) = vec3 (b * f - c * e) (c * d - a * f) (a * e - b * d) := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  rw [cross3_apply]
  ext i
  fin_cases i <;> dsimp <;> simp [cross_apply, vec3_zero, vec3_one, vec3_two]

private lemma orthonormal_vec3 (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℝ)
    (h1 : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 1) (h2 : b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = 1)
    (h3 : c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 = 1) (h12 : a₁ * b₁ + a₂ * b₂ + a₃ * b₃ = 0)
    (h13 : a₁ * c₁ + a₂ * c₂ + a₃ * c₃ = 0) (h23 : b₁ * c₁ + b₂ * c₂ + b₃ * c₃ = 0) :
    Orthonormal ℝ ![vec3 a₁ a₂ a₃, vec3 b₁ b₂ b₃, vec3 c₁ c₂ c₃] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      vec3_zero, vec3_one, vec3_two] <;>
    nlinarith

private noncomputable def mkFrame (px py pz tx1 tx2 tx3 ty1 ty2 ty3 nx ny nz : ℝ)
    (h1 : tx1 ^ 2 + tx2 ^ 2 + tx3 ^ 2 = 1) (h2 : ty1 ^ 2 + ty2 ^ 2 + ty3 ^ 2 = 1)
    (h3 : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1) (h12 : tx1 * ty1 + tx2 * ty2 + tx3 * ty3 = 0)
    (h13 : tx1 * nx + tx2 * ny + tx3 * nz = 0) (h23 : ty1 * nx + ty2 * ny + ty3 * nz = 0) :
    ContactFrame where
  point := vec3 px py pz
  tangentX := vec3 tx1 tx2 tx3
  tangentY := vec3 ty1 ty2 ty3
  normal := vec3 nx ny nz
  orthonormal := orthonormal_vec3 tx1 tx2 tx3 ty1 ty2 ty3 nx ny nz h1 h2 h3 h12 h13 h23

private noncomputable def vec6 (a b c d e f : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  wrenchVec (vec3 a b c, vec3 d e f)

private lemma wrenchVec_vec3 (a b c d e f : ℝ) :
    wrenchVec (vec3 a b c, vec3 d e f) = vec6 a b c d e f := rfl

private lemma vec6_0 (a b c d e f : ℝ) : vec6 a b c d e f 0 = a := by
  change wrenchVec (vec3 a b c, vec3 d e f) (Fin.castAdd 3 (0 : Fin 3)) = a
  rw [wrenchVec_apply_castAdd, vec3_zero]

private lemma vec6_1 (a b c d e f : ℝ) : vec6 a b c d e f 1 = b := by
  change wrenchVec (vec3 a b c, vec3 d e f) (Fin.castAdd 3 (1 : Fin 3)) = b
  rw [wrenchVec_apply_castAdd, vec3_one]

private lemma vec6_2 (a b c d e f : ℝ) : vec6 a b c d e f 2 = c := by
  change wrenchVec (vec3 a b c, vec3 d e f) (Fin.castAdd 3 (2 : Fin 3)) = c
  rw [wrenchVec_apply_castAdd, vec3_two]

private lemma vec6_3 (a b c d e f : ℝ) : vec6 a b c d e f 3 = d := by
  change wrenchVec (vec3 a b c, vec3 d e f) (Fin.natAdd 3 (0 : Fin 3)) = d
  rw [wrenchVec_apply_natAdd, vec3_zero]

private lemma vec6_4 (a b c d e f : ℝ) : vec6 a b c d e f 4 = e := by
  change wrenchVec (vec3 a b c, vec3 d e f) (Fin.natAdd 3 (1 : Fin 3)) = e
  rw [wrenchVec_apply_natAdd, vec3_one]

private lemma vec6_5 (a b c d e f : ℝ) : vec6 a b c d e f 5 = f := by
  change wrenchVec (vec3 a b c, vec3 d e f) (Fin.natAdd 3 (2 : Fin 3)) = f
  rw [wrenchVec_apply_natAdd, vec3_two]

private lemma vec6_add (a₁ b₁ c₁ d₁ e₁ f₁ a₂ b₂ c₂ d₂ e₂ f₂ : ℝ) :
    vec6 a₁ b₁ c₁ d₁ e₁ f₁ + vec6 a₂ b₂ c₂ d₂ e₂ f₂ =
      vec6 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) (e₁ + e₂) (f₁ + f₂) := by
  ext k; fin_cases k <;> simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]

private lemma vec6_smul (r a b c d e f : ℝ) :
    r • vec6 a b c d e f = vec6 (r * a) (r * b) (r * c) (r * d) (r * e) (r * f) := by
  ext k; fin_cases k <;> simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]

private lemma norm_sq_vec6 (a b c d e f : ℝ) :
    ‖vec6 a b c d e f‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 := by
  rw [vec6, norm_sq_wrenchVec, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, PiLp.inner_apply]
  simp [Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two]; ring

private lemma dist_zero_vec6 (a b c d e f : ℝ) :
    dist (0 : EuclideanSpace ℝ (Fin 6)) (vec6 a b c d e f) =
      Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) := by
  rw [dist_zero_left, ← Real.sqrt_sq (norm_nonneg _), norm_sq_vec6]

private lemma sum_sq_fin6_eq_norm_sq (w : EuclideanSpace ℝ (Fin 6)) :
    w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2 = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
  simp [Real.norm_eq_abs, sq_abs]

private lemma forall_mem_gwsBody_of_convex {nh : ℕ}
    {g : HardFingerGrasp nh} {μ : ℝ} {S : Set (EuclideanSpace ℝ (Fin 6))}
    (hconv : Convex ℝ S) (hvert : ∀ i j, primitiveWrench g μ (i, j) ∈ S) :
    (gwsBody g μ : Set (EuclideanSpace ℝ (Fin 6))) ⊆ S := by
  rw [gwsBody_def, ConvexBody.coe_finRangeHullBody]
  exact convexHull_min (Set.range_subset_iff.mpr fun ⟨i, j⟩ ↦ hvert i j) hconv

private lemma scale_mem_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hconv : Convex ℝ K) (h0 : (0 : E) ∈ K) {v : E} (hv : v ∈ K)
    {s r : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs : 0 < s) :
    (r / s) • v ∈ K := by
  have hcomb := hconv hv h0 (div_nonneg hr0 hs.le)
    (sub_nonneg.mpr ((div_le_one hs).mpr hrs)) (by ring)
  simpa only [smul_zero, add_zero] using hcomb

private lemma scale_single_mem {K : ConvexBody (EuclideanSpace ℝ (Fin 6))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 6)) ∈ K) {k : Fin 6} {s r : ℝ}
    (hv : s • EuclideanSpace.single k (1 : ℝ) ∈ K)
    (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs : 0 < s) :
    r • EuclideanSpace.single k (1 : ℝ) ∈ K := by
  have h := scale_mem_of_convex K.convex h0 hv hr0 hrs hs
  simpa [smul_smul, div_mul_cancel₀ _ hs.ne'] using h

private lemma scale_neg_single_mem {K : ConvexBody (EuclideanSpace ℝ (Fin 6))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 6)) ∈ K) {k : Fin 6} {s r : ℝ}
    (hv : -(s • EuclideanSpace.single k (1 : ℝ)) ∈ K)
    (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs : 0 < s) :
    -(r • EuclideanSpace.single k (1 : ℝ)) ∈ K := by
  have h := scale_mem_of_convex K.convex h0 hv hr0 hrs hs
  simpa [smul_neg, smul_smul, div_mul_cancel₀ _ hs.ne'] using h

private lemma closedBall_subset_of_axes_mem (K : ConvexBody (EuclideanSpace ℝ (Fin 6))) {r : ℝ}
    (hr : 0 < r) (h0 : (0 : EuclideanSpace ℝ (Fin 6)) ∈ K)
    (hpos : ∀ k : Fin 6, r • EuclideanSpace.single k (1 : ℝ) ∈ K)
    (hneg : ∀ k : Fin 6, -(r • EuclideanSpace.single k (1 : ℝ)) ∈ K) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) (r / 6) ⊆
      (K : Set (EuclideanSpace ℝ (Fin 6))) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hnorm_sq : ‖x‖ ^ 2 ≤ (r / 6) ^ 2 := by nlinarith [norm_nonneg x]
  have hcoord : ∀ k : Fin 6, |x k| ≤ r / 6 := fun k ↦ by
    have hk_sq : x k ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sum_sq_fin6_eq_norm_sq x]
      fin_cases k <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      (by rw [sq_abs]; exact hk_sq.trans hnorm_sq)
  let t : Finset (Option (Fin 6)) := insert none (Finset.univ.image some)
  let w : Option (Fin 6) → ℝ := fun
    | none => 1 - ∑ k : Fin 6, |x k| / r
    | some k => |x k| / r
  let v : Option (Fin 6) → EuclideanSpace ℝ (Fin 6) := fun
    | none => 0
    | some k =>
      if 0 ≤ x k then r • EuclideanSpace.single k (1 : ℝ)
      else -(r • EuclideanSpace.single k (1 : ℝ))
  have hsum_le : ∑ k : Fin 6, |x k| / r ≤ 1 := by
    calc ∑ k : Fin 6, |x k| / r
        ≤ ∑ _ : Fin 6, (r / 6) / r :=
          Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right (hcoord k) hr.le
      _ = 6 * ((r / 6) / r) := by simp
      _ = 1 := by field_simp [hr.ne']
  have hw_nn : ∀ a ∈ t, 0 ≤ w a := by
    intro a _; cases a with
    | none => exact sub_nonneg.mpr hsum_le
    | some k => exact div_nonneg (abs_nonneg _) hr.le
  have hw_sum : ∑ a ∈ t, w a = 1 := by
    rw [Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; simpa using h)]
    simp only [w]; ring
  have hv_mem : ∀ a ∈ t, v a ∈ (K : Set (EuclideanSpace ℝ (Fin 6))) := by
    intro a _; cases a with
    | none => exact h0
    | some k => dsimp [v]; split_ifs <;> [exact hpos k; exact hneg k]
  have hcomb := K.convex.sum_mem hw_nn hw_sum hv_mem
  have hx_eq : ∑ a ∈ t, w a • v a = x := by
    rw [Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; simpa using h)]
    simp only [w, v, smul_zero, zero_add]
    have hterm : ∀ k : Fin 6,
        (|x k| / r) • (if 0 ≤ x k then r • EuclideanSpace.single k (1 : ℝ)
          else -(r • EuclideanSpace.single k (1 : ℝ))) =
          x k • EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
      split_ifs with hk
      · rw [abs_of_nonneg hk, smul_smul, div_mul_cancel₀ _ hr.ne']
      · push Not at hk
        rw [abs_of_neg hk, smul_neg, smul_smul, div_mul_cancel₀ _ hr.ne', neg_smul, neg_neg]
    simp_rw [hterm]
    ext j
    simp [Pi.single_apply]
  rwa [hx_eq] at hcomb

private lemma isForceClosed_of_axes_mem {nh : ℕ}
    (g : HardFingerGrasp nh) (μ : ℝ) {r : ℝ} (hr : 0 < r)
    (h0 : (0 : EuclideanSpace ℝ (Fin 6)) ∈ gwsBody g μ)
    (hpos : ∀ k : Fin 6, r • EuclideanSpace.single k (1 : ℝ) ∈ gwsBody g μ)
    (hneg : ∀ k : Fin 6, -(r • EuclideanSpace.single k (1 : ℝ)) ∈ gwsBody g μ) :
    IsForceClosed g μ := by
  rw [← ferrariCannyMargin_pos_iff_isForceClosed, ferrariCannyMargin_def]
  refine lt_of_lt_of_le (by positivity : 0 < r / 6) ?_
  rw [← ConvexBody.closedBall_subset_iff_le_inscribedRadiusAt (by positivity)]
  exact closedBall_subset_of_axes_mem (gwsBody g μ) hr h0 hpos hneg

/-! ### 1. Six-contact cube grasp and forward kinematics -/

private noncomputable def cubeContacts : Fin 6 → ContactFrame
  | 0 => mkFrame 1 0 0 0 0 1 0 1 0 (-1) 0 0 (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)
  | 1 => mkFrame (-1) 0 0 0 1 0 0 0 1 1 0 0 (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)
  | 2 => mkFrame 0 1 0 1 0 0 0 0 1 0 (-1) 0 (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)
  | 3 => mkFrame 0 (-1) 0 0 0 1 1 0 0 0 1 0 (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)
  | 4 => mkFrame 0 0 1 0 1 0 1 0 0 0 0 (-1) (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)
  | 5 => mkFrame 0 0 (-1) 1 0 0 0 1 0 0 0 1 (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)

/-- Six-contact antipodal grasp on the faces of the unit cube, with inward normals $\mp e_k$ and
four coordinate tangent generators per contact. -/
noncomputable def cubeGrasp6 : HardFingerGrasp 1 where
  nc := 6
  nc_pos := by decide
  ns := 4
  ns_pos := by decide
  contacts := cubeContacts
  handConfig := 0
  objectPose := SE3Pose.id
  com := 0
  unitTangent i j := match j with
    | 0 => (cubeContacts i).tangentX
    | 1 => -(cubeContacts i).tangentX
    | 2 => (cubeContacts i).tangentY
    | 3 => -(cubeContacts i).tangentY
  unitTangent_mem_span i j := by
    fin_cases j
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact Submodule.neg_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  norm_unitTangent i j := by
    fin_cases j <;> simp [(cubeContacts i).norm_tangentX, (cubeContacts i).norm_tangentY]
  opp _ j := ![1, 0, 3, 2] j
  unitTangent_opp i j := by fin_cases j <;> simp

/-- Rigid forward kinematics mapping a pose $X \in SE(3)$ to the transformed six cube contact
frames. -/
noncomputable def cubeKinematics : HandKinematics 1 6 where
  fk _ X := ⟨6, fun i ↦
    { point := X.act (cubeContacts i).point
      tangentX := X.rotVec (cubeContacts i).tangentX
      tangentY := X.rotVec (cubeContacts i).tangentY
      normal := X.rotVec (cubeContacts i).normal
      orthonormal := by
        rw [orthonormal_iff_ite]
        intro a b
        have h10 : inner ℝ (cubeContacts i).tangentY (cubeContacts i).tangentX = 0 := by
          rw [real_inner_comm, (cubeContacts i).inner_tangentX_tangentY]
        have h20 : inner ℝ (cubeContacts i).normal (cubeContacts i).tangentX = 0 := by
          rw [real_inner_comm, (cubeContacts i).inner_tangentX_normal]
        have h21 : inner ℝ (cubeContacts i).normal (cubeContacts i).tangentY = 0 := by
          rw [real_inner_comm, (cubeContacts i).inner_tangentY_normal]
        fin_cases a <;> fin_cases b <;> simp [h10, h20, h21] }⟩
  card_le _ _ := le_rfl

/-- `cubeKinematics` realizes `cubeGrasp6` at `handConfig := 0` and `objectPose := SE3Pose.id`. -/
theorem cubeKinematics_realizes_cubeGrasp6 : cubeKinematics.Realizes cubeGrasp6 := by
  rw [HandKinematics.realizes_iff]
  refine ⟨le_rfl, rfl, fun i ↦ ?_⟩
  apply ContactFrame.ext
  · simp [cubeKinematics, cubeGrasp6]; rfl
  · simp [cubeKinematics, cubeGrasp6, SE3Pose.rotVec_def, SE3Pose.id_def]; rfl
  · simp [cubeKinematics, cubeGrasp6, SE3Pose.rotVec_def, SE3Pose.id_def]; rfl
  · simp [cubeKinematics, cubeGrasp6, SE3Pose.rotVec_def, SE3Pose.id_def]; rfl

private lemma cubeGrasp6_normalWrench (i : Fin 6) (j : Fin 4) :
    normalWrench cubeGrasp6 (i, j) = match i with
      | 0 => vec6 (-1) 0 0 0 0 0
      | 1 => vec6 1 0 0 0 0 0
      | 2 => vec6 0 (-1) 0 0 0 0
      | 3 => vec6 0 1 0 0 0 0
      | 4 => vec6 0 0 (-1) 0 0 0
      | 5 => vec6 0 0 1 0 0 0 := by
  rw [normalWrench_def]
  fin_cases i <;> dsimp <;>
    simp only [cubeGrasp6, cubeContacts, mkFrame, sub_zero, cross3_vec3, wrenchVec_vec3] <;>
    (congr 1 <;> ring)

private lemma cubeGrasp6_tangentialWrench (i : Fin 6) (j : Fin 4) :
    tangentialWrench cubeGrasp6 (i, j) = match i, j with
      | 0, 0 => vec6 0 0 1 0 (-1) 0
      | 0, 1 => vec6 0 0 (-1) 0 1 0
      | 0, 2 => vec6 0 1 0 0 0 1
      | 0, 3 => vec6 0 (-1) 0 0 0 (-1)
      | 1, 0 => vec6 0 1 0 0 0 (-1)
      | 1, 1 => vec6 0 (-1) 0 0 0 1
      | 1, 2 => vec6 0 0 1 0 1 0
      | 1, 3 => vec6 0 0 (-1) 0 (-1) 0
      | 2, 0 => vec6 1 0 0 0 0 (-1)
      | 2, 1 => vec6 (-1) 0 0 0 0 1
      | 2, 2 => vec6 0 0 1 1 0 0
      | 2, 3 => vec6 0 0 (-1) (-1) 0 0
      | 3, 0 => vec6 0 0 1 (-1) 0 0
      | 3, 1 => vec6 0 0 (-1) 1 0 0
      | 3, 2 => vec6 1 0 0 0 0 1
      | 3, 3 => vec6 (-1) 0 0 0 0 (-1)
      | 4, 0 => vec6 0 1 0 (-1) 0 0
      | 4, 1 => vec6 0 (-1) 0 1 0 0
      | 4, 2 => vec6 1 0 0 0 1 0
      | 4, 3 => vec6 (-1) 0 0 0 (-1) 0
      | 5, 0 => vec6 1 0 0 0 (-1) 0
      | 5, 1 => vec6 (-1) 0 0 0 1 0
      | 5, 2 => vec6 0 1 0 1 0 0
      | 5, 3 => vec6 0 (-1) 0 (-1) 0 0 := by
  rw [tangentialWrench_def]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [cubeGrasp6, cubeContacts, mkFrame, sub_zero, vec3_neg, cross3_vec3,
      wrenchVec_vec3] <;>
    (congr 1 <;> norm_num)

private lemma cubeGrasp6_midpoint_mem {μ : ℝ} (i₁ : Fin 6) (j₁ : Fin 4)
    (i₂ : Fin 6) (j₂ : Fin 4) {w : EuclideanSpace ℝ (Fin 6)}
    (hw : (1 / 2 : ℝ) • primitiveWrench cubeGrasp6 μ (i₁, j₁) +
      (1 / 2 : ℝ) • primitiveWrench cubeGrasp6 μ (i₂, j₂) = w) :
    w ∈ gwsBody cubeGrasp6 μ := by
  rw [← hw, gwsBody_def]
  exact (ConvexBody.finRangeHullBody _).convex
    (ConvexBody.apply_mem_finRangeHullBody _ (i₁, j₁))
    (ConvexBody.apply_mem_finRangeHullBody _ (i₂, j₂))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-- At zero friction, every wrench in `gwsBody cubeGrasp6 0` has zero torque, so `cubeGrasp6` is
not force-closed. -/
theorem not_isForceClosed_cubeGrasp6_zero : ¬ IsForceClosed cubeGrasp6 0 := by
  intro hfc
  rw [isForceClosed_iff] at hfc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hfc
  have hsub : (gwsBody cubeGrasp6 0 : Set (EuclideanSpace ℝ (Fin 6))) ⊆ {w | w 3 = 0} := by
    refine forall_mem_gwsBody_of_convex ?_ fun (i : Fin 6) (j : Fin 4) ↦ ?_
    · intro x hx y hy a b _ _ _
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      rw [hx, hy]; ring
    · rw [primitiveWrench_eq_add_smul, zero_smul, add_zero, cubeGrasp6_normalWrench]
      fin_cases i <;> simp [vec6_3]
  have hz_mem : (r / 2) • EuclideanSpace.single (3 : Fin 6) (1 : ℝ) ∈
      (gwsBody cubeGrasp6 0 : Set (EuclideanSpace ℝ (Fin 6))) := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnorm1 : ‖EuclideanSpace.single (3 : Fin 6) (1 : ℝ)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← sum_sq_fin6_eq_norm_sq]
      simp
    rw [hnorm1, mul_one]; linarith
  have hz3 := hsub hz_mem
  have hs3 : (EuclideanSpace.single (3 : Fin 6) (1 : ℝ)) 3 = 1 := by simp
  simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, hs3, mul_one] at hz3
  linarith

/-- At zero friction, `ferrariCannyMargin cubeGrasp6 0 = 0`. -/
theorem ferrariCannyMargin_cubeGrasp6_zero : ferrariCannyMargin cubeGrasp6 0 = 0 := by
  apply le_antisymm
  · exact (ferrariCannyMargin_nonpos_iff_not_isForceClosed cubeGrasp6 0).mpr
      not_isForceClosed_cubeGrasp6_zero
  · rw [ferrariCannyMargin_nonneg_iff_zero_mem]
    refine cubeGrasp6_midpoint_mem 0 0 1 0 ?_
    simp only [primitiveWrench_eq_add_smul, zero_smul, add_zero, cubeGrasp6_normalWrench,
      vec6_smul, vec6_add]
    ext k; fin_cases k <;> simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]

/-- For every strictly positive friction coefficient `μ > 0`, `cubeGrasp6` is force-closed. -/
theorem isForceClosed_cubeGrasp6 {μ : ℝ} (hμ : 0 < μ) : IsForceClosed cubeGrasp6 μ := by
  have he : ∀ k : Fin 3,
      (1 : ℝ) • EuclideanSpace.single (k.castAdd 3) (1 : ℝ) ∈ gwsBody cubeGrasp6 μ ∧
        -((1 : ℝ) • EuclideanSpace.single (k.castAdd 3) (1 : ℝ)) ∈ gwsBody cubeGrasp6 μ :=
    fun k ↦ by
      have hs_pos : (1 : ℝ) • EuclideanSpace.single (k.castAdd 3) (1 : ℝ) = match k with
          | 0 => vec6 1 0 0 0 0 0
          | 1 => vec6 0 1 0 0 0 0
          | 2 => vec6 0 0 1 0 0 0 := by
        fin_cases k <;> ext m <;> fin_cases m <;>
          simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
      have hs_neg : -((1 : ℝ) • EuclideanSpace.single (k.castAdd 3) (1 : ℝ)) = match k with
          | 0 => vec6 (-1) 0 0 0 0 0
          | 1 => vec6 0 (-1) 0 0 0 0
          | 2 => vec6 0 0 (-1) 0 0 0 := by
        fin_cases k <;> ext m <;> fin_cases m <;>
          simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
      rw [hs_neg, hs_pos]
      fin_cases k
      · refine ⟨cubeGrasp6_midpoint_mem 1 0 1 1 ?_, cubeGrasp6_midpoint_mem 0 0 0 1 ?_⟩ <;>
          (simp only [primitiveWrench_eq_add_smul, cubeGrasp6_normalWrench,
            cubeGrasp6_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> norm_num)
      · refine ⟨cubeGrasp6_midpoint_mem 3 0 3 1 ?_, cubeGrasp6_midpoint_mem 2 0 2 1 ?_⟩ <;>
          (simp only [primitiveWrench_eq_add_smul, cubeGrasp6_normalWrench,
            cubeGrasp6_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> norm_num)
      · refine ⟨cubeGrasp6_midpoint_mem 5 0 5 1 ?_, cubeGrasp6_midpoint_mem 4 0 4 1 ?_⟩ <;>
          (simp only [primitiveWrench_eq_add_smul, cubeGrasp6_normalWrench,
            cubeGrasp6_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> norm_num)
  have hτ : ∀ k : Fin 3,
      μ • EuclideanSpace.single (k.natAdd 3) (1 : ℝ) ∈ gwsBody cubeGrasp6 μ ∧
        -(μ • EuclideanSpace.single (k.natAdd 3) (1 : ℝ)) ∈ gwsBody cubeGrasp6 μ := fun k ↦ by
    have hs_pos : μ • EuclideanSpace.single (k.natAdd 3) (1 : ℝ) = match k with
        | 0 => vec6 0 0 0 μ 0 0
        | 1 => vec6 0 0 0 0 μ 0
        | 2 => vec6 0 0 0 0 0 μ := by
      fin_cases k <;> ext m <;> fin_cases m <;>
        simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
    have hs_neg : -(μ • EuclideanSpace.single (k.natAdd 3) (1 : ℝ)) = match k with
        | 0 => vec6 0 0 0 (-μ) 0 0
        | 1 => vec6 0 0 0 0 (-μ) 0
        | 2 => vec6 0 0 0 0 0 (-μ) := by
      fin_cases k <;> ext m <;> fin_cases m <;>
        simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
    rw [hs_neg, hs_pos]
    fin_cases k
    · refine ⟨cubeGrasp6_midpoint_mem 2 2 3 1 ?_, cubeGrasp6_midpoint_mem 2 3 3 0 ?_⟩ <;>
        (simp only [primitiveWrench_eq_add_smul, cubeGrasp6_normalWrench,
          cubeGrasp6_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> ring)
    · refine ⟨cubeGrasp6_midpoint_mem 0 1 1 2 ?_, cubeGrasp6_midpoint_mem 0 0 1 3 ?_⟩ <;>
        (simp only [primitiveWrench_eq_add_smul, cubeGrasp6_normalWrench,
          cubeGrasp6_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> ring)
    · refine ⟨cubeGrasp6_midpoint_mem 0 2 1 1 ?_, cubeGrasp6_midpoint_mem 0 3 1 0 ?_⟩ <;>
        (simp only [primitiveWrench_eq_add_smul, cubeGrasp6_normalWrench,
          cubeGrasp6_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> ring)
  have h0 : (0 : EuclideanSpace ℝ (Fin 6)) ∈ (gwsBody cubeGrasp6 μ : Set _) := by
    simpa using (gwsBody cubeGrasp6 μ).convex (he 0).1 (he 0).2
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  let r : ℝ := min 1 μ
  have hr : 0 < r := lt_min zero_lt_one hμ
  refine isForceClosed_of_axes_mem cubeGrasp6 μ hr h0 (fun k ↦ ?_) (fun k ↦ ?_)
  · refine Fin.addCases (m := 3) (n := 3) (fun j ↦ ?_) (fun j ↦ ?_) k
    · exact scale_single_mem h0 (he j).1 hr.le (min_le_left 1 μ) zero_lt_one
    · exact scale_single_mem h0 (hτ j).1 hr.le (min_le_right 1 μ) hμ
  · refine Fin.addCases (m := 3) (n := 3) (fun j ↦ ?_) (fun j ↦ ?_) k
    · exact scale_neg_single_mem h0 (he j).2 hr.le (min_le_left 1 μ) zero_lt_one
    · exact scale_neg_single_mem h0 (hτ j).2 hr.le (min_le_right 1 μ) hμ

/-! ### 2. Tilted 4-contact grasp with critical friction threshold `1 / √3` -/

private lemma half_sq_add_sqrt3_half_sq :
    (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private noncomputable def tiltedContacts : Fin 4 → ContactFrame
  | 0 => mkFrame 0 1 0 (Real.sqrt 3 / 2) (1 / 2) 0 0 0 1 (1 / 2) (-Real.sqrt 3 / 2) 0
      (by nlinarith [half_sq_add_sqrt3_half_sq]) (by ring)
      (by nlinarith [half_sq_add_sqrt3_half_sq]) (by ring) (by ring) (by ring)
  | 1 => mkFrame 0 (-1) 0 (Real.sqrt 3 / 2) (-1 / 2) 0 0 0 1 (1 / 2) (Real.sqrt 3 / 2) 0
      (by nlinarith [half_sq_add_sqrt3_half_sq]) (by ring)
      (by nlinarith [half_sq_add_sqrt3_half_sq]) (by ring) (by ring) (by ring)
  | 2 => mkFrame 0 0 1 (Real.sqrt 3 / 2) 0 (1 / 2) 0 1 0 (1 / 2) 0 (-Real.sqrt 3 / 2)
      (by nlinarith [half_sq_add_sqrt3_half_sq]) (by ring)
      (by nlinarith [half_sq_add_sqrt3_half_sq]) (by ring) (by ring) (by ring)
  | 3 => mkFrame 0 0 (-1) (Real.sqrt 3 / 2) 0 (-1 / 2) 0 1 0 (1 / 2) 0 (Real.sqrt 3 / 2)
      (by nlinarith [half_sq_add_sqrt3_half_sq]) (by ring)
      (by nlinarith [half_sq_add_sqrt3_half_sq]) (by ring) (by ring) (by ring)

/-- Four-contact tilted grasp at $(0, \pm 1, 0)$ and $(0, 0, \pm 1)$ whose force-closure threshold
is $\mu^* = 1 / \sqrt{3}$. -/
noncomputable def tiltedGrasp4 : HardFingerGrasp 1 where
  nc := 4
  nc_pos := by decide
  ns := 4
  ns_pos := by decide
  contacts := tiltedContacts
  handConfig := 0
  objectPose := SE3Pose.id
  com := 0
  unitTangent i j := match j with
    | 0 => (tiltedContacts i).tangentX
    | 1 => -(tiltedContacts i).tangentX
    | 2 => (tiltedContacts i).tangentY
    | 3 => -(tiltedContacts i).tangentY
  unitTangent_mem_span i j := by
    fin_cases j
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact Submodule.neg_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  norm_unitTangent i j := by
    fin_cases j <;> simp [(tiltedContacts i).norm_tangentX, (tiltedContacts i).norm_tangentY]
  opp _ j := ![1, 0, 3, 2] j
  unitTangent_opp i j := by fin_cases j <;> simp

private lemma tiltedGrasp4_normalWrench (i : Fin 4) (j : Fin 4) :
    normalWrench tiltedGrasp4 (i, j) = match i with
      | 0 => vec6 (1 / 2) (-Real.sqrt 3 / 2) 0 0 0 (-1 / 2)
      | 1 => vec6 (1 / 2) (Real.sqrt 3 / 2) 0 0 0 (1 / 2)
      | 2 => vec6 (1 / 2) 0 (-Real.sqrt 3 / 2) 0 (1 / 2) 0
      | 3 => vec6 (1 / 2) 0 (Real.sqrt 3 / 2) 0 (-1 / 2) 0 := by
  rw [normalWrench_def]
  fin_cases i <;> dsimp <;>
    simp only [tiltedGrasp4, tiltedContacts, mkFrame, sub_zero, cross3_vec3, wrenchVec_vec3] <;>
    (congr 1 <;> ring)

private lemma tiltedGrasp4_tangentialWrench (i : Fin 4) (j : Fin 4) :
    tangentialWrench tiltedGrasp4 (i, j) = match i, j with
      | 0, 0 => vec6 (Real.sqrt 3 / 2) (1 / 2) 0 0 0 (-Real.sqrt 3 / 2)
      | 0, 1 => vec6 (-Real.sqrt 3 / 2) (-1 / 2) 0 0 0 (Real.sqrt 3 / 2)
      | 0, 2 => vec6 0 0 1 1 0 0
      | 0, 3 => vec6 0 0 (-1) (-1) 0 0
      | 1, 0 => vec6 (Real.sqrt 3 / 2) (-1 / 2) 0 0 0 (Real.sqrt 3 / 2)
      | 1, 1 => vec6 (-Real.sqrt 3 / 2) (1 / 2) 0 0 0 (-Real.sqrt 3 / 2)
      | 1, 2 => vec6 0 0 1 (-1) 0 0
      | 1, 3 => vec6 0 0 (-1) 1 0 0
      | 2, 0 => vec6 (Real.sqrt 3 / 2) 0 (1 / 2) 0 (Real.sqrt 3 / 2) 0
      | 2, 1 => vec6 (-Real.sqrt 3 / 2) 0 (-1 / 2) 0 (-Real.sqrt 3 / 2) 0
      | 2, 2 => vec6 0 1 0 (-1) 0 0
      | 2, 3 => vec6 0 (-1) 0 1 0 0
      | 3, 0 => vec6 (Real.sqrt 3 / 2) 0 (-1 / 2) 0 (-Real.sqrt 3 / 2) 0
      | 3, 1 => vec6 (-Real.sqrt 3 / 2) 0 (1 / 2) 0 (Real.sqrt 3 / 2) 0
      | 3, 2 => vec6 0 1 0 1 0 0
      | 3, 3 => vec6 0 (-1) 0 (-1) 0 0 := by
  rw [tangentialWrench_def]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [tiltedGrasp4, tiltedContacts, mkFrame, sub_zero, vec3_neg, cross3_vec3,
      wrenchVec_vec3] <;>
    (congr 1 <;> ring)

/-- For `0 ≤ μ < 1 / √3`, `0 ∉ gwsBody tiltedGrasp4 μ`. -/
theorem tiltedGrasp4_not_mem_of_lt {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < 1 / Real.sqrt 3) :
    (0 : EuclideanSpace ℝ (Fin 6)) ∉
      (gwsBody tiltedGrasp4 μ : Set (EuclideanSpace ℝ (Fin 6))) := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc_pos : 0 < 1 / 2 - μ * Real.sqrt 3 / 2 := by
    have : μ * Real.sqrt 3 < 1 := (lt_div_iff₀ hs3_pos).mp hμ
    linarith
  have hsub : (gwsBody tiltedGrasp4 μ : Set (EuclideanSpace ℝ (Fin 6))) ⊆
      {w | 1 / 2 - μ * Real.sqrt 3 / 2 ≤ w 0} := by
    refine forall_mem_gwsBody_of_convex ?_ fun (i : Fin 4) (j : Fin 4) ↦ ?_
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
    · rw [primitiveWrench_eq_add_smul, tiltedGrasp4_normalWrench, tiltedGrasp4_tangentialWrench]
      fin_cases i <;> fin_cases j <;> dsimp <;> simp only [vec6_0] <;> nlinarith [hs3_pos, hμ0]
  intro h0
  have h0' := hsub h0
  simp only [Set.mem_ofPred_eq, PiLp.zero_apply] at h0'
  linarith

/-- For `0 ≤ μ < 1 / √3`, `ferrariCannyMargin tiltedGrasp4 μ < 0`. -/
theorem ferrariCannyMargin_tiltedGrasp4_lt_zero {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : μ < 1 / Real.sqrt 3) :
    ferrariCannyMargin tiltedGrasp4 μ < 0 :=
  (ferrariCannyMargin_lt_zero_iff_zero_notMem tiltedGrasp4 μ).mpr
    (tiltedGrasp4_not_mem_of_lt hμ0 hμ)

/-- For `0 ≤ μ < 1 / √3`, `tiltedGrasp4` is not force-closed. -/
theorem not_isForceClosed_tiltedGrasp4_of_lt {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : μ < 1 / Real.sqrt 3) :
    ¬ IsForceClosed tiltedGrasp4 μ :=
  (ferrariCannyMargin_nonpos_iff_not_isForceClosed tiltedGrasp4 μ).mp
    (ferrariCannyMargin_tiltedGrasp4_lt_zero hμ0 hμ).le

/-- For `1 / √3 < μ`, `tiltedGrasp4` is force-closed. -/
theorem isForceClosed_tiltedGrasp4_of_gt {μ : ℝ} (hμ : 1 / Real.sqrt 3 < μ) :
    IsForceClosed tiltedGrasp4 μ := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hμ_pos : 0 < μ := lt_trans (div_pos zero_lt_one hs3_pos) hμ
  have hδ_pos : 0 < (μ * Real.sqrt 3 - 1) / 2 := by
    have : 1 < μ * Real.sqrt 3 := (div_lt_iff₀ hs3_pos).mp hμ
    linarith
  set δ : ℝ := (μ * Real.sqrt 3 - 1) / 2
  have hv_mem : ∀ i : Fin 4, ∀ j : Fin 4,
      primitiveWrench tiltedGrasp4 μ (i, j) ∈ gwsBody tiltedGrasp4 μ := fun i j ↦ by
    rw [gwsBody_def]; exact ConvexBody.apply_mem_finRangeHullBody _ (i, j)
  have hmid : ∀ {u v w : EuclideanSpace ℝ (Fin 6)},
      u ∈ gwsBody tiltedGrasp4 μ → v ∈ gwsBody tiltedGrasp4 μ →
      (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = w → w ∈ gwsBody tiltedGrasp4 μ := by
    intro u v w hu hv h; rw [← h]
    exact (gwsBody tiltedGrasp4 μ).convex hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hm0 : vec6 (1 / 2) (-Real.sqrt 3 / 2) 0 0 0 (-1 / 2) ∈ gwsBody tiltedGrasp4 μ := by
    refine hmid (hv_mem 0 2) (hv_mem 0 3) ?_
    simp only [primitiveWrench_eq_add_smul, tiltedGrasp4_normalWrench,
      tiltedGrasp4_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> ring
  have hm1 : vec6 (1 / 2) (Real.sqrt 3 / 2) 0 0 0 (1 / 2) ∈ gwsBody tiltedGrasp4 μ := by
    refine hmid (hv_mem 1 2) (hv_mem 1 3) ?_
    simp only [primitiveWrench_eq_add_smul, tiltedGrasp4_normalWrench,
      tiltedGrasp4_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> ring
  have hm2 : vec6 (1 / 2) 0 (-Real.sqrt 3 / 2) 0 (1 / 2) 0 ∈ gwsBody tiltedGrasp4 μ := by
    refine hmid (hv_mem 2 2) (hv_mem 2 3) ?_
    simp only [primitiveWrench_eq_add_smul, tiltedGrasp4_normalWrench,
      tiltedGrasp4_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> ring
  have hm3 : vec6 (1 / 2) 0 (Real.sqrt 3 / 2) 0 (-1 / 2) 0 ∈ gwsBody tiltedGrasp4 μ := by
    refine hmid (hv_mem 3 2) (hv_mem 3 3) ?_
    simp only [primitiveWrench_eq_add_smul, tiltedGrasp4_normalWrench,
      tiltedGrasp4_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> ring
  have ha : vec6 (1 / 2) 0 0 0 0 0 ∈ gwsBody tiltedGrasp4 μ := by
    refine hmid hm0 hm1 ?_; rw [vec6_smul, vec6_smul, vec6_add]; congr 1 <;> ring
  have hb01 : vec6 (-δ) 0 0 0 0 0 ∈ gwsBody tiltedGrasp4 μ := by
    have h01 : vec6 (-δ) (-Real.sqrt 3 / 2 - μ / 2) 0 0 0 (-1 / 2 + μ * Real.sqrt 3 / 2) ∈
        gwsBody tiltedGrasp4 μ := by
      convert hv_mem 0 1 using 1
      simp only [primitiveWrench_eq_add_smul, tiltedGrasp4_normalWrench,
        tiltedGrasp4_tangentialWrench, vec6_smul, vec6_add, δ]; congr 1 <;> ring
    have h11 : vec6 (-δ) (Real.sqrt 3 / 2 + μ / 2) 0 0 0 (1 / 2 - μ * Real.sqrt 3 / 2) ∈
        gwsBody tiltedGrasp4 μ := by
      convert hv_mem 1 1 using 1
      simp only [primitiveWrench_eq_add_smul, tiltedGrasp4_normalWrench,
        tiltedGrasp4_tangentialWrench, vec6_smul, vec6_add, δ]; congr 1 <;> ring
    refine hmid h01 h11 ?_; rw [vec6_smul, vec6_smul, vec6_add]; congr 1 <;> ring
  let t : ℝ := 2 * δ / (1 + 2 * δ)
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hzero : t • vec6 (1 / 2) 0 0 0 0 0 + (1 - t) • vec6 (-δ) 0 0 0 0 0 = 0 := by
    rw [vec6_smul, vec6_smul, vec6_add]
    trans vec6 0 0 0 0 0 0
    · congr 1 <;> (dsimp [t]; field_simp; ring)
    · ext k; fin_cases k <;> simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
  have h0 : (0 : EuclideanSpace ℝ (Fin 6)) ∈ (gwsBody tiltedGrasp4 μ : Set _) := by
    have hcomb := (gwsBody tiltedGrasp4 μ).convex ha hb01 ht0.le (sub_nonneg.mpr ht1.le) (by ring)
    rwa [hzero] at hcomb
  have hlift : ∀ {k : Fin 5} {s : ℝ},
      vec6 (1 / 2) 0 0 0 0 0 + s • EuclideanSpace.single k.succ (1 : ℝ) ∈ gwsBody tiltedGrasp4 μ →
      (t * s) • EuclideanSpace.single k.succ (1 : ℝ) ∈ gwsBody tiltedGrasp4 μ := by
    intro k s hv
    have hcomb := (gwsBody tiltedGrasp4 μ).convex hv hb01 ht0.le (sub_nonneg.mpr ht1.le) (by ring)
    have heq : t • (vec6 (1 / 2) 0 0 0 0 0 + s • EuclideanSpace.single k.succ (1 : ℝ)) +
        (1 - t) • vec6 (-δ) 0 0 0 0 0 =
        (t * s) • EuclideanSpace.single k.succ (1 : ℝ) := by
      calc t • (vec6 (1 / 2) 0 0 0 0 0 + s • EuclideanSpace.single k.succ (1 : ℝ)) +
            (1 - t) • vec6 (-δ) 0 0 0 0 0
          = (t • vec6 (1 / 2) 0 0 0 0 0 + (1 - t) • vec6 (-δ) 0 0 0 0 0) +
              (t * s) • EuclideanSpace.single k.succ (1 : ℝ) := by module
        _ = (t * s) • EuclideanSpace.single k.succ (1 : ℝ) := by rw [hzero, zero_add]
    rwa [heq] at hcomb
  have hv1p : vec6 (1 / 2) μ 0 0 0 0 ∈ gwsBody tiltedGrasp4 μ := by
    refine hmid (hv_mem 2 2) (hv_mem 3 2) ?_
    simp only [primitiveWrench_eq_add_smul, tiltedGrasp4_normalWrench,
      tiltedGrasp4_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> ring
  have hv1n : vec6 (1 / 2) (-μ) 0 0 0 0 ∈ gwsBody tiltedGrasp4 μ := by
    refine hmid (hv_mem 2 3) (hv_mem 3 3) ?_
    simp only [primitiveWrench_eq_add_smul, tiltedGrasp4_normalWrench,
      tiltedGrasp4_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> ring
  have hv2p : vec6 (1 / 2) 0 μ 0 0 0 ∈ gwsBody tiltedGrasp4 μ := by
    refine hmid (hv_mem 0 2) (hv_mem 1 2) ?_
    simp only [primitiveWrench_eq_add_smul, tiltedGrasp4_normalWrench,
      tiltedGrasp4_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> ring
  have hv2n : vec6 (1 / 2) 0 (-μ) 0 0 0 ∈ gwsBody tiltedGrasp4 μ := by
    refine hmid (hv_mem 0 3) (hv_mem 1 3) ?_
    simp only [primitiveWrench_eq_add_smul, tiltedGrasp4_normalWrench,
      tiltedGrasp4_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> ring
  have hv3p : vec6 (1 / 2) 0 0 μ 0 0 ∈ gwsBody tiltedGrasp4 μ := by
    refine hmid (hv_mem 2 3) (hv_mem 3 2) ?_
    simp only [primitiveWrench_eq_add_smul, tiltedGrasp4_normalWrench,
      tiltedGrasp4_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> ring
  have hv3n : vec6 (1 / 2) 0 0 (-μ) 0 0 ∈ gwsBody tiltedGrasp4 μ := by
    refine hmid (hv_mem 2 2) (hv_mem 3 3) ?_
    simp only [primitiveWrench_eq_add_smul, tiltedGrasp4_normalWrench,
      tiltedGrasp4_tangentialWrench, vec6_smul, vec6_add]; congr 1 <;> ring
  let α : ℝ := μ / (μ + Real.sqrt 3 / 2)
  have hden_pos : 0 < μ + Real.sqrt 3 / 2 := by positivity
  have hα0 : 0 ≤ α := div_nonneg hμ_pos.le hden_pos.le
  have hα1 : α ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  set s4 : ℝ := μ / (2 * μ + Real.sqrt 3)
  have hs4_pos : 0 < s4 := div_pos hμ_pos (by positivity)
  have hv4p : vec6 (1 / 2) 0 0 0 s4 0 ∈ gwsBody tiltedGrasp4 μ := by
    have hcomb := (gwsBody tiltedGrasp4 μ).convex hm2 hv2p hα0 (sub_nonneg.mpr hα1) (by ring)
    have heq : α • vec6 (1 / 2) 0 (-Real.sqrt 3 / 2) 0 (1 / 2) 0 +
        (1 - α) • vec6 (1 / 2) 0 μ 0 0 0 = vec6 (1 / 2) 0 0 0 s4 0 := by
      rw [vec6_smul, vec6_smul, vec6_add]; congr 1 <;> (dsimp [α, s4]; field_simp; ring)
    rwa [heq] at hcomb
  have hv4n : vec6 (1 / 2) 0 0 0 (-s4) 0 ∈ gwsBody tiltedGrasp4 μ := by
    have hcomb := (gwsBody tiltedGrasp4 μ).convex hm3 hv2n hα0 (sub_nonneg.mpr hα1) (by ring)
    have heq : α • vec6 (1 / 2) 0 (Real.sqrt 3 / 2) 0 (-1 / 2) 0 +
        (1 - α) • vec6 (1 / 2) 0 (-μ) 0 0 0 = vec6 (1 / 2) 0 0 0 (-s4) 0 := by
      rw [vec6_smul, vec6_smul, vec6_add]; congr 1 <;> (dsimp [α, s4]; field_simp; ring)
    rwa [heq] at hcomb
  have hv5p : vec6 (1 / 2) 0 0 0 0 s4 ∈ gwsBody tiltedGrasp4 μ := by
    have hcomb := (gwsBody tiltedGrasp4 μ).convex hm1 hv1n hα0 (sub_nonneg.mpr hα1) (by ring)
    have heq : α • vec6 (1 / 2) (Real.sqrt 3 / 2) 0 0 0 (1 / 2) +
        (1 - α) • vec6 (1 / 2) (-μ) 0 0 0 0 = vec6 (1 / 2) 0 0 0 0 s4 := by
      rw [vec6_smul, vec6_smul, vec6_add]; congr 1 <;> (dsimp [α, s4]; field_simp; ring)
    rwa [heq] at hcomb
  have hv5n : vec6 (1 / 2) 0 0 0 0 (-s4) ∈ gwsBody tiltedGrasp4 μ := by
    have hcomb := (gwsBody tiltedGrasp4 μ).convex hm0 hv1p hα0 (sub_nonneg.mpr hα1) (by ring)
    have heq : α • vec6 (1 / 2) (-Real.sqrt 3 / 2) 0 0 0 (-1 / 2) +
        (1 - α) • vec6 (1 / 2) μ 0 0 0 0 = vec6 (1 / 2) 0 0 0 0 (-s4) := by
      rw [vec6_smul, vec6_smul, vec6_add]; congr 1 <;> (dsimp [α, s4]; field_simp; ring)
    rwa [heq] at hcomb
  have h1p : (t * μ) • EuclideanSpace.single (1 : Fin 6) (1 : ℝ) ∈ gwsBody tiltedGrasp4 μ :=
    hlift (k := 0) (by convert hv1p using 1; ext m; fin_cases m <;>
      simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5])
  have h1n : (t * (-μ)) • EuclideanSpace.single (1 : Fin 6) (1 : ℝ) ∈ gwsBody tiltedGrasp4 μ :=
    hlift (k := 0) (by convert hv1n using 1; ext m; fin_cases m <;>
      simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5])
  have h2p : (t * μ) • EuclideanSpace.single (2 : Fin 6) (1 : ℝ) ∈ gwsBody tiltedGrasp4 μ :=
    hlift (k := 1) (by convert hv2p using 1; ext m; fin_cases m <;>
      simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5])
  have h2n : (t * (-μ)) • EuclideanSpace.single (2 : Fin 6) (1 : ℝ) ∈ gwsBody tiltedGrasp4 μ :=
    hlift (k := 1) (by convert hv2n using 1; ext m; fin_cases m <;>
      simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5])
  have h3p : (t * μ) • EuclideanSpace.single (3 : Fin 6) (1 : ℝ) ∈ gwsBody tiltedGrasp4 μ :=
    hlift (k := 2) (by convert hv3p using 1; ext m; fin_cases m <;>
      simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5])
  have h3n : (t * (-μ)) • EuclideanSpace.single (3 : Fin 6) (1 : ℝ) ∈ gwsBody tiltedGrasp4 μ :=
    hlift (k := 2) (by convert hv3n using 1; ext m; fin_cases m <;>
      simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5])
  have h4p : (t * s4) • EuclideanSpace.single (4 : Fin 6) (1 : ℝ) ∈ gwsBody tiltedGrasp4 μ :=
    hlift (k := 3) (by convert hv4p using 1; ext m; fin_cases m <;>
      simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5])
  have h4n : (t * (-s4)) • EuclideanSpace.single (4 : Fin 6) (1 : ℝ) ∈ gwsBody tiltedGrasp4 μ :=
    hlift (k := 3) (by convert hv4n using 1; ext m; fin_cases m <;>
      simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5])
  have h5p : (t * s4) • EuclideanSpace.single (5 : Fin 6) (1 : ℝ) ∈ gwsBody tiltedGrasp4 μ :=
    hlift (k := 4) (by convert hv5p using 1; ext m; fin_cases m <;>
      simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5])
  have h5n : (t * (-s4)) • EuclideanSpace.single (5 : Fin 6) (1 : ℝ) ∈ gwsBody tiltedGrasp4 μ :=
    hlift (k := 4) (by convert hv5n using 1; ext m; fin_cases m <;>
      simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5])
  let r : ℝ := min (min δ (1 / 2)) (min (t * μ) (t * s4))
  have hr : 0 < r := lt_min (lt_min hδ_pos (by norm_num))
    (lt_min (mul_pos ht0 hμ_pos) (mul_pos ht0 hs4_pos))
  have ha_eq : (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 6) (1 : ℝ) =
      vec6 (1 / 2) 0 0 0 0 0 := by
    ext m; fin_cases m <;> simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
  have hb_eq : -(δ • EuclideanSpace.single (0 : Fin 6) (1 : ℝ)) =
      vec6 (-δ) 0 0 0 0 0 := by
    ext m; fin_cases m <;> simp [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
  have hr0p : r ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr0n : r ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hrμ : r ≤ t * μ := (min_le_right _ _).trans (min_le_left _ _)
  have hrs4 : r ≤ t * s4 := (min_le_right _ _).trans (min_le_right _ _)
  refine isForceClosed_of_axes_mem tiltedGrasp4 μ hr h0 (fun k ↦ ?_) (fun k ↦ ?_)
  · fin_cases k
    · exact scale_single_mem h0 (ha_eq ▸ ha) hr.le hr0p (by norm_num)
    · exact scale_single_mem h0 h1p hr.le hrμ (mul_pos ht0 hμ_pos)
    · exact scale_single_mem h0 h2p hr.le hrμ (mul_pos ht0 hμ_pos)
    · exact scale_single_mem h0 h3p hr.le hrμ (mul_pos ht0 hμ_pos)
    · exact scale_single_mem h0 h4p hr.le hrs4 (mul_pos ht0 hs4_pos)
    · exact scale_single_mem h0 h5p hr.le hrs4 (mul_pos ht0 hs4_pos)
  · fin_cases k
    · exact scale_neg_single_mem h0 (hb_eq ▸ hb01) hr.le hr0n hδ_pos
    · exact scale_neg_single_mem h0 (by simpa [mul_neg] using h1n) hr.le hrμ (mul_pos ht0 hμ_pos)
    · exact scale_neg_single_mem h0 (by simpa [mul_neg] using h2n) hr.le hrμ (mul_pos ht0 hμ_pos)
    · exact scale_neg_single_mem h0 (by simpa [mul_neg] using h3n) hr.le hrμ (mul_pos ht0 hμ_pos)
    · exact scale_neg_single_mem h0 (by simpa [mul_neg] using h4n) hr.le hrs4
        (mul_pos ht0 hs4_pos)
    · exact scale_neg_single_mem h0 (by simpa [mul_neg] using h5n) hr.le hrs4
        (mul_pos ht0 hs4_pos)

/-- At $\mu = 7/10 > 1 / \sqrt{3}$, `tiltedGrasp4` is force-closed. -/
theorem isForceClosed_tiltedGrasp4_seven_tenths : IsForceClosed tiltedGrasp4 (7 / 10) := by
  refine isForceClosed_tiltedGrasp4_of_gt ?_
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_iff₀ hs3_pos]
  have hsq : (1 : ℝ) ^ 2 < ((7 / 10 : ℝ) * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [mul_pos (by norm_num : (0 : ℝ) < 7 / 10) hs3_pos]

/-! ### 3. Two-contact segment grasp (Erratum 1 witness) -/

private noncomputable def twoContactSegmentContacts : Fin 2 → ContactFrame
  | 0 => mkFrame 0 0 0 0 1 0 0 0 1 1 0 0 (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)
  | 1 => mkFrame 0 0 0 0 0 1 0 1 0 (-1) 0 0 (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)

/-- Two-contact grasp at the origin with antipodal normals $\pm e_0$ and orthogonal tangents
$\pm e_1, \pm e_2$, refuting diameter linearity at $\mu = 0$ and Minkowski-affinity
$\mathcal{W}(\mu) = \mathcal{W}_n + \mu \mathcal{W}_t$. -/
noncomputable def twoContactSegmentGrasp : HardFingerGrasp 1 where
  nc := 2
  nc_pos := by decide
  ns := 2
  ns_pos := by decide
  contacts := twoContactSegmentContacts
  handConfig := 0
  objectPose := SE3Pose.id
  com := 0
  unitTangent i j := match j with
    | 0 => (twoContactSegmentContacts i).tangentX
    | 1 => -(twoContactSegmentContacts i).tangentX
  unitTangent_mem_span i j := by
    fin_cases j
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
  norm_unitTangent i j := by
    fin_cases j <;> simp [(twoContactSegmentContacts i).norm_tangentX]
  opp _ j := ![1, 0] j
  unitTangent_opp i j := by fin_cases j <;> simp

private lemma twoContactSegmentGrasp_normalWrench (i : Fin 2) (j : Fin 2) :
    normalWrench twoContactSegmentGrasp (i, j) = match i with
      | 0 => vec6 1 0 0 0 0 0
      | 1 => vec6 (-1) 0 0 0 0 0 := by
  rw [normalWrench_def]
  fin_cases i <;> dsimp <;>
    simp only [twoContactSegmentGrasp, twoContactSegmentContacts, mkFrame, sub_zero, cross3_vec3,
      wrenchVec_vec3] <;>
    (congr 1 <;> ring)

private lemma twoContactSegmentGrasp_tangentialWrench (i : Fin 2) (j : Fin 2) :
    tangentialWrench twoContactSegmentGrasp (i, j) = match i, j with
      | 0, 0 => vec6 0 1 0 0 0 0
      | 0, 1 => vec6 0 (-1) 0 0 0 0
      | 1, 0 => vec6 0 0 1 0 0 0
      | 1, 1 => vec6 0 0 (-1) 0 0 0 := by
  rw [tangentialWrench_def]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [twoContactSegmentGrasp, twoContactSegmentContacts, mkFrame, sub_zero, vec3_neg,
      cross3_vec3, wrenchVec_vec3] <;>
    (congr 1 <;> ring)

/-- At $\mu = 0$, the GWS of `twoContactSegmentGrasp` has diameter `2` (refuting
$\mathrm{diam}(\mathcal{W}(\mu)) = 2\mu \cdots$). -/
theorem diam_gwsBody_twoContactSegmentGrasp_zero :
    Metric.diam (gwsBody twoContactSegmentGrasp 0 : Set (EuclideanSpace ℝ (Fin 6))) = 2 := by
  apply le_antisymm
  · have hsub : (gwsBody twoContactSegmentGrasp 0 : Set (EuclideanSpace ℝ (Fin 6))) ⊆
        Metric.closedBall 0 1 := by
      refine forall_mem_gwsBody_of_convex (convex_closedBall 0 1) fun (i : Fin 2) (j : Fin 2) ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, primitiveWrench_eq_add_smul, zero_smul,
        add_zero, twoContactSegmentGrasp_normalWrench]
      fin_cases i <;> (rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec6]; norm_num)
    calc Metric.diam (gwsBody twoContactSegmentGrasp 0 : Set (EuclideanSpace ℝ (Fin 6)))
        ≤ Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1) :=
          Metric.diam_mono hsub isBounded_closedBall
      _ ≤ 2 * 1 := Metric.diam_closedBall zero_le_one
      _ = 2 := by ring
  · have hm0 : vec6 1 0 0 0 0 0 ∈ gwsBody twoContactSegmentGrasp 0 := by
      have hv := ConvexBody.apply_mem_finRangeHullBody
        (primitiveWrench twoContactSegmentGrasp 0) ((0 : Fin 2), (0 : Fin 2))
      rw [← gwsBody_def, primitiveWrench_eq_add_smul, zero_smul, add_zero,
        twoContactSegmentGrasp_normalWrench] at hv
      exact hv
    have hm1 : vec6 (-1) 0 0 0 0 0 ∈ gwsBody twoContactSegmentGrasp 0 := by
      have hv := ConvexBody.apply_mem_finRangeHullBody
        (primitiveWrench twoContactSegmentGrasp 0) ((1 : Fin 2), (0 : Fin 2))
      rw [← gwsBody_def, primitiveWrench_eq_add_smul, zero_smul, add_zero,
        twoContactSegmentGrasp_normalWrench] at hv
      exact hv
    have hdist : dist (vec6 1 0 0 0 0 0) (vec6 (-1) 0 0 0 0 0) = 2 := by
      rw [dist_eq_norm, show vec6 1 0 0 0 0 0 - vec6 (-1) 0 0 0 0 0 = vec6 2 0 0 0 0 0 from by
        rw [sub_eq_add_neg, ← neg_one_smul ℝ, vec6_smul, vec6_add]; congr 1 <;> norm_num]
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec6,
        show (2 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = 2 ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem
      (gwsBody twoContactSegmentGrasp 0).isCompact.isBounded hm0 hm1

/-- At $\mu = 0$, the GWS diameter of `twoContactSegmentGrasp` is nonzero. -/
theorem diam_gwsBody_twoContactSegmentGrasp_zero_ne_zero :
    Metric.diam (gwsBody twoContactSegmentGrasp 0 : Set (EuclideanSpace ℝ (Fin 6))) ≠ 0 := by
  rw [diam_gwsBody_twoContactSegmentGrasp_zero]
  norm_num

/-- At $\mu = 1$, $\mathcal{W}(1) \ne \mathcal{W}_n + 1 \cdot \mathcal{W}_t$ for
`twoContactSegmentGrasp`. -/
theorem gwsBody_twoContactSegmentGrasp_one_ne :
    gwsBody twoContactSegmentGrasp 1 ≠
      normalWrenchBody twoContactSegmentGrasp +
        (1 : ℝ) • tangentialWrenchBody twoContactSegmentGrasp := by
  intro heq
  have hsub : (gwsBody twoContactSegmentGrasp 1 : Set (EuclideanSpace ℝ (Fin 6))) ⊆
      {x | x 0 + x 2 ≤ 1} := by
    refine forall_mem_gwsBody_of_convex ?_ fun (i : Fin 2) (j : Fin 2) ↦ ?_
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
    · rw [primitiveWrench_eq_add_smul, one_smul, twoContactSegmentGrasp_normalWrench,
        twoContactSegmentGrasp_tangentialWrench]
      fin_cases i <;> fin_cases j <;> dsimp <;>
        simp only [vec6_0, vec6_2] <;> norm_num
  have hmem_sum : vec6 1 0 1 0 0 0 ∈
      normalWrenchBody twoContactSegmentGrasp +
        (1 : ℝ) • tangentialWrenchBody twoContactSegmentGrasp := by
    refine ⟨normalWrench twoContactSegmentGrasp ((0 : Fin 2), (0 : Fin 2)), ?_,
      (1 : ℝ) • tangentialWrench twoContactSegmentGrasp ((1 : Fin 2), (0 : Fin 2)), ?_, ?_⟩
    · rw [normalWrenchBody_eq_finRangeHullBody]
      exact ConvexBody.apply_mem_finRangeHullBody _ ((0 : Fin 2), (0 : Fin 2))
    · refine ⟨tangentialWrench twoContactSegmentGrasp ((1 : Fin 2), (0 : Fin 2)), ?_, rfl⟩
      rw [tangentialWrenchBody_def]
      exact ConvexBody.apply_mem_finRangeHullBody _ ((1 : Fin 2), (0 : Fin 2))
    · rw [one_smul, twoContactSegmentGrasp_normalWrench, twoContactSegmentGrasp_tangentialWrench]
      dsimp
      rw [vec6_add]
      norm_num
  have hmem_gws : vec6 1 0 1 0 0 0 ∈ gwsBody twoContactSegmentGrasp 1 := by rwa [heq]
  have hle := hsub hmem_gws
  simp only [Set.mem_ofPred_eq, vec6_0, vec6_2] at hle
  norm_num at hle

/-! ### 4. Strictly concave nonlinear margin grasp (Erratum 3 witness) -/

private noncomputable def nonlinearMarginContacts : Fin 1 → ContactFrame
  | 0 => mkFrame 1 1 0 0 1 0 0 0 1 1 0 0 (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)

/-- Single-contact grasp at $(1, 1, 0)$ with normal $(1, 0, 0)$ and tangents $\pm(0, 1, 0)$,
whose signed Ferrari–Canny margin on $[0, 1/2]$ is $-\sqrt{2 - 2\mu + 2\mu^2}$. -/
noncomputable def nonlinearMarginGrasp : HardFingerGrasp 1 where
  nc := 1
  nc_pos := by decide
  ns := 2
  ns_pos := by decide
  contacts := nonlinearMarginContacts
  handConfig := 0
  objectPose := SE3Pose.id
  com := 0
  unitTangent i j := match j with
    | 0 => (nonlinearMarginContacts i).tangentX
    | 1 => -(nonlinearMarginContacts i).tangentX
  unitTangent_mem_span i j := by
    fin_cases j
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
  norm_unitTangent i j := by
    fin_cases j <;> simp [(nonlinearMarginContacts i).norm_tangentX]
  opp _ j := ![1, 0] j
  unitTangent_opp i j := by fin_cases j <;> simp

private lemma nonlinearMarginGrasp_primitiveWrench (μ : ℝ) (i : Fin 1) (j : Fin 2) :
    primitiveWrench nonlinearMarginGrasp μ (i, j) = match j with
      | 0 => vec6 1 μ 0 0 0 (μ - 1)
      | 1 => vec6 1 (-μ) 0 0 0 (-μ - 1) := by
  rw [primitiveWrench_eq_add_smul, normalWrench_def, tangentialWrench_def]
  fin_cases i; fin_cases j <;> dsimp <;>
    simp only [nonlinearMarginGrasp, nonlinearMarginContacts, mkFrame, sub_zero, vec3_neg,
      cross3_vec3, wrenchVec_vec3, vec6_smul, vec6_add] <;>
    (congr 1 <;> ring)

/-- Exact signed Ferrari–Canny margin on $\mu \in [0, 1/2]$ for `nonlinearMarginGrasp`. -/
theorem ferrariCannyMargin_nonlinearMarginGrasp {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ferrariCannyMargin nonlinearMarginGrasp μ = -Real.sqrt (2 - 2 * μ + 2 * μ ^ 2) := by
  rcases hμ with ⟨hμ0, hμ1⟩
  have hS : (gwsBody nonlinearMarginGrasp μ : Set (EuclideanSpace ℝ (Fin 6))) ⊆
      {w | w 0 = 1 ∧ w 5 = w 1 - 1 ∧ w 1 ≤ μ} := by
    refine forall_mem_gwsBody_of_convex ?_ fun (i : Fin 1) (j : Fin 2) ↦ ?_
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [hx.1, hy.1]; linear_combination hab
      · rw [hx.2.1, hy.2.1]; linear_combination -hab
      · nlinarith [hx.2.2, hy.2.2]
    · fin_cases i; dsimp; rw [nonlinearMarginGrasp_primitiveWrench]
      fin_cases j <;> simp [vec6_0, vec6_1, vec6_5]; linarith
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin 6)) ∉
      (gwsBody nonlinearMarginGrasp μ : Set (EuclideanSpace ℝ (Fin 6))) := by
    intro h0
    have h0' := hS h0
    simp only [Set.mem_ofPred_eq, PiLp.zero_apply] at h0'
    linarith
  rw [ferrariCannyMargin_eq_neg_infDist_of_zero_notMem _ _ h0_notMem]
  congr 1
  apply le_antisymm
  · have hw0 : vec6 1 μ 0 0 0 (μ - 1) ∈ gwsBody nonlinearMarginGrasp μ := by
      have hv := ConvexBody.apply_mem_finRangeHullBody
        (primitiveWrench nonlinearMarginGrasp μ) ((0 : Fin 1), (0 : Fin 2))
      rw [← gwsBody_def, nonlinearMarginGrasp_primitiveWrench] at hv
      exact hv
    calc Metric.infDist 0 (gwsBody nonlinearMarginGrasp μ : Set (EuclideanSpace ℝ (Fin 6)))
        ≤ dist 0 (vec6 1 μ 0 0 0 (μ - 1)) := Metric.infDist_le_dist_of_mem hw0
      _ = Real.sqrt (2 - 2 * μ + 2 * μ ^ 2) := by rw [dist_zero_vec6]; congr 1; ring
  · refine (Metric.le_infDist (gwsBody nonlinearMarginGrasp μ).nonempty).mpr fun w hw ↦ ?_
    obtain ⟨hw0, hw5, hw1⟩ := hS hw
    rw [dist_zero_left, ← Real.sqrt_sq (norm_nonneg w)]
    refine Real.sqrt_le_sqrt ?_
    have hsq : 2 - 2 * μ + 2 * μ ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2 + w 5 ^ 2 := by
      rw [hw0, hw5]
      have hdiff : (1 / 2 - μ) ^ 2 ≤ (1 / 2 - w 1) ^ 2 := by
        nlinarith [sub_nonneg.mpr hμ1, sub_nonneg.mpr hw1]
      linarith
    have hle : w 0 ^ 2 + w 1 ^ 2 + w 5 ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← sum_sq_fin6_eq_norm_sq w]
      nlinarith [sq_nonneg (w 2), sq_nonneg (w 3), sq_nonneg (w 4)]
    exact hsq.trans hle

/-- Strict midpoint concavity of `μ ↦ ferrariCannyMargin nonlinearMarginGrasp μ` on `[0, 1/2]`. -/
theorem nonlinearMarginGrasp_strict_concave {x z : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) (hxz : x < z) :
    (ferrariCannyMargin nonlinearMarginGrasp x + ferrariCannyMargin nonlinearMarginGrasp z) / 2 <
      ferrariCannyMargin nonlinearMarginGrasp ((x + z) / 2) := by
  have hm : (x + z) / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩
  rw [ferrariCannyMargin_nonlinearMarginGrasp hx, ferrariCannyMargin_nonlinearMarginGrasp hz,
    ferrariCannyMargin_nonlinearMarginGrasp hm]
  set A : ℝ := 2 - 2 * x + 2 * x ^ 2
  set B : ℝ := 2 - 2 * z + 2 * z ^ 2
  set M : ℝ := 2 - 2 * ((x + z) / 2) + 2 * ((x + z) / 2) ^ 2
  have hA_pos : 0 < A := by dsimp [A]; nlinarith [sq_nonneg (x - 1 / 2)]
  have hB_pos : 0 < B := by dsimp [B]; nlinarith [sq_nonneg (z - 1 / 2)]
  have hM_pos : 0 < M := by dsimp [M]; nlinarith [sq_nonneg ((x + z) / 2 - 1 / 2)]
  set P : ℝ := 1 + x * z + (x - 1) * (z - 1)
  have hlag : A * B - P ^ 2 = 3 * (x - z) ^ 2 := by dsimp [A, B, P]; ring
  have hP_lt : P < Real.sqrt (A * B) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr hxz.ne)]
  have h4M : 4 * M = A + B + 2 * P := by dsimp [A, B, M, P]; ring
  have hsq : (2 * Real.sqrt M) ^ 2 < (Real.sqrt A + Real.sqrt B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM_pos.le, add_sq, Real.sq_sqrt hA_pos.le,
      Real.sq_sqrt hB_pos.le, mul_assoc, ← Real.sqrt_mul hA_pos.le]
    linarith
  have hlt : 2 * Real.sqrt M < Real.sqrt A + Real.sqrt B := by
    nlinarith [Real.sqrt_nonneg M, Real.sqrt_nonneg A, Real.sqrt_nonneg B]
  linarith

/-- On any nondegenerate subinterval `[a, b] ⊆ [0, 1/2]`,
`ferrariCannyMargin nonlinearMarginGrasp` is not affine (refuting piecewise linearity of
`μ ↦ ε(g, μ)`). -/
theorem nonlinearMarginGrasp_not_affineOn {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) :
    ¬ ∃ m c : ℝ, ∀ μ ∈ Set.Icc a b, ferrariCannyMargin nonlinearMarginGrasp μ = m * μ + c := by
  rintro ⟨m, c, haff⟩
  have ha_mem : a ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ha, hab.le.trans hb⟩
  have hb_mem : b ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ha.trans hab.le, hb⟩
  have hsc := nonlinearMarginGrasp_strict_concave ha_mem hb_mem hab
  have ha_eq := haff a ⟨le_rfl, hab.le⟩
  have hb_eq := haff b ⟨hab.le, le_rfl⟩
  have hm_eq := haff ((a + b) / 2) ⟨by linarith, by linarith⟩
  linarith

/-! ### 5. Convex-elbow grasp (`elbowGrasp`) -/

private noncomputable def elbowContacts : Fin 2 → ContactFrame
  | 0 => mkFrame 0 2 0 0 0 1 0 (-1) 0 1 0 0 (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)
  | 1 => mkFrame 3 3 0 0 1 0 0 0 1 1 0 0 (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)

/-- Two-contact grasp exhibiting a flat margin $-\sqrt{5}$ on $[0, 1/3]$ before rising to at least
$-\sqrt{2}$ at $\mu = 1$. -/
noncomputable def elbowGrasp : HardFingerGrasp 1 where
  nc := 2
  nc_pos := by decide
  ns := 2
  ns_pos := by decide
  contacts := elbowContacts
  handConfig := 0
  objectPose := SE3Pose.id
  com := 0
  unitTangent i j := match j with
    | 0 => (elbowContacts i).tangentX
    | 1 => -(elbowContacts i).tangentX
  unitTangent_mem_span i j := by
    fin_cases j
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
  norm_unitTangent i j := by
    fin_cases j <;> simp [(elbowContacts i).norm_tangentX]
  opp _ j := ![1, 0] j
  unitTangent_opp i j := by fin_cases j <;> simp

private lemma elbowGrasp_primitiveWrench (μ : ℝ) (i : Fin 2) (j : Fin 2) :
    primitiveWrench elbowGrasp μ (i, j) = match i, j with
      | 0, 0 => vec6 1 0 μ (2 * μ) 0 (-2)
      | 0, 1 => vec6 1 0 (-μ) (-2 * μ) 0 (-2)
      | 1, 0 => vec6 1 μ 0 0 0 (-3 + 3 * μ)
      | 1, 1 => vec6 1 (-μ) 0 0 0 (-3 - 3 * μ) := by
  rw [primitiveWrench_eq_add_smul, normalWrench_def, tangentialWrench_def]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [elbowGrasp, elbowContacts, mkFrame, sub_zero, vec3_neg, cross3_vec3,
      wrenchVec_vec3, vec6_smul, vec6_add] <;>
    (congr 1 <;> ring)

/-- On $\mu \in [0, 1/3]$, `ferrariCannyMargin elbowGrasp μ = -Real.sqrt 5`. -/
theorem ferrariCannyMargin_elbowGrasp_le {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    ferrariCannyMargin elbowGrasp μ = -Real.sqrt 5 := by
  rcases hμ with ⟨hμ0, hμ1⟩
  have hS : (gwsBody elbowGrasp μ : Set (EuclideanSpace ℝ (Fin 6))) ⊆
      {w | w 0 = 1 ∧ w 5 ≤ -2} := by
    refine forall_mem_gwsBody_of_convex ?_ fun (i : Fin 2) (j : Fin 2) ↦ ?_
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      refine ⟨?_, by nlinarith [hx.2, hy.2]⟩
      rw [hx.1, hy.1]; linear_combination hab
    · rw [elbowGrasp_primitiveWrench]
      fin_cases i <;> fin_cases j <;> dsimp <;> simp [vec6_0, vec6_5] <;> linarith
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin 6)) ∉
      (gwsBody elbowGrasp μ : Set (EuclideanSpace ℝ (Fin 6))) := by
    intro h0
    have h0' := hS h0
    simp only [Set.mem_ofPred_eq, PiLp.zero_apply] at h0'
    linarith
  rw [ferrariCannyMargin_eq_neg_infDist_of_zero_notMem _ _ h0_notMem]
  congr 1
  apply le_antisymm
  · have hmem : vec6 1 0 0 0 0 (-2) ∈ gwsBody elbowGrasp μ := by
      have hv0 : primitiveWrench elbowGrasp μ ((0 : Fin 2), (0 : Fin 2)) ∈
          gwsBody elbowGrasp μ := by
        rw [gwsBody_def]; exact ConvexBody.apply_mem_finRangeHullBody _ ((0 : Fin 2), (0 : Fin 2))
      have hv1 : primitiveWrench elbowGrasp μ ((0 : Fin 2), (1 : Fin 2)) ∈
          gwsBody elbowGrasp μ := by
        rw [gwsBody_def]; exact ConvexBody.apply_mem_finRangeHullBody _ ((0 : Fin 2), (1 : Fin 2))
      have hcomb := (gwsBody elbowGrasp μ).convex hv0 hv1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have heq : (1 / 2 : ℝ) • primitiveWrench elbowGrasp μ ((0 : Fin 2), (0 : Fin 2)) +
          (1 / 2 : ℝ) • primitiveWrench elbowGrasp μ ((0 : Fin 2), (1 : Fin 2)) =
          vec6 1 0 0 0 0 (-2) := by
        rw [elbowGrasp_primitiveWrench, elbowGrasp_primitiveWrench]
        dsimp; rw [vec6_smul, vec6_smul, vec6_add]; congr 1 <;> ring
      rwa [← heq]
    calc Metric.infDist 0 (gwsBody elbowGrasp μ : Set (EuclideanSpace ℝ (Fin 6)))
        ≤ dist 0 (vec6 1 0 0 0 0 (-2)) := Metric.infDist_le_dist_of_mem hmem
      _ = Real.sqrt 5 := by rw [dist_zero_vec6]; congr 1; norm_num
  · refine (Metric.le_infDist (gwsBody elbowGrasp μ).nonempty).mpr fun w hw ↦ ?_
    obtain ⟨hw0, hw5⟩ := hS hw
    rw [dist_zero_left, ← Real.sqrt_sq (norm_nonneg w)]
    refine Real.sqrt_le_sqrt ?_
    rw [← sum_sq_fin6_eq_norm_sq w, hw0]
    nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3), sq_nonneg (w 4)]

/-- At $\mu = 1$, `ferrariCannyMargin elbowGrasp 1` rises to at least $-\sqrt{2}$. -/
theorem ferrariCannyMargin_elbowGrasp_one_gt :
    -Real.sqrt 2 ≤ ferrariCannyMargin elbowGrasp 1 := by
  have hS : (gwsBody elbowGrasp 1 : Set (EuclideanSpace ℝ (Fin 6))) ⊆ {w | w 0 = 1} := by
    refine forall_mem_gwsBody_of_convex ?_ fun (i : Fin 2) (j : Fin 2) ↦ ?_
    · intro x hx y hy a b _ _ hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      rw [hx, hy]; linear_combination hab
    · rw [elbowGrasp_primitiveWrench]
      fin_cases i <;> fin_cases j <;> simp [vec6_0]
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin 6)) ∉
      (gwsBody elbowGrasp 1 : Set (EuclideanSpace ℝ (Fin 6))) := by
    intro h0
    have h0' := hS h0
    simp only [Set.mem_ofPred_eq, PiLp.zero_apply] at h0'
    norm_num at h0'
  rw [ferrariCannyMargin_eq_neg_infDist_of_zero_notMem _ _ h0_notMem, neg_le_neg_iff]
  have hv : primitiveWrench elbowGrasp 1 ((1 : Fin 2), (0 : Fin 2)) ∈ gwsBody elbowGrasp 1 := by
    rw [gwsBody_def]; exact ConvexBody.apply_mem_finRangeHullBody _ ((1 : Fin 2), (0 : Fin 2))
  calc Metric.infDist 0 (gwsBody elbowGrasp 1 : Set (EuclideanSpace ℝ (Fin 6)))
      ≤ dist 0 (primitiveWrench elbowGrasp 1 ((1 : Fin 2), (0 : Fin 2))) :=
        Metric.infDist_le_dist_of_mem hv
    _ = Real.sqrt 2 := by rw [elbowGrasp_primitiveWrench, dist_zero_vec6]; congr 1; norm_num

/-! ### 6. Parameterized atom counterexample family (`atomCounterexampleGrasp θ`) -/

private noncomputable def atomCounterexampleContacts (θ : ℝ) : Fin 1 → ContactFrame
  | 0 => mkFrame ((Real.sqrt (1 + θ ^ 2))⁻¹) 1 0 0 1 0 0 0 1 1 0 0
      (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- Single-contact parameterized grasp with contact at $((1 + \theta^2)^{-1/2}, 1, 0)$, normal
$(1, 0, 0)$, and tangents $\pm(0, 1, 0)$, whose margin is constant $-\sqrt{2}$ at $\mu = 0$ and
$-\sqrt{2 - (2 + \theta^2)^{-1}}$ at $\mu = 1$. -/
noncomputable def atomCounterexampleGrasp (θ : ℝ) : HardFingerGrasp 1 where
  nc := 1
  nc_pos := by decide
  ns := 2
  ns_pos := by decide
  contacts := atomCounterexampleContacts θ
  handConfig := 0
  objectPose := SE3Pose.id
  com := 0
  unitTangent i j := match j with
    | 0 => (atomCounterexampleContacts θ i).tangentX
    | 1 => -(atomCounterexampleContacts θ i).tangentX
  unitTangent_mem_span i j := by
    fin_cases j
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
  norm_unitTangent i j := by
    fin_cases j <;> simp [(atomCounterexampleContacts θ i).norm_tangentX]
  opp _ j := ![1, 0] j
  unitTangent_opp i j := by fin_cases j <;> simp

private lemma atomCounterexampleGrasp_primitiveWrench (θ μ : ℝ) (i : Fin 1) (j : Fin 2) :
    primitiveWrench (atomCounterexampleGrasp θ) μ (i, j) = match j with
      | 0 => vec6 1 μ 0 0 0 (μ * (Real.sqrt (1 + θ ^ 2))⁻¹ - 1)
      | 1 => vec6 1 (-μ) 0 0 0 (-μ * (Real.sqrt (1 + θ ^ 2))⁻¹ - 1) := by
  rw [primitiveWrench_eq_add_smul, normalWrench_def, tangentialWrench_def]
  fin_cases i; fin_cases j <;> dsimp <;>
    simp only [atomCounterexampleGrasp, atomCounterexampleContacts, mkFrame, sub_zero, vec3_neg,
      cross3_vec3, wrenchVec_vec3, vec6_smul, vec6_add] <;>
    (congr 1 <;> ring)

/-- At $\mu = 0$, `ferrariCannyMargin (atomCounterexampleGrasp θ) 0 = -Real.sqrt 2` for all
$\theta \in \mathbb{R}$. -/
theorem ferrariCannyMargin_atomCounterexampleGrasp_zero (θ : ℝ) :
    ferrariCannyMargin (atomCounterexampleGrasp θ) 0 = -Real.sqrt 2 := by
  have hS : (gwsBody (atomCounterexampleGrasp θ) 0 : Set (EuclideanSpace ℝ (Fin 6))) ⊆
      {w | w = vec6 1 0 0 0 0 (-1)} := by
    refine forall_mem_gwsBody_of_convex (convex_singleton _) fun (i : Fin 1) (j : Fin 2) ↦ ?_
    fin_cases i; dsimp
    rw [atomCounterexampleGrasp_primitiveWrench]
    fin_cases j <;> simp
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin 6)) ∉
      (gwsBody (atomCounterexampleGrasp θ) 0 : Set (EuclideanSpace ℝ (Fin 6))) := by
    intro h0
    have h0' := hS h0
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 6) ↦ w 0) h0'
    simp [vec6_0] at this
  rw [ferrariCannyMargin_eq_neg_infDist_of_zero_notMem _ _ h0_notMem]
  congr 1
  apply le_antisymm
  · have hv : vec6 1 0 0 0 0 (-1) ∈ gwsBody (atomCounterexampleGrasp θ) 0 := by
      have h := ConvexBody.apply_mem_finRangeHullBody
        (primitiveWrench (atomCounterexampleGrasp θ) 0) ((0 : Fin 1), (0 : Fin 2))
      rw [← gwsBody_def, atomCounterexampleGrasp_primitiveWrench] at h
      simpa using h
    calc Metric.infDist 0 (gwsBody (atomCounterexampleGrasp θ) 0 : Set (EuclideanSpace ℝ (Fin 6)))
        ≤ dist 0 (vec6 1 0 0 0 0 (-1)) := Metric.infDist_le_dist_of_mem hv
      _ = Real.sqrt 2 := by rw [dist_zero_vec6]; congr 1; norm_num
  · refine (Metric.le_infDist (gwsBody (atomCounterexampleGrasp θ) 0).nonempty).mpr fun w hw ↦ ?_
    have hweq : w = vec6 1 0 0 0 0 (-1) := hS hw
    rw [hweq, dist_zero_vec6]
    norm_num

/-- At $\mu = 1$, `ferrariCannyMargin (atomCounterexampleGrasp θ) 1` equals
$-\sqrt{2 - (2 + \theta^2)^{-1}}$ for every $\theta \in \mathbb{R}$. -/
theorem ferrariCannyMargin_atomCounterexampleGrasp_one (θ : ℝ) :
    ferrariCannyMargin (atomCounterexampleGrasp θ) 1 = -Real.sqrt (2 - (2 + θ ^ 2)⁻¹) := by
  let rθ : ℝ := Real.sqrt (1 + θ ^ 2)
  let c : ℝ := rθ⁻¹
  have hrθ_pos : 0 < rθ := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < c := inv_pos.mpr hrθ_pos
  have hc_sq : c ^ 2 = (1 + θ ^ 2)⁻¹ := by
    dsimp [c, rθ]; rw [inv_pow, Real.sq_sqrt (by positivity)]
  have h1c_pos : 0 < 1 + c ^ 2 := by positivity
  have hmin_eq : 2 - c ^ 2 / (1 + c ^ 2) = 2 - (2 + θ ^ 2)⁻¹ := by
    rw [hc_sq]
    have h1θ : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
    have h2θ : (2 + θ ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp; ring
  have hS : (gwsBody (atomCounterexampleGrasp θ) 1 : Set (EuclideanSpace ℝ (Fin 6))) ⊆
      {w | w 0 = 1 ∧ w 5 = c * w 1 - 1} := by
    refine forall_mem_gwsBody_of_convex ?_ fun (i : Fin 1) (j : Fin 2) ↦ ?_
    · intro x hx y hy a b _ _ hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      refine ⟨?_, ?_⟩
      · rw [hx.1, hy.1]; linear_combination hab
      · rw [hx.2, hy.2]; linear_combination -hab
    · fin_cases i; dsimp; rw [atomCounterexampleGrasp_primitiveWrench]
      fin_cases j <;> simp [c, rθ, vec6_0, vec6_1, vec6_5]
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin 6)) ∉
      (gwsBody (atomCounterexampleGrasp θ) 1 : Set (EuclideanSpace ℝ (Fin 6))) := by
    intro h0
    have h0' := hS h0
    simp only [Set.mem_ofPred_eq, PiLp.zero_apply] at h0'
    norm_num at h0'
  rw [ferrariCannyMargin_eq_neg_infDist_of_zero_notMem _ _ h0_notMem]
  congr 1
  apply le_antisymm
  · let s : ℝ := c / (1 + c ^ 2)
    have hs_pos : 0 < s := div_pos hc_pos h1c_pos
    have hs_lt : s < 1 := by
      rw [div_lt_one h1c_pos]
      have : c * 1 ≤ (c ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (c - 1)]
      nlinarith [sq_nonneg c]
    let α : ℝ := (1 + s) / 2
    have hα0 : 0 ≤ α := by dsimp [α]; linarith
    have hα1 : α ≤ 1 := by dsimp [α]; linarith
    have hv0 : primitiveWrench (atomCounterexampleGrasp θ) 1 ((0 : Fin 1), (0 : Fin 2)) ∈
        gwsBody (atomCounterexampleGrasp θ) 1 := by
      rw [gwsBody_def]; exact ConvexBody.apply_mem_finRangeHullBody _ ((0 : Fin 1), (0 : Fin 2))
    have hv1 : primitiveWrench (atomCounterexampleGrasp θ) 1 ((0 : Fin 1), (1 : Fin 2)) ∈
        gwsBody (atomCounterexampleGrasp θ) 1 := by
      rw [gwsBody_def]; exact ConvexBody.apply_mem_finRangeHullBody _ ((0 : Fin 1), (1 : Fin 2))
    have hcomb := (gwsBody (atomCounterexampleGrasp θ) 1).convex hv0 hv1 hα0
      (sub_nonneg.mpr hα1) (by ring)
    have hw_eq : α • primitiveWrench (atomCounterexampleGrasp θ) 1 ((0 : Fin 1), (0 : Fin 2)) +
        (1 - α) • primitiveWrench (atomCounterexampleGrasp θ) 1 ((0 : Fin 1), (1 : Fin 2)) =
        vec6 1 s 0 0 0 (c * s - 1) := by
      rw [atomCounterexampleGrasp_primitiveWrench, atomCounterexampleGrasp_primitiveWrench]
      dsimp; rw [vec6_smul, vec6_smul, vec6_add]; congr 1 <;> (dsimp [α, c, rθ]; ring)
    have hmem : vec6 1 s 0 0 0 (c * s - 1) ∈ gwsBody (atomCounterexampleGrasp θ) 1 := by
      rwa [← hw_eq]
    calc Metric.infDist 0 (gwsBody (atomCounterexampleGrasp θ) 1 : Set (EuclideanSpace ℝ (Fin 6)))
        ≤ dist 0 (vec6 1 s 0 0 0 (c * s - 1)) := Metric.infDist_le_dist_of_mem hmem
      _ = Real.sqrt (2 - (2 + θ ^ 2)⁻¹) := by
          rw [dist_zero_vec6, ← hmin_eq]; congr 1; dsimp [s]; field_simp; ring
  · refine (Metric.le_infDist (gwsBody (atomCounterexampleGrasp θ) 1).nonempty).mpr fun w hw ↦ ?_
    obtain ⟨hw0, hw5⟩ := hS hw
    rw [dist_zero_left, ← Real.sqrt_sq (norm_nonneg w)]
    refine Real.sqrt_le_sqrt ?_
    have hsq_le : 2 - (2 + θ ^ 2)⁻¹ ≤ w 0 ^ 2 + w 1 ^ 2 + w 5 ^ 2 := by
      rw [← hmin_eq, hw0, hw5]
      have hid : (1 + c ^ 2) * (1 ^ 2 + w 1 ^ 2 + (c * w 1 - 1) ^ 2) =
          ((1 + c ^ 2) * w 1 - c) ^ 2 + (1 + c ^ 2) * (2 - c ^ 2 / (1 + c ^ 2)) := by
        field_simp; ring
      have hnonneg : 0 ≤ ((1 + c ^ 2) * w 1 - c) ^ 2 := sq_nonneg _
      nlinarith
    have hle : w 0 ^ 2 + w 1 ^ 2 + w 5 ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← sum_sq_fin6_eq_norm_sq w]
      nlinarith [sq_nonneg (w 2), sq_nonneg (w 3), sq_nonneg (w 4)]
    exact hsq_le.trans hle

/-- At $\mu = 1$ and $\theta = 1$, $\theta \mapsto \varepsilon(g_\theta, 1)$ has nonzero
derivative $-(\sqrt{5/3})^{-1} / 9$. -/
theorem hasDerivAt_ferrariCannyMargin_atomCounterexampleGrasp_one :
    HasDerivAt (fun θ ↦ ferrariCannyMargin (atomCounterexampleGrasp θ) 1)
      (-((Real.sqrt (5 / 3))⁻¹ * (1 / 9))) 1 := by
  have heq : (fun θ ↦ ferrariCannyMargin (atomCounterexampleGrasp θ) 1) =
      fun θ ↦ -Real.sqrt (2 - (2 + θ ^ 2)⁻¹) :=
    funext ferrariCannyMargin_atomCounterexampleGrasp_one
  rw [heq]
  have h1 : HasDerivAt (fun θ : ℝ ↦ 2 + θ ^ 2) ((2 : ℕ) * (1 : ℝ) ^ (2 - 1)) 1 :=
    (hasDerivAt_pow 2 (1 : ℝ)).const_add 2
  have h2 : HasDerivAt (fun θ : ℝ ↦ (2 + θ ^ 2)⁻¹)
      (-((2 : ℕ) * (1 : ℝ) ^ (2 - 1)) / (2 + (1 : ℝ) ^ 2) ^ 2) 1 :=
    h1.inv (by norm_num)
  have h3 : HasDerivAt (fun θ : ℝ ↦ 2 - (2 + θ ^ 2)⁻¹)
      (-(-((2 : ℕ) * (1 : ℝ) ^ (2 - 1)) / (2 + (1 : ℝ) ^ 2) ^ 2)) 1 :=
    h2.const_sub 2
  have h4 := (h3.sqrt (by norm_num : (2 : ℝ) - (2 + (1 : ℝ) ^ 2)⁻¹ ≠ 0)).neg
  refine h4.congr_deriv ?_
  have hsqrt : Real.sqrt (2 - (2 + (1 : ℝ) ^ 2)⁻¹) = Real.sqrt (5 / 3) := by norm_num
  rw [hsqrt]
  have h53 : Real.sqrt (5 / 3) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h53]
  norm_num

end Papers.arxiv_2607_25049

end
