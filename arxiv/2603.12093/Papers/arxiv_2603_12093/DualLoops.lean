module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 2: Homology of loops", arXiv:2603.12093,
   https://arxiv.org/abs/2603.12093v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12093.CutsAndBenchmark
public import Papers.arxiv_2603_12093.StressBivectors

import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-!
# 4D Dual-Loop Bivector Areas and Rigid-Jointed 3D Frame Self-Stresses

This module connects the cellular 1-homology of structural multigraphs (`LoopHomology` and
`CutsAndBenchmark`) with the 4D exterior-algebraic wrench representation (`StressBivectors`) under
standard Lean axioms, following Allan McRobie, *A Complete Graphic Statics for Rigid-Jointed 3D
Frames. Part 2: Homology of loops* (`arXiv:2603.12093`).

1. **Homological bivector area of 1-cycles in 4D dual graphs**: `chainBivectorAt`, the Stokes
   basepoint-shift identity linking a shift $p_0 \mapsto q_0$ to `frameBoundary`, basepoint
   invariance on `loopCycleSubmodule`, `cycleBivectorArea`, `cycleForce`, `cycleTotalMoment`, the
   additive integral homomorphism `integralCycleBivectorArea`, and polygon-walk bridge lemmas for
   3-step and 4-step closed walks.
2. **Rigid-jointed 3D frame equilibrium and $6(e - v + 1)$ completeness**: `RigidFrameStressState`,
   bar equilibrium `IsBarEquilibrated`, total moment `totalMomentTail`, the equivalence between
   local nodal end-moment equilibrium and total-moment equilibrium with lever-arm moments,
   `RigidFrameSelfStress`, canonical linear equivalences
   `rigidFrameSelfStressCycleEquiv` and `rigidFrameSelfStressCutEquiv`, bar-wise evaluation on tree
   and non-tree bars, pentagon dual-loop realizability, and the $6(e - v + 1)$ dimension theorem.

Tree static determinacy and the Force Method affine decomposition are in `ForceMethod`, and purely
axial self-stresses with valence-4 uniqueness are in `AxialLoops`.

## Main declarations

* `Papers.arxiv_2603_12093.chainBivectorAt`, `Papers.arxiv_2603_12093.cycleBivectorArea`,
  `Papers.arxiv_2603_12093.cycleForce`, `Papers.arxiv_2603_12093.cycleTotalMoment`,
  `Papers.arxiv_2603_12093.integralCycleBivectorArea`
* `Papers.arxiv_2603_12093.RigidFrameStressState`,
  `Papers.arxiv_2603_12093.IsBarEquilibrated`, `Papers.arxiv_2603_12093.totalMomentTail`,
  `Papers.arxiv_2603_12093.vecBoundary`, `Papers.arxiv_2603_12093.nodalEndMomentSum`,
  `Papers.arxiv_2603_12093.RigidFrameSelfStress`
* `Papers.arxiv_2603_12093.rigidFrameSelfStressCycleEquiv`,
  `Papers.arxiv_2603_12093.rigidFrameSelfStressCutEquiv`,
  `Papers.arxiv_2603_12093.finrank_rigidFrameSelfStress_eq_of_connected`

## Source correspondence

Source file: `main.tex`:

* §2.1 (lines 110–145, Fig. 2–3): `chainBivectorAt`, `cycleBivectorArea`, `cycleForce`,
  `cycleTotalMoment`, `integralCycleBivectorArea`, `integralCycleBivectorArea_walkChain_three`,
  `integralCycleBivectorArea_walkChain_four`, `rigidFrameSelfStressCutEquiv`,
  `rigidFrameSelfStress_wrench_eq_sum_cutBivector`, `exists_pentagon_realizing_selfStress`.
* §2.2 (lines 157–194, Fig. 4): `RigidFrameStressState`, `IsBarEquilibrated`, `totalMomentTail`,
  `barInternalMomentAt`, `RigidFrameSelfStress`, `finrank_rigidFrameSelfStress_eq_cyclomatic`,
  `finrank_rigidFrameSelfStress_eq_of_connected`.

## Formalization Notes

None.
-/

public section

open Matrix Module
open scoped Graph TensorProduct

namespace Papers.arxiv_2603_12093

/-! ### 1. Homological Bivector Area of 1-Cycles in Embedded 4D Dual Graphs -/

section DualCycleBivectors

variable {V' E' : Type*}

/-- Anchored bivector area `½ ∑_e c(e) ((dualPos(tail e) - p₀) ∧ (dualPos(head e) - p₀))` of
a real 1-chain `c : G'.edgeSet →₀ ℝ` relative to `p₀ : Fin 4 → ℝ` for an embedded 4D dual
multigraph `dualPos : G'.vertexSet → (Fin 4 → ℝ)`. -/
noncomputable def chainBivectorAt {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) (p₀ : Fin 4 → ℝ) :
    (G'.edgeSet →₀ ℝ) →ₗ[ℝ] ⋀[ℝ]^2 (Fin 4 → ℝ) :=
  (1 / 2 : ℝ) • Finsupp.linearCombination ℝ
    (fun e : G'.edgeSet ↦ bivectorWedge (dualPos (o'.tail e) - p₀) (dualPos (o'.head e) - p₀))

/-- Unfolding identity for `chainBivectorAt`. -/
theorem chainBivectorAt_def {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) (p₀ : Fin 4 → ℝ) :
    chainBivectorAt o' dualPos p₀ = (1 / 2 : ℝ) • Finsupp.linearCombination ℝ
      (fun e : G'.edgeSet ↦
        bivectorWedge (dualPos (o'.tail e) - p₀) (dualPos (o'.head e) - p₀)) := by
  rw [chainBivectorAt]

/-- Evaluation of `chainBivectorAt` on a single scaled bar `Finsupp.single e r`. -/
@[simp, grind =]
theorem chainBivectorAt_single {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) (p₀ : Fin 4 → ℝ) (e : G'.edgeSet) (r : ℝ) :
    chainBivectorAt o' dualPos p₀ (Finsupp.single e r) =
      (1 / 2 : ℝ) • (r • bivectorWedge (dualPos (o'.tail e) - p₀) (dualPos (o'.head e) - p₀)) := by
  simp [chainBivectorAt]

/-- Evaluation of `chainBivectorAt` on a `stepChain o' ℝ h`. -/
theorem chainBivectorAt_stepChain {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) (p₀ : Fin 4 → ℝ)
    {e : E'} {x y : V'} (h : G'.IsLink e x y) :
    chainBivectorAt o' dualPos p₀ (stepChain o' ℝ h) =
      (1 / 2 : ℝ) • bivectorWedge (dualPos ⟨x, h.left_mem⟩ - p₀)
        (dualPos ⟨y, h.right_mem⟩ - p₀) := by
  classical
  let e' : G'.edgeSet := ⟨e, h.edge_mem⟩
  by_cases hdir : (o'.tail e').1 = x ∧ (o'.head e').1 = y
  · rw [stepChain_of_tail_eq_and_head_eq o' ℝ h hdir.1 hdir.2, chainBivectorAt_single, one_smul]
    have ht : o'.tail e' = ⟨x, h.left_mem⟩ := Subtype.ext hdir.1
    have hh : o'.head e' = ⟨y, h.right_mem⟩ := Subtype.ext hdir.2
    rw [ht, hh]
  · obtain ⟨hx, hy⟩ | ⟨hx, hy⟩ := (o'.isLink e').eq_and_eq_or_eq_and_eq h
    · exact (hdir ⟨hx, hy⟩).elim
    · rw [stepChain_of_not_tail_eq_and_head_eq o' ℝ h hdir, map_neg, chainBivectorAt_single,
        one_smul]
      have ht : o'.tail e' = ⟨y, h.right_mem⟩ := Subtype.ext hx
      have hh : o'.head e' = ⟨x, h.left_mem⟩ := Subtype.ext hy
      rw [ht, hh, ← smul_neg, bivectorWedge_swap, neg_neg]

/-- **Stokes basepoint-shift identity**: shifting the anchor point from `p₀` to `q₀` changes
`chainBivectorAt` by the wedge of `q₀ - p₀` with the `q₀`-anchored boundary displacement of `c`. -/
theorem chainBivectorAt_sub_chainBivectorAt {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) (p₀ q₀ : Fin 4 → ℝ) (c : G'.edgeSet →₀ ℝ) :
    chainBivectorAt o' dualPos p₀ c - chainBivectorAt o' dualPos q₀ c =
      (1 / 2 : ℝ) • bivectorWedge (q₀ - p₀)
        (Finsupp.linearCombination ℝ (fun v ↦ dualPos v - q₀) (frameBoundary o' ℝ c)) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, map_add, smul_add]
    calc
      (chainBivectorAt o' dualPos p₀ c₁ + chainBivectorAt o' dualPos p₀ c₂) -
          (chainBivectorAt o' dualPos q₀ c₁ + chainBivectorAt o' dualPos q₀ c₂) =
        (chainBivectorAt o' dualPos p₀ c₁ - chainBivectorAt o' dualPos q₀ c₁) +
          (chainBivectorAt o' dualPos p₀ c₂ - chainBivectorAt o' dualPos q₀ c₂) := by abel
      _ = _ := by rw [h₁, h₂]
  | single e r =>
    set u := dualPos (o'.tail e) - q₀
    set v := dualPos (o'.head e) - q₀
    set d := q₀ - p₀
    have hu : dualPos (o'.tail e) - p₀ = u + d := by simp only [u, d]; abel
    have hv : dualPos (o'.head e) - p₀ = v + d := by simp only [v, d]; abel
    have hL1 : chainBivectorAt o' dualPos p₀ (Finsupp.single e r) =
        (1 / 2 : ℝ) • (r • bivectorWedge (u + d) (v + d)) := by
      rw [chainBivectorAt_single, hu, hv]
    have hL2 : chainBivectorAt o' dualPos q₀ (Finsupp.single e r) =
        (1 / 2 : ℝ) • (r • bivectorWedge u v) := chainBivectorAt_single o' dualPos q₀ e r
    have hR : Finsupp.linearCombination ℝ (fun w ↦ dualPos w - q₀)
        (frameBoundary o' ℝ (Finsupp.single e r)) = r • v - r • u := by
      rw [frameBoundary_single, map_sub, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single]
    have hwedge : bivectorWedge (u + d) (v + d) =
        bivectorWedge u v + bivectorWedge d (v - u) := by
      simp only [map_add, LinearMap.add_apply, map_sub, bivectorWedge_self, add_zero]
      rw [bivectorWedge_swap u d]
      abel
    have hrhs : bivectorWedge d (r • v - r • u) = r • bivectorWedge d (v - u) := by
      simp [map_sub, map_smul, smul_sub]
    rw [hL1, hL2, hR, hwedge, hrhs, smul_add, smul_add]
    abel

/-- **Basepoint invariance on 1-cycles**: for every `z ∈ loopCycleSubmodule o' ℝ`,
`chainBivectorAt o' dualPos p₀ z.1` is independent of the anchor point `p₀`. -/
theorem chainBivectorAt_eq_of_mem_loopCycleSubmodule {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) (p₀ q₀ : Fin 4 → ℝ) (z : loopCycleSubmodule o' ℝ) :
    chainBivectorAt o' dualPos p₀ z.1 = chainBivectorAt o' dualPos q₀ z.1 := by
  have hbd : frameBoundary o' ℝ z.1 = 0 := (mem_loopCycleSubmodule_iff o' ℝ z.1).mp z.2
  have hdiff := chainBivectorAt_sub_chainBivectorAt o' dualPos p₀ q₀ z.1
  rw [hbd, map_zero, map_zero, smul_zero, sub_eq_zero] at hdiff
  exact hdiff

/-- Oriented 4D bivector area of a real 1-cycle `z ∈ loopCycleSubmodule o' ℝ` in an embedded dual
multigraph `dualPos : G'.vertexSet → (Fin 4 → ℝ)`. -/
noncomputable def cycleBivectorArea {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) :
    loopCycleSubmodule o' ℝ →ₗ[ℝ] ⋀[ℝ]^2 (Fin 4 → ℝ) :=
  (chainBivectorAt o' dualPos 0).comp (loopCycleSubmodule o' ℝ).subtype

/-- Unfolding identity for `cycleBivectorArea`. -/
theorem cycleBivectorArea_def {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) (z : loopCycleSubmodule o' ℝ) :
    cycleBivectorArea o' dualPos z = chainBivectorAt o' dualPos 0 z.1 := by
  rw [cycleBivectorArea]; rfl

/-- Evaluation of `cycleBivectorArea` using any anchor point `p₀ : Fin 4 → ℝ`. -/
theorem cycleBivectorArea_eq_chainBivectorAt {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) (p₀ : Fin 4 → ℝ) (z : loopCycleSubmodule o' ℝ) :
    cycleBivectorArea o' dualPos z = chainBivectorAt o' dualPos p₀ z.1 := by
  rw [cycleBivectorArea_def]
  exact chainBivectorAt_eq_of_mem_loopCycleSubmodule o' dualPos 0 p₀ z

/-- 3D force vector represented by the spatial bivector projections of a dual 1-cycle. -/
noncomputable def cycleForce {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) : loopCycleSubmodule o' ℝ →ₗ[ℝ] (Fin 3 → ℝ) :=
  forceProjection.comp (cycleBivectorArea o' dualPos)

/-- Unfolding identity for `cycleForce`. -/
@[simp, grind =]
theorem cycleForce_apply {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) (z : loopCycleSubmodule o' ℝ) :
    cycleForce o' dualPos z = forceProjection (cycleBivectorArea o' dualPos z) := by
  rw [cycleForce]; rfl

/-- 3D total-moment vector about the origin represented by the `h`-plane projections of a dual
1-cycle. -/
noncomputable def cycleTotalMoment {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) : loopCycleSubmodule o' ℝ →ₗ[ℝ] (Fin 3 → ℝ) :=
  momentProjection.comp (cycleBivectorArea o' dualPos)

/-- Unfolding identity for `cycleTotalMoment`. -/
@[simp, grind =]
theorem cycleTotalMoment_apply {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) (z : loopCycleSubmodule o' ℝ) :
    cycleTotalMoment o' dualPos z = momentProjection (cycleBivectorArea o' dualPos z) := by
  rw [cycleTotalMoment]; rfl

/-- Additive homomorphism casting an integral 1-cycle `z : integralLoopCycles o'` into ℝ and
computing its 4D dual bivector area. Homological relations `A = -Q + R + X` or `T₁ - T₂` in
`integralLoopCycles o'` transport directly to sums and differences of bivector areas. -/
noncomputable def integralCycleBivectorArea {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) :
    integralLoopCycles o' →+ ⋀[ℝ]^2 (Fin 4 → ℝ) where
  toFun z := cycleBivectorArea o' dualPos
    ⟨z.1.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero,
      mapRange_intCast_mem_loopCycleSubmodule o' ℝ z⟩
  map_zero' := by
    have hzero : (⟨(0 : integralLoopCycles o').1.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero,
        mapRange_intCast_mem_loopCycleSubmodule o' ℝ 0⟩ : loopCycleSubmodule o' ℝ) = 0 := by
      ext e; simp
    rw [hzero, map_zero]
  map_add' z₁ z₂ := by
    have hadd :
        (⟨(z₁ + z₂).1.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero,
          mapRange_intCast_mem_loopCycleSubmodule o' ℝ (z₁ + z₂)⟩ : loopCycleSubmodule o' ℝ) =
        ⟨z₁.1.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero,
          mapRange_intCast_mem_loopCycleSubmodule o' ℝ z₁⟩ +
        ⟨z₂.1.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero,
          mapRange_intCast_mem_loopCycleSubmodule o' ℝ z₂⟩ := by
      ext e; simp [Int.cast_add]
    rw [hadd, map_add]

@[simp]
theorem integralCycleBivectorArea_apply {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) (z : integralLoopCycles o') :
    integralCycleBivectorArea o' dualPos z =
      cycleBivectorArea o' dualPos
        ⟨z.1.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero,
          mapRange_intCast_mem_loopCycleSubmodule o' ℝ z⟩ := by
  rw [integralCycleBivectorArea]; rfl

private theorem walkChain_mapRange_intCast {G' : Graph V' E'} (o' : G'.Orientation)
    {x y : V'} (w : G'.Walk x y) :
    (walkChain o' ℤ w).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero = walkChain o' ℝ w := by
  classical
  induction w with
  | nil => simp
  | @cons u v z e h p ih =>
    rw [walkChain_cons, walkChain_cons, Finsupp.mapRange_add (fun a b ↦ Int.cast_add a b), ih]
    congr 1
    by_cases hdir : (o'.tail ⟨e, h.edge_mem⟩).1 = u ∧ (o'.head ⟨e, h.edge_mem⟩).1 = v
    · rw [stepChain_of_tail_eq_and_head_eq o' ℤ h hdir.1 hdir.2,
        stepChain_of_tail_eq_and_head_eq o' ℝ h hdir.1 hdir.2]
      ext f; simp [Finsupp.single_apply]
    · rw [stepChain_of_not_tail_eq_and_head_eq o' ℤ h hdir,
        stepChain_of_not_tail_eq_and_head_eq o' ℝ h hdir]
      ext f; simp [Finsupp.single_apply]

/-- **Triangle polygon-walk bridge**: the 4D bivector area of a closed 3-step walk
`v₀ → v₁ → v₂ → v₀` in `integralLoopCycles o'` equals `polygonBivectorArea` of the dual
triangle `[dualPos v₀, dualPos v₁, dualPos v₂]`. -/
theorem integralCycleBivectorArea_walkChain_three {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) {v₀ v₁ v₂ : V'} {e₀ e₁ e₂ : E'}
    (h₀ : G'.IsLink e₀ v₀ v₁) (h₁ : G'.IsLink e₁ v₁ v₂) (h₂ : G'.IsLink e₂ v₂ v₀) :
    let w : G'.Walk v₀ v₀ := .cons e₀ h₀ (.cons e₁ h₁ (.cons e₂ h₂ .nil))
    integralCycleBivectorArea o' dualPos
        ⟨walkChain o' ℤ w, walkChain_mem_loopCycleSubmodule o' ℤ w⟩ =
      polygonBivectorArea ⟨![dualPos ⟨v₀, h₀.left_mem⟩, dualPos ⟨v₁, h₁.left_mem⟩,
        dualPos ⟨v₂, h₂.left_mem⟩]⟩ := by
  intro w
  set p₀ : Fin 4 → ℝ := dualPos ⟨v₀, h₀.left_mem⟩
  rw [integralCycleBivectorArea_apply, cycleBivectorArea_eq_chainBivectorAt o' dualPos p₀]
  have hcast : (⟨(walkChain o' ℤ w).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero,
      mapRange_intCast_mem_loopCycleSubmodule o' ℝ
        ⟨walkChain o' ℤ w, walkChain_mem_loopCycleSubmodule o' ℤ w⟩⟩ :
      loopCycleSubmodule o' ℝ).1 = walkChain o' ℝ w := walkChain_mapRange_intCast o' w
  rw [hcast]
  simp only [w, walkChain_cons, walkChain_nil, add_zero, map_add,
    chainBivectorAt_stepChain o' dualPos p₀]
  have hstep₀ : (1 / 2 : ℝ) • bivectorWedge (dualPos ⟨v₀, h₀.left_mem⟩ - p₀)
      (dualPos ⟨v₁, h₀.right_mem⟩ - p₀) = 0 := by
    have : dualPos ⟨v₀, h₀.left_mem⟩ - p₀ = 0 := sub_self p₀
    rw [this, map_zero, LinearMap.zero_apply, smul_zero]
  have hstep₂ : (1 / 2 : ℝ) • bivectorWedge (dualPos ⟨v₂, h₂.left_mem⟩ - p₀)
      (dualPos ⟨v₀, h₂.right_mem⟩ - p₀) = 0 := by
    have : dualPos ⟨v₀, h₂.right_mem⟩ - p₀ = 0 := sub_self p₀
    rw [this, LinearMap.map_zero, smul_zero]
  have h21 : dualPos ⟨v₂, h₁.right_mem⟩ = dualPos ⟨v₂, h₂.left_mem⟩ := rfl
  calc
    (1 / 2 : ℝ) • bivectorWedge (dualPos ⟨v₀, h₀.left_mem⟩ - p₀)
          (dualPos ⟨v₁, h₀.right_mem⟩ - p₀) +
        ((1 / 2 : ℝ) • bivectorWedge (dualPos ⟨v₁, h₁.left_mem⟩ - p₀)
          (dualPos ⟨v₂, h₁.right_mem⟩ - p₀) +
        (1 / 2 : ℝ) • bivectorWedge (dualPos ⟨v₂, h₂.left_mem⟩ - p₀)
          (dualPos ⟨v₀, h₂.right_mem⟩ - p₀)) =
      0 + ((1 / 2 : ℝ) • bivectorWedge (dualPos ⟨v₁, h₁.left_mem⟩ - p₀)
          (dualPos ⟨v₂, h₂.left_mem⟩ - p₀) + 0) := by
        rw [hstep₀, hstep₂, h21]
    _ = polygonBivectorArea ⟨![p₀, dualPos ⟨v₁, h₁.left_mem⟩, dualPos ⟨v₂, h₂.left_mem⟩]⟩ := by
        rw [zero_add, add_zero, polygonBivectorArea_three]; rfl

/-- **Quadrilateral polygon-walk bridge**: the 4D bivector area of a closed 4-step walk
`v₀ → v₁ → v₂ → v₃ → v₀` in `integralLoopCycles o'` equals `polygonBivectorArea` of the dual
quadrilateral `[dualPos v₀, dualPos v₁, dualPos v₂, dualPos v₃]`. -/
theorem integralCycleBivectorArea_walkChain_four {G' : Graph V' E'} (o' : G'.Orientation)
    (dualPos : G'.vertexSet → (Fin 4 → ℝ)) {v₀ v₁ v₂ v₃ : V'} {e₀ e₁ e₂ e₃ : E'}
    (h₀ : G'.IsLink e₀ v₀ v₁) (h₁ : G'.IsLink e₁ v₁ v₂)
    (h₂ : G'.IsLink e₂ v₂ v₃) (h₃ : G'.IsLink e₃ v₃ v₀) :
    let w : G'.Walk v₀ v₀ := .cons e₀ h₀ (.cons e₁ h₁ (.cons e₂ h₂ (.cons e₃ h₃ .nil)))
    integralCycleBivectorArea o' dualPos
        ⟨walkChain o' ℤ w, walkChain_mem_loopCycleSubmodule o' ℤ w⟩ =
      polygonBivectorArea ⟨![dualPos ⟨v₀, h₀.left_mem⟩, dualPos ⟨v₁, h₁.left_mem⟩,
        dualPos ⟨v₂, h₂.left_mem⟩, dualPos ⟨v₃, h₃.left_mem⟩]⟩ := by
  intro w
  set p₀ : Fin 4 → ℝ := dualPos ⟨v₀, h₀.left_mem⟩
  rw [integralCycleBivectorArea_apply, cycleBivectorArea_eq_chainBivectorAt o' dualPos p₀]
  have hcast : (⟨(walkChain o' ℤ w).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero,
      mapRange_intCast_mem_loopCycleSubmodule o' ℝ
        ⟨walkChain o' ℤ w, walkChain_mem_loopCycleSubmodule o' ℤ w⟩⟩ :
      loopCycleSubmodule o' ℝ).1 = walkChain o' ℝ w := walkChain_mapRange_intCast o' w
  rw [hcast]
  simp only [w, walkChain_cons, walkChain_nil, add_zero, map_add,
    chainBivectorAt_stepChain o' dualPos p₀]
  set q₁ := dualPos ⟨v₁, h₁.left_mem⟩ - p₀
  set q₂ := dualPos ⟨v₂, h₂.left_mem⟩ - p₀
  set q₃ := dualPos ⟨v₃, h₃.left_mem⟩ - p₀
  have hstep₀ : (1 / 2 : ℝ) • bivectorWedge (dualPos ⟨v₀, h₀.left_mem⟩ - p₀)
      (dualPos ⟨v₁, h₀.right_mem⟩ - p₀) = 0 := by
    have : dualPos ⟨v₀, h₀.left_mem⟩ - p₀ = 0 := sub_self p₀
    rw [this, map_zero, LinearMap.zero_apply, smul_zero]
  have hstep₃ : (1 / 2 : ℝ) • bivectorWedge (dualPos ⟨v₃, h₃.left_mem⟩ - p₀)
      (dualPos ⟨v₀, h₃.right_mem⟩ - p₀) = 0 := by
    have : dualPos ⟨v₀, h₃.right_mem⟩ - p₀ = 0 := sub_self p₀
    rw [this, LinearMap.map_zero, smul_zero]
  have hfour : polygonBivectorArea ⟨![p₀, dualPos ⟨v₁, h₁.left_mem⟩, dualPos ⟨v₂, h₂.left_mem⟩,
      dualPos ⟨v₃, h₃.left_mem⟩]⟩ = (1 / 2 : ℝ) • bivectorWedge q₂ (q₃ - q₁) := by
    rw [polygonBivectorArea_four]
    have h20 : dualPos ⟨v₂, h₂.left_mem⟩ - p₀ = q₂ := rfl
    have h31 : dualPos ⟨v₃, h₃.left_mem⟩ - dualPos ⟨v₁, h₁.left_mem⟩ = q₃ - q₁ := by
      simp only [q₃, q₁, p₀]; abel
    change (1 / 2 : ℝ) • bivectorWedge (dualPos ⟨v₂, h₂.left_mem⟩ - p₀)
      (dualPos ⟨v₃, h₃.left_mem⟩ - dualPos ⟨v₁, h₁.left_mem⟩) = _
    rw [h20, h31]
  calc
    (1 / 2 : ℝ) • bivectorWedge (dualPos ⟨v₀, h₀.left_mem⟩ - p₀)
          (dualPos ⟨v₁, h₀.right_mem⟩ - p₀) +
        ((1 / 2 : ℝ) • bivectorWedge (dualPos ⟨v₁, h₁.left_mem⟩ - p₀)
          (dualPos ⟨v₂, h₁.right_mem⟩ - p₀) +
        ((1 / 2 : ℝ) • bivectorWedge (dualPos ⟨v₂, h₂.left_mem⟩ - p₀)
          (dualPos ⟨v₃, h₂.right_mem⟩ - p₀) +
        (1 / 2 : ℝ) • bivectorWedge (dualPos ⟨v₃, h₃.left_mem⟩ - p₀)
          (dualPos ⟨v₀, h₃.right_mem⟩ - p₀))) =
      (1 / 2 : ℝ) • (bivectorWedge q₁ q₂ + bivectorWedge q₂ q₃) := by
        rw [hstep₀, hstep₃, zero_add, add_zero]
        change (1 / 2 : ℝ) • bivectorWedge q₁ q₂ + (1 / 2 : ℝ) • bivectorWedge q₂ q₃ = _
        rw [smul_add]
    _ = (1 / 2 : ℝ) • bivectorWedge q₂ (q₃ - q₁) := by
        congr 1; rw [bivectorWedge_swap q₂ q₁]; symm; rw [map_sub]; abel
    _ = _ := hfour.symm

end DualCycleBivectors

/-! ### 2. Rigid-Jointed 3D Frame Equilibrium, Completeness, and 6(e - v + 1) Dimension -/

section RigidFrameEquilibrium

variable {V E : Type*}

/-- Finitely supported bar force and end-moment stress state on a 3D frame multigraph
`G : Graph V E`. Each bar `e` carries a force vector `force e` (from tail to head on the positive
cut face) together with local bending/torsional moments `momentTail e` and `momentHead e` at its
tail and head ends. -/
@[ext]
structure RigidFrameStressState (G : Graph V E) : Type _ where
  /-- Finitely supported internal bar force vectors `G.edgeSet →₀ (Fin 3 → ℝ)`. -/
  force : G.edgeSet →₀ (Fin 3 → ℝ)
  /-- Finitely supported bar end-moment vectors at the tail nodes `G.edgeSet →₀ (Fin 3 → ℝ)`. -/
  momentTail : G.edgeSet →₀ (Fin 3 → ℝ)
  /-- Finitely supported bar end-moment vectors at the head nodes `G.edgeSet →₀ (Fin 3 → ℝ)`. -/
  momentHead : G.edgeSet →₀ (Fin 3 → ℝ)

namespace RigidFrameStressState

variable {G : Graph V E}

noncomputable instance : Zero (RigidFrameStressState G) := ⟨⟨0, 0, 0⟩⟩
noncomputable instance : Add (RigidFrameStressState G) :=
  ⟨fun s₁ s₂ ↦
    ⟨s₁.force + s₂.force, s₁.momentTail + s₂.momentTail, s₁.momentHead + s₂.momentHead⟩⟩
noncomputable instance : Neg (RigidFrameStressState G) :=
  ⟨fun s ↦ ⟨-s.force, -s.momentTail, -s.momentHead⟩⟩
noncomputable instance : Sub (RigidFrameStressState G) :=
  ⟨fun s₁ s₂ ↦
    ⟨s₁.force - s₂.force, s₁.momentTail - s₂.momentTail, s₁.momentHead - s₂.momentHead⟩⟩
noncomputable instance : SMul ℕ (RigidFrameStressState G) :=
  ⟨fun n s ↦ ⟨n • s.force, n • s.momentTail, n • s.momentHead⟩⟩
noncomputable instance : SMul ℤ (RigidFrameStressState G) :=
  ⟨fun n s ↦ ⟨n • s.force, n • s.momentTail, n • s.momentHead⟩⟩
noncomputable instance : SMul ℝ (RigidFrameStressState G) :=
  ⟨fun r s ↦ ⟨r • s.force, r • s.momentTail, r • s.momentHead⟩⟩

@[simp] theorem zero_force : (0 : RigidFrameStressState G).force = 0 := rfl
@[simp] theorem zero_momentTail : (0 : RigidFrameStressState G).momentTail = 0 := rfl
@[simp] theorem zero_momentHead : (0 : RigidFrameStressState G).momentHead = 0 := rfl
@[simp] theorem add_force (s₁ s₂ : RigidFrameStressState G) :
    (s₁ + s₂).force = s₁.force + s₂.force := rfl
@[simp] theorem add_momentTail (s₁ s₂ : RigidFrameStressState G) :
    (s₁ + s₂).momentTail = s₁.momentTail + s₂.momentTail := rfl
@[simp] theorem add_momentHead (s₁ s₂ : RigidFrameStressState G) :
    (s₁ + s₂).momentHead = s₁.momentHead + s₂.momentHead := rfl
@[simp] theorem neg_force (s : RigidFrameStressState G) : (-s).force = -s.force := rfl
@[simp] theorem neg_momentTail (s : RigidFrameStressState G) :
    (-s).momentTail = -s.momentTail := rfl
@[simp] theorem neg_momentHead (s : RigidFrameStressState G) :
    (-s).momentHead = -s.momentHead := rfl
@[simp] theorem sub_force (s₁ s₂ : RigidFrameStressState G) :
    (s₁ - s₂).force = s₁.force - s₂.force := rfl
@[simp] theorem sub_momentTail (s₁ s₂ : RigidFrameStressState G) :
    (s₁ - s₂).momentTail = s₁.momentTail - s₂.momentTail := rfl
@[simp] theorem sub_momentHead (s₁ s₂ : RigidFrameStressState G) :
    (s₁ - s₂).momentHead = s₁.momentHead - s₂.momentHead := rfl
@[simp] theorem nsmul_force (n : ℕ) (s : RigidFrameStressState G) :
    (n • s).force = n • s.force := rfl
@[simp] theorem nsmul_momentTail (n : ℕ) (s : RigidFrameStressState G) :
    (n • s).momentTail = n • s.momentTail := rfl
@[simp] theorem nsmul_momentHead (n : ℕ) (s : RigidFrameStressState G) :
    (n • s).momentHead = n • s.momentHead := rfl
@[simp] theorem zsmul_force (n : ℤ) (s : RigidFrameStressState G) :
    (n • s).force = n • s.force := rfl
@[simp] theorem zsmul_momentTail (n : ℤ) (s : RigidFrameStressState G) :
    (n • s).momentTail = n • s.momentTail := rfl
@[simp] theorem zsmul_momentHead (n : ℤ) (s : RigidFrameStressState G) :
    (n • s).momentHead = n • s.momentHead := rfl
@[simp] theorem smul_force (r : ℝ) (s : RigidFrameStressState G) :
    (r • s).force = r • s.force := rfl
@[simp] theorem smul_momentTail (r : ℝ) (s : RigidFrameStressState G) :
    (r • s).momentTail = r • s.momentTail := rfl
@[simp] theorem smul_momentHead (r : ℝ) (s : RigidFrameStressState G) :
    (r • s).momentHead = r • s.momentHead := rfl

noncomputable instance : AddCommGroup (RigidFrameStressState G) where
  add_assoc s₁ s₂ s₃ := by ext <;> simp [add_assoc]
  zero_add s := by ext <;> simp
  add_zero s := by ext <;> simp
  nsmul n s := n • s
  nsmul_zero s := by ext <;> simp
  nsmul_succ n s := by ext <;> simp [add_smul]
  zsmul n s := n • s
  zsmul_zero' s := by ext <;> simp
  zsmul_succ' n s := by ext <;> simp [add_smul]
  zsmul_neg' n s := by ext <;> simp [Int.negSucc_eq, add_smul]
  neg_add_cancel s := by ext <;> simp
  add_comm s₁ s₂ := by ext <;> simp [add_comm]
  sub_eq_add_neg s₁ s₂ := by ext <;> simp [sub_eq_add_neg]

noncomputable instance : Module ℝ (RigidFrameStressState G) where
  one_smul s := by ext <;> simp
  mul_smul r₁ r₂ s := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r s₁ s₂ := by ext <;> simp [smul_add]
  add_smul r₁ r₂ s := by ext <;> simp [add_smul]
  zero_smul s := by ext <;> simp

end RigidFrameStressState

/-- Static bar-moment equilibrium condition on a rigid-jointed frame embedded at
`pos : G.vertexSet → (Fin 3 → ℝ)` with orientation `o`: for every bar `e`, the head moment,
tail moment, and lever-arm couple balance as
`s.momentHead e - s.momentTail e + (pos (o.head e) - pos (o.tail e)) ⨯₃ s.force e = 0`. -/
def IsBarEquilibrated {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation)
    (s : RigidFrameStressState G) : Prop :=
  ∀ e : G.edgeSet,
    s.momentHead e - s.momentTail e + (pos (o.head e) - pos (o.tail e)) ⨯₃ s.force e = 0

/-- Unfolding identity for `IsBarEquilibrated`. -/
theorem isBarEquilibrated_def {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) (s : RigidFrameStressState G) :
    IsBarEquilibrated pos o s ↔ ∀ e : G.edgeSet,
      s.momentHead e - s.momentTail e + (pos (o.head e) - pos (o.tail e)) ⨯₃ s.force e = 0 :=
  by rfl

/-- Equivalent conservation form of bar equilibrium: the total moment about the origin is constant
along each bar
(`momentHead e + pos (head e) ⨯₃ force e = momentTail e + pos (tail e) ⨯₃ force e`). -/
theorem isBarEquilibrated_iff_totalMoment_eq {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) (s : RigidFrameStressState G) :
    IsBarEquilibrated pos o s ↔ ∀ e : G.edgeSet,
      s.momentHead e + pos (o.head e) ⨯₃ s.force e =
        s.momentTail e + pos (o.tail e) ⨯₃ s.force e := by
  refine forall_congr' fun e ↦ ?_
  rw [map_sub, LinearMap.sub_apply]
  constructor <;> intro h
  · rw [← sub_eq_zero]
    calc
      (s.momentHead e + pos (o.head e) ⨯₃ s.force e) -
          (s.momentTail e + pos (o.tail e) ⨯₃ s.force e) =
        s.momentHead e - s.momentTail e +
          (pos (o.head e) ⨯₃ s.force e - pos (o.tail e) ⨯₃ s.force e) := by abel
      _ = 0 := h
  · calc
      s.momentHead e - s.momentTail e +
          (pos (o.head e) ⨯₃ s.force e - pos (o.tail e) ⨯₃ s.force e) =
        (s.momentHead e + pos (o.head e) ⨯₃ s.force e) -
          (s.momentTail e + pos (o.tail e) ⨯₃ s.force e) := by abel
      _ = 0 := sub_eq_zero.mpr h

/-- Finitely supported lever-arm moment map `(e ↦ p e ⨯₃ f e)` defined on vector-valued chains. -/
noncomputable def leverArmMomentMap {ι : Type*} (p : ι → (Fin 3 → ℝ)) :
    (ι →₀ (Fin 3 → ℝ)) →ₗ[ℝ] (ι →₀ (Fin 3 → ℝ)) :=
  Finsupp.lsum ℝ fun i ↦ (Finsupp.lsingle i).comp (crossProduct (p i))

@[simp, grind =]
theorem leverArmMomentMap_apply {ι : Type*} (p : ι → (Fin 3 → ℝ))
    (f : ι →₀ (Fin 3 → ℝ)) (i : ι) :
    leverArmMomentMap p f i = p i ⨯₃ f i := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single j v =>
    rw [leverArmMomentMap, Finsupp.lsum_single, LinearMap.comp_apply, Finsupp.lsingle_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hij)]

/-- Finitely supported bar total-moment vector about the origin evaluated at each bar's tail,
`e ↦ s.momentTail e + pos (o.tail e) ⨯₃ s.force e`. -/
noncomputable def totalMomentTail {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) : RigidFrameStressState G →ₗ[ℝ] (G.edgeSet →₀ (Fin 3 → ℝ)) where
  toFun s := s.momentTail + leverArmMomentMap (fun e ↦ pos (o.tail e)) s.force
  map_add' s₁ s₂ := by simp only [RigidFrameStressState.add_momentTail,
    RigidFrameStressState.add_force, map_add]; abel
  map_smul' r s := by simp only [RigidFrameStressState.smul_momentTail,
    RigidFrameStressState.smul_force, map_smul, RingHom.id_apply, smul_add]

@[simp, grind =]
theorem totalMomentTail_apply {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) (s : RigidFrameStressState G) (e : G.edgeSet) :
    totalMomentTail pos o s e = s.momentTail e + pos (o.tail e) ⨯₃ s.force e := by
  change (s.momentTail + leverArmMomentMap (fun e ↦ pos (o.tail e)) s.force) e = _
  simp

/-- Under `IsBarEquilibrated pos o s`, `totalMomentTail` also equals the head total moment
`s.momentHead e + pos (o.head e) ⨯₃ s.force e`. -/
theorem totalMomentTail_eq_head {G : Graph V E} {pos : G.vertexSet → (Fin 3 → ℝ)}
    {o : G.Orientation} {s : RigidFrameStressState G} (hbar : IsBarEquilibrated pos o s)
    (e : G.edgeSet) :
    totalMomentTail pos o s e = s.momentHead e + pos (o.head e) ⨯₃ s.force e := by
  rw [totalMomentTail_apply, (isBarEquilibrated_iff_totalMoment_eq pos o s).mp hbar e]

/-- Internal bending/torsional moment at a spatial point `x : Fin 3 → ℝ` along bar `e`, given by
`totalMomentTail pos o s e - x ⨯₃ s.force e`. -/
noncomputable def barInternalMomentAt {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) (s : RigidFrameStressState G) (e : G.edgeSet) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  totalMomentTail pos o s e - x ⨯₃ s.force e

@[simp]
theorem barInternalMomentAt_tail {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) (s : RigidFrameStressState G) (e : G.edgeSet) :
    barInternalMomentAt pos o s e (pos (o.tail e)) = s.momentTail e := by
  rw [barInternalMomentAt, totalMomentTail_apply]
  exact add_sub_cancel_right (s.momentTail e) _

@[simp]
theorem barInternalMomentAt_head {G : Graph V E} {pos : G.vertexSet → (Fin 3 → ℝ)}
    {o : G.Orientation} {s : RigidFrameStressState G} (hbar : IsBarEquilibrated pos o s)
    (e : G.edgeSet) :
    barInternalMomentAt pos o s e (pos (o.head e)) = s.momentHead e := by
  simp [barInternalMomentAt, totalMomentTail_eq_head hbar e]

/-- Vector-valued cellular 1-boundary map sending a bar vector field `f : G.edgeSet →₀ M` to
`∑_e (single (o.head e) (f e) - single (o.tail e) (f e))` in `G.vertexSet →₀ M`. -/
noncomputable def vecBoundary {G : Graph V E} (o : G.Orientation) (M : Type*)
    [AddCommGroup M] [Module ℝ M] : (G.edgeSet →₀ M) →ₗ[ℝ] (G.vertexSet →₀ M) :=
  Finsupp.lsum ℝ fun e ↦ Finsupp.lsingle (o.head e) - Finsupp.lsingle (o.tail e)

/-- Unfolding characterization of `vecBoundary`. -/
theorem vecBoundary_def {G : Graph V E} (o : G.Orientation) (M : Type*)
    [AddCommGroup M] [Module ℝ M] :
    vecBoundary o M =
      Finsupp.lsum ℝ
        (fun e : G.edgeSet ↦ Finsupp.lsingle (o.head e) - Finsupp.lsingle (o.tail e)) := by
  rw [vecBoundary]

@[simp, grind =]
theorem vecBoundary_single {G : Graph V E} (o : G.Orientation) (M : Type*)
    [AddCommGroup M] [Module ℝ M] (e : G.edgeSet) (w : M) :
    vecBoundary o M (Finsupp.single e w) =
      Finsupp.single (o.head e) w - Finsupp.single (o.tail e) w := by
  simp [vecBoundary, Finsupp.lsum_single]

/-- Conservation of total nodal vector sum: `(vecBoundary o M f).sum (fun _ w ↦ w) = 0`. -/
@[simp]
theorem sum_vecBoundary_eq_zero {G : Graph V E} (o : G.Orientation) (M : Type*)
    [AddCommGroup M] [Module ℝ M] (f : G.edgeSet →₀ M) :
    (vecBoundary o M f).sum (fun _ w ↦ w) = 0 := by
  classical
  let aug : (G.vertexSet →₀ M) →ₗ[ℝ] M := Finsupp.lsum ℝ (fun _ ↦ LinearMap.id)
  have haug_def : ∀ g : G.vertexSet →₀ M, aug g = g.sum (fun _ w ↦ w) := by
    intro g
    rw [Finsupp.lsum_apply]
    rfl
  rw [← haug_def]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single e w =>
    rw [vecBoundary_single, map_sub, haug_def, haug_def,
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, sub_self]

/-- Local nodal end-moment balance operator summing `s.momentHead e` at `o.head e` minus
`s.momentTail e` at `o.tail e` for each bar `e`. -/
noncomputable def nodalEndMomentSum {G : Graph V E} (o : G.Orientation) :
    RigidFrameStressState G →ₗ[ℝ] (G.vertexSet →₀ (Fin 3 → ℝ)) where
  toFun s := Finsupp.lsum ℝ (fun e : G.edgeSet ↦ Finsupp.lsingle (o.head e)) s.momentHead -
    Finsupp.lsum ℝ (fun e : G.edgeSet ↦ Finsupp.lsingle (o.tail e)) s.momentTail
  map_add' s₁ s₂ := by
    simp only [RigidFrameStressState.add_momentHead, RigidFrameStressState.add_momentTail, map_add]
    abel_nf
  map_smul' r s := by
    simp only [RigidFrameStressState.smul_momentHead, RigidFrameStressState.smul_momentTail,
      RingHom.id_apply]
    rw [LinearMap.map_smul, LinearMap.map_smul, smul_sub]

/-- Explicit expansion of `nodalEndMomentSum`. -/
theorem nodalEndMomentSum_eq {G : Graph V E} (o : G.Orientation) (s : RigidFrameStressState G) :
    nodalEndMomentSum o s =
      Finsupp.lsum ℝ (fun e : G.edgeSet ↦ Finsupp.lsingle (R := ℝ) (o.head e)) s.momentHead -
        Finsupp.lsum ℝ (fun e : G.edgeSet ↦ Finsupp.lsingle (R := ℝ) (o.tail e)) s.momentTail := by
  rw [nodalEndMomentSum]; rfl

/-- Helper single-bar reduction for `nodalEndMomentSum`. -/
theorem nodalEndMomentSum_apply_single_bars {G : Graph V E} (o : G.Orientation)
    (e : G.edgeSet) (f mt mh : Fin 3 → ℝ) :
    nodalEndMomentSum o ⟨Finsupp.single e f, Finsupp.single e mt, Finsupp.single e mh⟩ =
      Finsupp.single (o.head e) mh - Finsupp.single (o.tail e) mt := by
  change Finsupp.lsum ℝ (fun e ↦ Finsupp.lsingle (o.head e)) (Finsupp.single e mh) -
    Finsupp.lsum ℝ (fun e ↦ Finsupp.lsingle (o.tail e)) (Finsupp.single e mt) = _
  simp [Finsupp.lsum_single]

/-- **Key Equilibrium Equivalence Theorem**: under bar equilibrium `IsBarEquilibrated pos o s`,
nodal force and local end-moment balance `(vecBoundary o (Fin 3 → ℝ) s.force = P_ext ∧
nodalEndMomentSum o s = Q_ext)` holds if and only if total-moment balance
`vecBoundary o (Fin 3 → ℝ) (totalMomentTail pos o s) = Q_ext + leverArmMomentMap pos P_ext`
holds alongside `vecBoundary o (Fin 3 → ℝ) s.force = P_ext`. -/
theorem equilibrium_iff_totalMoment_eq {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) {s : RigidFrameStressState G} (hbar : IsBarEquilibrated pos o s)
    (P_ext Q_ext : G.vertexSet →₀ (Fin 3 → ℝ)) :
    (vecBoundary o (Fin 3 → ℝ) s.force = P_ext ∧ nodalEndMomentSum o s = Q_ext) ↔
      (vecBoundary o (Fin 3 → ℝ) s.force = P_ext ∧
        vecBoundary o (Fin 3 → ℝ) (totalMomentTail pos o s) =
          Q_ext + leverArmMomentMap pos P_ext) := by
  have hbridge : vecBoundary o (Fin 3 → ℝ) (totalMomentTail pos o s) -
      leverArmMomentMap pos (vecBoundary o (Fin 3 → ℝ) s.force) =
      nodalEndMomentSum o s := by
    ext v
    have hsum1 : ∀ (a : G.edgeSet →₀ (Fin 3 → ℝ)),
        vecBoundary o (Fin 3 → ℝ) a v =
          a.sum (fun e w ↦ (Finsupp.single (o.head e) w - Finsupp.single (o.tail e) w) v) := by
      intro a
      classical
      induction a using Finsupp.induction_linear with
      | zero => simp
      | add a₁ a₂ h₁ h₂ =>
        rw [map_add, Finsupp.add_apply, h₁, h₂, ← Finsupp.sum_add_index']
        · intro e; simp
        · intro e w₁ w₂; simp [Finsupp.single_add, sub_add_sub_comm]
      | single e w => simp [vecBoundary_single]
    have hsum2 : nodalEndMomentSum o s v =
        s.momentHead.sum (fun e w ↦ Finsupp.single (o.head e) w v) -
          s.momentTail.sum (fun e w ↦ Finsupp.single (o.tail e) w v) := by
      change (Finsupp.lsum ℝ (fun e : G.edgeSet ↦ Finsupp.lsingle (o.head e)) s.momentHead -
        Finsupp.lsum ℝ (fun e : G.edgeSet ↦ Finsupp.lsingle (o.tail e)) s.momentTail) v = _
      rw [Finsupp.sub_apply, Finsupp.lsum_apply, Finsupp.lsum_apply, Finsupp.sum_apply,
        Finsupp.sum_apply]
      simp [Finsupp.lsingle_apply]
    classical
    have hv_lever : leverArmMomentMap pos (vecBoundary o (Fin 3 → ℝ) s.force) v =
        s.force.sum (fun e w ↦
          (Finsupp.single (o.head e) (pos v ⨯₃ w) - Finsupp.single (o.tail e) (pos v ⨯₃ w)) v) := by
      rw [leverArmMomentMap_apply, hsum1, map_finsuppSum]
      refine Finsupp.sum_congr (fun e _ ↦ ?_)
      by_cases hh : o.head e = v <;> by_cases ht : o.tail e = v <;>
        simp [hh, ht, Finsupp.single_eq_same]
    have hv_lever' : leverArmMomentMap pos (vecBoundary o (Fin 3 → ℝ) s.force) v =
        s.force.sum (fun e w ↦
          (Finsupp.single (o.head e) (pos (o.head e) ⨯₃ w) -
            Finsupp.single (o.tail e) (pos (o.tail e) ⨯₃ w)) v) := by
      rw [hv_lever]
      refine Finsupp.sum_congr (fun e _ ↦ ?_)
      by_cases hh : o.head e = v <;> by_cases ht : o.tail e = v <;>
        simp [hh, ht, Finsupp.single_eq_same]
    have htot_head_sum :
        vecBoundary o (Fin 3 → ℝ) (totalMomentTail pos o s) v =
          (totalMomentTail pos o s).sum
            (fun e w ↦ Finsupp.single (o.head e) w v) -
          (totalMomentTail pos o s).sum
            (fun e w ↦ Finsupp.single (o.tail e) w v) := by
      rw [hsum1, Finsupp.sum, Finsupp.sum, Finsupp.sum]
      simp only [Finsupp.sub_apply, Finset.sum_sub_distrib]
    have hm1 : (totalMomentTail pos o s).sum (fun e w ↦ Finsupp.single (o.head e) w v) =
        s.momentHead.sum (fun e w ↦ Finsupp.single (o.head e) w v) +
          s.force.sum (fun e w ↦ Finsupp.single (o.head e) (pos (o.head e) ⨯₃ w) v) := by
      have hhe : ∀ e : G.edgeSet, totalMomentTail pos o s e =
          s.momentHead e + pos (o.head e) ⨯₃ s.force e := totalMomentTail_eq_head hbar
      have hsupp : (totalMomentTail pos o s).support ⊆
          s.momentHead.support ∪ s.force.support := by
        intro e he
        rw [Finsupp.mem_support_iff] at he
        rw [hhe e] at he
        by_contra hnot
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        apply he
        rw [hnot.1, hnot.2, map_zero, add_zero]
      rw [Finsupp.sum_of_support_subset _ hsupp _ (by intro e _; simp)]
      have h1 : s.momentHead.sum (fun e w ↦ Finsupp.single (o.head e) w v) =
          ∑ e ∈ s.momentHead.support ∪ s.force.support,
            Finsupp.single (o.head e) (s.momentHead e) v :=
        Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (by intro e _; simp)
      have h2 : s.force.sum (fun e w ↦ Finsupp.single (o.head e) (pos (o.head e) ⨯₃ w) v) =
          ∑ e ∈ s.momentHead.support ∪ s.force.support,
            Finsupp.single (o.head e) (pos (o.head e) ⨯₃ s.force e) v :=
        Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (by intro e _; simp)
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hhe e, Finsupp.single_add, Finsupp.add_apply]
    have hm2 : (totalMomentTail pos o s).sum (fun e w ↦ Finsupp.single (o.tail e) w v) =
        s.momentTail.sum (fun e w ↦ Finsupp.single (o.tail e) w v) +
          s.force.sum (fun e w ↦ Finsupp.single (o.tail e) (pos (o.tail e) ⨯₃ w) v) := by
      have hsupp : (totalMomentTail pos o s).support ⊆
          s.momentTail.support ∪ s.force.support := by
        intro e he
        rw [Finsupp.mem_support_iff] at he
        rw [totalMomentTail_apply] at he
        by_contra hnot
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        apply he
        rw [hnot.1, hnot.2, map_zero, add_zero]
      rw [Finsupp.sum_of_support_subset _ hsupp _ (by intro e _; simp)]
      have h1 : s.momentTail.sum (fun e w ↦ Finsupp.single (o.tail e) w v) =
          ∑ e ∈ s.momentTail.support ∪ s.force.support,
            Finsupp.single (o.tail e) (s.momentTail e) v :=
        Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (by intro e _; simp)
      have h2 : s.force.sum (fun e w ↦ Finsupp.single (o.tail e) (pos (o.tail e) ⨯₃ w) v) =
          ∑ e ∈ s.momentTail.support ∪ s.force.support,
            Finsupp.single (o.tail e) (pos (o.tail e) ⨯₃ s.force e) v :=
        Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (by intro e _; simp)
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [totalMomentTail_apply, Finsupp.single_add, Finsupp.add_apply]
    have hlever_split :
        s.force.sum (fun e w ↦
          (Finsupp.single (o.head e) (pos (o.head e) ⨯₃ w) -
            Finsupp.single (o.tail e) (pos (o.tail e) ⨯₃ w)) v) =
        s.force.sum (fun e w ↦ Finsupp.single (o.head e) (pos (o.head e) ⨯₃ w) v) -
          s.force.sum (fun e w ↦ Finsupp.single (o.tail e) (pos (o.tail e) ⨯₃ w) v) := by
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum]
      simp only [Finsupp.sub_apply, Finset.sum_sub_distrib]
    rw [Finsupp.sub_apply, htot_head_sum, hm1, hm2, hv_lever', hlever_split, hsum2]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  constructor
  · rintro ⟨hF, hQ⟩
    refine ⟨hF, ?_⟩
    rw [← hQ, ← hbridge, hF]
    abel
  · rintro ⟨hF, hM⟩
    refine ⟨hF, ?_⟩
    rw [← hbridge, hF, hM]
    abel

/-- Submodule of states of self-stress of a 3D rigid-jointed frame `(G, pos, o)`: states
satisfying bar static equilibrium (`IsBarEquilibrated`), zero nodal force residual
(`vecBoundary o (Fin 3 → ℝ) s.force = 0`), and zero nodal end-moment residual
(`nodalEndMomentSum o s = 0`). -/
noncomputable def RigidFrameSelfStress {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) : Submodule ℝ (RigidFrameStressState G) where
  carrier := {s | IsBarEquilibrated pos o s ∧
    vecBoundary o (Fin 3 → ℝ) s.force = 0 ∧ nodalEndMomentSum o s = 0}
  zero_mem' := ⟨fun e ↦ by simp, by simp, by simp⟩
  add_mem' := by
    rintro s₁ s₂ ⟨hb₁, hf₁, hm₁⟩ ⟨hb₂, hf₂, hm₂⟩
    refine ⟨fun e ↦ ?_, by simp [hf₁, hf₂], by simp [hm₁, hm₂]⟩
    have h1 := hb₁ e
    have h2 := hb₂ e
    simp only [RigidFrameStressState.add_momentHead, RigidFrameStressState.add_momentTail,
      RigidFrameStressState.add_force, Finsupp.add_apply, map_add]
    calc
      s₁.momentHead e + s₂.momentHead e - (s₁.momentTail e + s₂.momentTail e) +
          ((pos (o.head e) - pos (o.tail e)) ⨯₃ s₁.force e +
            (pos (o.head e) - pos (o.tail e)) ⨯₃ s₂.force e) =
        (s₁.momentHead e - s₁.momentTail e + (pos (o.head e) - pos (o.tail e)) ⨯₃ s₁.force e) +
          (s₂.momentHead e - s₂.momentTail e +
            (pos (o.head e) - pos (o.tail e)) ⨯₃ s₂.force e) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  smul_mem' := by
    rintro r s ⟨hb, hf, hm⟩
    refine ⟨fun e ↦ ?_, by simp [hf], by simp [hm]⟩
    have h := hb e
    simp only [RigidFrameStressState.smul_momentHead, RigidFrameStressState.smul_momentTail,
      RigidFrameStressState.smul_force, Finsupp.coe_smul, Pi.smul_apply, map_smul]
    calc
      r • s.momentHead e - r • s.momentTail e +
          r • ((pos (o.head e) - pos (o.tail e)) ⨯₃ s.force e) =
        r • (s.momentHead e - s.momentTail e +
          (pos (o.head e) - pos (o.tail e)) ⨯₃ s.force e) := by
          simp only [smul_sub, smul_add]
      _ = 0 := by rw [h, smul_zero]

@[simp]
theorem mem_rigidFrameSelfStress_iff {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) (s : RigidFrameStressState G) :
    s ∈ RigidFrameSelfStress pos o ↔
      IsBarEquilibrated pos o s ∧
        vecBoundary o (Fin 3 → ℝ) s.force = 0 ∧ nodalEndMomentSum o s = 0 :=
  by rfl

/-- Equivalent characterization of `RigidFrameSelfStress` via bar equilibrium and zero boundary
of `s.force` and `totalMomentTail pos o s`. -/
theorem mem_rigidFrameSelfStress_iff_totalMoment {G : Graph V E}
    (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation) (s : RigidFrameStressState G) :
    s ∈ RigidFrameSelfStress pos o ↔
      IsBarEquilibrated pos o s ∧
        vecBoundary o (Fin 3 → ℝ) s.force = 0 ∧
        vecBoundary o (Fin 3 → ℝ) (totalMomentTail pos o s) = 0 := by
  rw [mem_rigidFrameSelfStress_iff]
  constructor
  · rintro ⟨hbar, hF, hQ⟩
    refine ⟨hbar, ?_⟩
    have heq := (equilibrium_iff_totalMoment_eq pos o hbar 0 0).mp ⟨hF, hQ⟩
    simpa using heq
  · rintro ⟨hbar, hF, hM⟩
    refine ⟨hbar, ?_⟩
    have heq := (equilibrium_iff_totalMoment_eq pos o hbar 0 0).mpr (by simpa using And.intro hF hM)
    exact heq

private noncomputable def vecCycleSubmodule {G : Graph V E} (o : G.Orientation) (M : Type*)
    [AddCommGroup M] [Module ℝ M] : Submodule ℝ (G.edgeSet →₀ M) :=
  LinearMap.ker (vecBoundary o M)

private theorem frameBoundary_mapRange_coord {G : Graph V E} (o : G.Orientation) {M : Type*}
    [AddCommGroup M] [Module ℝ M] (φ : M →ₗ[ℝ] ℝ) (f : G.edgeSet →₀ M) :
    frameBoundary o ℝ (f.mapRange φ (map_zero φ)) =
      (vecBoundary o M f).mapRange φ (map_zero φ) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    have hadd1 : (f₁ + f₂).mapRange φ (map_zero φ) =
        f₁.mapRange φ (map_zero φ) + f₂.mapRange φ (map_zero φ) := by ext e; simp
    have hadd2 : (vecBoundary o M (f₁ + f₂)).mapRange φ (map_zero φ) =
        (vecBoundary o M f₁).mapRange φ (map_zero φ) +
          (vecBoundary o M f₂).mapRange φ (map_zero φ) := by ext v; simp
    rw [hadd1, map_add, h₁, h₂, hadd2]
  | single e w =>
    have hs1 : (Finsupp.single e w).mapRange φ (map_zero φ) = Finsupp.single e (φ w) := by
      ext e'; simp
    rw [hs1, frameBoundary_single, vecBoundary_single]
    ext v
    by_cases hh : o.head e = v <;> by_cases ht : o.tail e = v <;>
      simp [hh, ht, Finsupp.single_eq_same]

private theorem vecBoundary_eq_zero_on_isForest {G : Graph V E} (hG : G.IsForest)
    (o : G.Orientation) (f : G.edgeSet →₀ (Fin 3 → ℝ))
    (hf : vecBoundary o (Fin 3 → ℝ) f = 0) : f = 0 := by
  ext e i
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have hcomp : f.mapRange φ (map_zero φ) ∈ loopCycleSubmodule o ℝ := by
    rw [mem_loopCycleSubmodule_iff, frameBoundary_mapRange_coord, hf]
    ext v; simp
  rw [loopCycleSubmodule_eq_bot_of_isForest hG o ℝ, Submodule.mem_bot] at hcomp
  simpa [φ] using congrArg (fun c : G.edgeSet →₀ ℝ ↦ c e) hcomp

private noncomputable def vecCycleTensorEquiv {G : Graph V E} (o : G.Orientation) (M : Type*)
    [AddCommGroup M] [Module ℝ M] (b : Module.Basis (Fin 3) ℝ M) :
    loopCycleSubmodule o ℝ ⊗[ℝ] M ≃ₗ[ℝ] vecCycleSubmodule o M := by
  classical
  let eAll : (G.edgeSet →₀ ℝ) ⊗[ℝ] M ≃ₗ[ℝ] (G.edgeSet →₀ M) :=
    TensorProduct.finsuppScalarLeft ℝ M G.edgeSet
  let L : loopCycleSubmodule o ℝ ⊗[ℝ] M →ₗ[ℝ] (G.edgeSet →₀ M) :=
    eAll.toLinearMap.comp ((loopCycleSubmodule o ℝ).subtype.rTensor M)
  have hL_inj : Function.Injective L := by
    have hinj1 : Function.Injective ((loopCycleSubmodule o ℝ).subtype.rTensor M) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
    exact eAll.injective.comp hinj1
  have hmem : ∀ t : loopCycleSubmodule o ℝ ⊗[ℝ] M, L t ∈ vecCycleSubmodule o M := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul z m =>
      rw [vecCycleSubmodule, LinearMap.mem_ker]
      have hz : frameBoundary o ℝ z.1 = 0 := (mem_loopCycleSubmodule_iff o ℝ z.1).mp z.2
      have hcomm : vecBoundary o M (L (z ⊗ₜ[ℝ] m)) =
          TensorProduct.finsuppScalarLeft ℝ M G.vertexSet (frameBoundary o ℝ z.1 ⊗ₜ[ℝ] m) := by
        have hstep : ∀ c : G.edgeSet →₀ ℝ,
            vecBoundary o M (eAll (c ⊗ₜ[ℝ] m)) =
              TensorProduct.finsuppScalarLeft ℝ M G.vertexSet (frameBoundary o ℝ c ⊗ₜ[ℝ] m) := by
          intro c
          induction c using Finsupp.induction_linear with
          | zero => simp [eAll]
          | add c₁ c₂ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
          | single e r =>
            have hsingle : eAll (Finsupp.single e r ⊗ₜ[ℝ] m) = Finsupp.single e (r • m) := by
              ext f
              rw [TensorProduct.finsuppScalarLeft_apply_tmul_apply]
              by_cases hfe : f = e
              · subst hfe; simp
              · simp [Finsupp.single_eq_of_ne hfe]
            rw [hsingle, vecBoundary_single, frameBoundary_single,
              TensorProduct.sub_tmul, map_sub]
            have hhead : TensorProduct.finsuppScalarLeft ℝ M G.vertexSet
                (Finsupp.single (o.head e) r ⊗ₜ[ℝ] m) = Finsupp.single (o.head e) (r • m) := by
              ext v
              rw [TensorProduct.finsuppScalarLeft_apply_tmul_apply]
              by_cases hve : v = o.head e
              · subst hve; simp
              · simp [Finsupp.single_eq_of_ne hve]
            have htail : TensorProduct.finsuppScalarLeft ℝ M G.vertexSet
                (Finsupp.single (o.tail e) r ⊗ₜ[ℝ] m) = Finsupp.single (o.tail e) (r • m) := by
              ext v
              rw [TensorProduct.finsuppScalarLeft_apply_tmul_apply]
              by_cases hve : v = o.tail e
              · subst hve; simp
              · simp [Finsupp.single_eq_of_ne hve]
            rw [hhead, htail]
        exact hstep z.1
      rw [hcomm, hz, TensorProduct.zero_tmul, map_zero]
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  have hL_surj : ∀ f ∈ vecCycleSubmodule o M, ∃ t, L t = f := by
    intro f hf
    rw [vecCycleSubmodule, LinearMap.mem_ker] at hf
    let coordF : Fin 3 → (G.edgeSet →₀ ℝ) := fun i ↦ f.mapRange (fun v ↦ b.repr v i) (by simp)
    have hcoord_mem : ∀ i : Fin 3, coordF i ∈ loopCycleSubmodule o ℝ := by
      intro i
      rw [mem_loopCycleSubmodule_iff]
      change frameBoundary o ℝ (f.mapRange (b.coord i) (map_zero _)) = 0
      rw [frameBoundary_mapRange_coord, hf]
      ext v; simp
    refine ⟨∑ i : Fin 3, (⟨coordF i, hcoord_mem i⟩ : loopCycleSubmodule o ℝ) ⊗ₜ[ℝ] b i, ?_⟩
    rw [map_sum]
    ext e
    rw [Finset.sum_apply']
    have hterm : ∀ i : Fin 3, L ((⟨coordF i, hcoord_mem i⟩ : loopCycleSubmodule o ℝ) ⊗ₜ[ℝ] b i) e =
        b.repr (f e) i • b i := by
      intro i
      change eAll (coordF i ⊗ₜ[ℝ] b i) e = _
      rw [TensorProduct.finsuppScalarLeft_apply_tmul_apply]
      simp [coordF]
    simp_rw [hterm]
    exact b.sum_repr (f e)
  exact LinearEquiv.ofBijective (L.codRestrict (vecCycleSubmodule o M) hmem)
    ⟨fun x y h ↦ hL_inj (congrArg Subtype.val h), fun ⟨f, hf⟩ ↦ by
      obtain ⟨t, ht⟩ := hL_surj f hf
      exact ⟨t, Subtype.ext ht⟩⟩

private theorem vecCycleTensorEquiv_symm_tmul {G : Graph V E} (o : G.Orientation) (M : Type*)
    [AddCommGroup M] [Module ℝ M] (b : Module.Basis (Fin 3) ℝ M)
    (z : loopCycleSubmodule o ℝ) (m : M) (e : G.edgeSet) :
    (vecCycleTensorEquiv o M b (z ⊗ₜ[ℝ] m)).1 e = z.1 e • m := by
  classical
  change TensorProduct.finsuppScalarLeft ℝ M G.edgeSet (z.1 ⊗ₜ[ℝ] m) e = z.1 e • m
  rw [TensorProduct.finsuppScalarLeft_apply_tmul_apply]

private noncomputable def rigidFrameSelfStressToPair {G : Graph V E}
    (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation) :
    RigidFrameSelfStress pos o ≃ₗ[ℝ]
      vecCycleSubmodule o (Fin 3 → ℝ) × vecCycleSubmodule o (Fin 3 → ℝ) :=
  let toPair : RigidFrameSelfStress pos o →ₗ[ℝ]
      vecCycleSubmodule o (Fin 3 → ℝ) × vecCycleSubmodule o (Fin 3 → ℝ) :=
    { toFun := fun s ↦
        (⟨s.1.force, (mem_rigidFrameSelfStress_iff_totalMoment pos o s.1).mp s.2 |>.2.1⟩,
         ⟨totalMomentTail pos o s.1,
           (mem_rigidFrameSelfStress_iff_totalMoment pos o s.1).mp s.2 |>.2.2⟩)
      map_add' := fun s₁ s₂ ↦ by ext <;> simp
      map_smul' := fun r s ↦ by ext <;> simp }
  let fromPair : vecCycleSubmodule o (Fin 3 → ℝ) × vecCycleSubmodule o (Fin 3 → ℝ) →ₗ[ℝ]
      RigidFrameSelfStress pos o :=
    { toFun := fun ⟨f, m⟩ ↦
        ⟨⟨f.1,
          m.1 - leverArmMomentMap (fun e ↦ pos (o.tail e)) f.1,
          m.1 - leverArmMomentMap (fun e ↦ pos (o.head e)) f.1⟩, by
          rw [mem_rigidFrameSelfStress_iff_totalMoment]
          refine ⟨fun e ↦ ?_, f.2, ?_⟩
          · simp only [Finsupp.sub_apply, leverArmMomentMap_apply, map_sub, LinearMap.sub_apply]
            abel
          · have htot : totalMomentTail pos o
                ⟨f.1, m.1 - leverArmMomentMap (fun e ↦ pos (o.tail e)) f.1,
                  m.1 - leverArmMomentMap (fun e ↦ pos (o.head e)) f.1⟩ = m.1 := by
              ext e; simp
            rw [htot]
            exact m.2⟩
      map_add' := fun ⟨f₁, m₁⟩ ⟨f₂, m₂⟩ ↦ by ext <;> simp [map_add] <;> abel
      map_smul' := fun r ⟨f, m⟩ ↦ by ext <;> simp [map_smul, smul_sub] }
  LinearEquiv.ofLinearMap toPair fromPair
    (by
      apply LinearMap.ext; rintro ⟨f, m⟩
      ext e
      · rfl
      · simp [toPair, fromPair])
    (by
      apply LinearMap.ext; intro s
      ext e
      · rfl
      · simp [toPair, fromPair]
      · have hbar := ((mem_rigidFrameSelfStress_iff pos o s.1).mp s.2).1
        simp [toPair, fromPair, totalMomentTail_eq_head hbar e])

/-- Canonical linear equivalence identifying rigid-frame self-stresses on `(G, pos, o)` with
`loopCycleSubmodule o ℝ ⊗[ℝ] ⋀[ℝ]^2 (Fin 4 → ℝ)`: every state of self-stress is uniquely
determined by its cycle-valued force field `s.force` and total-moment field `totalMomentTail`. -/
noncomputable def rigidFrameSelfStressCycleEquiv {G : Graph V E}
    (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation) :
    RigidFrameSelfStress pos o ≃ₗ[ℝ] (loopCycleSubmodule o ℝ ⊗[ℝ] ⋀[ℝ]^2 (Fin 4 → ℝ)) :=
  let eCycle3 : loopCycleSubmodule o ℝ ⊗[ℝ] (Fin 3 → ℝ) ≃ₗ[ℝ] vecCycleSubmodule o (Fin 3 → ℝ) :=
    vecCycleTensorEquiv o (Fin 3 → ℝ) (Pi.basisFun ℝ (Fin 3))
  let eCycleProd : loopCycleSubmodule o ℝ ⊗[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ≃ₗ[ℝ]
      vecCycleSubmodule o (Fin 3 → ℝ) × vecCycleSubmodule o (Fin 3 → ℝ) :=
    (TensorProduct.prodRight ℝ ℝ (loopCycleSubmodule o ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ)).trans
      (LinearEquiv.prodCongr eCycle3 eCycle3)
  let eTensorWrench : loopCycleSubmodule o ℝ ⊗[ℝ] ⋀[ℝ]^2 (Fin 4 → ℝ) ≃ₗ[ℝ]
      vecCycleSubmodule o (Fin 3 → ℝ) × vecCycleSubmodule o (Fin 3 → ℝ) :=
    (LinearEquiv.lTensor (loopCycleSubmodule o ℝ) wrenchBivectorEquiv).trans eCycleProd
  (rigidFrameSelfStressToPair pos o).trans eTensorWrench.symm

private theorem rigidFrameSelfStressCycleEquiv_symm_tmul {G : Graph V E}
    (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation)
    (z : loopCycleSubmodule o ℝ) (B : ⋀[ℝ]^2 (Fin 4 → ℝ)) (b : G.edgeSet) :
    ((rigidFrameSelfStressCycleEquiv pos o).symm (z ⊗ₜ[ℝ] B)).1.force b =
        z.1 b • forceProjection B ∧
      totalMomentTail pos o ((rigidFrameSelfStressCycleEquiv pos o).symm (z ⊗ₜ[ℝ] B)).1 b =
        z.1 b • momentProjection B := by
  let eCycle3 : loopCycleSubmodule o ℝ ⊗[ℝ] (Fin 3 → ℝ) ≃ₗ[ℝ] vecCycleSubmodule o (Fin 3 → ℝ) :=
    vecCycleTensorEquiv o (Fin 3 → ℝ) (Pi.basisFun ℝ (Fin 3))
  let eCycleProd : loopCycleSubmodule o ℝ ⊗[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ≃ₗ[ℝ]
      vecCycleSubmodule o (Fin 3 → ℝ) × vecCycleSubmodule o (Fin 3 → ℝ) :=
    (TensorProduct.prodRight ℝ ℝ (loopCycleSubmodule o ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ)).trans
      (LinearEquiv.prodCongr eCycle3 eCycle3)
  let eTensorWrench : loopCycleSubmodule o ℝ ⊗[ℝ] ⋀[ℝ]^2 (Fin 4 → ℝ) ≃ₗ[ℝ]
      vecCycleSubmodule o (Fin 3 → ℝ) × vecCycleSubmodule o (Fin 3 → ℝ) :=
    (LinearEquiv.lTensor (loopCycleSubmodule o ℝ) wrenchBivectorEquiv).trans eCycleProd
  have hsymm : (rigidFrameSelfStressCycleEquiv pos o).symm (z ⊗ₜ[ℝ] B) =
      (rigidFrameSelfStressToPair pos o).symm (eTensorWrench (z ⊗ₜ[ℝ] B)) := rfl
  have hpair : eTensorWrench (z ⊗ₜ[ℝ] B) =
      (eCycle3 (z ⊗ₜ[ℝ] forceProjection B), eCycle3 (z ⊗ₜ[ℝ] momentProjection B)) := by
    simp [eTensorWrench, eCycleProd, wrenchBivectorEquiv_apply]
  rw [hsymm, hpair]
  have hf1 : ((rigidFrameSelfStressToPair pos o).symm
      (eCycle3 (z ⊗ₜ[ℝ] forceProjection B), eCycle3 (z ⊗ₜ[ℝ] momentProjection B))).1.force =
      (eCycle3 (z ⊗ₜ[ℝ] forceProjection B)).1 := rfl
  have hm1 : totalMomentTail pos o ((rigidFrameSelfStressToPair pos o).symm
      (eCycle3 (z ⊗ₜ[ℝ] forceProjection B), eCycle3 (z ⊗ₜ[ℝ] momentProjection B))).1 =
      (eCycle3 (z ⊗ₜ[ℝ] momentProjection B)).1 := by
    ext e; simp [rigidFrameSelfStressToPair]
  rw [hf1, hm1]
  exact ⟨vecCycleTensorEquiv_symm_tmul o (Fin 3 → ℝ) (Pi.basisFun ℝ (Fin 3)) z _ b,
    vecCycleTensorEquiv_symm_tmul o (Fin 3 → ℝ) (Pi.basisFun ℝ (Fin 3)) z _ b⟩

/-- Canonical cut-bivector `LinearEquiv` for any spanning forest `hT : T.IsSpanningForest G` and
positive cut-face sign assignment `σ : {e : G.edgeSet // e.1 ∉ E(T)} → ℤˣ`:
rigid-frame self-stresses correspond bijectively to arbitrary finitely supported assignments of
4D stress bivectors to the non-tree cuts `{e : G.edgeSet // e.1 ∉ E(T)}`. -/
noncomputable def rigidFrameSelfStressCutEquiv {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) {T : Graph V E} (hT : T.IsSpanningForest G)
    (σ : {e : G.edgeSet // e.1 ∉ E(T)} → ℤˣ) :
    RigidFrameSelfStress pos o ≃ₗ[ℝ] ({e : G.edgeSet // e.1 ∉ E(T)} →₀ ⋀[ℝ]^2 (Fin 4 → ℝ)) := by
  classical
  exact (rigidFrameSelfStressCycleEquiv pos o).trans
    (TensorProduct.equivFinsuppOfBasisLeft (signedFundamentalLoopBasis o hT ℝ σ))

/-- **Bar-wise wrench evaluation**: for finite-chord frames, the wrench `(s.force b,
totalMomentTail pos o s b)` carried by any bar `b : G.edgeSet` in a self-stress `s` equals the
homological sum over all non-tree cuts `e` of `(signedFundamentalLoop o hT ℝ σ e).1 b` times the
cut bivector `rigidFrameSelfStressCutEquiv pos o hT σ s e`. -/
theorem rigidFrameSelfStress_wrench_eq_sum_cutBivector {G : Graph V E}
    (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (σ : {e : G.edgeSet // e.1 ∉ E(T)} → ℤˣ)
    [Finite {e : G.edgeSet // e.1 ∉ E(T)}] (s : RigidFrameSelfStress pos o) (b : G.edgeSet) :
    let _ := Fintype.ofFinite {e : G.edgeSet // e.1 ∉ E(T)}
    (s.1.force b, totalMomentTail pos o s.1 b) =
      wrenchBivectorEquiv (∑ e : {e : G.edgeSet // e.1 ∉ E(T)},
        (signedFundamentalLoop o hT ℝ σ e).1 b • rigidFrameSelfStressCutEquiv pos o hT σ s e) := by
  classical
  let _ := Fintype.ofFinite {e : G.edgeSet // e.1 ∉ E(T)}
  let cut := rigidFrameSelfStressCutEquiv pos o hT σ s
  have hs : s = (rigidFrameSelfStressCutEquiv pos o hT σ).symm cut :=
    ((rigidFrameSelfStressCutEquiv pos o hT σ).symm_apply_apply s).symm
  have hs_sum : s = ∑ e : {e : G.edgeSet // e.1 ∉ E(T)},
      (rigidFrameSelfStressCycleEquiv pos o).symm
        (signedFundamentalLoop o hT ℝ σ e ⊗ₜ[ℝ] cut e) := by
    have hsymm : (rigidFrameSelfStressCutEquiv pos o hT σ).symm cut =
        (rigidFrameSelfStressCycleEquiv pos o).symm
          ((TensorProduct.equivFinsuppOfBasisLeft
            (signedFundamentalLoopBasis o hT ℝ σ)).symm cut) := by
      rfl
    rw [hs, hsymm, TensorProduct.equivFinsuppOfBasisLeft_symm_apply,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [signedFundamentalLoopBasis_apply]
  have hf_sum : s.1.force b = ∑ e : {e : G.edgeSet // e.1 ∉ E(T)},
      (signedFundamentalLoop o hT ℝ σ e).1 b • forceProjection (cut e) := by
    conv_lhs => rw [hs_sum]
    have hadd : ∀ (l : Finset {e : G.edgeSet // e.1 ∉ E(T)})
        (g : {e : G.edgeSet // e.1 ∉ E(T)} → RigidFrameSelfStress pos o),
        (∑ e ∈ l, g e).1.force b = ∑ e ∈ l, (g e).1.force b := by
      intro l g
      induction l using Finset.induction_on with
      | empty => simp
      | insert a l ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add,
          RigidFrameStressState.add_force, Finsupp.add_apply, ih]
    rw [hadd]
    refine Finset.sum_congr rfl fun e _ ↦
      (rigidFrameSelfStressCycleEquiv_symm_tmul pos o _ _ b).1
  have hm_sum : totalMomentTail pos o s.1 b = ∑ e : {e : G.edgeSet // e.1 ∉ E(T)},
      (signedFundamentalLoop o hT ℝ σ e).1 b • momentProjection (cut e) := by
    conv_lhs => rw [hs_sum]
    have hadd : ∀ (l : Finset {e : G.edgeSet // e.1 ∉ E(T)})
        (g : {e : G.edgeSet // e.1 ∉ E(T)} → RigidFrameSelfStress pos o),
        totalMomentTail pos o (∑ e ∈ l, g e).1 b =
          ∑ e ∈ l, totalMomentTail pos o (g e).1 b := by
      intro l g
      induction l using Finset.induction_on with
      | empty => simp
      | insert a l ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, map_add,
          Finsupp.add_apply, ih]
    rw [hadd]
    refine Finset.sum_congr rfl fun e _ ↦
      (rigidFrameSelfStressCycleEquiv_symm_tmul pos o _ _ b).2
  rw [hf_sum, hm_sum]
  change (∑ e, (signedFundamentalLoop o hT ℝ σ e).1 b • forceProjection (cut e),
      ∑ e, (signedFundamentalLoop o hT ℝ σ e).1 b • momentProjection (cut e)) =
    wrenchBivectorEquiv (∑ e, (signedFundamentalLoop o hT ℝ σ e).1 b • cut e)
  rw [map_sum]
  ext i <;> simp [wrenchBivectorEquiv_apply, cut, Prod.fst_sum, Prod.snd_sum]

/-- On any non-tree chord bar `e`, the wrench `(s.force e.1, totalMomentTail pos o s e.1)` is
directly the positive-face cut bivector `(σ e : ℤ) • cutBivector e`. -/
theorem rigidFrameSelfStress_wrench_chord {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) {T : Graph V E} (hT : T.IsSpanningForest G)
    (σ : {e : G.edgeSet // e.1 ∉ E(T)} → ℤˣ) [Finite {e : G.edgeSet // e.1 ∉ E(T)}]
    (s : RigidFrameSelfStress pos o) (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    (s.1.force e.1, totalMomentTail pos o s.1 e.1) =
      wrenchBivectorEquiv
        ((σ e : ℤ) • rigidFrameSelfStressCutEquiv pos o hT σ s e) := by
  let _ := Fintype.ofFinite {e : G.edgeSet // e.1 ∉ E(T)}
  rw [rigidFrameSelfStress_wrench_eq_sum_cutBivector pos o hT σ s e.1]
  congr 1
  rw [Finset.sum_eq_single e]
  · simp [signedFundamentalLoop_apply_self, Int.cast_smul_eq_zsmul]
  · intro f _ hfe
    rw [signedFundamentalLoop_apply_chord_of_ne o hT ℝ σ (Ne.symm hfe), zero_smul]
  · intro hnot; exact (hnot (Finset.mem_univ e)).elim

/-- **Pentagon dual-loop realizability**: for every state of self-stress `s : RigidFrameSelfStress
pos o` on a rigid-jointed frame, there exists an assignment of 4D dual pentagons
`L : {e : G.edgeSet // e.1 ∉ E(T)} → Polygon (Fin 4 → ℝ) 5` whose `polygonBivectorArea`
realizes `s` under `rigidFrameSelfStressCutEquiv`. -/
theorem exists_pentagon_realizing_selfStress {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) {T : Graph V E} (hT : T.IsSpanningForest G)
    (σ : {e : G.edgeSet // e.1 ∉ E(T)} → ℤˣ) (s : RigidFrameSelfStress pos o) :
    ∃ L : {e : G.edgeSet // e.1 ∉ E(T)} → Polygon (Fin 4 → ℝ) 5,
      ∀ e : {e : G.edgeSet // e.1 ∉ E(T)},
        polygonBivectorArea (L e) = rigidFrameSelfStressCutEquiv pos o hT σ s e := by
  have hchoose : ∀ e, ∃ poly : Polygon (Fin 4 → ℝ) 5,
      polygonBivectorArea poly = rigidFrameSelfStressCutEquiv pos o hT σ s e :=
    fun e ↦ polygonBivectorArea_five_surjective _
  exact ⟨fun e ↦ (hchoose e).choose, fun e ↦ (hchoose e).choose_spec⟩

/-- **`6(e - v + N)` Dimension Theorem**: for any finite frame `(G, pos, o)`, the real vector space
of states of self-stress has dimension `6 * G.cyclomaticNumber`. -/
theorem finrank_rigidFrameSelfStress_eq_cyclomatic {G : Graph V E} [Finite V(G)] [Finite E(G)]
    (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation) :
    Module.finrank ℝ (RigidFrameSelfStress pos o) = 6 * G.cyclomaticNumber := by
  rw [(rigidFrameSelfStressCycleEquiv pos o).finrank_eq, Module.finrank_tensorProduct,
    finrank_loopCycleSubmodule_eq_cyclomaticNumber o ℝ, finrank_stressBivector, mul_comm]

/-- **`6(e - v + 1)` Dimension Theorem**: for any finite connected 3D rigid-jointed frame, the
dimension of `RigidFrameSelfStress pos o` equals `6 * (E(G).ncard + 1 - V(G).ncard)`. -/
theorem finrank_rigidFrameSelfStress_eq_of_connected {G : Graph V E} [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation) :
    Module.finrank ℝ (RigidFrameSelfStress pos o) = 6 * (E(G).ncard + 1 - V(G).ncard) := by
  rw [finrank_rigidFrameSelfStress_eq_cyclomatic, cyclomaticNumber_eq_of_connected hG]

end RigidFrameEquilibrium

end Papers.arxiv_2603_12093
