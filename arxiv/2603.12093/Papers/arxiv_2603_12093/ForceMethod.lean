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

public import Papers.arxiv_2603_12093.DualLoops

/-!
# Force Method Static Determinacy on Spanning Trees and Affine Decomposition

This module establishes the Force Method decomposition of rigid-jointed 3D frame equilibrium
states under standard Lean axioms, following Allan McRobie, *A Complete Graphic Statics for
Rigid-Jointed 3D Frames. Part 2: Homology of loops* (`arXiv:2603.12093`, §2.2).

1. `rigidFrameSelfStress_eq_bot_of_isForest`: every forest has trivial self-stress space.
2. `existsUnique_rigidFrameEquilibrium_of_isTree` and
   `existsUnique_rigidFrameEquilibrium_of_isTree_unique`: static determinacy on trees for globally
   balanced nodal loads `(P_ext, Q_ext)`.
3. `rigidFrameEquilibrium_iff_sub_mem_selfStress`: every equilibrium stress state decomposes
   uniquely as `s_part + s_self` relative to a spanning tree `T`, where `s_part` vanishes on all
   non-tree chords and `s_self ∈ RigidFrameSelfStress pos o`.

## Main declarations

* `Papers.arxiv_2603_12093.rigidFrameSelfStress_eq_bot_of_isForest`
* `Papers.arxiv_2603_12093.existsUnique_rigidFrameEquilibrium_of_isTree`
* `Papers.arxiv_2603_12093.existsUnique_rigidFrameEquilibrium_of_isTree_unique`
* `Papers.arxiv_2603_12093.rigidFrameEquilibrium_iff_sub_mem_selfStress`

## Source correspondence

Source file: `main.tex` (§2.2, lines 157–162).

## Formalization Notes

None.
-/

public section

open Matrix Module
open scoped Graph TensorProduct

namespace Papers.arxiv_2603_12093

section ForceMethod

variable {V E : Type*}

private theorem frameBoundary_mapRange_coord' {G : Graph V E} (o : G.Orientation) {M : Type*}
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

private theorem vecBoundary_eq_zero_on_isForest' {G : Graph V E} (hG : G.IsForest)
    (o : G.Orientation) (f : G.edgeSet →₀ (Fin 3 → ℝ))
    (hf : vecBoundary o (Fin 3 → ℝ) f = 0) : f = 0 := by
  ext e i
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have hcomp : f.mapRange φ (map_zero φ) ∈ loopCycleSubmodule o ℝ := by
    rw [mem_loopCycleSubmodule_iff, frameBoundary_mapRange_coord', hf]
    ext v; simp
  rw [loopCycleSubmodule_eq_bot_of_isForest hG o ℝ, Submodule.mem_bot] at hcomp
  simpa [φ] using congrArg (fun c : G.edgeSet →₀ ℝ ↦ c e) hcomp

/-- Every forest has trivial self-stress space (`RigidFrameSelfStress pos o = ⊥`). -/
@[simp]
theorem rigidFrameSelfStress_eq_bot_of_isForest {G : Graph V E} (hG : G.IsForest)
    (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation) :
    RigidFrameSelfStress pos o = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro s hs
  rw [mem_rigidFrameSelfStress_iff_totalMoment] at hs
  have hf : s.force = 0 := vecBoundary_eq_zero_on_isForest' hG o s.force hs.2.1
  have hm : totalMomentTail pos o s = 0 :=
    vecBoundary_eq_zero_on_isForest' hG o (totalMomentTail pos o s) hs.2.2
  ext e
  · simp [hf]
  · have htot := congrArg (fun g : G.edgeSet →₀ (Fin 3 → ℝ) ↦ g e) hm
    rw [totalMomentTail_apply, hf, Finsupp.zero_apply, map_zero, add_zero] at htot
    simp [htot]
  · have hbar := (isBarEquilibrated_iff_totalMoment_eq pos o s).mp hs.1 e
    have htot := congrArg (fun g : G.edgeSet →₀ (Fin 3 → ℝ) ↦ g e) hm
    rw [totalMomentTail_apply, ← hbar, hf, Finsupp.zero_apply, map_zero, add_zero] at htot
    simp [htot]

private theorem existsUnique_vecBoundary_eq_of_isTree {T : Graph V E} (hT : T.IsTree)
    (o : T.Orientation) {d : T.vertexSet →₀ (Fin 3 → ℝ)}
    (hd : d.sum (fun _ p ↦ p) = 0) :
    ∃! f : T.edgeSet →₀ (Fin 3 → ℝ), vecBoundary o (Fin 3 → ℝ) f = d := by
  classical
  let e3 : (T.edgeSet →₀ ℝ) ⊗[ℝ] (Fin 3 → ℝ) ≃ₗ[ℝ] (T.edgeSet →₀ (Fin 3 → ℝ)) :=
    TensorProduct.finsuppScalarLeft ℝ (Fin 3 → ℝ) T.edgeSet
  let b := Pi.basisFun ℝ (Fin 3)
  let coordD : Fin 3 → (T.vertexSet →₀ ℝ) := fun i ↦ d.mapRange (fun v ↦ v i) rfl
  have hcoord_sum : ∀ i : Fin 3, (coordD i).sum (fun _ r ↦ r) = 0 := by
    intro i
    have hi := congrArg (fun p : Fin 3 → ℝ ↦ p i) hd
    rw [Pi.zero_apply] at hi
    rw [← hi]
    have hsum_comm : (coordD i).sum (fun _ r ↦ r) = (d.sum (fun _ p ↦ p)) i := by
      have hsupp : (coordD i).support ⊆ d.support := by
        intro v hv
        rw [Finsupp.mem_support_iff] at hv ⊢
        intro hd0; exact hv (by simp [coordD, hd0])
      rw [Finsupp.sum_of_support_subset _ hsupp _ (by intro _ _; rfl), Finsupp.sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun v _ ↦ by simp [coordD]
    exact hsum_comm
  have hex : ∀ i : Fin 3, ∃ c : T.edgeSet →₀ ℝ, frameBoundary o ℝ c = coordD i := fun i ↦
    (existsUnique_frameBoundary_eq_of_isTree hT o ℝ (hcoord_sum i)).exists
  let f0 : T.edgeSet →₀ (Fin 3 → ℝ) :=
    ∑ i : Fin 3, e3 ((hex i).choose ⊗ₜ[ℝ] b i)
  have hf0 : vecBoundary o (Fin 3 → ℝ) f0 = d := by
    ext v i
    have hterm : ∀ j : Fin 3, vecBoundary o (Fin 3 → ℝ) (e3 ((hex j).choose ⊗ₜ[ℝ] b j)) =
        TensorProduct.finsuppScalarLeft ℝ (Fin 3 → ℝ) T.vertexSet
          (frameBoundary o ℝ (hex j).choose ⊗ₜ[ℝ] b j) := by
      intro j
      induction (hex j).choose using Finsupp.induction_linear with
      | zero => simp [e3]
      | add c₁ c₂ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
      | single e r =>
        have hsingle : e3 (Finsupp.single e r ⊗ₜ[ℝ] b j) = Finsupp.single e (r • b j) := by
          ext e'
          rw [TensorProduct.finsuppScalarLeft_apply_tmul_apply]
          by_cases hee : e' = e
          · subst hee; simp
          · simp [Finsupp.single_eq_of_ne hee]
        rw [hsingle, vecBoundary_single, frameBoundary_single, TensorProduct.sub_tmul, map_sub]
        have hh : TensorProduct.finsuppScalarLeft ℝ (Fin 3 → ℝ) T.vertexSet
            (Finsupp.single (o.head e) r ⊗ₜ[ℝ] b j) = Finsupp.single (o.head e) (r • b j) := by
          ext u
          rw [TensorProduct.finsuppScalarLeft_apply_tmul_apply]
          by_cases hu : u = o.head e
          · subst hu; simp
          · simp [Finsupp.single_eq_of_ne hu]
        have ht : TensorProduct.finsuppScalarLeft ℝ (Fin 3 → ℝ) T.vertexSet
            (Finsupp.single (o.tail e) r ⊗ₜ[ℝ] b j) = Finsupp.single (o.tail e) (r • b j) := by
          ext u
          rw [TensorProduct.finsuppScalarLeft_apply_tmul_apply]
          by_cases hu : u = o.tail e
          · subst hu; simp
          · simp [Finsupp.single_eq_of_ne hu]
        rw [hh, ht]
    rw [map_sum]
    simp_rw [hterm]
    rw [Finset.sum_apply', Finset.sum_apply]
    have hcomp : ∀ j : Fin 3,
        (TensorProduct.finsuppScalarLeft ℝ (Fin 3 → ℝ) T.vertexSet
          (frameBoundary o ℝ (hex j).choose ⊗ₜ[ℝ] b j) v) i =
        if j = i then d v i else 0 := by
      intro j
      rw [TensorProduct.finsuppScalarLeft_apply_tmul_apply, (hex j).choose_spec]
      simp only [coordD, Finsupp.mapRange_apply, Pi.smul_apply, smul_eq_mul, b,
        Pi.basisFun_apply, Pi.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    simp_rw [hcomp]
    simp
  refine ⟨f0, hf0, fun f hf ↦ ?_⟩
  rw [← sub_eq_zero]
  refine vecBoundary_eq_zero_on_isForest' hT.isForest o (f - f0) ?_
  rw [map_sub, hf, hf0, sub_self]

/-- **Force Method Static Determinacy on Trees (existence criterion)**: on any tree `hT : T.IsTree`,
an equilibrium stress state `s` with external nodal forces and moments `(P_ext, Q_ext)` exists if
and only if `(P_ext, Q_ext)` is globally statically balanced (`∑ P_ext = 0` and
`∑ (Q_ext + leverArmMomentMap pos P_ext) = 0`). -/
theorem existsUnique_rigidFrameEquilibrium_of_isTree {T : Graph V E} (hT : T.IsTree)
    (pos : T.vertexSet → (Fin 3 → ℝ)) (o : T.Orientation)
    (P_ext Q_ext : T.vertexSet →₀ (Fin 3 → ℝ)) :
    (∃ s : RigidFrameStressState T, IsBarEquilibrated pos o s ∧
        vecBoundary o (Fin 3 → ℝ) s.force = P_ext ∧ nodalEndMomentSum o s = Q_ext) ↔
      (P_ext.sum (fun _ p ↦ p) = 0 ∧
        (Q_ext + leverArmMomentMap pos P_ext).sum (fun _ q ↦ q) = 0) := by
  constructor
  · rintro ⟨s, hbar, hF, hQ⟩
    have htot := (equilibrium_iff_totalMoment_eq pos o hbar P_ext Q_ext).mp ⟨hF, hQ⟩
    rw [← htot.2, ← htot.1]
    exact ⟨sum_vecBoundary_eq_zero o (Fin 3 → ℝ) s.force,
      sum_vecBoundary_eq_zero o (Fin 3 → ℝ) (totalMomentTail pos o s)⟩
  · rintro ⟨hP, hQ⟩
    obtain ⟨f, hf, _⟩ := existsUnique_vecBoundary_eq_of_isTree hT o hP
    obtain ⟨m, hm, _⟩ := existsUnique_vecBoundary_eq_of_isTree hT o hQ
    let s : RigidFrameStressState T :=
      ⟨f, m - leverArmMomentMap (fun e ↦ pos (o.tail e)) f,
        m - leverArmMomentMap (fun e ↦ pos (o.head e)) f⟩
    have hbar : IsBarEquilibrated pos o s := by
      rw [isBarEquilibrated_def]
      intro e
      simp only [s, Finsupp.sub_apply, leverArmMomentMap_apply, map_sub, LinearMap.sub_apply]
      abel
    have htot : totalMomentTail pos o s = m := by
      ext e; simp [s]
    have hM : vecBoundary o (Fin 3 → ℝ) (totalMomentTail pos o s) =
        Q_ext + leverArmMomentMap pos P_ext := by
      rw [htot, hm]
    exact ⟨s, hbar, (equilibrium_iff_totalMoment_eq pos o hbar P_ext Q_ext).mpr ⟨hf, hM⟩⟩

/-- **Force Method Static Determinacy on Trees (uniqueness)**: for any globally balanced load
`(P_ext, Q_ext)` on a tree `hT : T.IsTree`, there exists a unique equilibrium stress state `s`. -/
theorem existsUnique_rigidFrameEquilibrium_of_isTree_unique {T : Graph V E} (hT : T.IsTree)
    (pos : T.vertexSet → (Fin 3 → ℝ)) (o : T.Orientation)
    (P_ext Q_ext : T.vertexSet →₀ (Fin 3 → ℝ))
    (hbal : P_ext.sum (fun _ p ↦ p) = 0 ∧
      (Q_ext + leverArmMomentMap pos P_ext).sum (fun _ q ↦ q) = 0) :
    ∃! s : RigidFrameStressState T, IsBarEquilibrated pos o s ∧
      vecBoundary o (Fin 3 → ℝ) s.force = P_ext ∧ nodalEndMomentSum o s = Q_ext := by
  obtain ⟨s₀, hbar₀, hF₀, hQ₀⟩ :=
    (existsUnique_rigidFrameEquilibrium_of_isTree hT pos o P_ext Q_ext).mpr hbal
  refine ⟨s₀, ⟨hbar₀, hF₀, hQ₀⟩, fun s ⟨hbar, hF, hQ⟩ ↦ ?_⟩
  have hsub : s - s₀ ∈ RigidFrameSelfStress pos o := by
    rw [mem_rigidFrameSelfStress_iff, isBarEquilibrated_def]
    refine ⟨fun e ↦ ?_, by simp [hF, hF₀], by simp [hQ, hQ₀]⟩
    have h1 := (isBarEquilibrated_def pos o s).mp hbar e
    have h2 := (isBarEquilibrated_def pos o s₀).mp hbar₀ e
    simp only [RigidFrameStressState.sub_momentHead, RigidFrameStressState.sub_momentTail,
      RigidFrameStressState.sub_force, Finsupp.sub_apply, map_sub, LinearMap.sub_apply]
    calc
      s.momentHead e - s₀.momentHead e - (s.momentTail e - s₀.momentTail e) +
          ((pos (o.head e) ⨯₃ s.force e - pos (o.tail e) ⨯₃ s.force e) -
            (pos (o.head e) ⨯₃ s₀.force e - pos (o.tail e) ⨯₃ s₀.force e)) =
        (s.momentHead e - s.momentTail e + (pos (o.head e) - pos (o.tail e)) ⨯₃ s.force e) -
          (s₀.momentHead e - s₀.momentTail e +
            (pos (o.head e) - pos (o.tail e)) ⨯₃ s₀.force e) := by
            simp only [map_sub, LinearMap.sub_apply]; abel
      _ = 0 := by rw [h1, h2, sub_zero]
  rw [rigidFrameSelfStress_eq_bot_of_isForest hT.isForest pos o, Submodule.mem_bot,
    sub_eq_zero] at hsub
  exact hsub

/-- **Force Method Affine Decomposition**: given a spanning tree `hT : T.IsSpanningTree G` and
globally balanced external loads `(P_ext, Q_ext)` on `G`, extending the unique equilibrium stress
state on `T` by `0` on all non-tree chords yields a particular equilibrium stress state `s_part`
on `G` such that any stress state `s` on `G` equilibrates `(P_ext, Q_ext)` if and only if
`s - s_part ∈ RigidFrameSelfStress pos o`. -/
theorem rigidFrameEquilibrium_iff_sub_mem_selfStress {G T : Graph V E}
    (hT : T.IsSpanningTree G) (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation)
    (P_ext Q_ext : G.vertexSet →₀ (Fin 3 → ℝ))
    (hbal : P_ext.sum (fun _ p ↦ p) = 0 ∧
      (Q_ext + leverArmMomentMap pos P_ext).sum (fun _ q ↦ q) = 0) :
    ∃ s_part : RigidFrameStressState G,
      (IsBarEquilibrated pos o s_part ∧
        vecBoundary o (Fin 3 → ℝ) s_part.force = P_ext ∧
        nodalEndMomentSum o s_part = Q_ext) ∧
      (∀ e : G.edgeSet, e.1 ∉ E(T) →
        s_part.force e = 0 ∧ s_part.momentTail e = 0 ∧ s_part.momentHead e = 0) ∧
      (∀ s : RigidFrameStressState G,
        (IsBarEquilibrated pos o s ∧
          vecBoundary o (Fin 3 → ℝ) s.force = P_ext ∧ nodalEndMomentSum o s = Q_ext) ↔
          s - s_part ∈ RigidFrameSelfStress pos o) := by
  classical
  let vEquiv : T.vertexSet ≃ G.vertexSet :=
    Equiv.subtypeEquiv (Equiv.refl V) fun v ↦ by rw [hT.vertexSet_eq]; rfl
  let posT : T.vertexSet → (Fin 3 → ℝ) := fun v ↦ pos (vEquiv v)
  let oT : T.Orientation := o.restrict hT.le
  let P_T : T.vertexSet →₀ (Fin 3 → ℝ) := Finsupp.equivMapDomain vEquiv.symm P_ext
  let Q_T : T.vertexSet →₀ (Fin 3 → ℝ) := Finsupp.equivMapDomain vEquiv.symm Q_ext
  have hP_sum : P_T.sum (fun _ p ↦ p) = 0 := by
    rw [← hbal.1]
    have hpe : P_T = P_ext.mapDomain vEquiv.symm := by
      ext v; simp [P_T, Finsupp.equivMapDomain_apply, Finsupp.mapDomain_equiv_apply]
    rw [hpe, Finsupp.sum_mapDomain_index (by intro _; rfl) (by intro _ _ _; rfl)]
  have hQ_sum : (Q_T + leverArmMomentMap posT P_T).sum (fun _ q ↦ q) = 0 := by
    rw [← hbal.2]
    have hlever_map : leverArmMomentMap posT P_T =
        Finsupp.equivMapDomain vEquiv.symm (leverArmMomentMap pos P_ext) := by
      ext v; simp [P_T, posT]
    rw [hlever_map]
    have hadd : Q_T + Finsupp.equivMapDomain vEquiv.symm (leverArmMomentMap pos P_ext) =
        (Q_ext + leverArmMomentMap pos P_ext).mapDomain vEquiv.symm := by
      ext v; simp [Q_T, Finsupp.equivMapDomain_apply, Finsupp.mapDomain_equiv_apply]
    rw [hadd, Finsupp.sum_mapDomain_index (by intro _; rfl) (by intro _ _ _; rfl)]
  obtain ⟨sT, ⟨hbarT, hFT, hQT⟩, _⟩ :=
    existsUnique_rigidFrameEquilibrium_of_isTree_unique hT.isTree posT oT P_T Q_T ⟨hP_sum, hQ_sum⟩
  let inclE : T.edgeSet → G.edgeSet := Set.inclusion hT.le.edgeSet_mono
  let s_part : RigidFrameStressState G :=
    ⟨Finsupp.mapDomain inclE sT.force,
     Finsupp.mapDomain inclE sT.momentTail,
     Finsupp.mapDomain inclE sT.momentHead⟩
  have hhead_T : ∀ e : T.edgeSet, vEquiv (oT.head e) = o.head (inclE e) := fun e ↦
    Subtype.ext (o.coe_restrict_head hT.le e)
  have htail_T : ∀ e : T.edgeSet, vEquiv (oT.tail e) = o.tail (inclE e) := fun e ↦
    Subtype.ext (o.coe_restrict_tail hT.le e)
  have hinjE : Function.Injective inclE := Set.inclusion_injective hT.le.edgeSet_mono
  have hbar_part : IsBarEquilibrated pos o s_part := by
    rw [isBarEquilibrated_def]
    intro e
    by_cases he : e.1 ∈ E(T)
    · have he_eq : inclE ⟨e.1, he⟩ = e := Subtype.ext rfl
      rw [← he_eq]
      simp only [s_part, Finsupp.mapDomain_apply_of_injective hinjE,
        ← hhead_T ⟨e.1, he⟩, ← htail_T ⟨e.1, he⟩]
      exact (isBarEquilibrated_def posT oT sT).mp hbarT ⟨e.1, he⟩
    · have hnot : e ∉ Set.range inclE := by rintro ⟨f, rfl⟩; exact he f.2
      simp [s_part, Finsupp.mapDomain_of_notMem_range _ _ hnot]
  have hF_part : vecBoundary o (Fin 3 → ℝ) s_part.force = P_ext := by
    have hpush : vecBoundary o (Fin 3 → ℝ) (Finsupp.mapDomain inclE sT.force) =
        Finsupp.mapDomain vEquiv (vecBoundary oT (Fin 3 → ℝ) sT.force) := by
      induction sT.force using Finsupp.induction_linear with
      | zero => simp
      | add f₁ f₂ h₁ h₂ => simp [Finsupp.mapDomain_add, map_add, h₁, h₂]
      | single e w =>
        simp [Finsupp.mapDomain_single, Finsupp.mapDomain_sub, hhead_T e, htail_T e]
    change vecBoundary o (Fin 3 → ℝ) (Finsupp.mapDomain inclE sT.force) = P_ext
    rw [hpush, hFT]
    ext v; simp [P_T, Finsupp.equivMapDomain_apply, Finsupp.mapDomain_equiv_apply]
  have hQ_part : nodalEndMomentSum o s_part = Q_ext := by
    have hpush : nodalEndMomentSum o s_part =
        Finsupp.mapDomain vEquiv (nodalEndMomentSum oT sT) := by
      have hH : Finsupp.lsum ℝ (fun e : G.edgeSet ↦ Finsupp.lsingle (R := ℝ) (o.head e))
            (Finsupp.mapDomain inclE sT.momentHead) =
          Finsupp.mapDomain vEquiv
            (Finsupp.lsum ℝ (fun e : T.edgeSet ↦ Finsupp.lsingle (R := ℝ) (oT.head e))
              sT.momentHead) := by
        induction sT.momentHead using Finsupp.induction_linear with
        | zero => simp [Finsupp.mapDomain_zero]
        | add f₁ f₂ h₁ h₂ => simp [Finsupp.mapDomain_add, map_add, h₁, h₂]
        | single e w => simp [Finsupp.mapDomain_single, Finsupp.lsum_single, hhead_T e]
      have hT_mom : Finsupp.lsum ℝ (fun e : G.edgeSet ↦ Finsupp.lsingle (R := ℝ) (o.tail e))
            (Finsupp.mapDomain inclE sT.momentTail) =
          Finsupp.mapDomain vEquiv
            (Finsupp.lsum ℝ (fun e : T.edgeSet ↦ Finsupp.lsingle (R := ℝ) (oT.tail e))
              sT.momentTail) := by
        induction sT.momentTail using Finsupp.induction_linear with
        | zero => simp [Finsupp.mapDomain_zero]
        | add f₁ f₂ h₁ h₂ => simp [Finsupp.mapDomain_add, map_add, h₁, h₂]
        | single e w => simp [Finsupp.mapDomain_single, Finsupp.lsum_single, htail_T e]
      rw [nodalEndMomentSum_eq, nodalEndMomentSum_eq, hH, hT_mom, Finsupp.mapDomain_sub]
    rw [hpush, hQT]
    ext v; simp [Q_T, Finsupp.equivMapDomain_apply, Finsupp.mapDomain_equiv_apply]
  refine ⟨s_part, ⟨hbar_part, hF_part, hQ_part⟩, fun e heT ↦ ?_, fun s ↦ ?_⟩
  · have hnot : e ∉ Set.range inclE := by rintro ⟨f, rfl⟩; exact heT f.2
    simp [s_part, Finsupp.mapDomain_of_notMem_range _ _ hnot]
  · rw [mem_rigidFrameSelfStress_iff]
    constructor
    · rintro ⟨hbar, hF, hQ⟩
      rw [isBarEquilibrated_def]
      refine ⟨fun e ↦ ?_, by simp [hF, hF_part], by simp [hQ, hQ_part]⟩
      have h1 := (isBarEquilibrated_def pos o s).mp hbar e
      have h2 := (isBarEquilibrated_def pos o s_part).mp hbar_part e
      simp only [RigidFrameStressState.sub_momentHead, RigidFrameStressState.sub_momentTail,
        RigidFrameStressState.sub_force, Finsupp.sub_apply, map_sub, LinearMap.sub_apply]
      have hsum0 : (s.momentHead e - s_part.momentHead e - (s.momentTail e - s_part.momentTail e) +
          ((pos (o.head e) ⨯₃ s.force e - pos (o.tail e) ⨯₃ s.force e) -
            (pos (o.head e) ⨯₃ s_part.force e - pos (o.tail e) ⨯₃ s_part.force e))) =
          (s.momentHead e - s.momentTail e + (pos (o.head e) - pos (o.tail e)) ⨯₃ s.force e) -
            (s_part.momentHead e - s_part.momentTail e +
              (pos (o.head e) - pos (o.tail e)) ⨯₃ s_part.force e) := by
        simp only [map_sub, LinearMap.sub_apply]; abel
      rw [hsum0, h1, h2, sub_zero]
    · rintro ⟨hbar_diff, hF_diff, hQ_diff⟩
      rw [isBarEquilibrated_def]
      refine ⟨fun e ↦ ?_, ?_, ?_⟩
      · have h1 := (isBarEquilibrated_def pos o (s - s_part)).mp hbar_diff e
        have h2 := (isBarEquilibrated_def pos o s_part).mp hbar_part e
        simp only [RigidFrameStressState.sub_momentHead, RigidFrameStressState.sub_momentTail,
          RigidFrameStressState.sub_force, Finsupp.sub_apply, map_sub, LinearMap.sub_apply] at h1
        have h1' : s.momentHead e - s_part.momentHead e - (s.momentTail e - s_part.momentTail e) +
            ((pos (o.head e) ⨯₃ s.force e - pos (o.head e) ⨯₃ s_part.force e) -
              (pos (o.tail e) ⨯₃ s.force e - pos (o.tail e) ⨯₃ s_part.force e)) = 0 := by
          rw [← h1]
          abel
        have h2' : s_part.momentHead e - s_part.momentTail e +
            (pos (o.head e) ⨯₃ s_part.force e - pos (o.tail e) ⨯₃ s_part.force e) = 0 := by
          rw [← h2, map_sub, LinearMap.sub_apply]
        rw [map_sub, LinearMap.sub_apply]
        calc
          s.momentHead e - s.momentTail e +
              (pos (o.head e) ⨯₃ s.force e - pos (o.tail e) ⨯₃ s.force e) =
            (s.momentHead e - s_part.momentHead e - (s.momentTail e - s_part.momentTail e) +
              ((pos (o.head e) ⨯₃ s.force e - pos (o.head e) ⨯₃ s_part.force e) -
                (pos (o.tail e) ⨯₃ s.force e - pos (o.tail e) ⨯₃ s_part.force e))) +
              (s_part.momentHead e - s_part.momentTail e +
                (pos (o.head e) ⨯₃ s_part.force e - pos (o.tail e) ⨯₃ s_part.force e)) := by abel
          _ = 0 := by rw [h1', h2', add_zero]
      · have hs : vecBoundary o (Fin 3 → ℝ) (s - s_part).force =
            vecBoundary o (Fin 3 → ℝ) s.force - vecBoundary o (Fin 3 → ℝ) s_part.force := by
          rw [RigidFrameStressState.sub_force, map_sub]
        rw [hs, hF_part, sub_eq_zero] at hF_diff
        exact hF_diff
      · have hs : nodalEndMomentSum o (s - s_part) =
            nodalEndMomentSum o s - nodalEndMomentSum o s_part :=
          LinearMap.map_sub (nodalEndMomentSum o) s s_part
        rw [hs, hQ_part, sub_eq_zero] at hQ_diff
        exact hQ_diff

end ForceMethod

end Papers.arxiv_2603_12093
