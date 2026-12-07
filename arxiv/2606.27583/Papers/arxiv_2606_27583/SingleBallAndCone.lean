module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. A. Ilyukhin, "A problem of intersection
   of balls in normed space", arXiv:2606.27583, https://arxiv.org/abs/2606.27583. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Homotopy.Contractible
import Papers.arxiv_2606_27583.HomotopyUnion
import Papers.arxiv_2606_27583.RayTimes
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

/-!
# Contractibility of Two-Ball Differences and the Convex Cone Property in Planes

This module formalizes Section 3 (Lemmas 3.1 and 3.3 and Definition 3.2) of
D. A. Ilyukhin, "A problem of intersection of balls in normed space":

1. `contractibleSpace_ball_diff_closedBall` (Lemma 3.1): if `A = Metric.ball xA rA` and
   `B = Metric.closedBall xB rB` satisfy `rA < rB` and `A \ B` is nonempty, then `A \ B` is
   contractible via the homothety sending `closure A` onto `B` and radial midpoint contraction.
2. `directionCone` and `ConvexConeProperty` (Definition 3.2): the cone of positive-scalar
   directions from `xB` through `A \ B` and the convex cone property of a real normed space.
3. `convexConeProperty_of_finrank_eq_two` (Lemma 3.3): every two-dimensional real normed space
   satisfies `ConvexConeProperty`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_27583

open unitInterval

section Lemma31

private lemma homothety_sub_center_eq {X : Type*} [AddCommGroup X] [Module ℝ X]
    {xB xA x : X} {lam : ℝ} (hlam : lam - 1 ≠ 0) :
    let c := (lam - 1)⁻¹ • (lam • xA - xB)
    (c + lam • (x - c)) - xB = lam • (x - xA) := by
  intro c
  have hc : (lam - 1) • c = lam • xA - xB := smul_inv_smul₀ hlam _
  calc
    (c + lam • (x - c)) - xB
        = lam • x - (lam • c - c) - xB := by module
    _ = lam • x - (lam - 1) • c - xB := by
        congr 2
        rw [sub_smul, one_smul]
    _ = lam • x - (lam • xA - xB) - xB := by rw [hc]
    _ = lam • (x - xA) := by module

private lemma sub_center_eq_smul {X : Type*} [AddCommGroup X] [Module ℝ X]
    {xB xA : X} {lam : ℝ} (hlam : lam - 1 ≠ 0) :
    let c := (lam - 1)⁻¹ • (lam • xA - xB)
    xA - xB = (lam - 1) • (c - xA) := by
  intro c
  have hc : (lam - 1) • c = lam • xA - xB := smul_inv_smul₀ hlam _
  calc
    xA - xB = (lam • xA - xB) - (lam - 1) • xA := by module
    _ = (lam - 1) • c - (lam - 1) • xA := by rw [hc]
    _ = (lam - 1) • (c - xA) := by rw [← smul_sub]

private lemma mem_closedBall_iff_inv_homothety {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {xB xA y : X} {rB rA : ℝ} (hrA : 0 < rA) (hr : rA < rB) :
    let lam := rB / rA
    let c := (lam - 1)⁻¹ • (lam • xA - xB)
    y ∈ Metric.closedBall xB rB ↔ c + lam⁻¹ • (y - c) ∈ Metric.closedBall xA rA := by
  intro lam c
  have hlam : 1 < lam := (one_lt_div hrA).mpr hr
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hlam_sub : lam - 1 ≠ 0 := by linarith
  have hrel : y - xB = lam • ((c + lam⁻¹ • (y - c)) - xA) := by
    have h1 := homothety_sub_center_eq (xB := xB) (xA := xA) (x := c + lam⁻¹ • (y - c)) hlam_sub
    dsimp only at h1
    have h2 : c + lam • ((c + lam⁻¹ • (y - c)) - c) = y := by
      rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul, add_sub_cancel]
    rwa [h2] at h1
  rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm, hrel, norm_smul,
    Real.norm_of_nonneg hlam_pos.le]
  have hrB : rB = lam * rA := (div_mul_cancel₀ rB hrA.ne').symm
  rw [hrB]
  exact mul_le_mul_iff_right₀ hlam_pos

private lemma homothety_center_not_mem_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {xB xA : X} {rB rA : ℝ} (hrA : 0 < rA) (hr : rA < rB)
    (hne : (Metric.ball xA rA \ Metric.closedBall xB rB).Nonempty) :
    let lam := rB / rA
    (lam - 1)⁻¹ • (lam • xA - xB) ∉ Metric.closedBall xA rA := by
  intro lam hc
  obtain ⟨x₀, hx₀A, hx₀B⟩ := hne
  have hlam : 1 < lam := (one_lt_div hrA).mpr hr
  have hlam_sub_pos : 0 < lam - 1 := by linarith
  have hsub := sub_center_eq_smul (xB := xB) (xA := xA) hlam_sub_pos.ne'
  dsimp only at hsub
  have hc_norm : ‖(lam - 1)⁻¹ • (lam • xA - xB) - xA‖ ≤ rA := by
    rwa [Metric.mem_closedBall, dist_eq_norm] at hc
  have hdistAB : dist xA xB ≤ rB - rA := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hlam_sub_pos.le]
    have hmul : (lam - 1) * ‖(lam - 1)⁻¹ • (lam • xA - xB) - xA‖ ≤ (lam - 1) * rA :=
      mul_le_mul_of_nonneg_left hc_norm hlam_sub_pos.le
    have hrad : (lam - 1) * rA = rB - rA := by
      dsimp only [lam]
      rw [sub_mul, div_mul_cancel₀ rB hrA.ne', one_mul]
    linarith
  have hdist0A : dist x₀ xA < rA := Metric.mem_ball.mp hx₀A
  have hdist0B : dist x₀ xB ≤ rB := by
    linarith [dist_triangle x₀ xA xB]
  exact hx₀B (Metric.mem_closedBall.mpr hdist0B)

/-- Lemma 3.1 of Ilyukhin (`arXiv:2606.27583`): in a finite-dimensional real normed space, if
`B = Metric.closedBall xB rB` and `A = Metric.ball xA rA` with `rA < rB` and `A \ B` is nonempty,
then `A \ B` is contractible. -/
theorem contractibleSpace_ball_diff_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {xB xA : X} {rB rA : ℝ}
    (hr : rA < rB) (hne : (Metric.ball xA rA \ Metric.closedBall xB rB).Nonempty) :
    ContractibleSpace (↥(Metric.ball xA rA \ Metric.closedBall xB rB)) := by
  obtain ⟨x₀, hx₀A, hx₀B⟩ := hne
  have hne' : (Metric.ball xA rA \ Metric.closedBall xB rB).Nonempty := ⟨x₀, hx₀A, hx₀B⟩
  have hrA : 0 < rA := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hx₀A)
  let lam : ℝ := rB / rA
  have hlam : 1 < lam := (one_lt_div hrA).mpr hr
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  let c : X := (lam - 1)⁻¹ • (lam • xA - xB)
  have hc_not_mem : c ∉ Metric.closedBall xA rA :=
    homothety_center_not_mem_closedBall hrA hr hne'
  let A₀ : Set X := Metric.closedBall (xA - c) rA
  have hA₀_compact : IsCompact A₀ := isCompact_closedBall (xA - c) rA
  have hA₀_closed : IsClosed A₀ := hA₀_compact.isClosed
  have hA₀_conv : Convex ℝ A₀ := convex_closedBall (xA - c) rA
  have hA₀_bdd : Bornology.IsBounded A₀ := hA₀_compact.isBounded
  have hintA₀ : interior A₀ = Metric.ball (xA - c) rA :=
    interior_closedBall_eq_ball (xA - c) hrA
  have h0_not_A₀ : (0 : X) ∉ A₀ := by
    rw [Metric.mem_closedBall, dist_zero_left, norm_sub_rev]
    intro hle
    exact hc_not_mem (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
  have hcenter_mem_int : xA - c ∈ interior A₀ := by
    rw [hintA₀]
    exact Metric.mem_ball_self hrA
  let V : Set X := { v ∈ Metric.sphere (0 : X) 1 | ∃ t : ℝ, 0 < t ∧ t • v ∈ interior A₀ }
  let K : Set X := { y : X | ∃ t : ℝ, 0 < t ∧ t • y ∈ interior A₀ }
  have hK_nonempty : K.Nonempty := ⟨xA - c, 1, zero_lt_one, by rwa [one_smul]⟩
  have h0_not_K : (0 : X) ∉ K := by
    rintro ⟨t, _, ht⟩
    rw [smul_zero] at ht
    exact h0_not_A₀ (interior_subset ht)
  have hK_open : IsOpen K := by
    have hK_eq : K = ⋃ t : { t : ℝ // 0 < t }, (fun y : X ↦ t.1 • y) ⁻¹' interior A₀ := by
      ext y
      simp [K]
    rw [hK_eq]
    refine isOpen_iUnion fun t ↦ ?_
    exact isOpen_interior.preimage (continuous_const.smul continuous_id)
  have hK_conv : Convex ℝ K := by
    rintro y₁ ⟨t₁, ht₁, hy₁⟩ y₂ ⟨t₂, ht₂, hy₂⟩ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab
      subst hab
      simpa using ⟨t₂, ht₂, hy₂⟩
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [add_zero] at hab
        subst hab
        simpa using ⟨t₁, ht₁, hy₁⟩
      · let d := a / t₁ + b / t₂
        have hd_pos : 0 < d := add_pos (div_pos ha_pos ht₁) (div_pos hb_pos ht₂)
        let t := d⁻¹
        have ht_pos : 0 < t := inv_pos.mpr hd_pos
        let α := t * (a / t₁)
        let β := t * (b / t₂)
        have hα_nonneg : 0 ≤ α := mul_nonneg ht_pos.le (div_nonneg ha ht₁.le)
        have hβ_nonneg : 0 ≤ β := mul_nonneg ht_pos.le (div_nonneg hb ht₂.le)
        have hαβ : α + β = 1 := by
          dsimp only [α, β, t]
          rw [← mul_add, inv_mul_cancel₀ hd_pos.ne']
        have hcomb : α • (t₁ • y₁) + β • (t₂ • y₂) = t • (a • y₁ + b • y₂) := by
          rw [smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
          congr 2
          · dsimp only [α]
            rw [mul_assoc, div_mul_cancel₀ a ht₁.ne']
          · dsimp only [β]
            rw [mul_assoc, div_mul_cancel₀ b ht₂.ne']
        refine ⟨t, ht_pos, ?_⟩
        rw [← hcomb]
        exact hA₀_conv.interior hy₁ hy₂ hα_nonneg hβ_nonneg hαβ
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hK_conv hK_open h0_not_K
  have hf_pos : ∀ y ∈ K, 0 < f y := by
    intro y hy
    have h0 := hf y hy
    rwa [map_zero] at h0
  have hK_smul : ∀ {y : X} {s : ℝ}, 0 < s → y ∈ K → s • y ∈ K := by
    rintro y s hs ⟨t, ht, hy⟩
    refine ⟨t / s, div_pos ht hs, ?_⟩
    rwa [smul_smul, div_mul_cancel₀ t hs.ne']
  let D₀ : Set X := { y ∈ K | f y = 1 }
  have hD₀_nonempty : D₀.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hK_nonempty
    have hfy₀ : 0 < f y₀ := hf_pos y₀ hy₀
    refine ⟨(f y₀)⁻¹ • y₀, hK_smul (inv_pos.mpr hfy₀) hy₀, ?_⟩
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hfy₀.ne']
  have hD₀_conv : Convex ℝ D₀ := by
    rintro y₁ ⟨hy₁K, hfy₁⟩ y₂ ⟨hy₂K, hfy₂⟩ a b ha hb hab
    refine ⟨hK_conv hy₁K hy₂K ha hb hab, ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfy₁, hfy₂, mul_one, mul_one, hab]
  have hcD₀ : ContractibleSpace D₀ := hD₀_conv.contractibleSpace hD₀_nonempty
  have hV_sub_K : V ⊆ K := fun _ hv ↦ hv.2
  have homeoVD₀ : V ≃ₜ D₀ :=
    { toFun := fun v ↦
        ⟨(f v.1)⁻¹ • v.1,
          hK_smul (inv_pos.mpr (hf_pos v.1 (hV_sub_K v.2))) (hV_sub_K v.2),
          by
            have hfv : f v.1 ≠ 0 := (hf_pos v.1 (hV_sub_K v.2)).ne'
            rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hfv]⟩
      invFun := fun y ↦
        ⟨‖y.1‖⁻¹ • y.1, by
          have hy_ne : y.1 ≠ 0 := by
            intro h0
            have h1 := y.2.2
            rw [h0, map_zero] at h1
            exact zero_ne_one h1
          have hnorm_pos : 0 < ‖y.1‖ := norm_pos_iff.mpr hy_ne
          refine ⟨?_, ?_⟩
          · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
              hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
          · obtain ⟨t, ht, hty⟩ := y.2.1
            refine ⟨t * ‖y.1‖, mul_pos ht hnorm_pos, ?_⟩
            rwa [smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', mul_one]⟩
      left_inv := fun v ↦ by
        ext
        have hfv : 0 < f v.1 := hf_pos v.1 (hV_sub_K v.2)
        have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2.1
        have hnorm : ‖(f v.1)⁻¹ • v.1‖ = (f v.1)⁻¹ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfv.le), hv1, mul_one]
        dsimp only
        rw [hnorm, inv_inv, smul_smul, mul_inv_cancel₀ hfv.ne', one_smul]
      right_inv := fun y ↦ by
        ext
        have hy_ne : y.1 ≠ 0 := by
          intro h0
          have h1 := y.2.2
          rw [h0, map_zero] at h1
          exact zero_ne_one h1
        have hnorm_pos : 0 < ‖y.1‖ := norm_pos_iff.mpr hy_ne
        have hfy : f (‖y.1‖⁻¹ • y.1) = ‖y.1‖⁻¹ := by
          rw [map_smul, smul_eq_mul, y.2.2, mul_one]
        dsimp only
        rw [hfy, inv_inv, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.smul ?_ continuous_subtype_val) _
        refine Continuous.inv₀ (f.continuous.comp continuous_subtype_val) fun v ↦ ?_
        exact (hf_pos v.1 (hV_sub_K v.2)).ne'
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.smul ?_ continuous_subtype_val) _
        refine Continuous.inv₀ (continuous_norm.comp continuous_subtype_val) fun y ↦ ?_
        rw [norm_ne_zero_iff]
        intro h0
        have h1 := y.2.2
        rw [h0, map_zero] at h1
        exact zero_ne_one h1 }
  have hcV : ContractibleSpace V := homeoVD₀.contractibleSpace
  let t₁ : X → ℝ := rayEntryTime A₀
  let t₂ : X → ℝ := fun v ↦ min (rayExitTime A₀ v) (lam * rayEntryTime A₀ v)
  have ht₁_pos : ∀ v ∈ V, 0 < t₁ v := by
    intro v hv
    have hnonneg : 0 ≤ t₁ v := rayEntryTime_nonneg hv.2
    refine lt_of_le_of_ne hnonneg (Ne.symm ?_)
    intro hzero
    have hcl : rayEntryTime A₀ v • v ∈ closure (interior A₀) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hne_set : { u : ℝ | 0 < u ∧ u • v ∈ interior A₀ }.Nonempty := hv.2
      have hlt_inf : sInf { u : ℝ | 0 < u ∧ u • v ∈ interior A₀ } <
          rayEntryTime A₀ v + ε := by
        rw [← rayEntryTime_def]
        exact lt_add_of_pos_right (rayEntryTime A₀ v) hε
      obtain ⟨s, hs, hs_lt⟩ := exists_lt_of_csInf_lt hne_set hlt_inf
      have hle_s : rayEntryTime A₀ v ≤ s := by
        rw [rayEntryTime_def]
        exact csInf_le ⟨0, fun _ ht ↦ ht.1.le⟩ hs
      refine ⟨s • v, hs.2, ?_⟩
      rw [dist_comm, dist_eq_norm, ← sub_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hle_s), mem_sphere_zero_iff_norm.mp hv.1, mul_one]
      linarith
    have h0_mem : (0 : X) ∈ A₀ := by
      have := hA₀_closed.closure_subset (closure_mono interior_subset hcl)
      rwa [show rayEntryTime A₀ v = 0 from hzero, zero_smul] at this
    exact h0_not_A₀ h0_mem
  have ht₁_lt_t₂ : ∀ v ∈ V, t₁ v < t₂ v := by
    intro v hv
    refine lt_min (rayEntryTime_lt_rayExitTime hA₀_bdd hv.1 hv.2) ?_
    exact lt_mul_of_one_lt_left (ht₁_pos v hv) hlam
  have ht₁_cont : ContinuousOn t₁ V :=
    continuousOn_rayEntryTime hA₀_closed hA₀_conv hA₀_bdd (fun _ hv ↦ hv.1) (fun _ hv ↦ hv.2)
  have h_exit_cont : ContinuousOn (rayExitTime A₀) V :=
    continuousOn_rayExitTime hA₀_closed hA₀_conv hA₀_bdd (fun _ hv ↦ hv.1) (fun _ hv ↦ hv.2)
  have ht₂_cont : ContinuousOn t₂ V :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp h_exit_cont).min
        (continuousOn_iff_continuous_domRestrict.mp (continuousOn_const.mul ht₁_cont)))
  let mid : X → ℝ := fun v ↦ (t₁ v + t₂ v) / 2
  have hmid_cont : ContinuousOn mid V := (ht₁_cont.add ht₂_cont).div_const 2
  have hS_iff : ∀ x : X, x ∈ Metric.ball xA rA \ Metric.closedBall xB rB ↔
      ∃ (hxc : x ≠ c),
        ‖x - c‖⁻¹ • (x - c) ∈ V ∧
        t₁ (‖x - c‖⁻¹ • (x - c)) < ‖x - c‖ ∧
        ‖x - c‖ < t₂ (‖x - c‖⁻¹ • (x - c)) := by
    intro x
    constructor
    · rintro ⟨hxA, hxB⟩
      have hxc : x ≠ c := by
        intro h
        subst h
        exact hc_not_mem (Metric.ball_subset_closedBall hxA)
      have hτ_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
      set τ := ‖x - c‖
      set v := τ⁻¹ • (x - c)
      have hv_sphere : v ∈ Metric.sphere (0 : X) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ_pos.le),
          inv_mul_cancel₀ hτ_pos.ne']
      have hxv : c + τ • v = x := by
        dsimp only [v]
        rw [smul_smul, mul_inv_cancel₀ hτ_pos.ne', one_smul, add_sub_cancel]
      have hτv_int : τ • v ∈ interior A₀ := by
        rw [hintA₀, Metric.mem_ball, dist_eq_norm]
        have heq : τ • v - (xA - c) = x - xA := by
          rw [← sub_add_cancel x c]
          have : x - c = τ • v := by rw [← hxv, add_sub_cancel_left]
          rw [this]
          module
        rw [heq, ← dist_eq_norm]
        exact Metric.mem_ball.mp hxA
      have hvV : v ∈ V := ⟨hv_sphere, τ, hτ_pos, hτv_int⟩
      have hray_int := (ray_interior_mem_iff hA₀_conv hA₀_bdd hv_sphere
        ⟨τ, hτ_pos, hτv_int⟩ τ hτ_pos).mp hτv_int
      have hinv_not_A₀ : (lam⁻¹ * τ) • v ∉ A₀ := by
        intro hmem
        apply hxB
        have hinv_iff := mem_closedBall_iff_inv_homothety (xB := xB) (xA := xA) (y := x) hrA hr
        dsimp only at hinv_iff
        rw [hinv_iff]
        dsimp only [lam, c] at hmem ⊢
        rw [Metric.mem_closedBall, dist_eq_norm] at hmem ⊢
        have heq : c + lam⁻¹ • (x - c) - xA = (lam⁻¹ * τ) • v - (xA - c) := by
          have : x - c = τ • v := by rw [← hxv, add_sub_cancel_left]
          rw [this, smul_smul]
          module
        rwa [heq]
      have hinv_pos : 0 < lam⁻¹ * τ := mul_pos (inv_pos.mpr hlam_pos) hτ_pos
      rw [ray_mem_iff_of_isClosed hA₀_closed hA₀_conv hA₀_bdd hv_sphere
        ⟨τ, hτ_pos, hτv_int⟩ (lam⁻¹ * τ) hinv_pos, not_and_or] at hinv_not_A₀
      have hlt_lam : τ < lam * t₁ v := by
        rcases hinv_not_A₀ with h1 | h2
        · rw [not_le] at h1
          exact (inv_mul_lt_iff₀ hlam_pos).mp h1
        · exfalso
          apply h2
          have hle : lam⁻¹ * τ ≤ τ :=
            mul_le_of_le_one_left hτ_pos.le (inv_le_one_of_one_le₀ hlam.le)
          exact hle.trans hray_int.2.le
      exact ⟨hxc, hvV, hray_int.1, lt_min hray_int.2 hlt_lam⟩
    · rintro ⟨hxc, hvV, hlo, hhi⟩
      have hτ_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
      set τ := ‖x - c‖
      set v := τ⁻¹ • (x - c)
      have hxv : c + τ • v = x := by
        dsimp only [v]
        rw [smul_smul, mul_inv_cancel₀ hτ_pos.ne', one_smul, add_sub_cancel]
      have hhi_exit : τ < rayExitTime A₀ v := lt_of_lt_of_le hhi (min_le_left _ _)
      have hhi_lam : τ < lam * t₁ v := lt_of_lt_of_le hhi (min_le_right _ _)
      have hτv_int : τ • v ∈ interior A₀ :=
        (ray_interior_mem_iff hA₀_conv hA₀_bdd hvV.1 hvV.2 τ hτ_pos).mpr ⟨hlo, hhi_exit⟩
      refine ⟨?_, ?_⟩
      · rw [hintA₀, Metric.mem_ball, dist_eq_norm] at hτv_int
        rw [Metric.mem_ball, dist_eq_norm]
        have heq : x - xA = τ • v - (xA - c) := by
          rw [← hxv]
          module
        rwa [heq]
      · intro hxB
        have hinv_iff := mem_closedBall_iff_inv_homothety (xB := xB) (xA := xA) (y := x) hrA hr
        dsimp only at hinv_iff
        rw [hinv_iff] at hxB
        have hinv_pos : 0 < lam⁻¹ * τ := mul_pos (inv_pos.mpr hlam_pos) hτ_pos
        have hmem_A₀ : (lam⁻¹ * τ) • v ∈ A₀ := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hxB ⊢
          have heq : (lam⁻¹ * τ) • v - (xA - c) = c + lam⁻¹ • (x - c) - xA := by
            have : x - c = τ • v := by rw [← hxv, add_sub_cancel_left]
            rw [this, smul_smul]
            module
          rwa [heq]
        have hle := ((ray_mem_iff_of_isClosed hA₀_closed hA₀_conv hA₀_bdd hvV.1 hvV.2
          (lam⁻¹ * τ) hinv_pos).mp hmem_A₀).1
        have hlt : lam⁻¹ * τ < t₁ v := (inv_mul_lt_iff₀ hlam_pos).mpr hhi_lam
        linarith
  let S := ↥(Metric.ball xA rA \ Metric.closedBall xB rB)
  have hS_ne_c : ∀ x : S, x.1 ≠ c := fun x ↦ ((hS_iff x.1).mp x.2).1
  let dir : S → V := fun x ↦
    ⟨‖x.1 - c‖⁻¹ • (x.1 - c), ((hS_iff x.1).mp x.2).2.1⟩
  have hdir_cont : Continuous dir := by
    refine Continuous.subtype_mk (Continuous.smul ?_
      (continuous_subtype_val.sub continuous_const)) _
    refine Continuous.inv₀ (continuous_norm.comp (continuous_subtype_val.sub continuous_const))
      fun x ↦ ?_
    rw [norm_ne_zero_iff]
    exact sub_ne_zero.mpr (hS_ne_c x)
  let embed : V → S := fun v ↦
    ⟨c + mid v.1 • v.1, by
      rw [hS_iff]
      have hmid_pos : 0 < mid v.1 := by
        have := ht₁_pos v.1 v.2
        have := ht₁_lt_t₂ v.1 v.2
        dsimp only [mid]
        linarith
      have hnorm : ‖(c + mid v.1 • v.1) - c‖ = mid v.1 := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hmid_pos.le,
          mem_sphere_zero_iff_norm.mp v.2.1, mul_one]
      have hunit : ‖(c + mid v.1 • v.1) - c‖⁻¹ • ((c + mid v.1 • v.1) - c) = v.1 := by
        rw [hnorm, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hmid_pos.ne', one_smul]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        have : ‖(c + mid v.1 • v.1) - c‖ = 0 := by rw [h, sub_self, norm_zero]
        linarith
      · rw [hunit]; exact v.2
      · rw [hunit, hnorm]
        have := ht₁_lt_t₂ v.1 v.2
        dsimp only [mid]
        linarith
      · rw [hunit, hnorm]
        have := ht₁_lt_t₂ v.1 v.2
        dsimp only [mid]
        linarith⟩
  have hembed_cont : Continuous embed := by
    refine Continuous.subtype_mk (continuous_const.add (Continuous.smul ?_
      continuous_subtype_val)) _
    exact continuousOn_iff_continuous_domRestrict.mp hmid_cont
  obtain ⟨v₀, ⟨HV⟩⟩ := exists_homotopy_id_const_of_contractibleSpace (X := V)
  let clamp : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hclamp_cont : Continuous clamp := continuous_projIcc
  let radStep : I × S → S := fun w ↦
    ⟨c + ((1 - min 1 (2 * (w.1 : ℝ))) * ‖w.2.1 - c‖ +
      min 1 (2 * (w.1 : ℝ)) * mid (dir w.2).1) • (dir w.2).1, by
      rw [hS_iff]
      set v := (dir w.2).1
      have hvV : v ∈ V := (dir w.2).2
      have hbounds : t₁ v < ‖w.2.1 - c‖ ∧ ‖w.2.1 - c‖ < t₂ v :=
        ((hS_iff w.2.1).mp w.2.2).2.2
      set τ := ‖w.2.1 - c‖
      set s₂ := min 1 (2 * (w.1 : ℝ))
      set r := (1 - s₂) * τ + s₂ * mid v
      have hs₂_nonneg : 0 ≤ s₂ := le_min zero_le_one (by linarith [w.1.2.1])
      have hs₂_le_one : s₂ ≤ 1 := min_le_left _ _
      have h1 : 0 ≤ 1 - s₂ := by linarith
      have hr_lo : t₁ v < r := by
        have hmid_lo : t₁ v < mid v := by
          have := ht₁_lt_t₂ v hvV; dsimp only [mid]; linarith
        rcases eq_or_lt_of_le hs₂_nonneg with hs0 | hs_pos
        · dsimp only [r]
          rw [← hs0]
          linarith [hbounds.1]
        · nlinarith [hbounds.1, hmid_lo, mul_pos hs_pos (sub_pos.mpr hmid_lo)]
      have hr_hi : r < t₂ v := by
        have hmid_hi : mid v < t₂ v := by
          have := ht₁_lt_t₂ v hvV; dsimp only [mid]; linarith
        rcases eq_or_lt_of_le hs₂_nonneg with hs0 | hs_pos
        · dsimp only [r]
          rw [← hs0]
          linarith [hbounds.2]
        · nlinarith [hbounds.2, hmid_hi, mul_pos hs_pos (sub_pos.mpr hmid_hi)]
      have hr_pos : 0 < r := (ht₁_pos v hvV).trans hr_lo
      have hnorm : ‖(c + r • v) - c‖ = r := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le,
          mem_sphere_zero_iff_norm.mp hvV.1, mul_one]
      have hunit : ‖(c + r • v) - c‖⁻¹ • ((c + r • v) - c) = v := by
        rw [hnorm, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        have : ‖(c + r • v) - c‖ = 0 := by rw [h, sub_self, norm_zero]
        linarith
      · rw [hunit]; exact hvV
      · rw [hunit, hnorm]; exact hr_lo
      · rw [hunit, hnorm]; exact hr_hi⟩
  have hradStep_cont : Continuous radStep := by
    refine Continuous.subtype_mk (continuous_const.add (Continuous.smul ?_
      (continuous_subtype_val.comp (hdir_cont.comp continuous_snd)))) _
    have hs₂ : Continuous fun w : I × S ↦ min (1 : ℝ) (2 * (w.1 : ℝ)) :=
      continuous_const.min (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    have hnorm : Continuous fun w : I × S ↦ ‖w.2.1 - c‖ :=
      continuous_norm.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_const)
    have hmid_s : Continuous fun w : I × S ↦ mid (dir w.2).1 :=
      (continuousOn_iff_continuous_domRestrict.mp hmid_cont).comp (hdir_cont.comp continuous_snd)
    exact ((continuous_const.sub hs₂).mul hnorm).add (hs₂.mul hmid_s)
  let H_fun : I × S → S := fun w ↦
    if (w.1 : ℝ) ≤ 1 / 2 then radStep w
    else embed (HV (clamp (2 * (w.1 : ℝ) - 1), dir w.2))
  have hH_cont : Continuous H_fun := by
    refine Continuous.if_le hradStep_cont ?_
      (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    · refine hembed_cont.comp (HV.continuous.comp ((hclamp_cont.comp ?_).prodMk
        (hdir_cont.comp continuous_snd)))
      exact (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
        continuous_const
    · intro w hw
      have h0 : 2 * (w.1 : ℝ) - 1 = 0 := by linarith
      have hclamp0 : clamp (2 * (w.1 : ℝ) - 1) = 0 := by
        rw [h0]
        exact Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
      rw [hclamp0, HV.apply_zero]
      ext
      dsimp only [radStep, embed, dir]
      have hmin : min (1 : ℝ) (2 * (w.1 : ℝ)) = 1 :=
        min_eq_left (by linarith : (1 : ℝ) ≤ 2 * (w.1 : ℝ))
      rw [hmin]
      simp only [ContinuousMap.id_apply, sub_self, zero_mul, zero_add, one_mul]
  refine contractibleSpace_of_homotopy_id_const (embed v₀) ⟨⟨H_fun, hH_cont⟩, ?_, ?_⟩
  · intro x
    dsimp only [H_fun]
    split_ifs with h
    · ext
      dsimp only [radStep, dir]
      norm_num
      have hτ_pos : 0 < ‖x.1 - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hS_ne_c x))
      rw [smul_smul, mul_inv_cancel₀ hτ_pos.ne', one_smul, add_sub_cancel]
    · exfalso; norm_num at h
  · intro x
    dsimp only [H_fun]
    split_ifs with h
    · exfalso; norm_num at h
    · have hclamp1 : clamp (2 * ((1 : I) : ℝ) - 1) = 1 := by
        norm_num [clamp]
      rw [hclamp1, HV.apply_one]
      rfl

/-- Lemma 3.1 of Ilyukhin (`arXiv:2606.27583`) for finite-dimensional complex normed spaces
(Definition 2.1, `main.tex:86`): if `B = Metric.closedBall xB rB` and `A = Metric.ball xA rA`
with `rA < rB` and `A \ B` is nonempty, then `A \ B` is contractible. -/
theorem contractibleSpace_ball_diff_closedBall_complex {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FiniteDimensional ℂ X] {xB xA : X} {rB rA : ℝ}
    (hr : rA < rB) (hne : (Metric.ball xA rA \ Metric.closedBall xB rB).Nonempty) :
    ContractibleSpace (↥(Metric.ball xA rA \ Metric.closedBall xB rB)) := by
  have : FiniteDimensional ℝ ℂ :=
    (Complex.equivRealProdCLM.symm : (ℝ × ℝ) ≃L[ℝ] ℂ).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ X := Module.Finite.trans ℂ X
  exact contractibleSpace_ball_diff_closedBall hr hne

end Lemma31

section Definition32

/-- The cone of positive-scalar directions from a basepoint `xB` through a set `S` in a real
normed space (Definition 3.2 of Ilyukhin, `arXiv:2606.27583`). -/
def directionCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (xB : X) (S : Set X) : Set X :=
  { y : X | ∃ t : ℝ, 0 < t ∧ ∃ x ∈ S, y = t • (x - xB) }

/-- Unfolding equation for `directionCone`. -/
theorem directionCone_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (xB : X) (S : Set X) :
    directionCone xB S = { y : X | ∃ t : ℝ, 0 < t ∧ ∃ x ∈ S, y = t • (x - xB) } := by
  unfold directionCone
  rfl

/-- Membership characterization for `directionCone`. -/
@[simp]
theorem mem_directionCone_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {xB y : X} {S : Set X} :
    y ∈ directionCone xB S ↔ ∃ t : ℝ, 0 < t ∧ ∃ x ∈ S, y = t • (x - xB) := by
  unfold directionCone
  rfl

/-- A real normed space `X` satisfies the convex cone property if whenever `rA < rB` and
`Metric.ball xA rA \ Metric.closedBall xB rB` is nonempty, the cone of directions from `xB`
through `Metric.ball xA rA \ Metric.closedBall xB rB` is convex (Definition 3.2 of Ilyukhin,
`arXiv:2606.27583`). -/
def ConvexConeProperty (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (xB xA : X) (rB rA : ℝ), rA < rB →
    (Metric.ball xA rA \ Metric.closedBall xB rB).Nonempty →
    Convex ℝ (directionCone xB (Metric.ball xA rA \ Metric.closedBall xB rB))

/-- Unfolding equation for `ConvexConeProperty`. -/
theorem convexConeProperty_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ConvexConeProperty X ↔
      ∀ (xB xA : X) (rB rA : ℝ), rA < rB →
        (Metric.ball xA rA \ Metric.closedBall xB rB).Nonempty →
        Convex ℝ (directionCone xB (Metric.ball xA rA \ Metric.closedBall xB rB)) := by
  unfold ConvexConeProperty
  rfl

end Definition32

section Lemma33

private noncomputable def euclidNorm (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

private noncomputable def euclidUnit (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / euclidNorm p, p.2 / euclidNorm p)

private lemma euclidNorm_pos {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < euclidNorm p := by
  refine Real.sqrt_pos.mpr ?_
  have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (Prod.ext h.1 h.2)
  rcases hne with h1 | h2
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)

private lemma euclidUnit_sq_sum {p : ℝ × ℝ} (hp : p ≠ 0) :
    (euclidUnit p).1 ^ 2 + (euclidUnit p).2 ^ 2 = 1 := by
  have hn : 0 < euclidNorm p := euclidNorm_pos hp
  have hsq : euclidNorm p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  dsimp only [euclidUnit]
  rw [div_pow, div_pow, ← add_div, hsq, div_self (hsq ▸ pow_ne_zero 2 hn.ne')]

private lemma exists_cos_sin_eq {w : ℝ × ℝ} (hw : w.1 ^ 2 + w.2 ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = w.1 ∧ Real.sin θ = w.2 := by
  have hw1_lo : -1 ≤ w.1 := by nlinarith [sq_nonneg w.2]
  have hw1_hi : w.1 ≤ 1 := by nlinarith [sq_nonneg w.2]
  have hsin_arccos : Real.sin (Real.arccos w.1) = |w.2| := by
    rw [Real.sin_arccos]
    have : 1 - w.1 ^ 2 = w.2 ^ 2 := by linarith
    rw [this, Real.sqrt_sq_eq_abs]
  by_cases hw2 : 0 ≤ w.2
  · refine ⟨Real.arccos w.1, Real.cos_arccos hw1_lo hw1_hi, ?_⟩
    rw [hsin_arccos, abs_of_nonneg hw2]
  · push Not at hw2
    refine ⟨-Real.arccos w.1, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hw1_lo hw1_hi]
    · rw [Real.sin_neg, hsin_arccos, abs_of_neg hw2, neg_neg]

private noncomputable def planeRot (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos θ + p.2 * Real.sin θ, -p.1 * Real.sin θ + p.2 * Real.cos θ)

private noncomputable def planeRotInv (θ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 * Real.cos θ - q.2 * Real.sin θ, q.1 * Real.sin θ + q.2 * Real.cos θ)

private lemma planeRot_sq_sum (θ : ℝ) (p : ℝ × ℝ) :
    (planeRot θ p).1 ^ 2 + (planeRot θ p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  dsimp only [planeRot]
  have hcs := Real.cos_sq_add_sin_sq θ
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * hcs

private lemma planeRotInv_planeRot (θ : ℝ) (p : ℝ × ℝ) :
    planeRotInv θ (planeRot θ p) = p := by
  dsimp only [planeRot, planeRotInv]
  have hcs := Real.cos_sq_add_sin_sq θ
  ext
  · linear_combination p.1 * hcs
  · linear_combination p.2 * hcs

private lemma planeRot_planeRotInv (θ : ℝ) (q : ℝ × ℝ) :
    planeRot θ (planeRotInv θ q) = q := by
  dsimp only [planeRot, planeRotInv]
  have hcs := Real.cos_sq_add_sin_sq θ
  ext
  · linear_combination q.1 * hcs
  · linear_combination q.2 * hcs

private lemma planeRotInv_smul (θ t : ℝ) (q : ℝ × ℝ) :
    planeRotInv θ (t • q) = t • planeRotInv θ q := by
  ext <;> dsimp only [planeRotInv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private lemma unit_circle_eq_one_zero_of_fst_gt_neg_one {q : ℝ × ℝ}
    (hq : q.1 ^ 2 + q.2 ^ 2 = 1) (hgt : -1 < q.1) (hy : q.2 = 0) :
    q = (1, 0) := by
  rw [hy] at hq
  have hx : q.1 = 1 := by nlinarith
  exact Prod.ext hx hy

private lemma unit_circle_eq_or_neg_of_det_zero {w q : ℝ × ℝ}
    (hw : w.1 ^ 2 + w.2 ^ 2 = 1) (hq : q.1 ^ 2 + q.2 ^ 2 = 1)
    (hdet : w.1 * q.2 = w.2 * q.1) :
    q = w ∨ q = -w := by
  have hdot_sq : (w.1 * q.1 + w.2 * q.2) ^ 2 = 1 := by
    have hid : (w.1 * q.2 - w.2 * q.1) ^ 2 + (w.1 * q.1 + w.2 * q.2) ^ 2 =
        (w.1 ^ 2 + w.2 ^ 2) * (q.1 ^ 2 + q.2 ^ 2) := by ring
    rw [hw, hq, mul_one, hdet, sub_self, sq, zero_mul, zero_add] at hid
    exact hid
  have hdot : w.1 * q.1 + w.2 * q.2 = 1 ∨ w.1 * q.1 + w.2 * q.2 = -1 :=
    sq_eq_one_iff.mp hdot_sq
  rcases hdot with h1 | hm1
  · left
    ext
    · linear_combination w.1 * h1 - w.2 * hdet - q.1 * hw
    · linear_combination w.2 * h1 + w.1 * hdet - q.2 * hw
  · right
    ext
    · simp only [Prod.fst_neg]
      linear_combination w.1 * hm1 - w.2 * hdet - q.1 * hw
    · simp only [Prod.snd_neg]
      linear_combination w.2 * hm1 + w.1 * hdet - q.2 * hw

private lemma exists_path_mem_of_pos_snd {q : I → ℝ × ℝ} (hq_cont : Continuous q)
    (hq_circle : ∀ s : I, (q s).1 ^ 2 + (q s).2 ^ 2 = 1)
    (hq_gt : ∀ s : I, -1 < (q s).1)
    (hq0 : q 0 = (1, 0))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hu2 : 0 < (q 1).2) :
    ∃ (r : ℝ) (s : I), 0 < r ∧ c₁ • (1, 0) + c₂ • q 1 = r • q s := by
  let u := q 1
  let z : ℝ × ℝ := c₁ • (1, 0) + c₂ • u
  have hz_eq : z = (c₁ + c₂ * u.1, c₂ * u.2) := by
    ext <;> simp [z]
  have hz_ne : z ≠ 0 := by
    intro h0
    have h2 : c₂ * u.2 = 0 := by
      have := congrArg Prod.snd h0
      rw [hz_eq] at this
      exact this
    linarith [mul_pos hc₂ hu2]
  let r : ℝ := euclidNorm z
  have hr_pos : 0 < r := euclidNorm_pos hz_ne
  let w_mid : ℝ × ℝ := euclidUnit z
  have hw_mid_circle : w_mid.1 ^ 2 + w_mid.2 ^ 2 = 1 := euclidUnit_sq_sum hz_ne
  have hw_mid_snd_pos : 0 < w_mid.2 := by
    have hz2 : z.2 = c₂ * u.2 := congrArg Prod.snd hz_eq
    dsimp only [w_mid, euclidUnit]
    rw [hz2]
    exact div_pos (mul_pos hc₂ hu2) hr_pos
  let Z0 : Set I := { s : I | (q s).2 = 0 }
  have hZ0_closed : IsClosed Z0 := isClosed_eq (continuous_snd.comp hq_cont) continuous_const
  let A : Set ℝ := Subtype.val '' Z0
  have hA_compact : IsCompact A := hZ0_closed.isCompact.image continuous_subtype_val
  have hA_closed : IsClosed A := hA_compact.isClosed
  have hA_bdd : BddAbove A := hA_compact.bddAbove
  have h0_mem_A : (0 : ℝ) ∈ A := ⟨0, by simp [Z0, hq0], rfl⟩
  let t₀ : ℝ := sSup A
  have ht₀_mem_A : t₀ ∈ A := hA_closed.csSup_mem ⟨0, h0_mem_A⟩ hA_bdd
  obtain ⟨s₀, hs₀Z, hs₀_val⟩ := ht₀_mem_A
  have hqs₀ : q s₀ = (1, 0) :=
    unit_circle_eq_one_zero_of_fst_gt_neg_one (hq_circle s₀) (hq_gt s₀) hs₀Z
  have ht₀_lt_one : t₀ < 1 := by
    refine lt_of_le_of_ne (hs₀_val ▸ s₀.2.2) ?_
    intro h1
    have hs₀1 : s₀ = 1 := Subtype.ext (hs₀_val.trans h1)
    have : (q 1).2 = 0 := by rw [← hs₀1]; exact hs₀Z
    linarith
  have hpos_after : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), t₀ < t → 0 < (q ⟨t, ht⟩).2 := by
    intro t ht ht_gt
    have hne0 : (q ⟨t, ht⟩).2 ≠ 0 := by
      intro h0
      have htA : t ∈ A := ⟨⟨t, ht⟩, h0, rfl⟩
      linarith [le_csSup hA_bdd htA]
    by_contra! hle
    have hlt0 : (q ⟨t, ht⟩).2 < 0 := lt_of_le_of_ne hle hne0
    let g : ℝ → ℝ := fun τ ↦ (q (Set.projIcc 0 1 zero_le_one τ)).2
    have hg_cont : Continuous g :=
      continuous_snd.comp (hq_cont.comp continuous_projIcc)
    have hgt_val : g t = (q ⟨t, ht⟩).2 :=
      congrArg (fun s : I ↦ (q s).2) (Set.projIcc_of_mem zero_le_one ht)
    have hg1_val : g 1 = (q 1).2 :=
      congrArg (fun s : I ↦ (q s).2) (Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g t) (g 1) := ⟨by linarith, by linarith⟩
    obtain ⟨τ, hτ_mem, hτ_zero⟩ := intermediate_value_Icc ht.2 hg_cont.continuousOn h0_mem
    have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht.1 hτ_mem.1, hτ_mem.2⟩
    have hτA : τ ∈ A := by
      refine ⟨⟨τ, hτ_Icc⟩, ?_, rfl⟩
      dsimp only [g] at hτ_zero
      rwa [Set.projIcc_of_mem zero_le_one hτ_Icc] at hτ_zero
    have hle_t₀ : τ ≤ t₀ := le_csSup hA_bdd hτA
    linarith [hτ_mem.1]
  let detFn : ℝ → ℝ := fun τ ↦
    let s : I := Set.projIcc 0 1 zero_le_one τ
    w_mid.1 * (q s).2 - w_mid.2 * (q s).1
  have hdet_cont : Continuous detFn := by
    have hs_cont : Continuous fun τ : ℝ ↦ (Set.projIcc 0 1 zero_le_one τ : I) := continuous_projIcc
    exact (continuous_const.mul (continuous_snd.comp (hq_cont.comp hs_cont))).sub
      (continuous_const.mul (continuous_fst.comp (hq_cont.comp hs_cont)))
  have hdet_t₀ : detFn t₀ < 0 := by
    dsimp only [detFn]
    have hs : Set.projIcc 0 1 zero_le_one t₀ = s₀ := by
      have hs₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := hs₀_val ▸ s₀.2
      rw [Set.projIcc_of_mem zero_le_one hs₀_mem]
      ext
      exact hs₀_val.symm
    rw [hs, hqs₀]
    dsimp only
    linarith
  have hdet_one : 0 < detFn 1 := by
    dsimp only [detFn]
    have hs : Set.projIcc 0 1 zero_le_one 1 = (1 : I) :=
      Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
    have hz1 : z.1 = c₁ + c₂ * u.1 := congrArg Prod.fst hz_eq
    have hz2 : z.2 = c₂ * u.2 := congrArg Prod.snd hz_eq
    rw [hs]
    dsimp only [w_mid, euclidUnit]
    rw [hz1, hz2]
    have hnum : (c₁ + c₂ * u.1) / r * u.2 - c₂ * u.2 / r * u.1 = c₁ * u.2 / r := by ring
    rw [hnum]
    exact div_pos (mul_pos hc₁ hu2) hr_pos
  obtain ⟨τ, hτ_mem, hτ_zero⟩ :=
    intermediate_value_Icc ht₀_lt_one.le hdet_cont.continuousOn ⟨hdet_t₀.le, hdet_one.le⟩
  have hτ_ne_t₀ : τ ≠ t₀ := by
    intro h
    rw [h] at hτ_zero
    linarith
  have hτ_gt_t₀ : t₀ < τ := lt_of_le_of_ne hτ_mem.1 (Ne.symm hτ_ne_t₀)
  have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (hs₀_val ▸ s₀.2.1) hτ_mem.1, hτ_mem.2⟩
  let s_star : I := ⟨τ, hτ_Icc⟩
  have hdet_eq : w_mid.1 * (q s_star).2 = w_mid.2 * (q s_star).1 := by
    dsimp only [detFn] at hτ_zero
    have hs : Set.projIcc 0 1 zero_le_one τ = s_star := Set.projIcc_of_mem zero_le_one hτ_Icc
    rw [hs] at hτ_zero
    exact sub_eq_zero.mp hτ_zero
  have hqs_pos : 0 < (q s_star).2 := hpos_after τ hτ_Icc hτ_gt_t₀
  have hqs_eq : q s_star = w_mid := by
    rcases unit_circle_eq_or_neg_of_det_zero hw_mid_circle (hq_circle s_star) hdet_eq with h | hneg
    · exact h
    · exfalso
      have : (q s_star).2 = -w_mid.2 := congrArg Prod.snd hneg
      linarith
  refine ⟨r, s_star, hr_pos, ?_⟩
  rw [hqs_eq]
  ext
  · dsimp only [w_mid, euclidUnit, Prod.smul_fst, smul_eq_mul]
    rw [mul_div_cancel₀ _ hr_pos.ne']
  · dsimp only [w_mid, euclidUnit, Prod.smul_snd, smul_eq_mul]
    rw [mul_div_cancel₀ _ hr_pos.ne']

private lemma exists_path_mem_combination {q : I → ℝ × ℝ} (hq_cont : Continuous q)
    (hq_circle : ∀ s : I, (q s).1 ^ 2 + (q s).2 ^ 2 = 1)
    (hq_gt : ∀ s : I, -1 < (q s).1)
    (hq0 : q 0 = (1, 0))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ (r : ℝ) (s : I), 0 < r ∧ c₁ • (1, 0) + c₂ • q 1 = r • q s := by
  rcases lt_trichotomy (q 1).2 0 with hneg | hzero | hpos
  · let q' : I → ℝ × ℝ := fun s ↦ ((q s).1, -(q s).2)
    have hq'_cont : Continuous q' :=
      (continuous_fst.comp hq_cont).prodMk (continuous_snd.comp hq_cont).neg
    have hq'_circle : ∀ s : I, (q' s).1 ^ 2 + (q' s).2 ^ 2 = 1 := by
      intro s
      dsimp only [q']
      rw [neg_sq]
      exact hq_circle s
    have hq'_gt : ∀ s : I, -1 < (q' s).1 := fun s ↦ hq_gt s
    have hq'0 : q' 0 = (1, 0) := by
      dsimp only [q']
      rw [hq0]
      norm_num
    have hq'1_pos : 0 < (q' 1).2 := by
      dsimp only [q']
      linarith
    obtain ⟨r, s, hr_pos, hcomb⟩ :=
      exists_path_mem_of_pos_snd hq'_cont hq'_circle hq'_gt hq'0 hc₁ hc₂ hq'1_pos
    refine ⟨r, s, hr_pos, ?_⟩
    ext
    · have h1 := congrArg Prod.fst hcomb
      simpa [q'] using h1
    · have h2 := congrArg Prod.snd hcomb
      simp [q'] at h2 ⊢
      linarith
  · have hq1 : q 1 = (1, 0) :=
      unit_circle_eq_one_zero_of_fst_gt_neg_one (hq_circle 1) (hq_gt 1) hzero
    refine ⟨c₁ + c₂, 0, add_pos hc₁ hc₂, ?_⟩
    rw [hq1, hq0, ← add_smul]
  · exact exists_path_mem_of_pos_snd hq_cont hq_circle hq_gt hq0 hc₁ hc₂ hpos

private lemma convex_cone_of_pathConnected_antipodeFree {W : Set (ℝ × ℝ)}
    (hW_circle : ∀ w ∈ W, w.1 ^ 2 + w.2 ^ 2 = 1)
    (hW_pc : IsPathConnected W)
    (hW_anti : ∀ w ∈ W, -w ∉ W) :
    Convex ℝ { z : ℝ × ℝ | ∃ t : ℝ, 0 < t ∧ ∃ w ∈ W, z = t • w } := by
  rintro z₁ ⟨t₁, ht₁, w₁, hw₁, rfl⟩ z₂ ⟨t₂, ht₂, w₂, hw₂, rfl⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    subst hab
    refine ⟨t₂, ht₂, w₂, hw₂, ?_⟩
    simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab
      subst hab
      refine ⟨t₁, ht₁, w₁, hw₁, ?_⟩
      simp
    · have hc₁ : 0 < a * t₁ := mul_pos ha_pos ht₁
      have hc₂ : 0 < b * t₂ := mul_pos hb_pos ht₂
      obtain ⟨γ, hγW⟩ := hW_pc.joinedIn w₁ hw₁ w₂ hw₂
      obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_eq (hW_circle w₁ hw₁)
      let q : I → ℝ × ℝ := fun s ↦ planeRot θ (γ s)
      have hq_cont : Continuous q := by
        dsimp only [q, planeRot]
        have h1 := continuous_fst.comp γ.continuous
        have h2 := continuous_snd.comp γ.continuous
        exact ((h1.mul continuous_const).add (h2.mul continuous_const)).prodMk
          (((h1.neg.mul continuous_const).add (h2.mul continuous_const)))
      have hq_circle : ∀ s : I, (q s).1 ^ 2 + (q s).2 ^ 2 = 1 := by
        intro s
        dsimp only [q]
        rw [planeRot_sq_sum]
        exact hW_circle _ (hγW s)
      have hq0 : q 0 = (1, 0) := by
        dsimp only [q, planeRot]
        rw [γ.source, hcos, hsin]
        have hcs := Real.cos_sq_add_sin_sq θ
        ext
        · dsimp only; nlinarith [hW_circle w₁ hw₁]
        · dsimp only; ring
      have hq_ne_neg : ∀ s : I, q s ≠ (-1, 0) := by
        intro s hneg
        have hrot_neg : planeRot θ (-w₁) = (-1, 0) := by
          dsimp only [planeRot]
          simp only [Prod.fst_neg, Prod.snd_neg]
          rw [hcos, hsin]
          have hcs := Real.cos_sq_add_sin_sq θ
          ext
          · dsimp only; nlinarith [hW_circle w₁ hw₁]
          · dsimp only; ring
        have hγs : γ s = -w₁ := by
          calc
            γ s = planeRotInv θ (q s) := (planeRotInv_planeRot θ (γ s)).symm
            _ = planeRotInv θ (-1, 0) := by rw [hneg]
            _ = planeRotInv θ (planeRot θ (-w₁)) := by rw [hrot_neg]
            _ = -w₁ := planeRotInv_planeRot θ (-w₁)
        exact hW_anti w₁ hw₁ (hγs ▸ hγW s)
      have hq_gt : ∀ s : I, -1 < (q s).1 := by
        intro s
        have hc := hq_circle s
        have hge : -1 ≤ (q s).1 := by nlinarith [sq_nonneg (q s).2]
        refine lt_of_le_of_ne hge (Ne.symm ?_)
        intro h1
        have hy : (q s).2 = 0 := by rw [h1] at hc; nlinarith
        exact hq_ne_neg s (Prod.ext h1 hy)
      obtain ⟨r, s, hr_pos, hcomb⟩ :=
        exists_path_mem_combination hq_cont hq_circle hq_gt hq0 hc₁ hc₂
      have hw₁_inv : planeRotInv θ (1, 0) = w₁ := by
        calc
          planeRotInv θ (1, 0) = planeRotInv θ (q 0) := by rw [hq0]
          _ = γ 0 := planeRotInv_planeRot θ (γ 0)
          _ = w₁ := γ.source
      have hw₂_inv : planeRotInv θ (q 1) = w₂ := by
        calc
          planeRotInv θ (q 1) = γ 1 := planeRotInv_planeRot θ (γ 1)
          _ = w₂ := γ.target
      refine ⟨r, hr_pos, γ s, hγW s, ?_⟩
      calc
        a • (t₁ • w₁) + b • (t₂ • w₂)
            = (a * t₁) • w₁ + (b * t₂) • w₂ := by rw [smul_smul, smul_smul]
        _ = (a * t₁) • planeRotInv θ (1, 0) + (b * t₂) • planeRotInv θ (q 1) := by
            rw [hw₁_inv, hw₂_inv]
        _ = planeRotInv θ ((a * t₁) • (1, 0) + (b * t₂) • q 1) := by
            rw [← planeRotInv_smul, ← planeRotInv_smul]
            ext <;> simp [planeRotInv] <;> ring
        _ = planeRotInv θ (r • q s) := by rw [hcomb]
        _ = r • γ s := by rw [planeRotInv_smul, planeRotInv_planeRot]

/-- Lemma 3.3 of Ilyukhin (`arXiv:2606.27583`): every two-dimensional real normed space
satisfies the convex cone property. -/
theorem convexConeProperty_of_finrank_eq_two {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (hdim : Module.finrank ℝ X = 2) :
    ConvexConeProperty X := by
  intro xB xA rB rA hr hne
  obtain ⟨x₀, hx₀A, hx₀B⟩ := hne
  have hne' : (Metric.ball xA rA \ Metric.closedBall xB rB).Nonempty := ⟨x₀, hx₀A, hx₀B⟩
  have hrA : 0 < rA := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hx₀A)
  have hrB : 0 < rB := hrA.trans hr
  have hcS : ContractibleSpace (↥(Metric.ball xA rA \ Metric.closedBall xB rB)) :=
    contractibleSpace_ball_diff_closedBall hr hne'
  have hpcS : PathConnectedSpace (↥(Metric.ball xA rA \ Metric.closedBall xB rB)) := by
    obtain ⟨s₀, ⟨H⟩⟩ :=
      @exists_homotopy_id_const_of_contractibleSpace
        (↥(Metric.ball xA rA \ Metric.closedBall xB rB)) _ hcS
    refine ⟨⟨s₀⟩, fun s₁ s₂ ↦ ?_⟩
    have hj₁ : Joined s₁ s₀ := ⟨⟨⟨fun t ↦ H (t, s₁), H.continuous.comp
      (continuous_id.prodMk continuous_const)⟩, H.apply_zero s₁, H.apply_one s₁⟩⟩
    have hj₂ : Joined s₂ s₀ := ⟨⟨⟨fun t ↦ H (t, s₂), H.continuous.comp
      (continuous_id.prodMk continuous_const)⟩, H.apply_zero s₂, H.apply_one s₂⟩⟩
    exact hj₁.trans hj₂.symm
  have hfin2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  let e : X ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofFinrankEq (hdim.trans hfin2.symm)
  let S := ↥(Metric.ball xA rA \ Metric.closedBall xB rB)
  have he_ne : ∀ x : S, e (x.1 - xB) ≠ 0 := by
    intro x h0
    have hx_eq : x.1 = xB := sub_eq_zero.mp (e.injective (h0.trans (map_zero e).symm))
    apply x.2.2
    rw [hx_eq]
    exact Metric.mem_closedBall_self hrB.le
  let proj : S → ℝ × ℝ := fun x ↦ euclidUnit (e (x.1 - xB))
  have hproj_cont : Continuous proj := by
    dsimp only [proj, euclidUnit]
    have he_cont : Continuous fun x : S ↦ e (x.1 - xB) :=
      e.continuous.comp (continuous_subtype_val.sub continuous_const)
    have hn_cont : Continuous fun x : S ↦ euclidNorm (e (x.1 - xB)) :=
      Real.continuous_sqrt.comp
        (((continuous_fst.comp he_cont).pow 2).add ((continuous_snd.comp he_cont).pow 2))
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_fst.comp he_cont).div hn_cont fun x ↦ (euclidNorm_pos (he_ne x)).ne'
    · exact (continuous_snd.comp he_cont).div hn_cont fun x ↦ (euclidNorm_pos (he_ne x)).ne'
  let W : Set (ℝ × ℝ) := Set.range proj
  have hW_pc : IsPathConnected W := isPathConnected_range hproj_cont
  have hW_circle : ∀ w ∈ W, w.1 ^ 2 + w.2 ^ 2 = 1 := by
    rintro _ ⟨x, rfl⟩
    exact euclidUnit_sq_sum (he_ne x)
  have hW_anti : ∀ w ∈ W, -w ∉ W := by
    rintro _ ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
    let u₁ := e (x₁.1 - xB)
    let u₂ := e (x₂.1 - xB)
    let n₁ := euclidNorm u₁
    let n₂ := euclidNorm u₂
    have hn₁ : 0 < n₁ := euclidNorm_pos (he_ne x₁)
    have hn₂ : 0 < n₂ := euclidNorm_pos (he_ne x₂)
    have hsum_u : n₂ • u₁ + n₁ • u₂ = 0 := by
      have h1 : n₁ • proj x₁ = u₁ := by
        ext
        · dsimp only [proj, euclidUnit, Prod.smul_fst, smul_eq_mul, n₁]
          exact mul_div_cancel₀ _ hn₁.ne'
        · dsimp only [proj, euclidUnit, Prod.smul_snd, smul_eq_mul, n₁]
          exact mul_div_cancel₀ _ hn₁.ne'
      have h2 : n₂ • proj x₂ = u₂ := by
        ext
        · dsimp only [proj, euclidUnit, Prod.smul_fst, smul_eq_mul, n₂]
          exact mul_div_cancel₀ _ hn₂.ne'
        · dsimp only [proj, euclidUnit, Prod.smul_snd, smul_eq_mul, n₂]
          exact mul_div_cancel₀ _ hn₂.ne'
      rw [← h1, ← h2, hx₂, smul_neg, smul_smul]
      module
    have hsum_x : n₂ • (x₁.1 - xB) + n₁ • (x₂.1 - xB) = 0 := by
      apply e.injective
      rw [map_add, map_smul, map_smul, map_zero]
      exact hsum_u
    have hrel_x : n₂ • (x₁.1 - xB) = n₁ • (xB - x₂.1) := by
      calc
        n₂ • (x₁.1 - xB) = (n₂ • (x₁.1 - xB) + n₁ • (x₂.1 - xB)) + n₁ • (xB - x₂.1) := by
          module
        _ = 0 + n₁ • (xB - x₂.1) := by rw [hsum_x]
        _ = n₁ • (xB - x₂.1) := zero_add _
    have hnorm_eq : n₂ * ‖x₁.1 - xB‖ = n₁ * ‖x₂.1 - xB‖ := by
      have := congrArg norm hrel_x
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hn₂.le, Real.norm_of_nonneg hn₁.le,
        norm_sub_rev xB x₂.1] at this
      exact this
    have hdiff_x : n₂ • (x₁.1 - x₂.1) = (n₁ + n₂) • (xB - x₂.1) := by
      calc
        n₂ • (x₁.1 - x₂.1) = n₂ • (x₁.1 - xB) + n₂ • (xB - x₂.1) := by module
        _ = n₁ • (xB - x₂.1) + n₂ • (xB - x₂.1) := by rw [hrel_x]
        _ = (n₁ + n₂) • (xB - x₂.1) := by rw [add_smul]
    have hnorm_diff : ‖x₁.1 - x₂.1‖ = ‖x₁.1 - xB‖ + ‖x₂.1 - xB‖ := by
      have := congrArg norm hdiff_x
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hn₂.le,
        Real.norm_of_nonneg (add_pos hn₁ hn₂).le, norm_sub_rev xB x₂.1] at this
      have hmul : n₂ * ‖x₁.1 - x₂.1‖ = n₂ * (‖x₁.1 - xB‖ + ‖x₂.1 - xB‖) := by linarith
      exact mul_left_cancel₀ hn₂.ne' hmul
    have hgt₁ : rB < ‖x₁.1 - xB‖ := by
      have h := x₁.2.2
      rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at h
    have hgt₂ : rB < ‖x₂.1 - xB‖ := by
      have h := x₂.2.2
      rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at h
    have hlt₁ : dist x₁.1 xA < rA := Metric.mem_ball.mp x₁.2.1
    have hlt₂ : dist xA x₂.1 < rA := by
      rw [dist_comm]
      exact Metric.mem_ball.mp x₂.2.1
    have hlt_diff : ‖x₁.1 - x₂.1‖ < 2 * rA := by
      rw [← dist_eq_norm]
      linarith [dist_triangle x₁.1 xA x₂.1]
    linarith
  have hconeW_conv := convex_cone_of_pathConnected_antipodeFree hW_circle hW_pc hW_anti
  have hcone_iff : ∀ y : X,
      y ∈ directionCone xB (Metric.ball xA rA \ Metric.closedBall xB rB) ↔
        e y ∈ { z : ℝ × ℝ | ∃ t : ℝ, 0 < t ∧ ∃ w ∈ W, z = t • w } := by
    intro y
    rw [mem_directionCone_iff]
    constructor
    · rintro ⟨t, ht, x, hxS, rfl⟩
      let xs : S := ⟨x, hxS⟩
      have hn : 0 < euclidNorm (e (xs.1 - xB)) := euclidNorm_pos (he_ne xs)
      refine ⟨t * euclidNorm (e (xs.1 - xB)), mul_pos ht hn, proj xs, ⟨xs, rfl⟩, ?_⟩
      rw [map_smul]
      ext
      · dsimp only [proj, euclidUnit, Prod.smul_fst, smul_eq_mul, xs]
        rw [mul_assoc, mul_div_cancel₀ _ hn.ne']
      · dsimp only [proj, euclidUnit, Prod.smul_snd, smul_eq_mul, xs]
        rw [mul_assoc, mul_div_cancel₀ _ hn.ne']
    · rintro ⟨t, ht, _, ⟨xs, rfl⟩, hy⟩
      have hn : 0 < euclidNorm (e (xs.1 - xB)) := euclidNorm_pos (he_ne xs)
      refine ⟨t / euclidNorm (e (xs.1 - xB)), div_pos ht hn, xs.1, xs.2, ?_⟩
      apply e.injective
      rw [hy, map_smul]
      ext
      · dsimp only [proj, euclidUnit, Prod.smul_fst, smul_eq_mul]
        ring
      · dsimp only [proj, euclidUnit, Prod.smul_snd, smul_eq_mul]
        ring
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [hcone_iff] at hy₁ hy₂ ⊢
  rw [map_add, map_smul, map_smul]
  exact hconeW_conv hy₁ hy₂ ha hb hab

/-- Lemma 3.3 of Ilyukhin (`arXiv:2606.27583`) for one-dimensional complex normed spaces: viewing
`X` as a two-dimensional real normed space (`Module.finrank ℝ X = 2`), `X` satisfies the convex
cone property. -/
theorem convexConeProperty_of_finrank_complex_eq_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FiniteDimensional ℂ X] (hdim : Module.finrank ℂ X = 1) :
    ConvexConeProperty X := by
  have : FiniteDimensional ℝ ℂ :=
    (Complex.equivRealProdCLM.symm : (ℝ × ℝ) ≃L[ℝ] ℂ).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ X := Module.Finite.trans ℂ X
  have hfin2 : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hdimR : Module.finrank ℝ X = 2 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ X, hfin2, hdim, mul_one]
  exact convexConeProperty_of_finrank_eq_two hdimR

/-- Lemma 3.3 of Ilyukhin (`arXiv:2606.27583`) for `ℂ`: the complex plane satisfies the convex
cone property. -/
theorem convexConeProperty_complex : ConvexConeProperty ℂ :=
  convexConeProperty_of_finrank_complex_eq_one (Module.finrank_self ℂ)

end Lemma33

end Papers.arxiv_2606_27583
