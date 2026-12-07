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

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2606_27583.SingleBallAndCone
import Papers.arxiv_2606_27583.HomotopyUnion
import Papers.arxiv_2606_27583.RayTimes
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Order.IntermediateValue

/-!
# Intersections of Open Balls Minus a Larger Closed Ball and Cylindrical Norms

This module formalizes Theorems 3.5 and 3.6 of D. A. Ilyukhin, "A problem of intersection of balls
in normed space" (`arXiv:2606.27583`):

1. **Theorem 3.5** (`contractibleSpace_iInter_ball_diff_closedBall`): In a real normed space
   satisfying `ConvexConeProperty`, if `A = ⋂ i, Metric.ball (xA i) (r i)` is a finite
   intersection of open balls with radii `r i < R` and `B = Metric.closedBall xB R`, then whenever
   `A \ B` is nonempty, it is contractible.
2. **Theorem 3.6** (`hasBallDiffContractibility_prod_real`,
   `hasBallDiffContractibility_prod_pi_real`, and
   `contractibleSpace_cylindrical_iInter_ball_diff_closedBall`): Contractibility of
   `(⋂ i, B_i) \ B` (`r_i < R`) is preserved under taking `ℓ∞` products with `ℝ`, and hence
   holds on any product `X₂ × (Fin k → ℝ)` equipped with the cylindrical norm
   `‖(p, z)‖ = max ‖p‖ ‖z‖` where `Module.finrank ℝ X₂ = 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_27583

open unitInterval

section Theorem35

private lemma norm_inv_smul_mem_sphere {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : X) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma norm_inv_smul_smul_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (hx : x ≠ 0) : ‖x‖ • (‖x‖⁻¹ • x) = x := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private lemma norm_smul_unit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v : X} (hv : v ∈ Metric.sphere (0 : X) 1) {t : ℝ} (ht : 0 ≤ t) : ‖t • v‖ = t := by
  rw [norm_smul, Real.norm_of_nonneg ht, mem_sphere_zero_iff_norm.mp hv, mul_one]

private lemma mem_closedBall_zero_iff_norm_le {X : Type*} [NormedAddCommGroup X]
    {x : X} {R : ℝ} : x ∈ Metric.closedBall (0 : X) R ↔ ‖x‖ ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right]

private lemma convex_positive_ray_cone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hS : Convex ℝ S) :
    Convex ℝ { y : X | ∃ t : ℝ, 0 < t ∧ t • y ∈ S } := by
  rintro y₁ ⟨t₁, ht₁, hy₁⟩ y₂ ⟨t₂, ht₂, hy₂⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    exact ⟨t₂, ht₂, by simpa using hy₂⟩
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab
      subst hab
      exact ⟨t₁, ht₁, by simpa using hy₁⟩
    · have hdenom_pos : 0 < a / t₁ + b / t₂ :=
        add_pos (div_pos ha_pos ht₁) (div_pos hb_pos ht₂)
      let t : ℝ := (a / t₁ + b / t₂)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr hdenom_pos
      let α : ℝ := t * (a / t₁)
      let β : ℝ := t * (b / t₂)
      have hα_nonneg : 0 ≤ α := mul_nonneg ht_pos.le (div_nonneg ha ht₁.le)
      have hβ_nonneg : 0 ≤ β := mul_nonneg ht_pos.le (div_nonneg hb ht₂.le)
      have hαβ : α + β = 1 := by
        dsimp [α, β, t]
        rw [← mul_add, inv_mul_cancel₀ hdenom_pos.ne']
      refine ⟨t, ht_pos, ?_⟩
      have hcomb : t • (a • y₁ + b • y₂) = α • (t₁ • y₁) + β • (t₂ • y₂) := by
        rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        · congr 1
          dsimp [α]
          field_simp [ht₁.ne']
        · congr 1
          dsimp [β]
          field_simp [ht₂.ne']
      rw [hcomb]
      exact hS hy₁ hy₂ hα_nonneg hβ_nonneg hαβ

private lemma mem_directionCone_zero_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {y : X} :
    y ∈ directionCone (0 : X) S ↔ ∃ t : ℝ, 0 < t ∧ t • y ∈ S := by
  rw [mem_directionCone_iff]
  constructor
  · rintro ⟨(t : ℝ), ht, x, hxS, rfl⟩
    refine ⟨t⁻¹, inv_pos.mpr ht, ?_⟩
    rw [sub_zero, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    exact hxS
  · rintro ⟨(t : ℝ), ht, hty⟩
    refine ⟨t⁻¹, inv_pos.mpr ht, t • y, hty, ?_⟩
    rw [sub_zero, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

private lemma strict_convex_comb_between {lo hi x y s : ℝ}
    (hx_lo : lo < x) (hx_hi : x < hi) (hy_lo : lo < y) (hy_hi : y < hi)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    lo < (1 - s) * x + s * y ∧ (1 - s) * x + s * y < hi := by
  constructor
  · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · linarith
    · have h1 : 0 ≤ (1 - s) * (x - lo) := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hx_lo.le)
      have h2 : 0 < s * (y - lo) := mul_pos hs_pos (sub_pos.mpr hy_lo)
      linarith [show ((1 - s) * x + s * y) - lo =
        (1 - s) * (x - lo) + s * (y - lo) by ring]
  · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · linarith
    · have h1 : 0 ≤ (1 - s) * (hi - x) := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hx_hi.le)
      have h2 : 0 < s * (hi - y) := mul_pos hs_pos (sub_pos.mpr hy_hi)
      linarith [show hi - ((1 - s) * x + s * y) =
        (1 - s) * (hi - x) + s * (hi - y) by ring]

private lemma contractibleSpace_iInter_ball_diff_closedBall_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (hccp : ConvexConeProperty X)
    {ι : Type*} [Finite ι] [Nonempty ι] {xA : ι → X} {r : ι → ℝ} {R : ℝ}
    (hr : ∀ i, r i < R)
    (hne : ((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall (0 : X) R).Nonempty) :
    ContractibleSpace (↥((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall (0 : X) R)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let A : Set X := ⋂ i, Metric.ball (xA i) (r i)
  let B : Set X := Metric.closedBall (0 : X) R
  obtain ⟨x₀, hx₀A, hx₀B⟩ := hne
  have hr_pos : ∀ i, 0 < r i := fun i ↦
    lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp (Set.mem_iInter.mp hx₀A i))
  have hR_pos : 0 < R := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hr_pos i₀).trans (hr i₀)
  have hA_open : IsOpen A := isOpen_iInter_of_finite fun _ ↦ Metric.isOpen_ball
  have hA_conv : Convex ℝ A := convex_iInter fun i ↦ convex_ball (xA i) (r i)
  have hclA_closed : IsClosed (closure A) := isClosed_closure
  have hclA_conv : Convex ℝ (closure A) := hA_conv.closure
  have hclA_bdd : Bornology.IsBounded (closure A) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (Metric.isBounded_ball.subset (Set.iInter_subset _ i₀)).closure
  have hint_clA : interior (closure A) = A := by
    have hint_ne : (interior A).Nonempty := ⟨x₀, by rwa [hA_open.interior_eq]⟩
    rw [hA_conv.interior_closure_eq_interior_of_nonempty_interior hint_ne, hA_open.interior_eq]
  let K : Set X := { y : X | ∃ t : ℝ, 0 < t ∧ t • y ∈ A \ B }
  let V : Set X := Metric.sphere (0 : X) 1 ∩ K
  have hK_smul : ∀ {y : X} {c : ℝ}, y ∈ K → 0 < c → c • y ∈ K := by
    rintro y c ⟨t, ht, hty⟩ hc
    refine ⟨t / c, div_pos ht hc, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hc.ne']
    exact hty
  have h0_not_K : (0 : X) ∉ K := by
    rintro ⟨t, _, ht0⟩
    rw [smul_zero] at ht0
    exact ht0.2 (mem_closedBall_zero_iff_norm_le.mpr (by simp [hR_pos.le]))
  have hK_ne_zero : ∀ {y : X}, y ∈ K → y ≠ 0 := fun hy h0 ↦ h0_not_K (h0 ▸ hy)
  have hK_ne : K.Nonempty := ⟨x₀, 1, zero_lt_one, by simpa using ⟨hx₀A, hx₀B⟩⟩
  have hK_open : IsOpen K := by
    have hK_eq : K = ⋃ t ∈ Set.Ioi (0 : ℝ), (fun y : X ↦ t • y) ⁻¹' (A \ B) := by
      ext y
      simp only [K, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ioi, Set.mem_preimage]
      exact ⟨fun ⟨t, ht, hty⟩ ↦ ⟨t, ht, hty⟩, fun ⟨t, ht, hty⟩ ↦ ⟨t, ht, hty⟩⟩
    rw [hK_eq]
    exact isOpen_biUnion fun t _ ↦
      (hA_open.sdiff Metric.isClosed_closedBall).preimage (continuous_const.smul continuous_id)
  have hK_conv : Convex ℝ K := by
    let KA : Set X := { y : X | ∃ t : ℝ, 0 < t ∧ t • y ∈ A }
    let Ki : ι → Set X := fun i ↦
      directionCone (0 : X) (Metric.ball (xA i) (r i) \ Metric.closedBall (0 : X) R)
    have hK_eq : K = KA ∩ ⋂ i, Ki i := by
      ext y
      constructor
      · rintro ⟨t, ht, htyA, htyB⟩
        refine ⟨⟨t, ht, htyA⟩, Set.mem_iInter.mpr fun i ↦ ?_⟩
        rw [mem_directionCone_zero_iff]
        exact ⟨t, ht, Set.mem_iInter.mp htyA i, htyB⟩
      · rintro ⟨⟨t₀, ht₀, ht₀A⟩, hKi⟩
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        have hKi₀ := Set.mem_iInter.mp hKi i₀
        rw [mem_directionCone_zero_iff] at hKi₀
        obtain ⟨t₁, ht₁, ht₁B⟩ := hKi₀
        have hy_ne : y ≠ 0 := by
          intro h0
          rw [h0, smul_zero] at ht₁B
          exact ht₁B.2 (mem_closedBall_zero_iff_norm_le.mpr (by simp [hR_pos.le]))
        have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
        let v : X := ‖y‖⁻¹ • y
        have hv_sph : v ∈ Metric.sphere (0 : X) 1 := norm_inv_smul_mem_sphere hy_ne
        have hmeet_A : ∃ s : ℝ, 0 < s ∧ s • v ∈ A := by
          refine ⟨t₀ * ‖y‖, mul_pos ht₀ hny_pos, ?_⟩
          dsimp [v]
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ hny_pos.ne', mul_one]
          exact ht₀A
        have hR_lt : R < rayExitTime (closure A) v := by
          rw [rayExitTime_closure_iInter_ball xA r hv_sph hmeet_A, Finset.lt_inf'_iff]
          intro i _
          have hi_inter : (⋂ _ : Unit, Metric.ball (xA i) (r i)) = Metric.ball (xA i) (r i) :=
            Set.iInter_const _
          have hmeet_i : ∃ s : ℝ, 0 < s ∧ s • v ∈ ⋂ _ : Unit, Metric.ball (xA i) (r i) := by
            obtain ⟨s, hs, hsA⟩ := hmeet_A
            exact ⟨s, hs, Set.mem_iInter.mpr fun _ ↦ Set.mem_iInter.mp hsA i⟩
          have hKi_mem := Set.mem_iInter.mp hKi i
          rw [mem_directionCone_zero_iff] at hKi_mem
          obtain ⟨ti, hti, hti_mem⟩ := hKi_mem
          have hgt : R < rayExitTime (closure (⋂ _ : Unit, Metric.ball (xA i) (r i))) v := by
            rw [rayExitTime_gt_iff_exists_diff_closedBall
              (fun _ : Unit ↦ xA i) (fun _ : Unit ↦ r i) hv_sph hmeet_i R]
            refine ⟨ti * ‖y‖, mul_pos hti hny_pos, ?_⟩
            have hsmul : (ti * ‖y‖) • v = ti • y := by
              dsimp [v]
              rw [smul_smul, mul_assoc, mul_inv_cancel₀ hny_pos.ne', mul_one]
            rw [hsmul]
            exact ⟨Set.mem_iInter.mpr fun _ ↦ hti_mem.1, hti_mem.2⟩
          rwa [hi_inter, closure_ball_eq_closedBall (xA i) (hr_pos i)] at hgt
        obtain ⟨s, hs, hs_diff⟩ :=
          (rayExitTime_gt_iff_exists_diff_closedBall xA r hv_sph hmeet_A R).mp hR_lt
        refine ⟨s * ‖y‖⁻¹, mul_pos hs (inv_pos.mpr hny_pos), ?_⟩
        rw [mul_smul]
        exact hs_diff
    rw [hK_eq]
    refine (convex_positive_ray_cone hA_conv).inter (convex_iInter fun i ↦ ?_)
    exact (convexConeProperty_def X).mp hccp (0 : X) (xA i) R (r i) (hr i)
      ⟨x₀, Set.mem_iInter.mp hx₀A i, hx₀B⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hK_conv hK_open h0_not_K
  have hf_pos : ∀ {y : X}, y ∈ K → 0 < f y := by
    intro y hy
    have h0 := hf y hy
    rwa [map_zero] at h0
  let D₀ : Set X := { y : X | y ∈ K ∧ f y = 1 }
  have hD₀_ne : D₀.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hK_ne
    have hfy₀ : 0 < f y₀ := hf_pos hy₀
    refine ⟨(f y₀)⁻¹ • y₀, hK_smul hy₀ (inv_pos.mpr hfy₀), ?_⟩
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hfy₀.ne']
  have hD₀_conv : Convex ℝ D₀ := by
    rintro y₁ ⟨hy₁K, hy₁f⟩ y₂ ⟨hy₂K, hy₂f⟩ a b ha hb hab
    refine ⟨hK_conv hy₁K hy₂K ha hb hab, ?_⟩
    rw [map_add, map_smul, map_smul, hy₁f, hy₂f, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]
  have hD₀_contr : ContractibleSpace D₀ := hD₀_conv.contractibleSpace hD₀_ne
  let eVD₀ : V ≃ₜ D₀ :=
    { toFun := fun v ↦
        ⟨(f v.1)⁻¹ • v.1, hK_smul v.2.2 (inv_pos.mpr (hf_pos v.2.2)), by
          rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hf_pos v.2.2).ne']⟩
      invFun := fun u ↦
        ⟨‖u.1‖⁻¹ • u.1, norm_inv_smul_mem_sphere (hK_ne_zero u.2.1),
          hK_smul u.2.1 (inv_pos.mpr (norm_pos_iff.mpr (hK_ne_zero u.2.1)))⟩
      left_inv := fun v ↦ by
        ext
        dsimp only
        have hfv : 0 < f v.1 := hf_pos v.2.2
        have hnorm : ‖(f v.1)⁻¹ • v.1‖ = (f v.1)⁻¹ :=
          norm_smul_unit v.2.1 (inv_nonneg.mpr hfv.le)
        rw [hnorm, inv_inv, smul_smul, mul_inv_cancel₀ hfv.ne', one_smul]
      right_inv := fun u ↦ by
        ext
        dsimp only
        have hu_ne : u.1 ≠ 0 := hK_ne_zero u.2.1
        have hfu : f (‖u.1‖⁻¹ • u.1) = ‖u.1‖⁻¹ := by
          rw [map_smul, smul_eq_mul, u.2.2, mul_one]
        rw [hfu, inv_inv, norm_inv_smul_smul_norm hu_ne]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.smul ?_ continuous_subtype_val) _
        exact Continuous.inv₀ (f.cont.comp continuous_subtype_val) fun v ↦ (hf_pos v.2.2).ne'
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.smul ?_ continuous_subtype_val) _
        exact Continuous.inv₀ (continuous_norm.comp continuous_subtype_val) fun u ↦
          norm_ne_zero_iff.mpr (hK_ne_zero u.2.1) }
  have hV_sph : V ⊆ Metric.sphere (0 : X) 1 := fun _ hv ↦ hv.1
  have hV_meet : ∀ v ∈ V, ∃ t : ℝ, 0 < t ∧ t • v ∈ interior (closure A) := by
    rintro v ⟨_, t, ht, htvA, _⟩
    exact ⟨t, ht, hint_clA.symm ▸ htvA⟩
  have hV_R_lt_t₂ : ∀ v ∈ V, R < rayExitTime (closure A) v := by
    rintro v ⟨hv_sph, t, ht, htv_diff⟩
    exact (rayExitTime_gt_iff_exists_diff_closedBall xA r hv_sph
      ⟨t, ht, htv_diff.1⟩ R).mpr ⟨t, ht, htv_diff⟩
  let t₁ : X → ℝ := fun v ↦ max R (rayEntryTime (closure A) v)
  let t₂ : X → ℝ := fun v ↦ rayExitTime (closure A) v
  let midRadius : X → ℝ := fun v ↦ (t₁ v + t₂ v) / 2
  have ht₁_lt_t₂ : ∀ v ∈ V, t₁ v < t₂ v := by
    intro v hv
    exact max_lt (hV_R_lt_t₂ v hv)
      (rayEntryTime_lt_rayExitTime hclA_bdd (hV_sph hv) (hV_meet v hv))
  have hR_le_t₁ : ∀ v : X, R ≤ t₁ v := fun _ ↦ le_max_left _ _
  have hin_le_t₁ : ∀ v : X, rayEntryTime (closure A) v ≤ t₁ v := fun _ ↦ le_max_right _ _
  have hmid_bounds : ∀ v ∈ V, t₁ v < midRadius v ∧ midRadius v < t₂ v := by
    intro v hv
    have hlt := ht₁_lt_t₂ v hv
    exact ⟨by dsimp [midRadius]; linarith, by dsimp [midRadius]; linarith⟩
  have hmid_pos : ∀ v ∈ V, 0 < midRadius v := by
    intro v hv
    linarith [hR_le_t₁ v, (hmid_bounds v hv).1]
  have hray_diff : ∀ {v : X} (hv : v ∈ V) {s : ℝ},
      t₁ v < s → s < t₂ v → s • v ∈ A \ B := by
    intro v hv s hs₁ hs₂
    have hs_pos : 0 < s := by linarith [hR_le_t₁ v]
    refine ⟨?_, ?_⟩
    · rw [← hint_clA, ray_interior_mem_iff hclA_conv hclA_bdd (hV_sph hv) (hV_meet v hv) s hs_pos]
      exact ⟨lt_of_le_of_lt (hin_le_t₁ v) hs₁, hs₂⟩
    · rw [mem_closedBall_zero_iff_norm_le, norm_smul_unit (hV_sph hv) hs_pos.le, not_le]
      exact lt_of_le_of_lt (hR_le_t₁ v) hs₁
  have hmid_cont : ContinuousOn midRadius V := by
    have ht₁_cont : ContinuousOn t₁ V :=
      continuousOn_const.sup
        (continuousOn_rayEntryTime hclA_closed hclA_conv hclA_bdd hV_sph hV_meet)
    have ht₂_cont : ContinuousOn t₂ V :=
      continuousOn_rayExitTime hclA_closed hclA_conv hclA_bdd hV_sph hV_meet
    exact (ht₁_cont.add ht₂_cont).div_const 2
  let Smid : Set X := { x : X | ∃ v ∈ V, x = midRadius v • v }
  have hSmid_sub : Smid ⊆ A \ B := by
    rintro _ ⟨v, hv, rfl⟩
    exact hray_diff hv (hmid_bounds v hv).1 (hmid_bounds v hv).2
  have hAB_ne_zero : ∀ {x : X}, x ∈ A \ B → x ≠ 0 := by
    intro x hx h0
    rw [h0] at hx
    exact hx.2 (mem_closedBall_zero_iff_norm_le.mpr (by simp [hR_pos.le]))
  have hnorm_inv_mem_V : ∀ {x : X}, x ∈ A \ B → ‖x‖⁻¹ • x ∈ V := by
    intro x hx
    have hx_ne : x ≠ 0 := hAB_ne_zero hx
    refine ⟨norm_inv_smul_mem_sphere hx_ne, ‖x‖, norm_pos_iff.mpr hx_ne, ?_⟩
    rw [norm_inv_smul_smul_norm hx_ne]
    exact hx
  let eVSmid : V ≃ₜ Smid :=
    { toFun := fun v ↦ ⟨midRadius v.1 • v.1, v.1, v.2, rfl⟩
      invFun := fun x ↦ ⟨‖x.1‖⁻¹ • x.1, hnorm_inv_mem_V (hSmid_sub x.2)⟩
      left_inv := fun v ↦ by
        ext
        dsimp only
        have hpos : 0 < midRadius v.1 := hmid_pos v.1 v.2
        have hnorm : ‖midRadius v.1 • v.1‖ = midRadius v.1 := norm_smul_unit v.2.1 hpos.le
        rw [hnorm, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      right_inv := fun x ↦ by
        ext
        dsimp only
        obtain ⟨v, hv, hxv⟩ := x.2
        have hpos : 0 < midRadius v := hmid_pos v hv
        have hnorm : ‖x.1‖ = midRadius v := by
          rw [hxv]
          exact norm_smul_unit hv.1 hpos.le
        have hv_eq : ‖x.1‖⁻¹ • x.1 = v := by
          rw [hnorm, hxv, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        rw [hv_eq, hxv]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.smul ?_ continuous_subtype_val) _
        exact hmid_cont.comp_continuous continuous_subtype_val fun v ↦ v.2
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.smul ?_ continuous_subtype_val) _
        exact Continuous.inv₀ (continuous_norm.comp continuous_subtype_val) fun x ↦
          norm_ne_zero_iff.mpr (hAB_ne_zero (hSmid_sub x.2)) }
  have hSmid_contr : ContractibleSpace Smid :=
    (eVSmid.symm.trans eVD₀).contractibleSpace
  obtain ⟨y₀, ⟨G⟩⟩ := exists_homotopy_id_const_of_contractibleSpace (X := Smid)
  let unitDir : ↥(A \ B) → X := fun x ↦ ‖x.1‖⁻¹ • x.1
  have hunitDir_cont : Continuous unitDir :=
    (Continuous.inv₀ (continuous_norm.comp continuous_subtype_val) fun x ↦
      norm_ne_zero_iff.mpr (hAB_ne_zero x.2)).smul continuous_subtype_val
  let radPull : I × ↥(A \ B) → X := fun z ↦
    (((1 - (z.1 : ℝ)) * ‖z.2.1‖ + (z.1 : ℝ) * midRadius (unitDir z.2))) • unitDir z.2
  have hradPull_mem : ∀ z : I × ↥(A \ B), radPull z ∈ A \ B := by
    rintro ⟨s, x⟩
    have hv : unitDir x ∈ V := hnorm_inv_mem_V x.2
    have hx_ne : x.1 ≠ 0 := hAB_ne_zero x.2
    have hnorm_pos : 0 < ‖x.1‖ := norm_pos_iff.mpr hx_ne
    have hx_eq : ‖x.1‖ • unitDir x = x.1 := norm_inv_smul_smul_norm hx_ne
    have hnorm_in_A : ‖x.1‖ • unitDir x ∈ interior (closure A) := by
      rw [hx_eq, hint_clA]
      exact x.2.1
    have hnorm_bounds : t₁ (unitDir x) < ‖x.1‖ ∧ ‖x.1‖ < t₂ (unitDir x) := by
      have h1 := (ray_interior_mem_iff hclA_conv hclA_bdd (hV_sph hv) (hV_meet _ hv)
        ‖x.1‖ hnorm_pos).mp hnorm_in_A
      have h2 : R < ‖x.1‖ := by
        have hnotB := x.2.2
        rw [mem_closedBall_zero_iff_norm_le, not_le] at hnotB
        exact hnotB
      exact ⟨max_lt h2 h1.1, h1.2⟩
    have hm_bounds := hmid_bounds (unitDir x) hv
    have hcomb := strict_convex_comb_between hnorm_bounds.1 hnorm_bounds.2
      hm_bounds.1 hm_bounds.2 s.2.1 s.2.2
    exact hray_diff hv hcomb.1 hcomb.2
  have hradPull_cont : Continuous radPull := by
    have hmid_comp : Continuous fun x : ↥(A \ B) ↦ midRadius (unitDir x) :=
      hmid_cont.comp_continuous hunitDir_cont fun x ↦ hnorm_inv_mem_V x.2
    refine Continuous.smul ?_ (hunitDir_cont.comp continuous_snd)
    have hs_cont : Continuous fun z : I × ↥(A \ B) ↦ (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub hs_cont).mul
      (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))).add
      (hs_cont.mul (hmid_comp.comp continuous_snd))
  let clampUnit : ℝ → I := fun r ↦ Set.projIcc 0 1 zero_le_one r
  let rMid : ↥(A \ B) → Smid := fun x ↦
    ⟨midRadius (unitDir x) • unitDir x, unitDir x, hnorm_inv_mem_V x.2, rfl⟩
  have hrMid_cont : Continuous rMid := by
    refine Continuous.subtype_mk (Continuous.smul ?_ hunitDir_cont) _
    exact hmid_cont.comp_continuous hunitDir_cont fun x ↦ hnorm_inv_mem_V x.2
  let H_fun : I × ↥(A \ B) → ↥(A \ B) := fun z ↦
    if (z.1 : ℝ) ≤ 1 / 2 then
      ⟨radPull (clampUnit (2 * (z.1 : ℝ)), z.2), hradPull_mem _⟩
    else
      ⟨(G (clampUnit (2 * (z.1 : ℝ) - 1), rMid z.2)).1,
        hSmid_sub (G (clampUnit (2 * (z.1 : ℝ) - 1), rMid z.2)).2⟩
  have hH_cont : Continuous H_fun := by
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    · have harg₁ : Continuous fun z : I × ↥(A \ B) ↦ (clampUnit (2 * (z.1 : ℝ)), z.2) :=
        Continuous.prodMk
          (continuous_projIcc.comp
            (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
          continuous_snd
      exact Continuous.subtype_mk (hradPull_cont.comp harg₁) _
    · have harg₂ : Continuous fun z : I × ↥(A \ B) ↦
          (clampUnit (2 * (z.1 : ℝ) - 1), rMid z.2) :=
        Continuous.prodMk
          (continuous_projIcc.comp ((continuous_const.mul
            (continuous_subtype_val.comp continuous_fst)).sub continuous_const))
          (hrMid_cont.comp continuous_snd)
      exact Continuous.subtype_mk (continuous_subtype_val.comp (G.continuous.comp harg₂)) _
    · intro z hz
      ext
      have h1 : 2 * (z.1 : ℝ) = 1 := by linarith
      have hc1 : clampUnit (2 * (z.1 : ℝ)) = 1 := by
        dsimp [clampUnit]
        rw [h1]
        exact Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
      have hc0 : clampUnit (2 * (z.1 : ℝ) - 1) = 0 := by
        have h0 : 2 * (z.1 : ℝ) - 1 = 0 := by linarith
        dsimp [clampUnit]
        rw [h0]
        exact Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
      rw [hc1, hc0]
      simp [radPull, G.apply_zero, rMid]
  refine contractibleSpace_of_homotopy_id_const ⟨y₀.1, hSmid_sub y₀.2⟩ ⟨⟨H_fun, hH_cont⟩, ?_, ?_⟩
  · intro x
    dsimp [H_fun]
    split_ifs with h
    · ext
      have hc0 : clampUnit 0 = 0 := by
        dsimp [clampUnit]
        norm_num
      simp [hc0, radPull, unitDir, norm_inv_smul_smul_norm (hAB_ne_zero x.2)]
    · exfalso; norm_num at h
  · intro x
    dsimp [H_fun]
    split_ifs with h
    · exfalso; norm_num at h
    · ext
      have hc1 : clampUnit (2 - 1) = 1 := by
        dsimp [clampUnit]
        norm_num
      simp [hc1, G.apply_one]

/-- **Theorem 3.5** of Ilyukhin (`arXiv:2606.27583`): in a real normed space satisfying
`ConvexConeProperty`, if `A = ⋂ i, Metric.ball (xA i) (r i)` is a finite nonempty intersection of
open balls with radii `r i < R` and `B = Metric.closedBall xB R`, then whenever `A \ B` is
nonempty, it is contractible. -/
theorem contractibleSpace_iInter_ball_diff_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hccp : ConvexConeProperty X)
    {ι : Type*} [Finite ι] [Nonempty ι] {xA : ι → X} {r : ι → ℝ} {xB : X} {R : ℝ}
    (hr : ∀ i, r i < R)
    (hne : ((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R).Nonempty) :
    ContractibleSpace (↥((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R)) := by
  let xA' : ι → X := fun i ↦ xA i - xB
  let e : X ≃ₜ X :=
    { toFun := fun x ↦ x - xB
      invFun := fun y ↦ y + xB
      left_inv := fun x ↦ sub_add_cancel x xB
      right_inv := fun y ↦ add_sub_cancel_right y xB
      continuous_toFun := continuous_id.sub continuous_const
      continuous_invFun := continuous_id.add continuous_const }
  have he_ball : ∀ i, e '' Metric.ball (xA i) (r i) = Metric.ball (xA' i) (r i) := by
    intro i
    ext y
    simp only [Set.mem_image, Metric.mem_ball, e, Homeomorph.homeomorph_mk_coe,
      Equiv.coe_fn_mk, xA']
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [dist_eq_norm, sub_sub_eq_add_sub, add_comm] using hx
    · intro hy
      refine ⟨y + xB, ?_, add_sub_cancel_right y xB⟩
      simpa [dist_eq_norm, sub_sub_eq_add_sub, add_comm] using hy
  have he_closedBall : e '' Metric.closedBall xB R = Metric.closedBall (0 : X) R := by
    ext y
    simp only [Set.mem_image, Metric.mem_closedBall, e, Homeomorph.homeomorph_mk_coe,
      Equiv.coe_fn_mk]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [dist_eq_norm] using hx
    · intro hy
      refine ⟨y + xB, ?_, add_sub_cancel_right y xB⟩
      simpa [dist_eq_norm] using hy
  have he_diff :
      e '' ((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R) =
        (⋂ i, Metric.ball (xA' i) (r i)) \ Metric.closedBall (0 : X) R := by
    ext y
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_iInter]
    constructor
    · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
      refine ⟨fun i ↦ ?_, fun hyB ↦ hxB ?_⟩
      · rw [← he_ball i]
        exact ⟨x, hxA i, rfl⟩
      · rw [← he_closedBall] at hyB
        obtain ⟨x', hx'B, hx'_eq⟩ := hyB
        rwa [← e.injective hx'_eq]
    · rintro ⟨hyA, hyB⟩
      refine ⟨e.symm y, ⟨fun i ↦ ?_, fun hxB ↦ hyB ?_⟩, e.apply_symm_apply y⟩
      · have hyi := hyA i
        rw [← he_ball i] at hyi
        obtain ⟨x, hx, rfl⟩ := hyi
        rwa [e.symm_apply_apply]
      · rw [← he_closedBall]
        exact ⟨e.symm y, hxB, e.apply_symm_apply y⟩
  have hne' : ((⋂ i, Metric.ball (xA' i) (r i)) \ Metric.closedBall (0 : X) R).Nonempty := by
    rw [← he_diff]
    exact hne.image e
  let S₀ := (⋂ i, Metric.ball (xA' i) (r i)) \ Metric.closedBall (0 : X) R
  have : ContractibleSpace S₀ :=
    contractibleSpace_iInter_ball_diff_closedBall_zero hccp hr hne'
  exact ((e.image ((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R)).trans
    (Homeomorph.setCongr he_diff)).contractibleSpace

end Theorem35

section Theorem36

/-- Property of a normed additive group `X` that every nonempty difference
`(⋂ i, B(x_i, r_i)) \ B[x_B, R]` of a finite intersection of open balls and a closed ball of
strictly larger radius (`r_i < R`) is contractible. -/
def HasBallDiffContractibility (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∀ {ι : Type} [Finite ι] [Nonempty ι] {xA : ι → X} {r : ι → ℝ} {xB : X} {R : ℝ},
    (∀ i, r i < R) →
    ((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R).Nonempty →
    ContractibleSpace (↥((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R))

/-- Unfolding characterization of `HasBallDiffContractibility`. -/
theorem hasBallDiffContractibility_def (X : Type*) [NormedAddCommGroup X] :
    HasBallDiffContractibility X ↔
      ∀ {ι : Type} [Finite ι] [Nonempty ι] {xA : ι → X} {r : ι → ℝ} {xB : X} {R : ℝ},
        (∀ i, r i < R) →
        ((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R).Nonempty →
        ContractibleSpace (↥((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R)) :=
  Iff.rfl

/-- Universe-polymorphic elimination form of `HasBallDiffContractibility` for any finite nonempty
index type `ι : Type*`. -/
theorem HasBallDiffContractibility.contractibleSpace {X : Type*} [NormedAddCommGroup X]
    (hX : HasBallDiffContractibility X)
    {ι : Type*} [Finite ι] [Nonempty ι] {xA : ι → X} {r : ι → ℝ} {xB : X} {R : ℝ}
    (hr : ∀ i, r i < R)
    (hne : ((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R).Nonempty) :
    ContractibleSpace (↥((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hne_fin : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0, Fintype.card_pos⟩⟩
  have hiInter : (⋂ j : Fin (Fintype.card ι), Metric.ball (xA (e j)) (r (e j))) =
      ⋂ i : ι, Metric.ball (xA i) (r i) := by
    ext x
    simp only [Set.mem_iInter]
    exact ⟨fun h i ↦ e.apply_symm_apply i ▸ h (e.symm i), fun h j ↦ h (e j)⟩
  have hne' :
      ((⋂ j : Fin (Fintype.card ι), Metric.ball (xA (e j)) (r (e j))) \
        Metric.closedBall xB R).Nonempty := by
    rwa [hiInter]
  have : ContractibleSpace
      (↥((⋂ j : Fin (Fintype.card ι), Metric.ball (xA (e j)) (r (e j))) \
        Metric.closedBall xB R)) :=
    (hasBallDiffContractibility_def X).mp hX (fun j ↦ hr (e j)) hne'
  exact (Homeomorph.setCongr (congrArg (· \ Metric.closedBall xB R) hiInter)).symm.contractibleSpace

/-- `HasBallDiffContractibility` is invariant under linear isometric equivalences. -/
theorem HasBallDiffContractibility.of_linearIsometryEquiv {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Y ≃ₗᵢ[ℝ] Z) (hY : HasBallDiffContractibility Y) :
    HasBallDiffContractibility Z := by
  rw [hasBallDiffContractibility_def]
  intro ι _ _ xA r xB R hr hne
  have he_ball : ∀ i, e.toHomeomorph '' Metric.ball (e.symm (xA i)) (r i) =
      Metric.ball (xA i) (r i) := by
    intro i
    ext z
    simp only [Set.mem_image, Metric.mem_ball, LinearIsometryEquiv.coe_toHomeomorph]
    constructor
    · rintro ⟨y, hy, rfl⟩
      calc
        dist (e y) (xA i) = dist (e y) (e (e.symm (xA i))) := by rw [e.apply_symm_apply]
        _ = dist y (e.symm (xA i)) := e.isometry.dist_eq y _
        _ < r i := hy
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      calc
        dist (e.symm z) (e.symm (xA i)) = dist z (xA i) := e.symm.isometry.dist_eq z _
        _ < r i := hz
  have he_closedBall : e.toHomeomorph '' Metric.closedBall (e.symm xB) R =
      Metric.closedBall xB R := by
    ext z
    simp only [Set.mem_image, Metric.mem_closedBall, LinearIsometryEquiv.coe_toHomeomorph]
    constructor
    · rintro ⟨y, hy, rfl⟩
      calc
        dist (e y) xB = dist (e y) (e (e.symm xB)) := by rw [e.apply_symm_apply]
        _ = dist y (e.symm xB) := e.isometry.dist_eq y _
        _ ≤ R := hy
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      calc
        dist (e.symm z) (e.symm xB) = dist z xB := e.symm.isometry.dist_eq z _
        _ ≤ R := hz
  have he_diff :
      e.toHomeomorph '' ((⋂ i, Metric.ball (e.symm (xA i)) (r i)) \
        Metric.closedBall (e.symm xB) R) =
      (⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R := by
    ext z
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_iInter]
    constructor
    · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
      refine ⟨fun i ↦ ?_, fun hzB ↦ hyB ?_⟩
      · rw [← he_ball i]
        exact ⟨y, hyA i, rfl⟩
      · rw [← he_closedBall] at hzB
        obtain ⟨y', hy'B, hy'_eq⟩ := hzB
        rwa [← e.toHomeomorph.injective hy'_eq]
    · rintro ⟨hzA, hzB⟩
      refine ⟨e.toHomeomorph.symm z, ⟨fun i ↦ ?_, fun hyB ↦ hzB ?_⟩,
        e.toHomeomorph.apply_symm_apply z⟩
      · have hzi := hzA i
        rw [← he_ball i] at hzi
        obtain ⟨y, hy, rfl⟩ := hzi
        rwa [e.toHomeomorph.symm_apply_apply]
      · rw [← he_closedBall]
        exact ⟨e.toHomeomorph.symm z, hyB, e.toHomeomorph.apply_symm_apply z⟩
  have hne_Y : ((⋂ i, Metric.ball (e.symm (xA i)) (r i)) \
      Metric.closedBall (e.symm xB) R).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    rw [← he_diff] at hz
    obtain ⟨y, hy, _⟩ := hz
    exact ⟨y, hy⟩
  have : ContractibleSpace
      (↥((⋂ i, Metric.ball (e.symm (xA i)) (r i)) \ Metric.closedBall (e.symm xB) R)) :=
    (hasBallDiffContractibility_def Y).mp hY hr hne_Y
  exact ((e.toHomeomorph.image ((⋂ i, Metric.ball (e.symm (xA i)) (r i)) \
    Metric.closedBall (e.symm xB) R)).trans (Homeomorph.setCongr he_diff)).symm.contractibleSpace

/-- Inductive cylindrical step (Theorem 3.6 of Ilyukhin, `arXiv:2606.27583`): if `Y` satisfies
`HasBallDiffContractibility`, then so does `Y × ℝ` equipped with the product sup norm
`‖(y, z)‖ = max ‖y‖ |z|`. -/
theorem hasBallDiffContractibility_prod_real {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : HasBallDiffContractibility Y) :
    HasBallDiffContractibility (Y × ℝ) := by
  rw [hasBallDiffContractibility_def]
  intro ι _ _ xA r xB R hr hne
  let DA : Set Y := ⋂ i, Metric.ball (xA i).1 (r i)
  let IA : Set ℝ := ⋂ i, Metric.ball (xA i).2 (r i)
  let DB : Set Y := Metric.closedBall xB.1 R
  let IB : Set ℝ := Metric.closedBall xB.2 R
  have hiInter_eq : (⋂ i, Metric.ball (xA i) (r i)) = DA ×ˢ IA := by
    ext p
    simp only [Set.mem_iInter, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Set.mem_prod, DA, IA]
    exact forall_and
  have hclosed_eq : Metric.closedBall xB R = DB ×ˢ IB := by
    ext p
    simp [DB, IB, Prod.dist_eq, max_le_iff]
  have hdiff_eq :
      (⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R =
        ((DA \ DB) ×ˢ IA) ∪ (DA ×ˢ (IA \ IB)) := by
    rw [hiInter_eq, hclosed_eq]
    ext p
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_union]
    tauto
  obtain ⟨p₀, hp₀⟩ := hne
  have hp₀_prod : p₀ ∈ (DA ×ˢ IA) \ (DB ×ˢ IB) := by
    rwa [← hiInter_eq, ← hclosed_eq]
  have hp₀_DA : p₀.1 ∈ DA := hp₀_prod.1.1
  have hp₀_IA : p₀.2 ∈ IA := hp₀_prod.1.2
  have hDA_open : IsOpen DA := isOpen_iInter_of_finite fun _ ↦ Metric.isOpen_ball
  have hDA_conv : Convex ℝ DA := convex_iInter fun i ↦ convex_ball (xA i).1 (r i)
  have hDA_contr : ContractibleSpace DA := hDA_conv.contractibleSpace ⟨p₀.1, hp₀_DA⟩
  have hIA_open : IsOpen IA := isOpen_iInter_of_finite fun _ ↦ Metric.isOpen_ball
  have hIA_conv : Convex ℝ IA := convex_iInter fun i ↦ convex_ball (xA i).2 (r i)
  have hIA_contr : ContractibleSpace IA := hIA_conv.contractibleSpace ⟨p₀.2, hp₀_IA⟩
  let Ibot : Set ℝ := IA ∩ Set.Iio (xB.2 - R)
  let Itop : Set ℝ := IA ∩ Set.Ioi (xB.2 + R)
  have hIA_diff_IB : IA \ IB = Ibot ∪ Itop := by
    ext z
    simp only [Set.mem_sdiff, IB, Metric.mem_closedBall, Real.dist_eq, abs_le, not_and_or,
      not_le, Set.mem_union, Ibot, Itop, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · rintro ⟨hzIA, hlt | hgt⟩
      · exact Or.inl ⟨hzIA, by linarith⟩
      · exact Or.inr ⟨hzIA, by linarith⟩
    · rintro (⟨hzIA, hlt⟩ | ⟨hzIA, hgt⟩)
      · exact ⟨hzIA, Or.inl (by linarith)⟩
      · exact ⟨hzIA, Or.inr (by linarith)⟩
  have hIbot_open : IsOpen Ibot := hIA_open.inter isOpen_Iio
  have hItop_open : IsOpen Itop := hIA_open.inter isOpen_Ioi
  have hIbot_conv : Convex ℝ Ibot := hIA_conv.inter (convex_Iio _)
  have hItop_conv : Convex ℝ Itop := hIA_conv.inter (convex_Ioi _)
  have hnot_both : ¬ (Ibot.Nonempty ∧ Itop.Nonempty) := by
    rintro ⟨⟨z₁, hz₁IA, hz₁lt⟩, ⟨z₂, hz₂IA, hz₂gt⟩⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hb₁ : |z₁ - (xA i₀).2| < r i₀ := by
      simpa [Metric.mem_ball, Real.dist_eq] using Set.mem_iInter.mp hz₁IA i₀
    have hb₂ : |z₂ - (xA i₀).2| < r i₀ := by
      simpa [Metric.mem_ball, Real.dist_eq] using Set.mem_iInter.mp hz₂IA i₀
    rw [abs_lt] at hb₁ hb₂
    rw [Set.mem_Iio] at hz₁lt
    rw [Set.mem_Ioi] at hz₂gt
    have hri₀ : r i₀ < R := hr i₀
    linarith
  by_cases hDAD_ne : (DA \ DB).Nonempty
  · have hDAD_contr : ContractibleSpace (↥(DA \ DB)) :=
      (hasBallDiffContractibility_def Y).mp hY hr hDAD_ne
    let U : Set (Y × ℝ) := (DA \ DB) ×ˢ IA
    have hU_open : IsOpen U := (hDA_open.sdiff Metric.isClosed_closedBall).prod hIA_open
    have hU_contr : ContractibleSpace U := contractibleSpace_setProd hDAD_contr hIA_contr
    have hcontract_with_bot : Ibot.Nonempty → ContractibleSpace (↥(U ∪ (DA ×ˢ Ibot))) := by
      intro hbot_ne
      let V : Set (Y × ℝ) := DA ×ˢ Ibot
      have hV_open : IsOpen V := hDA_open.prod hIbot_open
      have hV_contr : ContractibleSpace V :=
        contractibleSpace_setProd hDA_contr (hIbot_conv.contractibleSpace hbot_ne)
      have hUV_eq : U ∩ V = (DA \ DB) ×ˢ Ibot := by
        ext p
        simp only [U, V, Ibot, Set.mem_inter_iff, Set.mem_prod, Set.mem_sdiff, Set.mem_Iio]
        tauto
      have : ContractibleSpace (↥((DA \ DB) ×ˢ Ibot)) :=
        contractibleSpace_setProd hDAD_contr (hIbot_conv.contractibleSpace hbot_ne)
      have hUV_contr : ContractibleSpace (↥(U ∩ V)) :=
        (Homeomorph.setCongr hUV_eq).contractibleSpace
      exact contractibleSpace_union_of_open hU_open hV_open hU_contr hV_contr hUV_contr
    have hcontract_with_top : Itop.Nonempty → ContractibleSpace (↥(U ∪ (DA ×ˢ Itop))) := by
      intro htop_ne
      let V : Set (Y × ℝ) := DA ×ˢ Itop
      have hV_open : IsOpen V := hDA_open.prod hItop_open
      have hV_contr : ContractibleSpace V :=
        contractibleSpace_setProd hDA_contr (hItop_conv.contractibleSpace htop_ne)
      have hUV_eq : U ∩ V = (DA \ DB) ×ˢ Itop := by
        ext p
        simp only [U, V, Itop, Set.mem_inter_iff, Set.mem_prod, Set.mem_sdiff, Set.mem_Ioi]
        tauto
      have : ContractibleSpace (↥((DA \ DB) ×ˢ Itop)) :=
        contractibleSpace_setProd hDAD_contr (hItop_conv.contractibleSpace htop_ne)
      have hUV_contr : ContractibleSpace (↥(U ∩ V)) :=
        (Homeomorph.setCongr hUV_eq).contractibleSpace
      exact contractibleSpace_union_of_open hU_open hV_open hU_contr hV_contr hUV_contr
    by_cases hbot_ne : Ibot.Nonempty
    · have htop_empty : Itop = ∅ := Set.not_nonempty_iff_eq_empty.mp fun htop ↦
        hnot_both ⟨hbot_ne, htop⟩
      have htarget : (⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R =
          U ∪ (DA ×ˢ Ibot) := by
        rw [hdiff_eq, hIA_diff_IB, htop_empty, Set.union_empty]
      have : ContractibleSpace (↥(U ∪ (DA ×ˢ Ibot))) := hcontract_with_bot hbot_ne
      exact (Homeomorph.setCongr htarget).contractibleSpace
    · have hbot_empty : Ibot = ∅ := Set.not_nonempty_iff_eq_empty.mp hbot_ne
      by_cases htop_ne : Itop.Nonempty
      · have htarget : (⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R =
            U ∪ (DA ×ˢ Itop) := by
          rw [hdiff_eq, hIA_diff_IB, hbot_empty, Set.empty_union]
        have : ContractibleSpace (↥(U ∪ (DA ×ˢ Itop))) := hcontract_with_top htop_ne
        exact (Homeomorph.setCongr htarget).contractibleSpace
      · have htop_empty : Itop = ∅ := Set.not_nonempty_iff_eq_empty.mp htop_ne
        have htarget : (⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R = U := by
          rw [hdiff_eq, hIA_diff_IB, hbot_empty, htop_empty, Set.union_empty, Set.prod_empty,
            Set.union_empty]
        exact (Homeomorph.setCongr htarget).contractibleSpace
  · have hDAD_empty : DA \ DB = ∅ := Set.not_nonempty_iff_eq_empty.mp hDAD_ne
    have hdiff_reduce :
        (⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R = DA ×ˢ (Ibot ∪ Itop) := by
      rw [hdiff_eq, hDAD_empty, Set.empty_prod, Set.empty_union, hIA_diff_IB]
    have hp₀_union : p₀ ∈ DA ×ˢ (Ibot ∪ Itop) := by
      rw [← hdiff_reduce, hiInter_eq, hclosed_eq]
      exact hp₀_prod
    rcases hp₀_union.2 with hz_bot | hz_top
    · have htop_empty : Itop = ∅ := Set.not_nonempty_iff_eq_empty.mp fun htop ↦
        hnot_both ⟨⟨_, hz_bot⟩, htop⟩
      have htarget : (⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R = DA ×ˢ Ibot := by
        rw [hdiff_reduce, htop_empty, Set.union_empty]
      have : ContractibleSpace (↥(DA ×ˢ Ibot)) :=
        contractibleSpace_setProd hDA_contr (hIbot_conv.contractibleSpace ⟨_, hz_bot⟩)
      exact (Homeomorph.setCongr htarget).contractibleSpace
    · have hbot_empty : Ibot = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hbot ↦
        hnot_both ⟨hbot, ⟨_, hz_top⟩⟩
      have htarget : (⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R = DA ×ˢ Itop := by
        rw [hdiff_reduce, hbot_empty, Set.empty_union]
      have : ContractibleSpace (↥(DA ×ˢ Itop)) :=
        contractibleSpace_setProd hDA_contr (hItop_conv.contractibleSpace ⟨_, hz_top⟩)
      exact (Homeomorph.setCongr htarget).contractibleSpace

private def prodFinZeroLinearIsometryEquiv (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    (Y × (Fin 0 → ℝ)) ≃ₗᵢ[ℝ] Y where
  toFun p := p.1
  invFun y := (y, Fin.elim0)
  left_inv p := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' p := by
    change ‖p.1‖ = ‖p‖
    rw [Prod.norm_def, Subsingleton.elim p.2 (0 : Fin 0 → ℝ), norm_zero,
      max_eq_left (norm_nonneg _)]

private def prodFinSuccLinearIsometryEquiv (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (k : ℕ) :
    (Y × (Fin (k + 1) → ℝ)) ≃ₗᵢ[ℝ] ((Y × (Fin k → ℝ)) × ℝ) where
  toFun p := ((p.1, Fin.init p.2), p.2 (Fin.last k))
  invFun q := (q.1.1, Fin.snoc q.1.2 q.2)
  left_inv p := by
    ext
    · rfl
    · simp
  right_inv q := by
    ext
    · rfl
    · simp
    · simp
  map_add' _ _ := by
    ext <;> rfl
  map_smul' _ _ := by
    ext <;> rfl
  norm_map' p := by
    dsimp only [LinearEquiv.coe_mk]
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
    refine le_antisymm ?_ ?_
    · refine max_le (max_le (le_max_left _ _) ?_) ?_
      · refine le_trans ?_ (le_max_right _ _)
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro j
        exact norm_le_pi_norm p.2 (Fin.castSucc j)
      · exact le_trans (norm_le_pi_norm p.2 (Fin.last k)) (le_max_right _ _)
    · refine max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_
      rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _)
        (le_trans (le_max_left _ _) (le_max_left _ _)))]
      intro i
      refine Fin.lastCases ?_ ?_ i
      · exact le_max_right _ _
      · intro j
        exact le_trans (norm_le_pi_norm (Fin.init p.2) j)
          (le_trans (le_max_right _ _) (le_max_left _ _))

/-- Iterated cylindrical extension: if `Y` satisfies `HasBallDiffContractibility`, then so does
`Y × (Fin k → ℝ)` equipped with Mathlib's canonical cylindrical sup norm `‖(p, z)‖ = max ‖p‖ ‖z‖`
for every `k : ℕ`. -/
theorem hasBallDiffContractibility_prod_pi_real {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : HasBallDiffContractibility Y) (k : ℕ) :
    HasBallDiffContractibility (Y × (Fin k → ℝ)) := by
  induction k with
  | zero =>
    exact HasBallDiffContractibility.of_linearIsometryEquiv
      (prodFinZeroLinearIsometryEquiv Y).symm hY
  | succ k ih =>
    exact HasBallDiffContractibility.of_linearIsometryEquiv
      (prodFinSuccLinearIsometryEquiv Y k).symm (hasBallDiffContractibility_prod_real ih)

/-- **Main planar theorem** (Lemma 3.3 + Theorem 3.5 of Ilyukhin, `arXiv:2606.27583`): in any
two-dimensional real normed space `X₂`, if `A = ⋂ i, Metric.ball (xA i) (r i)` is a finite
nonempty intersection of open balls with radii `r i < R` and `B = Metric.closedBall xB R`, then
whenever `A \ B` is nonempty, it is contractible. -/
theorem contractibleSpace_planar_iInter_ball_diff_closedBall {X₂ : Type*}
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [FiniteDimensional ℝ X₂]
    (hdim : Module.finrank ℝ X₂ = 2)
    {ι : Type*} [Finite ι] [Nonempty ι] {xA : ι → X₂} {r : ι → ℝ} {xB : X₂} {R : ℝ}
    (hr : ∀ i, r i < R)
    (hne : ((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R).Nonempty) :
    ContractibleSpace (↥((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R)) :=
  contractibleSpace_iInter_ball_diff_closedBall
    (convexConeProperty_of_finrank_eq_two hdim) hr hne

/-- **Theorem 3.6** of Ilyukhin (`arXiv:2606.27583`): if `X₂` is a two-dimensional real normed
space and `X₂ × (Fin k → ℝ)` is equipped with the cylindrical norm
`‖(p, z)‖ = max ‖p‖ ‖z‖`, then for every finite nonempty family of open balls
`Metric.ball (xA i) (r i)` and closed ball `Metric.closedBall xB R` with `r i < R`, whenever the
difference `(⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R` is nonempty, it is
contractible. -/
theorem contractibleSpace_cylindrical_iInter_ball_diff_closedBall {X₂ : Type*}
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [FiniteDimensional ℝ X₂]
    (hdim : Module.finrank ℝ X₂ = 2) (k : ℕ)
    {ι : Type*} [Finite ι] [Nonempty ι]
    {xA : ι → X₂ × (Fin k → ℝ)} {r : ι → ℝ} {xB : X₂ × (Fin k → ℝ)} {R : ℝ}
    (hr : ∀ i, r i < R)
    (hne : ((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R).Nonempty) :
    ContractibleSpace (↥((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R)) := by
  have hX₂ : HasBallDiffContractibility X₂ :=
    (hasBallDiffContractibility_def X₂).mpr
      (fun hr' hne' ↦ contractibleSpace_planar_iInter_ball_diff_closedBall hdim hr' hne')
  exact HasBallDiffContractibility.contractibleSpace
    (hasBallDiffContractibility_prod_pi_real hX₂ k) hr hne

end Theorem36

section ComplexAndBoundaryNotes

/-- **Theorem 3.5** of Ilyukhin (`arXiv:2606.27583`) for complex normed spaces satisfying
`ConvexConeProperty`: every nonempty difference
`(⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R` of a finite nonempty family of open
balls with radii `r i < R` is contractible. -/
theorem contractibleSpace_iInter_ball_diff_closedBall_complex {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (hccp : ConvexConeProperty X)
    {ι : Type*} [Finite ι] [Nonempty ι] {xA : ι → X} {r : ι → ℝ} {xB : X} {R : ℝ}
    (hr : ∀ i, r i < R)
    (hne : ((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R).Nonempty) :
    ContractibleSpace (↥((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R)) :=
  contractibleSpace_iInter_ball_diff_closedBall hccp hr hne

/-- **Theorem 3.5** for the complex plane `ℂ`: every nonempty difference
`(⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R` of a finite nonempty family of open
balls with `r i < R` is contractible. -/
theorem contractibleSpace_complex_iInter_ball_diff_closedBall
    {ι : Type*} [Finite ι] [Nonempty ι] {xA : ι → ℂ} {r : ι → ℝ} {xB : ℂ} {R : ℝ}
    (hr : ∀ i, r i < R)
    (hne : ((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R).Nonempty) :
    ContractibleSpace (↥((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R)) :=
  contractibleSpace_iInter_ball_diff_closedBall_complex convexConeProperty_complex hr hne

/-- `ℝ` satisfies `ConvexConeProperty`. -/
theorem convexConeProperty_real : ConvexConeProperty ℝ := by
  rw [convexConeProperty_def]
  intro xB xA rB rA hr hne y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_directionCone_iff] at hy₁ hy₂ ⊢
  obtain ⟨t₁, ht₁, x₁, hx₁, rfl⟩ := hy₁
  obtain ⟨t₂, ht₂, x₂, hx₂, rfl⟩ := hy₂
  have hnot_opp : ¬ ((x₁ < xB ∧ xB < x₂) ∨ (x₂ < xB ∧ xB < x₁)) := by
    have hgt₁ : rB < |x₁ - xB| := by
      have h := hx₁.2
      rwa [Metric.mem_closedBall, Real.dist_eq, not_le] at h
    have hgt₂ : rB < |x₂ - xB| := by
      have h := hx₂.2
      rwa [Metric.mem_closedBall, Real.dist_eq, not_le] at h
    have hlt₁ : |x₁ - xA| < rA := Metric.mem_ball.mp hx₁.1
    have hlt₂ : |x₂ - xA| < rA := Metric.mem_ball.mp hx₂.1
    rw [abs_lt] at hlt₁ hlt₂
    rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
    · rw [abs_of_neg (sub_neg.mpr h1)] at hgt₁
      rw [abs_of_pos (sub_pos.mpr h2)] at hgt₂
      linarith
    · rw [abs_of_neg (sub_neg.mpr h2)] at hgt₂
      rw [abs_of_pos (sub_pos.mpr h1)] at hgt₁
      linarith
  have hsame : (x₁ - xB) * (x₂ - xB) > 0 := by
    have hne₁ : x₁ ≠ xB := by
      intro h0
      subst h0
      exact hx₁.2 (Metric.mem_closedBall_self (by
        have hrA : 0 < rA := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hx₁.1)
        linarith))
    have hne₂ : x₂ ≠ xB := by
      intro h0
      subst h0
      exact hx₂.2 (Metric.mem_closedBall_self (by
        have hrA : 0 < rA := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hx₂.1)
        linarith))
    rcases lt_or_gt_of_ne hne₁ with h1 | h1 <;> rcases lt_or_gt_of_ne hne₂ with h2 | h2
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr h2)
    · exact False.elim (hnot_opp (Or.inl ⟨h1, h2⟩))
    · exact False.elim (hnot_opp (Or.inr ⟨h2, h1⟩))
    · exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
  have hx₁_ne : x₁ - xB ≠ 0 := fun h0 ↦ by simp [h0] at hsame
  let c : ℝ := a * t₁ + b * t₂ * ((x₂ - xB) / (x₁ - xB))
  have hratio_pos : 0 < (x₂ - xB) / (x₁ - xB) := by
    have hsq : 0 < (x₁ - xB) ^ 2 := sq_pos_of_ne_zero hx₁_ne
    rw [div_eq_mul_inv]
    have heq : (x₂ - xB) * (x₁ - xB)⁻¹ = ((x₁ - xB) * (x₂ - xB)) / (x₁ - xB) ^ 2 := by
      field_simp [hx₁_ne]
    rw [heq]
    exact div_pos hsame hsq
  have hc_pos : 0 < c := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      dsimp [c]
      rw [zero_mul, zero_add, one_mul]
      exact mul_pos ht₂ hratio_pos
    · have h1 : 0 < a * t₁ := mul_pos ha_pos ht₁
      have h2 : 0 ≤ b * t₂ * ((x₂ - xB) / (x₁ - xB)) :=
        mul_nonneg (mul_nonneg hb ht₂.le) hratio_pos.le
      dsimp [c]
      linarith
  refine ⟨c, hc_pos, x₁, hx₁, ?_⟩
  change a • (t₁ • (x₁ - xB)) + b • (t₂ • (x₂ - xB)) = c • (x₁ - xB)
  simp only [smul_eq_mul]
  dsimp [c]
  field_simp [hx₁_ne]

/-- Necessity of `[Nonempty ι]` (`n ≥ 1` in Theorems 3.5–3.6, `main.tex:236, 366`):
although `ℝ` satisfies `ConvexConeProperty`, an empty intersection (`ι = Fin 0`) yields
`Set.univ \ Metric.closedBall (0 : ℝ) 1`, which is disconnected and hence not contractible. -/
theorem not_contractibleSpace_empty_iInter_ball_diff_closedBall_real :
    ¬ ContractibleSpace
      (↥((⋂ i : Fin 0, Metric.ball (Fin.elim0 i : ℝ) (Fin.elim0 i)) \
        Metric.closedBall (0 : ℝ) 1)) := by
  intro hcontr
  let S := (⋂ i : Fin 0, Metric.ball (Fin.elim0 i : ℝ) (Fin.elim0 i)) \
    Metric.closedBall (0 : ℝ) 1
  have hm2 : (-2 : ℝ) ∈ S := by
    refine ⟨Set.mem_iInter.mpr fun i ↦ Fin.elim0 i, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    norm_num
  have hp2 : (2 : ℝ) ∈ S := by
    refine ⟨Set.mem_iInter.mpr fun i ↦ Fin.elim0 i, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    norm_num
  obtain ⟨x₀, ⟨H⟩⟩ := exists_homotopy_id_const_of_contractibleSpace (X := ↥S)
  have hjoin₁ : Joined (⟨-2, hm2⟩ : ↥S) x₀ :=
    ⟨⟨⟨fun t ↦ H (t, ⟨-2, hm2⟩),
      H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.apply_zero _, H.apply_one _⟩⟩
  have hjoin₂ : Joined x₀ (⟨2, hp2⟩ : ↥S) :=
    Joined.symm ⟨⟨⟨fun t ↦ H (t, ⟨2, hp2⟩),
      H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.apply_zero _, H.apply_one _⟩⟩
  obtain ⟨γ⟩ := hjoin₁.trans hjoin₂
  let f : ℝ → ℝ := fun t ↦ (γ (Set.projIcc 0 1 zero_le_one t)).1
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc)).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    have hf0 : f 0 = -2 := by
      dsimp [f]
      rw [Set.projIcc_left zero_le_one]
      exact congrArg Subtype.val γ.source
    have hf1 : f 1 = 2 := by
      dsimp [f]
      rw [Set.projIcc_right zero_le_one]
      exact congrArg Subtype.val γ.target
    rw [hf0, hf1]
    norm_num
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc zero_le_one hf_cont h0_mem
  have hmem_t := (γ ⟨t, ht_icc⟩).2.2
  have hval_eq : (γ ⟨t, ht_icc⟩).1 = 0 := by
    simpa [f, Set.projIcc_of_mem zero_le_one ht_icc] using ht_eq
  rw [hval_eq] at hmem_t
  exact hmem_t (Metric.mem_closedBall_self zero_le_one)

/-- Non-vacuity witness for Theorems 3.5 and 3.6 on `(ℝ × ℝ) × (Fin 1 → ℝ)`: the hypotheses of
`contractibleSpace_cylindrical_iInter_ball_diff_closedBall` hold simultaneously on a concrete
nonempty cylindrical difference of a two-ball intersection minus a larger closed ball. -/
theorem cylindrical_ball_diff_nonempty_witness :
    let xA : Fin 2 → (ℝ × ℝ) × (Fin 1 → ℝ) := fun i ↦
      if i = 0 then ((2, 0), fun _ ↦ 0) else ((3, 0), fun _ ↦ 0)
    let r : Fin 2 → ℝ := fun _ ↦ 2
    let xB : (ℝ × ℝ) × (Fin 1 → ℝ) := ((0, 0), fun _ ↦ 0)
    (∀ i, r i < (3 : ℝ)) ∧
    ((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB 3).Nonempty ∧
    ContractibleSpace (↥((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB 3)) := by
  intro xA r xB
  have hr : ∀ i, r i < (3 : ℝ) := fun _ ↦ by norm_num [r]
  have hne : ((⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB 3).Nonempty := by
    refine ⟨((3.5, 0), fun _ ↦ 0), Set.mem_iInter.mpr fun i ↦ ?_, ?_⟩
    · dsimp only [xA, r]
      split_ifs <;>
        (rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
          Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num)
    · dsimp only [xB]
      rw [Metric.mem_closedBall, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
        Prod.dist_eq, Real.dist_eq, Real.dist_eq, not_le]
      norm_num
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  exact ⟨hr, hne, contractibleSpace_cylindrical_iInter_ball_diff_closedBall hdim 1 hr hne⟩

end ComplexAndBoundaryNotes

end Papers.arxiv_2606_27583
