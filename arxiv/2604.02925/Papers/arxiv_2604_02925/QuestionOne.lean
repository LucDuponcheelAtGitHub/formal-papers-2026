module

public import Papers.arxiv_2604_02925.BarrelGeometry
public import Papers.arxiv_2604_02925.Conjecture
public import Papers.arxiv_2604_02925.SphereWrapping

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 4 Question 1: Wrapping Barrels Larger Than the Unit Ball

Formalization of explicit $1$-Lipschitz wrapping maps from `Papers.arxiv_2604_02925.diskPi` onto
the convex and non-convex barrels of `Papers/arxiv_2604_02925/BarrelGeometry.lean`, resolving
Section 4 Question 1 and clarifying the Section 4 statement discrepancy in `wrapping.tex`:

1. Explicit piecewise-linear wrapping map `Papers.arxiv_2604_02925.convexBarrelMap` from
   `Papers.arxiv_2604_02925.diskPi` onto `frontier Papers.arxiv_2604_02925.convexBarrel`, with
   $1$-Lipschitz and pointwise boundary-gluing proofs.
2. Explicit piecewise-linear wrapping map `Papers.arxiv_2604_02925.nonConvexBarrelMap` from
   `Papers.arxiv_2604_02925.diskPi` onto `frontier Papers.arxiv_2604_02925.nonConvexBarrel`, giving
   an affirmative answer to Question 1 (`Papers.arxiv_2604_02925.DiskPiWrapsLargerNonConvex` and
   `Papers.arxiv_2604_02925.DiskPiBoundaryGluedWrapsLargerNonConvex`).
3. Clarification of `wrapping.tex` (`lines 111–113`):
   `Papers.arxiv_2604_02925.convexBarrel` is a convex wrappable solid whose volume strictly exceeds
   both `Papers.arxiv_2604_02925.unitBall3` and `Papers.arxiv_2604_02925.nonConvexBarrel`, so
   surpassing `unitBall3` does not establish `Papers.arxiv_2604_02925.MainConjectureFor`; surpassing
   `Papers.arxiv_2604_02925.maxWrappableConvexVolume` suffices
   (`Papers.arxiv_2604_02925.mainConjectureFor_of_beats_convexSup`).

## Main declarations

- `Papers.arxiv_2604_02925.convexKnotsR`, `Papers.arxiv_2604_02925.convexKnotsRho`,
  `Papers.arxiv_2604_02925.convexKnotsZ`, `Papers.arxiv_2604_02925.convexBarrelMap`,
  `Papers.arxiv_2604_02925.lipschitzOnWith_convexBarrelMap`,
  `Papers.arxiv_2604_02925.frontier_convexBarrel_subset_image`,
  `Papers.arxiv_2604_02925.image_convexBarrelMap_diskPi`,
  `Papers.arxiv_2604_02925.wrapsWith_diskPi_convexBarrel`,
  `Papers.arxiv_2604_02925.wraps_diskPi_convexBarrel`,
  `Papers.arxiv_2604_02925.isPointwiseBoundaryGlued_convexBarrelMap`,
  `Papers.arxiv_2604_02925.boundaryGluedWrapsWith_diskPi_convexBarrel`,
  `Papers.arxiv_2604_02925.boundaryGluedWraps_diskPi_convexBarrel`.
- `Papers.arxiv_2604_02925.nonConvexKnotsR`, `Papers.arxiv_2604_02925.nonConvexKnotsRho`,
  `Papers.arxiv_2604_02925.nonConvexKnotsZ`, `Papers.arxiv_2604_02925.nonConvexBarrelMap`,
  `Papers.arxiv_2604_02925.lipschitzOnWith_nonConvexBarrelMap`,
  `Papers.arxiv_2604_02925.frontier_nonConvexBarrel_subset_image`,
  `Papers.arxiv_2604_02925.image_nonConvexBarrelMap_diskPi`,
  `Papers.arxiv_2604_02925.wrapsWith_diskPi_nonConvexBarrel`,
  `Papers.arxiv_2604_02925.wraps_diskPi_nonConvexBarrel`,
  `Papers.arxiv_2604_02925.isPointwiseBoundaryGlued_nonConvexBarrelMap`,
  `Papers.arxiv_2604_02925.boundaryGluedWrapsWith_diskPi_nonConvexBarrel`,
  `Papers.arxiv_2604_02925.boundaryGluedWraps_diskPi_nonConvexBarrel`.
- `Papers.arxiv_2604_02925.DiskPiWrapsLargerNonConvex`,
  `Papers.arxiv_2604_02925.DiskPiBoundaryGluedWrapsLargerNonConvex`,
  `Papers.arxiv_2604_02925.diskPiWrapsLargerNonConvex_true`,
  `Papers.arxiv_2604_02925.diskPiBoundaryGluedWrapsLargerNonConvex_true`,
  `Papers.arxiv_2604_02925.exists_convex_wrappedBy_diskPi_volume_gt_unitBall`,
  `Papers.arxiv_2604_02925.questionOne_witness_not_max_among_convex`,
  `Papers.arxiv_2604_02925.mainConjectureFor_diskPi_at_unitBall`,
  `Papers.arxiv_2604_02925.mainConjectureFor_of_beats_convexSup`,
  `Papers.arxiv_2604_02925.exists_convex_boundaryGluedWrappedBy_diskPi_volume_gt_unitBall`,
  `Papers.arxiv_2604_02925.questionOne_boundaryGlued_witness_not_max_among_convex`,
  `Papers.arxiv_2604_02925.boundaryGluedMainConjectureFor_diskPi_at_unitBall`,
  `Papers.arxiv_2604_02925.boundaryGluedMainConjectureFor_of_beats_convexSup`.

## Source correspondence

- `wrapping.tex`:
  - Section 4 (`lines 90–113`): Question 1 on wrapping a non-convex solid of volume exceeding
    $\frac{4}{3}\pi$ by a closed disk of radius $\pi$.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2604_02925

/-! ### 1. Shared Piecewise-Linear Revolution & Frontier Helpers -/

private lemma continuous_projXY_local : Continuous projXY := by
  have heq : projXY =
      fun p : EuclideanSpace ℝ (Fin 3) ↦ WithLp.fst (finTwoProdRealEquiv.symm p) := by
    ext p i
    fin_cases i <;> simp [projXY_def]
  rw [heq]
  exact (WithLp.continuous_fst 2 (EuclideanSpace ℝ (Fin 2)) ℝ).comp
    finTwoProdRealEquiv.symm.continuous

private lemma continuous_barrelRadius_local : Continuous barrelRadius := by
  have heq : barrelRadius = fun z ↦
      min (min (barrelLine0 z) (barrelLine1 z)) (min (barrelLine2 z) (barrelLine3 z)) :=
    funext barrelRadius_def
  have h0 : Continuous barrelLine0 := by
    rw [show barrelLine0 = fun z ↦ (-93 / 22 : ℝ) * z + 1767 / 550 from funext barrelLine0_def]
    fun_prop
  have h1 : Continuous barrelLine1 := by
    rw [show barrelLine1 = fun z ↦ (-13 / 27 : ℝ) * z + 119 / 100 from funext barrelLine1_def]
    fun_prop
  have h2 : Continuous barrelLine2 := by
    rw [show barrelLine2 = fun z ↦ (13 / 27 : ℝ) * z + 119 / 100 from funext barrelLine2_def]
    fun_prop
  have h3 : Continuous barrelLine3 := by
    rw [show barrelLine3 = fun z ↦ (73 / 21 : ℝ) * z + 393 / 140 from funext barrelLine3_def]
    fun_prop
  rw [heq]
  exact (h0.min h1).min (h2.min h3)

private lemma plCoord_apply_combo {n : ℕ} {knotsR knotsX : Fin (n + 1) → ℝ}
    (hr : StrictMono knotsR) (k : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    plCoord knotsR knotsX ((1 - t) * knotsR k.castSucc + t * knotsR k.succ) =
      (1 - t) * knotsX k.castSucc + t * knotsX k.succ := by
  let r : ℝ := (1 - t) * knotsR k.castSucc + t * knotsR k.succ
  have hlt : knotsR k.castSucc < knotsR k.succ := hr Fin.castSucc_lt_succ
  have hden : 0 < knotsR k.succ - knotsR k.castSucc := sub_pos.mpr hlt
  have hr_lo : knotsR k.castSucc ≤ r := by dsimp [r]; nlinarith
  have hr_hi : r ≤ knotsR k.succ := by dsimp [r]; nlinarith
  have hr_mem : r ∈ Set.Icc (knotsR k.castSucc) (knotsR k.succ) := ⟨hr_lo, hr_hi⟩
  have hratio : (r - knotsR k.castSucc) / (knotsR k.succ - knotsR k.castSucc) = t := by
    dsimp [r]
    field_simp [hden.ne']
    ring
  have hdiff : plCoord knotsR knotsX r - plCoord knotsR knotsX (knotsR k.castSucc) =
      t * (knotsX k.succ - knotsX k.castSucc) := by
    simp only [plCoord_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin n,
        (segClamp (knotsR j.castSucc) (knotsR j.succ) r /
          (knotsR j.succ - knotsR j.castSucc)) * (knotsX j.succ - knotsX j.castSucc) -
        (segClamp (knotsR j.castSucc) (knotsR j.succ) (knotsR k.castSucc) /
          (knotsR j.succ - knotsR j.castSucc)) * (knotsX j.succ - knotsX j.castSucc) =
        if j = k then t * (knotsX k.succ - knotsX k.castSucc) else 0 := by
      intro j
      have hj_le : knotsR j.castSucc ≤ knotsR j.succ := (hr Fin.castSucc_lt_succ).le
      rcases lt_trichotomy j k with hlt_jk | rfl | hgt_jk
      · have h1 : knotsR j.succ ≤ knotsR k.castSucc := hr.monotone (Nat.succ_le_of_lt hlt_jk)
        have h2 : knotsR j.succ ≤ r := h1.trans hr_lo
        rw [segClamp_eq_sub_of_le h2 hj_le, segClamp_eq_sub_of_le h1 hj_le, sub_self,
          ite_eq_right hlt_jk.ne]
      · rw [segClamp_eq_sub_of_mem hr_mem, segClamp_eq_zero_of_le le_rfl hj_le,
          zero_div, zero_mul, sub_zero, hratio, ite_eq_left rfl]
      · have h1 : knotsR k.succ ≤ knotsR j.castSucc := hr.monotone (Nat.succ_le_of_lt hgt_jk)
        have h2 : r ≤ knotsR j.castSucc := hr_hi.trans h1
        have h3 : knotsR k.castSucc ≤ knotsR j.castSucc := hlt.le.trans h1
        rw [segClamp_eq_zero_of_le h2 hj_le, segClamp_eq_zero_of_le h3 hj_le,
          zero_div, zero_mul, sub_self, ite_eq_right hgt_jk.ne']
    simp [hterm]
  rw [plCoord_apply_knot hr] at hdiff
  change plCoord knotsR knotsX r = _
  linarith

private lemma plCoord_pair_mem_segment {m : ℕ} {knotsR knotsRho knotsZ : Fin (m + 2) → ℝ}
    (hr : StrictMono knotsR) {r : ℝ} (hr0 : knotsR 0 ≤ r) :
    ∃ (k : Fin (m + 1)) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 ∧
      plCoord knotsR knotsRho r = (1 - t) * knotsRho k.castSucc + t * knotsRho k.succ ∧
      plCoord knotsR knotsZ r = (1 - t) * knotsZ k.castSucc + t * knotsZ k.succ := by
  by_cases hge : knotsR (Fin.last (m + 1)) ≤ r
  · refine ⟨Fin.last m, 1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · rw [plCoord_eq_const_of_ge hr hge]
      simp [Fin.succ_last]
    · rw [plCoord_eq_const_of_ge hr hge]
      simp [Fin.succ_last]
  · push Not at hge
    let S : Finset (Fin (m + 2)) := Finset.univ.filter (fun i ↦ knotsR i ≤ r)
    have h0S : (0 : Fin (m + 2)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩
    let i : Fin (m + 2) := S.max' ⟨0, h0S⟩
    have hi_le : knotsR i ≤ r := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
    have hi_ne_last : i ≠ Fin.last (m + 1) := by
      intro heq
      rw [heq] at hi_le
      exact absurd hi_le hge.not_ge
    have hi_lt : (i : ℕ) < m + 1 := lt_of_le_of_ne (Fin.is_le i) fun hval ↦
      hi_ne_last (Fin.ext hval)
    let k : Fin (m + 1) := ⟨i, hi_lt⟩
    have hk_cast : k.castSucc = i := Fin.ext rfl
    have hk_succ_gt : r < knotsR k.succ := by
      by_contra hnot
      push Not at hnot
      have hmem : k.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      have hle_max : k.succ ≤ i := S.le_max' k.succ hmem
      have hlt_k : i < k.succ := by rw [← hk_cast]; exact Fin.castSucc_lt_succ
      exact (not_le_of_gt hlt_k) hle_max
    have hden : 0 < knotsR k.succ - knotsR k.castSucc := sub_pos.mpr (hr Fin.castSucc_lt_succ)
    let t : ℝ := (r - knotsR k.castSucc) / (knotsR k.succ - knotsR k.castSucc)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hk_cast ▸ hi_le)) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hk_succ_gt.le _)
    have hr_eq : (1 - t) * knotsR k.castSucc + t * knotsR k.succ = r := by
      dsimp [t]
      field_simp [hden.ne']
      ring
    refine ⟨k, t, ⟨ht0, ht1⟩, ?_, ?_⟩
    · conv_lhs => rw [← hr_eq]
      exact plCoord_apply_combo hr k ht0 ht1
    · conv_lhs => rw [← hr_eq]
      exact plCoord_apply_combo hr k ht0 ht1

private lemma norm_projXY_radialRevMap {ρ z : ℝ → ℝ} (hρ0 : ρ 0 = 0)
    (hρ_nonneg : ∀ r : ℝ, 0 ≤ ρ r) (q : EuclideanSpace ℝ (Fin 2)) :
    ‖projXY (radialRevMap ρ z q)‖ = ρ ‖q‖ := by
  by_cases hq : ‖q‖ = 0
  · have hq0 : q = 0 := norm_eq_zero.mp hq
    rw [hq, hq0, radialRevMap_zero]
    have hp0 : projXY (WithLp.toLp 2 ![0, 0, z 0]) = 0 := by
      ext i
      fin_cases i <;> simp [projXY_def]
    rw [hp0, norm_zero, hρ0]
  · have hq_pos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq)
    have hproj : projXY (radialRevMap ρ z q) = (ρ ‖q‖ / ‖q‖) • q := by
      ext i
      fin_cases i <;> simp [projXY_def, hq]
    rw [hproj, norm_smul, Real.norm_of_nonneg (div_nonneg (hρ_nonneg ‖q‖) hq_pos.le),
      div_mul_cancel₀ _ hq]

private lemma radialRevMap_eq_of_eq {ρ z : ℝ → ℝ} (hρ0 : ρ 0 = 0)
    {p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr0 : 0 ≤ r) (hr_pi : r ≤ Real.pi)
    (hρ : ρ r = ‖projXY p‖) (hz : z r = p 2) :
    ∃ q ∈ diskPi, radialRevMap ρ z q = p := by
  by_cases hxy : ‖projXY p‖ = 0
  · have hp0 : p 0 = 0 := by
      have hsq : p 0 ^ 2 + p 1 ^ 2 = 0 := by
        have hnorm := (EuclideanSpace.real_norm_sq_eq (projXY p)).symm
        rw [hxy, zero_pow two_ne_zero] at hnorm
        simpa [projXY_def, Fin.sum_univ_two] using hnorm
      nlinarith [sq_nonneg (p 1)]
    have hp1 : p 1 = 0 := by
      have hsq : p 0 ^ 2 + p 1 ^ 2 = 0 := by
        have hnorm := (EuclideanSpace.real_norm_sq_eq (projXY p)).symm
        rw [hxy, zero_pow two_ne_zero] at hnorm
        simpa [projXY_def, Fin.sum_univ_two] using hnorm
      nlinarith [sq_nonneg (p 0)]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 0]
    have hq_norm : ‖q‖ = r := by
      rw [← sq_eq_sq₀ (norm_nonneg q) hr0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [q]
    refine ⟨q, ?_, ?_⟩
    · rw [diskPi_def, mem_closedBall_zero_iff, hq_norm]
      exact hr_pi
    · ext i
      fin_cases i
      · simp [q, hq_norm, hρ, hxy, hp0]
      · simp [q, hq_norm, hρ, hxy, hp1]
      · simp [hq_norm, hz]
  · have hxy_pos : 0 < ‖projXY p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    have hr_ne0 : r ≠ 0 := by
      intro hr_eq0
      rw [hr_eq0, hρ0] at hρ
      exact hxy hρ.symm
    let q : EuclideanSpace ℝ (Fin 2) := (r / ‖projXY p‖) • projXY p
    have hq_norm : ‖q‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr0 hxy_pos.le), div_mul_cancel₀ _ hxy]
    refine ⟨q, ?_, ?_⟩
    · rw [diskPi_def, mem_closedBall_zero_iff, hq_norm]
      exact hr_pi
    · refine PiLp.ext fun i ↦ ?_
      match i with
      | 0 =>
        rw [radialRevMap_apply_zero, hq_norm]
        simp only [hr_ne0, ↓reduceIte, hρ]
        have hq0 : q 0 = (r / ‖projXY p‖) * p 0 := by simp [q, projXY_def]
        rw [hq0]
        field_simp [hr_ne0, hxy]
      | 1 =>
        rw [radialRevMap_apply_one, hq_norm]
        simp only [hr_ne0, ↓reduceIte, hρ]
        have hq1 : q 1 = (r / ‖projXY p‖) * p 1 := by simp [q, projXY_def]
        rw [hq1]
        field_simp [hr_ne0, hxy]
      | 2 =>
        rw [radialRevMap_apply_two, hq_norm, hz]

private lemma seg_preimage_of_combo
    {knotsR knotsRho knotsZ : Fin 6 → ℝ} (hr : StrictMono knotsR)
    (hr0 : knotsR 0 = 0) (hrho0 : knotsRho 0 = 0) (hr5 : knotsR 5 ≤ Real.pi)
    {p : EuclideanSpace ℝ (Fin 3)} (k : Fin 5) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hrho_eq : (1 - t) * knotsRho k.castSucc + t * knotsRho k.succ = ‖projXY p‖)
    (hz_eq : (1 - t) * knotsZ k.castSucc + t * knotsZ k.succ = p 2) :
    ∃ q ∈ diskPi, radialRevMap (plCoord knotsR knotsRho) (plCoord knotsR knotsZ) q = p := by
  let r : ℝ := (1 - t) * knotsR k.castSucc + t * knotsR k.succ
  have hle : knotsR k.castSucc ≤ knotsR k.succ := (hr Fin.castSucc_lt_succ).le
  have hk_lo : 0 ≤ knotsR k.castSucc := hr0 ▸ hr.monotone (Fin.zero_le _)
  have hk_hi : knotsR k.succ ≤ knotsR 5 := hr.monotone (Fin.le_last _)
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hk_lo)
      (mul_nonneg ht0 (hk_lo.trans hle))
  have hr_le_5 : r ≤ knotsR 5 := by
    dsimp [r]
    nlinarith
  refine radialRevMap_eq_of_eq
    (by conv_lhs => rw [← hr0]
        rw [plCoord_apply_knot hr 0, hrho0])
    hr_nonneg (hr_le_5.trans hr5) ?_ ?_
  · rw [plCoord_apply_combo hr k ht0 ht1, hrho_eq]
  · rw [plCoord_apply_combo hr k ht0 ht1, hz_eq]

private lemma lipschitzOnWith_plRadialRevMap {n : ℕ}
    (knotsR knotsRho knotsZ : Fin (n + 1) → ℝ)
    (hr : StrictMono knotsR) (hr0 : knotsR 0 = 0) (hrho0 : knotsRho 0 = 0)
    (hrho_nonneg : ∀ i, 0 ≤ knotsRho i)
    (hstep : ∀ k : Fin n,
      (knotsRho k.succ - knotsRho k.castSucc) ^ 2 +
        (knotsZ k.succ - knotsZ k.castSucc) ^ 2 ≤
        (knotsR k.succ - knotsR k.castSucc) ^ 2) :
    LipschitzOnWith 1 (radialRevMap (plCoord knotsR knotsRho) (plCoord knotsR knotsZ)) diskPi := by
  rw [diskPi_def]
  refine lipschitzOnWith_radialRevMap Real.pi_pos.le _ _
    (by conv_lhs => rw [← hr0]
        rw [plCoord_apply_knot hr 0, hrho0])
    (fun r _ ↦ plCoord_nonneg hr hrho_nonneg r)
    (fun r₁ _ r₂ _ ↦ plCoord_sq_diff_le hr hstep r₁ r₂)

private lemma isPointwiseBoundaryGlued_radialRevMap_diskPi {ρ z : ℝ → ℝ}
    (hρ : ρ Real.pi = 0) :
    IsPointwiseBoundaryGlued diskPi (radialRevMap ρ z) := by
  rw [isPointwiseBoundaryGlued_def]
  intro x hx
  have hx_norm : ‖x‖ = Real.pi := by
    rw [diskPi_def, frontier_closedBall 0 Real.pi_pos.ne', mem_sphere_zero_iff_norm] at hx
    exact hx
  have hneg_mem : -x ∈ frontier diskPi := by
    rw [diskPi_def, frontier_closedBall 0 Real.pi_pos.ne', mem_sphere_zero_iff_norm, norm_neg]
    exact hx_norm
  have hne : -x ≠ x := by
    intro h
    have hx0 : x = 0 := by
      have h2 : (2 : ℝ) • x = 0 := by
        calc (2 : ℝ) • x = x + x := two_smul ℝ x
          _ = -x + x := by nth_rw 1 [← h]
          _ = 0 := neg_add_cancel x
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hx0, norm_zero] at hx_norm
    exact Real.pi_pos.ne' hx_norm.symm
  refine ⟨-x, hneg_mem, hne, ?_⟩
  rw [diskPi_def] at hx hneg_mem
  rw [radialRevMap_frontier_closedBall ρ z Real.pi_pos hρ hneg_mem,
    radialRevMap_frontier_closedBall ρ z Real.pi_pos hρ hx]

private lemma barrelRadius_eq_line0_of_ge {z : ℝ} (hz : 27 / 50 ≤ z) :
    barrelRadius z = (-93 / 22 : ℝ) * z + 1767 / 550 := by
  rw [barrelRadius_def, barrelLine0_def, barrelLine1_def, barrelLine2_def, barrelLine3_def]
  have h01 : (-93 / 22 : ℝ) * z + 1767 / 550 ≤ (-13 / 27 : ℝ) * z + 119 / 100 := by linarith
  have h02 : (-93 / 22 : ℝ) * z + 1767 / 550 ≤ (13 / 27 : ℝ) * z + 119 / 100 := by linarith
  have h03 : (-93 / 22 : ℝ) * z + 1767 / 550 ≤ (73 / 21 : ℝ) * z + 393 / 140 := by linarith
  simp [min_eq_left h01, le_min h02 h03]

private lemma barrelRadius_eq_line1_of_mem {z : ℝ} (hz1 : 0 ≤ z) (hz2 : z ≤ 27 / 50) :
    barrelRadius z = (-13 / 27 : ℝ) * z + 119 / 100 := by
  rw [barrelRadius_def, barrelLine0_def, barrelLine1_def, barrelLine2_def, barrelLine3_def]
  have h10 : (-13 / 27 : ℝ) * z + 119 / 100 ≤ (-93 / 22 : ℝ) * z + 1767 / 550 := by linarith
  have h12 : (-13 / 27 : ℝ) * z + 119 / 100 ≤ (13 / 27 : ℝ) * z + 119 / 100 := by linarith
  have h13 : (-13 / 27 : ℝ) * z + 119 / 100 ≤ (73 / 21 : ℝ) * z + 393 / 140 := by linarith
  simp [min_eq_right h10, le_min h12 h13]

private lemma barrelRadius_eq_line2_of_mem {z : ℝ} (hz1 : -27 / 50 ≤ z) (hz2 : z ≤ 0) :
    barrelRadius z = (13 / 27 : ℝ) * z + 119 / 100 := by
  rw [barrelRadius_def, barrelLine0_def, barrelLine1_def, barrelLine2_def, barrelLine3_def]
  have h23 : (13 / 27 : ℝ) * z + 119 / 100 ≤ (73 / 21 : ℝ) * z + 393 / 140 := by linarith
  have h21 : (13 / 27 : ℝ) * z + 119 / 100 ≤ (-13 / 27 : ℝ) * z + 119 / 100 := by linarith
  have h20 : (13 / 27 : ℝ) * z + 119 / 100 ≤ (-93 / 22 : ℝ) * z + 1767 / 550 := by linarith
  simp [min_eq_left h23, le_min h20 h21]

private lemma barrelRadius_eq_line3_of_le {z : ℝ} (hz : z ≤ -27 / 50) :
    barrelRadius z = (73 / 21 : ℝ) * z + 393 / 140 := by
  rw [barrelRadius_def, barrelLine0_def, barrelLine1_def, barrelLine2_def, barrelLine3_def]
  have h32 : (73 / 21 : ℝ) * z + 393 / 140 ≤ (13 / 27 : ℝ) * z + 119 / 100 := by linarith
  have h31 : (73 / 21 : ℝ) * z + 393 / 140 ≤ (-13 / 27 : ℝ) * z + 119 / 100 := by linarith
  have h30 : (73 / 21 : ℝ) * z + 393 / 140 ≤ (-93 / 22 : ℝ) * z + 1767 / 550 := by linarith
  simp [min_eq_right h32, le_min h30 h31]

private lemma barrelRadius_ge_fifth_of_mem {z : ℝ} (hz1 : -3 / 4 ≤ z) (hz2 : z ≤ -7 / 10) :
    1 / 5 ≤ barrelRadius z := by
  rw [barrelRadius_eq_line3_of_le (by linarith)]
  linarith

private lemma mem_frontier_convexBarrel_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ frontier convexBarrel ↔
      p ∈ convexBarrel ∧ (p 2 = 19 / 25 ∨ p 2 = -3 / 4 ∨ ‖projXY p‖ = barrelRadius (p 2)) := by
  constructor
  · intro hp
    have hp_mem : p ∈ convexBarrel := by
      have hcl := frontier_subset_closure hp
      rwa [isSolid_convexBarrel.isClosed.closure_eq] at hcl
    refine ⟨hp_mem, ?_⟩
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      {q | -3 / 4 < q 2 ∧ q 2 < 19 / 25 ∧ ‖projXY q‖ < barrelRadius (q 2)}
    have hU_open : IsOpen U := by
      have hU_eq : U =
          {q : EuclideanSpace ℝ (Fin 3) | -3 / 4 < q 2} ∩
          ({q : EuclideanSpace ℝ (Fin 3) | q 2 < 19 / 25} ∩
          {q : EuclideanSpace ℝ (Fin 3) | ‖projXY q‖ < barrelRadius (q 2)}) := by
        ext q
        simp [U]
      rw [hU_eq]
      have hcontZ : Continuous (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) :=
        PiLp.continuous_apply 2 _ 2
      have hcontL : Continuous (fun q : EuclideanSpace ℝ (Fin 3) ↦ ‖projXY q‖) :=
        continuous_projXY_local.norm
      have hcontR : Continuous (fun q : EuclideanSpace ℝ (Fin 3) ↦ barrelRadius (q 2)) :=
        continuous_barrelRadius_local.comp hcontZ
      exact (isOpen_lt continuous_const hcontZ).inter
        ((isOpen_lt hcontZ continuous_const).inter (isOpen_lt hcontL hcontR))
    have hU_sub : U ⊆ convexBarrel := by
      intro q ⟨hq1, hq2, hq3⟩
      rw [convexBarrel_def]
      exact ⟨hq1.le, hq2.le, hq3.le⟩
    have hp_notU : p ∉ U := fun hpU ↦ hp.2 (interior_maximal hU_sub hU_open hpU)
    rw [convexBarrel_def] at hp_mem
    rcases hp_mem with ⟨hp1, hp2, hp3⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne1, hne2, hne3⟩
    exact hp_notU ⟨lt_of_le_of_ne hp1 (Ne.symm hne2), lt_of_le_of_ne hp2 hne1,
      lt_of_le_of_ne hp3 hne3⟩
  · rintro ⟨hp_mem, hbd⟩
    refine ⟨subset_closure hp_mem, fun hp_int ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε
    have hδ_lt : δ < ε := half_lt_self hε
    rcases hbd with hz_top | hz_bot | hrad
    · let q : EuclideanSpace ℝ (Fin 3) := p + δ • WithLp.toLp 2 ![0, 0, 1]
      have hq_ball : q ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm, show q - p = δ • WithLp.toLp 2 ![0, 0, 1] by
          dsimp [q]; abel]
        have hunit : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          norm_num
        rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, hunit, mul_one]
        exact hδ_lt
      have hq_mem : q ∈ convexBarrel := interior_subset (hball hq_ball)
      rw [convexBarrel_def] at hq_mem
      have hq2 : q 2 = 19 / 25 + δ := by simp [q, hz_top]
      linarith [hq_mem.2.1]
    · let q : EuclideanSpace ℝ (Fin 3) := p - δ • WithLp.toLp 2 ![0, 0, 1]
      have hq_ball : q ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm, show q - p = -(δ • WithLp.toLp 2 ![0, 0, 1]) by
          dsimp [q]; abel]
        have hunit : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          norm_num
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le, hunit, mul_one]
        exact hδ_lt
      have hq_mem : q ∈ convexBarrel := interior_subset (hball hq_ball)
      rw [convexBarrel_def] at hq_mem
      have hq2 : q 2 = -3 / 4 - δ := by simp [q, hz_bot]
      linarith [hq_mem.1]
    · by_cases hxy : ‖projXY p‖ = 0
      · let q : EuclideanSpace ℝ (Fin 3) := p + δ • WithLp.toLp 2 ![1, 0, 0]
        have hq_ball : q ∈ Metric.ball p ε := by
          rw [Metric.mem_ball, dist_eq_norm, show q - p = δ • WithLp.toLp 2 ![1, 0, 0] by
            dsimp [q]; abel]
          have hunit : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
            rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
            norm_num
          rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, hunit, mul_one]
          exact hδ_lt
        have hq_mem : q ∈ convexBarrel := interior_subset (hball hq_ball)
        rw [convexBarrel_def] at hq_mem
        have hq2 : q 2 = p 2 := by simp [q]
        have hp_proj0 : projXY p = 0 := norm_eq_zero.mp hxy
        have hp0 : p 0 = 0 := by
          simpa [projXY_def] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hp_proj0
        have hp1 : p 1 = 0 := by
          simpa [projXY_def] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hp_proj0
        have hq_proj : ‖projXY q‖ = δ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) hδ_pos.le, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp [q, projXY_def, hp0, hp1, sq_abs]
        have hq_rad := hq_mem.2.2
        rw [hq2] at hq_rad
        linarith
      · have hxy_pos : 0 < ‖projXY p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
        let dir : EuclideanSpace ℝ (Fin 3) := (‖projXY p‖⁻¹) • WithLp.toLp 2 ![p 0, p 1, 0]
        have hdir_norm : ‖dir‖ = 1 := by
          have hnorm_xy : ‖(WithLp.toLp 2 ![p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3))‖ =
              ‖projXY p‖ := by
            rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
              PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
            simp [projXY_def]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxy_pos.le), hnorm_xy,
            inv_mul_cancel₀ hxy]
        let q : EuclideanSpace ℝ (Fin 3) := p + δ • dir
        have hq_ball : q ∈ Metric.ball p ε := by
          rw [Metric.mem_ball, dist_eq_norm, show q - p = δ • dir by dsimp [q]; abel,
            norm_smul, Real.norm_of_nonneg hδ_pos.le, hdir_norm, mul_one]
          exact hδ_lt
        have hq_mem : q ∈ convexBarrel := interior_subset (hball hq_ball)
        rw [convexBarrel_def] at hq_mem
        have hq2 : q 2 = p 2 := by simp [q, dir]
        have hq_proj_eq : projXY q = (1 + δ * ‖projXY p‖⁻¹) • projXY p := by
          ext i
          fin_cases i <;> simp [q, dir, projXY_def] <;> ring
        have hq_proj_norm : ‖projXY q‖ = ‖projXY p‖ + δ := by
          have hfac : 0 ≤ 1 + δ * ‖projXY p‖⁻¹ := by positivity
          rw [hq_proj_eq, norm_smul, Real.norm_of_nonneg hfac]
          field_simp [hxy]
        have hq_rad := hq_mem.2.2
        rw [hq2] at hq_rad
        linarith

private lemma mem_frontier_nonConvexBarrel_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ frontier nonConvexBarrel ↔
      p ∈ nonConvexBarrel ∧
        (p 2 = 19 / 25 ∨ ‖projXY p‖ = barrelRadius (p 2) ∨
          (p 2 ≤ -7 / 10 ∧ ‖projXY p‖ = 4 * (-7 / 10 - p 2))) := by
  constructor
  · intro hp
    have hp_mem : p ∈ nonConvexBarrel := by
      have hcl := frontier_subset_closure hp
      rwa [isSolid_nonConvexBarrel.isClosed.closure_eq] at hcl
    refine ⟨hp_mem, ?_⟩
    let V : Set (EuclideanSpace ℝ (Fin 3)) :=
      {q | -3 / 4 < q 2 ∧ q 2 < 19 / 25 ∧ ‖projXY q‖ < barrelRadius (q 2) ∧
        (-7 / 10 < q 2 ∨ 4 * (-7 / 10 - q 2) < ‖projXY q‖)}
    have hV_open : IsOpen V := by
      have hV_eq : V =
          {q : EuclideanSpace ℝ (Fin 3) | -3 / 4 < q 2} ∩
          ({q : EuclideanSpace ℝ (Fin 3) | q 2 < 19 / 25} ∩
          ({q : EuclideanSpace ℝ (Fin 3) | ‖projXY q‖ < barrelRadius (q 2)} ∩
          ({q : EuclideanSpace ℝ (Fin 3) | -7 / 10 < q 2} ∪
          {q : EuclideanSpace ℝ (Fin 3) | 4 * (-7 / 10 - q 2) < ‖projXY q‖}))) := by
        ext q
        simp [V]
      rw [hV_eq]
      have hcontZ : Continuous (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) :=
        PiLp.continuous_apply 2 _ 2
      have hcontL : Continuous (fun q : EuclideanSpace ℝ (Fin 3) ↦ ‖projXY q‖) :=
        continuous_projXY_local.norm
      have hcontR : Continuous (fun q : EuclideanSpace ℝ (Fin 3) ↦ barrelRadius (q 2)) :=
        continuous_barrelRadius_local.comp hcontZ
      have hcontC : Continuous (fun q : EuclideanSpace ℝ (Fin 3) ↦ 4 * (-7 / 10 - q 2)) :=
        continuous_const.mul (continuous_const.sub hcontZ)
      exact (isOpen_lt continuous_const hcontZ).inter
        ((isOpen_lt hcontZ continuous_const).inter
          ((isOpen_lt hcontL hcontR).inter
            ((isOpen_lt continuous_const hcontZ).union (isOpen_lt hcontC hcontL))))
    have hV_sub : V ⊆ nonConvexBarrel := by
      intro q ⟨hq1, hq2, hq3, hq4⟩
      rw [nonConvexBarrel_def, convexBarrel_def, openDimpleCone_def]
      refine ⟨⟨hq1.le, hq2.le, hq3.le⟩, ?_⟩
      rintro ⟨hdz, hdr⟩
      rcases hq4 with hq4 | hq4 <;> linarith
    have hp_notV : p ∉ V := fun hpV ↦ hp.2 (interior_maximal hV_sub hV_open hpV)
    rw [nonConvexBarrel_def, convexBarrel_def, openDimpleCone_def] at hp_mem
    rcases hp_mem with ⟨⟨hp1, hp2, hp3⟩, hp_nc⟩
    by_cases htop : p 2 = 19 / 25
    · exact Or.inl htop
    · by_cases hrad : ‖projXY p‖ = barrelRadius (p 2)
      · exact Or.inr (Or.inl hrad)
      · by_cases hbot : p 2 = -3 / 4
        · have hrad_bot : barrelRadius (p 2) = 1 / 5 := by
            rw [hbot, barrelRadius_eq_line3_of_le (by norm_num)]
            norm_num
          have hge : 1 / 5 ≤ ‖projXY p‖ := by
            simp only [Set.mem_ofPred_eq, not_and, not_lt] at hp_nc
            have h1 := hp_nc (by linarith)
            linarith
          have heq5 : ‖projXY p‖ = 1 / 5 := le_antisymm (hrad_bot ▸ hp3) hge
          exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
        · have hp1_lt : -3 / 4 < p 2 := lt_of_le_of_ne hp1 (Ne.symm hbot)
          have hp2_lt : p 2 < 19 / 25 := lt_of_le_of_ne hp2 htop
          have hp3_lt : ‖projXY p‖ < barrelRadius (p 2) := lt_of_le_of_ne hp3 hrad
          have hcone_le : ¬ (-7 / 10 < p 2 ∨ 4 * (-7 / 10 - p 2) < ‖projXY p‖) := fun h4 ↦
            hp_notV ⟨hp1_lt, hp2_lt, hp3_lt, h4⟩
          push Not at hcone_le
          rcases hcone_le with ⟨hz_le, hr_le⟩
          refine Or.inr (Or.inr ⟨hz_le, ?_⟩)
          rcases eq_or_lt_of_le hz_le with hz_eq | hz_lt
          · have h0 : ‖projXY p‖ ≤ 0 := by linarith
            have h0' : ‖projXY p‖ = 0 := le_antisymm h0 (norm_nonneg _)
            linarith
          · simp only [Set.mem_ofPred_eq, not_and, not_lt] at hp_nc
            exact le_antisymm hr_le (hp_nc hz_lt)
  · rintro ⟨hp_mem, hbd⟩
    refine ⟨subset_closure hp_mem, fun hp_int ↦ ?_⟩
    rcases hbd with htop | hrad | ⟨hz_le, hcone⟩
    · have hp_int_cb : p ∈ interior convexBarrel := by
        have hsub : nonConvexBarrel ⊆ convexBarrel := by
          rw [nonConvexBarrel_def]
          exact Set.sdiff_subset
        exact interior_mono hsub hp_int
      have hfront : p ∈ frontier convexBarrel :=
        (mem_frontier_convexBarrel_iff p).mpr
          ⟨(nonConvexBarrel_def ▸ hp_mem).1, Or.inl htop⟩
      exact hfront.2 hp_int_cb
    · have hp_int_cb : p ∈ interior convexBarrel := by
        have hsub : nonConvexBarrel ⊆ convexBarrel := by
          rw [nonConvexBarrel_def]
          exact Set.sdiff_subset
        exact interior_mono hsub hp_int
      have hfront : p ∈ frontier convexBarrel :=
        (mem_frontier_convexBarrel_iff p).mpr
          ⟨(nonConvexBarrel_def ▸ hp_mem).1, Or.inr (Or.inr hrad)⟩
      exact hfront.2 hp_int_cb
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
      let δ : ℝ := ε / 2
      have hδ_pos : 0 < δ := half_pos hε
      have hδ_lt : δ < ε := half_lt_self hε
      let q : EuclideanSpace ℝ (Fin 3) := p - δ • WithLp.toLp 2 ![0, 0, 1]
      have hq_ball : q ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm, show q - p = -(δ • WithLp.toLp 2 ![0, 0, 1]) by
          dsimp [q]; abel]
        have hunit : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          norm_num
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le, hunit, mul_one]
        exact hδ_lt
      have hq_mem : q ∈ nonConvexBarrel := interior_subset (hball hq_ball)
      rw [nonConvexBarrel_def, openDimpleCone_def] at hq_mem
      have hq2 : q 2 = p 2 - δ := by simp [q]
      have hq_proj : projXY q = projXY p := by
        ext i
        fin_cases i <;> simp [q, projXY_def]
      exact hq_mem.2 ⟨by linarith, by rw [hq_proj, hq2, hcone]; linarith⟩

private lemma lateral_barrel_preimage
    {knotsR knotsRho knotsZ : Fin 6 → ℝ} (hr : StrictMono knotsR)
    (hr0 : knotsR 0 = 0) (hrho0 : knotsRho 0 = 0) (hr5 : knotsR 5 ≤ Real.pi)
    (hkrho : knotsRho 0 = 0 ∧ knotsRho 1 = 93 / 100 ∧ knotsRho 2 = 119 / 100 ∧
      knotsRho 3 = 93 / 100 ∧ knotsRho 4 = 1 / 5)
    (hkZ : knotsZ 0 = 19 / 25 ∧ knotsZ 1 = 27 / 50 ∧ knotsZ 2 = 0 ∧
      knotsZ 3 = -27 / 50 ∧ knotsZ 4 = -3 / 4)
    {p : EuclideanSpace ℝ (Fin 3)} (hp_z : p 2 ∈ Set.Icc (-3 / 4 : ℝ) (19 / 25))
    (hp_rad : ‖projXY p‖ = barrelRadius (p 2)) :
    ∃ q ∈ diskPi, radialRevMap (plCoord knotsR knotsRho) (plCoord knotsR knotsZ) q = p := by
  rcases hp_z with ⟨hz_lo, hz_hi⟩
  by_cases hz27 : 27 / 50 ≤ p 2
  · let t : ℝ := (19 / 25 - p 2) / (19 / 25 - 27 / 50)
    have hbrad := barrelRadius_eq_line0_of_ge hz27
    refine seg_preimage_of_combo hr hr0 hrho0 hr5 0 (t := t)
      (div_nonneg (by linarith) (by norm_num)) ((div_le_one (by norm_num)).mpr (by linarith)) ?_ ?_
    · simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, hkrho.1, hkrho.2.1, t]
      rw [hp_rad, hbrad]
      ring
    · simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, hkZ.1, hkZ.2.1, t]
      ring
  · push Not at hz27
    by_cases hz0 : 0 ≤ p 2
    · let t : ℝ := (27 / 50 - p 2) / (27 / 50 - 0)
      have hbrad := barrelRadius_eq_line1_of_mem hz0 hz27.le
      refine seg_preimage_of_combo hr hr0 hrho0 hr5 1 (t := t)
        (div_nonneg (by linarith) (by norm_num))
        ((div_le_one (by norm_num)).mpr (by linarith)) ?_ ?_
      · simp only [Fin.castSucc_one, Fin.succ_one_eq_two, hkrho.2.1, hkrho.2.2.1, t]
        rw [hp_rad, hbrad]
        ring
      · simp only [Fin.castSucc_one, Fin.succ_one_eq_two, hkZ.2.1, hkZ.2.2.1, t]
        ring
    · push Not at hz0
      by_cases hzm27 : -27 / 50 ≤ p 2
      · let t : ℝ := (0 - p 2) / (0 - (-27 / 50))
        have hbrad := barrelRadius_eq_line2_of_mem hzm27 hz0.le
        refine seg_preimage_of_combo hr hr0 hrho0 hr5 2 (t := t)
          (div_nonneg (by linarith) (by norm_num))
          ((div_le_one (by norm_num)).mpr (by linarith)) ?_ ?_
        · simp only [show (2 : Fin 5).castSucc = 2 from rfl,
            show (2 : Fin 5).succ = 3 from rfl, hkrho.2.2.1, hkrho.2.2.2.1, t]
          rw [hp_rad, hbrad]
          ring
        · simp only [show (2 : Fin 5).castSucc = 2 from rfl,
            show (2 : Fin 5).succ = 3 from rfl, hkZ.2.2.1, hkZ.2.2.2.1, t]
          ring
      · push Not at hzm27
        let t : ℝ := (-27 / 50 - p 2) / (-27 / 50 - (-3 / 4))
        have hbrad := barrelRadius_eq_line3_of_le hzm27.le
        refine seg_preimage_of_combo hr hr0 hrho0 hr5 3 (t := t)
          (div_nonneg (by linarith) (by norm_num))
          ((div_le_one (by norm_num)).mpr (by linarith)) ?_ ?_
        · simp only [show (3 : Fin 5).castSucc = 3 from rfl,
            show (3 : Fin 5).succ = 4 from rfl, hkrho.2.2.2.1, hkrho.2.2.2.2, t]
          rw [hp_rad, hbrad]
          ring
        · simp only [show (3 : Fin 5).castSucc = 3 from rfl,
            show (3 : Fin 5).succ = 4 from rfl, hkZ.2.2.2.1, hkZ.2.2.2.2, t]
          ring

private lemma radialRevMap_lateral_segment_mem
    {knotsRho knotsZ : Fin 6 → ℝ}
    (hkRho : knotsRho 0 = 0 ∧ knotsRho 1 = 93 / 100 ∧ knotsRho 2 = 119 / 100 ∧
      knotsRho 3 = 93 / 100 ∧ knotsRho 4 = 1 / 5)
    (hkZ : knotsZ 0 = 19 / 25 ∧ knotsZ 1 = 27 / 50 ∧ knotsZ 2 = 0 ∧
      knotsZ 3 = -27 / 50 ∧ knotsZ 4 = -3 / 4)
    {p : EuclideanSpace ℝ (Fin 3)} {k : Fin 5} (hk : k ≠ 4) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hrho : ‖projXY p‖ = (1 - t) * knotsRho k.castSucc + t * knotsRho k.succ)
    (hz : p 2 = (1 - t) * knotsZ k.castSucc + t * knotsZ k.succ) :
    p ∈ convexBarrel ∧ ‖projXY p‖ = barrelRadius (p 2) ∧ p ∉ openDimpleCone := by
  fin_cases k
  · replace hrho : ‖projXY p‖ = (1 - t) * knotsRho 0 + t * knotsRho 1 := hrho
    replace hz : p 2 = (1 - t) * knotsZ 0 + t * knotsZ 1 := hz
    have hz_mem : p 2 ∈ Set.Icc (27 / 50 : ℝ) (19 / 25) := by
      rw [hz, hkZ.1, hkZ.2.1]
      exact ⟨by nlinarith, by nlinarith⟩
    have hbrad : barrelRadius (p 2) = (-93 / 22 : ℝ) * p 2 + 1767 / 550 :=
      barrelRadius_eq_line0_of_ge hz_mem.1
    have hrad : ‖projXY p‖ = barrelRadius (p 2) := by
      rw [hrho, hbrad, hz, hkRho.1, hkRho.2.1, hkZ.1, hkZ.2.1]
      ring
    refine ⟨?_, hrad, ?_⟩
    · rw [convexBarrel_def]
      exact ⟨by linarith [hz_mem.1], hz_mem.2, hrad.le⟩
    · rw [openDimpleCone_def]
      intro ⟨hdz, _⟩
      linarith [hz_mem.1]
  · replace hrho : ‖projXY p‖ = (1 - t) * knotsRho 1 + t * knotsRho 2 := hrho
    replace hz : p 2 = (1 - t) * knotsZ 1 + t * knotsZ 2 := hz
    have hz_mem : p 2 ∈ Set.Icc (0 : ℝ) (27 / 50) := by
      rw [hz, hkZ.2.1, hkZ.2.2.1]
      exact ⟨by nlinarith, by nlinarith⟩
    have hbrad : barrelRadius (p 2) = (-13 / 27 : ℝ) * p 2 + 119 / 100 :=
      barrelRadius_eq_line1_of_mem hz_mem.1 hz_mem.2
    have hrad : ‖projXY p‖ = barrelRadius (p 2) := by
      rw [hrho, hbrad, hz, hkRho.2.1, hkRho.2.2.1, hkZ.2.1, hkZ.2.2.1]
      ring
    refine ⟨?_, hrad, ?_⟩
    · rw [convexBarrel_def]
      exact ⟨by linarith [hz_mem.1], by linarith [hz_mem.2], hrad.le⟩
    · rw [openDimpleCone_def]
      intro ⟨hdz, _⟩
      linarith [hz_mem.1]
  · replace hrho : ‖projXY p‖ = (1 - t) * knotsRho 2 + t * knotsRho 3 := hrho
    replace hz : p 2 = (1 - t) * knotsZ 2 + t * knotsZ 3 := hz
    have hz_mem : p 2 ∈ Set.Icc (-27 / 50 : ℝ) 0 := by
      rw [hz, hkZ.2.2.1, hkZ.2.2.2.1]
      exact ⟨by nlinarith, by nlinarith⟩
    have hbrad : barrelRadius (p 2) = (13 / 27 : ℝ) * p 2 + 119 / 100 :=
      barrelRadius_eq_line2_of_mem hz_mem.1 hz_mem.2
    have hrad : ‖projXY p‖ = barrelRadius (p 2) := by
      rw [hrho, hbrad, hz, hkRho.2.2.1, hkRho.2.2.2.1, hkZ.2.2.1, hkZ.2.2.2.1]
      ring
    refine ⟨?_, hrad, ?_⟩
    · rw [convexBarrel_def]
      exact ⟨by linarith [hz_mem.1], by linarith [hz_mem.2], hrad.le⟩
    · rw [openDimpleCone_def]
      intro ⟨hdz, _⟩
      linarith [hz_mem.1]
  · replace hrho : ‖projXY p‖ = (1 - t) * knotsRho 3 + t * knotsRho 4 := hrho
    replace hz : p 2 = (1 - t) * knotsZ 3 + t * knotsZ 4 := hz
    have hz_mem : p 2 ∈ Set.Icc (-3 / 4 : ℝ) (-27 / 50) := by
      rw [hz, hkZ.2.2.2.1, hkZ.2.2.2.2]
      exact ⟨by nlinarith, by nlinarith⟩
    have hbrad : barrelRadius (p 2) = (73 / 21 : ℝ) * p 2 + 393 / 140 :=
      barrelRadius_eq_line3_of_le hz_mem.2
    have hrad : ‖projXY p‖ = barrelRadius (p 2) := by
      rw [hrho, hbrad, hz, hkRho.2.2.2.1, hkRho.2.2.2.2, hkZ.2.2.2.1, hkZ.2.2.2.2]
      ring
    refine ⟨?_, hrad, ?_⟩
    · rw [convexBarrel_def]
      exact ⟨hz_mem.1, by linarith [hz_mem.2], hrad.le⟩
    · rw [openDimpleCone_def]
      intro ⟨_, hdr⟩
      linarith [hz_mem.1]
  · exact absurd rfl hk

/-! ### 2. Wrapping Map for `convexBarrel` -/

/-- Radius knot vector in `[0, π)` for the $1$-Lipschitz wrap of `convexBarrel`. -/
noncomputable def convexKnotsR : Fin 6 → ℝ :=
  ![0, 96 / 100, 156 / 100, 216 / 100, 292 / 100, 312 / 100]

/-- Definitional unfolding of `Papers.arxiv_2604_02925.convexKnotsR`. -/
theorem convexKnotsR_def :
    convexKnotsR = ![0, 96 / 100, 156 / 100, 216 / 100, 292 / 100, 312 / 100] := by
  unfold convexKnotsR; rfl

/-- Horizontal radius profile values at the knots of `convexBarrelMap`. -/
noncomputable def convexKnotsRho : Fin 6 → ℝ :=
  ![0, 93 / 100, 119 / 100, 93 / 100, 1 / 5, 0]

/-- Definitional unfolding of `Papers.arxiv_2604_02925.convexKnotsRho`. -/
theorem convexKnotsRho_def :
    convexKnotsRho = ![0, 93 / 100, 119 / 100, 93 / 100, 1 / 5, 0] := by
  unfold convexKnotsRho; rfl

/-- Vertical coordinate profile values at the knots of `convexBarrelMap`. -/
noncomputable def convexKnotsZ : Fin 6 → ℝ :=
  ![19 / 25, 27 / 50, 0, -27 / 50, -3 / 4, -3 / 4]

/-- Definitional unfolding of `Papers.arxiv_2604_02925.convexKnotsZ`. -/
theorem convexKnotsZ_def :
    convexKnotsZ = ![19 / 25, 27 / 50, 0, -27 / 50, -3 / 4, -3 / 4] := by
  unfold convexKnotsZ; rfl

/-- Piecewise-linear $1$-Lipschitz wrapping map from `diskPi` onto `frontier convexBarrel`. -/
noncomputable def convexBarrelMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  radialRevMap (plCoord convexKnotsR convexKnotsRho) (plCoord convexKnotsR convexKnotsZ) p

/-- Definitional unfolding of `Papers.arxiv_2604_02925.convexBarrelMap`. -/
theorem convexBarrelMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    convexBarrelMap p =
      radialRevMap (plCoord convexKnotsR convexKnotsRho) (plCoord convexKnotsR convexKnotsZ) p := by
  unfold convexBarrelMap; rfl

private lemma strictMono_convexKnotsR : StrictMono convexKnotsR := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  fin_cases k <;> norm_num [convexKnotsR_def]

private lemma convexKnotsRho_nonneg : ∀ i : Fin 6, 0 ≤ convexKnotsRho i := by
  intro i
  fin_cases i <;> norm_num [convexKnotsRho_def]

private lemma convexKnotsR_five_lt_pi : convexKnotsR 5 < Real.pi := by
  have h5 : convexKnotsR 5 = 312 / 100 := by simp [convexKnotsR_def]
  rw [h5]
  linarith [Real.pi_gt_d4]

/-- `convexBarrelMap` is $1$-Lipschitz on `diskPi`. -/
theorem lipschitzOnWith_convexBarrelMap : LipschitzOnWith 1 convexBarrelMap diskPi := by
  rw [show convexBarrelMap =
      radialRevMap (plCoord convexKnotsR convexKnotsRho) (plCoord convexKnotsR convexKnotsZ) from
    funext convexBarrelMap_def]
  refine lipschitzOnWith_plRadialRevMap convexKnotsR convexKnotsRho convexKnotsZ
    strictMono_convexKnotsR (by simp [convexKnotsR_def]) (by simp [convexKnotsRho_def])
    convexKnotsRho_nonneg fun k ↦ ?_
  fin_cases k <;> norm_num [convexKnotsR_def, convexKnotsRho_def, convexKnotsZ_def]

/-- The boundary `frontier convexBarrel` is contained in `convexBarrelMap '' diskPi`. -/
theorem frontier_convexBarrel_subset_image : frontier convexBarrel ⊆ convexBarrelMap '' diskPi := by
  intro p hp
  have hmap_eq : convexBarrelMap =
      radialRevMap (plCoord convexKnotsR convexKnotsRho) (plCoord convexKnotsR convexKnotsZ) :=
    funext convexBarrelMap_def
  rw [hmap_eq]
  obtain ⟨hp_mem, hbd⟩ := (mem_frontier_convexBarrel_iff p).mp hp
  rw [convexBarrel_def] at hp_mem
  have hr0 : convexKnotsR 0 = 0 := by simp [convexKnotsR_def]
  have hrho0 : convexKnotsRho 0 = 0 := by simp [convexKnotsRho_def]
  have hr5 : convexKnotsR 5 ≤ Real.pi := convexKnotsR_five_lt_pi.le
  rcases hbd with htop | hbot | hrad
  · have hbrad : barrelRadius (p 2) = 0 := by
      rw [htop, barrelRadius_eq_line0_of_ge (by norm_num)]
      norm_num
    have hxy0 : ‖projXY p‖ = 0 := le_antisymm (by linarith [hp_mem.2.2]) (norm_nonneg _)
    refine seg_preimage_of_combo strictMono_convexKnotsR hr0 hrho0 hr5 0 (t := 0)
      le_rfl zero_le_one ?_ ?_
    · simp [convexKnotsRho_def, hxy0]
    · simp [convexKnotsZ_def, htop]
  · have hbrad : barrelRadius (p 2) = 1 / 5 := by
      rw [hbot, barrelRadius_eq_line3_of_le (by norm_num)]
      norm_num
    have hxy_le : ‖projXY p‖ ≤ 1 / 5 := by linarith [hp_mem.2.2]
    let t : ℝ := 1 - 5 * ‖projXY p‖
    refine seg_preimage_of_combo strictMono_convexKnotsR hr0 hrho0 hr5 4 (t := t)
      (by dsimp [t]; linarith) (by dsimp [t]; linarith [norm_nonneg (projXY p)]) ?_ ?_
    · simp only [show (4 : Fin 5).castSucc = 4 from rfl,
        show (4 : Fin 5).succ = 5 from rfl, convexKnotsRho_def, t]
      norm_num
      ring
    · simp only [show (4 : Fin 5).castSucc = 4 from rfl,
        show (4 : Fin 5).succ = 5 from rfl, convexKnotsZ_def, t]
      norm_num
      linarith
  · exact lateral_barrel_preimage strictMono_convexKnotsR hr0 hrho0 hr5
      ⟨by simp [convexKnotsRho_def], by simp [convexKnotsRho_def], by simp [convexKnotsRho_def],
        by simp [convexKnotsRho_def], by simp [convexKnotsRho_def]⟩
      ⟨by simp [convexKnotsZ_def], by simp [convexKnotsZ_def], by simp [convexKnotsZ_def],
        by simp [convexKnotsZ_def], by simp [convexKnotsZ_def]⟩
      ⟨hp_mem.1, hp_mem.2.1⟩ hrad

/-- The image of `diskPi` under `convexBarrelMap` equals `frontier convexBarrel`. -/
theorem image_convexBarrelMap_diskPi : convexBarrelMap '' diskPi = frontier convexBarrel := by
  refine subset_antisymm ?_ frontier_convexBarrel_subset_image
  rintro _ ⟨q, _, rfl⟩
  rw [mem_frontier_convexBarrel_iff]
  have hr0 : convexKnotsR 0 = 0 := by simp [convexKnotsR_def]
  have hrho0 : convexKnotsRho 0 = 0 := by simp [convexKnotsRho_def]
  have hq0 : convexKnotsR 0 ≤ ‖q‖ := hr0 ▸ norm_nonneg q
  obtain ⟨k, t, ⟨ht0, ht1⟩, hrho_eq, hz_eq⟩ :=
    plCoord_pair_mem_segment (knotsRho := convexKnotsRho) (knotsZ := convexKnotsZ)
      strictMono_convexKnotsR hq0
  have hnorm_proj : ‖projXY (convexBarrelMap q)‖ =
      (1 - t) * convexKnotsRho k.castSucc + t * convexKnotsRho k.succ := by
    rw [convexBarrelMap_def, norm_projXY_radialRevMap
      (by conv_lhs => rw [← hr0]
          rw [plCoord_apply_knot strictMono_convexKnotsR 0, hrho0])
      (plCoord_nonneg strictMono_convexKnotsR convexKnotsRho_nonneg), hrho_eq]
  have hz_proj : (convexBarrelMap q) 2 =
      (1 - t) * convexKnotsZ k.castSucc + t * convexKnotsZ k.succ := by
    rw [convexBarrelMap_def, radialRevMap_apply_two, hz_eq]
  by_cases hk4 : k = 4
  · subst hk4
    have hz_bot : (convexBarrelMap q) 2 = -3 / 4 := by
      rw [hz_proj]
      simp only [show (4 : Fin 5).castSucc = 4 from rfl,
        show (4 : Fin 5).succ = 5 from rfl, convexKnotsZ_def]
      norm_num
      ring
    have hrho_le : ‖projXY (convexBarrelMap q)‖ ≤ 1 / 5 := by
      rw [hnorm_proj]
      simp only [show (4 : Fin 5).castSucc = 4 from rfl,
        show (4 : Fin 5).succ = 5 from rfl, convexKnotsRho_def]
      norm_num
      linarith
    have hbrad : barrelRadius (-3 / 4) = 1 / 5 := by
      rw [barrelRadius_eq_line3_of_le (by norm_num)]
      norm_num
    refine ⟨?_, Or.inr (Or.inl hz_bot)⟩
    rw [convexBarrel_def]
    change -3 / 4 ≤ (convexBarrelMap q) 2 ∧ (convexBarrelMap q) 2 ≤ 19 / 25 ∧
      ‖projXY (convexBarrelMap q)‖ ≤ barrelRadius ((convexBarrelMap q) 2)
    rw [hz_bot, hbrad]
    exact ⟨by norm_num, by norm_num, hrho_le⟩
  · obtain ⟨hcb, hrad, _⟩ := radialRevMap_lateral_segment_mem
      ⟨by simp [convexKnotsRho_def], by simp [convexKnotsRho_def], by simp [convexKnotsRho_def],
        by simp [convexKnotsRho_def], by simp [convexKnotsRho_def]⟩
      ⟨by simp [convexKnotsZ_def], by simp [convexKnotsZ_def], by simp [convexKnotsZ_def],
        by simp [convexKnotsZ_def], by simp [convexKnotsZ_def]⟩
      hk4 ht0 ht1 hnorm_proj hz_proj
    exact ⟨hcb, Or.inr (Or.inr hrad)⟩

/-- `convexBarrelMap` realizes a $1$-Lipschitz wrapping of `convexBarrel` by `diskPi`. -/
theorem wrapsWith_diskPi_convexBarrel : WrapsWith diskPi convexBarrel convexBarrelMap := by
  refine WrapsWith.of_frontier_subset lipschitzOnWith_convexBarrelMap ?_
  rw [image_convexBarrelMap_diskPi]

/-- `diskPi` wraps `convexBarrel`. -/
theorem wraps_diskPi_convexBarrel : Wraps diskPi convexBarrel :=
  (wraps_def diskPi convexBarrel).mpr ⟨convexBarrelMap, wrapsWith_diskPi_convexBarrel⟩

/-- `convexBarrelMap` collapses `frontier diskPi` to `(0, 0, -3/4)`, hence is pointwise boundary
glued. -/
theorem isPointwiseBoundaryGlued_convexBarrelMap :
    IsPointwiseBoundaryGlued diskPi convexBarrelMap := by
  rw [show convexBarrelMap =
      radialRevMap (plCoord convexKnotsR convexKnotsRho) (plCoord convexKnotsR convexKnotsZ) from
    funext convexBarrelMap_def]
  refine isPointwiseBoundaryGlued_radialRevMap_diskPi ?_
  have hlast : convexKnotsR (Fin.last 5) ≤ Real.pi := by
    simpa [Fin.last] using convexKnotsR_five_lt_pi.le
  rw [plCoord_eq_const_of_ge strictMono_convexKnotsR hlast]
  simp [convexKnotsRho_def]

/-- `convexBarrelMap` realizes a boundary-glued $1$-Lipschitz wrapping of `convexBarrel` by
`diskPi`. -/
theorem boundaryGluedWrapsWith_diskPi_convexBarrel :
    BoundaryGluedWrapsWith diskPi convexBarrel convexBarrelMap :=
  BoundaryGluedWrapsWith.of_pointwise wrapsWith_diskPi_convexBarrel
    isPointwiseBoundaryGlued_convexBarrelMap

/-- `diskPi` boundary-glued wraps `convexBarrel`. -/
theorem boundaryGluedWraps_diskPi_convexBarrel : BoundaryGluedWraps diskPi convexBarrel :=
  (boundaryGluedWraps_def diskPi convexBarrel).mpr
    ⟨convexBarrelMap, boundaryGluedWrapsWith_diskPi_convexBarrel⟩

/-! ### 3. Wrapping Map for `nonConvexBarrel` -/

/-- Radius knot vector in `[0, π)` for the $1$-Lipschitz wrap of `nonConvexBarrel`. -/
noncomputable def nonConvexKnotsR : Fin 6 → ℝ :=
  ![0, 96 / 100, 156 / 100, 216 / 100, 292 / 100, 313 / 100]

/-- Definitional unfolding of `Papers.arxiv_2604_02925.nonConvexKnotsR`. -/
theorem nonConvexKnotsR_def :
    nonConvexKnotsR = ![0, 96 / 100, 156 / 100, 216 / 100, 292 / 100, 313 / 100] := by
  unfold nonConvexKnotsR; rfl

/-- Horizontal radius profile values at the knots of `nonConvexBarrelMap`. -/
noncomputable def nonConvexKnotsRho : Fin 6 → ℝ :=
  ![0, 93 / 100, 119 / 100, 93 / 100, 1 / 5, 0]

/-- Definitional unfolding of `Papers.arxiv_2604_02925.nonConvexKnotsRho`. -/
theorem nonConvexKnotsRho_def :
    nonConvexKnotsRho = ![0, 93 / 100, 119 / 100, 93 / 100, 1 / 5, 0] := by
  unfold nonConvexKnotsRho; rfl

/-- Vertical coordinate profile values at the knots of `nonConvexBarrelMap`. -/
noncomputable def nonConvexKnotsZ : Fin 6 → ℝ :=
  ![19 / 25, 27 / 50, 0, -27 / 50, -3 / 4, -7 / 10]

/-- Definitional unfolding of `Papers.arxiv_2604_02925.nonConvexKnotsZ`. -/
theorem nonConvexKnotsZ_def :
    nonConvexKnotsZ = ![19 / 25, 27 / 50, 0, -27 / 50, -3 / 4, -7 / 10] := by
  unfold nonConvexKnotsZ; rfl

/-- Piecewise-linear $1$-Lipschitz wrapping map from `diskPi` onto `frontier nonConvexBarrel`. -/
noncomputable def nonConvexBarrelMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  radialRevMap (plCoord nonConvexKnotsR nonConvexKnotsRho)
    (plCoord nonConvexKnotsR nonConvexKnotsZ) p

/-- Definitional unfolding of `Papers.arxiv_2604_02925.nonConvexBarrelMap`. -/
theorem nonConvexBarrelMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    nonConvexBarrelMap p =
      radialRevMap (plCoord nonConvexKnotsR nonConvexKnotsRho)
        (plCoord nonConvexKnotsR nonConvexKnotsZ) p := by
  unfold nonConvexBarrelMap; rfl

private lemma strictMono_nonConvexKnotsR : StrictMono nonConvexKnotsR := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  fin_cases k <;> norm_num [nonConvexKnotsR_def]

private lemma nonConvexKnotsRho_nonneg : ∀ i : Fin 6, 0 ≤ nonConvexKnotsRho i := by
  intro i
  fin_cases i <;> norm_num [nonConvexKnotsRho_def]

private lemma nonConvexKnotsR_five_lt_pi : nonConvexKnotsR 5 < Real.pi := by
  have h5 : nonConvexKnotsR 5 = 313 / 100 := by simp [nonConvexKnotsR_def]
  rw [h5]
  linarith [Real.pi_gt_d4]

/-- `nonConvexBarrelMap` is $1$-Lipschitz on `diskPi`. -/
theorem lipschitzOnWith_nonConvexBarrelMap : LipschitzOnWith 1 nonConvexBarrelMap diskPi := by
  rw [show nonConvexBarrelMap =
      radialRevMap (plCoord nonConvexKnotsR nonConvexKnotsRho)
        (plCoord nonConvexKnotsR nonConvexKnotsZ) from funext nonConvexBarrelMap_def]
  refine lipschitzOnWith_plRadialRevMap nonConvexKnotsR nonConvexKnotsRho nonConvexKnotsZ
    strictMono_nonConvexKnotsR (by simp [nonConvexKnotsR_def]) (by simp [nonConvexKnotsRho_def])
    nonConvexKnotsRho_nonneg fun k ↦ ?_
  fin_cases k <;> norm_num [nonConvexKnotsR_def, nonConvexKnotsRho_def, nonConvexKnotsZ_def]

/-- The boundary `frontier nonConvexBarrel` is contained in `nonConvexBarrelMap '' diskPi`. -/
theorem frontier_nonConvexBarrel_subset_image :
    frontier nonConvexBarrel ⊆ nonConvexBarrelMap '' diskPi := by
  intro p hp
  have hmap_eq : nonConvexBarrelMap =
      radialRevMap (plCoord nonConvexKnotsR nonConvexKnotsRho)
        (plCoord nonConvexKnotsR nonConvexKnotsZ) := funext nonConvexBarrelMap_def
  rw [hmap_eq]
  obtain ⟨hp_mem, hbd⟩ := (mem_frontier_nonConvexBarrel_iff p).mp hp
  rw [nonConvexBarrel_def, convexBarrel_def] at hp_mem
  have hp_cb := hp_mem.1
  have hr0 : nonConvexKnotsR 0 = 0 := by simp [nonConvexKnotsR_def]
  have hrho0 : nonConvexKnotsRho 0 = 0 := by simp [nonConvexKnotsRho_def]
  have hr5 : nonConvexKnotsR 5 ≤ Real.pi := nonConvexKnotsR_five_lt_pi.le
  rcases hbd with htop | hrad | ⟨hz_le, hcone⟩
  · have hbrad : barrelRadius (p 2) = 0 := by
      rw [htop, barrelRadius_eq_line0_of_ge (by norm_num)]
      norm_num
    have hxy0 : ‖projXY p‖ = 0 := le_antisymm (by linarith [hp_cb.2.2]) (norm_nonneg _)
    refine seg_preimage_of_combo strictMono_nonConvexKnotsR hr0 hrho0 hr5 0 (t := 0)
      le_rfl zero_le_one ?_ ?_
    · simp [nonConvexKnotsRho_def, hxy0]
    · simp [nonConvexKnotsZ_def, htop]
  · exact lateral_barrel_preimage strictMono_nonConvexKnotsR hr0 hrho0 hr5
      ⟨by simp [nonConvexKnotsRho_def], by simp [nonConvexKnotsRho_def],
        by simp [nonConvexKnotsRho_def], by simp [nonConvexKnotsRho_def],
        by simp [nonConvexKnotsRho_def]⟩
      ⟨by simp [nonConvexKnotsZ_def], by simp [nonConvexKnotsZ_def],
        by simp [nonConvexKnotsZ_def], by simp [nonConvexKnotsZ_def],
        by simp [nonConvexKnotsZ_def]⟩
      ⟨hp_cb.1, hp_cb.2.1⟩ hrad
  · let t : ℝ := (p 2 + 3 / 4) / (1 / 20)
    refine seg_preimage_of_combo strictMono_nonConvexKnotsR hr0 hrho0 hr5 4 (t := t)
      (div_nonneg (by linarith [hp_cb.1]) (by norm_num))
      ((div_le_one (by norm_num)).mpr (by linarith [hz_le])) ?_ ?_
    · simp only [show (4 : Fin 5).castSucc = 4 from rfl,
        show (4 : Fin 5).succ = 5 from rfl, nonConvexKnotsRho_def, t]
      rw [hcone]
      norm_num
      ring
    · simp only [show (4 : Fin 5).castSucc = 4 from rfl,
        show (4 : Fin 5).succ = 5 from rfl, nonConvexKnotsZ_def, t]
      norm_num
      ring

/-- The image of `diskPi` under `nonConvexBarrelMap` equals `frontier nonConvexBarrel`. -/
theorem image_nonConvexBarrelMap_diskPi :
    nonConvexBarrelMap '' diskPi = frontier nonConvexBarrel := by
  refine subset_antisymm ?_ frontier_nonConvexBarrel_subset_image
  rintro _ ⟨q, _, rfl⟩
  rw [mem_frontier_nonConvexBarrel_iff]
  have hr0 : nonConvexKnotsR 0 = 0 := by simp [nonConvexKnotsR_def]
  have hrho0 : nonConvexKnotsRho 0 = 0 := by simp [nonConvexKnotsRho_def]
  have hq0 : nonConvexKnotsR 0 ≤ ‖q‖ := hr0 ▸ norm_nonneg q
  obtain ⟨k, t, ⟨ht0, ht1⟩, hrho_eq, hz_eq⟩ :=
    plCoord_pair_mem_segment (knotsRho := nonConvexKnotsRho) (knotsZ := nonConvexKnotsZ)
      strictMono_nonConvexKnotsR hq0
  have hnorm_proj : ‖projXY (nonConvexBarrelMap q)‖ =
      (1 - t) * nonConvexKnotsRho k.castSucc + t * nonConvexKnotsRho k.succ := by
    rw [nonConvexBarrelMap_def, norm_projXY_radialRevMap
      (by conv_lhs => rw [← hr0]
          rw [plCoord_apply_knot strictMono_nonConvexKnotsR 0, hrho0])
      (plCoord_nonneg strictMono_nonConvexKnotsR nonConvexKnotsRho_nonneg), hrho_eq]
  have hz_proj : (nonConvexBarrelMap q) 2 =
      (1 - t) * nonConvexKnotsZ k.castSucc + t * nonConvexKnotsZ k.succ := by
    rw [nonConvexBarrelMap_def, radialRevMap_apply_two, hz_eq]
  by_cases hk4 : k = 4
  · subst hk4
    have hz_mem : (nonConvexBarrelMap q) 2 ∈ Set.Icc (-3 / 4 : ℝ) (-7 / 10) := by
      rw [hz_proj]
      simp only [show (4 : Fin 5).castSucc = 4 from rfl,
        show (4 : Fin 5).succ = 5 from rfl, nonConvexKnotsZ_def]
      norm_num
      exact ⟨by linarith, by linarith⟩
    have hcone : ‖projXY (nonConvexBarrelMap q)‖ = 4 * (-7 / 10 - (nonConvexBarrelMap q) 2) := by
      rw [hnorm_proj, hz_proj]
      simp only [show (4 : Fin 5).castSucc = 4 from rfl,
        show (4 : Fin 5).succ = 5 from rfl, nonConvexKnotsRho_def, nonConvexKnotsZ_def]
      norm_num
      ring
    have hrho_le : ‖projXY (nonConvexBarrelMap q)‖ ≤ 1 / 5 := by
      rw [hcone]
      linarith [hz_mem.1]
    have hmem : nonConvexBarrelMap q ∈ nonConvexBarrel := by
      rw [nonConvexBarrel_def, convexBarrel_def, openDimpleCone_def]
      refine ⟨⟨hz_mem.1, by linarith [hz_mem.2],
          hrho_le.trans (barrelRadius_ge_fifth_of_mem hz_mem.1 hz_mem.2)⟩, ?_⟩
      intro ⟨_, hdr⟩
      linarith [hcone]
    exact ⟨hmem, Or.inr (Or.inr ⟨hz_mem.2, hcone⟩)⟩
  · obtain ⟨hcb, hrad, hnc⟩ := radialRevMap_lateral_segment_mem
      ⟨by simp [nonConvexKnotsRho_def], by simp [nonConvexKnotsRho_def],
        by simp [nonConvexKnotsRho_def], by simp [nonConvexKnotsRho_def],
        by simp [nonConvexKnotsRho_def]⟩
      ⟨by simp [nonConvexKnotsZ_def], by simp [nonConvexKnotsZ_def],
        by simp [nonConvexKnotsZ_def], by simp [nonConvexKnotsZ_def],
        by simp [nonConvexKnotsZ_def]⟩
      hk4 ht0 ht1 hnorm_proj hz_proj
    exact ⟨(nonConvexBarrel_def ▸ ⟨hcb, hnc⟩), Or.inr (Or.inl hrad)⟩

/-- `nonConvexBarrelMap` realizes a $1$-Lipschitz wrapping of `nonConvexBarrel` by `diskPi`. -/
theorem wrapsWith_diskPi_nonConvexBarrel :
    WrapsWith diskPi nonConvexBarrel nonConvexBarrelMap := by
  refine WrapsWith.of_frontier_subset lipschitzOnWith_nonConvexBarrelMap ?_
  rw [image_nonConvexBarrelMap_diskPi]

/-- `diskPi` wraps `nonConvexBarrel`. -/
theorem wraps_diskPi_nonConvexBarrel : Wraps diskPi nonConvexBarrel :=
  (wraps_def diskPi nonConvexBarrel).mpr ⟨nonConvexBarrelMap, wrapsWith_diskPi_nonConvexBarrel⟩

/-- `nonConvexBarrelMap` collapses `frontier diskPi` to `(0, 0, -7/10)`, hence is pointwise
boundary glued. -/
theorem isPointwiseBoundaryGlued_nonConvexBarrelMap :
    IsPointwiseBoundaryGlued diskPi nonConvexBarrelMap := by
  rw [show nonConvexBarrelMap =
      radialRevMap (plCoord nonConvexKnotsR nonConvexKnotsRho)
        (plCoord nonConvexKnotsR nonConvexKnotsZ) from funext nonConvexBarrelMap_def]
  refine isPointwiseBoundaryGlued_radialRevMap_diskPi ?_
  have hlast : nonConvexKnotsR (Fin.last 5) ≤ Real.pi := by
    simpa [Fin.last] using nonConvexKnotsR_five_lt_pi.le
  rw [plCoord_eq_const_of_ge strictMono_nonConvexKnotsR hlast]
  simp [nonConvexKnotsRho_def]

/-- `nonConvexBarrelMap` realizes a boundary-glued $1$-Lipschitz wrapping of `nonConvexBarrel` by
`diskPi`. -/
theorem boundaryGluedWrapsWith_diskPi_nonConvexBarrel :
    BoundaryGluedWrapsWith diskPi nonConvexBarrel nonConvexBarrelMap :=
  BoundaryGluedWrapsWith.of_pointwise wrapsWith_diskPi_nonConvexBarrel
    isPointwiseBoundaryGlued_nonConvexBarrelMap

/-- `diskPi` boundary-glued wraps `nonConvexBarrel`. -/
theorem boundaryGluedWraps_diskPi_nonConvexBarrel : BoundaryGluedWraps diskPi nonConvexBarrel :=
  (boundaryGluedWraps_def diskPi nonConvexBarrel).mpr
    ⟨nonConvexBarrelMap, boundaryGluedWrapsWith_diskPi_nonConvexBarrel⟩

/-! ### 4. Section 4 Question 1 and Statement Discrepancy -/

/-- The closed disk `diskPi` wraps a non-convex compact connected solid of volume strictly greater
than `unitBall3`. -/
def DiskPiWrapsLargerNonConvex : Prop :=
  ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
    IsSolid B ∧ ¬ Convex ℝ B ∧ Wraps diskPi B ∧ volume.real unitBall3 < volume.real B

/-- Definitional unfolding of `Papers.arxiv_2604_02925.DiskPiWrapsLargerNonConvex`. -/
theorem diskPiWrapsLargerNonConvex_def :
    DiskPiWrapsLargerNonConvex ↔
      ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
        IsSolid B ∧ ¬ Convex ℝ B ∧ Wraps diskPi B ∧ volume.real unitBall3 < volume.real B :=
  Iff.rfl

/-- The closed disk `diskPi` wraps a non-convex compact connected solid of volume strictly greater
than `unitBall3` via a map with pointwise boundary gluing and image equal to the solid's
frontier. -/
def DiskPiBoundaryGluedWrapsLargerNonConvex : Prop :=
  ∃ (B : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
    IsSolid B ∧ ¬ Convex ℝ B ∧ WrapsWith diskPi B f ∧
      IsPointwiseBoundaryGlued diskPi f ∧ f '' diskPi = frontier B ∧
      volume.real unitBall3 < volume.real B

/-- Definitional unfolding of `Papers.arxiv_2604_02925.DiskPiBoundaryGluedWrapsLargerNonConvex`. -/
theorem diskPiBoundaryGluedWrapsLargerNonConvex_def :
    DiskPiBoundaryGluedWrapsLargerNonConvex ↔
      ∃ (B : Set (EuclideanSpace ℝ (Fin 3)))
        (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
        IsSolid B ∧ ¬ Convex ℝ B ∧ WrapsWith diskPi B f ∧
          IsPointwiseBoundaryGlued diskPi f ∧ f '' diskPi = frontier B ∧
          volume.real unitBall3 < volume.real B :=
  Iff.rfl

/-- Affirmative witness for `DiskPiWrapsLargerNonConvex` given by `nonConvexBarrel`. -/
theorem diskPiWrapsLargerNonConvex_true : DiskPiWrapsLargerNonConvex := by
  rw [diskPiWrapsLargerNonConvex_def, volume_real_unitBall3]
  exact ⟨nonConvexBarrel, isSolid_nonConvexBarrel, not_convex_nonConvexBarrel,
    wraps_diskPi_nonConvexBarrel, volume_real_nonConvexBarrel_gt⟩

/-- Affirmative witness for `DiskPiBoundaryGluedWrapsLargerNonConvex` given by `nonConvexBarrel`
and `nonConvexBarrelMap`. -/
theorem diskPiBoundaryGluedWrapsLargerNonConvex_true : DiskPiBoundaryGluedWrapsLargerNonConvex := by
  rw [diskPiBoundaryGluedWrapsLargerNonConvex_def, volume_real_unitBall3]
  exact ⟨nonConvexBarrel, nonConvexBarrelMap, isSolid_nonConvexBarrel, not_convex_nonConvexBarrel,
    wrapsWith_diskPi_nonConvexBarrel, isPointwiseBoundaryGlued_nonConvexBarrelMap,
    image_nonConvexBarrelMap_diskPi, volume_real_nonConvexBarrel_gt⟩

/-- `convexBarrel` is a convex compact connected solid wrapped by `diskPi` whose volume strictly
exceeds `unitBall3`. -/
theorem exists_convex_wrappedBy_diskPi_volume_gt_unitBall :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B ∧ Convex ℝ B ∧ Wraps diskPi B ∧ volume.real unitBall3 < volume.real B := by
  rw [volume_real_unitBall3]
  exact ⟨convexBarrel, isSolid_convexBarrel, convex_convexBarrel, wraps_diskPi_convexBarrel,
    volume_real_convexBarrel_gt⟩

/-- The non-convex witness `nonConvexBarrel` is strictly beaten in volume by the wrappable convex
solid `convexBarrel`, showing that surpassing `unitBall3` does not surpass all wrappable convex
solids. -/
theorem questionOne_witness_not_max_among_convex :
    ∃ Bnc Bc : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid Bnc ∧ ¬ Convex ℝ Bnc ∧ Wraps diskPi Bnc ∧
      IsSolid Bc ∧ Convex ℝ Bc ∧ Wraps diskPi Bc ∧
      volume.real unitBall3 < volume.real Bnc ∧ volume.real Bnc < volume.real Bc := by
  rw [volume_real_unitBall3]
  exact ⟨nonConvexBarrel, convexBarrel, isSolid_nonConvexBarrel, not_convex_nonConvexBarrel,
    wraps_diskPi_nonConvexBarrel, isSolid_convexBarrel, convex_convexBarrel,
    wraps_diskPi_convexBarrel, volume_real_nonConvexBarrel_gt,
    volume_real_nonConvexBarrel_lt_convexBarrel⟩

/-- Specialization of the existential main conjecture for `diskPi` at `unitBall3`. -/
theorem mainConjectureFor_diskPi_at_unitBall :
    ∃ B' : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B' ∧ ¬ Convex ℝ B' ∧ Wraps diskPi B' ∧ volume.real unitBall3 < volume.real B' :=
  diskPiWrapsLargerNonConvex_def.mp diskPiWrapsLargerNonConvex_true

/-- A single wrappable solid of volume strictly greater than `maxWrappableConvexVolume D` is
sufficient to establish `MainConjectureFor D`. -/
theorem mainConjectureFor_of_beats_convexSup
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D)
    (h : ∃ B' : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B' ∧ Wraps D B' ∧ maxWrappableConvexVolume D < volume.real B') :
    MainConjectureFor D := by
  obtain ⟨B', hB', hw', hlt⟩ := h
  rw [mainConjectureFor_def]
  rintro ⟨B, hB, hconv, hw, heq⟩
  have hbdd : BddAbove {v : ℝ | ∃ B₀ : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B₀ ∧ Convex ℝ B₀ ∧ Wraps D B₀ ∧ volume.real B₀ = v} := by
    refine (Wraps.bddAbove_volume hD).mono ?_
    rintro v ⟨B₀, hB₀, _, hw₀, rfl⟩
    exact ⟨B₀, hB₀, hw₀, rfl⟩
  have hle_conv : volume.real B ≤ maxWrappableConvexVolume D := by
    rw [maxWrappableConvexVolume_def]
    exact le_csSup hbdd ⟨B, hB, hconv, hw, rfl⟩
  have hle_tot : volume.real B' ≤ maxWrappableVolume D :=
    Wraps.volume_real_le_maxWrappableVolume hD hB' hw'
  linarith

/-- `convexBarrel` is a convex compact connected solid boundary-glued wrapped by `diskPi` whose
volume strictly exceeds `unitBall3`. -/
theorem exists_convex_boundaryGluedWrappedBy_diskPi_volume_gt_unitBall :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B ∧ Convex ℝ B ∧ BoundaryGluedWraps diskPi B ∧
        volume.real unitBall3 < volume.real B := by
  rw [volume_real_unitBall3]
  exact ⟨convexBarrel, isSolid_convexBarrel, convex_convexBarrel,
    boundaryGluedWraps_diskPi_convexBarrel, volume_real_convexBarrel_gt⟩

/-- Even under Karasev's boundary-gluing condition, the non-convex witness `nonConvexBarrel` is
strictly beaten in volume by the boundary-glued wrappable convex solid `convexBarrel`. -/
theorem questionOne_boundaryGlued_witness_not_max_among_convex :
    ∃ Bnc Bc : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid Bnc ∧ ¬ Convex ℝ Bnc ∧ BoundaryGluedWraps diskPi Bnc ∧
      IsSolid Bc ∧ Convex ℝ Bc ∧ BoundaryGluedWraps diskPi Bc ∧
      volume.real unitBall3 < volume.real Bnc ∧ volume.real Bnc < volume.real Bc := by
  rw [volume_real_unitBall3]
  exact ⟨nonConvexBarrel, convexBarrel, isSolid_nonConvexBarrel, not_convex_nonConvexBarrel,
    boundaryGluedWraps_diskPi_nonConvexBarrel, isSolid_convexBarrel, convex_convexBarrel,
    boundaryGluedWraps_diskPi_convexBarrel, volume_real_nonConvexBarrel_gt,
    volume_real_nonConvexBarrel_lt_convexBarrel⟩

/-- Specialization of the boundary-glued existential main conjecture for `diskPi` at
`unitBall3`. -/
theorem boundaryGluedMainConjectureFor_diskPi_at_unitBall :
    ∃ B' : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B' ∧ ¬ Convex ℝ B' ∧ BoundaryGluedWraps diskPi B' ∧
        volume.real unitBall3 < volume.real B' := by
  rw [volume_real_unitBall3]
  exact ⟨nonConvexBarrel, isSolid_nonConvexBarrel, not_convex_nonConvexBarrel,
    boundaryGluedWraps_diskPi_nonConvexBarrel, volume_real_nonConvexBarrel_gt⟩

/-- A single boundary-glued wrappable solid of volume strictly greater than
`maxBoundaryGluedWrappableConvexVolume D` is sufficient to establish
`BoundaryGluedMainConjectureFor D`. -/
theorem boundaryGluedMainConjectureFor_of_beats_convexSup
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D)
    (h : ∃ B' : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B' ∧ BoundaryGluedWraps D B' ∧
        maxBoundaryGluedWrappableConvexVolume D < volume.real B') :
    BoundaryGluedMainConjectureFor D := by
  obtain ⟨B', hB', hw', hlt⟩ := h
  rw [boundaryGluedMainConjectureFor_def]
  rintro ⟨B, hB, hconv, hw, heq⟩
  have hbdd : BddAbove {v : ℝ | ∃ B₀ : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B₀ ∧ Convex ℝ B₀ ∧ BoundaryGluedWraps D B₀ ∧ volume.real B₀ = v} := by
    refine (BoundaryGluedWraps.bddAbove_volume hD).mono ?_
    rintro v ⟨B₀, hB₀, _, hw₀, rfl⟩
    exact ⟨B₀, hB₀, hw₀, rfl⟩
  have hle_conv : volume.real B ≤ maxBoundaryGluedWrappableConvexVolume D := by
    rw [maxBoundaryGluedWrappableConvexVolume_def]
    exact le_csSup hbdd ⟨B, hB, hconv, hw, rfl⟩
  have hle_tot : volume.real B' ≤ maxBoundaryGluedWrappableVolume D :=
    BoundaryGluedWraps.volume_real_le_maxVolume hD hB' hw'
  linarith

end Papers.arxiv_2604_02925
