module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Russell Luke, Titus Pinta, Qinyu Yan,
   "First-Order Analysis of Optimization in Uniformly Convex Metric Spaces: Directional
   Subderivatives and Basic Descent", arXiv:2607.20677 (v1), https://arxiv.org/abs/2607.20677.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20677.SteepestDescent
public import Papers.arxiv_2607_20677.LinearConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Uniform Steepest Descent, Lemma 4.5, Theorem 4.6, and Theorem 1.3

Section 4.1 (`Proposition 4.4`), Theorem 1.3, and the relative-error Section 4.2 results (`Lemma
4.5`, `Theorem 4.6`) of
`arXiv:2607.20677v1` (*First-Order Analysis of Optimization in Uniformly Convex Metric Spaces:
Directional Subderivatives and Basic Descent* by D. Russell Luke, Titus Pinta, and Qinyu Yan),
formalized under standard Lean axioms inside `namespace Papers.arxiv_2607_20677`.

(Absolute-error Section 4.2 results `Theorem 4.7` and `Remark 4.8` live in
`Papers/arxiv_2607_20677/AbsoluteSteepestDescent.lean`, and the counterexamples / joint witness for
Section 4 live in `Papers/arxiv_2607_20677/SteepestDescentCounterexamples.lean`.)

## Main declarations

- **Sublevel-set regularity & step infrastructure**: `nhds_mem_of_closedBall_subset_gi`,
  `descentSetOn_eq_smoothDescentSetOn_of_closedBall_gi`, `dirDeriv_eq_normDirDeriv_mul_dist_of_ne`,
  `lowerLevelSet_bddBelow_of_closedBall_gi`, `admissibleStepInterval_step_bounds`.
- **Proposition 4.4 & Lemma 4.5**: `prop44_uniform_steepness_bound`,
  `lemma45_rel_approx_steepest_step`, `prop44_steepest_descent_step`.
- **Theorem 4.6 & Theorem 1.3**: `theorem46_almost_steepest_relative`,
  `theorem46_almost_steepest_relative_active`, `theorem46_rel_approx_steepest_step`,
  `theorem46_almost_steepest_relative_next_nonempty`,
  `theorem46_exists_almost_steepest_relative_sequence_of_policy`,
  `theorem46_exists_almost_steepest_relative_sequence`,
  `theorem13_steepest_descent_sufficient_decrease`,
  `theorem13_exists_steepest_descent_sequence`.

## Source correspondence

In `LukPinYan_arxiv.tex` (`arXiv:2607.20677v1`):
- Proposition 4.4 (Eq. (40), lines 917–953):
  `prop44_uniform_steepness_bound`, `prop44_steepest_descent_step`.
- Theorem 1.3 (Eq. (8) and Eq. (10), lines 251–266 & 954):
  `theorem13_steepest_descent_sufficient_decrease`, `theorem13_exists_steepest_descent_sequence`.
- Lemma 4.5 (lines 964–1006): `lemma45_rel_approx_steepest_step`.
- Theorem 4.6 (lines 1008–1046):
  `theorem46_almost_steepest_relative`, `theorem46_almost_steepest_relative_active`,
  `theorem46_rel_approx_steepest_step`, `theorem46_almost_steepest_relative_next_nonempty`,
  `theorem46_exists_almost_steepest_relative_sequence_of_policy`,
  `theorem46_exists_almost_steepest_relative_sequence`.

## Formalization notes

Refinements verified in `Papers/arxiv_2607_20677/SteepestDescentCounterexamples.lean` and logged
under `## Formalization Notes` in `Papers/arxiv_2607_20677/README.md`: Proposition 4.4 requires a
uniform radius `ρ > 0`, Theorem 1.3 applies to active steps where
`descentSetOn U (ofRealFn f) (x k)` is nonempty, and Theorem 4.6 allows `r ≤ r_k ≤ 1` (including
`r_k = 1`).
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology ENNReal

/-! ### 1. Compact Sublevel Bounds and Admissible Step Infrastructure -/

section SharedHelpers

/-- If `closedBall x ρ ⊆ geodesicInterior U` with `ρ > 0`, then `U` is a neighborhood of `x`. -/
theorem nhds_mem_of_closedBall_subset_gi {G : Type*} [MetricSpace G]
    [IsUniquelyGeodesicSpace G] {U : Set G} {x : G} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : closedBall x ρ ⊆ geodesicInterior U) : U ∈ 𝓝 x :=
  mem_of_superset (ball_mem_nhds x hρ)
    (ball_subset_closedBall.trans (hball.trans (geodesicInterior_subset U)))

/-- Under `HasLocalUniformLipschitzGradOn U L f` and `closedBall x ρ ⊆ geodesicInterior U`,
`descentSetOn U (ofRealFn f) x` coincides with `smoothDescentSetOn U f x`. -/
theorem descentSetOn_eq_smoothDescentSetOn_of_closedBall_gi
    {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {L ρ : ℝ} {f : G → ℝ} {x : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hρ : 0 < ρ)
    (hball : closedBall x ρ ⊆ geodesicInterior U) :
    descentSetOn U (ofRealFn f) x = smoothDescentSetOn U f x :=
  hf.descentSetOn_eq_smoothDescentSetOn (p := p) (c := c)
    (nhds_mem_of_closedBall_subset_gi hρ hball)

/-- Relation `dirDeriv (ofRealFn f) x γ = normDirDeriv (ofRealFn f) x γ * dist x y` for
`y ≠ x`. -/
theorem dirDeriv_eq_normDirDeriv_mul_dist_of_ne {G : Type*} [MetricSpace G]
    [IsUniquelyGeodesicSpace G] (f : G → ℝ) {x y : G} (hyx : y ≠ x) :
    dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) =
      normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) * dist x y := by
  rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
    CenteredGeodesic.endpoint_ofEndpoint, div_mul_cancel₀ _ (dist_ne_zero.2 hyx.symm)]

private lemma lowerLevelSet_compact_and_cover_bounds
    {G : Type*} [MetricSpace G] [ProperSpace G] [IsUniquelyGeodesicSpace G]
    {U : Set G} {L ρ : ℝ} {f : G → ℝ} (x0 : G)
    (hf : HasLocalUniformLipschitzGradOn U L f) (hle : IsLevelBounded (ofRealFn f))
    (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U) :
    ∃ t : Finset G, t.Nonempty ∧ (∀ w ∈ t, w ∈ lowerLevelSet (ofRealFn f) (f x0)) ∧
      (∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), ∃ w ∈ t, x ∈ ball w (ρ / 2)) ∧
      ∃ m M : ℝ, (∀ z ∈ ⋃ w ∈ t, closedBall w ρ, m ≤ f z ∧ f z ≤ M) ∧
        ∀ z ∈ lowerLevelSet (ofRealFn f) (f x0), m ≤ f z ∧ f z ≤ M := by
  let V := lowerLevelSet (ofRealFn f) (f x0)
  have hV_sub_U : V ⊆ U := fun x hx ↦
    geodesicInterior_subset U (hball x hx (mem_closedBall_self hρ.le))
  have hf_cont : ContinuousOn f U :=
    (isGeodesicallyC1On_iff.1 (hasLocalUniformLipschitzGradOn_iff.1 hf).2.1).1
  have hV_closed : IsClosed V := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    obtain ⟨w, hwV, hzw⟩ := Metric.mem_closure_iff.1 hz ρ hρ
    have hzU : z ∈ U :=
      geodesicInterior_subset U (hball w hwV (by rw [mem_closedBall]; exact hzw.le))
    have htend : Tendsto f (𝓝[V] z) (𝓝 (f z)) :=
      ((hf_cont z hzU).tendsto).mono_left (nhdsWithin_mono z hV_sub_U)
    have hne : (𝓝[V] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
    have hle_ev : ∀ᶠ y in 𝓝[V] z, f y ≤ f x0 :=
      eventually_nhdsWithin_of_forall fun y hy ↦ by
        simpa only [V, lowerLevelSet_ofRealFn, mem_ofPred_eq] using hy
    simpa only [V, lowerLevelSet_ofRealFn, mem_ofPred_eq] using le_of_tendsto htend hle_ev
  have hV_comp : IsCompact V :=
    isCompact_of_isClosed_isBounded hV_closed ((isLevelBounded_iff.1 hle) (f x0))
  obtain ⟨s, hsV, hs_fin, hcov⟩ := hV_comp.elim_finite_subcover_image
    (fun w _ ↦ isOpen_ball) (fun x hx ↦ mem_biUnion hx (mem_ball_self (half_pos hρ)))
  let t : Finset G := hs_fin.toFinset
  have htV : ∀ w ∈ t, w ∈ V := fun w hw ↦ hsV (hs_fin.mem_toFinset.1 hw)
  have hcov_t : ∀ x ∈ V, ∃ w ∈ t, x ∈ ball w (ρ / 2) := fun x hx ↦ by
    obtain ⟨w, hws, hxw⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨w, hs_fin.mem_toFinset.2 hws, hxw⟩
  have hx0_mem : x0 ∈ V := by simp [V]
  have ht_ne : t.Nonempty := by
    obtain ⟨w, hwt, _⟩ := hcov_t x0 hx0_mem
    exact ⟨w, hwt⟩
  let K : Set G := ⋃ w ∈ t, closedBall w ρ
  have hK_comp : IsCompact K := t.isCompact_biUnion fun w _ ↦ isCompact_closedBall w ρ
  have hK_sub : K ⊆ U := by
    intro z hz
    obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.1 hz
    exact geodesicInterior_subset U (hball w (htV w hwt) hzw)
  have hK_ne : K.Nonempty := by
    obtain ⟨w, hwt⟩ := ht_ne
    exact ⟨w, mem_biUnion hwt (mem_closedBall_self hρ.le)⟩
  obtain ⟨zMax, _, hzMax⟩ := hK_comp.exists_isMaxOn hK_ne (hf_cont.mono hK_sub)
  obtain ⟨zMin, _, hzMin⟩ := hK_comp.exists_isMinOn hK_ne (hf_cont.mono hK_sub)
  refine ⟨t, ht_ne, htV, hcov_t, f zMin, f zMax, fun z hz ↦ ⟨hzMin hz, hzMax hz⟩, fun z hz ↦ ?_⟩
  obtain ⟨w, hwt, hzw⟩ := hcov_t z hz
  have hzK : z ∈ K := mem_biUnion hwt (ball_subset_closedBall
    ((mem_ball.1 hzw).trans_le (half_le_self hρ.le)))
  exact ⟨hzMin hzK, hzMax hzK⟩

/-- Under level-boundedness and `closedBall x ρ ⊆ geodesicInterior U` on
`lowerLevelSet (ofRealFn f) (f x0)`, `f` is bounded below on `lowerLevelSet (ofRealFn f) (f x0)`.
-/
theorem lowerLevelSet_bddBelow_of_closedBall_gi
    {G : Type*} [MetricSpace G] [ProperSpace G] [IsUniquelyGeodesicSpace G]
    {U : Set G} {L ρ : ℝ} {f : G → ℝ} (x0 : G)
    (hf : HasLocalUniformLipschitzGradOn U L f) (hle : IsLevelBounded (ofRealFn f))
    (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U) :
    ∃ m : ℝ, ∀ z ∈ lowerLevelSet (ofRealFn f) (f x0), m ≤ f z := by
  obtain ⟨_, _, _, _, m, _, _, hV⟩ := lowerLevelSet_compact_and_cover_bounds x0 hf hle hρ hball
  exact ⟨m, fun z hz ↦ (hV z hz).1⟩

/-- Given `lam ∈ admissibleStepInterval p L δ f x y` at `x ∈ lowerLevelSet (ofRealFn f) (f x0)`
with `0 < steepnessReal f x`, `xPlus := uniqueGeodesic x y lam` satisfies sufficient decrease,
strict decrease, invariance in `lowerLevelSet (ofRealFn f) (f x0)`, and the iterate step bound. -/
theorem admissibleStepInterval_step_bounds
    {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {U : Set G} {p L δ : ℝ} {f : G → ℝ} {x0 x y : G} {lam : ℝ}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hxU : x ∈ U)
    (hxV : x ∈ lowerLevelSet (ofRealFn f) (f x0)) (hy : y ∈ smoothDescentSetOn U f x)
    (hδ : 0 < δ) (hs_pos : 0 < steepnessReal f x)
    (hlam : lam ∈ admissibleStepInterval p L δ f x y) :
    f (uniqueGeodesic x y lam) - f x ≤ -(1 / δ) * steepnessReal f x ^ (2 / (p - 1)) ∧
      f (uniqueGeodesic x y lam) < f x ∧
      uniqueGeodesic x y lam ∈ lowerLevelSet (ofRealFn f) (f x0) ∧
      dist x (uniqueGeodesic x y lam) ≤
        (1 / Real.sqrt δ) * steepnessReal f x ^ (1 / (p - 1)) := by
  rw [mem_admissibleStepInterval_iff] at hlam
  obtain ⟨hlam_ioc, hlam_feas⟩ := hlam
  obtain ⟨hdec, hstep⟩ := prop41_sufficient_descent_of_mem_feasibleStepInterval hf hxU hy hδ
    (mem_feasibleStepInterval_iff.2 hlam_feas) hlam_ioc
  have hrpow_pos : 0 < steepnessReal f x ^ (2 / (p - 1)) := Real.rpow_pos_of_pos hs_pos _
  have hlt : f (uniqueGeodesic x y lam) < f x := by
    have hneg : -(1 / δ) * steepnessReal f x ^ (2 / (p - 1)) < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_iff_pos.2 (div_pos one_pos hδ)) hrpow_pos
    linarith
  have hxPlus_V : uniqueGeodesic x y lam ∈ lowerLevelSet (ofRealFn f) (f x0) := by
    simp only [lowerLevelSet_ofRealFn, mem_ofPred_eq] at hxV ⊢
    exact hlt.le.trans hxV
  exact ⟨hdec, hlt, hxPlus_V, hstep⟩

private lemma ofReal_dist_le_steepness_mul {G : Type*} [MetricSpace G]
    [IsUniquelyGeodesicSpace G] {p δ : ℝ} (hp1 : 1 < p) {f : G → ℝ}
    {x z : G} (hfin : steepness f x ≠ ⊤)
    (hle : dist x z ≤ (1 / Real.sqrt δ) * steepnessReal f x ^ (1 / (p - 1))) :
    ENNReal.ofReal (dist z x) ≤
      ENNReal.ofReal (1 / Real.sqrt δ) * steepness f x ^ (1 / (p - 1)) := by
  rw [dist_comm]
  have hq : 0 ≤ 1 / (p - 1) := (div_pos one_pos (sub_pos.2 hp1)).le
  have hsteep_eq : steepness f x ^ (1 / (p - 1)) =
      ENNReal.ofReal (steepnessReal f x ^ (1 / (p - 1))) := by
    rw [steepnessReal_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq,
      ENNReal.ofReal_toReal hfin]
  rw [hsteep_eq, ← ENNReal.ofReal_mul (div_nonneg one_pos.le (Real.sqrt_nonneg δ))]
  exact ENNReal.ofReal_le_ofReal hle

private lemma exists_delta_for_rel_approx {p L ρ Dbar r : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hL : 0 < L) (hρ : 0 < ρ) (hr0 : 0 < r) :
    ∃ δ_r > (0 : ℝ), ∀ δ ≥ δ_r, ∀ s ∈ Icc (0 : ℝ) Dbar,
      ((2 + L) / (2 * Real.sqrt δ)) * s ^ (1 / (p - 1)) ≤ r * s ∧
      ((2 + L) / (2 * r * ρ * δ)) * s ^ (2 / (p - 1) - 1) ≤ 1 := by
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  let D1 : ℝ := max Dbar 1
  have hD1_ge : 1 ≤ D1 := le_max_right Dbar 1
  have hD1_pos : 0 < D1 := zero_lt_one.trans_le hD1_ge
  let q1 : ℝ := 1 / (p - 1) - 1
  let q2 : ℝ := 2 / (p - 1) - 1
  have hq1 : 0 ≤ q1 := by
    dsimp only [q1]; rw [sub_nonneg, one_le_div hp_sub]; linarith
  have hq2 : 0 < q2 := by
    dsimp only [q2]; rw [sub_pos, lt_div_iff₀ hp_sub]; linarith
  let A : ℝ := (2 + L) * D1 ^ q1 / (2 * r)
  let B : ℝ := ((2 + L) / (2 * r * ρ)) * D1 ^ q2
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  refine ⟨max (A ^ 2) B, lt_max_of_lt_left (sq_pos_of_pos hA), fun δ hδ s hs ↦ ?_⟩
  have hδA : A ^ 2 ≤ δ := (le_max_left _ _).trans hδ
  have hδB : B ≤ δ := (le_max_right _ _).trans hδ
  have hδ_pos : 0 < δ := hB.trans_le hδB
  have hsD1 : s ≤ D1 := hs.2.trans (le_max_left Dbar 1)
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have h1p : (1 / (p - 1) : ℝ) ≠ 0 := (div_pos one_pos hp_sub).ne'
      rw [Real.zero_rpow h1p, mul_zero, mul_zero]
    · have hsqrt : A ≤ Real.sqrt δ := by
        rw [← Real.sqrt_sq hA.le]
        exact Real.sqrt_le_sqrt hδA
      have h_coeff : (2 + L) / (2 * Real.sqrt δ) ≤ r / D1 ^ q1 := by
        have h1 : (2 + L) * D1 ^ q1 ≤ 2 * r * Real.sqrt δ := by
          have := mul_le_mul_of_nonneg_left hsqrt (by positivity : (0 : ℝ) ≤ 2 * r)
          refine this.trans_eq' ?_
          dsimp only [A]
          field_simp [hr0.ne']
        rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hD1_pos _)]
        linarith
      have h_pow : s ^ q1 ≤ D1 ^ q1 := Real.rpow_le_rpow hs.1 hsD1 hq1
      have hs_split : s ^ (1 / (p - 1)) = s ^ q1 * s := by
        dsimp only [q1]
        rw [Real.rpow_sub hs_pos, Real.rpow_one, div_mul_cancel₀ _ hs_pos.ne']
      rw [hs_split]
      calc ((2 + L) / (2 * Real.sqrt δ)) * (s ^ q1 * s)
          ≤ (r / D1 ^ q1) * (D1 ^ q1 * s) :=
            mul_le_mul h_coeff (mul_le_mul_of_nonneg_right h_pow hs.1)
              (mul_nonneg (Real.rpow_nonneg hs.1 _) hs.1) (by positivity)
        _ = r * s := by
            have hD1q : D1 ^ q1 ≠ 0 := (Real.rpow_pos_of_pos hD1_pos _).ne'
            field_simp [hD1q]
  · have h_pow2 : s ^ q2 ≤ D1 ^ q2 := Real.rpow_le_rpow hs.1 hsD1 hq2.le
    calc ((2 + L) / (2 * r * ρ * δ)) * s ^ q2
        ≤ ((2 + L) / (2 * r * ρ * δ)) * D1 ^ q2 :=
          mul_le_mul_of_nonneg_left h_pow2 (by positivity)
      _ = B / δ := by dsimp only [B]; ring
      _ ≤ 1 := (div_le_one hδ_pos).2 hδB

private lemma rel_approx_step_of_bounds
    {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {L ρ δ r r' : ℝ} {f : G → ℝ} {x0 x y : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hball : closedBall x ρ ⊆ geodesicInterior U) (hxV : x ∈ lowerLevelSet (ofRealFn f) (f x0))
    (hy : y ∈ smoothDescentSetOn U f x) (hr_le : r ≤ r') (hr0 : 0 < r)
    (hdist : dist x y = ρ)
    (hnorm : normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) =
      -r' * steepnessReal f x)
    (hb1 : ((2 + L) / (2 * Real.sqrt δ)) * steepnessReal f x ^ (1 / (p - 1)) ≤
      r * steepnessReal f x)
    (hb2 : ((2 + L) / (2 * r * ρ * δ)) * steepnessReal f x ^ (2 / (p - 1) - 1) ≤ 1) :
    (admissibleStepInterval p L δ f x y).Nonempty ∧
      ∀ lam ∈ admissibleStepInterval p L δ f x y,
        f (uniqueGeodesic x y lam) - f x ≤ -(1 / δ) * steepnessReal f x ^ (2 / (p - 1)) ∧
          f (uniqueGeodesic x y lam) < f x ∧
          uniqueGeodesic x y lam ∈ lowerLevelSet (ofRealFn f) (f x0) ∧
          dist x (uniqueGeodesic x y lam) ≤
            (1 / Real.sqrt δ) * steepnessReal f x ^ (1 / (p - 1)) := by
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1
  obtain ⟨_, hyx, hnorm_neg⟩ := mem_smoothDescentSetOn_iff.1 hy
  have hxU : x ∈ U := geodesicInterior_subset U (hball (mem_closedBall_self hρ.le))
  have hs_pos : 0 < steepnessReal f x := by
    rw [hnorm, neg_mul, neg_lt_zero] at hnorm_neg
    exact pos_of_mul_pos_right hnorm_neg (hr0.trans_le hr_le).le
  have hr'_pos : 0 < r' := hr0.trans_le hr_le
  have hle_beta : stepAlpha p L δ f x y ≤ stepBeta p δ f x y := by
    rw [prop41_stepAlpha_le_stepBeta_iff hy hδ, hnorm]
    have hmul : r * steepnessReal f x ≤ r' * steepnessReal f x :=
      mul_le_mul_of_nonneg_right hr_le hs_pos.le
    linarith
  have halpha_pos : 0 < stepAlpha p L δ f x y :=
    (prop41_stepAlpha_pos_of_steepness_pos hL hδ hy hs_pos).1
  have halpha_le_one : stepAlpha p L δ f x y ≤ 1 := by
    rw [stepAlpha_def, dirDeriv_eq_normDirDeriv_mul_dist_of_ne f hyx, hnorm, hdist]
    have hpow_div : steepnessReal f x ^ (2 / (p - 1)) / steepnessReal f x =
        steepnessReal f x ^ (2 / (p - 1) - 1) := by
      rw [Real.rpow_sub hs_pos, Real.rpow_one]
    have hEq : -((2 + L) / (2 * δ)) *
        (steepnessReal f x ^ (2 / (p - 1)) / (-r' * steepnessReal f x * ρ)) =
        ((2 + L) / (2 * r' * ρ * δ)) * steepnessReal f x ^ (2 / (p - 1) - 1) := by
      rw [← hpow_div]
      field_simp [hδ.ne', hr'_pos.ne', hρ.ne', hs_pos.ne']
    rw [hEq]
    have hmono : (2 + L) / (2 * r' * ρ * δ) ≤ (2 + L) / (2 * r * ρ * δ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le
          zero_le_two) hρ.le) hδ.le)
    exact (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg hs_pos.le _)).trans hb2
  have hne : (admissibleStepInterval p L δ f x y).Nonempty :=
    ⟨stepAlpha p L δ f x y, mem_admissibleStepInterval_iff.2
      ⟨⟨halpha_pos, halpha_le_one⟩, le_rfl, hle_beta⟩⟩
  exact ⟨hne, fun _ hlam ↦ admissibleStepInterval_step_bounds hf hxU hxV hy hδ hs_pos hlam⟩

private lemma steepnessReal_eq_zero_of_descentSetOn_empty
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ : ℝ} {f : G → ℝ} {x : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hρ : 0 < ρ)
    (hball : closedBall x ρ ⊆ geodesicInterior U)
    (hemp : descentSetOn U (ofRealFn f) x = ∅) :
    steepnessReal f x = 0 := by
  by_contra hs_ne
  have hs_pos : 0 < steepnessReal f x :=
    lt_of_le_of_ne (steepnessReal_nonneg _ _) (Ne.symm hs_ne)
  have : Nontrivial G := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    have hempty : CenteredGeodesic.nontrivialSet x = ∅ := by
      ext γ
      simp only [CenteredGeodesic.mem_nontrivialSet_iff, mem_empty_iff_false, iff_false, not_not]
      exact CenteredGeodesic.ext
        (Subsingleton.elim γ.endpoint (CenteredGeodesic.trivial x).endpoint)
    have h0 : steepness f x = 0 := by rw [steepness_def, hempty]; simp
    rw [steepnessReal_def, h0, ENNReal.toReal_zero] at hs_pos
    linarith
  have hsm_ne : (smoothDescentSetOn U f x).Nonempty :=
    (prop43_steepness_pos_iff_smoothDescentSetOn_nonempty (p := p) (c := c) hf hρ hball).2 hs_pos
  rw [← descentSetOn_eq_smoothDescentSetOn_of_closedBall_gi (p := p) (c := c) hf hρ hball, hemp]
    at hsm_ne
  exact hsm_ne.ne_empty rfl

end SharedHelpers

/-! ### 2. Proposition 4.4 and Lemma 4.5 -/

section Prop44AndLemma45

/-- Uniform steepness finiteness and upper bound on the compact initial sublevel set
`V := lowerLevelSet (ofRealFn f) (f x0)` whenever `closedBall x ρ ⊆ geodesicInterior U` for all
`x ∈ V` (Proposition 4.4 proof lines 931–934). -/
theorem prop44_uniform_steepness_bound
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ : ℝ} {f : G → ℝ} (x0 : G)
    (hf : HasLocalUniformLipschitzGradOn U L f) (hle : IsLevelBounded (ofRealFn f))
    (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U) :
    ∃ Dbar ≥ (0 : ℝ), ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0),
      steepness f x ≠ ⊤ ∧ steepnessReal f x ≤ Dbar := by
  by_cases hnt : Nontrivial G
  · obtain ⟨t, ht_ne, htV, hcov, m, M, hK_bounds, _⟩ :=
      lowerLevelSet_compact_and_cover_bounds x0 hf hle hρ hball
    have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1
    obtain ⟨w₀, hw₀⟩ := ht_ne
    have hmM : m ≤ M := by
      have h0 := hK_bounds w₀ (mem_biUnion hw₀ (mem_closedBall_self hρ.le))
      linarith
    let Dbar : ℝ := (M - m) / (ρ / 2) + (L / 2) * (ρ / 2)
    have hDbar : 0 ≤ Dbar := by positivity
    refine ⟨Dbar, hDbar, fun x hxV ↦ ?_⟩
    obtain ⟨w, hwt, hxw⟩ := hcov x hxV
    have hball_half : closedBall x (ρ / 2) ⊆ closedBall w ρ := fun z hz ↦ by
      rw [mem_closedBall] at hz ⊢
      rw [mem_ball] at hxw
      linarith [dist_triangle z x w]
    have hball_K : closedBall x (ρ / 2) ⊆ ⋃ u ∈ t, closedBall u ρ := fun z hz ↦
      mem_biUnion hwt (hball_half hz)
    have hball_gi : closedBall x (ρ / 2) ⊆ geodesicInterior U :=
      hball_half.trans (hball w (htV w hwt))
    obtain ⟨_, _, _, _, _, γMin, _, _, hMin_sph, _, _, hfin, _, hMin_eq, _⟩ :=
      prop43_steepest_descent_existence (p := p) (c := c) hf (half_pos hρ) hball_gi
    refine ⟨hfin, ?_⟩
    set yMin := γMin.endpoint
    have hyMin_dist : dist x yMin = ρ / 2 := by
      rw [mem_sphere, dist_comm] at hMin_sph
      exact hMin_sph
    have hxK : x ∈ ⋃ u ∈ t, closedBall u ρ := hball_K (mem_closedBall_self (half_pos hρ).le)
    have hyK : yMin ∈ ⋃ u ∈ t, closedBall u ρ := hball_K (mem_closedBall.2 (by
      rw [dist_comm]; exact hyMin_dist.le))
    have hxU : x ∈ U := geodesicInterior_subset U (hball_gi (mem_closedBall_self (half_pos hρ).le))
    have hyU : yMin ∈ U := geodesicInterior_subset U (hball_gi (mem_closedBall.2 (by
      rw [dist_comm]; exact hyMin_dist.le)))
    have hbg := hf.basic_growth_bound hxU hyU (right_mem_Icc.2 zero_le_one)
    rw [uniqueGeodesic_one, one_mul, one_pow, mul_one] at hbg
    have hyne : yMin ≠ x := fun h ↦ by rw [h, dist_self] at hyMin_dist; linarith
    have hof : CenteredGeodesic.ofEndpoint x yMin = γMin :=
      CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint x yMin)
    have hdir : dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x yMin) =
        -steepnessReal f x * (ρ / 2) := by
      rw [dirDeriv_eq_normDirDeriv_mul_dist_of_ne f hyne, hof, hMin_eq, hyMin_dist]
    have hfxM : f x ≤ M := (hK_bounds x hxK).2
    have hmy : m ≤ f yMin := (hK_bounds yMin hyK).1
    have hmul : steepnessReal f x * (ρ / 2) ≤ M - m + L / 2 * (ρ / 2) ^ 2 := by
      rw [hdir, hyMin_dist] at hbg
      linarith
    have hdiv := div_le_div_of_nonneg_right hmul (half_pos hρ).le
    rw [mul_div_cancel_right₀ _ (half_pos hρ).ne'] at hdiv
    refine hdiv.trans_eq ?_
    dsimp only [Dbar]
    field_simp [(half_pos hρ).ne']
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨0, le_rfl, fun x _ ↦ ?_⟩
    have hempty : CenteredGeodesic.nontrivialSet x = ∅ := by
      ext γ
      simp only [CenteredGeodesic.mem_nontrivialSet_iff, mem_empty_iff_false, iff_false, not_not]
      exact CenteredGeodesic.ext
        (Subsingleton.elim γ.endpoint (CenteredGeodesic.trivial x).endpoint)
    have hsteep0 : steepness f x = 0 := by rw [steepness_def, hempty]; simp
    refine ⟨by rw [hsteep0]; simp, ?_⟩
    rw [steepnessReal_def, hsteep0]; simp

/-- **Lemma 4.5** (Eq. (43)): relative-accuracy
one-step guarantee at radius `ρ > 0` for any relative approximation factor `r ∈ (0, 1]`. -/
theorem lemma45_rel_approx_steepest_step
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ r : ℝ} {f : G → ℝ} (x0 : G)
    (hp2 : p ≤ 2) (hf : HasLocalUniformLipschitzGradOn U L f)
    (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∃ δ_r > (0 : ℝ), ∀ δ ≥ δ_r, ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0),
      ∀ y ∈ smoothDescentSetOn U f x,
        IsRelApproxSteepestStep f x y r ρ →
          (admissibleStepInterval p L δ f x y).Nonempty ∧
          ∀ lam ∈ admissibleStepInterval p L δ f x y,
            let xPlus := uniqueGeodesic x y lam
            f xPlus - f x ≤ -(1 / δ) * steepnessReal f x ^ (2 / (p - 1)) ∧
              f xPlus < f x ∧
              xPlus ∈ lowerLevelSet (ofRealFn f) (f x0) ∧
              dist x xPlus ≤ (1 / Real.sqrt δ) * steepnessReal f x ^ (1 / (p - 1)) := by
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1
  obtain ⟨Dbar, _, hsteep_bdd⟩ := prop44_uniform_steepness_bound (p := p) (c := c) x0 hf hle hρ
    hball
  obtain ⟨δ_r, hδ_r, hbounds⟩ := exists_delta_for_rel_approx hp1 hp2 hL hρ hr.1
  refine ⟨δ_r, hδ_r, fun δ hδ x hxV y hy hrel ↦ ?_⟩
  obtain ⟨_, hs_le⟩ := hsteep_bdd x hxV
  obtain ⟨hdist, _, hnorm⟩ := isRelApproxSteepestStep_iff.1 hrel
  obtain ⟨hb1, hb2⟩ := hbounds δ hδ (steepnessReal f x) ⟨steepnessReal_nonneg f x, hs_le⟩
  exact rel_approx_step_of_bounds (p := p) (c := c) hf hρ (hδ_r.trans_le hδ) (hball x hxV) hxV hy
    le_rfl hr.1 hdist hnorm hb1 hb2

/-- Repaired uniform **Proposition 4.4**: with a uniform radius `ρ > 0`
satisfying `∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U`, there
exists `δ_ > 0` such that for every `δ ≥ δ_`, `x ∈ lowerLevelSet (ofRealFn f) (f x0)`, and
steepest descent step `y ∈ smoothDescentSetOn U f x` of length `ρ`, `admissibleStepInterval` is
nonempty and every admissible `λ` gives sufficient decrease, iterate step stability, and strict
descent within `lowerLevelSet (ofRealFn f) (f x0)`. -/
theorem prop44_steepest_descent_step
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ : ℝ} {f : G → ℝ} (x0 : G)
    (hp2 : p ≤ 2) (hf : HasLocalUniformLipschitzGradOn U L f)
    (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U) :
    ∃ δ_ > (0 : ℝ), ∀ δ ≥ δ_, ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0),
      ∀ y ∈ smoothDescentSetOn U f x,
        IsSteepestDescentStep f x y ρ →
          (admissibleStepInterval p L δ f x y).Nonempty ∧
          ∀ lam ∈ admissibleStepInterval p L δ f x y,
            let xPlus := uniqueGeodesic x y lam
            f xPlus - f x ≤ -(1 / δ) * steepnessReal f x ^ (2 / (p - 1)) ∧
              f xPlus < f x ∧
              xPlus ∈ lowerLevelSet (ofRealFn f) (f x0) ∧
              dist x xPlus ≤ (1 / Real.sqrt δ) * steepnessReal f x ^ (1 / (p - 1)) := by
  obtain ⟨δ_, hδ_, h45⟩ := lemma45_rel_approx_steepest_step (p := p) (c := c) x0 hp2 hf hle hρ
    hball ⟨zero_lt_one, le_rfl⟩
  refine ⟨δ_, hδ_, fun δ hδ x hxV y hy hSD ↦ h45 δ hδ x hxV y hy ?_⟩
  obtain ⟨hdist, hfin, hnorm⟩ := isSteepestDescentStep_iff.1 hSD
  exact isRelApproxSteepestStep_iff.2 ⟨hdist, hfin, by rw [hnorm, neg_one_mul]⟩

end Prop44AndLemma45

/-! ### 3. Theorem 4.6 and Theorem 1.3 -/

section Theorem46AndTheorem13

/-- **Theorem 4.6** (relative-error almost steepest descent): when
`0 < r ≤ rSeq k ≤ 1` for all `k` (allowing `rSeq k = 1`), there exists a uniform `δ_r > 0` such
that for all `δ ≥ δ_r`, active steps admit nonempty `admissibleStepInterval` and every admissible
trajectory satisfies `IsBDSequenceOn`, `IsSufficientDecreaseSeq`, `IsStableBDSeq`, and
`IsStepSquareBoundSeq`. -/
theorem theorem46_almost_steepest_relative
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ r : ℝ} {f : G → ℝ} (x0 : G)
    (hp2 : p ≤ 2) (hf : HasLocalUniformLipschitzGradOn U L f)
    (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hr_pos : 0 < r) :
    ∃ δ_r > (0 : ℝ), ∀ δ ≥ δ_r, ∀ (x y : ℕ → G) (lam rSeq : ℕ → ℝ),
      x 0 = x0 →
      (∀ k : ℕ, r ≤ rSeq k ∧ rSeq k ≤ 1) →
      (∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty →
        y k ∈ descentSetOn U (ofRealFn f) (x k) ∧
        IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
        lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
        x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) →
      (∀ k : ℕ, descentSetOn U (ofRealFn f) (x k) = ∅ → x (k + 1) = x k) →
      (∀ k : ℕ, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧
        ((descentSetOn U (ofRealFn f) (x k)).Nonempty →
          (admissibleStepInterval p L δ f (x k) (y k)).Nonempty)) ∧
        IsBDSequenceOn U (ofRealFn f) x y lam ∧
        IsSufficientDecreaseSeq p δ f x ∧
        IsStableBDSeq p δ f x ∧
        IsStepSquareBoundSeq p δ f x := by
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1
  obtain ⟨Dbar, _, hsteep_bdd⟩ := prop44_uniform_steepness_bound (p := p) (c := c) x0 hf hle hρ
    hball
  obtain ⟨δ_r, hδ_r, hbounds⟩ := exists_delta_for_rel_approx hp1 hp2 hL hρ hr_pos
  refine ⟨δ_r, hδ_r, fun δ hδ x y lam rSeq hx0 hrSeq hact hterm ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ_r.trans_le hδ
  have hinv_V : ∀ k : ℕ, x k ∈ lowerLevelSet (ofRealFn f) (f x0) := by
    intro k
    induction k with
    | zero => rw [hx0]; simp
    | succ k ih =>
      by_cases hne : (descentSetOn U (ofRealFn f) (x k)).Nonempty
      · obtain ⟨hy, hrel, hlam, hx_next⟩ := hact k hne
        rw [descentSetOn_eq_smoothDescentSetOn_of_closedBall_gi (p := p) (c := c) hf hρ
          (hball (x k) ih)] at hy
        obtain ⟨_, hs_le⟩ := hsteep_bdd (x k) ih
        obtain ⟨hdist, _, hnorm⟩ := isRelApproxSteepestStep_iff.1 hrel
        obtain ⟨hb1, hb2⟩ := hbounds δ hδ (steepnessReal f (x k))
          ⟨steepnessReal_nonneg _ _, hs_le⟩
        obtain ⟨_, hres⟩ := rel_approx_step_of_bounds (p := p) (c := c) hf hρ hδ_pos
          (hball (x k) ih) ih hy (hrSeq k).1 hr_pos hdist hnorm hb1 hb2
        rw [hx_next]
        exact (hres (lam k) hlam).2.2.1
      · rw [not_nonempty_iff_eq_empty] at hne
        rwa [hterm k hne]
  have hbd : IsBDSequenceOn U (ofRealFn f) x y lam := isBDSequenceOn_iff.2 fun k ↦ by
    by_cases hne : (descentSetOn U (ofRealFn f) (x k)).Nonempty
    · obtain ⟨hy, _, hlam, hx_next⟩ := hact k hne
      rw [mem_admissibleStepInterval_iff] at hlam
      exact Or.inl ⟨hy, hlam.1, hx_next⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact Or.inr ⟨hne, hterm k hne⟩
  have h_all (k : ℕ) :
      ((descentSetOn U (ofRealFn f) (x k)).Nonempty →
        (admissibleStepInterval p L δ f (x k) (y k)).Nonempty) ∧
      steepness f (x k) ≠ ⊤ ∧
      f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ∧
      ENNReal.ofReal (dist (x (k + 1)) (x k)) ≤
        ENNReal.ofReal (1 / Real.sqrt δ) * steepness f (x k) ^ (1 / (p - 1)) := by
    have hxkV := hinv_V k
    obtain ⟨hfin, hs_le⟩ := hsteep_bdd (x k) hxkV
    by_cases hne : (descentSetOn U (ofRealFn f) (x k)).Nonempty
    · obtain ⟨hy, hrel, hlam, hx_next⟩ := hact k hne
      rw [descentSetOn_eq_smoothDescentSetOn_of_closedBall_gi (p := p) (c := c) hf hρ
        (hball (x k) hxkV)] at hy
      obtain ⟨hdist, _, hnorm⟩ := isRelApproxSteepestStep_iff.1 hrel
      obtain ⟨hb1, hb2⟩ := hbounds δ hδ (steepnessReal f (x k))
        ⟨steepnessReal_nonneg _ _, hs_le⟩
      obtain ⟨hadm_ne, hres⟩ := rel_approx_step_of_bounds (p := p) (c := c) hf hρ hδ_pos
        (hball (x k) hxkV) hxkV hy (hrSeq k).1 hr_pos hdist hnorm hb1 hb2
      obtain ⟨hdec, _, _, hdist_le⟩ := hres (lam k) hlam
      refine ⟨fun _ ↦ hadm_ne, hfin, by rwa [hx_next], ?_⟩
      rw [hx_next]
      exact ofReal_dist_le_steepness_mul hp1 hfin hdist_le
    · rw [not_nonempty_iff_eq_empty] at hne
      have hx_next := hterm k hne
      have hsr0 := steepnessReal_eq_zero_of_descentSetOn_empty (p := p) (c := c) hf hρ
        (hball (x k) hxkV) hne
      have h2p : (2 / (p - 1) : ℝ) ≠ 0 := (div_pos two_pos (sub_pos.2 hp1)).ne'
      refine ⟨fun h ↦ absurd h (not_nonempty_iff_eq_empty.2 hne), hfin, ?_, ?_⟩
      · rw [hx_next, sub_self, hsr0, Real.zero_rpow h2p, mul_zero]
      · rw [hx_next, dist_self, ENNReal.ofReal_zero]; exact bot_le
  have hstab : IsStableBDSeq p δ f x :=
    isStableBDSeq_iff.2 ⟨hδ_pos, fun k ↦ (h_all k).2.2.2⟩
  exact ⟨fun k ↦ ⟨hinv_V k, (h_all k).1⟩, hbd,
    isSufficientDecreaseSeq_iff.2 ⟨hδ_pos, fun k ↦ ⟨(h_all k).2.1, (h_all k).2.2.1⟩⟩,
    hstab, isStepSquareBoundSeq_iff_isStableBDSeq.2 hstab⟩

/-- Active non-terminating specialization of **Theorem 4.6** (`y k ∈ smoothDescentSetOn U f (x k)`
for every `k : ℕ`). -/
theorem theorem46_almost_steepest_relative_active
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ r : ℝ} {f : G → ℝ} (x0 : G)
    (hp2 : p ≤ 2) (hf : HasLocalUniformLipschitzGradOn U L f)
    (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hr_pos : 0 < r) :
    ∃ δ_r > (0 : ℝ), ∀ δ ≥ δ_r, ∀ (x y : ℕ → G) (lam rSeq : ℕ → ℝ),
      x 0 = x0 →
      (∀ k : ℕ, r ≤ rSeq k ∧ rSeq k ≤ 1) →
      (∀ k : ℕ, y k ∈ smoothDescentSetOn U f (x k) ∧
        IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
        lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
        x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) →
      (∀ k : ℕ, (admissibleStepInterval p L δ f (x k) (y k)).Nonempty) ∧
        IsSufficientDecreaseSeq p δ f x ∧
        IsStableBDSeq p δ f x := by
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1
  obtain ⟨Dbar, _, hsteep_bdd⟩ := prop44_uniform_steepness_bound (p := p) (c := c) x0 hf hle hρ
    hball
  obtain ⟨δ_r, hδ_r, hbounds⟩ := exists_delta_for_rel_approx hp1 hp2 hL hρ hr_pos
  refine ⟨δ_r, hδ_r, fun δ hδ x y lam rSeq hx0 hrSeq hall ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ_r.trans_le hδ
  have hstep (k : ℕ) (hxV : x k ∈ lowerLevelSet (ofRealFn f) (f x0)) :
      x (k + 1) ∈ lowerLevelSet (ofRealFn f) (f x0) ∧
      (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
      steepness f (x k) ≠ ⊤ ∧
      f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ∧
      ENNReal.ofReal (dist (x (k + 1)) (x k)) ≤
        ENNReal.ofReal (1 / Real.sqrt δ) * steepness f (x k) ^ (1 / (p - 1)) := by
    obtain ⟨hy, hrel, hlam, hx_next⟩ := hall k
    obtain ⟨hfin, hs_le⟩ := hsteep_bdd (x k) hxV
    obtain ⟨hdist, _, hnorm⟩ := isRelApproxSteepestStep_iff.1 hrel
    obtain ⟨hb1, hb2⟩ := hbounds δ hδ (steepnessReal f (x k)) ⟨steepnessReal_nonneg _ _, hs_le⟩
    obtain ⟨hadm, hres⟩ := rel_approx_step_of_bounds (p := p) (c := c) hf hρ hδ_pos
      (hball (x k) hxV) hxV hy (hrSeq k).1 hr_pos hdist hnorm hb1 hb2
    obtain ⟨hdec, _, hxPlus, hdist_le⟩ := hres (lam k) hlam
    refine ⟨by rwa [hx_next], hadm, hfin, by rwa [hx_next], ?_⟩
    rw [hx_next]
    exact ofReal_dist_le_steepness_mul hp1 hfin hdist_le
  have hx_mem : ∀ k : ℕ, x k ∈ lowerLevelSet (ofRealFn f) (f x0) := fun k ↦ by
    induction k with
    | zero => rw [hx0]; simp
    | succ k ih => exact (hstep k ih).1
  exact ⟨fun k ↦ (hstep k (hx_mem k)).2.1,
    isSufficientDecreaseSeq_iff.2 ⟨hδ_pos, fun k ↦ ⟨(hstep k (hx_mem k)).2.2.1,
      (hstep k (hx_mem k)).2.2.2.1⟩⟩,
    isStableBDSeq_iff.2 ⟨hδ_pos, fun k ↦ (hstep k (hx_mem k)).2.2.2.2⟩⟩

/-- Uniform relative-error single-step guarantee for **Theorem 4.6**:
there exists `δ_r > 0` depending only on `p, L, ρ, r, f, x0` such that for all `δ ≥ δ_r`,
`x ∈ lowerLevelSet (ofRealFn f) (f x0)`, `y ∈ smoothDescentSetOn U f x`, and `r' ∈ [r, 1]`
satisfying `IsRelApproxSteepestStep f x y r' ρ`, `admissibleStepInterval p L δ f x y` is
nonempty and every `lam ∈ admissibleStepInterval p L δ f x y` produces sufficient decrease,
strict decrease, sublevel invariance, and iterate step stability. -/
theorem theorem46_rel_approx_steepest_step
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ r : ℝ} {f : G → ℝ} (x0 : G)
    (hp2 : p ≤ 2) (hf : HasLocalUniformLipschitzGradOn U L f)
    (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hr_pos : 0 < r) :
    ∃ δ_r > (0 : ℝ), ∀ δ ≥ δ_r, ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0),
      ∀ y ∈ smoothDescentSetOn U f x, ∀ r' ∈ Icc r 1,
        IsRelApproxSteepestStep f x y r' ρ →
          (admissibleStepInterval p L δ f x y).Nonempty ∧
          ∀ lam ∈ admissibleStepInterval p L δ f x y,
            let xPlus := uniqueGeodesic x y lam
            f xPlus - f x ≤ -(1 / δ) * steepnessReal f x ^ (2 / (p - 1)) ∧
              f xPlus < f x ∧ xPlus ∈ lowerLevelSet (ofRealFn f) (f x0) ∧
              dist x xPlus ≤ (1 / Real.sqrt δ) * steepnessReal f x ^ (1 / (p - 1)) := by
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1
  obtain ⟨Dbar, _, hsteep_bdd⟩ := prop44_uniform_steepness_bound (p := p) (c := c) x0 hf hle hρ
    hball
  obtain ⟨δ_r, hδ_r, hbounds⟩ := exists_delta_for_rel_approx hp1 hp2 hL hρ hr_pos (Dbar := Dbar)
  refine ⟨δ_r, hδ_r, fun δ hδ x hxV y hy r' hr' hrel ↦ ?_⟩
  obtain ⟨_, hs_le⟩ := hsteep_bdd x hxV
  obtain ⟨hdist, _, hnorm⟩ := isRelApproxSteepestStep_iff.1 hrel
  obtain ⟨hb1, hb2⟩ := hbounds δ hδ (steepnessReal f x) ⟨steepnessReal_nonneg f x, hs_le⟩
  exact rel_approx_step_of_bounds (p := p) (c := c) hf hρ (hδ_r.trans_le hδ) (hball x hxV) hxV hy
    hr'.1 hr_pos hdist hnorm hb1 hb2

/-- Non-circular inductive step for **Theorem 4.6**: for all
`δ ≥ δ_r` and any finite prefix `(x j, y j, lam j, rSeq j)` (`j < K`) starting at `x 0 = x0` with
`r ≤ rSeq j ≤ 1` (with no assumption on `lam K`), `x K` remains in
`lowerLevelSet (ofRealFn f) (f x0)`, and any relative-error direction `yK` at `x K` with
`r ≤ rK ≤ 1` has nonempty `admissibleStepInterval p L δ f (x K) yK` whose every scaling
`lamK` satisfies all step decrease, invariance, and stability bounds. -/
theorem theorem46_almost_steepest_relative_next_nonempty
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ r : ℝ} {f : G → ℝ} (x0 : G)
    (hp2 : p ≤ 2) (hf : HasLocalUniformLipschitzGradOn U L f)
    (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hr_pos : 0 < r) :
    ∃ δ_r > (0 : ℝ), ∀ δ ≥ δ_r, ∀ (K : ℕ) (x y : ℕ → G) (lam rSeq : ℕ → ℝ),
      x 0 = x0 →
      (∀ j < K, r ≤ rSeq j ∧ rSeq j ≤ 1) →
      (∀ j < K, (descentSetOn U (ofRealFn f) (x j)).Nonempty →
        y j ∈ descentSetOn U (ofRealFn f) (x j) ∧
        IsRelApproxSteepestStep f (x j) (y j) (rSeq j) ρ ∧
        lam j ∈ admissibleStepInterval p L δ f (x j) (y j) ∧
        x (j + 1) = uniqueGeodesic (x j) (y j) (lam j)) →
      (∀ j < K, descentSetOn U (ofRealFn f) (x j) = ∅ → x (j + 1) = x j) →
      x K ∈ lowerLevelSet (ofRealFn f) (f x0) ∧
        ∀ (yK : G) (rK : ℝ),
          yK ∈ descentSetOn U (ofRealFn f) (x K) →
          r ≤ rK ∧ rK ≤ 1 →
          IsRelApproxSteepestStep f (x K) yK rK ρ →
          (admissibleStepInterval p L δ f (x K) yK).Nonempty ∧
            ∀ lamK ∈ admissibleStepInterval p L δ f (x K) yK,
              let xPlus := uniqueGeodesic (x K) yK lamK
              f xPlus - f (x K) ≤ -(1 / δ) * steepnessReal f (x K) ^ (2 / (p - 1)) ∧
                f xPlus < f (x K) ∧ xPlus ∈ lowerLevelSet (ofRealFn f) (f x0) ∧
                dist (x K) xPlus ≤ (1 / Real.sqrt δ) * steepnessReal f (x K) ^ (1 / (p - 1)) := by
  obtain ⟨δ_r, hδ_r, hstep⟩ := theorem46_rel_approx_steepest_step (p := p) (c := c) x0 hp2 hf hle
    hρ hball hr_pos
  refine ⟨δ_r, hδ_r, fun δ hδ K x y lam rSeq hx0 hrSeq hact hterm ↦ ?_⟩
  have hprefix : ∀ k ≤ K, x k ∈ lowerLevelSet (ofRealFn f) (f x0) := by
    intro k hk
    induction k with
    | zero => rw [hx0]; simp
    | succ k ih =>
      have hkK : k < K := hk
      have hxkV : x k ∈ lowerLevelSet (ofRealFn f) (f x0) := ih hkK.le
      by_cases hne : (descentSetOn U (ofRealFn f) (x k)).Nonempty
      · obtain ⟨hy, hrel, hlam, hx_next⟩ := hact k hkK hne
        rw [descentSetOn_eq_smoothDescentSetOn_of_closedBall_gi (p := p) (c := c) hf hρ
          (hball (x k) hxkV)] at hy
        obtain ⟨_, hres⟩ := hstep δ hδ (x k) hxkV (y k) hy (rSeq k) (hrSeq k hkK) hrel
        rw [hx_next]
        exact (hres (lam k) hlam).2.2.1
      · rw [not_nonempty_iff_eq_empty] at hne
        rwa [hterm k hkK hne]
  have hxKV : x K ∈ lowerLevelSet (ofRealFn f) (f x0) := hprefix K le_rfl
  refine ⟨hxKV, fun yK rK hyK hrK hrelK ↦ ?_⟩
  rw [descentSetOn_eq_smoothDescentSetOn_of_closedBall_gi (p := p) (c := c) hf hρ
    (hball (x K) hxKV)] at hyK
  exact hstep δ hδ (x K) hxKV yK hyK rK hrK hrelK

/-- Non-circular trajectory existence for **Theorem 4.6** given any
relative-error feedback policy `(yStep, rStep)` on `lowerLevelSet (ofRealFn f) (f x0)`:
there exists `δ_r > 0` uniform over all policies and `δ ≥ δ_r` such that choosing
`lam k ∈ admissibleStepInterval p L δ f (x k) (y k)` recursively yields a valid trajectory
`(x, y, lam, rSeq)` satisfying all Theorem 4.6 conclusions. -/
theorem theorem46_exists_almost_steepest_relative_sequence_of_policy
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ r : ℝ} {f : G → ℝ} (x0 : G)
    (hp2 : p ≤ 2) (hf : HasLocalUniformLipschitzGradOn U L f)
    (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hr_pos : 0 < r) :
    ∃ δ_r > (0 : ℝ), ∀ δ ≥ δ_r, ∀ (yStep : ℕ → G → G) (rStep : ℕ → G → ℝ),
      (∀ k : ℕ, ∀ z ∈ lowerLevelSet (ofRealFn f) (f x0),
        (descentSetOn U (ofRealFn f) z).Nonempty →
          yStep k z ∈ descentSetOn U (ofRealFn f) z ∧
          r ≤ rStep k z ∧ rStep k z ≤ 1 ∧
          IsRelApproxSteepestStep f z (yStep k z) (rStep k z) ρ) →
      ∃ (x y : ℕ → G) (lam rSeq : ℕ → ℝ),
        x 0 = x0 ∧
        (∀ k : ℕ, x k ∈ lowerLevelSet (ofRealFn f) (f x0)) ∧
        (∀ k : ℕ, y k = yStep k (x k) ∧ rSeq k = rStep k (x k)) ∧
        (∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty →
          y k ∈ descentSetOn U (ofRealFn f) (x k) ∧
          r ≤ rSeq k ∧ rSeq k ≤ 1 ∧
          IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
          (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
          lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
          x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) ∧
        (∀ k : ℕ, descentSetOn U (ofRealFn f) (x k) = ∅ → x (k + 1) = x k) ∧
        IsBDSequenceOn U (ofRealFn f) x y lam ∧
        IsSufficientDecreaseSeq p δ f x ∧
        IsStableBDSeq p δ f x ∧
        IsStepSquareBoundSeq p δ f x := by
  classical
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  obtain ⟨_, _, hsteep_bdd⟩ := prop44_uniform_steepness_bound (p := p) (c := c) x0 hf hle hρ
    hball
  obtain ⟨δ_r, hδ_r, hstep⟩ := theorem46_rel_approx_steepest_step (p := p) (c := c) x0 hp2 hf hle
    hρ hball hr_pos
  refine ⟨δ_r, hδ_r, fun δ hδ yStep rStep hpolicy ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ_r.trans_le hδ
  let V := {z : G // z ∈ lowerLevelSet (ofRealFn f) (f x0)}
  have hnext_sub (k : ℕ) (z : V) : ∃ next : V × ℝ,
      ((descentSetOn U (ofRealFn f) z.1).Nonempty →
        next.2 ∈ admissibleStepInterval p L δ f z.1 (yStep k z.1) ∧
        next.1.1 = uniqueGeodesic z.1 (yStep k z.1) next.2) ∧
      (descentSetOn U (ofRealFn f) z.1 = ∅ → next.1.1 = z.1) := by
    by_cases hne : (descentSetOn U (ofRealFn f) z.1).Nonempty
    · obtain ⟨hy, hr_lo, hr_hi, hrel⟩ := hpolicy k z.1 z.2 hne
      rw [descentSetOn_eq_smoothDescentSetOn_of_closedBall_gi (p := p) (c := c) hf hρ
        (hball z.1 z.2)] at hy
      obtain ⟨hadm_ne, hres⟩ := hstep δ hδ z.1 z.2 (yStep k z.1) hy (rStep k z.1) ⟨hr_lo, hr_hi⟩
        hrel
      obtain ⟨lam_z, hlam_z⟩ := hadm_ne
      exact ⟨(⟨uniqueGeodesic z.1 (yStep k z.1) lam_z, (hres lam_z hlam_z).2.2.1⟩, lam_z),
        fun _ ↦ ⟨hlam_z, rfl⟩, fun hemp ↦ absurd hne (not_nonempty_iff_eq_empty.2 hemp)⟩
    · exact ⟨(z, 1), fun h ↦ absurd h hne, fun _ ↦ rfl⟩
  let nextFn (k : ℕ) (z : V) : V × ℝ := Classical.choose (hnext_sub k z)
  let xSub : ℕ → V := Nat.rec ⟨x0, by simp⟩ fun k prev ↦ (nextFn k prev).1
  let x : ℕ → G := fun k ↦ (xSub k).1
  let y : ℕ → G := fun k ↦ yStep k (x k)
  let rSeq : ℕ → ℝ := fun k ↦ rStep k (x k)
  let lam : ℕ → ℝ := fun k ↦ (nextFn k (xSub k)).2
  have hx0 : x 0 = x0 := rfl
  have hxV (k : ℕ) : x k ∈ lowerLevelSet (ofRealFn f) (f x0) := (xSub k).2
  have hact_raw (k : ℕ) (hne : (descentSetOn U (ofRealFn f) (x k)).Nonempty) :
      lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
      x (k + 1) = uniqueGeodesic (x k) (y k) (lam k) :=
    (Classical.choose_spec (hnext_sub k (xSub k))).1 hne
  have hterm (k : ℕ) (hemp : descentSetOn U (ofRealFn f) (x k) = ∅) : x (k + 1) = x k :=
    (Classical.choose_spec (hnext_sub k (xSub k))).2 hemp
  have hact (k : ℕ) (hne : (descentSetOn U (ofRealFn f) (x k)).Nonempty) :
      y k ∈ descentSetOn U (ofRealFn f) (x k) ∧
      r ≤ rSeq k ∧ rSeq k ≤ 1 ∧
      IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
      (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
      lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
      x (k + 1) = uniqueGeodesic (x k) (y k) (lam k) := by
    obtain ⟨hy, hr_lo, hr_hi, hrel⟩ := hpolicy k (x k) (hxV k) hne
    obtain ⟨hlam, hx_next⟩ := hact_raw k hne
    exact ⟨hy, hr_lo, hr_hi, hrel, ⟨lam k, hlam⟩, hlam, hx_next⟩
  have hbd : IsBDSequenceOn U (ofRealFn f) x y lam := isBDSequenceOn_iff.2 fun k ↦ by
    by_cases hne : (descentSetOn U (ofRealFn f) (x k)).Nonempty
    · obtain ⟨hy, _, _, _, _, hlam, hx_next⟩ := hact k hne
      rw [mem_admissibleStepInterval_iff] at hlam
      exact Or.inl ⟨hy, hlam.1, hx_next⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact Or.inr ⟨hne, hterm k hne⟩
  have h_all (k : ℕ) :
      steepness f (x k) ≠ ⊤ ∧
      f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ∧
      ENNReal.ofReal (dist (x (k + 1)) (x k)) ≤
        ENNReal.ofReal (1 / Real.sqrt δ) * steepness f (x k) ^ (1 / (p - 1)) := by
    obtain ⟨hfin, _⟩ := hsteep_bdd (x k) (hxV k)
    by_cases hne : (descentSetOn U (ofRealFn f) (x k)).Nonempty
    · obtain ⟨hy, hr_lo, hr_hi, hrel, _, hlam, hx_next⟩ := hact k hne
      rw [descentSetOn_eq_smoothDescentSetOn_of_closedBall_gi (p := p) (c := c) hf hρ
        (hball (x k) (hxV k))] at hy
      obtain ⟨_, hres⟩ := hstep δ hδ (x k) (hxV k) (y k) hy (rSeq k) ⟨hr_lo, hr_hi⟩ hrel
      obtain ⟨hdec, _, _, hdist_le⟩ := hres (lam k) hlam
      refine ⟨hfin, by rwa [hx_next], ?_⟩
      rw [hx_next]
      exact ofReal_dist_le_steepness_mul hp1 hfin hdist_le
    · rw [not_nonempty_iff_eq_empty] at hne
      have hx_next := hterm k hne
      have hsr0 := steepnessReal_eq_zero_of_descentSetOn_empty (p := p) (c := c) hf hρ
        (hball (x k) (hxV k)) hne
      have h2p : (2 / (p - 1) : ℝ) ≠ 0 := (div_pos two_pos (sub_pos.2 hp1)).ne'
      refine ⟨hfin, ?_, ?_⟩
      · rw [hx_next, sub_self, hsr0, Real.zero_rpow h2p, mul_zero]
      · rw [hx_next, dist_self, ENNReal.ofReal_zero]; exact bot_le
  have hstab : IsStableBDSeq p δ f x :=
    isStableBDSeq_iff.2 ⟨hδ_pos, fun k ↦ (h_all k).2.2⟩
  exact ⟨x, y, lam, rSeq, hx0, hxV, fun _ ↦ ⟨rfl, rfl⟩, hact, hterm, hbd,
    isSufficientDecreaseSeq_iff.2 ⟨hδ_pos, fun k ↦ ⟨(h_all k).1, (h_all k).2.1⟩⟩,
    hstab, isStepSquareBoundSeq_iff_isStableBDSeq.2 hstab⟩

private lemma exists_steepestDescentStep_of_nonempty
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ : ℝ} {f : G → ℝ}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hρ : 0 < ρ) {z : G}
    (hball_z : closedBall z ρ ⊆ geodesicInterior U)
    (hne : (descentSetOn U (ofRealFn f) z).Nonempty) :
    ∃ y : G, y ∈ descentSetOn U (ofRealFn f) z ∧ IsSteepestDescentStep f z y ρ := by
  have : Nontrivial G := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨⟨y, z, (mem_descentSetOn_iff.1 hy).2.1⟩⟩
  obtain ⟨_, _, _, _, _, γMin, _, _, hMin_sph, _, _, _, _, hMin_eq, hSD⟩ :=
    prop43_steepest_descent_existence (p := p) (c := c) hf hρ hball_z
  refine ⟨γMin.endpoint, ?_, hSD⟩
  rw [descentSetOn_eq_smoothDescentSetOn_of_closedBall_gi (p := p) (c := c) hf hρ hball_z]
  have hdist : dist γMin.endpoint z = ρ := mem_sphere.1 hMin_sph
  have hU : γMin.endpoint ∈ U :=
    geodesicInterior_subset U (hball_z (mem_closedBall.2 hdist.le))
  have hne_end : γMin.endpoint ≠ z := fun h ↦ by rw [h, dist_self] at hdist; linarith
  have hs_pos : 0 < steepnessReal f z := by
    have hsm : (smoothDescentSetOn U f z).Nonempty := by
      rwa [← descentSetOn_eq_smoothDescentSetOn_of_closedBall_gi (p := p) (c := c) hf hρ hball_z]
    exact (prop43_steepness_pos_iff_smoothDescentSetOn_nonempty (p := p) (c := c) hf hρ
      hball_z).1 hsm
  have hof : CenteredGeodesic.ofEndpoint z γMin.endpoint = γMin :=
    CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint z γMin.endpoint)
  exact mem_smoothDescentSetOn_iff.2 ⟨hU, hne_end, by rw [hof, hMin_eq]; linarith⟩

/-- Unconditional existence of a trajectory witnessing **Theorem 4.6**
for any `r ∈ (0, 1]`, constructed via Proposition 4.3 (`rSeq k = 1`) and
`theorem46_exists_almost_steepest_relative_sequence_of_policy`. -/
theorem theorem46_exists_almost_steepest_relative_sequence
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ r : ℝ} {f : G → ℝ} (x0 : G)
    (hp2 : p ≤ 2) (hf : HasLocalUniformLipschitzGradOn U L f)
    (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∃ δ_r > (0 : ℝ), ∀ δ ≥ δ_r, ∃ (x y : ℕ → G) (lam rSeq : ℕ → ℝ),
      x 0 = x0 ∧
      (∀ k : ℕ, x k ∈ lowerLevelSet (ofRealFn f) (f x0)) ∧
      (∀ k : ℕ, r ≤ rSeq k ∧ rSeq k ≤ 1) ∧
      (∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty →
        y k ∈ descentSetOn U (ofRealFn f) (x k) ∧
        IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
        (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
        lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
        x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) ∧
      (∀ k : ℕ, descentSetOn U (ofRealFn f) (x k) = ∅ → x (k + 1) = x k) ∧
      IsBDSequenceOn U (ofRealFn f) x y lam ∧
      IsSufficientDecreaseSeq p δ f x ∧
      IsStableBDSeq p δ f x ∧
      IsStepSquareBoundSeq p δ f x := by
  classical
  obtain ⟨δ_r, hδ_r, hpol⟩ := theorem46_exists_almost_steepest_relative_sequence_of_policy
    (p := p) (c := c) x0 hp2 hf hle hρ hball hr.1
  let yStep : ℕ → G → G := fun _ z ↦
    if h : z ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ (descentSetOn U (ofRealFn f) z).Nonempty then
      Classical.choose (exists_steepestDescentStep_of_nonempty (p := p) (c := c) hf hρ
        (hball z h.1) h.2)
    else z
  let rStep : ℕ → G → ℝ := fun _ _ ↦ 1
  have hpolicy (k : ℕ) (z : G) (hz : z ∈ lowerLevelSet (ofRealFn f) (f x0))
      (hne : (descentSetOn U (ofRealFn f) z).Nonempty) :
      yStep k z ∈ descentSetOn U (ofRealFn f) z ∧
      r ≤ rStep k z ∧ rStep k z ≤ 1 ∧
      IsRelApproxSteepestStep f z (yStep k z) (rStep k z) ρ := by
    have hy_spec := Classical.choose_spec (exists_steepestDescentStep_of_nonempty (p := p) (c := c)
      hf hρ (hball z hz) hne)
    have hy_eq : yStep k z = Classical.choose (exists_steepestDescentStep_of_nonempty (p := p)
        (c := c) hf hρ (hball z hz) hne) := by
      dsimp only [yStep]; exact dite_eq_left ⟨hz, hne⟩
    obtain ⟨hdist, hfin, hnorm⟩ := isSteepestDescentStep_iff.1 hy_spec.2
    refine ⟨hy_eq ▸ hy_spec.1, hr.2, le_rfl, ?_⟩
    rw [hy_eq, isRelApproxSteepestStep_iff]
    exact ⟨hdist, hfin, by dsimp only [rStep]; rw [hnorm, neg_one_mul]⟩
  refine ⟨δ_r, hδ_r, fun δ hδ ↦ ?_⟩
  obtain ⟨x, y, lam, rSeq, hx0, hxV, hpol_eq, hact, hterm, hbd, hsuff, hstab, hsq⟩ :=
    hpol δ hδ yStep rStep hpolicy
  refine ⟨x, y, lam, rSeq, hx0, hxV, fun k ↦ ?_, fun k hne ↦ ?_, hterm, hbd, hsuff, hstab, hsq⟩
  · rw [(hpol_eq k).2]
    exact ⟨hr.2, le_rfl⟩
  · obtain ⟨hy, _, _, hrel, hadm, hlam, hx_next⟩ := hact k hne
    exact ⟨hy, hrel, hadm, hlam, hx_next⟩

/-- **Theorem 1.3** (Eq. (8) and Eq. (10)): under the uniform
`ρ > 0` interior condition
`∀ z ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall z ρ ⊆ geodesicInterior U`,
there exists `δ_ > 0` such that for all `δ ≥ δ_` and any steepest-descent Basic Descent trajectory
`(x, y, lam)` starting at `x0`, every active step has nonempty `admissibleStepInterval`, all
iterates stay in `lowerLevelSet (ofRealFn f) (f x0) ⊆ geodesicInterior U`, and `IsBDSequenceOn`,
`IsSufficientDecreaseSeq`, `IsStableBDSeq`, and `IsStepSquareBoundSeq` all hold. -/
theorem theorem13_steepest_descent_sufficient_decrease
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ : ℝ} {f : G → ℝ} (x0 : G)
    (hp2 : p ≤ 2) (hf : HasLocalUniformLipschitzGradOn U L f)
    (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ z ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall z ρ ⊆ geodesicInterior U) :
    ∃ δ_ > (0 : ℝ), ∀ δ ≥ δ_, ∀ (x y : ℕ → G) (lam : ℕ → ℝ),
      x 0 = x0 →
      (∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty →
        y k ∈ descentSetOn U (ofRealFn f) (x k) ∧
        IsSteepestDescentStep f (x k) (y k) ρ ∧
        lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
        x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) →
      (∀ k : ℕ, descentSetOn U (ofRealFn f) (x k) = ∅ → x (k + 1) = x k) →
      (∀ k : ℕ, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧
        ((descentSetOn U (ofRealFn f) (x k)).Nonempty →
          (admissibleStepInterval p L δ f (x k) (y k)).Nonempty)) ∧
        IsBDSequenceOn U (ofRealFn f) x y lam ∧
        IsSufficientDecreaseSeq p δ f x ∧
        IsStableBDSeq p δ f x ∧
        IsStepSquareBoundSeq p δ f x := by
  obtain ⟨δ_, hδ_, h46⟩ := theorem46_almost_steepest_relative (p := p) (c := c) x0 hp2 hf hle hρ
    hball one_pos
  refine ⟨δ_, hδ_, fun δ hδ x y lam hx0 hact hterm ↦ ?_⟩
  refine h46 δ hδ x y lam (fun _ ↦ 1) hx0 (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun k hne ↦ ?_) hterm
  obtain ⟨hy, hSD, hlam, hx_next⟩ := hact k hne
  obtain ⟨hdist, hfin, hnorm⟩ := isSteepestDescentStep_iff.1 hSD
  exact ⟨hy, isRelApproxSteepestStep_iff.2 ⟨hdist, hfin, by rw [hnorm, neg_one_mul]⟩,
    hlam, hx_next⟩

/-- Existence of a steepest-descent trajectory witnessing **Theorem 1.3** from any initial point
`x0 : G` under the uniform interior assumption. -/
theorem theorem13_exists_steepest_descent_sequence
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ : ℝ} {f : G → ℝ} (x0 : G)
    (hp2 : p ≤ 2) (hf : HasLocalUniformLipschitzGradOn U L f)
    (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ z ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall z ρ ⊆ geodesicInterior U) :
    ∃ δ_ > (0 : ℝ), ∀ δ ≥ δ_, ∃ (x y : ℕ → G) (lam : ℕ → ℝ),
      x 0 = x0 ∧
      (∀ k : ℕ, x k ∈ lowerLevelSet (ofRealFn f) (f x0)) ∧
      (∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty →
        y k ∈ descentSetOn U (ofRealFn f) (x k) ∧
        IsSteepestDescentStep f (x k) (y k) ρ ∧
        (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
        lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
        x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) ∧
      (∀ k : ℕ, descentSetOn U (ofRealFn f) (x k) = ∅ → x (k + 1) = x k) ∧
      IsBDSequenceOn U (ofRealFn f) x y lam ∧
      IsSufficientDecreaseSeq p δ f x ∧
      IsStableBDSeq p δ f x := by
  classical
  obtain ⟨δ_, hδ_, hstep44⟩ := prop44_steepest_descent_step (p := p) (c := c) x0 hp2 hf hle hρ
    hball
  obtain ⟨δ₁_, hδ₁_, h13⟩ := theorem13_steepest_descent_sufficient_decrease (p := p) (c := c) x0 hp2
    hf hle hρ hball
  refine ⟨max δ_ δ₁_, lt_max_of_lt_left hδ_, fun δ hδ ↦ ?_⟩
  have hδ44 : δ_ ≤ δ := (le_max_left _ _).trans hδ
  have hδ13 : δ₁_ ≤ δ := (le_max_right _ _).trans hδ
  let V := {z : G // z ∈ lowerLevelSet (ofRealFn f) (f x0)}
  have hstep_sub (z : V) : ∃ next : V × G × ℝ,
      ((descentSetOn U (ofRealFn f) z.1).Nonempty →
        next.2.1 ∈ descentSetOn U (ofRealFn f) z.1 ∧
        IsSteepestDescentStep f z.1 next.2.1 ρ ∧
        next.2.2 ∈ admissibleStepInterval p L δ f z.1 next.2.1 ∧
        next.1.1 = uniqueGeodesic z.1 next.2.1 next.2.2) ∧
      (descentSetOn U (ofRealFn f) z.1 = ∅ → next.1.1 = z.1) := by
    by_cases hne : (descentSetOn U (ofRealFn f) z.1).Nonempty
    · have : Nontrivial G := by
        obtain ⟨y, hy⟩ := hne
        exact ⟨⟨y, z.1, (mem_descentSetOn_iff.1 hy).2.1⟩⟩
      obtain ⟨_, _, _, _, _, γMin, _, _, hMin_sph, _, _, _, _, hMin_eq, hSD⟩ :=
        prop43_steepest_descent_existence (p := p) (c := c) hf hρ (hball z.1 z.2)
      have hdesc : γMin.endpoint ∈ descentSetOn U (ofRealFn f) z.1 := by
        rw [descentSetOn_eq_smoothDescentSetOn_of_closedBall_gi (p := p) (c := c) hf hρ
          (hball z.1 z.2)]
        have hdist : dist γMin.endpoint z.1 = ρ := mem_sphere.1 hMin_sph
        have hU : γMin.endpoint ∈ U :=
          geodesicInterior_subset U (hball z.1 z.2 (mem_closedBall.2 hdist.le))
        have hne_end : γMin.endpoint ≠ z.1 := fun h ↦ by rw [h, dist_self] at hdist; linarith
        have hs_pos : 0 < steepnessReal f z.1 := by
          have hsm : (smoothDescentSetOn U f z.1).Nonempty := by
            rwa [← descentSetOn_eq_smoothDescentSetOn_of_closedBall_gi (p := p) (c := c) hf hρ
              (hball z.1 z.2)]
          exact (prop43_steepness_pos_iff_smoothDescentSetOn_nonempty (p := p) (c := c) hf hρ
            (hball z.1 z.2)).1 hsm
        have hof : CenteredGeodesic.ofEndpoint z.1 γMin.endpoint = γMin :=
          CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint z.1 γMin.endpoint)
        exact mem_smoothDescentSetOn_iff.2 ⟨hU, hne_end, by rw [hof, hMin_eq]; linarith⟩
      have hsm : γMin.endpoint ∈ smoothDescentSetOn U f z.1 := by
        rwa [← descentSetOn_eq_smoothDescentSetOn_of_closedBall_gi (p := p) (c := c) hf hρ
          (hball z.1 z.2)]
      obtain ⟨hadm_ne, hres⟩ := hstep44 δ hδ44 z.1 z.2 γMin.endpoint hsm hSD
      obtain ⟨lam_z, hlam_z⟩ := hadm_ne
      exact ⟨(⟨uniqueGeodesic z.1 γMin.endpoint lam_z, (hres lam_z hlam_z).2.2.1⟩,
        γMin.endpoint, lam_z), fun _ ↦ ⟨hdesc, hSD, hlam_z, rfl⟩,
        fun hemp ↦ absurd hne (not_nonempty_iff_eq_empty.2 hemp)⟩
    · exact ⟨(z, z.1, 1), fun h ↦ absurd h hne, fun _ ↦ rfl⟩
  let nextFn (z : V) : V × G × ℝ := Classical.choose (hstep_sub z)
  let xSub : ℕ → V := Nat.rec ⟨x0, by simp⟩ fun _ prev ↦ (nextFn prev).1
  let x : ℕ → G := fun k ↦ (xSub k).1
  let y : ℕ → G := fun k ↦ (nextFn (xSub k)).2.1
  let lam : ℕ → ℝ := fun k ↦ (nextFn (xSub k)).2.2
  have hact (k : ℕ) (hne : (descentSetOn U (ofRealFn f) (x k)).Nonempty) :
      y k ∈ descentSetOn U (ofRealFn f) (x k) ∧
      IsSteepestDescentStep f (x k) (y k) ρ ∧
      lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
      x (k + 1) = uniqueGeodesic (x k) (y k) (lam k) :=
    (Classical.choose_spec (hstep_sub (xSub k))).1 hne
  have hterm (k : ℕ) (hemp : descentSetOn U (ofRealFn f) (x k) = ∅) : x (k + 1) = x k :=
    (Classical.choose_spec (hstep_sub (xSub k))).2 hemp
  obtain ⟨hinv, hbd, hsuff, hstab, _⟩ := h13 δ hδ13 x y lam rfl hact hterm
  refine ⟨x, y, lam, rfl, fun k ↦ (hinv k).1, fun k hne ↦ ?_, hterm, hbd, hsuff, hstab⟩
  obtain ⟨hy, hSD, hlam, hx_next⟩ := hact k hne
  exact ⟨hy, hSD, (hinv k).2 hne, hlam, hx_next⟩

end Theorem46AndTheorem13

end Papers.arxiv_2607_20677
