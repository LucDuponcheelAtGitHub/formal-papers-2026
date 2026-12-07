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

public import Papers.arxiv_2607_20677.Convergence
public import Papers.arxiv_2607_20677.ConvergenceCounterexamples
public import Papers.arxiv_2607_20677.DirectionalDerivative

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smooth Basic Descent Convergence (Theorem 3.6 and Theorem 1.1)

Section 3.2 (Theorem 3.6) and Section 1.2 (Theorem 1.1, proof lines 789–795) of
`arXiv:2607.20677v1` (*First-Order Analysis
of Optimization in Uniformly Convex Metric Spaces: Directional Subderivatives and Basic Descent* by
D. Russell Luke, Titus Pinta, and Qinyu Yan), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2607_20677`.

## Main declarations

- **Theorem 3.6 (under `Continuous f` and `lowerLevelSet ⊆ U`)**:
  `HasLocalUniformLipschitzGradOn.zero_le_dirSubderiv_trivial_of_lowerLevelSet`,
  `HasLocalUniformLipschitzGradOn.dirSubderiv_eq_dirDeriv_of_neg_of_lowerLevelSet`,
  `theorem36_part1_continuous_lev`, `theorem36_part2_continuous_lev`,
  `theorem36_part2_limsup_dirSubderiv_eq_zero_of_bdd_continuous_lev`,
  `theorem36_part2_continuous_lev_small_steps`.
- **Theorem 3.6 (smooth descent / interior variants)**: `theorem36_part1_smooth`,
  `theorem36_part1_nhds`, `theorem36_part2_convergence`,
  `theorem36_part2_limsup_dirSubderiv_eq_zero_of_bdd`, `theorem36_part2_of_isOpen_small_steps`.
- **Theorem 1.1**: `theorem11_main_summary_1`,
  `theorem11_main_summary_1_limsup_dirSubderiv_of_bdd`, `theorem11_main_summary_1_of_isOpen`,
  `theorem11_main_summary_1_continuous_lev`,
  `theorem11_main_summary_1_continuous_lev_limsup_dirSubderiv_of_bdd`,
  `theorem11_joint_satisfiability_witness`.

## Formalization notes

Refinements relative to `arXiv:2607.20677v1` are logged under `## Formalization Notes` in
`Papers/arxiv_2607_20677/README.md`:
1. Inherited from Lemma 3.2 (`Papers/arxiv_2607_20677/ConvergenceCounterexamples.lean`), part (ii)
   of Theorems 3.6 and 1.1 yields `limsup D⁻ = 0` (`limsup d⁻ = 0` when `dist (x k) (y k) ≤ R`),
   rather than `Tendsto d⁻ 0`.
2. In Theorem 3.6, `HasLocalUniformLipschitzGradOn U L f` alone (`ContinuousOn f U`) can fail part
   (i) even under `lowerLevelSet (ofRealFn f) (f x₀) ⊆ U` (`theorem36_lev_counterexample` in
   `Papers/arxiv_2607_20677/SmoothDescentCounterexamples.lean`), whereas adding global continuity
   `Continuous f` (`C(G)`) restores Theorem 3.6(i)–(ii) under `lowerLevelSet ⊆ U` without
   requiring `U ∈ 𝓝 (x k)`, and requiring `U ∈ 𝓝 (x k)` (`IsOpen U`) drops global continuity.
3. Theorem 1.1 omits both `lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U` and `U ∈ 𝓝 (x k)`, so even
   for globally continuous `f`, non-open `U` can fail Theorem 1.1(i)–(ii)
   (`theorem11_nonopen_counterexample` in `Papers/arxiv_2607_20677/Theorem11Counterexample.lean`),
   repaired here via `∀ k, U ∈ 𝓝 (x k)` (or `IsOpen U`).
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology ENNReal

section Helpers

private lemma euc2_dist_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma euc2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

end Helpers

/-! ### 1. Theorem 3.6: Smooth Basic Descent Convergence -/

section Theorem36

section Theorem36Smooth

variable {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]

private lemma small_step_strict_decrease {U : Set G} {L : ℝ} {f : G → ℝ} {x y : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hx : x ∈ U) (hy : y ∈ smoothDescentSetOn U f x) :
    0 < min 1 (-dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) / (L * dist x y ^ 2)) ∧
      ∀ lam : ℝ, 0 < lam →
        lam ≤ min 1
          (-dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) / (L * dist x y ^ 2)) →
        f (uniqueGeodesic x y lam) < f x := by
  obtain ⟨hyU, hyx, hnorm_neg⟩ := mem_smoothDescentSetOn_iff.1 hy
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1
  have hd_pos : 0 < dist x y := dist_pos.2 hyx.symm
  have hdir_neg : dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) < 0 := by
    rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint, div_neg_iff] at hnorm_neg
    rcases hnorm_neg with ⟨_, hlt⟩ | ⟨hneg, _⟩
    · exact absurd hlt (not_lt_of_ge hd_pos.le)
    · exact hneg
  have hden : 0 < L * dist x y ^ 2 := mul_pos hL (sq_pos_of_pos hd_pos)
  refine ⟨lt_min zero_lt_one (div_pos (neg_pos.2 hdir_neg) hden), fun lam hlam_pos hlam_le ↦ ?_⟩
  have hlam1 : lam ≤ 1 := hlam_le.trans (min_le_left _ _)
  have hbg := hf.basic_growth_bound hx hyU ⟨hlam_pos.le, hlam1⟩
  have hmul_le : lam * (L * dist x y ^ 2) ≤
      -dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) :=
    (le_div_iff₀ hden).1 (hlam_le.trans (min_le_right _ _))
  have hquad : L / 2 * lam ^ 2 * dist x y ^ 2 ≤
      -(1 / 2) * lam * dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) := by
    have h1 : lam * (lam * (L * dist x y ^ 2)) ≤
        lam * (-dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) :=
      mul_le_mul_of_nonneg_left hmul_le hlam_pos.le
    linarith
  have hneg : lam * dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) +
      L / 2 * lam ^ 2 * dist x y ^ 2 < 0 := by
    have hhalf : (1 / 2 : ℝ) * lam *
        dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by norm_num) hlam_pos) hdir_neg
    linarith
  linarith

/-- **Theorem 3.6(i)** (smooth-descent version): under
`HasLocalUniformLipschitzGradOn U L f`, any `y ∈ smoothDescentSetOn U f x` (`x ∈ U`) gives strict
decrease for all small positive step scalings `lam` and the `M = L / 2` growth inequality for every
`σ ∈ Ioc 0 1` and `lam ∈ Icc 0 1`. -/
theorem theorem36_part1_smooth {U : Set G} {L : ℝ} {f : G → ℝ} {x y : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hx : x ∈ U) (hy : y ∈ smoothDescentSetOn U f x) :
    dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) < 0 ∧
      0 < min 1
        (-dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) / (L * dist x y ^ 2)) ∧
      (∀ lam : ℝ, 0 < lam →
        lam ≤ min 1
          (-dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) / (L * dist x y ^ 2)) →
        f (uniqueGeodesic x y lam) < f x) ∧
      ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ lam ∈ Icc (0 : ℝ) 1,
        f (uniqueGeodesic x y lam) ≤
          f x + lam * σ * dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) +
            lam ^ 2 * (L / 2) * dist x y ^ 2 := by
  obtain ⟨hyU, hyx, hnorm_neg⟩ := mem_smoothDescentSetOn_iff.1 hy
  have hd_pos : 0 < dist x y := dist_pos.2 hyx.symm
  have hdir_neg : dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) < 0 := by
    rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint, div_neg_iff] at hnorm_neg
    exact hnorm_neg.elim (fun h ↦ absurd h.2 (not_lt_of_ge hd_pos.le)) (fun h ↦ h.1)
  obtain ⟨ht_pos, hdec⟩ := small_step_strict_decrease hf hx hy
  refine ⟨hdir_neg, ht_pos, hdec, fun σ hσ lam hlam ↦ ?_⟩
  have hbg := hf.basic_growth_bound hx hyU hlam
  have hlin : lam * dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) ≤
      lam * σ * dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) := by
    have h1 : lam * (1 * dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) ≤
        lam * (σ * dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right hσ.2 hdir_neg.le) hlam.1
    linarith
  linarith

private noncomputable def levExitTime (U : Set G) (x : G) (η : CenteredGeodesic G x) : ℝ :=
  sSup {t ∈ Icc (0 : ℝ) 1 | η t ∈ U}

private lemma levExitTime_mem_Icc {U : Set G} {x : G} (hx : x ∈ U) (η : CenteredGeodesic G x) :
    levExitTime U x η ∈ Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ {t ∈ Icc (0 : ℝ) 1 | η t ∈ U} :=
    ⟨left_mem_Icc.2 zero_le_one, by simpa only [η.apply_zero] using hx⟩
  have hbdd : BddAbove {t ∈ Icc (0 : ℝ) 1 | η t ∈ U} := ⟨1, fun _ ht ↦ ht.1.2⟩
  exact ⟨le_csSup hbdd h0, csSup_le ⟨0, h0⟩ fun _ ht ↦ ht.1.2⟩

private lemma mem_of_lt_levExitTime {U : Set G} (hU_cvx : IsGeodesicallyConvex U) {x : G}
    (hx : x ∈ U) (η : CenteredGeodesic G x) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < levExitTime U x η) : η s ∈ U := by
  have hne : ({t ∈ Icc (0 : ℝ) 1 | η t ∈ U}).Nonempty :=
    ⟨0, ⟨left_mem_Icc.2 zero_le_one, by simpa only [η.apply_zero] using hx⟩⟩
  obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup hne hs
  have ht0 : 0 < t := hs0.trans_lt hst
  have hτ : s / t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs0 ht0.le, (div_le_one ht0).2 hst.le⟩
  have heq : η s = uniqueGeodesic x (η t) (s / t) := by
    have htrunc := uniqueGeodesic_trunc x η.endpoint ht.1 hτ
    rw [mul_div_cancel₀ _ ht0.ne'] at htrunc
    exact htrunc.symm
  rw [heq]
  exact (isGeodesicallyConvex_iff_uniqueGeodesic.1 hU_cvx) x hx (η t) ht.2 (s / t) hτ

private lemma levExitTime_pos_and_exists_slope_lt {U : Set G} {f : G → ℝ} {x : G} {r : ℝ}
    (hlev : lowerLevelSet (ofRealFn f) (f x) ⊆ U) (hr : r < 0)
    {η : CenteredGeodesic G x}
    (hsub : geodesicSubslope (ofRealFn f) x η < (r : EReal)) :
    0 < levExitTime U x η ∧ η.endpoint ≠ x ∧
      ∃ t ∈ Ioo (0 : ℝ) (levExitTime U x η), (f (η t) - f x) / t < r := by
  have hne : η.endpoint ≠ x := by
    intro heq
    have htriv : η = CenteredGeodesic.trivial x :=
      CenteredGeodesic.ext (heq.trans (CenteredGeodesic.endpoint_trivial x).symm)
    have h0 : geodesicSubslope (ofRealFn f) x η = 0 := by
      rw [htriv, (hasRadialDirDerivAt_ofRealFn_trivial f x).geodesicSubslope_eq,
        dirDeriv_ofRealFn_trivial, EReal.coe_zero]
    rw [h0, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hsub
    linarith
  rw [geodesicSubslope_def] at hsub
  have hfreq : ∃ᶠ t in 𝓝[>] (0 : ℝ), diffQuotient (ofRealFn f) x η t < (r : EReal) :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hsub
  have hex (u : ℝ) (hu : 0 < u) : ∃ t ∈ Ioo (0 : ℝ) u, (f (η t) - f x) / t < r := by
    obtain ⟨t, ht_lt, ht_mem⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hu)).exists
    rw [diffQuotient_ofRealFn, EReal.coe_lt_coe_iff] at ht_lt
    exact ⟨t, ht_mem, ht_lt⟩
  obtain ⟨t₀, ht₀, hslope₀⟩ := hex 1 zero_lt_one
  have hf_lt₀ : f (η t₀) < f x := by
    have hm := mul_lt_mul_of_pos_left hslope₀ ht₀.1
    rw [mul_div_cancel₀ _ ht₀.1.ne'] at hm
    nlinarith [ht₀.1, hr]
  have hmem₀ : η t₀ ∈ U := hlev (mem_lowerLevelSet_iff.2 (by
    rw [ofRealFn_apply, WithTop.coe_le_coe]; exact hf_lt₀.le))
  have hT_pos : 0 < levExitTime U x η :=
    ht₀.1.trans_le (le_csSup ⟨1, fun _ ht ↦ ht.1.2⟩ ⟨⟨ht₀.1.le, ht₀.2.le⟩, hmem₀⟩)
  exact ⟨hT_pos, hne, hex (levExitTime U x η) hT_pos⟩

private lemma ereal_coe_mul_le_of_nonneg {s r : ℝ} (hs : 0 ≤ s) {a : EReal}
    (ha : a ≤ (r : EReal)) : (s : EReal) * a ≤ ((s * r : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot =>
    rcases hs.eq_or_lt with rfl | hsp
    · simp
    · rw [EReal.coe_mul_bot_of_pos hsp]; exact bot_le
  | coe b =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 ha) hs
  | top => exact absurd ha (not_le_of_gt (EReal.coe_lt_top r))

private lemma bd_monotone_of_dec {U : Set G} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hdec : ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty → f (x (k + 1)) < f (x k)) :
    ∀ k : ℕ, f (x k) ≤ f (x 0) := by
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rcases isBDSequenceOn_iff.1 hbd k with ⟨hy, _, _⟩ | ⟨_, hnext⟩
    · exact (hdec k ⟨y k, hy⟩).le.trans ih
    · rwa [hnext]

end Theorem36Smooth

section Theorem36PUniform

variable {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]

/-- **Theorem 3.6(i)** (`p`-uniformly convex interior form):
when `U ∈ 𝓝 x` and `y ∈ descentSetOn U (ofRealFn f) x`, both strict decrease for small `lam` and
Assumption 3.1(d) (`M = L / 2`) in `EReal` hold for every `σ ∈ Ioc 0 1` and `lam ∈ Icc 0 1`. -/
theorem theorem36_part1_nhds {U : Set G} {L : ℝ} {f : G → ℝ} {x y : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hU : U ∈ 𝓝 x)
    (hy : y ∈ descentSetOn U (ofRealFn f) x) :
    (0 < min 1
        (-dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) / (L * dist x y ^ 2)) ∧
      ∀ lam : ℝ, 0 < lam →
        lam ≤ min 1
          (-dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) / (L * dist x y ^ 2)) →
        f (uniqueGeodesic x y lam) < f x) ∧
      ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ lam ∈ Icc (0 : ℝ) 1,
        (ofRealFn f (uniqueGeodesic x y lam)).toEReal ≤
          (ofRealFn f x).toEReal +
            ((lam * σ : ℝ) : EReal) *
              dirSubderiv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) +
            ((lam ^ 2 * (L / 2) * dist x y ^ 2 : ℝ) : EReal) := by
  have hy_sm : y ∈ smoothDescentSetOn U f x := by
    rwa [← hf.descentSetOn_eq_smoothDescentSetOn (p := p) (c := c) hU]
  obtain ⟨_, ht_pos, hdec, hgrowth⟩ := theorem36_part1_smooth hf (mem_of_mem_nhds hU) hy_sm
  have hdiff := hf.isDirDiffAt_of_mem_nhds (p := p) (c := c) hU (CenteredGeodesic.ofEndpoint x y)
  refine ⟨⟨ht_pos, hdec⟩, fun σ hσ lam hlam ↦ ?_⟩
  rw [ofRealFn_apply, ofRealFn_apply, WithTop.toEReal_coe, WithTop.toEReal_coe,
    hdiff.dirSubderiv_eq, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  exact hgrowth σ hσ lam hlam

private lemma theorem36_suff_ereal {U : Set G} {L : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f) (hU_nhds : ∀ k : ℕ, U ∈ 𝓝 (x k)) :
    ∃ M > (0 : ℝ), ∃ σ ∈ Ioc (0 : ℝ) 1,
      ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty →
        (ofRealFn f (x (k + 1))).toEReal ≤ (ofRealFn f (x k)).toEReal +
          ((lam k * σ : ℝ) : EReal) *
            dirSubderiv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) +
          ((lam k ^ 2 * M * dist (x k) (y k) ^ 2 : ℝ) : EReal) := by
  refine ⟨L / 2, half_pos (hasLocalUniformLipschitzGradOn_iff.1 hf).1,
    1, ⟨zero_lt_one, le_rfl⟩, fun k hk ↦ ?_⟩
  rcases isBDSequenceOn_iff.1 hbd k with ⟨hy, hlam, hnext⟩ | ⟨h_emp, _⟩
  · rw [hnext]
    exact (theorem36_part1_nhds (p := p) (c := c) hf (hU_nhds k) hy).2 1
      ⟨zero_lt_one, le_rfl⟩ (lam k) ⟨hlam.1.le, hlam.2⟩
  · obtain ⟨w, hw⟩ := hk; rw [h_emp] at hw; exact absurd hw (notMem_empty w)

private lemma theorem36_fin_dirSubderiv_nonneg {U : Set G} {L : ℝ} {f : G → ℝ} {x y : ℕ → G}
    {lam : ℕ → ℝ} (hU_cvx : IsGeodesicallyConvex U) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f) (hU_nhds : ∀ k : ℕ, U ∈ 𝓝 (x k))
    {xBar : G} (hconv : ConvergesFinitely x xBar) (h_emp : descentSetOn U (ofRealFn f) xBar = ∅) :
    ConvergesFinitelyOn U x xBar ∧
      ∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y') := by
  obtain ⟨K, hK⟩ := convergesFinitely_iff.1 hconv
  have hxBar_mem : xBar ∈ U := (hK K le_rfl) ▸ hbd.mem_of_isGeodesicallyConvex hU_cvx hx0 K
  refine ⟨convergesFinitelyOn_iff.2 ⟨hxBar_mem, K, hK⟩, fun y' hy' ↦ ?_⟩
  rcases eq_or_ne y' xBar with rfl | hyx
  · rw [show CenteredGeodesic.ofEndpoint y' y' = CenteredGeodesic.trivial y' by ext; simp,
      (hf.isDirDiffAt_of_mem_nhds (p := p) (c := c) ((hK K le_rfl).symm ▸ hU_nhds K)
        (CenteredGeodesic.trivial y')).dirSubderiv_eq,
      dirDeriv_ofRealFn_trivial, EReal.coe_zero]
  · have hnot : y' ∉ descentSetOn U (ofRealFn f) xBar := by rw [h_emp]; exact notMem_empty y'
    have hnorm : 0 ≤ normDirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y') :=
      not_lt.1 fun hlt ↦ hnot (mem_descentSetOn_iff.2 ⟨hy', hyx, hlt⟩)
    have hdiff := hf.isDirDiffAt_of_mem_nhds (p := p) (c := c) ((hK K le_rfl).symm ▸ hU_nhds K)
      (CenteredGeodesic.ofEndpoint xBar y')
    rw [hdiff.dirSubderiv_eq, EReal.coe_nonneg]
    rw [hdiff.normDirSubderiv_eq, EReal.coe_nonneg, normDirDeriv_def, CenteredGeodesic.apply_zero,
      CenteredGeodesic.apply_one, CenteredGeodesic.endpoint_ofEndpoint] at hnorm
    exact (div_nonneg_iff.1 hnorm).elim (fun h ↦ h.1)
      (fun h ↦ absurd (dist_pos.2 hyx.symm) (not_lt_of_ge h.2))

/-- **Theorem 3.6(ii)**: constrained BD convergence under
`HasLocalUniformLipschitzGradOn U L f` with `IsGeodesicallyConvex U`, `x 0 ∈ U`, `∀ k, U ∈ 𝓝 (x k)`,
lower boundedness, Assumption 3.1(b), and strict decrease `hdec`. -/
theorem theorem36_part2_convergence {U : Set G} {L : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hU_cvx : IsGeodesicallyConvex U) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hU_nhds : ∀ k : ℕ, U ∈ 𝓝 (x k))
    (hbdd : ∃ fStar : ℝ, ∀ k : ℕ, fStar ≤ f (x k))
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k)))
    (hdec : ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty → f (x (k + 1)) < f (x k)) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, ConvergesFinitelyOn U x xBar ∧
          ∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y')) ∨
        (limsup (fun k ↦ normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  obtain ⟨fStar, hfStar⟩ := hbdd
  have hlem := lemma32_proto_descent_on (by simp : x 0 ∈ effDom (ofRealFn f)) hbd
    ⟨fStar, fun k ↦ by rw [ofRealFn_apply, WithTop.coe_le_coe]; exact hfStar k⟩
    hsteps (fun k hk ↦ by rw [ofRealFn_apply, ofRealFn_apply, WithTop.coe_lt_coe]; exact hdec k hk)
    (theorem36_suff_ereal (p := p) (c := c) hbd hf hU_nhds)
  refine ⟨hlem.1, hlem.2.imp ?_ id⟩
  rintro ⟨xBar, hconv, _, h_emp, _⟩
  exact ⟨xBar, theorem36_fin_dirSubderiv_nonneg (p := p) (c := c) hU_cvx hx0 hbd hf hU_nhds
    hconv h_emp⟩

/-- Bounded-step refinement of **Theorem 3.6(ii)** adding `limsup dirSubderiv = 0` when
`dist (x k) (y k) ≤ R` for all `k`. -/
theorem theorem36_part2_limsup_dirSubderiv_eq_zero_of_bdd
    {U : Set G} {L : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hU_cvx : IsGeodesicallyConvex U) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hU_nhds : ∀ k : ℕ, U ∈ 𝓝 (x k))
    (hbdd : ∃ fStar : ℝ, ∀ k : ℕ, fStar ≤ f (x k))
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k)))
    (hdec : ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty → f (x (k + 1)) < f (x k))
    (hbdd_step : ∃ R : ℝ, ∀ k : ℕ, dist (x k) (y k) ≤ R) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, ConvergesFinitelyOn U x xBar ∧
          ∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y')) ∨
        (limsup (fun k ↦ dirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          limsup (fun k ↦ normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  obtain ⟨fStar, hfStar⟩ := hbdd
  have hlem := lemma32_limsup_dirSubderiv_eq_zero_on_of_bdd
    (by simp : x 0 ∈ effDom (ofRealFn f)) hbd
    ⟨fStar, fun k ↦ by rw [ofRealFn_apply, WithTop.coe_le_coe]; exact hfStar k⟩
    hsteps (fun k hk ↦ by rw [ofRealFn_apply, ofRealFn_apply, WithTop.coe_lt_coe]; exact hdec k hk)
    (theorem36_suff_ereal (p := p) (c := c) hbd hf hU_nhds) hbdd_step
  refine ⟨hlem.1, hlem.2.imp ?_ id⟩
  rintro ⟨xBar, hconv, _, h_emp, _⟩
  exact ⟨xBar, theorem36_fin_dirSubderiv_nonneg (p := p) (c := c) hU_cvx hx0 hbd hf hU_nhds
    hconv h_emp⟩

/-- Open-set specialization of **Theorem 3.6** where small step scalings
`lam k ≤ -dirDeriv / (L * dist (x k) (y k) ^ 2)` automatically imply strict function decrease. -/
theorem theorem36_part2_of_isOpen_small_steps
    {U : Set G} {L : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hU_cvx : IsGeodesicallyConvex U) (hU_open : IsOpen U) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hbdd : ∃ fStar : ℝ, ∀ k : ℕ, fStar ≤ f (x k))
    (hlam_small : ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty →
      lam k ≤ -dirDeriv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) /
        (L * dist (x k) (y k) ^ 2))
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k))) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, ConvergesFinitelyOn U x xBar ∧
          ∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y')) ∨
        (limsup (fun k ↦ normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  have hU_nhds (k : ℕ) : U ∈ 𝓝 (x k) :=
    hU_open.mem_nhds (hbd.mem_of_isGeodesicallyConvex hU_cvx hx0 k)
  refine theorem36_part2_convergence (p := p) (c := c) hU_cvx hx0 hbd hf hU_nhds hbdd hsteps
    fun k hk ↦ ?_
  rcases isBDSequenceOn_iff.1 hbd k with ⟨hy, hlam, hnext⟩ | ⟨h_emp, _⟩
  · rw [hnext]
    exact (theorem36_part1_nhds (p := p) (c := c) hf (hU_nhds k) hy).1.2 (lam k) hlam.1
      (le_min hlam.2 (hlam_small k hk))
  · obtain ⟨w, hw⟩ := hk; rw [h_emp] at hw; exact absurd hw (notMem_empty w)

private lemma dirDeriv_le_of_dirSubderiv_lt_of_lowerLevelSet
    {U : Set G} {L : ℝ} {f : G → ℝ} {x y : G} {r : ℝ}
    (hU_cvx : IsGeodesicallyConvex U) (hf_cont : Continuous f)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hlev : lowerLevelSet (ofRealFn f) (f x) ⊆ U) (hy : y ∈ U) (hr : r < 0)
    (hsub : dirSubderiv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) < (r : EReal)) :
    dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) ≤ r := by
  have hx : x ∈ U := hlev (mem_lowerLevelSet_iff.2 (by simp [ofRealFn_apply]))
  obtain ⟨hL, hf_c1, hlip⟩ := hasLocalUniformLipschitzGradOn_iff.1 hf
  set γ₀ : CenteredGeodesic G x := CenteredGeodesic.ofEndpoint x y
  by_cases hP : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ ε > (0 : ℝ),
      ∃ η ∈ ball γ₀ ε, geodesicSubslope (ofRealFn f) x η < (r : EReal) ∧
        δ ≤ levExitTime U x η
  · obtain ⟨δ, hδ, hchoose⟩ := hP
    let η : ℕ → CenteredGeodesic G x := fun n ↦
      (hchoose (1 / ((n : ℝ) + 1)) (by positivity)).choose
    have hη_spec (n : ℕ) : η n ∈ ball γ₀ (1 / ((n : ℝ) + 1)) ∧
        geodesicSubslope (ofRealFn f) x (η n) < (r : EReal) ∧ δ ≤ levExitTime U x (η n) :=
      (hchoose (1 / ((n : ℝ) + 1)) (by positivity)).choose_spec
    have hη_tend : Tendsto η atTop (𝓝 γ₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : dist (η n) γ₀ < 1 / ((n : ℝ) + 1) := mem_ball.1 (hη_spec n).1
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      exact h1.trans (h2.trans_lt hN)
    have h_end_tend : Tendsto (fun n ↦ (η n).endpoint) atTop (𝓝 y) := by
      have hc := (CenteredGeodesic.endpointIsometryEquiv x).continuous
      have h1 := (hc.continuousAt (x := γ₀)).tendsto.comp hη_tend
      rw [Function.comp_def] at h1
      simp only [CenteredGeodesic.endpointIsometryEquiv_apply, γ₀,
        CenteredGeodesic.endpoint_ofEndpoint] at h1
      exact h1
    have hgrowth (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) δ) :
        (f (γ₀ s) - f x) / s ≤ r + L / 2 * dist x y ^ 2 * s := by
      have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans hδ.2.le⟩
      have hs_oc : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs_cc.2⟩
      have hpt (n : ℕ) :
          f ((η n) s) - f x ≤ s * r + L / 2 * (s * dist x (η n).endpoint) ^ 2 := by
        obtain ⟨_, hsub_n, hδ_n⟩ := hη_spec n
        obtain ⟨_, hne_n, _⟩ := levExitTime_pos_and_exists_slope_lt hlev hr hsub_n
        set z : G := (η n) s
        have hzU : z ∈ U := mem_of_lt_levExitTime hU_cvx hx (η n) hs.1.le (hs.2.trans_le hδ_n)
        have hdz : dist x z = s * dist x (η n).endpoint :=
          dist_left_uniqueGeodesic x (η n).endpoint hs_cc
        have hzx_ne : z ≠ x := by
          rw [← dist_pos, dist_comm, hdz]
          exact mul_pos hs.1 (dist_pos.2 hne_n.symm)
        have hηn_eq : CenteredGeodesic.ofEndpoint x (η n).endpoint = η n :=
          CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint x (η n).endpoint)
        have hslope_z : geodesicSubslope (ofRealFn f) x (CenteredGeodesic.ofEndpoint x z) =
            (s : EReal) * geodesicSubslope (ofRealFn f) x (η n) := by
          simpa only [z, hηn_eq, CenteredGeodesic.ofEndpoint_apply] using
            geodesicSubslope_ofEndpoint_trunc (ofRealFn f) x (η n).endpoint hs_oc
        have hrad_z : HasRadialDirDerivAt (ofRealFn f) x (CenteredGeodesic.ofEndpoint x z) :=
          ((isGeodesicallyC1On_iff.1 hf_c1).2 x hx z hzU hzx_ne.symm).hasRadialDirDerivAt
        have hdir_z : dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x z) ≤ s * r := by
          have hle : (dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x z) : EReal) ≤
              ((s * r : ℝ) : EReal) := by
            rw [← hrad_z.geodesicSubslope_eq, hslope_z]
            exact ereal_coe_mul_le_of_nonneg hs.1.le hsub_n.le
          exact EReal.coe_le_coe_iff.1 hle
        have hbg := hf.basic_growth_bound hx hzU (right_mem_Icc.2 zero_le_one)
        rw [uniqueGeodesic_one, one_mul, one_pow, mul_one, hdz] at hbg
        linarith
      have hlhs_tend : Tendsto (fun n ↦ f ((η n) s) - f x) atTop (𝓝 (f (γ₀ s) - f x)) := by
        have hg_cont : Continuous (fun w : G ↦ uniqueGeodesic x w s) :=
          IsPUniformlyConvexMetricSpace.continuous_uniqueGeodesic_right (p := p) (c := c) x hs_cc
        have hf_tend : Tendsto (fun n ↦ f (uniqueGeodesic x (η n).endpoint s)) atTop
            (𝓝 (f (uniqueGeodesic x y s))) :=
          (hf_cont.continuousAt.comp (hg_cont.continuousAt (x := y))).tendsto.comp h_end_tend
        have hf_sub : Tendsto (fun n ↦ f (uniqueGeodesic x (η n).endpoint s) - f x) atTop
            (𝓝 (f (uniqueGeodesic x y s) - f x)) := hf_tend.sub tendsto_const_nhds
        simpa only [γ₀, CenteredGeodesic.ofEndpoint_apply] using hf_sub
      have hrhs_tend : Tendsto (fun n ↦ s * r + L / 2 * (s * dist x (η n).endpoint) ^ 2)
          atTop (𝓝 (s * r + L / 2 * (s * dist x y) ^ 2)) := by
        have hd_tend : Tendsto (fun n ↦ dist x (η n).endpoint) atTop (𝓝 (dist x y)) :=
          (continuous_const.dist continuous_id).continuousAt.tendsto.comp h_end_tend
        exact tendsto_const_nhds.add
          (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hd_tend).pow 2))
      have hlim := le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend hpt
      have hdiv := div_le_div_of_nonneg_right hlim hs.1.le
      refine hdiv.trans_eq ?_
      field_simp [hs.1.ne']
    have hrad_tend : Tendsto (fun s ↦ (f (γ₀ s) - f x) / s) (𝓝[>] (0 : ℝ))
        (𝓝 (dirDeriv (ofRealFn f) x γ₀)) := by
      rcases eq_or_ne x y with rfl | hxy
      · have htriv : γ₀ = CenteredGeodesic.trivial x := by
          dsimp only [γ₀]; ext; simp
        rw [htriv, dirDeriv_ofRealFn_trivial]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
        rw [CenteredGeodesic.trivial_apply x ⟨hs.1.le, hs.2.le⟩, sub_self, zero_div]
      · have hd := ((isGeodesicallyC1On_iff.1 hf_c1).2 x hx y hy hxy).hasDerivWithinAt_Ioi_zero
        refine ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1 hd).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        rw [slope_def_field, γ₀.apply_zero, sub_zero]
    have hrhs_lim : Tendsto (fun s : ℝ ↦ r + L / 2 * dist x y ^ 2 * s) (𝓝[>] (0 : ℝ)) (𝓝 r) := by
      have hc : Continuous (fun s : ℝ ↦ r + L / 2 * dist x y ^ 2 * s) :=
        continuous_const.add (continuous_const.mul continuous_id)
      simpa only [mul_zero, add_zero] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto_of_tendsto hrad_tend hrhs_lim
      (eventually_of_mem (Ioo_mem_nhdsGT hδ.1) fun s hs ↦ hgrowth s hs)
  · push Not at hP
    set M : ℝ := dist x y + 1
    have hM : 0 < M := by positivity
    set δ : ℝ := min (1 / 2) ((-r) / (2 * L * M ^ 2))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (neg_pos.2 hr) (by positivity))
    have hδ_lt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    obtain ⟨ε₁, hε₁, hsmall⟩ := hP δ ⟨hδ_pos, hδ_lt⟩
    have hfreq_η : ∃ᶠ η in 𝓝 γ₀, geodesicSubslope (ofRealFn f) x η < (r : EReal) :=
      Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) (by rwa [← dirSubderiv_def])
    obtain ⟨η, hη_sub, hη_ball⟩ :=
      (hfreq_η.and_eventually (ball_mem_nhds γ₀ (lt_min zero_lt_one hε₁))).exists
    have hη_ball1 : η ∈ ball γ₀ 1 := (mem_ball.1 hη_ball).trans_le (min_le_left _ _)
    have hη_ballε : η ∈ ball γ₀ ε₁ := (mem_ball.1 hη_ball).trans_le (min_le_right _ _)
    have hM_lt : dist x η.endpoint < M := by
      have htri := dist_triangle x y η.endpoint
      have hyη : dist y η.endpoint < 1 := by
        have h1 : dist η.endpoint γ₀.endpoint < 1 := by
          simpa only [mem_ball, CenteredGeodesic.dist_def] using hη_ball1
        simpa only [γ₀, CenteredGeodesic.endpoint_ofEndpoint, dist_comm] using h1
      dsimp only [M]; linarith
    obtain ⟨hT_pos, hη_ne, t₁, ht₁, hslope₁⟩ :=
      levExitTime_pos_and_exists_slope_lt hlev hr hη_sub
    have hT_lt_δ : levExitTime U x η < δ := hsmall η hη_ballε hη_sub
    have hT_lt_1 : levExitTime U x η < 1 := hT_lt_δ.trans hδ_lt
    have hf_cont_η : ContinuousAt (fun s ↦ f (η s)) (levExitTime U x η) := by
      have h_param : ContinuousWithinAt (uniqueGeodesic x η.endpoint) (Icc 0 1)
          (levExitTime U x η) :=
        continuousOn_uniqueGeodesic_param x η.endpoint _ ⟨hT_pos.le, hT_lt_1.le⟩
      exact hf_cont.continuousAt.comp (h_param.continuousAt (Icc_mem_nhds hT_pos hT_lt_1))
    have hf_ge_x : f x ≤ f (η (levExitTime U x η)) := by
      have : (𝓝[>] (levExitTime U x η)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      refine le_of_tendsto_of_tendsto tendsto_const_nhds
          (hf_cont_η.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (levExitTime U x η)))) ?_
      filter_upwards [Ioo_mem_nhdsGT hT_lt_1] with s hs
      have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨hT_pos.le.trans hs.1.le, hs.2.le⟩
      have hs_notU : η s ∉ U := fun hsU ↦
        (not_le_of_gt hs.1) (le_csSup ⟨1, fun _ ht ↦ ht.1.2⟩ ⟨hs_cc, hsU⟩)
      by_contra! hlt
      exact hs_notU (hlev (mem_lowerLevelSet_iff.2 (by
        rw [ofRealFn_apply, WithTop.coe_le_coe]; exact hlt.le)))
    have ht₁_slope : f (η t₁) < f x + r * t₁ := by
      have hm := mul_lt_mul_of_pos_left hslope₁ ht₁.1
      rw [mul_div_cancel₀ _ ht₁.1.ne'] at hm
      linarith
    have htarget : f x + r / 2 * t₁ < f (η (levExitTime U x η)) := by
      have hr2 : r / 2 * t₁ < 0 :=
        mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hr zero_lt_two) ht₁.1
      linarith
    obtain ⟨δ₂, hδ₂, hclose⟩ := Metric.continuousAt_iff.1 hf_cont_η
      (f (η (levExitTime U x η)) - (f x + r / 2 * t₁)) (sub_pos.2 htarget)
    set s₁ : ℝ := max ((t₁ + levExitTime U x η) / 2) (levExitTime U x η - δ₂ / 2)
    have hs₁_gt : t₁ < s₁ := lt_of_lt_of_le (by linarith [ht₁.2]) (le_max_left _ _)
    have hs₁_lt_T : s₁ < levExitTime U x η := max_lt (by linarith [ht₁.2]) (by linarith)
    have hs₁_val : f x + r / 2 * t₁ < f (η s₁) := by
      have hdist_s₁ : dist s₁ (levExitTime U x η) < δ₂ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs₁_lt_T)]
        have hge : levExitTime U x η - δ₂ / 2 ≤ s₁ := le_max_right _ _
        linarith
      have h1 := hclose hdist_s₁
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.1 h1).1]
    set z : G := η s₁
    have hs₁_pos : 0 < s₁ := ht₁.1.trans hs₁_gt
    have hs₁_lt_δ : s₁ < δ := hs₁_lt_T.trans hT_lt_δ
    have hs₁_lt_1 : s₁ < 1 := hs₁_lt_δ.trans hδ_lt
    have hs₁_cc : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hs₁_pos.le, hs₁_lt_1.le⟩
    have hzU : z ∈ U := mem_of_lt_levExitTime hU_cvx hx η hs₁_pos.le hs₁_lt_T
    have hdz_pos : 0 < dist x z := by
      rw [dist_left_uniqueGeodesic x η.endpoint hs₁_cc]
      exact mul_pos hs₁_pos (dist_pos.2 hη_ne.symm)
    have hzx_ne : x ≠ z := dist_pos.1 hdz_pos
    have hz_c1 : IsGeodesicallyC1Along f (CenteredGeodesic.ofEndpoint x z) :=
      (isGeodesicallyC1On_iff.1 hf_c1).2 x hx z hzU hzx_ne
    let g : ℝ → ℝ := fun τ ↦ f (uniqueGeodesic x z τ)
    have hg_c1 : ContDiffOn ℝ 1 g (Icc 0 1) := by
      simpa only [isGeodesicallyC1Along_iff, CenteredGeodesic.ofEndpoint_apply] using hz_c1
    have hg_cont : ContinuousOn g (Icc 0 1) := hg_c1.continuousOn
    have hg_deriv (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) 1) : HasDerivAt g (deriv g τ) τ :=
      ((hg_c1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hτ.1 hτ.2)).hasDerivAt
    set α : ℝ := t₁ / s₁
    have hα_pos : 0 < α := div_pos ht₁.1 hs₁_pos
    have hα_lt : α < 1 := (div_lt_one hs₁_pos).2 hs₁_gt
    have hg0 : g 0 = f x := by simp [g, uniqueGeodesic_zero]
    have hgα : g α = f (η t₁) := by
      have hη_eq : η s₁ = uniqueGeodesic x η.endpoint s₁ := rfl
      dsimp only [g, z]
      rw [hη_eq, uniqueGeodesic_trunc x η.endpoint hs₁_cc ⟨hα_pos.le, hα_lt.le⟩,
        mul_div_cancel₀ _ hs₁_pos.ne']
    have hg1 : g 1 = f (η s₁) := by simp [g, z, uniqueGeodesic_one]
    obtain ⟨τ₁, hτ₁_mem, hτ₁_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hα_pos
      (hg_cont.mono (Icc_subset_Icc_right hα_lt.le))
      fun τ hτ ↦ hg_deriv τ ⟨hτ.1, hτ.2.trans hα_lt⟩
    obtain ⟨τ₂, hτ₂_mem, hτ₂_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hα_lt
      (hg_cont.mono (Icc_subset_Icc_left hα_pos.le))
      fun τ hτ ↦ hg_deriv τ ⟨hα_pos.trans hτ.1, hτ.2⟩
    have hτ₁_Ioo : τ₁ ∈ Ioo (0 : ℝ) 1 := ⟨hτ₁_mem.1, hτ₁_mem.2.trans hα_lt⟩
    have hτ₂_Ioo : τ₂ ∈ Ioo (0 : ℝ) 1 := ⟨hα_pos.trans hτ₂_mem.1, hτ₂_mem.2⟩
    have hd₁_lt : deriv g τ₁ < s₁ * r := by
      rw [hτ₁_eq, hgα, hg0, sub_zero]
      have heq : (f (η t₁) - f x) / α = s₁ * ((f (η t₁) - f x) / t₁) := by
        dsimp only [α]; field_simp [hs₁_pos.ne', ht₁.1.ne']
      rw [heq]
      exact mul_lt_mul_of_pos_left hslope₁ hs₁_pos
    have hd₂_pos : 0 < deriv g τ₂ := by
      rw [hτ₂_eq, hg1, hgα]
      refine div_pos ?_ (sub_pos.2 hα_lt)
      have hr_neg : 0 < -(r / 2 * t₁) :=
        neg_pos.2 (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hr zero_lt_two) ht₁.1)
      linarith
    have hderiv_diff : s₁ * (-r) < |deriv g τ₂ - deriv g τ₁| := by
      have h1 : s₁ * (-r) < deriv g τ₂ - deriv g τ₁ := by linarith
      exact h1.trans_le (le_abs_self _)
    have hd_repr (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
        deriv g τ = normDirDeriv (ofRealFn f) (uniqueGeodesic x z τ)
          (CenteredGeodesic.ofEndpoint (uniqueGeodesic x z τ) z) * dist x z :=
      (hz_c1.deriv_uniqueGeodesic_eq hτ).trans (dirDeriv_div_one_sub_eq_normDirDeriv_mul_dist f x z
        hτ)
    have hlip_bound : |deriv g τ₂ - deriv g τ₁| ≤ L * (s₁ * M) ^ 2 := by
      rw [hd_repr τ₂ hτ₂_Ioo, hd_repr τ₁ hτ₁_Ioo, ← sub_mul, abs_mul,
        abs_of_nonneg dist_nonneg]
      have hlip_seg := hlip x hx z hzU τ₂ ⟨hτ₂_Ioo.1.le, hτ₂_Ioo.2⟩ τ₁
        ⟨hτ₁_Ioo.1.le, hτ₁_Ioo.2⟩
      have hdist_seg : dist (uniqueGeodesic x z τ₂) (uniqueGeodesic x z τ₁) ≤ dist x z := by
        rw [dist_uniqueGeodesic x z ⟨hτ₂_Ioo.1.le, hτ₂_Ioo.2.le⟩ ⟨hτ₁_Ioo.1.le, hτ₁_Ioo.2.le⟩]
        have habs : |τ₂ - τ₁| ≤ 1 := abs_le.2 ⟨by linarith [hτ₂_Ioo.1, hτ₁_Ioo.2],
          by linarith [hτ₂_Ioo.2, hτ₁_Ioo.1]⟩
        exact (mul_le_mul_of_nonneg_right habs dist_nonneg).trans_eq (one_mul _)
      have hdz_le : dist x z ≤ s₁ * M := by
        rw [dist_left_uniqueGeodesic x η.endpoint hs₁_cc]
        exact mul_le_mul_of_nonneg_left hM_lt.le hs₁_pos.le
      calc |normDirDeriv (ofRealFn f) (uniqueGeodesic x z τ₂) _ -
              normDirDeriv (ofRealFn f) (uniqueGeodesic x z τ₁) _| * dist x z
          ≤ (L * dist (uniqueGeodesic x z τ₂) (uniqueGeodesic x z τ₁)) * dist x z :=
            mul_le_mul_of_nonneg_right hlip_seg dist_nonneg
        _ ≤ L * dist x z * dist x z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist_seg hL.le) dist_nonneg
        _ = L * dist x z ^ 2 := by ring
        _ ≤ L * (s₁ * M) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hdz_le 2) hL.le
    have hlt_s : s₁ * (-r) < s₁ * (L * s₁ * M ^ 2) := by
      have : L * (s₁ * M) ^ 2 = s₁ * (L * s₁ * M ^ 2) := by ring
      linarith [hderiv_diff.trans_le hlip_bound]
    have hneg_r : -r < L * s₁ * M ^ 2 := (mul_lt_mul_iff_right₀ hs₁_pos).1 hlt_s
    have hδ_le : L * δ * M ^ 2 ≤ (-r) / 2 := by
      have h1 : δ ≤ (-r) / (2 * L * M ^ 2) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg M)) hL.le
      refine (show L * δ * M ^ 2 = L * (δ * M ^ 2) by ring).trans_le (h2.trans_eq ?_)
      field_simp [hL.ne', hM.ne']
    have hs_lt_δ : L * s₁ * M ^ 2 < L * δ * M ^ 2 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs₁_lt_δ hL) (sq_pos_of_pos hM)
    linarith [neg_pos.2 hr]

/-- Under `IsGeodesicallyConvex U`, global continuity `Continuous f`,
`HasLocalUniformLipschitzGradOn U L f`, and `lowerLevelSet (ofRealFn f) (f x) ⊆ U`, the
directional subderivative along the trivial geodesic at `x` is nonnegative. -/
theorem HasLocalUniformLipschitzGradOn.zero_le_dirSubderiv_trivial_of_lowerLevelSet
    {U : Set G} {L : ℝ} {f : G → ℝ} {x : G}
    (hU_cvx : IsGeodesicallyConvex U) (hf_cont : Continuous f)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hlev : lowerLevelSet (ofRealFn f) (f x) ⊆ U) :
    0 ≤ dirSubderiv (ofRealFn f) x (CenteredGeodesic.trivial x) := by
  by_contra! hlt
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
  have hr : r < 0 := EReal.coe_lt_coe_iff.1 (by simpa only [EReal.coe_zero] using hr_lt)
  have hxU : x ∈ U := hlev (mem_lowerLevelSet_iff.2 (by simp [ofRealFn_apply]))
  have htriv : CenteredGeodesic.ofEndpoint x x = CenteredGeodesic.trivial x := by ext; simp
  have hle := dirDeriv_le_of_dirSubderiv_lt_of_lowerLevelSet (p := p) (c := c) hU_cvx hf_cont hf
    hlev hxU hr (htriv ▸ hr_gt)
  rw [htriv, dirDeriv_ofRealFn_trivial] at hle
  linarith

/-- Under `IsGeodesicallyConvex U`, `Continuous f`, `HasLocalUniformLipschitzGradOn U L f`, and
`lowerLevelSet (ofRealFn f) (f x) ⊆ U`, any negative directional subderivative in a direction
`y ∈ U` coincides with the finite directional derivative `dirDeriv`. -/
theorem HasLocalUniformLipschitzGradOn.dirSubderiv_eq_dirDeriv_of_neg_of_lowerLevelSet
    {U : Set G} {L : ℝ} {f : G → ℝ} {x y : G}
    (hU_cvx : IsGeodesicallyConvex U) (hf_cont : Continuous f)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hlev : lowerLevelSet (ofRealFn f) (f x) ⊆ U) (hy : y ∈ U)
    (hneg : dirSubderiv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) < 0) :
    dirSubderiv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) =
        (dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) : EReal) ∧
      dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) < 0 := by
  have hxU : x ∈ U := hlev (mem_lowerLevelSet_iff.2 (by simp [ofRealFn_apply]))
  have hxy : x ≠ y := by
    rintro rfl
    have htriv : CenteredGeodesic.ofEndpoint x x = CenteredGeodesic.trivial x := by ext; simp
    have hnn := hf.zero_le_dirSubderiv_trivial_of_lowerLevelSet (p := p) (c := c) hU_cvx hf_cont
      hlev
    rw [← htriv] at hnn
    exact (not_le_of_gt hneg) hnn
  have hrad : HasRadialDirDerivAt (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) :=
    ((isGeodesicallyC1On_iff.1 (hasLocalUniformLipschitzGradOn_iff.1 hf).2.1).2 x hxU y hy
      hxy).hasRadialDirDerivAt
  have hle : dirSubderiv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) ≤
      (dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) : EReal) :=
    (dirSubderiv_le_geodesicSubslope _ _ _).trans_eq hrad.geodesicSubslope_eq
  have heq : dirSubderiv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) =
      (dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) : EReal) := by
    refine le_antisymm hle ?_
    by_contra! hlt
    have hlt_min : dirSubderiv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) <
        ((min 0 (dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) : ℝ) : EReal) := by
      rcases le_total 0 (dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) with h0 | h0
      · simpa only [min_eq_left h0, EReal.coe_zero] using hneg
      · simpa only [min_eq_right h0] using hlt
    obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt_min
    have hr_real : r < min 0 (dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) :=
      EReal.coe_lt_coe_iff.1 hr_lt
    have hr_neg : r < 0 := lt_of_lt_of_le hr_real (min_le_left _ _)
    have hr_dir : r < dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) :=
      lt_of_lt_of_le hr_real (min_le_right _ _)
    have hdir_le := dirDeriv_le_of_dirSubderiv_lt_of_lowerLevelSet (p := p) (c := c) hU_cvx hf_cont
      hf hlev hy hr_neg hr_gt
    linarith
  exact ⟨heq, EReal.coe_lt_coe_iff.1 (heq ▸ hneg)⟩

/-- **Theorem 3.6(i)**: assuming `IsGeodesicallyConvex U`,
global continuity `Continuous f` (`C(G)`), `HasLocalUniformLipschitzGradOn U L f`, and
`lowerLevelSet (ofRealFn f) (f x₀) ⊆ U` (without requiring `U ∈ 𝓝 x`), any
`y ∈ descentSetOn U (ofRealFn f) x` at `x ∈ lowerLevelSet (ofRealFn f) (f x₀)` satisfies small-step
strict decrease and Assumption 3.1(d) (`M = L / 2`) in `EReal` for every `σ ∈ Ioc 0 1` and
`lam ∈ Icc 0 1`. -/
theorem theorem36_part1_continuous_lev {U : Set G} {L : ℝ} {f : G → ℝ} {x₀ x y : G}
    (hU_cvx : IsGeodesicallyConvex U) (hf_cont : Continuous f)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hlev : lowerLevelSet (ofRealFn f) (f x₀) ⊆ U)
    (hx_lev : x ∈ lowerLevelSet (ofRealFn f) (f x₀))
    (hy : y ∈ descentSetOn U (ofRealFn f) x) :
    (0 < min 1
        (-dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) / (L * dist x y ^ 2)) ∧
      ∀ lam : ℝ, 0 < lam →
        lam ≤ min 1
          (-dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) / (L * dist x y ^ 2)) →
        f (uniqueGeodesic x y lam) < f x) ∧
      ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ lam ∈ Icc (0 : ℝ) 1,
        (ofRealFn f (uniqueGeodesic x y lam)).toEReal ≤
          (ofRealFn f x).toEReal +
            ((lam * σ : ℝ) : EReal) *
              dirSubderiv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) +
            ((lam ^ 2 * (L / 2) * dist x y ^ 2 : ℝ) : EReal) := by
  have hx_le : f x ≤ f x₀ := by
    have h := mem_lowerLevelSet_iff.1 hx_lev
    rwa [ofRealFn_apply, WithTop.coe_le_coe] at h
  have hlev_x : lowerLevelSet (ofRealFn f) (f x) ⊆ U := fun z hz ↦
    hlev (mem_lowerLevelSet_iff.2 ((mem_lowerLevelSet_iff.1 hz).trans (WithTop.coe_le_coe.2 hx_le)))
  obtain ⟨hyU, hyx, hnorm_neg⟩ := mem_descentSetOn_iff.1 hy
  have hdir_sub_neg : dirSubderiv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) < 0 := by
    rw [normDirSubderiv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint] at hnorm_neg
    have hpos : ((0 : ℝ) : EReal) < (dist x y : EReal) :=
      EReal.coe_lt_coe_iff.2 (dist_pos.2 hyx.symm)
    by_contra! hnn
    exact (not_le_of_gt hnorm_neg) (EReal.div_nonneg hnn hpos.le)
  obtain ⟨heq, hdir_neg⟩ := hf.dirSubderiv_eq_dirDeriv_of_neg_of_lowerLevelSet (p := p) (c := c)
    hU_cvx hf_cont hlev_x hyU hdir_sub_neg
  have hy_sm : y ∈ smoothDescentSetOn U f x := by
    refine mem_smoothDescentSetOn_iff.2 ⟨hyU, hyx, ?_⟩
    rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint]
    exact div_neg_of_neg_of_pos hdir_neg (dist_pos.2 hyx.symm)
  obtain ⟨_, ht_pos, hdec, hgrowth⟩ := theorem36_part1_smooth hf (hlev hx_lev) hy_sm
  refine ⟨⟨ht_pos, hdec⟩, fun σ hσ lam hlam ↦ ?_⟩
  rw [ofRealFn_apply, ofRealFn_apply, WithTop.toEReal_coe, WithTop.toEReal_coe,
    heq, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hgrowth σ hσ lam hlam

private lemma theorem36_suff_ereal_continuous_lev {U : Set G} {L : ℝ} {f : G → ℝ}
    {x y : ℕ → G} {lam : ℕ → ℝ}
    (hU_cvx : IsGeodesicallyConvex U) (hf_cont : Continuous f)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hlev : lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U)
    (hdec : ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty → f (x (k + 1)) < f (x k)) :
    ∃ M > (0 : ℝ), ∃ σ ∈ Ioc (0 : ℝ) 1,
      ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty →
        (ofRealFn f (x (k + 1))).toEReal ≤ (ofRealFn f (x k)).toEReal +
          ((lam k * σ : ℝ) : EReal) *
            dirSubderiv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) +
          ((lam k ^ 2 * M * dist (x k) (y k) ^ 2 : ℝ) : EReal) := by
  have hmono := bd_monotone_of_dec hbd hdec
  refine ⟨L / 2, half_pos (hasLocalUniformLipschitzGradOn_iff.1 hf).1,
    1, ⟨zero_lt_one, le_rfl⟩, fun k hk ↦ ?_⟩
  rcases isBDSequenceOn_iff.1 hbd k with ⟨hy, hlam, hnext⟩ | ⟨h_emp, _⟩
  · rw [hnext]
    have hx_lev : x k ∈ lowerLevelSet (ofRealFn f) (f (x 0)) :=
      mem_lowerLevelSet_iff.2 (by
        rw [ofRealFn_apply, WithTop.coe_le_coe]; exact hmono k)
    exact (theorem36_part1_continuous_lev (p := p) (c := c) hU_cvx hf_cont hf hlev hx_lev hy).2 1
      ⟨zero_lt_one, le_rfl⟩ (lam k) ⟨hlam.1.le, hlam.2⟩
  · obtain ⟨w, hw⟩ := hk; rw [h_emp] at hw; exact absurd hw (notMem_empty w)

private lemma theorem36_fin_dirSubderiv_nonneg_continuous_lev {U : Set G} {L : ℝ} {f : G → ℝ}
    {x y : ℕ → G} {lam : ℕ → ℝ} (hU_cvx : IsGeodesicallyConvex U) (hf_cont : Continuous f)
    (hx0 : x 0 ∈ U) (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hlev : lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U)
    (hdec : ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty → f (x (k + 1)) < f (x k))
    {xBar : G} (hconv : ConvergesFinitely x xBar) (h_emp : descentSetOn U (ofRealFn f) xBar = ∅) :
    ConvergesFinitelyOn U x xBar ∧
      ∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y') := by
  obtain ⟨K, hK⟩ := convergesFinitely_iff.1 hconv
  have hxBar_mem : xBar ∈ U := (hK K le_rfl) ▸ hbd.mem_of_isGeodesicallyConvex hU_cvx hx0 K
  have hfxBar : f xBar ≤ f (x 0) := (hK K le_rfl) ▸ bd_monotone_of_dec hbd hdec K
  have hlev_xBar : lowerLevelSet (ofRealFn f) (f xBar) ⊆ U := fun z hz ↦
    hlev (mem_lowerLevelSet_iff.2 ((mem_lowerLevelSet_iff.1 hz).trans
      (WithTop.coe_le_coe.2 hfxBar)))
  refine ⟨convergesFinitelyOn_iff.2 ⟨hxBar_mem, K, hK⟩, fun y' hy' ↦ ?_⟩
  rcases eq_or_ne y' xBar with rfl | hyx
  · rw [show CenteredGeodesic.ofEndpoint y' y' = CenteredGeodesic.trivial y' by ext; simp]
    exact hf.zero_le_dirSubderiv_trivial_of_lowerLevelSet (p := p) (c := c) hU_cvx hf_cont
      hlev_xBar
  · have hnot : y' ∉ descentSetOn U (ofRealFn f) xBar := by rw [h_emp]; exact notMem_empty y'
    have hnorm : 0 ≤ normDirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y') :=
      not_lt.1 fun hlt ↦ hnot (mem_descentSetOn_iff.2 ⟨hy', hyx, hlt⟩)
    rw [normDirSubderiv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint] at hnorm
    have hd_pos : 0 < dist xBar y' := dist_pos.2 hyx.symm
    generalize dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y') = d at hnorm ⊢
    induction d using EReal.rec with
    | bot =>
      rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.2 hd_pos) (EReal.coe_ne_top _)] at hnorm
      exact absurd hnorm (not_le_of_gt (EReal.bot_lt_coe 0))
    | coe r =>
      rw [← EReal.coe_div] at hnorm
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hnorm ⊢
      exact (div_nonneg_iff.1 hnorm).elim (fun h ↦ h.1)
        (fun h ↦ absurd hd_pos (not_lt_of_ge h.2))
    | top => exact le_top

/-- **Theorem 3.6(ii)**: constrained BD convergence under
`IsGeodesicallyConvex U`, `Continuous f` (`C(G)`), `HasLocalUniformLipschitzGradOn U L f`, and
`lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U` without assuming `U ∈ 𝓝 (x k)` or `IsOpen U`. -/
theorem theorem36_part2_continuous_lev {U : Set G} {L : ℝ} {f : G → ℝ} {x y : ℕ → G}
    {lam : ℕ → ℝ} (hU_cvx : IsGeodesicallyConvex U) (hf_cont : Continuous f)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hlev : lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U)
    (hbdd : ∃ fStar : ℝ, ∀ k : ℕ, fStar ≤ f (x k))
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k)))
    (hdec : ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty → f (x (k + 1)) < f (x k)) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, ConvergesFinitelyOn U x xBar ∧
          ∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y')) ∨
        (limsup (fun k ↦ normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  have hx0 : x 0 ∈ U := hlev (mem_lowerLevelSet_iff.2 (by simp [ofRealFn_apply]))
  obtain ⟨fStar, hfStar⟩ := hbdd
  have hlem := lemma32_proto_descent_on (by simp : x 0 ∈ effDom (ofRealFn f)) hbd
    ⟨fStar, fun k ↦ by rw [ofRealFn_apply, WithTop.coe_le_coe]; exact hfStar k⟩
    hsteps (fun k hk ↦ by rw [ofRealFn_apply, ofRealFn_apply, WithTop.coe_lt_coe]; exact hdec k hk)
    (theorem36_suff_ereal_continuous_lev (p := p) (c := c) hU_cvx hf_cont hbd hf hlev hdec)
  refine ⟨hlem.1, hlem.2.imp ?_ id⟩
  rintro ⟨xBar, hconv, _, h_emp, _⟩
  exact ⟨xBar, theorem36_fin_dirSubderiv_nonneg_continuous_lev (p := p) (c := c) hU_cvx hf_cont
    hx0 hbd hf hlev hdec hconv h_emp⟩

/-- Bounded-step refinement of **Theorem 3.6(ii)** under `Continuous f` and
`lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U`, adding `limsup dirSubderiv = 0` when
`dist (x k) (y k) ≤ R` for all `k`. -/
theorem theorem36_part2_limsup_dirSubderiv_eq_zero_of_bdd_continuous_lev
    {U : Set G} {L : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hU_cvx : IsGeodesicallyConvex U) (hf_cont : Continuous f)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hlev : lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U)
    (hbdd : ∃ fStar : ℝ, ∀ k : ℕ, fStar ≤ f (x k))
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k)))
    (hdec : ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty → f (x (k + 1)) < f (x k))
    (hbdd_step : ∃ R : ℝ, ∀ k : ℕ, dist (x k) (y k) ≤ R) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, ConvergesFinitelyOn U x xBar ∧
          ∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y')) ∨
        (limsup (fun k ↦ dirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          limsup (fun k ↦ normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  have hx0 : x 0 ∈ U := hlev (mem_lowerLevelSet_iff.2 (by simp [ofRealFn_apply]))
  obtain ⟨fStar, hfStar⟩ := hbdd
  have hlem := lemma32_limsup_dirSubderiv_eq_zero_on_of_bdd
    (by simp : x 0 ∈ effDom (ofRealFn f)) hbd
    ⟨fStar, fun k ↦ by rw [ofRealFn_apply, WithTop.coe_le_coe]; exact hfStar k⟩
    hsteps (fun k hk ↦ by rw [ofRealFn_apply, ofRealFn_apply, WithTop.coe_lt_coe]; exact hdec k hk)
    (theorem36_suff_ereal_continuous_lev (p := p) (c := c) hU_cvx hf_cont hbd hf hlev hdec)
    hbdd_step
  refine ⟨hlem.1, hlem.2.imp ?_ id⟩
  rintro ⟨xBar, hconv, _, h_emp, _⟩
  exact ⟨xBar, theorem36_fin_dirSubderiv_nonneg_continuous_lev (p := p) (c := c) hU_cvx hf_cont
    hx0 hbd hf hlev hdec hconv h_emp⟩

/-- Full small-step specialization of **Theorem 3.6** under `Continuous f` (`C(G)`) and
`lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U` (matching `LukPinYan_arxiv.tex` lines 629–637): small
step scalings `lam k ≤ -dirDeriv / (L * dist (x k) (y k) ^ 2)` automatically keep every iterate
`x k ∈ lowerLevelSet (ofRealFn f) (f (x 0))` and yield strict decrease and convergence. -/
theorem theorem36_part2_continuous_lev_small_steps
    {U : Set G} {L : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hU_cvx : IsGeodesicallyConvex U) (hf_cont : Continuous f)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hlev : lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U)
    (hbdd : ∃ fStar : ℝ, ∀ k : ℕ, fStar ≤ f (x k))
    (hlam_small : ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty →
      lam k ≤ -dirDeriv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) /
        (L * dist (x k) (y k) ^ 2))
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k))) :
    (∀ k : ℕ, x k ∈ lowerLevelSet (ofRealFn f) (f (x 0))) ∧
      Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, ConvergesFinitelyOn U x xBar ∧
          ∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y')) ∨
        (limsup (fun k ↦ normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  have hinv : ∀ k : ℕ, f (x k) ≤ f (x 0) ∧
      ((descentSetOn U (ofRealFn f) (x k)).Nonempty → f (x (k + 1)) < f (x k)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨le_rfl, fun hk ↦ ?_⟩
      rcases isBDSequenceOn_iff.1 hbd 0 with ⟨hy, hlam, hnext⟩ | ⟨h_emp, _⟩
      · rw [hnext]
        have hx0_lev : x 0 ∈ lowerLevelSet (ofRealFn f) (f (x 0)) :=
          mem_lowerLevelSet_iff.2 (by simp [ofRealFn_apply])
        exact (theorem36_part1_continuous_lev (p := p) (c := c) hU_cvx hf_cont hf hlev hx0_lev
          hy).1.2 (lam 0) hlam.1 (le_min hlam.2 (hlam_small 0 hk))
      · obtain ⟨w, hw⟩ := hk; rw [h_emp] at hw; exact absurd hw (notMem_empty w)
    | succ k ih =>
      have hk1_le : f (x (k + 1)) ≤ f (x 0) := by
        rcases isBDSequenceOn_iff.1 hbd k with ⟨hy, _, _⟩ | ⟨_, hnext⟩
        · exact (ih.2 ⟨y k, hy⟩).le.trans ih.1
        · exact hnext ▸ ih.1
      refine ⟨hk1_le, fun hk ↦ ?_⟩
      rcases isBDSequenceOn_iff.1 hbd (k + 1) with ⟨hy, hlam, hnext⟩ | ⟨h_emp, _⟩
      · rw [hnext]
        have hxk1_lev : x (k + 1) ∈ lowerLevelSet (ofRealFn f) (f (x 0)) :=
          mem_lowerLevelSet_iff.2 (by rw [ofRealFn_apply, WithTop.coe_le_coe]; exact hk1_le)
        exact (theorem36_part1_continuous_lev (p := p) (c := c) hU_cvx hf_cont hf hlev hxk1_lev
          hy).1.2 (lam (k + 1)) hlam.1 (le_min hlam.2 (hlam_small (k + 1) hk))
      · obtain ⟨w, hw⟩ := hk; rw [h_emp] at hw; exact absurd hw (notMem_empty w)
  refine ⟨fun k ↦ mem_lowerLevelSet_iff.2 (by
      rw [ofRealFn_apply, WithTop.coe_le_coe]; exact (hinv k).1),
    theorem36_part2_continuous_lev (p := p) (c := c) hU_cvx hf_cont hbd hf hlev hbdd hsteps
      fun k hk ↦ (hinv k).2 hk⟩

end Theorem36PUniform

end Theorem36

/-! ### 2. Theorem 1.1: Main Smooth Descent Summary -/

section Theorem11

private lemma global_argmin_of_argminOn_of_subset {G : Type*} {U : Set G} {f : G → ℝ} {xBar : G}
    (hxBar_on : xBar ∈ argminOn U (ofRealFn f))
    (harg_ne : (argmin (ofRealFn f)).Nonempty) (harg_sub : argmin (ofRealFn f) ⊆ U) :
    xBar ∈ argmin (ofRealFn f) := by
  obtain ⟨xStar, hxStar⟩ := harg_ne
  have hle : f xBar ≤ f xStar :=
    (mem_argminOn_ofRealFn_iff.1 hxBar_on).2 xStar (harg_sub hxStar)
  rw [mem_argmin_ofRealFn_iff] at hxStar ⊢
  exact fun z ↦ hle.trans (hxStar z)

private lemma theorem11_case1_lift {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {U : Set G} {f : G → ℝ} {x : ℕ → G}
    (harg_ne : (argmin (ofRealFn f)).Nonempty) (harg_gi : argmin (ofRealFn f) ⊆ geodesicInterior U)
    {xBar : G} (hconv : ConvergesFinitelyOn U x xBar)
    (hnonneg : ∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y')) :
    ∃ xBar' : G, ConvergesFinitelyOn U x xBar' ∧
      (∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar' (CenteredGeodesic.ofEndpoint xBar' y')) ∧
      (IsGeodesicallyConvexOn U (ofRealFn f) → xBar' ∈ argmin (ofRealFn f)) :=
  ⟨xBar, hconv, hnonneg, fun hcvx ↦ global_argmin_of_argminOn_of_subset
    (mem_argminOn_of_dirSubderiv_nonneg hcvx (convergesFinitelyOn_iff.1 hconv).1 (by simp)
      hnonneg)
    harg_ne (harg_gi.trans (geodesicInterior_subset U))⟩

variable {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]

/-- **Theorem 1.1** (interior-iterates form): convergence of
directional subderivatives for Basic Descent sequences under `argmin ⊆ geodesicInterior U`,
`HasLocalUniformLipschitzGradOn U L f`, and `∀ k, U ∈ 𝓝 (x k)`, including global minimality in
case `(i)` when `f` is geodesically convex on `U`. -/
theorem theorem11_main_summary_1 {U : Set G} {L : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hU_cvx : IsGeodesicallyConvex U) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hU_nhds : ∀ k : ℕ, U ∈ 𝓝 (x k))
    (harg_ne : (argmin (ofRealFn f)).Nonempty)
    (harg_gi : argmin (ofRealFn f) ⊆ geodesicInterior U)
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k)))
    (hdec : ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty → f (x (k + 1)) < f (x k)) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, ConvergesFinitelyOn U x xBar ∧
          (∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y')) ∧
          (IsGeodesicallyConvexOn U (ofRealFn f) → xBar ∈ argmin (ofRealFn f))) ∨
        (limsup (fun k ↦ normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  obtain ⟨xStar, hxStar⟩ := harg_ne
  have h36 := theorem36_part2_convergence (p := p) (c := c) hU_cvx hx0 hbd hf hU_nhds
    ⟨f xStar, fun k ↦ (mem_argmin_ofRealFn_iff.1 hxStar) (x k)⟩ hsteps hdec
  refine ⟨h36.1, h36.2.imp (fun h ↦ ?_) id⟩
  rcases h with ⟨xBar, hconv, hnonneg⟩
  exact theorem11_case1_lift ⟨xStar, hxStar⟩ harg_gi hconv hnonneg

/-- Bounded-step refinement of **Theorem 1.1** adding `limsup dirSubderiv = 0` when
`dist (x k) (y k) ≤ R` for all `k`. -/
theorem theorem11_main_summary_1_limsup_dirSubderiv_of_bdd
    {U : Set G} {L : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hU_cvx : IsGeodesicallyConvex U) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hU_nhds : ∀ k : ℕ, U ∈ 𝓝 (x k))
    (harg_ne : (argmin (ofRealFn f)).Nonempty)
    (harg_gi : argmin (ofRealFn f) ⊆ geodesicInterior U)
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k)))
    (hdec : ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty → f (x (k + 1)) < f (x k))
    (hbdd_step : ∃ R : ℝ, ∀ k : ℕ, dist (x k) (y k) ≤ R) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, ConvergesFinitelyOn U x xBar ∧
          (∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y')) ∧
          (IsGeodesicallyConvexOn U (ofRealFn f) → xBar ∈ argmin (ofRealFn f))) ∨
        (limsup (fun k ↦ dirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          limsup (fun k ↦ normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  obtain ⟨xStar, hxStar⟩ := harg_ne
  have h36 := theorem36_part2_limsup_dirSubderiv_eq_zero_of_bdd (p := p) (c := c) hU_cvx hx0 hbd
    hf hU_nhds ⟨f xStar, fun k ↦ (mem_argmin_ofRealFn_iff.1 hxStar) (x k)⟩ hsteps hdec hbdd_step
  refine ⟨h36.1, h36.2.imp (fun h ↦ ?_) id⟩
  rcases h with ⟨xBar, hconv, hnonneg⟩
  exact theorem11_case1_lift ⟨xStar, hxStar⟩ harg_gi hconv hnonneg

/-- Open-set specialization of **Theorem 1.1** where small step
scalings `lam k ≤ -dirDeriv / (L * dist (x k) (y k) ^ 2)` replace explicit
`f (x (k + 1)) < f (x k)`. -/
theorem theorem11_main_summary_1_of_isOpen {U : Set G} {L : ℝ} {f : G → ℝ} {x y : ℕ → G}
    {lam : ℕ → ℝ} (hU_cvx : IsGeodesicallyConvex U) (hU_open : IsOpen U) (hx0 : x 0 ∈ U)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (harg_ne : (argmin (ofRealFn f)).Nonempty)
    (harg_gi : argmin (ofRealFn f) ⊆ geodesicInterior U)
    (hlam_small : ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty →
      lam k ≤ -dirDeriv (ofRealFn f) (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) /
        (L * dist (x k) (y k) ^ 2))
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k))) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, ConvergesFinitelyOn U x xBar ∧
          (∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y')) ∧
          (IsGeodesicallyConvexOn U (ofRealFn f) → xBar ∈ argmin (ofRealFn f))) ∨
        (limsup (fun k ↦ normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  obtain ⟨xStar, hxStar⟩ := harg_ne
  have h36 := theorem36_part2_of_isOpen_small_steps (p := p) (c := c) hU_cvx hU_open hx0 hbd hf
    ⟨f xStar, fun k ↦ (mem_argmin_ofRealFn_iff.1 hxStar) (x k)⟩ hlam_small hsteps
  refine ⟨h36.1, h36.2.imp (fun h ↦ ?_) id⟩
  rcases h with ⟨xBar, hconv, hnonneg⟩
  exact theorem11_case1_lift ⟨xStar, hxStar⟩ harg_gi hconv hnonneg

/-- **Theorem 1.1** under global continuity `Continuous f` (`C(G)`) and level-set containment
`lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U` without requiring `U ∈ 𝓝 (x k)` or `IsOpen U`. -/
theorem theorem11_main_summary_1_continuous_lev {U : Set G} {L : ℝ} {f : G → ℝ} {x y : ℕ → G}
    {lam : ℕ → ℝ} (hU_cvx : IsGeodesicallyConvex U) (hf_cont : Continuous f)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hlev : lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U)
    (harg_ne : (argmin (ofRealFn f)).Nonempty)
    (harg_gi : argmin (ofRealFn f) ⊆ geodesicInterior U)
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k)))
    (hdec : ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty → f (x (k + 1)) < f (x k)) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, ConvergesFinitelyOn U x xBar ∧
          (∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y')) ∧
          (IsGeodesicallyConvexOn U (ofRealFn f) → xBar ∈ argmin (ofRealFn f))) ∨
        (limsup (fun k ↦ normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  obtain ⟨xStar, hxStar⟩ := harg_ne
  have h36 := theorem36_part2_continuous_lev (p := p) (c := c) hU_cvx hf_cont hbd hf hlev
    ⟨f xStar, fun k ↦ (mem_argmin_ofRealFn_iff.1 hxStar) (x k)⟩ hsteps hdec
  refine ⟨h36.1, h36.2.imp (fun h ↦ ?_) id⟩
  rcases h with ⟨xBar, hconv, hnonneg⟩
  exact theorem11_case1_lift ⟨xStar, hxStar⟩ harg_gi hconv hnonneg

/-- Bounded-step refinement of `theorem11_main_summary_1_continuous_lev` adding
`limsup dirSubderiv = 0` when `dist (x k) (y k) ≤ R` for all `k`. -/
theorem theorem11_main_summary_1_continuous_lev_limsup_dirSubderiv_of_bdd
    {U : Set G} {L : ℝ} {f : G → ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hU_cvx : IsGeodesicallyConvex U) (hf_cont : Continuous f)
    (hbd : IsBDSequenceOn U (ofRealFn f) x y lam)
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hlev : lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U)
    (harg_ne : (argmin (ofRealFn f)).Nonempty)
    (harg_gi : argmin (ofRealFn f) ⊆ geodesicInterior U)
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k)))
    (hdec : ∀ k : ℕ, (descentSetOn U (ofRealFn f) (x k)).Nonempty → f (x (k + 1)) < f (x k))
    (hbdd_step : ∃ R : ℝ, ∀ k : ℕ, dist (x k) (y k) ≤ R) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, ConvergesFinitelyOn U x xBar ∧
          (∀ y' ∈ U, 0 ≤ dirSubderiv (ofRealFn f) xBar (CenteredGeodesic.ofEndpoint xBar y')) ∧
          (IsGeodesicallyConvexOn U (ofRealFn f) → xBar ∈ argmin (ofRealFn f))) ∨
        (limsup (fun k ↦ dirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          limsup (fun k ↦ normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv (ofRealFn f) (x k)
            (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  obtain ⟨xStar, hxStar⟩ := harg_ne
  have h36 := theorem36_part2_limsup_dirSubderiv_eq_zero_of_bdd_continuous_lev (p := p) (c := c)
    hU_cvx hf_cont hbd hf hlev ⟨f xStar, fun k ↦ (mem_argmin_ofRealFn_iff.1 hxStar) (x k)⟩
    hsteps hdec hbdd_step
  refine ⟨h36.1, h36.2.imp (fun h ↦ ?_) id⟩
  rcases h with ⟨xBar, hconv, hnonneg⟩
  exact theorem11_case1_lift ⟨xStar, hxStar⟩ harg_gi hconv hnonneg

/-- Joint satisfiability witness for **Theorem 3.6(ii)** and **Theorem 1.1** (`EuclideanSpace ℝ
(Fin 2)` with `U = univ` and `f v = ‖v‖ ^ 2`): both a non-terminating bounded-step BD trajectory
(satisfying case `(ii)`) and a finitely terminating convex BD trajectory (satisfying case `(i)`
with `xBar ∈ argmin (ofRealFn f)`) exist under all hypotheses simultaneously. -/
theorem theorem11_joint_satisfiability_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ ‖v‖ ^ 2
    (∃ x y : ℕ → EuclideanSpace ℝ (Fin 2), ∃ lam : ℕ → ℝ,
      IsGeodesicallyConvex (univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
        x 0 ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsBDSequenceOn univ (ofRealFn f) x y lam ∧
        HasLocalUniformLipschitzGradOn univ 2 f ∧
        (∀ k : ℕ, (univ : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝 (x k)) ∧
        (argmin (ofRealFn f)).Nonempty ∧
        argmin (ofRealFn f) ⊆ geodesicInterior univ ∧
        (¬ ∃ xBar, ConvergesFinitely x xBar) ∧
        ((¬ ∃ xBar, ConvergesFinitely x xBar) →
          Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
            ¬ Summable (fun k ↦ lam k * dist (x k) (y k))) ∧
        (∀ k : ℕ, (descentSetOn univ (ofRealFn f) (x k)).Nonempty → f (x (k + 1)) < f (x k)) ∧
        (∃ R : ℝ, ∀ k : ℕ, dist (x k) (y k) ≤ R)) ∧
    (∃ x y : ℕ → EuclideanSpace ℝ (Fin 2), ∃ lam : ℕ → ℝ,
      IsBDSequenceOn univ (ofRealFn f) x y lam ∧
        IsGeodesicallyConvexOn univ (ofRealFn f) ∧
        (∀ k : ℕ, (descentSetOn univ (ofRealFn f) (x k)).Nonempty → f (x (k + 1)) < f (x k)) ∧
        ∃ xBar : EuclideanSpace ℝ (Fin 2), ConvergesFinitelyOn univ x xBar ∧
          xBar ∈ argmin (ofRealFn f)) := by
  intro f
  obtain ⟨x, y, lam, _, hlip, harg_ne, harg_gi, hbd, hnot_conv, hdist_y, hsum_sq, hnot_sum,
    hf_dec, _, _⟩ := lemma32_bounded_step_limsup_counterexample
  refine ⟨⟨x, y, lam, isGeodesicallyConvex_univ, mem_univ _, isBDSequence_iff.1 hbd, hlip,
    fun _ ↦ Filter.univ_mem, harg_ne, harg_gi, hnot_conv, fun _ ↦ ⟨hsum_sq, hnot_sum⟩,
    fun k _ ↦ hf_dec k, ⟨1, fun k ↦ (hdist_y k).le⟩⟩, ?_⟩
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let xf : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then x₁ else 0
  let yf : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let lamf : ℕ → ℝ := fun _ ↦ 1
  have hf_eq : f = fun v : EuclideanSpace ℝ (Fin 2) ↦ dist v 0 ^ (2 : ℝ) := by
    ext v; rw [dist_zero_right, Real.rpow_two]
  have hf_cvx : IsGeodesicallyConvexOn univ (ofRealFn f) := by
    have hsc := (IsPUniformlyConvexMetricSpace.isStronglyGeodesicallyConvexOn_dist_rpow
      (p := 2) (c := 2) (0 : EuclideanSpace ℝ (Fin 2))).isGeodesicallyConvexOn (by norm_num)
    simpa only [ofRealFn_def, hf_eq] using hsc
  have hx₁_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ x₁ := fun h ↦ by
    have h0 := congrArg (· 0) h; simp [x₁] at h0
  have hdesc_0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ descentSetOn univ (ofRealFn f) x₁ := by
    refine mem_descentSetOn_iff.2 ⟨mem_univ _, hx₁_ne, ?_⟩
    have hdiff := hlip.isDirDiffAt_of_mem_nhds (p := 2) (c := 2) Filter.univ_mem
      (CenteredGeodesic.ofEndpoint x₁ 0)
    have hrad :
        HasDerivWithinAt (fun t ↦ f (CenteredGeodesic.ofEndpoint x₁ 0 t)) (-2) (Ioi 0) 0 := by
      have hg : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2) 0 := by
        simpa using
          (((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' 0)).fun_pow 2).congr_deriv
            (by ring)
      refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        rw [CenteredGeodesic.ofEndpoint_apply, uniqueGeodesic_eq_lineMap x₁ 0 ⟨ht.1.le, ht.2.le⟩]
        simp only [f, smul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hx1_norm : ‖x₁‖ ^ 2 = 1 := by rw [euc2_norm_sq_eq]; simp [x₁]
        rw [hx1_norm, mul_one]
      · rw [(CenteredGeodesic.ofEndpoint x₁ 0).apply_zero]; simp [f, euc2_norm_sq_eq, x₁]
    have hd1 : dist x₁ (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by
      rw [euc2_dist_eq]; norm_num [x₁]
    rw [hdiff.normDirSubderiv_eq, normDirDeriv_def, CenteredGeodesic.apply_zero,
      CenteredGeodesic.apply_one, CenteredGeodesic.endpoint_ofEndpoint,
      (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi hrad).2, hd1, div_one]
    exact EReal.coe_lt_coe_iff.2 (by norm_num)
  have hzero_min : (0 : EuclideanSpace ℝ (Fin 2)) ∈ argmin (ofRealFn f) :=
    mem_argmin_ofRealFn_iff.2 fun v ↦ by simp [f]
  have hdesc_empty : descentSetOn univ (ofRealFn f) (0 : EuclideanSpace ℝ (Fin 2)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro v hv
    have hnd := (mem_descentSetOn_iff.1 hv).2.2
    have hnonneg : 0 ≤ normDirSubderiv (ofRealFn f) 0 (CenteredGeodesic.ofEndpoint 0 v) := by
      have hsub := ((mem_argmin_imp_isLocalMinimizer hzero_min).dirSubderiv_nonneg v)
      rw [normDirSubderiv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
        CenteredGeodesic.endpoint_ofEndpoint]
      exact EReal.div_nonneg hsub (EReal.coe_nonneg.2 dist_nonneg)
    exact (not_le_of_gt hnd) hnonneg
  have hbdf : IsBDSequenceOn univ (ofRealFn f) xf yf lamf := isBDSequenceOn_iff.2 fun k ↦ by
    cases k with
    | zero =>
      refine Or.inl ⟨hdesc_0, ⟨zero_lt_one, le_rfl⟩, ?_⟩
      simp [xf, yf, lamf, uniqueGeodesic_one]
    | succ k => exact Or.inr ⟨by simpa [xf] using hdesc_empty, rfl⟩
  refine ⟨xf, yf, lamf, hbdf, hf_cvx, fun k hk ↦ ?_, 0, convergesFinitelyOn_iff.2
    ⟨mem_univ _, 1, fun k hk1 ↦ by dsimp only [xf]; split_ifs <;> [omega; rfl]⟩, hzero_min⟩
  cases k with
  | zero => simp [xf, f, euc2_norm_sq_eq, x₁]
  | succ k =>
    simp only [xf, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hdesc_empty] at hk
    obtain ⟨w, hw⟩ := hk; exact absurd hw (notMem_empty w)

end Theorem11

end Papers.arxiv_2607_20677
