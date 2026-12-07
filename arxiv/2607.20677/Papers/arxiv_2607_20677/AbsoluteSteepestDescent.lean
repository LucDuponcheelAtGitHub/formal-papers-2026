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

public import Papers.arxiv_2607_20677.AlmostSteepestDescent

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Absolute-Error Almost Steepest Descent (Theorem 4.7 and Remark 4.8)

Absolute-error Section 4.2 convergence theory (`Theorem 4.7`, and
`Remark 4.8`) of `arXiv:2607.20677v1` (*First-Order Analysis of Optimization in Uniformly Convex
Metric Spaces: Directional Subderivatives and Basic Descent* by D. Russell Luke, Titus Pinta, and
Qinyu Yan), formalized under standard Lean axioms inside `namespace Papers.arxiv_2607_20677`.

## Main declarations

- **Theorem 4.7**: `theorem47_abs_error_step`, `theorem47_almost_steepest_absolute`,
  `theorem47_almost_steepest_absolute_next_nonempty`,
  `theorem47_finite_termination_to_neighborhood`,
  `theorem47_exists_almost_steepest_absolute_sequence_of_policy`,
  `theorem47_exists_almost_steepest_absolute_sequence`.
- **Remark 4.8 & combined threshold/strongly-convex guarantees**:
  `remark48_exists_threshold_close_to_eps`, `remark48_strongly_convex_abs_error`,
  `theorem47_remark48_absolute_neighborhood`,
  `theorem47_remark48_exists_absolute_neighborhood_sequence_of_policy`,
  `theorem47_remark48_exists_absolute_neighborhood_sequence`.

## Source correspondence

In `LukPinYan_arxiv.tex` (`arXiv:2607.20677v1`):
- Theorem 4.7 (Eq. (46)–(48), lines 1052–1107):
  `theorem47_abs_error_step`, `theorem47_almost_steepest_absolute`,
  `theorem47_almost_steepest_absolute_next_nonempty`,
  `theorem47_finite_termination_to_neighborhood`,
  `theorem47_exists_almost_steepest_absolute_sequence_of_policy`,
  `theorem47_exists_almost_steepest_absolute_sequence`.
- Remark 4.8 (lines 1108–1118): `remark48_exists_threshold_close_to_eps`,
  `remark48_strongly_convex_abs_error`, `theorem47_remark48_absolute_neighborhood`,
  `theorem47_remark48_exists_absolute_neighborhood_sequence_of_policy`,
  `theorem47_remark48_exists_absolute_neighborhood_sequence`.

## Formalization notes

Theorem 4.7 is parameterized by any stopping threshold `s^* > ε` (which can be chosen arbitrarily
close to `ε` via Remark 4.8 for `p ∈ (1, 2]`), with finite termination to `|D|f(x^K) < s^*`
ensured by boundedness below on the initial sublevel set; see `## Formalization Notes` in
`Papers/arxiv_2607_20677/README.md`.
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology ENNReal

section Helpers

private lemma exists_delta_for_abs_error {p L ρ ε sStar Dbar : ℝ} (hp1 : 1 < p) (hL : 0 < L)
    (hρ : 0 < ρ) (hε : 0 < ε) (hsStar : ε < sStar) :
    ∃ δ_ε > (0 : ℝ), ∀ δ ≥ δ_ε, ∀ s ∈ Icc sStar Dbar,
      ((2 + L) / (2 * Real.sqrt δ)) * s ^ (1 / (p - 1)) ≤ s - ε ∧
      ((2 + L) / (2 * ρ * δ)) * (s ^ (2 / (p - 1)) / (s - ε)) ≤ 1 := by
  have hq1_pos : 0 < 1 / (p - 1) := div_pos one_pos (sub_pos.2 hp1)
  have hq2_pos : 0 < 2 / (p - 1) := div_pos two_pos (sub_pos.2 hp1)
  let D1 : ℝ := max Dbar sStar
  have hsε_pos : 0 < sStar - ε := sub_pos.2 hsStar
  have hsStar_pos : 0 < sStar := hε.trans hsStar
  have hD1_pos : 0 < D1 := hsStar_pos.trans_le (le_max_right _ _)
  let A : ℝ := (2 + L) * D1 ^ (1 / (p - 1)) / (2 * (sStar - ε))
  let B : ℝ := ((2 + L) / (2 * ρ)) * (D1 ^ (2 / (p - 1)) / (sStar - ε))
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  refine ⟨max (A ^ 2) B, lt_max_of_lt_left (sq_pos_of_pos hA), fun δ hδ s hs ↦ ?_⟩
  have hδA : A ^ 2 ≤ δ := (le_max_left _ _).trans hδ
  have hδB : B ≤ δ := (le_max_right _ _).trans hδ
  have hδ_pos : 0 < δ := hB.trans_le hδB
  have hs_pos : 0 < s := hsStar_pos.trans_le hs.1
  have hsD1 : s ≤ D1 := hs.2.trans (le_max_left _ _)
  refine ⟨?_, ?_⟩
  · have hsqrt : A ≤ Real.sqrt δ := by
      rw [← Real.sqrt_sq hA.le]
      exact Real.sqrt_le_sqrt hδA
    have h_coeff : (2 + L) / (2 * Real.sqrt δ) ≤ (sStar - ε) / D1 ^ (1 / (p - 1)) := by
      have h1 : (2 + L) * D1 ^ (1 / (p - 1)) ≤ 2 * (sStar - ε) * Real.sqrt δ := by
        have := mul_le_mul_of_nonneg_left hsqrt (by positivity : (0 : ℝ) ≤ 2 * (sStar - ε))
        refine this.trans_eq' ?_
        dsimp only [A]; field_simp [hsε_pos.ne']
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hD1_pos _)]
      linarith
    have hpow : s ^ (1 / (p - 1)) ≤ D1 ^ (1 / (p - 1)) :=
      Real.rpow_le_rpow hs_pos.le hsD1 hq1_pos.le
    calc ((2 + L) / (2 * Real.sqrt δ)) * s ^ (1 / (p - 1))
        ≤ ((sStar - ε) / D1 ^ (1 / (p - 1))) * D1 ^ (1 / (p - 1)) :=
          mul_le_mul h_coeff hpow (Real.rpow_nonneg hs_pos.le _) (by positivity)
      _ = sStar - ε := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hD1_pos _).ne'
      _ ≤ s - ε := sub_le_sub_right hs.1 ε
  · have hpow2 : s ^ (2 / (p - 1)) ≤ D1 ^ (2 / (p - 1)) :=
      Real.rpow_le_rpow hs_pos.le hsD1 hq2_pos.le
    have hden : sStar - ε ≤ s - ε := sub_le_sub_right hs.1 ε
    have hfrac : s ^ (2 / (p - 1)) / (s - ε) ≤ D1 ^ (2 / (p - 1)) / (sStar - ε) :=
      div_le_div₀ (Real.rpow_nonneg hD1_pos.le _) hpow2 hsε_pos hden
    calc ((2 + L) / (2 * ρ * δ)) * (s ^ (2 / (p - 1)) / (s - ε))
        ≤ ((2 + L) / (2 * ρ * δ)) * (D1 ^ (2 / (p - 1)) / (sStar - ε)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = B / δ := by dsimp only [B]; ring
      _ ≤ 1 := (div_le_one hδ_pos).2 hδB

private lemma abs_error_step_of_bounds
    {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {L ρ δ ε sStar : ℝ} {f : G → ℝ} {x0 x y : G}
    (hf : HasLocalUniformLipschitzGradOn U L f) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hball : closedBall x ρ ⊆ geodesicInterior U) (hxV : x ∈ lowerLevelSet (ofRealFn f) (f x0))
    (hy : y ∈ smoothDescentSetOn U f x) (hε : 0 < ε) (hsStar : ε < sStar)
    (hdist : dist x y = ρ) (habs : steepestAbsError f x y ≤ ε)
    (hs_ge : sStar ≤ steepnessReal f x)
    (hb1 : ((2 + L) / (2 * Real.sqrt δ)) * steepnessReal f x ^ (1 / (p - 1)) ≤
      steepnessReal f x - ε)
    (hb2 : ((2 + L) / (2 * ρ * δ)) *
      (steepnessReal f x ^ (2 / (p - 1)) / (steepnessReal f x - ε)) ≤ 1) :
    (admissibleStepInterval p L δ f x y).Nonempty ∧
      ∀ lam ∈ admissibleStepInterval p L δ f x y,
        let xPlus := uniqueGeodesic x y lam
        f xPlus - f x ≤ -(1 / δ) * steepnessReal f x ^ (2 / (p - 1)) ∧
          f xPlus < f x ∧
          xPlus ∈ lowerLevelSet (ofRealFn f) (f x0) ∧
          dist x xPlus ≤ (1 / Real.sqrt δ) * steepnessReal f x ^ (1 / (p - 1)) := by
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1
  obtain ⟨_, hyx, _⟩ := mem_smoothDescentSetOn_iff.1 hy
  have hxU : x ∈ U := geodesicInterior_subset U (hball (mem_closedBall_self hρ.le))
  have hs_pos : 0 < steepnessReal f x := (hε.trans hsStar).trans_le hs_ge
  have hsε_pos : 0 < steepnessReal f x - ε := sub_pos.2 (hsStar.trans_le hs_ge)
  set eps_x := steepestAbsError f x y
  have hnorm_eq : normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) =
      -(steepnessReal f x - eps_x) := by
    dsimp only [eps_x]; rw [steepestAbsError_def]; ring
  have hs_eps_ge : steepnessReal f x - ε ≤ steepnessReal f x - eps_x := sub_le_sub_left habs _
  have hle_beta : stepAlpha p L δ f x y ≤ stepBeta p δ f x y := by
    rw [prop41_stepAlpha_le_stepBeta_iff hy hδ, hnorm_eq]
    linarith
  have halpha_pos : 0 < stepAlpha p L δ f x y :=
    (prop41_stepAlpha_pos_of_steepness_pos hL hδ hy hs_pos).1
  have halpha_le_one : stepAlpha p L δ f x y ≤ 1 := by
    rw [stepAlpha_def, dirDeriv_eq_normDirDeriv_mul_dist_of_ne f hyx, hnorm_eq, hdist]
    have hseps_pos : 0 < steepnessReal f x - eps_x := hsε_pos.trans_le hs_eps_ge
    have hEq : -((2 + L) / (2 * δ)) *
        (steepnessReal f x ^ (2 / (p - 1)) / (-(steepnessReal f x - eps_x) * ρ)) =
        ((2 + L) / (2 * ρ * δ)) *
          (steepnessReal f x ^ (2 / (p - 1)) / (steepnessReal f x - eps_x)) := by
      field_simp [hδ.ne', hseps_pos.ne', hρ.ne']
    rw [hEq]
    have hdiv : steepnessReal f x ^ (2 / (p - 1)) / (steepnessReal f x - eps_x) ≤
        steepnessReal f x ^ (2 / (p - 1)) / (steepnessReal f x - ε) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hs_pos.le _) hsε_pos hs_eps_ge
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans hb2
  have hne : (admissibleStepInterval p L δ f x y).Nonempty :=
    ⟨stepAlpha p L δ f x y, mem_admissibleStepInterval_iff.2
      ⟨⟨halpha_pos, halpha_le_one⟩, le_rfl, hle_beta⟩⟩
  exact ⟨hne, fun _ hlam ↦ admissibleStepInterval_step_bounds hf hxU hxV hy hδ hs_pos hlam⟩

private lemma theorem47_finite_horizon_of_bounds
    {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {L ρ ε sStar Dbar δ : ℝ} {f : G → ℝ} (x0 : G)
    (hf : HasLocalUniformLipschitzGradOn U L f) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hsteep_bdd : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0),
      steepness f x ≠ ⊤ ∧ steepnessReal f x ≤ Dbar)
    (hε : 0 < ε) (hsStar : ε < sStar) (hδ : 0 < δ)
    (hbounds : ∀ s ∈ Icc sStar Dbar,
      ((2 + L) / (2 * Real.sqrt δ)) * s ^ (1 / (p - 1)) ≤ s - ε ∧
      ((2 + L) / (2 * ρ * δ)) * (s ^ (2 / (p - 1)) / (s - ε)) ≤ 1)
    {K : ℕ} {x y : ℕ → G} {lam rSeq : ℕ → ℝ} (hx0 : x 0 = x0)
    (hsteps : ∀ k < K, rSeq k ∈ Ioc (0 : ℝ) 1 ∧
      y k ∈ smoothDescentSetOn U f (x k) ∧
      IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
      steepestAbsError f (x k) (y k) ≤ ε ∧
      sStar ≤ steepnessReal f (x k) ∧
      lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
      x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) :
    (∀ k ≤ K, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ x k ∈ geodesicInterior U) ∧
      (∀ k < K, (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
        steepness f (x k) ≠ ⊤ ∧
        f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ∧
        dist (x k) (x (k + 1)) ≤ (1 / Real.sqrt δ) * steepnessReal f (x k) ^ (1 / (p - 1))) ∧
      (∀ {C_U : ℝ} {xStar : G}, xStar ∈ argminOn U (ofRealFn f) →
        IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xStar →
        f (x K) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ K) := by
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hinv_V : ∀ k ≤ K, x k ∈ lowerLevelSet (ofRealFn f) (f x0) := by
    intro k hk
    induction k with
    | zero => rw [hx0]; simp
    | succ k ih =>
      have hkK : k < K := hk
      have hxkV : x k ∈ lowerLevelSet (ofRealFn f) (f x0) := ih hkK.le
      obtain ⟨_, hy, hrel, habs, hs_ge, hlam, hx_next⟩ := hsteps k hkK
      obtain ⟨_, hs_le⟩ := hsteep_bdd (x k) hxkV
      obtain ⟨hdist, _, _⟩ := isRelApproxSteepestStep_iff.1 hrel
      obtain ⟨hb1, hb2⟩ := hbounds (steepnessReal f (x k)) ⟨hs_ge, hs_le⟩
      obtain ⟨_, hres⟩ := abs_error_step_of_bounds (p := p) (c := c) hf hρ hδ
        (hball (x k) hxkV) hxkV hy hε hsStar hdist habs hs_ge hb1 hb2
      rw [hx_next]
      exact (hres (lam k) hlam).2.2.1
  have hgi : ∀ k ≤ K, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ x k ∈ geodesicInterior U :=
    fun k hk ↦ ⟨hinv_V k hk, hball (x k) (hinv_V k hk) (mem_closedBall_self hρ.le)⟩
  have hstep_res (k : ℕ) (hk : k < K) :
      (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
      steepness f (x k) ≠ ⊤ ∧
      f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ∧
      dist (x k) (x (k + 1)) ≤ (1 / Real.sqrt δ) * steepnessReal f (x k) ^ (1 / (p - 1)) := by
    have hxkV := hinv_V k hk.le
    obtain ⟨_, hy, hrel, habs, hs_ge, hlam, hx_next⟩ := hsteps k hk
    obtain ⟨hfin, hs_le⟩ := hsteep_bdd (x k) hxkV
    obtain ⟨hdist, _, _⟩ := isRelApproxSteepestStep_iff.1 hrel
    obtain ⟨hb1, hb2⟩ := hbounds (steepnessReal f (x k)) ⟨hs_ge, hs_le⟩
    obtain ⟨hadm, hres⟩ := abs_error_step_of_bounds (p := p) (c := c) hf hρ hδ
      (hball (x k) hxkV) hxkV hy hε hsStar hdist habs hs_ge hb1 hb2
    obtain ⟨hdec, _, _, hdist_le⟩ := hres (lam k) hlam
    exact ⟨hadm, hfin, by rwa [hx_next], by rwa [hx_next]⟩
  refine ⟨hgi, hstep_res, fun {C_U xStar} hxStar hPL ↦ ?_⟩
  have hxStar_V : xStar ∈ lowerLevelSet (ofRealFn f) (f x0) := by
    simp only [lowerLevelSet_ofRealFn, mem_ofPred_eq]
    exact (mem_argminOn_ofRealFn_iff.1 hxStar).2 x0 (geodesicInterior_subset U
      (hball x0 (by simp) (mem_closedBall_self hρ.le)))
  have hxStar_gi : xStar ∈ argminOn (geodesicInterior U) (ofRealFn f) :=
    mem_argminOn_ofRealFn_iff.2 ⟨hball xStar hxStar_V (mem_closedBall_self hρ.le),
      fun z hz ↦ (mem_argminOn_ofRealFn_iff.1 hxStar).2 z (geodesicInterior_subset U hz)⟩
  have hval := value_convergence_bounded_steps hp1 hxStar_gi hPL hδ
    (fun k hk ↦ (hgi k hk).2) (fun k hk ↦ ⟨(hstep_res k hk).2.1, (hstep_res k hk).2.2.1⟩)
    K le_rfl
  rwa [minValOn_eq_of_mem_argminOn hxStar_gi, ← minValOn_eq_of_mem_argminOn hxStar] at hval

private lemma theorem47_finite_termination_of_bounds
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ ε sStar Dbar δ : ℝ} {f : G → ℝ}
    (x0 : G) (hf : HasLocalUniformLipschitzGradOn U L f) (hle : IsLevelBounded (ofRealFn f))
    (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hsteep_bdd : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0),
      steepness f x ≠ ⊤ ∧ steepnessReal f x ≤ Dbar)
    (hε : 0 < ε) (hsStar : ε < sStar) (hδ : 0 < δ)
    (hbounds : ∀ s ∈ Icc sStar Dbar,
      ((2 + L) / (2 * Real.sqrt δ)) * s ^ (1 / (p - 1)) ≤ s - ε ∧
      ((2 + L) / (2 * ρ * δ)) * (s ^ (2 / (p - 1)) / (s - ε)) ≤ 1)
    {x y : ℕ → G} {lam rSeq : ℕ → ℝ} (hx0 : x 0 = x0)
    (hstep : ∀ k : ℕ, sStar ≤ steepnessReal f (x k) →
      rSeq k ∈ Ioc (0 : ℝ) 1 ∧
      y k ∈ smoothDescentSetOn U f (x k) ∧
      IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
      steepestAbsError f (x k) (y k) ≤ ε ∧
      lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
      x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) :
    ∃ K : ℕ,
      steepnessReal f (x K) < sStar ∧
      (∀ k < K, sStar ≤ steepnessReal f (x k)) ∧
      (∀ k ≤ K, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ x k ∈ geodesicInterior U) ∧
      (∀ k < K, (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
        steepness f (x k) ≠ ⊤ ∧
        f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ∧
        dist (x k) (x (k + 1)) ≤ (1 / Real.sqrt δ) * steepnessReal f (x k) ^ (1 / (p - 1))) ∧
      (∀ {C_U : ℝ} {xStar : G}, xStar ∈ argminOn U (ofRealFn f) →
        IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xStar →
        f (x K) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ K) := by
  classical
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  obtain ⟨m, hm⟩ := lowerLevelSet_bddBelow_of_closedBall_gi x0 hf hle hρ hball
  have hex : ∃ k : ℕ, steepnessReal f (x k) < sStar := by
    by_contra hnone
    push Not at hnone
    have hrun (K : ℕ) := theorem47_finite_horizon_of_bounds (p := p) (c := c) x0 hf hρ hball
      hsteep_bdd hε hsStar hδ hbounds (K := K) hx0 fun k _ ↦ by
        obtain ⟨hr, hy, hrel, habs, hlam, hx_next⟩ := hstep k (hnone k)
        exact ⟨hr, hy, hrel, habs, hnone k, hlam, hx_next⟩
    set step_dec : ℝ := (1 / δ) * sStar ^ (2 / (p - 1))
    have hsStar_pos : 0 < sStar := hε.trans hsStar
    have hdec_pos : 0 < step_dec := by
      dsimp only [step_dec]
      exact mul_pos (div_pos one_pos hδ) (Real.rpow_pos_of_pos hsStar_pos _)
    have htele (K : ℕ) : f (x K) ≤ f x0 - (K : ℝ) * step_dec := by
      induction K with
      | zero => simp [hx0]
      | succ K ih =>
        have hK := (hrun (K + 1)).2.1 K (Nat.lt_succ_self K) |>.2.2.1
        have hpow : sStar ^ (2 / (p - 1)) ≤ steepnessReal f (x K) ^ (2 / (p - 1)) :=
          Real.rpow_le_rpow hsStar_pos.le (hnone K) (div_pos two_pos (sub_pos.2 hp1)).le
        have hmul : step_dec ≤ (1 / δ) * steepnessReal f (x K) ^ (2 / (p - 1)) :=
          mul_le_mul_of_nonneg_left hpow (div_pos one_pos hδ).le
        have hsub : f (x (K + 1)) - f (x K) ≤ -step_dec := by linarith
        push_cast
        linarith
    obtain ⟨K, hK⟩ := exists_nat_gt ((f x0 - m) / step_dec)
    have hmK : m ≤ f (x K) := hm (x K) ((hrun K).1 K le_rfl).1
    have hlt_K : f x0 - m < (K : ℝ) * step_dec := (div_lt_iff₀ hdec_pos).1 hK
    linarith [htele K]
  let K : ℕ := Nat.find hex
  have hK_lt : steepnessReal f (x K) < sStar := Nat.find_spec hex
  have hK_ge : ∀ k < K, sStar ≤ steepnessReal f (x k) := fun k hk ↦
    not_lt.1 (Nat.find_min hex hk)
  obtain ⟨hgi, hres, hpl⟩ := theorem47_finite_horizon_of_bounds (p := p) (c := c) x0 hf hρ hball
    hsteep_bdd hε hsStar hδ hbounds (K := K) hx0 fun k hk ↦ by
      obtain ⟨hr, hy, hrel, habs, hlam, hx_next⟩ := hstep k (hK_ge k hk)
      exact ⟨hr, hy, hrel, habs, hK_ge k hk, hlam, hx_next⟩
  exact ⟨K, hK_lt, hK_ge, hgi, hres, hpl⟩

private lemma exists_policy_trajectory_of_bounds
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ ε sStar Dbar δ : ℝ} {f : G → ℝ}
    (x0 : G) (hf : HasLocalUniformLipschitzGradOn U L f) (hle : IsLevelBounded (ofRealFn f))
    (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hsteep_bdd : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0),
      steepness f x ≠ ⊤ ∧ steepnessReal f x ≤ Dbar)
    (hε : 0 < ε) (hsStar : ε < sStar) (hδ : 0 < δ)
    (hbounds : ∀ s ∈ Icc sStar Dbar,
      ((2 + L) / (2 * Real.sqrt δ)) * s ^ (1 / (p - 1)) ≤ s - ε ∧
      ((2 + L) / (2 * ρ * δ)) * (s ^ (2 / (p - 1)) / (s - ε)) ≤ 1)
    (yStep : ℕ → G → G) (rStep : ℕ → G → ℝ)
    (hpolicy : ∀ (k : ℕ) (z : G),
      z ∈ lowerLevelSet (ofRealFn f) (f x0) →
      sStar ≤ steepnessReal f z →
      rStep k z ∈ Ioc (0 : ℝ) 1 ∧
      yStep k z ∈ smoothDescentSetOn U f z ∧
      IsRelApproxSteepestStep f z (yStep k z) (rStep k z) ρ ∧
      steepestAbsError f z (yStep k z) ≤ ε) :
    ∃ K : ℕ, ∃ (x y : ℕ → G) (lam rSeq : ℕ → ℝ),
      x 0 = x0 ∧
      steepnessReal f (x K) < sStar ∧
      (∀ k < K, sStar ≤ steepnessReal f (x k)) ∧
      (∀ k ≤ K, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ x k ∈ geodesicInterior U) ∧
      (∀ k < K,
        y k = yStep k (x k) ∧
        rSeq k = rStep k (x k) ∧
        rSeq k ∈ Ioc (0 : ℝ) 1 ∧
        y k ∈ smoothDescentSetOn U f (x k) ∧
        IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
        steepestAbsError f (x k) (y k) ≤ ε ∧
        lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
        x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) ∧
      (∀ k < K, (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
        steepness f (x k) ≠ ⊤ ∧
        f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ∧
        f (x (k + 1)) < f (x k) ∧
        dist (x k) (x (k + 1)) ≤ (1 / Real.sqrt δ) * steepnessReal f (x k) ^ (1 / (p - 1))) ∧
      (∀ {C_U : ℝ} {xStar : G}, xStar ∈ argminOn U (ofRealFn f) →
        IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xStar →
        f (x K) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ K) := by
  classical
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  let V := {z : G // z ∈ lowerLevelSet (ofRealFn f) (f x0)}
  have hstep_sub (k : ℕ) (z : V) : ∃ next : V × ℝ,
      sStar ≤ steepnessReal f z.1 →
        next.2 ∈ admissibleStepInterval p L δ f z.1 (yStep k z.1) ∧
        next.1.1 = uniqueGeodesic z.1 (yStep k z.1) next.2 := by
    by_cases hs_ge : sStar ≤ steepnessReal f z.1
    · obtain ⟨_, hy, hrel, habs⟩ := hpolicy k z.1 z.2 hs_ge
      obtain ⟨_, hs_le⟩ := hsteep_bdd z.1 z.2
      obtain ⟨hdist, _, _⟩ := isRelApproxSteepestStep_iff.1 hrel
      obtain ⟨hb1, hb2⟩ := hbounds (steepnessReal f z.1) ⟨hs_ge, hs_le⟩
      obtain ⟨hadm, hres⟩ := abs_error_step_of_bounds (p := p) (c := c) hf hρ hδ
        (hball z.1 z.2) z.2 hy hε hsStar hdist habs hs_ge hb1 hb2
      obtain ⟨lam_z, hlam_z⟩ := hadm
      exact ⟨(⟨uniqueGeodesic z.1 (yStep k z.1) lam_z, (hres lam_z hlam_z).2.2.1⟩, lam_z),
        fun _ ↦ ⟨hlam_z, rfl⟩⟩
    · exact ⟨(z, 1), fun h ↦ absurd h hs_ge⟩
  let nextFn (k : ℕ) (z : V) : V × ℝ := Classical.choose (hstep_sub k z)
  let xSub : ℕ → V := Nat.rec ⟨x0, by simp⟩ fun k prev ↦ (nextFn k prev).1
  let x : ℕ → G := fun k ↦ (xSub k).1
  let y : ℕ → G := fun k ↦ yStep k (x k)
  let rSeq : ℕ → ℝ := fun k ↦ rStep k (x k)
  let lam : ℕ → ℝ := fun k ↦ (nextFn k (xSub k)).2
  have hstep (k : ℕ) (hs_ge : sStar ≤ steepnessReal f (x k)) :
      rSeq k ∈ Ioc (0 : ℝ) 1 ∧
      y k ∈ smoothDescentSetOn U f (x k) ∧
      IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
      steepestAbsError f (x k) (y k) ≤ ε ∧
      lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
      x (k + 1) = uniqueGeodesic (x k) (y k) (lam k) := by
    obtain ⟨hr, hy, hrel, habs⟩ := hpolicy k (x k) (xSub k).2 hs_ge
    obtain ⟨hlam, hx_next⟩ := (Classical.choose_spec (hstep_sub k (xSub k))) hs_ge
    exact ⟨hr, hy, hrel, habs, hlam, hx_next⟩
  obtain ⟨K, hK_lt, hK_ge, hgi, hres, hpl⟩ := theorem47_finite_termination_of_bounds (p := p)
    (c := c) x0 hf hle hρ hball hsteep_bdd hε hsStar hδ hbounds rfl hstep
  refine ⟨K, x, y, lam, rSeq, rfl, hK_lt, hK_ge, hgi, fun k hk ↦ ?_, fun k hk ↦ ?_, hpl⟩
  · obtain ⟨hr, hy, hrel, habs, hlam, hx_next⟩ := hstep k (hK_ge k hk)
    exact ⟨rfl, rfl, hr, hy, hrel, habs, hlam, hx_next⟩
  · obtain ⟨hadm, hfin, hdec, hdist⟩ := hres k hk
    have hs_pos : 0 < steepnessReal f (x k) := (hε.trans hsStar).trans_le (hK_ge k hk)
    have hrpow_pos : 0 < steepnessReal f (x k) ^ (2 / (p - 1)) := Real.rpow_pos_of_pos hs_pos _
    have hneg : -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_iff_pos.2 (div_pos one_pos hδ)) hrpow_pos
    exact ⟨hadm, hfin, hdec, by linarith, hdist⟩

private lemma exists_steepest_descent_policy
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ ε sStar : ℝ} {f : G → ℝ} (x0 : G)
    (hf : HasLocalUniformLipschitzGradOn U L f) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hε : 0 < ε) (hsStar : ε < sStar) :
    ∃ (yStep : ℕ → G → G) (rStep : ℕ → G → ℝ),
      (∀ (k : ℕ) (z : G), rStep k z = 1) ∧
      ∀ (k : ℕ) (z : G),
        z ∈ lowerLevelSet (ofRealFn f) (f x0) →
        sStar ≤ steepnessReal f z →
        rStep k z ∈ Ioc (0 : ℝ) 1 ∧
        yStep k z ∈ smoothDescentSetOn U f z ∧
        IsRelApproxSteepestStep f z (yStep k z) (rStep k z) ρ ∧
        steepestAbsError f z (yStep k z) ≤ ε := by
  classical
  have hpoint (z : G) (hzV : z ∈ lowerLevelSet (ofRealFn f) (f x0))
      (hs_ge : sStar ≤ steepnessReal f z) :
      ∃ yz : G,
        yz ∈ smoothDescentSetOn U f z ∧
        IsRelApproxSteepestStep f z yz 1 ρ ∧
        steepestAbsError f z yz ≤ ε := by
    have hs_pos : 0 < steepnessReal f z := (hε.trans hsStar).trans_le hs_ge
    have : Nontrivial G := by
      by_contra hnt
      rw [not_nontrivial_iff_subsingleton] at hnt
      have hempty : CenteredGeodesic.nontrivialSet z = ∅ := by
        ext γ
        simp only [CenteredGeodesic.mem_nontrivialSet_iff, mem_empty_iff_false, iff_false, not_not]
        exact CenteredGeodesic.ext
          (Subsingleton.elim γ.endpoint (CenteredGeodesic.trivial z).endpoint)
      have h0 : steepness f z = 0 := by rw [steepness_def, hempty]; simp
      rw [steepnessReal_def, h0, ENNReal.toReal_zero] at hs_pos
      linarith
    obtain ⟨_, _, _, _, _, γMin, _, _, hMin_sph, _, _, hfin, _, hMin_eq, _⟩ :=
      prop43_steepest_descent_existence (p := p) (c := c) hf hρ (hball z hzV)
    have hdist : dist z γMin.endpoint = ρ := by
      rw [mem_sphere, dist_comm] at hMin_sph
      exact hMin_sph
    have hyU : γMin.endpoint ∈ U := geodesicInterior_subset U
      (hball z hzV (mem_closedBall.2 (by rw [dist_comm]; exact hdist.le)))
    have hyne : γMin.endpoint ≠ z := fun h ↦ by rw [h, dist_self] at hdist; linarith
    have hof : CenteredGeodesic.ofEndpoint z γMin.endpoint = γMin :=
      CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint z γMin.endpoint)
    have hnorm : normDirDeriv (ofRealFn f) z (CenteredGeodesic.ofEndpoint z γMin.endpoint) =
        -steepnessReal f z := by
      rw [hof, hMin_eq]
    refine ⟨γMin.endpoint, mem_smoothDescentSetOn_iff.2 ⟨hyU, hyne, by linarith⟩,
      isRelApproxSteepestStep_iff.2 ⟨hdist, hfin, by rw [hnorm, neg_one_mul]⟩, ?_⟩
    rw [steepestAbsError_def, hnorm, neg_add_cancel]
    exact hε.le
  let yStep : ℕ → G → G := fun _ z ↦
    if h : z ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ sStar ≤ steepnessReal f z then
      Classical.choose (hpoint z h.1 h.2)
    else z
  let rStep : ℕ → G → ℝ := fun _ _ ↦ 1
  refine ⟨yStep, rStep, fun _ _ ↦ rfl, fun k z hzV hs_ge ↦ ?_⟩
  have hspec := Classical.choose_spec (hpoint z hzV hs_ge)
  have hy_eq : yStep k z = Classical.choose (hpoint z hzV hs_ge) := by
    dsimp only [yStep]
    exact dite_eq_left ⟨hzV, hs_ge⟩
  refine ⟨⟨zero_lt_one, le_rfl⟩, ?_⟩
  rw [hy_eq]
  exact hspec

end Helpers

/-! ### 1. Theorem 4.7: Absolute-Error Almost Steepest Descent -/

section Theorem47

/-- **Theorem 4.7 (single-step guarantee)**: for any stopping threshold
`sStar > ε > 0`, there exists `δ_ε > 0` such that for all `δ ≥ δ_ε`, every
`x ∈ lowerLevelSet (ofRealFn f) (f x0)` with `sStar ≤ steepnessReal f x`, and every
`y ∈ smoothDescentSetOn U f x` satisfying `dist x y = ρ` and `steepestAbsError f x y ≤ ε`, the
admissible step interval `admissibleStepInterval p L δ f x y` is nonempty (without any prior step
assumption) and every admissible scaling yields sufficient decrease, strict decrease, level-set
invariance, and the iterate step bound. -/
theorem theorem47_abs_error_step
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ ε sStar : ℝ} {f : G → ℝ} (x0 : G)
    (hf : HasLocalUniformLipschitzGradOn U L f) (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hε : 0 < ε) (hsStar : ε < sStar) :
    ∃ δ_ε > (0 : ℝ), ∀ δ ≥ δ_ε, ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0),
      sStar ≤ steepnessReal f x →
      ∀ y ∈ smoothDescentSetOn U f x, dist x y = ρ → steepestAbsError f x y ≤ ε →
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
  obtain ⟨δ_ε, hδ_ε, hbounds⟩ := exists_delta_for_abs_error hp1 hL hρ hε hsStar (Dbar := Dbar)
  refine ⟨δ_ε, hδ_ε, fun δ hδ x hxV hs_ge y hy hdist habs ↦ ?_⟩
  obtain ⟨_, hs_le⟩ := hsteep_bdd x hxV
  obtain ⟨hb1, hb2⟩ := hbounds δ hδ (steepnessReal f x) ⟨hs_ge, hs_le⟩
  exact abs_error_step_of_bounds (p := p) (c := c) hf hρ (hδ_ε.trans_le hδ) (hball x hxV) hxV hy
    hε hsStar hdist habs hs_ge hb1 hb2

/-- **Theorem 4.7** (absolute-error almost steepest descent):
parameterized by any stopping threshold `sStar > ε` (and holding for all `p > 1`), there exists
`δ_ε > 0` such that for all `δ ≥ δ_ε` and any horizon `K : ℕ` along which
`sStar ≤ steepnessReal f (x k)`, the admissible intervals `I_ad^k` are nonempty, sufficient
decrease and iterate stability hold up to `K - 1`, all iterates `0 ≤ k ≤ K` remain in
`lowerLevelSet (ofRealFn f) (f x0) ⊆ geodesicInterior U`, and the Polyak-Łojasiewicz property
yields the linear decrease estimate at `K`. -/
theorem theorem47_almost_steepest_absolute
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ ε sStar : ℝ} {f : G → ℝ} (x0 : G)
    (hf : HasLocalUniformLipschitzGradOn U L f) (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hε : 0 < ε) (hsStar : ε < sStar) :
    ∃ δ_ε > (0 : ℝ), ∀ δ ≥ δ_ε, ∀ (K : ℕ) (x y : ℕ → G) (lam rSeq : ℕ → ℝ),
      x 0 = x0 →
      (∀ k < K, rSeq k ∈ Ioc (0 : ℝ) 1 ∧
        y k ∈ smoothDescentSetOn U f (x k) ∧
        IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
        steepestAbsError f (x k) (y k) ≤ ε ∧
        sStar ≤ steepnessReal f (x k) ∧
        lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
        x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) →
      (∀ k ≤ K, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ x k ∈ geodesicInterior U) ∧
        (∀ k < K, (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
          steepness f (x k) ≠ ⊤ ∧
          f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ∧
          dist (x k) (x (k + 1)) ≤ (1 / Real.sqrt δ) * steepnessReal f (x k) ^ (1 / (p - 1))) ∧
        (∀ {C_U : ℝ} {xStar : G}, xStar ∈ argminOn U (ofRealFn f) →
          IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xStar →
          f (x K) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ K) := by
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1
  obtain ⟨Dbar, _, hsteep_bdd⟩ := prop44_uniform_steepness_bound (p := p) (c := c) x0 hf hle hρ
    hball
  obtain ⟨δ_ε, hδ_ε, hbounds⟩ := exists_delta_for_abs_error hp1 hL hρ hε hsStar (Dbar := Dbar)
  exact ⟨δ_ε, hδ_ε, fun δ hδ _ _ _ _ _ hx0 hsteps ↦
    theorem47_finite_horizon_of_bounds (p := p) (c := c) x0 hf hρ hball hsteep_bdd hε hsStar
      (hδ_ε.trans_le hδ) (hbounds δ hδ) hx0 hsteps⟩

/-- Non-circular inductive prefix theorem for **Theorem 4.7**: given `δ ≥ δ_ε` and a valid
horizon `j < K`, the next iterate satisfies `x K ∈ lowerLevelSet (ofRealFn f) (f x0)` and
`x K ∈ geodesicInterior U`, and if `sStar ≤ steepnessReal f (x K)` then any candidate direction
`yK ∈ smoothDescentSetOn U f (x K)` satisfying `IsRelApproxSteepestStep f (x K) yK rK ρ`
(`rK ∈ Ioc 0 1`) and `steepestAbsError f (x K) yK ≤ ε` admits a nonempty
`admissibleStepInterval p L δ f (x K) yK` without assuming `lam K ∈ admissibleStepInterval`. -/
theorem theorem47_almost_steepest_absolute_next_nonempty
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ ε sStar : ℝ} {f : G → ℝ} (x0 : G)
    (hf : HasLocalUniformLipschitzGradOn U L f) (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hε : 0 < ε) (hsStar : ε < sStar) :
    ∃ δ_ε > (0 : ℝ), ∀ δ ≥ δ_ε, ∀ (K : ℕ) (x y : ℕ → G) (lam rSeq : ℕ → ℝ),
      x 0 = x0 →
      (∀ j < K, rSeq j ∈ Ioc (0 : ℝ) 1 ∧
        y j ∈ smoothDescentSetOn U f (x j) ∧
        IsRelApproxSteepestStep f (x j) (y j) (rSeq j) ρ ∧
        steepestAbsError f (x j) (y j) ≤ ε ∧
        sStar ≤ steepnessReal f (x j) ∧
        lam j ∈ admissibleStepInterval p L δ f (x j) (y j) ∧
        x (j + 1) = uniqueGeodesic (x j) (y j) (lam j)) →
      (x K ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ x K ∈ geodesicInterior U) ∧
        (sStar ≤ steepnessReal f (x K) →
          ∀ yK ∈ smoothDescentSetOn U f (x K), ∀ rK ∈ Ioc (0 : ℝ) 1,
            IsRelApproxSteepestStep f (x K) yK rK ρ →
            steepestAbsError f (x K) yK ≤ ε →
            (admissibleStepInterval p L δ f (x K) yK).Nonempty) := by
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1
  obtain ⟨Dbar, _, hsteep_bdd⟩ := prop44_uniform_steepness_bound (p := p) (c := c) x0 hf hle hρ
    hball
  obtain ⟨δ_ε, hδ_ε, hbounds⟩ := exists_delta_for_abs_error hp1 hL hρ hε hsStar (Dbar := Dbar)
  refine ⟨δ_ε, hδ_ε, fun δ hδ K x y lam rSeq hx0 hsteps_lt ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ_ε.trans_le hδ
  have hxK := (theorem47_finite_horizon_of_bounds (p := p) (c := c) x0 hf hρ hball hsteep_bdd
    hε hsStar hδ_pos (hbounds δ hδ) hx0 hsteps_lt).1 K le_rfl
  refine ⟨hxK, fun hsK yK hyK _ _ hrelK habsK ↦ ?_⟩
  obtain ⟨_, hs_leK⟩ := hsteep_bdd (x K) hxK.1
  obtain ⟨hdistK, _, _⟩ := isRelApproxSteepestStep_iff.1 hrelK
  obtain ⟨hb1, hb2⟩ := hbounds δ hδ (steepnessReal f (x K)) ⟨hsK, hs_leK⟩
  exact (abs_error_step_of_bounds (p := p) (c := c) hf hρ hδ_pos (hball (x K) hxK.1) hxK.1 hyK
    hε hsStar hdistK habsK hsK hb1 hb2).1

/-- Finite-time entry into the `|D|f(x^K) < sStar` neighborhood for **Theorem 4.7**
(`LukPinYan_arxiv.tex` Theorem 4.7) and **Remark 4.8** (`|D|f(x^K) ~ ε`): since
`f` is bounded below on the compact initial sublevel set, any trajectory satisfying the
absolute-error hypothesis while `sStar ≤ |D|f(x^k)` terminates at some finite `K : ℕ` with
`steepnessReal f (x K) < sStar`. -/
theorem theorem47_finite_termination_to_neighborhood
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ ε sStar : ℝ} {f : G → ℝ} (x0 : G)
    (hf : HasLocalUniformLipschitzGradOn U L f) (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hε : 0 < ε) (hsStar : ε < sStar) :
    ∃ δ_ε > (0 : ℝ), ∀ δ ≥ δ_ε, ∀ (x y : ℕ → G) (lam rSeq : ℕ → ℝ),
      x 0 = x0 →
      (∀ k : ℕ, sStar ≤ steepnessReal f (x k) →
        rSeq k ∈ Ioc (0 : ℝ) 1 ∧
        y k ∈ smoothDescentSetOn U f (x k) ∧
        IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
        steepestAbsError f (x k) (y k) ≤ ε ∧
        lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
        x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) →
      ∃ K : ℕ,
        steepnessReal f (x K) < sStar ∧
        (∀ k < K, sStar ≤ steepnessReal f (x k)) ∧
        (∀ k ≤ K, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ x k ∈ geodesicInterior U) ∧
        (∀ k < K, (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
          steepness f (x k) ≠ ⊤ ∧
          f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ∧
          dist (x k) (x (k + 1)) ≤ (1 / Real.sqrt δ) * steepnessReal f (x k) ^ (1 / (p - 1))) ∧
        (∀ {C_U : ℝ} {xStar : G}, xStar ∈ argminOn U (ofRealFn f) →
          IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xStar →
          f (x K) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ K) := by
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1
  obtain ⟨Dbar, _, hsteep_bdd⟩ := prop44_uniform_steepness_bound (p := p) (c := c) x0 hf hle hρ
    hball
  obtain ⟨δ_ε, hδ_ε, hbounds⟩ := exists_delta_for_abs_error hp1 hL hρ hε hsStar (Dbar := Dbar)
  exact ⟨δ_ε, hδ_ε, fun δ hδ _ _ _ _ hx0 hstep ↦
    theorem47_finite_termination_of_bounds (p := p) (c := c) x0 hf hle hρ hball hsteep_bdd hε
      hsStar (hδ_ε.trans_le hδ) (hbounds δ hδ) hx0 hstep⟩

/-- Policy-driven non-circular trajectory construction for **Theorem 4.7**: for any feedback
policy `(yStep, rStep)` producing admissible approximate steepest-descent directions of error `≤ ε`
whenever `z ∈ lowerLevelSet (ofRealFn f) (f x0)` and `sStar ≤ steepnessReal f z`, there exists a
finite stopping time `K` and trajectory `(x, y, lam, rSeq)` realizing the policy up to `K`,
with nonempty admissible step intervals, sufficient decrease, stability, level-set invariance, and
the PŁ estimate at `K`. -/
theorem theorem47_exists_almost_steepest_absolute_sequence_of_policy
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ ε sStar : ℝ} {f : G → ℝ} (x0 : G)
    (hf : HasLocalUniformLipschitzGradOn U L f) (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hε : 0 < ε) (hsStar : ε < sStar) :
    ∃ δ_ε > (0 : ℝ), ∀ δ ≥ δ_ε, ∀ (yStep : ℕ → G → G) (rStep : ℕ → G → ℝ),
      (∀ (k : ℕ) (z : G),
        z ∈ lowerLevelSet (ofRealFn f) (f x0) →
        sStar ≤ steepnessReal f z →
        rStep k z ∈ Ioc (0 : ℝ) 1 ∧
        yStep k z ∈ smoothDescentSetOn U f z ∧
        IsRelApproxSteepestStep f z (yStep k z) (rStep k z) ρ ∧
        steepestAbsError f z (yStep k z) ≤ ε) →
      ∃ K : ℕ, ∃ (x y : ℕ → G) (lam rSeq : ℕ → ℝ),
        x 0 = x0 ∧
        steepnessReal f (x K) < sStar ∧
        (∀ k < K, sStar ≤ steepnessReal f (x k)) ∧
        (∀ k ≤ K, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ x k ∈ geodesicInterior U) ∧
        (∀ k < K,
          y k = yStep k (x k) ∧
          rSeq k = rStep k (x k) ∧
          rSeq k ∈ Ioc (0 : ℝ) 1 ∧
          y k ∈ smoothDescentSetOn U f (x k) ∧
          IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
          steepestAbsError f (x k) (y k) ≤ ε ∧
          lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
          x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) ∧
        (∀ k < K, (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
          steepness f (x k) ≠ ⊤ ∧
          f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ∧
          f (x (k + 1)) < f (x k) ∧
          dist (x k) (x (k + 1)) ≤ (1 / Real.sqrt δ) * steepnessReal f (x k) ^ (1 / (p - 1))) ∧
        (∀ {C_U : ℝ} {xStar : G}, xStar ∈ argminOn U (ofRealFn f) →
          IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xStar →
          f (x K) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ K) := by
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1
  obtain ⟨Dbar, _, hsteep_bdd⟩ := prop44_uniform_steepness_bound (p := p) (c := c) x0 hf hle hρ
    hball
  obtain ⟨δ_ε, hδ_ε, hbounds⟩ := exists_delta_for_abs_error hp1 hL hρ hε hsStar (Dbar := Dbar)
  exact ⟨δ_ε, hδ_ε, fun δ hδ yStep rStep hpolicy ↦
    exists_policy_trajectory_of_bounds (p := p) (c := c) x0 hf hle hρ hball hsteep_bdd hε hsStar
      (hδ_ε.trans_le hδ) (hbounds δ hδ) yStep rStep hpolicy⟩

/-- Unconditional trajectory existence for **Theorem 4.7**: without
assuming `[Nontrivial G]` or a pre-existing sequence, Proposition 4.3 yields steepest-descent
directions whenever `sStar ≤ steepnessReal f z` (`> ε > 0`), producing a finite-terminating
trajectory `(x, y, lam, rSeq)` with `rSeq k = 1`, `steepestAbsError f (x k) (y k) = 0 ≤ ε`,
nonempty admissible intervals, sufficient decrease, stability, and the PŁ estimate at `K`. -/
theorem theorem47_exists_almost_steepest_absolute_sequence
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ ε sStar : ℝ} {f : G → ℝ} (x0 : G)
    (hf : HasLocalUniformLipschitzGradOn U L f) (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hε : 0 < ε) (hsStar : ε < sStar) :
    ∃ δ_ε > (0 : ℝ), ∀ δ ≥ δ_ε,
      ∃ K : ℕ, ∃ (x y : ℕ → G) (lam rSeq : ℕ → ℝ),
        x 0 = x0 ∧
        steepnessReal f (x K) < sStar ∧
        (∀ k < K, sStar ≤ steepnessReal f (x k)) ∧
        (∀ k ≤ K, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ x k ∈ geodesicInterior U) ∧
        (∀ k < K,
          rSeq k = 1 ∧
          rSeq k ∈ Ioc (0 : ℝ) 1 ∧
          y k ∈ smoothDescentSetOn U f (x k) ∧
          IsSteepestDescentStep f (x k) (y k) ρ ∧
          IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
          steepestAbsError f (x k) (y k) = 0 ∧
          steepestAbsError f (x k) (y k) ≤ ε ∧
          lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
          x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) ∧
        (∀ k < K, (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
          steepness f (x k) ≠ ⊤ ∧
          f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ∧
          f (x (k + 1)) < f (x k) ∧
          dist (x k) (x (k + 1)) ≤ (1 / Real.sqrt δ) * steepnessReal f (x k) ^ (1 / (p - 1))) ∧
        (∀ {C_U : ℝ} {xStar : G}, xStar ∈ argminOn U (ofRealFn f) →
          IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xStar →
          f (x K) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ K) := by
  obtain ⟨δ_ε, hδ_ε, hpol_seq⟩ := theorem47_exists_almost_steepest_absolute_sequence_of_policy
    (p := p) (c := c) x0 hf hle hρ hball hε hsStar
  obtain ⟨yStep, rStep, hr1, hpolicy⟩ := exists_steepest_descent_policy (p := p) (c := c) x0 hf
    hρ hball hε hsStar
  refine ⟨δ_ε, hδ_ε, fun δ hδ ↦ ?_⟩
  obtain ⟨K, x, y, lam, rSeq, hx0, hK_lt, hK_ge, hgi, hsteps, hres, hpl⟩ :=
    hpol_seq δ hδ yStep rStep hpolicy
  refine ⟨K, x, y, lam, rSeq, hx0, hK_lt, hK_ge, hgi, fun k hk ↦ ?_, hres, hpl⟩
  obtain ⟨_, hr_eq, hr_ioc, hy, hrel, habs_le, hlam, hx_next⟩ := hsteps k hk
  have hr_one : rSeq k = 1 := hr_eq.trans (hr1 k (x k))
  obtain ⟨hdist, hfin, hnorm⟩ := isRelApproxSteepestStep_iff.1 hrel
  rw [hr_one, neg_one_mul] at hnorm
  have hSD : IsSteepestDescentStep f (x k) (y k) ρ :=
    isSteepestDescentStep_iff.2 ⟨hdist, hfin, hnorm⟩
  have habs0 : steepestAbsError f (x k) (y k) = 0 := by
    rw [steepestAbsError_def, hnorm, neg_add_cancel]
  exact ⟨hr_one, hr_ioc, hy, hSD, hrel, habs0, habs_le, hlam, hx_next⟩

end Theorem47

/-! ### 2. Remark 4.8: Arbitrarily Tight Thresholds and Strongly Convex Iterate Bounds -/

section Remark48

/-- **Remark 4.8** (`LukPinYan_arxiv.tex` lines 1108–1113): for any `η > 0` and uniform steepness
bound `Dbar ≥ 0`, there exists a threshold `sStar ∈ (ε, ε + η)` and `δ_ε > 0` solving the exact
equation `sStar - ε = ((2 + L) / (2 * √δ_ε)) * sStar^{1/(p-1)}` while simultaneously satisfying both
bounds (47) and (48) across `[sStar, Dbar]` for all `δ ≥ δ_ε`. -/
theorem remark48_exists_threshold_close_to_eps
    {p L ρ ε Dbar η : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hL : 0 < L) (hρ : 0 < ρ)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ sStar ∈ Ioo ε (ε + η),
      let δ_ε := ((2 + L) / 2) ^ 2 * (sStar ^ (1 / (p - 1)) / (sStar - ε)) ^ 2
      0 < δ_ε ∧
        sStar - ε = ((2 + L) / (2 * Real.sqrt δ_ε)) * sStar ^ (1 / (p - 1)) ∧
        (∀ δ ≥ δ_ε, ∀ s ∈ Icc sStar Dbar,
          ((2 + L) / (2 * Real.sqrt δ)) * s ^ (1 / (p - 1)) ≤ s - ε ∧
          ((2 + L) / (2 * ρ * δ)) * (s ^ (2 / (p - 1)) / (s - ε)) ≤ 1) := by
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  let q : ℝ := 1 / (p - 1)
  have hq1 : 1 ≤ q := (one_le_div hp_sub).2 (by linarith)
  have hq0 : 0 ≤ q := zero_le_one.trans hq1
  let M : ℝ := max Dbar (ε + 1)
  have hDM : Dbar ≤ M := le_max_left _ _
  have hε1M : ε + 1 ≤ M := le_max_right _ _
  have hMε : 0 < M - ε := by linarith
  let A : ℝ := (M / ε) ^ q
  let B : ℝ := (2 / (ρ * (2 + L))) * (M / ε) ^ (2 * q)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  let t : ℝ := min (η / 2) (min ((M - ε) / (2 * max A 1)) (1 / (2 * max B 1)))
  have ht_pos : 0 < t := lt_min (half_pos hη) (lt_min (by positivity) (by positivity))
  have ht_η : t < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have ht_A : t * A ≤ M - ε := by
    have h1 : t ≤ (M - ε) / (2 * max A 1) := le_trans (min_le_right _ _) (min_le_left _ _)
    calc t * A ≤ ((M - ε) / (2 * max A 1)) * max A 1 :=
          mul_le_mul h1 (le_max_left _ _) hA.le (by positivity)
      _ = (M - ε) / 2 := by
          have hmax : max A 1 ≠ 0 := (zero_lt_one.trans_le (le_max_right A 1)).ne'
          field_simp [hmax]
      _ ≤ M - ε := by linarith
  have ht_B : B * t ≤ 1 := by
    have h1 : t ≤ 1 / (2 * max B 1) := le_trans (min_le_right _ _) (min_le_right _ _)
    calc B * t ≤ max B 1 * (1 / (2 * max B 1)) :=
          mul_le_mul (le_max_left _ _) h1 ht_pos.le (by positivity)
      _ = 1 / 2 := by
          have hmax : max B 1 ≠ 0 := (zero_lt_one.trans_le (le_max_right B 1)).ne'
          field_simp [hmax]
      _ ≤ 1 := by norm_num
  set sStar : ℝ := ε + t
  have hsStar_pos : 0 < sStar := by positivity
  have hsStar_lt_M : sStar < M := by
    have ht_M : t ≤ (M - ε) / 2 := by
      have h1 : t ≤ (M - ε) / (2 * max A 1) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : (M - ε) / (2 * max A 1) ≤ (M - ε) / 2 :=
        div_le_div_of_nonneg_left hMε.le (by positivity) (by linarith [le_max_right A 1])
      exact h1.trans h2
    dsimp only [sStar]; linarith
  have hsStar_sub : sStar - ε = t := by dsimp only [sStar]; ring
  set δ_ε : ℝ := ((2 + L) / 2) ^ 2 * (sStar ^ (1 / (p - 1)) / (sStar - ε)) ^ 2
  have hδ_ε_pos : 0 < δ_ε := by dsimp only [δ_ε]; rw [hsStar_sub]; positivity
  have hsqrt_δ_ε : Real.sqrt δ_ε = ((2 + L) / 2) * (sStar ^ q / t) := by
    dsimp only [δ_ε, q]
    rw [hsStar_sub, ← mul_pow, Real.sqrt_sq (by positivity)]
  have h_eq : sStar - ε = ((2 + L) / (2 * Real.sqrt δ_ε)) * sStar ^ q := by
    rw [hsStar_sub, hsqrt_δ_ε]
    have hsq_pos : 0 < sStar ^ q := Real.rpow_pos_of_pos hsStar_pos _
    field_simp [hsq_pos.ne', ht_pos.ne']
  refine ⟨sStar, ⟨by linarith, by linarith⟩, hδ_ε_pos, h_eq, fun δ hδ s hs ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ_ε_pos.trans_le hδ
  have hsM : s ≤ M := hs.2.trans hDM
  have hq2_eq : 2 / (p - 1) = 2 * q := by dsimp only [q]; ring
  have ha_eq : (2 + L) / (2 * Real.sqrt δ_ε) = t / sStar ^ q := by
    have := h_eq.symm
    rw [hsStar_sub] at this
    exact eq_div_of_mul_eq (Real.rpow_pos_of_pos hsStar_pos _).ne' this
  have hM_bound : (t / sStar ^ q) * M ^ q ≤ M - ε := by
    have hdiv : M / sStar ≤ M / ε :=
      div_le_div_of_nonneg_left (hε.trans_le (le_trans (by linarith) hε1M)).le hε
        (by dsimp only [sStar]; linarith)
    have hpow : (M / sStar) ^ q ≤ (M / ε) ^ q := Real.rpow_le_rpow (by positivity) hdiv hq0
    calc (t / sStar ^ q) * M ^ q = t * (M / sStar) ^ q := by
          rw [Real.div_rpow (hε.trans_le (by linarith)).le hsStar_pos.le]; ring
      _ ≤ t * A := mul_le_mul_of_nonneg_left hpow ht_pos.le
      _ ≤ M - ε := ht_A
  refine ⟨?_, ?_⟩
  · have hsqrt_le : (2 + L) / (2 * Real.sqrt δ) ≤ t / sStar ^ q := by
      rw [← ha_eq]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos two_pos (Real.sqrt_pos.2 hδ_ε_pos))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ) zero_le_two)
    have hs_pos : 0 < s := hsStar_pos.trans_le hs.1
    have hconv_step : (t / sStar ^ q) * s ^ q ≤ s - ε := by
      set θ : ℝ := (s - sStar) / (M - sStar)
      have hMs_pos : 0 < M - sStar := sub_pos.2 hsStar_lt_M
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hs.1) hMs_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hMs_pos).2 (sub_le_sub_right hsM sStar)
      have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
      have hconv := (convexOn_rpow hq1).2 (mem_Ici.2 hsStar_pos.le)
        (mem_Ici.2 (hsStar_pos.trans_le hsStar_lt_M.le).le) h1θ hθ0 (sub_add_cancel 1 θ)
      dsimp only at hconv
      simp only [smul_eq_mul] at hconv
      have hs_eq : (1 - θ) * sStar + θ * M = s := by
        dsimp only [θ]; field_simp [hMs_pos.ne']; ring
      rw [hs_eq] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (div_nonneg ht_pos.le
        (Real.rpow_nonneg hsStar_pos.le q))
      have hterm1 : (t / sStar ^ q) * ((1 - θ) * sStar ^ q) = (1 - θ) * (sStar - ε) := by
        rw [hsStar_sub]
        have hsq : sStar ^ q ≠ 0 := (Real.rpow_pos_of_pos hsStar_pos _).ne'
        field_simp [hsq]
      have hterm2 : (t / sStar ^ q) * (θ * M ^ q) ≤ θ * (M - ε) := by
        calc (t / sStar ^ q) * (θ * M ^ q) = θ * ((t / sStar ^ q) * M ^ q) := by ring
          _ ≤ θ * (M - ε) := mul_le_mul_of_nonneg_left hM_bound hθ0
      have hlin : (1 - θ) * (sStar - ε) + θ * (M - ε) = s - ε := by
        dsimp only [θ]; field_simp [hMs_pos.ne']; ring
      rw [mul_add, hterm1] at hmul
      linarith
    exact (mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hs_pos.le _)).trans hconv_step
  · rw [hq2_eq]
    have hMs_ge0 : 0 ≤ M := (hsStar_pos.trans_le hsStar_lt_M.le).le
    have hpow2 : s ^ (2 * q) ≤ M ^ (2 * q) :=
      Real.rpow_le_rpow (hsStar_pos.trans_le hs.1).le hsM (by positivity)
    have hsε_le : sStar - ε ≤ s - ε := sub_le_sub_right hs.1 ε
    have hfrac : s ^ (2 * q) / (s - ε) ≤ M ^ (2 * q) / t := by
      rw [← hsStar_sub]
      exact div_le_div₀ (Real.rpow_nonneg hMs_ge0 _) hpow2 (by linarith) hsε_le
    have hδ_mono : (2 + L) / (2 * ρ * δ) ≤ (2 + L) / (2 * ρ * δ_ε) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hδ (by positivity))
    have h_delta_eps : ((2 + L) / (2 * ρ * δ_ε)) * (M ^ (2 * q) / t) ≤ B * t := by
      have hsq_rpow : (sStar ^ q) ^ 2 = sStar ^ (2 * q) := by
        rw [← Real.rpow_natCast (sStar ^ q) 2, ← Real.rpow_mul hsStar_pos.le]; congr 1; ring
      have hdiv_rpow : M ^ (2 * q) / sStar ^ (2 * q) = (M / sStar) ^ (2 * q) :=
        (Real.div_rpow hMs_ge0 hsStar_pos.le _).symm
      have hratio : (M / sStar) ^ (2 * q) ≤ (M / ε) ^ (2 * q) :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left hMs_ge0 hε (by dsimp only [sStar]; linarith)) (by positivity)
      have hEq : ((2 + L) / (2 * ρ * δ_ε)) * (M ^ (2 * q) / t) =
          (2 / (ρ * (2 + L))) * (M / sStar) ^ (2 * q) * t := by
        dsimp only [δ_ε]
        rw [show 1 / (p - 1) = q from rfl, hsStar_sub, div_pow, div_pow, hsq_rpow, ← hdiv_rpow]
        have hs2q : sStar ^ (2 * q) ≠ 0 := (Real.rpow_pos_of_pos hsStar_pos _).ne'
        have h2L : (2 + L : ℝ) ≠ 0 := by positivity
        field_simp [hρ.ne', ht_pos.ne', hs2q, h2L]
      rw [hEq]
      calc (2 / (ρ * (2 + L))) * (M / sStar) ^ (2 * q) * t
          ≤ (2 / (ρ * (2 + L))) * (M / ε) ^ (2 * q) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) ht_pos.le
        _ = B * t := rfl
    calc ((2 + L) / (2 * ρ * δ)) * (s ^ (2 * q) / (s - ε))
        ≤ ((2 + L) / (2 * ρ * δ_ε)) * (M ^ (2 * q) / t) :=
          mul_le_mul hδ_mono hfrac (div_nonneg (Real.rpow_nonneg (hsStar_pos.trans_le hs.1).le _)
            (sub_nonneg.2 (by linarith [hs.1]))) (by positivity)
      _ ≤ B * t := h_delta_eps
      _ ≤ 1 := ht_B

private lemma stronglyConvex_iterate_bound_of_value_bounds
    {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {μ δ C_U : ℝ} {f : G → ℝ} {x : ℕ → G} {xBar : G} {K : ℕ}
    (hU_cvx : IsGeodesicallyConvex U) (hxBar : xBar ∈ argminOn U (ofRealFn f))
    (hμ : 0 < μ) (hf_scvx : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f))
    (hδ : 0 < δ) (hxU : ∀ k ≤ K, x k ∈ U)
    (hvals : ∀ k ≤ K, f (x k) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ k) :
    dist (x K) xBar ≤
      (2 / μ * (f (x 0) - minValOn U f)) ^ (1 / p) * ((1 - C_U / δ) ^ (1 / p)) ^ K := by
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  rw [minValOn_eq_of_mem_argminOn hxBar] at hvals ⊢
  have hgrowth (k : ℕ) (hk : k ≤ K) : dist (x k) xBar ^ p ≤ 2 / μ * (f (x k) - f xBar) := by
    have hg := rpow_dist_le_sub_of_stronglyConvexOn_of_mem_argminOn hU_cvx hf_scvx hxBar (hxU k hk)
    rw [dist_comm] at hg
    have hm := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 2 / μ)
    rwa [show 2 / μ * (μ / 2 * dist (x k) xBar ^ p) = dist (x k) xBar ^ p by
      field_simp [hμ.ne']] at hm
  have h0_ge : 0 ≤ f (x 0) - f xBar :=
    sub_nonneg.2 ((mem_argminOn_ofRealFn_iff.1 hxBar).2 (x 0) (hxU 0 (Nat.zero_le K)))
  rcases le_or_gt C_U δ with hC_le | hC_gt
  · have hw : 0 ≤ 1 - C_U / δ := sub_nonneg.2 ((div_le_one hδ).2 hC_le)
    have hpow : dist (x K) xBar ^ p ≤ (2 / μ * (f (x 0) - f xBar)) * (1 - C_U / δ) ^ K :=
      (hgrowth K le_rfl).trans
        ((mul_le_mul_of_nonneg_left (hvals K le_rfl) (by positivity)).trans_eq (by ring))
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg p) hpow (inv_nonneg.2 hp_pos.le)
    rwa [← Real.rpow_mul dist_nonneg, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one,
      ← one_div, Real.mul_rpow (mul_nonneg (by positivity) h0_ge) (pow_nonneg hw K),
      ← Real.rpow_natCast (1 - C_U / δ) K, ← Real.rpow_mul hw,
      mul_comm (K : ℝ) (1 / p), Real.rpow_mul hw, Real.rpow_natCast] at hrpow
  · rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg p) (hgrowth 0 le_rfl)
        (inv_nonneg.2 hp_pos.le)
      rw [← Real.rpow_mul dist_nonneg, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one, ← one_div]
        at hrpow
      simpa only [pow_zero, mul_one] using hrpow
    · have h1_ge : 0 ≤ f (x 1) - f xBar :=
        sub_nonneg.2 ((mem_argminOn_ofRealFn_iff.1 hxBar).2 (x 1) (hxU 1 hK_pos))
      have hw_neg : 1 - C_U / δ < 0 := sub_neg.2 ((one_lt_div hδ).2 hC_gt)
      have h0_eq : f (x 0) - f xBar = 0 := by
        have h1 := hvals 1 hK_pos
        rw [pow_one] at h1
        have hmul_le : (1 - C_U / δ) * (f (x 0) - f xBar) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hw_neg.le h0_ge
        nlinarith [h1_ge, hmul_le, h0_ge]
      have hk_le0 : f (x K) - f xBar ≤ 0 := by
        have hk := hvals K le_rfl
        rwa [h0_eq, zero_mul] at hk
      have hdist_p0 : dist (x K) xBar ^ p ≤ 0 :=
        (hgrowth K le_rfl).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hk_le0)
      have hdist0 : dist (x K) xBar = 0 := by
        by_contra hne
        have hp0 : 0 < dist (x K) xBar ^ p :=
          Real.rpow_pos_of_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hne)) p
        linarith
      rw [hdist0, h0_eq, mul_zero, Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0), zero_mul]

private lemma stronglyConvex_bound_of_abs_steps
    {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {ρ δ μ C_U : ℝ} {f : G → ℝ} {x : ℕ → G} {x0 xBar : G} {K : ℕ}
    (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hU_cvx : IsGeodesicallyConvex U) (hxBar : xBar ∈ argminOn U (ofRealFn f))
    (hμ : 0 < μ) (hf_scvx : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f))
    (hδ : 0 < δ) (hPL : IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xBar)
    (hgi : ∀ k ≤ K, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ x k ∈ geodesicInterior U)
    (hdec : ∀ k < K, steepness f (x k) ≠ ⊤ ∧
      f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1))) :
    dist (x K) xBar ≤
      (2 / μ * (f (x 0) - minValOn U f)) ^ (1 / p) * ((1 - C_U / δ) ^ (1 / p)) ^ K := by
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hxBar_V : xBar ∈ lowerLevelSet (ofRealFn f) (f x0) := by
    simp only [lowerLevelSet_ofRealFn, mem_ofPred_eq]
    exact (mem_argminOn_ofRealFn_iff.1 hxBar).2 x0 (geodesicInterior_subset U
      (hball x0 (by simp) (mem_closedBall_self hρ.le)))
  have hxBar_gi : xBar ∈ argminOn (geodesicInterior U) (ofRealFn f) :=
    mem_argminOn_ofRealFn_iff.2 ⟨hball xBar hxBar_V (mem_closedBall_self hρ.le),
      fun z hz ↦ (mem_argminOn_ofRealFn_iff.1 hxBar).2 z (geodesicInterior_subset U hz)⟩
  have hvals_gi := value_convergence_bounded_steps hp1 hxBar_gi hPL hδ
    (fun k hk ↦ (hgi k hk).2) hdec
  have hvals_U : ∀ k ≤ K, f (x k) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ k :=
    fun k hk ↦ by
      have hk' := hvals_gi k hk
      rwa [minValOn_eq_of_mem_argminOn hxBar_gi, ← minValOn_eq_of_mem_argminOn hxBar] at hk'
  exact stronglyConvex_iterate_bound_of_value_bounds (p := p) (c := c) hU_cvx hxBar hμ hf_scvx
    hδ (fun k hk ↦ geodesicInterior_subset U (hgi k hk).2) hvals_U

/-- **Remark 4.8** (strongly convex iterate distance estimate at stopping time `K`): combining
strong geodesic convexity with modulus `μ > 0`, the Polyak-Łojasiewicz property with constant
`C_U`, and `K` bounded sufficient-decrease steps yields
`d(x^K, xBar) ≤ (2 / μ (f(x^0) - f_min))^(1/p) ((1 - C_U / δ)^(1/p))^K`. -/
theorem remark48_strongly_convex_abs_error
    {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {μ δ C_U : ℝ} {f : G → ℝ} {x : ℕ → G} {xBar : G} {K : ℕ}
    (hU_cvx : IsGeodesicallyConvex U) (hxBar : xBar ∈ argminOn U (ofRealFn f))
    (hμ : 0 < μ) (hf_scvx : IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f))
    (hδ : 0 < δ) (hPL : IsPolyakLojasiewiczOn U p C_U f xBar)
    (hxU : ∀ k ≤ K, x k ∈ U)
    (hdec : ∀ k < K, steepness f (x k) ≠ ⊤ ∧
      f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1))) :
    dist (x K) xBar ≤
      (2 / μ * (f (x 0) - minValOn U f)) ^ (1 / p) * ((1 - C_U / δ) ^ (1 / p)) ^ K := by
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hvals := value_convergence_bounded_steps hp1 hxBar hPL hδ hxU hdec
  exact stronglyConvex_iterate_bound_of_value_bounds (p := p) (c := c) hU_cvx hxBar hμ hf_scvx hδ
    hxU hvals

/-- Combined **Theorem 4.7 and Remark 4.8**: for any precision `η > 0` above `ε` (with no free
`sStar` parameter), there exist `sStar ∈ Ioo ε (ε + η)` and `δ_ε > 0` solving the Remark 4.8
equation such that for all `δ ≥ δ_ε`, every absolute-error trajectory terminates in finite steps
`K` with `steepnessReal f (x K) < sStar < ε + η` and satisfies both the PŁ function-value rate and
the strongly convex iterate-distance bound at `K`. -/
theorem theorem47_remark48_absolute_neighborhood
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ ε η : ℝ} {f : G → ℝ} (x0 : G)
    (hp2 : p ≤ 2) (hf : HasLocalUniformLipschitzGradOn U L f)
    (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ sStar ∈ Ioo ε (ε + η),
      ∃ δ_ε > (0 : ℝ),
        sStar - ε = ((2 + L) / (2 * Real.sqrt δ_ε)) * sStar ^ (1 / (p - 1)) ∧
        ∀ δ ≥ δ_ε, ∀ (x y : ℕ → G) (lam rSeq : ℕ → ℝ),
          x 0 = x0 →
          (∀ k : ℕ, sStar ≤ steepnessReal f (x k) →
            rSeq k ∈ Ioc (0 : ℝ) 1 ∧
            y k ∈ smoothDescentSetOn U f (x k) ∧
            IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
            steepestAbsError f (x k) (y k) ≤ ε ∧
            lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
            x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) →
          ∃ K : ℕ,
            steepnessReal f (x K) < sStar ∧
            (∀ k < K, sStar ≤ steepnessReal f (x k)) ∧
            (∀ k ≤ K, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ x k ∈ geodesicInterior U) ∧
            (∀ k < K, (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
              steepness f (x k) ≠ ⊤ ∧
              f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ∧
              dist (x k) (x (k + 1)) ≤ (1 / Real.sqrt δ) * steepnessReal f (x k) ^ (1 / (p - 1))) ∧
            (∀ {C_U : ℝ} {xStar : G}, xStar ∈ argminOn U (ofRealFn f) →
              IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xStar →
              f (x K) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ K) ∧
            (∀ {μ C_U : ℝ} {xBar : G},
              IsGeodesicallyConvex U → xBar ∈ argminOn U (ofRealFn f) → 0 < μ →
              IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f) →
              IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xBar →
              dist (x K) xBar ≤
                (2 / μ * (f (x 0) - minValOn U f)) ^ (1 / p) *
                  ((1 - C_U / δ) ^ (1 / p)) ^ K) := by
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1
  obtain ⟨Dbar, _, hsteep_bdd⟩ := prop44_uniform_steepness_bound (p := p) (c := c) x0 hf hle hρ
    hball
  obtain ⟨sStar, hsStar_mem, hδ_ε, hEq, hbounds⟩ :=
    remark48_exists_threshold_close_to_eps (Dbar := Dbar) hp1 hp2 hL hρ hε hη
  refine ⟨sStar, hsStar_mem, _, hδ_ε, hEq, fun δ hδ x y lam rSeq hx0 hstep ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ_ε.trans_le hδ
  obtain ⟨K, hK_lt, hK_ge, hgi, hres, hpl⟩ := theorem47_finite_termination_of_bounds (p := p)
    (c := c) x0 hf hle hρ hball hsteep_bdd hε hsStar_mem.1 hδ_pos (hbounds δ hδ) hx0 hstep
  refine ⟨K, hK_lt, hK_ge, hgi, hres, hpl, fun {μ C_U xBar} hU_cvx hxBar hμ hf_scvx hPL ↦ ?_⟩
  have hxBar_V : xBar ∈ lowerLevelSet (ofRealFn f) (f x0) := by
    simp only [lowerLevelSet_ofRealFn, mem_ofPred_eq]
    exact (mem_argminOn_ofRealFn_iff.1 hxBar).2 x0 (geodesicInterior_subset U
      (hball x0 (by simp) (mem_closedBall_self hρ.le)))
  have hxBar_gi : xBar ∈ argminOn (geodesicInterior U) (ofRealFn f) :=
    mem_argminOn_ofRealFn_iff.2 ⟨hball xBar hxBar_V (mem_closedBall_self hρ.le),
      fun z hz ↦ (mem_argminOn_ofRealFn_iff.1 hxBar).2 z (geodesicInterior_subset U hz)⟩
  have hvals_gi := value_convergence_bounded_steps hp1 hxBar_gi hPL hδ_pos
    (fun k hk ↦ (hgi k hk).2) (fun k hk ↦ ⟨(hres k hk).2.1, (hres k hk).2.2.1⟩)
  have hvals_U : ∀ k ≤ K, f (x k) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ k :=
    fun k hk ↦ by
      have hk' := hvals_gi k hk
      rwa [minValOn_eq_of_mem_argminOn hxBar_gi, ← minValOn_eq_of_mem_argminOn hxBar] at hk'
  exact stronglyConvex_iterate_bound_of_value_bounds (p := p) (c := c) hU_cvx hxBar hμ hf_scvx
    hδ_pos (fun k hk ↦ geodesicInterior_subset U (hgi k hk).2) hvals_U

/-- Policy-driven trajectory construction combining **Theorem 4.7** and **Remark 4.8**: for any
precision `η > 0` above `ε` (with `p ≤ 2`), there exist `sStar ∈ Ioo ε (ε + η)` and `δ_ε > 0`
solving the Remark 4.8 threshold equation such that for all `δ ≥ δ_ε` and any feedback policy
`(yStep, rStep)` satisfying the absolute-error hypothesis on
`lowerLevelSet (ofRealFn f) (f x0) ∩ {z | sStar ≤ steepnessReal f z}`, there exists a finite
stopping time `K` and trajectory `(x, y, lam, rSeq)` realizing the policy up to `K` with nonempty
admissible intervals, sufficient decrease, iterate stability, level-set invariance, the PŁ
function-value rate, and the strongly convex iterate-distance bound at `K`. -/
theorem theorem47_remark48_exists_absolute_neighborhood_sequence_of_policy
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ ε η : ℝ} {f : G → ℝ} (x0 : G)
    (hp2 : p ≤ 2) (hf : HasLocalUniformLipschitzGradOn U L f)
    (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ sStar ∈ Ioo ε (ε + η),
      ∃ δ_ε > (0 : ℝ),
        sStar - ε = ((2 + L) / (2 * Real.sqrt δ_ε)) * sStar ^ (1 / (p - 1)) ∧
        ∀ δ ≥ δ_ε, ∀ (yStep : ℕ → G → G) (rStep : ℕ → G → ℝ),
          (∀ (k : ℕ) (z : G),
            z ∈ lowerLevelSet (ofRealFn f) (f x0) →
            sStar ≤ steepnessReal f z →
            rStep k z ∈ Ioc (0 : ℝ) 1 ∧
            yStep k z ∈ smoothDescentSetOn U f z ∧
            IsRelApproxSteepestStep f z (yStep k z) (rStep k z) ρ ∧
            steepestAbsError f z (yStep k z) ≤ ε) →
          ∃ K : ℕ, ∃ (x y : ℕ → G) (lam rSeq : ℕ → ℝ),
            x 0 = x0 ∧
            steepnessReal f (x K) < sStar ∧
            (∀ k < K, sStar ≤ steepnessReal f (x k)) ∧
            (∀ k ≤ K, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ x k ∈ geodesicInterior U) ∧
            (∀ k < K,
              y k = yStep k (x k) ∧
              rSeq k = rStep k (x k) ∧
              rSeq k ∈ Ioc (0 : ℝ) 1 ∧
              y k ∈ smoothDescentSetOn U f (x k) ∧
              IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
              steepestAbsError f (x k) (y k) ≤ ε ∧
              lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
              x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) ∧
            (∀ k < K, (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
              steepness f (x k) ≠ ⊤ ∧
              f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ∧
              f (x (k + 1)) < f (x k) ∧
              dist (x k) (x (k + 1)) ≤ (1 / Real.sqrt δ) * steepnessReal f (x k) ^ (1 / (p - 1))) ∧
            (∀ {C_U : ℝ} {xStar : G}, xStar ∈ argminOn U (ofRealFn f) →
              IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xStar →
              f (x K) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ K) ∧
            (∀ {μ C_U : ℝ} {xBar : G},
              IsGeodesicallyConvex U → xBar ∈ argminOn U (ofRealFn f) → 0 < μ →
              IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f) →
              IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xBar →
              dist (x K) xBar ≤
                (2 / μ * (f (x 0) - minValOn U f)) ^ (1 / p) *
                  ((1 - C_U / δ) ^ (1 / p)) ^ K) := by
  have hp1 : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hL : 0 < L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1
  obtain ⟨Dbar, _, hsteep_bdd⟩ := prop44_uniform_steepness_bound (p := p) (c := c) x0 hf hle hρ
    hball
  obtain ⟨sStar, hsStar_mem, hδ_ε, hEq, hbounds⟩ :=
    remark48_exists_threshold_close_to_eps (Dbar := Dbar) hp1 hp2 hL hρ hε hη
  refine ⟨sStar, hsStar_mem, _, hδ_ε, hEq, fun δ hδ yStep rStep hpolicy ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ_ε.trans_le hδ
  obtain ⟨K, x, y, lam, rSeq, hx0, hK_lt, hK_ge, hgi, hsteps, hres, hpl⟩ :=
    exists_policy_trajectory_of_bounds (p := p) (c := c) x0 hf hle hρ hball hsteep_bdd hε
      hsStar_mem.1 hδ_pos (hbounds δ hδ) yStep rStep hpolicy
  refine ⟨K, x, y, lam, rSeq, hx0, hK_lt, hK_ge, hgi, hsteps, hres, hpl,
    fun {μ C_U xBar} hU_cvx hxBar hμ hf_scvx hPL ↦ ?_⟩
  exact stronglyConvex_bound_of_abs_steps (p := p) (c := c) hρ hball hU_cvx hxBar hμ hf_scvx
    hδ_pos hPL hgi (fun k hk ↦ ⟨(hres k hk).2.1, (hres k hk).2.2.1⟩)

/-- Unconditional trajectory existence combining **Theorem 4.7** and **Remark 4.8**: without
assuming `[Nontrivial G]` or a pre-existing sequence, for any `η > 0` (`p ≤ 2`) there exist
`sStar ∈ Ioo ε (ε + η)` and `δ_ε > 0` solving the Remark 4.8 threshold equation such that for
all `δ ≥ δ_ε`, Proposition 4.3 yields a steepest-descent trajectory `(x, y, lam, rSeq)` with
`rSeq k = 1`, `steepestAbsError f (x k) (y k) = 0 ≤ ε`, finite termination `|D|f(x^K) < sStar`,
nonempty admissible intervals, the PŁ value bound, and the strongly convex iterate bound at `K`. -/
theorem theorem47_remark48_exists_absolute_neighborhood_sequence
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L ρ ε η : ℝ} {f : G → ℝ} (x0 : G)
    (hp2 : p ≤ 2) (hf : HasLocalUniformLipschitzGradOn U L f)
    (hle : IsLevelBounded (ofRealFn f)) (hρ : 0 < ρ)
    (hball : ∀ x ∈ lowerLevelSet (ofRealFn f) (f x0), closedBall x ρ ⊆ geodesicInterior U)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ sStar ∈ Ioo ε (ε + η),
      ∃ δ_ε > (0 : ℝ),
        sStar - ε = ((2 + L) / (2 * Real.sqrt δ_ε)) * sStar ^ (1 / (p - 1)) ∧
        ∀ δ ≥ δ_ε, ∃ K : ℕ, ∃ (x y : ℕ → G) (lam rSeq : ℕ → ℝ),
          x 0 = x0 ∧
          steepnessReal f (x K) < sStar ∧
          (∀ k < K, sStar ≤ steepnessReal f (x k)) ∧
          (∀ k ≤ K, x k ∈ lowerLevelSet (ofRealFn f) (f x0) ∧ x k ∈ geodesicInterior U) ∧
          (∀ k < K,
            rSeq k = 1 ∧
            rSeq k ∈ Ioc (0 : ℝ) 1 ∧
            y k ∈ smoothDescentSetOn U f (x k) ∧
            IsSteepestDescentStep f (x k) (y k) ρ ∧
            IsRelApproxSteepestStep f (x k) (y k) (rSeq k) ρ ∧
            steepestAbsError f (x k) (y k) = 0 ∧
            steepestAbsError f (x k) (y k) ≤ ε ∧
            lam k ∈ admissibleStepInterval p L δ f (x k) (y k) ∧
            x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) ∧
          (∀ k < K, (admissibleStepInterval p L δ f (x k) (y k)).Nonempty ∧
            steepness f (x k) ≠ ⊤ ∧
            f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) ∧
            f (x (k + 1)) < f (x k) ∧
            dist (x k) (x (k + 1)) ≤ (1 / Real.sqrt δ) * steepnessReal f (x k) ^ (1 / (p - 1))) ∧
          (∀ {C_U : ℝ} {xStar : G}, xStar ∈ argminOn U (ofRealFn f) →
            IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xStar →
            f (x K) - minValOn U f ≤ (f (x 0) - minValOn U f) * (1 - C_U / δ) ^ K) ∧
          (∀ {μ C_U : ℝ} {xBar : G},
            IsGeodesicallyConvex U → xBar ∈ argminOn U (ofRealFn f) → 0 < μ →
            IsStronglyGeodesicallyConvexOn U p μ (ofRealFn f) →
            IsPolyakLojasiewiczOn (geodesicInterior U) p C_U f xBar →
            dist (x K) xBar ≤
              (2 / μ * (f (x 0) - minValOn U f)) ^ (1 / p) *
                ((1 - C_U / δ) ^ (1 / p)) ^ K) := by
  obtain ⟨sStar, hsStar_mem, δ_ε, hδ_ε, hEq, hpol_seq⟩ :=
    theorem47_remark48_exists_absolute_neighborhood_sequence_of_policy (p := p) (c := c) x0 hp2 hf
      hle hρ hball hε hη
  obtain ⟨yStep, rStep, hr1, hpolicy⟩ := exists_steepest_descent_policy (p := p) (c := c) x0 hf
    hρ hball hε hsStar_mem.1
  refine ⟨sStar, hsStar_mem, δ_ε, hδ_ε, hEq, fun δ hδ ↦ ?_⟩
  obtain ⟨K, x, y, lam, rSeq, hx0, hK_lt, hK_ge, hgi, hsteps, hres, hpl, hscvx⟩ :=
    hpol_seq δ hδ yStep rStep hpolicy
  refine ⟨K, x, y, lam, rSeq, hx0, hK_lt, hK_ge, hgi, fun k hk ↦ ?_, hres, hpl, hscvx⟩
  obtain ⟨_, hr_eq, hr_ioc, hy, hrel, habs_le, hlam, hx_next⟩ := hsteps k hk
  have hr_one : rSeq k = 1 := hr_eq.trans (hr1 k (x k))
  obtain ⟨hdist, hfin, hnorm⟩ := isRelApproxSteepestStep_iff.1 hrel
  rw [hr_one, neg_one_mul] at hnorm
  have hSD : IsSteepestDescentStep f (x k) (y k) ρ :=
    isSteepestDescentStep_iff.2 ⟨hdist, hfin, hnorm⟩
  have habs0 : steepestAbsError f (x k) (y k) = 0 := by
    rw [steepestAbsError_def, hnorm, neg_add_cancel]
  exact ⟨hr_one, hr_ioc, hy, hSD, hrel, habs0, habs_le, hlam, hx_next⟩

end Remark48

end Papers.arxiv_2607_20677
