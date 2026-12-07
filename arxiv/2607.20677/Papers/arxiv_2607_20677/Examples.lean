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

public import Papers.arxiv_2607_20677.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Section 5 Examples: Fréchet Means and Smooth Functions on the Tripod Space

Complete formalization of Section 5 of `arXiv:2607.20677v1` (*First-Order
Analysis of Optimization in Uniformly Convex Metric Spaces: Directional Subderivatives and Basic
Descent* by D. Russell Luke, Titus Pinta, and Qinyu Yan), proved under standard Lean axioms inside
`namespace Papers.arxiv_2607_20677`:

- **Section 5.1 (Fréchet means)**: radial directional differentiability of `frechetTerm p z` and
  `frechetSum s p pts` in any `p`-uniformly convex space `[IsPUniformlyConvexMetricSpace G p c]`,
  normalized directional derivative upper bound (Eq. (52)), minimization of the
  sphere upper bound and steepest-descent coincidence along `uniqueGeodesic x z (ρ / dist x z)`,
  and the multi-point sphere Fréchet bound (Eq. (53)) together with an explicit real
  counterexample to the missing-exponent typo in the unnumbered display following
  Eq. (53).
- **Section 5.2 (Tripod / Mercedes space and limitation of geodesic smoothness)**: construction of
  the semimetric `tripodPreDist` (Eq. (54)) on
  `{a, b, c} × [0, 1]` and its metric quotient `TripodSpace`, verification of compactness,
  properness, completeness, unique geodesicity, and `(2, 2)`-uniform convexity, Proposition 5.1
  showing every geodesically `C¹` function on `TripodSpace` has vanishing directional derivatives
  and steepness at the junction `tripodCenter` (with `dist · tripodCenter ^ 2` as a non-constant
  geodesically `C¹` witness), and Example 5.2 characterizing geodesically `C¹` barycenter
  combinations as identically zero (together with a counterexample for the repeated-vertex typo).

## Main declarations

- **Fréchet means**: `Papers.arxiv_2607_20677.hasRadialDirDerivAt_sum`,
  `Papers.arxiv_2607_20677.normDirDeriv_sum_of_hasRadialDirDerivAt`,
  `Papers.arxiv_2607_20677.frechetTerm`, `Papers.arxiv_2607_20677.frechetSum`,
  `Papers.arxiv_2607_20677.hasRadialDirDerivAt_frechetTerm`,
  `Papers.arxiv_2607_20677.hasRadialDirDerivAt_frechetSum`,
  `Papers.arxiv_2607_20677.frechetTerm_geodesicSuperslope_le`,
  `Papers.arxiv_2607_20677.frechetTerm_normDirDeriv_le_of_hasRadialDirDerivAt`,
  `Papers.arxiv_2607_20677.frechetTerm_normDirDeriv_le`,
  `Papers.arxiv_2607_20677.frechetSphereMinimizer_mem_sphere`,
  `Papers.arxiv_2607_20677.frechetSphereMinimizer_dist_rpow_le`,
  `Papers.arxiv_2607_20677.frechetSphereMinimizer_upperBound_le`,
  `Papers.arxiv_2607_20677.frechetTerm_normDirDeriv_self`,
  `Papers.arxiv_2607_20677.frechetSphereMinimizer_normDirDeriv_le`,
  `Papers.arxiv_2607_20677.frechetSum_normDirDeriv_eq`,
  `Papers.arxiv_2607_20677.frechetSum_sphere_normDirDeriv_le`,
  `Papers.arxiv_2607_20677.frechet_sphere_typo_counterexample`.
- **Tripod space & regularity**: `Papers.arxiv_2607_20677.TripodBranch`,
  `Papers.arxiv_2607_20677.TripodRaw`, `Papers.arxiv_2607_20677.tripodPreDist`,
  `Papers.arxiv_2607_20677.TripodSpace`, `Papers.arxiv_2607_20677.tripodMk`,
  `Papers.arxiv_2607_20677.tripodCenter`, `Papers.arxiv_2607_20677.tripodEndA`,
  `Papers.arxiv_2607_20677.tripodEndB`, `Papers.arxiv_2607_20677.tripodEndC`,
  `Papers.arxiv_2607_20677.tripodCenter_eq_b_zero`,
  `Papers.arxiv_2607_20677.tripodCenter_eq_c_zero`,
  `Papers.arxiv_2607_20677.completeSpace_tripodSpace`,
  `Papers.arxiv_2607_20677.tripod_c1_dirDeriv_center_eq_zero`,
  `Papers.arxiv_2607_20677.tripod_c1_steepness_center_eq_zero`,
  `Papers.arxiv_2607_20677.tripodCenterDistSq`,
  `Papers.arxiv_2607_20677.isGeodesicallyC1On_tripodCenterDistSq`,
  `Papers.arxiv_2607_20677.tripodBarycenter`,
  `Papers.arxiv_2607_20677.isGeodesicallyC1On_tripodBarycenter_iff`,
  `Papers.arxiv_2607_20677.example52_typo_counterexample`.

## Source correspondence

In `LukPinYan_arxiv.tex` (`arXiv:2607.20677v1`):
- Lines 1129–1136 (Eq. (50)):
  `hasRadialDirDerivAt_sum`, `normDirDeriv_sum_of_hasRadialDirDerivAt`,
  `frechetSum_normDirDeriv_eq`.
- Lines 1142–1172: `frechetTerm`, `hasRadialDirDerivAt_frechetTerm`,
  `frechetTerm_geodesicSuperslope_le`, `frechetTerm_normDirDeriv_le_of_hasRadialDirDerivAt`,
  `frechetTerm_normDirDeriv_le`, `frechetSphereMinimizer_mem_sphere`,
  `frechetSphereMinimizer_dist_rpow_le`, `frechetSphereMinimizer_upperBound_le`,
  `frechetTerm_normDirDeriv_self`, `frechetSphereMinimizer_normDirDeriv_le`.
- Lines 1174–1193: `frechetSum`, `hasRadialDirDerivAt_frechetSum`,
  `frechetSum_sphere_normDirDeriv_le`, `frechet_sphere_typo_counterexample`.
- Lines 1195–1232:
  `TripodBranch`, `TripodRaw`, `tripodPreDist`, `TripodSpace`, `tripodMk`, `tripodCenter`,
  `tripodEndA`, `tripodEndB`, `tripodEndC`, `tripodCenter_eq_b_zero`, `tripodCenter_eq_c_zero`,
  `completeSpace_tripodSpace`.
- Lines 1234–1325, 1331 (Proposition 5.1): `tripod_c1_dirDeriv_center_eq_zero`,
  `tripod_c1_steepness_center_eq_zero`, `tripodCenterDistSq`,
  `isGeodesicallyC1On_tripodCenterDistSq`.
- Lines 1333–1340, 1407 (Example 5.2): `tripodBarycenter`,
  `isGeodesicallyC1On_tripodBarycenter_iff`, `example52_typo_counterexample`.

## Formalization notes

Two typographical slips in `LukPinYan_arxiv.tex`
(`arXiv:2607.20677v1`) are repaired in our theorem statements and documented with explicit
counterexamples under `## Formalization Notes` in `Papers/arxiv_2607_20677/README.md`:
1. In the unnumbered display following Eq. (53) (lines 1185 and 1187), the terms
   `d(\bar{y}, x_j)` and `d(y, x_j)` omit the exponent `p` present in Eq. (52) and
   Eq. (53) (`frechet_sphere_typo_counterexample` exhibits failure at `p = 2, c = 2`
   on `ℝ`, while `frechetSum_sphere_normDirDeriv_le` proves the exponentiated inequality).
2. In Example 5.2 (line 1337), the displayed barycenter objective writes `(\alpha, 0)` for `(a, 0)`
   and repeats `(b, 1)` in the third summand in place of `(c, 1)` (`example52_typo_counterexample`
   shows `(α, β, γ) = (0, 1, -1)` yields the zero function under the repeated vertex, while
   `isGeodesicallyC1On_tripodBarycenter_iff` proves the intended characterization with `(a, 0)`,
   `(b, 1)`, and `(c, 1)`).
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology ENNReal BigOperators

/-! ### 1. Radial Slope Calculus and Section 5.1 Fréchet Means -/

section RadialSlopeHelpers

variable {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]

private lemma tendsto_sum_finset {ι α : Type*} (s : Finset ι) {l : Filter α} {u : ι → α → ℝ}
    {a : ι → ℝ} (h : ∀ j ∈ s, Tendsto (u j) l (𝓝 (a j))) :
    Tendsto (fun t ↦ ∑ j ∈ s, u j t) l (𝓝 (∑ j ∈ s, a j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, tendsto_const_nhds]
  | @insert k s' hks ih =>
    simp only [Finset.sum_insert hks]
    exact (h k (Finset.mem_insert_self k s')).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma hasRadialDirDerivAt_of_tendsto {f : G → ℝ} {x : G} {γ : CenteredGeodesic G x}
    {d : ℝ} (h : Tendsto (fun t : ℝ ↦ (f (γ t) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 d)) :
    HasRadialDirDerivAt (ofRealFn f) x γ ∧
      geodesicSubslope (ofRealFn f) x γ = (d : EReal) ∧
      geodesicSuperslope (ofRealFn f) x γ = (d : EReal) ∧
      dirDeriv (ofRealFn f) x γ = d := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hE : Tendsto (diffQuotient (ofRealFn f) x γ) (𝓝[>] (0 : ℝ)) (𝓝 (d : EReal)) := by
    refine (EReal.tendsto_coe.2 h).congr fun t ↦ ?_
    exact (diffQuotient_ofRealFn f x γ t).symm
  have hsub : geodesicSubslope (ofRealFn f) x γ = (d : EReal) := by
    rw [geodesicSubslope_def]
    exact hE.liminf_eq
  have hsup : geodesicSuperslope (ofRealFn f) x γ = (d : EReal) := by
    rw [geodesicSuperslope_def]
    exact hE.limsup_eq
  have hd : dirDeriv (ofRealFn f) x γ = d := by
    rw [dirDeriv_def, hsub, EReal.toReal_coe]
  refine ⟨?_, hsub, hsup, hd⟩
  rw [hasRadialDirDerivAt_iff]
  exact ⟨by simp, hsup.trans hsub.symm, hsub ▸ EReal.coe_ne_bot d, hsub ▸ EReal.coe_ne_top d⟩

private lemma tendsto_of_hasRadialDirDerivAt {f : G → ℝ} {x : G} {γ : CenteredGeodesic G x}
    (h : HasRadialDirDerivAt (ofRealFn f) x γ) :
    Tendsto (fun t : ℝ ↦ (f (γ t) - f x) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (dirDeriv (ofRealFn f) x γ)) := by
  have hE : Tendsto (diffQuotient (ofRealFn f) x γ) (𝓝[>] (0 : ℝ))
      (𝓝 (dirDeriv (ofRealFn f) x γ : EReal)) := by
    have hinf : liminf (diffQuotient (ofRealFn f) x γ) (𝓝[>] (0 : ℝ)) =
        (dirDeriv (ofRealFn f) x γ : EReal) := by
      rw [← geodesicSubslope_def]
      exact h.geodesicSubslope_eq
    have hsup : limsup (diffQuotient (ofRealFn f) x γ) (𝓝[>] (0 : ℝ)) =
        (dirDeriv (ofRealFn f) x γ : EReal) := by
      rw [← geodesicSuperslope_def]
      exact h.geodesicSuperslope_eq
    exact tendsto_of_liminf_eq_limsup hinf hsup
  exact EReal.tendsto_coe.1 (hE.congr fun t ↦ diffQuotient_ofRealFn f x γ t)

/-- Finite sum rule for radial directional differentiability (Eq. (50), lines 1129–1132). -/
theorem hasRadialDirDerivAt_sum {ι : Type*} (s : Finset ι) (f : ι → G → ℝ) (x : G)
    (γ : CenteredGeodesic G x)
    (hf : ∀ j ∈ s, HasRadialDirDerivAt (ofRealFn (f j)) x γ) :
    HasRadialDirDerivAt (ofRealFn (fun z ↦ ∑ j ∈ s, f j z)) x γ := by
  have htend : Tendsto (fun t : ℝ ↦ ((∑ j ∈ s, f j (γ t)) - ∑ j ∈ s, f j x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ j ∈ s, dirDeriv (ofRealFn (f j)) x γ)) := by
    have hsum := tendsto_sum_finset s fun j hj ↦ tendsto_of_hasRadialDirDerivAt (hf j hj)
    refine hsum.congr fun t ↦ ?_
    rw [← Finset.sum_div, ← Finset.sum_sub_distrib]
  exact (hasRadialDirDerivAt_of_tendsto htend).1

/-- Normalized directional derivative of a finite sum (Eq. (50)). -/
theorem normDirDeriv_sum_of_hasRadialDirDerivAt {ι : Type*} (s : Finset ι) (f : ι → G → ℝ)
    (x : G) (γ : CenteredGeodesic G x)
    (hf : ∀ j ∈ s, HasRadialDirDerivAt (ofRealFn (f j)) x γ) :
    normDirDeriv (ofRealFn (fun z ↦ ∑ j ∈ s, f j z)) x γ =
      ∑ j ∈ s, normDirDeriv (ofRealFn (f j)) x γ := by
  have htend : Tendsto (fun t : ℝ ↦ ((∑ j ∈ s, f j (γ t)) - ∑ j ∈ s, f j x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ j ∈ s, dirDeriv (ofRealFn (f j)) x γ)) := by
    have hsum := tendsto_sum_finset s fun j hj ↦ tendsto_of_hasRadialDirDerivAt (hf j hj)
    refine hsum.congr fun t ↦ ?_
    rw [← Finset.sum_div, ← Finset.sum_sub_distrib]
  rw [normDirDeriv_def, (hasRadialDirDerivAt_of_tendsto htend).2.2.2, Finset.sum_div]
  simp only [normDirDeriv_def]

end RadialSlopeHelpers

section FrechetMeans

/-- Single `p`-Fréchet power-distance term `x ↦ dist x z ^ p`. -/
noncomputable def frechetTerm {G : Type*} [MetricSpace G] (p : ℝ) (z : G) (x : G) : ℝ :=
  dist x z ^ p

theorem frechetTerm_def {G : Type*} [MetricSpace G] (p : ℝ) (z : G) :
    frechetTerm p z = fun x ↦ dist x z ^ p := by rfl

@[simp] theorem frechetTerm_apply {G : Type*} [MetricSpace G] (p : ℝ) (z x : G) :
    frechetTerm p z x = dist x z ^ p := by rfl

/-- Finite sum of `p`-Fréchet power-distance terms `x ↦ ∑ j ∈ s, dist x (pts j) ^ p`. -/
noncomputable def frechetSum {G ι : Type*} [MetricSpace G] (s : Finset ι) (p : ℝ)
    (pts : ι → G) (x : G) : ℝ :=
  ∑ j ∈ s, dist x (pts j) ^ p

theorem frechetSum_def {G ι : Type*} [MetricSpace G] (s : Finset ι) (p : ℝ) (pts : ι → G) :
    frechetSum s p pts = fun x ↦ ∑ j ∈ s, dist x (pts j) ^ p := by rfl

@[simp] theorem frechetSum_apply {G ι : Type*} [MetricSpace G] (s : Finset ι) (p : ℝ)
    (pts : ι → G) (x : G) :
    frechetSum s p pts x = ∑ j ∈ s, dist x (pts j) ^ p := by rfl

theorem frechetSum_eq_sum_frechetTerm {G ι : Type*} [MetricSpace G] (s : Finset ι) (p : ℝ)
    (pts : ι → G) (x : G) :
    frechetSum s p pts x = ∑ j ∈ s, frechetTerm p (pts j) x := by rfl

private lemma rpow_sub_ge_mul_sub {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 1 < p) :
    p * v ^ (p - 1) * (u - v) ≤ u ^ p - v ^ p := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  have hp1 : 0 ≤ p - 1 := sub_nonneg.2 hp.le
  have hcont : Continuous (fun r : ℝ ↦ r ^ p) := Real.continuous_rpow_const hp0
  rcases lt_trichotomy u v with huv | rfl | hvu
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ r ^ p)
      (fun r : ℝ ↦ p * r ^ (p - 1)) huv hcont.continuousOn
      (fun r _ ↦ Real.hasDerivAt_rpow_const (Or.inr hp.le))
    have hle : p * ξ ^ (p - 1) ≤ p * v ^ (p - 1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hu.trans hξ.1.le) hξ.2.le hp1) hp0
    have hvu_pos : 0 < v - u := sub_pos.2 huv
    rw [hslope, div_le_iff₀ hvu_pos] at hle
    linarith
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ r ^ p)
      (fun r : ℝ ↦ p * r ^ (p - 1)) hvu hcont.continuousOn
      (fun r _ ↦ Real.hasDerivAt_rpow_const (Or.inr hp.le))
    have hle : p * v ^ (p - 1) ≤ p * ξ ^ (p - 1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv hξ.1.le hp1) hp0
    have huv_pos : 0 < u - v := sub_pos.2 hvu
    rw [hslope, le_div_iff₀ huv_pos] at hle
    linarith

variable {G : Type*} [MetricSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]

private lemma frechet_quotient_lower_bound (z x y : G) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    -p * dist x z ^ (p - 1) * dist x y ≤
      (frechetTerm p z (uniqueGeodesic x y t) - frechetTerm p z x) / t := by
  have hp : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have htri : dist x z - t * dist x y ≤ dist (uniqueGeodesic x y t) z := by
    have h1 := dist_triangle x (uniqueGeodesic x y t) z
    rw [dist_left_uniqueGeodesic x y htIcc] at h1
    linarith
  have hrpow := rpow_sub_ge_mul_sub (dist_nonneg (x := uniqueGeodesic x y t) (y := z))
    (dist_nonneg (x := x) (y := z)) hp
  have hnonneg : 0 ≤ p * dist x z ^ (p - 1) :=
    mul_nonneg (zero_lt_one.trans hp).le (Real.rpow_nonneg dist_nonneg _)
  have hstep : -p * dist x z ^ (p - 1) * dist x y * t ≤
      dist (uniqueGeodesic x y t) z ^ p - dist x z ^ p := by
    have hm := mul_le_mul_of_nonneg_left (by linarith : -t * dist x y ≤
      dist (uniqueGeodesic x y t) z - dist x z) hnonneg
    linarith
  exact (le_div_iff₀ ht.1).2 (by simpa only [frechetTerm_apply] using hstep)

private lemma frechet_quotient_monotoneOn (z x y : G) :
    MonotoneOn (fun t : ℝ ↦ (frechetTerm p z (uniqueGeodesic x y t) - frechetTerm p z x) / t)
      (Ioc (0 : ℝ) 1) := by
  intro s hs t ht hst
  have hc : 0 < c := IsPUniformlyConvexMetricSpace.c_pos (X := G) (p := p) (c := c)
  have hlam : s / t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1.le ht.1.le, (div_le_one ht.1).2 hst⟩
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have htrunc := uniqueGeodesic_trunc x y htIcc hlam
  rw [mul_div_cancel₀ _ ht.1.ne'] at htrunc
  have hconv := IsPUniformlyConvexMetricSpace.dist_rpow_le (p := p) (c := c) x
    (uniqueGeodesic x y t) z hlam
  rw [htrunc] at hconv
  have hpen : 0 ≤ c / 2 * (s / t) * (1 - s / t) * dist x (uniqueGeodesic x y t) ^ p :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hlam.1) (sub_nonneg.2 hlam.2))
      (Real.rpow_nonneg dist_nonneg p)
  have hle : (dist (uniqueGeodesic x y s) z ^ p - dist x z ^ p) * t ≤
      (dist (uniqueGeodesic x y t) z ^ p - dist x z ^ p) * s := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith :
      dist (uniqueGeodesic x y s) z ^ p - dist x z ^ p ≤
        (s / t) * (dist (uniqueGeodesic x y t) z ^ p - dist x z ^ p)) ht.1.le
    have hrhs : (s / t) * (dist (uniqueGeodesic x y t) z ^ p - dist x z ^ p) * t =
        (dist (uniqueGeodesic x y t) z ^ p - dist x z ^ p) * s := by
      field_simp [ht.1.ne']
    linarith
  dsimp only [frechetTerm_apply]
  exact (div_le_div_iff₀ hs.1 ht.1).2 hle

/-- Every single Fréchet power-distance term `frechetTerm p z` is radially directionally
differentiable at every `x : G` along every centered geodesic `γ`. -/
theorem hasRadialDirDerivAt_frechetTerm (z x : G) (γ : CenteredGeodesic G x) :
    HasRadialDirDerivAt (ofRealFn (frechetTerm p z)) x γ := by
  let q : ℝ → ℝ := fun t ↦ (frechetTerm p z (γ t) - frechetTerm p z x) / t
  have hq_eq : ∀ t, q t =
      (frechetTerm p z (uniqueGeodesic x γ.endpoint t) - frechetTerm p z x) / t :=
    fun _ ↦ rfl
  have hmono : MonotoneOn q (Ioc (0 : ℝ) 1) := by
    simpa only [hq_eq] using frechet_quotient_monotoneOn (p := p) (c := c) z x γ.endpoint
  have hbdd : BddBelow (q '' Ioc (0 : ℝ) 1) := by
    refine ⟨-p * dist x z ^ (p - 1) * dist x γ.endpoint, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [hq_eq]
    exact frechet_quotient_lower_bound (p := p) (c := c) z x γ.endpoint ht
  have hne : (q '' Ioc (0 : ℝ) 1).Nonempty :=
    ⟨q 1, mem_image_of_mem q ⟨zero_lt_one, le_rfl⟩⟩
  set L : ℝ := sInf (q '' Ioc (0 : ℝ) 1)
  have htend : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    filter_upwards [Ioo_mem_nhdsGT ht₀.1] with t ht
    have htIoc : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht₀.2⟩
    have hL_le : L ≤ q t := csInf_le hbdd (mem_image_of_mem q htIoc)
    have hqt_le : q t ≤ q t₀ := hmono htIoc ht₀ ht.2.le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hL_le)]
    linarith
  exact (hasRadialDirDerivAt_of_tendsto htend).1

/-- Every finite sum `frechetSum s p pts` is radially directionally differentiable. -/
theorem hasRadialDirDerivAt_frechetSum {ι : Type*} (s : Finset ι) (pts : ι → G) (x : G)
    (γ : CenteredGeodesic G x) :
    HasRadialDirDerivAt (ofRealFn (frechetSum s p pts)) x γ :=
  hasRadialDirDerivAt_sum s (fun j ↦ frechetTerm p (pts j)) x γ
    (fun j _ ↦ hasRadialDirDerivAt_frechetTerm (p := p) (c := c) (pts j) x γ)

/-- Geodesic superslope upper bound (Eq. (52)) for `frechetTerm p z`. -/
theorem frechetTerm_geodesicSuperslope_le (z x y : G) :
    geodesicSuperslope (ofRealFn (frechetTerm p z)) x (CenteredGeodesic.ofEndpoint x y) ≤
      ((dist y z ^ p - dist x z ^ p - c / 2 * dist x y ^ p : ℝ) : EReal) := by
  let B : ℝ → ℝ := fun t ↦ dist y z ^ p - dist x z ^ p - c / 2 * (1 - t) * dist x y ^ p
  have hB_cont : Continuous B := by fun_prop
  have hB_tend : Tendsto B (𝓝[>] (0 : ℝ))
      (𝓝 (dist y z ^ p - dist x z ^ p - c / 2 * dist x y ^ p)) := by
    have h0 : B 0 = dist y z ^ p - dist x z ^ p - c / 2 * dist x y ^ p := by simp [B]
    exact h0 ▸ hB_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hBE : Tendsto (fun t ↦ (B t : EReal)) (𝓝[>] (0 : ℝ))
      (𝓝 ((dist y z ^ p - dist x z ^ p - c / 2 * dist x y ^ p : ℝ) : EReal)) :=
    EReal.tendsto_coe.2 hB_tend
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rw [geodesicSuperslope_def, ← hBE.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [diffQuotient_ofRealFn, EReal.coe_le_coe_iff]
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hconv := IsPUniformlyConvexMetricSpace.dist_rpow_le (p := p) (c := c) x y z htIcc
  rw [CenteredGeodesic.ofEndpoint_apply, frechetTerm_apply, frechetTerm_apply,
    div_le_iff₀ ht.1]
  dsimp only [B]
  linarith

/-- Normalized directional derivative bound (Eq. (52)) for `frechetTerm p z`
(assuming `HasRadialDirDerivAt`, which holds automatically via
`hasRadialDirDerivAt_frechetTerm`). -/
theorem frechetTerm_normDirDeriv_le_of_hasRadialDirDerivAt (z x y : G) (hxy : x ≠ y)
    (hrad : HasRadialDirDerivAt (ofRealFn (frechetTerm p z)) x
      (CenteredGeodesic.ofEndpoint x y)) :
    normDirDeriv (ofRealFn (frechetTerm p z)) x (CenteredGeodesic.ofEndpoint x y) ≤
      (dist y z ^ p - dist x z ^ p - c / 2 * dist x y ^ p) / dist x y := by
  have hsup := frechetTerm_geodesicSuperslope_le (p := p) (c := c) z x y
  rw [hrad.geodesicSuperslope_eq, EReal.coe_le_coe_iff] at hsup
  rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
    CenteredGeodesic.endpoint_ofEndpoint]
  exact (div_le_div_iff_of_pos_right (dist_pos.2 hxy)).2 hsup

/-- Unconditional normalized directional derivative bound (Eq. (52)) for
`frechetTerm p z` when `x ≠ y`. -/
theorem frechetTerm_normDirDeriv_le (z x y : G) (hxy : x ≠ y) :
    normDirDeriv (ofRealFn (frechetTerm p z)) x (CenteredGeodesic.ofEndpoint x y) ≤
      (dist y z ^ p - dist x z ^ p - c / 2 * dist x y ^ p) / dist x y :=
  frechetTerm_normDirDeriv_le_of_hasRadialDirDerivAt (p := p) (c := c) z x y hxy
    (hasRadialDirDerivAt_frechetTerm (p := p) (c := c) z x (CenteredGeodesic.ofEndpoint x y))

/-- Intersection `uniqueGeodesic x z (ρ / dist x z)` of `γ_{[x, z]}` with `sphere x ρ`
when `0 < ρ` and `ρ ≤ dist x z` (Section 5.1, lines 1168–1170). -/
theorem frechetSphereMinimizer_mem_sphere {x z : G} {ρ : ℝ} (hρ : 0 < ρ)
    (hρd : ρ ≤ dist x z) :
    uniqueGeodesic x z (ρ / dist x z) ∈ sphere x ρ := by
  have hdz : 0 < dist x z := hρ.trans_le hρd
  have ht : ρ / dist x z ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hρ.le hdz.le, (div_le_one hdz).2 hρd⟩
  rw [mem_sphere, dist_comm, dist_left_uniqueGeodesic x z ht, div_mul_cancel₀ _ hdz.ne']

/-- `uniqueGeodesic x z (ρ / dist x z)` minimizes `y ↦ dist y z ^ p` over `sphere x ρ` when
`0 < ρ ≤ dist x z` (Section 5.1, lines 1168–1170). -/
theorem frechetSphereMinimizer_dist_rpow_le {x z y : G} {ρ : ℝ} (hρ : 0 < ρ)
    (hρd : ρ ≤ dist x z) (hy : y ∈ sphere x ρ) :
    dist (uniqueGeodesic x z (ρ / dist x z)) z ^ p ≤ dist y z ^ p := by
  have hp : 0 ≤ p := (zero_lt_one.trans
    (IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c))).le
  have hdz : 0 < dist x z := hρ.trans_le hρd
  have ht : ρ / dist x z ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hρ.le hdz.le, (div_le_one hdz).2 hρd⟩
  have hd_star : dist (uniqueGeodesic x z (ρ / dist x z)) z = dist x z - ρ := by
    rw [dist_uniqueGeodesic_right x z ht]
    field_simp [hdz.ne']
  have hd_le : dist x z - ρ ≤ dist y z := by
    have htri := dist_triangle x y z
    have hxy : dist x y = ρ := by rw [dist_comm, mem_sphere.1 hy]
    linarith
  rw [hd_star]
  exact Real.rpow_le_rpow (sub_nonneg.2 hρd) hd_le hp

/-- `uniqueGeodesic x z (ρ / dist x z)` minimizes the sphere upper bound
`(dist y z ^ p - dist x z ^ p - c / 2 * ρ ^ p) / ρ` over `y ∈ sphere x ρ`
(Section 5.1, lines 1168–1170). -/
theorem frechetSphereMinimizer_upperBound_le {x z y : G} {ρ : ℝ} (hρ : 0 < ρ)
    (hρd : ρ ≤ dist x z) (hy : y ∈ sphere x ρ) :
    (dist (uniqueGeodesic x z (ρ / dist x z)) z ^ p - dist x z ^ p - c / 2 * ρ ^ p) / ρ ≤
      (dist y z ^ p - dist x z ^ p - c / 2 * ρ ^ p) / ρ := by
  have hpow := frechetSphereMinimizer_dist_rpow_le (p := p) (c := c) hρ hρd hy
  exact div_le_div_of_nonneg_right (by linarith) hρ.le

/-- Exact normalized directional derivative `-p * dist x z ^ (p - 1)` of `frechetTerm p z` at `x`
toward `z ≠ x` (Eq. (52)). -/
theorem frechetTerm_normDirDeriv_self {x z : G} (hxz : x ≠ z) :
    normDirDeriv (ofRealFn (frechetTerm p z)) x (CenteredGeodesic.ofEndpoint x z) =
      -p * dist x z ^ (p - 1) := by
  have hp : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hdz : 0 < dist x z := dist_pos.2 hxz
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
    have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    exact (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * (1 : ℝ) ^ (p - 1)) (1 - 0) := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := p) (Or.inr hp.le)
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ p * dist x z ^ p) (-p * dist x z ^ p) 0 := by
    refine ((hrpow.comp (0 : ℝ) hinner).mul_const (dist x z ^ p)).congr_deriv ?_
    rw [Real.one_rpow]; ring
  have hs := hderiv.tendsto_slope_zero_right
  have htend : Tendsto (fun t : ℝ ↦
      (frechetTerm p z (CenteredGeodesic.ofEndpoint x z t) - frechetTerm p z x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (-p * dist x z ^ p)) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [(Metric.tendsto_nhds.1 hs) ε hε, Ioo_mem_nhdsGT zero_lt_one] with t ht1 ht2
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht2.1.le, ht2.2.le⟩
    have heval : frechetTerm p z (CenteredGeodesic.ofEndpoint x z t) =
        (1 - t) ^ p * dist x z ^ p := by
      rw [CenteredGeodesic.ofEndpoint_apply, frechetTerm_apply, dist_uniqueGeodesic_right x z htIcc,
        Real.mul_rpow (sub_nonneg.2 htIcc.2) dist_nonneg]
    have hq : (frechetTerm p z (CenteredGeodesic.ofEndpoint x z t) - frechetTerm p z x) / t =
        t⁻¹ • (((1 - (0 + t)) ^ p * dist x z ^ p) - ((1 - 0) ^ p * dist x z ^ p)) := by
      rw [heval, frechetTerm_apply, zero_add]
      simp [smul_eq_mul, div_eq_inv_mul]
    rwa [hq]
  rw [normDirDeriv_def, (hasRadialDirDerivAt_of_tendsto htend).2.2.2,
    CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
    CenteredGeodesic.endpoint_ofEndpoint, mul_div_assoc, ← Real.rpow_sub_one hdz.ne' p]

/-- Coincidence of the normalized directional derivative along `γ_{[x, z]}` with the sphere
minimizer `yStar = uniqueGeodesic x z (ρ / dist x z)`, which achieves the steepest-descent
minimum over all `y ≠ x` (Section 5.1, lines 1170–1172). -/
theorem frechetSphereMinimizer_normDirDeriv_le {x z : G} {ρ : ℝ} (hρ : 0 < ρ)
    (hρd : ρ ≤ dist x z) :
    let yStar := uniqueGeodesic x z (ρ / dist x z)
    normDirDeriv (ofRealFn (frechetTerm p z)) x (CenteredGeodesic.ofEndpoint x yStar) =
      normDirDeriv (ofRealFn (frechetTerm p z)) x (CenteredGeodesic.ofEndpoint x z) ∧
    ∀ y : G, y ≠ x →
      normDirDeriv (ofRealFn (frechetTerm p z)) x (CenteredGeodesic.ofEndpoint x yStar) ≤
        normDirDeriv (ofRealFn (frechetTerm p z)) x (CenteredGeodesic.ofEndpoint x y) := by
  have hp : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := G) (p := p) (c := c)
  have hdz : 0 < dist x z := hρ.trans_le hρd
  have hxz : x ≠ z := fun h ↦ hdz.ne' (h ▸ dist_self x)
  set lam : ℝ := ρ / dist x z
  have hlam : lam ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hρ.le hdz.le, (div_le_one hdz).2 hρd⟩
  set yStar : G := uniqueGeodesic x z lam
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 - lam * t) ^ p * dist x z ^ p)
      (-p * lam * dist x z ^ p) 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 - lam * t) (-lam) 0 := by
      have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul lam)
      exact (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * (1 : ℝ) ^ (p - 1)) (1 - lam * 0) := by
      simpa using Real.hasDerivAt_rpow_const (x := 1) (p := p) (Or.inr hp.le)
    refine ((hrpow.comp (0 : ℝ) hinner).mul_const (dist x z ^ p)).congr_deriv ?_
    rw [Real.one_rpow]; ring
  have hdir_star : dirDeriv (ofRealFn (frechetTerm p z)) x
      (CenteredGeodesic.ofEndpoint x yStar) = -p * lam * dist x z ^ p := by
    have hd := hderiv.tendsto_slope_zero_right
    have htend : Tendsto (fun t : ℝ ↦
        (frechetTerm p z (CenteredGeodesic.ofEndpoint x yStar t) - frechetTerm p z x) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (-p * lam * dist x z ^ p)) := by
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      filter_upwards [(Metric.tendsto_nhds.1 hd) ε hε, Ioo_mem_nhdsGT zero_lt_one] with t ht1 ht2
      have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht2.1.le, ht2.2.le⟩
      have hltIcc : lam * t ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hlam.1 htIcc.1, by nlinarith [hlam.1, hlam.2, htIcc.1, htIcc.2]⟩
      have heval : frechetTerm p z (CenteredGeodesic.ofEndpoint x yStar t) =
          (1 - lam * t) ^ p * dist x z ^ p := by
        rw [CenteredGeodesic.ofEndpoint_apply, frechetTerm_apply,
          uniqueGeodesic_trunc x z hlam htIcc, dist_uniqueGeodesic_right x z hltIcc,
          Real.mul_rpow (sub_nonneg.2 hltIcc.2) dist_nonneg]
      have hq : (frechetTerm p z (CenteredGeodesic.ofEndpoint x yStar t) - frechetTerm p z x) / t =
          t⁻¹ • (((1 - lam * (0 + t)) ^ p * dist x z ^ p) -
            ((1 - lam * 0) ^ p * dist x z ^ p)) := by
        rw [heval, frechetTerm_apply, zero_add]
        simp [smul_eq_mul, div_eq_inv_mul]
      rwa [hq]
    exact (hasRadialDirDerivAt_of_tendsto htend).2.2.2
  have hnorm_z := frechetTerm_normDirDeriv_self (p := p) (c := c) hxz
  have hnorm_star : normDirDeriv (ofRealFn (frechetTerm p z)) x
      (CenteredGeodesic.ofEndpoint x yStar) = -p * dist x z ^ (p - 1) := by
    have hdist_star : dist x yStar = ρ := by
      rw [dist_comm, mem_sphere.1 (frechetSphereMinimizer_mem_sphere (p := p) (c := c) hρ hρd)]
    rw [normDirDeriv_def, hdir_star, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint, hdist_star]
    have hlam_eq : (-p * lam * dist x z ^ p) / ρ = -p * (dist x z ^ p / dist x z) := by
      dsimp only [lam]; field_simp [hρ.ne', hdz.ne']
    rw [hlam_eq, ← Real.rpow_sub_one hdz.ne' p]
  refine ⟨hnorm_star.trans hnorm_z.symm, fun y hyx ↦ ?_⟩
  rw [hnorm_star, normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
    CenteredGeodesic.endpoint_ofEndpoint]
  have hdy : 0 < dist x y := dist_pos.2 hyx.symm
  rw [le_div_iff₀ hdy]
  have htend := tendsto_of_hasRadialDirDerivAt
    (hasRadialDirDerivAt_frechetTerm (p := p) (c := c) z x (CenteredGeodesic.ofEndpoint x y))
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [CenteredGeodesic.ofEndpoint_apply]
  exact frechet_quotient_lower_bound (p := p) (c := c) z x y ⟨ht.1, ht.2.le⟩

/-- Normalized directional derivative of `frechetSum s p pts` equals the sum of normalized
directional derivatives of `frechetTerm p (pts j)`. -/
theorem frechetSum_normDirDeriv_eq {ι : Type*} (s : Finset ι) (pts : ι → G) (x : G)
    (γ : CenteredGeodesic G x) :
    normDirDeriv (ofRealFn (frechetSum s p pts)) x γ =
      ∑ j ∈ s, normDirDeriv (ofRealFn (frechetTerm p (pts j))) x γ :=
  normDirDeriv_sum_of_hasRadialDirDerivAt s (fun j ↦ frechetTerm p (pts j)) x γ
    (fun j _ ↦ hasRadialDirDerivAt_frechetTerm (p := p) (c := c) (pts j) x γ)

/-- Multi-point sphere Fréchet bound (Eq. (53) and repaired display lines 1184–1188):
if `yBar` minimizes `frechetSum s p pts` on `sphere x ρ` (`0 < ρ`), then for every
`y ∈ sphere x ρ`, the sum of normalized directional derivatives along `γ_{[x, yBar]}` is bounded
above by the sphere Fréchet upper bound at `yBar`, which in turn is at most the sphere Fréchet
upper bound at `y`. -/
theorem frechetSum_sphere_normDirDeriv_le {ι : Type*} (s : Finset ι) (pts : ι → G)
    {x yBar y : G} {ρ : ℝ} (hρ : 0 < ρ) (hyBar : yBar ∈ sphere x ρ)
    (hmin : ∀ w ∈ sphere x ρ, frechetSum s p pts yBar ≤ frechetSum s p pts w)
    (hy : y ∈ sphere x ρ) :
    ∑ j ∈ s, normDirDeriv (ofRealFn (frechetTerm p (pts j))) x
        (CenteredGeodesic.ofEndpoint x yBar) ≤
      (1 / ρ) * ∑ j ∈ s, (dist yBar (pts j) ^ p - dist x (pts j) ^ p - c / 2 * ρ ^ p) ∧
    (1 / ρ) * ∑ j ∈ s, (dist yBar (pts j) ^ p - dist x (pts j) ^ p - c / 2 * ρ ^ p) ≤
      (1 / ρ) * ∑ j ∈ s, (dist y (pts j) ^ p - dist x (pts j) ^ p - c / 2 * ρ ^ p) := by
  have hd_bar : dist x yBar = ρ := by rw [dist_comm, mem_sphere.1 hyBar]
  have hxyBar : x ≠ yBar := fun h ↦ by
    rw [h, dist_self] at hd_bar
    linarith
  refine ⟨?_, ?_⟩
  · have hsum : ∑ j ∈ s, normDirDeriv (ofRealFn (frechetTerm p (pts j))) x
          (CenteredGeodesic.ofEndpoint x yBar) ≤
        ∑ j ∈ s, (dist yBar (pts j) ^ p - dist x (pts j) ^ p - c / 2 * dist x yBar ^ p) /
          dist x yBar :=
      Finset.sum_le_sum fun j _ ↦
        frechetTerm_normDirDeriv_le (p := p) (c := c) (pts j) x yBar hxyBar
    refine hsum.trans_eq ?_
    rw [hd_bar, ← Finset.sum_div, one_div_mul_eq_div]
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := hmin y hy
    simp only [frechetSum_apply] at h1
    simp only [Finset.sum_sub_distrib]
    linarith

end FrechetMeans

/-- Source-note counterexample for Section 5.1 (lines 1185 and 1187): on `G = ℝ` (`p = 2, c = 2`),
at `x = 0`, `ρ = 1`, `pts () = 3`, the sphere minimizer `yBar = 1 ∈ sphere 0 1` satisfies
`normDirDeriv = -6`, whereas the literal unexponentiated expression
`(1 / ρ) * ∑ (dist yBar (pts j) - dist x (pts j) ^ 2 - ρ ^ 2)` evaluates to `-8 < -6`. -/
theorem frechet_sphere_typo_counterexample :
    let s : Finset Unit := {()}
    let pts : Unit → ℝ := fun _ ↦ 3
    let x : ℝ := 0
    let ρ : ℝ := 1
    let yBar : ℝ := 1
    yBar ∈ sphere x ρ ∧
      (∀ y ∈ sphere x ρ, frechetSum s 2 pts yBar ≤ frechetSum s 2 pts y) ∧
      ¬ (∑ j ∈ s, normDirDeriv (ofRealFn (frechetTerm 2 (pts j))) x
            (CenteredGeodesic.ofEndpoint x yBar) ≤
          (1 / ρ) * ∑ j ∈ s,
            (dist yBar (pts j) - dist x (pts j) ^ (2 : ℝ) - (2 : ℝ) / 2 * ρ ^ (2 : ℝ))) := by
  dsimp only
  have hyBar : (1 : ℝ) ∈ sphere (0 : ℝ) 1 := by simp
  refine ⟨hyBar, ?_, ?_⟩
  · intro y hy
    rw [mem_sphere, Real.dist_eq, sub_zero] at hy
    simp only [frechetSum_apply, Finset.sum_singleton, Real.rpow_two, Real.dist_eq]
    have htri : (2 : ℝ) ≤ |y - 3| := by
      have h1 := abs_sub_abs_le_abs_sub (3 : ℝ) y
      rw [abs_sub_comm] at h1
      norm_num [hy] at h1
      linarith
    have h4 : |(1 : ℝ) - 3| ^ 2 = 4 := by norm_num
    rw [h4]
    nlinarith
  · have hρd : (1 : ℝ) ≤ dist (0 : ℝ) 3 := by norm_num [Real.dist_eq]
    have hstar : uniqueGeodesic (0 : ℝ) 3 (1 / dist (0 : ℝ) 3) = 1 := by
      have ht : 1 / dist (0 : ℝ) 3 ∈ Icc (0 : ℝ) 1 := by norm_num [Real.dist_eq]
      rw [uniqueGeodesic_eq_lineMap 0 3 ht]
      norm_num [Real.dist_eq]
    have hmin := (frechetSphereMinimizer_normDirDeriv_le (G := ℝ) (p := 2) (c := 2)
      (x := 0) (z := 3) (ρ := 1) zero_lt_one hρd).1
    rw [hstar, frechetTerm_normDirDeriv_self (G := ℝ) (p := 2) (c := 2) (by norm_num : (0 : ℝ) ≠ 3)]
      at hmin
    simp only [Finset.sum_singleton, hmin, Real.dist_eq]
    norm_num

/-! ### 2. Section 5.2 Tripod ("Mercedes") Space and Limitation of Smoothness -/

/-- Branch labels `{a, b, c}` for the tripod ("Mercedes") space. -/
inductive TripodBranch : Type
  | a
  | b
  | c
  deriving DecidableEq

instance instFintypeTripodBranch : Fintype TripodBranch where
  elems := {.a, .b, .c}
  complete i := by cases i <;> simp

/-- Unquotiented carrier `{a, b, c} × [0, 1]` for Eq. (54). -/
abbrev TripodRaw : Type := TripodBranch × Icc (0 : ℝ) 1

/-- Semimetric `d((i, x), (j, y))` on `{a, b, c} × [0, 1]`
(Eq. (54)). -/
noncomputable def tripodPreDist (p q : TripodRaw) : ℝ :=
  match p.1, q.1 with
  | .a, .a => |(p.2 : ℝ) - (q.2 : ℝ)|
  | .b, .b => |(p.2 : ℝ) - (q.2 : ℝ)|
  | .c, .c => |(p.2 : ℝ) - (q.2 : ℝ)|
  | .a, .b => 1 - (p.2 : ℝ) + (q.2 : ℝ)
  | .a, .c => 1 - (p.2 : ℝ) + (q.2 : ℝ)
  | .b, .a => (p.2 : ℝ) + 1 - (q.2 : ℝ)
  | .b, .c => (p.2 : ℝ) + (q.2 : ℝ)
  | .c, .a => (p.2 : ℝ) + 1 - (q.2 : ℝ)
  | .c, .b => (p.2 : ℝ) + (q.2 : ℝ)

private noncomputable def tripodEmbed (p : TripodRaw) : ℝ × ℝ × ℝ :=
  match p.1 with
  | .a => (1 - (p.2 : ℝ), 0, 0)
  | .b => (0, (p.2 : ℝ), 0)
  | .c => (0, 0, (p.2 : ℝ))

private lemma tripodPreDist_eq_l1 (p q : TripodRaw) :
    tripodPreDist p q =
      |(tripodEmbed p).1 - (tripodEmbed q).1| +
        |(tripodEmbed p).2.1 - (tripodEmbed q).2.1| +
        |(tripodEmbed p).2.2 - (tripodEmbed q).2.2| := by
  rcases p with ⟨i, ⟨x, hx0, hx1⟩⟩
  rcases q with ⟨j, ⟨y, hy0, hy1⟩⟩
  cases i <;> cases j <;> simp only [tripodPreDist, tripodEmbed]
  · simp only [sub_self, abs_zero, add_zero]
    rw [show 1 - x - (1 - y) = -(x - y) by ring, abs_neg]
  · simp only [sub_zero, zero_sub, abs_neg, sub_self, abs_zero, add_zero]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0]
  · simp only [sub_zero, zero_sub, abs_neg, sub_self, abs_zero, add_zero]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0]
  · simp only [sub_zero, zero_sub, abs_neg, sub_self, abs_zero, add_zero]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hx0]
    ring
  · simp only [sub_self, abs_zero, zero_add, add_zero]
  · simp only [sub_self, abs_zero, zero_add, sub_zero, zero_sub, abs_neg]
    rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
  · simp only [sub_zero, zero_sub, abs_neg, sub_self, abs_zero, add_zero]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hx0]
    ring
  · simp only [sub_self, abs_zero, zero_add, sub_zero, zero_sub, abs_neg]
    rw [abs_of_nonneg hy0, abs_of_nonneg hx0]
    ring
  · simp only [sub_self, abs_zero, zero_add]

noncomputable instance instPseudoMetricSpaceTripodRaw : PseudoMetricSpace TripodRaw where
  dist := tripodPreDist
  dist_self p := by simp [tripodPreDist_eq_l1]
  dist_comm p q := by
    simp only [tripodPreDist_eq_l1, abs_sub_comm]
  dist_triangle p q r := by
    simp only [tripodPreDist_eq_l1]
    have h1 := abs_sub_le (tripodEmbed p).1 (tripodEmbed q).1 (tripodEmbed r).1
    have h2 := abs_sub_le (tripodEmbed p).2.1 (tripodEmbed q).2.1 (tripodEmbed r).2.1
    have h3 := abs_sub_le (tripodEmbed p).2.2 (tripodEmbed q).2.2 (tripodEmbed r).2.2
    linarith

private lemma isometry_tripodRaw_branch (i : TripodBranch) :
    Isometry (fun x : Icc (0 : ℝ) 1 ↦ ((i, x) : TripodRaw)) := by
  refine isometry_iff_dist_eq.2 fun x y ↦ ?_
  change tripodPreDist (i, x) (i, y) = dist x y
  cases i <;> rfl

instance instCompactSpaceTripodRaw : CompactSpace TripodRaw := by
  refine ⟨?_⟩
  have huniv : (univ : Set TripodRaw) =
      (range fun x : Icc (0 : ℝ) 1 ↦ ((.a, x) : TripodRaw)) ∪
        (range fun x : Icc (0 : ℝ) 1 ↦ ((.b, x) : TripodRaw)) ∪
        (range fun x : Icc (0 : ℝ) 1 ↦ ((.c, x) : TripodRaw)) := by
    ext ⟨i, x⟩
    cases i <;> simp
  rw [huniv]
  exact ((isCompact_range (isometry_tripodRaw_branch .a).continuous).union
    (isCompact_range (isometry_tripodRaw_branch .b).continuous)).union
    (isCompact_range (isometry_tripodRaw_branch .c).continuous)

/-- The tripod ("Mercedes") metric space `({a, b, c} × [0, 1]) / d`
(Eq. (54)). -/
abbrev TripodSpace : Type := SeparationQuotient TripodRaw

/-- Canonical quotient constructor `(i, x) ↦ [(i, x)]` into `TripodSpace`. -/
noncomputable def tripodMk (i : TripodBranch) (x : Icc (0 : ℝ) 1) : TripodSpace :=
  SeparationQuotient.mk (i, x)

theorem tripodMk_def (i : TripodBranch) (x : Icc (0 : ℝ) 1) :
    tripodMk i x = SeparationQuotient.mk (i, x) := by rfl

@[simp] theorem dist_tripodMk (i j : TripodBranch) (x y : Icc (0 : ℝ) 1) :
    dist (tripodMk i x) (tripodMk j y) = tripodPreDist (i, x) (j, y) :=
  SeparationQuotient.dist_mk (i, x) (j, y)

/-- Central junction point `(a, 1) = (b, 0) = (c, 0)` of `TripodSpace`. -/
noncomputable def tripodCenter : TripodSpace :=
  tripodMk .a ⟨1, zero_le_one, le_rfl⟩

/-- Outer endpoint `(a, 0)` of branch `a` in `TripodSpace`. -/
noncomputable def tripodEndA : TripodSpace :=
  tripodMk .a ⟨0, le_rfl, zero_le_one⟩

/-- Outer endpoint `(b, 1)` of branch `b` in `TripodSpace`. -/
noncomputable def tripodEndB : TripodSpace :=
  tripodMk .b ⟨1, zero_le_one, le_rfl⟩

/-- Outer endpoint `(c, 1)` of branch `c` in `TripodSpace`. -/
noncomputable def tripodEndC : TripodSpace :=
  tripodMk .c ⟨1, zero_le_one, le_rfl⟩

/-- Junction identification `(a, 1) = (b, 0)` in `TripodSpace`. -/
theorem tripodCenter_eq_b_zero :
    tripodCenter = tripodMk .b ⟨0, le_rfl, zero_le_one⟩ := by
  apply dist_eq_zero.1
  simp [tripodCenter, tripodPreDist]

/-- Junction identification `(a, 1) = (c, 0)` in `TripodSpace`. -/
theorem tripodCenter_eq_c_zero :
    tripodCenter = tripodMk .c ⟨0, le_rfl, zero_le_one⟩ := by
  apply dist_eq_zero.1
  simp [tripodCenter, tripodPreDist]

instance instCompactSpaceTripodSpace : CompactSpace TripodSpace :=
  ⟨by rw [← SeparationQuotient.range_mk]
      exact isCompact_range SeparationQuotient.continuous_mk⟩

instance instProperSpaceTripodSpace : ProperSpace TripodSpace where
  isCompact_closedBall _ _ := isClosed_closedBall.isCompact

/-- Completeness of `TripodSpace`. -/
theorem completeSpace_tripodSpace : CompleteSpace TripodSpace :=
  inferInstance

section TripodGeodesicStructure

private noncomputable def clamp01 (r : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min r 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma coe_clamp01 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (clamp01 r : ℝ) = r := by
  dsimp only [clamp01]
  rw [min_eq_left hr.2, max_eq_right hr.1]

private noncomputable def tripodRay (i : TripodBranch) (r : ℝ) : TripodSpace :=
  match i with
  | .a => tripodMk .a (clamp01 (1 - r))
  | .b => tripodMk .b (clamp01 r)
  | .c => tripodMk .c (clamp01 r)

private lemma tripodRay_zero (i : TripodBranch) :
    tripodRay i 0 = tripodCenter := by
  cases i
  · have h1 : clamp01 (1 - 0) = ⟨1, zero_le_one, le_rfl⟩ := by ext; norm_num [clamp01]
    rw [tripodRay, h1]; rfl
  · have h0 : clamp01 0 = ⟨0, le_rfl, zero_le_one⟩ := by ext; norm_num [clamp01]
    rw [tripodRay, h0, tripodCenter_eq_b_zero]
  · have h0 : clamp01 0 = ⟨0, le_rfl, zero_le_one⟩ := by ext; norm_num [clamp01]
    rw [tripodRay, h0, tripodCenter_eq_c_zero]

private lemma tripodRay_one_a : tripodRay .a 1 = tripodEndA := by
  have h0 : clamp01 (1 - 1) = ⟨0, le_rfl, zero_le_one⟩ := by ext; norm_num [clamp01]
  rw [tripodRay, h0]; rfl

private lemma tripodRay_one_b : tripodRay .b 1 = tripodEndB := by
  have h1 : clamp01 1 = ⟨1, zero_le_one, le_rfl⟩ := by ext; norm_num [clamp01]
  rw [tripodRay, h1]; rfl

private lemma tripodRay_one_c : tripodRay .c 1 = tripodEndC := by
  have h1 : clamp01 1 = ⟨1, zero_le_one, le_rfl⟩ := by ext; norm_num [clamp01]
  rw [tripodRay, h1]; rfl

private lemma dist_tripodRay {i j : TripodBranch} {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (tripodRay i r) (tripodRay j s) = if i = j then |r - s| else r + s := by
  have hr' : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hr.2, sub_le_self 1 hr.1⟩
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
  cases i <;> cases j <;> simp only [tripodRay, dist_tripodMk, tripodPreDist, reduceCtorEq,
    ↓reduceIte]
  · rw [coe_clamp01 hr', coe_clamp01 hs', show 1 - r - (1 - s) = -(r - s) by ring, abs_neg]
  · rw [coe_clamp01 hr', coe_clamp01 hs]; ring
  · rw [coe_clamp01 hr', coe_clamp01 hs]; ring
  · rw [coe_clamp01 hr, coe_clamp01 hs']; ring
  · rw [coe_clamp01 hr, coe_clamp01 hs]
  · rw [coe_clamp01 hr, coe_clamp01 hs]
  · rw [coe_clamp01 hr, coe_clamp01 hs']; ring
  · rw [coe_clamp01 hr, coe_clamp01 hs]
  · rw [coe_clamp01 hr, coe_clamp01 hs]

private noncomputable def tripodBranchOf (p : TripodSpace) : TripodBranch :=
  if dist p tripodEndB < 1 then .b
  else if dist p tripodEndC < 1 then .c
  else .a

private lemma tripodRay_branchOf_dist (p : TripodSpace) :
    dist p tripodCenter ∈ Icc (0 : ℝ) 1 ∧
      tripodRay (tripodBranchOf p) (dist p tripodCenter) = p := by
  obtain ⟨⟨i, x⟩, rfl⟩ := SeparationQuotient.surjective_mk p
  change dist (tripodMk i x) tripodCenter ∈ Icc (0 : ℝ) 1 ∧
    tripodRay (tripodBranchOf (tripodMk i x)) (dist (tripodMk i x) tripodCenter) = tripodMk i x
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  cases i
  · have hcenter : dist (tripodMk .a x) tripodCenter = 1 - (x : ℝ) := by
      simp only [tripodCenter, dist_tripodMk, tripodPreDist]
      rw [abs_of_nonpos (by linarith)]
      ring
    have hb : ¬ dist (tripodMk .a x) tripodEndB < 1 := by
      simp only [tripodEndB, dist_tripodMk, tripodPreDist]; linarith
    have hc : ¬ dist (tripodMk .a x) tripodEndC < 1 := by
      simp only [tripodEndC, dist_tripodMk, tripodPreDist]; linarith
    refine ⟨?_, ?_⟩
    · rw [hcenter]; exact ⟨by linarith, by linarith⟩
    · simp only [tripodBranchOf, hb, hc, ↓reduceIte, hcenter, tripodRay]
      congr 1; ext; rw [show 1 - (1 - (x : ℝ)) = (x : ℝ) by ring, coe_clamp01 x.2]
  · have hcenter : dist (tripodMk .b x) tripodCenter = (x : ℝ) := by
      simp only [tripodCenter, dist_tripodMk, tripodPreDist]; ring
    refine ⟨by rw [hcenter]; exact x.2, ?_⟩
    rcases eq_or_lt_of_le hx0 with hx_zero | hx_pos
    · have hx_eq : x = ⟨0, le_rfl, zero_le_one⟩ := by ext; exact hx_zero.symm
      rw [hcenter, ← hx_zero, tripodRay_zero, hx_eq, tripodCenter_eq_b_zero]
    · have hb : dist (tripodMk .b x) tripodEndB < 1 := by
        simp only [tripodEndB, dist_tripodMk, tripodPreDist]
        rw [abs_of_nonpos (by linarith)]; linarith
      simp only [tripodBranchOf, hb, ↓reduceIte, hcenter, tripodRay]
      congr 1; ext; exact coe_clamp01 x.2
  · have hcenter : dist (tripodMk .c x) tripodCenter = (x : ℝ) := by
      simp only [tripodCenter, dist_tripodMk, tripodPreDist]; ring
    refine ⟨by rw [hcenter]; exact x.2, ?_⟩
    rcases eq_or_lt_of_le hx0 with hx_zero | hx_pos
    · have hx_eq : x = ⟨0, le_rfl, zero_le_one⟩ := by ext; exact hx_zero.symm
      rw [hcenter, ← hx_zero, tripodRay_zero, hx_eq, tripodCenter_eq_c_zero]
    · have hb : ¬ dist (tripodMk .c x) tripodEndB < 1 := by
        simp only [tripodEndB, dist_tripodMk, tripodPreDist]; linarith
      have hc : dist (tripodMk .c x) tripodEndC < 1 := by
        simp only [tripodEndC, dist_tripodMk, tripodPreDist]
        rw [abs_of_nonpos (by linarith)]; linarith
      simp only [tripodBranchOf, hb, hc, ↓reduceIte, hcenter, tripodRay]
      congr 1; ext; exact coe_clamp01 x.2

private noncomputable def tripodJoin (i j : TripodBranch) (u : ℝ) : TripodSpace :=
  if u ≤ 0 then tripodRay i (-u) else tripodRay j u

private lemma tripodJoin_dist {i j : TripodBranch} (hij : i ≠ j) {u v : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    dist (tripodJoin i j u) (tripodJoin i j v) = |u - v| := by
  dsimp only [tripodJoin]
  split_ifs with hu0 hv0
  · rw [dist_tripodRay ⟨by linarith, by linarith [hu.1]⟩ ⟨by linarith, by linarith [hv.1]⟩]
    simp only [↓reduceIte, show -u - -v = -(u - v) by ring, abs_neg]
  · rw [dist_tripodRay ⟨by linarith, by linarith [hu.1]⟩ ⟨by linarith, hv.2⟩]
    simp only [hij, ↓reduceIte]
    rw [abs_of_nonpos (by linarith)]
    ring
  · rw [dist_tripodRay ⟨by linarith, hu.2⟩ ⟨by linarith, by linarith [hv.1]⟩]
    simp only [hij.symm, ↓reduceIte]
    rw [abs_of_nonneg (by linarith)]
    ring
  · rw [dist_tripodRay ⟨by linarith, hu.2⟩ ⟨by linarith, hv.2⟩]
    simp only [↓reduceIte]

private lemma tripodJoin_dist_ray {i j k : TripodBranch} (hij : i ≠ j) {u w : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    dist (tripodJoin i j u) (tripodRay k w) =
      if k = i then |u + w| else if k = j then |u - w| else |u| + w := by
  dsimp only [tripodJoin]
  split_ifs with hu0 hki hkj hki' hkj'
  · subst hki
    rw [dist_tripodRay ⟨by linarith, by linarith [hu.1]⟩ hw]
    simp only [↓reduceIte, show -u - w = -(u + w) by ring, abs_neg]
  · subst hkj
    rw [dist_tripodRay ⟨by linarith, by linarith [hu.1]⟩ hw]
    simp only [hij, ↓reduceIte]
    rw [abs_of_nonpos (by linarith [hw.1])]
    ring
  · rw [dist_tripodRay ⟨by linarith, by linarith [hu.1]⟩ hw]
    simp only [Ne.symm hki, ↓reduceIte]
    rw [abs_of_nonpos hu0]
  · subst hki'
    rw [dist_tripodRay ⟨by linarith, hu.2⟩ hw]
    simp only [hij.symm, ↓reduceIte]
    rw [abs_of_nonneg (by linarith [hw.1])]
  · subst hkj'
    rw [dist_tripodRay ⟨by linarith, hu.2⟩ hw]
    simp only [↓reduceIte]
  · rw [dist_tripodRay ⟨by linarith, hu.2⟩ hw]
    simp only [Ne.symm hkj', ↓reduceIte]
    rw [abs_of_nonneg (by linarith)]

private lemma isGeodesicSegment_tripodRay_same (i : TripodBranch) {r s : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    TauCeti.IsGeodesicSegment (fun t ↦ tripodRay i ((1 - t) * r + t * s))
      (tripodRay i r) (tripodRay i s) := by
  refine ⟨by simp, by simp, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hm₁ : (1 - t₁) * r + t₁ * s ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hr.1, hs.1, ht₁.1, ht₁.2], by nlinarith [hr.2, hs.2, ht₁.1, ht₁.2]⟩
  have hm₂ : (1 - t₂) * r + t₂ * s ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hr.1, hs.1, ht₂.1, ht₂.2], by nlinarith [hr.2, hs.2, ht₂.1, ht₂.2]⟩
  rw [dist_tripodRay hm₁ hm₂, dist_tripodRay hr hs]
  simp only [↓reduceIte,
    show (1 - t₁) * r + t₁ * s - ((1 - t₂) * r + t₂ * s) = (t₁ - t₂) * -(r - s) by ring,
    abs_mul, abs_neg]

private lemma isGeodesicSegment_tripodRay_diff {i j : TripodBranch} (hij : i ≠ j) {r s : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    TauCeti.IsGeodesicSegment (fun t ↦ tripodJoin i j ((1 - t) * (-r) + t * s))
      (tripodRay i r) (tripodRay j s) := by
  refine ⟨?_, ?_, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · dsimp only [tripodJoin]
    simp only [sub_zero, one_mul, zero_mul, add_zero, Left.neg_nonpos_iff, hr.1, ↓reduceIte,
      neg_neg]
  · dsimp only [tripodJoin]
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [tripodRay_zero]
    · simp [sub_self, zero_mul, one_mul, zero_add, not_le.2 hs_pos]
  · have hm₁ : (1 - t₁) * (-r) + t₁ * s ∈ Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith [hr.2, hs.1, ht₁.1, ht₁.2], by nlinarith [hr.1, hs.2, ht₁.1, ht₁.2]⟩
    have hm₂ : (1 - t₂) * (-r) + t₂ * s ∈ Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith [hr.2, hs.1, ht₂.1, ht₂.2], by nlinarith [hr.1, hs.2, ht₂.1, ht₂.2]⟩
    rw [tripodJoin_dist hij hm₁ hm₂, dist_tripodRay hr hs]
    simp only [hij, ↓reduceIte,
      show (1 - t₁) * (-r) + t₁ * s - ((1 - t₂) * (-r) + t₂ * s) = (t₁ - t₂) * (r + s) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hr.1 hs.1)]

private noncomputable def tripodGeodesic (p q : TripodSpace) (t : ℝ) : TripodSpace :=
  let i := tripodBranchOf p
  let j := tripodBranchOf q
  let r := dist p tripodCenter
  let s := dist q tripodCenter
  if i = j then tripodRay i ((1 - t) * r + t * s)
  else tripodJoin i j ((1 - t) * (-r) + t * s)

private lemma isGeodesicSegment_tripodGeodesic (p q : TripodSpace) :
    TauCeti.IsGeodesicSegment (tripodGeodesic p q) p q := by
  obtain ⟨hr, hp⟩ := tripodRay_branchOf_dist p
  obtain ⟨hs, hq⟩ := tripodRay_branchOf_dist q
  change TauCeti.IsGeodesicSegment
    (fun t ↦ if tripodBranchOf p = tripodBranchOf q then
      tripodRay (tripodBranchOf p) ((1 - t) * dist p tripodCenter + t * dist q tripodCenter)
    else tripodJoin (tripodBranchOf p) (tripodBranchOf q)
      ((1 - t) * (-dist p tripodCenter) + t * dist q tripodCenter)) p q
  split_ifs with hij
  · convert isGeodesicSegment_tripodRay_same (tripodBranchOf p) hr hs
    · exact hp.symm
    · rw [hij]; exact hq.symm
  · convert isGeodesicSegment_tripodRay_diff hij hr hs
    · exact hp.symm
    · exact hq.symm

private lemma tripodGeodesic_dist_sq_le (p q z : TripodSpace) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (tripodGeodesic p q t) z ^ 2 ≤
      (1 - t) * dist p z ^ 2 + t * dist q z ^ 2 - t * (1 - t) * dist p q ^ 2 := by
  obtain ⟨hr, hp⟩ := tripodRay_branchOf_dist p
  obtain ⟨hs, hq⟩ := tripodRay_branchOf_dist q
  obtain ⟨hw, hz⟩ := tripodRay_branchOf_dist z
  set i := tripodBranchOf p
  set j := tripodBranchOf q
  set k := tripodBranchOf z
  set r := dist p tripodCenter
  set s := dist q tripodCenter
  set w := dist z tripodCenter
  change dist (if i = j then tripodRay i ((1 - t) * r + t * s)
    else tripodJoin i j ((1 - t) * (-r) + t * s)) z ^ 2 ≤ _
  conv in dist p z => rw [← hp, ← hz]
  conv in dist q z => rw [← hq, ← hz]
  conv in dist p q => rw [← hp, ← hq]
  conv in dist _ z => rw [← hz]
  split_ifs with hij
  · have hm : (1 - t) * r + t * s ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hr.1, hs.1, ht.1, ht.2], by nlinarith [hr.2, hs.2, ht.1, ht.2]⟩
    rw [← hij, dist_tripodRay hm hw, dist_tripodRay hr hw, dist_tripodRay hs hw,
      dist_tripodRay hr hs]
    simp only [↓reduceIte]
    split_ifs with hik
    · rw [sq_abs, sq_abs, sq_abs, sq_abs]; linarith [show
        ((1 - t) * r + t * s - w) ^ 2 =
          (1 - t) * (r - w) ^ 2 + t * (s - w) ^ 2 - t * (1 - t) * (r - s) ^ 2 by ring]
    · rw [sq_abs]; linarith [show
        ((1 - t) * r + t * s + w) ^ 2 =
          (1 - t) * (r + w) ^ 2 + t * (s + w) ^ 2 - t * (1 - t) * (r - s) ^ 2 by ring]
  · have hij' : j ≠ i := fun h ↦ hij h.symm
    have hu : (1 - t) * (-r) + t * s ∈ Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith [hr.2, hs.1, ht.1, ht.2], by nlinarith [hr.1, hs.2, ht.1, ht.2]⟩
    rw [tripodJoin_dist_ray hij hu hw, dist_tripodRay hr hw, dist_tripodRay hs hw,
      dist_tripodRay hr hs]
    simp only [hij, ↓reduceIte]
    by_cases hki : k = i
    · rw [hki]
      simp only [hij', ↓reduceIte]
      rw [sq_abs, sq_abs]; linarith [show
        ((1 - t) * (-r) + t * s + w) ^ 2 =
          (1 - t) * (r - w) ^ 2 + t * (s + w) ^ 2 - t * (1 - t) * (r + s) ^ 2 by ring]
    · by_cases hkj : k = j
      · rw [hkj]
        simp only [hij, hij', ↓reduceIte]
        rw [sq_abs, sq_abs]; linarith [show
          ((1 - t) * (-r) + t * s - w) ^ 2 =
            (1 - t) * (r + w) ^ 2 + t * (s - w) ^ 2 - t * (1 - t) * (r + s) ^ 2 by ring]
      · simp only [hki, hkj, Ne.symm hki, Ne.symm hkj, ↓reduceIte]
        set u : ℝ := (1 - t) * (-r) + t * s
        have habs_u : |u| ≤ (1 - t) * r + t * s :=
          abs_le.2 ⟨by dsimp [u]; nlinarith [hr.1, hs.1, ht.1, ht.2],
            by dsimp [u]; nlinarith [hr.1, hs.1, ht.1, ht.2]⟩
        have hsq_u : u ^ 2 = (1 - t) * r ^ 2 + t * s ^ 2 - t * (1 - t) * (r + s) ^ 2 := by
          dsimp [u]; ring
        nlinarith [sq_abs u, abs_nonneg u, hw.1, habs_u, hsq_u]

instance instIsGeodesicSpaceTripodSpace : TauCeti.IsGeodesicSpace TripodSpace where
  exists_isGeodesicSegment p q := ⟨tripodGeodesic p q, isGeodesicSegment_tripodGeodesic p q⟩

instance instIsUniquelyGeodesicSpaceTripodSpace : IsUniquelyGeodesicSpace TripodSpace :=
  IsUniquelyGeodesicSpace.of_eqOn fun {p q γ₁ γ₂} hγ₁ hγ₂ t ht ↦ by
    have heq : ∀ {η : ℝ → TripodSpace}, TauCeti.IsGeodesicSegment η p q →
        tripodGeodesic p q t = η t := by
      intro η hη
      have hcat := tripodGeodesic_dist_sq_le p q (η t) ht
      rw [hη.dist_source_apply ht, dist_comm q (η t), hη.dist_apply_target ht] at hcat
      have hzero : (1 - t) * (t * dist p q) ^ 2 + t * ((1 - t) * dist p q) ^ 2 -
          t * (1 - t) * dist p q ^ 2 = 0 := by ring
      rw [hzero] at hcat
      have hd0 : dist (tripodGeodesic p q t) (η t) = 0 :=
        le_antisymm (by nlinarith [dist_nonneg (x := tripodGeodesic p q t) (y := η t)]) dist_nonneg
      exact dist_eq_zero.1 hd0
    exact (heq hγ₁).symm.trans (heq hγ₂)

instance instIsPUniformlyConvexMetricSpaceTripodSpace :
    IsPUniformlyConvexMetricSpace TripodSpace 2 2 where
  toIsUniquelyGeodesicSpace := instIsUniquelyGeodesicSpaceTripodSpace
  one_lt_p := one_lt_two
  c_pos := two_pos
  dist_rpow_le p q z {t} ht := by
    have heq := eqOn_uniqueGeodesic_of_isGeodesicSegment (isGeodesicSegment_tripodGeodesic p q) ht
    rw [← heq]
    simpa only [Real.rpow_two, div_self (two_ne_zero (α := ℝ)), one_mul] using
      tripodGeodesic_dist_sq_le p q z ht

private lemma uniqueGeodesic_tripodRay_same (i : TripodBranch) {r s t : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    uniqueGeodesic (tripodRay i r) (tripodRay i s) t = tripodRay i ((1 - t) * r + t * s) :=
  (eqOn_uniqueGeodesic_of_isGeodesicSegment (isGeodesicSegment_tripodRay_same i hr hs) ht).symm

private lemma uniqueGeodesic_tripodRay_diff {i j : TripodBranch} (hij : i ≠ j) {r s t : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    uniqueGeodesic (tripodRay i r) (tripodRay j s) t =
      tripodJoin i j ((1 - t) * (-r) + t * s) :=
  (eqOn_uniqueGeodesic_of_isGeodesicSegment (isGeodesicSegment_tripodRay_diff hij hr hs) ht).symm

end TripodGeodesicStructure

section Proposition51

private lemma tripodRay_one_ne_center (i : TripodBranch) :
    tripodCenter ≠ tripodRay i 1 := by
  intro h
  have hd : dist (tripodRay i 0) (tripodRay i 1) = 1 := by
    rw [dist_tripodRay ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
    norm_num
  rw [tripodRay_zero, h, dist_self] at hd
  exact zero_ne_one hd

private lemma tripodRay_one_ne_of_ne {i j : TripodBranch} (hij : i ≠ j) :
    tripodRay i 1 ≠ tripodRay j 1 := by
  intro h
  have hd : dist (tripodRay i 1) (tripodRay j 1) = 2 := by
    rw [dist_tripodRay ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩]
    simp only [hij, ↓reduceIte]
    norm_num
  rw [h, dist_self] at hd
  norm_num at hd

private lemma tripod_c1_hasDerivWithinAt_ray_zero {f : TripodSpace → ℝ}
    (hf : IsGeodesicallyC1On univ f) (i : TripodBranch) :
    HasDerivWithinAt (fun r : ℝ ↦ f (tripodRay i r)) 0 (Icc (0 : ℝ) 1) 0 := by
  have hf' := (isGeodesicallyC1On_iff.1 hf).2
  let g : TripodBranch → ℝ → ℝ := fun k r ↦ f (tripodRay k r)
  have hg_c1 (k : TripodBranch) : ContDiffOn ℝ 1 (g k) (Icc (0 : ℝ) 1) := by
    have hc1 := hf' tripodCenter (mem_univ _) (tripodRay k 1) (mem_univ _)
      (tripodRay_one_ne_center k)
    rw [isGeodesicallyC1Along_iff] at hc1
    refine hc1.congr fun t ht ↦ ?_
    rw [CenteredGeodesic.ofEndpoint_apply, ← tripodRay_zero k,
      uniqueGeodesic_tripodRay_same k ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ht]
    simp [g]
  let d : TripodBranch → ℝ := fun k ↦ derivWithin (g k) (Icc (0 : ℝ) 1) 0
  have hg_deriv (k : TripodBranch) : HasDerivWithinAt (g k) (d k) (Icc (0 : ℝ) 1) 0 :=
    ((hg_c1 k).differentiableOn one_ne_zero 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt
  have hrel {k l : TripodBranch} (hkl : k ≠ l) : d l = -d k := by
    let h : ℝ → ℝ := fun t ↦ f (CenteredGeodesic.ofEndpoint (tripodRay k 1) (tripodRay l 1) t)
    have hh_c1 : ContDiffOn ℝ 1 h (Icc (0 : ℝ) 1) := by
      simpa only [isGeodesicallyC1Along_iff] using
        hf' (tripodRay k 1) (mem_univ _) (tripodRay l 1) (mem_univ _)
          (tripodRay_one_ne_of_ne hkl)
    have hh_diff : DifferentiableAt ℝ h (1 / 2) :=
      (hh_c1.contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))).differentiableAt one_ne_zero
    set D : ℝ := deriv h (1 / 2)
    have hleft : D = -2 * d k := by
      have haff : HasDerivWithinAt (fun t : ℝ ↦ 1 - 2 * t) (-2) (Icc (0 : ℝ) (1 / 2)) (1 / 2) := by
        have hsub := (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub
          ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 : ℝ))
        exact ((hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by ring)).hasDerivWithinAt
      have hmaps : MapsTo (fun t : ℝ ↦ 1 - 2 * t) (Icc (0 : ℝ) (1 / 2)) (Icc (0 : ℝ) 1) :=
        fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hg0 : HasDerivWithinAt (g k) (d k) (Icc (0 : ℝ) 1) (1 - 2 * (1 / 2)) := by
        convert hg_deriv k using 1; ring
      have hcomp := hg0.comp (1 / 2 : ℝ) haff hmaps
      have heq_left : EqOn (fun t : ℝ ↦ g k (1 - 2 * t)) h (Icc (0 : ℝ) (1 / 2)) := by
        intro t ht
        have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
        dsimp only [g, h]
        rw [CenteredGeodesic.ofEndpoint_apply,
          uniqueGeodesic_tripodRay_diff hkl ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ htIcc]
        dsimp only [tripodJoin]
        have hu0 : (1 - t) * (-1) + t * 1 ≤ 0 := by linarith [ht.2]
        simp only [hu0, ↓reduceIte]
        congr 2; ring
      have hh_left := (hcomp.congr heq_left.symm (heq_left ⟨by norm_num, le_rfl⟩).symm).congr_deriv
        (by ring : d k * (-2) = -2 * d k)
      have heqL := UniqueDiffWithinAt.eq (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2)
        ⟨by norm_num, le_rfl⟩) hh_diff.hasDerivAt.hasDerivWithinAt hh_left
      dsimp only [D]
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heqL
    have hright : D = 2 * d l := by
      have haff : HasDerivWithinAt (fun t : ℝ ↦ 2 * t - 1) 2 (Icc (1 / 2 : ℝ) 1) (1 / 2) := by
        have hsub := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 : ℝ)).sub_const 1
        exact (hsub.congr_deriv (by ring)).hasDerivWithinAt
      have hmaps : MapsTo (fun t : ℝ ↦ 2 * t - 1) (Icc (1 / 2 : ℝ) 1) (Icc (0 : ℝ) 1) :=
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hg0 : HasDerivWithinAt (g l) (d l) (Icc (0 : ℝ) 1) (2 * (1 / 2) - 1) := by
        convert hg_deriv l using 1; ring
      have hcomp := hg0.comp (1 / 2 : ℝ) haff hmaps
      have heq_right : EqOn (fun t : ℝ ↦ g l (2 * t - 1)) h (Icc (1 / 2 : ℝ) 1) := by
        intro t ht
        have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1, ht.2⟩
        dsimp only [g, h]
        rw [CenteredGeodesic.ofEndpoint_apply,
          uniqueGeodesic_tripodRay_diff hkl ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ htIcc]
        dsimp only [tripodJoin]
        rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
        · norm_num [tripodRay_zero]
        · have hu_pos : ¬ (1 - t) * (-1 : ℝ) + t * 1 ≤ 0 := by linarith
          simp only [hu_pos, ↓reduceIte]
          congr 2; ring
      have hh_right :=
        (hcomp.congr heq_right.symm (heq_right ⟨le_rfl, by norm_num⟩).symm).congr_deriv
          (by ring : d l * 2 = 2 * d l)
      have heqL := UniqueDiffWithinAt.eq (uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 1) (1 / 2)
        ⟨le_rfl, by norm_num⟩) hh_diff.hasDerivAt.hasDerivWithinAt hh_right
      dsimp only [D]
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heqL
    linarith
  have hab : d .b = -d .a := hrel (by decide)
  have hbc : d .c = -d .b := hrel (by decide)
  have hac : d .c = -d .a := hrel (by decide)
  have hzero : d i = 0 := by cases i <;> linarith
  exact hzero ▸ hg_deriv i

private lemma tripod_c1_tendsto_zero_center {f : TripodSpace → ℝ}
    (hf : IsGeodesicallyC1On univ f) (γ : CenteredGeodesic TripodSpace tripodCenter) :
    Tendsto (fun t : ℝ ↦ (f (γ t) - f tripodCenter) / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set q : TripodSpace := γ.endpoint
  obtain ⟨hr, hq⟩ := tripodRay_branchOf_dist q
  set i := tripodBranchOf q
  set r := dist q tripodCenter
  have hg : HasDerivWithinAt (fun u : ℝ ↦ f (tripodRay i u)) 0 (Icc (0 : ℝ) 1) (0 * r) := by
    convert tripod_c1_hasDerivWithinAt_ray_zero hf i using 1; ring
  have hlin : HasDerivWithinAt (fun t : ℝ ↦ t * r) r (Icc (0 : ℝ) 1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const r).congr_deriv (one_mul r) |>.hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ ↦ t * r) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    fun t ht ↦ ⟨mul_nonneg ht.1 hr.1, by nlinarith [ht.1, ht.2, hr.1, hr.2]⟩
  have hcomp := (hg.comp (0 : ℝ) hlin hmaps).congr_deriv (zero_mul r)
  have hcomp_ioi : HasDerivWithinAt (fun t : ℝ ↦ f (tripodRay i (t * r))) 0 (Ioi (0 : ℝ)) 0 :=
    hcomp.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one)
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi (0 : ℝ))).1 hcomp_ioi
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [(Metric.tendsto_nhds.1 hs) ε hε, Ioo_mem_nhdsGT zero_lt_one] with t ht1 ht2
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht2.1.le, ht2.2.le⟩
  have hγt : γ t = tripodRay i (t * r) := by
    change uniqueGeodesic tripodCenter q t = tripodRay i (t * r)
    rw [← tripodRay_zero i, ← hq, uniqueGeodesic_tripodRay_same i ⟨le_rfl, zero_le_one⟩ hr htIcc]
    ring_nf
  have hq_eq : (f (γ t) - f tripodCenter) / t =
      slope (fun u : ℝ ↦ f (tripodRay i (u * r))) 0 t := by
    rw [slope_def_field, hγt, zero_mul, tripodRay_zero, sub_zero]
  rwa [hq_eq]

/-- **Proposition 5.1** (directional derivative form, `arXiv:2607.20677v1` lines
1234–1325, 1331): every geodesically `C¹` function `f : TripodSpace → ℝ` is directionally
differentiable in every direction at `tripodCenter` with directional derivative `0`. -/
theorem tripod_c1_dirDeriv_center_eq_zero {f : TripodSpace → ℝ}
    (hf : IsGeodesicallyC1On univ f) (q : TripodSpace) :
    IsDirDiffAt (ofRealFn f) tripodCenter (CenteredGeodesic.ofEndpoint tripodCenter q) ∧
      dirDeriv (ofRealFn f) tripodCenter (CenteredGeodesic.ofEndpoint tripodCenter q) = 0 := by
  have hsub_all (η : CenteredGeodesic TripodSpace tripodCenter) :
      geodesicSubslope (ofRealFn f) tripodCenter η = 0 :=
    (hasRadialDirDerivAt_of_tendsto (tripod_c1_tendsto_zero_center hf η)).2.1
  have hsup_all (η : CenteredGeodesic TripodSpace tripodCenter) :
      geodesicSuperslope (ofRealFn f) tripodCenter η = 0 :=
    (hasRadialDirDerivAt_of_tendsto (tripod_c1_tendsto_zero_center hf η)).2.2.1
  set γ := CenteredGeodesic.ofEndpoint tripodCenter q
  have : (𝓝 γ).NeBot := nhds_neBot
  have hdsub : dirSubderiv (ofRealFn f) tripodCenter γ = 0 := by
    rw [dirSubderiv_def, show geodesicSubslope (ofRealFn f) tripodCenter = fun _ ↦ (0 : EReal)
      from funext hsub_all]
    exact liminf_const (f := 𝓝 γ) (0 : EReal)
  have hdsup : dirSuperderiv (ofRealFn f) tripodCenter γ = 0 := by
    rw [dirSuperderiv_def, show geodesicSuperslope (ofRealFn f) tripodCenter = fun _ ↦ (0 : EReal)
      from funext hsup_all]
    exact limsup_const (f := 𝓝 γ) (0 : EReal)
  refine ⟨?_, (hasRadialDirDerivAt_of_tendsto (tripod_c1_tendsto_zero_center hf γ)).2.2.2⟩
  rw [isDirDiffAt_iff]
  exact ⟨by simp, hdsup.trans hdsub.symm,
    hdsub ▸ EReal.coe_ne_bot (0 : ℝ), hdsub ▸ EReal.coe_ne_top (0 : ℝ)⟩

/-- **Proposition 5.1** (steepness form): every geodesically `C¹` function on `TripodSpace` has
vanishing steepness `steepness f tripodCenter = 0` at `tripodCenter`. -/
theorem tripod_c1_steepness_center_eq_zero {f : TripodSpace → ℝ}
    (hf : IsGeodesicallyC1On univ f) :
    steepness f tripodCenter = 0 := by
  rw [steepness_def]
  simp only [ENNReal.iSup_eq_zero]
  intro γ _
  have hγ : γ = CenteredGeodesic.ofEndpoint tripodCenter γ.endpoint :=
    CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint tripodCenter γ.endpoint).symm
  rw [hγ]
  obtain ⟨hdiff, hdir0⟩ := tripod_c1_dirDeriv_center_eq_zero hf γ.endpoint
  rw [hdiff.normDirSuperderiv_eq, normDirDeriv_def, hdir0, zero_div, EReal.coe_zero, EReal.abs_zero]

/-- Non-constant smooth bump `q ↦ dist q tripodCenter ^ 2` on `TripodSpace`, witnessing
non-vacuity of Proposition 5.1. -/
noncomputable def tripodCenterDistSq (q : TripodSpace) : ℝ :=
  dist q tripodCenter ^ 2

@[simp] theorem tripodCenterDistSq_apply (q : TripodSpace) :
    tripodCenterDistSq q = dist q tripodCenter ^ 2 := by rfl

/-- `tripodCenterDistSq` is non-constant (`0` at `tripodCenter` and `1` at `tripodEndA`) and
satisfies `IsGeodesicallyC1On univ tripodCenterDistSq` (non-vacuity witness for Proposition 5.1). -/
theorem isGeodesicallyC1On_tripodCenterDistSq :
    IsGeodesicallyC1On univ tripodCenterDistSq ∧
      tripodCenterDistSq tripodCenter = 0 ∧
      tripodCenterDistSq tripodEndA = 1 := by
  rw [isGeodesicallyC1On_iff]
  refine ⟨⟨?_, fun p _ q _ _ ↦ ?_⟩, ?_, ?_⟩
  · exact ((continuous_id.dist continuous_const).pow 2).continuousOn
  · rw [isGeodesicallyC1Along_iff]
    obtain ⟨hr, hp⟩ := tripodRay_branchOf_dist p
    obtain ⟨hs, hq⟩ := tripodRay_branchOf_dist q
    set i := tripodBranchOf p
    set j := tripodBranchOf q
    set r := dist p tripodCenter
    set s := dist q tripodCenter
    by_cases hij : i = j
    · have hpoly : ContDiff ℝ 1 (fun t : ℝ ↦ ((1 - t) * r + t * s) ^ 2) := by fun_prop
      refine hpoly.contDiffOn.congr fun t ht ↦ ?_
      have hm : (1 - t) * r + t * s ∈ Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [hr.1, hs.1, ht.1, ht.2], by nlinarith [hr.2, hs.2, ht.1, ht.2]⟩
      rw [CenteredGeodesic.ofEndpoint_apply, tripodCenterDistSq_apply]
      conv in uniqueGeodesic p q t => rw [← hp, ← hq, ← hij]
      rw [uniqueGeodesic_tripodRay_same i hr hs ht, ← tripodRay_zero i,
        dist_tripodRay hm ⟨le_rfl, zero_le_one⟩]
      simp only [↓reduceIte, sub_zero, sq_abs]
    · have hpoly : ContDiff ℝ 1 (fun t : ℝ ↦ ((1 - t) * (-r) + t * s) ^ 2) := by fun_prop
      refine hpoly.contDiffOn.congr fun t ht ↦ ?_
      have hu : (1 - t) * (-r) + t * s ∈ Icc (-1 : ℝ) 1 :=
        ⟨by nlinarith [hr.2, hs.1, ht.1, ht.2], by nlinarith [hr.1, hs.2, ht.1, ht.2]⟩
      rw [CenteredGeodesic.ofEndpoint_apply, tripodCenterDistSq_apply]
      conv in uniqueGeodesic p q t => rw [← hp, ← hq]
      rw [uniqueGeodesic_tripodRay_diff hij hr hs ht, ← tripodRay_zero i,
        tripodJoin_dist_ray hij hu ⟨le_rfl, zero_le_one⟩]
      simp only [↓reduceIte, add_zero, sq_abs]
  · simp [tripodCenterDistSq]
  · simp [tripodCenterDistSq, tripodEndA, tripodCenter, tripodPreDist]

end Proposition51

section Example52

/-- Weighted squared-distance barycenter objective on `TripodSpace` with respect to the three
outer vertices `(a, 0)`, `(b, 1)`, and `(c, 1)` (Example 5.2, display at line 1337). -/
noncomputable def tripodBarycenter (α β γ : ℝ) (q : TripodSpace) : ℝ :=
  α * dist q (tripodMk .a ⟨0, le_rfl, zero_le_one⟩) ^ 2 +
    β * dist q (tripodMk .b ⟨1, zero_le_one, le_rfl⟩) ^ 2 +
    γ * dist q (tripodMk .c ⟨1, zero_le_one, le_rfl⟩) ^ 2

theorem tripodBarycenter_def (α β γ : ℝ) (q : TripodSpace) :
    tripodBarycenter α β γ q =
      α * dist q tripodEndA ^ 2 + β * dist q tripodEndB ^ 2 + γ * dist q tripodEndC ^ 2 := by rfl

private lemma dirDeriv_tripodCenter_ray1 {f : TripodSpace → ℝ} (i : TripodBranch) {g : ℝ → ℝ}
    {d : ℝ} (hderiv : HasDerivAt g d 0)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, f (tripodRay i t) = g t) :
    dirDeriv (ofRealFn f) tripodCenter (CenteredGeodesic.ofEndpoint tripodCenter (tripodRay i 1)) =
      d := by
  have hs := hderiv.tendsto_slope_zero_right
  have htend : Tendsto (fun t : ℝ ↦
      (f (CenteredGeodesic.ofEndpoint tripodCenter (tripodRay i 1) t) - f tripodCenter) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [(Metric.tendsto_nhds.1 hs) ε hε, Ioo_mem_nhdsGT zero_lt_one] with t ht1 ht2
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht2.1.le, ht2.2.le⟩
    have hγt : CenteredGeodesic.ofEndpoint tripodCenter (tripodRay i 1) t = tripodRay i t := by
      rw [CenteredGeodesic.ofEndpoint_apply, ← tripodRay_zero i,
        uniqueGeodesic_tripodRay_same i ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ htIcc]
      ring_nf
    have hq : (f (CenteredGeodesic.ofEndpoint tripodCenter (tripodRay i 1) t) -
        f tripodCenter) / t = t⁻¹ • (g (0 + t) - g 0) := by
      rw [hγt, ← tripodRay_zero i, heq t htIcc, heq 0 ⟨le_rfl, zero_le_one⟩, zero_add]
      simp [smul_eq_mul, div_eq_inv_mul]
    rwa [hq]
  exact (hasRadialDirDerivAt_of_tendsto htend).2.2.2

/-- **Example 5.2** (`arXiv:2607.20677v1` lines 1333–1340, 1407): the barycenter
objective `tripodBarycenter α β γ` is geodesically `C¹` on `TripodSpace` if and only if
`α = 0 ∧ β = 0 ∧ γ = 0`. -/
theorem isGeodesicallyC1On_tripodBarycenter_iff (α β γ : ℝ) :
    IsGeodesicallyC1On univ (tripodBarycenter α β γ) ↔ α = 0 ∧ β = 0 ∧ γ = 0 := by
  refine ⟨fun hf ↦ ?_, fun ⟨hα, hβ, hγ⟩ ↦ ?_⟩
  · have hpoly (s₁ s₂ s₃ : ℝ) : HasDerivAt
        (fun t : ℝ ↦ α * (t + s₁) ^ 2 + β * (t + s₂) ^ 2 + γ * (t + s₃) ^ 2)
        (2 * α * s₁ + 2 * β * s₂ + 2 * γ * s₃) 0 := by
      have h1 := (((hasDerivAt_id (0 : ℝ)).add_const s₁).pow 2).const_mul α
      have h2 := (((hasDerivAt_id (0 : ℝ)).add_const s₂).pow 2).const_mul β
      have h3 := (((hasDerivAt_id (0 : ℝ)).add_const s₃).pow 2).const_mul γ
      exact ((h1.add h2).add h3).congr_deriv (by simp; ring)
    have h0a := (tripod_c1_dirDeriv_center_eq_zero hf (tripodRay .a 1)).2
    have h0b := (tripod_c1_dirDeriv_center_eq_zero hf (tripodRay .b 1)).2
    have h0c := (tripod_c1_dirDeriv_center_eq_zero hf (tripodRay .c 1)).2
    have hda : dirDeriv (ofRealFn (tripodBarycenter α β γ)) tripodCenter
        (CenteredGeodesic.ofEndpoint tripodCenter (tripodRay .a 1)) =
        2 * α * (-1) + 2 * β * 1 + 2 * γ * 1 := by
      refine dirDeriv_tripodCenter_ray1 .a (hpoly (-1) 1 1) fun t ht ↦ ?_
      rw [tripodBarycenter_def, ← tripodRay_one_a, ← tripodRay_one_b, ← tripodRay_one_c,
        dist_tripodRay ht ⟨zero_le_one, le_rfl⟩, dist_tripodRay ht ⟨zero_le_one, le_rfl⟩,
        dist_tripodRay ht ⟨zero_le_one, le_rfl⟩]
      simp [sq_abs, sub_eq_add_neg]
    have hdb : dirDeriv (ofRealFn (tripodBarycenter α β γ)) tripodCenter
        (CenteredGeodesic.ofEndpoint tripodCenter (tripodRay .b 1)) =
        2 * α * 1 + 2 * β * (-1) + 2 * γ * 1 := by
      refine dirDeriv_tripodCenter_ray1 .b (hpoly 1 (-1) 1) fun t ht ↦ ?_
      rw [tripodBarycenter_def, ← tripodRay_one_a, ← tripodRay_one_b, ← tripodRay_one_c,
        dist_tripodRay ht ⟨zero_le_one, le_rfl⟩, dist_tripodRay ht ⟨zero_le_one, le_rfl⟩,
        dist_tripodRay ht ⟨zero_le_one, le_rfl⟩]
      simp [sq_abs, sub_eq_add_neg]
    have hdc : dirDeriv (ofRealFn (tripodBarycenter α β γ)) tripodCenter
        (CenteredGeodesic.ofEndpoint tripodCenter (tripodRay .c 1)) =
        2 * α * 1 + 2 * β * 1 + 2 * γ * (-1) := by
      refine dirDeriv_tripodCenter_ray1 .c (hpoly 1 1 (-1)) fun t ht ↦ ?_
      rw [tripodBarycenter_def, ← tripodRay_one_a, ← tripodRay_one_b, ← tripodRay_one_c,
        dist_tripodRay ht ⟨zero_le_one, le_rfl⟩, dist_tripodRay ht ⟨zero_le_one, le_rfl⟩,
        dist_tripodRay ht ⟨zero_le_one, le_rfl⟩]
      simp [sq_abs, sub_eq_add_neg]
    rw [hda] at h0a; rw [hdb] at h0b; rw [hdc] at h0c
    exact ⟨by linarith, by linarith, by linarith⟩
  · subst hα; subst hβ; subst hγ
    have hzero : tripodBarycenter 0 0 0 = fun _ ↦ 0 := by
      ext q
      simp [tripodBarycenter_def]
    rw [hzero, isGeodesicallyC1On_iff]
    exact ⟨continuousOn_const, fun _ _ _ _ _ ↦ isGeodesicallyC1Along_iff.2 contDiffOn_const⟩

/-- Source-note counterexample for Example 5.2 (line 1337): when `(b, 1)` is repeated in the third
term in place of `(c, 1)`, the nonzero triple `(α, β, γ) = (0, 1, -1)` yields the identically
zero function, which satisfies `IsGeodesicallyC1On univ`. -/
theorem example52_typo_counterexample :
    let α : ℝ := 0
    let β : ℝ := 1
    let γ : ℝ := -1
    ¬ (α = 0 ∧ β = 0 ∧ γ = 0) ∧
      IsGeodesicallyC1On univ (fun q : TripodSpace ↦
        α * dist q (tripodMk .a ⟨0, le_rfl, zero_le_one⟩) ^ 2 +
          β * dist q (tripodMk .b ⟨1, zero_le_one, le_rfl⟩) ^ 2 +
          γ * dist q (tripodMk .b ⟨1, zero_le_one, le_rfl⟩) ^ 2) := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  have hzero : (fun q : TripodSpace ↦
      0 * dist q (tripodMk .a ⟨0, le_rfl, zero_le_one⟩) ^ 2 +
        1 * dist q (tripodMk .b ⟨1, zero_le_one, le_rfl⟩) ^ 2 +
        (-1) * dist q (tripodMk .b ⟨1, zero_le_one, le_rfl⟩) ^ 2) = fun _ ↦ 0 := by
    ext q
    ring
  rw [hzero, isGeodesicallyC1On_iff]
  exact ⟨continuousOn_const, fun _ _ _ _ _ ↦ isGeodesicallyC1Along_iff.2 contDiffOn_const⟩

end Example52

end Papers.arxiv_2607_20677
