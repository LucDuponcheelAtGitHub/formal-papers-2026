module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyuan Deng, Jie Gao, Kevin Lu, Feng
   Luo, Cheng Xin, "Locality Sensitive Hashing in Hyperbolic Space", arXiv:2603.19724v1,
   https://arxiv.org/abs/2603.19724v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19724.Defs
import CslibFrontier.DataStructure.NearNeighbor.Hamming
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Locality Sensitive Hashing for `ℍ²`

Formalization of Section 2 and Appendix B of `arXiv:2603.19724`: the isometry-invariant kinematic
measure on geodesics of the hyperbolic plane `ℍ²`, the exact equivalence between the Poincaré disk
circular-arc hash and the Minkowski hyperboloid half-space hash (`main.tex:467-474`), the exact
integral evaluation Claim `clm:integral` (`main.tex:532-536`, Appendix B `main.tex:839-869`), the
separation measure and collision probability Lemma `lem:collision-prob-hr` (`main.tex:503-556`),
Lemma `lem:log-ratio` (`main.tex:565-567`), and Theorem `thm:lsh-ub-2d` (`main.tex:363-366`).

## Main definitions

* `Papers.«arxiv-2603.19724».deSitterMap`: global `(u, θ) ↦ (u, √(1+u²) cos θ, √(1+u²) sin θ)`
  parametrization of de Sitter space `dS₂` (`u = sinh t`, so `du dθ = cosh t dt dθ`).
* `Papers.«arxiv-2603.19724».kinematicMeasure`: the `SO⁺(1,2)`-invariant kinematic measure `μ` on
  unoriented geodesics of `ℍ²`.
* `Papers.«arxiv-2603.19724».kinematicProbMeasure`: normalized kinematic probability measure `μ_R`
  on geodesics intersecting the hyperbolic disk `B(0, R)`.
* `Papers.«arxiv-2603.19724».geodesicHash`: the random geodesic half-space hash function
  `h_γ(x) ∈ Bool`.

## Main results

* `Papers.«arxiv-2603.19724».kinematic_ball_integral`: Eq. `ball`
  (`∫_0^{2π} ∫_0^R cosh t dt dθ = 2π sinh R`).
* `Papers.«arxiv-2603.19724».diskCircle_eq_minkowski`: exact algebraic equivalence between the
  Poincaré disk circle hash and the Minkowski inner-product hash (`main.tex:468-474`).
* `Papers.«arxiv-2603.19724».claim_integral`: Claim `clm:integral` (`main.tex:532-536`).
* `Papers.«arxiv-2603.19724».kinematicMeasure_separating`,
  `Papers.«arxiv-2603.19724».collisionProb_geodesicHash`,
  `Papers.«arxiv-2603.19724».one_sub_dist_div_le_collisionProb_geodesicHash`: Lemma
  `lem:collision-prob-hr` (`main.tex:503-509`).
* `Papers.«arxiv-2603.19724».log_one_sub_div_log_one_sub_mul_le`: Lemma `lem:log-ratio`
  (`main.tex:565-567`).
* `Papers.«arxiv-2603.19724».lsh_ub_2d`: Theorem `thm:lsh-ub-2d` (`main.tex:363-366`) on any
  hyperbolic disk `closedBall origin R ⊆ ℍ²`.
-/

public section

namespace Papers.arxiv_2603_19724

open MeasureTheory Real Set Metric
open scoped ENNReal

/-! ### De Sitter Parametrization and Equivalence with Poincaré Disk Circular Arcs -/

/-- Parametrization of de Sitter space `dS₂ = {v ∈ ℝ^{1,2} | ⟨v, v⟩ = 1}` in `(u, θ)` coordinates
with `u = sinh t`, so that `du dθ = cosh t dt dθ` is Lebesgue measure. -/
@[nolint defsWithUnderscore] noncomputable def deSitterMap (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, √(1 + p.1 ^ 2) * Real.cos p.2, √(1 + p.1 ^ 2) * Real.sin p.2)

@[fun_prop]
theorem continuous_deSitterMap : Continuous deSitterMap := by unfold deSitterMap; fun_prop

@[fun_prop]
theorem measurable_deSitterMap : Measurable deSitterMap :=
  continuous_deSitterMap.measurable

/-- Under `u = sinh t`, `deSitterMap` gives `(sinh t, cosh t cos θ, cosh t sin θ)` (`main.tex:473`).
-/
theorem deSitterMap_sinh (t θ : ℝ) :
    deSitterMap (Real.sinh t, θ) =
      (Real.sinh t, Real.cosh t * Real.cos θ, Real.cosh t * Real.sin θ) := by
  have h : √(1 + Real.sinh t ^ 2) = Real.cosh t := by
    rw [← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos t).le]
  simp only [deSitterMap, h]

/-- Every point in the image of `deSitterMap` lies on the de Sitter hyperboloid `⟨v, v⟩ = 1`. -/
theorem minkowskiInner_deSitterMap_self (p : ℝ × ℝ) :
    minkowskiInner (deSitterMap p) (deSitterMap p) = 1 := by
  simp only [minkowskiInner_eq, deSitterMap]
  have h1 : 0 ≤ 1 + p.1 ^ 2 := by positivity
  have hsc := Real.sin_sq_add_cos_sq p.2
  have hsq : √(1 + p.1 ^ 2) ^ 2 = 1 + p.1 ^ 2 := Real.sq_sqrt h1
  nlinarith [hsq, hsc]

/-- Euclidean center `c = coth(t) e^{iθ}` of the Poincaré disk geodesic at polar coordinates
`(t, θ)` (`main.tex:468`). -/
@[nolint defsWithUnderscore] noncomputable def diskCircleCenter (t θ : ℝ) : ℂ :=
  ((Real.cosh t / Real.sinh t : ℝ) : ℂ) * Complex.exp (θ * Complex.I)

/-- Euclidean radius `b = 1 / sinh(t)` of the Poincaré disk geodesic at polar coordinates `(t, θ)`
(`main.tex:468`). -/
@[nolint defsWithUnderscore] noncomputable def diskCircleRadius (t : ℝ) : ℝ :=
  1 / Real.sinh t

/-- Exact algebraic equivalence between the Poincaré disk circular-arc hash `‖x - c‖² - b²` and
the Minkowski hyperboloid inner-product hash `⟨x_hyp, u(t, θ)⟩` (`main.tex:468-474`). -/
theorem diskCircle_eq_minkowski {t : ℝ} (ht : 0 < t) (θ : ℝ) (u : PoincareDisk2) :
    ‖u.toComplex - diskCircleCenter t θ‖ ^ 2 - diskCircleRadius t ^ 2 =
      -((1 - ‖u.toComplex‖ ^ 2) / Real.sinh t) *
        minkowskiInner (poincareToHyperboloid u).toVec (deSitterMap (Real.sinh t, θ)) := by
  rw [deSitterMap_sinh, minkowskiInner_eq, Hyperboloid2.toVec_fst, Hyperboloid2.toVec_snd_fst,
    Hyperboloid2.toVec_snd_snd, poincareToHyperboloid_x₀, poincareToHyperboloid_x₁,
    poincareToHyperboloid_x₂]
  set z := u.toComplex
  have hsh : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht).ne'
  have hd : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [u.norm_toComplex_lt_one, norm_nonneg z]
  have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hcs := Real.cosh_sq_sub_sinh_sq t
  have hsc := Real.sin_sq_add_cos_sq θ
  have hcre : (diskCircleCenter t θ).re = Real.cosh t / Real.sinh t * Real.cos θ := by
    simp only [diskCircleCenter, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    ring
  have hcim : (diskCircleCenter t θ).im = Real.cosh t / Real.sinh t * Real.sin θ := by
    simp only [diskCircleCenter, Complex.exp_mul_I, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hnorm : ‖z - diskCircleCenter t θ‖ ^ 2 =
      (z.re - Real.cosh t / Real.sinh t * Real.cos θ) ^ 2 +
      (z.im - Real.cosh t / Real.sinh t * Real.sin θ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hcre, hcim]; ring
  rw [hnorm, diskCircleRadius]
  field_simp
  nlinarith [hz, hcs, hsc]

/-- **Equation `ball` (`main.tex:460`)**: The kinematic integral over the disk `B(0, R)` is
`∫_0^{2π} ∫_0^R cosh t dt dθ = 2 π sinh R`. -/
theorem kinematic_ball_integral (R : ℝ) :
    ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..R, Real.cosh t = 2 * Real.pi * Real.sinh R := by
  have hinner : ∫ t in (0 : ℝ)..R, Real.cosh t = Real.sinh R := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sinh x)
      (Real.continuous_cosh.intervalIntegrable 0 R), Real.sinh_zero, sub_zero]
  simp only [hinner, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-! ### Claim `clm:integral` (`main.tex:532-536`, Appendix B `main.tex:839-869`) -/

/-- Exact value of the reduced outer integral from Claim `clm:integral`. -/
private theorem claim_outer_integral (r : ℝ) :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      Real.tanh (r / 2) * Real.cos θ / √(1 - (Real.tanh (r / 2) * Real.cos θ) ^ 2) = r := by
  set a := Real.tanh (r / 2)
  have ha_lt : |a| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  have h1ma2_pos : 0 < 1 - a ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
  have hsqrt_a : √(1 - a ^ 2) = (Real.cosh (r / 2))⁻¹ := Real.sqrt_one_sub_tanh_sq (r / 2)
  have h1m_pos (θ : ℝ) : 0 < 1 - (a * Real.cos θ) ^ 2 := by
    have h1 : |a * Real.cos θ| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one θ)).trans_lt ha_lt
    nlinarith [sq_abs (a * Real.cos θ), abs_nonneg (a * Real.cos θ)]
  set G : ℝ → ℝ := fun θ => Real.arsinh (a * Real.sin θ / √(1 - a ^ 2))
  have hderiv (θ : ℝ) :
      HasDerivAt G (a * Real.cos θ / √(1 - (a * Real.cos θ) ^ 2)) θ := by
    have hu : HasDerivAt (fun x => a * Real.sin x / √(1 - a ^ 2))
        (a * Real.cos θ / √(1 - a ^ 2)) θ :=
      ((Real.hasDerivAt_sin θ).const_mul a).div_const _
    refine ((Real.hasDerivAt_arsinh _).comp θ hu).congr_deriv ?_
    have hrad : √(1 + (a * Real.sin θ / √(1 - a ^ 2)) ^ 2) =
        √(1 - (a * Real.cos θ) ^ 2) / √(1 - a ^ 2) := by
      have hinside : 1 + (a * Real.sin θ / √(1 - a ^ 2)) ^ 2 =
          (1 - (a * Real.cos θ) ^ 2) / (1 - a ^ 2) := by
        rw [div_pow, Real.sq_sqrt h1ma2_pos.le]
        have hne : 1 - a ^ 2 ≠ 0 := h1ma2_pos.ne'
        have hsc := Real.sin_sq_add_cos_sq θ
        field_simp; nlinarith [hsc]
      rw [hinside, Real.sqrt_div (h1m_pos θ).le]
    have hs1 : √(1 - a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1ma2_pos).ne'
    have hs2 : √(1 - (a * Real.cos θ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (h1m_pos θ)).ne'
    rw [hrad]; field_simp
  have hcont : Continuous (fun θ : ℝ => a * Real.cos θ / √(1 - (a * Real.cos θ) ^ 2)) :=
    (continuous_const.mul Real.continuous_cos).div
      (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_const.mul Real.continuous_cos).pow 2)))
      fun θ => (Real.sqrt_pos.mpr (h1m_pos θ)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
    (hcont.intervalIntegrable _ _)]
  have hratio : a / √(1 - a ^ 2) = Real.sinh (r / 2) := by
    rw [hsqrt_a, div_inv_eq_mul]
    simp only [a, Real.tanh_eq_sinh_div_cosh]
    exact div_mul_cancel₀ _ (Real.cosh_pos _).ne'
  have hG1 : G (Real.pi / 2) = r / 2 := by
    simp only [G, Real.sin_pi_div_two, mul_one, hratio, Real.arsinh_sinh]
  have hG2 : G (-Real.pi / 2) = -(r / 2) := by
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring]
    simp only [G, Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one, neg_div, hratio,
      Real.arsinh_neg, Real.arsinh_sinh]
  rw [hG1, hG2]
  ring

/-- **Claim `clm:integral` (`main.tex:532-536`, Appendix B `main.tex:839-869`)**:
For every real number `r`,
`∫_{-π/2}^{π/2} ∫_0^{artanh(tanh(r/2) cos θ)} cosh t dt dθ = r`. -/
theorem claim_integral (r : ℝ) :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      ∫ t in (0 : ℝ)..(Real.artanh (Real.tanh (r / 2) * Real.cos θ)), Real.cosh t = r := by
  set a := Real.tanh (r / 2)
  have ha_lt : |a| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  have hinner (θ : ℝ) :
      ∫ t in (0 : ℝ)..(Real.artanh (a * Real.cos θ)), Real.cosh t =
        a * Real.cos θ / √(1 - (a * Real.cos θ) ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sinh x)
      (Real.continuous_cosh.intervalIntegrable 0 _), Real.sinh_zero, sub_zero]
    have hmem : a * Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
      refine Set.mem_Ioo.mpr (abs_lt.mp ?_)
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one θ)).trans_lt ha_lt
    exact Real.sinh_artanh hmem
  simp_rw [hinner]
  exact claim_outer_integral r

/-! ### `SO⁺(1,2)` Actions, Invariant Kinematic Measure, and Geodesic Separation -/

/-- Rotation around the time-like axis in `ℝ^{1,2}` by angle `φ`. -/
@[nolint defsWithUnderscore] noncomputable def rot3 (φ : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.1, v.2.1 * Real.cos φ - v.2.2 * Real.sin φ, v.2.1 * Real.sin φ + v.2.2 * Real.cos φ)

/-- Lorentz boost in the `(x₀, x₁)` plane of `ℝ^{1,2}` by rapidity `s`. -/
@[nolint defsWithUnderscore] noncomputable def boost3 (s : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.1 * Real.cosh s + v.2.1 * Real.sinh s, v.1 * Real.sinh s + v.2.1 * Real.cosh s, v.2.2)

@[fun_prop] lemma measurable_rot3 (φ : ℝ) : Measurable (rot3 φ) := by unfold rot3; fun_prop

@[fun_prop] lemma measurable_boost3 (s : ℝ) : Measurable (boost3 s) := by unfold boost3; fun_prop

lemma minkowskiInner_rot3 (φ : ℝ) (u v : ℝ × ℝ × ℝ) :
    minkowskiInner (rot3 φ u) (rot3 φ v) = minkowskiInner u v := by
  simp only [minkowskiInner_eq, rot3]
  have h := Real.sin_sq_add_cos_sq φ
  linear_combination (u.2.1 * v.2.1 + u.2.2 * v.2.2) * h

lemma minkowskiInner_boost3 (s : ℝ) (u v : ℝ × ℝ × ℝ) :
    minkowskiInner (boost3 s u) (boost3 s v) = minkowskiInner u v := by
  simp only [minkowskiInner_eq, boost3]
  have h := Real.cosh_sq_sub_sinh_sq s
  linear_combination (u.2.1 * v.2.1 - u.1 * v.1) * h

lemma rot3_deSitterMap (φ u θ : ℝ) :
    rot3 φ (deSitterMap (u, θ)) = deSitterMap (u, θ + φ) := by
  simp only [rot3, deSitterMap, Real.cos_add, Real.sin_add]
  ext <;> ring

/-- Strip `ℝ × (0, 2π)` parametrizing oriented geodesics with Lebesgue measure `du dθ`. -/
noncomputable def fullGeodesicStrip : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)

/-- The `SO⁺(1,2)`-invariant kinematic measure `μ` on unoriented geodesics of `ℍ²`, realized as
half the pushforward of `du dθ` from `ℝ × (0, 2π)` to `dS₂ ⊆ ℝ³`. -/
@[nolint defsWithUnderscore] noncomputable def kinematicMeasure : Measure (ℝ × ℝ × ℝ) :=
  (ENNReal.ofReal (1 / 2)) • (volume.restrict fullGeodesicStrip).map deSitterMap

/-- The set of de Sitter vectors representing geodesics intersecting the hyperbolic disk `B(0, R)`:
`{v | |v₁| ≤ sinh R}`. -/
@[nolint defsWithUnderscore] def ballGeodesics (R : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {v : ℝ × ℝ × ℝ | |v.1| ≤ Real.sinh R}

/-- The normalized kinematic probability measure `μ_R` on geodesics intersecting `B(0, R)`
(`main.tex:483`). -/
@[nolint defsWithUnderscore] noncomputable def kinematicProbMeasure (R : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (ENNReal.ofReal (4 * Real.pi * Real.sinh R)⁻¹) •
    (volume.restrict (Set.Icc (-Real.sinh R) (Real.sinh R) ×ˢ
      Set.Ioo (0 : ℝ) (2 * Real.pi))).map deSitterMap

/-- Unfolding lemma for `kinematicProbMeasure`. -/
theorem kinematicProbMeasure_eq (R : ℝ) : kinematicProbMeasure R =
    (ENNReal.ofReal (4 * Real.pi * Real.sinh R)⁻¹) • (volume.restrict
      (Set.Icc (-Real.sinh R) (Real.sinh R) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))).map
      deSitterMap := by rw [kinematicProbMeasure]

/-- The random geodesic hash function `h_γ(x) ∈ Bool` assigning a point to one side of the
geodesic `γ` (`main.tex:474`, `main.tex:485`). -/
noncomputable def geodesicHash (v : ℝ × ℝ × ℝ) (x : PoincareDisk2) : Bool :=
  decide (0 ≤ minkowskiInner (poincareToHyperboloid x).toVec v)

theorem geodesicHash_eq_decide (v : ℝ × ℝ × ℝ) (x : PoincareDisk2) :
    geodesicHash v x = decide (0 ≤ minkowskiInner (poincareToHyperboloid x).toVec v) := by
  rw [geodesicHash]

attribute [nolint defsWithUnderscore] fullGeodesicStrip geodesicHash

lemma measurableSet_geodesicHash_eq (x y : PoincareDisk2) :
    MeasurableSet {v : ℝ × ℝ × ℝ | geodesicHash v x = geodesicHash v y} := by
  have hm (p : PoincareDisk2) : Measurable (fun v : ℝ × ℝ × ℝ => geodesicHash v p) := by
    have hcont : Continuous (fun v : ℝ × ℝ × ℝ =>
        minkowskiInner (poincareToHyperboloid p).toVec v) :=
      continuous_minkowskiInner.comp (continuous_const.prodMk continuous_id)
    refine measurable_to_countable' fun b => ?_
    cases b
    · have hset : (fun v => geodesicHash v p) ⁻¹' {false} =
          {v | minkowskiInner (poincareToHyperboloid p).toVec v < 0} := by
        ext v; simp [geodesicHash]
      rw [hset]
      exact measurableSet_lt hcont.measurable measurable_const
    · have hset : (fun v => geodesicHash v p) ⁻¹' {true} =
          {v | 0 ≤ minkowskiInner (poincareToHyperboloid p).toVec v} := by
        ext v; simp [geodesicHash]
      rw [hset]
      exact measurableSet_le measurable_const hcont.measurable
  exact measurableSet_eq_fun (hm x) (hm y)

/-- `kinematicProbMeasure R` is a probability measure for every `R > 0`. -/
theorem isProbabilityMeasure_kinematicProbMeasure {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (kinematicProbMeasure R) := by
  constructor
  rw [kinematicProbMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_deSitterMap MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo]
  have hsh : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [sub_neg_eq_add, ← two_mul, sub_zero, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have hprod : (4 * Real.pi * Real.sinh R)⁻¹ * (2 * Real.sinh R * (2 * Real.pi)) = 1 := by
    field_simp
    ring
  rw [hprod, ENNReal.ofReal_one]

/-- The kinematic measure of `ballGeodesics R` is `2 π sinh R` for `R > 0` (`main.tex:514`). -/
theorem kinematicMeasure_ballGeodesics {R : ℝ} (hR : 0 < R) :
    kinematicMeasure (ballGeodesics R) = ENNReal.ofReal (2 * Real.pi * Real.sinh R) := by
  have hmeas : MeasurableSet (ballGeodesics R) :=
    measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const
  rw [kinematicMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_deSitterMap hmeas, Measure.restrict_apply
    (measurable_deSitterMap hmeas)]
  have hpre : deSitterMap ⁻¹' ballGeodesics R ∩ fullGeodesicStrip =
      Set.Icc (-Real.sinh R) (Real.sinh R) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
    ext ⟨u, θ⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, ballGeodesics, deSitterMap, Set.mem_ofPred_eq,
      fullGeodesicStrip, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc, abs_le]
  rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo,
    sub_neg_eq_add, ← two_mul, sub_zero, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- `kinematicProbMeasure R S` equals `kinematicMeasure (S ∩ ballGeodesics R) / (2 π sinh R)`. -/
theorem kinematicProbMeasure_apply {R : ℝ} (hR : 0 < R) {S : Set (ℝ × ℝ × ℝ)}
    (hS : MeasurableSet S) :
    kinematicProbMeasure R S =
      ENNReal.ofReal (2 * Real.pi * Real.sinh R)⁻¹ * kinematicMeasure (S ∩ ballGeodesics R) := by
  have hball : MeasurableSet (ballGeodesics R) :=
    measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const
  have hpre : deSitterMap ⁻¹' (S ∩ ballGeodesics R) ∩ fullGeodesicStrip =
      deSitterMap ⁻¹' S ∩ (Set.Icc (-Real.sinh R) (Real.sinh R) ×ˢ
        Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
    ext ⟨u, θ⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, ballGeodesics, deSitterMap, Set.mem_ofPred_eq,
      fullGeodesicStrip, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc, abs_le]
    tauto
  rw [kinematicProbMeasure, kinematicMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.map_apply measurable_deSitterMap hS,
    Measure.map_apply measurable_deSitterMap (hS.inter hball),
    Measure.restrict_apply (measurable_deSitterMap hS),
    Measure.restrict_apply (measurable_deSitterMap (hS.inter hball)), hpre, ← mul_assoc,
    ← ENNReal.ofReal_mul (by have := Real.sinh_pos_iff.mpr hR; positivity)]
  congr 2
  have := Real.sinh_pos_iff.mpr hR
  field_simp
  ring

private lemma measure_union_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (ht : μ t = 0) : μ (s ∪ t) = μ s :=
  le_antisymm ((measure_union_le s t).trans (by rw [ht, add_zero]))
    (measure_mono Set.subset_union_left)

/-! ### Isometric Invariance of `kinematicMeasure` under Rotations and Boosts -/

/-- Determinant formula for a continuous linear map on `ℝ × ℝ`. -/
private lemma det_prod_real (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p i => Fin.cases p.1 (fun _ => p.2) i
      invFun := fun f => (f 0, f 1)
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun c p => by ext i; fin_cases i <;> rfl
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl }
  let b' : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := (Pi.basisFun ℝ (Fin 2)).map e.symm
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b', Matrix.det_fin_two]
  have hb0 : b' 0 = (1, 0) := by simp [b', e]
  have hb1 : b' 1 = (0, 1) := by simp [b', e]
  have hr0 (p : ℝ × ℝ) : b'.repr p 0 = p.1 := by simp [b', e]
  have hr1 (p : ℝ × ℝ) : b'.repr p 1 = p.2 := by simp [b', e]; rfl
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb0, hb1, hr0, hr1]

/-- For a `2π`-periodic measurable set `E ⊆ ℝ`, shifting by `φ` preserves the Lebesgue measure of
its intersection with `(0, 2π)`. -/
private lemma volume_preimage_add_inter_Ioo_two_pi {E : Set ℝ} (hE : MeasurableSet E)
    (hper : ∀ θ, θ + 2 * Real.pi ∈ E ↔ θ ∈ E) (φ : ℝ) :
    volume (((· + φ) ⁻¹' E) ∩ Set.Ioo (0 : ℝ) (2 * Real.pi)) =
      volume (E ∩ Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hperZ : ∀ (k : ℤ) (θ : ℝ), θ + k * (2 * Real.pi) ∈ E ↔ θ ∈ E := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      have h : θ + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) =
          (θ + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h, hper, ih]
    | pred n ih =>
      intro θ
      have h : θ + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi =
          θ + (-(n : ℤ) : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [← hper, h, ih]
  set k : ℤ := ⌊φ / (2 * Real.pi)⌋
  set ψ : ℝ := φ - k * (2 * Real.pi)
  have hψ0 : 0 ≤ ψ := by
    have := Int.floor_le (φ / (2 * Real.pi))
    rw [le_div_iff₀ h2pi] at this
    linarith
  have hψ1 : ψ < 2 * Real.pi := by
    have := Int.lt_floor_add_one (φ / (2 * Real.pi))
    rw [div_lt_iff₀ h2pi] at this
    linarith
  have hshift : (· + φ) ⁻¹' E = (· + ψ) ⁻¹' E := by
    ext θ
    simp only [Set.mem_preimage]
    have hEq : θ + φ = (θ + ψ) + k * (2 * Real.pi) := by dsimp only [ψ]; ring
    rw [hEq, hperZ]
  rw [hshift]
  rcases hψ0.eq_or_lt with hψ_zero | hψ_pos
  · rw [← hψ_zero]; simp
  set a : ℝ := 2 * Real.pi - ψ
  have ha0 : 0 < a := by linarith
  have ha1 : a < 2 * Real.pi := by linarith
  have hsplit1 : (· + ψ) ⁻¹' E ∩ Ioo 0 (2 * Real.pi) =
      ((· + ψ) ⁻¹' E ∩ Ioo 0 a) ∪ ((· + ψ) ⁻¹' E ∩ Ioo a (2 * Real.pi)) ∪
        ((· + ψ) ⁻¹' E ∩ {a}) := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; rcases lt_trichotomy θ a with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨h1, h2, hlt⟩)
      · exact Or.inr ⟨h1, rfl⟩
      · exact Or.inl (Or.inr ⟨h1, hgt, h3⟩)
    · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, rfl⟩)
      · exact ⟨h1, h2, h3.trans ha1⟩
      · exact ⟨h1, ha0.trans h2, h3⟩
      · exact ⟨h1, ha0, ha1⟩
  have hsplit2 : E ∩ Ioo 0 (2 * Real.pi) =
      (E ∩ Ioo ψ (2 * Real.pi)) ∪ (E ∩ Ioo 0 ψ) ∪ (E ∩ {ψ}) := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; rcases lt_trichotomy θ ψ with hlt | rfl | hgt
      · exact Or.inl (Or.inr ⟨h1, h2, hlt⟩)
      · exact Or.inr ⟨h1, rfl⟩
      · exact Or.inl (Or.inl ⟨h1, hgt, h3⟩)
    · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, rfl⟩)
      · exact ⟨h1, hψ_pos.trans h2, h3⟩
      · exact ⟨h1, h2, h3.trans hψ1⟩
      · exact ⟨h1, hψ_pos, hψ1⟩
  have hpart1 : volume (((· + ψ) ⁻¹' E) ∩ Ioo 0 a) = volume (E ∩ Ioo ψ (2 * Real.pi)) := by
    have hpre : ((· + ψ) ⁻¹' (E ∩ Ioo ψ (2 * Real.pi))) = ((· + ψ) ⁻¹' E) ∩ Ioo 0 a := by
      ext θ; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [← hpre, measure_preimage_add_right]
  have hpart2 : volume (((· + ψ) ⁻¹' E) ∩ Ioo a (2 * Real.pi)) = volume (E ∩ Ioo 0 ψ) := by
    have hpre : ((· + (ψ - 2 * Real.pi)) ⁻¹' (E ∩ Ioo 0 ψ)) =
        ((· + ψ) ⁻¹' E) ∩ Ioo a (2 * Real.pi) := by
      ext θ; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo]
      have hmem : θ + (ψ - 2 * Real.pi) ∈ E ↔ θ + ψ ∈ E := by
        rw [← hper, show θ + (ψ - 2 * Real.pi) + 2 * Real.pi = θ + ψ by ring]
      constructor <;> rintro ⟨h1, h2, h3⟩
      · exact ⟨hmem.mp h1, by linarith, by linarith⟩
      · exact ⟨hmem.mpr h1, by linarith, by linarith⟩
    rw [← hpre, measure_preimage_add_right]
  have hdisj1 : Disjoint (((· + ψ) ⁻¹' E) ∩ Ioo 0 a) (((· + ψ) ⁻¹' E) ∩ Ioo a (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1.2.2 h2.2.1
  have hdisj2 : Disjoint (E ∩ Ioo ψ (2 * Real.pi)) (E ∩ Ioo 0 ψ) :=
    Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1.2.1 h2.2.2
  rw [hsplit1, measure_union_zero (measure_mono_null Set.inter_subset_right volume_singleton),
    measure_union hdisj1 ((hE.preimage (measurable_add_const ψ)).inter measurableSet_Ioo),
    hpart1, hpart2, hsplit2,
    measure_union_zero (measure_mono_null Set.inter_subset_right volume_singleton),
    measure_union hdisj2 (hE.inter measurableSet_Ioo)]

/-- Rotations `rot3 φ` preserve `kinematicMeasure`. -/
private theorem measurePreserving_rot3 (φ : ℝ) :
    MeasurePreserving (rot3 φ) kinematicMeasure kinematicMeasure := by
  refine ⟨measurable_rot3 φ, ?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_rot3 φ) hS, kinematicMeasure, FunLike.coe_smul, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply measurable_deSitterMap (hS.preimage (measurable_rot3 φ)),
    Measure.map_apply measurable_deSitterMap hS,
    Measure.restrict_apply (measurable_deSitterMap (hS.preimage (measurable_rot3 φ))),
    Measure.restrict_apply (measurable_deSitterMap hS)]
  congr 1
  have hmA : MeasurableSet (deSitterMap ⁻¹' S) := measurable_deSitterMap hS
  have hmB : MeasurableSet (deSitterMap ⁻¹' (rot3 φ ⁻¹' S)) :=
    measurable_deSitterMap (hS.preimage (measurable_rot3 φ))
  have hmF : MeasurableSet fullGeodesicStrip := MeasurableSet.univ.prod measurableSet_Ioo
  rw [Measure.volume_eq_prod, Measure.prod_apply (hmB.inter hmF),
    Measure.prod_apply (hmA.inter hmF)]
  refine lintegral_congr fun u => ?_
  have hsec1 : Prod.mk u ⁻¹' (deSitterMap ⁻¹' (rot3 φ ⁻¹' S) ∩ fullGeodesicStrip) =
      ((· + φ) ⁻¹' (Prod.mk u ⁻¹' (deSitterMap ⁻¹' S))) ∩ Ioo 0 (2 * Real.pi) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_inter_iff, fullGeodesicStrip, Set.mem_prod, Set.mem_univ,
      true_and, rot3_deSitterMap]
  have hsec2 : Prod.mk u ⁻¹' (deSitterMap ⁻¹' S ∩ fullGeodesicStrip) =
      (Prod.mk u ⁻¹' (deSitterMap ⁻¹' S)) ∩ Ioo 0 (2 * Real.pi) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_inter_iff, fullGeodesicStrip, Set.mem_prod, Set.mem_univ,
      true_and]
  rw [hsec1, hsec2]
  refine volume_preimage_add_inter_Ioo_two_pi (hmA.preimage measurable_prodMk_left) ?_ φ
  intro θ
  simp only [Set.mem_preimage, deSitterMap, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Explicit coordinate representation of the Lorentz boost `boost3 s` on the upper strip
`U₁ = ℝ × (0, π)`. -/
private noncomputable def boostCoord (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let u' := p.1 * Real.cosh s + √(1 + p.1 ^ 2) * Real.cos p.2 * Real.sinh s
  let X := p.1 * Real.sinh s + √(1 + p.1 ^ 2) * Real.cos p.2 * Real.cosh s
  (u', Real.arccos (X / √(1 + u' ^ 2)))

private lemma boostCoord_algebra (s u θ : ℝ) :
    let r := √(1 + u ^ 2)
    let u' := u * Real.cosh s + r * Real.cos θ * Real.sinh s
    let X := u * Real.sinh s + r * Real.cos θ * Real.cosh s
    let Y := r * Real.sin θ
    X ^ 2 + Y ^ 2 = 1 + u' ^ 2 := by
  dsimp only
  have hr : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hsc := Real.sin_sq_add_cos_sq θ
  have hcs := Real.cosh_sq_sub_sinh_sq s
  nlinarith [hr, hsc, hcs, sq_nonneg (u * Real.cosh s), sq_nonneg (√(1 + u ^ 2) * Real.cos θ)]

private lemma boostCoord_mem_upper (s : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi) :
    boostCoord s p ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi := by
  have hθ : p.2 ∈ Set.Ioo 0 Real.pi := hp.2
  have hsin : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hr : 0 < √(1 + p.1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hY : 0 < √(1 + p.1 ^ 2) * Real.sin p.2 := mul_pos hr hsin
  set u' := p.1 * Real.cosh s + √(1 + p.1 ^ 2) * Real.cos p.2 * Real.sinh s
  set X := p.1 * Real.sinh s + √(1 + p.1 ^ 2) * Real.cos p.2 * Real.cosh s
  have halg : X ^ 2 + (√(1 + p.1 ^ 2) * Real.sin p.2) ^ 2 = 1 + u' ^ 2 :=
    boostCoord_algebra s p.1 p.2
  have hlt1 : |X / √(1 + u' ^ 2)| < 1 := by
    have hr' : 0 < √(1 + u' ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_div, abs_of_pos hr', div_lt_one hr']
    have hsq : X ^ 2 < √(1 + u' ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_pos_of_pos hY]
    nlinarith [abs_nonneg X, sq_abs X]
  have hIoo := abs_lt.mp hlt1
  exact ⟨trivial, Real.arccos_pos.mpr hIoo.2, Real.arccos_lt_pi.mpr hIoo.1⟩

private lemma deSitterMap_boostCoord (s : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi) :
    deSitterMap (boostCoord s p) = boost3 s (deSitterMap p) := by
  have hY : 0 < √(1 + p.1 ^ 2) * Real.sin p.2 :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2)
  set u' := p.1 * Real.cosh s + √(1 + p.1 ^ 2) * Real.cos p.2 * Real.sinh s
  set X := p.1 * Real.sinh s + √(1 + p.1 ^ 2) * Real.cos p.2 * Real.cosh s
  have halg : X ^ 2 + (√(1 + p.1 ^ 2) * Real.sin p.2) ^ 2 = 1 + u' ^ 2 :=
    boostCoord_algebra s p.1 p.2
  have hr' : 0 < √(1 + u' ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hIcc : -1 ≤ X / √(1 + u' ^ 2) ∧ X / √(1 + u' ^ 2) ≤ 1 := by
    refine abs_le.mp ?_
    rw [abs_div, abs_of_pos hr', div_le_one hr']
    have : X ^ 2 ≤ √(1 + u' ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (√(1 + p.1 ^ 2) * Real.sin p.2)]
    nlinarith [abs_nonneg X, sq_abs X]
  have hsin' : Real.sin (Real.arccos (X / √(1 + u' ^ 2))) =
      √(1 + p.1 ^ 2) * Real.sin p.2 / √(1 + u' ^ 2) := by
    rw [Real.sin_arccos, show 1 - (X / √(1 + u' ^ 2)) ^ 2 =
        (√(1 + p.1 ^ 2) * Real.sin p.2 / √(1 + u' ^ 2)) ^ 2 by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
      have hne : 1 + u' ^ 2 ≠ 0 := by positivity
      field_simp; linarith [halg], Real.sqrt_sq (div_nonneg hY.le hr'.le)]
  simp only [deSitterMap, boostCoord, boost3]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [Real.cos_arccos hIcc.1 hIcc.2, mul_div_cancel₀ _ hr'.ne']
  · rw [hsin', mul_div_cancel₀ _ hr'.ne']

private lemma boostCoord_left_inv (s : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi) :
    boostCoord (-s) (boostCoord s p) = p := by
  have hmem := boostCoord_mem_upper s hp
  have h1 := deSitterMap_boostCoord (-s) hmem
  rw [deSitterMap_boostCoord s hp] at h1
  have hcancel : boost3 (-s) (boost3 s (deSitterMap p)) = deSitterMap p := by
    simp only [boost3, Real.cosh_neg, Real.sinh_neg]
    have hcs := Real.cosh_sq_sub_sinh_sq s
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · linear_combination (deSitterMap p).1 * hcs
    · linear_combination (deSitterMap p).2.1 * hcs
  rw [hcancel] at h1
  have h1_fst : (boostCoord (-s) (boostCoord s p)).1 = p.1 := by
    simpa [deSitterMap] using congrArg Prod.fst h1
  have h1_snd : √(1 + (boostCoord (-s) (boostCoord s p)).1 ^ 2) *
      Real.cos (boostCoord (-s) (boostCoord s p)).2 =
      √(1 + p.1 ^ 2) * Real.cos p.2 := by
    simpa [deSitterMap] using congrArg (fun v => v.2.1) h1
  rw [h1_fst] at h1_snd
  have hr : √(1 + p.1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcos : Real.cos (boostCoord (-s) (boostCoord s p)).2 = Real.cos p.2 :=
    mul_left_cancel₀ hr h1_snd
  have hmem2 := boostCoord_mem_upper (-s) hmem
  have hθ : (boostCoord (-s) (boostCoord s p)).2 = p.2 :=
    Real.injOn_cos ⟨hmem2.2.1.le, hmem2.2.2.le⟩ ⟨hp.2.1.le, hp.2.2.le⟩ hcos
  exact Prod.ext h1_fst hθ

private lemma hasFDerivAt_boostCoord_det_one (s : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (boostCoord s) L p ∧ L.det = 1 := by
  set u := p.1
  set θ := p.2
  have hθ : θ ∈ Set.Ioo 0 Real.pi := hp.2
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  set r := √(1 + u ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hY_pos : 0 < r * Real.sin θ := mul_pos hr_pos hsin
  set u' := u * Real.cosh s + r * Real.cos θ * Real.sinh s
  set X := u * Real.sinh s + r * Real.cos θ * Real.cosh s
  set r' := √(1 + u' ^ 2)
  have hr'_pos : 0 < r' := Real.sqrt_pos.mpr (by positivity)
  have halg : X ^ 2 + (r * Real.sin θ) ^ 2 = 1 + u' ^ 2 := boostCoord_algebra s u θ
  have h1m_eq : 1 - (X / r') ^ 2 = (r * Real.sin θ / r') ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
    have hne : 1 + u' ^ 2 ≠ 0 := by positivity
    field_simp; linarith [halg]
  have hsqrt_1m : √(1 - (X / r') ^ 2) = r * Real.sin θ / r' := by
    rw [h1m_eq, Real.sqrt_sq (div_nonneg hY_pos.le hr'_pos.le)]
  have hne1 : X / r' ≠ 1 := by
    intro heq
    have h0 : 1 - (X / r') ^ 2 = 0 := by rw [heq]; norm_num
    rw [h1m_eq] at h0
    exact (div_pos hY_pos hr'_pos).ne' (sq_eq_zero_iff.mp h0)
  have hne_neg1 : X / r' ≠ -1 := by
    intro heq
    have h0 : 1 - (X / r') ^ 2 = 0 := by rw [heq]; norm_num
    rw [h1m_eq] at h0
    exact (div_pos hY_pos hr'_pos).ne' (sq_eq_zero_iff.mp h0)
  have hf_fst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hf_snd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hf_r : HasFDerivAt (fun q : ℝ × ℝ => √(1 + q.1 ^ 2))
      ((u / r) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h1 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (u / r) u := by
      have hsq : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).const_add 1
      refine (hsq.sqrt (by positivity)).congr_deriv ?_
      have hrne : r ≠ 0 := hr_pos.ne'
      dsimp only [r]; field_simp
    simpa only [Function.comp_def] using h1.comp_hasFDerivAt p hf_fst
  have hf_cos : HasFDerivAt (fun q : ℝ × ℝ => Real.cos q.2)
      ((-Real.sin θ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos θ).comp_hasFDerivAt p hf_snd
  have hf_rcos : HasFDerivAt (fun q : ℝ × ℝ => √(1 + q.1 ^ 2) * Real.cos q.2)
      ((u / r * Real.cos θ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(r * Real.sin θ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := hf_r.mul hf_cos
    convert h using 1
    ext <;> simp [r, u, θ]; ring
  set du' : ℝ × ℝ →L[ℝ] ℝ :=
    (Real.cosh s + u / r * Real.cos θ * Real.sinh s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(r * Real.sin θ * Real.sinh s)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf_u' : HasFDerivAt
      (fun q : ℝ × ℝ => q.1 * Real.cosh s + √(1 + q.1 ^ 2) * Real.cos q.2 * Real.sinh s) du' p := by
    have h := (hf_fst.mul_const (Real.cosh s)).add (hf_rcos.mul_const (Real.sinh s))
    convert h using 1
    ext <;> simp [du', r, u, θ] <;> ring
  set dX : ℝ × ℝ →L[ℝ] ℝ :=
    (Real.sinh s + u / r * Real.cos θ * Real.cosh s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(r * Real.sin θ * Real.cosh s)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf_X : HasFDerivAt
      (fun q : ℝ × ℝ => q.1 * Real.sinh s + √(1 + q.1 ^ 2) * Real.cos q.2 * Real.cosh s) dX p := by
    have h := (hf_fst.mul_const (Real.sinh s)).add (hf_rcos.mul_const (Real.cosh s))
    convert h using 1
    ext <;> simp [dX, r, u, θ] <;> ring
  have hf_r' : HasFDerivAt
      (fun q : ℝ × ℝ => √(1 + (q.1 * Real.cosh s +
        √(1 + q.1 ^ 2) * Real.cos q.2 * Real.sinh s) ^ 2))
      ((u' / r') • du') p := by
    have h1 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (u' / r') u' := by
      have hsq : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u') u' := by
        simpa using (hasDerivAt_pow 2 u').const_add 1
      refine (hsq.sqrt (by positivity)).congr_deriv ?_
      have hrne : r' ≠ 0 := hr'_pos.ne'
      dsimp only [r']; field_simp
    simpa only [Function.comp_def] using h1.comp_hasFDerivAt p hf_u'
  have hf_inv_r' : HasFDerivAt
      (fun q : ℝ × ℝ => (√(1 + (q.1 * Real.cosh s +
        √(1 + q.1 ^ 2) * Real.cos q.2 * Real.sinh s) ^ 2))⁻¹)
      ((-(r' ^ 2)⁻¹) • ((u' / r') • du')) p := by
    simpa only [Function.comp_def] using (hasDerivAt_inv hr'_pos.ne').comp_hasFDerivAt p hf_r'
  have hf_div : HasFDerivAt
      (fun q : ℝ × ℝ =>
        (q.1 * Real.sinh s + √(1 + q.1 ^ 2) * Real.cos q.2 * Real.cosh s) /
          √(1 + (q.1 * Real.cosh s + √(1 + q.1 ^ 2) * Real.cos q.2 * Real.sinh s) ^ 2))
      (X • ((-(r' ^ 2)⁻¹) • ((u' / r') • du')) + r'⁻¹ • dX) p := by
    have h := hf_X.mul hf_inv_r'
    convert h using 1
    funext q; exact div_eq_mul_inv _ _
  have hf_arccos : HasFDerivAt
      (fun q : ℝ × ℝ => Real.arccos
        ((q.1 * Real.sinh s + √(1 + q.1 ^ 2) * Real.cos q.2 * Real.cosh s) /
          √(1 + (q.1 * Real.cosh s + √(1 + q.1 ^ 2) * Real.cos q.2 * Real.sinh s) ^ 2)))
      ((-(1 / √(1 - (X / r') ^ 2))) • (X • ((-(r' ^ 2)⁻¹) • ((u' / r') • du')) + r'⁻¹ • dX)) p := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_arccos hne_neg1 hne1).comp_hasFDerivAt p hf_div
  have hf_all := hf_u'.prodMk hf_arccos
  refine ⟨_, hf_all, ?_⟩
  rw [det_prod_real]
  simp only [ContinuousLinearMap.prod_apply, smul_eq_mul, FunLike.coe_smul, add_apply,
    Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', du', dX, hsqrt_1m,
    mul_zero, add_zero, zero_add]
  have hrne : r ≠ 0 := hr_pos.ne'
  have hr'ne : r' ≠ 0 := hr'_pos.ne'
  have hYne : r * Real.sin θ ≠ 0 := hY_pos.ne'
  have hcs := Real.cosh_sq_sub_sinh_sq s
  field_simp
  linear_combination r * r' ^ 2 * hcs

/-- Lorentz boosts `boost3 s` preserve `kinematicMeasure`. -/
private theorem measurePreserving_boost3 (s : ℝ) :
    MeasurePreserving (boost3 s) kinematicMeasure kinematicMeasure := by
  refine ⟨measurable_boost3 s, ?_⟩
  have hU1 : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi) :=
    MeasurableSet.univ.prod measurableSet_Ioo
  have hU2 : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioo Real.pi (2 * Real.pi)) :=
    MeasurableSet.univ.prod measurableSet_Ioo
  have hline : volume ((Set.univ : Set ℝ) ×ˢ ({Real.pi} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_singleton, mul_zero]
  have hstrip : fullGeodesicStrip =
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi) ∪ (Set.univ ×ˢ Set.Ioo Real.pi (2 * Real.pi)) ∪
        (Set.univ ×ˢ ({Real.pi} : Set ℝ)) := by
    ext ⟨u, θ⟩
    simp only [fullGeodesicStrip, Set.mem_prod, Set.mem_univ, true_and, Set.mem_union,
      Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩; rcases lt_trichotomy θ Real.pi with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨h1, hlt⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨hgt, h2⟩)
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl)
      · exact ⟨h1, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith [Real.pi_pos], h2⟩
      · exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hdisj : Disjoint ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun p h1 h2 => lt_asymm h1.2.2 h2.2.1
  have hU1_eq (T : Set (ℝ × ℝ × ℝ)) (hT : MeasurableSet T) :
      volume (deSitterMap ⁻¹' (boost3 s ⁻¹' T) ∩ (Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi)) =
        volume (deSitterMap ⁻¹' T ∩ (Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi)) := by
    classical
    set U1 := (Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi
    have hbij : boostCoord s '' U1 = U1 := by
      ext q; constructor
      · rintro ⟨p, hp, rfl⟩; exact boostCoord_mem_upper s hp
      · intro hq
        exact ⟨boostCoord (-s) q, boostCoord_mem_upper (-s) hq,
          by simpa using boostCoord_left_inv (-s) hq⟩
    have hinj : InjOn (boostCoord s) U1 := fun p hp q hq hpq => by
      have h := congrArg (boostCoord (-s)) hpq
      rwa [boostCoord_left_inv s hp, boostCoord_left_inv s hq] at h
    let f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun p =>
      if hp : p ∈ U1 then (hasFDerivAt_boostCoord_det_one s hp).choose else 0
    have hf' : ∀ p ∈ U1, HasFDerivWithinAt (boostCoord s) (f' p) U1 p := fun p hp => by
      simp only [f', hp, ↓reduceDIte]
      exact (hasFDerivAt_boostCoord_det_one s hp).choose_spec.1.hasFDerivWithinAt
    have hdet : ∀ p ∈ U1, (f' p).det = 1 := fun p hp => by
      simp only [f', hp, ↓reduceDIte]
      exact (hasFDerivAt_boostCoord_det_one s hp).choose_spec.2
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure volume volume
    have hl := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU1
      hf' hinj (fun q => (deSitterMap ⁻¹' T).indicator (fun _ => (1 : ℝ≥0∞)) q)
    rw [hbij] at hl
    have hlhs : ∫⁻ q in U1, (deSitterMap ⁻¹' T).indicator (fun _ => (1 : ℝ≥0∞)) q =
        volume (deSitterMap ⁻¹' T ∩ U1) := by
      rw [lintegral_indicator (measurable_deSitterMap hT), setLIntegral_one,
        Measure.restrict_apply (measurable_deSitterMap hT)]
    have hrhs : ∫⁻ p in U1, ENNReal.ofReal |(f' p).det| *
        (deSitterMap ⁻¹' T).indicator (fun _ => (1 : ℝ≥0∞)) (boostCoord s p) =
        volume (deSitterMap ⁻¹' (boost3 s ⁻¹' T) ∩ U1) := by
      have hcongr : ∫⁻ p in U1, ENNReal.ofReal |(f' p).det| *
          (deSitterMap ⁻¹' T).indicator (fun _ => (1 : ℝ≥0∞)) (boostCoord s p) =
          ∫⁻ p in U1, (deSitterMap ⁻¹' (boost3 s ⁻¹' T)).indicator (fun _ => (1 : ℝ≥0∞)) p :=
        setLIntegral_congr_fun hU1 fun p hp => by
          rw [hdet p hp, abs_one, ENNReal.ofReal_one, one_mul]
          simp only [Set.indicator_apply, Set.mem_preimage, deSitterMap_boostCoord s hp]
      rw [hcongr, lintegral_indicator (measurable_deSitterMap (hT.preimage (measurable_boost3 s))),
        setLIntegral_one,
        Measure.restrict_apply (measurable_deSitterMap (hT.preimage (measurable_boost3 s)))]
    exact hrhs.symm.trans (hl.symm.trans hlhs)
  have hU2_eq (T : Set (ℝ × ℝ × ℝ)) (hT : MeasurableSet T) :
      volume (deSitterMap ⁻¹' (boost3 s ⁻¹' T) ∩ (Set.univ ×ˢ Set.Ioo Real.pi (2 * Real.pi))) =
        volume (deSitterMap ⁻¹' T ∩ (Set.univ ×ˢ Set.Ioo Real.pi (2 * Real.pi))) := by
    let refl3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v => (v.1, v.2.1, -v.2.2)
    have hrefl3_meas : Measurable refl3 := by unfold refl3; fun_prop
    have hrefl_vol (A : Set (ℝ × ℝ × ℝ)) (hA : MeasurableSet A) :
        volume (deSitterMap ⁻¹' A ∩ (Set.univ ×ˢ Set.Ioo Real.pi (2 * Real.pi))) =
          volume (deSitterMap ⁻¹' (refl3 ⁻¹' A) ∩ (Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi)) := by
      have hm1 : MeasurableSet (deSitterMap ⁻¹' A) := measurable_deSitterMap hA
      have hm2 : MeasurableSet (deSitterMap ⁻¹' (refl3 ⁻¹' A)) :=
        measurable_deSitterMap (hA.preimage hrefl3_meas)
      rw [Measure.volume_eq_prod, Measure.prod_apply (hm1.inter hU2),
        Measure.prod_apply (hm2.inter hU1)]
      refine lintegral_congr fun u => ?_
      have hpre : (fun θ : ℝ => (-1 : ℝ) * θ) ⁻¹' ((fun θ : ℝ => 2 * Real.pi + θ) ⁻¹'
          (Prod.mk u ⁻¹' (deSitterMap ⁻¹' A ∩ (Set.univ ×ˢ Set.Ioo Real.pi (2 * Real.pi))))) =
          Prod.mk u ⁻¹'
            (deSitterMap ⁻¹' (refl3 ⁻¹' A) ∩ (Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi)) := by
        ext θ
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
          Set.mem_Ioo, deSitterMap, refl3, neg_one_mul, ← sub_eq_add_neg, Real.cos_two_pi_sub,
          Real.sin_two_pi_sub, mul_neg]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [← hpre, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0),
        measure_preimage_add]
      norm_num
    have hcomm : refl3 ⁻¹' (boost3 s ⁻¹' T) = boost3 s ⁻¹' (refl3 ⁻¹' T) := by
      ext ⟨a, b, c⟩; simp [refl3, boost3]
    rw [hrefl_vol _ (hT.preimage (measurable_boost3 s)), hcomm,
      hU1_eq _ (hT.preimage hrefl3_meas), ← hrefl_vol _ hT]
  ext S hS
  rw [Measure.map_apply (measurable_boost3 s) hS, kinematicMeasure, FunLike.coe_smul, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply measurable_deSitterMap (hS.preimage (measurable_boost3 s)),
    Measure.map_apply measurable_deSitterMap hS,
    Measure.restrict_apply (measurable_deSitterMap (hS.preimage (measurable_boost3 s))),
    Measure.restrict_apply (measurable_deSitterMap hS)]
  congr 1
  have hsplit (A : Set (ℝ × ℝ × ℝ)) (hA : MeasurableSet A) :
      volume (deSitterMap ⁻¹' A ∩ fullGeodesicStrip) =
        volume (deSitterMap ⁻¹' A ∩ (Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi)) +
          volume (deSitterMap ⁻¹' A ∩ (Set.univ ×ˢ Set.Ioo Real.pi (2 * Real.pi))) := by
    rw [hstrip, Set.inter_union_distrib_left, Set.inter_union_distrib_left,
      measure_union_zero (measure_mono_null Set.inter_subset_right hline)]
    exact measure_union (hdisj.mono Set.inter_subset_right Set.inter_subset_right)
      ((measurable_deSitterMap hA).inter hU2)
  rw [hsplit _ (hS.preimage (measurable_boost3 s)), hsplit _ hS, hU1_eq S hS, hU2_eq S hS]

/-! ### Midpoint-Centering Isometry and Lemma `lem:collision-prob-hr` (`main.tex:503-556`) -/

private lemma exists_rot_align (v : ℝ × ℝ × ℝ) :
    ∃ φ : ℝ, (rot3 φ v).2.2 = 0 ∧ 0 ≤ (rot3 φ v).2.1 := by
  set ρ := √(v.2.1 ^ 2 + v.2.2 ^ 2)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (v.2.1 ^ 2 + v.2.2 ^ 2)) with hρ | hρ
  · have h0 : v.2.1 ^ 2 + v.2.2 ^ 2 = 0 := by
      have := congrArg (· ^ 2) hρ.symm
      rw [Real.sq_sqrt (by positivity)] at this; simpa using this
    have h1 : v.2.1 = 0 := by nlinarith [sq_nonneg v.2.2]
    have h2 : v.2.2 = 0 := by nlinarith [sq_nonneg v.2.1]
    exact ⟨0, by simp [rot3, h1, h2], by simp [rot3, h1, h2]⟩
  · have hρpos : 0 < ρ := hρ
    have hsq : v.2.1 ^ 2 + v.2.2 ^ 2 = ρ ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hle : |v.2.1 / ρ| ≤ 1 := by
      rw [abs_div, abs_of_pos hρpos, div_le_one hρpos]
      nlinarith [abs_nonneg v.2.1, sq_abs v.2.1, sq_nonneg v.2.2, hsq]
    set α := Real.arccos (v.2.1 / ρ)
    have hcos : Real.cos α = v.2.1 / ρ := Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2
    have hsin : Real.sin α = |v.2.2| / ρ := by
      rw [Real.sin_arccos]
      have hsub : 1 - (v.2.1 / ρ) ^ 2 = (|v.2.2| / ρ) ^ 2 := by
        rw [div_pow, div_pow, sq_abs]
        field_simp [hρpos.ne']; linarith [hsq]
      rw [hsub, Real.sqrt_sq (div_nonneg (abs_nonneg _) hρpos.le)]
    rcases le_total 0 v.2.2 with hv2 | hv2
    · refine ⟨-α, ?_, ?_⟩
      · simp only [rot3, Real.sin_neg, Real.cos_neg, hcos, hsin, abs_of_nonneg hv2]
        field_simp [hρpos.ne']; ring
      · simp only [rot3, Real.sin_neg, Real.cos_neg, hcos, hsin, abs_of_nonneg hv2]
        have hval : v.2.1 * (v.2.1 / ρ) - v.2.2 * -(v.2.2 / ρ) = ρ := by
          field_simp [hρpos.ne']; linarith [hsq]
        linarith
    · refine ⟨α, ?_, ?_⟩
      · simp only [rot3, hcos, hsin, abs_of_nonpos hv2]
        field_simp [hρpos.ne']; ring
      · simp only [rot3, hcos, hsin, abs_of_nonpos hv2]
        have hval : v.2.1 * (v.2.1 / ρ) - v.2.2 * (-v.2.2 / ρ) = ρ := by
          field_simp [hρpos.ne']; linarith [hsq]
        linarith

private lemma center_pair_coords {r : ℝ} (hr : 0 ≤ r) (u v : ℝ × ℝ × ℝ)
    (hu : -u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = -1)
    (hv : -v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = -1)
    (hsum1 : u.1 + v.1 = 2 * Real.cosh (r / 2))
    (hsum2 : u.2.1 + v.2.1 = 0) (hsum3 : u.2.2 + v.2.2 = 0)
    (hvz : v.2.2 = 0) (hvnn : 0 ≤ v.2.1) :
    u = (Real.cosh (r / 2), -Real.sinh (r / 2), 0) ∧
    v = (Real.cosh (r / 2), Real.sinh (r / 2), 0) := by
  have hc : 0 < Real.cosh (r / 2) := Real.cosh_pos _
  have hsq : u.1 ^ 2 = v.1 ^ 2 := by nlinarith [hu, hv, hsum2, hsum3]
  have heq : u.1 = v.1 := by
    rcases mul_eq_zero.mp (show (u.1 - v.1) * (u.1 + v.1) = 0 by linarith) with h | h <;> linarith
  have ht1 : u.1 = Real.cosh (r / 2) := by linarith
  have ht2 : v.1 = Real.cosh (r / 2) := by linarith
  have hsh_nn : 0 ≤ Real.sinh (r / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hv1 : v.2.1 = Real.sinh (r / 2) := by
    have : v.2.1 ^ 2 = Real.sinh (r / 2) ^ 2 := by
      nlinarith [hv, ht2, hvz, Real.cosh_sq_sub_sinh_sq (r / 2)]
    nlinarith
  exact ⟨Prod.ext ht1 (Prod.ext (by linarith) (by linarith)), Prod.ext ht2 (Prod.ext hv1 hvz)⟩

/-- Any two points `x, y` in `PoincareDisk2` at distance `r` can be carried by a composition of
rotations and a Lorentz boost (preserving `minkowskiInner` and `kinematicMeasure`) to the
symmetric canonical pair `(cosh(r/2), ±sinh(r/2), 0)`. -/
private theorem exists_isometry_center_pair (x y : PoincareDisk2) :
    ∃ g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ),
      MeasurePreserving g kinematicMeasure kinematicMeasure ∧
      (∀ u v, minkowskiInner (g u) (g v) = minkowskiInner u v) ∧
      g (poincareToHyperboloid x).toVec =
        (Real.cosh (dist x y / 2), -Real.sinh (dist x y / 2), 0) ∧
      g (poincareToHyperboloid y).toVec =
        (Real.cosh (dist x y / 2), Real.sinh (dist x y / 2), 0) := by
  set px := (poincareToHyperboloid x).toVec
  set py := (poincareToHyperboloid y).toVec
  set r := dist x y
  have hr : 0 ≤ r := dist_nonneg
  have hpx : minkowskiInner px px = -1 := (poincareToHyperboloid x).minkowskiInner_toVec_self
  have hpy : minkowskiInner py py = -1 := (poincareToHyperboloid y).minkowskiInner_toVec_self
  have hpxy : -minkowskiInner px py = Real.cosh r := neg_minkowskiInner_poincareToHyperboloid x y
  set c2 := 2 * Real.cosh (r / 2)
  have hc2 : 0 < c2 := by positivity
  set m : ℝ × ℝ × ℝ := ((px.1 + py.1) / c2, (px.2.1 + py.2.1) / c2, (px.2.2 + py.2.2) / c2)
  have hm_pos : 0 < m.1 := by
    dsimp only [m, px, py]
    rw [Hyperboloid2.toVec_fst, Hyperboloid2.toVec_fst]
    exact div_pos (add_pos (poincareToHyperboloid x).x₀_pos (poincareToHyperboloid y).x₀_pos) hc2
  have hm_sheet : -m.1 ^ 2 + m.2.1 ^ 2 + m.2.2 ^ 2 = -1 := by
    have hdouble : 2 + 2 * Real.cosh r = c2 ^ 2 := by
      have h := Real.cosh_two_mul (r / 2)
      rw [show 2 * (r / 2) = r by ring] at h
      dsimp only [c2]; linarith [h, Real.cosh_sq_sub_sinh_sq (r / 2)]
    dsimp only [m]
    have hc2ne : c2 ≠ 0 := hc2.ne'
    field_simp
    simp only [minkowskiInner_eq] at hpx hpy hpxy
    nlinarith [hpx, hpy, hpxy, hdouble]
  obtain ⟨φ₁, hm1_z, hm1_nn⟩ := exists_rot_align m
  set m₁ := rot3 φ₁ m
  have hm1_sheet : -m₁.1 ^ 2 + m₁.2.1 ^ 2 + m₁.2.2 ^ 2 = -1 := by
    have h := minkowskiInner_rot3 φ₁ m m
    simp only [minkowskiInner_eq] at h
    nlinarith [hm_sheet, h]
  have hm1_ge1 : 1 ≤ m₁.1 := by
    have : m₁.1 = m.1 := rfl
    nlinarith [hm_pos, hm1_sheet, sq_nonneg m₁.2.1, sq_nonneg m₁.2.2]
  set s := Real.arcosh m₁.1
  have hcosh_s : Real.cosh s = m₁.1 := Real.cosh_arcosh hm1_ge1
  have hsinh_s : Real.sinh s = m₁.2.1 := by
    have hsh := Real.sinh_arcosh hm1_ge1
    have hsq : m₁.1 ^ 2 - 1 = m₁.2.1 ^ 2 := by nlinarith [hm1_sheet, hm1_z]
    rw [hsh, hsq, Real.sqrt_sq hm1_nn]
  set x₂ := boost3 (-s) (rot3 φ₁ px)
  set y₂ := boost3 (-s) (rot3 φ₁ py)
  have hsum_xy : x₂.1 + y₂.1 = c2 ∧ x₂.2.1 + y₂.2.1 = 0 ∧ x₂.2.2 + y₂.2.2 = 0 := by
    have hlin : (x₂.1 + y₂.1, x₂.2.1 + y₂.2.1, x₂.2.2 + y₂.2.2) =
        (c2 * (boost3 (-s) m₁).1, c2 * (boost3 (-s) m₁).2.1, c2 * (boost3 (-s) m₁).2.2) := by
      have hc2ne : c2 ≠ 0 := hc2.ne'
      simp only [x₂, y₂, m₁, m, boost3, rot3]
      ext <;> field_simp <;> ring
    have hm2 : boost3 (-s) m₁ = (1, 0, 0) := by
      simp only [boost3, Real.cosh_neg, Real.sinh_neg, ← hcosh_s, ← hsinh_s, hm1_z]
      have hcs := Real.cosh_sq_sub_sinh_sq s
      ext <;> dsimp only <;> linarith
    rw [hm2] at hlin
    exact ⟨by simpa using congrArg Prod.fst hlin,
      by simpa using congrArg (fun v => v.2.1) hlin,
      by simpa using congrArg (fun v => v.2.2) hlin⟩
  obtain ⟨φ₂, hy3_z, hy3_nn⟩ := exists_rot_align y₂
  let g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun v => rot3 φ₂ (boost3 (-s) (rot3 φ₁ v))
  have hmp : MeasurePreserving g kinematicMeasure kinematicMeasure :=
    (measurePreserving_rot3 φ₂).comp
      ((measurePreserving_boost3 (-s)).comp (measurePreserving_rot3 φ₁))
  have hmink : ∀ u v, minkowskiInner (g u) (g v) = minkowskiInner u v := fun u v => by
    simp only [g, minkowskiInner_rot3, minkowskiInner_boost3]
  have hx3_sheet : -(g px).1 ^ 2 + (g px).2.1 ^ 2 + (g px).2.2 ^ 2 = -1 := by
    have h := hmink px px; simp only [minkowskiInner_eq] at h hpx; linarith
  have hy3_sheet : -(g py).1 ^ 2 + (g py).2.1 ^ 2 + (g py).2.2 ^ 2 = -1 := by
    have h := hmink py py; simp only [minkowskiInner_eq] at h hpy; linarith
  have hsum3 : (g px).1 + (g py).1 = c2 ∧ (g px).2.1 + (g py).2.1 = 0 ∧
      (g px).2.2 + (g py).2.2 = 0 := by
    change (rot3 φ₂ x₂).1 + (rot3 φ₂ y₂).1 = c2 ∧
      (rot3 φ₂ x₂).2.1 + (rot3 φ₂ y₂).2.1 = 0 ∧ (rot3 φ₂ x₂).2.2 + (rot3 φ₂ y₂).2.2 = 0
    refine ⟨hsum_xy.1, ?_, ?_⟩
    · simp only [rot3]
      linear_combination Real.cos φ₂ * hsum_xy.2.1 - Real.sin φ₂ * hsum_xy.2.2
    · simp only [rot3]
      linear_combination Real.sin φ₂ * hsum_xy.2.1 + Real.cos φ₂ * hsum_xy.2.2
  obtain ⟨hgx, hgy⟩ := center_pair_coords hr (g px) (g py) hx3_sheet hy3_sheet
    hsum3.1 hsum3.2.1 hsum3.2.2 hy3_z hy3_nn
  exact ⟨g, hmp, hmink, hgx, hgy⟩

/-- Any point `x` in `PoincareDisk2` maps to `origin` under a `kinematicMeasure`-preserving
Minkowski isometry, so the set of geodesics passing through `x` has kinematic measure `0`. -/
theorem kinematicMeasure_tie_eq_zero (x : PoincareDisk2) :
    kinematicMeasure
      {v : ℝ × ℝ × ℝ | minkowskiInner (poincareToHyperboloid x).toVec v = 0} = 0 := by
  obtain ⟨g, hmp, hmink, hgx, _⟩ := exists_isometry_center_pair x x
  have hgx0 : g (poincareToHyperboloid x).toVec = (1, 0, 0) := by
    simpa [dist_self] using hgx
  have hS : MeasurableSet {v : ℝ × ℝ × ℝ | minkowskiInner (1, 0, 0) v = 0} := by
    have hcont : Continuous (fun v : ℝ × ℝ × ℝ => minkowskiInner (1, 0, 0) v) :=
      continuous_minkowskiInner.comp (continuous_const.prodMk continuous_id)
    exact measurableSet_eq_fun hcont.measurable measurable_const
  have hpre : g ⁻¹' {v | minkowskiInner (1, 0, 0) v = 0} =
      {v | minkowskiInner (poincareToHyperboloid x).toVec v = 0} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← hgx0, hmink]
  rw [← hpre, hmp.measure_preimage hS.nullMeasurableSet, kinematicMeasure, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Measure.map_apply measurable_deSitterMap hS,
    Measure.restrict_apply (measurable_deSitterMap hS)]
  have hset : deSitterMap ⁻¹' {v | minkowskiInner (1, 0, 0) v = 0} ∩ fullGeodesicStrip =
      ({0} : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
    ext ⟨u, θ⟩
    simp [deSitterMap, minkowskiInner_eq, fullGeodesicStrip]
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, volume_singleton, zero_mul, mul_zero]

/-- **Lemma `lem:collision-prob-hr` (Part 1, `main.tex:505`)**:
For any two points `x, y ∈ PoincareDisk2`, the kinematic measure `μ` of the set of geodesics
strictly separating `x` and `y` equals `2 * dist x y`. -/
theorem kinematicMeasure_separating (x y : PoincareDisk2) :
    kinematicMeasure
      {v : ℝ × ℝ × ℝ | minkowskiInner (poincareToHyperboloid x).toVec v *
        minkowskiInner (poincareToHyperboloid y).toVec v < 0} =
      ENNReal.ofReal (2 * dist x y) := by
  set r := dist x y
  have hr : 0 ≤ r := dist_nonneg
  obtain ⟨g, hmp, hmink, hgx, hgy⟩ := exists_isometry_center_pair x y
  set x₀ : ℝ × ℝ × ℝ := (Real.cosh (r / 2), -Real.sinh (r / 2), 0)
  set y₀ : ℝ × ℝ × ℝ := (Real.cosh (r / 2), Real.sinh (r / 2), 0)
  have hS : MeasurableSet {v : ℝ × ℝ × ℝ | minkowskiInner x₀ v * minkowskiInner y₀ v < 0} := by
    have hcont : Continuous (fun v : ℝ × ℝ × ℝ => minkowskiInner x₀ v * minkowskiInner y₀ v) :=
      (continuous_minkowskiInner.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_minkowskiInner.comp (continuous_const.prodMk continuous_id))
    exact measurableSet_lt hcont.measurable measurable_const
  have hpre : g ⁻¹' {v | minkowskiInner x₀ v * minkowskiInner y₀ v < 0} =
      {v | minkowskiInner (poincareToHyperboloid x).toVec v *
        minkowskiInner (poincareToHyperboloid y).toVec v < 0} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, x₀, y₀, ← hgx, ← hgy, hmink]
  rw [← hpre, hmp.measure_preimage hS.nullMeasurableSet, kinematicMeasure, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Measure.map_apply measurable_deSitterMap hS,
    Measure.restrict_apply (measurable_deSitterMap hS)]
  set a := Real.tanh (r / 2)
  have ha_nn : 0 ≤ a := Real.tanh_nonneg (by linarith)
  have ha_lt : a < 1 := Real.tanh_lt_one (r / 2)
  set bound : ℝ → ℝ := fun θ => a * |Real.cos θ| / √(1 - (a * Real.cos θ) ^ 2)
  have hbound_nn (θ : ℝ) : 0 ≤ bound θ := by
    have hden : 0 ≤ √(1 - (a * Real.cos θ) ^ 2) := Real.sqrt_nonneg _
    exact div_nonneg (mul_nonneg ha_nn (abs_nonneg _)) hden
  have hchar (u θ : ℝ) :
      minkowskiInner x₀ (deSitterMap (u, θ)) * minkowskiInner y₀ (deSitterMap (u, θ)) < 0 ↔
        u ∈ Set.Ioo (-bound θ) (bound θ) := by
    have hc : 0 < Real.cosh (r / 2) := Real.cosh_pos _
    have h1ma : 0 < 1 - (a * Real.cos θ) ^ 2 := by
      have h1 : |a * Real.cos θ| < 1 := by
        rw [abs_mul, abs_of_nonneg ha_nn]
        exact (mul_le_of_le_one_right ha_nn (Real.abs_cos_le_one θ)).trans_lt ha_lt
      nlinarith [sq_abs (a * Real.cos θ), abs_nonneg (a * Real.cos θ)]
    have hprod :
        minkowskiInner x₀ (deSitterMap (u, θ)) * minkowskiInner y₀ (deSitterMap (u, θ)) =
          Real.cosh (r / 2) ^ 2 * (u ^ 2 * (1 - (a * Real.cos θ) ^ 2) - (a * Real.cos θ) ^ 2) := by
      simp only [minkowskiInner_eq, x₀, y₀, deSitterMap, a, Real.tanh_eq_sinh_div_cosh]
      have hsq : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
      have hcne : Real.cosh (r / 2) ≠ 0 := hc.ne'
      field_simp
      linear_combination -(Real.sinh (r / 2) ^ 2 * Real.cos θ ^ 2) * hsq
    rw [hprod, mul_neg_iff]
    have hpos : 0 < Real.cosh (r / 2) ^ 2 := pow_pos hc 2
    constructor
    · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
      · have hsq : u ^ 2 < bound θ ^ 2 := by
          dsimp only [bound]
          rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt h1ma.le, lt_div_iff₀ h1ma]
          linarith
        have habs : |u| < bound θ := by
          nlinarith [abs_nonneg u, sq_abs u, hbound_nn θ]
        exact abs_lt.mp habs
      · linarith
    · intro hmem
      refine Or.inl ⟨hpos, ?_⟩
      have habs : |u| < bound θ := abs_lt.mpr hmem
      have hsq : u ^ 2 < bound θ ^ 2 := by
        nlinarith [abs_nonneg u, sq_abs u, hbound_nn θ]
      dsimp only [bound] at hsq
      rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt h1ma.le, lt_div_iff₀ h1ma] at hsq
      linarith
  have hmF : MeasurableSet (deSitterMap ⁻¹' {v | minkowskiInner x₀ v * minkowskiInner y₀ v < 0} ∩
      fullGeodesicStrip) :=
    (measurable_deSitterMap hS).inter (MeasurableSet.univ.prod measurableSet_Ioo)
  have hvol : volume (deSitterMap ⁻¹' {v | minkowskiInner x₀ v * minkowskiInner y₀ v < 0} ∩
      fullGeodesicStrip) = ENNReal.ofReal (4 * r) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_swap,
      Measure.map_apply measurable_swap hmF, Measure.prod_apply (hmF.preimage measurable_swap)]
    have hsec (θ : ℝ) :
        volume (Prod.mk θ ⁻¹' (Prod.swap ⁻¹'
          (deSitterMap ⁻¹' {v | minkowskiInner x₀ v * minkowskiInner y₀ v < 0} ∩
            fullGeodesicStrip))) =
          (Set.Ioo (0 : ℝ) (2 * Real.pi)).indicator (fun t => ENNReal.ofReal (2 * bound t)) θ := by
      by_cases hθ : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)
      · rw [Set.indicator_of_mem hθ]
        have hset : Prod.mk θ ⁻¹' (Prod.swap ⁻¹'
            (deSitterMap ⁻¹' {v | minkowskiInner x₀ v * minkowskiInner y₀ v < 0} ∩
              fullGeodesicStrip)) = Set.Ioo (-bound θ) (bound θ) := by
          ext u
          simp only [Set.mem_preimage, Prod.swap_prod_mk, Set.mem_inter_iff, Set.mem_ofPred_eq,
            fullGeodesicStrip, Set.mem_prod, Set.mem_univ, hθ, and_true]
          exact hchar u θ
        rw [hset, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
      · rw [Set.indicator_of_notMem hθ]
        have hset : Prod.mk θ ⁻¹' (Prod.swap ⁻¹'
            (deSitterMap ⁻¹' {v | minkowskiInner x₀ v * minkowskiInner y₀ v < 0} ∩
              fullGeodesicStrip)) = ∅ := by
          ext u
          simp only [Set.mem_preimage, Prod.swap_prod_mk, Set.mem_inter_iff, fullGeodesicStrip,
            Set.mem_prod, Set.mem_univ, hθ, and_false, Set.mem_empty_iff_false]
        rw [hset, measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Ioo]
    have hcont_b : Continuous bound := by
      refine (continuous_const.mul (continuous_abs.comp Real.continuous_cos)).div ?_ fun θ => ?_
      · exact Real.continuous_sqrt.comp
          (continuous_const.sub ((continuous_const.mul Real.continuous_cos).pow 2))
      · refine (Real.sqrt_pos.mpr ?_).ne'
        have h1 : |a * Real.cos θ| < 1 := by
          rw [abs_mul, abs_of_nonneg ha_nn]
          exact (mul_le_of_le_one_right ha_nn (Real.abs_cos_le_one θ)).trans_lt ha_lt
        nlinarith [sq_abs (a * Real.cos θ), abs_nonneg (a * Real.cos θ)]
    have hint_on : IntegrableOn (fun t => 2 * bound t) (Set.Ioo 0 (2 * Real.pi)) volume :=
      (continuous_const.mul hcont_b).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_of_all _ fun t => mul_nonneg zero_le_two (hbound_nn t)),
      setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral.integral_const_mul]
    have hper : Function.Periodic bound (2 * Real.pi) := fun θ => by
      simp [bound, Real.cos_add_two_pi]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), bound θ =
        ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2), bound θ := by
      have h := hper.intervalIntegral_add_eq (-Real.pi / 2) 0
      simpa [show -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 by ring] using h.symm
    have hsplit_int : ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2), bound θ =
        (∫ θ in (-Real.pi / 2)..(Real.pi / 2), bound θ) +
          (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), bound θ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_b.intervalIntegrable _ _) (hcont_b.intervalIntegrable _ _)).symm
    have hfirst : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), bound θ = r := by
      have hcongr : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), bound θ =
          ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
            a * Real.cos θ / √(1 - (a * Real.cos θ) ^ 2) := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
        simp only [bound, abs_of_nonneg hcos]
      rw [hcongr]
      exact claim_outer_integral r
    have hsecond : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), bound θ = r := by
      have hsub : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), bound θ =
          ∫ θ in (-Real.pi / 2)..(Real.pi / 2), bound (θ + Real.pi) := by
        rw [intervalIntegral.integral_comp_add_right]
        congr 1 <;> ring
      have hper_pi : ∀ θ, bound (θ + Real.pi) = bound θ := fun θ => by
        simp [bound, Real.cos_add_pi]
      rw [hsub]
      simp_rw [hper_pi]
      exact hfirst
    rw [hshift, hsplit_int, hfirst, hsecond]
    congr 1
    ring
  rw [hvol, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private lemma separating_cauchy_schwarz {R w0 w1 w2 v0 v1 v2 : ℝ} (hR : 0 ≤ R)
    (hw0_nn : 0 ≤ w0) (hw0_le : w0 ≤ Real.cosh R) (hww : w1 ^ 2 + w2 ^ 2 ≤ w0 ^ 2 - 1)
    (hv : -v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 1) (hwv : -w0 * v0 + w1 * v1 + w2 * v2 = 0) :
    |v0| ≤ Real.sinh R := by
  have hcs : (w0 * v0) ^ 2 ≤ (w1 ^ 2 + w2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by
    have : w0 * v0 = w1 * v1 + w2 * v2 := by linarith
    rw [this]; nlinarith [sq_nonneg (w1 * v2 - w2 * v1)]
  have hv_norm : v1 ^ 2 + v2 ^ 2 = 1 + v0 ^ 2 := by linarith
  have h1 : w0 ^ 2 * v0 ^ 2 ≤ (w0 ^ 2 - 1) * (1 + v0 ^ 2) := by
    calc w0 ^ 2 * v0 ^ 2 = (w0 * v0) ^ 2 := by ring
      _ ≤ (w1 ^ 2 + w2 ^ 2) * (1 + v0 ^ 2) := by rwa [hv_norm] at hcs
      _ ≤ (w0 ^ 2 - 1) * (1 + v0 ^ 2) := mul_le_mul_of_nonneg_right hww (by positivity)
  have hsh_nn : 0 ≤ Real.sinh R := Real.sinh_nonneg_iff.mpr hR
  have hcosh_sq : Real.cosh R ^ 2 - 1 = Real.sinh R ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq R]
  have hv0_sq : v0 ^ 2 ≤ Real.sinh R ^ 2 := by nlinarith [Real.cosh_pos R]
  nlinarith [abs_nonneg v0, sq_abs v0]

/-- **Geodesic convexity of hyperbolic balls**: any de Sitter vector `v` separating two points
`x, y ∈ closedBall origin R` necessarily lies in `ballGeodesics R` (`|v.1| ≤ sinh R`,
`main.tex:511`). -/
theorem separating_subset_ballGeodesics {R : ℝ} (hR : 0 ≤ R) {x y : PoincareDisk2}
    (hx : x ∈ closedBall PoincareDisk2.origin R) (hy : y ∈ closedBall PoincareDisk2.origin R)
    {v : ℝ × ℝ × ℝ} (hv : minkowskiInner v v = 1)
    (hsep : minkowskiInner (poincareToHyperboloid x).toVec v *
      minkowskiInner (poincareToHyperboloid y).toVec v < 0) :
    v ∈ ballGeodesics R := by
  set px := (poincareToHyperboloid x).toVec
  set py := (poincareToHyperboloid y).toVec
  set α := minkowskiInner px v
  set β := minkowskiInner py v
  have hαβ : α * β < 0 := hsep
  have hden : 0 < |α| + |β| := by
    have : α ≠ 0 := fun h => by rw [h, zero_mul] at hαβ; exact lt_irrefl 0 hαβ
    linarith [abs_pos.mpr this, abs_nonneg β]
  set t := |α| / (|α| + |β|)
  have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith [abs_nonneg β])
  have h1mt : 1 - t = |β| / (|α| + |β|) := by
    dsimp only [t]; field_simp [hden.ne']; ring
  set w : ℝ × ℝ × ℝ :=
    ((1 - t) * px.1 + t * py.1, (1 - t) * px.2.1 + t * py.2.1, (1 - t) * px.2.2 + t * py.2.2)
  have hwv : minkowskiInner w v = 0 := by
    have hlin : minkowskiInner w v = (1 - t) * α + t * β := by
      simp only [minkowskiInner_eq, w, α, β]; ring
    rw [hlin, h1mt]
    dsimp only [t]
    have hαne : α ≠ 0 := fun h => by rw [h, zero_mul] at hαβ; linarith
    rcases lt_or_gt_of_ne hαne with hα | hα
    · have hβ : 0 < β := by nlinarith
      rw [abs_of_neg hα, abs_of_pos hβ]; field_simp [hden.ne']; ring
    · have hβ : β < 0 := by nlinarith
      rw [abs_of_pos hα, abs_of_neg hβ]; field_simp [hden.ne']; ring
  have hx0 : px.1 ≤ Real.cosh R := by
    dsimp only [px]
    rw [Hyperboloid2.toVec_fst, poincareToHyperboloid_x₀_eq_cosh_dist]
    exact Real.cosh_strictMonoOn.monotoneOn dist_nonneg hR (mem_closedBall.mp hx)
  have hy0 : py.1 ≤ Real.cosh R := by
    dsimp only [py]
    rw [Hyperboloid2.toVec_fst, poincareToHyperboloid_x₀_eq_cosh_dist]
    exact Real.cosh_strictMonoOn.monotoneOn dist_nonneg hR (mem_closedBall.mp hy)
  have hw1_le : w.1 ≤ Real.cosh R := by dsimp only [w]; nlinarith
  have hw1_nn : 0 ≤ w.1 := by
    dsimp only [w, px, py]
    rw [Hyperboloid2.toVec_fst, Hyperboloid2.toVec_fst]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (poincareToHyperboloid x).x₀_pos.le)
      (mul_nonneg ht0 (poincareToHyperboloid y).x₀_pos.le)
  have hww : w.2.1 ^ 2 + w.2.2 ^ 2 ≤ w.1 ^ 2 - 1 := by
    have hpx : minkowskiInner px px = -1 := (poincareToHyperboloid x).minkowskiInner_toVec_self
    have hpy : minkowskiInner py py = -1 := (poincareToHyperboloid y).minkowskiInner_toVec_self
    have hpxy : 1 ≤ -minkowskiInner px py := by
      rw [neg_minkowskiInner_poincareToHyperboloid]; exact Real.one_le_cosh _
    have hquad : -minkowskiInner w w =
        (1 - t) ^ 2 * (-minkowskiInner px px) + t ^ 2 * (-minkowskiInner py py) +
          2 * (1 - t) * t * (-minkowskiInner px py) := by
      simp only [minkowskiInner_eq, w]; ring
    have hge1 : 1 ≤ -minkowskiInner w w := by
      rw [hquad, hpx, hpy]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) ht0]
    simp only [minkowskiInner_eq] at hge1
    linarith
  simp only [minkowskiInner_eq] at hv hwv
  exact separating_cauchy_schwarz (v1 := v.2.1) (v2 := v.2.2) hR hw1_nn hw1_le hww
    (by linear_combination hv) (by linear_combination hwv)

/-- General lower bound on the `ℍ²` geodesic-hash collision probability valid for **all** pairs
`x, y ∈ PoincareDisk2` (even outside `B(0, R)`):
`1 - dist x y / (π sinh R) ≤ Pr_{γ ∼ μ_R}[h_γ(x) = h_γ(y)]`. -/
theorem one_sub_dist_div_le_collisionProb_geodesicHash {R : ℝ} (hR : 0 < R)
    (x y : PoincareDisk2) :
    1 - dist x y / (Real.pi * Real.sinh R) ≤
      Cslib.Probability.measureCollisionProb (kinematicProbMeasure R) geodesicHash x y := by
  have := isProbabilityMeasure_kinematicProbMeasure hR
  have hsh : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
  have hmeas_eq := measurableSet_geodesicHash_eq x y
  rw [Cslib.Probability.measureCollisionProb]
  have hcompl := probReal_compl_eq_one_sub (μ := kinematicProbMeasure R) hmeas_eq
  have hne_set : {v : ℝ × ℝ × ℝ | geodesicHash v x = geodesicHash v y}ᶜ =
      {v : ℝ × ℝ × ℝ | geodesicHash v x ≠ geodesicHash v y} := rfl
  rw [hne_set] at hcompl
  have hsub : {v : ℝ × ℝ × ℝ | geodesicHash v x ≠ geodesicHash v y} ⊆
      {v | minkowskiInner (poincareToHyperboloid x).toVec v *
          minkowskiInner (poincareToHyperboloid y).toVec v < 0} ∪
        ({v | minkowskiInner (poincareToHyperboloid x).toVec v = 0} ∪
          {v | minkowskiInner (poincareToHyperboloid y).toVec v = 0}) := by
    intro v hv
    simp only [Set.mem_ofPred_eq, geodesicHash, ne_eq, decide_eq_decide] at hv
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases hx0 : minkowskiInner (poincareToHyperboloid x).toVec v = 0
    · exact Or.inr (Or.inl hx0)
    by_cases hy0 : minkowskiInner (poincareToHyperboloid y).toVec v = 0
    · exact Or.inr (Or.inr hy0)
    left
    rcases lt_or_gt_of_ne hx0 with hxn | hxp <;> rcases lt_or_gt_of_ne hy0 with hyn | hyp
    · exact absurd ⟨fun h => absurd h (not_le.mpr hxn), fun h => absurd h (not_le.mpr hyn)⟩ hv
    · exact mul_neg_of_neg_of_pos hxn hyp
    · exact mul_neg_of_pos_of_neg hxp hyn
    · exact absurd ⟨fun _ => hyp.le, fun _ => hxp.le⟩ hv
  have hmeas_ne : MeasurableSet {v : ℝ × ℝ × ℝ | geodesicHash v x ≠ geodesicHash v y} :=
    hmeas_eq.compl
  have hle_enn : kinematicProbMeasure R {v | geodesicHash v x ≠ geodesicHash v y} ≤
      ENNReal.ofReal (dist x y / (Real.pi * Real.sinh R)) := by
    rw [kinematicProbMeasure_apply hR hmeas_ne]
    have hkm : kinematicMeasure
        ({v | geodesicHash v x ≠ geodesicHash v y} ∩ ballGeodesics R) ≤
        ENNReal.ofReal (2 * dist x y) := by
      calc kinematicMeasure ({v | geodesicHash v x ≠ geodesicHash v y} ∩ ballGeodesics R)
          ≤ kinematicMeasure {v | geodesicHash v x ≠ geodesicHash v y} :=
            measure_mono Set.inter_subset_left
        _ ≤ kinematicMeasure ({v | minkowskiInner (poincareToHyperboloid x).toVec v *
              minkowskiInner (poincareToHyperboloid y).toVec v < 0} ∪
              ({v | minkowskiInner (poincareToHyperboloid x).toVec v = 0} ∪
                {v | minkowskiInner (poincareToHyperboloid y).toVec v = 0})) :=
            measure_mono hsub
        _ ≤ kinematicMeasure {v | minkowskiInner (poincareToHyperboloid x).toVec v *
              minkowskiInner (poincareToHyperboloid y).toVec v < 0} +
            (kinematicMeasure {v | minkowskiInner (poincareToHyperboloid x).toVec v = 0} +
              kinematicMeasure {v | minkowskiInner (poincareToHyperboloid y).toVec v = 0}) :=
            (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
        _ = ENNReal.ofReal (2 * dist x y) := by
            rw [kinematicMeasure_separating, kinematicMeasure_tie_eq_zero,
              kinematicMeasure_tie_eq_zero, add_zero, add_zero]
    refine (mul_le_mul_of_nonneg_left hkm zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (by congr 1; field_simp)
  have hle_real : (kinematicProbMeasure R).real {v | geodesicHash v x ≠ geodesicHash v y} ≤
      dist x y / (Real.pi * Real.sinh R) := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn
  linarith

/-- **Lemma `lem:collision-prob-hr` (Part 2, `main.tex:505-509`, Eq. `eq:collision`)**:
For any two points `x, y ∈ closedBall PoincareDisk2.origin R` (`R > 0`), the collision probability
under the normalized kinematic measure `μ_R` is exactly `1 - dist x y / (π sinh R)`. -/
theorem collisionProb_geodesicHash {R : ℝ} (hR : 0 < R) {x y : PoincareDisk2}
    (hx : x ∈ closedBall PoincareDisk2.origin R) (hy : y ∈ closedBall PoincareDisk2.origin R) :
    Cslib.Probability.measureCollisionProb (kinematicProbMeasure R) geodesicHash x y =
      1 - dist x y / (Real.pi * Real.sinh R) := by
  have hge := one_sub_dist_div_le_collisionProb_geodesicHash hR x y
  have := isProbabilityMeasure_kinematicProbMeasure hR
  have hsh : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
  have hmeas_eq := measurableSet_geodesicHash_eq x y
  rw [Cslib.Probability.measureCollisionProb] at hge ⊢
  have hcompl := probReal_compl_eq_one_sub (μ := kinematicProbMeasure R) hmeas_eq
  have hne_set : {v : ℝ × ℝ × ℝ | geodesicHash v x = geodesicHash v y}ᶜ =
      {v : ℝ × ℝ × ℝ | geodesicHash v x ≠ geodesicHash v y} := rfl
  rw [hne_set] at hcompl
  have hsep_meas : MeasurableSet
      {v : ℝ × ℝ × ℝ | minkowskiInner (poincareToHyperboloid x).toVec v *
        minkowskiInner (poincareToHyperboloid y).toVec v < 0} := by
    have hcont : Continuous (fun v : ℝ × ℝ × ℝ =>
        minkowskiInner (poincareToHyperboloid x).toVec v *
          minkowskiInner (poincareToHyperboloid y).toVec v) :=
      (continuous_minkowskiInner.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_minkowskiInner.comp (continuous_const.prodMk continuous_id))
    exact measurableSet_lt hcont.measurable measurable_const
  have hsep_sub_ne :
      {v : ℝ × ℝ × ℝ | minkowskiInner (poincareToHyperboloid x).toVec v *
        minkowskiInner (poincareToHyperboloid y).toVec v < 0} ⊆
      {v : ℝ × ℝ × ℝ | geodesicHash v x ≠ geodesicHash v y} := by
    intro v hv
    rw [Set.mem_ofPred_eq] at hv
    simp only [Set.mem_ofPred_eq, geodesicHash, ne_eq, decide_eq_decide]
    intro hiff
    rcases mul_neg_iff.mp hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hiff.mp h1.le; linarith
    · have := hiff.mpr h2.le; linarith
  have hsep_ball :
      kinematicMeasure ({v | minkowskiInner (poincareToHyperboloid x).toVec v *
        minkowskiInner (poincareToHyperboloid y).toVec v < 0} ∩ ballGeodesics R) =
      kinematicMeasure {v | minkowskiInner (poincareToHyperboloid x).toVec v *
        minkowskiInner (poincareToHyperboloid y).toVec v < 0} := by
    have hball : MeasurableSet (ballGeodesics R) :=
      measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const
    rw [kinematicMeasure, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.map_apply measurable_deSitterMap (hsep_meas.inter hball),
      Measure.map_apply measurable_deSitterMap hsep_meas,
      Measure.restrict_apply (measurable_deSitterMap (hsep_meas.inter hball)),
      Measure.restrict_apply (measurable_deSitterMap hsep_meas)]
    congr 2
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, separating_subset_ballGeodesics hR.le hx hy
        (minkowskiInner_deSitterMap_self p) h1⟩, h2⟩
  have hge_enn : ENNReal.ofReal (dist x y / (Real.pi * Real.sinh R)) ≤
      kinematicProbMeasure R {v | geodesicHash v x ≠ geodesicHash v y} := by
    rw [← hne_set, kinematicProbMeasure_apply hR hmeas_eq.compl, hne_set]
    have hle1 : kinematicMeasure {v | minkowskiInner (poincareToHyperboloid x).toVec v *
          minkowskiInner (poincareToHyperboloid y).toVec v < 0} ≤
        kinematicMeasure ({v | geodesicHash v x ≠ geodesicHash v y} ∩ ballGeodesics R) := by
      rw [← hsep_ball]
      exact measure_mono (Set.inter_subset_inter_left _ hsep_sub_ne)
    rw [kinematicMeasure_separating] at hle1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hle1 zero_le)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (by congr 1; field_simp)
  have hge_real : dist x y / (Real.pi * Real.sinh R) ≤
      (kinematicProbMeasure R).real {v | geodesicHash v x ≠ geodesicHash v y} := by
    rw [measureReal_def]
    exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
      (ENNReal.toReal_mono (measure_ne_top _ _) hge_enn)
  linarith

/-! ### Lemma `lem:log-ratio` (`main.tex:565-567`) and `thm:lsh-ub-2d` (`main.tex:363-366`) -/

/-- **Lemma `lem:log-ratio` (`main.tex:565-567`, Lemma 1 of Datar et al. 2004)**:
For `x ∈ [0, 1)` and `ℓ > 1` such that `1 - ℓ * x > 0`,
`log (1 - x) / log (1 - ℓ * x) ≤ 1 / ℓ`. -/
theorem log_one_sub_div_log_one_sub_mul_le {x ℓ : ℝ} (hx0 : 0 ≤ x) (hℓ : 1 < ℓ)
    (h1 : 0 < 1 - ℓ * x) :
    Real.log (1 - x) / Real.log (1 - ℓ * x) ≤ 1 / ℓ := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp only [mul_zero, sub_zero, Real.log_one, div_zero]
    positivity
  · have h := Cslib.DataStructure.NearNeighbor.rho_one_sub_le hx_pos hℓ (by linarith)
    simpa only [Cslib.DataStructure.NearNeighbor.rho, one_div (1 - x), one_div (1 - ℓ * x),
      Real.log_inv, neg_div_neg_eq] using h

/-- **Theorem `thm:lsh-ub-2d` (`main.tex:363-366`)**:
For any bounded hyperbolic disk `closedBall origin R ⊆ ℍ²` (`R > 0`) and parameters `r > 0`,
`c > 1`, choosing `R' = max R (c * r)` yields an `(r, c * r, p₁, p₂)`-sensitive LSH family on
`closedBall origin R` (via the normalized kinematic measure `μ_{R'}` and random geodesic partition
`geodesicHash`) with `0 < p₂ < p₁ < 1` and `ρ(p₁, p₂) ≤ 1 / c`. -/
theorem lsh_ub_2d {R r c : ℝ} (hR : 0 < R) (hr : 0 < r) (hc : 1 < c) :
    let R' := max R (c * r)
    let p₁ := 1 - r / (Real.pi * Real.sinh R')
    let p₂ := 1 - c * r / (Real.pi * Real.sinh R')
    IsMetricLSH (kinematicProbMeasure R')
      (fun v (x : closedBall PoincareDisk2.origin R) => geodesicHash v x.1) r c p₁ p₂ ∧
    lshRho p₁ p₂ ≤ 1 / c := by
  set R' := max R (c * r)
  have hR'_ge_R : R ≤ R' := le_max_left R (c * r)
  have hR'_ge_cr : c * r ≤ R' := le_max_right R (c * r)
  have hR'_pos : 0 < R' := lt_of_lt_of_le hR hR'_ge_R
  have hsh_ge : R' ≤ Real.sinh R' := Real.self_le_sinh_iff.mpr hR'_pos.le
  have hsh_pos : 0 < Real.sinh R' := Real.sinh_pos_iff.mpr hR'_pos
  have hcr_lt : c * r < Real.pi * Real.sinh R' := by
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    nlinarith
  have hw_pos : 0 < Real.pi * Real.sinh R' := mul_pos Real.pi_pos hsh_pos
  set p₁ := 1 - r / (Real.pi * Real.sinh R')
  set p₂ := 1 - c * r / (Real.pi * Real.sinh R')
  have hp₂_pos : 0 < p₂ := sub_pos.mpr ((div_lt_one hw_pos).mpr hcr_lt)
  have hp₂_lt_p₁ : p₂ < p₁ := by
    have hlt : r < c * r := lt_mul_of_one_lt_left hr hc
    linarith [div_lt_div_of_pos_right hlt hw_pos]
  have hp₁_lt_one : p₁ < 1 := by linarith [div_pos hr hw_pos]
  refine ⟨{
    isProb := isProbabilityMeasure_kinematicProbMeasure hR'_pos
    countable_codomain := inferInstance
    measurable_collision := fun x y => measurableSet_geodesicHash_eq x.1 y.1
    r_pos := hr
    one_lt_c := hc
    p₂_pos := hp₂_pos
    p₂_lt_p₁ := hp₂_lt_p₁
    p₁_lt_one := hp₁_lt_one
    sensitive := {
      le_of_near := fun x y hnear => by
        have hx' := closedBall_subset_closedBall hR'_ge_R x.2
        have hy' := closedBall_subset_closedBall hR'_ge_R y.2
        change p₁ ≤ Cslib.Probability.measureCollisionProb (kinematicProbMeasure R')
          geodesicHash x.1 y.1
        rw [collisionProb_geodesicHash hR'_pos hx' hy']
        linarith [div_le_div_of_nonneg_right (show dist x.1 y.1 ≤ r from hnear) hw_pos.le]
      le_of_far := fun x y hfar => by
        have hx' := closedBall_subset_closedBall hR'_ge_R x.2
        have hy' := closedBall_subset_closedBall hR'_ge_R y.2
        change Cslib.Probability.measureCollisionProb (kinematicProbMeasure R')
          geodesicHash x.1 y.1 ≤ p₂
        rw [collisionProb_geodesicHash hR'_pos hx' hy']
        linarith [div_le_div_of_nonneg_right (show c * r ≤ dist x.1 y.1 from hfar) hw_pos.le]
    }
  }, ?_⟩
  have h := Cslib.DataStructure.NearNeighbor.rho_one_sub_le (div_pos hr hw_pos) hc
    (by rw [← mul_div_assoc]; exact (div_lt_one hw_pos).mpr hcr_lt)
  change Cslib.DataStructure.NearNeighbor.rho p₁ p₂ ≤ 1 / c
  simpa only [p₁, p₂, mul_div_assoc] using h

end Papers.arxiv_2603_19724
