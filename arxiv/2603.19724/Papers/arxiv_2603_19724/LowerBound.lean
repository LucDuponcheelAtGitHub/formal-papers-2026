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
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.BooleanAnalysis.Noise
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# LSH Lower Bound in Hyperbolic Space

Formalization of Section 5 of `arXiv:2603.19724`: the elementary `arcosh (1 + x)` bounds
(`main.tex:702`), the locally Euclidean embedding of the Hamming cube `{0, 1}^m` into
`HyperbolicHalfSpace m` (`main.tex:697-705`), a self-contained proof from scratch of the
O'Donnell–Wu–Zhou (2014) Theorem 5.2 Hamming LSH lower bound via Fourier noise stability
(`Cslib.BitString.noiseStability_eq_sum`), and the repaired hyperbolic LSH lower bound Theorem
`thm:lsh-lb` (`main.tex:397`, both fixed-`η` exponential-`p₂` and uniform `o_d(1)` versions).
For the tiny-`p₂` counterexample showing the non-tiny-`p₂` hypothesis is necessary and
intended-domain non-vacuity witnesses, see `Papers.arxiv_2603_19724.LowerBoundCounterexample`.

## Main definitions

* `Papers.«arxiv-2603.19724».embedHamming`: embeds the binary Hamming cube `Fin m → Bool` into
  `HyperbolicHalfSpace m` at height `z > 0` (`main.tex:697`).

## Main results

* `Papers.«arxiv-2603.19724».arcosh_one_add_bounds`: for `0 ≤ x ≤ 1`,
  `√(2 x) (1 - x / 12) ≤ arcosh (1 + x) ≤ √(2 x)` (`main.tex:702`).
* `Papers.«arxiv-2603.19724».embedHamming_dist_bounds`: `main.tex:704` distance distortion bounds
  for `embedHamming`.
* `Papers.«arxiv-2603.19724».hamming_lsh_lower_bound`: O'Donnell–Wu–Zhou (2014) Theorem 5.2
  (`main.tex:691`) proved unconditionally from scratch under standard Lean axioms.
* `Papers.«arxiv-2603.19724».lsh_lower_bound_hyperbolic`,
  `Papers.«arxiv-2603.19724».lsh_lower_bound_hyperbolic_tendsto`: Theorem `thm:lsh-lb`
  (`main.tex:397`) repaired with the necessary non-tiny-`p₂` hypothesis.
-/

public section

namespace Papers.arxiv_2603_19724

open MeasureTheory Real Set Metric Finset Filter
open scoped BigOperators ENNReal

/-! ### Elementary `arcosh (1 + x)` Bounds and Hamming Cube Embedding (`main.tex:697-705`) -/

/-- Six-step elementary upper bound `cosh t ≤ 1 + t²/2 + t⁴/24 + t⁶/360` for `0 ≤ t ≤ 2`. -/
private lemma cosh_le_poly6 {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    Real.cosh t ≤ 1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 360 := by
  have h1 (u : ℝ) (hu0 : 0 ≤ u) (hu2 : u ≤ 2) : Real.sinh u ≤ 2 * u := by
    have hsh := Real.sinh_le_mul_exp_sq_div_six hu0
    have hexp_le : Real.exp (u ^ 2 / 6) ≤ 2 := by
      have hsq : u ^ 2 / 6 ≤ 2 / 3 := by nlinarith
      have hmono := Real.exp_le_exp.mpr hsq
      have he2 : Real.exp (2 / 3 : ℝ) ^ 3 < 2 ^ 3 := by
        calc Real.exp (2 / 3 : ℝ) ^ 3
            = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ < 2 ^ 3 := by
            have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            nlinarith [Real.exp_pos 1]
      have hpos := Real.exp_pos (2 / 3 : ℝ)
      nlinarith [sq_nonneg (Real.exp (2 / 3 : ℝ) - 2)]
    nlinarith
  have h2 (u : ℝ) (hu0 : 0 ≤ u) (hu2 : u ≤ 2) : Real.cosh u ≤ 1 + u ^ 2 := by
    have hm : MonotoneOn (fun x : ℝ => 1 + x ^ 2 - Real.cosh x) (Icc 0 2) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2) (by fun_prop) (by fun_prop)
      intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt (fun y : ℝ => 1 + y ^ 2 - Real.cosh y) (2 * x - Real.sinh x) x := by
        refine (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)).sub
          (Real.hasDerivAt_cosh x)).congr_deriv ?_; ring
      rw [hd.deriv]; linarith [h1 x hx.1.le hx.2.le]
    have h0 := hm ⟨le_rfl, by norm_num⟩ ⟨hu0, hu2⟩ hu0
    simp at h0; linarith
  have h3 (u : ℝ) (hu0 : 0 ≤ u) (hu2 : u ≤ 2) : Real.sinh u ≤ u + u ^ 3 / 3 := by
    have hm : MonotoneOn (fun x : ℝ => x + x ^ 3 / 3 - Real.sinh x) (Icc 0 2) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2) (by fun_prop) (by fun_prop)
      intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt (fun y : ℝ => y + y ^ 3 / 3 - Real.sinh y)
          (1 + x ^ 2 - Real.cosh x) x := by
        refine (((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 3)).sub
          (Real.hasDerivAt_sinh x)).congr_deriv ?_; ring
      rw [hd.deriv]; linarith [h2 x hx.1.le hx.2.le]
    have h0 := hm ⟨le_rfl, by norm_num⟩ ⟨hu0, hu2⟩ hu0
    simp at h0; linarith
  have h4 (u : ℝ) (hu0 : 0 ≤ u) (hu2 : u ≤ 2) : Real.cosh u ≤ 1 + u ^ 2 / 2 + u ^ 4 / 12 := by
    have hm : MonotoneOn (fun x : ℝ => 1 + x ^ 2 / 2 + x ^ 4 / 12 - Real.cosh x) (Icc 0 2) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2) (by fun_prop) (by fun_prop)
      intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / 2 + y ^ 4 / 12 - Real.cosh y)
          (x + x ^ 3 / 3 - Real.sinh x) x := by
        refine ((((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 12)).sub (Real.hasDerivAt_cosh x)).congr_deriv ?_; ring
      rw [hd.deriv]; linarith [h3 x hx.1.le hx.2.le]
    have h0 := hm ⟨le_rfl, by norm_num⟩ ⟨hu0, hu2⟩ hu0
    simp at h0; linarith
  have h5 (u : ℝ) (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
      Real.sinh u ≤ u + u ^ 3 / 6 + u ^ 5 / 60 := by
    have hm : MonotoneOn (fun x : ℝ => x + x ^ 3 / 6 + x ^ 5 / 60 - Real.sinh x) (Icc 0 2) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2) (by fun_prop) (by fun_prop)
      intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt (fun y : ℝ => y + y ^ 3 / 6 + y ^ 5 / 60 - Real.sinh y)
          (1 + x ^ 2 / 2 + x ^ 4 / 12 - Real.cosh x) x := by
        refine ((((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 60)).sub (Real.hasDerivAt_sinh x)).congr_deriv ?_; ring
      rw [hd.deriv]; linarith [h4 x hx.1.le hx.2.le]
    have h0 := hm ⟨le_rfl, by norm_num⟩ ⟨hu0, hu2⟩ hu0
    simp at h0; linarith
  have hm : MonotoneOn
      (fun x : ℝ => 1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 360 - Real.cosh x) (Icc 0 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2) (by fun_prop) (by fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt
        (fun y : ℝ => 1 + y ^ 2 / 2 + y ^ 4 / 24 + y ^ 6 / 360 - Real.cosh y)
        (x + x ^ 3 / 6 + x ^ 5 / 60 - Real.sinh x) x := by
      refine (((((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).add ((hasDerivAt_pow 6 x).div_const 360)).sub
        (Real.hasDerivAt_cosh x)).congr_deriv ?_; ring
    rw [hd.deriv]; linarith [h5 x hx.1.le hx.2.le]
  have h0 := hm ⟨le_rfl, by norm_num⟩ ⟨ht0, ht2⟩ ht0
  simp at h0; linarith

/-- **Section 5 inequality (`main.tex:702`)**:
For every `0 ≤ x ≤ 1`, `√(2 * x) * (1 - x / 12) ≤ arcosh (1 + x) ≤ √(2 * x)`. -/
theorem arcosh_one_add_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    √(2 * x) * (1 - x / 12) ≤ Real.arcosh (1 + x) ∧ Real.arcosh (1 + x) ≤ √(2 * x) := by
  have hx1_ge : 1 ≤ 1 + x := by linarith
  have hnn_arcosh : 0 ≤ Real.arcosh (1 + x) := Real.arcosh_nonneg hx1_ge
  constructor
  · set t := √(2 * x) * (1 - x / 12)
    have ht0 : 0 ≤ t := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    have hsq2x : √(2 * x) ^ 2 = 2 * x := Real.sq_sqrt (by linarith)
    have ht_le_sqrt : t ≤ √(2 * x) := by
      dsimp only [t]; nlinarith [Real.sqrt_nonneg (2 * x)]
    have ht2 : t ≤ 2 := by
      have hsqrt2 : √(2 * x) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      linarith
    rw [← Real.cosh_strictMonoOn.le_iff_le ht0 hnn_arcosh, Real.cosh_arcosh hx1_ge]
    refine (cosh_le_poly6 ht0 ht2).trans ?_
    have ht2_eq : t ^ 2 / 2 = x - x ^ 2 / 6 + x ^ 3 / 144 := by
      have : t ^ 2 = 2 * x * (1 - x / 12) ^ 2 := by
        dsimp only [t]; rw [mul_pow, hsq2x]
      linarith
    have ht4_le : t ^ 4 / 24 ≤ x ^ 2 / 6 - x ^ 3 / 18 + x ^ 4 / 144 := by
      have h4 : t ^ 4 = 4 * x ^ 2 * (1 - x / 12) ^ 4 := by
        have : t ^ 2 = 2 * x * (1 - x / 12) ^ 2 := by
          dsimp only [t]; rw [mul_pow, hsq2x]
        calc t ^ 4 = (t ^ 2) ^ 2 := by ring
          _ = (2 * x * (1 - x / 12) ^ 2) ^ 2 := by rw [this]
          _ = 4 * x ^ 2 * (1 - x / 12) ^ 4 := by ring
      have hpoly4 : (1 - x / 12) ^ 4 ≤ 1 - x / 3 + x ^ 2 / 24 := by
        have hx3 : x ^ 4 ≤ x ^ 3 := by
          have : 0 ≤ x ^ 3 * (1 - x) := mul_nonneg (pow_nonneg hx0 3) (by linarith)
          linarith
        nlinarith [pow_nonneg hx0 3]
      nlinarith [sq_nonneg x]
    have ht6_le : t ^ 6 / 360 ≤ x ^ 3 / 45 := by
      have h6 : t ^ 6 ≤ (√(2 * x)) ^ 6 := pow_le_pow_left₀ ht0 ht_le_sqrt 6
      have h6eq : (√(2 * x)) ^ 6 = 8 * x ^ 3 := by
        calc (√(2 * x)) ^ 6 = ((√(2 * x)) ^ 2) ^ 3 := by ring
          _ = (2 * x) ^ 3 := by rw [hsq2x]
          _ = 8 * x ^ 3 := by ring
      linarith
    have hx4_le : x ^ 4 ≤ x ^ 3 := by
      have : 0 ≤ x ^ 3 * (1 - x) := mul_nonneg (pow_nonneg hx0 3) (by linarith)
      linarith
    have hx3_nn : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    linarith
  · rw [← Real.cosh_strictMonoOn.le_iff_le hnn_arcosh (Real.sqrt_nonneg _),
      Real.cosh_arcosh hx1_ge]
    have hcosh_ge (u : ℝ) (hu : 0 ≤ u) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
      have hm : MonotoneOn (fun y : ℝ => Real.cosh y - (1 + y ^ 2 / 2)) (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
        intro y hy
        have hd : HasDerivAt (fun w : ℝ => Real.cosh w - (1 + w ^ 2 / 2)) (Real.sinh y - y) y := by
          refine ((Real.hasDerivAt_cosh y).sub
            ((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_pow 2 y).div_const 2))).congr_deriv ?_
          ring
        rw [hd.deriv]; linarith [Real.self_le_sinh_iff.mpr (interior_subset hy)]
      have h0 := hm (le_refl 0) hu hu
      simp at h0; linarith
    have h := hcosh_ge (√(2 * x)) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by linarith)] at h
    linarith

/-- Embedding of the `m`-dimensional binary Hamming cube `{0, 1}^m` into `HyperbolicHalfSpace m`
at uniform height `z > 0`: `x ↦ (z, x)` (`main.tex:697`). -/
@[nolint defsWithUnderscore]
def embedHamming (m : ℕ) (z : ℝ) (hz : 0 < z) (x : Fin m → Bool) : HyperbolicHalfSpace m :=
  ⟨z, WithLp.toLp 2 (fun i => if x i then (1 : ℝ) else 0), hz⟩

/-- Exact hyperbolic distance formula for `embedHamming` (`main.tex:698`). -/
theorem embedHamming_dist_eq (m : ℕ) {z : ℝ} (hz : 0 < z) (x y : Fin m → Bool) :
    dist (embedHamming m z hz x) (embedHamming m z hz y) =
      Real.arcosh (1 + (hammingDist x y : ℝ) / (2 * z ^ 2)) := by
  rw [HyperbolicHalfSpace.dist_eq_arcosh]
  have hnorm : ‖(embedHamming m z hz x).horiz - (embedHamming m z hz y).horiz‖ ^ 2 =
      (hammingDist x y : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, hammingDist, Finset.card_filter, Nat.cast_sum]
    simp only [embedHamming, WithLp.ofLp_sub, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> norm_num
  have hht : (embedHamming m z hz x).height = z ∧ (embedHamming m z hz y).height = z := ⟨rfl, rfl⟩
  rw [hnorm, hht.1, hht.2]
  congr 2
  ring

/-- **Section 5 embedding distortion (`main.tex:704`)**:
For `0 < ε ≤ 1` and `z ≥ √(m / (2 ε))`, `√(hammingDist x y) * (1 - ε / 12) ≤
dist (embedHamming m z hz x) (embedHamming m z hz y) * z ≤ √(hammingDist x y)`. -/
theorem embedHamming_dist_bounds {m : ℕ} {z ε : ℝ} (hz : 0 < z) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hz_ge : √((m : ℝ) / (2 * ε)) ≤ z) (x y : Fin m → Bool) :
    √(hammingDist x y : ℝ) * (1 - ε / 12) ≤
      dist (embedHamming m z hz x) (embedHamming m z hz y) * z ∧
    dist (embedHamming m z hz x) (embedHamming m z hz y) * z ≤ √(hammingDist x y : ℝ) := by
  rw [embedHamming_dist_eq]
  set u : ℝ := (hammingDist x y : ℝ) / (2 * z ^ 2)
  have hu0 : 0 ≤ u := by positivity
  have hzsq : (m : ℝ) / (2 * ε) ≤ z ^ 2 := by
    have h := Real.sqrt_le_iff.mp hz_ge
    exact h.2
  have hhd_le : (hammingDist x y : ℝ) ≤ m := by
    have h1 : hammingDist x y ≤ Fintype.card (Fin m) := hammingDist_le_card_fintype
    simpa using (Nat.cast_le (α := ℝ)).mpr h1
  have hu_le_ε : u ≤ ε := by
    dsimp only [u]
    rw [div_le_iff₀ (by positivity)]
    have h2 : (m : ℝ) ≤ 2 * ε * z ^ 2 := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hzsq
    linarith
  have hu1 : u ≤ 1 := hu_le_ε.trans hε1
  obtain ⟨hlo, hhi⟩ := arcosh_one_add_bounds hu0 hu1
  have hsqrt_u : √(2 * u) * z = √(hammingDist x y : ℝ) := by
    have heq : 2 * u = (hammingDist x y : ℝ) / z ^ 2 := by
      dsimp only [u]; field_simp
    rw [heq, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hz.le, div_mul_cancel₀ _ hz.ne']
  constructor
  · calc √(hammingDist x y : ℝ) * (1 - ε / 12)
        = √(2 * u) * z * (1 - ε / 12) := by rw [← hsqrt_u]
      _ ≤ √(2 * u) * z * (1 - u / 12) := by
          have : 0 ≤ √(2 * u) * z := by positivity
          nlinarith
      _ = (√(2 * u) * (1 - u / 12)) * z := by ring
      _ ≤ Real.arcosh (1 + u) * z := mul_le_mul_of_nonneg_right hlo hz.le
  · calc Real.arcosh (1 + u) * z
        ≤ √(2 * u) * z := mul_le_mul_of_nonneg_right hhi hz.le
      _ = √(hammingDist x y : ℝ) := hsqrt_u

/-! ### O'Donnell–Wu–Zhou (2014) Theorem 5.2 via Fourier Noise Stability (From Scratch) -/

/-- Linear tangent upper bound for the concave power function `t ↦ t ^ α` (`0 < α < 1`):
`t ^ α ≤ α * A ^ (α - 1) * t + (1 - α) * A ^ α` for all `t ≥ 0`, `A > 0`. -/
private lemma rpow_le_linear_tangent {α t A : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 ≤ t) (hA : 0 < A) :
    t ^ α ≤ α * A ^ (α - 1) * t + (1 - α) * A ^ α := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hα0.le (sub_nonneg.mpr hα1.le)
    (div_nonneg ht hA.le) zero_le_one (by ring)
  simp only [Real.one_rpow, mul_one] at hgm
  have hAα : 0 < A ^ α := Real.rpow_pos_of_pos hA α
  have hmul := mul_le_mul_of_nonneg_left hgm hAα.le
  rw [← Real.mul_rpow hA.le (div_nonneg ht hA.le), mul_div_cancel₀ _ hA.ne'] at hmul
  refine hmul.trans_eq ?_
  have hsub : A ^ α * (A⁻¹) = A ^ (α - 1) := by
    rw [Real.rpow_sub hA, Real.rpow_one, div_eq_mul_inv]
  calc A ^ α * (α * (t / A) + (1 - α))
      = α * (A ^ α * A⁻¹) * t + (1 - α) * A ^ α := by rw [div_eq_mul_inv]; ring
    _ = α * A ^ (α - 1) * t + (1 - α) * A ^ α := by rw [hsub]

/-- Single-function `ρ`-correlated collision probability on `Fin m → Bool`. -/
private noncomputable def corrCollisionSingle {m : ℕ} {Y : Type*} (ρ : ℝ)
    (g : (Fin m → Bool) → Y) : ℝ := by
  classical
  exact 𝔼 x : Fin m → Bool, Cslib.BitString.bernoulliAverage ((1 - ρ) / 2)
    (fun P => if g x = g (x + P) then 1 else 0)

/-- Express `corrCollisionSingle ρ g` as the sum of Fourier noise stabilities over all buckets. -/
private lemma corrCollisionSingle_eq_sum_noiseStability {m : ℕ} {Y : Type*} [DecidableEq Y]
    (ρ : ℝ) (g : (Fin m → Bool) → Y) :
    corrCollisionSingle ρ g =
      ∑ u ∈ Finset.univ.image g,
        Cslib.BitString.noiseStability ρ (fun x => if g x = u then 1 else 0) := by
  classical
  have hpt (x P : Fin m → Bool) :
      (if g x = g (x + P) then (1 : ℝ) else 0) =
        ∑ u ∈ Finset.univ.image g,
          (if g x = u then (1 : ℝ) else 0) * (if g (x + P) = u then 1 else 0) := by
    rw [Finset.sum_eq_single (g x)]
    · by_cases h : g x = g (x + P) <;> simp [h, eq_comm]
    · intro u _ hu; simp [Ne.symm hu]
    · intro hnot; exact absurd (Finset.mem_image_of_mem g (Finset.mem_univ x)) hnot
  have h1 : corrCollisionSingle ρ g =
      𝔼 x : Fin m → Bool, Cslib.BitString.bernoulliAverage ((1 - ρ) / 2)
        (fun P => ∑ u ∈ Finset.univ.image g,
          (if g x = u then (1 : ℝ) else 0) * (if g (x + P) = u then 1 else 0)) := by
    unfold corrCollisionSingle
    congr 1; funext x; congr 1; funext P
    rw [← hpt x P]
    by_cases h : g x = g (x + P) <;> simp [h]
  rw [h1]
  simp_rw [Cslib.BitString.bernoulliAverage_sum, Cslib.BitString.bernoulliAverage_const_mul]
  rw [Finset.expect_sum_comm]
  rfl

/-- Total Fourier weight across all buckets sums to `1`. -/
private lemma corrCollisionSingle_one {m : ℕ} {Y : Type*} (g : (Fin m → Bool) → Y) :
    corrCollisionSingle 1 g = 1 := by
  classical
  have hz (x : Fin m → Bool) : x + (fun _ => false) = x := funext fun i => by
    change Bool.xor (x i) false = x i; cases x i <;> rfl
  unfold corrCollisionSingle
  simp [Cslib.BitString.bernoulliAverage_zero, hz]

/-- Pointwise tangent inequality for `corrCollisionSingle` (`0 < ρ₂ < ρ₁ < 1`, `A > 0`). -/
private lemma corrCollisionSingle_le_tangent {m : ℕ} {Y : Type*} {ρ₁ ρ₂ A : ℝ}
    (hρ₂ : 0 < ρ₂) (hρ₂ρ₁ : ρ₂ < ρ₁) (hρ₁ : ρ₁ < 1) (hA : 0 < A)
    (g : (Fin m → Bool) → Y) :
    let α := Real.log ρ₁ / Real.log ρ₂
    corrCollisionSingle ρ₁ g ≤
      α * A ^ (α - 1) * corrCollisionSingle ρ₂ g + (1 - α) * A ^ α := by
  classical
  set α := Real.log ρ₁ / Real.log ρ₂
  have hρ₁_pos : 0 < ρ₁ := hρ₂.trans hρ₂ρ₁
  have hlog₂_neg : Real.log ρ₂ < 0 := Real.log_neg hρ₂ (hρ₂ρ₁.trans hρ₁)
  have hlog₁_neg : Real.log ρ₁ < 0 := Real.log_neg hρ₁_pos hρ₁
  have hlog_lt : Real.log ρ₂ < Real.log ρ₁ := Real.log_lt_log hρ₂ hρ₂ρ₁
  have hα0 : 0 < α := div_pos_of_neg_of_neg hlog₁_neg hlog₂_neg
  have hα1 : α < 1 := (div_lt_one_of_neg hlog₂_neg).mpr hlog_lt
  have hpow_eq (k : ℕ) : ρ₁ ^ k = (ρ₂ ^ k) ^ α := by
    have hbase : ρ₁ = ρ₂ ^ α := by
      rw [Real.rpow_def_of_pos hρ₂]
      have : Real.log ρ₂ * α = Real.log ρ₁ := mul_div_cancel₀ _ hlog₂_neg.ne
      rw [this, Real.exp_log hρ₁_pos]
    rw [hbase, ← Real.rpow_natCast ρ₂ k, ← Real.rpow_mul hρ₂.le,
      ← Real.rpow_natCast (ρ₂ ^ α) k, ← Real.rpow_mul hρ₂.le, mul_comm]
  rw [corrCollisionSingle_eq_sum_noiseStability ρ₁ g,
    corrCollisionSingle_eq_sum_noiseStability ρ₂ g]
  have hsum_one : ∑ u ∈ Finset.univ.image g, ∑ S : Finset (Fin m),
      Cslib.BitString.fourierCoeff (fun x => if g x = u then (1 : ℝ) else 0) S ^ 2 = 1 := by
    have h1 := corrCollisionSingle_one g
    rw [corrCollisionSingle_eq_sum_noiseStability] at h1
    simpa [Cslib.BitString.noiseStability_eq_sum] using h1
  simp_rw [Cslib.BitString.noiseStability_eq_sum]
  calc ∑ u ∈ Finset.univ.image g, ∑ S : Finset (Fin m),
          ρ₁ ^ #S * Cslib.BitString.fourierCoeff (fun x => if g x = u then (1 : ℝ) else 0) S ^ 2
      ≤ ∑ u ∈ Finset.univ.image g, ∑ S : Finset (Fin m),
          (α * A ^ (α - 1) * ρ₂ ^ #S + (1 - α) * A ^ α) *
            Cslib.BitString.fourierCoeff (fun x => if g x = u then (1 : ℝ) else 0) S ^ 2 := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun S _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [hpow_eq #S]
        exact rpow_le_linear_tangent hα0 hα1 (pow_nonneg hρ₂.le _) hA
    _ = α * A ^ (α - 1) * (∑ u ∈ Finset.univ.image g, ∑ S : Finset (Fin m),
          ρ₂ ^ #S * Cslib.BitString.fourierCoeff (fun x => if g x = u then (1 : ℝ) else 0) S ^ 2) +
        (1 - α) * A ^ α * (∑ u ∈ Finset.univ.image g, ∑ S : Finset (Fin m),
          Cslib.BitString.fourierCoeff (fun x => if g x = u then (1 : ℝ) else 0) S ^ 2) := by
        simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = α * A ^ (α - 1) * (∑ u ∈ Finset.univ.image g, ∑ S : Finset (Fin m),
          ρ₂ ^ #S * Cslib.BitString.fourierCoeff (fun x => if g x = u then (1 : ℝ) else 0) S ^ 2) +
        (1 - α) * A ^ α := by rw [hsum_one, mul_one]

/-- Family-averaged `ρ`-correlated collision probability on `Fin m → Bool`. -/
private noncomputable def corrCollisionFamily {ι Y : Type*} {m : ℕ} [MeasurableSpace ι]
    (seed : Measure ι) (hash : ι → (Fin m → Bool) → Y) (ρ : ℝ) : ℝ :=
  𝔼 x : Fin m → Bool, Cslib.BitString.bernoulliAverage ((1 - ρ) / 2)
    (fun P => Cslib.Probability.measureCollisionProb seed hash x (x + P))

/-- Integral representation of `corrCollisionFamily` over the seed space `seed`. -/
private lemma corrCollisionFamily_eq_integral {ι Y : Type*} {m : ℕ} [MeasurableSpace ι]
    (seed : Measure ι) [IsProbabilityMeasure seed] (hash : ι → (Fin m → Bool) → Y)
    (hmeas : ∀ x y, MeasurableSet {i | hash i x = hash i y}) (ρ : ℝ) :
    Integrable (fun i => corrCollisionSingle ρ (hash i)) seed ∧
    corrCollisionFamily seed hash ρ = ∫ i, corrCollisionSingle ρ (hash i) ∂seed := by
  classical
  set w : (Fin m → Bool) × (Fin m → Bool) → ℝ := fun p =>
    (Fintype.card (Fin m → Bool) : ℝ)⁻¹ * Cslib.BitString.bernoulliWeight ((1 - ρ) / 2) p.2
  have hsingle (i : ι) : corrCollisionSingle ρ (hash i) =
      ∑ p : (Fin m → Bool) × (Fin m → Bool),
        w p * ({j | hash j p.1 = hash j (p.1 + p.2)}).indicator (fun _ => (1 : ℝ)) i := by
    unfold corrCollisionSingle
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Cslib.BitString.bernoulliAverage, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    dsimp only [w]
    rw [mul_assoc]
    congr 1
  have hint_term (p : (Fin m → Bool) × (Fin m → Bool)) :
      Integrable (fun i => w p *
        ({j | hash j p.1 = hash j (p.1 + p.2)}).indicator (fun _ => (1 : ℝ)) i) seed :=
    ((integrable_const (1 : ℝ)).indicator (hmeas p.1 (p.1 + p.2))).const_mul (w p)
  have hint : Integrable (fun i => corrCollisionSingle ρ (hash i)) seed := by
    simp_rw [hsingle]
    exact integrable_finsetSum _ fun p _ => hint_term p
  refine ⟨hint, ?_⟩
  simp_rw [hsingle]
  rw [integral_finsetSum _ fun p _ => hint_term p]
  have hterm (p : (Fin m → Bool) × (Fin m → Bool)) :
      ∫ i, w p * ({j | hash j p.1 = hash j (p.1 + p.2)}).indicator (fun _ => (1 : ℝ)) i ∂seed =
        w p * seed.real {j | hash j p.1 = hash j (p.1 + p.2)} := by
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hmeas p.1 (p.1 + p.2)),
      smul_eq_mul, mul_one]
  simp_rw [hterm]
  rw [corrCollisionFamily, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Cslib.BitString.bernoulliAverage, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  dsimp only [w, Cslib.Probability.measureCollisionProb]
  ring

/-- **Core Fourier noise-stability power inequality** (O'Donnell–Wu–Zhou 2014):
For `0 < ρ₂ < ρ₁ < 1` and any LSH family on `Fin m → Bool`,
`C_{ρ₁} ≤ C_{ρ₂} ^ (log ρ₁ / log ρ₂)`. -/
private theorem corrCollisionFamily_le_rpow {ι Y : Type*} {m : ℕ} [MeasurableSpace ι]
    (seed : Measure ι) [IsProbabilityMeasure seed] (hash : ι → (Fin m → Bool) → Y)
    (hmeas : ∀ x y, MeasurableSet {i | hash i x = hash i y})
    {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (hρ₂ρ₁ : ρ₂ < ρ₁) (hρ₁ : ρ₁ < 1) :
    corrCollisionFamily seed hash ρ₁ ≤
      (corrCollisionFamily seed hash ρ₂) ^ (Real.log ρ₁ / Real.log ρ₂) := by
  set α := Real.log ρ₁ / Real.log ρ₂
  have hρ₁_pos : 0 < ρ₁ := hρ₂.trans hρ₂ρ₁
  have hlog₂_neg : Real.log ρ₂ < 0 := Real.log_neg hρ₂ (hρ₂ρ₁.trans hρ₁)
  have hlog₁_neg : Real.log ρ₁ < 0 := Real.log_neg hρ₁_pos hρ₁
  have hα0 : 0 < α := div_pos_of_neg_of_neg hlog₁_neg hlog₂_neg
  have hα1 : α < 1 := (div_lt_one_of_neg hlog₂_neg).mpr (Real.log_lt_log hρ₂ hρ₂ρ₁)
  obtain ⟨hint1, heq1⟩ := corrCollisionFamily_eq_integral seed hash hmeas ρ₁
  obtain ⟨hint2, heq2⟩ := corrCollisionFamily_eq_integral seed hash hmeas ρ₂
  have hlin (A : ℝ) (hA : 0 < A) :
      corrCollisionFamily seed hash ρ₁ ≤
        α * A ^ (α - 1) * corrCollisionFamily seed hash ρ₂ + (1 - α) * A ^ α := by
    rw [heq1, heq2]
    have hmono := integral_mono hint1 ((hint2.const_mul (α * A ^ (α - 1))).add (integrable_const _))
      fun i => corrCollisionSingle_le_tangent hρ₂ hρ₂ρ₁ hρ₁ hA (hash i)
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hint2.const_mul _) (integrable_const _), integral_const_mul,
      integral_const] at hmono
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using hmono
  have hC₂_nn : 0 ≤ corrCollisionFamily seed hash ρ₂ := by
    refine Finset.expect_nonneg fun x _ => ?_
    have hq0 : 0 ≤ (1 - ρ₂) / 2 := by linarith
    have hq1 : (1 - ρ₂) / 2 ≤ 1 := by linarith
    simpa only [Cslib.BitString.bernoulliAverage_const] using
      Cslib.BitString.bernoulliAverage_mono hq0 hq1 (f := fun _ => 0)
        (fun P => Cslib.Probability.measureCollisionProb_nonneg _ _ _ _)
  rcases hC₂_nn.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hα0.ne']
    by_contra hgt
    push Not at hgt
    set C₁ := corrCollisionFamily seed hash ρ₁
    set A := (C₁ / 2) ^ α⁻¹
    have hA : 0 < A := Real.rpow_pos_of_pos (half_pos hgt) _
    have h1 := hlin A hA
    rw [← h0, mul_zero, zero_add] at h1
    have hAα : A ^ α = C₁ / 2 := by
      dsimp only [A]
      rw [← Real.rpow_mul (half_pos hgt).le, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
    rw [hAα] at h1
    nlinarith
  · have h := hlin (corrCollisionFamily seed hash ρ₂) hpos
    have hsimp : α * (corrCollisionFamily seed hash ρ₂) ^ (α - 1) *
        corrCollisionFamily seed hash ρ₂ + (1 - α) * (corrCollisionFamily seed hash ρ₂) ^ α =
        (corrCollisionFamily seed hash ρ₂) ^ α := by
      have hpow : (corrCollisionFamily seed hash ρ₂) ^ (α - 1) *
          corrCollisionFamily seed hash ρ₂ = (corrCollisionFamily seed hash ρ₂) ^ α := by
        rw [Real.rpow_sub hpos, Real.rpow_one, div_mul_cancel₀ _ hpos.ne']
      calc α * (corrCollisionFamily seed hash ρ₂) ^ (α - 1) * corrCollisionFamily seed hash ρ₂ +
            (1 - α) * (corrCollisionFamily seed hash ρ₂) ^ α
          = α * ((corrCollisionFamily seed hash ρ₂) ^ (α - 1) *
              corrCollisionFamily seed hash ρ₂) +
            (1 - α) * (corrCollisionFamily seed hash ρ₂) ^ α := by ring
        _ = α * (corrCollisionFamily seed hash ρ₂) ^ α +
              (1 - α) * (corrCollisionFamily seed hash ρ₂) ^ α := by rw [hpow]
        _ = (corrCollisionFamily seed hash ρ₂) ^ α := by ring
    linarith

/-- Elementary exponential upper bound `exp t ≤ 1 + t + t²` for `|t| ≤ 1`. -/
private lemma exp_le_one_add_add_sq {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  rcases le_total 0 t with h0 | h0
  · have hb := Real.exp_bound' h0 (abs_le.mp ht).2 (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    nlinarith
  · set u := -t
    have hu0 : 0 ≤ u := by linarith
    have h1 : Real.exp t = (Real.exp u)⁻¹ := by
      rw [← Real.exp_neg]; congr 1; dsimp only [u]; ring
    rw [h1]
    have h1u : 0 < 1 + u := by linarith
    have hexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hinv : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ h1u hexp
    have hpoly : (1 + u)⁻¹ ≤ 1 - u + u ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ h1u]
      nlinarith [pow_nonneg hu0 3]
    have heq : 1 - u + u ^ 2 = 1 + t + t ^ 2 := by dsimp only [u]; ring
    linarith

/-- Upper-tail Hoeffding/Chernoff bound for `Cslib.BitString.weight` under `bernoulliAverage q`. -/
private lemma bernoulliAverage_weight_gt_le {m : ℕ} {q η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    Cslib.BitString.bernoulliAverage q
      (fun P : Fin m → Bool => if (q + η) * m < (Cslib.BitString.weight P : ℝ) then 1 else 0) ≤
      Real.exp (-(η ^ 2 * m / 4)) := by
  set t := η / 2
  have ht0 : 0 < t := half_pos hη0
  have ht1 : |t| ≤ 1 := by rw [abs_of_pos ht0]; dsimp only [t]; linarith
  have hmarkov (P : Fin m → Bool) :
      (if (q + η) * m < (Cslib.BitString.weight P : ℝ) then (1 : ℝ) else 0) ≤
        Real.exp (-t * ((q + η) * m)) * Real.exp (t * (Cslib.BitString.weight P : ℝ)) := by
    split_ifs with h
    · rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    · positivity
  have hmgf : Cslib.BitString.bernoulliAverage q
      (fun P : Fin m → Bool => Real.exp (t * (Cslib.BitString.weight P : ℝ))) =
      ((1 - q) + q * Real.exp t) ^ m := by
    have hprod (P : Fin m → Bool) :
        Real.exp (t * (Cslib.BitString.weight P : ℝ)) =
          ∏ j : Fin m, Real.exp (t * ((P j).toNat : ℝ)) := by
      rw [Cslib.BitString.weight_eq_sum_toNat, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    rw [Cslib.BitString.bernoulliAverage_prod (g := fun _ b => Real.exp (t * (b.toNat : ℝ)))]
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      Real.exp_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hstep : (1 - q) + q * Real.exp t ≤ Real.exp (q * t + t ^ 2) := by
    have he := exp_le_one_add_add_sq ht1
    have h1 : (1 - q) + q * Real.exp t ≤ 1 + q * t + t ^ 2 := by
      nlinarith [sq_nonneg t]
    exact h1.trans (by linarith [Real.add_one_le_exp (q * t + t ^ 2)])
  calc Cslib.BitString.bernoulliAverage q
        (fun P : Fin m → Bool => if (q + η) * m < (Cslib.BitString.weight P : ℝ) then 1 else 0)
      ≤ Cslib.BitString.bernoulliAverage q
          (fun P : Fin m → Bool =>
            Real.exp (-t * ((q + η) * m)) * Real.exp (t * (Cslib.BitString.weight P : ℝ))) :=
        Cslib.BitString.bernoulliAverage_mono hq0 hq1 hmarkov
    _ = Real.exp (-t * ((q + η) * m)) * ((1 - q) + q * Real.exp t) ^ m := by
        rw [Cslib.BitString.bernoulliAverage_const_mul, hmgf]
    _ ≤ Real.exp (-t * ((q + η) * m)) * (Real.exp (q * t + t ^ 2)) ^ m := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hstep m) (Real.exp_pos _).le
        have := Real.exp_pos t
        nlinarith
    _ = Real.exp (-(η ^ 2 * m / 4)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; dsimp only [t]; ring

/-- Lower-tail Hoeffding/Chernoff bound for `Cslib.BitString.weight` under `bernoulliAverage q`. -/
private lemma bernoulliAverage_weight_lt_le {m : ℕ} {q η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    Cslib.BitString.bernoulliAverage q
      (fun P : Fin m → Bool => if (Cslib.BitString.weight P : ℝ) < (q - η) * m then 1 else 0) ≤
      Real.exp (-(η ^ 2 * m / 4)) := by
  set t := η / 2
  have ht0 : 0 < t := half_pos hη0
  have ht1 : |-t| ≤ 1 := by rw [abs_neg, abs_of_pos ht0]; dsimp only [t]; linarith
  have hmarkov (P : Fin m → Bool) :
      (if (Cslib.BitString.weight P : ℝ) < (q - η) * m then (1 : ℝ) else 0) ≤
        Real.exp (t * ((q - η) * m)) * Real.exp ((-t) * (Cslib.BitString.weight P : ℝ)) := by
    split_ifs with h
    · rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    · positivity
  have hmgf : Cslib.BitString.bernoulliAverage q
      (fun P : Fin m → Bool => Real.exp ((-t) * (Cslib.BitString.weight P : ℝ))) =
      ((1 - q) + q * Real.exp (-t)) ^ m := by
    have hprod (P : Fin m → Bool) :
        Real.exp ((-t) * (Cslib.BitString.weight P : ℝ)) =
          ∏ j : Fin m, Real.exp ((-t) * ((P j).toNat : ℝ)) := by
      rw [Cslib.BitString.weight_eq_sum_toNat, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    rw [Cslib.BitString.bernoulliAverage_prod (g := fun _ b => Real.exp ((-t) * (b.toNat : ℝ)))]
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      Real.exp_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hstep : (1 - q) + q * Real.exp (-t) ≤ Real.exp (-q * t + t ^ 2) := by
    have he := exp_le_one_add_add_sq ht1
    have h1 : (1 - q) + q * Real.exp (-t) ≤ 1 - q * t + t ^ 2 := by
      nlinarith [sq_nonneg t]
    exact h1.trans (by linarith [Real.add_one_le_exp (-q * t + t ^ 2)])
  calc Cslib.BitString.bernoulliAverage q
        (fun P : Fin m → Bool => if (Cslib.BitString.weight P : ℝ) < (q - η) * m then 1 else 0)
      ≤ Cslib.BitString.bernoulliAverage q
          (fun P : Fin m → Bool =>
            Real.exp (t * ((q - η) * m)) * Real.exp ((-t) * (Cslib.BitString.weight P : ℝ))) :=
        Cslib.BitString.bernoulliAverage_mono hq0 hq1 hmarkov
    _ = Real.exp (t * ((q - η) * m)) * ((1 - q) + q * Real.exp (-t)) ^ m := by
        rw [Cslib.BitString.bernoulliAverage_const_mul, hmgf]
    _ ≤ Real.exp (t * ((q - η) * m)) * (Real.exp (-q * t + t ^ 2)) ^ m := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hstep m) (Real.exp_pos _).le
        have := Real.exp_pos (-t)
        nlinarith
    _ = Real.exp (-(η ^ 2 * m / 4)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; dsimp only [t]; ring

/-- Quantitative core of O'Donnell–Wu–Zhou (2014) Theorem 5.2 assuming `p₂ ≤ 1 / 2`. -/
private theorem hamming_lsh_lower_bound_of_p2_le_half {ι Y : Type*} {m : ℕ} [MeasurableSpace ι]
    {seed : Measure ι} [IsProbabilityMeasure seed] {hash : ι → (Fin m → Bool) → Y}
    (hmeas : ∀ x y, MeasurableSet {i | hash i x = hash i y})
    {c δ γ θ p₁ p₂ : ℝ} (hc : 1 < c)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hp₂0 : 0 < p₂) (hp₂half : p₂ ≤ 1 / 2) (hp₂p₁ : p₂ < p₁)
    (hsens : Cslib.Probability.IsLocalitySensitive
      (Cslib.Probability.measureCollisionProb seed hash)
      (fun x y => (hammingDist x y : ℝ) ≤ (δ / c) * m)
      (fun x y => δ * m ≤ (hammingDist x y : ℝ)) p₁ p₂)
    (htail1 : Real.exp (-((γ * δ / c) ^ 2 * m / 4)) ≤ θ)
    (htail2 : Real.exp (-((γ * δ) ^ 2 * m / 4)) ≤ θ * p₂) :
    (1 / c) * (1 - 2 * γ - 3 * δ) - 6 * θ ≤ lshRho p₁ p₂ := by
  have hp₁0 : 0 < p₁ := hp₂0.trans hp₂p₁
  set q₁ := (1 - γ) * (δ / c)
  set q₂ := (1 + γ) * δ
  set η₁ := γ * δ / c
  set η₂ := γ * δ
  have hη₁0 : 0 < η₁ := by positivity
  have hη₁1 : η₁ ≤ 1 := by
    dsimp only [η₁]; rw [div_le_one (one_pos.trans hc)]; nlinarith
  have hη₂0 : 0 < η₂ := by positivity
  have hη₂1 : η₂ ≤ 1 := by dsimp only [η₂]; nlinarith
  have hq₁0 : 0 < q₁ := mul_pos (by linarith) (div_pos hδ0 (one_pos.trans hc))
  have hq₂_lt : q₂ < 1 / 2 := by dsimp only [q₂]; nlinarith
  have hq₁_lt_q₂ : q₁ < q₂ := by
    dsimp only [q₁, q₂]
    have h1 : δ / c < δ := div_lt_self hδ0 hc
    nlinarith
  set ρ₁ := 1 - 2 * q₁
  set ρ₂ := 1 - 2 * q₂
  have hρ₂ : 0 < ρ₂ := by dsimp only [ρ₂]; linarith
  have hρ₂ρ₁ : ρ₂ < ρ₁ := by dsimp only [ρ₁, ρ₂]; linarith
  have hρ₁ : ρ₁ < 1 := by dsimp only [ρ₁]; linarith
  set α := Real.log ρ₁ / Real.log ρ₂
  have hlog₂_neg : Real.log ρ₂ < 0 := Real.log_neg hρ₂ (hρ₂ρ₁.trans hρ₁)
  have hlog₁_neg : Real.log ρ₁ < 0 := Real.log_neg (hρ₂.trans hρ₂ρ₁) hρ₁
  have hα0 : 0 < α := div_pos_of_neg_of_neg hlog₁_neg hlog₂_neg
  have hα1 : α < 1 := (div_lt_one_of_neg hlog₂_neg).mpr (Real.log_lt_log hρ₂ hρ₂ρ₁)
  -- Lower bound on `α`
  have hα_ge : (1 / c) * (1 - 2 * γ - 3 * δ) ≤ α := by
    have h1 : 2 * q₁ ≤ -Real.log ρ₁ := by
      have := Real.log_le_sub_one_of_pos (hρ₂.trans hρ₂ρ₁)
      dsimp only [ρ₁] at this ⊢; linarith
    have h2 : -Real.log ρ₂ ≤ 2 * q₂ / (1 - 2 * q₂) := by
      have := Real.one_sub_inv_le_log_of_pos hρ₂
      have hne : 1 - 2 * q₂ ≠ 0 := hρ₂.ne'
      dsimp only [ρ₂] at this ⊢
      have hcalc : -(1 - (1 - 2 * q₂)⁻¹) = 2 * q₂ / (1 - 2 * q₂) := by field_simp; ring
      linarith
    have hα_lb : q₁ * (1 - 2 * q₂) / q₂ ≤ α := by
      have hneg_eq : α = (-Real.log ρ₁) / (-Real.log ρ₂) := by
        dsimp only [α]; rw [neg_div_neg_eq]
      rw [hneg_eq]
      have hden_pos : 0 < 2 * q₂ / (1 - 2 * q₂) := div_pos (by linarith) hρ₂
      calc q₁ * (1 - 2 * q₂) / q₂
          = (2 * q₁) / (2 * q₂ / (1 - 2 * q₂)) := by
            have : q₂ ≠ 0 := (hq₁0.trans hq₁_lt_q₂).ne'
            have : 1 - 2 * q₂ ≠ 0 := hρ₂.ne'
            field_simp
        _ ≤ (-Real.log ρ₁) / (-Real.log ρ₂) := by
            refine (div_le_div_of_nonneg_right h1 hden_pos.le).trans
              (div_le_div_of_nonneg_left (by linarith) (neg_pos.mpr hlog₂_neg) h2)
    have hratio : (1 / c) * (1 - 2 * γ - 3 * δ) ≤ q₁ * (1 - 2 * q₂) / q₂ := by
      have hq₂ne : q₂ ≠ 0 := (hq₁0.trans hq₁_lt_q₂).ne'
      have hc0 : 0 < c := one_pos.trans hc
      have heq : q₁ * (1 - 2 * q₂) / q₂ =
          (1 / c) * ((1 - γ) / (1 + γ) * (1 - 2 * (1 + γ) * δ)) := by
        dsimp only [q₁, q₂]; field_simp [hδ0.ne', hc0.ne']
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hfrac : 1 - 2 * γ ≤ (1 - γ) / (1 + γ) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg γ]
      have hsec : 1 - 3 * δ ≤ 1 - 2 * (1 + γ) * δ := by nlinarith
      nlinarith
    exact hratio.trans hα_lb
  -- Lower bound `C_{ρ₁} ≥ (1 - θ) * p₁`
  have hC1_ge : (1 - θ) * p₁ ≤ corrCollisionFamily seed hash ρ₁ := by
    have hq1_eq : (1 - ρ₁) / 2 = q₁ := by dsimp only [ρ₁]; ring
    have hq1_sum : q₁ + η₁ = δ / c := by dsimp only [q₁, η₁]; ring
    have hinner (x : Fin m → Bool) :
        (1 - θ) * p₁ ≤ Cslib.BitString.bernoulliAverage q₁
          (fun P => Cslib.Probability.measureCollisionProb seed hash x (x + P)) := by
      have hpt (P : Fin m → Bool) :
          p₁ * (1 - if (q₁ + η₁) * m < (Cslib.BitString.weight P : ℝ) then 1 else 0) ≤
            Cslib.Probability.measureCollisionProb seed hash x (x + P) := by
        split_ifs with h
        · simp [Cslib.Probability.measureCollisionProb_nonneg]
        · push Not at h
          rw [sub_zero, mul_one]
          refine hsens.le_of_near x (x + P) ?_
          have hhd : hammingDist x (x + P) = Cslib.BitString.weight P := by
            rw [Cslib.BitString.hammingDist_eq_weight_add]
            have : x + (x + P) = P := funext fun i => by
              change x i + (x i + P i) = P i; cases x i <;> cases P i <;> rfl
            rw [this]
          rw [hhd, ← hq1_sum]
          exact h
      have hmono := Cslib.BitString.bernoulliAverage_mono hq₁0.le
        ((hq₁_lt_q₂.trans hq₂_lt).le.trans (by norm_num)) hpt
      rw [Cslib.BitString.bernoulliAverage_const_mul, Cslib.BitString.bernoulliAverage_sub,
        Cslib.BitString.bernoulliAverage_const] at hmono
      have htb := bernoulliAverage_weight_gt_le (m := m) hq₁0.le
        (hq₁_lt_q₂.trans hq₂_lt |>.le.trans (by norm_num)) hη₁0 hη₁1
      have htb' : Cslib.BitString.bernoulliAverage q₁
          (fun P : Fin m → Bool =>
            if (q₁ + η₁) * m < (Cslib.BitString.weight P : ℝ) then 1 else 0) ≤ θ :=
        htb.trans htail1
      nlinarith
    rw [corrCollisionFamily, hq1_eq]
    have hconst : (1 - θ) * p₁ = 𝔼 _x : Fin m → Bool, ((1 - θ) * p₁) :=
      (Finset.expect_const Finset.univ_nonempty _).symm
    exact hconst.trans_le (Finset.expect_le_expect fun x _ => hinner x)
  -- Upper bound `C_{ρ₂} ≤ (1 + θ) * p₂`
  have hC2_le : corrCollisionFamily seed hash ρ₂ ≤ (1 + θ) * p₂ := by
    have hq2_eq : (1 - ρ₂) / 2 = q₂ := by dsimp only [ρ₂]; ring
    have hq2_sub : q₂ - η₂ = δ := by dsimp only [q₂, η₂]; ring
    have hinner (x : Fin m → Bool) :
        Cslib.BitString.bernoulliAverage q₂
          (fun P => Cslib.Probability.measureCollisionProb seed hash x (x + P)) ≤ (1 + θ) * p₂ := by
      have hpt (P : Fin m → Bool) :
          Cslib.Probability.measureCollisionProb seed hash x (x + P) ≤
            p₂ + if (Cslib.BitString.weight P : ℝ) < (q₂ - η₂) * m then 1 else 0 := by
        split_ifs with h
        · linarith [Cslib.Probability.measureCollisionProb_le_one seed hash x (x + P)]
        · push Not at h
          rw [add_zero]
          refine hsens.le_of_far x (x + P) ?_
          have hhd : hammingDist x (x + P) = Cslib.BitString.weight P := by
            rw [Cslib.BitString.hammingDist_eq_weight_add]
            have : x + (x + P) = P := funext fun i => by
              change x i + (x i + P i) = P i; cases x i <;> cases P i <;> rfl
            rw [this]
          rw [hhd, ← hq2_sub]
          exact h
      have hmono := Cslib.BitString.bernoulliAverage_mono (hq₁0.trans hq₁_lt_q₂).le
        (hq₂_lt.le.trans (by norm_num)) hpt
      rw [Cslib.BitString.bernoulliAverage_add, Cslib.BitString.bernoulliAverage_const] at hmono
      have htb := bernoulliAverage_weight_lt_le (m := m) (hq₁0.trans hq₁_lt_q₂).le
        (hq₂_lt.le.trans (by norm_num)) hη₂0 hη₂1
      have htb' := htb.trans htail2
      linarith
    rw [corrCollisionFamily, hq2_eq]
    have hconst : (1 + θ) * p₂ = 𝔼 _x : Fin m → Bool, ((1 + θ) * p₂) :=
      (Finset.expect_const Finset.univ_nonempty _).symm
    exact (Finset.expect_le_expect fun x _ => hinner x).trans_eq hconst.symm
  -- Combine via `C_{ρ₁} ≤ C_{ρ₂} ^ α`
  have hmain := corrCollisionFamily_le_rpow seed hash hmeas hρ₂ hρ₂ρ₁ hρ₁
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have hC1_pos : 0 < corrCollisionFamily seed hash ρ₁ :=
    lt_of_lt_of_le (mul_pos h1mθ_pos hp₁0) hC1_ge
  have hC2_pos : 0 < corrCollisionFamily seed hash ρ₂ := by
    by_contra hle
    push Not at hle
    have hC2_nn : 0 ≤ corrCollisionFamily seed hash ρ₂ := by
      refine Finset.expect_nonneg fun x _ => ?_
      simpa only [Cslib.BitString.bernoulliAverage_const] using
        Cslib.BitString.bernoulliAverage_mono (by linarith : 0 ≤ (1 - ρ₂) / 2)
          (by linarith : (1 - ρ₂) / 2 ≤ 1) (f := fun _ => 0)
          (fun P => Cslib.Probability.measureCollisionProb_nonneg _ _ _ _)
    have h0 : corrCollisionFamily seed hash ρ₂ = 0 := le_antisymm hle hC2_nn
    rw [h0, Real.zero_rpow hα0.ne'] at hmain
    linarith
  have hlog_ineq : Real.log ((1 - θ) * p₁) ≤ α * Real.log ((1 + θ) * p₂) := by
    calc Real.log ((1 - θ) * p₁)
        ≤ Real.log (corrCollisionFamily seed hash ρ₁) :=
          Real.log_le_log (mul_pos h1mθ_pos hp₁0) hC1_ge
      _ ≤ Real.log ((corrCollisionFamily seed hash ρ₂) ^ α) :=
          Real.log_le_log hC1_pos hmain
      _ = α * Real.log (corrCollisionFamily seed hash ρ₂) := Real.log_rpow hC2_pos α
      _ ≤ α * Real.log ((1 + θ) * p₂) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hC2_pos hC2_le) hα0.le
  rw [Real.log_mul h1mθ_pos.ne' hp₁0.ne', Real.log_mul (by linarith) hp₂0.ne'] at hlog_ineq
  have hlog_1mθ : -Real.log (1 - θ) ≤ 2 * θ := by
    have := Real.one_sub_inv_le_log_of_pos h1mθ_pos
    have hcalc : -(1 - (1 - θ)⁻¹) = θ / (1 - θ) := by field_simp [h1mθ_pos.ne']; ring
    have hdiv : θ / (1 - θ) ≤ 2 * θ := by rw [div_le_iff₀ h1mθ_pos]; nlinarith
    linarith
  have hlog_1pθ : Real.log (1 + θ) ≤ θ := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + θ by linarith)]
  have hneg_log_p2_ge : (1 / 2 : ℝ) < -Real.log p₂ := by
    have h1 : Real.log p₂ ≤ Real.log (1 / 2) := Real.log_le_log hp₂0 hp₂half
    rw [one_div, Real.log_inv] at h1
    linarith [Real.log_two_gt_d9]
  have hneg_log_p2_pos : 0 < -Real.log p₂ := by linarith
  have hrho_eq : lshRho p₁ p₂ = (-Real.log p₁) / (-Real.log p₂) := by
    change Cslib.DataStructure.NearNeighbor.rho p₁ p₂ = _
    simp only [Cslib.DataStructure.NearNeighbor.rho, one_div, Real.log_inv]
  have hnum : α * (-Real.log p₂) - (α + 2) * θ ≤ -Real.log p₁ := by
    have hmul : α * Real.log (1 + θ) ≤ α * θ := mul_le_mul_of_nonneg_left hlog_1pθ hα0.le
    linarith
  have hdiv : α - (α + 2) * θ / (-Real.log p₂) ≤ lshRho p₁ p₂ := by
    rw [hrho_eq, le_div_iff₀ hneg_log_p2_pos, sub_mul, div_mul_cancel₀ _ hneg_log_p2_pos.ne']
    exact hnum
  have herr : (α + 2) * θ / (-Real.log p₂) ≤ 6 * θ := by
    rw [div_le_iff₀ hneg_log_p2_pos]
    have h1 : (α + 2) * θ ≤ 3 * θ := mul_le_mul_of_nonneg_right (by linarith) hθ0.le
    have h2 : 3 * θ ≤ 6 * θ * (-Real.log p₂) := by
      have hm := mul_le_mul_of_nonneg_left hneg_log_p2_ge.le (show 0 ≤ 6 * θ by linarith)
      linarith
    exact h1.trans h2
  linarith

/-- Full quantitative core of O'Donnell–Wu–Zhou (2014) Theorem 5.2 for arbitrary `0 < p₂ < p₁ < 1`
(reducing `p₂ > 1 / 2` to `p₂' ∈ (1 / 4, 1 / 2]` via `IsLocalitySensitive.measureAnd`). -/
private theorem hamming_lsh_lower_bound_core {ι Y : Type*} {m : ℕ} [MeasurableSpace ι]
    {seed : Measure ι} [IsProbabilityMeasure seed] {hash : ι → (Fin m → Bool) → Y}
    (hmeas : ∀ x y, MeasurableSet {i | hash i x = hash i y})
    {c δ γ θ p₁ p₂ : ℝ} (hc : 1 < c)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hp₂0 : 0 < p₂) (hp₂p₁ : p₂ < p₁) (hp₁1 : p₁ < 1)
    (hsens : Cslib.Probability.IsLocalitySensitive
      (Cslib.Probability.measureCollisionProb seed hash)
      (fun x y => (hammingDist x y : ℝ) ≤ (δ / c) * m)
      (fun x y => δ * m ≤ (hammingDist x y : ℝ)) p₁ p₂)
    (htail1 : Real.exp (-((γ * δ / c) ^ 2 * m / 4)) ≤ θ)
    (htail2 : Real.exp (-((γ * δ) ^ 2 * m / 8)) ≤ θ)
    (hp2_lb : Real.exp (-((γ * δ) ^ 2 * m / 8)) ≤ min p₂ (1 / 4)) :
    (1 / c) * (1 - 2 * γ - 3 * δ) - 6 * θ ≤ lshRho p₁ p₂ := by
  have hp₁0 : 0 < p₁ := hp₂0.trans hp₂p₁
  have hp₂1 : p₂ < 1 := hp₂p₁.trans hp₁1
  have htail_sq (q : ℝ) (hq : Real.exp (-((γ * δ) ^ 2 * m / 8)) ≤ q) :
      Real.exp (-((γ * δ) ^ 2 * m / 4)) ≤ θ * q := by
    have hsplit : Real.exp (-((γ * δ) ^ 2 * m / 4)) =
        Real.exp (-((γ * δ) ^ 2 * m / 8)) * Real.exp (-((γ * δ) ^ 2 * m / 8)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    exact mul_le_mul htail2 hq (Real.exp_pos _).le hθ0.le
  by_cases hp2_le : p₂ ≤ 1 / 2
  · exact hamming_lsh_lower_bound_of_p2_le_half hmeas hc hδ0 hδ1 hγ0 hγ1 hθ0 hθ1 hp₂0 hp2_le
      hp₂p₁ hsens htail1 (htail_sq p₂ (hp2_lb.trans (min_le_left _ _)))
  · push Not at hp2_le
    -- Amplify `k = ⌈log 2 / log (1 / p₂)⌉₊` times via `IsLocalitySensitive.measureAnd`
    have hlog_pos : 0 < Real.log (1 / p₂) := by
      rw [one_div, Real.log_inv, neg_pos]; exact Real.log_neg hp₂0 hp₂1
    set k : ℕ := ⌈Real.log 2 / Real.log (1 / p₂)⌉₊
    have hk_ge_real : Real.log 2 / Real.log (1 / p₂) ≤ k := Nat.le_ceil _
    have hk_pos : 0 < k := by
      have hpos : 0 < Real.log 2 / Real.log (1 / p₂) :=
        div_pos (Real.log_pos one_lt_two) hlog_pos
      exact_mod_cast lt_of_lt_of_le hpos hk_ge_real
    have hk_lt : ((k - 1 : ℕ) : ℝ) < Real.log 2 / Real.log (1 / p₂) := by
      have h := Nat.ceil_lt_add_one (div_pos (Real.log_pos one_lt_two) hlog_pos).le
      have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk_pos, Nat.cast_one]
      linarith
    have hp2k_le : p₂ ^ k ≤ 1 / 2 := by
      rw [← Real.log_le_log_iff (pow_pos hp₂0 k) (by norm_num), Real.log_pow, one_div,
        Real.log_inv]
      rw [div_le_iff₀ hlog_pos, one_div, Real.log_inv] at hk_ge_real
      linarith
    have hp2k_gt : 1 / 4 < p₂ ^ k := by
      have hprev : 1 / 2 < p₂ ^ (k - 1) := by
        rw [← Real.log_lt_log_iff (by norm_num) (pow_pos hp₂0 _), Real.log_pow, one_div,
          Real.log_inv]
        rw [lt_div_iff₀ hlog_pos, one_div, Real.log_inv] at hk_lt
        linarith
      have hmul : p₂ ^ k = p₂ * p₂ ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
      rw [hmul]; nlinarith
    have hrho_eq : lshRho (p₁ ^ k) (p₂ ^ k) = lshRho p₁ p₂ := by
      change Cslib.DataStructure.NearNeighbor.rho (p₁ ^ k) (p₂ ^ k) =
        Cslib.DataStructure.NearNeighbor.rho p₁ p₂
      simp only [Cslib.DataStructure.NearNeighbor.rho, one_div, Real.log_inv, Real.log_pow]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      field_simp
    have hsens_k := hsens.measureAnd hp₁0.le k
    have hmeas_k : ∀ x y, MeasurableSet
        {s : Fin k → ι | Cslib.Probability.andHash hash k s x =
          Cslib.Probability.andHash hash k s y} := fun x y =>
      Cslib.Probability.measurableSet_andHash_eq hash k (hmeas x y)
    have h := hamming_lsh_lower_bound_of_p2_le_half hmeas_k hc hδ0 hδ1 hγ0 hγ1 hθ0 hθ1
      (pow_pos hp₂0 k) hp2k_le
      (pow_lt_pow_left₀ hp₂p₁ hp₂0.le hk_pos.ne') hsens_k htail1
      (htail_sq (p₂ ^ k) (hp2_lb.trans (min_le_right _ _) |>.trans hp2k_gt.le))
    rwa [hrho_eq] at h

/-- **O'Donnell–Wu–Zhou (2014) Theorem 5.2 (`main.tex:691`)** (proved unconditionally from scratch):
For any `c > 1` and tolerance `η > 0`, there exist `δ ∈ (0, 1 / 4]`, `K > 0`, and `M₀ : ℕ` such
that for every `m ≥ M₀` and every `(δ / c * m, δ * m, p₁, p₂)`-sensitive LSH family on `{0, 1}^m`
with `exp (-K * m) ≤ p₂ < p₁ < 1`, we have `lshRho p₁ p₂ ≥ 1 / c - η`. -/
theorem hamming_lsh_lower_bound {c η : ℝ} (hc : 1 < c) (hη : 0 < η) :
    ∃ (δ K : ℝ) (M₀ : ℕ), 0 < δ ∧ δ ≤ 1 / 4 ∧ 0 < K ∧
      ∀ {ι Y : Type*} [MeasurableSpace ι] {m : ℕ}, M₀ ≤ m →
        ∀ {seed : Measure ι} [IsProbabilityMeasure seed] {hash : ι → (Fin m → Bool) → Y},
          (∀ x y, MeasurableSet {i | hash i x = hash i y}) →
          ∀ {p₁ p₂ : ℝ}, Real.exp (-K * m) ≤ p₂ → p₂ < p₁ → p₁ < 1 →
            Cslib.Probability.IsLocalitySensitive
              (Cslib.Probability.measureCollisionProb seed hash)
              (fun x y => (hammingDist x y : ℝ) ≤ (δ / c) * m)
              (fun x y => δ * m ≤ (hammingDist x y : ℝ)) p₁ p₂ →
            1 / c - η ≤ lshRho p₁ p₂ := by
  set s := min (1 / 4 : ℝ) (η / 12)
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 / 4 := min_le_left _ _
  have hs_η : s ≤ η / 12 := min_le_right _ _
  set K := (s ^ 2) ^ 2 / 8
  have hK0 : 0 < K := by positivity
  set K₁ := (s ^ 2 / c) ^ 2 / 4
  have hK₁0 : 0 < K₁ := by positivity
  set θ := min (1 / 2 : ℝ) (η / 12)
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_η : θ ≤ η / 12 := min_le_right _ _
  set B := max (max (Real.log θ⁻¹ / K₁) (Real.log θ⁻¹ / K)) (Real.log 4 / K)
  set M₀ : ℕ := ⌈max B 0⌉₊ + 1
  refine ⟨s, K, M₀, hs0, hs1, hK0, fun {ι Y _ m} hm {seed _ hash} hmeas {p₁ p₂} hp₂_lb hp₂p₁ hp₁1
    hsens => ?_⟩
  have hm_ge : B ≤ (m : ℝ) := by
    have h1 : B ≤ max B 0 := le_max_left _ _
    have h2 : max B 0 ≤ (⌈max B 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (M₀ : ℝ) ≤ m := Nat.cast_le.mpr hm
    have h4 : (⌈max B 0⌉₊ : ℝ) ≤ M₀ := by simp [M₀]
    linarith
  have hm1 : Real.log θ⁻¹ / K₁ ≤ m := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hm_ge
  have hm2 : Real.log θ⁻¹ / K ≤ m := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hm_ge
  have hm3 : Real.log 4 / K ≤ m := (le_max_right _ _).trans hm_ge
  have htail1 : Real.exp (-((s * s / c) ^ 2 * m / 4)) ≤ θ := by
    rw [show -((s * s / c) ^ 2 * m / 4) = -(K₁ * m) by dsimp only [K₁]; ring]
    rw [Real.exp_neg, ← inv_inv θ]
    refine inv_anti₀ (inv_pos.mpr hθ0) ?_
    rw [← Real.log_le_iff_le_exp (inv_pos.mpr hθ0)]
    rwa [div_le_iff₀ hK₁0, mul_comm] at hm1
  have htail2 : Real.exp (-((s * s) ^ 2 * m / 8)) ≤ θ := by
    rw [show -((s * s) ^ 2 * m / 8) = -(K * m) by dsimp only [K]; ring]
    rw [Real.exp_neg, ← inv_inv θ]
    refine inv_anti₀ (inv_pos.mpr hθ0) ?_
    rw [← Real.log_le_iff_le_exp (inv_pos.mpr hθ0)]
    rwa [div_le_iff₀ hK0, mul_comm] at hm2
  have htail4 : Real.exp (-((s * s) ^ 2 * m / 8)) ≤ 1 / 4 := by
    rw [show -((s * s) ^ 2 * m / 8) = -(K * m) by dsimp only [K]; ring]
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    rw [← Real.log_le_iff_le_exp (by norm_num)]
    rwa [div_le_iff₀ hK0, mul_comm] at hm3
  have hp2_lb' : Real.exp (-((s * s) ^ 2 * m / 8)) ≤ min p₂ (1 / 4) := by
    refine le_min ?_ htail4
    rwa [show -((s * s) ^ 2 * m / 8) = -K * m by dsimp only [K]; ring]
  have hp₂0 : 0 < p₂ := lt_of_lt_of_le (Real.exp_pos _) hp₂_lb
  have hcore := hamming_lsh_lower_bound_core hmeas hc hs0 hs1 hs0 hs1 hθ0 hθ1 hp₂0 hp₂p₁ hp₁1 hsens
    htail1 htail2 hp2_lb'
  have h1c_le : 1 / c ≤ 1 := (div_le_one (one_pos.trans hc)).mpr hc.le
  have hfin : 1 / c - η ≤ (1 / c) * (1 - 2 * s - 3 * s) - 6 * θ := by nlinarith
  exact hfin.trans hcore

/-! ### Theorem `thm:lsh-lb` (`main.tex:397`): Repaired Hyperbolic Lower Bounds -/

/-- **Theorem `thm:lsh-lb` (`main.tex:397`, repaired with non-tiny-`p₂`, fixed-`η` form)**:
For any `c > 1` and tolerance `η > 0`, there exist `K > 0`, `D₀ ≥ 2`, and `τ : ℕ → ℝ` with
`0 < τ d < 1` for all `d ≥ D₀` such that any `(τ d * d, c * τ d * d, p₁, p₂)`-sensitive LSH family
on `HyperbolicHalfSpace (d - 1)` (`ℍ^d`) with `exp (-K * d) ≤ p₂ < p₁ < 1` satisfies
`lshRho p₁ p₂ ≥ 1 / c² - η`. -/
theorem lsh_lower_bound_hyperbolic {c η : ℝ} (hc : 1 < c) (hη : 0 < η) :
    ∃ (K : ℝ) (D₀ : ℕ) (τ : ℕ → ℝ), 0 < K ∧ 2 ≤ D₀ ∧
      (∀ d, D₀ ≤ d → 0 < τ d ∧ τ d < 1) ∧
      ∀ {ι Y : Type*} [MeasurableSpace ι] {d : ℕ}, D₀ ≤ d →
        ∀ {seed : Measure ι} {hash : ι → HyperbolicHalfSpace (d - 1) → Y} {p₁ p₂ : ℝ},
          IsMetricLSH seed hash (τ d * d) c p₁ p₂ →
          Real.exp (-K * d) ≤ p₂ →
          1 / c ^ 2 - η ≤ lshRho p₁ p₂ := by
  have hc0 : 0 < c := one_pos.trans hc
  -- Pick `ε ∈ (0, 1]` so `c_ham = c² / (1 - ε / 12)² > 1` and `1 / c_ham ≥ 1 / c² - η / 2`
  set ε := min (1 : ℝ) (3 * η * c ^ 2)
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have h1m_pos : 0 < 1 - ε / 12 := by linarith
  have h1m_le1 : 1 - ε / 12 ≤ 1 := by linarith
  set c_ham := c ^ 2 / (1 - ε / 12) ^ 2
  have hc_ham : 1 < c_ham := by
    dsimp only [c_ham]
    rw [one_lt_div (pow_pos h1m_pos 2)]
    have h1 : (1 - ε / 12) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hinv_diff : 1 / c ^ 2 - η / 2 ≤ 1 / c_ham := by
    have heq : 1 / c_ham = (1 - ε / 12) ^ 2 / c ^ 2 := by
      dsimp only [c_ham]; field_simp
    rw [heq]
    have hε_le : ε ≤ 3 * η * c ^ 2 := min_le_right _ _
    have h1 : 1 - ε / 6 ≤ (1 - ε / 12) ^ 2 := by nlinarith [sq_nonneg ε]
    have h2 : (1 - ε / 6) / c ^ 2 ≤ (1 - ε / 12) ^ 2 / c ^ 2 :=
      div_le_div_of_nonneg_right h1 (sq_nonneg c)
    have h3 : 1 / c ^ 2 - η / 2 ≤ (1 - ε / 6) / c ^ 2 := by
      rw [sub_div]
      linarith [div_le_div_of_nonneg_right hε_le (show (0 : ℝ) ≤ 6 * c ^ 2 by positivity),
        show 3 * η * c ^ 2 / (6 * c ^ 2) = η / 2 by field_simp; ring,
        show ε / 6 / c ^ 2 = ε / (6 * c ^ 2) by ring]
    exact h3.trans h2
  obtain ⟨δ, K_ham, M₀, hδ0, hδ1, hK_ham0, hham⟩ := hamming_lsh_lower_bound hc_ham (half_pos hη)
  set D₀ : ℕ := max (M₀ + 1) 2
  have hD₀2 : 2 ≤ D₀ := le_max_right _ _
  set K : ℝ := K_ham / 2
  have hK0 : 0 < K := half_pos hK_ham0
  set τ : ℕ → ℝ := fun d => √(2 * ε * (δ / c_ham)) / (d : ℝ)
  refine ⟨K, D₀, τ, hK0, hD₀2, ?_, ?_⟩
  · intro d hd
    have hd2 : (2 : ℝ) ≤ d := Nat.cast_le.mpr (hD₀2.trans hd)
    have hnum_pos : 0 < √(2 * ε * (δ / c_ham)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hnum_lt : √(2 * ε * (δ / c_ham)) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have hdc : δ / c_ham < 1 / 4 := (div_lt_self hδ0 hc_ham).trans_le hδ1
      nlinarith
    exact ⟨div_pos hnum_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · intro ι Y _ d hd seed hash p₁ p₂ hlsh hp₂_lb
    have := hlsh.isProb
    let m := d - 1
    have hm_ge : M₀ ≤ m := by have : M₀ + 1 ≤ d := (le_max_left _ _).trans hd; omega
    have hm_pos : 0 < m := by have : 2 ≤ d := hD₀2.trans hd; omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hm_real : (m : ℝ) = (d : ℝ) - 1 := by
      dsimp only [m]; rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    have hKm_le : -K_ham * (m : ℝ) ≤ -K * (d : ℝ) := by
      have hd2 : (2 : ℝ) ≤ d := Nat.cast_le.mpr (hD₀2.trans hd)
      dsimp only [K]; rw [hm_real]; nlinarith
    have hp₂_ham : Real.exp (-K_ham * (m : ℝ)) ≤ p₂ :=
      (Real.exp_le_exp.mpr hKm_le).trans hp₂_lb
    -- Embed `{0, 1}^m` into `HyperbolicHalfSpace m` at height `z = √(m / (2 ε))`
    set z : ℝ := √((m : ℝ) / (2 * ε))
    have hz : 0 < z := Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hm_pos) (by positivity))
    set hashH : ι → (Fin m → Bool) → Y := fun i x => hash i (embedHamming m z hz x)
    have hmeasH : ∀ x y, MeasurableSet {i | hashH i x = hashH i y} := fun x y =>
      hlsh.measurable_collision (embedHamming m z hz x) (embedHamming m z hz y)
    have htau_d : τ d * (d : ℝ) = √(2 * ε * (δ / c_ham)) := by
      dsimp only [τ]; exact div_mul_cancel₀ _ hd_pos.ne'
    have hrh_z : (τ d * (d : ℝ)) * z = √((δ / c_ham) * (m : ℝ)) := by
      rw [htau_d]
      dsimp only [z]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hε0.ne']
    have hRh_z : (c * (τ d * (d : ℝ))) * z = √(δ * (m : ℝ)) * (1 - ε / 12) := by
      rw [mul_assoc, hrh_z]
      have hsqrt_c : c * √((δ / c_ham) * (m : ℝ)) = √(δ * (m : ℝ)) * (1 - ε / 12) := by
        have h1 : (δ / c_ham) * (m : ℝ) = (δ * (m : ℝ)) * ((1 - ε / 12) / c) ^ 2 := by
          dsimp only [c_ham]; field_simp [hc0.ne', h1m_pos.ne']
        rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (div_nonneg h1m_pos.le hc0.le)]
        field_simp [hc0.ne']
      exact hsqrt_c
    have hsensH : Cslib.Probability.IsLocalitySensitive
        (Cslib.Probability.measureCollisionProb seed hashH)
        (fun x y => (hammingDist x y : ℝ) ≤ (δ / c_ham) * m)
        (fun x y => δ * m ≤ (hammingDist x y : ℝ)) p₁ p₂ := by
      refine ⟨fun x y hnear => ?_, fun x y hfar => ?_⟩
      · refine hlsh.sensitive.le_of_near (embedHamming m z hz x) (embedHamming m z hz y) ?_
        have hbd := (embedHamming_dist_bounds hz hε0 hε1 le_rfl x y).2
        have hsq : √(hammingDist x y : ℝ) ≤ (τ d * d) * z := by
          rw [hrh_z]; exact Real.sqrt_le_sqrt hnear
        exact le_of_mul_le_mul_right (hbd.trans hsq) hz
      · refine hlsh.sensitive.le_of_far (embedHamming m z hz x) (embedHamming m z hz y) ?_
        have hbd := (embedHamming_dist_bounds hz hε0 hε1 le_rfl x y).1
        have hsq : (c * (τ d * d)) * z ≤ √(hammingDist x y : ℝ) * (1 - ε / 12) := by
          rw [hRh_z]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hfar) h1m_pos.le
        exact le_of_mul_le_mul_right (hsq.trans hbd) hz
    have hres := hham hm_ge hmeasH hp₂_ham hlsh.p₂_lt_p₁ hlsh.p₁_lt_one hsensH
    linarith

/-- **Theorem `thm:lsh-lb` (`main.tex:397`, uniform `o_d(1)` sequence form)**:
For any `c > 1`, there exist an explicit scale sequence `τ : ℕ → ℝ` with `0 < τ d < 1` (for
`d ≥ 2`) and an explicit error sequence `e : ℕ → ℝ` tending to `0` (`Tendsto e atTop (nhds 0)`)
such that for EVERY `d ≥ 2` and every `(τ d * d, c * τ d * d, p₁, p₂)`-sensitive LSH family on
`HyperbolicHalfSpace (d - 1)` (`ℍ^d`) satisfying the sub-exponential non-tiny-`p₂` condition
`exp (-d ^ (1 / 3)) ≤ p₂`, we have `lshRho p₁ p₂ ≥ 1 / c² - e d`. -/
theorem lsh_lower_bound_hyperbolic_tendsto {c : ℝ} (hc : 1 < c) :
    ∃ (τ e : ℕ → ℝ), (∀ d, 2 ≤ d → 0 < τ d ∧ τ d < 1) ∧
      Tendsto e atTop (nhds 0) ∧
      ∀ {ι Y : Type*} [MeasurableSpace ι] {d : ℕ}, 2 ≤ d →
        ∀ {seed : Measure ι} {hash : ι → HyperbolicHalfSpace (d - 1) → Y} {p₁ p₂ : ℝ},
          IsMetricLSH seed hash (τ d * d) c p₁ p₂ →
          Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ))) ≤ p₂ →
          1 / c ^ 2 - e d ≤ lshRho p₁ p₂ := by
  have hc0 : 0 < c := one_pos.trans hc
  -- Slowly vanishing parameter `s d = min (1 / 8) ((d : ℝ) ^ (-(1 / 24)))`
  -- Then `(s d)^4 * (d - 1) = (d - 1) * d ^ (-1/6) ≫ d ^ (1/3)` and `1 - 5 * s d ≥ 3 / 8 > 0`!
  set s : ℕ → ℝ := fun d => min (1 / 8 : ℝ) ((d : ℝ) ^ (-(1 / 24 : ℝ)))
  have hs0 (d : ℕ) (hd : 2 ≤ d) : 0 < s d := by
    dsimp only [s]
    exact lt_min (by norm_num) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
  have hs1 (d : ℕ) : s d ≤ 1 / 8 := min_le_left _ _
  -- Embedding distortion `ε d = s d ∈ (0, 1/8]`; `c_ham d = c² / (1 - s d / 12)²`
  set c_ham : ℕ → ℝ := fun d => c ^ 2 / (1 - s d / 12) ^ 2
  have hc_ham_gt (d : ℕ) (hd : 2 ≤ d) : 1 < c_ham d := by
    have h1m : 0 < 1 - s d / 12 := by linarith [hs1 d]
    have h1m1 : 1 - s d / 12 ≤ 1 := by linarith [hs0 d hd]
    dsimp only [c_ham]
    rw [one_lt_div (pow_pos h1m 2)]
    have : (1 - s d / 12) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  set τ : ℕ → ℝ := fun d => √(2 * s d * (s d / c_ham d)) / (d : ℝ)
  set θ : ℕ → ℝ := fun d => min (1 / 2 : ℝ) (Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ))))
  -- Good dimension threshold where all exponential tail bounds beat `θ d` and `1 / 4`
  set D_good : ℕ := ⌈(131072 * c ^ 4 + 131072 : ℝ) ^ (2 : ℕ)⌉₊ + 100
  set e : ℕ → ℝ := fun d =>
    if d < D_good then 1 / c ^ 2
    else (1 / c ^ 2) * (s d / 6 + 5 * s d) + 6 * θ d
  have hs_tendsto : Tendsto s atTop (nhds 0) := by
    have hrpow : Tendsto (fun d : ℕ => (d : ℝ) ^ (-(1 / 24 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 24)).comp tendsto_natCast_atTop_atTop
    have hmin := (tendsto_const_nhds (x := (1 / 8 : ℝ))).min hrpow
    simpa only [min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 8)] using hmin
  have hθ_tendsto : Tendsto θ atTop (nhds 0) := by
    have h1 : Tendsto (fun d : ℕ => (d : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun d : ℕ => Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ)))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    have hmin := (tendsto_const_nhds (x := (1 / 2 : ℝ))).min h2
    simpa only [min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hmin
  have he_tendsto : Tendsto e atTop (nhds 0) := by
    have hlim : Tendsto (fun d : ℕ => (1 / c ^ 2) * (s d / 6 + 5 * s d) + 6 * θ d)
        atTop (nhds 0) := by
      have h := ((tendsto_const_nhds (x := 1 / c ^ 2)).mul
        ((hs_tendsto.div_const 6).add ((tendsto_const_nhds (x := (5 : ℝ))).mul hs_tendsto))).add
        ((tendsto_const_nhds (x := (6 : ℝ))).mul hθ_tendsto)
      simpa using h
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨D_good, fun d hd => ?_⟩)
    simp [e, not_lt.mpr hd]
  refine ⟨τ, e, ?_, he_tendsto, ?_⟩
  · intro d hd
    have hd2 : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    have hnum_pos : 0 < √(2 * s d * (s d / c_ham d)) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (hs0 d hd))
        (div_pos (hs0 d hd) (one_pos.trans (hc_ham_gt d hd))))
    have hnum_lt : √(2 * s d * (s d / c_ham d)) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have hsc : s d / c_ham d < 1 / 8 := (div_lt_self (hs0 d hd) (hc_ham_gt d hd)).trans_le (hs1 d)
      nlinarith [hs0 d hd, hs1 d]
    exact ⟨div_pos hnum_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · intro ι Y _ d hd seed hash p₁ p₂ hlsh hp₂_lb
    by_cases hlt : d < D_good
    · simp only [e, hlt, ↓reduceIte, sub_self]
      have hp₁0 : 0 < p₁ := hlsh.p₂_pos.trans hlsh.p₂_lt_p₁
      have hp₂1 : p₂ < 1 := hlsh.p₂_lt_p₁.trans hlsh.p₁_lt_one
      have hnum : 0 ≤ Real.log (1 / p₁) := by
        rw [one_div, Real.log_inv, neg_nonneg]; exact (Real.log_neg hp₁0 hlsh.p₁_lt_one).le
      have hden : 0 < Real.log (1 / p₂) := by
        rw [one_div, Real.log_inv, neg_pos]; exact Real.log_neg hlsh.p₂_pos hp₂1
      exact div_nonneg hnum hden.le
    · push Not at hlt
      simp only [e, not_lt.mpr hlt, ↓reduceIte]
      have := hlsh.isProb
      let m := d - 1
      have hd_ge100 : 100 ≤ d := by omega
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have hm_pos : 0 < m := by omega
      have hm_ge_half : (d : ℝ) / 2 ≤ (m : ℝ) := by
        have : (m : ℝ) = (d : ℝ) - 1 := by
          dsimp only [m]; rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
        have : (100 : ℝ) ≤ d := Nat.cast_le.mpr hd_ge100
        linarith
      have hs_lb : (d : ℝ) ^ (-(1 / 24 : ℝ)) / 8 ≤ s d := by
        dsimp only [s]
        have h1 : (d : ℝ) ^ (-(1 / 24 : ℝ)) ≤ 1 := by
          have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (by omega)
          exact Real.rpow_le_one_of_one_le_of_nonpos this (by norm_num)
        exact le_min (by linarith) (by linarith [Real.rpow_pos_of_pos hd_pos (-(1 / 24 : ℝ))])
      have hs4_lb : (d : ℝ) ^ (-(1 / 6 : ℝ)) / 4096 ≤ (s d) ^ 4 := by
        have hpow := pow_le_pow_left₀ (by positivity) hs_lb 4
        have hrpow4 : ((d : ℝ) ^ (-(1 / 24 : ℝ))) ^ (4 : ℕ) = (d : ℝ) ^ (-(1 / 6 : ℝ)) := by
          rw [← Real.rpow_mul_natCast hd_pos.le]; congr 1; norm_num
        rw [div_pow, hrpow4] at hpow
        simpa [show (8 : ℝ) ^ (4 : ℕ) = 4096 by norm_num] using hpow
      have hcham_le : c_ham d ≤ 2 * c ^ 2 := by
        have h1m : 1 / 2 ≤ (1 - s d / 12) ^ 2 := by
          have := hs1 d; nlinarith [hs0 d hd]
        dsimp only [c_ham]
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg c]
      have hcham_pos : 0 < c_ham d := one_pos.trans (hc_ham_gt d hd)
      have hcham2_le : (c_ham d) ^ 2 ≤ 4 * c ^ 4 := by
        have h := pow_le_pow_left₀ hcham_pos.le hcham_le 2
        nlinarith [h]
      have hd_half_ge : 131072 * c ^ 4 + 131072 ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
        have hbase_nn : (0 : ℝ) ≤ 131072 * c ^ 4 + 131072 := by positivity
        have hsq_le : (131072 * c ^ 4 + 131072 : ℝ) ^ (2 : ℕ) ≤ (d : ℝ) := by
          have h1 : (131072 * c ^ 4 + 131072 : ℝ) ^ (2 : ℕ) ≤
              (⌈(131072 * c ^ 4 + 131072 : ℝ) ^ (2 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (D_good : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hlt
          have h3 : (⌈(131072 * c ^ 4 + 131072 : ℝ) ^ (2 : ℕ)⌉₊ : ℝ) ≤ (D_good : ℝ) := by
            simp [D_good]
          linarith
        have hr := Real.rpow_le_rpow (pow_nonneg hbase_nn 2) hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn,
          show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
        exact hr
      have hd_prod : (d : ℝ) ^ (-(1 / 6 : ℝ)) * (d : ℝ) =
          (d : ℝ) ^ (1 / 3 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
        congr 1; norm_num
      have hd13_pos : 0 < (d : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hd_pos _
      have hexp1 : (d : ℝ) ^ (1 / 3 : ℝ) ≤ (s d * s d / c_ham d) ^ 2 * (m : ℝ) / 4 := by
        have hnum : (d : ℝ) ^ (-(1 / 6 : ℝ)) / 4096 / (4 * c ^ 4) ≤
            (s d * s d / c_ham d) ^ 2 := by
          rw [show (s d * s d / c_ham d) ^ 2 = (s d) ^ 4 / (c_ham d) ^ 2 by ring]
          exact (div_le_div_of_nonneg_right hs4_lb (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (pow_pos hcham_pos 2) hcham2_le)
        have hstep : (d : ℝ) ^ (-(1 / 6 : ℝ)) * (d : ℝ) / (131072 * c ^ 4) ≤
            (s d * s d / c_ham d) ^ 2 * (m : ℝ) / 4 := by
          have hmul := mul_le_mul hnum hm_ge_half (by positivity) (by positivity)
          have hdiv := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 4)
          refine le_trans (le_of_eq ?_) hdiv
          field_simp [hc0.ne']
          ring
        refine le_trans ?_ hstep
        rw [hd_prod, le_div_iff₀ (by positivity)]
        nlinarith [hd13_pos, hd_half_ge]
      have hexp2 : (d : ℝ) ^ (1 / 3 : ℝ) ≤ (s d * s d) ^ 2 * (m : ℝ) / 8 := by
        have hstep : (d : ℝ) ^ (-(1 / 6 : ℝ)) * (d : ℝ) / 65536 ≤
            (s d * s d) ^ 2 * (m : ℝ) / 8 := by
          rw [show (s d * s d) ^ 2 = (s d) ^ 4 by ring]
          have hmul := mul_le_mul hs4_lb hm_ge_half (by positivity) (by positivity)
          have hdiv := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 8)
          refine le_trans (le_of_eq ?_) hdiv
          ring
        refine le_trans ?_ hstep
        rw [hd_prod, le_div_iff₀ (by norm_num)]
        have hc4_nn : (0 : ℝ) ≤ c ^ 4 := by positivity
        nlinarith [hd13_pos, hd_half_ge]
      have hd13_ge4 : (4 : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) := by
        have h64 : (4 : ℝ) ^ (3 : ℕ) ≤ (d : ℝ) := by
          have : (100 : ℝ) ≤ d := Nat.cast_le.mpr hd_ge100
          norm_num; linarith
        have hr := Real.rpow_le_rpow (by positivity) h64 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
        exact hr
      have hexp_d13_le_quarter : Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ))) ≤ 1 / 4 := by
        have hlog4 : Real.log 4 ≤ 4 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
        calc Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ)))
            ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      have hθ_eq : θ d = Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ))) :=
        min_eq_right (hexp_d13_le_quarter.trans (by norm_num))
      have hθ0 : 0 < θ d := by rw [hθ_eq]; exact Real.exp_pos _
      have hθ1 : θ d ≤ 1 / 2 := min_le_left _ _
      have htail1 : Real.exp (-((s d * s d / c_ham d) ^ 2 * (m : ℝ) / 4)) ≤ θ d := by
        rw [hθ_eq]; exact Real.exp_le_exp.mpr (by linarith)
      have htail2 : Real.exp (-((s d * s d) ^ 2 * (m : ℝ) / 8)) ≤ θ d := by
        rw [hθ_eq]; exact Real.exp_le_exp.mpr (by linarith)
      have hp2_lb' : Real.exp (-((s d * s d) ^ 2 * (m : ℝ) / 8)) ≤ min p₂ (1 / 4) := by
        have h1 : Real.exp (-((s d * s d) ^ 2 * (m : ℝ) / 8)) ≤
            Real.exp (-((d : ℝ) ^ (1 / 3 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        exact le_min (h1.trans hp₂_lb) (h1.trans hexp_d13_le_quarter)
      -- Embed `{0, 1}^m` into `HyperbolicHalfSpace m` at height `z = √(m / (2 * s d))`
      have h1m_pos : 0 < 1 - s d / 12 := by linarith [hs1 d]
      set z : ℝ := √((m : ℝ) / (2 * s d))
      have hz : 0 < z := Real.sqrt_pos.mpr
        (div_pos (Nat.cast_pos.mpr hm_pos) (mul_pos (by norm_num) (hs0 d hd)))
      set hashH : ι → (Fin m → Bool) → Y := fun i x => hash i (embedHamming m z hz x)
      have hmeasH : ∀ x y, MeasurableSet {i | hashH i x = hashH i y} := fun x y =>
        hlsh.measurable_collision (embedHamming m z hz x) (embedHamming m z hz y)
      have htau_d : τ d * (d : ℝ) = √(2 * s d * (s d / c_ham d)) := by
        dsimp only [τ]; exact div_mul_cancel₀ _ hd_pos.ne'
      have hrh_z : (τ d * (d : ℝ)) * z = √((s d / c_ham d) * (m : ℝ)) := by
        rw [htau_d]; dsimp only [z]
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [(hs0 d hd).ne']
      have hRh_z : (c * (τ d * (d : ℝ))) * z = √(s d * (m : ℝ)) * (1 - s d / 12) := by
        rw [mul_assoc, hrh_z]
        have h1 : (s d / c_ham d) * (m : ℝ) = (s d * (m : ℝ)) * ((1 - s d / 12) / c) ^ 2 := by
          dsimp only [c_ham]; field_simp [hc0.ne', h1m_pos.ne']
        rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (div_nonneg h1m_pos.le hc0.le)]
        field_simp [hc0.ne']
      have hsensH : Cslib.Probability.IsLocalitySensitive
          (Cslib.Probability.measureCollisionProb seed hashH)
          (fun x y => (hammingDist x y : ℝ) ≤ (s d / c_ham d) * m)
          (fun x y => s d * m ≤ (hammingDist x y : ℝ)) p₁ p₂ := by
        refine ⟨fun x y hnear => ?_, fun x y hfar => ?_⟩
        · refine hlsh.sensitive.le_of_near (embedHamming m z hz x) (embedHamming m z hz y) ?_
          have hbd := (embedHamming_dist_bounds hz (hs0 d hd) (hs1 d |>.trans (by norm_num))
            le_rfl x y).2
          have hsq : √(hammingDist x y : ℝ) ≤ (τ d * d) * z := by
            rw [hrh_z]; exact Real.sqrt_le_sqrt hnear
          exact le_of_mul_le_mul_right (hbd.trans hsq) hz
        · refine hlsh.sensitive.le_of_far (embedHamming m z hz x) (embedHamming m z hz y) ?_
          have hbd := (embedHamming_dist_bounds hz (hs0 d hd) (hs1 d |>.trans (by norm_num))
            le_rfl x y).1
          have hsq : (c * (τ d * d)) * z ≤ √(hammingDist x y : ℝ) * (1 - s d / 12) := by
            rw [hRh_z]
            exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hfar) h1m_pos.le
          exact le_of_mul_le_mul_right (hsq.trans hbd) hz
      have hcore := hamming_lsh_lower_bound_core hmeasH (hc_ham_gt d hd) (hs0 d hd)
        ((hs1 d).trans (by norm_num)) (hs0 d hd) ((hs1 d).trans (by norm_num)) hθ0 hθ1 hlsh.p₂_pos
        hlsh.p₂_lt_p₁ hlsh.p₁_lt_one hsensH htail1 htail2 hp2_lb'
      have h1_div_cham : (1 - s d / 6) / c ^ 2 ≤ 1 / c_ham d := by
        have heq : 1 / c_ham d = (1 - s d / 12) ^ 2 / c ^ 2 := by
          dsimp only [c_ham]; field_simp
        rw [heq]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (s d)]) (sq_nonneg c)
      have hprod_ge : 1 / c ^ 2 - (1 / c ^ 2) * (s d / 6 + 5 * s d) ≤
          (1 / c_ham d) * (1 - 2 * s d - 3 * s d) := by
        have h1 : (1 - s d / 6) / c ^ 2 * (1 - 5 * s d) ≤
            (1 / c_ham d) * (1 - 2 * s d - 3 * s d) := by
          rw [show (1 - 2 * s d - 3 * s d) = 1 - 5 * s d by ring]
          exact mul_le_mul_of_nonneg_right h1_div_cham (by linarith [hs1 d])
        have h2 : 1 / c ^ 2 - (1 / c ^ 2) * (s d / 6 + 5 * s d) ≤
            (1 - s d / 6) / c ^ 2 * (1 - 5 * s d) := by
          have heq : (1 - s d / 6) / c ^ 2 * (1 - 5 * s d) -
              (1 / c ^ 2 - (1 / c ^ 2) * (s d / 6 + 5 * s d)) =
              5 / 6 * (s d) ^ 2 / c ^ 2 := by ring
          have hnn : 0 ≤ 5 / 6 * (s d) ^ 2 / c ^ 2 := by positivity
          linarith
        exact h2.trans h1
      linarith

end Papers.arxiv_2603_19724
