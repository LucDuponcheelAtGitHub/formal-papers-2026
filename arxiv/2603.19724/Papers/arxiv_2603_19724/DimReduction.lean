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
import CslibFrontier.Probability.JohnsonLindenstrauss
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Dimension Reduction in Hyperbolic Space

Formalization of Section 3 and Appendix A of `arXiv:2603.19724`: the scaling lemma for the
half-space hyperbolic distance profile `F_{z₁, z₂}(r)` (Lemma `lem:F`), hyperbolic dimension
reduction from Euclidean dimension reduction (Theorem `thm:JLproof` / Theorem `thm:hyperbolic-dr`),
and the hyperbolic Johnson–Lindenstrauss transform (Corollary 3.2, built directly on
`Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc`).

## Main definitions

* `Papers.arxiv_2603_19724.liftHorizMap`: lifts a horizontal map `f : ℝ^m → ℝ^k` to
  `HyperbolicHalfSpace m → HyperbolicHalfSpace k` by preserving the height coordinate `z`.

## Main results

* `Papers.arxiv_2603_19724.halfSpaceDistF_mono`: monotonicity of `F_{z₁, z₂}(r)` for `r ≥ 0`.
* `Papers.arxiv_2603_19724.halfSpaceDistF_mul_le`,
  `Papers.arxiv_2603_19724.mul_halfSpaceDistF_le`: Lemma `lem:F` (`main.tex:597-603`,
  Appendix A `main.tex:802-828`).
* `Papers.arxiv_2603_19724.hyperbolic_dim_reduction`: Theorem `thm:JLproof` (`main.tex:585-588`).
* `Papers.arxiv_2603_19724.hasStretchBounds_liftHorizMap`: global stretch-bound form of
  Theorem `thm:hyperbolic-dr` (`main.tex:371-374`).
* `Papers.arxiv_2603_19724.johnson_lindenstrauss_hyperbolic`: Corollary 3.2 (`main.tex:615-618`).
-/

public section

namespace Papers.arxiv_2603_19724

open Real Set

/-! ### Auxiliary Hyperbolic Calculus Inequalities -/

/-- For all `t ≥ 0`, `tanh t ≤ t` (`main.tex:822`). -/
theorem tanh_le_self {t : ℝ} (ht : 0 ≤ t) : Real.tanh t ≤ t := by
  have hmono : Monotone (fun x : ℝ => x - Real.tanh x) := by
    apply monotone_of_deriv_nonneg
    · exact differentiable_id.sub fun x => (Real.hasDerivAt_tanh x).differentiableAt
    · intro x
      have hd : HasDerivAt (fun y : ℝ => y - Real.tanh y) (1 - 1 / Real.cosh x ^ 2) x :=
        (hasDerivAt_id x).sub (Real.hasDerivAt_tanh x)
      rw [hd.deriv]
      have hc : 1 ≤ Real.cosh x := Real.one_le_cosh x
      have hsq : 1 ≤ Real.cosh x ^ 2 := by nlinarith
      rw [sub_nonneg, div_le_one (by positivity)]
      exact hsq
  have h0 := hmono ht
  simp only [Real.tanh_zero, sub_zero] at h0
  linarith

/-- Monotonicity of `F_{z₁, z₂}(r)` in `r ≥ 0` (`main.tex:596`). -/
@[gcongr]
theorem halfSpaceDistF_mono {z₁ z₂ r₁ r₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    halfSpaceDistF z₁ z₂ r₁ ≤ halfSpaceDistF z₁ z₂ r₂ := by
  rw [halfSpaceDistF_eq_arcosh, halfSpaceDistF_eq_arcosh]
  have h1 : 0 < 1 + (r₁ ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂) := by positivity
  have h2 : 0 < 1 + (r₂ ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂) := by positivity
  rw [Real.arcosh_le_arcosh h1 h2]
  gcongr

/-- Derivative of `F_{z₁, z₂}(r)` for `z₁, z₂ > 0` and `r > 0` (`main.tex:806`). -/
theorem hasDerivAt_halfSpaceDistF {z₁ z₂ r : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hr : 0 < r) :
    HasDerivAt (halfSpaceDistF z₁ z₂)
      (2 * r / (√(r ^ 2 + (z₁ - z₂) ^ 2) * √(r ^ 2 + (z₁ - z₂) ^ 2 + 4 * z₁ * z₂))) r := by
  set a := r ^ 2 + (z₁ - z₂) ^ 2
  set b := a + 4 * z₁ * z₂
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hw_gt : 1 < 1 + a / (2 * z₁ * z₂) := by
    have : 0 < a / (2 * z₁ * z₂) := by positivity
    linarith
  have hw : HasDerivAt (fun x : ℝ => 1 + (x ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂))
      (2 * r / (2 * z₁ * z₂)) r := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact ((hsq.add_const ((z₁ - z₂) ^ 2)).div_const (2 * z₁ * z₂)).const_add 1
  have hcomp := (Real.hasDerivAt_arcosh hw_gt).comp r hw
  have hrad : √((1 + a / (2 * z₁ * z₂)) ^ 2 - 1) = √a * √b / (2 * z₁ * z₂) := by
    have hinside : (1 + a / (2 * z₁ * z₂)) ^ 2 - 1 = (a * b) / (2 * z₁ * z₂) ^ 2 := by
      have hd : 2 * z₁ * z₂ ≠ 0 := by positivity
      dsimp only [b]
      field_simp
      ring
    rw [hinside, Real.sqrt_div (by positivity), Real.sqrt_mul ha.le,
      Real.sqrt_sq (by positivity)]
  have hfun : halfSpaceDistF z₁ z₂ =
      fun x : ℝ => Real.arcosh (1 + (x ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂)) := by
    funext x; exact halfSpaceDistF_eq_arcosh z₁ z₂ x
  rw [hfun]
  refine hcomp.congr_deriv ?_
  rw [hrad]
  have hsqa : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsqb : √b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hd : 2 * z₁ * z₂ ≠ 0 := by positivity
  field_simp

/-- Core differential inequality `r * F'_{z₁, z₂}(r) ≤ F_{z₁, z₂}(r)` (`main.tex:815-820`). -/
private theorem mul_deriv_halfSpaceDistF_le {z₁ z₂ r : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hr : 0 < r) :
    r * (2 * r / (√(r ^ 2 + (z₁ - z₂) ^ 2) * √(r ^ 2 + (z₁ - z₂) ^ 2 + 4 * z₁ * z₂))) ≤
      halfSpaceDistF z₁ z₂ r := by
  set a := r ^ 2 + (z₁ - z₂) ^ 2
  set b := a + 4 * z₁ * z₂
  set Δ := halfSpaceDistF z₁ z₂ r
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hΔ : 0 ≤ Δ := halfSpaceDistF_nonneg hz₁ hz₂ r
  have hcosh : Real.cosh Δ = 1 + a / (2 * z₁ * z₂) := cosh_halfSpaceDistF hz₁ hz₂ r
  have ha_eq : a = 2 * z₁ * z₂ * (Real.cosh Δ - 1) := by
    have hd : 2 * z₁ * z₂ ≠ 0 := by positivity
    rw [hcosh]; field_simp; ring
  have hb_eq : b = 2 * z₁ * z₂ * (Real.cosh Δ + 1) := by
    dsimp only [b]; linarith [ha_eq]
  have hr_le : r ≤ √a := by
    rw [← Real.sqrt_sq hr.le]
    exact Real.sqrt_le_sqrt (by dsimp only [a]; nlinarith [sq_nonneg (z₁ - z₂)])
  have hstep1 : r * (2 * r / (√a * √b)) ≤ 2 * √a / √b := by
    have h1 : 2 * r ^ 2 ≤ 2 * (√a) ^ 2 := by
      nlinarith [hr_le, Real.sqrt_nonneg a]
    rw [Real.sq_sqrt ha.le] at h1
    have h2 : r * (2 * r / (√a * √b)) = 2 * r ^ 2 / (√a * √b) := by ring
    have h3 : 2 * √a / √b = 2 * a / (√a * √b) := by
      have hsqa : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
      have hsqb : √b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
      field_simp
      rw [Real.sq_sqrt ha.le]
    rw [h2, h3]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hratio : √a / √b = Real.tanh (Δ / 2) := by
    have h1 : 0 ≤ √a / √b := by positivity
    have h2 : 0 ≤ Real.tanh (Δ / 2) := Real.tanh_nonneg (by linarith)
    rw [← sq_eq_sq₀ h1 h2, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, ha_eq, hb_eq]
    have hd : 2 * z₁ * z₂ ≠ 0 := by positivity
    have hcosh_double : Real.cosh Δ = 2 * Real.cosh (Δ / 2) ^ 2 - 1 := by
      have := Real.cosh_two_mul (Δ / 2)
      rw [show 2 * (Δ / 2) = Δ by ring] at this
      linarith [this, Real.cosh_sq_sub_sinh_sq (Δ / 2)]
    have hsinh_double : Real.cosh Δ - 1 = 2 * Real.sinh (Δ / 2) ^ 2 := by
      linarith [hcosh_double, Real.cosh_sq_sub_sinh_sq (Δ / 2)]
    have hcosh_add : Real.cosh Δ + 1 = 2 * Real.cosh (Δ / 2) ^ 2 := by linarith [hcosh_double]
    rw [hsinh_double, hcosh_add, Real.tanh_eq_sinh_div_cosh, div_pow]
    have hcp : Real.cosh (Δ / 2) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp
  calc r * (2 * r / (√a * √b))
      ≤ 2 * √a / √b := hstep1
    _ = 2 * (√a / √b) := by ring
    _ = 2 * Real.tanh (Δ / 2) := by rw [hratio]
    _ ≤ 2 * (Δ / 2) := by linarith [tanh_le_self (by linarith : 0 ≤ Δ / 2)]
    _ = Δ := by ring

/-- **Lemma `lem:F`, Case 1 (`main.tex:599`, Appendix A `main.tex:803-824`)**:
For `z₁, z₂ > 0` and `γ ≥ 1`, `F_{z₁, z₂}(γ * r) ≤ γ * F_{z₁, z₂}(r)`. -/
theorem halfSpaceDistF_mul_le {z₁ z₂ γ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hγ : 1 ≤ γ)
    (r : ℝ) : halfSpaceDistF z₁ z₂ (γ * r) ≤ γ * halfSpaceDistF z₁ z₂ r := by
  have hγpos : 0 < γ := lt_of_lt_of_le one_pos hγ
  have hmain : ∀ t : ℝ, 0 ≤ t → halfSpaceDistF z₁ z₂ (γ * t) ≤ γ * halfSpaceDistF z₁ z₂ t := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [mul_zero]
      exact le_mul_of_one_le_left (halfSpaceDistF_nonneg hz₁ hz₂ 0) hγ
    · have hanti : AntitoneOn (fun x : ℝ => halfSpaceDistF z₁ z₂ x / x) (Ioi 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        · exact fun x hx =>
            (((hasDerivAt_halfSpaceDistF hz₁ hz₂ hx).div (hasDerivAt_id x) hx.ne').continuousAt
              ).continuousWithinAt
        · exact fun x hx =>
            ((hasDerivAt_halfSpaceDistF hz₁ hz₂ (interior_subset hx)).div
              (hasDerivAt_id x) (interior_subset hx).ne').differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : 0 < x := interior_subset hx
          have hd := (hasDerivAt_halfSpaceDistF hz₁ hz₂ hx').div (hasDerivAt_id x) hx'.ne'
          change deriv (halfSpaceDistF z₁ z₂ / id) x ≤ 0
          rw [hd.deriv]
          simp only [id_eq]
          have hnum := mul_deriv_halfSpaceDistF_le hz₁ hz₂ hx'
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)
      have hle := hanti ht_pos (mul_pos hγpos ht_pos) (le_mul_of_one_le_left ht_pos.le hγ)
      rw [div_le_div_iff₀ (mul_pos hγpos ht_pos) ht_pos] at hle
      nlinarith
  have h := hmain |r| (abs_nonneg r)
  have habs : |γ * r| = γ * |r| := by rw [abs_mul, abs_of_pos hγpos]
  rw [← habs, halfSpaceDistF_abs, halfSpaceDistF_abs] at h
  exact h

/-- **Lemma `lem:F`, Case 2 (`main.tex:600-601`, Appendix A `main.tex:826-827`)**:
For `z₁, z₂ > 0` and `0 < γ' ≤ 1`, `γ' * F_{z₁, z₂}(r) ≤ F_{z₁, z₂}(γ' * r)`. -/
theorem mul_halfSpaceDistF_le {z₁ z₂ γ' : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hγ'0 : 0 < γ') (hγ'1 : γ' ≤ 1) (r : ℝ) :
    γ' * halfSpaceDistF z₁ z₂ r ≤ halfSpaceDistF z₁ z₂ (γ' * r) := by
  have hinv : 1 ≤ γ'⁻¹ := (one_le_inv₀ hγ'0).mpr hγ'1
  have h := halfSpaceDistF_mul_le hz₁ hz₂ hinv (γ' * r)
  rw [← mul_assoc, inv_mul_cancel₀ hγ'0.ne', one_mul] at h
  have hmul := mul_le_mul_of_nonneg_left h hγ'0.le
  rwa [← mul_assoc, mul_inv_cancel₀ hγ'0.ne', one_mul] at hmul

/-! ### Section 3: Hyperbolic Dimension Reduction (`thm:JLproof`, `thm:hyperbolic-dr`) -/

/-- Lift a Euclidean map `f : ℝ^m → ℝ^k` to `HyperbolicHalfSpace m → HyperbolicHalfSpace k`
by keeping the positive height coordinate unchanged: `g(z, x) = (z, f(x))` (`main.tex:586`). -/
@[nolint defsWithUnderscore]
def liftHorizMap {m k : ℕ} (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (p : HyperbolicHalfSpace m) : HyperbolicHalfSpace k :=
  ⟨p.height, f p.horiz, p.height_pos⟩

@[simp]
lemma liftHorizMap_height {m k : ℕ} (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (p : HyperbolicHalfSpace m) : (liftHorizMap f p).height = p.height := by rfl

@[simp]
lemma liftHorizMap_horiz {m k : ℕ} (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (p : HyperbolicHalfSpace m) : (liftHorizMap f p).horiz = f p.horiz := by rfl

/-- **Theorem `thm:JLproof` (`main.tex:585-588`)**:
Given points `P` in `ℍ^{m+1}` and a Euclidean map `f : ℝ^m → ℝ^k` preserving pairwise horizontal
distances within stretch bounds `0 < γ₁ ≤ 1 ≤ γ₂`, the lifted map `g(z, x) = (z, f(x))` into
`ℍ^{k+1}` preserves all pairwise hyperbolic distances with the exact same stretch bounds
`(γ₁, γ₂)` and distortion `γ₂ / γ₁`. -/
theorem hyperbolic_dim_reduction {ι : Type*} {m k : ℕ}
    (P : ι → HyperbolicHalfSpace m)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    {γ₁ γ₂ : ℝ} (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ ≤ 1) (hγ₂1 : 1 ≤ γ₂)
    (hf : ∀ i j : ι,
      γ₁ * ‖(P i).horiz - (P j).horiz‖ ≤ ‖f (P i).horiz - f (P j).horiz‖ ∧
      ‖f (P i).horiz - f (P j).horiz‖ ≤ γ₂ * ‖(P i).horiz - (P j).horiz‖) :
    ∀ i j : ι,
      γ₁ * dist (P i) (P j) ≤ dist (liftHorizMap f (P i)) (liftHorizMap f (P j)) ∧
      dist (liftHorizMap f (P i)) (liftHorizMap f (P j)) ≤ γ₂ * dist (P i) (P j) := by
  intro i j
  rw [HyperbolicHalfSpace.dist_eq_F, HyperbolicHalfSpace.dist_eq_F]
  simp only [liftHorizMap_height, liftHorizMap_horiz]
  have hi := (P i).height_pos
  have hj := (P j).height_pos
  obtain ⟨hlo, hhi⟩ := hf i j
  constructor
  · calc γ₁ * halfSpaceDistF (P i).height (P j).height ‖(P i).horiz - (P j).horiz‖
        ≤ halfSpaceDistF (P i).height (P j).height (γ₁ * ‖(P i).horiz - (P j).horiz‖) :=
          mul_halfSpaceDistF_le hi hj hγ₁0 hγ₁1 _
      _ ≤ halfSpaceDistF (P i).height (P j).height ‖f (P i).horiz - f (P j).horiz‖ :=
          halfSpaceDistF_mono hi hj (mul_nonneg hγ₁0.le (norm_nonneg _)) hlo
  · calc halfSpaceDistF (P i).height (P j).height ‖f (P i).horiz - f (P j).horiz‖
        ≤ halfSpaceDistF (P i).height (P j).height (γ₂ * ‖(P i).horiz - (P j).horiz‖) :=
          halfSpaceDistF_mono hi hj (norm_nonneg _) hhi
      _ ≤ γ₂ * halfSpaceDistF (P i).height (P j).height ‖(P i).horiz - (P j).horiz‖ :=
          halfSpaceDistF_mul_le hi hj hγ₂1 _

/-- Global stretch-bound form of **Theorem `thm:hyperbolic-dr` (`main.tex:371-374`)**
(with the required hypothesis `α ≤ 1 ≤ β` from the formal Theorem `thm:JLproof`). -/
theorem hasStretchBounds_liftHorizMap {m k : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {α β : ℝ} (hα1 : α ≤ 1) (hβ1 : 1 ≤ β) (hf : HasStretchBounds f α β) :
    HasStretchBounds (liftHorizMap f) α β where
  γ₁_pos := hf.γ₁_pos
  γ₂_pos := hf.γ₂_pos
  lower p q := (hyperbolic_dim_reduction id f hf.γ₁_pos hα1 hβ1
    (fun u v => by
      simpa only [id_eq, dist_eq_norm] using ⟨hf.lower u.horiz v.horiz, hf.upper u.horiz v.horiz⟩)
    p q).1
  upper p q := (hyperbolic_dim_reduction id f hf.γ₁_pos hα1 hβ1
    (fun u v => by
      simpa only [id_eq, dist_eq_norm] using ⟨hf.lower u.horiz v.horiz, hf.upper u.horiz v.horiz⟩)
    p q).2

/-- Sharpness witness for Theorem `thm:hyperbolic-dr`: the condition `α ≤ 1 ≤ β` from
Theorem `thm:JLproof` is necessary, because scaling Euclidean space by `2` has stretch `(2, 2)`
but fails lower stretch `2` on vertical hyperbolic pairs `(1, 0)` and `(2, 0)`. -/
theorem not_hasStretchBounds_liftHorizMap_two_smul :
    HasStretchBounds (fun x : EuclideanSpace ℝ (Fin 1) => (2 : ℝ) • x) 2 2 ∧
    ¬ HasStretchBounds (liftHorizMap (fun x : EuclideanSpace ℝ (Fin 1) => (2 : ℝ) • x)) 2 2 := by
  refine ⟨⟨by norm_num, by norm_num, fun u v => ?_, fun u v => ?_⟩, fun h => ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  · rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  · let p : HyperbolicHalfSpace 1 := ⟨1, 0, one_pos⟩
    let q : HyperbolicHalfSpace 1 := ⟨2, 0, two_pos⟩
    have hlo := h.lower p q
    have hfix : liftHorizMap (fun x : EuclideanSpace ℝ (Fin 1) => (2 : ℝ) • x) p = p ∧
        liftHorizMap (fun x : EuclideanSpace ℝ (Fin 1) => (2 : ℝ) • x) q = q := by
      constructor <;> (ext <;> simp [liftHorizMap, p, q])
    rw [hfix.1, hfix.2] at hlo
    have hpos : 0 < dist p q := dist_pos.mpr fun heq => by
      have hht := congrArg HyperbolicHalfSpace.height heq
      norm_num [p, q] at hht
    linarith

/-- Sharpness witness for Theorem `thm:hyperbolic-dr`: the condition `1 ≤ β` from
Theorem `thm:JLproof` (`main.tex:585-588`) is also necessary, because scaling Euclidean space by
`1 / 2` has stretch `(1 / 2, 1 / 2)` but fails upper stretch `1 / 2` on vertical hyperbolic pairs
`(1, 0)` and `(2, 0)`. -/
theorem not_hasStretchBounds_liftHorizMap_half_smul :
    HasStretchBounds (fun x : EuclideanSpace ℝ (Fin 1) => (1 / 2 : ℝ) • x) (1 / 2) (1 / 2) ∧
    ¬ HasStretchBounds
      (liftHorizMap (fun x : EuclideanSpace ℝ (Fin 1) => (1 / 2 : ℝ) • x)) (1 / 2) (1 / 2) := by
  refine ⟨⟨by norm_num, by norm_num, fun u v => ?_, fun u v => ?_⟩, fun h => ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  · rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  · let p : HyperbolicHalfSpace 1 := ⟨1, 0, one_pos⟩
    let q : HyperbolicHalfSpace 1 := ⟨2, 0, two_pos⟩
    have hhi := h.upper p q
    have hfix : liftHorizMap (fun x : EuclideanSpace ℝ (Fin 1) => (1 / 2 : ℝ) • x) p = p ∧
        liftHorizMap (fun x : EuclideanSpace ℝ (Fin 1) => (1 / 2 : ℝ) • x) q = q := by
      constructor <;> (ext <;> simp [liftHorizMap, p, q])
    rw [hfix.1, hfix.2] at hhi
    have hpos : 0 < dist p q := dist_pos.mpr fun heq => by
      have hht := congrArg HyperbolicHalfSpace.height heq
      norm_num [p, q] at hht
    linarith

/-! ### Corollary 3.2: Johnson–Lindenstrauss Transform in `ℍ^d` (`main.tex:615-618`) -/

/-- **Corollary 3.2 (Johnson–Lindenstrauss Transform in `ℍ^d`, `main.tex:615-618`)**:
For any `n` points `P` in `ℍ^{m+1}`, `0 < ε < 1`, and target horizontal dimension
`k ≥ 24 * log n / ε²` (giving `ℍ^{k+1}` with `k + 1 = Θ(log n / ε²) + 1`), there exists a
height-preserving projection `g(z, x) = (z, f(x))` with linear `f : ℝ^m →ₗ[ℝ] ℝ^k` whose pairwise
hyperbolic distance stretch is bounded between `1 - ε` and `1 + ε`. -/
theorem johnson_lindenstrauss_hyperbolic {m n k : ℕ}
    (P : Fin n → HyperbolicHalfSpace m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk : 24 / ε ^ 2 * Real.log n ≤ k) :
    ∃ f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ i j : Fin n,
        (1 - ε) * dist (P i) (P j) ≤ dist (liftHorizMap f (P i)) (liftHorizMap f (P j)) ∧
        dist (liftHorizMap f (P i)) (liftHorizMap f (P j)) ≤ (1 + ε) * dist (P i) (P j) := by
  obtain ⟨f, hf⟩ := Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc
    (fun i => (P i).horiz) hε0 hε1.le hk
  refine ⟨f, hyperbolic_dim_reduction P f (by linarith) (by linarith) (by linarith) fun i j => ?_⟩
  obtain ⟨hlo_sq, hhi_sq⟩ := hf i j
  have h1m : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith
  have h1p : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith
  have hlo : (1 - ε) * ‖(P i).horiz - (P j).horiz‖ ≤ ‖f (P i).horiz - f (P j).horiz‖ := by
    have hsq : ((1 - ε) * ‖(P i).horiz - (P j).horiz‖) ^ 2 ≤
        ‖f (P i).horiz - f (P j).horiz‖ ^ 2 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right h1m (sq_nonneg _)).trans hlo_sq
    nlinarith [norm_nonneg (f (P i).horiz - f (P j).horiz),
      mul_nonneg (show 0 ≤ 1 - ε by linarith) (norm_nonneg ((P i).horiz - (P j).horiz))]
  have hhi : ‖f (P i).horiz - f (P j).horiz‖ ≤ (1 + ε) * ‖(P i).horiz - (P j).horiz‖ := by
    have hsq : ‖f (P i).horiz - f (P j).horiz‖ ^ 2 ≤
        ((1 + ε) * ‖(P i).horiz - (P j).horiz‖) ^ 2 := by
      rw [mul_pow]
      exact hhi_sq.trans (mul_le_mul_of_nonneg_right h1p (sq_nonneg _))
    nlinarith [norm_nonneg (f (P i).horiz - f (P j).horiz),
      mul_nonneg (show 0 ≤ 1 + ε by linarith) (norm_nonneg ((P i).horiz - (P j).horiz))]
  exact ⟨hlo, hhi⟩

end Papers.arxiv_2603_19724
