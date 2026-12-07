module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie C. Blackwood, Katerina Nik, Simon
   Nik, "Dynamics of Coral-Macroalgae Interactions under Crowding", arXiv:2606.14955,
   https://arxiv.org/abs/2606.14955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14955.Interior

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interior Equilibria in the Non-Concave Crowding Regime (`1 < δ < 2`)

This module formalizes Subsection 4.4 of Blackwood, Nik, and Nik
(`arXiv:2606.14955`):

- **Divergence at zero (`june.tex`, line 690)**: For `1 < δ < 2`, `lim_{y → 0⁺} L''(y) = +∞`, so
  `L` is convex near `y = 0`.
- **Lemma 4.4**: For `1 < δ < 2`, `L'''(y) < 0` and
  `g̃'''(y) < 0` on `(0, y_C)`. Consequently `L'` is strictly concave on `(0, y_C)` (having at
  most two zeros and at most one interior local maximum), and `g̃'` is strictly concave on
  `(0, y_C)` (having at most two zeros, so `g̃` has at most one interior local maximum and one
  interior local minimum).
- **Proposition 4.5**: For `1 < δ < 2`:
  - **(a)** At most three interior equilibria exist, each a stable node if `L'(y⋆) > 0` and a
    saddle if `L'(y⋆) < 0`.
  - **(b)** For `g > g₁`, at most two interior equilibria exist, and when two interior
    equilibria `0 < y₁ < y₂ < y_C` exist, `(K(y₁), y₁)` is a stable node and `(K(y₂), y₂)` is a
    saddle.
  - **(c)** Parity of simple interior equilibria: even for `g < g₀`, odd for `g₀ < g < g₁`, and
    even for `g₁ < g`.
- **Remark 4.6**: When `g̃` is monotone on `[0, y_C]`, it is
  necessarily antitone, `g⋆ = g₁`, and `L` has at most one root in `(0, y_C)`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2606_14955

noncomputable section

/-! ### 1. Divergence of `L''(0⁺)`, Higher Derivatives of `g̃`, and Lemma 4.4 -/

/-- For `1 < δ < 2`, `lim_{y → 0⁺} L''(y) = +∞` (`june.tex`, line 690). -/
theorem tendsto_reducedLSecondDeriv_nhdsGT_zero_atTop {p : ModelParams}
    (h : GeneralAssumptions p) (hδ1 : 1 < p.δ) (hδ2 : p.δ < 2) :
    Tendsto (reducedLSecondDeriv p) (𝓝[>] 0) atTop := by
  have hpref : 0 < p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) := by
    apply div_pos _ h.a_add_b_pos
    exact mul_pos (mul_pos (mul_pos h.γ_pos h.δ_pos) (sub_pos.mpr hδ1)) h.d_pos
  have hrpow : Tendsto (fun y : ℝ ↦ y ^ (p.δ - 2)) (𝓝[>] 0) atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    set M := max 1 b
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 b)
    have hexp_pos : 0 < 2 - p.δ := sub_pos.mpr hδ2
    set η := M ^ (-(1 / (2 - p.δ)))
    have hη_pos : 0 < η := Real.rpow_pos_of_pos hM_pos _
    filter_upwards [Ioo_mem_nhdsGT hη_pos] with y hy
    have hpow_le : y ^ (2 - p.δ) ≤ η ^ (2 - p.δ) :=
      Real.rpow_le_rpow hy.1.le hy.2.le hexp_pos.le
    have hη_pow : η ^ (2 - p.δ) = M⁻¹ := by
      rw [← Real.rpow_mul hM_pos.le,
        show -(1 / (2 - p.δ)) * (2 - p.δ) = -1 by field_simp [hexp_pos.ne'], Real.rpow_neg_one]
    have hy_pow_pos : 0 < y ^ (2 - p.δ) := Real.rpow_pos_of_pos hy.1 _
    have hinv_ge : M ≤ (y ^ (2 - p.δ))⁻¹ := by
      rw [← inv_inv M, inv_le_inv₀ (inv_pos.mpr hM_pos) hy_pow_pos, ← hη_pow]
      exact hpow_le
    have heq : y ^ (p.δ - 2) = (y ^ (2 - p.δ))⁻¹ := by
      rw [show p.δ - 2 = -(2 - p.δ) by ring, Real.rpow_neg hy.1.le]
    exact (le_max_right 1 b).trans (heq ▸ hinv_ge)
  have hterm1 :
      Tendsto (fun y : ℝ ↦ p.γ * p.δ * (p.δ - 1) * p.d * y ^ (p.δ - 2) / (p.a + p.b))
        (𝓝[>] 0) atTop := by
    have hfun :
        (fun y : ℝ ↦ p.γ * p.δ * (p.δ - 1) * p.d * y ^ (p.δ - 2) / (p.a + p.b)) =
          fun y : ℝ ↦ (p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b)) * y ^ (p.δ - 2) := by
      ext y; ring
    rw [hfun]
    exact Tendsto.const_mul_atTop hpref hrpow
  have hterm2 :
      Tendsto (fun y : ℝ ↦ -(2 * p.g / (1 - y) ^ 3)) (𝓝[>] 0) (𝓝 (-(2 * p.g))) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ -(2 * p.g / (1 - y) ^ 3)) 0 :=
      (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 3)
        (by norm_num)).neg
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsum := Tendsto.atTop_add hterm1 hterm2
  refine hsum.congr fun y ↦ ?_
  simp only [reducedLSecondDeriv_apply]
  ring

/-- Second derivative `g̃''(y) = (1 - y) L''(y) - 2 L'(y)` of the grazing profile `g̃`. -/
@[expose] def tildeGSecondDeriv (p : ModelParams) (y : ℝ) : ℝ :=
  (1 - y) * reducedLSecondDeriv p y - 2 * reducedLDeriv p y

theorem tildeGSecondDeriv_def (p : ModelParams) (y : ℝ) :
    tildeGSecondDeriv p y = (1 - y) * reducedLSecondDeriv p y - 2 * reducedLDeriv p y :=
  rfl

theorem tildeGSecondDeriv_apply (p : ModelParams) (y : ℝ) :
    tildeGSecondDeriv p y = (1 - y) * reducedLSecondDeriv p y - 2 * reducedLDeriv p y :=
  rfl

/-- Third derivative `g̃'''(y) = γ δ (δ - 1) d / (a + b) · y^{δ - 3} [(δ - 2) - (δ + 1) y]`
of the grazing profile `g̃`. -/
@[expose] def tildeGThirdDeriv (p : ModelParams) (y : ℝ) : ℝ :=
  p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) * y ^ (p.δ - 3) *
    ((p.δ - 2) - (p.δ + 1) * y)

theorem tildeGThirdDeriv_def (p : ModelParams) (y : ℝ) :
    tildeGThirdDeriv p y =
      p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) * y ^ (p.δ - 3) *
        ((p.δ - 2) - (p.δ + 1) * y) :=
  rfl

theorem tildeGThirdDeriv_apply (p : ModelParams) (y : ℝ) :
    tildeGThirdDeriv p y =
      p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) * y ^ (p.δ - 3) *
        ((p.δ - 2) - (p.δ + 1) * y) :=
  rfl

/-- Second derivative `HasDerivAt` for `deriv (tildeG p)` at `y > 0, y ≠ 1`. -/
theorem hasDerivAt_deriv_tildeG {p : ModelParams} {y : ℝ} (hy0 : 0 < y) (hy1 : y ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ deriv (tildeG p) t) (tildeGSecondDeriv p y) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) y := by
    simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
  have hd :
      HasDerivAt (fun t : ℝ ↦ (1 - t) * reducedLDeriv p t - reducedL p t)
        (tildeGSecondDeriv p y) y := by
    refine ((h1.fun_mul (hasDerivAt_reducedLDeriv hy0 hy1)).fun_sub
      (hasDerivAt_reducedL hy0 hy1)).congr_deriv ?_
    simp only [tildeGSecondDeriv_apply]
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioi.inter isOpen_ne).mem_nhds ⟨hy0, hy1⟩] with t ht
  exact (hasDerivAt_tildeG (p := p) ht.1 ht.2).deriv

/-- Exact identity `g̃'''(y) = -3 L''(y) + (1 - y) L'''(y)` for `y > 0` and `y ≠ 1`. -/
theorem tildeGThirdDeriv_eq_reducedL {p : ModelParams} {y : ℝ} (hy0 : 0 < y) (hy1 : y ≠ 1) :
    tildeGThirdDeriv p y =
      -3 * reducedLSecondDeriv p y + (1 - y) * reducedLThirdDeriv p y := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hrpow : y ^ (p.δ - 2) = y ^ (p.δ - 3) * y := by
    have hsub : p.δ - 3 = p.δ - 2 - 1 := by ring
    rw [hsub, Real.rpow_sub_one hy0.ne' (p.δ - 2)]
    field_simp [hy0.ne']
  simp only [tildeGThirdDeriv_apply, reducedLSecondDeriv_apply, reducedLThirdDeriv_apply, hrpow]
  field_simp [h1y]
  ring

/-- Third derivative `HasDerivAt` for `tildeGSecondDeriv p` at `y > 0, y ≠ 1`. -/
theorem hasDerivAt_tildeGSecondDeriv {p : ModelParams} {y : ℝ} (hy0 : 0 < y) (hy1 : y ≠ 1) :
    HasDerivAt (tildeGSecondDeriv p) (tildeGThirdDeriv p y) y := by
  have hfun :
      tildeGSecondDeriv p =
        fun t : ℝ ↦ (1 - t) * reducedLSecondDeriv p t - 2 * reducedLDeriv p t :=
    funext (tildeGSecondDeriv_def p)
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) y := by
    simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
  have hd :
      HasDerivAt (fun t : ℝ ↦ (1 - t) * reducedLSecondDeriv p t - 2 * reducedLDeriv p t)
        (-3 * reducedLSecondDeriv p y + (1 - y) * reducedLThirdDeriv p y) y := by
    refine ((h1.fun_mul (hasDerivAt_reducedLSecondDeriv hy0 hy1)).fun_sub
      ((hasDerivAt_reducedLDeriv hy0 hy1).const_mul 2)).congr_deriv ?_
    ring
  rw [hfun, tildeGThirdDeriv_eq_reducedL hy0 hy1]
  exact hd

/-- Third derivative `HasDerivAt` for `deriv (deriv (tildeG p))` at `y > 0, y ≠ 1`. -/
theorem hasDerivAt_secondDeriv_tildeG {p : ModelParams} {y : ℝ} (hy0 : 0 < y) (hy1 : y ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ deriv (deriv (tildeG p)) t) (tildeGThirdDeriv p y) y := by
  refine (hasDerivAt_tildeGSecondDeriv (p := p) hy0 hy1).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioi.inter isOpen_ne).mem_nhds ⟨hy0, hy1⟩] with t ht
  exact (hasDerivAt_deriv_tildeG (p := p) ht.1 ht.2).deriv

/-- **Lemma 4.4 (third derivatives)**: Under `(GA)` and
`1 < δ < 2`, both `L'''(y) < 0` and `g̃'''(y) < 0` hold for every `y ∈ (0, y_C)`. -/
theorem thirdDerivs_neg_of_Ioo_one_two {p : ModelParams} (h : GeneralAssumptions p)
    (hδ1 : 1 < p.δ) (hδ2 : p.δ < 2) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (yC p)) :
    reducedLThirdDeriv p y < 0 ∧ tildeGThirdDeriv p y < 0 := by
  have hy1 : y < 1 := lt_trans hy.2 (yC_lt_one h)
  refine ⟨reducedLThirdDeriv_neg_of_Ioo_one_two h hδ1 hδ2 hy.1 hy1, ?_⟩
  rw [tildeGThirdDeriv_apply]
  have hpref : 0 < p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) := by
    apply div_pos _ h.a_add_b_pos
    exact mul_pos (mul_pos (mul_pos h.γ_pos h.δ_pos) (sub_pos.mpr hδ1)) h.d_pos
  have hrpow : 0 < y ^ (p.δ - 3) := Real.rpow_pos_of_pos hy.1 _
  have hbrac : (p.δ - 2) - (p.δ + 1) * y < 0 := by
    have hδy : 0 < (p.δ + 1) * y := mul_pos (by linarith) hy.1
    linarith
  exact mul_neg_of_pos_of_neg (mul_pos hpref hrpow) hbrac

private theorem not_three_zeros_of_strictConcaveOn {s : Set ℝ} {g : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ s g) {x₁ x₂ x₃ : ℝ}
    (hx₁ : x₁ ∈ s) (hx₃ : x₃ ∈ s) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hg₁ : g x₁ = 0) (hg₂ : g x₂ = 0) (hg₃ : g x₃ = 0) : False := by
  let θ : ℝ := (x₂ - x₁) / (x₃ - x₁)
  have h13 : 0 < x₃ - x₁ := sub_pos.mpr (lt_trans h12 h23)
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr h12) h13
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr ((div_lt_one h13).mpr (sub_lt_sub_right h23 x₁))
  have hcomb : (1 - θ) * x₁ + θ * x₃ = x₂ := by
    dsimp [θ]; field_simp [h13.ne']; ring
  have hineq := hconc.2 hx₁ hx₃ (lt_trans h12 h23).ne h1θ_pos hθ_pos (by ring)
  simp only [smul_eq_mul] at hineq
  rw [hcomb, hg₁, hg₂, hg₃] at hineq
  linarith

private theorem not_two_localMax_of_strictConcaveOn {s : Set ℝ} {g : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ s g) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) (h12 : x₁ < x₂)
    (hm₁ : IsLocalMax g x₁) (hm₂ : IsLocalMax g x₂) : False := by
  rcases le_total (g x₁) (g x₂) with hle | hge
  · rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hm₁
    obtain ⟨ε, hε, hball⟩ := hm₁
    let t : ℝ := min (1 / 2) (ε / (2 * (x₂ - x₁)))
    have hdiff_pos : 0 < x₂ - x₁ := sub_pos.mpr h12
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (mul_pos two_pos hdiff_pos))
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let z : ℝ := (1 - t) * x₁ + t * x₂
    have hdist : dist z x₁ < ε := by
      rw [Real.dist_eq, show z - x₁ = t * (x₂ - x₁) by dsimp [z]; ring,
        abs_mul, abs_of_pos ht_pos, abs_of_pos hdiff_pos]
      have ht_le : t ≤ ε / (2 * (x₂ - x₁)) := min_le_right _ _
      have hmul : t * (x₂ - x₁) ≤ ε / 2 := by
        calc t * (x₂ - x₁) ≤ (ε / (2 * (x₂ - x₁))) * (x₂ - x₁) :=
              mul_le_mul_of_nonneg_right ht_le hdiff_pos.le
          _ = ε / 2 := by field_simp [hdiff_pos.ne']
      linarith
    have hle_z : g z ≤ g x₁ := hball hdist
    have hgt_z : g x₁ < g z := by
      have hineq := hconc.2 hx₁ hx₂ h12.ne (sub_pos.mpr ht_lt1) ht_pos (by ring)
      simp only [smul_eq_mul] at hineq
      have hlin : g x₁ ≤ (1 - t) * g x₁ + t * g x₂ := by nlinarith
      exact lt_of_le_of_lt hlin hineq
    linarith
  · rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hm₂
    obtain ⟨ε, hε, hball⟩ := hm₂
    let t : ℝ := min (1 / 2) (ε / (2 * (x₂ - x₁)))
    have hdiff_pos : 0 < x₂ - x₁ := sub_pos.mpr h12
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (mul_pos two_pos hdiff_pos))
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let z : ℝ := t * x₁ + (1 - t) * x₂
    have hdist : dist z x₂ < ε := by
      rw [Real.dist_eq, show z - x₂ = -(t * (x₂ - x₁)) by dsimp [z]; ring,
        abs_neg, abs_mul, abs_of_pos ht_pos, abs_of_pos hdiff_pos]
      have ht_le : t ≤ ε / (2 * (x₂ - x₁)) := min_le_right _ _
      have hmul : t * (x₂ - x₁) ≤ ε / 2 := by
        calc t * (x₂ - x₁) ≤ (ε / (2 * (x₂ - x₁))) * (x₂ - x₁) :=
              mul_le_mul_of_nonneg_right ht_le hdiff_pos.le
          _ = ε / 2 := by field_simp [hdiff_pos.ne']
      linarith
    have hle_z : g z ≤ g x₂ := hball hdist
    have hgt_z : g x₂ < g z := by
      have hineq := hconc.2 hx₁ hx₂ h12.ne ht_pos (sub_pos.mpr ht_lt1) (by ring)
      simp only [smul_eq_mul] at hineq
      have hlin : g x₂ ≤ t * g x₁ + (1 - t) * g x₂ := by nlinarith
      exact lt_of_le_of_lt hlin hineq
    linarith

private theorem not_const_on_Ioo_of_strictConcaveOn_deriv {a b u v : ℝ} {f : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Ioo a b) (fun x ↦ deriv f x))
    (hu : a < u) (huv : u < v) (hv : v < b)
    (hconst : ∀ z ∈ Ioo u v, f z = f ((u + v) / 2)) : False := by
  have hd_zero : ∀ z ∈ Ioo u v, deriv f z = 0 := by
    intro z hz
    have hev : f =ᶠ[𝓝 z] fun _ ↦ f ((u + v) / 2) := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht
      exact hconst t ht
    rw [hev.deriv_eq, deriv_const]
  let z₁ : ℝ := (3 * u + v) / 4
  let z₂ : ℝ := (u + v) / 2
  let z₃ : ℝ := (u + 3 * v) / 4
  have hz₁ : z₁ ∈ Ioo u v := by dsimp [z₁]; constructor <;> linarith
  have hz₂ : z₂ ∈ Ioo u v := by dsimp [z₂]; constructor <;> linarith
  have hz₃ : z₃ ∈ Ioo u v := by dsimp [z₃]; constructor <;> linarith
  exact not_three_zeros_of_strictConcaveOn hconc
    ⟨lt_trans hu hz₁.1, lt_trans hz₁.2 hv⟩ ⟨lt_trans hu hz₃.1, lt_trans hz₃.2 hv⟩
    (by dsimp [z₁, z₂]; linarith) (by dsimp [z₂, z₃]; linarith)
    (hd_zero z₁ hz₁) (hd_zero z₂ hz₂) (hd_zero z₃ hz₃)

private theorem not_two_localMin_of_strictConcaveOn_deriv {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioo a b))
    (hdiff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (hconc : StrictConcaveOn ℝ (Ioo a b) (fun x ↦ deriv f x))
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo a b) (hx₂ : x₂ ∈ Ioo a b) (h12 : x₁ < x₂)
    (hm₁ : IsLocalMin f x₁) (hm₂ : IsLocalMin f x₂) : False := by
  have hd₁ : deriv f x₁ = 0 := hm₁.hasDerivAt_eq_zero (hdiff x₁ hx₁).hasDerivAt
  have hd₂ : deriv f x₂ = 0 := hm₂.hasDerivAt_eq_zero (hdiff x₂ hx₂).hasDerivAt
  have hsub : Icc x₁ x₂ ⊆ Ioo a b := Icc_subset_Ioo hx₁.1 hx₂.2
  obtain ⟨yMax, hyMax_icc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x₁, left_mem_Icc.mpr h12.le⟩
    (hcont.mono hsub)
  have hyMax_ne1 : yMax ≠ x₁ := by
    intro hyMax_eq1
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hm₁
    obtain ⟨ε, hε, hball⟩ := hm₁
    let δ : ℝ := min ε (x₂ - x₁)
    have hδ : 0 < δ := lt_min hε (sub_pos.mpr h12)
    have hconst : ∀ z ∈ Ioo x₁ (x₁ + δ), f z = f x₁ := by
      intro z hz
      have hz_icc : z ∈ Icc x₁ x₂ :=
        ⟨hz.1.le, le_trans hz.2.le (by linarith [min_le_right ε (x₂ - x₁)])⟩
      have hz_dist : dist z x₁ < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
        linarith [hz.2, min_le_left ε (x₂ - x₁)]
      have hle_max : f z ≤ f x₁ := by
        rw [← hyMax_eq1]
        exact hmax hz_icc
      exact le_antisymm hle_max (hball hz_dist)
    have hmid : (x₁ + (x₁ + δ)) / 2 ∈ Ioo x₁ (x₁ + δ) := ⟨by linarith, by linarith⟩
    exact not_const_on_Ioo_of_strictConcaveOn_deriv hconc hx₁.1 (by linarith)
      (lt_of_le_of_lt (by linarith [min_le_right ε (x₂ - x₁)]) hx₂.2)
      fun z hz ↦ (hconst z hz).trans (hconst _ hmid).symm
  have hyMax_ne2 : yMax ≠ x₂ := by
    intro hyMax_eq2
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hm₂
    obtain ⟨ε, hε, hball⟩ := hm₂
    let δ : ℝ := min ε (x₂ - x₁)
    have hδ : 0 < δ := lt_min hε (sub_pos.mpr h12)
    have hconst : ∀ z ∈ Ioo (x₂ - δ) x₂, f z = f x₂ := by
      intro z hz
      have hz_icc : z ∈ Icc x₁ x₂ :=
        ⟨le_trans (by linarith [min_le_right ε (x₂ - x₁)]) hz.1.le, hz.2.le⟩
      have hz_dist : dist z x₂ < ε := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz.2), neg_sub]
        linarith [hz.1, min_le_left ε (x₂ - x₁)]
      have hle_max : f z ≤ f x₂ := by
        rw [← hyMax_eq2]
        exact hmax hz_icc
      exact le_antisymm hle_max (hball hz_dist)
    have hmid : ((x₂ - δ) + x₂) / 2 ∈ Ioo (x₂ - δ) x₂ := ⟨by linarith, by linarith⟩
    exact not_const_on_Ioo_of_strictConcaveOn_deriv hconc
      (lt_of_lt_of_le hx₁.1 (by linarith [min_le_right ε (x₂ - x₁)])) (by linarith) hx₂.2
      fun z hz ↦ (hconst z hz).trans (hconst _ hmid).symm
  have hyMax_ioo : yMax ∈ Ioo x₁ x₂ :=
    ⟨lt_of_le_of_ne hyMax_icc.1 hyMax_ne1.symm, lt_of_le_of_ne hyMax_icc.2 hyMax_ne2⟩
  have hlocMax : IsLocalMax f yMax :=
    Filter.eventually_of_mem (Icc_mem_nhds hyMax_ioo.1 hyMax_ioo.2) fun z hz ↦ hmax hz
  have hdMax : deriv f yMax = 0 :=
    hlocMax.hasDerivAt_eq_zero (hdiff yMax ⟨lt_trans hx₁.1 hyMax_ioo.1,
      lt_trans hyMax_ioo.2 hx₂.2⟩).hasDerivAt
  exact not_three_zeros_of_strictConcaveOn hconc hx₁ hx₂ hyMax_ioo.1 hyMax_ioo.2 hd₁ hdMax hd₂

private theorem not_two_localMax_of_strictConcaveOn_deriv {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioo a b))
    (hdiff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (hconc : StrictConcaveOn ℝ (Ioo a b) (fun x ↦ deriv f x))
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo a b) (hx₂ : x₂ ∈ Ioo a b) (h12 : x₁ < x₂)
    (hm₁ : IsLocalMax f x₁) (hm₂ : IsLocalMax f x₂) : False := by
  have hd₁ : deriv f x₁ = 0 := hm₁.hasDerivAt_eq_zero (hdiff x₁ hx₁).hasDerivAt
  have hd₂ : deriv f x₂ = 0 := hm₂.hasDerivAt_eq_zero (hdiff x₂ hx₂).hasDerivAt
  have hderiv_pos : ∀ z ∈ Ioo x₁ x₂, 0 < deriv f z := by
    intro z hz
    let θ : ℝ := (z - x₁) / (x₂ - x₁)
    have h12_pos : 0 < x₂ - x₁ := sub_pos.mpr h12
    have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hz.1) h12_pos
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr ((div_lt_one h12_pos).mpr (sub_lt_sub_right hz.2 x₁))
    have hcomb : (1 - θ) * x₁ + θ * x₂ = z := by
      dsimp [θ]; field_simp [h12_pos.ne']; ring
    have hineq := hconc.2 hx₁ hx₂ h12.ne h1θ_pos hθ_pos (by ring)
    simp only [smul_eq_mul] at hineq
    rw [hcomb, hd₁, hd₂] at hineq
    linarith
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hm₁
  obtain ⟨ε, hε, hball⟩ := hm₁
  let t : ℝ := min (ε / 2) ((x₂ - x₁) / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos (sub_pos.mpr h12))
  let z : ℝ := x₁ + t
  have hz_gt : x₁ < z := by dsimp [z]; linarith
  have hz_lt : z < x₂ := by dsimp [z]; linarith [min_le_right (ε / 2) ((x₂ - x₁) / 2)]
  have hz_dist : dist z x₁ < ε := by
    rw [Real.dist_eq, show z - x₁ = t by dsimp [z]; ring, abs_of_pos ht_pos]
    linarith [min_le_left (ε / 2) ((x₂ - x₁) / 2)]
  have hle_z : f z ≤ f x₁ := hball hz_dist
  have hsub : Icc x₁ z ⊆ Ioo a b := Icc_subset_Ioo hx₁.1 (lt_trans hz_lt hx₂.2)
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun s ↦ deriv f s) hz_gt
    (hcont.mono hsub)
    (fun s hs ↦ (hdiff s (hsub ⟨hs.1.le, hs.2.le⟩)).hasDerivAt)
  have hc_pos : 0 < deriv f c := hderiv_pos c ⟨hc.1, lt_trans hc.2 hz_lt⟩
  have hslope_pos : 0 < (f z - f x₁) / (z - x₁) := by rw [← hc_eq]; exact hc_pos
  have hgt_z : f x₁ < f z := by
    have : 0 < f z - f x₁ := (div_pos_iff_of_pos_right (sub_pos.mpr hz_gt)).mp hslope_pos
    linarith
  linarith

/-- **Lemma 4.4**: Under `(GA)` and `1 < δ < 2`:
1. `L'''(y) < 0` and `g̃'''(y) < 0` for all `y ∈ (0, y_C)`;
2. `L'` is strictly concave on `(0, y_C)`, so `L'` has at most two zeros and at most one interior
   local maximum in `(0, y_C)`;
3. `g̃'` is strictly concave on `(0, y_C)`, so `g̃'` has at most two zeros in `(0, y_C)`, and `g̃`
   has at most one interior local maximum and at most one interior local minimum in `(0, y_C)`. -/
theorem lem_shape_nonconcave {p : ModelParams} (h : GeneralAssumptions p)
    (hδ1 : 1 < p.δ) (hδ2 : p.δ < 2) :
    (∀ y ∈ Ioo (0 : ℝ) (yC p), reducedLThirdDeriv p y < 0 ∧ tildeGThirdDeriv p y < 0) ∧
    StrictConcaveOn ℝ (Ioo (0 : ℝ) (yC p)) (reducedLDeriv p) ∧
    (∀ y₁ y₂ y₃ : ℝ,
      y₁ ∈ Ioo (0 : ℝ) (yC p) → y₃ ∈ Ioo (0 : ℝ) (yC p) → y₁ < y₂ → y₂ < y₃ →
      reducedLDeriv p y₁ = 0 → reducedLDeriv p y₂ = 0 → reducedLDeriv p y₃ = 0 → False) ∧
    (∀ y₁ y₂ : ℝ,
      y₁ ∈ Ioo (0 : ℝ) (yC p) → y₂ ∈ Ioo (0 : ℝ) (yC p) → y₁ < y₂ →
      IsLocalMax (reducedLDeriv p) y₁ → IsLocalMax (reducedLDeriv p) y₂ → False) ∧
    StrictConcaveOn ℝ (Ioo (0 : ℝ) (yC p)) (fun y ↦ deriv (tildeG p) y) ∧
    (∀ y₁ y₂ y₃ : ℝ,
      y₁ ∈ Ioo (0 : ℝ) (yC p) → y₃ ∈ Ioo (0 : ℝ) (yC p) → y₁ < y₂ → y₂ < y₃ →
      deriv (tildeG p) y₁ = 0 → deriv (tildeG p) y₂ = 0 → deriv (tildeG p) y₃ = 0 → False) ∧
    (∀ y₁ y₂ : ℝ,
      y₁ ∈ Ioo (0 : ℝ) (yC p) → y₂ ∈ Ioo (0 : ℝ) (yC p) → y₁ < y₂ →
      IsLocalMax (tildeG p) y₁ → IsLocalMax (tildeG p) y₂ → False) ∧
    (∀ y₁ y₂ : ℝ,
      y₁ ∈ Ioo (0 : ℝ) (yC p) → y₂ ∈ Ioo (0 : ℝ) (yC p) → y₁ < y₂ →
      IsLocalMin (tildeG p) y₁ → IsLocalMin (tildeG p) y₂ → False) := by
  have hyC_lt1 : yC p < 1 := yC_lt_one h
  have h3 := fun y (hy : y ∈ Ioo (0 : ℝ) (yC p)) ↦ thirdDerivs_neg_of_Ioo_one_two h hδ1 hδ2 hy
  have hconc_L' : StrictConcaveOn ℝ (Ioo (0 : ℝ) (yC p)) (reducedLDeriv p) := by
    have hanti : StrictAntiOn (deriv (reducedLDeriv p)) (interior (Ioo (0 : ℝ) (yC p))) := by
      rw [interior_Ioo]
      refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (yC p)) ?_ ?_
      · intro y hy
        have hy1 : y ≠ 1 := (lt_trans hy.2 hyC_lt1).ne
        have hd_eq : deriv (reducedLDeriv p) =ᶠ[𝓝 y] reducedLSecondDeriv p := by
          filter_upwards [Ioo_mem_nhds hy.1 (lt_trans hy.2 hyC_lt1)] with t ht
          exact (hasDerivAt_reducedLDeriv (p := p) ht.1 ht.2.ne).deriv
        exact ((hasDerivAt_reducedLSecondDeriv (p := p) hy.1 hy1).congr_of_eventuallyEq
          hd_eq).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Ioo] at hy
        have hd_eq : deriv (reducedLDeriv p) =ᶠ[𝓝 y] reducedLSecondDeriv p := by
          filter_upwards [Ioo_mem_nhds hy.1 (lt_trans hy.2 hyC_lt1)] with t ht
          exact (hasDerivAt_reducedLDeriv (p := p) ht.1 ht.2.ne).deriv
        rw [hd_eq.deriv_eq,
          (hasDerivAt_reducedLSecondDeriv (p := p) hy.1 (lt_trans hy.2 hyC_lt1).ne).deriv]
        exact (h3 y hy).1
    have hcont_L' : ContinuousOn (reducedLDeriv p) (Ioo (0 : ℝ) (yC p)) := fun y hy ↦
      (hasDerivAt_reducedLDeriv (p := p) hy.1
        (lt_trans hy.2 hyC_lt1).ne).continuousAt.continuousWithinAt
    exact hanti.strictConcaveOn_of_deriv (convex_Ioo 0 (yC p)) hcont_L'
  have hconc_g' : StrictConcaveOn ℝ (Ioo (0 : ℝ) (yC p)) (fun y ↦ deriv (tildeG p) y) := by
    have hanti :
        StrictAntiOn (deriv (fun t : ℝ ↦ deriv (tildeG p) t)) (interior (Ioo (0 : ℝ) (yC p))) := by
      rw [interior_Ioo]
      refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (yC p)) ?_ ?_
      · intro y hy
        have hy1 : y ≠ 1 := (lt_trans hy.2 hyC_lt1).ne
        have hd_eq :
            (fun t : ℝ ↦ deriv (fun s : ℝ ↦ deriv (tildeG p) s) t) =ᶠ[𝓝 y]
              tildeGSecondDeriv p := by
          filter_upwards [Ioo_mem_nhds hy.1 (lt_trans hy.2 hyC_lt1)] with t ht
          exact (hasDerivAt_deriv_tildeG (p := p) ht.1 ht.2.ne).deriv
        exact ((hasDerivAt_tildeGSecondDeriv (p := p) hy.1 hy1).congr_of_eventuallyEq
          hd_eq).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Ioo] at hy
        have hd_eq :
            (fun t : ℝ ↦ deriv (fun s : ℝ ↦ deriv (tildeG p) s) t) =ᶠ[𝓝 y]
              tildeGSecondDeriv p := by
          filter_upwards [Ioo_mem_nhds hy.1 (lt_trans hy.2 hyC_lt1)] with t ht
          exact (hasDerivAt_deriv_tildeG (p := p) ht.1 ht.2.ne).deriv
        rw [hd_eq.deriv_eq,
          (hasDerivAt_tildeGSecondDeriv (p := p) hy.1 (lt_trans hy.2 hyC_lt1).ne).deriv]
        exact (h3 y hy).2
    have hcont_g' : ContinuousOn (fun y ↦ deriv (tildeG p) y) (Ioo (0 : ℝ) (yC p)) := fun y hy ↦
      (hasDerivAt_deriv_tildeG (p := p) hy.1
        (lt_trans hy.2 hyC_lt1).ne).continuousAt.continuousWithinAt
    exact hanti.strictConcaveOn_of_deriv (convex_Ioo 0 (yC p)) hcont_g'
  have hcont_g : ContinuousOn (tildeG p) (Ioo (0 : ℝ) (yC p)) := fun y hy ↦
    (hasDerivAt_tildeG (p := p) hy.1 (lt_trans hy.2 hyC_lt1).ne).continuousAt.continuousWithinAt
  have hdiff_g : ∀ y ∈ Ioo (0 : ℝ) (yC p), DifferentiableAt ℝ (tildeG p) y := fun y hy ↦
    (hasDerivAt_tildeG (p := p) hy.1 (lt_trans hy.2 hyC_lt1).ne).differentiableAt
  refine ⟨h3, hconc_L',
    fun y₁ y₂ y₃ hy₁ hy₃ h12 h23 ↦ not_three_zeros_of_strictConcaveOn hconc_L' hy₁ hy₃ h12 h23,
    fun y₁ y₂ hy₁ hy₂ h12 ↦ not_two_localMax_of_strictConcaveOn hconc_L' hy₁ hy₂ h12,
    hconc_g',
    fun y₁ y₂ y₃ hy₁ hy₃ h12 h23 ↦ not_three_zeros_of_strictConcaveOn hconc_g' hy₁ hy₃ h12 h23,
    fun y₁ y₂ hy₁ hy₂ h12 ↦
      not_two_localMax_of_strictConcaveOn_deriv hcont_g hdiff_g hconc_g' hy₁ hy₂ h12,
    fun y₁ y₂ hy₁ hy₂ h12 ↦
      not_two_localMin_of_strictConcaveOn_deriv hcont_g hdiff_g hconc_g' hy₁ hy₂ h12⟩

/-! ### 2. Interior Equilibrium Bounds, Stability, and Parity (Proposition 4.5) -/

private theorem reducedL_sign_near_simple_root {p : ModelParams} (h : GeneralAssumptions p)
    {a b y : ℝ} (ha0 : 0 ≤ a) (hbC : b ≤ yC p) (hy : y ∈ Ioo a b) (hLy : reducedL p y = 0) :
    (0 < reducedLDeriv p y →
      (∃ z₁ ∈ Ioo a y, reducedL p z₁ < 0) ∧ (∃ z₂ ∈ Ioo y b, 0 < reducedL p z₂)) ∧
    (reducedLDeriv p y < 0 →
      (∃ z₁ ∈ Ioo a y, 0 < reducedL p z₁) ∧ (∃ z₂ ∈ Ioo y b, reducedL p z₂ < 0)) := by
  have hy0 : 0 < y := lt_of_le_of_lt ha0 hy.1
  have hy1 : y ≠ 1 := (lt_trans (lt_of_lt_of_le hy.2 hbC) (yC_lt_one h)).ne
  have hsl := (hasDerivAt_reducedL (p := p) hy0 hy1).tendsto_slope_zero
  simp only [hLy, sub_zero, smul_eq_mul] at hsl
  have hstep : ∀ {s : ℝ}, (∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < s * (t⁻¹ * reducedL p (y + t))) →
      (∃ z₁ ∈ Ioo a y, s * reducedL p z₁ < 0) ∧ (∃ z₂ ∈ Ioo y b, 0 < s * reducedL p z₂) := by
    intro s hev
    rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    let t₁ : ℝ := min (ε / 2) ((y - a) / 2)
    have ht₁ : 0 < t₁ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hy.1))
    have hmem₁ : (-t₁) ∈ Metric.ball (0 : ℝ) ε ∩ ({(0 : ℝ)}ᶜ) := by
      refine ⟨?_, neg_ne_zero.mpr ht₁.ne'⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos ht₁]
      linarith [min_le_left (ε / 2) ((y - a) / 2)]
    have hq₁ : 0 < s * ((-t₁)⁻¹ * reducedL p (y - t₁)) := by
      have hb1 : 0 < s * ((-t₁)⁻¹ * reducedL p (y + -t₁)) := hball hmem₁
      rwa [← sub_eq_add_neg] at hb1
    have hL₁ : s * reducedL p (y - t₁) < 0 := by
      have hneg : (-t₁)⁻¹ < 0 := inv_lt_zero.mpr (neg_lt_zero.mpr ht₁)
      have hmul : (-t₁)⁻¹ * (s * reducedL p (y - t₁)) = s * ((-t₁)⁻¹ * reducedL p (y - t₁)) :=
        by ring
      by_contra hge; push Not at hge; nlinarith
    let t₂ : ℝ := min (ε / 2) ((b - y) / 2)
    have ht₂ : 0 < t₂ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hy.2))
    have hmem₂ : t₂ ∈ Metric.ball (0 : ℝ) ε ∩ ({(0 : ℝ)}ᶜ) := by
      refine ⟨?_, ht₂.ne'⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht₂]
      linarith [min_le_left (ε / 2) ((b - y) / 2)]
    have hq₂ : 0 < s * (t₂⁻¹ * reducedL p (y + t₂)) := hball hmem₂
    have hL₂ : 0 < s * reducedL p (y + t₂) := by
      have hpos : 0 < t₂⁻¹ := inv_pos.mpr ht₂
      have hmul : t₂⁻¹ * (s * reducedL p (y + t₂)) = s * (t₂⁻¹ * reducedL p (y + t₂)) := by ring
      by_contra hle; push Not at hle; nlinarith
    exact ⟨⟨y - t₁, ⟨by linarith [min_le_right (ε / 2) ((y - a) / 2)], by linarith⟩, hL₁⟩,
           ⟨y + t₂, ⟨by linarith, by linarith [min_le_right (ε / 2) ((b - y) / 2)]⟩, hL₂⟩⟩
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hev1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < (1 : ℝ) * (t⁻¹ * reducedL p (y + t)) := by
      filter_upwards [hsl (Ioi_mem_nhds hpos)] with t ht
      have ht' : 0 < t⁻¹ * reducedL p (y + t) := ht
      linarith
    simpa only [one_mul] using hstep (s := 1) hev1
  · have hev2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < (-1 : ℝ) * (t⁻¹ * reducedL p (y + t)) := by
      filter_upwards [hsl (Iio_mem_nhds hneg)] with t ht
      have ht' : t⁻¹ * reducedL p (y + t) < 0 := ht
      linarith
    simpa only [neg_one_mul, neg_lt_zero, neg_pos] using hstep (s := -1) hev2

private theorem simple_root_sign_change {p : ModelParams} (h : GeneralAssumptions p)
    {a b y : ℝ} (ha0 : 0 ≤ a) (hbC : b ≤ yC p) (hy : y ∈ Ioo a b)
    (hLy : reducedL p y = 0) (hL' : reducedLDeriv p y ≠ 0)
    (hno : ∀ t ∈ Ioo a y, reducedL p t ≠ 0) :
    (0 < reducedL p a → reducedLDeriv p y < 0 ∧ ∃ z ∈ Ioo y b, reducedL p z < 0) ∧
    (reducedL p a < 0 → 0 < reducedLDeriv p y ∧ ∃ z ∈ Ioo y b, 0 < reducedL p z) := by
  have hcont := continuousOn_reducedL_Icc h
  have hsub_ay : Icc a y ⊆ Icc 0 (yC p) := Icc_subset_Icc ha0 (le_trans hy.2.le hbC)
  have hnear := reducedL_sign_near_simple_root h ha0 hbC hy hLy
  refine ⟨fun hLa ↦ ?_, fun hLa ↦ ?_⟩
  · have hneg : reducedLDeriv p y < 0 := by
      rcases lt_or_gt_of_ne hL' with hneg | hpos
      · exact hneg
      · obtain ⟨⟨z₁, hz₁, hLz₁⟩, _⟩ := hnear.1 hpos
        obtain ⟨r, hr, hLr⟩ := intermediate_value_Icc' hz₁.1.le
          (hcont.mono ((Icc_subset_Icc_right hz₁.2.le).trans hsub_ay)) ⟨hLz₁.le, hLa.le⟩
        have hr_ioo : r ∈ Ioo a y :=
          ⟨lt_of_le_of_ne hr.1 (by rintro rfl; linarith),
           lt_trans (lt_of_le_of_ne hr.2 (by rintro rfl; linarith)) hz₁.2⟩
        exact False.elim (hno r hr_ioo hLr)
    exact ⟨hneg, (hnear.2 hneg).2⟩
  · have hpos : 0 < reducedLDeriv p y := by
      rcases lt_or_gt_of_ne hL' with hneg | hpos
      · obtain ⟨⟨z₁, hz₁, hLz₁⟩, _⟩ := hnear.2 hneg
        obtain ⟨r, hr, hLr⟩ := intermediate_value_Icc hz₁.1.le
          (hcont.mono ((Icc_subset_Icc_right hz₁.2.le).trans hsub_ay)) ⟨hLa.le, hLz₁.le⟩
        have hr_ioo : r ∈ Ioo a y :=
          ⟨lt_of_le_of_ne hr.1 (by rintro rfl; linarith),
           lt_trans (lt_of_le_of_ne hr.2 (by rintro rfl; linarith)) hz₁.2⟩
        exact False.elim (hno r hr_ioo hLr)
      · exact hpos
    exact ⟨hpos, (hnear.1 hpos).2⟩

/-- **Proposition 4.5(a)**: Under `(GA)` and `1 < δ < 2`, `L` has at
most three roots in `(0, y_C)` (equivalently, at most three interior equilibria exist), and any
interior equilibrium `(K(y⋆), y⋆)` is a stable node when `L'(y⋆) > 0` and a saddle when
`L'(y⋆) < 0`. -/
theorem prop_nonconcave_atMostThree {p : ModelParams} (h : GeneralAssumptions p)
    (hδ1 : 1 < p.δ) (hδ2 : p.δ < 2) :
    (∀ y₁ y₂ y₃ y₄ : ℝ,
      0 < y₁ → y₁ < y₂ → y₂ < y₃ → y₃ < y₄ → y₄ < yC p →
      reducedL p y₁ = 0 → reducedL p y₂ = 0 → reducedL p y₃ = 0 → reducedL p y₄ = 0 → False) ∧
    (∀ {yStar : ℝ}, yStar ∈ Ioo (0 : ℝ) (yC p) → reducedL p yStar = 0 →
      (0 < reducedLDeriv p yStar →
        IsStableNode p (coralNullcline p yStar, yStar) ∧
          ODE.IsLocallyAsymptoticallyStable (planarField p) (coralNullcline p yStar, yStar)) ∧
      (reducedLDeriv p yStar < 0 →
        IsSaddle p (coralNullcline p yStar, yStar) ∧
          ¬ ODE.IsLyapunovStable (planarField p) (coralNullcline p yStar, yStar))) := by
  have hyC_lt1 : yC p < 1 := yC_lt_one h
  have hcont := continuousOn_reducedL_Icc h
  have hshape := (lem_shape_nonconcave h hδ1 hδ2).2.2.1
  refine ⟨?_, fun {yStar} hyStar hLyStar ↦
    ⟨interior_stableNode_of_reducedLDeriv_pos h hyStar hLyStar,
     interior_saddle_of_reducedLDeriv_neg h hyStar hLyStar⟩⟩
  intro y₁ y₂ y₃ y₄ hy₁ h12 h23 h34 hy₄ hL₁ hL₂ hL₃ hL₄
  obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p) h12
    (hcont.mono (Icc_subset_Icc hy₁.le (by linarith)))
    (fun z hz ↦ hasDerivAt_reducedL (by linarith [hz.1]) (by linarith [hz.2, hy₄, hyC_lt1]))
  obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p) h23
    (hcont.mono (Icc_subset_Icc (by linarith) (by linarith)))
    (fun z hz ↦ hasDerivAt_reducedL (by linarith [hz.1]) (by linarith [hz.2, hy₄, hyC_lt1]))
  obtain ⟨c₃, hc₃, hc₃_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p) h34
    (hcont.mono (Icc_subset_Icc (by linarith) hy₄.le))
    (fun z hz ↦ hasDerivAt_reducedL (by linarith [hz.1]) (by linarith [hz.2, hy₄, hyC_lt1]))
  have hd₁ : reducedLDeriv p c₁ = 0 := by rw [hc₁_eq, hL₁, hL₂, sub_self, zero_div]
  have hd₂ : reducedLDeriv p c₂ = 0 := by rw [hc₂_eq, hL₂, hL₃, sub_self, zero_div]
  have hd₃ : reducedLDeriv p c₃ = 0 := by rw [hc₃_eq, hL₃, hL₄, sub_self, zero_div]
  exact hshape c₁ c₂ c₃ ⟨lt_trans hy₁ hc₁.1, by linarith [hc₁.2]⟩
    ⟨by linarith [hc₃.1], lt_trans hc₃.2 hy₄⟩
    (lt_trans hc₁.2 hc₂.1) (lt_trans hc₂.2 hc₃.1) hd₁ hd₂ hd₃

/-- **Proposition 4.5(b)**: Under `(GA)`, `1 < δ < 2`, and
`g₁ < g` (`< γ - n`), `L` has at most two roots in `(0, y_C)`, and when two roots
`0 < y₁ < y₂ < y_C` exist, `(K(y₁), y₁)` is a stable node and `(K(y₂), y₂)` is a saddle. -/
theorem prop_nonconcave_highGrazing {p : ModelParams} (h : GeneralAssumptions p)
    (hδ1 : 1 < p.δ) (hδ2 : p.δ < 2) (hg1 : g1 p < p.g) :
    (∀ y₁ y₂ y₃ : ℝ,
      0 < y₁ → y₁ < y₂ → y₂ < y₃ → y₃ < yC p →
      reducedL p y₁ = 0 → reducedL p y₂ = 0 → reducedL p y₃ = 0 → False) ∧
    (∀ y₁ y₂ : ℝ,
      0 < y₁ → y₁ < y₂ → y₂ < yC p →
      reducedL p y₁ = 0 → reducedL p y₂ = 0 →
      IsStableNode p (coralNullcline p y₁, y₁) ∧
        ODE.IsLocallyAsymptoticallyStable (planarField p) (coralNullcline p y₁, y₁) ∧
        IsSaddle p (coralNullcline p y₂, y₂) ∧
        ¬ ODE.IsLyapunovStable (planarField p) (coralNullcline p y₂, y₂)) := by
  have hyC_lt1 : yC p < 1 := yC_lt_one h
  have hord := thresholds_ordering h
  have hcont := continuousOn_reducedL_Icc h
  have hL0 : reducedL p 0 < 0 := by rw [reducedL_zero h]; linarith
  have hLyC : reducedL p (yC p) < 0 := by
    rw [reducedL_yC h]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (lt_trans hord.2.1 hg1)) (sub_pos.mpr hyC_lt1)
  have hconc_L' := (lem_shape_nonconcave h hδ1 hδ2).2.1
  have hatMostTwo : ∀ y₁ y₂ y₃ : ℝ,
      0 < y₁ → y₁ < y₂ → y₂ < y₃ → y₃ < yC p →
      reducedL p y₁ = 0 → reducedL p y₂ = 0 → reducedL p y₃ = 0 → False := by
    intro y₁ y₂ y₃ hy₁ h12 h23 hy₃ hL₁ hL₂ hL₃
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p) h12
      (hcont.mono (Icc_subset_Icc hy₁.le (by linarith)))
      (fun z hz ↦ hasDerivAt_reducedL (by linarith [hz.1]) (by linarith [hz.2, hy₃, hyC_lt1]))
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p) h23
      (hcont.mono (Icc_subset_Icc (by linarith) hy₃.le))
      (fun z hz ↦ hasDerivAt_reducedL (by linarith [hz.1]) (by linarith [hz.2, hy₃, hyC_lt1]))
    have hd₁ : reducedLDeriv p c₁ = 0 := by rw [hc₁_eq, hL₁, hL₂, sub_self, zero_div]
    have hd₂ : reducedLDeriv p c₂ = 0 := by rw [hc₂_eq, hL₂, hL₃, sub_self, zero_div]
    have hc12 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
    have hc₁_ioo : c₁ ∈ Ioo (0 : ℝ) (yC p) := ⟨lt_trans hy₁ hc₁.1, by linarith [hc₁.2]⟩
    have hc₂_ioo : c₂ ∈ Ioo (0 : ℝ) (yC p) := ⟨by linarith [hc₂.1], lt_trans hc₂.2 hy₃⟩
    have hderiv_neg : ∀ z ∈ Ioo (0 : ℝ) c₁, reducedLDeriv p z < 0 := by
      intro z hz
      by_contra hge
      push Not at hge
      let θ : ℝ := (c₁ - z) / (c₂ - z)
      have h2z : 0 < c₂ - z := sub_pos.mpr (lt_trans hz.2 hc12)
      have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hz.2) h2z
      have h1θ_pos : 0 < 1 - θ := sub_pos.mpr ((div_lt_one h2z).mpr (sub_lt_sub_right hc12 z))
      have hcomb : (1 - θ) * z + θ * c₂ = c₁ := by
        dsimp [θ]; field_simp [h2z.ne']; ring
      have hineq := hconc_L'.2 ⟨hz.1, lt_trans hz.2 hc₁_ioo.2⟩ hc₂_ioo
        (lt_trans hz.2 hc12).ne h1θ_pos hθ_pos (by ring)
      simp only [smul_eq_mul] at hineq
      rw [hcomb, hd₁, hd₂] at hineq
      nlinarith
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p) hy₁
      (hcont.mono (Icc_subset_Icc_right (by linarith)))
      (fun z hz ↦
        hasDerivAt_reducedL (by linarith [hz.1]) (by linarith [hz.2, hy₁, hy₃, hyC_lt1]))
    have hξ_neg : reducedLDeriv p ξ < 0 := hderiv_neg ξ ⟨hξ.1, lt_trans hξ.2 hc₁.1⟩
    have hξ_pos : 0 < reducedLDeriv p ξ := by
      rw [hξ_eq, hL₁, zero_sub, sub_zero]
      exact div_pos (neg_pos.mpr hL0) hy₁
    linarith
  refine ⟨hatMostTwo, fun y₁ y₂ hy₁ h12 hy₂ hL₁ hL₂ ↦ ?_⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p) hy₁
    (hcont.mono (Icc_subset_Icc_right (by linarith)))
    (fun z hz ↦ hasDerivAt_reducedL (by linarith [hz.1]) (by linarith [hz.2, hy₂, hyC_lt1]))
  have hξ_pos : 0 < reducedLDeriv p ξ := by
    rw [hξ_eq, hL₁, zero_sub, sub_zero]
    exact div_pos (neg_pos.mpr hL0) hy₁
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p) h12
    (hcont.mono (Icc_subset_Icc hy₁.le hy₂.le))
    (fun z hz ↦ hasDerivAt_reducedL (by linarith [hz.1]) (by linarith [hz.2, hy₂, hyC_lt1]))
  have hc_zero : reducedLDeriv p c = 0 := by rw [hc_eq, hL₁, hL₂, sub_self, zero_div]
  have hpos₁ : 0 < reducedLDeriv p y₁ := by
    let θ : ℝ := (y₁ - ξ) / (c - ξ)
    have hcξ : 0 < c - ξ := sub_pos.mpr (lt_trans hξ.2 hc.1)
    have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hξ.2) hcξ
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hcξ).mpr (sub_lt_sub_right hc.1 ξ))
    have hcomb : (1 - θ) * ξ + θ * c = y₁ := by
      dsimp [θ]; field_simp [hcξ.ne']; ring
    have hineq := hconc_L'.2 ⟨hξ.1, by linarith [hξ.2, h12, hy₂]⟩
      ⟨lt_trans hy₁ hc.1, lt_trans hc.2 hy₂⟩ (lt_trans hξ.2 hc.1).ne h1θ_pos hθ_pos (by ring)
    simp only [smul_eq_mul] at hineq
    rw [hcomb, hc_zero, mul_zero, add_zero] at hineq
    exact lt_trans (mul_pos h1θ_pos hξ_pos) hineq
  have hneg₂ : reducedLDeriv p y₂ < 0 := by
    by_contra hge
    push Not at hge
    let θ : ℝ := (c - y₁) / (y₂ - y₁)
    have h21 : 0 < y₂ - y₁ := sub_pos.mpr h12
    have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hc.1) h21
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr ((div_lt_one h21).mpr (sub_lt_sub_right hc.2 y₁))
    have hcomb : (1 - θ) * y₁ + θ * y₂ = c := by
      dsimp [θ]; field_simp [h21.ne']; ring
    have hineq := hconc_L'.2 ⟨hy₁, lt_trans h12 hy₂⟩ ⟨lt_trans hy₁ h12, hy₂⟩ h12.ne
      h1θ_pos hθ_pos (by ring)
    simp only [smul_eq_mul] at hineq
    rw [hcomb, hc_zero] at hineq
    nlinarith
  obtain ⟨hnode₁, hlas₁⟩ :=
    interior_stableNode_of_reducedLDeriv_pos h ⟨hy₁, by linarith⟩ hL₁ hpos₁
  obtain ⟨hsad₂, hnotlyap₂⟩ :=
    interior_saddle_of_reducedLDeriv_neg h ⟨by linarith, hy₂⟩ hL₂ hneg₂
  exact ⟨hnode₁, hlas₁, hsad₂, hnotlyap₂⟩

private theorem reducedL_sign_near_quad_tangent {p : ModelParams} (h : GeneralAssumptions p)
    {a b y : ℝ} (ha0 : 0 ≤ a) (hbC : b ≤ yC p) (hy : y ∈ Ioo a b) (hLy : reducedL p y = 0)
    (hL' : reducedLDeriv p y = 0) :
    (0 < reducedLSecondDeriv p y →
      (∃ z₁ ∈ Ioo a y, 0 < reducedL p z₁) ∧ (∃ z₂ ∈ Ioo y b, 0 < reducedL p z₂)) ∧
    (reducedLSecondDeriv p y < 0 →
      (∃ z₁ ∈ Ioo a y, reducedL p z₁ < 0) ∧ (∃ z₂ ∈ Ioo y b, reducedL p z₂ < 0)) := by
  have hy0 : 0 < y := lt_of_le_of_lt ha0 hy.1
  have hy1 : y < 1 := lt_trans (lt_of_lt_of_le hy.2 hbC) (yC_lt_one h)
  have hcont₂ : ContinuousAt (reducedLSecondDeriv p) y :=
    (hasDerivAt_reducedLSecondDeriv (p := p) hy0 hy1.ne).continuousAt
  have hcontL : ContinuousOn (reducedL p) (Icc a b) :=
    (continuousOn_reducedL_Icc h).mono (Icc_subset_Icc ha0 hbC)
  have hstep : ∀ {s : ℝ}, 0 < s * reducedLSecondDeriv p y →
      (∃ z₁ ∈ Ioo a y, 0 < s * reducedL p z₁) ∧
      (∃ z₂ ∈ Ioo y b, 0 < s * reducedL p z₂) := by
    intro s hs_pos
    have hcont_s : ContinuousAt (fun t ↦ s * reducedLSecondDeriv p t) y :=
      continuousAt_const.mul hcont₂
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hcont_s.eventually (lt_mem_nhds hs_pos))
    let t₁ : ℝ := min (ε / 2) ((y - a) / 2)
    let t₂ : ℝ := min (ε / 2) ((b - y) / 2)
    have ht₁ : 0 < t₁ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hy.1))
    have ht₂ : 0 < t₂ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hy.2))
    have hz₁_mem : y - t₁ ∈ Ioo a y :=
      ⟨by linarith [min_le_right (ε / 2) ((y - a) / 2)], by linarith⟩
    have hz₂_mem : y + t₂ ∈ Ioo y b :=
      ⟨by linarith, by linarith [min_le_right (ε / 2) ((b - y) / 2)]⟩
    have hderiv_pos_R : ∀ t ∈ Ioo y (y + t₂), 0 < s * reducedLDeriv p t := by
      intro t ht
      have ht_sub : Icc y t ⊆ Ioo (0 : ℝ) (yC p) := fun u hu ↦
        ⟨lt_of_lt_of_le hy0 hu.1,
         lt_of_lt_of_le (lt_of_le_of_lt hu.2 (lt_trans ht.2 hz₂_mem.2)) hbC⟩
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (reducedLDeriv p)
        (reducedLSecondDeriv p) ht.1
        (fun u hu ↦ (hasDerivAt_reducedLDeriv (p := p) (ht_sub hu).1
          (lt_trans (ht_sub hu).2 (yC_lt_one h)).ne).continuousAt.continuousWithinAt)
        (fun u hu ↦ hasDerivAt_reducedLDeriv (p := p) (ht_sub ⟨hu.1.le, hu.2.le⟩).1
          (lt_trans (ht_sub ⟨hu.1.le, hu.2.le⟩).2 (yC_lt_one h)).ne)
      rw [hL', sub_zero] at hc_eq
      have hc_ball : s * reducedLSecondDeriv p c > 0 := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
        have : c - y < t₂ := by linarith [hc.2, ht.2]
        linarith [min_le_left (ε / 2) ((b - y) / 2)]
      have hmul : s * reducedLDeriv p t = (t - y) * (s * reducedLSecondDeriv p c) := by
        rw [hc_eq]
        field_simp [(sub_pos.mpr ht.1).ne']
      rw [hmul]
      exact mul_pos (sub_pos.mpr ht.1) hc_ball
    have hderiv_neg_L : ∀ t ∈ Ioo (y - t₁) y, s * reducedLDeriv p t < 0 := by
      intro t ht
      have ht_sub : Icc t y ⊆ Ioo (0 : ℝ) (yC p) := fun u hu ↦
        ⟨lt_of_le_of_lt ha0 (lt_of_lt_of_le hz₁_mem.1 (le_trans ht.1.le hu.1)),
         lt_of_lt_of_le (lt_of_le_of_lt hu.2 hy.2) hbC⟩
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (reducedLDeriv p)
        (reducedLSecondDeriv p) ht.2
        (fun u hu ↦ (hasDerivAt_reducedLDeriv (p := p) (ht_sub hu).1
          (lt_trans (ht_sub hu).2 (yC_lt_one h)).ne).continuousAt.continuousWithinAt)
        (fun u hu ↦ hasDerivAt_reducedLDeriv (p := p) (ht_sub ⟨hu.1.le, hu.2.le⟩).1
          (lt_trans (ht_sub ⟨hu.1.le, hu.2.le⟩).2 (yC_lt_one h)).ne)
      rw [hL', zero_sub] at hc_eq
      have hc_ball : s * reducedLSecondDeriv p c > 0 := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2), neg_sub]
        have : y - c < t₁ := by linarith [hc.1, ht.1]
        linarith [min_le_left (ε / 2) ((y - a) / 2)]
      have hmul : s * reducedLDeriv p t = -((y - t) * (s * reducedLSecondDeriv p c)) := by
        have := congrArg (fun x ↦ s * x) hc_eq
        have hty : y - t ≠ 0 := (sub_pos.mpr ht.2).ne'
        field_simp [hty] at this
        linarith
      rw [hmul, neg_lt_zero]
      exact mul_pos (sub_pos.mpr ht.2) hc_ball
    have hL₁ : 0 < s * reducedL p (y - t₁) := by
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p)
        (sub_lt_self y ht₁)
        (hcontL.mono (Icc_subset_Icc hz₁_mem.1.le hy.2.le))
        (fun u hu ↦ hasDerivAt_reducedL (p := p)
          (lt_of_le_of_lt ha0 (lt_of_lt_of_le hz₁_mem.1 hu.1.le))
          (lt_trans (lt_of_lt_of_le (lt_of_le_of_lt hu.2.le hy.2) hbC) (yC_lt_one h)).ne)
      rw [hLy, zero_sub] at hc_eq
      have hmul : s * reducedL p (y - t₁) = -(t₁ * (s * reducedLDeriv p c)) := by
        have := congrArg (fun x ↦ s * x) hc_eq
        have hsub : y - (y - t₁) = t₁ := by ring
        rw [hsub] at this
        field_simp [ht₁.ne'] at this
        linarith
      rw [hmul, neg_pos]
      exact mul_neg_of_pos_of_neg ht₁ (hderiv_neg_L c hc)
    have hL₂ : 0 < s * reducedL p (y + t₂) := by
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p)
        (lt_add_of_pos_right y ht₂)
        (hcontL.mono (Icc_subset_Icc hy.1.le hz₂_mem.2.le))
        (fun u hu ↦ hasDerivAt_reducedL (p := p)
          (lt_of_le_of_lt ha0 (lt_of_lt_of_le hy.1 hu.1.le))
          (lt_trans (lt_of_lt_of_le (lt_of_le_of_lt hu.2.le hz₂_mem.2) hbC) (yC_lt_one h)).ne)
      rw [hLy, sub_zero] at hc_eq
      have hmul : s * reducedL p (y + t₂) = t₂ * (s * reducedLDeriv p c) := by
        have := congrArg (fun x ↦ s * x) hc_eq
        have hsub : y + t₂ - y = t₂ := by ring
        rw [hsub] at this
        field_simp [ht₂.ne'] at this
        linarith
      rw [hmul]
      exact mul_pos ht₂ (hderiv_pos_R c hc)
    exact ⟨⟨y - t₁, hz₁_mem, hL₁⟩, ⟨y + t₂, hz₂_mem, hL₂⟩⟩
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · simpa using hstep (s := 1) (by simpa using hpos)
  · simpa [neg_pos] using hstep (s := -1) (by linarith)

private theorem same_sign_of_no_roots {p : ModelParams} (h : GeneralAssumptions p)
    {a b : ℝ} (ha0 : 0 ≤ a) (hbC : b ≤ yC p) (hab : a ≤ b)
    (hno : ∀ t ∈ Ioo a b, reducedL p t ≠ 0) (hLa : reducedL p a ≠ 0) (hLb : reducedL p b ≠ 0) :
    0 < reducedL p a * reducedL p b := by
  have hcont : ContinuousOn (reducedL p) (Icc a b) :=
    (continuousOn_reducedL_Icc h).mono (Icc_subset_Icc ha0 hbC)
  by_contra hle
  push Not at hle
  rcases lt_or_gt_of_ne hLa with hLa_neg | hLa_pos
  · have hLb_pos : 0 < reducedL p b := by
      rcases lt_or_gt_of_ne hLb with hLb_neg | hLb_pos
      · exfalso; linarith [mul_pos_of_neg_of_neg hLa_neg hLb_neg]
      · exact hLb_pos
    obtain ⟨r, hr, hLr⟩ := intermediate_value_Icc hab hcont ⟨hLa_neg.le, hLb_pos.le⟩
    exact hno r ⟨lt_of_le_of_ne hr.1 (by rintro rfl; exact hLa hLr),
      lt_of_le_of_ne hr.2 (by rintro rfl; exact hLb hLr)⟩ hLr
  · have hLb_neg : reducedL p b < 0 := by
      rcases lt_or_gt_of_ne hLb with hLb_neg | hLb_pos
      · exact hLb_neg
      · exfalso; linarith [mul_pos hLa_pos hLb_pos]
    obtain ⟨r, hr, hLr⟩ := intermediate_value_Icc' hab hcont ⟨hLb_neg.le, hLa_pos.le⟩
    exact hno r ⟨lt_of_le_of_ne hr.1 (by rintro rfl; exact hLa hLr),
      lt_of_le_of_ne hr.2 (by rintro rfl; exact hLb hLr)⟩ hLr

private theorem sign_mul_across_single_root {p : ModelParams} (h : GeneralAssumptions p)
    {a r b : ℝ} (ha0 : 0 ≤ a) (hbC : b ≤ yC p) (har : a < r) (hrb : r < b)
    (hLr : reducedL p r = 0) (hLa : reducedL p a ≠ 0) (hLb : reducedL p b ≠ 0)
    (honly : ∀ t ∈ Ioo a b, reducedL p t = 0 → t = r)
    (hnondeg : reducedLDeriv p r ≠ 0 ∨ reducedLSecondDeriv p r ≠ 0) :
    (reducedLDeriv p r ≠ 0 → reducedL p a * reducedL p b < 0) ∧
    (reducedLDeriv p r = 0 → 0 < reducedL p a * reducedL p b) := by
  have hnoL : ∀ t ∈ Ioo a r, reducedL p t ≠ 0 := fun t ht hLt ↦ by
    have := honly t ⟨ht.1, lt_trans ht.2 hrb⟩ hLt; linarith [ht.2]
  have hnoR : ∀ t ∈ Ioo r b, reducedL p t ≠ 0 := fun t ht hLt ↦ by
    have := honly t ⟨lt_trans har ht.1, ht.2⟩ hLt; linarith [ht.1]
  have hnear₁ := reducedL_sign_near_simple_root h ha0 hbC ⟨har, hrb⟩ hLr
  constructor
  · intro hL'
    rcases lt_or_gt_of_ne hL' with hL'_neg | hL'_pos
    · obtain ⟨⟨z₁, hz₁, hLz₁⟩, ⟨z₂, hz₂, hLz₂⟩⟩ := hnear₁.2 hL'_neg
      have hs₁ := same_sign_of_no_roots h ha0 ((hz₁.2.trans hrb).le.trans hbC) hz₁.1.le
        (fun t ht ↦ hnoL t ⟨ht.1, lt_trans ht.2 hz₁.2⟩) hLa hLz₁.ne'
      have hs₂ := same_sign_of_no_roots h (ha0.trans (har.trans hz₂.1).le) hbC hz₂.2.le
        (fun t ht ↦ hnoR t ⟨lt_trans hz₂.1 ht.1, ht.2⟩) hLz₂.ne hLb
      have hprod : (reducedL p a * reducedL p z₁) * (reducedL p z₂ * reducedL p b) > 0 :=
        mul_pos hs₁ hs₂
      have hz12 : reducedL p z₁ * reducedL p z₂ < 0 := mul_neg_of_pos_of_neg hLz₁ hLz₂
      nlinarith
    · obtain ⟨⟨z₁, hz₁, hLz₁⟩, ⟨z₂, hz₂, hLz₂⟩⟩ := hnear₁.1 hL'_pos
      have hs₁ := same_sign_of_no_roots h ha0 ((hz₁.2.trans hrb).le.trans hbC) hz₁.1.le
        (fun t ht ↦ hnoL t ⟨ht.1, lt_trans ht.2 hz₁.2⟩) hLa hLz₁.ne
      have hs₂ := same_sign_of_no_roots h (ha0.trans (har.trans hz₂.1).le) hbC hz₂.2.le
        (fun t ht ↦ hnoR t ⟨lt_trans hz₂.1 ht.1, ht.2⟩) hLz₂.ne' hLb
      have hprod : (reducedL p a * reducedL p z₁) * (reducedL p z₂ * reducedL p b) > 0 :=
        mul_pos hs₁ hs₂
      have hz12 : reducedL p z₁ * reducedL p z₂ < 0 := mul_neg_of_neg_of_pos hLz₁ hLz₂
      nlinarith
  · intro hL'
    have hL'' : reducedLSecondDeriv p r ≠ 0 := hnondeg.resolve_left (not_not.mpr hL')
    have hnear₂ := reducedL_sign_near_quad_tangent h ha0 hbC ⟨har, hrb⟩ hLr hL'
    rcases lt_or_gt_of_ne hL'' with hL''_neg | hL''_pos
    · obtain ⟨⟨z₁, hz₁, hLz₁⟩, ⟨z₂, hz₂, hLz₂⟩⟩ := hnear₂.2 hL''_neg
      have hs₁ := same_sign_of_no_roots h ha0 ((hz₁.2.trans hrb).le.trans hbC) hz₁.1.le
        (fun t ht ↦ hnoL t ⟨ht.1, lt_trans ht.2 hz₁.2⟩) hLa hLz₁.ne
      have hs₂ := same_sign_of_no_roots h (ha0.trans (har.trans hz₂.1).le) hbC hz₂.2.le
        (fun t ht ↦ hnoR t ⟨lt_trans hz₂.1 ht.1, ht.2⟩) hLz₂.ne hLb
      have hprod : (reducedL p a * reducedL p z₁) * (reducedL p z₂ * reducedL p b) > 0 :=
        mul_pos hs₁ hs₂
      have hz12 : 0 < reducedL p z₁ * reducedL p z₂ := mul_pos_of_neg_of_neg hLz₁ hLz₂
      nlinarith
    · obtain ⟨⟨z₁, hz₁, hLz₁⟩, ⟨z₂, hz₂, hLz₂⟩⟩ := hnear₂.1 hL''_pos
      have hs₁ := same_sign_of_no_roots h ha0 ((hz₁.2.trans hrb).le.trans hbC) hz₁.1.le
        (fun t ht ↦ hnoL t ⟨ht.1, lt_trans ht.2 hz₁.2⟩) hLa hLz₁.ne'
      have hs₂ := same_sign_of_no_roots h (ha0.trans (har.trans hz₂.1).le) hbC hz₂.2.le
        (fun t ht ↦ hnoR t ⟨lt_trans hz₂.1 ht.1, ht.2⟩) hLz₂.ne' hLb
      have hprod : (reducedL p a * reducedL p z₁) * (reducedL p z₂ * reducedL p b) > 0 :=
        mul_pos hs₁ hs₂
      have hz12 : 0 < reducedL p z₁ * reducedL p z₂ := mul_pos hLz₁ hLz₂
      nlinarith

/-- **Proposition 4.5(c) (sharp simple-root parity)**: Under `(GA)` and `1 < δ < 2`, provided `L`
has no codimension-1 cubic inflection root in `(0, y_C)` (`L(y) = L'(y) = L''(y) = 0`), the set of
simple interior roots `{y ∈ (0, y_C) | L(y) = 0 ∧ L'(y) ≠ 0}` is finite and its cardinality is
even for `g < g₀`, odd for `g₀ < g < g₁`, and even for `g₁ < g`. -/
theorem prop_nonconcave_simple_parity {p : ModelParams} (h : GeneralAssumptions p)
    (hδ1 : 1 < p.δ) (hδ2 : p.δ < 2)
    (hno_inflect : ¬ ∃ y ∈ Ioo (0 : ℝ) (yC p),
      reducedL p y = 0 ∧ reducedLDeriv p y = 0 ∧ reducedLSecondDeriv p y = 0) :
    ∃ hfin : {y ∈ Ioo (0 : ℝ) (yC p) | reducedL p y = 0 ∧ reducedLDeriv p y ≠ 0}.Finite,
      (p.g < g0 p → Even hfin.toFinset.card) ∧
      (g0 p < p.g → p.g < g1 p → Odd hfin.toFinset.card) ∧
      (g1 p < p.g → Even hfin.toFinset.card) := by
  let S : Set ℝ := {y ∈ Ioo (0 : ℝ) (yC p) | reducedL p y = 0}
  let S_sim : Set ℝ := {y ∈ Ioo (0 : ℝ) (yC p) | reducedL p y = 0 ∧ reducedLDeriv p y ≠ 0}
  have hyC_pos : 0 < yC p := yC_pos h
  have hyC_lt1 : yC p < 1 := yC_lt_one h
  have hord := thresholds_ordering h
  have hatMostThree := (prop_nonconcave_atMostThree h hδ1 hδ2).1
  have hcard_le : ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ S → F.card ≤ 3 := by
    intro F hF
    by_contra hgt
    push Not at hgt
    obtain ⟨G, hGF, hG4⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ F.card)
    let e := G.orderIsoOfFin hG4
    have hm : ∀ i : Fin 4, (e i).1 ∈ S := fun i ↦ hF (hGF (e i).2)
    exact hatMostThree (e 0).1 (e 1).1 (e 2).1 (e 3).1 (hm 0).1.1
      (e.strictMono (by decide)) (e.strictMono (by decide)) (e.strictMono (by decide))
      (hm 3).1.2 (hm 0).2 (hm 1).2 (hm 2).2 (hm 3).2
  have hfin_all : S.Finite := by
    by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq 4
    have := hcard_le F hF_sub
    omega
  have hfin : S_sim.Finite := hfin_all.subset fun _ hy ↦ ⟨hy.1, hy.2.1⟩
  have hnondeg : ∀ r ∈ S, reducedLDeriv p r ≠ 0 ∨ reducedLSecondDeriv p r ≠ 0 := by
    intro r hr
    by_cases hr' : reducedLDeriv p r = 0
    · right
      intro hr''
      exact hno_inflect ⟨r, hr.1, hr.2, hr', hr''⟩
    · exact Or.inl hr'
  have hparity_prod :
      reducedL p 0 ≠ 0 → reducedL p (yC p) ≠ 0 →
      ((0 < reducedL p 0 * reducedL p (yC p) → Even hfin.toFinset.card) ∧
       (reducedL p 0 * reducedL p (yC p) < 0 → Odd hfin.toFinset.card)) := by
    intro hL0_ne hLyC_ne
    let sgn : ℝ → ℝ := fun r ↦ if reducedLDeriv p r = 0 then 1 else -1
    have hstep_sgn : ∀ {a r b : ℝ}, 0 ≤ a → b ≤ yC p → a < r → r < b →
        reducedL p r = 0 → reducedL p a ≠ 0 → reducedL p b ≠ 0 →
        (∀ t ∈ Ioo a b, reducedL p t = 0 → t = r) →
        r ∈ S → 0 < sgn r * (reducedL p a * reducedL p b) := by
      intro a r b ha0 hbC har hrb hLr hLa hLb honly hr
      have hs := sign_mul_across_single_root h ha0 hbC har hrb hLr hLa hLb honly (hnondeg r hr)
      dsimp only [sgn]
      split_ifs with h'
      · rw [one_mul]; exact hs.2 h'
      · linarith [hs.1 h']
    have hsgn_prod : ∀ (s : Finset ℝ),
        (∏ r ∈ s, sgn r) = (-1 : ℝ) ^ (s.filter (fun r ↦ reducedLDeriv p r ≠ 0)).card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, Finset.filter_empty, Finset.card_empty, pow_zero]
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.filter_insert]
        dsimp only [sgn]
        have hx_not : x ∉ s.filter (fun r ↦ reducedLDeriv p r ≠ 0) :=
          fun hm ↦ hx (Finset.mem_filter.mp hm).1
        let s_filt := s.filter fun r ↦ reducedLDeriv p r ≠ 0
        by_cases h1 : reducedLDeriv p x = 0
        · have heq1 : (if reducedLDeriv p x = 0 then (1 : ℝ) else -1) = 1 := by
            split_ifs; rfl
          have heq2 : (if reducedLDeriv p x ≠ 0 then insert x s_filt else s_filt) = s_filt := by
            split_ifs
            · contradiction
            · rfl
          rw [heq1, heq2, one_mul, ih]
        · have heq1 : (if reducedLDeriv p x = 0 then (1 : ℝ) else -1) = -1 := by
            split_ifs; rfl
          have heq2 :
              (if reducedLDeriv p x ≠ 0 then insert x s_filt else s_filt) = insert x s_filt := by
            split_ifs with h'
            · rfl
            · exact absurd (not_not.mp h') h1
          rw [heq1, heq2, Finset.card_insert_of_notMem hx_not, pow_succ', ih]
    have hfilter_eq :
        hfin.toFinset = hfin_all.toFinset.filter (fun y ↦ reducedLDeriv p y ≠ 0) := by
      ext y
      simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
      exact ⟨fun hy ↦ ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩, fun hy ↦ ⟨hy.1.1, hy.1.2, hy.2⟩⟩
    have hprod_pos :
        0 < (-1 : ℝ) ^ hfin.toFinset.card * (reducedL p 0 * reducedL p (yC p)) := by
      rw [hfilter_eq, ← hsgn_prod]
      have hgen : ∀ (k : ℕ) (F : Finset ℝ) (a b : ℝ), F.card = k →
          0 ≤ a → a < b → b ≤ yC p →
          reducedL p a ≠ 0 → reducedL p b ≠ 0 →
          (∀ r ∈ F, r ∈ Ioo a b ∧ reducedL p r = 0) →
          (∀ t ∈ Ioo a b, reducedL p t = 0 → t ∈ F) →
          0 < (∏ r ∈ F, sgn r) * (reducedL p a * reducedL p b) := by
        intro k
        induction k with
        | zero =>
          intro F a b hk ha0 hab hbC hLa hLb _ honly
          have hFe : F = ∅ := Finset.card_eq_zero.mp hk
          rw [hFe, Finset.prod_empty, one_mul]
          exact same_sign_of_no_roots h ha0 hbC hab.le
            (fun t ht hLt ↦ by simpa [hFe] using honly t ht hLt) hLa hLb
        | succ n ih =>
          intro F a b hk ha0 hab hbC hLa hLb hF_mem honly
          have hF_ne : F.Nonempty := Finset.card_pos.mp (hk ▸ Nat.succ_pos n)
          let r := F.min' hF_ne
          have hrF : r ∈ F := F.min'_mem hF_ne
          have hr_ab : r ∈ Ioo a b := (hF_mem r hrF).1
          have hLr : reducedL p r = 0 := (hF_mem r hrF).2
          have hrS : r ∈ S := ⟨⟨lt_of_le_of_lt ha0 hr_ab.1, lt_of_lt_of_le hr_ab.2 hbC⟩, hLr⟩
          let F' := F.erase r
          have hF'card : F'.card = n := by
            dsimp [F']
            rw [Finset.card_erase_of_mem hrF, hk, Nat.add_sub_cancel]
          by_cases hF'_empty : F' = ∅
          · have hFe : F = {r} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hrF, fun y hy ↦ by
              by_contra hne
              have : y ∈ F' := Finset.mem_erase.mpr ⟨hne, hy⟩
              simp [hF'_empty] at this⟩
            rw [hFe, Finset.prod_singleton]
            exact hstep_sgn ha0 hbC hr_ab.1 hr_ab.2 hLr hLa hLb
              (fun t ht hLt ↦ by simpa [hFe] using honly t ht hLt) hrS
          · have hF'_ne : F'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF'_empty
            let r₁ := F'.min' hF'_ne
            have hr₁F' : r₁ ∈ F' := F'.min'_mem hF'_ne
            have hr_lt : r < r₁ := lt_of_le_of_ne
              (F.min'_le r₁ (Finset.mem_erase.mp hr₁F').2) (Finset.mem_erase.mp hr₁F').1.symm
            have hr₁_ab : r₁ ∈ Ioo a b := (hF_mem r₁ (Finset.mem_erase.mp hr₁F').2).1
            let m := (r + r₁) / 2
            have hm_r : r < m := by dsimp [m]; linarith
            have hm_r₁ : m < r₁ := by dsimp [m]; linarith
            have hm_ab : m ∈ Ioo a b := ⟨lt_trans hr_ab.1 hm_r, lt_trans hm_r₁ hr₁_ab.2⟩
            have hLm : reducedL p m ≠ 0 := fun hL ↦ by
              have hmF : m ∈ F := honly m hm_ab hL
              by_cases hne : m = r
              · linarith [hm_r]
              · exact absurd (F'.min'_le m (Finset.mem_erase.mpr ⟨hne, hmF⟩)) (not_le.mpr hm_r₁)
            have hsL : 0 < sgn r * (reducedL p a * reducedL p m) :=
              hstep_sgn ha0 (hm_ab.2.le.trans hbC) hr_ab.1 hm_r hLr hLa hLm
                (fun t ht hLt ↦ by
                  have htF : t ∈ F := honly t ⟨ht.1, lt_trans ht.2 hm_ab.2⟩ hLt
                  by_contra hne
                  have := F'.min'_le t (Finset.mem_erase.mpr ⟨hne, htF⟩)
                  linarith [ht.2]) hrS
            have hsR : 0 < (∏ x ∈ F', sgn x) * (reducedL p m * reducedL p b) :=
              ih F' m b hF'card (lt_of_le_of_lt ha0 hm_ab.1).le hm_ab.2 hbC hLm hLb
                (fun x hx ↦ by
                  have hx_ab := (hF_mem x (Finset.mem_erase.mp hx).2).1
                  exact ⟨⟨lt_of_lt_of_le hm_r₁ (F'.min'_le x hx), hx_ab.2⟩,
                    (hF_mem x (Finset.mem_erase.mp hx).2).2⟩)
                (fun t ht hLt ↦ Finset.mem_erase.mpr ⟨by linarith [hm_r, ht.1],
                  honly t ⟨lt_trans hm_ab.1 ht.1, ht.2⟩ hLt⟩)
            have hprod_eq : (∏ x ∈ F, sgn x) = sgn r * ∏ x ∈ F', sgn x :=
              (Finset.mul_prod_erase F sgn hrF).symm
            have hmm : 0 < reducedL p m * reducedL p m := mul_self_pos.mpr hLm
            have hmul : (sgn r * (reducedL p a * reducedL p m)) *
                ((∏ x ∈ F', sgn x) * (reducedL p m * reducedL p b)) =
                ((∏ x ∈ F, sgn x) * (reducedL p a * reducedL p b)) *
                  (reducedL p m * reducedL p m) := by
              rw [hprod_eq]; ring
            exact (mul_pos_iff_of_pos_right hmm).mp (hmul ▸ mul_pos hsL hsR)
      exact hgen hfin_all.toFinset.card hfin_all.toFinset 0 (yC p) rfl le_rfl (yC_pos h) le_rfl
        hL0_ne hLyC_ne
        (fun r hr ↦ (hfin_all.mem_toFinset).mp hr)
        (fun t ht hLt ↦ (hfin_all.mem_toFinset).mpr ⟨ht, hLt⟩)
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · rcases Nat.even_or_odd hfin.toFinset.card with he | ho
      · exact he
      · rw [ho.neg_one_pow] at hprod_pos
        linarith
    · rcases Nat.even_or_odd hfin.toFinset.card with he | ho
      · rw [he.neg_one_pow] at hprod_pos
        linarith
      · exact ho
  refine ⟨hfin, ?_, ?_, ?_⟩
  · intro hg_low
    have hL0 : 0 < reducedL p 0 := by rw [reducedL_zero h]; linarith
    have hLyC : 0 < reducedL p (yC p) := by
      rw [reducedL_yC h]; exact div_pos (sub_pos.mpr hg_low) (sub_pos.mpr hyC_lt1)
    exact (hparity_prod hL0.ne' hLyC.ne').1 (mul_pos hL0 hLyC)
  · intro hg0 hg1
    have hL0 : 0 < reducedL p 0 := by rw [reducedL_zero h]; linarith
    have hLyC : reducedL p (yC p) < 0 := by
      rw [reducedL_yC h]; exact div_neg_of_neg_of_pos (sub_neg.mpr hg0) (sub_pos.mpr hyC_lt1)
    exact (hparity_prod hL0.ne' hLyC.ne).2 (mul_neg_of_pos_of_neg hL0 hLyC)
  · intro hg1
    have hL0 : reducedL p 0 < 0 := by rw [reducedL_zero h]; linarith
    have hLyC : reducedL p (yC p) < 0 := by
      rw [reducedL_yC h]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (lt_trans hord.2.1 hg1)) (sub_pos.mpr hyC_lt1)
    exact (hparity_prod hL0.ne hLyC.ne).1 (mul_pos_of_neg_of_neg hL0 hLyC)

/-- **Proposition 4.5(c)**: Under `(GA)` and `1 < δ < 2`, when all
roots of `L` in `(0, y_C)` are simple, the set of interior roots `{y ∈ (0, y_C) | L(y) = 0}` is
finite and its cardinality is even for `g < g₀`, odd for `g₀ < g < g₁`, and even for `g₁ < g`. -/
theorem prop_nonconcave_parity {p : ModelParams} (h : GeneralAssumptions p)
    (hδ1 : 1 < p.δ) (hδ2 : p.δ < 2)
    (hsimple : ∀ y ∈ Ioo (0 : ℝ) (yC p), reducedL p y = 0 → reducedLDeriv p y ≠ 0) :
    ∃ hfin : {y ∈ Ioo (0 : ℝ) (yC p) | reducedL p y = 0}.Finite,
      (p.g < g0 p → Even hfin.toFinset.card) ∧
      (g0 p < p.g → p.g < g1 p → Odd hfin.toFinset.card) ∧
      (g1 p < p.g → Even hfin.toFinset.card) := by
  have hno_inflect : ¬ ∃ y ∈ Ioo (0 : ℝ) (yC p),
      reducedL p y = 0 ∧ reducedLDeriv p y = 0 ∧ reducedLSecondDeriv p y = 0 := by
    rintro ⟨y, hy, hLy, hL'y, _⟩
    exact hsimple y hy hLy hL'y
  obtain ⟨hfin_sim, hlow, hmid, hhigh⟩ :=
    prop_nonconcave_simple_parity h hδ1 hδ2 hno_inflect
  have hset : {y ∈ Ioo (0 : ℝ) (yC p) | reducedL p y = 0} =
      {y ∈ Ioo (0 : ℝ) (yC p) | reducedL p y = 0 ∧ reducedLDeriv p y ≠ 0} := by
    ext y
    exact ⟨fun hy ↦ ⟨hy.1, hy.2, hsimple y hy.1 hy.2⟩, fun hy ↦ ⟨hy.1, hy.2.1⟩⟩
  have hfin : {y ∈ Ioo (0 : ℝ) (yC p) | reducedL p y = 0}.Finite := by rwa [hset]
  have hcard : hfin.toFinset.card = hfin_sim.toFinset.card := by
    congr 1
    ext y
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, hset]
  refine ⟨hfin, fun hg0 ↦ ?_, fun hg0 hg1 ↦ ?_, fun hg1 ↦ ?_⟩
  · rw [hcard]; exact hlow hg0
  · rw [hcard]; exact hmid hg0 hg1
  · rw [hcard]; exact hhigh hg1

/-- **Counterexample to unguarded Proposition 4.5(c) (`june.tex`, lines 710--732)**: Under
`(GA)` and `1 < δ < 2`, a codimension-1 cubic inflection root `L(y₀) = L'(y₀) = L''(y₀) = 0`
can occur in the intermediate regime `g₀ < g < g₁` (explicitly at `δ = 3/2`, `y₀ = 1/9`),
where `L` changes sign across the single non-simple root `y₀`, leaving `0` (an even number of)
simple interior equilibria rather than an odd number. -/
theorem prop_nonconcave_parity_counterexample_inflection :
    ∃ p : ModelParams,
      GeneralAssumptions p ∧ 1 < p.δ ∧ p.δ < 2 ∧ g0 p < p.g ∧ p.g < g1 p ∧
      (1 / 9 : ℝ) ∈ Ioo (0 : ℝ) (yC p) ∧
      reducedL p (1 / 9) = 0 ∧
      reducedLDeriv p (1 / 9) = 0 ∧
      reducedLSecondDeriv p (1 / 9) = 0 ∧
      {y ∈ Ioo (0 : ℝ) (yC p) | reducedL p y = 0 ∧ reducedLDeriv p y ≠ 0} = ∅ := by
  let p : ModelParams :=
    { a := 1 / 2
      b := 31 / 100
      γ := 4 / 5
      g := 64 / 6561
      n := 53033 / 109350
      m₀ := 1 / 1000
      d := 1 / 80
      δ := 3 / 2 }
  have hGA : GeneralAssumptions p := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [p], ?_⟩
    rw [lt_min_iff]
    refine ⟨by norm_num [p], ?_⟩
    have hden_pos : 0 < Real.sqrt (2 * (p.γ - p.a)) :=
      Real.sqrt_pos.mpr (by norm_num [p])
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]
    have h1 : (p.m₀ + p.d) * Real.sqrt (2 * (p.γ - p.a)) =
        Real.sqrt ((p.m₀ + p.d) ^ 2 * (2 * (p.γ - p.a))) := by
      conv_lhs => rw [← Real.sqrt_sq (by norm_num [p] : (0 : ℝ) ≤ p.m₀ + p.d)]
      exact (Real.sqrt_mul (by positivity) _).symm
    have h2 : p.b * Real.sqrt (p.γ * (p.a + p.m₀) / (p.a + p.b) - p.n) =
        Real.sqrt (p.b ^ 2 * (p.γ * (p.a + p.m₀) / (p.a + p.b) - p.n)) := by
      conv_lhs => arg 1; rw [← Real.sqrt_sq (by norm_num [p] : (0 : ℝ) ≤ p.b)]
      exact (Real.sqrt_mul (by norm_num [p]) _).symm
    rw [h1, h2]
    exact Real.sqrt_lt_sqrt (by norm_num [p]) (by norm_num [p])
  have hrpow12 : (1 / 9 : ℝ) ^ (1 / 2 : ℝ) = 1 / 3 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hrpow32 : (1 / 9 : ℝ) ^ (3 / 2 : ℝ) = 1 / 27 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, hrpow12]
    norm_num
  have hrpowm12 : (1 / 9 : ℝ) ^ (3 / 2 - 2 : ℝ) = 3 := by
    rw [show (3 / 2 - 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      hrpow12]
    norm_num
  have hyC_gt : (1 / 9 : ℝ) < yC p := by
    have hH_lt : coralSlopeAux p (1 / 9) < coralSlopeAux p (yC p) := by
      rw [yC_spec hGA]
      simp only [coralSlopeAux_apply, p]
      rw [hrpow32]
      norm_num
    by_contra hle
    push Not at hle
    have hge := (strictMonoOn_coralSlopeAux hGA.b_pos hGA.d_pos hGA.δ_pos).monotoneOn
      (yC_pos hGA).le (by norm_num) hle
    linarith
  have hy₀_mem : (1 / 9 : ℝ) ∈ Ioo (0 : ℝ) (yC p) := ⟨by norm_num, hyC_gt⟩
  have hL0_eq : reducedL p (1 / 9) = 0 := by
    simp only [reducedL_apply, p]
    rw [hrpow32]
    norm_num
  have hL'0_eq : reducedLDeriv p (1 / 9) = 0 := by
    simp only [reducedLDeriv_apply, p]
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, hrpow12]
    norm_num
  have hL''0_eq : reducedLSecondDeriv p (1 / 9) = 0 := by
    simp only [reducedLSecondDeriv_apply, p]
    rw [hrpowm12]
    norm_num
  have htG'0 : deriv (tildeG p) (1 / 9) = 0 := by
    rw [(hasDerivAt_tildeG (p := p) hy₀_mem.1 (lt_trans hy₀_mem.2 (yC_lt_one hGA)).ne).deriv,
      hL'0_eq, hL0_eq, mul_zero, sub_zero]
  have htG''0 : tildeGSecondDeriv p (1 / 9) = 0 := by
    rw [tildeGSecondDeriv_apply, hL''0_eq, hL'0_eq]
    ring
  have hshape := lem_shape_nonconcave hGA (by norm_num [p]) (by norm_num [p])
  have hyC_lt1 : yC p < 1 := yC_lt_one hGA
  have htG''_anti : StrictAntiOn (tildeGSecondDeriv p) (Ioo (0 : ℝ) (yC p)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (yC p)) ?_ ?_
    · intro y hy
      exact (hasDerivAt_tildeGSecondDeriv (p := p) hy.1
        (lt_trans hy.2 hyC_lt1).ne).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioo] at hy
      rw [(hasDerivAt_tildeGSecondDeriv (p := p) hy.1 (lt_trans hy.2 hyC_lt1).ne).deriv]
      exact (hshape.1 y hy).2
  have htG'_neg :
      ∀ y ∈ Ioo (0 : ℝ) (yC p), y ≠ (1 / 9 : ℝ) → deriv (tildeG p) y < 0 := by
    intro y hy hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : StrictMonoOn (deriv (tildeG p)) (Icc y (1 / 9)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
        · intro z hz
          have hz_ioo : z ∈ Ioo (0 : ℝ) (yC p) :=
            ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hy₀_mem.2⟩
          exact (hasDerivAt_deriv_tildeG (p := p) hz_ioo.1
            (lt_trans hz_ioo.2 hyC_lt1).ne).continuousAt.continuousWithinAt
        · intro z hz
          rw [interior_Icc] at hz
          have hz_ioo : z ∈ Ioo (0 : ℝ) (yC p) :=
            ⟨lt_trans hy.1 hz.1, lt_trans hz.2 hy₀_mem.2⟩
          rw [(hasDerivAt_deriv_tildeG (p := p) hz_ioo.1 (lt_trans hz_ioo.2 hyC_lt1).ne).deriv,
            ← htG''0]
          exact htG''_anti hz_ioo hy₀_mem hz.2
      rw [← htG'0]
      exact hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    · have hanti : StrictAntiOn (deriv (tildeG p)) (Icc (1 / 9) y) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
        · intro z hz
          have hz_ioo : z ∈ Ioo (0 : ℝ) (yC p) :=
            ⟨lt_of_lt_of_le hy₀_mem.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
          exact (hasDerivAt_deriv_tildeG (p := p) hz_ioo.1
            (lt_trans hz_ioo.2 hyC_lt1).ne).continuousAt.continuousWithinAt
        · intro z hz
          rw [interior_Icc] at hz
          have hz_ioo : z ∈ Ioo (0 : ℝ) (yC p) :=
            ⟨lt_trans hy₀_mem.1 hz.1, lt_trans hz.2 hy.2⟩
          rw [(hasDerivAt_deriv_tildeG (p := p) hz_ioo.1 (lt_trans hz_ioo.2 hyC_lt1).ne).deriv,
            ← htG''0]
          exact htG''_anti hy₀_mem hz_ioo hz.1
      rw [← htG'0]
      exact hanti (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
  have htG_antiL : StrictAntiOn (tildeG p) (Icc (0 : ℝ) (1 / 9)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((continuousOn_tildeG_Icc hGA).mono (Icc_subset_Icc_right hy₀_mem.2.le)) fun y hy ↦ ?_
    rw [interior_Icc] at hy
    exact htG'_neg y ⟨hy.1, lt_trans hy.2 hy₀_mem.2⟩ hy.2.ne
  have htG_antiR : StrictAntiOn (tildeG p) (Icc (1 / 9 : ℝ) (yC p)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((continuousOn_tildeG_Icc hGA).mono (Icc_subset_Icc_left hy₀_mem.1.le)) fun y hy ↦ ?_
    rw [interior_Icc] at hy
    exact htG'_neg y ⟨lt_trans hy₀_mem.1 hy.1, hy.2⟩ hy.1.ne'
  have htG_anti : StrictAntiOn (tildeG p) (Icc (0 : ℝ) (yC p)) := by
    intro a ha b hb hab
    rcases le_or_gt b (1 / 9 : ℝ) with hb_le | hb_gt
    · exact htG_antiL ⟨ha.1, le_trans hab.le hb_le⟩ ⟨hb.1, hb_le⟩ hab
    · rcases le_or_gt (1 / 9 : ℝ) a with ha_ge | ha_lt
      · exact htG_antiR ⟨ha_ge, ha.2⟩ ⟨le_trans ha_ge hab.le, hb.2⟩ hab
      · exact lt_trans
          (htG_antiR ⟨le_rfl, hy₀_mem.2.le⟩ ⟨hb_gt.le, hb.2⟩ hb_gt)
          (htG_antiL ⟨ha.1, ha_lt.le⟩ ⟨hy₀_mem.1.le, le_rfl⟩ ha_lt)
  have htG_at : tildeG p (1 / 9) = p.g := by
    have hdiv := hL0_eq
    rw [reducedL_eq_tildeG_div p (by norm_num), div_eq_zero_iff] at hdiv
    exact sub_eq_zero.mp (hdiv.resolve_right (by norm_num))
  have hg0_lt : g0 p < p.g := by
    rw [← tildeG_yC hGA, ← htG_at]
    exact htG_anti ⟨hy₀_mem.1.le, hy₀_mem.2.le⟩
      (right_mem_Icc.mpr (yC_pos hGA).le) hy₀_mem.2
  have hg_lt_g1 : p.g < g1 p := by
    rw [← tildeG_zero hGA, ← htG_at]
    exact htG_anti (left_mem_Icc.mpr (yC_pos hGA).le)
      ⟨hy₀_mem.1.le, hy₀_mem.2.le⟩ hy₀_mem.1
  refine ⟨p, hGA, by norm_num [p], by norm_num [p], hg0_lt, hg_lt_g1, hy₀_mem, hL0_eq, hL'0_eq,
    hL''0_eq, ?_⟩
  ext y
  simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and, not_not]
  intro hy hLy
  have h1y : 1 - y ≠ 0 := (sub_pos.mpr (lt_trans hy.2 hyC_lt1)).ne'
  rw [reducedL_eq_tildeG_div p (lt_trans hy.2 hyC_lt1).ne, div_eq_zero_iff] at hLy
  have htG_eq : tildeG p y = tildeG p (1 / 9) := by
    rw [htG_at]; exact sub_eq_zero.mp (hLy.resolve_right h1y)
  have heq : y = 1 / 9 :=
    htG_anti.injOn ⟨hy.1.le, hy.2.le⟩ ⟨hy₀_mem.1.le, hy₀_mem.2.le⟩ htG_eq
  rw [heq, hL'0_eq]

/-- **Proposition 4.5 (bundled statement)**: Combines parts (a), (b),
and (c) for the non-concave regime `1 < δ < 2`. -/
theorem prop_nonconcave {p : ModelParams} (h : GeneralAssumptions p)
    (hδ1 : 1 < p.δ) (hδ2 : p.δ < 2) :
    ((∀ y₁ y₂ y₃ y₄ : ℝ,
        0 < y₁ → y₁ < y₂ → y₂ < y₃ → y₃ < y₄ → y₄ < yC p →
        reducedL p y₁ = 0 → reducedL p y₂ = 0 → reducedL p y₃ = 0 → reducedL p y₄ = 0 → False) ∧
      (∀ {yStar : ℝ}, yStar ∈ Ioo (0 : ℝ) (yC p) → reducedL p yStar = 0 →
        (0 < reducedLDeriv p yStar →
          IsStableNode p (coralNullcline p yStar, yStar) ∧
            ODE.IsLocallyAsymptoticallyStable (planarField p) (coralNullcline p yStar, yStar)) ∧
        (reducedLDeriv p yStar < 0 →
          IsSaddle p (coralNullcline p yStar, yStar) ∧
            ¬ ODE.IsLyapunovStable (planarField p) (coralNullcline p yStar, yStar)))) ∧
    (g1 p < p.g →
      (∀ y₁ y₂ y₃ : ℝ,
        0 < y₁ → y₁ < y₂ → y₂ < y₃ → y₃ < yC p →
        reducedL p y₁ = 0 → reducedL p y₂ = 0 → reducedL p y₃ = 0 → False) ∧
      (∀ y₁ y₂ : ℝ,
        0 < y₁ → y₁ < y₂ → y₂ < yC p →
        reducedL p y₁ = 0 → reducedL p y₂ = 0 →
        IsStableNode p (coralNullcline p y₁, y₁) ∧
          ODE.IsLocallyAsymptoticallyStable (planarField p) (coralNullcline p y₁, y₁) ∧
          IsSaddle p (coralNullcline p y₂, y₂) ∧
          ¬ ODE.IsLyapunovStable (planarField p) (coralNullcline p y₂, y₂))) ∧
    ((¬ ∃ y ∈ Ioo (0 : ℝ) (yC p),
        reducedL p y = 0 ∧ reducedLDeriv p y = 0 ∧ reducedLSecondDeriv p y = 0) →
      ∃ hfin : {y ∈ Ioo (0 : ℝ) (yC p) | reducedL p y = 0 ∧ reducedLDeriv p y ≠ 0}.Finite,
        (p.g < g0 p → Even hfin.toFinset.card) ∧
        (g0 p < p.g → p.g < g1 p → Odd hfin.toFinset.card) ∧
        (g1 p < p.g → Even hfin.toFinset.card)) :=
  ⟨prop_nonconcave_atMostThree h hδ1 hδ2,
   prop_nonconcave_highGrazing h hδ1 hδ2,
   prop_nonconcave_simple_parity h hδ1 hδ2⟩

/-! ### 3. Monotone Profile Remark (Remark 4.6) -/

/-- **Remark 4.6**: Under `(GA)`, if `g̃` is monotone on `[0, y_C]`
(either `MonotoneOn` or `AntitoneOn`), then `g̃` is necessarily antitone on `[0, y_C]`,
`g⋆ = g₁`, and `L` has at most one root in `(0, y_C)`. -/
theorem rem_nonconcave_monotone_tildeG {p : ModelParams} (h : GeneralAssumptions p)
    (hmono : MonotoneOn (tildeG p) (Icc 0 (yC p)) ∨ AntitoneOn (tildeG p) (Icc 0 (yC p))) :
    AntitoneOn (tildeG p) (Icc 0 (yC p)) ∧
      gStar p = g1 p ∧
      (∀ y₁ y₂ : ℝ,
        y₁ ∈ Ioo (0 : ℝ) (yC p) → y₂ ∈ Ioo (0 : ℝ) (yC p) →
        reducedL p y₁ = 0 → reducedL p y₂ = 0 → y₁ = y₂) := by
  have hyC_pos : 0 < yC p := yC_pos h
  have hyC_lt1 : yC p < 1 := yC_lt_one h
  have hord := thresholds_ordering h
  have hanti : AntitoneOn (tildeG p) (Icc 0 (yC p)) := by
    rcases hmono with hinc | hdec
    · exfalso
      have hle := hinc (left_mem_Icc.mpr hyC_pos.le) (right_mem_Icc.mpr hyC_pos.le) hyC_pos.le
      rw [tildeG_zero h, tildeG_yC h] at hle
      linarith [hord.2.1]
    · exact hdec
  have hgStar : gStar p = g1 p := by
    rw [gStar_def]
    refine IsGreatest.csSup_eq ⟨⟨0, left_mem_Icc.mpr hyC_pos.le, tildeG_zero h⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← tildeG_zero h]
    exact hanti (left_mem_Icc.mpr hyC_pos.le) hy hy.1
  refine ⟨hanti, hgStar, fun y₁ y₂ hy₁ hy₂ hL₁ hL₂ ↦ ?_⟩
  by_contra hne
  wlog hlt : y₁ < y₂ generalizing y₁ y₂
  · exact this y₂ y₁ hy₂ hy₁ hL₂ hL₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hg_y₁ : tildeG p y₁ = p.g := by
    have h1y : 1 - y₁ ≠ 0 := sub_ne_zero.mpr (lt_trans hy₁.2 hyC_lt1).ne'
    rw [reducedL_eq_tildeG_div p (lt_trans hy₁.2 hyC_lt1).ne, div_eq_zero_iff] at hL₁
    rcases hL₁ with hnum | hden
    · exact sub_eq_zero.mp hnum
    · exact False.elim (h1y hden)
  have hg_y₂ : tildeG p y₂ = p.g := by
    have h1y : 1 - y₂ ≠ 0 := sub_ne_zero.mpr (lt_trans hy₂.2 hyC_lt1).ne'
    rw [reducedL_eq_tildeG_div p (lt_trans hy₂.2 hyC_lt1).ne, div_eq_zero_iff] at hL₂
    rcases hL₂ with hnum | hden
    · exact sub_eq_zero.mp hnum
    · exact False.elim (h1y hden)
  have hconst : ∀ y ∈ Ioo y₁ y₂, tildeG p y = p.g := by
    intro y hy
    have hy_icc : y ∈ Icc 0 (yC p) := ⟨by linarith [hy₁.1, hy.1], by linarith [hy.2, hy₂.2]⟩
    have hle₁ := hanti ⟨hy₁.1.le, hy₁.2.le⟩ hy_icc hy.1.le
    have hle₂ := hanti hy_icc ⟨hy₂.1.le, hy₂.2.le⟩ hy.2.le
    linarith
  have h2_zero : ∀ y ∈ Ioo y₁ y₂, tildeGSecondDeriv p y = 0 := by
    intro y hy
    have hy0 : 0 < y := lt_trans hy₁.1 hy.1
    have hy1 : y ≠ 1 := (lt_trans (lt_trans hy.2 hy₂.2) hyC_lt1).ne
    have hd₁_eq : deriv (tildeG p) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
      have hevt : tildeG p =ᶠ[𝓝 t] fun _ ↦ p.g := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact hconst s hs
      rw [hevt.deriv_eq, deriv_const]
    have hd₂ := (hasDerivAt_deriv_tildeG (p := p) hy0 hy1).deriv
    rw [hd₁_eq.deriv_eq, deriv_const] at hd₂
    exact hd₂.symm
  by_cases hδ1 : p.δ = 1
  · let ym : ℝ := (y₁ + y₂) / 2
    have hym : ym ∈ Ioo y₁ y₂ := by dsimp [ym]; constructor <;> linarith
    have h2m := h2_zero ym hym
    have h2_formula :
        tildeGSecondDeriv p ym = -2 * (p.γ * (p.b + p.d) / (p.a + p.b) + p.a - p.γ) := by
      simp only [tildeGSecondDeriv_apply, reducedLSecondDeriv_apply,
        reducedLDeriv_apply, hδ1, sub_self, mul_zero, zero_mul, zero_div, zero_sub,
        Real.rpow_zero, mul_one]
      have h1ym : 1 - ym ≠ 0 := by linarith [hym.2, hy₂.2, hyC_lt1]
      field_simp [h1ym]
      ring
    rw [h2_formula] at h2m
    have hA_zero : p.γ * (p.b + p.d) / (p.a + p.b) + p.a - p.γ = 0 := by linarith
    have hg_lin : ∀ y : ℝ, tildeG p y = (1 - y) * g1 p := fun y ↦ by
      have hexp :
          tildeG p y =
            (1 - y) * (g1 p + (p.γ * (p.b + p.d) / (p.a + p.b) + p.a - p.γ) * y) := by
        simp only [tildeG_apply, g1_apply, hδ1, Real.rpow_one]
        ring
      rw [hexp, hA_zero, zero_mul, add_zero]
    have hg1_pos : 0 < g1 p := hord.1.trans hord.2.1
    have h12_eq : (1 - y₁) * g1 p = (1 - y₂) * g1 p := by
      rw [← hg_lin y₁, ← hg_lin y₂, hg_y₁, hg_y₂]
    have hy12 : y₁ = y₂ := by
      have := mul_right_cancel₀ hg1_pos.ne' h12_eq
      linarith
    exact hne hy12
  · have h3_zero : ∀ y ∈ Ioo y₁ y₂, tildeGThirdDeriv p y = 0 := by
      intro y hy
      have hy0 : 0 < y := lt_trans hy₁.1 hy.1
      have hy1 : y ≠ 1 := (lt_trans (lt_trans hy.2 hy₂.2) hyC_lt1).ne
      have hd₂_eq : tildeGSecondDeriv p =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
        exact h2_zero t ht
      have hd₃ := (hasDerivAt_tildeGSecondDeriv (p := p) hy0 hy1).deriv
      rw [hd₂_eq.deriv_eq, deriv_const] at hd₃
      exact hd₃.symm
    let z₁ : ℝ := (2 * y₁ + y₂) / 3
    let z₂ : ℝ := (y₁ + 2 * y₂) / 3
    have hz₁ : z₁ ∈ Ioo y₁ y₂ := by dsimp [z₁]; constructor <;> linarith
    have hz₂ : z₂ ∈ Ioo y₁ y₂ := by dsimp [z₂]; constructor <;> linarith
    have h3z₁ := h3_zero z₁ hz₁
    have h3z₂ := h3_zero z₂ hz₂
    simp only [tildeGThirdDeriv_apply, mul_eq_zero] at h3z₁ h3z₂
    have hpref_ne : p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) ≠ 0 := by
      apply div_ne_zero _ h.a_add_b_pos.ne'
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h.γ_pos.ne' h.δ_pos.ne')
        (sub_ne_zero.mpr hδ1)) h.d_pos.ne'
    have hrpow₁_ne : z₁ ^ (p.δ - 3) ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_trans hy₁.1 hz₁.1) _).ne'
    have hrpow₂_ne : z₂ ^ (p.δ - 3) ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_trans hy₁.1 hz₂.1) _).ne'
    have hbrac₁ : (p.δ - 2) - (p.δ + 1) * z₁ = 0 :=
      h3z₁.resolve_left (by simp [hpref_ne, hrpow₁_ne])
    have hbrac₂ : (p.δ - 2) - (p.δ + 1) * z₂ = 0 :=
      h3z₂.resolve_left (by simp [hpref_ne, hrpow₂_ne])
    have hδ_pos1 : 0 < p.δ + 1 := by linarith [h.δ_pos]
    have hz_eq : z₁ = z₂ := by
      have : (p.δ + 1) * z₁ = (p.δ + 1) * z₂ := by linarith
      exact mul_left_cancel₀ hδ_pos1.ne' this
    dsimp [z₁, z₂] at hz_eq
    linarith

end

end Papers.arxiv_2606_14955
