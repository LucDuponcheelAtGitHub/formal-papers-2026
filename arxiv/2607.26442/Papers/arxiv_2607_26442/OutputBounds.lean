module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Velimir Todorovski, Kwang Hak Kim,
   Alessandro Astolfi, Miroslav Krstic, "Global Exponential Stabilization of the Kinematic
   Bicycle Model of a Car in Polar Coordinates", arXiv:2607.26442 (v2),
   https://arxiv.org/abs/2607.26442. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26442.NormalizedStability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Explicit Bounds and Proposition 1 (Uniform Global Exponential Output Stability)

Formalizes the explicit constants and Section 4.2 of *Global Exponential Stabilization of the
Kinematic Bicycle Model of a Car in Polar Coordinates* (`arXiv:2607.26442v2`):

1. **Explicit Proposition 1 constants & pointwise polynomial bounds**: `C̲` (`(38)`),
   `C = 8 C̲` (`(28)`, `(39)`), `C̃_φ` (`(40)`), `C_φ = 32 C̃_φ` (`(29)`, `(42)`), `C̃_α` (`(41)`),
   `C_a = 512 C̃_α` (`(30)`, `(43)`), and pointwise bounds on
   `|normalizedToPolar k₁ k₂ Θ|_{\mathcal{S}}`, `|closedLoopSteering L k₁ k₂ k₃ Θ|`, and
   `|closedLoopAccel L k₁ k₂ k₃ k₄ Θ|`.
2. **Proposition 1 (`polar_output_exp_stability`)**: uniform global exponential output stability of
   `(ρ, δ, γ, v)` and exponential decay of `φ(t)` and `a(t)` on $\mathcal{S}$.
3. **Remark 2**: norm blow-up witness `q₀ = (ε, 1, 0, 0)`, small control property (`φ → 0`,
   `a → 0` as `Θ → 0`), and large transient velocity bound for `q₀ = (ε, 0, 0, v₀)`.

## Main declarations

- `Papers.arxiv_2607_26442.polarOutputConstBase`,
  `Papers.arxiv_2607_26442.polarOutputConst`,
  `Papers.arxiv_2607_26442.steeringConstBase`,
  `Papers.arxiv_2607_26442.steeringConst`,
  `Papers.arxiv_2607_26442.accelConstBase`,
  `Papers.arxiv_2607_26442.accelConst`: explicit Proposition 1 constants.
- `Papers.arxiv_2607_26442.polarStateNorm_normalizedToPolar_le`,
  `Papers.arxiv_2607_26442.abs_closedLoopSteering_le`,
  `Papers.arxiv_2607_26442.abs_closedLoopAccel_le`: pointwise polynomial bounds `(38)`,
  `(40)`, `(41)`.
- `Papers.arxiv_2607_26442.polar_output_exp_stability_explicit`,
  `Papers.arxiv_2607_26442.polar_output_exp_stability`: Proposition 1 (`(28)`–`(30)`).
- `Papers.arxiv_2607_26442.normalized_norm_blowup_witness`,
  `Papers.arxiv_2607_26442.closedLoopSteering_tendsto_zero`,
  `Papers.arxiv_2607_26442.closedLoopAccel_tendsto_zero`,
  `Papers.arxiv_2607_26442.normalized_velocity_large_transient`: Remark 2 witnesses.

## Source correspondence

- Source: `CDC_Bicycle_Version2.tex` (`arXiv:2607.26442v2`),
  Section 4.2:
  - ,  `(28)`,  `(29)`,
     `(30)`: `polar_output_exp_stability_explicit`,
    `polar_output_exp_stability`.
  - Remark 2: `normalized_norm_blowup_witness`, `closedLoopSteering_tendsto_zero`,
    `closedLoopAccel_tendsto_zero`, `normalized_velocity_large_transient`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_26442

open Filter Metric Set Topology

/-! ### Explicit Constants and Pointwise Bounds for Proposition 1 -/

section PointwiseBounds

/-- Base constant `C̲ = 2 * max(1 + k₁, max(3 + k₂, k₁ * k₂))` of `(38)`. -/
noncomputable def polarOutputConstBase (k₁ k₂ : ℝ) : ℝ :=
  2 * max (1 + k₁) (max (3 + k₂) (k₁ * k₂))

/-- Definitional unfolding of `polarOutputConstBase`. -/
theorem polarOutputConstBase_def (k₁ k₂ : ℝ) :
    polarOutputConstBase k₁ k₂ = 2 * max (1 + k₁) (max (3 + k₂) (k₁ * k₂)) := rfl

/-- Explicit output bound constant `C = 8 * C̲` of `(28)` and `(39)`. -/
noncomputable def polarOutputConst (k₁ k₂ : ℝ) : ℝ :=
  8 * polarOutputConstBase k₁ k₂

/-- Definitional unfolding of `polarOutputConst`. -/
theorem polarOutputConst_def (k₁ k₂ : ℝ) :
    polarOutputConst k₁ k₂ = 8 * polarOutputConstBase k₁ k₂ := rfl

/-- Base steering bound constant `C̃_φ = L * (k₃ / k₁ + 6 + 5 k₂ + k₂^2 + (3 + 2 k₂ + k₂^2) / k₁)`
of `(40)`. -/
noncomputable def steeringConstBase (L k₁ k₂ k₃ : ℝ) : ℝ :=
  L * (k₃ / k₁ + 6 + 5 * k₂ + k₂ ^ 2 + (3 + 2 * k₂ + k₂ ^ 2) / k₁)

/-- Definitional unfolding of `steeringConstBase`. -/
theorem steeringConstBase_def (L k₁ k₂ k₃ : ℝ) :
    steeringConstBase L k₁ k₂ k₃ =
      L * (k₃ / k₁ + 6 + 5 * k₂ + k₂ ^ 2 + (3 + 2 * k₂ + k₂ ^ 2) / k₁) := rfl

/-- Explicit steering bound constant `C_φ = 32 * C̃_φ` of `(29)` and `(42)`. -/
noncomputable def steeringConst (L k₁ k₂ k₃ : ℝ) : ℝ :=
  32 * steeringConstBase L k₁ k₂ k₃

/-- Definitional unfolding of `steeringConst`. -/
theorem steeringConst_def (L k₁ k₂ k₃ : ℝ) :
    steeringConst L k₁ k₂ k₃ = 32 * steeringConstBase L k₁ k₂ k₃ := rfl

/-- Base acceleration bound constant `C̃_α` of `(41)`. -/
noncomputable def accelConstBase (L k₁ k₂ k₃ k₄ : ℝ) : ℝ :=
  2 * k₄ + 2 * k₂ + 8 + 2 * k₁ + k₁ * k₂ +
    4 * (steeringConstBase L k₁ k₂ k₃ / L) +
    2 * k₁ * (1 + k₁ + k₁ * k₂) * (2 + k₂ + k₂ ^ 2 + 3 * k₂ ^ 3)

/-- Definitional unfolding of `accelConstBase`. -/
theorem accelConstBase_def (L k₁ k₂ k₃ k₄ : ℝ) :
    accelConstBase L k₁ k₂ k₃ k₄ =
      2 * k₄ + 2 * k₂ + 8 + 2 * k₁ + k₁ * k₂ +
        4 * (steeringConstBase L k₁ k₂ k₃ / L) +
        2 * k₁ * (1 + k₁ + k₁ * k₂) * (2 + k₂ + k₂ ^ 2 + 3 * k₂ ^ 3) := rfl

/-- Explicit acceleration bound constant `C_a = 512 * C̃_α` of `(30)` and `(43)`. -/
noncomputable def accelConst (L k₁ k₂ k₃ k₄ : ℝ) : ℝ :=
  512 * accelConstBase L k₁ k₂ k₃ k₄

/-- Definitional unfolding of `accelConst`. -/
theorem accelConst_def (L k₁ k₂ k₃ k₄ : ℝ) :
    accelConst L k₁ k₂ k₃ k₄ = 512 * accelConstBase L k₁ k₂ k₃ k₄ := rfl

/-- Positivity of `polarOutputConst` whenever `0 < k₁`. -/
theorem polarOutputConst_pos {k₁ : ℝ} (k₂ : ℝ) (hk₁ : 0 < k₁) :
    0 < polarOutputConst k₁ k₂ := by
  rw [polarOutputConst, polarOutputConstBase]
  have h1 : 0 < 1 + k₁ := by linarith
  have hmax : 0 < max (1 + k₁) (max (3 + k₂) (k₁ * k₂)) := lt_of_lt_of_le h1 (le_max_left _ _)
  linarith

/-- Positivity of `steeringConst` whenever `0 < L`, `0 < k₁`, `1 < k₂`, `0 < k₃`. -/
theorem steeringConst_pos {L k₁ k₂ k₃ : ℝ} (hL : 0 < L) (hk₁ : 0 < k₁) (hk₂ : 1 < k₂)
    (hk₃ : 0 < k₃) : 0 < steeringConst L k₁ k₂ k₃ := by
  rw [steeringConst, steeringConstBase]
  have hnum : 0 < k₃ / k₁ + 6 + 5 * k₂ + k₂ ^ 2 + (3 + 2 * k₂ + k₂ ^ 2) / k₁ := by positivity
  exact mul_pos (by norm_num) (mul_pos hL hnum)

/-- Positivity of `accelConst` whenever `L ≠ 0`, `0 < k₁`, `1 < k₂`, `0 < k₃`, `0 < k₄`. -/
theorem accelConst_pos {L k₁ k₂ k₃ k₄ : ℝ} (hL : L ≠ 0) (hk₁ : 0 < k₁) (hk₂ : 1 < k₂)
    (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) : 0 < accelConst L k₁ k₂ k₃ k₄ := by
  rw [accelConst, accelConstBase, steeringConstBase, mul_div_cancel_left₀ _ hL]
  have h1 : 0 < k₃ / k₁ + 6 + 5 * k₂ + k₂ ^ 2 + (3 + 2 * k₂ + k₂ ^ 2) / k₁ := by positivity
  have h2 : 0 < 2 * k₁ * (1 + k₁ + k₁ * k₂) * (2 + k₂ + k₂ ^ 2 + 3 * k₂ ^ 3) := by positivity
  have h3 : 0 < k₁ * k₂ := mul_pos hk₁ (by linarith)
  linarith

private lemma abs_arctan_le_abs (s : ℝ) : |Real.arctan s| ≤ |s| := by
  have hd : ∀ x ∈ Set.univ, HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := fun x _ ↦
    Real.hasDerivAt_arctan x
  have hnorm : ∀ x ∈ (Set.univ : Set ℝ), ‖1 / (1 + x ^ 2)‖ ≤ 1 := fun x _ ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity)
  have hmv := (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hd x hx).hasDerivWithinAt) hnorm (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
  simpa only [Real.arctan_zero, sub_zero, Real.norm_eq_abs, one_mul] using hmv

private lemma abs_delta_le {Θ : ℝ × ℝ × ℝ × ℝ} (hρ : 0 ≤ Θ.1) :
    |Θ.1 * Θ.2.1| ≤ polarStateNorm Θ ^ 2 := by
  have hc := coords_le_polarStateNorm hρ
  rw [abs_mul, abs_of_nonneg hρ, sq]
  exact mul_le_mul hc.1 hc.2.1 (abs_nonneg _) (polarStateNorm_nonneg hρ)

private lemma abs_gamma_le {k₂ : ℝ} (hk₂ : 0 ≤ k₂) {Θ : ℝ × ℝ × ℝ × ℝ} (hρ : 0 ≤ Θ.1) :
    |gammaOfNormalized k₂ Θ| ≤ (1 + k₂) * polarStateNorm Θ ^ 2 := by
  have hc := coords_le_polarStateNorm hρ
  have hρn : 0 ≤ polarStateNorm Θ := polarStateNorm_nonneg hρ
  have h1 : |Θ.1 * Θ.2.2.1| ≤ polarStateNorm Θ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hρ, sq]
    exact mul_le_mul hc.1 hc.2.2.1 (abs_nonneg _) hρn
  have h2 : |Real.arctan (k₂ * Θ.1 * Θ.2.1)| ≤ k₂ * polarStateNorm Θ ^ 2 := by
    calc |Real.arctan (k₂ * Θ.1 * Θ.2.1)|
        ≤ |k₂ * Θ.1 * Θ.2.1| := abs_arctan_le_abs _
      _ = k₂ * |Θ.1 * Θ.2.1| := by
          rw [mul_assoc, abs_mul, abs_of_nonneg hk₂]
      _ ≤ k₂ * polarStateNorm Θ ^ 2 := mul_le_mul_of_nonneg_left (abs_delta_le hρ) hk₂
  rw [gammaOfNormalized_def]
  calc |Θ.1 * Θ.2.2.1 - Real.arctan (k₂ * Θ.1 * Θ.2.1)|
      ≤ |Θ.1 * Θ.2.2.1| + |Real.arctan (k₂ * Θ.1 * Θ.2.1)| := abs_sub _ _
    _ ≤ polarStateNorm Θ ^ 2 + k₂ * polarStateNorm Θ ^ 2 := add_le_add h1 h2
    _ = (1 + k₂) * polarStateNorm Θ ^ 2 := by ring

private lemma abs_v_le {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    {Θ : ℝ × ℝ × ℝ × ℝ} (hρ : 0 ≤ Θ.1) :
    |Θ.1 * Θ.2.2.2 + k₁ * Θ.1 * normFactor (k₂ * Θ.1 * Θ.2.1)| ≤
      polarStateNorm Θ ^ 2 + k₁ * polarStateNorm Θ + k₁ * k₂ * polarStateNorm Θ ^ 3 := by
  have hc := coords_le_polarStateNorm hρ
  have hρn : 0 ≤ polarStateNorm Θ := polarStateNorm_nonneg hρ
  have hN : normFactor (k₂ * Θ.1 * Θ.2.1) ≤ 1 + k₂ * polarStateNorm Θ ^ 2 := by
    calc normFactor (k₂ * Θ.1 * Θ.2.1)
        ≤ 1 + |k₂ * Θ.1 * Θ.2.1| := normFactor_le_one_add_abs _
      _ = 1 + k₂ * |Θ.1 * Θ.2.1| := by rw [mul_assoc, abs_mul, abs_of_nonneg hk₂]
      _ ≤ 1 + k₂ * polarStateNorm Θ ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left (abs_delta_le hρ) hk₂]
  have h1 : |Θ.1 * Θ.2.2.2| ≤ polarStateNorm Θ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hρ, sq]
    exact mul_le_mul hc.1 hc.2.2.2 (abs_nonneg _) hρn
  have h2 : |k₁ * Θ.1 * normFactor (k₂ * Θ.1 * Θ.2.1)| ≤
      k₁ * polarStateNorm Θ + k₁ * k₂ * polarStateNorm Θ ^ 3 := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hk₁ hρ) (normFactor_pos _).le)]
    calc k₁ * Θ.1 * normFactor (k₂ * Θ.1 * Θ.2.1)
        ≤ k₁ * polarStateNorm Θ * (1 + k₂ * polarStateNorm Θ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc.1 hk₁) hN
            (normFactor_pos _).le (mul_nonneg hk₁ hρn)
      _ = k₁ * polarStateNorm Θ + k₁ * k₂ * polarStateNorm Θ ^ 3 := by ring
  calc |Θ.1 * Θ.2.2.2 + k₁ * Θ.1 * normFactor (k₂ * Θ.1 * Θ.2.1)|
      ≤ |Θ.1 * Θ.2.2.2| + |k₁ * Θ.1 * normFactor (k₂ * Θ.1 * Θ.2.1)| := abs_add_le _ _
    _ ≤ polarStateNorm Θ ^ 2 + (k₁ * polarStateNorm Θ + k₁ * k₂ * polarStateNorm Θ ^ 3) :=
        add_le_add h1 h2
    _ = polarStateNorm Θ ^ 2 + k₁ * polarStateNorm Θ + k₁ * k₂ * polarStateNorm Θ ^ 3 := by ring

private lemma poly123_le {a b c s : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) :
    a * s + b * s ^ 2 + c * s ^ 3 ≤ 2 * max a (max b c) * (1 + s ^ 2) * s := by
  let M := max a (max b c)
  have hMa : a ≤ M := le_max_left _ _
  have hMb : b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMc : c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 0 ≤ M := ha.trans hMa
  have hs2 : 2 * s ^ 2 ≤ (1 + s ^ 2) * s + (1 + s ^ 2) * s := by
    have hsq := sq_nonneg (s - 1)
    nlinarith
  calc a * s + b * s ^ 2 + c * s ^ 3
      ≤ M * s + M * s ^ 2 + M * s ^ 3 := by
        nlinarith [sq_nonneg s, pow_nonneg hs 3]
    _ = M * (s + s ^ 2 + s ^ 3) := by ring
    _ ≤ M * (2 * (1 + s ^ 2) * s) := by nlinarith
    _ = 2 * M * (1 + s ^ 2) * s := by ring

/-- Pointwise polynomial bound
`|normalizedToPolar k₁ k₂ Θ|_{\mathcal{S}} ≤ C̲ (1 + |Θ|_{\mathcal{S}}^2) |Θ|_{\mathcal{S}}`
of `(37)`–`(38)` whenever `0 ≤ Θ.1` and `k₁, k₂ ≥ 0`. -/
theorem polarStateNorm_normalizedToPolar_le {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    {Θ : ℝ × ℝ × ℝ × ℝ} (hρ : 0 ≤ Θ.1) :
    polarStateNorm (normalizedToPolar k₁ k₂ Θ) ≤
      polarOutputConstBase k₁ k₂ * (1 + polarStateNorm Θ ^ 2) * polarStateNorm Θ := by
  have hc := coords_le_polarStateNorm hρ
  have hρn : 0 ≤ polarStateNorm Θ := polarStateNorm_nonneg hρ
  rw [normalizedToPolar_def, polarStateNorm_apply]
  have h1 := hc.1
  have h2 := abs_delta_le hρ
  have h3 : |Θ.1 * Θ.2.2.1 - Real.arctan (k₂ * Θ.1 * Θ.2.1)| ≤ (1 + k₂) * polarStateNorm Θ ^ 2 :=
    abs_gamma_le hk₂ hρ
  have h4 := abs_v_le hk₁ hk₂ hρ
  have hsum : Θ.1 + |Θ.1 * Θ.2.1| + |Θ.1 * Θ.2.2.1 - Real.arctan (k₂ * Θ.1 * Θ.2.1)| +
      |Θ.1 * Θ.2.2.2 + k₁ * Θ.1 * normFactor (k₂ * Θ.1 * Θ.2.1)| ≤
      (1 + k₁) * polarStateNorm Θ + (3 + k₂) * polarStateNorm Θ ^ 2 +
        k₁ * k₂ * polarStateNorm Θ ^ 3 := by
    linarith
  have hpoly := poly123_le hρn (b := 3 + k₂) (c := k₁ * k₂) (by linarith : 0 ≤ 1 + k₁)
  exact hsum.trans (by simpa [polarOutputConstBase] using hpoly)

private lemma pow_le_self_add_pow {s : ℝ} (hs : 0 ≤ s) {j n : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    s ^ j ≤ s + s ^ n := by
  rcases le_total s 1 with hs1 | h1s
  · have hpow : s ^ j ≤ s ^ 1 := pow_le_pow_of_le_one hs hs1 hj1
    have hnonneg : 0 ≤ s ^ n := pow_nonneg hs n
    linarith [pow_one s]
  · have hpow : s ^ j ≤ s ^ n := pow_le_pow_right₀ h1s hjn
    linarith

private lemma pow_le_one_add_pow_four {s : ℝ} (hs : 0 ≤ s) {j : ℕ} (hj1 : 1 ≤ j) (hj5 : j ≤ 5) :
    s ^ j ≤ (1 + s ^ 4) * s := by
  calc s ^ j ≤ s + s ^ 5 := pow_le_self_add_pow hs hj1 hj5
    _ = (1 + s ^ 4) * s := by ring

private lemma pow_le_one_add_pow_eight {s : ℝ} (hs : 0 ≤ s) {j : ℕ} (hj1 : 1 ≤ j) (hj9 : j ≤ 9) :
    s ^ j ≤ (1 + s ^ 8) * s := by
  calc s ^ j ≤ s + s ^ 9 := pow_le_self_add_pow hs hj1 hj9
    _ = (1 + s ^ 8) * s := by ring

private lemma normalized_basic_bounds {k₂ : ℝ} (hk₂ : 0 ≤ k₂) {Θ : ℝ × ℝ × ℝ × ℝ}
    (hρ : 0 ≤ Θ.1) :
    0 ≤ polarStateNorm Θ ∧
      |Θ.1| ≤ polarStateNorm Θ ∧ |Θ.2.1| ≤ polarStateNorm Θ ∧
      |Θ.2.2.1| ≤ polarStateNorm Θ ∧ |Θ.2.2.2| ≤ polarStateNorm Θ ∧
      |psi1 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ)| ≤ 1 ∧
      |psi2 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ)| ≤ 1 ∧
      1 ≤ normFactor (k₂ * Θ.1 * Θ.2.1) ∧
      0 < normFactor (k₂ * Θ.1 * Θ.2.1) ∧
      (normFactor (k₂ * Θ.1 * Θ.2.1))⁻¹ ≤ 1 ∧
      normFactor (k₂ * Θ.1 * Θ.2.1) ≤ 1 + k₂ * polarStateNorm Θ ^ 2 := by
  have hc := coords_le_polarStateNorm hρ
  have hN_ub : normFactor (k₂ * Θ.1 * Θ.2.1) ≤ 1 + k₂ * polarStateNorm Θ ^ 2 := by
    calc normFactor (k₂ * Θ.1 * Θ.2.1)
        ≤ 1 + |k₂ * Θ.1 * Θ.2.1| := normFactor_le_one_add_abs _
      _ = 1 + k₂ * |Θ.1 * Θ.2.1| := by rw [mul_assoc, abs_mul, abs_of_nonneg hk₂]
      _ ≤ 1 + k₂ * polarStateNorm Θ ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left (abs_delta_le hρ) hk₂]
  refine ⟨polarStateNorm_nonneg hρ, ?_, hc.2.1, hc.2.2.1, hc.2.2.2,
    abs_psi1_le_one _ _, abs_psi2_le_one _ _, one_le_normFactor _, normFactor_pos _,
    inv_normFactor_le_one _, hN_ub⟩
  rw [abs_of_nonneg hρ]
  exact hc.1

private lemma abs_steering_div_L_le {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    {Θ : ℝ × ℝ × ℝ × ℝ} (hρ : 0 ≤ Θ.1) :
    |closedLoopSteering 1 k₁ k₂ k₃ Θ| ≤
      (k₃ / k₁ + 6 + 5 * k₂ + k₂ ^ 2 + (3 + 2 * k₂ + k₂ ^ 2) / k₁) *
        (1 + polarStateNorm Θ ^ 4) * polarStateNorm Θ := by
  obtain ⟨hs0, hρ_le, hδb_le, hzb_le, hvb_le, hp1, hp2, hN1, hNpos, hNinv, _⟩ :=
    normalized_basic_bounds hk₂ hρ
  set s := polarStateNorm Θ
  set ρ := Θ.1
  set δb := Θ.2.1
  set zb := Θ.2.2.1
  set vb := Θ.2.2.2
  set γ := gammaOfNormalized k₂ Θ
  set N := normFactor (k₂ * ρ * δb)
  set p1 := psi1 (ρ * zb) γ
  set p2 := psi2 (ρ * zb) γ
  have hk₁N : 0 < k₁ * N := mul_pos hk₁ hNpos
  have hs1 : s ≤ (1 + s ^ 4) * s := by
    simpa using pow_le_one_add_pow_four hs0 (j := 1) le_rfl (by omega)
  have hs2 : s ^ 2 ≤ (1 + s ^ 4) * s := pow_le_one_add_pow_four hs0 (by omega) (by omega)
  have hs3 : s ^ 3 ≤ (1 + s ^ 4) * s := pow_le_one_add_pow_four hs0 (by omega) (by omega)
  have hs4 : s ^ 4 ≤ (1 + s ^ 4) * s := pow_le_one_add_pow_four hs0 (by omega) (by omega)
  have htphi : |tildeVarphiLaw k₁ k₂ k₃ Θ| ≤
      k₃ * s + k₁ * N * s ^ 3 + k₁ * N * (s + s ^ 3) := by
    rw [tildeVarphiLaw_def]
    change |(-k₃ * zb) - k₁ * N * p1 * ρ ^ 3 - k₁ * N * (p2 - ρ * δb * p1) * δb| ≤ _
    have h1 : |-k₃ * zb| ≤ k₃ * s := by
      rw [abs_mul, abs_neg, abs_of_nonneg hk₃]
      exact mul_le_mul_of_nonneg_left hzb_le hk₃
    have h2 : |k₁ * N * p1 * ρ ^ 3| ≤ k₁ * N * s ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hk₁.le, abs_of_nonneg hNpos.le, abs_pow]
      calc k₁ * N * |p1| * |ρ| ^ 3
          ≤ k₁ * N * 1 * s ^ 3 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hp1 (mul_nonneg hk₁.le hNpos.le))
              (pow_le_pow_left₀ (abs_nonneg _) hρ_le 3) (by positivity) (by positivity)
        _ = k₁ * N * s ^ 3 := by ring
    have h3 : |k₁ * N * (p2 - ρ * δb * p1) * δb| ≤ k₁ * N * (s + s ^ 3) := by
      have hbr : |p2 - ρ * δb * p1| ≤ 1 + s ^ 2 := by
        calc |p2 - ρ * δb * p1|
            ≤ |p2| + |ρ * δb * p1| := abs_sub _ _
          _ = |p2| + |ρ| * |δb| * |p1| := by rw [abs_mul, abs_mul]
          _ ≤ 1 + s * s * 1 :=
              add_le_add hp2
                (mul_le_mul (mul_le_mul hρ_le hδb_le (abs_nonneg _) hs0)
                  hp1 (abs_nonneg _) (mul_nonneg hs0 hs0))
          _ = 1 + s ^ 2 := by ring
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hk₁.le hNpos.le)]
      calc k₁ * N * |p2 - ρ * δb * p1| * |δb|
          ≤ k₁ * N * (1 + s ^ 2) * s :=
            mul_le_mul (mul_le_mul_of_nonneg_left hbr (mul_nonneg hk₁.le hNpos.le))
              hδb_le (abs_nonneg _) (by positivity)
        _ = k₁ * N * (s + s ^ 3) := by ring
    calc |(-k₃ * zb) - k₁ * N * p1 * ρ ^ 3 - k₁ * N * (p2 - ρ * δb * p1) * δb|
        ≤ |-k₃ * zb| + |k₁ * N * p1 * ρ ^ 3| + |k₁ * N * (p2 - ρ * δb * p1) * δb| := by
          linarith [abs_sub ((-k₃ * zb) - k₁ * N * p1 * ρ ^ 3) (k₁ * N * (p2 - ρ * δb * p1) * δb),
            abs_sub (-k₃ * zb) (k₁ * N * p1 * ρ ^ 3)]
      _ ≤ k₃ * s + k₁ * N * s ^ 3 + k₁ * N * (s + s ^ 3) := add_le_add (add_le_add h1 h2) h3
  have ht1 : |tildeVarphiLaw k₁ k₂ k₃ Θ| / (k₁ * N) ≤
      (k₃ / k₁) * s + s + 2 * s ^ 3 := by
    calc |tildeVarphiLaw k₁ k₂ k₃ Θ| / (k₁ * N)
        ≤ (k₃ * s + k₁ * N * s ^ 3 + k₁ * N * (s + s ^ 3)) / (k₁ * N) :=
          div_le_div_of_nonneg_right htphi hk₁N.le
      _ = k₃ * s / (k₁ * N) + s + 2 * s ^ 3 := by field_simp [hk₁.ne', hNpos.ne']; ring
      _ ≤ (k₃ / k₁) * s + s + 2 * s ^ 3 := by
          have hk3div : k₃ * s / (k₁ * N) ≤ (k₃ / k₁) * s := by
            have hle : k₃ * s / (k₁ * N) ≤ k₃ * s / k₁ :=
              div_le_div_of_nonneg_left (mul_nonneg hk₃ hs0) hk₁ (le_mul_of_one_le_right hk₁.le hN1)
            linarith [show k₃ * s / k₁ = (k₃ / k₁) * s by ring]
          linarith
  have ht2 : |k₁ * zb| / (k₁ * N) ≤ s := by
    rw [abs_mul, abs_of_nonneg hk₁.le]
    calc k₁ * |zb| / (k₁ * N) = |zb| / N := by field_simp [hk₁.ne']
      _ ≤ s / 1 := div_le_div₀ hs0 hzb_le zero_lt_one hN1
      _ = s := div_one s
  have ht3 : |k₁ * ρ * N * p1 * zb ^ 2| / (k₁ * N) ≤ s ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hk₁.le, abs_of_nonneg hNpos.le, abs_pow]
    have hnum : k₁ * |ρ| * N * |p1| * |zb| ^ 2 ≤ k₁ * N * s ^ 3 := by
      have h1 : |ρ| * |p1| * |zb| ^ 2 ≤ s ^ 3 := by
        calc |ρ| * |p1| * |zb| ^ 2
            ≤ s * 1 * s ^ 2 := mul_le_mul (mul_le_mul hρ_le hp1 (abs_nonneg _) hs0)
              (pow_le_pow_left₀ (abs_nonneg _) hzb_le 2) (by positivity) (by positivity)
          _ = s ^ 3 := by ring
      nlinarith [mul_nonneg hk₁.le hNpos.le]
    calc k₁ * |ρ| * N * |p1| * |zb| ^ 2 / (k₁ * N)
        ≤ (k₁ * N * s ^ 3) / (k₁ * N) := div_le_div_of_nonneg_right hnum hk₁N.le
      _ = s ^ 3 := by field_simp [hk₁.ne', hNpos.ne']
  have ht4 : |(k₁ + k₁ * k₂ / N ^ 2) * (N * p2 * zb - k₂ * δb)| / (k₁ * N) ≤
      (1 + 2 * k₂ + k₂ ^ 2) * s := by
    have hbr : |N * p2 * zb - k₂ * δb| ≤ N * (1 + k₂) * s := by
      have hpa : |N * p2 * zb| ≤ N * s := by
        rw [abs_mul, abs_mul, abs_of_nonneg hNpos.le]
        calc N * |p2| * |zb| ≤ N * 1 * s :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp2 hNpos.le) hzb_le (abs_nonneg _)
                (mul_nonneg hNpos.le zero_le_one)
          _ = N * s := by ring
      have hpb : |k₂ * δb| ≤ N * k₂ * s := by
        rw [abs_mul, abs_of_nonneg hk₂]
        calc k₂ * |δb| ≤ k₂ * s := mul_le_mul_of_nonneg_left hδb_le hk₂
          _ = 1 * (k₂ * s) := (one_mul _).symm
          _ ≤ N * (k₂ * s) := mul_le_mul_of_nonneg_right hN1 (by positivity)
          _ = N * k₂ * s := by ring
      calc |N * p2 * zb - k₂ * δb|
          ≤ |N * p2 * zb| + |k₂ * δb| := abs_sub _ _
        _ ≤ N * s + N * k₂ * s := add_le_add hpa hpb
        _ = N * (1 + k₂) * s := by ring
    have hpre : |k₁ + k₁ * k₂ / N ^ 2| ≤ k₁ * (1 + k₂) := by
      have hnn : 0 ≤ k₁ + k₁ * k₂ / N ^ 2 := by positivity
      rw [abs_of_nonneg hnn]
      have hdiv : k₂ / N ^ 2 ≤ k₂ := div_le_self hk₂ (one_le_pow₀ hN1)
      calc k₁ + k₁ * k₂ / N ^ 2 = k₁ * (1 + k₂ / N ^ 2) := by ring
        _ ≤ k₁ * (1 + k₂) := mul_le_mul_of_nonneg_left (by linarith) hk₁.le
    rw [abs_mul]
    calc |k₁ + k₁ * k₂ / N ^ 2| * |N * p2 * zb - k₂ * δb| / (k₁ * N)
        ≤ (k₁ * (1 + k₂)) * (N * (1 + k₂) * s) / (k₁ * N) :=
          div_le_div_of_nonneg_right (mul_le_mul hpre hbr (abs_nonneg _) (by positivity)) hk₁N.le
      _ = (1 + 2 * k₂ + k₂ ^ 2) * s := by field_simp [hk₁.ne', hNpos.ne']; ring
  have ht5 : |((N⁻¹ - ρ * zb * p1) * zb +
      (1 + k₂ / N ^ 2) * (p2 * zb - k₂ * δb / N)) * vb| / (k₁ * N) ≤
      ((2 + 2 * k₂ + k₂ ^ 2) / k₁) * s ^ 2 + (1 / k₁) * s ^ 4 := by
    have hA : |(N⁻¹ - ρ * zb * p1) * zb| ≤ s + s ^ 3 := by
      have hbr : |N⁻¹ - ρ * zb * p1| ≤ 1 + s ^ 2 := by
        have hp : |ρ * zb * p1| ≤ s ^ 2 := by
          rw [abs_mul, abs_mul]
          calc |ρ| * |zb| * |p1| ≤ s * s * 1 :=
                mul_le_mul (mul_le_mul hρ_le hzb_le (abs_nonneg _) hs0) hp1 (abs_nonneg _)
                  (mul_nonneg hs0 hs0)
            _ = s ^ 2 := by ring
        calc |N⁻¹ - ρ * zb * p1|
            ≤ |N⁻¹| + |ρ * zb * p1| := abs_sub _ _
          _ ≤ 1 + s ^ 2 := add_le_add (by rwa [abs_of_nonneg (inv_nonneg.mpr hNpos.le)]) hp
      rw [abs_mul]
      calc |N⁻¹ - ρ * zb * p1| * |zb|
          ≤ (1 + s ^ 2) * s := mul_le_mul hbr hzb_le (abs_nonneg _) (by positivity)
        _ = s + s ^ 3 := by ring
    have hB : |(1 + k₂ / N ^ 2) * (p2 * zb - k₂ * δb / N)| ≤ (1 + 2 * k₂ + k₂ ^ 2) * s := by
      have hpre : |1 + k₂ / N ^ 2| ≤ 1 + k₂ := by
        rw [abs_of_nonneg (by positivity)]
        linarith [div_le_self hk₂ (one_le_pow₀ (n := 2) hN1)]
      have hbr : |p2 * zb - k₂ * δb / N| ≤ (1 + k₂) * s := by
        have h1 : |p2 * zb| ≤ s := by
          rw [abs_mul]
          simpa using mul_le_mul hp2 hzb_le (abs_nonneg _) zero_le_one
        have h2 : |k₂ * δb / N| ≤ k₂ * s := by
          rw [abs_div, abs_mul, abs_of_nonneg hk₂, abs_of_nonneg hNpos.le]
          exact (div_le_self (by positivity) hN1).trans (mul_le_mul_of_nonneg_left hδb_le hk₂)
        calc |p2 * zb - k₂ * δb / N| ≤ |p2 * zb| + |k₂ * δb / N| := abs_sub _ _
          _ ≤ s + k₂ * s := add_le_add h1 h2
          _ = (1 + k₂) * s := by ring
      rw [abs_mul]
      calc |1 + k₂ / N ^ 2| * |p2 * zb - k₂ * δb / N|
          ≤ (1 + k₂) * ((1 + k₂) * s) := mul_le_mul hpre hbr (abs_nonneg _) (by positivity)
        _ = (1 + 2 * k₂ + k₂ ^ 2) * s := by ring
    have hnum : |((N⁻¹ - ρ * zb * p1) * zb +
        (1 + k₂ / N ^ 2) * (p2 * zb - k₂ * δb / N)) * vb| ≤
        (2 + 2 * k₂ + k₂ ^ 2) * s ^ 2 + s ^ 4 := by
      rw [abs_mul]
      calc |((N⁻¹ - ρ * zb * p1) * zb + (1 + k₂ / N ^ 2) * (p2 * zb - k₂ * δb / N))| * |vb|
          ≤ ((s + s ^ 3) + (1 + 2 * k₂ + k₂ ^ 2) * s) * s :=
            mul_le_mul ((abs_add_le _ _).trans (add_le_add hA hB)) hvb_le (abs_nonneg _)
              (by positivity)
        _ = (2 + 2 * k₂ + k₂ ^ 2) * s ^ 2 + s ^ 4 := by ring
    calc |((N⁻¹ - ρ * zb * p1) * zb +
          (1 + k₂ / N ^ 2) * (p2 * zb - k₂ * δb / N)) * vb| / (k₁ * N)
        ≤ ((2 + 2 * k₂ + k₂ ^ 2) * s ^ 2 + s ^ 4) / (k₁ * N) :=
          div_le_div_of_nonneg_right hnum hk₁N.le
      _ ≤ ((2 + 2 * k₂ + k₂ ^ 2) * s ^ 2 + s ^ 4) / k₁ := by
          refine div_le_div_of_nonneg_left (by positivity) hk₁ ?_
          exact le_mul_of_one_le_right hk₁.le hN1
      _ = ((2 + 2 * k₂ + k₂ ^ 2) / k₁) * s ^ 2 + (1 / k₁) * s ^ 4 := by ring
  rw [closedLoopSteering_def, steeringLaw_def]
  change |(1 / (k₁ * N)) * (-tildeVarphiLaw k₁ k₂ k₃ Θ + k₁ * zb - k₁ * ρ * N * p1 * zb ^ 2 +
      (k₁ + k₁ * k₂ / N ^ 2) * (N * p2 * zb - k₂ * δb) +
      ((N⁻¹ - ρ * zb * p1) * zb + (1 + k₂ / N ^ 2) * (p2 * zb - k₂ * δb / N)) * vb)| ≤ _
  rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hk₁N.le), one_div_mul_eq_div]
  have hsum : |-tildeVarphiLaw k₁ k₂ k₃ Θ + k₁ * zb - k₁ * ρ * N * p1 * zb ^ 2 +
      (k₁ + k₁ * k₂ / N ^ 2) * (N * p2 * zb - k₂ * δb) +
      ((N⁻¹ - ρ * zb * p1) * zb + (1 + k₂ / N ^ 2) * (p2 * zb - k₂ * δb / N)) * vb| ≤
      |tildeVarphiLaw k₁ k₂ k₃ Θ| + |k₁ * zb| + |k₁ * ρ * N * p1 * zb ^ 2| +
        |(k₁ + k₁ * k₂ / N ^ 2) * (N * p2 * zb - k₂ * δb)| +
        |((N⁻¹ - ρ * zb * p1) * zb + (1 + k₂ / N ^ 2) * (p2 * zb - k₂ * δb / N)) * vb| := by
    have ha1 := abs_add_le (-tildeVarphiLaw k₁ k₂ k₃ Θ + k₁ * zb - k₁ * ρ * N * p1 * zb ^ 2 +
      (k₁ + k₁ * k₂ / N ^ 2) * (N * p2 * zb - k₂ * δb))
      (((N⁻¹ - ρ * zb * p1) * zb + (1 + k₂ / N ^ 2) * (p2 * zb - k₂ * δb / N)) * vb)
    have ha2 := abs_add_le (-tildeVarphiLaw k₁ k₂ k₃ Θ + k₁ * zb - k₁ * ρ * N * p1 * zb ^ 2)
      ((k₁ + k₁ * k₂ / N ^ 2) * (N * p2 * zb - k₂ * δb))
    have ha3 := abs_sub (-tildeVarphiLaw k₁ k₂ k₃ Θ + k₁ * zb) (k₁ * ρ * N * p1 * zb ^ 2)
    have ha4 := abs_add_le (-tildeVarphiLaw k₁ k₂ k₃ Θ) (k₁ * zb)
    rw [abs_neg] at ha4
    linarith
  have hsplit : (|tildeVarphiLaw k₁ k₂ k₃ Θ| + |k₁ * zb| + |k₁ * ρ * N * p1 * zb ^ 2| +
      |(k₁ + k₁ * k₂ / N ^ 2) * (N * p2 * zb - k₂ * δb)| +
      |((N⁻¹ - ρ * zb * p1) * zb + (1 + k₂ / N ^ 2) * (p2 * zb - k₂ * δb / N)) * vb|) /
        (k₁ * N) ≤
      (k₃ / k₁ + 3 + 2 * k₂ + k₂ ^ 2) * s + ((2 + 2 * k₂ + k₂ ^ 2) / k₁) * s ^ 2 +
        3 * s ^ 3 + (1 / k₁) * s ^ 4 := by
    calc (|tildeVarphiLaw k₁ k₂ k₃ Θ| + |k₁ * zb| + |k₁ * ρ * N * p1 * zb ^ 2| +
          |(k₁ + k₁ * k₂ / N ^ 2) * (N * p2 * zb - k₂ * δb)| +
          |((N⁻¹ - ρ * zb * p1) * zb + (1 + k₂ / N ^ 2) * (p2 * zb - k₂ * δb / N)) * vb|) /
            (k₁ * N)
        = |tildeVarphiLaw k₁ k₂ k₃ Θ| / (k₁ * N) + |k₁ * zb| / (k₁ * N) +
            |k₁ * ρ * N * p1 * zb ^ 2| / (k₁ * N) +
            |(k₁ + k₁ * k₂ / N ^ 2) * (N * p2 * zb - k₂ * δb)| / (k₁ * N) +
            |((N⁻¹ - ρ * zb * p1) * zb +
              (1 + k₂ / N ^ 2) * (p2 * zb - k₂ * δb / N)) * vb| / (k₁ * N) := by ring
      _ ≤ ((k₃ / k₁) * s + s + 2 * s ^ 3) + s + s ^ 3 + (1 + 2 * k₂ + k₂ ^ 2) * s +
            (((2 + 2 * k₂ + k₂ ^ 2) / k₁) * s ^ 2 + (1 / k₁) * s ^ 4) := by linarith
      _ = (k₃ / k₁ + 3 + 2 * k₂ + k₂ ^ 2) * s + ((2 + 2 * k₂ + k₂ ^ 2) / k₁) * s ^ 2 +
            3 * s ^ 3 + (1 / k₁) * s ^ 4 := by ring
  have hcomb : (k₃ / k₁ + 3 + 2 * k₂ + k₂ ^ 2) * s + ((2 + 2 * k₂ + k₂ ^ 2) / k₁) * s ^ 2 +
      3 * s ^ 3 + (1 / k₁) * s ^ 4 ≤
      (k₃ / k₁ + 6 + 5 * k₂ + k₂ ^ 2 + (3 + 2 * k₂ + k₂ ^ 2) / k₁) * (1 + s ^ 4) * s := by
    have hc1 : 0 ≤ k₃ / k₁ + 3 + 2 * k₂ + k₂ ^ 2 := by positivity
    have hc2 : 0 ≤ (2 + 2 * k₂ + k₂ ^ 2) / k₁ := by positivity
    have hc4 : 0 ≤ 1 / k₁ := by positivity
    have h1 := mul_le_mul_of_nonneg_left hs1 hc1
    have h2 := mul_le_mul_of_nonneg_left hs2 hc2
    have h3 : 3 * s ^ 3 ≤ 3 * ((1 + s ^ 4) * s) := by linarith
    have h4 := mul_le_mul_of_nonneg_left hs4 hc4
    have h5 : 0 ≤ 3 * k₂ * ((1 + s ^ 4) * s) := mul_nonneg (by positivity) (by positivity)
    have h6 : (k₃ / k₁ + 6 + 5 * k₂ + k₂ ^ 2 + (3 + 2 * k₂ + k₂ ^ 2) / k₁) * (1 + s ^ 4) * s =
        (k₃ / k₁ + 3 + 2 * k₂ + k₂ ^ 2) * ((1 + s ^ 4) * s) +
          ((2 + 2 * k₂ + k₂ ^ 2) / k₁) * ((1 + s ^ 4) * s) +
          3 * ((1 + s ^ 4) * s) + (1 / k₁) * ((1 + s ^ 4) * s) + 3 * k₂ * ((1 + s ^ 4) * s) := by
      ring
    linarith
  exact (div_le_div_of_nonneg_right hsum hk₁N.le).trans (hsplit.trans hcomb)

/-- Pointwise steering bound
`|closedLoopSteering L k₁ k₂ k₃ Θ| ≤ C̃_φ (1 + |Θ|_{\mathcal{S}}^4) |Θ|_{\mathcal{S}}`
of `(40)` whenever `0 ≤ Θ.1`, `L > 0`, `k₁ > 0`, `k₂ ≥ 0`, `k₃ ≥ 0`. -/
theorem abs_closedLoopSteering_le {L k₁ k₂ k₃ : ℝ} (hL : 0 < L) (hk₁ : 0 < k₁)
    (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃) {Θ : ℝ × ℝ × ℝ × ℝ} (hρ : 0 ≤ Θ.1) :
    |closedLoopSteering L k₁ k₂ k₃ Θ| ≤
      steeringConstBase L k₁ k₂ k₃ * (1 + polarStateNorm Θ ^ 4) * polarStateNorm Θ := by
  have hmul : closedLoopSteering L k₁ k₂ k₃ Θ = L * closedLoopSteering 1 k₁ k₂ k₃ Θ := by
    have hdiv := closedLoopSteering_div_L hL.ne' k₁ k₂ k₃ Θ
    calc closedLoopSteering L k₁ k₂ k₃ Θ
        = L * (closedLoopSteering L k₁ k₂ k₃ Θ / L) := (mul_div_cancel₀ _ hL.ne').symm
      _ = L * closedLoopSteering 1 k₁ k₂ k₃ Θ := by rw [hdiv]
  rw [hmul, abs_mul, abs_of_nonneg hL.le]
  calc L * |closedLoopSteering 1 k₁ k₂ k₃ Θ|
      ≤ L * ((k₃ / k₁ + 6 + 5 * k₂ + k₂ ^ 2 + (3 + 2 * k₂ + k₂ ^ 2) / k₁) *
          (1 + polarStateNorm Θ ^ 4) * polarStateNorm Θ) :=
        mul_le_mul_of_nonneg_left (abs_steering_div_L_le hk₁ hk₂ hk₃ hρ) hL.le
    _ = steeringConstBase L k₁ k₂ k₃ * (1 + polarStateNorm Θ ^ 4) * polarStateNorm Θ := by
        rw [steeringConstBase]
        ring

private lemma abs_hatA_and_tildeA_le {L k₁ k₂ k₃ k₄ : ℝ} (hL : 0 < L) (hk₁ : 0 < k₁)
    (hk₂ : 1 ≤ k₂) (hk₃ : 0 ≤ k₃) (hk₄ : 0 ≤ k₄) {Θ : ℝ × ℝ × ℝ × ℝ} (hρ : 0 ≤ Θ.1) :
    |closedLoopTildeAccel L k₁ k₂ k₃ k₄ Θ| ≤
      (2 * k₄ + 2 * k₂ + 8 + 2 * k₁ + k₁ * k₂ + 4 * (steeringConstBase L k₁ k₂ k₃ / L)) *
        (1 + polarStateNorm Θ ^ 8) * polarStateNorm Θ := by
  obtain ⟨hs0, hρ_le, hδb_le, hzb_le, hvb_le, hp1, hp2, hN1, hNpos, hNinv, hN_ub⟩ :=
    normalized_basic_bounds (k₂ := k₂) (by linarith) hρ
  set s := polarStateNorm Θ
  set ρ := Θ.1
  set δb := Θ.2.1
  set zb := Θ.2.2.1
  set vb := Θ.2.2.2
  set γ := gammaOfNormalized k₂ Θ
  set N := normFactor (k₂ * ρ * δb)
  set p1 := psi1 (ρ * zb) γ
  set p2 := psi2 (ρ * zb) γ
  set φ := closedLoopSteering L k₁ k₂ k₃ Θ
  set Mφ := steeringConstBase L k₁ k₂ k₃ / L
  have hMφ : 0 ≤ Mφ := by
    dsimp [Mφ, steeringConstBase]
    rw [mul_div_cancel_left₀ _ hL.ne']
    have h1 : 0 ≤ k₃ / k₁ := div_nonneg hk₃ hk₁.le
    have h2 : 0 ≤ k₂ := by linarith
    positivity
  have hφ_div : |φ / L| ≤ Mφ * (1 + s ^ 4) * s := by
    rw [abs_div, abs_of_nonneg hL.le]
    have hst : |closedLoopSteering L k₁ k₂ k₃ Θ| ≤
        steeringConstBase L k₁ k₂ k₃ * (1 + polarStateNorm Θ ^ 4) * polarStateNorm Θ :=
      abs_closedLoopSteering_le hL hk₁ (by linarith) hk₃ hρ
    calc |φ| / L
        ≤ (steeringConstBase L k₁ k₂ k₃ * (1 + s ^ 4) * s) / L :=
          div_le_div_of_nonneg_right hst hL.le
      _ = Mφ * (1 + s ^ 4) * s := by ring
  have hhatA : |closedLoopHatAccel L k₁ k₂ k₃ k₄ Θ| ≤
      k₄ * s + (1 + k₂) * s ^ 2 + 2 * s ^ 4 + Mφ * (s ^ 2 + s ^ 6) := by
    rw [closedLoopHatAccel_def, hatAccelLaw_def]
    change |(-k₄ * vb) - (p1 * ρ ^ 2 * zb - ρ / N) * ρ -
        ((p2 - ρ * δb * p1) * zb + (1 - k₂) * δb / N) * δb + (φ / L) * zb| ≤ _
    have ha1 : |-k₄ * vb| ≤ k₄ * s := by
      rw [abs_mul, abs_neg, abs_of_nonneg hk₄]
      exact mul_le_mul_of_nonneg_left hvb_le hk₄
    have ha2 : |(p1 * ρ ^ 2 * zb - ρ / N) * ρ| ≤ s ^ 4 + s ^ 2 := by
      have hbr1 : |p1 * ρ ^ 2 * zb| ≤ s ^ 3 := by
        rw [abs_mul, abs_mul, abs_pow]
        calc |p1| * |ρ| ^ 2 * |zb| ≤ 1 * s ^ 2 * s :=
              mul_le_mul (mul_le_mul hp1 (pow_le_pow_left₀ (abs_nonneg _) hρ_le 2)
                (by positivity) zero_le_one) hzb_le (abs_nonneg _) (by positivity)
          _ = s ^ 3 := by ring
      have hbr2 : |ρ / N| ≤ s := by
        rw [abs_div, abs_of_nonneg hNpos.le]
        exact (div_le_self (abs_nonneg _) hN1).trans hρ_le
      rw [abs_mul]
      calc |p1 * ρ ^ 2 * zb - ρ / N| * |ρ|
          ≤ (s ^ 3 + s) * s := mul_le_mul ((abs_sub _ _).trans (add_le_add hbr1 hbr2)) hρ_le
            (abs_nonneg _) (by positivity)
        _ = s ^ 4 + s ^ 2 := by ring
    have ha3 : |((p2 - ρ * δb * p1) * zb + (1 - k₂) * δb / N) * δb| ≤ k₂ * s ^ 2 + s ^ 4 := by
      have hb1 : |(p2 - ρ * δb * p1) * zb| ≤ s + s ^ 3 := by
        have hbr : |p2 - ρ * δb * p1| ≤ 1 + s ^ 2 := by
          have hp : |ρ * δb * p1| ≤ s ^ 2 := by
            rw [abs_mul, abs_mul]
            calc |ρ| * |δb| * |p1| ≤ s * s * 1 :=
                  mul_le_mul (mul_le_mul hρ_le hδb_le (abs_nonneg _) hs0) hp1 (abs_nonneg _)
                    (by positivity)
              _ = s ^ 2 := by ring
          exact (abs_sub _ _).trans (add_le_add hp2 hp)
        rw [abs_mul]
        calc |p2 - ρ * δb * p1| * |zb| ≤ (1 + s ^ 2) * s :=
              mul_le_mul hbr hzb_le (abs_nonneg _) (by positivity)
          _ = s + s ^ 3 := by ring
      have hb2 : |(1 - k₂) * δb / N| ≤ (k₂ - 1) * s := by
        have hk2nonneg : 0 ≤ k₂ - 1 := sub_nonneg.mpr hk₂
        have h1k2 : |1 - k₂| = k₂ - 1 := by
          rw [abs_sub_comm, abs_of_nonneg hk2nonneg]
        rw [abs_div, abs_mul, abs_of_nonneg hNpos.le, h1k2]
        exact (div_le_self (by positivity) hN1).trans (mul_le_mul_of_nonneg_left hδb_le hk2nonneg)
      rw [abs_mul]
      calc |(p2 - ρ * δb * p1) * zb + (1 - k₂) * δb / N| * |δb|
          ≤ ((s + s ^ 3) + (k₂ - 1) * s) * s :=
            mul_le_mul ((abs_add_le _ _).trans (add_le_add hb1 hb2)) hδb_le (abs_nonneg _)
              (by positivity)
        _ = k₂ * s ^ 2 + s ^ 4 := by ring
    have ha4 : |(φ / L) * zb| ≤ Mφ * (s ^ 2 + s ^ 6) := by
      have hφ_nonneg : 0 ≤ Mφ * (1 + s ^ 4) * s :=
        mul_nonneg (mul_nonneg hMφ (by positivity)) hs0
      rw [abs_mul]
      calc |φ / L| * |zb| ≤ (Mφ * (1 + s ^ 4) * s) * s :=
            mul_le_mul hφ_div hzb_le (abs_nonneg _) hφ_nonneg
        _ = Mφ * (s ^ 2 + s ^ 6) := by ring
    have htri : |(-k₄ * vb) - (p1 * ρ ^ 2 * zb - ρ / N) * ρ -
        ((p2 - ρ * δb * p1) * zb + (1 - k₂) * δb / N) * δb + (φ / L) * zb| ≤
        |-k₄ * vb| + |(p1 * ρ ^ 2 * zb - ρ / N) * ρ| +
          |((p2 - ρ * δb * p1) * zb + (1 - k₂) * δb / N) * δb| + |(φ / L) * zb| := by
      have h12 := abs_add_le ((-k₄ * vb) - (p1 * ρ ^ 2 * zb - ρ / N) * ρ -
        ((p2 - ρ * δb * p1) * zb + (1 - k₂) * δb / N) * δb) ((φ / L) * zb)
      have h13 := abs_sub ((-k₄ * vb) - (p1 * ρ ^ 2 * zb - ρ / N) * ρ)
        (((p2 - ρ * δb * p1) * zb + (1 - k₂) * δb / N) * δb)
      have h14 := abs_sub (-k₄ * vb) ((p1 * ρ ^ 2 * zb - ρ / N) * ρ)
      linarith
    linarith
  rw [closedLoopTildeAccel_def, tildeAccelLaw_def]
  change |ρ * (closedLoopHatAccel L k₁ k₂ k₃ k₄ Θ - k₁ * vb +
      k₁ * N * p1 * ρ * zb * vb + (p1 * ρ * zb - 1 / N) * vb ^ 2)| ≤ _
  have hb1 : |k₁ * vb| ≤ k₁ * s := by
    rw [abs_mul, abs_of_nonneg hk₁.le]
    exact mul_le_mul_of_nonneg_left hvb_le hk₁.le
  have hb2 : |k₁ * N * p1 * ρ * zb * vb| ≤ k₁ * s ^ 3 + k₁ * k₂ * s ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hk₁.le,
      abs_of_nonneg hNpos.le]
    have hpzv : |p1| * |ρ| * |zb| * |vb| ≤ s ^ 3 := by
      calc |p1| * |ρ| * |zb| * |vb| ≤ 1 * s * s * s :=
            mul_le_mul (mul_le_mul (mul_le_mul hp1 hρ_le (abs_nonneg _) zero_le_one) hzb_le
              (abs_nonneg _) (by positivity)) hvb_le (abs_nonneg _) (by positivity)
        _ = s ^ 3 := by ring
    calc k₁ * N * |p1| * |ρ| * |zb| * |vb|
        = k₁ * N * (|p1| * |ρ| * |zb| * |vb|) := by ring
      _ ≤ k₁ * (1 + k₂ * s ^ 2) * s ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN_ub hk₁.le) hpzv (by positivity) (by positivity)
      _ = k₁ * s ^ 3 + k₁ * k₂ * s ^ 5 := by ring
  have hb3 : |(p1 * ρ * zb - 1 / N) * vb ^ 2| ≤ s ^ 4 + s ^ 2 := by
    have hbr : |p1 * ρ * zb - 1 / N| ≤ s ^ 2 + 1 := by
      have hp : |p1 * ρ * zb| ≤ s ^ 2 := by
        rw [abs_mul, abs_mul]
        calc |p1| * |ρ| * |zb| ≤ 1 * s * s :=
              mul_le_mul (mul_le_mul hp1 hρ_le (abs_nonneg _) zero_le_one) hzb_le (abs_nonneg _)
                (by positivity)
          _ = s ^ 2 := by ring
      have h1N : |1 / N| ≤ 1 := by
        rw [one_div, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
        exact hNinv
      exact (abs_sub _ _).trans (add_le_add hp h1N)
    rw [abs_mul, abs_pow]
    calc |p1 * ρ * zb - 1 / N| * |vb| ^ 2
        ≤ (s ^ 2 + 1) * s ^ 2 :=
          mul_le_mul hbr (pow_le_pow_left₀ (abs_nonneg _) hvb_le 2) (by positivity) (by positivity)
      _ = s ^ 4 + s ^ 2 := by ring
  have hinner : |closedLoopHatAccel L k₁ k₂ k₃ k₄ Θ - k₁ * vb +
      k₁ * N * p1 * ρ * zb * vb + (p1 * ρ * zb - 1 / N) * vb ^ 2| ≤
      (k₄ + k₁) * s + (2 + k₂) * s ^ 2 + k₁ * s ^ 3 + 3 * s ^ 4 + k₁ * k₂ * s ^ 5 +
        Mφ * (s ^ 2 + s ^ 6) := by
    have ha1 := abs_add_le (closedLoopHatAccel L k₁ k₂ k₃ k₄ Θ - k₁ * vb +
      k₁ * N * p1 * ρ * zb * vb) ((p1 * ρ * zb - 1 / N) * vb ^ 2)
    have ha2 := abs_add_le (closedLoopHatAccel L k₁ k₂ k₃ k₄ Θ - k₁ * vb)
      (k₁ * N * p1 * ρ * zb * vb)
    have ha3 := abs_sub (closedLoopHatAccel L k₁ k₂ k₃ k₄ Θ) (k₁ * vb)
    linarith
  have hmul_s : |ρ * (closedLoopHatAccel L k₁ k₂ k₃ k₄ Θ - k₁ * vb +
      k₁ * N * p1 * ρ * zb * vb + (p1 * ρ * zb - 1 / N) * vb ^ 2)| ≤
      (k₄ + k₁) * s ^ 2 + (2 + k₂) * s ^ 3 + k₁ * s ^ 4 + 3 * s ^ 5 + k₁ * k₂ * s ^ 6 +
        Mφ * (s ^ 3 + s ^ 7) := by
    rw [abs_mul]
    calc |ρ| * |closedLoopHatAccel L k₁ k₂ k₃ k₄ Θ - k₁ * vb +
          k₁ * N * p1 * ρ * zb * vb + (p1 * ρ * zb - 1 / N) * vb ^ 2|
        ≤ s * ((k₄ + k₁) * s + (2 + k₂) * s ^ 2 + k₁ * s ^ 3 + 3 * s ^ 4 + k₁ * k₂ * s ^ 5 +
            Mφ * (s ^ 2 + s ^ 6)) :=
          mul_le_mul hρ_le hinner (abs_nonneg _) hs0
      _ = (k₄ + k₁) * s ^ 2 + (2 + k₂) * s ^ 3 + k₁ * s ^ 4 + 3 * s ^ 5 + k₁ * k₂ * s ^ 6 +
            Mφ * (s ^ 3 + s ^ 7) := by ring
  have hs2 := pow_le_one_add_pow_eight hs0 (j := 2) (by omega) (by omega)
  have hs3 := pow_le_one_add_pow_eight hs0 (j := 3) (by omega) (by omega)
  have hs4 := pow_le_one_add_pow_eight hs0 (j := 4) (by omega) (by omega)
  have hs5 := pow_le_one_add_pow_eight hs0 (j := 5) (by omega) (by omega)
  have hs6 := pow_le_one_add_pow_eight hs0 (j := 6) (by omega) (by omega)
  have hs7 := pow_le_one_add_pow_eight hs0 (j := 7) (by omega) (by omega)
  have h1 := mul_le_mul_of_nonneg_left hs2 (add_nonneg hk₄ hk₁.le)
  have h2 := mul_le_mul_of_nonneg_left hs3 (by linarith : 0 ≤ 2 + k₂)
  have h3 := mul_le_mul_of_nonneg_left hs4 hk₁.le
  have h4 : 3 * s ^ 5 ≤ 3 * ((1 + s ^ 8) * s) := by linarith
  have h5 := mul_le_mul_of_nonneg_left hs6 (mul_nonneg hk₁.le (by linarith : 0 ≤ k₂))
  have h6 : Mφ * (s ^ 3 + s ^ 7) ≤ 2 * Mφ * ((1 + s ^ 8) * s) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hs3 hs7) hMφ
    linarith
  have hk_pad : 0 ≤ (k₄ + k₂ + 3 + 2 * Mφ) * ((1 + s ^ 8) * s) :=
    mul_nonneg (by linarith) (by positivity)
  have hring : (2 * k₄ + 2 * k₂ + 8 + 2 * k₁ + k₁ * k₂ + 4 * Mφ) * (1 + s ^ 8) * s =
      (k₄ + k₁) * ((1 + s ^ 8) * s) + (2 + k₂) * ((1 + s ^ 8) * s) + k₁ * ((1 + s ^ 8) * s) +
        3 * ((1 + s ^ 8) * s) + k₁ * k₂ * ((1 + s ^ 8) * s) + 2 * Mφ * ((1 + s ^ 8) * s) +
        (k₄ + k₂ + 3 + 2 * Mφ) * ((1 + s ^ 8) * s) := by
    ring
  linarith

private lemma abs_accel_correction_le {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    {Θ : ℝ × ℝ × ℝ × ℝ} (hρ : 0 ≤ Θ.1) :
    let δ := Θ.1 * Θ.2.1
    let z := Θ.1 * Θ.2.2.1
    let γ := gammaOfNormalized k₂ Θ
    let N := normFactor (k₂ * δ)
    |k₁ * (Θ.1 * Θ.2.2.2 + k₁ * N * Θ.1) *
        (1 + k₂ ^ 3 * δ ^ 2 / N ^ 2 -
          N * (psi1 z γ + k₂ ^ 2 * δ / N ^ 2 * psi2 z γ) * z)| ≤
      2 * k₁ * (1 + k₁ + k₁ * k₂) * (2 + k₂ + k₂ ^ 2 + 3 * k₂ ^ 3) *
        (1 + polarStateNorm Θ ^ 8) * polarStateNorm Θ := by
  obtain ⟨hs0, hρ_le, _, hzb_le, _, _, _, _, _, _, _⟩ := normalized_basic_bounds hk₂ hρ
  set s := polarStateNorm Θ
  set δ := Θ.1 * Θ.2.1
  set z := Θ.1 * Θ.2.2.1
  set γ := gammaOfNormalized k₂ Θ
  set N := normFactor (k₂ * δ)
  set p1 := psi1 z γ
  set p2 := psi2 z γ
  have hN1 : 1 ≤ N := one_le_normFactor _
  have hNpos : 0 < N := normFactor_pos _
  have hNsq1 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
  have hp1 : |p1| ≤ 1 := abs_psi1_le_one _ _
  have hp2 : |p2| ≤ 1 := abs_psi2_le_one _ _
  have hδ_le : |δ| ≤ s ^ 2 := abs_delta_le hρ
  have hz_le : |z| ≤ s ^ 2 := by
    dsimp [z]
    rw [abs_mul, sq]
    exact mul_le_mul hρ_le hzb_le (abs_nonneg _) hs0
  have hN_ub : N ≤ 1 + k₂ * s ^ 2 := by
    calc N ≤ 1 + |k₂ * δ| := normFactor_le_one_add_abs _
      _ = 1 + k₂ * |δ| := by rw [abs_mul, abs_of_nonneg hk₂]
      _ ≤ 1 + k₂ * s ^ 2 := by nlinarith
  have hvel : |Θ.1 * Θ.2.2.2 + k₁ * N * Θ.1| ≤ k₁ * s + s ^ 2 + k₁ * k₂ * s ^ 3 := by
    have h1 := abs_v_le hk₁ hk₂ hρ
    have hkd : k₂ * Θ.1 * Θ.2.1 = k₂ * δ := by ring
    have hkm : k₁ * N * Θ.1 = k₁ * Θ.1 * normFactor (k₂ * Θ.1 * Θ.2.1) := by
      rw [hkd]
      ring
    rw [hkm]
    have h1' : |Θ.1 * Θ.2.2.2 + k₁ * Θ.1 * normFactor (k₂ * Θ.1 * Θ.2.1)| ≤
        k₁ * s + s ^ 2 + k₁ * k₂ * s ^ 3 := by
      linarith
    exact h1'
  have hbr : |1 + k₂ ^ 3 * δ ^ 2 / N ^ 2 -
      N * (p1 + k₂ ^ 2 * δ / N ^ 2 * p2) * z| ≤
      1 + s ^ 2 + (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 4 := by
    have ht1 : k₂ ^ 3 * δ ^ 2 / N ^ 2 ≤ k₂ ^ 3 * s ^ 4 := by
      have hsq : δ ^ 2 ≤ s ^ 4 := by
        have h := pow_le_pow_left₀ (abs_nonneg δ) hδ_le 2
        rw [sq_abs] at h
        nlinarith [show (s ^ 2) ^ 2 = s ^ 4 by ring]
      exact (div_le_self (by positivity) hNsq1).trans
        (mul_le_mul_of_nonneg_left hsq (by positivity))
    have ht2 : |N * p1 * z| ≤ (1 + k₂ * s ^ 2) * s ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hNpos.le]
      calc N * |p1| * |z| ≤ (1 + k₂ * s ^ 2) * 1 * s ^ 2 :=
            mul_le_mul (mul_le_mul hN_ub hp1 (abs_nonneg _) (by positivity)) hz_le
              (abs_nonneg _) (by positivity)
        _ = (1 + k₂ * s ^ 2) * s ^ 2 := by ring
    have ht3 : |k₂ ^ 2 * δ / N * p2 * z| ≤ k₂ ^ 2 * s ^ 4 := by
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hNpos.le]
      have hdiv : k₂ ^ 2 * |δ| / N ≤ k₂ ^ 2 * s ^ 2 :=
        (div_le_self (by positivity) hN1).trans (mul_le_mul_of_nonneg_left hδ_le (by positivity))
      calc k₂ ^ 2 * |δ| / N * |p2| * |z|
          ≤ k₂ ^ 2 * s ^ 2 * 1 * s ^ 2 :=
            mul_le_mul (mul_le_mul hdiv hp2 (abs_nonneg _) (by positivity)) hz_le
              (abs_nonneg _) (by positivity)
        _ = k₂ ^ 2 * s ^ 4 := by ring
    have hsplit : 1 + k₂ ^ 3 * δ ^ 2 / N ^ 2 - N * (p1 + k₂ ^ 2 * δ / N ^ 2 * p2) * z =
        (1 + k₂ ^ 3 * δ ^ 2 / N ^ 2) - N * p1 * z - k₂ ^ 2 * δ / N * p2 * z := by
      field_simp [hNpos.ne']
      ring
    rw [hsplit]
    have htri1 := abs_sub ((1 + k₂ ^ 3 * δ ^ 2 / N ^ 2) - N * p1 * z) (k₂ ^ 2 * δ / N * p2 * z)
    have htri2 := abs_sub (1 + k₂ ^ 3 * δ ^ 2 / N ^ 2) (N * p1 * z)
    have hpos1 : |1 + k₂ ^ 3 * δ ^ 2 / N ^ 2| = 1 + k₂ ^ 3 * δ ^ 2 / N ^ 2 :=
      abs_of_nonneg (by positivity)
    linarith
  have hprod : |k₁ * (Θ.1 * Θ.2.2.2 + k₁ * N * Θ.1) *
      (1 + k₂ ^ 3 * δ ^ 2 / N ^ 2 - N * (p1 + k₂ ^ 2 * δ / N ^ 2 * p2) * z)| ≤
      k₁ * ((k₁ * s + s ^ 2 + k₁ * k₂ * s ^ 3) *
        (1 + s ^ 2 + (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 4)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hk₁, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hvel hbr (abs_nonneg _) (by positivity)) hk₁
  have hexp : (k₁ * s + s ^ 2 + k₁ * k₂ * s ^ 3) *
      (1 + s ^ 2 + (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 4) =
      k₁ * s + s ^ 2 + (k₁ + k₁ * k₂) * s ^ 3 + s ^ 4 +
        (k₁ * k₂ + k₁ * (k₂ + k₂ ^ 2 + k₂ ^ 3)) * s ^ 5 +
        (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 6 + k₁ * k₂ * (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 7 := by ring
  have hS := pow_le_one_add_pow_eight hs0 (j := 1) le_rfl (by omega)
  have hs2 := pow_le_one_add_pow_eight hs0 (j := 2) (by omega) (by omega)
  have hs3 := pow_le_one_add_pow_eight hs0 (j := 3) (by omega) (by omega)
  have hs4 := pow_le_one_add_pow_eight hs0 (j := 4) (by omega) (by omega)
  have hs5 := pow_le_one_add_pow_eight hs0 (j := 5) (by omega) (by omega)
  have hs6 := pow_le_one_add_pow_eight hs0 (j := 6) (by omega) (by omega)
  have hs7 := pow_le_one_add_pow_eight hs0 (j := 7) (by omega) (by omega)
  have hsum_poly : k₁ * s + s ^ 2 + (k₁ + k₁ * k₂) * s ^ 3 + s ^ 4 +
      (k₁ * k₂ + k₁ * (k₂ + k₂ ^ 2 + k₂ ^ 3)) * s ^ 5 +
      (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 6 + k₁ * k₂ * (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 7 ≤
      2 * (1 + k₁ + k₁ * k₂) * (2 + k₂ + k₂ ^ 2 + 3 * k₂ ^ 3) * ((1 + s ^ 8) * s) := by
    have h_1 : k₁ * s ≤ k₁ * ((1 + s ^ 8) * s) := by
      simpa using mul_le_mul_of_nonneg_left hS hk₁
    have h_3 := mul_le_mul_of_nonneg_left hs3 (by positivity : 0 ≤ k₁ + k₁ * k₂)
    have h_5 := mul_le_mul_of_nonneg_left hs5
      (by positivity : 0 ≤ k₁ * k₂ + k₁ * (k₂ + k₂ ^ 2 + k₂ ^ 3))
    have h_6 := mul_le_mul_of_nonneg_left hs6 (by positivity : 0 ≤ k₂ + k₂ ^ 2 + k₂ ^ 3)
    have h_7 := mul_le_mul_of_nonneg_left hs7
      (by positivity : 0 ≤ k₁ * k₂ * (k₂ + k₂ ^ 2 + k₂ ^ 3))
    have h_2 := mul_le_mul_of_nonneg_left hs2 (zero_le_one : (0 : ℝ) ≤ 1)
    have h_4 := mul_le_mul_of_nonneg_left hs4 (zero_le_one : (0 : ℝ) ≤ 1)
    have hcoeff_sum : k₁ + 1 + (k₁ + k₁ * k₂) + 1 + (k₁ * k₂ + k₁ * (k₂ + k₂ ^ 2 + k₂ ^ 3)) +
        (k₂ + k₂ ^ 2 + k₂ ^ 3) + k₁ * k₂ * (k₂ + k₂ ^ 2 + k₂ ^ 3) =
        2 + k₂ + k₂ ^ 2 + k₂ ^ 3 + k₁ * (2 + 3 * k₂ + 2 * k₂ ^ 2 + 2 * k₂ ^ 3 + k₂ ^ 4) := by
      ring
    have hcoeff_ub :
        2 + k₂ + k₂ ^ 2 + k₂ ^ 3 + k₁ * (2 + 3 * k₂ + 2 * k₂ ^ 2 + 2 * k₂ ^ 3 + k₂ ^ 4) ≤
          2 * (1 + k₁ + k₁ * k₂) * (2 + k₂ + k₂ ^ 2 + 3 * k₂ ^ 3) := by
      have hrem : 0 ≤ 2 + k₂ + k₂ ^ 2 + 5 * k₂ ^ 3 +
          k₁ * (2 + 3 * k₂ + 2 * k₂ ^ 2 + 6 * k₂ ^ 3 + 5 * k₂ ^ 4) := by positivity
      linarith
    have hsum1 : k₁ * s + s ^ 2 + (k₁ + k₁ * k₂) * s ^ 3 + s ^ 4 +
        (k₁ * k₂ + k₁ * (k₂ + k₂ ^ 2 + k₂ ^ 3)) * s ^ 5 +
        (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 6 + k₁ * k₂ * (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 7 ≤
        (k₁ + 1 + (k₁ + k₁ * k₂) + 1 + (k₁ * k₂ + k₁ * (k₂ + k₂ ^ 2 + k₂ ^ 3)) +
          (k₂ + k₂ ^ 2 + k₂ ^ 3) + k₁ * k₂ * (k₂ + k₂ ^ 2 + k₂ ^ 3)) * ((1 + s ^ 8) * s) := by
      have hsum_add : k₁ * s + s ^ 2 + (k₁ + k₁ * k₂) * s ^ 3 + s ^ 4 +
          (k₁ * k₂ + k₁ * (k₂ + k₂ ^ 2 + k₂ ^ 3)) * s ^ 5 +
          (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 6 + k₁ * k₂ * (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 7 ≤
          k₁ * ((1 + s ^ 8) * s) + 1 * ((1 + s ^ 8) * s) +
            (k₁ + k₁ * k₂) * ((1 + s ^ 8) * s) + 1 * ((1 + s ^ 8) * s) +
            (k₁ * k₂ + k₁ * (k₂ + k₂ ^ 2 + k₂ ^ 3)) * ((1 + s ^ 8) * s) +
            (k₂ + k₂ ^ 2 + k₂ ^ 3) * ((1 + s ^ 8) * s) +
            k₁ * k₂ * (k₂ + k₂ ^ 2 + k₂ ^ 3) * ((1 + s ^ 8) * s) := by linarith
      linarith [show k₁ * ((1 + s ^ 8) * s) + 1 * ((1 + s ^ 8) * s) +
            (k₁ + k₁ * k₂) * ((1 + s ^ 8) * s) + 1 * ((1 + s ^ 8) * s) +
            (k₁ * k₂ + k₁ * (k₂ + k₂ ^ 2 + k₂ ^ 3)) * ((1 + s ^ 8) * s) +
            (k₂ + k₂ ^ 2 + k₂ ^ 3) * ((1 + s ^ 8) * s) +
            k₁ * k₂ * (k₂ + k₂ ^ 2 + k₂ ^ 3) * ((1 + s ^ 8) * s) =
          (k₁ + 1 + (k₁ + k₁ * k₂) + 1 + (k₁ * k₂ + k₁ * (k₂ + k₂ ^ 2 + k₂ ^ 3)) +
            (k₂ + k₂ ^ 2 + k₂ ^ 3) + k₁ * k₂ * (k₂ + k₂ ^ 2 + k₂ ^ 3)) *
            ((1 + s ^ 8) * s) by ring]
    rw [hcoeff_sum] at hsum1
    exact hsum1.trans (mul_le_mul_of_nonneg_right hcoeff_ub (by positivity))
  have hfinal : k₁ * ((k₁ * s + s ^ 2 + k₁ * k₂ * s ^ 3) *
      (1 + s ^ 2 + (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 4)) ≤
      2 * k₁ * (1 + k₁ + k₁ * k₂) * (2 + k₂ + k₂ ^ 2 + 3 * k₂ ^ 3) * (1 + s ^ 8) * s := by
    calc k₁ * ((k₁ * s + s ^ 2 + k₁ * k₂ * s ^ 3) *
          (1 + s ^ 2 + (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 4))
        = k₁ * (k₁ * s + s ^ 2 + (k₁ + k₁ * k₂) * s ^ 3 + s ^ 4 +
            (k₁ * k₂ + k₁ * (k₂ + k₂ ^ 2 + k₂ ^ 3)) * s ^ 5 +
            (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 6 + k₁ * k₂ * (k₂ + k₂ ^ 2 + k₂ ^ 3) * s ^ 7) := by
          rw [hexp]
      _ ≤ k₁ * (2 * (1 + k₁ + k₁ * k₂) * (2 + k₂ + k₂ ^ 2 + 3 * k₂ ^ 3) * ((1 + s ^ 8) * s)) :=
          mul_le_mul_of_nonneg_left hsum_poly hk₁
      _ = 2 * k₁ * (1 + k₁ + k₁ * k₂) * (2 + k₂ + k₂ ^ 2 + 3 * k₂ ^ 3) * (1 + s ^ 8) * s := by
          ring
  exact hprod.trans hfinal

/-- Pointwise acceleration bound
`|closedLoopAccel L k₁ k₂ k₃ k₄ Θ| ≤ C̃_α (1 + |Θ|_{\mathcal{S}}^8) |Θ|_{\mathcal{S}}`
of `(41)` whenever `L > 0`, `k₁ > 0`, `k₂ ≥ 1`, `k₃ ≥ 0`, `k₄ ≥ 0`, `0 ≤ Θ.1`. -/
theorem abs_closedLoopAccel_le {L k₁ k₂ k₃ k₄ : ℝ} (hL : 0 < L) (hk₁ : 0 < k₁)
    (hk₂ : 1 ≤ k₂) (hk₃ : 0 ≤ k₃) (hk₄ : 0 ≤ k₄) {Θ : ℝ × ℝ × ℝ × ℝ} (hρ : 0 ≤ Θ.1) :
    |closedLoopAccel L k₁ k₂ k₃ k₄ Θ| ≤
      accelConstBase L k₁ k₂ k₃ k₄ * (1 + polarStateNorm Θ ^ 8) * polarStateNorm Θ := by
  rw [closedLoopAccel_def, accelFirstLaw_def]
  have hkd : k₂ * (Θ.1 * Θ.2.1) = k₂ * Θ.1 * Θ.2.1 := by ring
  have hγ : Θ.1 * Θ.2.2.1 - Real.arctan (k₂ * Θ.1 * Θ.2.1) = gammaOfNormalized k₂ Θ := rfl
  dsimp only
  rw [hkd, hγ]
  have h1 := abs_hatA_and_tildeA_le hL hk₁ hk₂ hk₃ hk₄ hρ
  have h2 := abs_accel_correction_le hk₁.le (by linarith : 0 ≤ k₂) hρ
  dsimp only at h2
  rw [hkd] at h2
  have hsub := abs_sub (closedLoopTildeAccel L k₁ k₂ k₃ k₄ Θ)
    (k₁ * (Θ.1 * Θ.2.2.2 + k₁ * normFactor (k₂ * Θ.1 * Θ.2.1) * Θ.1) *
      (1 + k₂ ^ 3 * (Θ.1 * Θ.2.1) ^ 2 / normFactor (k₂ * Θ.1 * Θ.2.1) ^ 2 -
        normFactor (k₂ * Θ.1 * Θ.2.1) *
          (psi1 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ) +
            k₂ ^ 2 * (Θ.1 * Θ.2.1) / normFactor (k₂ * Θ.1 * Θ.2.1) ^ 2 *
              psi2 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ)) *
          (Θ.1 * Θ.2.2.1)))
  have hring : accelConstBase L k₁ k₂ k₃ k₄ * (1 + polarStateNorm Θ ^ 8) * polarStateNorm Θ =
      (2 * k₄ + 2 * k₂ + 8 + 2 * k₁ + k₁ * k₂ + 4 * (steeringConstBase L k₁ k₂ k₃ / L)) *
          (1 + polarStateNorm Θ ^ 8) * polarStateNorm Θ +
        2 * k₁ * (1 + k₁ + k₁ * k₂) * (2 + k₂ + k₂ ^ 2 + 3 * k₂ ^ 3) *
          (1 + polarStateNorm Θ ^ 8) * polarStateNorm Θ := by
    rw [accelConstBase]
    ring
  linarith

end PointwiseBounds

/-! ### Proposition 1 and Remark 2: Uniform Global Exponential Output Stability -/

section Proposition1AndRemark2

/-- Explicit Proposition 1 bounds along closed-loop trajectories `(2)`/`(20)` on `polarStateSpace`
with `C = 8 C̲`, `C_φ = 32 C̃_φ`, `C_a = 512 C̃_α`, and `λ = decayRate k₁ k₂ k₃ k₄`. -/
theorem polar_output_exp_stability_explicit {L k₁ k₂ k₃ k₄ : ℝ}
    (hL : 0 < L) (hk₁ : 0 < k₁) (hk₂ : 1 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    {t₀ : ℝ} {q₀ : ℝ × ℝ × ℝ × ℝ} (hq₀ : q₀ ∈ polarStateSpace) {q : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hq : IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
      polarStateSpace t₀ q₀ q) :
    let Θ₀ := polarToNormalized k₁ k₂ q₀
    let Θ : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦ polarToNormalized k₁ k₂ (q t)
    let lam := decayRate k₁ k₂ k₃ k₄
    ∀ t ≥ t₀,
      polarStateNorm (q t) ≤
        polarOutputConst k₁ k₂ * (1 + polarStateNorm Θ₀ ^ 2) *
          polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) ∧
      |closedLoopSteering L k₁ k₂ k₃ (Θ t)| ≤
        steeringConst L k₁ k₂ k₃ * (1 + polarStateNorm Θ₀ ^ 4) *
          polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) ∧
      |closedLoopAccel L k₁ k₂ k₃ k₄ (Θ t)| ≤
        accelConst L k₁ k₂ k₃ k₄ * (1 + polarStateNorm Θ₀ ^ 8) *
          polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) := by
  intro Θ₀ Θ lam t ht
  have hΘ : IsForwardODESolFrom (fun _ ↦ normalizedClosedLoopField L k₁ k₂ k₃ k₄)
      polarStateSpace t₀ Θ₀ Θ :=
    isForwardODESolFrom_normalizedClosedLoop_of_polarClosedLoop hL.ne' hk₁.ne' hq
  have hΘ₀_mem : Θ₀ ∈ polarStateSpace := polarToNormalized_mem_polarStateSpace.mpr hq₀
  have hΘt_mem : Θ t ∈ polarStateSpace := hΘ.2.1 t ht
  have hdecay : polarStateNorm (Θ t) ≤
      2 * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) :=
    normalized_exp_stability_explicit hΘ₀_mem.le ⟨hΘ.1, fun _ _ ↦ Set.mem_univ _, hΘ.2.2⟩ t ht
  have hexp_pos : 0 < Real.exp (-lam * (t - t₀)) := Real.exp_pos _
  have hlam : 0 < lam := decayRate_pos hk₁ hk₂ hk₃ hk₄
  have hexp_le_one : Real.exp (-lam * (t - t₀)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sub_nonneg.mpr ht]
  have hΘt_le : polarStateNorm (Θ t) ≤ 2 * polarStateNorm Θ₀ := by
    calc polarStateNorm (Θ t)
        ≤ 2 * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) := hdecay
      _ ≤ 2 * polarStateNorm Θ₀ * 1 :=
          mul_le_mul_of_nonneg_left hexp_le_one
            (mul_nonneg zero_le_two (polarStateNorm_nonneg hΘ₀_mem.le))
      _ = 2 * polarStateNorm Θ₀ := mul_one _
  have hpow2 : 1 + polarStateNorm (Θ t) ^ 2 ≤ 4 * (1 + polarStateNorm Θ₀ ^ 2) := by
    have hp := pow_le_pow_left₀ (polarStateNorm_nonneg hΘt_mem.le) hΘt_le 2
    nlinarith [sq_nonneg (polarStateNorm Θ₀)]
  have hpow4 : 1 + polarStateNorm (Θ t) ^ 4 ≤ 16 * (1 + polarStateNorm Θ₀ ^ 4) := by
    have hp := pow_le_pow_left₀ (polarStateNorm_nonneg hΘt_mem.le) hΘt_le 4
    nlinarith [pow_nonneg (polarStateNorm_nonneg hΘ₀_mem.le) 4]
  have hpow8 : 1 + polarStateNorm (Θ t) ^ 8 ≤ 256 * (1 + polarStateNorm Θ₀ ^ 8) := by
    have hp := pow_le_pow_left₀ (polarStateNorm_nonneg hΘt_mem.le) hΘt_le 8
    nlinarith [pow_nonneg (polarStateNorm_nonneg hΘ₀_mem.le) 8]
  refine ⟨?_, ?_, ?_⟩
  · have hq_eq : q t = normalizedToPolar k₁ k₂ (Θ t) :=
      (normalizedToPolar_polarToNormalized (hq.2.1 t ht)).symm
    have hpt := polarStateNorm_normalizedToPolar_le (k₁ := k₁) (k₂ := k₂) hk₁.le (by linarith)
      hΘt_mem.le
    rw [← hq_eq] at hpt
    have hCbase : 0 ≤ polarOutputConstBase k₁ k₂ := by
      have := polarOutputConst_pos k₂ hk₁
      rw [polarOutputConst] at this
      linarith
    calc polarStateNorm (q t)
        ≤ polarOutputConstBase k₁ k₂ * (1 + polarStateNorm (Θ t) ^ 2) *
            polarStateNorm (Θ t) := hpt
      _ ≤ polarOutputConstBase k₁ k₂ * (4 * (1 + polarStateNorm Θ₀ ^ 2)) *
            (2 * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hCbase) hdecay
            (polarStateNorm_nonneg hΘt_mem.le) (by positivity)
      _ = polarOutputConst k₁ k₂ * (1 + polarStateNorm Θ₀ ^ 2) *
            polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) := by
          rw [polarOutputConst]
          ring
  · have hpt := abs_closedLoopSteering_le (L := L) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃)
      hL hk₁ (by linarith) hk₃.le hΘt_mem.le
    have hSbase : 0 ≤ steeringConstBase L k₁ k₂ k₃ := by
      have := steeringConst_pos hL hk₁ hk₂ hk₃
      rw [steeringConst] at this
      linarith
    calc |closedLoopSteering L k₁ k₂ k₃ (Θ t)|
        ≤ steeringConstBase L k₁ k₂ k₃ * (1 + polarStateNorm (Θ t) ^ 4) *
            polarStateNorm (Θ t) := hpt
      _ ≤ steeringConstBase L k₁ k₂ k₃ * (16 * (1 + polarStateNorm Θ₀ ^ 4)) *
            (2 * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow4 hSbase) hdecay
            (polarStateNorm_nonneg hΘt_mem.le) (by positivity)
      _ = steeringConst L k₁ k₂ k₃ * (1 + polarStateNorm Θ₀ ^ 4) *
            polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) := by
          rw [steeringConst]
          ring
  · have hpt := abs_closedLoopAccel_le (L := L) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄)
      hL hk₁ hk₂.le hk₃.le hk₄.le hΘt_mem.le
    have hAbase : 0 ≤ accelConstBase L k₁ k₂ k₃ k₄ := by
      have := accelConst_pos hL.ne' hk₁ hk₂ hk₃ hk₄
      rw [accelConst] at this
      linarith
    calc |closedLoopAccel L k₁ k₂ k₃ k₄ (Θ t)|
        ≤ accelConstBase L k₁ k₂ k₃ k₄ * (1 + polarStateNorm (Θ t) ^ 8) *
            polarStateNorm (Θ t) := hpt
      _ ≤ accelConstBase L k₁ k₂ k₃ k₄ * (256 * (1 + polarStateNorm Θ₀ ^ 8)) *
            (2 * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow8 hAbase) hdecay
            (polarStateNorm_nonneg hΘt_mem.le) (by positivity)
      _ = accelConst L k₁ k₂ k₃ k₄ * (1 + polarStateNorm Θ₀ ^ 8) *
            polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) := by
          rw [accelConst]
          ring

/-- Proposition 1 (`prop:output_stab`): for `L > 0`, `k₁, k₃, k₄ > 0`, `k₂ > 1`, there exist
`C, C_φ, C_a, λ > 0` such that along every closed-loop polar trajectory on `polarStateSpace`,
`(28)`–`(30)` hold for all `t ≥ t₀`. -/
theorem polar_output_exp_stability {L k₁ k₂ k₃ k₄ : ℝ}
    (hL : 0 < L) (hk₁ : 0 < k₁) (hk₂ : 1 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    ∃ C > (0 : ℝ), ∃ Cφ > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ lam > (0 : ℝ),
      ∀ t₀ : ℝ, ∀ q₀ ∈ polarStateSpace, ∀ q : ℝ → ℝ × ℝ × ℝ × ℝ,
        IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
          polarStateSpace t₀ q₀ q →
        let Θ₀ := polarToNormalized k₁ k₂ q₀
        let Θ : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦ polarToNormalized k₁ k₂ (q t)
        ∀ t ≥ t₀,
          polarStateNorm (q t) ≤
            C * (1 + polarStateNorm Θ₀ ^ 2) * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) ∧
          |closedLoopSteering L k₁ k₂ k₃ (Θ t)| ≤
            Cφ * (1 + polarStateNorm Θ₀ ^ 4) * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) ∧
          |closedLoopAccel L k₁ k₂ k₃ k₄ (Θ t)| ≤
            Ca * (1 + polarStateNorm Θ₀ ^ 8) * polarStateNorm Θ₀ * Real.exp (-lam * (t - t₀)) := by
  refine ⟨polarOutputConst k₁ k₂, polarOutputConst_pos k₂ hk₁,
    steeringConst L k₁ k₂ k₃, steeringConst_pos hL hk₁ hk₂ hk₃,
    accelConst L k₁ k₂ k₃ k₄, accelConst_pos hL.ne' hk₁ hk₂ hk₃ hk₄,
    decayRate k₁ k₂ k₃ k₄, decayRate_pos hk₁ hk₂ hk₃ hk₄,
    fun t₀ q₀ hq₀ q hq ↦ polar_output_exp_stability_explicit hL hk₁ hk₂ hk₃ hk₄ hq₀ hq⟩

/-- Remark 2 witness: for `q₀ = (ε, 1, 0, 0) ∈ polarStateSpace` with `ε > 0`,
`|q₀|_{\mathcal{S}} = ε + 1` remains bounded as `ε → 0⁺` while
`|polarToNormalized k₁ k₂ q₀|_{\mathcal{S}} ≥ 1 / ε → ∞`. -/
theorem normalized_norm_blowup_witness (k₁ k₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let q₀ : ℝ × ℝ × ℝ × ℝ := (ε, 1, 0, 0)
    q₀ ∈ polarStateSpace ∧
      polarStateNorm q₀ = ε + 1 ∧
      1 / ε ≤ polarStateNorm (polarToNormalized k₁ k₂ q₀) := by
  refine ⟨hε, by simp [polarStateNorm_apply], ?_⟩
  simp only [polarToNormalized_apply, polarStateNorm_apply, one_div]
  have h1 : 0 ≤ ε := hε.le
  have h2 : 0 ≤ |(0 + Real.arctan (k₂ * 1)) / ε| := abs_nonneg _
  have h3 : 0 ≤ |0 / ε - k₁ * normFactor (k₂ * 1)| := abs_nonneg _
  have hεinv : ε⁻¹ ≤ |ε⁻¹| := le_abs_self _
  linarith

/-- Remark 2 (small control property): `closedLoopSteering L k₁ k₂ k₃ Θ → 0` as `Θ → 0`. -/
theorem closedLoopSteering_tendsto_zero (L k₁ k₂ k₃ : ℝ) :
    Tendsto (closedLoopSteering L k₁ k₂ k₃) (𝓝 0) (𝓝 0) := by
  have h0 : closedLoopSteering L k₁ k₂ k₃ 0 = 0 := by
    simp [closedLoopSteering_def, steeringLaw_def, tildeVarphiLaw_def]
  have hcont := (contDiff_closedLoopSteering L k₁ k₂ k₃).continuous.continuousAt (x := 0) |>.tendsto
  simpa [h0] using hcont

/-- Remark 2 (small control property): `closedLoopAccel L k₁ k₂ k₃ k₄ Θ → 0` as `Θ → 0`. -/
theorem closedLoopAccel_tendsto_zero (L k₁ k₂ k₃ k₄ : ℝ) :
    Tendsto (closedLoopAccel L k₁ k₂ k₃ k₄) (𝓝 0) (𝓝 0) := by
  have h0 : closedLoopAccel L k₁ k₂ k₃ k₄ 0 = 0 := by
    simp [closedLoopAccel_def, accelFirstLaw_def, closedLoopTildeAccel_def, tildeAccelLaw_def]
  have hcont := (contDiff_closedLoopAccel L k₁ k₂ k₃ k₄).continuous.continuousAt (x := 0) |>.tendsto
  simpa [h0] using hcont

/-- Remark 2 (high-speed small-distance transient): for `q₀ = (ε, 0, 0, v₀) ∈ polarStateSpace` with
`ε > 0`, `|v̄₀| = |v₀ / ε - k₁|`, so `|v₀| / ε - |k₁| ≤ |polarToNormalized k₁ k₂ q₀|_{\mathcal{S}}`.
-/
theorem normalized_velocity_large_transient {k₁ k₂ ε v₀ : ℝ} (hε : 0 < ε) :
    let q₀ : ℝ × ℝ × ℝ × ℝ := (ε, 0, 0, v₀)
    |v₀| / ε - |k₁| ≤ polarStateNorm (polarToNormalized k₁ k₂ q₀) := by
  simp only [polarToNormalized_apply, polarStateNorm_apply, mul_zero, Real.arctan_zero, add_zero,
    zero_div, normFactor_def, sq, Real.sqrt_one, mul_one, abs_zero]
  have hrev := abs_sub_abs_le_abs_sub (v₀ / ε) k₁
  rw [abs_div, abs_of_nonneg hε.le] at hrev
  have hε0 : 0 ≤ ε := hε.le
  linarith

end Proposition1AndRemark2

end Papers.arxiv_2607_26442
