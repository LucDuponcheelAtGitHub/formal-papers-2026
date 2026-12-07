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

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Papers.arxiv_2607_26442.Models

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Backstepping Transformations, Range-Normalized Coordinates, and Control Laws

Formalizes the definitions, algebraic identities, smoothness properties, and feedback laws of
Section 3 of *Global Exponential Stabilization of the Kinematic Bicycle Model of a Car in Polar
Coordinates* (`arXiv:2607.26442v2`): the smooth bounded trigonometric functions $\psi_1, \psi_2$,
the normalization factor $N(s) = \sqrt{1 + s^2}$, the strict-feedback reformulations, the
backstepping and range-normalized coordinate transformations, and the smooth feedback laws.

## Main declarations

- `Papers.arxiv_2607_26442.psi1`, `Papers.arxiv_2607_26442.psi2`: smooth bounded extensions of
  $(\cos(r - s) - \cos s) / r$ and $(\sin(r - s) + \sin s) / r$ via `Real.sinc`, with
  `abs_psi1_le_one`, `abs_psi2_le_one`, `hasDerivAt_psi1_snd`, `contDiff_psi1`, `contDiff_psi2`.
- `Papers.arxiv_2607_26442.normFactor`: $N(s) = \sqrt{1 + s^2}$ with trigonometric arctan
  identities and $C^\infty$ smoothness.
- `Papers.arxiv_2607_26442.polarToBackstep1`, `Papers.arxiv_2607_26442.backstep1ToPolar`,
  `Papers.arxiv_2607_26442.polarToBackstep2`, `Papers.arxiv_2607_26442.backstep2ToPolar`,
  `Papers.arxiv_2607_26442.polarToNormalized`, `Papers.arxiv_2607_26442.normalizedToPolar`:
  backstepping and range-normalized coordinate maps and their inverses on $\mathcal{S}$.
- `Papers.arxiv_2607_26442.backstep1Field`, `Papers.arxiv_2607_26442.backstep2Field`,
  `Papers.arxiv_2607_26442.accelFirstLaw`, `Papers.arxiv_2607_26442.tildeAccelLaw`,
  `Papers.arxiv_2607_26442.steeringLaw`, `Papers.arxiv_2607_26442.tildeVarphiLaw`,
  `Papers.arxiv_2607_26442.hatAccelLaw`: intermediate strict-feedback vector fields and control
  laws.
- `Papers.arxiv_2607_26442.closedLoopSteering`, `Papers.arxiv_2607_26442.closedLoopHatAccel`,
  `Papers.arxiv_2607_26442.closedLoopTildeAccel`, `Papers.arxiv_2607_26442.closedLoopAccel`,
  `Papers.arxiv_2607_26442.normalizedOpenLoopField`,
  `Papers.arxiv_2607_26442.normalizedClosedLoopField`,
  `Papers.arxiv_2607_26442.polarClosedLoopField`: closed-loop laws and vector fields.

## Source correspondence

- Source: `CDC_Bicycle_Version2.tex` (`arXiv:2607.26442v2`),
  Section 3 & Section 4.1:
  - ,  `(5)`–`(6)`: `psi1`, `psi2`.
  -  `(7)`: `polarBicycleField_eq_backstep1`.
  -  `(9)`: `normFactor`.
  -  `(10)`,  `(11)`:
    `polarToBackstep1`, `backstep1Field`.
  -  `(12)`,  `(13)`,
     `(14)`: `polarToBackstep2`, `accelFirstLaw`,
    `backstep2Field`.
  - , ,  `(15)`–`(17)`:
    `polarToNormalized`, `normalizedToPolar`.
  -  `(18)`,  `(19)`,
     `(20)`: `tildeAccelLaw`, `steeringLaw`,
    `normalizedOpenLoopField`.
  -  `(21)`,  `(22)`: `tildeVarphiLaw`, `hatAccelLaw`,
    `closedLoopSteering`, `closedLoopHatAccel`, `closedLoopAccel`, `normalizedClosedLoopField`,
    `polarClosedLoopField`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_26442

open Filter Set Topology

/-! ### Smooth Bounded Auxiliary Functions $\psi_1$ and $\psi_2$ -/

section PsiFunctions

/-- Smooth bounded extension of `(\cos(r - s) - \cos s) / r` to all `(r, s) ∈ ℝ × ℝ`, expressed
via `Real.sinc (r / 2) * Real.sin (s - r / 2)`. -/
noncomputable def psi1 (r s : ℝ) : ℝ :=
  Real.sinc (r / 2) * Real.sin (s - r / 2)

/-- Definitional unfolding of `psi1`. -/
theorem psi1_def (r s : ℝ) : psi1 r s = Real.sinc (r / 2) * Real.sin (s - r / 2) := rfl

/-- Smooth bounded extension of `(\sin(r - s) + \sin s) / r = ∂ψ₁/∂s` to all `(r, s) ∈ ℝ × ℝ`,
expressed via `Real.sinc (r / 2) * Real.cos (s - r / 2)`. -/
noncomputable def psi2 (r s : ℝ) : ℝ :=
  Real.sinc (r / 2) * Real.cos (s - r / 2)

/-- Definitional unfolding of `psi2`. -/
theorem psi2_def (r s : ℝ) : psi2 r s = Real.sinc (r / 2) * Real.cos (s - r / 2) := rfl

/-- Value of `psi1` on the singular line `r = 0`: `psi1 0 s = Real.sin s`. -/
@[simp]
theorem psi1_zero (s : ℝ) : psi1 0 s = Real.sin s := by
  simp [psi1_def]

/-- Value of `psi2` on the singular line `r = 0`: `psi2 0 s = Real.cos s`. -/
@[simp]
theorem psi2_zero (s : ℝ) : psi2 0 s = Real.cos s := by
  simp [psi2_def]

/-- Exact algebraic identity `r * psi1 r s = cos (r - s) - cos s` for all `r, s ∈ ℝ`. -/
theorem mul_psi1 (r s : ℝ) : r * psi1 r s = Real.cos (r - s) - Real.cos s := by
  by_cases hr : r = 0
  · subst hr
    simp
  · have hhalf : r / 2 ≠ 0 := div_ne_zero hr two_ne_zero
    rw [psi1_def, Real.sinc_of_ne_zero hhalf]
    have htrig : 2 * Real.sin (r / 2) * Real.sin (s - r / 2) =
        Real.cos (r - s) - Real.cos s := by
      have h1 := Real.cos_sub (s - r / 2) (r / 2)
      have h2 := Real.cos_add (s - r / 2) (r / 2)
      have heq1 : s - r / 2 - r / 2 = -(r - s) := by ring
      have heq2 : s - r / 2 + r / 2 = s := by ring
      rw [heq1, Real.cos_neg] at h1
      rw [heq2] at h2
      linarith
    have hsimp : r * (Real.sin (r / 2) / (r / 2) * Real.sin (s - r / 2)) =
        2 * Real.sin (r / 2) * Real.sin (s - r / 2) := by
      field_simp [hr]
    rw [hsimp, htrig]

/-- Exact algebraic identity `r * psi2 r s = sin (r - s) + sin s` for all `r, s ∈ ℝ`. -/
theorem mul_psi2 (r s : ℝ) : r * psi2 r s = Real.sin (r - s) + Real.sin s := by
  by_cases hr : r = 0
  · subst hr
    simp
  · have hhalf : r / 2 ≠ 0 := div_ne_zero hr two_ne_zero
    rw [psi2_def, Real.sinc_of_ne_zero hhalf]
    have htrig : 2 * Real.sin (r / 2) * Real.cos (s - r / 2) =
        Real.sin (r - s) + Real.sin s := by
      have h1 := Real.sin_add (s - r / 2) (r / 2)
      have h2 := Real.sin_sub (s - r / 2) (r / 2)
      have heq1 : s - r / 2 + r / 2 = s := by ring
      have heq2 : s - r / 2 - r / 2 = -(r - s) := by ring
      rw [heq1] at h1
      rw [heq2, Real.sin_neg] at h2
      linarith
    have hsimp : r * (Real.sin (r / 2) / (r / 2) * Real.cos (s - r / 2)) =
        2 * Real.sin (r / 2) * Real.cos (s - r / 2) := by
      field_simp [hr]
    rw [hsimp, htrig]

/-- For `r ≠ 0`, `psi1 r s = (Real.cos (r - s) - Real.cos s) / r`. -/
theorem psi1_eq_div_of_ne_zero {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    psi1 r s = (Real.cos (r - s) - Real.cos s) / r := by
  rw [eq_div_iff hr, mul_comm, mul_psi1]

/-- For `r ≠ 0`, `psi2 r s = (Real.sin (r - s) + Real.sin s) / r`. -/
theorem psi2_eq_div_of_ne_zero {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    psi2 r s = (Real.sin (r - s) + Real.sin s) / r := by
  rw [eq_div_iff hr, mul_comm, mul_psi2]

/-- Partial derivative relation `∂ψ₁/∂s (r, s) = ψ₂(r, s)` on all of `ℝ × ℝ`. -/
theorem hasDerivAt_psi1_snd (r s : ℝ) : HasDerivAt (fun u ↦ psi1 r u) (psi2 r s) s := by
  have h1 : HasDerivAt (fun u ↦ Real.sin (u - r / 2)) (Real.cos (s - r / 2)) s := by
    simpa using ((hasDerivAt_id' s).sub_const (r / 2)).sin
  simpa [psi1_def, psi2_def] using h1.const_mul (Real.sinc (r / 2))

/-- Uniform bound `|psi1 r s| ≤ 1` for all `r, s ∈ ℝ`. -/
theorem abs_psi1_le_one (r s : ℝ) : |psi1 r s| ≤ 1 := by
  rw [psi1_def, abs_mul]
  calc |Real.sinc (r / 2)| * |Real.sin (s - r / 2)|
      ≤ 1 * 1 := mul_le_mul (Real.abs_sinc_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Uniform bound `|psi2 r s| ≤ 1` for all `r, s ∈ ℝ`. -/
theorem abs_psi2_le_one (r s : ℝ) : |psi2 r s| ≤ 1 := by
  rw [psi2_def, abs_mul]
  calc |Real.sinc (r / 2)| * |Real.cos (s - r / 2)|
      ≤ 1 * 1 := mul_le_mul (Real.abs_sinc_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Values at `r = 0` and integer multiples of `2π`: `psi1 0 (2 n π) = 0` and
`psi2 0 (2 n π) = 1`. -/
theorem psi1_zero_two_mul_int_pi (n : ℤ) : psi1 0 (2 * (n : ℝ) * Real.pi) = 0 := by
  rw [psi1_zero]
  simpa [mul_comm, mul_left_comm, mul_assoc] using Real.sin_int_mul_pi (2 * n)

/-- Value `psi2 0 (2 n π) = 1` for every `n : ℤ`. -/
theorem psi2_zero_two_mul_int_pi (n : ℤ) : psi2 0 (2 * (n : ℝ) * Real.pi) = 1 := by
  rw [psi2_zero]
  have h1 : (2 : ℝ) * (n : ℝ) * Real.pi = ((2 * n : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [h1, Real.cos_int_mul_pi, zpow_mul]
  norm_num

/-- Value `psi1 0 0 = 0`. -/
theorem psi1_zero_zero : psi1 0 0 = 0 := by simp

/-- Value `psi2 0 0 = 1`. -/
theorem psi2_zero_zero : psi2 0 0 = 1 := by simp

/-- Joint $C^\infty$ smoothness of `psi1` on `ℝ × ℝ`. -/
theorem contDiff_psi1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ psi1 p.1 p.2) := by
  have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ Real.sinc (p.1 / 2)) :=
    PaperLib.Real.contDiff_sinc.comp (contDiff_fst.div_const 2)
  have h2 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ Real.sin (p.2 - p.1 / 2)) :=
    Real.contDiff_sin.comp (contDiff_snd.sub (contDiff_fst.div_const 2))
  exact h1.mul h2

/-- Joint $C^\infty$ smoothness of `psi2` on `ℝ × ℝ`. -/
theorem contDiff_psi2 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ psi2 p.1 p.2) := by
  have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ Real.sinc (p.1 / 2)) :=
    PaperLib.Real.contDiff_sinc.comp (contDiff_fst.div_const 2)
  have h2 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ Real.cos (p.2 - p.1 / 2)) :=
    Real.contDiff_cos.comp (contDiff_snd.sub (contDiff_fst.div_const 2))
  exact h1.mul h2

/-- Limit characterization `psi1 r s → sin s` as `r → 0`. -/
theorem tendsto_psi1_zero (s : ℝ) : Tendsto (fun r ↦ psi1 r s) (𝓝 0) (𝓝 (Real.sin s)) := by
  have hc : Continuous (fun r : ℝ ↦ psi1 r s) :=
    contDiff_psi1.continuous.comp (continuous_id.prodMk continuous_const)
  simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto

/-- Limit characterization `psi2 r s → cos s` as `r → 0`. -/
theorem tendsto_psi2_zero (s : ℝ) : Tendsto (fun r ↦ psi2 r s) (𝓝 0) (𝓝 (Real.cos s)) := by
  have hc : Continuous (fun r : ℝ ↦ psi2 r s) :=
    contDiff_psi2.continuous.comp (continuous_id.prodMk continuous_const)
  simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto

end PsiFunctions

/-! ### Normalization Factor $N(s) = \sqrt{1 + s^2}$ -/

section NormFactor

/-- Normalization factor `N(s) = √(1 + s^2)` appearing in trigonometric arctan identities. -/
noncomputable def normFactor (s : ℝ) : ℝ :=
  Real.sqrt (1 + s ^ 2)

/-- Definitional unfolding of `normFactor`. -/
theorem normFactor_def (s : ℝ) : normFactor s = Real.sqrt (1 + s ^ 2) := rfl

/-- `normFactor s ≥ 1` for every `s ∈ ℝ`. -/
theorem one_le_normFactor (s : ℝ) : 1 ≤ normFactor s := by
  rw [normFactor_def]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])

/-- `normFactor s > 0` for every `s ∈ ℝ`. -/
theorem normFactor_pos (s : ℝ) : 0 < normFactor s :=
  lt_of_lt_of_le zero_lt_one (one_le_normFactor s)

/-- `normFactor s ≠ 0` for every `s ∈ ℝ`. -/
theorem normFactor_ne_zero (s : ℝ) : normFactor s ≠ 0 :=
  (normFactor_pos s).ne'

/-- `normFactor s ^ 2 = 1 + s ^ 2`. -/
@[simp]
theorem normFactor_sq (s : ℝ) : normFactor s ^ 2 = 1 + s ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Subadditive upper bound `normFactor s ≤ 1 + |s|`. -/
theorem normFactor_le_one_add_abs (s : ℝ) : normFactor s ≤ 1 + |s| := by
  rw [normFactor_def]
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  nlinarith [sq_abs s, abs_nonneg s]

/-- Reciprocal bound `(normFactor s)⁻¹ ≤ 1`. -/
theorem inv_normFactor_le_one (s : ℝ) : (normFactor s)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_normFactor s)

/-- Trigonometric identity `cos (arctan s) = 1 / N(s)`. -/
theorem cos_arctan_eq_inv_normFactor (s : ℝ) :
    Real.cos (Real.arctan s) = 1 / normFactor s := by
  rw [Real.cos_arctan, normFactor_def]

/-- Trigonometric identity `sin (arctan s) = s / N(s)`. -/
theorem sin_arctan_eq_div_normFactor (s : ℝ) :
    Real.sin (Real.arctan s) = s / normFactor s := by
  rw [Real.sin_arctan, normFactor_def]

/-- Derivative of `normFactor`: `N'(s) = s / N(s)`. -/
theorem hasDerivAt_normFactor (s : ℝ) :
    HasDerivAt normFactor (s / normFactor s) s := by
  have hinner : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_pow 2 s).const_add (1 : ℝ))
  have hpos : 1 + s ^ 2 ≠ 0 := by positivity
  have hrt := (Real.hasDerivAt_sqrt hpos).comp s hinner
  refine hrt.congr_deriv ?_
  rw [normFactor_def]
  have hne : Real.sqrt (1 + s ^ 2) ≠ 0 := normFactor_ne_zero s
  field_simp [hne]

/-- `normFactor` is $C^\infty$ smooth on `ℝ`. -/
theorem contDiff_normFactor : ContDiff ℝ (⊤ : WithTop ℕ∞) normFactor := by
  have hinner : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun s : ℝ ↦ 1 + s ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  exact hinner.sqrt (fun s ↦ by positivity)

end NormFactor

/-! ### Strict-Feedback Form and Coordinate Transformations -/

section Transformations

/-- Strict-feedback rewriting `(7)` of the polar bicycle vector field `(2)` for any auxiliary
variable `z ∈ ℝ`. -/
theorem polarBicycleField_eq_backstep1 (L a φ ρ δ γ v z : ℝ) :
    polarBicycleField L a φ (ρ, δ, γ, v) =
      (-v * Real.cos (z - γ) + v * psi1 z γ * z,
        -(v / ρ) * Real.sin (z - γ) + (v / ρ) * psi2 z γ * z,
        -(v / ρ) * Real.sin (z - γ) + (v / ρ) * psi2 z γ * z - (v / L) * φ, a) := by
  have h1 : z * psi1 z γ = Real.cos (z - γ) - Real.cos γ := mul_psi1 z γ
  have h2 : z * psi2 z γ = Real.sin (z - γ) + Real.sin γ := mul_psi2 z γ
  rw [polarBicycleField_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · linear_combination -v * h1
  · linear_combination -(v / ρ) * h2
  · linear_combination -(v / ρ) * h2

/-- First backstepping map `(ρ, δ, γ, v) ↦ (ρ, δ, γ + arctan(k₂ δ), v)` of `(10)`. -/
noncomputable def polarToBackstep1 (k₂ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (q.1, q.2.1, q.2.2.1 + Real.arctan (k₂ * q.2.1), q.2.2.2)

/-- Definitional unfolding of `polarToBackstep1`. -/
theorem polarToBackstep1_def (k₂ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    polarToBackstep1 k₂ q = (q.1, q.2.1, q.2.2.1 + Real.arctan (k₂ * q.2.1), q.2.2.2) := rfl

/-- Evaluation of `polarToBackstep1` on explicit coordinates. -/
@[simp]
theorem polarToBackstep1_apply (k₂ ρ δ γ v : ℝ) :
    polarToBackstep1 k₂ (ρ, δ, γ, v) = (ρ, δ, γ + Real.arctan (k₂ * δ), v) := rfl

/-- Inverse of `polarToBackstep1`: `(ρ, δ, z, v) ↦ (ρ, δ, z - arctan(k₂ δ), v)`. -/
noncomputable def backstep1ToPolar (k₂ : ℝ) (w : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (w.1, w.2.1, w.2.2.1 - Real.arctan (k₂ * w.2.1), w.2.2.2)

/-- Definitional unfolding of `backstep1ToPolar`. -/
theorem backstep1ToPolar_def (k₂ : ℝ) (w : ℝ × ℝ × ℝ × ℝ) :
    backstep1ToPolar k₂ w = (w.1, w.2.1, w.2.2.1 - Real.arctan (k₂ * w.2.1), w.2.2.2) := rfl

/-- Evaluation of `backstep1ToPolar` on explicit coordinates. -/
@[simp]
theorem backstep1ToPolar_apply (k₂ ρ δ z v : ℝ) :
    backstep1ToPolar k₂ (ρ, δ, z, v) = (ρ, δ, z - Real.arctan (k₂ * δ), v) := rfl

/-- Round-trip identity `backstep1ToPolar k₂ (polarToBackstep1 k₂ q) = q`. -/
@[simp]
theorem backstep1ToPolar_polarToBackstep1 (k₂ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    backstep1ToPolar k₂ (polarToBackstep1 k₂ q) = q := by
  rcases q with ⟨ρ, δ, γ, v⟩
  simp

/-- Round-trip identity `polarToBackstep1 k₂ (backstep1ToPolar k₂ w) = w`. -/
@[simp]
theorem polarToBackstep1_backstep1ToPolar (k₂ : ℝ) (w : ℝ × ℝ × ℝ × ℝ) :
    polarToBackstep1 k₂ (backstep1ToPolar k₂ w) = w := by
  rcases w with ⟨ρ, δ, z, v⟩
  simp

/-- First-backstepping polar vector field `(11)` in coordinates `(ρ, δ, z, v)`. -/
noncomputable def backstep1Field (L k₂ a φ : ℝ) (w : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let ρ := w.1
  let δ := w.2.1
  let z := w.2.2.1
  let v := w.2.2.2
  let γ := z - Real.arctan (k₂ * δ)
  let N := normFactor (k₂ * δ)
  (-v / N + v * psi1 z γ * z,
    -(v / ρ) * (k₂ * δ / N) + (v / ρ) * psi2 z γ * z,
    -(v / L) * φ - (v / ρ) * (1 + k₂ / N ^ 2) * (k₂ * δ / N - psi2 z γ * z),
    a)

/-- Definitional unfolding of `backstep1Field`. -/
theorem backstep1Field_def (L k₂ a φ : ℝ) (w : ℝ × ℝ × ℝ × ℝ) :
    backstep1Field L k₂ a φ w =
      let ρ := w.1
      let δ := w.2.1
      let z := w.2.2.1
      let v := w.2.2.2
      let γ := z - Real.arctan (k₂ * δ)
      let N := normFactor (k₂ * δ)
      (-v / N + v * psi1 z γ * z,
        -(v / ρ) * (k₂ * δ / N) + (v / ρ) * psi2 z γ * z,
        -(v / L) * φ - (v / ρ) * (1 + k₂ / N ^ 2) * (k₂ * δ / N - psi2 z γ * z),
        a) := rfl

/-- Second backstepping map `(ρ, δ, γ, v) ↦ (ρ, δ, z, v - k₁ N(k₂ δ) ρ)` combining `(10)` and
`(12)`. -/
noncomputable def polarToBackstep2 (k₁ k₂ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (q.1, q.2.1, q.2.2.1 + Real.arctan (k₂ * q.2.1),
    q.2.2.2 - k₁ * normFactor (k₂ * q.2.1) * q.1)

/-- Definitional unfolding of `polarToBackstep2`. -/
theorem polarToBackstep2_def (k₁ k₂ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    polarToBackstep2 k₁ k₂ q =
      (q.1, q.2.1, q.2.2.1 + Real.arctan (k₂ * q.2.1),
        q.2.2.2 - k₁ * normFactor (k₂ * q.2.1) * q.1) := rfl

/-- Evaluation of `polarToBackstep2` on explicit coordinates. -/
@[simp]
theorem polarToBackstep2_apply (k₁ k₂ ρ δ γ v : ℝ) :
    polarToBackstep2 k₁ k₂ (ρ, δ, γ, v) =
      (ρ, δ, γ + Real.arctan (k₂ * δ), v - k₁ * normFactor (k₂ * δ) * ρ) := rfl

/-- Inverse of `polarToBackstep2`: `(ρ, δ, z, v̂) ↦ (ρ, δ, z - arctan(k₂ δ), v̂ + k₁ N(k₂ δ) ρ)`.
-/
noncomputable def backstep2ToPolar (k₁ k₂ : ℝ) (w : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (w.1, w.2.1, w.2.2.1 - Real.arctan (k₂ * w.2.1),
    w.2.2.2 + k₁ * normFactor (k₂ * w.2.1) * w.1)

/-- Definitional unfolding of `backstep2ToPolar`. -/
theorem backstep2ToPolar_def (k₁ k₂ : ℝ) (w : ℝ × ℝ × ℝ × ℝ) :
    backstep2ToPolar k₁ k₂ w =
      (w.1, w.2.1, w.2.2.1 - Real.arctan (k₂ * w.2.1),
        w.2.2.2 + k₁ * normFactor (k₂ * w.2.1) * w.1) := rfl

/-- Evaluation of `backstep2ToPolar` on explicit coordinates. -/
@[simp]
theorem backstep2ToPolar_apply (k₁ k₂ ρ δ z vhat : ℝ) :
    backstep2ToPolar k₁ k₂ (ρ, δ, z, vhat) =
      (ρ, δ, z - Real.arctan (k₂ * δ), vhat + k₁ * normFactor (k₂ * δ) * ρ) := rfl

/-- Round-trip identity `backstep2ToPolar k₁ k₂ (polarToBackstep2 k₁ k₂ q) = q`. -/
@[simp]
theorem backstep2ToPolar_polarToBackstep2 (k₁ k₂ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    backstep2ToPolar k₁ k₂ (polarToBackstep2 k₁ k₂ q) = q := by
  rcases q with ⟨ρ, δ, γ, v⟩
  simp

/-- Round-trip identity `polarToBackstep2 k₁ k₂ (backstep2ToPolar k₁ k₂ w) = w`. -/
@[simp]
theorem polarToBackstep2_backstep2ToPolar (k₁ k₂ : ℝ) (w : ℝ × ℝ × ℝ × ℝ) :
    polarToBackstep2 k₁ k₂ (backstep2ToPolar k₁ k₂ w) = w := by
  rcases w with ⟨ρ, δ, z, vhat⟩
  simp

/-- First longitudinal acceleration feedback law `(13)` mapping auxiliary acceleration `ã` and
state `(ρ, δ, z, v̂)` to physical longitudinal acceleration `a`. -/
noncomputable def accelFirstLaw (k₁ k₂ atilde : ℝ) (w : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let ρ := w.1
  let δ := w.2.1
  let z := w.2.2.1
  let vhat := w.2.2.2
  let γ := z - Real.arctan (k₂ * δ)
  let N := normFactor (k₂ * δ)
  atilde - k₁ * (vhat + k₁ * N * ρ) *
    (1 + k₂ ^ 3 * δ ^ 2 / N ^ 2 -
      N * (psi1 z γ + k₂ ^ 2 * δ / N ^ 2 * psi2 z γ) * z)

/-- Definitional unfolding of `accelFirstLaw`. -/
theorem accelFirstLaw_def (k₁ k₂ atilde : ℝ) (w : ℝ × ℝ × ℝ × ℝ) :
    accelFirstLaw k₁ k₂ atilde w =
      let ρ := w.1
      let δ := w.2.1
      let z := w.2.2.1
      let vhat := w.2.2.2
      let γ := z - Real.arctan (k₂ * δ)
      let N := normFactor (k₂ * δ)
      atilde - k₁ * (vhat + k₁ * N * ρ) *
        (1 + k₂ ^ 3 * δ ^ 2 / N ^ 2 -
          N * (psi1 z γ + k₂ ^ 2 * δ / N ^ 2 * psi2 z γ) * z) := rfl

/-- Second-backstepping vector field `(14)` in coordinates `(ρ, δ, z, v̂)`. -/
noncomputable def backstep2Field (L k₁ k₂ atilde φ : ℝ) (w : ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  let ρ := w.1
  let δ := w.2.1
  let z := w.2.2.1
  let vhat := w.2.2.2
  let γ := z - Real.arctan (k₂ * δ)
  let N := normFactor (k₂ * δ)
  (-k₁ * ρ + k₁ * N * ρ * psi1 z γ * z + (psi1 z γ * z - N⁻¹) * vhat,
    -k₁ * k₂ * δ + k₁ * N * psi2 z γ * z + (vhat / ρ) * (psi2 z γ * z - k₂ * N⁻¹ * δ),
    ((vhat + k₁ * N * ρ) / ρ) * (1 + k₂ / N ^ 2) * (psi2 z γ * z - k₂ * δ / N) -
      ((vhat + k₁ * N * ρ) / L) * φ,
    atilde)

/-- Definitional unfolding of `backstep2Field`. -/
theorem backstep2Field_def (L k₁ k₂ atilde φ : ℝ) (w : ℝ × ℝ × ℝ × ℝ) :
    backstep2Field L k₁ k₂ atilde φ w =
      let ρ := w.1
      let δ := w.2.1
      let z := w.2.2.1
      let vhat := w.2.2.2
      let γ := z - Real.arctan (k₂ * δ)
      let N := normFactor (k₂ * δ)
      (-k₁ * ρ + k₁ * N * ρ * psi1 z γ * z + (psi1 z γ * z - N⁻¹) * vhat,
        -k₁ * k₂ * δ + k₁ * N * psi2 z γ * z + (vhat / ρ) * (psi2 z γ * z - k₂ * N⁻¹ * δ),
        ((vhat + k₁ * N * ρ) / ρ) * (1 + k₂ / N ^ 2) * (psi2 z γ * z - k₂ * δ / N) -
          ((vhat + k₁ * N * ρ) / L) * φ,
        atilde) := rfl

/-- Range-normalized coordinate map `(ρ, δ, γ, v) ↦ (ρ, δ̄, z̄, v̄)` of `(15)`–`(17)`. -/
noncomputable def polarToNormalized (k₁ k₂ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (q.1, q.2.1 / q.1, (q.2.2.1 + Real.arctan (k₂ * q.2.1)) / q.1,
    q.2.2.2 / q.1 - k₁ * normFactor (k₂ * q.2.1))

/-- Definitional unfolding of `polarToNormalized`. -/
theorem polarToNormalized_def (k₁ k₂ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    polarToNormalized k₁ k₂ q =
      (q.1, q.2.1 / q.1, (q.2.2.1 + Real.arctan (k₂ * q.2.1)) / q.1,
        q.2.2.2 / q.1 - k₁ * normFactor (k₂ * q.2.1)) := rfl

/-- Evaluation of `polarToNormalized` on explicit coordinates. -/
@[simp]
theorem polarToNormalized_apply (k₁ k₂ ρ δ γ v : ℝ) :
    polarToNormalized k₁ k₂ (ρ, δ, γ, v) =
      (ρ, δ / ρ, (γ + Real.arctan (k₂ * δ)) / ρ, v / ρ - k₁ * normFactor (k₂ * δ)) := rfl

/-- Inverse range-normalized coordinate map `(ρ, δ̄, z̄, v̄) ↦ (ρ, δ, γ, v)`. -/
noncomputable def normalizedToPolar (k₁ k₂ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (Θ.1, Θ.1 * Θ.2.1, Θ.1 * Θ.2.2.1 - Real.arctan (k₂ * Θ.1 * Θ.2.1),
    Θ.1 * Θ.2.2.2 + k₁ * Θ.1 * normFactor (k₂ * Θ.1 * Θ.2.1))

/-- Definitional unfolding of `normalizedToPolar`. -/
theorem normalizedToPolar_def (k₁ k₂ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    normalizedToPolar k₁ k₂ Θ =
      (Θ.1, Θ.1 * Θ.2.1, Θ.1 * Θ.2.2.1 - Real.arctan (k₂ * Θ.1 * Θ.2.1),
        Θ.1 * Θ.2.2.2 + k₁ * Θ.1 * normFactor (k₂ * Θ.1 * Θ.2.1)) := rfl

/-- Evaluation of `normalizedToPolar` on explicit coordinates. -/
@[simp]
theorem normalizedToPolar_apply (k₁ k₂ ρ δb zb vb : ℝ) :
    normalizedToPolar k₁ k₂ (ρ, δb, zb, vb) =
      (ρ, ρ * δb, ρ * zb - Real.arctan (k₂ * ρ * δb),
        ρ * vb + k₁ * ρ * normFactor (k₂ * ρ * δb)) := rfl

/-- Line-of-sight angle `γ = ρ z̄ - arctan(k₂ ρ δ̄)` recovered from range-normalized coordinates. -/
noncomputable def gammaOfNormalized (k₂ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  Θ.1 * Θ.2.2.1 - Real.arctan (k₂ * Θ.1 * Θ.2.1)

/-- Definitional unfolding of `gammaOfNormalized`. -/
theorem gammaOfNormalized_def (k₂ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    gammaOfNormalized k₂ Θ = Θ.1 * Θ.2.2.1 - Real.arctan (k₂ * Θ.1 * Θ.2.1) := rfl

/-- Evaluation of `gammaOfNormalized` on explicit coordinates. -/
@[simp]
theorem gammaOfNormalized_apply (k₂ ρ δb zb vb : ℝ) :
    gammaOfNormalized k₂ (ρ, δb, zb, vb) = ρ * zb - Real.arctan (k₂ * ρ * δb) := rfl

/-- First coordinate of `polarToNormalized` equals `q.1`. -/
@[simp]
theorem polarToNormalized_fst (k₁ k₂ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (polarToNormalized k₁ k₂ q).1 = q.1 := rfl

/-- First coordinate of `normalizedToPolar` equals `Θ.1`. -/
@[simp]
theorem normalizedToPolar_fst (k₁ k₂ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    (normalizedToPolar k₁ k₂ Θ).1 = Θ.1 := rfl

/-- `polarToNormalized` preserves membership in `polarStateSpace`. -/
theorem polarToNormalized_mem_polarStateSpace {k₁ k₂ : ℝ} {q : ℝ × ℝ × ℝ × ℝ} :
    polarToNormalized k₁ k₂ q ∈ polarStateSpace ↔ q ∈ polarStateSpace := Iff.rfl

/-- `normalizedToPolar` preserves membership in `polarStateSpace`. -/
theorem normalizedToPolar_mem_polarStateSpace {k₁ k₂ : ℝ} {Θ : ℝ × ℝ × ℝ × ℝ} :
    normalizedToPolar k₁ k₂ Θ ∈ polarStateSpace ↔ Θ ∈ polarStateSpace := Iff.rfl

/-- On `polarStateSpace`, `normalizedToPolar` is a left inverse to `polarToNormalized`. -/
theorem normalizedToPolar_polarToNormalized {k₁ k₂ : ℝ} {q : ℝ × ℝ × ℝ × ℝ}
    (hq : q ∈ polarStateSpace) :
    normalizedToPolar k₁ k₂ (polarToNormalized k₁ k₂ q) = q := by
  rcases q with ⟨ρ, δ, γ, v⟩
  have hρ : ρ ≠ 0 := (mem_polarStateSpace_iff.mp hq).ne'
  simp only [polarToNormalized_apply, normalizedToPolar_apply]
  have hδ : ρ * (δ / ρ) = δ := mul_div_cancel₀ δ hρ
  have hkd : k₂ * ρ * (δ / ρ) = k₂ * δ := by
    rw [mul_assoc, hδ]
  refine Prod.ext rfl (Prod.ext hδ (Prod.ext ?_ ?_))
  · rw [hkd]
    field_simp [hρ]
    ring
  · rw [hkd]
    field_simp [hρ]
    ring

/-- On `polarStateSpace`, `polarToNormalized` is a left inverse to `normalizedToPolar`. -/
theorem polarToNormalized_normalizedToPolar {k₁ k₂ : ℝ} {Θ : ℝ × ℝ × ℝ × ℝ}
    (hΘ : Θ ∈ polarStateSpace) :
    polarToNormalized k₁ k₂ (normalizedToPolar k₁ k₂ Θ) = Θ := by
  rcases Θ with ⟨ρ, δb, zb, vb⟩
  have hρ : ρ ≠ 0 := (mem_polarStateSpace_iff.mp hΘ).ne'
  simp only [normalizedToPolar_apply, polarToNormalized_apply]
  have hkd : k₂ * (ρ * δb) = k₂ * ρ * δb := by ring
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · field_simp [hρ]
  · rw [hkd]
    field_simp [hρ]
    ring
  · rw [hkd]
    field_simp [hρ]
    ring

/-- Relation between `polarToBackstep2` and `normalizedToPolar`: scaling the last three
coordinates of `Θ` by `ρ`. -/
theorem polarToBackstep2_normalizedToPolar (k₁ k₂ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    polarToBackstep2 k₁ k₂ (normalizedToPolar k₁ k₂ Θ) =
      (Θ.1, Θ.1 * Θ.2.1, Θ.1 * Θ.2.2.1, Θ.1 * Θ.2.2.2) := by
  rcases Θ with ⟨ρ, δb, zb, vb⟩
  simp only [normalizedToPolar_apply, polarToBackstep2_apply]
  have hkd : k₂ * (ρ * δb) = k₂ * ρ * δb := by ring
  rw [hkd]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by ring) (by ring)))

end Transformations

/-! ### Feedback Control Laws and Range-Normalized System -/

section ControlLaws

/-- Auxiliary steering feedback law `φ̃` of `(21)` in range-normalized coordinates. -/
noncomputable def tildeVarphiLaw (k₁ k₂ k₃ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (ρ, δb, zb, _) := Θ
  let γ := gammaOfNormalized k₂ Θ
  let N := normFactor (k₂ * ρ * δb)
  (-k₃ * zb) - k₁ * N * psi1 (ρ * zb) γ * ρ ^ 3 -
    k₁ * N * (psi2 (ρ * zb) γ - ρ * δb * psi1 (ρ * zb) γ) * δb

/-- Definitional unfolding of `tildeVarphiLaw`. -/
theorem tildeVarphiLaw_def (k₁ k₂ k₃ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    tildeVarphiLaw k₁ k₂ k₃ Θ =
      let (ρ, δb, zb, _) := Θ
      let γ := gammaOfNormalized k₂ Θ
      let N := normFactor (k₂ * ρ * δb)
      (-k₃ * zb) - k₁ * N * psi1 (ρ * zb) γ * ρ ^ 3 -
        k₁ * N * (psi2 (ρ * zb) γ - ρ * δb * psi1 (ρ * zb) γ) * δb := rfl

/-- Transformed steering feedback law `φ` of `(19)` given auxiliary input `φ̃` and state `Θ`. -/
noncomputable def steeringLaw (L k₁ k₂ tildeVarphi : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (ρ, δb, zb, vb) := Θ
  let γ := gammaOfNormalized k₂ Θ
  let N := normFactor (k₂ * ρ * δb)
  (L / (k₁ * N)) *
    (-tildeVarphi + k₁ * zb - k₁ * ρ * N * psi1 (ρ * zb) γ * zb ^ 2 +
      (k₁ + k₁ * k₂ / N ^ 2) * (N * psi2 (ρ * zb) γ * zb - k₂ * δb) +
      ((N⁻¹ - ρ * zb * psi1 (ρ * zb) γ) * zb +
        (1 + k₂ / N ^ 2) * (psi2 (ρ * zb) γ * zb - k₂ * δb / N)) * vb)

/-- Definitional unfolding of `steeringLaw`. -/
theorem steeringLaw_def (L k₁ k₂ tildeVarphi : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    steeringLaw L k₁ k₂ tildeVarphi Θ =
      let (ρ, δb, zb, vb) := Θ
      let γ := gammaOfNormalized k₂ Θ
      let N := normFactor (k₂ * ρ * δb)
      (L / (k₁ * N)) *
        (-tildeVarphi + k₁ * zb - k₁ * ρ * N * psi1 (ρ * zb) γ * zb ^ 2 +
          (k₁ + k₁ * k₂ / N ^ 2) * (N * psi2 (ρ * zb) γ * zb - k₂ * δb) +
          ((N⁻¹ - ρ * zb * psi1 (ρ * zb) γ) * zb +
            (1 + k₂ / N ^ 2) * (psi2 (ρ * zb) γ * zb - k₂ * δb / N)) * vb) := rfl

/-- Closed-loop steering input `φ` obtained by substituting `(21)` into `(19)`. -/
noncomputable def closedLoopSteering (L k₁ k₂ k₃ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  steeringLaw L k₁ k₂ (tildeVarphiLaw k₁ k₂ k₃ Θ) Θ

/-- Definitional unfolding of `closedLoopSteering`. -/
theorem closedLoopSteering_def (L k₁ k₂ k₃ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    closedLoopSteering L k₁ k₂ k₃ Θ =
      steeringLaw L k₁ k₂ (tildeVarphiLaw k₁ k₂ k₃ Θ) Θ := rfl

/-- Auxiliary acceleration feedback law `â` of `(22)` given steering input `φ` and state `Θ`. -/
noncomputable def hatAccelLaw (L k₂ k₄ varphi : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (ρ, δb, zb, vb) := Θ
  let γ := gammaOfNormalized k₂ Θ
  let N := normFactor (k₂ * ρ * δb)
  (-k₄ * vb) - (psi1 (ρ * zb) γ * ρ ^ 2 * zb - ρ / N) * ρ -
    ((psi2 (ρ * zb) γ - ρ * δb * psi1 (ρ * zb) γ) * zb + (1 - k₂) * δb / N) * δb +
    (varphi / L) * zb

/-- Definitional unfolding of `hatAccelLaw`. -/
theorem hatAccelLaw_def (L k₂ k₄ varphi : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    hatAccelLaw L k₂ k₄ varphi Θ =
      let (ρ, δb, zb, vb) := Θ
      let γ := gammaOfNormalized k₂ Θ
      let N := normFactor (k₂ * ρ * δb)
      (-k₄ * vb) - (psi1 (ρ * zb) γ * ρ ^ 2 * zb - ρ / N) * ρ -
        ((psi2 (ρ * zb) γ - ρ * δb * psi1 (ρ * zb) γ) * zb + (1 - k₂) * δb / N) * δb +
        (varphi / L) * zb := rfl

/-- Closed-loop auxiliary acceleration `â` obtained by substituting `closedLoopSteering` into
`(22)`. -/
noncomputable def closedLoopHatAccel (L k₁ k₂ k₃ k₄ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  hatAccelLaw L k₂ k₄ (closedLoopSteering L k₁ k₂ k₃ Θ) Θ

/-- Definitional unfolding of `closedLoopHatAccel`. -/
theorem closedLoopHatAccel_def (L k₁ k₂ k₃ k₄ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    closedLoopHatAccel L k₁ k₂ k₃ k₄ Θ =
      hatAccelLaw L k₂ k₄ (closedLoopSteering L k₁ k₂ k₃ Θ) Θ := rfl

/-- Intermediate acceleration transformation `ã` of `(18)` given `â` and state `Θ`. -/
noncomputable def tildeAccelLaw (k₁ k₂ hatA : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (ρ, δb, zb, vb) := Θ
  let γ := gammaOfNormalized k₂ Θ
  let N := normFactor (k₂ * ρ * δb)
  ρ * (hatA - k₁ * vb + k₁ * N * psi1 (ρ * zb) γ * ρ * zb * vb +
    (psi1 (ρ * zb) γ * ρ * zb - 1 / N) * vb ^ 2)

/-- Definitional unfolding of `tildeAccelLaw`. -/
theorem tildeAccelLaw_def (k₁ k₂ hatA : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    tildeAccelLaw k₁ k₂ hatA Θ =
      let (ρ, δb, zb, vb) := Θ
      let γ := gammaOfNormalized k₂ Θ
      let N := normFactor (k₂ * ρ * δb)
      ρ * (hatA - k₁ * vb + k₁ * N * psi1 (ρ * zb) γ * ρ * zb * vb +
        (psi1 (ρ * zb) γ * ρ * zb - 1 / N) * vb ^ 2) := rfl

/-- Closed-loop intermediate acceleration `ã` obtained by substituting `closedLoopHatAccel` into
`(18)`. -/
noncomputable def closedLoopTildeAccel (L k₁ k₂ k₃ k₄ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  tildeAccelLaw k₁ k₂ (closedLoopHatAccel L k₁ k₂ k₃ k₄ Θ) Θ

/-- Definitional unfolding of `closedLoopTildeAccel`. -/
theorem closedLoopTildeAccel_def (L k₁ k₂ k₃ k₄ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    closedLoopTildeAccel L k₁ k₂ k₃ k₄ Θ =
      tildeAccelLaw k₁ k₂ (closedLoopHatAccel L k₁ k₂ k₃ k₄ Θ) Θ := rfl

/-- Closed-loop physical longitudinal acceleration `a` obtained by composing `(13)`, `(18)`,
`(19)`, `(21)`, and `(22)` in range-normalized coordinates `Θ`. -/
noncomputable def closedLoopAccel (L k₁ k₂ k₃ k₄ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  accelFirstLaw k₁ k₂ (closedLoopTildeAccel L k₁ k₂ k₃ k₄ Θ)
    (Θ.1, Θ.1 * Θ.2.1, Θ.1 * Θ.2.2.1, Θ.1 * Θ.2.2.2)

/-- Definitional unfolding of `closedLoopAccel`. -/
theorem closedLoopAccel_def (L k₁ k₂ k₃ k₄ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    closedLoopAccel L k₁ k₂ k₃ k₄ Θ =
      accelFirstLaw k₁ k₂ (closedLoopTildeAccel L k₁ k₂ k₃ k₄ Θ)
        (Θ.1, Θ.1 * Θ.2.1, Θ.1 * Θ.2.2.1, Θ.1 * Θ.2.2.2) := rfl

/-- Open-loop range-normalized vector field `(20)` with auxiliary inputs `(φ̃, â)` and steering
term `φ`. -/
noncomputable def normalizedOpenLoopField (L k₁ k₂ tildeVarphi hatA varphi : ℝ)
    (Θ : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let (ρ, δb, zb, vb) := Θ
  let γ := gammaOfNormalized k₂ Θ
  let N := normFactor (k₂ * ρ * δb)
  (-k₁ * ρ + k₁ * N * psi1 (ρ * zb) γ * ρ ^ 2 * zb +
      (psi1 (ρ * zb) γ * ρ ^ 2 * zb - ρ / N) * vb,
    -k₁ * (k₂ - 1) * δb + k₁ * N * (psi2 (ρ * zb) γ - ρ * δb * psi1 (ρ * zb) γ) * zb +
      ((psi2 (ρ * zb) γ - ρ * δb * psi1 (ρ * zb) γ) * zb + (1 - k₂) * δb / N) * vb,
    tildeVarphi - (varphi / L) * vb,
    hatA)

/-- Definitional unfolding of `normalizedOpenLoopField`. -/
theorem normalizedOpenLoopField_def (L k₁ k₂ tildeVarphi hatA varphi : ℝ)
    (Θ : ℝ × ℝ × ℝ × ℝ) :
    normalizedOpenLoopField L k₁ k₂ tildeVarphi hatA varphi Θ =
      let (ρ, δb, zb, vb) := Θ
      let γ := gammaOfNormalized k₂ Θ
      let N := normFactor (k₂ * ρ * δb)
      (-k₁ * ρ + k₁ * N * psi1 (ρ * zb) γ * ρ ^ 2 * zb +
          (psi1 (ρ * zb) γ * ρ ^ 2 * zb - ρ / N) * vb,
        -k₁ * (k₂ - 1) * δb + k₁ * N * (psi2 (ρ * zb) γ - ρ * δb * psi1 (ρ * zb) γ) * zb +
          ((psi2 (ρ * zb) γ - ρ * δb * psi1 (ρ * zb) γ) * zb + (1 - k₂) * δb / N) * vb,
        tildeVarphi - (varphi / L) * vb,
        hatA) := rfl

/-- Closed-loop range-normalized vector field combining `(20)` with `(19)`, `(21)`, and `(22)`. -/
noncomputable def normalizedClosedLoopField (L k₁ k₂ k₃ k₄ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  normalizedOpenLoopField L k₁ k₂
    (tildeVarphiLaw k₁ k₂ k₃ Θ)
    (closedLoopHatAccel L k₁ k₂ k₃ k₄ Θ)
    (closedLoopSteering L k₁ k₂ k₃ Θ) Θ

/-- Definitional unfolding of `normalizedClosedLoopField`. -/
theorem normalizedClosedLoopField_def (L k₁ k₂ k₃ k₄ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    normalizedClosedLoopField L k₁ k₂ k₃ k₄ Θ =
      normalizedOpenLoopField L k₁ k₂
        (tildeVarphiLaw k₁ k₂ k₃ Θ)
        (closedLoopHatAccel L k₁ k₂ k₃ k₄ Θ)
        (closedLoopSteering L k₁ k₂ k₃ Θ) Θ := rfl

/-- Closed-loop polar kinematic bicycle vector field combining `(2)` with `(13)`, `(18)`, `(19)`,
`(21)`, and `(22)` evaluated through `polarToNormalized`. -/
noncomputable def polarClosedLoopField (L k₁ k₂ k₃ k₄ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  let Θ := polarToNormalized k₁ k₂ q
  polarBicycleField L (closedLoopAccel L k₁ k₂ k₃ k₄ Θ) (closedLoopSteering L k₁ k₂ k₃ Θ) q

/-- Definitional unfolding of `polarClosedLoopField`. -/
theorem polarClosedLoopField_def (L k₁ k₂ k₃ k₄ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    polarClosedLoopField L k₁ k₂ k₃ k₄ q =
      let Θ := polarToNormalized k₁ k₂ q
      polarBicycleField L (closedLoopAccel L k₁ k₂ k₃ k₄ Θ) (closedLoopSteering L k₁ k₂ k₃ Θ) q :=
  rfl

/-- Notice that `closedLoopSteering` scales linearly with `L`, so `closedLoopSteering / L` is
independent of `L` whenever `L ≠ 0`. -/
theorem closedLoopSteering_div_L {L : ℝ} (hL : L ≠ 0) (k₁ k₂ k₃ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    closedLoopSteering L k₁ k₂ k₃ Θ / L = closedLoopSteering 1 k₁ k₂ k₃ Θ := by
  simp only [closedLoopSteering_def, steeringLaw_def]
  field_simp [hL]

end ControlLaws

end Papers.arxiv_2607_26442
