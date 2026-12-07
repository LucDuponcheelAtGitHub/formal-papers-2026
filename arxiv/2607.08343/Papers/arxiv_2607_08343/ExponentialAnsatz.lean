module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Alexandre Landry,
  "Chaplygin and Polytropic Kantowski--Sachs Solutions in Teleparallel F(T) Gravity",
  arXiv:2607.08343 (v2), https://arxiv.org/abs/2607.08343v2.
Original paper copyright (c) 2026 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08343.FluidConservation
public import Papers.arxiv_2607_08343.KantowskiSachsGeometry
public import Papers.arxiv_2607_08343.PolytropicFluid
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Exponential Kantowski--Sachs Ansatz and Fluid Densities in `X`

This module formalizes Subsection 5.1 (Eqs. (61)–(66)) and
the shifted-invariant matter density profiles (Eqs. (67), (73), (74), (76), (78) and Table 3) of
`arXiv:2607.08343v2`.

## Main declarations

* `Papers.arxiv_2607_08343.expScale`, `Papers.arxiv_2607_08343.expDeSitterT0`,
  `Papers.arxiv_2607_08343.expShiftedX`, `Papers.arxiv_2607_08343.expShiftedXOfTime`,
  `Papers.arxiv_2607_08343.expTimeOfX`, `Papers.arxiv_2607_08343.expVX`,
  `Papers.arxiv_2607_08343.expVolumeOfX`: Exponential Kantowski--Sachs scale factors, de Sitter
  torsion value `T₀ = 2 c (c + 2 b)`, shifted invariant `X = T₀ - T`, local inverse `t(X)`,
  and invariant volume `V(X)`.
* `Papers.arxiv_2607_08343.expChaplyginDensityX`,
  `Papers.arxiv_2607_08343.expChaplyginEarlyDensityX`,
  `Papers.arxiv_2607_08343.expChaplyginLateDensityX`,
  `Papers.arxiv_2607_08343.expModChaplyginDensityX`,
  `Papers.arxiv_2607_08343.expModChaplyginEarlyDensityX`,
  `Papers.arxiv_2607_08343.expPolytropicDensityX`,
  `Papers.arxiv_2607_08343.expPolytropicDominantDensityX`,
  `Papers.arxiv_2607_08343.expBarotropicDensityX`,
  `Papers.arxiv_2607_08343.tendsto_expChaplyginDensityX_early_ratio`,
  `Papers.arxiv_2607_08343.tendsto_expModChaplyginDensityX_early_ratio`,
  `Papers.arxiv_2607_08343.tendsto_expPolytropicDensityX_two_sub_dominant_ratio_atTop`,
  `Papers.arxiv_2607_08343.tendsto_expPolytropicDensityX_two_sub_dominant_ratio_within`:
  Exponential-branch fluid densities in `X`, bridges to the volume-parameterized densities from
  Section 3, and nonzero-constant (`A ≠ 0`, `K ≠ 0`) asymptotic `Filter.Tendsto` limits.

## Source correspondence

* Section 5 (Subsection 5.1 & fluid density profiles in `X`):
  - Eq. (61) (`chaplygin_polytropic_KS_FTvarxiv.tex:813-818`): `expScale`,
    `hasDerivAt_expScale`, `deriv_expScale`, `hubbleRate_expScale`.
  - Eqs. (62)--(64): `expDeSitterT0`, `expShiftedX`, `expShiftedXOfTime`,
    `ksTorsionScalar_expScale`, `expShiftedX_ksTorsionScalar_expScale`, `expShiftedXOfTime_pos`.
  - Eqs. (65)--(66): `expTimeOfX`, `expVX`, `expVolumeOfX`,
    `expTimeOfX_expShiftedXOfTime`, `expShiftedXOfTime_expTimeOfX`, `ksVolume_expScale`,
    `ksVolume_expScale_comp_expTimeOfX`.
  - Eq. (67): `expChaplyginBX`, `expChaplyginDensityX`,
    `chaplyginDensityV_expVolumeOfX`, `expChaplyginEarlyDensityX`, `expChaplyginDensityX_zero_A`,
    `tendsto_expChaplyginDensityX_early_ratio`, `expChaplyginLateDensityX`.
  - Eqs. (73)--(74), (76), (78), and Table 3 (`chaplygin_polytropic_KS_FTvarxiv.tex:922-938`):
    `expModChaplyginBX`, `expModChaplyginDensityX`, `expModChaplyginEarlyDensityX`,
    `modChaplyginDensityV_expVolumeOfX`, `expModChaplyginDensityX_zero_A`,
    `tendsto_expModChaplyginDensityX_early_ratio`, `expPolytropicCX`,
    `expPolytropicDensityX`, `expPolytropicDominantDensityX`, `expPolytropicDensityX_zero_K`,
    `polytropicDensityV_expVolumeOfX`, `polytropicDensityV_two_sub_expVolumeOfX`,
    `tendsto_expPolytropicDensityX_two_sub_dominant_ratio_atTop`,
    `tendsto_expPolytropicDensityX_two_sub_dominant_ratio_within`,
    `expPolytropicDensityX_pos`, `expPolytropicDensityX_intCast`,
    `polytropicSoundSpeedSq_expPolytropicDensityX_nonneg_iff`, `expBarotropicRhoX`,
    `expBarotropicDensityX`, `barotropicDensityV_expVolumeOfX`.
-/

public section

namespace Papers.arxiv_2607_08343


/-- Exponential Kantowski--Sachs directional scale factor `A(t) = a₀ e^{a t}`. -/
noncomputable def expScale (a₀ a t : ℝ) : ℝ := a₀ * Real.exp (a * t)

/-- Definitional expansion of `expScale`. -/
theorem expScale_def (a₀ a t : ℝ) : expScale a₀ a t = a₀ * Real.exp (a * t) := by rfl

/-- Evaluation of `expScale`. -/
@[simp, grind =]
theorem expScale_apply (a₀ a t : ℝ) : expScale a₀ a t = a₀ * Real.exp (a * t) := by rfl

/-- The exponential scale factor `expScale a₀ a t = a₀ e^{a t}` is strictly positive whenever
`a₀ > 0`. -/
theorem expScale_pos {a₀ : ℝ} (ha₀ : 0 < a₀) (a t : ℝ) : 0 < expScale a₀ a t := by
  rw [expScale_def]
  exact mul_pos ha₀ (Real.exp_pos (a * t))

/-- The exponential scale factor `expScale a₀ a t = a₀ e^{a t}` is nonzero whenever `a₀ ≠ 0`. -/
theorem expScale_ne_zero {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (a t : ℝ) : expScale a₀ a t ≠ 0 := by
  rw [expScale_def]
  exact mul_ne_zero ha₀ (Real.exp_ne_zero (a * t))

/-- Pointwise time derivative of the exponential scale factor `A(t) = a₀ e^{a t}`:
`A'(t) = a A(t)`. -/
theorem hasDerivAt_expScale (a₀ a t : ℝ) :
    HasDerivAt (expScale a₀ a) (a * expScale a₀ a t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (Real.exp (a * t) * a) t := h1.exp
  have h3 : HasDerivAt (expScale a₀ a) (a₀ * (Real.exp (a * t) * a)) t := h2.const_mul a₀
  refine h3.congr_deriv ?_
  rw [expScale_def]
  ring

/-- The derivative `deriv (expScale a₀ a) t` equals `a * expScale a₀ a t`. -/
theorem deriv_expScale (a₀ a t : ℝ) : deriv (expScale a₀ a) t = a * expScale a₀ a t :=
  (hasDerivAt_expScale a₀ a t).deriv

/-- The directional Hubble rate `H(t) = A'(t) / A(t)` of an exponential scale factor
`A(t) = a₀ e^{a t}` with `a₀ ≠ 0` is the constant expansion rate `a`. -/
theorem hubbleRate_expScale {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (a t : ℝ) :
    hubbleRate (expScale a₀ a) t = a := by
  rw [hubbleRate_def, deriv_expScale, mul_div_cancel_right₀ a (expScale_ne_zero ha₀ a t)]

/-- Effective teleparallel de Sitter torsion value `T₀ = 2 c (c + 2 b)` selected by the exponential
Kantowski--Sachs branch with expansion rates `b` and `c`. -/
def expDeSitterT0 (b c : ℝ) : ℝ := 2 * c * (c + 2 * b)

/-- Definitional expansion of `expDeSitterT0`. -/
theorem expDeSitterT0_def (b c : ℝ) : expDeSitterT0 b c = 2 * c * (c + 2 * b) := by rfl

/-- Evaluation of `expDeSitterT0`. -/
@[simp, grind =]
theorem expDeSitterT0_apply (b c : ℝ) : expDeSitterT0 b c = 2 * c * (c + 2 * b) := by rfl

/-- Shifted teleparallel torsion invariant `X = T₀ - T` measuring the deviation of the torsion
scalar `T` from the teleparallel de Sitter point `T₀`. -/
def expShiftedX (T₀ T : ℝ) : ℝ := T₀ - T

/-- Definitional expansion of `expShiftedX`. -/
theorem expShiftedX_def (T₀ T : ℝ) : expShiftedX T₀ T = T₀ - T := by rfl

/-- Evaluation of `expShiftedX`. -/
@[simp, grind =]
theorem expShiftedX_apply (T₀ T : ℝ) : expShiftedX T₀ T = T₀ - T := by rfl

/-- Time-domain profile `X(t) = (2 / c₀²) e^{-2 c t}` of the shifted torsion invariant `X = T₀ - T`
along the exponential Kantowski--Sachs branch. -/
noncomputable def expShiftedXOfTime (c₀ c t : ℝ) : ℝ := (2 / c₀ ^ 2) * Real.exp (-2 * c * t)

/-- Definitional expansion of `expShiftedXOfTime`. -/
theorem expShiftedXOfTime_def (c₀ c t : ℝ) :
    expShiftedXOfTime c₀ c t = (2 / c₀ ^ 2) * Real.exp (-2 * c * t) := by rfl

/-- Evaluation of `expShiftedXOfTime`. -/
@[simp, grind =]
theorem expShiftedXOfTime_apply (c₀ c t : ℝ) :
    expShiftedXOfTime c₀ c t = (2 / c₀ ^ 2) * Real.exp (-2 * c * t) := by rfl

/-- On the exponential Kantowski--Sachs branch `A₂(t) = b₀ e^{b t}`, `A₃(t) = c₀ e^{c t}` with
`b₀ ≠ 0` and `c₀ ≠ 0`, the torsion scalar evaluates to
`T(t) = 2 c (c + 2 b) - (2 / c₀²) e^{-2 c t} = T₀ - X(t)`. -/
theorem ksTorsionScalar_expScale {b₀ c₀ : ℝ} (b c t : ℝ) (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) :
    ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t =
      expDeSitterT0 b c - expShiftedXOfTime c₀ c t := by
  rw [ksTorsionScalar_def, hubbleRate_expScale hb₀, hubbleRate_expScale hc₀,
    expScale_def, expDeSitterT0_def, expShiftedXOfTime_def]
  have hexp : (c₀ * Real.exp (c * t)) ^ 2 = c₀ ^ 2 * Real.exp (2 * c * t) := by
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    ring_nf
  have hneg : -2 * c * t = -(2 * c * t) := by ring
  rw [hexp, hneg, Real.exp_neg]
  ring

/-- Along the exponential Kantowski--Sachs branch, the shifted invariant `X = T₀ - T(t)` coincides
with `expShiftedXOfTime c₀ c t = (2 / c₀²) e^{-2 c t}`. -/
theorem expShiftedX_ksTorsionScalar_expScale {b₀ c₀ : ℝ} (b c t : ℝ)
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) :
    expShiftedX (expDeSitterT0 b c) (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) =
      expShiftedXOfTime c₀ c t := by
  rw [expShiftedX_def, ksTorsionScalar_expScale b c t hb₀ hc₀, sub_sub_cancel]

/-- The shifted torsion invariant `X(t) = (2 / c₀²) e^{-2 c t}` is strictly positive at all times
whenever `c₀ ≠ 0`. -/
theorem expShiftedXOfTime_pos {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (c t : ℝ) :
    0 < expShiftedXOfTime c₀ c t := by
  rw [expShiftedXOfTime_def]
  positivity

/-- Local inverse cosmic time `t(X) = -(1 / (2 c)) ln(c₀² X / 2)` as a function of the shifted
torsion invariant `X = T₀ - T`. -/
noncomputable def expTimeOfX (c₀ c X : ℝ) : ℝ := -(1 / (2 * c)) * Real.log (c₀ ^ 2 * X / 2)

/-- Definitional expansion of `expTimeOfX`. -/
theorem expTimeOfX_def (c₀ c X : ℝ) :
    expTimeOfX c₀ c X = -(1 / (2 * c)) * Real.log (c₀ ^ 2 * X / 2) := by rfl

/-- Evaluation of `expTimeOfX`. -/
@[simp, grind =]
theorem expTimeOfX_apply (c₀ c X : ℝ) :
    expTimeOfX c₀ c X = -(1 / (2 * c)) * Real.log (c₀ ^ 2 * X / 2) := by rfl

/-- Exponential-branch volume prefactor `V_X = b₀ c₀² (2 / c₀²)^{(b + 2 c) / (2 c)}`. -/
noncomputable def expVX (b₀ c₀ b c : ℝ) : ℝ :=
  b₀ * c₀ ^ 2 * (2 / c₀ ^ 2) ^ ((b + 2 * c) / (2 * c))

/-- Definitional expansion of `expVX`. -/
theorem expVX_def (b₀ c₀ b c : ℝ) :
    expVX b₀ c₀ b c = b₀ * c₀ ^ 2 * (2 / c₀ ^ 2) ^ ((b + 2 * c) / (2 * c)) := by rfl

/-- Evaluation of `expVX`. -/
@[simp, grind =]
theorem expVX_apply (b₀ c₀ b c : ℝ) :
    expVX b₀ c₀ b c = b₀ * c₀ ^ 2 * (2 / c₀ ^ 2) ^ ((b + 2 * c) / (2 * c)) := by rfl

/-- Exponential-branch Kantowski--Sachs volume `V(X) = V_X X^{-(b + 2 c) / (2 c)}` expressed in
terms of the shifted torsion invariant `X = T₀ - T`. -/
noncomputable def expVolumeOfX (VX b c X : ℝ) : ℝ := VX * X ^ (-(b + 2 * c) / (2 * c))

/-- Definitional expansion of `expVolumeOfX`. -/
theorem expVolumeOfX_def (VX b c X : ℝ) :
    expVolumeOfX VX b c X = VX * X ^ (-(b + 2 * c) / (2 * c)) := by rfl

/-- Evaluation of `expVolumeOfX`. -/
@[simp, grind =]
theorem expVolumeOfX_apply (VX b c X : ℝ) :
    expVolumeOfX VX b c X = VX * X ^ (-(b + 2 * c) / (2 * c)) := by rfl

/-- Left-inverse identity `t(X(t)) = t` for the shifted torsion invariant `X(t)` on the exponential
branch when `c₀ ≠ 0` and `c ≠ 0`. -/
theorem expTimeOfX_expShiftedXOfTime {c₀ c : ℝ} (hc₀ : c₀ ≠ 0) (hc : c ≠ 0) (t : ℝ) :
    expTimeOfX c₀ c (expShiftedXOfTime c₀ c t) = t := by
  rw [expTimeOfX_def, expShiftedXOfTime_def]
  have hc₀2 : c₀ ^ 2 ≠ 0 := pow_ne_zero 2 hc₀
  have h1 : c₀ ^ 2 * (2 / c₀ ^ 2 * Real.exp (-2 * c * t)) / 2 = Real.exp (-2 * c * t) := by
    field_simp [hc₀2]
  rw [h1, Real.log_exp]
  field_simp [hc]

/-- Right-inverse identity `X(t(X)) = X` for any positive shifted torsion invariant `X > 0` when
`c₀ ≠ 0` and `c ≠ 0`. -/
theorem expShiftedXOfTime_expTimeOfX {c₀ c X : ℝ} (hc₀ : c₀ ≠ 0) (hc : c ≠ 0) (hX : 0 < X) :
    expShiftedXOfTime c₀ c (expTimeOfX c₀ c X) = X := by
  rw [expShiftedXOfTime_def, expTimeOfX_def]
  have h1 : -2 * c * (-(1 / (2 * c)) * Real.log (c₀ ^ 2 * X / 2)) =
      Real.log (c₀ ^ 2 * X / 2) := by
    field_simp [hc]
  have hpos : 0 < c₀ ^ 2 * X / 2 := by positivity
  have hc₀2 : c₀ ^ 2 ≠ 0 := pow_ne_zero 2 hc₀
  rw [h1, Real.exp_log hpos]
  field_simp [hc₀2]

/-- Time-domain Kantowski--Sachs volume factor `V(t) = A₂(t) A₃(t)² = b₀ c₀² e^{(b + 2 c) t}` along
the exponential scale-factor branch. -/
theorem ksVolume_expScale (b₀ b c₀ c t : ℝ) :
    ksVolume (expScale b₀ b) (expScale c₀ c) t =
      b₀ * c₀ ^ 2 * Real.exp ((b + 2 * c) * t) := by
  rw [ksVolume_def, expScale_def, expScale_def]
  have hexp : (c₀ * Real.exp (c * t)) ^ 2 = c₀ ^ 2 * (Real.exp (c * t) * Real.exp (c * t)) := by
    ring
  rw [hexp, ← Real.exp_add]
  have h1 : b₀ * Real.exp (b * t) * (c₀ ^ 2 * Real.exp (c * t + c * t)) =
      b₀ * c₀ ^ 2 * (Real.exp (b * t) * Real.exp (c * t + c * t)) := by
    ring
  rw [h1, ← Real.exp_add]
  congr 2
  ring

/-- Evaluating the exponential-branch Kantowski--Sachs volume factor `V(t)` at the inverse time
`t(X)` yields the shifted-invariant volume profile `V(X) = V_X X^{-(b + 2 c) / (2 c)}`. -/
theorem ksVolume_expScale_comp_expTimeOfX {b₀ c₀ b c X : ℝ}
    (hc₀ : c₀ ≠ 0) (hc : c ≠ 0) (hX : 0 < X) :
    ksVolume (expScale b₀ b) (expScale c₀ c) (expTimeOfX c₀ c X) =
      expVolumeOfX (expVX b₀ c₀ b c) b c X := by
  set t := expTimeOfX c₀ c X
  have hXt : expShiftedXOfTime c₀ c t = X := expShiftedXOfTime_expTimeOfX hc₀ hc hX
  rw [ksVolume_expScale, expVolumeOfX_def, expVX_def, ← hXt, expShiftedXOfTime_def]
  have hc₀2_pos : 0 < 2 / c₀ ^ 2 := by positivity
  have hexp_pos : 0 < Real.exp (-2 * c * t) := Real.exp_pos _
  rw [Real.mul_rpow hc₀2_pos.le hexp_pos.le, ← Real.exp_mul]
  have hpow : (2 / c₀ ^ 2) ^ (-(b + 2 * c) / (2 * c)) =
      ((2 / c₀ ^ 2) ^ ((b + 2 * c) / (2 * c)))⁻¹ := by
    rw [neg_div, Real.rpow_neg hc₀2_pos.le]
  have hrpow_ne : (2 / c₀ ^ 2) ^ ((b + 2 * c) / (2 * c)) ≠ 0 :=
    (Real.rpow_pos_of_pos hc₀2_pos _).ne'
  have hmul : -2 * c * t * (-(b + 2 * c) / (2 * c)) = (b + 2 * c) * t := by
    field_simp [hc]
  rw [hpow, hmul]
  field_simp [hrpow_ne]

/-! ### Exponential-Branch Fluid Densities in `X` -/

/-- Rescaled generalized Chaplygin integration constant `B_X = B V_X^{-(1 + α)}` in the exponential
reconstruction branch. -/
noncomputable def expChaplyginBX (B VX α : ℝ) : ℝ := B * VX ^ (-(1 + α))

/-- Definitional expansion of `expChaplyginBX`. -/
theorem expChaplyginBX_def (B VX α : ℝ) : expChaplyginBX B VX α = B * VX ^ (-(1 + α)) := by rfl

/-- Evaluation of `expChaplyginBX`. -/
@[simp, grind =]
theorem expChaplyginBX_apply (B VX α : ℝ) : expChaplyginBX B VX α = B * VX ^ (-(1 + α)) := by rfl

/-- Generalized Chaplygin energy density
`ρ_Ch(X) = [A + B_X X^{(1 + α) (b + 2 c) / (2 c)}]^{1 / (1 + α)}`
parameterized by the shifted torsion invariant `X = T₀ - T`. -/
noncomputable def expChaplyginDensityX (A BX α b c X : ℝ) : ℝ :=
  (A + BX * X ^ ((1 + α) * (b + 2 * c) / (2 * c))) ^ (1 / (1 + α))

/-- Definitional expansion of `expChaplyginDensityX`. -/
theorem expChaplyginDensityX_def (A BX α b c X : ℝ) :
    expChaplyginDensityX A BX α b c X =
      (A + BX * X ^ ((1 + α) * (b + 2 * c) / (2 * c))) ^ (1 / (1 + α)) := by rfl

/-- Evaluation of `expChaplyginDensityX`. -/
@[simp, grind =]
theorem expChaplyginDensityX_apply (A BX α b c X : ℝ) :
    expChaplyginDensityX A BX α b c X =
      (A + BX * X ^ ((1 + α) * (b + 2 * c) / (2 * c))) ^ (1 / (1 + α)) := by rfl

/-- Dominant early-volume generalized Chaplygin density scaling
`ρ_Ch,early(X) = B_X^{1 / (1 + α)} X^{(b + 2 c) / (2 c)}` in the exponential branch. -/
noncomputable def expChaplyginEarlyDensityX (BX α b c X : ℝ) : ℝ :=
  BX ^ (1 / (1 + α)) * X ^ ((b + 2 * c) / (2 * c))

/-- Definitional expansion of `expChaplyginEarlyDensityX`. -/
theorem expChaplyginEarlyDensityX_def (BX α b c X : ℝ) :
    expChaplyginEarlyDensityX BX α b c X =
      BX ^ (1 / (1 + α)) * X ^ ((b + 2 * c) / (2 * c)) := by rfl

/-- Evaluation of `expChaplyginEarlyDensityX`. -/
@[simp, grind =]
theorem expChaplyginEarlyDensityX_apply (BX α b c X : ℝ) :
    expChaplyginEarlyDensityX BX α b c X =
      BX ^ (1 / (1 + α)) * X ^ ((b + 2 * c) / (2 * c)) := by rfl

/-- Leading first-order late-volume generalized Chaplygin density expansion
`A^{1/(1+α)} + (B_X / (1+α)) A^{-α/(1+α)} X^{(1+α)(b+2c)/(2c)}` around the de Sitter plateau. -/
noncomputable def expChaplyginLateDensityX (A BX α b c X : ℝ) : ℝ :=
  A ^ (1 / (1 + α)) +
    (BX / (1 + α)) * A ^ (-α / (1 + α)) * X ^ ((1 + α) * (b + 2 * c) / (2 * c))

/-- Definitional expansion of `expChaplyginLateDensityX`. -/
theorem expChaplyginLateDensityX_def (A BX α b c X : ℝ) :
    expChaplyginLateDensityX A BX α b c X =
      A ^ (1 / (1 + α)) +
        (BX / (1 + α)) * A ^ (-α / (1 + α)) * X ^ ((1 + α) * (b + 2 * c) / (2 * c)) := by rfl

/-- Evaluation of `expChaplyginLateDensityX`. -/
@[simp, grind =]
theorem expChaplyginLateDensityX_apply (A BX α b c X : ℝ) :
    expChaplyginLateDensityX A BX α b c X =
      A ^ (1 / (1 + α)) +
        (BX / (1 + α)) * A ^ (-α / (1 + α)) * X ^ ((1 + α) * (b + 2 * c) / (2 * c)) := by rfl

/-- Pure early-volume limit `A = 0` of `expChaplyginDensityX` for `B_X ≥ 0`, `X > 0`, and
`1 + α ≠ 0`. -/
theorem expChaplyginDensityX_zero_A {BX α b c X : ℝ}
    (hBX : 0 ≤ BX) (hX : 0 < X) (hα : 1 + α ≠ 0) :
    expChaplyginDensityX 0 BX α b c X = expChaplyginEarlyDensityX BX α b c X := by
  rw [expChaplyginDensityX_def, expChaplyginEarlyDensityX_def, zero_add,
    Real.mul_rpow hBX (Real.rpow_nonneg hX.le _), ← Real.rpow_mul hX.le]
  have hexp : (1 + α) * (b + 2 * c) / (2 * c) * (1 / (1 + α)) = (b + 2 * c) / (2 * c) := by
    field_simp [hα]
  rw [hexp]

/-- Rescaled modified Chaplygin integration constant `B_X = B V_X^{-(1 + C) (1 + α)}` in the
exponential reconstruction branch. -/
noncomputable def expModChaplyginBX (C B VX α : ℝ) : ℝ := B * VX ^ (-(1 + C) * (1 + α))

/-- Definitional expansion of `expModChaplyginBX`. -/
theorem expModChaplyginBX_def (C B VX α : ℝ) :
    expModChaplyginBX C B VX α = B * VX ^ (-(1 + C) * (1 + α)) := by rfl

/-- Evaluation of `expModChaplyginBX`. -/
@[simp, grind =]
theorem expModChaplyginBX_apply (C B VX α : ℝ) :
    expModChaplyginBX C B VX α = B * VX ^ (-(1 + C) * (1 + α)) := by rfl

/-- Modified Chaplygin energy density
`ρ_MCG(X) = [A / (1 + C) + B_X X^{(1 + C) (1 + α) (b + 2 c) / (2 c)}]^{1 / (1 + α)}`
in the exponential reconstruction branch. -/
noncomputable def expModChaplyginDensityX (C A BX α b c X : ℝ) : ℝ :=
  (A / (1 + C) + BX * X ^ ((1 + C) * (1 + α) * (b + 2 * c) / (2 * c))) ^ (1 / (1 + α))

/-- Definitional expansion of `expModChaplyginDensityX`. -/
theorem expModChaplyginDensityX_def (C A BX α b c X : ℝ) :
    expModChaplyginDensityX C A BX α b c X =
      (A / (1 + C) + BX * X ^ ((1 + C) * (1 + α) * (b + 2 * c) / (2 * c))) ^ (1 / (1 + α)) := by rfl

/-- Evaluation of `expModChaplyginDensityX`. -/
@[simp, grind =]
theorem expModChaplyginDensityX_apply (C A BX α b c X : ℝ) :
    expModChaplyginDensityX C A BX α b c X =
      (A / (1 + C) + BX * X ^ ((1 + C) * (1 + α) * (b + 2 * c) / (2 * c))) ^ (1 / (1 + α)) := by rfl

/-- Dominant early-volume modified Chaplygin density scaling
`ρ_MCG,early(X) = B_X^{1 / (1 + α)} X^{(1 + C) (b + 2 c) / (2 c)}` in the exponential branch
(Table 3). -/
noncomputable def expModChaplyginEarlyDensityX (C BX α b c X : ℝ) : ℝ :=
  BX ^ (1 / (1 + α)) * X ^ ((1 + C) * (b + 2 * c) / (2 * c))

/-- Definitional expansion of `expModChaplyginEarlyDensityX`. -/
theorem expModChaplyginEarlyDensityX_def (C BX α b c X : ℝ) :
    expModChaplyginEarlyDensityX C BX α b c X =
      BX ^ (1 / (1 + α)) * X ^ ((1 + C) * (b + 2 * c) / (2 * c)) := by rfl

/-- Evaluation of `expModChaplyginEarlyDensityX`. -/
@[simp, grind =]
theorem expModChaplyginEarlyDensityX_apply (C BX α b c X : ℝ) :
    expModChaplyginEarlyDensityX C BX α b c X =
      BX ^ (1 / (1 + α)) * X ^ ((1 + C) * (b + 2 * c) / (2 * c)) := by rfl

/-- Pure early-volume limit `A = 0` of `expModChaplyginDensityX` for `B_X ≥ 0`, `X > 0`, and
`1 + α ≠ 0`. -/
theorem expModChaplyginDensityX_zero_A {C BX α b c X : ℝ}
    (hBX : 0 ≤ BX) (hX : 0 < X) (hα : 1 + α ≠ 0) :
    expModChaplyginDensityX C 0 BX α b c X = expModChaplyginEarlyDensityX C BX α b c X := by
  rw [expModChaplyginDensityX_def, expModChaplyginEarlyDensityX_def, zero_div, zero_add,
    Real.mul_rpow hBX (Real.rpow_nonneg hX.le _), ← Real.rpow_mul hX.le]
  have hexp : (1 + C) * (1 + α) * (b + 2 * c) / (2 * c) * (1 / (1 + α)) =
      (1 + C) * (b + 2 * c) / (2 * c) := by
    field_simp [hα]
  rw [hexp]

/-- Rescaled polytropic integration constant `C_X = C V_X^{1 - Γ}` in the exponential
reconstruction branch. -/
noncomputable def expPolytropicCX (C VX Γ : ℝ) : ℝ := C * VX ^ (1 - Γ)

/-- Definitional expansion of `expPolytropicCX`. -/
theorem expPolytropicCX_def (C VX Γ : ℝ) : expPolytropicCX C VX Γ = C * VX ^ (1 - Γ) := by rfl

/-- Evaluation of `expPolytropicCX`. -/
@[simp, grind =]
theorem expPolytropicCX_apply (C VX Γ : ℝ) : expPolytropicCX C VX Γ = C * VX ^ (1 - Γ) := by rfl

/-- Polytropic energy density
`ρ_poly(X) = [C_X X^{(Γ - 1) (b + 2 c) / (2 c)} - K]^{1 / (Γ - 1)}`
parameterized by the shifted torsion invariant `X = T₀ - T`. -/
noncomputable def expPolytropicDensityX (CX K Γ b c X : ℝ) : ℝ :=
  (CX * X ^ ((Γ - 1) * (b + 2 * c) / (2 * c)) - K) ^ (1 / (Γ - 1))

/-- Definitional expansion of `expPolytropicDensityX`. -/
theorem expPolytropicDensityX_def (CX K Γ b c X : ℝ) :
    expPolytropicDensityX CX K Γ b c X =
      (CX * X ^ ((Γ - 1) * (b + 2 * c) / (2 * c)) - K) ^ (1 / (Γ - 1)) := by rfl

/-- Evaluation of `expPolytropicDensityX`. -/
@[simp, grind =]
theorem expPolytropicDensityX_apply (CX K Γ b c X : ℝ) :
    expPolytropicDensityX CX K Γ b c X =
      (CX * X ^ ((Γ - 1) * (b + 2 * c) / (2 * c)) - K) ^ (1 / (Γ - 1)) := by rfl

/-- Dominant-branch polytropic density scaling
`ρ_poly,dom(X) = C_X^{1 / (Γ - 1)} X^{(b + 2 c) / (2 c)}` when the `C_X` term dominates over `K`. -/
noncomputable def expPolytropicDominantDensityX (CX Γ b c X : ℝ) : ℝ :=
  CX ^ (1 / (Γ - 1)) * X ^ ((b + 2 * c) / (2 * c))

/-- Definitional expansion of `expPolytropicDominantDensityX`. -/
theorem expPolytropicDominantDensityX_def (CX Γ b c X : ℝ) :
    expPolytropicDominantDensityX CX Γ b c X =
      CX ^ (1 / (Γ - 1)) * X ^ ((b + 2 * c) / (2 * c)) := by rfl

/-- Evaluation of `expPolytropicDominantDensityX`. -/
@[simp, grind =]
theorem expPolytropicDominantDensityX_apply (CX Γ b c X : ℝ) :
    expPolytropicDominantDensityX CX Γ b c X =
      CX ^ (1 / (Γ - 1)) * X ^ ((b + 2 * c) / (2 * c)) := by rfl

/-- Dominant high-density limit `K = 0` of `expPolytropicDensityX` for `C_X ≥ 0`, `X > 0`, and
`Γ - 1 ≠ 0`. -/
theorem expPolytropicDensityX_zero_K {CX Γ b c X : ℝ}
    (hCX : 0 ≤ CX) (hX : 0 < X) (hΓ : Γ - 1 ≠ 0) :
    expPolytropicDensityX CX 0 Γ b c X = expPolytropicDominantDensityX CX Γ b c X := by
  rw [expPolytropicDensityX_def, expPolytropicDominantDensityX_def, sub_zero,
    Real.mul_rpow hCX (Real.rpow_nonneg hX.le _), ← Real.rpow_mul hX.le]
  have hexp : (Γ - 1) * (b + 2 * c) / (2 * c) * (1 / (Γ - 1)) = (b + 2 * c) / (2 * c) := by
    field_simp [hΓ]
  rw [hexp]

/-- Rescaled linear barotropic density constant `ρ_X = ρ₀ V_X^{-(1 + K)}` in the exponential
reconstruction branch. -/
noncomputable def expBarotropicRhoX (ρ₀ VX K : ℝ) : ℝ := ρ₀ * VX ^ (-(1 + K))

/-- Definitional expansion of `expBarotropicRhoX`. -/
theorem expBarotropicRhoX_def (ρ₀ VX K : ℝ) :
    expBarotropicRhoX ρ₀ VX K = ρ₀ * VX ^ (-(1 + K)) := by rfl

/-- Evaluation of `expBarotropicRhoX`. -/
@[simp, grind =]
theorem expBarotropicRhoX_apply (ρ₀ VX K : ℝ) :
    expBarotropicRhoX ρ₀ VX K = ρ₀ * VX ^ (-(1 + K)) := by rfl

/-- Linear barotropic energy density `ρ(X) = ρ_X X^{(1 + K) (b + 2 c) / (2 c)}` in the exponential
reconstruction branch (`Γ = 1` limit). -/
noncomputable def expBarotropicDensityX (ρX K b c X : ℝ) : ℝ :=
  ρX * X ^ ((1 + K) * (b + 2 * c) / (2 * c))

/-- Definitional expansion of `expBarotropicDensityX`. -/
theorem expBarotropicDensityX_def (ρX K b c X : ℝ) :
    expBarotropicDensityX ρX K b c X = ρX * X ^ ((1 + K) * (b + 2 * c) / (2 * c)) := by rfl

/-- Evaluation of `expBarotropicDensityX`. -/
@[simp, grind =]
theorem expBarotropicDensityX_apply (ρX K b c X : ℝ) :
    expBarotropicDensityX ρX K b c X = ρX * X ^ ((1 + K) * (b + 2 * c) / (2 * c)) := by rfl

/-- Substituting the exponential-branch volume `V(X) = V_X X^{-(b + 2 c) / (2 c)}` into the
volume-parameterized generalized Chaplygin density `chaplyginDensityV` yields
`expChaplyginDensityX` with `B_X = B V_X^{-(1 + α)}`. -/
theorem chaplyginDensityV_expVolumeOfX (A B α b c : ℝ) {VX X : ℝ}
    (hVX : 0 < VX) (hX : 0 < X) :
    chaplyginDensityV A B α (expVolumeOfX VX b c X) =
      expChaplyginDensityX A (expChaplyginBX B VX α) α b c X := by
  rw [chaplyginDensityV_def, expVolumeOfX_def, expChaplyginDensityX_def, expChaplyginBX_def]
  have hXpow : 0 < X ^ (-(b + 2 * c) / (2 * c)) := Real.rpow_pos_of_pos hX _
  rw [Real.mul_rpow hVX.le hXpow.le, ← Real.rpow_mul hX.le]
  congr 2
  have hexp : -(b + 2 * c) / (2 * c) * -(1 + α) = (1 + α) * (b + 2 * c) / (2 * c) := by ring
  rw [hexp]
  ring

/-- Substituting the exponential-branch volume `V(X) = V_X X^{-(b + 2 c) / (2 c)}` into the
volume-parameterized modified Chaplygin density `modChaplyginDensityV` yields
`expModChaplyginDensityX` with `B_X = B V_X^{-(1 + C) (1 + α)}`. -/
theorem modChaplyginDensityV_expVolumeOfX (C A B α b c : ℝ) {VX X : ℝ}
    (hVX : 0 < VX) (hX : 0 < X) :
    modChaplyginDensityV C A B α (expVolumeOfX VX b c X) =
      expModChaplyginDensityX C A (expModChaplyginBX C B VX α) α b c X := by
  rw [modChaplyginDensityV_def, expVolumeOfX_def, expModChaplyginDensityX_def,
    expModChaplyginBX_def]
  have hXpow : 0 < X ^ (-(b + 2 * c) / (2 * c)) := Real.rpow_pos_of_pos hX _
  rw [Real.mul_rpow hVX.le hXpow.le, ← Real.rpow_mul hX.le]
  congr 2
  have hexp : -(b + 2 * c) / (2 * c) * (-(1 + C) * (1 + α)) =
      (1 + C) * (1 + α) * (b + 2 * c) / (2 * c) := by ring
  rw [hexp]
  ring

/-- Substituting the exponential-branch volume `V(X) = V_X X^{-(b + 2 c) / (2 c)}` into the
volume-parameterized polytropic density `polytropicDensityV` yields `expPolytropicDensityX` with
`C_X = C V_X^{1 - Γ}`. -/
theorem polytropicDensityV_expVolumeOfX (C K Γ b c : ℝ) {VX X : ℝ}
    (hVX : 0 < VX) (hX : 0 < X) :
    polytropicDensityV C K Γ (expVolumeOfX VX b c X) =
      expPolytropicDensityX (expPolytropicCX C VX Γ) K Γ b c X := by
  rw [polytropicDensityV_def, expVolumeOfX_def, expPolytropicDensityX_def, expPolytropicCX_def]
  have hXpow : 0 < X ^ (-(b + 2 * c) / (2 * c)) := Real.rpow_pos_of_pos hX _
  rw [Real.mul_rpow hVX.le hXpow.le, ← Real.rpow_mul hX.le]
  congr 2
  have hexp : -(b + 2 * c) / (2 * c) * (1 - Γ) = (Γ - 1) * (b + 2 * c) / (2 * c) := by ring
  rw [hexp]
  ring

/-- Substituting `V(X) = V_X X^{-(b + 2 c) / (2 c)}` into the sign-corrected polytropic
conservation profile `polytropicDensityV C K (2 - Γ)` yields
`expPolytropicDensityX (expPolytropicCX C VX (2 - Γ)) K (2 - Γ) b c X` for `V_X > 0` and
`X > 0`. -/
theorem polytropicDensityV_two_sub_expVolumeOfX (C K Γ b c : ℝ) {VX X : ℝ}
    (hVX : 0 < VX) (hX : 0 < X) :
    polytropicDensityV C K (2 - Γ) (expVolumeOfX VX b c X) =
      expPolytropicDensityX (expPolytropicCX C VX (2 - Γ)) K (2 - Γ) b c X :=
  polytropicDensityV_expVolumeOfX C K (2 - Γ) b c hVX hX

/-- On any local shifted-torsion domain satisfying the polytropic reality condition
`C_X X^{(Γ - 1) (b + 2 c) / (2 c)} - K > 0`, the exponential-branch polytropic density
`expPolytropicDensityX` is strictly positive. -/
theorem expPolytropicDensityX_pos {CX K Γ b c X : ℝ}
    (hbranch : 0 < CX * X ^ ((Γ - 1) * (b + 2 * c) / (2 * c)) - K) :
    0 < expPolytropicDensityX CX K Γ b c X := by
  rw [expPolytropicDensityX_def]
  exact Real.rpow_pos_of_pos hbranch (1 / (Γ - 1))

/-- When the polytropic index `n = 1 / (Γ - 1)` is an integer `m : ℤ`,
`expPolytropicDensityX C_X K Γ b c X` reduces to an integer power without requiring positivity
of `C_X X^{(Γ - 1)(b + 2c)/(2c)} - K`. -/
theorem expPolytropicDensityX_intCast {CX K Γ b c X : ℝ} {m : ℤ}
    (hm : 1 / (Γ - 1) = (m : ℝ)) :
    expPolytropicDensityX CX K Γ b c X =
      (CX * X ^ ((Γ - 1) * (b + 2 * c) / (2 * c)) - K) ^ m := by
  rw [expPolytropicDensityX_def, hm, Real.rpow_intCast]

/-- On any admissible polytropic reality branch `C_X X^{(Γ - 1) (b + 2 c) / (2 c)} - K > 0`, the
polytropic squared sound speed `c_s²(ρ_poly(X))` is nonnegative if and only if `K Γ ≥ 0`. -/
theorem polytropicSoundSpeedSq_expPolytropicDensityX_nonneg_iff {CX K Γ b c X : ℝ}
    (hbranch : 0 < CX * X ^ ((Γ - 1) * (b + 2 * c) / (2 * c)) - K) :
    0 ≤ polytropicSoundSpeedSq K Γ (expPolytropicDensityX CX K Γ b c X) ↔ 0 ≤ K * Γ :=
  polytropicSoundSpeedSq_nonneg_iff (expPolytropicDensityX_pos hbranch)

/-- Substituting the exponential-branch volume `V(X) = V_X X^{-(b + 2 c) / (2 c)}` into the
volume-parameterized barotropic density `barotropicDensityV` yields `expBarotropicDensityX` with
`ρ_X = ρ₀ V_X^{-(1 + K)}`. -/
theorem barotropicDensityV_expVolumeOfX (ρ₀ K b c : ℝ) {VX X : ℝ}
    (hVX : 0 < VX) (hX : 0 < X) :
    barotropicDensityV ρ₀ K (expVolumeOfX VX b c X) =
      expBarotropicDensityX (expBarotropicRhoX ρ₀ VX K) K b c X := by
  rw [barotropicDensityV_def, expVolumeOfX_def, expBarotropicDensityX_def, expBarotropicRhoX_def]
  have hXpow : 0 < X ^ (-(b + 2 * c) / (2 * c)) := Real.rpow_pos_of_pos hX _
  rw [Real.mul_rpow hVX.le hXpow.le, ← Real.rpow_mul hX.le]
  have hexp : -(b + 2 * c) / (2 * c) * -(1 + K) = (1 + K) * (b + 2 * c) / (2 * c) := by ring
  rw [hexp]
  ring

/-- Shared asymptotic helper: if `X ^ (-p) → 0` along a filter `l` supported on `X > 0`, and
`0 < C₁` with `p * q = r`, then `(c₀ + C₁ * X ^ p) ^ q / (C₁ ^ q * X ^ r) → 1` along `l`. -/
private theorem tendsto_rpow_shifted_dominant_ratio {c₀ C₁ p q r : ℝ} {l : Filter ℝ}
    (hC₁ : 0 < C₁) (hpq : p * q = r) (hl_pos : ∀ᶠ X : ℝ in l, 0 < X)
    (hpow0 : Filter.Tendsto (fun X : ℝ ↦ X ^ (-p)) l (nhds 0)) :
    Filter.Tendsto (fun X : ℝ ↦ (c₀ + C₁ * X ^ p) ^ q / (C₁ ^ q * X ^ r)) l (nhds 1) := by
  have hlin : Filter.Tendsto (fun X : ℝ ↦ c₀ / C₁ * X ^ (-p) + 1) l (nhds 1) := by
    simpa using (hpow0.const_mul (c₀ / C₁)).add_const 1
  have hrpow :
      Filter.Tendsto (fun X : ℝ ↦ (c₀ / C₁ * X ^ (-p) + 1) ^ q) l (nhds ((1 : ℝ) ^ q)) :=
    (Real.continuousAt_rpow_const 1 q (Or.inl one_ne_zero)).tendsto.comp hlin
  rw [Real.one_rpow] at hrpow
  refine hrpow.congr' ?_
  filter_upwards [hl_pos, hlin.eventually (lt_mem_nhds zero_lt_one)] with X hX hpos
  have hXpow : 0 < X ^ p := Real.rpow_pos_of_pos hX _
  have hCpow : 0 < C₁ * X ^ p := mul_pos hC₁ hXpow
  have hfac : c₀ + C₁ * X ^ p = (C₁ * X ^ p) * (c₀ / C₁ * X ^ (-p) + 1) := by
    rw [Real.rpow_neg hX.le]
    field_simp [hC₁.ne', hXpow.ne']
  have hlead : (C₁ * X ^ p) ^ q = C₁ ^ q * X ^ r := by
    rw [Real.mul_rpow hC₁.le hXpow.le, ← Real.rpow_mul hX.le, hpq]
  have hlead_pos : 0 < C₁ ^ q * X ^ r :=
    mul_pos (Real.rpow_pos_of_pos hC₁ _) (Real.rpow_pos_of_pos hX _)
  rw [hfac, Real.mul_rpow hCpow.le hpos.le, hlead, mul_div_cancel_left₀ _ hlead_pos.ne']

/-- Asymptotic early-volume Chaplygin ratio `ρ_Ch(X) / (B_X^{1/(1+α)} X^{(b+2c)/(2c)}) → 1` as
`X → +∞` with `A ≠ 0` permitted, whenever `B_X > 0`, `1 + α ≠ 0`, and
`(1 + α)(b + 2c)/(2c) > 0`. -/
theorem tendsto_expChaplyginDensityX_early_ratio {A BX α b c : ℝ}
    (hBX : 0 < BX) (hα : 1 + α ≠ 0) (hexp : 0 < (1 + α) * (b + 2 * c) / (2 * c)) :
    Filter.Tendsto
      (fun X ↦ expChaplyginDensityX A BX α b c X / expChaplyginEarlyDensityX BX α b c X)
      Filter.atTop (nhds 1) := by
  have hpq : ((1 + α) * (b + 2 * c) / (2 * c)) * (1 / (1 + α)) = (b + 2 * c) / (2 * c) := by
    field_simp [hα]
  simpa only [expChaplyginDensityX_def, expChaplyginEarlyDensityX_def] using
    tendsto_rpow_shifted_dominant_ratio (c₀ := A) hBX hpq (Filter.eventually_gt_atTop 0)
      (tendsto_rpow_neg_atTop hexp)

/-- Asymptotic early-volume modified Chaplygin ratio
`ρ_MCG(X) / (B_X^{1/(1+α)} X^{(1+C)(b+2c)/(2c)}) → 1` as `X → +∞` with `A ≠ 0` permitted,
whenever `B_X > 0`, `1 + α ≠ 0`, and `(1 + C)(1 + α)(b + 2c)/(2c) > 0`. -/
theorem tendsto_expModChaplyginDensityX_early_ratio {C A BX α b c : ℝ}
    (hBX : 0 < BX) (hα : 1 + α ≠ 0)
    (hexp : 0 < (1 + C) * (1 + α) * (b + 2 * c) / (2 * c)) :
    Filter.Tendsto
      (fun X ↦ expModChaplyginDensityX C A BX α b c X /
        expModChaplyginEarlyDensityX C BX α b c X)
      Filter.atTop (nhds 1) := by
  have hpq :
      ((1 + C) * (1 + α) * (b + 2 * c) / (2 * c)) * (1 / (1 + α)) =
        (1 + C) * (b + 2 * c) / (2 * c) := by
    field_simp [hα]
  simpa only [expModChaplyginDensityX_def, expModChaplyginEarlyDensityX_def] using
    tendsto_rpow_shifted_dominant_ratio (c₀ := A / (1 + C)) hBX hpq (Filter.eventually_gt_atTop 0)
      (tendsto_rpow_neg_atTop hexp)

/-- Dominant-branch asymptotic ratio `ρ_poly,rep(X) / (C_X^{1/(1-Γ)} X^{(b+2c)/(2c)}) → 1` as
`X → +∞` with `K ≠ 0` permitted on the repaired `(2 - Γ)` polytropic profile when
`(1 - Γ)(b + 2c)/(2c) > 0` and `C_X > 0`. -/
theorem tendsto_expPolytropicDensityX_two_sub_dominant_ratio_atTop {CX K Γ b c : ℝ}
    (hCX : 0 < CX) (hΓ : 1 - Γ ≠ 0) (hexp : 0 < (1 - Γ) * (b + 2 * c) / (2 * c)) :
    Filter.Tendsto
      (fun X ↦ expPolytropicDensityX CX K (2 - Γ) b c X /
        expPolytropicDominantDensityX CX (2 - Γ) b c X)
      Filter.atTop (nhds 1) := by
  have hΓ' : 2 - Γ - 1 ≠ 0 := by intro h; apply hΓ; linarith
  have hexp' : 0 < (2 - Γ - 1) * (b + 2 * c) / (2 * c) := by
    have hpeq : (2 - Γ - 1) * (b + 2 * c) / (2 * c) = (1 - Γ) * (b + 2 * c) / (2 * c) := by ring
    rw [hpeq]; exact hexp
  have hpq :
      ((2 - Γ - 1) * (b + 2 * c) / (2 * c)) * (1 / (2 - Γ - 1)) = (b + 2 * c) / (2 * c) := by
    field_simp [hΓ']
  refine (tendsto_rpow_shifted_dominant_ratio (c₀ := -K) hCX hpq
    (Filter.eventually_gt_atTop 0) (tendsto_rpow_neg_atTop hexp')).congr (fun X ↦ ?_)
  rw [expPolytropicDensityX_def, expPolytropicDominantDensityX_def, neg_add_eq_sub]

/-- Dominant-branch asymptotic ratio `ρ_poly,rep(X) / (C_X^{1/(1-Γ)} X^{(b+2c)/(2c)}) → 1` as
`X → 0⁺` with `K ≠ 0` permitted on the repaired `(2 - Γ)` polytropic profile when
`(1 - Γ)(b + 2c)/(2c) < 0` and `C_X > 0`. -/
theorem tendsto_expPolytropicDensityX_two_sub_dominant_ratio_within {CX K Γ b c : ℝ}
    (hCX : 0 < CX) (hΓ : 1 - Γ ≠ 0) (hexp : (1 - Γ) * (b + 2 * c) / (2 * c) < 0) :
    Filter.Tendsto
      (fun X ↦ expPolytropicDensityX CX K (2 - Γ) b c X /
        expPolytropicDominantDensityX CX (2 - Γ) b c X)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hΓ' : 2 - Γ - 1 ≠ 0 := by intro h; apply hΓ; linarith
  have hnegp : 0 < -((2 - Γ - 1) * (b + 2 * c) / (2 * c)) := by
    have hpeq : (2 - Γ - 1) * (b + 2 * c) / (2 * c) = (1 - Γ) * (b + 2 * c) / (2 * c) := by ring
    linarith
  have hpq :
      ((2 - Γ - 1) * (b + 2 * c) / (2 * c)) * (1 / (2 - Γ - 1)) = (b + 2 * c) / (2 * c) := by
    field_simp [hΓ']
  have hpow0 :
      Filter.Tendsto (fun X : ℝ ↦ X ^ (-((2 - Γ - 1) * (b + 2 * c) / (2 * c))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Real.zero_rpow hnegp.ne'] using
      tendsto_nhdsWithin_of_tendsto_nhds
        ((Real.continuousAt_rpow_const 0 _ (Or.inr hnegp.le)).tendsto)
  refine (tendsto_rpow_shifted_dominant_ratio (c₀ := -K) hCX hpq
    self_mem_nhdsWithin hpow0).congr (fun X ↦ ?_)
  rw [expPolytropicDensityX_def, expPolytropicDominantDensityX_def, neg_add_eq_sub]

end Papers.arxiv_2607_08343
