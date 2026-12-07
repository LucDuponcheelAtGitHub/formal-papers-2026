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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2607_08343.KantowskiSachsGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power-Law Kantowski--Sachs Ansatz and Cauchy--Euler Reconstruction Operator

This module formalizes Subsection 4.1 (Eqs. (40)–(45)) and
the standalone second-order Cauchy--Euler differential operator framework from Subsection 4.2
(Eqs. (49)–(52)) of
`arXiv:2607.08343v2`. Its mismatch with the actual `c = 1` Kantowski--Sachs field equations
(which reduce to a first-order density ODE and a `γ₀ = 0` reduced relation with source
`(T_*/4) κ (ρ + p_r)`) is proved in `PowerLawReconstruction.lean`.

## Main declarations

* `Papers.arxiv_2607_08343.powerLawScale`: Power-law scale factor `a₀ t^a`.
* `Papers.arxiv_2607_08343.ksVolume_powerLawScale`,
  `Papers.arxiv_2607_08343.ksTorsionScalar_powerLawScale`: Power-law Kantowski--Sachs volume
  `b₀ c₀² t^{b + 2c}` and torsion scalar `2 c (c + 2 b) / t² - 2 / (c₀² t^{2c})`.
* `Papers.arxiv_2607_08343.powerLawTStar`, `Papers.arxiv_2607_08343.powerLawTimeOfT`,
  `Papers.arxiv_2607_08343.powerLawVStar`, `Papers.arxiv_2607_08343.powerLawVolumeOfT`:
  The `c = 1` invertible branch constants `T_*`, `V_*` and inverse mappings `t(T)`, `V(T)`.
* `Papers.arxiv_2607_08343.cauchyEulerOp`, `Papers.arxiv_2607_08343.cauchyEulerCharPoly`,
  `Papers.arxiv_2607_08343.cauchyEulerRootPlus`,
  `Papers.arxiv_2607_08343.cauchyEulerRootMinus`,
  `Papers.arxiv_2607_08343.powerLawHomogeneousF`,
  `Papers.arxiv_2607_08343.powerLawParticularF`,
  `Papers.arxiv_2607_08343.powerLawResonantLogMode`,
  `Papers.arxiv_2607_08343.powerLawResonantParticularF`: Cauchy--Euler differential operator,
  characteristic polynomial and roots, homogeneous solution, non-resonant power-law particular
  solution, and resonant logarithmic modes.

## Source correspondence

* Section 4 (Subsections 4.1--4.2, Eqs. (40)--(45) and (49)--(52)):
  - Eq. (40) (`chaplygin_polytropic_KS_FTvarxiv.tex:656-662`): `powerLawScale`,
    `powerLawScale_pos`, `hasDerivAt_powerLawScale`, `deriv_powerLawScale`,
    `hubbleRate_powerLawScale`.
  - Eq. (41): `ksVolume_powerLawScale`.
  - Eq. (42): `ksTorsionScalar_powerLawScale`.
  - Eq. (43): `powerLawTStar`, `ksTorsionScalar_powerLawScale_one`.
  - Eq. (44): `powerLawTimeOfT`, `powerLawTimeOfT_pos`, `powerLawTimeOfT_div_sq`,
    `div_powerLawTimeOfT_sq`.
  - Eq. (45): `powerLawVStar`, `powerLawVolumeOfT`, `powerLawVolumeOfT_pos`,
    `ksVolume_powerLawScale_one_comp_powerLawTimeOfT`,
    `ksVolume_powerLawScale_one_comp_powerLawTimeOfT_of_pos_div`.
  - Eq. (49) (`chaplygin_polytropic_KS_FTvarxiv.tex:714-717`): `cauchyEulerOp`,
    `cauchyEulerOp_add`, `cauchyEulerOp_const_mul_rpow`.
  - Eq. (50): `cauchyEulerCharPoly`, `cauchyEulerRootPlus`, `cauchyEulerRootMinus`,
    `cauchyEulerCharPoly_cauchyEulerRootPlus`, `cauchyEulerCharPoly_cauchyEulerRootMinus`,
    `powerLawHomogeneousF`, `cauchyEulerOp_powerLawHomogeneousF`,
    `cauchyEulerOp_powerLawHomogeneousF_roots`.
  - Eqs. (51)--(52): `powerLawParticularF`, `cauchyEulerOp_powerLawParticularF`,
    `powerLawResonantLogMode`, `cauchyEulerOp_powerLawResonantLogMode`,
    `powerLawResonantParticularF`, `cauchyEulerOp_powerLawResonantParticularF`.
-/

public section

namespace Papers.arxiv_2607_08343

/-! ### Subsection 4.1: Power-Law Ansatz and the Invertible `c = 1` Branch -/

/-- Power-law directional scale factor `A(t) = a₀ t^a` on `t > 0`. -/
noncomputable def powerLawScale (a₀ a t : ℝ) : ℝ :=
  a₀ * t ^ a

/-- Definitional expansion of `powerLawScale`. -/
theorem powerLawScale_def (a₀ a t : ℝ) :
    powerLawScale a₀ a t = a₀ * t ^ a := by rfl

/-- Evaluation of `powerLawScale`. -/
@[simp, grind =]
theorem powerLawScale_apply (a₀ a t : ℝ) :
    powerLawScale a₀ a t = a₀ * t ^ a := by rfl

/-- The power-law scale factor `a₀ t^a` is strictly positive for `a₀ > 0` and `t > 0`. -/
theorem powerLawScale_pos {a₀ a t : ℝ} (ha₀ : 0 < a₀) (ht : 0 < t) :
    0 < powerLawScale a₀ a t := by
  rw [powerLawScale_def]
  exact mul_pos ha₀ (Real.rpow_pos_of_pos ht a)

/-- The power-law scale factor `a₀ t^a` is nonzero for `a₀ ≠ 0` and `t > 0`. -/
theorem powerLawScale_ne_zero {a₀ a t : ℝ} (ha₀ : a₀ ≠ 0) (ht : 0 < t) :
    powerLawScale a₀ a t ≠ 0 := by
  rw [powerLawScale_def]
  exact mul_ne_zero ha₀ (Real.rpow_pos_of_pos ht a).ne'

/-- Pointwise time derivative of the power-law scale factor `A(t) = a₀ t^a` at `t > 0`. -/
theorem hasDerivAt_powerLawScale (a₀ a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (powerLawScale a₀ a) (a₀ * a * t ^ (a - 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ a) (a * t ^ (a - 1)) t := by
    simpa using Real.hasDerivAt_rpow_const (x := t) (p := a) (Or.inl ht.ne')
  have h2 : HasDerivAt (powerLawScale a₀ a) (a₀ * (a * t ^ (a - 1))) t :=
    h1.const_mul a₀
  exact h2.congr_deriv (by ring)

/-- Formula for `deriv (powerLawScale a₀ a) t` at `t > 0`. -/
theorem deriv_powerLawScale (a₀ a : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (powerLawScale a₀ a) t = a₀ * a * t ^ (a - 1) :=
  (hasDerivAt_powerLawScale a₀ a ht).deriv

/-- The directional Hubble expansion rate `H(t) = A'(t) / A(t)` of a power-law scale factor
`A(t) = a₀ t^a` with `a₀ ≠ 0` and `t > 0` is `a / t`. -/
theorem hubbleRate_powerLawScale {a₀ a t : ℝ} (ha₀ : a₀ ≠ 0) (ht : 0 < t) :
    hubbleRate (powerLawScale a₀ a) t = a / t := by
  rw [hubbleRate_def, deriv_powerLawScale a₀ a ht, powerLawScale_def, Real.rpow_sub ht,
    Real.rpow_one]
  have hpow : t ^ a ≠ 0 := (Real.rpow_pos_of_pos ht a).ne'
  field_simp [ha₀, hpow, ht.ne']

/-- For power-law directional scale factors `A₂(t) = b₀ t^b` and `A₃(t) = c₀ t^c` with `t > 0`,
the Kantowski--Sachs volume factor is `V(t) = b₀ c₀² t^{b + 2c}`. -/
theorem ksVolume_powerLawScale (b₀ b c₀ c : ℝ) {t : ℝ} (ht : 0 < t) :
    ksVolume (powerLawScale b₀ b) (powerLawScale c₀ c) t =
      b₀ * c₀ ^ 2 * t ^ (b + 2 * c) := by
  rw [ksVolume_def, powerLawScale_def, powerLawScale_def, mul_pow, ← Real.rpow_natCast (t ^ c) 2,
    ← Real.rpow_mul ht.le, Nat.cast_two]
  calc
    b₀ * t ^ b * (c₀ ^ 2 * t ^ (c * 2))
      = b₀ * c₀ ^ 2 * (t ^ b * t ^ (2 * c)) := by
        rw [show c * 2 = 2 * c by ring]
        ring
    _ = b₀ * c₀ ^ 2 * t ^ (b + 2 * c) := by
        rw [← Real.rpow_add ht]

/-- For power-law directional scale factors `A₂(t) = b₀ t^b` and `A₃(t) = c₀ t^c` with `b₀ ≠ 0`,
`c₀ ≠ 0`, and `t > 0`, the Kantowski--Sachs torsion scalar is
`T(t) = 2 c (c + 2 b) / t² - 2 / (c₀² t^{2c})`. -/
theorem ksTorsionScalar_powerLawScale {b₀ c₀ t : ℝ} (b c : ℝ)
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (ht : 0 < t) :
    ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ c) t =
      2 * c * (c + 2 * b) / t ^ 2 - 2 / (c₀ ^ 2 * t ^ (2 * c)) := by
  rw [ksTorsionScalar_def, hubbleRate_powerLawScale hb₀ ht, hubbleRate_powerLawScale hc₀ ht,
    powerLawScale_def, mul_pow, ← Real.rpow_natCast (t ^ c) 2, ← Real.rpow_mul ht.le,
    Nat.cast_two, show c * 2 = 2 * c by ring]
  congr 1
  field_simp [ht.ne']

/-- The characteristic torsion constant `T_* = 2 (1 + 2 b) - 2 / c₀²` of the analytically
invertible `c = 1` power-law Kantowski--Sachs branch. -/
noncomputable def powerLawTStar (b c₀ : ℝ) : ℝ :=
  2 * (1 + 2 * b) - 2 / c₀ ^ 2

/-- Definitional expansion of `powerLawTStar`. -/
theorem powerLawTStar_def (b c₀ : ℝ) :
    powerLawTStar b c₀ = 2 * (1 + 2 * b) - 2 / c₀ ^ 2 := by rfl

/-- Evaluation of `powerLawTStar`. -/
@[simp, grind =]
theorem powerLawTStar_apply (b c₀ : ℝ) :
    powerLawTStar b c₀ = 2 * (1 + 2 * b) - 2 / c₀ ^ 2 := by rfl

/-- On the `c = 1` power-law branch (`A₂(t) = b₀ t^b`, `A₃(t) = c₀ t¹`), both terms of the
Kantowski--Sachs torsion scalar scale as `t⁻²`, yielding `T(t) = T_* / t²`. -/
theorem ksTorsionScalar_powerLawScale_one {b₀ c₀ t : ℝ} (b : ℝ)
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (ht : 0 < t) :
    ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t =
      powerLawTStar b c₀ / t ^ 2 := by
  rw [ksTorsionScalar_powerLawScale b 1 hb₀ hc₀ ht, powerLawTStar_def]
  have hpow : t ^ (2 * (1 : ℝ)) = t ^ 2 := by
    rw [mul_one]
    exact Real.rpow_two t
  rw [hpow]
  field_simp [hc₀, ht.ne']

/-- Local inverse cosmic time `t(T) = (T_* / T)^{1/2}` as a function of the torsion scalar `T` on
the `c = 1` power-law branch. -/
noncomputable def powerLawTimeOfT (TStar T : ℝ) : ℝ :=
  (TStar / T) ^ ((1 : ℝ) / 2)

/-- Definitional expansion of `powerLawTimeOfT`. -/
theorem powerLawTimeOfT_def (TStar T : ℝ) :
    powerLawTimeOfT TStar T = (TStar / T) ^ ((1 : ℝ) / 2) := by rfl

/-- Evaluation of `powerLawTimeOfT`. -/
@[simp, grind =]
theorem powerLawTimeOfT_apply (TStar T : ℝ) :
    powerLawTimeOfT TStar T = (TStar / T) ^ ((1 : ℝ) / 2) := by rfl

/-- When `T_*` and `T` have the same nonzero sign (`T_* / T > 0`), the reconstructed cosmic time
`t(T) = (T_* / T)^{1/2}` is strictly positive. -/
theorem powerLawTimeOfT_pos {TStar T : ℝ} (h : 0 < TStar / T) :
    0 < powerLawTimeOfT TStar T := by
  rw [powerLawTimeOfT_def]
  exact Real.rpow_pos_of_pos h (1 / 2)

/-- Left inverse identity `t(T_* / t²) = t` on the positive cosmic-time branch `t > 0` for any
nonzero `T_* ≠ 0` (covering both positive and negative torsion branches). -/
theorem powerLawTimeOfT_div_sq {TStar t : ℝ} (hTStar : TStar ≠ 0) (ht : 0 < t) :
    powerLawTimeOfT TStar (TStar / t ^ 2) = t := by
  rw [powerLawTimeOfT_def, div_div_cancel₀ hTStar, ← Real.rpow_natCast t 2,
    ← Real.rpow_mul ht.le, Nat.cast_two]
  norm_num

/-- Right inverse identity `T_* / t(T)² = T` on any local branch where `T_* / T > 0`. -/
theorem div_powerLawTimeOfT_sq {TStar T : ℝ} (h : 0 < TStar / T) :
    TStar / (powerLawTimeOfT TStar T) ^ 2 = T := by
  have hsq : (powerLawTimeOfT TStar T) ^ 2 = TStar / T := by
    rw [powerLawTimeOfT_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h.le, Nat.cast_two]
    norm_num
  have hTStar : TStar ≠ 0 := by
    intro h0
    rw [h0, zero_div] at h
    exact lt_irrefl 0 h
  rw [hsq, div_div_cancel₀ hTStar]

/-- Characteristic volume constant `V_* = b₀ c₀² T_*^{(b+2)/2}` on the `c = 1` power-law
Kantowski--Sachs branch. -/
noncomputable def powerLawVStar (b₀ c₀ b TStar : ℝ) : ℝ :=
  b₀ * c₀ ^ 2 * TStar ^ ((b + 2) / 2)

/-- Definitional expansion of `powerLawVStar`. -/
theorem powerLawVStar_def (b₀ c₀ b TStar : ℝ) :
    powerLawVStar b₀ c₀ b TStar = b₀ * c₀ ^ 2 * TStar ^ ((b + 2) / 2) := by rfl

/-- Evaluation of `powerLawVStar`. -/
@[simp, grind =]
theorem powerLawVStar_apply (b₀ c₀ b TStar : ℝ) :
    powerLawVStar b₀ c₀ b TStar = b₀ * c₀ ^ 2 * TStar ^ ((b + 2) / 2) := by rfl

/-- Torsion-parameterized Kantowski--Sachs volume `V(T) = V_* T^{-(b+2)/2}` on the `c = 1`
power-law branch. -/
noncomputable def powerLawVolumeOfT (VStar b T : ℝ) : ℝ :=
  VStar * T ^ (-(b + 2) / 2)

/-- Definitional expansion of `powerLawVolumeOfT`. -/
theorem powerLawVolumeOfT_def (VStar b T : ℝ) :
    powerLawVolumeOfT VStar b T = VStar * T ^ (-(b + 2) / 2) := by rfl

/-- Evaluation of `powerLawVolumeOfT`. -/
@[simp, grind =]
theorem powerLawVolumeOfT_apply (VStar b T : ℝ) :
    powerLawVolumeOfT VStar b T = VStar * T ^ (-(b + 2) / 2) := by rfl

/-- On any positive volume branch `V_* > 0` and `T > 0`, `powerLawVolumeOfT V_* b T` is strictly
positive. -/
theorem powerLawVolumeOfT_pos {VStar b T : ℝ} (hVStar : 0 < VStar) (hT : 0 < T) :
    0 < powerLawVolumeOfT VStar b T := by
  rw [powerLawVolumeOfT_def]
  exact mul_pos hVStar (Real.rpow_pos_of_pos hT _)

/-- Substituting the inverse relation `t(T) = (T_* / T)^{1/2}` into the `c = 1` power-law
Kantowski--Sachs volume `V(t) = b₀ c₀² t^{b+2}` yields `V(T) = V_* T^{-(b+2)/2}` with
`V_* = b₀ c₀² T_*^{(b+2)/2}` for `T_* > 0` and `T > 0`. -/
theorem ksVolume_powerLawScale_one_comp_powerLawTimeOfT (b₀ c₀ b : ℝ) {TStar T : ℝ}
    (hTStar : 0 < TStar) (hT : 0 < T) :
    ksVolume (powerLawScale b₀ b) (powerLawScale c₀ 1) (powerLawTimeOfT TStar T) =
      powerLawVolumeOfT (powerLawVStar b₀ c₀ b TStar) b T := by
  have hdiv : 0 < TStar / T := div_pos hTStar hT
  have ht : 0 < powerLawTimeOfT TStar T := powerLawTimeOfT_pos hdiv
  rw [ksVolume_powerLawScale b₀ b c₀ 1 ht, powerLawVolumeOfT_def, powerLawVStar_def,
    powerLawTimeOfT_def, show b + 2 * (1 : ℝ) = b + 2 by ring, ← Real.rpow_mul hdiv.le,
    show (1 : ℝ) / 2 * (b + 2) = (b + 2) / 2 by ring,
    Real.div_rpow hTStar.le hT.le, div_eq_mul_inv, ← Real.rpow_neg hT.le,
    show -((b + 2) / 2) = -(b + 2) / 2 by ring]
  ring

/-- Sign-invariant volume substitution for the `c = 1` power-law branch: whenever `T_* / T > 0`
(covering both positive-torsion `T_*, T > 0` and negative-torsion `T_*, T < 0` branches),
substituting `t(T) = (T_* / T)^{1/2}` yields `b₀ c₀² (T_* / T)^{(b+2)/2}`. -/
theorem ksVolume_powerLawScale_one_comp_powerLawTimeOfT_of_pos_div (b₀ c₀ b : ℝ)
    {TStar T : ℝ} (h : 0 < TStar / T) :
    ksVolume (powerLawScale b₀ b) (powerLawScale c₀ 1) (powerLawTimeOfT TStar T) =
      b₀ * c₀ ^ 2 * (TStar / T) ^ ((b + 2) / 2) := by
  have ht : 0 < powerLawTimeOfT TStar T := powerLawTimeOfT_pos h
  rw [ksVolume_powerLawScale b₀ b c₀ 1 ht, powerLawTimeOfT_def,
    show b + 2 * (1 : ℝ) = b + 2 by ring, ← Real.rpow_mul h.le,
    show (1 : ℝ) / 2 * (b + 2) = (b + 2) / 2 by ring]

/-! ### Second-Order Cauchy--Euler Operator and Modes -/

/-- The second-order Cauchy--Euler differential operator
`L_{γ₁,γ₀}[F](T) = T² F''(T) + γ₁ T F'(T) + γ₀ F(T)` governing the power-law teleparallel
reconstruction equation. -/
noncomputable def cauchyEulerOp (γ₁ γ₀ : ℝ) (F : ℝ → ℝ) (T : ℝ) : ℝ :=
  T ^ 2 * deriv (deriv F) T + γ₁ * T * deriv F T + γ₀ * F T

/-- Definitional expansion of `cauchyEulerOp`. -/
theorem cauchyEulerOp_def (γ₁ γ₀ : ℝ) (F : ℝ → ℝ) (T : ℝ) :
    cauchyEulerOp γ₁ γ₀ F T =
      T ^ 2 * deriv (deriv F) T + γ₁ * T * deriv F T + γ₀ * F T := by rfl

/-- Evaluation of `cauchyEulerOp`. -/
@[simp, grind =]
theorem cauchyEulerOp_apply (γ₁ γ₀ : ℝ) (F : ℝ → ℝ) (T : ℝ) :
    cauchyEulerOp γ₁ γ₀ F T =
      T ^ 2 * deriv (deriv F) T + γ₁ * T * deriv F T + γ₀ * F T := by rfl

/-- The characteristic (indicial) polynomial `P(s) = s (s - 1) + γ₁ s + γ₀` of the Cauchy--Euler
operator `cauchyEulerOp γ₁ γ₀`. -/
def cauchyEulerCharPoly (γ₁ γ₀ s : ℝ) : ℝ :=
  s * (s - 1) + γ₁ * s + γ₀

/-- Definitional expansion of `cauchyEulerCharPoly`. -/
theorem cauchyEulerCharPoly_def (γ₁ γ₀ s : ℝ) :
    cauchyEulerCharPoly γ₁ γ₀ s = s * (s - 1) + γ₁ * s + γ₀ := by rfl

/-- Evaluation of `cauchyEulerCharPoly`. -/
@[simp, grind =]
theorem cauchyEulerCharPoly_apply (γ₁ γ₀ s : ℝ) :
    cauchyEulerCharPoly γ₁ γ₀ s = s * (s - 1) + γ₁ * s + γ₀ := by rfl

/-- Upper characteristic exponent `m₁ = (1 - γ₁ + √((γ₁ - 1)² - 4 γ₀)) / 2` of the Cauchy--Euler
reconstruction equation. -/
noncomputable def cauchyEulerRootPlus (γ₁ γ₀ : ℝ) : ℝ :=
  (1 - γ₁ + Real.sqrt ((γ₁ - 1) ^ 2 - 4 * γ₀)) / 2

/-- Definitional expansion of `cauchyEulerRootPlus`. -/
theorem cauchyEulerRootPlus_def (γ₁ γ₀ : ℝ) :
    cauchyEulerRootPlus γ₁ γ₀ =
      (1 - γ₁ + Real.sqrt ((γ₁ - 1) ^ 2 - 4 * γ₀)) / 2 := by rfl

/-- Evaluation of `cauchyEulerRootPlus`. -/
@[simp, grind =]
theorem cauchyEulerRootPlus_apply (γ₁ γ₀ : ℝ) :
    cauchyEulerRootPlus γ₁ γ₀ =
      (1 - γ₁ + Real.sqrt ((γ₁ - 1) ^ 2 - 4 * γ₀)) / 2 := by rfl

/-- Lower characteristic exponent `m₂ = (1 - γ₁ - √((γ₁ - 1)² - 4 γ₀)) / 2` of the Cauchy--Euler
reconstruction equation. -/
noncomputable def cauchyEulerRootMinus (γ₁ γ₀ : ℝ) : ℝ :=
  (1 - γ₁ - Real.sqrt ((γ₁ - 1) ^ 2 - 4 * γ₀)) / 2

/-- Definitional expansion of `cauchyEulerRootMinus`. -/
theorem cauchyEulerRootMinus_def (γ₁ γ₀ : ℝ) :
    cauchyEulerRootMinus γ₁ γ₀ =
      (1 - γ₁ - Real.sqrt ((γ₁ - 1) ^ 2 - 4 * γ₀)) / 2 := by rfl

/-- Evaluation of `cauchyEulerRootMinus`. -/
@[simp, grind =]
theorem cauchyEulerRootMinus_apply (γ₁ γ₀ : ℝ) :
    cauchyEulerRootMinus γ₁ γ₀ =
      (1 - γ₁ - Real.sqrt ((γ₁ - 1) ^ 2 - 4 * γ₀)) / 2 := by rfl

/-- Whenever the discriminant `(γ₁ - 1)² - 4 γ₀` is nonnegative, `cauchyEulerRootPlus γ₁ γ₀` is a
root of `cauchyEulerCharPoly γ₁ γ₀`. -/
theorem cauchyEulerCharPoly_cauchyEulerRootPlus {γ₁ γ₀ : ℝ}
    (hΔ : 0 ≤ (γ₁ - 1) ^ 2 - 4 * γ₀) :
    cauchyEulerCharPoly γ₁ γ₀ (cauchyEulerRootPlus γ₁ γ₀) = 0 := by
  rw [cauchyEulerCharPoly_def, cauchyEulerRootPlus_def]
  have hsq : (Real.sqrt ((γ₁ - 1) ^ 2 - 4 * γ₀)) ^ 2 = (γ₁ - 1) ^ 2 - 4 * γ₀ :=
    Real.sq_sqrt hΔ
  linear_combination (1 : ℝ) / 4 * hsq

/-- Whenever the discriminant `(γ₁ - 1)² - 4 γ₀` is nonnegative, `cauchyEulerRootMinus γ₁ γ₀` is a
root of `cauchyEulerCharPoly γ₁ γ₀`. -/
theorem cauchyEulerCharPoly_cauchyEulerRootMinus {γ₁ γ₀ : ℝ}
    (hΔ : 0 ≤ (γ₁ - 1) ^ 2 - 4 * γ₀) :
    cauchyEulerCharPoly γ₁ γ₀ (cauchyEulerRootMinus γ₁ γ₀) = 0 := by
  rw [cauchyEulerCharPoly_def, cauchyEulerRootMinus_def]
  have hsq : (Real.sqrt ((γ₁ - 1) ^ 2 - 4 * γ₀)) ^ 2 = (γ₁ - 1) ^ 2 - 4 * γ₀ :=
    Real.sq_sqrt hΔ
  linear_combination (1 : ℝ) / 4 * hsq

/-- Homogeneous power-law solution `F_h(T) = C₁ T^{m₁} + C₂ T^{m₂}` of the Cauchy--Euler
reconstruction equation. -/
noncomputable def powerLawHomogeneousF (C₁ C₂ m₁ m₂ T : ℝ) : ℝ :=
  C₁ * T ^ m₁ + C₂ * T ^ m₂

/-- Definitional expansion of `powerLawHomogeneousF`. -/
theorem powerLawHomogeneousF_def (C₁ C₂ m₁ m₂ T : ℝ) :
    powerLawHomogeneousF C₁ C₂ m₁ m₂ T = C₁ * T ^ m₁ + C₂ * T ^ m₂ := by rfl

/-- Evaluation of `powerLawHomogeneousF`. -/
@[simp, grind =]
theorem powerLawHomogeneousF_apply (C₁ C₂ m₁ m₂ T : ℝ) :
    powerLawHomogeneousF C₁ C₂ m₁ m₂ T = C₁ * T ^ m₁ + C₂ * T ^ m₂ := by rfl

/-- Non-resonant power-law particular solution
`F_part(T) = (κ ρ_s / (s (s - 1) + γ₁ s + γ₀)) T^s` of the Cauchy--Euler equation for a pure
power-law source `κ ρ_s T^s`. -/
noncomputable def powerLawParticularF (κ ρ_s γ₁ γ₀ s T : ℝ) : ℝ :=
  (κ * ρ_s / cauchyEulerCharPoly γ₁ γ₀ s) * T ^ s

/-- Definitional expansion of `powerLawParticularF`. -/
theorem powerLawParticularF_def (κ ρ_s γ₁ γ₀ s T : ℝ) :
    powerLawParticularF κ ρ_s γ₁ γ₀ s T =
      (κ * ρ_s / cauchyEulerCharPoly γ₁ γ₀ s) * T ^ s := by rfl

/-- Evaluation of `powerLawParticularF`. -/
@[simp, grind =]
theorem powerLawParticularF_apply (κ ρ_s γ₁ γ₀ s T : ℝ) :
    powerLawParticularF κ ρ_s γ₁ γ₀ s T =
      (κ * ρ_s / cauchyEulerCharPoly γ₁ γ₀ s) * T ^ s := by rfl

/-- Resonant logarithmic mode `T^s ln T` arising when the source exponent `s` satisfies the
resonance condition `s (s - 1) + γ₁ s + γ₀ = 0`. -/
noncomputable def powerLawResonantLogMode (s T : ℝ) : ℝ :=
  T ^ s * Real.log T

/-- Definitional expansion of `powerLawResonantLogMode`. -/
theorem powerLawResonantLogMode_def (s T : ℝ) :
    powerLawResonantLogMode s T = T ^ s * Real.log T := by rfl

/-- Evaluation of `powerLawResonantLogMode`. -/
@[simp, grind =]
theorem powerLawResonantLogMode_apply (s T : ℝ) :
    powerLawResonantLogMode s T = T ^ s * Real.log T := by rfl

/-- Resonant particular solution `(κ ρ_s / (2 s - 1 + γ₁)) T^s ln T` when `s` is a simple
characteristic root (`P(s) = 0` and `2 s - 1 + γ₁ ≠ 0`). -/
noncomputable def powerLawResonantParticularF (κ ρ_s γ₁ s T : ℝ) : ℝ :=
  (κ * ρ_s / (2 * s - 1 + γ₁)) * powerLawResonantLogMode s T

/-- Definitional expansion of `powerLawResonantParticularF`. -/
theorem powerLawResonantParticularF_def (κ ρ_s γ₁ s T : ℝ) :
    powerLawResonantParticularF κ ρ_s γ₁ s T =
      (κ * ρ_s / (2 * s - 1 + γ₁)) * powerLawResonantLogMode s T := by rfl

/-- Evaluation of `powerLawResonantParticularF`. -/
@[simp, grind =]
theorem powerLawResonantParticularF_apply (κ ρ_s γ₁ s T : ℝ) :
    powerLawResonantParticularF κ ρ_s γ₁ s T =
      (κ * ρ_s / (2 * s - 1 + γ₁)) * powerLawResonantLogMode s T := by rfl

/-- First derivative of `x ↦ c * x ^ s` at `x > 0`. -/
private lemma hasDerivAt_const_mul_rpow (c s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ ↦ c * u ^ s) (c * (s * x ^ (s - 1))) x :=
  (Real.hasDerivAt_rpow_const (x := x) (p := s) (Or.inl hx.ne')).const_mul c

/-- Eventual equality of `deriv (fun u ↦ c * u ^ s)` with `fun u ↦ c * (s * u ^ (s - 1))` in a
neighborhood of `T > 0`. -/
private lemma eventuallyEq_deriv_const_mul_rpow (c s : ℝ) {T : ℝ} (hT : 0 < T) :
    deriv (fun u : ℝ ↦ c * u ^ s) =ᶠ[nhds T] fun u : ℝ ↦ c * (s * u ^ (s - 1)) := by
  filter_upwards [lt_mem_nhds hT] with x hx
  exact (hasDerivAt_const_mul_rpow c s hx).deriv

/-- Second derivative of `x ↦ c * x ^ s` at `T > 0`. -/
private lemma hasDerivAt_deriv_const_mul_rpow (c s : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (deriv (fun u : ℝ ↦ c * u ^ s))
      (c * (s * ((s - 1) * T ^ (s - 1 - 1)))) T := by
  have h1 : HasDerivAt (fun u : ℝ ↦ c * (s * u ^ (s - 1)))
      (c * (s * ((s - 1) * T ^ (s - 1 - 1)))) T :=
    ((Real.hasDerivAt_rpow_const (x := T) (p := s - 1) (Or.inl hT.ne')).const_mul s).const_mul c
  exact h1.congr_of_eventuallyEq (eventuallyEq_deriv_const_mul_rpow c s hT)

/-- Action of the Cauchy--Euler operator `cauchyEulerOp γ₁ γ₀` on a power function `x ↦ c * x ^ s`
at `T > 0`: `L_{γ₁,γ₀}[c T^s] = c (s (s - 1) + γ₁ s + γ₀) T^s`. -/
theorem cauchyEulerOp_const_mul_rpow (γ₁ γ₀ c s : ℝ) {T : ℝ} (hT : 0 < T) :
    cauchyEulerOp γ₁ γ₀ (fun x ↦ c * x ^ s) T =
      c * cauchyEulerCharPoly γ₁ γ₀ s * T ^ s := by
  have hd1 : deriv (fun u : ℝ ↦ c * u ^ s) T = c * (s * T ^ (s - 1)) :=
    (hasDerivAt_const_mul_rpow c s hT).deriv
  have hd2 : deriv (deriv (fun u : ℝ ↦ c * u ^ s)) T =
      c * (s * ((s - 1) * T ^ (s - 1 - 1))) :=
    (hasDerivAt_deriv_const_mul_rpow c s hT).deriv
  have hpow1 : T * T ^ (s - 1) = T ^ s := by
    have h := Real.rpow_add hT 1 (s - 1)
    rw [Real.rpow_one, add_sub_cancel] at h
    exact h.symm
  have hpow2 : T ^ 2 * T ^ (s - 1 - 1) = T ^ s := by
    have h := Real.rpow_add hT 2 (s - 1 - 1)
    rw [Real.rpow_two, show 2 + (s - 1 - 1) = s by ring] at h
    exact h.symm
  rw [cauchyEulerOp_def, cauchyEulerCharPoly_def, hd1, hd2]
  calc
    T ^ 2 * (c * (s * ((s - 1) * T ^ (s - 1 - 1)))) +
        γ₁ * T * (c * (s * T ^ (s - 1))) + γ₀ * (c * T ^ s)
      = c * s * (s - 1) * (T ^ 2 * T ^ (s - 1 - 1)) +
          c * γ₁ * s * (T * T ^ (s - 1)) + c * γ₀ * T ^ s := by ring
    _ = c * (s * (s - 1) + γ₁ * s + γ₀) * T ^ s := by
        rw [hpow1, hpow2]
        ring

/-- Linearity of the Cauchy--Euler operator `cauchyEulerOp γ₁ γ₀` under addition of functions that
are differentiable in a neighborhood of `T` and twice differentiable at `T`. -/
theorem cauchyEulerOp_add {γ₁ γ₀ : ℝ} {F G : ℝ → ℝ} {T : ℝ}
    (hF₁ : DifferentiableAt ℝ F T) (hG₁ : DifferentiableAt ℝ G T)
    (hF₂ : DifferentiableAt ℝ (deriv F) T) (hG₂ : DifferentiableAt ℝ (deriv G) T)
    (hF_nhds : ∀ᶠ x in nhds T, DifferentiableAt ℝ F x)
    (hG_nhds : ∀ᶠ x in nhds T, DifferentiableAt ℝ G x) :
    cauchyEulerOp γ₁ γ₀ (fun x ↦ F x + G x) T =
      cauchyEulerOp γ₁ γ₀ F T + cauchyEulerOp γ₁ γ₀ G T := by
  have hderiv_ev : deriv (fun x ↦ F x + G x) =ᶠ[nhds T] fun x ↦ deriv F x + deriv G x := by
    filter_upwards [hF_nhds, hG_nhds] with x hxF hxG
    exact (hxF.hasDerivAt.add hxG.hasDerivAt).deriv
  have hd2 : deriv (deriv (fun x ↦ F x + G x)) T = deriv (deriv F) T + deriv (deriv G) T := by
    rw [hderiv_ev.deriv_eq]
    exact (hF₂.hasDerivAt.add hG₂.hasDerivAt).deriv
  have hd1 : deriv (fun x ↦ F x + G x) T = deriv F T + deriv G T :=
    (hF₁.hasDerivAt.add hG₁.hasDerivAt).deriv
  rw [cauchyEulerOp_def, cauchyEulerOp_def, cauchyEulerOp_def, hd2, hd1]
  ring

/-- Action of the Cauchy--Euler operator on a linear combination of two power functions
`x ↦ c₁ * x ^ s₁ + c₂ * x ^ s₂` at `T > 0`. -/
theorem cauchyEulerOp_add_const_mul_rpow (γ₁ γ₀ c₁ s₁ c₂ s₂ : ℝ) {T : ℝ} (hT : 0 < T) :
    cauchyEulerOp γ₁ γ₀ (fun x ↦ c₁ * x ^ s₁ + c₂ * x ^ s₂) T =
      c₁ * cauchyEulerCharPoly γ₁ γ₀ s₁ * T ^ s₁ +
        c₂ * cauchyEulerCharPoly γ₁ γ₀ s₂ * T ^ s₂ := by
  have h1 : ∀ᶠ x in nhds T, DifferentiableAt ℝ (fun u : ℝ ↦ c₁ * u ^ s₁) x := by
    filter_upwards [lt_mem_nhds hT] with x hx
    exact (hasDerivAt_const_mul_rpow c₁ s₁ hx).differentiableAt
  have h2 : ∀ᶠ x in nhds T, DifferentiableAt ℝ (fun u : ℝ ↦ c₂ * u ^ s₂) x := by
    filter_upwards [lt_mem_nhds hT] with x hx
    exact (hasDerivAt_const_mul_rpow c₂ s₂ hx).differentiableAt
  rw [cauchyEulerOp_add
    (hasDerivAt_const_mul_rpow c₁ s₁ hT).differentiableAt
    (hasDerivAt_const_mul_rpow c₂ s₂ hT).differentiableAt
    (hasDerivAt_deriv_const_mul_rpow c₁ s₁ hT).differentiableAt
    (hasDerivAt_deriv_const_mul_rpow c₂ s₂ hT).differentiableAt
    h1 h2,
    cauchyEulerOp_const_mul_rpow γ₁ γ₀ c₁ s₁ hT,
    cauchyEulerOp_const_mul_rpow γ₁ γ₀ c₂ s₂ hT]

/-- When `m₁` and `m₂` are roots of `cauchyEulerCharPoly γ₁ γ₀`, the homogeneous solution
`powerLawHomogeneousF C₁ C₂ m₁ m₂` satisfies `cauchyEulerOp γ₁ γ₀ F_h T = 0` for all `T > 0`. -/
theorem cauchyEulerOp_powerLawHomogeneousF {γ₁ γ₀ C₁ C₂ m₁ m₂ T : ℝ}
    (hm₁ : cauchyEulerCharPoly γ₁ γ₀ m₁ = 0)
    (hm₂ : cauchyEulerCharPoly γ₁ γ₀ m₂ = 0) (hT : 0 < T) :
    cauchyEulerOp γ₁ γ₀ (powerLawHomogeneousF C₁ C₂ m₁ m₂) T = 0 := by
  have hfun : powerLawHomogeneousF C₁ C₂ m₁ m₂ = fun x ↦ C₁ * x ^ m₁ + C₂ * x ^ m₂ := by
    ext x
    rw [powerLawHomogeneousF_def]
  rw [hfun, cauchyEulerOp_add_const_mul_rpow γ₁ γ₀ C₁ m₁ C₂ m₂ hT, hm₁, hm₂]
  ring

/-- The homogeneous combination built from the explicit quadratic-formula roots
`cauchyEulerRootPlus γ₁ γ₀` and `cauchyEulerRootMinus γ₁ γ₀` solves the homogeneous Cauchy--Euler
equation for all `T > 0` whenever `(γ₁ - 1)² - 4 γ₀ ≥ 0`. -/
theorem cauchyEulerOp_powerLawHomogeneousF_roots {γ₁ γ₀ C₁ C₂ T : ℝ}
    (hΔ : 0 ≤ (γ₁ - 1) ^ 2 - 4 * γ₀) (hT : 0 < T) :
    cauchyEulerOp γ₁ γ₀
      (powerLawHomogeneousF C₁ C₂ (cauchyEulerRootPlus γ₁ γ₀) (cauchyEulerRootMinus γ₁ γ₀)) T =
      0 :=
  cauchyEulerOp_powerLawHomogeneousF (cauchyEulerCharPoly_cauchyEulerRootPlus hΔ)
    (cauchyEulerCharPoly_cauchyEulerRootMinus hΔ) hT

/-- Action of `cauchyEulerOp γ₁ γ₀` on `F_h(T) + c T^s` when `m₁, m₂` are characteristic roots. -/
theorem cauchyEulerOp_powerLawHomogeneousF_add_const_mul_rpow
    {γ₁ γ₀ C₁ C₂ m₁ m₂ c s T : ℝ}
    (hm₁ : cauchyEulerCharPoly γ₁ γ₀ m₁ = 0)
    (hm₂ : cauchyEulerCharPoly γ₁ γ₀ m₂ = 0) (hT : 0 < T) :
    cauchyEulerOp γ₁ γ₀ (fun x ↦ powerLawHomogeneousF C₁ C₂ m₁ m₂ x + c * x ^ s) T =
      c * cauchyEulerCharPoly γ₁ γ₀ s * T ^ s := by
  have hFh_diff : ∀ {x : ℝ}, 0 < x →
      DifferentiableAt ℝ (powerLawHomogeneousF C₁ C₂ m₁ m₂) x := by
    intro x hx
    exact (hasDerivAt_const_mul_rpow C₁ m₁ hx).differentiableAt.add
      (hasDerivAt_const_mul_rpow C₂ m₂ hx).differentiableAt
  have hFh_deriv_ev : deriv (powerLawHomogeneousF C₁ C₂ m₁ m₂) =ᶠ[nhds T]
      fun x ↦ deriv (fun u ↦ C₁ * u ^ m₁) x + deriv (fun u ↦ C₂ * u ^ m₂) x := by
    filter_upwards [lt_mem_nhds hT] with x hx
    exact deriv_add (hasDerivAt_const_mul_rpow C₁ m₁ hx).differentiableAt
      (hasDerivAt_const_mul_rpow C₂ m₂ hx).differentiableAt
  have hFh_d2 : DifferentiableAt ℝ (deriv (powerLawHomogeneousF C₁ C₂ m₁ m₂)) T :=
    ((hasDerivAt_deriv_const_mul_rpow C₁ m₁ hT).add
      (hasDerivAt_deriv_const_mul_rpow C₂ m₂ hT)).congr_of_eventuallyEq
      hFh_deriv_ev |>.differentiableAt
  have h1 : ∀ᶠ x in nhds T, DifferentiableAt ℝ (powerLawHomogeneousF C₁ C₂ m₁ m₂) x := by
    filter_upwards [lt_mem_nhds hT] with x hx
    exact hFh_diff hx
  have h2 : ∀ᶠ x in nhds T, DifferentiableAt ℝ (fun u : ℝ ↦ c * u ^ s) x := by
    filter_upwards [lt_mem_nhds hT] with x hx
    exact (hasDerivAt_const_mul_rpow c s hx).differentiableAt
  rw [cauchyEulerOp_add (hFh_diff hT)
    (hasDerivAt_const_mul_rpow c s hT).differentiableAt hFh_d2
    (hasDerivAt_deriv_const_mul_rpow c s hT).differentiableAt h1 h2,
    cauchyEulerOp_powerLawHomogeneousF hm₁ hm₂ hT, zero_add,
    cauchyEulerOp_const_mul_rpow γ₁ γ₀ c s hT]

/-- Action of `cauchyEulerOp γ₁ γ₀` on `F_h(T) + c₀ + c₁ T^s` when `m₁, m₂` are characteristic
roots. -/
theorem cauchyEulerOp_powerLawHomogeneousF_add_const_add_const_mul_rpow
    {γ₁ γ₀ C₁ C₂ m₁ m₂ c₀ c₁ s T : ℝ}
    (hm₁ : cauchyEulerCharPoly γ₁ γ₀ m₁ = 0)
    (hm₂ : cauchyEulerCharPoly γ₁ γ₀ m₂ = 0) (hT : 0 < T) :
    cauchyEulerOp γ₁ γ₀ (fun x ↦ powerLawHomogeneousF C₁ C₂ m₁ m₂ x + c₀ + c₁ * x ^ s) T =
      γ₀ * c₀ + c₁ * cauchyEulerCharPoly γ₁ γ₀ s * T ^ s := by
  have hG_diff : ∀ {x : ℝ}, 0 < x →
      DifferentiableAt ℝ (fun u ↦ powerLawHomogeneousF C₁ C₂ m₁ m₂ u + c₁ * u ^ s) x := by
    intro x hx
    exact ((hasDerivAt_const_mul_rpow C₁ m₁ hx).differentiableAt.add
      (hasDerivAt_const_mul_rpow C₂ m₂ hx).differentiableAt).add
      (hasDerivAt_const_mul_rpow c₁ s hx).differentiableAt
  have hG_deriv_ev :
      deriv (fun u ↦ powerLawHomogeneousF C₁ C₂ m₁ m₂ u + c₁ * u ^ s) =ᶠ[nhds T]
        fun x ↦ (deriv (fun u ↦ C₁ * u ^ m₁) x + deriv (fun u ↦ C₂ * u ^ m₂) x) +
          deriv (fun u ↦ c₁ * u ^ s) x := by
    filter_upwards [lt_mem_nhds hT] with x hx
    have h1 := hasDerivAt_const_mul_rpow C₁ m₁ hx
    have h2 := hasDerivAt_const_mul_rpow C₂ m₂ hx
    have h3 := hasDerivAt_const_mul_rpow c₁ s hx
    rw [h1.deriv, h2.deriv, h3.deriv]
    exact ((h1.add h2).add h3).deriv
  have hG_d2 : DifferentiableAt ℝ
      (deriv (fun u ↦ powerLawHomogeneousF C₁ C₂ m₁ m₂ u + c₁ * u ^ s)) T :=
    (((hasDerivAt_deriv_const_mul_rpow C₁ m₁ hT).add
      (hasDerivAt_deriv_const_mul_rpow C₂ m₂ hT)).add
      (hasDerivAt_deriv_const_mul_rpow c₁ s hT)).congr_of_eventuallyEq
      hG_deriv_ev |>.differentiableAt
  have hfun : (fun x ↦ powerLawHomogeneousF C₁ C₂ m₁ m₂ x + c₀ + c₁ * x ^ s) =
      fun x ↦ (powerLawHomogeneousF C₁ C₂ m₁ m₂ x + c₁ * x ^ s) + c₀ * x ^ (0 : ℝ) := by
    ext x
    rw [Real.rpow_zero, mul_one]
    ring
  have h1 : ∀ᶠ x in nhds T,
      DifferentiableAt ℝ (fun u ↦ powerLawHomogeneousF C₁ C₂ m₁ m₂ u + c₁ * u ^ s) x := by
    filter_upwards [lt_mem_nhds hT] with x hx
    exact hG_diff hx
  have h2 : ∀ᶠ x in nhds T, DifferentiableAt ℝ (fun u : ℝ ↦ c₀ * u ^ (0 : ℝ)) x := by
    filter_upwards [lt_mem_nhds hT] with x hx
    exact (hasDerivAt_const_mul_rpow c₀ 0 hx).differentiableAt
  rw [hfun, cauchyEulerOp_add (hG_diff hT)
    (hasDerivAt_const_mul_rpow c₀ 0 hT).differentiableAt hG_d2
    (hasDerivAt_deriv_const_mul_rpow c₀ 0 hT).differentiableAt h1 h2,
    cauchyEulerOp_powerLawHomogeneousF_add_const_mul_rpow hm₁ hm₂ hT,
    cauchyEulerOp_const_mul_rpow γ₁ γ₀ c₀ 0 hT]
  have hP0 : cauchyEulerCharPoly γ₁ γ₀ 0 = γ₀ := by
    rw [cauchyEulerCharPoly_def]
    ring
  rw [hP0, Real.rpow_zero, mul_one]
  ring

/-- In the non-resonant case `cauchyEulerCharPoly γ₁ γ₀ s ≠ 0`, the power-law particular solution
`powerLawParticularF κ ρ_s γ₁ γ₀ s` satisfies the inhomogeneous Cauchy--Euler equation with source
`κ ρ_s T^s` for all `T > 0`. -/
theorem cauchyEulerOp_powerLawParticularF {κ ρ_s γ₁ γ₀ s T : ℝ}
    (hNR : cauchyEulerCharPoly γ₁ γ₀ s ≠ 0) (hT : 0 < T) :
    cauchyEulerOp γ₁ γ₀ (powerLawParticularF κ ρ_s γ₁ γ₀ s) T = κ * ρ_s * T ^ s := by
  have hfun : powerLawParticularF κ ρ_s γ₁ γ₀ s =
      fun x ↦ (κ * ρ_s / cauchyEulerCharPoly γ₁ γ₀ s) * x ^ s := by
    ext x
    rw [powerLawParticularF_def]
  rw [hfun, cauchyEulerOp_const_mul_rpow _ _ _ _ hT, div_mul_cancel₀ _ hNR]

/-- Pointwise derivative of the resonant logarithmic mode `x ↦ x ^ s * Real.log x` at `x > 0`. -/
private lemma hasDerivAt_powerLawResonantLogMode (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerLawResonantLogMode s)
      (x ^ (s - 1) * (s * Real.log x + 1)) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ s) (s * x ^ (s - 1)) x := by
    simpa using Real.hasDerivAt_rpow_const (x := x) (p := s) (Or.inl hx.ne')
  have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have h3 : HasDerivAt (powerLawResonantLogMode s)
      (s * x ^ (s - 1) * Real.log x + x ^ s * x⁻¹) x := h1.mul h2
  refine h3.congr_deriv ?_
  have hpow : x ^ s * x⁻¹ = x ^ (s - 1) := by
    rw [Real.rpow_sub hx, Real.rpow_one, div_eq_mul_inv]
  rw [hpow]
  ring

/-- Action of the Cauchy--Euler operator on the resonant logarithmic mode `T^s ln T` when `s` is a
characteristic root (`s (s - 1) + γ₁ s + γ₀ = 0`): the `T^s ln T` terms cancel identically and the
operator produces the pure power `(2 s - 1 + γ₁) T^s`. -/
theorem cauchyEulerOp_powerLawResonantLogMode {γ₁ γ₀ s T : ℝ}
    (hR : cauchyEulerCharPoly γ₁ γ₀ s = 0) (hT : 0 < T) :
    cauchyEulerOp γ₁ γ₀ (powerLawResonantLogMode s) T = (2 * s - 1 + γ₁) * T ^ s := by
  have hderiv_ev : deriv (powerLawResonantLogMode s) =ᶠ[nhds T]
      fun x : ℝ ↦ x ^ (s - 1) * (s * Real.log x + 1) := by
    filter_upwards [lt_mem_nhds hT] with x hx
    exact (hasDerivAt_powerLawResonantLogMode s hx).deriv
  have hd1 : deriv (powerLawResonantLogMode s) T = T ^ (s - 1) * (s * Real.log T + 1) :=
    (hasDerivAt_powerLawResonantLogMode s hT).deriv
  have h2a : HasDerivAt (fun x : ℝ ↦ x ^ (s - 1)) ((s - 1) * T ^ (s - 1 - 1)) T := by
    simpa using Real.hasDerivAt_rpow_const (x := T) (p := s - 1) (Or.inl hT.ne')
  have h2b : HasDerivAt (fun x : ℝ ↦ s * Real.log x + 1) (s * T⁻¹) T := by
    simpa using ((Real.hasDerivAt_log hT.ne').const_mul s).add_const 1
  have hd2 : deriv (deriv (powerLawResonantLogMode s)) T =
      (s - 1) * T ^ (s - 1 - 1) * (s * Real.log T + 1) + T ^ (s - 1) * (s * T⁻¹) := by
    rw [hderiv_ev.deriv_eq]
    exact (h2a.mul h2b).deriv
  have hpow1 : T * T ^ (s - 1) = T ^ s := by
    have h := Real.rpow_add hT 1 (s - 1)
    rw [Real.rpow_one, add_sub_cancel] at h
    exact h.symm
  have hpow2 : T ^ 2 * T ^ (s - 1 - 1) = T ^ s := by
    have h := Real.rpow_add hT 2 (s - 1 - 1)
    rw [Real.rpow_two, show 2 + (s - 1 - 1) = s by ring] at h
    exact h.symm
  have hpow3 : T ^ 2 * (T ^ (s - 1) * (s * T⁻¹)) = s * T ^ s := by
    calc
      T ^ 2 * (T ^ (s - 1) * (s * T⁻¹))
        = s * (T * T⁻¹) * (T * T ^ (s - 1)) := by ring
      _ = s * 1 * T ^ s := by rw [mul_inv_cancel₀ hT.ne', hpow1]
      _ = s * T ^ s := by ring
  rw [cauchyEulerOp_def, hd1, hd2, powerLawResonantLogMode_def]
  calc
    T ^ 2 * ((s - 1) * T ^ (s - 1 - 1) * (s * Real.log T + 1) + T ^ (s - 1) * (s * T⁻¹)) +
        γ₁ * T * (T ^ (s - 1) * (s * Real.log T + 1)) + γ₀ * (T ^ s * Real.log T)
      = (s - 1) * (T ^ 2 * T ^ (s - 1 - 1)) * (s * Real.log T + 1) +
          T ^ 2 * (T ^ (s - 1) * (s * T⁻¹)) +
          γ₁ * (T * T ^ (s - 1)) * (s * Real.log T + 1) +
          γ₀ * T ^ s * Real.log T := by ring
    _ = (s * (s - 1) + γ₁ * s + γ₀) * T ^ s * Real.log T +
          (2 * s - 1 + γ₁) * T ^ s := by
        rw [hpow1, hpow2, hpow3]
        ring
    _ = cauchyEulerCharPoly γ₁ γ₀ s * T ^ s * Real.log T +
          (2 * s - 1 + γ₁) * T ^ s := by rw [cauchyEulerCharPoly_def]
    _ = (2 * s - 1 + γ₁) * T ^ s := by
        rw [hR]
        ring

/-- In the simple resonant case (`cauchyEulerCharPoly γ₁ γ₀ s = 0` and `2 s - 1 + γ₁ ≠ 0`),
`powerLawResonantParticularF κ ρ_s γ₁ s` solves the inhomogeneous Cauchy--Euler equation with
source `κ ρ_s T^s` for all `T > 0`. -/
theorem cauchyEulerOp_powerLawResonantParticularF {κ ρ_s γ₁ γ₀ s T : ℝ}
    (hR : cauchyEulerCharPoly γ₁ γ₀ s = 0) (hS : 2 * s - 1 + γ₁ ≠ 0) (hT : 0 < T) :
    cauchyEulerOp γ₁ γ₀ (powerLawResonantParticularF κ ρ_s γ₁ s) T = κ * ρ_s * T ^ s := by
  have hfun : powerLawResonantParticularF κ ρ_s γ₁ s =
      fun x ↦ (κ * ρ_s / (2 * s - 1 + γ₁)) * powerLawResonantLogMode s x := by
    ext x
    rw [powerLawResonantParticularF_def]
  have hd1 : deriv (fun x ↦ (κ * ρ_s / (2 * s - 1 + γ₁)) * powerLawResonantLogMode s x) T =
      (κ * ρ_s / (2 * s - 1 + γ₁)) * deriv (powerLawResonantLogMode s) T :=
    deriv_const_mul_field _
  have hd2 : deriv (deriv
      (fun x ↦ (κ * ρ_s / (2 * s - 1 + γ₁)) * powerLawResonantLogMode s x)) T =
      (κ * ρ_s / (2 * s - 1 + γ₁)) * deriv (deriv (powerLawResonantLogMode s)) T := by
    rw [show deriv (fun x ↦ (κ * ρ_s / (2 * s - 1 + γ₁)) * powerLawResonantLogMode s x) =
      fun x ↦ (κ * ρ_s / (2 * s - 1 + γ₁)) * deriv (powerLawResonantLogMode s) x from
      funext (fun _ ↦ deriv_const_mul_field _)]
    exact deriv_const_mul_field _
  have hop := cauchyEulerOp_powerLawResonantLogMode hR hT
  rw [hfun, cauchyEulerOp_def, hd1, hd2]
  have hscale :
      T ^ 2 * ((κ * ρ_s / (2 * s - 1 + γ₁)) * deriv (deriv (powerLawResonantLogMode s)) T) +
        γ₁ * T * ((κ * ρ_s / (2 * s - 1 + γ₁)) * deriv (powerLawResonantLogMode s) T) +
        γ₀ * ((κ * ρ_s / (2 * s - 1 + γ₁)) * powerLawResonantLogMode s T) =
      (κ * ρ_s / (2 * s - 1 + γ₁)) *
        cauchyEulerOp γ₁ γ₀ (powerLawResonantLogMode s) T := by
    rw [cauchyEulerOp_def]
    ring
  rw [hscale, hop]
  field_simp [hS]

end Papers.arxiv_2607_08343
