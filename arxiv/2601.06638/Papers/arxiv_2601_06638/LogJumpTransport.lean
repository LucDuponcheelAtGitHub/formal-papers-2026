module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan J. Segura, "A Conservative Log-Size
   Master Equation for Fragmentation PBEs: Jump Transport, Drift--Diffusion Asymptotics, and PSD
   Inference", arXiv:2601.06638 (v2), https://arxiv.org/abs/2601.06638. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Fragmentation Transport Model and the Log-Size Jump Process

This module formalizes Section 4 of Juan J. Segura,
*"A Conservative Log-Size Master Equation for Fragmentation PBEs: Jump Transport,
Drift--Diffusion Asymptotics, and PSD Inference"* (`arXiv:2601.06638v2`).

## Main declarations

- `Papers.arxiv_2601_06638.numberPbeRhs`: right-hand side of the number-density fragmentation
  population balance equation (`\eqref{eq:PBE-number}`).
- `Papers.arxiv_2601_06638.IsMassConservingNumberKernel`: daughter number-kernel mass
  conservation condition `\int_0^y x b_n(x, y) \mathrm{d}x = y` (`\eqref{eq:masscons-number}`).
- `Papers.arxiv_2601_06638.massDensity`: particle mass density `m(x) = x n(x)`.
- `Papers.arxiv_2601_06638.massWeightedKernel`: mass-weighted daughter kernel
  `b_m(x, y) = (x / y) b_n(x, y)` (`\eqref{eq:bm-def}`).
- `Papers.arxiv_2601_06638.IsNormalizedMassKernel`: unit normalization
  `\int_0^y b_m(x, y) \mathrm{d}x = 1` (`\eqref{eq:bm-def}`).
- `Papers.arxiv_2601_06638.massPbeRhs`: right-hand side of the mass-density fragmentation
  population balance equation (`\eqref{eq:PBE-mass}`).
- `Papers.arxiv_2601_06638.massPbeRhs_massDensity_eq`,
  `Papers.arxiv_2601_06638.hasDerivAt_massDensity_eq_massPbeRhs`, and
  `Papers.arxiv_2601_06638.deriv_massDensity_eq_massPbeRhs`: derivation of the mass-density
  PBE `\eqref{eq:PBE-mass}` from the number-density PBE `\eqref{eq:PBE-number}`.
- `Papers.arxiv_2601_06638.integral_massPbeRhs_eq_zero`,
  `Papers.arxiv_2601_06638.hasDerivAt_totalMass_eq_zero`, and
  `Papers.arxiv_2601_06638.deriv_totalMass_eq_zero`: total mass conservation
  `\mathrm{d}M/\mathrm{d}t = 0` via differentiation under the integral sign.
- `Papers.arxiv_2601_06638.selfSimilarSelection` and
  `Papers.arxiv_2601_06638.selfSimilarMassKernel`: homogeneous selection rate `S(x) = k x^\alpha`
  and self-similar daughter kernel `b_m(x, y) = (1 / y) B(x / y)` (`\eqref{eq:selfsimilar}`).
- `Papers.arxiv_2601_06638.IsNormalizedSelfSimilarProfile`: normalization
  `\int_0^1 B(z) \mathrm{d}z = 1` (`\eqref{eq:B-norm}`).
- `Papers.arxiv_2601_06638.logSizeCoord`, `Papers.arxiv_2601_06638.sizeFromLog`, and
  `Papers.arxiv_2601_06638.logMassFractionDensity`: log-size coordinate `\xi = \ln(x / x_0)`
  and normalized mass-fraction density `p(\xi) = (m(x) / M) x` (`\eqref{eq:pdef}`).
- `Papers.arxiv_2601_06638.integral_logMassFractionDensity_eq_one`: unit normalization
  `\int_{-\infty}^\infty p(\xi) \mathrm{d}\xi = 1` (`\eqref{eq:pdef}`).
- `Papers.arxiv_2601_06638.logJumpRate`, `Papers.arxiv_2601_06638.selfSimilarLogJumpRate`,
  and `Papers.arxiv_2601_06638.logJumpKernel`: log-size jump rate `\lambda(\xi)` and jump-length
  kernel `K(u) = \mathrm{e}^{-u} B(\mathrm{e}^{-u})` (`\eqref{eq:lambdaK}`).
- `Papers.arxiv_2601_06638.integral_logJumpKernel_eq_one`: unit normalization
  `\int_0^\infty K(u) \mathrm{d}u = 1` (`\eqref{eq:Knorm}`).
- `Papers.arxiv_2601_06638.logMasterRhs`,
  `Papers.arxiv_2601_06638.logMasterRhs_eq_transformed_massPbeRhs`,
  `Papers.arxiv_2601_06638.hasDerivAt_logMassFractionDensity_eq_logMasterRhs`, and
  `Papers.arxiv_2601_06638.deriv_logMassFractionDensity_eq_logMasterRhs`: derivation of the
  exact conservative log-size jump master equation (`\eqref{eq:master}`).
- `Papers.arxiv_2601_06638.integral_logMasterRhs_eq_zero`,
  `Papers.arxiv_2601_06638.hasDerivAt_integral_logMaster_eq_zero`, and
  `Papers.arxiv_2601_06638.deriv_integral_logMaster_eq_zero`: exact mass-fraction conservation
  `\frac{\mathrm{d}}{\mathrm{d}t}\int_{-\infty}^\infty p(\xi, t)\,\mathrm{d}\xi = 0` of the
  log-size master equation (`\eqref{eq:master}`).

## Source correspondence

- Section 4.1 (compiled `.tex` lines 139–165, `\eqref{eq:PBE-number}`–`\eqref{eq:bm-def}`)
- Section 4.2 (compiled `.tex` lines 166–180, `\eqref{eq:selfsimilar}`–`\eqref{eq:B-norm}`)
- Section 4.3 (compiled `.tex` lines 181–213, `\eqref{eq:pdef}`–`\eqref{eq:Knorm}`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_06638

open MeasureTheory Set

/-! ### Section 4.1: Number density, mass density, and the mass-weighted kernel -/

/-- Right-hand side of the number-density fragmentation population balance equation
`-S(x) n(x) + \int_x^\infty b_n(x, y) S(y) n(y) \mathrm{d}y`. -/
noncomputable def numberPbeRhs (S : ℝ → ℝ) (b_n : ℝ → ℝ → ℝ) (n : ℝ → ℝ) (x : ℝ) : ℝ :=
  -S x * n x + ∫ y in Ioi x, b_n x y * S y * n y

theorem numberPbeRhs_def (S : ℝ → ℝ) (b_n : ℝ → ℝ → ℝ) (n : ℝ → ℝ) :
    numberPbeRhs S b_n n = fun x ↦ -S x * n x + ∫ y in Ioi x, b_n x y * S y * n y := by
  rfl

@[simp, grind =]
theorem numberPbeRhs_apply (S : ℝ → ℝ) (b_n : ℝ → ℝ → ℝ) (n : ℝ → ℝ) (x : ℝ) :
    numberPbeRhs S b_n n x = -S x * n x + ∫ y in Ioi x, b_n x y * S y * n y := by
  rfl

/-- Mass-conservation condition `\int_0^y x b_n(x, y) \mathrm{d}x = y` for the daughter number
density kernel `b_n(x, y)` on `0 < x < y`, guarded by Lebesgue integrability on `(0, y)`. -/
def IsMassConservingNumberKernel (b_n : ℝ → ℝ → ℝ) : Prop :=
  ∀ y > 0, IntegrableOn (fun x ↦ x * b_n x y) (Ioo 0 y) ∧
    (∫ x in Ioo 0 y, x * b_n x y) = y

theorem isMassConservingNumberKernel_def (b_n : ℝ → ℝ → ℝ) :
    IsMassConservingNumberKernel b_n ↔
      ∀ y > 0, IntegrableOn (fun x ↦ x * b_n x y) (Ioo 0 y) ∧
        (∫ x in Ioo 0 y, x * b_n x y) = y := by
  rfl

@[simp, grind =]
theorem isMassConservingNumberKernel_iff (b_n : ℝ → ℝ → ℝ) :
    IsMassConservingNumberKernel b_n ↔
      ∀ y > 0, IntegrableOn (fun x ↦ x * b_n x y) (Ioo 0 y) ∧
        (∫ x in Ioo 0 y, x * b_n x y) = y := by
  rfl

/-- Mass density `m(x) = x n(x)` associated with a particle number density `n(x)`. -/
def massDensity (n : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * n x

theorem massDensity_def (n : ℝ → ℝ) :
    massDensity n = fun x ↦ x * n x := by
  rfl

@[simp, grind =]
theorem massDensity_apply (n : ℝ → ℝ) (x : ℝ) :
    massDensity n x = x * n x := by
  rfl

/-- Mass-weighted daughter kernel `b_m(x, y) = (x / y) b_n(x, y)`. -/
noncomputable def massWeightedKernel (b_n : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (x / y) * b_n x y

theorem massWeightedKernel_def (b_n : ℝ → ℝ → ℝ) :
    massWeightedKernel b_n = fun x y ↦ (x / y) * b_n x y := by
  rfl

@[simp, grind =]
theorem massWeightedKernel_apply (b_n : ℝ → ℝ → ℝ) (x y : ℝ) :
    massWeightedKernel b_n x y = (x / y) * b_n x y := by
  rfl

/-- Unit normalization `\int_0^y b_m(x, y) \mathrm{d}x = 1` of a mass-weighted daughter kernel
`b_m(x, y)` on `0 < x < y`, guarded by Lebesgue integrability on `(0, y)`. -/
def IsNormalizedMassKernel (b_m : ℝ → ℝ → ℝ) : Prop :=
  ∀ y > 0, IntegrableOn (fun x ↦ b_m x y) (Ioo 0 y) ∧
    (∫ x in Ioo 0 y, b_m x y) = 1

theorem isNormalizedMassKernel_def (b_m : ℝ → ℝ → ℝ) :
    IsNormalizedMassKernel b_m ↔
      ∀ y > 0, IntegrableOn (fun x ↦ b_m x y) (Ioo 0 y) ∧
        (∫ x in Ioo 0 y, b_m x y) = 1 := by
  rfl

@[simp, grind =]
theorem isNormalizedMassKernel_iff (b_m : ℝ → ℝ → ℝ) :
    IsNormalizedMassKernel b_m ↔
      ∀ y > 0, IntegrableOn (fun x ↦ b_m x y) (Ioo 0 y) ∧
        (∫ x in Ioo 0 y, b_m x y) = 1 := by
  rfl

/-- Right-hand side of the mass-density fragmentation population balance equation
`-S(x) m(x) + \int_x^\infty b_m(x, y) S(y) m(y) \mathrm{d}y`. -/
noncomputable def massPbeRhs (S : ℝ → ℝ) (b_m : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  -S x * m x + ∫ y in Ioi x, b_m x y * S y * m y

theorem massPbeRhs_def (S : ℝ → ℝ) (b_m : ℝ → ℝ → ℝ) (m : ℝ → ℝ) :
    massPbeRhs S b_m m = fun x ↦ -S x * m x + ∫ y in Ioi x, b_m x y * S y * m y := by
  rfl

@[simp, grind =]
theorem massPbeRhs_apply (S : ℝ → ℝ) (b_m : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (x : ℝ) :
    massPbeRhs S b_m m x = -S x * m x + ∫ y in Ioi x, b_m x y * S y * m y := by
  rfl

/-- Total mass `M = \int_0^\infty m(x) \mathrm{d}x` of a mass density `m`. -/
noncomputable def totalMass (m : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi 0, m x

theorem totalMass_def (m : ℝ → ℝ) :
    totalMass m = ∫ x in Ioi 0, m x := by
  rfl

@[simp, grind =]
theorem totalMass_apply (m : ℝ → ℝ) :
    totalMass m = ∫ x in Ioi 0, m x := by
  rfl

/-- For `y > 0`, the integral of the mass-weighted daughter kernel `b_m(x, y) = (x / y) b_n(x, y)`
over `x \in (0, y)` equals `(1 / y) \int_0^y x b_n(x, y) \mathrm{d}x`. -/
theorem integral_massWeightedKernel_eq (b_n : ℝ → ℝ → ℝ) (y : ℝ) :
    (∫ x in Ioo 0 y, massWeightedKernel b_n x y) =
      y⁻¹ * ∫ x in Ioo 0 y, x * b_n x y := by
  have hfun : (fun x ↦ massWeightedKernel b_n x y) = fun x ↦ y⁻¹ * (x * b_n x y) := by
    ext x
    simp only [massWeightedKernel_apply, div_eq_inv_mul, mul_assoc]
  rw [hfun, integral_const_mul]

/-- The mass-weighted daughter kernel `b_m(x, y) = (x / y) b_n(x, y)` satisfies
`\int_0^y b_m(x, y) \mathrm{d}x = 1` whenever `b_n` satisfies number-kernel mass conservation
`\int_0^y x b_n(x, y) \mathrm{d}x = y`. -/
theorem isNormalizedMassKernel_massWeightedKernel {b_n : ℝ → ℝ → ℝ}
    (hbn : IsMassConservingNumberKernel b_n) :
    IsNormalizedMassKernel (massWeightedKernel b_n) := by
  intro y hy
  obtain ⟨hint, heq⟩ := hbn y hy
  refine ⟨?_, ?_⟩
  · have hfun : (fun x ↦ massWeightedKernel b_n x y) = fun x ↦ y⁻¹ * (x * b_n x y) := by
      ext x
      simp only [massWeightedKernel_apply, div_eq_inv_mul, mul_assoc]
    rw [hfun]
    exact hint.const_mul y⁻¹
  · rw [integral_massWeightedKernel_eq, heq, inv_mul_cancel₀ hy.ne']

/-- Equivalence between number-kernel mass conservation `\int_0^y x b_n(x, y) \mathrm{d}x = y`
and unit normalization `\int_0^y b_m(x, y) \mathrm{d}x = 1` of `b_m(x, y) = (x / y) b_n(x, y)`. -/
theorem isNormalizedMassKernel_massWeightedKernel_iff (b_n : ℝ → ℝ → ℝ) :
    IsNormalizedMassKernel (massWeightedKernel b_n) ↔ IsMassConservingNumberKernel b_n := by
  refine ⟨fun hbm y hy ↦ ?_, isNormalizedMassKernel_massWeightedKernel⟩
  obtain ⟨hint, heq⟩ := hbm y hy
  refine ⟨?_, ?_⟩
  · have hfun : (fun x ↦ x * b_n x y) = fun x ↦ y * massWeightedKernel b_n x y := by
      ext x
      simp only [massWeightedKernel_apply]
      field_simp [hy.ne']
    rw [hfun]
    exact hint.const_mul y
  · rw [integral_massWeightedKernel_eq] at heq
    exact ((inv_mul_eq_one₀ hy.ne').mp heq).symm

/-- Multiplying the number-density fragmentation PBE right-hand side by `x > 0` yields the
mass-density fragmentation PBE right-hand side for `m(x) = x n(x)` and
`b_m(x, y) = (x / y) b_n(x, y)`. -/
theorem massPbeRhs_massDensity_eq (S : ℝ → ℝ) (b_n : ℝ → ℝ → ℝ) (n : ℝ → ℝ) {x : ℝ}
    (hx : 0 < x) :
    massPbeRhs S (massWeightedKernel b_n) (massDensity n) x =
      x * numberPbeRhs S b_n n x := by
  simp only [massPbeRhs_apply, numberPbeRhs_apply, massDensity_apply, massWeightedKernel_apply]
  have hint_eq :
      (∫ y in Ioi x, x / y * b_n x y * S y * (y * n y)) =
        ∫ y in Ioi x, x * (b_n x y * S y * n y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : y ≠ 0 := (hx.trans hy).ne'
    calc
      x / y * b_n x y * S y * (y * n y)
          = (x / y * y) * (b_n x y * S y * n y) := by ring
      _ = x * (b_n x y * S y * n y) := by rw [div_mul_cancel₀ x hy0]
  rw [hint_eq, integral_const_mul]
  ring

/-- `HasDerivAt` form of the derivation from the number-density PBE to the mass-density PBE:
if `n(x, \cdot)` satisfies the number-density PBE at `(x, t)` with `x > 0`, then
`m(x, \cdot) = x n(x, \cdot)` satisfies the mass-density PBE with
`b_m(x, y) = (x / y) b_n(x, y)`. -/
theorem hasDerivAt_massDensity_eq_massPbeRhs (S : ℝ → ℝ) (b_n : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ)
    {x : ℝ} (hx : 0 < x) (t : ℝ)
    (hn : HasDerivAt (fun s ↦ n x s) (numberPbeRhs S b_n (fun y ↦ n y t) x) t) :
    HasDerivAt (fun s ↦ massDensity (fun y ↦ n y s) x)
      (massPbeRhs S (massWeightedKernel b_n) (massDensity (fun y ↦ n y t)) x) t := by
  simp only [massDensity_apply]
  rw [massPbeRhs_massDensity_eq S b_n (fun y ↦ n y t) hx]
  exact hn.const_mul x

/-- Time-derivative form of the derivation from the number-density PBE to the mass-density PBE:
if `\partial_t n(x, t)` satisfies the number-density PBE at `x > 0`, then
`m(x, t) = x n(x, t)` satisfies the mass-density PBE with `b_m(x, y) = (x / y) b_n(x, y)`. -/
theorem deriv_massDensity_eq_massPbeRhs (S : ℝ → ℝ) (b_n : ℝ → ℝ → ℝ) (n : ℝ → ℝ → ℝ)
    {x : ℝ} (hx : 0 < x) (t : ℝ)
    (hn : deriv (fun s ↦ n x s) t = numberPbeRhs S b_n (fun y ↦ n y t) x) :
    deriv (fun s ↦ massDensity (fun y ↦ n y s) x) t =
      massPbeRhs S (massWeightedKernel b_n) (massDensity (fun y ↦ n y t)) x := by
  simp only [massDensity_apply]
  rw [deriv_const_mul_field x, hn, ← massPbeRhs_massDensity_eq S b_n (fun y ↦ n y t) hx]

private lemma gain_integral_Ioi_eq_Ioi_zero (S : ℝ → ℝ) (b_m : ℝ → ℝ → ℝ) (m : ℝ → ℝ)
    (hbm_supp : ∀ x y, y ≤ x → b_m x y = 0) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    (∫ y in Ioi x, b_m x y * S y * m y) = ∫ y in Ioi 0, b_m x y * S y * m y := by
  symm
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1
  ext y
  by_cases hxy : x < y
  · have hy0 : 0 < y := hx.trans hxy
    rw [indicator_of_mem (mem_Ioi.mpr hy0), indicator_of_mem (mem_Ioi.mpr hxy)]
  · push Not at hxy
    have hy_not : y ∉ Ioi x := not_lt.mpr hxy
    rw [indicator_of_notMem hy_not]
    by_cases hy0 : y ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hy0, hbm_supp x y hxy, zero_mul, zero_mul]
    · rw [indicator_of_notMem hy0]

private lemma integrableOn_massPbeRhs (S : ℝ → ℝ) (b_m : ℝ → ℝ → ℝ) (m : ℝ → ℝ)
    (hbm_supp : ∀ x y, y ≤ x → b_m x y = 0)
    (hloss : IntegrableOn (fun x ↦ S x * m x) (Ioi 0))
    (hgain : Integrable (fun p : ℝ × ℝ ↦ b_m p.1 p.2 * S p.2 * m p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    IntegrableOn (massPbeRhs S b_m m) (Ioi 0) := by
  have h1 : IntegrableOn (fun x ↦ ∫ y in Ioi 0, b_m x y * S y * m y) (Ioi 0) :=
    hgain.integral_prod_left
  have hgain_int : IntegrableOn (fun x ↦ ∫ y in Ioi x, b_m x y * S y * m y) (Ioi 0) :=
    h1.congr_fun (fun x hx ↦ (gain_integral_Ioi_eq_Ioi_zero S b_m m hbm_supp hx).symm)
      measurableSet_Ioi
  have hsub : massPbeRhs S b_m m =
      fun x ↦ -(S x * m x) + ∫ y in Ioi x, b_m x y * S y * m y := by
    ext x
    simp only [massPbeRhs_apply, neg_mul]
  rw [hsub]
  exact hloss.neg.add hgain_int

/-- Exact cancellation of gain and loss integrals in the mass-density fragmentation PBE over
`x \in (0, \infty)` under Tonelli/Fubini integrability and `\int_0^y b_m(x, y) \mathrm{d}x = 1`. -/
theorem integral_massPbeRhs_eq_zero (S : ℝ → ℝ) (b_m : ℝ → ℝ → ℝ) (m : ℝ → ℝ)
    (hbm : IsNormalizedMassKernel b_m)
    (hbm_supp : ∀ x y, y ≤ x → b_m x y = 0)
    (hloss : IntegrableOn (fun x ↦ S x * m x) (Ioi 0))
    (hgain : Integrable (fun p : ℝ × ℝ ↦ b_m p.1 p.2 * S p.2 * m p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    (∫ x in Ioi 0, massPbeRhs S b_m m x) = 0 := by
  have hgain_x : ∀ x ∈ Ioi (0 : ℝ),
      (∫ y in Ioi x, b_m x y * S y * m y) = ∫ y in Ioi 0, b_m x y * S y * m y :=
    fun _ hx ↦ gain_integral_Ioi_eq_Ioi_zero S b_m m hbm_supp hx
  have h1 : IntegrableOn (fun x ↦ ∫ y in Ioi 0, b_m x y * S y * m y) (Ioi 0) :=
    hgain.integral_prod_left
  have hgain_int : IntegrableOn (fun x ↦ ∫ y in Ioi x, b_m x y * S y * m y) (Ioi 0) :=
    h1.congr_fun (fun x hx ↦ (hgain_x x hx).symm) measurableSet_Ioi
  have hloss_neg : IntegrableOn (fun x ↦ -(S x * m x)) (Ioi 0) := hloss.neg
  have hsub : (fun x ↦ massPbeRhs S b_m m x) =
      fun x ↦ -(S x * m x) + ∫ y in Ioi x, b_m x y * S y * m y := by
    ext x
    simp only [massPbeRhs_apply, neg_mul]
  rw [hsub, integral_add hloss_neg hgain_int, integral_neg]
  have hswap :
      (∫ x in Ioi 0, ∫ y in Ioi x, b_m x y * S y * m y) =
        ∫ y in Ioi 0, S y * m y := by
    calc
      (∫ x in Ioi 0, ∫ y in Ioi x, b_m x y * S y * m y)
          = ∫ x in Ioi 0, ∫ y in Ioi 0, b_m x y * S y * m y :=
        setIntegral_congr_fun measurableSet_Ioi hgain_x
      _ = ∫ y in Ioi 0, ∫ x in Ioi 0, b_m x y * S y * m y :=
        integral_integral_swap hgain
      _ = ∫ y in Ioi 0, S y * m y := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        have hcut :
            (∫ x in Ioi 0, b_m x y * S y * m y) = ∫ x in Ioo 0 y, b_m x y * S y * m y := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
          congr 1
          ext x
          by_cases hx0 : 0 < x
          · by_cases hxy : x < y
            · rw [indicator_of_mem (mem_Ioi.mpr hx0),
                indicator_of_mem (mem_Ioo.mpr ⟨hx0, hxy⟩)]
            · push Not at hxy
              have hx_not : x ∉ Ioo 0 y := fun h ↦ not_lt.mpr hxy h.2
              rw [indicator_of_mem (mem_Ioi.mpr hx0), indicator_of_notMem hx_not,
                hbm_supp x y hxy, zero_mul, zero_mul]
          · have hx_not1 : x ∉ Ioi (0 : ℝ) := hx0
            have hx_not2 : x ∉ Ioo 0 y := fun h ↦ hx0 h.1
            rw [indicator_of_notMem hx_not1, indicator_of_notMem hx_not2]
        rw [hcut]
        have hfactor :
            (∫ x in Ioo 0 y, b_m x y * S y * m y) =
              (∫ x in Ioo 0 y, b_m x y) * (S y * m y) := by
          simpa [mul_assoc] using
            (integral_mul_const (μ := volume.restrict (Ioo 0 y)) (S y * m y)
              (fun x ↦ b_m x y))
        rw [hfactor, (hbm y hy).2, one_mul]
  rw [hswap, neg_add_cancel]

/-- Conservation of total mass `\mathrm{d}M / \mathrm{d}t = 0` (`HasDerivAt` form) derived by
differentiation under the integral sign (Leibniz rule) for a solution `m(x, t)` of the
mass-density fragmentation PBE with `\int_0^y b_m(x, y) \mathrm{d}x = 1`. -/
theorem hasDerivAt_totalMass_eq_zero (S : ℝ → ℝ) (b_m : ℝ → ℝ → ℝ) (m : ℝ → ℝ → ℝ)
    (bound : ℝ → ℝ) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hbm : IsNormalizedMassKernel b_m)
    (hbm_supp : ∀ x y, y ≤ x → b_m x y = 0)
    (hm_meas : ∀ s ∈ Metric.ball t ε,
      AEStronglyMeasurable (fun x ↦ m x s) (volume.restrict (Ioi 0)))
    (hm_int : IntegrableOn (fun x ↦ m x t) (Ioi 0))
    (hloss : IntegrableOn (fun x ↦ S x * m x t) (Ioi 0))
    (hgain : Integrable (fun p : ℝ × ℝ ↦ b_m p.1 p.2 * S p.2 * m p.2 t)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))))
    (hbound_int : IntegrableOn bound (Ioi 0))
    (hbound : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball t ε,
      ‖massPbeRhs S b_m (fun y ↦ m y s) x‖ ≤ bound x)
    (hpde : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball t ε,
      HasDerivAt (fun s ↦ m x s) (massPbeRhs S b_m (fun y ↦ m y s) x) s) :
    HasDerivAt (fun s ↦ totalMass (fun x ↦ m x s)) 0 t := by
  have hrhs_meas : AEStronglyMeasurable (massPbeRhs S b_m (fun y ↦ m y t))
      (volume.restrict (Ioi 0)) :=
    (integrableOn_massPbeRhs S b_m (fun y ↦ m y t) hbm_supp hloss hgain).aestronglyMeasurable
  have hleib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x ↦ m x s)
    (F' := fun s x ↦ massPbeRhs S b_m (fun y ↦ m y s) x)
    (Metric.ball_mem_nhds t hε)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t hε) hm_meas)
    hm_int hrhs_meas hbound hbound_int hpde).2
  have hzero := integral_massPbeRhs_eq_zero S b_m (fun y ↦ m y t) hbm hbm_supp hloss hgain
  simpa only [totalMass_apply, hzero] using hleib

/-- Conservation of total mass `\mathrm{d}M / \mathrm{d}t = 0` under the mass-density fragmentation
PBE and daughter mass normalization `\int_0^y b_m(x, y) \mathrm{d}x = 1`. -/
theorem deriv_totalMass_eq_zero (S : ℝ → ℝ) (b_m : ℝ → ℝ → ℝ) (m : ℝ → ℝ → ℝ)
    (bound : ℝ → ℝ) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hbm : IsNormalizedMassKernel b_m)
    (hbm_supp : ∀ x y, y ≤ x → b_m x y = 0)
    (hm_meas : ∀ s ∈ Metric.ball t ε,
      AEStronglyMeasurable (fun x ↦ m x s) (volume.restrict (Ioi 0)))
    (hm_int : IntegrableOn (fun x ↦ m x t) (Ioi 0))
    (hloss : IntegrableOn (fun x ↦ S x * m x t) (Ioi 0))
    (hgain : Integrable (fun p : ℝ × ℝ ↦ b_m p.1 p.2 * S p.2 * m p.2 t)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))))
    (hbound_int : IntegrableOn bound (Ioi 0))
    (hbound : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball t ε,
      ‖massPbeRhs S b_m (fun y ↦ m y s) x‖ ≤ bound x)
    (hpde : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball t ε,
      HasDerivAt (fun s ↦ m x s) (massPbeRhs S b_m (fun y ↦ m y s) x) s) :
    deriv (fun s ↦ totalMass (fun x ↦ m x s)) t = 0 :=
  (hasDerivAt_totalMass_eq_zero S b_m m bound t hε hbm hbm_supp hm_meas hm_int hloss hgain
    hbound_int hbound hpde).deriv

/-! ### Section 4.2: Self-similar (homogeneous) kernel -/

/-- Power-law (homogeneous) selection rate `S(x) = k x^\alpha`. -/
noncomputable def selfSimilarSelection (k α x : ℝ) : ℝ :=
  k * x ^ α

theorem selfSimilarSelection_def (k α : ℝ) :
    selfSimilarSelection k α = fun x ↦ k * x ^ α := by
  rfl

@[simp, grind =]
theorem selfSimilarSelection_apply (k α x : ℝ) :
    selfSimilarSelection k α x = k * x ^ α := by
  rfl

/-- Self-similar mass-weighted daughter kernel `b_m(x, y) = (1 / y) B(x / y)`. -/
noncomputable def selfSimilarMassKernel (B : ℝ → ℝ) (x y : ℝ) : ℝ :=
  y⁻¹ * B (x / y)

theorem selfSimilarMassKernel_def (B : ℝ → ℝ) :
    selfSimilarMassKernel B = fun x y ↦ y⁻¹ * B (x / y) := by
  rfl

@[simp, grind =]
theorem selfSimilarMassKernel_apply (B : ℝ → ℝ) (x y : ℝ) :
    selfSimilarMassKernel B x y = y⁻¹ * B (x / y) := by
  rfl

/-- Unit normalization condition `\int_0^1 B(z) \mathrm{d}z = 1` for the self-similar daughter
profile `B(z)` on `(0, 1)`, guarded by Lebesgue integrability on `(0, 1)`. -/
def IsNormalizedSelfSimilarProfile (B : ℝ → ℝ) : Prop :=
  IntegrableOn B (Ioo 0 1) ∧ (∫ z in Ioo 0 1, B z) = 1

theorem isNormalizedSelfSimilarProfile_def (B : ℝ → ℝ) :
    IsNormalizedSelfSimilarProfile B ↔
      IntegrableOn B (Ioo 0 1) ∧ (∫ z in Ioo 0 1, B z) = 1 := by
  rfl

@[simp, grind =]
theorem isNormalizedSelfSimilarProfile_iff (B : ℝ → ℝ) :
    IsNormalizedSelfSimilarProfile B ↔
      IntegrableOn B (Ioo 0 1) ∧ (∫ z in Ioo 0 1, B z) = 1 := by
  rfl

private lemma image_div_Ioo_eq {y : ℝ} (hy : 0 < y) :
    (fun x : ℝ ↦ x / y) '' Ioo 0 y = Ioo 0 1 := by
  ext z
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx0, hxy⟩, rfl⟩
    exact ⟨div_pos hx0 hy, (div_lt_one hy).mpr hxy⟩
  · rintro ⟨hz0, hz1⟩
    refine ⟨z * y, ⟨mul_pos hz0 hy, ?_⟩, mul_div_cancel_right₀ z hy.ne'⟩
    calc
      z * y < 1 * y := mul_lt_mul_of_pos_right hz1 hy
      _ = y := one_mul y

/-- Change of variables `z = x / y` showing
`\int_0^y (1 / y) B(x / y) \mathrm{d}x = \int_0^1 B(z) \mathrm{d}z` for `y > 0`. -/
theorem integral_selfSimilarMassKernel_eq (B : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ioo 0 y, selfSimilarMassKernel B x y) = ∫ z in Ioo 0 1, B z := by
  have hmono : MonotoneOn (fun x : ℝ ↦ x / y) (Ioo 0 y) := by
    intro a _ b _ hab
    exact div_le_div_of_nonneg_right hab hy.le
  have hderiv : ∀ x ∈ Ioo 0 y, HasDerivWithinAt (fun t : ℝ ↦ t / y) y⁻¹ (Ioo 0 y) x := by
    intro x _
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const y).hasDerivWithinAt
  have himg := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hderiv hmono B
  rw [image_div_Ioo_eq hy] at himg
  simpa [selfSimilarMassKernel_apply, smul_eq_mul] using himg.symm

/-- Integrability of `x \mapsto (1 / y) B(x / y)` on `(0, y)` is equivalent to integrability of `B`
on `(0, 1)` for `y > 0`. -/
theorem integrableOn_selfSimilarMassKernel_iff (B : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x ↦ selfSimilarMassKernel B x y) (Ioo 0 y) ↔
      IntegrableOn B (Ioo 0 1) := by
  have hmono : MonotoneOn (fun x : ℝ ↦ x / y) (Ioo 0 y) := by
    intro a _ b _ hab
    exact div_le_div_of_nonneg_right hab hy.le
  have hderiv : ∀ x ∈ Ioo 0 y, HasDerivWithinAt (fun t : ℝ ↦ t / y) y⁻¹ (Ioo 0 y) x := by
    intro x _
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const y).hasDerivWithinAt
  have himg :=
    integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo hderiv hmono B
  rw [image_div_Ioo_eq hy] at himg
  simpa [selfSimilarMassKernel_apply, smul_eq_mul] using himg.symm

/-- Any normalized self-similar profile `B` (`\int_0^1 B(z) \mathrm{d}z = 1`) induces a normalized
mass-weighted daughter kernel `b_m(x, y) = (1 / y) B(x / y)`
(`\int_0^y b_m(x, y) \mathrm{d}x = 1`). -/
theorem isNormalizedMassKernel_selfSimilarMassKernel {B : ℝ → ℝ}
    (hB : IsNormalizedSelfSimilarProfile B) :
    IsNormalizedMassKernel (selfSimilarMassKernel B) := by
  intro y hy
  exact ⟨(integrableOn_selfSimilarMassKernel_iff B hy).mpr hB.1,
    (integral_selfSimilarMassKernel_eq B hy).trans hB.2⟩

/-! ### Section 4.3: Log-size transform and an exact conservative master equation -/

/-- Log-size coordinate `\xi = \ln(x / x_0)`. -/
noncomputable def logSizeCoord (x₀ x : ℝ) : ℝ :=
  Real.log (x / x₀)

theorem logSizeCoord_def (x₀ : ℝ) :
    logSizeCoord x₀ = fun x ↦ Real.log (x / x₀) := by
  rfl

@[simp, grind =]
theorem logSizeCoord_apply (x₀ x : ℝ) :
    logSizeCoord x₀ x = Real.log (x / x₀) := by
  rfl

/-- Inverse log-size coordinate map `x(\xi) = x_0 \mathrm{e}^\xi`. -/
noncomputable def sizeFromLog (x₀ ξ : ℝ) : ℝ :=
  x₀ * Real.exp ξ

theorem sizeFromLog_def (x₀ : ℝ) :
    sizeFromLog x₀ = fun ξ ↦ x₀ * Real.exp ξ := by
  rfl

@[simp, grind =]
theorem sizeFromLog_apply (x₀ ξ : ℝ) :
    sizeFromLog x₀ ξ = x₀ * Real.exp ξ := by
  rfl

/-- Strict positivity `x_0 \mathrm{e}^\xi > 0` for `x_0 > 0`. -/
theorem sizeFromLog_pos {x₀ : ℝ} (hx₀ : 0 < x₀) (ξ : ℝ) :
    0 < sizeFromLog x₀ ξ :=
  mul_pos hx₀ (Real.exp_pos ξ)

/-- Left inverse identity `\ln((x_0 \mathrm{e}^\xi) / x_0) = \xi` for `x_0 > 0`. -/
theorem logSizeCoord_sizeFromLog {x₀ : ℝ} (hx₀ : 0 < x₀) (ξ : ℝ) :
    logSizeCoord x₀ (sizeFromLog x₀ ξ) = ξ := by
  simp only [logSizeCoord_apply, sizeFromLog_apply]
  rw [mul_div_cancel_left₀ _ hx₀.ne', Real.log_exp]

/-- Right inverse identity `x_0 \mathrm{e}^{\ln(x / x_0)} = x` for `x_0 > 0` and `x > 0`. -/
theorem sizeFromLog_logSizeCoord {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) :
    sizeFromLog x₀ (logSizeCoord x₀ x) = x := by
  simp only [sizeFromLog_apply, logSizeCoord_apply]
  rw [Real.exp_log (div_pos hx hx₀), mul_div_cancel₀ x hx₀.ne']

/-- Jacobian relation `\mathrm{d}x / \mathrm{d}\xi = x(\xi)` for `x(\xi) = x_0 \mathrm{e}^\xi`. -/
theorem hasDerivAt_sizeFromLog (x₀ ξ : ℝ) :
    HasDerivAt (sizeFromLog x₀) (sizeFromLog x₀ ξ) ξ := by
  change HasDerivAt (fun y ↦ x₀ * Real.exp y) (x₀ * Real.exp ξ) ξ
  exact (Real.hasDerivAt_exp ξ).const_mul x₀

/-- Normalized mass-fraction density in log-size space
`p(\xi) = (m(x_0 \mathrm{e}^\xi) / M) x_0 \mathrm{e}^\xi`. -/
noncomputable def logMassFractionDensity (x₀ M : ℝ) (m : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (m (sizeFromLog x₀ ξ) / M) * sizeFromLog x₀ ξ

theorem logMassFractionDensity_def (x₀ M : ℝ) (m : ℝ → ℝ) :
    logMassFractionDensity x₀ M m =
      fun ξ ↦ (m (sizeFromLog x₀ ξ) / M) * sizeFromLog x₀ ξ := by
  rfl

@[simp, grind =]
theorem logMassFractionDensity_apply (x₀ M : ℝ) (m : ℝ → ℝ) (ξ : ℝ) :
    logMassFractionDensity x₀ M m ξ =
      (m (sizeFromLog x₀ ξ) / M) * sizeFromLog x₀ ξ := by
  rfl

private lemma image_sizeFromLog_univ {x₀ : ℝ} (hx₀ : 0 < x₀) :
    sizeFromLog x₀ '' univ = Ioi 0 := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_Ioi]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact sizeFromLog_pos hx₀ ξ
  · intro hx
    exact ⟨logSizeCoord x₀ x, sizeFromLog_logSizeCoord hx₀ hx⟩

/-- Change of variables `x = x_0 \mathrm{e}^\xi` relating the log-space integral of
`p(\xi) = (m(x) / M) x` over `\mathbb{R}` to `(\int_0^\infty m(x) \mathrm{d}x) / M`. -/
theorem integral_logMassFractionDensity_eq {x₀ : ℝ} (hx₀ : 0 < x₀) (M : ℝ) (m : ℝ → ℝ) :
    (∫ ξ : ℝ, logMassFractionDensity x₀ M m ξ) = totalMass m / M := by
  have hmono : MonotoneOn (sizeFromLog x₀) univ := by
    intro a _ b _ hab
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hx₀.le
  have hderiv : ∀ ξ ∈ (univ : Set ℝ),
      HasDerivWithinAt (sizeFromLog x₀) (sizeFromLog x₀ ξ) univ ξ :=
    fun ξ _ ↦ (hasDerivAt_sizeFromLog x₀ ξ).hasDerivWithinAt
  have himg :=
    integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ hderiv hmono
      (fun x ↦ m x / M)
  rw [image_sizeFromLog_univ hx₀] at himg
  rw [← Measure.restrict_univ (μ := volume)]
  have hcongr :
      (∫ ξ in univ, logMassFractionDensity x₀ M m ξ) =
        ∫ ξ in univ, sizeFromLog x₀ ξ • (m (sizeFromLog x₀ ξ) / M) := by
    refine setIntegral_congr_fun MeasurableSet.univ fun ξ _ ↦ ?_
    simp only [logMassFractionDensity_apply, smul_eq_mul, mul_comm]
  rw [hcongr, ← himg, totalMass_apply, integral_div]

/-- Unit normalization `\int_{-\infty}^\infty p(\xi) \mathrm{d}\xi = 1` of the log-size
mass-fraction density `p(\xi) = (m(x_0 \mathrm{e}^\xi) / M) x_0 \mathrm{e}^\xi` when
`M = \int_0^\infty m(x) \mathrm{d}x \ne 0`. -/
theorem integral_logMassFractionDensity_eq_one {x₀ M : ℝ} (hx₀ : 0 < x₀) (m : ℝ → ℝ)
    (hM : M = totalMass m) (hM_ne : M ≠ 0) :
    (∫ ξ : ℝ, logMassFractionDensity x₀ M m ξ) = 1 := by
  rw [integral_logMassFractionDensity_eq hx₀, ← hM, div_self hM_ne]

/-- Jump rate in log-size space `\lambda(\xi) = S(x_0 \mathrm{e}^\xi)`. -/
noncomputable def logJumpRate (x₀ : ℝ) (S : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  S (sizeFromLog x₀ ξ)

theorem logJumpRate_def (x₀ : ℝ) (S : ℝ → ℝ) :
    logJumpRate x₀ S = fun ξ ↦ S (sizeFromLog x₀ ξ) := by
  rfl

@[simp, grind =]
theorem logJumpRate_apply (x₀ : ℝ) (S : ℝ → ℝ) (ξ : ℝ) :
    logJumpRate x₀ S ξ = S (sizeFromLog x₀ ξ) := by
  rfl

/-- Explicit power-law log-size jump rate `\lambda(\xi) = k x_0^\alpha \mathrm{e}^{\alpha \xi}`
for a self-similar selection rate `S(x) = k x^\alpha`. -/
noncomputable def selfSimilarLogJumpRate (k x₀ α ξ : ℝ) : ℝ :=
  k * x₀ ^ α * Real.exp (α * ξ)

theorem selfSimilarLogJumpRate_def (k x₀ α : ℝ) :
    selfSimilarLogJumpRate k x₀ α = fun ξ ↦ k * x₀ ^ α * Real.exp (α * ξ) := by
  rfl

@[simp, grind =]
theorem selfSimilarLogJumpRate_apply (k x₀ α ξ : ℝ) :
    selfSimilarLogJumpRate k x₀ α ξ = k * x₀ ^ α * Real.exp (α * ξ) := by
  rfl

/-- Identity `\lambda(\xi) = S(x_0 \mathrm{e}^\xi) = k x_0^\alpha \mathrm{e}^{\alpha \xi}` for the
self-similar selection rate `S(x) = k x^\alpha` (`x_0 > 0`). -/
theorem logJumpRate_selfSimilarSelection_eq (k : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (α ξ : ℝ) :
    logJumpRate x₀ (selfSimilarSelection k α) ξ = selfSimilarLogJumpRate k x₀ α ξ := by
  simp only [logJumpRate_apply, selfSimilarSelection_apply, sizeFromLog_apply,
    selfSimilarLogJumpRate_apply]
  rw [Real.mul_rpow hx₀.le (Real.exp_pos ξ).le, ← Real.exp_mul, mul_comm ξ α, mul_assoc]

/-- Jump-length kernel in log-size space `K(u) = \mathrm{e}^{-u} B(\mathrm{e}^{-u})`. -/
noncomputable def logJumpKernel (B : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-u) * B (Real.exp (-u))

theorem logJumpKernel_def (B : ℝ → ℝ) :
    logJumpKernel B = fun u ↦ Real.exp (-u) * B (Real.exp (-u)) := by
  rfl

@[simp, grind =]
theorem logJumpKernel_apply (B : ℝ → ℝ) (u : ℝ) :
    logJumpKernel B u = Real.exp (-u) * B (Real.exp (-u)) := by
  rfl

private lemma image_exp_neg_Ioi_zero :
    (fun u : ℝ ↦ Real.exp (-u)) '' Ioi 0 = Ioo 0 1 := by
  ext z
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Real.exp_pos (-u), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
  · rintro ⟨hz0, hz1⟩
    refine ⟨-Real.log z, neg_pos.mpr (Real.log_neg hz0 hz1), ?_⟩
    rw [neg_neg, Real.exp_log hz0]

private lemma hasDerivWithinAt_exp_neg (s : Set ℝ) (u : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) s u := by
  have h : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
    (hasDerivAt_neg u).exp
  rw [mul_neg_one] at h
  exact h.hasDerivWithinAt

/-- Change of variables `z = \mathrm{e}^{-u}` showing
`\int_0^\infty \mathrm{e}^{-u} B(\mathrm{e}^{-u}) \mathrm{d}u = \int_0^1 B(z) \mathrm{d}z`. -/
theorem integral_logJumpKernel_eq (B : ℝ → ℝ) :
    (∫ u in Ioi 0, logJumpKernel B u) = ∫ z in Ioo 0 1, B z := by
  have hanti : AntitoneOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) := by
    intro a _ b _ hab
    exact Real.exp_le_exp.mpr (neg_le_neg hab)
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) (Ioi 0) u :=
    fun u _ ↦ hasDerivWithinAt_exp_neg (Ioi 0) u
  have himg :=
    integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi hderiv hanti B
  rw [image_exp_neg_Ioi_zero] at himg
  simpa [logJumpKernel_apply, smul_eq_mul] using himg.symm

/-- Integrability of `K(u) = \mathrm{e}^{-u} B(\mathrm{e}^{-u})` on `(0, \infty)` is equivalent to
integrability of `B(z)` on `(0, 1)`. -/
theorem integrableOn_logJumpKernel_iff (B : ℝ → ℝ) :
    IntegrableOn (logJumpKernel B) (Ioi 0) ↔ IntegrableOn B (Ioo 0 1) := by
  have hanti : AntitoneOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) := by
    intro a _ b _ hab
    exact Real.exp_le_exp.mpr (neg_le_neg hab)
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) (Ioi 0) u :=
    fun u _ ↦ hasDerivWithinAt_exp_neg (Ioi 0) u
  have himg :=
    integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn measurableSet_Ioi hderiv hanti B
  rw [image_exp_neg_Ioi_zero] at himg
  rw [logJumpKernel_def]
  simpa [smul_eq_mul] using himg.symm

/-- Unit normalization `\int_0^\infty K(u) \mathrm{d}u = 1` of the log-size jump kernel
`K(u) = \mathrm{e}^{-u} B(\mathrm{e}^{-u})` when `\int_0^1 B(z) \mathrm{d}z = 1`. -/
theorem integral_logJumpKernel_eq_one {B : ℝ → ℝ} (hB : IsNormalizedSelfSimilarProfile B) :
    (∫ u in Ioi 0, logJumpKernel B u) = 1 :=
  (integral_logJumpKernel_eq B).trans hB.2

/-- Right-hand side of the conservative log-size jump master equation
`-\lambda(\xi) p(\xi) + \int_0^\infty \lambda(\xi + u) K(u) p(\xi + u) \mathrm{d}u`. -/
noncomputable def logMasterRhs (lam K p : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -lam ξ * p ξ + ∫ u in Ioi 0, lam (ξ + u) * K u * p (ξ + u)

theorem logMasterRhs_def (lam K p : ℝ → ℝ) :
    logMasterRhs lam K p =
      fun ξ ↦ -lam ξ * p ξ + ∫ u in Ioi 0, lam (ξ + u) * K u * p (ξ + u) := by
  rfl

@[simp, grind =]
theorem logMasterRhs_apply (lam K p : ℝ → ℝ) (ξ : ℝ) :
    logMasterRhs lam K p ξ =
      -lam ξ * p ξ + ∫ u in Ioi 0, lam (ξ + u) * K u * p (ξ + u) := by
  rfl

private lemma image_sizeFromLog_add_Ioi {x₀ : ℝ} (hx₀ : 0 < x₀) (ξ : ℝ) :
    (fun u : ℝ ↦ sizeFromLog x₀ (ξ + u)) '' Ioi 0 = Ioi (sizeFromLog x₀ ξ) := by
  ext y
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [sizeFromLog_apply]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (lt_add_of_pos_right ξ hu)) hx₀
  · intro hy
    have hy0 : 0 < y := (sizeFromLog_pos hx₀ ξ).trans hy
    refine ⟨logSizeCoord x₀ y - ξ, ?_, ?_⟩
    · rw [sub_pos, ← logSizeCoord_sizeFromLog hx₀ ξ]
      simp only [logSizeCoord_apply]
      exact Real.log_lt_log (div_pos (sizeFromLog_pos hx₀ ξ) hx₀)
        ((div_lt_div_iff_of_pos_right hx₀).mpr hy)
    · rw [add_sub_cancel, sizeFromLog_logSizeCoord hx₀ hy0]

private lemma hasDerivWithinAt_sizeFromLog_add (x₀ ξ : ℝ) (s : Set ℝ) (u : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ sizeFromLog x₀ (ξ + t)) (sizeFromLog x₀ (ξ + u)) s u := by
  change HasDerivWithinAt (fun t : ℝ ↦ x₀ * Real.exp (ξ + t)) (x₀ * Real.exp (ξ + u)) s u
  have h1 : HasDerivAt (fun t : ℝ ↦ ξ + t) 1 u := (hasDerivAt_id u).const_add ξ
  have h2 : HasDerivAt (fun t : ℝ ↦ x₀ * Real.exp (ξ + t)) (x₀ * (Real.exp (ξ + u) * 1)) u :=
    h1.exp.const_mul x₀
  rw [mul_one] at h2
  exact h2.hasDerivWithinAt

/-- Exact change of variables transforming the mass-density PBE right-hand side with self-similar
kernel `b_m(x, y) = (1 / y) B(x / y)` at `x = x_0 \mathrm{e}^\xi` into the conservative log-size
jump master equation right-hand side for `p(\xi) = (m(x) / M) x`. -/
theorem logMasterRhs_eq_transformed_massPbeRhs {x₀ : ℝ} (hx₀ : 0 < x₀) (M : ℝ)
    (S B m : ℝ → ℝ) (ξ : ℝ) :
    (massPbeRhs S (selfSimilarMassKernel B) m (sizeFromLog x₀ ξ) / M) * sizeFromLog x₀ ξ =
      logMasterRhs (logJumpRate x₀ S) (logJumpKernel B) (logMassFractionDensity x₀ M m) ξ := by
  simp only [massPbeRhs_apply, logMasterRhs_apply, logJumpRate_apply,
    logMassFractionDensity_apply, logJumpKernel_apply]
  have hmono : MonotoneOn (fun u : ℝ ↦ sizeFromLog x₀ (ξ + u)) (Ioi 0) := by
    intro a _ b _ hab
    simp only [sizeFromLog_apply]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add_right hab ξ)) hx₀.le
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ sizeFromLog x₀ (ξ + t))
        (sizeFromLog x₀ (ξ + u)) (Ioi 0) u :=
    fun u _ ↦ hasDerivWithinAt_sizeFromLog_add x₀ ξ (Ioi 0) u
  have himg :=
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hderiv hmono
      (fun y ↦ selfSimilarMassKernel B (sizeFromLog x₀ ξ) y * S y * m y)
  rw [image_sizeFromLog_add_Ioi hx₀ ξ] at himg
  rw [himg, add_div, add_mul, ← integral_div, ← integral_mul_const]
  congr 1
  · ring
  · refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [selfSimilarMassKernel_apply, smul_eq_mul, sizeFromLog_apply]
    have hrat :
        x₀ * Real.exp ξ / (x₀ * Real.exp (ξ + u)) = Real.exp (-u) := by
      rw [mul_div_mul_left _ _ hx₀.ne', ← Real.exp_sub]
      congr 1
      ring
    have hexp : Real.exp (ξ + u) = Real.exp ξ * Real.exp u := Real.exp_add ξ u
    have hy_ne : x₀ * Real.exp (ξ + u) ≠ 0 := (sizeFromLog_pos hx₀ (ξ + u)).ne'
    rw [hrat]
    calc
      (x₀ * Real.exp (ξ + u) *
            ((x₀ * Real.exp (ξ + u))⁻¹ * B (Real.exp (-u)) *
              S (x₀ * Real.exp (ξ + u)) * m (x₀ * Real.exp (ξ + u))) /
          M) *
          (x₀ * Real.exp ξ)
          = ((x₀ * Real.exp (ξ + u) * (x₀ * Real.exp (ξ + u))⁻¹) *
              (B (Real.exp (-u)) * S (x₀ * Real.exp (ξ + u)) *
                (m (x₀ * Real.exp (ξ + u)) / M))) *
              (x₀ * Real.exp ξ) := by ring
      _ = B (Real.exp (-u)) * S (x₀ * Real.exp (ξ + u)) *
            (m (x₀ * Real.exp (ξ + u)) / M) * (x₀ * Real.exp ξ) := by
        rw [mul_inv_cancel₀ hy_ne, one_mul]
      _ = S (x₀ * Real.exp (ξ + u)) * (Real.exp (-u) * B (Real.exp (-u))) *
            (m (x₀ * Real.exp (ξ + u)) / M * (x₀ * Real.exp (ξ + u))) := by
        rw [hexp, Real.exp_neg]
        have heu : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
        field_simp [heu]

/-- `HasDerivAt` form of the transformation to the log-size master equation: if `m(x, \cdot)`
satisfies the mass-density fragmentation PBE `\eqref{eq:PBE-mass}` with self-similar kernel
`b_m(x, y) = (1 / y) B(x / y)` and constant total mass `M`, then
`p(\xi, \cdot) = (m(x_0 \mathrm{e}^\xi, \cdot) / M) x_0 \mathrm{e}^\xi` satisfies
`\eqref{eq:master}`. -/
theorem hasDerivAt_logMassFractionDensity_eq_logMasterRhs {x₀ : ℝ} (hx₀ : 0 < x₀) (M : ℝ)
    (S B : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (ξ t : ℝ)
    (hm : HasDerivAt (fun s ↦ m (sizeFromLog x₀ ξ) s)
      (massPbeRhs S (selfSimilarMassKernel B) (fun y ↦ m y t) (sizeFromLog x₀ ξ)) t) :
    HasDerivAt (fun s ↦ logMassFractionDensity x₀ M (fun y ↦ m y s) ξ)
      (logMasterRhs (logJumpRate x₀ S) (logJumpKernel B)
        (logMassFractionDensity x₀ M (fun y ↦ m y t)) ξ) t := by
  have hfun :
      (fun s ↦ logMassFractionDensity x₀ M (fun y ↦ m y s) ξ) =
        fun s ↦ (sizeFromLog x₀ ξ / M) * m (sizeFromLog x₀ ξ) s := by
    ext s
    simp only [logMassFractionDensity_apply]
    ring
  rw [hfun, ← logMasterRhs_eq_transformed_massPbeRhs hx₀ M S B (fun y ↦ m y t) ξ]
  have hval :
      (massPbeRhs S (selfSimilarMassKernel B) (fun y ↦ m y t) (sizeFromLog x₀ ξ) / M) *
          sizeFromLog x₀ ξ =
        (sizeFromLog x₀ ξ / M) *
          massPbeRhs S (selfSimilarMassKernel B) (fun y ↦ m y t) (sizeFromLog x₀ ξ) := by
    ring
  rw [hval]
  exact hm.const_mul (sizeFromLog x₀ ξ / M)

/-- If `m(x, t)` satisfies the mass-density fragmentation PBE `\eqref{eq:PBE-mass}` with
self-similar kernel `b_m(x, y) = (1 / y) B(x / y)` and constant total mass `M`, then the
log-size mass-fraction density `p(\xi, t) = (m(x_0 \mathrm{e}^\xi, t) / M) x_0 \mathrm{e}^\xi`
satisfies the exact log-size master equation `\eqref{eq:master}`. -/
theorem deriv_logMassFractionDensity_eq_logMasterRhs {x₀ : ℝ} (hx₀ : 0 < x₀) (M : ℝ)
    (S B : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (ξ t : ℝ)
    (hm : deriv (fun s ↦ m (sizeFromLog x₀ ξ) s) t =
      massPbeRhs S (selfSimilarMassKernel B) (fun y ↦ m y t) (sizeFromLog x₀ ξ)) :
    deriv (fun s ↦ logMassFractionDensity x₀ M (fun y ↦ m y s) ξ) t =
      logMasterRhs (logJumpRate x₀ S) (logJumpKernel B)
        (logMassFractionDensity x₀ M (fun y ↦ m y t)) ξ := by
  have hfun :
      (fun s ↦ logMassFractionDensity x₀ M (fun y ↦ m y s) ξ) =
        fun s ↦ (sizeFromLog x₀ ξ / M) * m (sizeFromLog x₀ ξ) s := by
    ext s
    simp only [logMassFractionDensity_apply]
    ring
  rw [hfun, deriv_const_mul_field (sizeFromLog x₀ ξ / M), hm,
    ← logMasterRhs_eq_transformed_massPbeRhs hx₀ M S B (fun y ↦ m y t) ξ]
  ring

/-- Exact conservation `\int_{-\infty}^\infty \partial_t p(\xi, t) \mathrm{d}\xi = 0` of the
log-size master equation generator under `\int_0^\infty K(u) \mathrm{d}u = 1` and Fubini
integrability. -/
theorem integral_logMasterRhs_eq_zero (lam K p : ℝ → ℝ)
    (hK_norm : (∫ u in Ioi 0, K u) = 1)
    (hloss : Integrable (fun ξ ↦ lam ξ * p ξ))
    (hgain : Integrable (fun q : ℝ × ℝ ↦ lam (q.1 + q.2) * K q.2 * p (q.1 + q.2))
      (volume.prod (volume.restrict (Ioi 0)))) :
    (∫ ξ : ℝ, logMasterRhs lam K p ξ) = 0 := by
  have hgain_int : Integrable (fun ξ ↦ ∫ u in Ioi 0, lam (ξ + u) * K u * p (ξ + u)) :=
    hgain.integral_prod_left
  have hloss_neg : Integrable (fun ξ ↦ -(lam ξ * p ξ)) := hloss.neg
  have hsub : (fun ξ ↦ logMasterRhs lam K p ξ) =
      fun ξ ↦ -(lam ξ * p ξ) + ∫ u in Ioi 0, lam (ξ + u) * K u * p (ξ + u) := by
    ext ξ
    simp only [logMasterRhs_apply, neg_mul]
  rw [hsub, integral_add hloss_neg hgain_int, integral_neg]
  have hswap :
      (∫ ξ : ℝ, ∫ u in Ioi 0, lam (ξ + u) * K u * p (ξ + u)) =
        ∫ ξ : ℝ, lam ξ * p ξ := by
    calc
      (∫ ξ : ℝ, ∫ u in Ioi 0, lam (ξ + u) * K u * p (ξ + u))
          = ∫ u in Ioi 0, ∫ ξ : ℝ, lam (ξ + u) * K u * p (ξ + u) :=
        integral_integral_swap hgain
      _ = ∫ u in Ioi 0, K u * ∫ ξ : ℝ, lam ξ * p ξ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        have hfactor :
            (∫ ξ : ℝ, lam (ξ + u) * K u * p (ξ + u)) =
              K u * ∫ ξ : ℝ, lam (ξ + u) * p (ξ + u) := by
          have h1 : (fun ξ ↦ lam (ξ + u) * K u * p (ξ + u)) =
              fun ξ ↦ K u * (lam (ξ + u) * p (ξ + u)) := by
            ext ξ
            ring
          rw [h1, integral_const_mul]
        rw [hfactor, integral_add_right_eq_self (fun ξ ↦ lam ξ * p ξ) u]
      _ = (∫ u in Ioi 0, K u) * ∫ ξ : ℝ, lam ξ * p ξ := by
        rw [integral_mul_const]
      _ = ∫ ξ : ℝ, lam ξ * p ξ := by
        rw [hK_norm, one_mul]
  rw [hswap, neg_add_cancel]

/-- Exact time-derivative conservation
`\frac{\mathrm{d}}{\mathrm{d}t}\int_{-\infty}^\infty p(\xi, t)\,\mathrm{d}\xi = 0` (`HasDerivAt`
form) for a solution of the log-size jump master equation `\eqref{eq:master}` via differentiation
under the integral sign. -/
theorem hasDerivAt_integral_logMaster_eq_zero (lam K : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (bound : ℝ → ℝ) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hK_norm : (∫ u in Ioi 0, K u) = 1)
    (hp_meas : ∀ s ∈ Metric.ball t ε, AEStronglyMeasurable (fun ξ ↦ p ξ s) volume)
    (hp_int : Integrable (fun ξ ↦ p ξ t))
    (hloss : Integrable (fun ξ ↦ lam ξ * p ξ t))
    (hgain : Integrable (fun q : ℝ × ℝ ↦ lam (q.1 + q.2) * K q.2 * p (q.1 + q.2) t)
      (volume.prod (volume.restrict (Ioi 0))))
    (hbound_int : Integrable bound)
    (hbound : ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball t ε,
      ‖logMasterRhs lam K (fun η ↦ p η s) ξ‖ ≤ bound ξ)
    (hpde : ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball t ε,
      HasDerivAt (fun s ↦ p ξ s) (logMasterRhs lam K (fun η ↦ p η s) ξ) s) :
    HasDerivAt (fun s ↦ ∫ ξ : ℝ, p ξ s) 0 t := by
  have hrhs_int : Integrable (logMasterRhs lam K (fun η ↦ p η t)) := by
    have hsub : logMasterRhs lam K (fun η ↦ p η t) =
        fun ξ ↦ -(lam ξ * p ξ t) + ∫ u in Ioi 0, lam (ξ + u) * K u * p (ξ + u) t := by
      ext ξ
      simp only [logMasterRhs_apply, neg_mul]
    rw [hsub]
    exact hloss.neg.add hgain.integral_prod_left
  have hleib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s ξ ↦ p ξ s)
    (F' := fun s ξ ↦ logMasterRhs lam K (fun η ↦ p η s) ξ)
    (Metric.ball_mem_nhds t hε)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t hε) hp_meas)
    hp_int hrhs_int.aestronglyMeasurable hbound hbound_int hpde).2
  have hzero := integral_logMasterRhs_eq_zero lam K (fun η ↦ p η t) hK_norm hloss hgain
  simpa only [hzero] using hleib

/-- Exact time-derivative conservation
`\frac{\mathrm{d}}{\mathrm{d}t}\int_{-\infty}^\infty p(\xi, t)\,\mathrm{d}\xi = 0` for a
solution of the log-size jump master equation `\eqref{eq:master}`. -/
theorem deriv_integral_logMaster_eq_zero (lam K : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (bound : ℝ → ℝ) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hK_norm : (∫ u in Ioi 0, K u) = 1)
    (hp_meas : ∀ s ∈ Metric.ball t ε, AEStronglyMeasurable (fun ξ ↦ p ξ s) volume)
    (hp_int : Integrable (fun ξ ↦ p ξ t))
    (hloss : Integrable (fun ξ ↦ lam ξ * p ξ t))
    (hgain : Integrable (fun q : ℝ × ℝ ↦ lam (q.1 + q.2) * K q.2 * p (q.1 + q.2) t)
      (volume.prod (volume.restrict (Ioi 0))))
    (hbound_int : Integrable bound)
    (hbound : ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball t ε,
      ‖logMasterRhs lam K (fun η ↦ p η s) ξ‖ ≤ bound ξ)
    (hpde : ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball t ε,
      HasDerivAt (fun s ↦ p ξ s) (logMasterRhs lam K (fun η ↦ p η s) ξ) s) :
    deriv (fun s ↦ ∫ ξ : ℝ, p ξ s) t = 0 :=
  (hasDerivAt_integral_logMaster_eq_zero lam K p bound t hε hK_norm hp_meas hp_int hloss hgain
    hbound_int hbound hpde).deriv

end Papers.arxiv_2601_06638
