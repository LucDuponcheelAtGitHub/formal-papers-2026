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

public import Papers.arxiv_2607_08343.PowerLawReconstruction
public import Papers.arxiv_2607_08343.ShiftedEuler
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exponential Kantowski--Sachs Field Equations, Disproofs, and de Sitter Limits

This module formalizes Section 5 (Eqs. (68), (71)–(72), (75), (77), and Table 3,
`chaplygin_polytropic_KS_FTvarxiv.tex:922-938`) and Section 6 (Eqs. (79)–(81)) of
`arXiv:2607.08343v2`. It establishes:
1. Late-volume exponential Chaplygin asymptotics (`isLittleO_expChaplyginDensityX_sub_late`).
2. Exact evaluations of all three Kantowski--Sachs `F(T)` field equations (`RHS₁₆`, `RHS₁₇`,
   `RHS₁₈`) and their pressure difference and reduced shifted-Euler identity on the exponential
   ansatz `A₂(t) = b₀ e^{bt}`, `A₃(t) = c₀ e^{ct}`.
3. Universal disproofs showing that Eq. (68) (`chaplygin_polytropic_KS_FTvarxiv.tex:854-857`)
   fails in both `shiftedEulerOpX` and `shiftedEulerOpT` even for arbitrary parameter-dependent
   coefficients `Γ₁, Γ₀ : ℝ → ℝ → ℝ → ℝ → ℝ`, and that any finite shifted power-sum Lagrangian
   solving pressure isotropy `RHS₁₇ = RHS₁₈` (including all Table 3 forms Eqs. (71)--(72), (75),
   (77)) collapses to constant `F` (`F_T = F_{TT} = 0`, constant `ksDensityFieldRHS`).
4. Section 6 expanding de Sitter (`c > 0`, `T → T₀`) and contracting interior-like (`c < 0`,
   `A₃ → 0`, `X → ∞`) limits for scale factors, torsion, densities, and all three field equations,
   together with the anisotropic de Sitter obstruction (`c > 0, b ≠ c, F_T(T₀) ≠ 0`) and the
   repaired non-vacuum teleparallel de Sitter condition (`F(T₀) - 2 T₀ F_T(T₀) = -2 κ ρ_∞`).

## Main declarations

* `Papers.arxiv_2607_08343.isLittleO_expChaplyginDensityX_sub_late`: Late-volume asymptotic
  remainder `ρ_Ch(X) - ρ_Ch,late(X) = o(X^{(1+α)(b+2c)/(2c)})` as `X → 0⁺`.
* `Papers.arxiv_2607_08343.deriv_ksTorsionScalar_expScale`,
  `Papers.arxiv_2607_08343.ksRadialPressureFieldRHS_expScale`,
  `Papers.arxiv_2607_08343.ksAngularPressureFieldRHS_expScale`,
  `Papers.arxiv_2607_08343.ksRadialPressureFieldRHS_sub_ksAngularPressureFieldRHS_expScale`,
  `Papers.arxiv_2607_08343.shiftedEulerOpX_exp_reduced_eq`: Exact exponential KS field equation
  evaluations and reduced shifted Cauchy--Euler relation.
* `Papers.arxiv_2607_08343.erratum_exp_euler_eq_no_go`,
  `Papers.arxiv_2607_08343.exp_isotropy_lrs_forces_deriv_eq_zero`,
  `Papers.arxiv_2607_08343.exp_isotropy_forces_deriv_eq_exp`,
  `Papers.arxiv_2607_08343.erratum_exp_table3_no_go`: Universal disproofs of
  Eq. (68) and finite power-sum Table 3 solutions (Eqs. (71), (72), (75), (77)).
* `Papers.arxiv_2607_08343.tendsto_expShiftedXOfTime_atTop_of_pos`,
  `Papers.arxiv_2607_08343.tendsto_ksTorsionScalar_expScale_atTop_of_pos`,
  `Papers.arxiv_2607_08343.tendsto_expScale_atTop_of_neg`,
  `Papers.arxiv_2607_08343.tendsto_expShiftedXOfTime_atTop_of_neg`,
  `Papers.arxiv_2607_08343.tendsto_ksTorsionScalar_expScale_atTop_of_neg`,
  `Papers.arxiv_2607_08343.tendsto_ksVolume_expScale_atTop`,
  `Papers.arxiv_2607_08343.tendsto_chaplyginDensityV_expScale_atTop`,
  `Papers.arxiv_2607_08343.tendsto_ksDensityFieldRHS_expScale_atTop`,
  `Papers.arxiv_2607_08343.tendsto_ksRadialPressureFieldRHS_expScale_atTop`,
  `Papers.arxiv_2607_08343.tendsto_ksAngularPressureFieldRHS_expScale_atTop`,
  `Papers.arxiv_2607_08343.erratum_exp_anisotropic_deSitter_obstruction`: Section 6 asymptotic
  limits and anisotropic de Sitter obstruction.
* `Papers.arxiv_2607_08343.deSitterLagrangianComb`,
  `Papers.arxiv_2607_08343.ksDensityFieldRHS_expScale`,
  `Papers.arxiv_2607_08343.deSitter_existence_repaired_iff`,
  `Papers.arxiv_2607_08343.deSitter_existence_vacuum_iff`,
  `Papers.arxiv_2607_08343.erratum_tdScondition_sign_counterexample`: Reduced teleparallel de
  Sitter existence condition and smooth viable sign counterexample.

## Source correspondence

* Section 5 (Eqs. (68), (71)--(72), (75), (77) & Table 3,
  `chaplygin_polytropic_KS_FTvarxiv.tex:922-938`):
  - Late-volume remainder: `isLittleO_expChaplyginDensityX_sub_late`.
  - Exact exponential KS field equations: `deriv_ksTorsionScalar_expScale`,
    `ksDensityFieldRHS_expScale`, `ksRadialPressureFieldRHS_expScale`,
    `ksAngularPressureFieldRHS_expScale`,
    `ksRadialPressureFieldRHS_sub_ksAngularPressureFieldRHS_expScale`,
    `shiftedEulerOpX_exp_reduced_eq`.
  - Universal refutations of Eq. (68) and Eqs. (71)--(72), (75), (77) / Table 3:
    `erratum_exp_euler_eq_no_go`, `exp_isotropy_lrs_forces_deriv_eq_zero`,
    `exp_isotropy_forces_deriv_eq_exp`, `erratum_exp_table3_no_go` (the broken Table 3 two-mode
    `F(T)` expressions depend on refuted Eq. (68) and are omitted).
* Section 6 (Eqs. (79)--(81)):
  - Expanding de Sitter & contracting interior-like asymptotics:
    `tendsto_expShiftedXOfTime_atTop_of_pos`, `tendsto_ksTorsionScalar_expScale_atTop_of_pos`,
    `tendsto_expScale_atTop_of_neg`, `tendsto_expShiftedXOfTime_atTop_of_neg`,
    `tendsto_ksTorsionScalar_expScale_atTop_of_neg`, `tendsto_ksVolume_expScale_atTop`,
    `tendsto_chaplyginDensityV_expScale_atTop`, `tendsto_ksDensityFieldRHS_expScale_atTop`,
    `tendsto_ksRadialPressureFieldRHS_expScale_atTop`,
    `tendsto_ksAngularPressureFieldRHS_expScale_atTop`,
    `erratum_exp_anisotropic_deSitter_obstruction`.
  - Eqs. (80)--(81) (`chaplygin_polytropic_KS_FTvarxiv.tex:959-968`): `deSitterLagrangianComb`,
    `ksDensityFieldRHS_at_deSitter`, `deSitter_existence_repaired_iff`,
    `deSitter_existence_vacuum_iff`, `erratum_tdScondition_sign_counterexample`.

## Formalization Notes

* **Shifted Euler equation Eq. (68) and Table 3 two-mode solutions**: The actual reduced
  exponential equation `shiftedEulerOpX_exp_reduced_eq` has `γ₀ = 0`, `γ₁ = (b - c) / (2 c)`, and
  source `-(X / (4 c²)) κ (ρ + p_r)` rather than `κ ρ`, and pressure isotropy `RHS₁₇ = RHS₁₈`
  admits no non-constant finite shifted power-sum solutions (`erratum_exp_euler_eq_no_go`,
  `erratum_exp_table3_no_go`).
* **Sign on the right-hand side of Eq. (80) (Section 6)**:
  Evaluating Eq. (16) on the exponential branch gives `F(T₀) - 2 T₀ F_T(T₀) = -2 κ ρ_∞`
  (`deSitter_existence_repaired_iff`) rather than `+2 κ ρ_∞`, and anisotropic (`b ≠ c`, `c > 0`,
  `F_T(T₀) ≠ 0`) de Sitter asymptotics cannot satisfy `p_r(∞) = -ρ_∞`
  (`erratum_exp_anisotropic_deSitter_obstruction`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_08343

/-! ### Late-Volume Chaplygin Remainder in `X` -/

/-- Late-volume Chaplygin asymptotic expansion in the shifted invariant `X = T₀ - T`: when
`A > 0`, `1 + α ≠ 0`, and `(1 + α)(b + 2 c) / (2 c) > 0`,
`ρ_Ch(X) - ρ_Ch,late(X) = o(X^{(1+α)(b+2c)/(2c)})` as `X → 0⁺`. -/
theorem isLittleO_expChaplyginDensityX_sub_late {A BX α b c : ℝ}
    (hA : 0 < A) (hα : 1 + α ≠ 0) (hexp : 0 < (1 + α) * (b + 2 * c) / (2 * c)) :
    (fun X ↦ expChaplyginDensityX A BX α b c X -
        expChaplyginLateDensityX A BX α b c X) =o[nhdsWithin 0 (Set.Ioi 0)]
      fun X ↦ X ^ ((1 + α) * (b + 2 * c) / (2 * c)) := by
  have hpow : Filter.Tendsto (fun X : ℝ ↦ X ^ ((1 + α) * (b + 2 * c) / (2 * c)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Real.zero_rpow hexp.ne'] using
      tendsto_nhdsWithin_of_tendsto_nhds
        ((Real.continuousAt_rpow_const 0 ((1 + α) * (b + 2 * c) / (2 * c))
          (Or.inr hexp.le)).tendsto)
  have hu : Filter.Tendsto (fun X : ℝ ↦ BX * X ^ ((1 + α) * (b + 2 * c) / (2 * c)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hpow.const_mul BX
  have hcomp := (isLittleO_chaplyginLateExpansion hA hα).comp_tendsto hu
  have hscale : (fun X : ℝ ↦ BX * X ^ ((1 + α) * (b + 2 * c) / (2 * c)))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun X ↦ X ^ ((1 + α) * (b + 2 * c) / (2 * c)) :=
    (Asymptotics.isBigO_refl _ _).const_mul_left BX
  refine (hcomp.trans_isBigO hscale).congr' (Filter.Eventually.of_forall fun X ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Function.comp_def]
  rw [expChaplyginDensityX_apply, expChaplyginLateDensityX_apply]
  ring

/-! ### Exact Exponential Kantowski--Sachs Field Equations -/

/-- Helper rewriting `1 / (expScale c₀ c t)^2` as `expShiftedXOfTime c₀ c t / 2`. -/
private lemma inv_sq_expScale {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (c t : ℝ) :
    1 / (expScale c₀ c t) ^ 2 = expShiftedXOfTime c₀ c t / 2 := by
  rw [expScale_def, expShiftedXOfTime_def]
  have hexp : (c₀ * Real.exp (c * t)) ^ 2 = c₀ ^ 2 * Real.exp (2 * c * t) := by
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    ring_nf
  have hneg : -2 * c * t = -(2 * c * t) := by ring
  rw [hexp, hneg, Real.exp_neg]
  field_simp [hc₀]

/-- Helper computing `(d²/dt² (a₀ e^{a t})) / (a₀ e^{a t}) = a²` for `a₀ ≠ 0`. -/
private lemma deriv_deriv_div_expScale {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (a t : ℝ) :
    deriv (deriv (expScale a₀ a)) t / expScale a₀ a t = a ^ 2 := by
  have hd1 : deriv (expScale a₀ a) = fun s ↦ a * expScale a₀ a s := funext (deriv_expScale a₀ a)
  have hd2 : deriv (deriv (expScale a₀ a)) t = a ^ 2 * expScale a₀ a t := by
    rw [hd1, deriv_const_mul_field, deriv_expScale]
    ring
  rw [hd2, mul_div_cancel_right₀ _ (expScale_ne_zero ha₀ a t)]

/-- Derivative `dT/dt = 2 c X(t)` of the Kantowski--Sachs torsion scalar on the exponential
branch `A₂(t) = b₀ e^{bt}`, `A₃(t) = c₀ e^{ct}` with `b₀, c₀ ≠ 0`. -/
theorem deriv_ksTorsionScalar_expScale {b₀ c₀ : ℝ} (b c t : ℝ)
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) :
    deriv (ksTorsionScalar (expScale b₀ b) (expScale c₀ c)) t =
      2 * c * expShiftedXOfTime c₀ c t := by
  have hfun : ksTorsionScalar (expScale b₀ b) (expScale c₀ c) =
      fun s ↦ expDeSitterT0 b c - (2 / c₀ ^ 2) * Real.exp (-2 * c * s) := by
    ext s
    rw [ksTorsionScalar_expScale b c s hb₀ hc₀, expShiftedXOfTime_def]
  have hd : HasDerivAt (fun s : ℝ ↦ expDeSitterT0 b c - (2 / c₀ ^ 2) * Real.exp (-2 * c * s))
      (2 * c * expShiftedXOfTime c₀ c t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * c * s) (-2 * c) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * c)
    have h2 := (h1.exp.const_mul (2 / c₀ ^ 2)).const_sub (expDeSitterT0 b c)
    refine h2.congr_deriv ?_
    rw [expShiftedXOfTime_def]
    ring
  rw [hfun, hd.deriv]

/-- Constant-torsion teleparallel de Sitter Lagrangian combination `F(T₀) - 2 T₀ F_T(T₀)`. -/
noncomputable def deSitterLagrangianComb (F : ℝ → ℝ) (T₀ : ℝ) : ℝ := F T₀ - 2 * T₀ * deriv F T₀

/-- Definitional expansion of `deSitterLagrangianComb`. -/
theorem deSitterLagrangianComb_def (F : ℝ → ℝ) (T₀ : ℝ) :
    deSitterLagrangianComb F T₀ = F T₀ - 2 * T₀ * deriv F T₀ := by rfl

/-- Evaluation of `deSitterLagrangianComb`. -/
@[simp, grind =]
theorem deSitterLagrangianComb_apply (F : ℝ → ℝ) (T₀ : ℝ) :
    deSitterLagrangianComb F T₀ = F T₀ - 2 * T₀ * deriv F T₀ := by rfl

/-- On the exponential Kantowski--Sachs branch `A₂(t) = b₀ e^{b t}`, `A₃(t) = c₀ e^{c t}` with
`b₀ ≠ 0` and `c₀ ≠ 0`, the energy density field equation right-hand side simplifies identically to
`-(1/2) (F(T(t)) - 2 T₀ F_T(T(t)))` where `T₀ = 2 c (c + 2 b)`. -/
theorem ksDensityFieldRHS_expScale (F : ℝ → ℝ) {b₀ c₀ : ℝ} (b c t : ℝ)
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) :
    ksDensityFieldRHS F (expScale b₀ b) (expScale c₀ c) t =
      -(1 / 2) * (F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        2 * expDeSitterT0 b c * deriv F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t)) := by
  rw [ksDensityFieldRHS_simplified, hubbleRate_expScale hb₀, hubbleRate_expScale hc₀,
    expDeSitterT0_def]
  ring

/-- Exact evaluation of the radial pressure field equation right-hand side
`ksRadialPressureFieldRHS` (Eq. (17)) on the exponential KS ansatz (`b₀, c₀ ≠ 0`):
`RHS₁₇ = (1/2) F(T) - (T₀ / 2 + 3 c²) F_T(T) - 4 c² X F_{TT}(T)`. -/
theorem ksRadialPressureFieldRHS_expScale (F : ℝ → ℝ) {b₀ c₀ : ℝ} (b c t : ℝ)
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) :
    ksRadialPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) t =
      (1 / 2) * F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        (expDeSitterT0 b c / 2 + 3 * c ^ 2) *
          deriv F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        4 * c ^ 2 * expShiftedXOfTime c₀ c t *
          deriv (deriv F) (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) := by
  rw [ksRadialPressureFieldRHS_def, deriv_deriv_div_expScale hc₀, hubbleRate_expScale hc₀,
    deriv_ksTorsionScalar_expScale b c t hb₀ hc₀, inv_sq_expScale hc₀,
    ksTorsionScalar_expScale b c t hb₀ hc₀]
  ring

/-- Exact evaluation of the angular pressure field equation right-hand side
`ksAngularPressureFieldRHS` (Eq. (18)) on the exponential KS ansatz (`b₀, c₀ ≠ 0`):
`RHS₁₈ = (1/2) F(T) - (T₀ / 2 - X / 2 + b² + c² + b c) F_T(T) - 2 c (b + c) X F_{TT}(T)`. -/
theorem ksAngularPressureFieldRHS_expScale (F : ℝ → ℝ) {b₀ c₀ : ℝ} (b c t : ℝ)
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) :
    ksAngularPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) t =
      (1 / 2) * F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        (expDeSitterT0 b c / 2 - expShiftedXOfTime c₀ c t / 2 + b ^ 2 + c ^ 2 + b * c) *
          deriv F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        2 * c * (b + c) * expShiftedXOfTime c₀ c t *
          deriv (deriv F) (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) := by
  rw [ksAngularPressureFieldRHS_def, deriv_deriv_div_expScale hb₀, deriv_deriv_div_expScale hc₀,
    hubbleRate_expScale hb₀, hubbleRate_expScale hc₀,
    deriv_ksTorsionScalar_expScale b c t hb₀ hc₀, ksTorsionScalar_expScale b c t hb₀ hc₀]
  ring

/-- Exact pressure anisotropy `RHS₁₇ - RHS₁₈` on the exponential KS ansatz (`b₀, c₀ ≠ 0`):
`RHS₁₇ - RHS₁₈ = 2 c (b - c) X F_{TT}(T) + ((b - c)(b + 2 c) - X / 2) F_T(T)`. -/
theorem ksRadialPressureFieldRHS_sub_ksAngularPressureFieldRHS_expScale (F : ℝ → ℝ)
    {b₀ c₀ : ℝ} (b c t : ℝ) (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) :
    ksRadialPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) t -
        ksAngularPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) t =
      2 * c * (b - c) * expShiftedXOfTime c₀ c t *
          deriv (deriv F) (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) +
        ((b - c) * (b + 2 * c) - expShiftedXOfTime c₀ c t / 2) *
          deriv F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) := by
  rw [ksRadialPressureFieldRHS_expScale F b c t hb₀ hc₀,
    ksAngularPressureFieldRHS_expScale F b c t hb₀ hc₀]
  ring

/-- Exact reduced second-order shifted Cauchy--Euler identity on the exponential KS ansatz (`b₀,
c₀, c ≠ 0`): `shiftedEulerOpX T₀ ((b - c)/(2 c)) 0 F T = -(X / (4 c²)) (RHS₁₆ + RHS₁₇)` with
`Γ₀ = 0` identically and source `-(X / (4 c²)) κ (ρ + p_r)` rather than `κ ρ`. -/
theorem shiftedEulerOpX_exp_reduced_eq (F : ℝ → ℝ) {b₀ c₀ : ℝ} (b c t : ℝ)
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hc : c ≠ 0) :
    shiftedEulerOpX (expDeSitterT0 b c) ((b - c) / (2 * c)) 0 F
        (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) =
      -(expShiftedXOfTime c₀ c t / (4 * c ^ 2)) *
        (ksDensityFieldRHS F (expScale b₀ b) (expScale c₀ c) t +
          ksRadialPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) t) := by
  rw [shiftedEulerOpX_def, ksDensityFieldRHS_expScale F b c t hb₀ hc₀,
    ksRadialPressureFieldRHS_expScale F b c t hb₀ hc₀, ksTorsionScalar_expScale b c t hb₀ hc₀,
    expDeSitterT0_def]
  simp only [sub_sub_cancel, zero_mul, add_zero]
  field_simp [hc]
  ring

/-! ### Universal Disproofs of Eq. (68) and Finite Shifted Power-Sum Solutions -/

/-- Universal disproof of Eq. (68) (`chaplygin_polytropic_KS_FTvarxiv.tex:854-857`): no
parameter-dependent functions `Γ₁, Γ₀ : ℝ → ℝ → ℝ → ℝ → ℝ` make either `shiftedEulerOpX` or
`shiftedEulerOpT` equal `κ ρ(t)` across all smooth (`ContDiff ℝ 2`) isotropic, fluid-conserved
exponential Kantowski--Sachs `F(T)` solutions on open intervals `I` (including viable
`F_T > 0, F_{TT} > 0, ρ > 0` branches). -/
theorem erratum_exp_euler_eq_no_go :
    (¬ ∃ Γ₁ Γ₀ : ℝ → ℝ → ℝ → ℝ → ℝ,
      ∀ (F ρ p : ℝ → ℝ) (I : Set ℝ) (b₀ c₀ b c κ t : ℝ),
        IsOpen I → t ∈ I →
        ContDiff ℝ 2 F → 0 < b₀ → 0 < c₀ → c ≠ 0 → 0 < κ →
        (∀ s ∈ I,
          κ * ρ s = ksDensityFieldRHS F (expScale b₀ b) (expScale c₀ c) s ∧
          κ * p (ρ s) = ksRadialPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) s ∧
          κ * p (ρ s) = ksAngularPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) s) →
        IsKSFluidConservedOn (expScale b₀ b) (expScale c₀ c) ρ p I →
        shiftedEulerOpX (expDeSitterT0 b c) (Γ₁ b₀ c₀ b c) (Γ₀ b₀ c₀ b c) F
          (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) = κ * ρ t) ∧
    (¬ ∃ Γ₁ Γ₀ : ℝ → ℝ → ℝ → ℝ → ℝ,
      ∀ (F ρ p : ℝ → ℝ) (I : Set ℝ) (b₀ c₀ b c κ t : ℝ),
        IsOpen I → t ∈ I →
        ContDiff ℝ 2 F → 0 < b₀ → 0 < c₀ → c ≠ 0 → 0 < κ →
        (∀ s ∈ I,
          κ * ρ s = ksDensityFieldRHS F (expScale b₀ b) (expScale c₀ c) s ∧
          κ * p (ρ s) = ksRadialPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) s ∧
          κ * p (ρ s) = ksAngularPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) s) →
        IsKSFluidConservedOn (expScale b₀ b) (expScale c₀ c) ρ p I →
        shiftedEulerOpT (expDeSitterT0 b c) (Γ₁ b₀ c₀ b c) (Γ₀ b₀ c₀ b c) F
          (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) = κ * ρ t) := by
  have hA2_c : ContDiff ℝ 2 (expScale 1 2) := by
    rw [show expScale 1 2 = fun s : ℝ ↦ 1 * Real.exp (2 * s) from funext (expScale_def 1 2)]
    fun_prop
  have hA3_c : ContDiff ℝ 2 (expScale 1 1) := by
    rw [show expScale 1 1 = fun s : ℝ ↦ 1 * Real.exp (1 * s) from funext (expScale_def 1 1)]
    fun_prop
  have hT₀ : expDeSitterT0 2 1 = 10 := by
    rw [expDeSitterT0_def]
    norm_num
  set F₁ : ℝ → ℝ := fun _ ↦ -2
  set ρ₁ : ℝ → ℝ := fun _ ↦ 1
  set p₁ : ℝ → ℝ := fun _ ↦ -1
  have hdF₁ : deriv F₁ = fun _ ↦ (0 : ℝ) := by
    ext T
    exact deriv_const T (-2)
  have hddF₁ : deriv (deriv F₁) = fun _ ↦ (0 : ℝ) := by
    rw [hdF₁]
    ext T
    exact deriv_const T 0
  have hsol₁ : ∀ s ∈ (Set.univ : Set ℝ),
      1 * ρ₁ s = ksDensityFieldRHS F₁ (expScale 1 2) (expScale 1 1) s ∧
      1 * p₁ (ρ₁ s) = ksRadialPressureFieldRHS F₁ (expScale 1 2) (expScale 1 1) s ∧
      1 * p₁ (ρ₁ s) = ksAngularPressureFieldRHS F₁ (expScale 1 2) (expScale 1 1) s := by
    intro s _
    refine ⟨?_, ?_, ?_⟩
    · rw [ksDensityFieldRHS_expScale F₁ 2 1 s one_ne_zero one_ne_zero, hdF₁]
      simp [F₁, ρ₁]
    · rw [ksRadialPressureFieldRHS_expScale F₁ 2 1 s one_ne_zero one_ne_zero, hddF₁, hdF₁]
      simp [F₁, p₁]
    · rw [ksAngularPressureFieldRHS_expScale F₁ 2 1 s one_ne_zero one_ne_zero, hddF₁, hdF₁]
      simp [F₁, p₁]
  have hcons₁ : IsKSFluidConservedOn (expScale 1 2) (expScale 1 1) ρ₁ p₁ Set.univ :=
    isKSFluidConservedOn_of_ksFieldEquations isOpen_univ one_ne_zero contDiff_const hA2_c hA3_c
      (fun s _ ↦ expScale_ne_zero one_ne_zero 2 s)
      (fun s _ ↦ expScale_ne_zero one_ne_zero 1 s)
      (fun s hs ↦ (hsol₁ s hs).1)
      (fun s hs ↦ (hsol₁ s hs).2.1)
      (fun s hs ↦ (hsol₁ s hs).2.2)
  set F₂ : ℝ → ℝ :=
    fun T ↦ (4 * (10 - T) ^ 2 + 32 * (10 - T) + 128) * Real.exp (-(10 - T) / 4) - 2
  have hF₂_c : ContDiff ℝ 2 F₂ := by
    unfold F₂
    fun_prop
  have hdF₂_at : ∀ T : ℝ, HasDerivAt F₂ ((10 - T) ^ 2 * Real.exp (-(10 - T) / 4)) T := by
    intro T
    have hX : HasDerivAt (fun x : ℝ ↦ 10 - x) (-1) T :=
      ((hasDerivAt_id T).const_sub 10).congr_deriv (by ring)
    have hpoly : HasDerivAt (fun x : ℝ ↦ 4 * (10 - x) ^ 2 + 32 * (10 - x) + 128)
        (-(8 * (10 - T) + 32)) T := by
      have hsq : HasDerivAt (fun x : ℝ ↦ (10 - x) ^ 2) (2 * (10 - T) * (-1)) T := by
        simpa only [← pow_two] using (hX.fun_mul hX).congr_deriv (by ring)
      exact (((hsq.const_mul 4).add (hX.const_mul 32)).add_const 128).congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun x : ℝ ↦ -(10 - x) / 4) (1 / 4 : ℝ) T :=
      ((hX.neg).div_const 4).congr_deriv (by ring)
    refine (((hpoly.mul hexp_arg.exp).sub_const 2)).congr_deriv ?_
    ring
  have hdF₂ : deriv F₂ = fun T ↦ (10 - T) ^ 2 * Real.exp (-(10 - T) / 4) := by
    ext T
    exact (hdF₂_at T).deriv
  have hddF₂ : ∀ T : ℝ,
      deriv (deriv F₂) T = (1 / 4) * (10 - T) * ((10 - T) - 8) * Real.exp (-(10 - T) / 4) := by
    intro T
    rw [hdF₂]
    have hX : HasDerivAt (fun x : ℝ ↦ 10 - x) (-1) T :=
      ((hasDerivAt_id T).const_sub 10).congr_deriv (by ring)
    have hsq : HasDerivAt (fun x : ℝ ↦ (10 - x) ^ 2) (2 * (10 - T) * (-1)) T := by
      simpa only [← pow_two] using (hX.fun_mul hX).congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun x : ℝ ↦ -(10 - x) / 4) (1 / 4 : ℝ) T :=
      ((hX.neg).div_const 4).congr_deriv (by ring)
    exact ((hsq.mul hexp_arg.exp).congr_deriv (by ring)).deriv
  classical
  set tMax : ℝ := -(1 / 2) * Real.log 6
  set I₂ : Set ℝ := Set.Iio tMax
  have hX_gt_12 : ∀ s ∈ I₂, 12 < expShiftedXOfTime 1 1 s := by
    intro s hs
    rw [Set.mem_Iio] at hs
    have hlog : Real.log 6 < -2 * s := by
      dsimp [tMax] at hs
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (by norm_num)] at hexp
    rw [expShiftedXOfTime_def]
    norm_num
    rw [show -(2 * s) = -2 * s by ring]
    linarith
  set ρ₂ : ℝ → ℝ := fun s ↦ ksDensityFieldRHS F₂ (expScale 1 2) (expScale 1 1) s
  have hρ₂_eval : ∀ s : ℝ,
      ρ₂ s = 1 + (8 * (expShiftedXOfTime 1 1 s) ^ 2 - 16 * expShiftedXOfTime 1 1 s - 64) *
        Real.exp (-expShiftedXOfTime 1 1 s / 4) := by
    intro s
    dsimp [ρ₂]
    rw [ksDensityFieldRHS_expScale F₂ 2 1 s one_ne_zero one_ne_zero,
      ksTorsionScalar_expScale 2 1 s one_ne_zero one_ne_zero, hT₀, hdF₂]
    dsimp [F₂]
    rw [show 10 - (10 - expShiftedXOfTime 1 1 s) = expShiftedXOfTime 1 1 s by ring]
    ring
  have hρ₂_deriv : ∀ s : ℝ,
      HasDerivAt ρ₂ (4 * (expShiftedXOfTime 1 1 s) ^ 2 * (expShiftedXOfTime 1 1 s - 10) *
        Real.exp (-expShiftedXOfTime 1 1 s / 4)) s := by
    intro s
    have hfun : ρ₂ = fun u ↦ 1 + (8 * (expShiftedXOfTime 1 1 u) ^ 2 -
        16 * expShiftedXOfTime 1 1 u - 64) * Real.exp (-expShiftedXOfTime 1 1 u / 4) :=
      funext hρ₂_eval
    rw [hfun]
    set X := expShiftedXOfTime 1 1 s
    have hd_X : HasDerivAt (expShiftedXOfTime 1 1) (-2 * X) s := by
      have hX_fn : expShiftedXOfTime 1 1 = fun u : ℝ ↦ 2 * Real.exp (-2 * u) := by
        ext u
        rw [expShiftedXOfTime_def]
        norm_num
      rw [hX_fn]
      have harg : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) s :=
        ((hasDerivAt_id s).const_mul (-2 : ℝ)).congr_deriv (by ring)
      have hexp := (harg.exp).const_mul (2 : ℝ)
      refine hexp.congr_deriv ?_
      dsimp [X]
      rw [expShiftedXOfTime_def]
      ring_nf
    have hpoly : HasDerivAt (fun x : ℝ ↦ 8 * x ^ 2 - 16 * x - 64) (16 * X - 16) X := by
      have hsq : HasDerivAt (fun x : ℝ ↦ 8 * x ^ 2) (16 * X) X :=
        ((hasDerivAt_pow 2 X).const_mul 8).congr_deriv (by ring)
      have hlin : HasDerivAt (fun x : ℝ ↦ 16 * x) 16 X :=
        ((hasDerivAt_id X).const_mul 16).congr_deriv (by ring)
      exact ((hsq.sub hlin).sub_const 64).congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun x : ℝ ↦ -x / 4) (-(1 / 4 : ℝ)) X :=
      (((hasDerivAt_id X).neg).div_const 4).congr_deriv (by ring)
    have hd_g : HasDerivAt
        (fun x : ℝ ↦ 1 + (8 * x ^ 2 - 16 * x - 64) * Real.exp (-x / 4))
        (-2 * X * (X - 10) * Real.exp (-X / 4)) X :=
      ((hpoly.mul hexp_arg.exp).const_add 1).congr_deriv (by ring)
    exact (hd_g.comp s hd_X).congr_deriv (by ring)
  have hρ₂_cont : ContinuousOn ρ₂ I₂ :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hρ₂_deriv s).continuousAt).continuousOn
  have hρ₂_pos_deriv : ∀ s ∈ interior I₂, 0 < deriv ρ₂ s := by
    intro s hs
    have hs_in : s ∈ I₂ := interior_subset hs
    have hX := hX_gt_12 s hs_in
    rw [(hρ₂_deriv s).deriv]
    have hX0 : 0 < expShiftedXOfTime 1 1 s := by linarith
    have hX10 : 0 < expShiftedXOfTime 1 1 s - 10 := by linarith
    positivity
  have hρ₂_inj : Set.InjOn ρ₂ I₂ :=
    (strictMonoOn_of_deriv_pos (convex_Iio tMax) hρ₂_cont hρ₂_pos_deriv).injOn
  have hp_eq : ∀ s : ℝ,
      ksRadialPressureFieldRHS F₂ (expScale 1 2) (expScale 1 1) s =
        ksAngularPressureFieldRHS F₂ (expScale 1 2) (expScale 1 1) s := by
    intro s
    apply sub_eq_zero.mp
    rw [ksRadialPressureFieldRHS_sub_ksAngularPressureFieldRHS_expScale F₂ 2 1 s
      one_ne_zero one_ne_zero, ksTorsionScalar_expScale 2 1 s one_ne_zero one_ne_zero, hT₀,
      hddF₂, hdF₂]
    rw [show 10 - (10 - expShiftedXOfTime 1 1 s) = expShiftedXOfTime 1 1 s by ring]
    ring_nf
  set p₂ : ℝ → ℝ := fun r ↦
    if h : ∃ s ∈ I₂, ρ₂ s = r then
      ksRadialPressureFieldRHS F₂ (expScale 1 2) (expScale 1 1) (Classical.choose h)
    else 0
  have hsol₂ : ∀ s ∈ I₂,
      1 * ρ₂ s = ksDensityFieldRHS F₂ (expScale 1 2) (expScale 1 1) s ∧
      1 * p₂ (ρ₂ s) = ksRadialPressureFieldRHS F₂ (expScale 1 2) (expScale 1 1) s ∧
      1 * p₂ (ρ₂ s) = ksAngularPressureFieldRHS F₂ (expScale 1 2) (expScale 1 1) s := by
    intro s hs
    have hs_ex : ∃ u ∈ I₂, ρ₂ u = ρ₂ s := ⟨s, hs, rfl⟩
    have hchoose : Classical.choose hs_ex = s :=
      hρ₂_inj (Classical.choose_spec hs_ex).1 hs (Classical.choose_spec hs_ex).2
    have hp₂s : p₂ (ρ₂ s) = ksRadialPressureFieldRHS F₂ (expScale 1 2) (expScale 1 1) s := by
      simp [p₂, hs_ex, hchoose]
    exact ⟨one_mul _, by rw [one_mul, hp₂s], by rw [one_mul, hp₂s, hp_eq s]⟩
  have hcons₂ : IsKSFluidConservedOn (expScale 1 2) (expScale 1 1) ρ₂ p₂ I₂ :=
    isKSFluidConservedOn_of_ksFieldEquations isOpen_Iio one_ne_zero hF₂_c hA2_c hA3_c
      (fun s _ ↦ expScale_ne_zero one_ne_zero 2 s)
      (fun s _ ↦ expScale_ne_zero one_ne_zero 1 s)
      (fun s hs ↦ (hsol₂ s hs).1)
      (fun s hs ↦ (hsol₂ s hs).2.1)
      (fun s hs ↦ (hsol₂ s hs).2.2)
  set t₁ : ℝ := -(1 / 2) * Real.log 8
  set t₂ : ℝ := -(1 / 2) * Real.log 10
  have ht₁ : t₁ ∈ I₂ := by
    have hlog : Real.log 6 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Set.mem_Iio]
    dsimp [t₁, tMax]
    linarith
  have ht₂ : t₂ ∈ I₂ := by
    have hlog : Real.log 6 < Real.log 10 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Set.mem_Iio]
    dsimp [t₂, tMax]
    linarith
  have hX₁ : expShiftedXOfTime 1 1 t₁ = 16 := by
    rw [expShiftedXOfTime_def, show -2 * (1 : ℝ) * t₁ = Real.log 8 by dsimp [t₁]; ring,
      Real.exp_log (by norm_num)]
    norm_num
  have hX₂ : expShiftedXOfTime 1 1 t₂ = 20 := by
    rw [expShiftedXOfTime_def, show -2 * (1 : ℝ) * t₂ = Real.log 10 by dsimp [t₂]; ring,
      Real.exp_log (by norm_num)]
    norm_num
  constructor
  · rintro ⟨Γ₁, Γ₀, h⟩
    have h1 := h F₁ ρ₁ p₁ Set.univ 1 1 2 1 1 0 isOpen_univ (Set.mem_univ 0) contDiff_const
      one_pos one_pos one_ne_zero one_pos hsol₁ hcons₁
    rw [shiftedEulerOpX_def, hddF₁, hdF₁] at h1
    dsimp [F₁, ρ₁] at h1
    have hΓ₀ : Γ₀ 1 1 2 1 = -(1 / 2) := by linarith
    have h21 := h F₂ ρ₂ p₂ I₂ 1 1 2 1 1 t₁ isOpen_Iio ht₁ hF₂_c one_pos one_pos one_ne_zero
      one_pos hsol₂ hcons₂
    have h22 := h F₂ ρ₂ p₂ I₂ 1 1 2 1 1 t₂ isOpen_Iio ht₂ hF₂_c one_pos one_pos one_ne_zero
      one_pos hsol₂ hcons₂
    rw [shiftedEulerOpX_def, ksTorsionScalar_expScale 2 1 t₁ one_ne_zero one_ne_zero, hT₀, hX₁,
      hddF₂, hdF₂, hΓ₀, one_mul, hρ₂_eval t₁, hX₁] at h21
    rw [shiftedEulerOpX_def, ksTorsionScalar_expScale 2 1 t₂ one_ne_zero one_ne_zero, hT₀, hX₂,
      hddF₂, hdF₂, hΓ₀, one_mul, hρ₂_eval t₂, hX₂] at h22
    dsimp [F₂] at h21 h22
    norm_num at h21 h22
    have hpos4 : 0 < Real.exp (-4) := Real.exp_pos _
    have hpos5 : 0 < Real.exp (-5) := Real.exp_pos _
    have h21' : Real.exp (-4) * (-4096 * Γ₁ 1 1 2 1 + 5632) = 0 := by linarith
    have h22' : Real.exp (-5) * (-8000 * Γ₁ 1 1 2 1 + 20000) = 0 := by linarith
    have hG1 : Γ₁ 1 1 2 1 = 11 / 8 := by
      linarith [(mul_eq_zero.mp h21').resolve_left hpos4.ne']
    have hG2 : Γ₁ 1 1 2 1 = 5 / 2 := by
      linarith [(mul_eq_zero.mp h22').resolve_left hpos5.ne']
    linarith
  · rintro ⟨Γ₁, Γ₀, h⟩
    have h1 := h F₁ ρ₁ p₁ Set.univ 1 1 2 1 1 0 isOpen_univ (Set.mem_univ 0) contDiff_const
      one_pos one_pos one_ne_zero one_pos hsol₁ hcons₁
    rw [shiftedEulerOpT_def, hddF₁, hdF₁] at h1
    dsimp [F₁, ρ₁] at h1
    have hΓ₀ : Γ₀ 1 1 2 1 = -(1 / 2) := by linarith
    have h21 := h F₂ ρ₂ p₂ I₂ 1 1 2 1 1 t₁ isOpen_Iio ht₁ hF₂_c one_pos one_pos one_ne_zero
      one_pos hsol₂ hcons₂
    have h22 := h F₂ ρ₂ p₂ I₂ 1 1 2 1 1 t₂ isOpen_Iio ht₂ hF₂_c one_pos one_pos one_ne_zero
      one_pos hsol₂ hcons₂
    rw [shiftedEulerOpT_def, ksTorsionScalar_expScale 2 1 t₁ one_ne_zero one_ne_zero, hT₀, hX₁,
      hddF₂, hdF₂, hΓ₀, one_mul, hρ₂_eval t₁, hX₁] at h21
    rw [shiftedEulerOpT_def, ksTorsionScalar_expScale 2 1 t₂ one_ne_zero one_ne_zero, hT₀, hX₂,
      hddF₂, hdF₂, hΓ₀, one_mul, hρ₂_eval t₂, hX₂] at h22
    dsimp [F₂] at h21 h22
    norm_num at h21 h22
    have hpos4 : 0 < Real.exp (-4) := Real.exp_pos _
    have hpos5 : 0 < Real.exp (-5) := Real.exp_pos _
    have h21' : Real.exp (-4) * (4096 * Γ₁ 1 1 2 1 + 5632) = 0 := by linarith
    have h22' : Real.exp (-5) * (8000 * Γ₁ 1 1 2 1 + 20000) = 0 := by linarith
    have hG1 : Γ₁ 1 1 2 1 = -(11 / 8) := by
      linarith [(mul_eq_zero.mp h21').resolve_left hpos4.ne']
    have hG2 : Γ₁ 1 1 2 1 = -(5 / 2) := by
      linarith [(mul_eq_zero.mp h22').resolve_left hpos5.ne']
    linarith

/-- On the isotropic (`b = c`) exponential KS ansatz (`c ≠ 0`), pressure isotropy `RHS₁₇ = RHS₁₈`
forces `F_T(T) = 0` on the entire physical domain `T < T₀`. -/
theorem exp_isotropy_lrs_forces_deriv_eq_zero {F : ℝ → ℝ} {b₀ c₀ c : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hc : c ≠ 0)
    (hiso : ∀ t : ℝ,
      ksRadialPressureFieldRHS F (expScale b₀ c) (expScale c₀ c) t =
        ksAngularPressureFieldRHS F (expScale b₀ c) (expScale c₀ c) t) :
    ∀ T : ℝ, T < expDeSitterT0 c c → deriv F T = 0 := by
  intro T hT
  set X := expDeSitterT0 c c - T
  have hX : 0 < X := sub_pos.mpr hT
  set t := expTimeOfX c₀ c X
  have hXt : expShiftedXOfTime c₀ c t = X := expShiftedXOfTime_expTimeOfX hc₀ hc hX
  have hT_eq : ksTorsionScalar (expScale b₀ c) (expScale c₀ c) t = T := by
    rw [ksTorsionScalar_expScale c c t hb₀ hc₀, hXt]
    dsimp [X]
    ring
  have hd := ksRadialPressureFieldRHS_sub_ksAngularPressureFieldRHS_expScale F c c t hb₀ hc₀
  rw [hiso t, sub_self, hXt, hT_eq] at hd
  have hd' : -(X / 2) * deriv F T = 0 := by linear_combination -hd
  have hne : -(X / 2) ≠ 0 := by linarith
  exact (mul_eq_zero.mp hd').resolve_left hne

/-- On an anisotropic (`b ≠ c`) exponential KS ansatz (`c ≠ 0`), pressure isotropy `RHS₁₇ = RHS₁₈`
forces `F_T(T)` on `T < T₀` to be a constant multiple of the exact exponential-power integrating
factor `(T₀ - T)^{(b + 2c)/(2c)} exp(-(T₀ - T)/(4 c (b - c)))`. -/
theorem exp_isotropy_forces_deriv_eq_exp {F : ℝ → ℝ} {b₀ c₀ b c : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c) (hF : ContDiff ℝ 2 F)
    (hiso : ∀ t : ℝ,
      ksRadialPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) t =
        ksAngularPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) t) :
    ∃ C : ℝ, ∀ T : ℝ, T < expDeSitterT0 b c →
      deriv F T = C * (expDeSitterT0 b c - T) ^ ((b + 2 * c) / (2 * c)) *
        Real.exp (-(expDeSitterT0 b c - T) / (4 * c * (b - c))) := by
  set T₀ := expDeSitterT0 b c
  set p := -(b + 2 * c) / (2 * c)
  set q := 1 / (4 * c * (b - c))
  set h : ℝ → ℝ := fun X ↦ deriv F (T₀ - X) * X ^ p * Real.exp (q * X)
  have hF_d2 : Differentiable ℝ (deriv F) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hF).2.2.differentiable (by decide)
  have hbc_sub : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hX_deriv : ∀ X ∈ Set.Ioi (0 : ℝ),
      HasDerivAt h 0 X := by
    intro X hX
    have hX0 : 0 < X := hX
    set t := expTimeOfX c₀ c X
    have hXt : expShiftedXOfTime c₀ c t = X := expShiftedXOfTime_expTimeOfX hc₀ hc hX0
    have hT_eq : ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t = T₀ - X := by
      rw [ksTorsionScalar_expScale b c t hb₀ hc₀, hXt]
    have hiso_X := ksRadialPressureFieldRHS_sub_ksAngularPressureFieldRHS_expScale F b c t hb₀ hc₀
    rw [hiso t, sub_self, hXt, hT_eq] at hiso_X
    have hsub : HasDerivAt (fun x : ℝ ↦ T₀ - x) (-1) X :=
      ((hasDerivAt_id X).const_sub T₀).congr_deriv (by ring)
    have hg : HasDerivAt (fun x : ℝ ↦ deriv F (T₀ - x)) (-deriv (deriv F) (T₀ - X)) X := by
      refine ((hF_d2 (T₀ - X)).hasDerivAt.comp X hsub).congr_deriv ?_
      ring
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * X ^ (p - 1)) X :=
      (Real.hasDerivAt_rpow_const (Or.inl hX0.ne')).congr_deriv (by ring)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (q * x)) (Real.exp (q * X) * q) X := by
      have hq : HasDerivAt (fun x : ℝ ↦ q * x) q X :=
        ((hasDerivAt_id X).const_mul q).congr_deriv (by ring)
      exact hq.exp
    have hprod := (hg.fun_mul hpow).fun_mul hexp
    refine hprod.congr_deriv ?_
    have hXpow : X * X ^ (p - 1) = X ^ p := by
      calc X * X ^ (p - 1) = X ^ (1 : ℝ) * X ^ (p - 1) := by rw [Real.rpow_one]
        _ = X ^ p := by rw [← Real.rpow_add hX0, add_sub_cancel]
    set D := ((-deriv (deriv F) (T₀ - X) * X ^ p + deriv F (T₀ - X) * (p * X ^ (p - 1))) *
      Real.exp (q * X) + deriv F (T₀ - X) * X ^ p * (Real.exp (q * X) * q))
    have hmul : 2 * c * (b - c) * X * D = 0 := by
      calc 2 * c * (b - c) * X * D
          = Real.exp (q * X) * (-2 * c * (b - c) * X * X ^ p * deriv (deriv F) (T₀ - X) +
              (2 * c * (b - c) * p * (X * X ^ (p - 1)) +
                2 * c * (b - c) * q * X * X ^ p) * deriv F (T₀ - X)) := by
              dsimp [D]; ring
        _ = -(Real.exp (q * X) * X ^ p) *
              (2 * c * (b - c) * X * deriv (deriv F) (T₀ - X) +
                ((b - c) * (b + 2 * c) - X / 2) * deriv F (T₀ - X)) := by
              rw [hXpow]
              have hp_eq : 2 * c * (b - c) * p = -((b - c) * (b + 2 * c)) := by
                dsimp [p]; field_simp [hc]
              have hq_eq : 2 * c * (b - c) * q = 1 / 2 := by
                dsimp [q]; field_simp [hc, hbc_sub]; ring
              rw [hp_eq, hq_eq]
              ring
        _ = 0 := by rw [← hiso_X, mul_zero]
    have hcoeff : 2 * c * (b - c) * X ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hbc_sub) hX0.ne'
    have hD : D = 0 := (mul_eq_zero.mp hmul).resolve_left hcoeff
    exact hD
  have h_diff : DifferentiableOn ℝ h (Set.Ioi 0) :=
    fun X hX ↦ (hX_deriv X hX).differentiableAt.differentiableWithinAt
  have h_dzero : (Set.Ioi (0 : ℝ)).EqOn (deriv h) 0 :=
    fun X hX ↦ (hX_deriv X hX).deriv
  obtain ⟨C, hC⟩ := IsOpen.exists_is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
    h_diff h_dzero
  refine ⟨C, fun T hT ↦ ?_⟩
  set X := T₀ - T
  have hX0 : 0 < X := sub_pos.mpr hT
  have hCX := hC X hX0
  dsimp [h] at hCX
  rw [show T₀ - X = T by dsimp [X]; ring] at hCX
  have hrpow : X ^ ((b + 2 * c) / (2 * c)) * X ^ p = 1 := by
    rw [← Real.rpow_add hX0]
    have hexp : (b + 2 * c) / (2 * c) + p = 0 := by dsimp [p]; ring
    rw [hexp, Real.rpow_zero]
  have hexp1 : Real.exp (-(T₀ - T) / (4 * c * (b - c))) * Real.exp (q * X) = 1 := by
    rw [← Real.exp_add]
    have hsum : -(T₀ - T) / (4 * c * (b - c)) + q * X = 0 := by
      dsimp [q, X]; ring
    rw [hsum, Real.exp_zero]
  calc deriv F T
      = (deriv F T * X ^ p * Real.exp (q * X)) * X ^ ((b + 2 * c) / (2 * c)) *
          Real.exp (-(T₀ - T) / (4 * c * (b - c))) := by
          calc deriv F T
              = deriv F T * (X ^ ((b + 2 * c) / (2 * c)) * X ^ p) *
                  (Real.exp (-(T₀ - T) / (4 * c * (b - c))) * Real.exp (q * X)) := by
                  rw [hrpow, hexp1, mul_one, mul_one]
            _ = _ := by ring
    _ = C * X ^ ((b + 2 * c) / (2 * c)) *
          Real.exp (-(T₀ - T) / (4 * c * (b - c))) := by rw [hCX]

/-- Helper showing `C * X ^ K * Real.exp (-β * X) → 0` as `X → +∞` for any `K : ℝ` and `β > 0`. -/
private lemma tendsto_rpow_mul_exp_neg_atTop (C K : ℝ) {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun X : ℝ ↦ C * X ^ K * Real.exp (-β * X)) Filter.atTop (nhds 0) := by
  obtain ⟨n, hn⟩ := exists_nat_ge K
  have h1 : Filter.Tendsto (fun X : ℝ ↦ (β * X) ^ n * Real.exp (-(β * X)))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (Filter.Tendsto.const_mul_atTop hβ Filter.tendsto_id)
  have h2 : Filter.Tendsto (fun X : ℝ ↦ β⁻¹ ^ n * ((β * X) ^ n * Real.exp (-(β * X))))
      Filter.atTop (nhds 0) := by
    simpa using h1.const_mul (β⁻¹ ^ n)
  have h3 : Filter.Tendsto (fun X : ℝ ↦ X ^ n * Real.exp (-β * X)) Filter.atTop (nhds 0) := by
    refine h2.congr' (Filter.Eventually.of_forall fun X ↦ ?_)
    have hmul : β⁻¹ ^ n * (β * X) ^ n = X ^ n := by
      rw [← mul_pow, inv_mul_cancel_left₀ hβ.ne']
    rw [← mul_assoc, hmul]
    ring_nf
  have h0 : Filter.Tendsto (fun X : ℝ ↦ X ^ K * Real.exp (-β * X)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
      have hX0 : 0 < X := by linarith
      exact mul_nonneg (Real.rpow_nonneg hX0.le K) (Real.exp_pos _).le
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
      rw [← Real.rpow_natCast X n]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX hn)
        (Real.exp_pos _).le
  simpa [mul_assoc] using h0.const_mul C

/-- Finite-sum helper for limits tending to `0`. -/
private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun x : ℝ ↦ ∑ i ∈ s, f i x) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

/-- Universal disproof of finite shifted power-sum solutions (Eqs. (71), (72), (75), (77),
Table 3): any `C^2` Lagrangian given on `T < T₀` by a finite power sum `∑ i ∈ s, a i * (T₀ - T) ^
p i` that satisfies pressure isotropy `RHS₁₇ = RHS₁₈` on `ℝ` must satisfy `F_T = 0` and
`F_{TT} = 0` on `T < T₀` and yield a constant `ksDensityFieldRHS`. -/
theorem erratum_exp_table3_no_go {F : ℝ → ℝ} {b₀ c₀ b c : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hc : c ≠ 0) (hF : ContDiff ℝ 2 F)
    (s : Finset ℕ) (a p : ℕ → ℝ)
    (hform : ∀ T : ℝ, T < expDeSitterT0 b c → F T = ∑ i ∈ s, a i * (expDeSitterT0 b c - T) ^ p i)
    (hiso : ∀ t : ℝ,
      ksRadialPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) t =
        ksAngularPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) t) :
    (∀ T : ℝ, T < expDeSitterT0 b c → deriv F T = 0 ∧ deriv (deriv F) T = 0) ∧
      (∀ t₁ t₂ : ℝ,
        ksDensityFieldRHS F (expScale b₀ b) (expScale c₀ c) t₁ =
          ksDensityFieldRHS F (expScale b₀ b) (expScale c₀ c) t₂) := by
  set T₀ := expDeSitterT0 b c
  have hd_zero : ∀ T : ℝ, T < T₀ → deriv F T = 0 := by
    by_cases hbc : b = c
    · subst hbc
      exact exp_isotropy_lrs_forces_deriv_eq_zero hb₀ hc₀ hc hiso
    · obtain ⟨C, hC⟩ := exp_isotropy_forces_deriv_eq_exp hb₀ hc₀ hc hbc hF hiso
      have hderiv_form : ∀ X : ℝ, 0 < X →
          deriv F (T₀ - X) = ∑ i ∈ s, (-a i * p i) * X ^ (p i - 1) := by
        intro X hX
        have hTX : T₀ - X < T₀ := sub_lt_self T₀ hX
        have hev : F =ᶠ[nhds (T₀ - X)] fun x ↦ ∑ i ∈ s, a i * (T₀ - x) ^ p i := by
          filter_upwards [gt_mem_nhds hTX] with x hx
          exact hform x hx
        have hsum : HasDerivAt (fun x ↦ ∑ i ∈ s, a i * (T₀ - x) ^ p i)
            (∑ i ∈ s, -a i * p i * X ^ (p i - 1)) (T₀ - X) := by
          refine HasDerivAt.fun_sum fun i _ ↦ ?_
          have hi := ((hasDerivAt_shiftedPowerMode T₀ (p i) hTX).const_mul (a i))
          simp only [shiftedPowerMode_def] at hi
          refine hi.congr_deriv ?_
          rw [show T₀ - (T₀ - X) = X by ring]
          ring
        rw [hev.deriv_eq, hsum.deriv]
      have hC0 : C = 0 := by
        set r := (b + 2 * c) / (2 * c)
        set α₀ := 1 / (4 * c * (b - c))
        have hα₀ : α₀ ≠ 0 := by
          dsimp [α₀]
          exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) (sub_ne_zero.mpr hbc))
        have heq_X : ∀ X : ℝ, 0 < X →
            C * X ^ r * Real.exp (-α₀ * X) = ∑ i ∈ s, (-a i * p i) * X ^ (p i - 1) := by
          intro X hX
          have h1 := hC (T₀ - X) (sub_lt_self T₀ hX)
          have h2 := hderiv_form X hX
          rw [show T₀ - (T₀ - X) = X by ring, show -X / (4 * c * (b - c)) = -α₀ * X by
            dsimp [α₀]; ring] at h1
          linarith
        rcases lt_or_gt_of_ne hα₀ with hneg | hpos
        · set β := -α₀
          have hβ : 0 < β := neg_pos.mpr hneg
          have heq_const : ∀ X : ℝ, 0 < X →
              (C : ℝ) = ∑ i ∈ s, ((-a i * p i) * X ^ (p i - 1 - r) * Real.exp (-β * X)) := by
            intro X hX
            have h := heq_X X hX
            have hXexp : Real.exp (-α₀ * X) * Real.exp (-β * X) = 1 := by
              rw [← Real.exp_add]
              have h0 : -α₀ * X + -β * X = 0 := by dsimp [β]; ring
              rw [h0, Real.exp_zero]
            have hXr : X ^ r * X ^ (-r) = 1 := by
              rw [← Real.rpow_add hX, add_neg_cancel, Real.rpow_zero]
            calc C = (C * X ^ r * Real.exp (-α₀ * X)) * (X ^ (-r) * Real.exp (-β * X)) := by
                    calc C = C * (X ^ r * X ^ (-r)) * (Real.exp (-α₀ * X) * Real.exp (-β * X)) := by
                              rw [hXr, hXexp, mul_one, mul_one]
                      _ = _ := by ring
              _ = (∑ i ∈ s, (-a i * p i) * X ^ (p i - 1)) * (X ^ (-r) * Real.exp (-β * X)) := by
                    rw [h]
              _ = ∑ i ∈ s, ((-a i * p i) * X ^ (p i - 1) * X ^ (-r) * Real.exp (-β * X)) := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    ring
              _ = ∑ i ∈ s, ((-a i * p i) * X ^ (p i - 1 - r) * Real.exp (-β * X)) := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [mul_assoc (-a i * p i) (X ^ (p i - 1)) (X ^ (-r)), ← Real.rpow_add hX]
                    congr 3
          have hlim_rhs : Filter.Tendsto
              (fun X : ℝ ↦ ∑ i ∈ s, ((-a i * p i) * X ^ (p i - 1 - r) * Real.exp (-β * X)))
              Filter.atTop (nhds 0) :=
            tendsto_finset_sum_zero s fun i _ ↦
              tendsto_rpow_mul_exp_neg_atTop (-a i * p i) (p i - 1 - r) hβ
          have hlim_lhs : Filter.Tendsto (fun _ : ℝ ↦ C) Filter.atTop (nhds 0) := by
            refine hlim_rhs.congr' ?_
            filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
            exact (heq_const X hX).symm
          exact tendsto_nhds_unique tendsto_const_nhds hlim_lhs
        · set q : ℕ → ℝ := fun i ↦ p i - 1
          set c' : ℕ → ℝ := fun i ↦ -a i * p i
          set Q : Finset ℝ := s.image q
          set coeff : ℝ → ℝ := fun m ↦ ∑ i ∈ s, if q i = m then c' i else 0
          set Q₀ : Finset ℝ := Q.filter (fun m ↦ coeff m ≠ 0)
          have hgroup : ∀ X : ℝ,
              ∑ i ∈ s, c' i * X ^ q i = ∑ m ∈ Q₀, coeff m * X ^ m := by
            intro X
            have h1 : ∑ m ∈ Q, coeff m * X ^ m = ∑ i ∈ s, c' i * X ^ q i := by
              calc ∑ m ∈ Q, coeff m * X ^ m
                  = ∑ m ∈ Q, ∑ i ∈ s, (if q i = m then c' i * X ^ m else 0) := by
                      refine Finset.sum_congr rfl fun m _ ↦ ?_
                      dsimp [coeff]
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun i _ ↦ ?_
                      split_ifs <;> ring
                _ = ∑ i ∈ s, ∑ m ∈ Q, (if q i = m then c' i * X ^ m else 0) := Finset.sum_comm
                _ = ∑ i ∈ s, c' i * X ^ q i := by
                      refine Finset.sum_congr rfl fun i hi ↦ ?_
                      rw [Finset.sum_ite_eq]
                      simp [Q, Finset.mem_image_of_mem q hi]
            have h2 : ∑ m ∈ Q, coeff m * X ^ m = ∑ m ∈ Q₀, coeff m * X ^ m := by
              rw [← Finset.sum_filter_add_sum_filter_not Q (fun m ↦ coeff m ≠ 0)]
              have hz : ∑ m ∈ Q.filter (fun m ↦ ¬ coeff m ≠ 0), coeff m * X ^ m = 0 := by
                refine Finset.sum_eq_zero fun m hm ↦ ?_
                have hm0 : coeff m = 0 := not_not.mp (Finset.mem_filter.mp hm).2
                simp [hm0]
              rw [hz, add_zero]
            exact h1.symm.trans h2
          by_cases hQ₀ : Q₀.Nonempty
          · set M := Q₀.max' hQ₀
            have hM_mem : M ∈ Q₀ := Finset.max'_mem Q₀ hQ₀
            have hM_ne : coeff M ≠ 0 := (Finset.mem_filter.mp hM_mem).2
            have heq_div : ∀ X : ℝ, 0 < X →
                C * X ^ (r - M) * Real.exp (-α₀ * X) =
                  coeff M + ∑ m ∈ Q₀.erase M, coeff m * X ^ (m - M) := by
              intro X hX
              have h := heq_X X hX
              rw [show ∑ i ∈ s, (-a i * p i) * X ^ (p i - 1) = ∑ m ∈ Q₀, coeff m * X ^ m
                from hgroup X] at h
              have hlhs : (C * X ^ r * Real.exp (-α₀ * X)) * X ^ (-M) =
                  C * X ^ (r - M) * Real.exp (-α₀ * X) := by
                calc (C * X ^ r * Real.exp (-α₀ * X)) * X ^ (-M)
                    = C * (X ^ r * X ^ (-M)) * Real.exp (-α₀ * X) := by ring
                  _ = C * X ^ (r - M) * Real.exp (-α₀ * X) := by
                      rw [← Real.rpow_add hX, sub_eq_add_neg]
              have hrhs : (∑ m ∈ Q₀, coeff m * X ^ m) * X ^ (-M) =
                  coeff M + ∑ m ∈ Q₀.erase M, coeff m * X ^ (m - M) := by
                rw [Finset.sum_mul, ← Finset.add_sum_erase Q₀ _ hM_mem]
                have hM1 : coeff M * X ^ M * X ^ (-M) = coeff M := by
                  rw [mul_assoc, ← Real.rpow_add hX, add_neg_cancel, Real.rpow_zero, mul_one]
                rw [hM1]
                congr 1
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [mul_assoc, ← Real.rpow_add hX, sub_eq_add_neg]
              calc C * X ^ (r - M) * Real.exp (-α₀ * X)
                  = (C * X ^ r * Real.exp (-α₀ * X)) * X ^ (-M) := hlhs.symm
                _ = (∑ m ∈ Q₀, coeff m * X ^ m) * X ^ (-M) := by rw [h]
                _ = coeff M + ∑ m ∈ Q₀.erase M, coeff m * X ^ (m - M) := hrhs
            have hlim_lhs : Filter.Tendsto (fun X : ℝ ↦ C * X ^ (r - M) * Real.exp (-α₀ * X))
                Filter.atTop (nhds 0) :=
              tendsto_rpow_mul_exp_neg_atTop C (r - M) hpos
            have hlim_sum : Filter.Tendsto
                (fun X : ℝ ↦ ∑ m ∈ Q₀.erase M, coeff m * X ^ (m - M))
                Filter.atTop (nhds 0) := by
              refine tendsto_finset_sum_zero (Q₀.erase M) fun m hm ↦ ?_
              have hm_ne : m ≠ M := (Finset.mem_erase.mp hm).1
              have hm_mem : m ∈ Q₀ := (Finset.mem_erase.mp hm).2
              have hm_le : m ≤ M := Finset.le_max' Q₀ m hm_mem
              have hm_lt : m < M := lt_of_le_of_ne hm_le hm_ne
              have hneg_pos : 0 < -(m - M) := by linarith
              have hpow : Filter.Tendsto (fun X : ℝ ↦ X ^ (m - M)) Filter.atTop (nhds 0) := by
                simpa [neg_neg] using tendsto_rpow_neg_atTop hneg_pos
              simpa using hpow.const_mul (coeff m)
            have hlim_rhs : Filter.Tendsto
                (fun X : ℝ ↦ coeff M + ∑ m ∈ Q₀.erase M, coeff m * X ^ (m - M))
                Filter.atTop (nhds (coeff M)) := by
              simpa using tendsto_const_nhds.add hlim_sum
            have hlim_eq : Filter.Tendsto
                (fun X : ℝ ↦ coeff M + ∑ m ∈ Q₀.erase M, coeff m * X ^ (m - M))
                Filter.atTop (nhds 0) := by
              refine hlim_lhs.congr' ?_
              filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
              exact heq_div X hX
            exact False.elim (hM_ne (tendsto_nhds_unique hlim_rhs hlim_eq))
          · have hQ₀_empty : Q₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQ₀
            have h1 := heq_X 1 one_pos
            rw [show ∑ i ∈ s, (-a i * p i) * (1 : ℝ) ^ (p i - 1) = ∑ m ∈ Q₀, coeff m * (1 : ℝ) ^ m
              from hgroup 1, hQ₀_empty, Finset.sum_empty] at h1
            simp only [Real.one_rpow, mul_one] at h1
            exact (mul_eq_zero.mp h1).resolve_right (Real.exp_ne_zero _)
      intro T hT
      have h1 := hC T hT
      rw [hC0, zero_mul, zero_mul] at h1
      exact h1
  have hdd_zero : ∀ T : ℝ, T < T₀ → deriv (deriv F) T = 0 := by
    intro T hT
    have hev : deriv F =ᶠ[nhds T] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hT] with x hx
      exact hd_zero x hx
    rw [hev.deriv_eq, deriv_const]
  have hF_const : ∀ T₁ T₂ : ℝ, T₁ < T₀ → T₂ < T₀ → F T₁ = F T₂ := by
    intro T₁ T₂ hT₁ hT₂
    exact IsOpen.is_const_of_deriv_eq_zero isOpen_Iio isPreconnected_Iio
      ((hF.differentiable (by decide)).differentiableOn) (fun T hT ↦ hd_zero T hT) hT₁ hT₂
  refine ⟨fun T hT ↦ ⟨hd_zero T hT, hdd_zero T hT⟩, fun t₁ t₂ ↦ ?_⟩
  have hT₁ : ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t₁ < T₀ := by
    rw [ksTorsionScalar_expScale b c t₁ hb₀ hc₀]
    exact sub_lt_self T₀ (expShiftedXOfTime_pos hc₀ c t₁)
  have hT₂ : ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t₂ < T₀ := by
    rw [ksTorsionScalar_expScale b c t₂ hb₀ hc₀]
    exact sub_lt_self T₀ (expShiftedXOfTime_pos hc₀ c t₂)
  rw [ksDensityFieldRHS_expScale F b c t₁ hb₀ hc₀, ksDensityFieldRHS_expScale F b c t₂ hb₀ hc₀,
    hF_const _ _ hT₁ hT₂, hd_zero _ hT₁, hd_zero _ hT₂]

/-! ### Section 6: Teleparallel de Sitter and Local Interior-Like Branches -/

/-- For expanding angular scale factors (`c > 0`), the shifted torsion invariant
`X(t) = (2 / c₀²) e^{-2 c t}` converges to `0` as `t → +∞`. -/
theorem tendsto_expShiftedXOfTime_atTop_of_pos {c₀ c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (expShiftedXOfTime c₀ c) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ ↦ (2 * c) * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
  have h2 : Filter.Tendsto (fun t : ℝ ↦ -2 * c * t) Filter.atTop Filter.atBot := by
    have hneg : (fun t : ℝ ↦ -2 * c * t) = fun t : ℝ ↦ -((2 * c) * t) := by
      ext t
      ring
    rw [hneg]
    exact Filter.tendsto_neg_atTop_atBot.comp h1
  have h3 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * c * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp h2
  have h4 := h3.const_mul (2 / c₀ ^ 2)
  rw [mul_zero] at h4
  have hfun : expShiftedXOfTime c₀ c = fun t ↦ 2 / c₀ ^ 2 * Real.exp (-2 * c * t) :=
    funext (expShiftedXOfTime_def c₀ c)
  rw [hfun]
  exact h4

/-- For expanding angular scale factors (`c > 0`), the exponential-branch Kantowski--Sachs torsion
scalar `T(t)` converges to the teleparallel de Sitter torsion value `T₀ = 2 c (c + 2 b)` as
`t → +∞`. -/
theorem tendsto_ksTorsionScalar_expScale_atTop_of_pos {b₀ c₀ b c : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hc : 0 < c) :
    Filter.Tendsto (ksTorsionScalar (expScale b₀ b) (expScale c₀ c))
      Filter.atTop (nhds (expDeSitterT0 b c)) := by
  have hfun : ksTorsionScalar (expScale b₀ b) (expScale c₀ c) =
      fun t ↦ expDeSitterT0 b c - expShiftedXOfTime c₀ c t := by
    ext t
    exact ksTorsionScalar_expScale b c t hb₀ hc₀
  rw [hfun]
  simpa using tendsto_const_nhds.sub (tendsto_expShiftedXOfTime_atTop_of_pos hc)

/-- For negative angular expansion rate (`c < 0`), the exponential angular scale factor
`A₃(t) = c₀ e^{c t}` contracts to `0` as `t → +∞`. -/
theorem tendsto_expScale_atTop_of_neg (c₀ : ℝ) {c : ℝ} (hc : c < 0) :
    Filter.Tendsto (expScale c₀ c) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ ↦ (-c) * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (neg_pos.mpr hc) Filter.tendsto_id
  have h2 : Filter.Tendsto (fun t : ℝ ↦ c * t) Filter.atTop Filter.atBot := by
    have hneg : (fun t : ℝ ↦ c * t) = fun t : ℝ ↦ -((-c) * t) := by
      ext t
      ring
    rw [hneg]
    exact Filter.tendsto_neg_atTop_atBot.comp h1
  have h3 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (c * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp h2
  have h4 := h3.const_mul c₀
  rw [mul_zero] at h4
  have hfun : expScale c₀ c = fun t ↦ c₀ * Real.exp (c * t) := funext (expScale_def c₀ c)
  rw [hfun]
  exact h4

/-- For negative angular expansion rate (`c < 0`) with `c₀ ≠ 0`, the shifted torsion invariant
`X(t) = (2 / c₀²) e^{-2 c t}` grows without bound (`X(t) → +∞`) along the contracting interior-like
branch as `t → +∞`. -/
theorem tendsto_expShiftedXOfTime_atTop_of_neg {c₀ c : ℝ} (hc₀ : c₀ ≠ 0) (hc : c < 0) :
    Filter.Tendsto (expShiftedXOfTime c₀ c) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun t : ℝ ↦ (-2 * c) * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by linarith) Filter.tendsto_id
  have h2 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * c * t)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp h1
  have hpos : 0 < 2 / c₀ ^ 2 := div_pos two_pos (sq_pos_of_ne_zero hc₀)
  have hfun : expShiftedXOfTime c₀ c = fun t ↦ 2 / c₀ ^ 2 * Real.exp (-2 * c * t) :=
    funext (expShiftedXOfTime_def c₀ c)
  rw [hfun]
  exact Filter.Tendsto.const_mul_atTop hpos h2

/-- Along a contracting interior-like exponential branch (`c < 0`, `b₀ ≠ 0`, `c₀ ≠ 0`), the
torsion scalar diverges to `-∞` as `t → +∞`. -/
theorem tendsto_ksTorsionScalar_expScale_atTop_of_neg {b₀ c₀ b c : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hc : c < 0) :
    Filter.Tendsto (ksTorsionScalar (expScale b₀ b) (expScale c₀ c))
      Filter.atTop Filter.atBot := by
  have hfun : ksTorsionScalar (expScale b₀ b) (expScale c₀ c) =
      fun t ↦ expDeSitterT0 b c - expShiftedXOfTime c₀ c t := by
    ext t
    exact ksTorsionScalar_expScale b c t hb₀ hc₀
  rw [hfun]
  have hneg : Filter.Tendsto (fun t ↦ -expShiftedXOfTime c₀ c t) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (tendsto_expShiftedXOfTime_atTop_of_neg hc₀ hc)
  rw [Filter.tendsto_atBot] at hneg ⊢
  intro M
  filter_upwards [hneg (M - expDeSitterT0 b c)] with t ht
  linarith

/-- On an expanding-volume exponential Kantowski--Sachs branch (`0 < b₀`, `c₀ ≠ 0`,
`0 < b + 2 c`), the volume factor `V(t) = b₀ c₀² e^{(b + 2 c) t}` tends to `+∞` as `t → +∞`. -/
theorem tendsto_ksVolume_expScale_atTop {b₀ c₀ b c : ℝ}
    (hb₀ : 0 < b₀) (hc₀ : c₀ ≠ 0) (hvol : 0 < b + 2 * c) :
    Filter.Tendsto (ksVolume (expScale b₀ b) (expScale c₀ c)) Filter.atTop Filter.atTop := by
  have hfun : ksVolume (expScale b₀ b) (expScale c₀ c) =
      fun t ↦ b₀ * c₀ ^ 2 * Real.exp ((b + 2 * c) * t) := by
    ext t
    exact ksVolume_expScale b₀ b c₀ c t
  rw [hfun]
  have h1 : Filter.Tendsto (fun t : ℝ ↦ (b + 2 * c) * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hvol Filter.tendsto_id
  have h2 : Filter.Tendsto (fun t : ℝ ↦ Real.exp ((b + 2 * c) * t)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp h1
  exact Filter.Tendsto.const_mul_atTop (by positivity) h2

/-- Along an expanding-volume exponential branch (`0 < b₀`, `c₀ ≠ 0`, `0 < b + 2 c`), the
generalized Chaplygin energy density `ρ_Ch(V(t))` converges to the cosmological-constant value
`ρ_∞ = A^{1/(1+α)}` as `t → +∞` for `A > 0` and `α > -1`. -/
theorem tendsto_chaplyginDensityV_expScale_atTop {b₀ c₀ b c A B α : ℝ}
    (hb₀ : 0 < b₀) (hc₀ : c₀ ≠ 0) (hvol : 0 < b + 2 * c) (hA : 0 < A) (hα : -1 < α) :
    Filter.Tendsto
      (fun t ↦ chaplyginDensityV A B α (ksVolume (expScale b₀ b) (expScale c₀ c) t))
      Filter.atTop (nhds (A ^ (1 / (1 + α)))) :=
  (tendsto_chaplyginDensityV_atTop hA hα).comp (tendsto_ksVolume_expScale_atTop hb₀ hc₀ hvol)

/-- On an expanding angular exponential branch (`c > 0`, `b₀ ≠ 0`, `c₀ ≠ 0`), if `F` and `F_T`
are continuous at `T₀ = 2 c (c + 2 b)`, then the energy-density field equation right-hand side
converges to `-(1/2) (F(T₀) - 2 T₀ F_T(T₀))` as `t → +∞`. -/
theorem tendsto_ksDensityFieldRHS_expScale_atTop {F : ℝ → ℝ} {b₀ c₀ b c : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hc : 0 < c)
    (hF : ContinuousAt F (expDeSitterT0 b c))
    (hdF : ContinuousAt (deriv F) (expDeSitterT0 b c)) :
    Filter.Tendsto (ksDensityFieldRHS F (expScale b₀ b) (expScale c₀ c))
      Filter.atTop (nhds (-(1 / 2) * deSitterLagrangianComb F (expDeSitterT0 b c))) := by
  have hfun : ksDensityFieldRHS F (expScale b₀ b) (expScale c₀ c) =
      fun t ↦ -(1 / 2) * (F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        2 * expDeSitterT0 b c *
          deriv F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t)) := by
    ext t
    exact ksDensityFieldRHS_expScale F b c t hb₀ hc₀
  have hT := tendsto_ksTorsionScalar_expScale_atTop_of_pos (b := b) hb₀ hc₀ hc
  have hlim : Filter.Tendsto
      (fun t ↦ -(1 / 2) * (F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        2 * expDeSitterT0 b c *
          deriv F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t)))
      Filter.atTop
      (nhds (-(1 / 2) * (F (expDeSitterT0 b c) -
        2 * expDeSitterT0 b c * deriv F (expDeSitterT0 b c)))) :=
    ((hF.tendsto.comp hT).sub ((hdF.tendsto.comp hT).const_mul _)).const_mul _
  simpa [hfun, deSitterLagrangianComb_def] using hlim

/-- On an expanding angular exponential branch (`c > 0`, `b₀ ≠ 0`, `c₀ ≠ 0`), if `F`, `F_T`, and
`F_{TT}` are continuous at `T₀ = 2 c (c + 2 b)`, then the radial pressure field equation
right-hand side converges to `(1/2) F(T₀) - (T₀ / 2 + 3 c²) F_T(T₀)` as `t → +∞`. -/
theorem tendsto_ksRadialPressureFieldRHS_expScale_atTop {F : ℝ → ℝ} {b₀ c₀ b c : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hc : 0 < c)
    (hF : ContinuousAt F (expDeSitterT0 b c))
    (hdF : ContinuousAt (deriv F) (expDeSitterT0 b c))
    (hddF : ContinuousAt (deriv (deriv F)) (expDeSitterT0 b c)) :
    Filter.Tendsto (ksRadialPressureFieldRHS F (expScale b₀ b) (expScale c₀ c))
      Filter.atTop
      (nhds ((1 / 2) * F (expDeSitterT0 b c) -
        (expDeSitterT0 b c / 2 + 3 * c ^ 2) * deriv F (expDeSitterT0 b c))) := by
  have hfun : ksRadialPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) =
      fun t ↦ (1 / 2) * F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        (expDeSitterT0 b c / 2 + 3 * c ^ 2) *
          deriv F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        4 * c ^ 2 * expShiftedXOfTime c₀ c t *
          deriv (deriv F) (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) := by
    ext t
    exact ksRadialPressureFieldRHS_expScale F b c t hb₀ hc₀
  have hT := tendsto_ksTorsionScalar_expScale_atTop_of_pos (b := b) hb₀ hc₀ hc
  have hX := tendsto_expShiftedXOfTime_atTop_of_pos (c₀ := c₀) hc
  have h1 := (hF.tendsto.comp hT).const_mul (1 / 2 : ℝ)
  have h2 := (hdF.tendsto.comp hT).const_mul (expDeSitterT0 b c / 2 + 3 * c ^ 2)
  have h3 := ((hX.const_mul (4 * c ^ 2)).mul (hddF.tendsto.comp hT))
  have hlim := (h1.sub h2).sub h3
  have hlim_eq :
      (fun t ↦ (1 / 2) * F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        (expDeSitterT0 b c / 2 + 3 * c ^ 2) *
          deriv F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        4 * c ^ 2 * expShiftedXOfTime c₀ c t *
          deriv (deriv F) (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t)) =
      ksRadialPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) := hfun.symm
  dsimp only [Function.comp_def] at hlim
  rw [hlim_eq] at hlim
  simpa [mul_zero, zero_mul, sub_zero] using hlim

/-- On an expanding angular exponential branch (`c > 0`, `b₀ ≠ 0`, `c₀ ≠ 0`), if `F`, `F_T`, and
`F_{TT}` are continuous at `T₀ = 2 c (c + 2 b)`, then the angular pressure field equation
right-hand side converges to `(1/2) F(T₀) - (T₀ / 2 + b² + c² + b c) F_T(T₀)` as `t → +∞`. -/
theorem tendsto_ksAngularPressureFieldRHS_expScale_atTop {F : ℝ → ℝ} {b₀ c₀ b c : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hc : 0 < c)
    (hF : ContinuousAt F (expDeSitterT0 b c))
    (hdF : ContinuousAt (deriv F) (expDeSitterT0 b c))
    (hddF : ContinuousAt (deriv (deriv F)) (expDeSitterT0 b c)) :
    Filter.Tendsto (ksAngularPressureFieldRHS F (expScale b₀ b) (expScale c₀ c))
      Filter.atTop
      (nhds ((1 / 2) * F (expDeSitterT0 b c) -
        (expDeSitterT0 b c / 2 + b ^ 2 + c ^ 2 + b * c) * deriv F (expDeSitterT0 b c))) := by
  have hfun : ksAngularPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) =
      fun t ↦ (1 / 2) * F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        (expDeSitterT0 b c / 2 - expShiftedXOfTime c₀ c t / 2 + b ^ 2 + c ^ 2 + b * c) *
          deriv F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        2 * c * (b + c) * expShiftedXOfTime c₀ c t *
          deriv (deriv F) (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) := by
    ext t
    exact ksAngularPressureFieldRHS_expScale F b c t hb₀ hc₀
  have hT := tendsto_ksTorsionScalar_expScale_atTop_of_pos (b := b) hb₀ hc₀ hc
  have hX := tendsto_expShiftedXOfTime_atTop_of_pos (c₀ := c₀) hc
  have h1 := (hF.tendsto.comp hT).const_mul (1 / 2 : ℝ)
  have hcoeff : Filter.Tendsto
      (fun t ↦ expDeSitterT0 b c / 2 - expShiftedXOfTime c₀ c t / 2 + b ^ 2 + c ^ 2 + b * c)
      Filter.atTop (nhds (expDeSitterT0 b c / 2 - 0 / 2 + b ^ 2 + c ^ 2 + b * c)) :=
    ((((tendsto_const_nhds.sub (hX.div_const 2)).add_const (b ^ 2)).add_const (c ^ 2)).add_const
      (b * c))
  have h2 := hcoeff.mul (hdF.tendsto.comp hT)
  have h3 := (hX.const_mul (2 * c * (b + c))).mul (hddF.tendsto.comp hT)
  have hlim := (h1.sub h2).sub h3
  have hlim_eq :
      (fun t ↦ (1 / 2) * F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        (expDeSitterT0 b c / 2 - expShiftedXOfTime c₀ c t / 2 + b ^ 2 + c ^ 2 + b * c) *
          deriv F (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t) -
        2 * c * (b + c) * expShiftedXOfTime c₀ c t *
          deriv (deriv F) (ksTorsionScalar (expScale b₀ b) (expScale c₀ c) t)) =
      ksAngularPressureFieldRHS F (expScale b₀ b) (expScale c₀ c) := hfun.symm
  dsimp only [Function.comp_def] at hlim
  rw [hlim_eq] at hlim
  simpa [zero_div, sub_zero, mul_zero, zero_mul] using hlim

/-- Anisotropic de Sitter obstruction (Section 6): on an expanding anisotropic (`c > 0`, `b ≠ c`)
exponential Kantowski--Sachs branch with `F_T(T₀) ≠ 0`, the energy-density and radial-pressure
field equations cannot simultaneously converge to `κ ρ_∞` and `-κ ρ_∞`, because their limiting
sum equals `2 c (b - c) F_T(T₀) ≠ 0`. -/
theorem erratum_exp_anisotropic_deSitter_obstruction {F : ℝ → ℝ} {b₀ c₀ b c κ ρ_inf : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hc : 0 < c) (hbc : b ≠ c)
    (hF : ContinuousAt F (expDeSitterT0 b c))
    (hdF : ContinuousAt (deriv F) (expDeSitterT0 b c))
    (hddF : ContinuousAt (deriv (deriv F)) (expDeSitterT0 b c))
    (hdF_ne : deriv F (expDeSitterT0 b c) ≠ 0) :
    ¬ (Filter.Tendsto (ksDensityFieldRHS F (expScale b₀ b) (expScale c₀ c))
          Filter.atTop (nhds (κ * ρ_inf)) ∧
        Filter.Tendsto (ksRadialPressureFieldRHS F (expScale b₀ b) (expScale c₀ c))
          Filter.atTop (nhds (-(κ * ρ_inf)))) := by
  rintro ⟨hρ, hpr⟩
  have h1 := tendsto_nhds_unique hρ (tendsto_ksDensityFieldRHS_expScale_atTop hb₀ hc₀ hc hF hdF)
  have h2 := tendsto_nhds_unique hpr
    (tendsto_ksRadialPressureFieldRHS_expScale_atTop hb₀ hc₀ hc hF hdF hddF)
  rw [deSitterLagrangianComb_def] at h1
  have hsum : (expDeSitterT0 b c / 2 - 3 * c ^ 2) * deriv F (expDeSitterT0 b c) = 0 := by
    linarith
  have hT0 : expDeSitterT0 b c / 2 - 3 * c ^ 2 = 2 * c * (b - c) := by
    rw [expDeSitterT0_def]
    ring
  rw [hT0] at hsum
  have hne : 2 * c * (b - c) * deriv F (expDeSitterT0 b c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc.ne') (sub_ne_zero.mpr hbc)) hdF_ne
  exact hne hsum

/-- Algebraic identity connecting `-(1/2) (F(T₀) - 2 T₀ F_T(T₀))` to the constant-torsion limit
`-(1/2) (F(T₀) - T₀ F_T(T₀)) + F_T(T₀) (T₀ / 2)` of the Kantowski--Sachs density field equation. -/
theorem ksDensityFieldRHS_at_deSitter {F : ℝ → ℝ} {T₀ : ℝ} :
    -(1 / 2) * deSitterLagrangianComb F T₀ =
      -(1 / 2) * (F T₀ - T₀ * deriv F T₀) + deriv F T₀ * (T₀ / 2) := by
  rw [deSitterLagrangianComb_def]
  ring

/-- Exact non-vacuum teleparallel de Sitter existence condition obtained from the Kantowski--Sachs
energy density field equation at constant torsion `T = T₀`:
`κ ρ_∞ = -(1/2) (F(T₀) - T₀ F_T(T₀)) + F_T(T₀) (T₀ / 2)` holds if and only if
`F(T₀) - 2 T₀ F_T(T₀) = -2 κ ρ_∞` (Eq. (80) repaired). -/
theorem deSitter_existence_repaired_iff (F : ℝ → ℝ) (T₀ κ ρ_inf : ℝ) :
    κ * ρ_inf = -(1 / 2) * (F T₀ - T₀ * deriv F T₀) + deriv F T₀ * (T₀ / 2) ↔
      deSitterLagrangianComb F T₀ = -2 * κ * ρ_inf := by
  rw [deSitterLagrangianComb_def]
  constructor <;> intro h <;> linarith

/-- Vacuum teleparallel de Sitter existence condition at constant torsion `T = T₀`:
`-(1/2) (F(T₀) - T₀ F_T(T₀)) + F_T(T₀) (T₀ / 2) = 0` holds if and only if
`F(T₀) - 2 T₀ F_T(T₀) = 0` (Eq. (81)). -/
theorem deSitter_existence_vacuum_iff (F : ℝ → ℝ) (T₀ : ℝ) :
    -(1 / 2) * (F T₀ - T₀ * deriv F T₀) + deriv F T₀ * (T₀ / 2) = 0 ↔
      deSitterLagrangianComb F T₀ = 0 := by
  rw [deSitterLagrangianComb_def]
  constructor <;> intro h <;> linarith

/-- Explicit counterexample with `C^2` Lagrangian satisfying `F_T(T₀) > 0`, `F_{TT}(T₀) > 0`,
and positive physical parameters `b, c, κ, A > 0`, `0 ≤ α ≤ 1`, and `ρ_∞ = A^{1 / (1 + α)} > 0`
solving the constant-torsion Kantowski--Sachs energy density equation
`κ ρ_∞ = -(1/2) (F(T₀) - T₀ F_T(T₀)) + F_T(T₀) (T₀ / 2)` while
`F(T₀) - 2 T₀ F_T(T₀) = -2 κ ρ_∞ ≠ +2 κ ρ_∞`. -/
theorem erratum_tdScondition_sign_counterexample :
    ∃ (F : ℝ → ℝ) (b c T₀ κ A α ρ_inf : ℝ),
      ContDiff ℝ 2 F ∧ 0 < deriv F T₀ ∧ 0 < deriv (deriv F) T₀ ∧
      0 < b ∧ 0 < c ∧ T₀ = expDeSitterT0 b c ∧
      0 < κ ∧ 0 < A ∧ 0 ≤ α ∧ α ≤ 1 ∧
      ρ_inf = A ^ (1 / (1 + α)) ∧
      κ * ρ_inf = -(1 / 2) * (F T₀ - T₀ * deriv F T₀) + deriv F T₀ * (T₀ / 2) ∧
      deSitterLagrangianComb F T₀ ≠ 2 * κ * ρ_inf := by
  set F : ℝ → ℝ := fun T ↦ T + (1 / 8) * T ^ 2
  have hdF : deriv F = fun T ↦ 1 + (1 / 4) * T := by
    ext T
    have h := (hasDerivAt_id T).add (((hasDerivAt_pow 2 T).const_mul (1 / 8 : ℝ)))
    exact (h.congr_deriv (by ring)).deriv
  have hddF : ∀ T : ℝ, deriv (deriv F) T = 1 / 4 := by
    intro T
    rw [hdF]
    exact (((hasDerivAt_id T).const_mul (1 / 4 : ℝ)).const_add 1).congr_deriv (by ring) |>.deriv
  have hFc : ContDiff ℝ 2 F := by
    unfold F
    fun_prop
  refine ⟨F, 1 / 2, 1, 4, 1, 25, 1, 5,
    hFc, ?_, ?_, by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · rw [hdF]
    norm_num
  · rw [hddF]
    norm_num
  · simp only [expDeSitterT0_def]
    norm_num
  · have h25 : (25 : ℝ) = (5 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h25, ← Real.rpow_mul (by norm_num)]
    norm_num
  · rw [hdF]
    dsimp only [F]
    norm_num
  · rw [deSitterLagrangianComb_def, hdF]
    dsimp only [F]
    norm_num

end Papers.arxiv_2607_08343
