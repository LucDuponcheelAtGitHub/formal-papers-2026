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
public import Papers.arxiv_2607_08343.KantowskiSachsFieldEquations
public import Papers.arxiv_2607_08343.PolytropicFluid
public import Papers.arxiv_2607_08343.PowerLawAnsatz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power-Law Kantowski--Sachs `F(T)` Field Equations, Disproofs, and Solutions

This module formalizes Subsections 4.2--4.3 and Table 2 of `arXiv:2607.08343v2`.
It establishes:
1. All torsion-parameterized matter densities `ρ(T)` and asymptotic regimes on the analytically
   invertible `c = 1` power-law Kantowski--Sachs branch (Eqs. (46)--(48), (56)--(57), (59),
   Table 2), including `A ≠ 0` early-volume MCG limits and `K ≠ 0` dominant-branch limits on the
   repaired `(2 - Γ)` polytropic profile.
2. Exact evaluations of the three Kantowski--Sachs `F(T)` field equations (`RHS₁₆`, `RHS₁₇`,
   `RHS₁₈`) on the `c = 1` power-law ansatz: `RHS₁₆` reduces to a first-order ODE
   `-(1/2) F + (2(1+2b)/T_*) T F_T`; `(T_*/4)(RHS₁₆ + RHS₁₇) = cauchyEulerOp (b/2) 0 F T`
   has `γ₀ = 0` and source `(T_*/4) κ (ρ + p_r)`; while combining `RHS₁₆` with pressure isotropy
   `RHS₁₇ = RHS₁₈` on an open interval `I ⊆ Ioi 0` yields a branch-dependent second-order
   Cauchy--Euler identity with `γ₀ = -(1/2)` (`cauchyEulerOp_powerLaw_one_of_ne_one`,
   `cauchyEulerOp_powerLaw_one_eq_one_of_open`, `cauchyEulerOp_powerLaw_one_of_open`).
3. Universal disproofs showing that Eq. (49) (`chaplygin_polytropic_KS_FTvarxiv.tex:714-717`)
   fails over `Ioi 0` when derived solely from the two equations in Eq. (20) without pressure
   isotropy (`erratum_powerLaw_generalreduced_two_eq_no_go`), fails even across `Ioi 0` with
   pressure isotropy and fluid conservation under the `γ₀ = 0` reduction from Eq. (20)
   (`erratum_powerLaw_reduced_gamma0_zero_no_go`), and admits no generic two-homogeneous-mode
   solutions (Eqs. (53)--(60)) preserving `ksDensityFieldRHS` (`erratum_powerLaw_two_mode_no_go`).
4. Sound first-order density reconstructions together with two exact all-3-KS isotropic `c = 1`
   solutions (pure `α = 0` GCG and strictly positive sound-speed `c_s² = 3/5 > 0` MCG, with
   `F_T > 0` and `F_{TT} > 0`).

## Main declarations

* `Papers.arxiv_2607_08343.powerLawChaplyginBStar`,
  `Papers.arxiv_2607_08343.powerLawChaplyginDensityT`,
  `Papers.arxiv_2607_08343.powerLawChaplyginEarlyDensityT`,
  `Papers.arxiv_2607_08343.powerLawChaplyginLateDensityT`,
  `Papers.arxiv_2607_08343.powerLawModChaplyginBStar`,
  `Papers.arxiv_2607_08343.powerLawModChaplyginDensityT`,
  `Papers.arxiv_2607_08343.powerLawModChaplyginEarlyDensityT`,
  `Papers.arxiv_2607_08343.powerLawPolytropicCStar`,
  `Papers.arxiv_2607_08343.powerLawPolytropicDensityT`,
  `Papers.arxiv_2607_08343.powerLawPolytropicDominantDensityT`,
  `Papers.arxiv_2607_08343.powerLawBarotropicRhoStar`,
  `Papers.arxiv_2607_08343.powerLawBarotropicDensityT`: Torsion-parameterized densities and
  bridges to Section 3 volume profiles.
* `Papers.arxiv_2607_08343.ksDensityFieldRHS_powerLaw_one`,
  `Papers.arxiv_2607_08343.ksRadialPressureFieldRHS_powerLaw_one`,
  `Papers.arxiv_2607_08343.ksAngularPressureFieldRHS_powerLaw_one`,
  `Papers.arxiv_2607_08343.ks_reduced_cauchyEuler_powerLaw_one`,
  `Papers.arxiv_2607_08343.cauchyEulerOp_powerLaw_one_of_ne_one`,
  `Papers.arxiv_2607_08343.cauchyEulerOp_powerLaw_one_eq_one_of_open`,
  `Papers.arxiv_2607_08343.cauchyEulerOp_powerLaw_one_of_open`: Exact `c = 1` power-law
  field equation evaluations, reduced `γ₀ = 0` identity, and `γ₀ = -(1/2)` isotropy-coupled
  Cauchy--Euler identities.
* `Papers.arxiv_2607_08343.erratum_powerLaw_generalreduced_two_eq_no_go`,
  `Papers.arxiv_2607_08343.erratum_powerLaw_reduced_gamma0_zero_no_go`,
  `Papers.arxiv_2607_08343.erratum_powerLaw_two_mode_no_go`: Universal disproofs of the
  unclosed Eq. (20) derivation, the `γ₀ = 0` Eq. (20) reduction, and generic
  two-homogeneous-mode power-law `F(T)` solutions.
* `Papers.arxiv_2607_08343.powerLawFirstOrderHomExp`,
  `Papers.arxiv_2607_08343.powerLawFirstOrderParticularF`,
  `Papers.arxiv_2607_08343.ksDensityFieldRHS_powerLaw_one_firstOrder`,
  `Papers.arxiv_2607_08343.ks_powerLaw_chaplygin_exact_solution`,
  `Papers.arxiv_2607_08343.ks_powerLaw_modChaplygin_exact_solution`: Sound first-order density
  reconstructions and exact isotropic all-3-KS `c = 1` Chaplygin and MCG solutions.

## Source correspondence

* Section 4 (Subsections 4.2--4.3 & Table 2, `chaplygin_polytropic_KS_FTvarxiv.tex:788-804`):
  - Eq. (46): `powerLawChaplyginBStar`, `powerLawChaplyginDensityT`,
    `chaplyginDensityV_powerLawVolumeOfT`.
  - Eq. (47): `powerLawChaplyginEarlyDensityT`,
    `powerLawChaplyginDensityT_zero_A`, `tendsto_powerLawChaplyginDensityT_early_ratio`.
  - Eq. (48): `powerLawChaplyginLateDensityT`,
    `hasDerivAt_chaplyginLateExpansion`, `isLittleO_chaplyginLateExpansion`,
    `isLittleO_powerLawChaplyginDensityT_sub_late`.
  - Eq. (49) & Eqs. (53)--(55), (58), (60) (open-interval isotropy repair & universal
    refutations): `ksDensityFieldRHS_powerLaw_one`, `ksRadialPressureFieldRHS_powerLaw_one`,
    `ksAngularPressureFieldRHS_powerLaw_one`, `ks_reduced_cauchyEuler_powerLaw_one`,
    `cauchyEulerOp_powerLaw_one_of_ne_one`, `cauchyEulerOp_powerLaw_one_eq_one_of_open`,
    `cauchyEulerOp_powerLaw_one_of_open`, `erratum_powerLaw_generalreduced_two_eq_no_go`,
    `erratum_powerLaw_reduced_gamma0_zero_no_go`, `erratum_powerLaw_two_mode_no_go` (broken
    generic two-mode `F(T)` expressions in Eqs. (53)--(55), (58), (60) depend on refuted
    two-mode homogeneity Eqs. (49)--(50) and are omitted).
  - Eq. (56): `powerLawPolytropicCStar`, `powerLawPolytropicDensityT`,
    `polytropicDensityV_powerLawVolumeOfT`, `polytropicDensityV_two_sub_powerLawVolumeOfT`,
    `powerLawPolytropicDensityT_pos`, `powerLawPolytropicDensityT_intCast`.
  - Eq. (57): `powerLawPolytropicDominantDensityT`,
    `powerLawPolytropicDensityT_zero_K`,
    `tendsto_powerLawPolytropicDensityT_two_sub_dominant_ratio_atTop`,
    `tendsto_powerLawPolytropicDensityT_two_sub_dominant_ratio_within`.
  - Eq. (59): `powerLawBarotropicRhoStar`, `powerLawBarotropicDensityT`,
    `barotropicDensityV_powerLawVolumeOfT`.
  - Table 2 (`chaplygin_polytropic_KS_FTvarxiv.tex:788-804`, MCG early-volume):
    `powerLawModChaplyginBStar`, `powerLawModChaplyginDensityT`,
    `powerLawModChaplyginEarlyDensityT`, `modChaplyginDensityV_powerLawVolumeOfT`,
    `modChaplyginDensityV_zero_A_powerLawVolumeOfT`,
    `tendsto_powerLawModChaplyginDensityT_early_ratio_atTop`,
    `tendsto_powerLawModChaplyginDensityT_early_ratio_within`.
  - Sound coupled KS solutions: `powerLawFirstOrderHomExp`, `powerLawFirstOrderParticularF`,
    `ksDensityFieldRHS_powerLaw_one_firstOrder`, `ks_powerLaw_chaplygin_exact_solution`,
    `ks_powerLaw_modChaplygin_exact_solution`.
-/

public section

namespace Papers.arxiv_2607_08343

/-! ### Subsection 4.2: Torsion-Parameterized Chaplygin and MCG Densities -/

/-- Effective Chaplygin constant `B_* = B V_*^{-(1 + α)}` on the `c = 1` power-law
Kantowski--Sachs branch. -/
noncomputable def powerLawChaplyginBStar (B VStar α : ℝ) : ℝ :=
  B * VStar ^ (-(1 + α))

/-- Definitional expansion of `powerLawChaplyginBStar`. -/
theorem powerLawChaplyginBStar_def (B VStar α : ℝ) :
    powerLawChaplyginBStar B VStar α = B * VStar ^ (-(1 + α)) := by rfl

/-- Evaluation of `powerLawChaplyginBStar`. -/
@[simp, grind =]
theorem powerLawChaplyginBStar_apply (B VStar α : ℝ) :
    powerLawChaplyginBStar B VStar α = B * VStar ^ (-(1 + α)) := by rfl

/-- Generalized Chaplygin energy density `ρ_Ch(T) = [A + B_* T^{(1+α)(b+2)/2}]^{1/(1+α)}`
parameterized by the torsion scalar `T` on the `c = 1` power-law Kantowski--Sachs branch. -/
noncomputable def powerLawChaplyginDensityT (A BStar α b T : ℝ) : ℝ :=
  (A + BStar * T ^ ((1 + α) * (b + 2) / 2)) ^ (1 / (1 + α))

/-- Definitional expansion of `powerLawChaplyginDensityT`. -/
theorem powerLawChaplyginDensityT_def (A BStar α b T : ℝ) :
    powerLawChaplyginDensityT A BStar α b T =
      (A + BStar * T ^ ((1 + α) * (b + 2) / 2)) ^ (1 / (1 + α)) := by rfl

/-- Evaluation of `powerLawChaplyginDensityT`. -/
@[simp, grind =]
theorem powerLawChaplyginDensityT_apply (A BStar α b T : ℝ) :
    powerLawChaplyginDensityT A BStar α b T =
      (A + BStar * T ^ ((1 + α) * (b + 2) / 2)) ^ (1 / (1 + α)) := by rfl

/-- Early-volume dustlike Chaplygin energy density `ρ_Ch,early(T) = B_*^{1/(1+α)} T^{(b+2)/2}` on
the `c = 1` power-law Kantowski--Sachs branch. -/
noncomputable def powerLawChaplyginEarlyDensityT (BStar α b T : ℝ) : ℝ :=
  BStar ^ (1 / (1 + α)) * T ^ ((b + 2) / 2)

/-- Definitional expansion of `powerLawChaplyginEarlyDensityT`. -/
theorem powerLawChaplyginEarlyDensityT_def (BStar α b T : ℝ) :
    powerLawChaplyginEarlyDensityT BStar α b T =
      BStar ^ (1 / (1 + α)) * T ^ ((b + 2) / 2) := by rfl

/-- Evaluation of `powerLawChaplyginEarlyDensityT`. -/
@[simp, grind =]
theorem powerLawChaplyginEarlyDensityT_apply (BStar α b T : ℝ) :
    powerLawChaplyginEarlyDensityT BStar α b T =
      BStar ^ (1 / (1 + α)) * T ^ ((b + 2) / 2) := by rfl

/-- First-order late-volume Chaplygin energy density expansion
`ρ_Ch,late(T) = A^{1/(1+α)} + (B_* / (1 + α)) A^{-α/(1+α)} T^{(1+α)(b+2)/2}` on the `c = 1`
power-law Kantowski--Sachs branch. -/
noncomputable def powerLawChaplyginLateDensityT (A BStar α b T : ℝ) : ℝ :=
  A ^ (1 / (1 + α)) +
    (BStar / (1 + α)) * A ^ (-α / (1 + α)) * T ^ ((1 + α) * (b + 2) / 2)

/-- Definitional expansion of `powerLawChaplyginLateDensityT`. -/
theorem powerLawChaplyginLateDensityT_def (A BStar α b T : ℝ) :
    powerLawChaplyginLateDensityT A BStar α b T =
      A ^ (1 / (1 + α)) +
        (BStar / (1 + α)) * A ^ (-α / (1 + α)) * T ^ ((1 + α) * (b + 2) / 2) := by rfl

/-- Evaluation of `powerLawChaplyginLateDensityT`. -/
@[simp, grind =]
theorem powerLawChaplyginLateDensityT_apply (A BStar α b T : ℝ) :
    powerLawChaplyginLateDensityT A BStar α b T =
      A ^ (1 / (1 + α)) +
        (BStar / (1 + α)) * A ^ (-α / (1 + α)) * T ^ ((1 + α) * (b + 2) / 2) := by rfl

/-- Substituting `V(T) = V_* T^{-(b+2)/2}` into `chaplyginDensityV A B α` yields
`powerLawChaplyginDensityT A B_* α b T` with `B_* = B V_*^{-(1+α)}` for `V_* > 0`, `T > 0`. -/
theorem chaplyginDensityV_powerLawVolumeOfT (A B α b : ℝ) {VStar T : ℝ}
    (hVStar : 0 < VStar) (hT : 0 < T) :
    chaplyginDensityV A B α (powerLawVolumeOfT VStar b T) =
      powerLawChaplyginDensityT A (powerLawChaplyginBStar B VStar α) α b T := by
  rw [chaplyginDensityV_def, powerLawVolumeOfT_def, powerLawChaplyginDensityT_def,
    powerLawChaplyginBStar_def,
    Real.mul_rpow hVStar.le (Real.rpow_nonneg hT.le _),
    ← Real.rpow_mul hT.le,
    show -(b + 2) / 2 * -(1 + α) = (1 + α) * (b + 2) / 2 by ring,
    mul_assoc]

/-- Pure early-volume limit `A = 0` of `powerLawChaplyginDensityT` for `B_* ≥ 0`, `T > 0`, and
`1 + α ≠ 0`. -/
theorem powerLawChaplyginDensityT_zero_A {BStar α b T : ℝ}
    (hBStar : 0 ≤ BStar) (hT : 0 < T) (hα : 1 + α ≠ 0) :
    powerLawChaplyginDensityT 0 BStar α b T =
      powerLawChaplyginEarlyDensityT BStar α b T := by
  rw [powerLawChaplyginDensityT_def, powerLawChaplyginEarlyDensityT_def, zero_add,
    Real.mul_rpow hBStar (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le]
  have hexp : (1 + α) * (b + 2) / 2 * (1 / (1 + α)) = (b + 2) / 2 := by
    field_simp [hα]
  rw [hexp]

/-- Shared asymptotic helper: if `T ^ (-p) → 0` along a filter `l` supported on `T > 0`, and
`0 < C₁` with `p * q = r`, then `(c₀ + C₁ * T ^ p) ^ q / (C₁ ^ q * T ^ r) → 1` along `l`. -/
private theorem tendsto_rpow_shifted_dominant_ratio_T {c₀ C₁ p q r : ℝ} {l : Filter ℝ}
    (hC₁ : 0 < C₁) (hpq : p * q = r) (hl_pos : ∀ᶠ T : ℝ in l, 0 < T)
    (hpow0 : Filter.Tendsto (fun T : ℝ ↦ T ^ (-p)) l (nhds 0)) :
    Filter.Tendsto (fun T : ℝ ↦ (c₀ + C₁ * T ^ p) ^ q / (C₁ ^ q * T ^ r)) l (nhds 1) := by
  have hlin : Filter.Tendsto (fun T : ℝ ↦ c₀ / C₁ * T ^ (-p) + 1) l (nhds 1) := by
    simpa using (hpow0.const_mul (c₀ / C₁)).add_const 1
  have hrpow :
      Filter.Tendsto (fun T : ℝ ↦ (c₀ / C₁ * T ^ (-p) + 1) ^ q) l (nhds ((1 : ℝ) ^ q)) :=
    (Real.continuousAt_rpow_const 1 q (Or.inl one_ne_zero)).tendsto.comp hlin
  rw [Real.one_rpow] at hrpow
  refine hrpow.congr' ?_
  filter_upwards [hl_pos, hlin.eventually (lt_mem_nhds zero_lt_one)] with T hT hpos
  have hTpow : 0 < T ^ p := Real.rpow_pos_of_pos hT _
  have hCpow : 0 < C₁ * T ^ p := mul_pos hC₁ hTpow
  have hfac : c₀ + C₁ * T ^ p = (C₁ * T ^ p) * (c₀ / C₁ * T ^ (-p) + 1) := by
    rw [Real.rpow_neg hT.le]
    field_simp [hC₁.ne', hTpow.ne']
  have hlead : (C₁ * T ^ p) ^ q = C₁ ^ q * T ^ r := by
    rw [Real.mul_rpow hC₁.le hTpow.le, ← Real.rpow_mul hT.le, hpq]
  have hlead_pos : 0 < C₁ ^ q * T ^ r :=
    mul_pos (Real.rpow_pos_of_pos hC₁ _) (Real.rpow_pos_of_pos hT _)
  rw [hfac, Real.mul_rpow hCpow.le hpos.le, hlead, mul_div_cancel_left₀ _ hlead_pos.ne']

/-- Asymptotic early-volume dustlike ratio `ρ_Ch(T) / (B_*^{1/(1+α)} T^{(b+2)/2}) → 1` as
`T → +∞` when `(1 + α)(b + 2) > 0`, `B_* > 0`, and `1 + α ≠ 0` (with `A ≠ 0` permitted). -/
theorem tendsto_powerLawChaplyginDensityT_early_ratio {A BStar α b : ℝ}
    (hBStar : 0 < BStar) (hα : 1 + α ≠ 0) (hexp : 0 < (1 + α) * (b + 2)) :
    Filter.Tendsto
      (fun T ↦ powerLawChaplyginDensityT A BStar α b T /
        powerLawChaplyginEarlyDensityT BStar α b T)
      Filter.atTop (nhds 1) := by
  have hp : 0 < (1 + α) * (b + 2) / 2 := by positivity
  have hpq : ((1 + α) * (b + 2) / 2) * (1 / (1 + α)) = (b + 2) / 2 := by field_simp [hα]
  simpa only [powerLawChaplyginDensityT_def, powerLawChaplyginEarlyDensityT_def] using
    tendsto_rpow_shifted_dominant_ratio_T (c₀ := A) hBStar hpq (Filter.eventually_gt_atTop 0)
      (tendsto_rpow_neg_atTop hp)

/-- First-order Taylor derivative of `u ↦ (A + u)^{1/(1+α)}` at `u = 0` for `A > 0` and
`1 + α ≠ 0`. -/
theorem hasDerivAt_chaplyginLateExpansion {A α : ℝ} (hA : 0 < A) (hα : 1 + α ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (A + u) ^ (1 / (1 + α)))
      ((1 / (1 + α)) * A ^ (-α / (1 + α))) 0 := by
  have hA0 : A + 0 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun u : ℝ ↦ A + u) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add A
  have h2 := h1.rpow_const (p := 1 / (1 + α)) (Or.inl hA0)
  refine h2.congr_deriv ?_
  rw [add_zero, one_mul]
  congr 2
  field_simp [hα]
  ring

/-- Little-`o` remainder bound `(A + u)^{1/(1+α)} - [A^{1/(1+α)} + (1/(1+α)) A^{-α/(1+α)} u] = o(u)`
as `u → 0` for `A > 0` and `1 + α ≠ 0`. -/
theorem isLittleO_chaplyginLateExpansion {A α : ℝ} (hA : 0 < A) (hα : 1 + α ≠ 0) :
    (fun u : ℝ ↦ (A + u) ^ (1 / (1 + α)) -
        (A ^ (1 / (1 + α)) + (1 / (1 + α)) * A ^ (-α / (1 + α)) * u)) =o[nhds 0] id := by
  have hd := (hasDerivAt_chaplyginLateExpansion hA hα).isLittleO
  refine hd.congr' (Filter.Eventually.of_forall fun u ↦ ?_) (Filter.Eventually.of_forall fun u ↦ ?_)
  · simp only [add_zero, sub_zero, smul_eq_mul]
    ring
  · simp

/-- Composed late-volume asymptotic expansion in `T`: when `A > 0`, `1 + α ≠ 0`, and
`(1 + α)(b + 2) > 0`, `ρ_Ch(T) - ρ_Ch,late(T) = o(T^{(1+α)(b+2)/2})` as `T → 0⁺`. -/
theorem isLittleO_powerLawChaplyginDensityT_sub_late {A BStar α b : ℝ}
    (hA : 0 < A) (hα : 1 + α ≠ 0) (hexp : 0 < (1 + α) * (b + 2)) :
    (fun T ↦ powerLawChaplyginDensityT A BStar α b T -
        powerLawChaplyginLateDensityT A BStar α b T) =o[nhdsWithin 0 (Set.Ioi 0)]
      fun T ↦ T ^ ((1 + α) * (b + 2) / 2) := by
  have hp : 0 < (1 + α) * (b + 2) / 2 := by positivity
  have hpow : Filter.Tendsto (fun T : ℝ ↦ T ^ ((1 + α) * (b + 2) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      tendsto_nhdsWithin_of_tendsto_nhds
        ((Real.continuousAt_rpow_const 0 ((1 + α) * (b + 2) / 2) (Or.inr hp.le)).tendsto)
  have hu : Filter.Tendsto (fun T : ℝ ↦ BStar * T ^ ((1 + α) * (b + 2) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hpow.const_mul BStar
  have hcomp := (isLittleO_chaplyginLateExpansion hA hα).comp_tendsto hu
  have hscale : (fun T : ℝ ↦ BStar * T ^ ((1 + α) * (b + 2) / 2)) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun T ↦ T ^ ((1 + α) * (b + 2) / 2) :=
    (Asymptotics.isBigO_refl _ _).const_mul_left BStar
  refine (hcomp.trans_isBigO hscale).congr' (Filter.Eventually.of_forall fun T ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Function.comp_def]
  rw [powerLawChaplyginDensityT_apply, powerLawChaplyginLateDensityT_apply]
  ring

/-- Effective modified Chaplygin constant `B_* = B V_*^{-(1 + C)(1 + α)}` on the `c = 1` power-law
Kantowski--Sachs branch. -/
noncomputable def powerLawModChaplyginBStar (C B VStar α : ℝ) : ℝ :=
  B * VStar ^ (-(1 + C) * (1 + α))

/-- Definitional expansion of `powerLawModChaplyginBStar`. -/
theorem powerLawModChaplyginBStar_def (C B VStar α : ℝ) :
    powerLawModChaplyginBStar C B VStar α = B * VStar ^ (-(1 + C) * (1 + α)) := by rfl

/-- Evaluation of `powerLawModChaplyginBStar`. -/
@[simp, grind =]
theorem powerLawModChaplyginBStar_apply (C B VStar α : ℝ) :
    powerLawModChaplyginBStar C B VStar α = B * VStar ^ (-(1 + C) * (1 + α)) := by rfl

/-- Full torsion-parameterized modified Chaplygin energy density
`ρ_MCG(T) = [A / (1 + C) + B_* T^{(1+C)(1+α)(b+2)/2}]^{1/(1+α)}` on `c = 1` power-law KS. -/
noncomputable def powerLawModChaplyginDensityT (C A BStar α b T : ℝ) : ℝ :=
  (A / (1 + C) + BStar * T ^ ((1 + C) * (1 + α) * (b + 2) / 2)) ^ (1 / (1 + α))

/-- Definitional expansion of `powerLawModChaplyginDensityT`. -/
theorem powerLawModChaplyginDensityT_def (C A BStar α b T : ℝ) :
    powerLawModChaplyginDensityT C A BStar α b T =
      (A / (1 + C) + BStar * T ^ ((1 + C) * (1 + α) * (b + 2) / 2)) ^ (1 / (1 + α)) := by rfl

/-- Evaluation of `powerLawModChaplyginDensityT`. -/
@[simp, grind =]
theorem powerLawModChaplyginDensityT_apply (C A BStar α b T : ℝ) :
    powerLawModChaplyginDensityT C A BStar α b T =
      (A / (1 + C) + BStar * T ^ ((1 + C) * (1 + α) * (b + 2) / 2)) ^ (1 / (1 + α)) := by rfl

/-- Early-volume modified Chaplygin energy density
`ρ_MCG,early(T) = B_*^{1/(1+α)} T^{(1+C)(b+2)/2}` on the `c = 1` power-law Kantowski--Sachs
branch. -/
noncomputable def powerLawModChaplyginEarlyDensityT (BStar C α b T : ℝ) : ℝ :=
  BStar ^ (1 / (1 + α)) * T ^ ((1 + C) * (b + 2) / 2)

/-- Definitional expansion of `powerLawModChaplyginEarlyDensityT`. -/
theorem powerLawModChaplyginEarlyDensityT_def (BStar C α b T : ℝ) :
    powerLawModChaplyginEarlyDensityT BStar C α b T =
      BStar ^ (1 / (1 + α)) * T ^ ((1 + C) * (b + 2) / 2) := by rfl

/-- Evaluation of `powerLawModChaplyginEarlyDensityT`. -/
@[simp, grind =]
theorem powerLawModChaplyginEarlyDensityT_apply (BStar C α b T : ℝ) :
    powerLawModChaplyginEarlyDensityT BStar C α b T =
      BStar ^ (1 / (1 + α)) * T ^ ((1 + C) * (b + 2) / 2) := by rfl

/-- Substituting `V(T) = V_* T^{-(b+2)/2}` into `modChaplyginDensityV C A B α` yields
`powerLawModChaplyginDensityT C A B_* α b T` for `V_* > 0` and `T > 0`. -/
theorem modChaplyginDensityV_powerLawVolumeOfT (C A B α b : ℝ) {VStar T : ℝ}
    (hVStar : 0 < VStar) (hT : 0 < T) :
    modChaplyginDensityV C A B α (powerLawVolumeOfT VStar b T) =
      powerLawModChaplyginDensityT C A (powerLawModChaplyginBStar C B VStar α) α b T := by
  rw [modChaplyginDensityV_def, powerLawVolumeOfT_def, powerLawModChaplyginDensityT_def,
    powerLawModChaplyginBStar_def,
    Real.mul_rpow hVStar.le (Real.rpow_nonneg hT.le _),
    ← Real.rpow_mul hT.le,
    show -(b + 2) / 2 * (-(1 + C) * (1 + α)) = (1 + C) * (1 + α) * (b + 2) / 2 by ring,
    ← mul_assoc]

/-- Substituting `V(T) = V_* T^{-(b+2)/2}` into `modChaplyginDensityV C 0 B α` at `A = 0` yields
`powerLawModChaplyginEarlyDensityT` for `V_* > 0`, `B ≥ 0`, `T > 0`, and `1 + α ≠ 0`. -/
theorem modChaplyginDensityV_zero_A_powerLawVolumeOfT (C B α b : ℝ) {VStar T : ℝ}
    (hVStar : 0 < VStar) (hB : 0 ≤ B) (hT : 0 < T) (hα : 1 + α ≠ 0) :
    modChaplyginDensityV C 0 B α (powerLawVolumeOfT VStar b T) =
      powerLawModChaplyginEarlyDensityT (B * VStar ^ (-(1 + C) * (1 + α))) C α b T := by
  rw [modChaplyginDensityV_def, powerLawVolumeOfT_def, powerLawModChaplyginEarlyDensityT_def,
    zero_div, zero_add,
    Real.mul_rpow hVStar.le (Real.rpow_nonneg hT.le _),
    ← mul_assoc,
    Real.mul_rpow (mul_nonneg hB (Real.rpow_nonneg hVStar.le _))
      (Real.rpow_nonneg (Real.rpow_nonneg hT.le _) _),
    ← Real.rpow_mul hT.le, ← Real.rpow_mul hT.le]
  congr 2
  field_simp [hα]

/-- Asymptotic early-volume MCG ratio `ρ_MCG(T) / (B_*^{1/(1+α)} T^{(1+C)(b+2)/2}) → 1` as
`T → +∞` with `A ≠ 0` permitted when `B_* > 0`, `1 + α ≠ 0`, and `(1+C)(1+α)(b+2) > 0`. -/
theorem tendsto_powerLawModChaplyginDensityT_early_ratio_atTop {C A BStar α b : ℝ}
    (hBStar : 0 < BStar) (hα : 1 + α ≠ 0) (hexp : 0 < (1 + C) * (1 + α) * (b + 2)) :
    Filter.Tendsto
      (fun T ↦ powerLawModChaplyginDensityT C A BStar α b T /
        powerLawModChaplyginEarlyDensityT BStar C α b T)
      Filter.atTop (nhds 1) := by
  have hp : 0 < (1 + C) * (1 + α) * (b + 2) / 2 := by positivity
  have hpq :
      ((1 + C) * (1 + α) * (b + 2) / 2) * (1 / (1 + α)) = (1 + C) * (b + 2) / 2 := by
    field_simp [hα]
  simpa only [powerLawModChaplyginDensityT_def, powerLawModChaplyginEarlyDensityT_def] using
    tendsto_rpow_shifted_dominant_ratio_T (c₀ := A / (1 + C)) hBStar hpq
      (Filter.eventually_gt_atTop 0) (tendsto_rpow_neg_atTop hp)

/-- Asymptotic early-volume MCG ratio `ρ_MCG(T) / (B_*^{1/(1+α)} T^{(1+C)(b+2)/2}) → 1` as
`T → 0⁺` with `A ≠ 0` permitted when `B_* > 0`, `1 + α ≠ 0`, and `(1+C)(1+α)(b+2) < 0`. -/
theorem tendsto_powerLawModChaplyginDensityT_early_ratio_within {C A BStar α b : ℝ}
    (hBStar : 0 < BStar) (hα : 1 + α ≠ 0) (hexp : (1 + C) * (1 + α) * (b + 2) < 0) :
    Filter.Tendsto
      (fun T ↦ powerLawModChaplyginDensityT C A BStar α b T /
        powerLawModChaplyginEarlyDensityT BStar C α b T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hnegp : 0 < -((1 + C) * (1 + α) * (b + 2) / 2) := by linarith
  have hpq :
      ((1 + C) * (1 + α) * (b + 2) / 2) * (1 / (1 + α)) = (1 + C) * (b + 2) / 2 := by
    field_simp [hα]
  have hpow0 :
      Filter.Tendsto (fun T : ℝ ↦ T ^ (-((1 + C) * (1 + α) * (b + 2) / 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Real.zero_rpow hnegp.ne'] using
      tendsto_nhdsWithin_of_tendsto_nhds
        ((Real.continuousAt_rpow_const 0 _ (Or.inr hnegp.le)).tendsto)
  refine (tendsto_rpow_shifted_dominant_ratio_T (c₀ := A / (1 + C)) hBStar hpq
    self_mem_nhdsWithin hpow0).congr (fun T ↦ ?_)
  rw [powerLawModChaplyginDensityT_def, powerLawModChaplyginEarlyDensityT_def]

/-! ### Subsection 4.3: Torsion-Parameterized Polytropic and Barotropic Densities -/

/-- Effective polytropic integration constant `C_* = C V_*^{1 - Γ}` on the `c = 1` power-law
Kantowski--Sachs branch. -/
noncomputable def powerLawPolytropicCStar (C VStar Γ : ℝ) : ℝ :=
  C * VStar ^ (1 - Γ)

/-- Definitional expansion of `powerLawPolytropicCStar`. -/
theorem powerLawPolytropicCStar_def (C VStar Γ : ℝ) :
    powerLawPolytropicCStar C VStar Γ = C * VStar ^ (1 - Γ) := by rfl

/-- Evaluation of `powerLawPolytropicCStar`. -/
@[simp, grind =]
theorem powerLawPolytropicCStar_apply (C VStar Γ : ℝ) :
    powerLawPolytropicCStar C VStar Γ = C * VStar ^ (1 - Γ) := by rfl

/-- Torsion-parameterized polytropic energy density
`ρ_poly(T) = [C_* T^{(Γ-1)(b+2)/2} - K]^{1/(Γ-1)}` on the `c = 1` power-law Kantowski--Sachs
branch. -/
noncomputable def powerLawPolytropicDensityT (CStar K Γ b T : ℝ) : ℝ :=
  (CStar * T ^ ((Γ - 1) * (b + 2) / 2) - K) ^ (1 / (Γ - 1))

/-- Definitional expansion of `powerLawPolytropicDensityT`. -/
theorem powerLawPolytropicDensityT_def (CStar K Γ b T : ℝ) :
    powerLawPolytropicDensityT CStar K Γ b T =
      (CStar * T ^ ((Γ - 1) * (b + 2) / 2) - K) ^ (1 / (Γ - 1)) := by rfl

/-- Evaluation of `powerLawPolytropicDensityT`. -/
@[simp, grind =]
theorem powerLawPolytropicDensityT_apply (CStar K Γ b T : ℝ) :
    powerLawPolytropicDensityT CStar K Γ b T =
      (CStar * T ^ ((Γ - 1) * (b + 2) / 2) - K) ^ (1 / (Γ - 1)) := by rfl

/-- Substituting `V(T) = V_* T^{-(b+2)/2}` into `polytropicDensityV C K Γ` yields
`powerLawPolytropicDensityT C_* K Γ b T` with `C_* = C V_*^{1-Γ}` for `V_* > 0`, `T > 0`. -/
theorem polytropicDensityV_powerLawVolumeOfT (C K Γ b : ℝ) {VStar T : ℝ}
    (hVStar : 0 < VStar) (hT : 0 < T) :
    polytropicDensityV C K Γ (powerLawVolumeOfT VStar b T) =
      powerLawPolytropicDensityT (powerLawPolytropicCStar C VStar Γ) K Γ b T := by
  rw [polytropicDensityV_def, powerLawVolumeOfT_def, powerLawPolytropicDensityT_def,
    powerLawPolytropicCStar_def,
    Real.mul_rpow hVStar.le (Real.rpow_nonneg hT.le _),
    ← Real.rpow_mul hT.le,
    show -(b + 2) / 2 * (1 - Γ) = (Γ - 1) * (b + 2) / 2 by ring,
    mul_assoc]

/-- Substituting `V(T) = V_* T^{-(b+2)/2}` into the sign-corrected conservation profile
`polytropicDensityV C K (2 - Γ)` evaluates to `powerLawPolytropicDensityT (C V_*^{Γ-1}) K (2 - Γ)`
for `V_* > 0` and `T > 0`. -/
theorem polytropicDensityV_two_sub_powerLawVolumeOfT (C K Γ b : ℝ) {VStar T : ℝ}
    (hVStar : 0 < VStar) (hT : 0 < T) :
    polytropicDensityV C K (2 - Γ) (powerLawVolumeOfT VStar b T) =
      powerLawPolytropicDensityT (powerLawPolytropicCStar C VStar (2 - Γ)) K (2 - Γ) b T :=
  polytropicDensityV_powerLawVolumeOfT C K (2 - Γ) b hVStar hT

/-- On `C_* T^{(Γ-1)(b+2)/2} - K > 0`, `powerLawPolytropicDensityT` is strictly positive. -/
theorem powerLawPolytropicDensityT_pos {CStar K Γ b T : ℝ}
    (hbranch : 0 < CStar * T ^ ((Γ - 1) * (b + 2) / 2) - K) :
    0 < powerLawPolytropicDensityT CStar K Γ b T := by
  rw [powerLawPolytropicDensityT_def]
  exact Real.rpow_pos_of_pos hbranch (1 / (Γ - 1))

/-- When `1 / (Γ - 1) = (m : ℝ)`, `powerLawPolytropicDensityT C_* K Γ b T` reduces to an integer
power without requiring positivity of `C_* T^{(Γ-1)(b+2)/2} - K`. -/
theorem powerLawPolytropicDensityT_intCast {CStar K Γ b T : ℝ} {m : ℤ}
    (hm : 1 / (Γ - 1) = (m : ℝ)) :
    powerLawPolytropicDensityT CStar K Γ b T =
      (CStar * T ^ ((Γ - 1) * (b + 2) / 2) - K) ^ m := by
  rw [powerLawPolytropicDensityT_def, hm, Real.rpow_intCast]

/-- Dominant high-density polytropic energy density
`ρ_poly,dom(T) = C_*^{1/(Γ-1)} T^{(b+2)/2}` on the `c = 1` power-law Kantowski--Sachs branch. -/
noncomputable def powerLawPolytropicDominantDensityT (CStar Γ b T : ℝ) : ℝ :=
  CStar ^ (1 / (Γ - 1)) * T ^ ((b + 2) / 2)

/-- Definitional expansion of `powerLawPolytropicDominantDensityT`. -/
theorem powerLawPolytropicDominantDensityT_def (CStar Γ b T : ℝ) :
    powerLawPolytropicDominantDensityT CStar Γ b T =
      CStar ^ (1 / (Γ - 1)) * T ^ ((b + 2) / 2) := by rfl

/-- Evaluation of `powerLawPolytropicDominantDensityT`. -/
@[simp, grind =]
theorem powerLawPolytropicDominantDensityT_apply (CStar Γ b T : ℝ) :
    powerLawPolytropicDominantDensityT CStar Γ b T =
      CStar ^ (1 / (Γ - 1)) * T ^ ((b + 2) / 2) := by rfl

/-- Dominant high-density limit `K = 0` of `powerLawPolytropicDensityT` for `C_* ≥ 0`, `T > 0`,
and `Γ - 1 ≠ 0`. -/
theorem powerLawPolytropicDensityT_zero_K {CStar Γ b T : ℝ}
    (hCStar : 0 ≤ CStar) (hT : 0 < T) (hΓ : Γ - 1 ≠ 0) :
    powerLawPolytropicDensityT CStar 0 Γ b T =
      powerLawPolytropicDominantDensityT CStar Γ b T := by
  rw [powerLawPolytropicDensityT_def, powerLawPolytropicDominantDensityT_def, sub_zero,
    Real.mul_rpow hCStar (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le]
  have hexp : (Γ - 1) * (b + 2) / 2 * (1 / (Γ - 1)) = (b + 2) / 2 := by
    field_simp [hΓ]
  rw [hexp]

/-- Dominant-branch asymptotic ratio `ρ_poly,rep(T) / (C_*^{1/(1-Γ)} T^{(b+2)/2}) → 1` as
`T → +∞` with `K ≠ 0` permitted on the repaired `(2 - Γ)` polytropic profile when `C_* > 0`,
`1 - Γ ≠ 0`, and `(1 - Γ)(b + 2) > 0`. -/
theorem tendsto_powerLawPolytropicDensityT_two_sub_dominant_ratio_atTop {CStar K Γ b : ℝ}
    (hCStar : 0 < CStar) (hΓ : 1 - Γ ≠ 0) (hexp : 0 < (1 - Γ) * (b + 2)) :
    Filter.Tendsto
      (fun T ↦ powerLawPolytropicDensityT CStar K (2 - Γ) b T /
        powerLawPolytropicDominantDensityT CStar (2 - Γ) b T)
      Filter.atTop (nhds 1) := by
  have hΓ' : 2 - Γ - 1 ≠ 0 := by intro h; apply hΓ; linarith
  have hp : 0 < (2 - Γ - 1) * (b + 2) / 2 := by
    have hpeq : (2 - Γ - 1) * (b + 2) / 2 = (1 - Γ) * (b + 2) / 2 := by ring
    rw [hpeq]
    positivity
  have hpq : ((2 - Γ - 1) * (b + 2) / 2) * (1 / (2 - Γ - 1)) = (b + 2) / 2 := by
    field_simp [hΓ']
  refine (tendsto_rpow_shifted_dominant_ratio_T (c₀ := -K) hCStar hpq
    (Filter.eventually_gt_atTop 0) (tendsto_rpow_neg_atTop hp)).congr (fun T ↦ ?_)
  rw [powerLawPolytropicDensityT_def, powerLawPolytropicDominantDensityT_def, neg_add_eq_sub]

/-- Dominant-branch asymptotic ratio `ρ_poly,rep(T) / (C_*^{1/(1-Γ)} T^{(b+2)/2}) → 1` as
`T → 0⁺` with `K ≠ 0` permitted on the repaired `(2 - Γ)` polytropic profile when `C_* > 0`,
`1 - Γ ≠ 0`, and `(1 - Γ)(b + 2) < 0`. -/
theorem tendsto_powerLawPolytropicDensityT_two_sub_dominant_ratio_within {CStar K Γ b : ℝ}
    (hCStar : 0 < CStar) (hΓ : 1 - Γ ≠ 0) (hexp : (1 - Γ) * (b + 2) < 0) :
    Filter.Tendsto
      (fun T ↦ powerLawPolytropicDensityT CStar K (2 - Γ) b T /
        powerLawPolytropicDominantDensityT CStar (2 - Γ) b T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hΓ' : 2 - Γ - 1 ≠ 0 := by intro h; apply hΓ; linarith
  have hnegp : 0 < -((2 - Γ - 1) * (b + 2) / 2) := by
    have hpeq : (2 - Γ - 1) * (b + 2) / 2 = (1 - Γ) * (b + 2) / 2 := by ring
    linarith
  have hpq : ((2 - Γ - 1) * (b + 2) / 2) * (1 / (2 - Γ - 1)) = (b + 2) / 2 := by
    field_simp [hΓ']
  have hpow0 :
      Filter.Tendsto (fun T : ℝ ↦ T ^ (-((2 - Γ - 1) * (b + 2) / 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Real.zero_rpow hnegp.ne'] using
      tendsto_nhdsWithin_of_tendsto_nhds
        ((Real.continuousAt_rpow_const 0 _ (Or.inr hnegp.le)).tendsto)
  refine (tendsto_rpow_shifted_dominant_ratio_T (c₀ := -K) hCStar hpq
    self_mem_nhdsWithin hpow0).congr (fun T ↦ ?_)
  rw [powerLawPolytropicDensityT_def, powerLawPolytropicDominantDensityT_def, neg_add_eq_sub]

/-- Effective barotropic density scale `ρ_* = ρ₀ V_*^{-(1 + K)}` on the `c = 1` power-law
Kantowski--Sachs branch. -/
noncomputable def powerLawBarotropicRhoStar (ρ₀ VStar K : ℝ) : ℝ :=
  ρ₀ * VStar ^ (-(1 + K))

/-- Definitional expansion of `powerLawBarotropicRhoStar`. -/
theorem powerLawBarotropicRhoStar_def (ρ₀ VStar K : ℝ) :
    powerLawBarotropicRhoStar ρ₀ VStar K = ρ₀ * VStar ^ (-(1 + K)) := by rfl

/-- Evaluation of `powerLawBarotropicRhoStar`. -/
@[simp, grind =]
theorem powerLawBarotropicRhoStar_apply (ρ₀ VStar K : ℝ) :
    powerLawBarotropicRhoStar ρ₀ VStar K = ρ₀ * VStar ^ (-(1 + K)) := by rfl

/-- Torsion-parameterized energy density `ρ(T) = ρ_* T^{(1+K)(b+2)/2}` in the linear barotropic
limit `p = K ρ` on the `c = 1` power-law Kantowski--Sachs branch. -/
noncomputable def powerLawBarotropicDensityT (ρStar K b T : ℝ) : ℝ :=
  ρStar * T ^ ((1 + K) * (b + 2) / 2)

/-- Definitional expansion of `powerLawBarotropicDensityT`. -/
theorem powerLawBarotropicDensityT_def (ρStar K b T : ℝ) :
    powerLawBarotropicDensityT ρStar K b T =
      ρStar * T ^ ((1 + K) * (b + 2) / 2) := by rfl

/-- Evaluation of `powerLawBarotropicDensityT`. -/
@[simp, grind =]
theorem powerLawBarotropicDensityT_apply (ρStar K b T : ℝ) :
    powerLawBarotropicDensityT ρStar K b T =
      ρStar * T ^ ((1 + K) * (b + 2) / 2) := by rfl

/-- Substituting `V(T) = V_* T^{-(b+2)/2}` into `barotropicDensityV ρ₀ K` yields
`powerLawBarotropicDensityT ρ_* K b T` with `ρ_* = ρ₀ V_*^{-(1+K)}` for `V_* > 0`, `T > 0`. -/
theorem barotropicDensityV_powerLawVolumeOfT (ρ₀ K b : ℝ) {VStar T : ℝ}
    (hVStar : 0 < VStar) (hT : 0 < T) :
    barotropicDensityV ρ₀ K (powerLawVolumeOfT VStar b T) =
      powerLawBarotropicDensityT (powerLawBarotropicRhoStar ρ₀ VStar K) K b T := by
  rw [barotropicDensityV_def, powerLawVolumeOfT_def, powerLawBarotropicDensityT_def,
    powerLawBarotropicRhoStar_def,
    Real.mul_rpow hVStar.le (Real.rpow_nonneg hT.le _),
    ← Real.rpow_mul hT.le,
    show -(b + 2) / 2 * -(1 + K) = (1 + K) * (b + 2) / 2 by ring,
    mul_assoc]

/-! ### Exact `c = 1` Power-Law Kantowski--Sachs Field Equations and Universal Disproofs -/

/-- Helper computing `(d²/dt² (b₀ t^b)) / (b₀ t^b) = b (b - 1) / t²` for `b₀ ≠ 0` and `t > 0`. -/
private lemma deriv_deriv_div_powerLawScale {b₀ b t : ℝ} (hb₀ : b₀ ≠ 0) (ht : 0 < t) :
    deriv (deriv (powerLawScale b₀ b)) t / powerLawScale b₀ b t = b * (b - 1) / t ^ 2 := by
  have h_ev : deriv (powerLawScale b₀ b) =ᶠ[nhds t] fun s ↦ b₀ * b * s ^ (b - 1) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact deriv_powerLawScale b₀ b hs
  have hd : HasDerivAt (fun s : ℝ ↦ b₀ * b * s ^ (b - 1))
      (b₀ * b * ((b - 1) * t ^ (b - 1 - 1))) t :=
    ((Real.hasDerivAt_rpow_const (x := t) (p := b - 1) (Or.inl ht.ne')).const_mul (b₀ * b))
  have hd2 : deriv (deriv (powerLawScale b₀ b)) t = b₀ * b * (b - 1) * t ^ (b - 2) := by
    rw [h_ev.deriv_eq, hd.deriv]
    rw [show b - 1 - 1 = b - 2 by ring]
    ring
  rw [hd2, powerLawScale_def]
  have hsplit : t ^ b = t ^ (b - 2) * t ^ 2 := by
    rw [← Real.rpow_two t, ← Real.rpow_add ht, sub_add_cancel]
  have htb : t ^ (b - 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  rw [hsplit]
  field_simp [hb₀, htb, ht.ne']

/-- Helper computing `dT/dt = -2 T_* / t³` on the `c = 1` power-law branch for `t > 0`. -/
private lemma deriv_ksTorsionScalar_powerLawScale_one {b₀ c₀ b t : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (ht : 0 < t) :
    deriv (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1)) t =
      -2 * powerLawTStar b c₀ / t ^ 3 := by
  have h_ev : ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) =ᶠ[nhds t]
      fun s ↦ powerLawTStar b c₀ * (s ^ 2)⁻¹ := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [ksTorsionScalar_powerLawScale_one b hb₀ hc₀ hs, div_eq_mul_inv]
  have hd : HasDerivAt (fun s : ℝ ↦ powerLawTStar b c₀ * (s ^ 2)⁻¹)
      (-2 * powerLawTStar b c₀ / t ^ 3) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by ring)
    refine ((hp.inv (pow_ne_zero 2 ht.ne')).const_mul (powerLawTStar b c₀)).congr_deriv ?_
    field_simp [ht.ne']
  rw [h_ev.deriv_eq, hd.deriv]

/-- Exact evaluation of the energy density field equation right-hand side `ksDensityFieldRHS`
(Eq. (16)) on the `c = 1` power-law KS ansatz when `T_* ≠ 0`: it is a **first-order** ODE
`-(1/2) F(T) + (2(1 + 2b)/T_*) T F_T(T)` with zero `F_{TT}` term. -/
theorem ksDensityFieldRHS_powerLaw_one (F : ℝ → ℝ) {b₀ c₀ b t : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hTStar : powerLawTStar b c₀ ≠ 0) (ht : 0 < t) :
    ksDensityFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t =
      -(1 / 2) * F (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) +
        (2 * (1 + 2 * b) / powerLawTStar b c₀) *
          ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t *
          deriv F (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) := by
  rw [ksDensityFieldRHS_simplified, hubbleRate_powerLawScale hb₀ ht,
    hubbleRate_powerLawScale hc₀ ht, ksTorsionScalar_powerLawScale_one b hb₀ hc₀ ht]
  field_simp [hTStar, ht.ne']

/-- Exact evaluation of the radial pressure field equation right-hand side
`ksRadialPressureFieldRHS` (Eq. (17)) on the `c = 1` power-law KS ansatz when `T_* ≠ 0`:
`RHS₁₇ = (1/2) F(T) - (2(1 + b)/T_*) T F_T(T) + (4/T_*) T² F_{TT}(T)`. -/
theorem ksRadialPressureFieldRHS_powerLaw_one (F : ℝ → ℝ) {b₀ c₀ b t : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hTStar : powerLawTStar b c₀ ≠ 0) (ht : 0 < t) :
    ksRadialPressureFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t =
      (1 / 2) * F (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) -
        (2 * (1 + b) / powerLawTStar b c₀) *
          ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t *
          deriv F (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) +
        (4 / powerLawTStar b c₀) *
          (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) ^ 2 *
          deriv (deriv F) (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) := by
  have hdd3 : deriv (deriv (powerLawScale c₀ 1)) t / powerLawScale c₀ 1 t = 0 := by
    rw [deriv_deriv_div_powerLawScale hc₀ ht]
    ring
  have hT := ksTorsionScalar_powerLawScale_one b hb₀ hc₀ ht
  have hdT := deriv_ksTorsionScalar_powerLawScale_one (b := b) hb₀ hc₀ ht
  have hA3 : powerLawScale c₀ 1 t = c₀ * t := by
    rw [powerLawScale_def, Real.rpow_one]
  have hc₀inv : c₀ ^ 2 * c₀⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hc₀, one_pow]
  have hTStar_eq : powerLawTStar b c₀ = 2 * (1 + 2 * b) - 2 * c₀⁻¹ ^ 2 := by
    rw [powerLawTStar_def, div_eq_mul_inv, inv_pow]
  rw [ksRadialPressureFieldRHS_def, hdd3, hubbleRate_powerLawScale hc₀ ht, hdT, hT, hA3]
  generalize deriv (deriv F) (powerLawTStar b c₀ / t ^ 2) = ddFT
  generalize deriv F (powerLawTStar b c₀ / t ^ 2) = dFT
  generalize F (powerLawTStar b c₀ / t ^ 2) = FT
  field_simp [hc₀, hTStar, ht.ne']
  rw [hTStar_eq]
  linear_combination (2 * t ^ 2 * dFT) * hc₀inv

/-- Exact evaluation of the angular pressure field equation right-hand side
`ksAngularPressureFieldRHS` (Eq. (18)) on the `c = 1` power-law KS ansatz when `T_* ≠ 0`:
`RHS₁₈ = (1/2) F(T) - (((1+b)² - 1/c₀²)/T_*) T F_T(T) + (2(1+b)/T_*) T² F_{TT}(T)`. -/
theorem ksAngularPressureFieldRHS_powerLaw_one (F : ℝ → ℝ) {b₀ c₀ b t : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hTStar : powerLawTStar b c₀ ≠ 0) (ht : 0 < t) :
    ksAngularPressureFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t =
      (1 / 2) * F (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) -
        (((1 + b) ^ 2 - 1 / c₀ ^ 2) / powerLawTStar b c₀) *
          ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t *
          deriv F (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) +
        (2 * (1 + b) / powerLawTStar b c₀) *
          (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) ^ 2 *
          deriv (deriv F) (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) := by
  have hdd2 : deriv (deriv (powerLawScale b₀ b)) t / powerLawScale b₀ b t = b * (b - 1) / t ^ 2 :=
    deriv_deriv_div_powerLawScale hb₀ ht
  have hdd3 : deriv (deriv (powerLawScale c₀ 1)) t / powerLawScale c₀ 1 t = 0 := by
    rw [deriv_deriv_div_powerLawScale hc₀ ht]
    ring
  have hT := ksTorsionScalar_powerLawScale_one b hb₀ hc₀ ht
  have hdT := deriv_ksTorsionScalar_powerLawScale_one (b := b) hb₀ hc₀ ht
  have hc₀inv : c₀ ^ 2 * c₀⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hc₀, one_pow]
  have hTStar_eq : powerLawTStar b c₀ = 2 * (1 + 2 * b) - 2 * c₀⁻¹ ^ 2 := by
    rw [powerLawTStar_def, div_eq_mul_inv, inv_pow]
  rw [ksAngularPressureFieldRHS_def, hdd2, hdd3, hubbleRate_powerLawScale hb₀ ht,
    hubbleRate_powerLawScale hc₀ ht, hdT, hT]
  generalize deriv (deriv F) (powerLawTStar b c₀ / t ^ 2) = ddFT
  generalize deriv F (powerLawTStar b c₀ / t ^ 2) = dFT
  generalize F (powerLawTStar b c₀ / t ^ 2) = FT
  field_simp [hc₀, hTStar, ht.ne']
  rw [hTStar_eq]
  linear_combination (2 * t ^ 2 * dFT) * hc₀inv

/-- Exact reduced second-order Cauchy--Euler identity on the `c = 1` power-law KS branch:
`(T_*/4)(RHS₁₆ + RHS₁₇) = cauchyEulerOp (b/2) 0 F T`, with `γ₀ = 0` identically, `γ₁ = b/2`,
and matter source `(T_*/4) κ (ρ + p_r)` rather than `κ ρ`. -/
theorem ks_reduced_cauchyEuler_powerLaw_one (F : ℝ → ℝ) {b₀ c₀ b t : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hTStar : powerLawTStar b c₀ ≠ 0) (ht : 0 < t) :
    (powerLawTStar b c₀ / 4) *
        (ksDensityFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t +
          ksRadialPressureFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t) =
      cauchyEulerOp (b / 2) 0 F (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) := by
  rw [ksDensityFieldRHS_powerLaw_one F hb₀ hc₀ hTStar ht,
    ksRadialPressureFieldRHS_powerLaw_one F hb₀ hc₀ hTStar ht, cauchyEulerOp_def]
  field_simp [hTStar]
  ring

/-- Helper: linear independence of two distinct real powers `T^{m₁}` and `T^{m₂}` on `(0, ∞)`. -/
private lemma eq_zero_of_const_mul_rpow_add_eq_zero {c₁ c₂ m₁ m₂ : ℝ} (hm : m₁ ≠ m₂)
    (h : ∀ T : ℝ, 0 < T → c₁ * T ^ m₁ + c₂ * T ^ m₂ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have h1 := h 1 one_pos
  have h2 := h 2 (by norm_num)
  rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one] at h1
  have hc2 : c₂ = -c₁ := by linarith
  rw [hc2] at h2
  have hdiff : c₁ * ((2 : ℝ) ^ m₁ - (2 : ℝ) ^ m₂) = 0 := by linarith
  have hne : (2 : ℝ) ^ m₁ - (2 : ℝ) ^ m₂ ≠ 0 := by
    intro heq
    have hpow : (2 : ℝ) ^ m₁ = (2 : ℝ) ^ m₂ := sub_eq_zero.mp heq
    have hinj : m₁ = m₂ := (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective hpow
    exact hm hinj
  have hc1 : c₁ = 0 := (mul_eq_zero.mp hdiff).resolve_right hne
  exact ⟨hc1, by linarith⟩

/-- Sound homogeneous exponent `m_hom = T_* / (4 (1 + 2b))` of the first-order `c = 1` power-law
density ODE `-(1/2) F + (2(1 + 2b)/T_*) T F_T = 0`. -/
noncomputable def powerLawFirstOrderHomExp (b c₀ : ℝ) : ℝ :=
  powerLawTStar b c₀ / (4 * (1 + 2 * b))

/-- Definitional expansion of `powerLawFirstOrderHomExp`. -/
theorem powerLawFirstOrderHomExp_def (b c₀ : ℝ) :
    powerLawFirstOrderHomExp b c₀ = powerLawTStar b c₀ / (4 * (1 + 2 * b)) := by rfl

/-- Evaluation of `powerLawFirstOrderHomExp`. -/
@[simp, grind =]
theorem powerLawFirstOrderHomExp_apply (b c₀ : ℝ) :
    powerLawFirstOrderHomExp b c₀ = powerLawTStar b c₀ / (4 * (1 + 2 * b)) := by rfl

/-- Particular power-law solution `λ_s T^s` of the genuine first-order `c = 1` power-law KS
density equation `ksDensityFieldRHS F A₂ A₃ t = κ ρ_s T^s`. -/
noncomputable def powerLawFirstOrderParticularF (κ ρ_s b c₀ s T : ℝ) : ℝ :=
  (κ * ρ_s / (-(1 / 2) + 2 * (1 + 2 * b) * s / powerLawTStar b c₀)) * T ^ s

/-- Definitional expansion of `powerLawFirstOrderParticularF`. -/
theorem powerLawFirstOrderParticularF_def (κ ρ_s b c₀ s T : ℝ) :
    powerLawFirstOrderParticularF κ ρ_s b c₀ s T =
      (κ * ρ_s / (-(1 / 2) + 2 * (1 + 2 * b) * s / powerLawTStar b c₀)) * T ^ s := by rfl

/-- Evaluation of `powerLawFirstOrderParticularF`. -/
@[simp, grind =]
theorem powerLawFirstOrderParticularF_apply (κ ρ_s b c₀ s T : ℝ) :
    powerLawFirstOrderParticularF κ ρ_s b c₀ s T =
      (κ * ρ_s / (-(1 / 2) + 2 * (1 + 2 * b) * s / powerLawTStar b c₀)) * T ^ s := by rfl

/-- Exact solution of the first-order `c = 1` power-law KS density field equation
(`RHS₁₆ = κ ρ_s T^s`) for `F(T) = C₀ T^{T_*/(4(1+2b))} + λ_s T^s` when `T_* > 0`, `1 + 2 b ≠ 0`,
and `s ≠ m_hom`. -/
theorem ksDensityFieldRHS_powerLaw_one_firstOrder
    {C₀ κ ρ_s b₀ c₀ b s t : ℝ} (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0)
    (hTStar : 0 < powerLawTStar b c₀) (hb : 1 + 2 * b ≠ 0)
    (hs : -(1 / 2) + 2 * (1 + 2 * b) * s / powerLawTStar b c₀ ≠ 0) (ht : 0 < t) :
    let F : ℝ → ℝ := fun T ↦
      C₀ * T ^ powerLawFirstOrderHomExp b c₀ + powerLawFirstOrderParticularF κ ρ_s b c₀ s T
    ksDensityFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t =
      κ * ρ_s * (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) ^ s := by
  intro F
  set T := ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t
  have hTpos : 0 < T := by
    rw [show T = powerLawTStar b c₀ / t ^ 2 from
      ksTorsionScalar_powerLawScale_one b hb₀ hc₀ ht]
    exact div_pos hTStar (sq_pos_of_pos ht)
  set lam := κ * ρ_s / (-(1 / 2) + 2 * (1 + 2 * b) * s / powerLawTStar b c₀)
  have hd1 : HasDerivAt (fun x : ℝ ↦ C₀ * x ^ powerLawFirstOrderHomExp b c₀)
      (C₀ * (powerLawFirstOrderHomExp b c₀ * T ^ (powerLawFirstOrderHomExp b c₀ - 1))) T :=
    (Real.hasDerivAt_rpow_const (x := T) (p := powerLawFirstOrderHomExp b c₀)
      (Or.inl hTpos.ne')).const_mul C₀
  have hd2 : HasDerivAt (fun x : ℝ ↦ lam * x ^ s) (lam * (s * T ^ (s - 1))) T :=
    (Real.hasDerivAt_rpow_const (x := T) (p := s) (Or.inl hTpos.ne')).const_mul lam
  have hdF : deriv F T =
      C₀ * (powerLawFirstOrderHomExp b c₀ * T ^ (powerLawFirstOrderHomExp b c₀ - 1)) +
        lam * (s * T ^ (s - 1)) := by
    have hfun : F = fun x : ℝ ↦ C₀ * x ^ powerLawFirstOrderHomExp b c₀ + lam * x ^ s := by
      ext x
      simp [F, lam]
    rw [hfun]
    exact (hd1.add hd2).deriv
  rw [ksDensityFieldRHS_powerLaw_one F hb₀ hc₀ hTStar.ne' ht, hdF]
  have hhom_pow : T * T ^ (powerLawFirstOrderHomExp b c₀ - 1) =
      T ^ powerLawFirstOrderHomExp b c₀ := by
    calc T * T ^ (powerLawFirstOrderHomExp b c₀ - 1)
        = T ^ (1 : ℝ) * T ^ (powerLawFirstOrderHomExp b c₀ - 1) := by rw [Real.rpow_one]
      _ = T ^ powerLawFirstOrderHomExp b c₀ := by rw [← Real.rpow_add hTpos, add_sub_cancel]
  have hs_pow : T * T ^ (s - 1) = T ^ s := by
    calc T * T ^ (s - 1) = T ^ (1 : ℝ) * T ^ (s - 1) := by rw [Real.rpow_one]
      _ = T ^ s := by rw [← Real.rpow_add hTpos, add_sub_cancel]
  dsimp only [F]
  rw [powerLawFirstOrderParticularF_def]
  calc
    -(1 / 2) * (C₀ * T ^ powerLawFirstOrderHomExp b c₀ + lam * T ^ s) +
        2 * (1 + 2 * b) / powerLawTStar b c₀ * T *
          (C₀ * (powerLawFirstOrderHomExp b c₀ * T ^ (powerLawFirstOrderHomExp b c₀ - 1)) +
            lam * (s * T ^ (s - 1)))
      = C₀ * (-(1 / 2) * T ^ powerLawFirstOrderHomExp b c₀ +
          2 * (1 + 2 * b) / powerLawTStar b c₀ * powerLawFirstOrderHomExp b c₀ *
            (T * T ^ (powerLawFirstOrderHomExp b c₀ - 1))) +
          lam * (-(1 / 2) * T ^ s +
            2 * (1 + 2 * b) * s / powerLawTStar b c₀ * (T * T ^ (s - 1))) := by ring
    _ = C₀ * (-(1 / 2) + 2 * (1 + 2 * b) / powerLawTStar b c₀ * powerLawFirstOrderHomExp b c₀) *
          T ^ powerLawFirstOrderHomExp b c₀ +
          lam * (-(1 / 2) + 2 * (1 + 2 * b) * s / powerLawTStar b c₀) * T ^ s := by
        rw [hhom_pow, hs_pow]
        ring
    _ = κ * ρ_s * T ^ s := by
        rw [powerLawFirstOrderHomExp_def]
        have hkill : -(1 / 2) +
            2 * (1 + 2 * b) / powerLawTStar b c₀ *
              (powerLawTStar b c₀ / (4 * (1 + 2 * b))) = 0 := by
          field_simp [hTStar.ne', hb]
          ring
        rw [hkill, mul_zero, zero_mul, zero_add]
        dsimp [lam]
        rw [div_mul_cancel₀ _ hs]

/-! ### Exact Coupled `c = 1` Chaplygin & MCG All-3-KS Solutions and Universal Disproofs -/

/-- Exact all-3-KS isotropic generalized Chaplygin (`α = 0`) solution on the `c = 1` anisotropic
(`b = 2 ≠ c = 1`) power-law branch: `A₂(t) = t²`, `A₃(t) = t`, `κ = 1`, `A = 1`, `B = 1`,
`F(T) = -2 + T²/128`. On all `t > 0`, it satisfies `RHS₁₆ = ρ`, `RHS₁₇ = RHS₁₈ = p`, fluid
conservation `IsKSFluidConservedOn`, and `F_T > 0`, `F_{TT} > 0`. -/
theorem ks_powerLaw_chaplygin_exact_solution :
    let F : ℝ → ℝ := fun T ↦ -2 + T ^ 2 / 128
    let A₂ : ℝ → ℝ := powerLawScale 1 2
    let A₃ : ℝ → ℝ := powerLawScale 1 1
    let ρ : ℝ → ℝ := fun t ↦ chaplyginDensityV 1 1 0 (ksVolume A₂ A₃ t)
    ContDiff ℝ 2 F ∧ ContDiff ℝ 2 A₂ ∧ ContDiff ℝ 2 A₃ ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), 0 < A₂ t ∧ 0 < A₃ t ∧ 0 < ρ t ∧
        0 < ksTorsionScalar A₂ A₃ t ∧
        1 * ρ t = ksDensityFieldRHS F A₂ A₃ t ∧
        1 * chaplyginPressure 1 0 (ρ t) = ksRadialPressureFieldRHS F A₂ A₃ t ∧
        1 * chaplyginPressure 1 0 (ρ t) = ksAngularPressureFieldRHS F A₂ A₃ t ∧
        0 < deriv F (ksTorsionScalar A₂ A₃ t) ∧
        0 < deriv (deriv F) (ksTorsionScalar A₂ A₃ t)) ∧
      IsKSFluidConservedOn A₂ A₃ ρ (chaplyginPressure 1 0) (Set.Ioi 0) := by
  intro F A₂ A₃ ρ
  have hA₂_eq : A₂ = fun s : ℝ ↦ s ^ 2 := by
    ext s
    simp [A₂]
  have hA₃_eq : A₃ = fun s : ℝ ↦ s := by
    ext s
    simp [A₃]
  have hdF : deriv F = fun T ↦ T / 64 := by
    ext T
    have h := ((hasDerivAt_pow 2 T).div_const 128).const_add (-2 : ℝ)
    simpa [F] using h.congr_deriv (by ring) |>.deriv
  have hddF : ∀ T, deriv (deriv F) T = 1 / 64 := by
    intro T
    rw [hdF]
    exact (hasDerivAt_id T).div_const 64 |>.deriv
  have hTStar : powerLawTStar 2 1 = 8 := by
    rw [powerLawTStar_def]
    norm_num
  have hall : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < A₂ t ∧ 0 < A₃ t ∧ 0 < ρ t ∧
      0 < ksTorsionScalar A₂ A₃ t ∧
      1 * ρ t = ksDensityFieldRHS F A₂ A₃ t ∧
      1 * chaplyginPressure 1 0 (ρ t) = ksRadialPressureFieldRHS F A₂ A₃ t ∧
      1 * chaplyginPressure 1 0 (ρ t) = ksAngularPressureFieldRHS F A₂ A₃ t ∧
      0 < deriv F (ksTorsionScalar A₂ A₃ t) ∧
      0 < deriv (deriv F) (ksTorsionScalar A₂ A₃ t) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hT : ksTorsionScalar A₂ A₃ t = 8 / t ^ 2 := by
      rw [ksTorsionScalar_powerLawScale_one 2 one_ne_zero one_ne_zero ht0, hTStar]
    have hTpos : 0 < ksTorsionScalar A₂ A₃ t := by
      rw [hT]
      positivity
    have hρV : ρ t = 1 + 1 / t ^ 4 := by
      simp only [ρ, hA₂_eq, hA₃_eq, chaplyginDensityV_def, ksVolume_def, add_zero, div_one,
        one_mul, Real.rpow_one, Real.rpow_neg (by positivity : (0 : ℝ) ≤ t ^ 2 * t ^ 2)]
      rw [inv_eq_one_div]
      ring_nf
    have hpCh : chaplyginPressure 1 0 (ρ t) = -1 := by simp
    refine ⟨powerLawScale_pos zero_lt_one ht0, powerLawScale_pos zero_lt_one ht0,
      by rw [hρV]; positivity, hTpos, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ksDensityFieldRHS_powerLaw_one F one_ne_zero one_ne_zero (by rw [hTStar]; norm_num) ht0,
        hTStar, hT, hdF, one_mul, hρV]
      simp only [F]
      field_simp [ht0.ne']
      ring
    · rw [ksRadialPressureFieldRHS_powerLaw_one F one_ne_zero one_ne_zero
        (by rw [hTStar]; norm_num) ht0, hTStar, hT, hddF, hdF, one_mul, hpCh]
      simp only [F]
      field_simp [ht0.ne']
      ring
    · rw [ksAngularPressureFieldRHS_powerLaw_one F one_ne_zero one_ne_zero
        (by rw [hTStar]; norm_num) ht0, hTStar, hT, hddF, hdF, one_mul, hpCh]
      simp only [F]
      field_simp [ht0.ne']
      ring
    · rw [hdF]
      positivity
    · rw [hddF]
      norm_num
  refine ⟨by unfold F; fun_prop, by rw [hA₂_eq]; fun_prop, by rw [hA₃_eq]; fun_prop,
    hall, ?_⟩
  exact isKSFluidConservedOn_of_ksFieldEquations isOpen_Ioi one_ne_zero
    (by unfold F; fun_prop) (by rw [hA₂_eq]; fun_prop) (by rw [hA₃_eq]; fun_prop)
    (fun t ht ↦ (hall t ht).1.ne') (fun t ht ↦ (hall t ht).2.1.ne')
    (fun t ht ↦ (hall t ht).2.2.2.2.1)
    (fun t ht ↦ (hall t ht).2.2.2.2.2.1)
    (fun t ht ↦ (hall t ht).2.2.2.2.2.2.1)

/-- Exact all-3-KS isotropic modified Chaplygin (`α = 0`, `C = 3/5`, strictly positive sound speed
`c_s² = 3/5 > 0`) solution on the `c = 1` anisotropic (`b = 1/2 ≠ c = 1`) power-law branch:
`A₂(t) = t^{1/2}`, `A₃(t) = 2 t`, `κ = 1`, `A = 8/5`, `B = 4^{8/5}`, `F(T) = -2 + (8/175) T²`. -/
theorem ks_powerLaw_modChaplygin_exact_solution :
    let F : ℝ → ℝ := fun T ↦ -2 + (8 / 175) * T ^ 2
    let A₂ : ℝ → ℝ := powerLawScale 1 (1 / 2)
    let A₃ : ℝ → ℝ := powerLawScale 2 1
    let ρ : ℝ → ℝ :=
      fun t ↦ modChaplyginDensityV (3 / 5) (8 / 5) ((4 : ℝ) ^ ((8 : ℝ) / 5)) 0 (ksVolume A₂ A₃ t)
    ContDiff ℝ 2 F ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), 0 < A₂ t ∧ 0 < A₃ t ∧ 0 < ρ t ∧
        0 < ksTorsionScalar A₂ A₃ t ∧
        0 < modChaplyginSoundSpeedSq (3 / 5) (8 / 5) 0 (ρ t) ∧
        1 * ρ t = ksDensityFieldRHS F A₂ A₃ t ∧
        1 * modChaplyginPressure (3 / 5) (8 / 5) 0 (ρ t) =
          ksRadialPressureFieldRHS F A₂ A₃ t ∧
        1 * modChaplyginPressure (3 / 5) (8 / 5) 0 (ρ t) =
          ksAngularPressureFieldRHS F A₂ A₃ t ∧
        0 < deriv F (ksTorsionScalar A₂ A₃ t) ∧
        0 < deriv (deriv F) (ksTorsionScalar A₂ A₃ t)) ∧
      IsKSFluidConservedOn A₂ A₃ ρ (modChaplyginPressure (3 / 5) (8 / 5) 0) (Set.Ioi 0) := by
  intro F A₂ A₃ ρ
  have hdF : deriv F = fun T ↦ (16 / 175) * T := by
    ext T
    have h := ((hasDerivAt_pow 2 T).const_mul (8 / 175 : ℝ)).const_add (-2 : ℝ)
    simpa [F] using h.congr_deriv (by ring) |>.deriv
  have hddF : ∀ T, deriv (deriv F) T = 16 / 175 := by
    intro T
    rw [hdF]
    exact (hasDerivAt_id T).const_mul (16 / 175) |>.congr_deriv (by ring) |>.deriv
  have hTStar : powerLawTStar (1 / 2) 2 = 7 / 2 := by
    rw [powerLawTStar_def]
    norm_num
  have hρ_formula : ∀ t ∈ Set.Ioi (0 : ℝ), ρ t = 1 + 1 / t ^ 4 := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hV : ksVolume A₂ A₃ t = 4 * t ^ ((5 : ℝ) / 2) := by
      rw [ksVolume_powerLawScale 1 (1 / 2) 2 1 ht0]
      norm_num
    have hexp : -(1 + (3 : ℝ) / 5) * (1 + 0) = -((8 : ℝ) / 5) := by norm_num
    rw [show ρ t = modChaplyginDensityV (3 / 5) (8 / 5) ((4 : ℝ) ^ ((8 : ℝ) / 5)) 0
      (ksVolume A₂ A₃ t) from rfl, hV, modChaplyginDensityV_def, hexp]
    have hpow : (4 * t ^ ((5 : ℝ) / 2)) ^ (-((8 : ℝ) / 5)) =
        (4 : ℝ) ^ (-((8 : ℝ) / 5)) * t ^ (-((4 : ℝ))) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le]
      norm_num
    have h4mul : (4 : ℝ) ^ ((8 : ℝ) / 5) * (4 : ℝ) ^ (-((8 : ℝ) / 5)) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    rw [hpow, ← mul_assoc, h4mul, one_mul, Real.rpow_neg ht0.le,
      show (t ^ (4 : ℝ)) = t ^ (4 : ℕ) from by exact_mod_cast Real.rpow_natCast t 4,
      inv_eq_one_div, add_zero, div_one, Real.rpow_one]
    norm_num
  have hall : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < A₂ t ∧ 0 < A₃ t ∧ 0 < ρ t ∧
      0 < ksTorsionScalar A₂ A₃ t ∧
      0 < modChaplyginSoundSpeedSq (3 / 5) (8 / 5) 0 (ρ t) ∧
      1 * ρ t = ksDensityFieldRHS F A₂ A₃ t ∧
      1 * modChaplyginPressure (3 / 5) (8 / 5) 0 (ρ t) =
        ksRadialPressureFieldRHS F A₂ A₃ t ∧
      1 * modChaplyginPressure (3 / 5) (8 / 5) 0 (ρ t) =
        ksAngularPressureFieldRHS F A₂ A₃ t ∧
      0 < deriv F (ksTorsionScalar A₂ A₃ t) ∧
      0 < deriv (deriv F) (ksTorsionScalar A₂ A₃ t) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hT : ksTorsionScalar A₂ A₃ t = (7 / 2) / t ^ 2 := by
      rw [ksTorsionScalar_powerLawScale_one (1 / 2) one_ne_zero two_ne_zero ht0, hTStar]
    have hTpos : 0 < ksTorsionScalar A₂ A₃ t := by
      rw [hT]
      positivity
    have hρt := hρ_formula t ht
    have hpMCG : modChaplyginPressure (3 / 5) (8 / 5) 0 (ρ t) = (3 / 5) / t ^ 4 - 1 := by
      rw [modChaplyginPressure_apply, Real.rpow_zero, div_one, hρt]
      ring
    have hcs : modChaplyginSoundSpeedSq (3 / 5) (8 / 5) 0 (ρ t) = 3 / 5 := by
      rw [modChaplyginSoundSpeedSq_apply]
      ring
    refine ⟨powerLawScale_pos zero_lt_one ht0, powerLawScale_pos zero_lt_two ht0,
      by rw [hρt]; positivity, hTpos, by rw [hcs]; norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ksDensityFieldRHS_powerLaw_one F one_ne_zero two_ne_zero (by rw [hTStar]; norm_num) ht0,
        hTStar, hT, hdF, one_mul, hρt]
      simp only [F]
      field_simp [ht0.ne']
      ring
    · rw [ksRadialPressureFieldRHS_powerLaw_one F one_ne_zero two_ne_zero
        (by rw [hTStar]; norm_num) ht0, hTStar, hT, hddF, hdF, one_mul, hpMCG]
      simp only [F]
      field_simp [ht0.ne']
      ring
    · rw [ksAngularPressureFieldRHS_powerLaw_one F one_ne_zero two_ne_zero
        (by rw [hTStar]; norm_num) ht0, hTStar, hT, hddF, hdF, one_mul, hpMCG]
      simp only [F]
      field_simp [ht0.ne']
      ring
    · rw [hdF]
      positivity
    · rw [hddF]
      norm_num
  refine ⟨by unfold F; fun_prop, hall, ?_⟩
  rw [isKSFluidConservedOn_iff]
  intro t ht
  have ht0 : (0 : ℝ) < t := ht
  have hρ_ev : ρ =ᶠ[nhds t] fun s ↦ 1 + (s ^ 4)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    rw [hρ_formula s hs, inv_eq_one_div]
  have hdρ : deriv ρ t = -4 / t ^ 5 := by
    rw [hρ_ev.deriv_eq]
    have hp : HasDerivAt (fun s : ℝ ↦ (s ^ 4)⁻¹) (-(4 * t ^ 3) / (t ^ 4) ^ 2) t :=
      ((hasDerivAt_pow 4 t).congr_deriv (by ring)).inv (pow_ne_zero 4 ht0.ne')
    refine (hp.const_add 1).congr_deriv ?_ |>.deriv
    field_simp [ht0.ne']
  have hdiv2 : deriv A₂ t / A₂ t = 1 / (2 * t) := by
    rw [← hubbleRate_def]
    dsimp only [A₂]
    rw [hubbleRate_powerLawScale one_ne_zero ht0]
    ring
  have hdiv3 : deriv A₃ t / A₃ t = 1 / t := by
    rw [← hubbleRate_def]
    dsimp only [A₃]
    rw [hubbleRate_powerLawScale two_ne_zero ht0]
  rw [hdρ, hdiv2, hdiv3, modChaplyginPressure_apply, Real.rpow_zero, div_one, hρ_formula t ht]
  field_simp [ht0.ne']
  ring

/-- Exact branch-dependent second-order Cauchy--Euler identity with `γ₀ = -(1/2)` on any
anisotropic (`b ≠ 1`) `c = 1` power-law KS branch (`b₀, c₀ ≠ 0`, `T_* ≠ 0`) when radial and
angular pressures coincide (`RHS₁₇ = RHS₁₈`): combining `RHS₁₆ + (T_* / (2(1 - b))) (RHS₁₇ - RHS₁₈)`
yields `cauchyEulerOp γ₁ (-(1/2)) F T = RHS₁₆` with
`γ₁ = (b² - 1 - 1/c₀²) / (2(1 - b)) + 2(1 + 2b) / T_*`. -/
theorem cauchyEulerOp_powerLaw_one_of_ne_one (F : ℝ → ℝ) {b₀ c₀ b t : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hb : b ≠ 1) (hTStar : powerLawTStar b c₀ ≠ 0) (ht : 0 < t)
    (hiso : ksRadialPressureFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t =
      ksAngularPressureFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t) :
    cauchyEulerOp
      ((b ^ 2 - 1 - 1 / c₀ ^ 2) / (2 * (1 - b)) + 2 * (1 + 2 * b) / powerLawTStar b c₀)
      (-(1 / 2)) F (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) =
      ksDensityFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t := by
  have hdiff : ksRadialPressureFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t -
      ksAngularPressureFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t = 0 :=
    sub_eq_zero.mpr hiso
  rw [ksRadialPressureFieldRHS_powerLaw_one F hb₀ hc₀ hTStar ht,
    ksAngularPressureFieldRHS_powerLaw_one F hb₀ hc₀ hTStar ht] at hdiff
  rw [cauchyEulerOp_def, ksDensityFieldRHS_powerLaw_one F hb₀ hc₀ hTStar ht]
  set T := ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t
  generalize deriv (deriv F) T = ddFT at hdiff ⊢
  generalize deriv F T = dFT at hdiff ⊢
  generalize F T = FT at hdiff ⊢
  have hb1 : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  have hdd : T ^ 2 * ddFT = -((b ^ 2 - 1 - 1 / c₀ ^ 2) / (2 * (1 - b))) * (T * dFT) := by
    field_simp [hc₀, hTStar, hb1] at hdiff ⊢
    linear_combination (1 / 2 : ℝ) * hdiff
  rw [hdd]
  field_simp [hc₀, hTStar, hb1]
  ring

/-- On the isotropic (`b = 1`) `c = 1` power-law KS branch (`b₀, c₀ ≠ 0`, `T_* ≠ 0`), if pressure
isotropy `RHS₁₇ = RHS₁₈` holds on an open interval `I ⊆ Ioi 0`, then at every `t ∈ I`,
`F'(T(t)) = 0` and `F''(T(t)) = 0`, so `cauchyEulerOp γ₁ (-(1/2)) F (T(t)) = RHS₁₆(t)` holds for
any `γ₁ : ℝ`. -/
theorem cauchyEulerOp_powerLaw_one_eq_one_of_open {F : ℝ → ℝ} {I : Set ℝ} {b₀ c₀ t : ℝ}
    (γ₁ : ℝ) (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hTStar : powerLawTStar 1 c₀ ≠ 0)
    (hF : ContDiff ℝ 2 F) (hI : IsOpen I) (hI0 : I ⊆ Set.Ioi 0) (ht : t ∈ I)
    (hiso : ∀ s ∈ I,
      ksRadialPressureFieldRHS F (powerLawScale b₀ 1) (powerLawScale c₀ 1) s =
        ksAngularPressureFieldRHS F (powerLawScale b₀ 1) (powerLawScale c₀ 1) s) :
    deriv F (ksTorsionScalar (powerLawScale b₀ 1) (powerLawScale c₀ 1) t) = 0 ∧
      deriv (deriv F) (ksTorsionScalar (powerLawScale b₀ 1) (powerLawScale c₀ 1) t) = 0 ∧
      cauchyEulerOp γ₁ (-(1 / 2)) F
          (ksTorsionScalar (powerLawScale b₀ 1) (powerLawScale c₀ 1) t) =
        ksDensityFieldRHS F (powerLawScale b₀ 1) (powerLawScale c₀ 1) t := by
  have hd_zero : ∀ s ∈ I, deriv F (powerLawTStar 1 c₀ / s ^ 2) = 0 := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hI0 hs
    have hdiff := sub_eq_zero.mpr (hiso s hs)
    rw [ksRadialPressureFieldRHS_powerLaw_one F hb₀ hc₀ hTStar hs0,
      ksAngularPressureFieldRHS_powerLaw_one F hb₀ hc₀ hTStar hs0,
      ksTorsionScalar_powerLawScale_one 1 hb₀ hc₀ hs0] at hdiff
    have hmul : -(2 * s ^ 2 * deriv F (powerLawTStar 1 c₀ / s ^ 2)) = 0 := by
      field_simp [hc₀, hTStar, hs0.ne'] at hdiff
      linear_combination hdiff
    exact (mul_eq_zero.mp (neg_eq_zero.mp hmul)).resolve_left (by positivity)
  have ht0 : (0 : ℝ) < t := hI0 ht
  have hd_val : deriv F (ksTorsionScalar (powerLawScale b₀ 1) (powerLawScale c₀ 1) t) = 0 := by
    rw [ksTorsionScalar_powerLawScale_one 1 hb₀ hc₀ ht0]
    exact hd_zero t ht
  have hev : (fun s : ℝ ↦ deriv F (powerLawTStar 1 c₀ / s ^ 2)) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact hd_zero s hs
  have hcomp_deriv : deriv (fun s : ℝ ↦ deriv F (powerLawTStar 1 c₀ / s ^ 2)) t = 0 := by
    rw [hev.deriv_eq, deriv_const]
  have hd_inv : HasDerivAt (fun s : ℝ ↦ powerLawTStar 1 c₀ / s ^ 2)
      (-2 * powerLawTStar 1 c₀ / t ^ 3) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by ring)
    have hinv := (hp.inv (pow_ne_zero 2 ht0.ne')).const_mul (powerLawTStar 1 c₀)
    have hfun : (fun s : ℝ ↦ powerLawTStar 1 c₀ / s ^ 2) =
        fun s ↦ powerLawTStar 1 c₀ * (s ^ 2)⁻¹ := by
      ext s
      rw [div_eq_mul_inv]
    rw [hfun]
    refine hinv.congr_deriv ?_
    field_simp [ht0.ne']
  have hdF_d2 : Differentiable ℝ (deriv F) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hF).2.2.differentiable (by decide)
  have hcomp := (hdF_d2 (powerLawTStar 1 c₀ / t ^ 2)).hasDerivAt.comp t hd_inv
  have hdd_mul :
      deriv (deriv F) (powerLawTStar 1 c₀ / t ^ 2) * (-2 * powerLawTStar 1 c₀ / t ^ 3) = 0 := by
    rw [← hcomp.deriv]
    exact hcomp_deriv
  have hne_slope : -2 * powerLawTStar 1 c₀ / t ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hTStar) (pow_ne_zero 3 ht0.ne')
  have hdd_val :
      deriv (deriv F) (ksTorsionScalar (powerLawScale b₀ 1) (powerLawScale c₀ 1) t) = 0 := by
    rw [ksTorsionScalar_powerLawScale_one 1 hb₀ hc₀ ht0]
    exact (mul_eq_zero.mp hdd_mul).resolve_right hne_slope
  refine ⟨hd_val, hdd_val, ?_⟩
  rw [cauchyEulerOp_def, ksDensityFieldRHS_powerLaw_one F hb₀ hc₀ hTStar ht0, hd_val, hdd_val]
  ring

/-- Open-interval isotropy repair of Eq. (49) (`chaplygin_polytropic_KS_FTvarxiv.tex:714-717`)
across all `c = 1` power-law KS branches (`b = 1` and `b ≠ 1`): combining `RHS₁₆` with
pressure isotropy `RHS₁₇ = RHS₁₈` on an open interval `I ⊆ Ioi 0` yields
`cauchyEulerOp (γ₁ b₀ c₀ b) (-(1/2)) F T = κ ρ(t)` with branch-dependent
`γ₁ = if b = 1 then 0 else (b² - 1 - 1/c₀²) / (2(1 - b)) + 2(1 + 2b)/T_*` and `γ₀ = -(1/2)`. -/
theorem cauchyEulerOp_powerLaw_one_of_open :
    ∃ γ₁ γ₀ : ℝ → ℝ → ℝ → ℝ,
      (∀ b₀ c₀ b, γ₀ b₀ c₀ b = -(1 / 2)) ∧
      ∀ (F ρ p : ℝ → ℝ) (I : Set ℝ) (b₀ c₀ b κ t : ℝ),
        ContDiff ℝ 2 F → b₀ ≠ 0 → c₀ ≠ 0 → powerLawTStar b c₀ ≠ 0 →
        IsOpen I → I ⊆ Set.Ioi 0 → t ∈ I →
        (∀ s ∈ I,
          κ * ρ s = ksDensityFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) s ∧
          κ * p (ρ s) = ksRadialPressureFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) s ∧
          κ * p (ρ s) = ksAngularPressureFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) s) →
        cauchyEulerOp (γ₁ b₀ c₀ b) (γ₀ b₀ c₀ b) F
          (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) = κ * ρ t := by
  refine ⟨fun _ c₀ b ↦ if b = 1 then 0 else
      (b ^ 2 - 1 - 1 / c₀ ^ 2) / (2 * (1 - b)) + 2 * (1 + 2 * b) / powerLawTStar b c₀,
    fun _ _ _ ↦ -(1 / 2), fun _ _ _ ↦ rfl, ?_⟩
  intro F ρ p I b₀ c₀ b κ t hF hb₀ hc₀ hTStar hI hI0 ht hsol
  dsimp only
  rw [(hsol t ht).1]
  by_cases hb : b = 1
  · subst hb
    simp only [↓reduceIte]
    exact (cauchyEulerOp_powerLaw_one_eq_one_of_open 0 hb₀ hc₀ hTStar hF hI hI0 ht
      (fun s hs ↦ (hsol s hs).2.1.symm.trans (hsol s hs).2.2)).2.2
  · simp only [hb, ↓reduceIte]
    exact cauchyEulerOp_powerLaw_one_of_ne_one F hb₀ hc₀ hb hTStar (hI0 ht)
      ((hsol t ht).2.1.symm.trans (hsol t ht).2.2)

private lemma mono_pow_powerLaw_two_eq_witness {m : ℕ} (hm : 2 ≤ m) :
    let F : ℝ → ℝ := fun T ↦ T ^ m
    let A₂ : ℝ → ℝ := powerLawScale 1 2
    let A₃ : ℝ → ℝ := powerLawScale 1 1
    let cρ : ℝ := -(1 / 2) + (5 / 4) * (m : ℝ)
    let cr : ℝ := 1 / 2 - (3 / 4) * (m : ℝ) + (1 / 2) * (m : ℝ) * ((m : ℝ) - 1)
    let ct : ℝ := 1 / 2 - (m : ℝ) + (3 / 4) * (m : ℝ) * ((m : ℝ) - 1)
    let ρ : ℝ → ℝ := fun t ↦ ksDensityFieldRHS F A₂ A₃ t
    let p_r : ℝ → ℝ := fun r ↦ (cr / cρ) * r
    let p_t : ℝ → ℝ := fun r ↦ (ct / cρ) * r
    ContDiff ℝ 2 F ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), 0 < ρ t ∧
        0 < deriv F (ksTorsionScalar A₂ A₃ t) ∧
        0 < deriv (deriv F) (ksTorsionScalar A₂ A₃ t) ∧
        1 * ρ t = ksDensityFieldRHS F A₂ A₃ t ∧
        1 * p_r (ρ t) = ksRadialPressureFieldRHS F A₂ A₃ t ∧
        1 * p_t (ρ t) = ksAngularPressureFieldRHS F A₂ A₃ t) := by
  intro F A₂ A₃ cρ cr ct ρ p_r p_t
  have hTStar : powerLawTStar 2 1 = 8 := by rw [powerLawTStar_def]; norm_num
  have hdF : deriv F = fun x : ℝ ↦ (m : ℝ) * x ^ (m - 1) := by
    ext x; exact (hasDerivAt_pow m x).deriv
  have hddF : deriv (deriv F) = fun x : ℝ ↦ (m : ℝ) * ((↑(m - 1) : ℝ) * x ^ (m - 2)) := by
    rw [hdF]; ext x
    simpa only [Nat.sub_sub] using ((hasDerivAt_pow (m - 1) x).const_mul (m : ℝ)).deriv
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcρ_pos : 0 < cρ := by dsimp only [cρ]; linarith
  have hm1_eq : (↑(m - 1) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  refine ⟨by unfold F; fun_prop, fun t ht ↦ ?_⟩
  have ht0 : (0 : ℝ) < t := ht
  set T := ksTorsionScalar A₂ A₃ t
  have hTpos : 0 < T := by
    dsimp only [T]
    rw [ksTorsionScalar_powerLawScale_one 2 one_ne_zero one_ne_zero ht0, hTStar]
    positivity
  have hpow1 : T * T ^ (m - 1) = T ^ m := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpow2 : T ^ 2 * T ^ (m - 2) = T ^ m := by
    rw [← pow_add, show 2 + (m - 2) = m by omega]
  have hρ_eq : ρ t = cρ * T ^ m := by
    dsimp only [ρ, cρ]
    rw [ksDensityFieldRHS_powerLaw_one F one_ne_zero one_ne_zero (by rw [hTStar]; norm_num) ht0,
      hTStar, hdF]
    dsimp only [F, T]
    linear_combination ((5 / 4) * (m : ℝ)) * hpow1
  have hRHS17_eq : ksRadialPressureFieldRHS F A₂ A₃ t = cr * T ^ m := by
    rw [ksRadialPressureFieldRHS_powerLaw_one F one_ne_zero one_ne_zero
      (by rw [hTStar]; norm_num) ht0, hTStar, hddF, hdF]
    dsimp only [F, T, cr]; rw [hm1_eq]
    linear_combination (-(3 / 4) * (m : ℝ)) * hpow1 + ((1 / 2) * (m : ℝ) * ((m : ℝ) - 1)) * hpow2
  have hRHS18_eq : ksAngularPressureFieldRHS F A₂ A₃ t = ct * T ^ m := by
    rw [ksAngularPressureFieldRHS_powerLaw_one F one_ne_zero one_ne_zero
      (by rw [hTStar]; norm_num) ht0, hTStar, hddF, hdF]
    dsimp only [F, T, ct]; rw [hm1_eq]
    linear_combination (-(m : ℝ)) * hpow1 + ((3 / 4) * (m : ℝ) * ((m : ℝ) - 1)) * hpow2
  have hm1_pos : (0 : ℝ) < (↑(m - 1) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  refine ⟨?_, ?_, ?_, one_mul _, ?_, ?_⟩
  · rw [hρ_eq]; exact mul_pos hcρ_pos (pow_pos hTpos m)
  · rw [hdF]; exact mul_pos hm_pos (pow_pos hTpos (m - 1))
  · rw [hddF]; exact mul_pos hm_pos (mul_pos hm1_pos (pow_pos hTpos (m - 2)))
  · dsimp only [p_r]; rw [hρ_eq, hRHS17_eq, one_mul]; field_simp [hcρ_pos.ne']
  · dsimp only [p_t]; rw [hρ_eq, hRHS18_eq, one_mul]; field_simp [hcρ_pos.ne']

/-- Universal disproof of deriving Eq. (49) (`chaplygin_polytropic_KS_FTvarxiv.tex:714-717`) from
Eq. (20) (Eqs. (16) and (17)) alone without invoking pressure isotropy
(`RHS₁₇ = RHS₁₈`): even over all of `Ioi 0`, with arbitrary branch-dependent
`γ₁, γ₀ : ℝ → ℝ → ℝ → ℝ`, viability (`ρ > 0`, `F_T > 0`, `F_{TT} > 0`), and all three
anisotropic KS field equations (`RHS₁₆ = κ ρ`, `RHS₁₇ = κ p_r(ρ)`, `RHS₁₈ = κ p_t(ρ)`),
`cauchyEulerOp (γ₁ b₀ c₀ b) (γ₀ b₀ c₀ b) F T = κ ρ(t)` fails on `(b₀, c₀, b) = (1, 1, 2)`
for `F(T) = T^2, T^3, T^4`. -/
theorem erratum_powerLaw_generalreduced_two_eq_no_go :
    ¬ ∃ γ₁ γ₀ : ℝ → ℝ → ℝ → ℝ,
      ∀ (F ρ p_r p_t : ℝ → ℝ) (b₀ c₀ b κ : ℝ),
        ContDiff ℝ 2 F → 0 < b₀ → 0 < c₀ → powerLawTStar b c₀ ≠ 0 → 0 < κ →
        (∀ t ∈ Set.Ioi (0 : ℝ),
          0 < ρ t ∧
          0 < deriv F (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) ∧
          0 < deriv (deriv F) (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) ∧
          κ * ρ t = ksDensityFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t ∧
          κ * p_r (ρ t) = ksRadialPressureFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t ∧
          κ * p_t (ρ t) =
            ksAngularPressureFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t) →
        ∀ t ∈ Set.Ioi (0 : ℝ),
          cauchyEulerOp (γ₁ b₀ c₀ b) (γ₀ b₀ c₀ b) F
            (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) = κ * ρ t := by
  rintro ⟨γ₁, γ₀, h⟩
  have hTStar : powerLawTStar 2 1 = 8 := by
    rw [powerLawTStar_def]
    norm_num
  have hT1 : ksTorsionScalar (powerLawScale 1 2) (powerLawScale 1 1) 1 = 8 := by
    rw [ksTorsionScalar_powerLawScale_one 2 one_ne_zero one_ne_zero one_pos, hTStar]
    norm_num
  have eval_at (m : ℕ) (hm : 2 ≤ m) :
      cauchyEulerOp (γ₁ 1 1 2) (γ₀ 1 1 2) (fun T : ℝ ↦ T ^ m) 8 =
        ksDensityFieldRHS (fun T : ℝ ↦ T ^ m) (powerLawScale 1 2) (powerLawScale 1 1) 1 := by
    obtain ⟨hF, hall⟩ := mono_pow_powerLaw_two_eq_witness hm
    let A₂ : ℝ → ℝ := powerLawScale 1 2
    let A₃ : ℝ → ℝ := powerLawScale 1 1
    let cρ : ℝ := -(1 / 2) + (5 / 4) * (m : ℝ)
    let cr : ℝ := 1 / 2 - (3 / 4) * (m : ℝ) + (1 / 2) * (m : ℝ) * ((m : ℝ) - 1)
    let ct : ℝ := 1 / 2 - (m : ℝ) + (3 / 4) * (m : ℝ) * ((m : ℝ) - 1)
    have hmain := h (fun T : ℝ ↦ T ^ m)
      (fun t ↦ ksDensityFieldRHS (fun T : ℝ ↦ T ^ m) A₂ A₃ t)
      (fun r ↦ (cr / cρ) * r) (fun r ↦ (ct / cρ) * r)
      1 1 2 1 hF one_pos one_pos (by rw [hTStar]; norm_num) one_pos hall 1 one_pos
    simpa only [hT1, one_mul] using hmain
  have h2 := eval_at 2 (by omega)
  have h3 := eval_at 3 (by omega)
  have h4 := eval_at 4 (by omega)
  have hd_pow (m : ℕ) : deriv (fun x : ℝ ↦ x ^ m) = fun x : ℝ ↦ (m : ℝ) * x ^ (m - 1) := by
    ext x
    exact (hasDerivAt_pow m x).deriv
  have hd_pow' (m : ℕ) :
      deriv (fun x : ℝ ↦ (m : ℝ) * x ^ (m - 1)) =
        fun x : ℝ ↦ (m : ℝ) * ((↑(m - 1) : ℝ) * x ^ (m - 1 - 1)) := by
    ext x
    exact ((hasDerivAt_pow (m - 1) x).const_mul (m : ℝ)).deriv
  simp only [cauchyEulerOp_def,
    ksDensityFieldRHS_powerLaw_one _ one_ne_zero one_ne_zero (by rw [hTStar]; norm_num) one_pos,
    hT1, hTStar, hd_pow, hd_pow'] at h2 h3 h4
  norm_num at h2 h3 h4
  linarith

/-- Universal disproof of the `γ₀ = 0` reduction from Eq. (20)
(`chaplygin_polytropic_KS_FTvarxiv.tex:438-441`) to Eq. (49)
(`chaplygin_polytropic_KS_FTvarxiv.tex:714-717`): even over all of `Ioi 0` with fluid
conservation `IsKSFluidConservedOn` and arbitrary branch-dependent `γ₁ : ℝ → ℝ → ℝ → ℝ`,
`cauchyEulerOp (γ₁ b₀ c₀ b) 0 F T = κ ρ(t)` fails on the exact `b = 2 ≠ 1` Chaplygin solution
`ks_powerLaw_chaplygin_exact_solution`. -/
theorem erratum_powerLaw_reduced_gamma0_zero_no_go :
    ¬ ∃ γ₁ : ℝ → ℝ → ℝ → ℝ,
      ∀ (F ρ p : ℝ → ℝ) (b₀ c₀ b κ : ℝ),
        ContDiff ℝ 2 F → 0 < b₀ → 0 < c₀ → powerLawTStar b c₀ ≠ 0 → 0 < κ →
        (∀ t ∈ Set.Ioi (0 : ℝ),
          κ * ρ t = ksDensityFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t ∧
          κ * p (ρ t) = ksRadialPressureFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t ∧
          κ * p (ρ t) = ksAngularPressureFieldRHS F (powerLawScale b₀ b) (powerLawScale c₀ 1) t) →
        IsKSFluidConservedOn (powerLawScale b₀ b) (powerLawScale c₀ 1) ρ p (Set.Ioi 0) →
        ∀ t ∈ Set.Ioi (0 : ℝ),
          cauchyEulerOp (γ₁ b₀ c₀ b) 0 F
            (ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t) = κ * ρ t := by
  rintro ⟨γ₁, h⟩
  obtain ⟨hF, _, _, hsol, hcons⟩ := ks_powerLaw_chaplygin_exact_solution
  set F : ℝ → ℝ := fun T ↦ -2 + T ^ 2 / 128
  set A₂ : ℝ → ℝ := powerLawScale 1 2
  set A₃ : ℝ → ℝ := powerLawScale 1 1
  set ρ : ℝ → ℝ := fun t ↦ chaplyginDensityV 1 1 0 (ksVolume A₂ A₃ t)
  have hTStar : powerLawTStar 2 1 = 8 := by
    rw [powerLawTStar_def]
    norm_num
  have hdF : deriv F = fun T ↦ T / 64 := by
    ext T
    exact ((hasDerivAt_pow 2 T).div_const 128).const_add (-2 : ℝ)
      |>.congr_deriv (by ring) |>.deriv
  have hddF : ∀ T, deriv (deriv F) T = 1 / 64 := by
    intro T
    rw [hdF]
    exact (hasDerivAt_id T).div_const 64 |>.deriv
  have hmain := h F ρ (chaplyginPressure 1 0) 1 1 2 1 hF one_pos one_pos
    (by rw [hTStar]; norm_num) one_pos
    (fun t ht ↦ ⟨(hsol t ht).2.2.2.2.1, (hsol t ht).2.2.2.2.2.1, (hsol t ht).2.2.2.2.2.2.1⟩)
    hcons
  have h1 := hmain 1 one_pos
  have h2 := hmain 2 two_pos
  have hT1 : ksTorsionScalar A₂ A₃ 1 = 8 := by
    rw [ksTorsionScalar_powerLawScale_one 2 one_ne_zero one_ne_zero one_pos, hTStar]
    norm_num
  have hT2 : ksTorsionScalar A₂ A₃ 2 = 2 := by
    rw [ksTorsionScalar_powerLawScale_one 2 one_ne_zero one_ne_zero two_pos, hTStar]
    norm_num
  have hρ1 : ρ 1 = 2 := by
    have hV : ksVolume A₂ A₃ 1 = 1 := by
      rw [ksVolume_powerLawScale 1 2 1 1 one_pos]
      norm_num
    rw [show ρ 1 = chaplyginDensityV 1 1 0 (ksVolume A₂ A₃ 1) from rfl, hV,
      chaplyginDensityV_def]
    norm_num
  have hρ2 : ρ 2 = 17 / 16 := by
    have hV : ksVolume A₂ A₃ 2 = 16 := by
      rw [ksVolume_powerLawScale 1 2 1 1 two_pos]
      norm_num
    rw [show ρ 2 = chaplyginDensityV 1 1 0 (ksVolume A₂ A₃ 2) from rfl, hV,
      chaplyginDensityV_def]
    norm_num
  rw [cauchyEulerOp_def, hT1, hddF, hdF, hρ1] at h1
  rw [cauchyEulerOp_def, hT2, hddF, hdF, hρ2] at h2
  norm_num at h1 h2
  linarith

/-- Universal disproof of generic two-homogeneous-mode power-law `F(T)` solutions
(Eqs. (53)--(55), (58), (60)): whenever `1 + 2b ≠ 0`, `T_* > 0`, and `m₁ ≠ m₂`,
adding a nonzero two-mode homogeneous Euler term `C₁ T^{m₁} + C₂ T^{m₂}` (`C₁ ≠ 0` and `C₂ ≠ 0`)
cannot leave `ksDensityFieldRHS` invariant on `t > 0` (nor vanish in vacuum). -/
theorem erratum_powerLaw_two_mode_no_go {F₀ : ℝ → ℝ} {b₀ c₀ b C₁ C₂ m₁ m₂ : ℝ}
    (hb₀ : b₀ ≠ 0) (hc₀ : c₀ ≠ 0) (hTStar : 0 < powerLawTStar b c₀) (hb : 1 + 2 * b ≠ 0)
    (hm : m₁ ≠ m₂) (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hF₀ : DifferentiableOn ℝ F₀ (Set.Ioi 0)) :
    ¬ (∀ t : ℝ, 0 < t →
        ksDensityFieldRHS (fun T ↦ F₀ T + (C₁ * T ^ m₁ + C₂ * T ^ m₂))
          (powerLawScale b₀ b) (powerLawScale c₀ 1) t =
        ksDensityFieldRHS F₀ (powerLawScale b₀ b) (powerLawScale c₀ 1) t) := by
  intro heq
  set TStar := powerLawTStar b c₀
  have hhom_T : ∀ T : ℝ, 0 < T →
      -(1 / 2) * (C₁ * T ^ m₁ + C₂ * T ^ m₂) +
        (2 * (1 + 2 * b) / TStar) * T *
          (C₁ * (m₁ * T ^ (m₁ - 1)) + C₂ * (m₂ * T ^ (m₂ - 1))) = 0 := by
    intro T hT
    set t := powerLawTimeOfT (powerLawTStar b c₀) T
    have ht : 0 < t := powerLawTimeOfT_pos (div_pos hTStar hT)
    have hT_eq : ksTorsionScalar (powerLawScale b₀ b) (powerLawScale c₀ 1) t = T := by
      rw [ksTorsionScalar_powerLawScale_one b hb₀ hc₀ ht]
      exact div_powerLawTimeOfT_sq (div_pos hTStar hT)
    have hlin := heq t ht
    rw [ksDensityFieldRHS_powerLaw_one _ hb₀ hc₀ hTStar.ne' ht,
      ksDensityFieldRHS_powerLaw_one F₀ hb₀ hc₀ hTStar.ne' ht, hT_eq] at hlin
    have hdH : HasDerivAt (fun x : ℝ ↦ C₁ * x ^ m₁ + C₂ * x ^ m₂)
        (C₁ * (m₁ * T ^ (m₁ - 1)) + C₂ * (m₂ * T ^ (m₂ - 1))) T :=
      ((Real.hasDerivAt_rpow_const (x := T) (p := m₁) (Or.inl hT.ne')).const_mul C₁).add
        ((Real.hasDerivAt_rpow_const (x := T) (p := m₂) (Or.inl hT.ne')).const_mul C₂)
    have hdF₀ : DifferentiableAt ℝ F₀ T := (hF₀ T hT).differentiableAt (isOpen_Ioi.mem_nhds hT)
    have hdsum : deriv (fun x ↦ F₀ x + (C₁ * x ^ m₁ + C₂ * x ^ m₂)) T =
        deriv F₀ T + (C₁ * (m₁ * T ^ (m₁ - 1)) + C₂ * (m₂ * T ^ (m₂ - 1))) := by
      rw [← hdH.deriv]
      exact deriv_add hdF₀ hdH.differentiableAt
    rw [hdsum] at hlin
    dsimp [TStar]
    linarith
  have hpow_T : ∀ T : ℝ, 0 < T →
      (C₁ * (-(1 / 2) + 2 * (1 + 2 * b) * m₁ / TStar)) * T ^ m₁ +
        (C₂ * (-(1 / 2) + 2 * (1 + 2 * b) * m₂ / TStar)) * T ^ m₂ = 0 := by
    intro T hT
    have h1 : T * T ^ (m₁ - 1) = T ^ m₁ := by
      calc T * T ^ (m₁ - 1) = T ^ (1 : ℝ) * T ^ (m₁ - 1) := by rw [Real.rpow_one]
        _ = T ^ m₁ := by rw [← Real.rpow_add hT, add_sub_cancel]
    have h2 : T * T ^ (m₂ - 1) = T ^ m₂ := by
      calc T * T ^ (m₂ - 1) = T ^ (1 : ℝ) * T ^ (m₂ - 1) := by rw [Real.rpow_one]
        _ = T ^ m₂ := by rw [← Real.rpow_add hT, add_sub_cancel]
    have h0 := hhom_T T hT
    calc
      (C₁ * (-(1 / 2) + 2 * (1 + 2 * b) * m₁ / TStar)) * T ^ m₁ +
          (C₂ * (-(1 / 2) + 2 * (1 + 2 * b) * m₂ / TStar)) * T ^ m₂
        = -(1 / 2) * (C₁ * T ^ m₁ + C₂ * T ^ m₂) +
            (2 * (1 + 2 * b) / TStar) *
              (C₁ * m₁ * (T * T ^ (m₁ - 1)) + C₂ * m₂ * (T * T ^ (m₂ - 1))) := by
          rw [h1, h2]
          ring
      _ = 0 := by linarith
  obtain ⟨hc1, hc2⟩ := eq_zero_of_const_mul_rpow_add_eq_zero hm hpow_T
  have hm₁ : -(1 / 2) + 2 * (1 + 2 * b) * m₁ / TStar = 0 :=
    (mul_eq_zero.mp hc1).resolve_left hC₁
  have hm₂ : -(1 / 2) + 2 * (1 + 2 * b) * m₂ / TStar = 0 :=
    (mul_eq_zero.mp hc2).resolve_left hC₂
  have hdiff : 2 * (1 + 2 * b) * (m₁ - m₂) / TStar = 0 := by
    linear_combination hm₁ - hm₂
  have hm_eq : m₁ - m₂ = 0 := by
    have hmul : 2 * (1 + 2 * b) / TStar * (m₁ - m₂) = 0 := by
      linear_combination hdiff
    exact (mul_eq_zero.mp hmul).resolve_left (div_ne_zero (mul_ne_zero two_ne_zero hb) hTStar.ne')
  exact hm (sub_eq_zero.mp hm_eq)

end Papers.arxiv_2607_08343
