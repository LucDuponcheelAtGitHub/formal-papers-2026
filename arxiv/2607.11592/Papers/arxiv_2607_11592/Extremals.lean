module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "The Lorentzian
   Problem on the Group $SU(2)$", arXiv:2607.11592, https://arxiv.org/abs/2607.11592. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11592.ExtremalFlow

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Lorentzian Problem on $SU(2)$: Normal and Abnormal Extremals

Explicit normal and abnormal Pontryagin extremals and Lorentzian geodesics on `TauCeti.SU2`:
1. Hyperboloid parameterization `normalVerticalCoords`, vertical normal solution `normalVertical`,
   explicit normal extremals `normalExtremalSU2` and `normalExtremalRealCoords` (Theorem 2),
   global ODE uniqueness, unit speed `-1`, and future-timelike geodesicity.
2. Null-cone parameterization `abnormalVerticalCoords` (`r₀ > 0`), vertical abnormal solution
   `abnormalVertical`, explicit abnormal extremals `abnormalExtremalSU2` and
   `abnormalExtremalRealCoords` (Theorem 3), global ODE uniqueness, and future-lightlike
   geodesicity.

## Main declarations

* `Papers.«arxiv-2607.11592».normalVerticalCoords`, `Papers.«arxiv-2607.11592».normalVertical`
* `Papers.«arxiv-2607.11592».normalExtremalSU2`,
  `Papers.«arxiv-2607.11592».normalExtremalRealCoords`,
  `Papers.«arxiv-2607.11592».normalExtremal_eq_of_hasDerivAt`,
  `Papers.«arxiv-2607.11592».isPseudoGeodesicCurveFrom_normalExtremalSU2`,
  `Papers.«arxiv-2607.11592».isFutureTimelikeCurve_normalExtremalSU2`
* `Papers.«arxiv-2607.11592».abnormalVerticalCoords`, `Papers.«arxiv-2607.11592».abnormalVertical`
* `Papers.«arxiv-2607.11592».abnormalExtremalSU2`,
  `Papers.«arxiv-2607.11592».abnormalExtremalRealCoords`,
  `Papers.«arxiv-2607.11592».abnormalExtremal_eq_of_hasDerivAt`,
  `Papers.«arxiv-2607.11592».isFutureLightlikeGeodesic_abnormalExtremalSU2`

## Source correspondence

* `main.tex` (`arXiv:2607.11592v1`), Sections 4.1--4.2:
  - Eqs. (6)--(7) (`main.tex:240--252`): `normalVerticalCoords`, `normalVertical`,
    `isVerticalExtremal_normalVerticalCoords_iff`.
  - Theorem 2 and Eq. (8) (`main.tex:288--305`): `normalExtremalSU2`,
    `normalExtremalRealCoords`, `normalExtremalSU2_realCoords`, `curveVelocity_normalExtremalSU2`,
    `normalExtremal_eq_of_hasDerivAt`, `eq_normalExtremalRealCoords_of_hasDerivAt`,
    `isPseudoGeodesicCurveFrom_normalExtremalSU2`, `isFutureTimelikeCurve_normalExtremalSU2`.
  - Eqs. (9)--(10) (`main.tex:548--560`): `abnormalVerticalCoords`, `abnormalVertical`,
    `isVerticalExtremal_abnormalVerticalCoords_iff`.
  - Theorem 3 and Eq. (11) (`main.tex:606--625`): `abnormalExtremalSU2`,
    `abnormalExtremalRealCoords`, `abnormalExtremalSU2_realCoords`,
    `curveVelocity_abnormalExtremalSU2`, `abnormalExtremal_eq_of_hasDerivAt`,
    `eq_abnormalExtremalRealCoords_of_hasDerivAt`, `isFutureLightlikeGeodesic_abnormalExtremalSU2`.
-/

public section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace Papers.arxiv_2607_11592

open TauCeti TauCeti.Lie TauCeti.Manifold
open scoped Papers.arxiv_2607_11592

/-! ### 4. Normal Vertical Parameterization and Normal Extremals -/

/-- Hyperboloid parameterization $(-\cosh\theta, \cos\varphi\sinh\theta, \sin\varphi\sinh\theta)$
of $\{H = -1/2, h_1 < 0\}$. -/
def normalVerticalCoords (θ φ : ℝ) : Fin 3 → ℝ :=
  ![-Real.cosh θ, Real.cos φ * Real.sinh θ, Real.sin φ * Real.sinh θ]
/-- Definitional unfolding of `normalVerticalCoords`. -/
@[simp] theorem normalVerticalCoords_def (θ φ : ℝ) : normalVerticalCoords θ φ =
    ![-Real.cosh θ, Real.cos φ * Real.sinh θ, Real.sin φ * Real.sinh θ] := by
  rw [normalVerticalCoords]
/-- Every point of `normalVerticalCoords θ φ` satisfies $H = -1/2$. -/
theorem pmpHamiltonian_normalVerticalCoords (θ φ : ℝ) :
    pmpHamiltonian (normalVerticalCoords θ φ) = -1 / 2 := by
  have h1 := Real.cos_sq_add_sin_sq φ
  have h2 := Real.cosh_sq_sub_sinh_sq θ
  simp only [pmpHamiltonian_def, normalVerticalCoords_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  nlinarith
/-- Every point of `normalVerticalCoords θ φ` satisfies $h_1 < 0$. -/
theorem normalVerticalCoords_zero_lt_zero (θ φ : ℝ) : normalVerticalCoords θ φ 0 < 0 := by
  simpa using Real.cosh_pos θ

/-- Surjectivity of `normalVerticalCoords` onto $\{H = -1/2, h_1 < 0\}$. -/
theorem exists_normalVerticalCoords_eq {h : Fin 3 → ℝ} (hH : pmpHamiltonian h = -1 / 2)
    (h0 : h 0 < 0) : ∃ θ φ : ℝ, normalVerticalCoords θ φ = h := by
  have hsq : (-h 0) ^ 2 = 1 + (h 1 ^ 2 + h 2 ^ 2) := by
    simp only [pmpHamiltonian_def] at hH; linarith
  have hge1 : 1 ≤ -h 0 := by nlinarith [sq_nonneg (h 1), sq_nonneg (h 2)]
  let z : ℂ := ⟨h 1, h 2⟩
  refine ⟨Real.arcosh (-h 0), Complex.arg z, ?_⟩
  have hsinh : Real.sinh (Real.arcosh (-h 0)) = ‖z‖ := by
    rw [Real.sinh_arcosh hge1, Complex.norm_def, Complex.normSq_apply]; simp only [z, hsq]; ring_nf
  ext i; fin_cases i <;> dsimp
  · simp [Real.cosh_arcosh hge1]
  · rw [normalVerticalCoords_def]; dsimp; rw [hsinh, mul_comm]; exact Complex.norm_mul_cos_arg z
  · rw [normalVerticalCoords_def]; dsimp; rw [hsinh, mul_comm]; exact Complex.norm_mul_sin_arg z

/-- Derivative of `normalVerticalCoords (θ t) (φ t)`. -/
theorem hasDerivAt_normalVerticalCoords {θ φ : ℝ → ℝ} {θ' φ' t : ℝ}
    (hθ : HasDerivAt θ θ' t) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ normalVerticalCoords (θ s) (φ s))
      ![-θ' * Real.sinh (θ t),
        -φ' * Real.sin (φ t) * Real.sinh (θ t) + θ' * Real.cos (φ t) * Real.cosh (θ t),
        φ' * Real.cos (φ t) * Real.sinh (θ t) + θ' * Real.sin (φ t) * Real.cosh (θ t)] t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact ((Real.hasDerivAt_cosh (θ t)).comp t hθ).neg.congr_deriv (by simp; ring)
  · exact (((Real.hasDerivAt_cos (φ t)).comp t hφ).mul
      ((Real.hasDerivAt_sinh (θ t)).comp t hθ)).congr_deriv (by simp; ring)
  · exact (((Real.hasDerivAt_sin (φ t)).comp t hφ).mul
      ((Real.hasDerivAt_sinh (θ t)).comp t hθ)).congr_deriv (by simp; ring)

/-- Vertical normal extremal $t \mapsto \mathrm{normalVerticalCoords}(\theta_0,
-2 t \cosh\theta_0 + \varphi_0)$. -/
def normalVertical (θ₀ φ₀ t : ℝ) : Fin 3 → ℝ :=
  normalVerticalCoords θ₀ (-2 * t * Real.cosh θ₀ + φ₀)
/-- Definitional unfolding of `normalVertical`. -/
@[simp] theorem normalVertical_def (θ₀ φ₀ t : ℝ) :
    normalVertical θ₀ φ₀ t = normalVerticalCoords θ₀ (-2 * t * Real.cosh θ₀ + φ₀) := by
  rw [normalVertical]

/-- `normalVertical θ₀ φ₀` solves `IsVerticalExtremal`. -/
theorem isVerticalExtremal_normalVertical (θ₀ φ₀ : ℝ) :
    IsVerticalExtremal (normalVertical θ₀ φ₀) := by
  rw [isVerticalExtremal_def]; intro t
  have hθ : HasDerivAt (fun _ : ℝ ↦ θ₀) 0 t := hasDerivAt_const t θ₀
  have hφ : HasDerivAt (fun s : ℝ ↦ -2 * s * Real.cosh θ₀ + φ₀) (-2 * Real.cosh θ₀) t := by
    simpa [mul_assoc] using (((hasDerivAt_id t).const_mul (-2 : ℝ)).mul_const
      (Real.cosh θ₀)).add_const φ₀
  refine (hasDerivAt_normalVerticalCoords hθ hφ).congr_deriv ?_
  ext i; fin_cases i <;> simp [normalVertical, verticalEulerArnoldRHS_def] <;> ring

private theorem cosh_eq_cosh_iff {x y : ℝ} : Real.cosh x = Real.cosh y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have hs : Real.sinh x ^ 2 = Real.sinh y ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_sq_sub_sinh_sq y, congrArg (· ^ 2) h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h1 | h1
    · exact Or.inl (Real.sinh_strictMono.injective h1)
    · exact Or.inr (Real.sinh_strictMono.injective (h1.trans (Real.sinh_neg y).symm))
  · rintro (rfl | rfl) <;> simp [Real.cosh_neg]

private theorem eq_linear_of_isVerticalExtremal_polar {a₀ r₀ : ℝ} {φ : ℝ → ℝ}
    (hr₀ : r₀ ≠ 0) (hφ : Differentiable ℝ φ)
    (hex : IsVerticalExtremal fun t ↦ ![-a₀, Real.cos (φ t) * r₀, Real.sin (φ t) * r₀]) :
    ∀ t : ℝ, φ t = -2 * t * a₀ + φ 0 := by
  have hφ_deriv (t : ℝ) : deriv φ t = -2 * a₀ := by
    have hv := (isVerticalExtremal_iff _).mp hex t
    have h1 := (((Real.hasDerivAt_cos (φ t)).comp t (hφ t).hasDerivAt).mul_const r₀).unique
      (by simpa using hv.2.1)
    have h2 := (((Real.hasDerivAt_sin (φ t)).comp t (hφ t).hasDerivAt).mul_const r₀).unique
      (by simpa using hv.2.2)
    have hs : r₀ * (deriv φ t + 2 * a₀) * Real.sin (φ t) = 0 := by linarith
    have hc : r₀ * (deriv φ t + 2 * a₀) * Real.cos (φ t) = 0 := by linarith
    have hsq : (r₀ * (deriv φ t + 2 * a₀)) ^ 2 = 0 := by
      have hsc : Real.sin (φ t) ^ 2 + Real.cos (φ t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (φ t)
      linear_combination -(r₀ * (deriv φ t + 2 * a₀)) ^ 2 * hsc +
        Real.sin (φ t) * r₀ * (deriv φ t + 2 * a₀) * hs +
        Real.cos (φ t) * r₀ * (deriv φ t + 2 * a₀) * hc
    rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hsq) with hbad | hres
    · exact (hr₀ hbad).elim
    · linarith
  intro t
  have hd (s : ℝ) : HasDerivAt (fun r ↦ φ r + 2 * r * a₀) 0 s := by
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * r * a₀) (2 * a₀) s := by
      simpa [mul_assoc] using ((hasDerivAt_id s).const_mul (2 : ℝ)).mul_const a₀
    exact (((hφ s).hasDerivAt.congr_deriv (hφ_deriv s)).add hlin).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simp only [mul_zero, zero_mul, add_zero] at hc; linarith

/-- Characterization of differentiable hyperboloid-coordinate curves solving
`IsVerticalExtremal`. -/
theorem isVerticalExtremal_normalVerticalCoords_iff {θ φ : ℝ → ℝ}
    (hθ : Differentiable ℝ θ) (hφ : Differentiable ℝ φ) (hθ₀ : θ 0 ≠ 0) :
    IsVerticalExtremal (fun t ↦ normalVerticalCoords (θ t) (φ t)) ↔
      (∀ t : ℝ, θ t = θ 0) ∧ (∀ t : ℝ, φ t = -2 * t * Real.cosh (θ 0) + φ 0) := by
  constructor
  · intro hex
    have hcosh : ∀ t : ℝ, Real.cosh (θ t) = Real.cosh (θ 0) := fun t ↦ by
      have h0 := hex.apply_zero_eq t; simpa using h0
    have hcl : IsClopen (θ ⁻¹' {θ 0}) := by
      refine ⟨isClosed_singleton.preimage hθ.continuous, ?_⟩
      have hcomp : (θ ⁻¹' {θ 0})ᶜ = θ ⁻¹' {-θ 0} := by
        ext t; simp only [mem_compl_iff, mem_preimage, mem_singleton_iff]
        rcases cosh_eq_cosh_iff.mp (hcosh t) with h | h <;> constructor <;> intro ht
        · exact absurd h ht
        · exfalso; apply hθ₀; linarith
        · exact h
        · intro heq; apply hθ₀; linarith
      rw [← isClosed_compl_iff, hcomp]; exact isClosed_singleton.preimage hθ.continuous
    have hθ_eq : ∀ t : ℝ, θ t = θ 0 := fun t ↦ by
      simpa using congrFun (congrArg Set.Mem (hcl.eq_univ ⟨0, rfl⟩)) t
    have hex' : IsVerticalExtremal fun t ↦
        ![-Real.cosh (θ 0), Real.cos (φ t) * Real.sinh (θ 0),
          Real.sin (φ t) * Real.sinh (θ 0)] := by
      simpa [normalVerticalCoords, hθ_eq] using hex
    exact ⟨hθ_eq, eq_linear_of_isVerticalExtremal_polar (Real.sinh_ne_zero.mpr hθ₀) hφ hex'⟩
  · rintro ⟨hθ_eq, hφ_eq⟩
    have heq : (fun t ↦ normalVerticalCoords (θ t) (φ t)) = normalVertical (θ 0) (φ 0) := by
      funext t; rw [hθ_eq t, hφ_eq t]; rfl
    rw [heq]; exact isVerticalExtremal_normalVertical (θ 0) (φ 0)

/-- Horizontal normal extremal control vector. -/
def normalControl (θ₀ φ₀ t : ℝ) : Fin 3 → ℝ := extremalControl (normalVertical θ₀ φ₀ t)
/-- Definitional unfolding of `normalControl`. -/
@[simp] theorem normalControl_def (θ₀ φ₀ t : ℝ) :
    normalControl θ₀ φ₀ t = extremalControl (normalVertical θ₀ φ₀ t) := by rw [normalControl]
/-- Admissibility of `normalControl`. -/
theorem isAdmissibleControlVec_normalControl (θ₀ φ₀ t : ℝ) :
    IsAdmissibleControlVec (normalControl θ₀ φ₀ t) :=
  isAdmissibleControlVec_extremalControl (normalVerticalCoords_zero_lt_zero _ _)
    (by rw [normalVertical_def, pmpHamiltonian_normalVerticalCoords]; norm_num)
/-- A normal extremal control has Lorentzian squared norm `-1`. -/
theorem su2LorForm_normalControl_self (θ₀ φ₀ t : ℝ) :
    su2LorForm (normalControl θ₀ φ₀ t) (normalControl θ₀ φ₀ t) = -1 := by
  rw [normalControl_def, su2LorForm_extremalControl, normalVertical_def,
    pmpHamiltonian_normalVerticalCoords]; ring

/-- Complex ODE equivalence for normal extremals. -/
theorem curveVelocity_eq_pauliVectorField_normalControl_iff_complex
    {q : ℝ → SU2} {θ₀ φ₀ t : ℝ} (hq : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) q t) :
    curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t = pauliVectorField (normalControl θ₀ φ₀ t) (q t) ↔
      let h := normalVertical θ₀ φ₀ t
      HasDerivAt (fun s ↦ (q s).1 0 0) (-(Complex.I / 2) * ((q t).1 0 0 * (h 2 : ℂ) +
        (q t).1 0 1 * (-(h 0 : ℂ) + Complex.I * (h 1 : ℂ)))) t ∧
      HasDerivAt (fun s ↦ (q s).1 0 1) (-(Complex.I / 2) * (-(q t).1 0 0 *
        ((h 0 : ℂ) + Complex.I * (h 1 : ℂ)) - (q t).1 0 1 * (h 2 : ℂ))) t := by
  rw [normalControl_def]; exact eq_complex_ode_of_pauli hq

/-- Real-coordinate ODE equivalence for normal extremals. -/
theorem curveVelocity_eq_pauliVectorField_normalControl_iff_realCoords
    {q : ℝ → SU2} {θ₀ φ₀ t : ℝ} (hq : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) q t) :
    curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t = pauliVectorField (normalControl θ₀ φ₀ t) (q t) ↔
      let x₁ := fun s ↦ ((q s).1 0 0).re; let y₁ := fun s ↦ ((q s).1 0 0).im
      let x₂ := fun s ↦ ((q s).1 0 1).re; let y₂ := fun s ↦ ((q s).1 0 1).im
      let φ := -2 * t * Real.cosh θ₀ + φ₀
      HasDerivAt x₁ ((1 / 2) * Real.sinh θ₀ * Real.sin φ * y₁ t +
        (1 / 2) * Real.sinh θ₀ * Real.cos φ * x₂ t + (1 / 2) * Real.cosh θ₀ * y₂ t) t ∧
      HasDerivAt y₁ (-(1 / 2) * Real.sinh θ₀ * Real.sin φ * x₁ t -
        (1 / 2) * Real.cosh θ₀ * x₂ t + (1 / 2) * Real.sinh θ₀ * Real.cos φ * y₂ t) t ∧
      HasDerivAt x₂ ((1 / 2) * Real.cosh θ₀ * y₁ t - (1 / 2) * Real.sinh θ₀ * Real.cos φ * x₁ t -
        (1 / 2) * Real.sinh θ₀ * Real.sin φ * y₂ t) t ∧
      HasDerivAt y₂ (-(1 / 2) * Real.cosh θ₀ * x₁ t - (1 / 2) * Real.sinh θ₀ * Real.cos φ * y₁ t +
        (1 / 2) * Real.sinh θ₀ * Real.sin φ * x₂ t) t := by
  rw [curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries hq, hasDerivAt_su2_realCoords_iff]
  simp only [Fin.isValue, normalControl_def, normalVertical_def, neg_mul, normalVerticalCoords_def,
    Nat.succ_eq_add_one, Nat.reduceAdd, extremalControl_apply_two, Matrix.cons_val,
    extremalControl_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero,
    extremalControl_apply_zero, neg_neg, one_div]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first | exact h1.congr_deriv (by ring) | exact h2.congr_deriv (by ring)
          | exact h3.congr_deriv (by ring) | exact h4.congr_deriv (by ring)

/-- Normal frequency parameter $m = \sqrt{\cosh(2\theta_0)} \ge 1 > 0$. -/
def normalParamM (θ₀ : ℝ) : ℝ := √(Real.cosh (2 * θ₀))
/-- Definitional unfolding of `normalParamM`. -/
theorem normalParamM_def (θ₀ : ℝ) : normalParamM θ₀ = √(Real.cosh (2 * θ₀)) := by rw [normalParamM]
/-- Strict positivity of `normalParamM θ₀`. -/
theorem normalParamM_pos (θ₀ : ℝ) : 0 < normalParamM θ₀ := by
  rw [normalParamM_def, Real.sqrt_pos]; exact Real.cosh_pos _
/-- Nonzero property of `normalParamM θ₀`. -/
theorem normalParamM_ne_zero (θ₀ : ℝ) : normalParamM θ₀ ≠ 0 := (normalParamM_pos θ₀).ne'
/-- Squared identity $m^2 = \cosh(2\theta_0)$. -/
theorem normalParamM_sq (θ₀ : ℝ) : normalParamM θ₀ ^ 2 = Real.cosh (2 * θ₀) :=
  Real.sq_sqrt (Real.cosh_pos _).le

/-- Squared parameter identity $(-\cosh\theta_0)^2 + a^2 + c^2 = m^2$ for normal extremals. -/
theorem normalParam_sq_sum (θ₀ φ₀ : ℝ) :
    (-Real.cosh θ₀) ^ 2 + (Real.sin φ₀ * Real.sinh θ₀) ^ 2 +
      (Real.cos φ₀ * Real.sinh θ₀) ^ 2 = normalParamM θ₀ ^ 2 := by
  rw [normalParamM_sq, Real.cosh_two_mul]
  linear_combination Real.sinh θ₀ ^ 2 * Real.cos_sq_add_sin_sq φ₀

/-- Explicit four real-coordinate functions $(x_1(t), y_1(t), x_2(t), y_2(t))$ of a normal
extremal. -/
def normalExtremalRealCoords (θ₀ φ₀ x₁₀ y₁₀ x₂₀ y₂₀ t : ℝ) : Fin 4 → ℝ :=
  extremalRealCoordsOfParams (-Real.cosh θ₀) (Real.sin φ₀ * Real.sinh θ₀)
    (Real.cos φ₀ * Real.sinh θ₀) (normalParamM θ₀) t x₁₀ y₁₀ x₂₀ y₂₀
/-- Definitional unfolding of `normalExtremalRealCoords`. -/
theorem normalExtremalRealCoords_def (θ₀ φ₀ x₁₀ y₁₀ x₂₀ y₂₀ t : ℝ) :
    normalExtremalRealCoords θ₀ φ₀ x₁₀ y₁₀ x₂₀ y₂₀ t =
      extremalRealCoordsOfParams (-Real.cosh θ₀) (Real.sin φ₀ * Real.sinh θ₀)
        (Real.cos φ₀ * Real.sinh θ₀) (normalParamM θ₀) t x₁₀ y₁₀ x₂₀ y₂₀ := by
  rw [normalExtremalRealCoords]

/-- Normal extremal trajectory in `SU2` starting at `q₀` with parameters `(θ₀, φ₀)`. -/
def normalExtremalSU2 (θ₀ φ₀ : ℝ) (q₀ : SU2) (t : ℝ) : SU2 :=
  extremalFlow (-Real.cosh θ₀) (Real.cos φ₀ * Real.sinh θ₀) (Real.sin φ₀ * Real.sinh θ₀) q₀ t
/-- Definitional unfolding of `normalExtremalSU2` as $q_0 \exp(t(f+g)) \exp(-tf)$. -/
theorem normalExtremalSU2_def (θ₀ φ₀ : ℝ) (q₀ : SU2) (t : ℝ) :
    normalExtremalSU2 θ₀ φ₀ q₀ t =
      q₀ * lieExp (t • pauliDeriv ![-Real.cosh θ₀, Real.cos φ₀ * Real.sinh θ₀,
        Real.sin φ₀ * Real.sinh θ₀]) * lieExp ((-t) • pauliDeriv ![2 * (-Real.cosh θ₀), 0, 0]) := by
  rw [normalExtremalSU2, extremalFlow_def]
/-- Value of `normalExtremalSU2` at $t = 0$. -/
@[simp] theorem normalExtremalSU2_zero (θ₀ φ₀ : ℝ) (q₀ : SU2) :
    normalExtremalSU2 θ₀ φ₀ q₀ 0 = q₀ := by simp [normalExtremalSU2]
/-- Left-equivariance of `normalExtremalSU2`. -/
theorem normalExtremalSU2_mul_left (θ₀ φ₀ : ℝ) (q₀ : SU2) (t : ℝ) :
    normalExtremalSU2 θ₀ φ₀ q₀ t = q₀ * normalExtremalSU2 θ₀ φ₀ 1 t := by
  simp [normalExtremalSU2, extremalFlow_def, mul_assoc]
/-- Explicit $2 \times 2$ matrix formula for `normalExtremalSU2 θ₀ φ₀ q₀ t`. -/
theorem coe_normalExtremalSU2 (θ₀ φ₀ : ℝ) (q₀ : SU2) (t : ℝ) :
    ((normalExtremalSU2 θ₀ φ₀ q₀ t : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      q₀.1 * extremalFactorMatrix (-Real.cosh θ₀) (Real.sin φ₀ * Real.sinh θ₀)
        (Real.cos φ₀ * Real.sinh θ₀) (normalParamM θ₀) t :=
  coe_extremalFlow (normalParamM_ne_zero θ₀) (normalParam_sq_sum θ₀ φ₀) q₀ t
/-- Explicit real-coordinate formulas for `normalExtremalSU2`. -/
theorem normalExtremalSU2_realCoords (θ₀ φ₀ : ℝ) (q₀ : SU2) (t : ℝ) :
    let q := normalExtremalSU2 θ₀ φ₀ q₀ t
    ![(q.1 0 0).re, (q.1 0 0).im, (q.1 0 1).re, (q.1 0 1).im] =
      normalExtremalRealCoords θ₀ φ₀
        (q₀.1 0 0).re (q₀.1 0 0).im (q₀.1 0 1).re (q₀.1 0 1).im t := by
  dsimp only; rw [coe_normalExtremalSU2, normalExtremalRealCoords_def]
  exact mul_extremalFactorMatrix_realCoords q₀ _ _ _ _ t
/-- Smoothness of `normalExtremalSU2 θ₀ φ₀ q₀` on `ℝ`. -/
theorem contMDiff_normalExtremalSU2 (θ₀ φ₀ : ℝ) (q₀ : SU2) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (normalExtremalSU2 θ₀ φ₀ q₀) :=
  contMDiff_extremalFlow _ _ _ q₀

/-- `normalExtremalSU2 θ₀ φ₀ q₀` solves the horizontal ODE for `normalControl θ₀ φ₀`. -/
theorem curveVelocity_normalExtremalSU2 (θ₀ φ₀ : ℝ) (q₀ : SU2) (t : ℝ) :
    curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (normalExtremalSU2 θ₀ φ₀ q₀) t =
      pauliVectorField (normalControl θ₀ φ₀ t) (normalExtremalSU2 θ₀ φ₀ q₀ t) := by
  have hfn : normalExtremalSU2 θ₀ φ₀ q₀ = extremalFlow (-Real.cosh θ₀)
      (Real.cos φ₀ * Real.sinh θ₀) (Real.sin φ₀ * Real.sinh θ₀) q₀ := rfl
  rw [hfn, curveVelocity_extremalFlow]; congr 1
  ext i; fin_cases i
  · simp [normalControl]
  · change _ = extremalControl (normalVertical θ₀ φ₀ t) 1
    rw [extremalControl_apply_one]; dsimp [normalVertical, normalVerticalCoords]
    rw [show -2 * t * Real.cosh θ₀ + φ₀ = 2 * (-Real.cosh θ₀) * t + φ₀ by ring, Real.cos_add]; ring
  · change _ = extremalControl (normalVertical θ₀ φ₀ t) 2
    rw [extremalControl_apply_two]; dsimp [normalVertical, normalVerticalCoords]
    rw [show -2 * t * Real.cosh θ₀ + φ₀ = 2 * (-Real.cosh θ₀) * t + φ₀ by ring, Real.sin_add]; ring

private theorem isLipFutureCausalCurveOn_of_pauli {q : ℝ → SU2} {u : ℝ → Fin 3 → ℝ} {a b : ℝ}
    (hab : a < b) (hq : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    (hvel : ∀ t : ℝ, curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t = pauliVectorField (u t) (q t))
    (hne : ∀ t : ℝ, u t ≠ 0) (hadm : ∀ t : ℝ, IsAdmissibleControlVec (u t)) :
    IsLipFutureCausalCurveOn su2TimeOrientation q a b := by
  rw [isLipFutureCausalCurveOn_iff]
  refine ⟨hab, (hq.of_le (by simp)).contMDiffOn.isLocalLipschitzCurveOn (convex_Icc a b),
    Eventually.of_forall fun t ↦ ⟨hq.mdifferentiable (by simp) t, ?_⟩⟩
  rw [hvel t, ← isAdmissibleControlVec_iff_isFutureCausal _ (hne t)]; exact hadm t

/-- Every normal extremal trajectory is a locally Lipschitz future-causal curve on `[a, b]`. -/
theorem isLipFutureCausalCurveOn_normalExtremalSU2 (θ₀ φ₀ : ℝ) (q₀ : SU2) {a b : ℝ}
    (hab : a < b) :
    IsLipFutureCausalCurveOn su2TimeOrientation (normalExtremalSU2 θ₀ φ₀ q₀) a b :=
  isLipFutureCausalCurveOn_of_pauli hab (contMDiff_normalExtremalSU2 θ₀ φ₀ q₀)
    (curveVelocity_normalExtremalSU2 θ₀ φ₀ q₀)
    (fun t ↦ by
      rw [normalControl_def]
      exact extremalControl_ne_zero (normalVerticalCoords_zero_lt_zero _ _).ne)
    (isAdmissibleControlVec_normalControl θ₀ φ₀)

/-- Global uniqueness of normal horizontal trajectories on `SU2`. -/
theorem normalExtremal_eq_of_hasDerivAt {q : ℝ → SU2} {θ₀ φ₀ : ℝ} {q₀ : SU2}
    (hq : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) q) (h0 : q 0 = q₀)
    (hv : ∀ t : ℝ,
      curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t = pauliVectorField (normalControl θ₀ φ₀ t) (q t)) :
    q = normalExtremalSU2 θ₀ φ₀ q₀ :=
  eq_of_curveVelocity_eq_pauliVectorField hq
    ((contMDiff_normalExtremalSU2 θ₀ φ₀ q₀).mdifferentiable (by simp))
    (by simp [h0]) hv (curveVelocity_normalExtremalSU2 θ₀ φ₀ q₀)

/-- Global uniqueness in $\mathbb{R}^4$ for solutions of the normal real-coordinate ODE. -/
theorem eq_normalExtremalRealCoords_of_hasDerivAt {x₁ y₁ x₂ y₂ : ℝ → ℝ} {θ₀ φ₀ : ℝ}
    {q₀ : SU2} (hx10 : x₁ 0 = (q₀.1 0 0).re) (hy10 : y₁ 0 = (q₀.1 0 0).im)
    (hx20 : x₂ 0 = (q₀.1 0 1).re) (hy20 : y₂ 0 = (q₀.1 0 1).im)
    (hode : ∀ t : ℝ, let φ := -2 * t * Real.cosh θ₀ + φ₀
      HasDerivAt x₁ ((1 / 2) * Real.sinh θ₀ * Real.sin φ * y₁ t +
        (1 / 2) * Real.sinh θ₀ * Real.cos φ * x₂ t + (1 / 2) * Real.cosh θ₀ * y₂ t) t ∧
      HasDerivAt y₁ (-(1 / 2) * Real.sinh θ₀ * Real.sin φ * x₁ t -
        (1 / 2) * Real.cosh θ₀ * x₂ t + (1 / 2) * Real.sinh θ₀ * Real.cos φ * y₂ t) t ∧
      HasDerivAt x₂ ((1 / 2) * Real.cosh θ₀ * y₁ t - (1 / 2) * Real.sinh θ₀ * Real.cos φ * x₁ t -
        (1 / 2) * Real.sinh θ₀ * Real.sin φ * y₂ t) t ∧
      HasDerivAt y₂ (-(1 / 2) * Real.cosh θ₀ * x₁ t - (1 / 2) * Real.sinh θ₀ * Real.cos φ * y₁ t +
        (1 / 2) * Real.sinh θ₀ * Real.sin φ * x₂ t) t) (t : ℝ) :
    ![x₁ t, y₁ t, x₂ t, y₂ t] = normalExtremalRealCoords θ₀ φ₀
        (q₀.1 0 0).re (q₀.1 0 0).im (q₀.1 0 1).re (q₀.1 0 1).im t := by
  rw [← normalExtremalSU2_realCoords θ₀ φ₀ q₀ t]
  exact eq_realCoords_of_hasDerivAt_su2 (normalExtremalSU2_zero θ₀ φ₀ q₀) hx10 hy10 hx20 hy20
    ((contMDiff_normalExtremalSU2 θ₀ φ₀ q₀).mdifferentiable (by simp))
    (curveVelocity_normalExtremalSU2 θ₀ φ₀ q₀) (fun s ↦ by
      rw [hasDerivAt_su2MatrixOfRealCoords_iff]
      obtain ⟨hx1, hy1, hx2, hy2⟩ := hode s
      refine ⟨hx1.congr_deriv ?_, hy1.congr_deriv ?_, hx2.congr_deriv ?_, hy2.congr_deriv ?_⟩ <;>
        simp [normalControl] <;> ring) t

/-- Every normal extremal trajectory is a pseudo-Riemannian geodesic. -/
theorem isPseudoGeodesicCurveFrom_normalExtremalSU2 (θ₀ φ₀ : ℝ) (q₀ : SU2) :
    su2LorentzianMetric.IsPseudoGeodesicCurveFrom (normalExtremalSU2 θ₀ φ₀ q₀) q₀
      (pauliVectorField (normalControl θ₀ φ₀ 0) q₀) := by
  have hvel (t : ℝ) : curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (normalExtremalSU2 θ₀ φ₀ q₀) t =
      pauliVectorField (extremalControl (normalVertical θ₀ φ₀ t))
        (normalExtremalSU2 θ₀ φ₀ q₀ t) := by
    rw [← normalControl_def]; exact curveVelocity_normalExtremalSU2 θ₀ φ₀ q₀ t
  have hgeo := isPseudoGeodesicCurveFrom_of_isVerticalExtremal
    (isVerticalExtremal_normalVertical θ₀ φ₀)
    ((contMDiff_normalExtremalSU2 θ₀ φ₀ q₀).of_le (by simp)) hvel
  rwa [normalExtremalSU2_zero, ← normalControl_def] at hgeo
/-- Every normal extremal trajectory has constant squared Lorentzian speed `-1`. -/
theorem isUnitSpeedCurve_normalExtremalSU2 (θ₀ φ₀ : ℝ) (q₀ : SU2) :
    IsUnitSpeedCurve su2LorentzianMetric (normalExtremalSU2 θ₀ φ₀ q₀) (-1) := by
  rw [isUnitSpeedCurve_iff]; refine ⟨by norm_num, fun t ↦ ?_⟩
  rw [curveVelocity_normalExtremalSU2, su2LorentzianMetric_pauliVectorField, ← su2LorForm_apply]
  exact su2LorForm_normalControl_self θ₀ φ₀ t
/-- Every normal extremal trajectory is a globally smooth future-timelike curve. -/
theorem isFutureTimelikeCurve_normalExtremalSU2 (θ₀ φ₀ : ℝ) (q₀ : SU2) :
    IsFutureTimelikeCurve su2TimeOrientation (normalExtremalSU2 θ₀ φ₀ q₀) := by
  rw [isFutureTimelikeCurve_iff]; refine ⟨contMDiff_normalExtremalSU2 θ₀ φ₀ q₀, fun t ↦ ?_⟩
  rw [curveVelocity_normalExtremalSU2]
  exact isFutureTimelikeVector_pauliVectorField_extremalControl
    (normalVerticalCoords_zero_lt_zero _ _)
    (by rw [normalVertical_def, pmpHamiltonian_normalVerticalCoords]; norm_num)

/-! ### 5. Abnormal Vertical Parameterization and Abnormal Extremals -/

/-- Conical parameterization $(-r, r\cos\varphi, r\sin\varphi)$ of $\{H = 0, h_1 < 0\}$. -/
def abnormalVerticalCoords (r φ : ℝ) : Fin 3 → ℝ := ![-r, r * Real.cos φ, r * Real.sin φ]
/-- Definitional unfolding of `abnormalVerticalCoords`. -/
@[simp] theorem abnormalVerticalCoords_def (r φ : ℝ) :
    abnormalVerticalCoords r φ = ![-r, r * Real.cos φ, r * Real.sin φ] := by
  rw [abnormalVerticalCoords]
/-- Every point of `abnormalVerticalCoords r φ` satisfies $H = 0$. -/
theorem pmpHamiltonian_abnormalVerticalCoords (r φ : ℝ) :
    pmpHamiltonian (abnormalVerticalCoords r φ) = 0 := by
  have h1 := Real.cos_sq_add_sin_sq φ
  simp only [pmpHamiltonian_def, abnormalVerticalCoords_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  nlinarith
/-- For $r > 0$, `abnormalVerticalCoords r φ` satisfies $h_1 < 0$. -/
theorem abnormalVerticalCoords_zero_lt_zero {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    abnormalVerticalCoords r φ 0 < 0 := by
  rw [abnormalVerticalCoords_def]; simp [hr]

/-- Surjectivity of `abnormalVerticalCoords` with $r > 0$ onto $\{H = 0, h_1 < 0\}$. -/
theorem exists_abnormalVerticalCoords_eq {h : Fin 3 → ℝ} (hH : pmpHamiltonian h = 0)
    (h0 : h 0 < 0) : ∃ r φ : ℝ, 0 < r ∧ abnormalVerticalCoords r φ = h := by
  have hsq : (-h 0) ^ 2 = h 1 ^ 2 + h 2 ^ 2 := by
    simp only [pmpHamiltonian_def] at hH; linarith
  have hr : 0 < -h 0 := neg_pos.mpr h0
  let z : ℂ := ⟨h 1, h 2⟩
  have hnorm : ‖z‖ = -h 0 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp only [z]
    rw [← sq, ← sq, ← hsq, Real.sqrt_sq hr.le]
  refine ⟨-h 0, Complex.arg z, hr, ?_⟩
  ext i; fin_cases i <;> dsimp
  · simp
  · rw [abnormalVerticalCoords_def]; dsimp; rw [← hnorm]; exact Complex.norm_mul_cos_arg z
  · rw [abnormalVerticalCoords_def]; dsimp; rw [← hnorm]; exact Complex.norm_mul_sin_arg z

/-- Derivative of `abnormalVerticalCoords (r t) (φ t)`. -/
theorem hasDerivAt_abnormalVerticalCoords {r φ : ℝ → ℝ} {r' φ' t : ℝ}
    (hr : HasDerivAt r r' t) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ abnormalVerticalCoords (r s) (φ s))
      ![-r', r' * Real.cos (φ t) - φ' * r t * Real.sin (φ t),
        r' * Real.sin (φ t) + φ' * r t * Real.cos (φ t)] t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hr.neg
  · exact (hr.mul ((Real.hasDerivAt_cos (φ t)).comp t hφ)).congr_deriv (by simp; ring)
  · exact (hr.mul ((Real.hasDerivAt_sin (φ t)).comp t hφ)).congr_deriv (by simp; ring)

/-- Vertical abnormal extremal $t \mapsto \mathrm{abnormalVerticalCoords}(r_0,
-2 r_0 t + \varphi_0)$. -/
def abnormalVertical (r₀ φ₀ t : ℝ) : Fin 3 → ℝ :=
  abnormalVerticalCoords r₀ (-2 * r₀ * t + φ₀)
/-- Definitional unfolding of `abnormalVertical`. -/
@[simp] theorem abnormalVertical_def (r₀ φ₀ t : ℝ) :
    abnormalVertical r₀ φ₀ t = abnormalVerticalCoords r₀ (-2 * r₀ * t + φ₀) := by
  rw [abnormalVertical]

/-- `abnormalVertical r₀ φ₀` solves `IsVerticalExtremal`. -/
theorem isVerticalExtremal_abnormalVertical (r₀ φ₀ : ℝ) :
    IsVerticalExtremal (abnormalVertical r₀ φ₀) := by
  rw [isVerticalExtremal_def]; intro t
  have hr : HasDerivAt (fun _ : ℝ ↦ r₀) 0 t := hasDerivAt_const t r₀
  have hφ : HasDerivAt (fun s : ℝ ↦ -2 * r₀ * s + φ₀) (-2 * r₀) t := by
    simpa using ((hasDerivAt_id t).const_mul (-2 * r₀)).add_const φ₀
  refine (hasDerivAt_abnormalVerticalCoords hr hφ).congr_deriv ?_
  ext i; fin_cases i <;> simp [abnormalVertical, verticalEulerArnoldRHS_def] <;> ring

/-- Characterization of differentiable cone-coordinate curves with $r(0) > 0$ solving
`IsVerticalExtremal`. -/
theorem isVerticalExtremal_abnormalVerticalCoords_iff {r φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hr₀ : 0 < r 0) :
    IsVerticalExtremal (fun t ↦ abnormalVerticalCoords (r t) (φ t)) ↔
      (∀ t : ℝ, r t = r 0) ∧ (∀ t : ℝ, φ t = -2 * r 0 * t + φ 0) := by
  constructor
  · intro hex
    have hr_eq : ∀ t : ℝ, r t = r 0 := fun t ↦ by
      have h0 := hex.apply_zero_eq t; simpa using h0
    have hex' : IsVerticalExtremal fun t ↦
        ![-r 0, Real.cos (φ t) * r 0, Real.sin (φ t) * r 0] := by
      have heq : (fun t ↦ ![-r 0, Real.cos (φ t) * r 0, Real.sin (φ t) * r 0]) =
          fun t ↦ abnormalVerticalCoords (r t) (φ t) := by
        funext t; ext i; fin_cases i <;> simp [abnormalVerticalCoords, hr_eq t, mul_comm]
      rw [heq]; exact hex
    have hφ_eq := eq_linear_of_isVerticalExtremal_polar hr₀.ne' hφ hex'
    exact ⟨hr_eq, fun t ↦ by rw [hφ_eq t]; ring⟩
  · rintro ⟨hr_eq, hφ_eq⟩
    have heq : (fun t ↦ abnormalVerticalCoords (r t) (φ t)) = abnormalVertical (r 0) (φ 0) := by
      funext t; rw [hr_eq t, hφ_eq t]; rfl
    rw [heq]; exact isVerticalExtremal_abnormalVertical (r 0) (φ 0)

/-- Horizontal abnormal extremal control vector. -/
def abnormalControl (r₀ φ₀ t : ℝ) : Fin 3 → ℝ := extremalControl (abnormalVertical r₀ φ₀ t)
/-- Definitional unfolding of `abnormalControl`. -/
@[simp] theorem abnormalControl_def (r₀ φ₀ t : ℝ) :
    abnormalControl r₀ φ₀ t = extremalControl (abnormalVertical r₀ φ₀ t) := by rw [abnormalControl]
/-- Admissibility characterization for `abnormalControl`. -/
theorem isAdmissibleControlVec_abnormalControl_iff (r₀ φ₀ t : ℝ) :
    IsAdmissibleControlVec (abnormalControl r₀ φ₀ t) ↔ 0 ≤ r₀ := by
  rw [abnormalControl_def, isAdmissibleControlVec_extremalControl_iff,
    abnormalVertical_def, pmpHamiltonian_abnormalVerticalCoords]; simp
/-- Admissibility of `abnormalControl` for $r_0 \ge 0$. -/
theorem isAdmissibleControlVec_abnormalControl {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (φ₀ t : ℝ) :
    IsAdmissibleControlVec (abnormalControl r₀ φ₀ t) :=
  (isAdmissibleControlVec_abnormalControl_iff r₀ φ₀ t).mpr hr₀
/-- Vanishing Lorentzian squared norm of `abnormalControl`. -/
theorem su2LorForm_abnormalControl_self (r₀ φ₀ t : ℝ) :
    su2LorForm (abnormalControl r₀ φ₀ t) (abnormalControl r₀ φ₀ t) = 0 := by
  rw [abnormalControl_def, su2LorForm_extremalControl, abnormalVertical_def,
    pmpHamiltonian_abnormalVerticalCoords, mul_zero]

/-- Complex ODE equivalence for abnormal extremals. -/
theorem curveVelocity_eq_pauliVectorField_abnormalControl_iff_complex
    {q : ℝ → SU2} {r₀ φ₀ t : ℝ} (hq : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) q t) :
    curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t = pauliVectorField (abnormalControl r₀ φ₀ t) (q t) ↔
      let h := abnormalVertical r₀ φ₀ t
      HasDerivAt (fun s ↦ (q s).1 0 0) (-(Complex.I / 2) * ((q t).1 0 0 * (h 2 : ℂ) +
        (q t).1 0 1 * (-(h 0 : ℂ) + Complex.I * (h 1 : ℂ)))) t ∧
      HasDerivAt (fun s ↦ (q s).1 0 1) (-(Complex.I / 2) * (-(q t).1 0 0 *
        ((h 0 : ℂ) + Complex.I * (h 1 : ℂ)) - (q t).1 0 1 * (h 2 : ℂ))) t := by
  rw [abnormalControl_def]; exact eq_complex_ode_of_pauli hq

/-- Real-coordinate ODE equivalence for abnormal extremals. -/
theorem curveVelocity_eq_pauliVectorField_abnormalControl_iff_realCoords
    {q : ℝ → SU2} {r₀ φ₀ t : ℝ} (hq : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) q t) :
    curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t = pauliVectorField (abnormalControl r₀ φ₀ t) (q t) ↔
      let x₁ := fun s ↦ ((q s).1 0 0).re; let y₁ := fun s ↦ ((q s).1 0 0).im
      let x₂ := fun s ↦ ((q s).1 0 1).re; let y₂ := fun s ↦ ((q s).1 0 1).im
      let φ := -2 * r₀ * t + φ₀
      HasDerivAt x₁ ((r₀ / 2) * (y₁ t * Real.sin φ + x₂ t * Real.cos φ + y₂ t)) t ∧
      HasDerivAt y₁ ((r₀ / 2) * (-x₁ t * Real.sin φ - x₂ t + y₂ t * Real.cos φ)) t ∧
      HasDerivAt x₂ ((r₀ / 2) * (-x₁ t * Real.cos φ + y₁ t - y₂ t * Real.sin φ)) t ∧
      HasDerivAt y₂ ((r₀ / 2) * (-x₁ t - y₁ t * Real.cos φ + x₂ t * Real.sin φ)) t := by
  rw [curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries hq, hasDerivAt_su2_realCoords_iff]
  simp only [Fin.isValue, abnormalControl_def, abnormalVertical_def, neg_mul,
    abnormalVerticalCoords_def, Nat.succ_eq_add_one, Nat.reduceAdd, extremalControl_apply_two,
    Matrix.cons_val, extremalControl_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero,
    extremalControl_apply_zero, neg_neg]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first | exact h1.congr_deriv (by ring) | exact h2.congr_deriv (by ring)
          | exact h3.congr_deriv (by ring) | exact h4.congr_deriv (by ring)

/-- Abnormal frequency parameter $m = r_0 \sqrt{2}$. -/
def abnormalParamM (r₀ : ℝ) : ℝ := r₀ * √2
/-- Definitional unfolding of `abnormalParamM`. -/
theorem abnormalParamM_def (r₀ : ℝ) : abnormalParamM r₀ = r₀ * √2 := by rw [abnormalParamM]
/-- Strict positivity of `abnormalParamM r₀` for $r_0 > 0$. -/
theorem abnormalParamM_pos {r₀ : ℝ} (hr₀ : 0 < r₀) : 0 < abnormalParamM r₀ :=
  mul_pos hr₀ (by positivity)
/-- Nonzero property of `abnormalParamM r₀` for $r_0 > 0$. -/
theorem abnormalParamM_ne_zero {r₀ : ℝ} (hr₀ : 0 < r₀) : abnormalParamM r₀ ≠ 0 :=
  (abnormalParamM_pos hr₀).ne'

private theorem abnormalParam_sq_sum (r₀ φ₀ : ℝ) :
    (-r₀) ^ 2 + (r₀ * Real.sin φ₀) ^ 2 + (r₀ * Real.cos φ₀) ^ 2 = abnormalParamM r₀ ^ 2 := by
  simp only [abnormalParamM_def, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  linear_combination r₀ ^ 2 * Real.cos_sq_add_sin_sq φ₀

/-- Explicit four real-coordinate functions $(x_1(t), y_1(t), x_2(t), y_2(t))$ of an abnormal
extremal. -/
def abnormalExtremalRealCoords (r₀ φ₀ x₁₀ y₁₀ x₂₀ y₂₀ t : ℝ) : Fin 4 → ℝ :=
  extremalRealCoordsOfParams (-r₀) (r₀ * Real.sin φ₀) (r₀ * Real.cos φ₀)
    (abnormalParamM r₀) t x₁₀ y₁₀ x₂₀ y₂₀
/-- Definitional unfolding of `abnormalExtremalRealCoords`. -/
theorem abnormalExtremalRealCoords_def (r₀ φ₀ x₁₀ y₁₀ x₂₀ y₂₀ t : ℝ) :
    abnormalExtremalRealCoords r₀ φ₀ x₁₀ y₁₀ x₂₀ y₂₀ t =
      extremalRealCoordsOfParams (-r₀) (r₀ * Real.sin φ₀) (r₀ * Real.cos φ₀)
        (abnormalParamM r₀) t x₁₀ y₁₀ x₂₀ y₂₀ := by rw [abnormalExtremalRealCoords]

/-- Abnormal extremal trajectory in `SU2` starting at `q₀` with cone parameters `(r₀, φ₀)`. -/
def abnormalExtremalSU2 (r₀ φ₀ : ℝ) (q₀ : SU2) (t : ℝ) : SU2 :=
  extremalFlow (-r₀) (r₀ * Real.cos φ₀) (r₀ * Real.sin φ₀) q₀ t
/-- Definitional unfolding of `abnormalExtremalSU2` as $q_0 \exp(t(f+g)) \exp(-tf)$. -/
theorem abnormalExtremalSU2_def (r₀ φ₀ : ℝ) (q₀ : SU2) (t : ℝ) :
    abnormalExtremalSU2 r₀ φ₀ q₀ t =
      q₀ * lieExp (t • pauliDeriv ![-r₀, r₀ * Real.cos φ₀, r₀ * Real.sin φ₀]) *
        lieExp ((-t) • pauliDeriv ![2 * (-r₀), 0, 0]) := by
  rw [abnormalExtremalSU2, extremalFlow_def]
/-- Value of `abnormalExtremalSU2` at $t = 0$. -/
@[simp] theorem abnormalExtremalSU2_zero (r₀ φ₀ : ℝ) (q₀ : SU2) :
    abnormalExtremalSU2 r₀ φ₀ q₀ 0 = q₀ := by simp [abnormalExtremalSU2]
/-- Left-equivariance of `abnormalExtremalSU2`. -/
theorem abnormalExtremalSU2_mul_left (r₀ φ₀ : ℝ) (q₀ : SU2) (t : ℝ) :
    abnormalExtremalSU2 r₀ φ₀ q₀ t = q₀ * abnormalExtremalSU2 r₀ φ₀ 1 t := by
  simp [abnormalExtremalSU2, extremalFlow_def, mul_assoc]
/-- Explicit $2 \times 2$ matrix formula for `abnormalExtremalSU2 r₀ φ₀ q₀ t` when $r_0 > 0$. -/
theorem coe_abnormalExtremalSU2 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ₀ : ℝ) (q₀ : SU2) (t : ℝ) :
    ((abnormalExtremalSU2 r₀ φ₀ q₀ t : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      q₀.1 * extremalFactorMatrix (-r₀) (r₀ * Real.sin φ₀) (r₀ * Real.cos φ₀)
        (abnormalParamM r₀) t :=
  coe_extremalFlow (abnormalParamM_ne_zero hr₀) (abnormalParam_sq_sum r₀ φ₀) q₀ t
/-- Explicit real-coordinate formulas for `abnormalExtremalSU2` when $r_0 > 0$. -/
theorem abnormalExtremalSU2_realCoords {r₀ : ℝ} (hr₀ : 0 < r₀) (φ₀ : ℝ) (q₀ : SU2) (t : ℝ) :
    let q := abnormalExtremalSU2 r₀ φ₀ q₀ t
    ![(q.1 0 0).re, (q.1 0 0).im, (q.1 0 1).re, (q.1 0 1).im] =
      abnormalExtremalRealCoords r₀ φ₀
        (q₀.1 0 0).re (q₀.1 0 0).im (q₀.1 0 1).re (q₀.1 0 1).im t := by
  dsimp only; rw [coe_abnormalExtremalSU2 hr₀, abnormalExtremalRealCoords_def]
  exact mul_extremalFactorMatrix_realCoords q₀ _ _ _ _ t
/-- Smoothness of `abnormalExtremalSU2 r₀ φ₀ q₀` on `ℝ`. -/
theorem contMDiff_abnormalExtremalSU2 (r₀ φ₀ : ℝ) (q₀ : SU2) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (abnormalExtremalSU2 r₀ φ₀ q₀) :=
  contMDiff_extremalFlow _ _ _ q₀

/-- `abnormalExtremalSU2 r₀ φ₀ q₀` solves the horizontal ODE for `abnormalControl r₀ φ₀`. -/
theorem curveVelocity_abnormalExtremalSU2 (r₀ φ₀ : ℝ) (q₀ : SU2) (t : ℝ) :
    curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (abnormalExtremalSU2 r₀ φ₀ q₀) t =
      pauliVectorField (abnormalControl r₀ φ₀ t) (abnormalExtremalSU2 r₀ φ₀ q₀ t) := by
  have hfn : abnormalExtremalSU2 r₀ φ₀ q₀ =
      extremalFlow (-r₀) (r₀ * Real.cos φ₀) (r₀ * Real.sin φ₀) q₀ := rfl
  rw [hfn, curveVelocity_extremalFlow]; congr 1
  ext i; fin_cases i
  · simp [abnormalControl]
  · change _ = extremalControl (abnormalVertical r₀ φ₀ t) 1
    rw [extremalControl_apply_one]; dsimp [abnormalVertical, abnormalVerticalCoords]
    rw [show -2 * r₀ * t + φ₀ = 2 * (-r₀) * t + φ₀ by ring, Real.cos_add]; ring
  · change _ = extremalControl (abnormalVertical r₀ φ₀ t) 2
    rw [extremalControl_apply_two]; dsimp [abnormalVertical, abnormalVerticalCoords]
    rw [show -2 * r₀ * t + φ₀ = 2 * (-r₀) * t + φ₀ by ring, Real.sin_add]; ring

/-- For $r_0 > 0$, `abnormalExtremalSU2 r₀ φ₀ q₀` is a locally Lipschitz future-causal curve on
`[a, b]`. -/
theorem isLipFutureCausalCurveOn_abnormalExtremalSU2 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ₀ : ℝ)
    (q₀ : SU2) {a b : ℝ} (hab : a < b) :
    IsLipFutureCausalCurveOn su2TimeOrientation (abnormalExtremalSU2 r₀ φ₀ q₀) a b :=
  isLipFutureCausalCurveOn_of_pauli hab (contMDiff_abnormalExtremalSU2 r₀ φ₀ q₀)
    (curveVelocity_abnormalExtremalSU2 r₀ φ₀ q₀)
    (fun t ↦ by
      rw [abnormalControl_def]
      exact extremalControl_ne_zero (abnormalVerticalCoords_zero_lt_zero hr₀ _).ne)
    (isAdmissibleControlVec_abnormalControl hr₀.le φ₀)

/-- Global uniqueness of abnormal horizontal trajectories on `SU2`. -/
theorem abnormalExtremal_eq_of_hasDerivAt {q : ℝ → SU2} {r₀ φ₀ : ℝ} {q₀ : SU2}
    (hq : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) q) (h0 : q 0 = q₀)
    (hv : ∀ t : ℝ, curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t =
      pauliVectorField (abnormalControl r₀ φ₀ t) (q t)) :
    q = abnormalExtremalSU2 r₀ φ₀ q₀ :=
  eq_of_curveVelocity_eq_pauliVectorField hq
    ((contMDiff_abnormalExtremalSU2 r₀ φ₀ q₀).mdifferentiable (by simp))
    (by simp [h0]) hv (curveVelocity_abnormalExtremalSU2 r₀ φ₀ q₀)

/-- Global uniqueness in $\mathbb{R}^4$ for solutions of the abnormal real-coordinate ODE. -/
theorem eq_abnormalExtremalRealCoords_of_hasDerivAt {x₁ y₁ x₂ y₂ : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (φ₀ : ℝ) {q₀ : SU2}
    (hx10 : x₁ 0 = (q₀.1 0 0).re) (hy10 : y₁ 0 = (q₀.1 0 0).im)
    (hx20 : x₂ 0 = (q₀.1 0 1).re) (hy20 : y₂ 0 = (q₀.1 0 1).im)
    (hode : ∀ t : ℝ, let φ := -2 * r₀ * t + φ₀
      HasDerivAt x₁ ((r₀ / 2) * (y₁ t * Real.sin φ + x₂ t * Real.cos φ + y₂ t)) t ∧
      HasDerivAt y₁ ((r₀ / 2) * (-x₁ t * Real.sin φ - x₂ t + y₂ t * Real.cos φ)) t ∧
      HasDerivAt x₂ ((r₀ / 2) * (-x₁ t * Real.cos φ + y₁ t - y₂ t * Real.sin φ)) t ∧
      HasDerivAt y₂ ((r₀ / 2) * (-x₁ t - y₁ t * Real.cos φ + x₂ t * Real.sin φ)) t) (t : ℝ) :
    ![x₁ t, y₁ t, x₂ t, y₂ t] = abnormalExtremalRealCoords r₀ φ₀
        (q₀.1 0 0).re (q₀.1 0 0).im (q₀.1 0 1).re (q₀.1 0 1).im t := by
  rw [← abnormalExtremalSU2_realCoords hr₀ φ₀ q₀ t]
  exact eq_realCoords_of_hasDerivAt_su2 (abnormalExtremalSU2_zero r₀ φ₀ q₀) hx10 hy10 hx20 hy20
    ((contMDiff_abnormalExtremalSU2 r₀ φ₀ q₀).mdifferentiable (by simp))
    (curveVelocity_abnormalExtremalSU2 r₀ φ₀ q₀) (fun s ↦ by
      rw [hasDerivAt_su2MatrixOfRealCoords_iff]
      obtain ⟨hx1, hy1, hx2, hy2⟩ := hode s
      refine ⟨hx1.congr_deriv ?_, hy1.congr_deriv ?_, hx2.congr_deriv ?_, hy2.congr_deriv ?_⟩ <;>
        simp [abnormalControl] <;> ring) t

/-- Every abnormal extremal trajectory is a pseudo-Riemannian geodesic. -/
theorem isPseudoGeodesicCurveFrom_abnormalExtremalSU2 (r₀ φ₀ : ℝ) (q₀ : SU2) :
    su2LorentzianMetric.IsPseudoGeodesicCurveFrom (abnormalExtremalSU2 r₀ φ₀ q₀) q₀
      (pauliVectorField (abnormalControl r₀ φ₀ 0) q₀) := by
  have hvel (t : ℝ) : curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (abnormalExtremalSU2 r₀ φ₀ q₀) t =
      pauliVectorField (extremalControl (abnormalVertical r₀ φ₀ t))
        (abnormalExtremalSU2 r₀ φ₀ q₀ t) := by
    rw [← abnormalControl_def]; exact curveVelocity_abnormalExtremalSU2 r₀ φ₀ q₀ t
  have hgeo := isPseudoGeodesicCurveFrom_of_isVerticalExtremal
    (isVerticalExtremal_abnormalVertical r₀ φ₀)
    ((contMDiff_abnormalExtremalSU2 r₀ φ₀ q₀).of_le (by simp)) hvel
  rwa [abnormalExtremalSU2_zero, ← abnormalControl_def] at hgeo
/-- Every abnormal extremal trajectory has vanishing Lorentzian squared speed `0`. -/
theorem isConstantSpeedCurve_zero_abnormalExtremalSU2 (r₀ φ₀ : ℝ) (q₀ : SU2) :
    IsConstantSpeedCurve su2LorentzianMetric (abnormalExtremalSU2 r₀ φ₀ q₀) 0 := by
  rw [isConstantSpeedCurve_iff]; intro t
  rw [curveVelocity_abnormalExtremalSU2, su2LorentzianMetric_pauliVectorField, ← su2LorForm_apply]
  exact su2LorForm_abnormalControl_self r₀ φ₀ t
/-- For $r_0 > 0$, the velocity of `abnormalExtremalSU2 r₀ φ₀ q₀` is everywhere lightlike. -/
theorem isLightlikeVector_abnormalExtremalSU2 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ₀ : ℝ) (q₀ : SU2)
    (t : ℝ) :
    IsLightlikeVector su2LorentzianMetric (abnormalExtremalSU2 r₀ φ₀ q₀ t)
      (curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (abnormalExtremalSU2 r₀ φ₀ q₀) t) := by
  rw [isLightlikeVector_iff]
  refine ⟨(isConstantSpeedCurve_iff _ _ _).mp
    (isConstantSpeedCurve_zero_abnormalExtremalSU2 r₀ φ₀ q₀) t, ?_⟩
  rw [curveVelocity_abnormalExtremalSU2]; intro hzero
  have := congrArg (pauliCoordAt (abnormalExtremalSU2 r₀ φ₀ q₀ t)) hzero
  rw [pauliCoordAt_pauliVectorField, map_zero] at this
  have h0 := congrFun this 0; simp only [abnormalControl_def, extremalControl_apply_zero,
    abnormalVertical_def, abnormalVerticalCoords_def, Matrix.cons_val_zero, neg_neg,
    Pi.zero_apply] at h0
  exact hr₀.ne' h0
/-- For $r_0 > 0$, the velocity of `abnormalExtremalSU2 r₀ φ₀ q₀` is everywhere future-causal. -/
theorem isFutureCausalVector_abnormalExtremalSU2 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ₀ : ℝ) (q₀ : SU2)
    (t : ℝ) :
    IsFutureCausalVector su2TimeOrientation (abnormalExtremalSU2 r₀ φ₀ q₀ t)
      (curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (abnormalExtremalSU2 r₀ φ₀ q₀) t) := by
  rw [curveVelocity_abnormalExtremalSU2]
  exact isFutureCausalVector_pauliVectorField_extremalControl
    (abnormalVerticalCoords_zero_lt_zero hr₀ _)
    (by rw [abnormalVertical_def, pmpHamiltonian_abnormalVerticalCoords])
/-- For $r_0 > 0$, `abnormalExtremalSU2 r₀ φ₀ q₀` is an all-time future-lightlike geodesic. -/
theorem isFutureLightlikeGeodesic_abnormalExtremalSU2 {r₀ : ℝ} (hr₀ : 0 < r₀) (φ₀ : ℝ)
    (q₀ : SU2) :
    su2LorentzianMetric.IsPseudoGeodesicCurveFrom (abnormalExtremalSU2 r₀ φ₀ q₀) q₀
        (pauliVectorField (abnormalControl r₀ φ₀ 0) q₀) ∧
      (∀ t : ℝ, IsFutureCausalVector su2TimeOrientation (abnormalExtremalSU2 r₀ φ₀ q₀ t)
        (curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (abnormalExtremalSU2 r₀ φ₀ q₀) t)) ∧
      (∀ t : ℝ, IsLightlikeVector su2LorentzianMetric (abnormalExtremalSU2 r₀ φ₀ q₀ t)
        (curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (abnormalExtremalSU2 r₀ φ₀ q₀) t)) :=
  ⟨isPseudoGeodesicCurveFrom_abnormalExtremalSU2 r₀ φ₀ q₀,
    isFutureCausalVector_abnormalExtremalSU2 hr₀ φ₀ q₀,
    isLightlikeVector_abnormalExtremalSU2 hr₀ φ₀ q₀⟩

end Papers.arxiv_2607_11592

end
